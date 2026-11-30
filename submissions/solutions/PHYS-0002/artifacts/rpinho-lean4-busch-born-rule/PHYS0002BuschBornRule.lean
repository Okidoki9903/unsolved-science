/-
# PHYS-0002: the Born rule from additivity on effects (Busch's theorem), kernel-checked

Setting: an `n`-level quantum system, any finite `n` (including `n = 2`, where Gleason's theorem
for projections fails). An effect is a matrix `E` with `0 ≤ E ≤ 1` (Mathlib `PosSemidef`).
A generalized probability measure `v` assigns a real number to every effect with
  * `0 ≤ v E`,  * `v 1 = 1`,  * `v (E + F) = v E + v F` whenever `E + F` is again an effect.
No linearity, continuity, Hilbert-space trace or density matrix is assumed.

Proved (no `sorry`, standard axioms only):
- `busch`: every such `v` is the Born rule: there is a density matrix `ρ` (positive semidefinite,
  trace one) with `v E = tr(ρ E)` for every effect `E`.
- `born_genProb`: conversely, `E ↦ Re tr(ρ E)` is a generalized probability measure for every
  density matrix (`tr(ρ E) ≥ 0` via the CFC square root of `ρ`).
- `busch_iff`: the two together: generalized probability measures on effects are exactly the
  Born-rule maps.

Route: additivity gives `v(qE) = q v(E)` for rationals and, by a floor squeeze, for every real
`t ∈ [0,1]`; `E_A = (A + c)/(2c)` extends `v` to a real-linear `L` on Hermitian matrices
(independent of the bound `c ≥ 1 + Σ|A_ij|`); `L(herm X) + i L(skw X)` is complex-linear, and
`ρ_kl = LC(e_lk)` represents it; rank-one effects give `ρ ≥ 0`, `v 1 = 1` gives `tr ρ = 1`.

What this does and does not settle: the theorem derives the Born rule and the density-matrix state
space from non-contextual additivity of probabilities over effects (POVM elements). Whether that
assumption is itself circular is the debated part of the measurement problem; this file only makes
the implication exact. Credits: Busch, Phys. Rev. Lett. 91 (2003) 120403,
doi:10.1103/PhysRevLett.91.120403; Caves, Fuchs, Manne & Renes, Found. Phys. 34 (2004) 193,
arXiv:quant-ph/0306179; Gleason (1957); Physics in Lean / lean-quantum-mechanics by Richardson
Dackam (MIT). Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder

namespace BuschGleason

set_option linter.unusedSectionVars false

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℂ

/-- An effect: `0 ≤ E ≤ 1` in the Loewner order. -/
def IsEffect (E : Mat) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

/-- A generalized probability measure on effects (Busch 2003). -/
structure GenProb (v : Mat → ℝ) : Prop where
  nonneg : ∀ E : Mat, IsEffect E → 0 ≤ v E
  normalized : v 1 = 1
  additive : ∀ E F : Mat, IsEffect E → IsEffect F → IsEffect (E + F) → v (E + F) = v E + v F

/-! ## Quadratic forms -/

/-- The quadratic form `x* A x`. -/
def qf (A : Mat) (y : n → ℂ) : ℂ := star y ⬝ᵥ (A *ᵥ y)

theorem qf_add (A B : Mat) (y : n → ℂ) : qf (A + B) y = qf A y + qf B y := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_sub (A B : Mat) (y : n → ℂ) : qf (A - B) y = qf A y - qf B y := by
  simp [qf, sub_mulVec, dotProduct_sub]

theorem qf_neg (A : Mat) (y : n → ℂ) : qf (-A) y = -qf A y := by
  simp [qf, neg_mulVec, dotProduct_neg]

theorem qf_smul (c : ℂ) (A : Mat) (y : n → ℂ) : qf (c • A) y = c * qf A y := by
  simp [qf, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem qf_real {A : Mat} (hA : A.IsHermitian) (y : n → ℂ) : (qf A y).im = 0 := by
  have h := hA.star_dotProduct_mulVec_comm y y
  have : conj (qf A y) = qf A y := h
  exact Complex.conj_eq_iff_im.mp this

theorem psd_of_re {A : Mat} (hA : A.IsHermitian) (h : ∀ y, 0 ≤ (qf A y).re) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hA fun y =>
    Complex.nonneg_iff.mpr ⟨h y, (qf_real hA y).symm⟩

theorem re_of_psd {A : Mat} (hA : A.PosSemidef) (y : n → ℂ) : 0 ≤ (qf A y).re :=
  hA.re_dotProduct_nonneg y

theorem qf_one_re_nonneg (y : n → ℂ) : 0 ≤ (qf 1 y).re := re_of_psd PosSemidef.one y

theorem isHermitian_real_smul_one (c : ℝ) : ((c : ℂ) • (1 : Mat)).IsHermitian := by
  simp [IsHermitian, conjTranspose_smul]

/-! ## Effects -/

theorem IsEffect.hermitian {E : Mat} (h : IsEffect E) : E.IsHermitian := h.1.1

theorem isEffect_zero : IsEffect (0 : Mat) := ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩

theorem isEffect_one : IsEffect (1 : Mat) := ⟨PosSemidef.one, by simpa using PosSemidef.zero⟩

theorem IsEffect.compl {E : Mat} (h : IsEffect E) : IsEffect (1 - E) :=
  ⟨h.2, by simpa using h.1⟩

theorem IsEffect.smul {E : Mat} (h : IsEffect E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsEffect ((t : ℂ) • E) := by
  refine ⟨h.1.smul (Complex.zero_le_real.mpr h0), ?_⟩
  have e : 1 - (t : ℂ) • E = (((1 - t : ℝ)) : ℂ) • (1 : Mat) + (t : ℂ) • (1 - E) := by
    push_cast; rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  exact (PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))).add
    (h.2.smul (Complex.zero_le_real.mpr h0))

section Measure

variable {v : Matrix n n ℂ → ℝ} (hv : GenProb v)
include hv

theorem v_zero : v 0 = 0 := by
  have := hv.additive 0 0 isEffect_zero isEffect_zero (by simpa using isEffect_zero)
  simp at this; linarith

theorem v_compl {E : Mat} (hE : IsEffect E) : v (1 - E) = 1 - v E := by
  have := hv.additive E (1 - E) hE hE.compl (by simpa using isEffect_one)
  simp only [add_sub_cancel] at this
  rw [hv.normalized] at this; linarith

theorem v_le_one {E : Mat} (hE : IsEffect E) : v E ≤ 1 := by
  have := hv.nonneg _ hE.compl; rw [v_compl hv hE] at this; linarith

/-- Additivity for two scalings of the same effect. -/
theorem v_smul_add {E : Mat} (hE : IsEffect E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) : v (((s + t : ℝ) : ℂ) • E) = v ((s : ℂ) • E) + v ((t : ℂ) • E) := by
  have e : ((s + t : ℝ) : ℂ) • E = (s : ℂ) • E + (t : ℂ) • E := by push_cast; rw [add_smul]
  rw [e]
  exact hv.additive _ _ (hE.smul hs (by linarith)) (hE.smul ht (by linarith))
    (by rw [← e]; exact hE.smul (by linarith) hst)

theorem v_nat_div {E : Mat} (hE : IsEffect E) {m : ℕ} (hm : 0 < m) :
    ∀ k : ℕ, k ≤ m → v ((((k : ℝ) / m : ℝ) : ℂ) • E) = k * v (((1 / m : ℝ) : ℂ) • E) := by
  intro k
  induction k with
  | zero => intro _; simp [v_zero hv]
  | succ k ih =>
    intro hk
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have e : (((k + 1 : ℕ) : ℝ) / m) = (k : ℝ) / m + 1 / m := by push_cast; ring
    rw [e, v_smul_add hv hE (s := (k : ℝ) / m) (t := 1 / m) (by positivity) (by positivity)
      (by rw [← add_div]; exact (div_le_one hm').mpr hkm), ih (by omega)]
    push_cast; ring

theorem v_div {E : Mat} (hE : IsEffect E) {m : ℕ} (hm : 0 < m) :
    v (((1 / m : ℝ) : ℂ) • E) = v E / m := by
  have h := v_nat_div hv hE hm m le_rfl
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [div_self hm'] at h
  simp only [Complex.ofReal_one, one_smul] at h
  rw [h]; field_simp

theorem v_rat {E : Mat} (hE : IsEffect E) {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    v ((((k : ℝ) / m : ℝ) : ℂ) • E) = k / m * v E := by
  rw [v_nat_div hv hE hm k hk, v_div hv hE hm]; ring

/-- Lower bound used in the squeeze. -/
theorem v_smul_ge {E : Mat} (hE : IsEffect E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {m : ℕ}
    (hm : 0 < m) : t * v E - v E / m ≤ v ((t : ℂ) • E) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set k := ⌊t * m⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t * m := Nat.floor_le (by positivity)
  have hk2 : t * m < k + 1 := Nat.lt_floor_add_one _
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hq0 : 0 ≤ (k : ℝ) / m := by positivity
  have hq1 : (k : ℝ) / m ≤ t := by rw [div_le_iff₀ hm']; linarith
  have hsplit := v_smul_add hv hE hq0 (sub_nonneg.mpr hq1) (by linarith)
  rw [show (k : ℝ) / m + (t - k / m) = t by ring] at hsplit
  have hrest := hv.nonneg _ (hE.smul (sub_nonneg.mpr hq1) (by linarith [hq0]))
  rw [hsplit, v_rat hv hE hm hkm]
  have hvE := hv.nonneg E hE
  have : t - 1 / m ≤ (k : ℝ) / m := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm']; linarith
  have := mul_le_mul_of_nonneg_right this hvE
  have e : (t - 1 / m) * v E = t * v E - v E / m := by ring
  linarith

/-- Real homogeneity on effects. -/
theorem v_smul {E : Mat} (hE : IsEffect E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    v ((t : ℂ) • E) = t * v E := by
  have hsplit := v_smul_add hv hE h0 (sub_nonneg.mpr h1) (by linarith)
  rw [show t + (1 - t) = 1 by ring, Complex.ofReal_one, one_smul] at hsplit
  have key : ∀ m : ℕ, 0 < m → |v ((t : ℂ) • E) - t * v E| ≤ v E / m := by
    intro m hm
    have a := v_smul_ge hv hE h0 h1 hm
    have b := v_smul_ge hv hE (sub_nonneg.mpr h1) (by linarith) hm
    rw [abs_le]; constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |v ((t : ℂ) • E) - t * v E| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (v E / |v ((t : ℂ) • E) - t * v E|)
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg (hv.nonneg E hE) hpos.le) hm
    exact_mod_cast this
  have h := key m hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [div_lt_iff₀ hpos] at hm
  rw [le_div_iff₀ hm'] at h
  linarith

end Measure

/-! ## A uniform bound on quadratic forms -/

theorem qf_one_re (y : n → ℂ) : (qf 1 y).re = ∑ i, ‖y i‖ ^ 2 := by
  simp only [qf, one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']; norm_cast

theorem norm_qf_le (A : Mat) (y : n → ℂ) :
    ‖qf A y‖ ≤ (∑ i, ∑ j, ‖A i j‖) * (qf 1 y).re := by
  rw [qf_one_re]
  set N := ∑ k, ‖y k‖ ^ 2 with hN
  have hy : ∀ i, ‖y i‖ ^ 2 ≤ N := fun i =>
    Finset.single_le_sum (f := fun k => ‖y k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  have hyy : ∀ i j, ‖y i‖ * ‖y j‖ ≤ N := fun i j => by
    nlinarith [hy i, hy j, sq_nonneg (‖y i‖ - ‖y j‖)]
  calc ‖qf A y‖ = ‖∑ i, star (y i) * ∑ j, A i j * y j‖ := by
        simp [qf, dotProduct, mulVec]
    _ ≤ ∑ i, ‖star (y i) * ∑ j, A i j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * (‖y i‖ * ‖y j‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_star]
        calc ‖y i‖ * ‖∑ j, A i j * y j‖ ≤ ‖y i‖ * ∑ j, ‖A i j * y j‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ = ∑ j, ‖A i j‖ * (‖y i‖ * ‖y j‖) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul]; ring
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * N := by
        gcongr with i _ j _; exact hyy i j
    _ = (∑ i, ∑ j, ‖A i j‖) * N := by simp [Finset.sum_mul]

/-- `-c ≤ A ≤ c` in quadratic-form terms. -/
def Bounded (A : Mat) (c : ℝ) : Prop := ∀ y, |(qf A y).re| ≤ c * (qf 1 y).re

/-- A canonical bound. -/
noncomputable def cX (A : Mat) : ℝ := 1 + ∑ i, ∑ j, ‖A i j‖

theorem cX_pos (A : Mat) : 0 < cX A := by unfold cX; positivity

theorem bounded_cX (A : Mat) : Bounded A (cX A) := by
  intro y
  have h1 := norm_qf_le A y
  have h2 := qf_one_re_nonneg y
  calc |(qf A y).re| ≤ ‖qf A y‖ := Complex.abs_re_le_norm _
    _ ≤ (∑ i, ∑ j, ‖A i j‖) * (qf 1 y).re := h1
    _ ≤ cX A * (qf 1 y).re := by unfold cX; nlinarith

theorem Bounded.mono {A : Mat} {c d : ℝ} (h : Bounded A c) (hcd : c ≤ d) : Bounded A d :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right hcd (qf_one_re_nonneg y))

theorem herm_rsmul {A : Mat} (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  simp [IsHermitian, conjTranspose_smul, hA.eq]

theorem re_rsmul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := Complex.re_ofReal_mul r z

/-! ## The linear extension -/

/-- `E_A(c) = (A + c)/(2c)`. -/
noncomputable def Eff (A : Mat) (c : ℝ) : Mat := ((1 / (2 * c) : ℝ) : ℂ) • (A + (c : ℂ) • 1)

theorem qf_eff_re (A : Mat) (c : ℝ) (y : n → ℂ) :
    (qf (Eff A c) y).re = 1 / (2 * c) * ((qf A y).re + c * (qf 1 y).re) := by
  simp only [Eff, qf_smul, qf_add, re_rsmul, Complex.add_re]

theorem isEffect_eff {A : Mat} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (hb : Bounded A c) :
    IsEffect (Eff A c) := by
  have hH : (Eff A c).IsHermitian := herm_rsmul (hA.add (isHermitian_real_smul_one c)) _
  refine ⟨psd_of_re hH fun y => ?_, psd_of_re (isHermitian_one.sub hH) fun y => ?_⟩
  · rw [qf_eff_re]
    have := (abs_le.mp (hb y)).1
    apply mul_nonneg (by positivity); linarith
  · rw [qf_sub, Complex.sub_re, qf_eff_re]
    have := (abs_le.mp (hb y)).2
    have hN := qf_one_re_nonneg y
    rw [show (qf 1 y).re - 1 / (2 * c) * ((qf A y).re + c * (qf 1 y).re) =
      1 / (2 * c) * (c * (qf 1 y).re - (qf A y).re) by field_simp; ring]
    apply mul_nonneg (by positivity); linarith

section Extension

variable {v : Matrix n n ℂ → ℝ} (hv : GenProb v)
include hv

theorem v_half : v (((1 / 2 : ℝ) : ℂ) • (1 : Mat)) = 1 / 2 := by
  rw [v_smul hv isEffect_one (by norm_num) (by norm_num), hv.normalized]; norm_num

omit hv in
/-- `L_c(A) = 2c (v(E_A(c)) - 1/2)`. -/
noncomputable def Lc (v : Mat → ℝ) (A : Mat) (c : ℝ) : ℝ := 2 * c * (v (Eff A c) - 1 / 2)

theorem lc_indep {A : Mat} (hA : A.IsHermitian) {c d : ℝ} (hc : 0 < c) (hb : Bounded A c)
    (hcd : c ≤ d) : Lc v A c = Lc v A d := by
  have hd : 0 < d := hc.trans_le hcd
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : Eff A d = ((c / d : ℝ) : ℂ) • Eff A c +
      (((d - c) / d : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (1 : Mat)) := by
    ext i j
    simp only [Eff, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp <;> ring
  have hE := isEffect_eff hA hc hb
  have hhalf : IsEffect (((1 / 2 : ℝ) : ℂ) • (1 : Mat)) :=
    isEffect_one.smul (by norm_num) (by norm_num)
  have hq0 : 0 ≤ c / d := by positivity
  have hq1 : c / d ≤ 1 := (div_le_one hd).mpr hcd
  have hr0 : 0 ≤ (d - c) / d := by apply div_nonneg <;> linarith
  have hr1 : (d - c) / d ≤ 1 := by rw [div_le_one hd]; linarith
  have hadd := hv.additive _ _ (hE.smul hq0 hq1) (hhalf.smul hr0 hr1)
    (by rw [← e]; exact isEffect_eff hA hd (hb.mono hcd))
  rw [← e, v_smul hv hE hq0 hq1, v_smul hv hhalf hr0 hr1, v_half hv] at hadd
  unfold Lc
  rw [hadd]
  field_simp
  ring

theorem lc_eq {A : Mat} (hA : A.IsHermitian) {c d : ℝ} (hc : 0 < c) (hb : Bounded A c)
    (hd : 0 < d) (hb' : Bounded A d) : Lc v A c = Lc v A d := by
  rcases le_total c d with h | h
  · exact lc_indep hv hA hc hb h
  · exact (lc_indep hv hA hd hb' h).symm

omit hv in
/-- The real-linear extension of `v` to Hermitian matrices. -/
noncomputable def L (v : Mat → ℝ) (A : Mat) : ℝ := Lc v A (cX A)

theorem L_eq {A : Mat} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) (hb : Bounded A c) :
    L v A = Lc v A c := lc_eq hv hA (cX_pos A) (bounded_cX A) hc hb

theorem L_add {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    L v (A + B) = L v A + L v B := by
  set c := cX A with hcdef
  set d := cX B with hddef
  have hc : 0 < c := cX_pos A
  have hd : 0 < d := cX_pos B
  have hbA : Bounded A c := bounded_cX A
  have hbB : Bounded B d := bounded_cX B
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcd' : (c : ℂ) + d ≠ 0 := by exact_mod_cast (show c + d ≠ 0 by positivity)
  have hbAB : Bounded (A + B) (c + d) := fun y => by
    rw [qf_add, Complex.add_re]
    calc |(qf A y).re + (qf B y).re| ≤ |(qf A y).re| + |(qf B y).re| := abs_add_le _ _
      _ ≤ c * (qf 1 y).re + d * (qf 1 y).re := add_le_add (hbA y) (hbB y)
      _ = (c + d) * (qf 1 y).re := by ring
  have e : Eff (A + B) (c + d) = ((c / (c + d) : ℝ) : ℂ) • Eff A c +
      ((d / (c + d) : ℝ) : ℂ) • Eff B d := by
    ext i j
    simp only [Eff, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp <;> ring
  have hEA := isEffect_eff hA hc hbA
  have hEB := isEffect_eff hB hd hbB
  have h0 : 0 ≤ c / (c + d) := by positivity
  have h1 : c / (c + d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have g0 : 0 ≤ d / (c + d) := by positivity
  have g1 : d / (c + d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hadd := hv.additive _ _ (hEA.smul h0 h1) (hEB.smul g0 g1)
    (by rw [← e]; exact isEffect_eff (hA.add hB) (by positivity) hbAB)
  rw [← e, v_smul hv hEA h0 h1, v_smul hv hEB g0 g1] at hadd
  rw [L_eq hv (hA.add hB) (by positivity) hbAB]
  unfold L Lc
  rw [hadd]
  field_simp
  ring

theorem L_neg {A : Mat} (hA : A.IsHermitian) : L v (-A) = -L v A := by
  set c := cX A with hcdef
  have hc : 0 < c := cX_pos A
  have hb : Bounded A c := bounded_cX A
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hbn : Bounded (-A) c := fun y => by rw [qf_neg, Complex.neg_re, abs_neg]; exact hb y
  have e : Eff (-A) c = 1 - Eff A c := by
    ext i j
    simp only [Eff, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [L_eq hv hA.neg hc hbn]
  unfold L Lc
  rw [e, v_compl hv (isEffect_eff hA hc hb)]
  ring

theorem L_smul_pos {A : Mat} (hA : A.IsHermitian) {t : ℝ} (ht : 0 < t) :
    L v ((t : ℂ) • A) = t * L v A := by
  set c := cX A with hcdef
  have hc : 0 < c := cX_pos A
  have hb : Bounded A c := bounded_cX A
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hbt : Bounded ((t : ℂ) • A) (t * c) := fun y => by
    rw [qf_smul, re_rsmul, abs_mul, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb y) ht.le
  have e : Eff ((t : ℂ) • A) (t * c) = Eff A c := by
    ext i j
    simp only [Eff, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp
  rw [L_eq hv (herm_rsmul hA t) (by positivity) hbt]
  unfold L Lc
  rw [e]
  ring

theorem L_zero : L v (0 : Mat) = 0 := by
  have h := L_add hv (isHermitian_zero (n := n)) (isHermitian_zero (n := n))
  simp only [add_zero] at h
  linarith

theorem L_smul {A : Mat} (hA : A.IsHermitian) (t : ℝ) : L v ((t : ℂ) • A) = t * L v A := by
  rcases lt_trichotomy t 0 with h | h | h
  · have e : (t : ℂ) • A = -(((-t : ℝ) : ℂ) • A) := by push_cast; rw [neg_smul, neg_neg]
    rw [e, L_neg hv (herm_rsmul hA _), L_smul_pos hv hA (by linarith)]
    ring
  · subst h; simp [L_zero hv]
  · exact L_smul_pos hv hA h

theorem L_effect {E : Mat} (hE : IsEffect E) : L v E = v E := by
  have hb : Bounded E 1 := fun y => by
    have a := re_of_psd hE.1 y
    have b := re_of_psd hE.2 y
    rw [qf_sub, Complex.sub_re] at b
    rw [abs_of_nonneg a]; linarith
  have e : Eff E 1 = ((1 / 2 : ℝ) : ℂ) • E + ((1 / 2 : ℝ) : ℂ) • (1 : Mat) := by
    ext i j
    simp only [Eff, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hadd := hv.additive _ _ (hE.smul (t := 1 / 2) (by norm_num) (by norm_num))
    (isEffect_one.smul (t := 1 / 2) (by norm_num) (by norm_num))
    (by rw [← e]; exact isEffect_eff hE.hermitian one_pos hb)
  rw [← e, v_smul hv hE (by norm_num) (by norm_num), v_half hv] at hadd
  rw [L_eq hv hE.hermitian one_pos hb]
  unfold Lc
  rw [hadd]
  ring

end Extension

/-! ## Complexification and the density matrix -/

/-- Hermitian part `(X + Xᴴ)/2`. -/
noncomputable def herm (X : Mat) : Mat := ((1 / 2 : ℝ) : ℂ) • (X + Xᴴ)

/-- Skew part `(X - Xᴴ)/(2i)`, also Hermitian; `X = herm X + i skw X`. -/
noncomputable def skw (X : Mat) : Mat := ((-(1 / 2) : ℝ) : ℂ) • (Complex.I • (X - Xᴴ))

theorem herm_isHermitian (X : Mat) : (herm X).IsHermitian := by
  unfold herm; apply herm_rsmul
  simp [IsHermitian, conjTranspose_add, add_comm]

theorem skw_isHermitian (X : Mat) : (skw X).IsHermitian := by
  unfold skw; apply herm_rsmul
  simp only [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I]
  rw [neg_smul, ← smul_neg, neg_sub]

theorem herm_add (X Y : Mat) : herm (X + Y) = herm X + herm Y := by
  ext i j; simp [herm, conjTranspose_apply]; ring

theorem skw_add (X Y : Mat) : skw (X + Y) = skw X + skw Y := by
  ext i j; simp [skw, conjTranspose_apply]; ring

theorem herm_smul (z : ℂ) (X : Mat) :
    herm (z • X) = (z.re : ℂ) • herm X + ((-z.im : ℝ) : ℂ) • skw X := by
  ext i j
  simp only [herm, skw, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    conjTranspose_apply, smul_eq_mul, star_mul', Complex.star_def]
  apply Complex.ext <;> simp <;> ring

theorem skw_smul (z : ℂ) (X : Mat) :
    skw (z • X) = (z.im : ℂ) • herm X + (z.re : ℂ) • skw X := by
  ext i j
  simp only [herm, skw, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    conjTranspose_apply, smul_eq_mul, star_mul', Complex.star_def]
  apply Complex.ext <;> simp <;> ring

theorem herm_of_hermitian {A : Mat} (hA : A.IsHermitian) : herm A = A := by
  ext i j; simp [herm, hA.eq]; ring

theorem skw_of_hermitian {A : Mat} (hA : A.IsHermitian) : skw A = 0 := by
  ext i j; simp [skw, hA.eq]

theorem herm_conjTranspose (X : Mat) : herm Xᴴ = herm X := by
  ext i j; simp [herm, conjTranspose_apply]; ring

theorem skw_conjTranspose (X : Mat) : skw Xᴴ = -skw X := by
  ext i j; simp [skw, conjTranspose_apply]; ring

theorem trace_mul_vecMulVec (A : Mat) (y : n → ℂ) :
    (A * vecMulVec y (star y)).trace = qf A y := by
  simp only [trace, diag, qf, dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [vecMulVec_apply, Pi.star_apply]; ring

section Density

variable {v : Matrix n n ℂ → ℝ} (hv : GenProb v)
include hv

omit hv in
/-- The complex-linear extension `LC X = L(herm X) + i L(skw X)`. -/
noncomputable def LC (v : Mat → ℝ) (X : Mat) : ℂ := (L v (herm X) : ℂ) + Complex.I * L v (skw X)

theorem LC_add (X Y : Mat) : LC v (X + Y) = LC v X + LC v Y := by
  unfold LC
  rw [herm_add, skw_add, L_add hv (herm_isHermitian X) (herm_isHermitian Y),
    L_add hv (skw_isHermitian X) (skw_isHermitian Y)]
  push_cast; ring

theorem LC_smul (z : ℂ) (X : Mat) : LC v (z • X) = z * LC v X := by
  unfold LC
  rw [herm_smul, skw_smul,
    L_add hv (herm_rsmul (herm_isHermitian X) _) (herm_rsmul (skw_isHermitian X) _),
    L_add hv (herm_rsmul (herm_isHermitian X) _) (herm_rsmul (skw_isHermitian X) _),
    L_smul hv (herm_isHermitian X), L_smul hv (skw_isHermitian X),
    L_smul hv (herm_isHermitian X), L_smul hv (skw_isHermitian X)]
  apply Complex.ext <;> simp <;> ring

theorem LC_zero : LC v (0 : Mat) = 0 := by
  have h := LC_add hv (0 : Mat) 0
  simp only [add_zero] at h
  linear_combination (-1 : ℂ) * h

theorem LC_sum {ι : Type*} (s : Finset ι) (f : ι → Mat) :
    LC v (∑ i ∈ s, f i) = ∑ i ∈ s, LC v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LC_zero hv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LC_add hv, ih]

theorem LC_hermitian {A : Mat} (hA : A.IsHermitian) : LC v A = L v A := by
  unfold LC; rw [herm_of_hermitian hA, skw_of_hermitian hA, L_zero hv]; simp

theorem LC_conjTranspose (X : Mat) : LC v Xᴴ = conj (LC v X) := by
  unfold LC
  rw [herm_conjTranspose, skw_conjTranspose, L_neg hv (skw_isHermitian X)]
  apply Complex.ext <;> simp

omit hv in
/-- The density matrix: `ρ k l = LC (E_{lk})`. -/
noncomputable def rho (v : Mat → ℝ) : Mat := Matrix.of fun k l => LC v (single l k 1)

theorem LC_eq_trace (X : Mat) : LC v X = (rho v * X).trace := by
  conv_lhs => rw [matrix_eq_sum_single X]
  rw [LC_sum hv]
  simp_rw [LC_sum hv]
  have hs : ∀ i j, single i j (X i j) = X i j • single i j (1 : ℂ) := fun i j => by
    rw [smul_single, smul_eq_mul, mul_one]
  simp_rw [hs, LC_smul hv]
  simp only [trace, diag, rho]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [of_apply]; ring

theorem rho_hermitian : (rho v).IsHermitian := by
  ext k l
  simp only [conjTranspose_apply, rho, of_apply]
  change (starRingEnd ℂ) (LC v (single k l 1)) = _
  rw [← LC_conjTranspose hv]
  congr 1
  ext a b
  simp [single, conjTranspose_apply, of_apply]
  split_ifs <;> simp_all

theorem rho_trace : (rho v).trace = 1 := by
  have h := LC_eq_trace hv (1 : Mat)
  rw [mul_one, LC_hermitian hv isHermitian_one, L_effect hv isEffect_one, hv.normalized] at h
  rw [← h]; simp

theorem rho_posSemidef : (rho v).PosSemidef := by
  refine psd_of_re (rho_hermitian hv) fun y => ?_
  set P : Mat := vecMulVec y (star y)
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star y
  set c := cX P with hcdef
  have hc : 0 < c := cX_pos P
  have hb : Bounded P c := bounded_cX P
  have hQ : IsEffect (((1 / c : ℝ) : ℂ) • P) := by
    refine ⟨hP.smul (Complex.zero_le_real.mpr (by positivity)), ?_⟩
    refine psd_of_re (isHermitian_one.sub (herm_rsmul hP.1 _)) fun z => ?_
    rw [qf_sub, qf_smul, Complex.sub_re, re_rsmul]
    have := (abs_le.mp (hb z)).2
    rw [show (qf 1 z).re - 1 / c * (qf P z).re = 1 / c * (c * (qf 1 z).re - (qf P z).re) by
      field_simp]
    apply mul_nonneg (by positivity); linarith
  have hv0 := hv.nonneg _ hQ
  have h := LC_eq_trace hv (((1 / c : ℝ) : ℂ) • P)
  rw [LC_hermitian hv hQ.hermitian, L_effect hv hQ, Matrix.mul_smul, trace_smul,
    trace_mul_vecMulVec, smul_eq_mul] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, re_rsmul] at hre
  have : (qf (rho v) y).re = c * v (((1 / c : ℝ) : ℂ) • P) := by
    rw [hre]; field_simp
  rw [this]; positivity

end Density

/-- **Busch's theorem (Gleason for effects), finite dimension, any `n` including `n = 2`.**
Every generalized probability measure on effects (nonnegative, normalized, additive whenever the
sum is still an effect) is given by the Born rule `v E = tr(ρ E)` for a density matrix `ρ`
(positive semidefinite, trace one). -/
theorem busch {v : Mat → ℝ} (hv : GenProb v) :
    ∃ ρ : Mat, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ E : Mat, IsEffect E → (ρ * E).trace = v E :=
  ⟨rho v, rho_posSemidef hv, rho_trace hv, fun E hE => by
    rw [← LC_eq_trace hv, LC_hermitian hv hE.hermitian, L_effect hv hE]⟩

theorem trace_mul_psd_nonneg {ρ E : Mat} (hρ : ρ.PosSemidef) (hE : E.PosSemidef) :
    0 ≤ (ρ * E).trace := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  set S := CFC.sqrt ρ
  have hS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ h0
  have hSa : Sᴴ = S := (CFC.sqrt_nonneg ρ).isSelfAdjoint
  have : (ρ * E).trace = (Sᴴ * E * S).trace := by
    rw [← hS, hSa, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  exact (hE.conjTranspose_mul_mul_same S).trace_nonneg

/-- Conversely, the Born rule is a generalized probability measure on effects. -/
theorem born_genProb {ρ : Mat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    GenProb (fun E => ((ρ * E).trace).re) where
  nonneg E hE := (Complex.nonneg_iff.mp (trace_mul_psd_nonneg hρ hE.1)).1
  normalized := by simp [htr]
  additive E F _ _ _ := by simp [Matrix.mul_add, trace_add]

/-- **Busch's theorem as a characterization**: `v` is a generalized probability measure on
effects iff it is given on effects by the Born rule for some density matrix. -/
theorem busch_iff (v : Mat → ℝ) :
    GenProb v ↔ ∃ ρ : Mat, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ E : Mat, IsEffect E → v E = ((ρ * E).trace).re := by
  constructor
  · intro hv
    obtain ⟨ρ, hρ, htr, h⟩ := busch hv
    exact ⟨ρ, hρ, htr, fun E hE => by rw [h E hE, Complex.ofReal_re]⟩
  · rintro ⟨ρ, hρ, htr, h⟩
    have hb := born_genProb hρ htr
    exact ⟨fun E hE => (h E hE).symm ▸ hb.nonneg E hE,
      by rw [h 1 isEffect_one]; exact hb.normalized,
      fun E F hE hF hEF => by
        rw [h _ hEF, h _ hE, h _ hF]; exact hb.additive E F hE hF hEF⟩

end BuschGleason

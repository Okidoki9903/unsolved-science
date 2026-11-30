import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

open Filter MeasureTheory Complex
open scoped Topology ComplexConjugate Polynomial BigOperators

namespace ChebyshevOrthogonality

noncomputable section

/-- The monic basis specifying the coefficient norm. -/
def T (n : ℕ) (z : ℂ) : ℂ := if n = 1 ∨ n = 2 then z^n - 1 else z^n

open Polynomial

def Tpoly (n : ℕ) : ℂ[X] := if n = 1 ∨ n = 2 then X^n - 1 else X^n

theorem Tpoly_eval (n : ℕ) (z : ℂ) : (Tpoly n).eval z = T n z := by
  by_cases h : n = 1 ∨ n = 2 <;> simp [Tpoly, T, h]

def shift (P : ℂ[X]) : ℂ[X] := P + C (P.coeff 1 + P.coeff 2)

theorem shift_Tpoly (n : ℕ) : shift (Tpoly n) = X^n := by
  by_cases hn : n = 1 ∨ n = 2
  · rcases hn with rfl | rfl <;>
      norm_num [shift, Tpoly, Polynomial.coeff_one, coeff_X_pow, Polynomial.coeff_X]
  · have h₁ : 1 ≠ n := by omega
    have h₂ : 2 ≠ n := by omega
    simp [shift, Tpoly, hn, h₁, h₂, coeff_X_pow]

theorem shift_injective : Function.Injective shift := by
  intro P Q h
  have hc₁ := congrArg (fun K : ℂ[X] => K.coeff 1) h
  have hc₂ := congrArg (fun K : ℂ[X] => K.coeff 2) h
  have h₁ : P.coeff 1 = Q.coeff 1 := by simpa [shift, coeff_add] using hc₁
  have h₂ : P.coeff 2 = Q.coeff 2 := by simpa [shift, coeff_add] using hc₂
  simpa [shift, h₁, h₂] using h

def q (P : ℂ[X]) : ℝ := ∑ i ∈ (shift P).support, ‖(shift P).coeff i‖

theorem shift_add (P Q : ℂ[X]) : shift (P + Q) = shift P + shift Q := by
  simp only [shift, coeff_add, map_add]
  abel

theorem shift_smul (c : ℂ) (P : ℂ[X]) : shift (c • P) = c • shift P := by
  ext i
  by_cases hi : i = 0 <;>
    simp [shift, coeff_C, smul_eq_mul, hi]

theorem q_nonneg (P : ℂ[X]) : 0 ≤ q P := by
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem q_eq_zero (P : ℂ[X]) : q P = 0 ↔ P = 0 := by
  constructor
  · intro hq
    apply shift_injective
    ext i
    simp only [shift, coeff_zero, map_zero, add_zero] at *
    by_contra hz
    have hi := mem_support_iff.mpr hz
    have hl := Finset.single_le_sum (f := fun j => ‖(P + C (P.coeff 1 + P.coeff 2)).coeff j‖)
      (fun _ _ => norm_nonneg _) hi
    change (∑ j ∈ (P + C (P.coeff 1 + P.coeff 2)).support, ‖(P + C (P.coeff 1 + P.coeff 2)).coeff j‖) = 0 at hq
    rw [hq] at hl
    exact (not_lt_of_ge hl) (norm_pos_iff.mpr hz)
  · rintro rfl
    simp [q, shift]

theorem q_triangle (P Q : ℂ[X]) : q (P + Q) ≤ q P + q Q := by
  let S := (shift P).support ∪ (shift Q).support
  have hsum (K : ℂ[X]) (hK : (shift K).support ⊆ S) :
      q K = ∑ i ∈ S, ‖(shift K).coeff i‖ := by
    exact Finset.sum_subset hK (fun i _ hi => by
      rw [notMem_support_iff.mp hi, norm_zero])
  have h₁ : (shift P).support ⊆ S := Finset.subset_union_left
  have h₂ : (shift Q).support ⊆ S := Finset.subset_union_right
  have h₃ : (shift (P + Q)).support ⊆ S := by
    rw [shift_add]
    exact support_add
  rw [hsum _ h₁, hsum _ h₂, hsum _ h₃, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [shift_add, coeff_add]
  exact norm_add_le ..

theorem q_homogeneous (c : ℂ) (P : ℂ[X]) : q (c • P) = ‖c‖ * q P := by
  by_cases hc : c = 0
  · subst c
    simp [q, shift]
  have he : (c • shift P).support = (shift P).support := by
    ext i
    simp [mem_support_iff, smul_eq_mul, hc]
  unfold q
  rw [shift_smul, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, norm_mul]

theorem q_Tpoly (n : ℕ) : q (Tpoly n) = 1 := by
  simp [q, shift_Tpoly, coeff_X_pow]

theorem Tpoly_monic (n : ℕ) : (Tpoly n).Monic := by
  by_cases hn : n = 1 ∨ n = 2
  · have hp : (X^n : ℂ[X]).Monic := monic_X_pow n
    have hpos : 0 < n := by omega
    have hd : (1 : ℂ[X]).degree < (X^n : ℂ[X]).degree := by
      simpa [degree_X_pow] using hpos
    simpa [Tpoly, hn] using hp.sub_of_left hd
  · simp [Tpoly, hn]

theorem Tpoly_degree (n : ℕ) : (Tpoly n).natDegree = n := by
  by_cases hn : n = 1 ∨ n = 2
  · have hd : (1 : ℂ[X]).natDegree < (X^n : ℂ[X]).natDegree := by simp; omega
    simpa [Tpoly, hn] using natDegree_sub_eq_left_of_natDegree_lt hd
  · simp [Tpoly, hn]

theorem q_monic_minimum (P : ℂ[X]) (hp : P.Monic) (n : ℕ) (hd : P.natDegree = n) :
    1 ≤ q P ∧ (q P = 1 → P = Tpoly n) := by
  have hpcoeff := hp.coeff_natDegree
  rw [hd] at hpcoeff
  have hshift : (shift P).coeff n = 1 := by
    by_cases hn : n = 0
    · subst n
      have hz : P.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hz₂ : P.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [shift, hz, hz₂, hpcoeff]
    · simp [shift, coeff_C, hn, hpcoeff]
  have hmem : n ∈ (shift P).support := by simp [mem_support_iff, hshift]
  have hmin : 1 ≤ q P := by
    unfold q
    simpa [hshift] using
      (Finset.single_le_sum (f := fun i => ‖(shift P).coeff i‖)
        (fun _ _ => norm_nonneg _) hmem)
  refine ⟨hmin, ?_⟩
  intro heq
  apply shift_injective
  rw [shift_Tpoly]
  ext i
  by_cases hi : i = n
  · subst i
    simp [hshift, coeff_X_pow]
  · simp only [coeff_X_pow, ite_eq_right hi]
    by_contra hz
    have himem : i ∈ (shift P).support := mem_support_iff.mpr hz
    have hie : i ∈ (shift P).support.erase n := Finset.mem_erase.mpr ⟨hi, himem⟩
    have hpos : 0 < ‖(shift P).coeff i‖ := norm_pos_iff.mpr hz
    have hs := Finset.sum_erase_add
      (s := (shift P).support) (f := fun j => ‖(shift P).coeff j‖) hmem
    have hin := Finset.single_le_sum (f := fun j => ‖(shift P).coeff j‖)
      (fun _ _ => norm_nonneg _) hie
    change q P = 1 at heq
    unfold q at heq
    rw [heq, hshift, norm_one] at hs
    linarith

def Orthogonal (μ : Measure ℂ) : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j → i ≠ j → (∫ z, T i z * conj (T j z) ∂μ) = 0

theorem angular_moments (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 < R) (hbounded : ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (horth : Orthogonal μ) (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (∫ z : ℂ, z^k * (‖z‖ ^ 2 : ℂ)^j ∂μ) = 0 := by
  let t (z : ℂ) : ℝ := (‖z‖ / R)^2
  let G (n j : ℕ) (z : ℂ) : ℂ := z^k * (t z : ℂ)^j * ((1-t z : ℝ) : ℂ)^n
  let J (j : ℕ) : ℂ := ∫ z, G 0 j z ∂μ
  have ht₀ (z : ℂ) : 0 ≤ t z := sq_nonneg _
  have ht₁ (z : ℂ) (hz : ‖z‖ ≤ R) : t z ≤ 1 := by
    have h : 0 ≤ ‖z‖ / R := by positivity
    have hh : ‖z‖ / R ≤ 1 := (div_le_one hR).2 hz
    simpa [t] using pow_le_pow_left₀ h hh 2
  have hcontinuous (n j : ℕ) : Continuous (G n j) := by
    unfold G t
    fun_prop
  have hGbound (n j : ℕ) : ∀ᵐ z ∂μ, ‖G n j z‖ ≤ R^k := by
    filter_upwards [hbounded] with z hz
    have hx := ht₀ z
    have hy := ht₁ z hz
    have h₁ : (t z)^j ≤ 1 := pow_le_one₀ hx hy
    have h₂ : (1-t z)^n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hy) (by linarith)
    simp only [G, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr hy)]
    calc
      ‖z‖^k * (t z)^j * (1-t z)^n ≤ ‖z‖^k * 1 * 1 := by gcongr
      _ ≤ R^k := by simpa using pow_le_pow_left₀ (norm_nonneg z) hz k
  have hInt (n j : ℕ) : Integrable (G n j) μ :=
    (integrable_const (R^k)).mono' (hcontinuous n j).aestronglyMeasurable (hGbound n j)
  have hscale (j : ℕ) :
      J j = (∫ z : ℂ, z^k * (‖z‖ ^ 2 : ℂ)^j ∂μ) * (((R : ℂ)^2)⁻¹)^j := by
    have heq (z : ℂ) :
        G 0 j z = (z^k * (‖z‖ ^ 2 : ℂ)^j) * (((R : ℂ)^2)⁻¹)^j := by
      simp [G, t, div_eq_mul_inv, mul_pow, mul_assoc]
    simp_rw [J, heq, integral_mul_const]
  have htail (j : ℕ) (hj : 3 ≤ j) : J j = 0 := by
    have h := horth (k+j) j (by omega) (by omega) (by omega)
    simp only [T, ite_eq_right (show ¬(k+j=1 ∨ k+j=2) by omega),
      ite_eq_right (show ¬(j=1 ∨ j=2) by omega)] at h
    have he (z : ℂ) : z^(k+j) * conj (z^j) = z^k * (‖z‖ ^ 2 : ℂ)^j := by
      rw [map_pow, pow_add, mul_assoc, ← mul_pow, Complex.mul_conj']
    simp_rw [he] at h
    rw [hscale, h, zero_mul]
  have hlim (j : ℕ) : ∀ᵐ z ∂μ, Tendsto (fun n => G n j z) atTop (𝓝 0) := by
    filter_upwards [hbounded] with z hz
    by_cases hz0 : z = 0
    · have hkn : k ≠ 0 := by omega
      subst z
      simp [G, hkn]
    · have hp : 0 < t z := by dsimp [t]; positivity
      have hl : |1-t z| < 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (ht₁ z hz))]
        linarith
      have hpw := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl
      have hc : Tendsto (fun n => (((1-t z)^n : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hpw
      have hzconst : Tendsto (fun _ : ℕ => z^k * (t z : ℂ)^j) atTop
          (𝓝 (z^k * (t z : ℂ)^j)) := tendsto_const_nhds
      simpa [G] using hzconst.mul hc
  have descend (m : ℕ) (hupper : ∀ j, m+1 ≤ j → J j = 0) :
      ∀ j, m ≤ j → J j = 0 := by
    intro j hj
    by_cases heq : m = j
    · subst j
      have hG (n j : ℕ) (hj : m ≤ j) : (∫ z, G n j z ∂μ) = J j := by
        induction n generalizing j with
        | zero => rfl
        | succ n ih =>
          have heq (z : ℂ) : G (n+1) j z = G n j z - G n (j+1) z := by
            simp only [G, Complex.ofReal_sub, Complex.ofReal_one, pow_succ]
            ring
          simp_rw [heq]
          rw [integral_sub (hInt n j) (hInt n (j+1)), ih j hj, ih (j+1) (by omega),
            hupper (j+1) (by omega), sub_zero]
      have htend := tendsto_integral_of_dominated_convergence (μ := μ)
        (F := fun n => G n m) (f := fun _ => (0 : ℂ)) (fun _ => R^k)
        (fun n => (hcontinuous n m).aestronglyMeasurable) (integrable_const (R^k))
        (fun n => hGbound n m) (hlim m)
      simp only [hG _ m le_rfl, integral_zero] at htend
      exact tendsto_nhds_unique tendsto_const_nhds htend
    · exact hupper j (by omega)
  have hall := descend 0 (descend 1 (descend 2 htail))
  have hzero : J j = 0 := hall j (Nat.zero_le j)
  rw [hscale, mul_eq_zero] at hzero
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hR
  exact hzero.resolve_right (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hRC)))

theorem no_bounded_orthogonality (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 < R) (hbounded : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ¬ Orthogonal μ := by
  intro h
  have hm₁ := angular_moments μ R hR hbounded h 1 (by omega) 0
  have hm₂ := angular_moments μ R hR hbounded h 2 (by omega) 0
  have hm₃ := angular_moments μ R hR hbounded h 1 (by omega) 1
  simp at hm₁ hm₂ hm₃
  have hm₄ : (∫ z : ℂ, conj z ∂μ) = 0 := by rw [integral_conj, hm₁, map_zero]
  have hm₅ : (∫ z : ℂ, z^2 * conj z ∂μ) = 0 := by
    simpa [pow_two, mul_assoc, Complex.mul_conj'] using hm₃
  have hpow (i : ℕ) : Integrable (fun z : ℂ => z^i) μ := by
    refine (integrable_const (R^i)).mono' (by fun_prop) ?_
    filter_upwards [hbounded] with z hz
    simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg z) hz i
  have hi : Integrable (fun z : ℂ => conj z) μ := by
    refine (integrable_const R).mono' (by fun_prop) ?_
    filter_upwards [hbounded] with z hz
    simpa using hz
  have hj : Integrable (fun z : ℂ => z^2 * conj z) μ := by
    refine (integrable_const (R^3)).mono' (by fun_prop) ?_
    filter_upwards [hbounded] with z hz
    simpa [norm_mul, Complex.norm_conj, norm_pow, pow_succ] using
      pow_le_pow_left₀ (norm_nonneg z) hz 3
  have he (z : ℂ) :
      T 2 z * conj (T 1 z) = (z^2 * conj z - z^2) - conj z + 1 := by
    norm_num [T]
    ring
  have hc := h 2 1 (by omega) (by omega) (by omega)
  simp_rw [he] at hc
  have hadd := integral_add ((hj.sub (hpow 2)).sub hi) (integrable_const (1 : ℂ))
  have hsub := integral_sub (hj.sub (hpow 2)) hi
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_sub hj (hpow 2), hm₅, hm₂, hm₄, integral_const] at hc
  simp at hc

theorem no_compact_orthogonality (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {K : Set ℂ} (hk : IsCompact K) (hfull : ∀ᵐ z ∂μ, z ∈ K) :
    ¬ Orthogonal μ := by
  obtain ⟨R,hR,hRK⟩ := hk.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℂ)
  apply no_bounded_orthogonality μ R hR
  filter_upwards [hfull] with z hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hRK hz

/-- The positive-degree Chebyshev polynomials cannot be pairwise orthogonal. -/
theorem no_measure_for_minimizers (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {K : Set ℂ} (hk : IsCompact K) (hfull : ∀ᵐ z ∂μ, z ∈ K) :
    ¬ ∀ P Q : ℂ[X], P.Monic → Q.Monic → q P = 1 → q Q = 1 →
      0 < P.natDegree → 0 < Q.natDegree → P.natDegree ≠ Q.natDegree →
      (∫ z, P.eval z * conj (Q.eval z) ∂μ) = 0 := by
  intro h
  apply no_compact_orthogonality μ hk hfull
  intro i j hi hj hij
  have hi' : 0 < (Tpoly i).natDegree := by simpa only [Tpoly_degree] using hi
  have hj' : 0 < (Tpoly j).natDegree := by simpa only [Tpoly_degree] using hj
  have hdeg : (Tpoly i).natDegree ≠ (Tpoly j).natDegree := by
    simpa only [Tpoly_degree] using hij
  simpa only [Tpoly_eval] using h (Tpoly i) (Tpoly j) (Tpoly_monic i)
    (Tpoly_monic j) (q_Tpoly i) (q_Tpoly j) hi' hj' hdeg

end

end ChebyshevOrthogonality

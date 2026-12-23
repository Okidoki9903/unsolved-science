import Mathlib

/-!
# Exponential Wilker-type inequality: two of the four constants of Chen–Ge (2021)

Formalization of part of the published answer in

  Chen Shiping, Ge Xinyu, *A solution to an open problem for Wilker-type inequalities*,
  J. Math. Inequal. 15 (1) (2021), 59–65, doi:10.7153/jmi-2021-15-06.

The open problem (Kuang, *Applied Inequalities*, quoted as (5) in the paper): for
`x ∈ (0, π/2)`, find the best constants `c₁, c₂` with
`c₁ x^{3a} tan x < (sin x / x)^{2a} + (tan x / x)^a - 2 < c₂ x^{3a} tan x`.

Theorem 4 of the paper: for `0 < a ≤ 1` the best constants are `0` and `8/45`; for `a > 1` the
best `c₁` is `16/π⁴` and no `c₂` exists.

This file proves (with explicit witnesses, not the paper's limits, and without the paper's
Theorem 3):

* `chenGe_lemma1` : the paper's Lemma 1, `sin² x tan x / x³ > 1`, in the form
  `x³ cos x < sin³ x`.
* `wilkerExp_pos` : `(sin x / x)^{2a} + (tan x / x)^a - 2 > 0` for every `a > 0`
  (the paper's closing remark: Zhu's Theorem 2 holds for `a > 0`).
* `chenGe_c1_zero_best` : `0` is the greatest constant `c₁` valid for all `a ∈ (0, 1]`.
* `chenGe_no_c2` : for each `a > 1` no constant `c₂` exists.
* `c1_zero_best_of_lt_one` : per-exponent strengthening for each fixed `a ∈ (0, 1)`.

NOT formalized: the constant `8/45` (upper bound and sharpness) for `0 < a ≤ 1`, and the
constant `16/π⁴` for `a > 1`; both rest on the paper's Theorem 3 and on the cited Theorem 1
(Sumner–Jagers–Vowe–Anglesio).
-/

open Real Set

namespace ChenGeWilker

/-- The exponential Wilker expression `(sin x / x)^{2a} + (tan x / x)^a - 2`
(real powers; the bases are positive on `(0, π/2)`). -/
noncomputable def W (a x : ℝ) : ℝ :=
  (sin x / x) ^ (2 * a) + (tan x / x) ^ a - 2

/-- `c` is a valid lower constant for exponent `a`:
`c x^{3a} tan x < W a x` on `(0, π/2)`. -/
def LowerOK (a c : ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) (π / 2), c * x ^ (3 * a) * tan x < W a x

/-- `c` is a valid upper constant for exponent `a`:
`W a x < c x^{3a} tan x` on `(0, π/2)`. -/
def UpperOK (a c : ℝ) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) (π / 2), W a x < c * x ^ (3 * a) * tan x

lemma pi_div_two_lt_two : π / 2 < 2 := by
  have := pi_lt_four
  linarith

/-- `cos x ≤ 1 - x²/2 + x⁴/24 - x⁶/1152` for `0 ≤ x`, `x² ≤ 24`,
via `cos x = 1 - 2 sin² (x/2)` and `sin y ≥ y - y³/6`. -/
lemma cos_le_poly {x : ℝ} (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ 24) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 1152 := by
  have hc : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (x / 2)
    have e : 2 * (x / 2) = x := by ring
    rw [e] at h
    exact h
  have hsc := Real.sin_sq_add_cos_sq (x / 2)
  have hs : x / 2 - (x / 2) ^ 3 / 6 ≤ sin (x / 2) := Real.sin_ge_sub_cube (by linarith)
  have hp : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have e : x / 2 - (x / 2) ^ 3 / 6 = x / 48 * (24 - x ^ 2) := by ring
    rw [e]
    apply mul_nonneg
    · linarith
    · linarith
  have hsq := mul_le_mul hs hs hp (hp.trans hs)
  have e2 : (x / 2 - (x / 2) ^ 3 / 6) * (x / 2 - (x / 2) ^ 3 / 6)
      = x ^ 2 / 4 - x ^ 4 / 48 + x ^ 6 / 2304 := by ring
  rw [e2] at hsq
  nlinarith

/-- **Lemma 1** of the paper, `sin² x tan x / x³ > 1` on `(0, π/2)`, in the
equivalent form `x³ cos x < sin³ x`. -/
theorem chenGe_lemma1 {x : ℝ} (hx0 : 0 < x) (hx1 : x < π / 2) :
    x ^ 3 * cos x < sin x ^ 3 := by
  have hx2 : x < 2 := lt_trans hx1 pi_div_two_lt_two
  have hxx : x ^ 2 < 4 := by nlinarith
  have hcos := cos_le_poly hx0.le (by linarith)
  have hsin : x - x ^ 3 / 6 < sin x := Real.sin_gt_sub_cube hx0
  have hp : 0 < x - x ^ 3 / 6 := by
    have e : x - x ^ 3 / 6 = x / 6 * (6 - x ^ 2) := by ring
    rw [e]
    apply mul_pos
    · linarith
    · linarith
  have hx3 : 0 < x ^ 3 := by positivity
  -- `x³ cos x ≤ x³ C`
  have h1 : x ^ 3 * cos x ≤ x ^ 3 * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 1152) :=
    mul_le_mul_of_nonneg_left hcos hx3.le
  -- `x³ C < p³`
  have h2 : x ^ 3 * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 1152) < (x - x ^ 3 / 6) ^ 3 := by
    have e : (x - x ^ 3 / 6) ^ 3 - x ^ 3 * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 1152)
        = x ^ 7 * (1 / 24 - 13 * x ^ 2 / 3456) := by ring
    have h7 : 0 < x ^ 7 := by positivity
    have hq : 0 < 1 / 24 - 13 * x ^ 2 / 3456 := by linarith
    have := mul_pos h7 hq
    linarith
  -- `p³ < sin³ x`
  have h3 : (x - x ^ 3 / 6) ^ 3 < sin x ^ 3 := by
    have hs0 : 0 < sin x := lt_trans hp hsin
    have e : sin x ^ 3 - (x - x ^ 3 / 6) ^ 3
        = (sin x - (x - x ^ 3 / 6)) *
          (sin x ^ 2 + sin x * (x - x ^ 3 / 6) + (x - x ^ 3 / 6) ^ 2) := by ring
    have hd : 0 < sin x - (x - x ^ 3 / 6) := by linarith
    have hq : 0 < sin x ^ 2 + sin x * (x - x ^ 3 / 6) + (x - x ^ 3 / 6) ^ 2 := by positivity
    have := mul_pos hd hq
    linarith
  linarith

/-- Lemma 1 in the paper's own form: `sin² x · tan x / x³ > 1`. -/
theorem chenGe_lemma1' {x : ℝ} (hx0 : 0 < x) (hx1 : x < π / 2) :
    1 < (sin x / x) ^ 2 * (tan x / x) := by
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hx3 : 0 < x ^ 3 * cos x := by positivity
  have e : (sin x / x) ^ 2 * (tan x / x) = sin x ^ 3 / (x ^ 3 * cos x) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  rw [e, one_lt_div hx3]
  exact chenGe_lemma1 hx0 hx1

/-- Positivity of the exponential Wilker expression for every `a > 0`
(the paper's closing remark extending Zhu's Theorem 2 from `a ≥ 1` to `a > 0`). -/
theorem wilkerExp_pos {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < π / 2) :
    0 < W a x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have ht : 0 < tan x := tan_pos_of_pos_of_lt_pi_div_two hx0 hx1
  have hu : 0 < sin x / x := div_pos hs hx0
  have hv : 0 < tan x / x := div_pos ht hx0
  have hA : (sin x / x) ^ (2 * a) = ((sin x / x) ^ 2) ^ a := by
    rw [Real.rpow_mul hu.le, Real.rpow_two]
  set A := (sin x / x) ^ (2 * a) with hAdef
  set B := (tan x / x) ^ a with hBdef
  have hA0 : 0 < A := Real.rpow_pos_of_pos hu _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hv _
  have hAB : 1 < A * B := by
    rw [hA, hBdef, ← Real.mul_rpow (by positivity) hv.le]
    exact Real.one_lt_rpow (chenGe_lemma1' hx0 hx1) ha
  have : 2 < A + B := by nlinarith [sq_nonneg (A - B)]
  show 0 < A + B - 2
  linarith

/-- `tan 1 < 2`. -/
lemma tan_one_lt_two : tan 1 < 2 := by
  have hc0 : 0 < cos 1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have hc : 1 - (1 : ℝ) ^ 2 / 2 ≤ cos 1 := Real.one_sub_sq_div_two_le_cos
  have hs : sin 1 < 1 := Real.sin_lt one_pos
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hc0]
  linarith

/-- Sharpness of `c₁ = 0` for a fixed exponent `a ∈ (0, 1)`: every positive constant fails,
witnessed by `x = arctan T` with `T` large (the paper argues with a limit instead). -/
theorem exists_lt_of_lt_one {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c) :
    ∃ x ∈ Ioo (0 : ℝ) (π / 2), W a x < c * x ^ (3 * a) * tan x := by
  set T : ℝ := max 2 ((2 / c) ^ (1 / (1 - a))) with hTdef
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  refine ⟨arctan T, ⟨arctan_pos.2 hT0, arctan_lt_pi_div_two T⟩, ?_⟩
  set x := arctan T with hxdef
  have hx0 : 0 < x := arctan_pos.2 hT0
  have hx1 : x < π / 2 := arctan_lt_pi_div_two T
  have htan : tan x = T := tan_arctan T
  -- `x > 1`
  have hx_one : 1 < x := by
    have h1 : arctan (tan 1) = 1 :=
      arctan_tan (by linarith [pi_pos]) (by linarith [pi_gt_three])
    have h2 : arctan (tan 1) < arctan T := arctan_lt_arctan_iff.2 (by linarith [tan_one_lt_two])
    rw [h1] at h2
    exact h2
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  -- the first term is at most 1
  have hA : (sin x / x) ^ (2 * a) ≤ 1 := by
    apply Real.rpow_le_one (div_pos hs hx0).le
    · rw [div_le_one hx0]
      exact Real.sin_le hx0.le
    · linarith
  -- the second term is at most `T^a`
  have hB : (tan x / x) ^ a ≤ T ^ a := by
    rw [htan]
    apply Real.rpow_le_rpow (div_pos hT0 hx0).le _ ha0.le
    rw [div_le_iff₀ hx0]
    nlinarith
  -- `T^(1-a) ≥ 2/c`
  have hT1a : 2 / c ≤ T ^ (1 - a) := by
    have hpos : 0 < 2 / c := div_pos two_pos hc
    have e : ((2 / c) ^ (1 / (1 - a))) ^ (1 - a) = 2 / c := by
      rw [← Real.rpow_mul hpos.le]
      have : 1 / (1 - a) * (1 - a) = 1 := by
        field_simp [show (1 - a) ≠ 0 by linarith]
      rw [this, Real.rpow_one]
    calc 2 / c = ((2 / c) ^ (1 / (1 - a))) ^ (1 - a) := e.symm
      _ ≤ T ^ (1 - a) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) (le_max_right _ _) (by linarith)
  -- `T^(a-1) ≤ c/2`
  have hTa1 : T ^ (a - 1) ≤ c / 2 := by
    have e : T ^ (a - 1) = (T ^ (1 - a))⁻¹ := by
      rw [← Real.rpow_neg hT0.le]
      congr 1
      ring
    rw [e]
    have hpos : 0 < 2 / c := div_pos two_pos hc
    have := inv_anti₀ hpos hT1a
    rw [inv_div] at this
    exact this
  have hTa : T ^ a = T ^ (a - 1) * T := by
    rw [Real.rpow_sub_one hT0.ne']
    field_simp
  have hxa : 1 ≤ x ^ (3 * a) := Real.one_le_rpow hx_one.le (by linarith)
  -- assemble
  have key : T ^ a < c * x ^ (3 * a) * T := by
    rw [hTa]
    have h1 : T ^ (a - 1) * T ≤ c / 2 * T := mul_le_mul_of_nonneg_right hTa1 hT0.le
    have h2 : c * T ≤ c * x ^ (3 * a) * T := by
      have := mul_le_mul_of_nonneg_left hxa hc.le
      nlinarith
    nlinarith
  show (sin x / x) ^ (2 * a) + (tan x / x) ^ a - 2 < c * x ^ (3 * a) * tan x
  rw [htan] at hB ⊢
  linarith

/-- **Theorem 4, case `0 < a ≤ 1`, constant `c₁`** (uniform reading): `0` is the greatest
constant `c₁` such that `c₁ x^{3a} tan x < W a x` for all `a ∈ (0, 1]` and all `x ∈ (0, π/2)`. -/
theorem chenGe_c1_zero_best :
    IsGreatest {c : ℝ | ∀ a ∈ Ioc (0 : ℝ) 1, LowerOK a c} 0 := by
  constructor
  · intro a ha x hx
    have := wilkerExp_pos ha.1 hx.1 hx.2
    simpa using this
  · intro c hc
    by_contra hneg0
    have hneg : 0 < c := not_le.mp hneg0
    obtain ⟨x, hx, hlt⟩ :=
      exists_lt_of_lt_one (a := 1 / 2) (by norm_num) (by norm_num) hneg
    have := hc (1 / 2) ⟨by norm_num, by norm_num⟩ x hx
    linarith

/-- Per-exponent strengthening (not stated this way in the paper): for each fixed
`a ∈ (0, 1)`, `0` is the greatest valid lower constant. (At `a = 1` this fails: there the best
constant is `16/π⁴` by the cited Theorem 1.) -/
theorem c1_zero_best_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsGreatest {c : ℝ | LowerOK a c} 0 := by
  constructor
  · intro x hx
    have := wilkerExp_pos ha0 hx.1 hx.2
    simpa using this
  · intro c hc
    by_contra hneg0
    have hneg : 0 < c := not_le.mp hneg0
    obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_one ha0 ha1 hneg
    have := hc x hx
    linarith

/-- **Theorem 4, case `a > 1`, constant `c₂`**: for each `a > 1` there is no constant `c₂` with
`W a x < c₂ x^{3a} tan x` on `(0, π/2)`. Witness: `x = arctan T` with `T` large. -/
theorem chenGe_no_c2 {a : ℝ} (ha : 1 < a) : ¬ ∃ c : ℝ, UpperOK a c := by
  rintro ⟨c, hc⟩
  have ha0 : 0 < a := by linarith
  set K : ℝ := max c 0 * (2 : ℝ) ^ (3 * a) with hKdef
  have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos two_pos a
  have hK0 : 0 ≤ K := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)
  set M : ℝ := (2 : ℝ) ^ a * (K + 2) + 1 with hMdef
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (2 : ℝ) ^ a * (K + 2) := mul_nonneg h2a.le (by linarith)
    linarith
  set T : ℝ := M ^ (1 / (a - 1)) with hTdef
  have hT1 : 1 ≤ T := Real.one_le_rpow hM1 (by
    apply div_nonneg one_pos.le
    linarith)
  have hT0 : 0 < T := by linarith
  have hTM : T ^ (a - 1) = M := by
    rw [hTdef, ← Real.rpow_mul (by linarith)]
    have : 1 / (a - 1) * (a - 1) = 1 := by
      field_simp [show (a - 1) ≠ 0 by linarith]
    rw [this, Real.rpow_one]
  have hTa : T ^ a = M * T := by
    have e := Real.rpow_sub_one hT0.ne' a
    rw [hTM] at e
    field_simp at e
    linarith
  set x := arctan T with hxdef
  have hx0 : 0 < x := arctan_pos.2 hT0
  have hx1 : x < π / 2 := arctan_lt_pi_div_two T
  have hx2 : x < 2 := lt_trans hx1 pi_div_two_lt_two
  have htan : tan x = T := tan_arctan T
  have hcx := hc x ⟨hx0, hx1⟩
  -- right-hand side bound: `c x^{3a} T ≤ K T`
  have hxa : x ^ (3 * a) ≤ (2 : ℝ) ^ (3 * a) :=
    Real.rpow_le_rpow hx0.le hx2.le (by linarith)
  have hR : c * x ^ (3 * a) * tan x ≤ K * T := by
    rw [htan]
    have hxa0 : 0 ≤ x ^ (3 * a) := Real.rpow_nonneg hx0.le _
    have h1 : c * x ^ (3 * a) ≤ max c 0 * x ^ (3 * a) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hxa0
    have h2 : max c 0 * x ^ (3 * a) ≤ K :=
      mul_le_mul_of_nonneg_left hxa (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hT0.le
    linarith
  -- left-hand side bound: `W a x ≥ (T/2)^a - 2 = M T / 2^a - 2`
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hA0 : 0 ≤ (sin x / x) ^ (2 * a) := Real.rpow_nonneg (div_pos hs hx0).le _
  have hB : (T / 2) ^ a ≤ (tan x / x) ^ a := by
    rw [htan]
    apply Real.rpow_le_rpow (by positivity) _ ha0.le
    exact div_le_div_of_nonneg_left hT0.le hx0 hx2.le
  have hB2 : (T / 2) ^ a = M * T / (2 : ℝ) ^ a := by
    rw [Real.div_rpow hT0.le (by norm_num), hTa]
  have hMT : (K + 2) * T < M * T / (2 : ℝ) ^ a := by
    rw [lt_div_iff₀ h2a, hMdef]
    have : 0 < T * (2 : ℝ) ^ a := mul_pos hT0 h2a
    nlinarith
  have hW : W a x = (sin x / x) ^ (2 * a) + (tan x / x) ^ a - 2 := rfl
  have : K * T + 2 ≤ (K + 2) * T := by nlinarith
  linarith

/-- Satisfiability check: the hypotheses of every main theorem can hold. -/
example : (1 : ℝ) ∈ Ioo (0 : ℝ) (π / 2) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 :=
  ⟨⟨one_pos, by linarith [pi_gt_three]⟩, by norm_num, by norm_num, by norm_num⟩

example : 0 < W (1 / 2) 1 :=
  wilkerExp_pos (by norm_num) one_pos (by linarith [pi_gt_three])

example : (1 : ℝ) ^ 3 * cos 1 < sin 1 ^ 3 :=
  chenGe_lemma1 one_pos (by linarith [pi_gt_three])

example : ¬ ∃ c : ℝ, UpperOK 2 c := chenGe_no_c2 (by norm_num)

example : IsGreatest {c : ℝ | LowerOK (1 / 2) c} 0 :=
  c1_zero_best_of_lt_one (by norm_num) (by norm_num)

end ChenGeWilker

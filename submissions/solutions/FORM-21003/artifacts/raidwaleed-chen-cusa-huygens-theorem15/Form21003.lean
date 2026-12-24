import Mathlib

/-!
# FORM-21003: Theorem 15 of Chen Shiping (2026) on the generalized Cusa–Huygens inequality

Source: Chen Shiping, *A solution to an open problem for generalized Cusa–Huygens inequality*,
Appl. Anal. Discrete Math. **20** (2026), 384–403, https://doi.org/10.2298/AADM260418028S.

Zhu's open problem (as restated by Chen, pp. 384–385): what is the largest range of `a` for which
inequality (2), `(sin x / x)^a < (2/3) (1 + cos^a x / 2)`, holds for all `x ∈ (0, π/2)`?
Chen's answer: exactly for `a < 0` or `a ≥ a₀ = ln(3/2) / ln(π/2)`.

## What is formalized here

* `theorem15`: Chen's Theorem 15. For `4/5 < a < a₀` there is a point of `(0, π/2)` where (2)
  holds strictly and a point where its reverse holds strictly; so neither (2) nor its reverse holds
  on all of `(0, π/2)` (`theorem15_neither`, `theorem15_neither_le`).
* `necessity`: the necessity half of the answer. If (2) holds for every `x ∈ (0, π/2)`, then
  `a < 0` or `a₀ ≤ a`.
* `CHrev_somewhere` (for `0 < a < a₀`) and `CH_somewhere` (for `4/5 < a ≤ 1`): the two halves
  of Theorem 15 on the ranges where their proofs work.
* `four_fifths_lt_a0`, `a0_lt_one`: `4/5 < a₀ < 1`, so the window of Theorem 15 is non-empty.
* `lemma6`: Chen's Lemma 6, `89/100 < a₀ < 9/10`.
* `remark_p390_upper_bound_false`: the bound `a₀ < 0.8967667651` stated on p. 390 is false.

## What is NOT formalized

Chen's Theorem 18 (for `a ≥ a₀`, (2) holds on all of `(0, π/2)`), i.e. the sufficiency half of
the answer, and the lemmas behind it. Zhu's earlier results (a < 0; the reverse of (2) for
`0 < a ≤ 4/5`) are not formalized either.

## Method

The paper shows `F(a, x) / x⁴ → a(5a − 4)/60` as `x → 0⁺`. Instead we prove the explicit bound
`F(a, x) ≥ x⁴ (a(5a − 4)/60 − x²/5)` for `0 ≤ a ≤ 1`, `0 < x`, `x² ≤ 1/2` (`F_ge`), from
polynomial Taylor bounds for `sin`, `cos`, `exp` and `log`. Near `π/2` we use, as the paper
does, `F(a, π/2) = 2 − 3 (2/π)^a < 0` for `0 < a < a₀`, and continuity.
-/

open Real Set

namespace Form21003

/-! ## Definitions -/

/-- The threshold `a₀ = ln(3/2) / ln(π/2)` of the paper. -/
noncomputable def a0 : ℝ := Real.log (3 / 2) / Real.log (π / 2)

/-- Inequality (2) of the paper at the point `x`: `(sin x / x)^a < (2/3) (1 + cos^a x / 2)`.
Powers are real powers (`Real.rpow`); for `x ∈ (0, π/2)` both bases are positive. -/
def CH (a x : ℝ) : Prop := (Real.sin x / x) ^ a < 2 / 3 * (1 + Real.cos x ^ a / 2)

/-- The reverse of inequality (2) at the point `x`. -/
def CHrev (a x : ℝ) : Prop := 2 / 3 * (1 + Real.cos x ^ a / 2) < (Real.sin x / x) ^ a

/-- The function `F(a, x) = 2 + cos^a x − 3 (sin x / x)^a` of Theorem 15. -/
noncomputable def F (a x : ℝ) : ℝ := 2 + Real.cos x ^ a - 3 * (Real.sin x / x) ^ a

theorem CH_iff (a x : ℝ) : CH a x ↔ 0 < F a x := by
  unfold CH F
  constructor <;> intro h <;> linarith

theorem CHrev_iff (a x : ℝ) : CHrev a x ↔ F a x < 0 := by
  unfold CHrev F
  constructor <;> intro h <;> linarith

/-! ## A comparison principle on `[0, ∞)` -/

/-- If `f 0 ≤ g 0` and `f' ≤ g'` on `(0, ∞)`, then `f ≤ g` on `[0, ∞)`. -/
theorem le_of_hasDerivAt_le {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h0 : f 0 ≤ g 0) (hd : ∀ t, 0 < t → f' t ≤ g' t) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ g x := by
  have hmono : MonotoneOn (fun t => g t - f t) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t - f' t) (convex_Ici 0)
    · intro t _
      exact ((hg t).sub (hf t)).continuousAt.continuousWithinAt
    · intro t _
      exact ((hg t).sub (hf t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact sub_nonneg.2 (hd t ht)
  have h : g 0 - f 0 ≤ g x - f x := hmono self_mem_Ici hx hx
  linarith

/-! ## Polynomial bounds for `sin`, `cos` and `exp` -/

theorem hasDerivAt_pow_two (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t :=
  (hasDerivAt_pow 2 t).congr_deriv (by norm_num)

theorem hasDerivAt_pow_three (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t :=
  (hasDerivAt_pow 3 t).congr_deriv (by norm_num)

theorem hasDerivAt_pow_four (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t :=
  (hasDerivAt_pow 4 t).congr_deriv (by norm_num)

theorem hasDerivAt_pow_five (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 5) (5 * t ^ 4) t :=
  (hasDerivAt_pow 5 t).congr_deriv (by norm_num)

theorem hasDerivAt_pow_six (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 6) (6 * t ^ 5) t :=
  (hasDerivAt_pow 6 t).congr_deriv (by norm_num)

/-- `sin x ≤ x` for `x ≥ 0`. -/
theorem sin_le_deg1 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x :=
  le_of_hasDerivAt_le (f := Real.sin) (g := fun t => t) (f' := Real.cos) (g' := fun _ => 1)
    (fun t => Real.hasDerivAt_sin t) (fun t => hasDerivAt_id' (x := t)) (by simp)
    (fun t _ => Real.cos_le_one t) hx

/-- `1 − x²/2 ≤ cos x` for `x ≥ 0`. -/
theorem cos_ge_deg2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x :=
  le_of_hasDerivAt_le (f := fun t => 1 - t ^ 2 / 2) (g := Real.cos)
    (f' := fun t => -(2 * t / 2)) (g' := fun t => -Real.sin t)
    (fun t => ((hasDerivAt_pow_two t).div_const 2).const_sub 1)
    (fun t => Real.hasDerivAt_cos t) (by norm_num)
    (fun t ht => by
      have := sin_le_deg1 ht.le
      show -(2 * t / 2) ≤ -Real.sin t
      linarith) hx

/-- `x − x³/6 ≤ sin x` for `x ≥ 0`. -/
theorem sin_ge_deg3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x :=
  le_of_hasDerivAt_le (f := fun t => t - t ^ 3 / 6) (g := Real.sin)
    (f' := fun t => 1 - 3 * t ^ 2 / 6) (g' := Real.cos)
    (fun t => (hasDerivAt_id' (x := t)).sub ((hasDerivAt_pow_three t).div_const 6))
    (fun t => Real.hasDerivAt_sin t) (by norm_num)
    (fun t ht => by
      have := cos_ge_deg2 ht.le
      show 1 - 3 * t ^ 2 / 6 ≤ Real.cos t
      linarith) hx

/-- `cos x ≤ 1 − x²/2 + x⁴/24` for `x ≥ 0`. -/
theorem cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
  le_of_hasDerivAt_le (f := Real.cos) (g := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24)
    (f' := fun t => -Real.sin t) (g' := fun t => -(2 * t / 2) + 4 * t ^ 3 / 24)
    (fun t => Real.hasDerivAt_cos t)
    (fun t => (((hasDerivAt_pow_two t).div_const 2).const_sub 1).add
      ((hasDerivAt_pow_four t).div_const 24))
    (by norm_num)
    (fun t ht => by
      have := sin_ge_deg3 ht.le
      show -Real.sin t ≤ -(2 * t / 2) + 4 * t ^ 3 / 24
      linarith) hx

/-- `sin x ≤ x − x³/6 + x⁵/120` for `x ≥ 0`. -/
theorem sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 :=
  le_of_hasDerivAt_le (f := Real.sin) (g := fun t => t - t ^ 3 / 6 + t ^ 5 / 120)
    (f' := Real.cos) (g' := fun t => 1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120)
    (fun t => Real.hasDerivAt_sin t)
    (fun t => ((hasDerivAt_id' (x := t)).sub ((hasDerivAt_pow_three t).div_const 6)).add
      ((hasDerivAt_pow_five t).div_const 120))
    (by norm_num)
    (fun t ht => by
      have := cos_le_deg4 ht.le
      show Real.cos t ≤ 1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120
      linarith) hx

/-- `1 − x²/2 + x⁴/24 − x⁶/720 ≤ cos x` for `x ≥ 0`. -/
theorem cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x :=
  le_of_hasDerivAt_le (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) (g := Real.cos)
    (f' := fun t => -(2 * t / 2) + 4 * t ^ 3 / 24 - 6 * t ^ 5 / 720)
    (g' := fun t => -Real.sin t)
    (fun t => ((((hasDerivAt_pow_two t).div_const 2).const_sub 1).add
      ((hasDerivAt_pow_four t).div_const 24)).sub ((hasDerivAt_pow_six t).div_const 720))
    (fun t => Real.hasDerivAt_cos t)
    (by norm_num)
    (fun t ht => by
      have := sin_le_deg5 ht.le
      show -(2 * t / 2) + 4 * t ^ 3 / 24 - 6 * t ^ 5 / 720 ≤ -Real.sin t
      linarith) hx

/-- `exp (−t) ≤ 1 − t + t²/2` for `t ≥ 0`. -/
theorem exp_neg_le_deg2 {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 :=
  le_of_hasDerivAt_le (f := fun s => Real.exp (-s)) (g := fun s => 1 - s + s ^ 2 / 2)
    (f' := fun s => Real.exp (-s) * -1) (g' := fun s => -1 + 2 * s / 2)
    (fun s => (hasDerivAt_neg' (x := s)).exp)
    (fun s => ((hasDerivAt_id' (x := s)).const_sub 1).add ((hasDerivAt_pow_two s).div_const 2))
    (by norm_num)
    (fun s _ => by
      have := Real.add_one_le_exp (-s)
      show Real.exp (-s) * -1 ≤ -1 + 2 * s / 2
      linarith) ht

/-- `1 − t + t²/2 − t³/6 ≤ exp (−t)` for `t ≥ 0`. -/
theorem exp_neg_ge_deg3 {t : ℝ} (ht : 0 ≤ t) : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) :=
  le_of_hasDerivAt_le (f := fun s => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (g := fun s => Real.exp (-s))
    (f' := fun s => -1 + 2 * s / 2 - 3 * s ^ 2 / 6) (g' := fun s => Real.exp (-s) * -1)
    (fun s => (((hasDerivAt_id' (x := s)).const_sub 1).add
      ((hasDerivAt_pow_two s).div_const 2)).sub ((hasDerivAt_pow_three s).div_const 6))
    (fun s => (hasDerivAt_neg' (x := s)).exp)
    (by norm_num)
    (fun s hs => by
      have := exp_neg_le_deg2 hs.le
      show -1 + 2 * s / 2 - 3 * s ^ 2 / 6 ≤ Real.exp (-s) * -1
      linarith) ht

/-- `exp y ≤ 1 + y + y²/2` for `y ≤ 0`. -/
theorem exp_le_deg2 {y : ℝ} (hy : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  have h := exp_neg_le_deg2 (t := -y) (by linarith)
  rw [neg_neg] at h
  linarith [show (-y) ^ 2 = y ^ 2 by ring]

/-- `1 + y + y²/2 + y³/6 ≤ exp y` for `y ≤ 0`. -/
theorem exp_ge_deg3 {y : ℝ} (hy : y ≤ 0) : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have h := exp_neg_ge_deg3 (t := -y) (by linarith)
  rw [neg_neg] at h
  linarith [show (-y) ^ 2 = y ^ 2 by ring, show (-y) ^ 3 = -y ^ 3 by ring]

/-! ## The estimate near `0` -/

/-- The core estimate, with `z = x²`, `c = cos x`, `s = sin x / x` abstracted:
`2 + c^a − 3 s^a ≥ z² (a(5a − 4)/60 − z/5)` for `0 ≤ a ≤ 1` and `0 < z ≤ 1/2`. -/
theorem main_estimate {a z c s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 < z) (hz : z ≤ 1 / 2)
    (hc_lo : 1 - z / 2 + z ^ 2 / 24 - z ^ 3 / 720 ≤ c) (hc_hi : c ≤ 1 - z / 2 + z ^ 2 / 24)
    (hs_lo : 1 - z / 6 ≤ s) (hs_hi : s ≤ 1 - z / 6 + z ^ 2 / 120) :
    z ^ 2 * (a * (5 * a - 4) / 60 - z / 5) ≤ 2 + c ^ a - 3 * s ^ a := by
  have hz2 : 0 < z ^ 2 := pow_pos hz0 2
  have hz3 : 0 < z ^ 3 := pow_pos hz0 3
  -- monomial comparisons on `(0, 1/2]`
  have hzz : z ^ 2 ≤ z / 2 := by nlinarith [mul_le_mul_of_nonneg_left hz hz0.le]
  have hzzz : z ^ 3 ≤ z ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hz hz2.le]
  have hc : 0 < c := by linarith
  have hs : 0 < s := by linarith
  -- lower bound for `log c`
  have hP_lo : -(z / 2 + z ^ 2 / 12 + z ^ 3 / 10) ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc]
    have hpl : -(z / 2 + z ^ 2 / 12 + z ^ 3 / 10) ≤ 0 := by linarith
    have h1 := exp_le_deg2 hpl
    have hb : 0 ≤ 41 / 720 - 77 / 1440 * z - z ^ 2 / 120 - z ^ 3 / 200 := by linarith
    have key := mul_nonneg hz3.le hb
    linarith [key, h1, hc_lo]
  -- upper bound for `log c`
  have hP_hi : Real.log c ≤ -z / 2 + z ^ 2 / 24 := by
    have := Real.log_le_sub_one_of_pos hc
    linarith
  -- upper bound for `log s`
  have hQ_hi : Real.log s ≤ -z / 6 - z ^ 2 / 180 := by
    rw [Real.log_le_iff_le_exp hs]
    have hqu : -z / 6 - z ^ 2 / 180 ≤ 0 := by linarith
    have h1 := exp_ge_deg3 hqu
    have hb : 0 ≤ 1 / 6480 - z / 16200 - z ^ 2 / 388800 - z ^ 3 / 34992000 := by linarith
    have key := mul_nonneg hz3.le hb
    linarith [key, h1, hs_hi]
  -- lower bound for `log s`
  have hQ_lo : -z / 6 - z ^ 2 / 60 ≤ Real.log s := by
    rw [Real.le_log_iff_exp_le hs]
    have hql : -z / 6 - z ^ 2 / 60 ≤ 0 := by linarith
    have h1 := exp_le_deg2 hql
    have hb : 0 ≤ 1 / 360 - z / 360 - z ^ 2 / 7200 := by linarith
    have key := mul_nonneg hz2.le hb
    linarith [key, h1, hs_lo]
  -- rewrite the powers through `exp` and `log`
  rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hs]
  generalize Real.log c = P at *
  generalize Real.log s = Q at *
  generalize hw : z / 2 + z ^ 2 / 12 + z ^ 3 / 10 = w at hP_lo
  have hw0 : 0 ≤ w := by rw [← hw]; positivity
  have hwz : w ≤ 17 / 30 * z := by rw [← hw]; linarith
  have hP0 : P ≤ 0 := by linarith
  have hQ0 : Q ≤ 0 := by linarith
  have e1 := exp_ge_deg3 (show P * a ≤ 0 by linarith [mul_nonneg (neg_nonneg.2 hP0) ha0])
  have e2 := exp_le_deg2 (show Q * a ≤ 0 by linarith [mul_nonneg (neg_nonneg.2 hQ0) ha0])
  -- second-order bounds on the powers of `P` and `Q`
  have c2 : (-z / 2 + z ^ 2 / 24) ^ 2 ≤ P ^ 2 := by
    have hpu : -z / 2 + z ^ 2 / 24 ≤ 0 := by linarith
    linarith [mul_nonneg (sub_nonneg.2 hP_hi) (neg_nonneg.2 (add_nonpos hP0 hpu))]
  have c3 : Q ^ 2 ≤ (-z / 6 - z ^ 2 / 60) ^ 2 := by
    have hql : -z / 6 - z ^ 2 / 60 ≤ 0 := by linarith
    linarith [mul_nonneg (sub_nonneg.2 hQ_lo) (neg_nonneg.2 (add_nonpos hQ0 hql))]
  have c4 : -w ^ 3 ≤ P ^ 3 := by
    have hsq : 0 ≤ (P - w / 2) ^ 2 + 3 / 4 * w ^ 2 := by positivity
    linarith [mul_nonneg (show 0 ≤ P + w by linarith) hsq]
  have hw3 : w ^ 3 ≤ (17 / 30 * z) ^ 3 := by
    have hsq : 0 ≤ (17 / 30 * z) ^ 2 + 17 / 30 * z * w + w ^ 2 := by positivity
    linarith [mul_nonneg (sub_nonneg.2 hwz) hsq]
  have ha2 : a ^ 2 ≤ 1 := by linarith [mul_le_mul_of_nonneg_left ha1 ha0]
  have ha3 : a ^ 3 ≤ 1 := by linarith [mul_le_mul_of_nonneg_left ha2 ha0]
  have m1 : a * (-z ^ 2 / 15 - z ^ 3 / 10) ≤ a * (P - 3 * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have m2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg a)
  have m3 := mul_le_mul_of_nonneg_left c3 (sq_nonneg a)
  have m4 := mul_le_mul_of_nonneg_left c4 (pow_nonneg ha0 3)
  have m5 : a ^ 3 * w ^ 3 ≤ (17 / 30 * z) ^ 3 := by
    have := mul_le_mul_of_nonneg_right ha3 (pow_nonneg hw0 3)
    linarith
  have m6 := mul_le_mul_of_nonneg_right ha1 hz3.le
  have m7 := mul_le_mul_of_nonneg_right ha2 hz3.le
  have m8 : 0 ≤ a ^ 2 * z ^ 4 := by positivity
  linarith [e1, e2, m1, m2, m3, m4, m5, m6, m7, m8]

/-- **Explicit form of the paper's limit `F(a, x)/x⁴ → a(5a − 4)/60` (one side).**
For `0 ≤ a ≤ 1`, `x > 0` and `x² ≤ 1/2`: `F(a, x) ≥ x⁴ (a(5a − 4)/60 − x²/5)`. -/
theorem F_ge {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) (hx2 : x ^ 2 ≤ 1 / 2) :
    x ^ 4 * (a * (5 * a - 4) / 60 - x ^ 2 / 5) ≤ F a x := by
  have hz0 : 0 < x ^ 2 := by positivity
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  have hc_lo : 1 - x ^ 2 / 2 + (x ^ 2) ^ 2 / 24 - (x ^ 2) ^ 3 / 720 ≤ Real.cos x := by
    have := cos_ge_deg6 hx.le
    rw [h4, h6] at this
    exact this
  have hc_hi : Real.cos x ≤ 1 - x ^ 2 / 2 + (x ^ 2) ^ 2 / 24 := by
    have := cos_le_deg4 hx.le
    rw [h4] at this
    exact this
  have hs_lo : 1 - x ^ 2 / 6 ≤ Real.sin x / x := by
    rw [le_div_iff₀ hx]
    have := sin_ge_deg3 hx.le
    linarith
  have hs_hi : Real.sin x / x ≤ 1 - x ^ 2 / 6 + (x ^ 2) ^ 2 / 120 := by
    rw [div_le_iff₀ hx]
    have := sin_le_deg5 hx.le
    linarith
  have key := main_estimate ha0 ha1 hz0 hx2 hc_lo hc_hi hs_lo hs_hi
  rw [h4]
  exact key

/-- For `4/5 < a ≤ 1` there is `x ∈ (0, π/2)` with `F(a, x) > 0`. -/
theorem exists_F_pos {a : ℝ} (ha : 4 / 5 < a) (ha1 : a ≤ 1) :
    ∃ x ∈ Ioo 0 (π / 2), 0 < F a x := by
  have hδ : 0 < a * (5 * a - 4) := by nlinarith
  have hx0 : 0 < min (1 / 2 : ℝ) (a * (5 * a - 4) / 12) := lt_min (by norm_num) (by linarith)
  have hx1 : min (1 / 2 : ℝ) (a * (5 * a - 4) / 12) ≤ 1 / 2 := min_le_left _ _
  have hx2 : min (1 / 2 : ℝ) (a * (5 * a - 4) / 12) ≤ a * (5 * a - 4) / 12 := min_le_right _ _
  refine ⟨min (1 / 2 : ℝ) (a * (5 * a - 4) / 12), ⟨hx0, by linarith [Real.pi_gt_three]⟩, ?_⟩
  generalize min (1 / 2 : ℝ) (a * (5 * a - 4) / 12) = x at hx0 hx1 hx2 ⊢
  have hb := F_ge (by linarith) ha1 hx0 (by nlinarith)
  have h4 : 0 < x ^ 4 := by positivity
  have hpos : 0 < a * (5 * a - 4) / 60 - x ^ 2 / 5 := by nlinarith
  exact lt_of_lt_of_le (mul_pos h4 hpos) hb

/-! ## The estimate near `π/2` -/

theorem F_pi_div_two {a : ℝ} (ha : 0 < a) : F a (π / 2) = 2 - 3 * (2 / π) ^ a := by
  unfold F
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.zero_rpow ha.ne', one_div_div]
  ring

/-- For `a < a₀`, `(2/π)^a > 2/3`. -/
theorem two_thirds_lt {a : ℝ} (ha : a < a0) : 2 / 3 < (2 / π) ^ a := by
  have hL : 0 < Real.log (π / 2) := Real.log_pos (by linarith [Real.pi_gt_three])
  have h1 : a * Real.log (π / 2) < Real.log (3 / 2) := (lt_div_iff₀ hL).1 ha
  have h2 : Real.log (2 / π) = -Real.log (π / 2) := by
    rw [← Real.log_inv, inv_div]
  have h3 : Real.log (2 / 3) = -Real.log (3 / 2) := by
    rw [← Real.log_inv, inv_div]
  rw [Real.rpow_def_of_pos (by positivity)]
  rw [← Real.exp_log (show (0 : ℝ) < 2 / 3 by norm_num), Real.exp_lt_exp, h2, h3]
  linarith

theorem continuousAt_F {a : ℝ} (ha : 0 ≤ a) {x : ℝ} (hx : x ≠ 0) : ContinuousAt (F a) x := by
  have h1 : Continuous fun y : ℝ => Real.cos y ^ a :=
    (Real.continuous_rpow_const ha).comp Real.continuous_cos
  have h2 : ContinuousAt (fun y : ℝ => Real.sin y / y) x :=
    Real.continuous_sin.continuousAt.div continuousAt_id hx
  have h3 : ContinuousAt (fun y : ℝ => (Real.sin y / y) ^ a) x :=
    (Real.continuous_rpow_const ha).continuousAt.comp h2
  show ContinuousAt (fun y => 2 + Real.cos y ^ a - 3 * (Real.sin y / y) ^ a) x
  exact (continuousAt_const.add h1.continuousAt).sub (continuousAt_const.mul h3)

/-- For `0 < a < a₀` there is `x ∈ (0, π/2)` with `F(a, x) < 0`. -/
theorem exists_F_neg {a : ℝ} (ha : 0 < a) (ha0 : a < a0) :
    ∃ x ∈ Ioo 0 (π / 2), F a x < 0 := by
  have hval : F a (π / 2) < 0 := by
    rw [F_pi_div_two ha]
    linarith [two_thirds_lt ha0]
  have hcont : ContinuousAt (F a) (π / 2) := continuousAt_F ha.le (by positivity)
  have hev : ∀ᶠ y in nhds (π / 2), F a y < 0 := hcont.tendsto.eventually (gt_mem_nhds hval)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hpi := Real.pi_gt_three
  have hm0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hm1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hm2 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  refine ⟨π / 2 - min (ε / 2) 1, ⟨by linarith, by linarith⟩, hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## The threshold -/

theorem a0_lt_one : a0 < 1 := by
  have hL : 0 < Real.log (π / 2) := Real.log_pos (by linarith [Real.pi_gt_three])
  unfold a0
  rw [div_lt_one hL]
  exact Real.log_lt_log (by norm_num) (by linarith [Real.pi_gt_three])

theorem four_fifths_lt_a0 : 4 / 5 < a0 := by
  have hL : 0 < Real.log (π / 2) := Real.log_pos (by linarith [Real.pi_gt_three])
  unfold a0
  rw [lt_div_iff₀ hL]
  have hp : π / 2 < 1.575 := by linarith [Real.pi_lt_d2]
  have hp0 : 0 < π / 2 := by positivity
  have h4 : (π / 2) ^ 4 < (3 / 2) ^ 5 := by
    have hsq : 0 ≤ (π / 2) ^ 3 + 1.575 * (π / 2) ^ 2 + 1.575 ^ 2 * (π / 2) + 1.575 ^ 3 := by
      positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hp.le) hsq]
  have h1 := Real.log_lt_log (by positivity) h4
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **Lemma 6 (Chen).** `89/100 < a₀ < 9/10`. -/
theorem lemma6 : 89 / 100 < a0 ∧ a0 < 9 / 10 := by
  have hL : 0 < Real.log (π / 2) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hp1 : (1.57 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_d2]
  constructor
  · -- `89/100 < 35/39 < a₀`; the second inequality is `(π/2)^35 < (3/2)^39`
    have hp : π / 2 ≤ (1.5708 : ℝ) := by linarith [Real.pi_lt_d4]
    have h : (π / 2) ^ 35 < (3 / 2 : ℝ) ^ 39 := by
      calc (π / 2) ^ 35 ≤ (1.5708 : ℝ) ^ 35 := by gcongr
        _ < (3 / 2) ^ 39 := by norm_num
    have h1 := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : (35 / 39 : ℝ) < a0 := by
      unfold a0
      rw [lt_div_iff₀ hL]
      linarith
    have h3 : (89 / 100 : ℝ) < 35 / 39 := by norm_num
    exact lt_trans h3 h2
  · have h : (3 / 2 : ℝ) ^ 10 < (π / 2) ^ 9 := by
      calc (3 / 2 : ℝ) ^ 10 < (1.57 : ℝ) ^ 9 := by norm_num
        _ ≤ (π / 2) ^ 9 := by gcongr
    have h1 := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    unfold a0
    rw [div_lt_iff₀ hL]
    linarith

/-- **A slip in the paper.** After Lemma 6 (p. 390) the paper states the "more precise bound"
`0.8943004098 < a₀ < 0.8967667651`. The upper bound is false: in fact `a₀ > 35/39 = 0.89743…`
(numerically `a₀ = 0.89787…`). Only Lemma 6 is used in the paper's proofs. -/
theorem remark_p390_upper_bound_false : ¬ (a0 < 0.8967667651) := by
  have hL : 0 < Real.log (π / 2) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hp : π / 2 ≤ (1.5708 : ℝ) := by linarith [Real.pi_lt_d4]
  have h : (π / 2) ^ 35 < (3 / 2 : ℝ) ^ 39 := by
    calc (π / 2) ^ 35 ≤ (1.5708 : ℝ) ^ 35 := by gcongr
      _ < (3 / 2) ^ 39 := by norm_num
  have h1 := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  have h2 : (35 / 39 : ℝ) < a0 := by
    unfold a0
    rw [lt_div_iff₀ hL]
    linarith
  intro h3
  norm_num at h2 h3
  linarith

/-! ## Main results -/

/-- **Theorem 15 (Chen).** For `4/5 < a < a₀` there is `x ∈ (0, π/2)` at which inequality (2)
holds strictly, and there is `x ∈ (0, π/2)` at which its reverse holds strictly. -/
theorem theorem15 {a : ℝ} (h1 : 4 / 5 < a) (h2 : a < a0) :
    (∃ x ∈ Ioo 0 (π / 2), CH a x) ∧ (∃ x ∈ Ioo 0 (π / 2), CHrev a x) := by
  have ha1 : a ≤ 1 := (h2.trans a0_lt_one).le
  obtain ⟨x, hx, hFx⟩ := exists_F_pos h1 ha1
  obtain ⟨y, hy, hFy⟩ := exists_F_neg (by linarith) h2
  exact ⟨⟨x, hx, (CH_iff a x).2 hFx⟩, ⟨y, hy, (CHrev_iff a y).2 hFy⟩⟩

/-- **Theorem 15, as stated in the paper:** for `4/5 < a < a₀`, neither (2) nor its reverse holds
on all of `(0, π/2)`. -/
theorem theorem15_neither {a : ℝ} (h1 : 4 / 5 < a) (h2 : a < a0) :
    ¬ (∀ x ∈ Ioo 0 (π / 2), CH a x) ∧ ¬ (∀ x ∈ Ioo 0 (π / 2), CHrev a x) := by
  obtain ⟨⟨x, hx, hCH⟩, ⟨y, hy, hrev⟩⟩ := theorem15 h1 h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (CHrev_iff a y).1 hrev
    have := (CH_iff a y).1 (h y hy)
    linarith
  · have := (CH_iff a x).1 hCH
    have := (CHrev_iff a x).1 (h x hx)
    linarith

/-- Theorem 15 also holds for the non-strict readings of (2) and of its reverse. -/
theorem theorem15_neither_le {a : ℝ} (h1 : 4 / 5 < a) (h2 : a < a0) :
    ¬ (∀ x ∈ Ioo 0 (π / 2), (Real.sin x / x) ^ a ≤ 2 / 3 * (1 + Real.cos x ^ a / 2)) ∧
    ¬ (∀ x ∈ Ioo 0 (π / 2), 2 / 3 * (1 + Real.cos x ^ a / 2) ≤ (Real.sin x / x) ^ a) := by
  obtain ⟨⟨x, hx, hCH⟩, ⟨y, hy, hrev⟩⟩ := theorem15 h1 h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h y hy
    unfold CHrev at hrev
    linarith
  · have := h x hx
    unfold CH at hCH
    linarith

/-- The near-`π/2` half on its full range: for `0 < a < a₀`, (2) fails at some `x ∈ (0, π/2)`
(its reverse holds there). -/
theorem CHrev_somewhere {a : ℝ} (ha : 0 < a) (ha0 : a < a0) :
    ∃ x ∈ Ioo 0 (π / 2), CHrev a x := by
  obtain ⟨x, hx, hF⟩ := exists_F_neg ha ha0
  exact ⟨x, hx, (CHrev_iff a x).2 hF⟩

/-- The near-`0` half on the range covered by `F_ge`: for `4/5 < a ≤ 1`, the reverse of (2)
fails at some `x ∈ (0, π/2)` ((2) holds there). -/
theorem CH_somewhere {a : ℝ} (ha : 4 / 5 < a) (ha1 : a ≤ 1) :
    ∃ x ∈ Ioo 0 (π / 2), CH a x := by
  obtain ⟨x, hx, hF⟩ := exists_F_pos ha ha1
  exact ⟨x, hx, (CH_iff a x).2 hF⟩

/-- **Necessity half of the answer.** If inequality (2) holds for every `x ∈ (0, π/2)`, then
`a < 0` or `a₀ ≤ a`. (The converse, sufficiency, is Chen's Theorem 18 together with Zhu's result
for `a < 0`; it is not formalized here.) -/
theorem necessity {a : ℝ} (h : ∀ x ∈ Ioo 0 (π / 2), CH a x) : a < 0 ∨ a0 ≤ a := by
  by_contra hcon
  rw [not_or, not_lt, not_le] at hcon
  obtain ⟨ha0, haa0⟩ := hcon
  rcases ha0.eq_or_lt with h0 | hpos
  · subst h0
    have h1 := h 1 ⟨one_pos, by linarith [Real.pi_gt_three]⟩
    unfold CH at h1
    rw [Real.rpow_zero, Real.rpow_zero] at h1
    norm_num at h1
  · obtain ⟨x, hx, hFx⟩ := exists_F_neg hpos haa0
    have := (CH_iff a x).1 (h x hx)
    linarith

end Form21003

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Audit certificates for FORM-20661

Source: Y. Oohama, *Study on Multiterminal Source Coding and Open Problems* (in Japanese), IEICE
Fundamentals Review Vol. 2 No. 2 (2008), pp. 40-52, doi:10.1587/essfr.2.2_40.

* `theorem13_contradicts_section52`: the survey's Theorem 13 is stated "for any positive numbers
  `D₁, D₂`".  Section 5.2 says that for `D₂ ≥ 1` the rate-distortion region is `R₁(D₁)`, and Theorem 11
  says `R₁(D₁) = R*(D₁)`.  For every `0 < ρ² < 1`, every `0 < D₁ < 1` and `D₂ = 1`, the least sum rate
  of `R*(D₁)` is `(1/2) log₂ (1/D₁)`, strictly larger than the value printed in Theorem 13.
* `theorem13_ge_iff`: the printed value dominates the single-source bound `(1/2) log₂ (1/D₁)` exactly when
  `D₂ ≤ 1 - ρ² + ρ² D₁`; this (and its mirror image) is the missing hypothesis.
* `theorem13_negative`: at `ρ² = 1/4`, `D₁ = D₂ = 4` the printed minimal sum rate is negative.
* `eq7_mass`: the "binary symmetric distribution" (7) has total mass `1/2`; `eq7_fixed_mass` is the repair.
* `eq15_wrong`, `eq23_normal_equations`: the coefficients (15) do not satisfy the normal equations of
  the decomposition (13); the coefficients `γ SNR_i / a_i` used later in (23) do.
-/

namespace OohamaAudit

open Real

/-- `log⁺` of the survey (Theorem 10), in bits. -/
noncomputable def logp (a : ℝ) : ℝ := max 0 (logb 2 a)

/-- The region `R*(D₁)` of Theorem 11. -/
def regionStar (ρ D₁ : ℝ) : Set (ℝ × ℝ) :=
  {R | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    (1 / 2) * logp ((1 - ρ ^ 2) * (1 / D₁) * (1 + ρ ^ 2 / (1 - ρ ^ 2) * s)) ≤ R.1 ∧
    (1 / 2) * logb 2 (1 / s) ≤ R.2}

/-- `β*` of Corollary 1. -/
noncomputable def betaStar (ρ D₁ D₂ : ℝ) : ℝ :=
  1 + sqrt (1 + 4 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2 * (D₁ * D₂))

/-- The value of the minimal sum rate printed in Theorem 13. -/
noncomputable def thm13 (ρ D₁ D₂ : ℝ) : ℝ :=
  (1 / 2) * logb 2 ((1 - ρ ^ 2) * (betaStar ρ D₁ D₂ / 2) * (1 / (D₁ * D₂)))

lemma sqrt_form {ρ D₁ D₂ : ℝ} (hρ : ρ ^ 2 < 1) :
    (1 - ρ ^ 2) * betaStar ρ D₁ D₂ = (1 - ρ ^ 2) + sqrt ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * (D₁ * D₂)) := by
  have h1 : 0 < 1 - ρ ^ 2 := by linarith
  unfold betaStar
  have h2 : (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * (D₁ * D₂)
      = (1 - ρ ^ 2) ^ 2 * (1 + 4 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2 * (D₁ * D₂)) := by
    field_simp
  rw [h2, sqrt_mul (by positivity), sqrt_sq h1.le]
  ring

/-- The printed value of Theorem 13 dominates the single-source bound for `X` exactly when
`D₂ ≤ 1 - ρ² + ρ² D₁`. -/
theorem theorem13_ge_iff {ρ D₁ D₂ : ℝ} (hρ : ρ ^ 2 < 1) (h1 : 0 < D₁) (h2 : 0 < D₂) :
    (1 / 2) * logb 2 (1 / D₁) ≤ thm13 ρ D₁ D₂ ↔ D₂ ≤ 1 - ρ ^ 2 + ρ ^ 2 * D₁ := by
  have hd : 0 < 1 - ρ ^ 2 := by linarith
  have hb : 0 < betaStar ρ D₁ D₂ := by unfold betaStar; positivity
  unfold thm13
  rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2),
    logb_le_logb (by norm_num) (by positivity) (by positivity)]
  have e1 : (1 - ρ ^ 2) * (betaStar ρ D₁ D₂ / 2) * (1 / (D₁ * D₂))
      = ((1 - ρ ^ 2) * betaStar ρ D₁ D₂) / (2 * D₁ * D₂) := by field_simp
  rw [e1, sqrt_form hρ, div_le_div_iff₀ h1 (by positivity)]
  set T := sqrt ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * (D₁ * D₂)) with hT
  have hT0 : 0 ≤ T := sqrt_nonneg _
  have hTsq : T ^ 2 = (1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * (D₁ * D₂) := sq_sqrt (by positivity)
  have e2 : 1 * (2 * D₁ * D₂) ≤ ((1 - ρ ^ 2) + T) * D₁ ↔ 2 * D₂ - (1 - ρ ^ 2) ≤ T := by
    constructor
    · intro h
      have : D₁ * (2 * D₂) ≤ D₁ * ((1 - ρ ^ 2) + T) := by linarith
      have := le_of_mul_le_mul_left this h1
      linarith
    · intro h
      nlinarith
  rw [e2]
  have key : (2 * D₂ - (1 - ρ ^ 2)) ^ 2 ≤ T ^ 2 ↔ D₂ ≤ 1 - ρ ^ 2 + ρ ^ 2 * D₁ := by
    rw [hTsq]
    constructor
    · intro h
      have : D₂ * D₂ ≤ D₂ * (1 - ρ ^ 2 + ρ ^ 2 * D₁) := by nlinarith
      exact le_of_mul_le_mul_left this h2
    · intro h
      have := mul_le_mul_of_nonneg_left h h2.le
      nlinarith
  rw [← key]
  constructor
  · intro h
    rcases le_or_gt 0 (2 * D₂ - (1 - ρ ^ 2)) with h0 | h0
    · exact pow_le_pow_left₀ h0 h 2
    · rw [key]
      have : 2 * D₂ < 1 - ρ ^ 2 := by linarith
      nlinarith [mul_nonneg (sq_nonneg ρ) h1.le]
  · intro h
    exact (abs_le_of_sq_le_sq' h hT0).2

/-- The least sum rate of the survey's region `R*(D₁)` is `(1/2) log₂ (1/D₁)`. -/
theorem regionStar_least {ρ D₁ : ℝ} (hρ : ρ ^ 2 < 1) (h1 : 0 < D₁) (h1' : D₁ ≤ 1) :
    IsLeast ((fun R : ℝ × ℝ => R.1 + R.2) '' regionStar ρ D₁) ((1 / 2) * logb 2 (1 / D₁)) := by
  have hd : 0 < 1 - ρ ^ 2 := by linarith
  constructor
  · refine ⟨((1 / 2) * logb 2 (1 / D₁), 0), ⟨1, one_pos, le_refl _, ?_, by simp⟩, by simp⟩
    have e : (1 - ρ ^ 2) * (1 / D₁) * (1 + ρ ^ 2 / (1 - ρ ^ 2) * 1) = 1 / D₁ := by
      field_simp; ring
    have hpos : 0 ≤ logb 2 (1 / D₁) := by
      refine logb_nonneg (by norm_num) ?_
      rw [le_div_iff₀ h1]; linarith
    rw [e, logp, max_eq_right hpos]
  · rintro _ ⟨⟨R₁, R₂⟩, ⟨s, hs0, hs1, hR₁, hR₂⟩, rfl⟩
    simp only at hR₁ hR₂ ⊢
    set a := (1 - ρ ^ 2) * (1 / D₁) * (1 + ρ ^ 2 / (1 - ρ ^ 2) * s) with ha
    have ha0 : 0 < a := by positivity
    have h3 : logb 2 a ≤ logp a := le_max_right _ _
    have h4 : logb 2 (1 / D₁) ≤ logb 2 a + logb 2 (1 / s) := by
      rw [← logb_mul ha0.ne' (by positivity)]
      refine logb_le_logb_of_le (by norm_num) (by positivity) ?_
      have e : a * (1 / s) = (1 / D₁) * ((1 - ρ ^ 2) / s + ρ ^ 2) := by
        rw [ha]; field_simp
      rw [e]
      have : 1 ≤ (1 - ρ ^ 2) / s + ρ ^ 2 := by
        have : 1 - ρ ^ 2 ≤ (1 - ρ ^ 2) / s := by
          rw [le_div_iff₀ hs0]; nlinarith
        linarith
      have hD : 0 < 1 / D₁ := by positivity
      nlinarith
    linarith

/-- **Theorem 13 as printed contradicts Section 5.2 and Theorem 11 of the same survey**, for every
`0 < ρ² < 1` and every `0 < D₁ < 1`, at `D₂ = 1`. -/
theorem theorem13_contradicts_section52 {ρ D₁ : ℝ} (hρ0 : 0 < ρ ^ 2) (hρ : ρ ^ 2 < 1)
    (h1 : 0 < D₁) (h1' : D₁ < 1) :
    ∃ m, IsLeast ((fun R : ℝ × ℝ => R.1 + R.2) '' regionStar ρ D₁) m ∧ thm13 ρ D₁ 1 < m := by
  refine ⟨_, regionStar_least hρ h1 h1'.le, ?_⟩
  by_contra hcon
  have h := (theorem13_ge_iff hρ h1 one_pos).1 (not_lt.1 hcon)
  nlinarith

/-- At `ρ² = 1/4`, `D₁ = D₂ = 4` the minimal sum rate printed in Theorem 13 is negative. -/
theorem theorem13_negative {ρ : ℝ} (hρ : ρ ^ 2 = 1 / 4) : thm13 ρ 4 4 < 0 := by
  have hb : betaStar ρ 4 4 < 7 := by
    unfold betaStar
    rw [hρ]
    have : sqrt (1 + 4 * (1 / 4) / (1 - 1 / 4) ^ 2 * (4 * 4)) < 6 := by
      rw [sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hb0 : 0 < betaStar ρ 4 4 := by unfold betaStar; positivity
  unfold thm13
  have h : logb 2 ((1 - ρ ^ 2) * (betaStar ρ 4 4 / 2) * (1 / (4 * 4))) < 0 := by
    refine logb_neg (by norm_num) ?_ ?_
    · rw [hρ]; positivity
    · rw [hρ]; linarith
  linarith

/-! ### Equation (7) -/

/-- the distribution printed in (7) -/
noncomputable def eq7 (p : ℝ) (x y : Bool) : ℝ := if x = y then (1 - p) / 4 else p / 4

theorem eq7_mass (p : ℝ) : ∑ x : Bool, ∑ y : Bool, eq7 p x y = 1 / 2 := by
  simp [eq7]; ring

theorem eq7_fixed_mass (p : ℝ) : ∑ x : Bool, ∑ y : Bool, 2 * eq7 p x y = 1 := by
  simp [eq7]; ring

/-! ### Equations (13)-(15) and (23) -/

/-- signal-to-noise ratio -/
noncomputable def snr (a : ℝ) : ℝ := a ^ 2 / (1 - a ^ 2)

/-- `γ` of (14) -/
noncomputable def gam (a₁ a₂ : ℝ) : ℝ := (1 + snr a₁ + snr a₂)⁻¹

/-- The normal equations `E[ZX] = a₁`, `E[ZY] = a₂` of the decomposition (13), where
`E[XY] = ρ = a₁ a₂` by (11), hold for the coefficients of (23). -/
theorem eq23_normal_equations {a₁ a₂ : ℝ} (h1 : 0 < a₁) (h1' : a₁ < 1) (h2 : 0 < a₂) (h2' : a₂ < 1) :
    let μ₁ := gam a₁ a₂ * snr a₁ / a₁
    let μ₂ := gam a₁ a₂ * snr a₂ / a₂
    μ₁ + μ₂ * (a₁ * a₂) = a₁ ∧ μ₁ * (a₁ * a₂) + μ₂ = a₂ := by
  have e1 : 0 < 1 - a₁ ^ 2 := by nlinarith
  have e2 : 0 < 1 - a₂ ^ 2 := by nlinarith
  have hs : 1 + snr a₁ + snr a₂ ≠ 0 := by
    have : 0 ≤ snr a₁ := div_nonneg (sq_nonneg _) e1.le
    have : 0 ≤ snr a₂ := div_nonneg (sq_nonneg _) e2.le
    positivity
  have hden : (1 + snr a₁ + snr a₂) * ((1 - a₁ ^ 2) * (1 - a₂ ^ 2)) = 1 - a₁ ^ 2 * a₂ ^ 2 := by
    unfold snr; field_simp; ring
  have hg : gam a₁ a₂ * (1 - a₁ ^ 2 * a₂ ^ 2) = (1 - a₁ ^ 2) * (1 - a₂ ^ 2) := by
    unfold gam; rw [← hden]; field_simp
  have m1 : gam a₁ a₂ * snr a₁ / a₁ * (1 - a₁ ^ 2) = gam a₁ a₂ * a₁ := by
    unfold snr; field_simp
  have m2 : gam a₁ a₂ * snr a₂ / a₂ * (1 - a₂ ^ 2) = gam a₁ a₂ * a₂ := by
    unfold snr; field_simp
  simp only
  set μ₁ := gam a₁ a₂ * snr a₁ / a₁
  set μ₂ := gam a₁ a₂ * snr a₂ / a₂
  set g := gam a₁ a₂
  constructor
  · have : (μ₁ + μ₂ * (a₁ * a₂)) * ((1 - a₁ ^ 2) * (1 - a₂ ^ 2)) = a₁ * ((1 - a₁ ^ 2) * (1 - a₂ ^ 2)) := by
      linear_combination (1 - a₂ ^ 2) * m1 + (a₁ * a₂) * (1 - a₁ ^ 2) * m2 + a₁ * hg
    exact mul_right_cancel₀ (by positivity) this
  · have : (μ₁ * (a₁ * a₂) + μ₂) * ((1 - a₁ ^ 2) * (1 - a₂ ^ 2)) = a₂ * ((1 - a₁ ^ 2) * (1 - a₂ ^ 2)) := by
      linear_combination (a₁ * a₂) * (1 - a₂ ^ 2) * m1 + (1 - a₁ ^ 2) * m2 + a₂ * hg
    exact mul_right_cancel₀ (by positivity) this

/-- The coefficients printed in (15) violate the normal equations, e.g. at `a₁ = a₂ = 1/2`. -/
theorem eq15_wrong :
    let μ := gam (1 / 2) (1 / 2) / snr (1 / 2) * (1 / 2)
    μ + μ * ((1 / 2) * (1 / 2)) ≠ 1 / 2 := by
  norm_num [gam, snr]

end OohamaAudit

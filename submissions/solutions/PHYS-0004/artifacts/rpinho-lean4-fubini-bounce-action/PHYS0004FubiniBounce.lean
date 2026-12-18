/-
# PHYS-0004: the tree-level Higgs bounce and its action, kernel-checked

At scales where the Higgs quartic is negative, the standard tree-level approximation to the
potential is V(φ) = λ φ⁴ / 4 with λ = -l < 0. The O(4)-symmetric Euclidean bounce equation is
φ'' + (3/r) φ' = V'(φ) = -l φ³, and the Euclidean action is
S = 2π² ∫₀^∞ r³ (φ'²/2 + V(φ)) dr.

Proved (no `sorry`, standard axioms only), for every l > 0 and every bubble radius R > 0:
- `bounce_eom`: φ(r) = √(8/l) R / (r² + R²) solves φ'' + (3/r) φ' = -l φ³ for r > 0, with
  φ'(0) = 0 (`bounce_deriv_zero`) and φ → 0 at infinity (`bounce_tendsto_zero`).
- `bounce_action`: S = 8π² / (3 l), the same value for every R. The classical action has an
  exact flat direction in R (scale invariance), so tree level does not fix the bubble size;
  loop corrections (running λ(1/R)) must.
- `bounce_action_range`: for l ∈ [0.005, 0.02] (the range of -λ(μ) near the Planck scale used in
  the merged dead end ihatesas-vacuum-decay-exponential-sensitivity), 1315 < S < 5264.
- `action_sensitivity`: S(l (1 + δ)) = S(l) / (1 + δ), so the decay exponent moves by
  S δ / (1 + δ) for a relative shift δ of the coupling.

Scope: flat space, tree level, pure quartic potential. No gravitational (Coleman-De Luccia)
correction, no fluctuation determinant, no running inside the bounce.
Credits: Fubini, Nuovo Cim. A 34 (1976) 521, doi:10.1007/BF02785664; Lipatov (1977);
Coleman, Phys. Rev. D 15 (1977) 2929, doi:10.1103/PhysRevD.15.2929; Isidori, Ridolfi & Strumia,
Nucl. Phys. B 609 (2001) 387, arXiv:hep-ph/0104016; Physics in Lean / lean-standard-model by
Richardson Dackam (MIT). Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

open Real Filter Topology MeasureTheory Set

namespace FubiniBounce

noncomputable section

/-- The bounce amplitude `c = √(8/l)`. -/
def amp (l : ℝ) : ℝ := Real.sqrt (8 / l)

theorem amp_sq {l : ℝ} (hl : 0 < l) : amp l ^ 2 = 8 / l := by
  unfold amp; rw [sq_sqrt (by positivity)]

/-- The Fubini-Lipatov bounce. -/
def phi (l R r : ℝ) : ℝ := amp l * R / (r ^ 2 + R ^ 2)

def dphi (l R r : ℝ) : ℝ := -(2 * amp l * R * r) / (r ^ 2 + R ^ 2) ^ 2

def ddphi (l R r : ℝ) : ℝ :=
  -(2 * amp l * R) / (r ^ 2 + R ^ 2) ^ 2 + 8 * amp l * R * r ^ 2 / (r ^ 2 + R ^ 2) ^ 3

theorem hasDerivAt_phi (l R r : ℝ) (hR : 0 < R) : HasDerivAt (phi l R) (dphi l R r) r := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 r).add_const (R ^ 2)).inv hD
  have h2 := h.const_mul (amp l * R)
  unfold phi dphi
  convert h2 using 1
  · funext s; simp [div_eq_mul_inv]
  · field_simp; ring

theorem hasDerivAt_dphi (l R r : ℝ) (hR : 0 < R) : HasDerivAt (dphi l R) (ddphi l R r) r := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have hD2 : (r ^ 2 + R ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum := (hasDerivAt_id r).const_mul (-(2 * amp l * R))
  have hden := ((hasDerivAt_pow 2 r).add_const (R ^ 2)).pow 2
  have h := hnum.div hden hD2
  unfold dphi ddphi
  convert h using 1
  · funext s; simp [id]
  · simp [id]; field_simp; ring

/-- The bounce solves the O(4) Euclidean equation `φ'' + (3/r) φ' = -l φ³`. -/
theorem bounce_eom {l R r : ℝ} (hl : 0 < l) (hR : 0 < R) (hr : 0 < r) :
    ddphi l R r + 3 / r * dphi l R r = -l * phi l R r ^ 3 := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have hc := amp_sq hl
  unfold ddphi dphi phi
  generalize amp l = c at hc ⊢
  have hc0 : c ≠ 0 := by rintro rfl; have : (0 : ℝ) < 8 / l := by positivity
                         simp at hc; linarith
  have hl' : l = 8 / c ^ 2 := by field_simp at hc ⊢; linarith
  rw [hl']
  field_simp
  ring

theorem bounce_deriv_zero (l R : ℝ) : dphi l R 0 = 0 := by simp [dphi]

theorem bounce_tendsto_zero (l R : ℝ) : Tendsto (phi l R) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r ^ 2 + R ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have := (tendsto_inv_atTop_zero.comp h).const_mul (amp l * R)
  simp only [mul_zero] at this
  convert this using 1
  funext r; simp [phi, div_eq_mul_inv]

/-! ## The action integral -/

/-- `w = 1/(r² + R²)` and its derivative. -/
theorem hasDerivAt_w (R r : ℝ) (hR : 0 < R) :
    HasDerivAt (fun s => (s ^ 2 + R ^ 2)⁻¹) (-(2 * r) / (r ^ 2 + R ^ 2) ^ 2) r := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 r).add_const (R ^ 2)).inv hD
  convert h using 1
  simp

theorem tendsto_w (R : ℝ) : Tendsto (fun s : ℝ => (s ^ 2 + R ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))

def F1 (R r : ℝ) : ℝ :=
  -(1 / 2) * (r ^ 2 + R ^ 2)⁻¹ + R ^ 2 / 2 * ((r ^ 2 + R ^ 2)⁻¹) ^ 2 -
    R ^ 4 / 6 * ((r ^ 2 + R ^ 2)⁻¹) ^ 3

def F2 (R r : ℝ) : ℝ :=
  -(R ^ 2 / 4) * ((r ^ 2 + R ^ 2)⁻¹) ^ 2 + R ^ 4 / 6 * ((r ^ 2 + R ^ 2)⁻¹) ^ 3

def f1 (R r : ℝ) : ℝ := r ^ 5 / (r ^ 2 + R ^ 2) ^ 4

def f2 (R r : ℝ) : ℝ := R ^ 2 * r ^ 3 / (r ^ 2 + R ^ 2) ^ 4

theorem hasDerivAt_F1 (R r : ℝ) (hR : 0 < R) : HasDerivAt (F1 R) (f1 R r) r := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have hw := hasDerivAt_w R r hR
  have h := ((hw.const_mul (-(1 / 2))).add ((hw.pow 2).const_mul (R ^ 2 / 2))).sub
    ((hw.pow 3).const_mul (R ^ 4 / 6))
  unfold F1 f1
  convert h using 1
  norm_num
  field_simp
  ring

theorem hasDerivAt_F2 (R r : ℝ) (hR : 0 < R) : HasDerivAt (F2 R) (f2 R r) r := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have hw := hasDerivAt_w R r hR
  have h := ((hw.pow 2).const_mul (-(R ^ 2 / 4))).add ((hw.pow 3).const_mul (R ^ 4 / 6))
  unfold F2 f2
  convert h using 1
  norm_num
  field_simp
  ring

theorem tendsto_F1 (R : ℝ) : Tendsto (F1 R) atTop (𝓝 0) := by
  have hw := tendsto_w R
  have h := ((hw.const_mul (-(1 / 2))).add ((hw.pow 2).const_mul (R ^ 2 / 2))).sub
    ((hw.pow 3).const_mul (R ^ 4 / 6))
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    sub_zero] at h
  exact h

theorem tendsto_F2 (R : ℝ) : Tendsto (F2 R) atTop (𝓝 0) := by
  have hw := tendsto_w R
  have h := ((hw.pow 2).const_mul (-(R ^ 2 / 4))).add ((hw.pow 3).const_mul (R ^ 4 / 6))
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  exact h

theorem f1_nonneg (R r : ℝ) (hr : 0 < r) : 0 ≤ f1 R r := by unfold f1; positivity
theorem f2_nonneg (R r : ℝ) (hr : 0 < r) : 0 ≤ f2 R r := by unfold f2; positivity

theorem integral_f1 {R : ℝ} (hR : 0 < R) : ∫ r in Ioi (0 : ℝ), f1 R r = 1 / (6 * R ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_F1 R 0 hR).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_F1 R r hR) (fun r hr => f1_nonneg R r hr) (tendsto_F1 R)]
  unfold F1; field_simp; ring

theorem integral_f2 {R : ℝ} (hR : 0 < R) : ∫ r in Ioi (0 : ℝ), f2 R r = 1 / (12 * R ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_F2 R 0 hR).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_F2 R r hR) (fun r hr => f2_nonneg R r hr) (tendsto_F2 R)]
  unfold F2; field_simp; ring

theorem integrable_f1 {R : ℝ} (hR : 0 < R) : IntegrableOn (f1 R) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_F1 R 0 hR).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_F1 R r hR) (fun r hr => f1_nonneg R r hr) (tendsto_F1 R)

theorem integrable_f2 {R : ℝ} (hR : 0 < R) : IntegrableOn (f2 R) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_F2 R 0 hR).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_F2 R r hR) (fun r hr => f2_nonneg R r hr) (tendsto_F2 R)

/-- The Euclidean action density `2π² r³ (φ'²/2 + V(φ))` with `V = -l φ⁴/4`. -/
def density (l R r : ℝ) : ℝ := 2 * π ^ 2 * r ^ 3 * (dphi l R r ^ 2 / 2 - l * phi l R r ^ 4 / 4)

/-- `S(l) = 8π² / (3 l)`. -/
def Saction (l : ℝ) : ℝ := 8 * π ^ 2 / (3 * l)

theorem density_eq {l R : ℝ} (hl : 0 < l) (hR : 0 < R) (r : ℝ) :
    density l R r = 32 * π ^ 2 * R ^ 2 / l * (f1 R r - f2 R r) := by
  have hD : r ^ 2 + R ^ 2 ≠ 0 := by positivity
  have hc := amp_sq hl
  unfold density dphi phi f1 f2
  generalize amp l = c at hc ⊢
  have hc0 : c ≠ 0 := by rintro rfl; have : (0 : ℝ) < 8 / l := by positivity
                         simp at hc; linarith
  have hl' : l = 8 / c ^ 2 := by field_simp at hc ⊢; linarith
  rw [hl']
  field_simp
  ring

/-- The bounce action is `8π²/(3l)` for every bubble radius `R`. -/
theorem bounce_action {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∫ r in Ioi (0 : ℝ), density l R r = Saction l := by
  simp_rw [density_eq hl hR]
  rw [integral_const_mul, integral_sub (integrable_f1 hR) (integrable_f2 hR), integral_f1 hR,
    integral_f2 hR, Saction]
  field_simp
  ring

/-- For `-λ ∈ [0.005, 0.02]`, the action lies in `(1315, 5264)`. -/
theorem bounce_action_range {l : ℝ} (h1 : 0.005 ≤ l) (h2 : l ≤ 0.02) :
    1315 < Saction l ∧ Saction l < 5264 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hl : 0 < l := by linarith
  unfold Saction
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem action_sensitivity {l δ : ℝ} (hl : 0 < l) (hδ : 0 < 1 + δ) :
    Saction (l * (1 + δ)) = Saction l / (1 + δ) := by
  unfold Saction; field_simp

end

end FubiniBounce

/-
# PHYS-10009: extremal Kerr-Newman black holes cannot be over-spun or over-charged at first order

Geometric units (G = c = 1). A Kerr-Newman hole with mass M > 0, angular momentum J = a M and
charge Q has a horizon iff  g(M, J, Q) = M² - Q² - J²/M² ≥ 0  (i.e. a² + Q² ≤ M²).
Horizon angular velocity and electric potential: Ω_H = a/(r₊² + a²), Φ_H = Q r₊/(r₊² + a²),
r₊ = M + √(M² - a² - Q²).

Matter that crosses the future horizon carries δM - Ω_H δJ - Φ_H δQ ≥ 0 (the flux of the conserved
current through the Killing horizon is non-negative under the null energy condition).

Proved (no `sorry`, standard axioms only):
- `hasDerivAt_g`: along any perturbation (δM, δJ, δQ), t ↦ g(M + t δM, J + t δJ, Q + t δQ) has
  derivative 2M δM - 2Q δQ - 2J δJ/M² + 2J² δM/M³ at t = 0.
- `wald_identity`: at extremality (a² + Q² = M²) that derivative equals
  (2(M² + a²)/M) · (δM - Ω_H δJ - Φ_H δQ).
- `wald_no_overcharge`: so any perturbation that can enter the horizon has d g/dt ≥ 0: an extremal
  hole cannot be destroyed (made naked) at first order by infalling matter.
- `overcharge_needs_negative_flux`: conversely, every first-order over-spinning or over-charging
  perturbation (d g/dt < 0) has δM < Ω_H δJ + Φ_H δQ, i.e. it cannot cross the horizon.

Scope: first order only, test matter, extremal holes. Near-extremal second-order effects
(Hubeny 1999) need the self-force / self-energy analysis of Sorce & Wald (2017); not formalized.
Credits: Wald, Ann. Phys. 82 (1974) 548, doi:10.1016/0003-4916(74)90125-0;
Hubeny, Phys. Rev. D 59 (1999) 064013, arXiv:gr-qc/9808043; Sorce & Wald, Phys. Rev. D 96 (2017)
104014, arXiv:1707.05862; Physics in Lean (lean-geometry-pde, lean-kerr-metric) by Richardson
Dackam (MIT). Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

namespace WaldExtremalKN

/-- Horizon-existence function `g = M² - Q² - J²/M²` (≥ 0 iff a horizon exists). -/
noncomputable def g (M J Q : ℝ) : ℝ := M ^ 2 - Q ^ 2 - J ^ 2 / M ^ 2

/-- Outer horizon radius `r₊ = M + √(M² - a² - Q²)` with `a = J/M`. -/
noncomputable def rp (M J Q : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - (J / M) ^ 2 - Q ^ 2)

/-- Horizon angular velocity `Ω_H = a/(r₊² + a²)`. -/
noncomputable def OmegaH (M J Q : ℝ) : ℝ := (J / M) / (rp M J Q ^ 2 + (J / M) ^ 2)

/-- Horizon electric potential `Φ_H = Q r₊/(r₊² + a²)`. -/
noncomputable def PhiH (M J Q : ℝ) : ℝ := Q * rp M J Q / (rp M J Q ^ 2 + (J / M) ^ 2)

/-- First-order change of `g` along `(δM, δJ, δQ)`. -/
noncomputable def dg (M J Q dM dJ dQ : ℝ) : ℝ :=
  2 * M * dM - 2 * Q * dQ - 2 * J * dJ / M ^ 2 + 2 * J ^ 2 * dM / M ^ 3

theorem hasDerivAt_g {M : ℝ} (hM : 0 < M) (J Q dM dJ dQ : ℝ) :
    HasDerivAt (fun t => g (M + t * dM) (J + t * dJ) (Q + t * dQ)) (dg M J Q dM dJ dQ) 0 := by
  have lin : ∀ x d : ℝ, HasDerivAt (fun t : ℝ => x + t * d) d 0 := fun x d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
  have hMt : (M + 0 * dM) ^ 2 ≠ 0 := by simp; exact hM.ne'
  have h := (((lin M dM).pow 2).sub ((lin Q dQ).pow 2)).sub
    (((lin J dJ).pow 2).div ((lin M dM).pow 2) hMt)
  unfold g dg
  convert h using 1
  simp
  field_simp
  ring

/-- At extremality, `r₊ = M`. -/
theorem rp_extremal {M J Q : ℝ} (hext : (J / M) ^ 2 + Q ^ 2 = M ^ 2) :
    rp M J Q = M := by
  unfold rp
  rw [show M ^ 2 - (J / M) ^ 2 - Q ^ 2 = 0 by linarith]
  simp

/-- Wald's identity at extremality: `dg = (2(M² + a²)/M) (δM - Ω_H δJ - Φ_H δQ)`. -/
theorem wald_identity {M J Q : ℝ} (hM : 0 < M) (hext : (J / M) ^ 2 + Q ^ 2 = M ^ 2)
    (dM dJ dQ : ℝ) :
    dg M J Q dM dJ dQ =
      2 * (M ^ 2 + (J / M) ^ 2) / M * (dM - OmegaH M J Q * dJ - PhiH M J Q * dQ) := by
  have hr := rp_extremal hext
  have hpos : 0 < M ^ 2 + (J / M) ^ 2 := by positivity
  unfold dg OmegaH PhiH
  rw [hr]
  field_simp
  ring

/-- Matter that can cross the horizon cannot destroy an extremal hole at first order. -/
theorem wald_no_overcharge {M J Q : ℝ} (hM : 0 < M) (hext : (J / M) ^ 2 + Q ^ 2 = M ^ 2)
    {dM dJ dQ : ℝ} (hflux : OmegaH M J Q * dJ + PhiH M J Q * dQ ≤ dM) :
    0 ≤ dg M J Q dM dJ dQ := by
  rw [wald_identity hM hext]
  apply mul_nonneg
  · positivity
  · linarith

/-- Every first-order over-spinning / over-charging perturbation violates the horizon flux
condition. -/
theorem overcharge_needs_negative_flux {M J Q : ℝ} (hM : 0 < M)
    (hext : (J / M) ^ 2 + Q ^ 2 = M ^ 2) {dM dJ dQ : ℝ} (hneg : dg M J Q dM dJ dQ < 0) :
    dM < OmegaH M J Q * dJ + PhiH M J Q * dQ := by
  by_contra h
  exact absurd (wald_no_overcharge hM hext (not_lt.mp h)) (not_le.mpr hneg)

/-- Sanity check: extremality means `g = 0`. -/
theorem g_extremal {M J Q : ℝ} (hext : (J / M) ^ 2 + Q ^ 2 = M ^ 2) :
    g M J Q = 0 := by
  unfold g
  have : J ^ 2 / M ^ 2 = (J / M) ^ 2 := by rw [div_pow]
  rw [this]; linarith

end WaldExtremalKN

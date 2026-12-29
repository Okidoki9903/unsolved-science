import Mathlib

/-!
# Closed Curve Problem (MATH-10151)

Source: https://en.wikipedia.org/wiki/Frenet%E2%80%93Serret_formulas
Author: AIandLabor

This is the Efimov–Fenchel closed curve problem. Closure requires the return of the position and the Frenet frame. Finding an explicit criterion is the open problem; the formalization records the predicate that any such criterion must characterize.

This is an open question; this file records the statement and does not settle it.
-/

open scoped ContDiff

/-- The three-dimensional Euclidean space. -/
abbrev ClosedCurveSpace := EuclideanSpace ℝ (Fin 3)

/-- The initial tangent vector of the reconstructed curve. -/
noncomputable def closedCurveE0 : ClosedCurveSpace := EuclideanSpace.single 0 1

/-- The initial normal vector of the reconstructed curve. -/
noncomputable def closedCurveE1 : ClosedCurveSpace := EuclideanSpace.single 1 1

/-- The initial binormal vector of the reconstructed curve. -/
noncomputable def closedCurveE2 : ClosedCurveSpace := EuclideanSpace.single 2 1

/-- The unit-speed curve reconstructed from curvature κ and torsion τ is closed with period L. -/
def IsClosedFrenetCurve (L : ℝ) (κ τ : ℝ → ℝ) : Prop :=
  ∃ γ T N B : ℝ → ClosedCurveSpace,
    γ 0 = 0 ∧ T 0 = closedCurveE0 ∧ N 0 = closedCurveE1 ∧ B 0 = closedCurveE2 ∧
    (∀ s, HasDerivAt γ (T s) s) ∧
    (∀ s, HasDerivAt T (κ s • N s) s) ∧
    (∀ s, HasDerivAt N (-κ s • T s + τ s • B s) s) ∧
    (∀ s, HasDerivAt B (-τ s • N s) s) ∧
    γ L = γ 0 ∧ T L = T 0 ∧ N L = N 0 ∧ B L = B 0

/-- Admissible data: a positive period and smooth, periodic curvature and torsion, with positive curvature. -/
def IsClosedCurveData (L : ℝ) (κ τ : ℝ → ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ ∞ κ ∧ ContDiff ℝ ∞ τ ∧
    Function.Periodic κ L ∧ Function.Periodic τ L ∧ ∀ s, 0 < κ s

/-- A proposed criterion is correct when it characterizes closure for all admissible curvature and torsion functions. -/
def ClosedCurveProblem (criterion : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop) : Prop :=
  ∀ (L : ℝ) (κ τ : ℝ → ℝ), IsClosedCurveData L κ τ →
    (criterion L κ τ ↔ IsClosedFrenetCurve L κ τ)

/-- Admissible curvature and torsion data have a positive period. -/
theorem closedCurveData_period_pos {L : ℝ} {κ τ : ℝ → ℝ}
    (h : IsClosedCurveData L κ τ) : 0 < L := h.1

/-- A closed Frenet curve returns to the origin after one period. -/
theorem closedFrenetCurve_returns_origin {L : ℝ} {κ τ : ℝ → ℝ}
    (h : IsClosedFrenetCurve L κ τ) :
    ∃ γ : ℝ → ClosedCurveSpace, γ 0 = 0 ∧ γ L = 0 := by
  obtain ⟨γ, _, _, _, h0, _, _, _, _, _, _, _, hL, _, _, _⟩ := h
  exact ⟨γ, h0, hL.trans h0⟩

/-- The initial tangent vector is a unit vector. -/
theorem closedCurveE0_norm : ‖closedCurveE0‖ = 1 := by
  simp [closedCurveE0, EuclideanSpace.single]

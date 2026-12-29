import Mathlib

/-!
# Gauss Circle Problem
## Problem ID: MATH-10301
## Source: https://en.wikipedia.org/wiki/Gauss_circle_problem
## Author: AIandLabor
This is an open question; this file records the statement and does not settle it.
-/

/-- The set of lattice points inside or on the circle of radius `r`. -/
def gaussLatticePoints (r : ℝ) : Set (ℤ × ℤ) := { p : ℤ × ℤ | (p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 ≤ r ^ 2 }

/-- The number of lattice points inside or on the circle of radius `r`. -/
noncomputable def gaussLatticePointsCount (r : ℝ) : ℕ := Set.ncard (gaussLatticePoints r)

/-- The main conjecture of the Gauss Circle Problem. -/
def GaussCircleConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → abs ((gaussLatticePointsCount r : ℝ) - Real.pi * r ^ 2) ≤ C * r ^ (1/2 + ε)

/-- The origin is always a lattice point for any radius r. -/
theorem originInGaussLatticePoints (r : ℝ) : (0, 0) ∈ gaussLatticePoints r := by
  simpa [gaussLatticePoints] using sq_nonneg r

/-- The set of lattice points grows with a nonnegative radius. -/
theorem gaussLatticePoints_mono {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ t) :
    gaussLatticePoints r ⊆ gaussLatticePoints t := by
  intro p hp
  change (p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 ≤ r ^ 2 at hp
  change (p.fst : ℝ) ^ 2 + (p.snd : ℝ) ^ 2 ≤ t ^ 2
  nlinarith

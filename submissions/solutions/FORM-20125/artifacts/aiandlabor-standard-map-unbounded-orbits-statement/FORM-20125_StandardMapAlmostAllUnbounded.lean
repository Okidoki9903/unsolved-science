import Mathlib

/-!
# Unbounded orbits of the standard map (FORM-20125)

Problem ID: FORM-20125
Source: https://doi.org/10.5565/publmat_45201_11
Author: AIandLabor

Fornaess and Sibony, Question 2.12, ask to prove that almost all orbits of the standard map on the cylinder are unbounded when the parameter k is greater than 1. The map used here is the normalized form recorded in the earlier audit of FORM-20125.

This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory

/-- The normalized standard map with parameter `k`. The first coordinate is the
angle and the second is the momentum. -/
noncomputable def standardMap (k : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 + v.2, v.2 + k * Real.sin (v.1 + v.2))

/-- The momentum remains bounded along the forward orbit on the cylinder. -/
def HasBoundedMomentum (k : ℝ) (v : ℝ × ℝ) : Prop :=
  ∃ M : ℝ, ∀ n : ℕ, |((standardMap k)^[n] v).2| ≤ M

/-- For every parameter greater than 1, the momentum is unbounded for Lebesgue-almost
every initial point. -/
def StandardMapAlmostAllUnbounded : Prop :=
  ∀ k : ℝ, 1 < k → ∀ᵐ v ∂(volume : Measure (ℝ × ℝ)), ¬ HasBoundedMomentum k v

/-- The origin is a fixed point for every parameter. -/
theorem standardMap_zero (k : ℝ) : standardMap k (0, 0) = (0, 0) := by
  simp [standardMap]

/-- When the parameter is zero, the momentum is constant. -/
theorem standardMap_param_zero_momentum (v : ℝ × ℝ) (n : ℕ) :
    ((standardMap 0)^[n] v).2 = v.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa [standardMap] using ih

/-- The momentum changes by at most the absolute value of the parameter in one step. -/
theorem standardMap_momentum_step (k : ℝ) (v : ℝ × ℝ) :
    |(standardMap k v).2 - v.2| ≤ |k| := by
  simp only [standardMap, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg k) (Real.abs_sin_le_one _)

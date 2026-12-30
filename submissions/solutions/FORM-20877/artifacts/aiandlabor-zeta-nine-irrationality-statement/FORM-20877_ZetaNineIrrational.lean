import Mathlib

/-!
# Irrationality of ζ(9) (FORM-20877)

Problem ID: FORM-20877
Source: https://doi.org/10.5281/zenodo.22951154
Author: AIandLabor

The question is whether the sum of the reciprocals of the ninth powers of the positive integers is irrational.

This is an open question; this file records the statement and does not settle it.
-/

/-- The real series defining ζ(9). -/
noncomputable def zetaNine : ℝ :=
  ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 9

/-- The value ζ(9) is irrational. -/
def ZetaNineIrrational : Prop :=
  Irrational zetaNine

/-- The series defining ζ(9) converges. -/
theorem zetaNine_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 9) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 9) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa using (summable_nat_add_iff 1).mpr h

/-- The value ζ(9) is at least one. -/
theorem one_le_zetaNine : 1 ≤ zetaNine := by
  have h := zetaNine_summable.le_tsum 0 (fun n _ => by positivity)
  simpa [zetaNine] using h

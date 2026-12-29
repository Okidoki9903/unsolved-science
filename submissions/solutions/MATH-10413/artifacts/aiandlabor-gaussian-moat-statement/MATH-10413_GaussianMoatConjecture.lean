import Mathlib

/-!
# Gaussian moat problem
Problem ID: MATH-10413
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The Euclidean distance between two Gaussian integers. -/
noncomputable def gaussianDist (z w : GaussianInt) : ℝ :=
  Real.sqrt ((((z.re - w.re : ℤ) : ℝ)) ^ 2 + (((z.im - w.im : ℤ) : ℝ)) ^ 2)

/-- The Gaussian moat question: is there a bound `B` and an infinite sequence of distinct
Gaussian primes in which consecutive terms are at distance at most `B`? -/
def GaussianMoatConjecture : Prop :=
  ∃ B : ℝ, ∃ f : ℕ → GaussianInt,
    Function.Injective f ∧ (∀ n, Prime (f n)) ∧ ∀ n, gaussianDist (f n) (f (n + 1)) ≤ B

/-- The distance from a Gaussian integer to itself is zero. -/
theorem gaussianDist_self (z : GaussianInt) : gaussianDist z z = 0 := by
  simp [gaussianDist]

/-- Distance between Gaussian integers is symmetric. -/
theorem gaussianDist_comm (z w : GaussianInt) : gaussianDist z w = gaussianDist w z := by
  unfold gaussianDist
  congr 1
  push_cast
  ring

/-- Distances between Gaussian integers are nonnegative. -/
theorem gaussianDist_nonneg (z w : GaussianInt) : 0 ≤ gaussianDist z w :=
  Real.sqrt_nonneg _

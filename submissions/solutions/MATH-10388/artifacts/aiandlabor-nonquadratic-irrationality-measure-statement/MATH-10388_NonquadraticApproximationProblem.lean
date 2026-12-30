import Mathlib

/-!
# Approximation of non-quadratic irrational numbers (MATH-10388)

Problem ID: MATH-10388
Source: https://en.wikipedia.org/wiki/Irrationality_measure
Author: AIandLabor

The problem asks how well non-quadratic irrational numbers can be approximated by rationals, and what the irrationality measure of specific numbers such as π and the Euler–Mascheroni constant is.

This is an open question; this file records the statement and does not settle it.
-/

/-- `μ` is an irrationality measure bound for `x`: only finitely many rationals `p / q` satisfy `|x - p / q| < 1 / q ^ μ`. -/
def IsIrrationalityBound (x μ : ℝ) : Prop :=
  {q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ μ}.Finite

/-- The irrationality measure of `x`, the infimum of its irrationality bounds. -/
noncomputable def irrationalityMeasure (x : ℝ) : ℝ :=
  sInf {μ : ℝ | IsIrrationalityBound x μ}

/-- The approximation problem for non-quadratic irrationals: `M` gives the irrationality measure of every irrational real that is not a quadratic irrational. -/
def NonquadraticApproximationProblem (M : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, Irrational x → (minpoly ℚ x).natDegree ≠ 2 → M x = irrationalityMeasure x

/-- The problem of determining the irrationality measure of π. -/
def PiIrrationalityMeasureProblem (μ : ℝ) : Prop :=
  μ = irrationalityMeasure Real.pi

/-- Every rational has a positive denominator. -/
theorem rat_den_pos_real (q : ℚ) : 0 < (q.den : ℝ) := by
  exact_mod_cast q.den_pos

/-- A rational number is algebraic of degree 1, so it is not a non-quadratic irrational. -/
theorem rat_natDegree_minpoly (q : ℚ) : (minpoly ℚ (q : ℝ)).natDegree = 1 := by
  have h : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  rw [← h, minpoly.natDegree_eq_one_iff]
  exact ⟨q, rfl⟩

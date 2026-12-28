import Mathlib

/-!
# Erdős–Ulam problem (MATH-10370)

Catalog statement: Is there a dense set of points in the plane all at rational distances from one another?

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Arithmetic_geometry>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- Euclidean distance between two points of the real plane. -/
noncomputable def euclideanDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- MATH-10370: is there a dense set in the plane with all pairwise distances rational? -/
def ErdosUlamProblem : Prop :=
  ∃ S : Set (ℝ × ℝ), Dense S ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, euclideanDist p q = (r : ℝ)

theorem euclideanDist_three_four : euclideanDist (0, 0) (3, 4) = 5 := by
  norm_num [euclideanDist]

theorem euclideanDist_diagonal : euclideanDist (0, 0) (1, 1) = Real.sqrt 2 := by
  norm_num [euclideanDist]

theorem rational_axis_distances (a b : ℚ) :
    euclideanDist ((a : ℝ), 0) ((b : ℝ), 0) = ((|a - b| : ℚ) : ℝ) := by
  simp [euclideanDist, Real.sqrt_sq_eq_abs]

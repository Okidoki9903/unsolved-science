import Mathlib

/-!
# Rational dense problem (MATH-10373)

Catalog statement: Is there a point in the plane at a rational distance from all four corners of a unit square?

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Arithmetic_geometry>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- Euclidean distance between two points of the real plane. -/
noncomputable def planeDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- The four corners of the unit square. -/
def unitSquareCorners : List (ℝ × ℝ) := [(0, 0), (1, 0), (0, 1), (1, 1)]

/-- MATH-10373: is there a point in the plane at a rational distance from all four corners? -/
def ExistsPointRationalDistances : Prop :=
  ∃ p : ℝ × ℝ, ∀ c ∈ unitSquareCorners, ∃ q : ℚ, planeDist p c = (q : ℝ)

theorem corner_distance_zero_one : planeDist (0, 0) (1, 0) = 1 := by
  norm_num [planeDist]

theorem corner_distance_diagonal : planeDist (0, 0) (1, 1) = Real.sqrt 2 := by
  norm_num [planeDist]

/-- No corner of the unit square is itself a solution. -/
theorem origin_not_solution :
    ¬ (∀ c ∈ unitSquareCorners, ∃ q : ℚ, planeDist (0, 0) c = (q : ℝ)) := by
  intro h
  obtain ⟨q, hq⟩ := h (1, 1) (by simp [unitSquareCorners])
  rw [corner_distance_diagonal] at hq
  exact irrational_sqrt_two ⟨q, hq.symm⟩

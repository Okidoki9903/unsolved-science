import Mathlib

/-!
# Tammes Problem (MATH-10144)

Source: https://en.wikipedia.org/wiki/Tammes_problem
Author: AIandLabor

This is an open question; this file records the statement and does not settle it.
-/


/-- The squared Euclidean distance between two points in ℝ³. -/
def squaredDist (p q : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - q.1)^2 + (p.2.1 - q.2.1)^2 + (p.2.2 - q.2.2)^2

/-- Predicate for a point being on the unit sphere. -/
def isOnSphere (p : ℝ × ℝ × ℝ) : Prop :=
  p.1^2 + p.2.1^2 + p.2.2^2 = 1

/-- The Tammes problem asks for the maximum possible minimal chord distance between n points on the unit sphere.
The catalog restricts the problem to n > 14 with n ≠ 24. -/
noncomputable def TammesOptimalDistance (n : ℕ) (d : ℝ) : Prop :=
  (14 < n ∧ n ≠ 24) ∧ 0 ≤ d ∧
  (∃ c : Fin n → ℝ × ℝ × ℝ, (∀ i, isOnSphere (c i)) ∧ ∀ i j, i ≠ j → d^2 ≤ squaredDist (c i) (c j)) ∧
  (∀ e : ℝ, 0 ≤ e → (∃ c : Fin n → ℝ × ℝ × ℝ, (∀ i, isOnSphere (c i)) ∧ ∀ i j, i ≠ j → e^2 ≤ squaredDist (c i) (c j)) → e ≤ d)

/-- Squared distance is symmetric. -/
theorem squaredDist_symm (p q : ℝ × ℝ × ℝ) : squaredDist p q = squaredDist q p := by
  unfold squaredDist
  ring

/-- The squared distance between antipodal points on the unit sphere is 4. -/
theorem squaredDist_antipodal (p : ℝ × ℝ × ℝ) (hp : isOnSphere p) :
    squaredDist p (-p.1, -p.2.1, -p.2.2) = 4 := by
  unfold squaredDist
  unfold isOnSphere at hp
  dsimp only
  linear_combination 4 * hp

/-- An optimal separation cannot exceed 2, because any two points of the unit sphere
are at distance at most 2. -/
theorem tammesOptimalDistance_le_two (n : ℕ) (d : ℝ) (h : TammesOptimalDistance n d) : d ≤ 2 := by
  obtain ⟨hn, hd, ⟨c, hs, sep⟩, _⟩ := h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro e
    have := congrArg Fin.val e
    simp [i, j] at this
  have a := sep i j hij
  have b := hs i
  have c' := hs j
  unfold isOnSphere at b c'
  unfold squaredDist at a
  have q : 0 ≤ ((c i).1 + (c j).1)^2 + ((c i).2.1 + (c j).2.1)^2 +
      ((c i).2.2 + (c j).2.2)^2 := by positivity
  nlinarith

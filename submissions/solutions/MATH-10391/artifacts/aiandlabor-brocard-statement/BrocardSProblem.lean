import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Brocard's Problem (MATH-10391)

Formalization of Brocard's problem, which asks for all integer solutions to the equation
`n! + 1 = m^2`.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Diophantine_equations>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and verifies the known solutions
  (n=4, 5, 7). It does not settle whether there are any other solutions.
- **Definition:** Brocard's problem asks for pairs `(n, m)` such that `n! + 1 = m^2`.
-/

/-- The predicate for Brocard's problem: `n! + 1 = m^2`. -/
def IsBrocardSolution (n m : ℕ) : Prop :=
  Nat.factorial n + 1 = m ^ 2

/-- The set of known solutions to Brocard's problem. -/
def IsKnownBrocardSolution (n m : ℕ) : Prop :=
  (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71)

/-- The open question: are there any solutions to Brocard's problem other than the known ones? -/
def AreThereOtherBrocardSolutions : Prop :=
  ∃ n m : ℕ, IsBrocardSolution n m ∧ ¬ IsKnownBrocardSolution n m

theorem brocard_four : IsBrocardSolution 4 5 := by
  unfold IsBrocardSolution
  norm_num [Nat.factorial]

theorem brocard_five : IsBrocardSolution 5 11 := by
  unfold IsBrocardSolution
  norm_num [Nat.factorial]

theorem brocard_seven : IsBrocardSolution 7 71 := by
  unfold IsBrocardSolution
  norm_num [Nat.factorial]

theorem known_solutions_are_solutions :
    ∀ n m, IsKnownBrocardSolution n m → IsBrocardSolution n m := by
  rintro n m (h | h | h)
  · rw [h.1, h.2]; exact brocard_four
  · rw [h.1, h.2]; exact brocard_five
  · rw [h.1, h.2]; exact brocard_seven

theorem factorial_zero : Nat.factorial 0 = 1 := by norm_num
theorem factorial_one : Nat.factorial 1 = 1 := by norm_num
theorem factorial_two : Nat.factorial 2 = 2 := by norm_num
theorem factorial_three : Nat.factorial 3 = 6 := by norm_num [Nat.factorial]

theorem not_brocard_zero : ¬ IsBrocardSolution 0 m := by
  unfold IsBrocardSolution
  rw [factorial_zero]
  intro h
  have hm : m < 2 ∨ 2 ≤ m := by omega
  rcases hm with hm | hm
  · have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl <;> norm_num at h
  · have hmul : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    rw [pow_two] at h
    omega

theorem not_brocard_one : ¬ IsBrocardSolution 1 m := by
  unfold IsBrocardSolution
  rw [factorial_one]
  intro h
  have hm : m < 2 ∨ 2 ≤ m := by omega
  rcases hm with hm | hm
  · have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl <;> norm_num at h
  · have hmul : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    rw [pow_two] at h
    omega

theorem not_brocard_two : ¬ IsBrocardSolution 2 m := by
  unfold IsBrocardSolution
  rw [factorial_two]
  intro h
  have hm : m < 2 ∨ 2 ≤ m := by omega
  rcases hm with hm | hm
  · have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl <;> norm_num at h
  · have hmul : 2 * 2 ≤ m * m := Nat.mul_le_mul hm hm
    rw [pow_two] at h
    omega

theorem not_brocard_three : ¬ IsBrocardSolution 3 m := by
  unfold IsBrocardSolution
  rw [factorial_three]
  intro h
  have hm : m < 3 ∨ 3 ≤ m := by omega
  rcases hm with hm | hm
  · have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm' with rfl | rfl | rfl <;> norm_num at h
  · have hmul : 3 * 3 ≤ m * m := Nat.mul_le_mul hm hm
    rw [pow_two] at h
    omega

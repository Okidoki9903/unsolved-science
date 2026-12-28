import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Is 509,203 the lowest Riesel number? (MATH-10462)

Formalization of the open question whether 509,203 is the smallest Riesel number.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and verifies that
  the definition of a Riesel number is well-formed.
-/

/-- A Riesel number is an odd natural number `k` such that `k * 2^n - 1` is composite
for every natural number `n ≥ 1`. -/
def IsRiesel (k : ℕ) : Prop :=
  Odd k ∧ ∀ n : ℕ, n ≥ 1 → ¬ Nat.Prime (k * 2^n - 1)

/-- The catalog question (MATH-10462): Is 509,203 the lowest Riesel number?
This is equivalent to saying that for every odd `k < 509203`, `k` is not a Riesel number. -/
def IsLowestRiesel : Prop :=
  IsRiesel 509203 ∧ ∀ k : ℕ, k < 509203 → Odd k → ¬ IsRiesel k

/-- Verify that 1 is not a Riesel number because 1 * 2^2 - 1 = 3 (prime). -/
theorem not_riesel_one : ¬ IsRiesel 1 := by
  intro h
  have h1 := h.2 2 (by norm_num)
  rw [show 1 * 2^2 - 1 = 3 by norm_num] at h1
  exact h1 (by norm_num)

/-- Verify that 3 is not a Riesel number because 3 * 2^1 - 1 = 5 (prime). -/
theorem not_riesel_three : ¬ IsRiesel 3 := by
  intro h
  have h1 := h.2 1 (by norm_num)
  rw [show 3 * 2^1 - 1 = 5 by norm_num] at h1
  exact h1 (by norm_num)

/-- Verify that 5 is not a Riesel number because 5 * 2^1 - 1 = 9 (composite)
but 5 * 2^2 - 1 = 19 (prime). -/
theorem not_riesel_five : ¬ IsRiesel 5 := by
  intro h
  have h2 := h.2 2 (by norm_num)
  rw [show 5 * 2^2 - 1 = 19 by norm_num] at h2
  exact h2 (by norm_num)

/-- Verify that 7 is not a Riesel number because 7 * 2^1 - 1 = 13 (prime). -/
theorem not_riesel_seven : ¬ IsRiesel 7 := by
  intro h
  have h1 := h.2 1 (by norm_num)
  rw [show 7 * 2^1 - 1 = 13 by norm_num] at h1
  exact h1 (by norm_num)

import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Are There Infinitely Many Perfect Numbers? (MATH-10311)

Formalization of the open question whether there are infinitely many perfect numbers.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and verifies that
  6 and 28 are perfect numbers. It does not settle the infinitude of perfect numbers.
- **Definition:** A natural number `n` is perfect if `Nat.Perfect n`.
-/

/-- The catalog question (MATH-10311): there are infinitely many perfect numbers. -/
def InfinitelyManyPerfectNumbers : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, n > m ∧ Nat.Perfect n

/-- The first perfect number is 6. -/
theorem perfect_six : Nat.Perfect 6 := by
  decide

/-- The second perfect number is 28. -/
theorem perfect_twenty_eight : Nat.Perfect 28 := by
  decide

/-- 1 is not a perfect number. -/
theorem not_perfect_one : ¬ Nat.Perfect 1 := by
  decide

/-- 12 is not a perfect number. -/
theorem not_perfect_twelve : ¬ Nat.Perfect 12 := by
  decide

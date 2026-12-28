import Mathlib

/-!
# For any given integer b which is not a perfect power and not of the form −4k4 for integer k, are there infinitely many repunit primes to base b? (MATH-10459)

Catalog statement: For any given integer b which is not a perfect power and not of the form −4k4 for integer k, are there infinitely many repunit primes to base b?

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- An integer is a perfect power if it is an integer raised to an exponent at least 2. -/
def IsPerfectPower (b : ℤ) : Prop :=
  ∃ a : ℤ, ∃ e : ℕ, 2 ≤ e ∧ b = a ^ e

/-- The length-n repunit in base b: 1 + b + ... + b^(n-1). -/
def repunit (b : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, b ^ i

/-- MATH-10459: for every integer base b that is neither a perfect power nor
-4k^4, are there infinitely many repunit primes in base b? -/
def InfinitelyManyRepunitPrimes : Prop :=
  ∀ b : ℤ, ¬ IsPerfectPower b → (¬ ∃ k : ℤ, b = -4 * k ^ 4) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ ∃ n : ℕ, 1 ≤ n ∧ repunit b n = (p : ℤ)}

theorem repunit_two_three : repunit 2 3 = 7 := by
  norm_num [repunit, Finset.sum_range_succ]

theorem repunit_ten_two : repunit 10 2 = 11 := by
  norm_num [repunit, Finset.sum_range_succ]

theorem repunit_negative_three : repunit (-3) 3 = 7 := by
  norm_num [repunit, Finset.sum_range_succ]

theorem repunit_one_length (b : ℤ) : repunit b 1 = 1 := by
  simp [repunit]

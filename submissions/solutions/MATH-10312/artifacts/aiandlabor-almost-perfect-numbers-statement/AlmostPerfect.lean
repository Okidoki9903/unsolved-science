import Mathlib

/-!
# Almost Perfect Numbers (MATH-10312)

Formalization of the question: do any non-power of 2 almost perfect numbers exist?

- **Sources:**
  - Wikipedia, Almost perfect number: <https://en.wikipedia.org/wiki/Almost_perfect_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that `1 = 2 ^ 0` is
  almost perfect, proves that every power of `2` is almost perfect, proves that the question
  is equivalent to the existence of an almost perfect number that is not a power of `2`, and
  checks that `2`, `4`, `8` and `16` are almost perfect while `3`, `6`, `9` and `12` are
  not. It does not settle `ExistsNonPowerOfTwoAlmostPerfect`.
- **Definition:** `n` is almost perfect when `σ(n) = 2 n - 1`, where `σ` is the sum of all
  positive divisors. The question ranges over positive `n`, and `1` counts as a power of
  `2`.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

/-- `n` is almost perfect if the sum of its positive divisors equals `2 n - 1`. -/
def IsAlmostPerfect (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * n - 1

/-- The catalog question (MATH-10312): do any non-power of 2 almost perfect numbers exist? -/
def ExistsNonPowerOfTwoAlmostPerfect : Prop :=
  ∃ n : ℕ, IsAlmostPerfect n ∧ ¬ ∃ k : ℕ, n = 2 ^ k

/-- The sum of divisors of `2 ^ k` is `2 ^ (k + 1) - 1`. -/
theorem sigma_one_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by norm_num)]
  norm_num

/-- Every power of `2` is almost perfect. -/
theorem isAlmostPerfect_two_pow (k : ℕ) : IsAlmostPerfect (2 ^ k) := by
  refine ⟨Nat.two_pow_pos k, ?_⟩
  rw [sigma_one_two_pow]
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- `1` is almost perfect. -/
theorem isAlmostPerfect_one : IsAlmostPerfect 1 := by
  simpa using isAlmostPerfect_two_pow 0

/-- The question is exactly the existence of an almost perfect number outside the powers of
`2`. -/
theorem existsNonPowerOfTwoAlmostPerfect_iff :
    ExistsNonPowerOfTwoAlmostPerfect ↔
      ∃ n : ℕ, 0 < n ∧ σ 1 n = 2 * n - 1 ∧ ∀ k : ℕ, n ≠ 2 ^ k := by
  simp only [ExistsNonPowerOfTwoAlmostPerfect, IsAlmostPerfect, not_exists]
  constructor
  · rintro ⟨n, ⟨hn, hs⟩, hk⟩
    exact ⟨n, hn, hs, hk⟩
  · rintro ⟨n, hn, hs, hk⟩
    exact ⟨n, ⟨hn, hs⟩, hk⟩

/-- A negative answer means every almost perfect number is a power of `2`. -/
theorem not_exists_iff_all_powers :
    ¬ ExistsNonPowerOfTwoAlmostPerfect ↔
      ∀ n : ℕ, IsAlmostPerfect n → ∃ k : ℕ, n = 2 ^ k := by
  simp [ExistsNonPowerOfTwoAlmostPerfect]

/-! ### Small checks -/

theorem almostPerfect_2 : IsAlmostPerfect 2 := isAlmostPerfect_two_pow 1
theorem almostPerfect_4 : IsAlmostPerfect 4 := isAlmostPerfect_two_pow 2
theorem almostPerfect_8 : IsAlmostPerfect 8 := isAlmostPerfect_two_pow 3
theorem almostPerfect_16 : IsAlmostPerfect 16 := isAlmostPerfect_two_pow 4

theorem not_almostPerfect_3 : ¬ IsAlmostPerfect 3 := by
  rintro ⟨-, h⟩
  revert h
  decide

theorem not_almostPerfect_6 : ¬ IsAlmostPerfect 6 := by
  rintro ⟨-, h⟩
  revert h
  decide

theorem not_almostPerfect_9 : ¬ IsAlmostPerfect 9 := by
  rintro ⟨-, h⟩
  revert h
  decide

theorem not_almostPerfect_12 : ¬ IsAlmostPerfect 12 := by
  rintro ⟨-, h⟩
  revert h
  decide

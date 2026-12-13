import Mathlib

/-!
# Are There Infinitely Many Kynea Primes? (MATH-10437)

Formalization of the open problem asking whether infinitely many Kynea numbers are prime.

- **Sources:**
  - Wikipedia: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
  - OEIS A093069 (Kynea numbers, 1-based): <https://oeis.org/A093069>
  - OEIS A091514 (the Kynea primes themselves): <https://oeis.org/A091514>
  - OEIS A091513 (exponents `n` for which the Kynea number is prime, including `n = 0`):
    <https://oeis.org/A091513>
  - MathWorld, Near-Square Prime: <https://mathworld.wolfram.com/Near-SquarePrime.html>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement and checks the values
  `n = 0, 1, 2, 3, 4, 5, 6`. It does not prove `InfinitelyManyKyneaPrimes`.
- **Definition:** The `n`-th Kynea number is `(2^n + 1)^2 - 2`, equivalently `4^n + 2^(n+1) - 1`.
  OEIS A093069 starts at `n = 1` (`7, 23, 79, …`); the `n = 0` value is `2`, which is prime.
-/

/-- The `n`-th Kynea number: `(2^n + 1)^2 - 2`. -/
def KyneaNumber (n : ℕ) : ℕ :=
  (2 ^ n + 1) ^ 2 - 2

/-- Equivalent closed form recorded by OEIS A093069. -/
theorem kyneaNumber_eq_pow_form (n : ℕ) :
    KyneaNumber n = 4 ^ n + 2 ^ (n + 1) - 1 := by
  have hsq : (2 ^ n + 1) ^ 2 = 2 ^ (2 * n) + 2 ^ (n + 1) + 1 := by ring
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul]
  unfold KyneaNumber
  omega

/-- Open conjecture (MATH-10437): infinitely many Kynea numbers are prime. -/
def InfinitelyManyKyneaPrimes : Prop :=
  {n : ℕ | Nat.Prime (KyneaNumber n)}.Infinite

theorem kyneaNumber_zero : KyneaNumber 0 = 2 := by norm_num [KyneaNumber]
theorem kyneaNumber_one : KyneaNumber 1 = 7 := by norm_num [KyneaNumber]
theorem kyneaNumber_two : KyneaNumber 2 = 23 := by norm_num [KyneaNumber]
theorem kyneaNumber_three : KyneaNumber 3 = 79 := by norm_num [KyneaNumber]
theorem kyneaNumber_four : KyneaNumber 4 = 287 := by norm_num [KyneaNumber]
theorem kyneaNumber_five : KyneaNumber 5 = 1087 := by norm_num [KyneaNumber]
theorem kyneaNumber_six : KyneaNumber 6 = 4223 := by norm_num [KyneaNumber]

theorem prime_kyneaNumber_zero : Nat.Prime (KyneaNumber 0) := by
  rw [kyneaNumber_zero]; norm_num

theorem prime_kyneaNumber_one : Nat.Prime (KyneaNumber 1) := by
  rw [kyneaNumber_one]; norm_num

theorem prime_kyneaNumber_two : Nat.Prime (KyneaNumber 2) := by
  rw [kyneaNumber_two]; norm_num

theorem prime_kyneaNumber_three : Nat.Prime (KyneaNumber 3) := by
  rw [kyneaNumber_three]; norm_num

/-- The first composite Kynea number: `287 = 7 * 41`. -/
theorem kyneaNumber_four_eq_mul : KyneaNumber 4 = 7 * 41 := by
  rw [kyneaNumber_four]

theorem not_prime_kyneaNumber_four : ¬ Nat.Prime (KyneaNumber 4) := by
  rw [kyneaNumber_four]; norm_num

theorem prime_kyneaNumber_five : Nat.Prime (KyneaNumber 5) := by
  rw [kyneaNumber_five]; norm_num

/-- `KyneaNumber 6 = 4223 = 41 * 103` is composite. -/
theorem kyneaNumber_six_eq_mul : KyneaNumber 6 = 41 * 103 := by
  rw [kyneaNumber_six]

theorem not_prime_kyneaNumber_six : ¬ Nat.Prime (KyneaNumber 6) := by
  rw [kyneaNumber_six]; norm_num

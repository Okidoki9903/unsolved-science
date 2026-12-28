import Mathlib

/-!
# Wieferich primes to base a (MATH-10458)

Catalog statement: For any given integer a > 0, are there infinitely many primes p such that
a'p − 1 ≡ 1 (mod p2)? The catalog text "a'p − 1" is a rendering of a^(p−1), as in the
Wikipedia list: "For any given integer a > 0, are there infinitely many primes p such that
a^(p−1) ≡ 1 (mod p²)?"

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
  - Wikipedia, Wieferich prime: <https://en.wikipedia.org/wiki/Wieferich_prime>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that 1093 and 3511
  satisfy the base-2 condition, while 11 does not. It does not settle the question.
-/

/-- `p` is a Wieferich prime to base `a`: `p` is prime and `a^(p-1) ≡ 1 (mod p²)`. -/
def IsWieferichPrimeToBase (a p : ℕ) : Prop :=
  p.Prime ∧ a ^ (p - 1) ≡ 1 [MOD p ^ 2]

/-- MATH-10458: for every integer `a > 0`, there are infinitely many primes `p` with
`a^(p-1) ≡ 1 (mod p²)`. -/
def InfinitelyManyWieferichPrimesEveryBase : Prop :=
  ∀ a : ℕ, 0 < a → {p : ℕ | IsWieferichPrimeToBase a p}.Infinite

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 100000 in
theorem wieferich_base_two_1093 : IsWieferichPrimeToBase 2 1093 := by
  refine ⟨by norm_num, ?_⟩
  unfold Nat.ModEq
  decide

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 100000 in
theorem wieferich_base_two_3511 : IsWieferichPrimeToBase 2 3511 := by
  refine ⟨by norm_num, ?_⟩
  unfold Nat.ModEq
  decide

theorem not_wieferich_base_two_eleven : ¬ IsWieferichPrimeToBase 2 11 := by
  rintro ⟨-, h⟩
  unfold Nat.ModEq at h
  revert h
  decide

theorem not_wieferich_base_three_1093 : ¬ IsWieferichPrimeToBase 3 1093 := by
  rintro ⟨-, h⟩
  unfold Nat.ModEq at h
  set_option exponentiation.threshold 5000 in
  revert h
  decide

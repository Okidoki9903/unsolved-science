import Mathlib

/-!
# Are All Euclid Numbers Square-Free? (MATH-10425)

Formalization of the open problem asking whether every Euclid number is square-free.

- **Sources:**
  - Wikipedia: <https://en.wikipedia.org/wiki/Euclid_number>
  - OEIS A006862: <https://oeis.org/A006862>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file formalizes the statement and verifies the first
  seven cases (`n = 0, 1, 2, 3, 4, 5, 6`), where `EuclidNumber 6 = 30031 = 59 * 509` is
  composite yet square-free. It does not prove `EuclidSquarefreeConjecture`.
- **Implementation note:** Mathlib's `Nat.primorial n` is the product of all primes `≤ n`,
  whereas the `n`-th Euclid number uses the product of the first `n` primes (`Nat.nth Nat.Prime i`
  for `i < n`). Therefore, `Nat.primorial` is intentionally not used.
-/

/-- The `n`-th Euclid number (0-indexed): `1` plus the product of the first `n` prime numbers
(OEIS A006862). -/
noncomputable def EuclidNumber (n : ℕ) : ℕ :=
  (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) + 1

/-- Open conjecture (MATH-10425): every Euclid number is square-free. -/
def EuclidSquarefreeConjecture : Prop :=
  ∀ n : ℕ, Squarefree (EuclidNumber n)

set_option linter.unusedSimpArgs false

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := Nat.nth_prime_four_eq_eleven

private lemma nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 13)

theorem euclidNumber_zero : EuclidNumber 0 = 2 := by
  simp [EuclidNumber]

theorem euclidNumber_one : EuclidNumber 1 = 3 := by
  simp [EuclidNumber, Finset.prod_range_succ, nth_prime_0]

theorem euclidNumber_two : EuclidNumber 2 = 7 := by
  simp [EuclidNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1]

theorem euclidNumber_three : EuclidNumber 3 = 31 := by
  simp [EuclidNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2]

theorem euclidNumber_four : EuclidNumber 4 = 211 := by
  simp [EuclidNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3]

theorem euclidNumber_five : EuclidNumber 5 = 2311 := by
  simp [EuclidNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3,
    nth_prime_4]

theorem euclidNumber_six : EuclidNumber 6 = 30031 := by
  simp [EuclidNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3,
    nth_prime_4, nth_prime_5]

theorem squarefree_euclidNumber_zero : Squarefree (EuclidNumber 0) := by
  rw [euclidNumber_zero]
  exact (by norm_num : Nat.Prime 2).prime.squarefree

theorem squarefree_euclidNumber_one : Squarefree (EuclidNumber 1) := by
  rw [euclidNumber_one]
  exact (by norm_num : Nat.Prime 3).prime.squarefree

theorem squarefree_euclidNumber_two : Squarefree (EuclidNumber 2) := by
  rw [euclidNumber_two]
  exact (by norm_num : Nat.Prime 7).prime.squarefree

theorem squarefree_euclidNumber_three : Squarefree (EuclidNumber 3) := by
  rw [euclidNumber_three]
  exact (by norm_num : Nat.Prime 31).prime.squarefree

theorem squarefree_euclidNumber_four : Squarefree (EuclidNumber 4) := by
  rw [euclidNumber_four]
  exact (by norm_num : Nat.Prime 211).prime.squarefree

theorem squarefree_euclidNumber_five : Squarefree (EuclidNumber 5) := by
  rw [euclidNumber_five]
  exact (by norm_num : Nat.Prime 2311).prime.squarefree

theorem squarefree_euclidNumber_six : Squarefree (EuclidNumber 6) := by
  rw [euclidNumber_six]
  have hfac : (30031 : ℕ) = 59 * 509 := by norm_num
  rw [hfac, Nat.squarefree_mul (by norm_num : Nat.Coprime 59 509)]
  exact ⟨(by norm_num : Nat.Prime 59).prime.squarefree,
    (by norm_num : Nat.Prime 509).prime.squarefree⟩

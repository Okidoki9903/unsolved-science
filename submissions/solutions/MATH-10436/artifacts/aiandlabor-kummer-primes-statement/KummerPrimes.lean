import Mathlib

/-!
# Are There Infinitely Many Kummer Primes? (MATH-10436)

Formalization of the open problem asking whether infinitely many Kummer numbers are prime.

- **Sources:**
  - Wikipedia, Primorial prime (the page that "Kummer prime" redirects to):
    <https://en.wikipedia.org/wiki/Primorial_prime>
  - OEIS A057588 (Kummer numbers: product of the first `n` primes, minus one):
    <https://oeis.org/A057588>
  - OEIS A057705 (the prime terms of that sequence): <https://oeis.org/A057705>
  - E. E. Kummer, *Neuer elementarer Beweis des Satzes, dass die Anzahl aller
    Primzahlen eine unendliche ist*, Monatsber. Preuss. Akad. Wiss. Berlin, 1878/9
    (the `N - 1` form of Euclid's infinitude argument).
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement and checks the values
  `n = 0, …, 6`. It does not prove `InfinitelyManyKummerPrimes`.
- **Definition chosen:** a *Kummer prime* is a prime of the form
  (product of the first `n` primes) − 1, i.e. a prime term of OEIS A057588.
  This is the `p_n# − 1` side of the primorial-prime family. It is *not* the
  `p_n# + 1` family (Euclid primes, catalog MATH-10434, OEIS A014545), and it is
  *not* Mathlib's `Nat.primorial n` (product of all primes `≤ n`). See the
  module comment in the companion Euclid-number formalization MATH-10425, and
  the `spec_issue` on this submission, for why the first-`n`-primes convention
  is the one used here.
-/

/-- The `n`-th Kummer number (0-indexed): one less than the product of the first
`n` prime numbers (OEIS A057588 is the 1-based sequence `1, 5, 29, 209, …`).
The empty product makes `KummerNumber 0 = 0`. -/
noncomputable def KummerNumber (n : ℕ) : ℕ :=
  (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1

/-- Open conjecture (MATH-10436): infinitely many Kummer numbers are prime. -/
def InfinitelyManyKummerPrimes : Prop :=
  {n : ℕ | Nat.Prime (KummerNumber n)}.Infinite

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

theorem kummerNumber_zero : KummerNumber 0 = 0 := by
  simp [KummerNumber]

theorem kummerNumber_one : KummerNumber 1 = 1 := by
  simp [KummerNumber, Finset.prod_range_succ, nth_prime_0]

theorem kummerNumber_two : KummerNumber 2 = 5 := by
  simp [KummerNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1]

theorem kummerNumber_three : KummerNumber 3 = 29 := by
  simp [KummerNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2]

theorem kummerNumber_four : KummerNumber 4 = 209 := by
  simp [KummerNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3]

theorem kummerNumber_five : KummerNumber 5 = 2309 := by
  simp [KummerNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3,
    nth_prime_4]

theorem kummerNumber_six : KummerNumber 6 = 30029 := by
  simp [KummerNumber, Finset.prod_range_succ, nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3,
    nth_prime_4, nth_prime_5]

theorem not_prime_kummerNumber_zero : ¬ Nat.Prime (KummerNumber 0) := by
  rw [kummerNumber_zero]
  exact Nat.not_prime_zero

theorem not_prime_kummerNumber_one : ¬ Nat.Prime (KummerNumber 1) := by
  rw [kummerNumber_one]
  exact Nat.not_prime_one

theorem prime_kummerNumber_two : Nat.Prime (KummerNumber 2) := by
  rw [kummerNumber_two]; norm_num

theorem prime_kummerNumber_three : Nat.Prime (KummerNumber 3) := by
  rw [kummerNumber_three]; norm_num

/-- The first composite positive Kummer number: `209 = 11 * 19`. -/
theorem kummerNumber_four_eq_mul : KummerNumber 4 = 11 * 19 := by
  rw [kummerNumber_four]

theorem not_prime_kummerNumber_four : ¬ Nat.Prime (KummerNumber 4) := by
  rw [kummerNumber_four]; norm_num

theorem prime_kummerNumber_five : Nat.Prime (KummerNumber 5) := by
  rw [kummerNumber_five]; norm_num

theorem prime_kummerNumber_six : Nat.Prime (KummerNumber 6) := by
  rw [kummerNumber_six]; norm_num

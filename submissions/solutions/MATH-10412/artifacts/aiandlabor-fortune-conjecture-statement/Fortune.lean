import Mathlib

/-!
# Fortune's Conjecture (MATH-10412)

Formalization of Fortune's conjecture: no Fortunate number is composite.

- **Sources:**
  - Wikipedia, Fortunate number: <https://en.wikipedia.org/wiki/Fortune%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that the Fortunate
  number is well defined, proves that it is greater than `1` and that adding it to the
  corresponding primorial gives a prime, proves minimality, and checks that the first four
  Fortunate numbers are `3`, `5`, `7` and `13`, all prime. It does not prove
  `FortuneConjecture`.
- **Definition:** The Fortunate number for the product of the first `n + 1` primes is the
  smallest integer `m > 1` such that that primorial plus `m` is prime. The index `n` is
  `0`-based, so `fortunateNumber 0 = 3`.
-/

open Nat

/-- For any natural number `N` there is some `m > 1` with `N + m` prime. -/
lemma exists_one_lt_prime_add (N : ℕ) : ∃ m, 1 < m ∧ Nat.Prime (N + m) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 2)
  refine ⟨p - N, by omega, ?_⟩
  have hsum : N + (p - N) = p := by omega
  rw [hsum]
  exact hp_prime

/-- The `n`-th Fortunate number (`0`-indexed): the smallest integer `m > 1` such that the
product of the first `n + 1` primes, plus `m`, is prime. -/
noncomputable def fortunateNumber (n : ℕ) : ℕ :=
  Nat.find (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime n)))

/-- The Fortunate number is greater than `1`, and adding it to the primorial gives a prime. -/
lemma fortunateNumber_spec (n : ℕ) :
    1 < fortunateNumber n ∧
      Nat.Prime (primorial (Nat.nth Nat.Prime n) + fortunateNumber n) :=
  Nat.find_spec (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime n)))

/-- Minimality: no smaller integer `m > 1` makes the primorial plus `m` prime. -/
lemma fortunateNumber_le (n m : ℕ) (hm : 1 < m)
    (hp : Nat.Prime (primorial (Nat.nth Nat.Prime n) + m)) :
    fortunateNumber n ≤ m :=
  Nat.find_min' (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime n))) ⟨hm, hp⟩

/-- Fortune's conjecture (MATH-10412): every Fortunate number is prime, equivalently none is
composite. -/
def FortuneConjecture : Prop :=
  ∀ n : ℕ, Nat.Prime (fortunateNumber n)

/-- The conjecture is equivalent to: no Fortunate number is composite. -/
theorem fortuneConjecture_iff_no_composite :
    FortuneConjecture ↔ ∀ n : ℕ, ¬ (¬ Nat.Prime (fortunateNumber n) ∧ 1 < fortunateNumber n) := by
  constructor
  · intro h n hn
    exact hn.1 (h n)
  · intro h n
    by_contra hn
    exact h n ⟨hn, (fortunateNumber_spec n).1⟩

/-! ### The first four Fortunate numbers -/

theorem fortunateNumber_zero : fortunateNumber 0 = 3 := by
  have hp : primorial (Nat.nth Nat.Prime 0) = 2 := by
    rw [Nat.nth_prime_zero_eq_two]
    decide
  show Nat.find (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime 0))) = 3
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · show Nat.Prime (primorial (Nat.nth Nat.Prime 0) + 3)
    rw [hp]
    norm_num
  · rintro m hm ⟨hm1, hmp⟩
    rw [hp] at hmp
    interval_cases m
    norm_num at hmp

theorem fortunateNumber_one : fortunateNumber 1 = 5 := by
  have hp : primorial (Nat.nth Nat.Prime 1) = 6 := by
    rw [Nat.nth_prime_one_eq_three]
    decide
  show Nat.find (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime 1))) = 5
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · show Nat.Prime (primorial (Nat.nth Nat.Prime 1) + 5)
    rw [hp]
    norm_num
  · rintro m hm ⟨hm1, hmp⟩
    rw [hp] at hmp
    interval_cases m <;> norm_num at hmp

theorem fortunateNumber_two : fortunateNumber 2 = 7 := by
  have hp : primorial (Nat.nth Nat.Prime 2) = 30 := by
    rw [Nat.nth_prime_two_eq_five]
    decide
  show Nat.find (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime 2))) = 7
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · show Nat.Prime (primorial (Nat.nth Nat.Prime 2) + 7)
    rw [hp]
    norm_num
  · rintro m hm ⟨hm1, hmp⟩
    rw [hp] at hmp
    interval_cases m <;> norm_num at hmp

theorem fortunateNumber_three : fortunateNumber 3 = 13 := by
  have hp : primorial (Nat.nth Nat.Prime 3) = 210 := by
    rw [Nat.nth_prime_three_eq_seven]
    decide
  show Nat.find (exists_one_lt_prime_add (primorial (Nat.nth Nat.Prime 3))) = 13
  rw [Nat.find_eq_iff]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · show Nat.Prime (primorial (Nat.nth Nat.Prime 3) + 13)
    rw [hp]
    norm_num
  · rintro m hm ⟨hm1, hmp⟩
    rw [hp] at hmp
    interval_cases m <;> norm_num at hmp

theorem prime_fortunateNumber_zero : Nat.Prime (fortunateNumber 0) := by
  rw [fortunateNumber_zero]
  norm_num

theorem prime_fortunateNumber_one : Nat.Prime (fortunateNumber 1) := by
  rw [fortunateNumber_one]
  norm_num

theorem prime_fortunateNumber_two : Nat.Prime (fortunateNumber 2) := by
  rw [fortunateNumber_two]
  norm_num

theorem prime_fortunateNumber_three : Nat.Prime (fortunateNumber 3) := by
  rw [fortunateNumber_three]
  norm_num

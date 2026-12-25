import Mathlib

/-!
# Brocard's Conjecture (MATH-10404)

Formalization of Brocard's conjecture: there are always at least four primes between
the squares of two consecutive primes, except between `2^2` and `3^2`.

- **Sources:**
  - Wikipedia, Brocard's conjecture: <https://en.wikipedia.org/wiki/Brocard%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - DeepMind formal-conjectures, `Wikipedia/BrocardConjecture.lean`:
    <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/BrocardConjecture.lean>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, checks the excluded
  interval `(4, 9)` (which contains only `5` and `7`), and checks the intervals starting
  at the squares of `3, 5, 7, 11`. It does not prove `BrocardConjecture`.
- **Definition:** "Between" is strict, so the primes counted are those in the open
  interval `(p^2, q^2)`. Two primes are consecutive when both are prime, `p < q`, and no
  prime lies strictly between them. The exception "aside from `2^2` and `3^2`" is the
  pair `(p, q) = (2, 3)`. Equivalently, with `p_n` the `n`-th prime and `p_1 = 2`,
  `π(p_{n+1}^2) - π(p_n^2) ≥ 4` for every `n ≥ 2`.
-/

open Finset

set_option maxRecDepth 10000

/-- The number of primes strictly between `a` and `b`. -/
def primesStrictlyBetween (a b : ℕ) : ℕ :=
  ((Ioo a b).filter Nat.Prime).card

/-- `p` and `q` are consecutive primes: both prime, `p < q`, and no prime strictly between. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r → r < q → False

/-- The catalog statement (MATH-10404): for consecutive primes `p < q`, other than the
pair `(2, 3)`, at least four primes lie strictly between `p^2` and `q^2`. -/
def BrocardConjecture : Prop :=
  ∀ p q : ℕ, ConsecutivePrimes p q → (p, q) ≠ (2, 3) →
    4 ≤ primesStrictlyBetween (p ^ 2) (q ^ 2)

/-- The same statement indexed by `Nat.nth Nat.Prime`, which is 0-based:
`Nat.nth Nat.Prime 0 = 2`, so the hypothesis `1 ≤ n` starts at the prime `3`.
This is the form used by formal-conjectures. -/
def BrocardConjectureNth : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    4 ≤ primesStrictlyBetween ((Nat.nth Nat.Prime n) ^ 2) ((Nat.nth Nat.Prime (n + 1)) ^ 2)

/-- The excluded interval `(2^2, 3^2) = (4, 9)` contains exactly the primes `5` and `7`. -/
theorem primesStrictlyBetween_four_nine : primesStrictlyBetween (2 ^ 2) (3 ^ 2) = 2 := by
  decide

theorem not_four_le_primesStrictlyBetween_four_nine :
    ¬ 4 ≤ primesStrictlyBetween (2 ^ 2) (3 ^ 2) := by
  rw [primesStrictlyBetween_four_nine]
  decide

theorem consecutivePrimes_two_three : ConsecutivePrimes 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro r _ h1 h2
  omega

theorem consecutivePrimes_three_five : ConsecutivePrimes 3 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro r hr h1 h2
  have : r = 4 := by omega
  subst this
  exact absurd hr (by norm_num)

theorem consecutivePrimes_five_seven : ConsecutivePrimes 5 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro r hr h1 h2
  have : r = 6 := by omega
  subst this
  exact absurd hr (by norm_num)

theorem consecutivePrimes_seven_eleven : ConsecutivePrimes 7 11 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro r hr h1 h2
  interval_cases r <;> exact absurd hr (by norm_num)

theorem consecutivePrimes_eleven_thirteen : ConsecutivePrimes 11 13 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro r hr h1 h2
  have : r = 12 := by omega
  subst this
  exact absurd hr (by norm_num)

/-- Between `3^2 = 9` and `5^2 = 25` there are five primes: `11, 13, 17, 19, 23`. -/
theorem primesStrictlyBetween_nine_twentyfive :
    primesStrictlyBetween (3 ^ 2) (5 ^ 2) = 5 := by
  decide

theorem brocard_three_five : 4 ≤ primesStrictlyBetween (3 ^ 2) (5 ^ 2) := by
  rw [primesStrictlyBetween_nine_twentyfive]
  decide

/-- Between `5^2 = 25` and `7^2 = 49` there are six primes. -/
theorem primesStrictlyBetween_twentyfive_fortynine :
    primesStrictlyBetween (5 ^ 2) (7 ^ 2) = 6 := by
  decide

theorem brocard_five_seven : 4 ≤ primesStrictlyBetween (5 ^ 2) (7 ^ 2) := by
  rw [primesStrictlyBetween_twentyfive_fortynine]
  decide

/-- Between `7^2 = 49` and `11^2 = 121` there are fifteen primes. -/
theorem primesStrictlyBetween_fortynine_onehundredtwentyone :
    primesStrictlyBetween (7 ^ 2) (11 ^ 2) = 15 := by
  decide

theorem brocard_seven_eleven : 4 ≤ primesStrictlyBetween (7 ^ 2) (11 ^ 2) := by
  rw [primesStrictlyBetween_fortynine_onehundredtwentyone]
  decide

/-- Between `11^2 = 121` and `13^2 = 169` there are nine primes. -/
theorem primesStrictlyBetween_121_169 :
    primesStrictlyBetween (11 ^ 2) (13 ^ 2) = 9 := by
  decide

theorem brocard_eleven_thirteen : 4 ≤ primesStrictlyBetween (11 ^ 2) (13 ^ 2) := by
  rw [primesStrictlyBetween_121_169]
  decide

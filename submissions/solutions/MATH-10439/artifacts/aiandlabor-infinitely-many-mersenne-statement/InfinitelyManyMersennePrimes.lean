import Mathlib

/-!
# Are there infinitely many Mersenne primes (Lenstra–Pomerance–Wagstaff conjecture); equivalently, infinitely many even perfect numbers? (MATH-10439)

Catalog statement: Are there infinitely many Mersenne primes (Lenstra–Pomerance–Wagstaff conjecture); equivalently, infinitely many even perfect numbers?

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- A Mersenne prime is a prime of the form 2^n - 1. -/
def IsMersennePrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ n : ℕ, p = 2 ^ n - 1

/-- MATH-10439: are there infinitely many Mersenne primes? -/
def InfinitelyManyMersennePrimes : Prop :=
  Set.Infinite {p : ℕ | IsMersennePrime p}

theorem mersenne_prime_three : IsMersennePrime 3 :=
  ⟨by norm_num, 2, by norm_num⟩

theorem mersenne_prime_seven : IsMersennePrime 7 :=
  ⟨by norm_num, 3, by norm_num⟩

theorem mersenne_prime_thirty_one : IsMersennePrime 31 :=
  ⟨by norm_num, 5, by norm_num⟩

theorem not_mersenne_prime_fifteen : ¬ IsMersennePrime 15 := by
  intro h
  have hp := h.1
  norm_num at hp

import Mathlib

/-!
# Wilson Primes (MATH-10451)

Formalization of the question: are there infinitely many Wilson primes?

- **Sources:**
  - Wikipedia, Wilson prime: <https://en.wikipedia.org/wiki/Wilson_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that infinitude is
  equivalent to the existence of arbitrarily large Wilson primes, proves that every Wilson
  prime is prime, and checks that `5` and `13` are Wilson primes while `1`, `2`, `3`,
  `7` and `11` are not. It does not settle `InfinitelyManyWilsonPrimes`.
- **Definition:** `p` is a Wilson prime when `p` is prime and `p ^ 2 ∣ (p - 1)! + 1`.
-/

/-- `p` is a Wilson prime if `p` is prime and `p ^ 2` divides `(p - 1)! + 1`. -/
def IsWilsonPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ^ 2 ∣ (p - 1).factorial + 1

/-- The catalog question (MATH-10451): are there infinitely many Wilson primes? -/
def InfinitelyManyWilsonPrimes : Prop :=
  {p : ℕ | IsWilsonPrime p}.Infinite

/-- Every Wilson prime is prime. -/
theorem IsWilsonPrime.prime {p : ℕ} (h : IsWilsonPrime p) : p.Prime := h.1

/-- Infinitely many Wilson primes is equivalent to Wilson primes being unbounded. -/
theorem infinitelyManyWilsonPrimes_iff_unbounded :
    InfinitelyManyWilsonPrimes ↔ ∀ N : ℕ, ∃ p : ℕ, N < p ∧ IsWilsonPrime p := by
  unfold InfinitelyManyWilsonPrimes
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hp, hNp⟩ := h N
    exact ⟨p, hNp, hp⟩
  · intro h N
    obtain ⟨p, hNp, hp⟩ := h N
    exact ⟨p, hp, hNp⟩

/-- A finite set of Wilson primes cannot contain all of them if there are infinitely many. -/
theorem infinitelyManyWilsonPrimes_not_bounded (h : InfinitelyManyWilsonPrimes) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ IsWilsonPrime p :=
  infinitelyManyWilsonPrimes_iff_unbounded.mp h N

/-! ### Small checks -/

theorem isWilsonPrime_five : IsWilsonPrime 5 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem isWilsonPrime_thirteen : IsWilsonPrime 13 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem not_isWilsonPrime_one : ¬ IsWilsonPrime 1 := by
  rintro ⟨h, -⟩
  exact Nat.not_prime_one h

theorem not_isWilsonPrime_two : ¬ IsWilsonPrime 2 := by
  rintro ⟨-, h⟩
  revert h
  decide

theorem not_isWilsonPrime_three : ¬ IsWilsonPrime 3 := by
  rintro ⟨-, h⟩
  revert h
  decide

theorem not_isWilsonPrime_seven : ¬ IsWilsonPrime 7 := by
  rintro ⟨-, h⟩
  revert h
  decide

theorem not_isWilsonPrime_eleven : ¬ IsWilsonPrime 11 := by
  rintro ⟨-, h⟩
  revert h
  decide

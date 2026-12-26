import Mathlib

/-!
# Pell Primes (MATH-10442)

Formalization of the open problem asking whether there are infinitely many Pell primes,
i.e. prime numbers occurring in the Pell sequence `P_0 = 0`, `P_1 = 1`,
`P_{n+2} = 2 * P_{n+1} + P_n`.

- **Sources:**
  - Wikipedia, Pell number: <https://en.wikipedia.org/wiki/Pell_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `pellNumber`, `IsPellPrime`, and
  `InfinitelyManyPellPrimes`, proves that `pellNumber` is strictly increasing and that
  infinitude of Pell primes is equivalent to infinitude of indices `n` with
  `(pellNumber n).Prime`, and checks `n = 0, 1, 2, 3, 4, 5, 6`. It does not settle
  `InfinitelyManyPellPrimes`.
-/

/-- The `n`-th Pell number: `P_0 = 0`, `P_1 = 1`, `P_{n+2} = 2 * P_{n+1} + P_n`. -/
def pellNumber : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellNumber (n + 1) + pellNumber n

/-- A natural number is a Pell prime if it is prime and equal to `pellNumber n` for some `n`. -/
def IsPellPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, pellNumber n = p

/-- Open problem (MATH-10442): are there infinitely many Pell primes? -/
def InfinitelyManyPellPrimes : Prop :=
  Set.Infinite {p : ℕ | IsPellPrime p}

/-- The Pell sequence is strictly increasing. -/
theorem pellNumber_strictMono : StrictMono pellNumber := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pellNumber]
    omega

/-- Infinitely many Pell primes is equivalent to infinitely many indices `n` whose Pell number
is prime, since `pellNumber` is injective. -/
theorem infinitelyManyPellPrimes_iff_indices :
    InfinitelyManyPellPrimes ↔ Set.Infinite {n : ℕ | (pellNumber n).Prime} := by
  unfold InfinitelyManyPellPrimes IsPellPrime
  have hset :
      {p : ℕ | p.Prime ∧ ∃ n : ℕ, pellNumber n = p} =
        pellNumber '' {n : ℕ | (pellNumber n).Prime} := by
    ext p
    constructor
    · rintro ⟨hp, n, rfl⟩
      exact ⟨n, hp, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn, n, rfl⟩
  rw [hset, Set.infinite_image_iff pellNumber_strictMono.injective.injOn]

/-! ### Small checks -/

theorem pellNumber_zero : pellNumber 0 = 0 := rfl

theorem pellNumber_one : pellNumber 1 = 1 := rfl

theorem isPellPrime_two : IsPellPrime 2 :=
  ⟨by norm_num, 2, rfl⟩

theorem isPellPrime_five : IsPellPrime 5 :=
  ⟨by norm_num, 3, rfl⟩

theorem not_prime_pellNumber_four : ¬ (pellNumber 4).Prime := by
  norm_num [pellNumber]

theorem isPellPrime_twentyNine : IsPellPrime 29 :=
  ⟨by norm_num, 5, rfl⟩

theorem not_prime_pellNumber_six : ¬ (pellNumber 6).Prime := by
  norm_num [pellNumber]

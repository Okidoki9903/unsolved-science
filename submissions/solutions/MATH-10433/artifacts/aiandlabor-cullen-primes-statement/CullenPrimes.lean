import Mathlib

/-!
# Cullen Primes (MATH-10433)

Formalization of the open problem asking whether there are infinitely many Cullen primes,
i.e. prime numbers of the form `C_n = n * 2^n + 1` for `n : ℕ`.

- **Sources:**
  - Wikipedia, Cullen number: <https://en.wikipedia.org/wiki/Cullen_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `cullenNumber`, `IsCullenPrime`, and
  `InfinitelyManyCullenPrimes`, proves that `cullenNumber` is strictly increasing and that
  infinitude of Cullen primes is equivalent to infinitude of indices `n` with `(cullenNumber n).Prime`,
  and checks small indices `n = 0, 1, 2, 3, 4, 5`. It does not settle `InfinitelyManyCullenPrimes`.
-/

/-- The `n`-th Cullen number `C_n = n * 2^n + 1`. -/
def cullenNumber (n : ℕ) : ℕ :=
  n * 2 ^ n + 1

/-- A natural number is a Cullen prime if it is prime and equal to `cullenNumber n` for some `n`. -/
def IsCullenPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, cullenNumber n = p

/-- Open problem (MATH-10433): are there infinitely many Cullen primes? -/
def InfinitelyManyCullenPrimes : Prop :=
  Set.Infinite {p : ℕ | IsCullenPrime p}

/-- The Cullen sequence is strictly increasing. -/
theorem cullenNumber_strictMono : StrictMono cullenNumber := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold cullenNumber
  have hpos : 0 < 2 ^ n := by positivity
  rw [pow_succ]
  nlinarith

/-- Infinitely many Cullen primes is equivalent to infinitely many indices `n` whose Cullen
number is prime, since `cullenNumber` is injective. -/
theorem infinitelyManyCullenPrimes_iff_indices :
    InfinitelyManyCullenPrimes ↔ Set.Infinite {n : ℕ | (cullenNumber n).Prime} := by
  unfold InfinitelyManyCullenPrimes IsCullenPrime
  have hset :
      {p : ℕ | p.Prime ∧ ∃ n : ℕ, cullenNumber n = p} =
        cullenNumber '' {n : ℕ | (cullenNumber n).Prime} := by
    ext p
    constructor
    · rintro ⟨hp, n, rfl⟩
      exact ⟨n, hp, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn, n, rfl⟩
  rw [hset, Set.infinite_image_iff cullenNumber_strictMono.injective.injOn]

/-! ### Small checks -/

theorem cullenNumber_zero : cullenNumber 0 = 1 := by
  norm_num [cullenNumber]

theorem not_prime_cullenNumber_zero : ¬ (cullenNumber 0).Prime := by
  norm_num [cullenNumber]

theorem isCullenPrime_three : IsCullenPrime 3 :=
  ⟨by norm_num, 1, by norm_num [cullenNumber]⟩

theorem not_prime_cullenNumber_two : ¬ (cullenNumber 2).Prime := by
  norm_num [cullenNumber]

theorem not_prime_cullenNumber_three : ¬ (cullenNumber 3).Prime := by
  norm_num [cullenNumber]

theorem not_prime_cullenNumber_four : ¬ (cullenNumber 4).Prime := by
  norm_num [cullenNumber]

theorem not_prime_cullenNumber_five : ¬ (cullenNumber 5).Prime := by
  norm_num [cullenNumber]

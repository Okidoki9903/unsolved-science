import Mathlib

/-!
# Fibonacci Primes (MATH-10435)

Formalization of the open problem asking whether there are infinitely many Fibonacci primes,
i.e. prime numbers that appear in the Fibonacci sequence `Nat.fib`.

- **Sources:**
  - Wikipedia, Fibonacci prime: <https://en.wikipedia.org/wiki/Fibonacci_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsFibonacciPrime` and
  `InfinitelyManyFibonacciPrimes`, proves that `Nat.fib` is strictly increasing on indices `n ≥ 2`
  and hence injective on prime-producing indices (giving equivalence between infinitely many
  Fibonacci primes and infinitely many indices `n` with `(Nat.fib n).Prime`), and checks
  `F_3 = 2, F_4 = 3, F_5 = 5, F_7 = 13, F_11 = 89` and compositeness of `F_6 = 8`.
  It does not settle `InfinitelyManyFibonacciPrimes`.
-/

/-- A natural number is a Fibonacci prime if it is prime and equal to `Nat.fib n` for some `n`. -/
def IsFibonacciPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, Nat.fib n = p

/-- Open problem (MATH-10435): are there infinitely many Fibonacci primes? -/
def InfinitelyManyFibonacciPrimes : Prop :=
  Set.Infinite {p : ℕ | IsFibonacciPrime p}

/-- `Nat.fib k < Nat.fib (k + 1)` for all `k ≥ 2`. -/
theorem fib_lt_fib_succ_of_two_le {k : ℕ} (hk : 2 ≤ k) : Nat.fib k < Nat.fib (k + 1) := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
  have hfib : Nat.fib (j + 2 + 1) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have hpos : 0 < Nat.fib (j + 1) := Nat.fib_pos.mpr (by omega)
  omega

/-- `Nat.fib` is strictly increasing on indices `n ≥ 2`. -/
theorem fib_lt_fib_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) : Nat.fib m < Nat.fib n := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨d, rfl⟩
  induction d with
  | zero =>
    simpa using fib_lt_fib_succ_of_two_le hm
  | succ d ih =>
    have hstep := fib_lt_fib_succ_of_two_le (k := m + 1 + d) (by omega)
    have hEq : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    rw [hEq]
    exact lt_trans (ih (by omega)) hstep

/-- Any index `n` whose Fibonacci number is prime satisfies `3 ≤ n`. -/
theorem three_le_of_fib_prime {n : ℕ} (h : (Nat.fib n).Prime) : 3 ≤ n := by
  by_contra hlt
  have hn : n < 3 := by omega
  interval_cases n <;> norm_num [Nat.fib] at h

/-- Infinitely many Fibonacci primes is equivalent to infinitely many indices `n` with
`(Nat.fib n).Prime`. -/
theorem infinitelyManyFibonacciPrimes_iff_indices :
    InfinitelyManyFibonacciPrimes ↔ Set.Infinite {n : ℕ | (Nat.fib n).Prime} := by
  unfold InfinitelyManyFibonacciPrimes IsFibonacciPrime
  have hinj : Set.InjOn Nat.fib {n : ℕ | (Nat.fib n).Prime} := by
    intro a ha b hb hab
    have ha2 : 2 ≤ a := by have := three_le_of_fib_prime ha; omega
    have hb2 : 2 ≤ b := by have := three_le_of_fib_prime hb; omega
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ne_of_lt (fib_lt_fib_of_two_le ha2 hlt))
    · rfl
    · exact absurd hab.symm (ne_of_lt (fib_lt_fib_of_two_le hb2 hgt))
  have hset :
      {p : ℕ | p.Prime ∧ ∃ n : ℕ, Nat.fib n = p} =
        Nat.fib '' {n : ℕ | (Nat.fib n).Prime} := by
    ext p
    constructor
    · rintro ⟨hp, n, rfl⟩
      exact ⟨n, hp, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨hn, n, rfl⟩
  rw [hset, Set.infinite_image_iff hinj]

/-! ### Small checks -/

theorem isFibonacciPrime_two : IsFibonacciPrime 2 :=
  ⟨by norm_num, 3, by decide⟩

theorem isFibonacciPrime_three : IsFibonacciPrime 3 :=
  ⟨by norm_num, 4, by decide⟩

theorem isFibonacciPrime_five : IsFibonacciPrime 5 :=
  ⟨by norm_num, 5, by decide⟩

theorem isFibonacciPrime_thirteen : IsFibonacciPrime 13 :=
  ⟨by norm_num, 7, by decide⟩

theorem isFibonacciPrime_eighty_nine : IsFibonacciPrime 89 :=
  ⟨by norm_num, 11, by decide⟩

theorem not_prime_fib_six : ¬ (Nat.fib 6).Prime := by
  have h : Nat.fib 6 = 8 := by decide
  rw [h]
  norm_num

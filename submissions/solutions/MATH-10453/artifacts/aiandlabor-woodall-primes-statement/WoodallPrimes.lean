import Mathlib

/-!
# Woodall Primes (MATH-10453)

Formalization of the question: are there infinitely many Woodall primes?

- **Sources:**
  - Wikipedia, Woodall number: <https://en.wikipedia.org/wiki/Woodall_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines the `n`-th Woodall number `W_n = n * 2 ^ n - 1`
  for `n ≥ 1` and Woodall primes, proves that `woodallNumber` is strictly increasing on
  positive integers, proves that infinitude of the set of Woodall primes is equivalent to
  infinitude of the set of positive indices `n` with `(woodallNumber n).Prime` and to
  unboundedness, and checks that `W_2 = 7`, `W_3 = 23`, and `W_6 = 383` are prime while
  `W_1 = 1`, `W_4 = 63`, and `W_5 = 159` are not. It does not settle
  `InfinitelyManyWoodallPrimes`.
-/

/-- The `n`-th Woodall number `W_n = n * 2 ^ n - 1`. -/
def woodallNumber (n : ℕ) : ℕ :=
  n * 2 ^ n - 1

/-- `p` is a Woodall prime if `p` is prime and `p = woodallNumber n` for some `n ≥ 1`. -/
def IsWoodallPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ p = woodallNumber n

/-- The catalog question (MATH-10453): are there infinitely many Woodall primes? -/
def InfinitelyManyWoodallPrimes : Prop :=
  {p : ℕ | IsWoodallPrime p}.Infinite

/-- `woodallNumber` is strictly increasing on `ℕ`. -/
theorem woodallNumber_strictMono : StrictMono woodallNumber := by
  intro a b hab
  unfold woodallNumber
  have hpow : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have h1 : 2 ≤ b * 2 ^ b := by
    have hb : 1 ≤ b := by omega
    have hp : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    nlinarith
  have hmul : a * 2 ^ a < b * 2 ^ b := by
    calc a * 2 ^ a < b * 2 ^ a := Nat.mul_lt_mul_of_pos_right hab (by positivity)
    _ ≤ b * 2 ^ b := Nat.mul_le_mul_left b (le_of_lt hpow)
  omega

/-- Infinitely many Woodall primes is equivalent to infinitely many indices `n ≥ 1` with
`(woodallNumber n).Prime`. -/
theorem infinitelyManyWoodallPrimes_iff_indices :
    InfinitelyManyWoodallPrimes ↔ {n : ℕ | 1 ≤ n ∧ (woodallNumber n).Prime}.Infinite := by
  have hset :
      {p : ℕ | IsWoodallPrime p} =
        woodallNumber '' {n : ℕ | 1 ≤ n ∧ (woodallNumber n).Prime} := by
    ext p
    constructor
    · rintro ⟨hp, n, hn, rfl⟩
      exact ⟨n, ⟨hn, hp⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hp⟩, rfl⟩
      exact ⟨hp, n, hn, rfl⟩
  unfold InfinitelyManyWoodallPrimes
  rw [hset, Set.infinite_image_iff (fun _ _ _ _ h => woodallNumber_strictMono.injective h)]

/-- Equivalently, for every `N : ℕ` there exists `n > N` with `1 ≤ n` and
`(woodallNumber n).Prime`. -/
theorem infinitelyManyWoodallPrimes_iff_unbounded :
    InfinitelyManyWoodallPrimes ↔ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (woodallNumber n).Prime := by
  rw [infinitelyManyWoodallPrimes_iff_indices, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨n, ⟨-, hp⟩, hNn⟩ := h N
    exact ⟨n, hNn, hp⟩
  · intro h N
    obtain ⟨n, hNn, hp⟩ := h N
    exact ⟨n, ⟨by omega, hp⟩, hNn⟩

/-! ### Small checks -/

theorem isWoodallPrime_7 : IsWoodallPrime 7 :=
  ⟨by norm_num, 2, by norm_num, by unfold woodallNumber; norm_num⟩

theorem isWoodallPrime_23 : IsWoodallPrime 23 :=
  ⟨by norm_num, 3, by norm_num, by unfold woodallNumber; norm_num⟩

theorem isWoodallPrime_383 : IsWoodallPrime 383 :=
  ⟨by norm_num, 6, by norm_num, by unfold woodallNumber; norm_num⟩

theorem not_woodall_1_prime : ¬ (woodallNumber 1).Prime := by
  unfold woodallNumber; norm_num

theorem not_woodall_4_prime : ¬ (woodallNumber 4).Prime := by
  unfold woodallNumber; norm_num

theorem not_woodall_5_prime : ¬ (woodallNumber 5).Prime := by
  unfold woodallNumber; norm_num

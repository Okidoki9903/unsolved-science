import Mathlib

/-!
# Wagstaff Primes (MATH-10449)

Formalization of the open problem asking whether there are infinitely many Wagstaff primes,
i.e. prime numbers of the form `(2^p + 1) / 3` with `p` an odd prime.

- **Sources:**
  - Wikipedia, Wagstaff prime: <https://en.wikipedia.org/wiki/Wagstaff_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `wagstaffNumber`, `IsWagstaffPrime`, and
  `InfinitelyManyWagstaffPrimes`, proves that `3 ∣ 2^n + 1` for every odd `n` (so the division
  in `wagstaffNumber n` is exact), proves that `wagstaffNumber` is injective on odd indices and
  hence that infinitely many Wagstaff primes is equivalent to infinitely many odd prime exponents
  `p` with `(wagstaffNumber p).Prime`, and checks `p = 3, 5, 7, 11, 13`.
  It does not settle `InfinitelyManyWagstaffPrimes`.
-/

/-- The Wagstaff number `(2^p + 1) / 3`. -/
def wagstaffNumber (p : ℕ) : ℕ :=
  (2 ^ p + 1) / 3

/-- For every odd natural number `n`, `3` divides `2^n + 1`. -/
theorem three_dvd_two_pow_add_one_of_odd {n : ℕ} (hn : Odd n) : 3 ∣ 2 ^ n + 1 := by
  rcases hn with ⟨k, rfl⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hEq : 2 ^ (2 * (k + 1) + 1) + 1 = 3 * 2 ^ (2 * k + 1) + (2 ^ (2 * k + 1) + 1) := by
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_right 3 _) ih

/-- For every odd `n`, the division in `wagstaffNumber n` is exact. -/
theorem three_mul_wagstaffNumber_of_odd {n : ℕ} (hn : Odd n) :
    3 * wagstaffNumber n = 2 ^ n + 1 :=
  Nat.mul_div_cancel' (three_dvd_two_pow_add_one_of_odd hn)

/-- `wagstaffNumber` is injective on odd natural numbers. -/
theorem wagstaffNumber_injOn_odd : Set.InjOn wagstaffNumber {n : ℕ | Odd n} := by
  intro a ha b hb hab
  have hEq : 2 ^ a + 1 = 2 ^ b + 1 := by
    rw [← three_mul_wagstaffNumber_of_odd ha, ← three_mul_wagstaffNumber_of_odd hb, hab]
  have hpow : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow

/-- A natural number `q` is a Wagstaff prime if `q` is prime and `q = (2^p + 1) / 3` for some
odd prime `p`. -/
def IsWagstaffPrime (q : ℕ) : Prop :=
  q.Prime ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ wagstaffNumber p = q

/-- Open problem (MATH-10449): are there infinitely many Wagstaff primes? -/
def InfinitelyManyWagstaffPrimes : Prop :=
  Set.Infinite {q : ℕ | IsWagstaffPrime q}

/-- Infinitely many Wagstaff primes is equivalent to infinitely many odd prime exponents `p`
whose Wagstaff number is prime. -/
theorem infinitelyManyWagstaffPrimes_iff_exponents :
    InfinitelyManyWagstaffPrimes ↔
      Set.Infinite {p : ℕ | p.Prime ∧ Odd p ∧ (wagstaffNumber p).Prime} := by
  unfold InfinitelyManyWagstaffPrimes IsWagstaffPrime
  have hinj : Set.InjOn wagstaffNumber {p : ℕ | p.Prime ∧ Odd p ∧ (wagstaffNumber p).Prime} :=
    wagstaffNumber_injOn_odd.mono fun _ hp => hp.2.1
  have hset :
      {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ wagstaffNumber p = q} =
        wagstaffNumber '' {p : ℕ | p.Prime ∧ Odd p ∧ (wagstaffNumber p).Prime} := by
    ext q
    constructor
    · rintro ⟨hq, p, hp, hodd, rfl⟩
      exact ⟨p, ⟨hp, hodd, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hodd, hq⟩, rfl⟩
      exact ⟨hq, p, hp, hodd, rfl⟩
  rw [hset, Set.infinite_image_iff hinj]

/-! ### Small checks -/

theorem isWagstaffPrime_3 : IsWagstaffPrime 3 :=
  ⟨by norm_num, 3, by norm_num, ⟨1, rfl⟩, by norm_num [wagstaffNumber]⟩

theorem isWagstaffPrime_11 : IsWagstaffPrime 11 :=
  ⟨by norm_num, 5, by norm_num, ⟨2, rfl⟩, by norm_num [wagstaffNumber]⟩

theorem isWagstaffPrime_43 : IsWagstaffPrime 43 :=
  ⟨by norm_num, 7, by norm_num, ⟨3, rfl⟩, by norm_num [wagstaffNumber]⟩

theorem isWagstaffPrime_683 : IsWagstaffPrime 683 :=
  ⟨by norm_num, 11, by norm_num, ⟨5, rfl⟩, by norm_num [wagstaffNumber]⟩

theorem isWagstaffPrime_2731 : IsWagstaffPrime 2731 :=
  ⟨by norm_num, 13, by norm_num, ⟨6, rfl⟩, by norm_num [wagstaffNumber]⟩

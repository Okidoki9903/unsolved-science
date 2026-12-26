import Mathlib

/-!
# Pierpont Primes (MATH-10443)

Formalization of the open problem asking whether there are infinitely many Pierpont primes,
i.e. prime numbers of the form `2^u * 3^v + 1` for non-negative integers `u, v`.

- **Sources:**
  - Wikipedia, Pierpont prime: <https://en.wikipedia.org/wiki/Pierpont_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsPierpontPrime` and
  `InfinitelyManyPierpontPrimes`, proves that every Fermat prime is a Pierpont prime, proves
  equivalence with the 3-smoothness characterization (every prime factor of `p - 1` is `2` or `3`),
  and checks `2, 3, 5, 7, 13, 17, 19, 37` as well as `¬ IsPierpontPrime 11`.
  It does not settle `InfinitelyManyPierpontPrimes`.
-/

/-- A prime `p` is a Pierpont prime if `p = 2^u * 3^v + 1` for some `u, v : ℕ`. -/
def IsPierpontPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ u v : ℕ, p = 2 ^ u * 3 ^ v + 1

/-- Open problem (MATH-10443): are there infinitely many Pierpont primes? -/
def InfinitelyManyPierpontPrimes : Prop :=
  Set.Infinite {p : ℕ | IsPierpontPrime p}

/-- Every Fermat prime `2^(2^k) + 1` is a Pierpont prime (with `v = 0`). -/
theorem isPierpontPrime_of_fermat_prime {k : ℕ} (hp : (2 ^ 2 ^ k + 1).Prime) :
    IsPierpontPrime (2 ^ 2 ^ k + 1) :=
  ⟨hp, 2 ^ k, 0, by simp⟩

/-- Helper: any positive natural number whose prime divisors all belong to `{2, 3}` has the
form `2^u * 3^v`. -/
private theorem exists_pow_two_mul_pow_three_of_prime_dvd {m : ℕ} (hm : 0 < m)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → q = 2 ∨ q = 3) :
    ∃ u v : ℕ, m = 2 ^ u * 3 ^ v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, 0, by simp [hm1]⟩
    · have hm_gt : 1 < m := by omega
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      rcases hq_dvd with ⟨r, rfl⟩
      have hr_pos : 0 < r := by
        by_contra hr0
        have : r = 0 := by omega
        simp [this] at hm
      have hr_lt : r < q * r := by
        have hq2 : 2 ≤ q := hq_prime.two_le
        nlinarith
      have hr_smooth : ∀ s : ℕ, s.Prime → s ∣ r → s = 2 ∨ s = 3 :=
        fun s hs hsr => h s hs (dvd_mul_of_dvd_right hsr q)
      obtain ⟨u, v, hr_eq⟩ := ih r hr_lt hr_pos hr_smooth
      rcases h q hq_prime (dvd_mul_right q r) with rfl | rfl
      · refine ⟨u + 1, v, ?_⟩
        rw [hr_eq, pow_succ]
        ring
      · refine ⟨u, v + 1, ?_⟩
        rw [hr_eq, pow_succ]
        ring

/-- A prime `p` is a Pierpont prime if and only if `p - 1` is 3-smooth (its only prime
divisors are `2` and `3`). -/
theorem isPierpontPrime_iff_smooth_pred (p : ℕ) :
    IsPierpontPrime p ↔ p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ p - 1 → q = 2 ∨ q = 3 := by
  constructor
  · rintro ⟨hp, u, v, rfl⟩
    refine ⟨hp, fun q hq hqdvd => ?_⟩
    have hsub : 2 ^ u * 3 ^ v + 1 - 1 = 2 ^ u * 3 ^ v := by omega
    rw [hsub] at hqdvd
    rcases hq.dvd_mul.mp hqdvd with h2 | h3
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
  · rintro ⟨hp, hsmooth⟩
    have hm : 0 < p - 1 := by
      have := hp.two_le
      omega
    obtain ⟨u, v, huv⟩ := exists_pow_two_mul_pow_three_of_prime_dvd hm hsmooth
    refine ⟨hp, u, v, ?_⟩
    have := hp.two_le
    omega

/-! ### Small checks -/

theorem isPierpontPrime_2 : IsPierpontPrime 2 :=
  ⟨by norm_num, 0, 0, by norm_num⟩

theorem isPierpontPrime_3 : IsPierpontPrime 3 :=
  ⟨by norm_num, 1, 0, by norm_num⟩

theorem isPierpontPrime_5 : IsPierpontPrime 5 :=
  ⟨by norm_num, 2, 0, by norm_num⟩

theorem isPierpontPrime_7 : IsPierpontPrime 7 :=
  ⟨by norm_num, 1, 1, by norm_num⟩

theorem isPierpontPrime_13 : IsPierpontPrime 13 :=
  ⟨by norm_num, 2, 1, by norm_num⟩

theorem isPierpontPrime_17 : IsPierpontPrime 17 :=
  ⟨by norm_num, 4, 0, by norm_num⟩

theorem isPierpontPrime_19 : IsPierpontPrime 19 :=
  ⟨by norm_num, 1, 2, by norm_num⟩

theorem isPierpontPrime_37 : IsPierpontPrime 37 :=
  ⟨by norm_num, 2, 2, by norm_num⟩

theorem not_isPierpontPrime_11 : ¬ IsPierpontPrime 11 := by
  rw [isPierpontPrime_iff_smooth_pred]
  rintro ⟨-, h⟩
  have h5 : (5 : ℕ) = 2 ∨ (5 : ℕ) = 3 := h 5 (by norm_num) (by norm_num)
  omega

import Mathlib

/-!
# Infinitely Many Giuga Numbers (MATH-10319)

Formalization of the question: are there infinitely many Giuga numbers?

- **Sources:**
  - Wikipedia, Giuga number: <https://en.wikipedia.org/wiki/Giuga_number>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement, proves that the prime-factor
  definition `p ∣ n / p - 1` is equivalent to `p ^ 2 ∣ n - p` for prime divisors `p`, proves
  that every Giuga number is squarefree, and checks that `30`, `858` and `1722` are Giuga
  numbers while `6`, `42` and `60` are not. It does not prove
  `InfinitelyManyGiugaNumbers`.
- **Definition:** A Giuga number is a composite `n` such that `p ∣ n / p - 1` for every
  prime `p` dividing `n` (Wikipedia's definition). These are sometimes called weak Giuga
  numbers; the stronger condition `∑_{p ∣ n} 1 / p - 1 / n = 1` holds for all known
  examples but is not part of the definition used here.
-/

/-- `n` is composite: `n > 1` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- A Giuga number: composite `n` with `p ∣ n / p - 1` for every prime divisor `p` of `n`. -/
def IsGiuga (n : ℕ) : Prop :=
  IsComposite n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1

/-- The catalog question (MATH-10319): are there infinitely many Giuga numbers? -/
def InfinitelyManyGiugaNumbers : Prop :=
  Set.Infinite {n : ℕ | IsGiuga n}

/-- Equivalent formulation with unbounded witnesses. -/
def GiugaNumbersUnbounded : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsGiuga n

/-- Infinitely many Giuga numbers exist iff there are arbitrarily large ones. -/
theorem infinitelyManyGiugaNumbers_iff_unbounded :
    InfinitelyManyGiugaNumbers ↔ GiugaNumbersUnbounded := by
  constructor
  · intro h N
    obtain ⟨n, hn, hNn⟩ := h.exists_gt N
    exact ⟨n, hNn, hn⟩
  · intro h
    exact Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨n, hNn, hn⟩ := h N
      exact ⟨n, hn, hNn⟩

/-- For a prime `p` dividing `n`, `p ∣ n / p - 1` iff `p ^ 2 ∣ n - p`. -/
theorem prime_dvd_div_sub_one_iff {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : 0 < n) :
    p ∣ n / p - 1 ↔ p ^ 2 ∣ n - p := by
  obtain ⟨k, rfl⟩ := hpn
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hn
    · exact hk
  rw [Nat.mul_div_cancel_left k hp.pos]
  have hsub : p * k - p = p * (k - 1) := by
    rw [Nat.mul_sub_one, Nat.mul_comm]
  rw [hsub, sq, mul_dvd_mul_iff_left hp.ne_zero]

/-- The square-divisor formulation of the Giuga condition. -/
def IsGiugaSq (n : ℕ) : Prop :=
  IsComposite n ∧ ∀ p ∈ n.primeFactors, p ^ 2 ∣ n - p

/-- The two formulations of a Giuga number agree. -/
theorem isGiuga_iff_isGiugaSq (n : ℕ) : IsGiuga n ↔ IsGiugaSq n := by
  unfold IsGiuga IsGiugaSq
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    exact (prime_dvd_div_sub_one_iff hpp hpn (by have := hc.1; omega)).mp (h p hp)
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    exact (prime_dvd_div_sub_one_iff hpp hpn (by have := hc.1; omega)).mpr (h p hp)

/-- Every Giuga number is squarefree. -/
theorem squarefree_of_isGiuga {n : ℕ} (h : IsGiuga n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  obtain ⟨hc, hg⟩ := h
  have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := hc.1; omega⟩
  have h1 : p ∣ n / p - 1 := hg p hmem
  have hp_dvd_div : p ∣ n / p := by
    obtain ⟨k, hk⟩ := hpp
    have : n / p = p * k := by
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [this]
    exact dvd_mul_right p k
  have hnpos : 1 ≤ n / p := by
    have : p ≤ n := Nat.le_of_dvd (by have := hc.1; omega) hpn
    exact (Nat.one_le_div_iff hp.pos).mpr this
  have : p ∣ 1 := by
    have := Nat.dvd_sub hp_dvd_div h1
    have h2 : n / p - (n / p - 1) = 1 := by omega
    rwa [h2] at this
  exact hp.ne_one (Nat.dvd_one.mp this)

/-- Compute the prime factors of a product of distinct primes by hand, to avoid kernel
reduction issues with `Nat.primeFactors`. -/
theorem primeFactors_30 : Nat.primeFactors 30 = {2, 3, 5} := by
  have h : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  decide

theorem primeFactors_858 : Nat.primeFactors 858 = {2, 3, 11, 13} := by
  have h : (858 : ℕ) = 2 * (3 * (11 * 13)) := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

theorem primeFactors_1722 : Nat.primeFactors 1722 = {2, 3, 7, 41} := by
  have h : (1722 : ℕ) = 2 * (3 * (7 * 41)) := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

theorem primeFactors_42 : Nat.primeFactors 42 = {2, 3, 7} := by
  have h : (42 : ℕ) = 2 * (3 * 7) := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  decide

theorem primeFactors_60 : Nat.primeFactors 60 = {2, 3, 5} := by
  have h : (60 : ℕ) = 2 ^ 2 * (3 * 5) := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

/-- `30 = 2 * 3 * 5` is a Giuga number. -/
theorem isGiuga_30 : IsGiuga 30 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [primeFactors_30]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- `858 = 2 * 3 * 11 * 13` is a Giuga number. -/
theorem isGiuga_858 : IsGiuga 858 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [primeFactors_858]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-- `1722 = 2 * 3 * 7 * 41` is a Giuga number. -/
theorem isGiuga_1722 : IsGiuga 1722 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [primeFactors_1722]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-- `42 = 2 * 3 * 7` is not a Giuga number, since `7` does not divide `42 / 7 - 1 = 5`. -/
theorem not_isGiuga_42 : ¬ IsGiuga 42 := by
  rintro ⟨_, h⟩
  have := h 7 (by rw [primeFactors_42]; decide)
  revert this
  norm_num

/-- `6 = 2 * 3` is not a Giuga number, since `3` does not divide `6 / 3 - 1 = 1`. -/
theorem not_isGiuga_6 : ¬ IsGiuga 6 := by
  rintro ⟨_, h⟩
  have hpf : Nat.primeFactors 6 = {2, 3} := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    decide
  have := h 3 (by rw [hpf]; decide)
  revert this
  norm_num

/-- `60` is not a Giuga number because it is not squarefree. -/
theorem not_isGiuga_60 : ¬ IsGiuga 60 := by
  intro h
  have hs := squarefree_of_isGiuga h
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  exact hs 2 (by norm_num) (by norm_num)

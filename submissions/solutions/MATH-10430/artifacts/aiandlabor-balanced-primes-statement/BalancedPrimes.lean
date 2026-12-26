import Mathlib

/-!
# Balanced Primes (MATH-10430)

Formalization of the open problem asking whether there are infinitely many balanced primes,
i.e., primes `p_n` equal to the arithmetic mean of their immediate predecessor `p_{n-1}` and
immediate successor `p_{n+1}` in the ordered sequence of prime numbers.

- **Sources:**
  - Wikipedia, Balanced prime: <https://en.wikipedia.org/wiki/Balanced_prime>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `IsBalancedPrime` directly via consecutive prime
  neighbors `q < p < r` with `q + r = 2 * p` (and no intermediate primes), proves equivalence
  with the indexed formulation via `Nat.nth Nat.Prime`, defines `InfinitelyManyBalancedPrimes`,
  proves equivalence with unboundedness, and verifies small examples `p = 2, 3, 5, 7, 53`. It
  does not settle `InfinitelyManyBalancedPrimes`.
-/

/-- A natural number `p` is a balanced prime if `p` is prime and there exist primes `q < p < r`
with no primes strictly between `q` and `p` or strictly between `p` and `r`, such that
`q + r = 2 * p`. -/
def IsBalancedPrime (p : ℕ) : Prop :=
  p.Prime ∧
    ∃ q r : ℕ,
      q.Prime ∧ r.Prime ∧ q < p ∧ p < r ∧
      (∀ m : ℕ, q < m → m < p → ¬ m.Prime) ∧
      (∀ m : ℕ, p < m → m < r → ¬ m.Prime) ∧
      q + r = 2 * p

/-- Indexed characterization of balanced primes via `Nat.nth Nat.Prime`. -/
def IsBalancedPrimeIndexed (p : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧
    Nat.nth Nat.Prime n = p ∧
    Nat.nth Nat.Prime (n - 1) + Nat.nth Nat.Prime (n + 1) = 2 * p

/-- Open problem (MATH-10430): are there infinitely many balanced primes? -/
def InfinitelyManyBalancedPrimes : Prop :=
  Set.Infinite {p : ℕ | IsBalancedPrime p}

/-- The elementary neighbor definition of `IsBalancedPrime` is equivalent to the indexed
`Nat.nth Nat.Prime` definition. -/
theorem isBalancedPrime_iff_indexed (p : ℕ) :
    IsBalancedPrime p ↔ IsBalancedPrimeIndexed p := by
  have hinf : Set.Infinite {m : ℕ | m.Prime} := Nat.infinite_setOfPred_prime
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  constructor
  · rintro ⟨hp, q, r, hq, hr, hqp, hpr, hno1, hno2, hsum⟩
    have hq_idx := Nat.nth_count hq
    have hp_idx := Nat.nth_count hp
    have hr_idx := Nat.nth_count hr
    set iq := Nat.count Nat.Prime q
    set ip := Nat.count Nat.Prime p
    set ir := Nat.count Nat.Prime r
    have hiq_lt : iq < ip := by
      by_contra h
      have := hsm.monotone (Nat.le_of_not_lt h)
      rw [hp_idx, hq_idx] at this
      omega
    have hip_lt : ip < ir := by
      by_contra h
      have := hsm.monotone (Nat.le_of_not_lt h)
      rw [hr_idx, hp_idx] at this
      omega
    have hiq_eq : iq + 1 = ip := by
      by_contra hne
      have hlt : iq + 1 < ip := by omega
      have hm_prime : (Nat.nth Nat.Prime (iq + 1)).Prime := Nat.nth_mem_of_infinite hinf (iq + 1)
      have hgt_q : q < Nat.nth Nat.Prime (iq + 1) := by
        rw [← hq_idx]; exact hsm (by omega)
      have hlt_p : Nat.nth Nat.Prime (iq + 1) < p := by
        rw [← hp_idx]; exact hsm hlt
      exact hno1 _ hgt_q hlt_p hm_prime
    have hir_eq : ip + 1 = ir := by
      by_contra hne
      have hlt : ip + 1 < ir := by omega
      have hm_prime : (Nat.nth Nat.Prime (ip + 1)).Prime := Nat.nth_mem_of_infinite hinf (ip + 1)
      have hgt_p : p < Nat.nth Nat.Prime (ip + 1) := by
        rw [← hp_idx]; exact hsm (by omega)
      have hlt_r : Nat.nth Nat.Prime (ip + 1) < r := by
        rw [← hr_idx]; exact hsm hlt
      exact hno2 _ hgt_p hlt_r hm_prime
    refine ⟨ip, by omega, hp_idx, ?_⟩
    have hsub : ip - 1 = iq := by omega
    rw [hsub, hir_eq, hq_idx, hr_idx]
    exact hsum
  · rintro ⟨n, hn, hnp, hsum⟩
    have hp : p.Prime := hnp ▸ Nat.nth_mem_of_infinite hinf n
    have hq : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.nth_mem_of_infinite hinf (n - 1)
    have hr : (Nat.nth Nat.Prime (n + 1)).Prime := Nat.nth_mem_of_infinite hinf (n + 1)
    refine ⟨hp, Nat.nth Nat.Prime (n - 1), Nat.nth Nat.Prime (n + 1), hq, hr, ?_, ?_, ?_, ?_, hsum⟩
    · rw [← hnp]; exact hsm (by omega)
    · rw [← hnp]; exact hsm (by omega)
    · intro m hqm hmp hm
      have hm_eq := Nat.nth_count hm
      set im := Nat.count Nat.Prime m
      have h1 : n - 1 < im := by
        by_contra h
        have := hsm.monotone (Nat.le_of_not_lt h); rw [hm_eq] at this; omega
      have h2 : im < n := by
        by_contra h
        have := hsm.monotone (Nat.le_of_not_lt h); rw [hm_eq, hnp] at this; omega
      omega
    · intro m hpm hmr hm
      have hm_eq := Nat.nth_count hm
      set im := Nat.count Nat.Prime m
      have h1 : n < im := by
        by_contra h
        have := hsm.monotone (Nat.le_of_not_lt h); rw [hm_eq, hnp] at this; omega
      have h2 : im < n + 1 := by
        by_contra h
        have := hsm.monotone (Nat.le_of_not_lt h); rw [hm_eq] at this; omega
      omega

/-- Infinitely many balanced primes is equivalent to having arbitrarily large balanced primes. -/
theorem infinitelyManyBalancedPrimes_iff_unbounded :
    InfinitelyManyBalancedPrimes ↔ ∀ N : ℕ, ∃ p ≥ N, IsBalancedPrime p := by
  unfold InfinitelyManyBalancedPrimes
  constructor
  · intro hinf N
    obtain ⟨p, hp, hgt⟩ := hinf.exists_gt N
    exact ⟨p, le_of_lt hgt, hp⟩
  · intro hunb
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨p, hpge, hp⟩ := hunb (B + 1)
    have hle : p ≤ B := hB hp
    omega

theorem not_isBalancedPrime_2 : ¬ IsBalancedPrime 2 := by
  rintro ⟨_, q, _, hq, _, hq2, _⟩
  have := hq.two_le
  omega

theorem not_isBalancedPrime_3 : ¬ IsBalancedPrime 3 := by
  rintro ⟨_, q, r, hq, hr, hq3, h3r, _, _, hsum⟩
  have hq2 := hq.two_le
  have hqeq : q = 2 := by omega
  have hreq : r = 4 := by omega
  rw [hreq] at hr
  norm_num at hr

/-- `p = 5` is the smallest balanced prime, with consecutive prime neighbors 3 and 7. -/
theorem isBalancedPrime_5 : IsBalancedPrime 5 := by
  refine ⟨by norm_num, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · intro m h1 h2; interval_cases m; norm_num
  · intro m h1 h2; interval_cases m; norm_num

/-- `p = 7` is not a balanced prime (its neighbors are 5 and 11, with `5 + 11 = 16 ≠ 14`). -/
theorem not_isBalancedPrime_7 : ¬ IsBalancedPrime 7 := by
  rintro ⟨_, q, r, hq, hr, hq7, h7r, hno1, hno2, hsum⟩
  have hq5 : q = 5 := by
    by_contra hne
    have hlt : q < 5 ∨ 5 < q := by omega
    rcases hlt with h | h
    · exact hno1 5 h (by norm_num) (by norm_num)
    · have : q = 6 := by omega
      rw [this] at hq; norm_num at hq
  have hr9 : r = 9 := by omega
  rw [hr9] at hr
  norm_num at hr

/-- `p = 53` is a balanced prime, with consecutive prime neighbors 47 and 59. -/
theorem isBalancedPrime_53 : IsBalancedPrime 53 := by
  refine ⟨by norm_num, 47, 59, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · intro m h1 h2; interval_cases m <;> norm_num
  · intro m h1 h2; interval_cases m <;> norm_num

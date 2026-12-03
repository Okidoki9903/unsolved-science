import Mathlib

/-!
# Are There Infinitely Many Cluster Primes? (MATH-10431)

Formalization of the open problem asking whether there are infinitely many cluster primes.

- **Sources:**
  - Wikipedia, Cluster prime: <https://en.wikipedia.org/wiki/Cluster_prime>
  - Erdős problem 17: <https://www.erdosproblems.com/17>
  - The definition below is faithful to google-deepmind/formal-conjectures
    `FormalConjectures/ErdosProblems/17.lean` (main, retrieved 2026-12-02).
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement and checks small cases,
  including that `97` is prime but not a cluster prime (the even number `88` is not a
  difference of two primes `≤ 97`). It does not prove `InfinitelyManyClusterPrimes`.
-/

/-- A prime `p` is a cluster prime if every even natural number `n ≤ p - 3`
can be written as a difference of two primes `q₁ - q₂` with `q₁, q₂ ≤ p`.

This matches `IsClusterPrime` in formal-conjectures `ErdosProblems/17.lean`.
Wikipedia's wording restricts to even *positive* integers `k ≤ p - 3`; the even
value `0` is automatic whenever a prime `≤ p` exists (`0 = q - q`). -/
def IsClusterPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧
    ∀ {n : ℕ}, Even n → n ≤ (p - 3 : ℤ) →
      ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧
        q₁ ≤ p ∧ q₂ ≤ p ∧ n = (q₁ - q₂ : ℤ)

/-- Open conjecture (MATH-10431, Erdős problem 17): infinitely many cluster primes. -/
def InfinitelyManyClusterPrimes : Prop :=
  {p : ℕ | IsClusterPrime p}.Infinite

theorem isClusterPrime_two : IsClusterPrime 2 := by
  refine ⟨by norm_num, ?_⟩
  intro n _hn hle
  have : (n : ℤ) ≤ (2 - 3 : ℤ) := hle
  have : (n : ℤ) ≥ 0 := Int.natCast_nonneg n
  omega

theorem isClusterPrime_three : IsClusterPrime 3 := by
  refine ⟨by norm_num, ?_⟩
  intro n hen hle
  have hn0 : n = 0 := by
    have : (n : ℤ) ≤ (3 - 3 : ℤ) := hle
    omega
  subst hn0
  refine ⟨3, 3, by norm_num, by norm_num, by omega, by omega, ?_⟩
  norm_num

theorem isClusterPrime_five : IsClusterPrime 5 := by
  refine ⟨by norm_num, ?_⟩
  intro n hen hle
  have hn : n ≤ 2 := by
    have : (n : ℤ) ≤ (5 - 3 : ℤ) := hle
    omega
  interval_cases n
  · refine ⟨5, 5, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (Nat.not_even_one hen).elim
  · refine ⟨5, 3, by norm_num, by norm_num, by omega, by omega, by norm_num⟩

/-- Wikipedia's running example: `23` is a cluster prime. -/
theorem isClusterPrime_twentythree : IsClusterPrime 23 := by
  refine ⟨by norm_num, ?_⟩
  intro n hen hle
  have hn : n ≤ 20 := by
    have : (n : ℤ) ≤ (23 - 3 : ℤ) := hle
    omega
  interval_cases n
  · refine ⟨2, 2, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (Nat.not_even_one hen).elim
  · refine ⟨5, 3, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 3).elim hen
  · refine ⟨7, 3, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 5).elim hen
  · refine ⟨13, 7, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 7).elim hen
  · refine ⟨13, 5, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 9).elim hen
  · refine ⟨13, 3, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 11).elim hen
  · refine ⟨19, 7, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 13).elim hen
  · refine ⟨19, 5, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 15).elim hen
  · refine ⟨19, 3, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 17).elim hen
  · refine ⟨23, 5, by norm_num, by norm_num, by omega, by omega, by norm_num⟩
  · exact (by decide : ¬ Even 19).elim hen
  · refine ⟨23, 3, by norm_num, by norm_num, by omega, by omega, by norm_num⟩

/-- `97` is the smallest prime that is not a cluster prime: the even number
`88 ≤ 94` is not a difference of two primes `≤ 97`. -/
theorem not_isClusterPrime_ninetyseven : ¬ IsClusterPrime 97 := by
  rintro ⟨_, hcl⟩
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁le, hq₂le, heq⟩ :=
    hcl (n := 88) (by decide : Even 88) (by norm_num : (88 : ℤ) ≤ (97 - 3 : ℤ))
  have hsum : q₁ = q₂ + 88 := by
    have : (88 : ℤ) = (q₁ : ℤ) - (q₂ : ℤ) := heq
    omega
  have hq₂small : q₂ ≤ 9 := by
    have : q₁ ≤ 97 := hq₁le
    omega
  interval_cases q₂ <;>
    first
      | exact absurd hq₂ (by decide)
      | exact absurd (hsum ▸ hq₁) (by decide)

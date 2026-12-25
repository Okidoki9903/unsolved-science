import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring

/-!
# Necessary conditions for a same-parity betrothed pair

The sum-of-divisors function is Mathlib's `ArithmeticFunction.sigma 1`.
The smaller member must be a square or twice a square, and it uniquely
determines the larger member by its divisor sum.
-/

namespace Betrothed

open ArithmeticFunction

private theorem odd_geom_sum_mod_two {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hp' : p ^ (k + 1) % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    omega

private theorem square_or_twice_of_odd_sigma_prime_pow (p k : ℕ) (hp : p.Prime)
    (h : Odd (sigma 1 (p ^ k))) : ∃ x : ℕ, p ^ k = x ^ 2 ∨ p ^ k = 2 * x ^ 2 := by
  rcases hp.eq_two_or_odd' with rfl | hp'
  · refine ⟨2 ^ (k / 2), ?_⟩
    by_cases hk : k % 2 = 0
    · left
      rw [← pow_mul]
      congr 1
      omega
    · right
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
  · have hs := Nat.odd_iff.mp h
    rw [sigma_one_apply_prime_pow hp, odd_geom_sum_mod_two hp' k] at hs
    refine ⟨p ^ (k / 2), Or.inl ?_⟩
    rw [← pow_mul]
    congr 1
    omega

/-- An odd divisor sum forces every odd-prime exponent to be even. -/
theorem square_or_twice_of_odd_sigma (n : ℕ) (h : Odd (sigma 1 n)) :
    ∃ x : ℕ, n = x ^ 2 ∨ n = 2 * x ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, Or.inl rfl⟩
  | prime_pow p k hp => exact square_or_twice_of_odd_sigma_prime_pow p k hp h
  | coprime a b _ _ hc iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
    obtain ⟨ha, hb⟩ := Nat.odd_mul.mp h
    obtain ⟨x, hx | hx⟩ := iha ha <;> obtain ⟨y, hy | hy⟩ := ihb hb
    · exact ⟨x * y, Or.inl (by rw [hx, hy, mul_pow])⟩
    · exact ⟨x * y, Or.inr (by rw [hx, hy]; ring)⟩
    · exact ⟨x * y, Or.inr (by rw [hx, hy]; ring)⟩
    · exfalso
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        ⟨x ^ 2, hx⟩ ⟨y ^ 2, hy⟩ hc

/-- Ordered, distinct positive members with the same parity. -/
def SameParityPair (m n : ℕ) : Prop :=
  1 < m ∧ m < n ∧ m % 2 = n % 2 ∧
    sigma 1 m = m + n + 1 ∧ sigma 1 n = m + n + 1

/-- Both members have the search shape, and the smaller member fixes its partner. -/
theorem pair_search_conditions {m n : ℕ} (h : SameParityPair m n) :
    (∃ x : ℕ, m = x ^ 2 ∨ m = 2 * x ^ 2) ∧
    (∃ y : ℕ, n = y ^ 2 ∨ n = 2 * y ^ 2) ∧
    n = sigma 1 m - m - 1 ∧ 2 * m + 1 < sigma 1 m ∧ sigma 1 m = sigma 1 n := by
  obtain ⟨_, hlt, hparity, hm, hn⟩ := h
  have ho : Odd (m + n + 1) := Nat.odd_iff.mpr (by omega)
  exact ⟨square_or_twice_of_odd_sigma m (hm ▸ ho),
    square_or_twice_of_odd_sigma n (hn ▸ ho), by omega, by omega, hm.trans hn.symm⟩

end Betrothed

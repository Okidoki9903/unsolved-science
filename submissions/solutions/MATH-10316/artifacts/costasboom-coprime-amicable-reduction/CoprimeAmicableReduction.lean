import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped BigOperators ArithmeticFunction.sigma

namespace CoprimeAmicableReduction

/-- Sum of the positive proper divisors. -/
def aliquotSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

theorem sigma_eq_aliquotSum_add_self (n : ℕ) : σ 1 n = aliquotSum n + n := by
  simp only [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    aliquotSum]

/-- Coprimality with the candidate partner can be tested using the total divisor sum. -/
theorem coprime_sigma_iff_coprime_aliquotSum (m : ℕ) :
    m.Coprime (σ 1 m) ↔ m.Coprime (aliquotSum m) := by
  rw [sigma_eq_aliquotSum_add_self, Nat.coprime_add_self_right]

/-- Given the first aliquot sum, an exact test on the product recovers the reciprocal equality. -/
theorem reciprocal_iff_sigma_product {m n : ℕ} (hm : 0 < m)
    (hcoprime : m.Coprime n) (hpartner : aliquotSum m = n) :
    aliquotSum n = m ↔ σ 1 (m * n) = (m + n) ^ 2 := by
  have hmSigma : σ 1 m = m + n := by
    rw [sigma_eq_aliquotSum_add_self, hpartner, Nat.add_comm]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcoprime, hmSigma, pow_two]
  constructor
  · intro hnPartner
    rw [sigma_eq_aliquotSum_add_self, hnPartner]
  · intro hProduct
    have hpos : 0 < m + n := by omega
    have hnSigma : σ 1 n = m + n := Nat.eq_of_mul_eq_mul_left hpos hProduct
    rw [sigma_eq_aliquotSum_add_self] at hnSigma
    exact Nat.add_right_cancel hnSigma

/-- The existence question can be stated over just the smaller member. -/
theorem exists_pair_iff_exists_smaller_member :
    (∃ m n : ℕ, 0 < m ∧ m < n ∧ m.Coprime n ∧ aliquotSum m = n ∧ aliquotSum n = m) ↔
    (∃ m : ℕ, 0 < m ∧ m < aliquotSum m ∧ m.Coprime (σ 1 m) ∧
      σ 1 (m * aliquotSum m) = (m + aliquotSum m) ^ 2) := by
  constructor
  · rintro ⟨m, n, hm, hlt, hcoprime, hpartner, hreciprocal⟩
    subst n
    exact ⟨m, hm, hlt, (coprime_sigma_iff_coprime_aliquotSum m).mpr hcoprime,
      (reciprocal_iff_sigma_product hm hcoprime rfl).mp hreciprocal⟩
  · rintro ⟨m, hm, hlt, hcoprime, hProduct⟩
    have hPartnerCoprime := (coprime_sigma_iff_coprime_aliquotSum m).mp hcoprime
    exact ⟨m, aliquotSum m, hm, hlt, hPartnerCoprime, rfl,
      (reciprocal_iff_sigma_product hm hPartnerCoprime rfl).mpr hProduct⟩

private theorem sum_powers_lt_next_power {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    (∑ j ∈ Finset.range a, p ^ j) < p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hdouble : 2 * p ^ a ≤ p ^ a * p := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (p ^ a) hp
    omega

/-- The smaller member of an amicable pair cannot be a power of a prime. -/
theorem smaller_member_not_prime_power {m n p a : ℕ} (hlt : m < n)
    (hpartner : aliquotSum m = n) (hp : p.Prime) : m ≠ p ^ a := by
  intro hm
  subst m
  have hs : aliquotSum (p ^ a) = ∑ j ∈ Finset.range a, p ^ j := by
    simp [aliquotSum, Nat.properDivisors_prime_pow hp]
  have hltPower := sum_powers_lt_next_power hp.two_le a
  omega

end CoprimeAmicableReduction

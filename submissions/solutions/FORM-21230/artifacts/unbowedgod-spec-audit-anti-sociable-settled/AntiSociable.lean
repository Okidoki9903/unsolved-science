import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Bertrand

/-!
# Squarefree anti-sociable numbers with a prescribed number of prime factors

A positive integer `a` is *anti-sociable* (孤立数) if there is no positive integer `b` with
`σ(a) = σ(b) = a + b`. Gu Yuan, "An open problem on anti-sociable numbers", J. Math. (PRC) 30 (2010),
948-950, states in its abstract that for every positive integer `k` there are infinitely many
squarefree anti-sociable numbers with exactly `k` distinct prime factors. This file proves that
statement, through a general sufficient criterion.

* `antiSociable_of_lt`: if `s = σ(a) - a` satisfies `s * log s < a`, then `a` is anti-sociable.
* `infinite_squarefree_antiSociable`: the statement of the abstract.
-/

open ArithmeticFunction ArithmeticFunction.sigma ArithmeticFunction.omega

namespace IsolatedNumbers

/-- `a` is anti-sociable: no positive `b` satisfies `σ(a) = σ(b) = a + b`. -/
def AntiSociable (a : ℕ) : Prop :=
  0 < a ∧ ¬ ∃ b : ℕ, 0 < b ∧ σ 1 a = a + b ∧ σ 1 b = a + b

/-- `σ(b) ≤ b (1 + log b)`. -/
lemma sigma_le (b : ℕ) : (σ 1 b : ℝ) ≤ b * (1 + Real.log b) := by
  have h1 : (σ 1 b : ℝ) ≤ b * (harmonic b : ℝ) := by
    rw [sigma_eq_sum_div, harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun d : ℕ => (b : ℝ) * (d : ℝ)⁻¹) fun d _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => by positivity)
    · rw [pow_one, ← div_eq_mul_inv]
      exact Nat.cast_div_le
    · intro d hd
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  exact h1.trans (by gcongr; exact harmonic_le_one_add_log b)

/-- **Criterion.** If the sum `s` of the proper divisors of `a` satisfies `s log s < a`, then `a` is
anti-sociable. -/
theorem antiSociable_of_lt {a : ℕ} (ha : 0 < a)
    (h : ((σ 1 a - a : ℕ) : ℝ) * Real.log (σ 1 a - a : ℕ) < a) : AntiSociable a := by
  refine ⟨ha, ?_⟩
  rintro ⟨b, -, h1, h2⟩
  have hs : σ 1 a - a = b := by omega
  rw [hs] at h
  have h3 := sigma_le b
  rw [h2] at h3
  push_cast at h3
  linarith

/-- Products of `k` primes in `(M, 2 ^ k M]`. -/
lemma exists_product (k : ℕ) : ∀ M : ℕ, 0 < M → ∃ a : ℕ, Squarefree a ∧ ω a = k ∧
    (∀ p, p.Prime → p ∣ a → M < p) ∧ M ^ k ≤ a ∧ a ≤ (2 ^ k * M) ^ k ∧
    (σ 1 a : ℝ) ≤ a * (1 + 1 / (M : ℝ)) ^ k := by
  induction k with
  | zero =>
    intro M hM
    refine ⟨1, squarefree_one, by simp, ?_, by simp, by simp, by simp⟩
    intro p hp h1
    exact absurd (Nat.dvd_one.1 h1) hp.ne_one
  | succ k ih =>
    intro M hM
    obtain ⟨q, hq, hMq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul M hM.ne'
    obtain ⟨a, hsq, hω, hp, hlo, hhi, hσ⟩ := ih q hq.pos
    have hcop : Nat.Coprime q a :=
      (Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => lt_irrefl _ (hp q hq hd)
    have ha0 : a ≠ 0 := hsq.ne_zero
    refine ⟨q * a, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).2 ⟨hq.prime.squarefree, hsq⟩
    · rw [cardDistinctFactors_eq_card_primeFactors, Nat.Coprime.primeFactors_mul hcop,
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors, hq.primeFactors,
        Finset.card_singleton, ← cardDistinctFactors_eq_card_primeFactors, hω, add_comm]
    · intro p hpp hd
      rcases (Nat.Prime.dvd_mul hpp).1 hd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hpp hq).1 h]; exact hMq
      · exact hMq.trans (hp p hpp h)
    · calc M ^ (k + 1) = M * M ^ k := by ring
        _ ≤ q * q ^ k := by gcongr
        _ ≤ q * a := by gcongr
    · calc q * a ≤ (2 * M) * (2 ^ k * (2 * M)) ^ k := by
            gcongr
            exact hhi.trans (by gcongr)
        _ ≤ (2 ^ (k + 1) * M) * (2 ^ (k + 1) * M) ^ k := by
            gcongr ?_ * M * ?_ ^ k
            · exact Nat.le_self_pow (by omega) 2
            · exact le_of_eq (by ring)
        _ = (2 ^ (k + 1) * M) ^ (k + 1) := by ring
    · rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
      have hσq : (σ 1 q : ℝ) = q + 1 := by
        have := sigma_one_apply_prime_pow (i := 1) hq
        rw [pow_one] at this
        rw [this]; simp [Finset.sum_range_succ]; ring
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
      have hMq' : (M : ℝ) ≤ q := by exact_mod_cast hMq.le
      push_cast
      rw [hσq]
      calc ((q : ℝ) + 1) * σ 1 a ≤ (q * (1 + 1 / (M : ℝ))) * (a * (1 + 1 / (M : ℝ)) ^ k) := by
            gcongr
            · rw [mul_add, mul_one, mul_one_div]
              gcongr
              exact (one_le_div hM').2 hMq'
            · exact hσ.trans (by gcongr)
        _ = q * a * (1 + 1 / (M : ℝ)) ^ (k + 1) := by ring

/-- For every `k ≥ 1` and every bound `B` there is a squarefree anti-sociable number `a > B` with
exactly `k` distinct prime factors. -/
theorem exists_squarefree_antiSociable (k : ℕ) (hk : 0 < k) (B : ℕ) :
    ∃ a, B < a ∧ Squarefree a ∧ ω a = k ∧ AntiSociable a := by
  set j := 2 * k + B with hj
  obtain ⟨a, hsq, hω, -, hlo, hhi, hσ⟩ := exists_product k (2 ^ (4 * j)) (by positivity)
  have hBM : B < 2 ^ (4 * j) := (Nat.lt_two_pow_self (n := B)).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hBa : B < a := hBM.trans_le ((Nat.le_self_pow hk.ne' _).trans hlo)
  have ha : 0 < a := by omega
  refine ⟨a, hBa, hsq, hω, antiSociable_of_lt ha ?_⟩
  set s := σ 1 a - a with hs
  have ha1 : 1 < a := by
    by_contra hcon
    have : a = 1 := by omega
    rw [this] at hω
    simp at hω
    omega
  have hσa : a + 1 ≤ σ 1 a := by
    rw [sigma_one_apply]
    calc a + 1 = ∑ d ∈ ({a, 1} : Finset ℕ), d := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ d ∈ a.divisors, d := by
          refine Finset.sum_le_sum_of_subset ?_
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact Nat.mem_divisors_self _ ha.ne'
          · exact Nat.one_mem_divisors.2 ha.ne'
  have hs1 : 1 ≤ s := by omega
  have hsR : (s : ℝ) = σ 1 a - a := by
    rw [hs, Nat.cast_sub (by omega)]
  set M : ℝ := ((2 ^ (4 * j) : ℕ) : ℝ) with hM
  have hjR : (0 : ℝ) < j := by
    have : 0 < j := by omega
    exact_mod_cast this
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkj : 2 * (k : ℝ) ≤ j := by
    have : 2 * k ≤ j := by omega
    exact_mod_cast this
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hMbig : ((j : ℝ) + 1) ^ 4 ≤ M := by
    have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h2 : (j + 1) ^ 4 ≤ 2 ^ (4 * j) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1 4
    rw [hM]; exact_mod_cast h2
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMbig
  have hkM : 2 * (k : ℝ) ≤ M := by
    refine hkj.trans (le_trans ?_ hMbig)
    nlinarith [pow_pos hjR 2, pow_pos hjR 3, pow_pos hjR 4]
  -- the sum of proper divisors is at most `2 k a / M`
  have hsle : (s : ℝ) ≤ a * (2 * k / M) := by
    have hx : |(k : ℝ) / M| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hMpos]; linarith
    have hexp := Real.abs_exp_sub_one_le hx
    rw [abs_of_pos (by positivity : (0 : ℝ) < k / M)] at hexp
    have h1 : (1 + 1 / M) ^ k ≤ Real.exp (k / M) := by
      calc (1 + 1 / M) ^ k ≤ (Real.exp (1 / M)) ^ k := by
            gcongr
            linarith [Real.add_one_le_exp (1 / M)]
        _ = Real.exp (k / M) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (k / M) - 1 ≤ 2 * (k / M) := (le_abs_self _).trans hexp
    rw [hsR]
    calc (σ 1 a : ℝ) - a ≤ a * (1 + 1 / M) ^ k - a := by linarith
      _ ≤ a * Real.exp (k / M) - a := by gcongr
      _ = a * (Real.exp (k / M) - 1) := by ring
      _ ≤ a * (2 * k / M) := by
          gcongr
          exact h2.trans (le_of_eq (by ring))
  have hsa : (s : ℝ) ≤ a := hsle.trans (by
    have : 2 * (k : ℝ) / M ≤ 1 := (div_le_one hMpos).2 hkM
    nlinarith)
  -- and its logarithm is at most `k (k + 4 j)`
  have hlog : Real.log s ≤ k * (k + 4 * j) := by
    have hsR1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    calc Real.log s ≤ Real.log a := Real.log_le_log (by linarith) hsa
      _ ≤ Real.log (((2 ^ k * 2 ^ (4 * j)) ^ k : ℕ) : ℝ) :=
          Real.log_le_log haR (by exact_mod_cast hhi)
      _ = k * ((k + 4 * j) * Real.log 2) := by
          push_cast
          rw [Real.log_pow, ← pow_add, Real.log_pow]
          push_cast; ring
      _ ≤ k * ((k + 4 * j) * 1) := by
          gcongr
          exact (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
      _ = k * (k + 4 * j) := by ring
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs1)
  have hfin : 2 * (k : ℝ) / M * (k * (k + 4 * j)) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hMpos]
    refine lt_of_lt_of_le ?_ hMbig
    have h1 : (k : ℝ) * k ≤ j * j / 4 := by nlinarith
    have h2 : (k : ℝ) + 4 * j ≤ 9 / 2 * j := by linarith
    calc 2 * (k : ℝ) * (k * (k + 4 * j)) = 2 * (k * k) * (k + 4 * j) := by ring
      _ ≤ 2 * (j * j / 4) * (9 / 2 * j) := by gcongr
      _ < ((j : ℝ) + 1) ^ 4 := by nlinarith [pow_pos hjR 2, pow_pos hjR 3, pow_pos hjR 4]
  calc (s : ℝ) * Real.log s ≤ (a * (2 * k / M)) * (k * (k + 4 * j)) := by gcongr
    _ = a * (2 * k / M * (k * (k + 4 * j))) := by ring
    _ < a * 1 := by gcongr
    _ = a := mul_one _

/-- The statement of the abstract: for every positive integer `k` there are infinitely many
squarefree anti-sociable numbers with exactly `k` distinct prime factors. -/
theorem infinite_squarefree_antiSociable (k : ℕ) (hk : 0 < k) :
    {a : ℕ | Squarefree a ∧ ω a = k ∧ AntiSociable a}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨a, hBa, h⟩ := exists_squarefree_antiSociable k hk B
  exact absurd (hB h) (by omega)

/-- Sanity check: `220` belongs to the amicable pair `(220, 284)`, so it is not anti-sociable. -/
theorem not_antiSociable_220 : ¬ AntiSociable 220 := by
  rintro ⟨-, h⟩
  refine h ⟨284, by norm_num, ?_, ?_⟩
  · rw [sigma_one_apply]; decide +kernel
  · rw [sigma_one_apply]; decide +kernel

end IsolatedNumbers

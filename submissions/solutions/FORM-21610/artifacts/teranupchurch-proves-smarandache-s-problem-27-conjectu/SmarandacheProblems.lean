import Mathlib

/-!
# FORM-21610: two of Smarandache's "Thirty-Six Unsolved Problems in Number Theory"

Source: F. Smarandache, *Thirty-Six Unsolved Problems in Number Theory*, arXiv:math/0010143.

## Unsolved Problem 27 (second conjecture)

Silverman asked (Guy, *Unsolved Problems in Number Theory*, B48) whether
`∏_{n=1}^{m} (p_n + 1)/(p_n - 1)`, `p_n` the `n`-th prime, is an integer for any `m ∉ {1,2,3,4,8}`.
Smarandache generalizes to `R_m = ∏_{n=1}^{m} (p_n + k)/(p_n - k)` with `k ∈ ℕ*` and conjectures:
(i) `R_m` is an integer for only finitely many `m`; (ii) **"There is an infinite number of `k` for
which no `R_m` is an integer."**

We prove (ii): for every `k ≡ 2 (mod 8)` with `k ≥ 10` and every `m ≥ 1`, `R_m` is not an integer
(`smarandache27_not_integer`), hence the set of such `k` is infinite (`smarandache27_conjecture_ii`).
Reason: `k` is even, so for every odd prime `p_n` both `p_n + k` and `p_n - k` are odd; the only
even factors come from `p_1 = 2`, where `2 + k ≡ 4 (mod 8)` while `2 - k ≡ 0 (mod 8)`. So the
numerator of `R_m` (as a product of integers) is `≡ 4 (mod 8)` and the denominator is divisible by `8`.
No denominator vanishes (`p_n ≠ k` because `k` is even and `> 2`), so the statement is not about the
Lean convention `x / 0 = 0` (which would, if anything, make `R_m` an integer).

## Unsolved Problem 26

"The equation `x³ + y³ + z³ = 1` has as solutions `(9, 10, -12)` and `(-6, -8, 9)`. How many other
nontrivial integer solutions are there?" Answer: infinitely many. Every solution with two coordinates
summing to `0` is trivial (`(1, t, -t)` up to order), so we call a solution *nontrivial* when no two
coordinates sum to `0`. Mahler's identity (1936)
`(9t⁴)³ + (3t - 9t⁴)³ + (1 - 9t³)³ = 1` gives a nontrivial solution for every `t ≥ 1`, all distinct
(`smarandache26_infinitely_many`).
-/

open Finset

namespace Smarandache

/-- `p n` is the `(n+1)`-st prime: `p 0 = 2`, `p 1 = 3`, ... (so the survey's `p_n` is `p (n-1)`). -/
noncomputable abbrev p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- Smarandache's `R_m = ∏_{n=1}^{m} (p_n + k)/(p_n - k)`, computed in `ℚ`. -/
noncomputable def R (k m : ℕ) : ℚ :=
  ∏ n ∈ range m, (((p n : ℚ) + k) / ((p n : ℚ) - k))

lemma p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two

lemma p_prime (n : ℕ) : (p n).Prime := Nat.prime_nth_prime n

lemma p_succ_odd (n : ℕ) : Odd (p (n + 1)) := by
  have hlt : p 0 < p (n + 1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos n)
  rw [p_zero] at hlt
  exact (p_prime (n + 1)).odd_of_ne_two (by omega)

lemma odd_prod_add (k : ℕ) (hk : Even k) (m : ℕ) :
    Odd (∏ i ∈ range m, ((p (i + 1) : ℤ) + k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    refine ih.mul ?_
    have h1 : Odd ((p (m + 1) : ℕ) : ℤ) := (p_succ_odd m).natCast
    have h2 : Even ((k : ℕ) : ℤ) := hk.natCast
    exact h1.add_even h2

/-- No denominator vanishes. -/
lemma p_ne_k (k : ℕ) (hk2 : k % 8 = 2) (hk : 10 ≤ k) (n : ℕ) : (p n : ℚ) - k ≠ 0 := by
  intro h
  have hpk : p n = k := by exact_mod_cast sub_eq_zero.mp h
  have := (p_prime n).eq_one_or_self_of_dvd 2 (by rw [hpk]; omega)
  omega

/-- **Smarandache's Problem 27 (ii), pointwise.** If `k ≡ 2 (mod 8)` and `k ≥ 10`, then no
`R_m` with `m ≥ 1` is an integer. -/
theorem smarandache27_not_integer (k : ℕ) (hk2 : k % 8 = 2) (hk : 10 ≤ k) (m : ℕ) (hm : 1 ≤ m) :
    ∀ z : ℤ, R k m ≠ z := by
  intro z hz
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  -- numerator and denominator as integers
  set A : ℤ := (∏ i ∈ range m, ((p (i + 1) : ℤ) + k)) * ((p 0 : ℤ) + k) with hA
  set B : ℤ := (∏ i ∈ range m, ((p (i + 1) : ℤ) - k)) * ((p 0 : ℤ) - k) with hB
  have hR : R k (m + 1) = (A : ℚ) / (B : ℚ) := by
    simp only [R, hA, hB, prod_range_succ', prod_div_distrib]
    push_cast
    ring
  have hBne : (B : ℚ) ≠ 0 := by
    simp only [hB]
    push_cast
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ?_) (p_ne_k k hk2 hk 0)
    exact p_ne_k k hk2 hk (i + 1)
  have hAB : A = z * B := by
    rw [hR, div_eq_iff hBne] at hz
    exact_mod_cast hz
  -- 2-adic bookkeeping
  have hEven : Even k := ⟨k / 2, by omega⟩
  obtain ⟨s, hs⟩ := odd_prod_add k hEven m
  rw [p_zero] at hA hB
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k = 8 * t + 10 := ⟨(k - 10) / 8, by omega⟩
  have hA' : A = 8 * (2 * s * t + 3 * s + t + 1) + 4 := by
    rw [hA, hs, ht]; push_cast; ring
  have hB' : B = 8 * (-((t : ℤ) + 1) * ∏ i ∈ range m, ((p (i + 1) : ℤ) - k)) := by
    rw [hB, ht]; push_cast; ring
  rw [hA', hB'] at hAB
  have key : (4 : ℤ) = 8 * (z * (-((t : ℤ) + 1) * ∏ i ∈ range m, ((p (i + 1) : ℤ) - k)) -
      (2 * s * t + 3 * s + t + 1)) := by
    linear_combination hAB
  generalize (z * (-((t : ℤ) + 1) * ∏ i ∈ range m, ((p (i + 1) : ℤ) - k)) -
      (2 * s * t + 3 * s + t + 1)) = u at key
  omega

/-- **Smarandache's Problem 27 (ii).** There are infinitely many `k ∈ ℕ*` for which no `R_m`
(`m ≥ 1`) is an integer. -/
theorem smarandache27_conjecture_ii :
    Set.Infinite {k : ℕ | 0 < k ∧ ∀ m, 1 ≤ m → ∀ z : ℤ, R k m ≠ z} := by
  have hsub : Set.range (fun t : ℕ => 8 * t + 10) ⊆
      {k : ℕ | 0 < k ∧ ∀ m, 1 ≤ m → ∀ z : ℤ, R k m ≠ z} := by
    rintro _ ⟨t, rfl⟩
    dsimp only
    exact ⟨by omega, smarandache27_not_integer _ (by omega) (by omega)⟩
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
  intro a b h
  simp only at h
  omega

/-- A solution of `x³ + y³ + z³ = 1` is *nontrivial* when no two coordinates sum to `0`
(the trivial ones are the permutations of `(1, t, -t)`). -/
def NontrivialSol (v : ℤ × ℤ × ℤ) : Prop :=
  v.1 ^ 3 + v.2.1 ^ 3 + v.2.2 ^ 3 = 1 ∧
    v.1 + v.2.1 ≠ 0 ∧ v.2.1 + v.2.2 ≠ 0 ∧ v.1 + v.2.2 ≠ 0

/-- Sanity check: the two solutions quoted in the problem are nontrivial. -/
theorem smarandache26_examples : NontrivialSol (9, 10, -12) ∧ NontrivialSol (-6, -8, 9) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Mahler's family. -/
def mahler (t : ℤ) : ℤ × ℤ × ℤ := (9 * t ^ 4, 3 * t - 9 * t ^ 4, 1 - 9 * t ^ 3)

theorem mahler_nontrivial (t : ℤ) (ht : 1 ≤ t) : NontrivialSol (mahler t) := by
  have h3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have h4 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
  refine ⟨by simp only [mahler]; ring, ?_, ?_, ?_⟩ <;> simp only [mahler]
  · intro h; nlinarith
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Smarandache's Problem 26.** `x³ + y³ + z³ = 1` has infinitely many nontrivial integer
solutions. -/
theorem smarandache26_infinitely_many : Set.Infinite {v : ℤ × ℤ × ℤ | NontrivialSol v} := by
  have hsub : (fun n : ℕ => mahler ((n : ℤ) + 1)) '' Set.univ ⊆ {v | NontrivialSol v} := by
    rintro _ ⟨n, -, rfl⟩
    exact mahler_nontrivial _ (by omega)
  refine Set.Infinite.mono hsub (Set.infinite_univ.image ?_)
  intro a _ b _ h
  simp only [mahler, Prod.mk.injEq] at h
  have h1 := h.2.1
  have : ((a : ℤ) + 1) = (b : ℤ) + 1 := by nlinarith [h.1, h.2.2]
  exact_mod_cast (by omega : (a : ℤ) = b)

end Smarandache

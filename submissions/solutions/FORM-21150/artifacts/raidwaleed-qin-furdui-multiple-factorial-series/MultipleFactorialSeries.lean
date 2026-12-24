import Mathlib

/-!
# Qin–Furdui, "Three open problems and a conjecture" (Open Math. 13 (2015) 729–736):
# Theorem 1.7 at `l = k`, `z = 1` (Furdui's Open Problem 3.137 and the accompanying Conjecture)

For an integer `k ≥ 1`,
  `∑_{n₁,…,n_k ≥ 1} n₁ n₂ ⋯ n_k / (n₁ + ⋯ + n_k)! = a_k · e`,
  `a_k = ∑_{i=0}^{k-1} C(k-1, i) / (k+i)!`,
so the series is a rational multiple of `e` (the Conjecture), with the values
`a₂ = 2/3, a₃ = 31/120, a₄ = 179/2520, a₅ = 787/51840, a₆ = 6631/2494800` listed in the paper.

This is a formalization of a published result (H. Qin and O. Furdui, 2015). Only Theorem 1.7
with `l = k` and `z = 1` is formalized; see `SOLUTION.md` for what is not covered.

Proof route (the same as the paper's): group the tuples by their total `N`; the sum of
`n₁ ⋯ n_k` over compositions of `N` into `k` positive parts is `C(N+k-1, 2k-1)`; expand this by
Vandermonde's identity and sum the resulting shifted exponential series.
-/

open Finset Finset.Nat
open scoped Nat

namespace QinFurdui

/-- The summand of Problem 3.137, indexed by `k`-tuples of positive integers:
`n₁ n₂ ⋯ n_k / (n₁ + ⋯ + n_k)!`. -/
noncomputable def term {k : ℕ} (n : Fin k → ℕ+) : ℝ :=
  (∏ i, ((n i : ℕ) : ℝ)) / (((∑ i, (n i : ℕ))! : ℕ) : ℝ)

/-- The paper's rational number `a_k = ∑_{i=0}^{k-1} C(k-1, i) / (k+i)!`. -/
def a (k : ℕ) : ℚ := ∑ i ∈ range k, ((k - 1).choose i : ℚ) / ((k + i)! : ℚ)

/-- The same summand written with `n i = m i + 1`, `m i : ℕ` (used in the proof). -/
noncomputable def term0 {k : ℕ} (m : Fin k → ℕ) : ℝ :=
  (∏ i, ((m i : ℝ) + 1)) / (((∑ i, (m i + 1))! : ℕ) : ℝ)

/-! ### Binomial identities -/

/-- Hockey stick, antidiagonal form. -/
lemma hockey (r M : ℕ) :
    ∑ p ∈ antidiagonal M, (p.2 + r).choose r = (M + r + 1).choose (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    dsimp only
    rw [ih]
    have e : (M + 1 + r + 1).choose (r + 1)
        = (M + 1 + r).choose r + (M + 1 + r).choose (r + 1) := Nat.choose_succ_succ' _ _
    rw [e, show M + r + 1 = M + 1 + r by omega]

/-- Iterated hockey stick: `∑_{a+b=M} (a+1) C(b+r, r) = C(M+r+2, r+2)`. -/
lemma dhockey (r M : ℕ) :
    ∑ p ∈ antidiagonal M, (p.1 + 1) * (p.2 + r).choose r = (M + r + 2).choose (r + 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    dsimp only
    have hsplit : ∑ p ∈ antidiagonal M, (p.1 + 1 + 1) * (p.2 + r).choose r
        = ∑ p ∈ antidiagonal M, (p.1 + 1) * (p.2 + r).choose r
          + ∑ p ∈ antidiagonal M, (p.2 + r).choose r := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      ring
    rw [hsplit, ih, hockey]
    have e1 : (M + 1 + r + 2).choose (r + 2)
        = (M + r + 2).choose (r + 1) + (M + r + 2).choose (r + 2) := by
      rw [show M + 1 + r + 2 = (M + r + 2) + 1 by omega]
      exact Nat.choose_succ_succ' _ _
    have e2 : (M + r + 2).choose (r + 1)
        = (M + r + 1).choose r + (M + r + 1).choose (r + 1) := by
      rw [show M + r + 2 = (M + r + 1) + 1 by omega]
      exact Nat.choose_succ_succ' _ _
    rw [e1, e2, show M + 1 + r = M + r + 1 by omega]
    omega

/-- Vandermonde in the form used: `C(M+2k+1, 2k+1) = ∑_{i=0}^{k} C(k,i) C(M+k+1, k+1+i)`. -/
lemma vdm (k M : ℕ) :
    (M + 2 * k + 1).choose (2 * k + 1)
      = ∑ i ∈ range (k + 1), k.choose i * (M + (k + 1)).choose (k + 1 + i) := by
  rw [show M + 2 * k + 1 = k + (M + (k + 1)) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => k.choose u * (M + (k + 1)).choose v),
    show (2 * k + 1).succ = (k + 1) + (k + 1) by omega, Finset.sum_range_add]
  have hz : ∑ x ∈ range (k + 1),
      k.choose (k + 1 + x) * (M + (k + 1)).choose (2 * k + 1 - (k + 1 + x)) = 0 :=
    sum_eq_zero fun x _ => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [hz, add_zero]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show k + 1 - 1 - j = k - j by omega, Nat.choose_symm (by omega : j ≤ k),
    show k + 1 + (k - j) = 2 * k + 1 - j by omega]

/-! ### Compositions: the fibre sums -/

lemma fibre_succ (k M : ℕ) (F : (Fin (k + 1) → ℕ) → ℕ) :
    ∑ x ∈ antidiagonalTuple (k + 1) M, F x
      = ∑ p ∈ antidiagonal M, ∑ y ∈ antidiagonalTuple k p.2, F (Fin.cons p.1 y) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x 0, M - x 0), Fin.tail x⟩)
    (fun s => Fin.cons s.1.1 s.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : ∑ i, x i = M := mem_antidiagonalTuple.mp hx
    rw [Fin.sum_univ_succ] at hx'
    simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal]
    refine ⟨by omega, ?_⟩
    rw [mem_antidiagonalTuple]
    simp only [Fin.tail]
    omega
  · rintro ⟨⟨a, b⟩, y⟩ hs
    simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal] at hs
    obtain ⟨hab, hy⟩ := hs
    have hy' : ∑ i, y i = b := mem_antidiagonalTuple.mp hy
    rw [mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro x _
    exact Fin.cons_self_tail x
  · rintro ⟨⟨a, b⟩, y⟩ hs
    simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal] at hs
    have hb : M - a = b := by omega
    simp only [Fin.cons_zero, Fin.tail_cons, hb]
  · intro x _
    simp only [Fin.cons_self_tail]

/-- The sum of `∏ (x i + 1)` over `(k+1)`-tuples of naturals with total `M` is
`C(M+2k+1, 2k+1)` (i.e. the sum of `n₁ ⋯ n_K` over compositions of `N = M+K` into
`K = k+1` positive parts is `C(N+K-1, 2K-1)`). -/
lemma fibre_prod (k M : ℕ) :
    ∑ x ∈ antidiagonalTuple (k + 1) M, ∏ i, (x i + 1) = (M + 2 * k + 1).choose (2 * k + 1) := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    rw [fibre_succ]
    have h1 : ∀ p ∈ antidiagonal M,
        ∑ y ∈ antidiagonalTuple (k + 1) p.2,
            ∏ i, ((Fin.cons p.1 y : Fin (k + 2) → ℕ) i + 1)
          = (p.1 + 1) * (p.2 + (2 * k + 1)).choose (2 * k + 1) := by
      intro p _
      rw [show p.2 + (2 * k + 1) = p.2 + 2 * k + 1 by omega, ← ih p.2, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    rw [sum_congr rfl h1, dhockey, show M + (2 * k + 1) + 2 = M + 2 * (k + 1) + 1 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]

lemma fibre_val (k M : ℕ) :
    ∑ x ∈ antidiagonalTuple (k + 1) M, term0 x
      = ((M + 2 * k + 1).choose (2 * k + 1) : ℝ) / ((M + (k + 1))! : ℝ) := by
  have hs : ∀ x ∈ antidiagonalTuple (k + 1) M,
      term0 x = ((∏ i, (x i + 1) : ℕ) : ℝ) / ((M + (k + 1))! : ℝ) := by
    intro x hx
    have hx' : ∑ i, x i = M := mem_antidiagonalTuple.mp hx
    have htot : ∑ i, (x i + 1) = M + (k + 1) := by
      rw [sum_add_distrib, hx']
      simp
    unfold term0
    rw [htot, Nat.cast_prod]
    push_cast
    rfl
  rw [sum_congr rfl hs, ← sum_div, ← Nat.cast_sum, fibre_prod]

/-! ### The exponential series -/

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- `∑ 1/n! = e`. (The only place where the Mathlib exponential API is used.) -/
lemma expOne : HasSum (fun n : ℕ => 1 / (n ! : ℝ)) (Real.exp 1) := by
  first
  | (have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
     rw [← Real.exp_eq_exp_ℝ] at h
     simpa using h)
  | (have h := expSeries_div_hasSum_exp (1 : ℝ)
     rw [← Real.exp_eq_exp_ℝ] at h
     simpa using h)

/-- `∑_M C(M+K, K+i) / (M+K)! = e / (K+i)!`. -/
lemma shifted (K i : ℕ) :
    HasSum (fun M : ℕ => ((M + K).choose (K + i) : ℝ) / ((M + K)! : ℝ))
      (Real.exp 1 / ((K + i)! : ℝ)) := by
  rw [← hasSum_nat_add_iff' i]
  have hz : ∑ j ∈ range i, ((j + K).choose (K + i) : ℝ) / ((j + K)! : ℝ) = 0 :=
    sum_eq_zero fun j hj => by
      have := mem_range.mp hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [hz, sub_zero]
  have h2 := expOne.mul_right (1 / ((K + i)! : ℝ))
  rw [show Real.exp 1 / ((K + i)! : ℝ) = Real.exp 1 * (1 / ((K + i)! : ℝ)) by ring]
  refine h2.congr_fun ?_
  intro j
  have h := Nat.choose_mul_factorial_mul_factorial (show K + i ≤ j + i + K by omega)
  rw [show j + i + K - (K + i) = j by omega] at h
  have hc : ((j + i + K).choose (K + i) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hf1 : ((K + i)! : ℝ) ≠ 0 := by positivity
  have hf2 : (j ! : ℝ) ≠ 0 := by positivity
  show ((j + i + K).choose (K + i) : ℝ) / ((j + i + K)! : ℝ) = 1 / (j ! : ℝ) * (1 / ((K + i)! : ℝ))
  rw [← h]
  push_cast
  field_simp

lemma series (k : ℕ) :
    HasSum (fun M : ℕ => ((M + 2 * k + 1).choose (2 * k + 1) : ℝ) / ((M + (k + 1))! : ℝ))
      (Real.exp 1 * ∑ i ∈ range (k + 1), (k.choose i : ℝ) / ((k + 1 + i)! : ℝ)) := by
  have hfun : (fun M : ℕ => ((M + 2 * k + 1).choose (2 * k + 1) : ℝ) / ((M + (k + 1))! : ℝ))
      = fun M => ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * (((M + (k + 1)).choose (k + 1 + i) : ℝ) / ((M + (k + 1))! : ℝ)) := by
    funext M
    rw [vdm k M]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hfun, mul_sum]
  apply hasSum_sum
  intro i _
  have h := (shifted (k + 1) i).mul_left (k.choose i : ℝ)
  rw [show Real.exp 1 * ((k.choose i : ℝ) / ((k + 1 + i)! : ℝ))
      = (k.choose i : ℝ) * (Real.exp 1 / ((k + 1 + i)! : ℝ)) by ring]
  exact h

/-! ### The main theorem -/

theorem hasSum_term0 (k : ℕ) :
    HasSum (fun x : Fin (k + 1) → ℕ => term0 x)
      (Real.exp 1 * ∑ i ∈ range (k + 1), (k.choose i : ℝ) / ((k + 1 + i)! : ℝ)) := by
  let f : (Σ M, antidiagonalTuple (k + 1) M) → ℝ := fun s => term0 (s.2 : Fin (k + 1) → ℕ)
  let g : ℕ → ℝ := fun M => ((M + 2 * k + 1).choose (2 * k + 1) : ℝ) / ((M + (k + 1))! : ℝ)
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [f, term0]
    positivity
  have hfib : ∀ M, HasSum (fun y : antidiagonalTuple (k + 1) M => f ⟨M, y⟩) (g M) := by
    intro M
    have h := hasSum_fintype (fun y : antidiagonalTuple (k + 1) M => term0 (y : Fin (k + 1) → ℕ))
    rw [Finset.sum_coe_sort, fibre_val] at h
    exact h
  have hg := series k
  have hsum : Summable f := by
    refine (summable_sigma_of_nonneg hf0).mpr ⟨fun M => (hfib M).summable, ?_⟩
    have : (fun M => ∑' y, f ⟨M, y⟩) = g := funext fun M => (hfib M).tsum_eq
    rw [this]
    exact hg.summable
  have h1 := hsum.hasSum.sigma hfib
  have h2 : HasSum f (Real.exp 1 * ∑ i ∈ range (k + 1), (k.choose i : ℝ) / ((k + 1 + i)! : ℝ)) := by
    rw [← h1.unique hg]
    exact hsum.hasSum
  exact (sigmaAntidiagonalTupleEquivTuple (k + 1)).hasSum_iff.mp h2

/-- `a_k` as a real number. -/
lemma a_cast (k : ℕ) :
    ((a k : ℚ) : ℝ) = ∑ i ∈ range k, ((k - 1).choose i : ℝ) / ((k + i)! : ℝ) := by
  unfold a
  push_cast
  rfl

/-- **Theorem 1.7 (l = k, z = 1) / Open Problem 3.137.** For every integer `k ≥ 1`,
`∑_{n₁,…,n_k ≥ 1} n₁⋯n_k / (n₁+⋯+n_k)! = a_k · e` with
`a_k = ∑_{i=0}^{k-1} C(k-1,i)/(k+i)!`. Stated with `HasSum`, so the series also converges. -/
theorem multiple_factorial_series (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : Fin k → ℕ+ => term n) ((a k : ℝ) * Real.exp 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let E : (Fin (k + 1) → ℕ+) ≃ (Fin (k + 1) → ℕ) :=
    Equiv.piCongrRight fun _ => Equiv.pnatEquivNat
  rw [← E.symm.hasSum_iff]
  have hfun : (fun n : Fin (k + 1) → ℕ+ => term n) ∘ E.symm = fun m => term0 m := by
    funext m
    simp only [Function.comp, E, term, term0, Equiv.piCongrRight_symm_apply,
      Equiv.pnatEquivNat_symm_apply, Pi.map_apply, Nat.succPNat_coe, Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one]
  rw [hfun, a_cast, mul_comm]
  have h := hasSum_term0 k
  simp only [Nat.add_sub_cancel] at h ⊢
  exact h

theorem multiple_factorial_series_summable (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun n : Fin k → ℕ+ => term n) :=
  (multiple_factorial_series k hk).summable

/-- **The Conjecture (answered in the affirmative).** For every `k ≥ 1` the series is a
rational multiple of `e`. -/
theorem conjecture (k : ℕ) (hk : 1 ≤ k) :
    ∃ q : ℚ, HasSum (fun n : Fin k → ℕ+ => term n) ((q : ℝ) * Real.exp 1) :=
  ⟨a k, multiple_factorial_series k hk⟩

/-! ### The values listed in the paper (and checked instances of the hypothesis `1 ≤ k`) -/

theorem a_one : a 1 = 1 := by norm_num [a, Finset.sum_range_succ, Nat.factorial]
theorem a_two : a 2 = 2 / 3 := by norm_num [a, Finset.sum_range_succ, Nat.factorial]
theorem a_three : a 3 = 31 / 120 := by norm_num [a, Finset.sum_range_succ, Nat.factorial]
theorem a_four : a 4 = 179 / 2520 := by norm_num [a, Finset.sum_range_succ, Nat.factorial]
theorem a_five : a 5 = 787 / 51840 := by
  have h42 : Nat.choose 4 2 = 6 := by decide
  norm_num [a, Finset.sum_range_succ, Nat.factorial, h42]
theorem a_six : a 6 = 6631 / 2494800 := by
  have h52 : Nat.choose 5 2 = 10 := by decide
  have h53 : Nat.choose 5 3 = 10 := by decide
  norm_num [a, Finset.sum_range_succ, Nat.factorial, h52, h53]

/-- `f_{2,2}(1) = 2e/3`. -/
example : HasSum (fun n : Fin 2 → ℕ+ => term n) (2 / 3 * Real.exp 1) := by
  have h := multiple_factorial_series 2 (by norm_num)
  rw [a_two] at h
  simpa using h

/-- `f_{4,4}(1) = 179e/2520`: the first case (`k = 4`) that was open. -/
example : HasSum (fun n : Fin 4 → ℕ+ => term n) (179 / 2520 * Real.exp 1) := by
  have h := multiple_factorial_series 4 (by norm_num)
  rw [a_four] at h
  simpa using h

/-- `f_{6,6}(1) = 6631e/2494800`. -/
example : HasSum (fun n : Fin 6 → ℕ+ => term n) (6631 / 2494800 * Real.exp 1) := by
  have h := multiple_factorial_series 6 (by norm_num)
  rw [a_six] at h
  simpa using h

end QinFurdui

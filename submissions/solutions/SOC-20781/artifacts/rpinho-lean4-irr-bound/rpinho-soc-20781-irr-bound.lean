/-
SOC-20781 · Cuthbert (2023), "The Use of the Partitioning Theorem to Prove Further Results
Regarding the Distribution of IRRs: And an Open Question", J. Risk Financial Manag. 16(8):348,
https://doi.org/10.3390/jrfm16080348, Section 6, questions (i) and (ii).

Lean 4 formalization of the proof by jakeybakeypants (merged PR #261,
submissions/solutions/SOC-20781/artifacts/jakeybakeypants-irr-root-bound.md). The theorem and the
proof strategy are theirs: (1) nonpositive discounted prefixes at H and nonnegative discounted
suffixes at L from the pure-investment partition, (2) r k h_k ≥ (r+k-1) S h_{k-1} for complete
homogeneous symmetric polynomials, (3) the one-sided root bound from the vanishing coefficient of
F(z)/(1-z) · ∏(1 - x_i z)⁻¹, (4) the reversed transaction at 1/L, and Cauchy–Schwarz.
One local difference: inequality (2) is proved here from Newton's identity
k h_k = ∑ h_{k-j} p_j and a Chebyshev-type rearrangement, instead of the sum-of-squares certificate (3).

Main result: `T.irr_count_bound` at the end of the file. Gross IRRs are the positive real roots
(with multiplicity) of `npvPoly n a = ∑ a_j β^(n-j)`, i.e. β = 1 + u for every IRR u > -1.
Pure investments are a structure (`PureInvestment`) with nonnegative invested capital at its own
rate and zero final capital; the transaction is any sum of time-shifted pure investments ending by
date n whose gross returns lie in [L, H] (Cuthbert's partition is a special case, with
H = 1 + σ₁ and L = 1 + σ_K).
-/
import Mathlib

open PowerSeries Finset

namespace T

noncomputable def g (x : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => x ^ k
noncomputable def ψ (x : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => if k = 0 then 0 else x ^ k
noncomputable def Hs (s : Multiset ℝ) : PowerSeries ℝ := (s.map g).prod
noncomputable def Ψs (s : Multiset ℝ) : PowerSeries ℝ := (s.map ψ).sum
/-- Euler operator `f ↦ z f'(z)`. -/
noncomputable def E (f : PowerSeries ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => (k : ℝ) * coeff k f

lemma E_mul (f h : PowerSeries ℝ) : E (f * h) = E f * h + f * E h := by
  ext k
  simp only [E, coeff_mk, map_add, coeff_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]; push_cast; ring

lemma E_g (x : ℝ) : E (g x) = g x * ψ x := by
  ext k
  simp only [E, g, ψ, coeff_mk, coeff_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.sum_antidiagonal_succ']
    simp only [Nat.succ_ne_zero, ite_false, mul_zero, zero_add, ite_true]
    have : ∀ p ∈ antidiagonal k, x ^ p.1 * x ^ (p.2 + 1) = x ^ (k+1) := by
      intro p hp; rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [← pow_add]; congr 1; omega
    rw [sum_congr rfl this, sum_const, Nat.card_antidiagonal]; simp

lemma E_H (s : Multiset ℝ) : E (Hs s) = Hs s * Ψs s := by
  induction s using Multiset.induction_on with
  | empty => ext k; simp [Hs, Ψs, E, coeff_one]
  | cons y s ih =>
    simp only [Hs, Ψs, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at ih ⊢
    rw [E_mul, E_g, ih]; ring

noncomputable def h (s : Multiset ℝ) (k : ℕ) : ℝ := coeff k (Hs s)
def p (s : Multiset ℝ) (k : ℕ) : ℝ := (s.map fun x => x ^ k).sum

lemma coeff_Ψ (s : Multiset ℝ) (k : ℕ) : coeff (k+1) (Ψs s) = p s (k+1) := by
  simp only [Ψs, p, map_multiset_sum, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro x _; simp [ψ]

lemma newton (s : Multiset ℝ) (k : ℕ) :
    ((k:ℝ)+1) * h s (k+1) = ∑ q ∈ antidiagonal k, h s q.1 * p s (q.2+1) := by
  have := congrArg (coeff (k+1)) (E_H s)
  simp only [E, coeff_mk] at this
  rw [coeff_mul, Nat.sum_antidiagonal_succ'] at this
  simp only [h]; push_cast at this; rw [this]
  have h0 : coeff 0 (Ψs s) = 0 := by
    rw [Ψs, map_multiset_sum, Multiset.map_map]
    apply Multiset.sum_eq_zero
    intro y hy
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hy
    simp [ψ]
  rw [h0, mul_zero, zero_add]
  refine sum_congr rfl fun q _ => ?_
  rw [coeff_Ψ]


lemma pow_mono_prod (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (b : ℕ) :
    0 ≤ (x - y) * (x ^ b - y ^ b) := by
  rcases le_total x y with hxy | hxy
  · have := pow_le_pow_left₀ hx hxy b
    nlinarith
  · have := pow_le_pow_left₀ hy hxy b
    nlinarith

lemma p_cons (y : ℝ) (s : Multiset ℝ) (k : ℕ) : p (y ::ₘ s) k = y ^ k + p s k := by
  simp [p]

lemma cheb_aux (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) (y : ℝ) (hy : 0 ≤ y) (b : ℕ) :
    p s 1 * y ^ b + y * p s b ≤ (Multiset.card s : ℝ) * y ^ (b+1) + p s (b+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [p]
  | cons x s ih =>
    have hx : 0 ≤ x := hs x (Multiset.mem_cons_self x s)
    have ih := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    simp only [p_cons, Multiset.card_cons, pow_one] at ih ⊢
    push_cast
    have := pow_mono_prod x y hx hy b
    simp only [pow_succ] at ih ⊢
    nlinarith [ih, this]

lemma cheb (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) (b : ℕ) :
    p s 1 * p s b ≤ (Multiset.card s : ℝ) * p s (b+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [p]
  | cons y s ih =>
    have hy : 0 ≤ y := hs y (Multiset.mem_cons_self y s)
    have hs' : ∀ z ∈ s, 0 ≤ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have ih := ih hs'
    have aux := cheb_aux s hs' y hy b
    simp only [p_cons, Multiset.card_cons, pow_one] at ih aux ⊢
    push_cast
    simp only [pow_succ] at ih aux ⊢
    nlinarith [ih, aux]

lemma h_nonneg (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) : 0 ≤ h s k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => simp [h, Hs, coeff_one]; split_ifs <;> norm_num
  | cons y s ih =>
    have hy : 0 ≤ y := hs y (Multiset.mem_cons_self y s)
    have ih := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    simp only [h, Hs, Multiset.map_cons, Multiset.prod_cons, coeff_mul] at ih ⊢
    exact sum_nonneg fun q _ => mul_nonneg (by simp [g]; exact pow_nonneg hy _) (ih _)

lemma h_zero (s : Multiset ℝ) : h s 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [h, Hs]
  | cons y s ih =>
    simp only [h, Hs, Multiset.map_cons, Multiset.prod_cons, coeff_mul] at ih ⊢
    simp [ih, g]

lemma p_zero (s : Multiset ℝ) : p s 0 = Multiset.card s := by simp [p]

lemma sum_hp (s : Multiset ℝ) (k : ℕ) :
    ∑ q ∈ antidiagonal k, h s q.1 * p s q.2 = ((Multiset.card s : ℝ) + k) * h s k := by
  cases k with
  | zero => simp [h_zero, p_zero]
  | succ j =>
    rw [Nat.sum_antidiagonal_succ', ← newton, p_zero]; push_cast; ring

/-- Inequality (2) of the manuscript, in the form `r (k+1) h_{k+1} ≥ (r+k) S h_k`. -/
lemma ineq2 (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    ((Multiset.card s : ℝ) + k) * p s 1 * h s k
      ≤ (Multiset.card s : ℝ) * ((k:ℝ)+1) * h s (k+1) := by
  rw [mul_assoc (Multiset.card s : ℝ), newton, mul_sum, mul_comm _ (p s 1), mul_assoc,
    ← sum_hp, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have := cheb s hs q.2
  have := h_nonneg s hs q.1
  nlinarith


lemma p_one (s : Multiset ℝ) : p s 1 = s.sum := by simp [p]

lemma sum_pos_of (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) (hr : s ≠ 0) : 0 < s.sum := by
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hr
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.sum_cons]
  have : 0 ≤ t.sum := Multiset.sum_nonneg fun z hz => (hs z (Multiset.mem_cons_of_mem hz)).le
  linarith [hs y (Multiset.mem_cons_self y t)]

lemma card_pos_of (s : Multiset ℝ) (hr : s ≠ 0) : (0:ℝ) < Multiset.card s := by
  have := Multiset.card_pos.2 hr
  exact_mod_cast this

lemma h_pos (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) (hr : s ≠ 0) (k : ℕ) : 0 < h s k := by
  induction k with
  | zero => rw [h_zero]; norm_num
  | succ k ih =>
    have h2 := ineq2 s (fun x hx => (hs x hx).le) k
    have hS := sum_pos_of s hs hr
    have hc := card_pos_of s hr
    rw [p_one] at h2
    have : 0 < ((Multiset.card s : ℝ) + k) * s.sum * h s k := by positivity
    have h3 : 0 < (Multiset.card s : ℝ) * ((k:ℝ)+1) * h s (k+1) := lt_of_lt_of_le this h2
    have h4 : 0 < (Multiset.card s : ℝ) * ((k:ℝ)+1) := by positivity
    exact pos_of_mul_pos_right h3 h4.le

lemma h_strict (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) (hr : s ≠ 0) (m : ℕ)
    (hS : ((m:ℝ)+1) * Multiset.card s < ((Multiset.card s : ℝ) + m) * s.sum)
    (k : ℕ) (hk : k ≤ m) : h s k < h s (k+1) := by
  have h2 := ineq2 s (fun x hx => (hs x hx).le) k
  rw [p_one] at h2
  have hpos := h_pos s hs hr k
  set r : ℝ := (Multiset.card s : ℝ)
  have hr1 : (1:ℝ) ≤ r := by
    have : 1 ≤ Multiset.card s := Multiset.card_pos.2 hr
    simp only [r]; exact_mod_cast this
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast hk
  have B : ((k:ℝ)+1) * (r + m) ≤ (r + k) * ((m:ℝ)+1) := by nlinarith
  have key : r * ((k:ℝ)+1) * (r + m) < (r + k) * s.sum * (r + m) := by
    have hk0 : (0:ℝ) ≤ k := by positivity
    have e1 : r * ((k:ℝ)+1) * (r + m) ≤ r * ((r + k) * ((m:ℝ)+1)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left B (by linarith)
    have e2 : r * ((r + k) * ((m:ℝ)+1)) < (r + k) * s.sum * (r + m) := by
      have := mul_lt_mul_of_pos_left hS (show (0:ℝ) < r + k by linarith)
      nlinarith [this]
    linarith
  have hm0 : (0:ℝ) < r + m := by positivity
  have key2 : r * ((k:ℝ)+1) < (r + k) * s.sum := lt_of_mul_lt_mul_right key hm0.le
  have : r * ((k:ℝ)+1) * h s k < (r + k) * s.sum * h s k := mul_lt_mul_of_pos_right key2 hpos
  have h5 : r * ((k:ℝ)+1) * h s k < r * ((k:ℝ)+1) * h s (k+1) := lt_of_lt_of_le this h2
  exact lt_of_mul_lt_mul_left h5 (by positivity)

lemma one_sub_mul_g (x : ℝ) : (1 - PowerSeries.C x * X) * g x = 1 := by
  ext k
  cases k with
  | zero => simp [g, sub_mul, mul_assoc]
  | succ k =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp [g, coeff_one, pow_succ]; ring

lemma coeff_prefix (c : ℕ → ℝ) (a : ℕ) :
    coeff a (PowerSeries.mk c * g 1) = ∑ j ∈ range (a+1), c j := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [g]

lemma coeff_diff_zero (s : Multiset ℝ) : coeff 0 ((1 - X) * Hs s) = 1 := by
  have := h_zero s
  simp only [h, coeff_zero_eq_constantCoeff_apply] at this
  simp [sub_mul, this]

lemma coeff_diff_succ (s : Multiset ℝ) (b : ℕ) :
    coeff (b+1) ((1 - X) * Hs s) = h s (b+1) - h s b := by
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]; rfl

/-- Section 3 of the manuscript, after rescaling: if all prefix sums of `c` are nonnegative,
`c 0 > 0`, and the coefficient of `z^(m+1)` in `(∑ c_j z^j) * ∏ 1/(1 - x_i z)` vanishes,
then `(r + m) * ∑ x_i ≤ (m + 1) * r`. -/
lemma core (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) (hr : s ≠ 0) (c : ℕ → ℝ) (m : ℕ)
    (hC : ∀ t ≤ m+1, 0 ≤ ∑ j ∈ range (t+1), c j) (hc0 : 0 < c 0)
    (hz : coeff (m+1) (PowerSeries.mk c * Hs s) = 0) :
    ((Multiset.card s : ℝ) + m) * s.sum ≤ ((m:ℝ)+1) * Multiset.card s := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  have hdec : PowerSeries.mk c * Hs s = (PowerSeries.mk c * g 1) * ((1 - X) * Hs s) := by
    have := one_sub_mul_g 1
    rw [map_one, one_mul] at this
    calc PowerSeries.mk c * Hs s = PowerSeries.mk c * ((1 - X) * g 1) * Hs s := by
          rw [this, mul_one]
      _ = _ := by ring
  rw [hdec, coeff_mul] at hz
  have hpos : 0 < ∑ q ∈ antidiagonal (m+1),
      coeff q.1 (PowerSeries.mk c * g 1) * coeff q.2 ((1 - X) * Hs s) := by
    apply sum_pos'
    · intro q hq
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [coeff_prefix]
      refine mul_nonneg (hC _ (by omega)) ?_
      rcases q with ⟨a, b⟩
      cases b with
      | zero => rw [coeff_diff_zero]; norm_num
      | succ b =>
        rw [coeff_diff_succ]
        have := h_strict s hs hr m hlt b (by simp at hq; omega)
        linarith
    · refine ⟨(0, m+1), by simp, ?_⟩
      rw [coeff_prefix, coeff_diff_succ]
      simp only [zero_add, sum_range_one]
      have := h_strict s hs hr m hlt m le_rfl
      exact mul_pos hc0 (by linarith)
  linarith


/-- The cashflow polynomial in the discount variable `z = 1/(1+u)`: `A(z) = ∑ a_j z^j`. -/
noncomputable def Apoly (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ range (n+1), Polynomial.C (a j) * Polynomial.X ^ j

lemma Apoly_coeff (n : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (Apoly n a).coeff j = if j ≤ n then a j else 0 := by
  simp only [Apoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [Nat.lt_succ_iff]

lemma Apoly_natDegree_le (n : ℕ) (a : ℕ → ℝ) : (Apoly n a).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Apoly_coeff, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hj))]

lemma linfac_natDegree (β : ℝ) (hβ : β ≠ 0) :
    (1 - Polynomial.C β * Polynomial.X).natDegree = 1 := by
  have : (1 - Polynomial.C β * Polynomial.X) = Polynomial.C (-β) * Polynomial.X + Polynomial.C 1 := by
    simp; ring
  rw [this]; exact Polynomial.natDegree_linear (neg_ne_zero.mpr hβ)

lemma linfac_ne_zero (β : ℝ) (hβ : β ≠ 0) : (1 - Polynomial.C β * Polynomial.X) ≠ 0 := by
  intro h0
  have := linfac_natDegree β hβ
  rw [h0] at this; simp at this

lemma Pi_natDegree (s : Multiset ℝ) (hs : ∀ β ∈ s, 0 < β) :
    (s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod.natDegree = Multiset.card s := by
  rw [Polynomial.natDegree_multiset_prod]
  · rw [Multiset.map_map]
    rw [Multiset.map_congr rfl (g := fun _ => 1)]
    · simp
    · intro β hβ; exact linfac_natDegree β (hs β hβ).ne'
  · intro h0
    obtain ⟨β, hβ, he⟩ := Multiset.mem_map.1 h0
    exact linfac_ne_zero β (hs β hβ).ne' he

lemma rescale_C' (D b : ℝ) : rescale D (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma rescale_Pi (s : Multiset ℝ) (D : ℝ) :
    rescale D ((s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod : Polynomial ℝ)
      = ((s.map (· * D)).map fun y => 1 - PowerSeries.C y * X).prod := by
  have : ∀ f : Polynomial ℝ, rescale D (f : PowerSeries ℝ) =
      ((rescale D).comp (Polynomial.coeToPowerSeries.ringHom)) f := fun f => rfl
  rw [this, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro β _
  simp [Polynomial.coeToPowerSeries.ringHom, rescale_X, rescale_C']
  ring

lemma Pi_mul_H (x : Multiset ℝ) :
    (x.map fun y => 1 - PowerSeries.C y * X).prod * Hs x = 1 := by
  rw [Hs, ← Multiset.prod_map_mul]
  simp [one_sub_mul_g]

/-- Inequality (4) of the manuscript. -/
lemma root_bound (n : ℕ) (a : ℕ → ℝ) (D : ℝ) (hD : 0 < D) (ha0 : a 0 < 0)
    (hpre : ∀ t ≤ n, ∑ j ∈ range (t+1), a j / D ^ j ≤ 0)
    (s : Multiset ℝ) (hs : ∀ β ∈ s, 0 < β) (hr : s ≠ 0)
    (hdvd : (s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod ∣ Apoly n a) :
    Multiset.card s ≤ n ∧
      (n : ℝ) * s.sum ≤ ((n : ℝ) - Multiset.card s + 1) * Multiset.card s * D := by
  obtain ⟨q, hq⟩ := hdvd
  set P0 := (s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod with hP
  have hA0 : Apoly n a ≠ 0 := by
    intro h0
    have := Apoly_coeff n a 0
    rw [h0] at this; simp at this; linarith
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hA0 hq
  have hP0 : P0 ≠ 0 := by rintro h0; rw [h0, zero_mul] at hq; exact hA0 hq
  have hdeg : P0.natDegree + q.natDegree ≤ n := by
    rw [← Polynomial.natDegree_mul hP0 hq0, ← hq]; exact Apoly_natDegree_le n a
  rw [hP, Pi_natDegree s hs] at hdeg
  set r := Multiset.card s with hrdef
  have hrn : r ≤ n := by omega
  refine ⟨hrn, ?_⟩
  set m := n - r with hm
  have hqm : q.natDegree ≤ m := by omega
  have hm1 : m + 1 ≤ n := by
    have : 0 < r := Multiset.card_pos.2 hr
    omega
  -- rescaled data
  set x := s.map (· * D⁻¹) with hx
  let c : ℕ → ℝ := fun j => if j ≤ n then -(a j / D ^ j) else 0
  have hcser : PowerSeries.mk c = -rescale D⁻¹ (Apoly n a : PowerSeries ℝ) := by
    ext j
    simp only [coeff_mk, map_neg, coeff_rescale, Polynomial.coeff_coe, Apoly_coeff, c]
    split_ifs <;> simp [div_eq_mul_inv, inv_pow]; ring
  have hz : coeff (m+1) (PowerSeries.mk c * Hs x) = 0 := by
    have hser : PowerSeries.mk c * Hs x = -rescale D⁻¹ (q : PowerSeries ℝ) := by
      have e1 : rescale D⁻¹ (Apoly n a : PowerSeries ℝ)
          = (x.map fun y => 1 - PowerSeries.C y * X).prod * rescale D⁻¹ (q : PowerSeries ℝ) := by
        rw [hq, Polynomial.coe_mul, RingHom.map_mul, hP, rescale_Pi, ← hx]
      rw [hcser, e1]
      calc -((x.map fun y => 1 - PowerSeries.C y * X).prod * rescale D⁻¹ (q : PowerSeries ℝ))
            * Hs x
          = -rescale D⁻¹ (q : PowerSeries ℝ) * ((x.map fun y => 1 - PowerSeries.C y * X).prod
            * Hs x) := by ring
        _ = _ := by rw [Pi_mul_H, mul_one]
    rw [hser, map_neg, coeff_rescale, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hxpos : ∀ y ∈ x, 0 < y := by
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
    exact mul_pos (hs β hβ) (inv_pos.2 hD)
  have hx0 : x ≠ 0 := by simpa [hx] using hr
  have hC : ∀ t ≤ m+1, 0 ≤ ∑ j ∈ range (t+1), c j := by
    intro t ht
    have : ∑ j ∈ range (t+1), c j = -∑ j ∈ range (t+1), a j / D ^ j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have : j ≤ n := by simp at hj; omega
      simp [c, this]
    rw [this]; linarith [hpre t (by omega)]
  have hc0 : 0 < c 0 := by simp [c]; linarith
  have key := core x hxpos hx0 c m hC hc0 hz
  have hcard : Multiset.card x = r := by simp [hx, hrdef]
  have hsum : x.sum = s.sum * D⁻¹ := by
    rw [hx, Multiset.sum_map_mul_right, Multiset.map_id']
  rw [hcard, hsum] at key
  have hmr : (m : ℝ) = (n : ℝ) - r := by rw [hm, Nat.cast_sub hrn]
  rw [hmr] at key
  have : ((r:ℝ) + ((n:ℝ) - r)) * (s.sum * D⁻¹) * D ≤ ((n:ℝ) - r + 1) * r * D :=
    mul_le_mul_of_nonneg_right key hD.le
  have e : ((r:ℝ) + ((n:ℝ) - r)) * (s.sum * D⁻¹) * D = n * s.sum := by
    field_simp; ring
  linarith


/-! ### Section 1: pure investments and discounted prefix / suffix sums -/

/-- A pure investment in Cuthbert's sense: cashflows `b 0, …, b d` (zero after `d`) whose
invested capital at its own gross return `G = 1 + σ`, `K_t = -∑_{j ≤ t} b_j G^(t-j)`, is
nonnegative at every date and zero at the final date `d` (so `σ` is its IRR). -/
structure PureInvestment where
  d : ℕ
  b : ℕ → ℝ
  G : ℝ
  G_pos : 0 < G
  b_zero : ∀ j, d < j → b j = 0
  capital_nonneg : ∀ t ≤ d, 0 ≤ -∑ j ∈ range (t+1), b j * G ^ (t - j)
  capital_final : ∑ j ∈ range (d+1), b j * G ^ (d - j) = 0

lemma balance_eq (b : ℕ → ℝ) (G : ℝ) (hG : 0 < G) (t : ℕ) :
    ∑ j ∈ range (t+1), b j * G ^ (t - j) = G ^ t * ∑ j ∈ range (t+1), b j / G ^ j := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [pow_sub₀ G hG.ne' hjt]
  field_simp

namespace PureInvestment

variable (P : PureInvestment)

/-- discounted cashflows at the block's own rate -/
noncomputable def v (j : ℕ) : ℝ := P.b j / P.G ^ j

lemma v_zero (j : ℕ) (hj : P.d < j) : P.v j = 0 := by simp [v, P.b_zero j hj]

lemma range_extend (f : ℕ → ℝ) (hf : ∀ j, P.d < j → f j = 0) (k : ℕ) (hk : P.d + 1 ≤ k) :
    ∑ j ∈ range k, f j = ∑ j ∈ range (P.d+1), f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [h]
    · rw [sum_range_succ, ih (by omega), hf k (by omega), add_zero]

lemma V_le (t : ℕ) : ∑ j ∈ range (t+1), P.v j ≤ 0 := by
  have key : ∀ t ≤ P.d, ∑ j ∈ range (t+1), P.v j ≤ 0 := by
    intro t ht
    have h1 := P.capital_nonneg t ht
    rw [balance_eq _ _ P.G_pos] at h1
    have hp : 0 < P.G ^ t := pow_pos P.G_pos t
    have : P.G ^ t * ∑ j ∈ range (t+1), P.v j ≤ 0 := by simpa [v] using h1
    nlinarith
  by_cases ht : t ≤ P.d
  · exact key t ht
  · rw [P.range_extend _ P.v_zero (t+1) (by omega)]; exact key P.d le_rfl

lemma V_final : ∑ j ∈ range (P.d+1), P.v j = 0 := by
  have h1 := P.capital_final
  rw [balance_eq _ _ P.G_pos] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (pow_ne_zero _ P.G_pos.ne')
  · simpa [v] using h

end PureInvestment

/-- Abel summation with decreasing nonnegative weights preserves nonpositive prefix sums. -/
lemma wprefix (v w : ℕ → ℝ) (hV : ∀ t, ∑ j ∈ range (t+1), v j ≤ 0)
    (hw : ∀ j, w (j+1) ≤ w j) (t : ℕ) :
    ∑ j ∈ range (t+1), w j * v j ≤ w t * ∑ j ∈ range (t+1), v j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ (fun j => v j)]
    have := hV t
    have := hw t
    nlinarith

/-- Abel summation with increasing nonnegative weights preserves nonnegative suffix sums. -/
lemma wsuffix (v w : ℕ → ℝ) (d : ℕ) (hV : ∀ t, ∑ j ∈ range (t+1), v j ≤ 0)
    (hT : ∑ j ∈ range (d+1), v j = 0)
    (hw : ∀ j, w j ≤ w (j+1)) (hw0 : ∀ j, 0 ≤ w j) :
    ∀ k u, u + k = d + 1 →
      0 ≤ ∑ j ∈ Ico u (d+1), v j ∧ w u * ∑ j ∈ Ico u (d+1), v j ≤ ∑ j ∈ Ico u (d+1), w j * v j := by
  intro k
  induction k with
  | zero => intro u hu; subst hu; simp
  | succ k ih =>
    intro u hu
    obtain ⟨ih1, ih2⟩ := ih (u+1) (by omega)
    have hlt : u < d + 1 := by omega
    rw [sum_eq_sum_Ico_succ_bot hlt, sum_eq_sum_Ico_succ_bot hlt (fun j => w j * v j)]
    have hTu : 0 ≤ v u + ∑ j ∈ Ico (u+1) (d+1), v j := by
      rw [← sum_eq_sum_Ico_succ_bot hlt]
      have e := sum_range_add_sum_Ico v (show u ≤ d + 1 by omega)
      rw [hT] at e
      cases u with
      | zero => simp at e ⊢; linarith
      | succ u => have := hV u; linarith
    refine ⟨hTu, ?_⟩
    have := hw u
    have := hw0 u
    nlinarith

lemma shift_sum (f : ℕ → ℝ) (s N : ℕ) :
    ∑ j ∈ range N, (if s ≤ j then f (j - s) else 0) = ∑ u ∈ range (N - s), f u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs with h
    · rw [show N + 1 - s = (N - s) + 1 by omega, sum_range_succ]
    · rw [show N + 1 - s = N - s by omega, add_zero]

namespace PureInvestment
variable (P : PureInvestment)

/-- Every discounted prefix of a pure investment at any gross rate `H ≥ G` is nonpositive. -/
lemma prefix_le (H : ℝ) (hH : P.G ≤ H) (k : ℕ) : ∑ j ∈ range k, P.b j / H ^ j ≤ 0 := by
  have hH0 : 0 < H := lt_of_lt_of_le P.G_pos hH
  cases k with
  | zero => simp
  | succ t =>
    have e : ∀ j, P.b j / H ^ j = (P.G / H) ^ j * P.v j := by
      intro j; simp only [v, div_pow]
      have := pow_pos P.G_pos j
      field_simp
    simp_rw [e]
    have hq0 : 0 ≤ P.G / H := div_nonneg P.G_pos.le hH0.le
    have hq1 : P.G / H ≤ 1 := (div_le_one hH0).2 hH
    have := wprefix P.v (fun j => (P.G / H) ^ j) P.V_le
      (fun j => by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 _) hq1) t
    have h2 := P.V_le t
    have : 0 ≤ (P.G / H) ^ t := pow_nonneg hq0 _
    nlinarith

/-- Every discounted prefix at a gross rate `L ≤ G` is at most the full discounted sum. -/
lemma prefix_le_total (L : ℝ) (hL0 : 0 < L) (hL : L ≤ P.G) (k : ℕ) :
    ∑ j ∈ range k, P.b j / L ^ j ≤ ∑ j ∈ range (P.d+1), P.b j / L ^ j := by
  by_cases hk : P.d + 1 ≤ k
  · rw [P.range_extend (fun j => P.b j / L ^ j) (fun j hj => by simp [P.b_zero j hj]) k hk]
  · push Not at hk
    have e : ∀ j, P.b j / L ^ j = (P.G / L) ^ j * P.v j := by
      intro j; simp only [v, div_pow]
      have := pow_pos P.G_pos j
      field_simp
    have h1 : 1 ≤ P.G / L := (one_le_div hL0).2 hL
    have := (wsuffix P.v (fun j => (P.G / L) ^ j) P.d P.V_le P.V_final
      (fun j => by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) h1)
      (fun j => pow_nonneg (by linarith) _) (P.d + 1 - k) k (by omega)).2
    have h0 := (wsuffix P.v (fun j => (P.G / L) ^ j) P.d P.V_le P.V_final
      (fun j => by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) h1)
      (fun j => pow_nonneg (by linarith) _) (P.d + 1 - k) k (by omega)).1
    have hw : 0 ≤ (P.G / L) ^ k := pow_nonneg (by linarith) _
    have hsplit := sum_range_add_sum_Ico (fun j => P.b j / L ^ j) (show k ≤ P.d + 1 by omega)
    simp_rw [e] at hsplit ⊢
    nlinarith [mul_nonneg hw h0]

end PureInvestment


/-! ### Global discounted prefixes and suffixes, inequality (1) -/

lemma shifted_div_sum (f : ℕ → ℝ) (D : ℝ) (hD : 0 < D) (s N : ℕ) :
    ∑ j ∈ range N, (if s ≤ j then f (j - s) else 0) / D ^ j
      = (D ^ s)⁻¹ * ∑ u ∈ range (N - s), f u / D ^ u := by
  rw [← shift_sum (fun u => f u / D ^ u), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have : D ^ j = D ^ (j - s) * D ^ s := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [this]
    have := pow_pos hD s
    have := pow_pos hD (j - s)
    field_simp
  · simp

/-- A transaction `a 0, …, a n` decomposed as a sum of time-shifted pure investments. -/
lemma decomp_sum {ι : Type*} (B : Finset ι) (start : ι → ℕ) (P : ι → PureInvestment)
    (n : ℕ) (a : ℕ → ℝ)
    (hdec : ∀ j ≤ n, a j = ∑ i ∈ B, if start i ≤ j then (P i).b (j - start i) else 0)
    (D : ℝ) (hD : 0 < D) (N : ℕ) (hN : N ≤ n + 1) :
    ∑ j ∈ range N, a j / D ^ j
      = ∑ i ∈ B, (D ^ start i)⁻¹ * ∑ u ∈ range (N - start i), (P i).b u / D ^ u := by
  have : ∑ j ∈ range N, a j / D ^ j = ∑ j ∈ range N,
      ∑ i ∈ B, (if start i ≤ j then (P i).b (j - start i) else 0) / D ^ j := by
    refine sum_congr rfl fun j hj => ?_
    rw [hdec j (by simp at hj; omega), sum_div]
  rw [this, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact shifted_div_sum _ D hD _ _

lemma global_prefix {ι : Type*} (B : Finset ι) (start : ι → ℕ) (P : ι → PureInvestment)
    (n : ℕ) (a : ℕ → ℝ)
    (hdec : ∀ j ≤ n, a j = ∑ i ∈ B, if start i ≤ j then (P i).b (j - start i) else 0)
    (H : ℝ) (hH : 0 < H) (hrate : ∀ i ∈ B, (P i).G ≤ H) :
    ∀ t ≤ n, ∑ j ∈ range (t+1), a j / H ^ j ≤ 0 := by
  intro t ht
  rw [decomp_sum B start P n a hdec H hH (t+1) (by omega)]
  refine sum_nonpos fun i hi => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (pow_nonneg hH.le _))
    ((P i).prefix_le H (hrate i hi) _)

lemma global_suffix {ι : Type*} (B : Finset ι) (start : ι → ℕ) (P : ι → PureInvestment)
    (n : ℕ) (a : ℕ → ℝ)
    (hdec : ∀ j ≤ n, a j = ∑ i ∈ B, if start i ≤ j then (P i).b (j - start i) else 0)
    (hfit : ∀ i ∈ B, start i + (P i).d ≤ n)
    (L : ℝ) (hL : 0 < L) (hrate : ∀ i ∈ B, L ≤ (P i).G) :
    ∀ t ≤ n, 0 ≤ ∑ j ∈ Ico t (n+1), a j / L ^ j := by
  intro t ht
  have e := sum_range_add_sum_Ico (fun j => a j / L ^ j) (show t ≤ n + 1 by omega)
  have e2 : ∑ j ∈ Ico t (n+1), a j / L ^ j
      = ∑ j ∈ range (n+1), a j / L ^ j - ∑ j ∈ range t, a j / L ^ j := by linarith
  rw [e2, decomp_sum B start P n a hdec L hL (n+1) le_rfl,
    decomp_sum B start P n a hdec L hL t (by omega), ← sum_sub_distrib]
  refine sum_nonneg fun i hi => ?_
  rw [← mul_sub]
  refine mul_nonneg (inv_nonneg.2 (pow_nonneg hL.le _)) ?_
  have h1 := (P i).range_extend (fun j => (P i).b j / L ^ j)
    (fun j hj => by simp [(P i).b_zero j hj]) (n + 1 - start i) (by have := hfit i hi; omega)
  rw [h1]
  linarith [(P i).prefix_le_total L hL (hrate i hi) (t - start i)]

lemma reflect_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ∀ t ≤ n, ∑ j ∈ range (t+1), f (n - j) = ∑ i ∈ Ico (n - t) (n+1), f i := by
  intro t
  induction t with
  | zero => intro _; simp [Nat.sub_zero]
  | succ t ih =>
    intro ht
    rw [sum_range_succ, ih (by omega),
      sum_eq_sum_Ico_succ_bot (show n - (t+1) < n + 1 by omega),
      show n - (t+1) + 1 = n - t by omega, add_comm]

/-- The suffix half of (1), restated as nonpositive prefixes of the reversed, negated
transaction `b_j = -a_{n-j}` at gross rate `1/L`. -/
lemma reversed_prefix (n : ℕ) (a : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hsuf : ∀ t ≤ n, 0 ≤ ∑ j ∈ Ico t (n+1), a j / L ^ j) :
    ∀ t ≤ n, ∑ j ∈ range (t+1), (-a (n - j)) / L⁻¹ ^ j ≤ 0 := by
  intro t ht
  have e : ∀ j ∈ range (t+1), (-a (n - j)) / L⁻¹ ^ j = -L ^ n * (a (n - j) / L ^ (n - j)) := by
    intro j hj
    have hjn : j ≤ n := by simp at hj; omega
    have : L ^ n = L ^ (n - j) * L ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [this, inv_pow]
    have := pow_pos hL j
    have := pow_pos hL (n - j)
    field_simp
  rw [sum_congr rfl e, ← mul_sum, reflect_range_sum (fun i => a i / L ^ i) n t ht]
  have := hsuf (n - t) (by omega)
  have := pow_pos hL n
  nlinarith

/-! ### The NPV polynomial and its positive roots -/

/-- NPV polynomial in the gross return `β = 1 + u`: `p(β) = ∑_j a_j β^(n-j) = β^n · NPV(u)`. -/
noncomputable def npvPoly (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ range (n+1), Polynomial.C (a j) * Polynomial.X ^ (n - j)

lemma npvPoly_coeff (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (npvPoly n a).coeff k = if k ≤ n then a (n - k) else 0 := by
  simp only [npvPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [sum_eq_single (n - k)]
    · simp [Nat.sub_sub_self hk]
    · intro j hj hne
      simp at hj
      rw [if_neg]; omega
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · refine sum_eq_zero fun j _ => ?_
    rw [if_neg]; omega

lemma Apoly_eq_reflect (n : ℕ) (a : ℕ → ℝ) : Apoly n a = Polynomial.reflect n (npvPoly n a) := by
  ext i
  rw [Polynomial.coeff_reflect, Apoly_coeff, npvPoly_coeff]
  by_cases hi : i ≤ n
  · rw [Polynomial.revAt_le hi, if_pos hi, if_pos (Nat.sub_le n i), Nat.sub_sub_self hi]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), if_neg hi, if_neg hi]

lemma Apoly_reversed (n : ℕ) (a : ℕ → ℝ) : Apoly n (fun j => -a (n - j)) = -npvPoly n a := by
  ext i
  rw [Apoly_coeff, Polynomial.coeff_neg, npvPoly_coeff]
  split_ifs <;> simp

lemma reflect_linfac (β : ℝ) :
    Polynomial.reflect 1 (Polynomial.X - Polynomial.C β) = 1 - Polynomial.C β * Polynomial.X := by
  rw [Polynomial.reflect_sub, Polynomial.reflect_C]
  have : Polynomial.reflect 1 (Polynomial.X : Polynomial ℝ) = 1 := by
    have h := Polynomial.reflect_monomial (R := ℝ) 1 1
    rw [pow_one, Polynomial.revAt_le le_rfl] at h
    simpa using h
  rw [this, pow_one]

lemma reflect_prod (s : Multiset ℝ) :
    Polynomial.reflect (Multiset.card s) (s.map fun β => Polynomial.X - Polynomial.C β).prod
      = (s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons β s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
      Multiset.prod_cons, add_comm, Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_sub_C_le β)
        (by rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]), reflect_linfac, ih]

lemma npvPoly_ne_zero (n : ℕ) (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) : npvPoly n a ≠ 0 := by
  intro h
  have := npvPoly_coeff n a n
  rw [h] at this; simp at this; exact ha0 this.symm

lemma npvPoly_natDegree_le (n : ℕ) (a : ℕ → ℝ) : (npvPoly n a).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [npvPoly_coeff, if_neg (by exact_mod_cast not_le.mpr hj)]

/-- Gross IRRs (with multiplicity) of `a` give the factor `∏ (1 - β z)` of `A(z) = ∑ a_j z^j`. -/
lemma dvd_Apoly (n : ℕ) (a : ℕ → ℝ) (ha0 : a 0 ≠ 0) (s : Multiset ℝ)
    (hdvd : (s.map fun β => Polynomial.X - Polynomial.C β).prod ∣ npvPoly n a) :
    (s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod ∣ Apoly n a := by
  obtain ⟨q, hq⟩ := hdvd
  have hp0 := npvPoly_ne_zero n a ha0
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hp0 hq
  have hP0 : (s.map fun β => Polynomial.X - Polynomial.C β).prod ≠ 0 := by
    rintro h0; rw [h0, zero_mul] at hq; exact hp0 hq
  have hdeg := npvPoly_natDegree_le n a
  rw [hq, Polynomial.natDegree_mul hP0 hq0, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    at hdeg
  rw [Apoly_eq_reflect, hq, show n = Multiset.card s + (n - Multiset.card s) by omega,
    Polynomial.reflect_mul _ _ (by rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card])
      (show q.natDegree ≤ n - Multiset.card s by omega), reflect_prod]
  exact dvd_mul_right _ _

/-- The reciprocal gross IRRs give the factor `∏ (1 - z/β)` of the reversed transaction. -/
lemma dvd_Apoly_reversed (n : ℕ) (a : ℕ → ℝ) (s : Multiset ℝ) (hs : ∀ β ∈ s, 0 < β)
    (hdvd : (s.map fun β => Polynomial.X - Polynomial.C β).prod ∣ npvPoly n a) :
    ((s.map (·⁻¹)).map fun β => 1 - Polynomial.C β * Polynomial.X).prod
      ∣ Apoly n (fun j => -a (n - j)) := by
  rw [Apoly_reversed, dvd_neg]
  refine dvd_trans ?_ hdvd
  have : (s.map fun β => Polynomial.X - Polynomial.C β).prod
      = (s.map fun β => Polynomial.C (-β)).prod *
        ((s.map (·⁻¹)).map fun β => 1 - Polynomial.C β * Polynomial.X).prod := by
    rw [Multiset.map_map, ← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro β hβ
    have hb : β ≠ 0 := (hs β hβ).ne'
    simp only [Function.comp_apply, mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul]
    rw [show -β * β⁻¹ = -1 by field_simp]
    simp; ring
  rw [this]; exact dvd_mul_left _ _

/-- Endpoint signs force at least one positive gross IRR (intermediate value theorem). -/
lemma exists_pos_root (n : ℕ) (a : ℕ → ℝ) (ha0 : a 0 < 0) (han : 0 < a n) (H : ℝ) (hH : 0 < H)
    (hpre : ∑ j ∈ range (n+1), a j / H ^ j ≤ 0) :
    ∃ β, 0 < β ∧ β ∈ (npvPoly n a).roots := by
  have hp0 := npvPoly_ne_zero n a ha0.ne
  have e0 : (npvPoly n a).eval 0 = a n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, npvPoly_coeff]; simp
  have eH : (npvPoly n a).eval H = H ^ n * ∑ j ∈ range (n+1), a j / H ^ j := by
    rw [← balance_eq a H hH n]
    simp [npvPoly, Polynomial.eval_finsetSum]
  have hle : (npvPoly n a).eval H ≤ 0 := by
    rw [eH]; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hH.le _) hpre
  have := intermediate_value_Icc' hH.le (npvPoly n a).continuous.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((npvPoly n a).eval H) ((npvPoly n a).eval 0) by
      constructor <;> linarith)
  obtain ⟨β, ⟨hβ0, _⟩, hβ⟩ := this
  have hβpos : 0 < β := by
    rcases eq_or_lt_of_le hβ0 with h | h
    · subst h; simp only [] at hβ; linarith
    · exact h
  exact ⟨β, hβpos, (Polynomial.mem_roots hp0).2 hβ⟩

/-! ### Cauchy–Schwarz for `(∑ β)(∑ 1/β) ≥ r²` -/

lemma cs_aux (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) (y : ℝ) (hy : 0 < y) :
    2 * (Multiset.card s : ℝ) ≤ s.sum * y⁻¹ + y * (s.map (·⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    have ih := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons] at ih ⊢
    have : 2 ≤ x * y⁻¹ + y * x⁻¹ := by
      have e : x * y⁻¹ + y * x⁻¹ - 2 = (x - y) ^ 2 / (x * y) := by field_simp; ring
      have : 0 ≤ (x - y) ^ 2 / (x * y) := by positivity
      linarith
    push_cast; nlinarith

lemma cs (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    (Multiset.card s : ℝ) ^ 2 ≤ s.sum * (s.map (·⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    have hy := hs y (Multiset.mem_cons_self y s)
    have hs' : ∀ z ∈ s, 0 < z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have ih := ih hs'
    have aux := cs_aux s hs' y hy
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons]
    have : y * y⁻¹ = 1 := by field_simp
    push_cast; nlinarith

/-! ### Main theorem: both questions of Cuthbert (2023), Section 6 -/

/-- Positive gross IRRs `β = 1 + u > 0` of the transaction, listed with algebraic multiplicity. -/
noncomputable def posRoots (n : ℕ) (a : ℕ → ℝ) : Multiset ℝ :=
  (npvPoly n a).roots.filter (0 < ·)

/-- **Cuthbert's bound on the number of IRRs.** Let `a 0, …, a n` be a real transaction with
`a 0 < 0 < a n` that decomposes as a sum of time-shifted pure investments (indexed by `B`,
starting at `start i`, ending by date `n`), whose gross returns all lie in `[L, H]`
(for the Cuthbert partition: `H = 1 + σ₁`, `L = 1 + σ_K`). Let `β₁, …, β_r` be the positive
gross IRRs with multiplicity. Then `1 ≤ r ≤ n` and
`H / L ≥ (n/(n-r+1))² · mean β · mean (1/β) ≥ (n/(n-r+1))²`. -/
theorem irr_count_bound {ι : Type*} (B : Finset ι) (start : ι → ℕ) (P : ι → PureInvestment)
    (n : ℕ) (a : ℕ → ℝ) (ha0 : a 0 < 0) (han : 0 < a n)
    (hdec : ∀ j ≤ n, a j = ∑ i ∈ B, if start i ≤ j then (P i).b (j - start i) else 0)
    (hfit : ∀ i ∈ B, start i + (P i).d ≤ n)
    (H L : ℝ) (hL : 0 < L) (hH : ∀ i ∈ B, (P i).G ≤ H) (hLr : ∀ i ∈ B, L ≤ (P i).G) :
    0 < Multiset.card (posRoots n a) ∧ Multiset.card (posRoots n a) ≤ n ∧
    ((n : ℝ) / ((n : ℝ) - Multiset.card (posRoots n a) + 1)) ^ 2
        * ((posRoots n a).sum / Multiset.card (posRoots n a))
        * (((posRoots n a).map (·⁻¹)).sum / Multiset.card (posRoots n a)) ≤ H / L ∧
    ((n : ℝ) / ((n : ℝ) - Multiset.card (posRoots n a) + 1)) ^ 2 ≤ H / L := by
  set s := posRoots n a with hsdef
  have hBne : B.Nonempty := by
    by_contra hB
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    have := hdec 0 (Nat.zero_le _)
    rw [hB, sum_empty] at this
    linarith
  obtain ⟨i0, hi0⟩ := hBne
  have hH0 : 0 < H := lt_of_lt_of_le (P i0).G_pos (hH i0 hi0)
  have hpre := global_prefix B start P n a hdec H hH0 hH
  have hsuf := global_suffix B start P n a hdec hfit L hL hLr
  have hspos : ∀ β ∈ s, 0 < β := fun β hβ => (Multiset.mem_filter.1 hβ).2
  have hsdvd : (s.map fun β => Polynomial.X - Polynomial.C β).prod ∣ npvPoly n a :=
    dvd_trans (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le _ _)))
      (Polynomial.prod_multiset_X_sub_C_dvd _)
  have hs0 : s ≠ 0 := by
    obtain ⟨β, hβ, hβr⟩ := exists_pos_root n a ha0 han H hH0 (hpre n le_rfl)
    have hm : β ∈ s := Multiset.mem_filter.2 ⟨hβr, hβ⟩
    intro h0
    rw [h0] at hm
    exact Multiset.notMem_zero β hm
  have hr0 : 0 < Multiset.card s := Multiset.card_pos.2 hs0
  obtain ⟨hrn, b1⟩ := root_bound n a H hH0 ha0 hpre s hspos hs0 (dvd_Apoly n a ha0.ne s hsdvd)
  have hs' : ∀ β ∈ s.map (·⁻¹), 0 < β := by
    intro β hβ
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hβ
    exact inv_pos.2 (hspos x hx)
  have hs'0 : s.map (·⁻¹) ≠ 0 := by simpa using hs0
  obtain ⟨-, b2⟩ := root_bound n (fun j => -a (n - j)) L⁻¹ (inv_pos.2 hL)
    (by simp only [Nat.sub_zero]; linarith) (reversed_prefix n a L hL hsuf) (s.map (·⁻¹)) hs'
    hs'0 (dvd_Apoly_reversed n a s hspos hsdvd)
  rw [Multiset.card_map] at b2
  set R : ℝ := (Multiset.card s : ℝ) with hR
  set N : ℝ := (n : ℝ)
  set S := s.sum
  set T := (s.map (·⁻¹)).sum
  have hR1 : 1 ≤ R := by rw [hR]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hr0.ne'
  have hRN : R ≤ N := Nat.cast_le.2 hrn
  have hM : 0 < N - R + 1 := by linarith
  have hS : 0 < S := sum_pos_of s hspos hs0
  have hT : 0 < T := sum_pos_of _ hs' hs'0
  have hcs : R ^ 2 ≤ S * T := cs s hspos
  have hN : 0 < N := by linarith
  have key : (N * S) * (N * T) ≤ ((N - R + 1) * R * H) * ((N - R + 1) * R * L⁻¹) :=
    mul_le_mul b1 b2 (by positivity) (by positivity)
  have first : (N / (N - R + 1)) ^ 2 * (S / R) * (T / R) ≤ H / L := by
    have e1 : (N / (N - R + 1)) ^ 2 * (S / R) * (T / R)
        = ((N * S) * (N * T)) / ((N - R + 1) ^ 2 * R ^ 2) := by
      field_simp
    have e2 : H / L = (((N - R + 1) * R * H) * ((N - R + 1) * R * L⁻¹))
        / ((N - R + 1) ^ 2 * R ^ 2) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right key (by positivity)
  refine ⟨hr0, hrn, first, ?_⟩
  have hge : 1 ≤ (S / R) * (T / R) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  calc (N / (N - R + 1)) ^ 2 = (N / (N - R + 1)) ^ 2 * 1 := by ring
    _ ≤ (N / (N - R + 1)) ^ 2 * ((S / R) * (T / R)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)
    _ = (N / (N - R + 1)) ^ 2 * (S / R) * (T / R) := by ring
    _ ≤ H / L := first

end T

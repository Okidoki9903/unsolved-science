import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Disproof of the Kempe–Shalev Support Conjecture in Lomont's HSP Survey (`ARXP-30032`)

Primary source: Chris Lomont, *The Hidden Subgroup Problem - Review and Open Problems*,
`arXiv:quant-ph/0411037v1` (October 2004), Section 5.4.6 (*Distinguishable Subgroups of $S_n$*,
`HSPAlgorithms.tex`, lines 256–263; originally Conjecture 1 of Kempe & Shalev, SODA 2005 /
`quant-ph/0406046`):

> "The *minimal degree* of a subgroup $H < S_n$ is defined to be the minimal number of points
> moved by a non-identity element of $H$. The *support* of an element is the number of points
> moved. Then the conjecture is:
> **Conjecture.** Every subgroup $H < S_n$ with non-constant minimal degree has at most
> $n^{k/7}$ elements of support $k$."

We **disprove** this conjecture unconditionally in Lean 4 + Mathlib (`v4.36.0`, standard axioms
only, zero `sorry`) across both standard formulations of "non-constant minimal degree":

1. **Sequence / Infinite-Family Formulation (`kempe_shalev_support_conjecture_false_seq` and
   `kempe_shalev_transitive_counterexample_seq`):**
   We construct an explicit sequence `(n_t, H_t, k_t)` (`t ≥ 1`) with strictly increasing degrees
   `n_t → ∞`, proper nontrivial subgroups `H_t < S_{n_t}` (including both elementary abelian
   2-subgroups and **transitive** affine-BCH subgroups `G_t < S_{n_t}` with `G_t ≠ A_{n_t}`),
   minimal degree `minDegree H_t → ∞`, and support sizes `4(t + 1) = k_t ≤ n_t` such that for
   every `t ≥ 1`,
   `(|{g ∈ H_t | |g.support| = k_t}| : ℝ) > (n_t : ℝ) ^ ((k_t : ℝ) / 7)`
   (and in exact integer arithmetic `|{g ∈ H_t | |g.support| = k_t}| ^ 7 > n_t ^ k_t`),
   together with the direct logical negation `not_forall_nonconstant_minDegree_le_n_rpow_k_div_seven`.

2. **All-`n` Family Formulation (`kempe_shalev_support_conjecture_false_all_n`):**
   We construct a total family `n ↦ (H_n, k_n)` defined for **every** `n : ℕ`, with proper
   nontrivial subgroups `⊥ < H_n ∧ H_n < ⊤` of `Equiv.Perm (Fin n)` for all `n ≥ 16384`,
   `Filter.Tendsto (fun n => minDegree (H_n n)) Filter.atTop Filter.atTop` (non-constant,
   diverging minimal degree), and `|{g ∈ H_n | |g.support| = k_n}| > (n : ℝ) ^ ((k_n : ℝ) / 7)`
   for **every** `n ≥ 16384`.
-/

namespace ARXP30032

open scoped BigOperators
open Classical

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Exact Problem Definitions on `S_n = Equiv.Perm (Fin n)` -/

/-- Number of points of `Fin n` moved by a permutation `g ∈ S_n`. -/
noncomputable def permSupportCard {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  g.support.card

/-- Minimal degree of a subgroup `H ≤ S_n`: the minimum number of points moved by a
non-identity element of `H` (`sInf` of `{ |supp(g)| | g ∈ H, g ≠ 1 }`). -/
noncomputable def minDegree {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : ℕ :=
  sInf { d : ℕ | ∃ g ∈ H, g ≠ 1 ∧ g.support.card = d }

/-- The finite set of elements in `H ≤ S_n` of support exactly `k`. -/
noncomputable def supportLayer {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun g => g ∈ H ∧ g.support.card = k)

lemma mem_supportLayer {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {k : ℕ}
    {g : Equiv.Perm (Fin n)} :
    g ∈ supportLayer H k ↔ g ∈ H ∧ g.support.card = k := by
  simp [supportLayer]

lemma le_minDegree_of_forall {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {B : ℕ}
    (hH : ∃ g ∈ H, g ≠ 1)
    (hbound : ∀ g ∈ H, g ≠ 1 → B ≤ g.support.card) :
    B ≤ minDegree H := by
  unfold minDegree
  rcases hH with ⟨g₀, hg₀H, hg₀1⟩
  refine le_csInf ⟨g₀.support.card, g₀, hg₀H, hg₀1, rfl⟩ ?_
  rintro d ⟨g, hgH, hg1, rfl⟩
  exact hbound g hgH hg1

/-! ## Section 2: Extended Binary BCH Code over `GF(2^ℓ)` -/

/-- Finite field `GF(2^ℓ)`. -/
abbrev GF2Pow (ell : ℕ) : Type := GaloisField 2 ell

noncomputable instance instFintypeGF2Pow (ell : ℕ) : Fintype (GF2Pow ell) :=
  Fintype.ofFinite (GF2Pow ell)

lemma card_GF2Pow {ell : ℕ} (hell : ell ≠ 0) : Fintype.card (GF2Pow ell) = 2 ^ ell := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 ell hell

/-- Support of a binary word `c : α → ZMod 2`. -/
noncomputable def wordSupp {α : Type*} [Fintype α] (c : α → ZMod 2) : Finset α :=
  Finset.univ.filter (fun x => c x ≠ 0)

lemma mem_wordSupp {α : Type*} [Fintype α] {c : α → ZMod 2} {x : α} :
    x ∈ wordSupp c ↔ c x ≠ 0 := by
  simp [wordSupp]

lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · contradiction
  · rfl

lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

lemma wordSupp_nonempty_of_ne_zero {α : Type*} [Fintype α] {c : α → ZMod 2} (hc : c ≠ 0) :
    (wordSupp c).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hc
  ext x
  by_contra hx
  have hmem : x ∈ wordSupp c := mem_wordSupp.2 hx
  simp [hemp] at hmem

/-- Parity-and-odd-power syndrome homomorphism on `GF(2^ℓ) → ZMod 2`:
`c ↦ (∑ x, c(x), fun j : Fin t => ∑ x, algebraMap(c(x)) * x^(2j + 1))`. -/
noncomputable def bchSyndrome (ell t : ℕ) :
    (GF2Pow ell → ZMod 2) →+ (ZMod 2 × (Fin t → GF2Pow ell)) :=
  { toFun := fun c =>
      (∑ x : GF2Pow ell, c x,
       fun j : Fin t => ∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c x) * x ^ (2 * j.1 + 1))
    map_zero' := by
      ext
      · simp
      · simp
    map_add' := fun c₁ c₂ => by
      ext
      · simp [Finset.sum_add_distrib]
      · simp [map_add, add_mul, Finset.sum_add_distrib] }

/-- Extended binary BCH code of designed distance `2t + 2` over `GF(2^ℓ)`, as an `AddSubgroup`. -/
noncomputable def bchCode (ell t : ℕ) : AddSubgroup (GF2Pow ell → ZMod 2) :=
  (bchSyndrome ell t).ker

lemma mem_bchCode_iff {ell t : ℕ} {c : GF2Pow ell → ZMod 2} :
    c ∈ bchCode ell t ↔
      (∑ x : GF2Pow ell, c x = 0) ∧
      ∀ j : Fin t,
        ∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c x) * x ^ (2 * j.1 + 1) = 0 := by
  simp [bchCode, bchSyndrome, AddMonoidHom.mem_ker, Prod.ext_iff, funext_iff]

lemma sum_wordSupp_pow_eq {ell : ℕ} (c : GF2Pow ell → ZMod 2) (r : ℕ) :
    (∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c x) * x ^ r) =
      ∑ x ∈ wordSupp c, x ^ r := by
  symm
  calc ∑ x ∈ wordSupp c, x ^ r
      = ∑ x ∈ wordSupp c, algebraMap (ZMod 2) (GF2Pow ell) (c x) * x ^ r := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hc1 : c x = 1 := zmod2_eq_one_of_ne_zero (mem_wordSupp.1 hx)
        rw [hc1, map_one, one_mul]
    _ = ∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c x) * x ^ r := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
        have hc0 : c x = 0 := not_ne_iff.1 (fun hne => hnot (mem_wordSupp.2 hne))
        rw [hc0, map_zero, zero_mul]

lemma even_card_wordSupp_of_mem_bchCode {ell t : ℕ} {c : GF2Pow ell → ZMod 2}
    (hc : c ∈ bchCode ell t) : 2 ∣ (wordSupp c).card := by
  have hpar := (mem_bchCode_iff.1 hc).1
  have hsum : (∑ x : GF2Pow ell, c x) = ((wordSupp c).card : ZMod 2) := by
    calc ∑ x : GF2Pow ell, c x
        = ∑ x ∈ wordSupp c, c x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
          exact not_ne_iff.1 (fun hne => hnot (mem_wordSupp.2 hne))
      _ = ∑ _x ∈ wordSupp c, (1 : ZMod 2) := by
          refine Finset.sum_congr rfl fun x hx => zmod2_eq_one_of_ne_zero (mem_wordSupp.1 hx)
      _ = ((wordSupp c).card : ZMod 2) := by simp
  rw [hsum] at hpar
  exact (ZMod.natCast_eq_zero_iff _ 2).1 hpar

/-- By characteristic-2 Frobenius squaring `(∑ x^m)^2 = ∑ x^(2m)`, every codeword `c ∈ bchCode ell t`
has vanishing power sums `∑_{x ∈ supp(c)} x^r = 0` for **all** `0 ≤ r ≤ 2t`. -/
lemma bchCode_power_sums_zero {ell t : ℕ} {c : GF2Pow ell → ZMod 2}
    (hc : c ∈ bchCode ell t) :
    ∀ r : ℕ, r ≤ 2 * t → ∑ x ∈ wordSupp c, x ^ r = 0 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hdvd : 2 ∣ (wordSupp c).card := even_card_wordSupp_of_mem_bchCode hc
      exact (CharP.cast_eq_zero_iff (GF2Pow ell) 2 (wordSupp c).card).2 hdvd
    · rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
      · -- Even `r = 2 * m` with `1 ≤ m ≤ t`: apply `frobenius (GF2Pow ell) 2`!
        have hm_lt : m < 2 * m := by omega
        have hm_le : m ≤ 2 * t := by omega
        have ihm : ∑ x ∈ wordSupp c, x ^ m = 0 := ih m hm_lt hm_le
        have hfrob := congrArg (frobenius (GF2Pow ell) 2) ihm
        rw [map_zero, map_sum] at hfrob
        simpa only [frobenius_def, ← pow_mul, mul_comm m 2] using hfrob
      · -- Odd `r = 2 * m + 1` with `m < t`: direct from syndrome!
        have hm_lt : m < t := by omega
        have hsyn := (mem_bchCode_iff.1 hc).2 ⟨m, hm_lt⟩
        rw [sum_wordSupp_pow_eq] at hsyn
        exact hsyn

/-- **Minimum-Weight Theorem for Extended Binary BCH:**
Every nonzero codeword `c ∈ bchCode ell t` has Hamming weight at least `2t + 2`. -/
theorem bchCode_min_weight {ell t : ℕ} {c : GF2Pow ell → ZMod 2}
    (hc : c ∈ bchCode ell t) (hne : c ≠ 0) :
    2 * t + 2 ≤ (wordSupp c).card := by
  by_contra hlt
  have hdvd : 2 ∣ (wordSupp c).card := even_card_wordSupp_of_mem_bchCode hc
  have hne_supp : (wordSupp c).Nonempty := wordSupp_nonempty_of_ne_zero hne
  have hpos : 1 ≤ (wordSupp c).card := Finset.card_pos.2 hne_supp
  -- Since `2 ∣ card` and `card < 2*t + 2`, we have `1 ≤ card ≤ 2*t`!
  have hle_2t : (wordSupp c).card ≤ 2 * t := by
    rcases hdvd with ⟨k, hk⟩
    omega
  set d := (wordSupp c).card
  let e : Fin d ≃ wordSupp c := (wordSupp c).equivFin.symm
  let v : Fin d → GF2Pow ell := fun i => (e i).1
  have hv_inj : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  let M : Matrix (Fin d) (Fin d) (GF2Pow ell) := (Matrix.vandermonde v).transpose
  let ones : Fin d → GF2Pow ell := fun _ => 1
  -- `M *ᵥ ones = 0` from `bchCode_power_sums_zero`
  have hM_ones : M.mulVec ones = 0 := by
    ext r
    simp only [M, ones, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply, mul_one, Pi.zero_apply]
    have hsum_eq : (∑ i : Fin d, v i ^ r.1) = ∑ x ∈ wordSupp c, x ^ r.1 := by
      dsimp only [v]
      rw [Equiv.sum_comp e (fun x : wordSupp c => (x : GF2Pow ell) ^ r.1)]
      exact Finset.sum_attach (wordSupp c) (fun x => x ^ r.1)
    rw [hsum_eq]
    exact bchCode_power_sums_zero hc r.1 (by omega)
  -- Yet `M.det ≠ 0` by `Matrix.det_vandermonde` and injectivity of `v`!
  have hdet_ne : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have hij_lt : i < j := (Finset.mem_Ioi.1 hj)
    exact sub_ne_zero.2 (hv_inj.ne (ne_of_gt hij_lt))
  -- Multiply by `M.adjugate`: `(M.det • 1) *ᵥ ones = 0`, contradiction at index `⟨0, hpos⟩`!
  have hadj : (M.adjugate * M).mulVec ones = 0 := by
    rw [← Matrix.mulVec_mulVec, hM_ones, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at hadj
  have hzero := congrFun hadj ⟨0, hpos⟩
  simp [Matrix.mulVec, dotProduct, ones, Matrix.one_apply] at hzero
  exact hdet_ne hzero

/-! ## Section 3: Lower Bound on Weight-`(2t + 2)` Codewords via Fiber Cauchy–Schwarz -/

/-- Elementary Cauchy–Schwarz inequality on finite sums of natural numbers:
`(∑ y ∈ Y, f y)^2 ≤ Y.card * ∑ y ∈ Y, (f y)^2`. -/
lemma nat_sq_sum_le_card_mul_sum_sq {β : Type*} (Y : Finset β) (f : β → ℕ) :
    (∑ y ∈ Y, f y) ^ 2 ≤ Y.card * ∑ y ∈ Y, (f y) ^ 2 := by
  suffices hZ : ((∑ y ∈ Y, (f y : ℤ)) ^ 2 : ℤ) ≤ (Y.card : ℤ) * ∑ y ∈ Y, (f y : ℤ) ^ 2 by
    exact_mod_cast hZ
  have hnonneg : (0 : ℤ) ≤ ∑ y₁ ∈ Y, ∑ y₂ ∈ Y, ((f y₁ : ℤ) - (f y₂ : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ y₁ ∈ Y, ∑ y₂ ∈ Y, ((f y₁ : ℤ) - (f y₂ : ℤ)) ^ 2) =
        2 * ((Y.card : ℤ) * ∑ y ∈ Y, (f y : ℤ) ^ 2 - (∑ y ∈ Y, (f y : ℤ)) ^ 2) := by
    have h1 : ∀ y₁ ∈ Y,
        (∑ y₂ ∈ Y, ((f y₁ : ℤ) - (f y₂ : ℤ)) ^ 2) =
          (Y.card : ℤ) * (f y₁ : ℤ) ^ 2 - 2 * (f y₁ : ℤ) * (∑ y₂ ∈ Y, (f y₂ : ℤ)) +
            ∑ y₂ ∈ Y, (f y₂ : ℤ) ^ 2 := by
      intro y₁ _
      trans (∑ y₂ ∈ Y, ((f y₁ : ℤ) ^ 2 - 2 * (f y₁ : ℤ) * (f y₂ : ℤ) + (f y₂ : ℤ) ^ 2))
      · refine Finset.sum_congr rfl fun y₂ _ => by ring
      · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            ← Finset.mul_sum, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ Y, 2 * (f x : ℤ) * ∑ y₂ ∈ Y, (f y₂ : ℤ)) =
        2 * (∑ y ∈ Y, (f y : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul]
      trans ((2 * ∑ x ∈ Y, (f x : ℤ)) * ∑ y₂ ∈ Y, (f y₂ : ℤ))
      · congr 1
        rw [Finset.mul_sum]
      · ring
    rw [hmid]
    ring
  linarith

/-- Indicator vector `indVec A : α → ZMod 2` of a subset `A : Finset α`. -/
noncomputable def indVec {α : Type*} (A : Finset α) : α → ZMod 2 :=
  fun x => if x ∈ A then 1 else 0

lemma wordSupp_indVec_add {α : Type*} [Fintype α] (A B : Finset α) :
    wordSupp (indVec A + indVec B) = symmDiff A B := by
  ext x
  simp only [mem_wordSupp, Pi.add_apply, indVec, Finset.mem_symmDiff]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]; decide

/-- Exact weight-`(2t + 2)` slice of `bchCode ell t`. -/
noncomputable def bchWeightSlice (ell t : ℕ) : Finset (GF2Pow ell → ZMod 2) :=
  Finset.univ.filter (fun c => c ∈ bchCode ell t ∧ (wordSupp c).card = 2 * t + 2)

/-- **Cauchy–Schwarz Counting Theorem for Weight-`(2t + 2)` BCH Codewords:**
`choose(2t + 2, t + 1) * 2^(ell * t) * |C_{2t+2}| + 2^(ell * t) * choose(2^ell, t + 1) ≥ choose(2^ell, t + 1)^2`. -/
theorem bchWeightSlice_card_bound {ell t : ℕ} (hell : ell ≠ 0) :
    Nat.choose (2 * t + 2) (t + 1) * (2 ^ (ell * t)) * (bchWeightSlice ell t).card +
      (2 ^ (ell * t)) * Nat.choose (2 ^ ell) (t + 1) ≥
        Nat.choose (2 ^ ell) (t + 1) ^ 2 := by
  let P : Finset (Finset (GF2Pow ell)) := (Finset.univ : Finset (GF2Pow ell)).powersetCard (t + 1)
  have hP_card : P.card = Nat.choose (2 ^ ell) (t + 1) := by
    simp [P, Finset.card_powersetCard, card_GF2Pow hell]
  let syn : Finset (GF2Pow ell) → (Fin t → GF2Pow ell) :=
    fun A j => ∑ x ∈ A, x ^ (2 * j.1 + 1)
  let Y : Finset (Fin t → GF2Pow ell) := Finset.univ
  have hY_card : Y.card = 2 ^ (ell * t) := by
    simp only [Y, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, card_GF2Pow hell, ← pow_mul]
  let f : (Fin t → GF2Pow ell) → ℕ := fun y => (P.filter (fun A => syn A = y)).card
  -- Sum of fibers is `P.card`
  have hsum_f : ∑ y ∈ Y, f y = P.card := by
    dsimp only [f, Y]
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.2 fun A h1 h2 => hne ?_
      rw [← (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
  -- Sum of squared fibers counts all colliding pairs `(A, B) ∈ P ×ˢ P` with `syn A = syn B`
  let allPairs := (P ×ˢ P).filter (fun p => syn p.1 = syn p.2)
  have hsum_f_sq : ∑ y ∈ Y, (f y) ^ 2 = allPairs.card := by
    have hsq : ∀ y ∈ Y, (f y) ^ 2 = ((P.filter (fun A => syn A = y)) ×ˢ
        (P.filter (fun B => syn B = y))).card := by
      intro y _
      rw [Finset.card_product, sq]
    rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
    · congr 1
      ext ⟨A, B⟩
      simp only [Finset.mem_biUnion, Y, Finset.mem_univ, Finset.mem_product,
        Finset.mem_filter, true_and, allPairs]
      constructor
      · rintro ⟨y, ⟨hAP, rfl⟩, ⟨hBP, hBy⟩⟩
        exact ⟨⟨hAP, hBP⟩, hBy.symm⟩
      · rintro ⟨⟨hAP, hBP⟩, hAB⟩
        exact ⟨syn A, ⟨hAP, rfl⟩, ⟨hBP, hAB.symm⟩⟩
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.2 fun ⟨A, B⟩ h1 h2 => hne ?_
      have hy1 := (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).2
      have hy2 := (Finset.mem_filter.1 (Finset.mem_product.1 h2).1).2
      exact hy1.symm.trans hy2
  -- Split `allPairs` into off-diagonal `Q` (`A ≠ B`) and diagonal (`A = B`, card `P.card`)
  let Q := (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ syn p.1 = syn p.2)
  let D := (P ×ˢ P).filter (fun p => p.1 = p.2 ∧ syn p.1 = syn p.2)
  have hall_eq : allPairs = Q ∪ D := by
    ext p
    simp only [allPairs, Q, D, Finset.mem_filter, Finset.mem_union]
    tauto
  have hQD_disj : Disjoint Q D := by
    refine Finset.disjoint_left.2 fun p hQ hD => ?_
    exact (Finset.mem_filter.1 hQ).2.1 (Finset.mem_filter.1 hD).2.1
  have hD_card : D.card = P.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.1 hp₁).2.1
      have h2 := (Finset.mem_filter.1 hp₂).2.1
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro A hA
      exact ⟨(A, A), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hA, hA⟩, rfl, rfl⟩, rfl⟩
  have hCS : P.card ^ 2 ≤ Y.card * (Q.card + P.card) := by
    calc P.card ^ 2
        = (∑ y ∈ Y, f y) ^ 2 := by rw [hsum_f]
      _ ≤ Y.card * ∑ y ∈ Y, (f y) ^ 2 := nat_sq_sum_le_card_mul_sum_sq Y f
      _ = Y.card * (Q.card + P.card) := by
          rw [hsum_f_sq, hall_eq, Finset.card_union_of_disjoint hQD_disj, hD_card]
  -- Now show every `(A, B) ∈ Q` maps via `indVec A + indVec B` into `bchWeightSlice ell t`,
  -- with fibers of size `≤ choose(2t + 2, t + 1)`!
  let addPair : Finset (GF2Pow ell) × Finset (GF2Pow ell) → (GF2Pow ell → ZMod 2) :=
    fun p => indVec p.1 + indVec p.2
  have hmap_mem : ∀ p ∈ Q, addPair p ∈ bchWeightSlice ell t ∧ p.1 ⊆ wordSupp (addPair p) := by
    intro ⟨A, B⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpP, hneAB, hsynAB⟩
    rcases Finset.mem_product.1 hpP with ⟨hAP, hBP⟩
    have hA_card : A.card = t + 1 := (Finset.mem_powersetCard.1 hAP).2
    have hB_card : B.card = t + 1 := (Finset.mem_powersetCard.1 hBP).2
    -- Show `indVec A + indVec B ∈ bchCode ell t`
    have hmem_code : indVec A + indVec B ∈ bchCode ell t := by
      rw [mem_bchCode_iff]
      constructor
      · have hsum_ind : ∀ S : Finset (GF2Pow ell), (∑ x : GF2Pow ell, indVec S x) = (S.card : ZMod 2) := by
          intro S
          simp [indVec]
        rw [Pi.add_def, Finset.sum_add_distrib, hsum_ind A, hsum_ind B, hA_card, hB_card]
        have h2 : (((t + 1 : ℕ) : ZMod 2) + ((t + 1 : ℕ) : ZMod 2)) =
            ((2 * (t + 1) : ℕ) : ZMod 2) := by push_cast; ring
        rw [h2]
        exact (ZMod.natCast_eq_zero_iff _ 2).2 ⟨t + 1, rfl⟩
      · intro j
        have hsum_syn : ∀ S : Finset (GF2Pow ell),
            (∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (indVec S x) * x ^ (2 * j.1 + 1)) =
              syn S j := by
          intro S
          have hrew : ∀ x : GF2Pow ell,
              algebraMap (ZMod 2) (GF2Pow ell) (indVec S x) * x ^ (2 * j.1 + 1) =
                if x ∈ S then x ^ (2 * j.1 + 1) else 0 := by
            intro x
            by_cases hx : x ∈ S <;> simp [indVec, hx]
          simp_rw [hrew]
          rw [← Finset.sum_filter]
          congr 1
          ext x; simp
        have hlin :
            (∑ x : GF2Pow ell,
              algebraMap (ZMod 2) (GF2Pow ell) ((indVec A + indVec B) x) * x ^ (2 * j.1 + 1)) =
              syn A j + syn B j := by
          simp_rw [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hsum_syn A, hsum_syn B]
        rw [hlin, hsynAB]
        have hchar2 : syn B j + syn B j = (2 : ℕ) • syn B j := (two_nsmul _).symm
        rw [hchar2, nsmul_eq_mul]
        have h2zero : ((2 : ℕ) : GF2Pow ell) = 0 :=
          (CharP.cast_eq_zero_iff (GF2Pow ell) 2 2).2 (dvd_refl 2)
        rw [h2zero, zero_mul]
    -- Show `indVec A + indVec B ≠ 0` since `A ≠ B`
    have hne_code : indVec A + indVec B ≠ 0 := by
      intro hzero
      apply hneAB
      ext x
      have hx0 := congrFun hzero x
      simp only [Pi.add_apply, Pi.zero_apply, indVec] at hx0
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB] at hx0 ⊢
    have hmin_wt : 2 * t + 2 ≤ (wordSupp (indVec A + indVec B)).card :=
      bchCode_min_weight hmem_code hne_code
    have hsupp_eq : wordSupp (indVec A + indVec B) = symmDiff A B := wordSupp_indVec_add A B
    have hsub_union : symmDiff A B ⊆ A ∪ B := Finset.symmDiff_subset_union
    have hcard_le_union : (symmDiff A B).card ≤ (A ∪ B).card := Finset.card_le_card hsub_union
    have hunion_le : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
    have hwt_eq : (wordSupp (indVec A + indVec B)).card = 2 * t + 2 := by
      rw [hsupp_eq] at hmin_wt ⊢
      omega
    -- Moreover `(symmDiff A B).card = (A ∪ B).card = 2*t + 2` implies `symmDiff A B = A ∪ B`,
    -- hence `A ⊆ wordSupp (indVec A + indVec B)`!
    have hsymm_eq_union : symmDiff A B = A ∪ B :=
      Finset.eq_of_subset_of_card_le hsub_union (by rw [← hsupp_eq]; omega)
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem_code, hwt_eq⟩, ?_⟩
    rw [hsupp_eq, hsymm_eq_union]
    exact Finset.subset_union_left
  -- Bound `Q.card ≤ ∑ c ∈ bchWeightSlice ell t, choose(2t + 2, t + 1)`
  have hQ_bound : Q.card ≤ Nat.choose (2 * t + 2) (t + 1) * (bchWeightSlice ell t).card := by
    have hpart : Q.card = ∑ c ∈ bchWeightSlice ell t, (Q.filter (fun p => addPair p = c)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨addPair p, (hmap_mem p hp).1, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.2 fun p h1 h2 =>
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    calc ∑ c ∈ bchWeightSlice ell t, (Q.filter (fun p => addPair p = c)).card
        ≤ ∑ _c ∈ bchWeightSlice ell t, Nat.choose (2 * t + 2) (t + 1) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc_card : (wordSupp c).card = 2 * t + 2 := (Finset.mem_filter.1 hc).2.2
          rw [← hc_card, ← Finset.card_powersetCard]
          refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.1 hp with ⟨hpQ, rfl⟩
            have hAP := (Finset.mem_product.1 (Finset.mem_filter.1 hpQ).1).1
            exact Finset.mem_powersetCard.2 ⟨(hmap_mem p hpQ).2, (Finset.mem_powersetCard.1 hAP).2⟩
          · intro p₁ hp₁ p₂ hp₂ heq1
            rcases Finset.mem_filter.1 hp₁ with ⟨_, hc1⟩
            rcases Finset.mem_filter.1 hp₂ with ⟨_, hc2⟩
            refine Prod.ext heq1 ?_
            -- `indVec p₁.1 + indVec p₁.2 = indVec p₂.1 + indVec p₂.2` and `p₁.1 = p₂.1` => `p₁.2 = p₂.2`!
            have hadd_eq : indVec p₁.1 + indVec p₁.2 = indVec p₂.1 + indVec p₂.2 := hc1.trans hc2.symm
            dsimp only at heq1
            rw [heq1] at hadd_eq
            have hind_eq : indVec p₁.2 = indVec p₂.2 := add_left_cancel hadd_eq
            ext x
            have hx := congrFun hind_eq x
            by_cases h1 : x ∈ p₁.2 <;> by_cases h2 : x ∈ p₂.2 <;> simp [indVec, h1, h2] at hx ⊢
      _ = Nat.choose (2 * t + 2) (t + 1) * (bchWeightSlice ell t).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Combine `hCS` and `hQ_bound`!
  rw [hP_card, hY_card] at hCS
  calc Nat.choose (2 ^ ell) (t + 1) ^ 2
      ≤ 2 ^ (ell * t) * (Q.card + Nat.choose (2 ^ ell) (t + 1)) := hCS
    _ = 2 ^ (ell * t) * Q.card + 2 ^ (ell * t) * Nat.choose (2 ^ ell) (t + 1) := by ring
    _ ≤ 2 ^ (ell * t) * (Nat.choose (2 * t + 2) (t + 1) * (bchWeightSlice ell t).card) +
          2 ^ (ell * t) * Nat.choose (2 ^ ell) (t + 1) := by
        gcongr
    _ = Nat.choose (2 * t + 2) (t + 1) * 2 ^ (ell * t) * (bchWeightSlice ell t).card +
          2 ^ (ell * t) * Nat.choose (2 ^ ell) (t + 1) := by ring

/-! ## Section 4: Binomial & Power-of-2 Lower Bound on `|C_{2t+2}|` -/

lemma pow_le_two_mul_pow_mul_choose (m s : ℕ) (hms : 2 * s ≤ m) :
    m ^ s ≤ (2 * s) ^ s * Nat.choose m s := by
  -- Use `s ! * choose m s = descFactorial m s = ∏ i ∈ range s, (m - i)`
  have h1 : m ^ s ≤ 2 ^ s * m.descFactorial s := by
    rw [Nat.descFactorial_eq_prod_range]
    have hprod : (2 ^ s * ∏ i ∈ Finset.range s, (m - i)) = ∏ i ∈ Finset.range s, (2 * (m - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod]
    calc m ^ s
        = ∏ _i ∈ Finset.range s, m := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range s, (2 * (m - i)) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hi_lt : i < s := Finset.mem_range.1 hi
          omega
  have h2 : s.factorial ≤ s ^ s := Nat.factorial_le_pow s
  calc m ^ s
      ≤ 2 ^ s * m.descFactorial s := h1
    _ = 2 ^ s * (s.factorial * Nat.choose m s) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2 ^ s * (s ^ s * Nat.choose m s) := by gcongr
    _ = (2 * s) ^ s * Nat.choose m s := by rw [mul_pow]; ring

lemma nat_le_two_pow_self (k : ℕ) : k ≤ 2 ^ k :=
  Nat.lt_pow_self (by norm_num : 1 < 2) |>.le

lemma choose_central_le_two_pow (s : ℕ) : Nat.choose (2 * s) s ≤ 2 ^ (2 * s) := by
  have hmem : s ∈ Finset.range (2 * s + 1) := Finset.mem_range.2 (by omega)
  calc Nat.choose (2 * s) s
      ≤ ∑ k ∈ Finset.range (2 * s + 1), Nat.choose (2 * s) k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ = 2 ^ (2 * s) := Nat.sum_range_choose (2 * s)

/-- Explicit 7th-power inequality on `bchWeightSlice ell t`:
Whenever `t ≥ 1`, `ell ≥ t^2 + 8*t + 4`, and `n < 2^(ell + 2)`, we have
`n ^ (4t + 4) < (bchWeightSlice ell t).card ^ 7`. -/
theorem bchWeightSlice_pow_seven_gt {ell t n : ℕ}
    (ht : 1 ≤ t) (hell : t ^ 2 + 8 * t + 4 ≤ ell) (hn_lt : n < 2 ^ (ell + 2)) :
    n ^ (4 * t + 4) < (bchWeightSlice ell t).card ^ 7 := by
  have hell_ne : ell ≠ 0 := by omega
  -- Step 1: Show `2 * (t + 1) ≤ 2 ^ ell`
  have h2s_le_m : 2 * (t + 1) ≤ 2 ^ ell := by
    have hlin : 2 * (t + 1) ≤ ell := by nlinarith
    exact le_trans hlin (nat_le_two_pow_self ell)
  -- Step 2: Lower bound `B := choose(2^ell, t + 1) ≥ 2 ^ ((ell - t - 2) * (t + 1))`
  set B := Nat.choose (2 ^ ell) (t + 1)
  have h2s_le_pow : 2 * (t + 1) ≤ 2 ^ (t + 2) := by
    have h1 : t + 1 ≤ 2 ^ (t + 1) := nat_le_two_pow_self (t + 1)
    calc 2 * (t + 1) ≤ 2 * 2 ^ (t + 1) := by omega
      _ = 2 ^ (t + 2) := by ring
  have hB_mul : (2 ^ ell) ^ (t + 1) ≤ (2 ^ (t + 2)) ^ (t + 1) * B := by
    calc (2 ^ ell) ^ (t + 1)
        ≤ (2 * (t + 1)) ^ (t + 1) * B := pow_le_two_mul_pow_mul_choose (2 ^ ell) (t + 1) h2s_le_m
      _ ≤ (2 ^ (t + 2)) ^ (t + 1) * B := by gcongr
  have hB_low : 2 ^ ((ell - t - 2) * (t + 1)) ≤ B := by
    have hexp_split : ell * (t + 1) = (t + 2) * (t + 1) + (ell - t - 2) * (t + 1) := by
      have hsub : (t + 2) + (ell - t - 2) = ell := by omega
      calc ell * (t + 1) = ((t + 2) + (ell - t - 2)) * (t + 1) := by rw [hsub]
        _ = (t + 2) * (t + 1) + (ell - t - 2) * (t + 1) := add_mul _ _ _
    have hpow_eq : (2 ^ ell) ^ (t + 1) = (2 ^ (t + 2)) ^ (t + 1) * 2 ^ ((ell - t - 2) * (t + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, hexp_split]
    rw [hpow_eq] at hB_mul
    exact Nat.le_of_mul_le_mul_left hB_mul (by positivity)
  -- Step 3: Show `2 * 2 ^ (ell * t) ≤ B`
  have hexp_gap : ell * t + 1 ≤ (ell - t - 2) * (t + 1) := by
    have hsub : ell - t - 2 ≥ t ^ 2 + 7 * t + 2 := by omega
    have h1 : (ell - t - 2) * (t + 1) = (ell - t - 2) * t + (ell - t - 2) := by ring
    have h2 : ell * t = (ell - t - 2) * t + (t + 2) * t := by
      have hs : (ell - t - 2) + (t + 2) = ell := by omega
      calc ell * t = ((ell - t - 2) + (t + 2)) * t := by rw [hs]
        _ = (ell - t - 2) * t + (t + 2) * t := add_mul _ _ _
    nlinarith
  have hB_ge_2Y : 2 * 2 ^ (ell * t) ≤ B := by
    calc 2 * 2 ^ (ell * t)
        = 2 ^ (ell * t + 1) := by ring
      _ ≤ 2 ^ ((ell - t - 2) * (t + 1)) := Nat.pow_le_pow_right (by norm_num) hexp_gap
      _ ≤ B := hB_low
  -- Step 4: Deduce `2 ^ (ell*(t + 2) - 2*t^2 - 8*t - 7) ≤ (bchWeightSlice ell t).card`
  have hslice_main := bchWeightSlice_card_bound (t := t) hell_ne
  -- Note `B ^ 2 ≥ B * (2 ^ (ell * t)) + (B / 2?)`: even simpler, `2 * B ^ 2 ≥ B ^ 2 + 2 * 2^(ell*t) * B`,
  -- so `2 * choose(2t+2, t+1) * 2^(ell*t) * card ≥ B ^ 2`!
  have h2_slice : B ^ 2 ≤ 2 * Nat.choose (2 * t + 2) (t + 1) * 2 ^ (ell * t) * (bchWeightSlice ell t).card := by
    have hquad : B ^ 2 + 2 * (2 ^ (ell * t) * B) ≤ 2 * B ^ 2 := by nlinarith
    have hmul2 : 2 * B ^ 2 ≤ 2 * (Nat.choose (2 * t + 2) (t + 1) * 2 ^ (ell * t) * (bchWeightSlice ell t).card +
        2 ^ (ell * t) * B) := Nat.mul_le_mul_left 2 hslice_main
    linarith
  have hcent : Nat.choose (2 * t + 2) (t + 1) ≤ 2 ^ (2 * t + 2) := by
    have heq : 2 * t + 2 = 2 * (t + 1) := by ring
    rw [heq]
    exact choose_central_le_two_pow (t + 1)
  have h2_pow_slice : B ^ 2 ≤ 2 ^ (2 * t + 3 + ell * t) * (bchWeightSlice ell t).card := by
    calc B ^ 2
        ≤ 2 * Nat.choose (2 * t + 2) (t + 1) * 2 ^ (ell * t) * (bchWeightSlice ell t).card := h2_slice
      _ ≤ 2 * 2 ^ (2 * t + 2) * 2 ^ (ell * t) * (bchWeightSlice ell t).card := by gcongr
      _ = 2 ^ (2 * t + 3 + ell * t) * (bchWeightSlice ell t).card := by
          have : 2 * 2 ^ (2 * t + 2) * 2 ^ (ell * t) = 2 ^ (2 * t + 3 + ell * t) := by
            rw [← pow_succ', ← pow_add]
          rw [this]
  let E : ℕ := 2 * ((ell - t - 2) * (t + 1)) - (2 * t + 3 + ell * t)
  have hE_split : (2 * t + 3 + ell * t) + E = 2 * ((ell - t - 2) * (t + 1)) := by
    dsimp only [E]
    have h1 : (ell - t - 2) * (t + 1) ≥ ell * t + 5 * t + 2 := by
      have hs : (ell - t - 2) + (t + 2) = ell := by omega
      have hprod : ell * (t + 1) = (ell - t - 2) * (t + 1) + (t + 2) * (t + 1) := by
        calc ell * (t + 1) = ((ell - t - 2) + (t + 2)) * (t + 1) := by rw [hs]
          _ = (ell - t - 2) * (t + 1) + (t + 2) * (t + 1) := add_mul _ _ _
      nlinarith
    omega
  have hcard_ge_pow : 2 ^ E ≤ (bchWeightSlice ell t).card := by
    have hB2_low : 2 ^ (2 * ((ell - t - 2) * (t + 1))) ≤ B ^ 2 := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hB_low 2
    have hcomb := le_trans hB2_low h2_pow_slice
    rw [← hE_split, pow_add] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
  -- Step 5: Compare `7 * E` against `(ell + 2) * (4 * t + 4)`!
  have h7E_gt : (ell + 2) * (4 * t + 4) < 7 * E := by
    have hs : (ell - t - 2) + (t + 2) = ell := by omega
    have hprod : ell * (t + 1) = (ell - t - 2) * (t + 1) + (t + 2) * (t + 1) := by
      calc ell * (t + 1) = ((ell - t - 2) + (t + 2)) * (t + 1) := by rw [hs]
        _ = (ell - t - 2) * (t + 1) + (t + 2) * (t + 1) := add_mul _ _ _
    nlinarith
  calc n ^ (4 * t + 4)
      < (2 ^ (ell + 2)) ^ (4 * t + 4) := Nat.pow_lt_pow_left hn_lt (by omega)
    _ = 2 ^ ((ell + 2) * (4 * t + 4)) := (pow_mul 2 (ell + 2) (4 * t + 4)).symm
    _ < 2 ^ (7 * E) := Nat.pow_lt_pow_right (by norm_num) h7E_gt
    _ = (2 ^ E) ^ 7 := by rw [pow_mul']
    _ ≤ (bchWeightSlice ell t).card ^ 7 := Nat.pow_le_pow_left hcard_ge_pow 7

/-! ## Section 5: Disjoint-Transposition & Transitive Affine-BCH Embeddings into `S_n` -/

/-- Computable boolean test `z ≠ 0` on `ZMod 2` (avoiding `Classical.propDecidable`). -/
def zmod2ToBool (z : ZMod 2) : Bool := z.val != 0

@[simp] lemma zmod2ToBool_zero : zmod2ToBool 0 = false := rfl
@[simp] lemma zmod2ToBool_one : zmod2ToBool 1 = true := rfl

/-- Toggle `(x, b) ↦ (x, xor b (zmod2ToBool (c x)))` induced by `c : α → ZMod 2`. -/
def wordToPerm {α : Type*} (c : α → ZMod 2) : Equiv.Perm (α × Bool) where
  toFun p := (p.1, xor p.2 (zmod2ToBool (c p.1)))
  invFun p := (p.1, xor p.2 (zmod2ToBool (c p.1)))
  left_inv p := by
    rcases p with ⟨x, b⟩
    dsimp only
    cases b <;> cases zmod2ToBool (c x) <;> rfl
  right_inv p := by
    rcases p with ⟨x, b⟩
    dsimp only
    cases b <;> cases zmod2ToBool (c x) <;> rfl

lemma wordToPerm_zero {α : Type*} : wordToPerm (0 : α → ZMod 2) = 1 := by
  ext ⟨x, b⟩ <;> simp [wordToPerm]

lemma xor_zmod2_add (b : Bool) (z₁ z₂ : ZMod 2) :
    xor b (zmod2ToBool (z₁ + z₂)) = xor (xor b (zmod2ToBool z₂)) (zmod2ToBool z₁) := by
  fin_cases z₁ <;> fin_cases z₂ <;> cases b <;> decide

lemma zmod2_eq_of_toBool_eq (z₁ z₂ : ZMod 2)
    (h : zmod2ToBool z₁ = zmod2ToBool z₂) : z₁ = z₂ := by
  fin_cases z₁ <;> fin_cases z₂
  · rfl
  · cases h
  · cases h
  · rfl

lemma wordToPerm_add {α : Type*} (c₁ c₂ : α → ZMod 2) :
    wordToPerm (c₁ + c₂) = wordToPerm c₁ * wordToPerm c₂ := by
  ext ⟨x, b⟩
  · rfl
  · dsimp only [wordToPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, Pi.add_apply]
    exact xor_zmod2_add b (c₁ x) (c₂ x)

lemma wordToPerm_injective {α : Type*} :
    Function.Injective (wordToPerm (α := α)) := by
  intro c₁ c₂ heq
  ext x
  have hx := Prod.ext_iff.1 (Equiv.Perm.ext_iff.1 heq (x, false)) |>.2
  dsimp only [wordToPerm, Equiv.coe_fn_mk] at hx
  exact zmod2_eq_of_toBool_eq (c₁ x) (c₂ x) (by simpa using hx)

/-- Exact support doubling: `|(wordToPerm c).support| = 2 * |wordSupp c|`. -/
lemma support_wordToPerm_card {α : Type*} [Fintype α] [DecidableEq α] (c : α → ZMod 2) :
    (wordToPerm c).support.card = 2 * (wordSupp c).card := by
  have hsupp : (wordToPerm c).support = (wordSupp c) ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨x, b⟩
    simp only [Equiv.Perm.mem_support, ne_eq, Prod.ext_iff, wordToPerm, Equiv.coe_fn_mk,
      true_and, Finset.mem_product, mem_wordSupp, Finset.mem_univ, and_true]
    by_cases hc : c x = 0
    · cases b <;> simp [hc]
    · have hc1 : c x = 1 := zmod2_eq_one_of_ne_zero hc
      cases b <;> simp [hc, hc1]
  rw [hsupp, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Group isomorphism `Equiv.Perm α ≃* Equiv.Perm β` induced by `e : α ≃ β`. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { Equiv.permCongr e with
    map_mul' := fun g₁ g₂ => by
      ext y
      simp [Equiv.permCongr_apply] }

@[simp]
lemma permCongrMulEquiv_apply {α β : Type*} (e : α ≃ β) (g : Equiv.Perm α) (y : β) :
    permCongrMulEquiv e g y = e (g (e.symm y)) :=
  Equiv.permCongr_apply e g y

/-- Support size is preserved under `permCongrMulEquiv e`. -/
lemma support_permCongrMulEquiv_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (g : Equiv.Perm α) :
    (permCongrMulEquiv e g).support.card = g.support.card := by
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [Equiv.Perm.mem_support] at hy ⊢
    intro hfix
    apply hy
    simp [permCongrMulEquiv_apply, hfix]
  · intro y₁ _ y₂ _ heq
    exact e.symm.injective heq
  · intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [Equiv.Perm.mem_support] at hx ⊢
    intro hfix
    apply hx
    exact e.injective (by simpa [permCongrMulEquiv_apply] using hfix)

/-- Canonical extension of `Equiv.Perm (Fin m)` to `Equiv.Perm (Fin n)` (`m ≤ n`), fixing `[m, n)`. -/
def extendFinPerm {m n : ℕ} (hmn : m ≤ n) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin n) where
  toFun g :=
    { toFun := fun i => if hi : i.1 < m then ⟨(g ⟨i.1, hi⟩).1, lt_of_lt_of_le (g ⟨i.1, hi⟩).2 hmn⟩ else i
      invFun := fun i => if hi : i.1 < m then ⟨(g.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (g.symm ⟨i.1, hi⟩).2 hmn⟩ else i
      left_inv := fun i => by
        by_cases hi : i.1 < m
        · have hi' : (g ⟨i.1, hi⟩).1 < m := (g ⟨i.1, hi⟩).2
          simp [hi, hi']
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i.1 < m
        · have hi' : (g.symm ⟨i.1, hi⟩).1 < m := (g.symm ⟨i.1, hi⟩).2
          simp [hi, hi']
        · simp [hi] }
  map_one' := by
    ext i
    change (if hi : i.1 < m then (⟨i.1, lt_of_lt_of_le hi hmn⟩ : Fin n) else i).1 = i.1
    split_ifs <;> rfl
  map_mul' g₁ g₂ := by
    ext i
    by_cases hi : i.1 < m
    · have hi2 : (g₂ ⟨i.1, hi⟩).1 < m := (g₂ ⟨i.1, hi⟩).2
      simp [hi, hi2]
    · simp [hi]

lemma extendFinPerm_refl {n : ℕ} (g : Equiv.Perm (Fin n)) :
    extendFinPerm (le_refl n) g = g := by
  ext i
  dsimp only [extendFinPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
  simp only [i.isLt, ↓reduceDIte]

lemma extendFinPerm_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (extendFinPerm hmn) := by
  intro g₁ g₂ heq
  ext i
  have hi := Fin.ext_iff.1 (Equiv.Perm.ext_iff.1 heq ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
  simpa [extendFinPerm, i.2] using hi

lemma support_extendFinPerm_card {m n : ℕ} (hmn : m ≤ n) (g : Equiv.Perm (Fin m)) :
    (extendFinPerm hmn g).support.card = g.support.card := by
  refine Finset.card_bij (fun i hi => ⟨i.1, ?_⟩) ?_ ?_ ?_
  · rw [Equiv.Perm.mem_support] at hi
    by_contra hge
    apply hi
    simp [extendFinPerm, hge]
  · intro i hi
    rw [Equiv.Perm.mem_support] at hi ⊢
    intro hfix
    apply hi
    have hi_lt : i.1 < m := by
      by_contra hge
      exact hi (by simp [extendFinPerm, hge])
    ext
    simpa [extendFinPerm, hi_lt, Fin.ext_iff] using hfix
  · intro i₁ _ i₂ _ heq
    have hval := congrArg (Fin.val (n := m)) heq
    exact Fin.ext hval
  · intro j hj
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, ?_, rfl⟩
    rw [Equiv.Perm.mem_support] at hj ⊢
    intro hfix
    apply hj
    ext
    simpa [extendFinPerm, j.2, Fin.ext_iff] using hfix

/-- Equivalence `GF2Pow ell × Bool ≃ Fin (2 ^ (ell + 1))` for `ell ≠ 0`. -/
noncomputable def gf2BoolEquivFin {ell : ℕ} (hell : ell ≠ 0) :
    GF2Pow ell × Bool ≃ Fin (2 ^ (ell + 1)) := by
  refine Fintype.equivFinOfCardEq ?_
  rw [Fintype.card_prod, card_GF2Pow hell, Fintype.card_bool, pow_succ]

/-- The BCH subgroup `bchPermSubgroup ell t hmn ≤ Equiv.Perm (Fin n)` for any `2^(ell+1) ≤ n`. -/
noncomputable def bchPermSubgroup (ell t n : ℕ) (hell : ell ≠ 0) (hmn : 2 ^ (ell + 1) ≤ n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := { g | ∃ c ∈ bchCode ell t,
    g = extendFinPerm hmn (permCongrMulEquiv (gf2BoolEquivFin hell) (wordToPerm c)) }
  one_mem' := ⟨0, (bchCode ell t).zero_mem, by simp [wordToPerm_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ + c₂, (bchCode ell t).add_mem hc₁ hc₂, ?_⟩
    rw [wordToPerm_add, map_mul, map_mul]
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    have hsq : extendFinPerm hmn (permCongrMulEquiv (gf2BoolEquivFin hell) (wordToPerm c)) *
        extendFinPerm hmn (permCongrMulEquiv (gf2BoolEquivFin hell) (wordToPerm c)) = 1 := by
      rw [← map_mul, ← map_mul, ← wordToPerm_add]
      have hcc : c + c = 0 := by ext x; exact zmod2_add_self (c x)
      rw [hcc, wordToPerm_zero, map_one, map_one]
    exact inv_eq_of_mul_eq_one_right hsq

/-- Every element of `bchPermSubgroup` satisfies `g * g = 1`; hence for `n ≥ 4`, `bchPermSubgroup`
neither equals `⊤` (`S_n`) nor contains `alternatingGroup (Fin n)` (`A_n`). -/
lemma bchPermSubgroup_sq_eq_one {ell t n : ℕ} (hell : ell ≠ 0) (hmn : 2 ^ (ell + 1) ≤ n)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ bchPermSubgroup ell t n hell hmn) :
    g * g = 1 := by
  rcases hg with ⟨c, _, rfl⟩
  rw [← map_mul, ← map_mul, ← wordToPerm_add]
  have hcc : c + c = 0 := by ext x; exact zmod2_add_self (c x)
  rw [hcc, wordToPerm_zero, map_one, map_one]

/-- Explicit 3-cycle in `alternatingGroup (Fin m)` (`m ≥ 3`) with `cyc * cyc ≠ 1` and `cyc ^ 4 ≠ 1`. -/
lemma exists_threeCycle_mem_alternating {m : ℕ} (hm : 3 ≤ m) :
    ∃ cyc ∈ alternatingGroup (Fin m), cyc * cyc ≠ 1 ∧ cyc ^ 4 ≠ 1 := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  let cyc : Equiv.Perm (Fin m) := Equiv.swap i0 i1 * Equiv.swap i1 i2
  have hcyc_alt : cyc ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp [cyc, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
  have hc0 : cyc i0 = i1 := by
    dsimp only [cyc]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
  have hc1 : cyc i1 = i2 := by
    dsimp only [cyc]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hc2 : cyc i2 = i0 := by
    dsimp only [cyc]
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine ⟨cyc, hcyc_alt, ?_, ?_⟩
  · intro hsq
    have hev := Equiv.Perm.ext_iff.1 hsq i0
    rw [Equiv.Perm.mul_apply, hc0, hc1, Equiv.Perm.one_apply] at hev
    exact h02.symm hev
  · intro h4
    have hev := Equiv.Perm.ext_iff.1 h4 i0
    have h4_eq : (cyc ^ 4) i0 = cyc (cyc (cyc (cyc i0))) := by
      simp [pow_succ, Equiv.Perm.mul_apply]
    rw [h4_eq, hc0, hc1, hc2, hc0, Equiv.Perm.one_apply] at hev
    exact h01.symm hev

lemma bchPermSubgroup_not_alternating_le {ell t n : ℕ} (hell : ell ≠ 0)
    (hmn : 2 ^ (ell + 1) ≤ n) (hn4 : 4 ≤ n) :
    ¬ alternatingGroup (Fin n) ≤ bchPermSubgroup ell t n hell hmn := by
  intro hle
  rcases exists_threeCycle_mem_alternating (by omega : 3 ≤ n) with ⟨cyc, hcyc_alt, hsq_ne, _⟩
  exact hsq_ne (bchPermSubgroup_sq_eq_one hell hmn (hle hcyc_alt))

lemma bchPermSubgroup_lt_top {ell t n : ℕ} (hell : ell ≠ 0)
    (hmn : 2 ^ (ell + 1) ≤ n) (hn4 : 4 ≤ n) :
    bchPermSubgroup ell t n hell hmn < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  apply bchPermSubgroup_not_alternating_le hell hmn hn4
  rw [htop]
  exact le_top

/-- Key structural theorem for `bchPermSubgroup`:
Whenever `t ≥ 1`, `t^2 + 8*t + 4 ≤ ell`, and `2^(ell+1) ≤ n < 2^(ell+2)`:
1. `⊥ < bchPermSubgroup` and `bchPermSubgroup < ⊤`;
2. `4 * t + 4 ≤ minDegree (bchPermSubgroup)`;
3. `(bchWeightSlice ell t).card ≤ (supportLayer bchPermSubgroup (4 * t + 4)).card`;
4. `n ^ (4 * t + 4) < (supportLayer bchPermSubgroup (4 * t + 4)).card ^ 7`;
5. `((n : ℝ) ^ ((4 * t + 4 : ℝ) / 7)) < ((supportLayer bchPermSubgroup (4 * t + 4)).card : ℝ)`. -/
theorem bchPermSubgroup_counterexample_props {ell t n : ℕ}
    (ht : 1 ≤ t) (hell : t ^ 2 + 8 * t + 4 ≤ ell)
    (hmn : 2 ^ (ell + 1) ≤ n) (hn_lt : n < 2 ^ (ell + 2)) :
    let H := bchPermSubgroup ell t n (by omega) hmn
    let k := 4 * t + 4
    ⊥ < H ∧ H < ⊤ ∧
    k ≤ n ∧
    k ≤ minDegree H ∧
    n ^ k < (supportLayer H k).card ^ 7 ∧
    (n : ℝ) ^ ((k : ℝ) / 7) < ((supportLayer H k).card : ℝ) := by
  have hell_ne : ell ≠ 0 := by omega
  set H := bchPermSubgroup ell t n hell_ne hmn
  set k := 4 * t + 4
  have hn4 : 4 ≤ n := by
    have hpow4 : 4 ≤ 2 ^ (ell + 1) := by
      have : 2 ≤ ell + 1 := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) this
    omega
  have hk_le_n : k ≤ n := by
    have h2s : 2 * (t + 1) ≤ 2 ^ ell := by
      have hlin : 2 * (t + 1) ≤ ell := by nlinarith
      exact le_trans hlin (nat_le_two_pow_self ell)
    have : 4 * t + 4 ≤ 2 ^ (ell + 1) := by
      rw [pow_succ]
      omega
    omega
  -- Embed `bchWeightSlice ell t` injectively into `supportLayer H k`
  let emb : (GF2Pow ell → ZMod 2) → Equiv.Perm (Fin n) :=
    fun c => extendFinPerm hmn (permCongrMulEquiv (gf2BoolEquivFin hell_ne) (wordToPerm c))
  have hemb_inj : Function.Injective emb :=
    (extendFinPerm_injective hmn).comp
      ((permCongrMulEquiv (gf2BoolEquivFin hell_ne)).injective.comp wordToPerm_injective)
  have hemb_supp : ∀ c : GF2Pow ell → ZMod 2, (emb c).support.card = 2 * (wordSupp c).card := by
    intro c
    dsimp only [emb]
    rw [support_extendFinPerm_card, support_permCongrMulEquiv_card, support_wordToPerm_card]
  have hslice_le_layer : (bchWeightSlice ell t).card ≤ (supportLayer H k).card := by
    refine Finset.card_le_card_of_injOn emb ?_ fun _ _ _ _ h => hemb_inj h
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨_, hc_code, hc_wt⟩
    rw [Finset.mem_coe, mem_supportLayer]
    refine ⟨⟨c, hc_code, rfl⟩, ?_⟩
    rw [hemb_supp, hc_wt]
    dsimp only [k]; ring
  -- Nontriviality of `H` (`⊥ < H`) follows immediately from `0 < (supportLayer H k).card`!
  have hpow7_slice : n ^ k < (bchWeightSlice ell t).card ^ 7 :=
    bchWeightSlice_pow_seven_gt ht hell hn_lt
  have hpow7 : n ^ k < (supportLayer H k).card ^ 7 :=
    lt_of_lt_of_le hpow7_slice (Nat.pow_le_pow_left hslice_le_layer 7)
  have hlayer_pos : 0 < (supportLayer H k).card := by
    by_contra h0
    have hz : (supportLayer H k).card = 0 := by omega
    rw [hz] at hpow7
    simp at hpow7
  obtain ⟨g₀, hg₀_mem⟩ := Finset.card_pos.1 hlayer_pos
  have hg₀_H : g₀ ∈ H := (mem_supportLayer.1 hg₀_mem).1
  have hg₀_supp : g₀.support.card = k := (mem_supportLayer.1 hg₀_mem).2
  have hg₀_ne1 : g₀ ≠ 1 := by
    intro h1
    rw [h1, Equiv.Perm.support_one, Finset.card_empty] at hg₀_supp
    dsimp only [k] at hg₀_supp
    omega
  have hbot_lt : ⊥ < H := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hg₀_H
    exact hg₀_ne1 hg₀_H
  have hmin_deg : k ≤ minDegree H := by
    refine le_minDegree_of_forall ⟨g₀, hg₀_H, hg₀_ne1⟩ ?_
    rintro g ⟨c, hc_code, rfl⟩ hg1
    have hc_ne0 : c ≠ 0 := by
      intro hc0
      apply hg1
      simp [hc0, wordToPerm_zero]
    have hwt := bchCode_min_weight hc_code hc_ne0
    change k ≤ (emb c).support.card
    rw [hemb_supp]
    dsimp only [k]
    omega
  -- Convert `n ^ k < (supportLayer H k).card ^ 7` to `(n : ℝ) ^ ((k : ℝ) / 7) < card`!
  have hrpow : (n : ℝ) ^ ((k : ℝ) / 7) < ((supportLayer H k).card : ℝ) := by
    have hreal : ((n : ℝ) ^ k) < (((supportLayer H k).card : ℝ) ^ 7) := by
      exact_mod_cast hpow7
    have h17 := Real.rpow_lt_rpow (by positivity) hreal (by norm_num : (0 : ℝ) < 1 / 7)
    have hlhs : (((n : ℝ) ^ k) ^ ((1 : ℝ) / 7)) = (n : ℝ) ^ ((k : ℝ) / 7) := by
      rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div]
    have hrhs : ((((supportLayer H k).card : ℝ) ^ 7) ^ ((1 : ℝ) / 7)) =
        ((supportLayer H k).card : ℝ) := by
      rw [← Real.rpow_natCast ((supportLayer H k).card : ℝ) 7,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    linarith
  exact ⟨hbot_lt, bchPermSubgroup_lt_top hell_ne hmn hn4, hk_le_n, hmin_deg, hpow7, hrpow⟩

/-! ## Section 6: Bonus Transitive Counterexample Family (`C ⋊ GF(2^ℓ)` on `Fin (2^(ℓ+1))`) -/

/-- Every power sum `∑_{x : GF(2^ℓ)} x^r` vanishes for `1 ≤ r < 2^ℓ - 1`. -/
lemma sum_GF2Pow_pow_eq_zero {ell r : ℕ} (hell : ell ≠ 0) (hr1 : 1 ≤ r)
    (hr_lt : r < 2 ^ ell - 1) :
    (∑ x : GF2Pow ell, x ^ r) = 0 := by
  -- Pick `u ≠ 0` in `GF2Pow ell` with `u ^ r ≠ 1` (using `Polynomial.card_roots'`)
  have hu_exists : ∃ u : GF2Pow ell, u ≠ 0 ∧ u ^ r ≠ 1 := by
    by_contra hall
    simp only [not_exists, not_and, not_ne_iff] at hall
    let P : Polynomial (GF2Pow ell) := Polynomial.X ^ r - Polynomial.C 1
    have hdeg_P : P.natDegree = r := Polynomial.natDegree_X_pow_sub_C (n := r) (1 : GF2Pow ell)
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [hdeg_P, Polynomial.natDegree_zero] at hdeg
      omega
    let nz : Finset (GF2Pow ell) := Finset.univ.erase 0
    have hnz_card : nz.card = 2 ^ ell - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_GF2Pow hell]
    have hsub : nz.val ⊆ P.roots := by
      rw [Multiset.subset_iff]
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.1 hu).1
      rw [Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp [P, hall u hu0]
    have hcard_le : nz.card ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset nz.nodup |>.2 hsub)
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  rcases hu_exists with ⟨u, hu0, hur1⟩
  let mulU : GF2Pow ell ≃ GF2Pow ell :=
    { toFun := fun x => u * x
      invFun := fun x => u⁻¹ * x
      left_inv := fun x => inv_mul_cancel_left₀ hu0 x
      right_inv := fun x => mul_inv_cancel_left₀ hu0 x }
  have hreindex : (∑ x : GF2Pow ell, x ^ r) = u ^ r * (∑ x : GF2Pow ell, x ^ r) := by
    calc ∑ x : GF2Pow ell, x ^ r
        = ∑ x : GF2Pow ell, (mulU x) ^ r := (Equiv.sum_comp mulU (fun y => y ^ r)).symm
      _ = ∑ x : GF2Pow ell, (u ^ r * x ^ r) := by
          refine Finset.sum_congr rfl fun x _ => mul_pow u x r
      _ = u ^ r * ∑ x : GF2Pow ell, x ^ r := (Finset.mul_sum _ _ _).symm
  have hsub0 : (u ^ r - 1) * (∑ x : GF2Pow ell, x ^ r) = 0 := by
    linear_combination -hreindex
  exact (mul_eq_zero.1 hsub0).resolve_left (sub_ne_zero.2 hur1)

/-- The all-ones word `fun _ => 1` lies in `bchCode ell t` whenever `1 ≤ ell` and `2 * t < 2 ^ ell`. -/
lemma ones_mem_bchCode {ell t : ℕ} (hell : 1 ≤ ell) (ht : 2 * t < 2 ^ ell) :
    (fun _ : GF2Pow ell => (1 : ZMod 2)) ∈ bchCode ell t := by
  have hell_ne : ell ≠ 0 := by omega
  rw [mem_bchCode_iff]
  constructor
  · simp only [Finset.sum_const, Finset.card_univ, card_GF2Pow hell_ne, nsmul_eq_mul, mul_one]
    have hdvd : 2 ∣ 2 ^ ell := dvd_pow_self 2 hell_ne
    exact (ZMod.natCast_eq_zero_iff (2 ^ ell) 2).2 hdvd
  · intro j
    simp only [map_one, one_mul]
    exact sum_GF2Pow_pow_eq_zero hell_ne (by omega) (by omega)

/-- `bchCode ell t` is invariant under affine translations `x ↦ x + a` on `GF(2^ℓ)`. -/
lemma translate_mem_bchCode {ell t : ℕ} {c : GF2Pow ell → ZMod 2}
    (hc : c ∈ bchCode ell t) (a : GF2Pow ell) :
    (fun x => c (x + a)) ∈ bchCode ell t := by
  let sh : GF2Pow ell ≃ GF2Pow ell := Equiv.addRight a
  rw [mem_bchCode_iff]
  constructor
  · calc (∑ x : GF2Pow ell, c (x + a))
        = ∑ x : GF2Pow ell, c (sh x) := rfl
      _ = ∑ y : GF2Pow ell, c y := Equiv.sum_comp sh c
      _ = 0 := (mem_bchCode_iff.1 hc).1
  · intro j
    -- Reindex `y = x + a` (`x = y - a = y + a` in char 2, or use `y - a`!)
    have hre :
        (∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c (x + a)) * x ^ (2 * j.1 + 1)) =
        ∑ y : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c y) * (y - a) ^ (2 * j.1 + 1) := by
      calc (∑ x : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c (x + a)) * x ^ (2 * j.1 + 1))
          = ∑ x : GF2Pow ell,
              algebraMap (ZMod 2) (GF2Pow ell) (c (sh x)) * (sh x - a) ^ (2 * j.1 + 1) := by
            refine Finset.sum_congr rfl fun x _ => by simp [sh]
        _ = ∑ y : GF2Pow ell,
              algebraMap (ZMod 2) (GF2Pow ell) (c y) * (y - a) ^ (2 * j.1 + 1) :=
            Equiv.sum_comp sh (fun y => algebraMap (ZMod 2) (GF2Pow ell) (c y) * (y - a) ^ (2 * j.1 + 1))
    rw [hre]
    -- Restrict to `wordSupp c` and expand `(y - a)^(2*j+1)` via `sub_eq_add_neg` and `add_pow`!
    have hsupp :
        (∑ y : GF2Pow ell, algebraMap (ZMod 2) (GF2Pow ell) (c y) * (y - a) ^ (2 * j.1 + 1)) =
        ∑ y ∈ wordSupp c, (y + (-a)) ^ (2 * j.1 + 1) := by
      symm
      calc ∑ y ∈ wordSupp c, (y + (-a)) ^ (2 * j.1 + 1)
          = ∑ y ∈ wordSupp c,
              algebraMap (ZMod 2) (GF2Pow ell) (c y) * (y - a) ^ (2 * j.1 + 1) := by
            refine Finset.sum_congr rfl fun y hy => ?_
            rw [zmod2_eq_one_of_ne_zero (mem_wordSupp.1 hy), map_one, one_mul, sub_eq_add_neg]
        _ = ∑ y : GF2Pow ell,
              algebraMap (ZMod 2) (GF2Pow ell) (c y) * (y - a) ^ (2 * j.1 + 1) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
            have hy0 : c y = 0 := not_ne_iff.1 (fun hne => hnot (mem_wordSupp.2 hne))
            rw [hy0, map_zero, zero_mul]
    rw [hsupp]
    simp_rw [add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm_le : m ≤ 2 * t := by
      have hm_lt := Finset.mem_range.1 hm
      omega
    have hpull :
        (∑ y ∈ wordSupp c, y ^ m * (-a) ^ (2 * j.1 + 1 - m) * (Nat.choose (2 * j.1 + 1) m : GF2Pow ell)) =
        ((-a) ^ (2 * j.1 + 1 - m) * (Nat.choose (2 * j.1 + 1) m : GF2Pow ell)) *
          ∑ y ∈ wordSupp c, y ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, bchCode_power_sums_zero hc m hm_le, mul_zero]

/-- Affine-BCH permutation `(x, b) ↦ (x + a, xor b (zmod2ToBool (c x)))` on `GF2Pow ell × Bool`. -/
noncomputable def affineWordPerm {ell : ℕ} (c : GF2Pow ell → ZMod 2) (a : GF2Pow ell) :
    Equiv.Perm (GF2Pow ell × Bool) where
  toFun p := (p.1 + a, xor p.2 (zmod2ToBool (c p.1)))
  invFun p := (p.1 - a, xor p.2 (zmod2ToBool (c (p.1 - a))))
  left_inv p := by
    rcases p with ⟨x, b⟩
    dsimp only
    simp only [add_sub_cancel_right]
    cases b <;> cases zmod2ToBool (c x) <;> rfl
  right_inv p := by
    rcases p with ⟨x, b⟩
    dsimp only
    simp only [sub_add_cancel]
    cases b <;> cases zmod2ToBool (c (x - a)) <;> rfl

/-- Transitive affine-BCH subgroup `C ⋊ GF(2^ℓ)` inside `Equiv.Perm (Fin (2^(ell+1)))`. -/
noncomputable def transitiveBchSubgroup (ell t : ℕ) (hell : ell ≠ 0) :
    Subgroup (Equiv.Perm (Fin (2 ^ (ell + 1)))) where
  carrier := { g | ∃ c ∈ bchCode ell t, ∃ a : GF2Pow ell,
    g = permCongrMulEquiv (gf2BoolEquivFin hell) (affineWordPerm c a) }
  one_mem' := by
    refine ⟨0, (bchCode ell t).zero_mem, 0, ?_⟩
    suffices affineWordPerm (0 : GF2Pow ell → ZMod 2) 0 = 1 by simp [this]
    ext ⟨x, b⟩ <;> simp [affineWordPerm]
  mul_mem' := by
    rintro _ _ ⟨c₁, hc₁, a₁, rfl⟩ ⟨c₂, hc₂, a₂, rfl⟩
    refine ⟨c₂ + (fun x => c₁ (x + a₂)),
            (bchCode ell t).add_mem hc₂ (translate_mem_bchCode hc₁ a₂),
            a₂ + a₁, ?_⟩
    rw [← map_mul]
    congr 1
    ext ⟨x, b⟩
    · simp [affineWordPerm, add_assoc]
    · dsimp only [affineWordPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, Pi.add_apply]
      rw [add_comm (c₂ x)]
      exact (xor_zmod2_add b (c₁ (x + a₂)) (c₂ x)).symm
  inv_mem' := by
    rintro _ ⟨c, hc, a, rfl⟩
    refine ⟨fun x => c (x - a), ?_, -a, ?_⟩
    · have hsub : (fun x : GF2Pow ell => c (x - a)) = (fun x => c (x + (-a))) := by
        ext x; rw [sub_eq_add_neg]
      rw [hsub]
      exact translate_mem_bchCode hc (-a)
    · rw [← map_inv]
      congr 1
      ext ⟨x, b⟩ <;> simp [affineWordPerm, sub_eq_add_neg]

lemma transitiveBchSubgroup_isPretransitive {ell t : ℕ} (hell : 1 ≤ ell) (ht : 2 * t < 2 ^ ell) :
    MulAction.IsPretransitive (transitiveBchSubgroup ell t (by omega)) (Fin (2 ^ (ell + 1))) := by
  have hell_ne : ell ≠ 0 := by omega
  refine ⟨fun i j => ?_⟩
  let p := (gf2BoolEquivFin hell_ne).symm i
  let q := (gf2BoolEquivFin hell_ne).symm j
  by_cases hb : p.2 = q.2
  · let g := permCongrMulEquiv (gf2BoolEquivFin hell_ne) (affineWordPerm 0 (q.1 - p.1))
    have hg : g ∈ transitiveBchSubgroup ell t hell_ne := ⟨0, (bchCode ell t).zero_mem, q.1 - p.1, rfl⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    change g i = j
    dsimp only [g]
    rw [permCongrMulEquiv_apply]
    have hmap : affineWordPerm 0 (q.1 - p.1) p = q := by
      ext
      · simp [affineWordPerm]
      · simp [affineWordPerm, hb]
    change (gf2BoolEquivFin hell_ne) (affineWordPerm 0 (q.1 - p.1) p) = j
    rw [hmap]
    exact (gf2BoolEquivFin hell_ne).apply_symm_apply j
  · let ones : GF2Pow ell → ZMod 2 := fun _ => 1
    let g := permCongrMulEquiv (gf2BoolEquivFin hell_ne) (affineWordPerm ones (q.1 - p.1))
    have hg : g ∈ transitiveBchSubgroup ell t hell_ne :=
      ⟨ones, ones_mem_bchCode hell ht, q.1 - p.1, rfl⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    change g i = j
    dsimp only [g]
    rw [permCongrMulEquiv_apply]
    have hmap : affineWordPerm ones (q.1 - p.1) p = q := by
      rcases p with ⟨px, pb⟩
      rcases q with ⟨qx, qb⟩
      dsimp only at hb
      ext
      · simp [affineWordPerm]
      · cases pb <;> cases qb <;> simp [affineWordPerm, ones] at hb ⊢
    change (gf2BoolEquivFin hell_ne) (affineWordPerm ones (q.1 - p.1) p) = j
    rw [hmap]
    exact (gf2BoolEquivFin hell_ne).apply_symm_apply j

/-- Every element of `transitiveBchSubgroup` satisfies `g ^ 4 = 1`, so for `ell ≥ 2` (`2^(ell+1) ≥ 8 ≥ 3`),
a 3-cycle in `A_n` proves `¬ alternatingGroup ≤ transitiveBchSubgroup` and `transitiveBchSubgroup < ⊤`. -/
lemma transitiveBchSubgroup_pow_four_eq_one {ell t : ℕ} (hell : ell ≠ 0)
    {g : Equiv.Perm (Fin (2 ^ (ell + 1)))} (hg : g ∈ transitiveBchSubgroup ell t hell) :
    g ^ 4 = 1 := by
  rcases hg with ⟨c, _, a, rfl⟩
  rw [← map_pow]
  suffices h4 : (affineWordPerm c a) ^ 4 = 1 by simp [h4]
  have h2a : a + a = 0 := by
    have h := two_nsmul a
    rw [nsmul_eq_mul] at h
    have h20 : ((2 : ℕ) : GF2Pow ell) = 0 :=
      (CharP.cast_eq_zero_iff (GF2Pow ell) 2 2).2 (dvd_refl 2)
    rw [h20, zero_mul] at h
    exact h.symm
  let s : Equiv.Perm (GF2Pow ell × Bool) := affineWordPerm c a * affineWordPerm c a
  have hsq : ∀ x b, s (x, b) =
      (x, xor (xor b (zmod2ToBool (c x))) (zmod2ToBool (c (x + a)))) := by
    intro x b
    simp [s, affineWordPerm, add_assoc, h2a]
  have hpow4 : (affineWordPerm c a) ^ 4 = s * s := by
    dsimp only [s]
    simp [pow_succ, mul_assoc]
  rw [hpow4]
  ext ⟨x, b⟩
  · have hss : (s * s) (x, b) = s (s (x, b)) := rfl
    rw [hss, hsq, hsq]
    rfl
  · have hss : (s * s) (x, b) = s (s (x, b)) := rfl
    rw [hss, hsq, hsq]
    dsimp only [Equiv.Perm.one_apply]
    cases b <;> cases zmod2ToBool (c x) <;> cases zmod2ToBool (c (x + a)) <;> rfl

lemma transitiveBchSubgroup_not_alternating_le {ell t : ℕ} (hell : 2 ≤ ell) :
    ¬ alternatingGroup (Fin (2 ^ (ell + 1))) ≤ transitiveBchSubgroup ell t (by omega) := by
  intro hle
  have hn3 : 3 ≤ 2 ^ (ell + 1) := by
    calc 3 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases exists_threeCycle_mem_alternating hn3 with ⟨cyc, hcyc_alt, _, h4_ne⟩
  exact h4_ne (transitiveBchSubgroup_pow_four_eq_one (by omega) (hle hcyc_alt))

/-! ## Section 7: Main Disproof Theorems Answering `ARXP-30032` Verbatim -/

/-- Explicit dimension schedule `ellSeq m = (m + 1)^2 + 8*(m + 1) + 4` for `m : ℕ`. -/
def ellSeq (m : ℕ) : ℕ := (m + 1) ^ 2 + 8 * (m + 1) + 4

lemma ellSeq_pos (m : ℕ) : 0 < ellSeq m := by dsimp [ellSeq]; positivity
lemma ellSeq_ne_zero (m : ℕ) : ellSeq m ≠ 0 := (ellSeq_pos m).ne'
lemma ellSeq_ge_one (m : ℕ) : 1 ≤ ellSeq m := by dsimp [ellSeq]; omega
lemma ellSeq_ge_two (m : ℕ) : 2 ≤ ellSeq m := by dsimp [ellSeq]; omega
lemma ellSeq_bound (m : ℕ) : (m + 1) ^ 2 + 8 * (m + 1) + 4 ≤ ellSeq m := le_rfl
lemma ellSeq_lt_succ (m : ℕ) : ellSeq m < ellSeq (m + 1) := by dsimp [ellSeq]; nlinarith
lemma two_mul_lt_ellSeq (m : ℕ) : 2 * (m + 1) < ellSeq m := by dsimp [ellSeq]; nlinarith

-- Prevent `whnf` from unfolding `2 ^ (ellSeq m + 1)` into `2 ^ 14` additions!
attribute [irreducible] ellSeq

/-- Explicit degree schedule `degSeq m = 2 ^ (ellSeq m + 1)`. -/
def degSeq (m : ℕ) : ℕ := 2 ^ (ellSeq m + 1)

/-- Explicit support schedule `suppSeq m = 4 * (m + 1) + 4`. -/
def suppSeq (m : ℕ) : ℕ := 4 * (m + 1) + 4

/-- **Main Theorem 1 (Sequence Disproof of the Kempe–Shalev Support Conjecture in `ARXP-30032`):**
There exists a strictly increasing sequence of degrees `n_m → ∞`, proper nontrivial subgroups
`H_m < S_{n_m}` (`⊥ < H_m ∧ H_m < ⊤` and `¬ A_{n_m} ≤ H_m`), and support sizes `1 ≤ k_m ≤ n_m`
such that:
1. `minDegree H_m` is non-constant and diverges to `+∞` (`Filter.Tendsto ... atTop atTop`);
2. For **every** `m : ℕ`, the number of elements in `H_m` of support `k_m` strictly exceeds
   `n_m ^ (k_m / 7)` (both over `ℝ` via `Real.rpow` and in exact integer arithmetic
   `|H_{m, k_m}| ^ 7 > n_m ^ k_m`). -/
theorem kempe_shalev_support_conjecture_false_seq :
    ∃ (nSeq : ℕ → ℕ) (HSeq : ∀ m, Subgroup (Equiv.Perm (Fin (nSeq m)))) (kSeq : ℕ → ℕ),
      StrictMono nSeq ∧
      Filter.Tendsto (fun m => minDegree (HSeq m)) Filter.atTop Filter.atTop ∧
      ∀ m : ℕ,
        ⊥ < HSeq m ∧
        HSeq m < ⊤ ∧
        ¬ alternatingGroup (Fin (nSeq m)) ≤ HSeq m ∧
        1 ≤ kSeq m ∧ kSeq m ≤ nSeq m ∧
        (nSeq m) ^ (kSeq m) < (supportLayer (HSeq m) (kSeq m)).card ^ 7 ∧
        (nSeq m : ℝ) ^ ((kSeq m : ℝ) / 7) < ((supportLayer (HSeq m) (kSeq m)).card : ℝ) := by
  refine ⟨degSeq,
          fun m => bchPermSubgroup (ellSeq m) (m + 1) (degSeq m) (ellSeq_ne_zero m) (le_refl _),
          suppSeq, ?_, ?_, ?_⟩
  · -- `StrictMono degSeq`
    refine strictMono_nat_of_lt_succ fun m => ?_
    dsimp only [degSeq]
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.add_lt_add_right (ellSeq_lt_succ m) 1)
  · -- `minDegree → ∞`
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun m hm => ?_⟩
    dsimp only
    have hprops := bchPermSubgroup_counterexample_props
      (ell := ellSeq m) (t := m + 1) (n := degSeq m)
      (by omega) (ellSeq_bound m) (le_refl _)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hk_le : suppSeq m ≤ minDegree _ := hprops.2.2.2.1
    dsimp only [suppSeq] at hk_le
    omega
  · -- Pointwise counterexample properties for every `m : ℕ`
    intro m
    dsimp only
    have hprops := bchPermSubgroup_counterexample_props
      (ell := ellSeq m) (t := m + 1) (n := degSeq m)
      (by omega) (ellSeq_bound m) (le_refl _)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rcases hprops with ⟨hbot, htop, hk_le_n, _, hpow7, hrpow⟩
    have hn4 : 4 ≤ degSeq m := by
      dsimp only [degSeq]
      have h2 := ellSeq_ge_two m
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (ellSeq m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨hbot, htop, bchPermSubgroup_not_alternating_le _ _ hn4,
            by dsimp [suppSeq]; omega, hk_le_n, hpow7, hrpow⟩

/-- **Main Theorem 2 (Transitive Subgroup Disproof of `ARXP-30032`):**
Even if `H < S_n` is additionally required to be **transitive** on `Fin n` and not contain `A_n`,
the Kempe–Shalev `n^(k/7)` conjecture is still false for every `m : ℕ`. -/
theorem kempe_shalev_transitive_counterexample_seq :
    ∃ (nSeq : ℕ → ℕ) (GSeq : ∀ m, Subgroup (Equiv.Perm (Fin (nSeq m)))) (kSeq : ℕ → ℕ),
      StrictMono nSeq ∧
      Filter.Tendsto (fun m => minDegree (GSeq m)) Filter.atTop Filter.atTop ∧
      ∀ m : ℕ,
        MulAction.IsPretransitive (GSeq m) (Fin (nSeq m)) ∧
        GSeq m < ⊤ ∧
        ¬ alternatingGroup (Fin (nSeq m)) ≤ GSeq m ∧
        1 ≤ kSeq m ∧ kSeq m ≤ nSeq m ∧
        (nSeq m : ℝ) ^ ((kSeq m : ℝ) / 7) < ((supportLayer (GSeq m) (kSeq m)).card : ℝ) := by
  refine ⟨fun m => 2 ^ (ellSeq m + 1),
          fun m => transitiveBchSubgroup (ellSeq m) (m + 1) (ellSeq_ne_zero m),
          suppSeq, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun m => ?_
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.add_lt_add_right (ellSeq_lt_succ m) 1)
  · -- Show `minDegree (transitiveBchSubgroup) ≥ suppSeq m`!
    have hmin_each : ∀ m : ℕ,
        suppSeq m ≤ minDegree (transitiveBchSubgroup (ellSeq m) (m + 1) (ellSeq_ne_zero m)) := by
      intro m
      have hell_ne : ellSeq m ≠ 0 := ellSeq_ne_zero m
      -- Notice `bchPermSubgroup (ellSeq m) (m+1) (2 ^ (ellSeq m + 1)) ≤ transitiveBchSubgroup` via `a = 0`!
      have hsub : bchPermSubgroup (ellSeq m) (m + 1) (2 ^ (ellSeq m + 1)) hell_ne (le_refl _) ≤
          transitiveBchSubgroup (ellSeq m) (m + 1) hell_ne := by
        rintro g ⟨c, hc, rfl⟩
        refine ⟨c, hc, 0, ?_⟩
        rw [extendFinPerm_refl]
        congr 1
        ext ⟨x, b⟩ <;> simp [wordToPerm, affineWordPerm]
      have hprops := bchPermSubgroup_counterexample_props
        (ell := ellSeq m) (t := m + 1) (n := 2 ^ (ellSeq m + 1))
        (by omega) (ellSeq_bound m) (le_refl _)
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
      obtain ⟨g₀, hg₀H, hg₀1⟩ :
          ∃ g ∈ bchPermSubgroup (ellSeq m) (m + 1) (2 ^ (ellSeq m + 1)) hell_ne (le_refl _), g ≠ 1 := by
        by_contra hall
        simp only [not_exists, not_and, not_ne_iff] at hall
        exact hprops.1.ne' (eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 (hall g hg))
      refine le_minDegree_of_forall ⟨g₀, hsub hg₀H, hg₀1⟩ ?_
      rintro g ⟨c, hc, a, rfl⟩ hg1
      rw [support_permCongrMulEquiv_card]
      by_cases ha : a = 0
      · subst ha
        have hword_eq : affineWordPerm c 0 = wordToPerm c := by
          ext ⟨x, b⟩ <;> simp [affineWordPerm, wordToPerm]
        rw [hword_eq, support_wordToPerm_card]
        have hc_ne0 : c ≠ 0 := by
          intro hc0
          exact hg1 (by rw [hword_eq, hc0, wordToPerm_zero, map_one])
        have hwt := bchCode_min_weight hc hc_ne0
        dsimp only [suppSeq]; omega
      · -- When `a ≠ 0`, `x + a ≠ x` for EVERY `x`, so `affineWordPerm c a` moves ALL `2^(ellSeq m + 1)` points!
        have hfull : (affineWordPerm c a).support = Finset.univ := by
          ext ⟨x, b⟩
          simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, ne_eq, Prod.ext_iff,
            affineWordPerm, Equiv.coe_fn_mk, not_and]
          intro hxa _
          exact ha (by linear_combination hxa)
        rw [hfull, Finset.card_univ, Fintype.card_prod, card_GF2Pow hell_ne,
            Fintype.card_bool, ← pow_succ]
        exact hprops.2.2.1
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun m hm => ?_⟩
    dsimp only
    have := hmin_each m
    dsimp only [suppSeq] at this
    omega
  · intro m
    dsimp only
    have hell_ne : ellSeq m ≠ 0 := ellSeq_ne_zero m
    have h2t_lt : 2 * (m + 1) < 2 ^ ellSeq m :=
      lt_of_lt_of_le (two_mul_lt_ellSeq m) (nat_le_two_pow_self _)
    have htrans := transitiveBchSubgroup_isPretransitive (ell := ellSeq m) (t := m + 1)
      (ellSeq_ge_one m) h2t_lt
    have hnot_alt := transitiveBchSubgroup_not_alternating_le (ell := ellSeq m) (t := m + 1)
      (ellSeq_ge_two m)
    have hlt_top : transitiveBchSubgroup (ellSeq m) (m + 1) hell_ne < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hnot_alt
      rw [htop]; exact le_top
    -- `supportLayer` of `bchPermSubgroup` is a subset of `supportLayer` of `transitiveBchSubgroup`!
    have hsub : bchPermSubgroup (ellSeq m) (m + 1) (2 ^ (ellSeq m + 1)) hell_ne (le_refl _) ≤
        transitiveBchSubgroup (ellSeq m) (m + 1) hell_ne := by
      rintro g ⟨c, hc, rfl⟩
      refine ⟨c, hc, 0, ?_⟩
      rw [extendFinPerm_refl]
      congr 1
      ext ⟨x, b⟩ <;> simp [wordToPerm, affineWordPerm]
    have hprops := bchPermSubgroup_counterexample_props
      (ell := ellSeq m) (t := m + 1) (n := 2 ^ (ellSeq m + 1))
      (by omega) (ellSeq_bound m) (le_refl _)
      (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hlayer_le :
        (supportLayer (bchPermSubgroup (ellSeq m) (m + 1) (2 ^ (ellSeq m + 1)) hell_ne (le_refl _)) (suppSeq m)).card ≤
        (supportLayer (transitiveBchSubgroup (ellSeq m) (m + 1) hell_ne) (suppSeq m)).card := by
      refine Finset.card_le_card fun g hg => ?_
      rw [mem_supportLayer] at hg ⊢
      exact ⟨hsub hg.1, hg.2⟩
    have hrpow_le : ((2 ^ (ellSeq m + 1) : ℕ) : ℝ) ^ ((suppSeq m : ℝ) / 7) <
        ((supportLayer (transitiveBchSubgroup (ellSeq m) (m + 1) hell_ne) (suppSeq m)).card : ℝ) :=
      lt_of_lt_of_le hprops.2.2.2.2.2 (by exact_mod_cast hlayer_le)
    exact ⟨htrans, hlt_top, hnot_alt, by dsimp [suppSeq]; omega, hprops.2.2.1, hrpow_le⟩

/-- **Main Theorem 3 (All-`n` Family Disproof of `ARXP-30032`):**
Defining `H_n ≤ S_n` for **every** natural number `n`, the minimal degree `n ↦ minDegree (H_n n)`
diverges to `+∞` as `n → ∞`, and for **every** `n ≥ 16384` (`2^14`), `H_n` is a proper nontrivial
subgroup of `S_n` violating `|H_{n, k_n}| ≤ n^(k_n / 7)`. -/
noncomputable def chooseTForEll (ell : ℕ) : ℕ :=
  sSup { t : ℕ | t ≤ ell ∧ t ^ 2 + 8 * t + 4 ≤ ell }

lemma chooseTForEll_spec {ell : ℕ} (hell : 13 ≤ ell) :
    1 ≤ chooseTForEll ell ∧ (chooseTForEll ell) ^ 2 + 8 * (chooseTForEll ell) + 4 ≤ ell := by
  let S := { t : ℕ | t ≤ ell ∧ t ^ 2 + 8 * t + 4 ≤ ell }
  have hbdd : BddAbove S := ⟨ell, fun t ht => ht.1⟩
  have h1_mem : (1 : ℕ) ∈ S := ⟨by omega, by omega⟩
  have hmem : chooseTForEll ell ∈ S := Nat.sSup_mem ⟨1, h1_mem⟩ hbdd
  exact ⟨le_csSup hbdd h1_mem, hmem.2⟩

lemma chooseTForEll_ge {ell B : ℕ} (hB : B ^ 2 + 8 * B + 4 ≤ ell) :
    B ≤ chooseTForEll ell := by
  let S := { t : ℕ | t ≤ ell ∧ t ^ 2 + 8 * t + 4 ≤ ell }
  have hbdd : BddAbove S := ⟨ell, fun t ht => ht.1⟩
  have hmem : B ∈ S := ⟨by nlinarith, hB⟩
  exact le_csSup hbdd hmem

theorem kempe_shalev_support_conjecture_false_all_n :
    ∃ (HN : ∀ n : ℕ, Subgroup (Equiv.Perm (Fin n))) (kN : ℕ → ℕ),
      Filter.Tendsto (fun n => minDegree (HN n)) Filter.atTop Filter.atTop ∧
      ∀ n : ℕ, 16384 ≤ n →
        ⊥ < HN n ∧ HN n < ⊤ ∧
        1 ≤ kN n ∧ kN n ≤ n ∧
        n ^ (kN n) < (supportLayer (HN n) (kN n)).card ^ 7 ∧
        (n : ℝ) ^ ((kN n : ℝ) / 7) < ((supportLayer (HN n) (kN n)).card : ℝ) := by
  let ellOf : ℕ → ℕ := fun n => Nat.log 2 n - 1
  let HN : ∀ n : ℕ, Subgroup (Equiv.Perm (Fin n)) := fun n =>
    if hn : 16384 ≤ n then
      have hlog : 14 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hn)
      have hell : 13 ≤ ellOf n := by dsimp [ellOf]; omega
      have hpow : 2 ^ (ellOf n + 1) ≤ n := by
        have heq : ellOf n + 1 = Nat.log 2 n := by dsimp [ellOf]; omega
        rw [heq]
        exact Nat.pow_log_le_self 2 (by omega)
      bchPermSubgroup (ellOf n) (chooseTForEll (ellOf n)) n (by omega) hpow
    else ⊥
  let kN : ℕ → ℕ := fun n => 4 * chooseTForEll (ellOf n) + 4
  refine ⟨HN, kN, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro B
    let t0 := max 1 B
    let ell0 := t0 ^ 2 + 8 * t0 + 4
    let N0 := max 16384 (2 ^ (ell0 + 1))
    refine ⟨N0, fun n hn => ?_⟩
    have hn16 : 16384 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pow : 2 ^ (ell0 + 1) ≤ n := le_trans (le_max_right _ _) hn
    have hlog_ge : ell0 + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn_pow
    have hell_ge : ell0 ≤ ellOf n := by dsimp [ellOf]; omega
    have ht0_ge1 : 1 ≤ t0 := le_max_left 1 B
    have hell13 : 13 ≤ ellOf n := by dsimp [ell0] at hell_ge; nlinarith
    have ht_spec := chooseTForEll_spec hell13
    have ht_ge : t0 ≤ chooseTForEll (ellOf n) := chooseTForEll_ge hell_ge
    have hpow_le : 2 ^ (ellOf n + 1) ≤ n := by
      have heq : ellOf n + 1 = Nat.log 2 n := by dsimp [ellOf]; omega
      rw [heq]
      exact Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (ellOf n + 2) := by
      have heq : ellOf n + 2 = Nat.log 2 n + 1 := by dsimp [ellOf]; omega
      rw [heq]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hprops := bchPermSubgroup_counterexample_props ht_spec.1 ht_spec.2 hpow_le hn_lt
    have hHN_eq : HN n = bchPermSubgroup (ellOf n) (chooseTForEll (ellOf n)) n (by omega) hpow_le := by
      simp only [HN, hn16, ↓reduceDIte]
    rw [hHN_eq]
    have hmin := hprops.2.2.2.1
    have hB_le : B ≤ t0 := le_max_right 1 B
    omega
  · intro n hn16
    have hlog : 14 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hn16)
    have hell13 : 13 ≤ ellOf n := by dsimp [ellOf]; omega
    have ht_spec := chooseTForEll_spec hell13
    have hpow_le : 2 ^ (ellOf n + 1) ≤ n := by
      have heq : ellOf n + 1 = Nat.log 2 n := by dsimp [ellOf]; omega
      rw [heq]
      exact Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (ellOf n + 2) := by
      have heq : ellOf n + 2 = Nat.log 2 n + 1 := by dsimp [ellOf]; omega
      rw [heq]
      exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hprops := bchPermSubgroup_counterexample_props ht_spec.1 ht_spec.2 hpow_le hn_lt
    have hHN_eq : HN n = bchPermSubgroup (ellOf n) (chooseTForEll (ellOf n)) n (by omega) hpow_le := by
      simp only [HN, hn16, ↓reduceDIte]
    rw [hHN_eq]
    rcases hprops with ⟨hbot, htop, hk_le_n, _, hpow7, hrpow⟩
    exact ⟨hbot, htop, by dsimp [kN]; omega, hk_le_n, hpow7, hrpow⟩

/-- **Corollary (Direct Negation of the Universal Conjecture Statement):**
It is **false** that for every subgroup sequence `(n_m, H_m)` of `S_{n_m}` with `H_m < ⊤` and
`minDegree H_m → ∞`, every support size `k` satisfies `|H_{m, k}| ≤ n_m ^ (k / 7)`. -/
theorem not_forall_nonconstant_minDegree_le_n_rpow_k_div_seven :
    ¬ (∀ (nSeq : ℕ → ℕ) (HSeq : ∀ m, Subgroup (Equiv.Perm (Fin (nSeq m)))),
        StrictMono nSeq →
        (∀ m, HSeq m < ⊤) →
        Filter.Tendsto (fun m => minDegree (HSeq m)) Filter.atTop Filter.atTop →
        ∀ m k, 1 ≤ k → k ≤ nSeq m →
          ((supportLayer (HSeq m) k).card : ℝ) ≤ (nSeq m : ℝ) ^ ((k : ℝ) / 7)) := by
  intro hall
  rcases kempe_shalev_support_conjecture_false_seq with
    ⟨nSeq, HSeq, kSeq, hmono, htend, hprops⟩
  have hle := hall nSeq HSeq hmono (fun m => (hprops m).2.1) htend 0 (kSeq 0)
    (hprops 0).2.2.2.1 (hprops 0).2.2.2.2.1
  have hgt := (hprops 0).2.2.2.2.2.2
  linarith

end ARXP30032

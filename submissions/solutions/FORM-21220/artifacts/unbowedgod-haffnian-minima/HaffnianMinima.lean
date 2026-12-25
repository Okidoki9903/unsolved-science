import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Minima of the `k`-haffnian on the perfect matching polytope of `K_{2n}`

Source: S. Friedland, *Some open problems in matchings in graphs* (slides, AIM, 9 December 2011, and
BIRS, 1 February 2011), and *Analogs of the van der Waerden and Tverberg conjectures for haffnians*,
arXiv:1102.2542, (1.3) and (1.4).  Notation: `Psi n` is `Ψ_{2n}`, `haf k B`
is `haf_k(B)`, `U n` is `A(K_{2n})/(2n-1)`, and `μ_{k,n} = min_{B ∈ Ψ_{2n}} haf_k(B)`.

Main results.
* `mu_eq`, `haf_min`: for `2 ≤ k ≤ n` and `14 k ≤ n + 30`, (1.4) holds, with uniqueness.
* `haf_min_stoch`: the same on all symmetric doubly stochastic matrices with zero diagonal.
* `mu_three_three`: `μ_{3,3} = 29/243`.

Idea of the first part.  Put `X = B - U`, `u = 1/(2n-1)`, and let `Ph l S` be the weight of the
`l`-matchings avoiding `S`.  Then `2k haf_k(B) = E(k-1) + u (2n-2k+2)(2n-2k+1) haf_{k-1}(B)` with
`E(l) = ∑ x_{vw} Ph l {v,w}`, and the same identity with `E = 0` holds at `U`.  Deleting vertices one
at a time gives a recursion `E(l+2) = ∑ x_{vw}² Ph (l+1) {v,w} + (nonnegative) E(l) + O(1) Q + C`.
The terms `Q` and `C` are sums along paths with `X` on every edge.  Row sums of `X` vanish, so each
free end of a path can be extended until it returns to an earlier vertex.  The returned path carries
a closed walk, which `triple_le` bounds by `∑ x_{vw}²`.  Each extension costs a factor
`haf_l / haf_{l+1} ≤ 1/12`, so the main term wins.
-/

set_option linter.unusedSectionVars false

open Finset

namespace HafnianTverberg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set of edges is a matching when two edges sharing a vertex are equal. -/
def IsMatching (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

open Classical in
/-- The `k`-matchings of the complete graph on the vertex set `T`. -/
noncomputable def matchings (T : Finset V) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  {M ∈ (T.sym2.filter (fun e => ¬ e.IsDiag)).powersetCard k | IsMatching M}

/-- Sum over `k`-matchings inside `T` of the product of the edge weights. -/
noncomputable def H (w : Sym2 V → ℝ) (T : Finset V) (k : ℕ) : ℝ :=
  ∑ M ∈ matchings T k, ∏ e ∈ M, w e

omit [Fintype V] in
lemma mem_matchings {T : Finset V} {k : ℕ} {M : Finset (Sym2 V)} :
    M ∈ matchings T k ↔
      (∀ e ∈ M, (∀ a ∈ e, a ∈ T) ∧ ¬ e.IsDiag) ∧ M.card = k ∧ IsMatching M := by
  classical
  unfold matchings
  rw [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun e he => ?_, h2, h3⟩
    have := mem_filter.1 (h1 he)
    exact ⟨mem_sym2_iff.1 this.1, this.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun e he => mem_filter.2 ⟨mem_sym2_iff.2 (h1 e he).1, (h1 e he).2⟩, h2⟩, h3⟩

omit [Fintype V] in
lemma H_zero (w : Sym2 V → ℝ) (T : Finset V) : H w T 0 = 1 := by
  have : matchings T 0 = {∅} := by
    ext M
    rw [mem_matchings, mem_singleton, card_eq_zero]
    constructor
    · exact fun h => h.2.1
    · rintro rfl
      exact ⟨by simp, rfl, by intro e he; simp at he⟩
  simp [H, this]

omit [Fintype V] in
lemma H_empty (w : Sym2 V → ℝ) (k : ℕ) : H w (∅ : Finset V) (k + 1) = 0 := by
  have : matchings (∅ : Finset V) (k + 1) = ∅ := by
    ext M
    rw [mem_matchings]
    simp only [notMem_empty, iff_false]
    rintro ⟨h1, h2, -⟩
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < M.card)
    have := (h1 e he).1
    induction e using Sym2.ind with
    | _ a b => exact this a (Sym2.mem_mk_left a b)
  simp [H, this]

omit [Fintype V] in
/-- Deleting a vertex: a `(k+1)`-matching either avoids `v` or uses one edge `vz`. -/
lemma H_delete (w : Sym2 V → ℝ) (T : Finset V) (v : V) (hv : v ∈ T) (k : ℕ) :
    H w T (k + 1) = H w (T.erase v) (k + 1)
      + ∑ z ∈ T.erase v, w s(v, z) * H w ((T.erase v).erase z) k := by
  classical
  have key : ∑ z ∈ T.erase v, w s(v, z) * H w ((T.erase v).erase z) k
      = ∑ M ∈ matchings T (k + 1) with ∃ e ∈ M, v ∈ e, ∏ e ∈ M, w e := by
    simp only [H, mul_sum]
    rw [sum_sigma']
    have hout : ∀ p : (_ : V) × Finset (Sym2 V),
        p ∈ (T.erase v).sigma (fun z => matchings ((T.erase v).erase z) k) →
        p.1 ∈ T.erase v ∧ p.2 ∈ matchings ((T.erase v).erase p.1) k ∧
          ∀ e ∈ p.2, v ∉ e ∧ p.1 ∉ e := by
      rintro ⟨z, M⟩ hp
      rw [mem_sigma] at hp
      refine ⟨hp.1, hp.2, fun e he => ⟨fun hve => ?_, fun hze => ?_⟩⟩
      · have := ((mem_matchings.1 hp.2).1 e he).1 v hve
        simp at this
      · have := ((mem_matchings.1 hp.2).1 e he).1 z hze
        simp at this
    refine sum_bij (fun p _ => insert s(v, p.1) p.2) ?_ ?_ ?_ ?_
    · rintro ⟨z, M⟩ hp
      obtain ⟨hz, hM, hav⟩ := hout _ hp
      simp only at hz hM hav ⊢
      have hzT := mem_erase.1 hz
      have hM' := mem_matchings.1 hM
      have hni : s(v, z) ∉ M := fun h => (hav _ h).1 (Sym2.mem_mk_left v z)
      rw [mem_filter, mem_matchings]
      refine ⟨⟨?_, ?_, ?_⟩, s(v, z), mem_insert_self _ _, Sym2.mem_mk_left v z⟩
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · refine ⟨fun a ha => ?_, ?_⟩
          · rcases Sym2.mem_iff.1 ha with rfl | rfl
            · exact hv
            · exact hzT.2
          · rw [Sym2.mk_isDiag_iff]; exact fun h => hzT.1 h.symm
        · exact ⟨fun a ha => mem_of_mem_erase (mem_of_mem_erase ((hM'.1 e he).1 a ha)),
            (hM'.1 e he).2⟩
      · rw [card_insert_of_notMem hni, hM'.2.1]
      · intro e he f hf a hae haf
        rcases mem_insert.1 he with h1 | h1 <;> rcases mem_insert.1 hf with h2 | h2
        · rw [h1, h2]
        · exfalso
          rw [h1] at hae
          rcases Sym2.mem_iff.1 hae with h3 | h3
          · exact (hav f h2).1 (h3 ▸ haf)
          · exact (hav f h2).2 (h3 ▸ haf)
        · exfalso
          rw [h2] at haf
          rcases Sym2.mem_iff.1 haf with h3 | h3
          · exact (hav e h1).1 (h3 ▸ hae)
          · exact (hav e h1).2 (h3 ▸ hae)
        · exact hM'.2.2 e h1 f h2 a hae haf
    · rintro ⟨z, M⟩ hp ⟨z', M'⟩ hp' heq
      obtain ⟨hz, hM, hav⟩ := hout _ hp
      obtain ⟨hz', hM', hav'⟩ := hout _ hp'
      simp only at hz hM hav hz' hM' hav' heq
      have h1 : s(v, z) ∈ insert s(v, z') M' := heq ▸ mem_insert_self _ _
      rcases mem_insert.1 h1 with h1 | h1
      · have hzz : z = z' := Sym2.congr_right.1 h1
        subst hzz
        have hni : s(v, z) ∉ M := fun h => (hav _ h).1 (Sym2.mem_mk_left v z)
        have hni' : s(v, z) ∉ M' := fun h => (hav' _ h).1 (Sym2.mem_mk_left v z)
        have : M = M' := by
          rw [← erase_insert hni, heq, erase_insert hni']
        rw [this]
      · exact absurd (Sym2.mem_mk_left v z) (hav' _ h1).1
    · intro M hM
      obtain ⟨hM, e, he, hve⟩ := mem_filter.1 hM
      have hM' := mem_matchings.1 hM
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hve
      have hzv : z ≠ v := by
        intro h
        apply (hM'.1 _ he).2
        rw [Sym2.mk_isDiag_iff, h]
      refine ⟨⟨z, M.erase s(v, z)⟩, ?_, insert_erase he⟩
      rw [mem_sigma]
      refine ⟨mem_erase.2 ⟨hzv, (hM'.1 _ he).1 z (Sym2.mem_mk_right v z)⟩, ?_⟩
      rw [mem_matchings]
      refine ⟨fun f hf => ⟨fun a ha => ?_, ?_⟩, ?_, ?_⟩
      · have hf' := mem_erase.1 hf
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, (hM'.1 f hf'.2).1 a ha⟩⟩
        · rintro rfl
          exact hf'.1 (hM'.2.2 f hf'.2 _ he _ ha (Sym2.mem_mk_right _ _))
        · rintro rfl
          exact hf'.1 (hM'.2.2 f hf'.2 _ he _ ha (Sym2.mem_mk_left _ _))
      · exact (hM'.1 f (mem_of_mem_erase hf)).2
      · rw [card_erase_of_mem he, hM'.2.1]; rfl
      · exact fun f hf g hg => hM'.2.2 f (mem_of_mem_erase hf) g (mem_of_mem_erase hg)
    · rintro ⟨z, M⟩ hp
      obtain ⟨hz, hM, hav⟩ := hout _ hp
      simp only at hz hM hav ⊢
      rw [prod_insert (fun h => (hav _ h).1 (Sym2.mem_mk_left v z))]
  have key2 : matchings (T.erase v) (k + 1)
      = (matchings T (k + 1)).filter (fun M => ¬ ∃ e ∈ M, v ∈ e) := by
    ext M
    rw [mem_filter, mem_matchings, mem_matchings]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun e he => ⟨fun a ha => mem_of_mem_erase ((h1 e he).1 a ha), (h1 e he).2⟩,
        h2, h3⟩, ?_⟩
      rintro ⟨e, he, hve⟩
      have := (h1 e he).1 v hve
      simp at this
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨fun e he => ⟨fun a ha => mem_erase.2 ⟨?_, (h1 e he).1 a ha⟩, (h1 e he).2⟩, h2, h3⟩
      rintro rfl
      exact h4 ⟨e, he, ha⟩
  have h3 := sum_filter_add_sum_filter_not (matchings T (k + 1)) (fun M => ∃ e ∈ M, v ∈ e)
    (fun M => ∏ e ∈ M, w e)
  rw [key]
  have h4 : H w (T.erase v) (k + 1)
      = ∑ M ∈ matchings T (k + 1) with ¬ ∃ e ∈ M, v ∈ e, ∏ e ∈ M, w e := by
    unfold H; rw [key2]
  have h5 : H w T (k + 1) = ∑ M ∈ matchings T (k + 1), ∏ e ∈ M, w e := rfl
  rw [h4, h5, ← h3, add_comm]

omit [Fintype V] in
/-- Every `k`-matching in `T` leaves `|T| - 2k` vertices of `T` uncovered. -/
lemma sum_H_erase (w : Sym2 V → ℝ) : ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ k : ℕ,
    ∑ v ∈ T, H w (T.erase v) k = ((T.card : ℝ) - 2 * k) * H w T k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT k
  rcases k with _ | k
  · simp [H_zero]
  rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp [H_empty]
  have hc : (T.erase a).card + 1 = T.card := card_erase_add_one ha
  have hcR : ((T.erase a).card : ℝ) + 1 = T.card := by exact_mod_cast hc
  have e1 : ∀ v ∈ T.erase a, H w (T.erase v) (k + 1) = H w ((T.erase a).erase v) (k + 1)
      + ∑ z ∈ (T.erase a).erase v, w s(a, z) * H w (((T.erase a).erase z).erase v) k := by
    intro v hv
    have hv' := mem_erase.1 hv
    rw [H_delete w (T.erase v) a (mem_erase.2 ⟨fun h => hv'.1 h.symm, ha⟩) k,
      erase_right_comm (a := v) (b := a)]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [erase_right_comm (a := v) (b := z)]
  rw [← add_sum_erase T (fun v => H w (T.erase v) (k + 1)) ha, sum_congr rfl e1, sum_add_distrib,
    ih (T.erase a).card (by omega) (T.erase a) rfl (k + 1)]
  have e2 : ∑ v ∈ T.erase a, ∑ z ∈ (T.erase a).erase v,
        w s(a, z) * H w (((T.erase a).erase z).erase v) k
      = ∑ z ∈ T.erase a, ∑ v ∈ (T.erase a).erase z,
        w s(a, z) * H w (((T.erase a).erase z).erase v) k := by
    apply sum_comm'
    intro x y
    simp only [mem_erase]
    tauto
  have e3 : ∀ z ∈ T.erase a, ∑ v ∈ (T.erase a).erase z,
        w s(a, z) * H w (((T.erase a).erase z).erase v) k
      = ((T.card : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * (w s(a, z) * H w ((T.erase a).erase z) k) := by
    intro z hz
    have h1 : ((T.erase a).erase z).card + 1 = (T.erase a).card := card_erase_add_one hz
    have h1R : (((T.erase a).erase z).card : ℝ) + 1 = (T.erase a).card := by exact_mod_cast h1
    rw [← mul_sum, ih ((T.erase a).erase z).card (by omega) _ rfl k]
    have : (((T.erase a).erase z).card : ℝ) = T.card - 2 := by linarith
    rw [this]
    push_cast
    ring
  rw [e2, sum_congr rfl e3, ← mul_sum, H_delete w T a ha k]
  have : ((T.erase a).card : ℝ) = T.card - 1 := by linarith
  rw [this]
  push_cast
  ring

/-! ### Setting: symmetric doubly stochastic matrices with zero diagonal -/

/-- Symmetric, zero diagonal, nonnegative, all row sums equal to one. -/
structure IsStoch (A : V → V → ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  nonneg : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j = 1

/-- The entry of a matrix at an unordered pair. For a symmetric matrix this does not depend on
the order of the pair (`weight_mk`). -/
noncomputable def weight (A : V → V → ℝ) (e : Sym2 V) : ℝ :=
  A (Quot.out e).1 (Quot.out e).2

omit [Fintype V] [DecidableEq V] in
lemma weight_mk {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i) (i j : V) :
    weight A s(i, j) = A i j := by
  unfold weight
  have h : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, hA]

/-- Weighted `l`-matchings avoiding the vertex set `S`. -/
noncomputable def Ph (A : V → V → ℝ) (l : ℕ) (S : Finset V) : ℝ := H (weight A) Sᶜ l

variable {A : V → V → ℝ}

lemma Ph_zero (S : Finset V) : Ph A 0 S = 1 := H_zero _ _

lemma Ph_delete (hA : IsStoch A) (l : ℕ) {S : Finset V} {z : V} (hz : z ∉ S) :
    Ph A (l + 1) S = Ph A (l + 1) (insert z S)
      + ∑ q ∈ (insert z S)ᶜ, A z q * Ph A l (insert q (insert z S)) := by
  unfold Ph
  rw [H_delete _ _ z (mem_compl.2 hz) l, compl_insert]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [weight_mk hA.symm, compl_insert, compl_insert]

lemma Ph_sum (l : ℕ) (S : Finset V) :
    ∑ z ∈ Sᶜ, Ph A l (insert z S)
      = ((Fintype.card V : ℝ) - S.card - 2 * l) * Ph A l S := by
  have h := sum_H_erase (weight A) _ Sᶜ rfl l
  have hc : (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) - S.card := by
    have := card_add_card_compl S
    have : (S.card : ℝ) + Sᶜ.card = Fintype.card V := by exact_mod_cast this
    linarith
  unfold Ph
  rw [hc] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  rw [compl_insert]

lemma weight_nonneg (hA : IsStoch A) (e : Sym2 V) : 0 ≤ weight A e := hA.nonneg _ _

lemma Ph_nonneg (hA : IsStoch A) (l : ℕ) (S : Finset V) : 0 ≤ Ph A l S :=
  sum_nonneg fun _ _ => prod_nonneg fun e _ => weight_nonneg hA e

lemma Ph_anti (hA : IsStoch A) (l : ℕ) {S S' : Finset V} (h : S ⊆ S') :
    Ph A l S' ≤ Ph A l S := by
  unfold Ph H
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
    prod_nonneg fun e _ => weight_nonneg hA e
  intro M hM
  rw [mem_matchings] at hM ⊢
  exact ⟨fun e he => ⟨fun a ha => compl_subset_compl.2 h ((hM.1 e he).1 a ha), (hM.1 e he).2⟩,
    hM.2⟩

/-- Total weight of the `l`-matchings of the whole graph. -/
noncomputable def P (A : V → V → ℝ) (l : ℕ) : ℝ := Ph A l ∅

lemma P_nonneg (hA : IsStoch A) (l : ℕ) : 0 ≤ P A l := Ph_nonneg hA l ∅

lemma Ph_le_P (hA : IsStoch A) (l : ℕ) (S : Finset V) : Ph A l S ≤ P A l :=
  Ph_anti hA l (empty_subset S)

/-- The off-diagonal entry of the uniform matrix. -/
noncomputable def un (V : Type*) [Fintype V] : ℝ := 1 / ((Fintype.card V : ℝ) - 1)

/-- Deviation of `A` from the uniform matrix. -/
noncomputable def X (A : V → V → ℝ) (i j : V) : ℝ := if i = j then 0 else A i j - un V

lemma X_symm (hA : IsStoch A) (i j : V) : X A i j = X A j i := by
  unfold X
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hA.symm]

lemma X_diag (i : V) : X A i i = 0 := by simp [X]

lemma A_eq {i j : V} (h : i ≠ j) : A i j = un V + X A i j := by
  unfold X; rw [ite_eq_right h]; ring

lemma un_mul (hV : 2 ≤ Fintype.card V) : un V * ((Fintype.card V : ℝ) - 1) = 1 := by
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  unfold un
  rw [one_div, inv_mul_cancel₀]
  linarith

lemma un_nonneg (hV : 2 ≤ Fintype.card V) : 0 ≤ un V := by
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  unfold un
  apply div_nonneg <;> linarith

lemma sum_compl_single_const (v : V) (c : ℝ) :
    ∑ _z ∈ ({v} : Finset V)ᶜ, c = ((Fintype.card V : ℝ) - 1) * c := by
  have h : (({v} : Finset V)ᶜ.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have := card_add_card_compl ({v} : Finset V)
    rw [card_singleton] at this
    have : (1 : ℝ) + (({v} : Finset V)ᶜ).card = Fintype.card V := by exact_mod_cast this
    linarith
  rw [sum_const, nsmul_eq_mul, h]

lemma sum_univ_eq (v : V) (f : V → ℝ) (hf : f v = 0) : ∑ z, f z = ∑ z ∈ ({v} : Finset V)ᶜ, f z := by
  rw [← sum_add_sum_compl ({v} : Finset V) f, sum_singleton, hf, zero_add]

lemma X_row (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (v : V) : ∑ z, X A v z = 0 := by
  rw [sum_univ_eq v _ (X_diag v)]
  have h1 : ∑ z ∈ ({v} : Finset V)ᶜ, X A v z = ∑ z ∈ ({v} : Finset V)ᶜ, (A v z - un V) := by
    refine sum_congr rfl fun z hz => ?_
    have : v ≠ z := fun h => by simp [h] at hz
    rw [A_eq (A := A) this]; ring
  rw [h1, sum_sub_distrib, ← sum_univ_eq v _ (hA.diag v), hA.row, sum_compl_single_const]
  have := un_mul hV
  linarith

lemma X_row_compl (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (v : V) (S : Finset V) :
    ∑ z ∈ Sᶜ, X A v z = -∑ s ∈ S, X A v s := by
  have := sum_add_sum_compl S (fun z => X A v z)
  rw [X_row hA hV] at this
  linarith

/-- The absolute deviation. -/
noncomputable def Y (A : V → V → ℝ) (i j : V) : ℝ := |X A i j|

lemma Y_symm (hA : IsStoch A) (i j : V) : Y A i j = Y A j i := by unfold Y; rw [X_symm hA]

lemma Y_nonneg (i j : V) : 0 ≤ Y A i j := abs_nonneg _

lemma Y_row (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (v : V) : ∑ z, Y A v z ≤ 2 := by
  have hd : Y A v v = 0 := by simp [Y, X_diag]
  rw [sum_univ_eq v _ hd]
  have hu := un_nonneg hV
  have h1 : ∑ z ∈ ({v} : Finset V)ᶜ, Y A v z ≤ ∑ z ∈ ({v} : Finset V)ᶜ, (A v z + un V) := by
    refine sum_le_sum fun z hz => ?_
    have hvz : v ≠ z := fun h => by simp [h] at hz
    have h2 := hA.nonneg v z
    unfold Y
    rw [abs_le]
    rw [A_eq (A := A) hvz] at h2 ⊢
    constructor <;> linarith
  refine h1.trans ?_
  rw [sum_add_distrib, ← sum_univ_eq v _ (hA.diag v), hA.row, sum_compl_single_const]
  have := un_mul hV
  linarith

lemma Y_col (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (v : V) : ∑ z, Y A z v ≤ 2 := by
  have : ∑ z, Y A z v = ∑ z, Y A v z := sum_congr rfl fun z _ => Y_symm hA z v
  rw [this]
  exact Y_row hA hV v

/-! ### The leaf sums and their recursion -/

/-- Signed sum over the last vertex of a path that ends at `v ∈ S`. -/
noncomputable def L (A : V → V → ℝ) (l : ℕ) (S : Finset V) (v : V) : ℝ :=
  ∑ z ∈ Sᶜ, X A v z * Ph A l (insert z S)

lemma L_zero (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (S : Finset V) (v : V) :
    L A 0 S v = -∑ s ∈ S, X A v s := by
  unfold L
  simp only [Ph_zero, mul_one]
  exact X_row_compl hA hV v S

lemma L_succ (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) (S : Finset V) (v : V) :
    L A (l + 1) S v = -(∑ s ∈ S, X A v s) * Ph A (l + 1) S
      - un V * ((Fintype.card V : ℝ) - S.card - 1 - 2 * l) * L A l S v
      - ∑ z ∈ Sᶜ, X A v z * L A l (insert z S) z := by
  have h1 : ∀ z ∈ Sᶜ, X A v z * Ph A (l + 1) (insert z S)
      = X A v z * Ph A (l + 1) S
        - un V * ((Fintype.card V : ℝ) - S.card - 1 - 2 * l) * (X A v z * Ph A l (insert z S))
        - X A v z * L A l (insert z S) z := by
    intro z hz
    have hzS : z ∉ S := mem_compl.1 hz
    have h2 : ∑ q ∈ (insert z S)ᶜ, A z q * Ph A l (insert q (insert z S))
        = un V * ∑ q ∈ (insert z S)ᶜ, Ph A l (insert q (insert z S)) + L A l (insert z S) z := by
      unfold L
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q hq => ?_
      have : z ≠ q := by
        rintro rfl
        simp at hq
      rw [A_eq (A := A) this]; ring
    have h3 := Ph_delete hA l hzS
    rw [h2, Ph_sum, card_insert_of_notMem hzS] at h3
    push_cast at h3
    rw [h3]
    ring
  unfold L
  rw [sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    X_row_compl hA hV]
  rfl

/-- Majorant for the leaf sums: return of the path to an old vertex. -/
noncomputable def B (A : V → V → ℝ) : ℕ → V → V → ℝ
  | 0 => fun v s => Y A v s
  | l + 1 => fun v s => Y A v s + 1 / 12 * (B A l v s + ∑ z, Y A v z * B A l z s)

/-- Majorant for the leaf sums: return of the path to a new vertex. -/
noncomputable def D (A : V → V → ℝ) : ℕ → V → ℝ
  | 0 => fun _ => 0
  | l + 1 => fun v => 1 / 12 * (D A l v + ∑ z, Y A v z * (B A l z z + D A l z))

lemma B_nonneg (l : ℕ) : ∀ v s, 0 ≤ B A l v s := by
  induction l with
  | zero => exact fun v s => Y_nonneg v s
  | succ l ih =>
    intro v s
    have h1 := Y_nonneg (A := A) v s
    have h2 := ih v s
    have h3 : 0 ≤ ∑ z, Y A v z * B A l z s :=
      sum_nonneg fun z _ => mul_nonneg (Y_nonneg _ _) (ih _ _)
    simp only [B]
    linarith

lemma D_nonneg (l : ℕ) : ∀ v, 0 ≤ D A l v := by
  induction l with
  | zero => exact fun v => le_refl _
  | succ l ih =>
    intro v
    have h2 := ih v
    have h3 : 0 ≤ ∑ z, Y A v z * (B A l z z + D A l z) :=
      sum_nonneg fun z _ => mul_nonneg (Y_nonneg _ _) (add_nonneg (B_nonneg l _ _) (ih _))
    simp only [D]
    linarith

lemma abs_sum_X_le (v : V) (S : Finset V) : |∑ s ∈ S, X A v s| ≤ ∑ s ∈ S, Y A v s :=
  abs_sum_le_sum_abs _ _

/-- Pointwise bound for all leaf sums. -/
lemma L_bound (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (K : ℕ)
    (hK : 2 * K ≤ Fintype.card V)
    (hρ : ∀ l, l < K → P A l ≤ 1 / 12 * P A (l + 1)) :
    ∀ l, l ≤ K → ∀ (S : Finset V) (v : V), v ∈ S →
      |L A l S v| ≤ P A l * (∑ s ∈ S, B A l v s + D A l v) := by
  intro l
  induction l with
  | zero =>
    intro _ S v _
    rw [L_zero hA hV, abs_neg]
    have hP : P A 0 = 1 := Ph_zero _
    rw [hP, one_mul]
    have := abs_sum_X_le (A := A) v S
    simpa [B, D] using this
  | succ l ih =>
    intro hl S v hvS
    have ih1 := ih (by omega)
    have hρl := hρ l (by omega)
    have hP := P_nonneg hA l
    have hP1 := P_nonneg hA (l + 1)
    have hu := un_nonneg hV
    have hN : (2 : ℝ) * (l + 1) ≤ Fintype.card V := by
      have : 2 * (l + 1) ≤ Fintype.card V := by omega
      exact_mod_cast this
    have hS1 : (1 : ℝ) ≤ S.card := by
      exact_mod_cast card_pos.2 ⟨v, hvS⟩
    have hS2 : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
    have hum := un_mul hV
    have hc : |un V * ((Fintype.card V : ℝ) - S.card - 1 - 2 * l)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : 0 ≤ un V * ((Fintype.card V : ℝ) - S.card - 1 - 2 * l
            + ((Fintype.card V : ℝ) - 1)) := by
          apply mul_nonneg hu; linarith
        linarith
      · have : 0 ≤ un V * (((Fintype.card V : ℝ) - 1)
            - ((Fintype.card V : ℝ) - S.card - 1 - 2 * l)) := by
          apply mul_nonneg hu; linarith
        linarith
    have t1 : |(∑ s ∈ S, X A v s) * Ph A (l + 1) S| ≤ P A (l + 1) * ∑ s ∈ S, Y A v s := by
      rw [abs_mul, abs_of_nonneg (Ph_nonneg hA _ _), mul_comm]
      exact mul_le_mul (Ph_le_P hA _ _) (abs_sum_X_le v S) (abs_nonneg _) hP1
    have t2 : |un V * ((Fintype.card V : ℝ) - S.card - 1 - 2 * l) * L A l S v|
        ≤ 1 / 12 * P A (l + 1) * (∑ s ∈ S, B A l v s + D A l v) := by
      have hR : 0 ≤ ∑ s ∈ S, B A l v s + D A l v :=
        add_nonneg (sum_nonneg fun s _ => B_nonneg l _ _) (D_nonneg l _)
      rw [abs_mul]
      calc _ ≤ 1 * |L A l S v| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ = |L A l S v| := one_mul _
        _ ≤ P A l * (∑ s ∈ S, B A l v s + D A l v) := ih1 S v hvS
        _ ≤ _ := mul_le_mul_of_nonneg_right hρl hR
    have t3 : |∑ z ∈ Sᶜ, X A v z * L A l (insert z S) z|
        ≤ 1 / 12 * P A (l + 1) * ∑ z, Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z) := by
      have hnn : ∀ z, 0 ≤ Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z) := fun z =>
        mul_nonneg (Y_nonneg _ _) (add_nonneg (add_nonneg
          (sum_nonneg fun s _ => B_nonneg l _ _) (B_nonneg l _ _)) (D_nonneg l _))
      calc |∑ z ∈ Sᶜ, X A v z * L A l (insert z S) z|
          ≤ ∑ z ∈ Sᶜ, |X A v z * L A l (insert z S) z| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ Sᶜ, P A l * (Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z)) := by
            refine sum_le_sum fun z hz => ?_
            have hzS : z ∉ S := mem_compl.1 hz
            have h := ih1 (insert z S) z (mem_insert_self _ _)
            rw [sum_insert hzS] at h
            rw [abs_mul]
            have h2 := mul_le_mul_of_nonneg_left h (abs_nonneg (X A v z))
            refine h2.trans (le_of_eq ?_)
            unfold Y
            ring
        _ ≤ ∑ z, P A l * (Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z)) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => mul_nonneg hP (hnn z)
        _ = P A l * ∑ z, Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z) := by
            rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right hρl (sum_nonneg fun z _ => hnn z)
    have hfin : P A (l + 1) * (∑ s ∈ S, B A (l + 1) v s + D A (l + 1) v)
        = P A (l + 1) * ∑ s ∈ S, Y A v s
          + 1 / 12 * P A (l + 1) * (∑ s ∈ S, B A l v s + D A l v)
          + 1 / 12 * P A (l + 1) * ∑ z, Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z) := by
      have e1 : ∑ s ∈ S, ∑ z, Y A v z * B A l z s = ∑ z, Y A v z * ∑ s ∈ S, B A l z s := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
      have e2 : ∑ z, Y A v z * (∑ s ∈ S, B A l z s + B A l z z + D A l z)
          = ∑ z, Y A v z * ∑ s ∈ S, B A l z s + ∑ z, Y A v z * (B A l z z + D A l z) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun z _ => by ring
      have e3 : ∑ s ∈ S, B A (l + 1) v s = ∑ s ∈ S, Y A v s
          + 1 / 12 * (∑ s ∈ S, B A l v s + ∑ s ∈ S, ∑ z, Y A v z * B A l z s) := by
        simp only [B]
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
      have e4 : D A (l + 1) v = 1 / 12 * (D A l v + ∑ z, Y A v z * (B A l z z + D A l z)) := rfl
      rw [e3, e4, e2, e1]
      ring
    rw [hfin, L_succ hA hV]
    have b1 := abs_le.1 t1
    have b2 := abs_le.1 t2
    have b3 := abs_le.1 t3
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-! ### Bounds for the majorants -/

/-- Squared deviation, summed over ordered pairs. -/
noncomputable def tau (A : V → V → ℝ) : ℝ := ∑ v, ∑ z, Y A v z ^ 2

lemma tau_nonneg : 0 ≤ tau A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma B_row (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    ∀ v, ∑ s, B A l v s ≤ 8 / 3 := by
  induction l with
  | zero => intro v; have := Y_row hA hV v; simp only [B]; linarith
  | succ l ih =>
    intro v
    simp only [B]
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_comm (γ := V)]
    have h1 : ∑ z, ∑ s, Y A v z * B A l z s ≤ ∑ z, Y A v z * (8 / 3) := by
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih z) (Y_nonneg _ _)
    rw [← sum_mul] at h1
    have h2 := Y_row hA hV v
    have h3 := ih v
    linarith

lemma B_col (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    ∀ s, ∑ v, B A l v s ≤ 8 / 3 := by
  induction l with
  | zero => intro s; have := Y_col hA hV s; simp only [B]; linarith
  | succ l ih =>
    intro s
    simp only [B]
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_comm (γ := V)]
    have h1 : ∑ z, ∑ v, Y A v z * B A l z s ≤ ∑ z, 2 * B A l z s := by
      refine sum_le_sum fun z _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (Y_col hA hV z) (B_nonneg l _ _)
    rw [← mul_sum] at h1
    have h2 := Y_col hA hV s
    have h3 := ih s
    linarith

/-- A path of two deviation edges closed up by a kernel with bounded row and column sums. -/
lemma triple_le (M : V → V → ℝ) (hM : ∀ i j, 0 ≤ M i j) (β : ℝ)
    (hr : ∀ i, ∑ j, M i j ≤ β) (hc : ∀ j, ∑ i, M i j ≤ β) :
    ∑ v, ∑ z, ∑ s, Y A v z * Y A z s * M s v ≤ β * tau A := by
  have h1 : ∑ v, ∑ z, ∑ s, Y A v z * Y A z s * M s v
      ≤ ∑ v, ∑ z, ∑ s, (1 / 2 * (Y A v z ^ 2 * M s v) + 1 / 2 * (Y A z s ^ 2 * M s v)) := by
    refine sum_le_sum fun v _ => sum_le_sum fun z _ => sum_le_sum fun s _ => ?_
    have := mul_nonneg (sq_nonneg (Y A v z - Y A z s)) (hM s v)
    nlinarith
  refine h1.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have h2 : ∑ v, ∑ z, Y A v z ^ 2 * ∑ s, M s v ≤ ∑ v, ∑ z, Y A v z ^ 2 * β :=
    sum_le_sum fun v _ => sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hc v) (sq_nonneg _)
  have h3 : ∑ v, ∑ z, ∑ s, Y A z s ^ 2 * M s v = ∑ z, ∑ s, Y A z s ^ 2 * ∑ v, M s v := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm
  have h4 : ∑ z, ∑ s, Y A z s ^ 2 * ∑ v, M s v ≤ ∑ z, ∑ s, Y A z s ^ 2 * β :=
    sum_le_sum fun z _ => sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hr s) (sq_nonneg _)
  have h5 : ∑ v, ∑ z, Y A v z ^ 2 * β = β * tau A := by
    unfold tau
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z _ => mul_comm _ _
  rw [h3]
  rw [h5] at h2 h4
  linarith

/-- The pairing of the deviation with the majorant. -/
noncomputable def theta (A : V → V → ℝ) (l : ℕ) : ℝ := ∑ v, ∑ z, Y A v z * B A l z v

noncomputable def trB (A : V → V → ℝ) (l : ℕ) : ℝ := ∑ z, B A l z z

noncomputable def sD (A : V → V → ℝ) (l : ℕ) : ℝ := ∑ z, D A l z

lemma triple_B (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    ∑ v, ∑ z, ∑ s, Y A v z * Y A z s * B A l s v ≤ 8 / 3 * tau A :=
  triple_le _ (B_nonneg l) _ (B_row hA hV l) (B_col hA hV l)

lemma theta_le (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    theta A l ≤ 4 / 3 * tau A := by
  have ht := tau_nonneg (A := A)
  induction l with
  | zero =>
    have : theta A 0 = tau A := by
      unfold theta tau
      refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
      simp only [B]
      rw [Y_symm hA z v]; ring
    linarith
  | succ l ih =>
    have h : theta A (l + 1) = tau A + 1 / 12 * (theta A l
        + ∑ v, ∑ z, ∑ s, Y A v z * Y A z s * B A l s v) := by
      unfold theta tau
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      have e : ∑ s, Y A v z * Y A z s * B A l s v = Y A v z * ∑ s, Y A z s * B A l s v := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [e]
      simp only [B]
      rw [Y_symm hA z v]
      ring
    have := triple_B hA hV l
    linarith

lemma trB_le (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    trB A l ≤ 4 / 33 * tau A := by
  have ht := tau_nonneg (A := A)
  have hd : ∀ z, Y A z z = 0 := fun z => by simp [Y, X_diag]
  induction l with
  | zero =>
    have : trB A 0 = 0 := by
      unfold trB
      simp only [B, hd, sum_const_zero]
    linarith
  | succ l ih =>
    have h : trB A (l + 1) = 1 / 12 * (trB A l + theta A l) := by
      unfold trB theta
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [B, hd]
      ring
    have := theta_le hA hV l
    linarith

lemma sD_le (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    sD A l ≤ 8 / 297 * tau A := by
  have ht := tau_nonneg (A := A)
  induction l with
  | zero =>
    have : sD A 0 = 0 := by simp [sD, D]
    linarith
  | succ l ih =>
    have h : sD A (l + 1) = 1 / 12 * (sD A l + ∑ z, (∑ v, Y A v z) * (B A l z z + D A l z)) := by
      unfold sD
      simp only [D]
      rw [← mul_sum, sum_add_distrib, sum_comm (γ := V)]
      simp only [sum_mul]
    have h2 : ∑ z, (∑ v, Y A v z) * (B A l z z + D A l z) ≤ 2 * (trB A l + sD A l) := by
      unfold trB sD
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Y_col hA hV z)
        (add_nonneg (B_nonneg _ _ _) (D_nonneg _ _))
    have := trB_le hA hV l
    linarith

/-! ### The linear functionals -/

noncomputable def E (A : V → V → ℝ) (l : ℕ) : ℝ := ∑ v, L A l {v} v

noncomputable def Q (A : V → V → ℝ) (l : ℕ) : ℝ :=
  ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, X A v z * L A l (insert z {v}) z

noncomputable def Sq (A : V → V → ℝ) (l : ℕ) : ℝ :=
  ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, X A v z ^ 2 * Ph A l (insert z {v})

noncomputable def C (A : V → V → ℝ) (l : ℕ) : ℝ :=
  ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, X A v z *
    ∑ q ∈ (insert z {v} : Finset V)ᶜ, X A z q * L A l (insert q (insert z {v})) q

lemma E_zero (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) : E A 0 = 0 := by
  unfold E
  refine sum_eq_zero fun v _ => ?_
  rw [L_zero hA hV, sum_singleton, X_diag, neg_zero]

lemma E_succ (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    E A (l + 1) = -(un V * ((Fintype.card V : ℝ) - 2 - 2 * l) * E A l) - Q A l := by
  unfold E Q
  rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [L_succ hA hV, sum_singleton, X_diag, card_singleton]
  push_cast
  ring

lemma Q_zero (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) : Q A 0 = -Sq A 0 := by
  unfold Q Sq
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hzv : z ∉ ({v} : Finset V) := mem_compl.1 hz
  rw [L_zero hA hV, sum_insert hzv, sum_singleton, X_diag, Ph_zero, X_symm hA z v]
  ring

lemma Q_succ (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    Q A (l + 1) = -Sq A (l + 1) - un V * ((Fintype.card V : ℝ) - 3 - 2 * l) * Q A l - C A l := by
  unfold Q Sq C
  rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hzv : z ∉ ({v} : Finset V) := mem_compl.1 hz
  rw [L_succ hA hV, sum_insert hzv, sum_singleton, X_diag, card_insert_of_notMem hzv,
    card_singleton, X_symm hA z v]
  push_cast
  ring

lemma E_one (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) : E A 1 = Sq A 0 := by
  have := E_succ hA hV 0
  rw [E_zero hA hV, Q_zero hA hV] at this
  simpa using this

lemma E_two (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ) :
    E A (l + 2) = Sq A (l + 1)
      + un V ^ 2 * ((Fintype.card V : ℝ) - 4 - 2 * l) * ((Fintype.card V : ℝ) - 2 - 2 * l) * E A l
      + un V * (2 * (Fintype.card V : ℝ) - 7 - 4 * l) * Q A l + C A l := by
  have h1 := E_succ hA hV (l + 1)
  have h2 := E_succ hA hV l
  have h3 := Q_succ hA hV l
  rw [h2, h3] at h1
  rw [show l + 2 = l + 1 + 1 from rfl, h1]
  push_cast
  ring

lemma sum_compl_le (S : Finset V) (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ z ∈ Sᶜ, f z ≤ ∑ z, f z :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hf z

lemma Q_bound (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ)
    (hL : ∀ (S : Finset V) (v : V), v ∈ S →
      |L A l S v| ≤ P A l * (∑ s ∈ S, B A l v s + D A l v)) :
    |Q A l| ≤ P A l * (484 / 297 * tau A) := by
  have hP := P_nonneg hA l
  have hY : ∀ v z, 0 ≤ Y A v z * (B A l z z + B A l z v + D A l z) := fun v z =>
    mul_nonneg (Y_nonneg _ _) (add_nonneg (add_nonneg (B_nonneg _ _ _) (B_nonneg _ _ _))
      (D_nonneg _ _))
  have h1 : |Q A l| ≤ ∑ v, ∑ z, P A l * (Y A v z * (B A l z z + B A l z v + D A l z)) := by
    unfold Q
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum fun z hz => ?_)
      (sum_compl_le {v} _ fun z => mul_nonneg hP (hY v z))
    have hzv : z ∉ ({v} : Finset V) := mem_compl.1 hz
    have h := hL (insert z {v}) z (mem_insert_self _ _)
    rw [sum_insert hzv, sum_singleton] at h
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg (X A v z))).trans (le_of_eq ?_)
    unfold Y
    ring
  have h2 : ∑ v, ∑ z, Y A v z * (B A l z z + B A l z v + D A l z)
      = ∑ z, (∑ v, Y A v z) * (B A l z z + D A l z) + theta A l := by
    unfold theta
    simp only [sum_mul]
    rw [sum_comm (γ := V) (f := fun z v => Y A v z * (B A l z z + D A l z)), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by ring
  have h3 : ∑ z, (∑ v, Y A v z) * (B A l z z + D A l z) ≤ 2 * (trB A l + sD A l) := by
    unfold trB sD
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Y_col hA hV z)
      (add_nonneg (B_nonneg _ _ _) (D_nonneg _ _))
  simp only [← mul_sum] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hP)
  rw [h2]
  have := theta_le hA hV l
  have := trB_le hA hV l
  have := sD_le hA hV l
  linarith

lemma C_bound (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) (l : ℕ)
    (hL : ∀ (S : Finset V) (v : V), v ∈ S →
      |L A l S v| ≤ P A l * (∑ s ∈ S, B A l v s + D A l v)) :
    |C A l| ≤ P A l * (1760 / 297 * tau A) := by
  have hP := P_nonneg hA l
  have hB : ∀ v z q, 0 ≤ B A l q q + B A l q z + B A l q v + D A l q := fun v z q =>
    add_nonneg (add_nonneg (add_nonneg (B_nonneg _ _ _) (B_nonneg _ _ _)) (B_nonneg _ _ _))
      (D_nonneg _ _)
  have hY : ∀ v z q, 0 ≤ Y A z q * (B A l q q + B A l q z + B A l q v + D A l q) := fun v z q =>
    mul_nonneg (Y_nonneg _ _) (hB v z q)
  have h1 : |C A l| ≤ ∑ v, ∑ z, P A l * (Y A v z *
      ∑ q, Y A z q * (B A l q q + B A l q z + B A l q v + D A l q)) := by
    unfold C
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum fun z hz => ?_)
      (sum_compl_le {v} _ fun z => mul_nonneg hP (mul_nonneg (Y_nonneg v z)
        (sum_nonneg fun q _ => hY v z q)))
    have hzv : z ∉ ({v} : Finset V) := mem_compl.1 hz
    have h : |∑ q ∈ (insert z {v} : Finset V)ᶜ, X A z q * L A l (insert q (insert z {v})) q|
        ≤ P A l * ∑ q, Y A z q * (B A l q q + B A l q z + B A l q v + D A l q) := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum fun q hq => ?_)
        (sum_compl_le (insert z {v}) _ fun q => mul_nonneg hP (hY v z q))
      have hqz : q ∉ (insert z {v} : Finset V) := mem_compl.1 hq
      have h := hL (insert q (insert z {v})) q (mem_insert_self _ _)
      rw [sum_insert hqz, sum_insert hzv, sum_singleton] at h
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left h (abs_nonneg (X A z q))).trans (le_of_eq ?_)
      unfold Y
      ring
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg (X A v z))).trans (le_of_eq ?_)
    unfold Y
    ring
  have h2 : ∑ v, ∑ z, Y A v z * ∑ q, Y A z q * (B A l q q + B A l q z + B A l q v + D A l q)
      = ∑ v, ∑ z, ∑ q, Y A v z * Y A z q * B A l q v
        + ∑ z, (∑ v, Y A v z) * ∑ q, Y A z q * (B A l q q + B A l q z + D A l q) := by
    simp only [sum_mul]
    rw [sum_comm (γ := V)
      (f := fun z v => Y A v z * ∑ q, Y A z q * (B A l q q + B A l q z + D A l q)),
      ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  have h3 : ∑ z, (∑ v, Y A v z) * ∑ q, Y A z q * (B A l q q + B A l q z + D A l q)
      ≤ 2 * ∑ z, ∑ q, Y A z q * (B A l q q + B A l q z + D A l q) := by
    rw [mul_sum]
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Y_col hA hV z) ?_
    exact sum_nonneg fun q _ => mul_nonneg (Y_nonneg _ _)
      (add_nonneg (add_nonneg (B_nonneg _ _ _) (B_nonneg _ _ _)) (D_nonneg _ _))
  have h4 : ∑ z, ∑ q, Y A z q * (B A l q q + B A l q z + D A l q)
      = ∑ q, (∑ z, Y A z q) * (B A l q q + D A l q) + theta A l := by
    unfold theta
    simp only [sum_mul]
    rw [sum_comm (γ := V) (f := fun q z => Y A z q * (B A l q q + D A l q)), ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  have h5 : ∑ q, (∑ z, Y A z q) * (B A l q q + D A l q) ≤ 2 * (trB A l + sD A l) := by
    unfold trB sD
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Y_col hA hV z)
      (add_nonneg (B_nonneg _ _ _) (D_nonneg _ _))
  simp only [← mul_sum] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hP)
  rw [h2]
  have := triple_B hA hV l
  have := theta_le hA hV l
  have := trB_le hA hV l
  have := sD_le hA hV l
  linarith

/-! ### Extension bounds -/

/-- The weighted count of `(l+1)`-matchings by its edges. -/
lemma P_succ (hA : IsStoch A) (l : ℕ) :
    ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, A v z * Ph A l (insert z {v}) = 2 * ((l : ℝ) + 1) * P A (l + 1) := by
  have h1 : ∀ v : V, ∑ z ∈ ({v} : Finset V)ᶜ, A v z * Ph A l (insert z {v})
      = P A (l + 1) - Ph A (l + 1) {v} := by
    intro v
    have := Ph_delete hA l (notMem_empty v)
    rw [insert_empty_eq] at this
    unfold P
    rw [this]; ring
  have h2 := Ph_sum (A := A) (l + 1) ∅
  simp only [compl_empty, card_empty, insert_empty_eq] at h2
  rw [sum_congr rfl fun v _ => h1 v, sum_sub_distrib, h2, sum_const, card_univ, nsmul_eq_mul]
  unfold P
  push_cast
  ring

lemma Ph_single_sum (l : ℕ) :
    ∑ v, Ph A l ({v} : Finset V) = ((Fintype.card V : ℝ) - 2 * l) * P A l := by
  have h2 := Ph_sum (A := A) l ∅
  simp only [compl_empty, card_empty, insert_empty_eq] at h2
  rw [h2]
  unfold P
  push_cast
  ring

lemma Ph_pair_sum (l : ℕ) :
    ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, Ph A l (insert z {v})
      = ((Fintype.card V : ℝ) - 1 - 2 * l) * ((Fintype.card V : ℝ) - 2 * l) * P A l := by
  simp only [Ph_sum, card_singleton]
  rw [← mul_sum, Ph_single_sum]
  push_cast
  ring

lemma Ph_pair_ge (hA : IsStoch A) (l : ℕ) {v z : V} (hz : z ∉ ({v} : Finset V)) :
    Ph A l {v} + Ph A l {z} - P A l ≤ Ph A l (insert z {v}) := by
  rcases l with _ | l
  · simp [Ph_zero, P]
  have h1 := Ph_delete hA l hz
  have h2 := Ph_delete hA l (notMem_empty z)
  rw [insert_empty_eq] at h2
  have h3 : ∑ q ∈ (insert z {v} : Finset V)ᶜ, A z q * Ph A l (insert q (insert z {v}))
      ≤ ∑ q ∈ ({z} : Finset V)ᶜ, A z q * Ph A l (insert q {z}) := by
    refine le_trans (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (Ph_anti hA l (insert_subset_insert q (insert_subset_insert z (empty_subset {v}))))
      (hA.nonneg z q)) ?_
    rw [insert_empty_eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
      mul_nonneg (hA.nonneg z q) (Ph_nonneg hA l _)
    exact compl_subset_compl.2 (singleton_subset_iff.2 (mem_insert_self _ _))
  unfold P
  linarith

lemma extension (hA : IsStoch A) (l : ℕ) :
    ((Fintype.card V : ℝ) - 4 * l) * P A l ≤ 2 * ((l : ℝ) + 1) * P A (l + 1) := by
  rw [← P_succ hA l]
  have h1 : ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, A v z * (Ph A l {v} + Ph A l {z} - P A l)
      ≤ ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, A v z * Ph A l (insert z {v}) :=
    sum_le_sum fun v _ => sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (Ph_pair_ge hA l (mem_compl.1 hz)) (hA.nonneg v z)
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ v : V, ∑ z ∈ ({v} : Finset V)ᶜ, A v z * (Ph A l {v} + Ph A l {z} - P A l)
      = Ph A l {v} + ∑ z, A v z * Ph A l {z} - P A l := by
    intro v
    rw [← sum_univ_eq v (fun z => A v z * (Ph A l {v} + Ph A l {z} - P A l))
      (by rw [hA.diag, zero_mul])]
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hA.row, one_mul]
  have h3 : ∑ v, ∑ z, A v z * Ph A l ({z} : Finset V) = ∑ z, Ph A l ({z} : Finset V) := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, sum_congr rfl fun v _ => hA.symm v z, hA.row, one_mul]
  rw [sum_congr rfl fun v _ => h2 v, sum_sub_distrib, sum_add_distrib, h3, Ph_single_sum,
    sum_const, card_univ, nsmul_eq_mul]
  ring

lemma P_ratio (hA : IsStoch A) (l : ℕ) (h : 24 * (l + 1) + 4 * l ≤ Fintype.card V) :
    P A l ≤ 1 / 12 * P A (l + 1) := by
  have h1 := extension hA l
  have h2 : (24 : ℝ) * (l + 1) ≤ (Fintype.card V : ℝ) - 4 * l := by
    have : (24 : ℝ) * (l + 1) + 4 * l ≤ Fintype.card V := by exact_mod_cast h
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (P_nonneg hA l)
  have h4 : (0 : ℝ) < l + 1 := by positivity
  have h5 : ((l : ℝ) + 1) * (24 * P A l) ≤ (l + 1) * (2 * P A (l + 1)) := by linarith
  have h6 := le_of_mul_le_mul_left h5 h4
  linarith

lemma P_pos (hA : IsStoch A) : ∀ l : ℕ, 4 * l < Fintype.card V + 4 → 0 < P A l := by
  intro l
  induction l with
  | zero => intro _; unfold P; rw [Ph_zero]; exact one_pos
  | succ l ih =>
    intro hl
    have h1 := extension hA l
    have h2 := ih (by omega)
    have h3 : (0 : ℝ) < (Fintype.card V : ℝ) - 4 * l := by
      have : 4 * l < Fintype.card V := by omega
      have : (4 : ℝ) * l < Fintype.card V := by exact_mod_cast this
      linarith
    have h4 := mul_pos h3 h2
    have h5 : (0 : ℝ) < 2 * ((l : ℝ) + 1) := by positivity
    have h6 : 0 < 2 * ((l : ℝ) + 1) * P A (l + 1) := lt_of_lt_of_le h4 h1
    exact lt_of_mul_lt_mul_left (by simpa using h6) h5.le

lemma Ph_pair_lower (hA : IsStoch A) (l : ℕ) (h : P A l ≤ 1 / 12 * P A (l + 1)) {v z : V}
    (hz : z ∉ ({v} : Finset V)) : 5 / 6 * P A (l + 1) ≤ Ph A (l + 1) (insert z {v}) := by
  have step : ∀ (S : Finset V) (y : V), y ∉ S →
      Ph A (l + 1) S - P A l ≤ Ph A (l + 1) (insert y S) := by
    intro S y hy
    have h1 := Ph_delete hA l hy
    have h2 : ∑ q ∈ (insert y S)ᶜ, A y q * Ph A l (insert q (insert y S)) ≤ P A l := by
      calc _ ≤ ∑ q ∈ (insert y S)ᶜ, A y q * P A l :=
            sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (Ph_le_P hA l _) (hA.nonneg y q)
        _ ≤ ∑ q, A y q * P A l :=
            sum_compl_le _ _ fun q => mul_nonneg (hA.nonneg y q) (P_nonneg hA l)
        _ = P A l := by rw [← sum_mul, hA.row, one_mul]
    linarith
  have h1 := step ∅ v (notMem_empty v)
  have h2 := step {v} z hz
  rw [insert_empty_eq] at h1
  have h3 : P A (l + 1) = Ph A (l + 1) ∅ := rfl
  linarith

lemma tau_eq : tau A = ∑ v, ∑ z ∈ ({v} : Finset V)ᶜ, X A v z ^ 2 := by
  unfold tau
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_univ_eq v (fun z => X A v z ^ 2) (by rw [X_diag]; norm_num)]
  exact sum_congr rfl fun z _ => by unfold Y; rw [sq_abs]

lemma Sq_zero : Sq A 0 = tau A := by
  rw [tau_eq]
  unfold Sq
  simp only [Ph_zero, mul_one]

lemma Sq_lower (hA : IsStoch A) (l : ℕ) (h : P A l ≤ 1 / 12 * P A (l + 1)) :
    5 / 6 * P A (l + 1) * tau A ≤ Sq A (l + 1) := by
  rw [tau_eq]
  unfold Sq
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Ph_pair_lower hA l h (mem_compl.1 hz)) (sq_nonneg _)

/-- The functional `E` is nonnegative, and positive away from the uniform matrix. -/
lemma E_pos (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) : ∀ m : ℕ,
    28 * m ≤ Fintype.card V + 32 →
      0 ≤ E A m ∧ (1 ≤ m → 0 < tau A → 0 < E A m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have ht := tau_nonneg (A := A)
  rcases m with _ | _ | l
  · exact ⟨(E_zero hA hV).ge, fun h => absurd h (by omega)⟩
  · rw [zero_add, E_one hA hV, Sq_zero]
    exact ⟨ht, fun _ h => h⟩
  · have hEl := (ih l (by omega) (by omega)).1
    have hcard : 28 * l + 24 ≤ Fintype.card V := by omega
    have hρ : ∀ j, j < l + 1 → P A j ≤ 1 / 12 * P A (j + 1) := fun j hj =>
      P_ratio hA j (by omega)
    have hL := L_bound hA hV (l + 1) (by omega) hρ l (by omega)
    have hQ := Q_bound hA hV l hL
    have hC := C_bound hA hV l hL
    have hρl := hρ l (by omega)
    have hS := Sq_lower hA l hρl
    have hP1 : 0 < P A (l + 1) := P_pos hA (l + 1) (by omega)
    have hu := un_nonneg hV
    have hum := un_mul hV
    have hc : (28 : ℝ) * l + 24 ≤ Fintype.card V := by exact_mod_cast hcard
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hcoef : |un V * (2 * (Fintype.card V : ℝ) - 7 - 4 * l)| ≤ 2 := by
      rw [abs_le]
      constructor
      · have : 0 ≤ un V * (2 * (Fintype.card V : ℝ) - 7 - 4 * l) :=
          mul_nonneg hu (by linarith)
        linarith
      · have : 0 ≤ un V * (2 * ((Fintype.card V : ℝ) - 1)
            - (2 * (Fintype.card V : ℝ) - 7 - 4 * l)) := mul_nonneg hu (by linarith)
        linarith
    have hQ2 : |un V * (2 * (Fintype.card V : ℝ) - 7 - 4 * l) * Q A l|
        ≤ 2 * (P A l * (484 / 297 * tau A)) := by
      rw [abs_mul]
      exact mul_le_mul hcoef hQ (abs_nonneg _) (by norm_num)
    have hfirst : 0 ≤ un V ^ 2 * ((Fintype.card V : ℝ) - 4 - 2 * l)
        * ((Fintype.card V : ℝ) - 2 - 2 * l) * E A l := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_) hEl <;> linarith
    have hPt : P A l * tau A ≤ 1 / 12 * P A (l + 1) * tau A :=
      mul_le_mul_of_nonneg_right hρl ht
    have hE := E_two hA hV l
    have q1 := (abs_le.1 hQ2).1
    have q2 := (abs_le.1 hC).1
    have hmain : 1 / 20 * (P A (l + 1) * tau A) ≤ E A (l + 2) := by
      rw [hE]
      nlinarith [mul_nonneg hP1.le ht]
    refine ⟨le_trans (mul_nonneg (by norm_num) (mul_nonneg hP1.le ht)) hmain, fun _ hτ => ?_⟩
    exact lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos hP1 hτ)) hmain

/-- Comparison of consecutive matching sums. -/
lemma P_step (hA : IsStoch A) (l : ℕ) :
    2 * ((l : ℝ) + 1) * P A (l + 1) = E A l
      + un V * (((Fintype.card V : ℝ) - 1 - 2 * l) * ((Fintype.card V : ℝ) - 2 * l)) * P A l := by
  rw [← P_succ hA l, mul_assoc, ← Ph_pair_sum]
  unfold E L
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have : v ≠ z := fun h => by simp [h] at hz
  rw [A_eq (A := A) this]
  ring

/-- The uniform matrix. -/
noncomputable def unif (V : Type*) [Fintype V] [DecidableEq V] (i j : V) : ℝ :=
  if i = j then 0 else un V

lemma unif_isStoch (hV : 2 ≤ Fintype.card V) : IsStoch (unif V) where
  symm := fun i j => by
    unfold unif
    by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  diag := fun i => by simp [unif]
  nonneg := fun i j => by
    unfold unif
    split_ifs
    · exact le_refl _
    · exact un_nonneg hV
  row := fun i => by
    rw [sum_univ_eq i _ (by simp [unif])]
    have : ∑ z ∈ ({i} : Finset V)ᶜ, unif V i z = ∑ _z ∈ ({i} : Finset V)ᶜ, un V := by
      refine sum_congr rfl fun z hz => ?_
      have : i ≠ z := fun h => by simp [h] at hz
      unfold unif
      rw [ite_eq_right this]
    rw [this, sum_compl_single_const]
    have := un_mul hV
    linarith

lemma X_unif (i j : V) : X (unif V) i j = 0 := by
  unfold X unif
  by_cases h : i = j
  · simp [h]
  · simp [h]

lemma E_unif (l : ℕ) : E (unif V) l = 0 := by
  unfold E L
  simp [X_unif]

lemma tau_pos_of_ne (hA : IsStoch A) (h : A ≠ unif V) : 0 < tau A := by
  rcases (tau_nonneg (A := A)).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply h
    funext i j
    unfold tau at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun v _ => sum_nonneg fun z _ =>
      sq_nonneg (Y A v z)).1 h1.symm i (mem_univ i)
    have h3 := (sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (Y A i z)).1 h2 j (mem_univ j)
    have h4 : X A i j = 0 := by
      have : Y A i j = 0 := by simpa using h3
      exact abs_eq_zero.1 this
    unfold unif
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij, hA.diag]
    · rw [ite_eq_right hij, A_eq (A := A) hij, h4, add_zero]

/-- Comparison with the uniform matrix for all symmetric doubly stochastic matrices with zero
diagonal. -/
theorem P_compare (hA : IsStoch A) (hV : 2 ≤ Fintype.card V) : ∀ k : ℕ,
    2 * k ≤ Fintype.card V → 28 * k ≤ Fintype.card V + 60 →
      P (unif V) k ≤ P A k ∧ (2 ≤ k → A ≠ unif V → P (unif V) k < P A k) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    unfold P
    rw [Ph_zero, Ph_zero]
    exact ⟨le_refl _, fun h => absurd h (by omega)⟩
  | succ k ih =>
    intro h1 h2
    have ih1 := (ih (by omega) (by omega)).1
    have hE := E_pos hA hV k (by omega)
    have s1 := P_step hA k
    have s2 := P_step (unif_isStoch hV) k
    rw [E_unif, zero_add] at s2
    have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hN : (2 : ℝ) * (k + 1) ≤ Fintype.card V := by exact_mod_cast h1
    have hc : 0 ≤ un V * (((Fintype.card V : ℝ) - 1 - 2 * k) * ((Fintype.card V : ℝ) - 2 * k)) := by
      refine mul_nonneg (un_nonneg hV) (mul_nonneg ?_ ?_) <;> linarith
    have hmul := mul_le_mul_of_nonneg_left ih1 hc
    refine ⟨?_, fun hk2 hne => ?_⟩
    · refine le_of_mul_le_mul_left ?_ hk
      linarith [hE.1]
    · refine lt_of_mul_lt_mul_left ?_ hk.le
      linarith [hE.2 (by omega) (tau_pos_of_ne hA hne)]

/-- Closed form of the uniform value. -/
theorem P_unif (hV : 2 ≤ Fintype.card V) : ∀ k : ℕ, 2 * k ≤ Fintype.card V →
    P (unif V) k * ((2 ^ k * k.factorial * (Fintype.card V - 2 * k).factorial : ℕ) : ℝ)
      = ((Fintype.card V).factorial : ℝ) * un V ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold P
    rw [Ph_zero]
    simp
  | succ k ih =>
    intro h
    have ih1 := ih (by omega)
    have s2 := P_step (unif_isStoch hV) k
    rw [E_unif, zero_add] at s2
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 * (k + 1) := ⟨Fintype.card V - 2 * (k + 1), by omega⟩
    have e1 : Fintype.card V - 2 * k = m + 1 + 1 := by omega
    have e2 : Fintype.card V - 2 * (k + 1) = m := by omega
    have hcast : (Fintype.card V : ℝ) = m + 2 * (k + 1) := by exact_mod_cast hm
    rw [e1, Nat.factorial_succ, Nat.factorial_succ] at ih1
    rw [e2, Nat.factorial_succ, pow_succ, pow_succ, ← mul_assoc ((Fintype.card V).factorial : ℝ),
      ← ih1]
    rw [hcast] at s2
    push_cast at s2 ⊢
    linear_combination (2 ^ k * (k.factorial : ℝ) * (m.factorial : ℝ)) * s2

/-! ### The perfect matching polytope and the main theorems -/

/-- `haf_k(B)`: the sum, over all `k`-matchings of `K_{2n}`, of the product of the entries. -/
noncomputable def haf {n : ℕ} (k : ℕ) (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : ℝ :=
  ∑ M ∈ matchings (univ : Finset (Fin (2 * n))) k, ∏ e ∈ M, weight B e

/-- Symmetric permutation matrices with zero diagonal. -/
def PermMat (n : ℕ) : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :=
  {B | ∃ σ : Equiv.Perm (Fin (2 * n)), (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧
    ∀ i j, B i j = if σ i = j then 1 else 0}

/-- Friedland's polytope `Ψ_{2n}`: the convex hull of `PermMat n`. -/
def Psi (n : ℕ) : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) := convexHull ℝ (PermMat n)

/-- The matrix `A(K_{2n}) / (2n - 1)`. -/
noncomputable def U (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j => if i = j then 0 else 1 / (2 * (n : ℝ) - 1)

lemma U_eq (n : ℕ) : U n = unif (Fin (2 * n)) := by
  funext i j
  simp only [U, unif, un, Fintype.card_fin]
  push_cast
  rfl

lemma haf_eq {n : ℕ} (k : ℕ) (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : haf k B = P B k := by
  unfold haf P Ph H
  rw [compl_empty]

lemma convex_isStoch (V : Type*) [Fintype V] : Convex ℝ {A : V → V → ℝ | IsStoch A} := by
  intro x hx y hy a b ha hb hab
  have hx' : IsStoch x := hx
  have hy' : IsStoch y := hy
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hx'.symm, hy'.symm]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hx'.diag, hy'.diag]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx'.nonneg i j)) (mul_nonneg hb (hy'.nonneg i j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx'.row, hy'.row, mul_one, mul_one, hab]

lemma permMat_isStoch {n : ℕ} {B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hB : B ∈ PermMat n) :
    IsStoch B := by
  obtain ⟨σ, h1, h2, h3⟩ := hB
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [h3, h3]
    by_cases h : σ i = j
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, h1])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h', h1]))]
  · rw [h3, ite_eq_right (h2 i)]
  · rw [h3]; split_ifs <;> norm_num
  · rw [sum_congr rfl fun j _ => h3 i j]
    simp

lemma psi_isStoch {n : ℕ} {B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hB : B ∈ Psi n) :
    IsStoch B :=
  convexHull_min (fun _ h => permMat_isStoch h) (convex_isStoch (Fin (2 * n))) hB

/-- Conjugates of the reversal permutation. -/
def conjPerm {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) : Equiv.Perm (Fin (2 * n)) :=
  τ * Fin.revPerm * τ⁻¹

lemma conjPerm_apply {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    conjPerm τ i = τ (Fin.rev (τ⁻¹ i)) := rfl

/-- The permutation matrix of a conjugate of the reversal. -/
def conjMat {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun i j => if conjPerm τ i = j then 1 else 0

lemma conjPerm_ne {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    conjPerm τ i ≠ i := by
  rw [conjPerm_apply]
  intro h
  have h1 : Fin.rev (τ⁻¹ i) = τ⁻¹ i := by
    rw [Equiv.Perm.eq_inv_iff_eq]
    exact h
  have h2 := congrArg Fin.val h1
  rw [Fin.val_rev] at h2
  have := (τ⁻¹ i).isLt
  omega

lemma conjMat_mem {n : ℕ} (τ : Equiv.Perm (Fin (2 * n))) : conjMat τ ∈ PermMat n := by
  refine ⟨conjPerm τ, fun i => ?_, conjPerm_ne τ, fun _ _ => rfl⟩
  simp [conjPerm_apply]

/-- The uniform matrix lies in the polytope: it is the average of all conjugates. -/
lemma U_mem {n : ℕ} (hn : 1 ≤ n) : U n ∈ Psi n := by
  classical
  let G := Equiv.Perm (Fin (2 * n))
  let c : Fin (2 * n) → Fin (2 * n) → ℝ := fun i j => ∑ τ : G, conjMat τ i j
  have hc1 : ∀ i j l, i ≠ j → i ≠ l → c i j = c i l := by
    intro i j l hij hil
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap j l)) _ _ fun τ => ?_
    have hi : Equiv.swap j l i = i := Equiv.swap_apply_of_ne_of_ne hij hil
    have h1 : conjPerm (Equiv.swap j l * τ) i = Equiv.swap j l (conjPerm τ i) := by
      rw [conjPerm_apply, conjPerm_apply, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_inv, hi]
    change conjMat τ i j = conjMat (Equiv.swap j l * τ) i l
    unfold conjMat
    simp only [h1]
    by_cases h : conjPerm τ i = j
    · rw [ite_eq_left h, h, Equiv.swap_apply_left, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      apply h
      simpa using congrArg (Equiv.swap j l) h'
  have hc2 : ∀ i, c i i = 0 := by
    intro i
    refine sum_eq_zero fun τ _ => ?_
    simp only [conjMat]
    rw [ite_eq_right (conjPerm_ne τ i)]
  have hc3 : ∀ i, ∑ j, c i j = Fintype.card G := by
    intro i
    simp only [c]
    rw [sum_comm]
    simp only [conjMat]
    simp
  have hV : 2 ≤ Fintype.card (Fin (2 * n)) := by rw [Fintype.card_fin]; omega
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hc4 : ∀ i j, i ≠ j → c i j = Fintype.card G * un (Fin (2 * n)) := by
    intro i j hij
    have h := hc3 i
    rw [sum_univ_eq i _ (hc2 i)] at h
    have h2 : ∑ z ∈ ({i} : Finset (Fin (2 * n)))ᶜ, c i z
        = ∑ _z ∈ ({i} : Finset (Fin (2 * n)))ᶜ, c i j := by
      refine sum_congr rfl fun z hz => ?_
      exact hc1 i z j (fun h => by simp [h] at hz) hij
    rw [h2, sum_compl_single_const] at h
    have hu := un_mul hV
    calc c i j = (un (Fin (2 * n)) * ((Fintype.card (Fin (2 * n)) : ℝ) - 1)) * c i j := by
          rw [hu, one_mul]
      _ = _ := by rw [mul_assoc, h]; ring
  have key : U n = ∑ τ : G, (Fintype.card G : ℝ)⁻¹ • conjMat τ := by
    funext i j
    rw [U_eq, ← smul_sum]
    have : (∑ τ : G, conjMat τ) i j = c i j := by
      rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [this]
    unfold unif
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij, hc2, mul_zero]
    · rw [ite_eq_right hij, hc4 i j hij, ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]
  rw [key]
  refine (convex_convexHull ℝ (PermMat n)).sum_mem (fun τ _ => inv_nonneg.2 hG.le) ?_
    (fun τ _ => subset_convexHull ℝ _ (conjMat_mem τ))
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hG.ne']

/-- **Friedland's equality (1.4), with uniqueness, in the linear range `14 k ≤ n + 30`.**
In this range the uniform matrix `A(K_{2n})/(2n-1)` is the unique minimizer of `haf_k` over
`Ψ_{2n}`. -/
theorem haf_min (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (h : 14 * k ≤ n + 30) :
    ∀ B ∈ Psi n, haf k (U n) ≤ haf k B ∧ (haf k B = haf k (U n) ↔ B = U n) := by
  intro B hB
  have hV : 2 ≤ Fintype.card (Fin (2 * n)) := by rw [Fintype.card_fin]; omega
  have hc := P_compare (psi_isStoch hB) hV k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)
  rw [haf_eq, haf_eq, U_eq]
  refine ⟨hc.1, fun heq => ?_, fun heq => by rw [heq]⟩
  by_contra hne
  exact absurd heq (hc.2 hk hne).ne'

/-- The same statement on the larger set of all symmetric doubly stochastic matrices with zero
diagonal. -/
theorem haf_min_stoch (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (h : 14 * k ≤ n + 30)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hB : IsStoch B) :
    haf k (U n) ≤ haf k B ∧ (haf k B = haf k (U n) ↔ B = U n) := by
  have hV : 2 ≤ Fintype.card (Fin (2 * n)) := by rw [Fintype.card_fin]; omega
  have hc := P_compare hB hV k (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  rw [haf_eq, haf_eq, U_eq]
  refine ⟨hc.1, fun heq => ?_, fun heq => by rw [heq]⟩
  by_contra hne
  exact absurd heq (hc.2 hk hne).ne'

/-- Friedland's Lemma 2.1: the value at the uniform matrix. -/
theorem haf_U (k n : ℕ) (hn : 1 ≤ n) (hkn : k ≤ n) :
    haf k (U n) = ((2 * n).factorial : ℝ)
      / ((2 * (n : ℝ) - 1) ^ k * (2 ^ k * k.factorial * (2 * n - 2 * k).factorial)) := by
  have hV : 2 ≤ Fintype.card (Fin (2 * n)) := by rw [Fintype.card_fin]; omega
  have h := P_unif hV k (by rw [Fintype.card_fin]; omega)
  rw [haf_eq, U_eq]
  simp only [Fintype.card_fin] at h
  have hu : un (Fin (2 * n)) = 1 / (2 * (n : ℝ) - 1) := by
    unfold un
    rw [Fintype.card_fin]
    push_cast
    rfl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  rw [hu, one_div, inv_pow] at h
  push_cast at h
  have hf1 : (0 : ℝ) < 2 ^ k * k.factorial * (2 * n - 2 * k).factorial := by positivity
  have hf2 : (0 : ℝ) < (2 * (n : ℝ) - 1) ^ k := pow_pos hpos k
  rw [eq_div_iff (mul_pos hf2 hf1).ne']
  calc P (unif (Fin (2 * n))) k
        * ((2 * (n : ℝ) - 1) ^ k * (2 ^ k * k.factorial * (2 * n - 2 * k).factorial))
      = (2 * (n : ℝ) - 1) ^ k * (P (unif (Fin (2 * n))) k
        * (2 ^ k * k.factorial * (2 * n - 2 * k).factorial)) := by ring
    _ = (2 * n).factorial := by
      rw [h, mul_comm, mul_assoc, inv_mul_cancel₀ hf2.ne', mul_one]

/-- **The value of `μ_{k,n} = min_{B ∈ Ψ_{2n}} haf_k(B)` in the linear range.** -/
theorem mu_eq (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (h : 14 * k ≤ n + 30) :
    IsLeast (haf k '' Psi n) (((2 * n).factorial : ℝ)
      / ((2 * (n : ℝ) - 1) ^ k * (2 ^ k * k.factorial * (2 * n - 2 * k).factorial))) := by
  rw [← haf_U k n (by omega) hkn]
  refine ⟨⟨U n, U_mem (by omega), rfl⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  exact (haf_min k n hk hkn h B hB).1

/-! ### The six-vertex case: exact certificate for an odd-cut facet -/

/-- Form number 0 of the certificate. -/
noncomputable def qf0 (a b c d e f g h i : ℝ) : ℝ :=
  (214/27) * (a * a)
  + (875/216) * (a * b)
  + (875/216) * (a * c)
  + (875/216) * (a * d)
  + (-577/72) * (a * e)
  + (-577/72) * (a * f)
  + (875/216) * (a * g)
  + (-577/72) * (a * h)
  + (-577/72) * (a * i)
  + (5/8) * (b * b)
  + (32/27) * (b * c)
  + (259/216) * (b * d)
  + (-959/432) * (b * e)
  + (-20/9) * (b * f)
  + (259/216) * (b * g)
  + (-959/432) * (b * h)
  + (-20/9) * (b * i)
  + (5/8) * (c * c)
  + (259/216) * (c * d)
  + (-20/9) * (c * e)
  + (-959/432) * (c * f)
  + (259/216) * (c * g)
  + (-20/9) * (c * h)
  + (-959/432) * (c * i)
  + (5/8) * (d * d)
  + (-959/432) * (d * e)
  + (-959/432) * (d * f)
  + (32/27) * (d * g)
  + (-20/9) * (d * h)
  + (-20/9) * (d * i)
  + (409/108) * (e * e)
  + (25/27) * (e * f)
  + (-20/9) * (e * g)
  + (25/27) * (e * h)
  + (269/36) * (e * i)
  + (409/108) * (f * f)
  + (-20/9) * (f * g)
  + (269/36) * (f * h)
  + (25/27) * (f * i)
  + (5/8) * (g * g)
  + (-959/432) * (g * h)
  + (-959/432) * (g * i)
  + (409/108) * (h * h)
  + (25/27) * (h * i)
  + (409/108) * (i * i)

lemma qf0_nonneg (a b c d e f g h i : ℝ) : 0 ≤ qf0 a b c d e f g h i := by
  have h : qf0 a b c d e f g h i =
    (214/27) * (1 * a + (875/3424) * b + (875/3424) * c + (875/3424) * d + (-1731/3424) * e + (-1731/3424) * f + (875/3424) * g + (-1731/3424) * h + (-1731/3424) * i) ^ 2
    + (158855/1479168) * (1 * b + (110919/158855) * c + (121191/158855) * d + (-127183/158855) * e + (-25779/31771) * f + (121191/158855) * g + (-127183/158855) * h + (-25779/31771) * i) ^ 2
    + (944209/17156340) * (1 * c + (121191/269774) * d + (-3719979/7553672) * e + (-3450205/7553672) * f + (121191/269774) * g + (-3719979/7553672) * h + (-3450205/7553672) * i) ^ 2
    + (1968521/58271184) * (1 * d + (-1913737/7874084) * e + (-1913737/7874084) * f + (80103/1968521) * g + (-2183511/7874084) * h + (-2183511/7874084) * i) ^ 2
    + (26623287805/15874153344) * (1 * e + (-5228583520/5324657561) * f + (-28680736/5324657561) * g + (-5229607832/5324657561) * h + (5162214527/5324657561) * i) ^ 2
    + (122631650905/2044668503424) * (1 * f + (-4097248/13724863) * g + (10419953881/73578990543) * h + (-62033597896/73578990543) * i) ^ 2
    + (10499198/370571301) * (1 * g + (-1/2) * h + (-1/2) * i) ^ 2
    + (19475/385992) * (1 * h + (-1) * i) ^ 2 := by
    unfold qf0; ring
  rw [h]
  positivity

/-- Form number 1 of the certificate. -/
noncomputable def qf1 (a b c d e f g h i : ℝ) : ℝ :=
  (695/36) * (a * a)
  + (371/18) * (a * b)
  + (34/9) * (a * c)
  + (2077/216) * (a * d)
  + (-947/72) * (a * e)
  + (-755/27) * (a * f)
  + (2077/216) * (a * g)
  + (-947/72) * (a * h)
  + (-755/27) * (a * i)
  + (695/36) * (b * b)
  + (34/9) * (b * c)
  + (-947/72) * (b * d)
  + (2077/216) * (b * e)
  + (-755/27) * (b * f)
  + (-947/72) * (b * g)
  + (2077/216) * (b * h)
  + (-755/27) * (b * i)
  + (8/27) * (c * c)
  + (-11/54) * (c * d)
  + (-11/54) * (c * e)
  + (-11/3) * (c * f)
  + (-11/54) * (c * g)
  + (-11/54) * (c * h)
  + (-11/3) * (c * i)
  + (845/54) * (d * d)
  + (-77/54) * (d * e)
  + (320/27) * (d * f)
  + (44/27) * (d * g)
  + (-31) * (d * h)
  + (-155/18) * (d * i)
  + (845/54) * (e * e)
  + (320/27) * (e * f)
  + (-31) * (e * g)
  + (44/27) * (e * h)
  + (-155/18) * (e * i)
  + (178/9) * (f * f)
  + (-155/18) * (f * g)
  + (-155/18) * (f * h)
  + (122/9) * (f * i)
  + (845/54) * (g * g)
  + (-77/54) * (g * h)
  + (320/27) * (g * i)
  + (845/54) * (h * h)
  + (320/27) * (h * i)
  + (178/9) * (i * i)

lemma qf1_nonneg (a b c d e f g h i : ℝ) : 0 ≤ qf1 a b c d e f g h i := by
  have h : qf1 a b c d e f g h i =
    (695/36) * (1 * a + (371/695) * b + (68/695) * c + (2077/8340) * d + (-947/2780) * e + (-302/417) * f + (2077/8340) * g + (-947/2780) * h + (-302/417) * i) ^ 2
    + (9594/695) * (1 * b + (34/533) * c + (-1372531/2072304) * d + (1248763/2072304) * e + (-755/1599) * f + (-1372531/2072304) * g + (1248763/2072304) * h + (-755/1599) * i) ^ 2
    + (796/14391) * (1 * c + (631/3184) * d + (631/3184) * e + (-1427/1592) * f + (631/3184) * g + (631/3184) * h + (-1427/1592) * i) ^ 2
    + (1402667915/167121792) * (1 * d + (214989749/280533583) * e + (852439788/1402667915) * f + (-1076305333/1402667915) * g + (-1396287383/1402667915) * h + (-857463732/1402667915) * i) ^ 2
    + (1259325137095/363571523568) * (1 * e + (2630987/7646965) * f + (-1243182649836/1259325137095) * g + (-13588912661/1259325137095) * h + (-2646493/7646965) * i) ^ 2
    + (831432569/275290740) * (1 * f + (-33368912/2494297707) * g + (-33368912/2494297707) * h + (-2427559883/2494297707) * i) ^ 2
    + (834471761181398/11090747590610787) * (1 * g + (-360654050334569/1668943522362796) * h + (-1308289472028227/1668943522362796) * i) ^ 2
    + (6464228863586455/90122950207590984) * (1 * h + (-1) * i) ^ 2 := by
    unfold qf1; ring
  rw [h]
  positivity

/-- Form number 2 of the certificate. -/
noncomputable def qf2 (a b c d e f g h i : ℝ) : ℝ :=
  (2747/108) * (a * a)
  + (73/6) * (a * b)
  + (310/27) * (a * c)
  + (73/6) * (a * d)
  + (-757/27) * (a * e)
  + (-640/27) * (a * f)
  + (310/27) * (a * g)
  + (-640/27) * (a * h)
  + (-409/18) * (a * i)
  + (178/27) * (b * b)
  + (-59/9) * (b * c)
  + (353/27) * (b * d)
  + (73/6) * (b * e)
  + (-59/9) * (b * f)
  + (-59/9) * (b * g)
  + (-59/9) * (b * h)
  + (-658/27) * (b * i)
  + (355/27) * (c * c)
  + (-59/9) * (c * d)
  + (-640/27) * (c * e)
  + (131/27) * (c * f)
  + (5/3) * (c * g)
  + (-59/3) * (c * h)
  + (329/27) * (c * i)
  + (178/27) * (d * d)
  + (73/6) * (d * e)
  + (-59/9) * (d * f)
  + (-59/9) * (d * g)
  + (-59/9) * (d * h)
  + (-658/27) * (d * i)
  + (2747/108) * (e * e)
  + (310/27) * (e * f)
  + (-640/27) * (e * g)
  + (310/27) * (e * h)
  + (-409/18) * (e * i)
  + (355/27) * (f * f)
  + (-59/3) * (f * g)
  + (5/3) * (f * h)
  + (329/27) * (f * i)
  + (355/27) * (g * g)
  + (131/27) * (g * h)
  + (329/27) * (g * i)
  + (355/27) * (h * h)
  + (329/27) * (h * i)
  + (409/18) * (i * i)

lemma qf2_nonneg (a b c d e f g h i : ℝ) : 0 ≤ qf2 a b c d e f g h i := by
  have h : qf2 a b c d e f g h i =
    (2747/108) * (1 * a + (657/2747) * b + (620/2747) * c + (657/2747) * d + (-1514/2747) * e + (-1280/2747) * f + (620/2747) * g + (-1280/2747) * h + (-1227/2747) * i) ^ 2
    + (1524215/296676) * (1 * b + (-1379778/1524215) * c + (1507733/1524215) * d + (2799477/1524215) * e + (-131478/1524215) * f + (-1379778/1524215) * g + (-131478/1524215) * h + (-2808913/1524215) * i) ^ 2
    + (314513182/41153805) * (1 * c + (-2069667/314513182) * d + (-12008901/629026364) * e + (386822979/629026364) * f + (-384576611/629026364) * g + (-622207351/629026364) * h + (3541427/314513182) * i) ^ 2
    + (311875927/2830618638) * (1 * d + (572220855/623751854) * e + (147953769/623751854) * f + (-458776185/623751854) * g + (-308752749/623751854) * h + (-288198772/311875927) * i) ^ 2
    + (264175853/935627781) * (1 * e + (991801967/3170110236) * f + (-1804960955/3170110236) * g + (-268338769/1056703412) * h + (-517311647/1056703412) * i) ^ 2
    + (59134510009/12680440944) * (1 * f + (-526874142013/532210590081) * g + (-4938514549/532210590081) * h + (-601/803799) * i) ^ 2
    + (922624108087/14369685932187) * (1 * g + (-1317190436461/1845248216174) * h + (-528057779713/1845248216174) * i) ^ 2
    + (1045920771785/33214467891132) * (1 * h + (-1) * i) ^ 2 := by
    unfold qf2; ring
  rw [h]
  positivity

/-- Exact certificate for the facet on which an odd cut is tight. -/
lemma cert3 (a b c d e f g h i : ℝ) :
    (a * (a + b + c) * (a + d + g) + b * (a + b + c) * (b + e + h) + c * (a + b + c) * (c + f + i) + d * (d + e + f) * (a + d + g) + e * (d + e + f) * (b + e + h) + f * (d + e + f) * (c + f + i) + g * (g + h + i) * (a + d + g) + h * (g + h + i) * (b + e + h) + i * (g + h + i) * (c + f + i)
      + (a * e * i + a * f * h + b * d * i + b * f * g + c * d * h + c * e * g) - 29 / 243 * (a + b + c + d + e + f + g + h + i) ^ 3) * (a + b + c + d + e + f + g + h + i) =
    (1/9) * (a * a * qf0 a b c d e f g h i)
    + (1/9) * (b * b * qf0 b a c e d f h g i)
    + (1/9) * (c * c * qf0 c a b f d e i g h)
    + (1/9) * (d * d * qf0 d a g e b h f c i)
    + (1/9) * (e * e * qf0 e d f b a c h g i)
    + (1/9) * (f * f * qf0 f d e c a b i g h)
    + (1/9) * (g * g * qf0 g a d h b e i c f)
    + (1/9) * (h * h * qf0 h b e g a d i c f)
    + (1/9) * (i * i * qf0 i g h c a b f d e)
    + (1/18) * (a * b * qf1 a b c d e f g h i)
    + (1/18) * (a * c * qf1 a c b d f e g i h)
    + (1/18) * (a * d * qf1 a d g b e h c f i)
    + (1/18) * (a * g * qf1 a g d b h e c i f)
    + (1/18) * (b * c * qf1 b c a e f d h i g)
    + (1/18) * (b * e * qf1 b e h a d g c f i)
    + (1/18) * (b * h * qf1 b h e a g d c i f)
    + (1/18) * (c * f * qf1 c f i a d g b e h)
    + (1/18) * (c * i * qf1 c i f a g d b h e)
    + (1/18) * (d * e * qf1 d e f a b c g h i)
    + (1/18) * (d * f * qf1 d f e a c b g i h)
    + (1/18) * (d * g * qf1 d g a e h b f i c)
    + (1/18) * (e * f * qf1 e f d b c a h i g)
    + (1/18) * (e * h * qf1 e h b d g a f i c)
    + (1/18) * (f * i * qf1 f i c d g a e h b)
    + (1/18) * (g * h * qf1 g h i a b c d e f)
    + (1/18) * (g * i * qf1 g i h a c b d f e)
    + (1/18) * (h * i * qf1 h i g b c a e f d)
    + (1/18) * (a * e * qf2 a b c d e f g h i)
    + (1/18) * (a * f * qf2 a c b d f e g i h)
    + (1/18) * (a * h * qf2 a g d b h e c i f)
    + (1/18) * (a * i * qf2 a c b g i h d f e)
    + (1/18) * (b * d * qf2 b a c e d f h g i)
    + (1/18) * (b * f * qf2 b c a e f d h i g)
    + (1/18) * (b * g * qf2 g a d h b e i c f)
    + (1/18) * (b * i * qf2 b c a h i g e f d)
    + (1/18) * (c * d * qf2 c a b f d e i g h)
    + (1/18) * (c * e * qf2 c b a f e d i h g)
    + (1/18) * (c * g * qf2 c a b i g h f d e)
    + (1/18) * (c * h * qf2 c b a i h g f e d)
    + (1/18) * (d * h * qf2 d g a e h b f i c)
    + (1/18) * (d * i * qf2 d g a f i c e h b)
    + (1/18) * (e * g * qf2 g d a h e b i f c)
    + (1/18) * (e * i * qf2 e f d h i g b c a)
    + (1/18) * (f * g * qf2 g d a i f c h e b)
    + (1/18) * (f * h * qf2 f e d i h g c b a) := by
  unfold qf0 qf1 qf2
  ring

attribute [local irreducible] qf0 qf1 qf2

set_option maxHeartbeats 1000000 in
/-- Facet inequality: nonnegative `3 × 3` crossing weights of total one. -/
lemma facet_cut (a b c d e f g h i : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hs : a + b + c + d + e + f + g + h + i = 1) :
    29 / 243 ≤ a * (a + b + c) * (a + d + g) + b * (a + b + c) * (b + e + h) + c * (a + b + c) * (c + f + i) + d * (d + e + f) * (a + d + g) + e * (d + e + f) * (b + e + h) + f * (d + e + f) * (c + f + i) + g * (g + h + i) * (a + d + g) + h * (g + h + i) * (b + e + h) + i * (g + h + i) * (c + f + i)
      + (a * e * i + a * f * h + b * d * i + b * f * g + c * d * h + c * e * g) := by
  have key := cert3 a b c d e f g h i
  rw [hs] at key
  have u0 : 0 ≤ (1/9) * (a * a * qf0 a b c d e f g h i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha ha) (qf0_nonneg a b c d e f g h i))
  have u1 : 0 ≤ (1/9) * (b * b * qf0 b a c e d f h g i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hb) (qf0_nonneg b a c e d f h g i))
  have u2 : 0 ≤ (1/9) * (c * c * qf0 c a b f d e i g h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hc) (qf0_nonneg c a b f d e i g h))
  have u3 : 0 ≤ (1/9) * (d * d * qf0 d a g e b h f c i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hd hd) (qf0_nonneg d a g e b h f c i))
  have u4 : 0 ≤ (1/9) * (e * e * qf0 e d f b a c h g i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg he he) (qf0_nonneg e d f b a c h g i))
  have u5 : 0 ≤ (1/9) * (f * f * qf0 f d e c a b i g h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf hf) (qf0_nonneg f d e c a b i g h))
  have u6 : 0 ≤ (1/9) * (g * g * qf0 g a d h b e i c f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hg) (qf0_nonneg g a d h b e i c f))
  have u7 : 0 ≤ (1/9) * (h * h * qf0 h b e g a d i c f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hh hh) (qf0_nonneg h b e g a d i c f))
  have u8 : 0 ≤ (1/9) * (i * i * qf0 i g h c a b f d e) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hi hi) (qf0_nonneg i g h c a b f d e))
  have u9 : 0 ≤ (1/18) * (a * b * qf1 a b c d e f g h i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hb) (qf1_nonneg a b c d e f g h i))
  have u10 : 0 ≤ (1/18) * (a * c * qf1 a c b d f e g i h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hc) (qf1_nonneg a c b d f e g i h))
  have u11 : 0 ≤ (1/18) * (a * d * qf1 a d g b e h c f i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hd) (qf1_nonneg a d g b e h c f i))
  have u12 : 0 ≤ (1/18) * (a * g * qf1 a g d b h e c i f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hg) (qf1_nonneg a g d b h e c i f))
  have u13 : 0 ≤ (1/18) * (b * c * qf1 b c a e f d h i g) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hc) (qf1_nonneg b c a e f d h i g))
  have u14 : 0 ≤ (1/18) * (b * e * qf1 b e h a d g c f i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb he) (qf1_nonneg b e h a d g c f i))
  have u15 : 0 ≤ (1/18) * (b * h * qf1 b h e a g d c i f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hh) (qf1_nonneg b h e a g d c i f))
  have u16 : 0 ≤ (1/18) * (c * f * qf1 c f i a d g b e h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hf) (qf1_nonneg c f i a d g b e h))
  have u17 : 0 ≤ (1/18) * (c * i * qf1 c i f a g d b h e) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hi) (qf1_nonneg c i f a g d b h e))
  have u18 : 0 ≤ (1/18) * (d * e * qf1 d e f a b c g h i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hd he) (qf1_nonneg d e f a b c g h i))
  have u19 : 0 ≤ (1/18) * (d * f * qf1 d f e a c b g i h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hd hf) (qf1_nonneg d f e a c b g i h))
  have u20 : 0 ≤ (1/18) * (d * g * qf1 d g a e h b f i c) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hd hg) (qf1_nonneg d g a e h b f i c))
  have u21 : 0 ≤ (1/18) * (e * f * qf1 e f d b c a h i g) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg he hf) (qf1_nonneg e f d b c a h i g))
  have u22 : 0 ≤ (1/18) * (e * h * qf1 e h b d g a f i c) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg he hh) (qf1_nonneg e h b d g a f i c))
  have u23 : 0 ≤ (1/18) * (f * i * qf1 f i c d g a e h b) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf hi) (qf1_nonneg f i c d g a e h b))
  have u24 : 0 ≤ (1/18) * (g * h * qf1 g h i a b c d e f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hh) (qf1_nonneg g h i a b c d e f))
  have u25 : 0 ≤ (1/18) * (g * i * qf1 g i h a c b d f e) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hg hi) (qf1_nonneg g i h a c b d f e))
  have u26 : 0 ≤ (1/18) * (h * i * qf1 h i g b c a e f d) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hh hi) (qf1_nonneg h i g b c a e f d))
  have u27 : 0 ≤ (1/18) * (a * e * qf2 a b c d e f g h i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha he) (qf2_nonneg a b c d e f g h i))
  have u28 : 0 ≤ (1/18) * (a * f * qf2 a c b d f e g i h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hf) (qf2_nonneg a c b d f e g i h))
  have u29 : 0 ≤ (1/18) * (a * h * qf2 a g d b h e c i f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hh) (qf2_nonneg a g d b h e c i f))
  have u30 : 0 ≤ (1/18) * (a * i * qf2 a c b g i h d f e) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha hi) (qf2_nonneg a c b g i h d f e))
  have u31 : 0 ≤ (1/18) * (b * d * qf2 b a c e d f h g i) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hd) (qf2_nonneg b a c e d f h g i))
  have u32 : 0 ≤ (1/18) * (b * f * qf2 b c a e f d h i g) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hf) (qf2_nonneg b c a e f d h i g))
  have u33 : 0 ≤ (1/18) * (b * g * qf2 g a d h b e i c f) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hg) (qf2_nonneg g a d h b e i c f))
  have u34 : 0 ≤ (1/18) * (b * i * qf2 b c a h i g e f d) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hb hi) (qf2_nonneg b c a h i g e f d))
  have u35 : 0 ≤ (1/18) * (c * d * qf2 c a b f d e i g h) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hd) (qf2_nonneg c a b f d e i g h))
  have u36 : 0 ≤ (1/18) * (c * e * qf2 c b a f e d i h g) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc he) (qf2_nonneg c b a f e d i h g))
  have u37 : 0 ≤ (1/18) * (c * g * qf2 c a b i g h f d e) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hg) (qf2_nonneg c a b i g h f d e))
  have u38 : 0 ≤ (1/18) * (c * h * qf2 c b a i h g f e d) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc hh) (qf2_nonneg c b a i h g f e d))
  have u39 : 0 ≤ (1/18) * (d * h * qf2 d g a e h b f i c) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hd hh) (qf2_nonneg d g a e h b f i c))
  have u40 : 0 ≤ (1/18) * (d * i * qf2 d g a f i c e h b) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hd hi) (qf2_nonneg d g a f i c e h b))
  have u41 : 0 ≤ (1/18) * (e * g * qf2 g d a h e b i f c) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg he hg) (qf2_nonneg g d a h e b i f c))
  have u42 : 0 ≤ (1/18) * (e * i * qf2 e f d h i g b c a) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg he hi) (qf2_nonneg e f d h i g b c a))
  have u43 : 0 ≤ (1/18) * (f * g * qf2 g d a i f c h e b) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf hg) (qf2_nonneg g d a i f c h e b))
  have u44 : 0 ≤ (1/18) * (f * h * qf2 f e d i h g c b a) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hf hh) (qf2_nonneg f e d i h g c b a))
  have t0 := u0
  have t1 := add_nonneg t0 u1
  have t2 := add_nonneg t1 u2
  have t3 := add_nonneg t2 u3
  have t4 := add_nonneg t3 u4
  have t5 := add_nonneg t4 u5
  have t6 := add_nonneg t5 u6
  have t7 := add_nonneg t6 u7
  have t8 := add_nonneg t7 u8
  have t9 := add_nonneg t8 u9
  have t10 := add_nonneg t9 u10
  have t11 := add_nonneg t10 u11
  have t12 := add_nonneg t11 u12
  have t13 := add_nonneg t12 u13
  have t14 := add_nonneg t13 u14
  have t15 := add_nonneg t14 u15
  have t16 := add_nonneg t15 u16
  have t17 := add_nonneg t16 u17
  have t18 := add_nonneg t17 u18
  have t19 := add_nonneg t18 u19
  have t20 := add_nonneg t19 u20
  have t21 := add_nonneg t20 u21
  have t22 := add_nonneg t21 u22
  have t23 := add_nonneg t22 u23
  have t24 := add_nonneg t23 u24
  have t25 := add_nonneg t24 u25
  have t26 := add_nonneg t25 u26
  have t27 := add_nonneg t26 u27
  have t28 := add_nonneg t27 u28
  have t29 := add_nonneg t28 u29
  have t30 := add_nonneg t29 u30
  have t31 := add_nonneg t30 u31
  have t32 := add_nonneg t31 u32
  have t33 := add_nonneg t32 u33
  have t34 := add_nonneg t33 u34
  have t35 := add_nonneg t34 u35
  have t36 := add_nonneg t35 u36
  have t37 := add_nonneg t36 u37
  have t38 := add_nonneg t37 u38
  have t39 := add_nonneg t38 u39
  have t40 := add_nonneg t39 u40
  have t41 := add_nonneg t40 u41
  have t42 := add_nonneg t41 u42
  have t43 := add_nonneg t42 u43
  have t44 := add_nonneg t43 u44
  have fin : 0 ≤ (a * (a + b + c) * (a + d + g) + b * (a + b + c) * (b + e + h) + c * (a + b + c) * (c + f + i) + d * (d + e + f) * (a + d + g) + e * (d + e + f) * (b + e + h) + f * (d + e + f) * (c + f + i) + g * (g + h + i) * (a + d + g) + h * (g + h + i) * (b + e + h) + i * (g + h + i) * (c + f + i)
      + (a * e * i + a * f * h + b * d * i + b * f * g + c * d * h + c * e * g) - 29 / 243 * (1 : ℝ) ^ 3) * 1 := by
    rw [key]; exact t44
  linarith

/-! ### The six-vertex case: the facet on which an entry vanishes -/

/-- The haffnian on the facet `b₀₁ = 0`, after a change of variables (`4 haf - 1/2`). -/
noncomputable def facetF (p1 p2 p3 m1 m2 m3 s1 s2 s3 : ℝ) : ℝ :=
  1 / 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + 1 / 2 * (m1 ^ 2 + m2 ^ 2 + m3 ^ 2)
    + s1 * (p1 ^ 2 - m1 ^ 2) + s2 * (p2 ^ 2 - m2 ^ 2) + s3 * (p3 ^ 2 - m3 ^ 2)
    - 3 * (p1 * p2 * p3) + (p1 * (m2 * m3) + p2 * (m1 * m3) + p3 * (m1 * m2))

lemma amgm3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a - c)),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - b)),
    mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hb (sq_nonneg (b - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hc (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (b - c))]

/-- The cubic `p`-terms are nonnegative together. -/
lemma cubic_p (p1 p2 p3 s1 s2 s3 : ℝ) (h1 : |p1| ≤ s1) (h2 : |p2| ≤ s2) (h3 : |p3| ≤ s3) :
    3 * (p1 * p2 * p3) ≤ s1 * p1 ^ 2 + s2 * p2 ^ 2 + s3 * p3 ^ 2 := by
  have e : ∀ p s : ℝ, |p| ≤ s → |p| ^ 3 ≤ s * p ^ 2 := fun p s h => by
    have : |p| ^ 3 = |p| * p ^ 2 := by rw [← sq_abs p]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg p)
  have h4 := amgm3 |p1| |p2| |p3| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have h5 : p1 * p2 * p3 ≤ |p1| * |p2| * |p3| := by
    rw [← abs_mul, ← abs_mul]; exact le_abs_self _
  linarith [e p1 s1 h1, e p2 s2 h2, e p3 s3 h3]

/-- Scalar inequality closing the first case. -/
lemma scalarA (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) (hs : c + d ≤ 1) :
    0 ≤ (d - 1 / 3) ^ 2 * (d + 1 / 6) + 1 / 243 + c ^ 2 * (1 / 2 - d)
      - 1 / 2 * c ^ 2 * (d - c) ^ 2 := by
  have hd : 0 ≤ d := hc.trans hcd
  have h1 : c * (d - c) ≤ d ^ 2 / 4 := by nlinarith [sq_nonneg (d - 2 * c)]
  have h0 : 0 ≤ c * (d - c) := mul_nonneg hc (by linarith)
  have h2 : (c * (d - c)) ^ 2 ≤ (d ^ 2 / 4) ^ 2 := by gcongr
  rcases le_total d (1 / 2) with h | h
  · have h3 : 0 ≤ c ^ 2 * (1 / 2 - d) := mul_nonneg (sq_nonneg _) (by linarith)
    have hd2 : d ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : (d ^ 2 / 4) ^ 2 ≤ 1 / 64 * d ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.2 hd2)]
    have h5 : 0 ≤ (d - 1 / 3) ^ 2 * (d + 1 / 6) + 1 / 243 - 1 / 128 * d ^ 2 := by
      nlinarith [mul_nonneg hd (sq_nonneg (d - 1 / 3)), sq_nonneg (d - 1 / 3), sq_nonneg d]
    nlinarith
  · have h3 : c ^ 2 ≤ (1 - d) ^ 2 := by
      have : c ≤ 1 - d := by linarith
      gcongr
    have hd1 : d ≤ 1 := by linarith
    have h6 : c ^ 2 * (d - 1 / 2) ≤ (1 - d) ^ 2 * (d - 1 / 2) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    have h7 : c ^ 2 * (d - c) ^ 2 ≤ (1 - d) ^ 2 * d ^ 2 := by
      have : (d - c) ^ 2 ≤ d ^ 2 := by
        have h8 : 0 ≤ d - c := by linarith
        have h9 : d - c ≤ d := by linarith
        gcongr
      exact mul_le_mul h3 this (sq_nonneg _) (sq_nonneg _)
    have h10 : (1 - d) ^ 2 * d ^ 2 ≤ 1 / 4 * (1 - d) * d := by
      have : (1 - d) * d ≤ 1 / 4 := by nlinarith [sq_nonneg (d - 1 / 2)]
      nlinarith [mul_nonneg (sub_nonneg.2 hd1) hd]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hd1), sq_nonneg (d - 1 / 2),
      mul_nonneg (sub_nonneg.2 h) (sq_nonneg (d - 1 / 2)), sq_nonneg (d - 2 / 3)]

/-- Facet bound for ordered nonnegative `m`, two largest with sum at most one. -/
lemma facet_caseA (p1 p2 p3 b c d s1 s2 s3 : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : |p1| ≤ s1) (h2 : |p2| ≤ s2) (h3 : |p3| ≤ s3) (hd : s3 + d ≤ 1)
    (hs : s1 + s2 + s3 = 1) (hcd1 : c + d ≤ 1) :
    -(11 / 486) ≤ facetF p1 p2 p3 b c d s1 s2 s3 := by
  have hc : 0 ≤ c := hb.trans hbc
  have hd0 : 0 ≤ d := hc.trans hcd
  have e0 := cubic_p p1 p2 p3 s1 s2 s3 h1 h2 h3
  set a1 := |p1| with ha1
  set a2 := |p2| with ha2
  set a3 := |p3| with ha3
  have n1 : 0 ≤ a1 := abs_nonneg _
  have n2 : 0 ≤ a2 := abs_nonneg _
  have n3 : 0 ≤ a3 := abs_nonneg _
  have q1 : p1 ^ 2 = a1 ^ 2 := (sq_abs p1).symm
  have q2 : p2 ^ 2 = a2 ^ 2 := (sq_abs p2).symm
  have q3 : p3 ^ 2 = a3 ^ 2 := (sq_abs p3).symm
  have k1 : -(a1 * (c * d)) ≤ p1 * (c * d) := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le p1) (mul_nonneg hc hd0)
    linarith
  have k2 : -(a2 * (b * d)) ≤ p2 * (b * d) := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le p2) (mul_nonneg hb hd0)
    linarith
  have k3 : -(a3 * (b * c)) ≤ p3 * (b * c) := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le p3) (mul_nonneg hb hc)
    linarith
  -- the part linear in `s`
  have hdc : 0 ≤ d ^ 2 - c ^ 2 := by nlinarith
  have hcb : 0 ≤ c ^ 2 - b ^ 2 := by nlinarith
  have l1 : 0 ≤ (s1 - a1) * (c ^ 2 - b ^ 2) := mul_nonneg (by linarith) hcb
  have l2 : 0 ≤ (s1 + s2 - d) * (d ^ 2 - c ^ 2) := mul_nonneg (by linarith) hdc
  have m1 : 0 ≤ (a1 - (c * (d - c) + b ^ 2)) ^ 2 := sq_nonneg _
  have m2 : 0 ≤ (a2 - b * d) ^ 2 := sq_nonneg _
  have m3 : 0 ≤ (a3 - b * c) ^ 2 := sq_nonneg _
  have f1 : 0 ≤ b ^ 2 * (1 - d ^ 2 - 2 * c * d) := by
    refine mul_nonneg (sq_nonneg _) ?_
    nlinarith [mul_nonneg hc hc]
  have f2 : 0 ≤ b ^ 2 * (c ^ 2 - b ^ 2) := mul_nonneg (sq_nonneg _) hcb
  have f3 := scalarA c d hc hcd hcd1
  have hs3 : s3 = 1 - s1 - s2 := by linarith
  unfold facetF
  rw [q1, q2, q3] at e0
  rw [q1, q2, q3]
  subst hs3
  linarith

/-- Facet bound for ordered nonnegative `m`, two largest with sum at least one. -/
lemma facet_caseB (p1 p2 p3 b c d s1 s2 s3 : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : |p1| ≤ s1) (h2 : |p2| ≤ s2) (h3 : |p3| ≤ s3) (hc1 : s2 + c ≤ 1) (hd : s3 + d ≤ 1)
    (hs : s1 + s2 + s3 = 1) (hcd1 : 1 ≤ c + d) (hD : b + c + d ≤ 1 + p1 + p2 + p3) :
    0 ≤ facetF p1 p2 p3 b c d s1 s2 s3 := by
  have hc : 0 ≤ c := hb.trans hbc
  have hd0 : 0 ≤ d := hc.trans hcd
  have e0 := cubic_p p1 p2 p3 s1 s2 s3 h1 h2 h3
  have hp1 : -s1 ≤ p1 := (abs_le.1 h1).1
  have hs3 : 0 ≤ s3 := (abs_nonneg _).trans h3
  have hd1 : d ≤ 1 := by linarith
  have hc1' : c ≤ 1 := hcd.trans hd1
  have hcb : 0 ≤ c ^ 2 - b ^ 2 := by nlinarith
  have hdc : 0 ≤ d ^ 2 - c ^ 2 := by nlinarith
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = 1 - c - s2 := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = 1 - d - s3 := ⟨_, rfl⟩
  have t2n : 0 ≤ t2 := by linarith
  have t3n : 0 ≤ t3 := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y = c + d - 1 := ⟨_, rfl⟩
  have yn : 0 ≤ y := by linarith
  have hz : 0 ≤ c * (d - b) := mul_nonneg hc (by linarith)
  -- eliminate `p3` and `p2`
  have r1 : 0 ≤ b * c * (1 + p1 + p2 + p3 - (b + c + d)) :=
    mul_nonneg (mul_nonneg hb hc) (by linarith)
  have r2 : 0 ≤ (p2 + b * (d - c)) ^ 2 := sq_nonneg _
  have r3 : 0 ≤ p3 ^ 2 := sq_nonneg _
  have r4 : 0 ≤ t3 * (d ^ 2 - c ^ 2) := mul_nonneg t3n hdc
  -- the reduced functional in `p1`
  have hT : 1 / 2 * (d - c) ^ 2 ≤ b * c * (b + c + d - 1) - 1 / 2 * b ^ 2 * (d - c) ^ 2
      + d ^ 2 * (d - 1 / 2) + c ^ 2 * (c - 1 / 2) + b ^ 2 * (3 / 2 - c - d) - y * (c * (d - b)) := by
    have g1 : 0 ≤ b ^ 2 * (3 / 2 - d - 1 / 2 * (d - c) ^ 2) := by
      refine mul_nonneg (sq_nonneg _) ?_
      have g2 : (d - c) ^ 2 ≤ 1 := by nlinarith
      linarith
    have g3 : 0 ≤ b * c * (c + d - 1) := mul_nonneg (mul_nonneg hb hc) (by linarith)
    have g4 : 0 ≤ (d - c) ^ 2 * (c + d - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [hy]
    linarith
  have hA : 0 ≤ 1 / 2 * (d - c) ^ 2 + y * (c * (d - b)) + 1 / 2 * p1 ^ 2 + p1 * (c * (d - b))
      + (t2 + t3) * (c ^ 2 - b ^ 2) := by
    rcases le_total (-y) p1 with h | h
    · have g1 : 0 ≤ (p1 + y) * (c * (d - b)) := mul_nonneg (by linarith) hz
      have g2 : 0 ≤ (t2 + t3) * (c ^ 2 - b ^ 2) := mul_nonneg (by linarith) hcb
      linarith [sq_nonneg (d - c), sq_nonneg p1]
    · obtain ⟨r, hr⟩ : ∃ r, r = -p1 - y := ⟨_, rfl⟩
      have rn : 0 ≤ r := by linarith
      have g1 : 0 ≤ (t2 + t3 - r) * (c ^ 2 - b ^ 2) := mul_nonneg (by linarith) hcb
      have g2 : r * (c * (d - c)) ≤ r * (d - c) := by
        refine mul_le_mul_of_nonneg_left ?_ rn
        exact mul_le_of_le_one_left (by linarith) hc1'
      have g3 : 0 ≤ r * (b * (c - b)) := mul_nonneg rn (mul_nonneg hb (by linarith))
      have g4 : 0 ≤ (r - (d - c)) ^ 2 := sq_nonneg _
      have hp : p1 = -r - y := by linarith
      rw [hp]
      linarith [mul_nonneg rn yn, sq_nonneg y]
  have es2 : s2 = 1 - c - t2 := by linarith
  have es3 : s3 = 1 - d - t3 := by linarith
  have es1 : s1 = c + d - 1 + t2 + t3 := by linarith
  have key : 0 ≤ 1 / 2 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) + 1 / 2 * (b ^ 2 + c ^ 2 + d ^ 2)
      - s1 * b ^ 2 - s2 * c ^ 2 - s3 * d ^ 2
      + (p1 * (c * d) + p2 * (b * d) + p3 * (b * c)) := by
    rw [es1, es2, es3]
    linarith
  unfold facetF
  linarith

/-- Facet bound for ordered nonnegative `m`. -/
lemma facet_ordered (p1 p2 p3 b c d s1 s2 s3 : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : |p1| ≤ s1) (h2 : |p2| ≤ s2) (h3 : |p3| ≤ s3) (hc1 : s2 + c ≤ 1) (hd : s3 + d ≤ 1)
    (hs : s1 + s2 + s3 = 1) (hD : b + c + d ≤ 1 + p1 + p2 + p3) :
    -(11 / 486) ≤ facetF p1 p2 p3 b c d s1 s2 s3 := by
  rcases le_total (c + d) 1 with h | h
  · exact facet_caseA p1 p2 p3 b c d s1 s2 s3 hb hbc hcd h1 h2 h3 hd hs h
  · have := facet_caseB p1 p2 p3 b c d s1 s2 s3 hb hbc hcd h1 h2 h3 hc1 hd hs h hD
    linarith

/-- Facet bound for nonnegative `m`. -/
lemma facet_nonneg (p1 p2 p3 b c d s1 s2 s3 : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : |p1| ≤ s1) (h2 : |p2| ≤ s2) (h3 : |p3| ≤ s3) (k1 : s1 + b ≤ 1) (k2 : s2 + c ≤ 1)
    (k3 : s3 + d ≤ 1) (hs : s1 + s2 + s3 = 1) (hD : b + c + d ≤ 1 + p1 + p2 + p3) :
    -(11 / 486) ≤ facetF p1 p2 p3 b c d s1 s2 s3 := by
  rcases le_total b c with x | x <;> rcases le_total c d with z | z <;>
    rcases le_total b d with w | w
  · exact facet_ordered p1 p2 p3 b c d s1 s2 s3 hb x z h1 h2 h3 k2 k3 hs hD
  · exact facet_ordered p1 p2 p3 b c d s1 s2 s3 hb x z h1 h2 h3 k2 k3 hs hD
  · have := facet_ordered p1 p3 p2 b d c s1 s3 s2 hb w z h1 h3 h2 k3 k2 (by linarith) (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_ordered p3 p1 p2 d b c s3 s1 s2 hd w x h3 h1 h2 k1 k2 (by linarith) (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_ordered p2 p1 p3 c b d s2 s1 s3 hc x w h2 h1 h3 k1 k3 (by linarith) (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_ordered p2 p3 p1 c d b s2 s3 s1 hc z w h2 h3 h1 k3 k1 (by linarith) (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_ordered p3 p2 p1 d c b s3 s2 s1 hd z x h3 h2 h1 k2 k1 (by linarith) (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_ordered p3 p2 p1 d c b s3 s2 s1 hd z x h3 h2 h1 k2 k1 (by linarith) (by linarith)
    unfold facetF at this ⊢; linarith

/-- Facet bound without sign conditions. -/
lemma facet_all (p1 p2 p3 m1 m2 m3 s1 s2 s3 : ℝ)
    (h1 : |p1| ≤ s1) (h2 : |p2| ≤ s2) (h3 : |p3| ≤ s3)
    (k1 : s1 + |m1| ≤ 1) (k2 : s2 + |m2| ≤ 1) (k3 : s3 + |m3| ≤ 1) (hs : s1 + s2 + s3 = 1)
    (d0 : |m1 + m2 + m3| ≤ 1 + p1 + p2 + p3) (d1 : |m1 - m2 - m3| ≤ 1 + p1 - p2 - p3)
    (d2 : |-m1 + m2 - m3| ≤ 1 - p1 + p2 - p3) (d3 : |-m1 - m2 + m3| ≤ 1 - p1 - p2 + p3) :
    -(11 / 486) ≤ facetF p1 p2 p3 m1 m2 m3 s1 s2 s3 := by
  have n1 : |-p1| ≤ s1 := by rwa [abs_neg]
  have n2 : |-p2| ≤ s2 := by rwa [abs_neg]
  have n3 : |-p3| ≤ s3 := by rwa [abs_neg]
  have d0' := abs_le.1 d0
  have d1' := abs_le.1 d1
  have d2' := abs_le.1 d2
  have d3' := abs_le.1 d3
  have a1 := abs_le.1 (le_sub_iff_add_le'.2 k1)
  have a2 := abs_le.1 (le_sub_iff_add_le'.2 k2)
  have a3 := abs_le.1 (le_sub_iff_add_le'.2 k3)
  rcases le_total 0 m1 with x | x <;> rcases le_total 0 m2 with y | y <;>
    rcases le_total 0 m3 with z | z
  · exact facet_nonneg p1 p2 p3 m1 m2 m3 s1 s2 s3 x y z h1 h2 h3
      (by linarith) (by linarith) (by linarith) hs (by linarith)
  · have := facet_nonneg (-p1) (-p2) p3 m1 m2 (-m3) s1 s2 s3 x y (by linarith) n1 n2 h3
      (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_nonneg (-p1) p2 (-p3) m1 (-m2) m3 s1 s2 s3 x (by linarith) z n1 h2 n3
      (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_nonneg p1 (-p2) (-p3) m1 (-m2) (-m3) s1 s2 s3 x (by linarith) (by linarith)
      h1 n2 n3 (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_nonneg p1 (-p2) (-p3) (-m1) m2 m3 s1 s2 s3 (by linarith) y z h1 n2 n3
      (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_nonneg (-p1) p2 (-p3) (-m1) m2 (-m3) s1 s2 s3 (by linarith) y (by linarith)
      n1 h2 n3 (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_nonneg (-p1) (-p2) p3 (-m1) (-m2) m3 s1 s2 s3 (by linarith) (by linarith) z
      n1 n2 h3 (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith
  · have := facet_nonneg p1 p2 p3 (-m1) (-m2) (-m3) s1 s2 s3 (by linarith) (by linarith)
      (by linarith) h1 h2 h3 (by linarith) (by linarith) (by linarith) hs (by linarith)
    unfold facetF at this ⊢; linarith

/-! ### The six-vertex case: reduction to the two facets -/

lemma H_insert (w : Sym2 V → ℝ) {a : V} {S : Finset V} (ha : a ∉ S) (k : ℕ) :
    H w (insert a S) (k + 1) = H w S (k + 1) + ∑ z ∈ S, w s(a, z) * H w (S.erase z) k := by
  have := H_delete w (insert a S) a (mem_insert_self a S) k
  rwa [erase_insert ha] at this

lemma H_small (w : Sym2 V → ℝ) : ∀ (n : ℕ) (T : Finset V) (k : ℕ), T.card = n → n < 2 * k →
    H w T k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T k hT hk
  rcases k with _ | k
  · omega
  rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact H_empty w k
  have hc : (T.erase a).card + 1 = T.card := card_erase_add_one ha
  rw [H_delete w T a ha k, ih (T.erase a).card (by omega) _ (k + 1) rfl (by omega), zero_add]
  refine sum_eq_zero fun z hz => ?_
  have hc2 : ((T.erase a).erase z).card + 1 = (T.erase a).card := card_erase_add_one hz
  rw [ih ((T.erase a).erase z).card (by omega) _ k rfl (by omega), mul_zero]

lemma H_pair (w : Sym2 V → ℝ) {x y : V} (h : x ≠ y) : H w {x, y} 1 = w s(x, y) := by
  rw [H_insert w (by simpa using h) 0, H_small w 1 {y} (0 + 1) (card_singleton y) (by omega)]
  simp [H_zero]

lemma H_four (w : Sym2 V → ℝ) {x y z t : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxt : x ≠ t)
    (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) :
    H w {x, y, z, t} 2 = w s(x, y) * w s(z, t) + w s(x, z) * w s(y, t)
      + w s(x, t) * w s(y, z) := by
  have e1 : ({y, z, t} : Finset V).erase y = {z, t} := by ext u; simp; grind
  have e2 : ({y, z, t} : Finset V).erase z = {y, t} := by ext u; simp; grind
  have e3 : ({y, z, t} : Finset V).erase t = {y, z} := by ext u; simp; grind
  have hc : ({y, z, t} : Finset V).card = 3 := card_eq_three.2 ⟨y, z, t, hyz, hyt, hzt, rfl⟩
  rw [H_insert w (by simp [hxy, hxz, hxt]) 1, H_small w 3 _ (1 + 1) hc (by omega), zero_add,
    sum_insert (by simp [hyz, hyt]), sum_insert (by simpa using hzt), sum_singleton, e1, e2, e3,
    H_pair w hzt, H_pair w hyt, H_pair w hyz]
  ring

/-- An enumeration of a six-element type. -/
def Enum6 (a b c d e f : V) : Prop :=
  (univ : Finset V) = {a, b, c, d, e, f} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d
    ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f

/-- The fifteen-term expansion of the haffnian of order six. -/
def six (B : V → V → ℝ) (a b c d e f : V) : ℝ :=
  B a b * (B c d * B e f + B c e * B d f + B c f * B d e)
    + B a c * (B b d * B e f + B b e * B d f + B b f * B d e)
    + B a d * (B b c * B e f + B b e * B c f + B b f * B c e)
    + B a e * (B b c * B d f + B b d * B c f + B b f * B c d)
    + B a f * (B b c * B d e + B b d * B c e + B b e * B c d)

lemma sum6 {a b c d e f : V} (h : Enum6 a b c d e f) (F : V → ℝ) :
    ∑ i, F i = F a + F b + F c + F d + F e + F f := by
  obtain ⟨hu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  rw [hu, sum_insert (by simp [h1, h2, h3, h4, h5]), sum_insert (by simp [h6, h7, h8, h9]),
    sum_insert (by simp [h10, h11, h12]), sum_insert (by simp [h13, h14]),
    sum_insert (by simpa using h15), sum_singleton]
  ring

lemma P_six {B : V → V → ℝ} (hB : IsStoch B) {a b c d e f : V} (h : Enum6 a b c d e f) :
    P B 3 = six B a b c d e f := by
  obtain ⟨hu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have hS : ({b, c, d, e, f} : Finset V).card = 5 := by
    rw [card_insert_of_notMem (by simp [h6, h7, h8, h9]),
      card_insert_of_notMem (by simp [h10, h11, h12]),
      card_insert_of_notMem (by simp [h13, h14]),
      card_insert_of_notMem (by simpa using h15), card_singleton]
  have e1 : ({b, c, d, e, f} : Finset V).erase b = {c, d, e, f} := by ext u; simp; grind
  have e2 : ({b, c, d, e, f} : Finset V).erase c = {b, d, e, f} := by ext u; simp; grind
  have e3 : ({b, c, d, e, f} : Finset V).erase d = {b, c, e, f} := by ext u; simp; grind
  have e4 : ({b, c, d, e, f} : Finset V).erase e = {b, c, d, f} := by ext u; simp; grind
  have e5 : ({b, c, d, e, f} : Finset V).erase f = {b, c, d, e} := by ext u; simp; grind
  unfold P Ph
  rw [compl_empty, hu, H_insert _ (by simp [h1, h2, h3, h4, h5]) 2,
    H_small _ 5 _ (2 + 1) hS (by omega), zero_add,
    sum_insert (by simp [h6, h7, h8, h9]), sum_insert (by simp [h10, h11, h12]),
    sum_insert (by simp [h13, h14]), sum_insert (by simpa using h15), sum_singleton,
    e1, e2, e3, e4, e5, H_four _ h10 h11 h12 h13 h14 h15, H_four _ h7 h8 h9 h13 h14 h15,
    H_four _ h6 h8 h9 h11 h12 h15, H_four _ h6 h7 h9 h10 h12 h14,
    H_four _ h6 h7 h8 h10 h11 h13]
  simp only [weight_mk hB.symm]
  unfold six
  ring

/-- Edmonds' inequalities for triples. -/
def Tri (B : V → V → ℝ) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → B i j + B j k + B i k ≤ 1

/-- Lower bound on the facet `b_{ab} = 0`. -/
lemma facet_zero {B : V → V → ℝ} (hB : IsStoch B) (hT : Tri B) {a b c d e f : V}
    (h : Enum6 a b c d e f) (h0 : B a b = 0) : 29 / 243 ≤ six B a b c d e f := by
  have ra := sum6 h (B a)
  have rb := sum6 h (B b)
  have rc := sum6 h (B c)
  have rd := sum6 h (B d)
  have re := sum6 h (B e)
  have rf := sum6 h (B f)
  rw [hB.row, hB.diag] at ra rb rc rd re rf
  rw [hB.symm b a] at rb
  rw [hB.symm c a, hB.symm c b] at rc
  rw [hB.symm d a, hB.symm d b, hB.symm d c] at rd
  rw [hB.symm e a, hB.symm e b, hB.symm e c, hB.symm e d] at re
  rw [hB.symm f a, hB.symm f b, hB.symm f c, hB.symm f d, hB.symm f e] at rf
  obtain ⟨hu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have t1 := hT a c d h2 h10 h3
  have t2 := hT b c d h6 h10 h7
  have t3 := hT a c e h2 h11 h4
  have t4 := hT b c e h6 h11 h8
  have t5 := hT a c f h2 h12 h5
  have t6 := hT b c f h6 h12 h9
  have n := hB.nonneg
  have nac := n a c
  have nad := n a d
  have nae := n a e
  have naf := n a f
  have nbc := n b c
  have nbd := n b d
  have nbe := n b e
  have nbf := n b f
  have ncd := n c d
  have nce := n c e
  have ncf := n c f
  have nde := n d e
  have ndf := n d f
  have nef := n e f
  have eaf : B a f = 1 - B a c - B a d - B a e := by linarith
  have ebf : B b f = 1 - B b c - B b d - B b e := by linarith
  have eef : B e f = B c d + B a c + B a d + B b c + B b d - 1 := by linarith
  have edf : B d f = B c e + B a c + B a e + B b c + B b e - 1 := by linarith
  have ecf : B c f = 1 - B a c - B b c - B c d - B c e := by linarith
  have ede : B d e = B c f + B a c + B a f + B b c + B b f - 1 := by linarith
  have key := facet_all
    ((B a c + B a d - 1 / 2) + (B b c + B b d - 1 / 2))
    ((B a c + B a e - 1 / 2) + (B b c + B b e - 1 / 2))
    ((B a c + B a f - 1 / 2) + (B b c + B b f - 1 / 2))
    ((B a c + B a d) - (B b c + B b d))
    ((B a c + B a e) - (B b c + B b e))
    ((B a c + B a f) - (B b c + B b f))
    (B c d + B e f) (B c e + B d f) (B c f + B d e)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
    (by rw [← le_sub_iff_add_le', abs_le]; constructor <;> linarith)
    (by rw [← le_sub_iff_add_le', abs_le]; constructor <;> linarith)
    (by rw [← le_sub_iff_add_le', abs_le]; constructor <;> linarith)
    (by linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have hid : 4 * six B a b c d e f - 1 / 2 = facetF
      ((B a c + B a d - 1 / 2) + (B b c + B b d - 1 / 2))
      ((B a c + B a e - 1 / 2) + (B b c + B b e - 1 / 2))
      ((B a c + B a f - 1 / 2) + (B b c + B b f - 1 / 2))
      ((B a c + B a d) - (B b c + B b d))
      ((B a c + B a e) - (B b c + B b e))
      ((B a c + B a f) - (B b c + B b f))
      (B c d + B e f) (B c e + B d f) (B c f + B d e) := by
    unfold six facetF
    rw [ede, ecf, edf, eef, eaf, ebf, h0]
    ring
  rw [← hid] at key
  linarith

/-- Lower bound on the facet on which the triple `{a, b, c}` is tight. -/
lemma facet_tri {B : V → V → ℝ} (hB : IsStoch B) {a b c d e f : V}
    (h : Enum6 a b c d e f) (h0 : B a b + B b c + B a c = 1) :
    29 / 243 ≤ six B a b c d e f := by
  have ra := sum6 h (B a)
  have rb := sum6 h (B b)
  have rc := sum6 h (B c)
  have rd := sum6 h (B d)
  have re := sum6 h (B e)
  have rf := sum6 h (B f)
  rw [hB.row, hB.diag] at ra rb rc rd re rf
  rw [hB.symm b a] at rb
  rw [hB.symm c a, hB.symm c b] at rc
  rw [hB.symm d a, hB.symm d b, hB.symm d c] at rd
  rw [hB.symm e a, hB.symm e b, hB.symm e c, hB.symm e d] at re
  rw [hB.symm f a, hB.symm f b, hB.symm f c, hB.symm f d, hB.symm f e] at rf
  have n := hB.nonneg
  have key := facet_cut (B a d) (B a e) (B a f) (B b d) (B b e) (B b f) (B c d) (B c e) (B c f)
    (n _ _) (n _ _) (n _ _) (n _ _) (n _ _) (n _ _) (n _ _) (n _ _) (n _ _) (by linarith)
  have e1 : B b c = B a d + B a e + B a f := by linarith
  have e2 : B a c = B b d + B b e + B b f := by linarith
  have e3 : B a b = B c d + B c e + B c f := by linarith
  have e4 : B e f = B a d + B b d + B c d := by linarith
  have e5 : B d f = B a e + B b e + B c e := by linarith
  have e6 : B d e = B a f + B b f + B c f := by linarith
  unfold six
  rw [e1, e2, e3, e4, e5, e6]
  linarith

/-- Along a ray from the uniform matrix the smaller end value is a lower bound. -/
lemma ray (x : V → V → ℝ) (a b c d e f : V)
    (ra : x a b + x a c + x a d + x a e + x a f = 0)
    (rb : x a b + x b c + x b d + x b e + x b f = 0)
    (rc : x a c + x b c + x c d + x c e + x c f = 0)
    (rd : x a d + x b d + x c d + x d e + x d f = 0)
    (re : x a e + x b e + x c e + x d e + x e f = 0)
    (rf : x a f + x b f + x c f + x d f + x e f = 0)
    (κ : ℝ) (h0 : 0 ≤ κ) (h1 : κ ≤ 1)
    (hend : 29 / 243 ≤ six (fun i j => 1 / 5 + x i j) a b c d e f) :
    29 / 243 ≤ six (fun i j => 1 / 5 + κ * x i j) a b c d e f := by
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / 10 * (x a b ^ 2 + x a c ^ 2 + x a d ^ 2 + x a e ^ 2 + x a f ^ 2
      + x b c ^ 2 + x b d ^ 2 + x b e ^ 2 + x b f ^ 2 + x c d ^ 2 + x c e ^ 2 + x c f ^ 2
      + x d e ^ 2 + x d f ^ 2 + x e f ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have eaf : x a f = -(x a b + x a c + x a d + x a e) := by linarith
  have ebf : x b f = -(x a b + x b c + x b d + x b e) := by linarith
  have ecf : x c f = -(x a c + x b c + x c d + x c e) := by linarith
  have edf : x d f = -(x a d + x b d + x c d + x d e) := by linarith
  have eef : x e f = -(x a e + x b e + x c e + x d e) := by linarith
  have ede : x d e = -(x a b + x a c + x a d + x a e + x b c + x b d + x b e + x c d + x c e) := by
    linarith
  have hexp : ∀ t : ℝ, six (fun i j => 1 / 5 + t * x i j) a b c d e f
      = 3 / 25 + t ^ 2 * (q + t * six x a b c d e f) := by
    intro t
    rw [hq]
    unfold six
    simp only []
    rw [eaf, ebf, ecf, edf, eef, ede]
    ring
  have e1 : six (fun i j => 1 / 5 + x i j) a b c d e f = 3 / 25 + (q + six x a b c d e f) := by
    have := hexp 1
    simp only [one_mul, one_pow] at this
    exact this
  rw [e1] at hend
  rw [hexp κ]
  set s := six x a b c d e f with hs
  rcases le_total 0 s with hs0 | hs0
  · have := mul_nonneg (sq_nonneg κ) (add_nonneg hq0 (mul_nonneg h0 hs0))
    linarith
  rcases le_total 0 (q + κ * s) with h | h
  · have := mul_nonneg (sq_nonneg κ) h
    linarith
  · have hκ : κ ^ 2 ≤ 1 := by nlinarith
    have g1 : q + κ * s ≤ κ ^ 2 * (q + κ * s) := by nlinarith
    have g2 : s ≤ κ * s := by nlinarith
    linarith

lemma enum_of_triple (hV : Fintype.card V = 6) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ∃ d e f, Enum6 i j k d e f := by
  have hc : (({i, j, k} : Finset V)ᶜ).card = 3 := by
    rw [card_compl, hV, card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩]
  obtain ⟨d, e, f, hde, hdf, hef, hS⟩ := card_eq_three.1 hc
  have hmem : ∀ u, u ∈ ({d, e, f} : Finset V) → u ≠ i ∧ u ≠ j ∧ u ≠ k := by
    intro u hu
    rw [← hS, mem_compl] at hu
    simp only [mem_insert, mem_singleton, not_or] at hu
    exact hu
  have hd := hmem d (by simp)
  have he := hmem e (by simp)
  have hf := hmem f (by simp)
  refine ⟨d, e, f, ?_, hij, hik, hd.1.symm, he.1.symm, hf.1.symm, hjk, hd.2.1.symm, he.2.1.symm,
    hf.2.1.symm, hd.2.2.symm, he.2.2.symm, hf.2.2.symm, hde, hdf, hef⟩
  have hu : (univ : Finset V) = {i, j, k} ∪ {i, j, k}ᶜ := (union_compl _).symm
  rw [hu, hS]
  ext u
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

lemma enum_of_pair (hV : Fintype.card V = 6) {i j : V} (hij : i ≠ j) :
    ∃ c d e f, Enum6 i j c d e f := by
  have hc : 0 < (({i, j} : Finset V)ᶜ).card := by
    rw [card_compl, hV, card_pair hij]
    omega
  obtain ⟨k, hk⟩ := card_pos.1 hc
  rw [mem_compl] at hk
  simp only [mem_insert, mem_singleton, not_or] at hk
  obtain ⟨d, e, f, h⟩ := enum_of_triple hV hij (Ne.symm hk.2) (Ne.symm hk.1)
  exact ⟨k, d, e, f, h⟩

/-- The lower bound `29/243` for every symmetric doubly stochastic `6 × 6` matrix with zero
diagonal that satisfies Edmonds' inequalities on triples. -/
theorem six_lower (hV : Fintype.card V = 6) {B : V → V → ℝ} (hB : IsStoch B) (hT : Tri B) :
    29 / 243 ≤ P B 3 := by
  have hV2 : 2 ≤ Fintype.card V := by omega
  -- a smallest off-diagonal entry and a heaviest triple
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 ≠ v0 := Fintype.exists_ne_of_one_lt_card (by omega) v0
  have hne2 : (univ.filter fun p : V × V => p.1 ≠ p.2).Nonempty :=
    ⟨(v1, v0), by simp [hv1]⟩
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := exists_min_image _ (fun p : V × V => B p.1 p.2) hne2
  simp only [mem_filter, mem_univ, true_and] at hij hmin
  have hmin' : ∀ u w, u ≠ w → B i j ≤ B u w := fun u w h => hmin (u, w) h
  obtain ⟨c0, d0, e0, f0, hE⟩ := enum_of_pair hV hij
  have hne3 : (univ.filter fun p : V × V × V => p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2).Nonempty :=
    ⟨(i, j, c0), by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hij, hE.2.2.2.2.2.2.1, hE.2.2.1⟩⟩
  obtain ⟨⟨x, y, z⟩, hxyz, hmax⟩ := exists_max_image _
    (fun p : V × V × V => B p.1 p.2.1 + B p.2.1 p.2.2 + B p.1 p.2.2) hne3
  simp only [mem_filter, mem_univ, true_and] at hxyz hmax
  obtain ⟨hxy, hyz, hxz⟩ := hxyz
  have hmax' : ∀ u v w, u ≠ v → v ≠ w → u ≠ w →
      B u v + B v w + B u w ≤ B x y + B y z + B x z := fun u v w h1 h2 h3 =>
    hmax (u, v, w) ⟨h1, h2, h3⟩
  -- the shrinking factor
  obtain ⟨l, hl⟩ : ∃ l, l = min (5 * B i j) (5 / 2 * (1 - (B x y + B y z + B x z))) := ⟨_, rfl⟩
  have l1 : l ≤ 5 * B i j := hl ▸ min_le_left _ _
  have l2 : l ≤ 5 / 2 * (1 - (B x y + B y z + B x z)) := hl ▸ min_le_right _ _
  have l0 : 0 ≤ l := by
    rw [hl]
    refine le_min (mul_nonneg (by norm_num) (hB.nonneg _ _)) ?_
    have := hT x y z hxy hyz hxz
    linarith
  have hrow := sum6 hE (B i)
  rw [hB.row, hB.diag] at hrow
  have hle1 : l ≤ 1 := by
    have g1 := hmin' i c0 hE.2.2.1
    have g2 := hmin' i d0 hE.2.2.2.1
    have g3 := hmin' i e0 hE.2.2.2.2.1
    have g4 := hmin' i f0 hE.2.2.2.2.2.1
    linarith
  rcases hle1.lt_or_eq with hlt | heq
  · -- rescale to the boundary
    have hκ : 0 < 1 - l := by linarith
    obtain ⟨B', hB'⟩ : ∃ B' : V → V → ℝ,
        B' = fun u w => if u = w then 0 else (B u w - l / 5) / (1 - l) := ⟨_, rfl⟩
    have hoff : ∀ u w, u ≠ w → B' u w = (B u w - l / 5) / (1 - l) := fun u w h => by
      rw [hB']; simp [h]
    have hoff2 : ∀ u w, u ≠ w → B u w = 1 / 5 + (1 - l) * (B' u w - 1 / 5) := fun u w h => by
      rw [hoff u w h]; field_simp; ring
    have hdiag : ∀ u, B' u u = 0 := fun u => by rw [hB']; simp
    have hSt : IsStoch B' := by
      refine ⟨fun u w => ?_, hdiag, fun u w => ?_, fun u => ?_⟩
      · by_cases h : u = w
        · rw [h]
        · rw [hoff u w h, hoff w u (Ne.symm h), hB.symm]
      · by_cases h : u = w
        · rw [h, hdiag]
        · rw [hoff u w h]
          have := hmin' u w h
          exact div_nonneg (by linarith) hκ.le
      · rw [sum_univ_eq u _ (hdiag u)]
        have e1 : ∑ w ∈ ({u} : Finset V)ᶜ, B' u w
            = ∑ w ∈ ({u} : Finset V)ᶜ, (B u w - l / 5) / (1 - l) := by
          refine sum_congr rfl fun w hw => hoff u w fun h => by simp [h] at hw
        rw [e1, ← sum_div, sum_sub_distrib, ← sum_univ_eq u _ (hB.diag u), hB.row,
          sum_compl_single_const, hV]
        push_cast
        rw [div_eq_one_iff_eq hκ.ne']
        ring
    have hT' : Tri B' := by
      intro u v w h1 h2 h3
      rw [hoff u v h1, hoff v w h2, hoff u w h3, ← add_div, ← add_div, div_le_one hκ]
      have := hmax' u v w h1 h2 h3
      linarith
    have hend : ∀ {a b c d e f : V}, Enum6 a b c d e f → 29 / 243 ≤ six B' a b c d e f →
        29 / 243 ≤ P B 3 := by
      intro a b c d e f h hsix
      have ra := sum6 h (B' a)
      have rb := sum6 h (B' b)
      have rc := sum6 h (B' c)
      have rd := sum6 h (B' d)
      have re := sum6 h (B' e)
      have rf := sum6 h (B' f)
      rw [hSt.row, hSt.diag] at ra rb rc rd re rf
      rw [hSt.symm b a] at rb
      rw [hSt.symm c a, hSt.symm c b] at rc
      rw [hSt.symm d a, hSt.symm d b, hSt.symm d c] at rd
      rw [hSt.symm e a, hSt.symm e b, hSt.symm e c, hSt.symm e d] at re
      rw [hSt.symm f a, hSt.symm f b, hSt.symm f c, hSt.symm f d, hSt.symm f e] at rf
      have hr := ray (fun u w => B' u w - 1 / 5) a b c d e f (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (1 - l) hκ.le (by linarith)
        (by simpa using hsix)
      rw [P_six hB h]
      obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
      have e : six B a b c d e f
          = six (fun u w => 1 / 5 + (1 - l) * (B' u w - 1 / 5)) a b c d e f := by
        unfold six
        rw [hoff2 a b h1, hoff2 a c h2, hoff2 a d h3, hoff2 a e h4, hoff2 a f h5, hoff2 b c h6,
          hoff2 b d h7, hoff2 b e h8, hoff2 b f h9, hoff2 c d h10, hoff2 c e h11, hoff2 c f h12,
          hoff2 d e h13, hoff2 d f h14, hoff2 e f h15]
      rw [e]
      exact hr
    rcases min_choice (5 * B i j) (5 / 2 * (1 - (B x y + B y z + B x z))) with hc | hc
    · have hl' : l = 5 * B i j := hl.trans hc
      refine hend hE (facet_zero hSt hT' hE ?_)
      rw [hoff i j hij, hl']
      have : B i j - 5 * B i j / 5 = 0 := by ring
      rw [this, zero_div]
    · have hl' : l = 5 / 2 * (1 - (B x y + B y z + B x z)) := hl.trans hc
      obtain ⟨d, e, f, h⟩ := enum_of_triple hV hxy hyz hxz
      refine hend h (facet_tri hSt h ?_)
      rw [hoff x y hxy, hoff y z hyz, hoff x z hxz, ← add_div, ← add_div,
        div_eq_one_iff_eq hκ.ne']
      linarith
  · -- the uniform matrix
    have hall : ∀ u w, u ≠ w → B u w = 1 / 5 := by
      intro u w huw
      obtain ⟨c, d, e, f, h⟩ := enum_of_pair hV huw
      have hr := sum6 h (B u)
      rw [hB.row, hB.diag] at hr
      have g0 := hmin' u w huw
      have g1 := hmin' u c h.2.2.1
      have g2 := hmin' u d h.2.2.2.1
      have g3 := hmin' u e h.2.2.2.2.1
      have g4 := hmin' u f h.2.2.2.2.2.1
      linarith
    rw [P_six hB hE]
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hE
    unfold six
    rw [hall _ _ h1, hall _ _ h2, hall _ _ h3, hall _ _ h4, hall _ _ h5, hall _ _ h6, hall _ _ h7,
      hall _ _ h8, hall _ _ h9, hall _ _ h10, hall _ _ h11, hall _ _ h12, hall _ _ h13,
      hall _ _ h14, hall _ _ h15]
    norm_num

/-! ### Attainment -/

/-- The triple inequality on the polytope. -/
lemma psi_tri {n : ℕ} {B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hB : B ∈ Psi n) :
    Tri B := by
  have hconv : Convex ℝ {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ | Tri A} := by
    intro x hx y hy a b ha hb hab i j k h1 h2 h3
    have g1 := mul_le_mul_of_nonneg_left (hx i j k h1 h2 h3) ha
    have g2 := mul_le_mul_of_nonneg_left (hy i j k h1 h2 h3) hb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  refine convexHull_min ?_ hconv hB
  rintro A ⟨σ, hσ1, -, hA⟩ i j k h1 h2 h3
  rw [hA, hA, hA]
  by_cases hij : σ i = j
  · have hjk : σ j ≠ k := by rw [← hij, hσ1]; exact h3
    have hik : σ i ≠ k := by rw [hij]; exact h2
    simp [hij, hjk, h2]
  · by_cases hjk : σ j = k
    · have hik : σ i ≠ k := fun h => h1 (σ.injective (h.trans hjk.symm))
      simp [hij, hjk, hik]
    · simp only [hij, hjk, ite_false]
      split_ifs <;> norm_num

/-- The vertex permutation of the matching with the single crossing edge `{i, 3 + j}`. -/
def crossPerm (i j : Fin 3) : Equiv.Perm (Fin 6) :=
  Equiv.swap (Fin.castAdd 3 i) (Fin.natAdd 3 j)
    * Equiv.swap (Fin.castAdd 3 (i + 1)) (Fin.castAdd 3 (i + 2))
    * Equiv.swap (Fin.natAdd 3 (j + 1)) (Fin.natAdd 3 (j + 2))

/-- The minimizer for six vertices: `1/3` inside each triple and `1/9` across. -/
noncomputable def splitMat : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ :=
  fun u w => if u = w then 0 else if (u.val < 3 ↔ w.val < 3) then 1 / 3 else 1 / 9

lemma crossPerm_invol : ∀ i j : Fin 3, ∀ u, crossPerm i j (crossPerm i j u) = u := by decide

lemma crossPerm_ne : ∀ i j : Fin 3, ∀ u, crossPerm i j u ≠ u := by decide

lemma crossPerm_count : ∀ u w : Fin 6,
    (univ.filter fun p : Fin 3 × Fin 3 => crossPerm p.1 p.2 u = w).card
      = if u = w then 0 else if (u.val < 3 ↔ w.val < 3) then 3 else 1 := by decide

/-- The permutation matrix of `crossPerm i j`. -/
def crossMat (p : Fin 3 × Fin 3) : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℝ :=
  fun u w => if crossPerm p.1 p.2 u = w then 1 else 0

lemma splitMat_mem : splitMat ∈ Psi 3 := by
  have key : splitMat = ∑ p : Fin 3 × Fin 3, (1 / 9 : ℝ) • crossMat p := by
    rw [← smul_sum]
    funext u w
    have h1 : ((1 / 9 : ℝ) • ∑ p : Fin 3 × Fin 3, crossMat p) u w
        = 1 / 9 * ∑ p : Fin 3 × Fin 3, crossMat p u w := by
      rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have h2 : ∑ p : Fin 3 × Fin 3, crossMat p u w
        = ((univ.filter fun p : Fin 3 × Fin 3 => crossPerm p.1 p.2 u = w).card : ℝ) := by
      unfold crossMat
      rw [sum_boole]
    have h3 : ((univ.filter fun p : Fin 3 × Fin 3 => crossPerm p.1 p.2 u = w).card : ℝ)
        = if u = w then 0 else if (u.val < 3 ↔ w.val < 3) then 3 else 1 := by
      rw [crossPerm_count u w]; push_cast; rfl
    rw [h1, h2, h3]
    unfold splitMat
    split_ifs <;> norm_num
  rw [key]
  refine (convex_convexHull ℝ (PermMat 3)).sum_mem (fun p _ => by norm_num) (by simp)
    (fun p _ => subset_convexHull ℝ _ ?_)
  exact ⟨crossPerm p.1 p.2, crossPerm_invol p.1 p.2, crossPerm_ne p.1 p.2, fun _ _ => rfl⟩

lemma enum_fin6 : Enum6 (0 : Fin (2 * 3)) 1 2 3 4 5 := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

lemma splitMat_haf : haf 3 splitMat = 29 / 243 := by
  rw [haf_eq, P_six (psi_isStoch splitMat_mem) enum_fin6]
  have h : ∀ u w : Fin (2 * 3), splitMat u w
      = if u = w then 0 else if (u.val < 3 ↔ w.val < 3) then 1 / 3 else 1 / 9 := fun _ _ => rfl
  unfold six
  simp only [h]
  norm_num [Fin.ext_iff]

/-- **`μ_{3,3} = 29/243`.** The minimum of the haffnian over Friedland's polytope for six vertices,
the first case in which the minimizer is not uniform. -/
theorem mu_three_three : IsLeast (haf 3 '' Psi 3) (29 / 243) := by
  refine ⟨⟨splitMat, splitMat_mem, splitMat_haf⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [haf_eq]
  exact six_lower (by rw [Fintype.card_fin]) (psi_isStoch hB) (psi_tri hB)

/-- The uniform value for six vertices is `3/25`. -/
theorem haf_U_three : haf 3 (U 3) = 3 / 25 := by
  rw [haf_U 3 3 (by norm_num) (le_refl 3)]
  norm_num [Nat.factorial]

/-- Equality (1.4) fails at `k = n = 3` (an earlier contribution, reproved from the values above). -/
theorem uniform_not_minimal_three : haf 3 splitMat < haf 3 (U 3) := by
  rw [splitMat_haf, haf_U_three]
  norm_num

end HafnianTverberg

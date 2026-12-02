import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Spencer's dyadic packing question has a negative answer

Source: E. D. Demaine, R. Fleischer, A. S. Fraenkel, R. J. Nowakowski, *Appendix B: Open problems
at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory*, Problem 3 (J. Spencer):

  "For d-dimensions, in how many ways can 2^n dyadic boxes of size 1/2^n be chosen so that the
  d-dimensional unit cube be packed? ... Let the number of ways be f_d(n). ... Is it true that
  lim_{n → ∞} f_d(n)^{1/2^n} = ∞?"

The same question is Problem 1.3 of Janson, Randall and Spencer, *Random dyadic tilings of the
unit square* (2002): "we do not yet know whether, for d ≥ 3 fixed, the 2^n-th root of A_{n,d}
approaches infinity".

Results, all for the closed boxes of `ℝ^d` themselves:

* `spencer_question_negative`: in no dimension does `f_d(n)^{1/2^n}` tend to infinity.
* `numTilings_le`: `f_d(n) ≤ 4^{(2^d - 1) 2^n}`.
* `exists_limit`: for `d ≥ 1` the limit exists, is finite, and lies in `[√d, 4^{2^d - 1}]`.
* `isTiling_iff_ncard`, `finite_tilings`: the definition of a packing is the source's.
* `criticalProb_pos`: the critical probability of dyadic percolation is strictly positive in every
  dimension, which answers open problem (ii) of Angel, Holroyd, Kozma, Wästlund and Winkler.

Method: induction on the dimension for tilings of *arbitrary regions* by dyadic boxes of
*arbitrary volume*. Look at the last coordinate. The boxes of full height cut a family `K` out of
the cross-section, and what is left is tiled separately above and below the middle. Choosing `K`
costs at most `|K| + τ` bits' worth of weight, where `τ` is the least number of boxes completing
`K` in one cross-section. Every point of the other half needs at least `τ` further boxes, so the
half that does not carry the running potential pays for the choice of `K`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace DyadicTilings

section Core

variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ]

/-- Tilings of the region `S` by boxes with indices in `B`; box `b` occupies the cells `c b`. -/
noncomputable def tilings (c : β → Finset α) (B : Finset β) (S : Finset α) : Finset (Finset β) := by
  classical
  exact B.powerset.filter (fun T => (T : Set β).PairwiseDisjoint c ∧ T.biUnion c = S)

lemma mem_tilings {c : β → Finset α} {B : Finset β} {S : Finset α} {T : Finset β} :
    T ∈ tilings c B S ↔ T ⊆ B ∧ (T : Set β).PairwiseDisjoint c ∧ T.biUnion c = S := by
  simp [tilings]

/-- Generating function of the tilings of `S`, counted by number of boxes. -/
noncomputable def Z (c : β → Finset α) (B : Finset β) (S : Finset α) (x : ℝ) : ℝ :=
  ∑ T ∈ tilings c B S, x ^ T.card

/-- Every region has tiling generating function at most `1` at `x`. -/
def Good (c : β → Finset α) (B : Finset β) (x : ℝ) : Prop :=
  ∀ S : Finset α, Z c B S x ≤ 1

lemma Z_nonneg (c : β → Finset α) (B : Finset β) (S : Finset α) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Z c B S x := sum_nonneg fun _ _ => pow_nonneg hx _

/-- Least number of boxes in a tiling of `S` (`0` when there is none). -/
noncomputable def tau (c : β → Finset α) (B : Finset β) (S : Finset α) : ℕ :=
  sInf {n | ∃ T ∈ tilings c B S, T.card = n}

lemma tau_le {c : β → Finset α} {B : Finset β} {S : Finset α} {T : Finset β}
    (hT : T ∈ tilings c B S) : tau c B S ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

lemma exists_tau {c : β → Finset α} {B : Finset β} {S : Finset α}
    (h : (tilings c B S).Nonempty) : ∃ T ∈ tilings c B S, T.card = tau c B S := by
  obtain ⟨T, hT⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ T ∈ tilings c B S, T.card = n}) ⟨_, T, hT, rfl⟩

/-- Gluing a disjoint family `K` with a tiling of the rest. -/
lemma union_mem_tilings {c : β → Finset α} {B : Finset β} {S : Finset α} {K T : Finset β}
    (hKB : K ⊆ B) (hKd : (K : Set β).PairwiseDisjoint c) (hKS : K.biUnion c ⊆ S)
    (hT : T ∈ tilings c B (S \ K.biUnion c)) : K ∪ T ∈ tilings c B S := by
  rw [mem_tilings] at hT ⊢
  obtain ⟨hTB, hTd, hTS⟩ := hT
  refine ⟨union_subset hKB hTB, ?_, ?_⟩
  · have key : ∀ b ∈ K, ∀ b' ∈ T, Disjoint (c b) (c b') := by
      intro b hb b' hb'
      rw [Finset.disjoint_left]
      intro a ha ha'
      have : a ∈ S \ K.biUnion c := by rw [← hTS]; exact mem_biUnion.2 ⟨b', hb', ha'⟩
      exact (mem_sdiff.1 this).2 (mem_biUnion.2 ⟨b, hb, ha⟩)
    intro b hb b' hb' hne
    simp only [coe_union, Set.mem_union, mem_coe] at hb hb'
    rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    · exact hKd hb hb' hne
    · exact key b hb b' hb'
    · exact (key b' hb' b hb).symm
    · exact hTd hb hb' hne
  · rw [union_biUnion, hTS, union_sdiff_of_subset hKS]

/-- A family and a tiling of the rest have no box in common. -/
lemma disjoint_of_tiling {c : β → Finset α} {B : Finset β} {S : Finset α} {K T : Finset β}
    (hc : ∀ b ∈ B, (c b).Nonempty) (hKB : K ⊆ B)
    (hT : T ∈ tilings c B (S \ K.biUnion c)) : Disjoint K T := by
  rw [Finset.disjoint_left]
  intro b hb hb'
  rw [mem_tilings] at hT
  obtain ⟨a, ha⟩ := hc b (hKB hb)
  have : a ∈ S \ K.biUnion c := by rw [← hT.2.2]; exact mem_biUnion.2 ⟨b, hb', ha⟩
  exact (mem_sdiff.1 this).2 (mem_biUnion.2 ⟨b, hb, ha⟩)

/-- Families `K` of disjoint boxes in `S` that extend to a tiling of `S`. -/
noncomputable def partials (c : β → Finset α) (B : Finset β) (S : Finset α) :
    Finset (Finset β) := by
  classical
  exact B.powerset.filter (fun K => (K : Set β).PairwiseDisjoint c ∧ K.biUnion c ⊆ S ∧
    (tilings c B (S \ K.biUnion c)).Nonempty)

lemma mem_partials {c : β → Finset α} {B : Finset β} {S : Finset α} {K : Finset β} :
    K ∈ partials c B S ↔ K ⊆ B ∧ (K : Set β).PairwiseDisjoint c ∧ K.biUnion c ⊆ S ∧
      (tilings c B (S \ K.biUnion c)).Nonempty := by
  simp [partials]

/-- The cost of choosing a partial family is paid by the boxes needed to complete it. -/
lemma sum_partials_le {c : β → Finset α} {B : Finset β} (hc : ∀ b ∈ B, (c b).Nonempty)
    {x : ℝ} (hx : 0 ≤ x) (hG : Good c B x) (S : Finset α) :
    ∑ K ∈ partials c B S, (x / 2) ^ (K.card + tau c B (S \ K.biUnion c)) ≤ 1 := by
  classical
  have hex : ∀ K ∈ partials c B S, ∃ T ∈ tilings c B (S \ K.biUnion c),
      T.card = tau c B (S \ K.biUnion c) := fun K hK => exists_tau (mem_partials.1 hK).2.2.2
  choose! F hF hFc using hex
  let e : Finset β → (Σ _ : Finset β, Finset β) := fun K => ⟨K ∪ F K, K⟩
  have hmem : ∀ K ∈ partials c B S,
      e K ∈ (tilings c B S).sigma (fun T => T.powerset) := by
    intro K hK
    obtain ⟨h1, h2, h3, _⟩ := mem_partials.1 hK
    rw [mem_sigma]
    exact ⟨union_mem_tilings h1 h2 h3 (hF K hK), mem_powerset.2 subset_union_left⟩
  have hinj : Set.InjOn e (partials c B S : Set (Finset β)) := by
    intro K _ K' _ h
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
    exact h.2
  calc ∑ K ∈ partials c B S, (x / 2) ^ (K.card + tau c B (S \ K.biUnion c))
      = ∑ K ∈ partials c B S, (x / 2) ^ (e K).1.card := by
        refine sum_congr rfl fun K hK => ?_
        obtain ⟨h1, _, _, _⟩ := mem_partials.1 hK
        simp only [e]
        rw [card_union_of_disjoint (disjoint_of_tiling hc h1 (hF K hK)), hFc K hK]
    _ = ∑ y ∈ (partials c B S).image e, (x / 2) ^ y.1.card :=
        (sum_image (f := fun y : (Σ _ : Finset β, Finset β) => (x / 2) ^ y.1.card) hinj).symm
    _ ≤ ∑ y ∈ (tilings c B S).sigma (fun T => T.powerset), (x / 2) ^ y.1.card := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg (by linarith) _
        intro y hy
        obtain ⟨K, hK, rfl⟩ := mem_image.1 hy
        exact hmem K hK
    _ = ∑ T ∈ tilings c B S, x ^ T.card := by
        rw [sum_sigma]
        refine sum_congr rfl fun T _ => ?_
        simp only [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [div_pow, mul_div_cancel₀]
        positivity
    _ ≤ 1 := hG S

/-- A binary hierarchy of intervals with universe `U`: a single interval, or an interval split
into two halves, each carrying a hierarchy. -/
inductive Line (c' : κ → Finset ι) : Finset κ → Finset ι → Prop
  | leaf (j : κ) (h : (c' j).Nonempty) : Line c' {j} (c' j)
  | node (j : κ) {L₁ L₂ : Finset κ} {U₁ U₂ : Finset ι} (h₁ : Line c' L₁ U₁) (h₂ : Line c' L₂ U₂)
      (hU : Disjoint U₁ U₂) (hj : c' j = U₁ ∪ U₂) (hj₁ : j ∉ L₁) (hj₂ : j ∉ L₂) :
      Line c' (insert j (L₁ ∪ L₂)) (U₁ ∪ U₂)

lemma Line.nonempty {c' : κ → Finset ι} {L : Finset κ} {U : Finset ι} (h : Line c' L U) :
    U.Nonempty := by
  induction h with
  | leaf j h => exact h
  | node j h₁ h₂ hU hj hj₁ hj₂ ih₁ ih₂ => exact ih₁.mono subset_union_left

lemma Line.sub {c' : κ → Finset ι} {L : Finset κ} {U : Finset ι} (h : Line c' L U) :
    ∀ j ∈ L, (c' j).Nonempty ∧ c' j ⊆ U := by
  induction h with
  | leaf j h => intro i hi; rw [mem_singleton] at hi; subst hi; exact ⟨h, Subset.rfl⟩
  | node j h₁ h₂ hU hj hj₁ hj₂ ih₁ ih₂ =>
    intro i hi
    rw [mem_insert, mem_union] at hi
    rcases hi with rfl | hi | hi
    · rw [hj]; exact ⟨h₁.nonempty.mono subset_union_left, Subset.rfl⟩
    · exact ⟨(ih₁ i hi).1, (ih₁ i hi).2.trans subset_union_left⟩
    · exact ⟨(ih₂ i hi).1, (ih₂ i hi).2.trans subset_union_right⟩

/-- Cells of a product box. -/
def pc (c : β → Finset α) (c' : κ → Finset ι) (p : β × κ) : Finset (α × ι) := c p.1 ×ˢ c' p.2

/-- The slice of `S` at height `u`. -/
def slice (S : Finset (α × ι)) (u : ι) : Finset α := (S.filter (fun p => p.2 = u)).image Prod.fst

lemma mem_slice {S : Finset (α × ι)} {u : ι} {a : α} : a ∈ slice S u ↔ (a, u) ∈ S := by
  simp [slice]

/-- Slicing a tiling gives a tiling of the slice. -/
lemma slice_tiling {c : β → Finset α} {c' : κ → Finset ι} {B : Finset β} {L : Finset κ}
    {S : Finset (α × ι)} {T : Finset (β × κ)} (hT : T ∈ tilings (pc c c') (B ×ˢ L) S) (u : ι) :
    (tilings c B (slice S u)).Nonempty := by
  classical
  rw [mem_tilings] at hT
  obtain ⟨hTB, hTd, hTS⟩ := hT
  refine ⟨(T.filter (fun p => u ∈ c' p.2)).image Prod.fst, mem_tilings.2 ⟨?_, ?_, ?_⟩⟩
  · intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    exact (mem_product.1 (hTB (mem_filter.1 hp).1)).1
  · intro b hb b' hb' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hb')
    obtain ⟨hp, hpu⟩ := mem_filter.1 hp
    obtain ⟨hq, hqu⟩ := mem_filter.1 hq
    have hpq : p ≠ q := fun h => hne (by rw [h])
    have := hTd (mem_coe.2 hp) (mem_coe.2 hq) hpq
    simp only [Function.onFun, pc, Finset.disjoint_product] at this
    rcases this with h | h
    · exact h
    · exact absurd hqu (Finset.disjoint_left.1 h hpu)
  · ext a
    rw [mem_slice, ← hTS]
    simp only [mem_biUnion, mem_image, mem_filter, pc, mem_product]
    constructor
    · rintro ⟨b, ⟨p, ⟨hp, hu⟩, rfl⟩, ha⟩
      exact ⟨p, hp, ha, hu⟩
    · rintro ⟨p, hp, ha, hu⟩
      exact ⟨p.1, ⟨p, ⟨hp, hu⟩, rfl⟩, ha⟩

end Core

section Induction

variable {α β ι κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ]

/-- The part of `S` over `U`, with the columns of `K` removed. -/
def rest (c : β → Finset α) (S : Finset (α × ι)) (K : Finset β) (U : Finset ι) :
    Finset (α × ι) := S.filter (fun p => p.2 ∈ U ∧ p.1 ∉ K.biUnion c)

omit [DecidableEq β] in
lemma slice_rest {c : β → Finset α} {S : Finset (α × ι)} {K : Finset β} {U : Finset ι} {u : ι}
    (hu : u ∈ U) : slice (rest c S K U) u = slice S u \ K.biUnion c := by
  ext a
  rw [mem_slice, mem_sdiff, mem_slice, rest, mem_filter]
  simp [hu]

/-- Boxes of `T` whose last side is `j`. -/
def atj (T : Finset (β × κ)) (j : κ) : Finset β := (T.filter (fun p => p.2 = j)).image Prod.fst

lemma mem_atj {T : Finset (β × κ)} {j : κ} {b : β} : b ∈ atj T j ↔ (b, j) ∈ T := by
  simp [atj]

lemma card_atj (T : Finset (β × κ)) (j : κ) :
    (atj T j).card = (T.filter (fun p => p.2 = j)).card := by
  apply card_image_of_injOn
  intro p hp q hq h
  have hp := (mem_filter.1 (mem_coe.1 hp)).2
  have hq := (mem_filter.1 (mem_coe.1 hq)).2
  exact Prod.ext h (hp.trans hq.symm)

/-- Boxes of `T` whose last side lies in `L`. -/
def inL (T : Finset (β × κ)) (L : Finset κ) : Finset (β × κ) := T.filter (fun p => p.2 ∈ L)

lemma atj_disj {c : β → Finset α} {c' : κ → Finset ι} {B : Finset β} {L : Finset κ}
    {S : Finset (α × ι)} {T : Finset (β × κ)} (hT : T ∈ tilings (pc c c') (B ×ˢ L) S) {j : κ}
    (hj : (c' j).Nonempty) : atj T j ⊆ B ∧ ((atj T j : Finset β) : Set β).PairwiseDisjoint c := by
  rw [mem_tilings] at hT
  obtain ⟨hTB, hTd, hTS⟩ := hT
  refine ⟨fun b hb => (mem_product.1 (hTB (mem_atj.1 hb))).1, ?_⟩
  intro b hb b' hb' hne
  have h1 := mem_atj.1 (mem_coe.1 hb)
  have h2 := mem_atj.1 (mem_coe.1 hb')
  have := hTd (mem_coe.2 h1) (mem_coe.2 h2) (fun h => hne (congrArg Prod.fst h))
  simp only [Function.onFun, pc, Finset.disjoint_product] at this
  rcases this with h | h
  · exact h
  · obtain ⟨u, hu⟩ := hj
    exact absurd hu (Finset.disjoint_left.1 h hu)

lemma atj_sub_slice {c : β → Finset α} {c' : κ → Finset ι} {B : Finset β} {L : Finset κ}
    {S : Finset (α × ι)} {T : Finset (β × κ)} (hT : T ∈ tilings (pc c c') (B ×ˢ L) S) {j : κ}
    {u : ι} (hu : u ∈ c' j) : (atj T j).biUnion c ⊆ slice S u := by
  rw [mem_tilings] at hT
  intro a ha
  obtain ⟨b, hb, ha⟩ := mem_biUnion.1 ha
  rw [mem_slice, ← hT.2.2]
  exact mem_biUnion.2 ⟨(b, j), mem_atj.1 hb, mem_product.2 ⟨ha, hu⟩⟩

/-- The part of a tiling below one child tiles the corresponding rest region. -/
lemma inL_tiling {c : β → Finset α} {c' : κ → Finset ι} {B : Finset β} {L L₁ : Finset κ}
    {U₁ : Finset ι} {S : Finset (α × ι)} {T : Finset (β × κ)}
    (hT : T ∈ tilings (pc c c') (B ×ˢ L) S) {j : κ}
    (h₁ : ∀ i ∈ L₁, c' i ⊆ U₁) (hj : U₁ ⊆ c' j) (hj₁ : j ∉ L₁)
    (hother : ∀ i ∈ L, i ≠ j → i ∉ L₁ → Disjoint (c' i) U₁) :
    inL T L₁ ∈ tilings (pc c c') (B ×ˢ L₁) (rest c S (atj T j) U₁) := by
  rw [mem_tilings] at hT ⊢
  obtain ⟨hTB, hTd, hTS⟩ := hT
  refine ⟨?_, hTd.subset (by intro p hp; exact (mem_filter.1 (mem_coe.1 hp)).1), ?_⟩
  · intro p hp
    obtain ⟨hp, hpL⟩ := mem_filter.1 hp
    exact mem_product.2 ⟨(mem_product.1 (hTB hp)).1, hpL⟩
  · ext q
    simp only [mem_biUnion, rest, mem_filter, inL]
    constructor
    · rintro ⟨p, ⟨hp, hpL⟩, hq⟩
      have hq' := mem_product.1 hq
      refine ⟨by rw [← hTS]; exact mem_biUnion.2 ⟨p, hp, hq⟩, h₁ _ hpL hq'.2, ?_⟩
      rintro ⟨b, hb, hqb⟩
      have hb := mem_atj.1 hb
      have hne : p ≠ (b, j) := by
        rintro rfl
        exact hj₁ hpL
      have := hTd (mem_coe.2 hp) (mem_coe.2 hb) hne
      simp only [Function.onFun, pc, Finset.disjoint_product] at this
      rcases this with h | h
      · exact Finset.disjoint_left.1 h hq'.1 hqb
      · exact Finset.disjoint_left.1 h hq'.2 (hj (h₁ _ hpL hq'.2))
    · rintro ⟨hqS, hqU, hqK⟩
      rw [← hTS] at hqS
      obtain ⟨p, hp, hq⟩ := mem_biUnion.1 hqS
      have hq' := mem_product.1 hq
      refine ⟨p, ⟨hp, ?_⟩, hq⟩
      by_contra hpL
      by_cases hpj : p.2 = j
      · exact hqK ⟨p.1, mem_atj.2 (by rw [← hpj]; exact hp), hq'.1⟩
      · exact Finset.disjoint_left.1 (hother _ (mem_product.1 (hTB hp)).2 hpj hpL) hq'.2 hqU

/-- Main induction over the hierarchy of the last coordinate. -/
theorem Z_line_le {c : β → Finset α} {c' : κ → Finset ι} {B : Finset β} {x : ℝ}
    (hc : ∀ b ∈ B, (c b).Nonempty) (hx0 : 0 < x) (hx1 : x ≤ 1) (hG : Good c B x)
    {L : Finset κ} {U : Finset ι} (hL : Line c' L U) :
    ∀ (S : Finset (α × ι)), ∀ u ∈ U,
      Z (pc c c') (B ×ˢ L) S ((x / 2) ^ 2) ≤ (x / 2) ^ tau c B (slice S u) := by
  have hy0 : 0 < x / 2 := by linarith
  have hy1 : x / 2 ≤ 1 := by linarith
  induction hL with
  | leaf j hj =>
    intro S u hu
    have hsub : ∀ T ∈ tilings (pc c c') (B ×ˢ {j}) S, atj T j ∈ tilings c B (slice S u) := by
      intro T hT
      obtain ⟨h1, h2⟩ := atj_disj hT hj
      refine mem_tilings.2 ⟨h1, h2, Subset.antisymm (atj_sub_slice hT hu) ?_⟩
      intro a ha
      rw [mem_slice, ← (mem_tilings.1 hT).2.2] at ha
      obtain ⟨p, hp, hq⟩ := mem_biUnion.1 ha
      have hpj : p.2 = j := by
        simpa using (mem_product.1 ((mem_tilings.1 hT).1 hp)).2
      exact mem_biUnion.2 ⟨p.1, mem_atj.2 (by rw [← hpj]; exact hp), (mem_product.1 hq).1⟩
    have hall : ∀ T ∈ tilings (pc c c') (B ×ˢ {j}) S, ∀ p ∈ T, p.2 = j := by
      intro T hT p hp
      simpa using (mem_product.1 ((mem_tilings.1 hT).1 hp)).2
    have hcard : ∀ T ∈ tilings (pc c c') (B ×ˢ {j}) S, T.card = (atj T j).card := by
      intro T hT
      rw [card_atj, filter_true_of_mem (hall T hT)]
    have hinj : Set.InjOn (fun T : Finset (β × κ) => atj T j)
        (tilings (pc c c') (B ×ˢ {j}) S : Set (Finset (β × κ))) := by
      intro T hT T' hT' h
      ext p
      have hiff : (p.1, j) ∈ T ↔ (p.1, j) ∈ T' := by
        rw [← mem_atj, ← mem_atj]; exact Finset.ext_iff.1 h p.1
      constructor
      · intro hp
        have := hall T (mem_coe.1 hT) p hp
        have hp' : p = (p.1, j) := Prod.ext rfl this
        rw [hp'] at hp ⊢
        exact hiff.1 hp
      · intro hp
        have := hall T' (mem_coe.1 hT') p hp
        have hp' : p = (p.1, j) := Prod.ext rfl this
        rw [hp'] at hp ⊢
        exact hiff.2 hp
    calc Z (pc c c') (B ×ˢ {j}) S ((x / 2) ^ 2)
        = ∑ T ∈ tilings (pc c c') (B ×ˢ {j}) S, ((x / 2) ^ 2) ^ (atj T j).card :=
          sum_congr rfl fun T hT => by rw [hcard T hT]
      _ = ∑ K ∈ (tilings (pc c c') (B ×ˢ {j}) S).image (fun T => atj T j),
            ((x / 2) ^ 2) ^ K.card :=
          (sum_image (f := fun K : Finset β => ((x / 2) ^ 2) ^ K.card) hinj).symm
      _ ≤ ∑ K ∈ tilings c B (slice S u), ((x / 2) ^ 2) ^ K.card := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro K hK
          obtain ⟨T, hT, rfl⟩ := mem_image.1 hK
          exact hsub T hT
      _ ≤ ∑ K ∈ tilings c B (slice S u), (x / 2) ^ tau c B (slice S u) * x ^ K.card := by
          refine sum_le_sum fun K hK => ?_
          rw [← pow_mul, two_mul, pow_add]
          have h1 : (x / 2) ^ K.card ≤ (x / 2) ^ tau c B (slice S u) :=
            pow_le_pow_of_le_one hy0.le hy1 (tau_le hK)
          have h2 : (x / 2) ^ K.card ≤ x ^ K.card :=
            pow_le_pow_left₀ hy0.le (by linarith) _
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (x / 2) ^ tau c B (slice S u) * Z c B (slice S u) x := by rw [← mul_sum]; rfl
      _ ≤ (x / 2) ^ tau c B (slice S u) * 1 :=
          mul_le_mul_of_nonneg_left (hG _) (by positivity)
      _ = _ := mul_one _
  | @node j L₁ L₂ U₁ U₂ h₁ h₂ hU hj hj₁ hj₂ ih₁ ih₂ =>
    intro S
    -- one-sided statement, symmetric in the two children
    have hL12 : ∀ i ∈ L₁, i ∉ L₂ := by
      intro i hi hi'
      obtain ⟨u, hu⟩ := (h₁.sub i hi).1
      exact Finset.disjoint_left.1 hU ((h₁.sub i hi).2 hu) ((h₂.sub i hi').2 hu)
    have hcj : (c' j).Nonempty := by rw [hj]; exact h₁.nonempty.mono subset_union_left
    classical
    let V : Finset (Finset β) := B.powerset.filter (fun K : Finset β =>
      (K : Set β).PairwiseDisjoint c ∧ ∀ u ∈ U₁ ∪ U₂, K.biUnion c ⊆ slice S u)
    let C : Finset (Σ _ : Finset β, Finset (β × κ) × Finset (β × κ)) :=
      V.sigma fun K => (tilings (pc c c') (B ×ˢ L₁) (rest c S K U₁)) ×ˢ
        (tilings (pc c c') (B ×ˢ L₂) (rest c S K U₂))
    let e : Finset (β × κ) → (Σ _ : Finset β, Finset (β × κ) × Finset (β × κ)) :=
      fun T => ⟨atj T j, (inL T L₁, inL T L₂)⟩
    have hmem : ∀ T ∈ tilings (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S, e T ∈ C := by
      intro T hT
      obtain ⟨k1, k2⟩ := atj_disj hT hcj
      refine mem_sigma.2 ⟨?_, mem_product.2 ⟨?_, ?_⟩⟩
      · refine mem_filter.2 ⟨mem_powerset.2 k1, k2, fun u hu => ?_⟩
        exact atj_sub_slice hT (by rw [hj]; exact hu)
      · refine inL_tiling hT (fun i hi => (h₁.sub i hi).2) (by rw [hj]; exact subset_union_left)
          hj₁ ?_
        intro i hi hij hi1
        have hi2 : i ∈ L₂ := by
          rcases mem_insert.1 hi with h | h
          · exact absurd h hij
          · exact (mem_union.1 h).resolve_left hi1
        exact (hU.mono_right (h₂.sub i hi2).2).symm
      · refine inL_tiling hT (fun i hi => (h₂.sub i hi).2) (by rw [hj]; exact subset_union_right)
          hj₂ ?_
        intro i hi hij hi2
        have hi1 : i ∈ L₁ := by
          rcases mem_insert.1 hi with h | h
          · exact absurd h hij
          · exact (mem_union.1 h).resolve_right hi2
        exact hU.mono_left (h₁.sub i hi1).2
    have hsplit : ∀ T ∈ tilings (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S, ∀ p : β × κ,
        p ∈ T ↔ (p.2 = j ∧ p.1 ∈ atj T j) ∨ p ∈ inL T L₁ ∨ p ∈ inL T L₂ := by
      intro T hT p
      simp only [mem_atj, inL, mem_filter]
      constructor
      · intro hp
        have := (mem_product.1 ((mem_tilings.1 hT).1 hp)).2
        rcases mem_insert.1 this with h | h
        · exact Or.inl ⟨h, by rw [← h]; exact hp⟩
        · rcases mem_union.1 h with h | h
          · exact Or.inr (Or.inl ⟨hp, h⟩)
          · exact Or.inr (Or.inr ⟨hp, h⟩)
      · rintro (⟨h, hp⟩ | h | h)
        · rw [← h] at hp; exact hp
        · exact h.1
        · exact h.1
    have hinj : Set.InjOn e
        (tilings (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S : Set (Finset (β × κ))) := by
      intro T hT T' hT' h
      simp only [e, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨ha, hb, hd⟩ := h
      ext p
      rw [hsplit T (mem_coe.1 hT) p, hsplit T' (mem_coe.1 hT') p, ha, hb, hd]
    have hcard : ∀ T ∈ tilings (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S,
        T.card = (e T).1.card + (e T).2.1.card + (e T).2.2.card := by
      intro T hT
      simp only [e, card_atj, inL]
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · congr 1
        ext p
        simp only [mem_union, mem_filter]
        constructor
        · intro hp
          have := (mem_product.1 ((mem_tilings.1 hT).1 hp)).2
          rcases mem_insert.1 this with h | h
          · exact Or.inl (Or.inl ⟨hp, h⟩)
          · rcases mem_union.1 h with h | h
            · exact Or.inl (Or.inr ⟨hp, h⟩)
            · exact Or.inr ⟨hp, h⟩
        · rintro ((h | h) | h) <;> exact h.1
      · rw [Finset.disjoint_left]
        intro p hp hp'
        have hp' := (mem_filter.1 hp').2
        rcases mem_union.1 hp with h | h
        · rw [(mem_filter.1 h).2] at hp'; exact hj₂ hp'
        · exact hL12 _ (mem_filter.1 h).2 hp'
      · rw [Finset.disjoint_left]
        intro p hp hp'
        have hp' := (mem_filter.1 hp').2
        rw [(mem_filter.1 hp).2] at hp'
        exact hj₁ hp'
    have hbound : Z (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S ((x / 2) ^ 2) ≤
        ∑ K ∈ V, ((x / 2) ^ 2) ^ K.card *
          (Z (pc c c') (B ×ˢ L₁) (rest c S K U₁) ((x / 2) ^ 2) *
            Z (pc c c') (B ×ˢ L₂) (rest c S K U₂) ((x / 2) ^ 2)) := by
      calc Z (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S ((x / 2) ^ 2)
          = ∑ T ∈ tilings (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S,
              ((x / 2) ^ 2) ^ ((e T).1.card + (e T).2.1.card + (e T).2.2.card) :=
            sum_congr rfl fun T hT => by rw [hcard T hT]
        _ = ∑ y ∈ (tilings (pc c c') (B ×ˢ insert j (L₁ ∪ L₂)) S).image e,
              ((x / 2) ^ 2) ^ (y.1.card + y.2.1.card + y.2.2.card) :=
            (sum_image (f := fun y : (Σ _ : Finset β, Finset (β × κ) × Finset (β × κ)) =>
              ((x / 2) ^ 2) ^ (y.1.card + y.2.1.card + y.2.2.card)) hinj).symm
        _ ≤ ∑ y ∈ C, ((x / 2) ^ 2) ^ (y.1.card + y.2.1.card + y.2.2.card) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro y hy
            obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
            exact hmem T hT
        _ = _ := by
            rw [sum_sigma]
            refine sum_congr rfl fun K _ => ?_
            rw [Z, Z, sum_mul_sum, ← sum_product', mul_sum]
            refine sum_congr rfl fun q _ => ?_
            rw [pow_add, pow_add, mul_assoc]
    -- the one-sided estimate
    have key : ∀ (f : Finset β → ℝ) (g : Finset β → ℝ) (u v : ι), u ∈ U₁ ∪ U₂ → v ∈ U₁ ∪ U₂ →
        (∀ K, 0 ≤ f K) → (∀ K, 0 ≤ g K) →
        (∀ K, f K ≤ (x / 2) ^ tau c B (slice S u \ K.biUnion c)) →
        (∀ K, g K ≤ (x / 2) ^ tau c B (slice S v \ K.biUnion c)) →
        (∀ K, f K ≠ 0 → (tilings c B (slice S u \ K.biUnion c)).Nonempty) →
        (∀ K, g K ≠ 0 → (tilings c B (slice S v \ K.biUnion c)).Nonempty) →
        ∑ K ∈ V, ((x / 2) ^ 2) ^ K.card * (f K * g K) ≤ (x / 2) ^ tau c B (slice S u) := by
      intro f g u v hu hv hf0 hg0 hf hg hfn hgn
      have step : ∀ K ∈ V, ((x / 2) ^ 2) ^ K.card * (f K * g K) ≤
          if K ∈ partials c B (slice S v) then
            (x / 2) ^ tau c B (slice S u) *
              (x / 2) ^ (K.card + tau c B (slice S v \ K.biUnion c)) else 0 := by
        intro K hK
        obtain ⟨hKB, hKd, hKS⟩ := mem_filter.1 hK
        have hKB := mem_powerset.1 hKB
        by_cases hzero : f K * g K = 0
        · rw [hzero, mul_zero]
          split_ifs
          · positivity
          · exact le_rfl
        · have hfK : f K ≠ 0 := fun h => hzero (by rw [h, zero_mul])
          have hgK : g K ≠ 0 := fun h => hzero (by rw [h, mul_zero])
          have hpart : K ∈ partials c B (slice S v) :=
            mem_partials.2 ⟨hKB, hKd, hKS v hv, hgn K hgK⟩
          rw [ite_eq_left hpart]
          obtain ⟨T, hT, hTc⟩ := exists_tau (hfn K hfK)
          have htau : tau c B (slice S u) ≤ K.card + tau c B (slice S u \ K.biUnion c) := by
            refine (tau_le (union_mem_tilings hKB hKd (hKS u hu) hT)).trans ?_
            rw [← hTc]
            exact card_union_le _ _
          have h1 : (x / 2) ^ K.card * f K ≤ (x / 2) ^ tau c B (slice S u) := by
            calc (x / 2) ^ K.card * f K
                ≤ (x / 2) ^ K.card * (x / 2) ^ tau c B (slice S u \ K.biUnion c) :=
                  mul_le_mul_of_nonneg_left (hf K) (by positivity)
              _ = (x / 2) ^ (K.card + tau c B (slice S u \ K.biUnion c)) := (pow_add _ _ _).symm
              _ ≤ _ := pow_le_pow_of_le_one hy0.le hy1 htau
          have h2 : (x / 2) ^ K.card * g K ≤
              (x / 2) ^ (K.card + tau c B (slice S v \ K.biUnion c)) := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_left (hg K) (by positivity)
          calc ((x / 2) ^ 2) ^ K.card * (f K * g K)
              = ((x / 2) ^ K.card * f K) * ((x / 2) ^ K.card * g K) := by
                rw [← pow_mul, two_mul, pow_add]; ring
            _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (by positivity) (hg0 K)) (by positivity)
      calc ∑ K ∈ V, ((x / 2) ^ 2) ^ K.card * (f K * g K)
          ≤ ∑ K ∈ V, (if K ∈ partials c B (slice S v) then
              (x / 2) ^ tau c B (slice S u) *
                (x / 2) ^ (K.card + tau c B (slice S v \ K.biUnion c)) else 0) := sum_le_sum step
        _ = ∑ K ∈ V.filter (fun K => K ∈ partials c B (slice S v)),
              (x / 2) ^ tau c B (slice S u) *
                (x / 2) ^ (K.card + tau c B (slice S v \ K.biUnion c)) := (sum_filter _ _).symm
        _ ≤ ∑ K ∈ partials c B (slice S v), (x / 2) ^ tau c B (slice S u) *
                (x / 2) ^ (K.card + tau c B (slice S v \ K.biUnion c)) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro K hK
            exact (mem_filter.1 hK).2
        _ = (x / 2) ^ tau c B (slice S u) * ∑ K ∈ partials c B (slice S v),
                (x / 2) ^ (K.card + tau c B (slice S v \ K.biUnion c)) := (mul_sum _ _ _).symm
        _ ≤ (x / 2) ^ tau c B (slice S u) * 1 :=
            mul_le_mul_of_nonneg_left (sum_partials_le hc hx0.le hG _) (by positivity)
        _ = _ := mul_one _
    have hq0 : 0 ≤ (x / 2) ^ 2 := by positivity
    have hne : ∀ {M : Finset κ} {R : Finset (α × ι)} {w : ι},
        Z (pc c c') (B ×ˢ M) R ((x / 2) ^ 2) ≠ 0 → (tilings c B (slice R w)).Nonempty := by
      intro M R w h
      have : (tilings (pc c c') (B ×ˢ M) R).Nonempty := by
        by_contra hcon
        rw [not_nonempty_iff_eq_empty] at hcon
        exact h (by rw [Z, hcon, sum_empty])
      obtain ⟨T, hT⟩ := this
      exact slice_tiling hT w
    intro u hu
    refine hbound.trans ?_
    rcases mem_union.1 hu with hu1 | hu2
    · obtain ⟨v, hv⟩ := h₂.nonempty
      refine key (fun K => Z (pc c c') (B ×ˢ L₁) (rest c S K U₁) ((x / 2) ^ 2))
        (fun K => Z (pc c c') (B ×ˢ L₂) (rest c S K U₂) ((x / 2) ^ 2)) u v hu
        (mem_union_right _ hv) (fun K => Z_nonneg _ _ _ hq0) (fun K => Z_nonneg _ _ _ hq0)
        ?_ ?_ ?_ ?_
      · intro K; have := ih₁ (rest c S K U₁) u hu1; rwa [slice_rest hu1] at this
      · intro K; have := ih₂ (rest c S K U₂) v hv; rwa [slice_rest hv] at this
      · intro K h; have := hne (w := u) h; rwa [slice_rest hu1] at this
      · intro K h; have := hne (w := v) h; rwa [slice_rest hv] at this
    · obtain ⟨v, hv⟩ := h₁.nonempty
      have := key (fun K => Z (pc c c') (B ×ˢ L₂) (rest c S K U₂) ((x / 2) ^ 2))
        (fun K => Z (pc c c') (B ×ˢ L₁) (rest c S K U₁) ((x / 2) ^ 2)) u v hu
        (mem_union_left _ hv) (fun K => Z_nonneg _ _ _ hq0) (fun K => Z_nonneg _ _ _ hq0)
        ?_ ?_ ?_ ?_
      · refine le_trans (le_of_eq ?_) this
        exact sum_congr rfl fun K _ => by rw [mul_comm (Z _ _ (rest c S K U₁) _)]
      · intro K; have := ih₂ (rest c S K U₂) u hu2; rwa [slice_rest hu2] at this
      · intro K; have := ih₁ (rest c S K U₁) v hv; rwa [slice_rest hv] at this
      · intro K h; have := hne (w := u) h; rwa [slice_rest hu2] at this
      · intro K h; have := hne (w := v) h; rwa [slice_rest hv] at this

/-- Adding one coordinate turns the constant `x` into `x² / 4`. -/
theorem good_prod {c : β → Finset α} {c' : κ → Finset ι} {B : Finset β} {x : ℝ}
    (hc : ∀ b ∈ B, (c b).Nonempty) (hx0 : 0 < x) (hx1 : x ≤ 1) (hG : Good c B x)
    {L : Finset κ} {U : Finset ι} (hL : Line c' L U) :
    Good (pc c c') (B ×ˢ L) ((x / 2) ^ 2) := by
  intro S
  obtain ⟨u, hu⟩ := hL.nonempty
  exact (Z_line_le hc hx0 hx1 hG hL S u hu).trans (pow_le_one₀ (by linarith) (by linarith))

/-- Goodness is inherited along injective relabelings of boxes and cells. -/
theorem good_transfer {α' β' : Type*} [DecidableEq α'] [DecidableEq β']
    {c : β → Finset α} {B : Finset β} {c' : β' → Finset α'} {B' : Finset β'} {x : ℝ}
    (hx : 0 ≤ x) (hG : Good c' B' x) (e : β → β') (f : α → α') (he : Function.Injective e)
    (hf : Function.Injective f) (heB : ∀ b ∈ B, e b ∈ B')
    (hcell : ∀ b ∈ B, c' (e b) = (c b).image f) : Good c B x := by
  intro S
  have hmem : ∀ T ∈ tilings c B S, T.image e ∈ tilings c' B' (S.image f) := by
    intro T hT
    rw [mem_tilings] at hT ⊢
    obtain ⟨h1, h2, h3⟩ := hT
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb
      exact heB b₀ (h1 hb₀)
    · intro b hb b' hb' hne
      obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 (mem_coe.1 hb')
      simp only [Function.onFun]
      rw [hcell b₀ (h1 hb₀), hcell b₁ (h1 hb₁), disjoint_image hf]
      exact h2 (mem_coe.2 hb₀) (mem_coe.2 hb₁) (fun h => hne (by rw [h]))
    · rw [image_biUnion, ← h3, biUnion_image]
      exact biUnion_congr rfl fun b hb => hcell b (h1 hb)
  have hinj : Set.InjOn (fun T : Finset β => T.image e) (tilings c B S : Set (Finset β)) :=
    (image_injective he).injOn
  calc Z c B S x = ∑ T ∈ tilings c B S, x ^ (T.image e).card :=
        sum_congr rfl fun T _ => by rw [card_image_of_injective _ he]
    _ = ∑ T ∈ (tilings c B S).image (fun T => T.image e), x ^ T.card :=
        (sum_image (f := fun T : Finset β' => x ^ T.card) hinj).symm
    _ ≤ ∑ T ∈ tilings c' B' (S.image f), x ^ T.card := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hx _
        intro T hT
        obtain ⟨T₀, hT₀, rfl⟩ := mem_image.1 hT
        exact hmem T₀ hT₀
    _ ≤ 1 := hG _

end Induction

section Dyadic

/-- Index `(a, k)` stands for the dyadic interval `[k / 2^a, (k+1) / 2^a]`; here it is the set of
grid cells of side `2^-n` it contains. -/
def dcell (n : ℕ) (p : ℕ × ℕ) : Finset ℕ := Ico (p.2 * 2 ^ (n - p.1)) ((p.2 + 1) * 2 ^ (n - p.1))

/-- The dyadic intervals of order at most `n`. -/
def dline (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (2 ^ n)).filter (fun p => p.2 < 2 ^ p.1)

lemma mem_dline {n : ℕ} {p : ℕ × ℕ} : p ∈ dline n ↔ p.1 ≤ n ∧ p.2 < 2 ^ p.1 := by
  simp only [dline, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3.trans_le (Nat.pow_le_pow_right (by norm_num) h1)⟩, h3⟩

/-- Dyadic subintervals of `(a, k)` going down `m` levels. -/
def dsub : ℕ → ℕ → ℕ → Finset (ℕ × ℕ)
  | 0, a, k => {(a, k)}
  | m + 1, a, k => insert (a, k) (dsub m (a + 1) (2 * k) ∪ dsub m (a + 1) (2 * k + 1))

lemma mem_dsub (m : ℕ) : ∀ (a k : ℕ) (p : ℕ × ℕ), p ∈ dsub m a k ↔
    ∃ i ≤ m, p.1 = a + i ∧ k * 2 ^ i ≤ p.2 ∧ p.2 < (k + 1) * 2 ^ i := by
  induction m with
  | zero =>
    intro a k p
    simp only [dsub, mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, rfl, by simp, by simp⟩
    · rintro ⟨i, rfl, h1, h2, h3⟩
      simp only [pow_zero, mul_one, add_zero] at h1 h2 h3
      exact Prod.ext h1 (by simp only; omega)
  | succ m ih =>
    intro a k p
    simp only [dsub, mem_insert, mem_union, ih]
    constructor
    · rintro (rfl | ⟨i, hi, h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩)
      · exact ⟨0, by omega, rfl, by simp, by simp⟩
      · refine ⟨i + 1, by omega, by omega, ?_, ?_⟩
        · rw [pow_succ]; nlinarith
        · rw [pow_succ]; nlinarith [Nat.two_pow_pos i]
      · refine ⟨i + 1, by omega, by omega, ?_, ?_⟩
        · rw [pow_succ]; nlinarith
        · rw [pow_succ]; nlinarith
    · rintro ⟨i, hi, h1, h2, h3⟩
      rcases i with _ | i
      · left
        simp only [pow_zero, mul_one, add_zero] at h1 h2 h3
        exact Prod.ext h1 (by simp only; omega)
      · right
        rw [pow_succ] at h2 h3
        rcases lt_or_ge p.2 ((2 * k + 1) * 2 ^ i) with h | h
        · left
          exact ⟨i, by omega, by omega, by nlinarith, h⟩
        · right
          exact ⟨i, by omega, by omega, h, by nlinarith⟩

lemma dcell_nonempty (n : ℕ) (p : ℕ × ℕ) : (dcell n p).Nonempty := by
  rw [dcell, nonempty_Ico]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

lemma dcell_split (n a k : ℕ) (h : a + 1 ≤ n) :
    dcell n (a, k) = dcell n (a + 1, 2 * k) ∪ dcell n (a + 1, 2 * k + 1) := by
  have e : n - a = (n - (a + 1)) + 1 := by omega
  ext u
  simp only [dcell, mem_union, mem_Ico]
  rw [e, pow_succ]
  generalize 2 ^ (n - (a + 1)) = P
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge u ((2 * k + 1) * P) with h | h
    · left; exact ⟨by nlinarith, h⟩
    · right; exact ⟨h, by nlinarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩

lemma dcell_split_disj (n a k : ℕ) :
    Disjoint (dcell n (a + 1, 2 * k)) (dcell n (a + 1, 2 * k + 1)) := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  simp only [dcell, mem_Ico] at h1 h2
  omega

lemma line_dsub (n : ℕ) : ∀ (m a k : ℕ), a + m ≤ n →
    Line (dcell n) (dsub m a k) (dcell n (a, k)) := by
  intro m
  induction m with
  | zero => intro a k _; exact Line.leaf (c' := dcell n) (a, k) (dcell_nonempty _ _)
  | succ m ih =>
    intro a k h
    have h1 := ih (a + 1) (2 * k) (by omega)
    have h2 := ih (a + 1) (2 * k + 1) (by omega)
    have := Line.node (c' := dcell n) (a, k) h1 h2 (dcell_split_disj n a k)
      (dcell_split n a k (by omega))
      (by rw [mem_dsub]; rintro ⟨i, _, h, _⟩; simp only at h; omega)
      (by rw [mem_dsub]; rintro ⟨i, _, h, _⟩; simp only at h; omega)
    rw [← dcell_split n a k (by omega)] at this
    exact this

lemma line_dline (n : ℕ) : Line (dcell n) (dline n) (range (2 ^ n)) := by
  have h := line_dsub n n 0 0 (by omega)
  have e1 : dsub n 0 0 = dline n := by
    ext p
    rw [mem_dsub, mem_dline]
    constructor
    · rintro ⟨i, hi, h1, _, h3⟩
      rw [zero_add] at h1 h3
      rw [one_mul] at h3
      rw [h1]; exact ⟨hi, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨p.1, h1, by simp, by simp, by simpa using h2⟩
  have e2 : dcell n (0, 0) = range (2 ^ n) := by
    ext u; simp [dcell]
  rwa [e1, e2] at h

/-- Grid cells of the box with index `b`. -/
def cells {d : ℕ} (n : ℕ) (b : Fin d → ℕ × ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => dcell n (b i))

/-- All dyadic boxes of the unit cube with every side of order at most `n`. -/
def boxes (d n : ℕ) : Finset (Fin d → ℕ × ℕ) := Fintype.piFinset (fun _ => dline n)

lemma cells_nonempty {d : ℕ} (n : ℕ) (b : Fin d → ℕ × ℕ) : (cells n b).Nonempty := by
  rw [cells, Fintype.piFinset_nonempty]
  exact fun i => dcell_nonempty n _

/-- The constant in dimension `d`. -/
noncomputable def xd (d : ℕ) : ℝ := (1 / 4) ^ (2 ^ d - 1)

lemma xd_pos (d : ℕ) : 0 < xd d := by unfold xd; positivity

lemma xd_le_one (d : ℕ) : xd d ≤ 1 := by
  unfold xd; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma xd_succ (d : ℕ) : (xd d / 2) ^ 2 = xd (d + 1) := by
  unfold xd
  have h : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [h, pow_succ (1 / 4 : ℝ) (2 * (2 ^ d - 1)), pow_mul']
  ring

/-- **Uniform exponential bound.** In dimension `d`, for every region and every resolution,
the dyadic tilings of the region weighted by `4^{-(2^d-1)}` per box have total weight at most 1. -/
theorem good_dim (n : ℕ) : ∀ d : ℕ, Good (cells (d := d) n) (boxes d n) (xd d) := by
  intro d
  induction d with
  | zero =>
    intro S
    have hx : xd 0 = 1 := by simp [xd]
    rw [Z, hx]
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
    have : (tilings (cells (d := 0) n) (boxes 0 n) S).card ≤ 1 := by
      rw [card_le_one]
      have key : ∀ T ∈ tilings (cells (d := 0) n) (boxes 0 n) S,
          ∀ T' ∈ tilings (cells (d := 0) n) (boxes 0 n) S, T ⊆ T' := by
        intro T hT T' hT' b hb
        have hT := (mem_tilings.1 hT).2.2
        have hT' := (mem_tilings.1 hT').2.2
        obtain ⟨q, hq⟩ := cells_nonempty n b
        have hqS : q ∈ S := by rw [← hT]; exact mem_biUnion.2 ⟨b, hb, hq⟩
        rw [← hT'] at hqS
        obtain ⟨b', hb', _⟩ := mem_biUnion.1 hqS
        rwa [Subsingleton.elim b b']
      intro T hT T' hT'
      exact Subset.antisymm (key T hT T' hT') (key T' hT' T hT)
    exact_mod_cast this
  | succ d ih =>
    have h := good_prod (c := cells (d := d) n) (c' := dcell n) (B := boxes d n)
      (fun b _ => cells_nonempty n b) (xd_pos d) (xd_le_one d) ih (line_dline n)
    rw [xd_succ] at h
    refine good_transfer (xd_pos _).le h (fun b => (fun i => b i.succ, b 0))
      (fun x => (fun i => x i.succ, x 0)) ?_ ?_ ?_ ?_
    · intro b b' hb
      rw [Prod.mk.injEq] at hb
      funext i
      refine Fin.cases hb.2 (fun i => congrFun hb.1 i) i
    · intro b b' hb
      rw [Prod.mk.injEq] at hb
      funext i
      refine Fin.cases hb.2 (fun i => congrFun hb.1 i) i
    · intro b hb
      rw [boxes, Fintype.mem_piFinset] at hb
      exact mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => hb i.succ, hb 0⟩
    · intro b _
      ext ⟨y, u⟩
      simp only [pc, mem_product, cells, Fintype.mem_piFinset, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨Fin.cons u y, fun i => ?_, ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using h2
          · simpa using h1 i
        · funext i; simp
        · simp
      · rintro ⟨q, hq, h1, h2⟩
        refine ⟨fun i => ?_, ?_⟩
        · rw [← h1]; exact hq i.succ
        · rw [← h2]; exact hq 0

end Dyadic

section Geometry

/-- The closed dyadic box `∏ [k_i / 2^{a_i}, (k_i + 1) / 2^{a_i}]`. -/
noncomputable def dyadicBox {d : ℕ} (a k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.Icc (fun i => (k i : ℝ) / 2 ^ a i) (fun i => ((k i : ℝ) + 1) / 2 ^ a i)

/-- `B` is a dyadic box of volume `2^-n` inside the unit cube. -/
def IsDyadicBox (d n : ℕ) (B : Set (Fin d → ℝ)) : Prop :=
  ∃ a k : Fin d → ℕ, (∀ i, k i < 2 ^ a i) ∧ ∑ i, a i = n ∧ B = dyadicBox a k

/-- `T` is an `n`-tiling: dyadic boxes of volume `2^-n` with disjoint interiors whose union is the
unit cube. -/
structure IsTiling (d n : ℕ) (T : Set (Set (Fin d → ℝ))) : Prop where
  box : ∀ B ∈ T, IsDyadicBox d n B
  disj : T.PairwiseDisjoint interior
  cover : ⋃₀ T = Set.Icc 0 1

/-- `f_d(n)`: the number of ways to pack the `d`-dimensional unit cube with dyadic boxes of
volume `2^-n`. -/
noncomputable def numTilings (d n : ℕ) : ℕ := {T : Set (Set (Fin d → ℝ)) | IsTiling d n T}.ncard

/-- The box with index `b`. -/
noncomputable def rb {d : ℕ} (b : Fin d → ℕ × ℕ) : Set (Fin d → ℝ) :=
  dyadicBox (fun i => (b i).1) (fun i => (b i).2)

lemma mem_rb {d : ℕ} {b : Fin d → ℕ × ℕ} {x : Fin d → ℝ} : x ∈ rb b ↔
    ∀ i, ((b i).2 : ℝ) / 2 ^ (b i).1 ≤ x i ∧ x i ≤ (((b i).2 + 1 : ℕ) : ℝ) / 2 ^ (b i).1 := by
  simp only [rb, dyadicBox, Set.mem_Icc, Pi.le_def, forall_and, Nat.cast_add, Nat.cast_one]

lemma mem_interior_rb {d : ℕ} {b : Fin d → ℕ × ℕ} {x : Fin d → ℝ} : x ∈ interior (rb b) ↔
    ∀ i, ((b i).2 : ℝ) / 2 ^ (b i).1 < x i ∧ x i < (((b i).2 + 1 : ℕ) : ℝ) / 2 ^ (b i).1 := by
  have h : rb b = Set.pi Set.univ (fun i : Fin d => Set.Icc (((b i).2 : ℝ) / 2 ^ (b i).1)
      ((((b i).2 + 1 : ℕ) : ℝ) / 2 ^ (b i).1)) := by
    ext y
    rw [mem_rb]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rw [h, interior_pi_set Set.finite_univ]
  simp only [interior_Icc, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioo]

lemma div_le_iff_scaled {n a : ℕ} (h : a ≤ n) (c : ℕ) (x : ℝ) :
    (c : ℝ) / 2 ^ a ≤ x ↔ ((c * 2 ^ (n - a) : ℕ) : ℝ) ≤ x * 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ (n - a) := by positivity
  have e : (2 : ℝ) ^ n = 2 ^ a * 2 ^ (n - a) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [div_le_iff₀ (by positivity), e, ← mul_assoc]
  push_cast
  exact ⟨fun h => mul_le_mul_of_nonneg_right h hp.le, fun h => le_of_mul_le_mul_right h hp⟩

lemma le_div_iff_scaled {n a : ℕ} (h : a ≤ n) (c : ℕ) (x : ℝ) :
    x ≤ (c : ℝ) / 2 ^ a ↔ x * 2 ^ n ≤ ((c * 2 ^ (n - a) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < 2 ^ (n - a) := by positivity
  have e : (2 : ℝ) ^ n = 2 ^ a * 2 ^ (n - a) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [le_div_iff₀ (by positivity), e, ← mul_assoc]
  push_cast
  exact ⟨fun h => mul_le_mul_of_nonneg_right h hp.le, fun h => le_of_mul_le_mul_right h hp⟩

lemma nat_le_half {m q : ℕ} : (m : ℝ) ≤ (q : ℝ) + 1 / 2 ↔ m ≤ q := by
  constructor
  · intro h
    by_contra hc
    have : (q : ℝ) + 1 ≤ m := by exact_mod_cast Nat.lt_of_not_le hc
    linarith
  · intro h
    have : (m : ℝ) ≤ q := by exact_mod_cast h
    linarith

lemma half_le_nat {m q : ℕ} : (q : ℝ) + 1 / 2 ≤ (m : ℝ) ↔ q < m := by
  constructor
  · intro h
    by_contra hc
    have : (m : ℝ) ≤ q := by exact_mod_cast Nat.le_of_not_lt hc
    linarith
  · intro h
    have : (q : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

/-- Centre of the grid cell `q`. -/
noncomputable def mid {d : ℕ} (n : ℕ) (q : Fin d → ℕ) : Fin d → ℝ :=
  fun i => ((q i : ℝ) + 1 / 2) / 2 ^ n

lemma mid_mul {d : ℕ} (n : ℕ) (q : Fin d → ℕ) (i : Fin d) :
    mid n q i * 2 ^ n = (q i : ℝ) + 1 / 2 := by
  rw [mid, div_mul_cancel₀]
  positivity

lemma mem_cells {d n : ℕ} {b : Fin d → ℕ × ℕ} {q : Fin d → ℕ} : q ∈ cells n b ↔
    ∀ i, (b i).2 * 2 ^ (n - (b i).1) ≤ q i ∧ q i < ((b i).2 + 1) * 2 ^ (n - (b i).1) := by
  simp only [cells, Fintype.mem_piFinset, dcell, mem_Ico]

lemma mid_mem_rb {d n : ℕ} {b : Fin d → ℕ × ℕ} (hb : ∀ i, (b i).1 ≤ n) (q : Fin d → ℕ) :
    mid n q ∈ rb b ↔ q ∈ cells n b := by
  rw [mem_rb, mem_cells]
  refine forall_congr' fun i => ?_
  rw [div_le_iff_scaled (hb i), le_div_iff_scaled (hb i), mid_mul, nat_le_half, half_le_nat]

lemma mid_mem_interior {d n : ℕ} {b : Fin d → ℕ × ℕ} (hb : ∀ i, (b i).1 ≤ n) (q : Fin d → ℕ) :
    mid n q ∈ interior (rb b) ↔ q ∈ cells n b := by
  rw [mem_interior_rb, mem_cells]
  refine forall_congr' fun i => ?_
  rw [← not_le, ← not_le, div_le_iff_scaled (hb i), le_div_iff_scaled (hb i), mid_mul,
    nat_le_half, half_le_nat, not_lt, not_le]

lemma floor_mem_cells {d n : ℕ} {b : Fin d → ℕ × ℕ} (hb : ∀ i, (b i).1 ≤ n) {x : Fin d → ℝ}
    (hx : x ∈ interior (rb b)) : (fun i => ⌊x i * 2 ^ n⌋₊) ∈ cells n b := by
  rw [mem_interior_rb] at hx
  rw [mem_cells]
  intro i
  obtain ⟨h1, h2⟩ := hx i
  have h1' := (div_le_iff_scaled (hb i) _ _).1 h1.le
  have h2' : x i * 2 ^ n < ((((b i).2 + 1) * 2 ^ (n - (b i).1) : ℕ) : ℝ) := by
    rw [← not_le, ← div_le_iff_scaled (hb i), not_le]; exact h2
  refine ⟨Nat.le_floor h1', ?_⟩
  rw [Nat.floor_lt (le_trans (Nat.cast_nonneg _) h1')]
  exact h2'

lemma disjoint_interior_iff {d n : ℕ} {b b' : Fin d → ℕ × ℕ} (hb : ∀ i, (b i).1 ≤ n)
    (hb' : ∀ i, (b' i).1 ≤ n) :
    Disjoint (interior (rb b)) (interior (rb b')) ↔ Disjoint (cells n b) (cells n b') := by
  rw [Set.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h q hq hq'
    exact h ((mid_mem_interior hb q).2 hq) ((mid_mem_interior hb' q).2 hq')
  · intro h x hx hx'
    exact h (floor_mem_cells hb hx) (floor_mem_cells hb' hx')

lemma rb_injective {d : ℕ} : Function.Injective (rb (d := d)) := by
  intro b b' h
  have hlo : ∀ c : Fin d → ℕ × ℕ, (fun i => ((c i).2 : ℝ) / 2 ^ (c i).1) ∈ rb c := by
    intro c
    rw [mem_rb]
    intro i
    refine ⟨le_rfl, ?_⟩
    gcongr
    exact Nat.le_succ _
  have hhi : ∀ c : Fin d → ℕ × ℕ, (fun i => (((c i).2 + 1 : ℕ) : ℝ) / 2 ^ (c i).1) ∈ rb c := by
    intro c
    rw [mem_rb]
    intro i
    refine ⟨?_, le_rfl⟩
    gcongr
    exact Nat.le_succ _
  have l1 := hlo b; rw [h, mem_rb] at l1
  have l2 := hlo b'; rw [← h, mem_rb] at l2
  have u1 := hhi b; rw [h, mem_rb] at u1
  have u2 := hhi b'; rw [← h, mem_rb] at u2
  funext i
  have e1 : ((b i).2 : ℝ) / 2 ^ (b i).1 = ((b' i).2 : ℝ) / 2 ^ (b' i).1 :=
    le_antisymm (l2 i).1 (l1 i).1
  have e2 : (((b i).2 + 1 : ℕ) : ℝ) / 2 ^ (b i).1 = (((b' i).2 + 1 : ℕ) : ℝ) / 2 ^ (b' i).1 :=
    le_antisymm (u1 i).2 (u2 i).2
  have e3 : (1 : ℝ) / 2 ^ (b i).1 = 1 / 2 ^ (b' i).1 := by
    have h1 : (((b i).2 + 1 : ℕ) : ℝ) / 2 ^ (b i).1 - ((b i).2 : ℝ) / 2 ^ (b i).1
        = 1 / 2 ^ (b i).1 := by rw [← sub_div]; push_cast; ring
    have h2 : (((b' i).2 + 1 : ℕ) : ℝ) / 2 ^ (b' i).1 - ((b' i).2 : ℝ) / 2 ^ (b' i).1
        = 1 / 2 ^ (b' i).1 := by rw [← sub_div]; push_cast; ring
    rw [← h1, ← h2, e1, e2]
  have e4 : (2 : ℝ) ^ (b i).1 = 2 ^ (b' i).1 := by
    have := congrArg (fun t : ℝ => t⁻¹) e3
    simpa using this
  have e5 : (b i).1 = (b' i).1 := pow_right_injective₀ (by norm_num) (by norm_num) e4
  have e6 : ((b i).2 : ℝ) = (b' i).2 := by
    rw [e4] at e1
    have hp : (2 : ℝ) ^ (b' i).1 ≠ 0 := by positivity
    field_simp at e1
    exact e1
  exact Prod.ext e5 (by exact_mod_cast e6)

/-- Indices of the dyadic boxes of volume `2^-n`. -/
def tiles (d n : ℕ) : Finset (Fin d → ℕ × ℕ) := (boxes d n).filter (fun b => ∑ i, (b i).1 = n)

/-- All grid cells of the unit cube. -/
def grid (d n : ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ => range (2 ^ n))

lemma mem_boxes {d n : ℕ} {b : Fin d → ℕ × ℕ} :
    b ∈ boxes d n ↔ ∀ i, (b i).1 ≤ n ∧ (b i).2 < 2 ^ (b i).1 := by
  simp only [boxes, Fintype.mem_piFinset, mem_dline]

lemma mem_tiles {d n : ℕ} {b : Fin d → ℕ × ℕ} :
    b ∈ tiles d n ↔ (∀ i, (b i).2 < 2 ^ (b i).1) ∧ ∑ i, (b i).1 = n := by
  rw [tiles, mem_filter, mem_boxes]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i => (h1 i).2, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨?_, h1 i⟩, h2⟩
    rw [← h2]
    exact single_le_sum (f := fun i => (b i).1) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma tiles_le {d n : ℕ} {b : Fin d → ℕ × ℕ} (hb : b ∈ tiles d n) (i : Fin d) : (b i).1 ≤ n :=
  (mem_boxes.1 (mem_filter.1 hb).1 i).1

lemma isDyadicBox_iff {d n : ℕ} {B : Set (Fin d → ℝ)} :
    IsDyadicBox d n B ↔ ∃ b ∈ tiles d n, rb b = B := by
  constructor
  · rintro ⟨a, k, h1, h2, rfl⟩
    exact ⟨fun i => (a i, k i), mem_tiles.2 ⟨h1, h2⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, _, (mem_tiles.1 hb).1, (mem_tiles.1 hb).2, rfl⟩

lemma rb_sub_cube {d : ℕ} {b : Fin d → ℕ × ℕ} (hb : ∀ i, (b i).2 < 2 ^ (b i).1) :
    rb b ⊆ Set.Icc 0 1 := by
  intro x hx
  rw [mem_rb] at hx
  refine ⟨fun i => le_trans (by simp only [Pi.zero_apply]; positivity) (hx i).1,
    fun i => le_trans (hx i).2 ?_⟩
  rw [Pi.one_apply, div_le_one (by positivity)]
  exact_mod_cast hb i

lemma cover_iff {d n : ℕ} {T : Finset (Fin d → ℕ × ℕ)} (hT : T ⊆ tiles d n) :
    (⋃ b ∈ T, rb b) = Set.Icc (0 : Fin d → ℝ) 1 ↔ T.biUnion (cells n) = grid d n := by
  constructor
  · intro h
    ext q
    rw [mem_biUnion]
    constructor
    · rintro ⟨b, hb, hq⟩
      rw [grid, Fintype.mem_piFinset]
      intro i
      rw [mem_range]
      have hq := (mem_cells.1 hq i).2
      have hk := (mem_tiles.1 (hT hb)).1 i
      have ha := tiles_le (hT hb) i
      calc q i < ((b i).2 + 1) * 2 ^ (n - (b i).1) := hq
        _ ≤ 2 ^ (b i).1 * 2 ^ (n - (b i).1) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' ha]
    · intro hq
      rw [grid, Fintype.mem_piFinset] at hq
      have hm : mid n q ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
        refine ⟨fun i => ?_, fun i => ?_⟩
        · simp only [Pi.zero_apply, mid]; positivity
        · simp only [Pi.one_apply, mid]
          rw [div_le_one (by positivity)]
          have : q i + 1 ≤ 2 ^ n := mem_range.1 (hq i)
          have : (q i : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast this
          linarith
      rw [← h] at hm
      simp only [Set.mem_iUnion, exists_prop] at hm
      obtain ⟨b, hb, hx⟩ := hm
      exact ⟨b, hb, (mid_mem_rb (tiles_le (hT hb)) q).1 hx⟩
  · intro h
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨b, hb, hx⟩
      exact rb_sub_cube (mem_tiles.1 (hT hb)).1 hx
    · intro hx
      have h0 : ∀ i, 0 ≤ x i := fun i => hx.1 i
      have h1 : ∀ i, x i ≤ 1 := fun i => hx.2 i
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      set q : Fin d → ℕ := fun i => min ⌊x i * 2 ^ n⌋₊ (2 ^ n - 1) with hq
      have hqg : q ∈ grid d n := by
        rw [grid, Fintype.mem_piFinset]
        intro i
        rw [mem_range, hq]
        have := min_le_right ⌊x i * 2 ^ n⌋₊ (2 ^ n - 1)
        simp only
        omega
      rw [← h, mem_biUnion] at hqg
      obtain ⟨b, hb, hqb⟩ := hqg
      refine ⟨b, hb, mem_rb.2 fun i => ?_⟩
      have hab := tiles_le (hT hb) i
      obtain ⟨c1, c2⟩ := mem_cells.1 hqb i
      rw [div_le_iff_scaled hab, le_div_iff_scaled hab]
      have hx0 : 0 ≤ x i * 2 ^ n := mul_nonneg (h0 i) (by positivity)
      constructor
      · have hle : q i ≤ ⌊x i * 2 ^ n⌋₊ := min_le_left _ _
        calc (((b i).2 * 2 ^ (n - (b i).1) : ℕ) : ℝ) ≤ (⌊x i * 2 ^ n⌋₊ : ℝ) := by
              exact_mod_cast c1.trans hle
          _ ≤ x i * 2 ^ n := Nat.floor_le hx0
      · have hup : x i * 2 ^ n ≤ ((q i + 1 : ℕ) : ℝ) := by
          rcases le_total ⌊x i * 2 ^ n⌋₊ (2 ^ n - 1) with hc | hc
          · have : q i = ⌊x i * 2 ^ n⌋₊ := min_eq_left hc
            rw [this]
            push_cast
            exact (Nat.lt_floor_add_one _).le
          · have : q i = 2 ^ n - 1 := min_eq_right hc
            rw [this, Nat.sub_add_cancel hpos]
            push_cast
            have := mul_le_mul_of_nonneg_right (h1 i) (show (0 : ℝ) ≤ 2 ^ n by positivity)
            linarith
        refine hup.trans ?_
        exact_mod_cast c2

/-- The combinatorial model of the tilings. -/
noncomputable def model (d n : ℕ) : Finset (Finset (Fin d → ℕ × ℕ)) :=
  tilings (cells n) (tiles d n) (grid d n)

lemma mem_model {d n : ℕ} {T : Finset (Fin d → ℕ × ℕ)} :
    T ∈ model d n ↔ T ⊆ tiles d n ∧ IsTiling d n (rb '' (T : Set (Fin d → ℕ × ℕ))) := by
  rw [model, mem_tilings]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · rintro B ⟨b, hb, rfl⟩
      exact isDyadicBox_iff.2 ⟨b, h1 hb, rfl⟩
    · rintro B ⟨b, hb, rfl⟩ B' ⟨b', hb', rfl⟩ hne
      refine (disjoint_interior_iff (tiles_le (h1 hb)) (tiles_le (h1 hb'))).2 ?_
      exact h2 hb hb' (fun h => hne (by rw [h]))
    · rw [Set.sUnion_image]
      exact (cover_iff h1).2 h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · intro b hb b' hb' hne
      refine (disjoint_interior_iff (tiles_le (h1 hb)) (tiles_le (h1 hb'))).1 ?_
      exact h2.disj ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩ (fun h => hne (rb_injective h))
    · refine (cover_iff h1).1 ?_
      have := h2.cover
      rwa [Set.sUnion_image] at this

lemma exists_index {d n : ℕ} {T : Set (Set (Fin d → ℝ))} (hT : ∀ B ∈ T, IsDyadicBox d n B) :
    ∃ T' ⊆ tiles d n, rb '' (T' : Set (Fin d → ℕ × ℕ)) = T := by
  classical
  refine ⟨(tiles d n).filter (fun b => rb b ∈ T), filter_subset _ _, ?_⟩
  ext B
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (mem_filter.1 (mem_coe.1 hb)).2
  · intro hB
    obtain ⟨b, hb, rfl⟩ := isDyadicBox_iff.1 (hT B hB)
    exact ⟨b, mem_coe.2 (mem_filter.2 ⟨hb, hB⟩), rfl⟩

lemma coe_image_injective {d : ℕ} :
    Function.Injective (fun T : Finset (Fin d → ℕ × ℕ) => rb '' (T : Set (Fin d → ℕ × ℕ))) :=
  fun _ _ h => coe_injective (rb_injective.image_injective h)

theorem numTilings_eq (d n : ℕ) : numTilings d n = (model d n).card := by
  have : {T : Set (Set (Fin d → ℝ)) | IsTiling d n T} =
      (fun T : Finset (Fin d → ℕ × ℕ) => rb '' (T : Set (Fin d → ℕ × ℕ))) ''
        (model d n : Set (Finset (Fin d → ℕ × ℕ))) := by
    ext T
    constructor
    · intro hT
      obtain ⟨T', hT', rfl⟩ := exists_index hT.box
      exact ⟨T', mem_coe.2 (mem_model.2 ⟨hT', hT⟩), rfl⟩
    · rintro ⟨T', hT', rfl⟩
      exact (mem_model.1 (mem_coe.1 hT')).2
  rw [numTilings, this, Set.ncard_image_of_injective _ coe_image_injective, Set.ncard_coe_finset]

/-- There are finitely many `n`-tilings, so `numTilings` is a genuine count. -/
theorem finite_tilings (d n : ℕ) : {T : Set (Set (Fin d → ℝ)) | IsTiling d n T}.Finite := by
  refine ((model d n).finite_toSet.image
    (fun T : Finset (Fin d → ℕ × ℕ) => rb '' (T : Set (Fin d → ℕ × ℕ)))).subset fun T hT => ?_
  obtain ⟨T', hT', rfl⟩ := exists_index (IsTiling.box hT)
  exact ⟨T', mem_coe.2 (mem_model.2 ⟨hT', hT⟩), rfl⟩

lemma card_cells {d n : ℕ} {b : Fin d → ℕ × ℕ} (hb : b ∈ tiles d n) :
    2 ^ n * (cells n b).card = (grid d n).card := by
  rw [cells, grid, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [dcell, Nat.card_Ico, card_range]
  have h1 : (2 : ℕ) ^ n = ∏ i, 2 ^ (b i).1 := by
    rw [prod_pow_eq_pow_sum, (mem_tiles.1 hb).2]
  conv_lhs => rw [h1]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Nat.sub_mul, Nat.add_sub_cancel_left, one_mul, ← pow_add,
    Nat.add_sub_cancel' (tiles_le hb i)]

lemma grid_card_pos (d n : ℕ) : 0 < (grid d n).card := by
  rw [grid, Fintype.card_piFinset]
  exact prod_pos fun _ _ => by rw [card_range]; positivity

/-- A disjoint family of boxes covers the cube exactly when it has `2^n` members. -/
lemma cover_iff_card {d n : ℕ} {T : Finset (Fin d → ℕ × ℕ)} (hT : T ⊆ tiles d n)
    (hd : (T : Set (Fin d → ℕ × ℕ)).PairwiseDisjoint (cells n)) :
    T.biUnion (cells n) = grid d n ↔ T.card = 2 ^ n := by
  have hcard : 2 ^ n * (T.biUnion (cells n)).card = T.card * (grid d n).card := by
    rw [card_biUnion (fun b hb b' hb' h => hd hb hb' h), mul_sum,
      sum_congr rfl fun b hb => card_cells (hT hb), sum_const, smul_eq_mul]
  have hsub : T.biUnion (cells n) ⊆ grid d n := by
    intro q hq
    obtain ⟨b, hb, hq⟩ := mem_biUnion.1 hq
    rw [grid, Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    calc q i < ((b i).2 + 1) * 2 ^ (n - (b i).1) := (mem_cells.1 hq i).2
      _ ≤ 2 ^ (b i).1 * 2 ^ (n - (b i).1) :=
          Nat.mul_le_mul_right _ ((mem_tiles.1 (hT hb)).1 i)
      _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' (tiles_le (hT hb) i)]
  constructor
  · intro h
    rw [h] at hcard
    exact (Nat.eq_of_mul_eq_mul_right (grid_card_pos d n) hcard).symm
  · intro h
    rw [h] at hcard
    exact eq_of_subset_of_card_le hsub
      (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) hcard).ge

lemma card_of_mem_model {d n : ℕ} {T : Finset (Fin d → ℕ × ℕ)} (hT : T ∈ model d n) :
    T.card = 2 ^ n := by
  obtain ⟨h1, h2, h3⟩ := mem_tilings.1 hT
  exact (cover_iff_card h1 h2).1 h3

/-- **Fidelity check.** For families of dyadic boxes of volume `2^-n` with disjoint interiors,
covering the cube is the same as having exactly `2^n` members (the source's wording). -/
theorem isTiling_iff_ncard {d n : ℕ} {T : Set (Set (Fin d → ℝ))} :
    IsTiling d n T ↔ (∀ B ∈ T, IsDyadicBox d n B) ∧ T.PairwiseDisjoint interior ∧
      T.ncard = 2 ^ n := by
  constructor
  · intro h
    obtain ⟨T', hT', rfl⟩ := exists_index h.box
    refine ⟨h.box, h.disj, ?_⟩
    rw [Set.ncard_image_of_injective _ rb_injective, Set.ncard_coe_finset]
    exact card_of_mem_model (mem_model.2 ⟨hT', h⟩)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨T', hT', rfl⟩ := exists_index h1
    rw [Set.ncard_image_of_injective _ rb_injective, Set.ncard_coe_finset] at h3
    have hd : (T' : Set (Fin d → ℕ × ℕ)).PairwiseDisjoint (cells n) := by
      intro b hb b' hb' hne
      refine (disjoint_interior_iff (tiles_le (hT' hb)) (tiles_le (hT' hb'))).1 ?_
      exact h2 ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩ (fun h => hne (rb_injective h))
    exact (mem_model.1 (mem_tilings.2 ⟨hT', hd, (cover_iff_card hT' hd).2 h3⟩)).2

/-- **Main bound.** The number of packings is at most `4^{(2^d - 1) 2^n}`. -/
theorem numTilings_le (d n : ℕ) : numTilings d n ≤ 4 ^ ((2 ^ d - 1) * 2 ^ n) := by
  have hG : Good (cells n) (tiles d n) (xd d) :=
    good_transfer (xd_pos d).le (good_dim n d) id id Function.injective_id Function.injective_id
      (fun b hb => (mem_filter.1 hb).1) (fun b _ => by rw [image_id]; rfl)
  have h := hG (grid d n)
  have hZ : Z (cells n) (tiles d n) (grid d n) (xd d) = (numTilings d n : ℝ) * xd d ^ 2 ^ n := by
    rw [Z, numTilings_eq]
    rw [sum_congr rfl fun T hT => by rw [card_of_mem_model (d := d) (n := n) hT]]
    rw [sum_const, nsmul_eq_mul]
    rfl
  rw [hZ, xd, ← pow_mul, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
  exact_mod_cast h

end Geometry

section Limit

open Filter Topology

/-- The `s`-half of a box in coordinate `j`. -/
def half {d : ℕ} (j : Fin d) (s : ℕ) (b : Fin d → ℕ × ℕ) : Fin d → ℕ × ℕ :=
  Function.update b j ((b j).1 + 1, (b j).2 + s * 2 ^ (b j).1)

/-- Stretching the `s`-half of the cube onto the cube. -/
noncomputable def stretch {d : ℕ} (j : Fin d) (s : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  Function.update x j (2 * x j - s)

lemma half_lo (a k s : ℕ) (t : ℝ) :
    ((k + s * 2 ^ a : ℕ) : ℝ) / 2 ^ (a + 1) ≤ t ↔ (k : ℝ) / 2 ^ a ≤ 2 * t - s := by
  have hp : (0 : ℝ) < 2 ^ a := by positivity
  rw [div_le_iff₀ (by positivity), div_le_iff₀ hp, pow_succ]
  push_cast
  constructor <;> intro h <;> nlinarith

lemma half_hi (a k s : ℕ) (t : ℝ) :
    t ≤ ((k + s * 2 ^ a : ℕ) : ℝ) / 2 ^ (a + 1) ↔ 2 * t - s ≤ (k : ℝ) / 2 ^ a := by
  have hp : (0 : ℝ) < 2 ^ a := by positivity
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hp, pow_succ]
  push_cast
  constructor <;> intro h <;> nlinarith

lemma half_succ (a k s : ℕ) : k + s * 2 ^ a + 1 = (k + 1) + s * 2 ^ a := by ring

lemma mem_rb_half {d : ℕ} (j : Fin d) (s : ℕ) (b : Fin d → ℕ × ℕ) (x : Fin d → ℝ) :
    x ∈ rb (half j s b) ↔ stretch j s x ∈ rb b := by
  rw [mem_rb, mem_rb]
  refine forall_congr' fun i => ?_
  by_cases h : i = j
  · subst h
    simp only [half, stretch, Function.update_self]
    rw [half_succ, half_lo, half_hi]
  · simp only [half, stretch, Function.update_of_ne h]

lemma mem_interior_rb_half {d : ℕ} (j : Fin d) (s : ℕ) (b : Fin d → ℕ × ℕ) (x : Fin d → ℝ) :
    x ∈ interior (rb (half j s b)) ↔ stretch j s x ∈ interior (rb b) := by
  rw [mem_interior_rb, mem_interior_rb]
  refine forall_congr' fun i => ?_
  by_cases h : i = j
  · subst h
    simp only [half, stretch, Function.update_self]
    rw [half_succ, ← not_le, ← not_le, half_lo, half_hi, not_le, not_le]
  · simp only [half, stretch, Function.update_of_ne h]

lemma half_injective {d : ℕ} (j : Fin d) (s : ℕ) : Function.Injective (half j s) := by
  intro b b' h
  have hj := congrFun h j
  simp only [half, Function.update_self, Prod.mk.injEq, Nat.add_right_cancel_iff] at hj
  obtain ⟨h1, h2⟩ := hj
  funext i
  by_cases hi : i = j
  · subst hi
    rw [h1] at h2
    exact Prod.ext h1 (Nat.add_right_cancel h2)
  · have := congrFun h i
    simpa only [half, Function.update_of_ne hi] using this

lemma half_mem_tiles {d n : ℕ} (j : Fin d) {s : ℕ} (hs : s ≤ 1) {b : Fin d → ℕ × ℕ}
    (hb : b ∈ tiles d n) : half j s b ∈ tiles d (n + 1) := by
  obtain ⟨h1, h2⟩ := mem_tiles.1 hb
  refine mem_tiles.2 ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi
      simp only [half, Function.update_self]
      have hk := h1 i
      have : s * 2 ^ (b i).1 ≤ 1 * 2 ^ (b i).1 := Nat.mul_le_mul_right _ hs
      rw [pow_succ]
      omega
    · simp only [half, Function.update_of_ne hi]
      exact h1 i
  · have e : ∀ i, (half j s b i).1 = (b i).1 + if i = j then 1 else 0 := by
      intro i
      by_cases hi : i = j
      · subst hi; simp [half]
      · simp [half, hi]
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, h2, sum_ite_eq' univ j]
    simp

lemma half_zero_ne_one {d n : ℕ} (j : Fin d) {b b' : Fin d → ℕ × ℕ} (hb : b ∈ tiles d n) :
    half j 0 b ≠ half j 1 b' := by
  intro h
  have hj := congrFun h j
  simp only [half, Function.update_self, Prod.mk.injEq, Nat.add_right_cancel_iff] at hj
  have hk := (mem_tiles.1 hb).1 j
  rw [hj.1] at hk
  omega

lemma disjoint_interior_of_mem_model {d n : ℕ} {T : Finset (Fin d → ℕ × ℕ)}
    (hT : T ∈ model d n) {b b' : Fin d → ℕ × ℕ} (hb : b ∈ T) (hb' : b' ∈ T) (hne : b ≠ b') :
    Disjoint (interior (rb b)) (interior (rb b')) :=
  (mem_model.1 hT).2.disj ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩ (fun h => hne (rb_injective h))

/-- Two tilings of order `n`, one in each half of the cube. -/
noncomputable def join {d : ℕ} (j : Fin d) (P : Finset (Fin d → ℕ × ℕ) × Finset (Fin d → ℕ × ℕ)) :
    Finset (Fin d → ℕ × ℕ) := P.1.image (half j 0) ∪ P.2.image (half j 1)

lemma join_mem {d n : ℕ} (j : Fin d) {T₀ T₁ : Finset (Fin d → ℕ × ℕ)} (h₀ : T₀ ∈ model d n)
    (h₁ : T₁ ∈ model d n) : join j (T₀, T₁) ∈ model d (n + 1) := by
  have s₀ := (mem_model.1 h₀).1
  have s₁ := (mem_model.1 h₁).1
  have hsub : join j (T₀, T₁) ⊆ tiles d (n + 1) := by
    intro b hb
    rcases mem_union.1 hb with hb | hb
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
      exact half_mem_tiles j (by norm_num) (s₀ hc)
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
      exact half_mem_tiles j le_rfl (s₁ hc)
  have hcross : ∀ c ∈ T₀, ∀ c' ∈ T₁,
      Disjoint (interior (rb (half j 0 c))) (interior (rb (half j 1 c'))) := by
    intro c hc c' hc'
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_interior_rb_half, mem_interior_rb] at hx hx'
    have h1 := (hx j).2
    have h2 := (hx' j).1
    simp only [stretch, Function.update_self, Nat.cast_zero, Nat.cast_one, sub_zero] at h1 h2
    have h3 : (((c j).2 + 1 : ℕ) : ℝ) / 2 ^ (c j).1 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (mem_tiles.1 (s₀ hc)).1 j
    have h4 : (0 : ℝ) ≤ ((c' j).2 : ℝ) / 2 ^ (c' j).1 := by positivity
    linarith
  refine mem_model.2 ⟨hsub, ?_, ?_, ?_⟩
  · rintro B ⟨b, hb, rfl⟩
    exact isDyadicBox_iff.2 ⟨b, hsub hb, rfl⟩
  · rintro B ⟨b, hb, rfl⟩ B' ⟨b', hb', rfl⟩ hne
    have hne : b ≠ b' := fun h => hne (by rw [h])
    simp only [join, coe_union, Set.mem_union, mem_coe, mem_image] at hb hb'
    simp only [Function.onFun]
    rcases hb with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hb' with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      rw [mem_interior_rb_half] at hx hx'
      exact Set.disjoint_left.1 (disjoint_interior_of_mem_model h₀ hc hc'
        (fun h => hne (by rw [h]))) hx hx'
    · exact hcross c hc c' hc'
    · exact (hcross c' hc' c hc).symm
    · rw [Set.disjoint_left]
      intro x hx hx'
      rw [mem_interior_rb_half] at hx hx'
      exact Set.disjoint_left.1 (disjoint_interior_of_mem_model h₁ hc hc'
        (fun h => hne (by rw [h]))) hx hx'
  · apply Set.Subset.antisymm
    · rintro x ⟨B, ⟨b, hb, rfl⟩, hx⟩
      exact rb_sub_cube (mem_tiles.1 (hsub hb)).1 hx
    · intro x hx
      have c₀ := (mem_model.1 h₀).2.cover
      have c₁ := (mem_model.1 h₁).2.cover
      rw [Set.sUnion_image] at c₀ c₁ ⊢
      simp only [Set.mem_iUnion, exists_prop]
      have hx0 : ∀ i, 0 ≤ x i := fun i => hx.1 i
      have hx1 : ∀ i, x i ≤ 1 := fun i => hx.2 i
      rcases le_total (x j) (1 / 2) with h | h
      · have hs : stretch j 0 x ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
          refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i = j
          · subst hi; simp only [stretch, Function.update_self, Pi.zero_apply]
            have := hx0 i; push_cast; linarith
          · simp only [stretch, Function.update_of_ne hi]; exact hx0 i
          · subst hi; simp only [stretch, Function.update_self, Pi.one_apply]
            push_cast; linarith
          · simp only [stretch, Function.update_of_ne hi]; exact hx1 i
        rw [← c₀] at hs
        simp only [Set.mem_iUnion, exists_prop] at hs
        obtain ⟨b, hb, hxb⟩ := hs
        exact ⟨half j 0 b, mem_coe.2 (mem_union_left _ (mem_image_of_mem _ hb)),
          (mem_rb_half j 0 b x).2 hxb⟩
      · have hs : stretch j 1 x ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
          refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i = j
          · subst hi; simp only [stretch, Function.update_self, Pi.zero_apply]
            push_cast; linarith
          · simp only [stretch, Function.update_of_ne hi]; exact hx0 i
          · subst hi; simp only [stretch, Function.update_self, Pi.one_apply]
            have := hx1 i; push_cast; linarith
          · simp only [stretch, Function.update_of_ne hi]; exact hx1 i
        rw [← c₁] at hs
        simp only [Set.mem_iUnion, exists_prop] at hs
        obtain ⟨b, hb, hxb⟩ := hs
        exact ⟨half j 1 b, mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hb)),
          (mem_rb_half j 1 b x).2 hxb⟩

lemma mem_join_left {d n : ℕ} (j : Fin d) {T₀ T₁ : Finset (Fin d → ℕ × ℕ)}
    {b : Fin d → ℕ × ℕ} (hb : b ∈ tiles d n) : half j 0 b ∈ join j (T₀, T₁) ↔ b ∈ T₀ := by
  simp only [join, mem_union, mem_image]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · rwa [← half_injective j 0 h]
    · exact absurd h.symm (half_zero_ne_one j hb)
  · intro h; exact Or.inl ⟨b, h, rfl⟩

lemma mem_join_right {d n : ℕ} (j : Fin d) {T₀ T₁ : Finset (Fin d → ℕ × ℕ)}
    (h₀ : T₀ ⊆ tiles d n) {b : Fin d → ℕ × ℕ} : half j 1 b ∈ join j (T₀, T₁) ↔ b ∈ T₁ := by
  simp only [join, mem_union, mem_image]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact absurd h (half_zero_ne_one j (h₀ hc))
    · rwa [← half_injective j 1 h]
  · intro h; exact Or.inr ⟨b, h, rfl⟩

/-- Cutting the cube in half shows `f_d(n+1) ≥ f_d(n)²`. -/
theorem sq_le_numTilings_succ {d : ℕ} (hd : 0 < d) (n : ℕ) :
    numTilings d n ^ 2 ≤ numTilings d (n + 1) := by
  let j : Fin d := ⟨0, hd⟩
  rw [numTilings_eq, numTilings_eq, sq, ← card_product]
  refine card_le_card_of_injOn (join j) ?_ ?_
  · rintro ⟨T₀, T₁⟩ h
    obtain ⟨h₀, h₁⟩ := mem_product.1 (mem_coe.1 h)
    exact mem_coe.2 (join_mem j h₀ h₁)
  · rintro ⟨T₀, T₁⟩ h ⟨T₀', T₁'⟩ h' he
    obtain ⟨h₀, h₁⟩ := mem_product.1 (mem_coe.1 h)
    obtain ⟨h₀', h₁'⟩ := mem_product.1 (mem_coe.1 h')
    have s₀ := (mem_model.1 h₀).1
    have s₀' := (mem_model.1 h₀').1
    refine Prod.ext ?_ ?_
    · ext b
      constructor
      · intro hb
        have := (mem_join_left (T₁ := T₁) j (s₀ hb)).2 hb
        rw [he] at this
        exact (mem_join_left j (s₀ hb)).1 this
      · intro hb
        have := (mem_join_left (T₁ := T₁') j (s₀' hb)).2 hb
        rw [← he] at this
        exact (mem_join_left j (s₀' hb)).1 this
    · ext b
      rw [← mem_join_right (T₁ := T₁) j s₀, he, mem_join_right j s₀']

/-- The trivial tiling of order `0`. -/
lemma cube_mem_model (d : ℕ) : ({fun _ => (0, 0)} : Finset (Fin d → ℕ × ℕ)) ∈ model d 0 := by
  have ht : (fun _ => (0, 0) : Fin d → ℕ × ℕ) ∈ tiles d 0 := mem_tiles.2 ⟨by simp, by simp⟩
  refine mem_model.2 ⟨singleton_subset_iff.2 ht, ?_, ?_, ?_⟩
  · rintro B ⟨b, hb, rfl⟩
    rw [coe_singleton, Set.mem_singleton_iff] at hb
    subst hb
    exact isDyadicBox_iff.2 ⟨_, ht, rfl⟩
  · rw [coe_singleton, Set.image_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  · rw [coe_singleton, Set.image_singleton, Set.sUnion_singleton]
    ext x
    rw [mem_rb]
    simp only [Nat.cast_zero, pow_zero, div_one, zero_add, Nat.cast_one, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, forall_and]

/-- There are at least `d` tilings of order `1`, one for each direction. -/
theorem le_numTilings_one (d : ℕ) : d ≤ numTilings d 1 := by
  rw [numTilings_eq]
  let z : Fin d → ℕ × ℕ := fun _ => (0, 0)
  have hz : z ∈ tiles d 0 := mem_tiles.2 ⟨by simp [z], by simp [z]⟩
  have hcard : (univ : Finset (Fin d)).card ≤ (model d 1).card := by
    refine card_le_card_of_injOn (fun j => join j ({z}, {z})) ?_ ?_
    · intro j _
      exact mem_coe.2 (join_mem j (cube_mem_model d) (cube_mem_model d))
    · intro i _ j _ h
      by_contra hij
      have h1 : half i 0 z ∈ join j ({z}, {z}) := by
        have : half i 0 z ∈ join i ({z}, {z}) :=
          (mem_join_left i hz).2 (mem_singleton_self z)
        have h' : join i ({z}, {z}) = join j ({z}, {z}) := h
        rwa [h'] at this
      simp only [join, image_singleton, mem_union, mem_singleton] at h1
      have key : ∀ s, half i 0 z i ≠ half j s z i := by
        intro s hc
        simp [half, Function.update_of_ne hij, z] at hc
      rcases h1 with h1 | h1
      · exact key 0 (congrFun h1 i)
      · exact key 1 (congrFun h1 i)
  simpa using hcard

/-- The `2^n`-th root of the number of `n`-tilings. -/
noncomputable def root (d n : ℕ) : ℝ := (numTilings d n : ℝ) ^ ((1 : ℝ) / 2 ^ n)

theorem root_le (d n : ℕ) : root d n ≤ 4 ^ (2 ^ d - 1) := by
  have h : (numTilings d n : ℝ) ≤ ((4 : ℝ) ^ (2 ^ d - 1)) ^ ((2 : ℝ) ^ n) := by
    have := numTilings_le d n
    have h2 : (numTilings d n : ℝ) ≤ ((4 : ℝ) ^ (2 ^ d - 1)) ^ (2 ^ n) := by
      rw [← pow_mul]; exact_mod_cast this
    have e : ((4 : ℝ) ^ (2 ^ d - 1)) ^ ((2 : ℝ) ^ n) = ((4 : ℝ) ^ (2 ^ d - 1)) ^ (2 ^ n) := by
      rw [← Real.rpow_natCast (((4 : ℝ) ^ (2 ^ d - 1))) (2 ^ n)]
      push_cast
      rfl
    rw [e]; exact h2
  calc root d n ≤ (((4 : ℝ) ^ (2 ^ d - 1)) ^ ((2 : ℝ) ^ n)) ^ ((1 : ℝ) / 2 ^ n) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = 4 ^ (2 ^ d - 1) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]

/-- **Answer to Spencer's question** (Dagstuhl 2002 list, Problem 3; Janson, Randall and Spencer,
Problem 1.3): in no dimension does the `2^n`-th root of the number of tilings tend to infinity. -/
theorem spencer_question_negative (d : ℕ) :
    ¬ Tendsto (fun n => (numTilings d n : ℝ) ^ ((1 : ℝ) / 2 ^ n)) atTop atTop := by
  intro h
  obtain ⟨n, hn⟩ := (h.eventually (eventually_gt_atTop ((4 : ℝ) ^ (2 ^ d - 1)))).exists
  exact absurd (root_le d n) (not_le.2 hn)

lemma root_mono {d : ℕ} (hd : 0 < d) : Monotone (root d) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h : ((numTilings d n : ℝ)) ^ (2 : ℝ) ≤ numTilings d (n + 1) := by
    rw [Real.rpow_two]
    exact_mod_cast sq_le_numTilings_succ hd n
  have e : (1 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ (n + 1)) := by rw [pow_succ]; field_simp
  calc root d n = ((numTilings d n : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2 ^ (n + 1)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), ← e, root]
    _ ≤ root d (n + 1) := Real.rpow_le_rpow (by positivity) h (by positivity)

/-- In every dimension `d ≥ 1` the limit exists and is finite; moreover it is at least `√d` and at
most `4^{2^d - 1}`. -/
theorem exists_limit {d : ℕ} (hd : 0 < d) : ∃ α : ℝ,
    Tendsto (fun n => (numTilings d n : ℝ) ^ ((1 : ℝ) / 2 ^ n)) atTop (𝓝 α) ∧
      Real.sqrt d ≤ α ∧ α ≤ 4 ^ (2 ^ d - 1) := by
  have hb : BddAbove (Set.range (root d)) := ⟨4 ^ (2 ^ d - 1), by
    rintro _ ⟨n, rfl⟩; exact root_le d n⟩
  refine ⟨⨆ n, root d n, tendsto_atTop_ciSup (root_mono hd) hb, ?_, ciSup_le (root_le d)⟩
  refine le_trans ?_ (le_ciSup hb 1)
  rw [root, pow_one, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_numTilings_one d)
    (by norm_num)

end Limit

section Percolation

open Filter Topology

/-- Probability that the available boxes contain a tiling, when each dyadic box of volume `2^-n`
is available independently with probability `p`. -/
noncomputable def tilingProb (d n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ A ∈ (tiles d n).powerset.filter (fun A : Finset (Fin d → ℕ × ℕ) =>
    ∃ T : Set (Set (Fin d → ℝ)), IsTiling d n T ∧ T ⊆ rb '' (A : Set (Fin d → ℕ × ℕ))),
    p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card)

lemma sum_supersets {γ : Type*} [DecidableEq γ] (X T : Finset γ) (hT : T ⊆ X) (p : ℝ) :
    ∑ A ∈ X.powerset.filter (fun A => T ⊆ A), p ^ A.card * (1 - p) ^ (X.card - A.card)
      = p ^ T.card := by
  have h := sum_pow_mul_eq_add_pow p (1 - p) (X \ T)
  rw [add_sub_cancel, one_pow] at h
  calc ∑ A ∈ X.powerset.filter (fun A => T ⊆ A), p ^ A.card * (1 - p) ^ (X.card - A.card)
      = ∑ A ∈ (X \ T).powerset, p ^ T.card * (p ^ A.card * (1 - p) ^ ((X \ T).card - A.card)) := by
        refine sum_nbij' (fun A => A \ T) (fun A => T ∪ A) ?_ ?_ ?_ ?_ ?_
        · intro A hA
          obtain ⟨hA, _⟩ := mem_filter.1 hA
          exact mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 hA) Subset.rfl)
        · intro A hA
          have hA := mem_powerset.1 hA
          exact mem_filter.2 ⟨mem_powerset.2 (union_subset hT (hA.trans sdiff_subset)),
            subset_union_left⟩
        · intro A hA
          exact union_sdiff_of_subset (mem_filter.1 hA).2
        · intro A hA
          have hA := mem_powerset.1 hA
          have hd : Disjoint A T := disjoint_of_subset_left hA sdiff_disjoint
          rw [union_sdiff_left]
          exact sdiff_eq_self_of_disjoint hd
        · intro A hA
          obtain ⟨hA, hTA⟩ := mem_filter.1 hA
          have hA := mem_powerset.1 hA
          rw [card_sdiff_of_subset hTA, card_sdiff_of_subset hT]
          have h1 := card_le_card hTA
          have h2 := card_le_card hA
          have e1 : X.card - T.card - (A.card - T.card) = X.card - A.card := by omega
          rw [e1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
    _ = p ^ T.card := by rw [← mul_sum, h, mul_one]

/-- Union bound. -/
theorem tilingProb_le (d n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    tilingProb d n p ≤ (4 ^ (2 ^ d - 1) * p) ^ 2 ^ n := by
  classical
  have hw : ∀ A : Finset (Fin d → ℕ × ℕ),
      0 ≤ p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card) := fun A =>
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have step : tilingProb d n p ≤ ∑ T ∈ model d n,
      ∑ A ∈ (tiles d n).powerset.filter (fun A => T ⊆ A),
        p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card) := by
    have hswap : ∑ T ∈ model d n, ∑ A ∈ (tiles d n).powerset.filter (fun A => T ⊆ A),
        p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card)
        = ∑ A ∈ (tiles d n).powerset, ∑ _T ∈ (model d n).filter (fun T => T ⊆ A),
          p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card) := by
      refine sum_comm' fun T A => ?_
      simp only [mem_filter]
      tauto
    rw [hswap, tilingProb, sum_filter]
    refine sum_le_sum fun A hA => ?_
    split_ifs with h
    · obtain ⟨T, hT, hTA⟩ := h
      obtain ⟨T', hT', rfl⟩ := exists_index hT.box
      have hsub : T' ⊆ A := by
        intro b hb
        obtain ⟨c, hc, hcb⟩ := hTA ⟨b, hb, rfl⟩
        rw [← rb_injective hcb]
        exact hc
      exact single_le_sum (f := fun _ : Finset (Fin d → ℕ × ℕ) =>
        p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card)) (fun _ _ => hw A)
        (mem_filter.2 ⟨mem_model.2 ⟨hT', hT⟩, hsub⟩)
    · exact sum_nonneg (f := fun _ : Finset (Fin d → ℕ × ℕ) =>
        p ^ A.card * (1 - p) ^ ((tiles d n).card - A.card)) fun _ _ => hw A
  calc tilingProb d n p ≤ ∑ T ∈ model d n, p ^ 2 ^ n := by
        refine step.trans (le_of_eq (sum_congr rfl fun T hT => ?_))
        rw [sum_supersets _ _ (mem_model.1 hT).1, card_of_mem_model hT]
    _ = (numTilings d n : ℝ) * p ^ 2 ^ n := by rw [sum_const, nsmul_eq_mul, numTilings_eq]
    _ ≤ 4 ^ ((2 ^ d - 1) * 2 ^ n) * p ^ 2 ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 _)
        exact_mod_cast numTilings_le d n
    _ = _ := by rw [pow_mul, mul_pow]

/-- Below `4^{-(2^d - 1)}` the probability of a tiling tends to `0`, in every dimension. This is
the existence of a phase transition, asked for `d ≥ 4` by Angel, Holroyd, Kozma, Wästlund and
Winkler (open problem (ii)). -/
theorem tilingProb_tendsto_zero (d : ℕ) {p : ℝ} (h0 : 0 ≤ p) (hp : p < 1 / 4 ^ (2 ^ d - 1)) :
    Tendsto (fun n => tilingProb d n p) atTop (𝓝 0) := by
  classical
  have h1 : p ≤ 1 := hp.le.trans (by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num))
  have hr : 4 ^ (2 ^ d - 1) * p < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hp
    linarith
  have hr0 : 0 ≤ 4 ^ (2 ^ d - 1) * p := by positivity
  refine squeeze_zero (fun n => ?_) (fun n => tilingProb_le d n h0 h1)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)))
  exact sum_nonneg fun A _ => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- The critical probability: the infimum of the `p` at which a tiling exists with probability
tending to `1`. -/
noncomputable def criticalProb (d : ℕ) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ Tendsto (fun n => tilingProb d n p) atTop (𝓝 1)}

lemma model_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) : (model d n).Nonempty := by
  induction n with
  | zero => exact ⟨_, cube_mem_model d⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    exact ⟨_, join_mem ⟨0, hd⟩ hT hT⟩

lemma tilingProb_one {d : ℕ} (hd : 0 < d) (n : ℕ) : tilingProb d n 1 = 1 := by
  classical
  obtain ⟨T, hT⟩ := model_nonempty hd n
  obtain ⟨hsub, htil⟩ := mem_model.1 hT
  have hmem : tiles d n ∈ (tiles d n).powerset.filter (fun A : Finset (Fin d → ℕ × ℕ) =>
      ∃ T : Set (Set (Fin d → ℝ)), IsTiling d n T ∧ T ⊆ rb '' (A : Set (Fin d → ℕ × ℕ))) :=
    mem_filter.2 ⟨mem_powerset.2 Subset.rfl, _, htil, Set.image_mono (coe_subset.2 hsub)⟩
  rw [tilingProb, sum_eq_single_of_mem _ hmem]
  · simp
  · intro A hA hne
    have hA := mem_powerset.1 (mem_filter.1 hA).1
    have hlt : A.card < (tiles d n).card := card_lt_card (hA.ssubset_of_ne hne)
    have : (tiles d n).card - A.card ≠ 0 := by omega
    rw [sub_self, zero_pow this, mul_zero]

/-- **The critical probability is strictly positive in every dimension.** -/
theorem criticalProb_pos {d : ℕ} (hd : 0 < d) : 1 / 4 ^ (2 ^ d - 1) ≤ criticalProb d := by
  refine le_csInf ⟨1, zero_le_one, le_rfl, ?_⟩ ?_
  · simp only [tilingProb_one hd]
    exact tendsto_const_nhds
  · rintro p ⟨h0, _, h⟩
    by_contra hlt
    exact zero_ne_one (tendsto_nhds_unique (tilingProb_tendsto_zero d h0 (not_le.1 hlt)) h)

end Percolation

end DyadicTilings

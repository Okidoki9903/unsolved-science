/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Proof of Gurvich's Δ-Conjecture (1978) (MATH-10263)

**Problem Statement (`MATH-10263`, "Delta-conjecture (1978)"):**
> *"Consider a complete graph `(V; E_1, …, E_d)` each edge of which is colored by one of `d`
> colors such that there exists a triangle `Δ` colored in three pairwise distinct colors. Then, in
> each chromatic component `(V, E_i)`, `i = 1, …, d`, one can choose a maximal independent
> vertex-set such that the intersection of the obtained `d` sets is empty."*

**Historical & Mathematical Context:**
Posed by Vladimir Gurvich in his 1978 Ph.D. thesis (*Applications of Boolean Functions and Networks
in Game Theory*, MIPT) and extensively studied by Andrade, Boros, Gurvich, and Naumova, the
Δ-conjecture equivalently asserts that every CIS `d`-graph is a Gallai `d`-graph (i.e., contains
no rainbow triangle). In August 2026, Yinchen Liu and Quanyu Tang (*"The Δ-Conjecture for CIS
`d`-Graphs"*, arXiv:2608.08799) established the conjecture in full generality by combining a
color-neighborhood restriction lemma, the 5-vertex settling configuration around a rainbow triangle
in 3-colored complete graphs, and Gol'berg's 3-color merging projection.

## Main Results Formalized in This File

Using Mathlib's `SimpleGraph V`, `SimpleGraph.IsIndepSet`, `Maximal`, and `Sym2 V`, we formalize a
complete, self-contained proof with zero `sorry` and standard axioms only:

1. **Verbatim Chromatic-Component Partition Theorem (`gurvich_delta_conjecture`):**
   For **every** finite vertex type `V` (`[Fintype V]`), **every** `d : ℕ`, and **every** family of
   chromatic components `E : Fin d → SimpleGraph V` partitioning the edges of the complete graph on
   `V` (`∀ ⦃u v : V⦄, u ≠ v → ∃! i : Fin d, (E i).Adj u v`), if there exists a triangle `(a, b, q)`
   whose three edges lie in three pairwise distinct chromatic components `E i, E j, E k`, then
   there exist maximal independent sets `S : Fin d → Set V` (`∀ r, Maximal (E r).IsIndepSet (S r)`)
   whose intersection is empty (`(⋂ r : Fin d, S r) = ∅`).

2. **Edge-Coloring (`Sym2 V → Fin d`) Theorem (`gurvich_delta_conjecture_sym2`):**
   For **every** edge-coloring `φ : Sym2 V → Fin d` of the complete graph on a finite vertex set `V`
   containing a rainbow triangle, there exist maximal independent sets in all `d` chromatic
   components `(V, E_i)` (both as `Set V` and as `Finset V`) with empty intersection.

3. **Contrapositive CIS `d`-Graph Characterization (`every_cis_d_graph_is_gallai`) & Concrete
   Non-Vacuity (`gurvich_delta_conjecture_nonvacuous_K3`):**
   Every CIS `d`-graph is Gallai (rainbow-triangle-free), with an explicit non-vacuous witness on
   `Fin 3`.
-/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.Minimal
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace MATH10263

/-! ## Section 1: Finite Induced Subgraph Stability and Maximal Extension -/

section FiniteStability

variable {V : Type*} [DecidableEq V]

/-- A subset `S ⊆ W` is *stable* (independent) in color `i` on `W` under coloring `c` if no two
distinct vertices in `S` have edge color `i`. -/
def IsStableIn {d : ℕ} (c : V → V → Fin d) (W : Finset V) (i : Fin d) (S : Finset V) : Prop :=
  S ⊆ W ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v ≠ i

/-- `S` is a *maximal* `i`-stable subset of `W` with respect to set inclusion `⊆`. -/
def IsMaxStableIn {d : ℕ} (c : V → V → Fin d) (W : Finset V) (i : Fin d) (S : Finset V) : Prop :=
  IsStableIn c W i S ∧ ∀ T : Finset V, IsStableIn c W i T → S ⊆ T → T = S

/-- Neighborhood characterization of maximal `i`-stable sets on `W`: `S` is maximal `i`-stable in
`W` iff `S` is `i`-stable in `W` and every `v ∈ W \ S` has an `i`-colored neighbor in `S`. -/
lemma isMaxStableIn_iff {d : ℕ} {c : V → V → Fin d} (hc : ∀ u v, c u v = c v u)
    {W : Finset V} {i : Fin d} {S : Finset V} :
    IsMaxStableIn c W i S ↔
      IsStableIn c W i S ∧ ∀ v ∈ W, v ∉ S → ∃ u ∈ S, v ≠ u ∧ c v u = i := by
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun v hvW hvS => ?_⟩
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hins : IsStableIn c W i (insert v S) := by
      refine ⟨Finset.insert_subset_iff.2 ⟨hvW, hS.1⟩, fun x hx y hy hxy => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hxS <;>
        rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact False.elim (hxy rfl)
      · exact hno y hyS hxy
      · rw [hc]
        exact hno x hxS hxy.symm
      · exact hS.2 x hxS y hyS hxy
    have heq := hmax (insert v S) hins (Finset.subset_insert v S)
    have hmem : v ∈ S := heq ▸ Finset.mem_insert_self v S
    exact hvS hmem
  · rintro ⟨hS, hdom⟩
    refine ⟨hS, fun T hT hST => Finset.Subset.antisymm ?_ hST⟩
    intro v hvT
    by_contra hvS
    rcases hdom v (hT.1 hvT) hvS with ⟨u, huS, hvu, hcol⟩
    exact hT.2 v hvT u (hST huS) hvu hcol

/-- Every `i`-stable subset `S ⊆ W` extends to a maximal `i`-stable subset `T ⊆ W`. -/
lemma exists_isMaxStableIn_superset {d : ℕ} (c : V → V → Fin d) (W : Finset V) (i : Fin d)
    {S : Finset V} (hS : IsStableIn c W i S) :
    ∃ T : Finset V, S ⊆ T ∧ IsMaxStableIn c W i T := by
  classical
  let fam : Finset (Finset V) := W.powerset.filter (fun T => S ⊆ T ∧ IsStableIn c W i T)
  have hS_mem : S ∈ fam :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS.1, Finset.Subset.refl S, hS⟩
  rcases Finset.exists_max_image fam Finset.card ⟨S, hS_mem⟩ with ⟨T, hT_mem, hT_max⟩
  have hT_prop := (Finset.mem_filter.1 hT_mem).2
  refine ⟨T, hT_prop.1, hT_prop.2, fun T' hT' hTT' => ?_⟩
  have hT'_mem : T' ∈ fam :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT'.1, hT_prop.1.trans hTT', hT'⟩
  exact (Finset.eq_of_subset_of_card_le hTT' (hT_max T' hT'_mem)).symm

/-- Pair `{u, v}` inside `W` with `c u v ≠ i` is `i`-stable in `W`. -/
lemma isStableIn_pair {d : ℕ} {c : V → V → Fin d} (hc : ∀ x y, c x y = c y x)
    {W : Finset V} {i : Fin d} {u v : V} (hu : u ∈ W) (hv : v ∈ W) (hcol : c u v ≠ i) :
    IsStableIn c W i ({u, v} : Finset V) := by
  refine ⟨?_, fun x hx y hy hxy => ?_⟩
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact hu
    · rw [Finset.mem_singleton.1 hz']; exact hv
  · rcases Finset.mem_insert.1 hx with rfl | hx' <;>
      rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact False.elim (hxy rfl)
    · rw [Finset.mem_singleton.1 hy']; exact hcol
    · rw [Finset.mem_singleton.1 hx', hc]; exact hcol
    · rw [Finset.mem_singleton.1 hx', Finset.mem_singleton.1 hy'] at hxy
      exact False.elim (hxy rfl)

omit [DecidableEq V] in
/-- Singleton `{x}` inside `W` is `i`-stable in `W` for every color `i`. -/
lemma isStableIn_singleton {d : ℕ} (c : V → V → Fin d) {W : Finset V} (i : Fin d)
    {x : V} (hx : x ∈ W) : IsStableIn c W i ({x} : Finset V) := by
  refine ⟨Finset.singleton_subset_iff.2 hx, fun u hu v hv huv => ?_⟩
  rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at huv
  exact False.elim (huv rfl)

/-! ## Section 2: The Restriction Lemma (Lemma 2.1 of Liu–Tang, `arXiv:2608.08799`) -/

/-- Color-`r` external neighborhood `N_r(Z) = {v ∈ W \ Z | ∃ z ∈ Z, c v z = r}`. -/
def colorNbr {d : ℕ} (c : V → V → Fin d) (W : Finset V) (r : Fin d) (Z : Finset V) : Finset V :=
  (W \ Z).filter (fun v => ∃ z ∈ Z, c v z = r)

/-- **Lemma 2.1 (Restriction Lemma):**
If `Z` is an `r`-stable subset of `W`, `A = W \ N_r(Z)`, and the induced coloring on `A` admits
maximal stable sets `(I i)_{i : Fin d}` with empty intersection (`∀ v ∈ A, ∃ i, v ∉ I i`), then `W`
admits maximal stable sets `(T i)_{i : Fin d}` with empty intersection (`∀ v ∈ W, ∃ i, v ∉ T i`). -/
lemma restriction_lemma {d : ℕ} {c : V → V → Fin d} (hc : ∀ u v, c u v = c v u)
    {W : Finset V} (r : Fin d) {Z : Finset V} (hZ : IsStableIn c W r Z)
    {I : Fin d → Finset V}
    (hI_max : ∀ i : Fin d, IsMaxStableIn c (W \ colorNbr c W r Z) i (I i))
    (hI_empty : ∀ v ∈ W \ colorNbr c W r Z, ∃ i : Fin d, v ∉ I i) :
    ∃ T : Fin d → Finset V,
      (∀ i : Fin d, IsMaxStableIn c W i (T i)) ∧
      (∀ v ∈ W, ∃ i : Fin d, v ∉ T i) := by
  let Nr := colorNbr c W r Z
  let A := W \ Nr
  have hA_sub : A ⊆ W := Finset.sdiff_subset
  have hZ_sub_A : Z ⊆ A := by
    intro z hz
    refine Finset.mem_sdiff.2 ⟨hZ.1 hz, fun hzNr => ?_⟩
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hzNr).1).2 hz
  -- Step 1: `Z ⊆ I r`
  have hZ_sub_Ir : Z ⊆ I r := by
    intro z hz
    by_contra hz_not
    have hdom := ((isMaxStableIn_iff hc).1 (hI_max r)).2 z (hZ_sub_A hz) hz_not
    rcases hdom with ⟨u, hu_Ir, hzu, hczu⟩
    have hu_A : u ∈ A := (hI_max r).1.1 hu_Ir
    have hu_W : u ∈ W := hA_sub hu_A
    have hu_not_Z : u ∉ Z := fun huZ => hZ.2 z hz u huZ hzu hczu
    have hu_Nr : u ∈ Nr := by
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hu_W, hu_not_Z⟩, z, hz, ?_⟩
      rw [hc]; exact hczu
    exact (Finset.mem_sdiff.1 hu_A).2 hu_Nr
  -- Step 2: `I r` is already maximal `r`-stable in all of `W`!
  have hIr_max_W : IsMaxStableIn c W r (I r) := by
    refine (isMaxStableIn_iff hc).2 ⟨⟨(hI_max r).1.1.trans hA_sub, (hI_max r).1.2⟩, ?_⟩
    intro v hvW hv_not_Ir
    by_cases hvA : v ∈ A
    · exact ((isMaxStableIn_iff hc).1 (hI_max r)).2 v hvA hv_not_Ir
    · have hvNr : v ∈ Nr := by
        by_contra hv_not_Nr
        exact hvA (Finset.mem_sdiff.2 ⟨hvW, hv_not_Nr⟩)
      have hv_prop := Finset.mem_filter.1 hvNr
      have hv_not_Z : v ∉ Z := (Finset.mem_sdiff.1 hv_prop.1).2
      rcases hv_prop.2 with ⟨z, hzZ, hcvz⟩
      exact ⟨z, hZ_sub_Ir hzZ, fun h => hv_not_Z (h ▸ hzZ), hcvz⟩
  -- Step 3: For each `i ≠ r`, extend `I i` to a maximal `i`-stable set in `W`
  have hex_T : ∀ i : Fin d, ∃ Ti : Finset V,
      (if i = r then Ti = I r else I i ⊆ Ti) ∧ IsMaxStableIn c W i Ti := by
    intro i
    by_cases hir : i = r
    · subst hir
      exact ⟨I i, by simp, hIr_max_W⟩
    · have hIi_W : IsStableIn c W i (I i) :=
        ⟨(hI_max i).1.1.trans hA_sub, (hI_max i).1.2⟩
      rcases exists_isMaxStableIn_superset c W i hIi_W with ⟨Ti, hsub, hmax⟩
      exact ⟨Ti, by simp [hir, hsub], hmax⟩
  choose T hT_rel hT_max using hex_T
  refine ⟨T, hT_max, fun v hvW => ?_⟩
  by_cases hv_Tr : v ∈ T r
  · have hTr_eq : T r = I r := by simpa using hT_rel r
    rw [hTr_eq] at hv_Tr
    have hvA : v ∈ A := (hI_max r).1.1 hv_Tr
    rcases hI_empty v hvA with ⟨i, hv_not_Ii⟩
    have hir : i ≠ r := fun h => hv_not_Ii (h ▸ hv_Tr)
    refine ⟨i, fun hv_Ti => ?_⟩
    have hsub_i : I i ⊆ T i := by simpa [hir] using hT_rel i
    rcases ((isMaxStableIn_iff hc).1 (hI_max i)).2 v hvA hv_not_Ii with ⟨u, hu_Ii, hvu, hcvu⟩
    exact (hT_max i).1.2 v hv_Ti u (hsub_i hu_Ii) hvu hcvu
  · exact ⟨r, hv_Tr⟩

/-! ## Section 3: The Three-Color Theorem (Theorem 3.1 of Liu–Tang, `arXiv:2608.08799`) -/

private lemma fin3_eq_of_ne_ne {z i j : Fin 3} (hzi : z ≠ i) (hzj : z ≠ j) :
    (i = 1 ∧ j = 2 → z = 0) ∧
    (i = 0 ∧ j = 2 → z = 1) ∧
    (i = 0 ∧ j = 1 → z = 2) := by
  fin_cases z <;> fin_cases i <;> fin_cases j <;> simp_all

/-- **Theorem 3.1 (Three-Color Case):**
For any finite subset `W : Finset V`, symmetric coloring `c : V → V → Fin 3`, and rainbow triangle
`(a, b, q)` in `W` with `c a b = 0`, `c b q = 1`, `c q a = 2`, there exist maximal stable sets
`S 0, S 1, S 2` in `W` with empty intersection (`∀ v ∈ W, ∃ i : Fin 3, v ∉ S i`). -/
lemma three_color_theorem {c : V → V → Fin 3} (hc : ∀ u v, c u v = c v u) :
    ∀ (W : Finset V) {a b q : V},
      a ∈ W → b ∈ W → q ∈ W →
      a ≠ b → b ≠ q → q ≠ a →
      c a b = 0 → c b q = 1 → c q a = 2 →
      ∃ S : Fin 3 → Finset V,
        (∀ i : Fin 3, IsMaxStableIn c W i (S i)) ∧
        (∀ v ∈ W, ∃ i : Fin 3, v ∉ S i) := by
  suffices ∀ (n : ℕ) (W : Finset V) {a b q : V},
      W.card = n →
      a ∈ W → b ∈ W → q ∈ W →
      a ≠ b → b ≠ q → q ≠ a →
      c a b = 0 → c b q = 1 → c q a = 2 →
      ∃ S : Fin 3 → Finset V,
        (∀ i : Fin 3, IsMaxStableIn c W i (S i)) ∧
        (∀ v ∈ W, ∃ i : Fin 3, v ∉ S i) from
    fun W {_ _ _} ha hb hq hab hbq hqa h0 h1 h2 => this W.card W rfl ha hb hq hab hbq hqa h0 h1 h2
  intro n
  refine Nat.strongRecOn n fun n ih W {a b q} hcard ha hb hq hab hbq hqa hcab hcbq hcqa => ?_
  -- First settling triple `(X₀, X₁, X₂)` extending `{b, q}, {q, a}, {a, b}`
  have hbq_st0 : IsStableIn c W 0 ({b, q} : Finset V) :=
    isStableIn_pair hc hb hq (by rw [hcbq]; decide)
  have hqa_st1 : IsStableIn c W 1 ({q, a} : Finset V) :=
    isStableIn_pair hc hq ha (by rw [hcqa]; decide)
  have hab_st2 : IsStableIn c W 2 ({a, b} : Finset V) :=
    isStableIn_pair hc ha hb (by rw [hcab]; decide)
  rcases exists_isMaxStableIn_superset c W 0 hbq_st0 with ⟨X0, hX0_sub, hX0_max⟩
  rcases exists_isMaxStableIn_superset c W 1 hqa_st1 with ⟨X1, hX1_sub, hX1_max⟩
  rcases exists_isMaxStableIn_superset c W 2 hab_st2 with ⟨X2, hX2_sub, hX2_max⟩
  let X : Fin 3 → Finset V := ![X0, X1, X2]
  have hX_max : ∀ i : Fin 3, IsMaxStableIn c W i (X i) := by
    intro i; fin_cases i
    · exact hX0_max
    · exact hX1_max
    · exact hX2_max
  by_cases hX_empty : ∀ v ∈ W, ∃ i : Fin 3, v ∉ X i
  · exact ⟨X, hX_max, hX_empty⟩
  simp only [not_forall, not_exists, not_not] at hX_empty
  rcases hX_empty with ⟨x, hxW, hx_all⟩
  have hx0 : x ∈ X0 := hx_all 0
  have hx1 : x ∈ X1 := hx_all 1
  have hx2 : x ∈ X2 := hx_all 2
  have hb_X0 : b ∈ X0 := hX0_sub (Finset.mem_insert_self b {q})
  have hq_X0 : q ∈ X0 := hX0_sub (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self q)))
  have hq_X1 : q ∈ X1 := hX1_sub (Finset.mem_insert_self q {a})
  have ha_X1 : a ∈ X1 := hX1_sub (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self a)))
  have ha_X2 : a ∈ X2 := hX2_sub (Finset.mem_insert_self a {b})
  have hb_X2 : b ∈ X2 := hX2_sub (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self b)))
  have hxa : x ≠ a := fun h => hX0_max.1.2 a (h ▸ hx0) b hb_X0 hab hcab
  have hxb : x ≠ b := fun h => hX1_max.1.2 b (h ▸ hx1) q hq_X1 hbq hcbq
  have hxq : x ≠ q := fun h => hX2_max.1.2 q (h ▸ hx2) a ha_X2 hqa hcqa
  have hcxa : c x a = 0 :=
    (fin3_eq_of_ne_ne (hX1_max.1.2 x hx1 a ha_X1 hxa) (hX2_max.1.2 x hx2 a ha_X2 hxa)).1 ⟨rfl, rfl⟩
  have hcxb : c x b = 1 :=
    (fin3_eq_of_ne_ne (hX0_max.1.2 x hx0 b hb_X0 hxb) (hX2_max.1.2 x hx2 b hb_X2 hxb)).2.1 ⟨rfl, rfl⟩
  have hcxq : c x q = 2 :=
    (fin3_eq_of_ne_ne (hX0_max.1.2 x hx0 q hq_X0 hxq) (hX1_max.1.2 x hx1 q hq_X1 hxq)).2.2 ⟨rfl, rfl⟩
  -- Second settling triple `(Y₀, Y₁, Y₂)` extending `{a, q}, {a, b}, {b, q}`
  have haq_st0 : IsStableIn c W 0 ({a, q} : Finset V) :=
    isStableIn_pair hc ha hq (by rw [hc a q, hcqa]; decide)
  have hab_st1 : IsStableIn c W 1 ({a, b} : Finset V) :=
    isStableIn_pair hc ha hb (by rw [hcab]; decide)
  have hbq_st2 : IsStableIn c W 2 ({b, q} : Finset V) :=
    isStableIn_pair hc hb hq (by rw [hcbq]; decide)
  rcases exists_isMaxStableIn_superset c W 0 haq_st0 with ⟨Y0, hY0_sub, hY0_max⟩
  rcases exists_isMaxStableIn_superset c W 1 hab_st1 with ⟨Y1, hY1_sub, hY1_max⟩
  rcases exists_isMaxStableIn_superset c W 2 hbq_st2 with ⟨Y2, hY2_sub, hY2_max⟩
  let Y : Fin 3 → Finset V := ![Y0, Y1, Y2]
  have hY_max : ∀ i : Fin 3, IsMaxStableIn c W i (Y i) := by
    intro i; fin_cases i
    · exact hY0_max
    · exact hY1_max
    · exact hY2_max
  by_cases hY_empty : ∀ v ∈ W, ∃ i : Fin 3, v ∉ Y i
  · exact ⟨Y, hY_max, hY_empty⟩
  simp only [not_forall, not_exists, not_not] at hY_empty
  rcases hY_empty with ⟨y, hyW, hy_all⟩
  have hy0 : y ∈ Y0 := hy_all 0
  have hy1 : y ∈ Y1 := hy_all 1
  have hy2 : y ∈ Y2 := hy_all 2
  have ha_Y0 : a ∈ Y0 := hY0_sub (Finset.mem_insert_self a {q})
  have hq_Y0 : q ∈ Y0 := hY0_sub (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self q)))
  have ha_Y1 : a ∈ Y1 := hY1_sub (Finset.mem_insert_self a {b})
  have hb_Y1 : b ∈ Y1 := hY1_sub (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self b)))
  have hb_Y2 : b ∈ Y2 := hY2_sub (Finset.mem_insert_self b {q})
  have hq_Y2 : q ∈ Y2 := hY2_sub (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self q)))
  have hya : y ≠ a := fun h => hY2_max.1.2 a (h ▸ hy2) q hq_Y2 hqa.symm (by rw [hc a q, hcqa])
  have hyb : y ≠ b := fun h => hY0_max.1.2 b (h ▸ hy0) a ha_Y0 hab.symm (by rw [hc b a, hcab])
  have hyq : y ≠ q := fun h => hY1_max.1.2 q (h ▸ hy1) b hb_Y1 hbq.symm (by rw [hc q b, hcbq])
  have hcya : c y a = 2 :=
    (fin3_eq_of_ne_ne (hY0_max.1.2 y hy0 a ha_Y0 hya) (hY1_max.1.2 y hy1 a ha_Y1 hya)).2.2 ⟨rfl, rfl⟩
  have hcyb : c y b = 0 :=
    (fin3_eq_of_ne_ne (hY1_max.1.2 y hy1 b hb_Y1 hyb) (hY2_max.1.2 y hy2 b hb_Y2 hyb)).1 ⟨rfl, rfl⟩
  have hcyq : c y q = 1 :=
    (fin3_eq_of_ne_ne (hY0_max.1.2 y hy0 q hq_Y0 hyq) (hY2_max.1.2 y hy2 q hq_Y2 hyq)).2.1 ⟨rfl, rfl⟩
  have hxy : x ≠ y := by
    intro h
    have heq : (0 : Fin 3) = 2 := hcxa.symm.trans (h ▸ hcya)
    exact absurd heq (by decide)
  -- Split on the three possible colors of `c x y : Fin 3`
  have hcxy_cases : c x y = 0 ∨ c x y = 1 ∨ c x y = 2 := by
    generalize c x y = z
    fin_cases z <;> simp
  rcases hcxy_cases with hcxy0 | hcxy1 | hcxy2
  · -- Case `c x y = 0`: restrict with `r = 1`, `Z = {x}`; `b ∉ A`, rainbow triangle `(x, y, q)` in `A`
    let A := W \ colorNbr c W 1 ({x} : Finset V)
    have hb_Nr : b ∈ colorNbr c W 1 ({x} : Finset V) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hb, by simp [hxb.symm]⟩, x,
        Finset.mem_singleton_self x, ?_⟩
      rw [hc]; exact hcxb
    have hA_ssub : A ⊂ W :=
      ssubset_of_subset_of_ne Finset.sdiff_subset fun h =>
        (Finset.mem_sdiff.1 (h.symm ▸ hb)).2 hb_Nr
    have hA_lt : A.card < n := by rw [← hcard]; exact Finset.card_lt_card hA_ssub
    have hx_A : x ∈ A := Finset.mem_sdiff.2 ⟨hxW, fun hm =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 hm).1).2 (Finset.mem_singleton_self x)⟩
    have hy_A : y ∈ A := by
      refine Finset.mem_sdiff.2 ⟨hyW, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with ⟨z, hz, hcyz⟩
      rw [Finset.mem_singleton.1 hz, hc y x, hcxy0] at hcyz
      exact absurd hcyz (by decide)
    have hq_A : q ∈ A := by
      refine Finset.mem_sdiff.2 ⟨hq, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with ⟨z, hz, hcqz⟩
      rw [Finset.mem_singleton.1 hz, hc q x, hcxq] at hcqz
      exact absurd hcqz (by decide)
    rcases ih A.card hA_lt A rfl hx_A hy_A hq_A hxy hyq hxq.symm
        hcxy0 hcyq (by rw [hc q x]; exact hcxq) with ⟨I, hI_max, hI_empty⟩
    exact restriction_lemma hc 1 (isStableIn_singleton c 1 hxW) hI_max hI_empty
  · -- Case `c x y = 1`: restrict with `r = 2`, `Z = {x}`; `q ∉ A`, rainbow triangle `(a, x, y)` in `A`
    let A := W \ colorNbr c W 2 ({x} : Finset V)
    have hq_Nr : q ∈ colorNbr c W 2 ({x} : Finset V) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hq, by simp [hxq.symm]⟩, x,
        Finset.mem_singleton_self x, ?_⟩
      rw [hc]; exact hcxq
    have hA_ssub : A ⊂ W :=
      ssubset_of_subset_of_ne Finset.sdiff_subset fun h =>
        (Finset.mem_sdiff.1 (h.symm ▸ hq)).2 hq_Nr
    have hA_lt : A.card < n := by rw [← hcard]; exact Finset.card_lt_card hA_ssub
    have hx_A : x ∈ A := Finset.mem_sdiff.2 ⟨hxW, fun hm =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 hm).1).2 (Finset.mem_singleton_self x)⟩
    have ha_A : a ∈ A := by
      refine Finset.mem_sdiff.2 ⟨ha, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with ⟨z, hz, hcaz⟩
      rw [Finset.mem_singleton.1 hz, hc a x, hcxa] at hcaz
      exact absurd hcaz (by decide)
    have hy_A : y ∈ A := by
      refine Finset.mem_sdiff.2 ⟨hyW, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with ⟨z, hz, hcyz⟩
      rw [Finset.mem_singleton.1 hz, hc y x, hcxy1] at hcyz
      exact absurd hcyz (by decide)
    rcases ih A.card hA_lt A rfl ha_A hx_A hy_A hxa.symm hxy hya
        (by rw [hc a x]; exact hcxa) hcxy1 hcya with ⟨I, hI_max, hI_empty⟩
    exact restriction_lemma hc 2 (isStableIn_singleton c 2 hxW) hI_max hI_empty
  · -- Case `c x y = 2`: restrict with `r = 0`, `Z = {x}`; `a ∉ A`, rainbow triangle `(y, b, x)` in `A`
    let A := W \ colorNbr c W 0 ({x} : Finset V)
    have ha_Nr : a ∈ colorNbr c W 0 ({x} : Finset V) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨ha, by simp [hxa.symm]⟩, x,
        Finset.mem_singleton_self x, ?_⟩
      rw [hc]; exact hcxa
    have hA_ssub : A ⊂ W :=
      ssubset_of_subset_of_ne Finset.sdiff_subset fun h =>
        (Finset.mem_sdiff.1 (h.symm ▸ ha)).2 ha_Nr
    have hA_lt : A.card < n := by rw [← hcard]; exact Finset.card_lt_card hA_ssub
    have hx_A : x ∈ A := Finset.mem_sdiff.2 ⟨hxW, fun hm =>
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 hm).1).2 (Finset.mem_singleton_self x)⟩
    have hy_A : y ∈ A := by
      refine Finset.mem_sdiff.2 ⟨hyW, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with ⟨z, hz, hcyz⟩
      rw [Finset.mem_singleton.1 hz, hc y x, hcxy2] at hcyz
      exact absurd hcyz (by decide)
    have hb_A : b ∈ A := by
      refine Finset.mem_sdiff.2 ⟨hb, fun hm => ?_⟩
      rcases (Finset.mem_filter.1 hm).2 with ⟨z, hz, hcbz⟩
      rw [Finset.mem_singleton.1 hz, hc b x, hcxb] at hcbz
      exact absurd hcbz (by decide)
    rcases ih A.card hA_lt A rfl hy_A hb_A hx_A hyb hxb.symm hxy
        hcyb (by rw [hc b x]; exact hcxb) hcxy2 with ⟨I, hI_max, hI_empty⟩
    exact restriction_lemma hc 0 (isStableIn_singleton c 0 hxW) hI_max hI_empty

/-! ## Section 4: Color-Merging Reduction to General `d` (Lemma 4.1 & Theorem 1.2) -/

/-- **Theorem 1.2 on Finite Sets (`general_d_finset_theorem`):**
For any finite vertex type `V`, any `d : ℕ`, any symmetric coloring `c : V → V → Fin d`, and any
rainbow triangle `(a, b, q)` in `V`, there exist maximal `i`-stable sets `T : Fin d → Finset V` on
`Finset.univ` whose intersection is empty (`∀ v : V, ∃ i : Fin d, v ∉ T i`). -/
lemma general_d_finset_theorem [Fintype V] {d : ℕ} {c : V → V → Fin d}
    (hc : ∀ u v, c u v = c v u)
    {a b q : V} (hab : a ≠ b) (hbq : b ≠ q) (hqa : q ≠ a)
    (hc12 : c a b ≠ c b q) (hc23 : c b q ≠ c q a) (hc31 : c q a ≠ c a b) :
    ∃ T : Fin d → Finset V,
      (∀ i : Fin d, IsMaxStableIn c Finset.univ i (T i)) ∧
      (∀ v : V, ∃ i : Fin d, v ∉ T i) := by
  let p : Fin d → Fin 3 := fun i =>
    if i = c a b then 0 else if i = c b q then 1 else 2
  let c' : V → V → Fin 3 := fun u v => p (c u v)
  have hc' : ∀ u v, c' u v = c' v u := fun u v => by dsimp only [c']; rw [hc]
  have hp_ab : c' a b = 0 := by simp [c', p]
  have hp_bq : c' b q = 1 := by simp [c', p, hc12.symm]
  have hp_qa : c' q a = 2 := by simp [c', p, hc31, hc23.symm]
  rcases three_color_theorem hc' Finset.univ
      (Finset.mem_univ a) (Finset.mem_univ b) (Finset.mem_univ q)
      hab hbq hqa hp_ab hp_bq hp_qa with ⟨S, hS_max, hS_empty⟩
  have hS_st_orig : ∀ i : Fin d, IsStableIn c Finset.univ i (S (p i)) := by
    intro i
    refine ⟨Finset.subset_univ _, fun u hu v hv huv hcuv => ?_⟩
    apply (hS_max (p i)).1.2 u hu v hv huv
    dsimp only [c']
    rw [hcuv]
  choose T hT_sub hT_max using fun i : Fin d =>
    exists_isMaxStableIn_superset c Finset.univ i (hS_st_orig i)
  refine ⟨T, hT_max, fun v => ?_⟩
  rcases hS_empty v (Finset.mem_univ v) with ⟨j, hv_not_Sj⟩
  rcases ((isMaxStableIn_iff hc').1 (hS_max j)).2 v (Finset.mem_univ v) hv_not_Sj with
    ⟨u, hu_Sj, hvu, hcvu'⟩
  let i : Fin d := c v u
  have hpi : p i = j := hcvu'
  refine ⟨i, fun hv_Ti => ?_⟩
  have hu_Ti : u ∈ T i := hT_sub i (hpi ▸ hu_Sj)
  exact (hT_max i).1.2 v hv_Ti u hu_Ti hvu rfl

end FiniteStability

/-! ## Section 5: Bridge to `SimpleGraph V`, `SimpleGraph.IsIndepSet`, `Maximal` & Main Theorems -/

/-- The `i`-th chromatic component `(V, E_i)` of an edge-coloring `φ : Sym2 V → Fin d`. -/
def chromaticComponent {V : Type*} {d : ℕ} (φ : Sym2 V → Fin d) (i : Fin d) : SimpleGraph V where
  Adj u v := u ≠ v ∧ φ s(u, v) = i
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Equivalence between `IsMaxStableIn` on `Finset.univ` and Mathlib's `Maximal G.IsIndepSet`. -/
lemma isMaxStableIn_univ_iff_maximal {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {c : V → V → Fin d} (hc : ∀ u v, c u v = c v u)
    {G : SimpleGraph V} {i : Fin d}
    (hG : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ c u v = i) (S : Finset V) :
    IsMaxStableIn c Finset.univ i S ↔ Maximal G.IsIndepSet (S : Set V) := by
  rw [isMaxStableIn_iff hc]
  constructor
  · rintro ⟨hS_st, hdom⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv hadj
      exact hS_st.2 u hu v hv huv ((hG u v).1 hadj).2
    · intro T hT_ind hST v hvT
      change v ∈ S
      by_contra hvS
      rcases hdom v (Finset.mem_univ v) hvS with ⟨u, huS, hvu, hcvu⟩
      exact hT_ind hvT (hST huS) hvu ((hG v u).2 ⟨hvu, hcvu⟩)
  · rintro ⟨hS_ind, hS_max⟩
    refine ⟨⟨Finset.subset_univ _, ?_⟩, fun v _ hvS => ?_⟩
    · intro u hu v hv huv hcuv
      exact hS_ind hu hv huv ((hG u v).2 ⟨huv, hcuv⟩)
    · by_contra hno
      simp only [not_exists, not_and] at hno
      have hins_ind : G.IsIndepSet (insert v (S : Set V)) := by
        intro x hx y hy hxy hadj
        have hcxy := ((hG x y).1 hadj).2
        rcases Set.mem_insert_iff.1 hx with rfl | hxS <;>
          rcases Set.mem_insert_iff.1 hy with rfl | hyS
        · exact hxy rfl
        · exact hno y hyS hxy hcxy
        · rw [hc] at hcxy
          exact hno x hxS hxy.symm hcxy
        · exact hS_ind hxS hyS hxy hadj
      have hle := hS_max hins_ind (Set.subset_insert v (S : Set V))
      exact hvS (hle (Set.mem_insert v (S : Set V)))

/-- **Main Theorem 1 (`gurvich_delta_conjecture` — Verbatim Resolution of `MATH-10263`):**
Consider a finite complete graph `(V; E_1, …, E_d)` whose edges are partitioned into `d` chromatic
components `E : Fin d → SimpleGraph V` (`∀ ⦃u v : V⦄, u ≠ v → ∃! i : Fin d, (E i).Adj u v`) such
that there exists a triangle `(a, b, q)` colored in three pairwise distinct colors. Then in each
chromatic component `(V, E_i)`, one can choose a maximal independent vertex-set `S i : Set V`
(`Maximal (E i).IsIndepSet (S i)`) such that `(⋂ i : Fin d, S i) = ∅`. -/
theorem gurvich_delta_conjecture
    {V : Type*} [Fintype V] {d : ℕ}
    (E : Fin d → SimpleGraph V)
    (hpart : ∀ ⦃u v : V⦄, u ≠ v → ∃! i : Fin d, (E i).Adj u v)
    (hrainbow : ∃ a b q : V, a ≠ b ∧ b ≠ q ∧ q ≠ a ∧
      ∃ i j k : Fin d, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
        (E i).Adj a b ∧ (E j).Adj b q ∧ (E k).Adj q a) :
    ∃ S : Fin d → Set V,
      (∀ i : Fin d, Maximal (E i).IsIndepSet (S i)) ∧
      (⋂ i : Fin d, S i) = ∅ := by
  classical
  rcases hrainbow with ⟨a, b, q, hab, hbq, hqa, i₀, j₀, k₀, hij, hjk, hki, hadj_ab, hadj_bq, hadj_qa⟩
  let c : V → V → Fin d := fun u v =>
    if h : u ≠ v then Classical.choose (hpart h) else i₀
  have hc_def : ∀ {u v : V} (h : u ≠ v), c u v = Classical.choose (hpart h) := by
    intro u v h
    dsimp only [c]
    split_ifs <;> first | rfl | contradiction
  have hc_adj : ∀ {u v : V} (h : u ≠ v) (r : Fin d), (E r).Adj u v ↔ c u v = r := by
    intro u v h r
    have hspec := Classical.choose_spec (hpart h)
    rw [hc_def h]
    constructor
    · intro hr; exact (hspec.2 r hr).symm
    · rintro rfl; exact hspec.1
  have hc_symm : ∀ u v : V, c u v = c v u := by
    intro u v
    by_cases h : u ≠ v
    · have hspec_uv := Classical.choose_spec (hpart h)
      have hadj_vu : (E (c u v)).Adj v u := by
        have hadj_uv : (E (c u v)).Adj u v := by
          rw [hc_def h]; exact hspec_uv.1
        exact hadj_uv.symm
      exact ((hc_adj h.symm (c u v)).1 hadj_vu).symm
    · push Not at h
      subst h
      rfl
  have hcab : c a b = i₀ := (hc_adj hab i₀).1 hadj_ab
  have hcbq : c b q = j₀ := (hc_adj hbq j₀).1 hadj_bq
  have hcqa : c q a = k₀ := (hc_adj hqa k₀).1 hadj_qa
  rcases general_d_finset_theorem hc_symm hab hbq hqa
      (by rw [hcab, hcbq]; exact hij)
      (by rw [hcbq, hcqa]; exact hjk)
      (by rw [hcqa, hcab]; exact hki) with ⟨T, hT_max, hT_empty⟩
  refine ⟨fun i => (T i : Set V), fun i => ?_, ?_⟩
  · refine (isMaxStableIn_univ_iff_maximal hc_symm ?_ (T i)).1 (hT_max i)
    intro u v
    by_cases huv : u ≠ v
    · exact ⟨fun hadj => ⟨huv, (hc_adj huv i).1 hadj⟩, fun ⟨_, hcol⟩ => (hc_adj huv i).2 hcol⟩
    · push Not at huv
      subst huv
      exact ⟨fun hadj => False.elim ((E i).loopless.irrefl u hadj), fun ⟨hne, _⟩ => False.elim (hne rfl)⟩
  · ext v
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    exact hT_empty v

/-- **Main Theorem 2 (`gurvich_delta_conjecture_sym2` — Edge-Coloring `Sym2 V → Fin d` Form):**
For every edge-coloring `φ : Sym2 V → Fin d` of the complete graph on a finite vertex set `V`
containing a rainbow triangle, there exist maximal independent sets `S : Fin d → Set V` in the
chromatic components `chromaticComponent φ i` with `(⋂ i : Fin d, S i) = ∅`. -/
theorem gurvich_delta_conjecture_sym2
    {V : Type*} [Fintype V] {d : ℕ} (φ : Sym2 V → Fin d)
    (hrainbow : ∃ a b q : V, a ≠ b ∧ b ≠ q ∧ q ≠ a ∧
      φ s(a, b) ≠ φ s(b, q) ∧ φ s(b, q) ≠ φ s(q, a) ∧ φ s(q, a) ≠ φ s(a, b)) :
    ∃ S : Fin d → Set V,
      (∀ i : Fin d, Maximal (chromaticComponent φ i).IsIndepSet (S i)) ∧
      (⋂ i : Fin d, S i) = ∅ := by
  refine gurvich_delta_conjecture (chromaticComponent φ) ?_ ?_
  · intro u v huv
    exact ⟨φ s(u, v), ⟨huv, rfl⟩, fun i hi => hi.2.symm⟩
  · rcases hrainbow with ⟨a, b, q, hab, hbq, hqa, h12, h23, h31⟩
    exact ⟨a, b, q, hab, hbq, hqa, φ s(a, b), φ s(b, q), φ s(q, a),
      h12, h23, h31, ⟨hab, rfl⟩, ⟨hbq, rfl⟩, ⟨hqa, rfl⟩⟩

/-- A `d`-graph `(V; φ)` is *CIS* if every transversal of maximal independent sets across its `d`
chromatic components has nonempty intersection (`wiki240_arxiv_v2.tex`, L175–179). -/
def IsCISdGraph {V : Type*} {d : ℕ} (φ : Sym2 V → Fin d) : Prop :=
  ∀ S : Fin d → Set V,
    (∀ i : Fin d, Maximal (chromaticComponent φ i).IsIndepSet (S i)) →
    (⋂ i : Fin d, S i).Nonempty

/-- A `d`-graph `(V; φ)` is *Gallai* if it contains no rainbow triangle (`wiki240_arxiv_v2.tex`,
L190–195). -/
def IsGallaiColoring {V : Type*} {d : ℕ} (φ : Sym2 V → Fin d) : Prop :=
  ¬ ∃ a b q : V, a ≠ b ∧ b ≠ q ∧ q ≠ a ∧
      φ s(a, b) ≠ φ s(b, q) ∧ φ s(b, q) ≠ φ s(q, a) ∧ φ s(q, a) ≠ φ s(a, b)

/-- **Main Theorem 3 (`every_cis_d_graph_is_gallai` — Gurvich's Conjecture 1.1 Verbatim):**
Every finite CIS `d`-graph is Gallai. -/
theorem every_cis_d_graph_is_gallai
    {V : Type*} [Fintype V] {d : ℕ} (φ : Sym2 V → Fin d)
    (hcis : IsCISdGraph φ) : IsGallaiColoring φ := by
  intro hrainbow
  rcases gurvich_delta_conjecture_sym2 φ hrainbow with ⟨S, hS_max, hS_empty⟩
  rcases hcis S hS_max with ⟨v, hv⟩
  rw [hS_empty] at hv
  exact Set.notMem_empty v hv

/-- Concrete non-vacuity check on `V = Fin 3`, `d = 3`: the rainbow `K_3` satisfies all hypotheses
of `gurvich_delta_conjecture_sym2` and admits maximal independent sets with empty intersection. -/
theorem gurvich_delta_conjecture_nonvacuous_K3 :
    ∃ (φ : Sym2 (Fin 3) → Fin 3),
      (∃ a b q : Fin 3, a ≠ b ∧ b ≠ q ∧ q ≠ a ∧
        φ s(a, b) ≠ φ s(b, q) ∧ φ s(b, q) ≠ φ s(q, a) ∧ φ s(q, a) ≠ φ s(a, b)) ∧
      ∃ S : Fin 3 → Set (Fin 3),
        (∀ i : Fin 3, Maximal (chromaticComponent φ i).IsIndepSet (S i)) ∧
        (⋂ i : Fin 3, S i) = ∅ := by
  let φ : Sym2 (Fin 3) → Fin 3 :=
    Sym2.lift ⟨fun u v =>
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0
      else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1
      else 2,
      fun u v => by fin_cases u <;> fin_cases v <;> decide⟩
  have hrainbow : ∃ a b q : Fin 3, a ≠ b ∧ b ≠ q ∧ q ≠ a ∧
      φ s(a, b) ≠ φ s(b, q) ∧ φ s(b, q) ≠ φ s(q, a) ∧ φ s(q, a) ≠ φ s(a, b) :=
    ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨φ, hrainbow, gurvich_delta_conjecture_sym2 φ hrainbow⟩

end MATH10263

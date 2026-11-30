import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Formal Results on Open Problems from ARXM-30134
(32nd Workshop on Cycles and Colourings, arXiv:2411.10046)

This file formalizes three self-contained theorems addressing open problems posed in
*Open problems of the 32nd Workshop on Cycles and Colourings* (ed. A. Onderko, arXiv:2411.10046):

1. **Barát's Problem on Crumby Coloring Relaxations (`barat.tex`):**
   Every finite simple cubic graph `G` admits a blue-red vertex partition `(B, R)` with
   `Δ(G[B]) ≤ 1`, `δ(G[R]) ≥ 1`, and the *leaf-domination property* that every vertex `v ∈ R`
   with `deg_R(v) ≥ 2` is adjacent in `R` to a red leaf (`deg_R(u) = 1`).
   As immediate corollaries:
   - The non-leaf red subgraph `G[R_{≥2}]` satisfies `Δ(G[R_{≥2}]) ≤ 2` (every component of `G[R]`
     is a caterpillar or a unicyclic sun);
   - Every red vertex of red-degree `3` with a single red leaf neighbor forces all blue neighbors
     of that leaf to be isolated in `B`.

2. **Tuza & Caro's Problem on Type-A / Type-B Vertex Orderings (`tuza.tex`):**
   - Exact structural characterization: `G` admits a Type-B order iff there exists an independent
     set `S` such that `G \ S` admits a Type-A order.
   - Obstruction theorem: any nonempty graph (or induced subgraph) where every vertex has positive
     even degree admits no Type-A order.

3. **Horák–Rosa Conjecture on Extended Petersen Graphs (`hahn1.tex`):**
   - General Apex Reduction Theorem for all `k ≥ 1`, `n = 4k + 1`, and `S`: whenever a
     `2k`-vertex subset `W ⊆ ZMod n` admits matchings `M₁ ⊆ Circ(n, S)` and `M₂ ⊆ Circ(n, S̄)`
     covering `W` whose apex-completed `2k`-regular graphs are `2k`-edge-colorable, the extended
     Petersen graph `XP(2n, S)` is Class 1 (`(2k + 1)`-edge-colorable).
-/

open Finset

namespace ARXM30134

/-! ## Part 1: Barát's Problem on Crumby Coloring Relaxations (`barat.tex`) -/

section Barat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The red vertex set complementary to the blue vertex set `B`. -/
def redSet (B : Finset V) : Finset V := Finset.univ \ B

/-- Degree of `v` inside a vertex subset `S`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ S).card

/-- Twice the number of edges induced by `S`, i.e., `∑ v ∈ S, deg_S(v)`. -/
def twiceEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

/-- A blue-red partition `(B, univ \ B)` satisfying `Δ(G[B]) ≤ 1` and `δ(G[R]) ≥ 1`. -/
def ValidPartition (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  (∀ b ∈ B, degIn G B b ≤ 1) ∧ (∀ r ∈ redSet B, 1 ≤ degIn G (redSet B) r)

lemma mem_redSet_iff (B : Finset V) (v : V) : v ∈ redSet B ↔ v ∉ B := by
  simp [redSet]

lemma degIn_add_degIn_redSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (v : V) :
    degIn G B v + degIn G (redSet B) v = G.degree v := by
  unfold degIn redSet
  rw [← Finset.card_union_of_disjoint]
  · have h : (G.neighborFinset v ∩ B) ∪ (G.neighborFinset v ∩ (Finset.univ \ B)) =
        G.neighborFinset v := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      tauto
    rw [h, SimpleGraph.card_neighborFinset_eq_degree]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_inter, mem_sdiff, mem_univ, true_and] at hx1 hx2
    exact hx2.2 hx1.2

lemma degIn_erase_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u v : V} (hv : v ∈ S) (hadj : G.Adj u v) :
    degIn G (S.erase v) u + 1 = degIn G S u := by
  unfold degIn
  have hmem : v ∈ G.neighborFinset u ∩ S := by
    simp [SimpleGraph.mem_neighborFinset, hadj, hv]
  have heq : G.neighborFinset u ∩ S.erase v = (G.neighborFinset u ∩ S).erase v := by
    ext x
    simp only [mem_inter, mem_erase]
    tauto
  rw [heq, Finset.card_erase_add_one hmem]

lemma degIn_erase_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u v : V} (hnadj : ¬ G.Adj u v) :
    degIn G (S.erase v) u = degIn G S u := by
  unfold degIn
  congr 1
  ext x
  simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx1, ?_, hx2⟩
    rintro rfl
    exact hnadj hx1

lemma degIn_insert_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u v : V} (hv : v ∉ S) (hadj : G.Adj u v) :
    degIn G (insert v S) u = degIn G S u + 1 := by
  unfold degIn
  have hnotmem : v ∉ G.neighborFinset u ∩ S := by simp [hv]
  have heq : G.neighborFinset u ∩ insert v S = insert v (G.neighborFinset u ∩ S) := by
    ext x
    simp only [mem_inter, mem_insert, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hx1, rfl | hx2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx1, hx2⟩
    · rintro (rfl | ⟨hx1, hx2⟩)
      · exact ⟨hadj, Or.inl rfl⟩
      · exact ⟨hx1, Or.inr hx2⟩
  rw [heq, Finset.card_insert_of_notMem hnotmem]

lemma degIn_insert_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u v : V} (hnadj : ¬ G.Adj u v) :
    degIn G (insert v S) u = degIn G S u := by
  unfold degIn
  congr 1
  ext x
  simp only [mem_inter, mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hx1, rfl | hx2⟩
    · exact absurd hx1 hnadj
    · exact ⟨hx1, hx2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨hx1, Or.inr hx2⟩

lemma degIn_erase_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degIn G (S.erase v) v = degIn G S v :=
  degIn_erase_of_not_adj G (G.loopless.irrefl v)

lemma degIn_insert_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    degIn G (insert v S) v = degIn G S v :=
  degIn_insert_of_not_adj G (G.loopless.irrefl v)

/-- Removing a vertex `v ∈ S` reduces `twiceEdgeCount G S` by `2 * deg_S(v)`. -/
lemma twiceEdgeCount_erase (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    twiceEdgeCount G (S.erase v) + 2 * degIn G S v = twiceEdgeCount G S := by
  unfold twiceEdgeCount
  have hsplit : ∑ u ∈ S, degIn G S u = degIn G S v + ∑ u ∈ S.erase v, degIn G S u := by
    rw [Finset.add_sum_erase S (fun u => degIn G S u) hv]
  have hdiff : ∑ u ∈ S.erase v, degIn G S u =
      ∑ u ∈ S.erase v, degIn G (S.erase v) u + degIn G S v := by
    have hpt : ∀ u ∈ S.erase v,
        degIn G S u = degIn G (S.erase v) u + if G.Adj u v then 1 else 0 := by
      intro u _
      by_cases hadj : G.Adj u v
      · simp [hadj, ← degIn_erase_of_adj G hv hadj]
      · simp [hadj, degIn_erase_of_not_adj G hadj]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.card_filter]
    unfold degIn
    congr 1
    ext u
    simp only [mem_filter, mem_erase, mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, huS⟩, hadj⟩; exact ⟨hadj.symm, huS⟩
    · rintro ⟨hadj, huS⟩
      refine ⟨⟨?_, huS⟩, hadj.symm⟩
      rintro rfl
      exact G.loopless.irrefl _ hadj
  omega

/-- Inserting a vertex `b ∉ S` increases `twiceEdgeCount G S` by `2 * deg_S(b)`. -/
lemma twiceEdgeCount_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {b : V} (hb : b ∉ S) :
    twiceEdgeCount G (insert b S) = twiceEdgeCount G S + 2 * degIn G S b := by
  have h := twiceEdgeCount_erase G (S := insert b S) (v := b) (mem_insert_self b S)
  rw [Finset.erase_insert hb, degIn_insert_self] at h
  omega

lemma redSet_insert (B : Finset V) (v : V) :
    redSet (insert v B) = (redSet B).erase v := by
  ext x
  simp only [redSet, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase, not_or]

lemma redSet_insert_erase {B : Finset V} {v b : V} (hb : b ∈ B) (hv : v ∉ B) :
    redSet (insert v (B.erase b)) = insert b ((redSet B).erase v) := by
  ext x
  simp only [redSet, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
  by_cases hxb : x = b
  · subst hxb
    have hxv : x ≠ v := fun h => hv (h ▸ hb)
    simp [hb, hxv]
  · by_cases hxv : x = v
    · subst hxv; simp [hxb]
    · simp [hxb, hxv]

lemma validPartition_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 1 ≤ G.degree v) :
    ValidPartition G ∅ := by
  refine ⟨by simp, ?_⟩
  intro r _
  have h : degIn G (redSet ∅) r = G.degree r := by
    have := degIn_add_degIn_redSet G ∅ r
    simp [degIn] at this
    exact this
  rw [h]
  exact hmin r

/-- Every finite simple cubic graph admits a valid blue-red partition minimizing `|E(G[R])|`. -/
lemma exists_min_validPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3) :
    ∃ B : Finset V, ValidPartition G B ∧
      ∀ B' : Finset V, ValidPartition G B' →
        twiceEdgeCount G (redSet B) ≤ twiceEdgeCount G (redSet B') := by
  classical
  let validSets : Finset (Finset V) := Finset.univ.filter (fun B => ValidPartition G B)
  have hne : validSets.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [validSets, mem_filter, mem_univ, true_and]
    exact validPartition_empty G (fun w => by have := hcubic w; omega)
  obtain ⟨B, hBmem, hBmin⟩ :=
    Finset.exists_min_image validSets (fun B => twiceEdgeCount G (redSet B)) hne
  refine ⟨B, (mem_filter.mp hBmem).2, ?_⟩
  intro B' hB'
  exact hBmin B' (mem_filter.mpr ⟨mem_univ B', hB'⟩)

/-- **Barát's Problem (ARXM-30134, `barat.tex`) — Universal Leaf-Domination Theorem.**
Every finite simple cubic graph admits a blue-red vertex partition `(B, R)` such that:
1. `Δ(G[B]) ≤ 1`,
2. `δ(G[R]) ≥ 1`,
3. Every vertex `v ∈ R` with `deg_R(v) ≥ 2` has a red leaf neighbor `u ∈ R` (`deg_R(u) = 1`),
4. Consequently, the non-leaf red subgraph `G[R_{≥2}]` satisfies `Δ(G[R_{≥2}]) ≤ 2`,
5. Every degree-3 red vertex with a unique red leaf neighbor `u` forces every blue neighbor of
   `u` to be isolated in `B`. -/
theorem barat_crumby_relaxation (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3) :
    ∃ B : Finset V,
      ValidPartition G B ∧
      (∀ v ∈ redSet B, 2 ≤ degIn G (redSet B) v →
        ∃ u ∈ G.neighborFinset v ∩ redSet B, degIn G (redSet B) u = 1) ∧
      (let R := redSet B
       let R2 := R.filter (fun v => 2 ≤ degIn G R v)
       ∀ v ∈ R2, degIn G R2 v ≤ 2) ∧
      (∀ v ∈ redSet B, degIn G (redSet B) v = 3 →
        ∀ u ∈ G.neighborFinset v ∩ redSet B, degIn G (redSet B) u = 1 →
        (∀ w ∈ (G.neighborFinset v ∩ redSet B).erase u, 2 ≤ degIn G (redSet B) w) →
        ∀ b ∈ G.neighborFinset u ∩ B, degIn G B b = 0) := by
  obtain ⟨B, hvalid, hmin⟩ := exists_min_validPartition G hcubic
  have hleaf : ∀ v ∈ redSet B, 2 ≤ degIn G (redSet B) v →
      ∃ u ∈ G.neighborFinset v ∩ redSet B, degIn G (redSet B) u = 1 := by
    intro v hvR hvdeg
    by_contra hno
    push Not at hno
    have hall : ∀ u ∈ G.neighborFinset v ∩ redSet B, 2 ≤ degIn G (redSet B) u := by
      intro u hu
      have h1 : 1 ≤ degIn G (redSet B) u := hvalid.2 u (mem_inter.mp hu).2
      have hne1 : degIn G (redSet B) u ≠ 1 := hno u hu
      omega
    have hvnotB : v ∉ B := (mem_redSet_iff B v).mp hvR
    have hdeg_sum := degIn_add_degIn_redSet G B v
    rw [hcubic v] at hdeg_sum
    -- Case 1: deg_B(v) = 0, or deg_B(v) = 1 with unique blue neighbor b having deg_B(b) = 0
    by_cases hcanMove : ∀ b ∈ G.neighborFinset v ∩ B, degIn G B b = 0
    · -- Move v from R to B
      let B' := insert v B
      have hB'_valid : ValidPartition G B' := by
        constructor
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxB
          · rw [degIn_insert_self]
            omega
          · by_cases hadj : G.Adj x v
            · rw [degIn_insert_of_adj G hvnotB hadj]
              have hxb : x ∈ G.neighborFinset v ∩ B :=
                mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm, hxB⟩
              rw [hcanMove x hxb]
            · rw [degIn_insert_of_not_adj G hadj]
              exact hvalid.1 x hxB
        · intro r hr
          rw [redSet_insert] at hr ⊢
          have hrR : r ∈ redSet B := (mem_erase.mp hr).2
          by_cases hadj : G.Adj r v
          · have hrm : r ∈ G.neighborFinset v ∩ redSet B :=
              mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v r).mpr hadj.symm, hrR⟩
            have h2 := hall r hrm
            have he := degIn_erase_of_adj G hvR hadj
            omega
          · rw [degIn_erase_of_not_adj G hadj]
            exact hvalid.2 r hrR
      have hle := hmin B' hB'_valid
      rw [redSet_insert] at hle
      have hdec := twiceEdgeCount_erase G hvR
      omega
    · -- Case 2: there exists b ∈ N_G(v) ∩ B with deg_B(b) ≥ 1 (hence = 1), so deg_B(v) = 1 and deg_R(v) = 2
      push Not at hcanMove
      obtain ⟨b, hbmem, hbpos⟩ := hcanMove
      have hbB : b ∈ B := (mem_inter.mp hbmem).2
      have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp (mem_inter.mp hbmem).1
      have hbv : G.Adj b v := hvb.symm
      have hbdegB : degIn G B b = 1 := by
        have h1 := hvalid.1 b hbB
        omega
      have hvdegB : degIn G B v = 1 := by
        have h1 : 1 ≤ degIn G B v := Finset.card_pos.mpr ⟨b, hbmem⟩
        omega
      have hvdegR : degIn G (redSet B) v = 2 := by omega
      have hbv_only : G.neighborFinset v ∩ B = {b} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hvdegB
        have hbx : b = x := mem_singleton.mp (hx ▸ hbmem)
        exact hbx ▸ hx
      have hbdegR : degIn G (redSet B) b = 2 := by
        have hs := degIn_add_degIn_redSet G B b
        rw [hcubic b, hbdegB] at hs
        omega
      have hbdegR' : degIn G ((redSet B).erase v) b = 1 := by
        have he := degIn_erase_of_adj G hvR hbv
        omega
      -- Swap v → B and b → R
      let B' := insert v (B.erase b)
      have hbnotR' : b ∉ (redSet B).erase v := by
        intro h
        exact (mem_redSet_iff B b).mp (mem_erase.mp h).2 hbB
      have hR'_eq : redSet B' = insert b ((redSet B).erase v) :=
        redSet_insert_erase hbB hvnotB
      have hv_no_B' : ∀ x ∈ B.erase b, ¬ G.Adj x v := by
        intro x hx hadj
        have hxm : x ∈ G.neighborFinset v ∩ B :=
          mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm, (mem_erase.mp hx).2⟩
        rw [hbv_only, mem_singleton] at hxm
        exact (mem_erase.mp hx).1 hxm
      have hB'_valid : ValidPartition G B' := by
        constructor
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxBe
          · rw [degIn_insert_self]
            unfold degIn
            have hemp : G.neighborFinset x ∩ B.erase b = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro y hy
              exact hv_no_B' y (mem_inter.mp hy).2
                ((SimpleGraph.mem_neighborFinset G x y).mp (mem_inter.mp hy).1).symm
            rw [hemp, card_empty]; omega
          · rw [degIn_insert_of_not_adj G (hv_no_B' x hxBe)]
            have hle1 : degIn G (B.erase b) x ≤ degIn G B x := by
              unfold degIn
              exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset b B))
            exact hle1.trans (hvalid.1 x (mem_erase.mp hxBe).2)
        · intro r hr
          rw [hR'_eq] at hr ⊢
          rcases mem_insert.mp hr with rfl | hrRe
          · rw [degIn_insert_self, hbdegR']
          · have hle1 : degIn G ((redSet B).erase v) r ≤ degIn G (insert b ((redSet B).erase v)) r := by
              unfold degIn
              exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert b _))
            have hrR : r ∈ redSet B := (mem_erase.mp hrRe).2
            have h1 : 1 ≤ degIn G ((redSet B).erase v) r := by
              by_cases hadj : G.Adj r v
              · have hrm : r ∈ G.neighborFinset v ∩ redSet B :=
                  mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v r).mpr hadj.symm, hrR⟩
                have h2 := hall r hrm
                have he := degIn_erase_of_adj G hvR hadj
                omega
              · rw [degIn_erase_of_not_adj G hadj]
                exact hvalid.2 r hrR
            exact h1.trans hle1
      have hle := hmin B' hB'_valid
      rw [hR'_eq, twiceEdgeCount_insert G hbnotR', hbdegR'] at hle
      have hdec := twiceEdgeCount_erase G hvR
      omega
  refine ⟨B, hvalid, hleaf, ?_, ?_⟩
  · -- Corollary 1: Δ(G[R_{≥2}]) ≤ 2
    dsimp only
    intro v hvR2
    have hvR : v ∈ redSet B := (mem_filter.mp hvR2).1
    have hvdeg : 2 ≤ degIn G (redSet B) v := (mem_filter.mp hvR2).2
    obtain ⟨u, hu, hudeg⟩ := hleaf v hvR hvdeg
    have hsub : G.neighborFinset v ∩ (redSet B).filter (fun w => 2 ≤ degIn G (redSet B) w) ⊆
        (G.neighborFinset v ∩ redSet B).erase u := by
      intro w hw
      rw [mem_inter, mem_filter] at hw
      rw [mem_erase, mem_inter]
      refine ⟨?_, hw.1, hw.2.1⟩
      rintro rfl
      omega
    have hcard : degIn G ((redSet B).filter (fun w => 2 ≤ degIn G (redSet B) w)) v ≤
        ((G.neighborFinset v ∩ redSet B).erase u).card := Finset.card_le_card hsub
    have hle3 : (G.neighborFinset v ∩ redSet B).card ≤ 3 := by
      have hs := degIn_add_degIn_redSet G B v
      rw [hcubic v] at hs
      unfold degIn at hs
      omega
    have hcard_er : ((G.neighborFinset v ∩ redSet B).erase u).card + 1 =
        (G.neighborFinset v ∩ redSet B).card := Finset.card_erase_add_one hu
    omega
  · -- Corollary 2: degree-3 spine vertex forces blue neighbors of its unique leaf to be isolated in B
    intro v hvR hvdeg3 u hu hudeg1 hothers b hbmem
    by_contra hbne0
    have hbB : b ∈ B := (mem_inter.mp hbmem).2
    have hub : G.Adj u b := (SimpleGraph.mem_neighborFinset G u b).mp (mem_inter.mp hbmem).1
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (mem_inter.mp hu).1
    have hvnotB : v ∉ B := (mem_redSet_iff B v).mp hvR
    have hvdegB0 : degIn G B v = 0 := by
      have hs := degIn_add_degIn_redSet G B v
      rw [hcubic v, hvdeg3] at hs
      omega
    have hv_no_B : ∀ x ∈ B, ¬ G.Adj x v := by
      intro x hx hadj
      have hmem : x ∈ G.neighborFinset v ∩ B :=
        mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm, hx⟩
      have hpos : 0 < degIn G B v := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hbdegB1 : degIn G B b = 1 := by
      have h1 := hvalid.1 b hbB
      omega
    have hbdegR2 : degIn G (redSet B) b = 2 := by
      have hs := degIn_add_degIn_redSet G B b
      rw [hcubic b, hbdegB1] at hs
      omega
    have hnbv : ¬ G.Adj b v := hv_no_B b hbB
    have hbdegR' : degIn G ((redSet B).erase v) b = 2 := by
      rw [degIn_erase_of_not_adj G hnbv, hbdegR2]
    let B' := insert v (B.erase b)
    have hR'_eq : redSet B' = insert b ((redSet B).erase v) :=
      redSet_insert_erase hbB hvnotB
    have hbnotR' : b ∉ (redSet B).erase v := by
      intro h
      exact (mem_redSet_iff B b).mp (mem_erase.mp h).2 hbB
    have hB'_valid : ValidPartition G B' := by
      constructor
      · intro x hx
        rcases mem_insert.mp hx with rfl | hxBe
        · rw [degIn_insert_self]
          unfold degIn
          have hemp : G.neighborFinset x ∩ B.erase b = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            exact hv_no_B y (mem_erase.mp (mem_inter.mp hy).2).2
              ((SimpleGraph.mem_neighborFinset G x y).mp (mem_inter.mp hy).1).symm
          rw [hemp, card_empty]; omega
        · rw [degIn_insert_of_not_adj G (hv_no_B x (mem_erase.mp hxBe).2)]
          have hle1 : degIn G (B.erase b) x ≤ degIn G B x := by
            unfold degIn
            exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset b B))
          exact hle1.trans (hvalid.1 x (mem_erase.mp hxBe).2)
      · intro r hr
        rw [hR'_eq] at hr ⊢
        rcases mem_insert.mp hr with rfl | hrRe
        · rw [degIn_insert_self, hbdegR']; omega
        · by_cases hru : r = u
          · subst hru
            have hmem : b ∈ G.neighborFinset r ∩ insert b ((redSet B).erase v) :=
              mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G r b).mpr hub, mem_insert_self b _⟩
            exact Finset.card_pos.mpr ⟨b, hmem⟩
          · have hle1 : degIn G ((redSet B).erase v) r ≤ degIn G (insert b ((redSet B).erase v)) r := by
              unfold degIn
              exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert b _))
            have hrR : r ∈ redSet B := (mem_erase.mp hrRe).2
            have h1 : 1 ≤ degIn G ((redSet B).erase v) r := by
              by_cases hadj : G.Adj r v
              · have hrm : r ∈ (G.neighborFinset v ∩ redSet B).erase u :=
                  mem_erase.mpr ⟨hru, mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v r).mpr hadj.symm, hrR⟩⟩
                have h2 := hothers r hrm
                have he := degIn_erase_of_adj G hvR hadj
                omega
              · rw [degIn_erase_of_not_adj G hadj]
                exact hvalid.2 r hrR
            exact h1.trans hle1
    have hle := hmin B' hB'_valid
    rw [hR'_eq, twiceEdgeCount_insert G hbnotR', hbdegR'] at hle
    have hdec := twiceEdgeCount_erase G hvR
    omega

end Barat

/-! ## Part 2: Tuza & Caro's Problem on Type-A / Type-B Vertex Orderings (`tuza.tex`) -/

section TuzaCaro

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Backward degree `d^-(v)` relative to a ranking `r : V → ℕ` on vertex subset `T`. -/
def dMinus (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (r : V → ℕ) (v : V) : ℕ :=
  (T.filter (fun u => r u < r v ∧ G.Adj u v)).card

/-- Forward degree `d^+(v)` relative to a ranking `r : V → ℕ` on vertex subset `T`. -/
def dPlus (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (r : V → ℕ) (v : V) : ℕ :=
  (T.filter (fun u => r v < r u ∧ G.Adj u v)).card

/-- A linear ordering (represented as a ranking injective on `T`) is Type-A on `T`. -/
def IsTypeAOn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (r : V → ℕ) : Prop :=
  Set.InjOn r T ∧ ∀ v ∈ T, dMinus G T r v = 0 ∨ Odd (dMinus G T r v)

/-- A linear ordering (represented as a ranking injective on `T`) is Type-B on `T`. -/
def IsTypeBOn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (r : V → ℕ) : Prop :=
  Set.InjOn r T ∧ ∀ v ∈ T,
    dMinus G T r v = 0 ∨ Odd (dMinus G T r v) ∨ (Even (dMinus G T r v) ∧ dPlus G T r v = 0)

def HasTypeAOn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  ∃ r : V → ℕ, IsTypeAOn G T r

def HasTypeBOn (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  ∃ r : V → ℕ, IsTypeBOn G T r

def IsIndepFinset (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- **Tuza & Caro's Problem (ARXM-30134, `tuza.tex`) — Exact Structural Reduction of Type-B to Type-A.**
A graph (induced on `T`) admits a Type-B ordering if and only if there exists an independent
set `S ⊆ T` such that `T \ S` admits a Type-A ordering. -/
theorem typeB_iff_exists_indep_typeA (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    HasTypeBOn G T ↔ ∃ S ⊆ T, IsIndepFinset G S ∧ HasTypeAOn G (T \ S) := by
  constructor
  · rintro ⟨r, hinj, hB⟩
    let S := T.filter (fun v => dPlus G T r v = 0)
    have hST : S ⊆ T := filter_subset _ T
    have hInd : IsIndepFinset G S := by
      intro u hu v hv hadj
      have huT : u ∈ T := (mem_filter.mp hu).1
      have hvT : v ∈ T := (mem_filter.mp hv).1
      have hu0 : dPlus G T r u = 0 := (mem_filter.mp hu).2
      have hv0 : dPlus G T r v = 0 := (mem_filter.mp hv).2
      have hne : r u ≠ r v := fun h => G.loopless.irrefl u (hinj huT hvT h ▸ hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < dPlus G T r u :=
          Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvT, hlt, hadj.symm⟩⟩
        omega
      · have hpos : 0 < dPlus G T r v :=
          Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨huT, hgt, hadj⟩⟩
        omega
    refine ⟨S, hST, hInd, r, hinj.mono (by intro x hx; exact (mem_sdiff.mp hx).1), ?_⟩
    intro v hv
    have hvT : v ∈ T := (mem_sdiff.mp hv).1
    have hvnotS : v ∉ S := (mem_sdiff.mp hv).2
    have hvplus : dPlus G T r v ≠ 0 := by
      intro h0
      exact hvnotS (mem_filter.mpr ⟨hvT, h0⟩)
    have hd_eq : dMinus G (T \ S) r v = dMinus G T r v := by
      unfold dMinus
      congr 1
      ext u
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨huT, _⟩, hlt, hadj⟩; exact ⟨huT, hlt, hadj⟩
      · rintro ⟨huT, hlt, hadj⟩
        refine ⟨⟨huT, ?_⟩, hlt, hadj⟩
        intro huS
        have hu0 : dPlus G T r u = 0 := (mem_filter.mp huS).2
        have hpos : 0 < dPlus G T r u :=
          Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨hvT, hlt, hadj.symm⟩⟩
        omega
    rw [hd_eq]
    rcases hB v hvT with h0 | hodd | ⟨_, hplus0⟩
    · exact Or.inl h0
    · exact Or.inr hodd
    · exact absurd hplus0 hvplus
  · rintro ⟨S, hST, hInd, r, hinj, hA⟩
    classical
    let M : ℕ := (T \ S).sup r + 1
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let r' : V → ℕ := fun v => if v ∈ S then M + (e v).val else r v
    have hlt_M : ∀ v ∈ T \ S, r v < M := by
      intro v hv
      exact Nat.lt_succ_of_le (Finset.le_sup (f := r) hv)
    have hinj' : Set.InjOn r' T := by
      intro u hu v hv heq
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · simp only [r', huS, hvS, ite_true] at heq
        have hval : (e u).val = (e v).val := by omega
        exact e.injective (Fin.ext hval)
      · simp only [r', huS, hvS, ite_true, ite_false] at heq
        have := hlt_M v (mem_sdiff.mpr ⟨hv, hvS⟩)
        omega
      · simp only [r', huS, hvS, ite_true, ite_false] at heq
        have := hlt_M u (mem_sdiff.mpr ⟨hu, huS⟩)
        omega
      · simp only [r', huS, hvS, ite_false] at heq
        exact hinj (mem_sdiff.mpr ⟨hu, huS⟩) (mem_sdiff.mpr ⟨hv, hvS⟩) heq
    refine ⟨r', hinj', ?_⟩
    intro v hvT
    by_cases hvS : v ∈ S
    · -- v ∈ S has dPlus = 0 since S is independent and all of T \ S precedes S
      have hplus0 : dPlus G T r' v = 0 := by
        unfold dPlus
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [mem_filter] at hu
        obtain ⟨huT, hlt, hadj⟩ := hu
        by_cases huS : u ∈ S
        · exact hInd u huS v hvS hadj
        · have h1 := hlt_M u (mem_sdiff.mpr ⟨huT, huS⟩)
          simp only [r', hvS, huS, ite_true, ite_false] at hlt
          omega
      rcases Nat.even_or_odd (dMinus G T r' v) with heven | hodd
      · exact Or.inr (Or.inr ⟨heven, hplus0⟩)
      · exact Or.inr (Or.inl hodd)
    · -- v ∈ T \ S preserves its exact backward degree from T \ S
      have hvTS : v ∈ T \ S := mem_sdiff.mpr ⟨hvT, hvS⟩
      have hd_eq : dMinus G T r' v = dMinus G (T \ S) r v := by
        unfold dMinus
        congr 1
        ext u
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨huT, hlt, hadj⟩
          by_cases huS : u ∈ S
          · have h1 := hlt_M v hvTS
            simp only [r', huS, hvS, ite_true, ite_false] at hlt
            omega
          · simp only [r', huS, hvS, ite_false] at hlt
            exact ⟨⟨huT, huS⟩, hlt, hadj⟩
        · rintro ⟨⟨huT, huS⟩, hlt, hadj⟩
          simp only [r', huS, hvS, ite_false]
          exact ⟨huT, hlt, hadj⟩
      rw [hd_eq]
      rcases hA v hvTS with h0 | hodd
      · exact Or.inl h0
      · exact Or.inr (Or.inl hodd)

/-- Obstruction to Type-A orderings: any nonempty subset `T` in which every vertex has
positive even degree in `G[T]` admits no Type-A ordering. -/
theorem not_hasTypeAOn_of_all_pos_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (hne : T.Nonempty)
    (heven : ∀ v ∈ T, Even (degIn G T v) ∧ 0 < degIn G T v) :
    ¬ HasTypeAOn G T := by
  rintro ⟨r, hinj, hA⟩
  obtain ⟨vmax, hvT, hvmax⟩ := Finset.exists_max_image T r hne
  have hd_eq : dMinus G T r vmax = degIn G T vmax := by
    unfold dMinus degIn
    congr 1
    ext u
    simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huT, _, hadj⟩; exact ⟨hadj.symm, huT⟩
    · rintro ⟨hadj, huT⟩
      refine ⟨huT, ?_, hadj.symm⟩
      have hle := hvmax u huT
      have hne_r : r u ≠ r vmax := fun h => G.loopless.irrefl vmax (hinj huT hvT h ▸ hadj)
      omega
  have hAv := hA vmax hvT
  rw [hd_eq] at hAv
  obtain ⟨hev, hpos⟩ := heven vmax hvT
  rcases hAv with h0 | hodd
  · omega
  · exact (Nat.not_odd_iff_even.mpr hev) hodd

end TuzaCaro

/-! ## Part 3: Horák–Rosa Conjecture on Extended Petersen Graphs (`hahn1.tex`) -/

section HorakRosa

/-- Symmetric proper edge-coloring of a simple graph `G` with `m` colors. -/
structure ProperEdgeColoring {V : Type*} (G : SimpleGraph V) (m : ℕ) where
  color : V → V → Fin m
  symm : ∀ u v, color u v = color v u
  proper : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → color u v ≠ color u w

/-- Circulant graph on `ZMod n` generated by a subset `S ⊆ ZMod n`. -/
def circulantGraph (n : ℕ) (S : Finset (ZMod n)) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ ((x - y) ∈ S ∨ (y - x) ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Extended Petersen graph `XP(2n, S)` on `ZMod n × Bool`, with top layer `false` using `S`,
bottom layer `true` using `Sbar`, and rungs `(x, false) ~ (x, true)`. -/
def extendedPetersen (n : ℕ) (S Sbar : Finset (ZMod n)) : SimpleGraph (ZMod n × Bool) where
  Adj u v :=
    (u.2 = false ∧ v.2 = false ∧ (circulantGraph n S).Adj u.1 v.1) ∨
    (u.2 = true  ∧ v.2 = true  ∧ (circulantGraph n Sbar).Adj u.1 v.1) ∨
    (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h2⟩
    · exact (circulantGraph n S).loopless.irrefl u.1 h3
    · exact (circulantGraph n Sbar).loopless.irrefl u.1 h3
    · exact h2 rfl⟩

/-- Matching `M` inside `G` covering a vertex subset `W` (every `w ∈ W` has degree at most 1 in `M`
and every edge of `M` lies inside `W`). -/
structure MatchingOn {V : Type*} (G : SimpleGraph V) (W : Finset V) where
  M : SimpleGraph V
  sub : ∀ u v, M.Adj u v → G.Adj u v
  inW : ∀ u v, M.Adj u v → u ∈ W ∧ v ∈ W
  deg_le_one : ∀ u v w, M.Adj u v → M.Adj u w → v = w

/-- Apex-completed graph `(G \ M) + ∞(W)` on `Option V`, where `none` is the apex connected
to every `some w` with `w ∈ W`. -/
def apexGraph {V : Type*} (G M : SimpleGraph V) (W : Finset V) : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | none, some w => w ∈ W
    | some w, none => w ∈ W
    | some x, some y => G.Adj x y ∧ ¬ M.Adj x y
    | none, none => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
  loopless := ⟨fun a h => by
    cases a with
    | none => exact h
    | some x => exact G.loopless.irrefl x h.1⟩

/-- **Horák–Rosa Conjecture (ARXM-30134, `hahn1.tex`) — General Apex Reduction Theorem.**
For any `k ≥ 1`, `n = 4k + 1`, and distance sets `S, Sbar ⊆ ZMod n`:
if a `2k`-vertex subset `W ⊆ ZMod n` admits matchings `M₁ ⊆ Circ(n, S)` and
`M₂ ⊆ Circ(n, Sbar)` on `W` such that both apex-completed graphs
`(Circ(n, S) \ M₁) + ∞(W)` and `(Circ(n, Sbar) \ M₂) + ∞(W)` admit proper `2k`-edge-colorings,
then `XP(2n, S)` admits a proper `(2k + 1)`-edge-coloring (i.e., is Class 1). -/
theorem xp_class1_of_apex_colorings (k : ℕ) (S Sbar : Finset (ZMod (4 * k + 1)))
    (W : Finset (ZMod (4 * k + 1))) (hWcard : W.card = 2 * k)
    (M₁ : MatchingOn (circulantGraph (4 * k + 1) S) W)
    (M₂ : MatchingOn (circulantGraph (4 * k + 1) Sbar) W)
    (c₁ : ProperEdgeColoring (apexGraph (circulantGraph (4 * k + 1) S) M₁.M W) (2 * k))
    (c₂ : ProperEdgeColoring (apexGraph (circulantGraph (4 * k + 1) Sbar) M₂.M W) (2 * k)) :
    Nonempty (ProperEdgeColoring (extendedPetersen (4 * k + 1) S Sbar) (2 * k + 1)) := by
  classical
  let n := 4 * k + 1
  -- The maps w ↦ c₁ none (some w) and w ↦ c₂ none (some w) are injective on W, hence bijections W ≃ Fin (2k)
  have hinj1 : Function.Injective (fun w : W => c₁.color none (some w.1)) := by
    intro w1 w2 heq
    by_contra hne
    have hne' : (some w1.1 : Option (ZMod n)) ≠ some w2.1 := fun h => hne (Subtype.ext (Option.some.inj h))
    exact c₁.proper none (some w1.1) (some w2.1) w1.2 w2.2 hne' heq
  have hinj2 : Function.Injective (fun w : W => c₂.color none (some w.1)) := by
    intro w1 w2 heq
    by_contra hne
    have hne' : (some w1.1 : Option (ZMod n)) ≠ some w2.1 := fun h => hne (Subtype.ext (Option.some.inj h))
    exact c₂.proper none (some w1.1) (some w2.1) w1.2 w2.2 hne' heq
  have hcardW : Fintype.card W = Fintype.card (Fin (2 * k)) := by
    rw [Fintype.card_coe, hWcard, Fintype.card_fin]
  let e₁ : W ≃ Fin (2 * k) := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj1, hcardW⟩)
  let e₂ : W ≃ Fin (2 * k) := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj2, hcardW⟩)
  let π : Fin (2 * k) ≃ Fin (2 * k) := e₂.symm.trans e₁
  have hπ_match : ∀ w : W, π (c₂.color none (some w.1)) = c₁.color none (some w.1) := by
    intro w
    change e₁ (e₂.symm (e₂ w)) = e₁ w
    simp
  -- Define the (2k + 1)-edge-coloring of XP(2n, S)
  let lastC : Fin (2 * k + 1) := Fin.last (2 * k)
  let col : (ZMod n × Bool) → (ZMod n × Bool) → Fin (2 * k + 1) := fun u v =>
    match u.2, v.2 with
    | false, false =>
        if M₁.M.Adj u.1 v.1 then lastC
        else Fin.castSucc (c₁.color (some u.1) (some v.1))
    | true, true =>
        if M₂.M.Adj u.1 v.1 then lastC
        else Fin.castSucc (π (c₂.color (some u.1) (some v.1)))
    | false, true =>
        if u.1 ∈ W then Fin.castSucc (c₁.color none (some u.1)) else lastC
    | true, false =>
        if v.1 ∈ W then Fin.castSucc (c₁.color none (some v.1)) else lastC
  refine ⟨⟨col, ?_, ?_⟩⟩
  · -- Symmetry of col
    intro u v
    cases hu : u.2 <;> cases hv : v.2 <;> simp only [col, hu, hv]
    · simp only [SimpleGraph.adj_comm, c₁.symm]
    · simp only [SimpleGraph.adj_comm, c₂.symm]
  · -- Properness of col
    intro u v w huv huw hvw
    have hcast_ne_last : ∀ a : Fin (2 * k), Fin.castSucc a ≠ lastC := fun a => Fin.castSucc_ne_last a
    cases hu : u.2
    · -- u is on top layer (u.2 = false)
      cases hv : v.2 <;> cases hw : w.2
      · -- Both v and w on top layer
        have hGuv : (circulantGraph n S).Adj u.1 v.1 := by
          rcases huv with ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩
          · exact h
          · simp [hu] at h1
          · simp [hu, hv] at h2
        have hGuw : (circulantGraph n S).Adj u.1 w.1 := by
          rcases huw with ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩
          · exact h
          · simp [hu] at h1
          · simp [hu, hw] at h2
        have hvw1 : v.1 ≠ w.1 := fun h => hvw (Prod.ext h (hv.trans hw.symm))
        simp only [col, hu, hv, hw]
        by_cases hMuv : M₁.M.Adj u.1 v.1 <;> by_cases hMuw : M₁.M.Adj u.1 w.1
        · exact absurd (M₁.deg_le_one u.1 v.1 w.1 hMuv hMuw) hvw1
        · simp [hMuv, hMuw, Ne.symm (hcast_ne_last _)]
        · simp [hMuv, hMuw, hcast_ne_last]
        · simp only [hMuv, hMuw, ite_false]
          intro heq
          have heq' := Fin.castSucc_injective _ heq
          have hne_opt : (some v.1 : Option (ZMod n)) ≠ some w.1 := fun h => hvw1 (Option.some.inj h)
          exact c₁.proper (some u.1) (some v.1) (some w.1) ⟨hGuv, hMuv⟩ ⟨hGuw, hMuw⟩ hne_opt heq'
      · -- v on top, w on bottom (so w.1 = u.1, rung!)
        have hGuv : (circulantGraph n S).Adj u.1 v.1 := by
          rcases huv with ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩
          · exact h
          · simp [hu] at h1
          · simp [hu, hv] at h2
        simp only [col, hu, hv, hw]
        by_cases hMuv : M₁.M.Adj u.1 v.1
        · have huW : u.1 ∈ W := (M₁.inW u.1 v.1 hMuv).1
          simp [hMuv, huW, Ne.symm (hcast_ne_last _)]
        · by_cases huW : u.1 ∈ W
          · simp only [hMuv, huW, ite_false, ite_true]
            intro heq
            have heq' := Fin.castSucc_injective _ heq
            have h1 := c₁.proper (some u.1) (some v.1) none ⟨hGuv, hMuv⟩ huW (by simp)
            rw [c₁.symm (some u.1) none] at h1
            exact h1 heq'
          · simp [hMuv, huW, hcast_ne_last]
      · -- v on bottom (rung), w on top (symmetric to previous)
        have hGuw : (circulantGraph n S).Adj u.1 w.1 := by
          rcases huw with ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨_, h2⟩
          · exact h
          · simp [hu] at h1
          · simp [hu, hw] at h2
        simp only [col, hu, hv, hw]
        by_cases hMuw : M₁.M.Adj u.1 w.1
        · have huW : u.1 ∈ W := (M₁.inW u.1 w.1 hMuw).1
          simp [hMuw, huW, hcast_ne_last]
        · by_cases huW : u.1 ∈ W
          · simp only [hMuw, huW, ite_false, ite_true]
            intro heq
            have heq' := Fin.castSucc_injective _ heq
            have h1 := c₁.proper (some u.1) none (some w.1) huW ⟨hGuw, hMuw⟩ (by simp)
            rw [c₁.symm (some u.1) none] at h1
            exact h1 heq'
          · simp [hMuw, huW, Ne.symm (hcast_ne_last _)]
      · -- Both v and w on bottom -> impossible since u only has one rung (u.1 = v.1 and u.1 = w.1)
        have hv1 : u.1 = v.1 := by
          rcases huv with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩
          · simp [hv] at h2
          · simp [hu] at h1
          · exact h1
        have hw1 : u.1 = w.1 := by
          rcases huw with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩
          · simp [hw] at h2
          · simp [hu] at h1
          · exact h1
        exact absurd (Prod.ext (hv1.symm.trans hw1) (hv.trans hw.symm)) hvw
    · -- u is on bottom layer (u.2 = true)
      cases hv : v.2 <;> cases hw : w.2
      · -- Both v and w on top -> impossible (unique rung)
        have hv1 : u.1 = v.1 := by
          rcases huv with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
          · simp [hu] at h1
          · simp [hv] at h2
          · exact h1
        have hw1 : u.1 = w.1 := by
          rcases huw with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
          · simp [hu] at h1
          · simp [hw] at h2
          · exact h1
        exact absurd (Prod.ext (hv1.symm.trans hw1) (hv.trans hw.symm)) hvw
      · -- v on top (rung, so v.1 = u.1), w on bottom
        have hv1 : u.1 = v.1 := by
          rcases huv with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
          · simp [hu] at h1
          · simp [hv] at h2
          · exact h1
        have hGuw : (circulantGraph n Sbar).Adj u.1 w.1 := by
          rcases huw with ⟨h1, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h2⟩
          · simp [hu] at h1
          · exact h
          · simp [hu, hw] at h2
        simp only [col, hu, hv, hw, ← hv1]
        by_cases hMuw : M₂.M.Adj u.1 w.1
        · have huW : u.1 ∈ W := (M₂.inW u.1 w.1 hMuw).1
          simp [hMuw, huW, hcast_ne_last]
        · by_cases huW : u.1 ∈ W
          · simp only [hMuw, huW, ite_false, ite_true]
            intro heq
            have heq' := Fin.castSucc_injective _ heq
            rw [← hπ_match ⟨u.1, huW⟩] at heq'
            have heq'' := π.injective heq'
            have h1 := c₂.proper (some u.1) none (some w.1) huW ⟨hGuw, hMuw⟩ (by simp)
            rw [c₂.symm (some u.1) none] at h1
            exact h1 heq''
          · simp [hMuw, huW, Ne.symm (hcast_ne_last _)]
      · -- v on bottom, w on top (rung, so w.1 = u.1)
        have hw1 : u.1 = w.1 := by
          rcases huw with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩
          · simp [hu] at h1
          · simp [hw] at h2
          · exact h1
        have hGuv : (circulantGraph n Sbar).Adj u.1 v.1 := by
          rcases huv with ⟨h1, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h2⟩
          · simp [hu] at h1
          · exact h
          · simp [hu, hv] at h2
        simp only [col, hu, hv, hw, ← hw1]
        by_cases hMuv : M₂.M.Adj u.1 v.1
        · have huW : u.1 ∈ W := (M₂.inW u.1 v.1 hMuv).1
          simp [hMuv, huW, Ne.symm (hcast_ne_last _)]
        · by_cases huW : u.1 ∈ W
          · simp only [hMuv, huW, ite_false, ite_true]
            intro heq
            have heq' := Fin.castSucc_injective _ heq
            rw [← hπ_match ⟨u.1, huW⟩] at heq'
            have heq'' := π.injective heq'
            have h1 := c₂.proper (some u.1) (some v.1) none ⟨hGuv, hMuv⟩ huW (by simp)
            rw [c₂.symm (some u.1) none] at h1
            exact h1 heq''
          · simp [hMuv, huW, hcast_ne_last]
      · -- Both v and w on bottom
        have hGuv : (circulantGraph n Sbar).Adj u.1 v.1 := by
          rcases huv with ⟨h1, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h2⟩
          · simp [hu] at h1
          · exact h
          · simp [hu, hv] at h2
        have hGuw : (circulantGraph n Sbar).Adj u.1 w.1 := by
          rcases huw with ⟨h1, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h2⟩
          · simp [hu] at h1
          · exact h
          · simp [hu, hw] at h2
        have hvw1 : v.1 ≠ w.1 := fun h => hvw (Prod.ext h (hv.trans hw.symm))
        simp only [col, hu, hv, hw]
        by_cases hMuv : M₂.M.Adj u.1 v.1 <;> by_cases hMuw : M₂.M.Adj u.1 w.1
        · exact absurd (M₂.deg_le_one u.1 v.1 w.1 hMuv hMuw) hvw1
        · simp [hMuv, hMuw, Ne.symm (hcast_ne_last _)]
        · simp [hMuv, hMuw, hcast_ne_last]
        · simp only [hMuv, hMuw, ite_false]
          intro heq
          have heq' := π.injective (Fin.castSucc_injective _ heq)
          have hne_opt : (some v.1 : Option (ZMod n)) ≠ some w.1 := fun h => hvw1 (Option.some.inj h)
          exact c₂.proper (some u.1) (some v.1) (some w.1) ⟨hGuv, hMuv⟩ ⟨hGuw, hMuw⟩ hne_opt heq'

end HorakRosa

end ARXM30134

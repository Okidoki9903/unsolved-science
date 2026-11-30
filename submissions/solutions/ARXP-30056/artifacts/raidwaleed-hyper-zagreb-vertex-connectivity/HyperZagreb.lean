import Mathlib

/-!
# ARXP-30056: the hyper-Zagreb index of graphs with a given vertex connectivity

Lean 4 formalization of Theorem 2.5 (with Lemma 2.1 and Theorem 2.2) of
K. C. Das and J. Bera, *Resolving Open Problems on the Hyper-Zagreb Index and its Chemical
Applications*, arXiv:2605.00044v1 (2026). The results are theirs; this file only checks them.

* `hyperZagreb G` is `HM(G) = ∑_{uv ∈ E(G)} (d_u + d_v)^2`.
* `IsKVertexConnected G k`: `G` has more than `k` vertices and deleting any set of fewer than `k`
  vertices leaves a connected graph. `HasVertexConnectivity G k` (that is, `κ(G) = k`): `G` is
  `k`-connected but not `(k + 1)`-connected; by `hasVertexConnectivity_iff_isGreatest` this says
  that `k` is the largest such number. Complete graphs get `κ(K_n) = n - 1`
  (`hasVertexConnectivity_top`).
* `IsExtremalConn G k`: `G` is a copy of `(K_1 ∪ K_{n-k-1}) ∨ K_k` on its own vertex set.
* `theorem_2_5`: if `G` has order `n` and vertex connectivity `k`, then
  `HM(G) ≤ 4 C(k,2) (n-1)^2 + 4 C(n-k-1,2) (n-2)^2 + k (n-k-1) (2n-3)^2 + k (n+k-1)^2`,
  with equality iff `G ≅ (K_1 ∪ K_{n-k-1}) ∨ K_k`. `theorem_2_5_sharp`: those graphs have vertex
  connectivity `k`, so the bound is attained for every `n ≥ 1` and `0 ≤ k ≤ n - 1`.
* `lemma_2_1` (with `lemma_2_1_i`, `lemma_2_1_ii`): `HM` strictly increases when edges are added.
* `theorem_2_2`, `theorem_2_2_sharp`: the analogous result for the independence number.
-/

namespace ARXP30056

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight `(d_u + d_v)^2` of the unordered pair `uv`. -/
def edgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => (G.degree u + G.degree v) ^ 2, fun u v => by dsimp only; ring⟩

/-- The hyper-Zagreb index `HM(G) = ∑_{uv ∈ E(G)} (d_u + d_v)^2`. -/
def hyperZagreb (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset, edgeWeight G e

/-! ### The edge sum as a sum over ordered pairs -/

theorem two_mul_hyperZagreb (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * hyperZagreb G =
      ∑ u, ∑ v, if G.Adj u v then (G.degree u + G.degree v) ^ 2 else 0 := by
  have hmaps : ∀ d ∈ (univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
    fun d _ => G.mem_edgeFinset.2 d.edge_mem
  have h1 : ∑ d : G.Dart, edgeWeight G d.edge = 2 * hyperZagreb G := by
    rw [hyperZagreb, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e he => ?_
    have hc : ∀ d ∈ ({d : G.Dart | d.edge = e} : Finset G.Dart),
        edgeWeight G d.edge = edgeWeight G e := fun d hd => by
      rw [(Finset.mem_filter.1 hd).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
      G.dart_edge_fiber_card e (G.mem_edgeFinset.1 he)]
  have h2 : ∑ d : G.Dart, edgeWeight G d.edge =
      ∑ u, ∑ v, if G.Adj u v then (G.degree u + G.degree v) ^ 2 else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij' (fun d _ => (d.fst, d.snd))
      (fun p hp => ⟨p, (Finset.mem_filter.1 hp).2⟩) ?_ ?_ ?_ ?_ ?_
    · intro d _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d.adj⟩
    · intro p _
      exact Finset.mem_univ _
    · intro d _
      rfl
    · intro p _
      rfl
    · intro d _
      rfl
  rw [← h1, h2]

/-! ### Lemma 2.1: `HM` strictly increases along proper spanning subgraphs -/

theorem hyperZagreb_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) : hyperZagreb G ≤ hyperZagreb H := by
  have h : 2 * hyperZagreb G ≤ 2 * hyperZagreb H := by
    rw [two_mul_hyperZagreb, two_mul_hyperZagreb]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases huv : G.Adj u v
    · rw [if_pos huv, if_pos (hGH huv)]
      exact Nat.pow_le_pow_left (Nat.add_le_add (SimpleGraph.degree_le_of_le hGH)
        (SimpleGraph.degree_le_of_le hGH)) 2
    · rw [if_neg huv]
      exact Nat.zero_le _
  omega

/-- Lemma 2.1, general form: if `G` is a spanning subgraph of `H` and `G ≠ H`, then
`HM(G) < HM(H)`. -/
theorem lemma_2_1 {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (hne : G ≠ H) : hyperZagreb G < hyperZagreb H := by
  obtain ⟨a, b, hab, hnab⟩ : ∃ a b, H.Adj a b ∧ ¬ G.Adj a b := by
    by_contra hcon
    apply hne
    apply le_antisymm hGH
    intro u v h
    by_contra hg
    exact hcon ⟨u, v, h, hg⟩
  have hle : ∀ u v, (if G.Adj u v then (G.degree u + G.degree v) ^ 2 else 0) ≤
      (if H.Adj u v then (H.degree u + H.degree v) ^ 2 else 0) := by
    intro u v
    by_cases huv : G.Adj u v
    · rw [if_pos huv, if_pos (hGH huv)]
      exact Nat.pow_le_pow_left (Nat.add_le_add (SimpleGraph.degree_le_of_le hGH)
        (SimpleGraph.degree_le_of_le hGH)) 2
    · rw [if_neg huv]
      exact Nat.zero_le _
  have hpos : 0 < H.degree a := by
    have hb : b ∈ H.neighborFinset a := by simpa [SimpleGraph.mem_neighborFinset] using hab
    exact Finset.card_pos.2 ⟨b, hb⟩
  have h : 2 * hyperZagreb G < 2 * hyperZagreb H := by
    rw [two_mul_hyperZagreb, two_mul_hyperZagreb]
    refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => hle u v)
      ⟨a, Finset.mem_univ _, ?_⟩
    refine Finset.sum_lt_sum (fun v _ => hle a v) ⟨b, Finset.mem_univ _, ?_⟩
    rw [if_neg hnab, if_pos hab]
    positivity
  omega

/-- Lemma 2.1 (i): deleting an edge strictly decreases `HM`. -/
theorem lemma_2_1_i (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (he : e ∈ G.edgeSet)
    [DecidableRel (G.deleteEdges {e}).Adj] :
    hyperZagreb (G.deleteEdges {e}) < hyperZagreb G := by
  refine lemma_2_1 (G.deleteEdges_le {e}) fun h => ?_
  have he' : e ∈ (G.deleteEdges {e}).edgeSet := by rw [h]; exact he
  rw [SimpleGraph.edgeSet_deleteEdges] at he'
  exact he'.2 rfl

/-- Lemma 2.1 (ii): adding an edge strictly increases `HM`. -/
theorem lemma_2_1_ii (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : u ≠ v)
    (hn : ¬ G.Adj u v) [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    hyperZagreb G < hyperZagreb (G ⊔ SimpleGraph.edge u v) := by
  refine lemma_2_1 le_sup_left fun h => hn ?_
  have h' : (G ⊔ SimpleGraph.edge u v).Adj u v := by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
  rw [← h] at h'
  exact h'

theorem hyperZagreb_eq_of_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G = H) : hyperZagreb G = hyperZagreb H :=
  le_antisymm (hyperZagreb_mono h.le) (hyperZagreb_mono h.ge)

/-! ## Theorem 2.5: vertex connectivity -/

/-! ### Vertex connectivity -/

/-- `G` is `k`-connected: it has more than `k` vertices, and deleting any set of fewer than `k`
vertices leaves a connected graph. -/
def IsKVertexConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected

/-- `G` has vertex connectivity `k` (`κ(G) = k`): `G` is `k`-connected but not
`(k + 1)`-connected. -/
def HasVertexConnectivity (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsKVertexConnected G k ∧ ¬ IsKVertexConnected G (k + 1)

omit [DecidableEq V] in
theorem IsKVertexConnected.mono {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (h : IsKVertexConnected G k) : IsKVertexConnected G j :=
  ⟨lt_of_le_of_lt hjk h.1, fun X hX => h.2 X (lt_of_lt_of_le hX hjk)⟩

omit [DecidableEq V] in
/-- `HasVertexConnectivity G k` says exactly that `k` is the largest `j` for which `G` is
`j`-connected, i.e. `κ(G) = k`. -/
theorem hasVertexConnectivity_iff_isGreatest (G : SimpleGraph V) (k : ℕ) :
    HasVertexConnectivity G k ↔ IsGreatest {j | IsKVertexConnected G j} k := by
  constructor
  · rintro ⟨hk, hk1⟩
    refine ⟨hk, fun j hj => ?_⟩
    by_contra hlt
    exact hk1 (IsKVertexConnected.mono (by omega) hj)
  · rintro ⟨hk, hmax⟩
    refine ⟨hk, fun h => ?_⟩
    have := hmax h
    omega

/-- `G` is a copy of `(K_1 ∪ K_{n-k-1}) ∨ K_k` on its vertex set: for some vertex `w` and some set
`S` of `k` vertices with `w ∉ S`, the vertex `w` is adjacent exactly to the vertices of `S`, and
any two distinct vertices other than `w` are adjacent. -/
def IsExtremalConn (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w : V, ∃ S : Finset V, S.card = k ∧ w ∉ S ∧
    ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x = w → y ∈ S) ∧ (y = w → x ∈ S)

/-! ### The graph `(K_A ∪ K_B) ∨ K_S` -/

/-- For disjoint `A` and `B`, `joinGraph A B` is `(K_A ∪ K_B) ∨ K_S` with `S` the remaining
vertices: two distinct vertices are adjacent unless one lies in `A` and the other in `B`. -/
def joinGraph (A B : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ¬ (x ∈ A ∧ y ∈ B) ∧ ¬ (x ∈ B ∧ y ∈ A)

omit [Fintype V] [DecidableEq V] in
theorem joinGraph_adj (A B : Finset V) (x y : V) :
    (joinGraph A B).Adj x y ↔ x ≠ y ∧ ¬ (x ∈ A ∧ y ∈ B) ∧ ¬ (x ∈ B ∧ y ∈ A) := by
  rw [joinGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, fun hb => h'.2 ⟨hb.2, hb.1⟩, fun hb => h'.1 ⟨hb.2, hb.1⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

instance (A B : Finset V) : DecidableRel (joinGraph A B).Adj := fun x y =>
  decidable_of_iff _ (joinGraph_adj A B x y).symm

omit [Fintype V] [DecidableEq V] in
theorem joinGraph_comm (A B : Finset V) : joinGraph A B = joinGraph B A := by
  ext x y
  rw [joinGraph_adj, joinGraph_adj]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩

theorem neighborFinset_joinGraph_of_not_mem (A B : Finset V) {x : V} (hxA : x ∉ A)
    (hxB : x ∉ B) : (joinGraph A B).neighborFinset x = univ.erase x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, joinGraph_adj, Finset.mem_erase]
  constructor
  · rintro ⟨h, -, -⟩
    exact ⟨Ne.symm h, Finset.mem_univ y⟩
  · rintro ⟨h, -⟩
    exact ⟨Ne.symm h, fun h' => hxA h'.1, fun h' => hxB h'.1⟩

theorem neighborFinset_joinGraph_of_mem_left (A B : Finset V) (hAB : Disjoint A B) {x : V}
    (hx : x ∈ A) : (joinGraph A B).neighborFinset x = Bᶜ.erase x := by
  have hxB : x ∉ B := Finset.disjoint_left.1 hAB hx
  ext y
  rw [SimpleGraph.mem_neighborFinset, joinGraph_adj, Finset.mem_erase, Finset.mem_compl]
  constructor
  · rintro ⟨h, h1, -⟩
    exact ⟨Ne.symm h, fun hy => h1 ⟨hx, hy⟩⟩
  · rintro ⟨h, hy⟩
    exact ⟨Ne.symm h, fun h' => hy h'.2, fun h' => hxB h'.1⟩

theorem neighborFinset_joinGraph_of_mem_right (A B : Finset V) (hAB : Disjoint A B) {x : V}
    (hx : x ∈ B) : (joinGraph A B).neighborFinset x = Aᶜ.erase x := by
  have hxA : x ∉ A := Finset.disjoint_right.1 hAB hx
  ext y
  rw [SimpleGraph.mem_neighborFinset, joinGraph_adj, Finset.mem_erase, Finset.mem_compl]
  constructor
  · rintro ⟨h, -, h2⟩
    exact ⟨Ne.symm h, fun hy => h2 ⟨hx, hy⟩⟩
  · rintro ⟨h, hy⟩
    exact ⟨Ne.symm h, fun h' => hxA h'.1, fun h' => hy h'.2⟩

theorem degree_joinGraph_of_not_mem (A B : Finset V) {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    ((joinGraph A B).degree x : ℤ) = Fintype.card V - 1 := by
  have h := Finset.card_erase_add_one (Finset.mem_univ x)
  rw [Finset.card_univ] at h
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_joinGraph_of_not_mem A B hxA hxB]
  omega

theorem degree_joinGraph_of_mem_left (A B : Finset V) (hAB : Disjoint A B) {x : V}
    (hx : x ∈ A) : ((joinGraph A B).degree x : ℤ) = Fintype.card V - B.card - 1 := by
  have hxB : x ∉ B := Finset.disjoint_left.1 hAB hx
  have h1 := Finset.card_erase_add_one (Finset.mem_compl.2 hxB)
  have h2 := Finset.card_add_card_compl B
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_joinGraph_of_mem_left A B hAB hx]
  omega

theorem degree_joinGraph_of_mem_right (A B : Finset V) (hAB : Disjoint A B) {x : V}
    (hx : x ∈ B) : ((joinGraph A B).degree x : ℤ) = Fintype.card V - A.card - 1 := by
  have hxA : x ∉ A := Finset.disjoint_right.1 hAB hx
  have h1 := Finset.card_erase_add_one (Finset.mem_compl.2 hxA)
  have h2 := Finset.card_add_card_compl A
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_joinGraph_of_mem_right A B hAB hx]
  omega

/-- The sum of a function that is constant on each of `A`, `B` and `(A ∪ B)ᶜ`. -/
theorem sum_three (A B : Finset V) (hAB : Disjoint A B) (f : V → ℤ) (pA pB pS : ℤ)
    (hA : ∀ y ∈ A, f y = pA) (hB : ∀ y ∈ B, f y = pB) (hS : ∀ y, y ∉ A → y ∉ B → f y = pS) :
    ∑ y, f y = A.card * pA + B.card * pB + ((Fintype.card V : ℤ) - A.card - B.card) * pS := by
  have hS' : ∀ y ∈ (A ∪ B)ᶜ, f y = pS := by
    intro y hy
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hy
    exact hS y hy.1 hy.2
  have hc := Finset.card_add_card_compl (A ∪ B)
  rw [Finset.card_union_eq_card_add_card.2 hAB] at hc
  rw [← Finset.sum_add_sum_compl (A ∪ B), Finset.sum_union hAB, Finset.sum_congr rfl hA,
    Finset.sum_congr rfl hB, Finset.sum_congr rfl hS', Finset.sum_const, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have hc' : (((A ∪ B)ᶜ).card : ℤ) = Fintype.card V - A.card - B.card := by omega
  rw [hc']

/-- `Phi n a b` is twice the hyper-Zagreb index of `(K_a ∪ K_b) ∨ K_{n-a-b}`
(see `hyperZagreb_joinGraph`). -/
def Phi (n a b : ℤ) : ℤ :=
  (n - a - b) * ((n - a - b - 1) * (2 * (n - 1)) ^ 2 + a * ((n - 1) + (n - b - 1)) ^ 2 +
      b * ((n - 1) + (n - a - 1)) ^ 2) +
    a * ((n - a - b) * ((n - b - 1) + (n - 1)) ^ 2 + (a - 1) * (2 * (n - b - 1)) ^ 2) +
    b * ((n - a - b) * ((n - a - 1) + (n - 1)) ^ 2 + (b - 1) * (2 * (n - a - 1)) ^ 2)

theorem hyperZagreb_joinGraph (A B : Finset V) (hAB : Disjoint A B) :
    2 * (hyperZagreb (joinGraph A B) : ℤ) = Phi (Fintype.card V) A.card B.card := by
  have dS : ∀ x, x ∉ A → x ∉ B → ((joinGraph A B).degree x : ℤ) = Fintype.card V - 1 :=
    fun x hxA hxB => degree_joinGraph_of_not_mem A B hxA hxB
  have dA : ∀ x ∈ A, ((joinGraph A B).degree x : ℤ) = Fintype.card V - B.card - 1 :=
    fun x hx => degree_joinGraph_of_mem_left A B hAB hx
  have dB : ∀ x ∈ B, ((joinGraph A B).degree x : ℤ) = Fintype.card V - A.card - 1 :=
    fun x hx => degree_joinGraph_of_mem_right A B hAB hx
  have hfull : ∀ c : ℤ, ∑ y, (c + ((joinGraph A B).degree y : ℤ)) ^ 2 =
      A.card * (c + (Fintype.card V - B.card - 1)) ^ 2 +
        B.card * (c + (Fintype.card V - A.card - 1)) ^ 2 +
        ((Fintype.card V : ℤ) - A.card - B.card) * (c + (Fintype.card V - 1)) ^ 2 := by
    intro c
    apply sum_three A B hAB
    · intro y hy
      rw [dA y hy]
    · intro y hy
      rw [dB y hy]
    · intro y hyA hyB
      rw [dS y hyA hyB]
  have hsumA : ∀ c : ℤ, ∑ y ∈ A, (c + ((joinGraph A B).degree y : ℤ)) ^ 2 =
      A.card * (c + (Fintype.card V - B.card - 1)) ^ 2 := by
    intro c
    have h : ∀ y ∈ A, (c + ((joinGraph A B).degree y : ℤ)) ^ 2 =
        (c + (Fintype.card V - B.card - 1)) ^ 2 := fun y hy => by rw [dA y hy]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hsumB : ∀ c : ℤ, ∑ y ∈ B, (c + ((joinGraph A B).degree y : ℤ)) ^ 2 =
      B.card * (c + (Fintype.card V - A.card - 1)) ^ 2 := by
    intro c
    have h : ∀ y ∈ B, (c + ((joinGraph A B).degree y : ℤ)) ^ 2 =
        (c + (Fintype.card V - A.card - 1)) ^ 2 := fun y hy => by rw [dB y hy]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hIS : ∀ x, x ∉ A → x ∉ B → (∑ y, if (joinGraph A B).Adj x y then
      (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2 else 0) =
      ((Fintype.card V : ℤ) - A.card - B.card - 1) * (2 * ((Fintype.card V : ℤ) - 1)) ^ 2 +
        A.card * (((Fintype.card V : ℤ) - 1) + (Fintype.card V - B.card - 1)) ^ 2 +
        B.card * (((Fintype.card V : ℤ) - 1) + (Fintype.card V - A.card - 1)) ^ 2 := by
    intro x hxA hxB
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      neighborFinset_joinGraph_of_not_mem A B hxA hxB]
    have e1 := Finset.add_sum_erase (univ : Finset V)
      (fun y => (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2)
      (Finset.mem_univ x)
    rw [dS x hxA hxB] at e1 ⊢
    rw [hfull] at e1
    linear_combination e1
  have hIA : ∀ x ∈ A, (∑ y, if (joinGraph A B).Adj x y then
      (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2 else 0) =
      ((Fintype.card V : ℤ) - A.card - B.card) *
          (((Fintype.card V : ℤ) - B.card - 1) + (Fintype.card V - 1)) ^ 2 +
        ((A.card : ℤ) - 1) * (2 * ((Fintype.card V : ℤ) - B.card - 1)) ^ 2 := by
    intro x hx
    have hxB : x ∉ B := Finset.disjoint_left.1 hAB hx
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      neighborFinset_joinGraph_of_mem_left A B hAB hx]
    have e1 := Finset.add_sum_erase Bᶜ
      (fun y => (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2)
      (Finset.mem_compl.2 hxB)
    have e2 := Finset.sum_add_sum_compl B
      (fun y => (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2)
    rw [dA x hx] at e1 e2 ⊢
    rw [hfull, hsumB] at e2
    linear_combination e1 + e2
  have hIB : ∀ x ∈ B, (∑ y, if (joinGraph A B).Adj x y then
      (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2 else 0) =
      ((Fintype.card V : ℤ) - A.card - B.card) *
          (((Fintype.card V : ℤ) - A.card - 1) + (Fintype.card V - 1)) ^ 2 +
        ((B.card : ℤ) - 1) * (2 * ((Fintype.card V : ℤ) - A.card - 1)) ^ 2 := by
    intro x hx
    have hxA : x ∉ A := Finset.disjoint_right.1 hAB hx
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      neighborFinset_joinGraph_of_mem_right A B hAB hx]
    have e1 := Finset.add_sum_erase Aᶜ
      (fun y => (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2)
      (Finset.mem_compl.2 hxA)
    have e2 := Finset.sum_add_sum_compl A
      (fun y => (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2)
    rw [dB x hx] at e1 e2 ⊢
    rw [hfull, hsumA] at e2
    linear_combination e1 + e2
  have h2 : 2 * (hyperZagreb (joinGraph A B) : ℤ) = ∑ x, ∑ y, if (joinGraph A B).Adj x y then
      (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2 else 0 := by
    exact_mod_cast two_mul_hyperZagreb (joinGraph A B)
  rw [h2, sum_three A B hAB (fun x => ∑ y, if (joinGraph A B).Adj x y then
      (((joinGraph A B).degree x : ℤ) + (joinGraph A B).degree y) ^ 2 else 0) _ _ _ hIA hIB hIS]
  unfold Phi
  ring

/-! ### Maximizing over the sizes of the two sides of the cut -/

theorem Phi_identity (n a b : ℤ) :
    Phi n 1 (a + b - 1) - Phi n a b = 2 * (a - 1) * (b - 1) *
      (2 * (a - 1) ^ 2 + 2 * (b - 1) ^ 2 + 12 * (n - a - b) ^ 2 +
        19 * (n - a - b) * (a + b - 2) + 14 * (n - a - b) + 6 * (a + b - 2) ^ 2 +
        6 * (a + b - 2)) := by
  unfold Phi
  ring

theorem Phi_le (n a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : a + b ≤ n) :
    Phi n a b ≤ Phi n 1 (a + b - 1) := by
  have hid := Phi_identity n a b
  have hx : 0 ≤ a - 1 := by omega
  have hy : 0 ≤ b - 1 := by omega
  have hk' : 0 ≤ n - a - b := by omega
  have hP : 0 ≤ 2 * (a - 1) ^ 2 + 2 * (b - 1) ^ 2 + 12 * (n - a - b) ^ 2 +
      19 * (n - a - b) * (a + b - 2) + 14 * (n - a - b) + 6 * (a + b - 2) ^ 2 +
      6 * (a + b - 2) := by
    have h1 : 0 ≤ (n - a - b) * (a + b - 2) := mul_nonneg hk' (by omega)
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (n - a - b),
      sq_nonneg (a + b - 2)]
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 2) hx) hy) hP
  linarith

theorem Phi_eq (n a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : a + b ≤ n)
    (h : Phi n a b = Phi n 1 (a + b - 1)) : a = 1 ∨ b = 1 := by
  have hid := Phi_identity n a b
  by_contra hne
  obtain ⟨ha1, hb1⟩ := not_or.1 hne
  have hx : 0 < a - 1 := by omega
  have hy : 0 < b - 1 := by omega
  have hk' : 0 ≤ n - a - b := by omega
  have hP : 0 < 2 * (a - 1) ^ 2 + 2 * (b - 1) ^ 2 + 12 * (n - a - b) ^ 2 +
      19 * (n - a - b) * (a + b - 2) + 14 * (n - a - b) + 6 * (a + b - 2) ^ 2 +
      6 * (a + b - 2) := by
    have h1 : 0 ≤ (n - a - b) * (a + b - 2) := mul_nonneg hk' (by omega)
    nlinarith [sq_nonneg (b - 1), sq_nonneg (n - a - b), sq_nonneg (a + b - 2), mul_pos hx hx]
  have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℤ) < 2) hx) hy) hP
  linarith

theorem two_mul_choose_two (m : ℕ) : 2 * (m.choose 2 : ℤ) = m * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [h]
    push_cast
    linear_combination ih

/-- Twice the right-hand side of Theorem 2.5, as printed in the paper, is `Phi n 1 (n - k - 1)`. -/
theorem two_mul_bound (n k : ℕ) (hkn : k + 1 ≤ n) :
    2 * (4 * (k.choose 2 : ℤ) * ((n : ℤ) - 1) ^ 2 +
        4 * ((n - k - 1).choose 2 : ℤ) * ((n : ℤ) - 2) ^ 2 +
        k * ((n : ℤ) - k - 1) * (2 * (n : ℤ) - 3) ^ 2 + k * ((n : ℤ) + k - 1) ^ 2) =
      Phi n 1 ((n : ℤ) - k - 1) := by
  have h1 := two_mul_choose_two k
  have h2 := two_mul_choose_two (n - k - 1)
  have h3 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 := by omega
  rw [h3] at h2
  unfold Phi
  linear_combination (4 * ((n : ℤ) - 1) ^ 2) * h1 + (4 * ((n : ℤ) - 2) ^ 2) * h2

/-! ### A vertex cut of size `k` -/

/-- If `κ(G) = k`, then `G` is a spanning subgraph of `(K_A ∪ K_B) ∨ K_S` for some disjoint `A`, `B`
with `A` nonempty, `|S| = k` for `S = (A ∪ B)ᶜ`, and either `B` nonempty (a vertex cut `S`) or
`|A| = 1` (the case `k = n - 1`, where `(K_1 ∪ K_0) ∨ K_{n-1}` is the complete graph). -/
theorem exists_cut (G : SimpleGraph V) {k : ℕ} (hk : HasVertexConnectivity G k) :
    ∃ A B : Finset V, Disjoint A B ∧ 1 ≤ A.card ∧ ((A ∪ B)ᶜ).card = k ∧
      (1 ≤ B.card ∨ A.card = 1) ∧ G ≤ joinGraph A B := by
  classical
  obtain ⟨⟨hkn, hconn⟩, hnot⟩ := hk
  by_cases hsmall : Fintype.card V ≤ k + 1
  · obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    refine ⟨{w}, ∅, Finset.disjoint_empty_right _, by simp, ?_, Or.inr (Finset.card_singleton w),
      ?_⟩
    · rw [Finset.union_empty, Finset.card_compl, Finset.card_singleton]
      omega
    · intro x y hxy
      rw [joinGraph_adj]
      exact ⟨G.ne_of_adj hxy, fun h => by simp at h, fun h => by simp at h⟩
  · have hlt : k + 1 < Fintype.card V := by omega
    obtain ⟨X, hXcard, hXconn⟩ : ∃ X : Finset V, X.card < k + 1 ∧
        ¬ (G.induce ((X : Set V)ᶜ)).Connected := by
      by_contra hcon
      apply hnot
      refine ⟨hlt, fun X hX => ?_⟩
      by_contra hc
      exact hcon ⟨X, hX, hc⟩
    have hXk : X.card = k := by
      by_contra hne
      exact hXconn (hconn X (by omega))
    obtain ⟨u, v, huv⟩ : ∃ u v : ↥((X : Set V)ᶜ),
        ¬ (G.induce ((X : Set V)ᶜ)).Reachable u v := by
      by_contra hcon
      apply hXconn
      obtain ⟨z, hz⟩ : ∃ z, z ∉ X := by
        by_contra hz
        have hsub : (univ : Finset V) ⊆ X := fun z _ => by
          by_contra h
          exact hz ⟨z, h⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_univ] at this
        omega
      rw [SimpleGraph.connected_iff]
      exact ⟨fun a b => by
        by_contra h
        exact hcon ⟨a, b, h⟩, ⟨⟨z, hz⟩⟩⟩
    set A : Finset V := univ.filter fun z =>
      ∃ hz : z ∉ X, (G.induce ((X : Set V)ᶜ)).Reachable u ⟨z, hz⟩ with hA
    set B : Finset V := univ.filter fun z => z ∉ X ∧ z ∉ A with hB
    have hmemA : ∀ z, z ∈ A ↔ ∃ hz : z ∉ X, (G.induce ((X : Set V)ᶜ)).Reachable u ⟨z, hz⟩ := by
      intro z
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmemB : ∀ z, z ∈ B ↔ z ∉ X ∧ z ∉ A := by
      intro z
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      exact ((hmemB z).1 hzB).2 hzA
    have hcompl : (A ∪ B)ᶜ = X := by
      ext z
      rw [Finset.mem_compl, Finset.mem_union, hmemB]
      constructor
      · intro h
        by_contra hzX
        by_cases hzA : z ∈ A
        · exact h (Or.inl hzA)
        · exact h (Or.inr ⟨hzX, hzA⟩)
      · intro hzX h
        rcases h with h | h
        · obtain ⟨hz, -⟩ := (hmemA z).1 h
          exact hz hzX
        · exact h.1 hzX
    have huA : u.1 ∈ A := (hmemA u.1).2 ⟨u.2, SimpleGraph.Reachable.refl _⟩
    have hvB : v.1 ∈ B := by
      rw [hmemB]
      refine ⟨v.2, fun hvA => ?_⟩
      obtain ⟨hz, hr⟩ := (hmemA v.1).1 hvA
      exact huv hr
    refine ⟨A, B, hdisj, Nat.succ_le_of_lt (Finset.card_pos.2 ⟨u.1, huA⟩), by rw [hcompl, hXk],
      Or.inl (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨v.1, hvB⟩)), ?_⟩
    intro x y hxy
    rw [joinGraph_adj]
    refine ⟨G.ne_of_adj hxy, ?_, ?_⟩
    · rintro ⟨hxA, hyB⟩
      obtain ⟨hx, hux⟩ := (hmemA x).1 hxA
      obtain ⟨hy, hyA⟩ := (hmemB y).1 hyB
      apply hyA
      rw [hmemA]
      exact ⟨hy, hux.trans (SimpleGraph.Adj.reachable
        (show (G.induce ((X : Set V)ᶜ)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))⟩
    · rintro ⟨hxB, hyA⟩
      obtain ⟨hy, huy⟩ := (hmemA y).1 hyA
      obtain ⟨hx, hxA⟩ := (hmemB x).1 hxB
      apply hxA
      rw [hmemA]
      exact ⟨hx, huy.trans (SimpleGraph.Adj.reachable
        (show (G.induce ((X : Set V)ᶜ)).Adj ⟨y, hy⟩ ⟨x, hx⟩ from hxy.symm))⟩

/-! ### The extremal graphs -/

theorem isExtremalConn_of_eq (G : SimpleGraph V) (w : V) (B : Finset V) (k : ℕ)
    (hk : (({w} ∪ B)ᶜ).card = k) (hG : G = joinGraph {w} B) : IsExtremalConn G k := by
  refine ⟨w, ({w} ∪ B)ᶜ, hk, ?_, ?_⟩
  · rw [Finset.mem_compl, not_not]
    exact Finset.mem_union_left B (Finset.mem_singleton_self w)
  · intro x y
    rw [hG, joinGraph_adj]
    simp only [Finset.mem_singleton, Finset.mem_compl, Finset.mem_union]
    constructor
    · rintro ⟨hxy, h1, h2⟩
      refine ⟨hxy, fun hx h => ?_, fun hy h => ?_⟩
      · rcases h with h | h
        · exact hxy (hx.trans h.symm)
        · exact h1 ⟨hx, h⟩
      · rcases h with h | h
        · exact hxy (h.trans hy.symm)
        · exact h2 ⟨h, hy⟩
    · rintro ⟨hxy, h1, h2⟩
      exact ⟨hxy, fun h => h1 h.1 (Or.inr h.2), fun h => h2 h.2 (Or.inr h.1)⟩

theorem two_mul_hyperZagreb_of_isExtremalConn (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : IsExtremalConn G k) :
    2 * (hyperZagreb G : ℤ) = Phi (Fintype.card V) 1 ((Fintype.card V : ℤ) - k - 1) := by
  obtain ⟨w, S, hS, hwS, hadj⟩ := h
  have hGJ : G = joinGraph {w} (insert w S)ᶜ := by
    ext x y
    rw [hadj, joinGraph_adj]
    simp only [Finset.mem_singleton, Finset.mem_compl, Finset.mem_insert]
    constructor
    · rintro ⟨hxy, h1, h2⟩
      exact ⟨hxy, fun h => h.2 (Or.inr (h1 h.1)), fun h => h.1 (Or.inr (h2 h.2))⟩
    · rintro ⟨hxy, h1, h2⟩
      refine ⟨hxy, fun hx => ?_, fun hy => ?_⟩
      · by_contra hyS
        exact h1 ⟨hx, fun h => h.elim (fun hyw => hxy (hx.trans hyw.symm)) hyS⟩
      · by_contra hxS
        exact h2 ⟨fun h => h.elim (fun hxw => hxy (hxw.trans hy.symm)) hxS, hy⟩
  have hdisj : Disjoint ({w} : Finset V) (insert w S)ᶜ := by
    rw [Finset.disjoint_singleton_left, Finset.mem_compl, not_not]
    exact Finset.mem_insert_self w S
  have hJ := hyperZagreb_joinGraph {w} (insert w S)ᶜ hdisj
  have hcard : (((insert w S)ᶜ).card : ℤ) = (Fintype.card V : ℤ) - k - 1 := by
    have h1 := Finset.card_add_card_compl (insert w S)
    rw [Finset.card_insert_of_notMem hwS, hS] at h1
    omega
  rw [hcard, Finset.card_singleton, Nat.cast_one] at hJ
  rw [← hJ, hyperZagreb_eq_of_eq hGJ]

/-! ### Theorem 2.5 -/

/-- **Theorem 2.5** (Das-Bera). Let `G` be a graph of order `n` with vertex connectivity `k`. Then
`HM(G) ≤ 4 C(k,2) (n-1)^2 + 4 C(n-k-1,2) (n-2)^2 + k (n-k-1) (2n-3)^2 + k (n+k-1)^2`,
with equality iff `G ≅ (K_1 ∪ K_{n-k-1}) ∨ K_k`. Here `κ(G) = k` forces `n ≥ 1` and
`0 ≤ k ≤ n - 1`, so `n - k - 1` is not truncated; `k = 0` covers disconnected graphs and
`k = n - 1` the complete graph. -/
theorem theorem_2_5 (G : SimpleGraph V) [DecidableRel G.Adj] (n k : ℕ)
    (hn : Fintype.card V = n) (hk : HasVertexConnectivity G k) :
    (hyperZagreb G : ℤ) ≤
        4 * (k.choose 2 : ℤ) * ((n : ℤ) - 1) ^ 2 +
          4 * ((n - k - 1).choose 2 : ℤ) * ((n : ℤ) - 2) ^ 2 +
          k * ((n : ℤ) - k - 1) * (2 * (n : ℤ) - 3) ^ 2 + k * ((n : ℤ) + k - 1) ^ 2 ∧
      ((hyperZagreb G : ℤ) =
          4 * (k.choose 2 : ℤ) * ((n : ℤ) - 1) ^ 2 +
            4 * ((n - k - 1).choose 2 : ℤ) * ((n : ℤ) - 2) ^ 2 +
            k * ((n : ℤ) - k - 1) * (2 * (n : ℤ) - 3) ^ 2 + k * ((n : ℤ) + k - 1) ^ 2 ↔
        IsExtremalConn G k) := by
  subst hn
  have hkn : k + 1 ≤ Fintype.card V := hk.1.1
  have hb := two_mul_bound (Fintype.card V) k hkn
  obtain ⟨A, B, hAB, hA1, hcompl, hB, hle⟩ := exists_cut G hk
  have hJ := hyperZagreb_joinGraph A B hAB
  have hmono : (hyperZagreb G : ℤ) ≤ hyperZagreb (joinGraph A B) := by
    exact_mod_cast hyperZagreb_mono hle
  have hcardAB : (A.card : ℤ) + B.card + k = Fintype.card V := by
    have h1 := Finset.card_add_card_compl (A ∪ B)
    rw [hcompl, Finset.card_union_eq_card_add_card.2 hAB] at h1
    omega
  have hsub : (Fintype.card V : ℤ) - k - 1 = (A.card : ℤ) + B.card - 1 := by omega
  have hPhi : Phi (Fintype.card V) A.card B.card ≤
        Phi (Fintype.card V) 1 ((Fintype.card V : ℤ) - k - 1) ∧
      (Phi (Fintype.card V) A.card B.card =
          Phi (Fintype.card V) 1 ((Fintype.card V : ℤ) - k - 1) →
        A.card = 1 ∨ B.card = 1) := by
    rw [hsub]
    rcases hB with hB1 | hA1'
    · have ha : (1 : ℤ) ≤ A.card := by exact_mod_cast hA1
      have hb1 : (1 : ℤ) ≤ B.card := by exact_mod_cast hB1
      have hle' : (A.card : ℤ) + B.card ≤ Fintype.card V := by omega
      refine ⟨Phi_le _ _ _ ha hb1 hle', fun h => ?_⟩
      rcases Phi_eq _ _ _ ha hb1 hle' h with h' | h'
      · exact Or.inl (by exact_mod_cast h')
      · exact Or.inr (by exact_mod_cast h')
    · have h1 : (A.card : ℤ) = 1 := by exact_mod_cast hA1'
      refine ⟨le_of_eq ?_, fun _ => Or.inl hA1'⟩
      rw [h1]
      congr 1
      ring
  refine ⟨by linarith [hPhi.1], fun heq => ?_, fun hext => ?_⟩
  · have hGJ : G = joinGraph A B := by
      by_contra hne
      have hlt : (hyperZagreb G : ℤ) < hyperZagreb (joinGraph A B) := by
        exact_mod_cast lemma_2_1 hle hne
      linarith [hPhi.1]
    have hHM : (hyperZagreb G : ℤ) = hyperZagreb (joinGraph A B) := by
      exact_mod_cast hyperZagreb_eq_of_eq hGJ
    rcases hPhi.2 (by linarith) with ha | hb1
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 ha
      exact isExtremalConn_of_eq G w B k hcompl hGJ
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hb1
      rw [joinGraph_comm] at hGJ
      rw [Finset.union_comm] at hcompl
      exact isExtremalConn_of_eq G w A k hcompl hGJ
  · have h2 := two_mul_hyperZagreb_of_isExtremalConn G k hext
    linarith

/-! ### Sharpness, and the convention `κ(K_n) = n - 1` -/

/-- The extremal graphs `(K_1 ∪ K_{n-k-1}) ∨ K_k` have vertex connectivity exactly `k`. -/
theorem hasVertexConnectivity_of_isExtremalConn (G : SimpleGraph V) (k : ℕ)
    (h : IsExtremalConn G k) : HasVertexConnectivity G k := by
  obtain ⟨w, S, hS, hwS, hadj⟩ := h
  have hcard : k + 1 ≤ Fintype.card V := by
    have := Finset.card_le_univ (insert w S)
    rw [Finset.card_insert_of_notMem hwS, hS] at this
    exact this
  refine ⟨⟨by omega, fun X hX => ?_⟩, fun h1 => ?_⟩
  · obtain ⟨s, hsS, hsX⟩ : ∃ s ∈ S, s ∉ X := by
      by_contra hcon
      have hsub : S ⊆ X := fun s hs => by
        by_contra hsX
        exact hcon ⟨s, hs, hsX⟩
      have := Finset.card_le_card hsub
      omega
    have hsw : s ≠ w := fun h => hwS (h ▸ hsS)
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨s, hsX⟩, fun z => ?_⟩
    by_cases hz : z.1 = s
    · have hzs : z = ⟨s, hsX⟩ := Subtype.ext hz
      subst hzs
      exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      show G.Adj s z.1
      rw [hadj]
      exact ⟨Ne.symm hz, fun h => absurd h hsw, fun _ => hsS⟩
  · obtain ⟨hlt, hconn⟩ := h1
    obtain ⟨z, hzS, hzw⟩ : ∃ z, z ∉ S ∧ z ≠ w := by
      by_contra hcon
      have hsub : (univ : Finset V) ⊆ insert w S := by
        intro z _
        rw [Finset.mem_insert]
        by_contra hz
        exact hcon ⟨z, fun h => hz (Or.inr h), fun h => hz (Or.inl h)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_insert_of_notMem hwS, hS] at this
      omega
    have hc := hconn S (by omega)
    have hiso : ∀ (a b : ↥((S : Set V)ᶜ)), (G.induce ((S : Set V)ᶜ)).Walk a b →
        a.1 = w → b.1 = w := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons u v t huv p ih =>
        intro hu
        exfalso
        have hG : G.Adj u.1 v.1 := huv
        rw [hu, hadj] at hG
        exact v.2 (hG.2.1 rfl)
    obtain ⟨p⟩ := hc.preconnected ⟨w, hwS⟩ ⟨z, hzS⟩
    exact hzw (hiso _ _ p rfl)

/-- Sharpness of Theorem 2.5: for every `0 ≤ k ≤ n - 1` the graph `(K_1 ∪ K_{n-k-1}) ∨ K_k`
has vertex connectivity `k` and attains the bound. -/
theorem theorem_2_5_sharp (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : IsExtremalConn G k) :
    HasVertexConnectivity G k ∧
      (hyperZagreb G : ℤ) =
        4 * (k.choose 2 : ℤ) * ((Fintype.card V : ℤ) - 1) ^ 2 +
          4 * ((Fintype.card V - k - 1).choose 2 : ℤ) * ((Fintype.card V : ℤ) - 2) ^ 2 +
          k * ((Fintype.card V : ℤ) - k - 1) * (2 * (Fintype.card V : ℤ) - 3) ^ 2 +
          k * ((Fintype.card V : ℤ) + k - 1) ^ 2 := by
  have hk := hasVertexConnectivity_of_isExtremalConn G k h
  exact ⟨hk, (theorem_2_5 G (Fintype.card V) k rfl hk).2.2 h⟩

/-- The complete-graph convention: `K_n` (`n ≥ 1`) has vertex connectivity `n - 1`. -/
theorem hasVertexConnectivity_top [Nonempty V] :
    HasVertexConnectivity (⊤ : SimpleGraph V) (Fintype.card V - 1) := by
  obtain ⟨w⟩ := ‹Nonempty V›
  apply hasVertexConnectivity_of_isExtremalConn
  refine ⟨w, univ.erase w, ?_, fun h => (Finset.mem_erase.1 h).1 rfl, fun x y => ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  · rw [SimpleGraph.top_adj]
    constructor
    · intro hxy
      exact ⟨hxy, fun hx => Finset.mem_erase.2 ⟨fun hyw => hxy (hx.trans hyw.symm),
        Finset.mem_univ y⟩, fun hy => Finset.mem_erase.2 ⟨fun hxw => hxy (hxw.trans hy.symm),
        Finset.mem_univ x⟩⟩
    · exact fun h => h.1

/-! ## Theorem 2.2: independence number -/

/-- The complete split graph with independent part `I`: an independent set `I` joined to every
other vertex, and a clique on the vertices outside `I`. -/
def splitGraph (I : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ¬ (u ∈ I ∧ v ∈ I)

omit [Fintype V] [DecidableEq V] in
theorem splitGraph_adj (I : Finset V) (u v : V) :
    (splitGraph I).Adj u v ↔ u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I) := by
  rw [splitGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, fun hb => ?_⟩
    rcases h' with h' | h'
    · exact h' hb
    · exact h' ⟨hb.2, hb.1⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

instance (I : Finset V) : DecidableRel (splitGraph I).Adj := fun u v =>
  decidable_of_iff _ (splitGraph_adj I u v).symm

/-! ### Degrees and `HM` of the complete split graph -/

theorem neighborFinset_splitGraph_of_mem (I : Finset V) {u : V} (hu : u ∈ I) :
    (splitGraph I).neighborFinset u = Iᶜ := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, splitGraph_adj, Finset.mem_compl]
  constructor
  · rintro ⟨-, h⟩ hv
    exact h ⟨hu, hv⟩
  · intro hv
    exact ⟨fun h => hv (h ▸ hu), fun h => hv h.2⟩

theorem neighborFinset_splitGraph_of_not_mem (I : Finset V) {u : V} (hu : u ∉ I) :
    (splitGraph I).neighborFinset u = univ.erase u := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, splitGraph_adj, Finset.mem_erase]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨Ne.symm h, Finset.mem_univ v⟩
  · rintro ⟨h, -⟩
    exact ⟨Ne.symm h, fun h' => hu h'.1⟩

theorem degree_splitGraph_of_mem (I : Finset V) {u : V} (hu : u ∈ I) :
    (splitGraph I).degree u + I.card = Fintype.card V := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_splitGraph_of_mem I hu,
    Finset.card_compl]
  exact Nat.sub_add_cancel (Finset.card_le_univ I)

theorem degree_splitGraph_of_not_mem (I : Finset V) {u : V} (hu : u ∉ I) :
    (splitGraph I).degree u + 1 = Fintype.card V := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_splitGraph_of_not_mem I hu,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨u⟩)

/-- `HM(SP(n, β)) = 2 (n-β)(n-β-1)(n-1)^2 + β (n-β)(2n-β-1)^2`, with `n = |V|`, `β = #I`. -/
theorem hyperZagreb_splitGraph (I : Finset V) :
    (hyperZagreb (splitGraph I) : ℤ) =
      2 * ((Fintype.card V : ℤ) - I.card) * ((Fintype.card V : ℤ) - I.card - 1) *
          ((Fintype.card V : ℤ) - 1) ^ 2 +
        I.card * ((Fintype.card V : ℤ) - I.card) *
          (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2 := by
  have hβn : I.card ≤ Fintype.card V := Finset.card_le_univ I
  have hdin : ∀ u ∈ I, ((splitGraph I).degree u : ℤ) = Fintype.card V - I.card := by
    intro u hu
    have := degree_splitGraph_of_mem I hu
    omega
  have hdout : ∀ u ∉ I, ((splitGraph I).degree u : ℤ) = Fintype.card V - 1 := by
    intro u hu
    have := degree_splitGraph_of_not_mem I hu
    omega
  have hinI : ∀ u ∈ I, (∑ v, if (splitGraph I).Adj u v then
      (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2 else 0) =
      ((Fintype.card V : ℤ) - I.card) * (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2 := by
    intro u hu
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      neighborFinset_splitGraph_of_mem I hu]
    have hc : ∀ v ∈ Iᶜ, (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2 =
        (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2 := by
      intro v hv
      rw [hdin u hu, hdout v (Finset.mem_compl.1 hv)]
      ring
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, nsmul_eq_mul,
      Nat.cast_sub hβn]
  have hinIc : ∀ u ∈ Iᶜ, (∑ v, if (splitGraph I).Adj u v then
      (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2 else 0) =
      (I.card : ℤ) * (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2 +
        ((Fintype.card V : ℤ) - I.card - 1) * (2 * (Fintype.card V : ℤ) - 2) ^ 2 := by
    intro u hu
    have hu' : u ∉ I := Finset.mem_compl.1 hu
    rw [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      neighborFinset_splitGraph_of_not_mem I hu']
    have hsplit := Finset.add_sum_erase (univ : Finset V)
      (fun v => (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2) (Finset.mem_univ u)
    rw [← Finset.sum_add_sum_compl I] at hsplit
    have hc1 : ∀ v ∈ I, (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2 =
        (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2 := by
      intro v hv
      rw [hdout u hu', hdin v hv]
      ring
    have hc2 : ∀ v ∈ Iᶜ, (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2 =
        (2 * (Fintype.card V : ℤ) - 2) ^ 2 := by
      intro v hv
      rw [hdout u hu', hdout v (Finset.mem_compl.1 hv)]
      ring
    rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2, Finset.sum_const, Finset.sum_const,
      Finset.card_compl, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hβn] at hsplit
    have hself : (((splitGraph I).degree u : ℤ) + (splitGraph I).degree u) ^ 2 =
        (2 * (Fintype.card V : ℤ) - 2) ^ 2 := by
      rw [hdout u hu']
      ring
    linear_combination hsplit - hself
  have h2 : 2 * (hyperZagreb (splitGraph I) : ℤ) = ∑ u, ∑ v, if (splitGraph I).Adj u v then
      (((splitGraph I).degree u : ℤ) + (splitGraph I).degree v) ^ 2 else 0 := by
    exact_mod_cast two_mul_hyperZagreb (splitGraph I)
  rw [← Finset.sum_add_sum_compl I, Finset.sum_congr rfl hinI, Finset.sum_congr rfl hinIc,
    Finset.sum_const, Finset.sum_const, Finset.card_compl, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hβn] at h2
  have h3 : 2 * (hyperZagreb (splitGraph I) : ℤ) =
      2 * (2 * ((Fintype.card V : ℤ) - I.card) * ((Fintype.card V : ℤ) - I.card - 1) *
          ((Fintype.card V : ℤ) - 1) ^ 2 +
        I.card * ((Fintype.card V : ℤ) - I.card) *
          (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2) := by
    rw [h2]
    ring
  exact mul_left_cancel₀ two_ne_zero h3

/-! ### Theorem 2.2 -/

/-- **Theorem 2.2** (Das-Bera). Let `G` be a graph of order `n` with independence number `β`.
Then `HM(G) ≤ 2 (n-β)(n-β-1)(n-1)^2 + β (n-β)(2n-β-1)^2`, with equality iff `G ≅ SP(n, β)`,
i.e. iff `G` is the complete split graph on its vertex set with an independent part of size `β`. -/
theorem theorem_2_2 (G : SimpleGraph V) [DecidableRel G.Adj] (n β : ℕ)
    (hn : Fintype.card V = n) (hβ : G.indepNum = β) :
    (hyperZagreb G : ℤ) ≤
        2 * ((n : ℤ) - β) * ((n : ℤ) - β - 1) * ((n : ℤ) - 1) ^ 2 +
          β * ((n : ℤ) - β) * (2 * (n : ℤ) - β - 1) ^ 2 ∧
      ((hyperZagreb G : ℤ) =
          2 * ((n : ℤ) - β) * ((n : ℤ) - β - 1) * ((n : ℤ) - 1) ^ 2 +
            β * ((n : ℤ) - β) * (2 * (n : ℤ) - β - 1) ^ 2 ↔
        ∃ I : Finset V, I.card = β ∧ G = splitGraph I) := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [hβ] at hI
  have hle : G ≤ splitGraph I := by
    intro u v h
    rw [splitGraph_adj]
    refine ⟨G.ne_of_adj h, fun huv => ?_⟩
    exact hI.isIndepSet (Finset.mem_coe.2 huv.1) (Finset.mem_coe.2 huv.2) (G.ne_of_adj h) h
  have hSP := hyperZagreb_splitGraph I
  rw [hn, hI.card_eq] at hSP
  have hmono : (hyperZagreb G : ℤ) ≤ hyperZagreb (splitGraph I) := by
    exact_mod_cast hyperZagreb_mono hle
  refine ⟨hmono.trans_eq hSP, ⟨fun heq => ⟨I, hI.card_eq, ?_⟩, ?_⟩⟩
  · by_contra hne
    have hlt : (hyperZagreb G : ℤ) < hyperZagreb (splitGraph I) := by
      exact_mod_cast lemma_2_1 hle hne
    rw [hSP, ← heq] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨J, hJ, hGJ⟩
    rw [hyperZagreb_eq_of_eq hGJ, hyperZagreb_splitGraph J, hn, hJ]

/-! ### Sharpness: the complete split graphs are in the class and attain the bound -/

theorem indepNum_splitGraph (I : Finset V) (hI : I.Nonempty) :
    (splitGraph I).indepNum = I.card := by
  apply le_antisymm
  · obtain ⟨J, hJ⟩ := (splitGraph I).exists_isNIndepSet_indepNum
    rw [← hJ.card_eq]
    by_cases hsub : J ⊆ I
    · exact Finset.card_le_card hsub
    · obtain ⟨w, hwJ, hwI⟩ := Finset.not_subset.1 hsub
      have hJw : J ⊆ {w} := by
        intro x hx
        rw [Finset.mem_singleton]
        by_contra hxw
        exact hJ.isIndepSet (Finset.mem_coe.2 hwJ) (Finset.mem_coe.2 hx) (Ne.symm hxw)
          ((splitGraph_adj I w x).2 ⟨Ne.symm hxw, fun h => hwI h.1⟩)
      calc J.card ≤ ({w} : Finset V).card := Finset.card_le_card hJw
        _ = 1 := Finset.card_singleton w
        _ ≤ I.card := Finset.card_pos.2 hI
  · apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro u hu v hv _ h
    exact ((splitGraph_adj I u v).1 h).2 ⟨hu, hv⟩

/-- Sharpness of Theorem 2.2: for `1 ≤ β ≤ n`, the complete split graph with independent part
`I` (`#I = β`) has independence number `β` and `HM` equal to the bound. -/
theorem theorem_2_2_sharp (I : Finset V) (hI : I.Nonempty) :
    (splitGraph I).indepNum = I.card ∧
      (hyperZagreb (splitGraph I) : ℤ) =
        2 * ((Fintype.card V : ℤ) - I.card) * ((Fintype.card V : ℤ) - I.card - 1) *
            ((Fintype.card V : ℤ) - 1) ^ 2 +
          I.card * ((Fintype.card V : ℤ) - I.card) *
            (2 * (Fintype.card V : ℤ) - I.card - 1) ^ 2 :=
  ⟨indepNum_splitGraph I hI, hyperZagreb_splitGraph I⟩

end ARXP30056

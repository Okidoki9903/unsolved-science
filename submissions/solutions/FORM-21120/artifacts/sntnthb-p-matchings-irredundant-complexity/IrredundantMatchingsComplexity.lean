/-
  FORM-21120 (Part 2): P-Matchings in Graphs (arXiv:1805.03334)
  Resolution of Open Question OP-5 (Computational Complexity) for the two
  remaining Section-4 P-matching classes of Fenstermacher-Ganguly-Hedetniemi-Laskar (2018):
    - Vertex-irredundant matching (Definition 4.1, β^v_IR):
      Exact polynomial-time Karp reduction from Maximum Independent Set to β^v_IR
      restricted to split graphs (O(n^2) vertices), via Bipartite Induced Matching.
    - Edge-irredundant matching (Definition 4.2, β^e_IR):
      Exact linear-size polynomial-time Karp reduction from Maximum Independent Set
      to β^e_IR (2n + 4m + 8 vertices).
    - Exact structural characterizations, hierarchy β^v_IR ≤ β^e_IR, and unbounded
      separation on complete graphs K_n (n ≥ 3).

  Pure Lean 4 (v4.36.0), Init-only (zero external imports), zero custom axioms.
-/

namespace IrredundantMatchings

/-! ## Section 1: Core Definitions -/

structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

def IsIndepSet {V : Type} (G : SimpleGraph V) (S : List V) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.adj u v

def IsClique {V : Type} (G : SimpleGraph V) (K : List V) : Prop :=
  K.Nodup ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.adj u v

def verts {V : Type} (M : List (V × V)) : List V :=
  M.flatMap (fun e => [e.1, e.2])

def IsMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2) ∧ (verts M).Nodup

def IsInducedMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    ¬ G.adj e₁.1 e₂.1 ∧ ¬ G.adj e₁.1 e₂.2 ∧ ¬ G.adj e₁.2 e₂.1 ∧ ¬ G.adj e₁.2 e₂.2

/-- Closed neighborhood membership: w ∈ N[u]. -/
def InClosedNbr {V : Type} (G : SimpleGraph V) (u w : V) : Prop :=
  w = u ∨ G.adj u w

/-- Section 4 (arXiv:1805.03334): w is an external private neighbor of u with respect to S
    iff u ∈ S, w ∉ S, w ∈ N[u], and w ∉ N[S - {u}]. -/
def IsExternalPrivateNeighbor {V : Type} (G : SimpleGraph V) (S : List V) (u w : V) : Prop :=
  u ∈ S ∧ w ∉ S ∧ InClosedNbr G u w ∧ ∀ x ∈ S, x ≠ u → ¬ InClosedNbr G x w

/-- Definition 4.1 (arXiv:1805.03334): A matching M is vertex-irredundant if for every
    e = uv ∈ M, either u or v has an external private neighbor (with respect to V(M)). -/
def IsVertexIrredMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧
  ∀ e ∈ M,
    (∃ w : V, IsExternalPrivateNeighbor G (verts M) e.1 w) ∨
    (∃ w : V, IsExternalPrivateNeighbor G (verts M) e.2 w)

/-- Equality of undirected edges represented as ordered pairs. -/
def SameUndirEdge {V : Type} (e₁ e₂ : V × V) : Prop :=
  (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) ∨ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1)

/-- Incidence of two edges (sharing at least one endpoint). -/
def Incident {V : Type} (e₁ e₂ : V × V) : Prop :=
  e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2

/-- Definition 4.2 (arXiv:1805.03334): A matching M is edge-irredundant if every e ∈ M
    has an edge e' ∉ M incident to e and no other edges of M. -/
def IsEdgeIrredMatching {V : Type} (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  IsMatching G M ∧
  ∀ e ∈ M, ∃ e' : V × V,
    G.adj e'.1 e'.2 ∧
    (∀ e₂ ∈ M, ¬ SameUndirEdge e' e₂) ∧
    Incident e' e ∧
    (∀ e₂ ∈ M, e₂ ≠ e → ¬ Incident e' e₂)

/-- A graph is a split graph if its vertex set can be partitioned into a clique and an
    independent set. -/
def IsSplitGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ P : V → Prop,
    (∀ u v, P u → P v → u ≠ v → G.adj u v) ∧
    (∀ u v, ¬ P u → ¬ P v → ¬ G.adj u v)

/-- Decision predicates for independence number, induced matching, and irredundant matchings. -/
def HasIndepSet {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ S : List V, IsIndepSet G S ∧ S.length = k

def HasInducedMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsInducedMatching G M ∧ M.length = k

def HasVertexIrredMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsVertexIrredMatching G M ∧ M.length = k

def HasEdgeIrredMatching {V : Type} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ M : List (V × V), IsEdgeIrredMatching G M ∧ M.length = k

/-! ## Section 2: List, Nodup, and Counting Helpers -/

theorem verts_nil {V : Type} : verts ([] : List (V × V)) = [] := rfl

theorem verts_cons {V : Type} (e : V × V) (M : List (V × V)) :
    verts (e :: M) = e.1 :: e.2 :: verts M := rfl

theorem verts_length {V : Type} (M : List (V × V)) :
    (verts M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e tl ih =>
    rw [verts_cons, List.length_cons, List.length_cons, List.length_cons, ih]
    omega

theorem mem_verts_iff {V : Type} {M : List (V × V)} {v : V} :
    v ∈ verts M ↔ ∃ e ∈ M, v = e.1 ∨ v = e.2 := by
  induction M with
  | nil => simp [verts]
  | cons e tl ih =>
    rw [verts_cons, List.mem_cons, List.mem_cons, ih]
    constructor
    · intro h
      rcases h with rfl | rfl | ⟨e', he', hv⟩
      · exact ⟨e, List.mem_cons_self, Or.inl rfl⟩
      · exact ⟨e, List.mem_cons_self, Or.inr rfl⟩
      · exact ⟨e', List.mem_cons_of_mem e he', hv⟩
    · rintro ⟨e', he', hv⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e', he', hv⟩)

theorem matching_nodup {V : Type} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsMatching G M) : M.Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons e tl ih =>
    have hnd := hM.2
    rw [verts_cons, List.nodup_cons, List.nodup_cons] at hnd
    have htl : IsMatching G tl :=
      ⟨fun e' he' => hM.1 e' (List.mem_cons_of_mem e he'), hnd.2.2⟩
    refine List.nodup_cons.mpr ⟨?_, ih htl⟩
    intro hmem
    have : e.1 ∈ verts tl := mem_verts_iff.mpr ⟨e, hmem, Or.inl rfl⟩
    exact hnd.1 (List.mem_cons_of_mem e.2 this)

theorem matching_endpoints_ne {V : Type} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsMatching G M) {e : V × V} (he : e ∈ M) : e.1 ≠ e.2 := by
  intro h
  have hadj := hM.1 e he
  rw [h] at hadj
  exact G.loopless e.2 hadj

theorem matching_disjoint_edges {V : Type} {G : SimpleGraph V} {M : List (V × V)}
    (hM : IsMatching G M) {e₁ e₂ : V × V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  induction M with
  | nil => cases he₁
  | cons e tl ih =>
    have hnd := hM.2
    rw [verts_cons, List.nodup_cons, List.nodup_cons] at hnd
    have htl : IsMatching G tl :=
      ⟨fun e' he' => hM.1 e' (List.mem_cons_of_mem e he'), hnd.2.2⟩
    rcases List.mem_cons.mp he₁ with rfl | he₁'
    · rcases List.mem_cons.mp he₂ with rfl | he₂'
      · exact absurd rfl hne
      · have h1 : e₁.1 ∉ verts tl := fun hm => hnd.1 (List.mem_cons_of_mem e₁.2 hm)
        have h2 : e₁.2 ∉ verts tl := hnd.2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact h1 (mem_verts_iff.mpr ⟨e₂, he₂', Or.inl h⟩)
        · intro h; exact h1 (mem_verts_iff.mpr ⟨e₂, he₂', Or.inr h⟩)
        · intro h; exact h2 (mem_verts_iff.mpr ⟨e₂, he₂', Or.inl h⟩)
        · intro h; exact h2 (mem_verts_iff.mpr ⟨e₂, he₂', Or.inr h⟩)
    · rcases List.mem_cons.mp he₂ with rfl | he₂'
      · have h1 : e₂.1 ∉ verts tl := fun hm => hnd.1 (List.mem_cons_of_mem e₂.2 hm)
        have h2 : e₂.2 ∉ verts tl := hnd.2.1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact h1 (mem_verts_iff.mpr ⟨e₁, he₁', Or.inl h.symm⟩)
        · intro h; exact h2 (mem_verts_iff.mpr ⟨e₁, he₁', Or.inl h.symm⟩)
        · intro h; exact h1 (mem_verts_iff.mpr ⟨e₁, he₁', Or.inr h.symm⟩)
        · intro h; exact h2 (mem_verts_iff.mpr ⟨e₁, he₁', Or.inr h.symm⟩)
      · exact ih htl he₁' he₂'

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; simp
  | cons a tl ih =>
    intro l₂ hnd hsub
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hnd_pair := List.nodup_cons.mp hnd
    have hnot : a ∉ tl := hnd_pair.1
    have hnd_tl : tl.Nodup := hnd_pair.2
    have hsub' : ∀ x ∈ tl, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l₂.erase a) hnd_tl hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    rw [List.length_cons]
    omega

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    have ⟨ha, htl⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases hp : p a
    · exact ih htl
    · refine List.nodup_cons.mpr ⟨?_, ih htl⟩
      intro hm
      exact ha (List.mem_filter.mp hm).1

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    have ⟨ha, htl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih htl (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    have heq : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hfx
    exact ha (heq ▸ hx)

theorem filter_length_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.filter_cons, List.filter_cons]
    cases p a <;> simp <;> omega

theorem nodup_length_eq_filter_mem {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    (l₂.filter (fun x => decide (x ∈ l₁))).length = l₁.length := by
  have h1 : (l₂.filter (fun x => decide (x ∈ l₁))).length ≤ l₁.length := by
    apply nodup_length_le_of_subset _ _ (nodup_filter _ hnd₂)
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have h2 : l₁.length ≤ (l₂.filter (fun x => decide (x ∈ l₁))).length := by
    apply nodup_length_le_of_subset _ _ hnd₁
    intro x hx
    exact List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩
  omega

theorem indep_set_take {V : Type} {G : SimpleGraph V} {S : List V}
    (hS : IsIndepSet G S) (k : Nat) (hk : k ≤ S.length) :
    HasIndepSet G k := by
  refine ⟨S.take k, ⟨?_, ?_⟩, ?_⟩
  · exact hS.1.sublist (List.take_sublist k S)
  · intro u hu v hv
    exact hS.2 u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv)
  · rw [List.length_take]
    omega

/-! ## Section 3: Structural Properties of Irredundant Matchings -/

/-- Theorem 1: Equivalent open-neighborhood characterization of external private neighbors
    with respect to V(M). -/
theorem ext_private_nbr_iff {V : Type} (G : SimpleGraph V) (S : List V) (u w : V) :
    IsExternalPrivateNeighbor G S u w ↔
    (u ∈ S ∧ w ∉ S ∧ G.adj u w ∧ ∀ x ∈ S, x ≠ u → ¬ G.adj x w) := by
  constructor
  · rintro ⟨hu, hw, hcl, hpriv⟩
    refine ⟨hu, hw, ?_, ?_⟩
    · rcases hcl with rfl | hadj
      · exact absurd hu hw
      · exact hadj
    · intro x hx hne hadj
      exact hpriv x hx hne (Or.inr hadj)
  · rintro ⟨hu, hw, hadj, hpriv⟩
    refine ⟨hu, hw, Or.inr hadj, ?_⟩
    intro x hx hne hcl
    rcases hcl with rfl | hadjx
    · exact hw hx
    · exact hpriv x hx hne hadjx

/-- Theorem 2: Exact characterization of edge-irredundant matchings (Definition 4.2):
    a matching M is edge-irredundant iff every edge e ∈ M has an endpoint adjacent to
    some vertex w ∉ V(M). -/
theorem edge_irred_iff_ext_neighbor {V : Type} (G : SimpleGraph V) (M : List (V × V)) :
    IsEdgeIrredMatching G M ↔
    (IsMatching G M ∧ ∀ e ∈ M, ∃ w : V, w ∉ verts M ∧ (G.adj e.1 w ∨ G.adj e.2 w)) := by
  constructor
  · rintro ⟨hM, hE⟩
    refine ⟨hM, ?_⟩
    intro e he
    rcases hE e he with ⟨e', hadj', hnotM, hinc, hnoOther⟩
    have hnot_other_vert : ∀ z, (z = e'.1 ∨ z = e'.2) → z ∈ verts M → z = e.1 ∨ z = e.2 := by
      intro z hz hzm
      rcases mem_verts_iff.mp hzm with ⟨e₂, he₂, hze₂⟩
      by_cases heq : e₂ = e
      · subst heq; exact hze₂
      · exfalso
        apply hnoOther e₂ he₂ heq
        rcases hz with hz1 | hz1 <;> rcases hze₂ with hz2 | hz2
        · exact Or.inl (hz1.symm.trans hz2)
        · exact Or.inr (Or.inl (hz1.symm.trans hz2))
        · exact Or.inr (Or.inr (Or.inl (hz1.symm.trans hz2)))
        · exact Or.inr (Or.inr (Or.inr (hz1.symm.trans hz2)))
    have hne' : e'.1 ≠ e'.2 := fun h => G.loopless e'.2 (h ▸ hadj')
    rcases hinc with h1 | h1 | h1 | h1
    · -- e'.1 = e.1
      refine ⟨e'.2, ?_, Or.inl (h1 ▸ hadj')⟩
      intro hm
      rcases hnot_other_vert e'.2 (Or.inr rfl) hm with h2 | h2
      · exact hne' (h1.trans h2.symm)
      · exact hnotM e he (Or.inl ⟨h1, h2⟩)
    · -- e'.1 = e.2
      refine ⟨e'.2, ?_, Or.inr (h1 ▸ hadj')⟩
      intro hm
      rcases hnot_other_vert e'.2 (Or.inr rfl) hm with h2 | h2
      · exact hnotM e he (Or.inr ⟨h1, h2⟩)
      · exact hne' (h1.trans h2.symm)
    · -- e'.2 = e.1
      refine ⟨e'.1, ?_, Or.inl (G.symm _ _ (h1 ▸ hadj'))⟩
      intro hm
      rcases hnot_other_vert e'.1 (Or.inl rfl) hm with h2 | h2
      · exact hne' (h2.trans h1.symm)
      · exact hnotM e he (Or.inr ⟨h2, h1⟩)
    · -- e'.2 = e.2
      refine ⟨e'.1, ?_, Or.inr (G.symm _ _ (h1 ▸ hadj'))⟩
      intro hm
      rcases hnot_other_vert e'.1 (Or.inl rfl) hm with h2 | h2
      · exact hnotM e he (Or.inl ⟨h2, h1⟩)
      · exact hne' (h2.trans h1.symm)
  · rintro ⟨hM, hW⟩
    refine ⟨hM, ?_⟩
    intro e he
    rcases hW e he with ⟨w, hw, hadj | hadj⟩
    · refine ⟨(e.1, w), hadj, ?_, Or.inl rfl, ?_⟩
      · intro e₂ he₂ hsame
        rcases hsame with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inr h2⟩)
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inl h2⟩)
      · intro e₂ he₂ hne hinc
        have hdisj := matching_disjoint_edges hM he he₂ (Ne.symm hne)
        rcases hinc with h | h | h | h
        · exact hdisj.1 h
        · exact hdisj.2.1 h
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inl h⟩)
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inr h⟩)
    · refine ⟨(e.2, w), hadj, ?_, Or.inr (Or.inl rfl), ?_⟩
      · intro e₂ he₂ hsame
        rcases hsame with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inr h2⟩)
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inl h2⟩)
      · intro e₂ he₂ hne hinc
        have hdisj := matching_disjoint_edges hM he he₂ (Ne.symm hne)
        rcases hinc with h | h | h | h
        · exact hdisj.2.2.1 h
        · exact hdisj.2.2.2 h
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inl h⟩)
        · exact hw (mem_verts_iff.mpr ⟨e₂, he₂, Or.inr h⟩)

/-- Theorem 3: Every vertex-irredundant matching is edge-irredundant (β^v_IR(G) ≤ β^e_IR(G)). -/
theorem vertex_irred_implies_edge_irred {V : Type} (G : SimpleGraph V) (M : List (V × V)) :
    IsVertexIrredMatching G M → IsEdgeIrredMatching G M := by
  rintro ⟨hM, hV⟩
  rw [edge_irred_iff_ext_neighbor]
  refine ⟨hM, ?_⟩
  intro e he
  rcases hV e he with ⟨w, hw⟩ | ⟨w, hw⟩
  · have h := (ext_private_nbr_iff G (verts M) e.1 w).mp hw
    exact ⟨w, h.2.1, Or.inl h.2.2.1⟩
  · have h := (ext_private_nbr_iff G (verts M) e.2 w).mp hw
    exact ⟨w, h.2.1, Or.inr h.2.2.1⟩

/-- Complete graph K_n on Fin n. -/
def completeGraph (n : Nat) : SimpleGraph (Fin n) where
  adj u v := u ≠ v
  symm _ _ h := Ne.symm h
  loopless _ h := h rfl

/-- Helper: explicit matching of size k in K_n whenever 2 * k ≤ n. -/
def completeMatching (n k : Nat) (hk : 2 * k ≤ n) : List (Fin n × Fin n) :=
  (List.finRange k).map (fun i =>
    (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩))

theorem completeMatching_length (n k : Nat) (hk : 2 * k ≤ n) :
    (completeMatching n k hk).length = k := by
  simp [completeMatching]

theorem completeMatching_mem_verts_lt (n k : Nat) (hk : 2 * k ≤ n) {v : Fin n}
    (hv : v ∈ verts (completeMatching n k hk)) : v.val < 2 * k := by
  rcases mem_verts_iff.mp hv with ⟨e, he, hve⟩
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  rcases hve with rfl | rfl <;> simp <;> omega

theorem completeMatching_isMatching (n k : Nat) (hk : 2 * k ≤ n) :
    IsMatching (completeGraph n) (completeMatching n k hk) := by
  constructor
  · intro e he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  · suffices ∀ (l : List (Fin k)), l.Nodup →
        (verts (l.map (fun i => ((⟨2 * i.val, by omega⟩ : Fin n), ⟨2 * i.val + 1, by omega⟩)))).Nodup by
      exact this (List.finRange k) (List.nodup_finRange k)
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
      have ⟨ha, htl⟩ := List.nodup_cons.mp hl
      rw [List.map_cons, verts_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ih htl⟩
      · intro hm
        rcases List.mem_cons.mp hm with h1 | h2
        · have hv := congrArg Fin.val h1; simp at hv
        · rcases mem_verts_iff.mp h2 with ⟨e, he, hve⟩
          rcases List.mem_map.mp he with ⟨b, hb, rfl⟩
          rcases hve with h | h <;> (have hv := congrArg Fin.val h; simp at hv)
          · exact ha ((Fin.ext (by omega : a.val = b.val)) ▸ hb)
          · omega
      · intro hm
        rcases mem_verts_iff.mp hm with ⟨e, he, hve⟩
        rcases List.mem_map.mp he with ⟨b, hb, rfl⟩
        rcases hve with h | h <;> (have hv := congrArg Fin.val h; simp at hv)
        · omega
        · exact ha ((Fin.ext (by omega : a.val = b.val)) ▸ hb)

/-- Theorem 4: Unbounded separation between β^v_IR and β^e_IR on complete graphs K_n (n ≥ 3):
    β^v_IR(K_n) = 0 while β^e_IR(K_n) ≥ (n - 1) / 2. -/
theorem completeGraph_irred_separation (n : Nat) (hn : 3 ≤ n) :
    ¬ HasVertexIrredMatching (completeGraph n) 1 ∧
    HasEdgeIrredMatching (completeGraph n) ((n - 1) / 2) := by
  constructor
  · rintro ⟨M, ⟨hM, hV⟩, hlen⟩
    cases M with
    | nil => simp at hlen
    | cons e tl =>
      have hne : e.1 ≠ e.2 := matching_endpoints_ne hM List.mem_cons_self
      rcases hV e List.mem_cons_self with ⟨w, hw⟩ | ⟨w, hw⟩
      · have h := (ext_private_nbr_iff (completeGraph n) (verts (e :: tl)) e.1 w).mp hw
        have he2 : e.2 ∈ verts (e :: tl) := mem_verts_iff.mpr ⟨e, List.mem_cons_self, Or.inr rfl⟩
        have hnotadj : ¬ (completeGraph n).adj e.2 w := h.2.2.2 e.2 he2 (Ne.symm hne)
        have hwe2 : e.2 = w := Classical.byContradiction hnotadj
        exact h.2.1 (hwe2 ▸ he2)
      · have h := (ext_private_nbr_iff (completeGraph n) (verts (e :: tl)) e.2 w).mp hw
        have he1 : e.1 ∈ verts (e :: tl) := mem_verts_iff.mpr ⟨e, List.mem_cons_self, Or.inl rfl⟩
        have hnotadj : ¬ (completeGraph n).adj e.1 w := h.2.2.2 e.1 he1 hne
        have hwe1 : e.1 = w := Classical.byContradiction hnotadj
        exact h.2.1 (hwe1 ▸ he1)
  · have hk : 2 * ((n - 1) / 2) ≤ n := by omega
    refine ⟨completeMatching n ((n - 1) / 2) hk, ?_, completeMatching_length n ((n - 1) / 2) hk⟩
    rw [edge_irred_iff_ext_neighbor]
    refine ⟨completeMatching_isMatching n ((n - 1) / 2) hk, ?_⟩
    intro e he
    let w : Fin n := ⟨n - 1, by omega⟩
    have hw_not : w ∉ verts (completeMatching n ((n - 1) / 2) hk) := by
      intro hm
      have hlt := completeMatching_mem_verts_lt n ((n - 1) / 2) hk hm
      simp [w] at hlt
      omega
    refine ⟨w, hw_not, Or.inl ?_⟩
    intro heq
    exact hw_not (heq ▸ mem_verts_iff.mpr ⟨e, he, Or.inl rfl⟩)

/-! ## Section 4: OP-5 Part A — NP-Completeness of β^v_IR (even on Split Graphs) -/

/-- A bipartite graph with left side X, right side P, and edge relation edge : X → P → Prop. -/
structure BipGraph (X P : Type) where
  edge : X → P → Prop

/-- Underlying SimpleGraph on X ⊕ P of a bipartite graph. -/
def bipToGraph {X P : Type} (B : BipGraph X P) : SimpleGraph (X ⊕ P) where
  adj u v :=
    match u, v with
    | Sum.inl x, Sum.inr p => B.edge x p
    | Sum.inr p, Sum.inl x => B.edge x p
    | _, _ => False
  symm u v h := by
    cases u <;> cases v <;> exact h
  loopless u h := by
    cases u <;> exact h

/-- Split graph S(B) on (Bool × X) ⊕ P associated to a bipartite graph B = (X, P, F):
    - Clique C = {Sum.inl (false, x) | x ∈ X} ∪ {Sum.inl (true, x) | x ∈ X}
    - Independent set P = {Sum.inr p | p ∈ P}
    - Cross-edges: Sum.inl (false, x) adjacent to Sum.inr p iff B.edge x p. -/
def splitFromBip {X P : Type} (B : BipGraph X P) : SimpleGraph ((Bool × X) ⊕ P) where
  adj u v :=
    match u, v with
    | Sum.inl c₁, Sum.inl c₂ => c₁ ≠ c₂
    | Sum.inl (false, x), Sum.inr p => B.edge x p
    | Sum.inr p, Sum.inl (false, x) => B.edge x p
    | _, _ => False
  symm u v h := by
    cases u with
    | inl c₁ =>
      cases v with
      | inl c₂ => exact Ne.symm h
      | inr p =>
        cases c₁ with
        | mk b x => cases b <;> exact h
    | inr p =>
      cases v with
      | inl c₂ =>
        cases c₂ with
        | mk b x => cases b <;> exact h
      | inr q => exact h
  loopless u h := by
    cases u with
    | inl c => exact h rfl
    | inr p => exact h

/-- Theorem 5: S(B) is a split graph (clique Sum.inl _, independent set Sum.inr _). -/
theorem splitFromBip_is_split {X P : Type} (B : BipGraph X P) :
    IsSplitGraph (splitFromBip B) := by
  refine ⟨fun u => match u with | Sum.inl _ => True | Sum.inr _ => False, ?_, ?_⟩
  · intro u v hu hv hne
    cases u with
    | inl c₁ =>
      cases v with
      | inl c₂ => exact fun h => hne (congrArg Sum.inl h)
      | inr _ => exact False.elim hv
    | inr _ => exact False.elim hu
  · intro u v hu hv
    cases u with
    | inl _ => exact False.elim (hu trivial)
    | inr _ =>
      cases v with
      | inl _ => exact False.elim (hv trivial)
      | inr _ => exact id

/-- Helper: extract the (X, P) endpoints of an edge in bipToGraph B. -/
theorem bipToGraph_edge_endpoints {X P : Type} {B : BipGraph X P}
    {e : (X ⊕ P) × (X ⊕ P)} (h : (bipToGraph B).adj e.1 e.2) :
    ∃ (x : X) (p : P),
      B.edge x p ∧
      ((e.1 = Sum.inl x ∧ e.2 = Sum.inr p) ∨ (e.1 = Sum.inr p ∧ e.2 = Sum.inl x)) := by
  cases he1 : e.1 with
  | inl x =>
    cases he2 : e.2 with
    | inl x' => rw [he1, he2] at h; exact False.elim h
    | inr p =>
      rw [he1, he2] at h
      exact ⟨x, p, h, Or.inl ⟨rfl, rfl⟩⟩
  | inr p =>
    cases he2 : e.2 with
    | inl x =>
      rw [he1, he2] at h
      exact ⟨x, p, h, Or.inr ⟨rfl, rfl⟩⟩
    | inr p' => rw [he1, he2] at h; exact False.elim h

/-- Helper: every edge of splitFromBip B has at least one endpoint in the clique Sum.inl _. -/
theorem splitFromBip_edge_has_inl {X P : Type} {B : BipGraph X P}
    {e : ((Bool × X) ⊕ P) × ((Bool × X) ⊕ P)} (h : (splitFromBip B).adj e.1 e.2) :
    ∃ c : Bool × X, e.1 = Sum.inl c ∨ e.2 = Sum.inl c := by
  cases he1 : e.1 with
  | inl c => exact ⟨c, Or.inl rfl⟩
  | inr p =>
    cases he2 : e.2 with
    | inl c => exact ⟨c, Or.inr rfl⟩
    | inr q => rw [he1, he2] at h; exact False.elim h

/-- Helper: map over a list using a proof of membership. -/
def mapMem {α β : Type} : (l : List α) → (∀ a ∈ l, β) → List β
  | [], _ => []
  | a :: tl, f => f a List.mem_cons_self :: mapMem tl (fun x hx => f x (List.mem_cons_of_mem a hx))

theorem mapMem_length {α β : Type} (l : List α) (f : ∀ a ∈ l, β) :
    (mapMem l f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [mapMem, ih]

theorem mem_mapMem_iff {α β : Type} {l : List α} {f : ∀ a ∈ l, β} {y : β} :
    y ∈ mapMem l f ↔ ∃ (a : α) (ha : a ∈ l), f a ha = y := by
  induction l with
  | nil => simp [mapMem]
  | cons a tl ih =>
    rw [mapMem, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx', rfl⟩

/-- Theorem 6: Exact equivalence between Bipartite Induced Matching and Split
    Vertex-Irredundant Matching: β_*(B) = β^v_IR(S(B)) for every bipartite graph B. -/
theorem bip_induced_matching_iff_split_vertex_irred {X P : Type}
    (B : BipGraph X P) (k : Nat) :
    HasInducedMatching (bipToGraph B) k ↔ HasVertexIrredMatching (splitFromBip B) k := by
  constructor
  · -- Forward: induced matching of size k in B → vertex-irredundant matching of size k in S(B)
    rintro ⟨M, ⟨hM, hind⟩, hlen⟩
    let f : ∀ e ∈ M, ((Bool × X) ⊕ P) × ((Bool × X) ⊕ P) := fun e he =>
      match he1 : e.1, he2 : e.2 with
      | Sum.inl x, Sum.inr _ => (Sum.inl (false, x), Sum.inl (true, x))
      | Sum.inr _, Sum.inl x => (Sum.inl (false, x), Sum.inl (true, x))
      | Sum.inl _, Sum.inl _ => False.elim (by have h := hM.1 e he; rw [he1, he2] at h; exact h)
      | Sum.inr _, Sum.inr _ => False.elim (by have h := hM.1 e he; rw [he1, he2] at h; exact h)
    have hf_spec : ∀ (e : (X ⊕ P) × (X ⊕ P)) (he : e ∈ M),
        ∃ (x : X) (p : P),
          B.edge x p ∧
          f e he = (Sum.inl (false, x), Sum.inl (true, x)) ∧
          ((e.1 = Sum.inl x ∧ e.2 = Sum.inr p) ∨ (e.1 = Sum.inr p ∧ e.2 = Sum.inl x)) := by
      intro e he
      rcases bipToGraph_edge_endpoints (hM.1 e he) with ⟨x, p, hedge, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨x, p, hedge, ?_, Or.inl ⟨h1, h2⟩⟩
        cases e with | mk a b => simp only at h1 h2; subst h1; subst h2; rfl
      · refine ⟨x, p, hedge, ?_, Or.inr ⟨h1, h2⟩⟩
        cases e with | mk a b => simp only at h1 h2; subst h1; subst h2; rfl
    let M' := mapMem M f
    have hM'_len : M'.length = k := by rw [mapMem_length, hlen]
    have hM'_verts_inl : ∀ u ∈ verts M', ∃ b x, u = Sum.inl (b, x) := by
      intro u hu
      rcases mem_verts_iff.mp hu with ⟨e', he', hue'⟩
      rcases mem_mapMem_iff.mp he' with ⟨e, he, rfl⟩
      rcases hf_spec e he with ⟨x, _, _, hfe, _⟩
      rw [hfe] at hue'
      rcases hue' with rfl | rfl
      · exact ⟨false, x, rfl⟩
      · exact ⟨true, x, rfl⟩
    have hM'_nodup : (verts M').Nodup := by
      have hgen : ∀ (l : List ((X ⊕ P) × (X ⊕ P)))
          (hl : ∀ e ∈ l, e ∈ M) (hnd : (verts l).Nodup),
          (verts (mapMem l (fun e he => f e (hl e he)))).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons e tl ih =>
          intro hl hnd
          have hnd_p := hnd
          rw [verts_cons, List.nodup_cons, List.nodup_cons] at hnd_p
          have htl_mem : ∀ e' ∈ tl, e' ∈ M := fun e' he' => hl e' (List.mem_cons_of_mem e he')
          have he_mem : e ∈ M := hl e List.mem_cons_self
          rcases hf_spec e he_mem with ⟨x, p, _, hfe, hexp⟩
          have hxin : Sum.inl x = e.1 ∨ Sum.inl x = e.2 := by
            rcases hexp with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl h1.symm
            · exact Or.inr h2.symm
          have hx_not_tl : Sum.inl x ∉ verts tl := by
            rcases hxin with h1 | h2
            · rw [h1]; exact fun hm => hnd_p.1 (List.mem_cons_of_mem e.2 hm)
            · rw [h2]; exact hnd_p.2.1
          rw [mapMem, verts_cons, hfe, List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, ih htl_mem hnd_p.2.2⟩
          · intro hm
            rcases List.mem_cons.mp hm with h1 | h2
            · cases h1
            · rcases mem_verts_iff.mp h2 with ⟨e', he', hve'⟩
              rcases mem_mapMem_iff.mp he' with ⟨e₂, he₂, rfl⟩
              rcases hf_spec e₂ (htl_mem e₂ he₂) with ⟨x₂, _, _, hfe₂, hexp₂⟩
              rw [hfe₂] at hve'
              rcases hve' with h1 | h1
              · injection h1 with h1'
                injection h1' with _ hx_eq
                subst hx_eq
                apply hx_not_tl
                rcases hexp₂ with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact mem_verts_iff.mpr ⟨e₂, he₂, Or.inl h1.symm⟩
                · exact mem_verts_iff.mpr ⟨e₂, he₂, Or.inr h2.symm⟩
              · injection h1 with h1'
                cases h1'
          · intro hm
            rcases mem_verts_iff.mp hm with ⟨e', he', hve'⟩
            rcases mem_mapMem_iff.mp he' with ⟨e₂, he₂, rfl⟩
            rcases hf_spec e₂ (htl_mem e₂ he₂) with ⟨x₂, _, _, hfe₂, hexp₂⟩
            rw [hfe₂] at hve'
            rcases hve' with h1 | h1
            · injection h1 with h1'
              cases h1'
            · injection h1 with h1'
              injection h1' with _ hx_eq
              subst hx_eq
              apply hx_not_tl
              rcases hexp₂ with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact mem_verts_iff.mpr ⟨e₂, he₂, Or.inl h1.symm⟩
              · exact mem_verts_iff.mpr ⟨e₂, he₂, Or.inr h2.symm⟩
      exact hgen M (fun _ h => h) hM.2
    have hM'_match : IsMatching (splitFromBip B) M' := by
      refine ⟨?_, hM'_nodup⟩
      intro e' he'
      rcases mem_mapMem_iff.mp he' with ⟨e, he, rfl⟩
      rcases hf_spec e he with ⟨x, _, _, hfe, _⟩
      rw [hfe]
      intro h; cases h
    refine ⟨M', ⟨hM'_match, ?_⟩, hM'_len⟩
    intro e' he'
    rcases mem_mapMem_iff.mp he' with ⟨e, he, rfl⟩
    rcases hf_spec e he with ⟨x, p, hedge, hfe, hexp⟩
    rw [hfe]
    left
    refine ⟨Sum.inr p, (ext_private_nbr_iff (splitFromBip B) (verts M') (Sum.inl (false, x)) (Sum.inr p)).mpr ?_⟩
    refine ⟨?_, ?_, hedge, ?_⟩
    · exact mem_verts_iff.mpr ⟨f e he, mem_mapMem_iff.mpr ⟨e, he, rfl⟩, by rw [hfe]; exact Or.inl rfl⟩
    · intro hm
      rcases hM'_verts_inl _ hm with ⟨_, _, h⟩
      cases h
    · intro u hu hne hadj
      rcases mem_verts_iff.mp hu with ⟨e₂', he₂', hue₂'⟩
      rcases mem_mapMem_iff.mp he₂' with ⟨e₂, he₂, rfl⟩
      rcases hf_spec e₂ he₂ with ⟨x₂, p₂, _, hfe₂, hexp₂⟩
      rw [hfe₂] at hue₂'
      rcases hue₂' with rfl | rfl
      · have hxne : x₂ ≠ x := fun h => hne (by rw [h])
        have hene : e₂ ≠ e := by
          intro heq
          subst heq
          have hfx := hfe₂.symm.trans hfe
          injection hfx with h1 _
          injection h1 with h2
          injection h2 with _ h3
          exact hxne h3
        have hind2 := hind e₂ he₂ e he hene
        have hadj_x2p : B.edge x₂ p := hadj
        rcases hexp₂ with ⟨h21, _⟩ | ⟨_, h22⟩ <;> rcases hexp with ⟨_, h12⟩ | ⟨h11, _⟩
        · exact hind2.2.1 (by rw [h21, h12]; exact hadj_x2p)
        · exact hind2.1 (by rw [h21, h11]; exact hadj_x2p)
        · exact hind2.2.2.2 (by rw [h22, h12]; exact hadj_x2p)
        · exact hind2.2.2.1 (by rw [h22, h11]; exact hadj_x2p)
      · exact hadj
  · -- Backward: vertex-irredundant matching of size k in S(B) → induced matching of size k in B
    rintro ⟨M, ⟨hM, hV⟩, hlen⟩
    cases M with
    | nil =>
      refine ⟨[], ⟨⟨(fun _ h => nomatch h), List.nodup_nil⟩, (fun _ h => nomatch h)⟩, hlen⟩
    | cons e₀ tl =>
      cases tl with
      | nil =>
        -- k = 1
        have hlen1 : 1 = k := hlen
        have hadj0 : (splitFromBip B).adj e₀.1 e₀.2 := hM.1 e₀ List.mem_cons_self
        have hex_edge : ∃ (x : X) (p : P), B.edge x p := by
          cases h1 : e₀.1 with
          | inr p =>
            cases h2 : e₀.2 with
            | inr q => rw [h1, h2] at hadj0; exact False.elim hadj0
            | inl c =>
              cases c with
              | mk b x =>
                cases b with
                | false => rw [h1, h2] at hadj0; exact ⟨x, p, hadj0⟩
                | true => rw [h1, h2] at hadj0; exact False.elim hadj0
          | inl c₁ =>
            cases h2 : e₀.2 with
            | inr p =>
              cases c₁ with
              | mk b x =>
                cases b with
                | false => rw [h1, h2] at hadj0; exact ⟨x, p, hadj0⟩
                | true => rw [h1, h2] at hadj0; exact False.elim hadj0
            | inl c₂ =>
              have hne12 : e₀.1 ≠ e₀.2 := matching_endpoints_ne hM List.mem_cons_self
              rcases hV e₀ List.mem_cons_self with ⟨w, hw⟩ | ⟨w, hw⟩
              · have h := (ext_private_nbr_iff (splitFromBip B) (verts [e₀]) e₀.1 w).mp hw
                cases hw' : w with
                | inl cw =>
                  exfalso
                  have he2_mem : e₀.2 ∈ verts [e₀] := mem_verts_iff.mpr ⟨e₀, List.mem_cons_self, Or.inr rfl⟩
                  have hnotadj := h.2.2.2 e₀.2 he2_mem (Ne.symm hne12)
                  rw [h2, hw'] at hnotadj
                  have hcw : c₂ = cw := Classical.byContradiction hnotadj
                  exact h.2.1 (by rw [hw', ← hcw, ← h2]; exact he2_mem)
                | inr p =>
                  have hadj_1p := h.2.2.1
                  rw [h1, hw'] at hadj_1p
                  cases c₁ with
                  | mk b x =>
                    cases b with
                    | false => exact ⟨x, p, hadj_1p⟩
                    | true => exact False.elim hadj_1p
              · have h := (ext_private_nbr_iff (splitFromBip B) (verts [e₀]) e₀.2 w).mp hw
                cases hw' : w with
                | inl cw =>
                  exfalso
                  have he1_mem : e₀.1 ∈ verts [e₀] := mem_verts_iff.mpr ⟨e₀, List.mem_cons_self, Or.inl rfl⟩
                  have hnotadj := h.2.2.2 e₀.1 he1_mem hne12
                  rw [h1, hw'] at hnotadj
                  have hcw : c₁ = cw := Classical.byContradiction hnotadj
                  exact h.2.1 (by rw [hw', ← hcw, ← h1]; exact he1_mem)
                | inr p =>
                  have hadj_2p := h.2.2.1
                  rw [h2, hw'] at hadj_2p
                  cases c₂ with
                  | mk b x =>
                    cases b with
                    | false => exact ⟨x, p, hadj_2p⟩
                    | true => exact False.elim hadj_2p
        rcases hex_edge with ⟨x, p, hxp⟩
        refine ⟨[(Sum.inl x, Sum.inr p)], ⟨⟨?_, ?_⟩, ?_⟩, hlen1⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | h
          · exact hxp
          · cases h
        · rw [verts_cons, verts_nil, List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, List.nodup_nil⟩
          · intro h; rcases List.mem_cons.mp h with h1 | h2; cases h1; cases h2
          · intro h; cases h
        · intro e₁ he₁ e₂ he₂ hne
          rcases List.mem_cons.mp he₁ with rfl | h1
          · rcases List.mem_cons.mp he₂ with rfl | h2
            · exact absurd rfl hne
            · cases h2
          · cases h1
      | cons e₁ tl' =>
        -- k ≥ 2: no vertex in the clique C \ V(M) can be an external private neighbor
        let Mfull := e₀ :: e₁ :: tl'
        have hM_ge2_inl : ∃ c₀ c₁ : Bool × X,
            c₀ ≠ c₁ ∧ Sum.inl c₀ ∈ verts Mfull ∧ Sum.inl c₁ ∈ verts Mfull := by
          rcases splitFromBip_edge_has_inl (hM.1 e₀ List.mem_cons_self) with ⟨c₀, hc₀⟩
          rcases splitFromBip_edge_has_inl (hM.1 e₁ (List.mem_cons_of_mem e₀ List.mem_cons_self)) with ⟨c₁, hc₁⟩
          have he01 : e₀ ≠ e₁ := by
            have hnd := matching_nodup hM
            rw [List.nodup_cons] at hnd
            intro h; subst h; exact hnd.1 List.mem_cons_self
          have hdisj := matching_disjoint_edges hM List.mem_cons_self
            (List.mem_cons_of_mem e₀ List.mem_cons_self) he01
          have hcne : c₀ ≠ c₁ := by
            intro h; subst h
            rcases hc₀ with h1 | h1 <;> rcases hc₁ with h2 | h2
            · exact hdisj.1 (h1.trans h2.symm)
            · exact hdisj.2.1 (h1.trans h2.symm)
            · exact hdisj.2.2.1 (h1.trans h2.symm)
            · exact hdisj.2.2.2 (h1.trans h2.symm)
          refine ⟨c₀, c₁, hcne, ?_, ?_⟩
          · exact mem_verts_iff.mpr ⟨e₀, List.mem_cons_self, by rcases hc₀ with h | h; exact Or.inl h.symm; exact Or.inr h.symm⟩
          · exact mem_verts_iff.mpr ⟨e₁, List.mem_cons_of_mem e₀ List.mem_cons_self, by rcases hc₁ with h | h; exact Or.inl h.symm; exact Or.inr h.symm⟩
        have hno_inl_priv : ∀ u c, ¬ IsExternalPrivateNeighbor (splitFromBip B) (verts Mfull) u (Sum.inl c) := by
          intro u c hpriv
          have h := (ext_private_nbr_iff (splitFromBip B) (verts Mfull) u (Sum.inl c)).mp hpriv
          rcases hM_ge2_inl with ⟨c₀, c₁, hcne, hc₀m, hc₁m⟩
          by_cases hu0 : Sum.inl c₀ = u
          · have hu1 : Sum.inl c₁ ≠ u := by
              intro h1; exact hcne (Sum.inl.inj (hu0.trans h1.symm))
            have hnotadj := h.2.2.2 (Sum.inl c₁) hc₁m hu1
            have hcc1 : c₁ = c := Classical.byContradiction hnotadj
            exact h.2.1 (hcc1 ▸ hc₁m)
          · have hnotadj := h.2.2.2 (Sum.inl c₀) hc₀m hu0
            have hcc0 : c₀ = c := Classical.byContradiction hnotadj
            exact h.2.1 (hcc0 ▸ hc₀m)
        have hwit : ∀ e ∈ Mfull, ∃ xp : X × P,
            (Sum.inl (false, xp.1) = e.1 ∨ Sum.inl (false, xp.1) = e.2) ∧
            B.edge xp.1 xp.2 ∧
            ∀ u ∈ verts Mfull, u ≠ Sum.inl (false, xp.1) → ¬ (splitFromBip B).adj u (Sum.inr xp.2) := by
          intro e he
          have extract : ∀ u, (u = e.1 ∨ u = e.2) →
              (∃ w, IsExternalPrivateNeighbor (splitFromBip B) (verts Mfull) u w) →
              ∃ xp : X × P,
                (Sum.inl (false, xp.1) = e.1 ∨ Sum.inl (false, xp.1) = e.2) ∧
                B.edge xp.1 xp.2 ∧
                ∀ v ∈ verts Mfull, v ≠ Sum.inl (false, xp.1) → ¬ (splitFromBip B).adj v (Sum.inr xp.2) := by
            intro u hu ⟨w, hw⟩
            cases w with
            | inl c => exact False.elim (hno_inl_priv u c hw)
            | inr p =>
              have h := (ext_private_nbr_iff (splitFromBip B) (verts Mfull) u (Sum.inr p)).mp hw
              cases hu' : u with
              | inr q =>
                have hadj := h.2.2.1; rw [hu'] at hadj; exact False.elim hadj
              | inl c =>
                cases c with
                | mk b x =>
                  cases b with
                  | true =>
                    have hadj := h.2.2.1; rw [hu'] at hadj; exact False.elim hadj
                  | false =>
                    have hadj : B.edge x p := by have h1 := h.2.2.1; rw [hu'] at h1; exact h1
                    refine ⟨(x, p), ?_, hadj, ?_⟩
                    · rw [← hu']; exact hu
                    · intro v hv hne; exact h.2.2.2 v hv (by rw [hu']; exact hne)
          rcases hV e he with h1 | h2
          · exact extract e.1 (Or.inl rfl) h1
          · exact extract e.2 (Or.inr rfl) h2
        let g : ∀ e ∈ Mfull, (X ⊕ P) × (X ⊕ P) := fun e he =>
          let xp := Classical.choose (hwit e he)
          (Sum.inl xp.1, Sum.inr xp.2)
        let Mstar := mapMem Mfull g
        have hg_spec : ∀ (e : ((Bool × X) ⊕ P) × ((Bool × X) ⊕ P)) (he : e ∈ Mfull),
            let xp := Classical.choose (hwit e he)
            g e he = (Sum.inl xp.1, Sum.inr xp.2) ∧
            (Sum.inl (false, xp.1) = e.1 ∨ Sum.inl (false, xp.1) = e.2) ∧
            B.edge xp.1 xp.2 ∧
            ∀ v ∈ verts Mfull, v ≠ Sum.inl (false, xp.1) → ¬ (splitFromBip B).adj v (Sum.inr xp.2) := by
          intro e he
          exact ⟨rfl, Classical.choose_spec (hwit e he)⟩
        have hcross : ∀ (e₁ : _) (he₁ : e₁ ∈ Mfull) (e₂ : _) (he₂ : e₂ ∈ Mfull), e₁ ≠ e₂ →
            let xp₁ := Classical.choose (hwit e₁ he₁)
            let xp₂ := Classical.choose (hwit e₂ he₂)
            xp₁.1 ≠ xp₂.1 ∧ ¬ B.edge xp₂.1 xp₁.2 ∧ xp₁.2 ≠ xp₂.2 := by
          intro e₁ he₁ e₂ he₂ hne
          have hs1 := (hg_spec e₁ he₁).2
          have hs2 := (hg_spec e₂ he₂).2
          have hdisj := matching_disjoint_edges hM he₁ he₂ hne
          have hxne : (Classical.choose (hwit e₁ he₁)).1 ≠ (Classical.choose (hwit e₂ he₂)).1 := by
            intro h
            have heq : (Sum.inl (false, (Classical.choose (hwit e₁ he₁)).1) : (Bool × X) ⊕ P) =
                       Sum.inl (false, (Classical.choose (hwit e₂ he₂)).1) := by rw [h]
            rcases hs1.1 with h1 | h1 <;> rcases hs2.1 with h2 | h2
            · exact hdisj.1 (h1.symm.trans (heq.trans h2))
            · exact hdisj.2.1 (h1.symm.trans (heq.trans h2))
            · exact hdisj.2.2.1 (h1.symm.trans (heq.trans h2))
            · exact hdisj.2.2.2 (h1.symm.trans (heq.trans h2))
          have hv2 : Sum.inl (false, (Classical.choose (hwit e₂ he₂)).1) ∈ verts Mfull :=
            mem_verts_iff.mpr ⟨e₂, he₂, hs2.1⟩
          have hvne : (Sum.inl (false, (Classical.choose (hwit e₂ he₂)).1) : (Bool × X) ⊕ P) ≠
                      Sum.inl (false, (Classical.choose (hwit e₁ he₁)).1) := by
            intro h; injection h with h'; injection h' with _ h''; exact hxne h''.symm
          have hnoedge : ¬ B.edge (Classical.choose (hwit e₂ he₂)).1 (Classical.choose (hwit e₁ he₁)).2 :=
            hs1.2.2 _ hv2 hvne
          have hpne : (Classical.choose (hwit e₁ he₁)).2 ≠ (Classical.choose (hwit e₂ he₂)).2 := by
            intro h; exact hnoedge (h ▸ hs2.2.1)
          exact ⟨hxne, hnoedge, hpne⟩
        have hMstar_nodup : (verts Mstar).Nodup := by
          have hgen : ∀ (l : List _) (hl : ∀ e ∈ l, e ∈ Mfull) (hnd : l.Nodup),
              (verts (mapMem l (fun e he => g e (hl e he)))).Nodup := by
            intro l
            induction l with
            | nil => intro _ _; exact List.nodup_nil
            | cons a tl ih =>
              intro hl hnd
              have ⟨ha, htl⟩ := List.nodup_cons.mp hnd
              have haM := hl a List.mem_cons_self
              have htlM : ∀ e ∈ tl, e ∈ Mfull := fun e he => hl e (List.mem_cons_of_mem a he)
              rw [mapMem, verts_cons, List.nodup_cons, List.nodup_cons]
              refine ⟨?_, ?_, ih htlM htl⟩
              · intro hm
                rcases List.mem_cons.mp hm with h1 | h2
                · cases h1
                · rcases mem_verts_iff.mp h2 with ⟨e', he', hve'⟩
                  rcases mem_mapMem_iff.mp he' with ⟨b, hb, rfl⟩
                  have hne : a ≠ b := fun h => ha (h ▸ hb)
                  have hc := hcross a haM b (htlM b hb) hne
                  rcases hve' with h1 | h1
                  · exact hc.1 (Sum.inl.inj h1)
                  · cases h1
              · intro hm
                rcases mem_verts_iff.mp hm with ⟨e', he', hve'⟩
                rcases mem_mapMem_iff.mp he' with ⟨b, hb, rfl⟩
                have hne : a ≠ b := fun h => ha (h ▸ hb)
                have hc := hcross a haM b (htlM b hb) hne
                rcases hve' with h1 | h1
                · cases h1
                · exact hc.2.2 (Sum.inr.inj h1)
          exact hgen Mfull (fun _ h => h) (matching_nodup hM)
        refine ⟨Mstar, ⟨⟨?_, hMstar_nodup⟩, ?_⟩, by rw [mapMem_length, hlen]⟩
        · intro e' he'
          rcases mem_mapMem_iff.mp he' with ⟨e, he, rfl⟩
          exact (hg_spec e he).2.2.1
        · intro e₁' he₁' e₂' he₂' hne'
          rcases mem_mapMem_iff.mp he₁' with ⟨e₁, he₁, rfl⟩
          rcases mem_mapMem_iff.mp he₂' with ⟨e₂, he₂, rfl⟩
          have hne : e₁ ≠ e₂ := by
            intro heq; subst heq; exact hne' rfl
          have hc12 := hcross e₁ he₁ e₂ he₂ hne
          have hc21 := hcross e₂ he₂ e₁ he₁ (Ne.symm hne)
          exact ⟨id, hc21.2.1, hc12.2.1, id⟩

/-- Blow-up bipartite graph B_{n+1}(G) on X = Fin n × Fin (n + 1), P = Fin n × Fin (n + 1):
    ((u, r), (v, s)) is an edge iff (u = v ∧ r = s) ∨ G.adj u v. -/
def blowupBip {n : Nat} (G : SimpleGraph (Fin n)) :
    BipGraph (Fin n × Fin (n + 1)) (Fin n × Fin (n + 1)) where
  edge x p := (x.1 = p.1 ∧ x.2 = p.2) ∨ G.adj x.1 p.1

/-- Helper: build the diagonal induced matching of size (n + 1) * |S| from an independent set S. -/
def blowupMatching {n : Nat} (S : List (Fin n)) :
    List (((Fin n × Fin (n + 1)) ⊕ (Fin n × Fin (n + 1))) ×
          ((Fin n × Fin (n + 1)) ⊕ (Fin n × Fin (n + 1)))) :=
  S.flatMap (fun u => (List.finRange (n + 1)).map (fun r => (Sum.inl (u, r), Sum.inr (u, r))))

theorem verts_append {V : Type} (l₁ l₂ : List (V × V)) :
    verts (l₁ ++ l₂) = verts l₁ ++ verts l₂ := by
  simp [verts, List.flatMap_append]

theorem blowupMatching_length {n : Nat} (S : List (Fin n)) :
    (blowupMatching S).length = (n + 1) * S.length := by
  induction S with
  | nil => simp [blowupMatching]
  | cons u tl ih =>
    simp only [blowupMatching, List.flatMap_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_cons] at *
    rw [ih, Nat.mul_succ]
    omega

theorem mem_blowupMatching_iff {n : Nat} {S : List (Fin n)} {e} :
    e ∈ blowupMatching S ↔ ∃ u ∈ S, ∃ r : Fin (n + 1), e = (Sum.inl (u, r), Sum.inr (u, r)) := by
  simp only [blowupMatching, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu, r, rfl⟩; exact ⟨u, hu, r, rfl⟩
  · rintro ⟨u, hu, r, rfl⟩; exact ⟨u, hu, r, rfl⟩

theorem blowupMatching_nodup {n : Nat} {S : List (Fin n)} (hnd : S.Nodup) :
    (verts (blowupMatching S)).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons u tl ih =>
    have ⟨hu, htl⟩ := List.nodup_cons.mp hnd
    rw [blowupMatching, List.flatMap_cons, verts_append]
    rw [List.nodup_append]
    refine ⟨?_, ih htl, ?_⟩
    · suffices ∀ (rs : List (Fin (n + 1))), rs.Nodup →
          (verts (rs.map (fun r => ((Sum.inl (u, r) : (Fin n × Fin (n + 1)) ⊕ _), Sum.inr (u, r))))).Nodup by
        exact this (List.finRange (n + 1)) (List.nodup_finRange (n + 1))
      intro rs hrs
      induction rs with
      | nil => exact List.nodup_nil
      | cons r rtl ihr =>
        have ⟨hr, hrtl⟩ := List.nodup_cons.mp hrs
        rw [List.map_cons, verts_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ihr hrtl⟩
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · rcases mem_verts_iff.mp h2 with ⟨e, he, hve⟩
            rcases List.mem_map.mp he with ⟨r', hr', rfl⟩
            rcases hve with h | h
            · injection h with h'; injection h' with _ hr_eq; exact hr (hr_eq ▸ hr')
            · cases h
        · intro hm
          rcases mem_verts_iff.mp hm with ⟨e, he, hve⟩
          rcases List.mem_map.mp he with ⟨r', hr', rfl⟩
          rcases hve with h | h
          · cases h
          · injection h with h'; injection h' with _ hr_eq; exact hr (hr_eq ▸ hr')
    · intro x hx y hy heq
      subst heq
      rcases mem_verts_iff.mp hx with ⟨e₁, he₁, hxe₁⟩
      rcases List.mem_map.mp he₁ with ⟨r₁, _, rfl⟩
      rcases mem_verts_iff.mp hy with ⟨e₂, he₂, hxe₂⟩
      rcases mem_blowupMatching_iff.mp he₂ with ⟨v, hv, r₂, rfl⟩
      rcases hxe₁ with h1 | h1 <;> rcases hxe₂ with h2 | h2
      · have he := h1.symm.trans h2
        injection he with h'; injection h' with huv _; exact hu (huv ▸ hv)
      · have he := h1.symm.trans h2; cases he
      · have he := h1.symm.trans h2; cases he
      · have he := h1.symm.trans h2
        injection he with h'; injection h' with huv _; exact hu (huv ▸ hv)

/-- Theorem 7: Exact polynomial-time Karp reduction from Maximum Independent Set to
    Bipartite Induced Matching: HasIndepSet G k ↔ HasInducedMatching (bipToGraph (blowupBip G)) ((n + 1) * k). -/
theorem karp_mis_to_bip_induced_matching {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) :
    HasIndepSet G k ↔ HasInducedMatching (bipToGraph (blowupBip G)) ((n + 1) * k) := by
  constructor
  · rintro ⟨S, ⟨hnd, hind⟩, hlen⟩
    refine ⟨blowupMatching S, ⟨⟨?_, blowupMatching_nodup hnd⟩, ?_⟩, ?_⟩
    · intro e he
      rcases mem_blowupMatching_iff.mp he with ⟨u, _, r, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne
      rcases mem_blowupMatching_iff.mp he₁ with ⟨u₁, hu₁, r₁, rfl⟩
      rcases mem_blowupMatching_iff.mp he₂ with ⟨u₂, hu₂, r₂, rfl⟩
      refine ⟨id, ?_, ?_, id⟩
      · intro hadj
        rcases hadj with ⟨hu, hr⟩ | hadjG
        · subst hu; subst hr; exact hne rfl
        · exact hind u₁ hu₁ u₂ hu₂ hadjG
      · intro hadj
        rcases hadj with ⟨hu, hr⟩ | hadjG
        · subst hu; subst hr; exact hne rfl
        · exact hind u₂ hu₂ u₁ hu₁ hadjG
    · rw [blowupMatching_length, hlen]
  · rintro ⟨M, ⟨hM, hind⟩, hlen⟩
    -- Handle n = 0 cleanly first so we never need a dummy Fin n
    cases n with
    | zero =>
      cases k with
      | zero => exact ⟨[], ⟨List.nodup_nil, (fun _ h => nomatch h)⟩, rfl⟩
      | succ k' =>
        exfalso
        cases M with
        | nil => simp at hlen
        | cons e _ =>
          rcases bipToGraph_edge_endpoints (hM.1 e List.mem_cons_self) with ⟨x, _, _, _⟩
          exact Fin.elim0 x.1
    | succ m =>
      let n' := m + 1
      let xOf' : ((Fin n' × Fin (n' + 1)) ⊕ (Fin n' × Fin (n' + 1))) ×
                 ((Fin n' × Fin (n' + 1)) ⊕ (Fin n' × Fin (n' + 1))) → Fin n' × Fin (n' + 1) := fun e =>
        match e.1 with
        | Sum.inl x => x
        | Sum.inr _ =>
          match e.2 with
          | Sum.inl x => x
          | Sum.inr _ => (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ n'⟩)
      let pOf' : ((Fin n' × Fin (n' + 1)) ⊕ (Fin n' × Fin (n' + 1))) ×
                 ((Fin n' × Fin (n' + 1)) ⊕ (Fin n' × Fin (n' + 1))) → Fin n' × Fin (n' + 1) := fun e =>
        match e.1 with
        | Sum.inr p => p
        | Sum.inl _ =>
          match e.2 with
          | Sum.inr p => p
          | Sum.inl _ => (⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ n'⟩)
      have hxp : ∀ e ∈ M,
          ((xOf' e).1 = (pOf' e).1 ∧ (xOf' e).2 = (pOf' e).2 ∨ G.adj (xOf' e).1 (pOf' e).1) ∧
          ((e.1 = Sum.inl (xOf' e) ∧ e.2 = Sum.inr (pOf' e)) ∨
           (e.1 = Sum.inr (pOf' e) ∧ e.2 = Sum.inl (xOf' e))) := by
        intro e he
        rcases bipToGraph_edge_endpoints (hM.1 e he) with ⟨x, p, hedge, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hx : xOf' e = x := by simp [xOf', h1]
          have hp : pOf' e = p := by simp [pOf', h1, h2]
          rw [hx, hp]; exact ⟨hedge, Or.inl ⟨h1, h2⟩⟩
        · have hx : xOf' e = x := by simp [xOf', h1, h2]
          have hp : pOf' e = p := by simp [pOf', h1]
          rw [hx, hp]; exact ⟨hedge, Or.inr ⟨h1, h2⟩⟩
      have hx_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, xOf' e₁ = xOf' e₂ → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ hxeq
        apply Classical.byContradiction
        intro hne
        have hdisj := matching_disjoint_edges hM he₁ he₂ hne
        have h1 := (hxp e₁ he₁).2
        have h2 := (hxp e₂ he₂).2
        rcases h1 with ⟨h1a, _⟩ | ⟨_, h1b⟩ <;> rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩
        · exact hdisj.1 (h1a.trans ((congrArg Sum.inl hxeq).trans h2a.symm))
        · exact hdisj.2.1 (h1a.trans ((congrArg Sum.inl hxeq).trans h2b.symm))
        · exact hdisj.2.2.1 (h1b.trans ((congrArg Sum.inl hxeq).trans h2a.symm))
        · exact hdisj.2.2.2 (h1b.trans ((congrArg Sum.inl hxeq).trans h2b.symm))
      have hno_cross_adj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ¬ (blowupBip G).edge (xOf' e₁) (pOf' e₂) := by
        intro e₁ he₁ e₂ he₂ hne hadj
        have hi := hind e₁ he₁ e₂ he₂ hne
        rcases (hxp e₁ he₁).2 with ⟨h1a, _⟩ | ⟨_, h1b⟩ <;> rcases (hxp e₂ he₂).2 with ⟨_, h2b⟩ | ⟨h2a, _⟩
        · exact hi.2.1 (by rw [h1a, h2b]; exact hadj)
        · exact hi.1 (by rw [h1a, h2a]; exact hadj)
        · exact hi.2.2.2 (by rw [h1b, h2b]; exact hadj)
        · exact hi.2.2.1 (by rw [h1b, h2a]; exact hadj)
      let isDiag : Fin n' → Bool := fun u =>
        decide (∃ e ∈ M, xOf' e = pOf' e ∧ (xOf' e).1 = u)
      let D : List (Fin n') := (List.finRange n').filter isDiag
      have hD_nd : D.Nodup := nodup_filter isDiag (List.nodup_finRange n')
      have hD_indep : IsIndepSet G D := by
        refine ⟨hD_nd, ?_⟩
        intro u hu v hv hadjG
        have ⟨e₁, he₁, hd₁, hu₁⟩ := of_decide_eq_true (List.mem_filter.mp hu).2
        have ⟨e₂, he₂, hd₂, hv₂⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
        have hune : u ≠ v := fun h => G.loopless v (h ▸ hadjG)
        have hene : e₁ ≠ e₂ := by
          intro h; subst h; exact hune (hu₁.symm.trans hv₂)
        apply hno_cross_adj e₁ he₁ e₂ he₂ hene
        right
        rw [hu₁, ← hd₂, hv₂]
        exact hadjG
      -- Count |M| by partitioning over u = (xOf' e).1 ∈ Fin n'
      have hblock_diag : ∀ u : Fin n',
          (M.filter (fun e => decide ((xOf' e).1 = u))).length ≤ n' + 1 := by
        intro u
        let Mu := M.filter (fun e => decide ((xOf' e).1 = u))
        have hMu_nd : Mu.Nodup := nodup_filter _ (matching_nodup hM)
        have hmap_nd : (Mu.map (fun e => (xOf' e).2)).Nodup := by
          apply nodup_map_of_inj hMu_nd
          intro e₁ he₁ e₂ he₂ h2eq
          have hm1 := List.mem_filter.mp he₁
          have hm2 := List.mem_filter.mp he₂
          have h1eq : (xOf' e₁).1 = (xOf' e₂).1 :=
            (of_decide_eq_true hm1.2).trans (of_decide_eq_true hm2.2).symm
          exact hx_inj e₁ hm1.1 e₂ hm2.1 (Prod.ext h1eq h2eq)
        have hle := nodup_length_le_of_subset (Mu.map (fun e => (xOf' e).2))
          (List.finRange (n' + 1)) hmap_nd (fun _ _ => List.mem_finRange _)
        rw [List.length_map, List.length_finRange] at hle
        exact hle
      have hblock_nondiag : ∀ u : Fin n', isDiag u = false →
          (M.filter (fun e => decide ((xOf' e).1 = u))).length ≤ 1 := by
        intro u hnd_u
        let Mu := M.filter (fun e => decide ((xOf' e).1 = u))
        have hMu_nd : Mu.Nodup := nodup_filter _ (matching_nodup hM)
        cases hMu : Mu with
        | nil =>
          have : (M.filter (fun e => decide ((xOf' e).1 = u))).length = Mu.length := rfl
          rw [this, hMu]; simp
        | cons e₁ tlMu =>
          cases tlMu with
          | nil =>
            have : (M.filter (fun e => decide ((xOf' e).1 = u))).length = Mu.length := rfl
            rw [this, hMu]; simp
          | cons e₂ _ =>
            exfalso
            have he1_Mu : e₁ ∈ Mu := by rw [hMu]; exact List.mem_cons_self
            have he2_Mu : e₂ ∈ Mu := by rw [hMu]; exact List.mem_cons_of_mem e₁ List.mem_cons_self
            have he1_M := (List.mem_filter.mp he1_Mu).1
            have hu1 : (xOf' e₁).1 = u := of_decide_eq_true (List.mem_filter.mp he1_Mu).2
            have he2_M := (List.mem_filter.mp he2_Mu).1
            have hu2 : (xOf' e₂).1 = u := of_decide_eq_true (List.mem_filter.mp he2_Mu).2
            have hene : e₁ ≠ e₂ := by
              rw [hMu, List.nodup_cons] at hMu_nd
              intro h; subst h; exact hMu_nd.1 List.mem_cons_self
            have hnot_diag : xOf' e₁ ≠ pOf' e₁ := by
              intro hd
              have htrue : isDiag u = true := decide_eq_true ⟨e₁, he1_M, hd, hu1⟩
              rw [hnd_u] at htrue; cases htrue
            have hadj_up1 : G.adj u (pOf' e₁).1 := by
              rcases (hxp e₁ he1_M).1 with ⟨h1, h2⟩ | hadjG
              · exact absurd (Prod.ext h1 h2) hnot_diag
              · rw [← hu1]; exact hadjG
            apply hno_cross_adj e₂ he2_M e₁ he1_M (Ne.symm hene)
            right
            rw [hu2]
            exact hadj_up1
      have hsum_bound : ∀ (L : List (Fin n')), L.Nodup →
          (M.filter (fun e => decide ((xOf' e).1 ∈ L))).length ≤
          (n' + 1) * (L.filter isDiag).length + (L.filter (fun u => !isDiag u)).length := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons u tl ih =>
          intro hLnd
          have ⟨hu_not, htl_nd⟩ := List.nodup_cons.mp hLnd
          have hsplit : (M.filter (fun e => decide ((xOf' e).1 ∈ u :: tl))).length =
              (M.filter (fun e => decide ((xOf' e).1 = u))).length +
              (M.filter (fun e => decide ((xOf' e).1 ∈ tl))).length := by
            have hgen : ∀ (l : List _),
                (l.filter (fun e => decide ((xOf' e).1 ∈ u :: tl))).length =
                (l.filter (fun e => decide ((xOf' e).1 = u))).length +
                (l.filter (fun e => decide ((xOf' e).1 ∈ tl))).length := by
              intro l
              induction l with
              | nil => simp
              | cons a atl ihl =>
                simp only [List.filter_cons]
                by_cases ha1 : (xOf' a).1 = u
                · have ha2 : (xOf' a).1 ∉ tl := fun hm => hu_not (ha1 ▸ hm)
                  have ha3 : (xOf' a).1 ∈ u :: tl := List.mem_cons.mpr (Or.inl ha1)
                  rw [decide_eq_true ha3, decide_eq_true ha1, decide_eq_false ha2]
                  simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
                  omega
                · by_cases ha2 : (xOf' a).1 ∈ tl
                  · have ha3 : (xOf' a).1 ∈ u :: tl := List.mem_cons.mpr (Or.inr ha2)
                    rw [decide_eq_true ha3, decide_eq_false ha1, decide_eq_true ha2]
                    simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
                    omega
                  · have ha3 : (xOf' a).1 ∉ u :: tl := by
                      intro hm; rcases List.mem_cons.mp hm with h | h; exact ha1 h; exact ha2 h
                    rw [decide_eq_false ha3, decide_eq_false ha1, decide_eq_false ha2]
                    exact ihl
            exact hgen M
          rw [hsplit]
          have ihtl := ih htl_nd
          have h1 := hblock_diag u
          rw [List.filter_cons, List.filter_cons]
          cases hdu : isDiag u
          · have h2 := hblock_nondiag u hdu
            simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
            omega
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
            rw [Nat.mul_succ]
            omega
      have hfull := hsum_bound (List.finRange n') (List.nodup_finRange n')
      have hM_eq : (M.filter (fun e => decide ((xOf' e).1 ∈ List.finRange n'))).length = M.length := by
        have hfilt : M.filter (fun e => decide ((xOf' e).1 ∈ List.finRange n')) = M := by
          apply List.filter_eq_self.mpr
          intro e _; exact decide_eq_true (List.mem_finRange _)
        rw [hfilt]
      rw [hM_eq, hlen] at hfull
      have htot := filter_length_add_not isDiag (List.finRange n')
      rw [List.length_finRange] at htot
      have hk_le : k ≤ D.length := by
        have h1 : ((List.finRange n').filter (fun u => !isDiag u)).length ≤ n' := by omega
        have hfull' : (n' + 1) * k ≤ (n' + 1) * D.length + ((List.finRange n').filter (fun u => !isDiag u)).length := hfull
        have h2 : (n' + 1) * k ≤ (n' + 1) * D.length + n' := by omega
        have h3 : k < D.length + 1 := by
          apply Classical.byContradiction
          intro hge
          have h4 : D.length + 1 ≤ k := by omega
          have h5 : (n' + 1) * (D.length + 1) ≤ (n' + 1) * k := Nat.mul_le_mul_left (n' + 1) h4
          have h6 : (n' + 1) * (D.length + 1) = (n' + 1) * D.length + (n' + 1) := Nat.mul_succ (n' + 1) D.length
          omega
        omega
      exact indep_set_take hD_indep k hk_le

/-- Theorem 8: Exact polynomial-time Karp reduction from Maximum Independent Set to
    Vertex-Irredundant Matching (β^v_IR) restricted to split graphs:
    HasIndepSet G k ↔ HasVertexIrredMatching (splitFromBip (blowupBip G)) ((n + 1) * k).
    Order of the target split graph: 3n(n + 1). -/
theorem karp_reduction_beta_v_IR {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) :
    HasIndepSet G k ↔ HasVertexIrredMatching (splitFromBip (blowupBip G)) ((n + 1) * k) :=
  (karp_mis_to_bip_induced_matching G k).trans
    (bip_induced_matching_iff_split_vertex_irred (blowupBip G) ((n + 1) * k))

/-! ## Section 5: OP-5 Part B — Linear-Size Karp Reduction for β^e_IR -/

/-- Canonical enumeration of undirected edges of G on Fin n (pairs (u, v) with u < v and adj u v). -/
def edgeList {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))).filter
    (fun e => decide (e.1.val < e.2.val ∧ G.adj e.1 e.2))

theorem mem_edgeList_iff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    {e : Fin n × Fin n} :
    e ∈ edgeList G ↔ e.1.val < e.2.val ∧ G.adj e.1 e.2 := by
  simp only [edgeList, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨e.1, e.2, rfl⟩, h⟩

theorem adj_mem_edgeList_or_swap {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    {u v : Fin n} (hadj : G.adj u v) :
    (u, v) ∈ edgeList G ∨ (v, u) ∈ edgeList G := by
  have hne : u ≠ v := fun h => G.loopless v (h ▸ hadj)
  have hvne : u.val ≠ v.val := fun h => hne (Fin.ext h)
  by_cases hlt : u.val < v.val
  · left; exact (mem_edgeList_iff G).mpr ⟨hlt, hadj⟩
  · right; exact (mem_edgeList_iff G).mpr ⟨by simp only; omega, G.symm u v hadj⟩

/-- Edge list of G_+ = G ⊔ K_2 on vertex set Fin n ⊕ Bool (extra edge: Sum.inr false -- Sum.inr true). -/
def plusEdgeList {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] :
    List ((Fin n ⊕ Bool) × (Fin n ⊕ Bool)) :=
  (edgeList G).map (fun e => (Sum.inl e.1, Sum.inl e.2)) ++ [(Sum.inr false, Sum.inr true)]

theorem plusEdgeList_length {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] :
    (plusEdgeList G).length = (edgeList G).length + 1 := by
  simp [plusEdgeList]

/-- Indexed access to the i-th edge of G_+ for i : Fin ((edgeList G).length + 1). -/
def plusEdgeAt {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    (i : Fin ((edgeList G).length + 1)) : (Fin n ⊕ Bool) × (Fin n ⊕ Bool) :=
  (plusEdgeList G)[i.val]'(by rw [plusEdgeList_length]; exact i.isLt)

theorem plusEdgeAt_last {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] :
    plusEdgeAt G ⟨(edgeList G).length, Nat.lt_succ_self _⟩ = (Sum.inr false, Sum.inr true) := by
  have hlen : ((edgeList G).map (fun e => ((Sum.inl e.1 : Fin n ⊕ Bool), (Sum.inl e.2 : Fin n ⊕ Bool)))).length = (edgeList G).length :=
    List.length_map _
  unfold plusEdgeAt
  simp [plusEdgeList, hlen]

theorem plusEdgeAt_spec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    (i : Fin ((edgeList G).length + 1)) :
    (∃ u v : Fin n, G.adj u v ∧ plusEdgeAt G i = (Sum.inl u, Sum.inl v)) ∨
    plusEdgeAt G i = (Sum.inr false, Sum.inr true) := by
  have hmem : plusEdgeAt G i ∈ plusEdgeList G := List.getElem_mem _
  rcases List.mem_append.mp hmem with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨e, he, heq⟩
    left
    exact ⟨e.1, e.2, ((mem_edgeList_iff G).mp he).2, heq.symm⟩
  · right
    rcases List.mem_cons.mp h2 with h | h
    · exact h
    · cases h

theorem mem_plusEdgeList_iff_exists_idx {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    {e : (Fin n ⊕ Bool) × (Fin n ⊕ Bool)} :
    e ∈ plusEdgeList G ↔ ∃ i : Fin ((edgeList G).length + 1), plusEdgeAt G i = e := by
  constructor
  · intro h
    rcases List.mem_iff_getElem.mp h with ⟨idx, hlt, heq⟩
    have hlt' : idx < (edgeList G).length + 1 := by rw [← plusEdgeList_length]; exact hlt
    exact ⟨⟨idx, hlt'⟩, heq⟩
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _

/-- Vertex type of the linear-size gadget H(2 G_+) for β^e_IR:
    - Sum.inl (c, v): vertex v of copy c ∈ {false, true} of G_+ (2(n + 2) vertices, forming a clique)
    - Sum.inr (c, i, false): vertex a_{c,i} for edge i of copy c of G_+
    - Sum.inr (c, i, true): pendant vertex b_{c,i} adjacent only to a_{c,i}.
    Total order: 2n + 4m + 8. -/
abbrev EdgeGadgetV (n m : Nat) := (Bool × (Fin n ⊕ Bool)) ⊕ (Bool × Fin (m + 1) × Bool)

/-- Linear-size graph gadget H(2 G_+) for β^e_IR. -/
def edgeIrredGadget {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] :
    SimpleGraph (EdgeGadgetV n (edgeList G).length) where
  adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => x ≠ y
    | Sum.inr (c₁, i₁, false), Sum.inr (c₂, i₂, true) => c₁ = c₂ ∧ i₁ = i₂
    | Sum.inr (c₁, i₁, true), Sum.inr (c₂, i₂, false) => c₁ = c₂ ∧ i₁ = i₂
    | Sum.inl (c₁, x), Sum.inr (c₂, i, false) =>
        c₁ = c₂ ∧ (x = (plusEdgeAt G i).1 ∨ x = (plusEdgeAt G i).2)
    | Sum.inr (c₂, i, false), Sum.inl (c₁, x) =>
        c₁ = c₂ ∧ (x = (plusEdgeAt G i).1 ∨ x = (plusEdgeAt G i).2)
    | _, _ => False
  symm u v h := by
    cases u with
    | inl x =>
      cases v with
      | inl y => exact Ne.symm h
      | inr t =>
        rcases t with ⟨c₂, i, b⟩
        cases b <;> exact h
    | inr t =>
      rcases t with ⟨c₁, i₁, b₁⟩
      cases v with
      | inl y =>
        cases b₁ <;> exact h
      | inr t₂ =>
        rcases t₂ with ⟨c₂, i₂, b₂⟩
        cases b₁ <;> cases b₂
        · exact h
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact h
  loopless u h := by
    cases u with
    | inl x => exact h rfl
    | inr t =>
      rcases t with ⟨c, i, b⟩
      cases b <;> exact h

/-- Complete Nodup list of all vertices of Fin n ⊕ Bool (length n + 2). -/
def allVPlus (n : Nat) : List (Fin n ⊕ Bool) :=
  (List.finRange n).map Sum.inl ++ [Sum.inr false, Sum.inr true]

theorem allVPlus_length (n : Nat) : (allVPlus n).length = n + 2 := by
  simp [allVPlus]

theorem mem_allVPlus (n : Nat) (v : Fin n ⊕ Bool) : v ∈ allVPlus n := by
  cases v with
  | inl x =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
  | inr b =>
    cases b
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem allVPlus_nodup (n : Nat) : (allVPlus n).Nodup := by
  unfold allVPlus
  rw [List.nodup_append]
  refine ⟨nodup_map_of_inj (List.nodup_finRange n) (fun _ _ _ _ h => Sum.inl.inj h), ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_nil⟩
    · intro h; rcases List.mem_cons.mp h with h1 | h2; cases h1; cases h2
    · intro h; cases h
  · intro x hx y hy heq
    subst heq
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_cons.mp hy with h1 | h2
    · cases h1
    · rcases List.mem_cons.mp h2 with h3 | h4
      · cases h3
      · cases h4

/-- Complete Nodup list of all vertices of EdgeGadgetV n m (length 2n + 4m + 8). -/
def allEdgeGadgetV (n m : Nat) : List (EdgeGadgetV n m) :=
  (allVPlus n).map (fun v => Sum.inl (false, v)) ++
  (allVPlus n).map (fun v => Sum.inl (true, v)) ++
  (List.finRange (m + 1)).map (fun i => Sum.inr (false, i, false)) ++
  (List.finRange (m + 1)).map (fun i => Sum.inr (false, i, true)) ++
  (List.finRange (m + 1)).map (fun i => Sum.inr (true, i, false)) ++
  (List.finRange (m + 1)).map (fun i => Sum.inr (true, i, true))

theorem allEdgeGadgetV_length (n m : Nat) :
    (allEdgeGadgetV n m).length = 2 * n + 4 * m + 8 := by
  simp only [allEdgeGadgetV, List.length_append, List.length_map, allVPlus_length, List.length_finRange]
  omega

theorem mem_allEdgeGadgetV (n m : Nat) (w : EdgeGadgetV n m) : w ∈ allEdgeGadgetV n m := by
  unfold allEdgeGadgetV
  cases w with
  | inl p =>
    rcases p with ⟨c, v⟩
    cases c
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨v, mem_allVPlus n v, rfl⟩
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨v, mem_allVPlus n v, rfl⟩
  | inr t =>
    rcases t with ⟨c, i, b⟩
    cases c <;> cases b
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem allEdgeGadgetV_nodup (n m : Nat) : (allEdgeGadgetV n m).Nodup := by
  have h1 : ((allVPlus n).map (fun v => (Sum.inl (false, v) : EdgeGadgetV n m))).Nodup :=
    nodup_map_of_inj (allVPlus_nodup n) (fun _ _ _ _ h => by injection h with h'; injection h')
  have h2 : ((allVPlus n).map (fun v => (Sum.inl (true, v) : EdgeGadgetV n m))).Nodup :=
    nodup_map_of_inj (allVPlus_nodup n) (fun _ _ _ _ h => by injection h with h'; injection h')
  have h3 : ((List.finRange (m + 1)).map (fun i => (Sum.inr (false, i, false) : EdgeGadgetV n m))).Nodup :=
    nodup_map_of_inj (List.nodup_finRange (m + 1)) (fun _ _ _ _ h => by
      injection h with h'; injection h' with _ h''; injection h'')
  have h4 : ((List.finRange (m + 1)).map (fun i => (Sum.inr (false, i, true) : EdgeGadgetV n m))).Nodup :=
    nodup_map_of_inj (List.nodup_finRange (m + 1)) (fun _ _ _ _ h => by
      injection h with h'; injection h' with _ h''; injection h'')
  have h5 : ((List.finRange (m + 1)).map (fun i => (Sum.inr (true, i, false) : EdgeGadgetV n m))).Nodup :=
    nodup_map_of_inj (List.nodup_finRange (m + 1)) (fun _ _ _ _ h => by
      injection h with h'; injection h' with _ h''; injection h'')
  have h6 : ((List.finRange (m + 1)).map (fun i => (Sum.inr (true, i, true) : EdgeGadgetV n m))).Nodup :=
    nodup_map_of_inj (List.nodup_finRange (m + 1)) (fun _ _ _ _ h => by
      injection h with h'; injection h' with _ h''; injection h'')
  unfold allEdgeGadgetV
  repeat rw [List.nodup_append]
  refine ⟨⟨⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩, h5, ?_⟩, h6, ?_⟩
  · intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, h⟩; cases h
  · intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with h | h <;> (rcases List.mem_map.mp h with ⟨_, _, hh⟩; cases hh)
  · intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (rcases List.mem_map.mp h' with ⟨_, _, hh⟩; cases hh)
    · rcases List.mem_map.mp h with ⟨_, _, hh⟩; cases hh
  · intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h' | h'
      · rcases List.mem_append.mp h' with h'' | h'' <;> (rcases List.mem_map.mp h'' with ⟨_, _, hh⟩; cases hh)
      · rcases List.mem_map.mp h' with ⟨_, _, hh⟩; cases hh
    · rcases List.mem_map.mp h with ⟨_, _, hh⟩; cases hh
  · intro x hx y hy heq; subst heq
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h' | h'
      · rcases List.mem_append.mp h' with h'' | h''
        · rcases List.mem_append.mp h'' with h''' | h''' <;> (rcases List.mem_map.mp h''' with ⟨_, _, hh⟩; cases hh)
        · rcases List.mem_map.mp h'' with ⟨_, _, hh⟩; cases hh
      · rcases List.mem_map.mp h' with ⟨_, _, hh⟩; cases hh
    · rcases List.mem_map.mp h with ⟨_, _, hh⟩; cases hh

/-- Theorem 9: Exact linear-size polynomial-time Karp reduction from Maximum Independent Set
    to Edge-Irredundant Matching (β^e_IR):
    HasIndepSet G k ↔ HasEdgeIrredMatching (edgeIrredGadget G) (k + 2 * (edgeList G).length + 3).
    Order of the target graph: 2n + 4m + 8. -/
theorem karp_reduction_beta_e_IR {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] (k : Nat) :
    HasIndepSet G k ↔ HasEdgeIrredMatching (edgeIrredGadget G) (k + 2 * (edgeList G).length + 3) := by
  let m := (edgeList G).length
  constructor
  · -- Forward: independent set S of size k → edge-irredundant matching M of size k + 2m + 3
    rintro ⟨S, ⟨hSnd, hSind⟩, hSlen⟩
    let Iplus : List (Fin n ⊕ Bool) := Sum.inr false :: S.map Sum.inl
    have hIplus_nd : Iplus.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_of_inj hSnd (fun _ _ _ _ h => Sum.inl.inj h)⟩
      intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
    let MV : List (EdgeGadgetV n m × EdgeGadgetV n m) :=
      Iplus.map (fun v => (Sum.inl (false, v), Sum.inl (true, v)))
    let ME0 : List (EdgeGadgetV n m × EdgeGadgetV n m) :=
      (List.finRange (m + 1)).map (fun i => (Sum.inr (false, i, false), Sum.inr (false, i, true)))
    let ME1 : List (EdgeGadgetV n m × EdgeGadgetV n m) :=
      (List.finRange (m + 1)).map (fun i => (Sum.inr (true, i, false), Sum.inr (true, i, true)))
    let M := MV ++ ME0 ++ ME1
    have hM_len : M.length = k + 2 * m + 3 := by
      simp only [M, MV, ME0, ME1, Iplus, List.length_append, List.length_map, List.length_cons,
        List.length_finRange, hSlen]
      omega
    have hMV_verts_nd : (verts MV).Nodup := by
      suffices ∀ (l : List (Fin n ⊕ Bool)), l.Nodup →
          (verts (l.map (fun v => ((Sum.inl (false, v) : EdgeGadgetV n m), Sum.inl (true, v))))).Nodup by
        exact this Iplus hIplus_nd
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons v tl ih =>
        have ⟨hv, htl⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, verts_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih htl⟩
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · rcases mem_verts_iff.mp h2 with ⟨e, he, hve⟩
            rcases List.mem_map.mp he with ⟨v', hv', rfl⟩
            rcases hve with h | h
            · injection h with h'; injection h' with _ h''; exact hv (h'' ▸ hv')
            · cases h
        · intro hm
          rcases mem_verts_iff.mp hm with ⟨e, he, hve⟩
          rcases List.mem_map.mp he with ⟨v', hv', rfl⟩
          rcases hve with h | h
          · cases h
          · injection h with h'; injection h' with _ h''; exact hv (h'' ▸ hv')
    have hME_verts_nd : ∀ c : Bool,
        (verts ((List.finRange (m + 1)).map (fun i =>
          ((Sum.inr (c, i, false) : EdgeGadgetV n m), Sum.inr (c, i, true))))).Nodup := by
      intro c
      suffices ∀ (l : List (Fin (m + 1))), l.Nodup →
          (verts (l.map (fun i => ((Sum.inr (c, i, false) : EdgeGadgetV n m), Sum.inr (c, i, true))))).Nodup by
        exact this (List.finRange (m + 1)) (List.nodup_finRange (m + 1))
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons i tl ih =>
        have ⟨hi, htl⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, verts_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih htl⟩
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · rcases mem_verts_iff.mp h2 with ⟨e, he, hve⟩
            rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
            rcases hve with h | h
            · injection h with h'; injection h' with _ h''; injection h'' with h''' _
              exact hi (h''' ▸ hj)
            · cases h
        · intro hm
          rcases mem_verts_iff.mp hm with ⟨e, he, hve⟩
          rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
          rcases hve with h | h
          · cases h
          · injection h with h'; injection h' with _ h''; injection h'' with h''' _
            exact hi (h''' ▸ hj)
    have hM_verts_nd : (verts M).Nodup := by
      simp only [M, verts_append]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hMV_verts_nd, hME_verts_nd false, ?_⟩, hME_verts_nd true, ?_⟩
      · intro x hx y hy heq; subst heq
        rcases mem_verts_iff.mp hx with ⟨e₁, he₁, hxe₁⟩
        rcases List.mem_map.mp he₁ with ⟨_, _, rfl⟩
        rcases mem_verts_iff.mp hy with ⟨e₂, he₂, hxe₂⟩
        rcases List.mem_map.mp he₂ with ⟨_, _, rfl⟩
        rcases hxe₁ with rfl | rfl <;> rcases hxe₂ with h | h <;> cases h
      · intro x hx y hy heq; subst heq
        rcases mem_verts_iff.mp hy with ⟨e₂, he₂, hxe₂⟩
        rcases List.mem_map.mp he₂ with ⟨_, _, rfl⟩
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases mem_verts_iff.mp hx1 with ⟨e₁, he₁, hxe₁⟩
          rcases List.mem_map.mp he₁ with ⟨_, _, rfl⟩
          rcases hxe₁ with rfl | rfl <;> rcases hxe₂ with h | h <;> cases h
        · rcases mem_verts_iff.mp hx2 with ⟨e₁, he₁, hxe₁⟩
          rcases List.mem_map.mp he₁ with ⟨_, _, rfl⟩
          rcases hxe₁ with rfl | rfl <;> rcases hxe₂ with h | h <;> cases h
    have hM_match : IsMatching (edgeIrredGadget G) M := by
      refine ⟨?_, hM_verts_nd⟩
      intro e he
      rcases List.mem_append.mp he with he1 | he2
      · rcases List.mem_append.mp he1 with hmv | hme0
        · rcases List.mem_map.mp hmv with ⟨v, _, rfl⟩
          intro h; cases h
        · rcases List.mem_map.mp hme0 with ⟨i, _, rfl⟩
          exact ⟨rfl, rfl⟩
      · rcases List.mem_map.mp he2 with ⟨i, _, rfl⟩
        exact ⟨rfl, rfl⟩
    have h_not_in_verts : ∀ (c : Bool) (v : Fin n ⊕ Bool),
        v ∉ Iplus → (Sum.inl (c, v) : EdgeGadgetV n m) ∉ verts M := by
      intro c v hvnot hm
      rcases mem_verts_iff.mp hm with ⟨e, he, hve⟩
      rcases List.mem_append.mp he with he1 | he2
      · rcases List.mem_append.mp he1 with hmv | hme0
        · rcases List.mem_map.mp hmv with ⟨v', hv', rfl⟩
          rcases hve with h | h <;> (injection h with h'; injection h' with _ h''; exact hvnot (h'' ▸ hv'))
        · rcases List.mem_map.mp hme0 with ⟨_, _, rfl⟩
          rcases hve with h | h <;> cases h
      · rcases List.mem_map.mp he2 with ⟨_, _, rfl⟩
        rcases hve with h | h <;> cases h
    have h_q_not_Iplus : (Sum.inr true : Fin n ⊕ Bool) ∉ Iplus := by
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · cases h1
      · rcases List.mem_map.mp h2 with ⟨_, _, h⟩; cases h
    refine ⟨M, ?_, hM_len⟩
    rw [edge_irred_iff_ext_neighbor]
    refine ⟨hM_match, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he1 | he2
    · rcases List.mem_append.mp he1 with hmv | hme0
      · rcases List.mem_map.mp hmv with ⟨v, hv, rfl⟩
        refine ⟨Sum.inl (false, Sum.inr true), h_not_in_verts false (Sum.inr true) h_q_not_Iplus, Or.inl ?_⟩
        intro h; injection h with _ h'; exact h_q_not_Iplus (h' ▸ hv)
      · rcases List.mem_map.mp hme0 with ⟨i, _, rfl⟩
        rcases plusEdgeAt_spec G i with ⟨u, v, hadj, hi⟩ | hi
        · by_cases huS : u ∈ S
          · have hvS : v ∉ S := fun hv => hSind u huS v hv hadj
            have hvI : (Sum.inl v : Fin n ⊕ Bool) ∉ Iplus := by
              intro hm; rcases List.mem_cons.mp hm with h1 | h2
              · cases h1
              · rcases List.mem_map.mp h2 with ⟨w, hw, h⟩; exact hvS ((Sum.inl.inj h) ▸ hw)
            refine ⟨Sum.inl (false, Sum.inl v), h_not_in_verts false (Sum.inl v) hvI, Or.inl ?_⟩
            exact ⟨rfl, Or.inr (by rw [hi])⟩
          · have huI : (Sum.inl u : Fin n ⊕ Bool) ∉ Iplus := by
              intro hm; rcases List.mem_cons.mp hm with h1 | h2
              · cases h1
              · rcases List.mem_map.mp h2 with ⟨w, hw, h⟩; exact huS ((Sum.inl.inj h) ▸ hw)
            refine ⟨Sum.inl (false, Sum.inl u), h_not_in_verts false (Sum.inl u) huI, Or.inl ?_⟩
            exact ⟨rfl, Or.inl (by rw [hi])⟩
        · refine ⟨Sum.inl (false, Sum.inr true), h_not_in_verts false (Sum.inr true) h_q_not_Iplus, Or.inl ?_⟩
          exact ⟨rfl, Or.inr (by rw [hi])⟩
    · rcases List.mem_map.mp he2 with ⟨i, _, rfl⟩
      rcases plusEdgeAt_spec G i with ⟨u, v, hadj, hi⟩ | hi
      · by_cases huS : u ∈ S
        · have hvS : v ∉ S := fun hv => hSind u huS v hv hadj
          have hvI : (Sum.inl v : Fin n ⊕ Bool) ∉ Iplus := by
            intro hm; rcases List.mem_cons.mp hm with h1 | h2
            · cases h1
            · rcases List.mem_map.mp h2 with ⟨w, hw, h⟩; exact hvS ((Sum.inl.inj h) ▸ hw)
          refine ⟨Sum.inl (true, Sum.inl v), h_not_in_verts true (Sum.inl v) hvI, Or.inl ?_⟩
          exact ⟨rfl, Or.inr (by rw [hi])⟩
        · have huI : (Sum.inl u : Fin n ⊕ Bool) ∉ Iplus := by
            intro hm; rcases List.mem_cons.mp hm with h1 | h2
            · cases h1
            · rcases List.mem_map.mp h2 with ⟨w, hw, h⟩; exact huS ((Sum.inl.inj h) ▸ hw)
          refine ⟨Sum.inl (true, Sum.inl u), h_not_in_verts true (Sum.inl u) huI, Or.inl ?_⟩
          exact ⟨rfl, Or.inl (by rw [hi])⟩
      · refine ⟨Sum.inl (true, Sum.inr true), h_not_in_verts true (Sum.inr true) h_q_not_Iplus, Or.inl ?_⟩
        exact ⟨rfl, Or.inr (by rw [hi])⟩
  · -- Backward: edge-irredundant matching M of size k + 2m + 3 → independent set of size k
    rintro ⟨M, hEI, hMlen⟩
    rcases (edge_irred_iff_ext_neighbor (edgeIrredGadget G) M).mp hEI with ⟨hM, hExt⟩
    let U : List (EdgeGadgetV n m) := (allEdgeGadgetV n m).filter (fun w => decide (w ∉ verts M))
    have hU_nd : U.Nodup := nodup_filter _ (allEdgeGadgetV_nodup n m)
    have hU_mem_iff : ∀ w, w ∈ U ↔ w ∉ verts M := by
      intro w
      simp only [U, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨mem_allEdgeGadgetV n m w, h⟩⟩
    have hU_len : U.length + 2 * k = 2 * n + 2 := by
      have htot := filter_length_add_not (fun w => decide (w ∈ verts M)) (allEdgeGadgetV n m)
      have hsat : ((allEdgeGadgetV n m).filter (fun w => decide (w ∈ verts M))).length = (verts M).length := by
        have h1 : ((allEdgeGadgetV n m).filter (fun w => decide (w ∈ verts M))).length ≤ (verts M).length := by
          apply nodup_length_le_of_subset _ _ (nodup_filter _ (allEdgeGadgetV_nodup n m))
          intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
        have h2 : (verts M).length ≤ ((allEdgeGadgetV n m).filter (fun w => decide (w ∈ verts M))).length := by
          apply nodup_length_le_of_subset _ _ hM.2
          intro x hx; exact List.mem_filter.mpr ⟨mem_allEdgeGadgetV n m x, decide_eq_true hx⟩
        omega
      have hU_eq : ((allEdgeGadgetV n m).filter (fun w => !decide (w ∈ verts M))).length = U.length := rfl
      rw [allEdgeGadgetV_length, hsat, hU_eq, verts_length, hMlen] at htot
      omega
    -- Split U into copy-c vertex part UV c and copy-c edge-gadget part UE c
    let UV : Bool → List (Fin n ⊕ Bool) := fun c =>
      (allVPlus n).filter (fun v => decide ((Sum.inl (c, v) : EdgeGadgetV n m) ∈ U))
    let UE : Bool → List (Fin (m + 1)) := fun c =>
      (List.finRange (m + 1)).filter (fun i =>
        decide ((Sum.inr (c, i, false) : EdgeGadgetV n m) ∈ U ∨
                (Sum.inr (c, i, true) : EdgeGadgetV n m) ∈ U))
    have hUV_UE_sum : (UV false).length + (UV true).length + (UE false).length + (UE true).length ≤ U.length := by
      let pickE : Bool → Fin (m + 1) → EdgeGadgetV n m := fun c i =>
        if (Sum.inr (c, i, false) : EdgeGadgetV n m) ∈ U then Sum.inr (c, i, false) else Sum.inr (c, i, true)
      let L1 : List (EdgeGadgetV n m) := (UV false).map (fun v => Sum.inl (false, v))
      let L2 : List (EdgeGadgetV n m) := (UV true).map (fun v => Sum.inl (true, v))
      let L3 : List (EdgeGadgetV n m) := (UE false).map (pickE false)
      let L4 : List (EdgeGadgetV n m) := (UE true).map (pickE true)
      have hL1_nd : L1.Nodup :=
        nodup_map_of_inj (nodup_filter _ (allVPlus_nodup n)) (fun _ _ _ _ h => by injection h with h'; injection h')
      have hL2_nd : L2.Nodup :=
        nodup_map_of_inj (nodup_filter _ (allVPlus_nodup n)) (fun _ _ _ _ h => by injection h with h'; injection h')
      have hpick_inj : ∀ c i₁ i₂, pickE c i₁ = pickE c i₂ → i₁ = i₂ := by
        intro c i₁ i₂ h
        dsimp only [pickE] at h
        split at h <;> split at h
        · injection h with h'; injection h' with _ h''; injection h''
        · cases h
        · cases h
        · injection h with h'; injection h' with _ h''; injection h''
      have hL3_nd : L3.Nodup :=
        nodup_map_of_inj (nodup_filter _ (List.nodup_finRange (m + 1))) (fun _ _ _ _ h => hpick_inj false _ _ h)
      have hL4_nd : L4.Nodup :=
        nodup_map_of_inj (nodup_filter _ (List.nodup_finRange (m + 1))) (fun _ _ _ _ h => hpick_inj true _ _ h)
      have hpick_c : ∀ c i, ∃ b, pickE c i = Sum.inr (c, i, b) := by
        intro c i; dsimp only [pickE]; split
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      have hAll_nd : (L1 ++ L2 ++ L3 ++ L4).Nodup := by
        repeat rw [List.nodup_append]
        refine ⟨⟨⟨hL1_nd, hL2_nd, ?_⟩, hL3_nd, ?_⟩, hL4_nd, ?_⟩
        · intro x hx y hy heq; subst heq
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨_, _, h⟩; cases h
        · intro x hx y hy heq; subst heq
          rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
          rcases hpick_c false i with ⟨b, hb⟩; rw [hb] at hx
          rcases List.mem_append.mp hx with h | h <;> (rcases List.mem_map.mp h with ⟨_, _, hh⟩; cases hh)
        · intro x hx y hy heq; subst heq
          rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
          rcases hpick_c true i with ⟨b, hb⟩; rw [hb] at hx
          rcases List.mem_append.mp hx with h | h
          · rcases List.mem_append.mp h with h' | h' <;> (rcases List.mem_map.mp h' with ⟨_, _, hh⟩; cases hh)
          · rcases List.mem_map.mp h with ⟨j, _, hh⟩
            rcases hpick_c false j with ⟨b', hb'⟩; rw [hb'] at hh; cases hh
      have hAll_sub : ∀ x ∈ L1 ++ L2 ++ L3 ++ L4, x ∈ U := by
        intro x hx
        rcases List.mem_append.mp hx with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨v, hv, rfl⟩
              exact of_decide_eq_true (List.mem_filter.mp hv).2
            · rcases List.mem_map.mp h2 with ⟨v, hv, rfl⟩
              exact of_decide_eq_true (List.mem_filter.mp hv).2
          · rcases List.mem_map.mp h3 with ⟨i, hi, rfl⟩
            have hor := of_decide_eq_true (List.mem_filter.mp hi).2
            dsimp only [pickE]
            split
            · assumption
            · rcases hor with h | h; exact absurd h (by assumption); exact h
        · rcases List.mem_map.mp h4 with ⟨i, hi, rfl⟩
          have hor := of_decide_eq_true (List.mem_filter.mp hi).2
          dsimp only [pickE]
          split
          · assumption
          · rcases hor with h | h; exact absurd h (by assumption); exact h
      have hle := nodup_length_le_of_subset _ U hAll_nd hAll_sub
      simp only [L1, L2, L3, L4, List.length_append, List.length_map] at hle
      exact hle
    -- For each copy c, construct a vertex cover C c of G_+
    let C : Bool → List (Fin n ⊕ Bool) := fun c =>
      (allVPlus n).filter (fun v =>
        decide (v ∈ UV c ∨ ∃ i ∈ UE c, (plusEdgeAt G i).1 = v))
    have hC_nd : ∀ c, (C c).Nodup := fun c => nodup_filter _ (allVPlus_nodup n)
    have hC_len : ∀ c, (C c).length ≤ (UV c).length + (UE c).length := by
      intro c
      have hle := nodup_length_le_of_subset (C c)
        (UV c ++ (UE c).map (fun i => (plusEdgeAt G i).1)) (hC_nd c) (by
          intro v hv
          rcases of_decide_eq_true (List.mem_filter.mp hv).2 with h1 | ⟨i, hi, rfl⟩
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
      rw [List.length_append, List.length_map] at hle
      exact hle
    -- Key property: C c covers every edge i of G_+!
    have hC_covers : ∀ (c : Bool) (i : Fin (m + 1)),
        (plusEdgeAt G i).1 ∈ C c ∨ (plusEdgeAt G i).2 ∈ C c := by
      intro c i
      by_cases hiU : i ∈ UE c
      · left
        exact List.mem_filter.mpr ⟨mem_allVPlus n _, decide_eq_true (Or.inr ⟨i, hiU, rfl⟩)⟩
      · -- Neither a_{c,i} nor b_{c,i} is in U, so both are in verts M!
        have ha_mem : (Sum.inr (c, i, false) : EdgeGadgetV n m) ∈ verts M := by
          apply Classical.byContradiction
          intro ha_not
          apply hiU
          exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (Or.inl ((hU_mem_iff _).mpr ha_not))⟩
        have hb_mem : (Sum.inr (c, i, true) : EdgeGadgetV n m) ∈ verts M := by
          apply Classical.byContradiction
          intro hb_not
          apply hiU
          exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (Or.inr ((hU_mem_iff _).mpr hb_not))⟩
        -- Since b_{c,i}'s only neighbor is a_{c,i}, the edge (a_{c,i}, b_{c,i}) or (b_{c,i}, a_{c,i}) is in M!
        rcases mem_verts_iff.mp hb_mem with ⟨e, he, hbe⟩
        have hadj_e := hM.1 e he
        have he_pair : (e.1 = Sum.inr (c, i, true) ∧ e.2 = Sum.inr (c, i, false)) ∨
                       (e.1 = Sum.inr (c, i, false) ∧ e.2 = Sum.inr (c, i, true)) := by
          rcases hbe with hb1 | hb2
          · left
            refine ⟨hb1.symm, ?_⟩
            rw [← hb1] at hadj_e
            cases he2 : e.2 with
            | inl _ => rw [he2] at hadj_e; exact False.elim hadj_e
            | inr t =>
              rcases t with ⟨c', i', b'⟩
              cases b' with
              | true => rw [he2] at hadj_e; exact False.elim hadj_e
              | false =>
                rw [he2] at hadj_e
                rw [← hadj_e.1, ← hadj_e.2]
          · right
            refine ⟨?_, hb2.symm⟩
            rw [← hb2] at hadj_e
            cases he1 : e.1 with
            | inl _ => rw [he1] at hadj_e; exact False.elim hadj_e
            | inr t =>
              rcases t with ⟨c', i', b'⟩
              cases b' with
              | true => rw [he1] at hadj_e; exact False.elim hadj_e
              | false =>
                rw [he1] at hadj_e
                rw [hadj_e.1, hadj_e.2]
        -- By edge-irredundancy, e has a neighbor w ∉ verts M
        rcases hExt e he with ⟨w, hw_not, hadj_w⟩
        have ha_adj_w : (edgeIrredGadget G).adj (Sum.inr (c, i, false)) w := by
          have hb_no_ext : ¬ (edgeIrredGadget G).adj (Sum.inr (c, i, true)) w := by
            intro hbw
            cases hw' : w with
            | inl _ => rw [hw'] at hbw; exact False.elim hbw
            | inr t =>
              rcases t with ⟨c', i', b'⟩
              cases b' with
              | true => rw [hw'] at hbw; exact False.elim hbw
              | false =>
                rw [hw'] at hbw
                have hweq : w = Sum.inr (c, i, false) := by rw [hw', ← hbw.1, ← hbw.2]
                exact hw_not (hweq ▸ ha_mem)
          rcases he_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hadj_w with h | h
          · rw [h1] at h; exact False.elim (hb_no_ext h)
          · rw [h2] at h; exact h
          · rw [h1] at h; exact h
          · rw [h2] at h; exact False.elim (hb_no_ext h)
        -- The only neighbors of a_{c,i} outside verts M are Sum.inl (c, (plusEdgeAt G i).1/2)
        cases hw' : w with
        | inr t =>
          exfalso
          rcases t with ⟨c', i', b'⟩
          cases b' with
          | false => rw [hw'] at ha_adj_w; exact False.elim ha_adj_w
          | true =>
            rw [hw'] at ha_adj_w
            have hweq : w = Sum.inr (c, i, true) := by rw [hw', ← ha_adj_w.1, ← ha_adj_w.2]
            exact hw_not (hweq ▸ hb_mem)
        | inl p =>
          rcases p with ⟨c', v⟩
          rw [hw'] at ha_adj_w
          rcases ha_adj_w with ⟨hcc, hv1 | hv2⟩
          · left
            have hvU : v ∈ UV c := List.mem_filter.mpr ⟨mem_allVPlus n v,
              decide_eq_true ((hU_mem_iff _).mpr (by rw [← hcc, ← hw']; exact hw_not))⟩
            rw [← hv1]
            exact List.mem_filter.mpr ⟨mem_allVPlus n v, decide_eq_true (Or.inl hvU)⟩
          · right
            have hvU : v ∈ UV c := List.mem_filter.mpr ⟨mem_allVPlus n v,
              decide_eq_true ((hU_mem_iff _).mpr (by rw [← hcc, ← hw']; exact hw_not))⟩
            rw [← hv2]
            exact List.mem_filter.mpr ⟨mem_allVPlus n v, decide_eq_true (Or.inl hvU)⟩
    -- By pigeonhole, one of C false, C true has length ≤ n + 1 - k
    have hC_sum : (C false).length + (C true).length ≤ U.length := by
      have h1 := hC_len false
      have h2 := hC_len true
      omega
    have hex_c : ∃ c : Bool, (C c).length + k ≤ n + 1 := by
      by_cases h : (C false).length + k ≤ n + 1
      · exact ⟨false, h⟩
      · exact ⟨true, by omega⟩
    rcases hex_c with ⟨c, hCc_le⟩
    -- Since C c covers the extra K_2 edge (Sum.inr false, Sum.inr true), at least one of them is in C c
    have hex_bool : (Sum.inr false : Fin n ⊕ Bool) ∈ C c ∨ (Sum.inr true : Fin n ⊕ Bool) ∈ C c := by
      have hcov := hC_covers c ⟨m, Nat.lt_succ_self m⟩
      rw [plusEdgeAt_last G] at hcov
      exact hcov
    -- Extract the independent set I = {u ∈ Fin n | Sum.inl u ∉ C c}
    let I : List (Fin n) := (List.finRange n).filter (fun u => decide ((Sum.inl u : Fin n ⊕ Bool) ∉ C c))
    have hI_indep : IsIndepSet G I := by
      refine ⟨nodup_filter _ (List.nodup_finRange n), ?_⟩
      intro u hu v hv hadj
      have hu_not : (Sum.inl u : Fin n ⊕ Bool) ∉ C c := of_decide_eq_true (List.mem_filter.mp hu).2
      have hv_not : (Sum.inl v : Fin n ⊕ Bool) ∉ C c := of_decide_eq_true (List.mem_filter.mp hv).2
      rcases adj_mem_edgeList_or_swap G hadj with h1 | h2
      · have hmem : (Sum.inl u, Sum.inl v) ∈ plusEdgeList G :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(u, v), h1, rfl⟩)
        rcases (mem_plusEdgeList_iff_exists_idx G).mp hmem with ⟨i, hi⟩
        have hcov := hC_covers c i
        rw [hi] at hcov
        rcases hcov with h | h; exact hu_not h; exact hv_not h
      · have hmem : (Sum.inl v, Sum.inl u) ∈ plusEdgeList G :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(v, u), h2, rfl⟩)
        rcases (mem_plusEdgeList_iff_exists_idx G).mp hmem with ⟨i, hi⟩
        have hcov := hC_covers c i
        rw [hi] at hcov
        rcases hcov with h | h; exact hv_not h; exact hu_not h
    -- Count |I| ≥ k
    have hI_len : k ≤ I.length := by
      let C_inl : List (Fin n) := (List.finRange n).filter (fun u => decide ((Sum.inl u : Fin n ⊕ Bool) ∈ C c))
      have hsplit := filter_length_add_not (fun u : Fin n => decide ((Sum.inl u : Fin n ⊕ Bool) ∈ C c)) (List.finRange n)
      have hI_eq : ((List.finRange n).filter (fun u => !decide ((Sum.inl u : Fin n ⊕ Bool) ∈ C c))).length = I.length := by
        rfl
      rw [List.length_finRange, hI_eq] at hsplit
      change C_inl.length + I.length = n at hsplit
      -- C_inl mapped via Sum.inl, plus one witness from {Sum.inr false, Sum.inr true}, is a Nodup subset of C c
      have hCinl_lt : C_inl.length + 1 ≤ (C c).length := by
        have hCinl_nd : (C_inl.map (fun u => (Sum.inl u : Fin n ⊕ Bool))).Nodup :=
          nodup_map_of_inj (nodup_filter _ (List.nodup_finRange n)) (fun _ _ _ _ h => Sum.inl.inj h)
        rcases hex_bool with hb | hb
        · have hnd_cons : ((Sum.inr false : Fin n ⊕ Bool) :: C_inl.map Sum.inl).Nodup := by
            rw [List.nodup_cons]
            refine ⟨?_, hCinl_nd⟩
            intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
          have hle := nodup_length_le_of_subset _ (C c) hnd_cons (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hb
            · rcases List.mem_map.mp hx' with ⟨u, hu, rfl⟩
              exact of_decide_eq_true (List.mem_filter.mp hu).2)
          rw [List.length_cons, List.length_map] at hle
          exact hle
        · have hnd_cons : ((Sum.inr true : Fin n ⊕ Bool) :: C_inl.map Sum.inl).Nodup := by
            rw [List.nodup_cons]
            refine ⟨?_, hCinl_nd⟩
            intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
          have hle := nodup_length_le_of_subset _ (C c) hnd_cons (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hb
            · rcases List.mem_map.mp hx' with ⟨u, hu, rfl⟩
              exact of_decide_eq_true (List.mem_filter.mp hu).2)
          rw [List.length_cons, List.length_map] at hle
          exact hle
      omega
    exact indep_set_take hI_indep k hI_len

end IrredundantMatchings

/-! ## Section 6: Axiom Audit -/

#print axioms IrredundantMatchings.ext_private_nbr_iff
#print axioms IrredundantMatchings.edge_irred_iff_ext_neighbor
#print axioms IrredundantMatchings.vertex_irred_implies_edge_irred
#print axioms IrredundantMatchings.completeGraph_irred_separation
#print axioms IrredundantMatchings.splitFromBip_is_split
#print axioms IrredundantMatchings.bip_induced_matching_iff_split_vertex_irred
#print axioms IrredundantMatchings.karp_mis_to_bip_induced_matching
#print axioms IrredundantMatchings.karp_reduction_beta_v_IR
#print axioms IrredundantMatchings.karp_reduction_beta_e_IR


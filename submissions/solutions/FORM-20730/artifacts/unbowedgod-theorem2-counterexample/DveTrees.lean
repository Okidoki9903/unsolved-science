import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The characterization of the trees with `γ_dve = γ_2` in Mathematics 7 (2019) 1010 is false

Source: F. Miao, W. Fan, M. Chellali, R. Khoeilar, S. M. Sheikholeslami, M. Soroudi,
"On Two Open Problems on Double Vertex-Edge Domination in Graphs", Mathematics 2019, 7, 1010.

Theorem 2 of the paper states that a tree `T` of order at least 2 satisfies
`γ_2(T) = γ_dve(T)` if and only if `T` belongs to the family `𝓕` of Section 3. This file defines
`𝓕` (`Fam`) and proves that the tree `Tc` on 18 vertices satisfies `γ_2 = γ_dve = 10` but does not
belong to `𝓕` (`theorem2_false`).

`Tc` consists of two adjacent vertices `0` and `1`, each of which carries one pendant path with
three vertices and one pendant path with five vertices.
-/

open SimpleGraph

namespace DveTrees

variable {V W : Type}

/-! ### Double vertex-edge domination and 2-domination -/

/-- `v` ve-dominates the edge `ab`: the edge is incident with a vertex of `N[v]`. -/
def VeDom (G : SimpleGraph V) (v a b : V) : Prop := (v = a ∨ G.Adj v a) ∨ (v = b ∨ G.Adj v b)

/-- Every edge is ve-dominated by at least two vertices of `S`. -/
def IsDve (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a b, G.Adj a b → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ VeDom G x a b ∧ VeDom G y a b

/-- Every vertex outside `S` has at least two neighbours in `S`. -/
def IsTwoDom (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj v x ∧ G.Adj v y

/-- Definition 1: `S` is almost dve-dominating with respect to `u`. -/
def IsAlmost (G : SimpleGraph V) (u : V) (S : Finset V) : Prop :=
  ∀ a b, G.Adj a b →
    (a ≠ u → b ≠ u → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ VeDom G x a b ∧ VeDom G y a b) ∧
    ((a = u ∨ b = u) → ∃ x ∈ S, VeDom G x a b)

/-- `γ_dve(G)`. -/
noncomputable def dveNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsDve G S ∧ S.card = k}

/-- `γ_2(G)`. -/
noncomputable def twoNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsTwoDom G S ∧ S.card = k}

/-- `γ_dve(G; u)`. -/
noncomputable def almostNum (G : SimpleGraph V) (u : V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsAlmost G u S ∧ S.card = k}

/-- `u ∈ W_G^1`. -/
def W1 (G : SimpleGraph V) (u : V) : Prop := almostNum G u = dveNum G

/-- `u ∈ W_G^3`: some `γ_2(G)`-set contains `u`. -/
def W3 (G : SimpleGraph V) (u : V) : Prop :=
  ∃ S : Finset V, IsTwoDom G S ∧ S.card = twoNum G ∧ u ∈ S

/-- `u ∈ W_G^4` as it is used in the paper: no `γ_dve(G)`-set contains `u`. -/
def W4 (G : SimpleGraph V) (u : V) : Prop :=
  ¬ ∃ S : Finset V, IsDve G S ∧ S.card = dveNum G ∧ u ∈ S

/-- The printed Definition 2 omits minimality: no dve-dominating set contains `u`. This is a
stronger condition, so it defines a smaller family. -/
def W4printed (G : SimpleGraph V) (u : V) : Prop := ¬ ∃ S : Finset V, IsDve G S ∧ u ∈ S

lemma W4printed.w4 {G : SimpleGraph V} {u : V} (h : W4printed G u) : W4 G u :=
  fun ⟨S, hS, _, hu⟩ => h ⟨S, hS, hu⟩

/-! ### The family `𝓕` -/

/-- The graph obtained from `G` and `K` by adding the edge `uw`. -/
def attach (G : SimpleGraph V) (u : V) (K : SimpleGraph W) (w : W) : SimpleGraph (V ⊕ W) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr i, Sum.inr j => K.Adj i j
    | Sum.inl a, Sum.inr j => a = u ∧ j = w
    | Sum.inr i, Sum.inl b => b = u ∧ i = w
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact (show G.Adj a b from h).symm
    · exact h
    · exact h
    · exact (show K.Adj a b from h).symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact G.loopless.irrefl a h
    · exact K.loopless.irrefl a h⟩

/-- There is a pendant path `u x₁ x₂` with `deg x₁ = 2` and `deg x₂ = 1`. -/
def Pend2 (G : SimpleGraph V) (u : V) : Prop :=
  ∃ x1 x2, G.Adj u x1 ∧ G.Adj x1 x2 ∧ x2 ≠ u ∧ (∀ z, G.Adj x1 z → z = u ∨ z = x2) ∧
    ∀ z, G.Adj x2 z → z = x1

/-- There is a pendant path `u x₁ x₂ x₃`. -/
def Pend3 (G : SimpleGraph V) (u : V) : Prop :=
  ∃ x1 x2 x3, G.Adj u x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ x2 ≠ u ∧ x3 ≠ x1 ∧
    (∀ z, G.Adj x1 z → z = u ∨ z = x2) ∧ (∀ z, G.Adj x2 z → z = x1 ∨ z = x3) ∧
    ∀ z, G.Adj x3 z → z = x2

/-- The graph `H_k`: the star `K_{1,k}` with every edge subdivided twice. `none` is the centre
`a`, and `some (i, 0)`, `some (i, 1)`, `some (i, 2)` are `a_i`, `b_i`, `c_i`. -/
def Hk (k : ℕ) : SimpleGraph (Option (Fin k × Fin 3)) where
  Adj
    | none, some (_, j) => j = 0
    | some (_, j), none => j = 0
    | some (i, j), some (i', j') => i = i' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨i, j⟩) h
    · exact h
    · rcases h.2 with h | h <;> omega⟩

/-- The family `𝓕` of Section 3: the trees obtained from `P₂` or `P₃` by Operations `𝓣₁, …, 𝓣₆`. -/
inductive Fam : ∀ (V : Type), SimpleGraph V → Prop
  | P2 : Fam (Fin 2) (pathGraph 2)
  | P3 : Fam (Fin 3) (pathGraph 3)
  | T1 {V : Type} {G : SimpleGraph V} (u : V) : Fam V G → Pend2 G u →
      Fam (V ⊕ Fin 2) (attach G u (pathGraph 2) 0)
  | T2 {V : Type} {G : SimpleGraph V} (u : V) : Fam V G → Pend2 G u →
      Fam (V ⊕ Fin 3) (attach G u (pathGraph 3) 0)
  | T3 {V : Type} {G : SimpleGraph V} (u : V) (k : ℕ) : Fam V G → 2 ≤ k →
      Fam (V ⊕ Option (Fin k × Fin 3)) (attach G u (Hk k) none)
  | T4 {V : Type} {G : SimpleGraph V} (u : V) : Fam V G → W1 G u → W4 G u →
      Fam (V ⊕ Fin 5) (attach G u (pathGraph 5) 1)
  | T5 {V : Type} {G : SimpleGraph V} (u : V) : Fam V G → W3 G u →
      Fam (V ⊕ Fin 4) (attach G u (pathGraph 4) 0)
  | T6 {V : Type} {G : SimpleGraph V} (u : V) : Fam V G → W4 G u → Pend3 G u →
      Fam (V ⊕ Fin 3) (attach G u (pathGraph 3) 1)

/-! ### The tree `Tc` -/

/-- Adjacency matrix of `Tc` as a bit mask (bit `18 a + b`). -/
def M : ℕ := 8544029625247026474549689368878157278784657048332660030301014059359664405094719733523024476144642

/-- Adjacency test. -/
def A (a b : Fin 18) : Bool := M.testBit (18 * a.val + b.val)

/-- Membership in the vertex set with bit mask `R`. -/
def mem (R : ℕ) (z : Fin 18) : Bool := R.testBit z.val

/-- The tree `Tc`: the edges are `01`, `12 23 34 45 56`, `17 78 89`, `0 10, 10 11, 11 12, 12 13,
13 14`, `0 15, 15 16, 16 17`. -/
def Tc : SimpleGraph (Fin 18) where
  Adj a b := A a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel Tc.Adj := fun a b => inferInstanceAs (Decidable (A a b = true))

/-- The edge list of `Tc`. -/
lemma Tc_adj : ∀ a b : Fin 18, Tc.Adj a b ↔
    (a, b) ∈ [((0 : Fin 18), (1 : Fin 18)), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (1, 7), (7, 8),
      (8, 9), (0, 10), (10, 11), (11, 12), (12, 13), (13, 14), (0, 15), (15, 16), (16, 17)] ∨
    (b, a) ∈ [((0 : Fin 18), (1 : Fin 18)), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (1, 7), (7, 8),
      (8, 9), (0, 10), (10, 11), (11, 12), (12, 13), (13, 14), (0, 15), (15, 16), (16, 17)] := by
  decide +kernel


instance (x a b : Fin 18) : Decidable (VeDom Tc x a b) := by
  unfold VeDom; infer_instance

/-! ### Counting -/

/-- Indicator of `S`. -/
def ind (S : Finset (Fin 18)) (x : Fin 18) : ℕ := if x ∈ S then 1 else 0

lemma ind_le (S : Finset (Fin 18)) (x : Fin 18) : ind S x ≤ 1 := by
  unfold ind; split_ifs <;> omega

lemma sum_ind_le (S B : Finset (Fin 18)) : ∑ x ∈ B, ind S x ≤ S.card := by
  unfold ind
  rw [← Finset.card_filter]
  exact Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2

lemma two_le (S B : Finset (Fin 18))
    (h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ B ∧ y ∈ B) : 2 ≤ ∑ x ∈ B, ind S x := by
  obtain ⟨x, hx, y, hy, hxy, hxB, hyB⟩ := h
  have hsub : ({x, y} : Finset (Fin 18)) ⊆ B := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hxB
    · rw [Finset.mem_singleton.1 hz]; exact hyB
  calc 2 = ∑ z ∈ ({x, y} : Finset (Fin 18)), ind S z := by
        rw [Finset.sum_pair hxy]; simp [ind, hx, hy]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- `S` is a dve-dominating set of the subgraph of `Tc` induced by the vertex set `R`. -/
def DveOn (R : ℕ) (S : Finset (Fin 18)) : Prop :=
  (∀ x ∈ S, mem R x = true) ∧ ∀ a b, mem R a = true → mem R b = true → A a b = true →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ VeDom Tc x a b ∧ VeDom Tc y a b

instance (R : ℕ) (S : Finset (Fin 18)) : Decidable (DveOn R S) := by
  unfold DveOn; infer_instance

lemma DveOn.two {R : ℕ} {S : Finset (Fin 18)} (h : DveOn R S) (a b : Fin 18)
    (B : Finset (Fin 18)) (hab : mem R a = true ∧ mem R b = true ∧ A a b = true)
    (hB : ∀ x, mem R x = true → VeDom Tc x a b → x ∈ B) : 2 ≤ ∑ x ∈ B, ind S x := by
  obtain ⟨x, hx, y, hy, hxy, hx', hy'⟩ := h.2 a b hab.1 hab.2.1 hab.2.2
  exact two_le S B ⟨x, hx, y, hy, hxy, hB x (h.1 x hx) hx', hB y (h.1 y hy) hy'⟩

/-- `γ_dve(Tc) ≥ 10`. -/
lemma lower18 (S : Finset (Fin 18)) (h : DveOn 262143 S) : 10 ≤ S.card := by
  have e1 := h.two 5 6 {4, 5, 6} (by decide +kernel) (by decide +kernel)
  have e2 := h.two 8 9 {7, 8, 9} (by decide +kernel) (by decide +kernel)
  have e3 := h.two 13 14 {12, 13, 14} (by decide +kernel) (by decide +kernel)
  have e4 := h.two 16 17 {15, 16, 17} (by decide +kernel) (by decide +kernel)
  have e5 := h.two 2 3 {1, 2, 3, 4} (by decide +kernel) (by decide +kernel)
  have e6 := h.two 10 11 {0, 10, 11, 12} (by decide +kernel) (by decide +kernel)
  have t := sum_ind_le S {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17}
  have l4 := ind_le S 4
  have l12 := ind_le S 12
  simp [Finset.sum_insert] at e1 e2 e3 e4 e5 e6 t
  omega

/-- The path on nine vertices `17 16 15 0 10 11 12 13 14` has `γ_dve ≥ 5`. -/
lemma lowerP9a (S : Finset (Fin 18)) (h : DveOn 261121 S) : 5 ≤ S.card := by
  have e3 := h.two 13 14 {12, 13, 14} (by decide +kernel) (by decide +kernel)
  have e4 := h.two 16 17 {15, 16, 17} (by decide +kernel) (by decide +kernel)
  have e6 := h.two 10 11 {0, 10, 11, 12} (by decide +kernel) (by decide +kernel)
  have t := sum_ind_le S {0, 10, 11, 12, 13, 14, 15, 16, 17}
  have l12 := ind_le S 12
  simp [Finset.sum_insert] at e3 e4 e6 t
  omega

lemma lowerP9b (S : Finset (Fin 18)) (h : DveOn 1022 S) : 5 ≤ S.card := by
  have e1 := h.two 5 6 {4, 5, 6} (by decide +kernel) (by decide +kernel)
  have e2 := h.two 8 9 {7, 8, 9} (by decide +kernel) (by decide +kernel)
  have e5 := h.two 2 3 {1, 2, 3, 4} (by decide +kernel) (by decide +kernel)
  have t := sum_ind_le S {1, 2, 3, 4, 5, 6, 7, 8, 9}
  have l4 := ind_le S 4
  simp [Finset.sum_insert] at e1 e2 e5 t
  omega

/-- The path on five vertices `10 0 15 16 17` has `γ_dve ≥ 3`. -/
lemma lowerP5a (S : Finset (Fin 18)) (h : DveOn 230401 S) : 3 ≤ S.card := by
  have e4 := h.two 16 17 {15, 16, 17} (by decide +kernel) (by decide +kernel)
  have e5 := h.two 0 10 {0, 10, 15} (by decide +kernel) (by decide +kernel)
  have t := sum_ind_le S {0, 10, 15, 16, 17}
  have l := ind_le S 15
  simp [Finset.sum_insert] at e4 e5 t
  omega

lemma lowerP5b (S : Finset (Fin 18)) (h : DveOn 902 S) : 3 ≤ S.card := by
  have e2 := h.two 8 9 {7, 8, 9} (by decide +kernel) (by decide +kernel)
  have e5 := h.two 1 2 {1, 2, 7} (by decide +kernel) (by decide +kernel)
  have t := sum_ind_le S {1, 2, 7, 8, 9}
  have l := ind_le S 7
  simp [Finset.sum_insert] at e2 e5 t
  omega

/-! ### `γ_2(Tc) = γ_dve(Tc) = 10` -/

/-- Observation 6: every 2-dominating set is a dve-dominating set. -/
lemma IsTwoDom.isDve {G : SimpleGraph V} {S : Finset V} (h : IsTwoDom G S) : IsDve G S := by
  intro a b hab
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · exact ⟨a, ha, b, hb, hab.ne, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := h b hb
      exact ⟨x, hx, y, hy, hxy, Or.inr (Or.inr h1.symm), Or.inr (Or.inr h2.symm)⟩
  · obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := h a ha
    exact ⟨x, hx, y, hy, hxy, Or.inl (Or.inr h1.symm), Or.inl (Or.inr h2.symm)⟩

lemma dve_ten {S : Finset (Fin 18)} (h : IsDve Tc S) : 10 ≤ S.card :=
  lower18 S ⟨fun x _ => (by decide +kernel : ∀ x : Fin 18, mem 262143 x = true) x, fun a b _ _ hab => h a b hab⟩

lemma twoDom_ten : IsTwoDom Tc {2, 4, 6, 7, 9, 10, 12, 14, 15, 17} := by
  have : ∀ v : Fin 18, v ∉ ({2, 4, 6, 7, 9, 10, 12, 14, 15, 17} : Finset (Fin 18)) →
      ∃ x ∈ ({2, 4, 6, 7, 9, 10, 12, 14, 15, 17} : Finset (Fin 18)),
      ∃ y ∈ ({2, 4, 6, 7, 9, 10, 12, 14, 15, 17} : Finset (Fin 18)),
        x ≠ y ∧ Tc.Adj v x ∧ Tc.Adj v y := by decide +kernel
  exact this

lemma twoNum_Tc : twoNum Tc = 10 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, twoDom_ten, by decide⟩
  · refine le_csInf ⟨_, _, twoDom_ten, rfl⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    exact dve_ten hS.isDve

lemma dveNum_Tc : dveNum Tc = 10 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, twoDom_ten.isDve, by decide⟩
  · refine le_csInf ⟨_, _, twoDom_ten.isDve, rfl⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    exact dve_ten hS

/-! ### Structure of the subtrees that occur -/

/-- The vertex sets `V(Tc)`, `V(Tc) ∖ {3,4,5,6}`, `V(Tc) ∖ {11,…,14}` and the complement of both. -/
def Bad : List ℕ := [262143, 262023, 231423, 231303]

/-- In the subtree on `R` the vertices `p, q` are the only possible neighbours of `x`. -/
def Cl (R : ℕ) (x p q : Fin 18) : Prop := ∀ z, mem R z = true → A z x = true → z = p ∨ z = q

instance (R : ℕ) (x p q : Fin 18) : Decidable (Cl R x p q) := by
  unfold Cl; infer_instance

/-- No vertex carries two pendant paths with two vertices. -/
lemma strT1 : ∀ R ∈ Bad, ∀ U, mem R U = true →
    ∀ X1, A U X1 = true → mem R X1 = true → ∀ X2, A X1 X2 = true → mem R X2 = true → X2 ≠ U →
    Cl R X1 U X2 → Cl R X2 X1 X1 →
    ∀ y0, A U y0 = true → mem R y0 = true → y0 ≠ X1 → ∀ y1, A y0 y1 = true → mem R y1 = true →
    y1 ≠ U → Cl R y0 U y1 → ¬ Cl R y1 y0 y0 := by
  decide +kernel

/-- No vertex carries a pendant path with two vertices and one with three vertices. -/
lemma strT2 : ∀ R ∈ Bad, ∀ U, mem R U = true →
    ∀ X1, A U X1 = true → mem R X1 = true → ∀ X2, A X1 X2 = true → mem R X2 = true → X2 ≠ U →
    Cl R X1 U X2 → Cl R X2 X1 X1 →
    ∀ y0, A U y0 = true → mem R y0 = true → y0 ≠ X1 → ∀ y1, A y0 y1 = true → mem R y1 = true →
    y1 ≠ U → Cl R y0 U y1 → ∀ y2, A y1 y2 = true → mem R y2 = true → y2 ≠ y0 → Cl R y1 y0 y2 →
    ¬ Cl R y2 y1 y1 := by
  decide +kernel

/-- No vertex carries two pendant paths with three vertices. -/
lemma strT3 : ∀ R ∈ Bad, ∀ a, mem R a = true →
    ∀ x1, A a x1 = true → mem R x1 = true → ∀ y1, A x1 y1 = true → mem R y1 = true → y1 ≠ a →
    Cl R x1 a y1 → ∀ z1, A y1 z1 = true → mem R z1 = true → z1 ≠ x1 → Cl R y1 x1 z1 →
    Cl R z1 y1 y1 →
    ∀ x2, A a x2 = true → mem R x2 = true → x2 ≠ x1 → ∀ y2, A x2 y2 = true → mem R y2 = true →
    y2 ≠ a → Cl R x2 a y2 → ∀ z2, A y2 z2 = true → mem R z2 = true → z2 ≠ x2 → Cl R y2 x2 z2 →
    ¬ Cl R z2 y2 y2 := by
  decide +kernel

/-- No vertex has two leaf neighbours. -/
lemma strT6 : ∀ R ∈ Bad, ∀ c, mem R c = true →
    ∀ x, A c x = true → mem R x = true → Cl R x c c →
    ∀ y, A c y = true → mem R y = true → y ≠ x → ¬ Cl R y c c := by
  decide +kernel

/-- Removing `y0, …, y3` from `R` gives a member of `Bad`. -/
def concl5 (R : ℕ) (y0 y1 y2 y3 : Fin 18) : Bool :=
  Bad.any fun R0 => (List.finRange 18).all fun z =>
    mem R0 z == (mem R z && z != y0 && z != y1 && z != y2 && z != y3)

lemma concl5_spec {R : ℕ} {y0 y1 y2 y3 : Fin 18} (h : concl5 R y0 y1 y2 y3 = true) :
    ∃ R0 ∈ Bad, ∀ z, (mem R0 z = true ↔
      mem R z = true ∧ z ≠ y0 ∧ z ≠ y1 ∧ z ≠ y2 ∧ z ≠ y3) := by
  obtain ⟨R0, hB, h0⟩ := List.any_eq_true.1 h
  refine ⟨R0, hB, fun z => ?_⟩
  have := beq_iff_eq.1 (List.all_eq_true.1 h0 z (List.mem_finRange z))
  rw [this]
  simp only [Bool.and_eq_true, bne_iff_ne]
  tauto

/-- `U` and `R` without `x1, …, x5` form one of the four listed pairs. -/
def concl4 (R : ℕ) (U x1 x2 x3 x4 x5 : Fin 18) : Bool :=
  [((261121 : ℕ), (0 : Fin 18)), (1022, 1), (230401, 0), (902, 1)].any fun p => U == p.2 &&
    (List.finRange 18).all fun z =>
      mem p.1 z == (mem R z && z != x1 && z != x2 && z != x3 && z != x4 && z != x5)

lemma concl4_spec {R : ℕ} {U x1 x2 x3 x4 x5 : Fin 18} (h : concl4 R U x1 x2 x3 x4 x5 = true) :
    ∃ p ∈ [((261121 : ℕ), (0 : Fin 18)), (1022, 1), (230401, 0), (902, 1)], U = p.2 ∧
      ∀ z, (mem p.1 z = true ↔
        mem R z = true ∧ z ≠ x1 ∧ z ≠ x2 ∧ z ≠ x3 ∧ z ≠ x4 ∧ z ≠ x5) := by
  obtain ⟨p, hp, h0⟩ := List.any_eq_true.1 h
  obtain ⟨hU, hz⟩ := (Bool.and_eq_true _ _).mp h0
  refine ⟨p, hp, beq_iff_eq.1 hU, fun z => ?_⟩
  have := beq_iff_eq.1 (List.all_eq_true.1 hz z (List.mem_finRange z))
  rw [this]
  simp only [Bool.and_eq_true, bne_iff_ne]
  tauto

/-- The second half of the hypotheses for Operation `𝓣₅`. -/
def Tail5 (R : ℕ) (y0 y1 : Fin 18) : Prop :=
  ∀ y2, A y1 y2 = true → mem R y2 = true → y2 ≠ y0 → Cl R y1 y0 y2 →
    ∀ y3, A y2 y3 = true → mem R y3 = true → y3 ≠ y1 → Cl R y2 y1 y3 → Cl R y3 y2 y2 →
    concl5 R y0 y1 y2 y3 = true

instance (R : ℕ) (y0 y1 : Fin 18) : Decidable (Tail5 R y0 y1) := by
  unfold Tail5; infer_instance

/-- The second half of the hypotheses for Operation `𝓣₄`. -/
def Tail4 (R : ℕ) (U x1 x2 x3 : Fin 18) : Prop :=
  ∀ x4, A x3 x4 = true → mem R x4 = true → x4 ≠ x2 → Cl R x3 x2 x4 →
    ∀ x5, A x4 x5 = true → mem R x5 = true → x5 ≠ x3 → Cl R x4 x3 x5 → Cl R x5 x4 x4 →
    concl4 R U x1 x2 x3 x4 x5 = true

instance (R : ℕ) (U x1 x2 x3 : Fin 18) : Decidable (Tail4 R U x1 x2 x3) := by
  unfold Tail4; infer_instance

/-- The possible last steps by Operation `𝓣₅`. -/
lemma strT5 : ∀ R ∈ Bad, ∀ U, mem R U = true →
    ∀ y0, A U y0 = true → mem R y0 = true → ∀ y1, A y0 y1 = true → mem R y1 = true → y1 ≠ U →
    Cl R y0 U y1 → Tail5 R y0 y1 := by
  decide +kernel

/-- The possible last steps by Operation `𝓣₄`. -/
lemma strT4 : ∀ R ∈ Bad, ∀ U, mem R U = true →
    ∀ x2, A U x2 = true → mem R x2 = true → ∀ x1, A x2 x1 = true → mem R x1 = true → x1 ≠ U →
    Cl R x1 x2 x2 → ∀ x3, A x2 x3 = true → mem R x3 = true → x3 ≠ U → x3 ≠ x1 →
    (∀ z, mem R z = true → A z x2 = true → z = U ∨ z = x1 ∨ z = x3) →
    Tail4 R U x1 x2 x3 := by
  decide +kernel

/-! ### Transfer along embeddings -/

/-- If `G` is the subtree of `Tc` on `R` and the dve-dominating set `D` of it is minimum and
contains `U`, then `W4` fails at the corresponding vertex. -/
lemma not_w4 {G : SimpleGraph V} (f : G ↪g Tc) {R : ℕ}
    (hR : ∀ z, (∃ v, f v = z) ↔ mem R z = true) {D : Finset (Fin 18)} (hD : DveOn R D)
    (hmin : ∀ S, DveOn R S → D.card ≤ S.card) {u : V} (hu : f u ∈ D) : ¬ W4 G u := by
  classical
  have hve : ∀ x a b, VeDom G x a b ↔ VeDom Tc (f x) (f a) (f b) := by
    intro x a b
    unfold VeDom
    rw [f.map_adj_iff, f.map_adj_iff, f.injective.eq_iff, f.injective.eq_iff]
  set D' := D.preimage f f.injective.injOn with hD'
  have hcard : D'.card = D.card := by
    rw [hD', Finset.card_preimage, Finset.filter_true_of_mem]
    intro x hx
    exact (hR x).2 (hD.1 x hx)
  have hdve : IsDve G D' := by
    intro a b hab
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := hD.2 (f a) (f b) ((hR _).1 ⟨a, rfl⟩)
      ((hR _).1 ⟨b, rfl⟩) (f.map_adj_iff.2 hab)
    obtain ⟨x', rfl⟩ := (hR x).2 (hD.1 x hx)
    obtain ⟨y', rfl⟩ := (hR y).2 (hD.1 y hy)
    exact ⟨x', Finset.mem_preimage.2 hx, y', Finset.mem_preimage.2 hy,
      fun h => hxy (by rw [h]), (hve _ _ _).2 h1, (hve _ _ _).2 h2⟩
  have hlow : ∀ S : Finset V, IsDve G S → D.card ≤ S.card := by
    intro S hS
    have : DveOn R (S.map f.toEmbedding) := by
      refine ⟨fun x hx => ?_, fun a b ha hb hab => ?_⟩
      · obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 hx
        exact (hR _).1 ⟨v, rfl⟩
      · obtain ⟨a', rfl⟩ := (hR a).2 ha
        obtain ⟨b', rfl⟩ := (hR b).2 hb
        obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := hS a' b' (f.map_adj_iff.1 hab)
        exact ⟨f x, Finset.mem_map.2 ⟨x, hx, rfl⟩, f y, Finset.mem_map.2 ⟨y, hy, rfl⟩,
          fun h => hxy (f.injective h), (hve _ _ _).1 h1, (hve _ _ _).1 h2⟩
    simpa using hmin _ this
  intro h4
  apply h4
  refine ⟨D', hdve, le_antisymm ?_ ?_, Finset.mem_preimage.2 hu⟩
  · refine le_csInf ⟨_, D', hdve, rfl⟩ ?_
    rintro k ⟨S, hS, rfl⟩
    rw [hcard]
    exact hlow S hS
  · exact Nat.sInf_le ⟨D', hdve, rfl⟩

/-- `G` inside `attach G u K w`. -/
def attachInl (G : SimpleGraph V) (u : V) (K : SimpleGraph W) (w : W) : G ↪g attach G u K w :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

section Embedding

variable {G : SimpleGraph V} {u : V} {K : SimpleGraph W} {w : W} (f : attach G u K w ↪g Tc)
  {R : ℕ} (hR : ∀ z, (∃ v, f v = z) ↔ mem R z = true)

include hR in
lemma mem_f (v : V ⊕ W) : mem R (f v) = true := (hR _).1 ⟨v, rfl⟩

lemma adj_ll (a b : V) : A (f (Sum.inl a)) (f (Sum.inl b)) = true ↔ G.Adj a b :=
  f.map_adj_iff

lemma adj_rr (i j : W) : A (f (Sum.inr i)) (f (Sum.inr j)) = true ↔ K.Adj i j :=
  f.map_adj_iff

lemma adj_lr (a : V) (j : W) : A (f (Sum.inl a)) (f (Sum.inr j)) = true ↔ a = u ∧ j = w :=
  f.map_adj_iff

include hR in
/-- The neighbours of a new vertex. -/
lemma nbr_r (j : W) (z : Fin 18) (hz : mem R z = true) (h : A z (f (Sum.inr j)) = true) :
    (z = f (Sum.inl u) ∧ j = w) ∨ ∃ i, K.Adj i j ∧ z = f (Sum.inr i) := by
  obtain ⟨v | i, rfl⟩ := (hR z).2 hz
  · obtain ⟨h1, h2⟩ := (adj_lr f v j).1 h
    exact Or.inl ⟨by rw [h1], h2⟩
  · exact Or.inr ⟨i, (adj_rr f i j).1 h, rfl⟩

include hR in
/-- The neighbours of an old vertex different from `u`. -/
lemma nbr_l {a : V} (ha : a ≠ u) (z : Fin 18) (hz : mem R z = true)
    (h : A z (f (Sum.inl a)) = true) : ∃ b, G.Adj a b ∧ z = f (Sum.inl b) := by
  obtain ⟨v | i, rfl⟩ := (hR z).2 hz
  · exact ⟨v, ((adj_ll f v a).1 h).symm, rfl⟩
  · have : A (f (Sum.inl a)) (f (Sum.inr i)) = true :=
      (show Tc.Adj (f (Sum.inr i)) (f (Sum.inl a)) from h).symm
    exact absurd ((adj_lr f a i).1 this).1 ha

include hR in
lemma range_inl (z : Fin 18) : (∃ v, (f.comp (attachInl G u K w)) v = z) ↔
    mem R z = true ∧ ∀ j, z ≠ f (Sum.inr j) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨mem_f f hR _, fun j h => by
      have := f.injective (show f (Sum.inl v) = f (Sum.inr j) from h)
      simp at this⟩
  · rintro ⟨hz, hj⟩
    obtain ⟨v | i, rfl⟩ := (hR z).2 hz
    · exact ⟨v, rfl⟩
    · exact absurd rfl (hj i)

include hR in
lemma pend2_image (h : Pend2 G u) : ∃ X1 X2, A (f (Sum.inl u)) X1 = true ∧ mem R X1 = true ∧
    A X1 X2 = true ∧ mem R X2 = true ∧ X2 ≠ f (Sum.inl u) ∧ Cl R X1 (f (Sum.inl u)) X2 ∧
    Cl R X2 X1 X1 ∧ ∀ j, f (Sum.inr j) ≠ X1 := by
  obtain ⟨x1, x2, h1, h2, h3, h4, h5⟩ := h
  refine ⟨f (Sum.inl x1), f (Sum.inl x2), (adj_ll f _ _).2 h1, mem_f f hR _, (adj_ll f _ _).2 h2,
    mem_f f hR _, fun h => h3 (Sum.inl_injective (f.injective h)), ?_, ?_, fun j h => ?_⟩
  · intro z hz hzA
    obtain ⟨b, hb, rfl⟩ := nbr_l f hR h1.ne' z hz hzA
    rcases h4 b hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro z hz hzA
    obtain ⟨b, hb, rfl⟩ := nbr_l f hR h3 z hz hzA
    rw [h5 b hb]
    exact Or.inl rfl
  · have := f.injective h
    simp at this

end Embedding

lemma pg_adj {n : ℕ} {i j : Fin n} :
    (pathGraph n).Adj i j ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := pathGraph_adj

/-- None of the four vertex sets in `Bad` induces a member of `𝓕`. -/
theorem key {V : Type} {G : SimpleGraph V} (h : Fam V G) :
    ∀ f : G ↪g Tc, ∀ R ∈ Bad, ¬ ∀ z, (∃ v, f v = z) ↔ mem R z = true := by
  induction h with
  | P2 =>
    intro f R hRB hR
    have hm : ∀ R ∈ Bad, mem R 0 = true ∧ mem R 1 = true ∧ mem R 7 = true := by decide +kernel
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := (hm R hRB).imp ((hR 0).2)
      (And.imp ((hR 1).2) ((hR 7).2))
    have h1 : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd ha (by decide)
    have h2 : a ≠ c := fun h => by rw [h, hc] at ha; exact absurd ha (by decide)
    have h3 : b ≠ c := fun h => by rw [h, hc] at hb; exact absurd hb (by decide)
    omega
  | P3 =>
    intro f R hRB hR
    have hm : ∀ R ∈ Bad, (mem R 0 = true ∧ mem R 1 = true) ∧ mem R 7 = true ∧ mem R 8 = true := by
      decide +kernel
    obtain ⟨⟨h0, h1⟩, h7, h8⟩ := hm R hRB
    obtain ⟨a, ha⟩ := (hR 0).2 h0
    obtain ⟨b, hb⟩ := (hR 1).2 h1
    obtain ⟨c, hc⟩ := (hR 7).2 h7
    obtain ⟨d, hd⟩ := (hR 8).2 h8
    have e1 : a ≠ b := fun h => by rw [h, hb] at ha; exact absurd ha (by decide)
    have e2 : a ≠ c := fun h => by rw [h, hc] at ha; exact absurd ha (by decide)
    have e3 : a ≠ d := fun h => by rw [h, hd] at ha; exact absurd ha (by decide)
    have e4 : b ≠ c := fun h => by rw [h, hc] at hb; exact absurd hb (by decide)
    have e5 : b ≠ d := fun h => by rw [h, hd] at hb; exact absurd hb (by decide)
    have e6 : c ≠ d := fun h => by rw [h, hd] at hc; exact absurd hc (by decide)
    omega
  | @T1 V G u _ hP _ =>
    intro f R hRB hR
    obtain ⟨X1, X2, p1, p2, p3, p4, p5, p6, p7, p8⟩ := pend2_image f hR hP
    refine strT1 R hRB _ (mem_f f hR (Sum.inl u)) X1 p1 p2 X2 p3 p4 p5 p6 p7
      (f (Sum.inr 0)) ((adj_lr f u 0).2 ⟨rfl, rfl⟩) (mem_f f hR _) (p8 0)
      (f (Sum.inr 1)) ((adj_rr f 0 1).2 (by rw [pg_adj]; decide)) (mem_f f hR _)
      (fun h => by have := f.injective h; simp at this) ?_ ?_
    · intro z hz hzA
      rcases nbr_r f hR 0 z hz hzA with ⟨h, _⟩ | ⟨i, hi, rfl⟩
      · exact Or.inl h
      · rw [pg_adj] at hi
        fin_cases i <;> simp at hi ⊢
    · intro z hz hzA
      rcases nbr_r f hR 1 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
      · exact absurd h (by decide)
      · rw [pg_adj] at hi
        fin_cases i <;> simp at hi ⊢
  | @T2 V G u _ hP _ =>
    intro f R hRB hR
    obtain ⟨X1, X2, p1, p2, p3, p4, p5, p6, p7, p8⟩ := pend2_image f hR hP
    refine strT2 R hRB _ (mem_f f hR (Sum.inl u)) X1 p1 p2 X2 p3 p4 p5 p6 p7
      (f (Sum.inr 0)) ((adj_lr f u 0).2 ⟨rfl, rfl⟩) (mem_f f hR _) (p8 0)
      (f (Sum.inr 1)) ((adj_rr f 0 1).2 (by rw [pg_adj]; decide)) (mem_f f hR _)
      (fun h => by have := f.injective h; simp at this) ?_
      (f (Sum.inr 2)) ((adj_rr f 1 2).2 (by rw [pg_adj]; decide)) (mem_f f hR _)
      (fun h => absurd (Sum.inr_injective (f.injective h)) (by decide)) ?_ ?_
    · intro z hz hzA
      rcases nbr_r f hR 0 z hz hzA with ⟨h, _⟩ | ⟨i, hi, rfl⟩
      · exact Or.inl h
      · rw [pg_adj] at hi
        fin_cases i <;> simp at hi ⊢
    · intro z hz hzA
      rcases nbr_r f hR 1 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
      · exact absurd h (by decide)
      · rw [pg_adj] at hi
        fin_cases i <;> simp at hi ⊢
    · intro z hz hzA
      rcases nbr_r f hR 2 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
      · exact absurd h (by decide)
      · rw [pg_adj] at hi
        fin_cases i <;> simp at hi ⊢
  | @T3 V G u k _ hk _ =>
    intro f R hRB hR
    have hne : ∀ p q : Option (Fin k × Fin 3), p ≠ q → f (Sum.inr p) ≠ f (Sum.inr q) :=
      fun p q hpq h => hpq (Sum.inr_injective (f.injective h))
    let i1 : Fin k := ⟨0, by omega⟩
    let i2 : Fin k := ⟨1, by omega⟩
    have hi : i2 ≠ i1 := by simp [i1, i2]
    have ad : ∀ i : Fin k, A (f (Sum.inr none)) (f (Sum.inr (some (i, 0)))) = true :=
      fun i => (adj_rr f _ _).2 rfl
    have ad1 : ∀ i : Fin k, A (f (Sum.inr (some (i, 0)))) (f (Sum.inr (some (i, 1)))) = true :=
      fun i => (adj_rr f _ _).2 ⟨rfl, Or.inl rfl⟩
    have ad2 : ∀ i : Fin k, A (f (Sum.inr (some (i, 1)))) (f (Sum.inr (some (i, 2)))) = true :=
      fun i => (adj_rr f _ _).2 ⟨rfl, Or.inl rfl⟩
    have cl0 : ∀ i : Fin k, Cl R (f (Sum.inr (some (i, 0)))) (f (Sum.inr none))
        (f (Sum.inr (some (i, 1)))) := by
      intro i z hz hzA
      rcases nbr_r f hR _ z hz hzA with ⟨_, h⟩ | ⟨p, hp, rfl⟩
      · exact absurd h (by simp)
      · rcases p with _ | ⟨i', j⟩
        · exact Or.inl rfl
        · obtain ⟨rfl, hj⟩ := hp
          have : j = 1 := by fin_cases j <;> simp at hj ⊢
          rw [this]; exact Or.inr rfl
    have cl1 : ∀ i : Fin k, Cl R (f (Sum.inr (some (i, 1)))) (f (Sum.inr (some (i, 0))))
        (f (Sum.inr (some (i, 2)))) := by
      intro i z hz hzA
      rcases nbr_r f hR _ z hz hzA with ⟨_, h⟩ | ⟨p, hp, rfl⟩
      · exact absurd h (by simp)
      · rcases p with _ | ⟨i', j⟩
        · exact absurd (show (1 : Fin 3) = 0 from hp) (by decide)
        · obtain ⟨rfl, hj⟩ := hp
          have : j = 0 ∨ j = 2 := by fin_cases j <;> simp at hj ⊢
          rcases this with h | h <;> rw [h]
          · exact Or.inl rfl
          · exact Or.inr rfl
    have cl2 : ∀ i : Fin k, Cl R (f (Sum.inr (some (i, 2)))) (f (Sum.inr (some (i, 1))))
        (f (Sum.inr (some (i, 1)))) := by
      intro i z hz hzA
      rcases nbr_r f hR _ z hz hzA with ⟨_, h⟩ | ⟨p, hp, rfl⟩
      · exact absurd h (by simp)
      · rcases p with _ | ⟨i', j⟩
        · exact absurd (show (2 : Fin 3) = 0 from hp) (by decide)
        · obtain ⟨rfl, hj⟩ := hp
          have : j = 1 := by fin_cases j <;> simp at hj ⊢
          rw [this]; exact Or.inl rfl
    exact strT3 R hRB _ (mem_f f hR (Sum.inr none))
      _ (ad i1) (mem_f f hR _) _ (ad1 i1) (mem_f f hR _) (hne _ _ (by simp)) (cl0 i1)
      _ (ad2 i1) (mem_f f hR _) (hne _ _ (by simp)) (cl1 i1) (cl2 i1)
      _ (ad i2) (mem_f f hR _) (hne _ _ (by simpa using hi)) _ (ad1 i2) (mem_f f hR _)
      (hne _ _ (by simp)) (cl0 i2)
      _ (ad2 i2) (mem_f f hR _) (hne _ _ (by simp)) (cl1 i2) (cl2 i2)
  | @T4 V G u _ _ h4 _ =>
    intro f R hRB hR
    have ad : ∀ i j : Fin 5, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
        A (f (Sum.inr i)) (f (Sum.inr j)) = true := fun i j h => (adj_rr f i j).2 (pg_adj.2 h)
    have hne : ∀ p q : Fin 5, p ≠ q → f (Sum.inr p) ≠ f (Sum.inr q) :=
      fun p q hpq h => hpq (Sum.inr_injective (f.injective h))
    have hnu : ∀ p : Fin 5, f (Sum.inr p) ≠ f (Sum.inl u) := fun p h => by
      have := f.injective h; simp at this
    have nb : ∀ (j : Fin 5) z, mem R z = true → A z (f (Sum.inr j)) = true →
        (z = f (Sum.inl u) ∧ j = 1) ∨
          ∃ i : Fin 5, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧ z = f (Sum.inr i) := by
      intro j z hz hzA
      rcases nbr_r f hR j z hz hzA with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, pg_adj.1 hi, h⟩
    obtain ⟨p, hp, hU, hz⟩ := concl4_spec <| strT4 R hRB _ (mem_f f hR (Sum.inl u))
      (f (Sum.inr 1)) ((adj_lr f u 1).2 ⟨rfl, rfl⟩) (mem_f f hR _)
      (f (Sum.inr 0)) (ad 1 0 (by decide)) (mem_f f hR _) (hnu 0)
      (by
        intro z hz hzA
        rcases nb 0 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
      (f (Sum.inr 2)) (ad 1 2 (by decide)) (mem_f f hR _) (hnu 2) (hne 2 0 (by decide))
      (by
        intro z hz hzA
        rcases nb 1 z hz hzA with ⟨h, _⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl h
        · fin_cases i <;> simp at hi ⊢)
      (f (Sum.inr 3)) (ad 2 3 (by decide)) (mem_f f hR _) (hne 3 1 (by decide))
      (by
        intro z hz hzA
        rcases nb 2 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
      (f (Sum.inr 4)) (ad 3 4 (by decide)) (mem_f f hR _) (hne 4 2 (by decide))
      (by
        intro z hz hzA
        rcases nb 3 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
      (by
        intro z hz hzA
        rcases nb 4 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
    have hR0 : ∀ z, (∃ v, (f.comp (attachInl G u (pathGraph 5) 1)) v = z) ↔ mem p.1 z = true := by
      intro z
      rw [range_inl f hR, hz]
      constructor
      · rintro ⟨h, hj⟩
        exact ⟨h, hj 0, hj 1, hj 2, hj 3, hj 4⟩
      · rintro ⟨h, h0, h1, h2, h3, h5⟩
        refine ⟨h, fun j => ?_⟩
        fin_cases j
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h5
    have hU' : (f.comp (attachInl G u (pathGraph 5) 1)) u = p.2 := hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact not_w4 _ hR0 (D := {0, 12, 13, 15, 16}) (by decide +kernel)
        (fun S hS => lowerP9a S hS) (by rw [hU']; decide) h4
    · exact not_w4 _ hR0 (D := {1, 4, 5, 7, 8}) (by decide +kernel)
        (fun S hS => lowerP9b S hS) (by rw [hU']; decide) h4
    · exact not_w4 _ hR0 (D := {0, 15, 16}) (by decide +kernel)
        (fun S hS => lowerP5a S hS) (by rw [hU']; decide) h4
    · exact not_w4 _ hR0 (D := {1, 7, 8}) (by decide +kernel)
        (fun S hS => lowerP5b S hS) (by rw [hU']; decide) h4
  | @T5 V G u _ _ ih =>
    intro f R hRB hR
    have ad : ∀ i j : Fin 4, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
        A (f (Sum.inr i)) (f (Sum.inr j)) = true := fun i j h => (adj_rr f i j).2 (pg_adj.2 h)
    have hne : ∀ p q : Fin 4, p ≠ q → f (Sum.inr p) ≠ f (Sum.inr q) :=
      fun p q hpq h => hpq (Sum.inr_injective (f.injective h))
    have hnu : ∀ p : Fin 4, f (Sum.inr p) ≠ f (Sum.inl u) := fun p h => by
      have := f.injective h; simp at this
    have nb : ∀ (j : Fin 4) z, mem R z = true → A z (f (Sum.inr j)) = true →
        (z = f (Sum.inl u) ∧ j = 0) ∨
          ∃ i : Fin 4, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧ z = f (Sum.inr i) := by
      intro j z hz hzA
      rcases nbr_r f hR j z hz hzA with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, pg_adj.1 hi, h⟩
    obtain ⟨R0, hB, hz⟩ := concl5_spec <| strT5 R hRB _ (mem_f f hR (Sum.inl u))
      (f (Sum.inr 0)) ((adj_lr f u 0).2 ⟨rfl, rfl⟩) (mem_f f hR _)
      (f (Sum.inr 1)) (ad 0 1 (by decide)) (mem_f f hR _) (hnu 1)
      (by
        intro z hz hzA
        rcases nb 0 z hz hzA with ⟨h, _⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl h
        · fin_cases i <;> simp at hi ⊢)
      (f (Sum.inr 2)) (ad 1 2 (by decide)) (mem_f f hR _) (hne 2 0 (by decide))
      (by
        intro z hz hzA
        rcases nb 1 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
      (f (Sum.inr 3)) (ad 2 3 (by decide)) (mem_f f hR _) (hne 3 1 (by decide))
      (by
        intro z hz hzA
        rcases nb 2 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
      (by
        intro z hz hzA
        rcases nb 3 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
    refine ih (f.comp (attachInl G u (pathGraph 4) 0)) R0 hB fun z => ?_
    rw [range_inl f hR, hz]
    constructor
    · rintro ⟨h, hj⟩
      exact ⟨h, hj 0, hj 1, hj 2, hj 3⟩
    · rintro ⟨h, h0, h1, h2, h3⟩
      refine ⟨h, fun j => ?_⟩
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  | @T6 V G u _ _ _ _ =>
    intro f R hRB hR
    have nb : ∀ (j : Fin 3) z, mem R z = true → A z (f (Sum.inr j)) = true →
        (z = f (Sum.inl u) ∧ j = 1) ∨
          ∃ i : Fin 3, ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧ z = f (Sum.inr i) := by
      intro j z hz hzA
      rcases nbr_r f hR j z hz hzA with h | ⟨i, hi, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, pg_adj.1 hi, h⟩
    refine strT6 R hRB _ (mem_f f hR (Sum.inr 1))
      (f (Sum.inr 0)) ((adj_rr f 1 0).2 (by rw [pg_adj]; decide)) (mem_f f hR _)
      (by
        intro z hz hzA
        rcases nb 0 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
        · exact absurd h (by decide)
        · fin_cases i <;> simp at hi ⊢)
      (f (Sum.inr 2)) ((adj_rr f 1 2).2 (by rw [pg_adj]; decide)) (mem_f f hR _)
      (fun h => absurd (Sum.inr_injective (f.injective h)) (by decide)) ?_
    intro z hz hzA
    rcases nb 2 z hz hzA with ⟨_, h⟩ | ⟨i, hi, rfl⟩
    · exact absurd h (by decide)
    · fin_cases i <;> simp at hi ⊢

/-! ### `Tc` is a tree, and the main theorem -/

/-- The parent of a vertex (the vertices are numbered so that parents come first). -/
def par : Fin 18 → Fin 18 :=
  ![0, 0, 1, 2, 3, 4, 5, 1, 7, 8, 0, 10, 11, 12, 13, 0, 15, 16]

lemma par_spec : ∀ a b : Fin 18, Tc.Adj a b ↔
    (a ≠ 0 ∧ b = par a) ∨ (b ≠ 0 ∧ a = par b) := by decide +kernel

lemma par_lt : ∀ a : Fin 18, a ≠ 0 → par a < a := by decide +kernel

lemma Tc_connected : Tc.Connected := by
  have h : ∀ n : ℕ, ∀ a : Fin 18, a.val = n → Tc.Reachable a 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      by_cases h0 : a = 0
      · rw [h0]
      · have hlt := par_lt a h0
        have hadj : Tc.Adj a (par a) := (par_spec a (par a)).2 (Or.inl ⟨h0, rfl⟩)
        exact hadj.reachable.trans (ih _ (by rw [← ha]; exact hlt) _ rfl)
  have : Nonempty (Fin 18) := ⟨0⟩
  exact ⟨fun a b => (h _ a rfl).trans (h _ b rfl).symm⟩

lemma Tc_isTree : Tc.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨Tc_connected, ?_⟩
  have : Tc.edgeFinset.card = 17 := by decide +kernel
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, this, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **The counterexample.** `Tc` is a tree of order 18 with `γ_2 = γ_dve = 10`, and no member of the
family `𝓕` is isomorphic to it. -/
theorem theorem2_false : Tc.IsTree ∧ twoNum Tc = 10 ∧ dveNum Tc = 10 ∧
    ∀ (V : Type) (G : SimpleGraph V), Fam V G → IsEmpty (G ≃g Tc) := by
  refine ⟨Tc_isTree, twoNum_Tc, dveNum_Tc, fun V G hG => ⟨fun e => ?_⟩⟩
  refine key hG e.toEmbedding 262143 (by simp [Bad]) fun z => ?_
  constructor
  · intro _
    exact (by decide +kernel : ∀ z : Fin 18, mem 262143 z = true) z
  · intro _
    exact ⟨e.symm z, e.apply_symm_apply z⟩

/-- Non-vacuity: `𝓕` contains more than its two base trees; Operation `𝓣₁` applies to `P₃`. -/
lemma fam_example : Fam (Fin 3 ⊕ Fin 2) (attach (pathGraph 3) 0 (pathGraph 2) 0) := by
  refine Fam.T1 0 Fam.P3 ⟨1, 2, by rw [pg_adj]; decide, by rw [pg_adj]; decide, by decide, ?_, ?_⟩
  · intro z hz
    rw [pg_adj] at hz
    fin_cases z <;> simp at hz ⊢
  · intro z hz
    rw [pg_adj] at hz
    fin_cases z <;> simp at hz ⊢

/-- The gap in the paper's proof of Theorem 2, Subcase 1.9 (i): there `T'` is `Tc` without the
pendant path `11 12 13 14`, and `v_5` is the vertex `10`, a leaf of `T'`. The set below is a
dve-dominating set of `T'` with 7 vertices and no leaf that avoids the closed neighbourhood of `10`,
although the proof says that it clearly meets it. -/
lemma subcase_1_9_gap : DveOn 231423 {1, 4, 5, 7, 8, 15, 16} ∧
    ∀ x ∈ ({1, 4, 5, 7, 8, 15, 16} : Finset (Fin 18)), x ≠ 10 ∧ A x 10 = false := by
  decide +kernel

/-- Theorem 2 of the paper, as stated there (for finite trees of order at least 2). -/
def PaperTheorem2 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)), 2 ≤ n → T.IsTree →
    (twoNum T = dveNum T ↔ ∃ (V : Type) (G : SimpleGraph V), Fam V G ∧ Nonempty (G ≃g T))

/-- **Theorem 2 of the paper is false.** -/
theorem not_paperTheorem2 : ¬ PaperTheorem2 := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := theorem2_false
  obtain ⟨V, G, hG, ⟨e⟩⟩ := (h 18 Tc (by norm_num) h1).1 (by rw [h2, h3])
  exact (h4 V G hG).false e

end DveTrees

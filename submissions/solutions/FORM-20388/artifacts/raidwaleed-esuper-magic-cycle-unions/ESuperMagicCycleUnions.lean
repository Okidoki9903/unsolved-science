import Mathlib

/-!
# FORM-20388: E-super vertex magic labelings of `(2t-1)C₃ ∪ C₄` and `(2t)C₃ ∪ C₅`

Gray and MacDougall (Discrete Math. 309 (2009) 5986-5999, Section 7, Problem 3) asked whether it
can be proven that no graph of the form `(2t-1)C₃ ∪ C₄` or `(2t)C₃ ∪ C₅` has a strong
vertex-magic total labeling, where strong means that the vertices carry the largest labels.
Marimuthu and Kumar (Appl. Math. Comput. 268 (2015) 657-663, Section 4, Open problem 1) restate the
question for E-super vertex magic labelings, which is the same notion. The published answer is no:
Holden, McQuillan and McQuillan (Discrete Math. 309 (2009) 4130-4136) label these graphs for all
`t ≥ 3`, respectively all `t ≥ 2`, and the dual labeling `x ↦ p + q + 1 - x` makes the labels
E-super.

This file defines E-super vertex magic labelings for an arbitrary finite simple graph and proves
the negative answer with two explicit witnesses, the duals of labelings of Holden, McQuillan and
McQuillan:
* `5C₃ ∪ C₄` (`t = 3`, magic constant 49),
* `4C₃ ∪ C₅` (`t = 2`, magic constant 44).
It does not formalize the existence for every `t`, nor the non-existence for the small exceptions.
-/

namespace FORM20388

open Finset

/-! ## E-super vertex magic labelings -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of the vertex `u`: its own label plus the labels of the edges `uv`, `v ∈ N(u)`.
Vertex labels are `fv`; edge labels are `fe`, of which only the values on edges of `G` matter. -/
def weight (G : SimpleGraph V) [DecidableRel G.Adj] (fv : V → ℕ) (fe : Sym2 V → ℕ) (u : V) :
    ℕ :=
  fv u + ∑ v ∈ G.neighborFinset u, fe s(u, v)

/-- The total labeling `V(G) ∪ E(G) → ℕ`, as one map on `V ⊕ E(G)`. -/
def total (G : SimpleGraph V) (fv : V → ℕ) (fe : Sym2 V → ℕ) : V ⊕ G.edgeSet → ℕ :=
  Sum.elim fv fun e => fe e

/-- `(fv, fe)` is an E-super vertex magic labeling of `G` with magic constant `k`: the total
labeling is a bijection from `V(G) ∪ E(G)` onto `{1, …, p + q}`, it maps `E(G)` onto
`{1, …, q}`, and every vertex has weight `k`. Here `p = |V(G)|` and `q = |E(G)|`. -/
def IsESuperVML (G : SimpleGraph V) [DecidableRel G.Adj] (fv : V → ℕ) (fe : Sym2 V → ℕ)
    (k : ℕ) : Prop :=
  Function.Injective (total G fv fe) ∧
    Set.range (total G fv fe) = Set.Icc 1 (Fintype.card V + G.edgeFinset.card) ∧
    fe '' G.edgeSet = Set.Icc 1 G.edgeFinset.card ∧
    ∀ u, weight G fv fe u = k

/-- `G` is E-super vertex magic: it has an E-super vertex magic labeling. -/
def IsESuperVertexMagic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (fv : V → ℕ) (fe : Sym2 V → ℕ) (k : ℕ), IsESuperVML G fv fe k

end Defs

/-! ## The graphs `mC₃ ∪ C_k` -/

/-- `m` disjoint copies of `H`: the box product of the edgeless graph on `Fin m` with `H`. -/
def copies (m : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Fin m × W) :=
  (⊥ : SimpleGraph (Fin m)) □ H

theorem copies_adj {m : ℕ} {W : Type*} {H : SimpleGraph W} {x y : Fin m × W} :
    (copies m H).Adj x y ↔ x.1 = y.1 ∧ H.Adj x.2 y.2 := by
  unfold copies
  rw [SimpleGraph.boxProd_adj]
  simp only [SimpleGraph.bot_adj, false_and, false_or]
  exact and_comm

instance {m : ℕ} {W : Type*} (H : SimpleGraph W) [DecidableRel H.Adj] :
    DecidableRel (copies m H).Adj :=
  fun _ _ => decidable_of_iff _ copies_adj.symm

instance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl _, .inl _ => decidable_of_iff _ SimpleGraph.sum_adj_inl.symm
  | .inr _, .inr _ => decidable_of_iff _ SimpleGraph.sum_adj_inr.symm
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

/-- The graph `(2t-1)C₃ ∪ C₄` (disjoint union). -/
abbrev famC4 (t : ℕ) : SimpleGraph (Fin (2 * t - 1) × Fin 3 ⊕ Fin 4) :=
  copies (2 * t - 1) (SimpleGraph.cycleGraph 3) ⊕g SimpleGraph.cycleGraph 4

/-- The graph `(2t)C₃ ∪ C₅` (disjoint union). -/
abbrev famC5 (t : ℕ) : SimpleGraph (Fin (2 * t) × Fin 3 ⊕ Fin 5) :=
  copies (2 * t) (SimpleGraph.cycleGraph 3) ⊕g SimpleGraph.cycleGraph 5

/-! ## From a table of labels to a labeling

A 2-regular graph whose edges are the pairs `{u, σ u}` for a successor map `σ` is labeled by a
table: the vertex `u` gets `a u` and the edge `{u, σ u}` gets `b u`. -/

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem range_eq_Icc {α : Type*} [Fintype α] (f : α → ℕ) (hf : Function.Injective f) (c d : ℕ)
    (hmem : ∀ x, c ≤ f x ∧ f x ≤ d) (hcard : d + 1 - c ≤ Fintype.card α) :
    Set.range f = Set.Icc c d := by
  classical
  have hsub : Finset.univ.image f ⊆ Finset.Icc c d := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hmem x)
  have heq : Finset.univ.image f = Finset.Icc c d := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Nat.card_Icc, Finset.card_image_of_injective _ hf, Finset.card_univ]
    exact hcard
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact Set.mem_Icc.mpr (hmem x)
  · intro hy
    have hy' : y ∈ Finset.univ.image f := by
      rw [heq]
      exact Finset.mem_Icc.mpr (Set.mem_Icc.mp hy)
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy'
    exact ⟨x, hx⟩

/-- Edge labels read off a table: the edge `s(u, σ u)` gets the label `b u`. -/
def edgeLabel (σ : V → V) (b : V → ℕ) (e : Sym2 V) : ℕ :=
  ∑ u, if e = s(u, σ u) then b u else 0

/-- A table with distinct edge labels in `{1, …, n}`, distinct vertex labels in
`{n + 1, …, 2n}` and constant vertex sums gives an E-super vertex magic labeling. -/
theorem of_succ (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → V)
    (hadj : ∀ u v, G.Adj u v ↔ v = σ u ∨ u = σ v) (hσ : Function.Injective σ)
    (h2 : ∀ u, σ (σ u) ≠ u) (a b : V → ℕ) (k n : ℕ) (hn : Fintype.card V = n)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hbr : ∀ u, 1 ≤ b u ∧ b u ≤ n) (har : ∀ u, n + 1 ≤ a u ∧ a u ≤ 2 * n)
    (hk : ∀ u, a (σ u) + b u + b (σ u) = k) :
    IsESuperVML G a (edgeLabel σ b) k := by
  have hε : Function.Injective fun u => s(u, σ u) := by
    intro u u' h
    have h' : s(u, σ u) = s(u', σ u') := h
    rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, h1'⟩
    · exact h1
    · exact absurd (by rw [← h1]; exact h1') (h2 u')
  have hlab : ∀ u, edgeLabel σ b s(u, σ u) = b u := by
    intro u
    unfold edgeLabel
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      rw [if_neg]
      intro h
      exact hw (hε h).symm
    · intro h
      exact absurd (Finset.mem_univ u) h
  have hedge : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃ u, e = s(u, σ u) := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet, hadj]
      constructor
      · rintro (h | h)
        · exact ⟨x, by rw [h]⟩
        · exact ⟨y, by rw [h, Sym2.eq_swap]⟩
      · rintro ⟨u, hu⟩
        rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hcardE : G.edgeFinset.card = n := by
    have hE : G.edgeFinset = Finset.univ.image fun u => s(u, σ u) := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, hedge, Finset.mem_image]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, Finset.mem_univ u, rfl⟩
      · rintro ⟨u, -, rfl⟩
        exact ⟨u, rfl⟩
    rw [hE, Finset.card_image_of_injective _ hε, Finset.card_univ, hn]
  have hcardT : Fintype.card (V ⊕ G.edgeSet) = n + n := by
    rw [Fintype.card_sum, hn, ← SimpleGraph.edgeFinset_card, hcardE]
  have hinj : Function.Injective (total G a (edgeLabel σ b)) := by
    rintro (x | ⟨e, he⟩) (y | ⟨e', he'⟩) h
    · exact congrArg Sum.inl (ha h)
    · obtain ⟨u, rfl⟩ := (hedge e').mp he'
      change a x = edgeLabel σ b s(u, σ u) at h
      rw [hlab] at h
      have := har x
      have := hbr u
      omega
    · obtain ⟨u, rfl⟩ := (hedge e).mp he
      change edgeLabel σ b s(u, σ u) = a y at h
      rw [hlab] at h
      have := har y
      have := hbr u
      omega
    · obtain ⟨u, rfl⟩ := (hedge e).mp he
      obtain ⟨u', rfl⟩ := (hedge e').mp he'
      change edgeLabel σ b s(u, σ u) = edgeLabel σ b s(u', σ u') at h
      rw [hlab, hlab] at h
      have huu : u = u' := hb h
      subst huu
      rfl
  refine ⟨hinj, ?_, ?_, ?_⟩
  · rw [hcardE, hn]
    apply range_eq_Icc _ hinj
    · rintro (x | ⟨e, he⟩)
      · change 1 ≤ a x ∧ a x ≤ n + n
        have := har x
        omega
      · obtain ⟨u, rfl⟩ := (hedge e).mp he
        change 1 ≤ edgeLabel σ b s(u, σ u) ∧ edgeLabel σ b s(u, σ u) ≤ n + n
        rw [hlab]
        have := hbr u
        omega
    · rw [hcardT]
      omega
  · have himg : edgeLabel σ b '' G.edgeSet = Set.range b := by
      ext y
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨u, rfl⟩ := (hedge e).mp he
        exact ⟨u, (hlab u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨s(u, σ u), (hedge _).mpr ⟨u, rfl⟩, hlab u⟩
    rw [himg, hcardE]
    exact range_eq_Icc b hb 1 n hbr (by rw [hn]; omega)
  · intro u
    obtain ⟨w, rfl⟩ := Finite.surjective_of_injective hσ u
    have hne : σ (σ w) ≠ w := h2 w
    have hN : G.neighborFinset (σ w) = {σ (σ w), w} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (hσ h).symm
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by rw [h])
    unfold weight
    rw [hN, Finset.sum_pair hne, hlab, Sym2.eq_swap, hlab]
    have := hk w
    omega

end Bridge

/-! ## The successor map of `mC₃ ∪ C_k` -/

/-- The next vertex along its cycle in `mC₃ ∪ C_k`. -/
def succ (m k : ℕ) [NeZero k] : Fin m × Fin 3 ⊕ Fin k → Fin m × Fin 3 ⊕ Fin k
  | .inl x => .inl (x.1, x.2 + 1)
  | .inr j => .inr (j + 1)

theorem union_adj (m n : ℕ) (u v : Fin m × Fin 3 ⊕ Fin (n + 2)) :
    (copies m (SimpleGraph.cycleGraph 3) ⊕g SimpleGraph.cycleGraph (n + 2)).Adj u v ↔
      v = succ m (n + 2) u ∨ u = succ m (n + 2) v := by
  rcases u with ⟨i, a⟩ | a <;> rcases v with ⟨j, b⟩ | b
  · rw [SimpleGraph.sum_adj_inl, copies_adj]
    simp only [succ, Sum.inl.injEq, Prod.mk.injEq]
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    constructor
    · rintro ⟨rfl, h | h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, h⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨rfl, Or.inr h⟩
      · exact ⟨rfl, Or.inl h⟩
  · simp [succ]
  · simp [succ]
  · rw [SimpleGraph.sum_adj_inr]
    simp only [succ, Sum.inr.injEq]
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    exact Or.comm

theorem succ_injective (m k : ℕ) [NeZero k] : Function.Injective (succ m k) := by
  rintro (⟨i, a⟩ | a) (⟨j, b⟩ | b) h
  · simp only [succ, Sum.inl.injEq, Prod.mk.injEq, add_left_inj] at h
    rw [h.1, h.2]
  · simp [succ] at h
  · simp [succ] at h
  · simp only [succ, Sum.inr.injEq, add_left_inj] at h
    rw [h]

theorem succ_succ_ne (m : ℕ) {k : ℕ} [NeZero k] (hk : ∀ j : Fin k, j + 1 + 1 ≠ j)
    (u : Fin m × Fin 3 ⊕ Fin k) : succ m k (succ m k u) ≠ u := by
  rcases u with ⟨i, a⟩ | a
  · simp only [succ, ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    exact (by decide : ∀ j : Fin 3, j + 1 + 1 ≠ j) a
  · simp only [succ, ne_eq, Sum.inr.injEq]
    exact hk a

/-! ## The witnesses

Each list gives the labels of the triangles `(i, 0), (i, 1), (i, 2)` for `i = 0, 1, …` and then
of the long cycle, in the order of `succ`. The edge label of `u` is the label of the edge from `u`
to `succ u`. -/

/-- Vertex labels of the witness for `4C₃ ∪ C₅`. -/
def vC5 : Fin (2 * 2) × Fin 3 ⊕ Fin 5 → ℕ
  | .inl x => [34, 20, 26, 33, 22, 25, 31, 19, 30, 29, 23, 28].getD (3 * x.1.val + x.2.val) 0
  | .inr j => [32, 27, 24, 21, 18].getD j.val 0

/-- Edge labels of the witness for `4C₃ ∪ C₅`. -/
def eC5 : Fin (2 * 2) × Fin 3 ⊕ Fin 5 → ℕ
  | .inl x => [8, 16, 2, 7, 15, 4, 12, 13, 1, 10, 11, 5].getD (3 * x.1.val + x.2.val) 0
  | .inr j => [3, 14, 6, 17, 9].getD j.val 0

/-- Vertex labels of the witness for `5C₃ ∪ C₄`. -/
def vC4 : Fin (2 * 3 - 1) × Fin 3 ⊕ Fin 4 → ℕ
  | .inl x =>
    [30, 21, 20, 38, 26, 25, 37, 28, 24, 36, 31, 22, 34, 32, 23].getD (3 * x.1.val + x.2.val) 0
  | .inr j => [35, 33, 27, 29].getD j.val 0

/-- Edge labels of the witness for `5C₃ ∪ C₄`. -/
def eC4 : Fin (2 * 3 - 1) × Fin 3 ⊕ Fin 4 → ℕ
  | .inl x => [9, 19, 10, 5, 18, 6, 4, 17, 8, 2, 16, 11, 3, 14, 12].getD (3 * x.1.val + x.2.val) 0
  | .inr j => [1, 15, 7, 13].getD j.val 0

/-- An E-super vertex magic labeling of `4C₃ ∪ C₅` (`t = 2`) with magic constant `44`. -/
theorem famC5_two_magic : IsESuperVML (famC5 2) vC5 (edgeLabel (succ (2 * 2) 5) eC5) 44 :=
  of_succ (famC5 2) (succ (2 * 2) 5) (union_adj (2 * 2) 3) (succ_injective _ _)
    (succ_succ_ne _ (by decide)) vC5 eC5 44 17
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin])
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An E-super vertex magic labeling of `5C₃ ∪ C₄` (`t = 3`) with magic constant `49`. -/
theorem famC4_three_magic : IsESuperVML (famC4 3) vC4 (edgeLabel (succ (2 * 3 - 1) 4) eC4) 49 :=
  of_succ (famC4 3) (succ (2 * 3 - 1) 4) (union_adj (2 * 3 - 1) 2) (succ_injective _ _)
    (succ_succ_ne _ (by decide)) vC4 eC4 49 19
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin])
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem famC5_two : IsESuperVertexMagic (famC5 2) :=
  ⟨_, _, _, famC5_two_magic⟩

theorem famC4_three : IsESuperVertexMagic (famC4 3) :=
  ⟨_, _, _, famC4_three_magic⟩

/-- The answer to Problem 3 of Gray-MacDougall, which is Open problem 1 of Marimuthu-Kumar:
it cannot be proven that the graphs `(2t-1)C₃ ∪ C₄` never possess an E-super vertex magic
labeling, nor that the graphs `(2t)C₃ ∪ C₅` never do, because both claims are false. -/
theorem answer :
    (¬ ∀ t : ℕ, 1 ≤ t → ¬ IsESuperVertexMagic (famC4 t)) ∧
      (¬ ∀ t : ℕ, 1 ≤ t → ¬ IsESuperVertexMagic (famC5 t)) :=
  ⟨fun h => h 3 (by norm_num) famC4_three, fun h => h 2 (by norm_num) famC5_two⟩

end FORM20388

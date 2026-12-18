import Mathlib

namespace MATH10271

/-! # Tutte's 4-Flow Conjecture (`MATH-10271`): Formal Reductions & Petersen Obstruction

We formalize Tutte's 4-Flow Conjecture (1966) — that every bridgeless graph with no Petersen
graph minor admits a nowhere-zero `ℤ₂ × ℤ₂`-flow — in standalone Lean 4.36.0 + Mathlib v4.36.0
and prove:
1. **Even-Subgraph Cover Equivalences (`hasNZ4Flow_iff_two_even_cover`,
   `hasNZ4Flow_iff_three_even_double_cover`, Jaeger 1979):**
   A finite simple graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow iff its edge set is the
   union of 2 even subgraphs iff its edge set admits a 3-even-subgraph double cover.
2. **Exact Cubic Characterization (`cubic_hasNZ4Flow_iff_3EdgeColorable`, Tait / Tutte):**
   A cubic (3-regular) graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow iff it is
   3-edge-colorable.
3. **Necessity of Bridgelessness (`hasNZ4Flow_implies_bridgeless`):**
   Every graph admitting a nowhere-zero `ZMod 2 × ZMod 2`-flow is bridgeless (proved via the
   cut-sum identity on the connected component of `G.deleteEdges {e}`).
4. **Eulerian / Even-Degree Sufficiency (`even_graph_hasNZ4Flow`):**
   Every graph in which all vertices have even degree admits a nowhere-zero `ZMod 2 × ZMod 2`-flow.
5. **Certified Petersen Graph Obstruction (`petersen_no_3EdgeColoring`, `petersen_no_nz4Flow`):**
   The Petersen graph `P₁₀` is cubic and admits NO proper 3-edge-coloring, hence NO nowhere-zero
   `ZMod 2 × ZMod 2`-flow (certifying necessity of the Petersen-minor-free hypothesis in Tutte's
   4-flow conjecture).
-/

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree of vertex `v` in an edge set `E : Finset (Sym2 V)`. -/
def edgeDeg (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter (v ∈ ·)).card

/-- An edge set `E` is an even subgraph of `G` if `E ⊆ G.edgeFinset` and every vertex has even degree in `E`. -/
def IsEvenEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) : Prop :=
  E ⊆ G.edgeFinset ∧ ∀ v : V, Even (edgeDeg E v)

/-- A nowhere-zero `ZMod 2 × ZMod 2`-flow on `G` (equivalent to a nowhere-zero 4-flow by Tutte 1954). -/
def IsNZ4Flow (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ZMod 2 × ZMod 2) : Prop :=
  (∀ e ∈ G.edgeFinset, f e ≠ (0, 0)) ∧
  (∀ v : V, ∑ e ∈ G.edgeFinset.filter (v ∈ ·), f e = (0, 0))

def HasNZ4Flow (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f, IsNZ4Flow G f

/-- `G` is covered by 2 even subgraphs. -/
def HasTwoEvenCover (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ E₁ E₂ : Finset (Sym2 V), IsEvenEdgeSet G E₁ ∧ IsEvenEdgeSet G E₂ ∧ E₁ ∪ E₂ = G.edgeFinset

/-- `G` admits a 3-even-subgraph double cover (every edge lies in exactly 2 of `E₁, E₂, E₃`). -/
def HasThreeEvenDoubleCover (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ E₁ E₂ E₃ : Finset (Sym2 V),
    IsEvenEdgeSet G E₁ ∧ IsEvenEdgeSet G E₂ ∧ IsEvenEdgeSet G E₃ ∧
    ∀ e ∈ G.edgeFinset,
      ([E₁, E₂, E₃].filter (fun E => decide (e ∈ E))).length = 2

/-- A proper 3-edge-coloring of `G`. -/
def IsProper3EdgeColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → Fin 3) : Prop :=
  ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

end Definitions

/-! ## Section 1: Jaeger / Tutte Even-Subgraph Cover Equivalences -/

section FlowEquivalences

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem even_card_of_sum_zmod2_eq_zero {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ZMod 2) (hsum : ∑ x ∈ S, f x = 0) :
    Even (S.filter (fun x => f x = 1)).card := by
  have h1 : ∑ x ∈ S, f x = ∑ x ∈ S.filter (fun x => f x = 1), (1 : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => f x = 1) f]
    have hzero : ∑ x ∈ S.filter (fun x => ¬ f x = 1), f x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hne1 : f x ≠ 1 := (Finset.mem_filter.1 hx).2
      generalize f x = y at hne1 ⊢
      fin_cases y
      · rfl
      · exact False.elim (hne1 rfl)
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro x hx
    exact (Finset.mem_filter.1 hx).2
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact even_iff_two_dvd.2 ((ZMod.natCast_eq_zero_iff _ 2).1 hsum)

private theorem sum_indicator_zmod2_eq_zero {α : Type*} [DecidableEq α]
    (S A : Finset α) (hA : A ⊆ S) (heven : Even A.card) :
    ∑ x ∈ S, (if x ∈ A then (1 : ZMod 2) else 0) = 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (ZMod.natCast_eq_zero_iff _ 2).2 (even_iff_two_dvd.1 heven)

/-- **Reduction 1 (`hasNZ4Flow_iff_two_even_cover`, Jaeger 1979):**
A finite simple graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow if and only if its edge set
is the union of two even subgraphs. -/
theorem hasNZ4Flow_iff_two_even_cover (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasNZ4Flow G ↔ HasTwoEvenCover G := by
  constructor
  · rintro ⟨f, hnz, hcons⟩
    let E₁ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).1 = 1)
    let E₂ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).2 = 1)
    refine ⟨E₁, E₂, ?_, ?_, ?_⟩
    · refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
      have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).1 = 0 := by
        have := congrArg Prod.fst (hcons v); simpa [Prod.fst_sum] using this
      have heq : E₁.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).1 = 1) := by
        ext e; simp only [E₁, Finset.mem_filter]; tauto
      unfold edgeDeg; rw [heq]
      exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).1) hv
    · refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
      have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).2 = 0 := by
        have := congrArg Prod.snd (hcons v); simpa [Prod.snd_sum] using this
      have heq : E₂.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).2 = 1) := by
        ext e; simp only [E₂, Finset.mem_filter]; tauto
      unfold edgeDeg; rw [heq]
      exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).2) hv
    · ext e
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        have h := hnz e he
        rcases hfe : f e with ⟨a, b⟩
        rw [hfe] at h
        fin_cases a <;> fin_cases b
        · exact False.elim (h rfl)
        · exact Or.inr ⟨he, rfl⟩
        · exact Or.inl ⟨he, rfl⟩
        · exact Or.inl ⟨he, rfl⟩
  · rintro ⟨E₁, E₂, hE₁, hE₂, hunion⟩
    let f : Sym2 V → ZMod 2 × ZMod 2 := fun e =>
      (if e ∈ E₁ then 1 else 0, if e ∈ E₂ then 1 else 0)
    refine ⟨f, ?_, ?_⟩
    · intro e he
      rw [← hunion, Finset.mem_union] at he
      rcases he with h1 | h2
      · simp [f, h1]
      · simp [f, h2]
    · intro v
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.fst_zero, f]
        have hsub : E₁.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) :=
          Finset.filter_subset_filter _ hE₁.1
        have hfilt : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (if e ∈ E₁ then (1 : ZMod 2) else 0) =
            ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (if e ∈ E₁.filter (v ∈ ·) then (1 : ZMod 2) else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          have hv : v ∈ e := (Finset.mem_filter.1 he).2
          simp [Finset.mem_filter, hv]
        rw [hfilt]
        exact sum_indicator_zmod2_eq_zero _ _ hsub (hE₁.2 v)
      · simp only [Prod.snd_sum, Prod.snd_zero, f]
        have hsub : E₂.filter (v ∈ ·) ⊆ G.edgeFinset.filter (v ∈ ·) :=
          Finset.filter_subset_filter _ hE₂.1
        have hfilt : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (if e ∈ E₂ then (1 : ZMod 2) else 0) =
            ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (if e ∈ E₂.filter (v ∈ ·) then (1 : ZMod 2) else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          have hv : v ∈ e := (Finset.mem_filter.1 he).2
          simp [Finset.mem_filter, hv]
        rw [hfilt]
        exact sum_indicator_zmod2_eq_zero _ _ hsub (hE₂.2 v)

/-- **Reduction 2 (`hasNZ4Flow_iff_three_even_double_cover`):**
A finite simple graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow if and only if it admits
a 3-even-subgraph double cover. -/
theorem hasNZ4Flow_iff_three_even_double_cover (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasNZ4Flow G ↔ HasThreeEvenDoubleCover G := by
  have hlen3 : ∀ (p : Finset (Sym2 V) → Bool) (x y z : Finset (Sym2 V)),
      ([x, y, z].filter p).length =
        (if p x then 1 else 0) + (if p y then 1 else 0) + (if p z then 1 else 0) := by
    intro p x y z; cases hx : p x <;> cases hy : p y <;> cases hz : p z <;> simp [List.filter_cons, hx, hy, hz]
  constructor
  · rintro ⟨f, hnz, hcons⟩
    let E₁ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).1 = 1)
    let E₂ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).2 = 1)
    let E₃ : Finset (Sym2 V) := G.edgeFinset.filter (fun e => (f e).1 + (f e).2 = 1)
    have hE₁ : IsEvenEdgeSet G E₁ := by
      refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
      have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).1 = 0 := by
        have := congrArg Prod.fst (hcons v); simpa [Prod.fst_sum] using this
      have heq : E₁.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).1 = 1) := by
        ext e; simp only [E₁, Finset.mem_filter]; tauto
      unfold edgeDeg; rw [heq]; exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).1) hv
    have hE₂ : IsEvenEdgeSet G E₂ := by
      refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
      have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).2 = 0 := by
        have := congrArg Prod.snd (hcons v); simpa [Prod.snd_sum] using this
      have heq : E₂.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).2 = 1) := by
        ext e; simp only [E₂, Finset.mem_filter]; tauto
      unfold edgeDeg; rw [heq]; exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).2) hv
    have hE₃ : IsEvenEdgeSet G E₃ := by
      refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
      have hv : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), ((f e).1 + (f e).2) = 0 := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).1 = 0 := by
          have := congrArg Prod.fst (hcons v); simpa [Prod.fst_sum] using this
        have h2 : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (f e).2 = 0 := by
          have := congrArg Prod.snd (hcons v); simpa [Prod.snd_sum] using this
        rw [h1, h2, add_zero]
      have heq : E₃.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => (f e).1 + (f e).2 = 1) := by
        ext e; simp only [E₃, Finset.mem_filter]; tauto
      unfold edgeDeg; rw [heq]; exact even_card_of_sum_zmod2_eq_zero _ (fun e => (f e).1 + (f e).2) hv
    refine ⟨E₁, E₂, E₃, hE₁, hE₂, hE₃, fun e he => ?_⟩
    have h1 : e ∈ E₁ ↔ (f e).1 = 1 := by simp [E₁, he]
    have h2 : e ∈ E₂ ↔ (f e).2 = 1 := by simp [E₂, he]
    have h3 : e ∈ E₃ ↔ (f e).1 + (f e).2 = 1 := by simp [E₃, he]
    have hnz' := hnz e he
    rcases hfe : f e with ⟨a, b⟩
    rw [hfe] at hnz' h1 h2 h3
    rw [hlen3]; simp only [h1, h2, h3]
    fin_cases a <;> fin_cases b
    · exact False.elim (hnz' rfl)
    · decide
    · decide
    · decide
  · rintro ⟨E₁, E₂, E₃, hE₁, hE₂, _, hcov⟩
    rw [hasNZ4Flow_iff_two_even_cover]
    refine ⟨E₁, E₂, hE₁, hE₂, ?_⟩
    ext e
    simp only [Finset.mem_union]
    constructor
    · rintro (h1 | h2)
      · exact hE₁.1 h1
      · exact hE₂.1 h2
    · intro he
      have h2 := hcov e he
      rw [hlen3] at h2
      by_cases h1 : e ∈ E₁
      · exact Or.inl h1
      · by_cases h2' : e ∈ E₂
        · exact Or.inr h2'
        · simp [h1, h2'] at h2
          split_ifs at h2 <;> omega

/-- Every Eulerian / even-degree graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow. -/
theorem even_graph_hasNZ4Flow {G : SimpleGraph V} [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) : HasNZ4Flow G := by
  rw [hasNZ4Flow_iff_two_even_cover]
  refine ⟨G.edgeFinset, ∅, ⟨le_refl _, fun v => ?_⟩, ⟨Finset.empty_subset _, fun v => ?_⟩, by simp⟩
  · have hinc : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
      ext e; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]; rfl
    unfold edgeDeg; rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree]; exact heven v
  · exact ⟨0, by simp [edgeDeg]⟩

/-! ## Section 2: Exact Cubic Characterization (`HasNZ4Flow ↔ 3-Edge-Colorable`) -/

def colorToZ2xZ2 : Fin 3 → ZMod 2 × ZMod 2
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

def z2xZ2ToColor : ZMod 2 × ZMod 2 → Fin 3
  | (1, 0) => 0
  | (0, 1) => 1
  | (1, 1) => 2
  | (0, 0) => 0

private theorem z2xZ2ToColor_inj_nonzero {x y : ZMod 2 × ZMod 2}
    (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (heq : z2xZ2ToColor x = z2xZ2ToColor y) : x = y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    revert hx hy heq <;> decide

/-- **Reduction 3 (`cubic_hasNZ4Flow_iff_3EdgeColorable`, Tait / Tutte):**
A cubic (3-regular) finite simple graph admits a nowhere-zero `ZMod 2 × ZMod 2`-flow if and
only if it admits a proper 3-edge-coloring. -/
theorem cubic_hasNZ4Flow_iff_3EdgeColorable {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : ∀ v : V, G.degree v = 3) :
    HasNZ4Flow G ↔ ∃ c : Sym2 V → Fin 3, IsProper3EdgeColoring G c := by
  constructor
  · rintro ⟨f, hnz, hcons⟩
    refine ⟨fun e => z2xZ2ToColor (f e), fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ hceq => ?_⟩
    have hfeq : f e₁ = f e₂ := z2xZ2ToColor_inj_nonzero (hnz e₁ he₁) (hnz e₂ he₂) hceq
    -- The 3 edges incident to `v` are `{e₁, e₂, e₃}` for some third edge `e₃`.
    let Iv : Finset (Sym2 V) := G.edgeFinset.filter (v ∈ ·)
    have hIv_card : Iv.card = 3 := by
      have hinc : Iv = G.incidenceFinset v := by
        ext e; simp only [Iv, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]; rfl
      rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree, hcubic v]
    have he₁_in : e₁ ∈ Iv := Finset.mem_filter.2 ⟨he₁, hv₁⟩
    have he₂_in : e₂ ∈ Iv := Finset.mem_filter.2 ⟨he₂, hv₂⟩
    have hrest_card : ((Iv.erase e₁).erase e₂).card = 1 := by
      have he₂_er : e₂ ∈ Iv.erase e₁ := Finset.mem_erase.2 ⟨hne.symm, he₂_in⟩
      rw [Finset.card_erase_of_mem he₂_er, Finset.card_erase_of_mem he₁_in, hIv_card]
    obtain ⟨e₃, he₃_eq⟩ := Finset.card_eq_one.1 hrest_card
    have he₃_mem : e₃ ∈ (Iv.erase e₁).erase e₂ := by rw [he₃_eq]; simp
    have he₃_in : e₃ ∈ Iv := (Finset.mem_erase.1 (Finset.mem_erase.1 he₃_mem).2).2
    have hsum3 : f e₁ + f e₂ + f e₃ = (0, 0) := by
      have h1 := hcons v
      have he₂_er : e₂ ∈ Iv.erase e₁ := Finset.mem_erase.2 ⟨hne.symm, he₂_in⟩
      rw [← Finset.add_sum_erase Iv f he₁_in, ← Finset.add_sum_erase (Iv.erase e₁) f he₂_er,
        he₃_eq, Finset.sum_singleton] at h1
      simpa [add_assoc] using h1
    have hself : f e₁ + f e₁ = (0, 0) := by
      rcases f e₁ with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    have hfe₃ : f e₃ = (0, 0) := by
      rw [← hfeq, hself] at hsum3
      change (0 : ZMod 2 × ZMod 2) + f e₃ = (0, 0) at hsum3
      rwa [zero_add] at hsum3
    exact hnz e₃ (Finset.mem_filter.1 he₃_in).1 hfe₃
  · rintro ⟨c, hc⟩
    refine ⟨fun e => colorToZ2xZ2 (c e), ?_, ?_⟩
    · intro e _
      dsimp only; generalize c e = k; fin_cases k <;> decide
    · intro v
      have hcard : (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
        have hinc : G.edgeFinset.filter (v ∈ ·) = G.incidenceFinset v := by
          ext e; simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]; rfl
        rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree, hcubic v]
      have hinj : Set.InjOn c (G.edgeFinset.filter (v ∈ ·) : Set (Sym2 V)) := by
        intro e₁ he₁ e₂ he₂ hceq
        by_contra hne
        simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        exact hc e₁ he₁.1 e₂ he₂.1 hne ⟨v, he₁.2, he₂.2⟩ hceq
      have himg : (G.edgeFinset.filter (v ∈ ·)).image c = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
      have hsum : ∑ e ∈ G.edgeFinset.filter (v ∈ ·), colorToZ2xZ2 (c e) =
          ∑ k ∈ (G.edgeFinset.filter (v ∈ ·)).image c, colorToZ2xZ2 k := by
        rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h => hinj he₁ he₂ h)]
      rw [hsum, himg]
      decide

/-! ## Section 3: Necessity of Bridgelessness via Cut-Sum Conservation -/

/-- **Reduction 4 (`hasNZ4Flow_implies_bridgeless`):**
Every finite simple graph admitting a nowhere-zero `ZMod 2 × ZMod 2`-flow is bridgeless. -/
theorem hasNZ4Flow_implies_bridgeless {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasNZ4Flow G) : ∀ e ∈ G.edgeFinset, ¬ G.IsBridge e := by
  rcases h with ⟨f, hnz, hcons⟩
  intro e he hbridge
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.isBridge_iff] at hbridge
    -- Let `C` be the set of vertices reachable from `u` in `G.deleteEdges {s(u, v)}`.
    let H : SimpleGraph V := G.deleteEdges {s(u, v)}
    let C : Finset V := Finset.univ.filter (fun w => H.Reachable u w)
    have huC : u ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
    have hvC : v ∉ C := fun hv => hbridge (Finset.mem_filter.1 hv).2
    -- Sum `hcons` over all `w ∈ C`:
    have hsumC : ∑ w ∈ C, ∑ e' ∈ G.edgeFinset.filter (w ∈ ·), f e' = (0, 0) :=
      Finset.sum_eq_zero fun w _ => hcons w
    -- Swap summation order: each edge `e' ∈ G.edgeFinset` is counted `(C.filter (· ∈ e')).card` times!
    have hswap : ∑ w ∈ C, ∑ e' ∈ G.edgeFinset.filter (w ∈ ·), f e' =
        ∑ e' ∈ G.edgeFinset, (C.filter (· ∈ e')).card • f e' := by
      have h1 : ∀ w ∈ C, ∑ e' ∈ G.edgeFinset.filter (w ∈ ·), f e' =
          ∑ e' ∈ G.edgeFinset, if w ∈ e' then f e' else 0 := by
        intro w _; rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e' _
      rw [← Finset.sum_filter, Finset.sum_const]
    rw [hswap] at hsumC
    -- For every `e' ∈ G.edgeFinset` with `e' ≠ s(u, v)`, both endpoints of `e'` lie in `C` or neither does!
    have hother : ∀ e' ∈ G.edgeFinset.erase s(u, v), (C.filter (· ∈ e')).card • f e' = (0, 0) := by
      intro e' he'
      rcases Finset.mem_erase.1 he' with ⟨hne_uv, he'G⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have habG : G.Adj a b := SimpleGraph.mem_edgeFinset.1 he'G
        have habH : H.Adj a b := by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨habG, by simpa using hne_uv⟩
        have hiff : a ∈ C ↔ b ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ha => ha.trans habH.reachable, fun hb => hb.trans habH.symm.reachable⟩
        by_cases haC : a ∈ C
        · have hbC : b ∈ C := hiff.1 haC
          have hset : C.filter (· ∈ s(a, b)) = {a, b} := by
            ext w; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [hset, Finset.card_pair habG.ne]
          rcases f s(a, b) with ⟨x, y⟩
          fin_cases x <;> fin_cases y <;> decide
        · have hbC : b ∉ C := fun hb => haC (hiff.2 hb)
          have hset : C.filter (· ∈ s(a, b)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro w hw hmem
            rw [Sym2.mem_iff] at hmem
            rcases hmem with rfl | rfl <;> contradiction
          rw [hset, Finset.card_empty, zero_smul]; rfl
    -- Meanwhile, for `e' = s(u, v)`, `C.filter (· ∈ s(u, v)) = {u}` has cardinality `1`!
    have huv_filt : C.filter (· ∈ s(u, v)) = {u} := by
      ext w; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hwC, rfl | rfl⟩
        · rfl
        · exact False.elim (hvC hwC)
      · rintro rfl; exact ⟨huC, Or.inl rfl⟩
    rw [← Finset.add_sum_erase G.edgeFinset _ he, Finset.sum_eq_zero hother, add_zero,
      huv_filt, Finset.card_singleton, one_smul] at hsumC
    exact hnz s(u, v) he hsumC

end FlowEquivalences

/-! ## Section 4: Certified Petersen Graph Obstruction (`¬ HasNZ4Flow petersenGraph`) -/

section PetersenObstruction

/-- Adjacency relation of the Petersen graph `P₁₀`:
outer 5-cycle `0-1-2-3-4`, inner 5-star `5-7-9-6-8`, spokes `i ↔ i+5`. -/
def petersenAdj (u v : Fin 10) : Prop :=
  let a := u.val
  let b := v.val
  (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 = b ∨ (b + 1) % 5 = a)) ∨
  (5 ≤ a ∧ 5 ≤ b ∧ (((a - 5) + 2) % 5 = b - 5 ∨ ((b - 5) + 2) % 5 = a - 5)) ∨
  (a < 5 ∧ b = a + 5) ∨
  (b < 5 ∧ a = b + 5)

instance : DecidableRel petersenAdj := fun u v => by unfold petersenAdj; infer_instance

def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := fun u v => by
  change Decidable (petersenAdj u v); infer_instance

theorem petersen_is_cubic : ∀ v : Fin 10, petersenGraph.degree v = 3 := by decide

/-- Helper: in `ZMod 3`, three pairwise distinct elements sum to `0`. -/
private theorem fin3_sum_zero_of_pairwise_ne (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : a + b + c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hac hbc ⊢

/-- Exhaustive kernel check (`3^6 = 729` tuples): no assignment of outer-cycle colors `(o₀..o₄)`
and one inner-star color `r₀` can satisfy the `Fin 3` color-sum equations of `P₁₀`. -/
private theorem petersen_color_system_unsat :
    ∀ o₀ o₁ o₂ o₃ o₄ r₀ : Fin 3,
      let s₀ : Fin 3 := -(o₄ + o₀)
      let s₁ : Fin 3 := -(o₀ + o₁)
      let s₂ : Fin 3 := -(o₁ + o₂)
      let s₃ : Fin 3 := -(o₂ + o₃)
      let s₄ : Fin 3 := -(o₃ + o₄)
      let r₂ : Fin 3 := -(s₂ + r₀)
      let r₄ : Fin 3 := -(s₄ + r₂)
      let r₁ : Fin 3 := -(s₁ + r₄)
      let r₃ : Fin 3 := -(s₃ + r₁)
      ¬ (o₀ ≠ o₁ ∧ o₁ ≠ o₂ ∧ o₂ ≠ o₃ ∧ o₃ ≠ o₄ ∧ o₄ ≠ o₀ ∧
         r₀ ≠ s₂ ∧ r₂ ≠ s₄ ∧ r₄ ≠ s₁ ∧ r₁ ≠ s₃ ∧ r₃ ≠ s₀ ∧
         r₀ ≠ s₀ ∧ r₃ + r₀ + s₀ = 0) := by
  decide

/-- **Certified Snark Obstruction (`petersen_no_3EdgeColoring`):**
The Petersen graph `P₁₀` admits no proper 3-edge-coloring. -/
theorem petersen_no_3EdgeColoring :
    ¬ ∃ c : Sym2 (Fin 10) → Fin 3, IsProper3EdgeColoring petersenGraph c := by
  rintro ⟨c, hc⟩
  -- Extract the 5 outer cycle edge colors, 5 spoke colors, and 5 inner star edge colors.
  let o₀ := c s(0, 1); let o₁ := c s(1, 2); let o₂ := c s(2, 3); let o₃ := c s(3, 4); let o₄ := c s(4, 0)
  let s₀ := c s(0, 5); let s₁ := c s(1, 6); let s₂ := c s(2, 7); let s₃ := c s(3, 8); let s₄ := c s(4, 9)
  let r₀ := c s(5, 7); let r₂ := c s(7, 9); let r₄ := c s(9, 6); let r₁ := c s(6, 8); let r₃ := c s(8, 5)
  have hedge : ∀ (u v : Fin 10), petersenGraph.Adj u v → s(u, v) ∈ petersenGraph.edgeFinset :=
    fun u v h => SimpleGraph.mem_edgeFinset.2 h
  have hne_adj : ∀ (u v w : Fin 10), petersenGraph.Adj u v → petersenGraph.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w) := by
    intro u v w huv huw hvw
    apply hc s(u, v) (hedge u v huv) s(u, w) (hedge u w huw)
    · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvw h2
      · exact huw.ne h1
    · exact ⟨u, by simp, by simp⟩
  have hsum_v : ∀ (u a b d : Fin 10),
      petersenGraph.Adj u a → petersenGraph.Adj u b → petersenGraph.Adj u d →
      a ≠ b → a ≠ d → b ≠ d → c s(u, d) = -(c s(u, a) + c s(u, b)) := by
    intro u a b d hua hub hud hab had hbd
    have h0 := fin3_sum_zero_of_pairwise_ne (c s(u, a)) (c s(u, b)) (c s(u, d))
      (hne_adj u a b hua hub hab) (hne_adj u a d hua hud had) (hne_adj u b d hub hud hbd)
    exact eq_neg_of_add_eq_zero_right h0
  -- Express every spoke `sᵢ` and inner star edge `rᵢ` in terms of `o₀..o₄, r₀`!
  have hs₀ : s₀ = -(o₄ + o₀) := by
    simpa [s₀, o₄, o₀, Sym2.eq_swap] using hsum_v 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs₁ : s₁ = -(o₀ + o₁) := by
    simpa [s₁, o₀, o₁, Sym2.eq_swap] using hsum_v 1 0 2 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs₂ : s₂ = -(o₁ + o₂) := by
    simpa [s₂, o₁, o₂, Sym2.eq_swap] using hsum_v 2 1 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs₃ : s₃ = -(o₂ + o₃) := by
    simpa [s₃, o₂, o₃, Sym2.eq_swap] using hsum_v 3 2 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs₄ : s₄ = -(o₃ + o₄) := by
    simpa [s₄, o₃, o₄, Sym2.eq_swap] using hsum_v 4 3 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr₂ : r₂ = -(s₂ + r₀) := by
    simpa [r₂, s₂, r₀, Sym2.eq_swap] using hsum_v 7 2 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr₄ : r₄ = -(s₄ + r₂) := by
    simpa [r₄, s₄, r₂, Sym2.eq_swap] using hsum_v 9 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr₁ : r₁ = -(s₁ + r₄) := by
    simpa [r₁, s₁, r₄, Sym2.eq_swap] using hsum_v 6 1 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr₃ : r₃ = -(s₃ + r₁) := by
    simpa [r₃, s₃, r₁, Sym2.eq_swap] using hsum_v 8 3 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hclose : r₃ + r₀ + s₀ = 0 := by
    have h1 := fin3_sum_zero_of_pairwise_ne (c s(5, 8)) (c s(5, 7)) (c s(5, 0))
      (hne_adj 5 8 7 (by decide) (by decide) (by decide))
      (hne_adj 5 8 0 (by decide) (by decide) (by decide))
      (hne_adj 5 7 0 (by decide) (by decide) (by decide))
    simpa [r₃, r₀, s₀, Sym2.eq_swap] using h1
  apply petersen_color_system_unsat o₀ o₁ o₂ o₃ o₄ r₀
  rw [← hs₀, ← hs₁, ← hs₂, ← hs₃, ← hs₄, ← hr₂, ← hr₄, ← hr₁, ← hr₃]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hclose⟩
  · simpa [o₀, o₁, Sym2.eq_swap] using hne_adj 1 0 2 (by decide) (by decide) (by decide)
  · simpa [o₁, o₂, Sym2.eq_swap] using hne_adj 2 1 3 (by decide) (by decide) (by decide)
  · simpa [o₂, o₃, Sym2.eq_swap] using hne_adj 3 2 4 (by decide) (by decide) (by decide)
  · simpa [o₃, o₄, Sym2.eq_swap] using hne_adj 4 3 0 (by decide) (by decide) (by decide)
  · simpa [o₄, o₀, Sym2.eq_swap] using hne_adj 0 4 1 (by decide) (by decide) (by decide)
  · simpa [r₀, s₂, Sym2.eq_swap] using hne_adj 7 5 2 (by decide) (by decide) (by decide)
  · simpa [r₂, s₄, Sym2.eq_swap] using hne_adj 9 7 4 (by decide) (by decide) (by decide)
  · simpa [r₄, s₁, Sym2.eq_swap] using hne_adj 6 9 1 (by decide) (by decide) (by decide)
  · simpa [r₁, s₃, Sym2.eq_swap] using hne_adj 8 6 3 (by decide) (by decide) (by decide)
  · simpa [r₃, s₀, Sym2.eq_swap] using hne_adj 5 8 0 (by decide) (by decide) (by decide)
  · simpa [r₀, s₀, Sym2.eq_swap] using hne_adj 5 7 0 (by decide) (by decide) (by decide)

/-- **Certified Tutte 4-Flow Obstruction (`petersen_no_nz4Flow`):**
The Petersen graph `P₁₀` admits NO nowhere-zero `ZMod 2 × ZMod 2`-flow. -/
theorem petersen_no_nz4Flow : ¬ HasNZ4Flow petersenGraph := by
  rw [cubic_hasNZ4Flow_iff_3EdgeColorable petersen_is_cubic]
  exact petersen_no_3EdgeColoring

end PetersenObstruction

end MATH10271

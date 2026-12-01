import Mathlib

/-!
# FORM-21051: an outerplanar graph with `τ₁(G) + →ω(G) ≠ |V(G)|`

Lean formalization of a published result:

  L. Vargas Koch, L. Vogl, *The connection of the acyclic disconnection and feedback arc sets –
  On an open problem of Figueroa et al.*, Discrete Mathematics 347 (2024) 113958,
  https://doi.org/10.1016/j.disc.2024.113958 (open access, CC BY 4.0).

Their Theorem 17 gives an outerplanar graph `G` on 9 vertices with `τ₁(G) > 9 - →ω(G)`. This
refutes Theorem 15 of A. P. Figueroa, C. Hernández-Cruz, M. Olsen, *The minimum feedback arc set
problem and the acyclic disconnection for graphs*, Discrete Math. 340 (2017) 1514–1521, which
states: "If `G` is an outerplanar graph, then `→ω(G) + τ₁(G) = |V(G)|`."

The graph `G9` is the graph of Fig. 4 of Vargas Koch–Vogl. Its vertices are numbered `0, …, 8`
along the outer face. Its edges are the outer cycle `0-1-2-…-8-0` and the six chords `{0,2},
{2,4}, {4,6}, {6,8}, {0,4}, {4,8}`. The red vertices of Fig. 4 are the even ones.

Main results:
* `tau1G_G9_ge : 5 ≤ tau1G G9`. The whirlpool orientation `Dw` contains five arc-disjoint directed
  triangles, so every feedback arc set of `Dw` has at least 5 arcs.
* `acycDiscG_G9_ge : 5 ≤ acycDiscG G9`. The colouring `phi` of Fig. 4 is externally acyclic for
  every orientation, because its non-monochromatic edges form the path `0-1-…-8`.
* `theorem17` and `theorem17_exists`: `9 < τ₁(G9) + →ω(G9)`, and the paper's form
  `9 - →ω(G) < τ₁(G)` for an outerplanar graph on 9 vertices.
* `dc_fails`: the per-orientation identity (DC) fails for `Dw`.
* `figueroa_theorem15_false`: the identity `τ₁(G) + →ω(G) = |V(G)|` fails for some finite
  outerplanar graph.
-/

namespace FORM21051

/-! ## General definitions (Vargas Koch–Vogl, Definitions 1 and 2) -/

section Defs

variable {V : Type*}

/-- A digraph on `V`, given by its arc relation `R`, is acyclic when it has no directed cycle:
no vertex lies on a directed closed walk of positive length. -/
def IsAcyclic (R : V → V → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen R v v

/-- `D` is an orientation of the simple graph `G`: every arc lies on an edge, every edge receives
a direction, and no edge receives both directions. -/
def IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v, D u v → G.Adj u v) ∧ (∀ u v, G.Adj u v → D u v ∨ D v u) ∧ (∀ u v, D u v → ¬ D v u)

/-- Definition 1: `F` is a feedback arc set of the digraph `D`. It is a set of arcs of `D`, and
deleting it leaves an acyclic digraph. -/
def IsFeedbackArcSet (D : V → V → Prop) (F : Finset (V × V)) : Prop :=
  (∀ p ∈ F, D p.1 p.2) ∧ IsAcyclic (fun u v => D u v ∧ (u, v) ∉ F)

/-- Definition 1: `τ₁(D)`, the minimum cardinality of a feedback arc set of `D`. -/
noncomputable def tau1 (D : V → V → Prop) : ℕ :=
  sInf {k | ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ F.card = k}

/-- Definition 2: `φ : V → Fin ω` is an externally acyclic colouring of `D` with `ω` colours. The
map is surjective, `ω > 0`, and deleting the monochromatic arcs leaves an acyclic digraph.
(`Fin ω` plays the role of `[ω] = {1, …, ω}`.) -/
def IsExtAcyclicColoring (D : V → V → Prop) (ω : ℕ) (φ : V → Fin ω) : Prop :=
  0 < ω ∧ Function.Surjective φ ∧ IsAcyclic (fun u v => D u v ∧ φ u ≠ φ v)

/-- Definition 2: the acyclic disconnection `→ω(D)`, the largest `ω` for which an externally
acyclic colouring with `ω` colours exists. -/
noncomputable def acycDisc (D : V → V → Prop) : ℕ :=
  sSup {ω | ∃ φ : V → Fin ω, IsExtAcyclicColoring D ω φ}

/-- Definition 1: `τ₁(G)`, the maximum of `τ₁(D)` over all orientations `D` of `G`. -/
noncomputable def tau1G (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ D, IsOrientation G D ∧ tau1 D = k}

/-- Definition 2: `→ω(G)`, the minimum of `→ω(D)` over all orientations `D` of `G`. -/
noncomputable def acycDiscG (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D, IsOrientation G D ∧ acycDisc D = k}

/-- Outerplanarity, read as a drawing with every vertex on a circle and every edge a straight chord,
no two chords crossing (a one-page book embedding). The vertices are placed in the order `pos`.
No two edges `{a, c}`, `{b, d}` may interleave as `pos a < pos b < pos c < pos d`. Such a drawing
is a planar drawing with every vertex on the outer face. -/
def IsOuterplanar (G : SimpleGraph V) : Prop :=
  ∃ pos : V → ℕ, Function.Injective pos ∧
    ∀ a c, G.Adj a c → ∀ b d, G.Adj b d → ¬ (pos a < pos b ∧ pos b < pos c ∧ pos c < pos d)

end Defs

/-! ## General lemmas -/

section Lemmas

variable {V : Type*}

/-- A relation that never holds is acyclic. -/
theorem isAcyclic_of_forall_not {R : V → V → Prop} (h : ∀ u v, ¬ R u v) : IsAcyclic R := by
  intro v hv
  cases hv with
  | single h' => exact h _ _ h'
  | tail _ h' => exact h _ _ h'

/-- An antisymmetric relation whose arcs join vertices at consecutive positions of an injective
position map (so the underlying graph is a subgraph of a path) is acyclic. A walk that steps to
the right can never step back to the left, and the same holds with left and right exchanged. -/
theorem isAcyclic_of_path {R : V → V → Prop} (pos : V → ℕ) (hinj : Function.Injective pos)
    (hstep : ∀ u v, R u v → pos v = pos u + 1 ∨ pos u = pos v + 1)
    (hanti : ∀ u v, R u v → ¬ R v u) : IsAcyclic R := by
  have key : ∀ a b, Relation.TransGen R a b →
      (pos a < pos b ∧ ∃ w, R w b ∧ pos b = pos w + 1) ∨
        (pos b < pos a ∧ ∃ w, R w b ∧ pos w = pos b + 1) := by
    intro a b h
    induction h with
    | single h =>
      rcases hstep _ _ h with h' | h'
      · exact Or.inl ⟨by omega, _, h, h'⟩
      · exact Or.inr ⟨by omega, _, h, h'⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hlt, w, hw, hpw⟩ | ⟨hlt, w, hw, hpw⟩
      · rcases hstep b c hbc with h' | h'
        · exact Or.inl ⟨by omega, b, hbc, h'⟩
        · exfalso
          have hcw : c = w := hinj (by omega)
          subst hcw
          exact hanti _ _ hw hbc
      · rcases hstep b c hbc with h' | h'
        · exfalso
          have hcw : c = w := hinj (by omega)
          subst hcw
          exact hanti _ _ hw hbc
        · exact Or.inr ⟨by omega, b, hbc, h'⟩
  intro v hv
  rcases key v v hv with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl _ h

/-- A feedback arc set contains an arc of every directed triangle. -/
theorem IsFeedbackArcSet.meets_triangle {D : V → V → Prop} {F : Finset (V × V)}
    (hF : IsFeedbackArcSet D F) {a b c : V} (hab : D a b) (hbc : D b c) (hca : D c a) :
    (a, b) ∈ F ∨ (b, c) ∈ F ∨ (c, a) ∈ F := by
  by_contra h
  exact hF.2 a (.tail (.tail (.single ⟨hab, fun h1 => h (Or.inl h1)⟩)
    ⟨hbc, fun h2 => h (Or.inr (Or.inl h2))⟩) ⟨hca, fun h3 => h (Or.inr (Or.inr h3))⟩)

/-- The set of all arcs is a feedback arc set. -/
theorem isFeedbackArcSet_univ [Fintype V] (D : V → V → Prop) [DecidableRel D] :
    IsFeedbackArcSet D (Finset.univ.filter fun p : V × V => D p.1 p.2) := by
  refine ⟨fun p hp => (Finset.mem_filter.1 hp).2, isAcyclic_of_forall_not fun u v h => h.2 ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩

/-- `τ₁(D)` is attained by the set of all arcs at worst, so it is at most `|V × V|`. This shows
the infimum in `tau1` is over a nonempty set. -/
theorem tau1_le_card [Fintype V] (D : V → V → Prop) : tau1 D ≤ Fintype.card (V × V) := by
  classical
  calc tau1 D ≤ (Finset.univ.filter fun p : V × V => D p.1 p.2).card :=
        Nat.sInf_le ⟨_, isFeedbackArcSet_univ D, rfl⟩
    _ ≤ Fintype.card (V × V) := Finset.card_le_univ _

/-- A surjective colouring uses at most `|V|` colours, so the supremum in `acycDisc` is over a set
that is bounded above. -/
theorem le_card_of_isExtAcyclicColoring [Fintype V] {D : V → V → Prop} {ω : ℕ} {φ : V → Fin ω}
    (h : IsExtAcyclicColoring D ω φ) : ω ≤ Fintype.card V := by
  have h' := Fintype.card_le_of_surjective φ h.2.1
  rwa [Fintype.card_fin] at h'

/-- An externally acyclic colouring with `ω` colours shows `ω ≤ →ω(D)`. -/
theorem le_acycDisc [Fintype V] {D : V → V → Prop} {ω : ℕ} (φ : V → Fin ω)
    (h : IsExtAcyclicColoring D ω φ) : ω ≤ acycDisc D :=
  le_csSup ⟨Fintype.card V, by
    rintro k ⟨ψ, hψ⟩
    exact le_card_of_isExtAcyclicColoring hψ⟩ ⟨φ, h⟩

end Lemmas

/-! ## The graph of Fig. 4 -/

/-- The 15 edges of the graph of Fig. 4: the outer 9-cycle and the six chords. -/
def edgeList : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0),
   (0, 2), (2, 4), (4, 6), (6, 8), (0, 4), (4, 8)]

/-- The 9-vertex outerplanar graph of Vargas Koch–Vogl, Fig. 4 (a triangulated convex 9-gon). -/
def G9 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ edgeList

instance : DecidableRel G9.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ edgeList ∨ (v.val, u.val) ∈ edgeList)))

/-- `G9` is outerplanar: in the order `0, 1, …, 8` around a circle no two edges cross. -/
theorem G9_isOuterplanar : IsOuterplanar G9 :=
  ⟨fun v => v.val, Fin.val_injective, by decide⟩

/-- The arcs of the whirlpool orientation. Each of the five edge-disjoint triangles `{0,1,2}`,
`{2,3,4}`, `{4,5,6}`, `{6,7,8}`, `{0,4,8}` is a directed 3-cycle, and then so are the two remaining
faces `{0,2,4}` and `{4,6,8}`. -/
def whirlArcs : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 4),
   (6, 7), (7, 8), (8, 6), (0, 4), (4, 8), (8, 0)]

/-- The whirlpool orientation of `G9` (every interior face is a directed cycle). -/
def Dw (u v : Fin 9) : Prop := (u.val, v.val) ∈ whirlArcs

instance : DecidableRel Dw := fun u v =>
  inferInstanceAs (Decidable ((u.val, v.val) ∈ whirlArcs))

theorem Dw_isOrientation : IsOrientation G9 Dw :=
  ⟨by decide, by decide, by decide⟩

/-! ## `τ₁(G9) ≥ 5` -/

/-- Index of the directed triangle of `Dw` containing a given arc (used only for counting). -/
def triIdx (x : Fin 9 × Fin 9) : ℕ :=
  if (x.1.val, x.2.val) ∈ [(0, 1), (1, 2), (2, 0)] then 0
  else if (x.1.val, x.2.val) ∈ [(2, 3), (3, 4), (4, 2)] then 1
  else if (x.1.val, x.2.val) ∈ [(4, 5), (5, 6), (6, 4)] then 2
  else if (x.1.val, x.2.val) ∈ [(6, 7), (7, 8), (8, 6)] then 3
  else 4

/-- Every feedback arc set of the whirlpool orientation has at least 5 arcs: it must meet each of
the five arc-disjoint directed triangles. -/
theorem five_le_card_of_isFeedbackArcSet_Dw {F : Finset (Fin 9 × Fin 9)}
    (hF : IsFeedbackArcSet Dw F) : 5 ≤ F.card := by
  have h0 := hF.meets_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  have h1 := hF.meets_triangle (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide)
  have h2 := hF.meets_triangle (a := 4) (b := 5) (c := 6) (by decide) (by decide) (by decide)
  have h3 := hF.meets_triangle (a := 6) (b := 7) (c := 8) (by decide) (by decide) (by decide)
  have h4 := hF.meets_triangle (a := 0) (b := 4) (c := 8) (by decide) (by decide) (by decide)
  have hsub : Finset.range 5 ⊆ F.image triIdx := by
    intro i hi
    rw [Finset.mem_range] at hi
    interval_cases i
    · rcases h0 with h | h | h <;> exact Finset.mem_image.2 ⟨_, h, by decide⟩
    · rcases h1 with h | h | h <;> exact Finset.mem_image.2 ⟨_, h, by decide⟩
    · rcases h2 with h | h | h <;> exact Finset.mem_image.2 ⟨_, h, by decide⟩
    · rcases h3 with h | h | h <;> exact Finset.mem_image.2 ⟨_, h, by decide⟩
    · rcases h4 with h | h | h <;> exact Finset.mem_image.2 ⟨_, h, by decide⟩
  calc 5 = (Finset.range 5).card := (Finset.card_range 5).symm
    _ ≤ (F.image triIdx).card := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le

/-- `τ₁(Dw) ≥ 5`. -/
theorem five_le_tau1_Dw : 5 ≤ tau1 Dw := by
  unfold tau1
  refine le_csInf ?_ ?_
  · exact ⟨_, _, isFeedbackArcSet_univ Dw, rfl⟩
  · rintro k ⟨F, hF, rfl⟩
    exact five_le_card_of_isFeedbackArcSet_Dw hF

/-- `τ₁(G9) ≥ 5`: the maximum over orientations is at least the value at `Dw`. -/
theorem tau1G_G9_ge : 5 ≤ tau1G G9 :=
  le_trans five_le_tau1_Dw (le_csSup ⟨Fintype.card (Fin 9 × Fin 9), by
    rintro k ⟨D, -, rfl⟩
    exact tau1_le_card D⟩ ⟨Dw, Dw_isOrientation, rfl⟩)

/-! ## `→ω(G9) ≥ 5` -/

/-- The colouring of Fig. 4: the red (even) vertices share colour `0`, and the white vertices
`1, 3, 5, 7` get the colours `1, 2, 3, 4`. -/
def phi : Fin 9 → Fin 5 := ![0, 1, 0, 2, 0, 3, 0, 4, 0]

theorem phi_surjective : Function.Surjective phi := by decide

/-- The edges of `G9` that `phi` does not make monochromatic join consecutive vertices
`i, i + 1`: they form the path `0-1-…-8`. -/
theorem G9_step_of_ne : ∀ u v : Fin 9, G9.Adj u v → phi u ≠ phi v →
    v.val = u.val + 1 ∨ u.val = v.val + 1 := by
  decide

/-- `phi` is an externally acyclic colouring of every orientation of `G9`. -/
theorem phi_isExtAcyclicColoring {D : Fin 9 → Fin 9 → Prop} (hD : IsOrientation G9 D) :
    IsExtAcyclicColoring D 5 phi :=
  ⟨by norm_num, phi_surjective,
    isAcyclic_of_path (fun v : Fin 9 => v.val) Fin.val_injective
      (fun u v h => G9_step_of_ne u v (hD.1 u v h.1) h.2)
      (fun u v h h' => hD.2.2 u v h.1 h'.1)⟩

/-- `→ω(D) ≥ 5` for every orientation `D` of `G9`. -/
theorem five_le_acycDisc {D : Fin 9 → Fin 9 → Prop} (hD : IsOrientation G9 D) :
    5 ≤ acycDisc D :=
  le_acycDisc phi (phi_isExtAcyclicColoring hD)

/-- `→ω(G9) ≥ 5`: the minimum over orientations, a nonempty set because `Dw` is one. -/
theorem acycDiscG_G9_ge : 5 ≤ acycDiscG G9 := by
  unfold acycDiscG
  refine le_csInf ?_ ?_
  · exact ⟨_, Dw, Dw_isOrientation, rfl⟩
  · rintro k ⟨D, hD, rfl⟩
    exact five_le_acycDisc hD

/-! ## Theorem 17 and the failure of Theorem 15 of Figueroa et al. -/

/-- Theorem 17 for `G9`: `G9` is outerplanar on 9 vertices, and `τ₁(G9) + →ω(G9) > 9`
(equivalently the paper's `τ₁(G9) > 9 - →ω(G9)`). -/
theorem theorem17 :
    IsOuterplanar G9 ∧ Fintype.card (Fin 9) = 9 ∧ 9 < tau1G G9 + acycDiscG G9 ∧
      9 - acycDiscG G9 < tau1G G9 := by
  have h1 := tau1G_G9_ge
  have h2 := acycDiscG_G9_ge
  exact ⟨G9_isOuterplanar, Fintype.card_fin 9, by omega, by omega⟩

/-- Theorem 17 (Vargas Koch–Vogl), as stated: there is an outerplanar graph `G` on 9 vertices
with `τ₁(G) > 9 - →ω(G)`. -/
theorem theorem17_exists :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsOuterplanar G ∧ Fintype.card V = 9 ∧ 9 - acycDiscG G < tau1G G :=
  ⟨Fin 9, inferInstance, G9, theorem17.1, theorem17.2.1, theorem17.2.2.2⟩

/-- The condition (DC) also fails: the whirlpool orientation `Dw` of `G9` has
`τ₁(Dw) + →ω(Dw) > 9 = |V(G9)|`. -/
theorem dc_fails : IsOrientation G9 Dw ∧ 9 < tau1 Dw + acycDisc Dw := by
  have h1 := five_le_tau1_Dw
  have h2 := five_le_acycDisc Dw_isOrientation
  exact ⟨Dw_isOrientation, by omega⟩

/-- Theorem 15 of Figueroa, Hernández-Cruz and Olsen (2017), "if `G` is an outerplanar graph,
then `→ω(G) + τ₁(G) = |V(G)|`", is false, already for finite graphs. -/
theorem figueroa_theorem15_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      IsOuterplanar G → tau1G G + acycDiscG G = Fintype.card V := by
  intro h
  have h0 := h (Fin 9) G9 G9_isOuterplanar
  rw [Fintype.card_fin] at h0
  have h1 := tau1G_G9_ge
  have h2 := acycDiscG_G9_ge
  omega

end FORM21051

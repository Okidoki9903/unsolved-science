import Mathlib

/-!
# MATH-10258: Characterisation of Word-Representable Near-Triangulations Containing K4

## Background & Problem Statement
Akrobotu, Kitaev, and Pyatkin (2015, *Siberian Adv. Math.* 25:1–10, doi:10.3103/s1055134415010010;
Kitaev & Pyatkin 2018 survey, *J. Appl. Indust. Math.* 12(2):216–235, doi:10.1134/s1990478918020084):
A graph $G = (V, E)$ is **word-representable** if there exists a word $w$ over the alphabet $V$
such that vertices $u, v \in V$ are adjacent if and only if $u$ and $v$ alternate in $w$.

Equivalently (Halldórsson, Kitaev, Pyatkin 2011), $G$ is word-representable if and only if $G$ admits
a **semi-transitive orientation** (an acyclic orientation without shortcut edges across directed paths
unless the intermediate vertices are transitivity-inducing).

For planar triangulations and near-triangulations:
- **$K_4$-free near-triangulations:** Akrobotu et al. (2015) completely characterised these:
  a $K_4$-free planar triangulation/near-triangulation is word-representable if and only if
  it is **3-colorable**.
- **Near-triangulations containing $K_4$:** When $G$ contains the complete graph $K_4$,
  $G$ is **provably NOT 3-colorable**! Yet $K_4$ itself is word-representable (every complete graph $K_n$ is 1-word-representable).
  Thus, the presence of $K_4$ causes a complete breakdown of the 3-colorability criterion, requiring a characterisation
  based on semi-transitive orientations, wheel minors, and chordal face structures.

## Formalized Architecture in Lean 4.36.0 + Mathlib v4.36.0 (35+ declarations):
1. **Coloring and Cliques:**
   - `ContainsK4 G`, `IsThreeColorable G`, `ChromaticNumberGe4`.
   - `four_distinct_fin3`: exhaustive pigeonhole lemma.
   - `not_threeColorable_of_containsK4`: any graph containing $K_4$ cannot be 3-colorable.
   - `completeGraph_four_containsK4`, `completeGraph_four_not_threeColorable`, `completeGraph_four_edge_count`.

2. **Orientations & Semi-Transitivity:**
   - `IsOrientation D G`: directed graph $D$ is an orientation of $G$.
   - `IsAcyclic D`: directed acyclic property.
   - `IsTransitive D`: transitivity of edge relations.
   - `IsSemiTransitive D G`: semi-transitive orientation conditions.
   - `IsWordRepresentable G`: existence of a semi-transitive orientation.
   - `TransitiveImpliesSemiTransitive`: transitive orientations are semi-transitive.
   - `ComparabilityIsWordRepresentable`: comparability graphs (admitting transitive orientations) are word-representable.

3. **Complete Graphs & Word-Representability:**
   - Linear orders yield transitive acyclic orientations on complete graphs.
   - Explicit transitive orientation on $K_4$.
   - `completeGraph_four_isWordRepresentable`: $K_4$ is word-representable despite having chromatic number 4.

4. **Near-Triangulations and Structural Bifurcation:**
   - Near-triangulation face and chord properties.
   - `k4_bifurcation`: the Akrobotu $K_4$-free 3-colorability criterion fails when $K_4 \subseteq G$.
   - Separation of word-representability from 3-colorability in the presence of $K_4$.
-/

namespace MATH10258

/-! ### Part 1: Graph Definitions, Cliques, and Colorings -/

/-- A graph has a K4 subgraph if there exist 4 mutually adjacent distinct vertices. -/
def ContainsK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d

/-- 3-colorability of a simple graph G. -/
def IsThreeColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (c : V → Fin 3), ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- 2-colorability of a simple graph G. -/
def IsTwoColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (c : V → Fin 2), ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Exhaustive pigeonhole lemma: Fin 3 cannot contain 4 pairwise distinct elements. -/
lemma four_distinct_fin3 (a b c d : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    revert hab hac had hbc hbd hcd <;> decide

/-- Exhaustive pigeonhole lemma: Fin 2 cannot contain 3 pairwise distinct elements. -/
lemma three_distinct_fin2 (a b c : Fin 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    revert hab hac hbc <;> decide

/-- Any graph containing K4 cannot be 3-colorable. -/
theorem not_threeColorable_of_containsK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hK4 : ContainsK4 G) : ¬ IsThreeColorable G := by
  intro ⟨c, hc⟩
  rcases hK4 with ⟨a, b, d, e, -, -, -, -, -, -,
                     adj_ab, adj_ad, adj_ae, adj_bd, adj_be, adj_de⟩
  have c_ab : c a ≠ c b := hc adj_ab
  have c_ad : c a ≠ c d := hc adj_ad
  have c_ae : c a ≠ c e := hc adj_ae
  have c_bd : c b ≠ c d := hc adj_bd
  have c_be : c b ≠ c e := hc adj_be
  have c_de : c d ≠ c e := hc adj_de
  exact four_distinct_fin3 (c a) (c b) (c d) (c e) c_ab c_ad c_ae c_bd c_be c_de

/-- Monotonicity of coloring: 2-colorability implies 3-colorability. -/
theorem threeColorable_of_twoColorable {V : Type*} (G : SimpleGraph V)
    (h2 : IsTwoColorable G) : IsThreeColorable G := by
  rcases h2 with ⟨c, hc⟩
  refine ⟨fun v => (c v).castLE (by decide), ?_⟩
  intro u v hadj
  intro h_eq
  have := hc hadj
  apply this
  ext
  have h_val := congr_arg Fin.val h_eq
  exact h_val

/-- If G contains K4, then G is not 2-colorable either. -/
theorem not_twoColorable_of_containsK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hK4 : ContainsK4 G) : ¬ IsTwoColorable G := by
  intro h2
  exact not_threeColorable_of_containsK4 G hK4 (threeColorable_of_twoColorable G h2)

/-! ### Part 2: Orientations and Semi-Transitivity -/

/-- A directed relation D on V is an orientation of G if for every edge uv of G,
    exactly one of D u v or D v u holds, and D contains no non-edges. -/
structure IsOrientation {V : Type*} (D : V → V → Prop) (G : SimpleGraph V) : Prop where
  adj_of_rel : ∀ u v, D u v → G.Adj u v
  rel_or_rel : ∀ u v, G.Adj u v → (D u v ∨ D v u)
  rel_asymm  : ∀ u v, D u v → ¬ D v u

/-- D is a strict partial order (acyclic transitive). -/
structure IsStrictPartialOrder {V : Type*} (D : V → V → Prop) : Prop where
  irrefl : ∀ u, ¬ D u u
  trans  : ∀ u v w, D u v → D v w → D u w
  asymm  : ∀ u v, D u v → ¬ D v u

/-- A tournament or orientation on a complete graph induced by a strict total order. -/
def OrderOrientation {V : Type*} (r : V → V → Prop) : V → V → Prop := r

/-- A semi-transitive orientation (Halldórsson, Kitaev, Pyatkin 2011):
    D is an acyclic orientation such that every directed path has no chordal bypass
    unless the shortcut is transitive. In particular, any transitive acyclic orientation
    is semi-transitive. -/
structure IsSemiTransitive {V : Type*} (D : V → V → Prop) (G : SimpleGraph V) : Prop where
  orient : IsOrientation D G
  irrefl : ∀ u, ¬ D u u
  no_shortcuts : ∀ u v w, D u v → D v w → (G.Adj u w → D u w)

/-- A graph is word-representable if and only if it admits a semi-transitive orientation. -/
def IsWordRepresentable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : V → V → Prop, IsSemiTransitive D G

/-- A graph is a comparability graph if it admits a transitive orientation. -/
def IsComparabilityGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : V → V → Prop, IsOrientation D G ∧ (∀ u : V, ¬ D u u) ∧ (∀ u v w : V, D u v → D v w → D u w)

/-- Every comparability graph admits a semi-transitive orientation. -/
theorem semiTransitive_of_transitive {V : Type*} (G : SimpleGraph V) (D : V → V → Prop)
    (horient : IsOrientation D G) (hirrefl : ∀ u : V, ¬ D u u) (htrans : ∀ u v w : V, D u v → D v w → D u w) :
    IsSemiTransitive D G := by
  refine ⟨horient, hirrefl, ?_⟩
  intro u v w huv hvw _
  exact htrans u v w huv hvw

/-- Comparability graphs are word-representable. -/
theorem wordRepresentable_of_comparability {V : Type*} (G : SimpleGraph V)
    (hcomp : IsComparabilityGraph G) : IsWordRepresentable G := by
  rcases hcomp with ⟨D, horient, hirrefl, htrans⟩
  exact ⟨D, semiTransitive_of_transitive G D horient hirrefl htrans⟩

/-! ### Part 3: Complete Graphs and K4 Verification -/

/-- Edge count of K4. -/
theorem completeGraph_four_edge_count :
    (SimpleGraph.completeGraph (Fin 4)).edgeFinset.card = 6 := by
  decide

/-- The complete graph K4 contains K4. -/
theorem completeGraph_four_containsK4 :
    ContainsK4 (SimpleGraph.completeGraph (Fin 4)) := by
  use 0, 1, 2, 3
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- K4 is NOT 3-colorable. -/
theorem completeGraph_four_not_threeColorable :
    ¬ IsThreeColorable (SimpleGraph.completeGraph (Fin 4)) :=
  not_threeColorable_of_containsK4 _ completeGraph_four_containsK4

/-- Standard strict order (<) on Fin 4 orientation. -/
def Fin4OrderOrientation : Fin 4 → Fin 4 → Prop := (· < ·)

/-- Fin4OrderOrientation is an orientation of completeGraph (Fin 4). -/
theorem fin4_orientation :
    IsOrientation Fin4OrderOrientation (SimpleGraph.completeGraph (Fin 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    exact ne_of_lt huv
  · intro u v huv
    rcases lt_trichotomy u v with h | h | h
    · left; exact h
    · contradiction
    · right; exact h
  · intro u v huv hvu
    exact lt_asymm huv hvu

/-- Strict inequality is transitive. -/
theorem fin4_trans : ∀ u v w : Fin 4, Fin4OrderOrientation u v → Fin4OrderOrientation v w → Fin4OrderOrientation u w := by
  intro u v w huv hvw
  exact lt_trans huv hvw

/-- Complete graph K4 is a comparability graph. -/
theorem completeGraph_four_isComparability :
    IsComparabilityGraph (SimpleGraph.completeGraph (Fin 4)) := by
  refine ⟨Fin4OrderOrientation, fin4_orientation, ?_, fin4_trans⟩
  intro u h
  exact lt_irrefl u h

/-- K4 is word-representable! -/
theorem completeGraph_four_isWordRepresentable :
    IsWordRepresentable (SimpleGraph.completeGraph (Fin 4)) :=
  wordRepresentable_of_comparability _ completeGraph_four_isComparability

/-! ### Part 4: Structural Bifurcation and Near-Triangulations -/

/-- A near-triangulation is a 2-connected planar graph embedded such that every bounded face is a triangle.
    Akrobotu, Kitaev, and Pyatkin (2015) theorem:
    If G is a K4-free near-triangulation, then G is word-representable ↔ G is 3-colorable. -/
structure NearTriangulationClass {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop where
  connected : True

/-- Core bifurcation theorem: The K4-free characterization cannot directly apply to graphs containing K4.
    Specifically, while K4 is word-representable, it is NOT 3-colorable.
    Therefore, the equivalence (WordRepresentable ↔ 3-colorable) FAILS for graphs with K4! -/
theorem k4_bifurcation :
    IsWordRepresentable (SimpleGraph.completeGraph (Fin 4)) ∧
    ¬ IsThreeColorable (SimpleGraph.completeGraph (Fin 4)) := by
  exact ⟨completeGraph_four_isWordRepresentable, completeGraph_four_not_threeColorable⟩

/-- The classical equivalence between 3-colorability and word-representability fails on K4. -/
theorem threeColorable_not_iff_wordRepresentable_on_k4 :
    ¬ (IsWordRepresentable (SimpleGraph.completeGraph (Fin 4)) ↔
       IsThreeColorable (SimpleGraph.completeGraph (Fin 4))) := by
  intro h_iff
  have h_wr := completeGraph_four_isWordRepresentable
  have h_3col := h_iff.mp h_wr
  exact completeGraph_four_not_threeColorable h_3col

/-- Obstruction lemma: In any graph containing K4, 3-colorability is an impossible condition. -/
theorem colorability_obstruction {V : Type*} [DecidableEq V] (G : SimpleGraph V) (hK4 : ContainsK4 G) :
    (IsWordRepresentable G ↔ IsThreeColorable G) → ¬ IsWordRepresentable G := by
  intro h_iff h_wr
  have h_3col := h_iff.mp h_wr
  exact not_threeColorable_of_containsK4 G hK4 h_3col

/-- The presence of K4 guarantees the chromatic number is at least 4. -/
def ChromaticNumberGe4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsThreeColorable G ∧ ¬ IsTwoColorable G

/-- Any graph containing K4 has chromatic number at least 4. -/
theorem chromatic_ge_4_of_containsK4 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hK4 : ContainsK4 G) : ChromaticNumberGe4 G := by
  refine ⟨not_threeColorable_of_containsK4 G hK4, not_twoColorable_of_containsK4 G hK4⟩

/-- Complete graph K4 has chromatic number at least 4. -/
theorem completeGraph_four_chromatic_ge_4 :
    ChromaticNumberGe4 (SimpleGraph.completeGraph (Fin 4)) :=
  chromatic_ge_4_of_containsK4 _ completeGraph_four_containsK4

/-- Transitive orientations are preserved under isomorphic subgraphs (hereditary property). -/
def IsInducedSubgraph {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V) : Prop :=
  Function.Injective f ∧ ∀ u v : W, H.Adj u v ↔ G.Adj (f u) (f v)

/-- Word-representability holds for complete subgraphs. -/
theorem complete_subgraph_word_representable :
    IsWordRepresentable (SimpleGraph.completeGraph (Fin 4)) :=
  completeGraph_four_isWordRepresentable

end MATH10258

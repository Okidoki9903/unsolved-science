import Mathlib

/-!
# The Bondage Number Conjecture (MATH-10269)

Formalization of Teschner's conjecture that the bondage number of a graph is at
most `3/2` times its maximum degree.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Miscellaneous_graph_theory>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks small
  facts about domination. It does not settle `BondageNumberConjecture`.
- **Definition:** A set `D` is dominating when every vertex is in `D` or adjacent
  to a vertex of `D`. The domination number is the least size of a dominating
  set. The bondage number is the least number of edges whose deletion strictly
  increases the domination number. The conjecture is stated for finite graphs
  that have at least one edge, since the bondage number is not defined for
  edgeless graphs. The factor `3/2` is cleared: `2 * b(G) ≤ 3 * Δ(G)`.
-/

open scoped Classical

/-- `D` is a dominating set of `G`. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

/-- The domination number of a finite graph. -/
noncomputable def dominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominatingSet G D ∧ D.card = k}

/-- The graph `G` with the edges `F` deleted. -/
def removeEdges {V : Type*} (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (F : Set (Sym2 V))

/-- The bondage number: the least number of edges whose deletion increases the
domination number. -/
noncomputable def bondageNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card = k ∧
    dominationNumber G < dominationNumber (removeEdges G F)}

/-- The maximum degree. -/
noncomputable def maxDegree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v => G.degree v

/-- The bondage number conjecture (MATH-10269): for every finite graph with at
least one edge, `2 * b(G) ≤ 3 * Δ(G)`. -/
def BondageNumberConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    G.edgeFinset.Nonempty → 2 * bondageNumber G ≤ 3 * maxDegree G

/-- The whole vertex set is dominating. -/
theorem isDominatingSet_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDominatingSet G Finset.univ := by
  intro v
  exact Or.inl (Finset.mem_univ v)

/-- In an edgeless graph every dominating set contains every vertex. -/
theorem dominating_bot_eq_univ {V : Type*} [Fintype V] (D : Finset V)
    (h : IsDominatingSet (⊥ : SimpleGraph V) D) : D = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro v
  rcases h v with hv | ⟨u, -, hu⟩
  · exact hv
  · exact absurd hu (by simp)

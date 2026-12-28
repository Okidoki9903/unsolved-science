import Mathlib

/-!
# The Grünbaum–Nash-Williams conjecture (MATH-10241)

Every 4-vertex-connected toroidal graph has a Hamiltonian cycle.

A graph is toroidal if it has a crossing-free drawing on the torus
`𝕋² = AddCircle 1 × AddCircle 1`: distinct vertices go to distinct points, each edge
is drawn as an injective continuous curve joining its endpoints, and the drawings of
two edges meet only at shared endpoints.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- The torus `ℝ² / ℤ²`. -/
abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- A graph is 4-vertex-connected if it has at least 5 vertices and remains connected
after the deletion of any set of fewer than 4 vertices. -/
def IsFourVertexConnected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  5 ≤ Fintype.card V ∧ ∀ s : Finset V, s.card < 4 → (G.induce {v | v ∉ s}).Connected

/-- A graph is toroidal if it admits a crossing-free drawing on the torus. -/
def IsToroidal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (pos : V → Torus) (arc : V → V → Set.Icc (0 : ℝ) 1 → Torus),
    Function.Injective pos ∧
    (∀ u v, G.Adj u v → Continuous (arc u v) ∧ Function.Injective (arc u v) ∧
      arc u v ⟨0, by norm_num⟩ = pos u ∧ arc u v ⟨1, by norm_num⟩ = pos v ∧
      ∀ w, w ≠ u → w ≠ v → ∀ t, arc u v t ≠ pos w) ∧
    (∀ u v, G.Adj u v → ∀ u' v', G.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ t t', arc u v t = arc u' v' t' →
        arc u v t ∈ ({pos u, pos v} : Set Torus) ∧
        arc u v t ∈ ({pos u', pos v'} : Set Torus))

/-- A graph has a Hamiltonian cycle if some closed walk is a cycle visiting every
vertex exactly once. -/
def HasHamiltonianCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ w, w ∈ p.support

/-- The Grünbaum–Nash-Williams conjecture: every 4-vertex-connected toroidal graph has
a Hamiltonian cycle. -/
def GrunbaumNashWilliamsConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsFourVertexConnected G → IsToroidal G → HasHamiltonianCycle G

/-- A 4-vertex-connected graph has at least 5 vertices. -/
theorem four_connected_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : IsFourVertexConnected G) : 5 ≤ Fintype.card V :=
  h.1

/-- `K₅` has 5 vertices. -/
theorem k5_card : Fintype.card (Fin 5) = 5 := by decide

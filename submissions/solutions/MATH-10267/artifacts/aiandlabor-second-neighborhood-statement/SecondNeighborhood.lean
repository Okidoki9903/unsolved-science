import Mathlib

/-!
# Seymour's second neighborhood conjecture (MATH-10267)

Catalog statement: does every oriented graph contain a vertex for which there are at least
as many other vertices at distance two as at distance one?

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Graph_theory>
  - Wikipedia, Second neighborhood problem:
    <https://en.wikipedia.org/wiki/Second_neighborhood_problem>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks a directed path on
  three vertices. It does not settle the conjecture.
- **Definition:** An oriented graph is a finite directed graph with no loops and no
  two-cycles. Distances are out-distances: the first (out-)neighborhood of `v` is its set of
  out-neighbors, and the second (out-)neighborhood is the set of vertices `w ≠ v` that are
  not out-neighbors of `v` but are out-neighbors of some out-neighbor of `v`.
-/

/-- A finite oriented graph: no loops and no two-cycles. -/
structure OrientedGraph (V : Type*) where
  /-- `adj u v` means there is an arc from `u` to `v`. -/
  adj : V → V → Prop
  adjDec : DecidableRel adj
  no_loops : ∀ v, ¬ adj v v
  no_two_cycles : ∀ u v, adj u v → ¬ adj v u

attribute [instance] OrientedGraph.adjDec

/-- The out-neighbors of `v`. -/
def outNeighbors {V : Type*} [Fintype V] [DecidableEq V] (G : OrientedGraph V) (v : V) : Finset V :=
  @Finset.filter V (fun w => G.adj v w) (fun w => G.adjDec v w) Finset.univ

/-- The vertices at out-distance exactly two from `v`. -/
def secondOutNeighbors {V : Type*} [Fintype V] [DecidableEq V] (G : OrientedGraph V) (v : V) : Finset V :=
  ((outNeighbors G v).biUnion (fun u => outNeighbors G u)).filter (fun w => w ≠ v ∧ ¬ G.adj v w)

/-- MATH-10267: every finite nonempty oriented graph has a vertex whose second out-neighborhood is
at least as large as its first out-neighborhood. -/
def SecondNeighborhoodConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : OrientedGraph V),
    ∃ v : V, (outNeighbors G v).card ≤ (secondOutNeighbors G v).card

/-- The directed path `0 → 1 → 2`. -/
def path3 : OrientedGraph (Fin 3) where
  adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  adjDec := fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))
  no_loops := by decide
  no_two_cycles := by decide

theorem path3_out_zero : outNeighbors path3 0 = {1} := by
  decide

theorem path3_second_zero : secondOutNeighbors path3 0 = {2} := by
  decide

theorem path3_second_two : secondOutNeighbors path3 2 = ∅ := by
  decide

theorem path3_has_second_neighborhood_vertex :
    ∃ v : Fin 3, (outNeighbors path3 v).card ≤ (secondOutNeighbors path3 v).card := by
  exact ⟨0, by decide⟩

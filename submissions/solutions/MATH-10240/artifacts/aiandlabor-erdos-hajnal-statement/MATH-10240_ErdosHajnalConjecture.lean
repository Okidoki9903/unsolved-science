import Mathlib

/-!
# Erdős–Hajnal Conjecture
Problem ID: MATH-10240
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Subgraphs
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open SimpleGraph

/-- The Erdős–Hajnal conjecture states that for any graph H, there exists a constant c > 0 
such that any graph G not containing H as an induced subgraph has a clique or 
independent set of size at least |V(G)|^c. -/
noncomputable def ErdosHajnalConjecture : Prop :=
  ∀ m : ℕ, ∀ H : SimpleGraph (Fin m), ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ u v, H.Adj u v ↔ G.Adj (f u) (f v)) →
    ∃ k : ℕ, (n : ℝ) ^ c ≤ (k : ℝ) ∧
      ((∃ s : Finset (Fin n), s.card = k ∧ G.IsClique (s : Set (Fin n))) ∨
       (∃ s : Finset (Fin n), s.card = k ∧ G.IsIndepSet (s : Set (Fin n))))

/-- Any singleton set in a simple graph is a clique. -/
theorem singleton_is_clique {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.IsClique ({v} : Set (Fin n)) :=
  SimpleGraph.isClique_singleton v

/-- Any singleton set in a simple graph is an independent set. -/
theorem singleton_is_indep {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.IsIndepSet ({v} : Set (Fin n)) :=
  Set.pairwise_singleton v _

/-- The empty set is an independent set in any simple graph. -/
theorem empty_is_indep {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsIndepSet (∅ : Set (Fin n)) :=
  Set.pairwise_empty _

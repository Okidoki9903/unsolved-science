import Mathlib

/-!
# The Unfriendly Partition Conjecture (MATH-10251)

Formalization of the conjecture that every countable graph has an unfriendly partition.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Subgraphs>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks two small
  finite examples. It does not settle `UnfriendlyPartitionConjecture`.
- **Definition:** A partition of the vertices into two parts `A`, `B` is unfriendly
  when every vertex has at least as many neighbours in the opposite part as in its
  own part. Since a vertex of a countable graph may have infinitely many neighbours,
  "at least as many" is compared by cardinality (`Cardinal.mk`), not by `Set.ncard`
  (which is `0` on infinite sets).
-/

/-- `A`, `B` form an unfriendly partition of the vertices of `G`. -/
def IsUnfriendlyPartition {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  A ∪ B = Set.univ ∧ Disjoint A B ∧
  (∀ v ∈ A, Cardinal.mk ↑(G.neighborSet v ∩ A) ≤ Cardinal.mk ↑(G.neighborSet v ∩ B)) ∧
  (∀ v ∈ B, Cardinal.mk ↑(G.neighborSet v ∩ B) ≤ Cardinal.mk ↑(G.neighborSet v ∩ A))

/-- The unfriendly partition conjecture (MATH-10251): every countable graph has an
unfriendly partition into two parts. -/
def UnfriendlyPartitionConjecture : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V), ∃ A B : Set V, IsUnfriendlyPartition G A B

/-- An edgeless graph has the unfriendly partition `(univ, ∅)`. -/
theorem empty_graph_unfriendly {V : Type*} :
    ∃ A B : Set V, IsUnfriendlyPartition (⊥ : SimpleGraph V) A B := by
  refine ⟨Set.univ, ∅, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro v _
    simp [SimpleGraph.neighborSet]
  · intro v hv
    simp at hv

/-- The complete graph on two vertices has the unfriendly partition `({0}, {1})`. -/
theorem complete_graph_two_unfriendly :
    ∃ A B : Set (Fin 2), IsUnfriendlyPartition (⊤ : SimpleGraph (Fin 2)) A B := by
  refine ⟨{0}, {1}, ?_, ?_, ?_, ?_⟩
  · ext x
    fin_cases x <;> simp
  · rw [Set.disjoint_singleton]
    decide
  · intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst hv
    have h : (⊤ : SimpleGraph (Fin 2)).neighborSet (0 : Fin 2) ∩ {0} = ∅ := by
      ext x; fin_cases x <;> simp
    rw [h]
    exact Cardinal.mk_le_mk_of_subset (Set.empty_subset _)
  · intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst hv
    have h : (⊤ : SimpleGraph (Fin 2)).neighborSet (1 : Fin 2) ∩ {1} = ∅ := by
      ext x; fin_cases x <;> simp
    rw [h]
    exact Cardinal.mk_le_mk_of_subset (Set.empty_subset _)

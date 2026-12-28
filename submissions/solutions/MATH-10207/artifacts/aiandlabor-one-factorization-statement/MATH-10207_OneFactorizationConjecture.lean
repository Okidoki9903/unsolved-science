import Mathlib

/-!
# The 1-Factorization Conjecture (MATH-10207)

Formalization of the 1-factorization conjecture: if `n` is odd and `k ≥ n`, or
`n` is even and `k ≥ n - 1`, then a `k`-regular graph with `2 * n` vertices is
1-factorable.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Graph_coloring_and_labeling>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks small
  facts about perfect matchings. It does not settle `OneFactorizationConjecture`.
- **Definition:** A 1-factor is a perfect matching (`Subgraph.IsPerfectMatching`).
  A graph is 1-factorable when its edge set is the disjoint union of the edge
  sets of a finite family of perfect matchings.
-/

/-- `G` is 1-factorable: its edges split into pairwise disjoint perfect matchings. -/
def IsOneFactorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (F : Fin m → G.Subgraph),
    (∀ i, (F i).IsPerfectMatching) ∧
    (∀ i j, i ≠ j → Disjoint (F i).edgeSet (F j).edgeSet) ∧
    (⋃ i, (F i).edgeSet) = G.edgeSet

/-- The 1-factorization conjecture (MATH-10207). -/
def OneFactorizationConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n k : ℕ), Fintype.card V = 2 * n → G.IsRegularOfDegree k →
    ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) → IsOneFactorable G

/-- The empty family of perfect matchings covers exactly the edgeless graph. -/
theorem isOneFactorable_bot {V : Type*} : IsOneFactorable (⊥ : SimpleGraph V) := by
  refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
  · intro i; exact i.elim0
  · intro i; exact i.elim0
  · ext e
    simp

/-- A perfect matching is a matching. -/
theorem perfectMatching_isMatching {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (h : M.IsPerfectMatching) : M.IsMatching :=
  h.1

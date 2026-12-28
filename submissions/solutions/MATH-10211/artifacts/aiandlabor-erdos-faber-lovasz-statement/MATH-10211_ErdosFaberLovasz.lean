import Mathlib

/-!
# The Erdős–Faber–Lovász Conjecture (MATH-10211)

Formalization of the conjecture that any union of `n` cliques, each pair of which
shares at most one vertex, has chromatic number at most `n`.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Graph_coloring_and_labeling>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that a
  single clique is covered by the construction. It does not settle
  `ErdosFaberLovaszConjecture`.
- **Definition:** The union of the cliques `C i` is the graph whose edges are the
  pairs of distinct vertices lying together in some clique `C i`.
-/

/-- The graph that is the union of the cliques `C i`, `i : Fin n`. -/
def cliqueUnion {V : Type*} {n : ℕ} (C : Fin n → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i, u ∈ C i ∧ v ∈ C i
  symm := ⟨by
    rintro u v ⟨hne, i, hu, hv⟩
    exact ⟨hne.symm, i, hv, hu⟩⟩
  loopless := ⟨by
    rintro u ⟨hne, -⟩
    exact hne rfl⟩

/-- The Erdős–Faber–Lovász conjecture (MATH-10211): if any two distinct cliques
share at most one vertex, the union of `n` cliques is `n`-colorable. -/
def ErdosFaberLovaszConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (C : Fin n → Finset V),
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) → (cliqueUnion C).Colorable n

theorem cliqueUnion_adj {V : Type*} {n : ℕ} (C : Fin n → Finset V) (u v : V) :
    (cliqueUnion C).Adj u v ↔ u ≠ v ∧ ∃ i, u ∈ C i ∧ v ∈ C i :=
  Iff.rfl

/-- A single clique on three vertices is 1-clique union; its vertices are pairwise adjacent. -/
theorem cliqueUnion_single_adj :
    (cliqueUnion (fun _ : Fin 1 => (Finset.univ : Finset (Fin 3)))).Adj 0 1 := by
  exact ⟨by decide, 0, Finset.mem_univ _, Finset.mem_univ _⟩

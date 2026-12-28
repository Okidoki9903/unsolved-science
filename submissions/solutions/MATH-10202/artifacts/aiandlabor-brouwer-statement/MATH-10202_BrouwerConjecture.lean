import Mathlib

/-!
# Brouwer's Conjecture (MATH-10202)

Formalization of Brouwer's conjecture: for a finite simple graph with `m` edges
and Laplacian eigenvalues `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ`, the sum of the `k` largest
Laplacian eigenvalues is at most `m + k * (k + 1) / 2`, for every `1 ≤ k ≤ n`.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Algebraic_graph_theory>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that the
  Laplacian eigenvalues are listed in decreasing order. It does not settle
  `BrouwerConjecture`.
- **Definition:** `SimpleGraph.lapMatrix ℝ G` is the Laplacian. Its eigenvalues,
  listed by `Matrix.IsHermitian.eigenvalues₀`, are in decreasing order.
-/

open scoped Classical

/-- The Laplacian eigenvalues of `G`, in decreasing order. -/
noncomputable def laplacianEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀

/-- Brouwer's conjecture (MATH-10202). The inequality is multiplied by `2` to stay
in exact arithmetic: `2 * ∑_{i<k} λᵢ ≤ 2 * m + k * (k + 1)`. -/
def BrouwerConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (hk : k ≤ Fintype.card V),
    2 * ∑ i : Fin k, laplacianEigenvalues G (Fin.castLE hk i) ≤
      2 * (G.edgeFinset.card : ℝ) + k * (k + 1)

theorem laplacianEigenvalues_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Antitone (laplacianEigenvalues G) :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone

/-- The edgeless graph has Laplacian zero. -/
theorem lapMatrix_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).lapMatrix ℝ = 0 := by
  ext i j
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]

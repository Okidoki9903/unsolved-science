import Mathlib

/-!
# Maximum pathwidth of cubic graphs
Problem ID: MATH-10245
Source: https://en.wikipedia.org/wiki/Pathwidth
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open SimpleGraph Finset

/-- A path decomposition of width at most w. -/
def HasCubicPathDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (X : Fin (m + 1) → Finset (Fin n)),
    (∀ v, ∃ i, v ∈ X i) ∧
    (∀ u v, G.Adj u v → ∃ i, {u, v} ⊆ X i) ∧
    (∀ v i j k, i ≤ k → k ≤ j → v ∈ X i → v ∈ X j → v ∈ X k) ∧
    (∀ i, (X i).card ≤ w + 1)

/-- Pathwidth of a cubic graph. -/
noncomputable def cubicPathwidth {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {w | HasCubicPathDecomposition G w}

/-- Maximum pathwidth of cubic graphs on n vertices. -/
noncomputable def cubicMaxPathwidth (n : ℕ) : ℕ :=
  sSup {w | ∃ G : SimpleGraph (Fin n), (∀ v, (G.neighborSet v).ncard = 3) ∧ w = cubicPathwidth G}

/-- The open problem: determine the function f(n) for the maximum pathwidth of cubic graphs. -/
def CubicGraphPathwidthProblem (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → cubicMaxPathwidth n = f n

/-- A single bag containing all vertices is a valid path decomposition of width n. -/
theorem cubic_trivial_path_decomposition {n : ℕ} (G : SimpleGraph (Fin n)) :
    HasCubicPathDecomposition G n := by
  refine ⟨0, fun _ => univ, ?_, ?_, ?_, ?_⟩
  · intro v; exact ⟨0, mem_univ v⟩
  · intro u v _; exact ⟨0, by simp⟩
  · intro v i j k _ _ _ _; exact mem_univ v
  · intro i; simp

/-- Path decompositions remain valid when the allowed width is increased. -/
theorem cubic_path_decomposition_mono {n : ℕ} (G : SimpleGraph (Fin n)) (w1 w2 : ℕ) :
    w1 ≤ w2 → HasCubicPathDecomposition G w1 → HasCubicPathDecomposition G w2 := by
  rintro h ⟨m, X, h1, h2, h3, h4⟩
  exact ⟨m, X, h1, h2, h3, fun i => (h4 i).trans (Nat.succ_le_succ h)⟩

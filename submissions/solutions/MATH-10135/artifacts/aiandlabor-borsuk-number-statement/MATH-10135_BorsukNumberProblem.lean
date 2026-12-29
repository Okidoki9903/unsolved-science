import Mathlib

/-!
# Borsuk's Problem (MATH-10135)
Source: https://en.wikipedia.org/wiki/Borsuk's_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
Borsuk's original conjecture, that n + 1 pieces suffice, is false in high dimensions; determining sharp general bounds remains open.
-/

/-- BorsukCover n k means every bounded set S of positive diameter admits a cover by k subsets of smaller diameter. -/
def BorsukCover (n k : ℕ) : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin n))), Bornology.IsBounded S → 0 < Metric.diam S →
    ∃ P : Fin k → Set (EuclideanSpace ℝ (Fin n)), S ⊆ ⋃ i, P i ∧ ∀ i, Metric.diam (P i) < Metric.diam S

/-- The Borsuk number is the minimum k such that a Borsuk cover exists. -/
noncomputable def borsukNumber (n : ℕ) : ℕ := sInf {k : ℕ | BorsukCover n k}

/-- BorsukNumberProblem states that a function a equals the Borsuk number for all n >= 1. -/
def BorsukNumberProblem (a : ℕ → ℕ) : Prop := ∀ n : ℕ, 1 ≤ n → a n = borsukNumber n

/-- BorsukBounds defines the lower and upper bounds for the Borsuk number. -/
def BorsukBounds (lower upper : ℕ → ℕ) : Prop := ∀ n : ℕ, 1 ≤ n → lower n ≤ borsukNumber n ∧ borsukNumber n ≤ upper n

/-- The Borsuk number of the given dimension bounds satisfy the Borsuk bounds. -/
theorem borsukBounds_self : BorsukBounds borsukNumber borsukNumber :=
  fun _ _ => ⟨le_rfl, le_rfl⟩

/-- An answer to Borsuk's problem determines valid lower and upper bounds. -/
theorem borsukNumberProblem_bounds {a : ℕ → ℕ} (h : BorsukNumberProblem a) :
    BorsukBounds a a := by
  intro n hn
  rw [h n hn]
  exact ⟨le_rfl, le_rfl⟩

/-- The Borsuk number is well-defined as the infimum of a non-empty set. -/
theorem borsukNumber_exists {n : ℕ} (h : ∃ k, BorsukCover n k) : ∃ k, k ∈ {k : ℕ | BorsukCover n k} :=
  h

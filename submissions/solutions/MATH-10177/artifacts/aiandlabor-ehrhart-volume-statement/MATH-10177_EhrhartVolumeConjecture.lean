import Mathlib

/-!
# Ehrhart's Volume Conjecture
Problem ID: MATH-10177
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Euclidean_geometry
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory EuclideanSpace Set Topology

/-- The volume of a convex body K is bounded by a function of its dimension if the center of mass is the unique interior lattice point. -/
noncomputable def EhrhartVolumeConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x ∈ interior K, (∀ i, ∃ z : ℤ, x i = (z : ℝ)) → x = (volume K).toReal⁻¹ • ∫ y in K, y) →
    ((volume K).toReal⁻¹ • ∫ y in K, y) ∈ interior K →
    (∀ i, ∃ z : ℤ, ((volume K).toReal⁻¹ • ∫ y in K, y) i = (z : ℝ)) →
    (volume K).toReal ≤ ((n : ℝ) + 1) ^ n / (n.factorial : ℝ)

/-- Factorial of a positive integer is at least 1. -/
theorem factorial_pos (n : ℕ) : 0 < n.factorial :=
  Nat.factorial_pos n

/-- The interior of a set is a subset of the set itself. -/
theorem interior_subset_self {α : Type*} [TopologicalSpace α] (K : Set α) : interior K ⊆ K :=
  interior_subset

/-- A singleton set in Euclidean space is compact. -/
theorem singleton_compact {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : IsCompact ({x} : Set (EuclideanSpace ℝ (Fin n))) :=
  isCompact_singleton

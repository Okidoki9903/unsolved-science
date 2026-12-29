import Mathlib

/-!
# Kakeya Set Conjecture
Problem ID: MATH-10182
Source: https://en.wikipedia.org/wiki/Kakeya_set
Author: AIandLabor

Status: This is an open question; this file records the statement and does not settle it.
The cases n = 1, 2 (Davies 1971) and n = 3 (Wang–Zahl 2025) are settled.
This file formalizes the Hausdorff dimension version; Minkowski dimension is not included.
-/

open MeasureTheory

/-- A set S is a Kakeya set if it contains a unit line segment in every direction. -/
def IsKakeyaSet {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S

/-- The Kakeya set conjecture states that every Kakeya set in ℝⁿ has Hausdorff dimension n. -/
noncomputable def KakeyaSetConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsKakeyaSet S → dimH S = n

/-- The entire Euclidean space is a Kakeya set. -/
theorem univ_isKakeyaSet {n : ℕ} :
    IsKakeyaSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ _ => ⟨0, Set.subset_univ _⟩

/-- Every Kakeya set contains the starting point of a unit segment. -/
theorem isKakeyaSet_exists_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsKakeyaSet S) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ∃ a, a ∈ S := by
  obtain ⟨a, ha⟩ := h v hv
  exact ⟨a, ha (left_mem_affineSegment ℝ a (a + v))⟩

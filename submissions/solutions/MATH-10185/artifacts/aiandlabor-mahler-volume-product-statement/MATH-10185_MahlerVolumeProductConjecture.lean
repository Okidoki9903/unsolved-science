import Mathlib

/-!
# Mahler's Conjecture (Centrally Symmetric Case)
Problem ID: MATH-10185
Source: https://en.wikipedia.org/wiki/Mahler_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory EuclideanSpace Set Topology

/-- The polar body of a set K in Euclidean space. -/
def polarBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ x ∈ K, inner ℝ x y ≤ 1}

/-- Mahler's conjecture for centrally symmetric convex bodies. -/
noncomputable def MahlerVolumeProductConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (4 : ℝ)^n / (n.factorial : ℝ) ≤ (volume K).toReal * (volume (polarBody K)).toReal

/-- The origin is always contained in the polar body of any set K. -/
theorem polarBody_contains_zero {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ polarBody K := by
  intro x _
  simp

/-- The polar body of a centrally symmetric set is centrally symmetric. -/
theorem polarBody_centrally_symmetric {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (h : ∀ x ∈ K, -x ∈ K) : ∀ y ∈ polarBody K, -y ∈ polarBody K := by
  intro y hy x hx
  have := hy (-x) (h x hx)
  simpa [inner_neg_left, inner_neg_right] using this

/-- A point of `K` pairs with a point of the polar body to at most `1`. -/
theorem inner_le_one_of_mem_polarBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) (hy : y ∈ polarBody K) : inner ℝ x y ≤ 1 :=
  hy x hx

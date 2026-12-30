import Mathlib

/-!
# Pompeiu problem (MATH-10061)

Problem ID: MATH-10061
Source: https://en.wikipedia.org/wiki/Pompeiu_problem
Author: AIandLabor

The Pompeiu problem asks whether a bounded domain in the Euclidean plane, homeomorphic to a closed disk and having smooth boundary, must be a disk whenever some nonzero continuous function has integral zero over every congruent copy of the domain.

This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory

/-- The Euclidean plane. -/
abbrev PompeiuPlane := EuclideanSpace ℝ (Fin 2)

/-- A compact set is a smooth disk if it is homeomorphic to the closed unit disk and its boundary is locally the zero set of a smooth function with nonzero derivative. -/
def IsSmoothPompeiuDisk (K : Set PompeiuPlane) : Prop :=
  Nonempty (K ≃ₜ Metric.closedBall (0 : PompeiuPlane) 1) ∧
    (interior K).Nonempty ∧
    ∀ x ∈ frontier K, ∃ (U : Set PompeiuPlane) (g : PompeiuPlane → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g U ∧
      fderiv ℝ g x ≠ 0 ∧ g x = 0 ∧
      ∀ y ∈ U, y ∈ K ↔ g y ≤ 0

/-- The Pompeiu problem asks whether every smooth disk admitting a nonzero continuous function whose integrals vanish over all of its congruent copies is itself a Euclidean disk. -/
def PompeiuProblem : Prop :=
  ∀ K : Set PompeiuPlane, IsSmoothPompeiuDisk K →
    ∀ f : PompeiuPlane → ℝ, Continuous f → f ≠ 0 →
      (∀ T : PompeiuPlane ≃ᵢ PompeiuPlane, ∫ x in T '' K, f x = 0) →
      ∃ (c : PompeiuPlane) (r : ℝ), 0 < r ∧ K = Metric.closedBall c r

/-- The integral of the zero function vanishes over every image of a set. -/
theorem pompeiu_integral_zero (K : Set PompeiuPlane) (T : PompeiuPlane ≃ᵢ PompeiuPlane) :
    ∫ _x in T '' K, (0 : ℝ) = 0 := by
  simp

/-- Every smooth Pompeiu disk is compact. -/
theorem isSmoothPompeiuDisk_isCompact {K : Set PompeiuPlane} (h : IsSmoothPompeiuDisk K) :
    IsCompact K := by
  obtain ⟨⟨e⟩, _⟩ := h
  have : CompactSpace (Metric.closedBall (0 : PompeiuPlane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace K := e.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr this

/-- An isometry preserves the Lebesgue volume of a set. -/
theorem pompeiu_volume_image (K : Set PompeiuPlane) (v : PompeiuPlane) :
    volume ((fun x => v + x) '' K) = volume K := by
  rw [Set.image_add_left]
  simp

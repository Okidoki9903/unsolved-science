import Mathlib

/-!
# Furstenberg's ×2, ×3 Conjecture
Problem ID: MATH-10091
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Dynamical_systems
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory

/-- The circle group R/Z. -/
abbrev FurstenbergCircle := AddCircle (1 : ℝ)

/-- Furstenberg's ×2, ×3 conjecture. Ergodicity refers to the joint action of the two maps. -/
noncomputable def FurstenbergTwoThreeConjecture : Prop :=
  ∀ (μ : Measure FurstenbergCircle), IsProbabilityMeasure μ →
    (MeasurePreserving (fun x : FurstenbergCircle => 2 • x) μ μ ∧
    MeasurePreserving (fun x : FurstenbergCircle => 3 • x) μ μ ∧
    (∀ s : Set FurstenbergCircle, MeasurableSet s →
      (μ (((fun x : FurstenbergCircle => 2 • x) ⁻¹' s) \ s ∪ (s \ (fun x : FurstenbergCircle => 2 • x) ⁻¹' s)) = 0 ∧
       μ (((fun x : FurstenbergCircle => 3 • x) ⁻¹' s) \ s ∪ (s \ (fun x : FurstenbergCircle => 3 • x) ⁻¹' s)) = 0) →
      (μ s = 0 ∨ μ sᶜ = 0))) →
    (μ = AddCircle.haarAddCircle ∨ ∃ F : Finset FurstenbergCircle, μ (F : Set FurstenbergCircle)ᶜ = 0)

/-- Both doubling and tripling fix the point 0 on the circle. -/
theorem furstenberg_zero_fixed :
    2 • (0 : FurstenbergCircle) = 0 ∧ 3 • (0 : FurstenbergCircle) = 0 := by
  simp

/-- The doubling and tripling maps commute on the circle. -/
theorem furstenberg_maps_commute (x : FurstenbergCircle) : 2 • (3 • x) = 3 • (2 • x) := by
  simp only [smul_smul]
  norm_num

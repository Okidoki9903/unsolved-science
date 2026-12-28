import Mathlib

/-!
# Rokhlin's multiple mixing problem (MATH-10098)

Are all strongly mixing measure-preserving systems also strongly 3-mixing?

A measure-preserving system is a probability space `(X, μ)` together with a
measure-preserving map `T : X → X`. It is strongly mixing if
`μ (A ∩ T⁻ⁿ B) → μ A * μ B` as `n → ∞`, and strongly 3-mixing if
`μ (A ∩ T⁻ᵃ B ∩ T⁻⁽ᵃ⁺ᵇ⁾ C) → μ A * μ B * μ C` as `a, b → ∞` independently.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

open MeasureTheory Filter

/-- Strong mixing of a measure-preserving transformation `T` of `(X, μ)`:
`μ (A ∩ T⁻ⁿ B) → μ A * μ B` as `n → ∞`, for all measurable `A`, `B`. -/
def IsStronglyMixing {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => μ (A ∩ T^[n] ⁻¹' B)) atTop (nhds (μ A * μ B))

/-- Strong 3-mixing: `μ (A ∩ T⁻ᵃ B ∩ T⁻⁽ᵃ⁺ᵇ⁾ C) → μ A * μ B * μ C` as `a → ∞` and
`b → ∞` (filter `atTop ×ˢ atTop` on `ℕ × ℕ`). -/
def IsStrongly3Mixing {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : X → X) : Prop :=
  ∀ A B C : Set X, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    Tendsto (fun p : ℕ × ℕ => μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' C))
      (atTop ×ˢ atTop) (nhds (μ A * μ B * μ C))

/-- Rokhlin's multiple mixing problem: every strongly mixing measure-preserving
transformation of a probability space is strongly 3-mixing. -/
def RokhlinMultipleMixingProblem : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X),
    MeasurePreserving T μ μ → IsStronglyMixing μ T → IsStrongly3Mixing μ T

/-- The identity of a one-point probability space is measure preserving. -/
theorem onePoint_measurePreserving :
    MeasurePreserving (id : PUnit → PUnit) (Measure.dirac PUnit.unit) (Measure.dirac PUnit.unit) :=
  MeasurePreserving.id _

/-- The identity of a one-point probability space is strongly mixing. -/
theorem onePoint_stronglyMixing :
    IsStronglyMixing (Measure.dirac PUnit.unit) (id : PUnit → PUnit) := by
  intro A B _ _
  simp only [Function.iterate_id, Set.preimage_id]
  by_cases hA : PUnit.unit ∈ A <;> by_cases hB : PUnit.unit ∈ B <;>
    simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator, hA, hB,
      Set.mem_inter_iff]

/-- The identity of a one-point probability space is strongly 3-mixing. -/
theorem onePoint_strongly3Mixing :
    IsStrongly3Mixing (Measure.dirac PUnit.unit) (id : PUnit → PUnit) := by
  intro A B C _ _ _
  simp only [Function.iterate_id, Set.preimage_id]
  by_cases hA : PUnit.unit ∈ A <;> by_cases hB : PUnit.unit ∈ B <;>
    by_cases hC : PUnit.unit ∈ C <;>
    simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator, hA, hB, hC,
      Set.mem_inter_iff]

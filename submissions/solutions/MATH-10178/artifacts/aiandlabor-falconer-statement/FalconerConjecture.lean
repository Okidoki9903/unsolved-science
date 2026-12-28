import Mathlib

/-!
# Falconer's conjecture (MATH-10178)

Catalog statement: sets of Hausdorff dimension greater than d/2 in \mathbb{R}^d must have a distance set of nonzero Lebesgue measure

The formal definition uses the standard restrictions to d ≥ 2 and compact sets.

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Euclidean_geometry>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- The set of Euclidean distances between points of E. -/
def distanceSet {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}

/-- MATH-10178: for d ≥ 2, every compact subset of Euclidean d-space with Hausdorff
dimension greater than d/2 has a distance set of nonzero Lebesgue measure. -/
def FalconerConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E →
    ENNReal.ofReal ((d : ℝ) / 2) < dimH E →
      MeasureTheory.volume (distanceSet E) ≠ 0

theorem distanceSet_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    distanceSet ({x} : Set (EuclideanSpace ℝ (Fin d))) = {0} := by
  ext r
  constructor
  · rintro ⟨a, ha, b, hb, hr⟩
    simp only [Set.mem_singleton_iff] at ha hb ⊢
    subst a
    subst b
    simpa using hr.symm
  · intro hr
    simp only [Set.mem_singleton_iff] at hr
    exact ⟨x, rfl, x, rfl, by simpa using hr.symm⟩

theorem distanceSet_singleton_measure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.volume (distanceSet ({x} : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  rw [distanceSet_singleton]
  exact MeasureTheory.measure_singleton 0

theorem distanceSet_empty {d : ℕ} :
    distanceSet (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  ext r
  simp [distanceSet]

import Mathlib

/-!
# Polynomial multiple recurrence for arbitrary measure-preserving transformations (ARXM-30049)

Problem ID: ARXM-30049
Source: https://arxiv.org/abs/1103.3808v3
Author: AIandLabor

Problem 21 of Frantzikinakis asks for polynomial multiple recurrence along the times m + p_i(n) for arbitrary, not necessarily commuting, invertible measure-preserving transformations. Here m and n are positive integers, which excludes the trivial choice m = n = 0. The polynomials have integer coefficients and zero constant term.

This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory

/-- The integer iterates of an invertible self-map. -/
def recurrenceIterate {X : Type*} (T : Equiv.Perm X) (k : ℤ) : X → X :=
  ⇑(T ^ k)

/-- Problem 21: distinct integer polynomials with zero constant term give
multiple recurrence times for every finite family of invertible measure-preserving
transformations. -/
def NoncommutingPolynomialRecurrence : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ℓ : ℕ) (T : Fin ℓ → Equiv.Perm X),
    (∀ i, MeasurePreserving (T i) μ μ ∧ MeasurePreserving (T i).symm μ μ) →
    ∀ p : Fin ℓ → Polynomial ℤ,
      Function.Injective p → (∀ i, (p i).coeff 0 = 0) →
      ∀ A : Set X, MeasurableSet A → 0 < μ A →
        ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
          0 < μ (A ∩ ⋂ i, (recurrenceIterate (T i) ((m : ℤ) + (p i).eval (n : ℤ))) ⁻¹' A)

/-- At time zero every polynomial with zero constant term vanishes, so the
corresponding iterate is the identity. -/
theorem recurrenceIterate_zero {X : Type*} (T : Equiv.Perm X) (x : X) :
    recurrenceIterate T 0 x = x := by
  simp [recurrenceIterate]

/-- The zero polynomial vanishes at zero. -/
theorem recurrence_zero_polynomial : (0 : Polynomial ℤ).coeff 0 = 0 := by
  simp

/-- The claimed recurrence holds for a family of identity transformations. -/
theorem noncommutingPolynomialRecurrence_identity
    (X : Type) [MeasurableSpace X] (μ : Measure X) (ℓ : ℕ)
    (p : Fin ℓ → Polynomial ℤ) (A : Set X) (hA : 0 < μ A) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      0 < μ (A ∩ ⋂ i, (recurrenceIterate (1 : Equiv.Perm X)
        ((m : ℤ) + (p i).eval (n : ℤ))) ⁻¹' A) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  simpa [recurrenceIterate] using hA

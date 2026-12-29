import Mathlib

/-!
# Four Exponentials Conjecture
Problem ID: MATH-10385
Source: https://en.wikipedia.org/wiki/Four_exponentials_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Complex

/-- A number is transcendental over the rationals if it is not algebraic. -/
def IsTranscendentalRat (z : ℂ) : Prop := Transcendental ℚ z

/-- The Four Exponentials Conjecture states that for two pairs of complex numbers 
linearly independent over the rationals, at least one of the four exponentials 
exp(x_i * y_j) is transcendental. -/
noncomputable def FourExponentialsConjecture : Prop :=
  ∀ x1 x2 y1 y2 : ℂ,
    (∀ a b : ℚ, (a : ℂ) * x1 + (b : ℂ) * x2 = 0 → a = 0 ∧ b = 0) →
    (∀ a b : ℚ, (a : ℂ) * y1 + (b : ℂ) * y2 = 0 → a = 0 ∧ b = 0) →
    IsTranscendentalRat (exp (x1 * y1)) ∨ IsTranscendentalRat (exp (x1 * y2)) ∨
    IsTranscendentalRat (exp (x2 * y1)) ∨ IsTranscendentalRat (exp (x2 * y2))

/-- If x1 is zero, then x1 and x2 are linearly dependent over ℚ. -/
theorem zero_implies_dependent (x2 : ℂ) :
    ¬ (∀ a b : ℚ, (a : ℂ) * 0 + (b : ℂ) * x2 = 0 → a = 0 ∧ b = 0) := by
  intro h
  have h' := h 1 0 (by simp)
  exact one_ne_zero h'.1

/-- The number 1 is not transcendental over ℚ. -/
theorem one_not_transcendental : ¬ IsTranscendentalRat 1 := by
  intro h
  exact h (isAlgebraic_one)

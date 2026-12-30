import Mathlib

/-!
# Chandra–Rosalsky summability problem for events (FORM-20733)

Problem ID: FORM-20733
Source: https://doi.org/10.1080/07362994.2019.1585262
Author: AIandLabor

Chandra and Rosalsky ask whether summability of P(A_n) P(A_(n+m)^c) implies summability of P(A_n) or of P(A_n^c). The implication holds for m = 1 and fails for m = 2. This file records the remaining case of fixed lags m ≥ 3.

This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory

/-- The Chandra–Rosalsky implication for a fixed lag m, over probability spaces.
Every countable sequence of events generates a countable algebra, so restricting
to probability spaces in Type does not change the question. -/
def ChandraRosalskyAt (m : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω),
    (∀ n, MeasurableSet (A n)) →
    Summable (fun n => P.real (A n) * P.real ((A (n + m))ᶜ)) →
      Summable (fun n => P.real (A n)) ∨ Summable (fun n => P.real ((A n)ᶜ))

/-- The remaining cases: every fixed lag at least 3. -/
def ChandraRosalskyLargeLags : Prop :=
  ∀ m : ℕ, 3 ≤ m → ChandraRosalskyAt m

/-- The terms in the hypothesis are nonnegative. -/
theorem chandraRosalsky_term_nonneg {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (m n : ℕ) :
    0 ≤ P.real (A n) * P.real ((A (n + m))ᶜ) :=
  mul_nonneg measureReal_nonneg measureReal_nonneg

/-- The hypothesis follows whenever the probabilities of the events are summable. -/
theorem chandraRosalsky_of_summable {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω) (m : ℕ)
    (h : Summable (fun n => P.real (A n))) :
    Summable (fun n => P.real (A n) * P.real ((A (n + m))ᶜ)) := by
  refine Summable.of_nonneg_of_le (chandraRosalsky_term_nonneg P A m) ?_ h
  intro n
  exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one

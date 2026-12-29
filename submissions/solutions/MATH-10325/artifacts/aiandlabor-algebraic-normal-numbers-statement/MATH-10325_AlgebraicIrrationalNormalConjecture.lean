import Mathlib

/-!
# Normality of irrational algebraic numbers
Problem ID: MATH-10325
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Filter Topology

/-- The digit at position j of the fractional part of x in base b. -/
noncomputable def DigitAt (x : ℝ) (b : ℕ) (j : ℕ) : ℕ :=
  ⌊(b : ℝ) ^ j * Int.fract x⌋₊ % b

/-- A real number x is normal in base b. -/
noncomputable def IsNormalInBase (x : ℝ) (b : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w : Fin k → ℕ, (∀ i, w i < b) →
    Tendsto (fun N : ℕ => ((Finset.Icc 1 N).filter (fun j =>
      ∀ i : Fin k, DigitAt x b (j + i.val) = w i)).card / (N : ℝ)) atTop (nhds (1 / (b : ℝ) ^ k))

/-- The conjecture that all irrational algebraic numbers are normal in every base b >= 2. -/
def AlgebraicIrrationalNormalConjecture : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → Irrational x → ∀ b : ℕ, 2 ≤ b → IsNormalInBase x b

/-- Digits in base b are strictly less than b. -/
theorem DigitAt_lt_base (x : ℝ) (b : ℕ) (hb : 0 < b) (j : ℕ) : DigitAt x b j < b :=
  Nat.mod_lt _ hb

/-- The fractional part of any real number is non-negative. -/
theorem Int_fract_nonneg (x : ℝ) : 0 ≤ Int.fract x :=
  Int.fract_nonneg x

/-- The fractional part of an integer is zero. -/
theorem Int_fract_int (n : ℤ) : Int.fract (n : ℝ) = 0 :=
  Int.fract_intCast n

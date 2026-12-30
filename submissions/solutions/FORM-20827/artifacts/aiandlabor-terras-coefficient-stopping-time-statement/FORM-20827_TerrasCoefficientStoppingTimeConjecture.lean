import Mathlib

/-!
# Terras's coefficient stopping time conjecture (FORM-20827)

Problem ID: FORM-20827
Source: https://doi.org/10.4064/aa-30-3-241-252
Author: AIandLabor

For the shortened Collatz map, the stopping time is the least positive number of iterations that brings n below n. The coefficient stopping time is the least positive number of iterations k for which the multiplicative coefficient 3^d / 2^k is below one, where d is the number of odd steps. Terras conjectured that these times agree for every n ≥ 2.

This is an open question; this file records the statement and does not settle it.
-/

/-- The shortened Collatz map. -/
def terrasMap (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The number of odd steps among the first `k` iterations starting from `n`. -/
def terrasOddSteps (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => terrasOddSteps n k + terrasMap^[k] n % 2

/-- The least positive iteration time at which the orbit of `n` drops below `n`, or infinity if there is no such time. -/
noncomputable def terrasStoppingTime (n : ℕ) : WithTop ℕ :=
  sInf {t | ∃ k : ℕ, 0 < k ∧ terrasMap^[k] n < n ∧ t = (k : WithTop ℕ)}

/-- The least positive time at which the multiplicative coefficient drops below one, or infinity if there is no such time. -/
noncomputable def terrasCoefficientStoppingTime (n : ℕ) : WithTop ℕ :=
  sInf {t | ∃ k : ℕ, 0 < k ∧ 3 ^ terrasOddSteps n k < 2 ^ k ∧ t = (k : WithTop ℕ)}

/-- Terras's conjecture: the stopping time and the coefficient stopping time agree for every integer at least two. -/
def TerrasCoefficientStoppingTimeConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → terrasStoppingTime n = terrasCoefficientStoppingTime n

/-- After one step from an odd number, the orbit has taken one odd step. -/
theorem terrasOddSteps_three_one : terrasOddSteps 3 1 = 1 := by
  decide

/-- Starting from three, the first coefficient crossing occurs after four steps. -/
theorem terras_three_first_coefficient_crossing :
    ¬ (3 ^ terrasOddSteps 3 1 < 2 ^ 1) ∧
    ¬ (3 ^ terrasOddSteps 3 2 < 2 ^ 2) ∧
    ¬ (3 ^ terrasOddSteps 3 3 < 2 ^ 3) ∧
    3 ^ terrasOddSteps 3 4 < 2 ^ 4 := by
  decide

/-- Starting from three, the fourth iteration is the first to drop below three. -/
theorem terras_three_first_descent :
    ¬ (terrasMap^[1] 3 < 3) ∧ ¬ (terrasMap^[2] 3 < 3) ∧ ¬ (terrasMap^[3] 3 < 3) ∧ terrasMap^[4] 3 < 3 := by
  decide

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hall's Conjecture (MATH-10303)

Formalization of Hall's conjecture, which states that for any ε > 0, there exists a constant
c(ε) such that for all integers x, y, if y² ≠ x³, then |y² - x³| > c(ε) * x^(1/2 - ε).

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and verifies the inequality
  for a few small cases. It does not settle the conjecture.
-/

/-- The catalog question (MATH-10303): Hall's conjecture. -/
def HallsConjecture : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ c : ℝ, c > 0 ∧ ∀ x y : ℤ,
    y^2 ≠ x^3 → |(y^2 : ℝ) - (x^3 : ℝ)| > c * (x : ℝ)^(1/2 - ε)

/-- Verification for x=2, y=3: |3^2 - 2^3| = |9 - 8| = 1. -/
theorem hall_check_2_3 : |(3^2 : ℝ) - (2^3 : ℝ)| = 1 := by norm_num

/-- Verification for x=2, y=1: |1^2 - 2^3| = |1 - 8| = 7. -/
theorem hall_check_2_1 : |(1^2 : ℝ) - (2^3 : ℝ)| = 7 := by norm_num

/-- Verification for x=3, y=4: |4^2 - 3^3| = |16 - 27| = 11. -/
theorem hall_check_3_4 : |(4^2 : ℝ) - (3^3 : ℝ)| = 11 := by norm_num

/-- Verification for x=3, y=5: |5^2 - 3^3| = |25 - 27| = 2. -/
theorem hall_check_3_5 : |(5^2 : ℝ) - (3^3 : ℝ)| = 2 := by norm_num

/-- Verification for x=5, y=11: |11^2 - 5^3| = |121 - 125| = 4. -/
theorem hall_check_5_11 : |(11^2 : ℝ) - (5^3 : ℝ)| = 4 := by norm_num

/-- A helper lemma showing that for any fixed x, y such that y^2 ≠ x^3,
the difference is at least 1. -/
theorem diff_ge_one (x y : ℤ) (h : y^2 ≠ x^3) : |(y^2 : ℝ) - (x^3 : ℝ)| ≥ 1 := by
  have h_int : y^2 - x^3 ≠ 0 := sub_ne_zero.mpr h
  have h_abs : (1 : ℤ) ≤ |y^2 - x^3| := by
    have := abs_pos.mpr h_int
    omega
  exact_mod_cast h_abs

/-- For a fixed ε, if we choose c small enough, the inequality holds for small x.
This theorem demonstrates that the conjecture is consistent with small values. -/
theorem hall_holds_for_small_x (ε : ℝ) (hε : ε > 0) :
    ∃ c : ℝ, c > 0 ∧ ∀ x y : ℤ, (x > 0 ∧ y^2 ≠ x^3 ∧ x ≤ 5) →
    |(y^2 : ℝ) - (x^3 : ℝ)| > c * (x : ℝ)^(1/2 - ε) := by
  use 0.1
  constructor
  · norm_num
  · intro x y h
    have h1 : (1 : ℤ) ≤ x := by have := h.1; omega
    have hx : (x : ℝ) ≥ 1 := by exact_mod_cast h1
    have h_diff : |(y^2 : ℝ) - (x^3 : ℝ)| ≥ 1 := diff_ge_one x y h.2.1
    have h_pow : (x : ℝ)^(1/2 - ε) ≤ 5 := by
      calc (x : ℝ)^(1/2 - ε)
        _ ≤ (x : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
        _ = (x : ℝ) := Real.rpow_one _
        _ ≤ 5 := by exact_mod_cast h.2.2
    linarith

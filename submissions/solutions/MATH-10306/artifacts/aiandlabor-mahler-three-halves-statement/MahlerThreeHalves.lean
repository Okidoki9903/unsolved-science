import Mathlib

/-!
# Mahler's 3/2 problem (MATH-10306)

Catalog statement: Mahler's 3/2 problem that no real number x has the property that the
fractional parts of x(3/2)^n are less than 1/2 for all positive integers n.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General>
  - Wikipedia, Mahler's 3/2 problem: <https://en.wikipedia.org/wiki/Mahler%27s_3/2_problem>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that 1 and 1/2 are
  not Z-numbers. It does not settle the problem.
- **Definition:** A Z-number is a positive real `x` such that the fractional part of
  `x * (3/2)^n` is less than `1/2` for every positive integer `n`.
-/

/-- A Z-number: a positive real `x` with `Int.fract (x * (3/2)^n) < 1/2` for all `n ≥ 1`. -/
def IsZNumber (x : ℝ) : Prop :=
  0 < x ∧ ∀ n : ℕ, 1 ≤ n → Int.fract (x * (3 / 2) ^ n) < 1 / 2

/-- MATH-10306: Mahler's conjecture that there are no Z-numbers. -/
def MahlerConjecture : Prop :=
  ¬ ∃ x : ℝ, IsZNumber x

/-- 1 is not a Z-number: for `n = 1`, the fractional part of `3/2` is `1/2`. -/
theorem not_isZNumber_one : ¬ IsZNumber 1 := by
  rintro ⟨-, h⟩
  have h1 := h 1 le_rfl
  rw [one_mul, pow_one] at h1
  have : Int.fract ((3 : ℝ) / 2) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  rw [this] at h1
  exact lt_irrefl _ h1

/-- 1/2 is not a Z-number: for `n = 1`, `(1/2) * (3/2) = 3/4`, whose fractional part is `3/4 ≥ 1/2`. -/
theorem not_isZNumber_half : ¬ IsZNumber (1 / 2) := by
  rintro ⟨-, h⟩
  have h1 := h 1 le_rfl
  rw [pow_one] at h1
  have : Int.fract ((1 / 2 : ℝ) * (3 / 2)) = 3 / 4 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 0, by norm_num⟩
  rw [this] at h1
  norm_num at h1

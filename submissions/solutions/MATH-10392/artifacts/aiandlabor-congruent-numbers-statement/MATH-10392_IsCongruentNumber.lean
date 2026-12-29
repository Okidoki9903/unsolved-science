import Mathlib

/-!
# Congruent Number Problem
Problem ID: MATH-10392
Source: https://en.wikipedia.org/wiki/Congruent_number
Author: AIandLabor

This is an open question; this file records the statement and does not settle it.
-/

/-- A positive integer n is a congruent number if there exist positive rationals a, b, c
such that a^2 + b^2 = c^2 and the area of the right triangle (a*b/2) is n. -/
noncomputable def IsCongruentNumber (n : ℕ) : Prop :=
  0 < n ∧ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a^2 + b^2 = c^2 ∧ a * b / 2 = n

/-- The integer 6 is a congruent number, as evidenced by the 3-4-5 triangle. -/
theorem six_is_congruent : IsCongruentNumber 6 := by
  refine ⟨by norm_num, 3, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- If n is congruent, so is n·k² for every positive rational k with n·k² a natural number. -/
theorem scaling_congruent_number (n m : ℕ) (k : ℚ) (hk : 0 < k)
    (hm : (m : ℚ) = n * k ^ 2) (h : IsCongruentNumber n) : IsCongruentNumber m := by
  obtain ⟨hn, a, b, c, ha, hb, hc, hpyth, harea⟩ := h
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := by rw [hm]; positivity
    exact_mod_cast this
  refine ⟨hm0, a * k, b * k, c * k, by positivity, by positivity, by positivity, ?_, ?_⟩
  · linear_combination k ^ 2 * hpyth
  · rw [hm, ← harea]; ring

/-- Congruent numbers must be positive. -/
theorem congruent_number_positive (n : ℕ) : IsCongruentNumber n → 0 < n :=
  fun h => h.1

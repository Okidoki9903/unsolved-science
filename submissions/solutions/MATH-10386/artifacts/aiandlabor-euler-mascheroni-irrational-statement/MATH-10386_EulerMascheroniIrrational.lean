import Mathlib

/-!
# Irrationality of Euler's constant
Problem ID: MATH-10386
Source: https://en.wikipedia.org/wiki/Euler%27s_constant
Author: AIandLabor

This is an open question; this file records the statement and does not settle it.
The catalog entry MATH-10386 also asks whether Catalan's constant and Euler's 
constant are transcendental and whether zeta(3) is transcendental; this file 
records the irrationality question for Euler's constant.
-/

open Real

/-- The proposition that Euler's constant (gamma) is irrational. -/
noncomputable def EulerMascheroniIrrational : Prop := Irrational eulerMascheroniConstant

/-- Euler's constant is not an integer. -/
theorem euler_mascheroni_not_int : ¬ ∃ n : ℤ, eulerMascheroniConstant = (n : ℝ) := by
  intro h
  obtain ⟨n, hn⟩ := h
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.eulerMascheroniConstant_lt_two_thirds
  rw [hn] at h1 h2
  have h1' : (1 : ℤ) ≤ 2 * n := by
    have : (1 : ℝ) / 2 < n := h1
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℤ) < n := by exact_mod_cast this
    omega
  have h2' : 3 * n < 2 := by
    have : (n : ℝ) < 2 / 3 := h2
    have : (3 * n : ℝ) < 2 := by linarith
    exact_mod_cast this
  omega

/-- If Euler's constant were irrational, it would not be an integer. -/
theorem euler_mascheroni_irrational_not_int (h : EulerMascheroniIrrational) :
    ¬ ∃ (n : ℤ), eulerMascheroniConstant = (n : ℝ) := by
  intro h'
  obtain ⟨n, hn⟩ := h'
  exact h.ne_int n hn

/-- If Euler's constant were irrational, it would be non-zero. -/
theorem euler_mascheroni_irrational_nonzero (h : EulerMascheroniIrrational) :
    eulerMascheroniConstant ≠ 0 :=
  h.ne_zero

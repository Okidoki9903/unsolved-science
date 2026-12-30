import Mathlib

/-!
# Integer solutions of z² + y²z + x³ − 2 = 0 (ARXM-30111)

Problem ID: ARXM-30111
Source: https://arxiv.org/abs/2404.08518
Author: AIandLabor

Grechuk's equation (4) is the smallest polynomial equation in his systematic enumeration for which it is unknown whether there are finitely or infinitely many integer solutions. This file records the assertion that there are infinitely many integer solutions (x, y, z).

This is an open question; this file records the statement and does not settle it.
-/

/-- The integer solutions of z² + y²z + x³ − 2 = 0. -/
def grechukSolutions : Set (ℤ × ℤ × ℤ) :=
  {s | s.2.2 ^ 2 + s.2.1 ^ 2 * s.2.2 + s.1 ^ 3 - 2 = 0}

/-- The equation z² + y²z + x³ − 2 = 0 has infinitely many integer solutions. -/
def GrechukInfinitelyManySolutions : Prop :=
  grechukSolutions.Infinite

/-- The triple (1, 0, 1) is a solution. -/
theorem grechuk_one_mem : ((1, 0, 1) : ℤ × ℤ × ℤ) ∈ grechukSolutions := by
  norm_num [grechukSolutions]

/-- Replacing z by −y² − z preserves solutions. -/
theorem grechuk_reflect (x y z : ℤ) (h : (x, y, z) ∈ grechukSolutions) :
    (x, y, -y ^ 2 - z) ∈ grechukSolutions := by
  simp only [grechukSolutions, Set.mem_ofPred_eq] at *
  linear_combination h

/-- Every solution satisfies the completed-square identity. -/
theorem grechuk_completed_square (x y z : ℤ) (h : (x, y, z) ∈ grechukSolutions) :
    (2 * z + y ^ 2) ^ 2 = y ^ 4 - 4 * x ^ 3 + 8 := by
  simp only [grechukSolutions, Set.mem_ofPred_eq] at h
  linear_combination 4 * h

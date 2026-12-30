import Mathlib

/-!
# The aliquot sequence starting at 31612 (FORM-20833)

Problem ID: FORM-20833
Source: https://doi.org/10.5281/zenodo.23980392
Author: AIandLabor

The aliquot map sends a natural number to the sum of its proper divisors. The question is whether iterating this map from 31612 produces an unbounded sequence.

This is an open question; this file records the statement and does not settle it.
-/

/-- The sum of the proper divisors of a natural number. -/
def aliquotMap (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- The aliquot sequence starting at 31612, extended for all indices with zero as an absorbing value. -/
def aliquot31612 : ℕ → ℕ
  | 0 => 31612
  | k + 1 => aliquotMap (aliquot31612 k)

/-- The aliquot sequence starting at 31612 exceeds every natural-number bound. -/
def Aliquot31612Unbounded : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, aliquot31612 k > B

/-- Zero is a fixed point of the aliquot map. -/
theorem aliquotMap_zero : aliquotMap 0 = 0 := by
  simp [aliquotMap]

/-- The aliquot map sends every prime number to one. -/
theorem aliquotMap_prime {p : ℕ} (hp : p.Prime) : aliquotMap p = 1 := by
  simp [aliquotMap, hp.properDivisors]

/-- If the sequence reaches zero, it remains zero thereafter. -/
theorem aliquot31612_zero_persists {k : ℕ} (h : aliquot31612 k = 0) :
    aliquot31612 (k + 1) = 0 := by
  simp [aliquot31612, h, aliquotMap_zero]

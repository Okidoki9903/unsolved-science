import Mathlib

/-!
# Sum of square roots problem (CS-10014)

Problem ID: CS-10014
Source: https://en.wikipedia.org/wiki/Sum_of_square_roots_problem
Author: AIandLabor

The sum of square roots problem asks whether a deterministic Turing machine can compare two finite sums of square roots of natural numbers in time polynomial in the binary length of the input.

This is an open question; this file records the statement and does not settle it.
-/

/-- Encode a list of natural numbers in binary, separating consecutive numbers. The third symbol ends each number. -/
def squareRootListEncode (a : List ℕ) : List (Option (Option Bool)) :=
  a.flatMap (fun n => (Computability.encodeNat n).map (fun b => some (some b)) ++ [some none])

/-- Encode two lists of natural numbers, using the remaining symbol as a separator between the lists. -/
def squareRootInputEncode (a : List ℕ × List ℕ) : List (Option (Option Bool)) :=
  squareRootListEncode a.1 ++ [none] ++ squareRootListEncode a.2

/-- The exact comparison between the two sums of square roots. -/
def SquareRootSumLE (a : List ℕ × List ℕ) : Prop :=
  (a.1.map (fun n : ℕ => Real.sqrt (n : ℝ))).sum ≤
    (a.2.map (fun n : ℕ => Real.sqrt (n : ℝ))).sum

/-- The sum of square roots problem: a deterministic Turing machine decides the comparison in time polynomial in the binary input length. -/
def SquareRootSumProblem : Prop :=
  ∃ f : List ℕ × List ℕ → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime squareRootInputEncode Computability.encodeBool f) ∧
    ∀ a : List ℕ × List ℕ, (f a = true ↔ SquareRootSumLE a)

/-- Two empty sums are equal, so the comparison holds. -/
theorem squareRootSumLE_empty : SquareRootSumLE ([], []) := by
  simp [SquareRootSumLE]

/-- The comparison is reflexive for any list. -/
theorem squareRootSumLE_refl (a : List ℕ) : SquareRootSumLE (a, a) := by
  simp [SquareRootSumLE]

/-- The comparison is transitive. -/
theorem squareRootSumLE_trans {a b c : List ℕ}
    (h₁ : SquareRootSumLE (a, b)) (h₂ : SquareRootSumLE (b, c)) :
    SquareRootSumLE (a, c) :=
  le_trans h₁ h₂

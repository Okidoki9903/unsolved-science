import Mathlib

/-!
# Edit distance in strongly subquadratic time (CS-10023)

Problem ID: CS-10023
Source: https://en.wikipedia.org/wiki/Edit_distance
Author: AIandLabor

The question is whether there is a fixed ε > 0 for which the Levenshtein distance between two binary strings of length n can be computed deterministically in time O(n^(2 - ε)). Insertions, deletions, and substitutions each cost one.

This is an open question; this file records the statement and does not settle it.
-/

/-- The Levenshtein distance between two binary strings, allowing insertion, deletion, and substitution at unit cost. -/
def binaryEditDistance : List Bool → List Bool → ℕ
  | [], y => y.length
  | a :: x, [] => (a :: x).length
  | a :: x, b :: y =>
      if a = b then binaryEditDistance x y
      else 1 + min (binaryEditDistance x y)
        (min (binaryEditDistance (a :: x) y) (binaryEditDistance x (b :: y)))
termination_by x y => x.length + y.length

/-- Encode two binary strings using left symbols for the first string and right symbols for the second. -/
def editDistanceEncode (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

/-- Some deterministic Turing machine computes the edit distance of all pairs of equal-length binary strings in time O(N^(2 - ε)) for a fixed ε > 0, where N is the input length. -/
def SubquadraticEditDistanceProblem : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∃ f : List Bool × List Bool → ℕ,
    ∃ M : Turing.TM2ComputableInTime editDistanceEncode Computability.encodeNat f,
      (∀ N : ℕ, 1 ≤ N → (M.time N : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) - ε)) ∧
      ∀ x y : List Bool, x.length = y.length → f (x, y) = binaryEditDistance x y

/-- Deleting every symbol is necessary to transform a string into the empty string. -/
theorem binaryEditDistance_nil_left (y : List Bool) : binaryEditDistance [] y = y.length := by
  simp [binaryEditDistance]

/-- Identical single-symbol strings have edit distance zero. -/
theorem binaryEditDistance_single_self (a : Bool) : binaryEditDistance [a] [a] = 0 := by
  simp [binaryEditDistance]

/-- Two different single-symbol strings have edit distance one. -/
theorem binaryEditDistance_single_distinct :
    binaryEditDistance [false] [true] = 1 := by
  simp [binaryEditDistance]

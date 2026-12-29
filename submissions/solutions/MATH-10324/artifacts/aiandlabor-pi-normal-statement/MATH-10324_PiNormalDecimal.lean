import Mathlib

open Filter Topology

/-!
# Normality of π in base 10
**Problem ID**: MATH-10324
**Source**: https://en.wikipedia.org/wiki/Normal_number
**Author**: AIandLabor
**Status**: This is an open question; this file records the statement and does not settle it.
-/

noncomputable section

/-- The decimal block of length `k` starting after position `j` in the expansion of `π`. -/
def piBlock (j k : ℕ) : ℕ :=
  Nat.floor (Real.pi * (10 : ℝ) ^ (j + k)) -
    (10 ^ k) * Nat.floor (Real.pi * (10 : ℝ) ^ j)

/-- For a given length `k` and a block value `w`, `piBlockCount N k w` counts how many
positions `j < N` have the block equal to `w`. -/
def piBlockCount (N k w : ℕ) : ℕ :=
  ((Finset.range N).filter fun j => piBlock j k = w).card

/-- Formal statement of the normality of `π` in base 10. -/
def PiNormalDecimal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w : ℕ, w < 10 ^ k →
    Tendsto (fun N : ℕ => (piBlockCount N k w : ℝ) / N) atTop
      (𝓝 (1 / (10 ^ k : ℝ)))

/-- The count of blocks is never larger than the number of examined positions. -/
theorem piBlockCount_le_N (N k w : ℕ) : piBlockCount N k w ≤ N := by
  unfold piBlockCount
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)

/-- No positions are counted before the expansion begins. -/
theorem piBlockCount_zero (k w : ℕ) : piBlockCount 0 k w = 0 := by
  simp [piBlockCount]

end

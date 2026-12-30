import Mathlib

/-!
# Equal frequencies in the center column of Rule 30 (FORM-21037)

Problem ID: FORM-21037
Source: https://doi.org/10.13140/rg.2.2.12615.15528 ; https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/
Author: AIandLabor

Rule 30 Prize Problem 2 asks whether black and white cells occur equally often, in the limit, in the center column of Rule 30 started from a single black cell.

This is an open question; this file records the statement and does not settle it.
-/

open Filter Topology

/-- The state of Rule 30 at time `t` and position `i`, starting from a single black cell at position 0. The update is left XOR (center OR right). -/
def rule30State : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => xor (rule30State t (i - 1)) (rule30State t i || rule30State t (i + 1))

/-- The number of black center cells at times 0, …, N - 1. -/
def rule30BlackCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun t => rule30State t 0 = true)).card

/-- The proportion of black cells in the center column tends to 1/2. -/
def Rule30CenterHalfDensity : Prop :=
  Tendsto (fun N : ℕ => (rule30BlackCount N : ℝ) / N) atTop (𝓝 (1 / 2))

/-- There cannot be more black center cells than time steps. -/
theorem rule30BlackCount_le (N : ℕ) : rule30BlackCount N ≤ N := by
  simpa [rule30BlackCount] using
    Finset.card_filter_le (Finset.range N) (fun t => rule30State t 0 = true)

/-- At time 0 the center cell is black. -/
theorem rule30BlackCount_one : rule30BlackCount 1 = 1 := by
  decide

/-- A cell remains white when it, its left neighbor, and its right neighbor are white. -/
theorem rule30State_succ_of_white (t : ℕ) (i : ℤ)
    (hl : rule30State t (i - 1) = false) (hc : rule30State t i = false)
    (hr : rule30State t (i + 1) = false) : rule30State (t + 1) i = false := by
  simp [rule30State, hl, hc, hr]

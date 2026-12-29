import Mathlib

open Filter Topology

/-!
# Ulam numbers density (MATH-10336)

Source: https://en.wikipedia.org/wiki/Ulam_number
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The set of Ulam numbers up to `n`, defined by recursion. -/
noncomputable def ulamSet : ℕ → Finset ℕ
| 0 => ∅
| 1 => {1}
| 2 => {1, 2}
| n + 3 =>
  let prev := ulamSet (n + 2)
  if (Finset.filter (fun p : ℕ × ℕ => p.1 ∈ prev ∧ p.2 ∈ prev ∧ p.1 < p.2 ∧ p.1 + p.2 = n + 3)
      (prev ×ˢ prev)).card = 1 then
    insert (n + 3) prev
  else
    prev

/-- Predicate stating that `n` is an Ulam number. -/
def IsUlam (n : ℕ) : Prop :=
  n ∈ ulamSet n

/-- The open problem: do the Ulam numbers have a positive natural density? -/
noncomputable def UlamPositiveDensity : Prop :=
  ∃ d : ℝ, d > 0 ∧
    Tendsto (fun N : ℕ => ((ulamSet N).card : ℝ) / (N : ℝ)) atTop (𝓝 d)

/-- `1` is an Ulam number. -/
theorem isUlam_one : IsUlam 1 := by
  change 1 ∈ ulamSet 1
  simp [ulamSet]

/-- `0` is not an Ulam number. -/
theorem not_isUlam_zero : ¬ IsUlam 0 := by
  change 0 ∈ ulamSet 0 → False
  simp [ulamSet]

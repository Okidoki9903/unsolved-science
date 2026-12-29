import Mathlib

/-!
# Catalan–Dickson conjecture
Problem ID: MATH-10299
Source: https://en.wikipedia.org/wiki/Aliquot_sequence
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The sum of proper divisors of n. -/
def aliquotSum (n : ℕ) : ℕ := if n = 0 then 0 else (Finset.filter (· < n) (Nat.divisors n)).sum id

/-- The Catalan–Dickson conjecture states that every aliquot sequence
eventually reaches 0 or enters a cycle. -/
def CatalanDicksonConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, (aliquotSum^[k]) n = 0) ∨ (∃ i j : ℕ, i < j ∧ (aliquotSum^[i]) n = (aliquotSum^[j]) n)

/-- The aliquot sum of 1 is 0. -/
theorem aliquotSum_one : aliquotSum 1 = 0 := by
  simp [aliquotSum, Nat.divisors]

/-- The aliquot sum of the prime 7 is 1. -/
theorem aliquotSum_seven : aliquotSum 7 = 1 := by
  decide

/-- The aliquot sum of 6 is 6. -/
theorem aliquotSum_six : aliquotSum 6 = 6 := by
  decide

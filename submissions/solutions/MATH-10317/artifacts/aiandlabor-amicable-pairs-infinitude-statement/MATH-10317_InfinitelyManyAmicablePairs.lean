import Mathlib

/-!
# Infinitely many amicable pairs
Problem ID: MATH-10317
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The sum of the positive proper divisors of `n`. -/
def aliquotSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- Two positive integers `a` and `b` form an amicable pair. -/
def IsAmicablePair (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧ aliquotSum a = b ∧ aliquotSum b = a

/-- There are infinitely many amicable pairs: beyond every bound `B` there is an amicable pair
with `B < a < b`. Whether this holds is the open question. -/
def InfinitelyManyAmicablePairs : Prop :=
  ∀ B : ℕ, ∃ a b : ℕ, B < a ∧ a < b ∧ IsAmicablePair a b

/-- The aliquot sum of 1 is 0. -/
theorem aliquotSum_one : aliquotSum 1 = 0 := by
  simp [aliquotSum]

/-- The amicable pair relation is symmetric. -/
theorem isAmicablePair_symm {a b : ℕ} (h : IsAmicablePair a b) : IsAmicablePair b a := by
  obtain ⟨ha, hb, hne, h1, h2⟩ := h
  exact ⟨hb, ha, hne.symm, h2, h1⟩

/-- The pair 220 and 284 is an amicable pair. -/
theorem isAmicablePair_220_284 : IsAmicablePair 220 284 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> decide

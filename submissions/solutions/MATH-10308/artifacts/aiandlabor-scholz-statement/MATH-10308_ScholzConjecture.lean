import Mathlib

/-!
# Scholz Conjecture
Problem ID: MATH-10308
Source: https://en.wikipedia.org/wiki/Addition_chain
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- An addition chain is a list where each element is the sum of two previous elements. -/
inductive IsAdditionChain : List ℕ → Prop
  | base : IsAdditionChain [1]
  | step (l : List ℕ) (h : IsAdditionChain l) (x : ℕ) :
    (∃ a ∈ l, ∃ b ∈ l, x = a + b) → IsAdditionChain (l ++ [x])

/-- The length of an addition chain is the number of steps (list length minus 1). -/
def chainLength (l : List ℕ) : ℕ := l.length - 1

/-- The minimum length of an addition chain for n. -/
noncomputable def minChainLength (n : ℕ) : ℕ :=
  sInf {r | ∃ l, IsAdditionChain l ∧ l.getLast? = some n ∧ chainLength l = r}

/-- The Scholz conjecture states l(2^n - 1) ≤ n - 1 + l(n). -/
def ScholzConjecture : Prop := ∀ n : ℕ, 0 < n → minChainLength (2^n - 1) ≤ n - 1 + minChainLength n

/-- The length of the base chain [1] is 0. -/
theorem length_base : chainLength [1] = 0 := rfl

/-- Adding twice a member of an addition chain gives another addition chain. -/
theorem additionChain_double (l : List ℕ) (h : IsAdditionChain l) (a : ℕ) (ha : a ∈ l) :
    IsAdditionChain (l ++ [a + a]) :=
  IsAdditionChain.step l h (a + a) ⟨a, ha, a, ha, rfl⟩

/-- The minimum length for 1 is 0. -/
theorem min_length_one : minChainLength 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (s := {r | ∃ l, IsAdditionChain l ∧ l.getLast? = some 1 ∧ chainLength l = r})
    ⟨[1], IsAdditionChain.base, rfl, rfl⟩

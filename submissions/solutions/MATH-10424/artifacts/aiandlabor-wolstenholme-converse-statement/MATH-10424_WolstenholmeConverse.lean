import Mathlib

/-!
# Converse of Wolstenholme's theorem (MATH-10424)

Source: https://en.wikipedia.org/wiki/Wolstenholme%27s_theorem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- 
`WolstenholmeConverse` formalizes Jones' conjecture:
for every natural number `n ≥ 2`, if 
`Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3]` 
then `n` is prime.
-/
def WolstenholmeConverse : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3]) →
    Nat.Prime n

/-- For `n = 2`, the binomial coefficient `choose (2*2-1) (2-1)` equals `3`. -/
theorem choose_two_eq_three : Nat.choose (2 * 2 - 1) (2 - 1) = 3 := by
  decide

/-- For `n = 4`, the congruence `choose (2*n-1) (n-1) ≡ 1 [MOD n^3]` is false. -/
theorem choose_four_fails : ¬(Nat.choose (2 * 4 - 1) (4 - 1) ≡ 1 [MOD 4 ^ 3]) := by
  decide

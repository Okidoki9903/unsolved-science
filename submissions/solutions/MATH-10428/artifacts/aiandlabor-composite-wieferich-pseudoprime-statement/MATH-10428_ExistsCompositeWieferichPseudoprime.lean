import Mathlib

/-!
# Composite Wieferich Pseudoprimes
Problem ID: MATH-10428
Source: https://en.wikipedia.org/wiki/Wieferich_prime
Author: AIandLabor

Status: This is an open question; this file records the statement and does not settle it.
Note: The catalog text lost an exponent in its plain‑text rendering; the intended
condition is `c ^ 2 ∣ 2 ^ c - 2`.
-/

/-- A composite Wieferich pseudoprime is a composite natural number `c > 1`
that satisfies `c ^ 2 ∣ 2 ^ c - 2`. -/
def ExistsCompositeWieferichPseudoprime : Prop :=
  ∃ c : ℕ, 1 < c ∧ ¬ Nat.Prime c ∧ (c ^ 2 ∣ 2 ^ c - 2)

/-- The number `4` does not satisfy the Wieferich pseudoprime condition. -/
theorem wieferich_four_fails : ¬ (4 ^ 2 ∣ 2 ^ 4 - 2) := by
  decide

/-- The number `9` does not satisfy the Wieferich pseudoprime condition. -/
theorem wieferich_nine_fails : ¬ (9 ^ 2 ∣ 2 ^ 9 - 2) := by
  decide

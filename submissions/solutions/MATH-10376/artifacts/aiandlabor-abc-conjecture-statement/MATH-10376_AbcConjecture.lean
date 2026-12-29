import Mathlib

/-!
# The abc conjecture
Problem ID: MATH-10376
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Arithmetic_geometry
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The radical of `n`: the product of its distinct prime factors. -/
def abcRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The abc conjecture: for every `ε > 0` there are only finitely many triples of positive
integers `a`, `b`, `c` with `a + b = c`, `gcd (a, b) = 1` and `rad (a b c) ^ (1 + ε) < c`. -/
noncomputable def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
    Nat.Coprime t.1 t.2.1 ∧
    ((abcRadical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}.Finite

/-- The radical of 1 is 1. -/
theorem abcRadical_one : abcRadical 1 = 1 := by
  simp [abcRadical]

/-- The radical of a prime is the prime itself. -/
theorem abcRadical_prime {p : ℕ} (hp : p.Prime) : abcRadical p = p := by
  simp [abcRadical, hp.primeFactors]

/-- The radical of 12 is 6. -/
theorem abcRadical_twelve : abcRadical 12 = 6 := by
  have h : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [abcRadical, h]
  decide

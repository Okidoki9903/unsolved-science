import Mathlib

/-!
# Lucas–Wieferich primes (MATH-10457)

Source: https://en.wikipedia.org/wiki/Wieferich_prime  
Author: AIandLabor  

This is an open question; this file records the statement and does not settle it.
-/

/-- The Lucas sequence `U_n(P,Q)` with `Q = -1`.  For a given `a : ℕ` we write `lucasU a n`. -/
def lucasU (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => (a : ℤ) * lucasU a (n + 1) + lucasU a n

/-- Elementary values of the Lucas sequence. -/
@[simp] theorem lucasU_zero (a : ℕ) : lucasU a 0 = 0 := rfl
@[simp] theorem lucasU_one (a : ℕ) : lucasU a 1 = 1 := rfl
@[simp] theorem lucasU_two (a : ℕ) : lucasU a 2 = a := by
  simp [lucasU]

/-- For a fixed `a`, there are infinitely many Lucas–Wieferich primes associated to `(a, -1)`. -/
def InfinitelyManyLucasWieferichPrimes (a : ℕ) : Prop :=
  0 < a ∧
    Set.Infinite
      {p : ℕ |
        p.Prime ∧
        ¬ p ∣ 2 * (a ^ 2 + 4) ∧
        ∃ hp : p.Prime,
          haveI := Fact.mk hp
          ((p : ℤ) ^ 2) ∣
            lucasU a
              (if legendreSym p ((a : ℤ) ^ 2 + 4) = 1 then p - 1 else p + 1)}

/-- The open problem: for every positive `a` there are infinitely many Lucas–Wieferich primes. -/
def LucasWieferichInfinitude : Prop :=
  ∀ a : ℕ, 0 < a → InfinitelyManyLucasWieferichPrimes a

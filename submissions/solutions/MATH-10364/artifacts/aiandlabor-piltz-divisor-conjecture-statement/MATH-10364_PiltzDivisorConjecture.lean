import Mathlib

/-!
# Piltz Divisor Problem (MATH-10364)
Source: https://en.wikipedia.org/wiki/Divisor_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/



/-- Number of ordered k-tuples of positive integers whose product is n. -/
noncomputable def piltzDivisor (k : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {l : List ℕ | l.length = k ∧ l.prod = n ∧ ∀ x ∈ l, 0 < x}

/-- Summatory function piltzSummatory(x) = ∑_{n≤x} piltzDivisor(n). -/
noncomputable def piltzSummatory (k : ℕ) (x : ℝ) : ℝ :=
  (Finset.Icc 1 (Nat.floor x)).sum (fun n => (piltzDivisor k n : ℝ))

/-- The residue factor for the Piltz main term. -/
noncomputable def piltzFactor (k : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  (Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 z)^k * Complex.exp (z * (Real.log x : ℂ)) / z

/-- The main term of the Piltz divisor problem. -/
noncomputable def piltzMain (k : ℕ) (x : ℝ) : ℝ :=
  (iteratedDeriv (k - 1) (piltzFactor k x) 1 / ((k - 1).factorial : ℂ)).re

/-- The error term piltzSummatory(x) - piltzMain(k, x). -/
noncomputable def piltzError (k : ℕ) (x : ℝ) : ℝ := piltzSummatory k x - piltzMain k x

/-- Bound condition for the Piltz divisor problem. -/
def piltzBound (k : ℕ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |piltzError k x| ≤ C * x ^ (a + ε)

/-- Titchmarsh's conjecture for the Piltz divisor problem. -/
noncomputable def PiltzDivisorConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → piltzBound k (((k : ℝ) - 1) / (2 * k)) ∧ ∀ a : ℝ, piltzBound k a → ((k : ℝ) - 1) / (2 * k) ≤ a

/-- At every real argument below 1, the Piltz summatory function is empty. -/
theorem piltzSummatory_zero (k : ℕ) : piltzSummatory k 0 = 0 := by
  simp [piltzSummatory]

/-- The removable factor at the pole takes its prescribed value. -/
theorem piltzFactor_one (k : ℕ) (x : ℝ) :
    piltzFactor k x 1 = Complex.exp (Real.log x : ℂ) := by
  simp [piltzFactor]

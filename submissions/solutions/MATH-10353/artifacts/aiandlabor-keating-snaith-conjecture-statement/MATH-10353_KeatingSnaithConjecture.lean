import Mathlib

/-!
# Keating–Snaith conjecture (MATH-10353)

Problem ID: MATH-10353
Source: https://en.wikipedia.org/wiki/Riemann_zeta_function
Author: AIandLabor

The Keating–Snaith conjecture predicts the leading asymptotic of every positive real moment of the Riemann zeta function on the critical line.

This is an open question; this file records the statement and does not settle it.
-/

open Filter Topology

/-- The Barnes G-function at `1 + z`, for real `z ≥ 0`, given by its Weierstrass product. -/
noncomputable def keatingSnaithBarnesG (z : ℝ) : ℝ :=
  (2 * Real.pi) ^ (z / 2) *
    Real.exp (-(z + z ^ 2 * (1 + Real.eulerMascheroniConstant)) / 2) *
    ∏' k : ℕ, ((1 + z / (k + 1 : ℕ)) ^ (k + 1) *
      Real.exp (-z + z ^ 2 / (2 * (k + 1 : ℕ))))

/-- The arithmetic factor at a single prime, expressed as an infinite series. -/
noncomputable def keatingSnaithLocalFactor (k : ℝ) (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) ^ (k ^ 2) *
    ∑' m : ℕ, ((ascPochhammer ℝ m).eval k / (m.factorial : ℝ)) ^ 2 / (p : ℝ) ^ m

/-- The arithmetic factor, a product over all prime numbers. -/
noncomputable def keatingSnaithArithmetic (k : ℝ) : ℝ :=
  ∏' p : Nat.Primes, keatingSnaithLocalFactor k p

/-- The leading constant predicted by Keating and Snaith. -/
noncomputable def keatingSnaithConstant (k : ℝ) : ℝ :=
  keatingSnaithArithmetic k * keatingSnaithBarnesG k ^ 2 /
    keatingSnaithBarnesG (2 * k)

/-- The Keating–Snaith conjecture for every fixed positive real moment. -/
def KeatingSnaithConjecture : Prop :=
  ∀ k : ℝ, 0 < k →
    Tendsto
      (fun T : ℝ =>
        ((1 / T) * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ (2 * k)) /
          (Real.log T) ^ (k ^ 2))
      atTop (𝓝 (keatingSnaithConstant k))

/-- The Barnes G-function equals one at its initial value. -/
theorem keatingSnaithBarnesG_zero : keatingSnaithBarnesG 0 = 1 := by
  simp [keatingSnaithBarnesG]

/-- The local arithmetic factor is nonnegative for every nonnegative moment and every prime. -/
theorem keatingSnaithLocalFactor_nonneg (k : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ keatingSnaithLocalFactor k p := by
  unfold keatingSnaithLocalFactor
  apply mul_nonneg
  · apply Real.rpow_nonneg
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have h : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hp1
    linarith
  · apply tsum_nonneg
    intro m
    positivity

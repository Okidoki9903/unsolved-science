import Mathlib

/-!
# Lehmer's conjecture on Ramanujan's tau function (FORM-21681)

Problem ID: FORM-21681
Source: https://doi.org/10.5281/zenodo.20503803 ; https://en.wikipedia.org/wiki/Ramanujan_tau_function
Author: AIandLabor

Lehmer conjectured that Ramanujan's tau function never vanishes. The tau function is defined by the formal power series q ∏_{n ≥ 1} (1 − q^n)^24. Only the first k factors affect coefficients of degree at most k, so the coefficient of degree n + 1 can be computed from the product over 1 ≤ j ≤ n + 1.

This is an open question; this file records the statement and does not settle it.
-/

/-- Ramanujan's tau function, using a finite product large enough to determine
the required coefficient. The value at zero is zero. -/
noncomputable def ramanujanTau (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) *
        ∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 24)

/-- Lehmer's conjecture: Ramanujan's tau function is nonzero at every positive integer. -/
def RamanujanTauNonvanishing : Prop :=
  ∀ n : ℕ, 1 ≤ n → ramanujanTau n ≠ 0

/-- The convention at zero. -/
theorem ramanujanTau_zero : ramanujanTau 0 = 0 := by
  simp [ramanujanTau]

/-- The first coefficient is one. -/
theorem ramanujanTau_one : ramanujanTau 1 = 1 := by
  simp only [ramanujanTau, one_ne_zero, ↓reduceIte]
  rw [PowerSeries.coeff_succ_X_mul]
  simp

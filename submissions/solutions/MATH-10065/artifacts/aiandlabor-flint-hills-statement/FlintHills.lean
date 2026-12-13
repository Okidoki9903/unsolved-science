import Mathlib

/-!
# Convergence of the Flint Hills Series (MATH-10065)

Formalization of the catalog's Flint Hills card as the statement that the series
`∑_{n=1}^∞ 1 / (n^3 sin^2 n)` converges.

- **Sources:**
  - Wikipedia, Flint Hills series: <https://en.wikipedia.org/wiki/Flint_Hills_series>
  - MathWorld: <https://mathworld.wolfram.com/FlintHillsSeries.html>
  - M. A. Alekseyev, *On convergence of the Flint Hills series*, arXiv:1104.5100
  - A. Meiburg, *Bounds on irrationality measures and the Flint-Hills series*, arXiv:2208.13356
  - OpenAI, *The irrationality exponent of π is 2*, OpenAI Math Release preprint (24 Sep 2026)
  - formal-conjectures PR #7757 (merged 2026-11-28), file
    `FormalConjectures/Wikipedia/FlintCooksonHills.lean`, which marks the same
    statement `research solved` but leaves the theorem body as `sorry` and cites
    an external Lean proof
- **Author:** AIandLabor
- **Status:** The Unsolved Science catalog still lists MATH-10065 as open. Independently,
  google-deepmind/formal-conjectures PR #7757 marks `flint_hills_series_converges`
  as research-solved, on the strength of Alekseyev and Meiburg's equivalence
  (convergence iff / if the irrationality measure `μ(π)` is at most / less than `5/2`)
  together with the OpenAI 2026 result `μ(π) = 2`. This file does *not* import or
  replay that external proof. It is a Lean statement of the series, plus a check
  that the terms are well-defined (`sin n ≠ 0` for every positive integer `n`).
  It does not prove `FlintHillsSeriesConverges`. The sibling Cookson Hills series
  (`cos` in place of `sin`) remains marked open in formal-conjectures.
- **Indexing:** Following formal-conjectures, the series is 0-indexed: the `n`-th
  term (for `n : ℕ`) is `1 / ((n+1)^3 sin^2(n+1))`, so the sum is the classical
  sum from `n = 1` to `∞`.
-/

/-- The general term of the Flint Hills series, 0-indexed so that `n = 0` is the
summand `1 / (1^3 sin^2 1)`. -/
noncomputable def FlintHillsTerm (n : ℕ) : ℝ :=
  1 / (((n + 1 : ℝ) ^ 3) * Real.sin (n + 1) ^ 2)

/-- The statement that the Flint Hills series converges (MATH-10065).
This is definitionally the same proposition as
`flint_hills_series_converges` in formal-conjectures
`Wikipedia/FlintCooksonHills.lean`. -/
def FlintHillsSeriesConverges : Prop :=
  Summable fun n : ℕ => 1 / (((n + 1 : ℝ) ^ 3) * Real.sin (n + 1) ^ 2)

/-- Because `π` is irrational, `sin n ≠ 0` for every positive integer `n`.
In Lean's reals, `a / 0 = 0`, so the terms would still be defined without this,
but the intended Flint Hills summands use a nonzero sine in the denominator. -/
theorem sin_nat_succ_ne_zero (n : ℕ) : Real.sin (n + 1 : ℝ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : (n + 1 : ℝ) = 0 := by simpa using hk.symm
    exact Nat.succ_ne_zero n (by exact_mod_cast this)
  have hπ : Real.pi = ((n + 1 : ℤ) : ℝ) / (k : ℝ) := by
    have hcast : ((n + 1 : ℤ) : ℝ) = (n + 1 : ℝ) := by norm_cast
    rw [hcast, eq_div_iff (Int.cast_ne_zero.mpr hk0)]
    linarith
  exact (irrational_pi.ne_rational (n + 1 : ℤ) k) hπ

theorem flintHillsTerm_mul_ne_zero (n : ℕ) :
    ((n + 1 : ℝ) ^ 3) * Real.sin (n + 1) ^ 2 ≠ 0 := by
  have h1 : (n + 1 : ℝ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have h2 : Real.sin (n + 1 : ℝ) ≠ 0 := sin_nat_succ_ne_zero n
  positivity

theorem flintHillsTerm_eq (n : ℕ) :
    FlintHillsTerm n =
      1 / (((n + 1 : ℝ) ^ 3) * Real.sin (n + 1) ^ 2) :=
  rfl

import Mathlib

/-!
# Montgomery's pair correlation conjecture
Problem ID: MATH-10363
Source: https://en.wikipedia.org/wiki/Montgomery%27s_pair_correlation_conjecture
Author: AIandLabor

This is an open question; this file records the statement and does not settle it.
The statement is conditional on the Riemann hypothesis, and self-pairs are excluded.
-/

open Filter Topology

/-- The multiplicity of `1/2 + iγ` as a zero of the Riemann zeta function
(`0` if it is not a zero). -/
noncomputable def zetaZeroMultiplicity (γ : ℝ) : ℕ :=
  (analyticOrderAt riemannZeta (1 / 2 + Complex.I * γ)).toNat

/-- The number `N(T)` of zeros `1/2 + iγ` with ordinate `0 < γ ≤ T`, counted with
multiplicity. -/
noncomputable def zetaZeroCount (T : ℝ) : ℝ :=
  ∑ᶠ γ ∈ Set.Ioc (0 : ℝ) T, (zetaZeroMultiplicity γ : ℝ)

/-- The pair correlation sum for a test function `f` at height `T`: the sum over ordered
pairs of ordinates `(γ₁, γ₂)` in `(0, T]` with `γ₁ ≠ γ₂`, weighted by multiplicities, of
`f ((γ₁ - γ₂) * log T / (2π))`. -/
noncomputable def zetaPairCorrelationSum (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ᶠ γ₂ ∈ Set.Ioc (0 : ℝ) T, (zetaZeroMultiplicity γ₂ : ℝ) *
    ∑ᶠ γ₁ ∈ {γ : ℝ | γ ∈ Set.Ioc (0 : ℝ) T ∧ γ ≠ γ₂}, (zetaZeroMultiplicity γ₁ : ℝ) *
      f ((γ₁ - γ₂) * Real.log T / (2 * Real.pi))

/-- Montgomery's pair correlation conjecture: assuming the Riemann hypothesis, for every
continuous compactly supported test function `f`, the normalized pair correlation
`zetaPairCorrelationSum f T / N(T)` tends, as `T → ∞`, to `∫ f(u) (1 - sinc(πu)²) du`. -/
noncomputable def MontgomeryPairCorrelationConjecture : Prop :=
  RiemannHypothesis → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun T : ℝ => zetaPairCorrelationSum f T / zetaZeroCount T) atTop
      (nhds (∫ u : ℝ, f u * (1 - Real.sinc (Real.pi * u) ^ 2)))

/-- The pair correlation kernel `1 - sinc(πu)²` vanishes at `0`. -/
theorem montgomeryKernel_zero : 1 - Real.sinc (Real.pi * 0) ^ 2 = 0 := by
  simp

/-- The pair correlation kernel `1 - sinc(πu)²` is even. -/
theorem montgomeryKernel_even (u : ℝ) :
    1 - Real.sinc (Real.pi * u) ^ 2 = 1 - Real.sinc (Real.pi * (-u)) ^ 2 := by
  rw [mul_neg, Real.sinc_neg]

/-- The pair correlation kernel `1 - sinc(πu)²` is at most `1`. -/
theorem montgomeryKernel_le_one (u : ℝ) : 1 - Real.sinc (Real.pi * u) ^ 2 ≤ 1 := by
  have := sq_nonneg (Real.sinc (Real.pi * u))
  linarith

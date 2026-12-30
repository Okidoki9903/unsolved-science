import Mathlib

/-!
# Exponent pair conjecture (MATH-10300)

Problem ID: MATH-10300
Source: https://en.wikipedia.org/wiki/Exponent_pair
Author: AIandLabor

The exponent pair conjecture asserts that for every sufficiently small positive real ε, the pair (ε, 1/2 + ε) is an exponent pair for exponential sums. The definition below follows Trudgian and Yang (arXiv:2306.05599).

This is an open question; this file records the statement and does not settle it.
-/

/-- The additive character `e(t) = exp(2 π i t)`. -/
noncomputable def exponentPairChar (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

/-- The admissible range of the exponent pair domain. -/
def ExponentPairDomain (k l : ℝ) : Prop :=
  (0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 ∧ k + l < 1) ∨
    (k = 1 / 2 ∧ l = 1 / 2) ∨ (k = 0 ∧ l = 1)

/-- A phase function on the interval `(a, b]`, which lies in `[N, 2N]`, whose derivatives approximate those of the model phase with parameters `σ` and `y`. -/
def IsExponentPhase (N : ℝ) (P : ℕ) (σ y c a b : ℝ) (f : ℝ → ℝ) : Prop :=
  N ≤ a ∧ a ≤ b ∧ b ≤ 2 * N ∧
    ContDiffOn ℝ P f (Set.Icc a b) ∧
    ∀ p : ℕ, p < P → ∀ x ∈ Set.Ioc a b,
      |iteratedDerivWithin (p + 1) f (Set.Icc a b) x -
          iteratedDeriv p (fun t : ℝ => y * t ^ (-σ)) x| ≤
        c * |iteratedDeriv p (fun t : ℝ => y * t ^ (-σ)) x|

/-- The exponential sum over integers in the half-open interval `(a, b]`. -/
noncomputable def exponentPairSum (a b : ℝ) (f : ℝ → ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋), exponentPairChar (f (n : ℝ))

/-- An exponent pair gives a uniform bound on exponential sums of admissible phase functions. -/
def IsExponentPair (k l : ℝ) : Prop :=
  ExponentPairDomain k l ∧
    ∀ σ : ℝ, 0 < σ → ∃ (P : ℕ) (c C : ℝ), c > 0 ∧ c < 1 / 2 ∧ 0 < C ∧
      ∀ (N y a b : ℝ) (f : ℝ → ℝ), 1 ≤ N → N ^ σ ≤ y →
        IsExponentPhase N P σ y c a b f →
        ‖exponentPairSum a b f‖ ≤ C * (y / N ^ σ) ^ k * N ^ l

/-- The exponent pair conjecture, restricted to the epsilon for which the pair lies in the admissible domain. -/
def ExponentPairConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → IsExponentPair ε (1 / 2 + ε)

/-- For positive epsilon below one quarter, the proposed pair lies in the admissible domain. -/
theorem exponentPairDomain_of_small {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    ExponentPairDomain ε (1 / 2 + ε) := by
  left
  refine ⟨h0.le, by linarith, by linarith, by linarith, by linarith⟩

/-- The additive character takes the value one at every integer. -/
theorem exponentPairChar_int (n : ℤ) : exponentPairChar (n : ℝ) = 1 := by
  unfold exponentPairChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- The epsilon value three quarters gives a pair outside the admissible domain. -/
theorem exponentPairDomain_not_three_quarters :
    ¬ ExponentPairDomain (3 / 4) (1 / 2 + 3 / 4) := by
  unfold ExponentPairDomain
  norm_num

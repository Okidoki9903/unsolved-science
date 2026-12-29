import Mathlib

/-!
# Goodman's Conjecture (MATH-10056)
Source: https://en.wikipedia.org/wiki/Goodman%27s_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
Multiplicities are counted. The p = 1 case is de Branges' theorem, so the file begins at p = 2.
-/

/-- The n-th Taylor coefficient of f at 0. -/
noncomputable def goodmanCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (iteratedDeriv n f 0) / (n.factorial : ℂ)

/-- A function is p-valent if it takes each value at most p times, counting multiplicities. -/
noncomputable def IsGoodmanPValent (p : ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧
    ∀ w : ℂ, ∃ s : Finset ℂ,
      (∀ z : ℂ, z ∈ s ↔ z ∈ Metric.ball 0 1 ∧ f z = w) ∧
      (∀ z ∈ s, analyticOrderAt (fun t => f t - w) z ≠ ⊤) ∧
      (∑ z ∈ s, (analyticOrderAt (fun t => f t - w) z).toNat) ≤ p

/-- The coefficient factor for the Goodman bound. -/
noncomputable def goodmanFactor (p n k : ℕ) : ℝ :=
  (2 * (k : ℝ) * ((n + p).factorial : ℝ)) /
  (((p - k).factorial : ℝ) * ((p + k).factorial : ℝ) * ((n - p - 1).factorial : ℝ) * ((n : ℝ)^2 - (k : ℝ)^2))

/-- Goodman's conjecture for p-valent functions. -/
def GoodmanMultivalentConjecture : Prop :=
  ∀ p n : ℕ, 2 ≤ p → p < n → ∀ f : ℂ → ℂ, IsGoodmanPValent p f →
    ‖goodmanCoeff f n‖ ≤ ∑ k ∈ Finset.Icc 1 p, (goodmanFactor p n k) * ‖goodmanCoeff f k‖

/-- A p-valent function in Goodman's sense vanishes at the origin. -/
theorem goodmanPValent_zero {p : ℕ} {f : ℂ → ℂ} (h : IsGoodmanPValent p f) : f 0 = 0 :=
  h.2.1

/-- The constant Taylor coefficient is the value at the origin. -/
theorem goodmanCoeff_zero (f : ℂ → ℂ) : goodmanCoeff f 0 = f 0 := by
  simp [goodmanCoeff, iteratedDeriv]

/-- The sum of multiplicities is bounded by p. -/
theorem goodman_mult_bound {p : ℕ} {f : ℂ → ℂ} (h : IsGoodmanPValent p f) (w : ℂ) :
    (∑ z ∈ (Classical.choose (h.2.2 w)), (analyticOrderAt (fun t => f t - w) z).toNat) ≤ p :=
  (Classical.choose_spec (h.2.2 w)).2.2

import Mathlib

/-!
# Dirichlet's divisor problem (MATH-10365)

Let `d(n)` be the number of positive divisors of `n` and
`D(x) = ∑_{n ≤ x} d(n)`. Dirichlet's divisor problem asks for the smallest
exponent `θ` such that the error term
`Δ(x) = D(x) - x log x - (2γ - 1) x` satisfies `Δ(x) = O(x^{θ + ε})` for every
`ε > 0`. Dirichlet proved `θ ≤ 1/2`, and it is conjectured that `θ = 1/4`.
This file records that conjecture.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- The divisor function `d(n)`, the number of positive divisors of `n`. -/
def d (n : ℕ) : ℕ := (Nat.divisors n).card

/-- The divisor summatory function `D(x) = ∑_{1 ≤ n ≤ ⌊x⌋} d(n)`. -/
noncomputable def D (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d n : ℝ)

/-- The error term `Δ(x) = D(x) - x log x - (2γ - 1) x`. -/
noncomputable def Delta (x : ℝ) : ℝ :=
  D x - x * Real.log x - (2 * Real.eulerMascheroniConstant - 1) * x

/-- Dirichlet's conjecture: for every `ε > 0`, `Δ(x) = O(x^(1/4 + ε))` as `x → ∞`. -/
def DirichletDivisorConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → |Delta x| ≤ C * x ^ ((1 : ℝ) / 4 + ε)

theorem D_one : D 1 = 1 := by
  simp [D, d, Nat.divisors_one]

theorem D_two : D 2 = 3 := by
  have h : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hs : Finset.Icc 1 2 = {1, 2} := by decide
  have e1 : d 1 = 1 := by decide
  have e2 : d 2 = 2 := by decide
  rw [D, h, hs, Finset.sum_pair (by decide), e1, e2]
  norm_num

theorem D_three : D 3 = 5 := by
  have h : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hs : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have e1 : d 1 = 1 := by decide
  have e2 : d 2 = 2 := by decide
  have e3 : d 3 = 2 := by decide
  rw [D, h, hs, Finset.sum_insert (by decide), Finset.sum_pair (by decide), e1, e2, e3]
  norm_num

theorem D_four : D 4 = 8 := by
  have h : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  have hs : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have e1 : d 1 = 1 := by decide
  have e2 : d 2 = 2 := by decide
  have e3 : d 3 = 2 := by decide
  have e4 : d 4 = 3 := by decide
  rw [D, h, hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), e1, e2, e3, e4]
  norm_num

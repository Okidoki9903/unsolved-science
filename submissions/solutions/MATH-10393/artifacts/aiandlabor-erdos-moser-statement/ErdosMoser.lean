import Mathlib

/-!
# Erdős–Moser Equation (MATH-10393)

Formalization of the Erdős–Moser problem: is `1 ^ 1 + 2 ^ 1 = 3 ^ 1` the only solution of
`1 ^ k + 2 ^ k + ⋯ + (m - 1) ^ k = m ^ k` in positive integers `k` and `m`?

- **Sources:**
  - Wikipedia, Erdős–Moser equation: <https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Moser_equation>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open problem. This file records the statement, proves that `m = 0` solves the
  equation for every positive exponent (so the positivity hypotheses are needed), and checks
  the known solution `(k, m) = (1, 3)` together with a few non-solutions. It does not settle
  `ErdosMoserConjecture`.
- **Definition:** `powerSum k m = ∑ i ∈ [1, m), i ^ k`. The conjecture says that for positive
  `k` and `m`, the equation `powerSum k m = m ^ k` holds only for `k = 1` and `m = 3`.
-/

/-- The power sum `1 ^ k + ⋯ + (m - 1) ^ k`. -/
def powerSum (k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 m, i ^ k

/-- The Erdős–Moser conjecture (MATH-10393): the only solution in positive integers is
`1 ^ 1 + 2 ^ 1 = 3 ^ 1`. -/
def ErdosMoserConjecture : Prop :=
  ∀ k m : ℕ, 0 < k → 0 < m → powerSum k m = m ^ k → k = 1 ∧ m = 3

/-- The known solution satisfies the equation. -/
theorem powerSum_one_three : powerSum 1 3 = 3 ^ 1 := by
  decide

/-- `(k, m) = (1, 3)` is a solution in positive integers. -/
theorem erdosMoser_known_solution :
    0 < (1 : ℕ) ∧ 0 < (3 : ℕ) ∧ powerSum 1 3 = 3 ^ 1 :=
  ⟨by norm_num, by norm_num, powerSum_one_three⟩

/-- For every positive exponent, `m = 0` satisfies the equation, because both sides are `0`.
This is why the conjecture requires `m > 0`. -/
theorem powerSum_zero (k : ℕ) (hk : 0 < k) : powerSum k 0 = 0 ^ k := by
  simp [powerSum, Nat.zero_pow hk]

/-- `k = 0` is excluded as well only by the positivity hypothesis on `k`; for `m = 1` the
empty sum is `0` while `1 ^ 0 = 1`. -/
theorem powerSum_zero_one : powerSum 0 1 = 0 := by
  simp [powerSum]

/-! ### Small non-solutions -/

theorem powerSum_two_three : powerSum 2 3 = 5 ∧ powerSum 2 3 ≠ 3 ^ 2 := by
  decide

theorem powerSum_one_two : powerSum 1 2 = 1 ∧ powerSum 1 2 ≠ 2 ^ 1 := by
  decide

theorem powerSum_one_four : powerSum 1 4 = 6 ∧ powerSum 1 4 ≠ 4 ^ 1 := by
  decide

theorem powerSum_three_three : powerSum 3 3 ≠ 3 ^ 3 := by
  decide

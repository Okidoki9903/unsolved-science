import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Do any (2, 5)-perfect numbers exist? (MATH-10321)

Formalization of the open question whether there exists any natural number `n`
such that the sum of the divisors of the sum of the divisors of `n` equals `5 * n`.

- **Sources:**
  - Wikipedia, Superperfect number:
    <https://en.wikipedia.org/wiki/Superperfect_number#Generalizations>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that
  `n=1` through `n=4` are not (2, 5)-perfect. It does not settle the existence.

- **Definition:** A number `n` is (m, k)-perfect if the m-fold iterate of the
  sum-of-divisors function `sigma` equals `k * n`.
  Here, we define `sigma^2(n) = sigma(sigma(n))`.
-/

/-- A number `n` is (2, 5)-perfect if `sigma(sigma(n)) = 5 * n`. -/
def IsTwoFivePerfect (n : ℕ) : Prop :=
  (ArithmeticFunction.sigma 1) ((ArithmeticFunction.sigma 1) n) = 5 * n

/-- The catalog question (MATH-10321): do any (2, 5)-perfect numbers exist? -/
def ExistsTwoFivePerfect : Prop :=
  ∃ n : ℕ, 0 < n ∧ IsTwoFivePerfect n

theorem sigma_sigma_one : (ArithmeticFunction.sigma 1) ((ArithmeticFunction.sigma 1) 1) = 1 := by
  decide

theorem not_two_five_perfect_one : ¬ IsTwoFivePerfect 1 := by
  rw [IsTwoFivePerfect, sigma_sigma_one]
  norm_num

theorem sigma_sigma_two : (ArithmeticFunction.sigma 1) ((ArithmeticFunction.sigma 1) 2) = 4 := by
  decide

theorem not_two_five_perfect_two : ¬ IsTwoFivePerfect 2 := by
  rw [IsTwoFivePerfect, sigma_sigma_two]
  norm_num

theorem sigma_sigma_three : (ArithmeticFunction.sigma 1) ((ArithmeticFunction.sigma 1) 3) = 7 := by
  decide

theorem not_two_five_perfect_three : ¬ IsTwoFivePerfect 3 := by
  rw [IsTwoFivePerfect, sigma_sigma_three]
  norm_num

theorem sigma_sigma_four : (ArithmeticFunction.sigma 1) ((ArithmeticFunction.sigma 1) 4) = 8 := by
  decide

theorem not_two_five_perfect_four : ¬ IsTwoFivePerfect 4 := by
  rw [IsTwoFivePerfect, sigma_sigma_four]
  norm_num

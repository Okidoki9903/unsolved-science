import Mathlib

/-!
# Goormaghtigh Conjecture (MATH-10396)

Formalization of the Goormaghtigh conjecture on the equation
`(x ^ m - 1) / (x - 1) = (y ^ n - 1) / (y - 1)` with `x > y > 1` and `m, n > 2`.

- **Sources:**
  - Wikipedia, Goormaghtigh conjecture: <https://en.wikipedia.org/wiki/Goormaghtigh_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement in division-free form, proves
  that the division-free equation is equivalent to equality of the repunits, and checks the
  two known solutions `(x, m, y, n) = (5, 3, 2, 5)` and `(90, 3, 2, 13)`. It does not prove
  `GoormaghtighConjecture`.
- **Definition:** A solution is a quadruple of natural numbers `x > y > 1`, `m > 2`, `n > 2`
  satisfying `(x ^ m - 1) * (y - 1) = (y ^ n - 1) * (x - 1)`. The conjecture says the only
  solutions are the two listed above.
-/

/-- The repunit with `digits` digits in the given base, written without division. -/
def repunit (base digits : ℕ) : ℕ :=
  ∑ i ∈ Finset.range digits, base ^ i

/-- `x, m, y, n` solve the Goormaghtigh equation in the range `x > y > 1`, `m, n > 2`.
The equation is written without division. -/
def IsGoormaghtighSolution (x m y n : ℕ) : Prop :=
  1 < y ∧ y < x ∧ 2 < m ∧ 2 < n ∧
    (x ^ m - 1) * (y - 1) = (y ^ n - 1) * (x - 1)

/-- The Goormaghtigh conjecture (MATH-10396): the only solutions are
`(5, 3, 2, 5)` and `(90, 3, 2, 13)`. -/
def GoormaghtighConjecture : Prop :=
  ∀ x m y n : ℕ, IsGoormaghtighSolution x m y n →
    (x = 5 ∧ m = 3 ∧ y = 2 ∧ n = 5) ∨ (x = 90 ∧ m = 3 ∧ y = 2 ∧ n = 13)

/-- For `base > 1`, the repunit times `base - 1` is `base ^ digits - 1`. -/
theorem repunit_mul_sub_one (base digits : ℕ) (hb : 1 < base) :
    repunit base digits * (base - 1) = base ^ digits - 1 := by
  simpa [repunit, mul_comm] using geom_sum_mul_of_one_le (Nat.le_of_lt hb) digits

/-- The division-free equation is equivalent to equality of the two repunits. -/
theorem goormaghtigh_equation_iff_repunit (x m y n : ℕ) (hy : 1 < y) (hx : 1 < x) :
    (x ^ m - 1) * (y - 1) = (y ^ n - 1) * (x - 1) ↔
      repunit x m = repunit y n := by
  have hx' : repunit x m * (x - 1) = x ^ m - 1 := repunit_mul_sub_one x m hx
  have hy' : repunit y n * (y - 1) = y ^ n - 1 := repunit_mul_sub_one y n hy
  constructor
  · intro h
    have hmul : repunit x m * ((x - 1) * (y - 1)) = repunit y n * ((x - 1) * (y - 1)) := by
      calc
        repunit x m * ((x - 1) * (y - 1)) = (repunit x m * (x - 1)) * (y - 1) := by ring
        _ = (x ^ m - 1) * (y - 1) := by rw [hx']
        _ = (y ^ n - 1) * (x - 1) := h
        _ = (repunit y n * (y - 1)) * (x - 1) := by rw [hy']
        _ = repunit y n * ((x - 1) * (y - 1)) := by ring
    have hpos : 0 < (x - 1) * (y - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · intro h
    calc
      (x ^ m - 1) * (y - 1) = (repunit x m * (x - 1)) * (y - 1) := by rw [hx']
      _ = repunit x m * ((x - 1) * (y - 1)) := by ring
      _ = repunit y n * ((x - 1) * (y - 1)) := by rw [h]
      _ = (repunit y n * (y - 1)) * (x - 1) := by ring
      _ = (y ^ n - 1) * (x - 1) := by rw [hy']

/-! ### The two known solutions -/

theorem goormaghtigh_solution_5_3_2_5 : IsGoormaghtighSolution 5 3 2 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

theorem goormaghtigh_solution_90_3_2_13 : IsGoormaghtighSolution 90 3 2 13 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

theorem repunit_five_three : repunit 5 3 = 31 := by
  norm_num [repunit, Finset.sum_range_succ]

theorem repunit_two_five : repunit 2 5 = 31 := by
  norm_num [repunit, Finset.sum_range_succ]

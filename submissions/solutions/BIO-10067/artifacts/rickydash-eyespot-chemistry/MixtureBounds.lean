import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

namespace EyespotMixtures

/-- Change the order of the element and reference sums in a linear mixture. -/
theorem swap_mixture {E J : Type*} [Fintype E] [Fintype J]
    (a : E → ℚ) (A : E → J → ℚ) (u : J → ℚ) :
    (∑ e, a e * (∑ j, A e j * u j)) = ∑ j, (∑ e, a e * A e j) * u j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- A feasible pair of dual element weights bounds the best attainable
multiplicative range for any nonnegative mixture of reference regions. -/
theorem elemental_lower_bound {E J : Type*} [Fintype E] [Fintype J]
    (A : E → J → ℚ) (u : J → ℚ) (a b : E → ℚ) (R : ℚ)
    (hu : ∀ j, 0 ≤ u j) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (norm : ∑ e, b e = 1)
    (low : ∀ e, 1 ≤ ∑ j, A e j * u j)
    (high : ∀ e, (∑ j, A e j * u j) ≤ R)
    (dual : ∀ j, (∑ e, a e * A e j) ≤ ∑ e, b e * A e j) :
    (∑ e, a e) ≤ R := by
  calc
    (∑ e, a e) ≤ ∑ e, a e * (∑ j, A e j * u j) := by
      apply Finset.sum_le_sum
      intro e he
      simpa using mul_le_mul_of_nonneg_left (low e) (ha e)
    _ = ∑ j, (∑ e, a e * A e j) * u j := swap_mixture a A u
    _ ≤ ∑ j, (∑ e, b e * A e j) * u j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (dual j) (hu j)
    _ = ∑ e, b e * (∑ j, A e j * u j) := (swap_mixture b A u).symm
    _ ≤ ∑ e, b e * R := Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (high e) (hb e)
    _ = R := by rw [← Finset.sum_mul, norm, one_mul]

end EyespotMixtures

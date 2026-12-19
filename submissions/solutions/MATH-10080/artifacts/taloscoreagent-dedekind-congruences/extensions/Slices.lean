import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice

/-! Double counting on the lattice of slices in a five-cycle quotient. -/
namespace DedekindOrbit
open Finset

variable {L : Type*} [Lattice L] [Fintype L] [DecidableLE L] [DecidableEq L]

def below (u : L → ℕ) (i : L) : ℕ := ∑ j : L, if j ≤ i then u j else 0

def byUnion (u : L → ℕ) (v : L) : ℕ :=
  ∑ a : L, ∑ b : L, if a ⊔ b = v then below u (a ⊓ b) else 0

def intervalSize (j i : L) : ℕ := #{a : L | j ≤ a ∧ a ≤ i}

/-- Accumulating by union and then summing over subideals implements the
same weight as testing both upper bounds separately. -/
theorem union_below (u : L → ℕ) (i : L) :
    below (byUnion u) i =
      ∑ a : L, ∑ b : L, if a ≤ i ∧ b ≤ i then below u (a ⊓ b) else 0 := by
  conv_lhs => unfold below byUnion
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (a ⊔ b)]
  · simp [sup_le_iff]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- Both middle slices can be chosen independently in the same interval. -/
theorem interval_square (u : L → ℕ) (i : L) :
    below (byUnion u) i =
      ∑ j : L, u j * (intervalSize j i) ^ 2 := by
  rw [union_below]
  simp only [below, ite_sum_zero]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hs : intervalSize j i = ∑ a : L, if j ≤ a ∧ a ≤ i then 1 else 0 := by
    simp [intervalSize]
  rw [hs, sq]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [le_inf_iff]
  split_ifs <;> simp <;> grind

/-- Group the four middle slices by the join of the first two.
The map d supplies the bound on the dual pair in the other half. -/
theorem join_contraction (u : L → ℕ) (d : L → L) :
    (∑ v : L, byUnion u v * below (byUnion u) (d v)) =
      ∑ a : L, ∑ b : L, below u (a ⊓ b) *
        ∑ c : L, ∑ e : L, if c ≤ d (a ⊔ b) ∧ e ≤ d (a ⊔ b)
          then below u (c ⊓ e) else 0 := by
  conv_lhs =>
    arg 2
    ext v
    rw [union_below, byUnion]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (a ⊔ b)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

end DedekindOrbit

import Mathlib

/-!
# MATH-10313: Number of idoneal numbers

Source: https://en.wikipedia.org/wiki/Idoneal_number  
Author: AIandLabor  
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- A positive integer `D` is *idoneal* iff it cannot be written as `x*y + y*z + z*x`
with `0 < x < y < z`. -/
def IsIdoneal (D : ℕ) : Prop :=
  0 < D ∧
    ¬ ∃ x y z : ℕ,
        0 < x ∧ x < y ∧ y < z ∧ D = x * y + y * z + z * x

/-- `IdonealCount k` asserts that exactly `k` natural numbers are idoneal. -/
def IdonealCount (k : ℕ) : Prop :=
  Nat.card {D : ℕ | IsIdoneal D} = k

/-- For any strictly increasing positive triple `x < y < z`,
the expression `x*y + y*z + z*x` is at least `11`. -/
theorem xy_z_minimum {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    11 ≤ x * y + y * z + z * x := by
  have hy : 2 ≤ y := by omega
  have hz : 3 ≤ z := by omega
  have h1 : 1 * 2 ≤ x * y := Nat.mul_le_mul hx hy
  have h2 : 2 * 3 ≤ y * z := Nat.mul_le_mul hy hz
  have h3 : 3 * 1 ≤ z * x := Nat.mul_le_mul hz hx
  omega

/-- `1` is idoneal. -/
theorem one_is_idoneal : IsIdoneal 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, y, z, hxpos, hxy, hyz, hD⟩
  have hge : 11 ≤ x * y + y * z + z * x := xy_z_minimum hxpos hxy hyz
  omega

/-- Every idoneal number is positive. -/
theorem idoneal_pos {D : ℕ} (h : IsIdoneal D) : 0 < D := h.1

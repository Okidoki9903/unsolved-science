import Mathlib

/-!
# Rank of 3 × 3 matrix multiplication over the rationals (FORM-20982)

Problem ID: FORM-20982
Source: https://doi.org/10.5281/zenodo.18364904
Author: AIandLabor

The question is whether the tensor for multiplying two 3 × 3 matrices decomposes into at most 22 rank-one tensors over the rational numbers.

This is an open question; this file records the statement and does not settle it.
-/

/-- The multiplication tensor of 3 × 3 matrices. The factors index a row and an intermediate index, two intermediate indices and a column, and the row and column of the product. -/
def matrixMulThreeTensor (a b c : Fin 3 × Fin 3) : ℚ :=
  if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then 1 else 0

/-- A decomposition of the 3 × 3 matrix multiplication tensor into `r` rank-one tensors over the rationals. -/
def HasMatrixMulThreeDecomposition (r : ℕ) : Prop :=
  ∃ U V W : Fin r → Fin 3 × Fin 3 → ℚ,
    ∀ a b c : Fin 3 × Fin 3,
      matrixMulThreeTensor a b c = ∑ s : Fin r, U s a * V s b * W s c

/-- Whether 3 × 3 matrix multiplication admits a rational bilinear decomposition of length at most 22. -/
def MatrixMulThreeRankAtMost22 : Prop :=
  ∃ r : ℕ, r ≤ 22 ∧ HasMatrixMulThreeDecomposition r

/-- The diagonal entries are ordered products of the corresponding input entries. -/
theorem matrixMulThreeTensor_self (a : Fin 3 × Fin 3) :
    matrixMulThreeTensor a a a = if a.1 = a.2 then 1 else 0 := by
  by_cases h : a.1 = a.2
  · simp [matrixMulThreeTensor, h]
  · simp [matrixMulThreeTensor, h, Ne.symm h]

/-- Adding one zero term preserves the existence of a decomposition. -/
theorem hasMatrixMulThreeDecomposition_succ {r : ℕ}
    (h : HasMatrixMulThreeDecomposition r) :
    HasMatrixMulThreeDecomposition (r + 1) := by
  obtain ⟨U, V, W, h⟩ := h
  refine ⟨Fin.snoc U (fun _ => 0), Fin.snoc V (fun _ => 0),
    Fin.snoc W (fun _ => 0), ?_⟩
  intro a b c
  rw [Fin.sum_univ_castSucc]
  simpa using h a b c

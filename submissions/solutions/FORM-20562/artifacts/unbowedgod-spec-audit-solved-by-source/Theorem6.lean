import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Theorem 6 of Chen–Chen–Li–Yang (2014), doi:10.1155/2014/702413

For idempotent `P₁, …, P_k`, `r(P₁ + ⋯ + P_k) = r(W(P₁,…,P_k)) - r(P₂) - ⋯ - r(P_k)`, where
`W` is the block matrix (8) of the paper.  The index `ι` below plays the role of `{2,…,k}`.
This is a formal check that the result printed in the source is correct; it is not a new theorem.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace RankIdempotent

variable {K : Type*} [Field K] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

/-- first block column without the corner: the stacked `P_j` -/
def col (P : ι → Matrix n n K) : Matrix (ι × n) n K := Matrix.of fun x b => P x.1 x.2 b

/-- first block row without the corner -/
def row (P : ι → Matrix n n K) : Matrix n (ι × n) K := Matrix.of fun a y => P y.1 a y.2

/-- the lower right corner: `0` on the block diagonal and `P_i P_j` off it -/
def corner (P : ι → Matrix n n K) : Matrix (ι × n) (ι × n) K :=
  Matrix.of fun x y => if x.1 = y.1 then 0 else (P x.1 * P y.1) x.2 y.2

/-- the block matrix `W(P₁, (P_j))` of equation (8) -/
def W (P₁ : Matrix n n K) (P : ι → Matrix n n K) : Matrix (n ⊕ ι × n) (n ⊕ ι × n) K :=
  fromBlocks ((1 / 2 : K) • P₁) (row P) (col P) (corner P)

/-- block diagonal of the `P_j` -/
def dg (P : ι → Matrix n n K) : Matrix (ι × n) (ι × n) K :=
  Matrix.of fun x y => if x.1 = y.1 then P x.1 x.2 y.2 else 0

lemma dg_apply (P : ι → Matrix n n K) (x y : ι × n) :
    dg P x y = if x.1 = y.1 then P x.1 x.2 y.2 else 0 := rfl

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
lemma col_apply (P : ι → Matrix n n K) (x : ι × n) (b : n) : col P x b = P x.1 x.2 b := rfl

omit [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] in
lemma row_apply (P : ι → Matrix n n K) (a : n) (y : ι × n) : row P a y = P y.1 a y.2 := rfl

lemma dg_mul_col {P : ι → Matrix n n K} (hP : ∀ j, P j * P j = P j) : dg P * col P = col P := by
  ext x b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · simp only [dg_apply, col_apply, ite_true]
    rw [← Matrix.mul_apply, hP]
  · intro j _ hj
    simp [dg_apply, hj.symm]
  · simp

lemma row_mul_dg {P : ι → Matrix n n K} (hP : ∀ j, P j * P j = P j) : row P * dg P = row P := by
  ext a y
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y.1]
  · simp only [dg_apply, row_apply, ite_true]
    rw [← Matrix.mul_apply, hP]
  · intro j _ hj
    simp [dg_apply, hj]
  · simp

lemma row_mul_col {P : ι → Matrix n n K} (hP : ∀ j, P j * P j = P j) :
    row P * col P = ∑ j, P j := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [row_apply, col_apply]
  rw [← Matrix.mul_apply, hP]

lemma corner_eq {P : ι → Matrix n n K} (hP : ∀ j, P j * P j = P j) :
    corner P = col P * row P - dg P := by
  ext x y
  have h : (col P * row P) x y = (P x.1 * P y.1) x.2 y.2 := by
    simp [Matrix.mul_apply, col, row]
  rw [Matrix.sub_apply, h]
  simp only [corner, dg, of_apply]
  split_ifs with hxy
  · rw [← hxy, hP, sub_self]
  · rw [sub_zero]

lemma rank_diag_sum {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix n n K)
    (D : Matrix m m K) : (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  have key : LinearMap.ker (fromBlocks A 0 0 D).mulVecLin ≃ₗ[K]
      LinearMap.ker A.mulVecLin × LinearMap.ker D.mulVecLin :=
    { toFun := fun x =>
        (⟨fun i => x.1 (Sum.inl i), by
          have h := x.2
          rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec] at h
          rw [LinearMap.mem_ker, mulVecLin_apply]
          ext i
          have := congrFun h (Sum.inl i)
          simpa [Function.comp_def] using this⟩,
         ⟨fun i => x.1 (Sum.inr i), by
          have h := x.2
          rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec] at h
          rw [LinearMap.mem_ker, mulVecLin_apply]
          ext i
          have := congrFun h (Sum.inr i)
          simpa [Function.comp_def] using this⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨Sum.elim y.1.1 y.2.1, by
        have h1 := y.1.2
        have h2 := y.2.2
        rw [LinearMap.mem_ker, mulVecLin_apply] at h1 h2
        rw [LinearMap.mem_ker, mulVecLin_apply, fromBlocks_mulVec]
        ext (i | i)
        · simpa using congrFun h1 i
        · simpa using congrFun h2 i⟩
      left_inv := fun x => by
        ext (i | i) <;> rfl
      right_inv := fun _ => rfl }
  have e := key.finrank_eq
  rw [Module.finrank_prod] at e
  have h1 := LinearMap.finrank_range_add_finrank_ker (fromBlocks A 0 0 D).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h1 h2 h3
  unfold Matrix.rank
  omega

lemma rank_dg (P : ι → Matrix n n K) : (dg P).rank = ∑ j, (P j).rank := by
  have hmul : ∀ (x : ι × n → K) (j : ι) (a : n),
      (dg P).mulVec x (j, a) = (P j).mulVec (fun b => x (j, b)) a := by
    intro x j a
    simp only [mulVec, dotProduct, dg, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp
  have key : LinearMap.ker (dg P).mulVecLin ≃ₗ[K] ((j : ι) → LinearMap.ker (P j).mulVecLin) :=
    { toFun := fun x j => ⟨fun b => x.1 (j, b), by
        have h := x.2
        rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
        ext a
        rw [← hmul, h]
        rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun x => (y x.1).1 x.2, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        ext ⟨j, a⟩
        rw [hmul]
        have h := (y j).2
        rw [LinearMap.mem_ker, mulVecLin_apply] at h
        exact congrFun h a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e := key.finrank_eq
  rw [Module.finrank_pi_fintype] at e
  have h1 := LinearMap.finrank_range_add_finrank_ker (dg P).mulVecLin
  have h2 : ∑ j, (P j).rank + ∑ j, Module.finrank K (LinearMap.ker (P j).mulVecLin) =
      Fintype.card ι * Fintype.card n := by
    rw [← Finset.sum_add_distrib]
    have : ∀ j ∈ (Finset.univ : Finset ι), (P j).rank +
        Module.finrank K (LinearMap.ker (P j).mulVecLin) = Fintype.card n := by
      intro j _
      have := LinearMap.finrank_range_add_finrank_ker (P j).mulVecLin
      rwa [Module.finrank_fintype_fun_eq_card] at this
    rw [Finset.sum_congr rfl this]
    simp
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at h1
  have h3 : (dg P).rank = Module.finrank K (LinearMap.range (dg P).mulVecLin) := rfl
  omega

/-- Equation (9), in additive form. -/
theorem rank_W (h2 : (2 : K) ≠ 0) (P₁ : Matrix n n K) (P : ι → Matrix n n K)
    (h₁ : P₁ * P₁ = P₁) (hP : ∀ j, P j * P j = P j) :
    (W P₁ P).rank = (P₁ + ∑ j, P j).rank + ∑ j, (P j).rank := by
  set C := col P
  set R := row P
  set Δ := dg P
  set H := (1 / 2 : K) • P₁
  have e1 : Δ * C = C := dg_mul_col hP
  have e2 : R * Δ = R := row_mul_dg hP
  have e3 : R * C = ∑ j, P j := row_mul_col hP
  have hW : W P₁ P = fromBlocks H R C (C * R - Δ) := by
    unfold W; rw [corner_eq hP]
  let X : Matrix (n ⊕ ι × n) (n ⊕ ι × n) K := fromBlocks 1 0 (-C) 1
  let Y : Matrix (n ⊕ ι × n) (n ⊕ ι × n) K := fromBlocks 1 R 0 1
  let Z : Matrix (n ⊕ ι × n) (n ⊕ ι × n) K := fromBlocks 1 0 (C - C * H) 1
  have hX : IsUnit X.det := by simp [X]
  have hY : IsUnit Y.det := by simp [Y]
  have hZ : IsUnit Z.det := by simp [Z]
  have hprod : Y * (X * W P₁ P) * Z =
      fromBlocks ((P₁ + ∑ j, P j) * (1 - H)) 0 0 (-Δ) := by
    have hHH : P₁ * H = H := by
      simp only [H, Matrix.mul_smul, h₁]
    have hPH : P₁ - H = H := by
      simp only [H]
      rw [sub_eq_iff_eq_add, ← add_smul]
      have : (1 / 2 : K) + 1 / 2 = 1 := by field_simp; norm_num
      rw [this, one_smul]
    rw [hW]
    simp only [X, Y, Z, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_neg, Matrix.add_mul, ← Matrix.mul_assoc, e1, e2, e3, Matrix.sub_mul]
    congr 1
    · rw [hHH]
      have hh : P₁ + ∑ j, P j - (H + (∑ j, P j) * H) =
          (P₁ - H) + ∑ j, P j - (∑ j, P j) * H := by abel
      rw [hh, hPH]
      abel
    · abel
    · abel
    · abel
  have hr : (Y * (X * W P₁ P) * Z).rank = (W P₁ P).rank := by
    rw [rank_mul_eq_left_of_isUnit_det Z _ hZ, rank_mul_eq_right_of_isUnit_det Y _ hY,
      rank_mul_eq_right_of_isUnit_det X _ hX]
  have hH : IsUnit (1 - H).det := by
    have : (1 - H) * (1 + P₁) = 1 := by
      have hHP : H * P₁ = H := by simp only [H, Matrix.smul_mul, h₁]
      have hPH : P₁ = H + H := by
        simp only [H]
        rw [← add_smul]
        have : (1 / 2 : K) + 1 / 2 = 1 := by field_simp; norm_num
        rw [this, one_smul]
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.one_mul, Matrix.mul_one, hHP]
      have hh : 1 + P₁ - (H + H) = 1 + (P₁ - (H + H)) := by abel
      rw [hh, ← hPH, sub_self, add_zero]
    have hd := congrArg Matrix.det this
    rw [det_mul, det_one] at hd
    exact IsUnit.of_mul_eq_one _ hd
  have hneg : (-Δ).rank = Δ.rank := by
    have : (-Δ : Matrix (ι × n) (ι × n) K) = (-1 : Matrix (ι × n) (ι × n) K) * Δ := by simp
    rw [this, rank_mul_eq_right_of_isUnit_det]
    simp [det_neg]
  rw [← hr, hprod, rank_diag_sum, rank_mul_eq_left_of_isUnit_det _ _ hH, hneg, rank_dg]

/-- **Theorem 6 (equation (9)) of the source**: `k` idempotent `N × N` complex matrices
`P 0, …, P (k-1)` (written `k = t + 1`). -/
theorem theorem6 (N t : ℕ) (P : Fin (t + 1) → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, P i * P i = P i) :
    ((∑ i, P i).rank : ℤ) =
      ((W (P 0) fun j : Fin t => P j.succ).rank : ℤ) - ∑ j : Fin t, ((P j.succ).rank : ℤ) := by
  have h := rank_W (by norm_num) (P 0) (fun j : Fin t => P j.succ) (hP 0) fun j => hP _
  rw [Fin.sum_univ_succ]
  rw [h]
  push_cast
  ring

end RankIdempotent

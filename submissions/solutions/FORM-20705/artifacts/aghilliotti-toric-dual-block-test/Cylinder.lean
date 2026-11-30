import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open Matrix
open scoped MatrixOrder BigOperators

namespace ToricDual

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- A finite rank-one representation with left coordinates restricted to the given cone. -/
def AtomCone {ι : Type*} [Fintype ι] (W : Set (ι → ℝ)) (M : Matrix ι ι ℝ) : Prop :=
  ∃ (n : ℕ) (z : Fin n → ι → ℝ), (∀ a, z a ∈ W) ∧
    M = ∑ a, Matrix.vecMulVec (z a) (z a)

def Cylinder (W : Set (p → ℝ)) : Set ((p ⊕ q) → ℝ) :=
  {z | (fun i => z (Sum.inl i)) ∈ W}

theorem posSemidef_of_atoms {ι : Type*} [Fintype ι] {W : Set (ι → ℝ)}
    {M : Matrix ι ι ℝ} (h : AtomCone W M) : M.PosSemidef := by
  obtain ⟨n, z, _, rfl⟩ := h
  classical
  apply Matrix.posSemidef_sum
  intro i hi
  simpa using (Matrix.posSemidef_vecMulVec_self_star (z i))

theorem block_cross_range {B : Matrix p p ℝ} {C : Matrix p q ℝ} {D : Matrix q q ℝ}
    (h : (Matrix.fromBlocks B C C.transpose D).PosSemidef) :
    ∃ E : Matrix p q ℝ, C = B * E := by
  have hB : B.PosSemidef := by
    have hb : (fromBlocks B C C.transpose D).submatrix Sum.inl Sum.inl = B := by
      ext i j
      rfl
    simpa only [hb] using h.submatrix (Sum.inl : p → p ⊕ q)
  have hker : B.toEuclideanLin.ker ≤ C.conjTranspose.toEuclideanLin.ker := by
    intro x hx
    have hx0 : B *ᵥ (x : p → ℝ) = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)
    have hz : star ((x : p → ℝ) ⊕ᵥ (0 : q → ℝ)) ⬝ᵥ
        Matrix.fromBlocks B C C.transpose D *ᵥ ((x : p → ℝ) ⊕ᵥ (0 : q → ℝ)) = 0 := by
      simp [Matrix.fromBlocks_mulVec, hx0, dotProduct, Fintype.sum_sum_type]
    have hz0 := h.dotProduct_mulVec_zero_iff.mp hz
    apply LinearMap.mem_ker.mpr
    ext j
    simpa [Matrix.fromBlocks_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial, hx0] using
      congrFun hz0 (Sum.inr j)
  have hr : C.toEuclideanLin.range ≤ B.toEuclideanLin.range := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hker
    have hrel := Submodule.orthogonal_le hker
    rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker, LinearMap.adjoint_adjoint,
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).adjoint_eq] at hrel
    exact hrel
  have he (j : q) : ∃ v : p → ℝ, C.col j = B *ᵥ v := by
    have hm : (WithLp.toLp 2 (C.col j)) ∈ C.toEuclideanLin.range := by
      refine ⟨WithLp.toLp 2 (Pi.single j 1), ?_⟩
      ext i
      simp [Matrix.toEuclideanLin, Matrix.mulVec_single, Matrix.col]
    obtain ⟨v, hv⟩ := hr hm
    exact ⟨v, congrArg WithLp.ofLp hv.symm⟩
  choose e heq using he
  refine ⟨fun i j => e j i, ?_⟩
  ext i j
  exact congrFun (heq j) i

theorem residual_posSemidef {B : Matrix p p ℝ} {E : Matrix p q ℝ} {D : Matrix q q ℝ}
    (hb : B.transpose = B) (h : (fromBlocks B (B * E) (B * E).transpose D).PosSemidef) :
    (D - E.transpose * B * E).PosSemidef := by
  let K : Matrix (p ⊕ q) (p ⊕ q) ℝ := fromBlocks 1 (-E) 0 1
  have hK := h.conjTranspose_mul_mul_same K
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hK
  have he : K.transpose * fromBlocks B (B * E) (B * E).transpose D * K
      = fromBlocks B 0 0 (D - E.transpose * B * E) := by
    simp [K, fromBlocks_transpose, fromBlocks_multiply, transpose_mul, hb, Matrix.mul_assoc,
      sub_eq_add_neg, add_comm]
  rw [he] at hK
  have hsub : (fromBlocks B 0 0 (D - E.transpose * B * E)).submatrix Sum.inr Sum.inr
      = D - E.transpose * B * E := by
    ext i j
    rfl
  simpa only [hsub] using hK.submatrix (Sum.inr : q → p ⊕ q)

theorem psd_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.PosSemidef) :
    ∃ X : Matrix ι ι ℝ, M = X * X.transpose := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨X.transpose, ?_⟩
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hX

theorem block_diagonal_atoms {W : Set (p → ℝ)} (hzero : 0 ∈ W)
    {B : Matrix p p ℝ} {S : Matrix q q ℝ} (hB : AtomCone W B) (hS : S.PosSemidef) :
    AtomCone (Cylinder (q := q) W) (fromBlocks B 0 0 S) := by
  obtain ⟨n, u, hu, hsum⟩ := hB
  obtain ⟨X, hX⟩ := psd_gram S hS
  let eq := Fintype.equivFin q
  let v : Fin (Fintype.card q) → q → ℝ := fun j i => X i (eq.symm j)
  have hsumS : S = ∑ j, Matrix.vecMulVec (v j) (v j) := by
    rw [hX]
    ext i j
    simp only [Matrix.sum_apply, vecMulVec_apply, v]
    exact Fintype.sum_equiv eq _ _ (by intro k; simp)
  let z : Fin (n + Fintype.card q) → (p ⊕ q) → ℝ :=
    Fin.addCases (fun a => Sum.elim (u a) 0) (fun b => Sum.elim 0 (v b))
  refine ⟨_, z, ?_, ?_⟩
  · intro a
    induction a using Fin.addCases with
    | left j =>
      change (fun i => z (Fin.castAdd _ j) (Sum.inl i)) ∈ W
      simpa [z] using hu j
    | right j =>
      change (fun i => z (Fin.natAdd _ j) (Sum.inl i)) ∈ W
      change (fun _ : p => (0 : ℝ)) ∈ W at hzero
      simpa [z] using hzero
  · rw [Fin.sum_univ_add]
    ext i j
    cases i <;> cases j <;> simp [z, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply]
    · simpa only [Matrix.sum_apply, vecMulVec_apply] using congrFun (congrFun hsum _) _
    · simpa only [Matrix.sum_apply, vecMulVec_apply] using congrFun (congrFun hsumS _) _

theorem cylinder_congruence {W : Set (p → ℝ)} {M : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hM : AtomCone (Cylinder (q := q) W) M) (E : Matrix p q ℝ) :
    let K : Matrix (p ⊕ q) (p ⊕ q) ℝ := fromBlocks 1 0 E.transpose 1
    AtomCone (Cylinder (q := q) W) (K * M * K.transpose) := by
  intro K
  obtain ⟨n, u, hu, hsum⟩ := hM
  refine ⟨n, fun i => K *ᵥ u i, ?_, ?_⟩
  · intro i
    change (fun j => (K *ᵥ u i) (Sum.inl j)) ∈ W
    have heq : (fun j => (K *ᵥ u i) (Sum.inl j)) = fun j => u i (Sum.inl j) := by
      funext j
      simp [K, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [heq]
    exact hu i
  · rw [hsum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Principal-block characterization of finite cylinder atom representations. -/
theorem cylinder_atom_iff (W : Set (p → ℝ)) (hzero : 0 ∈ W)
    (B : Matrix p p ℝ) (C : Matrix p q ℝ) (D : Matrix q q ℝ) :
    let M := fromBlocks B C C.transpose D
    AtomCone (Cylinder (q := q) W) M ↔ M.PosSemidef ∧ AtomCone W B := by
  intro M
  constructor
  · intro h
    refine ⟨posSemidef_of_atoms h, ?_⟩
    obtain ⟨n, z, hz, hs⟩ := h
    refine ⟨n, fun a i => z a (Sum.inl i), hz, ?_⟩
    ext i j
    simpa [M, Matrix.sum_apply, vecMulVec_apply] using congrFun (congrFun hs (Sum.inl i)) (Sum.inl j)
  · rintro ⟨hM, hB⟩
    obtain ⟨E, hE⟩ := block_cross_range hM
    have hb : B.transpose = B := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (posSemidef_of_atoms hB).1.eq
    have hp : (fromBlocks B (B * E) (B * E).transpose D).PosSemidef := by
      simpa [M, ← hE] using hM
    let S := D - E.transpose * B * E
    have hS : S.PosSemidef := residual_posSemidef hb hp
    have hLift := cylinder_congruence (block_diagonal_atoms hzero hB hS) E
    have hMat : let K : Matrix (p ⊕ q) (p ⊕ q) ℝ := fromBlocks 1 0 E.transpose 1
        K * fromBlocks B 0 0 S * K.transpose = M := by
      intro K
      simp [K, S, M, hE, hb, fromBlocks_transpose, fromBlocks_multiply,
        transpose_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    dsimp only at hMat hLift
    rwa [hMat] at hLift

end ToricDual

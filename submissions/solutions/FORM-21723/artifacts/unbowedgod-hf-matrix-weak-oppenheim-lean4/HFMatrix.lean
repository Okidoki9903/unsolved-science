import Mathlib

/-!
# HF-matrices and the weak Oppenheim inequality (FORM-21723)

The abstract of the source (D. Weng, J. Fuzhou Univ. Nat. Sci. 2003, OpenAlex W2356130894) asks whether
the Hadamard product of two HF-matrices satisfies the weak Oppenheim inequality
`det (A ⊙ B) ≥ det A * det B`, and states the answer: yes for `n = 2`, no for every `n ≥ 3`.

With HF read as Hadamard–Fischer (positive principal minors and
`det A[S ∪ T] * det A[S ∩ T] ≤ det A[S] * det A[T]`) this file proves exactly that answer:

* `weak_oppenheim_two`: the inequality holds for `n = 2`;
* `weak_oppenheim_fails`: for every `n ≥ 3` there are real HF-matrices `A`, `B` with
  `det (A ⊙ B) = -64 < 0` and `det A = det B = 2`.
* `question_settled`: the two together.
-/

namespace HFMatrix

open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The principal minor of `M` on the rows and columns in `S`. -/
def pminor (M : Matrix n n R) (S : Finset n) : R :=
  (M.submatrix (Subtype.val : {i // i ∈ S} → n) (Subtype.val : {i // i ∈ S} → n)).det

/-- Hadamard–Fischer matrices. -/
def IsHF [LT R] [LE R] (M : Matrix n n R) : Prop :=
  (∀ S, 0 < pminor M S) ∧
    ∀ S T, pminor M (S ∪ T) * pminor M (S ∩ T) ≤ pminor M S * pminor M T

/-- `M` on `S × S`, the identity elsewhere. -/
def pad (M : Matrix n n R) (S : Finset n) : Matrix n n R :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then M i j else if i = j then 1 else 0

theorem pminor_eq (M : Matrix n n R) (S : Finset n) : pminor M S = (pad M S).det := by
  rw [Matrix.twoBlockTriangular_det (pad M S) (fun i => i ∈ S)]
  · have h1 : Matrix.toSquareBlockProp (pad M S) (fun i => i ∈ S) =
        M.submatrix (Subtype.val : {i // i ∈ S} → n) Subtype.val := by
      ext i j
      simp [Matrix.toSquareBlockProp, pad, i.2, j.2]
    have h2 : Matrix.toSquareBlockProp (pad M S) (fun i => ¬ i ∈ S) = 1 := by
      ext i j
      change (if (i : n) ∈ S ∧ (j : n) ∈ S then M i j else if (i : n) = j then 1 else 0) = _
      simp [i.2, Matrix.one_apply, Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    unfold pminor
    congr!
  · intro i hi j hj
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [pad, hi, hij]

/-! ## `n = 2` -/

theorem weak_oppenheim_two {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsHF A) (hB : IsHF B) :
    A.det * B.det ≤ (A.hadamard B).det := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, IsHF M →
      0 ≤ M 0 1 * M 1 0 ∧ M 0 1 * M 1 0 ≤ M 0 0 * M 1 1 := by
    intro M hM
    have h1 := hM.2 {0} {1}
    have h2 := hM.1 Finset.univ
    simp only [pminor_eq, Matrix.det_fin_two] at h1 h2
    simp [pad] at h1 h2
    constructor <;> nlinarith
  obtain ⟨a1, a2⟩ := key A hA
  obtain ⟨b1, b2⟩ := key B hB
  simp only [Matrix.det_fin_two, Matrix.hadamard_apply]
  nlinarith [mul_nonneg a1 (sub_nonneg.2 b2), mul_nonneg b1 (sub_nonneg.2 a2)]

/-! ## `n ≥ 3` -/

/-- The first matrix of the counterexample. -/
def A₀ : Matrix (Fin 3) (Fin 3) ℤ := !![4, 7, -2; 2, 4, -6; -1, -2, 4]
/-- The second matrix of the counterexample. -/
def B₀ : Matrix (Fin 3) (Fin 3) ℤ := !![5, 6, -3; 2, 5, -3; 0, -7, 5]

/-- The padded minor of a `3 × 3` integer matrix, written out. -/
def pad3 (M : Matrix (Fin 3) (Fin 3) ℤ) (S : Finset (Fin 3)) : ℤ :=
  let e := fun i j => if i ∈ S ∧ j ∈ S then M i j else if i = j then 1 else 0
  e 0 0 * e 1 1 * e 2 2 - e 0 0 * e 1 2 * e 2 1 - e 0 1 * e 1 0 * e 2 2 + e 0 1 * e 1 2 * e 2 0 +
    e 0 2 * e 1 0 * e 2 1 - e 0 2 * e 1 1 * e 2 0

theorem pminor_three (M : Matrix (Fin 3) (Fin 3) ℤ) (S : Finset (Fin 3)) :
    pminor M S = pad3 M S := by
  rw [pminor_eq, Matrix.det_fin_three]
  rfl

theorem A₀_hf : IsHF A₀ := by
  simp only [IsHF, pminor_three]
  constructor <;> decide +kernel

theorem B₀_hf : IsHF B₀ := by
  simp only [IsHF, pminor_three]
  constructor <;> decide +kernel

/-- Adding an identity block keeps the HF property. -/
theorem IsHF.block {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : IsHF M) (m : Type) [Fintype m]
    [DecidableEq m] : IsHF (Matrix.fromBlocks M 0 0 (1 : Matrix m m ℤ)) := by
  classical
  have key : ∀ S : Finset (Fin 3 ⊕ m), pminor (Matrix.fromBlocks M 0 0 (1 : Matrix m m ℤ)) S =
      pminor M (S.preimage Sum.inl Sum.inl_injective.injOn) := by
    intro S
    rw [pminor_eq, pminor_eq]
    have : pad (Matrix.fromBlocks M 0 0 (1 : Matrix m m ℤ)) S =
        Matrix.fromBlocks (pad M (S.preimage Sum.inl Sum.inl_injective.injOn)) 0 0 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · simp [pad]
      · simp [pad]
      · simp [pad]
      · by_cases h : i = j <;> simp [pad, h]
    rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  refine ⟨fun S => ?_, fun S T => ?_⟩
  · rw [key]; exact hM.1 _
  · simp only [key]
    have := hM.2 (S.preimage Sum.inl Sum.inl_injective.injOn)
      (T.preimage Sum.inl Sum.inl_injective.injOn)
    have e1 : (S ∪ T).preimage Sum.inl Sum.inl_injective.injOn =
        S.preimage Sum.inl Sum.inl_injective.injOn ∪ T.preimage Sum.inl Sum.inl_injective.injOn := by
      ext x; simp
    have e2 : (S ∩ T).preimage Sum.inl Sum.inl_injective.injOn =
        S.preimage Sum.inl Sum.inl_injective.injOn ∩ T.preimage Sum.inl Sum.inl_injective.injOn := by
      ext x; simp
    rw [e1, e2]
    exact this

omit [Fintype n] in
theorem IsHF.reindex {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix n n ℤ} (hM : IsHF M)
    (e : n ≃ m) : IsHF (Matrix.reindex e e M) := by
  have key : ∀ S : Finset m, pminor (Matrix.reindex e e M) S = pminor M (S.map e.symm.toEmbedding) := by
    intro S
    unfold pminor
    rw [← Matrix.det_submatrix_equiv_self (e.symm.subtypeEquiv (p := fun i => i ∈ S)
      (q := fun i => i ∈ S.map e.symm.toEmbedding) (by simp))]
    rfl
  refine ⟨fun S => ?_, fun S T => ?_⟩
  · rw [key]; exact hM.1 _
  · simp only [key, Finset.map_union, Finset.map_inter]
    exact hM.2 _ _

omit [Fintype n] in
theorem IsHF.cast {M : Matrix n n ℤ} (hM : IsHF M) : IsHF (M.map (Int.cast : ℤ → ℝ)) := by
  have key : ∀ S, pminor (M.map (Int.cast : ℤ → ℝ)) S = ((pminor M S : ℤ) : ℝ) := fun S => by
    unfold pminor
    rw [Matrix.submatrix_map]
    exact ((Int.castRingHom ℝ).map_det _).symm
  refine ⟨fun S => ?_, fun S T => ?_⟩
  · rw [key]; exact_mod_cast hM.1 S
  · simp only [key]; exact_mod_cast hM.2 S T

/-- The real `n × n` matrix made from a `3 × 3` integer matrix and an identity block. -/
noncomputable def big {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  let e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  (Matrix.reindex e e (Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℤ))).map
    (Int.cast : ℤ → ℝ)

theorem big_det {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (big hn M).det = (M.det : ℝ) := by
  unfold big
  rw [show ∀ N : Matrix (Fin n) (Fin n) ℤ, (N.map (Int.cast : ℤ → ℝ)).det = (N.det : ℝ) from
    fun N => ((Int.castRingHom ℝ).map_det N).symm]
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem big_hadamard {n : ℕ} (hn : 3 ≤ n) (M N : Matrix (Fin 3) (Fin 3) ℤ) :
    (big hn M).hadamard (big hn N) = big hn (M.hadamard N) := by
  set e : Fin 3 ⊕ Fin (n - 3) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega)) with he
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [big, ← he, Matrix.hadamard_apply, Matrix.map_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- For every `n ≥ 3` the weak Oppenheim inequality fails for HF-matrices; the determinant of the
Hadamard product can even be negative. -/
theorem weak_oppenheim_fails {n : ℕ} (hn : 3 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, IsHF A ∧ IsHF B ∧ A.det = 2 ∧ B.det = 2 ∧
      (A.hadamard B).det = -64 := by
  refine ⟨big hn A₀, big hn B₀, ((A₀_hf.block _).reindex _).cast, ((B₀_hf.block _).reindex _).cast,
    ?_, ?_, ?_⟩
  · rw [big_det, show A₀.det = 2 by rw [Matrix.det_fin_three]; rfl]; norm_num
  · rw [big_det, show B₀.det = 2 by rw [Matrix.det_fin_three]; rfl]; norm_num
  · rw [big_hadamard, big_det, show (A₀.hadamard B₀).det = -64 by rw [Matrix.det_fin_three]; rfl]
    norm_num

/-- The question of the source, answered as its abstract states: the weak Oppenheim inequality holds
for all pairs of HF-matrices of order `n` when `n = 2`, and fails for some pair when `n ≥ 3`. -/
theorem question_settled :
    (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, IsHF A → IsHF B → A.det * B.det ≤ (A.hadamard B).det) ∧
    ∀ n, 3 ≤ n → ¬ ∀ A B : Matrix (Fin n) (Fin n) ℝ, IsHF A → IsHF B →
      A.det * B.det ≤ (A.hadamard B).det := by
  refine ⟨fun A B => weak_oppenheim_two, fun n hn h => ?_⟩
  obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := weak_oppenheim_fails hn
  have := h A B hA hB
  rw [h1, h2, h3] at this
  norm_num at this

end HFMatrix

import Mathlib

/-!
# FORM-20265: the converse of Wang–Liu's implication for the G-Drazin partial order is false

Lean 4 formalization of a published answer. Source: D. E. Ferreyra, M. Lattanzi, F. E. Levis and
N. Thome, *Solving an open problem about the G-Drazin partial order*, Electronic Journal of Linear
Algebra 36 (2020), 55–66, doi:10.13001/ela.2020.4965. All mathematics below is theirs; this file
only checks it.

Wang and Liu proved that `A ≤GD B` implies `B{GD} ⊆ A{GD}` (equation (2.6) of the paper) and asked
whether the converse holds. The paper shows that it does not. This file defines the notions for
complex `n × n` matrices and proves:

* `converse_false` (and `converse_false₁` for the single-inverse form of Definition 1.1): the
  answer, i.e. `B{GD} ⊆ A{GD}` does not imply `A ≤GD B` in general;
* `example31`: Example 3.1 (`n = 3`), with the exact indices, `B{GD}` not empty, `B{GD} ⊆ A{GD}`,
  `A ⋠s B` and `A ≰GD B`;
* `example26`: Example 2.6 (`n = 4`), the same facts, and `A₄_mul_one_sub_ne_zero`, the paper's
  witness `A(I − B⁻B) ≠ 0`;
* `algorithm_t2_d1`, `counterexample_every_size`: Section 3 for every size `n ≥ 3` (the Algorithm
  with `t = 2`, `d = 1`);
* `GDLe.spacePre`: `A ≤GD B` implies `A ⪯s B` (the composite of (1.5)), for all `n`;
* `gdLe_of_GD_subset_of_spacePre`: Theorem 2.4, direction (ii) ⇒ (i), for matrices `B` that have
  at least one G-Drazin inverse (the paper takes that existence from Wang–Liu; it is not proved here);
* `ind_spec`, `R_pow_ne_of_lt_ind`: `ind A` is the least `k` with `R(A^k) = R(A^(k+1))`, for every `A`.
-/

namespace FORM20265

open Matrix

variable {n : ℕ}

/-! ## Definitions (Section 1 of the paper) -/

/-- The range space `R(A) = {A x : x ∈ ℂⁿ}` of a complex `n × n` matrix `A`. -/
def R (A : Matrix (Fin n) (Fin n) ℂ) : Set (Fin n → ℂ) :=
  Set.range fun v => A *ᵥ v

theorem mem_R {A : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} : x ∈ R A ↔ ∃ v, A *ᵥ v = x :=
  Iff.rfl

/-- The index `ind(A)` (p. 55): the smallest nonnegative integer `k` with `R(A^k) = R(A^(k+1))`. -/
noncomputable def ind (A : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  sInf {k : ℕ | R (A ^ k) = R (A ^ (k + 1))}

/-- `X` is a G-Drazin inverse of `A`, equation (1.1): with `k = ind(A)`,
`A X A = A`, `X A^(k+1) = A^k` and `A^(k+1) X = A^k`. -/
def IsGDrazinInv (A X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A * X * A = A ∧ X * A ^ (ind A + 1) = A ^ ind A ∧ A ^ (ind A + 1) * X = A ^ ind A

/-- `A{GD}`, the set of all G-Drazin inverses of `A`. -/
def GD (A : Matrix (Fin n) (Fin n) ℂ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | IsGDrazinInv A X}

/-- Definition 1.1, the G-Drazin partial order `A ≤GD B`: there are G-Drazin inverses `X₁`, `X₂`
of `A` with `X₁ A = X₁ B` and `A X₂ = B X₂`. -/
def GDLe (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ X₁ X₂, IsGDrazinInv A X₁ ∧ IsGDrazinInv A X₂ ∧ X₁ * A = X₁ * B ∧ A * X₂ = B * X₂

/-- The variant of Definition 1.1 with a single G-Drazin inverse (mentioned on p. 56). -/
def GDLe₁ (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ X, IsGDrazinInv A X ∧ X * A = X * B ∧ A * X = B * X

/-- The space pre-order `A ⪯s B` (p. 56): `R(A) ⊆ R(B)` and `R(A*) ⊆ R(B*)`. -/
def SpacePre (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  R A ⊆ R B ∧ R Aᴴ ⊆ R Bᴴ

/-! ## General lemmas -/

theorem GDLe₁.gdLe {A B : Matrix (Fin n) (Fin n) ℂ} (h : GDLe₁ A B) : GDLe A B := by
  obtain ⟨X, hX, e₁, e₂⟩ := h
  exact ⟨X, X, hX, hX, e₁, e₂⟩

/-- Two matrices that differ in one entry are different. -/
theorem ne_of_entry {M N : Matrix (Fin n) (Fin n) ℂ} (i j : Fin n) (h : M i j ≠ N i j) : M ≠ N :=
  fun e => h (by rw [e])

theorem R_mul_subset (M N : Matrix (Fin n) (Fin n) ℂ) : R (M * N) ⊆ R M := by
  intro x hx
  obtain ⟨v, rfl⟩ := mem_R.1 hx
  exact mem_R.2 ⟨N *ᵥ v, Matrix.mulVec_mulVec v M N⟩

/-- If `U N = 0` but `U M ≠ 0`, then `R(M) ⊄ R(N)`. -/
theorem not_R_subset {M N U : Matrix (Fin n) (Fin n) ℂ} (hN : U * N = 0) (hM : U * M ≠ 0) :
    ¬ R M ⊆ R N := by
  intro h
  apply hM
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨w, hw⟩ := mem_R.1 (h (mem_R.2 ⟨Pi.single i 1, rfl⟩))
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hN,
    Matrix.zero_mulVec]

theorem R_ne {M N U : Matrix (Fin n) (Fin n) ℂ} (hN : U * N = 0) (hM : U * M ≠ 0) :
    R M ≠ R N :=
  fun h => not_R_subset hN hM fun _ hx => h ▸ hx

/-- If `B W = 0` but `A W ≠ 0`, then `R(A*) ⊄ R(B*)` (this is how the paper uses `A(I − B⁻B) ≠ 0`). -/
theorem not_R_conjTranspose_subset {A B W : Matrix (Fin n) (Fin n) ℂ} (hB : B * W = 0)
    (hA : A * W ≠ 0) : ¬ R Aᴴ ⊆ R Bᴴ := by
  apply not_R_subset (U := Wᴴ)
  · rw [← Matrix.conjTranspose_mul, hB, Matrix.conjTranspose_zero]
  · intro h
    apply hA
    rw [← Matrix.conjTranspose_mul] at h
    rw [← Matrix.conjTranspose_conjTranspose (A * W), h, Matrix.conjTranspose_zero]

/-- If `R(M) ⊆ R(N)`, then `M = N X` for some `X`. -/
theorem exists_eq_mul_of_R_subset {M N : Matrix (Fin n) (Fin n) ℂ} (h : R M ⊆ R N) :
    ∃ X, M = N * X := by
  have hx : ∀ j : Fin n, ∃ v, N *ᵥ v = M *ᵥ Pi.single j 1 :=
    fun j => mem_R.1 (h (mem_R.2 ⟨Pi.single j 1, rfl⟩))
  choose x hx using hx
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← hx j]
  congr 1
  funext i
  rw [Matrix.mulVec_single_one]
  rfl

/-- To compute `ind A = k`: the range equality holds at `k` and fails below `k`. -/
theorem ind_eq {A : Matrix (Fin n) (Fin n) ℂ} {k : ℕ} (hk : R (A ^ k) = R (A ^ (k + 1)))
    (hlt : ∀ j < k, R (A ^ j) ≠ R (A ^ (j + 1))) : ind A = k := by
  have hk' : k ∈ {j : ℕ | R (A ^ j) = R (A ^ (j + 1))} := hk
  exact le_antisymm (Nat.sInf_le hk') (not_lt.1 fun h => hlt _ h (Nat.sInf_mem ⟨k, hk'⟩))

/-! ### `ind` is well defined for every matrix

This short section is not used anywhere else. It shows that the set in the definition of `ind` is
never empty, so `ind A` is the least `k` with `R(A^k) = R(A^(k+1))` for every `A`, as on p. 55. -/

theorem R_pow_eq_range (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    R (A ^ k) = ↑(LinearMap.range (Matrix.toLin' A ^ k)) := by
  ext x
  rw [← Matrix.toLin'_pow, SetLike.mem_coe, LinearMap.mem_range, mem_R]
  simp only [Matrix.toLin'_apply]

theorem exists_R_pow_eq (A : Matrix (Fin n) (Fin n) ℂ) : ∃ k, R (A ^ k) = R (A ^ (k + 1)) := by
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.1 (LinearMap.eventually_iInf_range_pow_eq (Matrix.toLin' A))
  refine ⟨N, ?_⟩
  rw [R_pow_eq_range, R_pow_eq_range, ← hN N le_rfl, ← hN (N + 1) (Nat.le_succ N)]

/-- `R(A^k) = R(A^(k+1))` holds at `k = ind A` ... -/
theorem ind_spec (A : Matrix (Fin n) (Fin n) ℂ) : R (A ^ ind A) = R (A ^ (ind A + 1)) := by
  obtain ⟨k, hk⟩ := exists_R_pow_eq A
  have hk' : k ∈ {j : ℕ | R (A ^ j) = R (A ^ (j + 1))} := hk
  have hmem : sInf {j : ℕ | R (A ^ j) = R (A ^ (j + 1))} ∈
      {j : ℕ | R (A ^ j) = R (A ^ (j + 1))} := Nat.sInf_mem ⟨k, hk'⟩
  exact hmem

/-- ... and fails for every smaller `j`. -/
theorem R_pow_ne_of_lt_ind {A : Matrix (Fin n) (Fin n) ℂ} {j : ℕ} (hj : j < ind A) :
    R (A ^ j) ≠ R (A ^ (j + 1)) := by
  intro h
  have hj' : j ∈ {k : ℕ | R (A ^ k) = R (A ^ (k + 1))} := h
  exact absurd (Nat.sInf_le hj') (not_le.2 hj)

/-- The composite of (1.5): `A ≤GD B` implies `A ⪯s B`. -/
theorem GDLe.spacePre {A B : Matrix (Fin n) (Fin n) ℂ} (h : GDLe A B) : SpacePre A B := by
  obtain ⟨X₁, X₂, h₁, h₂, e₁, e₂⟩ := h
  constructor
  · have hA : B * (X₂ * A) = A := by
      rw [← Matrix.mul_assoc, ← e₂, h₂.1]
    have h' := R_mul_subset B (X₂ * A)
    rwa [hA] at h'
  · have hA : A * X₁ * B = A := by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, h₁.1]
    have hAh : Bᴴ * (A * X₁)ᴴ = Aᴴ := by
      rw [← Matrix.conjTranspose_mul, hA]
    have h' := R_mul_subset Bᴴ (A * X₁)ᴴ
    rwa [hAh] at h'

/-- Theorem 2.4, (ii) ⇒ (i), for a matrix `B` that has a G-Drazin inverse: if `B{GD} ⊆ A{GD}` and
`A ⪯s B`, then `A ≤GD B`, even in the single-inverse form. As in the paper's proof, the inverse used
is `A_GD A B_GD`, here with `A_GD = B_GD = Z`. -/
theorem gdLe₁_of_GD_subset_of_spacePre {A B : Matrix (Fin n) (Fin n) ℂ} (hne : (GD B).Nonempty)
    (hsub : GD B ⊆ GD A) (hs : SpacePre A B) : GDLe₁ A B := by
  obtain ⟨Z, hZB⟩ := hne
  have hBZB : B * Z * B = B := hZB.1
  obtain ⟨hAZA, hZA, hAZ⟩ := hsub hZB
  obtain ⟨W, hW⟩ := exists_eq_mul_of_R_subset hs.1
  obtain ⟨Y, hY⟩ := exists_eq_mul_of_R_subset hs.2
  have hYB : A = Yᴴ * B := by
    rw [← Matrix.conjTranspose_conjTranspose A, hY, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hX : IsGDrazinInv A (Z * A * Z) := by
    refine ⟨?_, ?_, ?_⟩
    · calc A * (Z * A * Z) * A = A * Z * A * (Z * A) := by simp only [Matrix.mul_assoc]
        _ = A * (Z * A) := by rw [hAZA]
        _ = A * Z * A := by rw [Matrix.mul_assoc]
        _ = A := hAZA
    · calc Z * A * Z * A ^ (ind A + 1) = Z * A * (Z * A ^ (ind A + 1)) := by
            simp only [Matrix.mul_assoc]
        _ = Z * (A * A ^ ind A) := by rw [hZA, Matrix.mul_assoc]
        _ = Z * A ^ (ind A + 1) := by rw [← pow_succ']
        _ = A ^ ind A := hZA
    · calc A ^ (ind A + 1) * (Z * A * Z) = A ^ (ind A + 1) * Z * A * Z := by
            simp only [Matrix.mul_assoc]
        _ = A ^ ind A * A * Z := by rw [hAZ]
        _ = A ^ (ind A + 1) * Z := by rw [← pow_succ]
        _ = A ^ ind A := hAZ
  refine ⟨Z * A * Z, hX, ?_, ?_⟩
  · calc Z * A * Z * A = Z * (A * Z * A) := by simp only [Matrix.mul_assoc]
      _ = Z * A := by rw [hAZA]
      _ = Z * (Yᴴ * B) := by rw [← hYB]
      _ = Z * (Yᴴ * (B * Z * B)) := by rw [hBZB]
      _ = Z * (Yᴴ * B) * Z * B := by simp only [Matrix.mul_assoc]
      _ = Z * A * Z * B := by rw [← hYB]
  · calc A * (Z * A * Z) = A * Z * A * Z := by simp only [Matrix.mul_assoc]
      _ = A * Z := by rw [hAZA]
      _ = B * W * Z := by rw [← hW]
      _ = B * Z * B * W * Z := by rw [hBZB]
      _ = B * (Z * (B * W) * Z) := by simp only [Matrix.mul_assoc]
      _ = B * (Z * A * Z) := by rw [← hW]

/-- Theorem 2.4, (ii) ⇒ (i), with Definition 1.1 as stated (two inverses). -/
theorem gdLe_of_GD_subset_of_spacePre {A B : Matrix (Fin n) (Fin n) ℂ} (hne : (GD B).Nonempty)
    (hsub : GD B ⊆ GD A) (hs : SpacePre A B) : GDLe A B :=
  (gdLe₁_of_GD_subset_of_spacePre hne hsub hs).gdLe

/-! ## A criterion for counterexamples with `ind(A) = 2`, `ind(B) = 1`

The matrices of Example 3.1 have this shape; the hypotheses are finitely many matrix identities. -/

theorem counterexample_of_identities {A B E : Matrix (Fin n) (Fin n) ℂ}
    (hAA : A * A = 0) (hBBB : B * B * B = B) (hBBA : B * B * A = A) (hABA : A * B * A = A)
    (hEB : E * B = 0) (hEA : E * A = 0) (hE : E ≠ 0) (hA : A ≠ 0) (hBE : B * E = 0)
    (hAE : A * E ≠ 0) :
    ind A = 2 ∧ ind B = 1 ∧ B ∈ GD B ∧ GD B ⊆ GD A ∧ ¬ SpacePre A B ∧ ¬ GDLe A B := by
  have hA2 : A ^ 2 = 0 := by rw [pow_two, hAA]
  have hA3 : A ^ 3 = 0 := by rw [pow_succ, hA2, Matrix.zero_mul]
  have hindA : ind A = 2 := by
    apply ind_eq
    · show R (A ^ 2) = R (A ^ 3)
      rw [hA2, hA3]
    · intro j hj
      interval_cases j
      · show R (A ^ 0) ≠ R (A ^ 1)
        rw [pow_zero, pow_one]
        exact R_ne hEA (by rw [Matrix.mul_one]; exact hE)
      · show R (A ^ 1) ≠ R (A ^ 2)
        rw [pow_one, hA2]
        exact R_ne (U := 1) (Matrix.one_mul 0) (by rw [Matrix.one_mul]; exact hA)
  have hindB : ind B = 1 := by
    apply ind_eq
    · show R (B ^ 1) = R (B ^ 2)
      rw [pow_one, pow_two]
      apply Set.Subset.antisymm
      · have h := R_mul_subset (B * B) B
        rwa [hBBB] at h
      · exact R_mul_subset B B
    · intro j hj
      interval_cases j
      show R (B ^ 0) ≠ R (B ^ 1)
      rw [pow_zero, pow_one]
      exact R_ne hEB (by rw [Matrix.mul_one]; exact hE)
  have hns : ¬ SpacePre A B := fun h => not_R_conjTranspose_subset hBE hAE h.2
  refine ⟨hindA, hindB, ?_, ?_, hns, fun h => hns h.spacePre⟩
  · refine ⟨hBBB, ?_, ?_⟩
    · rw [hindB]
      show B * B ^ 2 = B ^ 1
      rw [pow_two, pow_one, ← Matrix.mul_assoc, hBBB]
    · rw [hindB]
      show B ^ 2 * B = B ^ 1
      rw [pow_two, pow_one, hBBB]
  · intro X hX
    have h : X * B ^ (ind B + 1) = B ^ ind B := hX.2.1
    rw [hindB] at h
    have h2 : X * B ^ 2 = B ^ 1 := h
    rw [pow_two, pow_one] at h2
    refine ⟨?_, ?_, ?_⟩
    · calc A * X * A = A * X * (B * B * A) := by rw [hBBA]
        _ = A * (X * (B * B)) * A := by simp only [Matrix.mul_assoc]
        _ = A * B * A := by rw [h2]
        _ = A := hABA
    · rw [hindA]
      show X * A ^ 3 = A ^ 2
      rw [hA3, hA2, Matrix.mul_zero]
    · rw [hindA]
      show A ^ 3 * X = A ^ 2
      rw [hA3, hA2, Matrix.zero_mul]

/-! ## Example 3.1 (`n = 3`, pp. 64–65) -/

/-- The matrix `A` of Example 3.1. -/
def A₃ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 0, 0, 0; 0, 0, 0]

/-- The matrix `B` of Example 3.1. -/
def B₃ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- An auxiliary matrix unit (not from the paper), used as a witness. -/
def E₃ : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

theorem A₃_mul_A₃ : A₃ * A₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B₃_mul_B₃_mul_B₃ : B₃ * B₃ * B₃ = B₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B₃_mul_B₃_mul_A₃ : B₃ * B₃ * A₃ = A₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₃, B₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem A₃_mul_B₃_mul_A₃ : A₃ * B₃ * A₃ = A₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₃, B₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem E₃_mul_B₃ : E₃ * B₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₃, E₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem E₃_mul_A₃ : E₃ * A₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₃, E₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B₃_mul_E₃ : B₃ * E₃ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₃, E₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem A₃_mul_E₃ : A₃ * E₃ = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₃, E₃, Matrix.mul_apply, Fin.sum_univ_succ]

theorem E₃_ne_zero : E₃ ≠ 0 :=
  ne_of_entry 2 2 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

theorem A₃_ne_zero : A₃ ≠ 0 :=
  ne_of_entry 0 1 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

theorem A₃_mul_E₃_ne_zero : A₃ * E₃ ≠ 0 := by
  rw [A₃_mul_E₃]
  exact ne_of_entry 0 2 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

/-- **Example 3.1.** `ind(A) = 2`, `ind(B) = 1`, `B` is a G-Drazin inverse of itself (so `B{GD}` is
not empty), `B{GD} ⊆ A{GD}`, `A ⋠s B` and `A ≰GD B`. -/
theorem example31 :
    ind A₃ = 2 ∧ ind B₃ = 1 ∧ B₃ ∈ GD B₃ ∧ GD B₃ ⊆ GD A₃ ∧ ¬ SpacePre A₃ B₃ ∧ ¬ GDLe A₃ B₃ :=
  counterexample_of_identities A₃_mul_A₃ B₃_mul_B₃_mul_B₃ B₃_mul_B₃_mul_A₃ A₃_mul_B₃_mul_A₃
    E₃_mul_B₃ E₃_mul_A₃ E₃_ne_zero A₃_ne_zero B₃_mul_E₃ A₃_mul_E₃_ne_zero

/-! ## Example 2.6 (`n = 4`, pp. 60–61) -/

/-- The matrix `A` of Example 2.6. -/
def A₄ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The matrix `B` of Example 2.6. -/
def B₄ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- The {1}-inverse `B⁻` of `B` printed in Example 2.6 (`N⁻` with `a = b = c = 0`). -/
def Bm₄ : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- `B₄ ^ 2 = diag(Σ², 0)` (auxiliary). -/
def P₄ : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 0, 0; 1, 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `B₄ ^ 3 = diag(Σ³, 0)` (auxiliary). -/
def Q₄ : Matrix (Fin 4) (Fin 4) ℂ := !![1, 2, 0, 0; 2, 3, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `diag(Σ⁻¹, 0)` (auxiliary). -/
def G₄ : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `diag(Σ⁻³, 0) A₄`, so that `Q₄ K₄ = A₄` (auxiliary). -/
def K₄ : Matrix (Fin 4) (Fin 4) ℂ := !![0, -3, -3, 0; 0, 2, 2, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Auxiliary matrix units, used as witnesses. -/
def E₄ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def F₄ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]

theorem A₄_mul_A₄ : A₄ * A₄ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B₄_mul_B₄ : B₄ * B₄ = P₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₄, P₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem P₄_mul_B₄ : P₄ * B₄ = Q₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₄, P₄, Q₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Q₄_mul_G₄ : Q₄ * G₄ = P₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [G₄, P₄, Q₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Q₄_mul_K₄ : Q₄ * K₄ = A₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₄, K₄, Q₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem A₄_mul_P₄_mul_K₄ : A₄ * P₄ * K₄ = A₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₄, K₄, P₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B₄_mul_Bm₄_mul_B₄ : B₄ * Bm₄ * B₄ = B₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₄, Bm₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Bm₄_mul_Q₄ : Bm₄ * Q₄ = P₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Bm₄, P₄, Q₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Q₄_mul_Bm₄ : Q₄ * Bm₄ = P₄ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Bm₄, P₄, Q₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem E₄_mul_B₄ : E₄ * B₄ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₄, E₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem E₄_mul_A₄ : E₄ * A₄ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₄, E₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem F₄_mul_P₄ : F₄ * P₄ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [F₄, P₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B₄_mul_F₄ : B₄ * F₄ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₄, F₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem F₄_mul_B₄ : F₄ * B₄ = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B₄, F₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem A₄_mul_F₄ : A₄ * F₄ = !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₄, F₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem A₄_mul_Bm₄_mul_B₄ :
    A₄ * Bm₄ * B₄ = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A₄, B₄, Bm₄, Matrix.mul_apply, Fin.sum_univ_succ]

theorem E₄_ne_zero : E₄ ≠ 0 :=
  ne_of_entry 3 3 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

theorem A₄_ne_zero : A₄ ≠ 0 :=
  ne_of_entry 0 1 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

theorem F₄_mul_B₄_ne_zero : F₄ * B₄ ≠ 0 := by
  rw [F₄_mul_B₄]
  exact ne_of_entry 2 3 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

theorem A₄_mul_F₄_ne_zero : A₄ * F₄ ≠ 0 := by
  rw [A₄_mul_F₄]
  exact ne_of_entry 0 2 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

/-- The paper's own witness for `A ⋠s B` in Example 2.6: `A(I − B⁻B) ≠ 0`. -/
theorem A₄_mul_one_sub_ne_zero : A₄ * (1 - Bm₄ * B₄) ≠ 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_ne_zero, A₄_mul_Bm₄_mul_B₄]
  exact ne_of_entry 0 2 (by show (1 : ℂ) ≠ 0; exact one_ne_zero)

theorem B₄_sq : B₄ ^ 2 = P₄ := by
  rw [pow_two, B₄_mul_B₄]

theorem B₄_pow_three : B₄ ^ 3 = Q₄ := by
  rw [pow_succ, B₄_sq, P₄_mul_B₄]

theorem A₄_sq : A₄ ^ 2 = 0 := by
  rw [pow_two, A₄_mul_A₄]

theorem A₄_pow_three : A₄ ^ 3 = 0 := by
  rw [pow_succ, A₄_sq, Matrix.zero_mul]

theorem ind_A₄ : ind A₄ = 2 := by
  apply ind_eq
  · show R (A₄ ^ 2) = R (A₄ ^ 3)
    rw [A₄_sq, A₄_pow_three]
  · intro j hj
    interval_cases j
    · show R (A₄ ^ 0) ≠ R (A₄ ^ 1)
      rw [pow_zero, pow_one]
      exact R_ne E₄_mul_A₄ (by rw [Matrix.mul_one]; exact E₄_ne_zero)
    · show R (A₄ ^ 1) ≠ R (A₄ ^ 2)
      rw [pow_one, A₄_sq]
      exact R_ne (U := 1) (Matrix.one_mul 0) (by rw [Matrix.one_mul]; exact A₄_ne_zero)

theorem ind_B₄ : ind B₄ = 2 := by
  apply ind_eq
  · show R (B₄ ^ 2) = R (B₄ ^ 3)
    rw [B₄_sq, B₄_pow_three]
    apply Set.Subset.antisymm
    · have h := R_mul_subset Q₄ G₄
      rwa [Q₄_mul_G₄] at h
    · have h := R_mul_subset P₄ B₄
      rwa [P₄_mul_B₄] at h
  · intro j hj
    interval_cases j
    · show R (B₄ ^ 0) ≠ R (B₄ ^ 1)
      rw [pow_zero, pow_one]
      exact R_ne E₄_mul_B₄ (by rw [Matrix.mul_one]; exact E₄_ne_zero)
    · show R (B₄ ^ 1) ≠ R (B₄ ^ 2)
      rw [pow_one, B₄_sq]
      exact R_ne F₄_mul_P₄ F₄_mul_B₄_ne_zero

theorem GD_B₄_subset : GD B₄ ⊆ GD A₄ := by
  intro X hX
  have h : X * B₄ ^ (ind B₄ + 1) = B₄ ^ ind B₄ := hX.2.1
  rw [ind_B₄] at h
  have h3 : X * B₄ ^ 3 = B₄ ^ 2 := h
  rw [B₄_pow_three, B₄_sq] at h3
  refine ⟨?_, ?_, ?_⟩
  · calc A₄ * X * A₄ = A₄ * X * (Q₄ * K₄) := by rw [Q₄_mul_K₄]
      _ = A₄ * (X * Q₄) * K₄ := by simp only [Matrix.mul_assoc]
      _ = A₄ * P₄ * K₄ := by rw [h3]
      _ = A₄ := A₄_mul_P₄_mul_K₄
  · rw [ind_A₄]
    show X * A₄ ^ 3 = A₄ ^ 2
    rw [A₄_pow_three, A₄_sq, Matrix.mul_zero]
  · rw [ind_A₄]
    show A₄ ^ 3 * X = A₄ ^ 2
    rw [A₄_pow_three, A₄_sq, Matrix.zero_mul]

theorem Bm₄_mem_GD : Bm₄ ∈ GD B₄ := by
  refine ⟨B₄_mul_Bm₄_mul_B₄, ?_, ?_⟩
  · rw [ind_B₄]
    show Bm₄ * B₄ ^ 3 = B₄ ^ 2
    rw [B₄_pow_three, B₄_sq, Bm₄_mul_Q₄]
  · rw [ind_B₄]
    show B₄ ^ 3 * Bm₄ = B₄ ^ 2
    rw [B₄_pow_three, B₄_sq, Q₄_mul_Bm₄]

/-- **Example 2.6.** `ind(A) = ind(B) = 2`, the paper's `B⁻` lies in `B{GD}` (so `B{GD}` is not
empty), `B{GD} ⊆ A{GD}`, `A ⋠s B` and `A ≰GD B`. -/
theorem example26 :
    ind A₄ = 2 ∧ ind B₄ = 2 ∧ Bm₄ ∈ GD B₄ ∧ GD B₄ ⊆ GD A₄ ∧ ¬ SpacePre A₄ B₄ ∧
      ¬ GDLe A₄ B₄ := by
  have hns : ¬ SpacePre A₄ B₄ := fun h =>
    not_R_conjTranspose_subset B₄_mul_F₄ A₄_mul_F₄_ne_zero h.2
  exact ⟨ind_A₄, ind_B₄, Bm₄_mem_GD, GD_B₄_subset, hns, fun h => hns h.spacePre⟩

/-! ## Every size `n ≥ 3` (Section 3, the Algorithm with `t = 2`, `d = 1`)

For `n = 3 + m`, the Algorithm of Section 3 with `t = 2` and `d = 1` outputs `A₃` and `B₃` padded
with zeros: `A` has first row `(0, 1, 1, 0, …, 0)` and `B` has first two rows `(0, 1, 0, …, 0)` and
`(1, 0, 0, …, 0)`, all other entries zero. -/

/-- `M` placed in the top-left corner of the `(3 + m) × (3 + m)` zero matrix. -/
def pad (m : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin (3 + m)) (Fin (3 + m)) ℂ :=
  Matrix.of fun i j =>
    Fin.addCases (motive := fun _ => ℂ)
      (fun a => Fin.addCases (motive := fun _ => ℂ) (fun b => M a b) (fun _ => 0) j)
      (fun _ => 0) i

theorem pad_ll (m : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (a b : Fin 3) :
    pad m M (Fin.castAdd m a) (Fin.castAdd m b) = M a b := by
  simp only [pad, Matrix.of_apply, Fin.addCases_left]

theorem pad_lr (m : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) (b : Fin m) :
    pad m M (Fin.castAdd m a) (Fin.natAdd 3 b) = 0 := by
  simp only [pad, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]

theorem pad_r (m : ℕ) (M : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin m) (j : Fin (3 + m)) :
    pad m M (Fin.natAdd 3 a) j = 0 := by
  simp only [pad, Matrix.of_apply, Fin.addCases_right]

theorem pad_mul (m : ℕ) (M N : Matrix (Fin 3) (Fin 3) ℂ) :
    pad m M * pad m N = pad m (M * N) := by
  ext i j
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      rw [Matrix.mul_apply, Fin.sum_univ_add, pad_ll, Matrix.mul_apply]
      simp only [pad_ll, pad_r, mul_zero, Finset.sum_const_zero, add_zero]
    | right b =>
      rw [Matrix.mul_apply, Fin.sum_univ_add, pad_lr]
      simp only [pad_lr, pad_r, mul_zero, Finset.sum_const_zero, add_zero]
  | right a =>
    rw [Matrix.mul_apply, Fin.sum_univ_add, pad_r]
    simp only [pad_r, zero_mul, Finset.sum_const_zero, add_zero]

theorem pad_zero (m : ℕ) : pad m 0 = 0 := by
  ext i j
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b => rw [pad_ll]; rfl
    | right b => rw [pad_lr]; rfl
  | right a => rw [pad_r]; rfl

theorem pad_ne_zero {m : ℕ} {M : Matrix (Fin 3) (Fin 3) ℂ} (h : M ≠ 0) : pad m M ≠ 0 := by
  intro hp
  apply h
  ext a b
  have hab := congrFun (congrFun hp (Fin.castAdd m a)) (Fin.castAdd m b)
  rw [pad_ll] at hab
  exact hab

/-- The Algorithm's output for `n = 3 + m`, `t = 2`, `d = 1`: `ind(A) = 2`, `ind(B) = 1`,
`B ∈ B{GD}`, `B{GD} ⊆ A{GD}`, `A ⋠s B` and `A ≰GD B`. For `m = 0` these are the matrices of
Example 3.1. -/
theorem algorithm_t2_d1 (m : ℕ) :
    ind (pad m A₃) = 2 ∧ ind (pad m B₃) = 1 ∧ pad m B₃ ∈ GD (pad m B₃) ∧
      GD (pad m B₃) ⊆ GD (pad m A₃) ∧ ¬ SpacePre (pad m A₃) (pad m B₃) ∧
      ¬ GDLe (pad m A₃) (pad m B₃) := by
  apply counterexample_of_identities (E := pad m E₃)
  · rw [pad_mul, A₃_mul_A₃, pad_zero]
  · rw [pad_mul, pad_mul, B₃_mul_B₃_mul_B₃]
  · rw [pad_mul, pad_mul, B₃_mul_B₃_mul_A₃]
  · rw [pad_mul, pad_mul, A₃_mul_B₃_mul_A₃]
  · rw [pad_mul, E₃_mul_B₃, pad_zero]
  · rw [pad_mul, E₃_mul_A₃, pad_zero]
  · exact pad_ne_zero E₃_ne_zero
  · exact pad_ne_zero A₃_ne_zero
  · rw [pad_mul, B₃_mul_E₃, pad_zero]
  · rw [pad_mul]
    exact pad_ne_zero A₃_mul_E₃_ne_zero

/-! ## The answer -/

/-- **The open problem has a negative answer.** It is false that `B{GD} ⊆ A{GD}` implies
`A ≤GD B` for all complex square matrices `A`, `B`. -/
theorem converse_false :
    ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), GD B ⊆ GD A → GDLe A B :=
  fun h => example31.2.2.2.2.2 (h 3 A₃ B₃ example31.2.2.2.1)

/-- The same with the single-inverse form of Definition 1.1. -/
theorem converse_false₁ :
    ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), GD B ⊆ GD A → GDLe₁ A B :=
  fun h => example31.2.2.2.2.2 (h 3 A₃ B₃ example31.2.2.2.1).gdLe

/-- Counterexamples of sizes 3 (Example 3.1) and 4 (Example 2.6), with `B{GD}` not empty. -/
theorem counterexamples :
    (∃ A B : Matrix (Fin 3) (Fin 3) ℂ, (GD B).Nonempty ∧ GD B ⊆ GD A ∧ ¬ GDLe A B) ∧
      (∃ A B : Matrix (Fin 4) (Fin 4) ℂ, (GD B).Nonempty ∧ GD B ⊆ GD A ∧ ¬ GDLe A B) :=
  ⟨⟨A₃, B₃, ⟨B₃, example31.2.2.1⟩, example31.2.2.2.1, example31.2.2.2.2.2⟩,
    ⟨A₄, B₄, ⟨Bm₄, example26.2.2.1⟩, example26.2.2.2.1, example26.2.2.2.2.2⟩⟩

/-- Section 3: for every size `n ≥ 3` there are `A, B ∈ ℂ^{n×n}` with `B{GD}` not empty,
`B{GD} ⊆ A{GD}` and `A ≰GD B`. -/
theorem counterexample_every_size (n : ℕ) (hn : 3 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, (GD B).Nonempty ∧ GD B ⊆ GD A ∧ ¬ GDLe A B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := algorithm_t2_d1 m
  exact ⟨pad m A₃, pad m B₃, ⟨pad m B₃, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2.2⟩

end FORM20265

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open AddMonoidAlgebra
open scoped BigOperators

namespace LaurentImage

abbrev B := Matrix (Fin 2) (Fin 2) ℚ
abbrev A := AddMonoidAlgebra B ℤ

noncomputable def weight (c : ℤ → ℚ) : A →ₗ[ℚ] A :=
  (Finsupp.lsum ℚ (fun j => c j • (AddMonoidAlgebra.lsingle j : B →ₗ[ℚ] A))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma weight_coeff (c : ℤ → ℚ) (f : A) (k : ℤ) :
    (weight c f).coeff k = c k • f.coeff k := by
  change (f.coeff.sum fun j v => c j • (AddMonoidAlgebra.single j v : A)).coeff k = _
  rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]

  rw [Finsupp.sum_eq_single k]
  · simp only [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  · intro j _ hj
    simp only [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero]
  · intro _
    simp only [AddMonoidAlgebra.single_zero, smul_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]

lemma weight_single (c : ℤ → ℚ) (j : ℤ) (v : B) :
    weight c (AddMonoidAlgebra.single j v : A) = AddMonoidAlgebra.single j (c j • v) := by
  ext k
  rw [weight_coeff]
  by_cases h : k = j

  · subst k; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h, smul_zero]

def IsLocallyFinite (T : A →ₗ[ℚ] A) : Prop :=
  ∀ f, ∃ W : Submodule ℚ A, W.FG ∧ ∀ n : ℕ, (T : A → A)^[n] f ∈ W

lemma weight_locallyFinite (c : ℤ → ℚ) : IsLocallyFinite (weight c) := by
  classical
  intro f
  let S : Set A := ((↑f.coeff.support : Set ℤ).image
     (fun j => AddMonoidAlgebra.single j (f.coeff j)))
  refine ⟨Submodule.span ℚ S, Submodule.fg_span ((Finset.finite_toSet _).image _), ?_⟩
  intro n
  have hiter : ((weight c : A → A)^[n]) f = weight (fun j => c j ^ n) f := by
    induction n with
    | zero => ext k; simp [weight_coeff]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext k
      simp only [weight_coeff, pow_succ, smul_smul]
      rw [mul_comm (c k)]
  rw [hiter]
  change (f.coeff.sum fun j v => (c j ^ n) • (AddMonoidAlgebra.single j v : A)) ∈ _
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨j, hj, rfl⟩

lemma weight_range (c : ℤ → ℚ) (h0 : c 0 = 0) (h1 : ∀ j, j ≠ 0 → c j ≠ 0) :
    Set.range (weight c) = {f | f.coeff 0 = 0} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    simp [weight_coeff, h0]
  · intro hf
    change f.coeff 0 = 0 at hf
    refine ⟨weight (fun j => (c j)⁻¹) f, ?_⟩
    ext j
    simp only [weight_coeff, smul_smul]
    by_cases hj : j = 0
    · subst j; simp [hf]
    · rw [mul_inv_cancel₀ (h1 _ hj), one_smul]

/-- Noncommutative derivation: the unbundled Leibniz identity used by Zhao. -/
lemma euler_leibniz (f g : A) :
    weight (fun j => j) (f * g) =
      weight (fun j => j) f * g + f * weight (fun j => j) g := by
  let D := weight (fun j : ℤ => (j : ℚ))
  change D (f * g) = D f * g + f * D g
  rw [← f.sum_coeff_single, ← g.sum_coeff_single]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum, D,
    AddMonoidAlgebra.single_mul_single, weight_single, Int.cast_add, add_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  simp [← Finset.sum_add_distrib]

def e00 : B := !![1,0;0,0]
def e01 : B := !![0,1;0,0]
def e11 : B := !![0,0;0,1]

lemma e00_add_e11 : e00 + e11 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [e00, e11, Matrix.one_apply]

lemma e01_ne_zero : e01 ≠ 0 := by
  intro h
  have hv := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
  norm_num [e01] at hv

@[simp] lemma e00_sq : e00 * e00 = e00 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00]
@[simp] lemma e11_sq : e11 * e11 = e11 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11]
@[simp] lemma e00_e11 : e00 * e11 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11]
@[simp] lemma e11_e00 : e11 * e00 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11]
@[simp] lemma e01_e00 : e01 * e00 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01]
@[simp] lemma e11_e01 : e11 * e01 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e11, e01]
@[simp] lemma e01_sq : e01 * e01 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e01]
@[simp] lemma e00_e01 : e00 * e01 = e01 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e01]
@[simp] lemma e01_e11 : e01 * e11 = e01 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e11]

noncomputable def F : A :=
  AddMonoidAlgebra.single 2 e00 + AddMonoidAlgebra.single (-2) e11 +
    AddMonoidAlgebra.single 1 e01

noncomputable def G : A := AddMonoidAlgebra.single (-1) (1 : B)

lemma F_pow (n : ℕ) : F ^ n =
    AddMonoidAlgebra.single (2 * (n : ℤ)) e00 +
    AddMonoidAlgebra.single (-2 * (n : ℤ)) e11 +
    ∑ j ∈ Finset.range n,
      AddMonoidAlgebra.single (4 * (j : ℤ) - 2 * (n : ℤ) + 3) e01 := by
  induction n with
  | zero =>

    simp only [pow_zero, Nat.cast_zero, mul_zero, Finset.range_zero, Finset.sum_empty, add_zero,
      ← AddMonoidAlgebra.single_add, e00_add_e11, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_range_succ]
    simp only [F, add_mul, mul_add, Finset.sum_mul, AddMonoidAlgebra.single_mul_single,
      e00_sq, e11_sq, e00_e11, e11_e00, e01_e00, e11_e01, e01_sq, e00_e01, e01_e11,
      AddMonoidAlgebra.single_zero, Finset.sum_const_zero, add_zero, zero_add,
      Nat.cast_succ]
    simp only [mul_one]
    have h3' (j : ℕ) : 4 * (j : ℤ) - 2 * (n : ℤ) + 3 + -2 =
        4 * (j : ℤ) - (2 * (n : ℤ) + 2) + 3 := by ring
    have h4' : 2 * (n : ℤ) + 1 = 4 * (n : ℤ) - (2 * (n : ℤ) + 2) + 3 := by ring
    simp only [h3', h4']
    ac_rfl

lemma pow_coeff_zero (n : ℕ) (hn : 0 < n) : (F ^ n).coeff 0 = 0 := by
  rw [F_pow]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  have h1 : (0 : ℤ) ≠ 2 * (n : ℤ) := by omega
  have h2 : (0 : ℤ) ≠ -2 * (n : ℤ) := by omega

  rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, zero_add, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  exact Finsupp.single_eq_of_ne (by omega)

lemma odd_coeff_one (m : ℕ) : (F ^ (2 * m + 1)).coeff 1 = e01 := by
  rw [F_pow]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), zero_add, zero_add]
  rw [Finset.sum_eq_single m]
  · rw [show 4 * (m : ℤ) - 2 * ((2 * m + 1 : ℕ) : ℤ) + 3 = 1 by omega]

    exact Finsupp.single_eq_same
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (by omega)
  · intro h
    exfalso
    exact h (Finset.mem_range.mpr (by omega))

def IsMathieu (M : Set A) : Prop :=
  ∀ f, (∀ n : ℕ, 0 < n → f ^ n ∈ M) →
    ∀ a b, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a * f ^ n * b ∈ M

theorem matrix_laurent_constant_term :
    ¬ IsMathieu {f : A | f.coeff 0 = 0} := by
  intro h
  obtain ⟨N, hN⟩ := h F pow_coeff_zero G 1
  have he := hN (2 * N + 1) (by omega)
  change (G * F ^ (2 * N + 1) * 1).coeff 0 = 0 at he
  rw [mul_one] at he

  rw [G, AddMonoidAlgebra.coeff_single_mul_apply] at he
  norm_num only [neg_neg, zero_add, one_mul] at he
  rw [odd_coeff_one] at he
  exact e01_ne_zero he

theorem ordinary_lfed_disproof :
    ∃ D : A →ₗ[ℚ] A,
      (∀ f g, D (f * g) = D f * g + f * D g) ∧
      IsLocallyFinite D ∧ ¬ IsMathieu (Set.range D) := by
  refine ⟨weight (fun j => j), euler_leibniz, weight_locallyFinite _, ?_⟩

  rw [weight_range _ (by simp) (by intro j h; exact_mod_cast h)]
  exact matrix_laurent_constant_term


noncomputable def dilate : A →ₐ[ℚ] A where
  toFun := weight (fun j => (2 : ℚ) ^ j)
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [AddMonoidAlgebra.one_def, weight_single, zpow_zero, one_smul]
  map_mul' f g := by
    let P := weight (fun j : ℤ => (2 : ℚ) ^ j)
    change P (f * g) = P f * P g
    rw [← f.sum_coeff_single, ← g.sum_coeff_single]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum, P,
      AddMonoidAlgebra.single_mul_single, weight_single, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      smul_mul_smul_comm]
  commutes' q := by
    change weight (fun j => (2 : ℚ) ^ j)
      (AddMonoidAlgebra.single (0 : ℤ) (algebraMap ℚ B q)) =
        AddMonoidAlgebra.single 0 (algebraMap ℚ B q)
    rw [weight_single, zpow_zero, one_smul]

lemma dilation_difference :
    LinearMap.id - dilate.toLinearMap = weight (fun j => 1 - (2 : ℚ) ^ j) := by
  apply LinearMap.ext
  intro f
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  change (f - weight (fun j => (2 : ℚ) ^ j) f).coeff k = _
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, weight_coeff, sub_smul, one_smul]

theorem epsilon_lfed_disproof :
    ∃ φ : A →ₐ[ℚ] A,
      IsLocallyFinite (LinearMap.id - φ.toLinearMap) ∧
      ¬ IsMathieu (Set.range ((LinearMap.id : A →ₗ[ℚ] A) - φ.toLinearMap)) := by
  refine ⟨dilate, ?_⟩
  rw [dilation_difference]
  refine ⟨weight_locallyFinite _, ?_⟩
  rw [weight_range _ (by simp)]
  · exact matrix_laurent_constant_term
  · intro j hj h
    apply hj
    exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2)
      (by norm_num : (2 : ℚ) ≠ 1)).mp (by linarith)

end LaurentImage

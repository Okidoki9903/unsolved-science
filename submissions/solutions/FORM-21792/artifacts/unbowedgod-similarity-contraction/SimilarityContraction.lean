import Mathlib

/-!
# Eigenvalues of a square matrix and singular values of the matrices similar to it (FORM-21792)

The source (Liu and Zhang, doi:10.1007/s12555-011-0626-0) announces in its abstract that it solves the titled
question "totally"; the underlying fact is classical (Stein, Rota, Horn-Johnson Lemma 5.6.10). This file proves it
without Jordan forms, through a finite Lyapunov sum, and proves that the two natural readings of
the title ("all singular values `< 1`" versus "`≤ 1`") have opposite answers. None of this is claimed as new.

`‖·‖` is the operator norm for the Euclidean norm, that is the largest singular value.

* `contraction_of_pow`: over `ℝ` or `ℂ`, if some power of `A` has norm `< 1`, then `A` is similar (over the same
  field) to a matrix with all singular values `< 1`.
* `stable_iff`: `ρ(A) < 1` iff some matrix similar to `A` has largest singular value `< 1`.
* `stable_iff_real`: the same for real `A` with a real similarity.
* `spectralRadius_eq_iInf`: `ρ(A)` is the infimum of the largest singular values over the similarity class.
* `jordan_not_le_one`: for `J = [[1,1],[0,1]]` all eigenvalues have modulus `1`, yet no similar matrix has largest
  singular value `≤ 1`; the closed version of the statement is false, and the infimum is not attained.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace
open Matrix Finset

set_option linter.unusedSectionVars false

namespace SimilarityContraction

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- The finite Lyapunov sum `∑_{j<N} (Aʲ)ᴴ Aʲ`. -/
noncomputable def lyap (A : Matrix n n 𝕜) (N : ℕ) : Matrix n n 𝕜 := ∑ j ∈ range N, (A ^ j)ᴴ * A ^ j

/-- A square root of the Lyapunov sum is invertible. -/
lemma exists_root (A : Matrix n n 𝕜) {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : (Matrix n n 𝕜)ˣ, (P : Matrix n n 𝕜)ᴴ * (P : Matrix n n 𝕜) = lyap A N := by
  have hpos : (lyap A N).PosDef := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    unfold lyap
    rw [add_comm, sum_range_succ']
    simp only [pow_zero, conjTranspose_one, mul_one]
    exact Matrix.PosDef.posSemidef_add
      (Matrix.posSemidef_sum _ fun j _ => posSemidef_conjTranspose_mul_self _) Matrix.PosDef.one
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos.posSemidef.nonneg
  have hu : IsUnit C := by
    have h1 : IsUnit (Cᴴ * C) := by rw [← star_eq_conjTranspose, ← hC]; exact hpos.isUnit
    rw [Matrix.isUnit_iff_isUnit_det] at h1 ⊢
    rw [det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  exact ⟨hu.unit, by rw [IsUnit.unit_spec, ← star_eq_conjTranspose, ← hC]⟩

local notation "T[" A "]" => toEuclideanCLM (n := n) (𝕜 := 𝕜) A

lemma norm_sq_root (A : Matrix n n 𝕜) (N : ℕ) (P : Matrix n n 𝕜) (hP : Pᴴ * P = lyap A N)
    (x : EuclideanSpace 𝕜 n) : ‖T[P] x‖ ^ 2 = ∑ j ∈ range N, ‖T[A ^ j] x‖ ^ 2 := by
  have key : ∀ M : Matrix n n 𝕜, ‖T[M] x‖ ^ 2 = RCLike.re ⟪x, T[Mᴴ * M] x⟫_𝕜 := by
    intro M
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, map_mul, ← star_eq_conjTranspose, map_star]
    rfl
  rw [key, hP, lyap, map_sum, _root_.sum_apply, inner_sum, map_sum]
  exact sum_congr rfl fun j _ => (key _).symm

/-- **Core step.** If some power of `A` is a strict contraction, then so is some matrix similar to `A`. -/
theorem contraction_of_pow (A : Matrix n n 𝕜) {N : ℕ} (hN : 1 ≤ N) (hA : ‖A ^ N‖ < 1) :
    ∃ P : (Matrix n n 𝕜)ˣ, ‖(P : Matrix n n 𝕜) * A * (P⁻¹ : (Matrix n n 𝕜)ˣ)‖ < 1 := by
  obtain ⟨P, hP⟩ := exists_root A hN
  refine ⟨P, ?_⟩
  set q := ‖A ^ N‖ with hq
  have hq0 : 0 ≤ q := norm_nonneg _
  set K := ‖(P : Matrix n n 𝕜)‖ ^ 2 + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith [sq_nonneg ‖(P : Matrix n n 𝕜)‖]
  have hq1 : 0 < 1 - q ^ 2 := by nlinarith
  have hr0 : 0 ≤ 1 - (1 - q ^ 2) / K := by
    rw [sub_nonneg, div_le_one (by linarith)]; nlinarith [sq_nonneg q]
  have hr1 : 1 - (1 - q ^ 2) / K < 1 := by
    have : 0 < (1 - q ^ 2) / K := div_pos hq1 (by linarith)
    linarith
  have hbound : ‖(P : Matrix n n 𝕜) * A * (P⁻¹ : (Matrix n n 𝕜)ˣ)‖ ≤ Real.sqrt (1 - (1 - q ^ 2) / K) := by
    rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    set x := T[((P⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)] y with hx
    have hy : T[(P : Matrix n n 𝕜)] x = y := by
      have e : T[(P : Matrix n n 𝕜)] (T[((P⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)] y)
          = T[(P : Matrix n n 𝕜) * ((P⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜)] y := by rw [map_mul]; rfl
      rw [hx, e, Units.mul_inv, map_one]; rfl
    have hBy : T[(P : Matrix n n 𝕜) * A * (P⁻¹ : (Matrix n n 𝕜)ˣ)] y = T[(P : Matrix n n 𝕜)] (T[A] x) := by
      rw [map_mul, map_mul]; rfl
    have h1 := norm_sq_root A N P hP (T[A] x)
    have h2 := norm_sq_root A N P hP x
    have hshift : ∑ j ∈ range N, ‖T[A ^ j] (T[A] x)‖ ^ 2 = ∑ j ∈ range N, ‖T[A ^ (j + 1)] x‖ ^ 2 := by
      refine sum_congr rfl fun j _ => ?_
      have e : T[A ^ (j + 1)] x = T[A ^ j] (T[A] x) := by rw [pow_succ A j, map_mul]; rfl
      rw [e]
    have htel : ∑ j ∈ range N, ‖T[A ^ (j + 1)] x‖ ^ 2 + ‖x‖ ^ 2
        = ∑ j ∈ range N, ‖T[A ^ j] x‖ ^ 2 + ‖T[A ^ N] x‖ ^ 2 := by
      rw [← sum_range_succ (fun j => ‖T[A ^ j] x‖ ^ 2) N, sum_range_succ' (fun j => ‖T[A ^ j] x‖ ^ 2) N]
      congr 2
      simp
    have hN' : ‖T[A ^ N] x‖ ≤ q * ‖x‖ := (T[A ^ N]).le_opNorm x
    have hN2 : ‖T[A ^ N] x‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hN' 2
    have hyx : ‖y‖ ≤ ‖(P : Matrix n n 𝕜)‖ * ‖x‖ := by
      have := (T[(P : Matrix n n 𝕜)]).le_opNorm x
      rw [hy] at this; exact this
    have hy2 : ‖y‖ ^ 2 ≤ K * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hyx 2
      rw [mul_pow] at this
      rw [hK]; nlinarith [sq_nonneg ‖x‖]
    rw [hBy]
    rw [hy] at h2
    have hmain : ‖T[(P : Matrix n n 𝕜)] (T[A] x)‖ ^ 2 ≤ (1 - (1 - q ^ 2) / K) * ‖y‖ ^ 2 := by
      have e1 : ‖T[(P : Matrix n n 𝕜)] (T[A] x)‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 + ‖T[A ^ N] x‖ ^ 2 := by
        rw [h1, hshift, h2]; linarith
      have e2 : (1 - q ^ 2) / K * ‖y‖ ^ 2 ≤ (1 - q ^ 2) * ‖x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hy2 hq1.le]
      rw [e1]; nlinarith
    have := Real.sqrt_le_sqrt hmain
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hr0, Real.sqrt_sq (norm_nonneg _)] at this
  refine lt_of_le_of_lt hbound ?_
  rw [Real.sqrt_lt' one_pos]; simpa using hr1

/-- All singular values are at most the norm, so a norm `< 1` bounds every singular value. -/
theorem singularValues_lt {B : Matrix n n 𝕜} {c : ℝ} (hc : 0 < c) (hB : ‖B‖ < c) (i : ℕ) :
    (toEuclideanLin (𝕜 := 𝕜) B).singularValues i < c := by
  by_cases hi : i < Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  · obtain ⟨v, hv⟩ := (LinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues
      (T := toEuclideanLin (𝕜 := 𝕜) B) hi).exists_hasEigenvector
    set σ := (toEuclideanLin (𝕜 := 𝕜) B).singularValues i with hσ
    have hσ0 : 0 ≤ σ := LinearMap.singularValues_nonneg _ i
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
    have happ := hv.apply_eq_smul
    have e1 : ‖toEuclideanLin (𝕜 := 𝕜) B v‖ ^ 2 = σ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ⟪(LinearMap.adjoint (toEuclideanLin (𝕜 := 𝕜) B) ∘ₗ toEuclideanLin (𝕜 := 𝕜) B) v, v⟫_𝕜
          = ⟪toEuclideanLin (𝕜 := 𝕜) B v, toEuclideanLin (𝕜 := 𝕜) B v⟫_𝕜 := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      rw [happ, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have h2 := congrArg RCLike.re h1
      simp only [map_pow, RCLike.conj_ofReal] at h2
      norm_cast at h2
      exact h2.symm
    have e2 : ‖toEuclideanLin (𝕜 := 𝕜) B v‖ ≤ ‖B‖ * ‖v‖ := B.l2_opNorm_mulVec v
    have e3 : ‖toEuclideanLin (𝕜 := 𝕜) B v‖ = σ * ‖v‖ := by
      rw [← mul_pow] at e1
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp e1
    rw [e3] at e2
    exact lt_of_le_of_lt (le_of_mul_le_mul_right e2 hv0) hB
  · rw [LinearMap.singularValues_of_finrank_le _ (not_lt.mp hi)]; exact hc

/-! ## Complex matrices -/

/-- Gelfand: a spectral radius `< 1` makes some positive power a strict contraction. -/
lemma exists_pow_lt_one (A : Matrix n n ℂ) (h : spectralRadius ℂ A < 1) : ∃ N, 1 ≤ N ∧ ‖A ^ N‖ < 1 := by
  have ht := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A
  have hev := (ht.eventually_lt_const h).and (Filter.eventually_ge_atTop 1)
  obtain ⟨N, hN, hN1⟩ := hev.exists
  refine ⟨N, hN1, ?_⟩
  have hpos : (0 : ℝ) < 1 / N := by positivity
  by_contra hcon
  push Not at hcon
  have : (1 : ENNReal) ≤ (‖A ^ N‖₊ : ENNReal) := by exact_mod_cast hcon
  exact absurd hN (not_lt.mpr (ENNReal.one_le_rpow this hpos))

lemma spectralRadius_conj (A : Matrix n n ℂ) (P : (Matrix n n ℂ)ˣ) :
    spectralRadius ℂ ((P : Matrix n n ℂ) * A * (P⁻¹ : (Matrix n n ℂ)ˣ)) = spectralRadius ℂ A := by
  unfold spectralRadius
  rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, spectrum.units_conjugate]

lemma spectralRadius_le_norm (B : Matrix n n ℂ) : spectralRadius ℂ B ≤ ‖B‖₊ := by
  exact spectralRadius_le_nnNorm B

/-- **Open reading.** `ρ(A) < 1` iff some matrix similar to `A` has all singular values `< 1`. -/
theorem stable_iff (A : Matrix n n ℂ) : spectralRadius ℂ A < 1 ↔
    ∃ P : (Matrix n n ℂ)ˣ, ‖(P : Matrix n n ℂ) * A * (P⁻¹ : (Matrix n n ℂ)ˣ)‖ < 1 := by
  constructor
  · intro h
    obtain ⟨N, hN, hlt⟩ := exists_pow_lt_one A h
    exact contraction_of_pow A hN hlt
  · rintro ⟨P, hP⟩
    rw [← spectralRadius_conj A P]
    refine lt_of_le_of_lt (spectralRadius_le_norm _) ?_
    exact_mod_cast hP

/-- The same statement for an arbitrary level `r > 0`. -/
theorem lt_iff (A : Matrix n n ℂ) {r : NNReal} (hr : 0 < r) : spectralRadius ℂ A < r ↔
    ∃ P : (Matrix n n ℂ)ˣ, ‖(P : Matrix n n ℂ) * A * (P⁻¹ : (Matrix n n ℂ)ˣ)‖ < r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  constructor
  · intro h
    have hne : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr'.ne'
    have ht := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius A
    obtain ⟨N, hN, hN1⟩ := ((ht.eventually_lt_const h).and (Filter.eventually_ge_atTop 1)).exists
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hpow : (‖A ^ N‖₊ : ENNReal) < (r : ENNReal) ^ N := by
      have := ENNReal.rpow_lt_rpow hN hNpos
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hNpos.ne', ENNReal.rpow_one,
        ENNReal.rpow_natCast] at this
      exact this
    have hpow' : ‖A ^ N‖ < (r : ℝ) ^ N := by exact_mod_cast hpow
    have hs : ‖(((r : ℂ))⁻¹ • A) ^ N‖ < 1 := by
      rw [smul_pow, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr'.le, inv_pow,
        inv_mul_lt_iff₀ (by positivity), mul_one]
      exact hpow'
    obtain ⟨P, hP⟩ := contraction_of_pow _ hN1 hs
    refine ⟨P, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr'.le,
      inv_mul_lt_iff₀ hr', mul_one] at hP
    exact hP
  · rintro ⟨P, hP⟩
    rw [← spectralRadius_conj A P]
    refine lt_of_le_of_lt (spectralRadius_le_norm _) ?_
    exact_mod_cast hP

/-- The spectral radius is the infimum of the largest singular values over the similarity class. -/
theorem spectralRadius_eq_iInf (A : Matrix n n ℂ) : spectralRadius ℂ A =
    ⨅ P : (Matrix n n ℂ)ˣ, (‖(P : Matrix n n ℂ) * A * (P⁻¹ : (Matrix n n ℂ)ˣ)‖₊ : ENNReal) := by
  apply le_antisymm
  · refine le_iInf fun P => ?_
    rw [← spectralRadius_conj A P]
    exact spectralRadius_le_norm _
  · refine le_of_forall_gt fun c hc => ?_
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
    have hr0 : 0 < r := by
      have : (0 : ENNReal) < r := lt_of_le_of_lt (by simp) hr1
      exact_mod_cast this
    obtain ⟨P, hP⟩ := (lt_iff A hr0).mp hr1
    refine lt_of_le_of_lt (iInf_le _ P) (lt_trans ?_ hr2)
    exact_mod_cast hP

/-! ## Real matrices -/

lemma norm_le_complexify (A : Matrix n n ℝ) : ‖A‖ ≤ ‖A.map (Complex.ofReal)‖ := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := (A.map Complex.ofReal).l2_opNorm_mulVec (WithLp.toLp 2 fun i => (x i : ℂ))
  have e1 : ‖(WithLp.toLp 2 fun i => (x i : ℂ) : EuclideanSpace ℂ n)‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp
  have e2 : ‖(EuclideanSpace.equiv n ℂ).symm
      (A.map Complex.ofReal *ᵥ (WithLp.toLp 2 fun i => (x i : ℂ) : EuclideanSpace ℂ n))‖
      = ‖toEuclideanCLM (n := n) (𝕜 := ℝ) A x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have : (A.map Complex.ofReal *ᵥ (fun i => (x i : ℂ))) i = ((A *ᵥ (fun i => x i)) i : ℝ) := by
      simp [mulVec, dotProduct]
    change ‖(A.map Complex.ofReal *ᵥ (fun i => (x i : ℂ))) i‖ ^ 2 = ‖(A *ᵥ (fun i => x i)) i‖ ^ 2
    rw [this, Complex.norm_real]
  rw [e1, e2] at h
  exact h

lemma complexify_norm_le (A : Matrix n n ℝ) : ‖A.map (Complex.ofReal)‖ ≤ ‖A‖ := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have hre := A.l2_opNorm_mulVec (WithLp.toLp 2 fun i => (z i).re)
  have him := A.l2_opNorm_mulVec (WithLp.toLp 2 fun i => (z i).im)
  have hsplit : ∀ w : EuclideanSpace ℂ n, ‖w‖ ^ 2
      = ‖(WithLp.toLp 2 fun i => (w i).re : EuclideanSpace ℝ n)‖ ^ 2
        + ‖(WithLp.toLp 2 fun i => (w i).im : EuclideanSpace ℝ n)‖ ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hval : ∀ i, (toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z) i
      = ∑ j, ((A i j : ℝ) : ℂ) * z j := fun i => rfl
  have e1 : (WithLp.toLp 2 fun i => ((toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z) i).re :
      EuclideanSpace ℝ n) = (EuclideanSpace.equiv n ℝ).symm (A *ᵥ fun i => (z i).re) := by
    ext i
    change ((toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z) i).re = ∑ j, A i j * (z j).re
    rw [hval, Complex.re_sum]
    exact sum_congr rfl fun j _ => by simp
  have e2 : (WithLp.toLp 2 fun i => ((toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z) i).im :
      EuclideanSpace ℝ n) = (EuclideanSpace.equiv n ℝ).symm (A *ᵥ fun i => (z i).im) := by
    ext i
    change ((toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z) i).im = ∑ j, A i j * (z j).im
    rw [hval, Complex.im_sum]
    exact sum_congr rfl fun j _ => by simp
  have h := hsplit (toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z)
  rw [e1, e2] at h
  have a1 := pow_le_pow_left₀ (norm_nonneg _) hre 2
  have a2 := pow_le_pow_left₀ (norm_nonneg _) him 2
  rw [mul_pow] at a1 a2
  have hz := hsplit z
  have : ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (A.map Complex.ofReal) z‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2 := by
    rw [h, mul_pow, hz, mul_add]
    exact add_le_add a1 a2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp this

/-- Real matrices: the similarity can be taken real. The eigenvalues are the complex ones. -/
theorem stable_iff_real (A : Matrix n n ℝ) : spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔
    ∃ P : (Matrix n n ℝ)ˣ, ‖(P : Matrix n n ℝ) * A * (P⁻¹ : (Matrix n n ℝ)ˣ)‖ < 1 := by
  have hmap : ∀ N, (A.map Complex.ofReal) ^ N = (A ^ N).map Complex.ofReal := fun N =>
    (Matrix.map_pow A Complex.ofRealHom N).symm
  constructor
  · intro h
    obtain ⟨N, hN, hlt⟩ := exists_pow_lt_one _ h
    refine contraction_of_pow A hN (lt_of_le_of_lt (norm_le_complexify _) ?_)
    rw [← hmap]; exact hlt
  · rintro ⟨P, hP⟩
    set φ := (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) with hφ
    refine (stable_iff _).mpr ⟨Units.map φ.toMonoidHom P, lt_of_le_of_lt (le_of_eq_of_le ?_ (complexify_norm_le _)) hP⟩
    congr 1
    change φ P * φ A * φ ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)
      = φ ((P : Matrix n n ℝ) * A * ((P⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ))
    rw [map_mul, map_mul]

/-! ## The closed reading is false -/

/-- The Jordan block with eigenvalue `1`. -/
def J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

lemma J_pow (m : ℕ) : J ^ m = !![1, (m : ℂ); 0, 1] := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih, J]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma entry_le_norm (M : Matrix n n 𝕜) (i j : n) : ‖M i j‖ ≤ ‖M‖ := by
  have h := M.l2_opNorm_mulVec (EuclideanSpace.single j (1 : 𝕜))
  have e0 : ‖(EuclideanSpace.single j (1 : 𝕜) : EuclideanSpace 𝕜 n)‖ = 1 := by simp
  rw [e0, mul_one] at h
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv n 𝕜).symm (M *ᵥ (EuclideanSpace.single j (1 : 𝕜)))) i
  have e : ((EuclideanSpace.equiv n 𝕜).symm (M *ᵥ (EuclideanSpace.single j (1 : 𝕜)))) i = M i j := by
    change (M *ᵥ (Pi.single j (1 : 𝕜))) i = M i j
    rw [Matrix.mulVec_single_one]; rfl
  rw [e] at h2
  exact h2.trans h

/-- All eigenvalues of `J` are `1`. -/
lemma J_spectrum (z : ℂ) : z ∈ spectrum ℂ J ↔ z = 1 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - J).det = (z - 1) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [J, Matrix.algebraMap_matrix_apply]
    ring
  rw [this, sq_eq_zero_iff, sub_eq_zero]

lemma J_spectralRadius : spectralRadius ℂ J = 1 := by
  unfold spectralRadius
  rw [quasispectrum_eq_spectrum_union_zero]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rcases hz with hz | hz
    · rw [(J_spectrum z).mp hz]; simp
    · rw [Set.mem_singleton_iff.mp hz]; simp
  · refine le_iSup₂_of_le 1 (Or.inl ((J_spectrum 1).mpr rfl)) ?_
    simp

/-- **Closed reading.** Although `ρ(J) = 1`, every matrix similar to `J` has largest singular value `> 1`. Hence
"all eigenvalues have modulus `≤ 1`" does not give a similar matrix with all singular values `≤ 1`, and the infimum
in `spectralRadius_eq_iInf` is not attained. -/
theorem jordan_not_le_one : spectralRadius ℂ J = 1 ∧
    ∀ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      1 < ‖(P : Matrix (Fin 2) (Fin 2) ℂ) * J * (P⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)‖ := by
  refine ⟨J_spectralRadius, fun P => ?_⟩
  by_contra hcon
  push Not at hcon
  set C := ‖((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(P : Matrix (Fin 2) (Fin 2) ℂ)‖
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hB : ∀ m : ℕ, J ^ m = ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)
      * ((P : Matrix (Fin 2) (Fin 2) ℂ) * J * (P⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)) ^ m * P := by
    intro m
    rw [Units.conj_pow]
    simp [mul_assoc]
  have h1 : ‖J ^ m‖ ≤ C := by
    rw [hB m]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    exact (norm_pow_le _ m).trans (pow_le_one₀ (norm_nonneg _) hcon)
  have h2 := entry_le_norm (J ^ m) 0 1
  rw [J_pow] at h2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Complex.norm_natCast,
    Matrix.cons_val_fin_one] at h2
  rw [← J_pow] at h2
  linarith

end SimilarityContraction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral characterization of symplectic and antisymplectic maps

This file formalizes Ivo D. Dinov's Problem 4.8
(https://arxiv.org/html/2607.07851v1#S4.SS4).

Equality of symplectic spectra on every positive-definite covariance forces
equality of the traces of squares of the corresponding skew products. Testing
three positive-definite shifts of each rank-two positive semidefinite matrix
recovers the square of the associated skew bilinear form on every vector pair.
Additivity forces a single sign for the whole form.
-/

namespace DinovProblem48

/-- The characteristic polynomial of a matrix square, evaluated at a square. -/
private theorem eval_charpoly_square {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (t : ℝ) :
    (A * A).charpoly.eval (t * t) =
      A.charpoly.eval t * ((-1 : ℝ) ^ Fintype.card N * A.charpoly.eval (-t)) := by
  have hc : Matrix.scalar N t * A = A * Matrix.scalar N t :=
    Matrix.scalar_comm _ (Commute.all _) _
  have hfactor :
      (Matrix.scalar N t - A) * (Matrix.scalar N t + A) =
        Matrix.scalar N (t * t) - A * A := by
    simp only [sub_mul, mul_add, hc, (Matrix.scalar N).map_mul]
    abel
  have hneg : Matrix.scalar N t + A = -(Matrix.scalar N (-t) - A) := by
    simp only [map_neg]
    abel
  rw [Matrix.eval_charpoly, ← hfactor, Matrix.det_mul, hneg, Matrix.det_neg,
    Matrix.eval_charpoly, Matrix.eval_charpoly]

/-- Equality of characteristic polynomials determines the quadratic trace. -/
theorem traceSquare_eq_of_charpoly_eq {N : Type*} [Fintype N] [DecidableEq N]
    {A B : Matrix N N ℝ} (h : A.charpoly = B.charpoly) :
    Matrix.trace (A * A) = Matrix.trace (B * B) := by
  let q : Polynomial ℝ := Polynomial.X ^ 2
  have hs : (A * A).charpoly.comp q = (B * B).charpoly.comp q := by
    apply Polynomial.funext
    intro t
    simp only [q, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    rw [pow_two, eval_charpoly_square, eval_charpoly_square, h]
  have hzero : ((A * A).charpoly - (B * B).charpoly).comp q = 0 := by
    rw [Polynomial.sub_comp, hs, sub_self]
  have hq : q ≠ Polynomial.C (q.coeff 0) := by
    intro hc
    have hd := congrArg Polynomial.natDegree hc
    simp [q] at hd
  obtain hsq | ⟨_, hc⟩ := Polynomial.comp_eq_zero_iff.mp hzero
  · rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff,
      sub_eq_zero.mp hsq]
  · exact (hq hc).elim

/-- The complex characteristic roots with algebraic multiplicities. For a positive
definite covariance, the characteristic roots of its product with the standard
symplectic form are the signed imaginary pairs of its symplectic spectrum. -/
noncomputable def complexCharacteristicRoots {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) : Multiset ℂ :=
  (A.map Complex.ofRealHom).charpoly.roots

/-- Equal complex spectra, including multiplicity, give equal real characteristic
polynomials. -/
theorem charpoly_eq_of_complexCharacteristicRoots_eq {N : Type*}
    [Fintype N] [DecidableEq N] {A B : Matrix N N ℝ}
    (h : complexCharacteristicRoots A = complexCharacteristicRoots B) :
    A.charpoly = B.charpoly := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  unfold complexCharacteristicRoots at h
  have hA := (IsAlgClosed.splits (A.map Complex.ofRealHom).charpoly).eq_prod_roots_of_monic
    (Matrix.charpoly_monic (A.map Complex.ofRealHom))
  have hB := (IsAlgClosed.splits (B.map Complex.ofRealHom).charpoly).eq_prod_roots_of_monic
    (Matrix.charpoly_monic (B.map Complex.ofRealHom))
  calc
    _ = _ := hA
    _ = _ := by rw [h]
    _ = _ := hB.symm

private theorem traceOuterProductMul {N : Type*} [Fintype N] (a b c d : N → ℝ) :
    Matrix.trace (Matrix.vecMulVec a b * Matrix.vecMulVec c d) =
      dotProduct b c * dotProduct d a := by
  simp only [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_comm d a]

private theorem skewBilinearSwap {N : Type*} [Fintype N]
    (K : Matrix N N ℝ) (hK : K.transpose = -K) (u v : N → ℝ) :
    dotProduct v (K.mulVec u) = -dotProduct u (K.mulVec v) := by
  rw [← Matrix.dotProduct_transpose_mulVec K u v, hK, Matrix.neg_mulVec, dotProduct_neg]

/-- On the sum of two rank-one covariance matrices, the trace of the square
reduces to the square of a single skew bilinear pairing. -/
theorem rankTwoTrace {N : Type*} [Fintype N] [DecidableEq N]
    (K : Matrix N N ℝ) (hK : K.transpose = -K) (u v : N → ℝ) :
    Matrix.trace ((K * (Matrix.vecMulVec u u + Matrix.vecMulVec v v)) *
      (K * (Matrix.vecMulVec u u + Matrix.vecMulVec v v))) =
      -2 * (dotProduct u (K.mulVec v)) ^ 2 := by
  have huu : dotProduct u (K.mulVec u) = 0 := by
    linarith only [skewBilinearSwap K hK u u]
  have hvv : dotProduct v (K.mulVec v) = 0 := by
    linarith only [skewBilinearSwap K hK v v]
  have hvu := skewBilinearSwap K hK u v
  have hexpand : K * (Matrix.vecMulVec u u + Matrix.vecMulVec v v) =
      Matrix.vecMulVec (K.mulVec u) u + Matrix.vecMulVec (K.mulVec v) v := by
    rw [Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec]
  rw [hexpand, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.trace_add, traceOuterProductMul, huu, hvv, hvu]
  ring

/-- Cyclically move the last factor of the covariance congruence to the front. -/
theorem charpoly_congrSkew_eq {N : Type*} [Fintype N] [DecidableEq N]
    (J S A : Matrix N N ℝ) :
    (J * (S * A * S.transpose)).charpoly = ((S.transpose * J * S) * A).charpoly := calc
  _ = ((J * S * A) * S.transpose).charpoly := by simp only [Matrix.mul_assoc]
  _ = (S.transpose * (J * S * A)).charpoly := Matrix.charpoly_mul_comm _ _
  _ = _ := by simp only [Matrix.mul_assoc]

/-- Changing the sign of a skew factor preserves the characteristic polynomial
when the other factor is symmetric. -/
theorem charpoly_neg_skew_mul_eq {N : Type*} [Fintype N] [DecidableEq N]
    (K A : Matrix N N ℝ) (hK : K.transpose = -K) (hA : A.transpose = A) :
    ((-K) * A).charpoly = (K * A).charpoly := calc
  _ = (((-K) * A).transpose).charpoly := (Matrix.charpoly_transpose _).symm
  _ = (A * K).charpoly := by rw [Matrix.transpose_mul, Matrix.transpose_neg, hK, hA, neg_neg]
  _ = _ := Matrix.charpoly_mul_comm _ _

private def bilinear {N : Type*} [Fintype N]
    (K : Matrix N N ℝ) (u v : N → ℝ) : ℝ :=
  dotProduct u (K.mulVec v)

private theorem additiveSignRigidity {A B : Type*} [Add A] [AddCommGroup B]
    (f g : A → B) (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ x, f x = g x ∨ f x = -g x) :
    (∀ x, f x = g x) ∨ (∀ x, f x = -g x) := by
  classical
  by_cases hp : ∀ x, f x = g x
  · exact Or.inl hp
  by_cases hn : ∀ x, f x = -g x
  · exact Or.inr hn
  obtain ⟨a, ha⟩ := not_forall.mp hp
  obtain ⟨b, hb⟩ := not_forall.mp hn
  have hfa : f a = -g a := (h a).resolve_left ha
  have hfb : f b = g b := (h b).resolve_right hb
  rcases h (a + b) with hsum | hsum
  · rw [hf, hg, hfb] at hsum
    exact (ha (add_right_cancel hsum)).elim
  · rw [hf, hg, neg_add, hfa] at hsum
    exact (hb (add_left_cancel hsum)).elim

private theorem bilinear_add_left {N : Type*} [Fintype N]
    (K : Matrix N N ℝ) (u w v : N → ℝ) :
    bilinear K (u + w) v = bilinear K u v + bilinear K w v := by
  unfold bilinear
  rw [add_dotProduct]

private theorem bilinear_add_right {N : Type*} [Fintype N]
    (K : Matrix N N ℝ) (u v w : N → ℝ) :
    bilinear K u (v + w) = bilinear K u v + bilinear K u w := by
  unfold bilinear
  rw [Matrix.mulVec_add, dotProduct_add]

private theorem bilinear_basis {N : Type*} [Fintype N] [DecidableEq N]
    (K : Matrix N N ℝ) (i j : N) :
    bilinear K (Pi.single i 1) (Pi.single j 1) = K i j := by
  simp [bilinear, single_dotProduct, Matrix.col_apply]

private theorem matrixSignRigidity {N : Type*} [Fintype N] [DecidableEq N]
    {K L : Matrix N N ℝ}
    (h : ∀ u v : N → ℝ, bilinear K u v ^ 2 = bilinear L u v ^ 2) :
    K = L ∨ K = -L := by
  have hs (u v : N → ℝ) :
      bilinear K u v = bilinear L u v ∨ bilinear K u v = -bilinear L u v := by
    have hz : (bilinear K u v - bilinear L u v) * (bilinear K u v + bilinear L u v) = 0 := by
      nlinarith only [h u v]
    rcases mul_eq_zero.mp hz with hs | hs
    · exact Or.inl (sub_eq_zero.mp hs)
    · exact Or.inr (by linarith only [hs])
  have hrow (u : N → ℝ) :
      bilinear K u = bilinear L u ∨ bilinear K u = -(bilinear L u) := by
    rcases additiveSignRigidity (bilinear K u) (bilinear L u)
        (bilinear_add_right K u) (bilinear_add_right L u) (hs u) with hk | hk
    · exact Or.inl (funext hk)
    · exact Or.inr (funext hk)
  have hleft (M : Matrix N N ℝ) (u w : N → ℝ) :
      bilinear M (u + w) = bilinear M u + bilinear M w :=
    funext (bilinear_add_left M u w)
  rcases additiveSignRigidity (bilinear K) (bilinear L) (hleft K) (hleft L) hrow with he | he
  · left
    ext i j
    simpa only [bilinear_basis] using congrFun (he (Pi.single i 1)) (Pi.single j 1)
  · right
    ext i j
    simpa only [Pi.neg_apply, bilinear_basis, Matrix.neg_apply] using
      congrFun (he (Pi.single i 1)) (Pi.single j 1)

private def traceSquare {N : Type*} [Fintype N] (K A : Matrix N N ℝ) : ℝ :=
  Matrix.trace ((K * A) * (K * A))

private def crossTrace {N : Type*} [Fintype N] (K R : Matrix N N ℝ) : ℝ :=
  Matrix.trace (K * (K * R)) + Matrix.trace ((K * R) * K)

private theorem traceSquare_add_smul {N : Type*} [Fintype N] [DecidableEq N]
    (K R : Matrix N N ℝ) (t : ℝ) :
    traceSquare K (1 + t • R) =
      traceSquare K 1 + t * crossTrace K R + t ^ 2 * traceSquare K R := by
  simp only [traceSquare, crossTrace, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

private theorem rankTwo_posSemidef {N : Type*} [Fintype N]
    (u v : N → ℝ) : (Matrix.vecMulVec u u + Matrix.vecMulVec v v).PosSemidef := by
  have hu : (Matrix.vecMulVec u u).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star u
  have hv : (Matrix.vecMulVec v v).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star v
  exact hu.add hv

private theorem extractQuadraticTrace {N : Type*} [Fintype N] [DecidableEq N]
    {K L : Matrix N N ℝ} (R : Matrix N N ℝ) (hR : R.PosSemidef)
    (h : ∀ A : Matrix N N ℝ, A.PosDef → traceSquare K A = traceSquare L A) :
    traceSquare K R = traceSquare L R := by
  have hI : (1 : Matrix N N ℝ).PosDef := Matrix.PosDef.one
  have h₀ := h 1 hI
  have h₁ := h (1 + (1 : ℝ) • R) (by simpa only [one_smul] using hI.add_posSemidef hR)
  have h₂ := h (1 + (2 : ℝ) • R) (hI.add_posSemidef (hR.smul (by norm_num)))
  simp only [traceSquare_add_smul] at h₁ h₂
  norm_num at h₁ h₂
  linarith only [h₀, h₁, h₂]

/-- Equality of the quadratic traces on positive-definite covariances forces a
single global sign between the skew forms. -/
theorem skew_eq_or_neg_of_covariance_traceSquare_eq {N : Type*}
    [Fintype N] [DecidableEq N] {K L : Matrix N N ℝ}
    (hK : K.transpose = -K) (hL : L.transpose = -L)
    (h : ∀ A : Matrix N N ℝ, A.PosDef → traceSquare K A = traceSquare L A) :
    K = L ∨ K = -L := by
  apply matrixSignRigidity
  intro u v
  let R := Matrix.vecMulVec u u + Matrix.vecMulVec v v
  have hr := extractQuadraticTrace R (rankTwo_posSemidef u v) h
  change Matrix.trace ((K * R) * (K * R)) = Matrix.trace ((L * R) * (L * R)) at hr
  dsimp only [R] at hr
  rw [rankTwoTrace K hK u v, rankTwoTrace L hL u v] at hr
  unfold bilinear
  linarith only [hr]

private theorem skewTransposeCongr {N : Type*} [Fintype N] [DecidableEq N]
    {J : Matrix N N ℝ} (hJ : J.transpose = -J) (S : Matrix N N ℝ) :
    (S.transpose * J * S).transpose = -(S.transpose * J * S) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc]

private theorem skewTransposeSmul {N : Type*} {J : Matrix N N ℝ}
    (hJ : J.transpose = -J) (c : ℝ) : (c • J).transpose = -(c • J) := by
  rw [Matrix.transpose_smul, hJ, smul_neg]

/-- Algebraic rigidity at any prescribed scale. For a positive scale, this is
preservation of the symplectic spectrum multiplied by that scale. -/
theorem skew_charpoly_rigidity_at_scale {N : Type*} [Fintype N] [DecidableEq N]
    {J : Matrix N N ℝ} (hJ : J.transpose = -J) (S : Matrix N N ℝ) (c : ℝ) :
    (∀ A : Matrix N N ℝ, A.PosDef →
      (J * (S * A * S.transpose)).charpoly = ((c • J) * A).charpoly) ↔
      S.transpose * J * S = c • J ∨ S.transpose * J * S = -(c • J) := by
  constructor
  · intro h
    apply skew_eq_or_neg_of_covariance_traceSquare_eq
      (skewTransposeCongr hJ S) (skewTransposeSmul hJ c)
    intro A hA
    have hpoly := (charpoly_congrSkew_eq J S A).symm.trans (h A hA)
    exact traceSquare_eq_of_charpoly_eq hpoly
  · intro h A hA
    rw [charpoly_congrSkew_eq J S A]
    rcases h with h | h
    · rw [h]
    · rw [h]
      have hs : A.transpose = A := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
      exact charpoly_neg_skew_mul_eq (c • J) A (skewTransposeSmul hJ c) hs

/-- The complex characteristic roots are counted with algebraic multiplicity.
This form of the assertion includes the signed pairs of symplectic frequencies. -/
theorem skew_spectrum_rigidity_at_scale {N : Type*} [Fintype N] [DecidableEq N]
    {J : Matrix N N ℝ} (hJ : J.transpose = -J) (S : Matrix N N ℝ) (c : ℝ) :
    (∀ A : Matrix N N ℝ, A.PosDef →
      complexCharacteristicRoots (J * (S * A * S.transpose)) =
        complexCharacteristicRoots ((c • J) * A)) ↔
      S.transpose * J * S = c • J ∨ S.transpose * J * S = -(c • J) := by
  rw [← skew_charpoly_rigidity_at_scale hJ S c]
  constructor
  · intro h A hA
    exact charpoly_eq_of_complexCharacteristicRoots_eq (h A hA)
  · intro h A hA
    simp only [complexCharacteristicRoots, Matrix.charpoly_map, h A hA]

open scoped MatrixOrder in
/-- The eigenvalues of an invertible real skew form times a positive definite
covariance are purely imaginary and nonzero. -/
theorem isRoot_charpoly_complex_mul_posDef {N : Type*} [Fintype N] [DecidableEq N]
    (J A : Matrix N N ℝ) (hJ : J.transpose = -J) (huJ : IsUnit J) (hA : A.PosDef)
    {z : ℂ} (hz : Polynomial.IsRoot ((J * A).charpoly.map Complex.ofRealHom) z) :
    z.re = 0 ∧ z ≠ 0 := by
  have hz' : Polynomial.IsRoot ((J * A).map Complex.ofRealHom).charpoly z := by
    rwa [Matrix.charpoly_map]
  refine ⟨?_, ?_⟩
  · let B : Matrix N N ℝ := CFC.sqrt A
    have hB : B.transpose = B := by
      have hHerm : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm.eq
    have hBA : B * B = A := by
      simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
    let K : Matrix N N ℝ := B * J * B
    have hK : K.transpose = -K := by
      dsimp only [K]
      simp only [Matrix.transpose_mul, hB, hJ, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]
    have hpoly : (J * A).charpoly = K.charpoly := calc
      _ = ((J * B) * B).charpoly := by rw [← hBA, Matrix.mul_assoc]
      _ = (B * (J * B)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = _ := by simp only [K, Matrix.mul_assoc]
    let D : Matrix N N ℂ := K.map Complex.ofRealHom
    have hD : D.conjTranspose = -D := by
      ext i j
      simpa [D, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal] using
        congrArg (fun M : Matrix N N ℝ => Complex.ofRealHom (M i j)) hK
    have hH : (Complex.I • D).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hD, Complex.star_def,
        Complex.conj_I, neg_smul_neg]
    have hzD : Polynomial.IsRoot D.charpoly z := by
      simpa only [D, Matrix.charpoly_map, ← hpoly] using hz
    have hzSpec : z ∈ spectrum ℂ D := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hzD
    let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hzH : Complex.I * z ∈ spectrum ℂ (Complex.I • D) := by
      change u • z ∈ spectrum ℂ (u • D)
      exact spectrum.smul_mem_smul_iff.mpr hzSpec
    have hzHroot : Complex.I * z ∈ (Complex.I • D).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hzH)
    rw [hH.roots_charpoly_eq_eigenvalues] at hzHroot
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hzHroot
    change ((hH.eigenvalues i : ℝ) : ℂ) = Complex.I * z at hi
    simpa only [Complex.ofReal_im, Complex.I_mul_im] using
      (congrArg Complex.im hi).symm
  · intro hzero
    have hu : IsUnit ((J * A).map Complex.ofRealHom) :=
      (huJ.mul hA.isUnit).map Complex.ofRealHom.mapMatrix
    have hspec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz'
    exact spectrum.zero_notMem ℂ hu (by simpa only [hzero] using hspec)

private theorem complexCharacteristicRoots_map_conj {N : Type*}
    [Fintype N] [DecidableEq N] (M : Matrix N N ℝ) :
    (complexCharacteristicRoots M).map (starRingEnd ℂ) = complexCharacteristicRoots M := by
  let p := M.charpoly.map Complex.ofRealHom
  rw [complexCharacteristicRoots, Matrix.charpoly_map]
  change p.roots.map (starRingEnd ℂ) = p.roots
  rw [← (IsAlgClosed.splits p).roots_map (starRingEnd ℂ)]
  have hmap : p.map (starRingEnd ℂ) = p := by
    dsimp only [p]
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [Complex.conj_ofReal]
  rw [hmap]

private noncomputable def positiveImaginaryRoots (roots : Multiset ℂ) : Multiset ℂ := by
  classical
  exact roots.filter (fun z => 0 < z.im)

/-- Symplectic eigenvalues with algebraic multiplicity, given by the positive
imaginary parts of the characteristic roots of the product of the form and the
covariance. -/
noncomputable def symplecticSpectrum {N : Type*} [Fintype N] [DecidableEq N]
    (J A : Matrix N N ℝ) : Multiset ℝ :=
  (positiveImaginaryRoots (complexCharacteristicRoots (J * A))).map Complex.im

private theorem roots_eq_positive_add_conj {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℝ)
    (hn : ∀ z ∈ complexCharacteristicRoots M, z.im ≠ 0) :
    complexCharacteristicRoots M = positiveImaginaryRoots (complexCharacteristicRoots M) +
      (positiveImaginaryRoots (complexCharacteristicRoots M)).map (starRingEnd ℂ) := by
  classical
  let p := complexCharacteristicRoots M
  change p = positiveImaginaryRoots p + (positiveImaginaryRoots p).map (starRingEnd ℂ)
  have hc : p.map (starRingEnd ℂ) = p := complexCharacteristicRoots_map_conj M
  have hneg : p.filter (fun z : ℂ => ¬ 0 < z.im) =
      (positiveImaginaryRoots p).map (starRingEnd ℂ) := by
    calc
      p.filter (fun z => ¬ 0 < z.im) =
          (p.map (starRingEnd ℂ)).filter (fun z => ¬ 0 < z.im) :=
        congrArg (Multiset.filter (fun z : ℂ => ¬ 0 < z.im)) hc.symm
      _ = (positiveImaginaryRoots p).map (starRingEnd ℂ) := by
        rw [Multiset.filter_map]
        unfold positiveImaginaryRoots
        congr 1
        apply Multiset.filter_congr
        intro z hz
        change (¬ 0 < -z.im) ↔ 0 < z.im
        rw [Left.neg_pos_iff, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (hn z hz)), le_of_lt⟩
  rw [← hneg]
  exact (Multiset.filter_add_not (fun z : ℂ => 0 < z.im) p).symm

private theorem mem_complexCharacteristicRoots_mul_posDef {N : Type*}
    [Fintype N] [DecidableEq N] (J A : Matrix N N ℝ) (hJ : J.transpose = -J)
    (huJ : IsUnit J) (hA : A.PosDef) {z : ℂ}
    (hz : z ∈ complexCharacteristicRoots (J * A)) : z.re = 0 ∧ z.im ≠ 0 := by
  rw [complexCharacteristicRoots, Matrix.charpoly_map] at hz
  have hp : ((J * A).charpoly.map Complex.ofRealHom) ≠ 0 :=
    ((Matrix.charpoly_monic (J * A)).map Complex.ofRealHom).ne_zero
  obtain ⟨hr, hne⟩ := isRoot_charpoly_complex_mul_posDef J A hJ huJ hA
    ((Polynomial.mem_roots hp).mp hz)
  refine ⟨hr, fun hi => hne ?_⟩
  exact Complex.ext hr hi

private theorem reconstruct_posDef_roots {N : Type*} [Fintype N] [DecidableEq N]
    (J A : Matrix N N ℝ) (hJ : J.transpose = -J) (huJ : IsUnit J)
    (hA : A.PosDef) :
    let pos := (symplecticSpectrum J A).map (fun r : ℝ => Complex.mk 0 r)
    complexCharacteristicRoots (J * A) = pos + pos.map (starRingEnd ℂ) := by
  have hp : (symplecticSpectrum J A).map (fun r : ℝ => Complex.mk 0 r) =
      positiveImaginaryRoots (complexCharacteristicRoots (J * A)) := by
    unfold symplecticSpectrum
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (positiveImaginaryRoots (complexCharacteristicRoots (J * A)))]
    apply Multiset.map_congr rfl
    intro z hz
    have hm : z ∈ complexCharacteristicRoots (J * A) := by
      classical
      unfold positiveImaginaryRoots at hz
      exact (Multiset.mem_filter.mp hz).1
    have hr := (mem_complexCharacteristicRoots_mul_posDef J A hJ huJ hA hm).1
    exact Complex.ext hr.symm rfl
  dsimp only
  rw [hp]
  exact roots_eq_positive_add_conj (J * A)
    (fun z hz => (mem_complexCharacteristicRoots_mul_posDef J A hJ huJ hA hz).2)

/-- Positive symplectic eigenvalues determine the full characteristic spectrum
of a positive-definite covariance, and conversely. -/
theorem symplecticSpectrum_eq_iff_roots_eq {N : Type*} [Fintype N] [DecidableEq N]
    (J : Matrix N N ℝ) (hJ : J.transpose = -J) (huJ : IsUnit J)
    {A B : Matrix N N ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    symplecticSpectrum J A = symplecticSpectrum J B ↔
      complexCharacteristicRoots (J * A) = complexCharacteristicRoots (J * B) := by
  constructor
  · intro h
    rw [reconstruct_posDef_roots J A hJ huJ hA, reconstruct_posDef_roots J B hJ huJ hB, h]
  · intro h
    unfold symplecticSpectrum
    rw [h]

/-- The scale version of Dinov's characterization. Comparing with the
covariance c • A expresses preservation at symplectic scale c. -/
private theorem dinov_at_scaled_covariance (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : IsUnit S)
    (c : ℝ) (hc : 0 < c) :
    let J := Matrix.J (Fin n) ℝ
    (∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, A.PosDef →
      symplecticSpectrum J (S * A * S.transpose) = symplecticSpectrum J (c • A)) ↔
      S.transpose * J * S = c • J ∨ S.transpose * J * S = -(c • J) := by
  dsimp only
  let J := Matrix.J (Fin n) ℝ
  change (∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, A.PosDef →
    symplecticSpectrum J (S * A * S.transpose) = symplecticSpectrum J (c • A)) ↔ _
  have hJ : J.transpose = -J := Matrix.J_transpose (Fin n) ℝ
  have huJ : IsUnit J := J.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_J (Fin n) ℝ)
  rw [← skew_spectrum_rigidity_at_scale hJ S c]
  have hmul (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
      (c • J) * A = J * (c • A) := by rw [Matrix.smul_mul, Matrix.mul_smul]
  apply forall_congr'
  intro A
  apply forall_congr'
  intro hA
  have hSA : (S * A * S.transpose).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := A) hS).mpr hA
  rw [hmul A]
  exact symplecticSpectrum_eq_iff_roots_eq J hJ huJ hSA (hA.smul hc)

private theorem roots_charpoly_smul {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (c : ℂ) (hc : c ≠ 0) :
    (c • A).charpoly.roots = A.charpoly.roots.map (fun z => c * z) := by
  have hpoly : (c • A).charpoly =
      Polynomial.C (c ^ Fintype.card N) *
        A.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
    apply Polynomial.funext
    intro z
    have hscalar : c • Matrix.scalar N (c⁻¹ * z) = Matrix.scalar N z := by
      simp only [Matrix.scalar_apply, ← Matrix.diagonal_smul]
      congr 1
      funext i
      change c * (c⁻¹ * z) = z
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_X, Matrix.eval_charpoly]
    rw [← Matrix.det_smul, smul_sub, hscalar]
  rw [hpoly, Polynomial.roots_C_mul _ (pow_ne_zero _ hc)]
  simpa only [map_zero, add_zero, Ring.inverse_eq_inv, inv_inv, sub_zero] using
    Polynomial.roots_comp_C_mul_X_add_C A.charpoly c⁻¹ 0
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))

private theorem complexCharacteristicRoots_smul {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (c : ℝ) (hc : c ≠ 0) :
    complexCharacteristicRoots (c • A) =
      (complexCharacteristicRoots A).map (fun z => (c : ℂ) * z) := by
  unfold complexCharacteristicRoots
  have hmap : (c • A).map Complex.ofRealHom = (c : ℂ) • A.map Complex.ofRealHom := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
      Complex.ofReal_mul]
  rw [hmap]
  exact roots_charpoly_smul _ _ (Complex.ofReal_ne_zero.mpr hc)

/-- A positive rescaling of the covariance multiplies every symplectic
eigenvalue by the same factor and preserves its multiplicity. -/
theorem symplecticSpectrum_smul_covariance {N : Type*} [Fintype N] [DecidableEq N]
    (J A : Matrix N N ℝ) (c : ℝ) (hc : 0 < c) :
    symplecticSpectrum J (c • A) = (symplecticSpectrum J A).map (fun ν => c * ν) := by
  classical
  have him (z : ℂ) : ((c : ℂ) * z).im = c * z.im := by rw [Complex.ofReal_mul']
  unfold symplecticSpectrum positiveImaginaryRoots
  simp only [Matrix.mul_smul, complexCharacteristicRoots_smul _ c hc.ne',
    Multiset.filter_map, Multiset.map_map, Function.comp_def, him, mul_pos_iff_of_pos_left hc]

/-- The positive real eigenvalues of i times the inverse standard form times
the covariance, with the multiplicities in Dinov's definition. -/
noncomputable def covarianceSymplecticSpectrum (n : ℕ)
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Multiset ℝ := by
  classical
  let J := Matrix.J (Fin n) ℝ
  exact (((Complex.I • (J⁻¹ * A).map Complex.ofRealHom).charpoly.roots).filter
    (fun z => z.im = 0 ∧ 0 < z.re)).map Complex.re

/-- The paper's positive real spectrum is the positive imaginary half of the
characteristic roots of the standard form times the covariance. -/
theorem covarianceSymplecticSpectrum_eq (n : ℕ)
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    covarianceSymplecticSpectrum n A = symplecticSpectrum (Matrix.J (Fin n) ℝ) A := by
  classical
  let J := Matrix.J (Fin n) ℝ
  let M := J * A
  have hJinv : J⁻¹ = -J := Matrix.J_inv (Fin n) ℝ
  have hJ : J.transpose = -J := Matrix.J_transpose (Fin n) ℝ
  have huJ : IsUnit J := J.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_J (Fin n) ℝ)
  change (((Complex.I • (J⁻¹ * A).map Complex.ofRealHom).charpoly.roots).filter
      (fun z => z.im = 0 ∧ 0 < z.re)).map Complex.re =
    (positiveImaginaryRoots (complexCharacteristicRoots M)).map Complex.im
  have hm : (J⁻¹ * A).map Complex.ofRealHom = -(M.map Complex.ofRealHom) := by
    rw [hJinv, Matrix.neg_mul]
    ext i j
    exact map_neg Complex.ofRealHom (M i j)
  rw [hm, smul_neg, ← neg_smul,
    roots_charpoly_smul _ _ (neg_ne_zero.mpr Complex.I_ne_zero), Multiset.filter_map,
    Multiset.map_map]
  have hre (z : ℂ) : (-Complex.I * z).re = z.im := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  have him (z : ℂ) : (-Complex.I * z).im = -z.re := by
    rw [neg_mul, Complex.neg_im, Complex.I_mul_im]
  change ((complexCharacteristicRoots M).filter
      ((fun z : ℂ => z.im = 0 ∧ 0 < z.re) ∘ fun z => -Complex.I * z)).map
    (Complex.re ∘ fun z => -Complex.I * z) = _
  apply Multiset.map_congr
  · unfold positiveImaginaryRoots
    apply Multiset.filter_congr
    intro z hz
    change ((-Complex.I * z).im = 0 ∧ 0 < (-Complex.I * z).re) ↔ 0 < z.im
    rw [hre, him, (mem_complexCharacteristicRoots_mul_posDef J A hJ huJ hA hz).1]
    simp
  · intro z _
    exact hre z

private theorem congr_form_eq_smul (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : IsUnit S) (a : ℝ)
    (h : S.transpose * Matrix.J (Fin n) ℝ * S = a • Matrix.J (Fin n) ℝ) :
    S * Matrix.J (Fin n) ℝ * S.transpose = a • Matrix.J (Fin n) ℝ := by
  let J := Matrix.J (Fin n) ℝ
  have huJ : IsUnit J := J.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_J (Fin n) ℝ)
  have hJJ : J * J = -1 := Matrix.J_squared (Fin n) ℝ
  change S * J * S.transpose = a • J
  apply (huJ.mul hS).mul_right_cancel
  calc
    (S * J * S.transpose) * (J * S) = S * J * (S.transpose * J * S) := by
      simp only [Matrix.mul_assoc]
    _ = S * J * (a • J) := by rw [h]
    _ = a • (S * (J * J)) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = a • ((J * J) * S) := by rw [hJJ, Matrix.mul_neg, Matrix.mul_one,
        Matrix.neg_mul, Matrix.one_mul]
    _ = (a • J) * (J * S) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]

private theorem congr_form_eq_smul_iff (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : IsUnit S) (a : ℝ) :
    let J := Matrix.J (Fin n) ℝ
    S.transpose * J * S = a • J ↔ S * J * S.transpose = a • J := by
  dsimp only
  refine ⟨congr_form_eq_smul n S hS a, fun h => ?_⟩
  have hT : IsUnit S.transpose := S.transpose.isUnit_iff_isUnit_det.mpr (by
    rw [Matrix.det_transpose]
    exact S.isUnit_iff_isUnit_det.mp hS)
  simpa only [Matrix.transpose_transpose] using
    congr_form_eq_smul n S.transpose hT a (by simpa only [Matrix.transpose_transpose] using h)

/-- Fixed-scale version of Dinov Problem 4.8. Multiplying every symplectic
eigenvalue by c is equivalent to preserving the form up to the factor ±c. -/
theorem dinov_problem_4_8_at_scale (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : IsUnit S)
    (c : ℝ) (hc : 0 < c) :
    let J := Matrix.J (Fin n) ℝ
    (∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, A.PosDef →
      covarianceSymplecticSpectrum n (S * A * S.transpose) =
        (covarianceSymplecticSpectrum n A).map (fun ν => c * ν)) ↔
      S * J * S.transpose = c • J ∨ S * J * S.transpose = -(c • J) := by
  dsimp only
  let J := Matrix.J (Fin n) ℝ
  have hformula : (∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, A.PosDef →
      covarianceSymplecticSpectrum n (S * A * S.transpose) =
        (covarianceSymplecticSpectrum n A).map (fun ν => c * ν)) ↔
    (∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, A.PosDef →
      symplecticSpectrum J (S * A * S.transpose) = symplecticSpectrum J (c • A)) := by
    apply forall_congr'
    intro A
    apply forall_congr'
    intro hA
    have hSA : (S * A * S.transpose).PosDef := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := A) hS).mpr hA
    rw [covarianceSymplecticSpectrum_eq n hA, covarianceSymplecticSpectrum_eq n hSA,
      symplecticSpectrum_smul_covariance J A c hc]
  change _ ↔ S * J * S.transpose = c • J ∨ S * J * S.transpose = -(c • J)
  have hscale := dinov_at_scaled_covariance n S hS c hc
  dsimp only at hscale
  rw [hformula, hscale]
  simpa only [neg_smul] using
    (or_congr (congr_form_eq_smul_iff n S hS c) (congr_form_eq_smul_iff n S hS (-c)))

/-- Dinov Problem 4.8. An invertible real linear map preserves the positive
symplectic eigenvalues of every positive-definite covariance exactly when it
is symplectic or antisymplectic. -/
theorem dinov_problem_4_8 (n : ℕ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : IsUnit S) :
    let J := Matrix.J (Fin n) ℝ
    (∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, A.PosDef →
      covarianceSymplecticSpectrum n (S * A * S.transpose) = covarianceSymplecticSpectrum n A) ↔
      S * J * S.transpose = J ∨ S * J * S.transpose = -J := by
  simpa only [one_smul, one_mul, Multiset.map_id'] using
    dinov_problem_4_8_at_scale n S hS 1 zero_lt_one

end DinovProblem48

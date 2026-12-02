import Mathlib

/-!
# Problem 2.4 of "Open problems on central simple algebras" for degree `n ≡ 2 (mod 4)`

Problem 2.4 asks in particular whether every division algebra `A` of degree `n` has a separable maximal
subfield whose Galois closure has group the alternating group `A_n`. This file shows that for every
`n = 2m` with `m` odd the answer is negative for a trivial reason, even if "has group `A_n`" is weakened
to "has group contained in `A_n`": over a subfield `F` of the real numbers, a division algebra of degree
`2m` that contains `i, j` with `i² = j² = -1`, `ij = -ji` has no such subfield, because complex
conjugation permutes the `2m` embeddings of every maximal subfield as a product of `m` transpositions.

* `no_real_embedding`: a maximal subfield has no real embedding.
* `odd_permutation`: some element of the Galois group is an odd permutation of the embeddings.
* `quaternion_example`: the case `n = 2` for the rational quaternions.
-/

namespace Alternating

open Module

/-- A real vector space with two anticommuting square roots of `-1` has dimension divisible by 4. -/
theorem four_dvd {V : Type*} [AddCommGroup V] [Module ℝ V] (I J : Module.End ℝ V)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I)) : 4 ∣ finrank ℝ V := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I, j := J, k := I * J
      i_mul_i := by simp [hI]
      j_mul_j := by simp [hJ]
      i_mul_j := rfl
      j_mul_i := by simp [hIJ] }
  let f : Quaternion ℝ →ₐ[ℝ] Module.End ℝ V := q.liftHom
  let _ : Module (Quaternion ℝ) V := Module.compHom V f.toRingHom
  have : IsScalarTower ℝ (Quaternion ℝ) V := ⟨fun a x v => by
    change f (a • x) v = a • f x v
    rw [map_smul]; rfl⟩
  have h := Module.finrank_mul_finrank ℝ (Quaternion ℝ) V
  rw [Quaternion.finrank_eq_four] at h
  exact ⟨_, h.symm⟩

section

variable {F D L : Type*} [Field F] [Algebra F ℝ] [Ring D] [Algebra F D] [Field L] [Algebra F L]

/-- If `D` contains anticommuting square roots of `-1` and `[D : F] = (2m)²` with `m` odd, a subfield of
degree `2m` has no embedding into the real numbers. -/
theorem no_real_embedding {m : ℕ} (hm : Odd m) (hD : finrank F D = (2 * m) ^ 2)
    (hL : finrank F L = 2 * m) (φ : L →ₐ[F] D) {i j : D} (hi : i * i = -1) (hj : j * j = -1)
    (hij : i * j = -(j * i)) : IsEmpty (L →ₐ[F] ℝ) := by
  refine ⟨fun ψ => ?_⟩
  -- `D` as an `L`-vector space by right multiplication
  let _ : Module L D :=
    { smul := fun x d => d * φ x
      one_smul := fun d => by change d * φ 1 = d; simp
      mul_smul := fun x y d => by
        change d * φ (x * y) = d * φ y * φ x
        rw [mul_comm x y, map_mul, mul_assoc]
      smul_zero := fun x => by change 0 * φ x = 0; simp
      smul_add := fun x d e => by change (d + e) * φ x = d * φ x + e * φ x; rw [add_mul]
      add_smul := fun x y d => by change d * φ (x + y) = d * φ x + d * φ y; rw [map_add, mul_add]
      zero_smul := fun d => by change d * φ 0 = 0; simp }
  have hsmul : ∀ (x : L) (d : D), x • d = d * φ x := fun _ _ => rfl
  have : IsScalarTower F L D := ⟨fun a x d => by
    rw [hsmul, hsmul, map_smul, mul_smul_comm]⟩
  have hLD : finrank L D = 2 * m := by
    have h := Module.finrank_mul_finrank F L D
    rw [hL, hD, sq] at h
    exact Nat.eq_of_mul_eq_mul_left (by have := hm.pos; omega) h
  let lm : D → Module.End L D := fun a =>
    { toFun := fun d => a * d
      map_add' := fun x y => mul_add a x y
      map_smul' := fun x d => by simp only [hsmul, RingHom.id_apply, mul_assoc] }
  have lm_mul : ∀ a b, lm a * lm b = lm (a * b) := fun a b => LinearMap.ext fun d =>
    (mul_assoc a b d).symm
  have lm_neg : ∀ a, lm (-a) = -lm a := fun a => LinearMap.ext fun d => neg_mul a d
  have lm_one : lm 1 = 1 := LinearMap.ext fun d => one_mul d
  let _ : Algebra L ℝ := ψ.toRingHom.toAlgebra
  let bc : Module.End L D → Module.End ℝ (TensorProduct L ℝ D) := fun f => f.baseChange ℝ
  have bc_mul : ∀ f g, bc f * bc g = bc (f * g) := fun f g => (LinearMap.baseChange_mul f g).symm
  have bc_neg : ∀ f, bc (-f) = -bc f := fun f => LinearMap.baseChange_neg f
  have bc_one : bc 1 = 1 := LinearMap.baseChange_one L D
  have h4 := four_dvd (bc (lm i)) (bc (lm j))
    (by rw [bc_mul, lm_mul, hi, lm_neg, lm_one, bc_neg, bc_one])
    (by rw [bc_mul, lm_mul, hj, lm_neg, lm_one, bc_neg, bc_one])
    (by rw [bc_mul, bc_mul, lm_mul, lm_mul, hij, lm_neg, bc_neg])
  rw [Module.finrank_baseChange, hLD] at h4
  obtain ⟨t, ht⟩ := hm
  omega

variable [Algebra F ℂ] [IsScalarTower F ℝ ℂ] {N : Type*} [Field N] [Algebra F N] [Normal F N]

/-- **The obstruction.** Let `F ⊆ ℝ`, let `D` have dimension `(2m)²` over `F` with `m` odd and contain
`i, j` with `i² = j² = -1`, `ij = -ji`. For every subfield `L` of `D` of degree `2m` and every normal
extension `N` of `F` that contains `2m` conjugates of `L` (for example the Galois closure of a separable
`L`), some `F`-automorphism of `N` induces an odd permutation of the `2m` embeddings `L → N`. So the
Galois group is not contained in `A_{2m}`. -/
theorem odd_permutation {m : ℕ} (hm : Odd m) (hD : finrank F D = (2 * m) ^ 2)
    (hL : finrank F L = 2 * m) (φ : L →ₐ[F] D) {i j : D} (hi : i * i = -1) (hj : j * j = -1)
    (hij : i * j = -(j * i)) [Fintype (L →ₐ[F] N)] [DecidableEq (L →ₐ[F] N)]
    (hN : Fintype.card (L →ₐ[F] N) = 2 * m) :
    ∃ σ : N ≃ₐ[F] N,
      Equiv.Perm.sign (AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[F] L) σ) = -1 := by
  have hreal := no_real_embedding (L := L) hm hD hL φ hi hj hij
  let ψ : N →ₐ[F] ℂ := IsAlgClosed.lift
  let _ : Algebra N ℂ := ψ.toRingHom.toAlgebra
  have htower : IsScalarTower F N ℂ := IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  let c : ℂ ≃ₐ[F] ℂ := Complex.conjAe.restrictScalars F
  let σ : N ≃ₐ[F] N := c.restrictNormal N
  have hσ : ∀ x : N, ψ (σ x) = (starRingEnd ℂ) (ψ x) := fun x => c.restrictNormal_commutes N x
  refine ⟨σ, ?_⟩
  set p : Equiv.Perm (L →ₐ[F] N) := AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[F] L) σ with hp
  have hpx : ∀ (f : L →ₐ[F] N) (x : L), p f x = σ (f x) := fun f x => rfl
  have hp2 : p ^ 2 = 1 := by
    ext f x
    rw [sq, Equiv.Perm.mul_apply, hpx, hpx, Equiv.Perm.one_apply]
    apply ψ.toRingHom.injective
    change ψ _ = ψ _
    rw [hσ, hσ, Complex.conj_conj]
  have hfix : ∀ f, p f ≠ f := by
    intro f hf
    have him : ∀ x, (ψ (f x)).im = 0 := fun x => by
      have h1 : σ (f x) = f x := by rw [← hpx, hf]
      have h2 := hσ (f x)
      rw [h1] at h2
      exact Complex.conj_eq_iff_im.1 h2.symm
    refine hreal.false
      { toFun := fun x => (ψ (f x)).re
        map_one' := by simp
        map_mul' := fun x y => by simp [him]
        map_zero' := by simp
        map_add' := fun x y => by simp
        commutes' := fun a => by
          rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply F ℝ ℂ a]
          rfl }
  have hempty : IsEmpty (Function.fixedPoints p) := ⟨fun f => hfix f.1 f.2⟩
  have h0 : Fintype.card (Function.fixedPoints p) = 0 := Fintype.card_eq_zero
  rw [Equiv.Perm.sign_of_pow_two_eq_one hp2, h0, hN, Nat.sub_zero,
    Nat.mul_div_cancel_left _ (by norm_num), hm.neg_one_pow]

end

/-- The smallest case: no quadratic subfield of the rational quaternions has a Galois group contained in
`A_2 = 1`. -/
theorem quaternion_example {L N : Type} [Field L] [Algebra ℚ L] (hL : finrank ℚ L = 2)
    (φ : L →ₐ[ℚ] Quaternion ℚ) [Field N] [Algebra ℚ N] [Normal ℚ N] [Fintype (L →ₐ[ℚ] N)]
    [DecidableEq (L →ₐ[ℚ] N)] (hN : Fintype.card (L →ₐ[ℚ] N) = 2) :
    ∃ σ : N ≃ₐ[ℚ] N,
      Equiv.Perm.sign (AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[ℚ] L) σ) = -1 := by
  refine odd_permutation (m := 1) odd_one (by rw [Quaternion.finrank_eq_four]; norm_num)
    (by simpa using hL) φ (i := ⟨0, 1, 0, 0⟩) (j := ⟨0, 0, 1, 0⟩) ?_ ?_ ?_ (by simpa using hN) <;>
  · ext <;> simp

end Alternating

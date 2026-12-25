import Mathlib

/-!
# Counterexamples to the Jacobian conjecture in every dimension n ≥ 3 (MATH-10488)

The Jacobian conjecture (Keller 1939) says: over a field of characteristic zero, a polynomial
map `F : kⁿ → kⁿ` whose Jacobian determinant is a nonzero constant is invertible (with a
polynomial inverse); in particular it is injective.

This file checks Alpöge's counterexample (July 2026), in the form written out in
D. Gao, *Counterexamples to the Jacobian conjecture in dimensions greater than two*,
arXiv:2608.00222, Section "The first counterexample":

  f₁ = (1+xy)³ z + y²(1+xy)(4+3xy)
  f₂ = y + 3x(1+xy)² z + 3xy²(4+3xy)
  f₃ = 2x − 3x²y − x³z

Its Jacobian determinant is the constant `-2`, yet
`F(0,0,-1/4) = F(1,-3/2,13/2) = (-1/4,0,0)`.

Padding with the identity in the remaining variables gives a counterexample over ℂ in every
dimension `n ≥ 3`; we prove this for an arbitrary finite set of variables `σ` with at least
three elements (`jacobian_conjecture_false`).

The map is Alpöge's; this file is an independent Lean check of it.
-/

open MvPolynomial

namespace JacobianCounterexample

noncomputable section

/-- The Jacobian matrix of a polynomial map `F : σ → MvPolynomial σ R`, entries `∂Fᵢ/∂Xⱼ`. -/
def jacobian {σ R : Type*} [CommRing R] (F : σ → MvPolynomial σ R) :
    Matrix σ σ (MvPolynomial σ R) :=
  Matrix.of fun i j => pderiv j (F i)

/-- Evaluation of a polynomial map at a point. -/
def evalMap {σ R : Type*} [CommRing R] (F : σ → MvPolynomial σ R) (a : σ → R) : σ → R :=
  fun i => eval a (F i)

/-! ## The three-dimensional map -/

section three

variable {τ : Type*} (x y z : τ)

/-- `f₁ = (1+xy)³ z + y²(1+xy)(4+3xy)` in the variables `x y z`. -/
def f1 : MvPolynomial τ ℂ :=
  (1 + X x * X y) * (1 + X x * X y) * (1 + X x * X y) * X z
    + X y * X y * (1 + X x * X y) * (C 4 + C 3 * X x * X y)

/-- `f₂ = y + 3x(1+xy)² z + 3xy²(4+3xy)`. -/
def f2 : MvPolynomial τ ℂ :=
  X y + C 3 * X x * (1 + X x * X y) * (1 + X x * X y) * X z
    + C 3 * X x * X y * X y * (C 4 + C 3 * X x * X y)

/-- `f₃ = 2x − 3x²y − x³z`. -/
def f3 : MvPolynomial τ ℂ :=
  C 2 * X x - C 3 * X x * X x * X y - X x * X x * X x * X z

end three

/-! ## Padding to `Fin 3 ⊕ Fin m` -/

/-- The map on `Fin 3 ⊕ Fin m`: Alpöge's map in the first three variables, the identity on the
others. -/
def F (m : ℕ) : Fin 3 ⊕ Fin m → MvPolynomial (Fin 3 ⊕ Fin m) ℂ
  | Sum.inl i =>
    ![f1 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2), f2 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2),
      f3 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)] i
  | Sum.inr j => X (Sum.inr j)

/-- The upper-left 3×3 block of the Jacobian. -/
def J3 (m : ℕ) : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 ⊕ Fin m) ℂ) :=
  Matrix.of fun i j => pderiv (Sum.inl j) (F m (Sum.inl i))

theorem det_block (m : ℕ) : (J3 m).det = C (-2) := by
  rw [Matrix.det_fin_three]
  simp only [J3, Matrix.of_apply, F, f1, f2, f3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    map_add, map_sub, Derivation.leibniz, pderiv_X, pderiv_C, smul_eq_mul, Derivation.map_one_eq_zero,
    Pi.single_apply, Sum.inl.injEq, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one,
    zero_add, add_zero]
  simp only [map_neg, map_ofNat]
  ring_nf

theorem jacobian_F (m : ℕ) :
    jacobian (F m) = Matrix.fromBlocks (J3 m) 0 0 1 := by
  ext (i | i) (j | j)
  · simp [Matrix.fromBlocks, jacobian, J3]
  · fin_cases i <;>
      simp [jacobian, F, f1, f2, f3, Matrix.fromBlocks, Derivation.leibniz, pderiv_X]
  · simp [jacobian, F, Matrix.fromBlocks, pderiv_X]
  · simp [jacobian, F, Matrix.fromBlocks, pderiv_X, Pi.single_apply, Matrix.one_apply]

theorem det_jacobian_F (m : ℕ) : (jacobian (F m)).det = C (-2) := by
  rw [jacobian_F, Matrix.det_fromBlocks_zero₂₁, det_block, Matrix.det_one, mul_one]

/-- Two points with the same image. -/
def pt₁ (m : ℕ) : Fin 3 ⊕ Fin m → ℂ
  | Sum.inl i => ![0, 0, -1/4] i
  | Sum.inr _ => 0

def pt₂ (m : ℕ) : Fin 3 ⊕ Fin m → ℂ
  | Sum.inl i => ![1, -3/2, 13/2] i
  | Sum.inr _ => 0

theorem pt_ne (m : ℕ) : pt₁ m ≠ pt₂ m := by
  intro h
  have := congrFun h (Sum.inl 0)
  simp [pt₁, pt₂] at this

theorem same_image (m : ℕ) : evalMap (F m) (pt₁ m) = evalMap (F m) (pt₂ m) := by
  funext i
  rcases i with i | j
  · fin_cases i <;> simp [evalMap, F, f1, f2, f3, pt₁, pt₂] <;> norm_num
  · simp [evalMap, F, pt₁, pt₂]

/-! ## Transport to an arbitrary finite set of variables -/

theorem transport {τ σ : Type*} [Fintype τ] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
    (e : τ ≃ σ) (G : τ → MvPolynomial τ ℂ) (c : ℂ)
    (hdet : (jacobian G).det = C c) (a b : τ → ℂ) (hab : a ≠ b)
    (himg : evalMap G a = evalMap G b) :
    ∃ H : σ → MvPolynomial σ ℂ, (jacobian H).det = C c ∧
      ∃ a' b' : σ → ℂ, a' ≠ b' ∧ evalMap H a' = evalMap H b' := by
  refine ⟨fun s => rename e (G (e.symm s)), ?_, a ∘ e.symm, b ∘ e.symm, ?_, ?_⟩
  · have hJ : jacobian (fun s => rename e (G (e.symm s))) =
        Matrix.reindex e e ((jacobian G).map (rename e)) := by
      ext s t
      simp only [jacobian, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
        Matrix.of_apply]
      conv_lhs => rw [← e.apply_symm_apply t]
      rw [pderiv_rename e.injective]
    rw [hJ, Matrix.det_reindex_self,
      show (jacobian G).map (rename e) = (rename e).toRingHom.mapMatrix (jacobian G) from rfl,
      ← RingHom.map_det, hdet]
    simp
  · intro h
    apply hab
    funext t
    have := congrFun h (e t)
    simpa using this
  · funext s
    have := congrFun himg (e.symm s)
    simpa [evalMap, eval_rename, Function.comp_def] using this

/-- **Answer to MATH-10488.** For every finite set of variables `σ` with at least three
elements (i.e. in every dimension `n ≥ 3`), there is a polynomial map `ℂ^σ → ℂ^σ` whose
Jacobian determinant is the nonzero constant `-2` but which is not injective; so it has no
inverse map at all, polynomial or otherwise. The Jacobian conjecture fails in every dimension
`n ≥ 3`. -/
theorem jacobian_conjecture_false (σ : Type*) [Fintype σ] [DecidableEq σ]
    (hσ : 3 ≤ Fintype.card σ) :
    ∃ H : σ → MvPolynomial σ ℂ, (jacobian H).det = C (-2) ∧ (-2 : ℂ) ≠ 0 ∧
      ¬ Function.Injective (evalMap H) ∧
      ¬ ∃ G : (σ → ℂ) → (σ → ℂ), ∀ a, G (evalMap H a) = a := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card σ = 3 + m := ⟨Fintype.card σ - 3, by omega⟩
  let e : Fin 3 ⊕ Fin m ≃ σ := finSumFinEquiv.trans ((Fintype.equivFinOfCardEq hm).symm)
  obtain ⟨H, hH, a, b, hab, himg⟩ :=
    transport e (F m) (-2) (det_jacobian_F m) (pt₁ m) (pt₂ m) (pt_ne m) (same_image m)
  refine ⟨H, hH, by norm_num, fun hinj => hab (hinj himg), ?_⟩
  rintro ⟨G, hG⟩
  apply hab
  rw [← hG a, ← hG b, himg]

/-- The three-dimensional statement on its own. -/
theorem alpoge_counterexample :
    (jacobian (F 0)).det = C (-2) ∧ pt₁ 0 ≠ pt₂ 0 ∧ evalMap (F 0) (pt₁ 0) = evalMap (F 0) (pt₂ 0) :=
  ⟨det_jacobian_F 0, pt_ne 0, same_image 0⟩

end

end JacobianCounterexample

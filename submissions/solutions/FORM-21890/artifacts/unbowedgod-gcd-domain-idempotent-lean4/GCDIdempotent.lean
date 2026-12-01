import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# An idempotent matrix over a GCD domain that is not diagonalizable

Călugăreanu and Lee asked whether every idempotent matrix over a commutative GCD domain is similar
to a standard diagonal idempotent. Đặng Võ Phúc, "On an open question concerning idempotent matrices
over GCD domains", J. Algebra Appl. (2026), DOI 10.1142/S021949882850106X, answers no, with the
coordinate ring of the real 2-sphere and the idempotent `1 - v vᵗ`. This file proves the same negative
answer. To avoid the unique factorization argument for the sphere, it uses the localization
`R = ℝ[a, b, c]` at `a² + b² + c²` and `1 - v vᵗ / |v|²`.

* `counterexample`: `R` is a UFD, hence a GCD domain, and for every `n ≥ 3` some idempotent `n × n`
  matrix over `R` is similar to no diagonal matrix.
* `question_false`: the question as asked has a negative answer.
* `no_tangent_field`: the hairy ball theorem for the 2-sphere, proved by a winding number.
-/

open Real Matrix

namespace GCDIdempotent

/-! ### The hairy ball theorem, in spherical coordinates -/

/-- The unit vector with spherical coordinates `(θ, φ)`. -/
noncomputable def pt (j : Fin 3) : C(ℝ × ℝ, ℝ) :=
  ![⟨fun p => sin p.1 * cos p.2, by fun_prop⟩, ⟨fun p => sin p.1 * sin p.2, by fun_prop⟩,
    ⟨fun p => cos p.1, by fun_prop⟩] j

lemma pt_zero (p : ℝ × ℝ) : pt 0 p = sin p.1 * cos p.2 := rfl

lemma pt_one (p : ℝ × ℝ) : pt 1 p = sin p.1 * sin p.2 := rfl

lemma pt_two (p : ℝ × ℝ) : pt 2 p = cos p.1 := rfl

lemma exp_const {g : ℝ → ℂ} (hg : Continuous g) (h : ∀ t, Complex.exp (g t) = 1) (s t : ℝ) :
    g s = g t :=
  Complex.isCoveringMap_exp.const_of_comp hg (fun a a' => Subtype.ext (by simp [h])) s t

/-- There is no continuous nowhere zero tangent vector field on the 2-sphere. The field is given
as a function of the spherical coordinates. -/
theorem no_tangent_field (w : Fin 3 → C(ℝ × ℝ, ℝ))
    (hper : ∀ j θ, w j (θ, 2 * π) = w j (θ, 0))
    (h0 : ∀ j φ, w j (0, φ) = w j (0, 0)) (hπ : ∀ j φ, w j (π, φ) = w j (π, 0))
    (htan : ∀ p, ∑ j, pt j p * w j p = 0) (hne : ∀ p, ∃ j, w j p ≠ 0) : False := by
  let U : ℝ × ℝ → ℝ := fun p =>
    cos p.1 * cos p.2 * w 0 p + cos p.1 * sin p.2 * w 1 p - sin p.1 * w 2 p
  let V : ℝ × ℝ → ℝ := fun p => - sin p.2 * w 0 p + cos p.2 * w 1 p
  let u : C(ℝ × ℝ, ℂ) := ⟨fun p => (U p : ℂ) + V p * Complex.I, by fun_prop⟩
  have hu0 : ∀ p, u p ≠ 0 := by
    intro p hp
    have hU : U p = 0 := by simpa [u] using congrArg Complex.re hp
    have hV : V p = 0 := by simpa [u] using congrArg Complex.im hp
    have hT := htan p
    rw [Fin.sum_univ_three, pt_zero, pt_one, pt_two] at hT
    have h1 := sin_sq_add_cos_sq p.1
    have h2 := sin_sq_add_cos_sq p.2
    obtain ⟨j, hj⟩ := hne p
    apply hj
    have e0 : w 0 p = 0 := by
      have : w 0 p = sin p.1 * cos p.2 * (sin p.1 * cos p.2 * w 0 p + sin p.1 * sin p.2 * w 1 p
          + cos p.1 * w 2 p) + cos p.1 * cos p.2 * U p - sin p.2 * V p := by
        simp only [U, V]
        linear_combination (-(cos p.2 ^ 2 * w 0 p + cos p.2 * sin p.2 * w 1 p)) * h1 - w 0 p * h2
      rw [this, hT, hU, hV]; ring
    have e1 : w 1 p = 0 := by
      have : w 1 p = sin p.1 * sin p.2 * (sin p.1 * cos p.2 * w 0 p + sin p.1 * sin p.2 * w 1 p
          + cos p.1 * w 2 p) + cos p.1 * sin p.2 * U p + cos p.2 * V p := by
        simp only [U, V]
        linear_combination (-(cos p.2 * sin p.2 * w 0 p + sin p.2 ^ 2 * w 1 p)) * h1 - w 1 p * h2
      rw [this, hT, hU, hV]; ring
    have e2 : w 2 p = 0 := by
      have : w 2 p = cos p.1 * (sin p.1 * cos p.2 * w 0 p + sin p.1 * sin p.2 * w 1 p
          + cos p.1 * w 2 p) - sin p.1 * U p := by
        simp only [U]
        linear_combination (- w 2 p) * h1
      rw [this, hT, hU]; ring
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts u
    (a₀ := (0, 0)) (e₀ := Complex.log (u (0, 0))) (Complex.exp_log (hu0 _)) (fun a => hu0 a)
  have hexp : ∀ p, Complex.exp (L p) = u p := fun p => congrFun hL p
  -- the winding number of `φ ↦ u (θ, φ)` does not depend on `θ`
  have hwind : L (0, 2 * π) - L (0, 0) = L (π, 2 * π) - L (π, 0) := by
    refine exp_const (g := fun θ => L (θ, 2 * π) - L (θ, 0)) (by fun_prop) (fun θ => ?_) 0 π
    rw [Complex.exp_sub, hexp, hexp, div_eq_one_iff_eq (hu0 _)]
    simp only [u, U, V, ContinuousMap.coe_mk, hper, cos_two_pi, sin_two_pi, cos_zero, sin_zero]
  -- at the north pole it is `-1`
  have hN : L (0, 2 * π) + (2 * π : ℝ) * Complex.I = L (0, 0) := by
    have := exp_const (g := fun φ => L (0, φ) + (φ : ℝ) * Complex.I - L (0, 0)) (by fun_prop)
      (fun φ => by
        rw [Complex.exp_sub, Complex.exp_add, hexp, hexp, div_eq_one_iff_eq (hu0 _),
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have h2 := sin_sq_add_cos_sq φ
        simp only [u, U, V, ContinuousMap.coe_mk, h0 _ φ, cos_zero, sin_zero]
        apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
        · linear_combination (w 0 (0, 0)) * h2
        · linear_combination (w 1 (0, 0)) * h2) (2 * π) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_self] at this
    exact sub_eq_zero.1 this
  -- at the south pole it is `1`
  have hS : L (π, 2 * π) - (2 * π : ℝ) * Complex.I = L (π, 0) := by
    have := exp_const (g := fun φ => L (π, φ) - (φ : ℝ) * Complex.I - L (π, 0)) (by fun_prop)
      (fun φ => by
        rw [Complex.exp_sub, Complex.exp_sub, hexp, hexp, div_eq_one_iff_eq (hu0 _),
          div_eq_iff (Complex.exp_ne_zero _),
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [u, U, V, ContinuousMap.coe_mk, hπ _ φ, cos_zero, sin_zero, cos_pi, sin_pi]
        apply Complex.ext <;> simp <;> ring) (2 * π) 0
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, sub_self] at this
    exact sub_eq_zero.1 this
  have hfin : (4 * π : ℂ) * Complex.I = 0 := by
    push_cast at hN hS
    linear_combination hN - hS - hwind
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at hfin

/-! ### The ring and the idempotent -/

/-- `a² + b² + c²` in `ℝ[a, b, c]`. -/
noncomputable def N : MvPolynomial (Fin 3) ℝ := ∑ j, MvPolynomial.X j ^ 2

/-- The ring `ℝ[a, b, c]` localized at `a² + b² + c²`. -/
abbrev R : Type := Localization.Away N

lemma N_ne_zero : N ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h
  simp [N] at this

lemma powers_le : Submonoid.powers N ≤ nonZeroDivisors (MvPolynomial (Fin 3) ℝ) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors N_ne_zero

instance : IsDomain R := IsLocalization.isDomain_localization powers_le

/-- The inverse of `a² + b² + c²`. -/
noncomputable def Ninv : R := IsLocalization.Away.invSelf N

/-- The generic point `(a, b, c)`. -/
noncomputable def v (j : Fin 3) : R := algebraMap (MvPolynomial (Fin 3) ℝ) R (MvPolynomial.X j)

lemma v_sq : (∑ j, v j * v j) * Ninv = 1 := by
  have : (∑ j, v j * v j) = algebraMap (MvPolynomial (Fin 3) ℝ) R N := by simp [v, N, pow_two]
  rw [this, Ninv, IsLocalization.Away.mul_invSelf]

/-- The orthogonal projection to the tangent plane, `1 - v vᵗ / |v|²`. -/
noncomputable def E₀ : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => (if i = j then 1 else 0) - v i * v j * Ninv

lemma E₀_apply (i j : Fin 3) : E₀ i j = (if i = j then 1 else 0) - v i * v j * Ninv := rfl

/-- `E₀ ⊕ 0`. -/
noncomputable def E (ι : Type) : Matrix (Fin 3 ⊕ ι) (Fin 3 ⊕ ι) R := fromBlocks E₀ 0 0 0

lemma E₀_sq : E₀ * E₀ = E₀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [E₀_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have : ∑ k, v i * v k * Ninv * (v k * v j * Ninv) = v i * v j * Ninv := by
    calc ∑ k, v i * v k * Ninv * (v k * v j * Ninv)
        = v i * v j * Ninv * ((∑ k, v k * v k) * Ninv) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = v i * v j * Ninv := by rw [v_sq, mul_one]
  rw [this]; ring

lemma E_sq (ι : Type) [Fintype ι] : E ι * E ι = E ι := by
  simp [E, fromBlocks_multiply, E₀_sq]

lemma pt_sq : ∑ j, pt j ^ 2 = 1 := by
  ext p
  simp only [Fin.sum_univ_three, ContinuousMap.add_apply, ContinuousMap.pow_apply, pt_zero, pt_one,
    pt_two, ContinuousMap.one_apply]
  linear_combination sin p.1 ^ 2 * sin_sq_add_cos_sq p.2 + sin_sq_add_cos_sq p.1

/-- Restriction of an element of `R` to the unit sphere in spherical coordinates. -/
noncomputable def Φ : R →+* C(ℝ × ℝ, ℝ) :=
  IsLocalization.Away.lift N (g := (MvPolynomial.aeval pt).toRingHom) (by
    have : (MvPolynomial.aeval (R := ℝ) pt) N = 1 := by simpa [N] using pt_sq
    simp [this])

lemma Φ_v (j : Fin 3) : Φ (v j) = pt j := by
  rw [Φ, v, IsLocalization.Away.lift_eq]
  simp

/-- Two evaluations of `R` that agree at the generic point agree. -/
lemma hom_ext (f g : C(ℝ × ℝ, ℝ) →+* ℝ) (hc : ∀ r : ℝ, f (algebraMap ℝ _ r) = g (algebraMap ℝ _ r))
    (hp : ∀ j, f (pt j) = g (pt j)) (x : R) : f (Φ x) = g (Φ x) := by
  have : f.comp Φ = g.comp Φ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers N) ?_
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · have : Φ (algebraMap (MvPolynomial (Fin 3) ℝ) R (MvPolynomial.C r)) = algebraMap ℝ _ r := by
        rw [Φ, IsLocalization.Away.lift_eq]
        simp
      simp only [RingHom.comp_apply, this, hc]
    · have : Φ (algebraMap (MvPolynomial (Fin 3) ℝ) R (MvPolynomial.X j)) = pt j := Φ_v j
      simp only [RingHom.comp_apply, this, hp]
  exact congrArg (fun h : R →+* ℝ => h x) this

/-- Evaluation at a point. -/
def ev (p : ℝ × ℝ) : C(ℝ × ℝ, ℝ) →+* ℝ where
  toFun f := f p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma Φ_eq (p q : ℝ × ℝ) (h : ∀ j, pt j p = pt j q) (x : R) : Φ x p = Φ x q :=
  hom_ext (ev p) (ev q) (fun _ => rfl) h x

/-- There is no unimodular tangent vector over `R`. -/
theorem no_unimodular_tangent (c q : Fin 3 → R) (htan : ∑ j, v j * c j = 0)
    (huni : ∑ j, q j * c j = 1) : False := by
  refine no_tangent_field (fun j => Φ (c j)) (fun j θ => Φ_eq _ _ ?_ _) (fun j φ => Φ_eq _ _ ?_ _)
    (fun j φ => Φ_eq _ _ ?_ _) (fun p => ?_) (fun p => ?_)
  · intro k; fin_cases k <;> simp [pt_zero, pt_one, pt_two]
  · intro k; fin_cases k <;> simp [pt_zero, pt_one, pt_two]
  · intro k; fin_cases k <;> simp [pt_zero, pt_one, pt_two]
  · have := congrArg (fun x => Φ x p) htan
    simpa [map_sum, Φ_v, ContinuousMap.sum_apply] using this
  · by_contra! hcon
    have := congrArg (fun x => Φ x p) huni
    simp [map_sum, ContinuousMap.sum_apply, hcon] at this

/-- `E₀ ⊕ 0` is not similar to a diagonal matrix. -/
theorem E_not_diagonalizable (ι : Type) [Fintype ι] [DecidableEq ι]
    (P Q : Matrix (Fin 3 ⊕ ι) (Fin 3 ⊕ ι) R) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (d : Fin 3 ⊕ ι → R) (h : Q * E ι * P = diagonal d) : False := by
  have hEP : E ι * P = P * diagonal d := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have hEQ : E ι = P * diagonal d * Q := by
    rw [← hEP, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hdd : diagonal d * diagonal d = diagonal d := by
    calc diagonal d * diagonal d = Q * E ι * (P * Q) * E ι * P := by
          rw [← h]; simp only [Matrix.mul_assoc]
      _ = Q * (E ι * E ι) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = diagonal d := by rw [E_sq, h]
  have hd : ∀ i, d i = 0 ∨ d i = 1 := by
    intro i
    have := congrFun (congrFun hdd i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at this
    have h' : d i * (d i - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact .inl h0
    · exact .inr (sub_eq_zero.1 h1)
  obtain ⟨i, hi⟩ : ∃ i, d i = 1 := by
    by_contra! hcon
    have hd0 : d = 0 := funext fun i => (hd i).resolve_right (hcon i)
    have hE0 : E ι = 0 := by rw [hEQ, hd0]; simp
    have : E₀ 0 0 = 0 := congrFun (congrFun hE0 (.inl 0)) (.inl 0)
    have h1 := congrArg (fun x => Φ x (0, 0)) this
    simp [E₀_apply, Φ_v, pt_zero] at h1
  -- the `i`-th column of `P` is fixed by `E`
  have hcol : ∀ k, ∑ l, E ι k l * P l i = P k i := by
    intro k
    have := congrFun (congrFun hEP k) i
    rw [mul_diagonal, hi, mul_one] at this
    exact this
  have hinr : ∀ k, P (.inr k) i = 0 := by
    intro k
    rw [← hcol (.inr k)]
    simp [E, Fintype.sum_sum_type]
  have hinl : ∀ k, v k * ((∑ l, v l * P (.inl l) i) * Ninv) = 0 := by
    intro k
    have := hcol (.inl k)
    simp only [E, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, E₀_apply, sub_mul, ite_mul, one_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    have h2 : ∑ l, v k * v l * Ninv * P (.inl l) i = 0 := by linear_combination -this
    rw [← h2, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have htan : ∑ l, v l * P (.inl l) i = 0 := by
    have : (∑ k, v k * v k) * Ninv * (∑ l, v l * P (.inl l) i) = 0 := by
      calc (∑ k, v k * v k) * Ninv * (∑ l, v l * P (.inl l) i)
          = ∑ k, v k * (v k * ((∑ l, v l * P (.inl l) i) * Ninv)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by simp [hinl]
    rwa [v_sq, one_mul] at this
  refine no_unimodular_tangent (fun l => P (.inl l) i) (fun l => Q i (.inl l)) htan ?_
  have := congrFun (congrFun hQP i) i
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply_eq] at this
  simpa [hinr] using this

/-- **The counterexample.** `R = ℝ[a, b, c]` localized at `a² + b² + c²` is a unique factorization
domain (hence a GCD domain), and for every `n ≥ 3` there is an idempotent `n × n` matrix over `R`
that is not similar to any diagonal matrix. -/
theorem counterexample :
    IsDomain R ∧ UniqueFactorizationMonoid R ∧ Nonempty (GCDMonoid R) ∧
      ∀ n : ℕ, 3 ≤ n → ∃ F : Matrix (Fin n) (Fin n) R, F * F = F ∧
        ∀ (P : GL (Fin n) R) (d : Fin n → R),
          (P⁻¹ : GL (Fin n) R).val * F * P.val ≠ diagonal d := by
  have hufd : UniqueFactorizationMonoid R := inferInstance
  refine ⟨inferInstance, hufd, ⟨UniqueFactorizationMonoid.toGCDMonoid R⟩, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let e : Fin 3 ⊕ Fin m ≃ Fin (3 + m) := finSumFinEquiv
  refine ⟨(E (Fin m)).submatrix e.symm e.symm, ?_, ?_⟩
  · rw [submatrix_mul_equiv, E_sq]
  · intro P d h
    refine E_not_diagonalizable (Fin m) (P.val.submatrix e e)
      ((P⁻¹ : GL (Fin (3 + m)) R).val.submatrix e e) ?_ ?_ (d ∘ e) ?_
    · rw [submatrix_mul_equiv, ← Units.val_mul, inv_mul_cancel, Units.val_one, submatrix_one_equiv]
    · rw [submatrix_mul_equiv, ← Units.val_mul, mul_inv_cancel, Units.val_one, submatrix_one_equiv]
    · have h' := congrArg (fun M => M.submatrix e e) h
      simp only [submatrix_diagonal_equiv] at h'
      rw [← h', ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e,
        submatrix_submatrix]
      simp

/-- Negative answer to the question whether every idempotent matrix over a commutative GCD domain is
similar to a standard diagonal idempotent `diag(1, …, 1, 0, …, 0)`. -/
theorem question_false :
    ¬ ∀ (A : Type) [CommRing A] [IsDomain A], Nonempty (GCDMonoid A) →
      ∀ (n : ℕ) (F : Matrix (Fin n) (Fin n) A), F * F = F →
        ∃ (P : GL (Fin n) A) (r : ℕ),
          (P⁻¹ : GL (Fin n) A).val * F * P.val = diagonal fun i => if i.val < r then 1 else 0 := by
  intro h
  obtain ⟨_, _, hg, hF⟩ := counterexample
  obtain ⟨F, hFF, hP⟩ := hF 3 le_rfl
  obtain ⟨P, r, hPr⟩ := h R hg 3 F hFF
  exact hP P _ hPr

end GCDIdempotent

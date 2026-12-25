import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-step (or more) homogeneous geodesics do not reduce to two-step ones

Source: A. Arvanitoyeorgos, "Homogeneous manifolds whose geodesics are orbits. Recent results and
some open problems", Irish Math. Soc. Bulletin 79 (2017), Section 10 (Section 9 in
arXiv:1706.09618): "We conjecture that a search for three-step (or more) homogeneous geodesics
reduces to two-step homogeneous geodesics."

The group is `G = SU(2)^n`, acting on `M = (S^3)^n` (product of round spheres, inside `H^n`) by
`(p . x)_i = p_i x_i p_{i-1}^{-1}` with `p_{-1} = 1`. The action is isometric and simply
transitive. Every vector tangent to `M` at `o = (1, ..., 1)` is the initial velocity of an `n`-step geodesic,
and some geodesic through `o` is not an `m`-step homogeneous geodesic for any `m < n`.
The main theorems are `exists_strict_step_geodesic`, `stepReduces_iff` and `conjecture_false`.
-/

open Set Filter Topology

namespace StepGeodesic

/-! ## Definitions

A compact homogeneous Riemannian manifold is represented as an orbit `M = G o` of a compact
connected group `G` of linear isometries of a Euclidean space `E`, with the metric induced by `E`.
-/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `φ` is a one-parameter subgroup of `G`, i.e. a continuous homomorphism `ℝ → G`. -/
structure IsOneParam (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (φ : ℝ → E ≃ₗᵢ[ℝ] E) : Prop where
  mem : ∀ t, φ t ∈ G
  map_add : ∀ s t, φ (s + t) = φ s * φ t
  continuous : ∀ v, Continuous fun t => φ t v

/-- `γ t = φ₁ t ⋯ φₖ t • o` for `k` one-parameter subgroups of `G`, i.e.
`γ t = exp (t X₁) ⋯ exp (t Xₖ) • o` with `Xᵢ` in the Lie algebra of `G`. -/
def IsStepCurve (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (o : E) (k : ℕ) (γ : ℝ → E) : Prop :=
  ∃ L : List (ℝ → E ≃ₗᵢ[ℝ] E), L.length = k ∧ (∀ φ ∈ L, IsOneParam G φ) ∧
    ∀ t, γ t = (L.map fun φ => φ t).prod o

/-- The tangent space at `x` of the orbit of `x` under `G`: velocities at `0` of the orbits of
one-parameter subgroups. -/
def tangent (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (x : E) : Set E :=
  {v | ∃ φ, IsOneParam G φ ∧ v = deriv (fun t => φ t x) 0}

/-- `γ` is a geodesic of the orbit `G o` with the induced metric: a smooth curve in the orbit whose
acceleration in `E` is everywhere normal to the orbit. -/
structure IsGeodesic (G : Subgroup (E ≃ₗᵢ[ℝ] E)) (o : E) (γ : ℝ → E) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  mem : ∀ t, ∃ g ∈ G, γ t = g o
  normal : ∀ t, ∀ v ∈ tangent G (γ t), inner ℝ (deriv (deriv γ) t) v = 0

/-- `G` is compact and connected (for the topology of linear operators). -/
def IsCompactConnected (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : Prop :=
  IsCompact {A : E →L[ℝ] E | ∃ g ∈ G, ∀ v, A v = g v} ∧
    IsConnected {A : E →L[ℝ] E | ∃ g ∈ G, ∀ v, A v = g v}

end Defs

/-- "Every `k`-step homogeneous geodesic is an `m`-step homogeneous geodesic", for all orbits of
compact connected groups. The conjecture of the source is `StepReduces k 2` for `k ≥ 3`. -/
def StepReduces (k m : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)), IsCompactConnected G → ∀ (o : E) (γ : ℝ → E),
    IsGeodesic G o γ → IsStepCurve G o k γ → IsStepCurve G o m γ

/-! ## Trigonometric polynomials with coefficients in a complex algebra -/

section Freq

/-- The character `t ↦ exp (i ω t)`. -/
noncomputable def ex (ω t : ℝ) : ℂ := Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)

lemma ex_add (ω ω' t : ℝ) : ex (ω + ω') t = ex ω t * ex ω' t := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `ex ω` as a monoid homomorphism. -/
noncomputable def exHom (ω : ℝ) : Multiplicative ℝ →* ℂ where
  toFun t := ex ω t.toAdd
  map_one' := by simp [ex]
  map_mul' s t := by
    rw [ex, ex, ex, ← Complex.exp_add]; congr 1; rw [toAdd_mul]; push_cast; ring

lemma exHom_injective : Function.Injective exHom := by
  intro ω ω' h
  by_contra hne
  have hd : ω - ω' ≠ 0 := sub_ne_zero.2 hne
  have h1 : ex ω (Real.pi / (ω - ω')) = ex ω' (Real.pi / (ω - ω')) :=
    DFunLike.congr_fun h (Multiplicative.ofAdd (Real.pi / (ω - ω')))
  have h2 : ex ω (Real.pi / (ω - ω')) =
      ex (ω - ω') (Real.pi / (ω - ω')) * ex ω' (Real.pi / (ω - ω')) := by
    rw [← ex_add, sub_add_cancel]
  have h3 : ex (ω - ω') (Real.pi / (ω - ω')) = -1 := by
    rw [ex, mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
  rw [h2, h3] at h1
  have h4 : ex ω' (Real.pi / (ω - ω')) ≠ 0 := Complex.exp_ne_zero _
  apply h4
  linear_combination (-1 / 2 : ℂ) * h1

variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma coeff_eq_zero {S : Finset ℝ} {c : ℝ → A} (h : ∀ t, ∑ ω ∈ S, ex ω t • c ω = 0) :
    ∀ ω ∈ S, c ω = 0 := by
  intro ω hω
  have hli : LinearIndependent ℂ fun ω : ℝ => (exHom ω : Multiplicative ℝ → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp exHom exHom_injective
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  refine linearIndependent_iff'.1 hli S (fun ω => f (c ω)) ?_ ω hω
  funext t
  have h1 := congrArg f (h t.toAdd)
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_apply, Pi.zero_apply, ← h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- `f` is a trigonometric polynomial with at most `d` frequencies. -/
def HasFreq (d : ℕ) (f : ℝ → A) : Prop :=
  ∃ (Ω : Finset ℝ) (F : ℝ → A), Ω.card ≤ d ∧ ∀ t, f t = ∑ ω ∈ Ω, ex ω t • F ω

lemma hasFreq_one : HasFreq 1 (fun _ => (1 : A)) :=
  ⟨{0}, fun _ => 1, by simp, fun t => by simp [ex]⟩

lemma HasFreq.mul {d e : ℕ} {f g : ℝ → A} (hf : HasFreq d f) (hg : HasFreq e g) :
    HasFreq (d * e) (fun t => f t * g t) := by
  classical
  obtain ⟨Ω, F, hΩ, hF⟩ := hf
  obtain ⟨Ω', F', hΩ', hF'⟩ := hg
  refine ⟨(Ω ×ˢ Ω').image fun p => p.1 + p.2,
    fun ν => ∑ p ∈ (Ω ×ˢ Ω') with p.1 + p.2 = ν, F p.1 * F' p.2, ?_, fun t => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul hΩ hΩ'
  · change f t * g t = _
    rw [hF, hF', Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (t := (Ω ×ˢ Ω').image fun p => p.1 + p.2)
        (g := fun p => p.1 + p.2) (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_filter.1 hp).2, ex_add, smul_mul_smul_comm]

/-- The factor `cos x + sin x J`. -/
noncomputable def rot (J : A) (x : ℝ) : A :=
  ((Real.cos x : ℝ) : ℂ) • (1 : A) + ((Real.sin x : ℝ) : ℂ) • J

/-- The spectral projections of `J`. -/
noncomputable def pr (J : A) (ε : ℂ) : A := (1 / 2 : ℂ) • (1 - (ε * Complex.I) • J)

lemma rot_eq (J : A) (a t : ℝ) :
    rot J (t * a) = ex a t • pr J 1 + ex (-a) t • pr J (-1) := by
  have h1 : ex a t = ((Real.cos (t * a) : ℝ) : ℂ) + ((Real.sin (t * a) : ℝ) : ℂ) * Complex.I := by
    rw [ex, Complex.exp_mul_I, mul_comm a t]; simp
  have h2 : ex (-a) t =
      ((Real.cos (t * a) : ℝ) : ℂ) - ((Real.sin (t * a) : ℝ) : ℂ) * Complex.I := by
    rw [ex, Complex.exp_mul_I, neg_mul, mul_comm a t]
    simp [sub_eq_add_neg]
  rw [rot, pr, pr, h1, h2]
  set c := ((Real.cos (t * a) : ℝ) : ℂ)
  set s := ((Real.sin (t * a) : ℝ) : ℂ)
  match_scalars
  · ring
  · linear_combination s * Complex.I_mul_I

lemma hasFreq_rot (J : A) (a : ℝ) : HasFreq 2 (fun t => rot J (t * a)) := by
  classical
  by_cases ha : a = 0
  · refine ⟨{0}, fun _ => 1, by simp, fun t => ?_⟩
    simp [ha, rot, ex]
  · have hne : a ≠ -a := fun h => ha (by linarith)
    refine ⟨{a, -a}, fun ν => if ν = a then pr J 1 else pr J (-1), Finset.card_le_two, fun t => ?_⟩
    change rot J (t * a) = _
    rw [Finset.sum_pair hne, rot_eq]
    simp [hne.symm]

lemma eq_zero_of_anticomm {J K X : A} {c d : ℂ} (hJK : J * K = -(K * J)) (hc : c ≠ 0)
    (hd : d ≠ 0) (hJ : J * X = c • X) (hK : K * X = d • X) : X = 0 := by
  have h1 : J * K * X = (d * c) • X := by rw [mul_assoc, hK, mul_smul_comm, hJ, smul_smul]
  have h2 : K * J * X = (c * d) • X := by rw [mul_assoc, hJ, mul_smul_comm, hK, smul_smul]
  rw [hJK, neg_mul, h2, mul_comm d c, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left
    (mul_ne_zero two_ne_zero (mul_ne_zero hc hd))

lemma mul_pr {J : A} (hJ : J * J = -1) (X : A) {ε : ℂ} (hε : ε * ε = 1) :
    J * (pr J ε * X) = (ε * Complex.I) • (pr J ε * X) := by
  rw [← mul_assoc, ← smul_mul_assoc]
  congr 1
  rw [pr, mul_smul_comm, smul_comm (ε * Complex.I)]
  congr 1
  rw [mul_sub, mul_one, mul_smul_comm, hJ, smul_sub, smul_smul]
  have : ε * Complex.I * (ε * Complex.I) = -1 := by
    linear_combination (Complex.I * Complex.I) * hε + Complex.I_mul_I
  rw [this, smul_neg, sub_neg_eq_add, neg_one_smul, sub_neg_eq_add, add_comm]

lemma pr_mul_ne_zero {J X : A} {ε : ℂ} (hε : ε * ε = 1)
    (h : J * X ≠ (-(ε * Complex.I)) • X) : pr J ε * X ≠ 0 := by
  intro h0
  apply h
  rw [pr, smul_mul_assoc, smul_eq_zero] at h0
  have h1 := h0.resolve_left (by norm_num)
  rw [sub_mul, one_mul, smul_mul_assoc, sub_eq_zero] at h1
  have h2 : (-(ε * Complex.I)) • X = (-(ε * Complex.I) * (ε * Complex.I)) • (J * X) := by
    rw [← smul_smul, ← h1]
  have h3 : -(ε * Complex.I) * (ε * Complex.I) = 1 := by
    linear_combination (-(Complex.I * Complex.I)) * hε - Complex.I_mul_I
  rw [h2, h3, one_smul]

/-- `f` has exactly `2 ^ n` frequencies, all in `(-a, a)`, and no coefficient is an eigenvector
of `J`. -/
def Good (J : A) (a : ℝ) (n : ℕ) (f : ℝ → A) : Prop :=
  ∃ (Ω : Finset ℝ) (F : ℝ → A), Ω.card = 2 ^ n ∧ (∀ ω ∈ Ω, |ω| < a) ∧
    (∀ ω ∈ Ω, J * F ω ≠ Complex.I • F ω ∧ J * F ω ≠ (-Complex.I) • F ω) ∧
    ∀ t, f t = ∑ ω ∈ Ω, ex ω t • F ω

lemma Good.step {J K : A} {a : ℝ} {n : ℕ} {f : ℝ → A} (hf : Good J a n f) (hJ : J * J = -1)
    (hJK : J * K = -(K * J)) : Good K (2 * a) (n + 1) (fun t => rot J (t * a) * f t) := by
  classical
  obtain ⟨Ω, F, hcard, hlt, hne, hF⟩ := hf
  have hp : ∀ ω ∈ Ω, 0 < ω + a := fun ω h => by linarith [(abs_lt.1 (hlt ω h)).1]
  have hm : ∀ ω ∈ Ω, ¬ 0 < ω - a := fun ω h => by linarith [(abs_lt.1 (hlt ω h)).2]
  have hdis : Disjoint (Ω.image (· + a)) (Ω.image (· - a)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨ω', hω', h⟩ := Finset.mem_image.1 hx'
    exact hm ω' hω' (by rw [show ω' - a = ω + a from h]; exact hp ω hω)
  have hone : (1 : ℂ) * 1 = 1 := one_mul 1
  have hnone : (-1 : ℂ) * -1 = 1 := by norm_num
  have hbad : ∀ (ε : ℂ), ε * ε = 1 → ∀ ω, J * F ω ≠ (-(ε * Complex.I)) • F ω →
      K * (pr J ε * F ω) ≠ Complex.I • (pr J ε * F ω) ∧
      K * (pr J ε * F ω) ≠ (-Complex.I) • (pr J ε * F ω) := by
    intro ε hε ω h
    have hε0 : ε ≠ 0 := fun h0 => by rw [h0] at hε; norm_num at hε
    have hnz := pr_mul_ne_zero hε h
    have hJX := mul_pr hJ (F ω) hε
    exact ⟨fun h1 => hnz (eq_zero_of_anticomm hJK (mul_ne_zero hε0 Complex.I_ne_zero)
        Complex.I_ne_zero hJX h1),
      fun h1 => hnz (eq_zero_of_anticomm hJK (mul_ne_zero hε0 Complex.I_ne_zero)
        (neg_ne_zero.2 Complex.I_ne_zero) hJX h1)⟩
  refine ⟨Ω.image (· + a) ∪ Ω.image (· - a),
    fun ν => if 0 < ν then pr J 1 * F (ν - a) else pr J (-1) * F (ν + a), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (add_left_injective a),
      Finset.card_image_of_injective _ (sub_left_injective), hcard, pow_succ]
    ring
  · intro ν hν
    rcases Finset.mem_union.1 hν with h | h <;> obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 h <;>
      have := abs_lt.1 (hlt ω hω) <;> rw [abs_lt] <;> constructor <;> linarith
  · intro ν hν
    rcases Finset.mem_union.1 hν with h | h
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 h
      simp only [hp ω hω, ite_true, add_sub_cancel_right]
      exact hbad 1 hone ω (by rw [one_mul]; exact (hne ω hω).2)
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 h
      simp only [hm ω hω, ite_false, sub_add_cancel]
      exact hbad (-1) hnone ω (by rw [neg_one_mul, neg_neg]; exact (hne ω hω).1)
  · intro t
    change rot J (t * a) * f t = _
    rw [Finset.sum_union hdis, Finset.sum_image fun x _ y _ h => add_left_injective a h,
      Finset.sum_image fun x _ y _ h => sub_left_injective h, hF, rot_eq, add_mul,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ω hω => ?_
      rw [smul_mul_smul_comm, ← ex_add, add_comm a ω]
      simp only [hp ω hω, ite_true, add_sub_cancel_right]
    · refine Finset.sum_congr rfl fun ω hω => ?_
      rw [smul_mul_smul_comm, ← ex_add, add_comm (-a) ω, ← sub_eq_add_neg]
      simp only [hm ω hω, ite_false, sub_add_cancel]

/-- A function with `2 ^ n` genuine frequencies cannot be written with fewer. -/
lemma Good.le {J : A} {a : ℝ} {n d : ℕ} {f : ℝ → A} (hf : Good J a n f) (hd : HasFreq d f) :
    2 ^ n ≤ d := by
  classical
  obtain ⟨Ω, F, hcard, -, hne, hF⟩ := hf
  obtain ⟨Ω', F', hcard', hF'⟩ := hd
  rw [← hcard]
  refine (Finset.card_le_card fun ω hω => ?_).trans hcard'
  by_contra hω'
  have key := coeff_eq_zero (S := Ω ∪ Ω')
    (c := fun ω => (if ω ∈ Ω then F ω else 0) - (if ω ∈ Ω' then F' ω else 0)) (fun t => by
      simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right, ← hF, ← hF', sub_self])
    ω (Finset.mem_union_left _ hω)
  simp only [hω, hω', ite_true, ite_false, sub_zero] at key
  exact (hne ω hω).1 (by rw [key, mul_zero, smul_zero])

end Freq

/-! ## One-parameter groups of unit quaternions -/

section Quat

/-- The quaternions. -/
abbrev H := Quaternion ℝ

/-- Quaternions with complex coefficients. -/
abbrev HC := Quaternion ℂ

/-- The inclusion of the quaternions in the complexified quaternions. -/
noncomputable def emb : H →+* HC where
  toFun q := ⟨(q.re : ℂ), (q.imI : ℂ), (q.imJ : ℂ), (q.imK : ℂ)⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_mul' p q := by ext <;> simp [sub_eq_add_neg]

lemma emb_smul (r : ℝ) (q : H) : emb (r • q) = (r : ℂ) • emb q := by
  ext <;> simp [emb]

/-- The unit quaternion `i`. -/
def qi : H := ⟨0, 1, 0, 0⟩

/-- The unit quaternion `j`. -/
def qj : H := ⟨0, 0, 1, 0⟩

lemma norm_eq_one_of {J : H} (h : Quaternion.normSq J = 1) : ‖J‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg J]

lemma norm_qi : ‖qi‖ = 1 := norm_eq_one_of (by simp [Quaternion.normSq_def', qi])

lemma norm_qj : ‖qj‖ = 1 := norm_eq_one_of (by simp [Quaternion.normSq_def', qj])

lemma exp_smul_unit {J : H} (hre : J.re = 0) (hJ : ‖J‖ = 1) (x : ℝ) :
    NormedSpace.exp (x • J) = ((Real.cos x : ℝ) : H) + Real.sin x • J := by
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hre]), norm_smul, hJ, mul_one, Real.norm_eq_abs,
    Real.cos_abs, smul_smul]
  congr 2
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_neg h, Real.sin_neg, neg_div_neg_eq, div_mul_cancel₀ _ h.ne]
  · simp [h]
  · rw [abs_of_pos h, div_mul_cancel₀ _ h.ne']

lemma emb_exp_smul_unit {J : H} (hre : J.re = 0) (hJ : ‖J‖ = 1) (x : ℝ) :
    emb (NormedSpace.exp (x • J)) = rot (emb J) x := by
  rw [exp_smul_unit hre hJ, map_add, emb_smul, rot]
  congr 1
  ext <;> simp [emb]

lemma hasFreq_exp {u : H} (hu : u.re = 0) :
    HasFreq 2 (fun t : ℝ => emb (NormedSpace.exp (t • u))) := by
  by_cases h : u = 0
  · have e : (fun t : ℝ => emb (NormedSpace.exp (t • u))) = fun t : ℝ => rot (emb qi) (t * 0) := by
      funext t
      simp [h, rot, NormedSpace.exp_zero]
    rw [e]; exact hasFreq_rot _ _
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h
    have e : (fun t : ℝ => emb (NormedSpace.exp (t • u))) =
        fun t : ℝ => rot (emb (‖u‖⁻¹ • u)) (t * ‖u‖) := by
      funext t
      rw [← emb_exp_smul_unit (by simp [hu]) (by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn]), smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    rw [e]; exact hasFreq_rot _ _

lemma norm_exp_of_re {u : H} (hu : u.re = 0) : ‖NormedSpace.exp u‖ = 1 := by
  rw [Quaternion.norm_exp, hu, NormedSpace.exp_zero, norm_one]

lemma exp_add_smul (s t : ℝ) (u : H) :
    NormedSpace.exp ((s + t) • u) = NormedSpace.exp (s • u) * NormedSpace.exp (t • u) := by
  let +nondep : NormedAlgebra ℚ H := .restrictScalars ℚ ℝ H
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl u).smul_left s).smul_right t)

lemma hasDerivAt_exp_smul (u : H) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • u)) (NormedSpace.exp (t • u) * u) t :=
  hasDerivAt_exp_smul_const u t

/-- A continuous one-parameter group of unit quaternions is `t ↦ exp (t u)` with `u` pure. -/
lemma exists_exp_of_hom {q : ℝ → H} (hc : Continuous q) (hm : ∀ s t, q (s + t) = q s * q t)
    (hn : ∀ t, ‖q t‖ = 1) : ∃ u : H, u.re = 0 ∧ ∀ t, q t = NormedSpace.exp (t • u) := by
  have hne : ∀ t, q t ≠ 0 := fun t h => by have := hn t; rw [h, norm_zero] at this; norm_num at this
  have h0 : q 0 = 1 := by
    have h1 := hm 0 0
    rw [add_zero] at h1
    exact (mul_eq_left₀ (hne 0)).1 h1.symm
  set F : ℝ → H := fun t => ∫ s in (0 : ℝ)..t, q s with hFdef
  have hF : ∀ t, HasDerivAt F (q t) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨δ, hδ⟩ : ∃ δ, F δ ≠ 0 := (((hF 0).eventually_ne (hne 0) (c := 0)).exists)
  have key : ∀ t, q t = (F (t + δ) - F t) * (F δ)⁻¹ := by
    intro t
    have hi := fun a b => hc.intervalIntegrable (μ := MeasureTheory.volume) a b
    have h1 : q t * F δ = ∫ s in (0 : ℝ)..δ, q t * q s :=
      ((ContinuousLinearMap.mul ℝ H (q t)).intervalIntegral_comp_comm (hi 0 δ)).symm
    have h2 : ∫ s in (0 : ℝ)..δ, q t * q s = ∫ s in (0 : ℝ)..δ, q (t + s) :=
      intervalIntegral.integral_congr fun s _ => (hm t s).symm
    rw [h2, intervalIntegral.integral_comp_add_left, add_zero] at h1
    have h3 : F (t + δ) - F t = ∫ s in t..t + δ, q s :=
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
    rw [h3, ← h1, mul_assoc, mul_inv_cancel₀ hδ, mul_one]
  have hd : DifferentiableAt ℝ q 0 := by
    have h1 : q = fun t => (F (t + δ) - F t) * (F δ)⁻¹ := funext key
    rw [h1]
    exact ((((hF (0 + δ)).comp_add_const 0 δ).sub (hF 0)).mul_const _).differentiableAt
  obtain ⟨u, hu⟩ : ∃ u, HasDerivAt q u 0 := ⟨_, hd.hasDerivAt⟩
  have hder : ∀ t, HasDerivAt q (q t * u) t := by
    intro t
    have h1 : HasDerivAt (fun s => q t * q (s - t)) (q t * u) t := by
      have h2 : HasDerivAt q u (t - t) := by rw [sub_self]; exact hu
      exact (h2.comp_sub_const t t).const_mul (q t)
    have h3 : (fun s => q t * q (s - t)) = q := by
      funext s; rw [← hm, add_sub_cancel]
    rwa [h3] at h1
  have hconst : ∀ t, q t * NormedSpace.exp (t • (-u)) = 1 := by
    have hd0 : ∀ t, HasDerivAt (fun t => q t * NormedSpace.exp (t • (-u))) 0 t := by
      intro t
      have h1 := (hder t).mul (hasDerivAt_exp_smul_const' (-u) t)
      convert h1 using 1
      rw [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
    intro t
    have h1 := is_const_of_deriv_eq_zero (fun t => (hd0 t).differentiableAt)
      (fun t => (hd0 t).deriv) t 0
    rw [h1, h0, zero_smul, NormedSpace.exp_zero, one_mul]
  have hexp : ∀ t, q t = NormedSpace.exp (t • u) := by
    intro t
    have h1 : NormedSpace.exp (t • (-u)) * NormedSpace.exp (t • u) = 1 := by
      rw [smul_neg, ← neg_smul, ← exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    rw [← mul_one (q t), ← h1, ← mul_assoc, hconst, one_mul]
  refine ⟨u, ?_, hexp⟩
  have h1 := hn 1
  rw [hexp, one_smul, Quaternion.norm_exp, Real.norm_eq_abs, ← Real.exp_eq_exp_ℝ, Real.abs_exp,
    Real.exp_eq_one_iff] at h1
  exact h1

end Quat

/-! ## The homogeneous space `(S³)ⁿ` -/

section Space

variable {n : ℕ}

/-- The group of unit quaternions. -/
noncomputable abbrev S3 := Metric.sphere (0 : H) 1

/-- The Euclidean space `ℍⁿ`. -/
abbrev EE (n : ℕ) := PiLp 2 fun _ : Fin n => H

lemma S3.ne_zero (a : S3) : (a : H) ≠ 0 := ne_zero_of_mem_unit_sphere a

lemma S3.norm (a : S3) : ‖(a : H)‖ = 1 := by simp

/-- The isometry `x ↦ a x b⁻¹` of `ℍ`. -/
noncomputable def twist (a b : S3) : H ≃ₗᵢ[ℝ] H where
  toFun x := a * x * (b : H)⁻¹
  invFun x := (a : H)⁻¹ * x * b
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by simp
  left_inv x := by
    change (a : H)⁻¹ * (a * x * (b : H)⁻¹) * b = x
    rw [mul_assoc (a : H), inv_mul_cancel_left₀ (S3.ne_zero a), inv_mul_cancel_right₀ (S3.ne_zero b)]
  right_inv x := by
    change (a : H) * ((a : H)⁻¹ * x * b) * (b : H)⁻¹ = x
    rw [mul_assoc (a : H)⁻¹, mul_inv_cancel_left₀ (S3.ne_zero a), mul_inv_cancel_right₀ (S3.ne_zero b)]
  norm_map' x := by
    change ‖(a : H) * x * (b : H)⁻¹‖ = ‖x‖
    rw [norm_mul, norm_mul, norm_inv, S3.norm, S3.norm]; simp

/-- The entry of index `k - 1` of `p`, and `1` outside the range. -/
noncomputable def pe (p : Fin n → S3) : ℕ → S3
  | 0 => 1
  | k + 1 => if h : k < n then p ⟨k, h⟩ else 1

lemma pe_mul (p q : Fin n → S3) (k : ℕ) : pe (p * q) k = pe p k * pe q k := by
  cases k with
  | zero => exact (one_mul 1).symm
  | succ k => by_cases h : k < n <;> simp [pe, h]

/-- The action of `(S³)ⁿ` on `ℍⁿ`: `(p • x)ᵢ = pᵢ xᵢ pᵢ₋₁⁻¹` with `p₋₁ = 1`. -/
noncomputable def act (p : Fin n → S3) : EE n ≃ₗᵢ[ℝ] EE n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => twist (p i) (pe p i.val)

lemma act_apply (p : Fin n → S3) (x : EE n) (i : Fin n) :
    act p x i = (p i : H) * x i * (pe p i.val : H)⁻¹ := rfl

/-- The action as a homomorphism. -/
noncomputable def rho (n : ℕ) : (Fin n → S3) →* (EE n ≃ₗᵢ[ℝ] EE n) where
  toFun := act
  map_one' := by
    ext x i : 2
    rw [act_apply]
    have : pe (1 : Fin n → S3) i.val = 1 := by
      cases h : i.val with
      | zero => rfl
      | succ k => simp [pe]
    rw [this]
    simp
  map_mul' p q := by
    ext x i : 2
    change act (p * q) x i = act p (act q x) i
    rw [act_apply, act_apply, act_apply, pe_mul, Pi.mul_apply, Metric.unitSphere.coe_mul,
      Metric.unitSphere.coe_mul, mul_inv_rev]
    simp only [mul_assoc]

/-- The group `G = (S³)ⁿ` of isometries. -/
noncomputable def GG (n : ℕ) : Subgroup (EE n ≃ₗᵢ[ℝ] EE n) := (rho n).range

/-- The base point `o = (1, …, 1)`. -/
noncomputable def oo (n : ℕ) : EE n := WithLp.toLp 2 fun _ => 1

lemma continuous_act (x : EE n) (i : Fin n) : Continuous fun p : Fin n → S3 => act p x i := by
  have h1 : Continuous fun p : Fin n → S3 => (p i : H) :=
    continuous_subtype_val.comp (continuous_apply i)
  have h2 : Continuous fun p : Fin n → S3 => (pe p i.val : H) := by
    cases i.val with
    | zero => exact continuous_const
    | succ k =>
      by_cases h : k < n
      · simp only [pe, h, dite_true]
        exact continuous_subtype_val.comp (continuous_apply _)
      · simp only [pe, h, dite_false]
        exact continuous_const
  exact (h1.mul continuous_const).mul (h2.inv₀ fun p => S3.ne_zero _)

lemma continuous_of_components {X : Type*} [TopologicalSpace X] {f : X → EE n}
    (h : ∀ i, Continuous fun x => f x i) : Continuous f :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => H).symm.continuous.comp (continuous_pi h)

theorem isCompactConnected_GG : IsCompactConnected (GG n) := by
  have hset : {A : EE n →L[ℝ] EE n | ∃ g ∈ GG n, ∀ v, A v = g v} =
      range fun p : Fin n → S3 => ((act p).toContinuousLinearEquiv : EE n →L[ℝ] EE n) := by
    ext A
    constructor
    · rintro ⟨g, ⟨p, rfl⟩, h⟩
      exact ⟨p, ContinuousLinearMap.ext fun v => (h v).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨act p, ⟨p, rfl⟩, fun v => rfl⟩
  have hc : Continuous fun p : Fin n → S3 =>
      ((act p).toContinuousLinearEquiv : EE n →L[ℝ] EE n) :=
    continuous_clm_apply.2 fun x => continuous_of_components fun i => continuous_act x i
  have : ConnectedSpace S3 := by
    rw [← isConnected_iff_connectedSpace]
    refine isConnected_sphere ?_ _ zero_le_one
    rw [Quaternion.rank_eq_four]
    norm_num
  rw [IsCompactConnected, hset]
  exact ⟨isCompact_range hc, isConnected_range hc⟩

/-- The action is effective: `G` is isomorphic to `(S³)ⁿ`. -/
theorem rho_injective : Function.Injective (rho n) := by
  intro p q h
  have key : ∀ k, pe p k = pe q k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases hk : k < n
      · have h1 : act p (oo n) ⟨k, hk⟩ = act q (oo n) ⟨k, hk⟩ := by
          have : act p = act q := h
          rw [this]
        rw [act_apply, act_apply] at h1
        simp only [ih] at h1
        have h2 := mul_right_cancel₀ (inv_ne_zero (S3.ne_zero _)) h1
        have h3 : (oo n) ⟨k, hk⟩ = 1 := rfl
        rw [h3, mul_one, mul_one] at h2
        simpa [pe, hk] using Subtype.ext h2
      · simp [pe, hk]
  funext i
  have := key (i.val + 1)
  simpa [pe] using this

/-- `G` acts transitively on `(S³)ⁿ`: the orbit of `o` is the set of vectors with unit
components. -/
theorem orbit_eq (x : EE n) : (∃ g ∈ GG n, x = g (oo n)) ↔ ∀ i, ‖x i‖ = 1 := by
  constructor
  · rintro ⟨g, ⟨p, rfl⟩, rfl⟩ i
    change ‖act p (oo n) i‖ = 1
    rw [act_apply, norm_mul, norm_mul, norm_inv, S3.norm, S3.norm]
    have : (oo n) i = 1 := rfl
    simp [this]
  · intro hx
    -- `pᵢ = xᵢ xᵢ₋₁ ⋯ x₀`
    let y : ℕ → S3 := fun k => if h : k < n then ⟨x ⟨k, h⟩, by simp [hx]⟩ else 1
    let P : ℕ → S3 := fun k => Nat.rec 1 (fun k a => y k * a) k
    have hP : ∀ k, P (k + 1) = y k * P k := fun k => rfl
    refine ⟨act fun i => P (i.val + 1), ⟨_, rfl⟩, ?_⟩
    ext i : 1
    rw [act_apply]
    have h1 : pe (fun i : Fin n => P (i.val + 1)) i.val = P i.val := by
      cases h : i.val with
      | zero => rfl
      | succ k =>
        have hk : k < n := by omega
        simp [pe, hk]
    have h2 : (oo n) i = 1 := rfl
    have h3 : y i.val = ⟨x i, by simp [hx]⟩ := by simp [y]
    rw [h1, h2, hP, h3, Metric.unitSphere.coe_mul, mul_one, mul_assoc,
      mul_inv_cancel₀ (S3.ne_zero _), mul_one]

/-! ### Products of components: an invariant of step curves -/

/-- The product `xₖ₋₁ ⋯ x₁ x₀` of the first `k` components. -/
noncomputable def pu (x : EE n) : ℕ → H
  | 0 => 1
  | k + 1 => (if h : k < n then x ⟨k, h⟩ else 1) * pu x k

lemma pu_act (p : Fin n → S3) (x : EE n) (k : ℕ) (hk : k ≤ n) :
    pu (act p x) k = pe p k * pu x k := by
  induction k with
  | zero => simp [pu, pe]
  | succ k ih =>
    have h : k < n := hk
    have e : pe p (k + 1) = p ⟨k, h⟩ := by simp [pe, h]
    rw [pu, pu, ih h.le, e]
    simp only [h, dite_true]
    rw [act_apply, mul_assoc, inv_mul_cancel_left₀ (S3.ne_zero _), mul_assoc]

lemma pu_oo (k : ℕ) : pu (oo n) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pu, ih, mul_one]
    split_ifs
    · rfl
    · rfl

lemma continuous_pu (k : ℕ) : Continuous fun x : EE n => pu x k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    by_cases h : k < n
    · simp only [pu, h, dite_true]
      exact (PiLp.continuous_apply 2 (fun _ : Fin n => H) ⟨k, h⟩).mul ih
    · simp only [pu, h, dite_false]
      exact continuous_const.mul ih

/-- Along a one-parameter subgroup of `G` the top product moves by `exp (t u)`. -/
lemma exists_exp_of_isOneParam {φ : ℝ → EE n ≃ₗᵢ[ℝ] EE n} (hφ : IsOneParam (GG n) φ) :
    ∃ u : H, u.re = 0 ∧ ∀ t x, pu (φ t x) n = NormedSpace.exp (t • u) * pu x n := by
  choose p hp using hφ.mem
  have h1 : ∀ t x, pu (φ t x) n = (pe (p t) n : H) * pu x n := fun t x => by
    rw [← hp t]; exact pu_act (p t) x n le_rfl
  have h2 : ∀ t, pu (φ t (oo n)) n = (pe (p t) n : H) := fun t => by rw [h1, pu_oo, mul_one]
  obtain ⟨u, hu, hq⟩ := exists_exp_of_hom (q := fun t => pu (φ t (oo n)) n)
    ((continuous_pu n).comp (hφ.continuous _))
    (fun s t => by
      rw [hφ.map_add, LinearIsometryEquiv.coe_mul, Function.comp_apply, h1 s, ← h2 s])
    (fun t => by rw [h2, S3.norm])
  exact ⟨u, hu, fun t x => by rw [h1, ← h2, hq]⟩

/-- The top product of an `m`-step curve has at most `2 ^ m` frequencies. -/
lemma hasFreq_of_isStepCurve {m : ℕ} {γ : ℝ → EE n} (h : IsStepCurve (GG n) (oo n) m γ) :
    HasFreq (2 ^ m) (fun t => emb (pu (γ t) n)) := by
  obtain ⟨L, rfl, hL, hγ⟩ := h
  have h1 : (fun t => emb (pu (γ t) n)) =
      fun t => emb (pu ((L.map fun φ => φ t).prod (oo n)) n) := funext fun t => by rw [hγ]
  rw [h1]
  clear h1 hγ
  induction L with
  | nil =>
    have : (fun t : ℝ => emb (pu ((([] : List (ℝ → EE n ≃ₗᵢ[ℝ] EE n)).map
        fun φ => φ t).prod (oo n)) n)) = fun _ => 1 := by
      funext t
      change emb (pu (oo n) n) = 1
      rw [pu_oo, map_one]
    rw [this]
    exact hasFreq_one
  | cons φ L ih =>
    obtain ⟨u, hu, hφ⟩ := exists_exp_of_isOneParam (hL φ (by simp))
    have h2 := (hasFreq_exp hu).mul (ih fun ψ hψ => hL ψ (by simp [hψ]))
    rw [List.length_cons, pow_succ, mul_comm]
    refine (Eq.subst (motive := HasFreq _) ?_ h2)
    funext t
    rw [← map_mul, List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, hφ]

/-! ### The geodesics `t ↦ (exp (t w₀), …, exp (t wₙ₋₁))` -/

/-- The curve with components `exp (t wᵢ)`. -/
noncomputable def curve (n : ℕ) (w : ℕ → H) (t : ℝ) : EE n :=
  WithLp.toLp 2 fun i => NormedSpace.exp (t • w i.val)

lemma curve_apply (w : ℕ → H) (t : ℝ) (i : Fin n) :
    curve n w t i = NormedSpace.exp (t • w i.val) := rfl

lemma hasDerivAt_toLp {f : ℝ → Fin n → H} {f' : Fin n → H} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) t) :
    HasDerivAt (fun t => (WithLp.toLp 2 (f t) : EE n)) (WithLp.toLp 2 f') t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => H).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

lemma hasDerivAt_curve (w : ℕ → H) (t : ℝ) :
    HasDerivAt (curve n w) (WithLp.toLp 2 fun i => NormedSpace.exp (t • w i.val) * w i.val) t :=
  hasDerivAt_toLp fun _ => hasDerivAt_exp_smul _ t

lemma deriv_deriv_curve (w : ℕ → H) (t : ℝ) (i : Fin n) :
    deriv (deriv (curve n w)) t i = NormedSpace.exp (t • w i.val) * w i.val * w i.val := by
  have h1 : deriv (curve n w) =
      fun t => WithLp.toLp 2 fun i => NormedSpace.exp (t • w i.val) * w i.val :=
    funext fun t => (hasDerivAt_curve w t).deriv
  rw [h1]
  have h2 : HasDerivAt (fun t => (WithLp.toLp 2 fun i : Fin n =>
      NormedSpace.exp (t • w i.val) * w i.val : EE n))
      (WithLp.toLp 2 fun i => NormedSpace.exp (t • w i.val) * w i.val * w i.val) t :=
    hasDerivAt_toLp fun i => (hasDerivAt_exp_smul _ t).mul_const _
  rw [h2.deriv]

lemma contDiff_curve (w : ℕ → H) : ContDiff ℝ (⊤ : ℕ∞) (curve n w) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => H).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  have h : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : H → H) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h.comp (contDiff_id.smul contDiff_const)

lemma isOneParam_zero {φ : ℝ → EE n ≃ₗᵢ[ℝ] EE n} (hφ : IsOneParam (GG n) φ) : φ 0 = 1 := by
  have h1 := hφ.map_add 0 0
  rw [add_zero] at h1
  exact (mul_eq_left).1 h1.symm

lemma norm_comp_of_mem {g : EE n ≃ₗᵢ[ℝ] EE n} (hg : g ∈ GG n) (x : EE n) (i : Fin n) :
    ‖g x i‖ = ‖x i‖ := by
  obtain ⟨p, rfl⟩ := hg
  change ‖act p x i‖ = _
  rw [act_apply, norm_mul, norm_mul, norm_inv, S3.norm, S3.norm]
  simp

/-- Tangent vectors at `x` are orthogonal to `x` in every component. -/
lemma inner_tangent {x v : EE n} (hv : v ∈ tangent (GG n) x) (i : Fin n) :
    inner ℝ (x i) (v i) = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := hv
  by_cases hd : DifferentiableAt ℝ (fun t => φ t x) 0
  · have h1 : HasDerivAt (fun t => φ t x i) (deriv (fun t => φ t x) 0 i) 0 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => H) i).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
    have h2 := h1.inner ℝ h1
    have h3 : (fun t => inner ℝ (φ t x i) (φ t x i)) = fun _ => ‖x i‖ * ‖x i‖ := by
      funext t
      rw [real_inner_self_eq_norm_mul_norm, norm_comp_of_mem (hφ.mem t)]
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const 0 _)
    have h5 : φ 0 x i = x i := by rw [isOneParam_zero hφ]; rfl
    rw [h5, real_inner_comm (x i)] at h4
    linarith
  · rw [deriv_zero_of_not_differentiableAt hd]
    exact inner_zero_right _

lemma mul_self_of_re {w : H} (hw : w.re = 0) : w * w = ((-(‖w‖ * ‖w‖) : ℝ) : H) := by
  rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hw]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, hw] <;> ring

theorem isGeodesic_curve {w : ℕ → H} (hw : ∀ i, (w i).re = 0) :
    IsGeodesic (GG n) (oo n) (curve n w) where
  smooth := contDiff_curve w
  mem t := (orbit_eq _).2 fun i => by
    rw [curve_apply]; exact norm_exp_of_re (by simp [hw])
  normal t v hv := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := inner_tangent hv i
    rw [curve_apply] at h1
    rw [deriv_deriv_curve, mul_assoc, mul_self_of_re (hw _), Quaternion.mul_coe_eq_smul,
      real_inner_smul_left, h1, mul_zero]

/-- The tangent space at `o` is the space of all vectors with pure components, so it has full
dimension `3 n`. -/
theorem tangent_oo : tangent (GG n) (oo n) = {v | ∀ i, (v i).re = 0} := by
  ext v
  constructor
  · intro hv i
    have h1 := inner_tangent hv i
    have h2 : (oo n) i = 1 := rfl
    rw [h2, Quaternion.inner_def, one_mul, Quaternion.re_star] at h1
    exact h1
  · intro hv
    let w : ℕ → H := fun k => if h : k < n then v ⟨k, h⟩ else 0
    let S : ℕ → H := fun k => ∑ j ∈ Finset.range k, w j
    have hw : ∀ k, (w k).re = 0 := by
      intro k
      by_cases h : k < n
      · simpa [w, h] using hv ⟨k, h⟩
      · simp [w, h]
    have hS : ∀ k, (S k).re = 0 := by
      intro k
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have : S (k + 1) = S k + w k := Finset.sum_range_succ _ _
        rw [this, Quaternion.re_add, ih, hw, add_zero]
    have hm : ∀ (t : ℝ) k, NormedSpace.exp (t • S k) ∈ S3 := fun t k => by
      rw [mem_sphere_zero_iff_norm]; exact norm_exp_of_re (by simp [hS])
    let P : ℝ → Fin n → S3 := fun t i => ⟨NormedSpace.exp (t • S (i.val + 1)), hm t _⟩
    have hpe : ∀ t (i : Fin n), (pe (P t) i.val : H) = NormedSpace.exp (t • S i.val) := by
      intro t i
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero => simp [pe, S]
      | succ k =>
        have h4 : k < n := by omega
        simp [pe, P, h4]
    have hφ : IsOneParam (GG n) fun t => act (P t) := by
      refine ⟨fun t => ⟨_, rfl⟩, fun s t => ?_, fun x => ?_⟩
      · change rho n _ = rho n _ * rho n _
        rw [← map_mul]
        congr 1
        funext i
        exact Subtype.ext (exp_add_smul s t _)
      · refine continuous_of_components fun i => (continuous_act x i).comp
          (continuous_pi fun j => Continuous.subtype_mk ?_ _)
        exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul _ t).continuousAt
    refine ⟨fun t => act (P t), hφ, ?_⟩
    have hd : HasDerivAt (fun t => act (P t) (oo n)) v 0 := by
      have h1 : (fun t => act (P t) (oo n)) = fun t => (WithLp.toLp 2 fun i : Fin n =>
          NormedSpace.exp (t • S (i.val + 1)) * NormedSpace.exp (t • (-S i.val)) : EE n) := by
        funext t
        ext i : 1
        have h2 : (oo n) i = 1 := rfl
        rw [act_apply, hpe, h2, mul_one]
        change NormedSpace.exp (t • S (i.val + 1)) * _ = _
        congr 1
        refine inv_eq_of_mul_eq_one_right ?_
        rw [smul_neg, ← neg_smul, ← exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
      rw [h1]
      refine hasDerivAt_toLp fun i => ?_
      have h3 := (hasDerivAt_exp_smul (S (i.val + 1)) 0).mul (hasDerivAt_exp_smul (-S i.val) 0)
      convert h3 using 1
      have h4 : S (i.val + 1) = S i.val + w i.val := Finset.sum_range_succ _ _
      simp [h4, w, NormedSpace.exp_zero]
    exact hd.deriv.symm

/-- The one-parameter subgroup used in step `m`. -/
noncomputable def stepSub (w : ℕ → H) (hw : ∀ i, (w i).re = 0) (m : ℕ) (t : ℝ) :
    EE n ≃ₗᵢ[ℝ] EE n :=
  act fun i => if m ≤ i.val then ⟨NormedSpace.exp (t • w m), by
    rw [mem_sphere_zero_iff_norm]; exact norm_exp_of_re (by simp [hw])⟩ else 1

lemma isOneParam_stepSub (w : ℕ → H) (hw : ∀ i, (w i).re = 0) (m : ℕ) :
    IsOneParam (GG n) (stepSub w hw m) where
  mem t := ⟨_, rfl⟩
  map_add s t := by
    change rho n _ = rho n _ * rho n _
    rw [← map_mul]
    congr 1
    funext i
    rw [Pi.mul_apply]
    split_ifs
    · exact Subtype.ext (exp_add_smul s t (w m))
    · exact (one_mul 1).symm
  continuous x := by
    refine continuous_of_components fun i => ?_
    refine (continuous_act x i).comp (continuous_pi fun j => ?_)
    split_ifs
    · refine Continuous.subtype_mk ?_ _
      exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul (w m) t).continuousAt
    · exact continuous_const

lemma stepSub_apply (w : ℕ → H) (hw : ∀ i, (w i).re = 0) (m : ℕ) (t : ℝ) (i : Fin n) :
    stepSub w hw m t (WithLp.toLp 2 fun i : Fin n =>
      if i.val < m then NormedSpace.exp (t • w i.val) else 1) i =
      if i.val < m + 1 then NormedSpace.exp (t • w i.val) else 1 := by
  obtain ⟨i, hi⟩ := i
  rw [stepSub, act_apply]
  rcases lt_trichotomy i m with h | h | h
  · have h1 : ¬ m ≤ i := by omega
    have h2 : i < m + 1 := by omega
    cases i with
    | zero => simp [pe, h, h1]
    | succ k =>
      have h3 : ¬ m ≤ k := by omega
      have h4 : k < n := by omega
      have h5 : k < m := by omega
      simp [pe, h, h1, h3, h4, h5]
  · subst h
    cases i with
    | zero => simp [pe]
    | succ k =>
      have h4 : k < n := by omega
      simp [pe, h4]
  · cases i with
    | zero => omega
    | succ k =>
      have h4 : k < n := by omega
      have h5 : m ≤ k := by omega
      have h1 : ¬ k + 1 < m := by omega
      have h2 : ¬ k < m := by omega
      have h7 : m ≤ k + 1 := by omega
      have h6 : NormedSpace.exp (t • w m) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_exp_of_re (by simp [hw])]; norm_num
      simp [pe, h4, h5, h1, h2, h7, mul_inv_cancel₀ h6]

theorem isStepCurve_curve {w : ℕ → H} (hw : ∀ i, (w i).re = 0) :
    IsStepCurve (GG n) (oo n) n (curve n w) := by
  have key : ∀ m, ∃ L : List (ℝ → EE n ≃ₗᵢ[ℝ] EE n), L.length = m ∧
      (∀ φ ∈ L, IsOneParam (GG n) φ) ∧ ∀ t, (L.map fun φ => φ t).prod (oo n) =
        WithLp.toLp 2 fun i : Fin n => if i.val < m then NormedSpace.exp (t • w i.val) else 1 := by
    intro m
    induction m with
    | zero => exact ⟨[], rfl, by simp, fun t => rfl⟩
    | succ m ih =>
      obtain ⟨L, hL, hp, ht⟩ := ih
      refine ⟨stepSub w hw m :: L, by simp [hL], ?_, fun t => ?_⟩
      · intro φ hφ
        rcases List.mem_cons.1 hφ with rfl | h
        · exact isOneParam_stepSub w hw m
        · exact hp φ h
      · rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, ht]
        ext i : 1
        exact stepSub_apply w hw m t i
  obtain ⟨L, hL, hp, ht⟩ := key n
  refine ⟨L, hL, hp, fun t => ?_⟩
  rw [ht]
  ext i : 1
  rw [curve_apply, PiLp.toLp_apply, ite_eq_left i.isLt]

/-- Every initial velocity at `o` belongs to an `n`-step homogeneous geodesic. -/
theorem every_geodesic_nstep {v : EE n} (hv : v ∈ tangent (GG n) (oo n)) :
    ∃ γ, IsGeodesic (GG n) (oo n) γ ∧ γ 0 = oo n ∧ deriv γ 0 = v ∧
      IsStepCurve (GG n) (oo n) n γ := by
  let w : ℕ → H := fun k => if h : k < n then v ⟨k, h⟩ else 0
  have hw : ∀ k, (w k).re = 0 := by
    intro k
    by_cases h : k < n
    · have h1 := inner_tangent hv ⟨k, h⟩
      have h2 : (oo n) ⟨k, h⟩ = 1 := rfl
      rw [h2, Quaternion.inner_def, one_mul, Quaternion.re_star] at h1
      simpa [w, h] using h1
    · simp [w, h]
  refine ⟨curve n w, isGeodesic_curve hw, ?_, ?_, isStepCurve_curve hw⟩
  · ext i : 1
    rw [curve_apply, zero_smul, NormedSpace.exp_zero]; rfl
  · rw [(hasDerivAt_curve w 0).deriv]
    ext i : 1
    simp [w, NormedSpace.exp_zero]

/-! ### The geodesic that needs `n` steps -/

/-- Alternating generators with frequencies `1, 2, 4, …`. -/
noncomputable def gen (k : ℕ) : H := if Even k then qi else qj

/-- The initial velocity components. -/
noncomputable def ww (k : ℕ) : H := ((2 : ℝ) ^ k) • gen k

lemma gen_re (k : ℕ) : (gen k).re = 0 := by
  rw [gen]; split_ifs <;> rfl

lemma norm_gen (k : ℕ) : ‖gen k‖ = 1 := by
  rw [gen]; split_ifs
  · exact norm_qi
  · exact norm_qj

lemma ww_re (k : ℕ) : (ww k).re = 0 := by simp [ww, gen_re]

lemma emb_gen_mul_self (k : ℕ) : emb (gen k) * emb (gen k) = -1 := by
  rw [gen]; split_ifs <;> (ext <;> simp [emb, qi, qj])

lemma emb_gen_anticomm (k : ℕ) :
    emb (gen k) * emb (gen (k + 1)) = -(emb (gen (k + 1)) * emb (gen k)) := by
  rw [gen, gen]
  by_cases h : Even k
  · have h1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using h
    simp only [h, h1, ite_true, ite_false]
    ext <;> simp [emb, qi, qj]
  · have h1 : Even (k + 1) := by simpa [Nat.even_add_one] using h
    simp only [h, h1, ite_true, ite_false]
    ext <;> simp [emb, qi, qj]

lemma good_pu (k : ℕ) (hk : k ≤ n) :
    Good (emb (gen k)) (2 ^ k) k (fun t => emb (pu (curve n ww t) k)) := by
  induction k with
  | zero =>
    refine ⟨{0}, fun _ => 1, by simp, by simp, fun ω _ => ?_, fun t => by simp [pu, ex]⟩
    constructor
    · intro h
      have := congrArg QuaternionAlgebra.imI h
      simp [emb, gen, qi] at this
    · intro h
      have := congrArg QuaternionAlgebra.imI h
      simp [emb, gen, qi] at this
  | succ k ih =>
    have h1 := (ih (by omega)).step (emb_gen_mul_self k) (emb_gen_anticomm k)
    rw [pow_succ, mul_comm]
    refine (Eq.subst (motive := Good _ _ _) ?_ h1)
    funext t
    have hk' : k < n := hk
    rw [pu]
    simp only [hk', dite_true]
    rw [map_mul, curve_apply, ww, smul_smul, emb_exp_smul_unit (gen_re k) (norm_gen k)]

theorem not_isStepCurve {m : ℕ} (hm : m < n) :
    ¬ IsStepCurve (GG n) (oo n) m (curve n ww) := by
  intro h
  have h1 := (good_pu (n := n) n le_rfl).le (hasFreq_of_isStepCurve h)
  exact absurd h1 (not_le.2 (Nat.pow_lt_pow_right (by norm_num) hm))

end Space

/-! ## Main theorems -/

/-- For every `n` there are a compact connected group of isometries, an orbit all of whose
initial velocities at `o` belong to `n`-step homogeneous geodesics, and an `n`-step homogeneous
geodesic of that orbit which is not an `m`-step homogeneous geodesic for any `m < n`. -/
theorem exists_strict_step_geodesic (n : ℕ) : IsCompactConnected (GG n) ∧
    (∀ v ∈ tangent (GG n) (oo n), ∃ γ, IsGeodesic (GG n) (oo n) γ ∧ γ 0 = oo n ∧ deriv γ 0 = v ∧
      IsStepCurve (GG n) (oo n) n γ) ∧
    ∃ γ, IsGeodesic (GG n) (oo n) γ ∧ IsStepCurve (GG n) (oo n) n γ ∧
      ∀ m < n, ¬ IsStepCurve (GG n) (oo n) m γ :=
  ⟨isCompactConnected_GG, fun _ hv => every_geodesic_nstep hv, curve n ww,
    isGeodesic_curve ww_re, isStepCurve_curve ww_re, fun _ hm => not_isStepCurve hm⟩

/-- `k`-step homogeneous geodesics reduce to `m`-step homogeneous geodesics only in the trivial
case `k ≤ m`. -/
theorem stepReduces_iff (k m : ℕ) : StepReduces k m ↔ k ≤ m := by
  constructor
  · intro h
    by_contra hlt
    have h1 := h (EE k) (GG k) isCompactConnected_GG (oo k) (curve k ww)
      (isGeodesic_curve ww_re) (isStepCurve_curve ww_re)
    exact not_isStepCurve (not_le.1 hlt) h1
  · intro hkm E _ _ _ G _ o γ _ hstep
    obtain ⟨L, rfl, hL, hγ⟩ := hstep
    refine ⟨L ++ List.replicate (m - L.length) (fun _ => 1), by simp [hkm], ?_, fun t => ?_⟩
    · intro φ hφ
      rcases List.mem_append.1 hφ with h | h
      · exact hL φ h
      · rw [List.eq_of_mem_replicate h]
        exact ⟨fun _ => G.one_mem, fun _ _ => (one_mul 1).symm, fun v => continuous_const⟩
    · rw [hγ, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, one_pow,
        mul_one]

/-- The conjecture of the source, "a search for three-step (or more) homogeneous geodesics reduces
to two-step homogeneous geodesics", fails for every number of steps. -/
theorem conjecture_false (k : ℕ) (hk : 3 ≤ k) : ¬ StepReduces k 2 := by
  rw [stepReduces_iff]; omega

end StepGeodesic

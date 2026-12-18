import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equations for arbitrary tensor network varieties

For any finite graph with positive bond and local dimensions, the integer
augmented coefficient determinants in the single Segre degree cut out the
Zariski closure of its complex contractions. The Segre degree is the multinomial
of the local parameter counts minus one. The empty graph has equation `x - 1`.

The determinants through a second, effective cutoff generate the whole
vanishing ideal. This cutoff is computed by enumerating degree-controlled
monomial histories and using homogeneous lexicographic elimination.

The main theorems in `UnrestrictedTensorNetwork.GraphData` are
`network_iff_segre_equations`, `span_unrestricted_equations_eq_vanishingIdeal`,
and `network_iff_emptyGraphEquation`.
-/

section

namespace UnrestrictedTensorNetwork

open scoped BigOperators
open MvPolynomial

/-- Vertex and edge types encode an undirected graph by the two ends of each edge.
The end labels permit repeated edges and loops. -/
structure GraphData (V E : Type*) where
  endpoint : E → Bool → V
  bondDim : E → ℕ
  localDim : V → ℕ

namespace GraphData

variable {V E : Type*} (G : GraphData V E)

abbrev OutputIndex := (v : V) → Fin (G.localDim v)

abbrev EdgeAssignment := (e : E) → Fin (G.bondDim e)

abbrev Leg (v : V) := {h : E × Bool // G.endpoint h.1 h.2 = v}

abbrev LocalBondIndex (v : V) := (h : G.Leg v) → Fin (G.bondDim h.val.1)

abbrev LocalParameter (v : V) := Fin (G.localDim v) × G.LocalBondIndex v

abbrev Parameter := Σ v, G.LocalParameter v

def restrictAssignment (a : G.EdgeAssignment) (v : V) : G.LocalBondIndex v :=
  fun h => a h.val.1

def parameterIndex (i : G.OutputIndex) (a : G.EdgeAssignment) (v : V) : G.Parameter :=
  ⟨v, i v, G.restrictAssignment a v⟩

variable [Fintype V] [Fintype E]

/-- A coordinate of the contraction, as a sum over the common labels on all edges. -/
noncomputable def contraction {K : Type*} [CommSemiring K] (u : G.Parameter → K)
    (i : G.OutputIndex) : K := by
  classical
  exact ∑ a : G.EdgeAssignment, ∏ v, u (G.parameterIndex i a v)

/-- The tensor network parametrization with formal parameters. -/
noncomputable def contractionCoordinate (K : Type*) [CommSemiring K] (i : G.OutputIndex) :
    MvPolynomial G.Parameter K :=
  G.contraction (X : G.Parameter → MvPolynomial G.Parameter K) i

theorem eval_contractionCoordinate {K : Type*} [CommSemiring K] (u : G.Parameter → K)
    (i : G.OutputIndex) : eval u (G.contractionCoordinate K i) = G.contraction u i := by
  simp [contractionCoordinate, contraction, map_prod]

/-- The graph tensor is the sum of the basis tensors with matching edge-end labels. -/
noncomputable def graphTensor {K : Type*} [CommSemiring K]
    (b : (v : V) → G.LocalBondIndex v) : K := by
  classical
  exact ∑ a : G.EdgeAssignment, if (fun v => G.restrictAssignment a v) = b then 1 else 0

/-- Coordinate formula for applying arbitrary local linear maps to the graph tensor. -/
noncomputable def applyLocalMaps {K : Type*} [CommSemiring K]
    (A : (v : V) → Fin (G.localDim v) → G.LocalBondIndex v → K) (i : G.OutputIndex) : K := by
  classical
  letI : Fintype ((v : V) → G.LocalBondIndex v) := Fintype.ofFinite _
  exact ∑ b : (v : V) → G.LocalBondIndex v, G.graphTensor (K := K) b * ∏ v, A v (i v) (b v)

theorem applyLocalMaps_eq_contraction {K : Type*} [CommSemiring K]
    (A : (v : V) → Fin (G.localDim v) → G.LocalBondIndex v → K) :
    G.applyLocalMaps A = G.contraction (fun s => A s.1 s.2.1 s.2.2) := by
  classical
  funext i
  unfold applyLocalMaps graphTensor contraction
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp [parameterIndex, eq_comm]

/-- Weight one on the local variables at `v` and zero on the other variables. -/
noncomputable def vertexWeight (v : V) (x : G.Parameter) : ℕ := by
  classical
  exact if x.1 = v then 1 else 0

theorem weightedHomogeneous_contractionCoordinate {K : Type*} [CommSemiring K]
    (v : V) (i : G.OutputIndex) : (G.contractionCoordinate K i).IsWeightedHomogeneous (G.vertexWeight v) 1 := by
  classical
  unfold contractionCoordinate contraction
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun a _ => ?_
  have H := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun w : V => (X (G.parameterIndex i a w) : MvPolynomial G.Parameter K))
    (fun w => G.vertexWeight v (G.parameterIndex i a w))
    (fun w _ => isWeightedHomogeneous_X K (G.vertexWeight v) (G.parameterIndex i a w))
  have Hsum : (∑ w : V, G.vertexWeight v (G.parameterIndex i a w)) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp [vertexWeight, parameterIndex]
    · intro w _ hw
      simp [vertexWeight, parameterIndex, hw]
    · simp
  exact Hsum ▸ H

theorem totalHomogeneous_contractionCoordinate {K : Type*} [CommSemiring K]
    (i : G.OutputIndex) : (G.contractionCoordinate K i).IsHomogeneous (Fintype.card V) := by
  classical
  unfold contractionCoordinate contraction
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => ?_
  have H := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun w : V => (X (G.parameterIndex i a w) : MvPolynomial G.Parameter K))
    (fun _ : V => 1) (fun w _ => isHomogeneous_X K (G.parameterIndex i a w))
  simpa using H

/-- Local parameter count, with one dimension factor per incident half-edge. -/
noncomputable def parameterCountAt (v : V) : ℕ := Nat.card (G.LocalParameter v)

noncomputable def parameterCount : ℕ := ∑ v, G.parameterCountAt v

noncomputable def outputCount : ℕ := ∏ v, G.localDim v

/-- Degree of the Segre variety of local-parameter spaces, as a factorial quotient. -/
noncomputable def segreDegreeBound : ℕ :=
  Nat.factorial (∑ v, (G.parameterCountAt v - 1)) / ∏ v, Nat.factorial (G.parameterCountAt v - 1)

end GraphData

section PolynomialImages

variable {K ι σ : Type*} [Field K]

/-- Symbolic substitution by the coordinate polynomials of a polynomial map. -/
noncomputable def pullback (F : ι → MvPolynomial σ K) : MvPolynomial ι K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.bind₁ F

/-- A point of the polynomial image, in coordinates. -/
noncomputable def imagePoint (F : ι → MvPolynomial σ K) (u : σ → K) : ι → K := fun i => eval u (F i)

/-- The Zariski closure of a subset of affine coordinate space. -/
def affineClosure (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ f : MvPolynomial ι K, (∀ y ∈ S, eval y f = 0) → eval x f = 0}

/-- The closure of the image of a polynomial map. -/
noncomputable def polynomialImageClosure (F : ι → MvPolynomial σ K) : Set (ι → K) :=
  affineClosure (Set.range (imagePoint F))

theorem eval_pullback (F : ι → MvPolynomial σ K) (u : σ → K) (f : MvPolynomial ι K) :
    eval u (pullback F f) = eval (imagePoint F u) f :=
  MvPolynomial.aeval_bind₁ u F f

/-- An output polynomial vanishes on the whole image precisely when its symbolic
substitution is zero. -/
theorem pullback_eq_zero_iff [Infinite K] (F : ι → MvPolynomial σ K) (f : MvPolynomial ι K) :
    pullback F f = 0 ↔ ∀ u : σ → K, eval (imagePoint F u) f = 0 := by
  simp_rw [← eval_pullback]
  exact ⟨fun h _ => by rw [h, map_zero], fun h => MvPolynomial.funext (fun u => (h u).trans (map_zero _).symm)⟩

theorem mem_polynomialImageClosure_iff [Infinite K] (F : ι → MvPolynomial σ K) (x : ι → K) :
    x ∈ polynomialImageClosure F ↔ ∀ f : MvPolynomial ι K, pullback F f = 0 → eval x f = 0 := by
  change (∀ f : MvPolynomial ι K, (∀ y ∈ Set.range (imagePoint F), eval y f = 0) → eval x f = 0) ↔ _
  simp only [Set.forall_mem_range, ← pullback_eq_zero_iff]

/-- The ideal of equations of the closure is the kernel of the pullback. -/
theorem eq_zero_on_polynomialImageClosure_iff [Infinite K] (F : ι → MvPolynomial σ K)
    (f : MvPolynomial ι K) : (∀ x ∈ polynomialImageClosure F, eval x f = 0) ↔ pullback F f = 0 := by
  constructor
  · intro h
    apply (pullback_eq_zero_iff F f).mpr
    intro u
    exact h _ fun p hp => hp _ ⟨u, rfl⟩
  · intro h x hx
    exact (mem_polynomialImageClosure_iff F x).mp hx f h

/-- All kernel equations through degree D, as an ideal in the output ring. -/
noncomputable def boundedEquationIdeal (F : ι → MvPolynomial σ K) (D : ℕ) : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | f.totalDegree ≤ D ∧ pullback F f = 0}

theorem boundedEquationIdeal_le (F : ι → MvPolynomial σ K) (D : ℕ) :
    boundedEquationIdeal F D ≤ RingHom.ker (pullback F).toRingHom :=
  Ideal.span_le.mpr fun _ h => h.2

theorem exists_boundedEquationIdeal_eq [Finite ι] (F : ι → MvPolynomial σ K) :
    ∃ D : ℕ, boundedEquationIdeal F D = RingHom.ker (pullback F).toRingHom := by
  classical
  let : IsPrincipalIdealRing K := (Field.toIsField K).isPrincipalIdealRing
  let I := RingHom.ker (pullback F).toRingHom
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance I
  let D := T.sup MvPolynomial.totalDegree
  refine ⟨D, le_antisymm (boundedEquationIdeal_le F D) ?_⟩
  change I ≤ _
  rw [← hT]
  apply Ideal.span_le.mpr
  intro f hf
  refine Ideal.subset_span ⟨Finset.le_sup hf, ?_⟩
  have h : f ∈ I := hT ▸ Ideal.subset_span hf
  exact h

theorem mem_polynomialImageClosure_iff_of_bounded [Infinite K] {F : ι → MvPolynomial σ K} {D : ℕ}
    (hD : boundedEquationIdeal F D = RingHom.ker (pullback F).toRingHom) (x : ι → K) :
    x ∈ polynomialImageClosure F ↔
      ∀ f : MvPolynomial ι K, f.totalDegree ≤ D → pullback F f = 0 → eval x f = 0 := by
  rw [mem_polynomialImageClosure_iff]
  constructor
  · exact fun h f _ hf => h f hf
  · intro h f hf
    have H : boundedEquationIdeal F D ≤ RingHom.ker (eval x) := Ideal.span_le.mpr fun g hg => h g hg.1 hg.2
    exact H (hD.symm ▸ (show f ∈ RingHom.ker (pullback F).toRingHom from hf))

end PolynomialImages

namespace GraphData

variable {V E : Type*} (G : GraphData V E) [Fintype V] [Fintype E]

/-- The Zariski closure of the tensors obtained by arbitrary local maps. -/
noncomputable def network (K : Type*) [Field K] : Set (G.OutputIndex → K) :=
  affineClosure (Set.range (G.applyLocalMaps (K := K)))

theorem network_eq_polynomialImageClosure (K : Type*) [Field K] :
    G.network K = polynomialImageClosure (G.contractionCoordinate K) := by
  unfold network polynomialImageClosure
  congr 1
  ext x
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨fun s => A s.1 s.2.1 s.2.2, ?_⟩
    rw [G.applyLocalMaps_eq_contraction]
    exact funext (G.eval_contractionCoordinate _)
  · rintro ⟨u, rfl⟩
    refine ⟨fun v j b => u ⟨v, j, b⟩, ?_⟩
    rw [G.applyLocalMaps_eq_contraction]
    exact (funext (G.eval_contractionCoordinate u)).symm

end GraphData

end UnrestrictedTensorNetwork

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial
open scoped BigOperators

section HomogeneousSubstitution

variable {K A ι σ : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A]

/-- Scaling all substituted variables scales a homogeneous polynomial by the
corresponding power of the scalar. -/
theorem aeval_mul_of_homogeneous (v : ι → A) (t : A) {q : ℕ} {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous q) : aeval (fun i => v i * t) f = aeval v f * t ^ q := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => arg 1; arg 2; rw [f.as_sum]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hq : m.degree = q := by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hq, mul_assoc]

private theorem bind₁_monomial_isWeightedHomogeneous (F : ι → MvPolynomial σ K)
    (w : σ → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous w 1)
    (m : ι →₀ ℕ) (a : K) : (bind₁ F (monomial m a)).IsWeightedHomogeneous w m.degree := by
  classical
  rw [bind₁_monomial]
  apply MvPolynomial.IsWeightedHomogeneous.C_mul
  have H := MvPolynomial.IsWeightedHomogeneous.prod m.support (fun i => F i ^ m i)
    (fun i => m i) (fun i _ => by simpa using (hF i).pow (m i))
  exact H

/-- Substituting weight-one coordinates sends an ordinary homogeneous input
component to the corresponding weighted homogeneous output component. -/
theorem bind₁_isWeightedHomogeneous (F : ι → MvPolynomial σ K)
    (w : σ → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous w 1)
    {q : ℕ} {f : MvPolynomial ι K} (hf : f.IsHomogeneous q) :
    (bind₁ F f).IsWeightedHomogeneous w q := by
  classical
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun m hm => ?_)
  have hq : m.degree = q := by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
  simpa only [hq] using bind₁_monomial_isWeightedHomogeneous F w hF m (f.coeff m)

theorem bind₁_homogeneousComponent (F : ι → MvPolynomial σ K)
    (w : σ → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous w 1) (q : ℕ) (f : MvPolynomial ι K) :
    bind₁ F (homogeneousComponent q f) = weightedHomogeneousComponent w q (bind₁ F f) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_rhs => arg 2; arg 2; rw [f.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have H := bind₁_monomial_isWeightedHomogeneous F w hF m (f.coeff m)
  by_cases h : m.degree = q
  · simp [h, MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same (h ▸ H)]
  · simp [h, MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_ne q H (Ne.symm h)]

end HomogeneousSubstitution

end UnrestrictedTensorNetwork

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial
open scoped BigOperators

section HomogeneousEquations

variable {K ι σ : Type*} [Field K]

noncomputable def gradedEquationIdeal (F : ι → MvPolynomial σ K) (D : ℕ) : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | ∃ q ≤ D, f.IsHomogeneous q ∧ pullback F f = 0}

theorem gradedEquationIdeal_eq_bounded (F : ι → MvPolynomial σ K) (D : ℕ)
    (w : σ → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous w 1) :
    gradedEquationIdeal F D = boundedEquationIdeal F D := by
  classical
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro f ⟨q,hq,hhom,hvan⟩
    exact Ideal.subset_span ⟨hhom.totalDegree_le.trans hq,hvan⟩
  · rintro f ⟨hdeg,hvan⟩
    have hw (q : ℕ) : pullback F (homogeneousComponent q f) = 0 := by
      unfold pullback at hvan ⊢
      rw [bind₁_homogeneousComponent F w hF, hvan, map_zero]
    rw [← sum_homogeneousComponent (φ := f)]
    apply Ideal.sum_mem
    intro q hq
    exact Ideal.subset_span ⟨q, (Nat.le_of_lt_succ (Finset.mem_range.mp hq)).trans hdeg,
      homogeneousComponent_isHomogeneous q f, hw q⟩

end HomogeneousEquations

namespace GraphData

variable {V E : Type*} (G : GraphData V E) [Fintype V] [Fintype E]

omit [Fintype E] in
theorem sum_vertexWeights (x : G.Parameter) : ∑ v, G.vertexWeight v x = 1 := by
  classical
  rw [Finset.sum_eq_single x.1]
  · simp [vertexWeight]
  · intro v _ hv
    simp [vertexWeight, Ne.symm hv]
  · simp

theorem sum_weight_vertexWeight (d : G.Parameter →₀ ℕ) :
    (∑ v, d.weight (G.vertexWeight v)) = d.degree := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [smul_eq_mul, ← Finset.mul_sum, G.sum_vertexWeights, mul_one]

/-- All parameter exponents with degree `q` in each local-map parameter block. -/
noncomputable def vertexBlockRows (q : ℕ) : Finset (G.Parameter →₀ ℕ) := by
  classical
  have hfin : {d : G.Parameter →₀ ℕ | ∀ v, d.weight (G.vertexWeight v) = q}.Finite := by
    refine (Finsupp.finite_of_degree_le (σ := G.Parameter) (Fintype.card V * q)).subset ?_
    intro d hd
    change d.degree ≤ _
    change ∀ v, d.weight (G.vertexWeight v) = q at hd
    rw [← G.sum_weight_vertexWeight, Finset.sum_congr rfl (fun v _ => hd v)]
    simp
  exact hfin.toFinset

theorem mem_vertexBlockRows_iff (q : ℕ) (d : G.Parameter →₀ ℕ) :
    d ∈ G.vertexBlockRows q ↔ ∀ v, d.weight (G.vertexWeight v) = q := by
  classical
  simp [vertexBlockRows]

theorem monomial_pullback_support_subset_vertexBlockRows {K : Type*} [Field K] (q : ℕ)
    (d : G.OutputIndex →₀ ℕ) (hd : d.degree = q) :
    (pullback (G.contractionCoordinate K) (monomial d 1)).support ⊆ G.vertexBlockRows q := by
  intro a ha
  apply (G.mem_vertexBlockRows_iff q a).mpr
  intro v
  have H : (monomial d (1 : K)).IsHomogeneous q := isHomogeneous_monomial _ hd
  exact (bind₁_isWeightedHomogeneous _ _ (G.weightedHomogeneous_contractionCoordinate v) H)
    (mem_support_iff.mp ha)

theorem gradedEquationIdeal_eq_bounded_contraction {K : Type*} [Field K] [Nonempty V] (D : ℕ) :
    gradedEquationIdeal (G.contractionCoordinate K) D = boundedEquationIdeal (G.contractionCoordinate K) D := by
  classical
  exact gradedEquationIdeal_eq_bounded _ _ (G.vertexWeight (Classical.arbitrary V))
    (G.weightedHomogeneous_contractionCoordinate (Classical.arbitrary V))

end GraphData

end UnrestrictedTensorNetwork

end

section

namespace Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

section
universe u v
variable {σ : Type u} {K : Type v} [Field K] (m : MonomialOrder σ)

def ExponentDivides (d e : Finsupp σ Nat) : Prop :=
  ∀ i : σ, d i ≤ e i

noncomputable def generatedIdeal (G : Set (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span G

def IsGroebner (G : Set (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ generatedIdeal G, f ≠ 0 →
    ∃ g ∈ G, g ≠ 0 ∧ ExponentDivides (m.degree g) (m.degree f)

def standardMonomials (G : Set (MvPolynomial σ K)) : Set (Finsupp σ Nat) :=
  {d | ∀ g ∈ G, g ≠ 0 → ¬ ExponentDivides (m.degree g) d}

def IsReduced (G : Set (MvPolynomial σ K)) (r : MvPolynomial σ K) : Prop :=
  ∀ d ∈ r.support, d ∈ standardMonomials m G

def IsBasisFor (I : Ideal (MvPolynomial σ K)) (G : Set (MvPolynomial σ K)) : Prop :=
  IsGroebner m G ∧ generatedIdeal G = I

end

end Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

/-!
# A controlled Dickson tree for uniform completion bounds

Contribution to the unchanged bounded solver target: histories of fresh leading
exponents whose coordinates obey the coefficient-independent doubling bound form
a finitely branching well-founded tree. Consequently all such histories have a
single length bound depending only on the variable type and the numerical degree
parameter.

Falsifier: an infinite fresh history, an extension that fails to strictly enlarge
its exponent ideal, an infinite bounded-coordinate child set, or controlled
histories of arbitrarily large length.
-/

namespace Mathproof.Meta.Problem18BoundedControlledDickson20260930

open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

universe u v

variable {σ : Type u} [Finite σ]

abbrev Exponent (σ : Type u) := Finsupp σ Nat

/-- A newest-first history extension. The newly prepended exponent is not
divisible by any exponent already in the history. -/
def FreshExtension (new old : List (Exponent σ)) : Prop :=
  ∃ a : Exponent σ, new = a :: old ∧
    ∀ b ∈ old, ¬ ExponentDivides b a

/-- The additive monomial ideal generated by a finite exponent history. -/
noncomputable def exponentIdeal (l : List (Exponent σ)) :
    AddSemigroupIdeal (Exponent σ) := by
  classical
  exact AddSemigroupIdeal.closure (l.toFinset : Set (Exponent σ))

/-- Prepending a fresh exponent strictly enlarges the generated monomial ideal. -/
theorem exponentIdeal_lt_of_freshExtension
    {new old : List (Exponent σ)} (h : FreshExtension new old) :
    exponentIdeal old < exponentIdeal new := by
  classical
  rcases h with ⟨a, rfl, hfresh⟩
  have hmono : exponentIdeal old ≤ exponentIdeal (a :: old) := by
    apply AddSemigroupIdeal.closure_mono
    intro z hz
    simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff]
    exact Or.inr hz
  refine lt_of_le_of_ne hmono ?_
  intro heq
  have ha_new : a ∈ exponentIdeal (a :: old) := by
    apply AddSemigroupIdeal.subset_closure
    simp [exponentIdeal]
  have ha_old : a ∈ exponentIdeal old := by
    rw [heq]
    exact ha_new
  rw [exponentIdeal, AddSemigroupIdeal.mem_closure''] at ha_old
  rcases ha_old with ⟨y, z, hz, hyz⟩
  have hzold : z ∈ old := by
    simpa using hz
  apply hfresh z hzold
  intro i
  rw [← hyz]
  simpa using Nat.le_add_left (z i) (y i)

/-- Fresh history extension is well-founded, because every extension strictly
enlarges a monomial ideal and those ideals satisfy ACC by Dickson's lemma. -/
theorem freshExtension_wellFounded :
    WellFounded (FreshExtension (σ := σ)) := by
  have hwf :
      WellFounded ((· > ·) :
        AddSemigroupIdeal (Exponent σ) ->
        AddSemigroupIdeal (Exponent σ) -> Prop) :=
    wellFounded_gt
  apply (WellFounded.onFun (f := exponentIdeal (σ := σ)) hwf).mono
  intro new old h
  exact exponentIdeal_lt_of_freshExtension h

/-- The numerical control used in the completion proof: at history length j,
the next exponent lies coordinatewise below d * 2^(j+1). -/
def ControlledExtension (d : Nat) (new old : List (Exponent σ)) : Prop :=
  ∃ a : Exponent σ, new = a :: old ∧
    (∀ b ∈ old, ¬ ExponentDivides b a) ∧
    ∀ i : σ, a i ≤ d * 2 ^ (old.length + 1)

/-- Controlled extension inherits well-foundedness from fresh extension. -/
theorem controlledExtension_wellFounded (d : Nat) :
    WellFounded (ControlledExtension (σ := σ) d) :=
  freshExtension_wellFounded.mono fun _ _ h => ⟨h.choose, h.choose_spec.1,
    h.choose_spec.2.1⟩

/-- Exponents in a fixed coordinate box form a finite type. -/
def BoundedExponent (B : Nat) :=
  {a : Exponent σ // ∀ i : σ, a i ≤ B}

noncomputable instance boundedExponent_finite (B : Nat) :
    Finite (BoundedExponent (σ := σ) B) := by
  classical
  let enc : BoundedExponent (σ := σ) B -> (σ -> Fin (B + 1)) :=
    fun a i => ⟨a.1 i, Nat.lt_succ_iff.mpr (a.2 i)⟩
  apply Finite.of_injective enc
  intro a b hab
  apply Subtype.ext
  ext i
  exact congrArg (fun x : Fin (B + 1) => (x : Nat)) (congrFun hab i)

/-- Every controlled history has only finitely many immediate extensions. -/
theorem controlledExtension_finite (d : Nat) (old : List (Exponent σ)) :
    {new | ControlledExtension d new old}.Finite := by
  classical
  let B := d * 2 ^ (old.length + 1)
  apply (Set.finite_range
    (fun a : BoundedExponent (σ := σ) B => (a.1 :: old))).subset
  intro new hnew
  rcases hnew with ⟨a, rfl, _hfresh, hbound⟩
  exact ⟨⟨a, hbound⟩, rfl⟩

/-- In a well-founded finitely branching relation, the set of descendants of
any root is finite. -/
theorem finite_reflTransGen_predecessors
    {α : Type v} {r : α -> α -> Prop}
    (hwf : WellFounded r) (hfinite : ∀ x, {y | r y x}.Finite)
    (x : α) :
    {y | Relation.ReflTransGen r y x}.Finite := by
  induction x using hwf.induction with
  | h x ih =>
      have hpred : {z | r z x}.Finite := hfinite x
      have hunion :
          (⋃ z : {z // r z x},
            {y | Relation.ReflTransGen r y z.1}).Finite := by
        letI : Finite {z // r z x} := hpred.to_subtype
        exact Set.finite_iUnion fun z => ih z.1 z.2
      apply ((Set.finite_singleton x).union hunion).subset
      intro y hy
      rcases Relation.ReflTransGen.cases_tail hy with hxy | ⟨z, hyz, hzx⟩
      · exact Set.mem_union_left _ hxy.symm
      · apply Set.mem_union_right
        exact Set.mem_iUnion.2 ⟨⟨z, hzx⟩, hyz⟩

/-- The controlled bad-sequence tree has a single coefficient-independent
height bound. This is the length bound needed for the doubling-degree argument. -/
theorem exists_controlled_history_length_bound (d : Nat) :
    ∃ T : Nat, ∀ l : List (Exponent σ),
      Relation.ReflTransGen (ControlledExtension (σ := σ) d) l [] ->
      l.length ≤ T := by
  have hdesc :
      {l | Relation.ReflTransGen (ControlledExtension (σ := σ) d) l []}.Finite :=
    finite_reflTransGen_predecessors
      (controlledExtension_wellFounded (σ := σ) d)
      (fun old : List (Exponent σ) => controlledExtension_finite (σ := σ) d old) []
  have hlength :
      (List.length '' {l | Relation.ReflTransGen (ControlledExtension (σ := σ) d) l []}).Finite :=
    hdesc.image List.length
  rcases hlength.bddAbove with ⟨T, hT⟩
  exact ⟨T, fun l hl => hT ⟨l, hl, rfl⟩⟩

end Mathproof.Meta.Problem18BoundedControlledDickson20260930

/-!
# Executable controlled-level enumeration

Contribution to the unchanged bounded solver target: for N variables this file
explicitly enumerates every controlled fresh-exponent history at each length.
The least empty level is defined by executable Nat.find, and every controlled
history has length strictly below it. Thus the coefficient-independent completion
bound is a terminating search over finite levels, rather than an arbitrarily
chosen witness.

Falsifier: a bounded exponent omitted from the explicit box, a controlled child
omitted from the next level, a controlled history missing from its length level,
or a history at or beyond the computed first empty level.
-/

namespace Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Meta.Problem18BoundedControlledDickson20260930

abbrev FinExponent (N : Nat) := Finsupp (Fin N) Nat

/-- A fully computable conversion from a finite coordinate vector to a Finsupp. -/
def functionToExponent {N : Nat} (f : Fin N -> Nat) : FinExponent N where
  support := Finset.univ.filter (fun i => f i ≠ 0)
  toFun := f
  mem_support_toFun := by intro i; simp

/-- The explicit finite box of exponent vectors with every coordinate at most B. -/
def boundedExponentFinset (N B : Nat) : Finset (FinExponent N) :=
  (Finset.univ : Finset (Fin N -> Fin (B + 1))).image
    (fun f => functionToExponent (fun i => (f i : Nat)))

theorem mem_boundedExponentFinset_iff {N B : Nat} (a : FinExponent N) :
    a ∈ boundedExponentFinset N B ↔ ∀ i : Fin N, a i ≤ B := by
  constructor
  · intro ha i
    rcases Finset.mem_image.1 ha with ⟨f, _hf, rfl⟩
    simpa [functionToExponent] using (f i).isLt
  · intro ha
    let f : Fin N -> Fin (B + 1) :=
      fun i => ⟨a i, Nat.lt_succ_iff.mpr (ha i)⟩
    apply Finset.mem_image.2
    refine ⟨f, Finset.mem_univ f, ?_⟩
    ext i
    simp [functionToExponent, f]

/-- Computably decidable freshness against a finite history. -/
def FreshFor {N : Nat} (old : List (FinExponent N)) (a : FinExponent N) : Prop :=
  old.Forall (fun b => ¬ ExponentDivides b a)

instance freshFor_decidable {N : Nat} (old : List (FinExponent N)) :
    DecidablePred (FreshFor old) := fun a => by
  unfold FreshFor ExponentDivides
  infer_instance

/-- All controlled one-step extensions of a concrete history. -/
def controlledChildren (N d : Nat) (old : List (FinExponent N)) :
    Finset (List (FinExponent N)) :=
  ((boundedExponentFinset N (d * 2 ^ (old.length + 1))).filter
      (FreshFor old)).image
    (fun a => a :: old)

theorem mem_controlledChildren_iff {N d : Nat}
    {old new : List (FinExponent N)} :
    new ∈ controlledChildren N d old ↔ ControlledExtension d new old := by
  constructor
  · intro hnew
    rcases Finset.mem_image.1 hnew with ⟨a, ha, rfl⟩
    have haf := Finset.mem_filter.1 ha
    exact ⟨a, rfl, List.forall_iff_forall_mem.mp haf.2,
      (mem_boundedExponentFinset_iff a).1 haf.1⟩
  · rintro ⟨a, rfl, hfresh, hbound⟩
    apply Finset.mem_image.2
    exact ⟨a, Finset.mem_filter.2
      ⟨(mem_boundedExponentFinset_iff a).2 hbound,
        List.forall_iff_forall_mem.mpr hfresh⟩, rfl⟩

/-- The explicit finite level of all controlled histories of a given length. -/
def controlledLevel (N d : Nat) : Nat -> Finset (List (FinExponent N))
  | 0 => {[]}
  | n + 1 => (controlledLevel N d n).biUnion (controlledChildren N d)

/-- The level enumeration is exact: membership is equivalent to having that
length and being reachable from the empty history by controlled extensions. -/
theorem mem_controlledLevel_iff {N d n : Nat} (l : List (FinExponent N)) :
    l ∈ controlledLevel N d n ↔
      l.length = n ∧
      Relation.ReflTransGen (ControlledExtension d) l [] := by
  induction n generalizing l with
  | zero =>
      simp only [controlledLevel, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · intro hl
        subst l
        exact ⟨rfl, Relation.ReflTransGen.refl⟩
      · exact fun h => h.1
  | succ n ih =>
      constructor
      · intro hl
        rcases Finset.mem_biUnion.1 hl with ⟨old, hold, hlchild⟩
        have hold' := (ih old).1 hold
        have hstep := mem_controlledChildren_iff.1 hlchild
        rcases hstep with ⟨a, rfl, hfresh, hbound⟩
        exact ⟨by simp [hold'.1],
          Relation.ReflTransGen.head
            ⟨a, rfl, hfresh, hbound⟩ hold'.2⟩
      · rintro ⟨hlen, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨old, hstep, hrest⟩
        · subst l
          simp at hlen
        · rcases hstep with ⟨a, rfl, hfresh, hbound⟩
          have holdlen : old.length = n := by
            simpa using Nat.succ.inj hlen
          apply Finset.mem_biUnion.2
          refine ⟨old, (ih old).2 ⟨holdlen, hrest⟩, ?_⟩
          exact mem_controlledChildren_iff.2 ⟨a, rfl, hfresh, hbound⟩

/-- Some explicit controlled level is empty, by the verified uniform height
bound for the controlled Dickson tree. -/
theorem exists_empty_controlledLevel (N d : Nat) :
    ∃ n : Nat, controlledLevel N d n = ∅ := by
  obtain ⟨T, hT⟩ :=
    exists_controlled_history_length_bound (σ := Fin N) d
  refine ⟨T + 1, Finset.eq_empty_iff_forall_notMem.2 ?_⟩
  intro l hl
  have hs := (mem_controlledLevel_iff l).1 hl
  have hle := hT l hs.2
  rw [hs.1] at hle
  exact Nat.not_succ_le_self T hle

/-- The least empty controlled level. This definition executes finite level
enumeration until the first empty level; termination is supplied above. -/
def controlledDepth (N d : Nat) : Nat :=
  Nat.find (exists_empty_controlledLevel N d)

theorem controlledLevel_depth_eq_empty (N d : Nat) :
    controlledLevel N d (controlledDepth N d) = ∅ :=
  Nat.find_spec (exists_empty_controlledLevel N d)

/-- Once a controlled level is empty, every later level is empty. -/
theorem controlledLevel_empty_mono {N d n m : Nat}
    (hempty : controlledLevel N d n = ∅) (hnm : n ≤ m) :
    controlledLevel N d m = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simpa using hempty
  | succ k ih =>
      rw [Nat.add_succ, controlledLevel, ih]
      simp

/-- Every controlled history is shorter than the explicitly searched first
empty level. -/
theorem controlled_history_length_lt_depth {N d : Nat}
    {l : List (FinExponent N)}
    (hreach : Relation.ReflTransGen (ControlledExtension d) l []) :
    l.length < controlledDepth N d := by
  by_contra hlt
  have hdepth : controlledDepth N d ≤ l.length := Nat.le_of_not_gt hlt
  have hempty : controlledLevel N d l.length = ∅ :=
    controlledLevel_empty_mono
      (controlledLevel_depth_eq_empty N d) hdepth
  have hmem : l ∈ controlledLevel N d l.length :=
    (mem_controlledLevel_iff l).2 ⟨rfl, hreach⟩
  rw [hempty] at hmem
  simp at hmem

end Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930

/-! Generic polynomial-representation lemmas extracted from registered
External/TenProofsLean433/MetricCodes.lean, namespace
MetricCodes.Spherical.HigherYoungCoprimeLeadingBuchberger. These lemmas do
not assume coprime leaders. They support the general critical-pair proof. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18BuchbergerRepresentation20260930

open MvPolynomial


theorem mem_ofList_iff_exists_linearCombination
    {σ K : Type*} [Field K]
    (fs : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    p ∈ Ideal.span {f | f ∈ fs} ↔
      ∃ g : {f : MvPolynomial σ K // f ∈ fs} →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K)
          (fun f : {f : MvPolynomial σ K // f ∈ fs} =>
            (f : MvPolynomial σ K)) g = p := by
  change p ∈ Ideal.span {f : MvPolynomial σ K | f ∈ fs} ↔ _
  have hrange :
      Set.range
          (fun f : {f : MvPolynomial σ K // f ∈ fs} =>
            (f : MvPolynomial σ K)) =
        {f : MvPolynomial σ K | f ∈ fs} := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      exact g.property
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  rw [← hrange, Finsupp.mem_ideal_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hg

def representationDegree {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) : m.syn :=
  g.support.sup fun i => m.toSyn (m.degree (b i * g i))

theorem degree_mul_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) (hi : g i ≠ 0) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  exact Finset.le_sup (f := fun j => m.toSyn (m.degree (b j * g j)))
    (Finsupp.mem_support_iff.mpr hi)

theorem degree_mul_le_representationDegree_all
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (i : ι) :
    m.toSyn (m.degree (b i * g i)) ≤ representationDegree m b g := by
  classical
  by_cases hi : g i = 0
  · simp [hi]
  · exact degree_mul_le_representationDegree m b g i hi

theorem exists_minimalRepresentation
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p) :
    ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p ∧
      ∀ h : ι →₀ MvPolynomial σ K,
        Finsupp.linearCombination (MvPolynomial σ K) b h = p →
          representationDegree m b g ≤ representationDegree m b h := by
  obtain ⟨g, hg⟩ := exists_minimalFor_of_wellFoundedLT
    (fun g : ι →₀ MvPolynomial σ K =>
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (representationDegree m b) hrep
  exact ⟨g, hg.prop, fun h hh => hg.le hh⟩

theorem degree_linearCombination_le_representationDegree
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K) :
    m.toSyn
      (m.degree (Finsupp.linearCombination (MvPolynomial σ K) b g)) ≤
        representationDegree m b g := by
  classical
  simpa [representationDegree, Finsupp.linearCombination_apply, Finsupp.sum,
    smul_eq_mul, mul_comm] using
      (m.degree_sum_le (s := g.support) (f := fun i => b i * g i))

theorem representationDegree_add_le
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g h : ι →₀ MvPolynomial σ K) :
    representationDegree m b (g + h) ≤
      representationDegree m b g ⊔ representationDegree m b h := by
  classical
  unfold representationDegree
  apply Finset.sup_le
  intro i _
  rw [Finsupp.add_apply, mul_add]
  exact le_trans m.degree_add_le
    (sup_le_sup (degree_mul_le_representationDegree_all m b g i)
      (degree_mul_le_representationDegree_all m b h i))

theorem representationDegree_lt_of_forall
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ i : ι, g i ≠ 0 →
      m.toSyn (m.degree (b i * g i)) < d) :
    representationDegree m b g < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  exact hterm i (Finsupp.mem_support_iff.mp hi)

theorem representationDegree_sum_lt
    {σ K ι α : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α)
    (g : α → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, representationDegree m b (g a) < d) :
    representationDegree m b (∑ a ∈ s, g a) < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [representationDegree] using hd
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt
        (representationDegree_add_le m b (g a) (∑ j ∈ s, g j))
        ((max_lt_iff).mpr
          ⟨hterm a (Finset.mem_insert_self _ _),
            ih (fun j hj => hterm j (Finset.mem_insert_of_mem hj))⟩)

theorem representationDegree_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b (∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply representationDegree_sum_lt m b s _ d hd
  intro a ha
  exact representationDegree_sum_lt m b t _ d hd (hterm a ha)

theorem representationDegree_add_sum_sum_lt
    {σ K ι α β : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (r : ι →₀ MvPolynomial σ K)
    (s : Finset α) (t : Finset β)
    (g : α → β → ι →₀ MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hr : representationDegree m b r < d)
    (hterm : ∀ a ∈ s, ∀ a' ∈ t,
      representationDegree m b (g a a') < d) :
    representationDegree m b
      (r + ∑ a ∈ s, ∑ a' ∈ t, g a a') < d := by
  apply lt_of_le_of_lt
    (representationDegree_add_le m b r (∑ a ∈ s, ∑ a' ∈ t, g a a'))
  exact (max_lt_iff).mpr
    ⟨hr, representationDegree_sum_sum_lt m b s t g d hd hterm⟩

theorem representationDegree_single_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (i : ι) (x : MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hx : b i * x = 0 ∨ m.toSyn (m.degree (b i * x)) < d) :
    representationDegree m b (Finsupp.single i x) < d := by
  classical
  apply representationDegree_lt_of_forall m b _ d hd
  intro j hj
  have hji : j = i := by
    by_contra hne
    exact hj (Finsupp.single_eq_of_ne hne)
  subst j
  rcases hx with hzero | hlt
  · simpa [hzero] using hd
  · simpa using hlt

theorem representationDegree_pair_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (i j : ι) (x y : MvPolynomial σ K)
    (d : m.syn) (hd : (⊥ : m.syn) < d)
    (hx : b i * x = 0 ∨ m.toSyn (m.degree (b i * x)) < d)
    (hy : b j * y = 0 ∨ m.toSyn (m.degree (b j * y)) < d) :
    representationDegree m b
      (Finsupp.single i x + Finsupp.single j y) < d := by
  exact lt_of_le_of_lt (representationDegree_add_le m b _ _)
    ((max_lt_iff).mpr
      ⟨representationDegree_single_lt m b i x d hd hx,
       representationDegree_single_lt m b j y d hd hy⟩)

theorem exists_topRepresentationIndex
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hg : g ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  classical
  have hsupport : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
  obtain ⟨i, hi, hmax⟩ :=
    Finset.sup_mem_of_nonempty
      (f := fun j => m.toSyn (m.degree (b j * g j))) hsupport
  exact ⟨i, Finsupp.mem_support_iff.mp hi, hmax⟩

theorem exists_topRepresentationIndex_of_ne_zero
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hp : p ≠ 0) :
    ∃ i : ι, g i ≠ 0 ∧
      m.toSyn (m.degree (b i * g i)) = representationDegree m b g := by
  apply exists_topRepresentationIndex m b g
  intro hg
  subst g
  exact hp (by simpa using hrep.symm)

theorem exists_degree_le_of_representationImprovement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ≠ 0)
    (p : MvPolynomial σ K)
    (hp : p ≠ 0)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (himprove : ∀ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p →
      m.toSyn (m.degree p) < representationDegree m b g →
        ∃ h : ι →₀ MvPolynomial σ K,
          Finsupp.linearCombination (MvPolynomial σ K) b h = p ∧
          representationDegree m b h < representationDegree m b g) :
    ∃ i : ι, m.degree (b i) ≤ m.degree p := by
  obtain ⟨g, hg, hminimal⟩ := exists_minimalRepresentation m b p hrep
  have hbound : m.toSyn (m.degree p) ≤ representationDegree m b g := by
    simpa [hg] using degree_linearCombination_le_representationDegree m b g
  have hnot : ¬ m.toSyn (m.degree p) < representationDegree m b g := by
    intro hlt
    obtain ⟨h, hh, hstrict⟩ := himprove g hg hlt
    exact (not_lt_of_ge (hminimal h hh)) hstrict
  have hdegree : m.toSyn (m.degree p) = representationDegree m b g :=
    le_antisymm hbound (le_of_not_gt hnot)
  obtain ⟨i, hi, htop⟩ :=
    exists_topRepresentationIndex_of_ne_zero m b p g hg hp
  refine ⟨i, ?_⟩
  have heq : m.degree (b i * g i) = m.degree p :=
    m.toSyn.injective (htop.trans hdegree.symm)
  rw [m.degree_mul (hb i) hi] at heq
  rw [← heq]
  exact self_le_add_right _ _

theorem top_leading_multiple_sPolynomial_decomposition
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (B : Finset ι)
    (b q : ι → MvPolynomial σ K)
    (d : m.syn)
    (hd : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (q i) * b i)) = d ∨
        m.leadingTerm (q i) * b i = 0)
    (hsum : m.toSyn
      (m.degree (∑ i ∈ B, m.leadingTerm (q i) * b i)) < d) :
    ∃ c : ι → ι → K,
      (∑ i ∈ B, m.leadingTerm (q i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (MvPolynomial.monomial
            (m.degree (q i * b i) ⊔ m.degree (q j * b j) -
              m.degree (b i) ⊔ m.degree (b j))
            (m.leadingCoeff (q i) * m.leadingCoeff (q j)) *
            m.sPolynomial (b i) (b j)) := by
  obtain ⟨c, hc⟩ := m.sPolynomial_decomposition'
    (fun i => m.leadingTerm (q i) * b i) hd hsum
  refine ⟨c, ?_⟩
  simpa only [m.sPolynomial_leadingTerm_mul'] using hc

theorem top_leadingTerm_sum_degree_lt
    {σ K ι : Type*} [Field K] [DecidableEq σ]
    (m : MonomialOrder σ)
    (b g : ι → MvPolynomial σ K)
    (s : Finset ι) (D : σ →₀ ℕ)
    (hbound : ∀ i ∈ s,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D)
    (htotal : m.toSyn
      (m.degree (∑ i ∈ s, b i * g i)) < m.toSyn D) :
    m.toSyn (m.degree
      (∑ i ∈ s.filter
        (fun i => m.degree (b i * g i) = D),
        m.leadingTerm (g i) * b i)) < m.toSyn D := by
  classical
  let T : Finset ι := s.filter
    (fun i => m.degree (b i * g i) = D)
  let q : MvPolynomial σ K :=
    ∑ i ∈ T, m.leadingTerm (g i) * b i
  have hdegree : m.toSyn (m.degree q) ≤ m.toSyn D := by
    calc
      m.toSyn (m.degree q) ≤
          T.sup (fun i =>
            m.toSyn (m.degree (m.leadingTerm (g i) * b i))) :=
        m.degree_sum_le
      _ ≤ m.toSyn D := by
        apply Finset.sup_le
        intro i hi
        have hitop := (Finset.mem_filter.mp hi).2
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
  have hcoeff : q.coeff D =
      (∑ i ∈ s, b i * g i).coeff D := by
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
    dsimp [q, T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hitop : m.degree (b i * g i) = D
    · simp only [hitop, ↓reduceIte]
      have hlead :
          m.degree (m.leadingTerm (g i) * b i) = D := by
        rw [m.degree_leadingTerm_mul, mul_comm, hitop]
      calc
        (m.leadingTerm (g i) * b i).coeff D =
            m.leadingCoeff (m.leadingTerm (g i) * b i) := by
              rw [MonomialOrder.leadingCoeff, hlead]
        _ = m.leadingCoeff (b i * g i) := by
              simp [m.leadingCoeff_mul, mul_comm]
        _ = (b i * g i).coeff D := by
              rw [MonomialOrder.leadingCoeff, hitop]
    · simp only [hitop, ↓reduceIte]
      have hlt : m.toSyn (m.degree (b i * g i)) < m.toSyn D :=
        lt_of_le_of_ne (hbound i hi) (by
          intro h
          exact hitop (m.toSyn.injective h))
      exact (m.coeff_eq_zero_of_lt hlt).symm
  have hcoeffzero : q.coeff D = 0 := by
    rw [hcoeff]
    exact m.coeff_eq_zero_of_lt htotal
  have hD : D ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at htotal
    exact (not_lt_bot htotal)
  apply lt_of_le_of_ne hdegree
  intro heq
  have hdeg : m.degree q = D := m.toSyn.injective heq
  have hq : q ≠ 0 := by
    intro hzero
    apply hD
    simpa [hzero] using hdeg.symm
  exact (m.coeff_degree_ne_zero_iff.mpr hq)
    (by simpa [hdeg] using hcoeffzero)

theorem linearCombination_top_reassembly
    {R ι : Type*} [CommRing R]
    (b : ι → R) (g : ι →₀ R) (B : Finset ι)
    (u : ι → R) (v w : ι → ι → R)
    (hreplace :
      (∑ i ∈ B, u i * b i) =
        ∑ i ∈ B, ∑ j ∈ B, (v i j * b i + w i j * b j)) :
    Finsupp.linearCombination R b
        (g - ∑ i ∈ B, Finsupp.single i (u i) +
          ∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i (v i j) + Finsupp.single j (w i j))) =
      Finsupp.linearCombination R b g := by
  classical
  have hremove :
      Finsupp.linearCombination R b
          (∑ i ∈ B, Finsupp.single i (u i)) =
        ∑ i ∈ B, u i * b i := by
    simp [Finsupp.linearCombination_single, smul_eq_mul]
  have hrestore :
      Finsupp.linearCombination R b
          (∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i (v i j) + Finsupp.single j (w i j))) =
        ∑ i ∈ B, ∑ j ∈ B, (v i j * b i + w i j * b j) := by
    simp [Finsupp.linearCombination_single, smul_eq_mul]
  rw [map_add, map_sub, hremove, hrestore, hreplace]
  ring

theorem linearCombination_buchberger_reassembly
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (c : ι → ι → K)
    (P : ι → ι → MvPolynomial σ K)
    (hreplace :
      (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j))) :
    Finsupp.linearCombination (MvPolynomial σ K) b
        (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i)) +
          ∑ i ∈ B, ∑ j ∈ B,
            (Finsupp.single i
              (c i j • (P i j * (m.leadingTerm (b j) - b j))) +
             Finsupp.single j
              (c i j • (P i j * (b i - m.leadingTerm (b i)))))) =
      Finsupp.linearCombination (MvPolynomial σ K) b g := by
  apply linearCombination_top_reassembly b g B
    (fun i => m.leadingTerm (g i))
    (fun i j => c i j • (P i j * (m.leadingTerm (b j) - b j)))
    (fun i j => c i j • (P i j * (b i - m.leadingTerm (b i))))
  calc
    (∑ i ∈ B, m.leadingTerm (g i) * b i) =
        ∑ i ∈ B, ∑ j ∈ B, c i j •
          (P i j * ((m.leadingTerm (b j) - b j) * b i +
            (b i - m.leadingTerm (b i)) * b j)) := hreplace
    _ = ∑ i ∈ B, ∑ j ∈ B,
          ((c i j • (P i j * (m.leadingTerm (b j) - b j))) * b i +
            (c i j • (P i j * (b i - m.leadingTerm (b i)))) * b j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [Algebra.smul_def]
      ring

theorem representationDegree_strip_top_leading_terms_lt
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (g : ι →₀ MvPolynomial σ K)
    (B : Finset ι)
    (d : m.syn)
    (hd : (⊥ : m.syn) < d)
    (hb : ∀ i : ι, b i ≠ 0)
    (hbound : ∀ i : ι,
      m.toSyn (m.degree (b i * g i)) ≤ d)
    (hB : ∀ i : ι,
      i ∈ B ↔ g i ≠ 0 ∧ m.toSyn (m.degree (b i * g i)) = d) :
    representationDegree m b
      (g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) < d := by
  classical
  apply (Finset.sup_lt_iff hd).mpr
  intro i hi
  have hcoefficient :
      (g - ∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i ≠ 0 :=
    Finsupp.mem_support_iff.mp hi
  have hslice :
      (∑ j ∈ B, Finsupp.single j (m.leadingTerm (g j))) i =
        if i ∈ B then m.leadingTerm (g i) else 0 := by
    simp [Finsupp.single_apply]
  rw [Finsupp.sub_apply, hslice] at hcoefficient ⊢
  by_cases hiB : i ∈ B
  · simp only [if_pos hiB] at hcoefficient ⊢
    obtain ⟨hgi, htop⟩ := (hB i).mp hiB
    have hdegree := m.degree_ne_zero_of_sub_leadingTerm_ne_zero hcoefficient
    have hsmall := m.degree_sub_leadingTerm_lt_degree hdegree
    rw [m.degree_mul (hb i) hcoefficient, map_add]
    calc
      m.toSyn (m.degree (b i)) +
          m.toSyn (m.degree (g i - m.leadingTerm (g i))) <
        m.toSyn (m.degree (b i)) + m.toSyn (m.degree (g i)) :=
          by simpa [add_comm] using
            add_lt_add_right hsmall (m.toSyn (m.degree (b i)))
      _ = d := by
        rw [← map_add, ← m.degree_mul (hb i) hgi]
        exact htop
  · simp only [if_neg hiB, sub_zero] at hcoefficient ⊢
    exact lt_of_le_of_ne (hbound i)
      (fun heq => hiB ((hB i).mpr ⟨hcoefficient, heq⟩))


end Mathproof.Problem18BuchbergerRepresentation20260930

end

/-! General critical-pair correctness using small S-polynomial representations.
This removes the pairwise-coprime assumption in the retrieved MetricCodes proof.
The proof uses explicit critical-pair representations. -/
noncomputable section
open scoped BigOperators
namespace Mathproof.Problem18GeneralBuchberger20260930
open MvPolynomial
open Mathproof.Problem18BuchbergerRepresentation20260930
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908

theorem monomial_correction_lt {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ) (b : ι → MvPolynomial σ K)
    (q : ι →₀ MvPolynomial σ K) (P : MvPolynomial σ K)
    (D E : σ →₀ ℕ) (hD : (⊥ : m.syn) < m.toSyn D)
    (hE : E ≤ D) (hP : m.toSyn (m.degree P) ≤ m.toSyn (D-E))
    (hq : ∀ k, q k ≠ 0 → m.toSyn (m.degree (b k * q k)) < m.toSyn E) :
    representationDegree m b (P • q) < m.toSyn D := by
  apply representationDegree_lt_of_forall m b _ _ hD
  intro k hk
  have hqk : q k ≠ 0 := by
    intro hz
    apply hk
    simp [Finsupp.smul_apply, hz]
  change m.toSyn (m.degree (b k * (P * q k))) < m.toSyn D
  rw [mul_left_comm]
  calc
    m.toSyn (m.degree (P * (b k * q k))) ≤
        m.toSyn (m.degree P) + m.toSyn (m.degree (b k * q k)) := by
      simpa only [map_add] using m.degree_mul_le (f := P) (g := b k * q k)
    _ < m.toSyn (D-E) + m.toSyn E := add_lt_add_of_le_of_lt hP (hq k hqk)
    _ = m.toSyn D := by rw [← map_add, tsub_add_cancel_of_le hE]

theorem general_representation_improvement
    {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ)
    (b : ι → MvPolynomial σ K)
    (hb : ∀ i : ι, b i ≠ 0)
    (pairs : ι → ι → ι →₀ MvPolynomial σ K)
    (hpairs : ∀ i j, Finsupp.linearCombination (MvPolynomial σ K) b (pairs i j) =
      m.sPolynomial (b i) (b j))
    (hsmall : ∀ i j k, pairs i j k ≠ 0 →
      m.toSyn (m.degree (b k * pairs i j k)) <
        m.toSyn (m.degree (b i) ⊔ m.degree (b j)))
    (g : ι →₀ MvPolynomial σ K)
    (p : MvPolynomial σ K)
    (hrep : Finsupp.linearCombination (MvPolynomial σ K) b g = p)
    (hbad : m.toSyn (m.degree p) < representationDegree m b g)
    (hresidual :
      representationDegree m b
        (g - ∑ i ∈ g.support.filter
            (fun i => m.toSyn (m.degree (b i * g i)) =
              representationDegree m b g),
          Finsupp.single i (m.leadingTerm (g i))) <
        representationDegree m b g) :
    ∃ g' : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g' = p ∧
        representationDegree m b g' < representationDegree m b g := by
  classical
  let d : m.syn := representationDegree m b g
  let D : σ →₀ ℕ := m.toSyn.symm d
  let B : Finset ι := g.support.filter
    (fun i => m.toSyn (m.degree (b i * g i)) = d)
  have hd : (⊥ : m.syn) < d :=
    lt_of_le_of_lt bot_le hbad
  have hsum : (∑ i ∈ g.support, b i * g i) = p := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum,
      smul_eq_mul, mul_comm] using hrep
  have htotal :
      m.toSyn (m.degree (∑ i ∈ g.support, b i * g i)) <
        m.toSyn D := by
    rw [hsum]
    simpa [D] using hbad
  have hbound : ∀ i ∈ g.support,
      m.toSyn (m.degree (b i * g i)) ≤ m.toSyn D := by
    intro i hi
    simpa [D, d] using
      degree_mul_le_representationDegree m b g i
        (Finsupp.mem_support_iff.mp hi)
  have htopcancel :
      m.toSyn (m.degree
        (∑ i ∈ B, m.leadingTerm (g i) * b i)) < d := by
    have hfilter :
        g.support.filter (fun i => m.degree (b i * g i) = D) = B := by
      ext i
      simp only [B, Finset.mem_filter]
      change
        (i ∈ g.support ∧ m.degree (b i * g i) = D) ↔
          (i ∈ g.support ∧ m.toSyn (m.degree (b i * g i)) = d)
      constructor
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        rw [hdegree]
        simp [D]
      · rintro ⟨hi, hdegree⟩
        refine ⟨hi, ?_⟩
        apply m.toSyn.injective
        simpa [D] using hdegree
    simpa [hfilter, D] using
      top_leadingTerm_sum_degree_lt m b (fun i => g i)
        g.support D hbound htotal
  have htop : ∀ i ∈ B,
      m.toSyn (m.degree (m.leadingTerm (g i) * b i)) = d ∨
        m.leadingTerm (g i) * b i = 0 := by
    intro i hi
    left
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [m.degree_leadingTerm_mul, mul_comm] using hi'
  obtain ⟨c, hc⟩ := top_leading_multiple_sPolynomial_decomposition
    m B b (fun i => g i) d htop htopcancel
  let P : ι → ι → MvPolynomial σ K := fun i j =>
    MvPolynomial.monomial
      (m.degree (g i * b i) ⊔ m.degree (g j * b j) -
        m.degree (b i) ⊔ m.degree (b j))
      (m.leadingCoeff (g i) * m.leadingCoeff (g j))
  let residual := g - ∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))
  let correction : ι → ι → ι →₀ MvPolynomial σ K := fun i j =>
    (c i j • P i j) • pairs i j
  refine ⟨residual + ∑ i ∈ B, ∑ j ∈ B, correction i j, ?_, ?_⟩
  · have hremove : Finsupp.linearCombination (MvPolynomial σ K) b
        (∑ i ∈ B, Finsupp.single i (m.leadingTerm (g i))) =
        ∑ i ∈ B, m.leadingTerm (g i) * b i := by
      simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    have hrestore : Finsupp.linearCombination (MvPolynomial σ K) b
        (∑ i ∈ B, ∑ j ∈ B, correction i j) =
        ∑ i ∈ B, m.leadingTerm (g i) * b i := by
      rw [hc]
      simp only [map_sum, correction, map_smul, hpairs, smul_eq_mul, P,
        smul_mul_assoc]
    simp only [map_add, residual, map_sub, hremove, hrestore, sub_add_cancel, hrep]
  · apply representationDegree_add_sum_sum_lt m b residual B B correction d hd
    · exact hresidual
    · intro i hi j hj
      have heq : ∀ k ∈ B, m.degree (g k * b k) = D := by
        intro k hk
        apply m.toSyn.injective
        simpa [mul_comm, D] using (Finset.mem_filter.mp hk).2
      have hgi : g i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hi).1
      have hgj : g j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
      have hE : m.degree (b i) ⊔ m.degree (b j) ≤ D := by
        apply sup_le
        · rw [← heq i hi, m.degree_mul hgi (hb i)]
          exact self_le_add_left _ _
        · rw [← heq j hj, m.degree_mul hgj (hb j)]
          exact self_le_add_left _ _
      have hP : m.toSyn (m.degree (c i j • P i j)) ≤
          m.toSyn (D - (m.degree (b i) ⊔ m.degree (b j))) := by
        apply (m.degree_smul_le (r := c i j) (f := P i j)).trans
        dsimp [P]
        rw [heq i hi, heq j hj, sup_idem]
        exact m.degree_monomial_le (m.leadingCoeff (g i) * m.leadingCoeff (g j))
      simpa only [correction, D, AddEquiv.apply_symm_apply] using
        monomial_correction_lt m b (pairs i j) (c i j • P i j) D
          (m.degree (b i) ⊔ m.degree (b j)) (by simpa [D] using hd)
          hE hP (hsmall i j)

/-- General small-critical-pair certificates imply the leading-divisibility
property of a Groebner family; no coprimality assumption is required. -/
theorem leading_divisibility_of_small_pairs {σ K ι : Type*} [Field K]
    (m : MonomialOrder σ) (b : ι → MvPolynomial σ K)
    (hb : ∀ i, b i ≠ 0)
    (pairs : ι → ι → ι →₀ MvPolynomial σ K)
    (hpairs : ∀ i j, Finsupp.linearCombination (MvPolynomial σ K) b (pairs i j) =
      m.sPolynomial (b i) (b j))
    (hsmall : ∀ i j k, pairs i j k ≠ 0 →
      m.toSyn (m.degree (b k * pairs i j k)) <
        m.toSyn (m.degree (b i) ⊔ m.degree (b j)))
    (p : MvPolynomial σ K) (hp : p ≠ 0)
    (hrep : ∃ g : ι →₀ MvPolynomial σ K,
      Finsupp.linearCombination (MvPolynomial σ K) b g = p) :
    ∃ i, m.degree (b i) ≤ m.degree p := by
  classical
  apply exists_degree_le_of_representationImprovement m b hb p hp hrep
  intro g hg hbad
  apply general_representation_improvement m b hb pairs hpairs hsmall g p hg hbad
  apply representationDegree_strip_top_leading_terms_lt m b g _ _
    (lt_of_le_of_lt bot_le hbad) hb
    (degree_mul_le_representationDegree_all m b g)
  intro i
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]

end Mathproof.Problem18GeneralBuchberger20260930

end

open scoped BigOperators
noncomputable section
namespace TensorNetworkHomogeneousElimination
open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open Mathproof.Problem18GeneralBuchberger20260930
open Mathproof.Meta.Problem18BoundedControlledDickson20260930
open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
variable {N : Nat} {K : Type*} [Field K]

abbrev Reducer (G : Set (MvPolynomial (Fin N) K)) := {g // g ∈ G ∧ g ≠ 0}

theorem sPolynomial_mem_span (m : MonomialOrder (Fin N))
    (G : Set (MvPolynomial (Fin N) K)) {f g : MvPolynomial (Fin N) K}
    (hf : f ∈ G) (hg : g ∈ G) : m.sPolynomial f g ∈ generatedIdeal G := by
  rw [MonomialOrder.sPolynomial_def]
  exact (generatedIdeal G).sub_mem
    (Ideal.mul_mem_left _ _ (Ideal.subset_span hf))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span hg))

private theorem homComponent_mul_of_left_homogeneous
    {f : MvPolynomial (Fin N) K} {a : ℕ} (hf : f.IsHomogeneous a)
    (q : MvPolynomial (Fin N) K) (n : ℕ) :
    homogeneousComponent n (f * q) =
      if a ≤ n then f * homogeneousComponent (n-a) q else 0 := by
  classical
  by_cases h : a ≤ n
  · rw [if_pos h]
    have hs : homogeneousComponent (n-a)
        (∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q) =
        homogeneousComponent (n-a) q := by rw [sum_homogeneousComponent]
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum, ← hs, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hqi : (homogeneousComponent i q).IsHomogeneous i :=
      homogeneousComponent_isHomogeneous _ _
    rw [homogeneousComponent_of_mem (hf.mul hqi), homogeneousComponent_of_mem hqi]
    have heq : (n = a + i) ↔ (n-a = i) := by omega
    by_cases he : n-a = i
    · simp [heq.mpr he]
    · simp [he, mt heq.mp he]
  · rw [if_neg h, ← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous i q)),
      if_neg (by omega)]

private theorem leading_total_degree (m : MonomialOrder (Fin N))
    {f : MvPolynomial (Fin N) K} (hf : f ≠ 0)
    (hhom : f.IsHomogeneous f.totalDegree) :
    (m.degree f).degree = f.totalDegree := by
  rw [Finsupp.degree_apply]
  exact (hhom.degree_eq_sum_deg_support (m.degree_mem_support hf)).symm

private theorem homogeneous_sPolynomial (m : MonomialOrder (Fin N))
    {f g : MvPolynomial (Fin N) K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfh : f.IsHomogeneous f.totalDegree) (hgh : g.IsHomogeneous g.totalDegree) :
    (m.sPolynomial f g).IsHomogeneous (m.degree f ⊔ m.degree g).degree := by
  have hdf := leading_total_degree m hf hfh
  have hdg := leading_total_degree m hg hgh
  rw [m.sPolynomial_def]
  apply IsHomogeneous.sub
  · have ht : ((m.degree f ⊔ m.degree g) - m.degree f).degree + f.totalDegree =
        (m.degree f ⊔ m.degree g).degree := by
      rw [← hdf, ← map_add, tsub_add_cancel_of_le le_sup_left]
    rw [← ht]
    exact (isHomogeneous_monomial _ rfl).mul hfh
  · have ht : ((m.degree f ⊔ m.degree g) - m.degree g).degree + g.totalDegree =
        (m.degree f ⊔ m.degree g).degree := by
      rw [← hdg, ← map_add, tsub_add_cancel_of_le le_sup_right]
    rw [← ht]
    exact (isHomogeneous_monomial _ rfl).mul hgh

private theorem homogeneous_division (m : MonomialOrder (Fin N))
    {ι : Type*} (b : ι → MvPolynomial (Fin N) K)
    (hb : ∀ i, b i ≠ 0) (hbh : ∀ i, (b i).IsHomogeneous (b i).totalDegree)
    (f : MvPolynomial (Fin N) K) (n : ℕ) (hf : f.IsHomogeneous n) :
    ∃ (q : ι →₀ MvPolynomial (Fin N) K) (r : MvPolynomial (Fin N) K),
      f = Finsupp.linearCombination _ b q + r ∧
      (∀ i, m.toSyn (m.degree (b i * q i)) ≤ m.toSyn (m.degree f)) ∧
      (∀ c ∈ r.support, ∀ i, ¬ m.degree (b i) ≤ c) ∧ r.IsHomogeneous n := by
  classical
  obtain ⟨q, r, heq, hq, hr⟩ := m.div
    (fun i => isUnit_iff_ne_zero.mpr (m.leadingCoeff_ne_zero_iff.mpr (hb i))) f
  let chooseQ (i : ι) := if (b i).totalDegree ≤ n then
    homogeneousComponent (n-(b i).totalDegree) (q i) else 0
  have hzero (i : ι) (hi : i ∉ q.support) : chooseQ i = 0 := by
    simp [chooseQ, Finsupp.notMem_support_iff.mp hi]
  let a : ι →₀ MvPolynomial (Fin N) K := Finsupp.onFinset q.support chooseQ (fun i hi => not_not.mp (mt (hzero i) hi))
  let r' := homogeneousComponent n r
  have ha (i : ι) : a i = chooseQ i := rfl
  have haSup : a.support ⊆ q.support := Finsupp.support_onFinset_subset
  have haMul (i : ι) : b i * a i = homogeneousComponent n (b i * q i) := by
    rw [homComponent_mul_of_left_homogeneous (hbh i), ha]
    unfold chooseQ
    split_ifs <;> simp
  refine ⟨a, r', ?_, ?_, ?_, homogeneousComponent_isHomogeneous _ _⟩
  · have h := congrArg (homogeneousComponent n) heq
    rw [homogeneousComponent_eq_self hf, map_add] at h
    rw [h]
    congr 1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, map_sum, mul_comm]
    rw [Finset.sum_subset haSup]
    · apply Finset.sum_congr rfl
      intro i hi
      convert (haMul i).symm using 1
    · intro i hi hia
      simp [Finsupp.notMem_support_iff.mp hia]
  · intro i
    rw [haMul i]
    apply (m.degree_le_degree_of_support_subset ?_).trans (hq i)
    rw [support_homogeneousComponent]
    exact Finset.filter_subset _ _
  · intro c hc i
    apply hr c _ i
    have hc' : c ∈ (homogeneousComponent n r).support := hc
    rw [support_homogeneousComponent] at hc'
    exact (Finset.mem_filter.mp hc').1

private theorem homogeneous_small_obstruction (m : MonomialOrder (Fin N))
    (G : Set (MvPolynomial (Fin N) K)) (D : Nat)
    (hdegree : ∀ g ∈ G, g.totalDegree ≤ D ∧ g.IsHomogeneous g.totalDegree)
    (hnot : ¬ IsGroebner m G) :
    ∃ r : MvPolynomial (Fin N) K, r ≠ 0 ∧ r ∈ generatedIdeal G ∧
      IsReduced m G r ∧ r.totalDegree ≤ 2*D ∧ r.IsHomogeneous r.totalDegree := by
  classical
  by_contra hnone
  push Not at hnone
  let b : Reducer G → MvPolynomial (Fin N) K := fun g => g.val
  have hb : ∀ i, b i ≠ 0 := fun i => i.property.2
  have hcert : ∀ i j : Reducer G, ∃ q : Reducer G →₀ MvPolynomial (Fin N) K,
      Finsupp.linearCombination _ b q = m.sPolynomial (b i) (b j) ∧
      ∀ k, q k ≠ 0 → m.toSyn (m.degree (b k*q k)) <
        m.toSyn (m.degree (b i) ⊔ m.degree (b j)) := by
    intro i j
    by_cases hz : m.sPolynomial (b i) (b j) = 0
    · exact ⟨0, by simp [hz], by simp⟩
    have hbh (i : Reducer G) : (b i).IsHomogeneous (b i).totalDegree :=
      (hdegree (b i) i.property.1).2
    have hs := homogeneous_sPolynomial m (hb i) (hb j) (hbh i) (hbh j)
    obtain ⟨q,r,heq,hq,hr,hrh⟩ :=
      homogeneous_division m b hb hbh _ _ hs
    have hrepI : Finsupp.linearCombination _ b q ∈ generatedIdeal G := by
      rw [Finsupp.linearCombination_apply]
      exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span k.property.1))
    have hrI : r ∈ generatedIdeal G := by
      have hs := sPolynomial_mem_span m G i.property.1 j.property.1
      rw [heq] at hs
      simpa using (generatedIdeal G).sub_mem hs hrepI
    have hred : IsReduced m G r := by
      intro d hd g hg hg0
      exact hr d hd ⟨g,hg,hg0⟩
    have hrd : r.totalDegree ≤ 2*D := by
      calc
        _ ≤ (m.degree (b i) ⊔ m.degree (b j)).degree := hrh.totalDegree_le
        _ ≤ (m.degree (b i) + m.degree (b j)).degree :=
          Finsupp.degree_mono (sup_le (self_le_add_right _ _) (self_le_add_left _ _))
        _ = (b i).totalDegree + (b j).totalDegree := by
          rw [map_add, leading_total_degree m (hb i) (hbh i),
            leading_total_degree m (hb j) (hbh j)]
        _ ≤ _ := by
          have hi := (hdegree (b i) i.property.1).1
          have hj := (hdegree (b j) j.property.1).1
          omega
    have hr0 : r = 0 := by
      by_contra hr0
      exact hnone r hr0 hrI hred hrd (hrh.totalDegree hr0 ▸ hrh)
    refine ⟨q, by simpa [hr0] using heq.symm, ?_⟩
    intro k hk
    exact (hq k).trans_lt (m.degree_sPolynomial_lt_sup_degree hz)
  choose pairs hpairs hsmall using hcert
  apply hnot
  intro f hf hf0
  have hspan : generatedIdeal G = Ideal.span (Set.range b) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro f hf
      by_cases hf0 : f = 0
      · simp [hf0]
      · exact Ideal.subset_span ⟨⟨f,hf,hf0⟩,rfl⟩
    · apply Ideal.span_le.mpr
      rintro f ⟨i,rfl⟩
      exact Ideal.subset_span i.property.1
  rw [hspan] at hf
  obtain ⟨q,hq⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hf
  have hrep : ∃ q, Finsupp.linearCombination (MvPolynomial (Fin N) K) b q = f := by
    refine ⟨q,?_⟩
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hq
  obtain ⟨i,hi⟩ := leading_divisibility_of_small_pairs m b hb pairs hpairs hsmall f hf0 hrep
  exact ⟨b i,i.property.1,hb i,hi⟩

private theorem homogeneous_completion_alternative (m : MonomialOrder (Fin N))
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d ∧ f.IsHomogeneous f.totalDegree) (n : Nat) :
    (∃ G : Finset (MvPolynomial (Fin N) K),
      IsBasisFor m (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) ∧
      ∀ g ∈ G, g.totalDegree ≤ d*2^n ∧ g.IsHomogeneous g.totalDegree) ∨
    (∃ G : Finset (MvPolynomial (Fin N) K), ∃ l : List (FinExponent N),
      l.length = n ∧ Relation.ReflTransGen (ControlledExtension d) l [] ∧
      generatedIdeal (G : Set (MvPolynomial (Fin N) K)) = generatedIdeal (F : Set (MvPolynomial (Fin N) K)) ∧
      (∀ g ∈ G, g.totalDegree ≤ d*2^n ∧ g.IsHomogeneous g.totalDegree) ∧
      ∀ a ∈ l, ∃ g ∈ G, g ≠ 0 ∧ m.degree g = a) := by
  classical
  induction n with
  | zero =>
      right
      refine ⟨F,[],rfl,Relation.ReflTransGen.refl,rfl,?_,by simp⟩
      simpa using hF
  | succ n ih =>
      have hmono : d*2^n ≤ d*2^(n+1) := by
        exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
      rcases ih with ⟨G,hGB,hdeg⟩ | ⟨G,l,hlen,hreach,hspan,hdeg,hcover⟩
      · exact Or.inl ⟨G,hGB,fun g hg => ⟨(hdeg g hg).1.trans hmono, (hdeg g hg).2⟩⟩
      · by_cases hGB : IsGroebner m (G : Set (MvPolynomial (Fin N) K))
        · exact Or.inl ⟨G,⟨hGB,hspan⟩,fun g hg => ⟨(hdeg g hg).1.trans hmono, (hdeg g hg).2⟩⟩
        · right
          obtain ⟨r,hr0,hrI,hred,hrdeg,hrhom⟩ :=
            homogeneous_small_obstruction m (G : Set (MvPolynomial (Fin N) K)) (d*2^n) hdeg hGB
          have hrbound : r.totalDegree ≤ d*2^(n+1) := by
            calc r.totalDegree ≤ 2*(d*2^n) := hrdeg
                 _ = d*2^(n+1) := by rw [pow_succ]; ring
          have hfresh : ∀ a ∈ l, ¬ ExponentDivides a (m.degree r) := by
            intro a ha
            obtain ⟨g,hg,hg0,hga⟩ := hcover a ha
            rw [← hga]
            exact hred (m.degree r) (m.degree_mem_support hr0) g hg hg0
          have hcoord : ∀ i, m.degree r i ≤ d*2^(l.length+1) := by
            intro i
            rw [hlen]
            exact (Finsupp.le_degree i (m.degree r)).trans
              (by rwa [leading_total_degree m hr0 hrhom])
          have hnewspan : generatedIdeal (insert r (G : Set (MvPolynomial (Fin N) K))) = generatedIdeal (G : Set (MvPolynomial (Fin N) K)) := by
            apply le_antisymm
            · apply Ideal.span_le.mpr
              intro f hf
              rcases Set.mem_insert_iff.mp hf with rfl | hf
              · exact hrI
              · exact Ideal.subset_span hf
            · exact Ideal.span_mono (Set.subset_insert _ _)
          refine ⟨insert r G,m.degree r :: l,by simp [hlen],
            Relation.ReflTransGen.head ⟨m.degree r,rfl,hfresh,hcoord⟩ hreach,
            ?_,?_,?_⟩
          · simpa only [Finset.coe_insert] using hnewspan.trans hspan
          · intro g hg
            rcases Finset.mem_insert.mp hg with rfl | hg
            · exact ⟨hrbound, hrhom⟩
            · exact ⟨(hdeg g hg).1.trans hmono, (hdeg g hg).2⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨r,Finset.mem_insert_self _ _,hr0,rfl⟩
            · obtain ⟨g,hg,hg0,hga⟩ := hcover a ha
              exact ⟨g,Finset.mem_insert_of_mem hg,hg0,hga⟩

/-- Every finite family in N variables of total degree at most d admits an
actual finite Groebner basis whose degree is bounded by a computable function
of N and d alone. No coefficient data enters the bound. -/
theorem exists_uniform_bounded_homogeneous_groebner (m : MonomialOrder (Fin N))
    (F : Finset (MvPolynomial (Fin N) K)) (d : Nat)
    (hF : ∀ f ∈ F, f.totalDegree ≤ d ∧ f.IsHomogeneous f.totalDegree) :
    ∃ G : Finset (MvPolynomial (Fin N) K),
      IsBasisFor m (generatedIdeal (F : Set (MvPolynomial (Fin N) K))) (G : Set (MvPolynomial (Fin N) K)) ∧
      ∀ g ∈ G, g.totalDegree ≤ d*2^(controlledDepth N d) ∧ g.IsHomogeneous g.totalDegree := by
  rcases homogeneous_completion_alternative m F d hF (controlledDepth N d) with h | h
  · exact h
  · obtain ⟨G,l,hlen,hreach,_⟩ := h
    have hlt := controlled_history_length_lt_depth hreach
    omega

end TensorNetworkHomogeneousElimination


end

end

section

open scoped MonomialOrder
noncomputable section

namespace TensorNetworkLexElimination

open MvPolynomial MonomialOrder
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
variable {N : Nat} {K : Type*} [Field K]

/-- Every variable used by the polynomial lies outside the first p indices. -/
def OutputOnly (p : ℕ) (f : MvPolynomial (Fin N) K) : Prop :=
  ∀ j ∈ f.vars, p ≤ j.val

private theorem lex_zero_of_le {p : ℕ} {a b : Fin N →₀ ℕ}
    (h : a ≼[lex] b) (hb : ∀ j : Fin N, j.val < p → b j = 0) :
    ∀ j : Fin N, j.val < p → a j = 0 := by
  rw [MonomialOrder.lex_le_iff] at h
  rcases lt_or_eq_of_le h with hlt | heq
  · obtain ⟨i, hprefix, hi⟩ := Finsupp.Lex.lt_iff.mp hlt
    change a i < b i at hi
    have hip : p ≤ i.val := by
      by_contra! hbad
      rw [hb i hbad] at hi
      omega
    intro j hj
    have hji : j < i := Fin.lt_iff_val_lt_val.mpr (hj.trans_le hip)
    exact (hprefix j hji).trans (hb j hj)
  · have hab : a = b := congrArg ofLex heq
    subst b
    exact hb

private theorem lex_leading_parameters_zero {p : ℕ} {f : MvPolynomial (Fin N) K}
    (hfo : OutputOnly p f) : ∀ j : Fin N, j.val < p → lex.degree f j = 0 := by
  intro j hj
  by_cases hf : f = 0
  · simp [hf]
  · apply mem_support_notMem_vars_zero (lex.degree_mem_support hf)
    exact fun hm => (Nat.not_le_of_gt hj) (hfo j hm)

theorem outputOnly_of_lex_degree_zero {p : ℕ} {g : MvPolynomial (Fin N) K}
    (hg : ∀ j : Fin N, j.val < p → lex.degree g j = 0) : OutputOnly p g := by
  intro j hj
  by_contra! hbad
  obtain ⟨c, hc, hjc⟩ := (mem_vars_iff_mem_support j).mp hj
  exact (Finsupp.mem_support_iff.mp hjc) (lex_zero_of_le (lex.le_degree hc) hg j hbad)

/-- A lexicographic Gröbner basis generates its elimination ideal by its
basis members containing only the retained variables. -/
theorem mem_span_of_outputOnly_of_lex_basis {p : ℕ} {f : MvPolynomial (Fin N) K}
    {J : Ideal (MvPolynomial (Fin N) K)} {G : Set (MvPolynomial (Fin N) K)}
    (hf : f ∈ J) (hfo : OutputOnly p f) (hG : IsBasisFor lex J G) :
    f ∈ Ideal.span {g | g ∈ G ∧ OutputOnly p g} := by
  classical
  let b (i : {g // g ∈ G ∧ g ≠ 0}) : MvPolynomial (Fin N) K := i.val
  have hb (i : {g // g ∈ G ∧ g ≠ 0}) : b i ≠ 0 := i.property.2
  obtain ⟨q, r, hfr, hq, hr⟩ := lex.div (b := b)
    (fun i => isUnit_iff_ne_zero.mpr (lex.leadingCoeff_ne_zero_iff.mpr (hb i))) f
  have hcomb : Finsupp.linearCombination _ b q ∈ generatedIdeal G := by
    rw [Finsupp.linearCombination_apply]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span i.property.1))
  have hrJ : r ∈ generatedIdeal G := by
    rw [← hG.2] at hf
    rw [hfr] at hf
    simpa using (generatedIdeal G).sub_mem hf hcomb
  have hr0 : r = 0 := by
    by_contra hn
    obtain ⟨g, hg, hg0, hdiv⟩ := hG.1 r hrJ hn
    exact hr (lex.degree r) (lex.degree_mem_support hn) ⟨g,hg,hg0⟩ hdiv
  rw [hfr, hr0, add_zero, Finsupp.linearCombination_apply]
  apply Ideal.sum_mem
  intro i hi
  have hqi : q i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hproduct := lex_zero_of_le (hq i) (lex_leading_parameters_zero hfo)
  have hbi : OutputOnly p (b i) := by
    apply outputOnly_of_lex_degree_zero
    intro j hj
    have hz := hproduct j hj
    rw [lex.degree_mul (hb i) hqi, Finsupp.add_apply] at hz
    omega
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (show b i ∈ {g | g ∈ G ∧ OutputOnly p g}
    from ⟨i.property.1, hbi⟩))

end TensorNetworkLexElimination


end

end

section

open scoped BigOperators
noncomputable section

namespace TensorNetworkLexElimination
open MvPolynomial
variable {K : Type*} [Field K]

theorem outputOnly_rename_fin_natAdd {p m : ℕ} (g : MvPolynomial (Fin m) K) :
    OutputOnly p (rename (Fin.natAdd p) g) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_vars_rename _ _ hj
  simp

theorem exists_rename_fin_natAdd_of_outputOnly {p m : ℕ}
    {f : MvPolynomial (Fin (p + m)) K} (h : OutputOnly p f) :
    ∃ g : MvPolynomial (Fin m) K, rename (Fin.natAdd p) g = f := by
  apply exists_rename_eq_of_vars_subset_range f (Fin.natAdd p)
  · intro i j e
    apply Fin.ext
    have := congrArg Fin.val e
    simp only [Fin.val_natAdd] at this
    omega
  · intro j hj
    have hp := h j hj
    have hjlast : j.val - p < m := by
      have := j.isLt
      omega
    refine ⟨⟨j.val - p, hjlast⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

/-- Substitution by affine-linear polynomials cannot increase total degree. -/
theorem totalDegree_eval₂Hom_le_of_affine {σ τ : Type*}
    (v : σ → MvPolynomial τ K) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (f : MvPolynomial σ K) :
    (MvPolynomial.eval₂Hom MvPolynomial.C v f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add, Finsupp.prod]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree ha)
  change (∑ x ∈ a.support, (v x ^ a x).totalDegree) ≤ ∑ i ∈ a.support, a i
  apply Finset.sum_le_sum
  intro i hi
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (hv i))

theorem totalDegree_bind₁_le_of_linear {σ τ : Type*}
    (v : σ → MvPolynomial τ K) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (f : MvPolynomial σ K) :
    (MvPolynomial.bind₁ v f).totalDegree ≤ f.totalDegree := by
  exact totalDegree_eval₂Hom_le_of_affine v hv f

end TensorNetworkLexElimination


end

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial
open scoped BigOperators MonomialOrder

section EliminationGraph

variable {K : Type*} [Field K] {p m : ℕ}

abbrev EliminationIndex (p m : ℕ) := Fin (p + m + 1)

def parameterVar (p m : ℕ) (j : Fin p) : EliminationIndex p m := ⟨j.val, by omega⟩

def outputVar (p m : ℕ) (j : Fin m) : EliminationIndex p m := ⟨p+j.val, by omega⟩

def homogenizingVar (p m : ℕ) : EliminationIndex p m := ⟨p+m, by omega⟩

/-- Homogeneous equations for the graph of a map whose coordinates all have degree `d`. -/
noncomputable def homogeneousGraphGenerator (F : Fin m → MvPolynomial (Fin p) K) (d : ℕ) (i : Fin m) :
    MvPolynomial (EliminationIndex p m) K :=
  X (outputVar p m i) * X (homogenizingVar p m) ^ (d-1) - rename (parameterVar p m) (F i)

noncomputable def homogeneousGraphIdeal (F : Fin m → MvPolynomial (Fin p) K) (d : ℕ) :
    Ideal (MvPolynomial (EliminationIndex p m) K) :=
  Ideal.span (Set.range (homogeneousGraphGenerator F d))

theorem homogeneousGraphGenerator_isHomogeneous (F : Fin m → MvPolynomial (Fin p) K) {d : ℕ}
    (hd : 0 < d) (hF : ∀ i, (F i).IsHomogeneous d) (i : Fin m) :
    (homogeneousGraphGenerator F d i).IsHomogeneous d := by
  unfold homogeneousGraphGenerator
  apply MvPolynomial.IsHomogeneous.sub _ (hF i).rename_isHomogeneous
  have H := (isHomogeneous_X (R := K) (outputVar p m i)).mul
    ((isHomogeneous_X (R := K) (homogenizingVar p m)).pow (d-1))
  have hd' : 1+1*(d-1) = d := by omega
  simpa only [hd', Nat.nsmul_eq_mul] using H

noncomputable def parameterSpecialization (F : Fin m → MvPolynomial (Fin p) K) :
    MvPolynomial (EliminationIndex p m) K →ₐ[K] MvPolynomial (Fin p) K :=
  bind₁ fun j => if hp : j.val < p then X ⟨j.val,hp⟩
    else if hm : j.val < p+m then F ⟨j.val-p, by omega⟩ else 1

noncomputable def outputSpecialization (p m : ℕ) :
    MvPolynomial (EliminationIndex p m) K →ₐ[K] MvPolynomial (Fin m) K :=
  bind₁ fun j => if hp : j.val < p then 0
    else if hm : j.val < p+m then X ⟨j.val-p, by omega⟩ else 1

@[simp] private theorem parameterSpecialization_parameter (F : Fin m → MvPolynomial (Fin p) K) (i : Fin p) :
    parameterSpecialization F (X (parameterVar p m i)) = X i := by
  simp [parameterSpecialization, parameterVar, i.isLt]

@[simp] private theorem parameterSpecialization_output (F : Fin m → MvPolynomial (Fin p) K) (i : Fin m) :
    parameterSpecialization F (X (outputVar p m i)) = F i := by
  simp [parameterSpecialization, outputVar, i.isLt, Nat.not_lt_of_ge (Nat.le_add_right p i.val)]

@[simp] private theorem parameterSpecialization_homogenizing (F : Fin m → MvPolynomial (Fin p) K) :
    parameterSpecialization F (X (homogenizingVar p m)) = 1 := by
  simp [parameterSpecialization, homogenizingVar, Nat.not_lt_of_ge (Nat.le_add_right p m)]

@[simp] theorem outputSpecialization_parameter (i : Fin p) :
    outputSpecialization (K := K) p m (X (parameterVar p m i)) = 0 := by
  simp [outputSpecialization, parameterVar, i.isLt]

@[simp] theorem outputSpecialization_output (i : Fin m) :
    outputSpecialization (K := K) p m (X (outputVar p m i)) = X i := by
  simp [outputSpecialization, outputVar, i.isLt, Nat.not_lt_of_ge (Nat.le_add_right p i.val)]

@[simp] theorem outputSpecialization_homogenizing :
    outputSpecialization (K := K) p m (X (homogenizingVar p m)) = 1 := by
  simp [outputSpecialization, homogenizingVar, Nat.not_lt_of_ge (Nat.le_add_right p m)]

@[simp] theorem outputSpecialization_rename_output (f : MvPolynomial (Fin m) K) :
    outputSpecialization (K := K) p m (rename (outputVar p m) f) = f := by
  have H : (outputSpecialization (K := K) p m).comp (rename (outputVar p m)) = AlgHom.id K _ := by
    ext i
    simp
  exact congrArg (fun g : MvPolynomial (Fin m) K →ₐ[K] _ => g f) H

private theorem parameterSpecialization_rename_parameter (F : Fin m → MvPolynomial (Fin p) K)
    (f : MvPolynomial (Fin p) K) : parameterSpecialization F (rename (parameterVar p m) f) = f := by
  have H : (parameterSpecialization F).comp (rename (parameterVar p m)) = AlgHom.id K _ := by
    ext i
    simp
  exact congrArg (fun g : MvPolynomial (Fin p) K →ₐ[K] _ => g f) H

theorem homogeneousGraphIdeal_le_kernel_specialization (F : Fin m → MvPolynomial (Fin p) K) (d : ℕ) :
    homogeneousGraphIdeal F d ≤ RingHom.ker (parameterSpecialization F).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change parameterSpecialization F (homogeneousGraphGenerator F d i) = 0
  simp [homogeneousGraphGenerator, parameterSpecialization_rename_parameter]

theorem commuting_specializations_on_outputOnly (F : Fin m → MvPolynomial (Fin p) K)
    (f : MvPolynomial (EliminationIndex p m) K) (hf : ∀ i ∈ f.vars, p ≤ i.val) :
    parameterSpecialization F f = bind₁ F (outputSpecialization p m f) := by
  classical
  let L := parameterSpecialization F
  let R := (bind₁ F).comp (outputSpecialization p m)
  change L f = R f
  apply MvPolynomial.hom_congr_vars (f₁ := L.toRingHom) (f₂ := R.toRingHom)
  · ext c
    simp [L, R]
  · intro j hj _
    have hn : ¬j.val < p := not_lt_of_ge (hf j hj)
    change parameterSpecialization F (X j) = bind₁ F (outputSpecialization p m (X j))
    by_cases hm : j.val < p+m
    · simp [parameterSpecialization, outputSpecialization, hn, hm]
    · simp [parameterSpecialization, outputSpecialization, hn, hm]
  · rfl

theorem liftedPolynomial_outputOnly (f : MvPolynomial (Fin m) K) (n : ℕ) :
    ∀ j ∈ (rename (outputVar p m) f * X (homogenizingVar p m) ^ n).vars, p ≤ j.val := by
  classical
  intro j hj
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hj) with hj' | hj'
  · obtain ⟨i,_,rfl⟩ := MvPolynomial.mem_vars_rename _ _ hj'
    simp [outputVar]
  · have H := MvPolynomial.vars_pow (X (homogenizingVar p m) : MvPolynomial _ K) n hj'
    rw [vars_X, Finset.mem_singleton] at H
    subst j
    simp [homogenizingVar]

/-- An ordinary homogeneous implicit equation, scaled by a power of the new
variable, belongs to the homogeneous graph ideal. -/
theorem homogenized_relation_mem (F : Fin m → MvPolynomial (Fin p) K) (d q : ℕ)
    {f : MvPolynomial (Fin m) K} (hf : f.IsHomogeneous q) (hrel : bind₁ F f = 0) :
    rename (outputVar p m) f * X (homogenizingVar p m) ^ ((d-1)*q) ∈ homogeneousGraphIdeal F d := by
  let J := homogeneousGraphIdeal F d
  let π := Ideal.Quotient.mkₐ K J
  let v (i : Fin m) := π (X (outputVar p m i))
  let t := π (X (homogenizingVar p m)) ^ (d-1)
  let h : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (EliminationIndex p m) K ⧸ J :=
    (π.comp (rename (parameterVar p m))).comp (bind₁ F)
  have hX (i : Fin m) : h (X i) = v i*t := by
    have hg : homogeneousGraphGenerator F d i ∈ J := Ideal.subset_span (Set.mem_range_self i)
    have hg0 : π (homogeneousGraphGenerator F d i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
    simp only [homogeneousGraphGenerator, map_sub, map_mul, map_pow] at hg0
    simpa [h, v, t] using (sub_eq_zero.mp hg0).symm
  have he : h = aeval fun i => v i * t := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [aeval_X] using hX i
  have hv : aeval v = π.comp (rename (outputVar p m)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [v]
  have h0 : h f = 0 := by simp [h, hrel]
  rw [he, aeval_mul_of_homogeneous v t hf, hv] at h0
  change _ ∈ J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (rename (outputVar p m) f * X (homogenizingVar p m) ^ ((d-1)*q)) = 0
  simpa only [AlgHom.comp_apply, t, ← pow_mul, map_mul, map_pow] using h0

end EliminationGraph

end UnrestrictedTensorNetwork

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial
open scoped BigOperators MonomialOrder

section EffectiveBound

variable {K : Type*} [Field K] {p m : ℕ}

open Mathproof.Meta.Problem18BoundedControlledDicksonEnumeration20260930
open Mathproof.LibraryBridges.Claude.GroebnerNormalForms_20260908
open TensorNetworkHomogeneousElimination TensorNetworkLexElimination

/-- Effective cutoff from finite enumeration of degree-controlled monomial histories. -/
def completionCutoff (p m d : ℕ) : ℕ := d * 2 ^ controlledDepth (p+m+1) d

private theorem totalDegree_outputSpecialization_le (f : MvPolynomial (EliminationIndex p m) K) :
    (outputSpecialization p m f).totalDegree ≤ f.totalDegree := by
  unfold outputSpecialization
  apply totalDegree_bind₁_le_of_linear
  intro j
  split_ifs <;> simp

set_option maxHeartbeats 4000000 in
/-- The stated effective cutoff generates the full kernel of homogeneous polynomial
substitution. Vertex block weights are one way of establishing the grading hypothesis. -/
theorem effective_kernel_bound_fin (F : Fin m → MvPolynomial (Fin p) K) (d : ℕ) (hd : 0 < d)
    (hF : ∀ i, (F i).IsHomogeneous d) (w : Fin p → ℕ)
    (hw : ∀ i, (F i).IsWeightedHomogeneous w 1) :
    boundedEquationIdeal F (completionCutoff p m d) = RingHom.ker (pullback F).toRingHom := by
  classical
  let B := completionCutoff p m d
  let J := homogeneousGraphIdeal F d
  let s := Finset.univ.image (homogeneousGraphGenerator F d)
  have hs : generatedIdeal (s : Set (MvPolynomial (EliminationIndex p m) K)) = J := by
    simp [s, generatedIdeal, J, homogeneousGraphIdeal]
  obtain ⟨basis, hb, hdeg⟩ := exists_uniform_bounded_homogeneous_groebner
    (MonomialOrder.lex : MonomialOrder (EliminationIndex p m)) s d (by
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      have H := homogeneousGraphGenerator_isHomogeneous F hd hF i
      refine ⟨H.totalDegree_le, ?_⟩
      by_cases hz : homogeneousGraphGenerator F d i = 0
      · simpa [hz] using (isHomogeneous_zero (R := K) (σ := EliminationIndex p m) 0)
      · rwa [H.totalDegree hz])
  rw [hs] at hb
  have hbound (q : ℕ) (f : MvPolynomial (Fin m) K) (hf : f.IsHomogeneous q)
      (hzero : bind₁ F f = 0) : f ∈ boundedEquationIdeal F B := by
    have hg := homogenized_relation_mem F d q hf hzero
    have hp := liftedPolynomial_outputOnly (p := p) f ((d-1)*q)
    have hg' := mem_span_of_outputOnly_of_lex_basis hg hp hb
    let T := {g : MvPolynomial (EliminationIndex p m) K | g ∈ basis ∧ OutputOnly p g}
    have ht : Ideal.span T ≤ Ideal.comap (outputSpecialization (K := K) p m).toRingHom
        (boundedEquationIdeal F B) := by
      apply Ideal.span_le.mpr
      rintro g ⟨hgb,hgp⟩
      have hJ : g ∈ J := hb.2 ▸ (Ideal.subset_span (show g ∈ (basis : Set _) from hgb))
      have hzeroG : parameterSpecialization F g = 0 := homogeneousGraphIdeal_le_kernel_specialization F d hJ
      change outputSpecialization p m g ∈ boundedEquationIdeal F B
      apply Ideal.subset_span
      refine ⟨(totalDegree_outputSpecialization_le g).trans (hdeg g hgb).1, ?_⟩
      rw [pullback, ← commuting_specializations_on_outputOnly F g hgp, hzeroG]
    have H := ht (show _ ∈ Ideal.span T from hg')
    change outputSpecialization p m (rename (outputVar p m) f *
      X (homogenizingVar p m) ^ ((d-1)*q)) ∈ boundedEquationIdeal F B at H
    simpa using H
  refine le_antisymm (boundedEquationIdeal_le F _) ?_
  intro f hf
  have hf0 : bind₁ F f = 0 := hf
  rw [← sum_homogeneousComponent (φ := f)]
  apply Ideal.sum_mem
  intro q _
  refine hbound q (homogeneousComponent q f) (homogeneousComponent_isHomogeneous _ _) ?_
  rw [bind₁_homogeneousComponent F w hw, hf0, map_zero]

end EffectiveBound

end UnrestrictedTensorNetwork

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial
open scoped BigOperators

section IndexTransfer

variable {K ι σ σ' : Type*} [Field K] {p m : ℕ}

private theorem rename_weightedHomogeneous {f : MvPolynomial σ K} (e : σ ≃ σ')
    (w : σ → ℕ) {q : ℕ} (hf : f.IsWeightedHomogeneous w q) :
    (rename e f).IsWeightedHomogeneous (fun j => w (e.symm j)) q := by
  classical
  intro j hj
  have hmem : j ∈ f.support.image (Finsupp.mapDomain e) := by
    rw [← support_rename_of_injective (p := f) e.injective]
    exact mem_support_iff.mpr hj
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hmem
  subst j
  have H := hf (mem_support_iff.mp hi)
  rw [← H]
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · simp
  · intro a
    simp
  · intro a b c
    exact Nat.add_mul b c _

set_option maxHeartbeats 3000000 in
theorem effective_kernel_bound_of_equiv (F : ι → MvPolynomial σ K) (ep : σ ≃ Fin p) (em : ι ≃ Fin m)
    (d : ℕ) (hd : 0 < d) (hF : ∀ i, (F i).IsHomogeneous d)
    (w : σ → ℕ) (hw : ∀ i, (F i).IsWeightedHomogeneous w 1) :
    boundedEquationIdeal F (completionCutoff p m d) = RingHom.ker (pullback F).toRingHom := by
  classical
  let F' (i : Fin m) := rename ep (F (em.symm i))
  let D := completionCutoff p m d
  have hF' (i : Fin m) : (F' i).IsHomogeneous d := (hF (em.symm i)).rename_isHomogeneous
  have hw' (i : Fin m) : (F' i).IsWeightedHomogeneous (fun j => w (ep.symm j)) 1 :=
    rename_weightedHomogeneous ep w (hw (em.symm i))
  have heq := effective_kernel_bound_fin F' d hd hF' _ hw'
  have H : (pullback F').comp (rename em) = (rename ep).comp (pullback F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [F', pullback]
  have Hp (f : MvPolynomial ι K) : pullback F' (rename em f) = rename ep (pullback F f) :=
    congrArg (fun g : MvPolynomial ι K →ₐ[K] _ => g f) H
  have hinv (f : MvPolynomial ι K) : rename em.symm (rename em f) = f :=
    (renameEquiv K em).symm_apply_apply f
  have hinv' (g : MvPolynomial (Fin m) K) : rename em (rename em.symm g) = g :=
    (renameEquiv K em).apply_symm_apply g
  refine le_antisymm (boundedEquationIdeal_le _ _) ?_
  intro f hf
  have hzero : pullback F f = 0 := hf
  have hmem : rename em f ∈ boundedEquationIdeal F' D := by
    rw [heq]
    change pullback F' (rename em f) = 0
    rw [Hp, hzero, map_zero]
  have hmap : (boundedEquationIdeal F' D).map (rename (R := K) em.symm).toRingHom ≤
      boundedEquationIdeal F D := by
    rw [boundedEquationIdeal, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨g,⟨hdeg,hz⟩,rfl⟩
    change rename em.symm g ∈ boundedEquationIdeal F D
    apply Ideal.subset_span
    refine ⟨(totalDegree_rename_le _ _).trans hdeg, ?_⟩
    apply (renameEquiv K ep).injective
    change rename ep (pullback F (rename em.symm g)) = rename ep 0
    rw [← Hp, hinv', hz, map_zero]
  have h := hmap (Ideal.mem_map_of_mem (rename (R := K) em.symm).toRingHom hmem)
  change rename em.symm (rename em f) ∈ boundedEquationIdeal F D at h
  rwa [hinv] at h

end IndexTransfer

namespace GraphData

variable {V E : Type*} (G : GraphData V E) [Fintype V] [Fintype E]

theorem parameter_natCard : Nat.card G.Parameter = G.parameterCount := by
  rw [Nat.card_sigma]
  rfl

omit [Fintype E] in
theorem outputIndex_natCard : Nat.card G.OutputIndex = G.outputCount := by
  simp [outputCount, Nat.card_pi]

omit [Fintype V] in
theorem parameterCountAt_eq_product (v : V) : G.parameterCountAt v =
    G.localDim v * (@Finset.univ (G.Leg v) (Fintype.ofFinite _)).prod (fun h => G.bondDim h.val.1) := by
  classical
  let : Fintype (G.Leg v) := Fintype.ofFinite _
  simp [parameterCountAt]

noncomputable def parameterFin : G.Parameter ≃ Fin G.parameterCount := by
  letI : Fintype G.Parameter := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (G.parameter_natCard))

noncomputable def outputFin : G.OutputIndex ≃ Fin G.outputCount := by
  letI : Fintype G.OutputIndex := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (G.outputIndex_natCard))

/-- Explicit uniform cutoff for the ideal of this arbitrary graph, given its
local and bond dimensions. -/
noncomputable def equationsCutoff : ℕ := completionCutoff G.parameterCount G.outputCount (Fintype.card V)

theorem effective_contraction_kernel_bound {K : Type*} [Field K] [Nonempty V] :
    boundedEquationIdeal (G.contractionCoordinate K) G.equationsCutoff =
      RingHom.ker (pullback (G.contractionCoordinate K)).toRingHom := by
  classical
  let v := Classical.arbitrary V
  exact effective_kernel_bound_of_equiv (G.contractionCoordinate K) G.parameterFin G.outputFin
    (Fintype.card V) Fintype.card_pos (G.totalHomogeneous_contractionCoordinate)
    (G.vertexWeight v) (G.weightedHomogeneous_contractionCoordinate v)

end GraphData

end UnrestrictedTensorNetwork

end

section

namespace GraphTensorNetwork

open Matrix

section MatrixMinors

variable {K R S : Type*} [Field K] [Fintype R] [Fintype S]

omit [Fintype R] in
private theorem graph_det_submatrix_eq_zero_of_rank_lt {k : ℕ}
    (M : Matrix R S K) (h : M.rank < k) (r : Fin k → R) (c : Fin k → S) :
    (M.submatrix r c).det = 0 := by
  by_contra hz
  have hminor : (M.submatrix r c).rank = k := by simpa using Matrix.rank_of_det_ne_zero hz
  have hle := M.rank_submatrix_le r c
  omega

private theorem graph_exists_independent_rows {k : ℕ}
    (M : Matrix R S K) (hk : k ≤ M.rank) :
    ∃ r : Fin k → R, LinearIndependent K (fun i => M.row (r i)) := by
  classical
  obtain ⟨T,r,hr,hspan,hind⟩ := exists_linearIndependent' K M.row
  let : Finite T := Finite.of_injective r hr
  let : Fintype T := Fintype.ofFinite T
  have hT : Fintype.card T = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hind]
  let e : T ≃ Fin M.rank := Fintype.equivFinOfCardEq hT
  let emb : Fin k ↪ T := (Fin.castLEEmb hk).trans e.symm.toEmbedding
  exact ⟨r ∘ emb, hind.comp emb emb.injective⟩

/-- A matrix obtained by placing an evaluation row above the selected rows. -/
def prependMatrixRow {k : ℕ} (M : Matrix R S K) (r : Fin k → R) (y : S → K) :
    Matrix (Fin (k+1)) S K := fun i j => Fin.cases (y j) (fun a => M (r a) j) i

/-- The cofactor of column j in the evaluation row, for selected columns c. -/
noncomputable def rowCofactor {k : ℕ} (M : Matrix R S K) (r : Fin k → R)
    (c : Fin (k+1) → S) (j : Fin (k+1)) : K :=
  (-1) ^ (j : ℕ) * (M.submatrix r (c ∘ j.succAbove)).det

/-- Coefficients of the determinant as a linear form in the evaluation row. -/
noncomputable def augmentedMinorVector {k : ℕ} (M : Matrix R S K) (r : Fin k → R)
    (c : Fin (k+1) → S) : S → K := by
  classical
  exact fun x => ∑ j, if c j = x then rowCofactor M r c j else 0

omit [Fintype R] in
theorem dotProduct_augmentedMinorVector {k : ℕ} (M : Matrix R S K) (r : Fin k → R)
    (c : Fin (k+1) → S) (y : S → K) :
    y ⬝ᵥ augmentedMinorVector M r c = ((prependMatrixRow M r y).submatrix id c).det := by
  classical
  rw [Matrix.det_succ_row_zero]
  unfold dotProduct augmentedMinorVector
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (c j)]
  · have he : ((prependMatrixRow M r y).submatrix id c).submatrix Fin.succ j.succAbove =
        M.submatrix r (c ∘ j.succAbove) := by ext a b : 1; rfl
    simp only [ite_true, rowCofactor, he, prependMatrixRow, Matrix.submatrix_apply, id_eq,
      Fin.cases_zero]
    ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem graph_prepend_minor_zero_of_mem_span_row (M : Matrix R S K)
    (r : Fin M.rank → R) (c : Fin (M.rank+1) → S) (y : S → K)
    (hy : y ∈ Submodule.span K (Set.range M.row)) :
    ((prependMatrixRow M r y).submatrix id c).det = 0 := by
  let N := prependMatrixRow M r y
  have hspan : Submodule.span K (Set.range N.row) ≤ Submodule.span K (Set.range M.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine Fin.cases ?_ (fun a => ?_) i
    · exact hy
    · exact Submodule.subset_span ⟨r a,rfl⟩
  have hle : N.rank ≤ M.rank := by
    calc N.rank = _ := N.rank_eq_finrank_span_row
         _ ≤ _ := Submodule.finrank_mono hspan
         _ = M.rank := M.rank_eq_finrank_span_row.symm
  exact graph_det_submatrix_eq_zero_of_rank_lt N (Nat.lt_succ_of_le hle) id c

private theorem graph_mem_span_row_of_prepend_minors_zero (M : Matrix R S K) (y : S → K)
    (hy : ∀ (r : Fin M.rank → R) (c : Fin (M.rank+1) → S),
      ((prependMatrixRow M r y).submatrix id c).det = 0) :
    y ∈ Submodule.span K (Set.range M.row) := by
  classical
  by_contra hnot
  obtain ⟨r,hr⟩ := graph_exists_independent_rows M le_rfl
  have hsub : Submodule.span K (Set.range (fun i => M.row (r i))) ≤
      Submodule.span K (Set.range M.row) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨r i,rfl⟩
  let N := prependMatrixRow M r y
  have hrow : LinearIndependent K N.row := by
    have h : N.row = Fin.cons y (fun i => M.row (r i)) := by
      funext i j
      exact Fin.cases rfl (fun _ => rfl) i
    rw [h]
    exact hr.finCons (fun hh => hnot (hsub hh))
  have hrank : N.rank = M.rank+1 := by simpa using hrow.rank_matrix
  have hl : M.rank+1 ≤ Nᵀ.rank := by rw [Matrix.rank_transpose,hrank]
  obtain ⟨c,hc⟩ := graph_exists_independent_rows Nᵀ hl
  let B := N.submatrix id c
  have hind : LinearIndependent K B.col := hc
  have hinj : Function.Injective (Matrix.toLin' B) := Matrix.mulVec_injective_iff.mpr hind
  have ndet : B.det ≠ 0 := by
    rw [← LinearMap.det_toLin', ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr hinj
  exact ndet (hy r c)

private noncomputable def dotAgainst (y : S → K) : (S → K) →ₗ[K] K where
  toFun x := x ⬝ᵥ y
  map_add' x z := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]

private theorem linearForm_eq_dot (φ : (S → K) →ₗ[K] K) (x : S → K) :
    φ x = (fun i => φ (Pi.basisFun K S i)) ⬝ᵥ x := by
  classical
  have h := congrArg φ ((Pi.basisFun K S).sum_repr x)
  simpa [dotProduct, mul_comm] using h.symm

/-- The augmented determinants span the full coefficient kernel, even when the
coefficient matrix has rank zero or full rank. -/
theorem span_augmentedMinorVector_eq_ker (M : Matrix R S K) :
    Submodule.span K (Set.range (fun rc : (Fin M.rank → R) × (Fin (M.rank+1) → S) =>
      augmentedMinorVector M rc.1 rc.2)) = LinearMap.ker M.mulVecLin := by
  classical
  let W := Submodule.span K (Set.range (fun rc : (Fin M.rank → R) × (Fin (M.rank+1) → S) =>
    augmentedMinorVector M rc.1 rc.2))
  change W = LinearMap.ker M.mulVecLin
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,c⟩,rfl⟩
    show M.mulVec (augmentedMinorVector M r c) = 0
    funext i
    change M.row i ⬝ᵥ augmentedMinorVector M r c = 0
    rw [dotProduct_augmentedMinorVector]
    exact graph_prepend_minor_zero_of_mem_span_row M r c (M.row i)
      (Submodule.subset_span ⟨i,rfl⟩)
  · intro x hx
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W x).mp
    intro φ hφ
    let y := fun i => φ (Pi.basisFun K S i)
    have hz : ∀ (r : Fin M.rank → R) (c : Fin (M.rank+1) → S),
        ((prependMatrixRow M r y).submatrix id c).det = 0 := by
      intro r c
      rw [← dotProduct_augmentedMinorVector, ← linearForm_eq_dot φ]
      exact ((Submodule.mem_dualAnnihilator φ).mp hφ) _ (Submodule.subset_span ⟨(r,c),rfl⟩)
    have hy := graph_mem_span_row_of_prepend_minors_zero M y hz
    have hspan : Submodule.span K (Set.range M.row) ≤ LinearMap.ker (dotAgainst x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun hx i
    rw [linearForm_eq_dot φ]
    exact hspan hy

end MatrixMinors

end GraphTensorNetwork



namespace GraphTensorNetwork

open Matrix MvPolynomial

section DegreeMinors

variable {K ι σ : Type*} [Field K] [Fintype ι]

/-- Output monomials of exactly the selected degree. -/
abbrev DegreeMonomial (ι : Type*) (q : ℕ) := {m : ι →₀ ℕ // m.degree = q}

noncomputable instance degreeMonomialFintype (q : ℕ) : Fintype (DegreeMonomial ι q) := by
  letI : Fintype {m : ι →₀ ℕ // m.degree ≤ q} := (Finsupp.finite_of_degree_le (σ := ι) q).fintype
  exact Fintype.ofInjective (fun m : DegreeMonomial ι q =>
    (⟨m.1,m.2.le⟩ : {m : ι →₀ ℕ // m.degree ≤ q})) fun _ _ h =>
      Subtype.ext (congrArg (fun d : {m : ι →₀ ℕ // m.degree ≤ q} => d.1) h)

/-- Turn a coefficient vector for degree-q monomials into its polynomial. -/
noncomputable def degreeCombination (q : ℕ) : (DegreeMonomial ι q → K) →ₗ[K] MvPolynomial ι K :=
  (Pi.basisFun K (DegreeMonomial ι q)).constr K (fun m => monomial m.1 1)

theorem degreeCombination_apply (q : ℕ) (x : DegreeMonomial ι q → K) :
    degreeCombination q x = ∑ m, monomial m.1 (x m) := by
  rw [degreeCombination, Module.Basis.constr_apply_fintype]
  simp [smul_monomial]

theorem degreeCombination_isHomogeneous (q : ℕ) (x : DegreeMonomial ι q → K) :
    (degreeCombination q x).IsHomogeneous q := by
  change degreeCombination q x ∈ homogeneousSubmodule ι K q
  rw [degreeCombination_apply]
  apply Submodule.sum_mem
  intro m _
  exact isHomogeneous_monomial _ m.2

theorem degreeCombination_eq_of_homogeneous (q : ℕ) (f : MvPolynomial ι K) (hf : f.IsHomogeneous q) :
    degreeCombination q (fun m => f.coeff m.1) = f := by
  classical
  ext m
  rw [degreeCombination_apply, coeff_sum]
  by_cases h : m.degree = q
  · rw [Finset.sum_eq_single (⟨m,h⟩ : DegreeMonomial ι q)]
    · simp [MvPolynomial.coeff_monomial]
    · intro n _ hn
      have hn' : n.1 ≠ m := fun he => hn (Subtype.ext he)
      simp [coeff_monomial,hn']
    · simp
  · have hc : f.coeff m = 0 := by
      by_contra hc
      apply h
      rw [Finsupp.degree_eq_weight_one]
      exact hf hc
    rw [hc]
    apply Finset.sum_eq_zero
    intro n _
    have hn' : n.1 ≠ m := fun he => h (he ▸ n.2)
    simp [coeff_monomial,hn']

/-- Column m is the substitution of the output monomial m with coefficient one. -/
noncomputable def degreeSubstitutionColumn (F : ι → MvPolynomial σ K) (q : ℕ)
    (m : DegreeMonomial ι q) : MvPolynomial σ K := bind₁ F (monomial m.1 1)

/-- Keep only the finitely many parameter monomials used by the columns. -/
noncomputable def degreeCoefficientRows (F : ι → MvPolynomial σ K) (q : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion (fun m : DegreeMonomial ι q => (degreeSubstitutionColumn F q m).support)

omit [Fintype ι] in
/-- Every parameter monomial occurring after degree-q substitution has weight q*e
if every output coordinate is weighted homogeneous of weight e. -/
theorem degreeSubstitutionColumn_support_weight (F : ι → MvPolynomial σ K) (q e : ℕ)
    (w : σ → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous w e)
    (m : DegreeMonomial ι q) {r : σ →₀ ℕ} (hr : r ∈ (degreeSubstitutionColumn F q m).support) :
    Finsupp.weight w r = q*e := by
  have hhom : (degreeSubstitutionColumn F q m).IsWeightedHomogeneous w (q*e) := by
    have hs : (∑ i ∈ m.1.support, m.1 i * e) = q*e := by
      rw [← Finset.sum_mul, ← Finsupp.degree_apply, m.2]
    rw [degreeSubstitutionColumn,bind₁_monomial,C_1,one_mul,← hs]
    apply IsWeightedHomogeneous.prod
    intro i _
    simpa [nsmul_eq_mul] using (hF i).pow (m.1 i)
  exact hhom (mem_support_iff.mp hr)

/-- Every adaptive coefficient row has the weight of the corresponding substituted monomial. -/
theorem degreeCoefficientRows_weight (F : ι → MvPolynomial σ K) (q e : ℕ)
    (w : σ → ℕ) (hF : ∀ i, (F i).IsWeightedHomogeneous w e)
    {r : σ →₀ ℕ} (hr : r ∈ degreeCoefficientRows F q) : Finsupp.weight w r = q*e := by
  classical
  obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp hr
  exact degreeSubstitutionColumn_support_weight F q e w hF m hm

/-- The coefficient matrix for substitution on the exact degree-q space, with
the chosen finite set of parameter monomials as rows. -/
noncomputable def degreeCoefficientMatrixOn (F : ι → MvPolynomial σ K) (q : ℕ)
    (rows : Finset (σ →₀ ℕ)) : Matrix rows (DegreeMonomial ι q) K :=
  fun r m => (degreeSubstitutionColumn F q m).coeff r.1

noncomputable abbrev degreeCoefficientMatrix (F : ι → MvPolynomial σ K) (q : ℕ) :=
  degreeCoefficientMatrixOn F q (degreeCoefficientRows F q)

private theorem degreeSubstitutionCombination_coeff (F : ι → MvPolynomial σ K) (q : ℕ)
    (x : DegreeMonomial ι q → K) (r : σ →₀ ℕ) :
    (bind₁ F (degreeCombination q x)).coeff r =
      ∑ m, (degreeSubstitutionColumn F q m).coeff r * x m := by
  classical
  rw [degreeCombination_apply, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show monomial m.1 (x m) = C (x m) * monomial m.1 1 by simp [C_mul_monomial], map_mul]
  simp [degreeSubstitutionColumn, coeff_C_mul, mul_comm]

theorem degreeCoefficientMatrixOn_mulVec_eq_zero_iff (F : ι → MvPolynomial σ K) (q : ℕ)
    (rows : Finset (σ →₀ ℕ))
    (hrows : ∀ m, (degreeSubstitutionColumn F q m).support ⊆ rows)
    (x : DegreeMonomial ι q → K) :
    (degreeCoefficientMatrixOn F q rows) *ᵥ x = 0 ↔ bind₁ F (degreeCombination q x) = 0 := by
  classical
  constructor
  · intro h
    ext r
    rw [degreeSubstitutionCombination_coeff, show (0 : MvPolynomial σ K).coeff r = 0 from rfl]
    by_cases hr : r ∈ rows
    · exact congrFun h ⟨r,hr⟩
    · apply Finset.sum_eq_zero
      intro m _
      have hzero : (degreeSubstitutionColumn F q m).coeff r = 0 := by
        apply notMem_support_iff.mp
        intro hm
        exact hr (hrows m hm)
      rw [hzero,zero_mul]
  · intro h
    funext r
    change (∑ m, (degreeSubstitutionColumn F q m).coeff r.1 * x m) = 0
    rw [← degreeSubstitutionCombination_coeff,h, show (0 : MvPolynomial σ K).coeff r.1 = 0 from rfl]

/-- An augmented minor, with the polynomial evaluation row at row zero. -/
noncomputable def degreeMinorOn (F : ι → MvPolynomial σ K) (q : ℕ) (rows : Finset (σ →₀ ℕ))
    (r : Fin (degreeCoefficientMatrixOn F q rows).rank → rows)
    (c : Fin ((degreeCoefficientMatrixOn F q rows).rank+1) → DegreeMonomial ι q) : MvPolynomial ι K :=
  (((prependMatrixRow ((degreeCoefficientMatrixOn F q rows).map C) r
    (fun m => monomial m.1 1)).submatrix id c).det)

noncomputable abbrev degreeMinor (F : ι → MvPolynomial σ K) (q : ℕ) :=
  degreeMinorOn F q (degreeCoefficientRows F q)

theorem degreeMinorOn_eq_degreeCombination (F : ι → MvPolynomial σ K) (q : ℕ)
    (rows : Finset (σ →₀ ℕ))
    (r : Fin (degreeCoefficientMatrixOn F q rows).rank → rows)
    (c : Fin ((degreeCoefficientMatrixOn F q rows).rank+1) → DegreeMonomial ι q) :
    degreeMinorOn F q rows r c =
      degreeCombination q (augmentedMinorVector (degreeCoefficientMatrixOn F q rows) r c) := by
  classical
  let M := degreeCoefficientMatrixOn F q rows
  unfold degreeMinorOn
  rw [Matrix.det_succ_row_zero, degreeCombination_apply]
  unfold augmentedMinorVector
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (c j)]
  · have he : (((prependMatrixRow (M.map C) r (fun m => monomial m.1 1)).submatrix id c).submatrix
            Fin.succ j.succAbove) = (M.submatrix r (c ∘ j.succAbove)).map C := by
        ext a b : 1
        rfl
    have hdet : ((M.submatrix r (c ∘ j.succAbove)).map
        (C : K →+* MvPolynomial ι K)).det = C (M.submatrix r (c ∘ j.succAbove)).det :=
      (RingHom.map_det (C : K →+* MvPolynomial ι K) (M.submatrix r (c ∘ j.succAbove))).symm
    rw [he,hdet]
    simp only [ite_true, prependMatrixRow, Matrix.submatrix_apply, id_eq, Fin.cases_zero]
    change _ = monomial (c j).1 (rowCofactor M r c j)
    rw [show monomial (c j).1 (rowCofactor M r c j) =
      C (rowCofactor M r c j) * monomial (c j).1 1 by simp [C_mul_monomial]]
    simp only [rowCofactor,map_mul,map_pow,map_neg,map_one]
    ring
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Every degree-q substitution relation is a linear combination of the
explicit augmented determinants, and every such determinant is a relation. -/
theorem degreeKernel_eq_span_minorsOn (F : ι → MvPolynomial σ K) (q : ℕ) (rows : Finset (σ →₀ ℕ))
    (hrows : ∀ m, (degreeSubstitutionColumn F q m).support ⊆ rows) :
    LinearMap.ker (bind₁ F).toLinearMap ⊓ homogeneousSubmodule ι K q =
      Submodule.span K (Set.range (fun rc :
        (Fin (degreeCoefficientMatrixOn F q rows).rank → rows) ×
        (Fin ((degreeCoefficientMatrixOn F q rows).rank+1) → DegreeMonomial ι q) =>
          degreeMinorOn F q rows rc.1 rc.2)) := by
  classical
  let M := degreeCoefficientMatrixOn F q rows
  let N := Submodule.span K (Set.range (fun rc :
    (Fin M.rank → rows) × (Fin (M.rank+1) → DegreeMonomial ι q) =>
      augmentedMinorVector M rc.1 rc.2))
  have hN : N = LinearMap.ker M.mulVecLin := span_augmentedMinorVector_eq_ker M
  have hmap : N.map (degreeCombination q) = Submodule.span K (Set.range (fun rc :
      (Fin M.rank → rows) × (Fin (M.rank+1) → DegreeMonomial ι q) =>
        degreeMinorOn F q rows rc.1 rc.2)) := by
    dsimp only [N]
    rw [Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span K)
    apply congrArg Set.range
    funext rc
    exact (degreeMinorOn_eq_degreeCombination F q rows rc.1 rc.2).symm
  rw [← hmap,hN]
  ext f
  constructor
  · rintro ⟨hf,hh⟩
    have h := degreeCombination_eq_of_homogeneous q f hh
    refine ⟨fun m => f.coeff m.1, ?_, h⟩
    exact (degreeCoefficientMatrixOn_mulVec_eq_zero_iff F q rows hrows _).mpr (h.symm ▸ hf)
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(degreeCoefficientMatrixOn_mulVec_eq_zero_iff F q rows hrows x).mp hx,
      degreeCombination_isHomogeneous q x⟩

/-- The same equality using the union of all actual column supports as the row set. -/
theorem degreeKernel_eq_span_minors (F : ι → MvPolynomial σ K) (q : ℕ) :
    LinearMap.ker (bind₁ F).toLinearMap ⊓ homogeneousSubmodule ι K q =
      Submodule.span K (Set.range (fun rc :
        (Fin (degreeCoefficientMatrix F q).rank → degreeCoefficientRows F q) ×
        (Fin ((degreeCoefficientMatrix F q).rank+1) → DegreeMonomial ι q) =>
          degreeMinor F q rc.1 rc.2)) := by
  classical
  exact degreeKernel_eq_span_minorsOn F q (degreeCoefficientRows F q) (fun m r hr =>
    Finset.mem_biUnion.mpr ⟨m,Finset.mem_univ _,hr⟩)

/-- The degree-q determinant tests are equivalent to testing every degree-q
relation in the substitution kernel. -/
theorem vanishes_degreeKernel_iff_minorsOn (F : ι → MvPolynomial σ K) (q : ℕ)
    (rows : Finset (σ →₀ ℕ)) (hrows : ∀ m, (degreeSubstitutionColumn F q m).support ⊆ rows)
    (x : ι → K) :
    (∀ f : MvPolynomial ι K, bind₁ F f = 0 → f.IsHomogeneous q → eval x f = 0) ↔
    ∀ (r : Fin (degreeCoefficientMatrixOn F q rows).rank → rows)
      (c : Fin ((degreeCoefficientMatrixOn F q rows).rank+1) → DegreeMonomial ι q),
      eval x (degreeMinorOn F q rows r c) = 0 := by
  classical
  let M := degreeCoefficientMatrixOn F q rows
  let W := Submodule.span K (Set.range (fun rc : (Fin M.rank → rows) ×
    (Fin (M.rank+1) → DegreeMonomial ι q) => degreeMinorOn F q rows rc.1 rc.2))
  have hW : LinearMap.ker (bind₁ F).toLinearMap ⊓ homogeneousSubmodule ι K q = W :=
    degreeKernel_eq_span_minorsOn F q rows hrows
  constructor
  · intro h r c
    have hm : degreeMinorOn F q rows r c ∈ W := Submodule.subset_span ⟨(r,c),rfl⟩
    rw [← hW] at hm
    exact h _ hm.1 hm.2
  · intro h f hf hh
    let L := (aeval x : MvPolynomial ι K →ₐ[K] K).toLinearMap
    have hWL : W ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨r,c⟩,rfl⟩
      exact h r c
    apply hWL
    rw [← hW]
    exact ⟨hf,hh⟩

end DegreeMinors

end GraphTensorNetwork

end

section

open scoped BigOperators
noncomputable section

namespace UnrestrictedTensorNetwork
namespace GraphData

open MvPolynomial

variable {V E : Type*} [Fintype V] [Fintype E] (G : GraphData V E)

theorem contractionCoordinate_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (i : G.OutputIndex) :
    map f (G.contractionCoordinate R i) = G.contractionCoordinate S i := by
  classical
  simp [contractionCoordinate, contraction, map_prod]

end GraphData
end UnrestrictedTensorNetwork

namespace GraphTensorNetwork

open Matrix MvPolynomial
variable {K σ ι : Type*} [Field K] [Fintype ι]

/-- An augmented determinant inherits integral coefficients from the coordinate polynomials. -/
theorem degreeMinorOn_has_integer_coefficients_of
    (F : ι → MvPolynomial σ K) (Fz : ι → MvPolynomial σ ℤ)
    (hF : ∀ i, map (Int.castRingHom K) (Fz i) = F i)
    (q : ℕ) (rows : Finset (σ →₀ ℕ))
    (r : Fin (degreeCoefficientMatrixOn F q rows).rank → rows)
    (c : Fin ((degreeCoefficientMatrixOn F q rows).rank+1) → DegreeMonomial ι q) :
    ∃ Ez : MvPolynomial ι ℤ, map (Int.castRingHom K) Ez = degreeMinorOn F q rows r c := by
  classical
  let Mz : Matrix rows (DegreeMonomial ι q) (MvPolynomial ι ℤ) :=
    fun i m => C ((bind₁ Fz (monomial m.1 1)).coeff i.1)
  let Az := (prependMatrixRow Mz r (fun m => monomial m.1 1)).submatrix id c
  refine ⟨Az.det, ?_⟩
  rw [RingHom.map_det]
  change (Az.map (map (Int.castRingHom K))).det = _
  suffices Az.map (map (Int.castRingHom K)) =
      (prependMatrixRow ((degreeCoefficientMatrixOn F q rows).map C) r
        (fun m => monomial m.1 1)).submatrix id c by
    rw [this, degreeMinorOn]
  ext i j : 1
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [Az, prependMatrixRow, map_monomial]
  · have hc :
        Int.castRingHom K ((bind₁ Fz (monomial (c j).1 1)).coeff (r k).1) =
          (degreeSubstitutionColumn F q (c j)).coeff (r k).1 := by
      rw [← coeff_map, map_bind₁]
      simp [degreeSubstitutionColumn, hF]
    change map (Int.castRingHom K) (C ((bind₁ Fz (monomial (c j).1 1)).coeff (r k).1)) =
      C ((degreeSubstitutionColumn F q (c j)).coeff (r k).1)
    rw [map_C, hc]

end GraphTensorNetwork

namespace UnrestrictedTensorNetwork
namespace GraphData

open GraphTensorNetwork MvPolynomial
variable {V E : Type*} [Fintype V] [Fintype E] (G : GraphData V E)
variable {K : Type*} [Field K] [Fintype G.OutputIndex]

theorem contractionDegreeMinorOn_has_integer_coefficients
    (q : ℕ) (rows : Finset (G.Parameter →₀ ℕ))
    (r : Fin (degreeCoefficientMatrixOn (G.contractionCoordinate K) q rows).rank → rows)
    (c : Fin ((degreeCoefficientMatrixOn (G.contractionCoordinate K) q rows).rank+1) →
      DegreeMonomial G.OutputIndex q) :
    ∃ Ez : MvPolynomial G.OutputIndex ℤ,
      map (Int.castRingHom K) Ez = degreeMinorOn (G.contractionCoordinate K) q rows r c :=
  degreeMinorOn_has_integer_coefficients_of (G.contractionCoordinate K) (G.contractionCoordinate ℤ)
    (contractionCoordinate_map G (Int.castRingHom K)) q rows r c

theorem vertexBlockDegreeMinor_has_integer_coefficients
    (q : ℕ)
    (r : Fin (degreeCoefficientMatrixOn (G.contractionCoordinate K) q (G.vertexBlockRows q)).rank →
      G.vertexBlockRows q)
    (c : Fin ((degreeCoefficientMatrixOn (G.contractionCoordinate K) q (G.vertexBlockRows q)).rank+1) →
      DegreeMonomial G.OutputIndex q) :
    ∃ Ez : MvPolynomial G.OutputIndex ℤ,
      map (Int.castRingHom K) Ez =
        degreeMinorOn (G.contractionCoordinate K) q (G.vertexBlockRows q) r c :=
  contractionDegreeMinorOn_has_integer_coefficients G q (G.vertexBlockRows q) r c

end GraphData
end UnrestrictedTensorNetwork


end

end

section

open scoped BigOperators
noncomputable section

namespace GraphTensorNetwork

open Matrix MvPolynomial
variable {K L R S : Type*} [Field K] [Field L] [Fintype R] [Fintype S]

private theorem exists_independent_rows_for_minor {k : ℕ}
    (M : Matrix R S K) (hk : k ≤ M.rank) :
    ∃ r : Fin k → R, LinearIndependent K (fun i => M.row (r i)) := by
  classical
  obtain ⟨T,r,hr,hspan,hind⟩ := exists_linearIndependent' K M.row
  let : Finite T := Finite.of_injective r hr
  let : Fintype T := Fintype.ofFinite T
  have hT : Fintype.card T = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hind]
  let e : T ≃ Fin M.rank := Fintype.equivFinOfCardEq hT
  let emb : Fin k ↪ T := (Fin.castLEEmb hk).trans e.symm.toEmbedding
  exact ⟨r ∘ emb, hind.comp emb emb.injective⟩

private theorem exists_nonzero_minor_of_le_rank {k : ℕ}
    (M : Matrix R S K) (hk : k ≤ M.rank) :
    ∃ (r : Fin k → R) (c : Fin k → S), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨r, hr⟩ := exists_independent_rows_for_minor M hk
  let A := M.submatrix r (id : S → S)
  have ha : A.rank = k := by
    have hrow : LinearIndependent K A.row := hr
    simpa using hrow.rank_matrix
  obtain ⟨c, hc⟩ := exists_independent_rows_for_minor Aᵀ (by rw [rank_transpose, ha])
  refine ⟨r, c, ?_⟩
  have hcol : LinearIndependent K (M.submatrix r c).col := hc
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp hcol))

private theorem le_rank_of_nonzero_minor {k : ℕ}
    (M : Matrix R S K) (r : Fin k → R) (c : Fin k → S)
    (hd : (M.submatrix r c).det ≠ 0) : k ≤ M.rank := by
  classical
  have hz : (M.submatrix r c).rank = k := by simpa using Matrix.rank_of_det_ne_zero hd
  rw [← hz]
  exact Matrix.rank_submatrix_le ..

/-- Computing a coefficient-matrix rank commutes with extending the field. -/
theorem rectangular_rank_map_eq (f : K →+* L) (M : Matrix R S K) :
    (M.map f).rank = M.rank := by
  classical
  have hdet {k : ℕ} (r : Fin k → R) (c : Fin k → S) :
      ((M.map f).submatrix r c).det = f (M.submatrix r c).det :=
    (RingHom.map_det f (M.submatrix r c)).symm
  apply le_antisymm
  · obtain ⟨r, c, hr⟩ := exists_nonzero_minor_of_le_rank (M.map f) le_rfl
    rw [hdet] at hr
    exact le_rank_of_nonzero_minor M r c (fun hz => hr (by simp [hz]))
  · obtain ⟨r, c, hr⟩ := exists_nonzero_minor_of_le_rank M le_rfl
    apply le_rank_of_nonzero_minor (M.map f) r c
    rw [hdet]
    exact fun hz => hr (f.injective (by simpa using hz))

omit [Fintype R] [Fintype S] in
theorem degreeCoefficientMatrixOn_map {σ ι : Type*} [Fintype ι]
    (f : K →+* L) (F : ι → MvPolynomial σ K) (q : ℕ) (rows : Finset (σ →₀ ℕ)) :
    (degreeCoefficientMatrixOn F q rows).map f =
      degreeCoefficientMatrixOn (fun i => map f (F i)) q rows := by
  ext r m : 1
  change f ((bind₁ F (monomial m.1 1)).coeff r.1) =
    (bind₁ (fun i => map f (F i)) (monomial m.1 1)).coeff r.1
  rw [← coeff_map, map_bind₁]
  simp [map_monomial]

end GraphTensorNetwork

namespace UnrestrictedTensorNetwork
namespace GraphData

open GraphTensorNetwork MvPolynomial
variable {V E : Type*} [Fintype V] [Fintype E] (G : GraphData V E)
variable {K L : Type*} [Field K] [Field L] [Fintype G.OutputIndex]

theorem vertexBlockDegreeMatrix_rank_baseChange
    (f : K →+* L) (q : ℕ) :
    (degreeCoefficientMatrixOn (G.contractionCoordinate K) q (G.vertexBlockRows q)).rank =
      (degreeCoefficientMatrixOn (G.contractionCoordinate L) q (G.vertexBlockRows q)).rank := by
  rw [← rectangular_rank_map_eq f]
  rw [degreeCoefficientMatrixOn_map]
  simp_rw [G.contractionCoordinate_map f]

end GraphData
end UnrestrictedTensorNetwork


end

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial Matrix GraphTensorNetwork

namespace GraphData

variable {V E K : Type*} [Field K] (G : GraphData V E) [Fintype V] [Fintype E]

noncomputable instance outputIndexFintype : Fintype G.OutputIndex := Fintype.ofFinite _

/-- The exact coefficient matrix of the write-up, including every exponent with
the required degree in each vertex block. -/
noncomputable def coefficientMatrix (K : Type*) [Field K] (q : ℕ) :
    Matrix (G.vertexBlockRows q) (DegreeMonomial G.OutputIndex q) K :=
  degreeCoefficientMatrixOn (G.contractionCoordinate K) q (G.vertexBlockRows q)

abbrev EquationIndex (K : Type*) [Field K] (q : ℕ) :=
  (Fin (G.coefficientMatrix K q).rank → G.vertexBlockRows q) ×
    (Fin ((G.coefficientMatrix K q).rank + 1) → DegreeMonomial G.OutputIndex q)

/-- The augmented determinant, with the evaluation row placed first. Its sign
relative to placing that row last has no effect on its vanishing or generated ideal. -/
noncomputable def graphMinor (q : ℕ) (rc : G.EquationIndex K q) : MvPolynomial G.OutputIndex K :=
  degreeMinorOn (G.contractionCoordinate K) q (G.vertexBlockRows q) rc.1 rc.2

theorem coefficientRows_cover (q : ℕ) (d : DegreeMonomial G.OutputIndex q) :
    (degreeSubstitutionColumn (G.contractionCoordinate K) q d).support ⊆ G.vertexBlockRows q :=
  G.monomial_pullback_support_subset_vertexBlockRows q d.val d.property

set_option maxHeartbeats 1500000 in
theorem degreeKernel_eq_span_graphMinors (q : ℕ) :
    LinearMap.ker (pullback (G.contractionCoordinate K)).toLinearMap ⊓ homogeneousSubmodule G.OutputIndex K q =
      Submodule.span K (Set.range (G.graphMinor (K := K) q)) := by
  exact degreeKernel_eq_span_minorsOn _ _ _ (G.coefficientRows_cover q)

theorem graphMinor_graded_equation (q : ℕ) (rc : G.EquationIndex K q) :
    (G.graphMinor q rc).IsHomogeneous q ∧ pullback (G.contractionCoordinate K) (G.graphMinor q rc) = 0 := by
  have h : G.graphMinor q rc ∈
      LinearMap.ker (pullback (G.contractionCoordinate K)).toLinearMap ⊓ homogeneousSubmodule G.OutputIndex K q := by
    rw [G.degreeKernel_eq_span_graphMinors q]
    exact Submodule.subset_span ⟨rc,rfl⟩
  exact ⟨h.2,h.1⟩

/-- The finite collection of positive-degree minors up to the given cutoff. -/
noncomputable def equationsThrough (D : ℕ) : Set (MvPolynomial G.OutputIndex K) :=
  Set.range fun j : Σ q : Fin D, G.EquationIndex K (q.val+1) => G.graphMinor (j.1.val+1) j.2

theorem finite_equationsThrough (D : ℕ) : (G.equationsThrough (K := K) D).Finite := by
  unfold equationsThrough
  exact Set.finite_range _

theorem span_equationsThrough_eq_graded (D : ℕ) :
    Ideal.span (G.equationsThrough (K := K) D) = gradedEquationIdeal (G.contractionCoordinate K) D := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨⟨q,rc⟩,rfl⟩
    exact Ideal.subset_span ⟨q.val+1, q.isLt, G.graphMinor_graded_equation _ rc⟩
  · apply Ideal.span_le.mpr
    rintro f ⟨q,hq,hhom,hf⟩
    by_cases hq0 : q = 0
    · subst q
      have ht : f.totalDegree = 0 := Nat.le_zero.mp hhom.totalDegree_le
      obtain ⟨c, rfl⟩ : ∃ c : K, f = C c := ⟨f.coeff 0, totalDegree_eq_zero_iff_eq_C.mp ht⟩
      rw [pullback, bind₁_C_right, C_eq_zero] at hf
      simp [hf]
    · let j : Fin D := ⟨q-1, by omega⟩
      have hj : j.val+1 = q := by dsimp [j]; omega
      have hker : f ∈ LinearMap.ker (pullback (G.contractionCoordinate K)).toLinearMap ⊓
          homogeneousSubmodule G.OutputIndex K q := ⟨hf,hhom⟩
      rw [G.degreeKernel_eq_span_graphMinors q] at hker
      have hsub : Submodule.span K (Set.range (G.graphMinor (K := K) q)) ≤
          (Ideal.span (G.equationsThrough (K := K) D)).restrictScalars K := by
        apply Submodule.span_le.mpr
        rintro g ⟨rc,rfl⟩
        apply Ideal.subset_span
        have he (n k : ℕ) (h : n = k) (r : G.EquationIndex K k) :
            G.graphMinor n (h.symm ▸ r) = G.graphMinor k r := by subst k; rfl
        exact ⟨⟨j,hj.symm ▸ rc⟩, he _ _ hj rc⟩
      exact hsub hker

theorem network_iff_vanishes_of_span_eq [Infinite K]
    (S : Set (MvPolynomial G.OutputIndex K))
    (hS : Ideal.span S = RingHom.ker (pullback (G.contractionCoordinate K)).toRingHom)
    (x : G.OutputIndex → K) : x ∈ G.network K ↔ ∀ f ∈ S, eval x f = 0 := by
  rw [G.network_eq_polynomialImageClosure K, mem_polynomialImageClosure_iff]
  constructor
  · intro h f hf
    apply h
    change f ∈ RingHom.ker (pullback (G.contractionCoordinate K)).toRingHom
    rw [← hS]
    exact Ideal.subset_span hf
  · intro h f hf
    have hspan : Ideal.span S ≤ RingHom.ker (eval x) := Ideal.span_le.mpr h
    apply hspan
    rw [hS]
    exact hf

/-- The vanishing ideal of the network, defined by all of its affine points. -/
noncomputable def vanishingIdeal (K : Type*) [Field K] : Ideal (MvPolynomial G.OutputIndex K) :=
  ⨅ (x : ↥(G.network K)), RingHom.ker (eval (x.val))

theorem vanishingIdeal_eq_kernel [Infinite K] :
    G.vanishingIdeal K = RingHom.ker (pullback (G.contractionCoordinate K)).toRingHom := by
  ext f
  simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  rw [G.network_eq_polynomialImageClosure K]
  exact eq_zero_on_polynomialImageClosure_iff _ f

end GraphData

end UnrestrictedTensorNetwork

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial
open scoped BigOperators

namespace GraphData

variable {V E : Type*} (G : GraphData V E) [Fintype V] [Fintype E]
variable {K : Type*} [Field K]

/-- The augmented minors through the effective cutoff generate the full
vanishing ideal of the tensor network. -/
theorem span_effective_equations_eq_vanishingIdeal [Infinite K] [Nonempty V] :
    Ideal.span (G.equationsThrough (K := K) G.equationsCutoff) = G.vanishingIdeal K := by
  rw [G.span_equationsThrough_eq_graded, G.gradedEquationIdeal_eq_bounded_contraction,
    G.effective_contraction_kernel_bound, G.vanishingIdeal_eq_kernel]

/-- The explicit finite family cuts out the network for every nonempty graph. -/
theorem network_iff_effective_equations [Infinite K] [Nonempty V] (x : G.OutputIndex → K) :
    x ∈ G.network K ↔
      ∀ f ∈ G.equationsThrough (K := K) G.equationsCutoff, MvPolynomial.eval x f = 0 := by
  apply G.network_iff_vanishes_of_span_eq
  rw [G.span_effective_equations_eq_vanishingIdeal, G.vanishingIdeal_eq_kernel]

omit [Fintype V] [Fintype E] in
def emptyOutputIndex [IsEmpty V] : G.OutputIndex := fun v => isEmptyElim v

omit [Fintype V] [Fintype E] in
noncomputable def emptyGraphEquation [IsEmpty V] : MvPolynomial G.OutputIndex K :=
  X G.emptyOutputIndex - 1

theorem empty_graph_contraction [IsEmpty V] (u : G.Parameter → K) (i : G.OutputIndex) :
    G.contraction u i = 1 := by
  classical
  let : IsEmpty E := ⟨fun e => isEmptyElim (G.endpoint e false)⟩
  let : Unique G.EdgeAssignment := ⟨⟨fun e => isEmptyElim e⟩, fun a => funext fun e => isEmptyElim e⟩
  simp [contraction]

private theorem emptyGraph_network_eq [IsEmpty V] :
    G.network K = affineClosure ({fun _ : G.OutputIndex => 1} : Set (G.OutputIndex → K)) := by
  rw [G.network_eq_polynomialImageClosure K]
  unfold polynomialImageClosure
  congr 1
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    exact (G.eval_contractionCoordinate u i).trans (G.empty_graph_contraction u i)
  · intro h
    rw [Set.mem_singleton_iff] at h
    refine ⟨fun _ => 0, funext fun i => ?_⟩
    rw [h]
    exact (G.eval_contractionCoordinate _ i).trans (G.empty_graph_contraction _ i)

theorem network_iff_emptyGraphEquation [IsEmpty V] (x : G.OutputIndex → K) :
    x ∈ G.network K ↔ eval x (G.emptyGraphEquation (K := K)) = 0 := by
  rw [G.emptyGraph_network_eq]
  constructor
  · intro h
    apply h
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    simp [emptyGraphEquation, hy]
  · intro h f hf
    have hx : x G.emptyOutputIndex = 1 := by simpa [emptyGraphEquation, sub_eq_zero] using h
    have he : x = fun _ => 1 := by
      funext i
      have hi : i = G.emptyOutputIndex := funext fun v => isEmptyElim v
      rw [hi, hx]
    rw [he]
    exact hf _ rfl

theorem span_emptyGraphEquation_eq_vanishingIdeal [Infinite K] [IsEmpty V] :
    Ideal.span ({G.emptyGraphEquation (K := K)} : Set (MvPolynomial G.OutputIndex K)) = G.vanishingIdeal K := by
  classical
  let J : Ideal (MvPolynomial G.OutputIndex K) := Ideal.span {G.emptyGraphEquation (K := K)}
  let π := Ideal.Quotient.mkₐ K J
  let ones : G.OutputIndex → K := fun _ => 1
  let β := Algebra.ofId K (MvPolynomial G.OutputIndex K ⧸ J)
  have hs (f : MvPolynomial G.OutputIndex K) : f ∈ G.vanishingIdeal K ↔
      ∀ x ∈ G.network K, eval x f = 0 := by simp [vanishingIdeal, RingHom.mem_ker]
  change J = G.vanishingIdeal K
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    change G.emptyGraphEquation (K := K) ∈ G.vanishingIdeal K
    apply (hs _).mpr
    intro x hx
    exact (G.network_iff_emptyGraphEquation x).mp hx
  · intro f hf
    have hx : ones ∈ G.network K := (G.network_iff_emptyGraphEquation ones).mpr (by simp [ones, emptyGraphEquation])
    have hv := (hs f).mp hf ones hx
    have hπ : π = β.comp (aeval ones) := by
      apply MvPolynomial.algHom_ext
      intro i
      have hi : i = G.emptyOutputIndex := funext fun v => isEmptyElim v
      have hJ : G.emptyGraphEquation (K := K) ∈ J := Ideal.subset_span (Set.mem_singleton _)
      have hz : π (G.emptyGraphEquation (K := K)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hJ
      simpa only [hi, emptyGraphEquation, map_sub, map_one, sub_eq_zero, AlgHom.comp_apply,
        aeval_X, ones] using hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π f = 0
    rw [hπ, AlgHom.comp_apply]
    change β (eval ones f) = 0
    rw [hv, map_zero]

/-- Explicit equations for all finite graphs. The empty contraction has the single
equation identifying its scalar coordinate with one. -/
noncomputable def unrestrictedEquations (K : Type*) [Field K] : Set (MvPolynomial G.OutputIndex K) := by
  classical
  exact if h : Nonempty V then G.equationsThrough (K := K) G.equationsCutoff else
    letI : IsEmpty V := not_nonempty_iff.mp h
    {G.emptyGraphEquation (K := K)}

theorem unrestrictedEquations_finite : (G.unrestrictedEquations K).Finite := by
  classical
  unfold unrestrictedEquations
  split_ifs
  · exact G.finite_equationsThrough _
  · exact Set.finite_singleton _

theorem span_unrestricted_equations_eq_vanishingIdeal [Infinite K] :
    Ideal.span (G.unrestrictedEquations K) = G.vanishingIdeal K := by
  classical
  unfold unrestrictedEquations
  split_ifs with h
  · exact G.span_effective_equations_eq_vanishingIdeal
  · let : IsEmpty V := not_nonempty_iff.mp h
    exact G.span_emptyGraphEquation_eq_vanishingIdeal

theorem vanishingIdeal_isPrime [Infinite K] : (G.vanishingIdeal K).IsPrime := by
  rw [G.vanishingIdeal_eq_kernel]
  exact RingHom.ker_isPrime (pullback (G.contractionCoordinate K)).toRingHom

/-- Gesmundo Problem 19 for arbitrary finite complex tensor networks. -/
theorem network_iff_unrestricted_equations (x : G.OutputIndex → ℂ) :
    x ∈ G.network ℂ ↔ ∀ f ∈ G.unrestrictedEquations ℂ, eval x f = 0 := by
  apply G.network_iff_vanishes_of_span_eq
  rw [G.span_unrestricted_equations_eq_vanishingIdeal, G.vanishingIdeal_eq_kernel]

end GraphData

end UnrestrictedTensorNetwork

end

section

noncomputable section
namespace UnrestrictedTensorNetwork
namespace GraphData

open GraphTensorNetwork MvPolynomial Matrix

variable {V E : Type*} (G : GraphData V E) [Fintype V] [Fintype E]

/-- The integer matrix before extending coefficients to a field. Its rows are
the exact vertex-block monomials and its columns are the exact-degree output monomials. -/
noncomputable def integerCoefficientMatrix (q : ℕ) :
    Matrix (G.vertexBlockRows q) (DegreeMonomial G.OutputIndex q) ℤ :=
  fun r m => (bind₁ (G.contractionCoordinate ℤ) (monomial m.1 1)).coeff r.1

theorem map_integerCoefficientMatrix {K : Type*} [Field K] (q : ℕ) :
    (G.integerCoefficientMatrix q).map (Int.castRingHom K) = G.coefficientMatrix K q := by
  ext r m : 1
  change Int.castRingHom K ((bind₁ (G.contractionCoordinate ℤ) (monomial m.1 1)).coeff r.1) =
    (bind₁ (G.contractionCoordinate K) (monomial m.1 1)).coeff r.1
  rw [← coeff_map, map_bind₁]
  simp [G.contractionCoordinate_map, map_monomial]

theorem coefficientMatrix_rank_eq_rat {K : Type*} [Field K] [CharZero K] (q : ℕ) :
    (G.coefficientMatrix K q).rank = (G.coefficientMatrix ℚ q).rank :=
  (G.vertexBlockDegreeMatrix_rank_baseChange (Rat.castHom K) q).symm

theorem graphMinor_has_integer_coefficients {K : Type*} [Field K]
    (q : ℕ) (rc : G.EquationIndex K q) :
    ∃ fz : MvPolynomial G.OutputIndex ℤ, map (Int.castRingHom K) fz = G.graphMinor q rc :=
  G.vertexBlockDegreeMinor_has_integer_coefficients q rc.1 rc.2

theorem equationsThrough_have_integer_coefficients {K : Type*} [Field K]
    (D : ℕ) {f : MvPolynomial G.OutputIndex K} (hf : f ∈ G.equationsThrough D) :
    ∃ fz : MvPolynomial G.OutputIndex ℤ, map (Int.castRingHom K) fz = f := by
  obtain ⟨⟨q, rc⟩, rfl⟩ := hf
  exact G.graphMinor_has_integer_coefficients (q.val + 1) rc

theorem unrestrictedEquations_have_integer_coefficients {K : Type*} [Field K]
    {f : MvPolynomial G.OutputIndex K} (hf : f ∈ G.unrestrictedEquations K) :
    ∃ fz : MvPolynomial G.OutputIndex ℤ, map (Int.castRingHom K) fz = f := by
  classical
  unfold unrestrictedEquations at hf
  split_ifs at hf with h
  · exact G.equationsThrough_have_integer_coefficients G.equationsCutoff hf
  · let : IsEmpty V := not_nonempty_iff.mp h
    have hfe : f = G.emptyGraphEquation := Set.mem_singleton_iff.mp hf
    refine ⟨X G.emptyOutputIndex - 1, ?_⟩
    rw [hfe]
    simp [emptyGraphEquation]

end GraphData
end UnrestrictedTensorNetwork


end

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial

section OutsideCoordinates

variable {K ι σ : Type*} [Field K]

theorem exists_finSucc_equiv_with_nonzero_at_zero [Finite ι] {x : ι → K}
    (hx : x ≠ fun _ => 0) : ∃ n : ℕ, ∃ e : ι ≃ Fin (n+1), x (e.symm 0) ≠ 0 := by
  classical
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hex
  let : Fintype ι := Fintype.ofFinite _
  let : Nonempty ι := ⟨i⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := ι)))
  let e₀ := Fintype.equivFinOfCardEq hn
  let e := e₀.trans (Equiv.swap (e₀ i) 0)
  have H : e i = 0 := by simp [e]
  refine ⟨n,e,?_⟩
  rwa [← H, e.symm_apply_apply]

theorem zero_mem_polynomialImageClosure_of_coordinates_zero (F : ι → MvPolynomial σ K)
    (h : ∀ i, eval (fun _ => 0) (F i) = 0) : (fun _ => 0) ∈ polynomialImageClosure F := by
  intro f hf
  exact hf _ ⟨fun _ => 0, funext h⟩

theorem pullback_homogeneousComponent_zero_of_weighted (F : ι → MvPolynomial σ K) (w : σ → ℕ)
    (hw : ∀ i, (F i).IsWeightedHomogeneous w 1) {f : MvPolynomial ι K} (hf : pullback F f = 0) (q : ℕ) :
    pullback F (homogeneousComponent q f) = 0 := by
  change bind₁ F _ = 0
  change bind₁ F f = 0 at hf
  rw [bind₁_homogeneousComponent F w hw, hf, map_zero]

theorem pullback_output_rename {τ : Type*} (F : ι → MvPolynomial σ K) (e : ι ≃ τ)
    (f : MvPolynomial ι K) :
    pullback (F ∘ e.symm) (rename e f) = pullback F f := by
  change bind₁ (F ∘ e.symm) (rename e f) = _
  rw [bind₁_rename]
  have h : (F ∘ ⇑e.symm) ∘ ⇑e = F := by funext i; simp
  rw [h]
  rfl

theorem mem_polynomialImageClosure_output_equiv [Infinite K] {τ : Type*}
    (F : ι → MvPolynomial σ K) (e : ι ≃ τ) (x : ι → K) :
    x ∘ e.symm ∈ polynomialImageClosure (F ∘ e.symm) ↔ x ∈ polynomialImageClosure F := by
  rw [mem_polynomialImageClosure_iff, mem_polynomialImageClosure_iff]
  constructor
  · intro h f hf
    have hz := h _ ((pullback_output_rename F e f).trans hf)
    simpa [eval_rename, Function.comp_def] using hz
  · intro h g hg
    have H := pullback_output_rename (F ∘ e.symm) e.symm g
    have hF : (F ∘ e.symm) ∘ e = F := by funext i; simp
    simp only [Equiv.symm_symm] at H
    rw [hF] at H
    have hz := h _ (H.trans hg)
    simpa only [eval_rename] using hz

end OutsideCoordinates

namespace GraphData

variable {V E K : Type*} [Field K] (G : GraphData V E) [Fintype V] [Fintype E]

theorem zero_mem_network [Nonempty V] : (fun _ => 0) ∈ G.network K := by
  rw [G.network_eq_polynomialImageClosure K]
  apply zero_mem_polynomialImageClosure_of_coordinates_zero
  intro i
  rw [G.eval_contractionCoordinate]
  classical
  simp [contraction]

end GraphData

end UnrestrictedTensorNetwork

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial

variable {V : Type*} (κ : V → Type*) {K : Type*} [Field K]
variable [Fintype V] [∀ v, Fintype (κ v)]

private abbrev DegreeExp (σ : Type*) (q : ℕ) := {m : σ →₀ ℕ // m.degree = q}

private noncomputable instance degreeExpFintype (σ : Type*) [Fintype σ] (q : ℕ) : Fintype (DegreeExp σ q) := by
  classical
  exact Fintype.ofEquiv ↥((Finset.univ : Finset σ).finsuppAntidiag q)
    (Equiv.subtypeEquivRight (fun m => by simp [Finsupp.degree_eq_sum]))

/-- The exponent tuples of one fixed multidegree in the local parameter blocks. -/
abbrev BalancedExponent (q : ℕ) := ∀ v, DegreeExp (κ v) q

private noncomputable def jointExponent (b : ∀ v, κ v →₀ ℕ) : (Σ v, κ v) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => b x.1 x.2)

@[simp] private theorem jointExponent_apply (b : ∀ v, κ v →₀ ℕ) (v : V) (i : κ v) :
    jointExponent κ b ⟨v, i⟩ = b v i := by
  simp [jointExponent]

private theorem jointExponent_injective : Function.Injective (jointExponent κ) := by
  intro a b hab
  funext v
  ext i
  simpa only [jointExponent_apply] using congrArg (fun x : (Σ v, κ v) →₀ ℕ => x ⟨v, i⟩) hab

private noncomputable def tupleExponent (u : ∀ v, κ v) : (Σ v, κ v) →₀ ℕ :=
  jointExponent κ (fun v => Finsupp.single (u v) 1)

/-- The algebra homomorphism induced by the Segre parameterization. -/
noncomputable def segSubst : MvPolynomial (∀ v, κ v) K →ₐ[K] MvPolynomial (Σ v, κ v) K :=
  bind₁ (fun u => monomial (tupleExponent κ u) 1)

/-- The coordinate of a simple tensor is the product of its local coordinates. -/
theorem segSubst_X (u : ∀ v, κ v) :
    segSubst (K := K) κ (X u) = ∏ v, X (⟨v, u v⟩ : Σ w, κ w) := by
  classical
  rw [segSubst, bind₁_X_right]
  simp only [X]
  rw [← monomial_sum_one]
  apply congrArg (fun a : (Σ v, κ v) →₀ ℕ => monomial a (1 : K))
  apply Finsupp.ext
  rintro ⟨v, j⟩
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem v (Finset.mem_univ v)]
  · simp only [tupleExponent, jointExponent_apply, Finsupp.single_apply, Sigma.mk.injEq, heq_eq_eq,
      true_and]
  · intro w _ hw
    apply Finsupp.single_eq_of_ne
    exact fun h => hw (congrArg Sigma.fst h).symm

private theorem exists_exponent_enumeration {σ : Type*} (q : ℕ) (b : σ →₀ ℕ) (hb : b.degree = q) :
    ∃ f : Fin q → σ, (∑ t, Finsupp.single (f t) 1) = b := by
  classical
  induction q generalizing b with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    symm
    by_contra h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
    have hs := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (by simpa using hi))
    have hh := Finsupp.degree_mono (show Finsupp.single i 1 ≤ b from hs)
    simp [hb] at hh
  | succ q ih =>
    have hb0 : b ≠ 0 := by intro h; simp [h] at hb
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hb0
    have hs : Finsupp.single i 1 ≤ b := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (by simpa using hi))
    let b' := b - Finsupp.single i 1
    have hadd : b' + Finsupp.single i 1 = b := tsub_add_cancel_of_le hs
    have hd : b'.degree = q := by
      have H := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single, hb] at H
      omega
    obtain ⟨f, hf⟩ := ih b' hd
    refine ⟨Fin.cons i f, ?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf, add_comm] using hadd

private theorem segSubst_monomial_of_enum {q : ℕ} (f : Fin q → ∀ v, κ v) :
    segSubst (K := K) κ (monomial (∑ t, Finsupp.single (f t) 1) 1) =
      monomial (jointExponent κ (fun v => ∑ t, Finsupp.single (f t v) 1)) 1 := by
  rw [monomial_sum_one]
  change segSubst κ (∏ t, X (f t)) = _
  simp only [map_prod, segSubst, bind₁_X_right, ← monomial_sum_one]
  apply congrArg (fun a : (Σ v, κ v) →₀ ℕ => monomial a (1 : K))
  apply Finsupp.ext
  rintro ⟨v, i⟩
  simp [tupleExponent, Finsupp.finsetSum_apply]

/-- Degree `q` in the homogeneous coordinate algebra of the Segre cone, realized
inside the polynomial ring in the local coordinates. -/
noncomputable def segDegreeSpace (q : ℕ) : Submodule K (MvPolynomial (Σ v, κ v) K) :=
  (homogeneousSubmodule (∀ v, κ v) K q).map (segSubst κ).toLinearMap

theorem segDegreeSpace_eq_span (q : ℕ) :
    segDegreeSpace (K := K) κ q =
      Submodule.span K (Set.range fun b : BalancedExponent κ q => monomial (jointExponent κ (fun v => (b v).1)) 1) := by
  classical
  rw [segDegreeSpace, homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single,
    Submodule.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨f, hf⟩ := exists_exponent_enumeration q a ha
    let b : BalancedExponent κ q := fun v => ⟨∑ t, Finsupp.single (f t v) 1, by simp [map_sum]⟩
    refine ⟨b, ?_⟩
    simpa only [AlgHom.toLinearMap_apply, MvPolynomial.single_eq_monomial, hf, b] using
      (segSubst_monomial_of_enum (K := K) κ f).symm
  · rintro ⟨b, rfl⟩
    choose f hf using fun v => exists_exponent_enumeration q (b v).1 (b v).2
    let g : Fin q → ∀ v, κ v := fun t v => f v t
    let a := ∑ t, Finsupp.single (g t) 1
    have ha : a.degree = q := by simp [a, map_sum]
    refine ⟨monomial a 1, ⟨a, ha, single_eq_monomial _ _⟩, ?_⟩
    simpa only [AlgHom.toLinearMap_apply, a, g, hf] using segSubst_monomial_of_enum (K := K) κ g

private theorem card_degreeExp (σ : Type*) [Fintype σ] (q : ℕ) :
    Fintype.card (DegreeExp σ q) = (Fintype.card σ + q - 1).choose q := by
  classical
  let s : Finset σ := Finset.univ
  let e : DegreeExp σ q ≃ ↥(s.finsuppAntidiag q) :=
    Equiv.subtypeEquivRight (fun m => by simp [s, Finsupp.degree_eq_sum])
  calc
    _ = (s.finsuppAntidiag q).card := (Fintype.card_congr e).trans (Fintype.card_coe _)
    _ = _ := by rw [Finset.card_finsuppAntidiag_nat_eq_choose]; simp [s]

/-- Exact Hilbert function for the Segre cone. -/
theorem segDegreeSpace_finrank (q : ℕ) :
    Module.finrank K (segDegreeSpace (K := K) κ q) =
      ∏ v, (Fintype.card (κ v) + q - 1).choose q := by
  classical
  have hi : Function.Injective (fun b : BalancedExponent κ q => jointExponent κ (fun v => (b v).1)) := by
    intro a b hab
    funext v
    exact Subtype.ext (congrFun (jointExponent_injective κ hab) v)
  have hl := (basisMonomials (Σ v, κ v) K).linearIndependent.comp _ hi
  rw [segDegreeSpace_eq_span, finrank_span_eq_card (by simpa [coe_basisMonomials, Function.comp_def] using hl),
    Fintype.card_pi]
  simp only [card_degreeExp]

/-- A sum of Segre monomials factors as a linear coordinate substitution followed
by Segre substitution. The tensor-network contraction is such a sum over the
finite set of bond assignments. -/
theorem contraction_factors_segre {ι γ : Type*} [Fintype γ] (select : ι → γ → ∀ v, κ v) :
    (bind₁ fun i => (∑ g, ∏ v, X (⟨v, select i g v⟩ : Σ w, κ w) : MvPolynomial (Σ w, κ w) K)) =
      (segSubst κ).comp (bind₁ fun i => ∑ g, X (select i g)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [bind₁_X_right, AlgHom.comp_apply, map_sum, segSubst_X]

section NumericalDegree

variable (p : V → ℕ)

/-- The exact factorial quotient appearing in the Segre degree bound. -/
def segreCutoff : ℕ := Nat.multinomial Finset.univ (fun v => p v - 1)

theorem segreCutoff_formula :
    segreCutoff p = (∑ v, (p v - 1)).factorial / (∏ v, (p v - 1).factorial) := rfl

theorem segreCutoff_pos : 0 < segreCutoff p := Nat.multinomial_pos _ _

/-- A univariate polynomial giving the Segre Hilbert function in every degree. -/
noncomputable def segHilbertPolynomial : Polynomial ℚ :=
  ∏ v, Polynomial.preHilbertPoly ℚ (p v - 1) 0

theorem segHilbertPolynomial_natDegree : (segHilbertPolynomial p).natDegree = ∑ v, (p v - 1) := by
  unfold segHilbertPolynomial
  rw [Polynomial.natDegree_prod]
  · simp only [Polynomial.natDegree_preHilbertPoly]
  · intro v _ hz
    have H := congrArg Polynomial.leadingCoeff hz
    simp [Polynomial.leadingCoeff_preHilbertPoly] at H
    exact (Nat.factorial_pos (p v - 1)).ne' H

theorem segHilbertPolynomial_eval (q : ℕ) :
    (segHilbertPolynomial p).eval (q : ℚ) = ↑(∏ v, (q + (p v - 1)).choose (p v - 1)) := by
  change Polynomial.evalRingHom (q : ℚ) (∏ v, Polynomial.preHilbertPoly ℚ (p v - 1) 0) = _
  rw [map_prod, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro v _
  change (Polynomial.preHilbertPoly ℚ (p v - 1) 0).eval (q : ℚ) = _
  simpa only [Nat.sub_zero] using Polynomial.preHilbertPoly_eq_choose_sub_add ℚ (p v - 1) (Nat.zero_le q)

theorem segHilbertPolynomial_scaledLeadingCoeff :
    ((∑ v, (p v - 1)).factorial : ℚ) * (segHilbertPolynomial p).leadingCoeff = (segreCutoff p : ℚ) := by
  have h : (((∏ v, (p v - 1).factorial) * segreCutoff p : ℕ) : ℚ) =
      ((∑ v, (p v - 1)).factorial : ℚ) := by
    exact_mod_cast (show (∏ v, (p v - 1).factorial) * segreCutoff p = (∑ v, (p v - 1)).factorial from
      Nat.multinomial_spec Finset.univ (fun v => p v - 1))
  rw [segHilbertPolynomial, Polynomial.leadingCoeff_prod]
  simp only [Polynomial.leadingCoeff_preHilbertPoly, Finset.prod_inv_distrib]
  rw [← h, Nat.cast_mul, Nat.cast_prod]
  have hne : (∏ v, ((p v - 1).factorial : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact_mod_cast (Nat.factorial_pos (p v - 1)).ne'
  rw [mul_comm _ (↑(segreCutoff p) : ℚ), mul_assoc, mul_inv_cancel₀ hne, mul_one]

end NumericalDegree

theorem segHilbertPolynomial_evaluates_finrank [∀ v, Nonempty (κ v)] (q : ℕ) :
    (segHilbertPolynomial fun v => Fintype.card (κ v)).eval (q : ℚ) =
      (Module.finrank K (segDegreeSpace (K := K) κ q) : ℚ) := by
  rw [segHilbertPolynomial_eval, segDegreeSpace_finrank]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  have hpos : 0 < Fintype.card (κ v) := Fintype.card_pos
  rw [show Fintype.card (κ v) + q - 1 = q + (Fintype.card (κ v) - 1) by omega, Nat.choose_symm_add]

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- In a homogeneous ideal, a bounded-degree separator from the origin can
be converted into a homogeneous separator of the exact degree bound. -/
theorem exists_homogeneous_separator_of_totalDegree {I : Ideal (MvPolynomial σ K)}
    (hcomponents : ∀ f ∈ I, ∀ q, homogeneousComponent q f ∈ I)
    {y : σ → K} (hy : y ≠ 0) {D : ℕ} {f : MvPolynomial σ K}
    (hf : f ∈ I) (hdeg : f.totalDegree ≤ D) (he : eval y f ≠ 0) :
    ∃ g ∈ I, g.IsHomogeneous D ∧ eval y g ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨q, hq, hqne⟩ : ∃ q < f.totalDegree + 1, eval y (homogeneousComponent q f) ≠ 0 := by
    by_contra! h
    apply he
    rw [← sum_homogeneousComponent f, map_sum]
    exact Finset.sum_eq_zero fun j hj => h j (Finset.mem_range.mp hj)
  have hqD : q ≤ D := (Nat.lt_succ_iff.mp hq).trans hdeg
  let g := X i ^ (D - q) * homogeneousComponent q f
  refine ⟨g, Ideal.mul_mem_left _ _ (hcomponents f hf q), ?_, ?_⟩
  · simpa only [g, one_mul, Nat.sub_add_cancel hqD] using
      ((isHomogeneous_X (R := K) i).pow (D - q)).mul (homogeneousComponent_isHomogeneous q f)
  · simpa [g] using mul_ne_zero (pow_ne_zero (D - q) hi) hqne

/-- If zero belongs to the full zero locus, bounded-degree separation and
exact homogeneous degree separation give the same common zero set. -/
theorem zeroLocus_eq_exact_degree_of_bounded_separation {I : Ideal (MvPolynomial σ K)}
    (hcomponents : ∀ f ∈ I, ∀ q, homogeneousComponent q f ∈ I)
    (hzero : ∀ f ∈ I, eval (0 : σ → K) f = 0) (D : ℕ)
    (hsep : ∀ y : σ → K, (∃ f ∈ I, eval y f ≠ 0) →
      ∃ f ∈ I, f.totalDegree ≤ D ∧ eval y f ≠ 0) :
    {y : σ → K | ∀ f ∈ I, eval y f = 0} =
      {y : σ → K | ∀ f ∈ I, f.IsHomogeneous D → eval y f = 0} := by
  ext y
  constructor
  · exact fun h f hf _ => h f hf
  · intro h f hf
    by_contra hne
    have hy : y ≠ 0 := fun hz => hne (hz ▸ hzero f hf)
    obtain ⟨f', hf', hd', he'⟩ := hsep y ⟨f, hf, hne⟩
    obtain ⟨g, hg, hgd, hge⟩ := exists_homogeneous_separator_of_totalDegree hcomponents hy hf' hd' he'
    exact hge (h g hg hgd)

/-- A homogeneous separator nonzero on the first coordinate axis becomes a
polynomial in that coordinate with a nonzero constant leading coefficient. -/
theorem leadingCoeff_finSuccEquiv_of_homogeneous {n d : ℕ} {f : MvPolynomial (Fin (n+1)) K}
    (hf : f.IsHomogeneous d) (he : eval (Fin.cons 1 0) f ≠ 0) :
    (finSuccEquiv K n f).leadingCoeff = C (eval (Fin.cons 1 0) f) := by
  have hf0 : f ≠ 0 := fun hz => he (by simp [hz])
  let g := finSuccEquiv K n f
  have hd : g.natDegree ≤ d := by
    rw [show g = finSuccEquiv K n f from rfl, natDegree_finSuccEquiv, ← hf.totalDegree hf0]
    exact degreeOf_le_totalDegree f 0
  have haux : ∀ i ∈ Finset.range d, constantCoeff (g.coeff i) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    apply (hf.finSuccEquiv_coeff_isHomogeneous i (d-i) (by omega)).coeff_eq_zero
    simp only [map_zero, ne_eq, eq_comm, Nat.sub_eq_zero_iff_le, not_le]
    exact hi
  have hc : eval (Fin.cons 1 0) f = constantCoeff (g.coeff d) := by
    rw [eval_eq_eval_mv_eval', ← show g = finSuccEquiv K n f from rfl, Polynomial.eval_one_map,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), eval_zero, map_sum, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => by simpa using haux i hi)]
    simp
  have hcoeff : g.coeff d = C (eval (Fin.cons 1 0) f) := by
    rw [hc, constantCoeff_eq]
    apply totalDegree_eq_zero_iff_eq_C.mp
    exact (hf.finSuccEquiv_coeff_isHomogeneous d 0 (Nat.add_zero d)).totalDegree_le.antisymm (Nat.zero_le _)
  have hdn : g.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd
    (by
      rw [hcoeff]
      intro hz
      apply he
      simpa only [MvPolynomial.constantCoeff_C, map_zero] using
        congrArg (MvPolynomial.constantCoeff (σ := Fin n) (R := K)) hz)
  rw [show (finSuccEquiv K n f) = g from rfl, Polynomial.leadingCoeff, hdn, hcoeff]

/-- Projecting away from the first axis is integral on a homogeneous quotient
whenever a homogeneous equation separates that axis from the zero locus. -/
theorem firstAxisProjection_integral {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin (n+1)) K)) {f : MvPolynomial (Fin (n+1)) K}
    (hmem : f ∈ I) (hf : f.IsHomogeneous d) (he : eval (Fin.cons 1 0) f ≠ 0) :
    ((Ideal.Quotient.mkₐ K I).comp (rename Fin.succ)).IsIntegral := by
  let E := finSuccEquiv K n
  let J := I.map E
  have hJ : J.map E.symm = I := by
    change (I.map E.toRingEquiv.toRingHom).map E.symm.toRingEquiv.toRingHom = I
    have hE : E.symm.toRingEquiv.toRingHom.comp E.toRingEquiv.toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro x
      exact E.symm_apply_apply x
    rw [Ideal.map_map, hE, Ideal.map_id]
  have hJ' : I = J.map (E.symm : _ →+* _) := hJ.symm
  let U := Ideal.quotientEquivAlg (R₁ := K) J I E.symm hJ'
  let H := (Ideal.Quotient.mkₐ (MvPolynomial (Fin n) K) J).comp
    (Algebra.ofId (MvPolynomial (Fin n) K) (Polynomial (MvPolynomial (Fin n) K)))
  have hu : IsUnit (E f).leadingCoeff := by
    rw [show E = finSuccEquiv K n from rfl, leadingCoeff_finSuccEquiv_of_homogeneous hf he]
    exact (isUnit_iff_ne_zero.mpr he).map MvPolynomial.C
  have hH : H.IsIntegral := by
    apply (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu).quotient_isIntegral
    exact Submodule.smul_of_tower_mem _ hu.unit⁻¹.val (Ideal.mem_map_of_mem _ hmem)
  have hEq : U.toAlgHom.comp (H.restrictScalars K) = (Ideal.Quotient.mkₐ K I).comp (rename Fin.succ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, rename_X, H, Algebra.ofId_apply,
      Polynomial.algebraMap_eq, Ideal.Quotient.mkₐ_eq_mk]
    change U (Ideal.Quotient.mk J (Polynomial.C (X j))) = Ideal.Quotient.mk I (X j.succ)
    calc
      _ = Ideal.Quotient.mk I (E.symm (Polynomial.C (X j))) :=
        Ideal.quotientEquivAlg_mk (I := J) (J := I) E.symm hJ' _
      _ = _ := by
        rw [← finSuccEquiv_X_succ]
        exact congrArg (Ideal.Quotient.mk I) (E.symm_apply_apply _)
  rw [← hEq]
  intro x
  obtain ⟨z, rfl⟩ := U.surjective x
  obtain ⟨P, hP, hz⟩ := hH z
  refine ⟨P, hP, ?_⟩
  let u : (Polynomial (MvPolynomial (Fin n) K) ⧸ J) →+* (MvPolynomial (Fin (n+1)) K ⧸ I) :=
    U.toRingEquiv.toRingHom
  change Polynomial.eval₂ (u.comp H.toRingHom) (u z) P = 0
  rw [← Polynomial.hom_eval₂, hz, map_zero]

end TensorNetworkSegreGeometry


namespace TensorNetworkSegreGeometry

open MvPolynomial

section LinearNormalization

variable {K σ τ : Type*} [Field K]

/-- A substitution by linear forms preserves each homogeneous degree. -/
theorem homogeneous_bind_linear (F : σ → MvPolynomial τ K) (hF : ∀ i, (F i).IsHomogeneous 1)
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) : (bind₁ F f).IsHomogeneous d := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  rw [bind₁_monomial]
  have hpow : (∏ i ∈ m.support, F i ^ m i).IsHomogeneous (∑ i ∈ m.support, m i) := by
    apply MvPolynomial.IsHomogeneous.prod
    intro i _
    simpa using (hF i).pow (m i)
  have hd : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
  simpa only [← Finsupp.degree_apply, hd] using hpow.C_mul (f.coeff m)

/-- Degree-preserving substitution commutes with taking the homogeneous components. -/
theorem homogeneousComponent_bind_linear (F : σ → MvPolynomial τ K)
    (hF : ∀ i, (F i).IsHomogeneous 1) (d : ℕ) (f : MvPolynomial σ K) :
    homogeneousComponent d (bind₁ F f) = bind₁ F (homogeneousComponent d f) := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum, map_sum]
  by_cases hd : d < f.totalDegree + 1
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
    · exact homogeneousComponent_eq_self (homogeneous_bind_linear F hF (homogeneousComponent_isHomogeneous d f))
    · intro j _ hj
      rw [homogeneousComponent_of_mem (homogeneous_bind_linear F hF (homogeneousComponent_isHomogeneous j f)),
        if_neg hj.symm]
  · rw [Finset.sum_eq_zero, homogeneousComponent_eq_zero _ _ (by omega), map_zero]
    intro j hj
    have hn : d ≠ j := by intro h; exact hd (h ▸ Finset.mem_range.mp hj)
    rw [homogeneousComponent_of_mem (homogeneous_bind_linear F hF (homogeneousComponent_isHomogeneous j f)),
      if_neg hn]

private noncomputable def sendAxisForms {n : ℕ} (y : Fin (n + 1) → K) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
  Fin.cases (C (y 0) * X 0) fun i => X i.succ + C (y i.succ) * X 0

private noncomputable def returnAxisForms {n : ℕ} (y : Fin (n + 1) → K) :
    Fin (n + 1) → MvPolynomial (Fin (n + 1)) K :=
  Fin.cases (C (y 0)⁻¹ * X 0) fun i => X i.succ - C (y i.succ * (y 0)⁻¹) * X 0

private theorem sendAxisForms_homogeneous {n : ℕ} (y : Fin (n + 1) → K) :
    ∀ i, (sendAxisForms y i).IsHomogeneous 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact isHomogeneous_C_mul_X _ _
  · exact (isHomogeneous_X (R := K) _).add (isHomogeneous_C_mul_X _ _)

private theorem returnAxisForms_homogeneous {n : ℕ} (y : Fin (n + 1) → K) :
    ∀ i, (returnAxisForms y i).IsHomogeneous 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact isHomogeneous_C_mul_X _ _
  · exact (isHomogeneous_X (R := K) _).sub (isHomogeneous_C_mul_X _ _)

private noncomputable def sendAxisEquiv {n : ℕ} (y : Fin (n + 1) → K) (hy : y 0 ≠ 0) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K := by
  let a := bind₁ (sendAxisForms y)
  let b := bind₁ (returnAxisForms y)
  have hinv : (C (y 0)⁻¹ : MvPolynomial (Fin (n + 1)) K) * C (y 0) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hy, map_one]
  have hab : a.comp b = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [a, b, AlgHom.comp_apply, bind₁_X_right, returnAxisForms, sendAxisForms,
        Fin.cases_zero, map_mul, bind₁_C_right, AlgHom.id_apply]
      rw [← mul_assoc, hinv, one_mul]
    · simp only [a, b, AlgHom.comp_apply, bind₁_X_right, returnAxisForms, sendAxisForms,
        Fin.cases_zero, Fin.cases_succ, map_sub, map_mul, bind₁_C_right, AlgHom.id_apply]
      have hs : C (y i.succ * (y 0)⁻¹) * (C (y 0) * (X 0 : MvPolynomial (Fin (n+1)) K)) =
          C (y i.succ) * X 0 := by
        rw [map_mul, mul_assoc, ← mul_assoc (C (y 0)⁻¹), hinv, one_mul]
      rw [map_mul] at hs
      rw [hs, add_sub_cancel_right]
  have hba : b.comp a = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [a, b, AlgHom.comp_apply, bind₁_X_right, returnAxisForms, sendAxisForms,
        Fin.cases_zero, map_mul, bind₁_C_right, AlgHom.id_apply]
      rw [← mul_assoc, mul_comm (C (y 0)), hinv, one_mul]
    · simp only [a, b, AlgHom.comp_apply, bind₁_X_right, returnAxisForms, sendAxisForms,
        Fin.cases_zero, Fin.cases_succ, map_add, map_mul, bind₁_C_right, AlgHom.id_apply]
      rw [← mul_assoc, ← map_mul]
      exact sub_add_cancel _ _
  exact AlgEquiv.ofAlgHom a b hab hba

private theorem eval_sendAxisEquiv {n : ℕ} (y : Fin (n + 1) → K) (hy : y 0 ≠ 0)
    (f : MvPolynomial (Fin (n + 1)) K) : eval (Fin.cons 1 0) (sendAxisEquiv y hy f) = eval y f := by
  change aeval (Fin.cons 1 0) (bind₁ (sendAxisForms y) f) = aeval y f
  rw [aeval_bind₁]
  apply congrArg (fun g : Fin (n + 1) → K => aeval g f)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sendAxisForms]
  · simp [sendAxisForms]

private theorem isHomogeneous_of_rename_succ {n q : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p.IsHomogeneous q) : (rename Fin.succ p).IsHomogeneous q := hp.rename_isHomogeneous

private theorem homogeneousComponent_rename_succ {n : ℕ} (q : ℕ) (p : MvPolynomial (Fin n) K) :
    homogeneousComponent q (rename Fin.succ p) = rename Fin.succ (homogeneousComponent q p) := by
  exact (rename_homogeneousComponent (φ := Fin.succ) q p).symm

private theorem homogeneousComponent_sendAxisEquiv {n : ℕ} (y : Fin (n + 1) → K)
    (hy : y 0 ≠ 0) (q : ℕ) (p : MvPolynomial (Fin (n+1)) K) :
    homogeneousComponent q (sendAxisEquiv y hy p) = sendAxisEquiv y hy (homogeneousComponent q p) := by
  change homogeneousComponent q (bind₁ (sendAxisForms y) p) = bind₁ (sendAxisForms y) (homogeneousComponent q p)
  exact homogeneousComponent_bind_linear (sendAxisForms y) (sendAxisForms_homogeneous y) q p

private theorem returnAxis_homogeneous {n q : ℕ} (y : Fin (n + 1) → K) (hy : y 0 ≠ 0)
    {p : MvPolynomial (Fin (n+1)) K} (hp : p.IsHomogeneous q) :
    ((sendAxisEquiv y hy).symm p).IsHomogeneous q := by
  change (bind₁ (returnAxisForms y) p).IsHomogeneous q
  exact homogeneous_bind_linear (returnAxisForms y) (returnAxisForms_homogeneous y) hp

private theorem map_sendAxis_components {n : ℕ} (I : Ideal (MvPolynomial (Fin (n+1)) K))
    (hI : ∀ p ∈ I, ∀ q, homogeneousComponent q p ∈ I)
    (y : Fin (n + 1) → K) (hy : y 0 ≠ 0) :
    ∀ p ∈ I.map (sendAxisEquiv y hy), ∀ q, homogeneousComponent q p ∈ I.map (sendAxisEquiv y hy) := by
  intro p hp q
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (sendAxisEquiv y hy).surjective).mp hp
  rw [homogeneousComponent_sendAxisEquiv]
  exact Ideal.mem_map_of_mem _ (hI w hw q)

private theorem map_sendAxis_proper {n : ℕ} {I : Ideal (MvPolynomial (Fin (n+1)) K)}
    (hI : I ≠ ⊤) (y : Fin (n + 1) → K) (hy : y 0 ≠ 0) : I.map (sendAxisEquiv y hy) ≠ ⊤ := by
  intro h
  have hone : 1 ∈ I.map (sendAxisEquiv y hy) := by rw [h]; exact Submodule.mem_top
  obtain ⟨w, hw, he⟩ := (Ideal.mem_map_iff_of_surjective _ (sendAxisEquiv y hy).surjective).mp hone
  have hw1 : w = 1 := (sendAxisEquiv y hy).injective (by simpa using he)
  exact hI ((Ideal.eq_top_iff_one I).mpr (hw1 ▸ hw))

private theorem map_sendAxis_roundtrip {n : ℕ} (I : Ideal (MvPolynomial (Fin (n+1)) K))
    (y : Fin (n + 1) → K) (hy : y 0 ≠ 0) :
    I = (I.map (sendAxisEquiv y hy)).map (sendAxisEquiv y hy).symm := by
  let T := sendAxisEquiv y hy
  have hT : T.symm.toRingEquiv.toRingHom.comp T.toRingEquiv.toRingHom = RingHom.id _ := by
    apply RingHom.ext
    intro x
    exact T.symm_apply_apply x
  symm
  change (I.map T.toRingEquiv.toRingHom).map T.symm.toRingEquiv.toRingHom = I
  rw [Ideal.map_map, hT, Ideal.map_id]

open Ideal RingHom in
/-- Homogeneous Noether normalization using linear forms as the normalizing
generators. This specializes Mathlib's Noether normalization argument to
homogeneous ideals over infinite fields. -/
theorem exists_linear_homogeneous_normalization [Infinite K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤)
    (hcomp : ∀ p ∈ I, ∀ q, homogeneousComponent q p ∈ I) :
    ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin n) K),
      (∀ i, (L i).IsHomogeneous 1) ∧
      Function.Injective ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)) ∧
      ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)).IsIntegral := by
  classical
  induction n with
  | zero =>
    have hinj : Function.Injective (Ideal.Quotient.mkₐ K I) := by
      intro a b hab
      simp only [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at hab
      by_contra hab'
      have hn := sub_ne_zero.mpr hab'
      have he := eq_C_of_isEmpty (a - b)
      rw [he] at hab hn
      have hu : IsUnit (C ((a - b).coeff 0) : MvPolynomial (Fin 0) K) := by
        apply IsUnit.map C
        exact (isUnit_iff_ne_zero.mpr (fun hz => hn (hz ▸ map_zero _)))
      exact hI (I.eq_top_of_isUnit_mem hab hu)
    have hex : (bind₁ (fun i : Fin 0 => (X i : MvPolynomial (Fin 0) K))) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      exact fun i => Fin.elim0 i
    refine ⟨0, X, fun i => Fin.elim0 i, ?_, ?_⟩ <;> rw [hex, AlgHom.comp_id]
    · exact hinj
    · exact isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  | succ n ih =>
    by_cases hbot : I = ⊥
    · have heq : bind₁ (fun i : Fin (n+1) => (X i : MvPolynomial (Fin (n+1)) K)) = AlgHom.id K _ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      refine ⟨n+1, X, fun i => isHomogeneous_X (R := K) i, ?_, ?_⟩ <;> rw [heq, AlgHom.comp_id]
      · exact ((Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hbot).injective
      · exact isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
    · obtain ⟨f₀, hf₀, hf₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨d, f, hf, hhom, hfne⟩ : ∃ d, ∃ f ∈ I, f.IsHomogeneous d ∧ f ≠ 0 := by
        by_contra! h
        apply hf₀ne
        rw [← sum_homogeneousComponent f₀]
        exact Finset.sum_eq_zero fun d _ => h d _ (hcomp f₀ hf₀ d) (homogeneousComponent_isHomogeneous d f₀)
      obtain ⟨y, hy⟩ : ∃ y : Fin (n+1) → K, eval y (X 0 * f) ≠ 0 := by
        by_contra! h
        apply mul_ne_zero (X_ne_zero (R := K) 0) hfne
        exact MvPolynomial.funext (by simpa using h)
      rw [map_mul, eval_X] at hy
      have hy₀ := left_ne_zero_of_mul hy
      let T := sendAxisEquiv y hy₀
      let I' := I.map T
      have hI' : I' ≠ ⊤ := map_sendAxis_proper hI y hy₀
      have hcomp' := map_sendAxis_components I hcomp y hy₀
      have hf' : T f ∈ I' := Ideal.mem_map_of_mem _ hf
      have hfh' : (T f).IsHomogeneous d := homogeneous_bind_linear _ (sendAxisForms_homogeneous y) hhom
      have hfe' : eval (Fin.cons 1 0) (T f) ≠ 0 := by
        change eval (Fin.cons 1 0) (sendAxisEquiv y hy₀ f) ≠ 0
        rw [eval_sendAxisEquiv]
        exact right_ne_zero_of_mul hy
      let g : MvPolynomial (Fin n) K →ₐ[K] (MvPolynomial (Fin (n+1)) K ⧸ I') :=
        (Ideal.Quotient.mkₐ K I').comp (rename Fin.succ)
      have hg : g.IsIntegral := firstAxisProjection_integral I' hf' hfh' hfe'
      let J := RingHom.ker g
      let : Nontrivial (MvPolynomial (Fin (n+1)) K ⧸ I') := Ideal.Quotient.nontrivial_iff.mpr hI'
      have hJ : J ≠ ⊤ := RingHom.ker_ne_top g
      have hcompJ (p : MvPolynomial (Fin n) K) (hp : p ∈ J) (q : ℕ) : homogeneousComponent q p ∈ J := by
        change Ideal.Quotient.mk I' (rename Fin.succ p) = 0 at hp
        change Ideal.Quotient.mk I' (rename Fin.succ (homogeneousComponent q p)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← homogeneousComponent_rename_succ]
        exact hcomp' _ (Ideal.Quotient.eq_zero_iff_mem.mp hp) _
      obtain ⟨m, F, hF, hInj, hInt⟩ := ih J hJ hcompJ
      let U := Ideal.kerLiftAlg g
      have hE : I = I'.map (T.symm : _ →+* _) := map_sendAxis_roundtrip I y hy₀
      let E := Ideal.quotientEquivAlg (R₁ := K) I' I T.symm hE
      let L (j : Fin m) := T.symm (rename Fin.succ (F j))
      have hUg : U.comp (Ideal.Quotient.mkₐ K J) = g := by
        apply AlgHom.ext
        intro p
        exact Ideal.kerLiftAlg_mk g p
      have hU : U.IsIntegral := (hUg.symm ▸ hg).tower_top _ _
      have hMaps : (Ideal.Quotient.mkₐ K I).comp (bind₁ L) =
          E.toAlgHom.comp (U.comp ((Ideal.Quotient.mkₐ K J).comp (bind₁ F))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, bind₁_X_right, L, Ideal.Quotient.mkₐ_eq_mk, U]
        rw [Ideal.kerLiftAlg_mk]
        change Ideal.Quotient.mk I (T.symm (rename Fin.succ (F i))) =
          E (Ideal.Quotient.mk I' (rename Fin.succ (F i)))
        exact (Ideal.quotientEquivAlg_mk (I := I') (J := I) T.symm hE _).symm
      refine ⟨m, L, (fun i => returnAxis_homogeneous y hy₀ (isHomogeneous_of_rename_succ (hF i))), ?_, ?_⟩
      · rw [hMaps]
        exact E.injective.comp ((Ideal.kerLiftAlg_injective g).comp hInj)
      · rw [hMaps]
        exact (hInt.trans _ _ hU).trans _ _ (isIntegral_of_surjective _ E.surjective)

open Ideal RingHom in
/-- Choose the linear normalizing generators to vanish at a specified
outside point with a nonzero first coordinate. -/
theorem exists_linear_homogeneous_normalization_away [Infinite K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n+1)) K)) (hI : I ≠ ⊤)
    (hcomp : ∀ p ∈ I, ∀ q, homogeneousComponent q p ∈ I)
    (y : Fin (n+1) → K) (hy₀ : y 0 ≠ 0) (hsep : ∃ f ∈ I, eval y f ≠ 0) :
    ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin (n+1)) K),
      (∀ i, (L i).IsHomogeneous 1 ∧ eval y (L i) = 0) ∧
      Function.Injective ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)) ∧
      ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)).IsIntegral := by
  obtain ⟨f₀, hf₀, hfe₀⟩ := hsep
  have hy : y ≠ 0 := fun h => hy₀ (congrFun h 0)
  obtain ⟨f, hf, hhom, hfe⟩ := exists_homogeneous_separator_of_totalDegree hcomp hy hf₀ le_rfl hfe₀
  let T := sendAxisEquiv y hy₀
  let I' := I.map T
  have hI' : I' ≠ ⊤ := map_sendAxis_proper hI y hy₀
  have hcomp' := map_sendAxis_components I hcomp y hy₀
  have hf' : T f ∈ I' := Ideal.mem_map_of_mem _ hf
  have hfh' : (T f).IsHomogeneous f₀.totalDegree := homogeneous_bind_linear _ (sendAxisForms_homogeneous y) hhom
  have hfe' : eval (Fin.cons 1 0) (T f) ≠ 0 := (eval_sendAxisEquiv y hy₀ f).trans_ne hfe
  let g : MvPolynomial (Fin n) K →ₐ[K] (MvPolynomial (Fin (n+1)) K ⧸ I') :=
    (Ideal.Quotient.mkₐ K I').comp (rename Fin.succ)
  have hg : g.IsIntegral := firstAxisProjection_integral I' hf' hfh' hfe'
  let J := RingHom.ker g
  let : Nontrivial (MvPolynomial (Fin (n+1)) K ⧸ I') := Ideal.Quotient.nontrivial_iff.mpr hI'
  have hJ : J ≠ ⊤ := RingHom.ker_ne_top g
  have hcompJ (p : MvPolynomial (Fin n) K) (hp : p ∈ J) (q : ℕ) : homogeneousComponent q p ∈ J := by
    change Ideal.Quotient.mk I' (rename Fin.succ p) = 0 at hp
    change Ideal.Quotient.mk I' (rename Fin.succ (homogeneousComponent q p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← homogeneousComponent_rename_succ]
    exact hcomp' _ (Ideal.Quotient.eq_zero_iff_mem.mp hp) _
  obtain ⟨m, F, hF, hInj, hInt⟩ := exists_linear_homogeneous_normalization n J hJ hcompJ
  let U := Ideal.kerLiftAlg g
  have hE : I = I'.map (T.symm : _ →+* _) := map_sendAxis_roundtrip I y hy₀
  let E := Ideal.quotientEquivAlg (R₁ := K) I' I T.symm hE
  let L (j : Fin m) := T.symm (rename Fin.succ (F j))
  have hUg : U.comp (Ideal.Quotient.mkₐ K J) = g := by
    apply AlgHom.ext
    intro p
    exact Ideal.kerLiftAlg_mk g p
  have hU : U.IsIntegral := (hUg.symm ▸ hg).tower_top _ _
  have hMaps : (Ideal.Quotient.mkₐ K I).comp (bind₁ L) =
      E.toAlgHom.comp (U.comp ((Ideal.Quotient.mkₐ K J).comp (bind₁ F))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, bind₁_X_right, L, Ideal.Quotient.mkₐ_eq_mk, U]
    rw [Ideal.kerLiftAlg_mk]
    change Ideal.Quotient.mk I (T.symm (rename Fin.succ (F i))) = E (Ideal.Quotient.mk I' (rename Fin.succ (F i)))
    exact (Ideal.quotientEquivAlg_mk (I := I') (J := I) T.symm hE _).symm
  refine ⟨m, L, (fun i => ⟨returnAxis_homogeneous y hy₀ (isHomogeneous_of_rename_succ (hF i)), ?_⟩), ?_, ?_⟩
  · have hv := (eval_sendAxisEquiv y hy₀ (L i)).symm
    change eval y (L i) = eval (Fin.cons 1 0) (T (T.symm (rename Fin.succ (F i)))) at hv
    rw [AlgEquiv.apply_symm_apply, MvPolynomial.eval_rename] at hv
    have hz : (Fin.cons 1 0 : Fin (n+1) → K) ∘ Fin.succ = 0 := by funext j; simp
    rw [hz, MvPolynomial.eval_zero, constantCoeff_eq] at hv
    exact hv.trans ((hF i).coeff_eq_zero (by simp))
  · rw [hMaps]
    exact E.injective.comp ((Ideal.kerLiftAlg_injective g).comp hInj)
  · rw [hMaps]
    exact (hInt.trans _ _ hU).trans _ _ (isIntegral_of_surjective _ E.surjective)

end LinearNormalization

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial RingHom

/-- An integral map of algebras is finite when its target is finitely generated
over the common base field. -/
theorem finite_of_integral_normalization {K A R : Type*} [Field K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] [Algebra.FiniteType K R] (f : A →ₐ[K] R) (hf : f.IsIntegral) : f.Finite := by
  have he : algebraMap K R = f.toRingHom.comp (algebraMap K A) := by
    apply RingHom.ext
    intro a
    exact (f.commutes a).symm
  exact hf.to_finite (he ▸ RingHom.finiteType_algebraMap.mpr inferInstance).of_comp_finiteType

/-- The normalization adapted to an outside point is module-finite. -/
theorem exists_finite_linear_homogeneous_normalization_away {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (I : Ideal (MvPolynomial (Fin (n+1)) K)) (hI : I ≠ ⊤)
    (hcomp : ∀ p ∈ I, ∀ q, homogeneousComponent q p ∈ I)
    (y : Fin (n+1) → K) (hy₀ : y 0 ≠ 0) (hsep : ∃ f ∈ I, eval y f ≠ 0) :
    ∃ (m : ℕ) (L : Fin m → MvPolynomial (Fin (n+1)) K),
      (∀ i, (L i).IsHomogeneous 1 ∧ eval y (L i) = 0) ∧
      Function.Injective ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)) ∧
      ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)).Finite := by
  obtain ⟨m, L, hL, hinj, hint⟩ := exists_linear_homogeneous_normalization_away I hI hcomp y hy₀ hsep
  exact ⟨m, L, hL, hinj, finite_of_integral_normalization _ hint⟩

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

section CoordinateAlgebra

variable {V : Type*} [Fintype V] (κ : V → Type*) [∀ v, Fintype (κ v)] (K : Type*) [Field K]

/-- The homogeneous coordinate algebra of the Segre cone as an actual subalgebra
of the polynomial ring in local coordinates. -/
noncomputable def segreAlgebra : Subalgebra K (MvPolynomial (Σ v, κ v) K) :=
  (segSubst (K := K) κ).range

/-- The image of a single Segre coordinate, of degree one in the Segre grading. -/
noncomputable def segreCoordinate (i : ∀ v, κ v) : segreAlgebra κ K :=
  (segSubst (K := K) κ).rangeRestrict (X i)

theorem segreAlgebra_adjoin_coordinates :
    Algebra.adjoin K (Set.range (segreCoordinate κ K)) = ⊤ := by
  let f := (segSubst (K := K) κ).rangeRestrict
  change Algebra.adjoin K (Set.range (f ∘ X)) = ⊤
  rw [Set.range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X]
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨u, rfl⟩ := (segSubst (K := K) κ).rangeRestrict_surjective x
  exact ⟨u, by simp, rfl⟩

theorem segreCoordinate_mem_degreeOne (i : ∀ v, κ v) :
    (segreCoordinate κ K i : MvPolynomial (Σ v, κ v) K) ∈ segDegreeSpace (K := K) κ 1 :=
  ⟨X i, isHomogeneous_X (R := K) i, rfl⟩

variable {L : Type*} [Field L] [Algebra K L] [Algebra (segreAlgebra κ K) L]
variable [IsScalarTower K (segreAlgebra κ K) L] [IsFractionRing (segreAlgebra κ K) L]

/-- The degree-one Segre coordinates generate the fraction field over the base
field. The equality holds in any chosen model of the fraction field. -/
theorem fractionSegre_adjoin_coordinates :
    IntermediateField.adjoin K (Set.range (algebraMap (segreAlgebra κ K) L ∘ segreCoordinate κ K)) = ⊤ := by
  let S := segreAlgebra κ K
  let C := IntermediateField.adjoin K (Set.range (algebraMap S L ∘ segreCoordinate κ K))
  let f := IsScalarTower.toAlgHom K S L
  have hm : Algebra.adjoin K (Set.range (segreCoordinate κ K)) ≤ C.toSubalgebra.comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  rw [segreAlgebra_adjoin_coordinates] at hm
  have hS (s : S) : algebraMap S L s ∈ C := hm (show s ∈ (⊤ : Subalgebra K S) from by simp)
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective S z
  exact C.div_mem (hS a) (hS b)

end CoordinateAlgebra

section Extension

variable {K F L ι : Type*} [Field K] [Field F] [Field L] [Finite ι]
variable [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

omit [Finite ι] in
private theorem generatingSet_adjoin_top_over_extension (g : ι → L)
    (hg : IntermediateField.adjoin K (Set.range g) = ⊤) :
    IntermediateField.adjoin F (Set.range g) = ⊤ := by
  let E := IntermediateField.adjoin F (Set.range g)
  have h : IntermediateField.adjoin K (Set.range g) ≤ E.restrictScalars K := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    exact IntermediateField.subset_adjoin F _ hx
  rw [hg] at h
  apply eq_top_iff.mpr
  intro x _
  exact h (by simp)

/-- A finite field-generating family contains a finite transcendence basis.
The chosen basis is given as a list of indices into that generating family. -/
theorem exists_transcendenceBasis_subfamily (g : ι → L)
    (hg : IntermediateField.adjoin K (Set.range g) = ⊤) :
    ∃ (m : ℕ) (pick : Fin m → ι), Function.Injective pick ∧ IsTranscendenceBasis F (g ∘ pick) := by
  classical
  let A := Algebra.adjoin F (Set.range g)
  let E := IntermediateField.adjoin F (Set.range g)
  have hE : E = ⊤ := generatingSet_adjoin_top_over_extension g hg
  have hEL : Algebra.IsAlgebraic E L := by
    rw [hE]
    have hsurj : Function.Surjective (algebraMap (⊤ : IntermediateField F L) L) := by
      intro x
      exact ⟨⟨x, by simp⟩, rfl⟩
    let : Algebra.IsIntegral (⊤ : IntermediateField F L) L := Algebra.isIntegral_of_surjective hsurj
    infer_instance
  let : Algebra.IsAlgebraic A L := Algebra.IsAlgebraic.trans A E L
  obtain ⟨T, hT, hB⟩ := exists_isTranscendenceBasis_subset (R := F) (Set.range g)
  let : Fintype T := ((Set.finite_range g).subset hT).fintype
  let m := Fintype.card T
  let e : Fin m ≃ T := (Fintype.equivFin T).symm
  choose pick hPick using fun i : Fin m => hT (e i).property
  have hgpick : g ∘ pick = Subtype.val ∘ e := funext hPick
  have hBT : IsTranscendenceBasis F (g ∘ pick) := hgpick.symm ▸ hB.comp_equiv e
  exact ⟨m, pick, fun _ _ h => hBT.1.injective (congrArg g h), hBT⟩

/-- Complete a known transcendence basis in an intermediate field by elements
of a finite generating family in the ambient field. Any independent finite
family in the ambient field gives a lower bound on the resulting basis size. -/
theorem exists_transcendence_supplement {d s : ℕ} (base : Fin d → F)
    (hbase : IsTranscendenceBasis K base) (g : ι → L)
    (hg : IntermediateField.adjoin K (Set.range g) = ⊤)
    (anchor : Fin s → L) (ha : AlgebraicIndependent K anchor) :
    ∃ (m : ℕ) (pick : Fin m → ι), Function.Injective pick ∧
      IsTranscendenceBasis F (g ∘ pick) ∧
      IsTranscendenceBasis K (Sum.elim (g ∘ pick) (algebraMap F L ∘ base)) ∧ s ≤ m + d := by
  obtain ⟨m, pick, hinj, hpick⟩ := exists_transcendenceBasis_subfamily (F := F) g hg
  have hb := hbase.sumElim_comp hpick
  have hCard := ha.lift_cardinalMk_le_trdeg.trans_eq hb.lift_cardinalMk_eq_trdeg.symm
  refine ⟨m, pick, hinj, hpick, hb, ?_⟩
  simpa only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
    ← Nat.cast_add, Nat.cast_le] using hCard

theorem exists_transcendence_supplement_with_card {d s : ℕ} (base : Fin d → F)
    (hbase : IsTranscendenceBasis K base) (g : ι → L)
    (hg : IntermediateField.adjoin K (Set.range g) = ⊤)
    (anchor : Fin s → L) (ha : IsTranscendenceBasis K anchor) :
    ∃ (m : ℕ) (pick : Fin m → ι), Function.Injective pick ∧
      IsTranscendenceBasis F (g ∘ pick) ∧
      IsTranscendenceBasis K (Sum.elim (g ∘ pick) (algebraMap F L ∘ base)) ∧ m + d = s := by
  obtain ⟨m, pick, hinj, hpick, hb, _⟩ := exists_transcendence_supplement base hbase g hg anchor ha.1
  have hCard := hb.lift_cardinalMk_eq ha
  refine ⟨m, pick, hinj, hpick, hb, ?_⟩
  simpa only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
    ← Nat.cast_add, Nat.cast_inj] using hCard

end Extension

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial
open scoped BigOperators

section Anchor

variable {V : Type*} [Fintype V] [Nonempty V] {κ : V → Type*} [∀ v, Fintype (κ v)]
variable [∀ v, DecidableEq (κ v)]

abbrev AnchorIndex (ref : ∀ v, κ v) := Option (Σ v, {j : κ v // j ≠ ref v})

noncomputable def anchorTuple (ref : ∀ v, κ v) (a : AnchorIndex ref) (v : V) : κ v := by
  classical
  exact match a with
  | none => ref v
  | some ⟨t,j⟩ => if h : t = v then h ▸ j.val else ref v

@[simp] theorem anchorTuple_none (ref : ∀ v, κ v) (v : V) : anchorTuple ref none v = ref v := rfl

private theorem anchorTuple_changed_iff (ref : ∀ v, κ v) (a : AnchorIndex ref)
    (j : Σ v, {j : κ v // j ≠ ref v}) : anchorTuple ref a j.1 = j.2.val ↔ a = some j := by
  classical
  rcases j with ⟨v,j,hj⟩
  cases a with
  | none => simp [Ne.symm hj]
  | some k =>
    rcases k with ⟨w,k,hk⟩
    by_cases h : w = v
    · subst w
      simp [anchorTuple, Subtype.ext_iff]
    · simp [anchorTuple, h, Ne.symm hj]

private noncomputable def anchorExponent (ref : ∀ v, κ v) (a : AnchorIndex ref) : (Σ v, κ v) →₀ ℕ :=
  ∑ v, Finsupp.single ⟨v,anchorTuple ref a v⟩ 1

private theorem anchorExponent_apply (ref : ∀ v, κ v) (a : AnchorIndex ref) (v : V) (i : κ v) :
    anchorExponent ref a ⟨v,i⟩ = if anchorTuple ref a v = i then 1 else 0 := by
  classical
  simp only [anchorExponent, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single v]
  · simp [Finsupp.single_apply, Sigma.mk.injEq]
  · intro w _ hw
    simp [Finsupp.single_apply, Sigma.mk.injEq, hw]
  · simp

private noncomputable def anchorPullbackExponent (ref : ∀ v, κ v) :
    (AnchorIndex ref →₀ ℕ) →ₗ[ℕ] ((Σ v, κ v) →₀ ℕ) := Finsupp.linearCombination ℕ (anchorExponent ref)

private theorem anchorPullbackExponent_apply (ref : ∀ v, κ v) (d : AnchorIndex ref →₀ ℕ) (i : Σ v, κ v) :
    anchorPullbackExponent ref d i = ∑ a, d a * anchorExponent ref a i := by
  classical
  unfold anchorPullbackExponent
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  · simp

private theorem anchorPullbackExponent_changed (ref : ∀ v, κ v) (d : AnchorIndex ref →₀ ℕ)
    (j : Σ v, {j : κ v // j ≠ ref v}) : anchorPullbackExponent ref d ⟨j.1,j.2.val⟩ = d (some j) := by
  classical
  rw [anchorPullbackExponent_apply, Finset.sum_eq_single (some j)]
  · simp [anchorExponent_apply, anchorTuple_changed_iff]
  · intro b _ hb
    simp [anchorExponent_apply, anchorTuple_changed_iff, hb]
  · simp

private theorem anchorPullbackExponent_base (ref : ∀ v, κ v) (d : AnchorIndex ref →₀ ℕ) (v : V) :
    anchorPullbackExponent ref d ⟨v,ref v⟩ = d none +
      ∑ b : (Σ t, {j : κ t // j ≠ ref t}), d (some b) * anchorExponent ref (some b) ⟨v,ref v⟩ := by
  classical
  rw [anchorPullbackExponent_apply, Fintype.sum_option]
  simp [anchorExponent_apply]

private theorem anchorPullbackExponent_injective (ref : ∀ v, κ v) :
    Function.Injective (anchorPullbackExponent ref) := by
  classical
  intro d e h
  have hchanged (j : Σ v, {j : κ v // j ≠ ref v}) : d (some j) = e (some j) := by
    have H := congrArg (fun f : (Σ v, κ v) →₀ ℕ => f ⟨j.1,j.2.val⟩) h
    simpa only [anchorPullbackExponent_changed] using H
  ext j
  cases j with
  | none =>
    let v : V := Classical.arbitrary V
    have H := congrArg (fun f : (Σ v, κ v) →₀ ℕ => f ⟨v,ref v⟩) h
    simp only [anchorPullbackExponent_base, hchanged] at H
    exact Nat.add_right_cancel H
  | some j => exact hchanged j

private theorem anchorExponent_monomial {K : Type*} [CommSemiring K] (ref : ∀ v, κ v) (a : AnchorIndex ref) :
    monomial (anchorExponent ref a) (1 : K) = ∏ v, X ⟨v,anchorTuple ref a v⟩ := by
  simp [anchorExponent, monomial_sum_one, MvPolynomial.X]

private theorem anchorPullback_monomial {K : Type*} [CommSemiring K] (ref : ∀ v, κ v)
    (d : AnchorIndex ref →₀ ℕ) (c : K) :
    bind₁ (fun a : AnchorIndex ref => ∏ v, X ⟨v,anchorTuple ref a v⟩) (monomial d c) =
      monomial (anchorPullbackExponent ref d) c := by
  classical
  rw [bind₁_monomial, anchorPullbackExponent, Finsupp.linearCombination_apply,
    monomial_finsupp_sum_index]
  congr 1
  unfold Finsupp.prod
  apply Finset.prod_congr rfl
  intro a _
  rw [← anchorExponent_monomial]
  rw [monomial_pow, one_pow]

theorem segre_anchor_algebraicIndependent {K : Type*} [Field K] (ref : ∀ v, κ v) :
    AlgebraicIndependent K (fun a : AnchorIndex ref => segSubst (K := K) κ (X (anchorTuple ref a))) := by
  classical
  rw [AlgebraicIndependent]
  intro f g h
  have H (p : MvPolynomial (AnchorIndex ref) K) :
      aeval (fun a : AnchorIndex ref => segSubst (K := K) κ (X (anchorTuple ref a))) p =
       ∑ m ∈ p.support, monomial (anchorPullbackExponent ref m) (p.coeff m) := by
    simp_rw [segSubst_X]
    change bind₁ _ p = _
    conv_lhs => rw [p.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => anchorPullback_monomial ref d _
  ext d
  have hc (p : MvPolynomial (AnchorIndex ref) K) :
      (∑ m ∈ p.support,
        monomial (anchorPullbackExponent ref m) (p.coeff m)).coeff (anchorPullbackExponent ref d) = p.coeff d := by
    simp only [coeff_sum]
    rw [Finset.sum_eq_single d]
    · simp
    · intro m _ hm
      have hne := fun h => hm (anchorPullbackExponent_injective ref h)
      rw [coeff_monomial, if_neg hne]
    · intro hd
      simp [notMem_support_iff.mp hd]
  exact (hc f).symm.trans ((congrArg (fun p => AddMonoidAlgebra.coeff p (anchorPullbackExponent ref d))
    ((H f).symm.trans (h.trans (H g)))).trans (hc g))

omit [Nonempty V] in
theorem anchorIndex_card (ref : ∀ v, κ v) :
    Fintype.card (AnchorIndex ref) = (∑ v, (Fintype.card (κ v)-1))+1 := by
  classical
  rw [Fintype.card_option, Fintype.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.card_subtype_compl]
  have H : Fintype.card {x : κ v // x = ref v} = 1 := Fintype.card_unique
  rw [H]

end Anchor

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

section AnchorGeneration

variable {V : Type*} [Fintype V] [DecidableEq V] (κ : V → Type*) [∀ v, Fintype (κ v)]
variable (K : Type*) [Field K]

theorem segreCoordinate_prod_switch (ref i : ∀ v, κ v) :
    (∏ v, segreCoordinate κ K (Function.update ref v (i v))) =
      segreCoordinate κ K i * (segreCoordinate κ K ref) ^ (Fintype.card V - 1) := by
  apply (show Function.Injective (segreAlgebra κ K).val from Subtype.val_injective)
  simp only [map_prod, map_mul, map_pow]
  change (∏ v, segSubst (K := K) κ (X (Function.update ref v (i v)))) =
    segSubst (K := K) κ (X i) * (segSubst (K := K) κ (X ref)) ^ (Fintype.card V - 1)
  simp_rw [segSubst_X]
  rw [Finset.prod_comm]
  have hterm (w : V) :
      (∏ v, X (⟨w, Function.update ref v (i v) w⟩ : Σ w, κ w) : MvPolynomial (Σ w, κ w) K) =
        X ⟨w, i w⟩ * X ⟨w, ref w⟩ ^ (Fintype.card V - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self]
    congr 1
    calc
      _ = ∏ _v ∈ Finset.univ.erase w, X (⟨w, ref w⟩ : Σ w, κ w) := by
        apply Finset.prod_congr rfl
        intro v hv
        rw [Function.update_of_ne (Finset.mem_erase.mp hv).1.symm]
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ w)]
  simp_rw [hterm, Finset.prod_mul_distrib, ← Finset.prod_pow]

variable {L : Type*} [Field L] [Algebra K L] [Algebra (segreAlgebra κ K) L]
variable [IsScalarTower K (segreAlgebra κ K) L] [IsFractionRing (segreAlgebra κ K) L]

/-- Only the anchor and one-vertex changes from it are needed to generate the
Segre fraction field. -/
theorem fractionSegre_adjoin_anchor_and_switches (ref : ∀ v, κ v) :
    let f := algebraMap (segreAlgebra κ K) L ∘ segreCoordinate κ K
    IntermediateField.adjoin K (insert (f ref) (⋃ v, Set.range (fun j : κ v => f (Function.update ref v j)))) = ⊤ := by
  dsimp only
  let f := algebraMap (segreAlgebra κ K) L ∘ segreCoordinate κ K
  let C := IntermediateField.adjoin K (insert (f ref) (⋃ v, Set.range (fun j : κ v => f (Function.update ref v j))))
  have href : f ref ∈ C := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have hswitch (v : V) (j : κ v) : f (Function.update ref v j) ∈ C :=
    IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨v, ⟨j, rfl⟩⟩))
  have href0 : f ref ≠ 0 := by
    intro h
    have h0 : segreCoordinate κ K ref = 0 := (IsFractionRing.injective (segreAlgebra κ K) L) (by simpa [f] using h)
    have h1 : (segSubst (K := K) κ (X ref)) = 0 := congrArg Subtype.val h0
    rw [segSubst_X] at h1
    exact (Finset.prod_ne_zero_iff.mpr (fun v _ => X_ne_zero _)) h1
  have hC (i : ∀ v, κ v) : f i ∈ C := by
    have hProd := congrArg (algebraMap (segreAlgebra κ K) L) (segreCoordinate_prod_switch κ K ref i)
    have hrel : (∏ v, f (Function.update ref v (i v))) = f i * (f ref) ^ (Fintype.card V - 1) := by
      simpa only [map_prod, map_mul, map_pow, f, Function.comp_apply] using hProd
    have hNum : (∏ v, f (Function.update ref v (i v))) ∈ C := C.prod_mem (fun v _ => hswitch v (i v))
    have hDen : (f ref) ^ (Fintype.card V - 1) ∈ C := pow_mem href _
    have hquot := C.div_mem hNum hDen
    rw [hrel, mul_div_cancel_right₀ _ (pow_ne_zero _ href0)] at hquot
    exact hquot
  apply eq_top_iff.mpr
  rw [← fractionSegre_adjoin_coordinates (κ := κ) (K := K) (L := L)]
  exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hC)

end AnchorGeneration

section AnchorBasis

variable {V : Type*} [Fintype V] [Nonempty V] {κ : V → Type*} [∀ v, Fintype (κ v)]
variable [∀ v, DecidableEq (κ v)] {K : Type*} [Field K]
variable {L : Type*} [Field L] [Algebra K L] [Algebra (segreAlgebra κ K) L]
variable [IsScalarTower K (segreAlgebra κ K) L] [IsFractionRing (segreAlgebra κ K) L]

/-- The reference product and its one-vertex changes give an explicit basis
of the Segre fraction field. -/
theorem isTranscendenceBasis_segre_anchor (ref : ∀ v, κ v) :
    IsTranscendenceBasis K
      (fun a : AnchorIndex ref => algebraMap (segreAlgebra κ K) L (segreCoordinate κ K (anchorTuple ref a))) := by
  classical
  let S := segreAlgebra κ K
  let f := algebraMap S L ∘ segreCoordinate κ K
  let g := f ∘ anchorTuple ref
  have hsmall : AlgebraicIndependent K (segreCoordinate κ K ∘ anchorTuple ref) := by
    apply ((segreAlgebra κ K).val.algebraicIndependent_iff Subtype.val_injective).mp
    exact segre_anchor_algebraicIndependent ref
  have hind : AlgebraicIndependent K g :=
    hsmall.map' (f := IsScalarTower.toAlgHom K S L) (IsFractionRing.injective S L)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  let A := Algebra.adjoin K (Set.range g)
  let E := IntermediateField.adjoin K (Set.range g)
  have hle : insert (f ref) (⋃ v, Set.range (fun j : κ v => f (Function.update ref v j))) ⊆ Set.range g := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨none, rfl⟩
    · obtain ⟨v, j, rfl⟩ := Set.mem_iUnion.mp hx
      by_cases hj : j = ref v
      · subst j
        refine ⟨none, congrArg f ?_⟩
        funext w
        by_cases hw : w = v
        · subst w
          simp
        · simp [Function.update_of_ne hw]
      · refine ⟨some ⟨v, ⟨j, hj⟩⟩, congrArg f ?_⟩
        funext w
        by_cases hw : w = v
        · subst w
          simp [anchorTuple]
        · simp [anchorTuple, Function.update_of_ne hw, Ne.symm hw]
  have hE : E = ⊤ := by
    apply eq_top_iff.mpr
    rw [← fractionSegre_adjoin_anchor_and_switches (K := K) (L := L) κ ref]
    exact IntermediateField.adjoin_le_iff.mpr (fun _ h => IntermediateField.subset_adjoin K _ (hle h))
  have hEL : Algebra.IsAlgebraic E L := by
    rw [hE]
    have hsurj : Function.Surjective (algebraMap (⊤ : IntermediateField K L) L) := by
      intro x
      exact ⟨⟨x, by simp⟩, rfl⟩
    let : Algebra.IsIntegral (⊤ : IntermediateField K L) L := Algebra.isIntegral_of_surjective hsurj
    infer_instance
  exact Algebra.IsAlgebraic.trans A E L

variable {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

/-- The Segre coordinate generators supply exactly as many degree-one elements as
needed to extend the normalized output field's basis to the Segre field. -/
theorem exists_segre_coordinate_transcendence_supplement {d : ℕ}
    (ref : ∀ v, κ v) (base : Fin d → F) (hbase : IsTranscendenceBasis K base) :
    ∃ (m : ℕ) (pick : Fin m → (∀ v, κ v)), Function.Injective pick ∧
      IsTranscendenceBasis F (fun i => algebraMap (segreAlgebra κ K) L (segreCoordinate κ K (pick i))) ∧
      m + d = (∑ v, (Fintype.card (κ v) - 1)) + 1 := by
  classical
  let a := fun b : AnchorIndex ref => algebraMap (segreAlgebra κ K) L (segreCoordinate κ K (anchorTuple ref b))
  let e := (Fintype.equivFin (AnchorIndex ref)).symm
  have ha : IsTranscendenceBasis K (a ∘ e) := (isTranscendenceBasis_segre_anchor (L := L) ref).comp_equiv e
  let g := algebraMap (segreAlgebra κ K) L ∘ segreCoordinate κ K
  obtain ⟨m, pick, hinj, happ, -, hcard⟩ := exists_transcendence_supplement_with_card
    base hbase g (fractionSegre_adjoin_coordinates κ K) (a ∘ e) ha
  exact ⟨m, pick, hinj, happ, hcard.trans (anchorIndex_card ref)⟩
end AnchorBasis
end TensorNetworkSegreGeometry

end

section

namespace UnrestrictedTensorNetwork.GraphData

open MvPolynomial TensorNetworkSegreGeometry
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] (G : GraphData V E)

noncomputable instance localParameterFintype (v : V) : Fintype (G.LocalParameter v) :=
  Fintype.ofFinite _

private noncomputable def segreLinearCoordinate (K : Type*) [Field K] (i : G.OutputIndex) :
    MvPolynomial (∀ v, G.LocalParameter v) K := by
  classical
  exact ∑ a : G.EdgeAssignment, X (fun v => (G.parameterIndex i a v).2)

omit [Fintype V] in
private theorem segreLinearCoordinate_isHomogeneous (K : Type*) [Field K] (i : G.OutputIndex) :
    (G.segreLinearCoordinate K i).IsHomogeneous 1 := by
  classical
  unfold segreLinearCoordinate
  exact IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_X K _

theorem contractionPullback_eq_segre (K : Type*) [Field K] :
    pullback (G.contractionCoordinate K) =
      (segSubst (K := K) (G.LocalParameter)).comp (bind₁ (G.segreLinearCoordinate K)) := by
  classical
  exact contraction_factors_segre (K := K) G.LocalParameter (fun i a v => (G.parameterIndex i a v).2)

theorem contractionPullback_mem_segreDegreeSpace {K : Type*} [Field K] {q : ℕ}
    {f : MvPolynomial G.OutputIndex K} (hf : f.IsHomogeneous q) :
    pullback (G.contractionCoordinate K) f ∈ segDegreeSpace (K := K) G.LocalParameter q := by
  rw [G.contractionPullback_eq_segre]
  unfold segDegreeSpace
  refine ⟨bind₁ (G.segreLinearCoordinate K) f, ?_, rfl⟩
  exact bind₁_isWeightedHomogeneous _ (1 : (∀ v, G.LocalParameter v) → ℕ)
    (G.segreLinearCoordinate_isHomogeneous K) hf

theorem contractionPullback_mem_segreRange {K : Type*} [Field K] (f : MvPolynomial G.OutputIndex K) :
    pullback (G.contractionCoordinate K) f ∈ (segSubst (K := K) G.LocalParameter).range := by
  rw [G.contractionPullback_eq_segre]
  exact ⟨bind₁ (G.segreLinearCoordinate K) f,rfl⟩

noncomputable def renumberedGraphKernel {K : Type*} [Field K] {n : ℕ} (e : G.OutputIndex ≃ Fin n) :
    Ideal (MvPolynomial (Fin n) K) := RingHom.ker (pullback (G.contractionCoordinate K ∘ e.symm)).toRingHom

theorem renumberedGraphKernel_isPrime {K : Type*} [Field K] {n : ℕ} (e : G.OutputIndex ≃ Fin n) :
    (G.renumberedGraphKernel (K := K) e).IsPrime := RingHom.ker_isPrime _

theorem renumbered_contraction_mem_segreDegreeSpace {K : Type*} [Field K] {n q : ℕ}
    (e : G.OutputIndex ≃ Fin n) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous q) :
    pullback (G.contractionCoordinate K ∘ e.symm) f ∈ segDegreeSpace (K := K) G.LocalParameter q := by
  have he := pullback_output_rename (G.contractionCoordinate K ∘ e.symm) e.symm f
  have H : (G.contractionCoordinate K ∘ ⇑e.symm) ∘ ⇑e = G.contractionCoordinate K := by
    funext i
    simp
  simp only [Equiv.symm_symm, H] at he
  rw [← he]
  exact G.contractionPullback_mem_segreDegreeSpace hf.rename_isHomogeneous

noncomputable def renumberedContractionInSegre {K : Type*} [Field K] {n : ℕ} (e : G.OutputIndex ≃ Fin n) :
    MvPolynomial (Fin n) K →ₐ[K] (segSubst (K := K) G.LocalParameter).range :=
  (pullback (G.contractionCoordinate K ∘ e.symm)).codRestrict _ fun f => by
    have he := pullback_output_rename (G.contractionCoordinate K ∘ e.symm) e.symm f
    have H : (G.contractionCoordinate K ∘ ⇑e.symm) ∘ ⇑e = G.contractionCoordinate K := by
      funext i
      simp
    simp only [Equiv.symm_symm, H] at he
    rw [← he]
    exact G.contractionPullback_mem_segreRange _

/-- The coordinate ring of the tensor network embeds in the coordinate ring of
the Segre cone of the local map spaces. -/
noncomputable def renumberedGraphRing_to_segre {K : Type*} [Field K] {n : ℕ} (e : G.OutputIndex ≃ Fin n) :
    MvPolynomial (Fin n) K ⧸ G.renumberedGraphKernel (K := K) e →ₐ[K]
      (segSubst (K := K) G.LocalParameter).range :=
  Ideal.Quotient.liftₐ _ (G.renumberedContractionInSegre e) fun _ h => Subtype.ext h

theorem renumberedGraphRing_to_segre_injective {K : Type*} [Field K] {n : ℕ}
    (e : G.OutputIndex ≃ Fin n) : Function.Injective (G.renumberedGraphRing_to_segre (K := K) e) := by
  let I := G.renumberedGraphKernel (K := K) e
  let φ := G.renumberedGraphRing_to_segre (K := K) e
  intro x y h
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I x
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
  have he : (pullback (G.contractionCoordinate K ∘ e.symm)) f =
      (pullback (G.contractionCoordinate K ∘ e.symm)) g := congrArg Subtype.val h
  have hz : f-g ∈ I := by
    change (pullback (G.contractionCoordinate K ∘ e.symm)) (f-g) = 0
    rw [map_sub, he, sub_self]
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

end UnrestrictedTensorNetwork.GraphData

end

section

namespace UnrestrictedTensorNetwork

open MvPolynomial

/-- Over an algebraically closed field, a domain integral over the polynomial
ring in zero variables has rank one over that polynomial ring. -/
theorem finrank_of_zero_variable_normalization {K R : Type*} [Field K] [IsAlgClosed K]
    [CommRing R] [IsDomain R] [Algebra K R]
    (j : MvPolynomial (Fin 0) K →ₐ[K] R) (hinj : Function.Injective j) (hint : j.IsIntegral) :
    letI : Algebra (MvPolynomial (Fin 0) K) R := j.toRingHom.toAlgebra
    Module.finrank (MvPolynomial (Fin 0) K) R = 1 := by
  let A := MvPolynomial (Fin 0) K
  letI : Algebra A R := j.toRingHom.toAlgebra
  haveI : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
  haveI : Algebra.IsIntegral K A := ⟨fun a => by
    rw [MvPolynomial.eq_C_of_isEmpty a, ← MvPolynomial.algebraMap_eq]
    exact isIntegral_algebraMap⟩
  haveI : Algebra.IsIntegral A R := ⟨hint⟩
  haveI : Algebra.IsIntegral K R := Algebra.IsIntegral.trans A
  apply Module.finrank_of_bijective_algebraMap
  refine ⟨hinj,fun y => ?_⟩
  obtain ⟨c,rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := R)).2 y
  exact ⟨C c, j.commutes c⟩

end UnrestrictedTensorNetwork

end

section

namespace UnrestrictedTensorNetwork.GraphData

open MvPolynomial GraphTensorNetwork TensorNetworkSegreGeometry

variable {V E K : Type*} [Fintype V] [Fintype E] [Field K] [Infinite K] [Nonempty V]
variable (G : GraphData V E)

theorem renumberedGraphKernel_homogeneous {n : ℕ} (e : G.OutputIndex ≃ Fin n) :
    ∀ f ∈ G.renumberedGraphKernel (K := K) e, ∀ q,
      homogeneousComponent q f ∈ G.renumberedGraphKernel (K := K) e := by
  intro f hf q
  let v := Classical.arbitrary V
  exact pullback_homogeneousComponent_zero_of_weighted (G.contractionCoordinate K ∘ e.symm)
    (G.vertexWeight v) (fun i => G.weightedHomogeneous_contractionCoordinate v (e.symm i)) hf q

/-- The linear normalizing coordinates can all be chosen to vanish at a point
outside the network. -/
theorem exists_normalization_for_point_outside (y : G.OutputIndex → K) (hy : y ∉ G.network K) :
    ∃ (n : ℕ) (e : G.OutputIndex ≃ Fin (n+1)) (m : ℕ)
      (L : Fin m → MvPolynomial (Fin (n+1)) K),
    y (e.symm 0) ≠ 0 ∧
    (∀ i, (L i).IsHomogeneous 1 ∧ eval (y ∘ e.symm) (L i) = 0) ∧
    Function.Injective ((Ideal.Quotient.mkₐ K (G.renumberedGraphKernel (K := K) e)).comp (bind₁ L)) ∧
    ((Ideal.Quotient.mkₐ K (G.renumberedGraphKernel (K := K) e)).comp (bind₁ L)).IsIntegral := by
  classical
  have hy0 : y ≠ fun _ => 0 := fun h => hy (h.symm ▸ G.zero_mem_network)
  obtain ⟨n,e,he⟩ := exists_finSucc_equiv_with_nonzero_at_zero hy0
  let I := G.renumberedGraphKernel (K := K) e
  let y' := y ∘ e.symm
  have hp : I.IsPrime := G.renumberedGraphKernel_isPrime e
  have hy' : y' ∉ polynomialImageClosure (G.contractionCoordinate K ∘ e.symm) := by
    intro h
    apply hy
    rw [G.network_eq_polynomialImageClosure K]
    exact (mem_polynomialImageClosure_output_equiv _ e y).mp h
  rw [mem_polynomialImageClosure_iff] at hy'
  push Not at hy'
  obtain ⟨m,L,hL,hinj,hint⟩ := exists_linear_homogeneous_normalization_away I hp.ne_top
    (G.renumberedGraphKernel_homogeneous e) y' he hy'
  exact ⟨n,e,m,L,he,hL,hinj,hint⟩

theorem network_iff_graphMinors_of_degree_separators (D : ℕ)
    (hsep : ∀ y : G.OutputIndex → K, y ∉ G.network K →
      ∃ f : MvPolynomial G.OutputIndex K, pullback (G.contractionCoordinate K) f = 0 ∧
        f.totalDegree ≤ D ∧ eval y f ≠ 0) (x : G.OutputIndex → K) :
    x ∈ G.network K ↔ ∀ rc : G.EquationIndex K D, eval x (G.graphMinor D rc) = 0 := by
  classical
  constructor
  · intro hx rc
    rw [G.network_eq_polynomialImageClosure K, mem_polynomialImageClosure_iff] at hx
    exact hx _ (G.graphMinor_graded_equation D rc).2
  · intro h
    by_contra hx
    obtain ⟨f,hf,hfD,hf0⟩ := hsep x hx
    have hx0 : x ≠ fun _ => 0 := fun he => hx (he.symm ▸ G.zero_mem_network)
    let I := RingHom.ker (pullback (G.contractionCoordinate K)).toRingHom
    let v := Classical.arbitrary V
    obtain ⟨g,hg,hgD,hg0⟩ := exists_homogeneous_separator_of_totalDegree
      (I := I) (fun p hp q => pullback_homogeneousComponent_zero_of_weighted
        _ (G.vertexWeight v) (G.weightedHomogeneous_contractionCoordinate v) hp q)
      hx0 (show f ∈ I from hf) hfD hf0
    apply hg0
    apply (vanishes_degreeKernel_iff_minorsOn (G.contractionCoordinate K) D
      (G.vertexBlockRows D) (G.coefficientRows_cover D) x).mpr
    · exact fun r c => h ⟨r,c⟩
    · exact hg
    · exact hgD

end UnrestrictedTensorNetwork.GraphData

end

section

open scoped nonZeroDivisors
noncomputable section

namespace UnrestrictedTensorNetwork

variable {K A R S : Type*} [Field K]
  [CommRing A] [IsDomain A] [Algebra K A]
  [CommRing R] [IsDomain R] [Algebra K R]
  [CommRing S] [IsDomain S] [Algebra K S]

/-- The map of fraction fields induced by an injective map of domains. -/
noncomputable abbrev fractionMap (f : A →ₐ[K] R) (hf : Function.Injective f) :
    FractionRing A →+* FractionRing R :=
  IsFractionRing.map (j := f.toRingHom) hf

@[simp]
theorem fractionMap_apply_algebraMap (f : A →ₐ[K] R) (hf : Function.Injective f) (a : A) :
    fractionMap f hf (algebraMap A (FractionRing A) a) =
      algebraMap R (FractionRing R) (f a) := by
  simp [IsFractionRing.map]

/-- Fraction-field extension respects composition of injective maps. -/
theorem fractionMap_comp (f : A →ₐ[K] R) (g : R →ₐ[K] S)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    fractionMap (g.comp f) (hg.comp hf) =
      (fractionMap g hg).comp (fractionMap f hf) := by
  apply IsFractionRing.ringHom_ext (A := A)
  intro a
  rw [RingHom.comp_apply, fractionMap_apply_algebraMap f hf a,
    fractionMap_apply_algebraMap g hg (f a), fractionMap_apply_algebraMap (g.comp f) (hg.comp hf) a]
  rfl

/-- The induced algebra structure on fraction fields. -/
noncomputable abbrev fractionAlgebra (f : A →ₐ[K] R) (hf : Function.Injective f) :
    Algebra (FractionRing A) (FractionRing R) :=
  (fractionMap f hf).toAlgebra

/-- The induced fraction map still preserves the ground field. -/
noncomputable def fractionAlgHom (f : A →ₐ[K] R) (hf : Function.Injective f) :
    FractionRing A →ₐ[K] FractionRing R where
  toRingHom := fractionMap f hf
  commutes' k := by
    change fractionMap f hf (algebraMap K (FractionRing A) k) =
      algebraMap K (FractionRing R) k
    rw [IsScalarTower.algebraMap_apply K A (FractionRing A), fractionMap_apply_algebraMap,
      f.commutes, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem fractionAlgHom_apply_algebraMap (f : A →ₐ[K] R) (hf : Function.Injective f) (a : A) :
    fractionAlgHom f hf (algebraMap A (FractionRing A) a) =
      algebraMap R (FractionRing R) (f a) :=
  fractionMap_apply_algebraMap f hf a

theorem domainAlgebra_tower_base (f : A →ₐ[K] R) :
    letI := f.toRingHom.toAlgebra
    IsScalarTower K A R := by
  letI := f.toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm

theorem domainAlgebra_tower (f : A →ₐ[K] R) (g : R →ₐ[K] S) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := (g.comp f).toRingHom.toAlgebra
    IsScalarTower A R S := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := (g.comp f).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem fractionAlgebra_tower_base (f : A →ₐ[K] R) (hf : Function.Injective f) :
    letI := fractionAlgebra f hf
    IsScalarTower K (FractionRing A) (FractionRing R) := by
  letI := fractionAlgebra f hf
  exact IsScalarTower.of_algebraMap_eq fun k => ((fractionAlgHom f hf).commutes k).symm

theorem fractionAlgebra_tower_domain (f : A →ₐ[K] R) (hf : Function.Injective f) :
    letI := f.toRingHom.toAlgebra
    letI := fractionAlgebra f hf
    IsScalarTower A (FractionRing A) (FractionRing R) := by
  letI := f.toRingHom.toAlgebra
  letI := fractionAlgebra f hf
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change algebraMap A (FractionRing R) a =
    fractionMap f hf (algebraMap A (FractionRing A) a)
  rw [fractionMap_apply_algebraMap]
  exact IsScalarTower.algebraMap_apply A R (FractionRing R) a

theorem fractionAlgebra_tower (f : A →ₐ[K] R) (g : R →ₐ[K] S)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    letI := fractionAlgebra f hf
    letI := fractionAlgebra g hg
    letI := fractionAlgebra (g.comp f) (hg.comp hf)
    IsScalarTower (FractionRing A) (FractionRing R) (FractionRing S) := by
  letI := fractionAlgebra f hf
  letI := fractionAlgebra g hg
  letI := fractionAlgebra (g.comp f) (hg.comp hf)
  apply IsScalarTower.of_algebraMap_eq'
  exact fractionMap_comp f g hf hg

theorem fractionAlgebra_tower_middle_domain (f : A →ₐ[K] R) (g : R →ₐ[K] S)
    (hg : Function.Injective g) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := (g.comp f).toRingHom.toAlgebra
    letI := fractionAlgebra g hg
    IsScalarTower A (FractionRing R) (FractionRing S) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := (g.comp f).toRingHom.toAlgebra
  letI := fractionAlgebra g hg
  have := domainAlgebra_tower f g
  have := fractionAlgebra_tower_domain g hg
  have : IsScalarTower A R (FractionRing S) := IsScalarTower.to₁₂₄ A R S (FractionRing S)
  exact IsScalarTower.to₁₃₄ A R (FractionRing R) (FractionRing S)

theorem fractionAlgebra_finrank_eq (f : A →ₐ[K] R) (hf : Function.Injective f) :
    letI := f.toRingHom.toAlgebra
    letI := fractionAlgebra f hf
    Module.finrank A R = Module.finrank (FractionRing A) (FractionRing R) := by
  letI := f.toRingHom.toAlgebra
  letI := fractionAlgebra f hf
  have := fractionAlgebra_tower_domain f hf
  exact (IsFractionRing.finrank_eq A (FractionRing A) R (FractionRing R)).symm

theorem fractionAlgebra_finite_of_finite (f : A →ₐ[K] R) (hf : Function.Injective f)
    (hfin : letI := f.toRingHom.toAlgebra; Module.Finite A R) :
    letI := fractionAlgebra f hf
    Module.Finite (FractionRing A) (FractionRing R) := by
  letI := f.toRingHom.toAlgebra
  letI := fractionAlgebra f hf
  have : Module.Finite A R := hfin
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  have := fractionAlgebra_tower_domain f hf
  exact Module.Finite.of_isLocalization A R A⁰

theorem fractionAlgebra_isAlgebraic (f : A →ₐ[K] R) (hf : Function.Injective f)
    (hfin : letI := f.toRingHom.toAlgebra; Module.Finite A R) :
    letI := fractionAlgebra f hf
    Algebra.IsAlgebraic (FractionRing A) (FractionRing R) := by
  letI := fractionAlgebra f hf
  have := fractionAlgebra_finite_of_finite f hf hfin
  infer_instance

end UnrestrictedTensorNetwork


end

end

section

open scoped BigOperators
noncomputable section

namespace UnrestrictedTensorNetwork

open MvPolynomial
variable {K σ : Type*} [Field K]

private theorem homComponent_mul_linear_power
    {f : MvPolynomial σ K} {a : ℕ} (hf : f.IsHomogeneous a)
    (q : MvPolynomial σ K) (n : ℕ) (h : a ≤ n) :
    homogeneousComponent n (f * q) =
      f * homogeneousComponent (n-a) q := by
  classical
  have hs : homogeneousComponent (n-a)
      (∑ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent i q) =
      homogeneousComponent (n-a) q := by rw [sum_homogeneousComponent]
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [Finset.mul_sum, map_sum, ← hs, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hqi : (homogeneousComponent i q).IsHomogeneous i :=
    homogeneousComponent_isHomogeneous _ _
  rw [homogeneousComponent_of_mem (hf.mul hqi), homogeneousComponent_of_mem hqi]
  have heq : (n = a + i) ↔ (n-a = i) := by omega
  by_cases he : n-a = i
  · simp [heq.mpr he]
  · simp [he, mt heq.mp he]

private theorem eval_bind₁_zero_of_forall_eval_zero {m : ℕ} (y : σ → K)
    (L : Fin m → MvPolynomial σ K) (hL : ∀ i, eval y (L i) = 0)
    (p : MvPolynomial (Fin m) K) :
    eval y (bind₁ L p) = eval (0 : Fin m → K) p := by
  change eval₂Hom (RingHom.id K) y (bind₁ L p) = eval (0 : Fin m → K) p
  rw [eval₂Hom_bind₁]
  have h : (fun i => eval₂Hom (RingHom.id K) y (L i)) = (0 : Fin m → K) :=
    funext hL
  rw [h]
  rfl

private theorem eval_homComponent_bind₁_zero_of_pos {m : ℕ} (y : σ → K)
    (L : Fin m → MvPolynomial σ K) (hL : ∀ i, (L i).IsHomogeneous 1 ∧ eval y (L i) = 0)
    (p : MvPolynomial (Fin m) K) {q : ℕ} (hq : 0 < q) :
    eval y (homogeneousComponent q (bind₁ L p)) = 0 := by
  have h : homogeneousComponent q (bind₁ L p) = bind₁ L (homogeneousComponent q p) :=
    (bind₁_homogeneousComponent L 1 (fun i => (hL i).1) q p).symm
  rw [h, eval_bind₁_zero_of_forall_eval_zero y L (fun i => (hL i).2),
    eval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [Ne.symm (Nat.ne_of_gt hq)]

/-- A monic relation in a linear form separates a point where the
normalizing forms all vanish, using its component of the monic degree. -/
theorem exists_homogeneous_separator_of_monic_relation {m : ℕ}
    (I : Ideal (MvPolynomial σ K))
    (hcomp : ∀ f ∈ I, ∀ q, homogeneousComponent q f ∈ I)
    (y : σ → K) (L : Fin m → MvPolynomial σ K)
    (hL : ∀ i, (L i).IsHomogeneous 1 ∧ eval y (L i) = 0)
    (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1) (hne : eval y ell ≠ 0)
    (P : Polynomial (MvPolynomial (Fin m) K)) (hP : P.Monic)
    (hrel : P.eval₂ (bind₁ L).toRingHom ell ∈ I) :
    ∃ g ∈ I, g.IsHomogeneous P.natDegree ∧ eval y g ≠ 0 := by
  classical
  let f := P.eval₂ (bind₁ L).toRingHom ell
  refine ⟨homogeneousComponent P.natDegree f, hcomp f hrel P.natDegree,
    homogeneousComponent_isHomogeneous _ _, ?_⟩
  dsimp only [f]
  rw [Polynomial.eval₂_eq_sum_range, map_sum, map_sum, Finset.sum_range_succ]
  have htop : eval y (homogeneousComponent P.natDegree
      (bind₁ L (P.coeff P.natDegree) * ell ^ P.natDegree)) = eval y ell ^ P.natDegree := by
    rw [hP.coeff_natDegree, map_one, one_mul]
    have hh : (ell ^ P.natDegree).IsHomogeneous P.natDegree := by simpa using hell.pow P.natDegree
    rw [homogeneousComponent_eq_self hh, map_pow]
  have hbelow : ∀ j ∈ Finset.range P.natDegree, eval y (homogeneousComponent P.natDegree
      (bind₁ L (P.coeff j) * ell ^ j)) = 0 := by
    intro j hj
    have hj' : j < P.natDegree := Finset.mem_range.mp hj
    have hh : (ell ^ j).IsHomogeneous j := by simpa using hell.pow j
    rw [mul_comm, homComponent_mul_linear_power hh _ _ hj'.le, map_mul,
      eval_homComponent_bind₁_zero_of_pos y L hL _ (by omega), mul_zero]
  change (∑ j ∈ Finset.range P.natDegree, eval y (homogeneousComponent P.natDegree
      (bind₁ L (P.coeff j) * ell ^ j))) +
      eval y (homogeneousComponent P.natDegree
        (bind₁ L (P.coeff P.natDegree) * ell ^ P.natDegree)) ≠ 0
  rw [Finset.sum_eq_zero hbelow, zero_add, htop]
  exact pow_ne_zero _ hne

theorem minpoly_natDegree_le_fractionFinrank
    {A R : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing R] [IsDomain R] [Algebra A R]
    (FA FR : Type*) [Field FA] [Field FR]
    [Algebra A FA] [IsFractionRing A FA]
    [Algebra A FR] [Algebra R FR] [Algebra FA FR]
    [IsScalarTower A FA FR] [IsScalarTower A R FR]
    [Module.Finite FA FR] {x : R} (hx : IsIntegral A x) :
    (minpoly A x).natDegree ≤ Module.finrank FA FR := by
  have heq := minpoly.isIntegrallyClosed_eq_field_fractions FA FR hx
  rw [← (minpoly.monic hx).natDegree_map (algebraMap A FA), ← heq]
  exact minpoly.natDegree_le _

end UnrestrictedTensorNetwork


end

end

section

open scoped BigOperators nonZeroDivisors
noncomputable section

namespace UnrestrictedTensorNetwork

open MvPolynomial

section DomainExtension

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem minpoly_degree_le_finite_integral_domain_extension
    {A R : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing R] [IsDomain R] [Algebra A R]
    [Algebra.IsIntegral A R] [Module.Finite A R]
    (hinj : Function.Injective (algebraMap A R)) (x : R) :
    (minpoly A x).natDegree ≤ Module.finrank A R := by
  letI : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).2 hinj
  haveI : FaithfulSMul A (FractionRing R) := inferInstance
  haveI : Module.Finite (FractionRing A) (FractionRing R) :=
    Module.Finite.of_isLocalization A R A⁰
  have h := minpoly_natDegree_le_fractionFinrank (FractionRing A) (FractionRing R)
    (Algebra.IsIntegral.isIntegral (R := A) x)
  rw [IsFractionRing.finrank_eq A (FractionRing A) R (FractionRing R)] at h
  exact h

end DomainExtension

/-- A finite integral linear normalization whose forms vanish at a point
supplies a homogeneous separator bounded by its fraction-field degree. -/
theorem exists_homogeneous_separator_of_integral_normalization
    {K σ : Type*} [Field K] [Finite σ] {m : ℕ}
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    (hcomp : ∀ f ∈ I, ∀ q, homogeneousComponent q f ∈ I)
    (y : σ → K) (L : Fin m → MvPolynomial σ K)
    (hL : ∀ i, (L i).IsHomogeneous 1 ∧ eval y (L i) = 0)
    (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1) (hne : eval y ell ≠ 0)
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)))
    (hint : ((Ideal.Quotient.mkₐ K I).comp (bind₁ L)).IsIntegral) :
    let j := (Ideal.Quotient.mkₐ K I).comp (bind₁ L)
    letI := j.toRingHom.toAlgebra
    ∃ d ≤ Module.finrank (MvPolynomial (Fin m) K) (MvPolynomial σ K ⧸ I),
      ∃ g ∈ I, g.IsHomogeneous d ∧ eval y g ≠ 0 := by
  classical
  let A := MvPolynomial (Fin m) K
  let R := MvPolynomial σ K ⧸ I
  let j := (Ideal.Quotient.mkₐ K I).comp (bind₁ L)
  letI : Algebra A R := j.toRingHom.toAlgebra
  letI : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq (fun a => (j.commutes a).symm)
  letI : Algebra.FiniteType A R := Algebra.FiniteType.of_restrictScalars_finiteType K A R
  letI : Algebra.IsIntegral A R := ⟨hint⟩
  letI : Module.Finite A R := Algebra.IsIntegral.finite
  let x : R := (Ideal.Quotient.mkₐ K I) ell
  let P := minpoly A x
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hrel : P.eval₂ (bind₁ L).toRingHom ell ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ K I) (P.eval₂ (bind₁ L).toRingHom ell) = 0
    rw [Polynomial.eval₂_eq_sum_range, map_sum]
    simp_rw [map_mul, map_pow]
    change (∑ i ∈ Finset.range (P.natDegree + 1), algebraMap A R (P.coeff i) * x ^ i) = 0
    rw [← Polynomial.eval₂_eq_sum_range, ← Polynomial.aeval_def]
    exact minpoly.aeval A x
  refine ⟨P.natDegree, minpoly_degree_le_finite_integral_domain_extension hinj x, ?_⟩
  exact exists_homogeneous_separator_of_monic_relation I hcomp y L hL ell hell hne P hP hrel

end UnrestrictedTensorNetwork


end

end

section

namespace TensorNetworkSegreGeometry

section ScalarProducts

variable {K F M I J : Type*} [Field K] [Field F] [Algebra K F]
  [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower K F M]
  [Fintype I] [Fintype J]

/-- Scalar products of independent families remain independent after restricting
scalars, in a finite tower. -/
theorem linearIndependent_smulPair {v : I → M} {w : J → F}
    (hv : LinearIndependent F v) (hw : LinearIndependent K w) :
    LinearIndependent K (fun ij : I × J => w ij.2 • v ij.1) := by
  rw [Fintype.linearIndependent_iff] at hv hw ⊢
  intro c hs ij
  have hsum : (∑ i, (∑ j, c (i,j) • w j) • v i) = 0 := by
    rw [Fintype.sum_prod_type] at hs
    simpa only [Finset.sum_smul,smul_assoc] using hs
  exact hw (fun j => c (ij.1,j)) (hv _ hsum ij.1) ij.2

end ScalarProducts

section Monomials

variable {K F σ I : Type*} [Field K] [Field F] [Algebra K F]

/-- Evaluate any distinct monomials at algebraically independent elements. -/
theorem linearIndependent_evaluatedMonomials (x : σ → F) (hx : AlgebraicIndependent K x)
    (m : I → (σ →₀ ℕ)) (hinj : Function.Injective m) :
    LinearIndependent K (fun i => MvPolynomial.aeval x (MvPolynomial.monomial (m i) (1 : K))) := by
  have hi := ((MvPolynomial.basisMonomials σ K).linearIndependent.comp m hinj).map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hx)
  simpa only [Function.comp_def, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply] using hi

end Monomials

section Tower

variable {K E F L A B I J W : Type*} [Field K] [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
  [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  [Fintype I] [Fintype J] [Fintype W]

/-- Independent degree slices are built by multiplying a finite family in the
intermediate field by monomials from two algebraically independent families. -/
theorem linearIndependent_twoLevelMonomialProducts
    (t : A → E) (ht : AlgebraicIndependent K t) (z : B → L) (hz : AlgebraicIndependent F z)
    (v : I → F) (hv : LinearIndependent E v) (m : J → A →₀ ℕ) (n : W → B →₀ ℕ)
    (hm : Function.Injective m) (hn : Function.Injective n) :
    LinearIndependent K (fun w : W × (I × J) =>
      (MvPolynomial.aeval t (MvPolynomial.monomial (m w.2.2) (1 : K)) • v w.2.1) •
        MvPolynomial.aeval z (MvPolynomial.monomial (n w.1) (1 : F))) := by
  have h₁ := linearIndependent_smulPair (K := K) (F := E) (M := F) hv
    (linearIndependent_evaluatedMonomials t ht m hm)
  exact linearIndependent_smulPair (K := K) (F := F) (M := L)
    (linearIndependent_evaluatedMonomials z hz n hn) h₁

end Tower

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open Polynomial Filter

/-- Eventual comparison at natural arguments compares the top possible coefficients. -/
theorem topCoeff_le_of_nat_eval_le (P Q : Polynomial ℚ) (r start : ℕ)
    (hP : P.natDegree ≤ r) (hQ : Q.natDegree ≤ r)
    (h : ∀ n : ℕ, start ≤ n → P.eval (n : ℚ) ≤ Q.eval (n : ℚ)) :
    P.coeff r ≤ Q.coeff r := by
  by_contra! hn
  let T := P-Q
  have hp : 0 < T.coeff r := by simpa [T, sub_pos] using hn
  have hd : T.natDegree = r :=
    le_antisymm ((natDegree_sub_le P Q).trans (max_le hP hQ)) (le_natDegree_of_ne_zero hp.ne')
  have hlead : 0 < T.leadingCoeff := by simpa only [leadingCoeff, hd] using hp
  by_cases h0 : r = 0
  · have hTc : T = C (T.coeff 0) := eq_C_of_natDegree_eq_zero (hd.trans h0)
    have hv : 0 < T.eval (start : ℚ) := by rw [hTc,eval_C,← h0]; exact hp
    have hh := h start le_rfl
    simp only [T,eval_sub,sub_pos] at hv
    exact (not_lt_of_ge hh) hv
  · have hpdeg : 0 < T.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have ht := T.tendsto_atTop_of_leadingCoeff_nonneg hpdeg hlead.le
    obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop 0)
    obtain ⟨q,hq⟩ := exists_nat_ge a
    let m := max q start
    have ham : a ≤ (m : ℚ) := hq.trans (by exact_mod_cast (le_max_left q start))
    have hv := ha (m : ℚ) ham
    have hh := h m (le_max_right q start)
    simp only [T,eval_sub,sub_pos] at hv
    exact (not_lt_of_ge hh) hv

/-- A lower bound by m copies of a shifted polynomial-ring Hilbert function
bounds m by the usual factorial-scaled leading coefficient of H. -/
theorem card_le_scaled_leadingCoeff_of_hilbert_lower (H : Polynomial ℚ)
    (r shift m : ℕ) (hH : H.natDegree = r)
    (hlower : ∀ n : ℕ, shift ≤ n →
      (m : ℚ) * ((n-shift+r).choose r : ℚ) ≤ H.eval (n : ℚ)) :
    (m : ℚ) ≤ (r.factorial : ℚ) * H.leadingCoeff := by
  let P := C (m : ℚ) * preHilbertPoly ℚ r shift
  have hP : P.natDegree ≤ r := (natDegree_C_mul_le _ _).trans_eq (natDegree_preHilbertPoly ℚ r shift)
  have hcomp := topCoeff_le_of_nat_eval_le P H r shift hP hH.le (by
    intro n hn
    simpa only [P,eval_mul,eval_C,preHilbertPoly_eq_choose_sub_add ℚ r hn] using hlower n hn)
  have hpc : P.coeff r = (m : ℚ) * ((r.factorial : ℚ)⁻¹) := by
    change (C (m : ℚ) * preHilbertPoly ℚ r shift).coeff r = _
    rw [coeff_C_mul, ← leadingCoeff_preHilbertPoly ℚ r shift, leadingCoeff,
      natDegree_preHilbertPoly]
  have hqc : H.coeff r = H.leadingCoeff := by rw [leadingCoeff,hH]
  rw [hpc,hqc] at hcomp
  have hdiv : (m : ℚ) / (r.factorial : ℚ) ≤ H.leadingCoeff := by
    simpa only [div_eq_mul_inv] using hcomp
  have hmul := (div_le_iff₀ (by positivity : 0 < (r.factorial : ℚ))).mp hdiv
  simpa only [mul_comm H.leadingCoeff] using hmul

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial

private abbrev GrowthDegreeExp (α : Type*) (q : ℕ) := {m : α →₀ ℕ // m.degree = q}
private abbrev GrowthBoundedExp (α : Type*) (q : ℕ) := {m : α →₀ ℕ // m.degree ≤ q}

private noncomputable instance growthDegreeExpFintype (α : Type*) [Fintype α] (q : ℕ) :
    Fintype (GrowthDegreeExp α q) := by
  classical
  exact Fintype.ofEquiv ↥((Finset.univ : Finset α).finsuppAntidiag q)
    (Equiv.subtypeEquivRight (fun m => by simp [Finsupp.degree_eq_sum]))

private noncomputable instance growthBoundedExpFintype (α : Type*) [Fintype α] (q : ℕ) :
    Fintype (GrowthBoundedExp α q) := (Finsupp.finite_of_degree_le (σ := α) q).fintype

private theorem card_growthDegreeExp (α : Type*) [Fintype α] (r q : ℕ)
    (h : Fintype.card α = r+1) : Fintype.card (GrowthDegreeExp α q) = (q+r).choose r := by
  classical
  let s : Finset α := Finset.univ
  let e : GrowthDegreeExp α q ≃ ↥(s.finsuppAntidiag q) :=
    Equiv.subtypeEquivRight (fun m => by simp [s, Finsupp.degree_eq_sum])
  calc
    _ = (s.finsuppAntidiag q).card := (Fintype.card_congr e).trans (Fintype.card_coe _)
    _ = _ := by
      rw [Finset.card_finsuppAntidiag_nat_eq_choose]
      simp only [s, Finset.card_univ, h]
      rw [show r+1+q-1 = q+r by omega,Nat.choose_symm_add]

private theorem splitExp_degree {A B : Type*} [Fintype A] [Fintype B] (m : A ⊕ B →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp m).1.degree +
      (Finsupp.sumFinsuppEquivProdFinsupp m).2.degree = m.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]

private noncomputable def splitBoundedExp {A B : Type*} [Fintype A] [Fintype B] (q : ℕ)
    (m : GrowthDegreeExp (A ⊕ B) q) : GrowthBoundedExp A q × GrowthBoundedExp B q :=
  let p := Finsupp.sumFinsuppEquivProdFinsupp m.1
  ⟨⟨p.1, (Nat.le_add_right _ _).trans_eq ((splitExp_degree m.1).trans m.2)⟩,
    ⟨p.2, (Nat.le_add_left _ _).trans_eq ((splitExp_degree m.1).trans m.2)⟩⟩

private theorem splitBoundedExp_injective {A B : Type*} [Fintype A] [Fintype B] (q : ℕ) :
    Function.Injective (splitBoundedExp (A := A) (B := B) q) := by
  intro m n h
  apply Subtype.ext
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  exact Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x => x.2.val) h)

private theorem evalMonomial_as_fullProduct {K L S : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype S] (g : S → L) (m : S →₀ ℕ) :
    aeval g (monomial m (1 : K)) = ∏ i, g i ^ m i := by
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod_fintype]
  simp

section Graded

variable {K E F L A B I : Type*} [Field K] [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
  [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  [Fintype A] [Fintype B] [Fintype I]

private def towerDegreeOne (t : A → E) (z : B → L) : A ⊕ B → L :=
  Sum.elim (fun i => algebraMap F L (algebraMap E F (t i))) z

private theorem independent_tower_degree_products
    (t : A → E) (ht : AlgebraicIndependent K t) (z : B → L) (hz : AlgebraicIndependent F z)
    (v : I → F) (hv : LinearIndependent E v) (q : ℕ) :
    LinearIndependent K (fun im : I × GrowthDegreeExp (A ⊕ B) q =>
      algebraMap F L (v im.1) * ∏ i, towerDegreeOne (F := F) t z i ^ im.2.1 i) := by
  classical
  let emb (im : I × GrowthDegreeExp (A ⊕ B) q) : GrowthBoundedExp B q × (I × GrowthBoundedExp A q) :=
    ((splitBoundedExp q im.2).2,(im.1,(splitBoundedExp q im.2).1))
  have hemb : Function.Injective emb := by
    intro a b hh
    have hfirst : a.1 = b.1 := congrArg (fun c => c.2.1) hh
    have hsecond : splitBoundedExp q a.2 = splitBoundedExp q b.2 :=
      Prod.ext (congrArg (fun c => c.2.2) hh) (congrArg Prod.fst hh)
    exact Prod.ext hfirst (splitBoundedExp_injective q hsecond)
  have h := (linearIndependent_twoLevelMonomialProducts t ht z hz v hv
    (fun m : GrowthBoundedExp A q => m.val) (fun n : GrowthBoundedExp B q => n.val)
    Subtype.val_injective Subtype.val_injective).comp emb hemb
  have heq : (fun im : I × GrowthDegreeExp (A ⊕ B) q =>
      algebraMap F L (v im.1) * ∏ i, towerDegreeOne (F := F) t z i ^ im.2.1 i) =
    (fun w : GrowthBoundedExp B q × (I × GrowthBoundedExp A q) =>
      (aeval t (monomial w.2.2.val (1 : K)) • v w.2.1) • aeval z (monomial w.1.val (1 : F))) ∘ emb := by
    funext im
    simp only [Function.comp_apply,emb,splitBoundedExp,evalMonomial_as_fullProduct,Algebra.smul_def,
      map_mul,map_prod,map_pow,Fintype.prod_sum_type,towerDegreeOne,Sum.elim_inl,Sum.elim_inr,
      Finsupp.fst_sumFinsuppEquivProdFinsupp,Finsupp.snd_sumFinsuppEquivProdFinsupp]
    ring
  rw [heq]
  exact h

/-- A finite family independent over the normalizing fraction field produces a
uniform shifted lower bound on the ambient Hilbert function. -/
theorem hilbert_lower_of_independent_tower_products
    (t : A → E) (ht : AlgebraicIndependent K t) (z : B → L) (hz : AlgebraicIndependent F z)
    (v : I → F) (hv : LinearIndependent E v)
    (H : ℕ → Submodule K L) (hfin : ∀ q, Module.Finite K (H q))
    (r shift : ℕ) (hcount : Fintype.card (A ⊕ B) = r+1)
    (hOne : (1 : L) ∈ H 0)
    (hMul : ∀ {a b : ℕ} {x y : L}, x ∈ H a → y ∈ H b → x*y ∈ H (a+b))
    (htdeg : ∀ i, algebraMap F L (algebraMap E F (t i)) ∈ H 1)
    (hzdeg : ∀ i, z i ∈ H 1)
    (hvdeg : ∀ i, algebraMap F L (v i) ∈ H shift)
    (q : ℕ) (hq : shift ≤ q) :
    Fintype.card I * (q-shift+r).choose r ≤ Module.finrank K (H q) := by
  classical
  let : Module.Finite K (H q) := hfin q
  let g := towerDegreeOne (F := F) t z
  have hg (i : A ⊕ B) : g i ∈ H 1 := by
    cases i with
    | inl i => exact htdeg i
    | inr i => exact hzdeg i
  have hpowers (i : A ⊕ B) (m : ℕ) : g i ^ m ∈ H m := by
    induction m with
    | zero => simpa using hOne
    | succ m ih => rw [pow_succ]; exact hMul ih (hg i)
  have hprod (m : A ⊕ B →₀ ℕ) (s : Finset (A ⊕ B)) :
      (∏ i ∈ s, g i ^ m i) ∈ H (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simpa using hOne
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hMul (hpowers i (m i)) ih
  let w (im : I × GrowthDegreeExp (A ⊕ B) (q-shift)) : L :=
    algebraMap F L (v im.1) * ∏ i, g i ^ im.2.1 i
  have hw (im : I × GrowthDegreeExp (A ⊕ B) (q-shift)) : w im ∈ H q := by
    have hp := hprod im.2.1 Finset.univ
    rw [← Finsupp.degree_eq_sum, im.2.2] at hp
    have hh := hMul (hvdeg im.1) hp
    rwa [Nat.add_sub_of_le hq] at hh
  let U := fun i => (⟨w i,hw i⟩ : H q)
  have h := independent_tower_degree_products t ht z hz v hv (q-shift)
  have hU : LinearIndependent K U := LinearIndependent.of_comp (H q).subtype h
  have hcard := hU.fintype_card_le_finrank
  rw [Fintype.card_prod,card_growthDegreeExp _ r _ hcount] at hcard
  exact hcard

end Graded

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

variable {K E F L I : Type*} [Field K] [Field E] [Field F] [Field L]
  [Algebra E F] [Algebra F L] [Algebra K L]

omit [Field L] [Algebra F L] [Algebra K L] in
/-- Algebra generators of a domain generate its fraction field over any larger
base field extending the given scalar action. -/
theorem intermediateField_adjoin_fractionRing_eq_top {R : Type*} [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra R F] [IsFractionRing R F]
    [Algebra K E] [Algebra K F] [IsScalarTower K E F] [IsScalarTower K R F]
    (g : I → R) (hg : Algebra.adjoin K (Set.range g) = ⊤) :
    IntermediateField.adjoin E (Set.range (fun i => algebraMap R F (g i))) = ⊤ := by
  let J := IntermediateField.adjoin E (Set.range (fun i => algebraMap R F (g i)))
  let T : Subalgebra K R := (J.toSubalgebra.restrictScalars K).comap (IsScalarTower.toAlgHom K R F)
  have hle : Algebra.adjoin K (Set.range g) ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change algebraMap R F (g i) ∈ J
    exact IntermediateField.subset_adjoin E _ ⟨i,rfl⟩
  rw [hg] at hle
  have hmem (a : R) : algebraMap R F a ∈ J := hle (show a ∈ (⊤ : Subalgebra K R) by simp)
  apply top_unique
  intro x _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  exact J.div_mem (hmem a) (hmem b)

/-- An algebraic extension generated by homogeneous elements has a basis of
homogeneous elements, and multiplication by a degree-one scalar puts the
whole basis in a common grade. -/
theorem exists_independent_common_grade_of_generates [Module.Finite E F]
    (g : I → F) (hgen : IntermediateField.adjoin E (Set.range g) = ⊤)
    (H : ℕ → Submodule K L)
    (hOne : (1 : L) ∈ H 0)
    (hMul : ∀ {a b : ℕ} {x y : L}, x ∈ H a → y ∈ H b → x*y ∈ H (a+b))
    (hg : ∀ i, ∃ n, algebraMap F L (g i) ∈ H n)
    (p : E) (hp : p ≠ 0) (hpd : algebraMap F L (algebraMap E F p) ∈ H 1) :
    ∃ (shift : ℕ) (w : Fin (Module.finrank E F) → F), LinearIndependent E w ∧
      ∀ i, algebraMap F L (w i) ∈ H shift := by
  classical
  let U : Submonoid F :=
    { carrier := {x | ∃ n, algebraMap F L x ∈ H n}
      one_mem' := ⟨0,by simpa using hOne⟩
      mul_mem' := by
        rintro x y ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a+b,by simpa only [map_mul] using hMul ha hb⟩ }
  have hU : Set.range g ⊆ U := by rintro _ ⟨i,rfl⟩; exact hg i
  have hAlg := (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
    (S := Set.range g) (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)).mp hgen
  have hCl : Submodule.span E (Submonoid.closure (Set.range g) : Set F) = ⊤ := by
    rw [← Algebra.adjoin_eq_span,hAlg]
    rfl
  have hspan : Submodule.span E (U : Set F) = ⊤ :=
    (eq_top_iff.mpr (hCl ▸ Submodule.span_mono (Submonoid.closure_le.mpr hU)))
  obtain ⟨T,hT,hspanT,hli⟩ := exists_linearIndependent E (U : Set F)
  let : Finite T := hli.finite
  let : Fintype T := Fintype.ofFinite T
  have hC : Fintype.card T = Module.finrank E F := by
    have hc := finrank_span_eq_card hli
    rw [show Set.range (Subtype.val : T → F) = T by simp, hspanT, hspan, finrank_top] at hc
    exact hc.symm
  let e := Fintype.equivFinOfCardEq hC
  let v : Fin (Module.finrank E F) → F := fun i => (e.symm i).val
  have hv : LinearIndependent E v := hli.comp _ e.symm.injective
  have hm (i : Fin (Module.finrank E F)) : ∃ n, algebraMap F L (v i) ∈ H n := hT (e.symm i).property
  choose degree hdegree using hm
  let shift := Finset.univ.sup degree
  let pw (i : Fin (Module.finrank E F)) : Eˣ := Units.mk0 (p^(shift-degree i)) (pow_ne_zero _ hp)
  let w : Fin (Module.finrank E F) → F := fun i => pw i • v i
  refine ⟨shift,w,hv.units_smul pw,fun i => ?_⟩
  have hpow (n : ℕ) : algebraMap F L (algebraMap E F (p^n)) ∈ H n := by
    induction n with
    | zero => simpa using hOne
    | succ n ih =>
      simpa only [pow_succ,map_mul] using hMul ih hpd
  have hle : degree i ≤ shift := Finset.le_sup (Finset.mem_univ i)
  have h := hMul (hpow (shift-degree i)) (hdegree i)
  rw [Nat.sub_add_cancel hle] at h
  simpa only [w,pw,Units.smul_def,Units.val_mk0,Algebra.smul_def,map_mul] using h

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial

variable {K R L σ : Type*} [Field K] [CommRing R] [CommRing L] [Algebra K R] [Algebra K L]

/-- The image of one homogeneous degree under a polynomial-ring homomorphism. -/
noncomputable def imageGrade (φ : MvPolynomial σ K →ₐ[K] L) (q : ℕ) : Submodule K L :=
  (homogeneousSubmodule σ K q).map φ.toLinearMap

theorem one_mem_imageGrade_zero (φ : MvPolynomial σ K →ₐ[K] L) : (1 : L) ∈ imageGrade φ 0 :=
  ⟨1,isHomogeneous_one σ K,map_one φ⟩

theorem generator_mem_imageGrade_one (φ : MvPolynomial σ K →ₐ[K] L) (i : σ) :
    φ (X i) ∈ imageGrade φ 1 := ⟨X i,isHomogeneous_X K i,rfl⟩

theorem mul_mem_imageGrade (φ : MvPolynomial σ K →ₐ[K] L) {q r : ℕ} {x y : L}
    (hx : x ∈ imageGrade φ q) (hy : y ∈ imageGrade φ r) : x*y ∈ imageGrade φ (q+r) := by
  rcases hx with ⟨a,ha,rfl⟩
  rcases hy with ⟨b,hb,rfl⟩
  exact ⟨a*b, IsHomogeneous.mul ha hb, map_mul φ _ _⟩

theorem finite_imageGrade [Finite σ] (φ : MvPolynomial σ K →ₐ[K] L) (q : ℕ) :
    Module.Finite K (imageGrade φ q) := by
  exact (Submodule.fg_iff_finiteDimensional _).mp ((homogeneousSubmodule_fg σ K q).map _)

/-- Passing to a larger algebra by an injective homomorphism preserves the
Hilbert function of an image of a polynomial ring. -/
theorem finrank_imageGrade_comp (ψ : R →ₐ[K] L) (hψ : Function.Injective ψ)
    (φ : MvPolynomial σ K →ₐ[K] R) (q : ℕ) :
    Module.finrank K (imageGrade (ψ.comp φ) q) = Module.finrank K (imageGrade φ q) := by
  let U := imageGrade φ q
  let f := ψ.toLinearMap.comp U.subtype
  have hfin := LinearMap.finrank_range_of_inj (f := f) (hψ.comp Subtype.val_injective)
  rw [show LinearMap.range f = U.map ψ.toLinearMap by rw [LinearMap.range_comp,Submodule.range_subtype]] at hfin
  have hmap : imageGrade (ψ.comp φ) q = U.map ψ.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨φ y,⟨y,hy,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,rfl⟩
  rw [hmap]
  exact hfin

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

variable {K E F L A B I : Type*} [Field K] [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
  [Algebra F L] [Algebra K L] [IsScalarTower K F L] [Module.Finite E F]
  [Fintype A] [Fintype B]

/-- The fraction field degree over the normalizing field is bounded by the
factorial-scaled leading coefficient of the surrounding graded algebra. -/
theorem finrank_le_scaled_leadingCoeff_of_graded_tower
    (t : A → E) (ht : AlgebraicIndependent K t) (z : B → L) (hz : AlgebraicIndependent F z)
    (g : I → F) (hgen : IntermediateField.adjoin E (Set.range g) = ⊤)
    (H : ℕ → Submodule K L) (hfin : ∀ q, Module.Finite K (H q))
    (r : ℕ) (hcount : Fintype.card (A ⊕ B) = r+1)
    (hOne : (1 : L) ∈ H 0)
    (hMul : ∀ {a b : ℕ} {x y : L}, x ∈ H a → y ∈ H b → x*y ∈ H (a+b))
    (htdeg : ∀ i, algebraMap F L (algebraMap E F (t i)) ∈ H 1)
    (hzdeg : ∀ i, z i ∈ H 1) (hg : ∀ i, ∃ n, algebraMap F L (g i) ∈ H n)
    (p : E) (hp : p ≠ 0) (hpd : algebraMap F L (algebraMap E F p) ∈ H 1)
    (P : Polynomial ℚ) (hP : P.natDegree = r)
    (hPoly : ∀ q : ℕ, P.eval (q : ℚ) = (Module.finrank K (H q) : ℚ)) :
    (Module.finrank E F : ℚ) ≤ (r.factorial : ℚ) * P.leadingCoeff := by
  obtain ⟨shift,w,hw,hdeg⟩ := exists_independent_common_grade_of_generates g hgen H hOne hMul hg p hp hpd
  apply card_le_scaled_leadingCoeff_of_hilbert_lower P r shift _ hP
  intro q hq
  have hlo := hilbert_lower_of_independent_tower_products t ht z hz w hw H hfin r shift hcount
    hOne hMul htdeg hzdeg hdeg q hq
  rw [Fintype.card_fin] at hlo
  rw [hPoly]
  exact_mod_cast hlo

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial

section Transport

variable {V : Type*} (κ : V → Type*) [Fintype V] [∀ v, Fintype (κ v)]
  {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Transport the Segre grading to a field containing the homogeneous coordinate algebra. -/
noncomputable def segreImageGrade (ψ : (segSubst (K := K) κ).range →ₐ[K] L) (q : ℕ) : Submodule K L :=
  imageGrade (ψ.comp (segSubst (K := K) κ).rangeRestrict) q

theorem segreImageGrade_finrank (ψ : (segSubst (K := K) κ).range →ₐ[K] L)
    (hψ : Function.Injective ψ) (q : ℕ) :
    Module.finrank K (segreImageGrade κ ψ q) = Module.finrank K (segDegreeSpace (K := K) κ q) := by
  have h₁ := finrank_imageGrade_comp ψ hψ (segSubst (K := K) κ).rangeRestrict q
  have h₂ := finrank_imageGrade_comp ((segSubst (K := K) κ).range.val) Subtype.val_injective
    (segSubst (K := K) κ).rangeRestrict q
  exact h₁.trans h₂.symm

theorem segreImageGrade_mem_coordinate (ψ : (segSubst (K := K) κ).range →ₐ[K] L) (i : (v : V) → κ v) :
    ψ ((segSubst (K := K) κ).rangeRestrict (X i)) ∈ segreImageGrade κ ψ 1 :=
  generator_mem_imageGrade_one (ψ.comp (segSubst (K := K) κ).rangeRestrict) i

end Transport

section Bound

variable {V : Type*} (κ : V → Type*) [Fintype V] [∀ v, Fintype (κ v)] [∀ v, Nonempty (κ v)]
  {K E F L A B I : Type*} [Field K] [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
  [Algebra F L] [Algebra K L] [IsScalarTower K F L] [Module.Finite E F]
  [Fintype A] [Fintype B]

/-- A finite normalizing field extension within the Segre algebra has degree at
most the multinomial degree of that Segre variety. -/
theorem finrank_le_segreCutoff_of_graded_tower
    (ψ : (segSubst (K := K) κ).range →ₐ[K] L) (hψ : Function.Injective ψ)
    (t : A → E) (ht : AlgebraicIndependent K t) (z : B → L) (hz : AlgebraicIndependent F z)
    (g : I → F) (hgen : IntermediateField.adjoin E (Set.range g) = ⊤)
    (hcount : Fintype.card (A ⊕ B) = (∑ v, (Fintype.card (κ v)-1))+1)
    (htdeg : ∀ i, algebraMap F L (algebraMap E F (t i)) ∈ segreImageGrade κ ψ 1)
    (hzdeg : ∀ i, z i ∈ segreImageGrade κ ψ 1)
    (hg : ∀ i, ∃ n, algebraMap F L (g i) ∈ segreImageGrade κ ψ n)
    (p : E) (hp : p ≠ 0) (hpd : algebraMap F L (algebraMap E F p) ∈ segreImageGrade κ ψ 1) :
    Module.finrank E F ≤ segreCutoff (fun v => Fintype.card (κ v)) := by
  let φ := ψ.comp (segSubst (K := K) κ).rangeRestrict
  let H := segreImageGrade κ ψ
  let r := ∑ v, (Fintype.card (κ v)-1)
  let P := segHilbertPolynomial (fun v => Fintype.card (κ v))
  have hPoly (q : ℕ) : P.eval (q : ℚ) = (Module.finrank K (H q) : ℚ) := by
    change (segHilbertPolynomial (fun v => Fintype.card (κ v))).eval (q : ℚ) =
      (Module.finrank K (segreImageGrade κ ψ q) : ℚ)
    rw [segHilbertPolynomial_evaluates_finrank (K := K) κ, segreImageGrade_finrank κ ψ hψ]
  have hfin := finrank_le_scaled_leadingCoeff_of_graded_tower t ht z hz g hgen H (finite_imageGrade φ)
    r hcount (one_mem_imageGrade_zero φ) (mul_mem_imageGrade φ) htdeg hzdeg hg p hp hpd P
    (segHilbertPolynomial_natDegree _) hPoly
  have hCut : (r.factorial : ℚ) * P.leadingCoeff = (segreCutoff (fun v => Fintype.card (κ v)) : ℚ) :=
    segHilbertPolynomial_scaledLeadingCoeff _
  rw [hCut] at hfin
  exact_mod_cast hfin

end Bound

end TensorNetworkSegreGeometry

end

section

namespace TensorNetworkSegreGeometry

open MvPolynomial

section FractionPolynomial

variable {σ K E F R : Type*} [Field K] [Field E] [Field F]
variable [CommRing R] [IsDomain R] [Algebra K R] [Algebra R F]
variable [IsFractionRing R F] [Algebra K E] [Algebra K F] [Algebra E F]
variable [IsScalarTower K E F] [IsScalarTower K R F]

/-- The images of the coordinate variables generate any algebra quotient of a
polynomial ring. -/
theorem algebraAdjoin_range_surjective_polynomial_X (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : Function.Surjective π) :
    Algebra.adjoin K (Set.range (π ∘ X)) = ⊤ := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X]
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨u,rfl⟩ := hπ x
  exact ⟨u, by simp, rfl⟩

/-- The quotient coordinate variables also generate its fraction field over any
larger base field extending the scalar action. -/
theorem intermediateField_adjoin_surjective_polynomial_X (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : Function.Surjective π) :
    IntermediateField.adjoin E (Set.range (fun i => algebraMap R F (π (X i)))) = ⊤ :=
  intermediateField_adjoin_fractionRing_eq_top (π ∘ X)
    (algebraAdjoin_range_surjective_polynomial_X π hπ)

end FractionPolynomial

/-- Indeterminates stay an explicit transcendence basis in the polynomial
fraction field. -/
theorem isTranscendenceBasis_polynomial_fraction {σ K : Type*} [Field K] :
    IsTranscendenceBasis K
      (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) ∘ X) := by
  let A := MvPolynomial σ K
  letI : Algebra.IsAlgebraic A (FractionRing A) :=
    (IsFractionRing.isAlgebraic_iff' A A (FractionRing A)).mp inferInstance
  exact (IsTranscendenceBasis.mvPolynomial σ K).algebraMap_comp

end TensorNetworkSegreGeometry

end

section

namespace UnrestrictedTensorNetwork.GraphData

open MvPolynomial TensorNetworkSegreGeometry
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] (G : GraphData V E)

theorem segreDegreeBound_eq_cutoff : G.segreDegreeBound =
    segreCutoff (fun v => Fintype.card (G.LocalParameter v)) := by
  simp only [segreDegreeBound, parameterCountAt, segreCutoff_formula, Nat.card_eq_fintype_card]

variable [Nonempty V]

/-- The module degree of a linear normalization of the network is bounded by
the degree of the Segre cone of its local parameter spaces. -/
theorem linear_normalization_finrank_le_segreDegreeBound [∀ v, Nonempty (G.LocalParameter v)]
    {K : Type*} [Field K] [IsAlgClosed K] {n m : ℕ} (e : G.OutputIndex ≃ Fin n)
    (L : Fin m → MvPolynomial (Fin n) K) (hL : ∀ i, (L i).IsHomogeneous 1)
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ K (G.renumberedGraphKernel e)).comp (bind₁ L)))
    (hint : ((Ideal.Quotient.mkₐ K (G.renumberedGraphKernel e)).comp (bind₁ L)).IsIntegral) :
    letI := ((Ideal.Quotient.mkₐ K (G.renumberedGraphKernel e)).comp (bind₁ L)).toRingHom.toAlgebra
    Module.finrank (MvPolynomial (Fin m) K) (MvPolynomial (Fin n) K ⧸ G.renumberedGraphKernel e) ≤
      G.segreDegreeBound := by
  classical
  let I := G.renumberedGraphKernel (K := K) e
  letI : I.IsPrime := G.renumberedGraphKernel_isPrime e
  let A := MvPolynomial (Fin m) K
  let R := MvPolynomial (Fin n) K ⧸ I
  let S := segreAlgebra G.LocalParameter K
  let π : MvPolynomial (Fin n) K →ₐ[K] R := Ideal.Quotient.mkₐ K I
  let j : A →ₐ[K] R := π.comp (bind₁ L)
  letI := j.toRingHom.toAlgebra
  by_cases hm : m = 0
  · subst m
    rw [finrank_of_zero_variable_normalization j hinj hint, G.segreDegreeBound_eq_cutoff]
    exact segreCutoff_pos _
  let g : R →ₐ[K] S := G.renumberedGraphRing_to_segre e
  have hg : Function.Injective g := G.renumberedGraphRing_to_segre_injective e
  let FA := FractionRing A
  let FR := FractionRing R
  let FS := FractionRing S
  letI : Algebra FA FR := fractionAlgebra j hinj
  letI : Algebra FR FS := fractionAlgebra g hg
  letI : Algebra FA FS := fractionAlgebra (g.comp j) (hg.comp hinj)
  haveI := fractionAlgebra_tower_base j hinj
  haveI := fractionAlgebra_tower_base g hg
  haveI := fractionAlgebra_tower_base (g.comp j) (hg.comp hinj)
  haveI := fractionAlgebra_tower j g hinj hg
  have hfin : Module.Finite A R := finite_of_integral_normalization j hint
  haveI := fractionAlgebra_finite_of_finite j hinj hfin
  haveI := fractionAlgebra_isAlgebraic j hinj hfin
  let t : Fin m → FA := fun i => algebraMap A FA (X i)
  have ht : IsTranscendenceBasis K t := isTranscendenceBasis_polynomial_fraction
  have htR : IsTranscendenceBasis K (algebraMap FA FR ∘ t) := ht.algebraMap_comp
  let ref : ∀ v, G.LocalParameter v := fun v => Classical.choice inferInstance
  obtain ⟨k, pick, -, hz, hcard⟩ := exists_segre_coordinate_transcendence_supplement
    (L := FS) ref (algebraMap FA FR ∘ t) htR
  let z : Fin k → FS := fun i => algebraMap S FS (segreCoordinate G.LocalParameter K (pick i))
  let ψ : S →ₐ[K] FS := IsScalarTower.toAlgHom K S FS
  have hψ : Function.Injective ψ := IsFractionRing.injective S FS
  have hcount : Fintype.card (Fin m ⊕ Fin k) =
      (∑ v, (Fintype.card (G.LocalParameter v) - 1)) + 1 := by
    simpa [Fintype.card_sum, Nat.add_comm] using hcard
  have hgrade {q : ℕ} {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous q) :
      algebraMap S FS (g (π f)) ∈ segreImageGrade G.LocalParameter ψ q := by
    obtain ⟨w, hw, he⟩ := G.renumbered_contraction_mem_segreDegreeSpace e hf
    refine ⟨w, hw, ?_⟩
    exact congrArg (algebraMap S FS) (Subtype.ext he)
  have htdeg (i : Fin m) : algebraMap FR FS (algebraMap FA FR (t i)) ∈
      segreImageGrade G.LocalParameter ψ 1 := by
    change fractionMap g hg (fractionMap j hinj (algebraMap A FA (X i))) ∈ _
    rw [fractionMap_apply_algebraMap, fractionMap_apply_algebraMap]
    change algebraMap S FS (g (π (bind₁ L (X i)))) ∈ _
    rw [bind₁_X_right]
    exact hgrade (hL i)
  have hzdeg (i : Fin k) : z i ∈ segreImageGrade G.LocalParameter ψ 1 :=
    segreImageGrade_mem_coordinate G.LocalParameter ψ (pick i)
  let coords : Fin n → R := fun i => π (X i)
  let c : Fin n → FR := fun i => algebraMap R FR (coords i)
  have hc := intermediateField_adjoin_surjective_polynomial_X (E := FA) (F := FR) π
    (Ideal.Quotient.mkₐ_surjective K I)
  have hcdeg (i : Fin n) : ∃ q, algebraMap FR FS (c i) ∈ segreImageGrade G.LocalParameter ψ q := by
    refine ⟨1, ?_⟩
    change fractionMap g hg (algebraMap R FR (coords i)) ∈ _
    rw [fractionMap_apply_algebraMap]
    exact hgrade (isHomogeneous_X K i)
  let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hti : t i ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A FA)).2 (X_ne_zero i)
  rw [fractionAlgebra_finrank_eq j hinj, G.segreDegreeBound_eq_cutoff]
  exact finrank_le_segreCutoff_of_graded_tower G.LocalParameter ψ hψ t ht.1 z hz.1 c hc
    hcount htdeg hzdeg hcdeg (t i) hti (htdeg i)

end UnrestrictedTensorNetwork.GraphData

end

section

namespace UnrestrictedTensorNetwork.GraphData

open MvPolynomial TensorNetworkSegreGeometry

variable {V E : Type*} [Fintype V] [Fintype E] [Nonempty V] (G : GraphData V E)

/-- A point outside the network is separated by a contraction relation of
degree at most the factorial quotient for its local parameter spaces. -/
theorem exists_separator_through_segreDegreeBound [∀ v, Nonempty (G.LocalParameter v)]
    {K : Type*} [Field K] [IsAlgClosed K] (y : G.OutputIndex → K) (hy : y ∉ G.network K) :
    ∃ f : MvPolynomial G.OutputIndex K, pullback (G.contractionCoordinate K) f = 0 ∧
      f.totalDegree ≤ G.segreDegreeBound ∧ eval y f ≠ 0 := by
  obtain ⟨n, e, m, L, hy0, hL, hinj, hint⟩ := G.exists_normalization_for_point_outside y hy
  let I := G.renumberedGraphKernel (K := K) e
  letI : I.IsPrime := G.renumberedGraphKernel_isPrime e
  let j := (Ideal.Quotient.mkₐ K I).comp (bind₁ L)
  letI := j.toRingHom.toAlgebra
  have hb := G.linear_normalization_finrank_le_segreDegreeBound e L (fun i => (hL i).1) hinj hint
  have hyX : eval (y ∘ e.symm) (X 0 : MvPolynomial (Fin (n+1)) K) ≠ 0 := by
    simpa only [eval_X, Function.comp_apply] using hy0
  obtain ⟨d, hd, f, hf, hfd, hfy⟩ := exists_homogeneous_separator_of_integral_normalization I
    (G.renumberedGraphKernel_homogeneous e) (y ∘ e.symm) L hL (X 0) (isHomogeneous_X K _) hyX hinj hint
  refine ⟨rename e.symm f, ?_, ?_, ?_⟩
  · have h := pullback_output_rename (G.contractionCoordinate K ∘ e.symm) e.symm f
    have hF : (G.contractionCoordinate K ∘ ⇑e.symm) ∘ ⇑e = G.contractionCoordinate K := by
      funext i
      simp
    simp only [Equiv.symm_symm, hF] at h
    exact h.trans hf
  · exact (totalDegree_rename_le _ _).trans (hfd.totalDegree_le.trans (hd.trans hb))
  · simpa only [eval_rename] using hfy

/-- The augmented coefficient determinants in the single Segre degree cut
out the graph tensor network closure over an algebraically closed field. -/
theorem network_iff_segre_equations [∀ v, Nonempty (G.LocalParameter v)]
    {K : Type*} [Field K] [IsAlgClosed K] (x : G.OutputIndex → K) :
    x ∈ G.network K ↔ ∀ rc : G.EquationIndex K G.segreDegreeBound,
      eval x (G.graphMinor G.segreDegreeBound rc) = 0 :=
  G.network_iff_graphMinors_of_degree_separators G.segreDegreeBound
    G.exists_separator_through_segreDegreeBound x

/-- Problem 19 for every nonempty finite graph and every assignment of positive
bond and local dimensions, with the exact Segre degree for the determinants. -/
theorem network_iff_segre_equations_of_positive_dimensions
    (hBond : ∀ a, 0 < G.bondDim a) (hLocal : ∀ v, 0 < G.localDim v)
    (x : G.OutputIndex → ℂ) :
    x ∈ G.network ℂ ↔ ∀ rc : G.EquationIndex ℂ G.segreDegreeBound,
      eval x (G.graphMinor G.segreDegreeBound rc) = 0 := by
  letI (v : V) : Nonempty (G.LocalParameter v) :=
    ⟨⟨⟨0, hLocal v⟩, fun h => ⟨0, hBond h.val.1⟩⟩⟩
  exact G.network_iff_segre_equations x

end UnrestrictedTensorNetwork.GraphData

end

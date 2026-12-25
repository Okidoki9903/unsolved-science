import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Group.AddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Katz's Challenge 2.2 fails in genus `2 ^ k`

N. Katz, *Some open questions about curves and abelian varieties over finite fields* (2023), asks in
Challenge 2.2 to prove or disprove, for fixed `g ≥ 10`, that the map which sends a genus `g` curve
over `F_q` to its zeta function is at most `#Gal(F_q/F_p) * D_g` to one for some constant `D_g`.

The supersingular curves `y² + y = a₀ x³ + a₁ x⁵ + a₂ x⁹ + … + a_k x^(2^(k+1)+1)` in characteristic
two, of genus `2 ^ k`, show that no such constant exists when `g = 2 ^ k`, `k ≥ 4`.

* `iso_form`: what an isomorphism of two of the function fields looks like.
* `exists_valueSet`: the point counts of the whole family take a bounded number of values.
* `challenge_2_2_fails`, `challenge_2_2_disproved`: the conclusion.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace KatzChallenge

universe u v
variable {F : Type u} [Field F]

/-! ### Bivariate polynomials -/

theorem swap_coeff_coeff (p : F[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [h1, h2, coeff_monomial]

theorem natDegree_coeff_le (p : F[X][Y]) (j : ℕ) :
    (p.coeff j).natDegree ≤ (Bivariate.swap p).natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [← swap_coeff_coeff, coeff_eq_zero_of_natDegree_lt hN, coeff_zero]

theorem aeval_map_ratFunc {K : Type*} [Field K] [Algebra F K] [Algebra (RatFunc F) K]
    [IsScalarTower F (RatFunc F) K] (k : K) (p : F[X][Y]) :
    aeval k (p.map (algebraMap F[X] (RatFunc F))) =
      aevalAeval (algebraMap (RatFunc F) K RatFunc.X) k p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
    | monomial m r =>
      rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
        ← C_mul_X_pow_eq_monomial]
      have h : algebraMap (RatFunc F) K (RatFunc.C r) = algebraMap F K r := by
        rw [IsScalarTower.algebraMap_apply F (RatFunc F) K]; rfl
      simp [h]

theorem exists_bivariate {K₁ K₂ : Type*} [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]
    [Algebra (RatFunc F) K₁] [Algebra (RatFunc F) K₂] [IsScalarTower F (RatFunc F) K₁]
    [IsScalarTower F (RatFunc F) K₂] [FiniteDimensional (RatFunc F) K₁]
    [FiniteDimensional (RatFunc F) K₂] (φ : K₁ ≃ₐ[F] K₂) :
    ∃ P : F[X][Y], P ≠ 0 ∧
      P.natDegree =
        (minpoly (RatFunc F) (φ (algebraMap (RatFunc F) K₁ RatFunc.X))).natDegree ∧
      (∀ j, (P.coeff j).natDegree ≤
        (minpoly (RatFunc F) (φ.symm (algebraMap (RatFunc F) K₂ RatFunc.X))).natDegree) ∧
      aeval (φ (algebraMap (RatFunc F) K₁ RatFunc.X)) (P.map (algebraMap F[X] (RatFunc F))) = 0 := by
  classical
  set x₁ := algebraMap (RatFunc F) K₁ RatFunc.X
  set x₂ := algebraMap (RatFunc F) K₂ RatFunc.X
  set t := φ x₁ with ht
  set w := φ.symm x₂ with hw
  have hint : IsIntegral (RatFunc F) t := Algebra.IsIntegral.isIntegral t
  have hmirr : Irreducible (minpoly (RatFunc F) t) := minpoly.irreducible hint
  set m := minpoly (RatFunc F) t with hm
  let _ : NormalizedGCDMonoid F[X] := Nonempty.some inferInstance
  obtain ⟨b, hb, hbm⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors F[X]) m
  set Q := IsLocalization.integerNormalization (nonZeroDivisors F[X]) m with hQ
  have hinj : Function.Injective (algebraMap F[X] (RatFunc F)) :=
    IsFractionRing.injective F[X] (RatFunc F)
  have hb0 : algebraMap F[X] (RatFunc F) b ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact nonZeroDivisors.ne_zero hb
  have hbm' : Q.map (algebraMap F[X] (RatFunc F)) = C (algebraMap F[X] (RatFunc F) b) * m := by
    rw [hbm]
    ext n
    simp [Algebra.smul_def]
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hbm'
    exact mul_ne_zero (C_ne_zero.2 hb0) hmirr.ne_zero hbm'.symm
  set P := Q.primPart with hP
  have hc0 : algebraMap F[X] (RatFunc F) Q.content ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj, content_eq_zero_iff]; exact hQ0
  have hPm : C (algebraMap F[X] (RatFunc F) Q.content) * P.map (algebraMap F[X] (RatFunc F)) =
      C (algebraMap F[X] (RatFunc F) b) * m := by
    rw [← hbm', hP]
    conv_rhs => rw [Q.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C]
  have hunit : ∀ c : RatFunc F, c ≠ 0 → IsUnit (C c) := fun c hc => isUnit_C.2 hc.isUnit
  have hassoc : Associated (P.map (algebraMap F[X] (RatFunc F))) m := by
    have h1 : Associated (P.map (algebraMap F[X] (RatFunc F)))
        (C (algebraMap F[X] (RatFunc F) Q.content) * P.map (algebraMap F[X] (RatFunc F))) :=
      (associated_unit_mul_left _ _ (hunit _ hc0)).symm
    have h2 : Associated (C (algebraMap F[X] (RatFunc F) b) * m) m :=
      associated_unit_mul_left _ _ (hunit _ hb0)
    exact h1.trans (hPm ▸ h2)
  have hPirr : Irreducible P :=
    (Q.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).2
      (hassoc.irreducible_iff.2 hmirr)
  have hPdeg : P.natDegree = m.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj P]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc)
  have hPt : aeval t (P.map (algebraMap F[X] (RatFunc F))) = 0 := by
    obtain ⟨c, hc⟩ := hassoc.symm
    rw [← hc, map_mul, hm, minpoly.aeval, zero_mul]
  refine ⟨P, hPirr.ne_zero, hPdeg, fun j => (natDegree_coeff_le P j).trans ?_, hPt⟩
  rcases Nat.eq_zero_or_pos (Bivariate.swap P).natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hsirr : Irreducible (Bivariate.swap P) := (MulEquiv.irreducible_iff Bivariate.swap).2 hPirr
    have hsprim : (Bivariate.swap P).IsPrimitive := hsirr.isPrimitive hpos.ne'
    have hsirr' : Irreducible ((Bivariate.swap P).map (algebraMap F[X] (RatFunc F))) :=
      hsprim.irreducible_iff_irreducible_map_fraction_map.1 hsirr
    have hroot : aeval w ((Bivariate.swap P).map (algebraMap F[X] (RatFunc F))) = 0 := by
      rw [aeval_map_ratFunc, Bivariate.aevalAeval_swap]
      rw [aeval_map_ratFunc] at hPt
      have hcomp : (φ.symm.toAlgHom.comp (aevalAeval x₂ t)) = aevalAeval w x₁ := by
        rw [← (aevalAevalEquiv F K₁).apply_symm_apply (φ.symm.toAlgHom.comp (aevalAeval x₂ t))]
        congr 1
        rw [aevalAevalEquiv_symm_apply]
        simp [ht, hw]
      have := congrArg (fun g => g P) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [← this, hPt, map_zero]
    have hmin := minpoly.eq_of_irreducible hsirr' hroot
    rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hsirr'.ne_zero)),
      natDegree_map_eq_of_injective hinj]

/-! ### The function field of `y² + y = f(x)` -/

/-- The polynomial `Y² + Y + f(X)` over the rational function field `F(X)`. -/
noncomputable def curvePoly (f : F[X]) : (RatFunc F)[X] :=
  X ^ 2 + X + C (algebraMap F[X] (RatFunc F) f)

/-- `F(x, y)` with `y² + y + f(x) = 0`; in characteristic `2` this is `y² + y = f(x)`. -/
abbrev FunctionField (f : F[X]) : Type u := AdjoinRoot (curvePoly f)

theorem curvePoly_monic (f : F[X]) : (curvePoly f).Monic := by
  have h : curvePoly f = C 1 * X ^ 2 + C 1 * X + C (algebraMap F[X] (RatFunc F) f) := by
    simp [curvePoly]
  rw [Monic, h, leadingCoeff_quadratic one_ne_zero]

theorem curvePoly_natDegree (f : F[X]) : (curvePoly f).natDegree = 2 := by
  have h : curvePoly f = C 1 * X ^ 2 + C 1 * X + C (algebraMap F[X] (RatFunc F) f) := by
    simp [curvePoly]
  rw [h, natDegree_quadratic one_ne_zero]

/-- The parity argument: `A² + AB + f B²` has degree at least `2 deg B + deg f` for odd `deg f`. -/
theorem le_natDegree_norm {f A B : F[X]} (hf : Odd f.natDegree) (hB : B ≠ 0) :
    2 * B.natDegree + f.natDegree ≤ (A ^ 2 + A * B + f * B ^ 2).natDegree := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hfB : (f * B ^ 2).natDegree = 2 * B.natDegree + f.natDegree := by
    rw [natDegree_mul hf0 (pow_ne_zero 2 hB), natDegree_pow]; ring
  have hpos : 0 < f.natDegree := hf.pos
  rcases le_or_gt A.natDegree B.natDegree with hle | hlt
  · have h1 : (A ^ 2 + A * B).natDegree ≤ 2 * B.natDegree := by
      refine natDegree_add_le_of_degree_le ?_ ?_
      · rw [natDegree_pow]; omega
      · exact natDegree_mul_le.trans (by omega)
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hfB]
  · have hA : A ≠ 0 := by
      rintro rfl
      simp at hlt
    have h1 : (A ^ 2 + A * B).natDegree = 2 * A.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow]
      rw [natDegree_pow, natDegree_mul hA hB]; omega
    rcases lt_or_ge (2 * A.natDegree) (2 * B.natDegree + f.natDegree) with h2 | h2
    · rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hfB]
    · have h3 : 2 * A.natDegree ≠ 2 * B.natDegree + f.natDegree := by
        obtain ⟨k, hk⟩ := hf
        omega
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      exact h2

/-- `z² + z = f` has no solution in `F(X)` when `deg f` is odd. -/
theorem no_root {f : F[X]} (hf : Odd f.natDegree) (z : RatFunc F) :
    z ^ 2 + z + algebraMap F[X] (RatFunc F) f ≠ 0 := by
  intro h
  have hB : z.denom ≠ 0 := z.denom_ne_zero
  have hB' : algebraMap F[X] (RatFunc F) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hz : z * algebraMap F[X] (RatFunc F) z.denom = algebraMap F[X] (RatFunc F) z.num := by
    conv_lhs => rw [← z.num_div_denom]
    field_simp
    rw [RatFunc.num_div_denom]
  have h2 : algebraMap F[X] (RatFunc F) (z.num ^ 2 + z.num * z.denom + f * z.denom ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow, ← hz]
    linear_combination (algebraMap F[X] (RatFunc F) z.denom) ^ 2 * h
  have h3 : z.num ^ 2 + z.num * z.denom + f * z.denom ^ 2 = 0 := by
    rwa [map_eq_zero_iff _ (RatFunc.algebraMap_injective F)] at h2
  have h4 := le_natDegree_norm (A := z.num) hf hB
  rw [h3, natDegree_zero] at h4
  have := hf.pos
  omega

theorem curvePoly_irreducible {f : F[X]} (hf : Odd f.natDegree) : Irreducible (curvePoly f) := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [curvePoly_natDegree]) (by rw [curvePoly_natDegree]; norm_num)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  have := (mem_roots'.1 hz).2
  refine no_root hf z ?_
  simpa [curvePoly, IsRoot] using this

/-- The curve is geometrically irreducible: `y² + y + f(x)` stays irreducible over `L(x)` for
every field extension `L` of `F`. -/
theorem curvePoly_map_irreducible (L : Type*) [Field L] [Algebra F L] {f : F[X]}
    (hf : Odd f.natDegree) : Irreducible (curvePoly (f.map (algebraMap F L))) :=
  curvePoly_irreducible (by rwa [natDegree_map])

/-- The class of `y`. -/
noncomputable abbrev yy (f : F[X]) : FunctionField f := AdjoinRoot.root (curvePoly f)

/-- Constants `r ∈ F(X)` in the function field. -/
noncomputable abbrev cc (f : F[X]) : RatFunc F →+* FunctionField f := AdjoinRoot.of (curvePoly f)

theorem yy_eq (f : F[X]) : yy f ^ 2 + yy f + cc f (algebraMap F[X] (RatFunc F) f) = 0 := by
  have h := AdjoinRoot.eval₂_root (curvePoly f)
  conv at h =>
    lhs
    arg 3
    rw [curvePoly]
  simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] using h

theorem algebraMap_eq_cc (f : F[X]) : algebraMap (RatFunc F) (FunctionField f) = cc f :=
  AdjoinRoot.algebraMap_eq _

theorem exists_repr [CharP F 2] (f : F[X]) (k : FunctionField f) :
    ∃ a b : RatFunc F, k = cc f a + cc f b * yy f := by
  have hy := yy_eq f
  induction k using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, b, h1⟩ := hp
      obtain ⟨c, d, h2⟩ := hq
      refine ⟨a + c, b + d, ?_⟩
      rw [map_add, h1, h2, map_add, map_add]; ring
    | monomial n r =>
      have hpow : ∀ n : ℕ, ∃ a b : RatFunc F, yy f ^ n = cc f a + cc f b * yy f := by
        intro n
        induction n with
        | zero => exact ⟨1, 0, by simp⟩
        | succ n ih =>
          obtain ⟨a, b, h⟩ := ih
          refine ⟨-(b * algebraMap F[X] (RatFunc F) f), a - b, ?_⟩
          rw [pow_succ, h, map_neg, map_mul, map_sub]
          linear_combination (cc f b) * hy
      obtain ⟨a, b, h⟩ := hpow n
      refine ⟨r * a, r * b, ?_⟩
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, h]
      rw [map_mul, map_mul]; ring

section field

variable {f : F[X]} [hirr : Fact (Irreducible (curvePoly f))]

theorem cc_injective : Function.Injective (cc f) := (cc f).injective

theorem yy_notMem (a : RatFunc F) : yy f ≠ cc f a := by
  intro h
  have hy := yy_eq f
  rw [h, ← map_pow, ← map_add, ← map_add, map_eq_zero_iff _ cc_injective] at hy
  have hroot : IsRoot (curvePoly f) a := by simpa [curvePoly, IsRoot] using hy
  have h1 := degree_eq_one_of_irreducible_of_root hirr.out hroot
  have h2 : (curvePoly f).natDegree = 1 := natDegree_eq_of_degree_eq_some (n := 1) h1
  rw [curvePoly_natDegree] at h2
  omega

theorem repr_eq_zero {a b : RatFunc F} (h : cc f a + cc f b * yy f = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hb' : cc f b ≠ 0 := by rw [Ne, map_eq_zero_iff _ cc_injective]; exact hb
    refine yy_notMem (f := f) (-a / b) ?_
    rw [map_div₀, map_neg, eq_div_iff hb']
    linear_combination h
  subst hb
  rw [map_zero, zero_mul, add_zero, map_eq_zero_iff _ cc_injective] at h
  exact ⟨h, rfl⟩

end field

/-! ### Isomorphisms of the function fields respect `x` -/

section iso

variable [CharP F 2]

instance charP_ratFunc : CharP (RatFunc F) 2 := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective 2

omit [CharP F 2] in
theorem finiteDimensional (f : F[X]) : FiniteDimensional (RatFunc F) (FunctionField f) :=
  (curvePoly_monic f).finite_adjoinRoot

omit [CharP F 2] in
theorem finrank_eq_two (f : F[X]) : Module.finrank (RatFunc F) (FunctionField f) = 2 := by
  rw [(AdjoinRoot.powerBasis' (curvePoly_monic f)).finrank, AdjoinRoot.powerBasis'_dim,
    curvePoly_natDegree]

variable {f₁ f₂ : F[X]} [h₁ : Fact (Irreducible (curvePoly f₁))]
  [h₂ : Fact (Irreducible (curvePoly f₂))]

/-- If `deg f₂` is odd and at least `5`, then every isomorphism sends `x` to a rational function
of `x`: the subfield `F(x)` is canonical. -/
theorem map_X_mem (hodd : Odd f₂.natDegree) (h5 : 5 ≤ f₂.natDegree)
    (φ : FunctionField f₁ ≃ₐ[F] FunctionField f₂) :
    ∃ a : RatFunc F, φ (cc f₁ RatFunc.X) = cc f₂ a := by
  classical
  have := finiteDimensional f₁
  have := finiteDimensional f₂
  obtain ⟨P, hP0, hPd, hPc, hPe⟩ := exists_bivariate φ
  rw [algebraMap_eq_cc] at hPd hPe
  set t := φ (cc f₁ RatFunc.X) with ht
  obtain ⟨a, b, hab⟩ := exists_repr f₂ t
  by_cases hb : b = 0
  · exact ⟨a, by rw [hab, hb, map_zero, zero_mul, add_zero]⟩
  exfalso
  have hint : IsIntegral (RatFunc F) t := Algebra.IsIntegral.isIntegral t
  have hd2 : (minpoly (RatFunc F) t).natDegree ≤ 2 := by
    rw [← finrank_eq_two f₂]; exact minpoly.natDegree_le t
  have hd : P.natDegree = 2 := by
    rw [hPd]
    refine le_antisymm hd2 ?_
    have h1 : (minpoly (RatFunc F) t).natDegree ≠ 1 := by
      intro h1
      obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.1 h1
      rw [algebraMap_eq_cc] at hr
      have h2 : cc f₂ (a - r) + cc f₂ b * yy f₂ = 0 := by
        rw [map_sub, hr, hab]; ring
      exact hb (repr_eq_zero h2).2
    have h0 := minpoly.natDegree_pos hint
    omega
  have he : ∀ j, (P.coeff j).natDegree ≤ 2 := fun j => (hPc j).trans (by
    rw [← finrank_eq_two f₁]; exact minpoly.natDegree_le _)
  set c₀ := P.coeff 0
  set c₁ := P.coeff 1
  set c₂ := P.coeff 2 with hc₂
  have hc₂0 : c₂ ≠ 0 := by
    rw [hc₂, ← hd]; exact leadingCoeff_ne_zero.2 hP0
  set γ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F) with hγ
  have hrel : cc f₂ (γ c₀) + cc f₂ (γ c₁) * t + cc f₂ (γ c₂) * t ^ 2 = 0 := by
    have hlt : (P.map γ).natDegree < 3 := lt_of_le_of_lt natDegree_map_le (by omega)
    rw [aeval_eq_sum_range' hlt] at hPe
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_map, Algebra.smul_def,
      algebraMap_eq_cc, pow_zero, pow_one, mul_one, zero_add] at hPe
    exact hPe
  have hy := yy_eq f₂
  have h2 : (2 : FunctionField f₂) = 0 := by
    have : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
    rw [← map_ofNat (cc f₂) 2, this, map_zero]
  have hsplit : cc f₂ (γ c₀ + γ c₁ * a + γ c₂ * (a ^ 2 + b ^ 2 * γ f₂)) +
      cc f₂ (γ c₁ * b + γ c₂ * b ^ 2) * yy f₂ = 0 := by
    simp only [map_add, map_mul, map_pow]
    rw [hab] at hrel
    linear_combination hrel - cc f₂ (γ c₂) * (cc f₂ b) ^ 2 * hy +
      cc f₂ (γ c₂) * (cc f₂ b) ^ 2 * (cc f₂ (γ f₂) + yy f₂) * h2 -
      cc f₂ (γ c₂) * cc f₂ a * cc f₂ b * yy f₂ * h2
  obtain ⟨e0, e1⟩ := repr_eq_zero hsplit
  have two : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  have hc1b : γ c₁ = γ c₂ * b := by
    have : b * (γ c₁ + γ c₂ * b) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hb
    · linear_combination h - γ c₂ * b * two
  have hc₁0 : c₁ ≠ 0 := by
    intro h
    rw [h, map_zero] at hc1b
    rcases mul_eq_zero.1 hc1b.symm with h' | h'
    · exact hc₂0 ((map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).1 h')
    · exact hb h'
  -- `z = a / b = A / B`
  set z := a / b with hz
  have haz : a = z * b := by rw [hz, div_mul_cancel₀ _ hb]
  have hB : z.denom ≠ 0 := z.denom_ne_zero
  have hzB : z * γ z.denom = γ z.num := by
    have hB' : γ z.denom ≠ 0 := RatFunc.algebraMap_ne_zero hB
    have h := z.num_div_denom
    rw [div_eq_iff hB'] at h
    exact h.symm
  have key : γ (c₁ ^ 2 * (z.num ^ 2 + z.num * z.denom + f₂ * z.denom ^ 2)) =
      γ (c₀ * c₂ * z.denom ^ 2) := by
    have e2 : γ c₁ ^ 2 * (z ^ 2 + z + γ f₂) + γ c₀ * γ c₂ = 0 := by
      rw [haz] at e0
      rw [hc1b] at e0 ⊢
      linear_combination γ c₂ * e0
    simp only [map_mul, map_add, map_pow, ← hzB]
    linear_combination (γ z.denom) ^ 2 * e2 - γ c₀ * γ c₂ * (γ z.denom) ^ 2 * two
  have key' := RatFunc.algebraMap_injective F key
  have hdeg := congrArg natDegree key'
  have hN := le_natDegree_norm (A := z.num) hodd hB
  have hN0 : z.num ^ 2 + z.num * z.denom + f₂ * z.denom ^ 2 ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hN
    omega
  rw [natDegree_mul (pow_ne_zero 2 hc₁0) hN0] at hdeg
  have hR : (c₀ * c₂ * z.denom ^ 2).natDegree ≤ 4 + 2 * z.denom.natDegree := by
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans ?_) ?_)
    · exact add_le_add (he 0) (he 2)
    · rw [natDegree_pow]
  omega

end iso

/-- An isomorphism over `F` acts on polynomials in `x` by substitution. -/
theorem map_poly {f₁ f₂ : F[X]} [Fact (Irreducible (curvePoly f₁))]
    [Fact (Irreducible (curvePoly f₂))] (φ : FunctionField f₁ ≃ₐ[F] FunctionField f₂)
    {a : RatFunc F} (ha : φ (cc f₁ RatFunc.X) = cc f₂ a) (p : F[X]) :
    φ (cc f₁ (algebraMap F[X] (RatFunc F) p)) = cc f₂ (aeval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ha, aeval_X, aeval_C]
    have h1 : cc f₁ (RatFunc.C c) = algebraMap F (FunctionField f₁) c := by
      rw [IsScalarTower.algebraMap_apply F (RatFunc F) (FunctionField f₁), algebraMap_eq_cc]
      rfl
    have h2 : cc f₂ (algebraMap F (RatFunc F) c) = algebraMap F (FunctionField f₂) c := by
      rw [IsScalarTower.algebraMap_apply F (RatFunc F) (FunctionField f₂), algebraMap_eq_cc]
    rw [h1, h2, AlgEquiv.commutes]

/-- A ring homomorphism on `F(X)` which sends the constants and `X` into the field of
elements `cc f a` sends everything there. -/
theorem map_ratFunc_mem {f₁ f₂ : F[X]} [Fact (Irreducible (curvePoly f₁))]
    [Fact (Irreducible (curvePoly f₂))] (φ : FunctionField f₁ ≃ₐ[F] FunctionField f₂)
    (h : ∃ a : RatFunc F, φ (cc f₁ RatFunc.X) = cc f₂ a) (r : RatFunc F) :
    ∃ a : RatFunc F, φ (cc f₁ r) = cc f₂ a := by
  obtain ⟨a, ha⟩ := h
  have hpoly := map_poly φ ha
  refine ⟨aeval a r.num / aeval a r.denom, ?_⟩
  conv_lhs => rw [← r.num_div_denom]
  rw [map_div₀, map_div₀, hpoly, hpoly, map_div₀]

/-- **Isomorphisms of the function fields.** If `F(x,y) ≅ F(x',y')` over `F`, where
`y² + y = f₁(x)` and `y'² + y' = f₂(x')` with odd degrees at least `5`, then there is a quotient
`c₀/c₁` of polynomials of degree at most `1` with `f₁(c₀/c₁) = f₂ + α² + α` for some `α ∈ F(X)`. -/
theorem iso_form [CharP F 2] {f₁ f₂ : F[X]} [h₁ : Fact (Irreducible (curvePoly f₁))]
    [h₂ : Fact (Irreducible (curvePoly f₂))]
    (hodd₁ : Odd f₁.natDegree) (h5₁ : 5 ≤ f₁.natDegree)
    (hodd₂ : Odd f₂.natDegree) (h5₂ : 5 ≤ f₂.natDegree)
    (φ : FunctionField f₁ ≃ₐ[F] FunctionField f₂) :
    ∃ c₀ c₁ : F[X], c₀.natDegree ≤ 1 ∧ c₁.natDegree ≤ 1 ∧ ∃ α : RatFunc F,
      aeval (algebraMap F[X] (RatFunc F) c₀ / algebraMap F[X] (RatFunc F) c₁) f₁ =
        α ^ 2 + α + algebraMap F[X] (RatFunc F) f₂ := by
  classical
  have := finiteDimensional f₁
  have := finiteDimensional f₂
  have two : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, ha⟩ := map_X_mem hodd₂ h5₂ φ
  obtain ⟨a', ha'⟩ := map_X_mem hodd₁ h5₁ φ.symm
  obtain ⟨P, hP0, hPd, hPc, hPe⟩ := exists_bivariate φ
  rw [algebraMap_eq_cc, ha] at hPd hPe
  have hd1 : P.natDegree = 1 := by
    rw [hPd, minpoly.natDegree_eq_one_iff]
    exact ⟨a, by rw [algebraMap_eq_cc]⟩
  have hc1 : ∀ j, (P.coeff j).natDegree ≤ 1 := fun j => (hPc j).trans (le_of_eq (by
    rw [algebraMap_eq_cc, ha', minpoly.natDegree_eq_one_iff]
    exact ⟨a', by rw [algebraMap_eq_cc]⟩))
  set γ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F) with hγ
  have hc10 : P.coeff 1 ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hP0
    rwa [leadingCoeff, hd1] at this
  have hγ1 : γ (P.coeff 1) ≠ 0 := RatFunc.algebraMap_ne_zero hc10
  have hrel : γ (P.coeff 0) + γ (P.coeff 1) * a = 0 := by
    have hlt : (P.map γ).natDegree < 2 := lt_of_le_of_lt natDegree_map_le (by omega)
    rw [aeval_eq_sum_range' hlt] at hPe
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_map, Algebra.smul_def,
      algebraMap_eq_cc, pow_zero, pow_one, mul_one, zero_add] at hPe
    rw [← map_mul, ← map_add, map_eq_zero_iff _ cc_injective] at hPe
    exact hPe
  have hadiv : a = γ (P.coeff 0) / γ (P.coeff 1) := by
    rw [eq_div_iff hγ1]
    linear_combination hrel - γ (P.coeff 0) * two
  obtain ⟨α, β, hs⟩ := exists_repr f₂ (φ (yy f₁))
  have hpoly : φ (cc f₁ (γ f₁)) = cc f₂ (aeval a f₁) := map_poly φ ha f₁
  have hy₁ := congrArg φ (yy_eq f₁)
  rw [map_add, map_add, map_pow, map_zero, hpoly, hs] at hy₁
  have hy₂ := yy_eq f₂
  have h2 : (2 : FunctionField f₂) = 0 := by
    rw [← map_ofNat (cc f₂) 2, two, map_zero]
  have hsplit : cc f₂ (α ^ 2 + α + β ^ 2 * γ f₂ + aeval a f₁) +
      cc f₂ (β ^ 2 + β) * yy f₂ = 0 := by
    simp only [map_add, map_mul, map_pow]
    linear_combination hy₁ - (cc f₂ β) ^ 2 * hy₂ +
      (cc f₂ β) ^ 2 * (cc f₂ (γ f₂) + yy f₂) * h2 - cc f₂ α * cc f₂ β * yy f₂ * h2
  obtain ⟨e0, e1⟩ := repr_eq_zero hsplit
  have hβ : β = 0 ∨ β = 1 := by
    have : β * (β + 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · right; linear_combination h - two
  have hβ1 : β = 1 := by
    rcases hβ with h0 | h
    · exfalso
      rw [h0, map_zero, zero_mul, add_zero] at hs
      obtain ⟨u, v, huv⟩ := exists_repr f₁ (φ.symm (yy f₂))
      obtain ⟨u', hu'⟩ := map_ratFunc_mem φ ⟨a, ha⟩ u
      obtain ⟨v', hv'⟩ := map_ratFunc_mem φ ⟨a, ha⟩ v
      have h3 := congrArg φ huv
      rw [AlgEquiv.apply_symm_apply, map_add, map_mul, hu', hv', hs, ← map_mul, ← map_add] at h3
      exact yy_notMem _ h3
    · exact h
  refine ⟨P.coeff 0, P.coeff 1, hc1 0, hc1 1, α, ?_⟩
  rw [← hadiv]
  rw [hβ1] at e0
  linear_combination e0 - (α ^ 2 + α + γ f₂) * two

/-! ### The family `f = a₀ x³ + a₁ x⁵ + a₂ x⁹ + … + a_k x^(2^(k+1)+1)` -/

/-- The polynomial `∑ a_i X^(2^(i+1)+1)`, `0 ≤ i ≤ k`. -/
noncomputable def fam (k : ℕ) (a : Fin (k + 1) → F) : F[X] :=
  ∑ i, C (a i) * X ^ (2 ^ (i.val + 1) + 1)

theorem fam_coeff (k : ℕ) (a : Fin (k + 1) → F) (n : ℕ) :
    (fam k a).coeff n = ∑ i, if n = 2 ^ (i.val + 1) + 1 then a i else 0 := by
  simp only [fam, finsetSum_coeff, coeff_C_mul_X_pow]

theorem exponent_inj {k : ℕ} {i j : Fin (k + 1)} (h : 2 ^ (i.val + 1) + 1 = 2 ^ (j.val + 1) + 1) :
    i = j := by
  have h1 := Nat.pow_right_injective le_rfl (Nat.add_right_cancel h)
  exact Fin.ext (Nat.add_right_cancel h1)

theorem fam_coeff_exponent (k : ℕ) (a : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (fam k a).coeff (2 ^ (j.val + 1) + 1) = a j := by
  rw [fam_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [ite_eq_right]
    intro h
    exact hij (exponent_inj h).symm
  · simp

theorem fam_odd {k : ℕ} {a : Fin (k + 1) → F} (ha : a ≠ 0) : Odd (fam k a).natDegree := by
  have hne : fam k a ≠ 0 := by
    intro h
    refine ha (funext fun i => ?_)
    rw [← fam_coeff_exponent k a i, h, coeff_zero]; rfl
  by_contra hodd
  refine leadingCoeff_ne_zero.2 hne ?_
  rw [leadingCoeff, fam_coeff]
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hodd ?_
  rw [h, pow_succ]
  exact ⟨2 ^ i.val, by ring⟩

theorem fam_natDegree {k : ℕ} {a : Fin (k + 1) → F} (ha : a (Fin.last k) ≠ 0) :
    (fam k a).natDegree = 2 ^ (k + 1) + 1 := by
  refine le_antisymm ?_ ?_
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.add_le_add_right (Nat.pow_le_pow_right two_pos (by have := i.isLt; omega)) 1
  · refine le_natDegree_of_ne_zero ?_
    have := fam_coeff_exponent k a (Fin.last k)
    rw [Fin.val_last] at this
    rwa [this]

theorem fam_add (k : ℕ) (a b : Fin (k + 1) → F) : fam k (a + b) = fam k a + fam k b := by
  simp only [fam, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

/-- The members of the family are pairwise inequivalent modulo `{α² + α}`. -/
theorem fam_inj [CharP F 2] {k : ℕ} {a b : Fin (k + 1) → F} {α β g : RatFunc F}
    (ha : g = α ^ 2 + α + algebraMap F[X] (RatFunc F) (fam k a))
    (hb : g = β ^ 2 + β + algebraMap F[X] (RatFunc F) (fam k b)) : a = b := by
  have two : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  by_contra hne
  have hab : a + b ≠ 0 := by
    intro h
    exact hne (funext fun i => CharTwo.add_eq_zero.1 (congrFun h i))
  refine no_root (fam_odd hab) (α + β) ?_
  rw [fam_add, map_add]
  linear_combination (g + α * β) * two - ha - hb

/-! ### Point counts and quadratic character sums in characteristic two -/

/-- The number of affine points over `E` of the curve `y² + y = f(x)`. The smooth projective
curve has exactly one more point, at infinity, when `deg f` is odd. -/
noncomputable def points (E : Type v) [Field E] [Algebra F E] (f : F[X]) : ℕ :=
  Nat.card {p : E × E // p.2 ^ 2 + p.2 = aeval p.1 f}

section char

variable {E : Type v} [Field E] [CharP E 2] [Fintype E]

/-- The map `y ↦ y² + y`. -/
def wp : E →+ E where
  toFun y := y ^ 2 + y
  map_zero' := by simp
  map_add' a b := by rw [CharTwo.add_sq]; ring

omit [Fintype E] in
theorem wp_apply (y : E) : wp y = y ^ 2 + y := rfl

omit [Fintype E] in
theorem wp_eq_iff (y z : E) : wp y = wp z ↔ y = z ∨ y = z + 1 := by
  rw [← sub_eq_zero, ← map_sub, wp_apply]
  have h : (y - z) ^ 2 + (y - z) = (y - z) * (y - z + 1) := by ring
  rw [h, mul_eq_zero, sub_eq_zero]
  refine or_congr Iff.rfl ?_
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h; linear_combination h - two
  · intro h; linear_combination h + two

theorem index_range : (wp (E := E)).range.index = 2 := by
  classical
  have h1 := AddSubgroup.card_mul_index (wp (E := E)).range
  have hker : Nat.card (wp (E := E)).ker = 2 := by
    have hset : ((wp (E := E)).ker : Set E) = {0, 1} := by
      ext y
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker, ← map_zero wp, wp_eq_iff, zero_add]
      simp
    rw [show Nat.card (wp (E := E)).ker = Set.ncard ((wp (E := E)).ker : Set E) from rfl, hset]
    exact Set.ncard_pair zero_ne_one
  have h2 := AddSubgroup.card_mul_index (wp (E := E)).ker
  rw [AddSubgroup.index_ker, hker] at h2
  have hpos : 0 < Nat.card (wp (E := E)).range := Nat.card_pos
  rw [← h2, mul_comm 2] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

open Classical in
/-- The additive character with kernel `{y² + y}`. -/
noncomputable def chi : AddChar E ℤ where
  toFun c := if c ∈ (wp (E := E)).range then 1 else -1
  map_zero_eq_one' := by rw [ite_eq_left (zero_mem _)]
  map_add_eq_mul' a b := by
    have h := AddSubgroup.add_mem_iff_of_index_two index_range (a := a) (b := b)
    by_cases ha : a ∈ (wp (E := E)).range <;> by_cases hb : b ∈ (wp (E := E)).range <;>
      simp [h, ha, hb]

theorem chi_wp (y : E) : chi (wp y) = 1 := ite_eq_left ⟨y, rfl⟩

theorem chi_sq_eq (c : E) : chi (c ^ 2) = chi c := by
  have h : c ^ 2 = wp c + c := by
    rw [wp_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h, AddChar.map_add_eq_mul, chi_wp, one_mul]

theorem chi_pow (c : E) (n : ℕ) : chi (c ^ 2 ^ n) = chi c := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, chi_sq_eq, ih]

theorem chi_mul_self (c : E) : chi c * chi c = 1 := by
  rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

theorem chi_ne_one : ∃ c : E, chi c ≠ 1 := by
  by_contra hall
  push Not at hall
  have htop : (wp (E := E)).range = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro c
    by_contra hc
    have h1 : chi c = -1 := ite_eq_right hc
    rw [hall c] at h1
    norm_num at h1
  have := index_range (E := E)
  rw [htop, AddSubgroup.index_top] at this
  norm_num at this

theorem card_fiber (c : E) : (Nat.card {y : E // y ^ 2 + y = c} : ℤ) = 1 + chi c := by
  classical
  by_cases hc : c ∈ (wp (E := E)).range
  · have h1 : chi c = 1 := ite_eq_left hc
    obtain ⟨z, rfl⟩ := hc
    have hset : {y : E | y ^ 2 + y = wp z} = {z, z + 1} := by
      ext y
      rw [Set.mem_ofPred_eq, ← wp_apply, wp_eq_iff]
      rfl
    have h2 : Nat.card {y : E // y ^ 2 + y = wp z} = 2 := by
      rw [show Nat.card {y : E // y ^ 2 + y = wp z} = Set.ncard {y : E | y ^ 2 + y = wp z} from rfl,
        hset]
      exact Set.ncard_pair (by simp)
    rw [h1, h2]; rfl
  · have h1 : chi c = -1 := ite_eq_right hc
    have : IsEmpty {y : E // y ^ 2 + y = c} := ⟨fun y => hc ⟨y.1, y.2⟩⟩
    rw [h1, Nat.card_of_isEmpty]; rfl

/-- The character sum of the curve. -/
noncomputable def charSum (E : Type v) [Field E] [CharP E 2] [Fintype E] [Algebra F E]
    (f : F[X]) : ℤ := ∑ x : E, chi (aeval x f)

theorem points_eq [Algebra F E] (f : F[X]) :
    (points E f : ℤ) = Fintype.card E + charSum E f := by
  classical
  have e : {p : E × E // p.2 ^ 2 + p.2 = aeval p.1 f} ≃
      (x : E) × {y : E // y ^ 2 + y = aeval x f} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [points, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]
  simp only [card_fiber]
  rw [Finset.sum_add_distrib]
  simp [charSum]

/-- A quadratic character sum squares to `0` or to `|E|` times the size of the radical. -/
theorem sq_charSum (Q : E → E) (B : E → E → E) (hQ : ∀ x z, Q (x + z) = Q x + Q z + B x z)
    (hB : ∀ x x' z, B (x + x') z = B x z + B x' z) :
    ∃ R : AddSubgroup E, (∀ z ∈ R, ∀ x, chi (B x z) = 1) ∧
      ((∑ x, chi (Q x)) ^ 2 = 0 ∨
        (∑ x, chi (Q x)) ^ 2 = (Fintype.card E : ℤ) * (Nat.card R : ℤ)) := by
  classical
  have hsymm : ∀ x z, B x z = B z x := by
    intro x z
    have h1 := hQ x z
    have h2 := hQ z x
    rw [add_comm z x, h1] at h2
    linear_combination h2
  have hB0 : ∀ z, B 0 z = 0 := by
    intro z
    have := hB 0 0 z
    rw [add_zero] at this
    linear_combination -this
  let R : AddSubgroup E :=
    { carrier := {z | ∀ x, chi (B x z) = 1}
      zero_mem' := fun x => by rw [hsymm, hB0, AddChar.map_zero_eq_one]
      add_mem' := fun {z z'} hz hz' x => by
        rw [hsymm, hB, AddChar.map_add_eq_mul, hsymm z x, hsymm z' x, hz x, hz' x, one_mul]
      neg_mem' := fun {z} hz x => by rw [CharTwo.neg_eq]; exact hz x }
  refine ⟨R, fun z hz => hz, ?_⟩
  -- expand the square
  have hexp : (∑ x, chi (Q x)) ^ 2 =
      ∑ z, chi (Q z) * ∑ x, chi (B x z) := by
    calc (∑ x, chi (Q x)) ^ 2 = ∑ x, ∑ z, chi (Q x) * chi (Q z) := by
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ x, ∑ z, chi (Q x) * chi (Q (x + z)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Equiv.sum_comp (Equiv.addLeft x) fun z => chi (Q x) * chi (Q z)).symm
      _ = ∑ x, ∑ z, chi (Q z) * chi (B x z) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [hQ, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← mul_assoc, ← mul_assoc,
            chi_mul_self, one_mul]
      _ = ∑ z, chi (Q z) * ∑ x, chi (B x z) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  have hinner : ∀ z, ∑ x, chi (B x z) = if z ∈ R then (Fintype.card E : ℤ) else 0 := by
    intro z
    let ψ : AddChar E ℤ :=
      { toFun := fun x => chi (B x z)
        map_zero_eq_one' := by rw [hB0, AddChar.map_zero_eq_one]
        map_add_eq_mul' := fun a b => by rw [hB, AddChar.map_add_eq_mul] }
    have h := AddChar.sum_eq_ite ψ
    have hiff : ψ = 0 ↔ z ∈ R := by
      constructor
      · intro h0 x
        exact DFunLike.congr_fun h0 x
      · intro hz
        ext x
        exact hz x
    simp only [hiff] at h
    exact h
  -- on the radical `chi ∘ Q` is a character
  let χR : AddChar R ℤ :=
    { toFun := fun z => chi (Q z)
      map_zero_eq_one' := by
        have h0 := hQ 0 0
        rw [add_zero, hB0, add_zero, CharTwo.add_self_eq_zero] at h0
        show chi (Q ((0 : R) : E)) = 1
        rw [AddSubgroup.coe_zero, h0, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun z z' => by
        show chi (Q ((z + z' : R) : E)) = _
        rw [AddSubgroup.coe_add, hQ, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
          z'.2 z, mul_one] }
  have hR := AddChar.sum_eq_ite χR
  have hsum : (∑ x, chi (Q x)) ^ 2 = (Fintype.card E : ℤ) * ∑ z : R, chi (Q z) := by
    rw [hexp]
    simp only [hinner, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.mul_sum]
    rw [← Finset.sum_subtype (Finset.univ.filter fun z => z ∈ R) (by simp)
      (fun z => (Fintype.card E : ℤ) * chi (Q z))]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  rw [hsum]
  by_cases h0 : χR = 0
  · right
    rw [ite_eq_left h0] at hR
    rw [show (∑ z : R, chi (Q z)) = ∑ z, χR z from rfl, hR, Nat.card_eq_fintype_card]
  · left
    rw [ite_eq_right h0] at hR
    rw [show (∑ z : R, chi (Q z)) = ∑ z, χR z from rfl, hR, mul_zero]

end char

/-! ### The point counts of the family take few values -/

section radical

variable {E : Type v} [Field E] [CharP E 2] [Fintype E]

/-- The quadratic form `∑ a_i x^(2^(i+1)+1)`. -/
def quadForm (k : ℕ) (a : Fin (k + 1) → E) (x : E) : E :=
  ∑ i, a i * x ^ (2 ^ (i.val + 1) + 1)

/-- Its polar form. -/
def polarForm (k : ℕ) (a : Fin (k + 1) → E) (x z : E) : E :=
  ∑ i, (a i * x ^ 2 ^ (i.val + 1) * z + a i * x * z ^ 2 ^ (i.val + 1))

omit [Fintype E] in
theorem quadForm_add (k : ℕ) (a : Fin (k + 1) → E) (x z : E) :
    quadForm k a (x + z) = quadForm k a x + quadForm k a z + polarForm k a x z := by
  simp only [quadForm, polarForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ (x + z), add_pow_char_pow]
  ring

omit [Fintype E] in
theorem polarForm_add (k : ℕ) (a : Fin (k + 1) → E) (x x' z : E) :
    polarForm k a (x + x') z = polarForm k a x z + polarForm k a x' z := by
  simp only [polarForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_pow_char_pow]
  ring

/-- The additive polynomial whose roots contain the radical. -/
noncomputable def radPoly (k : ℕ) (a : Fin (k + 1) → E) : E[X] :=
  ∑ i, (C (a i ^ 2 ^ (k - i.val)) * X ^ 2 ^ (k - i.val) +
    C (a i ^ 2 ^ (k + 1)) * X ^ 2 ^ (i.val + k + 2))

omit [CharP E 2] [Fintype E] in
theorem radPoly_coeff (k : ℕ) (a : Fin (k + 1) → E) :
    (radPoly k a).coeff (2 ^ (2 * k + 2)) = a (Fin.last k) ^ 2 ^ (k + 1) := by
  rw [radPoly, finsetSum_coeff, Finset.sum_eq_single (Fin.last k)]
  · rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right, ite_eq_left, zero_add]
    · rw [Fin.val_last]; congr 1; ring
    · intro h
      have := Nat.pow_right_injective le_rfl h
      rw [Fin.val_last] at this
      omega
  · intro i _ hi
    have hlt : i.val < k := by
      have h1 := i.isLt
      have h2 : i.val ≠ k := fun h => hi (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_right, ite_eq_right, zero_add]
    · intro h
      have := Nat.pow_right_injective le_rfl h
      omega
    · intro h
      have := Nat.pow_right_injective le_rfl h
      omega
  · simp

omit [CharP E 2] [Fintype E] in
theorem radPoly_natDegree (k : ℕ) (a : Fin (k + 1) → E) :
    (radPoly k a).natDegree ≤ 2 ^ (2 * k + 2) := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  have h1 := i.isLt
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right two_pos (by omega))

theorem chi_sum {ι : Type*} (s : Finset ι) (g : ι → E) :
    chi (∑ i ∈ s, g i) = ∏ i ∈ s, chi (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem chi_polarForm (k : ℕ) (a : Fin (k + 1) → E) (x z : E) :
    chi (polarForm k a x z) = chi (x ^ 2 ^ (k + 1) * (radPoly k a).eval z) := by
  rw [polarForm, chi_sum, radPoly, eval_finsetSum, Finset.mul_sum, chi_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := i.isLt
  rw [eval_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  congr 1
  · rw [← chi_pow _ (k - i.val)]
    congr 1
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, ← pow_add]
    rw [show i.val + 1 + (k - i.val) = k + 1 by omega]
    ring
  · rw [← chi_pow _ (k + 1)]
    congr 1
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, ← pow_add]
    rw [show i.val + 1 + (k + 1) = i.val + k + 2 by omega]
    ring

theorem card_radical_le (k : ℕ) (a : Fin (k + 1) → E) (ha : a (Fin.last k) ≠ 0)
    (R : AddSubgroup E) (hR : ∀ z ∈ R, ∀ x, chi (polarForm k a x z) = 1) :
    Nat.card R ≤ 2 ^ (2 * k + 2) := by
  classical
  have hne : radPoly k a ≠ 0 := by
    intro h
    have := radPoly_coeff k a
    rw [h, coeff_zero] at this
    exact pow_ne_zero _ ha this.symm
  have hroot : ∀ z ∈ R, (radPoly k a).eval z = 0 := by
    intro z hz
    by_contra hT
    obtain ⟨c, hc⟩ := chi_ne_one (E := E)
    obtain ⟨x, hx⟩ := (bijective_iterateFrobenius E 2 (k + 1)).2 (c / (radPoly k a).eval z)
    rw [iterateFrobenius_def] at hx
    have h := hR z hz x
    rw [chi_polarForm, hx, div_mul_cancel₀ _ hT] at h
    exact hc h
  have hsub : (R : Set E) ⊆ ((radPoly k a).roots.toFinset : Set E) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne]
    exact hroot z hz
  calc Nat.card R = Set.ncard (R : Set E) := rfl
    _ ≤ Set.ncard ((radPoly k a).roots.toFinset : Set E) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (radPoly k a).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (radPoly k a).roots := Multiset.toFinset_card_le _
    _ ≤ (radPoly k a).natDegree := card_roots' _
    _ ≤ 2 ^ (2 * k + 2) := radPoly_natDegree k a

theorem charSum_values [Algebra F E] (k : ℕ) (a : Fin (k + 1) → F) (ha : a (Fin.last k) ≠ 0) :
    charSum E (fam k a) ^ 2 = 0 ∨
      ∃ w ≤ 2 * k + 2, charSum E (fam k a) ^ 2 = (Fintype.card E : ℤ) * (2 ^ w : ℕ) := by
  set b : Fin (k + 1) → E := fun i => algebraMap F E (a i) with hb
  have hbl : b (Fin.last k) ≠ 0 := by
    rw [hb]
    simpa using ha
  have hQ : charSum E (fam k a) = ∑ x, chi (quadForm k b x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp [fam, quadForm, hb]
  obtain ⟨R, hR, h⟩ := sq_charSum (quadForm k b) (polarForm k b) (quadForm_add k b)
    (polarForm_add k b)
  rw [hQ]
  rcases h with h | h
  · exact Or.inl h
  · right
    have hcard := card_radical_le k b hbl R hR
    have hdvd : Nat.card R ∣ Nat.card E := AddSubgroup.card_addSubgroup_dvd_card R
    obtain ⟨n, -, hn⟩ := FiniteField.card E 2
    rw [Nat.card_eq_fintype_card (α := E), hn] at hdvd
    obtain ⟨w, -, hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    refine ⟨w, ?_, ?_⟩
    · rw [hw] at hcard
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hcard
    · rw [h, hw]

end radical

/-- Over a fixed finite extension `E`, all curves of the family together have at most `4k + 7`
different numbers of points. This bound does not depend on the size of `F` or of `E`. -/
theorem exists_valueSet [CharP F 2] (E : Type v) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    ∃ V : Finset ℕ, V.card ≤ 4 * k + 7 ∧
      ∀ a : Fin (k + 1) → F, a (Fin.last k) ≠ 0 → points E (fam k a) ∈ V := by
  classical
  have : Fintype E := Fintype.ofFinite E
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  set N := Fintype.card E
  set W := Finset.range (2 * k + 3)
  set s : ℕ → ℕ := fun w => Nat.sqrt (N * 2 ^ w)
  refine ⟨insert N (W.image (fun w => N + s w) ∪ W.image (fun w => N - s w)), ?_, ?_⟩
  · have hW : W.card = 2 * k + 3 := Finset.card_range _
    have h1 := (Finset.card_union_le (W.image fun w => N + s w) (W.image fun w => N - s w)).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)
    have h2 := Finset.card_insert_le N
      (W.image (fun w => N + s w) ∪ W.image (fun w => N - s w))
    omega
  · intro a ha
    have hp := points_eq (E := E) (fam k a)
    rcases charSum_values (E := E) k a ha with h | ⟨w, hw, h⟩
    · have h0 : charSum E (fam k a) = 0 := by
        rwa [sq_eq_zero_iff] at h
      rw [h0, add_zero] at hp
      have : points E (fam k a) = N := by exact_mod_cast hp
      rw [this]
      exact Finset.mem_insert_self _ _
    · have hs : s w = (charSum E (fam k a)).natAbs := by
        have h1 : (charSum E (fam k a)).natAbs ^ 2 = N * 2 ^ w := by
          zify
          rw [sq_abs, h]
          push_cast
          rfl
        show Nat.sqrt (N * 2 ^ w) = _
        rw [← h1, Nat.sqrt_eq']
      have hwW : w ∈ W := Finset.mem_range.2 (by omega)
      refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
      rcases Int.natAbs_eq (charSum E (fam k a)) with h1 | h1
      · left
        refine Finset.mem_image.2 ⟨w, hwW, ?_⟩
        show N + s w = _
        omega
      · right
        refine Finset.mem_image.2 ⟨w, hwW, ?_⟩
        show N - s w = _
        omega

/-- The number of points depends only on the extension up to isomorphism. -/
theorem points_congr {E E' : Type*} [Field E] [Field E'] [Algebra F E] [Algebra F E']
    (e : E ≃ₐ[F] E') (f : F[X]) : points E f = points E' f := by
  refine Nat.card_congr
    { toFun := fun p => ⟨(e p.1.1, e p.1.2), ?_⟩
      invFun := fun p => ⟨(e.symm p.1.1, e.symm p.1.2), ?_⟩
      left_inv := fun p => ?_
      right_inv := fun p => ?_ }
  · have h := congrArg e p.2
    simpa only [map_add, map_pow, ← aeval_algHom_apply] using h
  · have h := congrArg e.symm p.2
    simpa only [map_add, map_pow, ← aeval_algHom_apply] using h
  · simp
  · simp

/-! ### Counting -/

/-- At most `q⁴` members of the family have a function field isomorphic to a given one. -/
theorem card_iso_le [CharP F 2] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (Fin (k + 1) → F)) (hA : ∀ a ∈ A, a (Fin.last k) ≠ 0)
    (s : Fin (k + 1) → F) (hs : s (Fin.last k) ≠ 0)
    (hiso : ∀ a ∈ A, Nonempty (FunctionField (fam k s) ≃ₐ[F] FunctionField (fam k a))) :
    A.card ≤ Fintype.card F ^ 4 := by
  classical
  have hne : ∀ a : Fin (k + 1) → F, a (Fin.last k) ≠ 0 → a ≠ 0 := by
    intro a ha h
    exact ha (by rw [h]; rfl)
  have h5 : ∀ a : Fin (k + 1) → F, a (Fin.last k) ≠ 0 → 5 ≤ (fam k a).natDegree := by
    intro a ha
    rw [fam_natDegree ha]
    have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have key : ∀ a ∈ A, ∃ c : F[X] × F[X], c.1.natDegree ≤ 1 ∧ c.2.natDegree ≤ 1 ∧
      ∃ α : RatFunc F, aeval (algebraMap F[X] (RatFunc F) c.1 / algebraMap F[X] (RatFunc F) c.2)
        (fam k s) = α ^ 2 + α + algebraMap F[X] (RatFunc F) (fam k a) := by
    intro a ha
    obtain ⟨φ⟩ := hiso a ha
    have h₁ : Fact (Irreducible (curvePoly (fam k s))) :=
      ⟨curvePoly_irreducible (fam_odd (hne s hs))⟩
    have h₂ : Fact (Irreducible (curvePoly (fam k a))) :=
      ⟨curvePoly_irreducible (fam_odd (hne a (hA a ha)))⟩
    obtain ⟨c₀, c₁, hc₀, hc₁, hα⟩ := iso_form (fam_odd (hne s hs)) (h5 s hs)
      (fam_odd (hne a (hA a ha))) (h5 a (hA a ha)) φ
    exact ⟨(c₀, c₁), hc₀, hc₁, hα⟩
  choose! c hc₀ hc₁ hα using key
  let code : (Fin (k + 1) → F) → (F × F) × (F × F) := fun a =>
    (((c a).1.coeff 0, (c a).1.coeff 1), ((c a).2.coeff 0, (c a).2.coeff 1))
  have hinj : Set.InjOn code A := by
    intro a ha b hb hab
    simp only [code, Prod.mk.injEq] at hab
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab
    have hext : ∀ p q : F[X], p.natDegree ≤ 1 → q.natDegree ≤ 1 → p.coeff 0 = q.coeff 0 →
        p.coeff 1 = q.coeff 1 → p = q := by
      intro p q hp hq h0 h1
      rw [eq_X_add_C_of_natDegree_le_one hp, eq_X_add_C_of_natDegree_le_one hq, h0, h1]
    have e1 := hext _ _ (hc₀ a ha) (hc₀ b hb) h1 h2
    have e2 := hext _ _ (hc₁ a ha) (hc₁ b hb) h3 h4
    obtain ⟨α, h5⟩ := hα a ha
    obtain ⟨β, h6⟩ := hα b hb
    rw [e1, e2] at h5
    exact fam_inj h5 h6
  calc A.card ≤ (Finset.univ : Finset ((F × F) × (F × F))).card :=
        Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = Fintype.card F ^ 4 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]; ring

/-- The index set of the family: coefficient vectors with nonzero last entry. -/
theorem card_index [Fintype F] [DecidableEq F] (k : ℕ) :
    ((Finset.univ : Finset (Fin (k + 1) → F)).filter fun a => a (Fin.last k) ≠ 0).card =
      Fintype.card F ^ k * (Fintype.card F - 1) := by
  classical
  have h : ((Finset.univ : Finset (Fin (k + 1) → F)).filter fun a => a (Fin.last k) ≠ 0) =
      Fintype.piFinset fun i => if i = Fin.last k then Finset.univ.erase 0 else Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro ha i
      by_cases hi : i = Fin.last k
      · subst hi; simpa using ha
      · simp [hi]
    · intro ha
      have := ha (Fin.last k)
      simpa using this
  rw [h, Fintype.card_piFinset, Fin.prod_univ_castSucc]
  congr 1
  · have : ∀ i : Fin k, (if i.castSucc = Fin.last k then Finset.univ.erase (0 : F)
        else Finset.univ).card = Fintype.card F := by
      intro i
      rw [ite_eq_right (Fin.castSucc_lt_last i).ne, Finset.card_univ]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [ite_eq_left rfl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- Inside any finite set of members of the family there is a set of pairwise non-isomorphic
members of size at least the total number divided by `q⁴`. -/
theorem exists_reps [CharP F 2] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (A : Finset (Fin (k + 1) → F)) (hA : ∀ a ∈ A, a (Fin.last k) ≠ 0) :
    ∃ S ⊆ A, (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        IsEmpty (FunctionField (fam k a) ≃ₐ[F] FunctionField (fam k b))) ∧
      A.card ≤ S.card * Fintype.card F ^ 4 := by
  classical
  let good : Finset (Fin (k + 1) → F) → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    IsEmpty (FunctionField (fam k a) ≃ₐ[F] FunctionField (fam k b))
  have hP : (A.powerset.filter good).Nonempty :=
    ⟨∅, by simp [good]⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (A.powerset.filter good) Finset.card hP
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, hS.1, hS.2, ?_⟩
  have hcover : A ⊆ S.biUnion fun s => A.filter fun a =>
      Nonempty (FunctionField (fam k s) ≃ₐ[F] FunctionField (fam k a)) := by
    intro a ha
    by_contra hcon
    have hno : ∀ s ∈ S, IsEmpty (FunctionField (fam k s) ≃ₐ[F] FunctionField (fam k a)) := by
      intro s hs
      rw [← not_nonempty_iff]
      intro h
      exact hcon (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨ha, h⟩⟩)
    have haS : a ∉ S := fun h => (hno a h).false AlgEquiv.refl
    have hins : insert a S ∈ A.powerset.filter good := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset ha hS.1, ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hxa | hxS
      · rcases Finset.mem_insert.1 hy with hya | hyS
        · exact absurd (hxa.trans hya.symm) hxy
        · rw [hxa]; exact ⟨fun φ => (hno y hyS).false φ.symm⟩
      · rcases Finset.mem_insert.1 hy with hya | hyS
        · rw [hya]; exact hno x hxS
        · exact hS.2 x hxS y hyS hxy
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem haS] at this
    omega
  calc A.card ≤ _ := Finset.card_le_card hcover
    _ ≤ S.card * Fintype.card F ^ 4 := by
        refine Finset.card_biUnion_le_card_mul _ _ _ fun s hs => ?_
        refine card_iso_le hk _ (fun a ha => hA a (Finset.mem_filter.1 ha).1) s (hA s (hS.1 hs)) ?_
        exact fun a ha => (Finset.mem_filter.1 ha).2

/-- The set `S` of curves has constant point counts over every extension of degree at most `M`. -/
def SamePoints (F : Type u) [Field F] (k M : ℕ) (S : Finset (Fin (k + 1) → F)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ m, 0 < m → m ≤ M →
    ∀ (E : Type u) [Field E] [Algebra F E], Module.finrank F E = m →
      points E (fam k a) = points E (fam k b)

/-- The main count, for a given finite field of characteristic two. -/
theorem exists_large_fiber [CharP F 2] [Fintype F] {k : ℕ} (hk : 4 ≤ k) (M : ℕ) :
    ∃ S : Finset (Fin (k + 1) → F), (∀ a ∈ S, a (Fin.last k) ≠ 0) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        IsEmpty (FunctionField (fam k a) ≃ₐ[F] FunctionField (fam k b))) ∧
      SamePoints F k M S ∧
      Fintype.card F - 1 ≤ S.card * (4 * k + 7) ^ M := by
  classical
  let A : Finset (Fin (k + 1) → F) := Finset.univ.filter fun a => a (Fin.last k) ≠ 0
  have hA : ∀ a ∈ A, a (Fin.last k) ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  let Ext : Fin M → Type := fun i => FiniteField.Extension F 2 (i.val + 1)
  choose V hVc hV using fun i : Fin M => exists_valueSet (F := F) (Ext i) k
  let code : (Fin (k + 1) → F) → (Fin M → ℕ) := fun a i => points (Ext i) (fam k a)
  let T : Finset (Fin M → ℕ) := Fintype.piFinset V
  have hT : T.card ≤ (4 * k + 7) ^ M := by
    rw [Fintype.card_piFinset]
    calc ∏ i, (V i).card ≤ ∏ _i : Fin M, (4 * k + 7) := Finset.prod_le_prod fun i _ => hVc i
      _ = (4 * k + 7) ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmaps : ∀ a ∈ A, code a ∈ T := fun a ha =>
    Fintype.mem_piFinset.2 fun i => hV i a (hA a ha)
  -- a fibre of `code` of maximal size
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hAcard : A.card = Fintype.card F ^ k * (Fintype.card F - 1) := card_index k
  have hApos : 0 < A.card := by
    rw [hAcard]; exact Nat.mul_pos (pow_pos (by omega) k) (by omega)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 hApos
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image T (fun v => (A.filter fun a => code a = v).card)
    ⟨code a₀, hmaps a₀ ha₀⟩
  set Av := A.filter fun a => code a = v with hAv
  have hcount : A.card ≤ Av.card * T.card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps _ hvmax
  obtain ⟨S, hSA, hSiso, hScard⟩ := exists_reps (F := F) (k := k) (by omega) Av
    (fun a ha => hA a (Finset.mem_filter.1 ha).1)
  refine ⟨S, fun a ha => hA a (Finset.mem_filter.1 (hSA ha)).1, hSiso, ?_, ?_⟩
  · intro a ha b hb m hm hmM E _ _ hE
    let i : Fin M := ⟨m - 1, by omega⟩
    have hi : i.val + 1 = m := Nat.sub_add_cancel hm
    have e : E ≃ₐ[F] Ext i := FiniteField.algEquivExtension F 2 (i.val + 1) E (hE.trans hi.symm)
    have h1 : code a i = code b i := by
      rw [(Finset.mem_filter.1 (hSA ha)).2, (Finset.mem_filter.1 (hSA hb)).2]
    rw [points_congr e, points_congr e]
    exact h1
  · have h1 : Fintype.card F ^ 4 * (Fintype.card F - 1) ≤
        Fintype.card F ^ 4 * (S.card * (4 * k + 7) ^ M) := by
      calc Fintype.card F ^ 4 * (Fintype.card F - 1)
          ≤ Fintype.card F ^ k * (Fintype.card F - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
        _ = A.card := hAcard.symm
        _ ≤ Av.card * T.card := hcount
        _ ≤ (S.card * Fintype.card F ^ 4) * (4 * k + 7) ^ M := Nat.mul_le_mul hScard hT
        _ = Fintype.card F ^ 4 * (S.card * (4 * k + 7) ^ M) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos (by omega) 4)

/-- `C n < 2 ^ n - 1` for large `n`. -/
theorem linear_lt_two_pow (C : ℕ) : ∃ n₀, ∀ n ≥ n₀, C * n < 2 ^ n - 1 := by
  refine ⟨C + 6, fun n hn => ?_⟩
  have h : ∀ m : ℕ, 6 ≤ m → m * m + 1 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      nlinarith
  have h1 := h n (by omega)
  have h2 : C * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  omega

/-- **Challenge 2.2 of Katz fails in genus `2 ^ k`, for every `k ≥ 4`: quantitative form.** Let `k ≥ 4`. For every
`D` and `M`, every sufficiently large finite field `F` with `2 ^ n` elements has more than `D * n`
curves `y² + y = a₀ x³ + a₁ x⁵ + a₂ x⁹ + … + a_k x^(2^(k+1)+1)`, `a_k ≠ 0`, with pairwise
non-isomorphic function fields over `F`, all of which have the same number of points over every
extension of `F` of degree at most `M`. Each curve has genus `2 ^ k`, and `n` is the order of the
Galois group of `F` over its prime field. -/
theorem challenge_2_2_fails (k : ℕ) (hk : 4 ≤ k) (D M : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = 2 ^ n →
      ∃ S : Finset (Fin (k + 1) → F), D * n < S.card ∧
        (∀ a ∈ S, a (Fin.last k) ≠ 0) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
          IsEmpty (FunctionField (fam k a) ≃ₐ[F] FunctionField (fam k b))) ∧
        SamePoints F k M S := by
  obtain ⟨n₀, hn₀⟩ := linear_lt_two_pow (D * (4 * k + 7) ^ M)
  refine ⟨n₀ + 1, fun n hn F _ _ hF => ?_⟩
  have hchar : CharP F 2 := by
    have h2 : (2 : F) = 0 := by
      have h := FiniteField.pow_card (K := F) (2 : F)
      obtain ⟨p, hp⟩ := CharP.exists F
      have hprime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right
        (CharP.char_ne_zero_of_finite F p)
      obtain ⟨j, -, hj⟩ := FiniteField.card F p
      have hdvd : p ∣ 2 ^ n := by
        rw [← hF, hj]
        exact dvd_pow_self p j.pos.ne'
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1
        (hprime.dvd_of_dvd_pow hdvd)
      subst hp2
      exact_mod_cast CharP.cast_eq_zero F 2
    exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  obtain ⟨S, h1, h2, h3, h4⟩ := exists_large_fiber (F := F) hk M
  refine ⟨S, ?_, h1, h2, h3⟩
  rw [hF] at h4
  have h5 := (hn₀ n (by omega)).trans_le h4
  have h6 : D * n * (4 * k + 7) ^ M < S.card * (4 * k + 7) ^ M := by
    calc D * n * (4 * k + 7) ^ M = D * (4 * k + 7) ^ M * n := by ring
      _ < S.card * (4 * k + 7) ^ M := h5
  exact Nat.lt_of_mul_lt_mul_right h6

/-- **Challenge 2.2 of Katz fails in genus `g = 2 ^ k`, for every `k ≥ 4`.** There is no constant
`D` such that, for every `n`, every set of pairwise non-isomorphic curves of the family over a
field with `2 ^ n` elements, with equal point counts over all extensions of degree at most `g`
(so with equal zeta functions), has at most `n * D` elements. -/
theorem challenge_2_2_disproved (k : ℕ) (hk : 4 ≤ k) :
    ¬ ∃ D : ℕ, ∀ (n : ℕ) (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ n →
      ∀ S : Finset (Fin (k + 1) → F), (∀ a ∈ S, a (Fin.last k) ≠ 0) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
          IsEmpty (FunctionField (fam k a) ≃ₐ[F] FunctionField (fam k b))) →
        SamePoints F k (2 ^ k) S → S.card ≤ n * D := by
  rintro ⟨D, hD⟩
  obtain ⟨n₀, hn₀⟩ := challenge_2_2_fails.{0} k hk D (2 ^ k)
  have _ := Fintype.ofFinite (GaloisField 2 (n₀ + 1))
  have hcard : Fintype.card (GaloisField 2 (n₀ + 1)) = 2 ^ (n₀ + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (n₀ + 1) (Nat.succ_ne_zero n₀)
  obtain ⟨S, h1, h2, h3, h4⟩ := hn₀ (n₀ + 1) (Nat.le_succ n₀) _ hcard
  have h5 := hD (n₀ + 1) _ hcard S h2 h3 h4
  rw [mul_comm] at h5
  omega

end KatzChallenge

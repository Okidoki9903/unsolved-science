import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Powerset

/-!
# Perfect evolution algebras are counted by polynomials on residue classes

This file concerns Conjecture 8 of Kaygorodov, Martín González and Viruel,
https://arxiv.org/html/2610.22248v1#S2.SS3 (Unsolved Science FORM-20857).

The count is an orbit count under the twisted monomial action. Polynomial
modules over the base field classify the cycle intertwiners, and a finite
root pattern controls each invertible centralizer. The monomial pattern
count follows the finite-field counting method of Vaughan-Lee
(https://arxiv.org/abs/1707.09652). Integrality removes the rational
denominator in Burnside's formula.
-/

open Filter Polynomial Set
open scoped Topology

namespace PerfectEvolutionAlgebrasPORC

/-- Polynomial on residue classes on a specified set of natural inputs. -/
def PolynomialOnResidues (S : Set ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Polynomial ℚ,
    ∀ q ∈ S, f q = (P (q % m)).eval (q : ℚ)

/-- Rational functions with a nonvanishing denominator on each residue class
of the specified set of inputs. -/
def RationalOnResidues (S : Set ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ P Q : ℕ → Polynomial ℚ,
    ∀ q ∈ S, (Q (q % m)).eval (q : ℚ) ≠ 0 ∧
      f q = (P (q % m)).eval (q : ℚ) / (Q (q % m)).eval (q : ℚ)

private theorem clearPolynomialDenominators (P : Polynomial ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ R : Polynomial ℤ,
      C (d : ℚ) * P = R.map (Int.castRingHom ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a, ha, A, hA⟩ := hp
    obtain ⟨b, hb, B, hB⟩ := hq
    refine ⟨a * b, Nat.mul_pos ha hb, C (b : ℤ) * A + C (a : ℤ) * B, ?_⟩
    have hc (k : ℕ) : (C (k : ℤ)).map (Int.castRingHom ℚ) = C (k : ℚ) := by
      rw [Polynomial.map_C, map_natCast]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hc, hc, ← hA, ← hB,
      Nat.cast_mul, Polynomial.C_mul]
    ring
  | monomial n c =>
    refine ⟨c.den, c.den_pos, Polynomial.monomial n c.num, ?_⟩
    rw [Polynomial.C_mul_monomial, Rat.den_mul_eq_num, Polynomial.map_monomial]
    rfl

private theorem polynomialFiniteInterpolation {S : Set ℕ} (hS : S.Finite) (f : ℕ → ℚ) :
    ∃ P : Polynomial ℚ, ∀ q ∈ S, f q = P.eval (q : ℚ) := by
  classical
  refine ⟨Lagrange.interpolate hS.toFinset (fun q : ℕ => (q : ℚ)) f, ?_⟩
  intro q hq
  exact (Lagrange.eval_interpolate_at_node f Nat.cast_injective.injOn
    (hS.mem_toFinset.mpr hq)).symm

/-- A rational function that takes integer values on a set of natural inputs
agrees with a rational polynomial throughout that set, provided its denominator
does not vanish there. -/
theorem polynomial_of_integral_rational_values (S : Set ℕ) (f : ℕ → ℚ)
    (A B : Polynomial ℚ) (hB : ∀ q ∈ S, B.eval (q : ℚ) ≠ 0)
    (hf : ∀ q ∈ S, f q = A.eval (q : ℚ) / B.eval (q : ℚ))
    (hInt : ∀ q ∈ S, ∃ z : ℤ, f q = (z : ℚ)) :
    ∃ P : Polynomial ℚ, ∀ q ∈ S, f q = P.eval (q : ℚ) := by
  classical
  by_cases hS : S.Finite
  · exact polynomialFiniteInterpolation hS f
  have hInf : S.Infinite := hS
  obtain ⟨x, hx⟩ := hInf.nonempty
  have hB0 : B ≠ 0 := fun hh => hB x hx (by simp [hh])
  let T := A / B
  let R := A % B
  have hdeg : R.degree < B.degree := Polynomial.degree_mod_lt A hB0
  obtain ⟨d, hd, U, hU⟩ := clearPolynomialDenominators T
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hdesc (q : ℕ) (hq : q ∈ S) :
      f q - T.eval (q : ℚ) = R.eval (q : ℚ) / B.eval (q : ℚ) := by
    have h := congrArg (Polynomial.eval (q : ℚ)) (EuclideanDomain.mod_add_div A B)
    change (R + B * T).eval (q : ℚ) = A.eval (q : ℚ) at h
    rw [hf q hq]
    apply (sub_eq_iff_eq_add).2
    apply (div_eq_iff (hB q hq)).2
    have hh := (div_mul_cancel₀ (R.eval (q : ℚ)) (hB q hq))
    simp only [Polynomial.eval_add, Polynomial.eval_mul] at h
    rw [add_mul, hh]
    linarith only [h]
  have ht : Tendsto (fun q : ℕ => (d : ℚ) *
      (R.eval (q : ℚ) / B.eval (q : ℚ))) atTop (𝓝 0) := by
    have hquot := Polynomial.div_tendsto_atTop_zero_of_degree_lt (P := R) (Q := B) hdeg
    simpa using (hquot.comp (tendsto_natCast_atTop_atTop (R := ℚ))).const_mul (d : ℚ)
  have hevent : ∀ᶠ q : ℕ in atTop,
      |(d : ℚ) * (R.eval (q : ℚ) / B.eval (q : ℚ))| < 1 := by
    have hh : Set.Ioo (-1 : ℚ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) zero_lt_one
    exact (ht.eventually hh).mono fun q hq => abs_lt.mpr hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have hroot (q : ℕ) (hq : q ∈ S) (hbound : N ≤ q) : R.IsRoot (q : ℚ) := by
    obtain ⟨z, hz⟩ := hInt q hq
    have hscaled := congrArg (Polynomial.eval (q : ℚ)) hU
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast_map] at hscaled
    change (d : ℚ) * T.eval (q : ℚ) = ((U.eval (q : ℤ) : ℤ) : ℚ) at hscaled
    let k : ℤ := d * z - U.eval (q : ℤ)
    have hk : (k : ℚ) = (d : ℚ) * (R.eval (q : ℚ) / B.eval (q : ℚ)) := by
      dsimp only [k]
      push_cast
      rw [← hdesc q hq, hz, mul_sub, hscaled]
    have hkabs : |k| < 1 := by
      exact_mod_cast (show |(k : ℚ)| < 1 from by simpa only [hk] using hN q hbound)
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp hkabs
    have hrat := hk.symm.trans (by rw [hk0, Int.cast_zero])
    have hquot := (mul_eq_zero.mp hrat).resolve_left hdq.ne'
    exact (div_eq_zero_iff.mp hquot).resolve_right (hB q hq)
  have htail : (S \ Set.Iio N).Infinite := hInf.sdiff (Set.finite_Iio N)
  have hR : R = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (htail.image Nat.cast_injective.injOn).mono
    rintro _ ⟨q, hq, rfl⟩
    exact hroot q hq.1 (Nat.le_of_not_gt hq.2)
  refine ⟨T, fun q hq => ?_⟩
  simpa only [hR, Polynomial.eval_zero, zero_div, sub_eq_zero] using hdesc q hq

/-- Integer-valued rational functions on residue classes are polynomial on
residue classes. The result holds for arbitrary sets of natural inputs. -/
theorem RationalOnResidues.polynomial_of_integral {S : Set ℕ} {f : ℕ → ℚ}
    (h : RationalOnResidues S f) (hInt : ∀ q ∈ S, ∃ z : ℤ, f q = (z : ℚ)) :
    PolynomialOnResidues S f := by
  classical
  obtain ⟨m, hm, A, B, hAB⟩ := h
  have hclass (r : ℕ) : ∃ P : Polynomial ℚ, ∀ q ∈ {q ∈ S | q % m = r},
      f q = P.eval (q : ℚ) := by
    refine polynomial_of_integral_rational_values {q ∈ S | q % m = r}
      f (A r) (B r) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => hInt q hq.1)
    · simpa only [hq.2] using (hAB q hq.1).1
    · simpa only [hq.2] using (hAB q hq.1).2
  choose P hP using hclass
  exact ⟨m, hm, P, fun q hq => hP (q % m) q ⟨hq, rfl⟩⟩

end PerfectEvolutionAlgebrasPORC

open scoped BigOperators
open Polynomial

namespace PerfectEvolutionAlgebrasPORC

private theorem isUnit_of_map_isUnit_of_nilpotent_kernel {R S : Type*}
    [Ring R] [Ring S] (φ : R →+* S) (hφ : Function.Surjective φ)
    (hnil : ∀ x, φ x = 0 → IsNilpotent x) {a : R} (ha : IsUnit (φ a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := hφ (↑ha.unit⁻¹ : S)
  have hab : φ (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← ha.unit_spec, hb, Units.mul_inv, sub_self]
  have hba : φ (b * a - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← ha.unit_spec, hb, Units.inv_mul, sub_self]
  have hr := (hnil _ hab).isUnit_add_one
  have hl := (hnil _ hba).isUnit_add_one
  rw [sub_add_cancel] at hr hl
  obtain ⟨u, hu, -⟩ := isUnit_iff_exists.mp hr
  obtain ⟨v, -, hv⟩ := isUnit_iff_exists.mp hl
  exact isUnit_iff_exists_and_exists.mpr
    ⟨⟨b * u, by simpa only [mul_assoc] using hu⟩,
      ⟨v * b, by simpa only [mul_assoc] using hv⟩⟩

/-- For a surjective ring map with nilpotent kernel elements, each unit in the
target has as many lifts to a unit as the kernel has elements. -/
theorem card_units_of_surjective_ringHom_nilpotent_kernel {R S : Type*}
    [Ring R] [Ring S] [Finite R] [Finite S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (hnil : ∀ x, φ x = 0 → IsNilpotent x) :
    Nat.card Rˣ = Nat.card Sˣ * Nat.card {x : R // φ x = 0} := by
  classical
  have hsurj := hφ
  choose lift hlift using hφ
  let mapUnits := Units.map φ.toMonoidHom
  let coords (u : Rˣ) : Sˣ × {x : R // φ x = 0} :=
    (mapUnits u, ⟨(u : R) - lift (φ u), by rw [map_sub, hlift, sub_self]⟩)
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective coords ⟨?_, ?_⟩)
  · intro u v h
    have huv : φ (u : R) = φ (v : R) := congrArg (fun w => ((w.1 : Sˣ) : S)) h
    have hk : (u : R) - lift (φ u) = (v : R) - lift (φ v) :=
      congrArg (fun w => ((w.2 : {x : R // φ x = 0}) : R)) h
    apply Units.ext
    rw [huv] at hk
    exact sub_left_inj.mp hk
  · rintro ⟨u, k⟩
    let a : R := lift u + k
    have ha : φ a = u := by
      dsimp only [a]
      rw [map_add, hlift, k.property, add_zero]
    have hunit := isUnit_of_map_isUnit_of_nilpotent_kernel φ hsurj hnil (ha ▸ u.isUnit)
    refine ⟨hunit.unit, Prod.ext ?_ ?_⟩
    · apply Units.ext
      change φ (hunit.unit : R) = (u : S)
      rwa [hunit.unit_spec]
    · apply Subtype.ext
      change (hunit.unit : R) - lift (φ hunit.unit) = (k : R)
      rw [hunit.unit_spec, ha]
      dsimp only [a]
      abel

/-- The fibers of a surjective ring map are additive translates of its
kernel. -/
theorem card_of_surjective_ringHom {R S : Type*}
    [Ring R] [Ring S] [Finite R] [Finite S] (φ : R →+* S)
    (hφ : Function.Surjective φ) :
    Nat.card R = Nat.card S * Nat.card {x : R // φ x = 0} := by
  classical
  choose lift hlift using hφ
  let e : R ≃ S × {x : R // φ x = 0} :=
    { toFun := fun x => (φ x, ⟨x - lift (φ x), by rw [map_sub, hlift, sub_self]⟩)
      invFun := fun y => lift y.1 + y.2
      left_inv := fun x => by dsimp; abel
      right_inv := fun y => by
        have h : φ (lift y.1 + y.2) = y.1 := by
          rw [map_add, hlift, y.2.property, add_zero]
        apply Prod.ext h
        apply Subtype.ext
        change (lift y.1 + y.2) - lift (φ (lift y.1 + y.2)) = (y.2 : R)
        rw [h]
        abel }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- This version of the unit count uses the sizes of the source and target
rings. Its product form applies directly to rational counting formulas. -/
theorem card_units_mul_card_of_surjective_ringHom_nilpotent_kernel {R S : Type*}
    [Ring R] [Ring S] [Finite R] [Finite S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (hnil : ∀ x, φ x = 0 → IsNilpotent x) :
    Nat.card Rˣ * Nat.card S = Nat.card R * Nat.card Sˣ := by
  conv_lhs => rw [card_units_of_surjective_ringHom_nilpotent_kernel φ hφ hnil]
  conv_rhs => rw [card_of_surjective_ringHom φ hφ]
  ac_rfl
/-- The general linear group size in dimension d, as a rational polynomial
in the finite field cardinality. -/
noncomputable def generalLinearCardPolynomial (d : ℕ) : Polynomial ℚ :=
  ∏ i : Fin d, (X ^ d - X ^ (i : ℕ))

theorem generalLinearCardPolynomial_eval (K : Type*) [Field K] [Finite K] (d : ℕ) :
    (generalLinearCardPolynomial d).eval (Nat.card K : ℚ) =
      (Nat.card (Matrix.GeneralLinearGroup (Fin d) K) : ℚ) := by
  let := Fintype.ofFinite K
  rw [Matrix.card_GL_field]
  simp only [← Nat.card_eq_fintype_card]
  unfold generalLinearCardPolynomial
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hq : (0 : ℕ) < Nat.card K := Nat.card_pos
  simpa only [Nat.cast_pow] using (Nat.cast_sub (R := ℚ) (Nat.pow_le_pow_right hq i.isLt.le)).symm

end PerfectEvolutionAlgebrasPORC

open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

open Polynomial Set

theorem PolynomialOnResidues.toRational {D : Set ℕ} {f : ℕ → ℚ}
    (h : PolynomialOnResidues D f) : RationalOnResidues D f := by
  obtain ⟨m, hm, P, hP⟩ := h
  refine ⟨m, hm, P, fun _ => 1, fun q hq => ?_⟩
  simp [hP q hq]

theorem RationalOnResidues.congr {D : Set ℕ} {f g : ℕ → ℚ}
    (h : RationalOnResidues D f) (hfg : ∀ q ∈ D, f q = g q) :
    RationalOnResidues D g := by
  obtain ⟨m, hm, A, B, hAB⟩ := h
  exact ⟨m, hm, A, B, fun q hq => ⟨(hAB q hq).1, (hfg q hq).symm.trans (hAB q hq).2⟩⟩

theorem RationalOnResidues.of_polynomial (D : Set ℕ) (P : Polynomial ℚ) :
    RationalOnResidues D (fun q => P.eval (q : ℚ)) :=
  PolynomialOnResidues.toRational ⟨1, Nat.one_pos, fun _ => P, fun _ _ => rfl⟩

theorem RationalOnResidues.add {D : Set ℕ} {f g : ℕ → ℚ}
    (hf : RationalOnResidues D f) (hg : RationalOnResidues D g) :
    RationalOnResidues D (fun q => f q + g q) := by
  obtain ⟨a, ha, A, B, hAB⟩ := hf
  obtain ⟨b, hb, C, E, hCE⟩ := hg
  refine ⟨a * b, Nat.mul_pos ha hb,
    fun r => A (r % a) * E (r % b) + C (r % b) * B (r % a),
    fun r => B (r % a) * E (r % b), ?_⟩
  intro q hq
  obtain ⟨hB, hA⟩ := hAB q hq
  obtain ⟨hE, hC⟩ := hCE q hq
  have hra := Nat.mod_mod_of_dvd q (dvd_mul_right a b)
  have hrb := Nat.mod_mod_of_dvd q (dvd_mul_left b a)
  simp only [hra, hrb, Polynomial.eval_add, Polynomial.eval_mul, hA, hC]
  refine ⟨mul_ne_zero hB hE, ?_⟩
  rw [div_add_div _ _ hB hE]
  ring

theorem RationalOnResidues.mul {D : Set ℕ} {f g : ℕ → ℚ}
    (hf : RationalOnResidues D f) (hg : RationalOnResidues D g) :
    RationalOnResidues D (fun q => f q * g q) := by
  obtain ⟨a, ha, A, B, hAB⟩ := hf
  obtain ⟨b, hb, C, E, hCE⟩ := hg
  refine ⟨a * b, Nat.mul_pos ha hb, fun r => A (r % a) * C (r % b),
    fun r => B (r % a) * E (r % b), ?_⟩
  intro q hq
  obtain ⟨hB, hA⟩ := hAB q hq
  obtain ⟨hE, hC⟩ := hCE q hq
  have hra := Nat.mod_mod_of_dvd q (dvd_mul_right a b)
  have hrb := Nat.mod_mod_of_dvd q (dvd_mul_left b a)
  simp only [hra, hrb, Polynomial.eval_mul, hA, hC]
  exact ⟨mul_ne_zero hB hE, div_mul_div_comm _ _ _ _⟩

theorem RationalOnResidues.div_polynomial {D : Set ℕ} {f : ℕ → ℚ}
    (hf : RationalOnResidues D f) (P : Polynomial ℚ)
    (hP : ∀ q ∈ D, P.eval (q : ℚ) ≠ 0) :
    RationalOnResidues D (fun q => f q / P.eval (q : ℚ)) := by
  have hinv : RationalOnResidues D (fun q => 1 / P.eval (q : ℚ)) :=
    ⟨1, Nat.one_pos, fun _ => 1, fun _ => P,
      fun q hq => ⟨hP q hq, by rw [Polynomial.eval_one]⟩⟩
  exact (hf.mul hinv).congr (fun q _ => by simp [div_eq_mul_inv])

theorem RationalOnResidues.finset_sum {ι : Type*} {D : Set ℕ} {f : ι → ℕ → ℚ}
    (s : Finset ι) (h : ∀ i ∈ s, RationalOnResidues D (f i)) :
    RationalOnResidues D (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using RationalOnResidues.of_polynomial D 0
  | @insert i s hi ih =>
    have hrest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i s)).add hrest

/-- The natural numbers that occur as sizes of finite fields. -/
def primePowerDomain : Set ℕ :=
  {q | ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ q = p ^ k}

/-- Any prime power is distinguished among prime powers by a finite congruence. -/
theorem primePower_isolated_by_congruence {q : ℕ} (hq : q ∈ primePowerDomain) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ primePowerDomain, x ≡ q [MOD d] → x = q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  refine ⟨p ^ (k + 1), pow_pos hp.pos _, ?_⟩
  intro x hx hc
  obtain ⟨r, j, hr, hj, rfl⟩ := hx
  have hpd : p ∣ p ^ (k + 1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hpk : p ∣ p ^ k := dvd_pow_self _ hk.ne'
  have hpr : p ∣ r ^ j :=
    Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd hpd).trans hpk.modEq_zero_nat)
  have hpr' : p ∣ r := hp.dvd_of_dvd_pow hpr
  have hprEq : p = r := (Nat.dvd_prime hr).mp hpr' |>.resolve_left hp.ne_one
  subst r
  have hd₀ : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow _ (Nat.le_succ _)
  have hj₀ : k ≤ j :=
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (Nat.modEq_zero_iff_dvd.mp ((hc.of_dvd hd₀).trans (dvd_refl _).modEq_zero_nat))
  have hj₁ : j ≤ k := by
    by_contra! hh
    have hdiv : p ^ (k + 1) ∣ p ^ j := pow_dvd_pow _ hh
    have hh' : p ^ (k + 1) ∣ p ^ k :=
      Nat.modEq_zero_iff_dvd.mp (hc.symm.trans hdiv.modEq_zero_nat)
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hh'
    omega
  rw [le_antisymm hj₁ hj₀]

/-- Eventual polynomial formulas on prime powers extend across any finite
initial segment by refining the congruence modulus. -/
theorem polynomialOnResidues_primePowers_of_eventual {f : ℕ → ℚ} {m N : ℕ}
    (hm : 0 < m) (P : ℕ → Polynomial ℚ)
    (hP : ∀ q ∈ primePowerDomain, N ≤ q → f q = (P (q % m)).eval (q : ℚ)) :
    PolynomialOnResidues primePowerDomain f := by
  classical
  let S := (Finset.range N).filter (fun q => q ∈ primePowerDomain)
  have hg (q : S) : q.1 ∈ primePowerDomain := (Finset.mem_filter.mp q.2).2
  choose d hd hsep using (fun q : S => primePower_isolated_by_congruence (hg q))
  let L := m * ∏ q : S, d q
  have hL : 0 < L := Nat.mul_pos hm (Finset.prod_pos fun q _ => hd q)
  let U (r : ℕ) : Polynomial ℚ :=
    if h : ∃ q : S, (q : ℕ) % L = r then C (f h.choose) else P (r % m)
  refine ⟨L, hL, U, ?_⟩
  intro q hq
  by_cases h : ∃ x : S, (x : ℕ) % L = q % L
  · have hdL : d h.choose ∣ L :=
      dvd_trans (Finset.dvd_prod_of_mem d (Finset.mem_univ _)) (dvd_mul_left _ _)
    have heq : q = h.choose :=
      hsep h.choose q hq (Nat.ModEq.of_dvd hdL h.choose_spec.symm)
    change f q = (if hh : ∃ x : S, (x : ℕ) % L = q % L then C (f hh.choose)
      else P ((q % L) % m)).eval (q : ℚ)
    rw [dif_pos h, Polynomial.eval_C]
    exact congrArg f heq
  · have hN : N ≤ q := by
      apply Nat.le_of_not_gt
      intro hqN
      exact h ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqN, hq⟩⟩, rfl⟩
    have hr : q % L % m = q % m := Nat.mod_mod_of_dvd q (dvd_mul_right m _)
    change f q = (if hh : ∃ x : S, (x : ℕ) % L = q % L then C (f hh.choose)
      else P ((q % L) % m)).eval (q : ℚ)
    rw [dif_neg h, hr]
    exact hP q hq hN

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

/-- The field sizes used in the count are positive prime powers, including
extension fields and fields of every positive characteristic. -/
theorem finiteField_card_mem_primePowerDomain (K : Type*) [Field K] [Finite K] :
    Nat.card K ∈ primePowerDomain := by
  let := Fintype.ofFinite K
  obtain ⟨p, _, k, hp, hk⟩ := FiniteField.card' (K := K)
  exact ⟨p, (k : ℕ), hp, k.pos, by simpa only [Nat.card_eq_fintype_card] using hk⟩

/-- A uniform rational formula on residue classes for an integral finite-field
count supplies a uniform polynomial formula on residue classes. -/
theorem polynomial_of_uniform_finiteField_rational_count
    (count : (K : Type) → [Field K] → [Finite K] → ℕ)
    (f : ℕ → ℚ) (hf : RationalOnResidues primePowerDomain f)
    (hcount : ∀ (K : Type) [Field K] [Finite K], (count K : ℚ) = f (Nat.card K)) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Polynomial ℚ,
      ∀ (K : Type) [Field K] [Finite K],
        (count K : ℚ) = (P (Nat.card K % m)).eval (Nat.card K : ℚ) := by
  have hInt : ∀ q ∈ primePowerDomain, ∃ z : ℤ, f q = (z : ℚ) := by
    intro q hq
    obtain ⟨p, d, hp, hd, rfl⟩ := hq
    let : Fact p.Prime := ⟨hp⟩
    have hK := hcount (GaloisField p d)
    rw [GaloisField.card p d (Nat.ne_of_gt hd)] at hK
    exact ⟨count (GaloisField p d), by simpa only [Int.cast_natCast] using hK.symm⟩
  obtain ⟨m, hm, P, hP⟩ := hf.polynomial_of_integral hInt
  refine ⟨m, hm, P, ?_⟩
  intro K _ _
  exact (hcount K).trans (hP (Nat.card K) (finiteField_card_mem_primePowerDomain K))

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open scoped BigOperators

/-- A finite collection of congruence-detectable cases can share one period. -/
theorem RationalOnResidues.glue_periodic_cases {ι : Type*} [Fintype ι]
    {D : Set ℕ} {f : ℕ → ℚ} (tag : ℕ → ι) (m : ℕ) (hm : 0 < m)
    (htag : ∀ q ∈ D, tag (q % m) = tag q)
    (h : ∀ i, RationalOnResidues {q ∈ D | tag q = i} f) :
    RationalOnResidues D f := by
  classical
  choose p hp A B hAB using h
  let period := m * ∏ i, p i
  have hpos : 0 < period := Nat.mul_pos hm (Finset.prod_pos fun i _ => hp i)
  let cls (r : ℕ) := tag (r % m)
  refine ⟨period, hpos, fun r => A (cls r) (r % p (cls r)),
    fun r => B (cls r) (r % p (cls r)), ?_⟩
  intro q hq
  have hmP : m ∣ period := dvd_mul_right _ _
  have hc : cls (q % period) = tag q := by
    change tag (q % period % m) = tag q
    rw [Nat.mod_mod_of_dvd q hmP]
    exact htag q hq
  have hpP : p (tag q) ∣ period :=
    dvd_trans (Finset.dvd_prod_of_mem p (Finset.mem_univ (tag q))) (dvd_mul_left _ _)
  dsimp only
  rw [hc, Nat.mod_mod_of_dvd q hpP]
  exact hAB (tag q) q ⟨hq, rfl⟩

/-- The modulus detecting all characteristics at most a fixed dimension. -/
def smallPrimeModulus (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

theorem smallPrimeModulus_pos (n : ℕ) : 0 < smallPrimeModulus n := by
  unfold smallPrimeModulus
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

theorem prime_dvd_mod_smallPrimeModulus {n p : ℕ} (hp : Nat.Prime p) (hpn : p ≤ n)
    (q : ℕ) : p ∣ q % smallPrimeModulus n ↔ p ∣ q := by
  have hd : p ∣ smallPrimeModulus n :=
    Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpn), hp⟩)
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.mod_mod_of_dvd q hd]

/-- On prime-power field sizes, the prime divisors among the first n primes
detect the small-characteristic cases used to split cycle lengths. -/
theorem smallPrime_dvd_card_iff {K : Type*} [Field K] [Finite K]
    {p r : ℕ} [CharP K r] (hp : Nat.Prime p) :
    p ∣ Nat.card K ↔ p = r := by
  let := Fintype.ofFinite K
  obtain ⟨d, hr, hd⟩ := FiniteField.card (K := K) r
  rw [Nat.card_eq_fintype_card, hd]
  constructor
  · intro h
    exact (Nat.dvd_prime hr).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one
  · rintro rfl
    exact dvd_pow_self _ d.pos.ne'

end PerfectEvolutionAlgebrasPORC

open scoped BigOperators Fin.NatCast

namespace EvolutionPORC

/-- The weighted shift sends input coordinate j, multiplied by w j, to the
successor of j in the standard cyclic order. -/
def weightedCycle {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) : Module.End K (Fin (n + 1) → K) where
  toFun x i := w ((finRotate (n + 1)).symm i) * x ((finRotate (n + 1)).symm i)
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by
    ext i
    change _ * (c * _) = c * (_ * _)
    exact mul_left_comm _ _ _

theorem weightedCycle_apply_next {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (x : Fin (n + 1) → K) (j : Fin (n + 1)) :
    weightedCycle w x (finRotate (n + 1) j) = w j * x j := by
  simp [weightedCycle]

private def cyclePrefix {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (j : ℕ) : K :=
  ∏ i ∈ Finset.range j, w (i : Fin (n + 1))

private theorem cyclePrefix_succ {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (j : ℕ) :
    cyclePrefix w (j + 1) = cyclePrefix w j * w (j : Fin (n + 1)) := by
  simp only [cyclePrefix, Finset.prod_range_succ]

private theorem cyclePrefix_nonzero {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (hw : ∀ j, w j ≠ 0) (j : ℕ) :
    cyclePrefix w j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => hw (i : Fin (n + 1))

private theorem cyclePrefix_full {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) :
    cyclePrefix w (n + 1) = ∏ i, w i := by
  unfold cyclePrefix
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [show ((i.val : ℕ) : Fin (n + 1)) = i by ext; exact Nat.mod_eq_of_lt i.isLt]

/-- A normalized cycle has only one possibly non-unit weight, at the wrap. -/
def reducedWeight {K : Type*} [Field K] {n : ℕ} (a : K) (j : Fin (n + 1)) : K :=
  if j = Fin.last n then a else 1

private def scaleCoordinates {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (hw : ∀ j, w j ≠ 0) :
    (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) where
  toFun x i := cyclePrefix w i * x i
  invFun x i := (cyclePrefix w i)⁻¹ * x i
  left_inv x := by
    ext i
    change (cyclePrefix w i)⁻¹ * (cyclePrefix w i * x i) = x i
    rw [← mul_assoc, inv_mul_cancel₀ (cyclePrefix_nonzero w hw i), one_mul]
  right_inv x := by
    ext i
    change cyclePrefix w i * ((cyclePrefix w i)⁻¹ * x i) = x i
    rw [← mul_assoc, mul_inv_cancel₀ (cyclePrefix_nonzero w hw i), one_mul]
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by
    ext i
    change _ * (c * _) = c * (_ * _)
    exact mul_left_comm _ _ _

/-- Rescaling the coordinate vectors absorbs all weights into their product. -/
theorem weightedCycle_normalizes {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (hw : ∀ j, w j ≠ 0) :
    ∃ D : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K),
      ∀ x, weightedCycle w (D x) =
        D (weightedCycle (reducedWeight (∏ j, w j)) x) := by
  refine ⟨scaleCoordinates w hw, fun x => ?_⟩
  ext i
  let j := (finRotate (n + 1)).symm i
  have hi : finRotate (n + 1) j = i := (finRotate (n + 1)).apply_symm_apply i
  rw [← hi]
  change weightedCycle w (scaleCoordinates w hw x) (finRotate (n + 1) j) =
    cyclePrefix w (finRotate (n + 1) j).val *
      weightedCycle (reducedWeight (∏ j, w j)) x (finRotate (n + 1) j)
  rw [weightedCycle_apply_next, weightedCycle_apply_next]
  change w j * (cyclePrefix w j * x j) =
    cyclePrefix w (finRotate (n + 1) j).val * (reducedWeight (∏ j, w j) j * x j)
  have hjCast : ((j.val : ℕ) : Fin (n + 1)) = j := by ext; exact Nat.mod_eq_of_lt j.isLt
  by_cases hj : j = Fin.last n
  · rw [show (finRotate (n + 1) j).val = 0 by simp [hj]]
    have hzero : cyclePrefix w 0 = 1 := by simp [cyclePrefix]
    simp only [hzero, one_mul, reducedWeight, if_pos hj]
    have hstep := cyclePrefix_succ w j.val
    rw [hjCast] at hstep
    rw [show j.val + 1 = n + 1 by simp [hj, Fin.val_last], cyclePrefix_full w] at hstep
    rw [hstep]
    ring
  · rw [coe_finRotate_of_ne_last hj, cyclePrefix_succ, hjCast]
    simp only [reducedWeight, if_neg hj, one_mul]
    ring

/-- A single coordinate vector moves to the successor with its assigned weight. -/
theorem weightedCycle_single {K : Type*} [Field K] {n : ℕ}
    (w : Fin (n + 1) → K) (j : Fin (n + 1)) (c : K) :
    weightedCycle w (Pi.single j c) =
      Pi.single (finRotate (n + 1) j) (w j * c) := by
  ext i
  let k := (finRotate (n + 1)).symm i
  have hi : finRotate (n + 1) k = i := (finRotate (n + 1)).apply_symm_apply i
  rw [← hi, weightedCycle_apply_next]
  by_cases hkj : k = j
  · simp [hkj]
  · have hrot : finRotate (n + 1) k ≠ finRotate (n + 1) j :=
      (finRotate (n + 1)).injective.ne hkj
    simp only [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hrot, mul_zero]

/-- The powers of the normalized shift through degree n are exactly the
coordinate basis vectors. -/
theorem reducedCycle_pow_first {K : Type*} [Field K] {n : ℕ} (a : K)
    (i : ℕ) (hi : i < n + 1) :
    ((weightedCycle (reducedWeight a)) ^ i) (Pi.single (0 : Fin (n + 1)) (1 : K)) =
      Pi.single ⟨i, hi⟩ 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := by omega
    have hin : i < n + 1 := by omega
    let j : Fin (n + 1) := ⟨i, hin⟩
    have hj : (⟨i, hin⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro e
      have he : i = n := congrArg Fin.val e
      omega
    rw [pow_succ', Module.End.mul_apply, ih hin, weightedCycle_single]
    simp only [reducedWeight, if_neg hj, mul_one]
    rw [show finRotate (n + 1) j = ⟨i + 1, hi⟩ from finRotate_of_lt hi']

/-- The final power returns to the cyclic vector, multiplied by the cycle product. -/
theorem reducedCycle_pow_length_first {K : Type*} [Field K] {n : ℕ} (a : K) :
    ((weightedCycle (reducedWeight a)) ^ (n + 1)) (Pi.single (0 : Fin (n + 1)) (1 : K)) =
      Pi.single 0 a := by
  rw [pow_succ', Module.End.mul_apply, reducedCycle_pow_first a n (by omega),
    weightedCycle_single, show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl,
    finRotate_last]
  simp [reducedWeight]

end EvolutionPORC

open Polynomial

namespace EvolutionPORC

/-- A cyclic module with its chosen generator and principal annihilator. -/
abbrev CyclicQuotient (R : Type*) [CommRing R] (a : R) :=
  R ⧸ Ideal.span ({a} : Set R)

private theorem cyclicMk_smul {R : Type*} [CommRing R] (a x y : R) :
    x • (Ideal.Quotient.mk (Ideal.span ({a} : Set R)) y : CyclicQuotient R a) =
      Ideal.Quotient.mk (Ideal.span ({a} : Set R)) (x * y) := rfl

private theorem cyclic_smul_one {R : Type*} [CommRing R] (a x : R) :
    x • (1 : CyclicQuotient R a) = Ideal.Quotient.mk (Ideal.span ({a} : Set R)) x := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span ({a} : Set R))), cyclicMk_smul, mul_one]

/-- Linear maps out of a principal cyclic quotient are determined by a single
vector annihilated by the defining relation. -/
noncomputable def cyclicHomEquivAnnihilated {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (a : R) :
    (CyclicQuotient R a →ₗ[R] M) ≃ {x : M // a • x = 0} where
  toFun f := ⟨f 1, by
    rw [← f.map_smul, cyclic_smul_one, Ideal.Quotient.mk_singleton_self, f.map_zero]⟩
  invFun x := by
    refine (Ideal.span ({a} : Set R)).liftQ
      (LinearMap.toSpanSingleton R M x.val) ?_
    intro r hr
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    change (b * a) • x.val = 0
    rw [mul_smul, x.property, smul_zero]
  left_inv f := by
    apply LinearMap.ext
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change r • f 1 = f (Ideal.Quotient.mk (Ideal.span ({a} : Set R)) r)
    rw [← f.map_smul, cyclic_smul_one]
  right_inv x := by
    apply Subtype.ext
    change (LinearMap.toSpanSingleton R M x.val) (1 : R) = x.val
    simp

private theorem pow_dvd_pow_mul_iff {R : Type*} [CommRing R] [IsDomain R]
    {f : R} (hf : f ≠ 0) {a b : ℕ} (hab : a ≤ b) (y : R) :
    f ^ b ∣ f ^ a * y ↔ f ^ (b-a) ∣ y := by
  conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero a hf)

private noncomputable def cyclicPowAnnEquivLE {R : Type*} [CommRing R] [IsDomain R]
    {f : R} (hf : f ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    CyclicQuotient R (f ^ a) ≃ {y : CyclicQuotient R (f ^ b) // f ^ a • y = 0} := by
  let A := Ideal.span ({f ^ a} : Set R)
  let B := Ideal.span ({f ^ b} : Set R)
  let m := f ^ (b - a)
  have hmul : f ^ a * m = f ^ b := by dsimp [m]; rw [← pow_add, Nat.add_sub_of_le hab]
  let L : (R ⧸ A) →ₗ[R] (R ⧸ B) :=
    (cyclicHomEquivAnnihilated (M := R ⧸ B) (f ^ a)).symm ⟨Ideal.Quotient.mk B m, by
      rw [cyclicMk_smul, hmul]; exact Ideal.Quotient.mk_singleton_self _⟩
  have hL (r : R) : L (Ideal.Quotient.mk A r) = Ideal.Quotient.mk B (r*m) := rfl
  have hAnn (x : R ⧸ A) : f ^ a • L x = 0 := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hL, cyclicMk_smul, Ideal.Quotient.eq_zero_iff_dvd]
    rw [mul_left_comm, hmul]
    exact dvd_mul_left _ _
  refine Equiv.ofBijective (fun x ↦ ⟨L x, hAnn x⟩) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hEq : L (Ideal.Quotient.mk A x) = L (Ideal.Quotient.mk A y) :=
      congrArg Subtype.val hxy
    rw [hL, hL, ← sub_eq_zero, ← map_sub, ← sub_mul] at hEq
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_dvd]
    have hdiv : f ^ b ∣ f ^ (b-a) * (x-y) := by
      simpa only [B, m, mul_comm (x-y), Ideal.Quotient.eq_zero_iff_dvd] using hEq
    have := (pow_dvd_pow_mul_iff hf (Nat.sub_le b a) (x-y)).mp hdiv
    simpa only [Nat.sub_sub_self hab] using this
  · intro y
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective y.val
    have hq' := y.property
    rw [← hq, cyclicMk_smul, Ideal.Quotient.eq_zero_iff_dvd,
      pow_dvd_pow_mul_iff hf hab] at hq'
    obtain ⟨r, hr⟩ := hq'
    refine ⟨Ideal.Quotient.mk A r, Subtype.ext ?_⟩
    change L (Ideal.Quotient.mk A r) = y.val
    rw [hL, ← hq, hr, mul_comm]

/-- The annihilator of f^a in the cyclic f^b-primary module has the
same size as the principal quotient by f raised to min(a,b). -/
noncomputable def cyclicPowAnnEquiv {R : Type*} [CommRing R] [IsDomain R]
    {f : R} (hf : f ≠ 0) (a b : ℕ) :
    CyclicQuotient R (f ^ min a b) ≃ {y : CyclicQuotient R (f ^ b) // f ^ a • y = 0} := by
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab]
    exact cyclicPowAnnEquivLE hf hab
  · have hba := Nat.le_of_not_ge hab
    rw [Nat.min_eq_right hba]
    refine Equiv.ofBijective (fun y ↦ ⟨y, ?_⟩) ⟨fun x y h ↦ congrArg Subtype.val h, ?_⟩
    · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [cyclicMk_smul, Ideal.Quotient.eq_zero_iff_dvd]
      exact (pow_dvd_pow f hba).trans (dvd_mul_right _ _)
    · intro ⟨y, hy⟩
      exact ⟨y, rfl⟩

/-- Exact cardinality of homomorphisms between two primary cyclic blocks.
This is the elemental factor in the centralizer dimension. -/
theorem card_cyclicPrimaryHom {K : Type*} [Field K] [Finite K]
    {f : K[X]} (hf : f.Monic) (a b : ℕ) :
    Nat.card (CyclicQuotient K[X] (f ^ a) →ₗ[K[X]] CyclicQuotient K[X] (f ^ b)) =
      Nat.card K ^ (f.natDegree * min a b) := by
  rw [Nat.card_congr (cyclicHomEquivAnnihilated (f ^ a)),
    ← Nat.card_congr (cyclicPowAnnEquiv hf.ne_zero a b)]
  let : Module.Finite K (CyclicQuotient K[X] (f ^ min a b)) :=
    (hf.pow _).finite_quotient
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_quotient_span_eq_natDegree, Polynomial.natDegree_pow, Nat.mul_comm]

end EvolutionPORC

namespace EvolutionPORC

open Polynomial
open scoped BigOperators

/-- The normalized weighted cycle is a cyclic module over K[X], with
the exact relation X^(n+1) = a. -/
noncomputable def reducedCycle_equiv_cyclicQuotient {K : Type*} [Field K] {n : ℕ}
    (a : K) :
    CyclicQuotient (Polynomial K) ((X : K[X]) ^ (n + 1) - C a) ≃ₗ[K[X]]
      Module.AEval' (weightedCycle (reducedWeight (n := n) a)) := by
  classical
  let T : Module.End K (Fin (n + 1) → K) := weightedCycle (reducedWeight a)
  let v0 : Fin (n + 1) → K := Pi.single 0 1
  let v : Module.AEval' T := Module.AEval'.of T v0
  let F : K[X] := X ^ (n + 1) - C a
  have hpow (i : Fin (n + 1)) :
      (X ^ (i : ℕ) : K[X]) • v = Module.AEval'.of T (Pi.single i 1) := by
    rw [Module.AEval.X_pow_smul_of]
    apply congrArg (Module.AEval'.of T)
    exact reducedCycle_pow_first a i i.isLt
  have hF : F • v = 0 := by
    dsimp only [F]
    rw [sub_smul, Module.AEval.X_pow_smul_of, Module.AEval.C_smul, sub_eq_zero]
    rw [← map_smul]
    apply congrArg (Module.AEval'.of T)
    change (T ^ (n + 1)) v0 = a • v0
    rw [reducedCycle_pow_length_first]
    ext i
    by_cases hi : i = 0 <;> simp [v0, hi]
  let f : CyclicQuotient (Polynomial K) F →ₗ[K[X]] Module.AEval' T :=
    (cyclicHomEquivAnnihilated (M := Module.AEval' T) F).symm ⟨v, hF⟩
  have hgen (w : K[X]) : f (Ideal.Quotient.mk _ w) = w • v := rfl
  have hsurj : Function.Surjective f := by
    intro y
    let x := (Module.AEval'.of T).symm y
    refine ⟨Ideal.Quotient.mk _ (∑ i : Fin (n + 1), C (x i) * X ^ (i : ℕ)), ?_⟩
    rw [hgen]
    simp only [Finset.sum_smul, mul_smul, Module.AEval.C_smul, hpow, ← map_smul, ← map_sum]
    rw [← (Module.AEval'.of T).apply_symm_apply y]
    apply congrArg (Module.AEval'.of T)
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun K (Fin (n + 1))).sum_repr x
  have hdeg : F.natDegree = n + 1 := by
    dsimp [F]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  letI : Module.Finite K (CyclicQuotient (Polynomial K) F) :=
    (Polynomial.monic_X_pow_sub_C a n.succ_ne_zero).finite_quotient
  have hdim : Module.finrank K (CyclicQuotient (Polynomial K) F) =
      Module.finrank K (Module.AEval' T) := by
    rw [finrank_quotient_span_eq_natDegree, hdeg, ← (Module.AEval'.of T).finrank_eq]
    rw [Module.finrank_fintype_fun_eq_card]
    exact (Fintype.card_fin _).symm
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.restrictScalars K) hdim).mpr hsurj
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

end EvolutionPORC

namespace EvolutionPORC

open scoped BigOperators

/-- Chinese remainder decomposition of a cyclic module for a product of
pairwise-coprime factors. This applies to the distinct primary powers of a
cycle binomial. -/
noncomputable def cyclicQuotient_prod_equiv_pi {R ι : Type*} [CommRing R] [Fintype ι]
    (a : ι → R) (ha : Pairwise fun i j => IsCoprime (a i) (a j)) :
    CyclicQuotient R (∏ i, a i) ≃ₗ[R] ∀ i, CyclicQuotient R (a i) := by
  let I (i : ι) : Ideal R := Ideal.span ({a i} : Set R)
  have hI : Pairwise fun i j => IsCoprime (I i) (I j) := fun i j h =>
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (ha h)
  have hid : Ideal.span ({∏ i, a i} : Set R) = ⨅ i, I i := by
    rw [← Ideal.prod_span_singleton]
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp [I]
    · intro i _ j _ h
      exact hI h
  change (R ⧸ Ideal.span ({∏ i, a i} : Set R)) ≃ₗ[R] ∀ i, R ⧸ I i
  rw [hid]
  let e := Ideal.quotientInfRingEquivPiQuotient I hI
  refine { e.toEquiv with map_add' := e.map_add, map_smul' := ?_ }
  intro r x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

open Polynomial UniqueFactorizationMonoid

/-- The distinct monic irreducible factors, each indexed once. -/
noncomputable abbrev CyclicFactorIndex {K : Type*} [Field K] [DecidableEq K] (g : K[X]) :=
  ↥((normalizedFactors g).toFinset)


/-- A cyclic polynomial quotient splits into its principal primary factors. -/
noncomputable def cyclicQuotient_primaryProduct {K : Type*} [Field K] [DecidableEq K] {g : K[X]}
    (hg : g.Monic) :
    CyclicQuotient (Polynomial K) g ≃ₗ[K[X]]
      ∀ i : CyclicFactorIndex g,
        CyclicQuotient (Polynomial K) ((i : K[X]) ^ (normalizedFactors g).count (i : K[X])) := by
  classical
  let T := CyclicFactorIndex g
  let a (i : T) := (i : K[X]) ^ (normalizedFactors g).count (i : K[X])
  have hi (i : T) : Irreducible (i : K[X]) ∧ (i : K[X]).Monic ∧ (i : K[X]) ∣ g :=
    (Polynomial.mem_normalizedFactors_iff hg.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  have hcop : Pairwise fun i j : T => IsCoprime (a i) (a j) := by
    intro i j hij
    apply IsCoprime.pow
    rcases (hi i).1.isCoprime_or_dvd j.val with h | h
    · exact h
    · exact (hij (Subtype.ext (Polynomial.eq_of_monic_of_associated (hi i).2.1 (hi j).2.1
        (associated_of_dvd_dvd h ((hi i).1.dvd_symm (hi j).1 h))))).elim
  have hg' : (∏ i : T, a i) = g := by
    change (∏ i : ↥((normalizedFactors g).toFinset), (i : K[X]) ^ (normalizedFactors g).count (i : K[X])) = g
    rw [Finset.prod_coe_sort _ (fun x : K[X] => x ^ (normalizedFactors g).count x),
      ← Finset.prod_multiset_count]
    simpa only [hg.leadingCoeff, Polynomial.C_1, one_mul] using
      Polynomial.leadingCoeff_mul_prod_normalizedFactors g
  exact Eq.mp (congrArg (fun b : K[X] => CyclicQuotient (Polynomial K) b ≃ₗ[K[X]]
    ∀ i : T, CyclicQuotient (Polynomial K) (a i)) hg') (cyclicQuotient_prod_equiv_pi a hcop)
end EvolutionPORC

namespace EvolutionPORC

open scoped BigOperators

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- An entry of an endomorphism of a finite product of modules. -/
def endPiBlock (f : Module.End R (∀ i, M i)) (i j : ι) : M j →ₗ[R] M i :=
  (LinearMap.proj i).comp (f.comp (LinearMap.single R M j))

/-- Endomorphisms are exactly matrices of maps between the constituent modules. -/
noncomputable def endPiBlockEquiv :
    Module.End R (∀ i, M i) ≃ ((i j : ι) → M j →ₗ[R] M i) where
  toFun := endPiBlock
  invFun A := LinearMap.pi fun i => ∑ j, (A i j).comp (LinearMap.proj j)
  left_inv f := by
    apply LinearMap.ext
    intro x
    funext i
    simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    simp only [endPiBlock, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    rw [← Finset.sum_apply, ← map_sum, LinearMap.sum_single_apply]
  right_inv A := by
    funext i j
    apply LinearMap.ext
    intro x
    simp only [endPiBlock, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, map_zero]
    · simp

/-- Composition is multiplication of the block maps. -/
theorem endPiBlock_mul (f g : Module.End R (∀ i, M i)) (i j : ι) :
    endPiBlock (f * g) i j = ∑ k, (endPiBlock f i k).comp (endPiBlock g k j) := by
  ext x
  simp only [endPiBlock, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.single_apply, Module.End.mul_apply]
  rw [← Finset.sum_apply, ← map_sum, LinearMap.sum_single_apply]

/-- The size of the whole primary-block endomorphism ring. This counts all
endomorphisms, including the noninvertible ones. -/
theorem card_primaryEnd {K : Type*} [Field K] [Finite K]
    {f : Polynomial K} (hf : f.Monic) (length : ι → ℕ) :
    Nat.card (Module.End (Polynomial K) (∀ i, CyclicQuotient (Polynomial K) (f ^ length i))) =
      Nat.card K ^ (∑ i, ∑ j, f.natDegree * min (length j) (length i)) := by
  rw [Nat.card_congr endPiBlockEquiv, Nat.card_pi]
  simp only [Nat.card_pi, card_cyclicPrimaryHom hf, Finset.prod_pow_eq_pow_sum]

/-- An annihilator in a product is the product of the coordinate annihilators. -/
def piAnnihilatedEquiv (a : R) :
    {x : (∀ i, M i) // a • x = 0} ≃ (∀ i, {x : M i // a • x = 0}) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext (fun i => (x i).property)⟩
  left_inv x := by ext i; rfl
  right_inv x := by funext i; rfl

/-- Dimensions of all the annihilator layers determine the multiset of positive
primary lengths. -/
theorem primary_lengths_eq_of_minSums (s t : Multiset ℕ)
    (hs : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ t, 0 < a)
    (heq : ∀ k : ℕ, (s.map (min k)).sum = (t.map (min k)).sum) :
    s = t := by
  classical
  have hdifference (u : Multiset ℕ) (k : ℕ) :
      (u.map (min (k + 2))).sum + (u.map (min k)).sum + u.count (k + 1) =
        2 * (u.map (min (k + 1))).sum := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      have hh : min (k + 2) a + min k a + (if k + 1 = a then 1 else 0) =
          2 * min (k + 1) a := by
        split <;> omega
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
      omega
  ext a
  cases a with
  | zero =>
    have hs0 : 0 ∉ s := fun h => (hs 0 h).false
    have ht0 : 0 ∉ t := fun h => (ht 0 h).false
    simp [hs0, ht0]
  | succ k =>
    have hs' := hdifference s k
    have ht' := hdifference t k
    rw [heq (k + 2), heq k, heq (k + 1)] at hs'
    omega
end EvolutionPORC

namespace EvolutionPORC

open Polynomial

/-- Frobenius conjugacy detects exactly which spectral slots belong to the
same irreducible factor over the base field. -/
theorem finiteExtension_minpoly_eq_iff {K : Type*} [Field K] [Finite K]
    {p D : ℕ} [Fact p.Prime] [CharP K p] [NeZero D]
    (x y : FiniteField.Extension K p D) :
    minpoly K x = minpoly K y ↔
      ∃ i < D, x ^ (Nat.card K ^ i) = y := by
  constructor
  · intro h
    have hc : IsConjRoot K y x := h.symm
    obtain ⟨g, hg⟩ := hc.exists_algEquiv
    obtain ⟨i, hi, hgi⟩ := FiniteField.Extension.exists_frob_pow_eq K p D g
    exact ⟨i, hi, by simpa only [← hgi, FiniteField.Extension.frob_iterate_apply] using hg⟩
  · rintro ⟨i, _, rfl⟩
    have h := isConjRoot_of_algEquiv x (FiniteField.Extension.frob K p D ^ i)
    simpa only [isConjRoot_def, FiniteField.Extension.frob_iterate_apply] using h

/-- The cardinality of the Frobenius orbit is the irreducible factor degree. -/
theorem finiteExtension_minpoly_degree_eq {K : Type*} [Field K] [Finite K]
    {p D : ℕ} [Fact p.Prime] [CharP K p] [NeZero D] (x : FiniteField.Extension K p D) :
    (minpoly K x).natDegree =
      Nat.card (Set.range fun i : Fin D => x ^ (Nat.card K ^ (i : ℕ))) := by
  classical
  let E := FiniteField.Extension K p D
  have hN : Normal K E := inferInstance
  have hi : IsIntegral K x := hN.isIntegral x
  have hs : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  have heq : (minpoly K x).rootSet E =
      Set.range (fun i : Fin D => x ^ (Nat.card K ^ (i : ℕ))) := by
    ext y
    rw [(minpoly.monic hi).mem_rootSet, ← isConjRoot_iff_aeval_eq_zero hi, isConjRoot_def,
      finiteExtension_minpoly_eq_iff]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i, hi⟩, h⟩
    · rintro ⟨i, h⟩
      exact ⟨i, i.isLt, h⟩
  rw [← heq, Nat.card_eq_fintype_card]
  exact (Polynomial.card_rootSet_eq_natDegree hs (hN.splits x)).symm

end EvolutionPORC

namespace EvolutionPORC

open Polynomial

/-- In an extension, the equation x^(q-1) = 1 cuts out precisely the embedded
units of the finite base field of size q. -/
theorem mem_unitAlgebraMap_range_iff {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] (u : Eˣ) :
    u ∈ Set.range (Units.map (algebraMap K E).toMonoidHom) ↔
      u ^ (Nat.card K - 1) = 1 := by
  classical
  let := Fintype.ofFinite K
  constructor
  · rintro ⟨v, rfl⟩
    rw [← map_pow, ← Nat.card_units, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  · intro hu
    let q := Fintype.card K
    let f : K[X] := X ^ q - X
    have hq : 1 < q := Fintype.one_lt_card
    have hq' : q - 1 + 1 = q := by omega
    have f0 : f ≠ 0 := by
      intro hf
      have heq : (X : K[X]) ^ q = X := sub_eq_zero.mp hf
      have hdegrees := congrArg Polynomial.natDegree heq
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hdegrees
      exact (ne_of_gt hq) hdegrees
    have fs : f.Splits := by
      have h := (FiniteField.isSplittingField_sub K K).splits
      simpa [f, q] using h
    have hpow : (u : E) ^ (q - 1) = 1 := by
      exact congrArg Units.val (by simpa only [Nat.card_eq_fintype_card] using hu)
    have hz : (f.map (algebraMap K E)).IsRoot (u : E) := by
      simp only [f, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hq', pow_succ, hpow, one_mul, sub_self]
    have hmem := (Polynomial.mem_roots (Polynomial.map_ne_zero f0)).mpr hz
    rw [fs.roots_map] at hmem
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hmem
    have ha0 : a ≠ 0 := fun h => u.ne_zero (by simpa [h] using ha.symm)
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩

/-- A separable root-of-unity polynomial of degree at most the dimension
gives the required divisor of the extension's multiplicative group order. -/
theorem dvd_unitCard_of_splits_rootsOfUnity {E : Type*} [Field E] [Finite E]
    {m : ℕ} [NeZero m] (hs : ((X : E[X]) ^ m - C 1).Splits)
    (hsep : ((X : E[X]) ^ m - C 1).Separable) :
    m ∣ Nat.card Eˣ := by
  let f : E[X] := X ^ m - C 1
  have hf : f.natDegree = m := by
    change ((X : E[X]) ^ m - C 1).natDegree = m
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using (NeZero.pos m)
  have hcard : Nat.card {x // x ∈ nthRoots m (1 : E)} = m := by
    classical
    let e : {x // x ∈ nthRoots m (1 : E)} ≃ (f.rootSet E) :=
      Equiv.subtypeEquivRight fun x => by
        simp [f, Polynomial.nthRoots, Polynomial.rootSet_def, Polynomial.aroots_def]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ← hf]
    apply Polynomial.card_rootSet_eq_natDegree hsep
    simpa using hs
  have ht : Nat.card (rootsOfUnity m E) = m :=
    (Nat.card_congr (rootsOfUnityEquivNthRoots E m)).trans hcard
  exact ht ▸ Subgroup.card_subgroup_dvd_card (rootsOfUnity m E)

/-- The embedded base-field units are exactly the root fiber used for the
diagonal entries of a lifted monomial matrix. -/
noncomputable def baseUnitsEquivPowOne {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] :
    Kˣ ≃ {u : Eˣ // u ^ (Nat.card K - 1) = 1} := by
  let m := Units.map (algebraMap K E).toMonoidHom
  refine Equiv.ofBijective (fun x => ⟨m x, ?_⟩) ⟨?_, ?_⟩
  · exact (mem_unitAlgebraMap_range_iff (m x)).mp ⟨x, rfl⟩
  · intro x y h
    apply Units.ext
    apply (algebraMap K E).injective
    exact congrArg (fun z : {u : Eˣ // u ^ (Nat.card K - 1) = 1} => ((z.val : Eˣ) : E)) h
  · intro y
    obtain ⟨x, hx⟩ := (mem_unitAlgebraMap_range_iff y.val).mpr y.property
    exact ⟨x, Subtype.ext hx⟩

/-- The characteristic-power part of a cycle length is always coprime to the
order of the multiplicative group in a finite extension. -/
theorem characteristic_pow_coprime_unitCard {E : Type*} [Field E] [Finite E]
    {p : ℕ} [CharP E p] (hp : Nat.Prime p) (k : ℕ) :
    Nat.Coprime (p ^ k) (Nat.card Eˣ) := by
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd, Nat.card_units]
  intro h
  let := Fintype.ofFinite E
  obtain ⟨n, _, hn⟩ := FiniteField.card (K := E) p
  have hpQ : p ∣ Nat.card E := by
    rw [Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self _ n.pos.ne'
  have hh : Nat.card E - (Nat.card E - 1) = 1 := by
    have : 0 < Nat.card E := Nat.card_pos
    omega
  exact hp.not_dvd_one (hh ▸ Nat.dvd_sub hpQ h)
end EvolutionPORC

open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

open Matrix

private def permuteDiagonal (n : ℕ) (K : Type*) [Field K] :
    Equiv.Perm (Fin n) →* MulAut (Fin n → Kˣ) where
  toFun σ :=
    { toFun := fun d i => d (σ.symm i)
      invFun := fun d i => d (σ i)
      left_inv := by intro d; funext i; simp
      right_inv := by intro d; funext i; simp
      map_mul' := by intro d e; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro d
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro d
    rfl

/-- A permutation and a choice of nonzero row weights describe a monomial change of basis. -/
abbrev Monomial (n : ℕ) (K : Type*) [Field K] :=
  (Fin n → Kˣ) ⋊[permuteDiagonal n K] Equiv.Perm (Fin n)

variable {n : ℕ} {K : Type*} [Field K]

private abbrev Coordinate (n : ℕ) (K : Type*) := Fin n → K

private def monomialEquiv (g : Monomial n K) : Coordinate n K ≃ₗ[K] Coordinate n K where
  toFun x i := (g.left i : K) * x (g.right.symm i)
  invFun x i := ((g.left (g.right i))⁻¹ : Kˣ) * x (g.right i)
  left_inv x := by
    funext i
    change ↑((g.left (g.right i))⁻¹) *
      (↑(g.left (g.right i)) * x (g.right.symm (g.right i))) = x i
    rw [g.right.symm_apply_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  right_inv x := by
    funext i
    change ↑(g.left i) *
      (↑((g.left (g.right (g.right.symm i)))⁻¹) * x (g.right (g.right.symm i))) = x i
    rw [g.right.apply_symm_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]
  map_add' x y := by
    funext i
    exact mul_add _ _ _
  map_smul' c x := by
    funext i
    change (g.left i : K) * (c * x (g.right.symm i)) =
      c * ((g.left i : K) * x (g.right.symm i))
    exact mul_left_comm _ _ _

private def monomialLinear : Monomial n K →* LinearMap.GeneralLinearGroup K (Coordinate n K) where
  toFun g := LinearMap.GeneralLinearGroup.ofLinearEquiv (monomialEquiv g)
  map_one' := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    change (1 : K) * x i = x i
    exact one_mul _
  map_mul' g h := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    change ((g.left i * h.left (g.right.symm i) : Kˣ) : K) *
        x (h.right.symm (g.right.symm i)) =
      ↑(g.left i) * (↑(h.left (g.right.symm i)) * x (h.right.symm (g.right.symm i)))
    rw [Units.val_mul, mul_assoc]

/-- Realization of a monomial change of basis as an invertible matrix. -/
def monomialGL : Monomial n K →* Matrix.GeneralLinearGroup (Fin n) K :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp monomialLinear

/-- Square the nonzero entries of a monomial matrix, leaving its support fixed. -/
def monomialSquare : Monomial n K →* Monomial n K where
  toFun g := ⟨fun i => g.left i ^ 2, g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext i
      change (1 : Kˣ) ^ 2 = 1
      exact one_pow _
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · funext i
      change (g.left i * h.left (g.right.symm i)) ^ 2 =
        g.left i ^ 2 * h.left (g.right.symm i) ^ 2
      exact mul_pow _ _ _
    · rfl

theorem toLin_monomialGL_apply (g : Monomial n K) (x : Coordinate n K) (i : Fin n) :
    (Matrix.GeneralLinearGroup.toLin (monomialGL g)).toLinearEquiv x i =
      (g.left i : K) * x (g.right.symm i) := by
  simp only [monomialGL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rfl

/-- The (i,j) entry of a weighted permutation matrix. -/
theorem monomialGL_apply (g : Monomial n K) (i j : Fin n) :
    monomialGL g i j = if j = g.right.symm i then (g.left i : K) else 0 := by
  have h := toLin_monomialGL_apply g (Pi.single j (1 : K)) i
  change ((monomialGL g : Matrix (Fin n) (Fin n) K) *ᵥ (Pi.single j 1)) i = _ at h
  rw [Matrix.mulVec_single_one] at h
  simpa [Matrix.col_apply, Pi.single_apply, eq_comm] using h

/-- The change of natural basis acts on the structure matrix by a twisted conjugation. -/
instance monomialAction : MulAction (Monomial n K) (Matrix.GeneralLinearGroup (Fin n) K) where
  smul g A := monomialGL g * A * (monomialGL (monomialSquare g))⁻¹
  one_smul A := by
    change monomialGL 1 * A * (monomialGL (monomialSquare 1))⁻¹ = A
    simp only [map_one, inv_one, one_mul, mul_one]
  mul_smul g h A := by
    change monomialGL (g * h) * A * (monomialGL (monomialSquare (g * h)))⁻¹ =
      monomialGL g * (monomialGL h * A * (monomialGL (monomialSquare h))⁻¹) *
        (monomialGL (monomialSquare g))⁻¹
    simp only [map_mul, _root_.mul_inv_rev, mul_assoc]

/-- Perfect algebra law in the natural basis, with columns of A equal to squares. -/
def evolutionMul (A : Matrix.GeneralLinearGroup (Fin n) K) (x y : Coordinate n K) :
    Coordinate n K :=
  (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv (x * y)

/-- Isomorphism of two perfect evolution-algebra laws, including K-linearity. -/
def EvolutionIsomorphic (A B : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  ∃ f : Coordinate n K ≃ₗ[K] Coordinate n K,
    ∀ x y, f (evolutionMul A x y) = evolutionMul B (f x) (f y)

private def standard (i : Fin n) : Coordinate n K := Pi.single i 1

private theorem standard_apply (i j : Fin n) :
    (standard i : Coordinate n K) j = if j = i then 1 else 0 := by
  simp [standard, Pi.single_apply, eq_comm]

private theorem sum_standard (x : Coordinate n K) :
    ∑ j : Fin n, x j • (standard j : Coordinate n K) = x := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, standard_apply, mul_ite, mul_one,
    mul_zero]
  simp

private theorem equiv_monomial_of_basis_disjoint (f : Coordinate n K ≃ₗ[K] Coordinate n K)
    (hf : ∀ i j : Fin n, i ≠ j → f (standard i) * f (standard j) = 0) :
    ∃ g : Monomial n K, f = (Matrix.GeneralLinearGroup.toLin (monomialGL g)).toLinearEquiv := by
  classical
  have expand (x : Coordinate n K) :
      f x = ∑ j : Fin n, x j • f (standard j) := by
    conv_lhs => rw [← sum_standard x]
    rw [map_sum]
    simp
  have existsEntry (i : Fin n) : ∃ j : Fin n, f (standard j) i ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := f.surjective (standard i)
    have he := congrFun hx i
    rw [expand] at he
    simp [Finset.sum_apply, h, standard_apply] at he
  choose c hc using existsEntry
  have onlyEntry (i j : Fin n) (h : j ≠ c i) : f (standard j) i = 0 := by
    have hprod := congrFun (hf j (c i) h) i
    exact (mul_eq_zero.mp hprod).resolve_right (hc i)
  have cSurj : Function.Surjective c := by
    intro j
    by_contra! h
    have hfzero : f (standard j) = 0 := by
      funext i
      exact onlyEntry i j (Ne.symm (h i))
    have hstd : (standard j : Coordinate n K) = 0 := f.injective (hfzero.trans f.map_zero.symm)
    have hh := congrFun hstd j
    simp [standard_apply] at hh
  let τ := Equiv.ofBijective c ⟨Finite.injective_iff_surjective.mpr cSurj, cSurj⟩
  let g : Monomial n K := ⟨fun i => Units.mk0 (f (standard (c i)) i) (hc i), τ.symm⟩
  refine ⟨g, LinearEquiv.ext fun x => funext fun i => ?_⟩
  rw [toLin_monomialGL_apply, expand]
  change (∑ j : Fin n, x j • f (standard j)) i =
    f (standard (c i)) i * x (c i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single (c i)]
  · exact mul_comm _ _
  · intro j hj
    rw [onlyEntry i j hj, mul_zero]

private theorem monomial_preserves_prod (g : Monomial n K) (x y : Coordinate n K) :
    (Matrix.GeneralLinearGroup.toLin (monomialGL g)).toLinearEquiv x *
        (Matrix.GeneralLinearGroup.toLin (monomialGL g)).toLinearEquiv y =
      (Matrix.GeneralLinearGroup.toLin (monomialGL (monomialSquare g))).toLinearEquiv (x * y) := by
  funext i
  simp only [Pi.mul_apply, toLin_monomialGL_apply]
  change (↑(g.left i) * x (g.right.symm i)) * (↑(g.left i) * y (g.right.symm i)) =
    ((g.left i ^ 2 : Kˣ) : K) * (x (g.right.symm i) * y (g.right.symm i))
  rw [Units.val_pow_eq_pow_val, pow_two]
  ac_rfl

private theorem smul_eq_iff_intertwine (g : Monomial n K)
    (A B : Matrix.GeneralLinearGroup (Fin n) K) :
    g • A = B ↔ monomialGL g * A = B * monomialGL (monomialSquare g) := by
  change monomialGL g * A * (monomialGL (monomialSquare g))⁻¹ = B ↔ _
  exact mul_inv_eq_iff_eq_mul

/-- Linear isomorphism of the algebra laws is exactly the monomial orbit relation. -/
theorem evolutionIsomorphic_iff_monoOrbit (A B : Matrix.GeneralLinearGroup (Fin n) K) :
    EvolutionIsomorphic A B ↔ ∃ g : Monomial n K, g • A = B := by
  constructor
  · rintro ⟨f, hf⟩
    have orth (i j : Fin n) (h : i ≠ j) : f (standard i) * f (standard j) = 0 := by
      have hz : (standard i : Coordinate n K) * standard j = 0 := by
        funext k
        by_cases hk : k = i
        · subst k; simp [standard_apply, h]
        · simp [standard_apply, hk]
      have hh := hf (standard i) (standard j)
      unfold evolutionMul at hh
      rw [hz, map_zero, map_zero] at hh
      exact (Matrix.GeneralLinearGroup.toLin B).toLinearEquiv.injective
        (hh.symm.trans (map_zero _).symm)
    obtain ⟨g, rfl⟩ := equiv_monomial_of_basis_disjoint f orth
    refine ⟨g, (smul_eq_iff_intertwine g A B).mpr ?_⟩
    apply Matrix.GeneralLinearGroup.toLin.injective
    rw [map_mul, map_mul]
    apply Units.ext
    apply LinearMap.ext
    intro x
    have h := hf x 1
    unfold evolutionMul at h
    rw [monomial_preserves_prod, mul_one] at h
    exact h
  · rintro ⟨g, hg⟩
    let f := (Matrix.GeneralLinearGroup.toLin (monomialGL g)).toLinearEquiv
    refine ⟨f, fun x y => ?_⟩
    have h := congrArg Matrix.GeneralLinearGroup.toLin ((smul_eq_iff_intertwine g A B).mp hg)
    rw [map_mul, map_mul] at h
    unfold evolutionMul
    dsimp only [f]
    rw [monomial_preserves_prod]
    exact congrArg (fun u : LinearMap.GeneralLinearGroup K (Coordinate n K) =>
      u.toLinearEquiv (x * y)) h

private instance finiteMonomial [Finite K] : Finite (Monomial n K) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

noncomputable instance monomialFintype [Finite K] : Fintype (Monomial n K) :=
  Fintype.ofFinite _

/-- The order of the monomial group is n! times the number of row weight choices. -/
theorem card_monomial [Finite K] :
    Nat.card (Monomial n K) = (Nat.card K - 1) ^ n * n.factorial := by
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun,
    Nat.card_fin, Nat.card_units, hperm]

/-- The exact number of isomorphism classes, independent of any chosen enumeration. -/
noncomputable def evolutionClassCount (n : ℕ) (K : Type*) [Field K] : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel (Monomial n K) (Matrix.GeneralLinearGroup (Fin n) K)))

/-- The abstract isomorphism relation defines the same quotient as the monomial action. -/
def evolutionIsomorphismSetoid (n : ℕ) (K : Type*) [Field K] :
    Setoid (Matrix.GeneralLinearGroup (Fin n) K) := by
  let r := MulAction.orbitRel (Monomial n K) (Matrix.GeneralLinearGroup (Fin n) K)
  have hr (A B : Matrix.GeneralLinearGroup (Fin n) K) :
      EvolutionIsomorphic A B ↔ r A B := by
    rw [evolutionIsomorphic_iff_monoOrbit, ← MulAction.mem_orbit_iff]
    rw [← MulAction.orbitRel_apply]
    exact ⟨r.symm, r.symm⟩
  exact ⟨EvolutionIsomorphic, ⟨fun x => (hr x x).mpr (r.refl _),
    fun h => (hr _ _).mpr (r.symm ((hr _ _).mp h)),
    fun hab hbc => (hr _ _).mpr (r.trans ((hr _ _).mp hab) ((hr _ _).mp hbc))⟩⟩

theorem evolutionClassCount_eq_card_isomorphismClasses :
    evolutionClassCount n K = Nat.card (Quotient (evolutionIsomorphismSetoid n K)) := by
  unfold evolutionClassCount
  apply Nat.card_congr
  apply Quotient.congrRight
  intro A B
  change _ ↔ EvolutionIsomorphic A B
  rw [evolutionIsomorphic_iff_monoOrbit, ← MulAction.mem_orbit_iff,
    ← MulAction.orbitRel_apply]
  let r := MulAction.orbitRel (Monomial n K) (Matrix.GeneralLinearGroup (Fin n) K)
  exact ⟨r.symm, r.symm⟩

private theorem naturalLaw_eq_sum_squares
    {V : Type*} [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis (Fin n) K V)
    (hmixed : ∀ i j : Fin n, i ≠ j → μ (b i) (b j) = 0) (x y : V) :
    μ x y = ∑ i : Fin n, (b.equivFun x i * b.equivFun y i) • μ (b i) (b i) := by
  conv_lhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
  simp_rw [LinearMap.map_sum₂, map_sum, LinearMap.map_smul₂, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · exact (mul_smul _ _ _).symm
  · intro j hji
    simp [hmixed i j (Ne.symm hji)]

/-- Any finite-dimensional bilinear law with a natural basis whose squares
form a basis is represented by an invertible structure matrix. -/
theorem evolutionMul_represents_naturalLaw
    {V : Type*} [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (b squares : Module.Basis (Fin n) K V)
    (hmixed : ∀ i j : Fin n, i ≠ j → μ (b i) (b j) = 0)
    (hsquares : ∀ i : Fin n, squares i = μ (b i) (b i)) :
    ∃ A : Matrix.GeneralLinearGroup (Fin n) K, ∀ x y : V,
      b.equivFun (μ x y) = evolutionMul A (b.equivFun x) (b.equivFun y) := by
  let e := squares.equivFun.symm.trans b.equivFun
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e), fun x y => ?_⟩
  unfold evolutionMul
  rw [MulEquiv.apply_symm_apply]
  change b.equivFun (μ x y) = b.equivFun (squares.equivFun.symm (b.equivFun x * b.equivFun y))
  apply congrArg (fun z : V => b.equivFun z)
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Pi.mul_apply, hsquares]
  exact naturalLaw_eq_sum_squares μ b hmixed x y

/-- A perfect natural-basis law has an invertible coordinate presentation.
Here perfect means that all multiplication values span the vector space. -/
theorem evolutionMul_represents_perfectNaturalLaw
    {V : Type*} [AddCommGroup V] [Module K V]
    (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis (Fin n) K V)
    (hmixed : ∀ i j : Fin n, i ≠ j → μ (b i) (b j) = 0)
    (hperfect : Submodule.span K (Set.range fun x : V × V => μ x.1 x.2) = ⊤) :
    ∃ A : Matrix.GeneralLinearGroup (Fin n) K, ∀ x y : V,
      b.equivFun (μ x y) = evolutionMul A (b.equivFun x) (b.equivFun y) := by
  let z (i : Fin n) := μ (b i) (b i)
  have hzspan : ⊤ ≤ Submodule.span K (Set.range z) := by
    rw [← hperfect]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change μ x y ∈ Submodule.span K (Set.range z)
    rw [naturalLaw_eq_sum_squares μ b hmixed x y]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let sq := basisOfTopLeSpanOfCardEqFinrank z hzspan (Module.finrank_eq_card_basis b).symm
  apply evolutionMul_represents_naturalLaw μ b sq hmixed
  intro i
  change sq i = z i
  simp [sq]

/-- Two invertible operators admit an invertible intertwiner when they are similar. -/
def Intertwiner {H : Type*} [Group H] (p q : H) := {m : H // p * m = m * q}

private def fixedEquivIntertwiner (g : Monomial n K) :
    MulAction.fixedBy (Matrix.GeneralLinearGroup (Fin n) K) g ≃
      Intertwiner (monomialGL g) (monomialGL (monomialSquare g)) :=
  Equiv.subtypeEquivRight fun m => MulAction.mem_fixedBy.trans (smul_eq_iff_intertwine g m m)

/-- Burnside's sum, with each weight counting invertible intertwiners. -/
theorem evolutionClassCount_mul_card_monomial [Finite K] :
    evolutionClassCount n K * Nat.card (Monomial n K) =
      ∑ g : Monomial n K, Nat.card (Intertwiner (monomialGL g) (monomialGL (monomialSquare g))) := by
  classical
  let X := Matrix.GeneralLinearGroup (Fin n) K
  let G := Monomial n K
  let : Finite X := Finite.of_injective (fun x : X => x.val) Units.val_injective
  let (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  calc
    _ = ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
      simpa only [evolutionClassCount, Nat.card_eq_fintype_card] using
        (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_congr (fixedEquivIntertwiner g)

/-- A nonempty intertwiner set is a coset of the invertible centralizer. -/
def intertwinerEquivCentralizer {H : Type*} [Group H] {p q : H}
    (w : Intertwiner p q) : Intertwiner p q ≃ Intertwiner p p where
  toFun m := ⟨m.val * w.val⁻¹, by
    have hw : q * w.val⁻¹ = w.val⁻¹ * p := by
      calc
        q * w.val⁻¹ = w.val⁻¹ * (w.val * q) * w.val⁻¹ := by group
        _ = w.val⁻¹ * (p * w.val) * w.val⁻¹ := by rw [w.property]
        _ = w.val⁻¹ * p := by group
    calc
      p * (m.val * w.val⁻¹) = (p * m.val) * w.val⁻¹ := (mul_assoc _ _ _).symm
      _ = (m.val * q) * w.val⁻¹ := by rw [m.property]
      _ = (m.val * w.val⁻¹) * p := by rw [mul_assoc, hw, mul_assoc]⟩
  invFun m := ⟨m.val * w.val, by
    rw [← mul_assoc, m.property, mul_assoc, w.property, ← mul_assoc]⟩
  left_inv _ := by apply Subtype.ext; dsimp; group
  right_inv _ := by apply Subtype.ext; dsimp; group

/-- An invertible intertwiner exists exactly for conjugate operators. -/
theorem nonempty_intertwiner_iff_isConj {H : Type*} [Group H] (p q : H) :
    Nonempty (Intertwiner p q) ↔ IsConj q p := by
  rw [isConj_iff]
  constructor
  · rintro ⟨m⟩
    exact ⟨m.val, mul_inv_eq_iff_eq_mul.mpr m.property.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨⟨m, (mul_inv_eq_iff_eq_mul.mp hm).symm⟩⟩

open scoped Classical in
/-- Each Burnside weight is the invertible centralizer order in the
conjugate case and zero otherwise. -/
theorem card_intertwiner {H : Type*} [Group H] (p q : H) :
    Nat.card (Intertwiner p q) =
      if IsConj q p then Nat.card (Intertwiner p p) else 0 := by
  classical
  by_cases h : IsConj q p
  · rw [if_pos h]
    obtain ⟨m⟩ := (nonempty_intertwiner_iff_isConj p q).mpr h
    exact Nat.card_congr (intertwinerEquivCentralizer m)
  · have : IsEmpty (Intertwiner p q) :=
      not_nonempty_iff.mp fun hm => h ((nonempty_intertwiner_iff_isConj p q).mp hm)
    rw [if_neg h]
    exact Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty (Intertwiner p q)›)

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

variable {ι : Type*} [Fintype ι]

/-- One index for each orbit of a finite permutation, including singleton orbits. -/
abbrev CycleIndex (σ : Equiv.Perm ι) :=
  Quotient (Equiv.Perm.SameCycle.setoid σ)

noncomputable instance cycleIndexFintype (σ : Equiv.Perm ι) : Fintype (CycleIndex σ) :=
  Fintype.ofFinite _

abbrev cycleClass (σ : Equiv.Perm ι) (x : ι) : CycleIndex σ :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x

noncomputable def cycleRows (σ : Equiv.Perm ι) (c : CycleIndex σ) : Finset ι := by
  classical
  exact Finset.univ.filter fun x => cycleClass σ x = c

theorem mem_cycleRows (σ : Equiv.Perm ι) (c : CycleIndex σ) (x : ι) :
    x ∈ cycleRows σ c ↔ cycleClass σ x = c := by
  classical
  simp [cycleRows]

omit [Fintype ι] in
private theorem cycleClass_step (σ : Equiv.Perm ι) (x : ι) :
    cycleClass σ (σ x) = cycleClass σ x := by
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl σ x).apply_left

private theorem cycleIsCycleOn (σ : Equiv.Perm ι) (c : CycleIndex σ) :
    σ.IsCycleOn (cycleRows σ c : Set ι) := by
  constructor
  · apply σ.bijOn
    intro x
    change σ x ∈ cycleRows σ c ↔ x ∈ cycleRows σ c
    rw [mem_cycleRows, mem_cycleRows, cycleClass_step]
  · intro x hx y hy
    exact Quotient.exact (((mem_cycleRows σ c x).mp hx).trans
      ((mem_cycleRows σ c y).mp hy).symm)

private theorem cycleOut_mem (σ : Equiv.Perm ι) (c : CycleIndex σ) :
    c.out ∈ cycleRows σ c :=
  (mem_cycleRows σ c c.out).mpr (Quotient.out_eq c)

/-- The number of steps in a permutation cycle is its predlength plus one. -/
noncomputable def cyclePrelength (σ : Equiv.Perm ι) (c : CycleIndex σ) : ℕ :=
  (cycleRows σ c).card - 1

private theorem cyclePrelength_succ (σ : Equiv.Perm ι) (c : CycleIndex σ) :
    cyclePrelength σ c + 1 = (cycleRows σ c).card :=
  Nat.sub_add_cancel (Finset.card_pos.mpr ⟨c.out, cycleOut_mem σ c⟩)

theorem cyclePrelength_succ_le (σ : Equiv.Perm ι) (c : CycleIndex σ) :
    cyclePrelength σ c + 1 ≤ Fintype.card ι := by
  rw [cyclePrelength_succ]
  exact Finset.card_le_univ _

/-- Each cycle is enumerated in its cyclic order, starting at a representative. -/
noncomputable def cycleCoordinate (σ : Equiv.Perm ι) (c : CycleIndex σ) :
    Fin (cyclePrelength σ c + 1) ≃ {x : ι // cycleClass σ x = c} := by
  classical
  let f (i : Fin (cyclePrelength σ c + 1)) : {x : ι // cycleClass σ x = c} :=
    ⟨(σ ^ i.val) c.out, (mem_cycleRows σ c _).mp
      ((cycleIsCycleOn σ c).1.mapsTo.perm_pow _ (cycleOut_mem σ c))⟩
  have hc := cyclePrelength_succ σ c
  have hcycle := cycleIsCycleOn σ c
  have hout := cycleOut_mem σ c
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    have hmod := (hcycle.pow_apply_eq_pow_apply hout).mp (congrArg Subtype.val hab)
    unfold Nat.ModEq at hmod
    have ha : a.val < (cycleRows σ c).card := a.isLt.trans_le hc.le
    have hb : b.val < (cycleRows σ c).card := b.isLt.trans_le hc.le
    simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod
  · intro x
    obtain ⟨k, hk, he⟩ := hcycle.exists_pow_eq hout ((mem_cycleRows σ c x.val).mpr x.property)
    exact ⟨⟨k, hc.symm ▸ hk⟩, Subtype.ext he⟩

private theorem cycleCoordinate_val (σ : Equiv.Perm ι) (c : CycleIndex σ)
    (i : Fin (cyclePrelength σ c + 1)) :
    (cycleCoordinate σ c i).val = (σ ^ i.val) c.out := rfl

theorem cycleCoordinate_step (σ : Equiv.Perm ι) (c : CycleIndex σ)
    (i : Fin (cyclePrelength σ c + 1)) :
    (cycleCoordinate σ c (finRotate (cyclePrelength σ c + 1) i)).val =
      σ (cycleCoordinate σ c i).val := by
  rw [cycleCoordinate_val, cycleCoordinate_val]
  by_cases hi : i = Fin.last (cyclePrelength σ c)
  · subst i
    change (σ ^ ((finRotate (cyclePrelength σ c + 1)) (Fin.last (cyclePrelength σ c))).val)
        c.out = σ ((σ ^ cyclePrelength σ c) c.out)
    rw [show (finRotate (cyclePrelength σ c + 1)) (Fin.last (cyclePrelength σ c)) = 0
        from finRotate_last', Fin.val_zero, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', cyclePrelength_succ]
    exact ((cycleIsCycleOn σ c).pow_card_apply (cycleOut_mem σ c)).symm
  · rw [coe_finRotate_of_ne_last hi, pow_succ', Equiv.Perm.mul_apply]

/-- The domain of a finite permutation is the disjoint union of the indexed cycles. -/
noncomputable def cycleDecomposition (σ : Equiv.Perm ι) :
    (Σ c : CycleIndex σ, Fin (cyclePrelength σ c + 1)) ≃ ι :=
  (Equiv.sigmaCongrRight (cycleCoordinate σ)).trans (Equiv.sigmaFiberEquiv (cycleClass σ))

theorem cycleDecomposition_step (σ : Equiv.Perm ι) (c : CycleIndex σ)
    (i : Fin (cyclePrelength σ c + 1)) :
    cycleDecomposition σ ⟨c, finRotate (cyclePrelength σ c + 1) i⟩ =
      σ (cycleDecomposition σ ⟨c, i⟩) :=
  cycleCoordinate_step σ c i

/-- Moving backward in a cycle has the same effect before or after reindexing. -/
theorem cycleDecomposition_symm_step (σ : Equiv.Perm ι) (c : CycleIndex σ)
    (i : Fin (cyclePrelength σ c + 1)) :
    σ.symm (cycleDecomposition σ ⟨c, i⟩) =
      cycleDecomposition σ ⟨c, (finRotate (cyclePrelength σ c + 1)).symm i⟩ := by
  apply σ.injective
  rw [σ.apply_symm_apply, ← cycleDecomposition_step,
    (finRotate (cyclePrelength σ c + 1)).apply_symm_apply]

/-- Linear coordinates on the product of the cyclic coordinate blocks. -/
noncomputable def cycleFunctionDecomposition (σ : Equiv.Perm ι) (K : Type*) [Field K] :
    (ι → K) ≃ₗ[K] (∀ c : CycleIndex σ, Fin (cyclePrelength σ c + 1) → K) where
  toFun x c i := x (cycleDecomposition σ ⟨c, i⟩)
  invFun x i :=
    let k := (cycleDecomposition σ).symm i
    x k.1 k.2
  left_inv x := by
    funext i
    change x (cycleDecomposition σ ((cycleDecomposition σ).symm i)) = x i
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    funext c i
    change (fun k : (Σ c : CycleIndex σ, Fin (cyclePrelength σ c + 1)) => x k.1 k.2)
      ((cycleDecomposition σ).symm (cycleDecomposition σ ⟨c, i⟩)) = x c i
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A monomial endomorphism acts independently within each cycle block.
The weight on the edge entering coordinate i is the original row weight. -/
theorem cycleFunctionDecomposition_weightedShift (σ : Equiv.Perm ι)
    {K : Type*} [Field K] (w x : ι → K) (c : CycleIndex σ)
    (i : Fin (cyclePrelength σ c + 1)) :
    cycleFunctionDecomposition σ K (fun j => w j * x (σ.symm j)) c i =
      w (cycleDecomposition σ ⟨c, i⟩) *
        cycleFunctionDecomposition σ K x c ((finRotate (cyclePrelength σ c + 1)).symm i) := by
  change w (cycleDecomposition σ ⟨c, i⟩) * x (σ.symm (cycleDecomposition σ ⟨c, i⟩)) =
    w (cycleDecomposition σ ⟨c, i⟩) *
      x (cycleDecomposition σ ⟨c, (finRotate (cyclePrelength σ c + 1)).symm i⟩)
  rw [cycleDecomposition_symm_step]

end PerfectEvolutionAlgebrasPORC

open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

variable (E : Type*) [Field E] [Finite E]

omit [Finite E] in
/-- A split power polynomial with nonzero constant parameter supplies a
nonempty unit-valued power fibre. -/
theorem unitPowerFiber_nonempty_of_splits (k : ℕ) (hk : 0 < k) (a : Eˣ)
    (hs : (Polynomial.X ^ k - Polynomial.C (a : E)).Splits) :
    Nonempty {z : Eˣ // z ^ k = a} := by
  have hdeg : (Polynomial.X ^ k - Polynomial.C (a : E)).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact hk.ne'
  obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero hdeg
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hz
  have hzne : z ≠ 0 := by
    intro h
    rw [h, zero_pow hk.ne'] at hz
    exact a.ne_zero hz.symm
  exact ⟨⟨Units.mk0 z hzne, Units.ext hz⟩⟩

/-- A power-equation fibre in a finite field has the cardinality of the
corresponding subgroup of roots of unity whenever the fibre is nonempty. -/
theorem card_unitPowerFiber (k : ℕ) (a : Eˣ) (w : {z : Eˣ // z ^ k = a}) :
    Nat.card {z : Eˣ // z ^ k = a} = (Nat.card E - 1).gcd k := by
  let f : Eˣ →* Eˣ := powMonoidHom k
  have h : f w.val = a := w.property
  let e : {z : Eˣ // z ^ k = a} ≃ f ⁻¹' {f w.val} :=
    Equiv.subtypeEquivRight fun z => by simp [h, f]
  rw [Nat.card_congr (e.trans (f.fiberEquivKer w.val))]
  change Nat.card (powMonoidHom (α := Eˣ) k).ker = (Nat.card E - 1).gcd k
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units]

/-- The prime-to-characteristic factor gives the number of distinct lifts. -/
theorem card_unitPowerFiber_of_coprime (c m : ℕ) (a : Eˣ)
    (w : {z : Eˣ // z ^ (c * m) = a})
    (hc : Nat.Coprime c (Nat.card E - 1)) (hm : m ∣ Nat.card E - 1) :
    Nat.card {z : Eˣ // z ^ (c * m) = a} = m := by
  rw [card_unitPowerFiber E (c * m) a w, Nat.gcd_comm,
    Nat.gcd_mul_of_coprime_of_dvd hc hm]

theorem exists_primitiveRoot_of_dvd (h : ℕ) (hh : h ≠ 0)
    (hdvd : h ∣ Nat.card E - 1) : ∃ ζ : E, IsPrimitiveRoot ζ h := by
  let : NeZero h := ⟨hh⟩
  apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
  rw [rootsOfUnity_eq_ker, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_eq_right hdvd]

theorem card_primitiveRootFiber (h : ℕ) (hh : h ≠ 0) (hdvd : h ∣ Nat.card E - 1) :
    Nat.card {ζ : E // IsPrimitiveRoot ζ h} = h.totient := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_dvd E h hh hdvd
  calc
    Nat.card {ζ : E // IsPrimitiveRoot ζ h} = Nat.card {ζ : E // ζ ∈ primitiveRoots h E} :=
      Nat.card_congr
        (Equiv.subtypeEquivRight fun _ => (mem_primitiveRoots (Nat.pos_of_ne_zero hh)).symm)
    _ = (primitiveRoots h E).card := Nat.card_eq_finsetCard _
    _ = h.totient := hζ.card_primitiveRoots

/-- For fixed cycle products, the simultaneous lift count is a product of
the individual root counts and the number of choices of a primitive root. -/
theorem card_simultaneousRootFibers {J : Type*} [Fintype J]
    (c m : J → ℕ) (a : J → Eˣ) (w : ∀ j, {z : Eˣ // z ^ (c j * m j) = a j})
    (hc : ∀ j, Nat.Coprime (c j) (Nat.card E - 1)) (hm : ∀ j, m j ∣ Nat.card E - 1)
    (h : ℕ) (hh : h ≠ 0) (hdvd : h ∣ Nat.card E - 1) :
    Nat.card ({ζ : E // IsPrimitiveRoot ζ h} × (∀ j, {z : Eˣ // z ^ (c j * m j) = a j})) =
      h.totient * ∏ j, m j := by
  rw [Nat.card_prod, card_primitiveRootFiber E h hh hdvd, Nat.card_pi]
  congr 1
  exact Finset.prod_congr rfl fun j _ =>
    card_unitPowerFiber_of_coprime E (c j) (m j) (a j) (w j) (hc j) (hm j)

/-- Enlarging a weighted finite sum by a constant number of choices per
weight multiplies the sum by that fibre size. -/
theorem sum_with_constFibers {A L R : Type*} [Fintype A] [Fintype L] [Semiring R]
    (f : L → A) (w : A → R) (c : ℕ)
    (hc : ∀ a, Nat.card {x : L // f x = a} = c) :
    (∑ x : L, w (f x)) = (c : R) * ∑ a : A, w a := by
  classical
  let (a : A) : Fintype {x : L // f x = a} := Fintype.ofFinite _
  let e := Equiv.sigmaFiberEquiv f
  calc
    _ = ∑ x : (Σ a : A, {x : L // f x = a}), w x.1 := by
      apply (Fintype.sum_equiv e _ _ ?_).symm
      intro x
      exact congrArg w x.2.property.symm
    _ = ∑ a : A, (c : R) * w a := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      change (∑ y : {x : L // f x = a}, w a) = (c : R) * w a
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hc, nsmul_eq_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

end PerfectEvolutionAlgebrasPORC

open Polynomial

namespace PerfectEvolutionAlgebrasPORC

variable {n : ℕ} {K : Type*} [Field K]

/-- The linear map induced by the weighted permutation matrix. -/
abbrev monomialEnd (g : Monomial n K) : Module.End K (Fin n → K) :=
  (Matrix.GeneralLinearGroup.toLin (monomialGL g)).val

/-- In directed cycle coordinates the weight of the edge out of j is the
row weight of its successor. -/
noncomputable def monomialCycleWeight (g : Monomial n K) (c : CycleIndex g.right)
    (j : Fin (cyclePrelength g.right c + 1)) : K :=
  g.left (cycleDecomposition g.right ⟨c, finRotate (cyclePrelength g.right c + 1) j⟩)

theorem monomialCycleWeight_ne_zero (g : Monomial n K) (c : CycleIndex g.right)
    (j : Fin (cyclePrelength g.right c + 1)) :
    monomialCycleWeight g c j ≠ 0 :=
  Units.ne_zero _

theorem monomialCycleWeight_square (g : Monomial n K) (c : CycleIndex g.right)
    (j : Fin (cyclePrelength g.right c + 1)) :
    monomialCycleWeight (monomialSquare g) c j = monomialCycleWeight g c j ^ 2 :=
  rfl

/-- Intertwining two linear endomorphisms is exactly linearity over the
corresponding polynomial modules. -/
noncomputable def aevalEquivOfIntertwining
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (S : Module.End K V) (T : Module.End K W) (e : V ≃ₗ[K] W)
    (h : ∀ x, e (S x) = T (e x)) : Module.AEval' S ≃ₗ[K[X]] Module.AEval' T := by
  refine LinearEquiv.ofAEval S (e.trans (Module.AEval'.of T)) ?_
  intro x
  change Module.AEval'.of T (e (S x)) = (X : K[X]) • Module.AEval'.of T (e x)
  rw [Module.AEval'.X_smul_of, h]

/-- As a polynomial module, an arbitrary monomial matrix is the product of
the weighted cyclic modules on the cycles of its actual permutation. -/
noncomputable def monomialAEvalDecomposition (g : Monomial n K) :
    Module.AEval' (monomialEnd g) ≃ₗ[K[X]]
      (∀ c : CycleIndex g.right, Module.AEval' (EvolutionPORC.weightedCycle (monomialCycleWeight g c))) := by
  let C := CycleIndex g.right
  let T (c : C) := EvolutionPORC.weightedCycle (monomialCycleWeight g c)
  let e := (cycleFunctionDecomposition g.right K).trans
    (LinearEquiv.piCongrRight fun c : C => Module.AEval'.of (T c))
  refine LinearEquiv.ofAEval (monomialEnd g) e ?_
  intro x
  funext c
  change Module.AEval'.of (T c) (cycleFunctionDecomposition g.right K (monomialEnd g x) c) =
    (X : K[X]) • Module.AEval'.of (T c) (cycleFunctionDecomposition g.right K x c)
  rw [Module.AEval'.X_smul_of]
  apply congrArg (Module.AEval'.of (T c))
  funext i
  change (Matrix.GeneralLinearGroup.toLin (monomialGL g)).toLinearEquiv x
      (cycleDecomposition g.right ⟨c, i⟩) =
    monomialCycleWeight g c ((finRotate (cyclePrelength g.right c + 1)).symm i) *
      x (cycleDecomposition g.right ⟨c, (finRotate (cyclePrelength g.right c + 1)).symm i⟩)
  rw [toLin_monomialGL_apply, cycleDecomposition_symm_step]
  unfold monomialCycleWeight
  rw [Equiv.apply_symm_apply]

/-- The polynomial-linear equivalence evaluates to the original linear map
in vector-space coordinates. -/
theorem aevalEquivOfIntertwining_apply
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (S : Module.End K V) (T : Module.End K W) (e : V ≃ₗ[K] W)
    (h : ∀ x, e (S x) = T (e x)) (x : Module.AEval' S) :
    aevalEquivOfIntertwining S T e h x =
      Module.AEval'.of T (e ((Module.AEval'.of S).symm x)) :=
  rfl

/-- The linear map attached to an invertible matrix in the standard basis. -/
abbrev matrixEnd (p : Matrix.GeneralLinearGroup (Fin n) K) : Module.End K (Fin n → K) :=
  (Matrix.GeneralLinearGroup.toLin p).val

private noncomputable def intertwinerToPolynomialEquiv
    {p q : Matrix.GeneralLinearGroup (Fin n) K} (m : Intertwiner p q) :
    Module.AEval' (matrixEnd q) ≃ₗ[K[X]] Module.AEval' (matrixEnd p) := by
  let f := (Matrix.GeneralLinearGroup.toLin m.val).toLinearEquiv
  refine aevalEquivOfIntertwining (matrixEnd q) (matrixEnd p) f (fun x => ?_)
  have h := congrArg Matrix.GeneralLinearGroup.toLin m.property
  rw [map_mul, map_mul] at h
  exact (congrArg (fun u : LinearMap.GeneralLinearGroup K (Fin n → K) => u.val x) h).symm

private noncomputable def polynomialEquivToVectorEquiv
    {p q : Matrix.GeneralLinearGroup (Fin n) K}
    (e : Module.AEval' (matrixEnd q) ≃ₗ[K[X]] Module.AEval' (matrixEnd p)) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  (Module.AEval'.of (matrixEnd q)).trans
    ((e.restrictScalars K).trans (Module.AEval'.of (matrixEnd p)).symm)

private noncomputable def polynomialEquivToIntertwiner
    {p q : Matrix.GeneralLinearGroup (Fin n) K}
    (e : Module.AEval' (matrixEnd q) ≃ₗ[K[X]] Module.AEval' (matrixEnd p)) :
    Intertwiner p q := by
  let D := polynomialEquivToVectorEquiv e
  let m := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv D)
  refine ⟨m, ?_⟩
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul]
  dsimp only [m]
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  apply LinearMap.ext
  intro x
  have h := e.map_smul (X : K[X]) (Module.AEval'.of (matrixEnd q) x)
  rw [Module.AEval'.X_smul_of] at h
  have h' := congrArg (Module.AEval'.of (matrixEnd p)).symm h
  rw [Module.AEval'.of_symm_X_smul] at h'
  exact h'.symm

/-- Invertible intertwiners are exactly the isomorphisms of the associated
polynomial modules. This also identifies each centralizer order with a
polynomial-module automorphism count. -/
noncomputable def intertwinerEquivPolynomialEquiv
    (p q : Matrix.GeneralLinearGroup (Fin n) K) :
    Intertwiner p q ≃
      (Module.AEval' (matrixEnd q) ≃ₗ[K[X]] Module.AEval' (matrixEnd p)) where
  toFun := intertwinerToPolynomialEquiv
  invFun := polynomialEquivToIntertwiner
  left_inv m := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.toLin.injective
    change Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv
        (polynomialEquivToVectorEquiv (intertwinerToPolynomialEquiv m)))) =
      Matrix.GeneralLinearGroup.toLin m.val
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    apply LinearMap.ext
    intro x
    change (Module.AEval'.of (matrixEnd p)).symm
      (Module.AEval'.of (matrixEnd p) ((Matrix.GeneralLinearGroup.toLin m.val).toLinearEquiv
        ((Module.AEval'.of (matrixEnd q)).symm (Module.AEval'.of (matrixEnd q) x)))) = _
    (simp only [LinearEquiv.symm_apply_apply]; rfl)
  right_inv e := by
    apply LinearEquiv.ext
    intro z
    change Module.AEval'.of (matrixEnd p)
      ((Matrix.GeneralLinearGroup.toLin (polynomialEquivToIntertwiner e).val).toLinearEquiv
        ((Module.AEval'.of (matrixEnd q)).symm z)) = e z
    rw [show Matrix.GeneralLinearGroup.toLin (polynomialEquivToIntertwiner e).val =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (polynomialEquivToVectorEquiv e) by
      change Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.toLin.symm _) = _
      rw [MulEquiv.apply_symm_apply]]
    change Module.AEval'.of (matrixEnd p) ((Module.AEval'.of (matrixEnd p)).symm
      (e (Module.AEval'.of (matrixEnd q) ((Module.AEval'.of (matrixEnd q)).symm z)))) = e z
    simp only [LinearEquiv.apply_symm_apply]

end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

variable {n : ℕ} {K : Type*} [Field K]

/-- Product of the nonzero weights on one cycle. -/
noncomputable def monomialCycleProduct (g : Monomial n K) (c : CycleIndex g.right) : K :=
  ∏ j, monomialCycleWeight g c j

theorem monomialCycleProduct_ne_zero (g : Monomial n K) (c : CycleIndex g.right) :
    monomialCycleProduct g c ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => monomialCycleWeight_ne_zero g c j

theorem monomialCycleProduct_square (g : Monomial n K) (c : CycleIndex g.right) :
    monomialCycleProduct (monomialSquare g) c = monomialCycleProduct g c ^ 2 := by
  change (∏ j : Fin (cyclePrelength g.right c + 1),
    monomialCycleWeight (monomialSquare g) c j) = _
  calc
    _ = ∏ j : Fin (cyclePrelength g.right c + 1), monomialCycleWeight g c j ^ 2 := by
      apply Finset.prod_congr rfl
      exact fun j _ => monomialCycleWeight_square g c j
    _ = _ := Finset.prod_pow _ _ _

/-- The unit-valued product of the row weights of a permutation cycle. -/
noncomputable def monomialCycleProductUnit (g : Monomial n K) (c : CycleIndex g.right) : Kˣ :=
  ∏ i ∈ cycleRows g.right c, g.left i

theorem monomialCycleProduct_eq_coe_unit (g : Monomial n K) (c : CycleIndex g.right) :
    monomialCycleProduct g c = (monomialCycleProductUnit g c : K) := by
  let e : Fin (cyclePrelength g.right c + 1) ≃ cycleRows g.right c :=
    (finRotate (cyclePrelength g.right c + 1)).trans
      ((cycleCoordinate g.right c).trans (Equiv.subtypeEquivRight (fun i =>
        (mem_cycleRows g.right c i).symm)))
  unfold monomialCycleProduct monomialCycleProductUnit
  have hcast : (↑(∏ i ∈ cycleRows g.right c, g.left i) : K) =
      ∏ i ∈ cycleRows g.right c, (g.left i : K) :=
    map_prod (Units.coeHom K) (fun i => g.left i) (cycleRows g.right c)
  rw [hcast, ← Finset.prod_coe_sort (cycleRows g.right c) (fun i => (g.left i : K))]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- The polynomial module of any monomial matrix has the cycle-by-cycle
cyclic quotient presentation dictated by its permutation and weights. -/
noncomputable def monomialAEvalCyclicQuotients (g : Monomial n K) :
    Module.AEval' (monomialEnd g) ≃ₗ[K[X]]
      (∀ c : CycleIndex g.right, EvolutionPORC.CyclicQuotient K[X]
        (X ^ (cyclePrelength g.right c + 1) - C (monomialCycleProduct g c))) := by
  classical
  refine (monomialAEvalDecomposition g).trans (LinearEquiv.piCongrRight fun c => ?_)
  let w := monomialCycleWeight g c
  let a := monomialCycleProduct g c
  let S := EvolutionPORC.weightedCycle (EvolutionPORC.reducedWeight (n := cyclePrelength g.right c) a)
  let T := EvolutionPORC.weightedCycle w
  have hnorm := EvolutionPORC.weightedCycle_normalizes w (monomialCycleWeight_ne_zero g c)
  let D := Classical.choose hnorm
  have hD := Classical.choose_spec hnorm
  exact (aevalEquivOfIntertwining S T D (fun x => (hD x).symm)).symm.trans
    (EvolutionPORC.reducedCycle_equiv_cyclicQuotient (n := cyclePrelength g.right c) a).symm

/-- The explicit product of cycle quotient modules associated to a monomial matrix. -/
abbrev MonomialCycleModule (g : Monomial n K) :=
  ∀ c : CycleIndex g.right, EvolutionPORC.CyclicQuotient K[X]
    (X ^ (cyclePrelength g.right c + 1) - C (monomialCycleProduct g c))

private def transportLinearEquiv
    {R V W V' W' : Type*} [Semiring R]
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid V'] [AddCommMonoid W']
    [Module R V] [Module R W] [Module R V'] [Module R W']
    (ev : V ≃ₗ[R] V') (ew : W ≃ₗ[R] W') : (V ≃ₗ[R] W) ≃ (V' ≃ₗ[R] W') where
  toFun f := ev.symm.trans (f.trans ew)
  invFun f := ev.trans (f.trans ew.symm)
  left_inv f := by
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  right_inv f := by
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- Burnside intertwiners can be counted using the explicit cycle quotient modules. -/
noncomputable def intertwinerEquivMonomialCycleModule (g h : Monomial n K) :
    Intertwiner (monomialGL g) (monomialGL h) ≃
      (MonomialCycleModule h ≃ₗ[K[X]] MonomialCycleModule g) :=
  (intertwinerEquivPolynomialEquiv (monomialGL g) (monomialGL h)).trans
    (transportLinearEquiv (monomialAEvalCyclicQuotients h) (monomialAEvalCyclicQuotients g))

end PerfectEvolutionAlgebrasPORC

open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

/-- Linear maps between modules killed by coprime scalars vanish. -/
theorem linearMap_eq_zero_of_coprime_annihilators
    {R S T : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    [AddCommGroup T] [Module R T] {a b : R} (hc : IsCoprime a b)
    (ha : ∀ x : S, a • x = 0) (hb : ∀ y : T, b • y = 0) (L : S →ₗ[R] T) :
    L = 0 := by
  ext x
  change L x = 0
  obtain ⟨u, v, huv⟩ := hc
  have hax : a • L x = 0 := by rw [← L.map_smul, ha, map_zero]
  calc
    L x = (1 : R) • L x := (one_smul _ _).symm
    _ = (u * a + v * b) • L x := by rw [huv]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, hax, hb, smul_zero, smul_zero, zero_add]

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

private def endDiagonal (u : Module.End R (∀ i, M i)) (i : ι) : Module.End R (M i) :=
  (LinearMap.proj i).comp (u.comp (LinearMap.single R M i))

private def combineDiagonal (u : ∀ i, Module.End R (M i)) : Module.End R (∀ i, M i) :=
  LinearMap.pi fun i => (u i).comp (LinearMap.proj i)

private theorem endDiagonal_all_coordinates
    (hzero : ∀ i j, i ≠ j → ∀ L : M i →ₗ[R] M j, L = 0)
    (u : Module.End R (∀ i, M i)) (x : ∀ i, M i) (i : ι) :
    u x i = endDiagonal M u i (x i) := by
  conv_lhs => rw [← LinearMap.sum_single_apply M x]
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single i]
  · rfl
  · intro j hji
    let L : M j →ₗ[R] M i := (LinearMap.proj i).comp (u.comp (LinearMap.single R M j))
    exact congrArg (fun f : M j →ₗ[R] M i => f (x j)) (hzero j i hji L)

/-- A finite product with zero off-diagonal homomorphisms has a
componentwise endomorphism ring. -/
def endRingEquivProduct
    (hzero : ∀ i j, i ≠ j → ∀ L : M i →ₗ[R] M j, L = 0) :
    Module.End R (∀ i, M i) ≃+* (∀ i, Module.End R (M i)) where
  toFun := endDiagonal M
  invFun := combineDiagonal M
  left_inv u := by
    apply LinearMap.ext
    intro x
    funext i
    exact (endDiagonal_all_coordinates M hzero u x i).symm
  right_inv u := by
    funext i
    apply LinearMap.ext
    intro x
    change u i (Pi.single i x i) = u i x
    rw [Pi.single_eq_same]
  map_add' u v := by
    funext i
    apply LinearMap.ext
    intro x
    rfl
  map_mul' u v := by
    funext i
    apply LinearMap.ext
    intro x
    change u (v (Pi.single i x)) i = (endDiagonal M u i) ((endDiagonal M v i) x)
    rw [endDiagonal_all_coordinates M hzero u, endDiagonal_all_coordinates M hzero v,
      Pi.single_eq_same]

/-- Pairwise-coprime annihilators supply the finite-product endomorphism
ring equivalence for a decomposition into primary parts. -/
def endRingEquivProductOfCoprimeAnnihilators (ann : ι → R)
    (hc : ∀ i j, i ≠ j → IsCoprime (ann i) (ann j))
    (ha : ∀ i (x : M i), ann i • x = 0) :
    Module.End R (∀ i, M i) ≃+* (∀ i, Module.End R (M i)) :=
  endRingEquivProduct M fun i j hij L =>
    linearMap_eq_zero_of_coprime_annihilators (hc i j hij) (ha i) (ha j) L

/-- The order of the automorphism group of pairwise coprime primary
parts is the product of their automorphism group orders. -/
theorem card_units_end_product_of_coprime_annihilators (ann : ι → R)
    (hc : ∀ i j, i ≠ j → IsCoprime (ann i) (ann j))
    (ha : ∀ i (x : M i), ann i • x = 0) :
    Nat.card (Module.End R (∀ i, M i))ˣ = ∏ i, Nat.card (Module.End R (M i))ˣ := by
  let e := endRingEquivProductOfCoprimeAnnihilators M ann hc ha
  exact (Nat.card_congr ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).toEquiv).trans
    Nat.card_pi

end PerfectEvolutionAlgebrasPORC

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

variable {K C : Type*} [Field K] [DecidableEq K] [Fintype C]

/-- The finite union of the distinct normalized factors of all cycle polynomials. -/
noncomputable def primaryFactorUnion (g : C → K[X]) : Finset K[X] :=
  Finset.univ.biUnion fun c => (normalizedFactors (g c)).toFinset

abbrev PrimaryFactorTotalIndex (g : C → K[X]) := ↥(primaryFactorUnion g)

/-- The cycles contributing a primary block with irreducible factor f. -/
abbrev PrimaryFactorCycles (g : C → K[X]) (f : PrimaryFactorTotalIndex g) :=
  {c : C // (f : K[X]) ∈ (normalizedFactors (g c)).toFinset}

/-- The product of the primary blocks over a single irreducible factor. -/
abbrev GroupedPrimaryFamily (g : C → K[X]) (f : PrimaryFactorTotalIndex g) :=
  ∀ c : PrimaryFactorCycles g f,
    EvolutionPORC.CyclicQuotient K[X] ((f : K[X]) ^ (normalizedFactors (g c.val)).count f.val)

private noncomputable def swapPrimaryFactors (g : C → K[X]) :
    (Σ c : C, EvolutionPORC.CyclicFactorIndex (g c)) ≃
      (Σ f : PrimaryFactorTotalIndex g, PrimaryFactorCycles g f) where
  toFun x := ⟨⟨x.2.val, Finset.mem_biUnion.mpr
    ⟨x.1, Finset.mem_univ _, x.2.property⟩⟩, ⟨x.1, x.2.property⟩⟩
  invFun x := ⟨x.2.val, ⟨x.1.val, x.2.property⟩⟩
  left_inv := by rintro ⟨c, f⟩; rfl
  right_inv := by rintro ⟨f, c⟩; rfl

/-- Group the individual cycle factors by their common monic irreducible,
with one summand for every occurrence in a distinct cycle. -/
noncomputable def cyclicProductGroupPrimaryFactors (g : C → K[X])
    (hg : ∀ c, (g c).Monic) :
    (∀ c : C, EvolutionPORC.CyclicQuotient K[X] (g c)) ≃ₗ[K[X]]
      (∀ f : PrimaryFactorTotalIndex g, GroupedPrimaryFamily g f) := by
  let before (c : C) (f : EvolutionPORC.CyclicFactorIndex (g c)) :=
    EvolutionPORC.CyclicQuotient K[X] ((f : K[X]) ^ (normalizedFactors (g c)).count f.val)
  let after (f : PrimaryFactorTotalIndex g) (c : PrimaryFactorCycles g f) :=
    EvolutionPORC.CyclicQuotient K[X] ((f : K[X]) ^ (normalizedFactors (g c.val)).count f.val)
  let e := swapPrimaryFactors g
  let pivot := LinearEquiv.piCongrLeft K[X] (fun p : Σ f : PrimaryFactorTotalIndex g,
    PrimaryFactorCycles g f => after p.1 p.2) e
  exact (LinearEquiv.piCongrRight (fun c : C => EvolutionPORC.cyclicQuotient_primaryProduct (hg c))).trans
    ((LinearEquiv.piCurry K[X] before).symm.trans
      (pivot.trans (LinearEquiv.piCurry K[X] after)))

theorem groupedPrimaryFactor_irreducible_monic (g : C → K[X]) (hg : ∀ c, (g c).Monic)
    (f : PrimaryFactorTotalIndex g) : Irreducible (f : K[X]) ∧ (f : K[X]).Monic := by
  obtain ⟨c, _, hf⟩ := Finset.mem_biUnion.mp f.property
  have h := (Polynomial.mem_normalizedFactors_iff (hg c).ne_zero).mp (Multiset.mem_toFinset.mp hf)
  exact ⟨h.1, h.2.1⟩

theorem groupedPrimaryFactor_isCoprime (g : C → K[X]) (hg : ∀ c, (g c).Monic)
    {f g' : PrimaryFactorTotalIndex g} (hfg : f ≠ g') : IsCoprime (f : K[X]) (g' : K[X]) := by
  obtain ⟨hf, hfmonic⟩ := groupedPrimaryFactor_irreducible_monic g hg f
  obtain ⟨hg', hg'monic⟩ := groupedPrimaryFactor_irreducible_monic g hg g'
  rcases hf.isCoprime_or_dvd g'.val with h | h
  · exact h
  · exact (hfg (Subtype.ext (Polynomial.eq_of_monic_of_associated hfmonic hg'monic
      (associated_of_dvd_dvd h (hf.dvd_symm hg' h))))).elim

theorem groupedPrimaryFamily_length_pos (g : C → K[X]) (f : PrimaryFactorTotalIndex g)
    (c : PrimaryFactorCycles g f) : 0 < (normalizedFactors (g c.val)).count f.val :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp c.property)

theorem groupedPrimaryFamily_annihilator (g : C → K[X]) (f : PrimaryFactorTotalIndex g)
    (bound : ℕ) (hbound : ∀ c : PrimaryFactorCycles g f, (normalizedFactors (g c.val)).count f.val ≤ bound)
    (x : GroupedPrimaryFamily g f) : (f.val ^ bound : K[X]) • x = 0 := by
  funext c
  let a : K[X] := f.val ^ (normalizedFactors (g c.val)).count f.val
  change f.val ^ bound • x c = (0 : EvolutionPORC.CyclicQuotient K[X] a)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x c)
  rw [← hy]
  change Ideal.Quotient.mk (Ideal.span ({a} : Set K[X])) (f.val ^ bound * y) = 0
  rw [Ideal.Quotient.eq_zero_iff_dvd]
  exact (pow_dvd_pow f.val (hbound c)).trans (dvd_mul_right _ _)

/-- The order of the automorphism group of the grouped polynomial module
is the product of the orders of its primary automorphism groups. -/
theorem card_groupedPrimaryAut (g : C → K[X]) (hg : ∀ c, (g c).Monic) :
    Nat.card ((∀ f : PrimaryFactorTotalIndex g, GroupedPrimaryFamily g f) ≃ₗ[K[X]]
      (∀ f : PrimaryFactorTotalIndex g, GroupedPrimaryFamily g f)) =
        ∏ f : PrimaryFactorTotalIndex g,
          Nat.card (GroupedPrimaryFamily g f ≃ₗ[K[X]] GroupedPrimaryFamily g f) := by
  classical
  let R := K[X]
  let I := PrimaryFactorTotalIndex g
  let M := GroupedPrimaryFamily g
  let bound (f : I) := ∑ c : PrimaryFactorCycles g f, (normalizedFactors (g c.val)).count f.val
  let ann (f : I) : R := f.val ^ bound f
  have hcop : ∀ i j : I, i ≠ j → IsCoprime (ann i) (ann j) := by
    intro i j hij
    exact (groupedPrimaryFactor_isCoprime g hg hij).pow
  have hAnn : ∀ i (x : M i), ann i • x = 0 := by
    intro i x
    apply groupedPrimaryFamily_annihilator g i (bound i)
    intro c
    exact Finset.single_le_sum (f := fun c : PrimaryFactorCycles g i =>
      (normalizedFactors (g c.val)).count i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  calc
    _ = Nat.card (Module.End R (∀ f : I, M f))ˣ :=
      Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv R _).symm.toEquiv
    _ = ∏ f : I, Nat.card (Module.End R (M f))ˣ :=
      card_units_end_product_of_coprime_annihilators M ann hcop hAnn
    _ = _ := by
      apply Finset.prod_congr rfl
      intro f _
      exact Nat.card_congr (LinearMap.GeneralLinearGroup.generalLinearEquiv R _).toEquiv

variable {n : ℕ}

/-- The cycle binomial associated to the product of the cycle's edge weights. -/
noncomputable def monomialCyclePolynomial (g : Monomial n K) (c : CycleIndex g.right) : K[X] :=
  X ^ (cyclePrelength g.right c + 1) - Polynomial.C (monomialCycleProduct g c)

omit [DecidableEq K] in
theorem monomialCyclePolynomial_monic (g : Monomial n K) (c : CycleIndex g.right) :
    (monomialCyclePolynomial g c).Monic :=
  Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero _)

omit [DecidableEq K] in
theorem monomialCyclePolynomial_ne_zero (g : Monomial n K) (c : CycleIndex g.right) :
    monomialCyclePolynomial g c ≠ 0 :=
  (monomialCyclePolynomial_monic g c).ne_zero

/-- The monomial matrix yields the explicit grouped primary module over K[X]. -/
noncomputable def monomialAEvalGroupedPrimary (g : Monomial n K) :
    Module.AEval' (monomialEnd g) ≃ₗ[K[X]]
      (∀ f : PrimaryFactorTotalIndex (monomialCyclePolynomial g),
        GroupedPrimaryFamily (monomialCyclePolynomial g) f) :=
  (monomialAEvalCyclicQuotients g).trans
    (cyclicProductGroupPrimaryFactors (monomialCyclePolynomial g) (monomialCyclePolynomial_monic g))

/-- Each invertible monomial centralizer is counted by the product of
the primary automorphism orders on its normalized irreducible factors. -/
theorem card_monomialCentralizer_eq_groupedPrimary (g : Monomial n K) :
    Nat.card (Intertwiner (monomialGL g) (monomialGL g)) =
      ∏ f : PrimaryFactorTotalIndex (monomialCyclePolynomial g),
        Nat.card (GroupedPrimaryFamily (monomialCyclePolynomial g) f ≃ₗ[K[X]]
          GroupedPrimaryFamily (monomialCyclePolynomial g) f) := by
  let e := monomialAEvalGroupedPrimary g
  calc
    _ = Nat.card ((∀ f : PrimaryFactorTotalIndex (monomialCyclePolynomial g),
        GroupedPrimaryFamily (monomialCyclePolynomial g) f) ≃ₗ[K[X]]
      (∀ f : PrimaryFactorTotalIndex (monomialCyclePolynomial g),
        GroupedPrimaryFamily (monomialCyclePolynomial g) f)) :=
      Nat.card_congr ((intertwinerEquivPolynomialEquiv (monomialGL g) (monomialGL g)).trans
        (transportLinearEquiv e e))
    _ = _ := card_groupedPrimaryAut _ (monomialCyclePolynomial_monic g)

end PerfectEvolutionAlgebrasPORC

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

variable {K C D : Type*} [Field K] [DecidableEq K] [Fintype C] [Fintype D]

/-- The cycles with a given normalized irreducible factor, whether or not
the factor occurs in any cycle. -/
abbrev CyclesContaining (g : C → K[X]) (f : K[X]) :=
  {c : C // f ∈ (normalizedFactors (g c)).toFinset}

private noncomputable abbrev primaryLength (g : C → K[X]) (f : K[X]) (c : CyclesContaining g f) :=
  (normalizedFactors (g c.val)).count f

/-- Profile of the primary block lengths for a polynomial factor. -/
noncomputable def primaryLengthProfile (g : C → K[X]) (f : K[X]) : Multiset ℕ :=
  (Finset.univ : Finset (CyclesContaining g f)).val.map (primaryLength g f)

theorem primaryLengthProfile_pos (g : C → K[X]) (f : K[X]) :
    ∀ a ∈ primaryLengthProfile g f, 0 < a := by
  intro a ha
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp c.property)

private theorem mem_union_iff_nonempty_cycles (g : C → K[X]) (f : K[X]) :
    f ∈ primaryFactorUnion g ↔ Nonempty (CyclesContaining g f) := by
  rw [primaryFactorUnion, Finset.mem_biUnion]
  exact ⟨fun ⟨c, _, hc⟩ => ⟨⟨c, hc⟩⟩, fun ⟨c⟩ => ⟨c.val, Finset.mem_univ _, c.property⟩⟩

private theorem mem_union_iff_profile_nonempty (g : C → K[X]) (f : K[X]) :
    f ∈ primaryFactorUnion g ↔ ∃ a, a ∈ primaryLengthProfile g f := by
  rw [mem_union_iff_nonempty_cycles]
  constructor
  · rintro ⟨c⟩
    exact ⟨primaryLength g f c, Multiset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨c, _, _⟩ := Multiset.mem_map.mp ha
    exact ⟨c⟩

private noncomputable def equivFromEqualLengthMultisets
    {A B : Type*} [Fintype A] [Fintype B] (d : A → ℕ) (e : B → ℕ)
    (h : (Finset.univ : Finset A).val.map d = (Finset.univ : Finset B).val.map e) :
    {f : A ≃ B // ∀ a, e (f a) = d a} := by
  classical
  have hc (k : ℕ) := congrArg (Multiset.count k) h
  have hcounts (k : ℕ) : Fintype.card {a : A // d a = k} = Fintype.card {b : B // e b = k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hA : (Finset.univ : Finset A).filter (fun a => k = d a) =
        Finset.univ.filter (fun a => d a = k) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    have hB : (Finset.univ : Finset B).filter (fun a => k = e a) =
        Finset.univ.filter (fun a => e a = k) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm
    simpa only [Multiset.count_map, ← Finset.filter_val, hA, hB, Finset.card] using hc k
  let u (k : ℕ) := Fintype.equivOfCardEq (hcounts k)
  exact ⟨Equiv.ofFiberEquiv u, Equiv.ofFiberEquiv_map u⟩

private noncomputable def groupedPrimaryFamilyEquivOfLengthProfile
    (g : C → K[X]) (h : D → K[X]) (f : PrimaryFactorTotalIndex g) (f' : PrimaryFactorTotalIndex h)
    (hval : f.val = f'.val) (hp : primaryLengthProfile g f.val = primaryLengthProfile h f'.val) :
    GroupedPrimaryFamily g f ≃ₗ[K[X]] GroupedPrimaryFamily h f' := by
  let d := primaryLength g f.val
  let d' := primaryLength h f'.val
  let u := equivFromEqualLengthMultisets d d' hp
  let after (x : CyclesContaining h f'.val) := EvolutionPORC.CyclicQuotient K[X] (f'.val ^ d' x)
  refine (LinearEquiv.piCongrRight fun i => ?_).trans
    (LinearEquiv.piCongrLeft K[X] after u.val)
  have heq : f.val ^ d i = f'.val ^ d' (u.val i) := calc
    _ = f'.val ^ d i := congrArg (fun p : K[X] => p ^ d i) hval
    _ = _ := congrArg (fun k : ℕ => f'.val ^ k) (u.property i).symm
  exact (congrArg (fun z : K[X] =>
    EvolutionPORC.CyclicQuotient K[X] (f.val ^ d i) ≃ₗ[K[X]] EvolutionPORC.CyclicQuotient K[X] z)
      heq).mp (LinearEquiv.refl _ _)

/-- Equality of all monic irreducible primary profiles gives a computed
module isomorphism of the original family of cyclic quotients. -/
noncomputable def cyclicProductEquivOfPrimaryLengthProfiles
    (g : C → K[X]) (h : D → K[X]) (hg : ∀ i, (g i).Monic) (hh : ∀ i, (h i).Monic)
    (hlength : ∀ f : K[X], Irreducible f → f.Monic →
      primaryLengthProfile g f = primaryLengthProfile h f) :
    (∀ c, EvolutionPORC.CyclicQuotient K[X] (g c)) ≃ₗ[K[X]]
      (∀ c, EvolutionPORC.CyclicQuotient K[X] (h c)) := by
  have hsets : primaryFactorUnion g = primaryFactorUnion h := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfi, hfm⟩ := groupedPrimaryFactor_irreducible_monic g hg ⟨f, hf⟩
      rw [mem_union_iff_profile_nonempty] at hf ⊢
      simpa only [← hlength f hfi hfm] using hf
    · intro hf
      obtain ⟨hfi, hfm⟩ := groupedPrimaryFactor_irreducible_monic h hh ⟨f, hf⟩
      rw [mem_union_iff_profile_nonempty] at hf ⊢
      simpa only [hlength f hfi hfm] using hf
  let e : PrimaryFactorTotalIndex g ≃ PrimaryFactorTotalIndex h :=
    Equiv.subtypeEquivRight fun f => by rw [hsets]
  let A := GroupedPrimaryFamily h
  refine (cyclicProductGroupPrimaryFactors g hg).trans
    ((LinearEquiv.piCongrRight fun f => ?_).trans
      ((LinearEquiv.piCongrLeft K[X] A e).trans (cyclicProductGroupPrimaryFactors h hh).symm))
  obtain ⟨hi, hm⟩ := groupedPrimaryFactor_irreducible_monic g hg f
  exact groupedPrimaryFamilyEquivOfLengthProfile g h f (e f) rfl (hlength f.val hi hm)

private def annihilatorEquiv
    {R V W : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (a : R) (e : V ≃ₗ[R] W) : {x : V // a • x = 0} ≃ {x : W // a • x = 0} :=
  Equiv.subtypeEquiv e.toEquiv fun x => by
    change a • x = 0 ↔ a • e x = 0
    rw [← e.map_smul, ← e.map_zero, e.injective.eq_iff]

private theorem annihilatorCard_one_coprime
    {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    {a b : R} (hc : IsCoprime a b) (hb : ∀ x : T, b • x = 0) :
    Nat.card {x : T // a • x = 0} = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, smul_zero _⟩, fun x => Subtype.ext ?_⟩
  obtain ⟨u, v, huv⟩ := hc
  calc
    x.val = (1 : R) • x.val := (one_smul _ _).symm
    _ = (u * a + v * b) • x.val := by rw [huv]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, x.property, hb, smul_zero, smul_zero, zero_add]

private theorem annihilator_card_within_primary [Finite K]
    (g : C → K[X]) (f : PrimaryFactorTotalIndex g) (hf : f.val.Monic) (k : ℕ) :
    Nat.card {x : GroupedPrimaryFamily g f // f.val ^ k • x = 0} =
      Nat.card K ^ (f.val.natDegree * ((primaryLengthProfile g f.val).map (min k)).sum) := by
  classical
  rw [Nat.card_congr (EvolutionPORC.piAnnihilatedEquiv _), Nat.card_pi]
  change (∏ c : PrimaryFactorCycles g f, Nat.card {x :
    EvolutionPORC.CyclicQuotient K[X] (f.val ^ primaryLength g f.val c) // f.val ^ k • x = 0}) = _
  rw [primaryLengthProfile, Multiset.map_map]
  change _ = Nat.card K ^ (f.val.natDegree * ∑ c : PrimaryFactorCycles g f,
    min k (primaryLength g f.val c))
  calc
    _ = ∏ c : PrimaryFactorCycles g f, Nat.card K ^
      (f.val.natDegree * min k (primaryLength g f.val c)) := by
      apply Finset.prod_congr rfl
      intro c _
      rw [← Nat.card_congr (EvolutionPORC.cyclicHomEquivAnnihilated _)]
      exact EvolutionPORC.card_cyclicPrimaryHom hf k _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- The cardinalities of the kernels of the powers of f are governed by the
successive truncations of its primary block profile. -/
theorem annihilator_card_cyclicProduct [Finite K]
    (g : C → K[X]) (hg : ∀ i, (g i).Monic)
    (f : K[X]) (hfi : Irreducible f) (hf : f.Monic) (k : ℕ) :
    Nat.card {x : (∀ c, EvolutionPORC.CyclicQuotient K[X] (g c)) // f ^ k • x = 0} =
      Nat.card K ^ (f.natDegree * ((primaryLengthProfile g f).map (min k)).sum) := by
  classical
  rw [Nat.card_congr (annihilatorEquiv _ (cyclicProductGroupPrimaryFactors g hg)),
    Nat.card_congr (EvolutionPORC.piAnnihilatedEquiv _), Nat.card_pi]
  let I := PrimaryFactorTotalIndex g
  have off (i : I) (h : f ≠ i.val) :
      Nat.card {x : GroupedPrimaryFamily g i // f ^ k • x = 0} = 1 := by
    obtain ⟨hi, him⟩ := groupedPrimaryFactor_irreducible_monic g hg i
    have hc : IsCoprime f i.val := by
      rcases hfi.isCoprime_or_dvd i.val with hc | hd
      · exact hc
      · exact (h (Polynomial.eq_of_monic_of_associated hf him
          (associated_of_dvd_dvd hd (hfi.dvd_symm hi hd)))).elim
    let bound := ∑ c : PrimaryFactorCycles g i, primaryLength g i.val c
    have hb (c : PrimaryFactorCycles g i) : primaryLength g i.val c ≤ bound :=
      Finset.single_le_sum (f := primaryLength g i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    exact annihilatorCard_one_coprime (hc.pow (m := k) (n := bound))
      (groupedPrimaryFamily_annihilator g i bound hb)
  by_cases hm : f ∈ primaryFactorUnion g
  · let i : I := ⟨f, hm⟩
    rw [Fintype.prod_eq_single i]
    · exact annihilator_card_within_primary g i hf k
    · intro j hj
      exact off j fun he => hj (Subtype.ext he.symm)
  · have hempty : IsEmpty (CyclesContaining g f) :=
      not_nonempty_iff.mp fun h => hm ((mem_union_iff_nonempty_cycles g f).mpr h)
    have hp : primaryLengthProfile g f = 0 := by
      unfold primaryLengthProfile
      rw [Finset.univ_eq_empty]
      rfl
    rw [hp, Multiset.map_zero, Multiset.sum_zero, mul_zero, pow_zero]
    apply Finset.prod_eq_one
    intro i _
    exact off i (fun h => hm (h ▸ i.property))

/-- A polynomial-module isomorphism preserves every grouped primary block profile. -/
theorem primaryLengthProfiles_eq_of_cyclicProductEquiv [Finite K]
    (g : C → K[X]) (h : D → K[X]) (hg : ∀ c, (g c).Monic) (hh : ∀ c, (h c).Monic)
    (e : (∀ c, EvolutionPORC.CyclicQuotient K[X] (g c)) ≃ₗ[K[X]]
      (∀ c, EvolutionPORC.CyclicQuotient K[X] (h c)))
    (f : K[X]) (hfi : Irreducible f) (hf : f.Monic) :
    primaryLengthProfile g f = primaryLengthProfile h f := by
  apply EvolutionPORC.primary_lengths_eq_of_minSums _ _ (primaryLengthProfile_pos g f) (primaryLengthProfile_pos h f)
  intro k
  have hcard := Nat.card_congr (annihilatorEquiv (f ^ k) e)
  rw [annihilator_card_cyclicProduct g hg f hfi hf k,
    annihilator_card_cyclicProduct h hh f hfi hf k] at hcard
  have hhpow := Nat.pow_right_injective (Finite.one_lt_card (α := K)) hcard
  exact Nat.eq_of_mul_eq_mul_left hfi.natDegree_pos hhpow

/-- Exact isomorphism criterion for products of cyclic polynomial quotients. -/
theorem nonempty_cyclicProductEquiv_iff_primaryLengthProfiles [Finite K]
    (g : C → K[X]) (h : D → K[X]) (hg : ∀ c, (g c).Monic) (hh : ∀ c, (h c).Monic) :
    Nonempty ((∀ c, EvolutionPORC.CyclicQuotient K[X] (g c)) ≃ₗ[K[X]]
      (∀ c, EvolutionPORC.CyclicQuotient K[X] (h c))) ↔
      ∀ f : K[X], Irreducible f → f.Monic →
        primaryLengthProfile g f = primaryLengthProfile h f :=
  ⟨fun ⟨e⟩ => primaryLengthProfiles_eq_of_cyclicProductEquiv g h hg hh e,
    fun h => ⟨cyclicProductEquivOfPrimaryLengthProfiles g _ hg hh h⟩⟩

theorem primaryLengthProfile_count_eq_card (g : C → K[X]) (f : K[X]) (k : ℕ) :
    (primaryLengthProfile g f).count k =
      Nat.card {c : CyclesContaining g f // (normalizedFactors (g c.val)).count f = k} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, primaryLengthProfile, Multiset.count_map,
    ← Finset.filter_val]
  change ((Finset.univ : Finset (CyclesContaining g f)).filter
    (fun c => k = primaryLength g f c)).card = _
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact eq_comm

theorem primaryLengthProfile_count_zero (g : C → K[X]) (f : K[X]) :
    (primaryLengthProfile g f).count 0 = 0 :=
  Multiset.count_eq_zero.mpr (fun hm => (primaryLengthProfile_pos g f 0 hm).false)

/-- Exact conjugacy criterion used by the monomial Burnside weight. -/
theorem nonempty_monomialIntertwiner_iff_profiles {n : ℕ} [Finite K] (g h : Monomial n K) :
    Nonempty (Intertwiner (monomialGL g) (monomialGL h)) ↔
      ∀ f : K[X], Irreducible f → f.Monic →
        primaryLengthProfile (monomialCyclePolynomial g) f =
          primaryLengthProfile (monomialCyclePolynomial h) f := by
  rw [(intertwinerEquivMonomialCycleModule g h).nonempty_congr]
  have he := nonempty_cyclicProductEquiv_iff_primaryLengthProfiles
    (monomialCyclePolynomial h) (monomialCyclePolynomial g)
    (monomialCyclePolynomial_monic h) (monomialCyclePolynomial_monic g)
  exact he.trans ⟨fun hm f hi hf => (hm f hi hf).symm, fun hm f hi hf => (hm f hi hf).symm⟩

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

/-- The concrete numerator from the twisted monomial group action in Burnside's
formula. Each summand counts invertible intertwiners. -/
noncomputable def burnsideNumerator (n : ℕ) (K : Type*) [Field K] [Finite K] : ℕ :=
  ∑ g : Monomial n K,
    Nat.card (Intertwiner (monomialGL g) (monomialGL (monomialSquare g)))

/-- A rational formula on residue classes for the Burnside numerator suffices
for the evolution-algebra count, with the same field and dimension scope. -/
theorem polynomial_evolution_count_of_rational_burnside_numerator (n : ℕ)
    (f : ℕ → ℚ) (hf : RationalOnResidues primePowerDomain f)
    (hcount : ∀ (K : Type) [Field K] [Finite K], (burnsideNumerator n K : ℚ) = f (Nat.card K)) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Polynomial ℚ, ∀ (K : Type) [Field K] [Finite K],
      (evolutionClassCount n K : ℚ) = (P (Nat.card K % m)).eval (Nat.card K : ℚ) := by
  let P : Polynomial ℚ := (X - 1) ^ n * C (n.factorial : ℚ)
  have hP (q : ℕ) (hq : q ∈ primePowerDomain) : P.eval (q : ℚ) ≠ 0 := by
    obtain ⟨p, k, hp, hk, hpk⟩ := hq
    have hq' : 1 < q := hpk ▸ Nat.one_lt_pow hk.ne' hp.one_lt
    have hqQ : (1 : ℚ) < q := by exact_mod_cast hq'
    have hfac : (0 : ℚ) < (n.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos n
    simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hqQ.ne')) hfac.ne'
  apply polynomial_of_uniform_finiteField_rational_count (fun K _ _ => evolutionClassCount n K)
    (fun q => f q / P.eval (q : ℚ)) (hf.div_polynomial P hP)
  intro K _ _
  have hc := evolutionClassCount_mul_card_monomial (n := n) (K := K)
  change evolutionClassCount n K * Nat.card (Monomial n K) = burnsideNumerator n K at hc
  have hcQ := congrArg (fun a : ℕ => (a : ℚ)) hc
  rw [Nat.cast_mul, hcount K] at hcQ
  have hd : (Nat.card (Monomial n K) : ℚ) = P.eval (Nat.card K : ℚ) := by
    have hcard : 1 ≤ Nat.card K := Nat.card_pos
    rw [card_monomial, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hcard]
    simp [P]
  rw [hd] at hcQ
  exact (eq_div_iff (hP _ (finiteField_card_mem_primePowerDomain K))).mpr hcQ

/-- Burnside's sub-sum for one permutation, before division by the order of
the monomial group. -/
noncomputable def permutationBurnsideNumerator (n : ℕ) (K : Type*) [Field K] [Finite K]
    (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  let := Fintype.ofFinite K
  exact ∑ d : Fin n → Kˣ,
    Nat.card (Intertwiner (monomialGL (⟨d, σ⟩ : Monomial n K))
      (monomialGL (monomialSquare (⟨d, σ⟩ : Monomial n K))))

theorem burnsideNumerator_eq_sum_permutation (n : ℕ) (K : Type*) [Field K] [Finite K] :
    burnsideNumerator n K = ∑ σ : Equiv.Perm (Fin n), permutationBurnsideNumerator n K σ := by
  classical
  let := Fintype.ofFinite K
  let w (g : Monomial n K) :=
    Nat.card (Intertwiner (monomialGL g) (monomialGL (monomialSquare g)))
  let e : Monomial n K ≃ Equiv.Perm (Fin n) × (Fin n → Kˣ) :=
    SemidirectProduct.equivProd.trans (Equiv.prodComm _ _)
  change (∑ g, w g) = _
  calc
    _ = ∑ p : Equiv.Perm (Fin n) × (Fin n → Kˣ), w (e.symm p) :=
      Fintype.sum_equiv e _ _ (fun g => by rw [e.symm_apply_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

/-- Uniform rational formulas for the permutation contributions give one
uniform formula for the whole Burnside numerator. -/
theorem polynomial_evolution_count_of_permutation_formulas (n : ℕ)
    (f : Equiv.Perm (Fin n) → ℕ → ℚ)
    (hf : ∀ σ, RationalOnResidues primePowerDomain (f σ))
    (hcount : ∀ (K : Type) [Field K] [Finite K] (σ : Equiv.Perm (Fin n)),
      (permutationBurnsideNumerator n K σ : ℚ) = f σ (Nat.card K)) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Polynomial ℚ, ∀ (K : Type) [Field K] [Finite K],
      (evolutionClassCount n K : ℚ) = (P (Nat.card K % m)).eval (Nat.card K : ℚ) := by
  refine polynomial_evolution_count_of_rational_burnside_numerator n
    (fun q => ∑ σ, f σ q) (RationalOnResidues.finset_sum Finset.univ (fun σ _ => hf σ)) ?_
  intro K _ _
  rw [burnsideNumerator_eq_sum_permutation, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun σ _ => hcount K σ)
end PerfectEvolutionAlgebrasPORC

open scoped BigOperators
open Polynomial

namespace EvolutionPORC

/-- The characteristic-independent degree of an extension that splits every polynomial
of degree at most n over a finite field. -/
def uniformSplittingDegree (n : ℕ) : ℕ :=
  (Finset.range n).lcm Nat.succ

theorem dvd_uniformSplittingDegree {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    m ∣ uniformSplittingDegree n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact Finset.dvd_lcm (f := Nat.succ) (Finset.mem_range.mpr (Nat.lt_of_succ_le hmn))

theorem uniformSplittingDegree_ne_zero (n : ℕ) : uniformSplittingDegree n ≠ 0 := by
  unfold uniformSplittingDegree
  simp

/-- Over a degree D extension of a finite field, a polynomial splits as soon as
each possible irreducible factor degree divides D. -/
theorem splits_map_of_all_small_dvd {K : Type*} [Field K] [Finite K]
    {p D n : ℕ} [Fact p.Prime] [CharP K p] [NeZero D]
    (hD : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ D) (f : K[X]) (hf : f.natDegree ≤ n) :
    (f.map (algebraMap K (FiniteField.Extension K p D))).Splits := by
  classical
  let E := FiniteField.Extension K p D
  let ι := algebraMap K E
  by_cases hf0 : f = 0
  · simp [hf0]
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf0
  have hz : (X ^ Nat.card K ^ D - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero K (NeZero.ne D) Finite.one_lt_card
  have hs : ((X ^ Nat.card K ^ D - X : K[X]).map ι).Splits :=
    IsSplittingField.splits (L := E) _
  rw [← hu, Polynomial.map_mul, Polynomial.map_multiset_prod]
  refine (Splits.multisetProd ?_).mul (u.isUnit.map (Polynomial.mapRingHom ι)).splits
  intro g hg
  obtain ⟨g, hgfactors, rfl⟩ := Multiset.mem_map.mp hg
  have hi := UniqueFactorizationMonoid.irreducible_of_factor g hgfactors
  have hgf := UniqueFactorizationMonoid.dvd_of_mem_factors hgfactors
  have hd : g.natDegree ∣ D := hD _ (Irreducible.natDegree_pos hi)
    ((Polynomial.natDegree_le_of_dvd hgf hf0).trans hf)
  exact hs.of_dvd (Polynomial.map_ne_zero hz) <|
    Polynomial.map_dvd ι (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)

/-- Factor a weighted cycle binomial in characteristic p, retaining its exact
inseparable multiplicity. The separable roots use one primitive m-th root. -/
theorem weightedCycleBinomial_factor {E : Type*} [Field E]
    {p m v : ℕ} [Fact p.Prime] [CharP E p] {eta z a : E}
    (heta : IsPrimitiveRoot eta m) (hm : 0 < m) (hz : z ^ (m * p ^ v) = a) :
    (X ^ (m * p ^ v) - C a : E[X]) =
      ∏ i ∈ Finset.range m, (X - C (eta ^ i * z)) ^ (p ^ v) := by
  have he : ((X ^ m - C (z ^ m) : E[X])) ^ (p ^ v) =
      X ^ (m * p ^ v) - C a := by
    rw [sub_pow_char_pow, ← pow_mul, ← map_pow, ← pow_mul, hz]
  rw [← he, X_pow_sub_C_eq_prod heta hm (show z ^ m = z ^ m from rfl), Finset.prod_pow]

/-- Count the binomial roots with multiplicity in the same slot description. -/
theorem weightedCycleBinomial_roots {E : Type*} [Field E]
    {p m v : ℕ} [Fact p.Prime] [CharP E p] {eta z a : E}
    (heta : IsPrimitiveRoot eta m) (hz : z ^ (m * p ^ v) = a) :
    (X ^ (m * p ^ v) - C a : E[X]).roots =
      p ^ v • ((Multiset.range m).map fun i => eta ^ i * z) := by
  have he : ((X ^ m - C (z ^ m) : E[X])) ^ (p ^ v) =
      X ^ (m * p ^ v) - C a := by
    rw [sub_pow_char_pow, ← pow_mul, ← map_pow, ← pow_mul, hz]
  rw [← he, Polynomial.roots_pow]
  exact congrArg (fun t : Multiset E => p ^ v • t)
    (heta.nthRoots_eq (show z ^ m = z ^ m from rfl))

/-- Distinct root slots in a nonzero weighted cycle carry disjoint eigenvalues. -/
theorem weightedCycleSlots_injective {E : Type*} [Field E] {m : ℕ} {eta z : E}
    (heta : IsPrimitiveRoot eta m) (hz : z ≠ 0) :
    Function.Injective (fun i : Fin m => eta ^ (i : ℕ) * z) := by
  intro i j hij
  apply Fin.ext
  exact heta.pow_inj i.isLt j.isLt (mul_right_cancel₀ hz hij)

theorem weightedCycleSlot_pow {E : Type*} [Field E] {m : ℕ} {eta z : E}
    (heta : IsPrimitiveRoot eta m) (i : ℕ) :
    (eta ^ i * z) ^ m = z ^ m := by
  rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul, heta.pow_eq_one, one_pow, one_mul]

/-- Taking a power preserves the binomial's root slots whenever it fixes the constant. -/
theorem weightedCycleSlots_power_closed {E : Type*} [Field E] {m q : ℕ} {eta z : E}
    (heta : IsPrimitiveRoot eta m) (hm : 0 < m) (hz : (z ^ m) ^ q = z ^ m)
    (i : ℕ) : ∃ j < m, (eta ^ i * z) ^ q = eta ^ j * z := by
  have he : ((eta ^ i * z) ^ q) ^ m = z ^ m := by
    rw [← pow_mul, mul_comm q m, pow_mul, weightedCycleSlot_pow heta, hz]
  have hmemb := (Polynomial.mem_nthRoots hm).mpr he
  rw [heta.nthRoots_eq (show z ^ m = z ^ m from rfl)] at hmemb
  obtain ⟨j, hj, heq⟩ := Multiset.mem_map.mp hmemb
  exact ⟨j, Multiset.mem_range.mp hj, heq.symm⟩

/-- The q-power map over a finite base field permutes the root slots. -/
theorem weightedCycleSlots_frobenius_closed {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] {p m v : ℕ} [Fact p.Prime] [CharP E p]
    {eta z : E} {a : K} (heta : IsPrimitiveRoot eta m) (hm : 0 < m)
    (hz : z ^ (m * p ^ v) = algebraMap K E a) (i : ℕ) :
    ∃ j < m, (eta ^ i * z) ^ Nat.card K = eta ^ j * z := by
  apply weightedCycleSlots_power_closed heta hm _ i
  apply (iterateFrobenius E p v).injective
  simp only [iterateFrobenius_def]
  calc
    ((z ^ m) ^ Nat.card K) ^ p ^ v =
        ((z ^ m) ^ p ^ v) ^ Nat.card K := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = (z ^ m) ^ p ^ v := by
      have : Fintype K := Fintype.ofFinite K
      have hzm : (z ^ m) ^ p ^ v = algebraMap K E a := by
        rw [← pow_mul, hz]
      rw [hzm, ← map_pow, ← Fintype.card_eq_nat_card, FiniteField.pow_card]

/-- A primitive h-th root gives the cycle root of order m by taking the
corresponding power. -/
theorem primitiveCycleRoot_of_dvd {E : Type*} [Field E] {m h : ℕ} {xi : E}
    (hxi : IsPrimitiveRoot xi h) (hh : 0 < h) (hm : m ∣ h) :
    IsPrimitiveRoot (xi ^ (h / m)) m := by
  exact hxi.pow hh (by rw [Nat.div_mul_cancel hm])


end EvolutionPORC

namespace EvolutionPORC

/-- The equality and successor tables of a fixed finite collection of
spectral slots. This type is independent of the extension field. -/
abbrev SlotPattern (I : Type*) := (I × I) → Bool × Bool

def slotPattern {I E : Type*} [DecidableEq E] (u : I → E) (step : E → E) :
    SlotPattern I :=
  fun ⟨i,j⟩ ↦ (decide (u i = u j), decide (step (u i) = u j))

theorem sameSlotPattern_equality {I E F : Type*} [DecidableEq E] [DecidableEq F]
    {u : I → E} {v : I → F} {stepE : E → E} {stepF : F → F}
    (h : slotPattern u stepE = slotPattern v stepF) (i j : I) :
    u i = u j ↔ v i = v j := by
  have he : decide (u i = u j) = decide (v i = v j) :=
    congrArg (fun P : SlotPattern I ↦ (P (i,j)).1) h
  simpa only [decide_eq_decide] using he

theorem sameSlotPattern_successor {I E F : Type*} [DecidableEq E] [DecidableEq F]
    {u : I → E} {v : I → F} {stepE : E → E} {stepF : F → F}
    (h : slotPattern u stepE = slotPattern v stepF) (i j : I) :
    stepE (u i) = u j ↔ stepF (v i) = v j := by
  have he : decide (stepE (u i) = u j) = decide (stepF (v i) = v j) :=
    congrArg (fun P : SlotPattern I ↦ (P (i,j)).2) h
  simpa only [decide_eq_decide] using he

/-- A slot seen as an element of the finite range of the slot values. -/
def slotRangeVal {I E : Type*} (u : I → E) (i : I) : Set.range u :=
  ⟨u i, ⟨i,rfl⟩⟩

theorem slotRangeVal_surjective {I E : Type*} (u : I → E) :
    Function.Surjective (slotRangeVal u) := by
  intro ⟨x,hx⟩
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,Subtype.ext hi⟩

/-- Restrict a successor operation that preserves the range of slot values. -/
def slotRangeStep {I E : Type*} {u : I → E} (step : E → E)
    (hstep : ∀ i, ∃ j, step (u i) = u j) : Set.range u → Set.range u :=
  fun x ↦ ⟨step x.val, by
    obtain ⟨i, hi⟩ := x.property
    obtain ⟨j, hj⟩ := hstep i
    exact ⟨j, (congrArg step hi).symm.trans hj |>.symm⟩⟩

/-- Equal slot patterns give a conjugacy of the finite successor systems on
their actual values. The conjugacy sends each labelled slot to its counterpart. -/
theorem exists_slotRangeEquiv_of_pattern {I E F : Type*} [DecidableEq E] [DecidableEq F]
    {u : I → E} {v : I → F} {stepE : E → E} {stepF : F → F}
    (hE : ∀ i, ∃ j, stepE (u i) = u j) (hF : ∀ i, ∃ j, stepF (v i) = v j)
    (h : slotPattern u stepE = slotPattern v stepF) :
    ∃ e : Set.range u ≃ Set.range v,
      (∀ i, e (slotRangeVal u i) = slotRangeVal v i) ∧
      Function.Semiconj e (slotRangeStep stepE hE) (slotRangeStep stepF hF) := by
  classical
  let Fwd (x : Set.range u) := slotRangeVal v x.property.choose
  have hFwd (i : I) : Fwd (slotRangeVal u i) = slotRangeVal v i := by
    apply Subtype.ext
    exact (sameSlotPattern_equality h _ _).mp (slotRangeVal u i).property.choose_spec
  have hb : Function.Bijective Fwd := by
    constructor
    · intro x y hxy
      obtain ⟨i, rfl⟩ := slotRangeVal_surjective u x
      obtain ⟨j, rfl⟩ := slotRangeVal_surjective u y
      rw [hFwd, hFwd] at hxy
      apply Subtype.ext
      exact (sameSlotPattern_equality h i j).mpr (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨i, rfl⟩ := slotRangeVal_surjective v y
      exact ⟨slotRangeVal u i, hFwd i⟩
  refine ⟨Equiv.ofBijective Fwd hb, hFwd, fun x => ?_⟩
  obtain ⟨i, rfl⟩ := slotRangeVal_surjective u x
  obtain ⟨j, hj⟩ := hE i
  have hj' := (sameSlotPattern_successor h i j).mp hj
  change Fwd (slotRangeStep stepE hE (slotRangeVal u i)) =
    slotRangeStep stepF hF (Fwd (slotRangeVal u i))
  rw [show slotRangeStep stepE hE (slotRangeVal u i) = slotRangeVal u j from Subtype.ext hj,
    hFwd, hFwd]
  exact Subtype.ext hj'.symm

/-- Iterate on the range and then forget the range proof. -/
theorem slotRangeStep_iterate_val {I E : Type*} {u : I → E} (step : E → E)
    (hstep : ∀ i, ∃ j, step (u i) = u j) (n : ℕ) (x : Set.range u) :
    ((slotRangeStep step hstep)^[n] x).val = step^[n] x.val := by
  have hs : Function.Semiconj (fun y : Set.range u ↦ y.val) (slotRangeStep step hstep) step :=
    fun _ ↦ rfl
  exact hs.iterate_right n x

/-- An entire Frobenius orbit in a slot system is determined by its pattern.
Its cardinality equals the degree of the corresponding irreducible factor in
the finite-field specialization. -/
theorem card_slotOrbit_eq_of_pattern {I E F : Type*} [DecidableEq E] [DecidableEq F]
    {u : I → E} {v : I → F} {stepE : E → E} {stepF : F → F}
    (hE : ∀ i, ∃ j, stepE (u i) = u j) (hF : ∀ i, ∃ j, stepF (v i) = v j)
    (h : slotPattern u stepE = slotPattern v stepF) (i : I) :
    Nat.card {x : Set.range u // ∃ n, stepE^[n] (u i) = x.val} =
      Nat.card {y : Set.range v // ∃ n, stepF^[n] (v i) = y.val} := by
  obtain ⟨e, he, hcomm⟩ := exists_slotRangeEquiv_of_pattern hE hF h
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  have hEq (n : ℕ) :
      stepE^[n] (u i) = x.val ↔ stepF^[n] (v i) = (e x).val := by
    have hae := slotRangeStep_iterate_val stepE hE n (slotRangeVal u i)
    have haf := slotRangeStep_iterate_val stepF hF n (slotRangeVal v i)
    change _ = stepE^[n] (u i) at hae
    change _ = stepF^[n] (v i) at haf
    rw [← hae, ← haf, Subtype.coe_inj, Subtype.coe_inj, ← e.apply_eq_iff_eq]
    rw [hcomm.iterate_right n (slotRangeVal u i), he]
  exact exists_congr hEq

/-- With at most one root slot of a given value in each cycle, cycles carrying
a root at a prescribed grade are in bijection with their marked slots. -/
noncomputable def cyclesAtRootEquivSlots {C E L : Type*} {J : C → Type*}
    (u : (Σ c, J c) → E) (hinj : ∀ c, Function.Injective (fun j : J c ↦ u ⟨c,j⟩))
    (grade : C → L) (x : E) (l : L) :
    {c : C // grade c = l ∧ ∃ j : J c, u ⟨c,j⟩ = x} ≃
      {i : (Σ c, J c) // grade i.1 = l ∧ u i = x} where
  toFun c := ⟨⟨c.val,c.property.2.choose⟩, ⟨c.property.1,c.property.2.choose_spec⟩⟩
  invFun i := ⟨i.val.1, ⟨i.property.1,⟨i.val.2,i.property.2⟩⟩⟩
  left_inv _ := rfl
  right_inv i := by
    rcases i with ⟨⟨c,j⟩,hj⟩
    apply Subtype.ext
    apply congrArg (Sigma.mk c)
    apply hinj c
    exact (Exists.choose_spec (show ∃ k : J c, u ⟨c,k⟩ = x from ⟨j,hj.2⟩)).trans hj.2.symm

/-- Labelled root-grade multiplicities are determined by the equality pattern. -/
theorem card_slotGrade_eq_of_pattern {I E F L : Type*} [DecidableEq E] [DecidableEq F]
    {u : I → E} {v : I → F} {stepE : E → E} {stepF : F → F}
    (h : slotPattern u stepE = slotPattern v stepF) (i : I) (grade : I → L) (l : L) :
    Nat.card {j : I // grade j = l ∧ u j = u i} =
      Nat.card {j : I // grade j = l ∧ v j = v i} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl I)
  intro j
  exact and_congr_right (fun _ ↦ sameSlotPattern_equality h j i)

end EvolutionPORC

namespace EvolutionPORC

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

/-- In a split cycle binomial, monic irreducible factors over the base are
exactly the minimal polynomials of its listed root slots. -/
theorem cycleFactor_dvd_iff_exists_slot {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {p m v : ℕ} [Fact p.Prime] [CharP E p]
    {a : K} {eta z : E} (hm : 0 < m) (heta : IsPrimitiveRoot eta m)
    (hz : z ^ (m * p ^ v) = algebraMap K E a)
    {f : K[X]} (hfi : Irreducible f) (hfmon : f.Monic) :
    f ∣ (X ^ (m * p ^ v) - C a : K[X]) ↔
      ∃ j : Fin m, f = minpoly K (eta ^ j.val * z) := by
  let ι := algebraMap K E
  let g : K[X] := X ^ (m * p ^ v) - C a
  constructor
  · intro hfg
    have hsplitg : (g.map ι).Splits := by
      dsimp only [g]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rw [weightedCycleBinomial_factor heta hm hz]
      exact Splits.prod fun i _ => (Splits.X_sub_C (eta ^ i * z)).pow _
    have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
    have hg0 : g ≠ 0 := X_pow_sub_C_ne_zero (mul_pos hm (pow_pos (Nat.pos_of_ne_zero hp0) _)) _
    have hsplitf := hsplitg.of_dvd (Polynomial.map_ne_zero hg0) (Polynomial.map_dvd ι hfg)
    have hdeg : (f.map ι).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective]
      exact ne_of_gt hfi.degree_pos
    obtain ⟨x,hx⟩ := hsplitf.exists_eval_eq_zero hdeg
    have hae : Polynomial.aeval x f = 0 := by
      rwa [← Polynomial.eval_map_algebraMap]
    have hmin : f = minpoly K x := minpoly.eq_of_irreducible_of_monic hfi hae hfmon
    have hxg : (g.map ι).eval x = 0 := by
      obtain ⟨q,hq⟩ := Polynomial.map_dvd ι hfg
      rw [hq, Polynomial.eval_mul, hx, zero_mul]
    have hxpow : x ^ (m * p ^ v) = algebraMap K E a := by
      simpa only [g, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] using hxg
    have hxm : x ^ m = z ^ m := by
      apply (iterateFrobenius E p v).injective
      simp only [iterateFrobenius_def, ← pow_mul, hxpow, hz]
    have hxs := (Polynomial.mem_nthRoots hm).mpr hxm
    rw [heta.nthRoots_eq (show z ^ m = z ^ m from rfl)] at hxs
    obtain ⟨j, hj, hjeq⟩ := Multiset.mem_map.mp hxs
    exact ⟨⟨j, Multiset.mem_range.mp hj⟩, hmin.trans (congrArg (minpoly K) hjeq.symm)⟩
  · rintro ⟨j,rfl⟩
    apply minpoly.dvd
    rw [← Polynomial.eval_map_algebraMap]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero]
    rw [pow_mul, weightedCycleSlot_pow heta, ← pow_mul, hz]

/-- Every weighted cycle has a separable binomial before the common
characteristic-power multiplicity is applied. This works in small
characteristic as well. -/
theorem cycleBinomial_eq_separable_power {K : Type*} [Field K] [Finite K]
    {p m v : ℕ} [Fact p.Prime] [CharP K p] {a : K}
    (hm : ¬p ∣ m) (ha : a ≠ 0) :
    ∃ b : K, (X ^ m - C b : K[X]).Separable ∧
      (X ^ (m * p ^ v) - C a : K[X]) = (X ^ m - C b) ^ (p ^ v) := by
  let ϕ := iterateFrobenius K p v
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective ϕ.injective a
  change b ^ p ^ v = a at hb
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hb0 : b ≠ 0 := by
    intro h
    apply ha
    simpa only [h, zero_pow (pow_ne_zero _ hp0)] using hb.symm
  refine ⟨b, separable_X_pow_sub_C' p m b hm hb0, ?_⟩
  rw [sub_pow_char_pow, ← pow_mul, ← map_pow, hb]

/-- Exact primary exponents for a cycle binomial: each present monic
irreducible occurs with multiplicity p^v and every other factor with zero. -/
theorem cycleBinomial_normalizedFactorCount {K E : Type*} [Field K] [Finite K] [DecidableEq K]
    [Field E] [Algebra K E] [Algebra.IsAlgebraic K E] {p m v : ℕ}
    [Fact p.Prime] [CharP K p] [CharP E p] {a : K} {eta z : E}
    (hm0 : 0 < m) (hm : ¬p ∣ m) (ha : a ≠ 0) (heta : IsPrimitiveRoot eta m)
    (hz : z ^ (m * p ^ v) = algebraMap K E a)
    {f : K[X]} (hfi : Irreducible f) (hfmon : f.Monic) :
    (normalizedFactors (X ^ (m * p ^ v) - C a : K[X])).count f =
      if ∃ j : Fin m, f = minpoly K (eta ^ j.val * z) then p ^ v else 0 := by
  classical
  let g : K[X] := X ^ (m * p ^ v) - C a
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hg0 : g ≠ 0 := X_pow_sub_C_ne_zero (mul_pos hm0 (pow_pos (Nat.pos_of_ne_zero hp0) _)) _
  obtain ⟨b,hbsep,hb⟩ := cycleBinomial_eq_separable_power (v := v) hm ha
  let s : K[X] := X ^ m - C b
  have hs0 : s ≠ 0 := X_pow_sub_C_ne_zero hm0 _
  have hd := (squarefree_iff_nodup_normalizedFactors hs0).mp hbsep.squarefree
  change (normalizedFactors g).count f = _
  have hfg : f ∈ normalizedFactors g ↔ ∃ j : Fin m, f = minpoly K (eta ^ j.val * z) := by
    rw [Polynomial.mem_normalizedFactors_iff hg0]
    simpa only [hfi, hfmon, true_and] using cycleFactor_dvd_iff_exists_slot hm0 heta hz hfi hfmon
  have hg : g = s ^ (p ^ v) := hb
  rw [hg, normalizedFactors_pow] at hfg
  rw [hg, normalizedFactors_pow, Multiset.count_nsmul]
  by_cases hmem : f ∈ normalizedFactors s
  · have hcount : (normalizedFactors s).count f = 1 := Multiset.count_eq_one_of_mem hd hmem
    have hmem' : f ∈ p ^ v • normalizedFactors s := by
      rw [← Multiset.count_pos, Multiset.count_nsmul, hcount, mul_one]
      exact pow_pos (Nat.pos_of_ne_zero hp0) _
    rw [hcount, if_pos (hfg.mp hmem'), mul_one]
  · have hcount : (normalizedFactors s).count f = 0 := Multiset.count_eq_zero.mpr hmem
    have hmem' : f ∉ p ^ v • normalizedFactors s := by
      rw [← Multiset.count_eq_zero, Multiset.count_nsmul, hcount, mul_zero]
    rw [hcount, if_neg (fun h => hmem' (hfg.mpr h)), mul_zero]

end EvolutionPORC

namespace EvolutionPORC

open Polynomial UniqueFactorizationMonoid

/-- The spectral slots stay within one cycle under every power of
the base-field Frobenius. -/
theorem cycleSlots_frobenius_iterate {K : Type*} [Field K] [Finite K]
    {p D m v : ℕ} [Fact p.Prime] [CharP K p] [NeZero D]
    {eta z : FiniteField.Extension K p D} {a : K}
    (heta : IsPrimitiveRoot eta m) (hm : 0 < m)
    (hz : z ^ (m * p ^ v) = algebraMap K (FiniteField.Extension K p D) a)
    (i : Fin m) (k : ℕ) :
    ∃ j : Fin m,
      (eta ^ i.val * z) ^ (Nat.card K ^ k) = eta ^ j.val * z := by
  let E := FiniteField.Extension K p D
  have : CharP E p := charP_of_injective_algebraMap' K p
  induction k with
  | zero => exact ⟨i, by simp⟩
  | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨l, hlt, hl⟩ := weightedCycleSlots_frobenius_closed heta hm hz j.val
      exact ⟨⟨l,hlt⟩, by rw [Nat.pow_succ, pow_mul, hj, hl]⟩

/-- For any root representative x, a cycle contributes one minpoly(x)
primary block exactly when one of its slots takes the value x. -/
theorem cycleFactor_mem_iff_slotValue {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {p D m v : ℕ} [Fact p.Prime] [CharP K p] [NeZero D]
    {eta z : FiniteField.Extension K p D} {a : K}
    (heta : IsPrimitiveRoot eta m) (hm : 0 < m)
    (hz : z ^ (m * p ^ v) = algebraMap K (FiniteField.Extension K p D) a)
    (x : FiniteField.Extension K p D) :
    minpoly K x ∈ normalizedFactors (X ^ (m * p ^ v) - C a : K[X]) ↔
      ∃ j : Fin m, eta ^ j.val * z = x := by
  classical
  let E := FiniteField.Extension K p D
  have : CharP E p := charP_of_injective_algebraMap' K p
  have hxi : IsIntegral K x := (inferInstance : Normal K E).isIntegral x
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hg0 : (X ^ (m * p ^ v) - C a : K[X]) ≠ 0 :=
    X_pow_sub_C_ne_zero (mul_pos hm (pow_pos (Nat.pos_of_ne_zero hp0) _)) _
  rw [Polynomial.mem_normalizedFactors_iff hg0]
  simp only [minpoly.irreducible hxi, minpoly.monic hxi, true_and]
  rw [cycleFactor_dvd_iff_exists_slot hm heta hz (minpoly.irreducible hxi) (minpoly.monic hxi)]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k, _, hk⟩ := (finiteExtension_minpoly_eq_iff (eta ^ j.val * z) x).mp hj.symm
    obtain ⟨l, hl⟩ := cycleSlots_frobenius_iterate heta hm hz j k
    exact ⟨l, hl.symm.trans hk⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j,rfl⟩

/-- The normalized factor multiplicity of the minpoly of x is the
uniform inseparable length whenever x appears. -/
theorem cycleFactorCount_minpoly_eq_if_slot {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {p D m v : ℕ} [Fact p.Prime] [CharP K p] [NeZero D]
    {eta z : FiniteField.Extension K p D} {a : K}
    (heta : IsPrimitiveRoot eta m) (hm : 0 < m) (hmp : ¬p ∣ m) (ha : a ≠ 0)
    (hz : z ^ (m * p ^ v) = algebraMap K (FiniteField.Extension K p D) a)
    (x : FiniteField.Extension K p D) :
    haveI := Classical.decEq (FiniteField.Extension K p D)
    (normalizedFactors (X ^ (m * p ^ v) - C a : K[X])).count (minpoly K x) =
      if ∃ j : Fin m, eta ^ j.val * z = x then p ^ v else 0 := by
  classical
  let E := FiniteField.Extension K p D
  have : CharP E p := charP_of_injective_algebraMap' K p
  have hxi : IsIntegral K x := (inferInstance : Normal K E).isIntegral x
  rw [cycleBinomial_normalizedFactorCount hm hmp ha heta hz
    (minpoly.irreducible hxi) (minpoly.monic hxi)]
  have he : (∃ j : Fin m, minpoly K x = minpoly K (eta ^ j.val * z)) ↔
      ∃ j : Fin m, eta ^ j.val * z = x := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, _, hk⟩ := (finiteExtension_minpoly_eq_iff (eta ^ j.val * z) x).mp hj.symm
      obtain ⟨l, hl⟩ := cycleSlots_frobenius_iterate heta hm hz j k
      exact ⟨l, hl.symm.trans hk⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j,rfl⟩
  split
  · next h => rw [if_pos (he.mp h)]
  · next h => rw [if_neg (fun hh => h (he.mpr hh))]

end EvolutionPORC

open scoped BigOperators
open Polynomial

namespace EvolutionPORC

/-- A finite family of primary cyclic modules indexed by block. -/
abbrev PrimaryFamily {ι : Type*} (R : Type*) [CommRing R] (f : R) (len : ι → ℕ) :=
  (i : ι) → CyclicQuotient R (f ^ (len i + 1))

private theorem primaryIdeal_le_residueIdeal {R : Type*} [CommRing R] (f : R) (n : ℕ) :
    Ideal.span ({f ^ (n+1)} : Set R) ≤ Ideal.span ({f} : Set R) := by
  rw [Ideal.span_singleton_le_span_singleton]
  exact dvd_pow_self f (by omega)

/-- The common residue quotient of a primary cyclic block. -/
def primaryResidueAt {R : Type*} [CommRing R] (f : R) (n : ℕ) :
    CyclicQuotient R (f ^ (n+1)) →ₐ[R] CyclicQuotient R f :=
  Ideal.Quotient.factorₐ R (primaryIdeal_le_residueIdeal f n)

private theorem primaryResidueAt_mk {R : Type*} [CommRing R] (f : R) (n : ℕ) (x : R) :
    primaryResidueAt f n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := rfl

private theorem primaryResidueAt_eq_zero_iff {R : Type*} [CommRing R] (f : R) (n : ℕ)
    (x : CyclicQuotient R (f ^ (n+1))) :
    primaryResidueAt f n x = 0 ↔ ∃ y, x = f • y := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [primaryResidueAt_mk, Ideal.Quotient.eq_zero_iff_dvd] at h
    obtain ⟨v, rfl⟩ := h
    exact ⟨Ideal.Quotient.mk _ v, (cyclicMk_smul _ _ _).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [cyclicMk_smul, primaryResidueAt_mk, Ideal.Quotient.eq_zero_iff_dvd]
    exact dvd_mul_right _ _

/-- The residue matrix takes the images of the cyclic generators as columns. -/
def primaryResidueMatrix {R ι : Type*} [CommRing R] [DecidableEq ι]
    (f : R) (len : ι → ℕ) (T : Module.End R (PrimaryFamily R f len)) :
    Matrix ι ι (CyclicQuotient R f) :=
  fun i j => primaryResidueAt f (len i) (T (Pi.single j 1) i)

theorem primaryResidue_action {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : R) (len : ι → ℕ) (T : Module.End R (PrimaryFamily R f len))
    (x : PrimaryFamily R f len) (i : ι) :
    primaryResidueAt f (len i) (T x i) =
      ∑ j, primaryResidueMatrix f len T i j * primaryResidueAt f (len j) (x j) := by
  classical
  choose a ha using (fun j => Ideal.Quotient.mk_surjective (x j))
  have hx : (∑ j : ι, a j • (Pi.single j 1 : PrimaryFamily R f len)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simpa only [Pi.smul_apply, Pi.single_eq_same, cyclic_smul_one] using ha j
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj.symm]
    · simp
  calc
    _ = primaryResidueAt f (len i)
          (T (∑ j : ι, a j • (Pi.single j 1 : PrimaryFamily R f len)) i) := by rw [hx]
    _ = _ := by
      rw [map_sum, Finset.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, Pi.smul_apply, ← ha j, primaryResidueAt_mk]
      change (primaryResidueAt f (len i)).toLinearMap (a j • T (Pi.single j 1) i) = _
      rw [LinearMap.map_smul]
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk (Ideal.span ({f} : Set R)) (a j) * _ = _
      exact mul_comm _ _

/-- Passing an endomorphism to its residue matrix is multiplicative. -/
def primaryResidueRingHom {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : R) (len : ι → ℕ) :
    Module.End R (PrimaryFamily R f len) →+* Matrix ι ι (CyclicQuotient R f) where
  toFun := primaryResidueMatrix f len
  map_zero' := by ext i j; simp [primaryResidueMatrix]
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [primaryResidueMatrix]
    · simp [primaryResidueMatrix, h]
  map_add' S T := by
    ext i j
    exact map_add _ _ _
  map_mul' S T := by
    ext i j
    change primaryResidueAt _ _ (S (T (Pi.single j 1)) i) = _
    rw [primaryResidue_action]
    rfl

/-- Every residue endomorphism preserves the increasing block-length
filtration. An entry from a shorter block into a longer block is zero. -/
theorem primaryResidueMatrix_blockTriangular {R ι : Type*} [CommRing R] [IsDomain R]
    [DecidableEq ι] {f : R} (hf : f ≠ 0) (len : ι → ℕ)
    (T : Module.End R (PrimaryFamily R f len)) :
    (primaryResidueMatrix f len T).BlockTriangular len := by
  intro i j hij
  have hgen : f ^ (len j + 1) • (Pi.single j 1 : PrimaryFamily R f len) = 0 := by
    funext l
    by_cases hl : l = j
    · subst l
      simp [cyclic_smul_one]
    · simp [Pi.single_eq_of_ne hl]
  have hy : f ^ (len j + 1) • T (Pi.single j 1) i = 0 := by
    have h := congrArg (fun x : PrimaryFamily R f len => x i) (congrArg T hgen)
    simp only [LinearMap.map_smul, LinearMap.map_zero, Pi.smul_apply, Pi.zero_apply] at h
    exact h
  unfold primaryResidueMatrix
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (T (Pi.single j 1) i)
  rw [← hu, cyclicMk_smul, Ideal.Quotient.eq_zero_iff_dvd,
    pow_dvd_pow_mul_iff hf (show len j + 1 ≤ len i + 1 by omega)] at hy
  rw [← hu, primaryResidueAt_mk, Ideal.Quotient.eq_zero_iff_dvd]
  exact (dvd_pow_self f (show len i + 1 - (len j + 1) ≠ 0 by omega)).trans hy

private theorem matrix_pow_entry_eq_zero_of_strict_blocks {R ι : Type*} [Semiring R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (len : ι → ℕ)
    (hM : ∀ i j, len j ≤ len i → M i j = 0) (k : ℕ) :
    ∀ i j, len j < len i + k → (M ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne]
    intro eq
    subst j
    omega
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : len a < len i + k
    · rw [ih i a ha, zero_mul]
    · rw [hM a j (by omega), mul_zero]

/-- A strictly block triangular matrix is nilpotent. -/
theorem nilpotent_of_strict_blocks {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (len : ι → ℕ) (hM : ∀ i j, len j ≤ len i → M i j = 0) :
    IsNilpotent M := by
  let L := Finset.univ.sup len
  refine ⟨L + 1, ?_⟩
  ext i j
  apply matrix_pow_entry_eq_zero_of_strict_blocks M len hM
  have hbound : len j ≤ L := Finset.le_sup (Finset.mem_univ j)
  omega

/-- Nilpotence of a primary residue endomorphism lifts to the original family.
Once a power maps into f times the family, further powers raise the common
divisibility until it exceeds every block length. -/
theorem primaryEnd_nilpotent_of_residue_nilpotent {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (f : R) (len : ι → ℕ)
    (T : Module.End R (PrimaryFamily R f len))
    (hres : IsNilpotent (primaryResidueRingHom f len T)) : IsNilpotent T := by
  classical
  let L := Finset.univ.sup len + 1
  obtain ⟨k, hk⟩ := hres
  have hTk : primaryResidueRingHom f len (T ^ k) = 0 := by rwa [map_pow]
  have hdiv (x : PrimaryFamily R f len) : ∃ y : PrimaryFamily R f len, (T ^ k) x = f • y := by
    have H (i : ι) : primaryResidueAt f (len i) ((T ^ k) x i) = 0 := by
      rw [primaryResidue_action]
      change (∑ j, (primaryResidueRingHom f len (T ^ k)) i j *
        primaryResidueAt f (len j) (x j)) = 0
      simp [hTk]
    choose y hy using (fun i => (primaryResidueAt_eq_zero_iff f (len i) _).mp (H i))
    exact ⟨y, funext hy⟩
  have hiter (m : ℕ) (x : PrimaryFamily R f len) :
      ∃ y : PrimaryFamily R f len, (T ^ (k*m)) x = (f ^ m) • y := by
    induction m generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ m ih =>
      obtain ⟨y, hy⟩ := hdiv x
      obtain ⟨w, hw⟩ := ih y
      refine ⟨w, ?_⟩
      rw [Nat.mul_succ, pow_add, Module.End.mul_apply, hy, map_smul, hw, smul_smul, pow_succ']
  refine ⟨k*L, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := hiter L x
  rw [hy]
  funext i
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (y i)
  change f ^ L • y i = 0
  rw [← hu, cyclicMk_smul, Ideal.Quotient.eq_zero_iff_dvd]
  have hbound : len i ≤ Finset.univ.sup len := Finset.le_sup (Finset.mem_univ i)
  exact (pow_dvd_pow f (Nat.succ_le_succ hbound)).trans (dvd_mul_right _ _)

/-- The elements whose same-length residue blocks are all zero are nilpotent. -/
theorem primaryEnd_nilpotent_of_same_length_zero {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f : R} (hf : f ≠ 0) (len : ι → ℕ)
    (T : Module.End R (PrimaryFamily R f len))
    (hzero : ∀ i j, len i = len j → primaryResidueMatrix f len T i j = 0) :
    IsNilpotent T := by
  apply primaryEnd_nilpotent_of_residue_nilpotent f len T
  apply nilpotent_of_strict_blocks _ len
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | heq
  · exact primaryResidueMatrix_blockTriangular hf len T hlt
  · exact hzero i j heq.symm

/-- Diagonal parts of the residue matrix, grouped by the exact block length. -/
abbrev PrimaryGrade {ι : Type*} {B : ℕ} (len : ι → ℕ) (d : Fin B) :=
  { i : ι // len i = d.val }

private theorem diagonalBlock_mul {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    {len : ι → ℕ} {S T : Matrix ι ι A} (hS : S.BlockTriangular len)
    (hT : T.BlockTriangular len) {B : ℕ} (d : Fin B) (i j : PrimaryGrade len d) :
    (S * T) i.val j.val =
      (∑ k : PrimaryGrade len d, S i.val k.val * T k.val j.val) := by
  classical
  let F (k : ι) := S i.val k * T k j.val
  have hsum := Finset.sum_subtype (p := fun k : ι => len k = d.val)
    (F := inferInstanceAs (Fintype (PrimaryGrade len d)))
    ((Finset.univ : Finset ι).filter fun k => len k = d.val) (by simp) F
  change (∑ k : ι, F k) = ∑ k : PrimaryGrade len d, F k.val
  rw [← hsum]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  have hkd : len k ≠ d.val := fun eq => hk (by simp [eq])
  change S i.val k * T k j.val = 0
  by_cases hlt : len k < d.val
  · have hlt' : len k < len i.val := i.property.symm ▸ hlt
    rw [hS hlt', zero_mul]
  · have hgt : d.val < len k := by omega
    have hgt' : len j.val < len k := j.property.symm ▸ hgt
    rw [hT hgt', mul_zero]

/-- Reduction on equal-length diagonal blocks is a homomorphism. -/
def primaryDiagonalRingHom {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f : R} (hf : f ≠ 0) (len : ι → ℕ) (B : ℕ) :
    Module.End R (PrimaryFamily R f len) →+*
      (d : Fin B) → Matrix (PrimaryGrade len d) (PrimaryGrade len d) (CyclicQuotient R f) where
  toFun T d i j := primaryResidueMatrix f len T i.val j.val
  map_zero' := by
    funext d
    ext i j
    exact congrFun (congrFun ((primaryResidueRingHom f len).map_zero) i.val) j.val
  map_one' := by
    funext d
    ext i j
    have h := congrFun (congrFun ((primaryResidueRingHom f len).map_one) i.val) j.val
    change _ = (1 : Matrix (PrimaryGrade len d) _ _) i j
    rw [show primaryResidueMatrix f len 1 i.val j.val = _ from h]
    simp only [Matrix.one_apply, Subtype.coe_inj]
  map_add' S T := by
    funext d
    ext i j
    exact congrFun (congrFun ((primaryResidueRingHom f len).map_add S T) i.val) j.val
  map_mul' S T := by
    funext d
    ext i j
    change primaryResidueRingHom f len (S*T) i.val j.val = _
    rw [map_mul]
    exact diagonalBlock_mul (primaryResidueMatrix_blockTriangular hf len S)
      (primaryResidueMatrix_blockTriangular hf len T) d i j

/-- Equal-size diagonal residue blocks lift independently. -/
theorem primaryDiagonalRingHom_surjective {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f : R} (hf : f ≠ 0) (len : ι → ℕ) {B : ℕ}
    (hB : ∀ i, len i < B) :
    Function.Surjective (primaryDiagonalRingHom hf len B) := by
  classical
  intro D
  let grad (i : ι) : Fin B := ⟨len i, hB i⟩
  let coeff (i j : ι) : CyclicQuotient R f :=
    if h : len i = len j then D (grad i) ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0
  choose a ha using (fun i j => Ideal.Quotient.mk_surjective (coeff i j))
  let col (j : ι) : PrimaryFamily R f len := fun i =>
    if len i = len j then Ideal.Quotient.mk _ (a i j) else 0
  have hcol (j : ι) : f ^ (len j + 1) • col j = 0 := by
    funext i
    change f ^ (len j + 1) • col j i = 0
    by_cases h : len i = len j
    · dsimp only [col]
      rw [if_pos h, cyclicMk_smul, Ideal.Quotient.eq_zero_iff_dvd, h]
      exact dvd_mul_right _ _
    · simp [col, h]
  let F (j : ι) : CyclicQuotient R (f ^ (len j + 1)) →ₗ[R] PrimaryFamily R f len :=
    (cyclicHomEquivAnnihilated _).symm ⟨col j, hcol j⟩
  have hF (j : ι) : F j 1 = col j :=
    congrArg Subtype.val ((cyclicHomEquivAnnihilated _).apply_symm_apply ⟨col j, hcol j⟩)
  let T := LinearMap.lsum R (fun j => CyclicQuotient R (f ^ (len j + 1))) R F
  refine ⟨T, ?_⟩
  funext d
  ext i j
  change primaryResidueAt f (len i.val) (T (Pi.single j.val 1) i.val) = D d i j
  have he : len i.val = len j.val := i.property.trans j.property.symm
  rw [show T (Pi.single j.val 1) = F j.val 1 from LinearMap.lsum_piSingle _ _ _ _ _ _, hF]
  simp only [col, if_pos he, primaryResidueAt_mk, ha]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hg : grad i = d := Fin.ext hi
  simp only [coeff, dif_pos he]
  subst d
  rfl

/-- The kernel of the diagonal residue homomorphism consists of nilpotent
endomorphisms. -/
theorem primaryDiagonalRingHom_kernel_nilpotent {R ι : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] {f : R} (hf : f ≠ 0) (len : ι → ℕ) {B : ℕ}
    (hB : ∀ i, len i < B) (T : Module.End R (PrimaryFamily R f len))
    (hzero : primaryDiagonalRingHom hf len B T = 0) : IsNilpotent T := by
  apply primaryEnd_nilpotent_of_same_length_zero hf len T
  intro i j hij
  let d : Fin B := ⟨len i, hB i⟩
  exact congrArg (fun M : (b : Fin B) → Matrix (PrimaryGrade len b)
      (PrimaryGrade len b) (CyclicQuotient R f) => M d ⟨i,rfl⟩ ⟨j,hij.symm⟩) hzero

end EvolutionPORC

namespace EvolutionPORC

open Polynomial
open scoped BigOperators

/-- The number of units of a square matrix ring over a finite field,
with any finite indexing set. -/
theorem natCard_matrix_units {K ι : Type*} [Field K] [Finite K]
    [Fintype ι] [DecidableEq ι] :
    Nat.card (Matrix ι ι K)ˣ =
      ∏ i : Fin (Nat.card ι), (Nat.card K ^ Nat.card ι - Nat.card K ^ i.val) := by
  classical
  let e : ι ≃ Fin (Nat.card ι) :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  rw [Nat.card_congr (Units.mapEquiv (Matrix.reindexRingEquiv K e).toMulEquiv).toEquiv]
  let : Fintype K := Fintype.ofFinite K
  simpa only [← Nat.card_eq_fintype_card] using (Matrix.card_GL_field (Nat.card ι) (𝔽 := K))

/-- The size of the primary centralizer is determined by field cardinality,
factor degree, and the multiset of block lengths. The equation is multiplied by
the size of the diagonal residue ring to avoid truncated natural division. -/
theorem card_primaryCentralizer_mul_residue {K ι : Type*} [Field K] [Finite K]
    [Fintype ι] [DecidableEq ι] {f : K[X]} (hf : f.Monic) (hfi : Irreducible f)
    (len : ι → ℕ) (B : ℕ) (hB : ∀ i, len i < B) :
    Nat.card (Module.End (K[X]) (PrimaryFamily K[X] f len))ˣ *
      (∏ d : Fin B, (Nat.card K ^ f.natDegree) ^ (Nat.card (PrimaryGrade len d) ^ 2)) =
    Nat.card K ^ (∑ i, ∑ j, f.natDegree * min (len j + 1) (len i + 1)) *
      ∏ d : Fin B, ∏ j : Fin (Nat.card (PrimaryGrade len d)),
        ((Nat.card K ^ f.natDegree) ^ Nat.card (PrimaryGrade len d) -
         (Nat.card K ^ f.natDegree) ^ j.val) := by
  classical
  let Q := AdjoinRoot f
  let R := Module.End (K[X]) (PrimaryFamily K[X] f len)
  let S := (d : Fin B) → Matrix (PrimaryGrade len d) (PrimaryGrade len d) Q
  let G (d : Fin B) := PrimaryGrade len d
  let : Fact (Irreducible f) := ⟨hfi⟩
  let : Module.Finite K Q := hf.finite_quotient
  let : Finite Q := Module.finite_of_finite K
  let fFam i := CyclicQuotient K[X] (f ^ (len i + 1))
  let : ∀ i, Module.Finite K (fFam i) := fun i => (hf.pow _).finite_quotient
  let : ∀ i, Finite (fFam i) := fun _ => Module.finite_of_finite K
  let : Finite R := Finite.of_injective _ DFunLike.coe_injective
  let : Finite S := inferInstanceAs (Finite ((d : Fin B) →
    Matrix (PrimaryGrade len d) (PrimaryGrade len d) Q))
  let φ : R →+* S := primaryDiagonalRingHom hf.ne_zero len B
  have hcQ : Nat.card Q = Nat.card K ^ f.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := K)]
    rw [show Module.finrank K Q = f.natDegree from finrank_quotient_span_eq_natDegree]
  have hcR : Nat.card R = Nat.card K ^
      (∑ i, ∑ j, f.natDegree * min (len j + 1) (len i + 1)) :=
    card_primaryEnd hf (fun i => len i + 1)
  have hcS : Nat.card S =
      ∏ d : Fin B, (Nat.card K ^ f.natDegree) ^ (Nat.card (G d) ^ 2) := by
    change Nat.card ((d : Fin B) → G d → G d → Q) = _
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro d _
    rw [Nat.card_fun, Nat.card_fun, hcQ, ← pow_mul, pow_two]
  have hcU : Nat.card Sˣ =
      ∏ d : Fin B, ∏ j : Fin (Nat.card (G d)),
        ((Nat.card K ^ f.natDegree) ^ Nat.card (G d) - (Nat.card K ^ f.natDegree) ^ j.val) := by
    rw [Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi]
    apply Finset.prod_congr rfl
    intro d _
    rw [natCard_matrix_units, hcQ]
  change Nat.card Rˣ * _ = _ * _
  rw [← hcS, ← hcR, ← hcU]
  exact PerfectEvolutionAlgebrasPORC.card_units_mul_card_of_surjective_ringHom_nilpotent_kernel φ
    (primaryDiagonalRingHom_surjective hf.ne_zero len hB)
    (primaryDiagonalRingHom_kernel_nilpotent hf.ne_zero len hB)

end EvolutionPORC

open scoped BigOperators
open Polynomial

namespace PerfectEvolutionAlgebrasPORC

private theorem clear_poly_bezout_denominators {ι : Type*} [Fintype ι]
    (B : ι → ℤ[X]) (u : ι → ℚ[X])
    (hu : (∑ i, u i * (B i).map (algebraMap ℤ ℚ)) = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ v : ι → ℤ[X], (∑ i, v i * B i) = C c := by
  classical
  let f := algebraMap ℤ ℚ
  let M := nonZeroDivisors ℤ
  let num (i : ι) : ℤ[X] := IsLocalization.integerNormalization M (u i)
  have hden (i : ι) : ∃ b ∈ M, (num i).map f = b • u i :=
    IsLocalization.integerNormalization_spec M (u i)
  choose b hb he using hden
  let c := ∏ i, b i
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (hb i)
  let factor (i : ι) := ∏ j ∈ Finset.univ.erase i, b j
  let v (i : ι) := C (factor i) * num i
  refine ⟨c, hc, v, ?_⟩
  apply Polynomial.map_injective f (IsFractionRing.injective ℤ ℚ)
  have map_v (i : ι) : (v i).map f = C (f c) * u i := by
    have hf : factor i * b i = c := by
      exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    change ((C (factor i) * num i).map f) = _
    rw [Polynomial.map_mul, Polynomial.map_C, he i, Algebra.smul_def]
    change C (f (factor i)) * (C (f (b i)) * u i) = _
    rw [← mul_assoc, ← C_mul, ← map_mul, hf]
  simp only [Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, map_v]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hu, mul_one]

private theorem polynomial_monic_gcd_integral {ι : Type*} [Fintype ι]
    (A : ι → ℤ[X]) (hA : ∃ i, (A i).Monic) :
    ∃ D : ℤ[X], D.Monic ∧ ∃ B : ι → ℤ[X], (∀ i, A i = D * B i) ∧
      ∃ c : ℤ, c ≠ 0 ∧ ∃ v : ι → ℤ[X], (∑ i, v i * B i) = C c := by
  classical
  let f := algebraMap ℤ ℚ
  let I := Ideal.span (Set.range fun i => (A i).map f)
  obtain ⟨j, hj⟩ := hA
  have hmem (i : ι) : (A i).map f ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have hI : I ≠ ⊥ := by
    intro hbot
    exact (hj.map f).ne_zero (by simpa [hbot] using hmem j)
  obtain ⟨Dq, hDq, hID⟩ := Polynomial.exists_monic_span I hI
  have hdiv (i : ι) : Dq ∣ (A i).map f := by
    simpa only [hID, Ideal.mem_span_singleton] using hmem i
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hj (hdiv j)
  simp only [hDq.leadingCoeff, C_1, mul_one] at hD
  have hDmonic : D.Monic :=
    (IsFractionRing.injective ℤ ℚ).monic_map_iff.mpr (hD.symm ▸ hDq)
  have hDdiv (i : ι) : D ∣ A i := by
    exact (Polynomial.map_dvd_map f (IsFractionRing.injective ℤ ℚ) hDmonic).mp
      (hD.symm ▸ hdiv i)
  choose B hB using hDdiv
  have hDqmem : Dq ∈ I := by rw [hID]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hDqmem
  have he : (∑ i, u i * (B i).map f) = 1 := by
    apply mul_left_cancel₀ hDq.ne_zero
    rw [Finset.mul_sum, mul_one]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hu
    rw [hB i, Polynomial.map_mul, hD]
    ring
  exact ⟨D, hDmonic, B, hB, clear_poly_bezout_denominators B u he⟩

private theorem eval_gcd_of_bezout_is_periodic {ι : Type*} [Fintype ι]
    (B v : ι → ℤ[X]) {c : ℤ} (hv : (∑ i, v i * B i) = C c)
    (q r : ℕ) (hqr : q % c.natAbs = r % c.natAbs) :
    Finset.univ.gcd (fun i => (B i).eval (q : ℤ)) =
      Finset.univ.gcd (fun i => (B i).eval (r : ℤ)) := by
  classical
  let g (n : ℕ) := Finset.univ.gcd (fun i => (B i).eval (n : ℤ))
  have hdc (n : ℕ) : g n ∣ (c.natAbs : ℤ) := by
    apply Int.dvd_natAbs.mpr
    have hd : g n ∣ ∑ i, (v i).eval (n : ℤ) * (B i).eval (n : ℤ) :=
      Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (Finset.gcd_dvd hi) _
    have hs := congrArg (eval (n : ℤ)) hv
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hs
    exact hs ▸ hd
  have hqz : (q : ZMod c.natAbs) = (r : ZMod c.natAbs) :=
    (ZMod.natCast_eq_natCast_iff q r c.natAbs).mpr hqr
  have hd (i : ι) : (c.natAbs : ℤ) ∣ (B i).eval (q : ℤ) - (B i).eval (r : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c.natAbs).mp
    let f : ℤ →+* ZMod c.natAbs := Int.castRingHom _
    change f ((B i).eval (r : ℤ)) = f ((B i).eval (q : ℤ))
    rw [← Polynomial.eval_map_apply f, ← Polynomial.eval_map_apply f]
    congr 1
    simpa only [f, Int.coe_castRingHom, Int.cast_natCast] using hqz.symm
  change g q = g r
  have gn (n : ℕ) : gcd (c.natAbs : ℤ) (g n) = g n :=
    (gcd_eq_right_iff _ _ (Int.normalize_of_nonneg Finset.Int.finsetGcd_nonneg)).mpr (hdc n)
  simpa only [show Finset.univ.gcd (fun i => (B i).eval (q : ℤ)) = g q from rfl,
    show Finset.univ.gcd (fun i => (B i).eval (r : ℤ)) = g r from rfl, gn] using
    (Finset.gcd_eq_of_dvd_sub (s := (Finset.univ : Finset ι)) fun i _ => hd i)

private theorem monic_eval_eventually_nonneg (D : ℤ[X]) (hD : D.Monic) :
    ∃ cutoff : ℕ, ∀ q ≥ cutoff, 0 ≤ D.eval (q : ℤ) := by
  let DR : ℝ[X] := D.map (Int.castRingHom ℝ)
  have hR : DR.Monic := hD.map _
  have hpos : ∀ᶠ x : ℝ in Filter.atTop, 0 ≤ DR.eval x := by
    by_cases hd : DR.natDegree = 0
    · have hone := Polynomial.eq_one_of_monic_natDegree_zero hR hd
      simp [hone]
    · have hdeg : 0 < DR.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
      have hlc : 0 ≤ DR.leadingCoeff := by simp [hR.leadingCoeff]
      exact (DR.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).eventually_ge_atTop 0
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 hpos
  obtain ⟨cutoff, hcutoff⟩ := exists_nat_ge d
  refine ⟨cutoff, fun q hq => ?_⟩
  have hh := hd q (le_trans hcutoff (Nat.cast_le.mpr hq))
  have he : DR.eval (q : ℝ) = Int.cast (Polynomial.eval (q : ℤ) D) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      (Polynomial.eval_map_apply (Int.castRingHom ℝ) (p := D) (q : ℤ))
  rw [he] at hh
  exact_mod_cast hh

/-- A finite family of integral polynomials with a monic member has an eventual
polynomial gcd on each residue class. The gcd here is the nonnegative integer gcd
of all pointwise evaluations. -/
theorem eval_gcd_eventually_porc {ι : Type*} [Fintype ι]
    (A : ι → ℤ[X]) (hA : ∃ i, (A i).Monic) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℚ[X], ∃ cutoff : ℕ, ∀ q ≥ cutoff,
      ((Finset.univ.gcd (fun i => (A i).eval (q : ℤ)) : ℤ) : ℚ) =
        (P (q % m)).eval (q : ℚ) := by
  classical
  obtain ⟨D, hD, B, hB, c, hc, v, hv⟩ := polynomial_monic_gcd_integral A hA
  obtain ⟨cutoff, hcutoff⟩ := monic_eval_eventually_nonneg D hD
  let g (n : ℕ) := Finset.univ.gcd fun i => (B i).eval (n : ℤ)
  let P (a : ℕ) := (D.map (algebraMap ℤ ℚ)) * C (g a : ℚ)
  refine ⟨c.natAbs, Int.natAbs_pos.mpr hc, P, cutoff, fun q hq => ?_⟩
  have hperiod : g q = g (q % c.natAbs) :=
    eval_gcd_of_bezout_is_periodic B v hv q (q % c.natAbs) (Nat.mod_mod q c.natAbs).symm
  have he : (Finset.univ.gcd (fun i => (A i).eval (q : ℤ))) = D.eval (q : ℤ) * g q := by
    simp_rw [hB, Polynomial.eval_mul]
    rw [Finset.gcd_mul_left, Int.normalize_of_nonneg (hcutoff q hq)]
  have hcast : (D.map (algebraMap ℤ ℚ)).eval (q : ℚ) = Int.cast (Polynomial.eval (q : ℤ) D) := by
    simpa only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast] using
      (Polynomial.eval_map_apply (algebraMap ℤ ℚ) (p := D) (q : ℤ))
  rw [he, hperiod]
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, hcast, Int.cast_mul]

end PerfectEvolutionAlgebrasPORC

open Module
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

/-- The rows of the exponent matrix together with the modulus times the standard basis. -/
def exponentLatticeRows {J K : Type*} [DecidableEq K]
    (A : J → K → ℤ) (m : ℕ) : J ⊕ K → K → ℤ :=
  Sum.elim A (fun j => (m : ℤ) • Pi.single j (1 : ℤ))

private theorem span_det_dvd_of_generators {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] (u : I → K → ℤ) (d : ℤ)
    (hu : ∀ g : K → I, d ∣ (Pi.basisFun ℤ K).det (fun i => u (g i)))
    (v : K → K → ℤ) (hv : ∀ i, v i ∈ Submodule.span ℤ (Set.range u)) :
    d ∣ (Pi.basisFun ℤ K).det v := by
  classical
  have hv' (i : K) : ∃ c : I → ℤ, ∑ j, c j • u j = v i :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hv i)
  choose c hc using hv'
  rw [← show (fun i => ∑ j, c i j • u j) = v from funext hc]
  change d ∣ (Pi.basisFun ℤ K).det.toMultilinearMap (fun i => ∑ j, c i j • u j)
  rw [MultilinearMap.map_sum]
  refine Finset.dvd_sum fun g _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact dvd_mul_of_dvd_right (hu g) _

private theorem exponentLattice_range_le {J K : Type*} [Fintype K] [DecidableEq K]
    (A : J → K → ℤ) (m : ℕ) :
    LinearMap.range (LinearMap.lsmul ℤ (K → ℤ) (m : ℤ)) ≤
      Submodule.span ℤ (Set.range (exponentLatticeRows A m)) := by
  rintro _ ⟨v, rfl⟩
  let N := Submodule.span ℤ (Set.range (exponentLatticeRows A m))
  change (m : ℤ) • v ∈ N
  have hv : (m : ℤ) • v = ∑ i, v i • exponentLatticeRows A m (Sum.inr i) := by
    ext j
    simp [exponentLatticeRows, Pi.single_apply, Finset.sum_ite_eq, mul_comm]
  rw [hv]
  exact Submodule.sum_mem N fun i _ => Submodule.smul_mem N _ <|
    Submodule.subset_span (Set.mem_range_self _)

private theorem exponentLattice_has_basis {J K : Type*} [Fintype K] [DecidableEq K]
    (A : J → K → ℤ) {m : ℕ} (hm : m ≠ 0) :
    Nonempty (Basis K ℤ (Submodule.span ℤ (Set.range (exponentLatticeRows A m)))) := by
  classical
  let N := Submodule.span ℤ (Set.range (exponentLatticeRows A m))
  let f := LinearMap.lsmul ℤ (K → ℤ) (m : ℤ)
  let g : (K → ℤ) →ₗ[ℤ] N := f.codRestrict N (fun v => exponentLattice_range_le A m
    (LinearMap.mem_range_self f v))
  have hgi : Function.Injective g := by
    intro v w h
    have hf := congrArg (fun x : N => (x : K → ℤ)) h
    funext i
    apply mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hm)
    exact congrFun hf i
  have hrank := le_antisymm (Submodule.finrank_le N)
    (LinearMap.finrank_le_finrank_of_injective hgi)
  obtain ⟨_, _, b, _⟩ := N.exists_smith_normal_form_of_rank_eq (Pi.basisFun ℤ K) hrank
  exact ⟨b⟩

/-- The index of the row lattice is the gcd of all its maximal determinant minors.
Allowing row selections with repetitions only adds zero determinants. -/
theorem exponentLattice_quotient_card_eq_minor_gcd {J K : Type*} [Fintype J] [Fintype K]
    [DecidableEq K] (A : J → K → ℤ) {m : ℕ} (hm : m ≠ 0) :
    Nat.card ((K → ℤ) ⧸ Submodule.span ℤ (Set.range (exponentLatticeRows A m))) =
      (Finset.univ.gcd (fun g : K → J ⊕ K => (Matrix.of (fun i =>
        exponentLatticeRows A m (g i))).det)).natAbs := by
  classical
  let u := exponentLatticeRows A m
  let N := Submodule.span ℤ (Set.range u)
  let b := Pi.basisFun ℤ K
  obtain ⟨bN⟩ := exponentLattice_has_basis A hm
  let d := b.det (fun i => (bN i : K → ℤ))
  let g := Finset.univ.gcd (fun f : K → J ⊕ K => b.det (fun i => u (f i)))
  simp_rw [← Pi.basisFun_det_apply]
  change Nat.card ((K → ℤ) ⧸ N) = g.natAbs
  rw [← Submodule.natAbs_det_basis_change b N bN]
  change d.natAbs = g.natAbs
  apply Int.natAbs_eq_iff_associated.mpr
  apply associated_of_dvd_dvd
  · apply Finset.dvd_gcd
    intro f _
    let w (i : K) : N := ⟨u (f i), Submodule.subset_span (Set.mem_range_self _)⟩
    let detN := b.det.compLinearMap N.subtype
    have he := congrArg (fun a : N [⋀^K]→ₗ[ℤ] ℤ => a w)
      (AlternatingMap.eq_smul_basis_det bN detN)
    change b.det (fun i => u (f i)) = d * bN.det w at he
    exact ⟨_, he⟩
  · apply span_det_dvd_of_generators u g
    · intro f
      exact Finset.gcd_dvd (Finset.mem_univ f)
    · exact fun i => (bN i).property

private noncomputable def exponentLattice_homEquiv {J K E : Type*} [Field E]
    [Fintype K] [DecidableEq K] [Finite E] (A : J → K → ℤ) :
    {x : K → Eˣ // ∀ i, ∏ j, (x j) ^ (A i j) = 1} ≃
       (((K → ℤ) ⧸ Submodule.span ℤ
          (Set.range (exponentLatticeRows A (Nat.card Eˣ)))) →ₗ[ℤ] Additive Eˣ) := by
  classical
  let N := Submodule.span ℤ (Set.range (exponentLatticeRows A (Nat.card Eˣ)))
  let b := Pi.basisFun ℤ K
  let f (x : K → Eˣ) : (K → ℤ) →ₗ[ℤ] Additive Eˣ :=
    b.constr ℤ (fun j => Additive.ofMul (x j))
  have hf (x : K → Eˣ) (v : K → ℤ) :
      f x v = Additive.ofMul (∏ j, (x j) ^ (v j)) := by
    change (b.constr ℤ (fun j => Additive.ofMul (x j))) v = _
    rw [Basis.constr_apply_fintype]
    simp only [Basis.equivFun_apply, b, Pi.basisFun_repr, ofMul_prod, ofMul_zpow]
  have hfker (x : {x : K → Eˣ // ∀ i, ∏ j, (x j) ^ (A i j) = 1}) :
      N ≤ LinearMap.ker (f x.1) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    cases i with
    | inl i => exact (hf x.1 _).trans (congrArg Additive.ofMul (x.2 i))
    | inr i =>
      have hrow : exponentLatticeRows A (Nat.card Eˣ) (Sum.inr i) =
          (Nat.card Eˣ : ℤ) • b i := by
        simp [exponentLatticeRows, b, Pi.basisFun_apply]
      rw [hrow, map_smul]
      change (Nat.card Eˣ : ℤ) • (b.constr ℤ (fun j => Additive.ofMul (x.1 j))) (b i) = 0
      rw [Basis.constr_basis]
      change Additive.ofMul (x.1 i ^ (Nat.card Eˣ : ℤ)) = Additive.ofMul 1
      rw [zpow_natCast, pow_card_eq_one']
  refine {
    toFun := fun x => N.liftQ (f x.1) (hfker x)
    invFun := fun y => ⟨fun j => (y (N.mkQ (b j))).toMul, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro i
    let x (j : K) := (y (N.mkQ (b j))).toMul
    have hfy : f x = y.comp N.mkQ := by
      apply b.ext
      intro j
      change (b.constr ℤ (fun i => Additive.ofMul (x i))) (b j) = y (N.mkQ (b j))
      rw [Basis.constr_basis]
      rfl
    have hk : f x (A i) = 0 := by
      rw [hfy, LinearMap.comp_apply]
      have hm : A i ∈ N := Submodule.subset_span
        (Set.mem_range_self (Sum.inl i))
      simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hm, map_zero]
    exact Additive.ofMul.injective ((hf x (A i)).symm.trans hk)
  · intro x
    apply Subtype.ext
    funext j
    change (N.liftQ (f x.1) (hfker x) (N.mkQ (b j))).toMul = x.1 j
    rw [← LinearMap.comp_apply, Submodule.liftQ_mkQ]
    change ((b.constr ℤ (fun i => Additive.ofMul (x.1 i))) (b j)).toMul = x.1 j
    rw [Basis.constr_basis]
    rfl
  · intro y
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := N.mkQ_surjective z
    let x (j : K) := (y (N.mkQ (b j))).toMul
    have hfy : f x = y.comp N.mkQ := by
      apply b.ext
      intro j
      change (b.constr ℤ (fun i => Additive.ofMul (x i))) (b j) = y (N.mkQ (b j))
      rw [Basis.constr_basis]
      rfl
    change N.liftQ (f x) _ (N.mkQ v) = y (N.mkQ v)
    rw [← LinearMap.comp_apply, Submodule.liftQ_mkQ, hfy, LinearMap.comp_apply]

/-- The number of solutions of a finite system of homogeneous monomial equations
over the units of a finite field is a pointwise gcd of integer determinants. -/
theorem monomial_system_card_eq_minor_gcd {J K E : Type*} [Field E] [Finite E]
    [Fintype J] [Fintype K] [DecidableEq K] (A : J → K → ℤ) :
    Nat.card {x : K → Eˣ // ∀ i, ∏ j, (x j) ^ (A i j) = 1} =
      (Finset.univ.gcd (fun g : K → J ⊕ K => (Matrix.of (fun i =>
        exponentLatticeRows A (Nat.card Eˣ) (g i))).det)).natAbs := by
  classical
  let m := Nat.card Eˣ
  have hm : m ≠ 0 := Nat.card_pos.ne'
  let : NeZero m := ⟨hm⟩
  let N := Submodule.span ℤ (Set.range (exponentLatticeRows A m))
  let Q := (K → ℤ) ⧸ N
  let : Finite Q := Finite.of_surjective
    (Submodule.factor (exponentLattice_range_le A m))
    (Submodule.factor_surjective (exponentLattice_range_le A m))
  have hs : Monoid.exponent (Multiplicative Q) ∣ m := by
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro x
    change m • x.toAdd = 0
    obtain ⟨v, hv⟩ := N.mkQ_surjective x.toAdd
    rw [← hv, ← map_nsmul]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    exact exponentLattice_range_le A m
      ⟨v, by simp [Nat.cast_smul_eq_nsmul]⟩
  have hroot : rootsOfUnity m E = ⊤ := by
    ext x
    simp only [mem_rootsOfUnity, Subgroup.mem_top, iff_true]
    exact pow_card_eq_one'
  let : HasEnoughRootsOfUnity E m := HasEnoughRootsOfUnity.of_card_le (by
    rw [hroot, Subgroup.card_top])
  let : HasEnoughRootsOfUnity E (Monoid.exponent (Multiplicative Q)) :=
    HasEnoughRootsOfUnity.of_dvd E hs
  have hduality := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative Q) E
  have eqv := (exponentLattice_homEquiv (E := E) A).trans <|
    (addMonoidHomLequivInt ℤ).symm.toEquiv.trans MonoidHom.toAdditiveRight.symm
  calc
    _ = Nat.card (Multiplicative Q →* Eˣ) := Nat.card_congr eqv
    _ = Nat.card Q := hduality
    _ = _ := exponentLattice_quotient_card_eq_minor_gcd A hm

end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

private noncomputable def exponentLatticePolynomialRows {J K : Type*} [DecidableEq K]
    (A : J → K → ℤ[X]) (D : ℕ) : J ⊕ K → K → ℤ[X] :=
  Sum.elim A (fun i j => if i = j then X ^ D - 1 else 0)

private theorem exponentLatticePolynomialRows_eval {J K : Type*} [DecidableEq K]
    (A : J → K → ℤ[X]) (D : ℕ) {q : ℕ} (hq : 1 ≤ q) (i : J ⊕ K) (j : K) :
    (exponentLatticePolynomialRows A D i j).eval (q : ℤ) =
      exponentLatticeRows (fun a b => (A a b).eval (q : ℤ)) (q ^ D - 1) i j := by
  have hc : ((q ^ D - 1 : ℕ) : ℤ) = (q : ℤ) ^ D - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow D q hq), Nat.cast_pow, Nat.cast_one]
  cases i with
  | inl i => rfl
  | inr i =>
    by_cases h : i = j
    · subst j
      simp [exponentLatticePolynomialRows, exponentLatticeRows, hc]
    · simp [exponentLatticePolynomialRows, exponentLatticeRows, h, Ne.symm h]

/-- For polynomial exponent entries and unit-group size q^D-1, the homogeneous
monomial equations have polynomial solution counts on each residue class for all
sufficiently large q. The same modulus works for all fields with that unit count. -/
theorem monomial_equations_eventually_porc {J K : Type*} [Fintype J] [Fintype K]
    [DecidableEq K] (A : J → K → ℤ[X]) (D : ℕ) (hD : 0 < D) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℚ[X], ∃ cutoff : ℕ,
      ∀ q ≥ cutoff, ∀ (E : Type*) [Field E] [Finite E],
        Nat.card Eˣ = q ^ D - 1 →
          ((Nat.card {x : K → Eˣ //
              ∀ i, ∏ j, (x j) ^ ((A i j).eval (q : ℤ)) = 1}) : ℚ) =
            (P (q % m)).eval (q : ℚ) := by
  classical
  let minors (g : K → J ⊕ K) : ℤ[X] :=
    (Matrix.of (fun i => exponentLatticePolynomialRows A D (g i))).det
  have hmonic : ∃ g, (minors g).Monic := by
    refine ⟨Sum.inr, ?_⟩
    have he : Matrix.of (fun i : K => exponentLatticePolynomialRows A D (Sum.inr i)) =
        Matrix.diagonal (fun _ : K => (X : ℤ[X]) ^ D - 1) := by
      ext i j
      simp [exponentLatticePolynomialRows, Matrix.diagonal_apply]
    change (Matrix.of (fun i : K => exponentLatticePolynomialRows A D (Sum.inr i))).det.Monic
    rw [he, Matrix.det_diagonal]
    apply Polynomial.monic_prod_of_monic
    intro _ _
    simpa only [C_1] using (Polynomial.monic_X_pow_sub_C (1 : ℤ) hD.ne')
  obtain ⟨m, hm, P, cutoff, hP⟩ := eval_gcd_eventually_porc minors hmonic
  refine ⟨m, hm, P, max 1 cutoff, fun q hq E _ _ hE => ?_⟩
  rw [monomial_system_card_eq_minor_gcd, hE]
  have hmin (g : K → J ⊕ K) :
      (minors g).eval (q : ℤ) =
        (Matrix.of (fun i => exponentLatticeRows (fun a b => (A a b).eval (q : ℤ))
          (q ^ D - 1) (g i))).det := by
    change (Polynomial.evalRingHom (q : ℤ))
       (Matrix.of (fun i => exponentLatticePolynomialRows A D (g i))).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact exponentLatticePolynomialRows_eval A D (le_trans (le_max_left _ _) hq) (g i) j
  simp_rw [← hmin]
  have hg : (0 : ℤ) ≤ Finset.univ.gcd (fun g => (minors g).eval (q : ℤ)) :=
    Finset.Int.finsetGcd_nonneg
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hg]
  exact hP q (le_trans (le_max_right _ _) hq)

private theorem card_monomial_pattern_eq_sum {J K L E : Type*} [Field E] [Finite E]
    [Fintype K] [Fintype L] (A : J → K → ℤ) (B : L → K → ℤ) :
    ((Nat.card {x : K → Eˣ // (∀ i, ∏ j, x j ^ A i j = 1) ∧
        (∀ i, ∏ j, x j ^ B i j ≠ 1)}) : ℤ) =
      ∑ s : Finset L, (-1 : ℤ) ^ s.card *
        (Nat.card {x : K → Eˣ // ∀ i : J ⊕ {l // l ∈ s},
          ∏ j, x j ^ (Sum.elim A (fun l => B l.1) i) j = 1} : ℤ) := by
  classical
  let T := {x : K → Eˣ // ∀ i, ∏ j, x j ^ A i j = 1}
  let : Fintype T := Fintype.ofFinite T
  let S (i : L) : Finset T := Finset.univ.filter fun x => ∏ j, x.1 j ^ B i j = 1
  have hS (i : L) (x : T) : x ∈ S i ↔ ∏ j, x.1 j ^ B i j = 1 := by simp [S]
  have H₁ (x : T) : x ∈ (Finset.univ : Finset L).inf (fun i => (S i)ᶜ) ↔
      ∀ i : L, ∏ j, x.1 j ^ B i j ≠ 1 := by
    simp only [Finset.mem_inf, Finset.mem_univ, true_implies, Finset.mem_compl, hS]
  let e₁ : {x : K → Eˣ // (∀ i, ∏ j, x j ^ A i j = 1) ∧
          (∀ i, ∏ j, x j ^ B i j ≠ 1)} ≃ ↥((Finset.univ : Finset L).inf (fun i => (S i)ᶜ)) := {
    toFun := fun x => ⟨⟨x.1, x.2.1⟩, (H₁ _).mpr x.2.2⟩
    invFun := fun x => ⟨x.1.1, x.1.2, (H₁ _).mp x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have H₂ (s : Finset L) (x : T) : x ∈ s.inf S ↔
      ∀ i ∈ s, ∏ j, x.1 j ^ B i j = 1 := by
    simp only [Finset.mem_inf, hS]
  let e₂ (s : Finset L) : {x : K → Eˣ // ∀ i : J ⊕ {l // l ∈ s},
        ∏ j, x j ^ (Sum.elim A (fun l => B l.1) i) j = 1} ≃ ↥(s.inf S) := {
    toFun := fun x => ⟨⟨x.1, fun i => x.2 (Sum.inl i)⟩,
      (H₂ _ _).mpr (fun i hi => x.2 (Sum.inr ⟨i, hi⟩))⟩
    invFun := fun x => ⟨x.1.1,
      fun i => Sum.casesOn i x.1.2 (fun l => (H₂ _ _).mp x.2 l.1 l.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr e₁, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp_rw [Nat.card_congr (e₂ _), Nat.card_eq_fintype_card, Fintype.card_coe]
  simpa only [Finset.powerset_univ] using
    Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset L) S

/-- A fixed Boolean pattern of homogeneous monomial equations and inequations
has eventual polynomial counts on every residue class. -/
theorem monomial_pattern_eventually_porc {J K L : Type*}
    [Fintype J] [Fintype K] [Fintype L] [DecidableEq K]
    (A : J → K → ℤ[X]) (B : L → K → ℤ[X]) (D : ℕ) (hD : 0 < D) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℚ[X], ∃ cutoff : ℕ,
      ∀ q ≥ cutoff, ∀ (E : Type*) [Field E] [Finite E],
        Nat.card Eˣ = q ^ D - 1 →
          ((Nat.card {x : K → Eˣ //
              (∀ i, ∏ j, (x j) ^ ((A i j).eval (q : ℤ)) = 1) ∧
              (∀ i, ∏ j, (x j) ^ ((B i j).eval (q : ℤ)) ≠ 1)}) : ℚ) =
            (P (q % m)).eval (q : ℚ) := by
  classical
  have hpieces (s : Finset L) := monomial_equations_eventually_porc
    (Sum.elim A (fun i : {l // l ∈ s} => B i.1)) D hD
  choose m hm P n hn using hpieces
  let M := ∏ s : Finset L, m s
  let N := Finset.univ.sup n
  let Q (a : ℕ) : ℚ[X] := ∑ s : Finset L, C ((-1 : ℚ) ^ s.card) * P s (a % m s)
  refine ⟨M, Finset.prod_pos fun s _ => hm s, Q, N, ?_⟩
  intro q hq E _ _ hE
  have ht := card_monomial_pattern_eq_sum (E := E)
    (fun i j => (A i j).eval (q : ℤ)) (fun i j => (B i j).eval (q : ℤ))
  have hsum := congrArg (Int.castRingHom ℚ) ht
  simp only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hsum
  rw [hsum]
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  have hdvd : m s ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ s)
  have hmod : q % M % m s = q % m s := Nat.mod_mod_of_dvd q hdvd
  rw [hmod]
  have hns : n s ≤ q := (Finset.le_sup (Finset.mem_univ s)).trans hq
  have he (i : J ⊕ {l // l ∈ s}) (j : K) :
      ((Sum.elim A (fun l => B l.1) i) j).eval (q : ℤ) =
        (Sum.elim (fun i j => (A i j).eval (q : ℤ))
          (fun (l : {l // l ∈ s}) j => (B l.1 j).eval (q : ℤ)) i) j := by
    cases i <;> rfl
  simpa only [he] using hn s q hns E hE

end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

/-- Evaluate a polynomial exponent vector on a tuple of units. -/
noncomputable def evalMonomial {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a : K → ℤ[X]) : G :=
  ∏ i, x i ^ (a i).eval (q : ℤ)

theorem evalMonomial_sub {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a b : K → ℤ[X]) :
    evalMonomial q x (a - b) = evalMonomial q x a / evalMonomial q x b := by
  simp only [evalMonomial, Pi.sub_apply]
  rw [← Finset.prod_div_distrib]
  simp only [Polynomial.eval_sub, zpow_sub, div_eq_mul_inv]

/-- The qth power of a monomial value has polynomial exponents multiplied by X. -/
theorem evalMonomial_pow_card {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a : K → ℤ[X]) :
    evalMonomial q x (fun i => X * a i) = (evalMonomial q x a) ^ q := by
  simp only [evalMonomial, Polynomial.eval_mul, Polynomial.eval_X]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, zpow_mul, zpow_natCast]

theorem evalMonomial_eq_iff_sub_eq_one {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a b : K → ℤ[X]) :
    evalMonomial q x a = evalMonomial q x b ↔ evalMonomial q x (a - b) = 1 := by
  rw [evalMonomial_sub, div_eq_one]

theorem evalMonomial_pow_eq_iff_sub_eq_one {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a b : K → ℤ[X]) :
    (evalMonomial q x a) ^ q = evalMonomial q x b ↔
      evalMonomial q x ((fun i => X * a i) - b) = 1 := by
  rw [← evalMonomial_pow_card, evalMonomial_eq_iff_sub_eq_one]

/-- Boolean pattern of the homogeneous monomial equalities indexed by T. -/
noncomputable def monomialTruthPattern {T K G : Type*} [Fintype K] [CommGroup G]
    (a : T → K → ℤ[X]) (q : ℕ) (x : K → G) : T → Bool := by
  classical
  exact fun i => decide (evalMonomial q x (a i) = 1)

private theorem monomialTruthPattern_eq_true_iff {T K G : Type*} [Fintype K] [CommGroup G]
    (a : T → K → ℤ[X]) (q : ℕ) (x : K → G) (i : T) :
    monomialTruthPattern a q x i = true ↔ evalMonomial q x (a i) = 1 := by
  classical
  simp [monomialTruthPattern]

private theorem monomialTruthPattern_eq_false_iff {T K G : Type*} [Fintype K] [CommGroup G]
    (a : T → K → ℤ[X]) (q : ℕ) (x : K → G) (i : T) :
    monomialTruthPattern a q x i = false ↔ evalMonomial q x (a i) ≠ 1 := by
  classical
  simp [monomialTruthPattern]

private theorem monomialPattern_spec {T K G : Type*} [Fintype K] [CommGroup G]
    (a : T → K → ℤ[X]) (q : ℕ) (x : K → G) (p : T → Bool) :
    monomialTruthPattern a q x = p ↔
      (∀ i : {i // p i = true}, evalMonomial q x (a i.1) = 1) ∧
      (∀ i : {i // p i = false}, evalMonomial q x (a i.1) ≠ 1) := by
  constructor
  · intro h
    constructor
    · intro i
      apply (monomialTruthPattern_eq_true_iff a q x i.1).mp
      rw [h, i.2]
    · intro i
      apply (monomialTruthPattern_eq_false_iff a q x i.1).mp
      rw [h, i.2]
  · rintro ⟨h₁, h₂⟩
    funext i
    cases h : p i with
    | false =>
      exact (monomialTruthPattern_eq_false_iff a q x i).mpr (h₂ ⟨i, h⟩)
    | true =>
      exact (monomialTruthPattern_eq_true_iff a q x i).mpr (h₁ ⟨i, h⟩)

/-- Sum a prescribed polynomial weight over the unit tuples in each truth pattern. -/
noncomputable def monomialPatternWeightedSum {T K : Type*} [Fintype K]
    (a : T → K → ℤ[X]) (w : (T → Bool) → ℚ[X])
    (q : ℕ) (E : Type*) [Field E] [Finite E] : ℚ := by
  classical
  let : Fintype (K → Eˣ) := Fintype.ofFinite _
  exact ∑ x : K → Eˣ, (w (monomialTruthPattern a q x)).eval (q : ℚ)

/-- Integral polynomial exponent equations, Frobenius comparisons, and their
negations can be weighted by arbitrary polynomials in the field size. The result
is eventually polynomial on residue classes. -/
theorem monomial_weighted_patterns_eventually_porc {T K : Type*}
    [Fintype T] [Fintype K] [DecidableEq K] (a : T → K → ℤ[X])
    (w : (T → Bool) → ℚ[X]) (D : ℕ) (hD : 0 < D) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℚ[X], ∃ cutoff : ℕ,
      ∀ q ≥ cutoff, ∀ (E : Type*) [Field E] [Finite E],
        Nat.card Eˣ = q ^ D - 1 →
          monomialPatternWeightedSum a w q E = (P (q % m)).eval (q : ℚ) := by
  classical
  have hpieces (p : T → Bool) := monomial_pattern_eventually_porc
    (fun i : {i // p i = true} => a i.1) (fun i : {i // p i = false} => a i.1) D hD
  choose m hm P n hn using hpieces
  let M := ∏ p : T → Bool, m p
  let N := Finset.univ.sup n
  let Q (b : ℕ) : ℚ[X] := ∑ p : T → Bool, P p (b % m p) * w p
  refine ⟨M, Finset.prod_pos fun p _ => hm p, Q, N, ?_⟩
  intro q hq E _ _ hE
  let : Fintype (K → Eˣ) := Fintype.ofFinite _
  let g : (K → Eˣ) → (T → Bool) := monomialTruthPattern a q
  change (∑ x : K → Eˣ, (w (g x)).eval (q : ℚ)) = _
  have hsplit := Finset.sum_fiberwise' (Finset.univ : Finset (K → Eˣ)) g
    (fun p => (w p).eval (q : ℚ))
  rw [← hsplit]
  simp only [Finset.sum_const, nsmul_eq_mul, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  have hdvd : m p ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ p)
  rw [Nat.mod_mod_of_dvd q hdvd]
  have hnp : n p ≤ q := (Finset.le_sup (Finset.mem_univ p)).trans hq
  let fibre (p : T → Bool) := {x : K → Eˣ // g x = p}
  have hc : (Finset.univ.filter (fun x => g x = p)).card = Nat.card (fibre p) := by
    let : Fintype (fibre p) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype (fun x => g x = p)]
  rw [hc]
  let e : fibre p ≃ {x : K → Eˣ //
      (∀ i : {i // p i = true}, evalMonomial q x (a i.1) = 1) ∧
      (∀ i : {i // p i = false}, evalMonomial q x (a i.1) ≠ 1)} :=
    Equiv.subtypeEquivRight (monomialPattern_spec a q · p)
  rw [Nat.card_congr e]
  exact hn p q hnp E hE

end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

/-- The finite indexing data fixed within a characteristic regime. -/
structure CycleExponentData (I C : Type*) where
  cycleRows : C → Finset I
  length : C → ℕ
  separable : C → ℕ
  order : ℕ
  frobBound : ℕ

namespace CycleExponentData

variable {I C : Type*} (A : CycleExponentData I C)

/-- Original row weights, one root lift per cycle, and the common root of unity. -/
abbrev Variable (_ : CycleExponentData I C) := I ⊕ (C ⊕ Unit)

/-- A root slot belongs either to the original cycle or to the entrywise square. -/
abbrev Slot := Bool × (Σ c : C, Fin (A.separable c))

/-- Row membership, cycle lifts, primitivity, and bounded Frobenius comparisons. -/
abbrev Atom := I ⊕ (C ⊕ (Unit ⊕ ({k : Fin A.order // 0 < k.val} ⊕
  (Fin (A.frobBound + 1) × A.Slot × A.Slot))))

abbrev rowVar (i : I) : A.Variable := Sum.inl i
abbrev rootVar (c : C) : A.Variable := Sum.inr (Sum.inl c)
abbrev etaVar : A.Variable := Sum.inr (Sum.inr ())

abbrev rowAtom (i : I) : A.Atom := Sum.inl i
abbrev cycleAtom (c : C) : A.Atom := Sum.inr (Sum.inl c)
abbrev etaAtom : A.Atom := Sum.inr (Sum.inr (Sum.inl ()))
abbrev etaProperAtom (k : {k : Fin A.order // 0 < k.val}) : A.Atom :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
abbrev compareAtom (k : Fin (A.frobBound + 1)) (s t : A.Slot) : A.Atom :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, s, t))))

/-- In a cycle slot, the lift exponent is 1 or 2 according to which matrix
is considered, and the common root of unity is taken to the appropriate power. -/
noncomputable def slotExponent (s : A.Slot) : A.Variable → ℤ[X] := by
  classical
  exact Pi.single (A.rootVar s.2.1) (Polynomial.C (if s.1 then 2 else 1)) +
    Pi.single A.etaVar (Polynomial.C ((A.order / A.separable s.2.1 * s.2.2.val : ℕ) : ℤ))

noncomputable def expRows (a : A.Atom) : A.Variable → ℤ[X] := by
  classical
  exact match a with
  | Sum.inl i => Pi.single (A.rowVar i) (X - 1)
  | Sum.inr (Sum.inl c) =>
    Pi.single (A.rootVar c) (Polynomial.C (A.length c : ℤ)) -
      ∑ i ∈ A.cycleRows c, Pi.single (A.rowVar i) 1
  | Sum.inr (Sum.inr (Sum.inl _)) => Pi.single A.etaVar (Polynomial.C (A.order : ℤ))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) =>
    Pi.single A.etaVar (Polynomial.C (k.val.val : ℤ))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, s, t)))) =>
    (fun i => X ^ k.val * A.slotExponent s i) - A.slotExponent t

/-- The root represented by a slot as an element of a multiplicative group. -/
def slotValue {G : Type*} [CommGroup G] (x : A.Variable → G) (s : A.Slot) : G :=
  x A.etaVar ^ (A.order / A.separable s.2.1 * s.2.2.val) *
    x (A.rootVar s.2.1) ^ (if s.1 then (2 : ℕ) else 1)

/-- Valid patterns enforce precisely the base-field, lift and primitivity tests. -/
def validPattern (p : A.Atom → Bool) : Prop :=
  (∀ i, p (A.rowAtom i) = true) ∧
  (∀ c, p (A.cycleAtom c) = true) ∧
  p A.etaAtom = true ∧
  ∀ k, p (A.etaProperAtom k) = false

variable [Fintype I] [Fintype C]

private theorem evalMonomial_single {K G : Type*} [Fintype K] [DecidableEq K]
    [CommGroup G] (q : ℕ) (x : K → G) (i : K) (r : ℤ[X]) :
    evalMonomial q x (Pi.single i r) = x i ^ r.eval (q : ℤ) := by
  unfold evalMonomial
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Polynomial.eval_zero, zpow_zero]
  · simp

private theorem evalMonomial_add {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a b : K → ℤ[X]) :
    evalMonomial q x (a + b) = evalMonomial q x a * evalMonomial q x b := by
  simp only [evalMonomial, Pi.add_apply, Polynomial.eval_add, zpow_add,
    Finset.prod_mul_distrib]

private theorem evalMonomial_sum {K J G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (s : Finset J) (f : J → K → ℤ[X]) :
    evalMonomial q x (∑ j ∈ s, f j) = ∏ j ∈ s, evalMonomial q x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalMonomial]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, evalMonomial_add, ih, Finset.prod_insert hj]

private theorem evalMonomial_X_pow {K G : Type*} [Fintype K] [CommGroup G]
    (q : ℕ) (x : K → G) (a : K → ℤ[X]) (k : ℕ) :
    evalMonomial q x (fun i => X ^ k * a i) = (evalMonomial q x a) ^ q ^ k := by
  simp only [evalMonomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, zpow_mul, ← Nat.cast_pow, zpow_natCast]

theorem slotExponent_eval {G : Type*} [CommGroup G] (q : ℕ)
    (x : A.Variable → G) (s : A.Slot) :
    evalMonomial q x (A.slotExponent s) = A.slotValue x s := by
  classical
  unfold slotExponent slotValue
  rw [evalMonomial_add, evalMonomial_single, evalMonomial_single,
    Polynomial.eval_C, Polynomial.eval_C, zpow_natCast]
  cases s.1
  · simp [mul_comm]
  · simp [mul_comm]

theorem rowAtom_eval {G : Type*} [CommGroup G] {q : ℕ} (hq : 1 ≤ q)
    (x : A.Variable → G) (i : I) :
    evalMonomial q x (A.expRows (A.rowAtom i)) = x (A.rowVar i) ^ (q - 1) := by
  classical
  change evalMonomial q x (Pi.single (A.rowVar i) (X - 1)) = _
  have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  rw [evalMonomial_single, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    ← hcast, zpow_natCast]

theorem cycleAtom_eval {G : Type*} [CommGroup G] (q : ℕ)
    (x : A.Variable → G) (c : C) :
    evalMonomial q x (A.expRows (A.cycleAtom c)) =
      x (A.rootVar c) ^ A.length c / ∏ i ∈ A.cycleRows c, x (A.rowVar i) := by
  classical
  simp only [expRows]
  rw [evalMonomial_sub, evalMonomial_single, Polynomial.eval_C, zpow_natCast, evalMonomial_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [evalMonomial_single, Polynomial.eval_one, zpow_one]

theorem etaAtom_eval {G : Type*} [CommGroup G] (q : ℕ) (x : A.Variable → G) :
    evalMonomial q x (A.expRows A.etaAtom) = x A.etaVar ^ A.order := by
  classical
  change evalMonomial q x (Pi.single A.etaVar (Polynomial.C (A.order : ℤ))) = _
  rw [evalMonomial_single, Polynomial.eval_C, zpow_natCast]

theorem etaProperAtom_eval {G : Type*} [CommGroup G] (q : ℕ) (x : A.Variable → G)
    (k : {k : Fin A.order // 0 < k.val}) :
    evalMonomial q x (A.expRows (A.etaProperAtom k)) = x A.etaVar ^ k.val.val := by
  classical
  change evalMonomial q x (Pi.single A.etaVar (Polynomial.C (k.val.val : ℤ))) = _
  rw [evalMonomial_single, Polynomial.eval_C, zpow_natCast]

theorem compareAtom_eval {G : Type*} [CommGroup G] (q : ℕ) (x : A.Variable → G)
    (k : Fin (A.frobBound + 1)) (s t : A.Slot) :
    evalMonomial q x (A.expRows (A.compareAtom k s t)) =
      (A.slotValue x s) ^ q ^ k.val / A.slotValue x t := by
  classical
  change evalMonomial q x ((fun i => X ^ k.val * A.slotExponent s i) -
    A.slotExponent t) = _
  rw [evalMonomial_sub, evalMonomial_X_pow, slotExponent_eval, slotExponent_eval]

/-- The equality relation and any Frobenius orbit test through the fixed bound
are read directly from the Boolean pattern. -/
theorem truthPattern_compare_iff {G : Type*} [CommGroup G] (q : ℕ)
    (x : A.Variable → G) (k : Fin (A.frobBound + 1)) (s t : A.Slot) :
    monomialTruthPattern A.expRows q x (A.compareAtom k s t) = true ↔
      (A.slotValue x s) ^ q ^ k.val = A.slotValue x t := by
  rw [monomialTruthPattern_eq_true_iff, compareAtom_eval, div_eq_one]

/-- The syntactic validity tests are exactly the field and primitive lift conditions. -/
theorem validPattern_iff_lift {G : Type*} [CommGroup G] {q : ℕ} (hq : 1 ≤ q)
    (hord : 0 < A.order) (x : A.Variable → G) :
    A.validPattern (monomialTruthPattern A.expRows q x) ↔
    (∀ i, x (A.rowVar i) ^ (q - 1) = 1) ∧
    (∀ c, x (A.rootVar c) ^ A.length c = ∏ i ∈ A.cycleRows c, x (A.rowVar i)) ∧
    IsPrimitiveRoot (x A.etaVar) A.order := by
  simp only [validPattern, monomialTruthPattern_eq_true_iff,
    monomialTruthPattern_eq_false_iff, rowAtom_eval A hq, cycleAtom_eval, etaAtom_eval,
    etaProperAtom_eval, div_eq_one]
  constructor
  · rintro ⟨hrows, hcyc, hp, hproper⟩
    refine ⟨hrows, hcyc, IsPrimitiveRoot.mk_of_lt _ hord hp ?_⟩
    intro k hk hlt
    exact hproper ⟨⟨k, hlt⟩, hk⟩
  · rintro ⟨hrows, hcyc, hp⟩
    exact ⟨hrows, hcyc, hp.pow_eq_one, fun k =>
      hp.pow_ne_one_of_pos_of_lt k.property.ne' k.val.isLt⟩

end CycleExponentData
end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC.CycleExponentData

variable {I C : Type*} (A : CycleExponentData I C) [Fintype I] [Fintype C]

def liftCondition {G : Type*} [CommGroup G] (q : ℕ) (x : A.Variable → G) : Prop :=
  (∀ i, x (A.rowVar i) ^ (q - 1) = 1) ∧
  (∀ c, x (A.rootVar c) ^ A.length c = ∏ i ∈ A.cycleRows c, x (A.rowVar i)) ∧
  IsPrimitiveRoot (x A.etaVar) A.order

private noncomputable def validWeight (w : (A.Atom → Bool) → ℚ[X])
    (p : A.Atom → Bool) : ℚ[X] := by
  classical
  exact if A.validPattern p then w p else 0

/-- The finite-field sum over tuples that give legitimate row weights,
cycle root lifts, and a common primitive root of unity. -/
noncomputable def liftWeightedSum (w : (A.Atom → Bool) → ℚ[X]) (q : ℕ)
    (E : Type*) [Field E] [Finite E] : ℚ := by
  classical
  let : Fintype {x : A.Variable → Eˣ // A.liftCondition q x} := Fintype.ofFinite _
  exact ∑ x : {x : A.Variable → Eˣ // A.liftCondition q x},
    (w (monomialTruthPattern A.expRows q x.1)).eval (q : ℚ)

theorem liftWeightedSum_eq_weightedPatternSum (w : (A.Atom → Bool) → ℚ[X])
    {q : ℕ} (hq : 1 ≤ q) (hord : 0 < A.order) (E : Type*) [Field E] [Finite E] :
    A.liftWeightedSum w q E = monomialPatternWeightedSum A.expRows (A.validWeight w) q E := by
  classical
  let : Fintype (A.Variable → Eˣ) := Fintype.ofFinite _
  let : Fintype {x : A.Variable → Eˣ // A.liftCondition q x} := Fintype.ofFinite _
  unfold liftWeightedSum monomialPatternWeightedSum
  let s := (Finset.univ : Finset (A.Variable → Eˣ)).filter (A.liftCondition q)
  have hs (x : A.Variable → Eˣ) : x ∈ s ↔ A.liftCondition q x := by simp [s]
  let F (x : A.Variable → Eˣ) : ℚ :=
    (w (monomialTruthPattern A.expRows q x)).eval (q : ℚ)
  change (∑ x : {x : A.Variable → Eˣ // A.liftCondition q x}, F x.val) = _
  rw [← Finset.sum_subtype s hs F]
  change (∑ x ∈ (Finset.univ : Finset (A.Variable → Eˣ)).filter (A.liftCondition q), F x) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have hv := A.validPattern_iff_lift hq hord x
  change A.validPattern (monomialTruthPattern A.expRows q x) ↔ A.liftCondition q x at hv
  by_cases hx : A.liftCondition q x
  · simp only [hx, if_true, validWeight, hv, F]
  · simp only [hx, if_false, validWeight, hv, Polynomial.eval_zero]

/-- The geometric root-lift sum of any fixed pattern polynomial is itself
eventually polynomial on residue classes. -/
theorem liftWeightedSum_eventually_porc (w : (A.Atom → Bool) → ℚ[X])
    (hord : 0 < A.order) (D : ℕ) (hD : 0 < D) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → ℚ[X], ∃ cutoff : ℕ,
      ∀ q ≥ cutoff, ∀ (E : Type*) [Field E] [Finite E],
        Nat.card Eˣ = q ^ D - 1 →
          A.liftWeightedSum w q E = (P (q % m)).eval (q : ℚ) := by
  classical
  obtain ⟨m, hm, P, cutoff, h⟩ :=
    monomial_weighted_patterns_eventually_porc A.expRows (A.validWeight w) D hD
  refine ⟨m, hm, P, max 1 cutoff, fun q hq E _ _ hE => ?_⟩
  rw [A.liftWeightedSum_eq_weightedPatternSum w (le_trans (le_max_left _ _) hq) hord E]
  exact h q (le_trans (le_max_right _ _) hq) E hE

end PerfectEvolutionAlgebrasPORC.CycleExponentData

namespace PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

/-- Canonical evaluation of a weighted pattern sum in a cyclic group of the
required order. It depends on the field size alone. -/
noncomputable def canonicalPatternWeightedSum {T I : Type*} [Fintype I]
    (a : T → I → ℤ[X]) (w : (T → Bool) → ℚ[X]) (D q : ℕ) : ℚ := by
  classical
  exact if h : 0 < q ^ D - 1 then
    letI : NeZero (q ^ D - 1) := ⟨h.ne'⟩
    ∑ x : I → Multiplicative (ZMod (q ^ D - 1)),
      (w (monomialTruthPattern a q x)).eval (q : ℚ)
    else 0

theorem canonicalPatternWeightedSum_eq {T I : Type*} [Fintype I]
    (a : T → I → ℤ[X]) (w : (T → Bool) → ℚ[X]) (D q : ℕ)
    (E : Type*) [Field E] [Finite E] (hE : Nat.card Eˣ = q ^ D - 1) :
    canonicalPatternWeightedSum a w D q = monomialPatternWeightedSum a w q E := by
  classical
  have hn : 0 < q ^ D - 1 := hE ▸ Nat.card_pos
  let : NeZero (q ^ D - 1) := ⟨hn.ne'⟩
  let Z := Multiplicative (ZMod (q ^ D - 1))
  let e : Z ≃* Eˣ := by
    dsimp [Z]
    rw [← hE]
    exact zmodCyclicMulEquiv (inferInstance : IsCyclic Eˣ)
  let ei : (I → Z) ≃ (I → Eˣ) := Equiv.piCongrRight (fun _ => e.toEquiv)
  let : Fintype (I → Eˣ) := Fintype.ofFinite _
  unfold canonicalPatternWeightedSum monomialPatternWeightedSum
  rw [dif_pos hn]
  apply Fintype.sum_equiv ei
  intro x
  change (w (monomialTruthPattern a q x)).eval (q : ℚ) =
    (w (monomialTruthPattern a q (fun j => e (x j)))).eval (q : ℚ)
  have ht : monomialTruthPattern a q x =
      monomialTruthPattern a q (fun j => e (x j)) := by
    funext i
    have heval : evalMonomial q (fun j => e (x j)) (a i) =
        e (evalMonomial q x (a i)) := by
      simp only [evalMonomial, map_prod, map_zpow]
    simp [monomialTruthPattern, heval]
  rw [ht]

/-- A fixed, polynomially weighted Boolean monomial-pattern sum has one
polynomial on each residue class of all prime power sizes. -/
theorem canonicalPatternWeightedSum_polynomialOnResidues {T I : Type*}
    [Fintype T] [Fintype I] [DecidableEq I]
    (a : T → I → ℤ[X]) (w : (T → Bool) → ℚ[X]) (D : ℕ) (hD : 0 < D) :
    PolynomialOnResidues primePowerDomain (canonicalPatternWeightedSum a w D) := by
  obtain ⟨m, hm, P, N, h⟩ := monomial_weighted_patterns_eventually_porc a w D hD
  refine polynomialOnResidues_primePowers_of_eventual (N := N) hm P ?_
  intro q hq hN
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p (k * D)
  have he : Nat.card Eˣ = (p ^ k) ^ D - 1 := by
    rw [Nat.card_units, GaloisField.card p (k * D) (Nat.mul_pos hk hD).ne', pow_mul]
  rw [canonicalPatternWeightedSum_eq a w D _ E he]
  exact h _ hN E he

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC.CycleExponentData

open Polynomial
open scoped BigOperators

variable {I C : Type*} (A : CycleExponentData I C) [Fintype I] [Fintype C]
variable {K E : Type*} [Field K] [Finite K] [Field E] [Algebra K E]

/-- The independent extension-field choices above a tuple of base row weights. -/
abbrev Fibre (d : I → Kˣ) :=
  {η : Eˣ // IsPrimitiveRoot η A.order} ×
    (∀ c, {z : Eˣ // z ^ A.length c =
      Units.map (algebraMap K E).toMonoidHom (∏ i ∈ A.cycleRows c, d i)})

/-- Map explicit base field row weights and root choices to a lifted tuple. -/
def Fibre.toTuple {d : I → Kˣ} (r : A.Fibre (E := E) d) : A.Variable → Eˣ
  | .inl i => Units.map (algebraMap K E).toMonoidHom (d i)
  | .inr (.inl c) => (r.2 c).val
  | .inr (.inr _) => r.1.val

omit [Fintype I] [Fintype C] in
theorem Fibre.toTuple_condition {d : I → Kˣ} (r : A.Fibre (E := E) d) :
    A.liftCondition (Nat.card K) (Fibre.toTuple A r) := by
  refine ⟨fun i => ?_, fun c => ?_, r.1.property⟩
  · exact (EvolutionPORC.mem_unitAlgebraMap_range_iff _).mp ⟨d i, rfl⟩
  · change (r.2 c).val ^ A.length c = ∏ i ∈ A.cycleRows c,
      Units.map (algebraMap K E).toMonoidHom (d i)
    rw [← map_prod]
    exact (r.2 c).property

/-- A lifted tuple decomposes uniquely into its base row weights and its
independent root choices. -/
noncomputable def liftEquivSigma :
    (Σ d : I → Kˣ, A.Fibre (E := E) d) ≃
      {x : A.Variable → Eˣ // A.liftCondition (Nat.card K) x} := by
  let u := EvolutionPORC.baseUnitsEquivPowOne (K := K) (E := E)
  have hu (a : Kˣ) : (u a).val = Units.map (algebraMap K E).toMonoidHom a := rfl
  refine Equiv.ofBijective (fun y => ⟨Fibre.toTuple A y.2, Fibre.toTuple_condition A y.2⟩)
    ⟨?_, ?_⟩
  · rintro ⟨d, η, z⟩ ⟨d', η', z'⟩ heq
    have hq (v : A.Variable) := congrArg (fun x : {x : A.Variable → Eˣ //
      A.liftCondition (Nat.card K) x} => x.val v) heq
    have hd : d = d' := by
      funext i
      apply u.injective
      apply Subtype.ext
      rw [hu, hu]
      exact hq (A.rowVar i)
    subst d'
    have hη : η = η' := Subtype.ext (hq A.etaVar)
    have hz : z = z' := funext fun c => Subtype.ext (hq (A.rootVar c))
    rw [hη, hz]
  · intro x
    let d (i : I) := u.symm ⟨x.val (A.rowVar i), x.property.1 i⟩
    have hd (i : I) : Units.map (algebraMap K E).toMonoidHom (d i) = x.val (A.rowVar i) := by
      rw [← hu]
      exact congrArg Subtype.val (u.apply_symm_apply _)
    refine ⟨⟨d, ⟨x.val A.etaVar, x.property.2.2⟩, fun c => ⟨x.val (A.rootVar c), ?_⟩⟩, ?_⟩
    · rw [map_prod]
      simp only [hd]
      exact x.property.2.1 c
    · apply Subtype.ext
      funext i
      rcases i with i | i
      · exact hd i
      · rcases i with i | ⟨⟩ <;> rfl

private noncomputable def primitiveUnitEquivField (h : ℕ) (hp : 0 < h) :
    {η : Eˣ // IsPrimitiveRoot η h} ≃ {η : E // IsPrimitiveRoot η h} := by
  refine Equiv.ofBijective (fun η => ⟨η.val.val, IsPrimitiveRoot.coe_units_iff.mpr η.property⟩)
    ⟨fun x y he => Subtype.ext (Units.ext (congrArg Subtype.val he)), ?_⟩
  intro y
  let z := y.property.isUnit hp.ne'
  exact ⟨⟨z.unit, by rw [← IsPrimitiveRoot.coe_units_iff, z.unit_spec]; exact y.property⟩,
    Subtype.ext z.unit_spec⟩

omit [Fintype I] [Finite K] in
/-- The simultaneous lift cardinal depends on the lengths, independently of
the individual base-field row weights. -/
theorem card_fibre [Finite E] (d : I → Kˣ) (c : C → ℕ)
    (hc : ∀ j, A.length j = c j * A.separable j)
    (hpow : ∀ j, Nat.Coprime (c j) (Nat.card E - 1))
    (hdiv : ∀ j, A.separable j ∣ Nat.card E - 1)
    (hord : 0 < A.order) (hordDiv : A.order ∣ Nat.card E - 1)
    (hex : ∀ j, ∃ z : Eˣ, z ^ A.length j =
      Units.map (algebraMap K E).toMonoidHom (∏ i ∈ A.cycleRows j, d i)) :
    Nat.card (A.Fibre (E := E) d) = A.order.totient * ∏ j, A.separable j := by
  classical
  let a (j : C) := Units.map (algebraMap K E).toMonoidHom (∏ i ∈ A.cycleRows j, d i)
  have hw (j : C) : Nonempty {z : Eˣ // z ^ (c j * A.separable j) = a j} := by
    obtain ⟨z, hz⟩ := hex j
    exact ⟨⟨z, by rw [← hc]; exact hz⟩⟩
  change Nat.card ({η : Eˣ // IsPrimitiveRoot η A.order} ×
    (∀ j, {z : Eˣ // z ^ A.length j = a j})) = _
  have hL : A.length = fun j => c j * A.separable j := funext hc
  rw [hL]
  rw [Nat.card_congr (Equiv.prodCongr (primitiveUnitEquivField (E := E) A.order hord) (Equiv.refl _))]
  exact card_simultaneousRootFibers E c A.separable a (fun j => (hw j).some)
    hpow hdiv A.order hord.ne' hordDiv

/-- A constant number of root lifts multiplies the fixed-point weighted sum by
that constant. -/
theorem liftWeightedSum_eq_fibreMultiple [Finite E]
    (w : (A.Atom → Bool) → ℚ[X]) (W : (I → Kˣ) → ℚ) (k : ℕ)
    (hk : ∀ d : I → Kˣ, Nat.card (A.Fibre (E := E) d) = k)
    (hw : ∀ (d : I → Kˣ) (r : A.Fibre (E := E) d),
      (w (monomialTruthPattern A.expRows (Nat.card K) (Fibre.toTuple A r))).eval (Nat.card K : ℚ) =
        W d) :
    let := Fintype.ofFinite (I → Kˣ)
    A.liftWeightedSum w (Nat.card K) E = (k : ℚ) * ∑ d : I → Kˣ, W d := by
  classical
  let : Fintype (I → Kˣ) := Fintype.ofFinite _
  let (d : I → Kˣ) : Fintype (A.Fibre (E := E) d) := Fintype.ofFinite _
  let : Fintype {x : A.Variable → Eˣ // A.liftCondition (Nat.card K) x} := Fintype.ofFinite _
  let Y := {x : A.Variable → Eˣ // A.liftCondition (Nat.card K) x}
  let f (x : Y) := (w (monomialTruthPattern A.expRows (Nat.card K) x.val)).eval (Nat.card K : ℚ)
  change (∑ x : Y, f x) = _
  calc
    _ = ∑ y : (Σ d : I → Kˣ, A.Fibre (E := E) d), W y.1 :=
      (Fintype.sum_equiv (A.liftEquivSigma (K := K) (E := E)) _ _
        (fun y => (hw y.1 y.2).symm)).symm
    _ = (k : ℚ) * ∑ d : I → Kˣ, W d := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      change (∑ _ : A.Fibre (E := E) d, W d) = _
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hk]

end PerfectEvolutionAlgebrasPORC.CycleExponentData

namespace PerfectEvolutionAlgebrasPORC

open Polynomial Set
open scoped BigOperators

/-- Restrict a uniform rational formula to a smaller domain. -/
theorem RationalOnResidues.mono {S T : Set ℕ} {f : ℕ → ℚ} (h : RationalOnResidues S f)
    (hT : T ⊆ S) : RationalOnResidues T f := by
  obtain ⟨m, hm, P, Q, hPQ⟩ := h
  exact ⟨m, hm, P, Q, fun q hq => hPQ q (hT hq)⟩

/-- A positive constant number of lifts can be divided out of a fixed
polynomially weighted monomial sum. -/
theorem CycleExponentData.rational_normalizedLiftSum {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq I] [DecidableEq C] (A : CycleExponentData I C)
    (w : (A.Atom → Bool) → ℚ[X]) (D k : ℕ) (hD : 0 < D) (hk : 0 < k) :
    RationalOnResidues primePowerDomain
      (fun q => canonicalPatternWeightedSum A.expRows (A.validWeight w) D q / (k : ℚ)) := by
  have h := (canonicalPatternWeightedSum_polynomialOnResidues A.expRows (A.validWeight w)
    D hD).toRational
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  simpa only [Polynomial.eval_C] using h.div_polynomial (Polynomial.C (k : ℚ)) (fun q hq => by
    rw [Polynomial.eval_C]
    exact hkQ.ne')

/-- Uniform permutation formulas can be verified separately on each
congruence-detectable characteristic case. -/
theorem exists_permutation_formula_of_periodic_cases {ι : Type*} [Fintype ι]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (tag : ℕ → ι) (m : ℕ) (hm : 0 < m)
    (htag : ∀ q ∈ primePowerDomain, tag (q % m) = tag q)
    (hcase : ∀ i, ∃ f : ℕ → ℚ, RationalOnResidues {q ∈ primePowerDomain | tag q = i} f ∧
      ∀ (K : Type) [Field K] [Finite K], tag (Nat.card K) = i →
        (permutationBurnsideNumerator n K σ : ℚ) = f (Nat.card K)) :
    ∃ f : ℕ → ℚ, RationalOnResidues primePowerDomain f ∧
      ∀ (K : Type) [Field K] [Finite K],
        (permutationBurnsideNumerator n K σ : ℚ) = f (Nat.card K) := by
  classical
  choose f hf using hcase
  refine ⟨fun q => f (tag q) q, ?_, fun K _ _ => (hf (tag (Nat.card K))).2 K rfl⟩
  apply RationalOnResidues.glue_periodic_cases tag m hm htag
  intro i
  exact (hf i).1.congr (fun q hq => by rw [hq.2])

end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

/-- A fixed least member of a relation class, using a single numbering of the
finite set even when the relation is supplied by an unrealizable pattern. -/
def LeastSlot {S : Type*} [Fintype S] (R : S → S → Prop) (s : S) : Prop :=
  ∀ t, R s t → Fintype.equivFin S s ≤ Fintype.equivFin S t

/-- For an actual equality-of-images relation the least slots are in bijection
with the finite image. -/
noncomputable def leastSlotEquivRange {S T : Type*} [Fintype S] (f : S → T)
    (R : S → S → Prop) (h : ∀ s t, R s t ↔ f s = f t) :
    {s : S // LeastSlot R s} ≃ Set.range f := by
  classical
  let g : {s : S // LeastSlot R s} → Set.range f :=
    fun s => ⟨f s.1, Set.mem_range_self _⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro s t hst
    have he : f s.1 = f t.1 := congrArg Subtype.val hst
    have h₁ := s.property t.1 ((h _ _).mpr he)
    have h₂ := t.property s.1 ((h _ _).mpr he.symm)
    exact Subtype.ext ((Fintype.equivFin S).injective (le_antisymm h₁ h₂))
  · intro v
    obtain ⟨r, hr⟩ := v.property
    let fibre := Finset.univ.filter (fun s : S => f s = v.1)
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image fibre (Fintype.equivFin S)
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hsv : f s = v.1 := (Finset.mem_filter.mp hs).2
    refine ⟨⟨s, fun t hst => hmin t ?_⟩, Subtype.ext hsv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((h _ _).mp hst).symm.trans hsv⟩

/-- The centralizer polynomial of a primary module from the residue degree and
fixed counts of blocks of each length. Grade a indexes block length a+1. -/
noncomputable def primaryBlockWeight (B d : ℕ) (t : Fin B → ℕ) : ℚ[X] :=
  X ^ (d * ((∑ a : Fin B, ∑ b : Fin B, t a * t b * min (a.val + 1) (b.val + 1)) -
    ∑ a : Fin B, t a ^ 2)) *
      ∏ a : Fin B, ∏ b : Fin (t a), (X ^ (d * t a) - X ^ (d * b.val))

private theorem primaryBlockWeight_exp_le {B : ℕ} (t : Fin B → ℕ) :
    (∑ a : Fin B, t a ^ 2) ≤
      ∑ a : Fin B, ∑ b : Fin B, t a * t b * min (a.val + 1) (b.val + 1) := by
  apply Finset.sum_le_sum
  intro a _
  calc
    t a ^ 2 ≤ t a * t a * min (a.val + 1) (a.val + 1) := by
      rw [pow_two, min_self]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ ≤ ∑ b : Fin B, t a * t b * min (a.val + 1) (b.val + 1) :=
      Finset.single_le_sum (f := fun b : Fin B => t a * t b * min (a.val + 1) (b.val + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- Evaluating the primary weight and multiplying by the diagonal-residue
cardinality gives its endomorphism-cardinality times the residue unit count. -/
theorem primaryBlockWeight_eval_mul_residue (B d : ℕ) (t : Fin B → ℕ) (q : ℚ) :
    (primaryBlockWeight B d t).eval q * (∏ a : Fin B, (q ^ d) ^ (t a ^ 2)) =
      q ^ (d * (∑ a : Fin B, ∑ b : Fin B, t a * t b * min (a.val + 1) (b.val + 1))) *
        ∏ a : Fin B, ∏ b : Fin (t a), ((q ^ d) ^ t a - (q ^ d) ^ b.val) := by
  let H := ∑ a : Fin B, ∑ b : Fin B, t a * t b * min (a.val + 1) (b.val + 1)
  let D := ∑ a : Fin B, t a ^ 2
  let P := ∏ a : Fin B, ∏ b : Fin (t a), ((q ^ d) ^ t a - (q ^ d) ^ b.val)
  have hmul : (∏ a : Fin B, (q ^ d) ^ (t a ^ 2)) = (q ^ d) ^ D := by
    rw [Finset.prod_pow_eq_pow_sum]
  simp only [primaryBlockWeight, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [pow_mul q d]
  change (q ^ d) ^ (H - D) * P * (∏ a : Fin B, (q ^ d) ^ (t a ^ 2)) = (q ^ d) ^ H * P
  rw [hmul, mul_right_comm, ← pow_add,
    Nat.sub_add_cancel (primaryBlockWeight_exp_le t)]

namespace CycleExponentData

variable {I C : Type*} (A : CycleExponentData I C) [Fintype C]

/-- Equality of root values is the comparison with Frobenius power zero. -/
def rootComparison (p : A.Atom → Bool) (s t : A.Slot) : Prop :=
  p (A.compareAtom 0 s t) = true

/-- This predicate records whether two slots lie in the same Frobenius orbit. -/
def orbitComparison (p : A.Atom → Bool) (s t : A.Slot) : Prop :=
  ∃ k : Fin (A.frobBound + 1), p (A.compareAtom k s t) = true

/-- Count distinct roots represented by the slots in a particular orbit. -/
noncomputable def orbitDegree (p : A.Atom → Bool) (s : A.Slot) : ℕ :=
  Nat.card {t : A.Slot // A.orbitComparison p s t ∧ LeastSlot (A.rootComparison p) t}

/-- Count the blocks of one grade at the root represented by s, on one side of
the two cycle families. -/
noncomputable def blockMultiplicity (len : C → ℕ) (p : A.Atom → Bool)
    (which : Bool) (s : A.Slot) (r : ℕ) : ℕ :=
  Nat.card {t : A.Slot // t.1 = which ∧ A.rootComparison p s t ∧ len t.2.1 = r}

/-- Compare all primary multiplicities encoded by the pattern. -/
def matchingBlockPatterns (len : C → ℕ) (B : ℕ) (p : A.Atom → Bool) : Prop :=
  ∀ (s : A.Slot) (r : Fin B),
    A.blockMultiplicity len p false s r.val = A.blockMultiplicity len p true s r.val

/-- The characteristic regime fixes lengths and indexing. The Boolean pattern
then fixes every coefficient of the candidate intertwiner-count polynomial. -/
noncomputable def intertwinerPatternPolynomial (len : C → ℕ) (B : ℕ)
    (p : A.Atom → Bool) : ℚ[X] := by
  classical
  let S := {s : A.Slot // LeastSlot (A.orbitComparison p) s}
  let : Fintype S := Fintype.ofFinite S
  exact if A.matchingBlockPatterns len B p then ∏ s : S,
    primaryBlockWeight B (A.orbitDegree p s.val)
      (fun r => A.blockMultiplicity len p false s.val r.val) else 0

variable [Fintype I]

theorem rootComparison_truth_iff {G : Type*} [CommGroup G] (q : ℕ)
    (x : A.Variable → G) (s t : A.Slot) :
    A.rootComparison (monomialTruthPattern A.expRows q x) s t ↔
      A.slotValue x s = A.slotValue x t := by
  unfold rootComparison
  simpa using A.truthPattern_compare_iff q x 0 s t

theorem orbitComparison_truth_iff {G : Type*} [CommGroup G] (q : ℕ)
    (x : A.Variable → G) (s t : A.Slot) :
    A.orbitComparison (monomialTruthPattern A.expRows q x) s t ↔
      ∃ k : Fin (A.frobBound + 1), (A.slotValue x s) ^ q ^ k.val = A.slotValue x t := by
  unfold orbitComparison
  simp only [truthPattern_compare_iff]

end CycleExponentData
end PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC.CycleExponentData

variable {I C : Type*} (A : CycleExponentData I C)

/-- An actual root-lift family is closed under the base-field Frobenius,
including for the entrywise-squared weighted cycles. -/
theorem slotValue_frobenius_closed {K E : Type*} [Field K] [Finite K]
    [Field E] [Algebra K E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (x : A.Variable → Eˣ) (hcond : A.liftCondition (Nat.card K) x)
    (v : C → ℕ) (hlen : ∀ c, A.length c = A.separable c * p ^ v c)
    (hsep : ∀ c, 0 < A.separable c) (hord : 0 < A.order)
    (hdvd : ∀ c, A.separable c ∣ A.order) (s : A.Slot) :
    ∃ t : A.Slot, A.slotValue x s ^ Nat.card K = A.slotValue x t := by
  classical
  let ψ : Kˣ →* Eˣ := Units.map (algebraMap K E).toMonoidHom
  have hrows (i : I) : ∃ a : Kˣ, ψ a = x (A.rowVar i) :=
    (EvolutionPORC.mem_unitAlgebraMap_range_iff (x (A.rowVar i))).mpr (hcond.1 i)
  choose a ha using hrows
  let c := s.2.1
  let b : ℕ := if s.1 then 2 else 1
  let w : Kˣ := ∏ i ∈ A.cycleRows c, a i
  let z : E := (x (A.rootVar c) : E)
  let eta : E := (x A.etaVar : E)
  let r : E := eta ^ (A.order / A.separable c)
  have hEta : IsPrimitiveRoot eta A.order :=
    IsPrimitiveRoot.coe_units_iff.mpr hcond.2.2
  have hRoot : IsPrimitiveRoot r (A.separable c) :=
    EvolutionPORC.primitiveCycleRoot_of_dvd hEta hord (hdvd c)
  have hz : z ^ (A.separable c * p ^ v c) = algebraMap K E (w : K) := by
    have hwu : x (A.rootVar c) ^ (A.separable c * p ^ v c) = ψ w := by
      rw [← hlen c, hcond.2.1 c]
      simp only [w, map_prod, ha]
    exact congrArg Units.val hwu
  have hzb : (z ^ b) ^ (A.separable c * p ^ v c) =
      algebraMap K E ((w : K) ^ b) := by
    rw [← pow_mul, mul_comm b, pow_mul, hz, map_pow]
  obtain ⟨k, hk, he⟩ := EvolutionPORC.weightedCycleSlots_frobenius_closed
    (K := K) (v := v c) hRoot (hsep c) hzb (s.2.2.val)
  let t : A.Slot := (s.1, ⟨c, ⟨k, hk⟩⟩)
  refine ⟨t, Units.val_injective ?_⟩
  rw [Units.val_pow_eq_pow_val]
  simpa only [slotValue, Units.val_mul, Units.val_pow_eq_pow_val, ← pow_mul,
    r, c, b, z, eta, t] using he

/-- Iterating the Frobenius power stays in the slot family. -/
theorem slotValue_frobenius_pow_closed {G : Type*} [CommGroup G] (q : ℕ)
    (x : A.Variable → G) (hclosed : ∀ s : A.Slot,
      ∃ t : A.Slot, A.slotValue x s ^ q = A.slotValue x t)
    (s : A.Slot) (k : ℕ) :
    ∃ t : A.Slot, A.slotValue x s ^ q ^ k = A.slotValue x t := by
  induction k with
  | zero => exact ⟨s, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := hclosed t
    exact ⟨u, by rw [pow_succ q k, pow_mul, ht, hu]⟩

end PerfectEvolutionAlgebrasPORC.CycleExponentData

open Polynomial
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC.CycleExponentData

variable {I C : Type*} (A : CycleExponentData I C) [Fintype I] [Fintype C]

/-- At an actual tuple, orbit comparisons detect equality of minimal polynomials. -/
theorem orbitComparison_minpoly_iff {K : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [NeZero A.frobBound]
    (x : A.Variable → (FiniteField.Extension K p A.frobBound)ˣ) (s t : A.Slot) :
    A.orbitComparison (monomialTruthPattern A.expRows (Nat.card K) x) s t ↔
      minpoly K (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x s : FiniteField.Extension K p A.frobBound) =
        minpoly K (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x t : FiniteField.Extension K p A.frobBound) := by
  rw [A.orbitComparison_truth_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hu := congrArg Units.val hk
    rw [Units.val_pow_eq_pow_val] at hu
    have he := EvolutionPORC.finiteExtension_minpoly_eq_iff (K := K)
      (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x s : FiniteField.Extension K p A.frobBound)
      (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x t : FiniteField.Extension K p A.frobBound)
    by_cases hlt : k.val < A.frobBound
    · exact he.mpr ⟨k.val, hlt, hu⟩
    · have hk' : k.val = A.frobBound := by omega
      have hp := FiniteField.natCard_extension K p A.frobBound
      let : Fintype (FiniteField.Extension K p A.frobBound) := Fintype.ofFinite _
      rw [hk', ← hp, Nat.card_eq_fintype_card, FiniteField.pow_card] at hu
      rw [hu]
  · intro hh
    obtain ⟨k, hk, he⟩ := (EvolutionPORC.finiteExtension_minpoly_eq_iff _ _).mp hh
    refine ⟨⟨k, Nat.lt_succ_of_lt hk⟩, Units.val_injective ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact he

/-- The fixed least-slot convention selects exactly one slot per represented
monic irreducible factor over the base field. -/
noncomputable def orbitLeastSlotEquivFactorRange {K : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [NeZero A.frobBound]
    (x : A.Variable → (FiniteField.Extension K p A.frobBound)ˣ) :
    {s : A.Slot // LeastSlot
      (A.orbitComparison (monomialTruthPattern A.expRows (Nat.card K) x)) s} ≃
      Set.range (fun s : A.Slot =>
        minpoly K (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x s : FiniteField.Extension K p A.frobBound)) :=
  leastSlotEquivRange
    (fun s => minpoly K (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x s : FiniteField.Extension K p A.frobBound))
    _ (A.orbitComparison_minpoly_iff x)

/-- If the slot family contains every Frobenius conjugate of a represented root,
the polynomial's recorded residue degree is its actual minimal-poly degree. -/
theorem orbitDegree_eq_minpoly_natDegree {K : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [NeZero A.frobBound]
    (x : A.Variable → (FiniteField.Extension K p A.frobBound)ˣ) (s : A.Slot)
    (hclosed : ∀ k : Fin A.frobBound, ∃ t : A.Slot,
      A.slotValue x s ^ Nat.card K ^ k.val = A.slotValue x t) :
    A.orbitDegree (monomialTruthPattern A.expRows (Nat.card K) x) s =
      (minpoly K (A.slotValue (G := (FiniteField.Extension K p A.frobBound)ˣ) x s : FiniteField.Extension K p A.frobBound)).natDegree := by
  classical
  let E := FiniteField.Extension K p A.frobBound
  let q := Nat.card K
  let v := monomialTruthPattern A.expRows q x
  let u (t : A.Slot) : E := ((A.slotValue (G := Eˣ) x t) : E)
  let O (t : A.Slot) := A.orbitComparison v s t
  let R := A.rootComparison v
  let f (k : Fin A.frobBound) : E := u s ^ q ^ k.val
  have hR (t z : A.Slot) : R t z ↔ u t = u z := by
    exact (A.rootComparison_truth_iff q x t z).trans
      ⟨congrArg (fun y : Eˣ => (y : E)), fun h => Units.val_injective h⟩
  have hO (t : A.Slot) : O t ↔ u t ∈ Set.range f := by
    change A.orbitComparison v s t ↔ u t ∈ Set.range f
    rw [show A.orbitComparison v s t ↔ ∃ k : Fin (A.frobBound + 1),
      (A.slotValue x s) ^ q ^ k.val = A.slotValue x t from A.orbitComparison_truth_iff q x s t]
    constructor
    · rintro ⟨k, hk⟩
      have hu : u s ^ q ^ k.val = u t := by
        change ((A.slotValue (G := Eˣ) x s : E) ^ q ^ k.val) = (A.slotValue (G := Eˣ) x t : E)
        exact (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val hk)
      by_cases hk' : k.val < A.frobBound
      · exact ⟨⟨k.val, hk'⟩, hu⟩
      · have hlast : k.val = A.frobBound := by omega
        have hp : Nat.card E = q ^ A.frobBound := FiniteField.natCard_extension K p _
        let : Fintype E := Fintype.ofFinite E
        rw [hlast, ← hp, Nat.card_eq_fintype_card, FiniteField.pow_card] at hu
        exact ⟨⟨0, NeZero.pos _⟩, by simpa [f] using hu⟩
    · rintro ⟨k, hk⟩
      refine ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, Units.val_injective ?_⟩
      rw [Units.val_pow_eq_pow_val]
      exact hk
  let g : {t : A.Slot // O t ∧ LeastSlot R t} → Set.range f :=
    fun t => ⟨u t.1, (hO t.1).mp t.2.1⟩
  have gInj : Function.Injective g := by
    intro a b hab
    have he : u a.1 = u b.1 := congrArg Subtype.val hab
    exact Subtype.ext ((Fintype.equivFin A.Slot).injective <|
      le_antisymm (a.2.2 b.1 ((hR _ _).mpr he)) (b.2.2 a.1 ((hR _ _).mpr he.symm)))
  have gSurj : Function.Surjective g := by
    intro y
    obtain ⟨k, hk⟩ := y.property
    obtain ⟨t, ht⟩ := hclosed k
    have htu : u t = y.1 := by
      change ((A.slotValue (G := Eˣ) x t : E)) = y.1
      exact ((congrArg Units.val ht).symm.trans (Units.val_pow_eq_pow_val ..)).trans hk
    let e := leastSlotEquivRange u R hR
    obtain ⟨k', hk'⟩ := e.surjective ⟨y.1, ⟨t, htu⟩⟩
    have hv : u k'.1 = y.1 := congrArg Subtype.val hk'
    exact ⟨⟨k'.1, (hO _).mpr (hv.symm ▸ y.property), k'.2⟩, Subtype.ext hv⟩
  calc
    _ = Nat.card (Set.range f) := Nat.card_congr (Equiv.ofBijective g ⟨gInj, gSurj⟩)
    _ = _ := (EvolutionPORC.finiteExtension_minpoly_degree_eq (K := K) (u s)).symm

end PerfectEvolutionAlgebrasPORC.CycleExponentData

namespace EvolutionPORC

open Polynomial
open scoped BigOperators

/-- Group a sum by a fixed finite list of possible primary lengths. -/
theorem sum_primaryGrade {ι : Type*} [Fintype ι] {B : ℕ}
    (len : ι → ℕ) (hB : ∀ i, len i < B) (F : Fin B → ℕ) :
    (∑ i : ι, F ⟨len i, hB i⟩) =
      ∑ a : Fin B, Nat.card (PrimaryGrade len a) * F a := by
  classical
  let g (i : ι) : Fin B := ⟨len i, hB i⟩
  calc
    _ = ∑ a : Fin B, ∑ _ : {i // g i = a}, F a :=
      (Fintype.sum_fiberwise' g F).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      have hc : Fintype.card {i : ι // g i = a} = Nat.card (PrimaryGrade len a) := by
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_congr
        exact Equiv.subtypeEquiv (Equiv.refl ι)
          (fun i => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      rfl

/-- Express the full primary endomorphism dimension only using the
multiplicities of the grades. -/
theorem sum_primaryGrade_pairs {ι : Type*} [Fintype ι] {B : ℕ}
    (len : ι → ℕ) (hB : ∀ i, len i < B) (d : ℕ) :
    (∑ i : ι, ∑ j : ι, d * min (len j + 1) (len i + 1)) =
      d * (∑ a : Fin B, ∑ b : Fin B,
        Nat.card (PrimaryGrade len a) * Nat.card (PrimaryGrade len b) *
        min (a.val + 1) (b.val + 1)) := by
  classical
  let t (a : Fin B) := Nat.card (PrimaryGrade len a)
  let F (a : Fin B) := ∑ b : Fin B, t b * (d * min (b.val + 1) (a.val + 1))
  calc
    _ = ∑ i : ι, F ⟨len i, hB i⟩ := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_primaryGrade len hB (fun b => d * min (b.val + 1) (len i + 1))
    _ = ∑ a : Fin B, t a * F a := sum_primaryGrade len hB F
    _ = _ := by
      dsimp only [F,t]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [min_comm (b.val + 1) (a.val + 1)]
      ring

/-- The polynomial weight from primary multiplicities is the exact cardinality
of the automorphism group of the associated primary module. -/
theorem primaryBlockWeight_eval_card_units {K ι : Type*} [Field K] [Finite K]
    [Fintype ι] [DecidableEq ι] {f : K[X]} (hf : f.Monic) (hfi : Irreducible f)
    (len : ι → ℕ) (B : ℕ) (hB : ∀ i, len i < B) :
    (PerfectEvolutionAlgebrasPORC.primaryBlockWeight B f.natDegree
      (fun a => Nat.card (PrimaryGrade len a))).eval (Nat.card K : ℚ) =
      (Nat.card (Module.End (K[X]) (PrimaryFamily K[X] f len))ˣ : ℚ) := by
  classical
  let t (a : Fin B) := Nat.card (PrimaryGrade len a)
  let d := f.natDegree
  let q := Nat.card K
  let U := Nat.card (Module.End (K[X]) (PrimaryFamily K[X] f len))ˣ
  have hq : 0 < q := Nat.card_pos
  have hglcast :
      ((↑(∏ a : Fin B, ∏ j : Fin (t a), ((q ^ d) ^ t a - (q ^ d) ^ j.val)) : ℚ)) =
        ∏ a : Fin B, ∏ j : Fin (t a), (((q : ℚ) ^ d) ^ t a - ((q : ℚ) ^ d) ^ j.val) := by
    simp only [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro j _
    rw [Nat.cast_sub (Nat.pow_le_pow_right (pow_pos hq _) j.isLt.le)]
    simp only [Nat.cast_pow]
  have hcard := card_primaryCentralizer_mul_residue hf hfi len B hB
  change U * (∏ a : Fin B, (q ^ d) ^ (t a ^ 2)) =
      q ^ (∑ i : ι, ∑ j : ι, d * min (len j + 1) (len i + 1)) *
        ∏ a : Fin B, ∏ j : Fin (t a), ((q ^ d) ^ t a - (q ^ d) ^ j.val) at hcard
  rw [sum_primaryGrade_pairs len hB d] at hcard
  have hcard' := congrArg (fun n : ℕ => (n : ℚ)) hcard
  simp only [Nat.cast_mul, Nat.cast_pow] at hcard'
  rw [hglcast] at hcard'
  have hRcast :
      (↑(∏ a : Fin B, (q ^ d) ^ (t a ^ 2)) : ℚ) =
      ∏ a : Fin B, ((q : ℚ) ^ d) ^ (t a ^ 2) := by
    simp only [Nat.cast_prod, Nat.cast_pow]
  rw [hRcast] at hcard'
  change (PerfectEvolutionAlgebrasPORC.primaryBlockWeight B d t).eval (q : ℚ) = (U : ℚ)
  have hden : (∏ a : Fin B, ((q : ℚ) ^ d) ^ (t a ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hq.ne'))
  apply mul_right_cancel₀ hden
  exact (PerfectEvolutionAlgebrasPORC.primaryBlockWeight_eval_mul_residue B d t (q : ℚ)).trans hcard'.symm

end EvolutionPORC

namespace PerfectEvolutionAlgebrasPORC

open scoped BigOperators

/-- Among field sizes, the residue data detect the characteristic when it is
at most the fixed dimension. -/
def characteristicTag (n q : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun p => Nat.Prime p.val ∧ p.val ∣ q

theorem characteristicTag_periodic (n q : ℕ) :
    characteristicTag n (q % smallPrimeModulus n) = characteristicTag n q := by
  ext p
  simp only [characteristicTag, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right (fun hp => prime_dvd_mod_smallPrimeModulus hp (Nat.le_of_lt_succ p.isLt) q)

theorem characteristicTag_card_of_small {K : Type*} [Field K] [Finite K] {p n : ℕ}
    [CharP K p] (hp : Nat.Prime p) (hpn : p ≤ n) :
    characteristicTag n (Nat.card K) = {⟨p, Nat.lt_succ_of_le hpn⟩} := by
  ext v
  simp only [characteristicTag, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
  exact ⟨fun h => (smallPrime_dvd_card_iff (K := K) h.1).mp h.2,
    fun h => ⟨h.symm ▸ hp, by rw [h]; exact (smallPrime_dvd_card_iff (K := K) hp).2 rfl⟩⟩

theorem characteristicTag_card_of_large {K : Type*} [Field K] [Finite K] {p n : ℕ}
    [CharP K p] (hnp : n < p) :
    characteristicTag n (Nat.card K) = ∅ := by
  ext v
  simp only [characteristicTag, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro h
  have h' := (smallPrime_dvd_card_iff (K := K) h.1).mp h.2
  have hv := v.isLt
  omega

/-- The inseparable factor of a cycle length read from the characteristic tag. -/
def cycleInseparablePart {n : ℕ} (tag : Finset (Fin (n + 1))) (l : ℕ) : ℕ :=
  let p := tag.sup Fin.val
  if p = 0 then 1 else p ^ l.factorization p

theorem cycleInseparablePart_card {K : Type*} [Field K] [Finite K] {p n l : ℕ}
    [CharP K p] (hp : Nat.Prime p) (hl : 0 < l) (hln : l ≤ n) :
    cycleInseparablePart (characteristicTag n (Nat.card K)) l =
      p ^ l.factorization p := by
  by_cases hpn : p ≤ n
  · rw [characteristicTag_card_of_small (K := K) hp hpn]
    simp [cycleInseparablePart, hp.ne_zero]
  · rw [characteristicTag_card_of_large (K := K) (Nat.lt_of_not_ge hpn)]
    have hnd : ¬p ∣ l := fun h => hpn ((Nat.le_of_dvd hl h).trans hln)
    simp [cycleInseparablePart, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- A finite exponent system fixed by the permutation and the characteristic tag. -/
noncomputable def permutationExponentData (n : ℕ) (σ : Equiv.Perm (Fin n))
    (tag : Finset (Fin (n + 1))) : CycleExponentData (Fin n) (CycleIndex σ) := by
  classical
  let len (c : CycleIndex σ) := cyclePrelength σ c + 1
  let sep (c : CycleIndex σ) := len c / cycleInseparablePart tag (len c)
  exact { cycleRows := cycleRows σ
          length := len
          separable := sep
          order := Finset.univ.lcm sep
          frobBound := EvolutionPORC.uniformSplittingDegree n }

theorem permutationExponentData_separable {K : Type*} [Field K] [Finite K]
    {p n : ℕ} [CharP K p] (hp : Nat.Prime p) (σ : Equiv.Perm (Fin n)) (c : CycleIndex σ) :
    (permutationExponentData n σ (characteristicTag n (Nat.card K))).separable c =
      (ordCompl[p] (cyclePrelength σ c + 1)) := by
  classical
  let l := cyclePrelength σ c + 1
  have hl : 0 < l := Nat.succ_pos _
  have hln : l ≤ n := by simpa only [Fintype.card_fin] using cyclePrelength_succ_le σ c
  change l / cycleInseparablePart (characteristicTag n (Nat.card K)) l = _
  rw [cycleInseparablePart_card (K := K) hp hl hln]

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open Polynomial
open scoped BigOperators

theorem card_permutationFieldLifts {K : Type*} [Field K] [Finite K]
    {p D n : ℕ} [Fact p.Prime] [CharP K p] [NeZero D]
    (hD : ∀ l, 0 < l → l ≤ n → l ∣ D)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    let A := permutationExponentData n σ (characteristicTag n (Nat.card K))
    Nat.card (A.Fibre (E := FiniteField.Extension K p D) d) =
      A.order.totient * ∏ c, A.separable c := by
  classical
  dsimp only
  let A := permutationExponentData n σ (characteristicTag n (Nat.card K))
  let E := FiniteField.Extension K p D
  let : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let e (c : CycleIndex σ) := (A.length c).factorization p
  have hp : Nat.Prime p := Fact.out
  have hlen (c : CycleIndex σ) : A.length c = cyclePrelength σ c + 1 := rfl
  have hpos (c : CycleIndex σ) : 0 < A.length c := by rw [hlen]; exact Nat.succ_pos _
  have hle (c : CycleIndex σ) : A.length c ≤ n := by
    simpa only [hlen, Fintype.card_fin] using cyclePrelength_succ_le σ c
  have hsep (c : CycleIndex σ) : A.separable c = (ordCompl[p] (A.length c)) :=
    permutationExponentData_separable (K := K) hp σ c
  have hsepPos (c : CycleIndex σ) : 0 < A.separable c := by
    rw [hsep]; exact Nat.ordCompl_pos _ (hpos c).ne'
  have hsepND (c : CycleIndex σ) : ¬p ∣ A.separable c := by
    rw [hsep]; exact Nat.not_dvd_ordCompl hp (hpos c).ne'
  have hfactor (c : CycleIndex σ) : A.length c = p ^ e c * A.separable c := by
    rw [hsep]
    exact (Nat.ordProj_mul_ordCompl_eq_self (A.length c) p).symm
  have hsepLe (c : CycleIndex σ) : A.separable c ≤ n := by
    have hh : A.separable c ∣ A.length c := hfactor c ▸ dvd_mul_left _ _
    exact (Nat.le_of_dvd (hpos c) hh).trans (hle c)
  have hpow (c : CycleIndex σ) : Nat.Coprime (p ^ e c) (Nat.card E - 1) := by
    rw [← Nat.card_units]
    exact EvolutionPORC.characteristic_pow_coprime_unitCard hp (e c)
  have hdvd (c : CycleIndex σ) : A.separable c ∣ Nat.card E - 1 := by
    rw [← Nat.card_units]
    let m := A.separable c
    let : NeZero m := ⟨(hsepPos c).ne'⟩
    apply EvolutionPORC.dvd_unitCard_of_splits_rootsOfUnity
    · have h := EvolutionPORC.splits_map_of_all_small_dvd (p := p) hD
        ((X : K[X]) ^ m - C 1) (by simpa only [natDegree_X_pow_sub_C] using hsepLe c)
      simpa only [m, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        map_one, Polynomial.C_1, Polynomial.map_one] using h
    · exact Polynomial.separable_X_pow_sub_C' p m 1 (hsepND c) one_ne_zero
  have hord : 0 < A.order := by
    change 0 < Finset.univ.lcm A.separable
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun c _ => (hsepPos c).ne'))
  have hordDvd : A.order ∣ Nat.card E - 1 := by
    change Finset.univ.lcm A.separable ∣ _
    exact Finset.lcm_dvd (fun i _ => hdvd i)
  have hw (c : CycleIndex σ) : Nonempty {z : Eˣ // z ^ A.length c =
      Units.map (algebraMap K E).toMonoidHom (∏ i ∈ A.cycleRows c, d i)} := by
    let a : Kˣ := ∏ i ∈ A.cycleRows c, d i
    let b := Units.map (algebraMap K E).toMonoidHom a
    apply unitPowerFiber_nonempty_of_splits E _ (hpos c) b
    have h := EvolutionPORC.splits_map_of_all_small_dvd (p := p) hD
      ((X : K[X]) ^ A.length c - C (a : K))
      (by simpa only [natDegree_X_pow_sub_C] using hle c)
    have hb : (b : E) = (algebraMap K E) (a : K) := rfl
    rw [hb]
    simpa only [E, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      using h
  exact A.card_fibre (E := E) d (fun c => p ^ e c) hfactor hpow hdvd hord hordDvd
    (fun c => ⟨(hw c).some.val, (hw c).some.property⟩)

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open Polynomial Set
open scoped BigOperators

noncomputable def permutationPatternWeight (n : ℕ) (σ : Equiv.Perm (Fin n))
    (tag : Finset (Fin (n + 1))) :
    let A := permutationExponentData n σ tag
    (A.Atom → Bool) → ℚ[X] :=
  let A := permutationExponentData n σ tag
  A.intertwinerPatternPolynomial (fun c => cycleInseparablePart tag (A.length c) - 1) (n + 1)

def PermutationPatternWeightExact (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p],
    let D := EvolutionPORC.uniformSplittingDegree n
    let _ : NeZero D := ⟨EvolutionPORC.uniformSplittingDegree_ne_zero n⟩
    let tag := characteristicTag n (Nat.card K)
    let A := permutationExponentData n σ tag
    (∀ (d : Fin n → Kˣ) (r : A.Fibre (E := FiniteField.Extension K p D) d),
      (permutationPatternWeight n σ tag
        (monomialTruthPattern A.expRows (Nat.card K) (CycleExponentData.Fibre.toTuple A r))).eval
        (Nat.card K : ℚ) =
      (Nat.card (Intertwiner (monomialGL (⟨d, σ⟩ : Monomial n K))
        (monomialGL (monomialSquare (⟨d, σ⟩ : Monomial n K)))) : ℚ))

private theorem permutationDataCounts_pos {K : Type*} [Field K] [Finite K]
    {p n : ℕ} [CharP K p] (hp : Nat.Prime p) (σ : Equiv.Perm (Fin n)) :
    let A := permutationExponentData n σ (characteristicTag n (Nat.card K))
    0 < A.order ∧ 0 < A.order.totient * ∏ c, A.separable c := by
  classical
  dsimp only
  let A := permutationExponentData n σ (characteristicTag n (Nat.card K))
  have hsep (c : CycleIndex σ) : 0 < A.separable c := by
    change 0 < (permutationExponentData n σ (characteristicTag n (Nat.card K))).separable c
    rw [permutationExponentData_separable (K := K) hp]
    exact Nat.ordCompl_pos _ (Nat.succ_ne_zero _)
  have hord : 0 < A.order := by
    change 0 < Finset.univ.lcm A.separable
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun c _ => (hsep c).ne'))
  exact ⟨hord, Nat.mul_pos (Nat.totient_pos.mpr hord) (Finset.prod_pos fun c _ => hsep c)⟩

/-- This assembles the counting formulas once the explicit primary pattern
weight has been identified with the concrete invertible intertwiner count. -/
theorem permutation_count_formula_of_pattern_weight (n : ℕ) (σ : Equiv.Perm (Fin n))
    (hexact : PermutationPatternWeightExact n σ) :
    ∃ f : ℕ → ℚ, RationalOnResidues primePowerDomain f ∧
      ∀ (K : Type) [Field K] [Finite K],
        (permutationBurnsideNumerator n K σ : ℚ) = f (Nat.card K) := by
  classical
  apply exists_permutation_formula_of_periodic_cases n σ (characteristicTag n)
    (smallPrimeModulus n) (smallPrimeModulus_pos n)
    (fun q _ => characteristicTag_periodic n q)
  intro tag
  by_cases hreal : ∃ K : Type, ∃ _ : Field K, ∃ _ : Finite K, characteristicTag n (Nat.card K) = tag
  · obtain ⟨K₀, iF₀, iK₀, hk₀⟩ := hreal
    let : Field K₀ := iF₀
    let : Finite K₀ := iK₀
    let : Fintype K₀ := Fintype.ofFinite _
    obtain ⟨p₀, hCp₀, _, hp₀, _⟩ := FiniteField.card' (K := K₀)
    let : CharP K₀ p₀ := hCp₀
    let D := EvolutionPORC.uniformSplittingDegree n
    have hD : 0 < D := Nat.pos_of_ne_zero (EvolutionPORC.uniformSplittingDegree_ne_zero n)
    let : NeZero D := ⟨hD.ne'⟩
    let A := permutationExponentData n σ tag
    let k := A.order.totient * ∏ c, A.separable c
    let w := permutationPatternWeight n σ tag
    have hk : 0 < k := by
      simpa only [hk₀] using (permutationDataCounts_pos (K := K₀) hp₀ σ).2
    have hord : 0 < A.order := by
      simpa only [hk₀] using (permutationDataCounts_pos (K := K₀) hp₀ σ).1
    refine ⟨fun q => canonicalPatternWeightedSum A.expRows (A.validWeight w) D q / (k : ℚ),
      (A.rational_normalizedLiftSum w D k hD hk).mono (fun _ hq => hq.1), ?_⟩
    intro K _ _ htag
    let : Fintype K := Fintype.ofFinite _
    obtain ⟨p, hCp, _, hp, _⟩ := FiniteField.card' (K := K)
    let : CharP K p := hCp
    let : Fact p.Prime := ⟨hp⟩
    let E := FiniteField.Extension K p D
    have hE : Nat.card Eˣ = Nat.card K ^ D - 1 := by
      rw [Nat.card_units, FiniteField.natCard_extension]
    have hq : 1 ≤ Nat.card K := Nat.card_pos
    change (permutationBurnsideNumerator n K σ : ℚ) =
      canonicalPatternWeightedSum A.expRows (A.validWeight w) D (Nat.card K) / (k : ℚ)
    rw [canonicalPatternWeightedSum_eq _ _ _ _ E hE,
      ← A.liftWeightedSum_eq_weightedPatternSum w hq hord E]
    have hl (d : Fin n → Kˣ) : Nat.card (A.Fibre (E := E) d) = k := by
      simpa only [htag] using card_permutationFieldLifts (p := p) (D := D)
        (fun _ => EvolutionPORC.dvd_uniformSplittingDegree) σ d
    let W (d : Fin n → Kˣ) : ℚ :=
      (Nat.card (Intertwiner (monomialGL (⟨d, σ⟩ : Monomial n K))
        (monomialGL (monomialSquare (⟨d, σ⟩ : Monomial n K)))) : ℚ)
    have hw (d : Fin n → Kˣ) (r : A.Fibre (E := E) d) :
        (w (monomialTruthPattern A.expRows (Nat.card K)
          (CycleExponentData.Fibre.toTuple A r))).eval (Nat.card K : ℚ) = W d := by
      have h := hexact K p
      dsimp only at h
      rw [htag] at h
      exact h d r
    rw [A.liftWeightedSum_eq_fibreMultiple w W k hl hw]
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [mul_div_cancel_left₀ _ hkQ]
    unfold permutationBurnsideNumerator
    rw [Nat.cast_sum]
    exact Finset.sum_congr (by ext d; simp only [Finset.mem_univ]) (fun _ _ => rfl)
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simpa using RationalOnResidues.of_polynomial {q ∈ primePowerDomain | characteristicTag n q = tag} 0
    · intro K hk hf hp
      exact (hreal ⟨K, hk, hf, hp⟩).elim

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open scoped BigOperators

/-- The Burnside and arithmetic part of the proof, expressed using the
concrete per-permutation root-pattern comparison. -/
theorem polynomial_evolution_count_of_exact_pattern_weights (n : ℕ)
    (hexact : ∀ σ : Equiv.Perm (Fin n), PermutationPatternWeightExact n σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Polynomial ℚ, ∀ (K : Type) [Field K] [Finite K],
      (evolutionClassCount n K : ℚ) = (P (Nat.card K % m)).eval (Nat.card K : ℚ) := by
  classical
  have h (σ : Equiv.Perm (Fin n)) :=
    permutation_count_formula_of_pattern_weight n σ (hexact σ)
  choose f hf using h
  exact polynomial_evolution_count_of_permutation_formulas n f
    (fun σ => (hf σ).1) (fun K _ _ σ => (hf σ).2 K)

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

/-- The two cycle families in the pattern are indexed by the same permutation. -/
noncomputable def patternSidePoly {K : Type*} [Field K] {n : ℕ}
    (g : Monomial n K) (b : Bool) (c : CycleIndex g.right) : K[X] :=
  if b then monomialCyclePolynomial (monomialSquare g) c else monomialCyclePolynomial g c

theorem patternSidePoly_monic {K : Type*} [Field K] {n : ℕ}
    (g : Monomial n K) (b : Bool) (c : CycleIndex g.right) :
    (patternSidePoly g b c).Monic := by
  cases b <;> exact monomialCyclePolynomial_monic _ _

theorem permutationPattern_slotFactorData {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {p n : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero (EvolutionPORC.uniformSplittingDegree n)]
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    let D := EvolutionPORC.uniformSplittingDegree n
    let tag := characteristicTag n (Nat.card K)
    let A := permutationExponentData n σ tag
    let E := FiniteField.Extension K p D
    ∀ (r : A.Fibre (E := E) d),
    let x := CycleExponentData.Fibre.toTuple A r
    let g := (⟨d,σ⟩ : Monomial n K)
    let len c := cycleInseparablePart tag (A.length c) - 1
    (∀ c : CycleIndex σ, len c < n + 1) ∧
    (∀ (b : Bool) (c : CycleIndex σ), Function.Injective fun j : Fin (A.separable c) =>
      A.slotValue (G := Eˣ) x (b, ⟨c,j⟩)) ∧
    (∀ (b : Bool) (c : CycleIndex σ) {f : K[X]}, Irreducible f → f.Monic →
      (f ∈ normalizedFactors (patternSidePoly g b c) ↔
        ∃ j : Fin (A.separable c), f = minpoly K (A.slotValue (G := Eˣ) x (b, ⟨c,j⟩) : E))) ∧
    (∀ (b : Bool) (c : CycleIndex σ) (s : A.Slot),
      minpoly K (A.slotValue (G := Eˣ) x s : E) ∈ normalizedFactors (patternSidePoly g b c) ↔
        ∃ j : Fin (A.separable c), A.slotValue (G := Eˣ) x (b, ⟨c,j⟩) = A.slotValue (G := Eˣ) x s) ∧
    (∀ (b : Bool) (c : CycleIndex σ) (s : A.Slot),
      minpoly K (A.slotValue (G := Eˣ) x s : E) ∈ normalizedFactors (patternSidePoly g b c) →
        (normalizedFactors (patternSidePoly g b c)).count (minpoly K (A.slotValue (G := Eˣ) x s : E)) = len c + 1) ∧
    (∀ (s : A.Slot) (k : Fin D), ∃ t : A.Slot,
      A.slotValue (G := Eˣ) x s ^ (Nat.card K ^ k.val) = A.slotValue (G := Eˣ) x t) := by
  classical
  dsimp only
  let D := EvolutionPORC.uniformSplittingDegree n
  let : NeZero D := ⟨EvolutionPORC.uniformSplittingDegree_ne_zero n⟩
  let E := FiniteField.Extension K p D
  let : CharP E p := charP_of_injective_algebraMap' K p
  let tag := characteristicTag n (Nat.card K)
  let A := permutationExponentData n σ tag
  intro r
  let x := CycleExponentData.Fibre.toTuple A r
  let g := (⟨d,σ⟩ : Monomial n K)
  let m (c : CycleIndex σ) := A.separable c
  let e (c : CycleIndex σ) := (A.length c).factorization p
  let len c := cycleInseparablePart tag (A.length c) - 1
  let a (b : Bool) (c : CycleIndex σ) :=
    if b then monomialCycleProduct (monomialSquare g) c else monomialCycleProduct g c
  let z (b : Bool) (c : CycleIndex σ) : E :=
    (((r.2 c).val : Eˣ) : E) ^ (if b then (2 : ℕ) else 1)
  let xi : E := r.1.val
  let eta (c : CycleIndex σ) : E := xi ^ (A.order / m c)
  have hp : Nat.Prime p := Fact.out
  have hlength (c : CycleIndex σ) : A.length c = cyclePrelength σ c + 1 := rfl
  have hlenPos (c : CycleIndex σ) : 0 < A.length c := by rw [hlength]; exact Nat.succ_pos _
  have hlenLe (c : CycleIndex σ) : A.length c ≤ n := by
    simpa only [hlength, Fintype.card_fin] using cyclePrelength_succ_le σ c
  have hm (c : CycleIndex σ) : m c = (ordCompl[p] (A.length c)) :=
    permutationExponentData_separable (K := K) hp σ c
  have hm0 (c) : 0 < m c := by
    rw [hm]; exact Nat.ordCompl_pos _ (hlenPos c).ne'
  have hmp (c) : ¬p ∣ m c := by
    rw [hm]; exact Nat.not_dvd_ordCompl hp (hlenPos c).ne'
  have hf (c) : A.length c = m c * p ^ e c := by
    dsimp only [e]
    rw [hm, mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self (A.length c) p).symm
  have hlen (c) : len c + 1 = p ^ e c := by
    dsimp only [len, e, tag]
    rw [cycleInseparablePart_card (K := K) hp (hlenPos c) (hlenLe c)]
    exact Nat.sub_add_cancel (pow_pos hp.pos _)
  have hbnd (c) : len c < n + 1 := by
    have hd : p ^ e c ∣ A.length c := hf c ▸ dvd_mul_left _ _
    have hle := (Nat.le_of_dvd (hlenPos c) hd).trans (hlenLe c)
    have hcc := hlen c
    omega
  have horder : 0 < A.order := by
    change 0 < Finset.univ.lcm m
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun c _ => (hm0 c).ne'))
  have heta (c) : IsPrimitiveRoot (eta c) (m c) := by
    apply EvolutionPORC.primitiveCycleRoot_of_dvd (IsPrimitiveRoot.coe_units_iff.mpr r.1.property) horder
    change m c ∣ Finset.univ.lcm m
    exact Finset.dvd_lcm (Finset.mem_univ c)
  have ha (b c) : a b c ≠ 0 := by
    cases b <;> exact monomialCycleProduct_ne_zero _ _
  have hz0 (b c) : z b c ≠ 0 := pow_ne_zero _ ((r.2 c).val.ne_zero)
  have hbaseRoot (c) : (((r.2 c).val : Eˣ) : E) ^ A.length c =
      algebraMap K E (monomialCycleProduct g c) := by
    have h := congrArg (fun u : Eˣ => (u : E)) (r.2 c).property
    rw [Units.val_pow_eq_pow_val] at h
    rw [monomialCycleProduct_eq_coe_unit]
    exact h
  have hroot (b c) : z b c ^ (m c * p ^ e c) = algebraMap K E (a b c) := by
    rw [← hf]
    cases b
    · simpa only [z, Bool.false_eq_true, if_false, pow_one, a] using hbaseRoot c
    · change ((((r.2 c).val : Eˣ) : E) ^ 2) ^ A.length c =
        algebraMap K E (monomialCycleProduct (monomialSquare g) c)
      rw [monomialCycleProduct_square, map_pow, ← pow_mul, mul_comm 2 (A.length c), pow_mul,
        hbaseRoot c]
  have hslot (b c) (j : Fin (m c)) :
      (A.slotValue (G := Eˣ) x (b, ⟨c,j⟩) : E) = eta c ^ j.val * z b c := by
    simp only [CycleExponentData.slotValue, Units.val_mul, Units.val_pow_eq_pow_val]
    change xi ^ (A.order / m c * j.val) * z b c = eta c ^ j.val * z b c
    rw [pow_mul]
  have hpoly (b c) : patternSidePoly g b c = X ^ (m c * p ^ e c) - C (a b c) := by
    rw [← hf, hlength]
    cases b <;> rfl
  refine ⟨hbnd, ?_, ?_, ?_, ?_, ?_⟩
  · intro b c i j hij
    have h : (A.slotValue (G := Eˣ) x (b, ⟨c,i⟩) : E) = (A.slotValue (G := Eˣ) x (b, ⟨c,j⟩) : E) :=
      congrArg Units.val hij
    rw [hslot, hslot] at h
    exact EvolutionPORC.weightedCycleSlots_injective (heta c) (hz0 b c) h
  · intro b c f hfi hfm
    change f ∈ normalizedFactors (patternSidePoly g b c) ↔
      ∃ j : Fin (m c), f = minpoly K (A.slotValue (G := Eˣ) x (b,⟨c,j⟩) : E)
    rw [Polynomial.mem_normalizedFactors_iff (patternSidePoly_monic g b c).ne_zero]
    simp only [hfi, hfm, true_and, hpoly, hslot]
    exact EvolutionPORC.cycleFactor_dvd_iff_exists_slot (hm0 c) (heta c) (hroot b c) hfi hfm
  · intro b c s
    change minpoly K (A.slotValue (G := Eˣ) x s : E) ∈ normalizedFactors (patternSidePoly g b c) ↔
      ∃ j : Fin (m c), A.slotValue x (b,⟨c,j⟩) = A.slotValue x s
    rw [hpoly]
    simp only [← Units.val_inj, hslot]
    exact EvolutionPORC.cycleFactor_mem_iff_slotValue (heta c) (hm0 c) (hroot b c)
      (A.slotValue (G := Eˣ) x s : E)
  · intro b c s hmem
    change minpoly K (A.slotValue (G := Eˣ) x s : E) ∈
      normalizedFactors (patternSidePoly g b c) at hmem
    change (normalizedFactors (patternSidePoly g b c)).count
      (minpoly K (A.slotValue (G := Eˣ) x s : E)) = len c + 1
    have hm' := (EvolutionPORC.cycleFactor_mem_iff_slotValue (heta c) (hm0 c) (hroot b c)
      (A.slotValue (G := Eˣ) x s : E)).mp (hpoly b c ▸ hmem)
    rw [hpoly, hlen]
    rw [EvolutionPORC.cycleFactorCount_minpoly_eq_if_slot (heta c) (hm0 c) (hmp c) (ha b c)
      (hroot b c), if_pos hm']
  · rintro ⟨b, c, j⟩ k
    obtain ⟨i, hi⟩ := EvolutionPORC.cycleSlots_frobenius_iterate (heta c) (hm0 c)
      (hroot b c) j k.val
    refine ⟨(b,⟨c,i⟩), Units.val_injective ?_⟩
    rw [Units.val_pow_eq_pow_val, hslot, hslot, hi]

end PerfectEvolutionAlgebrasPORC

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace PerfectEvolutionAlgebrasPORC

namespace CycleExponentData

variable {I C K E : Type*} [Fintype I] [Fintype C]
variable (A : CycleExponentData I C) [Field K] [DecidableEq K] [Field E] [Algebra K E]

/-- On a realized slot pattern, a root and block grade count exactly the
occurrences of the corresponding primary length. -/
theorem blockMultiplicity_eq_primaryLengthProfile_count
    (x : A.Variable → Eˣ) (poly : Bool → C → K[X]) (len : C → ℕ)
    (hInj : ∀ b c, Function.Injective fun j : Fin (A.separable c) => A.slotValue x (b, ⟨c,j⟩))
    (hMem : ∀ b c (s : A.Slot), minpoly K ((A.slotValue (G := Eˣ) x s).val : E) ∈ normalizedFactors (poly b c) ↔
      ∃ j : Fin (A.separable c), A.slotValue x (b, ⟨c,j⟩) = A.slotValue x s)
    (hLen : ∀ b c (s : A.Slot), minpoly K ((A.slotValue (G := Eˣ) x s).val : E) ∈ normalizedFactors (poly b c) →
      (normalizedFactors (poly b c)).count (minpoly K ((A.slotValue (G := Eˣ) x s).val : E)) = len c + 1)
    (side : Bool) (s : A.Slot) (k : ℕ) :
    A.blockMultiplicity len (monomialTruthPattern A.expRows (Nat.card K) x) side s k =
      (primaryLengthProfile (poly side) (minpoly K ((A.slotValue (G := Eˣ) x s).val : E))).count (k + 1) := by
  classical
  rw [primaryLengthProfile_count_eq_card]
  let f := minpoly K ((A.slotValue (G := Eˣ) x s).val : E)
  let v := monomialTruthPattern A.expRows (Nat.card K) x
  let L := {t : A.Slot // t.1 = side ∧ A.rootComparison v s t ∧ len t.2.1 = k}
  let R := {c : CyclesContaining (poly side) f // (normalizedFactors (poly side c.val)).count f = k + 1}
  have hvalue (t : L) : A.slotValue x (side, t.val.2) = A.slotValue x s := by
    have ht : (side, t.val.2) = t.val := Prod.ext t.property.1.symm rfl
    exact (congrArg (A.slotValue x) ht).trans
      ((A.rootComparison_truth_iff (Nat.card K) x s t.val).mp t.property.2.1).symm
  let forward (t : L) : R :=
    let c := t.val.2.1
    have hm := (hMem side c s).mpr ⟨t.val.2.2, hvalue t⟩
    ⟨⟨c, Multiset.mem_toFinset.mpr hm⟩,
      (hLen side c s hm).trans (congrArg (· + 1) t.property.2.2)⟩
  apply Nat.card_congr
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · rintro ⟨⟨b, c, j⟩, t⟩ ⟨⟨b', c', j'⟩, t'⟩ ht
    have hb : b = side := t.1
    have hb' : b' = side := t'.1
    have hc : c = c' := congrArg (fun y : R => y.val.val) ht
    subst b b' c'
    have h := hInj side c ((hvalue ⟨(side, ⟨c,j⟩), t⟩).trans
      (hvalue ⟨(side, ⟨c,j'⟩), t'⟩).symm)
    subst j'
    rfl
  · rintro ⟨⟨c, hc⟩, hcount⟩
    have hm := Multiset.mem_toFinset.mp hc
    obtain ⟨j,hj⟩ := (hMem side c s).mp hm
    have hgrade : len c = k := Nat.add_right_cancel ((hLen side c s hm).symm.trans hcount)
    let t : L := ⟨(side,⟨c,j⟩), rfl,
      (A.rootComparison_truth_iff (Nat.card K) x s (side,⟨c,j⟩)).mpr hj.symm, hgrade⟩
    exact ⟨t, Subtype.ext (Subtype.ext rfl)⟩

/-- The concrete Boolean comparison checks precisely equality of the
primary length profiles for the two polynomial modules. -/
theorem matchingBlockPatterns_iff_primaryProfiles [Algebra.IsAlgebraic K E]
    (x : A.Variable → Eˣ) (poly : Bool → C → K[X]) (len : C → ℕ) (B : ℕ)
    (hBound : ∀ c, len c < B)
    (hInj : ∀ b c, Function.Injective fun j : Fin (A.separable c) => A.slotValue x (b, ⟨c,j⟩))
    (hFactor : ∀ b c {f : K[X]}, Irreducible f → f.Monic →
      (f ∈ normalizedFactors (poly b c) ↔
        ∃ j : Fin (A.separable c), f = minpoly K ((A.slotValue (G := Eˣ) x (b,⟨c,j⟩)).val : E)))
    (hMem : ∀ b c (s : A.Slot), minpoly K ((A.slotValue (G := Eˣ) x s).val : E) ∈ normalizedFactors (poly b c) ↔
      ∃ j : Fin (A.separable c), A.slotValue x (b, ⟨c,j⟩) = A.slotValue x s)
    (hLen : ∀ b c (s : A.Slot), minpoly K ((A.slotValue (G := Eˣ) x s).val : E) ∈ normalizedFactors (poly b c) →
      (normalizedFactors (poly b c)).count (minpoly K ((A.slotValue (G := Eˣ) x s).val : E)) = len c + 1) :
    A.matchingBlockPatterns len B (monomialTruthPattern A.expRows (Nat.card K) x) ↔
      ∀ f : K[X], Irreducible f → f.Monic →
        primaryLengthProfile (poly false) f = primaryLengthProfile (poly true) f := by
  classical
  let block := A.blockMultiplicity_eq_primaryLengthProfile_count x poly len hInj hMem hLen
  constructor
  · intro h f hfi hfm
    ext k
    by_cases hf : ∃ s : A.Slot, f = minpoly K ((A.slotValue (G := Eˣ) x s).val : E)
    · obtain ⟨s,rfl⟩ := hf
      cases k with
      | zero =>
        simp only [primaryLengthProfile_count_zero]
      | succ k =>
        by_cases hk : k < B
        · exact (block false s k).symm.trans ((h s ⟨k,hk⟩).trans (block true s k))
        · have hzero (side : Bool) :
              (primaryLengthProfile (poly side) (minpoly K ((A.slotValue (G := Eˣ) x s).val : E))).count (k + 1) = 0 := by
            apply Multiset.count_eq_zero.mpr
            intro hmk
            obtain ⟨c, _, hc⟩ := Multiset.mem_map.mp hmk
            have hlen := hLen side c.val s (Multiset.mem_toFinset.mp c.property)
            have hb := hBound c.val
            have hcl :
                (normalizedFactors (poly side c.val)).count (minpoly K ((A.slotValue (G := Eˣ) x s).val : E)) =
                  k + 1 := hc
            omega
          rw [hzero false, hzero true]
    · have hzero (side : Bool) : (primaryLengthProfile (poly side) f).count k = 0 := by
        apply Multiset.count_eq_zero.mpr
        intro hm
        obtain ⟨c, _, _⟩ := Multiset.mem_map.mp hm
        obtain ⟨j,hj⟩ := (hFactor side c.val hfi hfm).mp (Multiset.mem_toFinset.mp c.property)
        exact hf ⟨(side, ⟨c.val,j⟩),hj⟩
      rw [hzero false, hzero true]
  · intro h s k
    let f := minpoly K ((A.slotValue (G := Eˣ) x s).val : E)
    have hf : IsIntegral K ((A.slotValue (G := Eˣ) x s).val : E) := (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
    exact (block false s k.val).trans ((congrArg (Multiset.count (k.val + 1))
      (h f (minpoly.irreducible hf) (minpoly.monic hf))).trans (block true s k.val).symm)

end CycleExponentData

/-- The realized Boolean pattern agrees on all block grades exactly when
the two monomial operators admit an invertible intertwiner. -/
theorem permutationPattern_matchingBlockPatterns_iff_intertwiner
    {K : Type*} [Field K] [Finite K] [DecidableEq K]
    {p n : ℕ} [Fact p.Prime] [CharP K p]
    (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    let D := EvolutionPORC.uniformSplittingDegree n
    haveI : NeZero D := ⟨EvolutionPORC.uniformSplittingDegree_ne_zero n⟩
    let tag := characteristicTag n (Nat.card K)
    let A := permutationExponentData n σ tag
    let E := FiniteField.Extension K p D
    ∀ (r : A.Fibre (E := E) d),
    let x := CycleExponentData.Fibre.toTuple A r
    let g := (⟨d,σ⟩ : Monomial n K)
    let len c := cycleInseparablePart tag (A.length c) - 1
    A.matchingBlockPatterns len (n + 1) (monomialTruthPattern A.expRows (Nat.card K) x) ↔
        Nonempty (Intertwiner (monomialGL g) (monomialGL (monomialSquare g))) := by
  classical
  dsimp only
  let D := EvolutionPORC.uniformSplittingDegree n
  let : NeZero D := ⟨EvolutionPORC.uniformSplittingDegree_ne_zero n⟩
  let tag := characteristicTag n (Nat.card K)
  let A := permutationExponentData n σ tag
  intro r
  let x := CycleExponentData.Fibre.toTuple A r
  let g := (⟨d,σ⟩ : Monomial n K)
  let len c := cycleInseparablePart tag (A.length c) - 1
  obtain ⟨hBound,hInj,hFact,hMem,hLen,_⟩ := permutationPattern_slotFactorData σ d r
  exact (A.matchingBlockPatterns_iff_primaryProfiles x (patternSidePoly g) len (n + 1)
    hBound hInj hFact hMem hLen).trans (nonempty_monomialIntertwiner_iff_profiles g (monomialSquare g)).symm

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

/-- Translate slots with a prescribed root and grade into the contributing
primary cycles for its base irreducible factor. -/
theorem blockMultiplicity_eq_factorGradeCard {I C K E : Type*}
    [Fintype I] [Fintype C] [Field K] [DecidableEq K] [CommGroup E]
    (A : CycleExponentData I C) (q : ℕ) (x : A.Variable → E) (s : A.Slot)
    (G : C → K[X]) (f : K[X]) (b : Bool) (len : C → ℕ) {B : ℕ} (a : Fin B)
    (hmem : ∀ c, f ∈ normalizedFactors (G c) ↔
      ∃ j : Fin (A.separable c), A.slotValue x (b,⟨c,j⟩) = A.slotValue x s)
    (hinj : ∀ c, Function.Injective fun j : Fin (A.separable c) =>
      A.slotValue x (b,⟨c,j⟩)) :
    A.blockMultiplicity len (monomialTruthPattern A.expRows q x) b s a.val =
      Nat.card (EvolutionPORC.PrimaryGrade (fun c : CyclesContaining G f => len c.val) a) := by
  classical
  let U (j : Σ c : C, Fin (A.separable c)) := A.slotValue x (b,j)
  let v := A.slotValue x s
  let S := {j : A.Slot // j.1 = b ∧
    A.rootComparison (monomialTruthPattern A.expRows q x) s j ∧ len j.2.1 = a.val}
  let T := {j : (Σ c : C, Fin (A.separable c)) // len j.1 = a.val ∧ U j = v}
  let Y := {c : C // len c = a.val ∧ ∃ j : Fin (A.separable c), U ⟨c,j⟩ = v}
  let H := EvolutionPORC.PrimaryGrade (fun c : CyclesContaining G f => len c.val) a
  let eST : S ≃ T :=
    { toFun j := ⟨j.val.2, ⟨j.property.2.2, by
        obtain ⟨⟨b',t⟩,he,hr,hl⟩ := j
        change b' = b at he
        subst b'
        exact ((A.rootComparison_truth_iff q x s (b,t)).mp hr).symm⟩⟩
      invFun j := ⟨(b,j.val), ⟨rfl,
        (A.rootComparison_truth_iff q x s (b,j.val)).mpr j.property.2.symm, j.property.1⟩⟩
      left_inv j := by
        obtain ⟨⟨b',t⟩,he,hr,hl⟩ := j
        change b' = b at he
        subst b'
        rfl
      right_inv _ := rfl }
  let eYT : Y ≃ T := EvolutionPORC.cyclesAtRootEquivSlots U hinj len v a.val
  let eYH : Y ≃ H :=
    { toFun c := ⟨⟨c.val, Multiset.mem_toFinset.mpr ((hmem c.val).mpr c.property.2)⟩, c.property.1⟩
      invFun c := ⟨c.val.val, c.property,
        (hmem c.val.val).mp (Multiset.mem_toFinset.mp c.val.property)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact Nat.card_congr (eST.trans (eYT.symm.trans eYH))

/-- The explicit monomial pattern weight counts all invertible intertwiners
of a permutation and its entrywise-weighted square. -/
theorem permutationPatternWeight_exact (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    PermutationPatternWeightExact n σ := by
  classical
  unfold PermutationPatternWeightExact
  intro K _ _ p _ _
  dsimp only
  let D := EvolutionPORC.uniformSplittingDegree n
  let : NeZero D := ⟨EvolutionPORC.uniformSplittingDegree_ne_zero n⟩
  let E := FiniteField.Extension K p D
  let tag := characteristicTag n (Nat.card K)
  let A := permutationExponentData n σ tag
  let : NeZero A.frobBound := ⟨EvolutionPORC.uniformSplittingDegree_ne_zero n⟩
  intro d r
  let g := (⟨d,σ⟩ : Monomial n K)
  let sq := monomialSquare g
  let len (c : CycleIndex σ) := cycleInseparablePart tag (A.length c) - 1
  let x := CycleExponentData.Fibre.toTuple A r
  let v := monomialTruthPattern A.expRows (Nat.card K) x
  let F (s : A.Slot) := minpoly K (A.slotValue (G := Eˣ) x s : E)
  let G (b : Bool) := patternSidePoly g b
  let B := n + 1
  have Hmono (b) (c : CycleIndex σ) : (G b c).Monic := patternSidePoly_monic g b c
  obtain ⟨hlen, hinj, hall, hmem, hcount, hclosed⟩ :=
    permutationPattern_slotFactorData (p := p) σ d r
  let Match := A.matchingBlockPatterns len B v
  let Profiles := ∀ f : K[X], Irreducible f → f.Monic →
    primaryLengthProfile (G false) f = primaryLengthProfile (G true) f
  have hmatch : Match ↔ Profiles :=
    A.matchingBlockPatterns_iff_primaryProfiles x G len B hlen hinj hall hmem hcount
  have hInter : Nonempty (Intertwiner (monomialGL g) (monomialGL sq)) ↔ Match := by
    rw [hmatch]
    exact nonempty_monomialIntertwiner_iff_profiles g sq
  change (permutationPatternWeight n σ tag v).eval (Nat.card K : ℚ) =
    (Nat.card (Intertwiner (monomialGL g) (monomialGL sq)) : ℚ)
  by_cases hM : Match
  · obtain ⟨u⟩ := hInter.mpr hM
    rw [Nat.card_congr (intertwinerEquivCentralizer u), card_monomialCentralizer_eq_groupedPrimary]
    have hp := hmatch.mp hM
    have hUnion : primaryFactorUnion (G false) = primaryFactorUnion (G true) := by
      ext f
      constructor
      · intro hf
        obtain ⟨hi, hm⟩ := groupedPrimaryFactor_irreducible_monic (G false) (Hmono false) ⟨f,hf⟩
        rw [mem_union_iff_profile_nonempty] at hf ⊢
        simpa only [hp f hi hm] using hf
      · intro hf
        obtain ⟨hi, hm⟩ := groupedPrimaryFactor_irreducible_monic (G true) (Hmono true) ⟨f,hf⟩
        rw [mem_union_iff_profile_nonempty] at hf ⊢
        simpa only [← hp f hi hm] using hf
    have hRange (f : K[X]) : f ∈ Set.range F ↔ f ∈ primaryFactorUnion (G false) := by
      constructor
      · rintro ⟨s,rfl⟩
        have hd := (hmem s.1 s.2.1 s).mpr ⟨s.2.2, by cases s; rfl⟩
        have hu : F s ∈ primaryFactorUnion (G s.1) :=
          Finset.mem_biUnion.mpr ⟨s.2.1, Finset.mem_univ _, Multiset.mem_toFinset.mpr hd⟩
        cases hside : s.1
        · simpa only [hside] using hu
        · rw [hside, ← hUnion] at hu
          exact hu
      · intro hf
        obtain ⟨hi, hm⟩ := groupedPrimaryFactor_irreducible_monic (G false) (Hmono false) ⟨f,hf⟩
        obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hf
        obtain ⟨j, hj⟩ := (hall false c hi hm).mp (Multiset.mem_toFinset.mp hc)
        exact ⟨(false,⟨c,j⟩), hj.symm⟩
    let S := {s : A.Slot // LeastSlot (A.orbitComparison v) s}
    let P := PrimaryFactorTotalIndex (G false)
    let e : S ≃ P := (A.orbitLeastSlotEquivFactorRange x).trans (Equiv.subtypeEquivRight hRange)
    have hval (s : S) : (e s).val = F s.val := rfl
    let : Fintype S := Fintype.ofFinite S
    have hwt : permutationPatternWeight n σ tag v =
        ∏ s : S, primaryBlockWeight B (A.orbitDegree v s.val)
          (fun a => A.blockMultiplicity len v false s.val a.val) := by
      unfold permutationPatternWeight CycleExponentData.intertwinerPatternPolynomial
      exact if_pos hM
    rw [hwt, Polynomial.eval_prod, Nat.cast_prod]
    apply Fintype.prod_equiv e
    intro s
    change (primaryBlockWeight B (A.orbitDegree v s.val)
      (fun a => A.blockMultiplicity len v false s.val a.val)).eval (Nat.card K : ℚ) =
      (Nat.card (GroupedPrimaryFamily (G false) (e s) ≃ₗ[K[X]]
        GroupedPrimaryFamily (G false) (e s)) : ℚ)
    have hdeg : A.orbitDegree v s.val = (F s.val).natDegree :=
      A.orbitDegree_eq_minpoly_natDegree x s.val (hclosed s.val)
    rw [hdeg]
    let f := e s
    have hfactor : f.val = F s.val := hval s
    let lenF (c : PrimaryFactorCycles (G false) f) := len c.val
    have hcountF (a : Fin B) : A.blockMultiplicity len v false s.val a.val =
      Nat.card (EvolutionPORC.PrimaryGrade lenF a) := by
      refine (blockMultiplicity_eq_factorGradeCard A (Nat.card K) x s.val (G false) f.val
        false len a ?_ (hinj false))
      intro c
      rw [hfactor]
      exact hmem false c s.val
    simp_rw [hcountF]
    rw [← hfactor]
    obtain ⟨hfi, hfm⟩ := groupedPrimaryFactor_irreducible_monic (G false) (Hmono false) f
    rw [EvolutionPORC.primaryBlockWeight_eval_card_units hfm hfi lenF B (fun c => hlen c.val)]
    let T := EvolutionPORC.PrimaryFamily K[X] f.val lenF
    let M := GroupedPrimaryFamily (G false) f
    let ε : M ≃ₗ[K[X]] T := LinearEquiv.piCongrRight fun c => by
      have hcm : F s.val ∈ normalizedFactors (G false c.val) := by
        rw [← hfactor]
        exact Multiset.mem_toFinset.mp c.property
      have hcl := hcount false c.val s.val hcm
      change EvolutionPORC.CyclicQuotient K[X]
          (f.val ^ (normalizedFactors (G false c.val)).count f.val) ≃ₗ[K[X]]
        EvolutionPORC.CyclicQuotient K[X] (f.val ^ (lenF c + 1))
      have hk : (normalizedFactors (G false c.val)).count f.val = lenF c + 1 :=
        (congrArg (fun p : K[X] => (normalizedFactors (G false c.val)).count p) hfactor).trans hcl
      rw [hk]
    have heU : Nat.card (Module.End K[X] T)ˣ = Nat.card (M ≃ₗ[K[X]] M) :=
      Nat.card_congr ((LinearMap.GeneralLinearGroup.generalLinearEquiv K[X] T).toEquiv.trans
        (transportLinearEquiv ε.symm ε.symm))
    exact_mod_cast heU
  · have hempty : IsEmpty (Intertwiner (monomialGL g) (monomialGL sq)) :=
      not_nonempty_iff.mp (fun he => hM (hInter.mp he))
    unfold permutationPatternWeight CycleExponentData.intertwinerPatternPolynomial
    rw [if_neg hM, Nat.card_eq_zero.mpr (Or.inl hempty)]
    simp

end PerfectEvolutionAlgebrasPORC

namespace PerfectEvolutionAlgebrasPORC

/-- Conjecture 8. For each fixed dimension, the number of isomorphism classes
of perfect evolution algebras over a finite field is polynomial in the field
size on each residue class of one positive period. -/
theorem conjecture8 (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Polynomial ℚ,
      ∀ (K : Type) [Field K] [Finite K],
        ((evolutionClassCount n K : ℕ) : ℚ) =
          (P (Nat.card K % m)).eval (Nat.card K : ℚ) := by
  exact polynomial_evolution_count_of_exact_pattern_weights n (permutationPatternWeight_exact n)

end PerfectEvolutionAlgebrasPORC

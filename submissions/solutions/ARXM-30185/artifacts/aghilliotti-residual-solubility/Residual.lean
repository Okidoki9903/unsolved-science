import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic

open Polynomial
open scoped commutatorElement
noncomputable section
namespace Residual

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev P := Polynomial ℚ
abbrev Q₂ := ℚ_[2]
abbrev Z₂ := ℤ_[2]

def oddPoint (a : ℕ) : ℚ := (2 * a + 1 : ℕ)

def oddTest (a : ℕ) : P →+* Q₂ := (Rat.castHom Q₂).comp (evalRingHom (oddPoint a))

def coeffRing : Subring P := ⨅ a : ℕ, (PadicInt.subring 2).comap (oddTest a)

abbrev R := coeffRing

lemma coeffMem (f : P) : f ∈ coeffRing ↔ ∀ a, ‖oddTest a f‖ ≤ 1 := by
  simp [coeffRing]

def oddIntegral (a : ℕ) : R →+* Z₂ where
  toFun f := ⟨oddTest a f.1, (coeffMem f.1).mp f.2 a⟩
  map_one' := by apply PadicInt.ext; exact map_one _
  map_zero' := by apply PadicInt.ext; exact map_zero _
  map_add' u v := by apply PadicInt.ext; exact map_add _ _ _
  map_mul' u v := by apply PadicInt.ext; exact map_mul _ _ _

def t : R := ⟨X, (coeffMem _).mpr fun a => by
  simpa [oddTest, oddPoint] using (Padic.norm_int_le_one (p := 2) ((2 * a + 1 : ℕ) : ℤ))⟩

def ev0 : R →+* ℚ := (evalRingHom 0).comp coeffRing.subtype

lemma ev0_t : ev0 t = 0 := by simp [ev0, t]

lemma odd_separates (f : R) (h : f ≠ 0) : ∃ a, oddIntegral a f ≠ 0 := by
  by_contra! hz
  have hpoly : f.1 ≠ 0 := by
    intro h0
    exact h (Subtype.ext h0)
  have hr : ∀ a, oddPoint a ∈ f.1.roots := by
    intro a
    apply (Polynomial.mem_roots hpoly).mpr
    change f.1.eval (oddPoint a) = 0
    have he := congrArg (fun x : Z₂ => (x : Q₂)) (hz a)
    change ((f.1.eval (oddPoint a) : ℚ) : Q₂) = 0 at he
    exact_mod_cast he
  have hi : Function.Injective oddPoint := by
    intro a b hab
    unfold oddPoint at hab
    exact (by exact_mod_cast hab : 2 * a + 1 = 2 * b + 1) |> fun hh => by omega
  exact (Set.infinite_range_of_injective hi).not_finite ((f.1.roots.finite_toSet).subset (by
    rintro _ ⟨a, rfl⟩
    exact hr a))

lemma choose_exponent (n d : ℕ) (hn : n ≠ 0) :
    ∃ M ≥ 2^d, ∃ s : R, ev0 s = 0 ∧ t = (n : R) * s + t^M := by
  have hnQ : (n : Q₂) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hnQ)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  letI : NeZero (2 ^ r : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let U := (ZMod (2 ^ r))ˣ
  let L := Nat.card U
  have hL : 0 < L := Nat.card_pos
  let M := 2^d * L + 1
  have hM : 0 < M := by dsimp [M]; omega
  have hMd : 2^d ≤ M := by
    calc
      2^d = 2^d * 1 := (mul_one _).symm
      _ ≤ 2^d * L := Nat.mul_le_mul_left _ hL
      _ ≤ M := Nat.le_succ _
  let f : P := C ((n : ℚ)⁻¹) * (X-X^M)
  have hmem : f ∈ coeffRing := (coeffMem _).mpr fun a => by
    let z : Z₂ := (2*a+1 : ℕ)
    have hzq : ‖(z : Q₂)‖ = 1 := by
      rw [show (z : Q₂) = ((2*a+1 : ℕ) : Q₂) by simp only [z, PadicInt.coe_natCast]]
      apply (Padic.norm_natCast_eq_one_iff (p := 2)).mpr
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hzU : IsUnit z := PadicInt.isUnit_iff.mpr (by simpa only [PadicInt.norm_coe] using hzq)
    let u : U := Units.map (PadicInt.toZModPow r : Z₂ →+* ZMod (2 ^ r)).toMonoidHom hzU.unit
    have hu : (u : ZMod (2^r)) ^ L = 1 := by
      change ((u^L : U) : ZMod (2^r)) = ((1 : U) : ZMod (2^r))
      exact congrArg (fun a : U => (a : ZMod (2^r))) (pow_card_eq_one' (x := u))
    have hzu : (u : ZMod (2^r)) = PadicInt.toZModPow r z := by simp [u]
    have hzpow : (u : ZMod (2^r)) ^ M = u := by
      rw [show M = L * 2^d + 1 by simp [M, mul_comm], pow_succ, pow_mul, hu, one_pow, one_mul]
    have hzero : z - z^M ∈ RingHom.ker (PadicInt.toZModPow r : Z₂ →+* ZMod (2^r)) := by
      rw [RingHom.mem_ker, map_sub, map_pow, sub_eq_zero, ← hzu, hzpow]
    have hzle : ‖z - z^M‖ ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      have hh := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (z-z^M) r).mpr
        (PadicInt.ker_toZModPow (p := 2) r ▸ hzero)
      norm_num at hh ⊢
      exact hh
    have hf : oddTest a f = ((z : Q₂) - (z : Q₂)^M) / (n : Q₂) := by
      have hpoint : ((oddPoint a : ℚ) : Q₂) = (z : Q₂) := by
        simp only [oddPoint, z, PadicInt.coe_natCast, Rat.cast_natCast]
      change ((f.eval (oddPoint a) : ℚ) : Q₂) = _
      simp only [f, eval_mul, eval_C, eval_sub, eval_X, eval_pow, Rat.cast_mul,
        Rat.cast_inv, Rat.cast_natCast, Rat.cast_sub, Rat.cast_pow, hpoint]
      rw [div_eq_mul_inv, mul_comm]
    rw [hf, norm_div, div_le_one (norm_pos_iff.mpr hnQ)]
    calc
      ‖(z : Q₂) - (z : Q₂)^M‖ = ‖z - z^M‖ := by rw [← PadicInt.norm_coe]; simp
      _ ≤ (2 : ℝ) ^ (-(r : ℤ)) := hzle
      _ = ((2 : ℝ)⁻¹)^r := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ ≤ ‖(n : Q₂)‖ := hr.le
  refine ⟨M, hMd, ⟨f,hmem⟩, ?_, ?_⟩
  · simp [ev0, f, zero_pow hM.ne']
  · apply Subtype.ext
    change X = (n : P) * (C ((n : ℚ)⁻¹) * (X - X^M)) + X^M
    rw [← mul_assoc, ← map_natCast C, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one, one_mul]
    abel


abbrev SL (A : Type) [CommRing A] := Matrix.SpecialLinearGroup (Fin 3) A
open Matrix.SpecialLinearGroup

def gamma : Subgroup (SL R) := (Matrix.SpecialLinearGroup.map ev0).ker

abbrev G := gamma

lemma entry_gamma (g : G) (i j : Fin 3) : ev0 (g.1 i j) = (1 : SL ℚ) i j := by
  exact congrArg (fun x : SL ℚ => x i j) g.2

def elementary {i j : Fin 3} (hij : i ≠ j) (f : R) (hf : ev0 f = 0) : G :=
  ⟨transvection hij f, by
    change Matrix.SpecialLinearGroup.map ev0 (transvection hij f) = 1
    ext u v
    change ev0 ((↑(transvection hij f) : Matrix (Fin 3) (Fin 3) R) u v) = _
    rw [transvection_coe, Matrix.add_apply, map_add]
    by_cases hu : i = u <;> by_cases hv : j = v <;>
      simp [Matrix.one_apply, hu, hv, hf]⟩

lemma elementary_add {i j : Fin 3} (hij : i ≠ j) (f g : R)
    (hf : ev0 f = 0) (hg : ev0 g = 0) :
    elementary hij (f+g) (by simp [hf,hg]) = elementary hij f hf * elementary hij g hg := by
  apply Subtype.ext
  apply Subtype.ext
  exact (Matrix.transvection_mul_transvection_same i j hij f g).symm

lemma elementary_pow {i j : Fin 3} (hij : i ≠ j) (f : R) (hf : ev0 f = 0) (n : ℕ) :
    elementary hij f hf ^ n = elementary hij ((n : R)*f) (by simp [hf]) := by
  induction n with
  | zero => apply Subtype.ext; simp [elementary]
  | succ n ih =>
    rw [pow_succ, ih]
    rw [← elementary_add hij _ _ (by simp [hf]) hf]
    congr 1
    rw [Nat.cast_succ, add_mul, one_mul]

lemma elementary_comm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (f g : R) (hf : ev0 f = 0) (hg : ev0 g = 0) :
    ⁅elementary hik f hf, elementary hkj g hg⁆ = elementary hij (f*g) (by simp [hf,hg]) := by
  have hmatrix : elementary hik f hf * elementary hkj g hg =
      elementary hij (f*g) (by simp [hf,hg]) * (elementary hkj g hg * elementary hik f hf) := by
    apply Subtype.ext
    apply Subtype.ext
    change ((1 + Matrix.single i k f) * (1 + Matrix.single k j g) : Matrix (Fin 3) (Fin 3) R) =
      (1 + Matrix.single i j (f*g)) * ((1 + Matrix.single k j g) * (1 + Matrix.single i k f))
    have cancel₁ : Matrix.single i j (f*g) * Matrix.single k j g = 0 :=
      Matrix.single_mul_single_of_ne (f*g) i j k hkj.symm g
    have cancel₂ : Matrix.single i j (f*g) * Matrix.single i k f = 0 :=
      Matrix.single_mul_single_of_ne (f*g) i j i hij.symm f
    have cancel₃ : Matrix.single k j g * Matrix.single i k f = 0 :=
      Matrix.single_mul_single_of_ne g k j i hij.symm f
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      cancel₁, cancel₂, cancel₃, add_zero]
    abel
  change (elementary hik f hf * elementary hkj g hg) *
    (elementary hik f hf)⁻¹ * (elementary hkj g hg)⁻¹ = _
  rw [hmatrix]
  group

lemma power_derived (d M : ℕ) (hM : 2^d ≤ M) (i j : Fin 3) (hij : i ≠ j) :
    elementary hij (t^M) (by rw [map_pow, ev0_t, zero_pow (by have := pow_pos (by decide : 0 < 2) d; omega)])
      ∈ Subgroup.derivedSeries G d := by
  induction d generalizing M i j with
  | zero => exact Subgroup.mem_top _
  | succ d ih =>
    let k : Fin 3 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
    have hik : i ≠ k := by fin_cases i <;> fin_cases j <;> simp_all [k]
    have hkj : k ≠ j := by fin_cases i <;> fin_cases j <;> simp_all [k]
    have he : 2^d ≤ M - 2^d := by rw [pow_succ, mul_two] at hM; omega
    have hpos : 0 < (2:ℕ)^d := pow_pos (by decide) _
    have hu : ev0 (t ^ 2^d) = 0 := by simp [ev0_t, zero_pow hpos.ne']
    have hv : ev0 (t ^ (M-2^d)) = 0 := by simp [ev0_t, zero_pow (by omega : M-2^d ≠ 0)]
    have hcomm := Subgroup.commutator_mem_commutator
      (ih _ le_rfl i k hik) (ih _ he k j hkj)
    rw [elementary_comm hij hik hkj _ _ hu hv] at hcomm
    have helem : elementary hij (t ^ 2^d * t ^ (M-2^d)) (by simp [hu,hv]) =
        elementary hij (t^M) (by simp [ev0_t, zero_pow (hpos.trans_le
          (he.trans (Nat.sub_le _ _))).ne']) := by
      apply Subtype.ext
      apply Subtype.ext
      simp only [elementary, transvection_coe, ← pow_add,
        Nat.add_sub_of_le (he.trans (Nat.sub_le _ _))]
    exact helem ▸ hcomm

lemma finite_separates (g : G) (hg : g ≠ 1) : ∃ (a n : ℕ),
    (Matrix.SpecialLinearGroup.map (n := Fin 3) ((PadicInt.toZModPow n).comp (oddIntegral a))) g.1 ≠ 1 := by
  by_contra! h
  apply hg
  apply Subtype.ext
  apply ext
  intro i j
  by_contra! hij
  obtain ⟨a,ha⟩ := odd_separates (g.1 i j - (1 : SL R) i j) (sub_ne_zero.mpr hij)
  apply ha
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hh := congrArg (fun q : SL (ZMod (2^n)) => q i j) (h a n)
  change PadicInt.toZModPow n (oddIntegral a (g.1 i j)) = _ at hh
  rw [map_sub (oddIntegral a), map_sub (PadicInt.toZModPow n),
    map_zero (PadicInt.toZModPow n), sub_eq_zero, hh]
  change (1 : Matrix (Fin 3) (Fin 3) (ZMod (2^n))) i j =
    PadicInt.toZModPow n (oddIntegral a ((1 : Matrix (Fin 3) (Fin 3) R) i j))
  by_cases h' : i = j <;> simp [Matrix.one_apply, h']


def cutoff (k : ℕ) : Ideal P := Ideal.span {X^k}

def reduce (k : ℕ) : G →* SL (P ⧸ cutoff k) :=
  (Matrix.SpecialLinearGroup.map ((Ideal.Quotient.mk _).comp coeffRing.subtype)).comp gamma.subtype

lemma reduce_apply (k : ℕ) (g : G) (i j : Fin 3) :
    reduce k g i j = Ideal.Quotient.mk (cutoff k) (g.1 i j).1 := rfl

lemma in_cutoff_iff (k : ℕ) (g : G) : reduce k g = 1 ↔
    ∀ i j, X^k ∣ (g.1 i j).1 - ((1 : SL R) i j).1 := by
  rw [Matrix.SpecialLinearGroup.ext_iff]
  apply forall_congr' fun i => forall_congr' fun j => ?_
  have h1 : Ideal.Quotient.mk (cutoff k) ((1 : SL R) i j).1 = (1 : SL (P ⧸ cutoff k)) i j := by
    by_cases hij : i = j <;> simp [hij]
  rw [reduce_apply, ← h1, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    cutoff, Ideal.mem_span_singleton]

lemma all_reduce_one (g : G) : reduce 1 g = 1 := by
  apply (in_cutoff_iff _ _).mpr
  intro i j
  simp only [pow_one]
  apply Polynomial.X_dvd_iff.mpr
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_sub]
  change ev0 (g.1 i j) - ev0 ((1 : SL R) i j) = 0
  rw [entry_gamma]
  by_cases hij : i = j <;> simp [ev0, hij]

lemma reduction_commutator (k : ℕ) (g h : G) (hg : reduce k g = 1) (hh : reduce k h = 1) :
    reduce (k+k) ⁅g,h⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  let A : Matrix (Fin 3) (Fin 3) (P ⧸ cutoff (k+k)) := (reduce (k+k) g).1 - 1
  let B : Matrix (Fin 3) (Fin 3) (P ⧸ cutoff (k+k)) := (reduce (k+k) h).1 - 1
  have vanish (x y : G) (hx : reduce k x = 1) (hy : reduce k y = 1) (i l j : Fin 3) :
      (((reduce (k+k) x).1 - 1) i l * ((reduce (k+k) y).1 - 1) l j) = 0 := by
    obtain ⟨u, hu⟩ := (in_cutoff_iff k x).mp hx i l
    obtain ⟨v, hv⟩ := (in_cutoff_iff k y).mp hy l j
    have one_reduced (p q : Fin 3) :
        (1 : Matrix (Fin 3) (Fin 3) (P ⧸ cutoff (k+k))) p q =
          Ideal.Quotient.mk (cutoff (k+k)) ((1 : SL R) p q).1 := by
      by_cases hpq : p = q <;> simp [Matrix.one_apply,hpq]
    change (reduce (k+k) x i l - (1 : Matrix (Fin 3) (Fin 3) (P ⧸ cutoff (k+k))) i l) *
      (reduce (k+k) y l j - (1 : Matrix (Fin 3) (Fin 3) (P ⧸ cutoff (k+k))) l j) = 0
    rw [reduce_apply, reduce_apply, one_reduced, one_reduced, ← map_sub, ← map_sub, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, cutoff, Ideal.mem_span_singleton]
    refine ⟨u*v, ?_⟩
    rw [hu,hv,pow_add]
    ring
  have hab : A*B = 0 := by
    ext i j
    simp only [A,B,Matrix.mul_apply, Matrix.zero_apply, vanish g h hg hh, Finset.sum_const_zero]
  have hba : B*A = 0 := by
    ext i j
    simp only [A,B,Matrix.mul_apply, Matrix.zero_apply, vanish h g hh hg, Finset.sum_const_zero]
  apply Subtype.ext
  change (reduce (k+k) g).1 * (reduce (k+k) h).1 = (reduce (k+k) h).1 * (reduce (k+k) g).1
  have hg' : (reduce (k+k) g).1 = 1+A := by dsimp [A]; abel
  have hh' : (reduce (k+k) h).1 = 1+B := by dsimp [B]; abel
  rw [hg', hh']
  simp only [mul_add, add_mul, one_mul, mul_one, hab, hba, add_zero]
  abel

lemma derived_in_cutoff (d : ℕ) : Subgroup.derivedSeries G d ≤ (reduce (2^d)).ker := by
  induction d with
  | zero => intro x hx; exact all_reduce_one x
  | succ d ih =>
    rw [Subgroup.derivedSeries_succ, pow_succ, mul_two]
    apply Subgroup.commutator_le.mpr
    intro g hg h hh
    exact reduction_commutator _ g h (ih hg) (ih hh)

lemma cutoff_separates (g : G) (hg : g ≠ 1) : ∃ d, g ∉ Subgroup.derivedSeries G d := by
  by_contra! hd
  apply hg
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Polynomial.ext
  intro m
  have hpow : m < 2^(m+1) := by
    exact lt_of_lt_of_le (by omega : m < m+1) (Nat.le_of_lt (Nat.lt_two_pow_self (n := m+1)))
  obtain ⟨u, hu⟩ := ((in_cutoff_iff _ _).mp (derived_in_cutoff (m+1) (hd (m+1)))) i j
  exact congrArg (fun p : P => p.coeff m) hu |>.trans (by
    rw [Polynomial.coeff_X_pow_mul']
    simp [hpow.not_ge])

lemma detects_in_soluble (g : G) (hg : g ≠ 1) :
    ∃ K : Type, ∃ hK : Group K, letI := hK; Group.IsSolvable K ∧ ∃ f : G →* K, f g ≠ 1 := by
  obtain ⟨d,hd⟩ := cutoff_separates g hg
  let D := Subgroup.derivedSeries G d
  letI : D.Normal := Subgroup.derivedSeries_normal G d
  let hom := QuotientGroup.mk' D
  have solvable : Group.IsSolvable (G ⧸ D) := by
    refine ⟨⟨d, ?_⟩⟩
    rw [← Subgroup.map_derivedSeries_eq (f := hom) (QuotientGroup.mk'_surjective D)]
    apply (Subgroup.map_eq_bot_iff _).mpr
    exact le_of_eq (QuotientGroup.ker_mk' D).symm
  exact ⟨G ⧸ D, inferInstance, solvable, hom, fun he => hd ((QuotientGroup.eq_one_iff g).mp he)⟩

lemma detects_in_finite (g : G) (hg : g ≠ 1) :
    ∃ K : Type, ∃ hK : Group K, letI := hK; Finite K ∧ ∃ f : G →* K, f g ≠ 1 := by
  obtain ⟨a,n,hn⟩ := finite_separates g hg
  letI : NeZero (2 ^ n : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  exact ⟨SL (ZMod (2^n)), inferInstance, inferInstance,
    (Matrix.SpecialLinearGroup.map ((PadicInt.toZModPow n).comp (oddIntegral a))).comp gamma.subtype, hn⟩

def witness : G := elementary (i := 0) (j := 1) (by decide) t ev0_t

lemma witness_ne_one : witness ≠ 1 := by
  intro h
  have he := congrArg (fun g : G => (g.1 0 1 : R).1) h
  change (Matrix.transvection 0 1 t 0 1).1 = _ at he
  simp [Matrix.transvection, t] at he

lemma witness_killed (K : Type) [Group K] [Finite K] [Group.IsSolvable K]
    (hom : G →* K) : hom witness = 1 := by
  obtain ⟨d,hd⟩ := Group.IsSolvable.solvable (G := K)
  have hn : Nat.card K ≠ 0 := Nat.card_pos.ne'
  obtain ⟨M,hM,s,hs,ht⟩ := choose_exponent (Nat.card K) d hn
  have hMt : ev0 (t^M) = 0 := by
    have hpos : 0 < 2^d := pow_pos (by decide : 0 < 2) _
    simp [ev0_t, zero_pow (hpos.trans_le hM).ne']
  have hm : hom (elementary (i := 0) (j := 1) (by decide) (t^M) hMt) = 1 := by
    have h := Subgroup.mem_map_of_mem hom (power_derived d M hM 0 1 (by decide))
    simpa [hd] using (Subgroup.map_derivedSeries_le_derivedSeries hom d h)
  have hprod : witness = (elementary (i := 0) (j := 1) (by decide) s hs)^(Nat.card K) *
      elementary (i := 0) (j := 1) (by decide) (t^M) hMt := by
    rw [elementary_pow, ← elementary_add]
    unfold witness
    congr 1
  rw [hprod, map_mul, hm, mul_one, map_pow, pow_card_eq_one']

theorem arzhantseva_de_la_harpe_kahrobaei_sunic_6g :
    (∀ g : G, g ≠ 1 → ∃ K : Type, ∃ hK : Group K,
      letI := hK; Finite K ∧ ∃ f : G →* K, f g ≠ 1) ∧
    (∀ g : G, g ≠ 1 → ∃ K : Type, ∃ hK : Group K,
      letI := hK; Group.IsSolvable K ∧ ∃ f : G →* K, f g ≠ 1) ∧
    (∃ g : G, g ≠ 1 ∧ ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K]
      (f : G →* K), f g = 1) :=
  ⟨detects_in_finite, detects_in_soluble, witness, witness_ne_one, witness_killed⟩

#print axioms arzhantseva_de_la_harpe_kahrobaei_sunic_6g

end Residual

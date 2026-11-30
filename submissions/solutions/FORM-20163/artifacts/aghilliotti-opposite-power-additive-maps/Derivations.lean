import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Tactic

open Polynomial Finset

namespace Ebanks

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem diagonal_interpolation (S : Set K) (hS : S.Infinite) (n : ℕ)
    (P Q : K → K[X]) (hP : ∀ d ∈ S, (P d).degree < ↑n)
    (hagree : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → (P d).eval c = (Q c).eval d)
    (e : K) (he : e ∈ S) : (P e).eval e = (Q e).eval e := by
  classical
  obtain ⟨N, hN, hNn⟩ := (hS.sdiff (Set.finite_singleton e)).exists_subset_card_eq n
  let R : K → K[X] := fun d => Lagrange.interpolate N id (fun c => (Q c).eval d)
  have hR (d : K) (hd : d ∈ S) (hdN : d ∉ N) : P d = R d := by
    apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq N
    · simpa only [hNn] using hP d hd
    · exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    · intro c hc
      rw [show (R d).eval c = (Q c).eval d from
        Lagrange.eval_interpolate_at_node _ (v := id) (Set.injOn_id _) hc]
      exact hagree c (hN hc).1 d hd (fun h => hdN (h ▸ hc))
  let T : K[X] := ∑ c ∈ N, C ((Lagrange.basis N id c).eval e) * Q c
  have hT (d : K) : T.eval d = (R d).eval e := by
    simp only [T, R, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hEQ : T = Q e := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (hS.sdiff (N.finite_toSet.union (Set.finite_singleton e))).mono
    intro d hd
    have hdN : d ∉ N := fun h => hd.2 (Or.inl h)
    have hde : e ≠ d := fun h => hd.2 (Or.inr (by simpa using h.symm))
    rw [Set.mem_ofPred_eq, hT, ← hR d hd.1 hdN]
    exact hagree e he d hd.1 hde
  have heN : e ∉ N := fun h => (hN h).2 rfl
  rw [hR e he heN, ← hT, hEQ]

noncomputable def jet (A : K →+ K) (n : ℕ) (y : K) : K[X] :=
  ∑ i ∈ range n, C ((n.choose (i + 1) : K) * A (y ^ (i + 1))) * X ^ i

omit [CharZero K] in
theorem jet_coeff (A : K →+ K) (n : ℕ) (y : K) (i : ℕ) :
    (jet A n y).coeff i =
      if i < n then (n.choose (i + 1) : K) * A (y ^ (i + 1)) else 0 := by
  classical
  simp only [jet, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [Finset.sum_ite_eq]

omit [CharZero K] in
theorem jet_eval_zero (A : K →+ K) {n : ℕ} (hn : 0 < n) (y : K) :
    (jet A n y).eval 0 = (n : K) * A y := by
  rw [← coeff_zero_eq_eval_zero, jet_coeff, ite_eq_left hn]
  simp

theorem jet_eval_rat (A : K →+ K) (hA : A 1 = 0) (n : ℕ) (y : K) (q : ℚ) :
    A ((1 + (q : K) * y) ^ n) = (q : K) * (jet A n y).eval (q : K) := by
  rw [show 1 + (q : K) * y = (q : K) * y + 1 from add_comm _ _,
    add_pow, map_sum, Finset.sum_range_succ']
  simp only [jet, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, pow_zero, one_pow,
    Nat.choose_zero_right, Nat.cast_one, mul_one, hA, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have map_mul_rat (r : ℚ) (x : K) : A ((r : K) * x) = (r : K) * A x := by
    simpa only [Rat.smul_def] using map_rat_smul A r x
  rw [mul_pow]
  rw [show (q : K) ^ (i + 1) * y ^ (i + 1) * (n.choose (i + 1) : K) =
    (((n.choose (i + 1) : ℚ) * q ^ (i + 1) : ℚ) : K) * y ^ (i + 1) by push_cast; ring]
  rw [map_mul_rat]
  push_cast
  ring

noncomputable def shiftedJet (A : K →+ K) (n : ℕ) (y d : K) : K[X] :=
  ∑ i ∈ range n, C ((n.choose (i + 1) : K) * A (y ^ (i + 1))) * (X - C d) ^ i

omit [CharZero K] in
theorem shiftedJet_eval (A : K →+ K) (n : ℕ) (y d c : K) :
    (shiftedJet A n y d).eval c = (jet A n y).eval (c - d) := by
  simp [shiftedJet, jet, eval_finsetSum]

omit [CharZero K] in
theorem degree_shift_jet_lt (A : K →+ K) (n : ℕ)
    (y d k : K) :
    (C k * shiftedJet A n y d).degree < ↑n := by
  rw [shiftedJet, Finset.mul_sum]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
  intro i hi
  calc
    (C k * (C ((n.choose (i + 1) : K) * A (y ^ (i + 1))) * (X - C d)^i)).degree
      ≤ (i : WithBot ℕ) := by
        rw [← mul_assoc, ← map_mul]
        apply (degree_mul_le _ _).trans
        rw [degree_pow, degree_X_sub_C]
        simpa using add_le_add_left (degree_C_le (R := K)
          (a := k * ((n.choose (i + 1) : K) * A (y ^ (i + 1))))) (i • (1 : WithBot ℕ))
    _ < ↑n := by exact_mod_cast Finset.mem_range.mp hi

theorem additive_proportional
    (A B : K →+ K) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hA : A 1 = 0) (hB : B 1 = 0)
    (H : ∀ x : K, x ≠ 0 → A (x ^ a) + x ^ (a + b) * B (x⁻¹ ^ b) = 0) :
    ∀ y : K, (a : K) * A y = (b : K) * B y := by
  intro y
  by_cases hy : y = 0
  · simp [hy]
  let u := y⁻¹
  have hu : u ≠ 0 := inv_ne_zero hy
  let S : Set K := Set.range ((↑) : ℚ → K) \ {u}
  have hS : S.Infinite := (Set.infinite_range_of_injective Rat.cast_injective).sdiff
    (Set.finite_singleton u)
  let P : K → K[X] := fun d => C ((u - d) ^ (a + b)) * shiftedJet A a (-(u - d)⁻¹) d
  let Q : K → K[X] := fun c => C ((u - c) ^ (a + b)) * shiftedJet B b (-(u - c)⁻¹) c
  have hdegree : ∀ d ∈ S, (P d).degree < ↑a := fun d _ => degree_shift_jet_lt A a _ _ _
  have hoff : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → (P d).eval c = (Q c).eval d := by
    intro c hc d hd hcd
    have hc' : u - c ≠ 0 := sub_ne_zero.mpr (fun h => hc.2 h.symm)
    have hd' : u - d ≠ 0 := sub_ne_zero.mpr (fun h => hd.2 h.symm)
    obtain ⟨cq, rfl⟩ := hc.1
    obtain ⟨dq, rfl⟩ := hd.1
    let x : K := (u - (cq : K)) / (u - (dq : K))
    have hx : x ≠ 0 := div_ne_zero hc' hd'
    have hx₁ : x = 1 + (((cq - dq : ℚ) : K)) * (-(u - (dq : K))⁻¹) := by
      rw [Rat.cast_sub]
      dsimp [x]
      field_simp
      ring
    have hx₂ : x⁻¹ = 1 + (((dq - cq : ℚ) : K)) * (-(u - (cq : K))⁻¹) := by
      rw [Rat.cast_sub]
      dsimp [x]
      rw [inv_div]
      field_simp
      ring
    have hpow : (u - (dq : K)) ^ (a + b) * x ^ (a + b) =
        (u - (cq : K)) ^ (a + b) := by
      rw [← mul_pow]
      congr 1
      dsimp [x]
      field_simp
    have he := congrArg (fun z : K => (u - (dq : K)) ^ (a + b) * z) (H x hx)
    simp only [mul_add, ← mul_assoc, hpow, mul_zero] at he
    have hjetA := jet_eval_rat A hA a (-(u - (dq : K))⁻¹) (cq - dq)
    have hjetB := jet_eval_rat B hB b (-(u - (cq : K))⁻¹) (dq - cq)
    rw [← hx₁, Rat.cast_sub] at hjetA
    rw [← hx₂, Rat.cast_sub] at hjetB
    rw [hjetA, hjetB] at he
    simp only [P, Q, eval_mul, eval_C, shiftedJet_eval]
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hcd))
    linear_combination he
  have hzero : (0 : K) ∈ S := ⟨⟨0, Rat.cast_zero⟩, hu.symm⟩
  have hdiag := diagonal_interpolation S hS a P Q hdegree hoff 0 hzero
  simp only [P, Q, eval_mul, eval_C, shiftedJet_eval, sub_zero, sub_self,
    jet_eval_zero A ha, jet_eval_zero B hb, map_neg, u, inv_inv] at hdiag
  have he := mul_left_cancel₀ (pow_ne_zero (a+b) hu) hdiag
  linear_combination -he

omit [CharZero K] in
private theorem coeff_mul_linear (p q : K[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from by decide]
  simp

private theorem pow_affine_coeff (x : K) (n : ℕ) :
    ((1 + C x * X) ^ n).coeff 0 = 1 ∧
      ((1 + C x * X) ^ n).coeff 1 = (n : K) * x := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    constructor
    · simp [pow_succ, coeff_mul, ih.1]
    · rw [pow_succ, coeff_mul_linear, ih.1, ih.2]
      simp [Polynomial.coeff_one, Nat.cast_succ, add_mul, add_comm]

private theorem double_choose_two (n : ℕ) :
    2 * (n.choose 2 : K) = (n : K) * ((n : K) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linear_combination ih

theorem jordan_of_distinct_powers
    (A : K →+ K) (hA : A 1 = 0) (p q : ℕ)
    (hp : 1 < p) (hq : 1 < q) (hpq : p ≠ q)
    (H : ∀ x : K, x ≠ 0 →
      (q : K) * x ^ q * A (x ^ p) = (p : K) * x ^ p * A (x ^ q)) :
    ∀ x : K, A (x ^ 2) = 2 * x * A x := by
  intro x
  let L : K[X] := C (q : K) * (1 + C x * X) ^ q * jet A p x
  let R : K[X] := C (p : K) * (1 + C x * X) ^ p * jet A q x
  have hLR : L = R := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.infinite_range_of_injective (Rat.cast_injective (α := K))).sdiff
      (Set.finite_singleton 0)).mono
    rintro t ⟨⟨r, rfl⟩, hr⟩
    have hr' : (r : K) ≠ 0 := hr
    let z : K := 1 + (r : K) * x
    have he : (q : K) * z ^ q * A (z ^ p) = (p : K) * z ^ p * A (z ^ q) := by
      by_cases hz : z = 0
      · simp [hz, zero_pow (Nat.zero_lt_of_lt hp).ne', zero_pow (Nat.zero_lt_of_lt hq).ne']
      · exact H z hz
    have ep := jet_eval_rat A hA p x r
    have eq := jet_eval_rat A hA q x r
    change A (z ^ p) = _ at ep
    change A (z ^ q) = _ at eq
    rw [ep, eq] at he
    change L.eval (r : K) = R.eval (r : K)
    simp only [L, R, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    rw [mul_comm x (r : K), ← show z = 1 + (r : K) * x from rfl]
    apply mul_left_cancel₀ hr'
    linear_combination he
  have he := congrArg (fun P : K[X] => P.coeff 1) hLR
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  simp only [L, R, mul_assoc] at he
  simp only [coeff_C_mul] at he
  simp only [coeff_mul_linear, (pow_affine_coeff x q).1,
    (pow_affine_coeff x q).2, (pow_affine_coeff x p).1, (pow_affine_coeff x p).2,
    jet_coeff, ite_eq_left hp0, ite_eq_left hq0, ite_eq_left hp, ite_eq_left hq,
    Nat.choose_one_right, zero_add, one_mul, pow_one, show 1 + 1 = 2 by decide] at he
  have he2 : ((p : K) * q * ((p : K) - q)) * (A (x ^ 2) - 2 * x * A x) = 0 := by
    linear_combination 2 * he - (q : K) * A (x ^ 2) * double_choose_two (K := K) p +
      (p : K) * A (x ^ 2) * double_choose_two (K := K) q
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hq' : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hd : (p : K) - q ≠ 0 := sub_ne_zero.mpr (fun h => hpq (Nat.cast_injective h))
  exact sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_left (mul_ne_zero (mul_ne_zero hp' hq') hd))

theorem leibniz_of_jordan (A : K →+ K) (H : ∀ x, A (x ^ 2) = 2 * x * A x) :
    ∀ x y, A (x * y) = x * A y + y * A x := by
  intro x y
  have e := H (x + y)
  have h : (x + y)^2 = x^2 + (x*y+x*y) + y^2 := by ring
  rw [h, map_add, map_add, map_add, map_add, H x, H y] at e
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  linear_combination e

theorem normalized_opposite_powers
    (A B : K →+ K) (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (hA : A 1 = 0) (hB : B 1 = 0)
    (H : ∀ x : K, x ≠ 0 → A (x ^ a) + x ^ (a + b) * B (x⁻¹ ^ b) = 0) :
    (∀ y : K, (a : K) * A y = (b : K) * B y) ∧
      (∀ x y, A (x * y) = x * A y + y * A x) := by
  have ha0 : 0 < a := Nat.zero_lt_of_lt ha
  have hb0 : 0 < b := Nat.zero_lt_of_lt hb
  have hr := additive_proportional A B a b ha0 hb0 hA hB H
  refine ⟨hr, leibniz_of_jordan A ?_⟩
  let f : K → K := fun x => A x / x
  have hf (x : K) (hx : x ≠ 0) : (b : K) * f (x ^ a) + (a : K) * f (x⁻¹ ^ b) = 0 := by
    have e : (b : K) * A (x ^ a) + (a : K) * x ^ (a + b) * A (x⁻¹ ^ b) = 0 := by
      linear_combination (b : K) * H x hx + x ^ (a + b) * hr (x⁻¹ ^ b)
    suffices h : x ^ a * ((b : K) * f (x ^ a) + (a : K) * f (x⁻¹ ^ b)) = x ^ a * 0 by
      exact mul_left_cancel₀ (pow_ne_zero a hx) h
    simp only [f, inv_pow, div_inv_eq_mul, mul_zero]
    rw [pow_add, inv_pow] at e
    have hxa : x ^ a ≠ 0 := pow_ne_zero a hx
    rw [mul_add, show x ^ a * ((b : K) * (A (x ^ a) / x ^ a)) = (b : K) * A (x ^ a) by
      field_simp]
    linear_combination e
  have hsq (x : K) (hx : x ≠ 0) :
      ((b*b : ℕ) : K) * f (x ^ (a*a)) = ((a*a : ℕ) : K) * f (x ^ (b*b)) := by
    have e₁ := hf (x ^ a) (pow_ne_zero a hx)
    have e₂ := hf (x⁻¹ ^ b) (pow_ne_zero b (inv_ne_zero hx))
    simp only [inv_pow, inv_inv, ← pow_mul] at e₁ e₂
    rw [Nat.mul_comm b a] at e₂
    push_cast
    linear_combination (b : K) * e₁ - (a : K) * e₂
  apply jordan_of_distinct_powers A hA (a*a) (b*b)
  · nlinarith
  · nlinarith
  · intro h
    apply hab
    nlinarith
  · intro x hx
    have h := hsq x hx
    simp only [f] at h
    field_simp at h
    linear_combination h

noncomputable def normalize (A : K →+ K) : K →+ K where
  toFun x := A x - A 1 * x
  map_zero' := by simp
  map_add' x y := by rw [map_add]; ring

theorem opposite_power_classification_forward
    (A B : K →+ K) (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b)
    (H : ∀ x : K, x ≠ 0 → A (x ^ a) + x ^ (a + b) * B (x⁻¹ ^ b) = 0) :
    ∃ (c : K) (D : K →+ K), (∀ x y, D (x * y) = x * D y + y * D x) ∧
      (∀ x, A x = c * x - (b : K) * D x) ∧
      (∀ x, B x = -c * x - (a : K) * D x) := by
  have h1 : A 1 + B 1 = 0 := by simpa using H 1 one_ne_zero
  have hpow (x : K) (hx : x ≠ 0) : x ^ (a + b) * x⁻¹ ^ b = x ^ a := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  have hn (x : K) (hx : x ≠ 0) :
      normalize A (x ^ a) + x ^ (a + b) * normalize B (x⁻¹ ^ b) = 0 := by
    change A (x ^ a) - A 1 * (x ^ a) + x ^ (a + b) *
      (B (x⁻¹ ^ b) - B 1 * (x⁻¹ ^ b)) = 0
    linear_combination H x hx - x ^ a * h1 - B 1 * hpow x hx
  obtain ⟨hr, ht⟩ := normalized_opposite_powers (normalize A) (normalize B)
      a b ha hb hab (by simp [normalize]) (by simp [normalize]) hn
  let D : K →+ K := {
    toFun := fun x => -(b : K)⁻¹ * normalize A x
    map_zero' := by simp
    map_add' := by intro x y; rw [map_add]; ring }
  have hb0 : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hb).ne'
  refine ⟨A 1, D, ?_, ?_, ?_⟩
  · intro x y
    change -(b : K)⁻¹ * normalize A (x * y) =
      x * (-(b : K)⁻¹ * normalize A y) + y * (-(b : K)⁻¹ * normalize A x)
    rw [ht]
    ring
  · intro x
    change A x = A 1 * x - (b : K) * (-(b : K)⁻¹ * (A x - A 1 * x))
    field_simp
    ring
  · intro x
    have hs := hr x
    change (a : K) * (A x - A 1 * x) = (b : K) * (B x - B 1 * x) at hs
    change B x = -A 1 * x - (a : K) * (-(b : K)⁻¹ * (A x - A 1 * x))
    field_simp
    linear_combination -hs + (b : K) * x * h1

private theorem derivation_nat_pow (D : K →+ K)
    (hD : ∀ x y, D (x*y) = x * D y + y * D x) (x : K) (n : ℕ) :
    x * D (x^n) = (n : K) * x^n * D x := by
  have h1 : D 1 = 0 := by
    have e := hD 1 1
    simp only [mul_one, one_mul] at e
    linear_combination -e
  induction n with
  | zero => simp [h1]
  | succ n ih =>
      simp only [pow_succ, hD, Nat.cast_succ]
      linear_combination x * ih

private theorem derivation_inv_pow (D : K →+ K)
    (hD : ∀ x y, D (x*y) = x * D y + y * D x) {x : K} (hx : x ≠ 0) (n : ℕ) :
    x * D (x⁻¹^n) = -(n : K) * x⁻¹^n * D x := by
  have h1 : D 1 = 0 := by
    have e := hD 1 1
    simp only [mul_one, one_mul] at e
    linear_combination -e
  have eh := hD x x⁻¹
  rw [mul_inv_cancel₀ hx, h1] at eh
  have einv : x*x*D x⁻¹ = -D x := by
    linear_combination -x * eh - D x * (mul_inv_cancel₀ hx)
  have ep := derivation_nat_pow D hD x⁻¹ n
  have hprod : x*x * (x⁻¹ * D (x⁻¹^n)) = x * D (x⁻¹^n) := by
    rw [← mul_assoc, mul_assoc x x x⁻¹, mul_inv_cancel₀ hx, mul_one]
  have ed := congrArg (fun y : K => x*x*y) ep
  rw [hprod] at ed
  linear_combination ed + (n : K) * x⁻¹^n * einv

theorem opposite_power_classification_backward (A B : K →+ K) (a b : ℕ)
    (H : ∃ (c : K) (D : K →+ K), (∀ x y, D (x * y) = x * D y + y * D x) ∧
      (∀ x, A x = c * x - (b : K) * D x) ∧
      (∀ x, B x = -c * x - (a : K) * D x)) :
    ∀ x : K, x ≠ 0 → A (x ^ a) + x ^ (a + b) * B (x⁻¹ ^ b) = 0 := by
  obtain ⟨c, D, hD, hA, hB⟩ := H
  intro x hx
  have hpow : x ^ (a+b) * x⁻¹^b = x^a := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  apply mul_left_cancel₀ hx
  rw [hA, hB, mul_zero]
  linear_combination -(b : K) * derivation_nat_pow D hD x a -
    (a : K) * x ^ (a+b) * derivation_inv_pow D hD hx b +
    ((a : K)*(b : K)*D x - c*x) * hpow

/-- Ebanks's Problem 3.7 for the previously unresolved unequal exponents.
The equal-exponent case is Halter–Koch's divisibility case. -/
theorem opposite_power_classification (A B : K →+ K) (a b : ℕ)
    (ha : 1 < a) (hb : 1 < b) (hab : a ≠ b) :
    (∀ x : K, x ≠ 0 → A (x ^ a) + x ^ (a + b) * B (x⁻¹ ^ b) = 0) ↔
    ∃ (c : K) (D : K →+ K), (∀ x y, D (x * y) = x * D y + y * D x) ∧
      (∀ x, A x = c * x - (b : K) * D x) ∧
      (∀ x, B x = -c * x - (a : K) * D x) :=
  ⟨opposite_power_classification_forward A B a b ha hb hab,
    opposite_power_classification_backward A B a b⟩

/-- Equation (23) and formula (24), in Ebanks's original integer parameters. -/
theorem problem_3_7_unequal (A B : K →+ K) (j k : ℤ)
    (hjk : -k < j - 1) (hk : 1 < -k) (hne : j + k ≠ -k) :
    (∀ x : K, x ≠ 0 → A (x ^ (j + k)) + x ^ j * B (x ^ k) = 0) ↔
    ∃ (c : K) (D : K →+ K), (∀ x y, D (x * y) = x * D y + y * D x) ∧
      (∀ x, A x = c * x + (k : K) * D x) ∧
      (∀ x, B x = -c * x - ((j + k : ℤ) : K) * D x) := by
  let a := (j+k).toNat
  let b := (-k).toNat
  have ha : 1 < a := by dsimp [a]; omega
  have hb : 1 < b := by dsimp [b]; omega
  have ha' : (a : ℤ) = j+k := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = -k := Int.toNat_of_nonneg (by omega)
  have hab : a ≠ b := by
    intro h
    apply hne
    rw [← ha', ← hb', h]
  have hj : ((a+b : ℕ) : ℤ) = j := by
    rw [Int.natCast_add, ha', hb']
    ring
  have hneg : -(b : ℤ) = k := by rw [hb', neg_neg]
  have h₁ (x : K) : x ^ (j + k) = x ^ a := by rw [← ha', zpow_natCast]
  have h₂ (x : K) : x ^ j = x ^ (a+b) := by rw [← hj, zpow_natCast]
  have h₃ (x : K) : x ^ k = x⁻¹ ^ b := by rw [← hneg, zpow_neg, zpow_natCast, inv_pow]
  have h₄ : (k : K) = -(b : K) := by
    simpa using congrArg (fun x : ℤ => (x : K)) hneg.symm
  have h₅ : ((j + k : ℤ) : K) = (a : K) := by exact_mod_cast ha'.symm
  simp only [h₁, h₂, h₃, h₄, h₅, neg_mul, ← sub_eq_add_neg]
  simpa only [neg_mul] using opposite_power_classification A B a b ha hb hab

end Ebanks

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Resolution of the Hyper-Bentness Question and Conjecture for Mesnager's Functions (ARXC-30043)

**Problem Source:** Chunming Tang, Peng Han, Qi Wang, Jun Zhang, and Yanfeng Qi,
*"An Open Problem on the Bentness of Mesnager's Functions"*, arXiv:2109.13421v1 (2021).

In Section 1 (Equation (2) and Theorem 1) and Section 4 (*Concluding remarks*, `main.tex`,
lines 715–716), for `n = 2m` with `m` an even positive integer, `a ∈ F_{2^n}^*`, and `b ∈ F_4^*`,
Tang et al. study Mesnager's binomial Boolean functions
  `f_{a,b}(x) = Tr_1^n(a x^{2^m - 1}) + Tr_1^2(b x^{(2^n - 1)/3})`,
which are bent if and only if the Kloosterman sum
  `K_m(a^{2^m + 1}) = 1 + ∑_{x ∈ F_{2^m}^*} (-1)^{Tr_1^m(a^{2^m + 1} x + x^{-1})}`
equals `4` (Theorem 1), and pose the open question and conjecture:

> *"A related question is whether the bent function arising from Theorem 1 is hyper-bent.
> We have checked by computer that the answer is no in all cases when `m = 4, 6, 8` and `10`,
> and we believe that the answer is no in general."*

(Here, per `main.tex` lines 205–206, a Boolean function `f` over `F_{2^n}` is *hyper-bent* if
`f(x^k)` is bent for every `k` coprime to `2^n - 1`.)

## Main Results Formalized in This File

Over **any** finite field `F` of cardinality `2^(2m)` (as well as concretely over
`GaloisField 2 (2 * m)`), we establish the complete dichotomy across **all** even positive
integers `m`:

1. **Affirmative Proof of Tang et al.'s Conjecture for ALL Even `m ≥ 4`
   (`mesnagerFn_not_hyperBent_of_even_ge_four` and `tang_section4_conjecture_even_ge_four`):**
   For **every** even integer `m ≥ 4`, **every** finite field `F` with `|F| = 2^(2m)`,
   **every** `a ∈ F^*`, and **every** `b ∈ F_4^*` (`b ≠ 0 ∧ b^3 = 1`) — and hence in particular
   for **every** bent function `f_{a,b}` with `K_m(a^{2^m + 1}) = 4` arising from Theorem 1 —
   `f_{a,b}` is **NOT hyper-bent**. Specifically, `k_m = 2^(2m) - 2^m + 1` satisfies
   `gcd(k_m, 2^(2m) - 1) = 1`, yet `x ↦ f_{a,b}(x^{k_m})` is not bent.

2. **Exact Characterization of the Unique Small Exception `m = 2` (`n = 4`, `|F| = 16`)
   (`kloostermanSum_two_eq_four_iff`, `mesnagerFn_two_hyperBent_of_kloosterman_eq_four`):**
   When `m = 2` (`|F| = 16`), `K_2(a^5) = 4 ↔ a^5 = 1`, there exist pairs `(a, b) ∈ F^* × F_4^*`
   satisfying `K_2(a^5) = 4`, and **every** resulting bent function `f_{a,b}` **IS hyper-bent**
   (explaining why Tang et al.'s negative computer check begins at `m = 4`).

3. **Complete All-Even-`m` Dichotomy & Concrete `GaloisField 2 (2 * m)` Instantiations
   (`tang_section4_hyperBent_dichotomy` and `tang_section4_galoisField_dichotomy`):**
   For every even `m ≥ 2` and every pair `(a, b) ∈ F^* × F_4^*` satisfying `K_m(a^{2^m + 1}) = 4`,
   `f_{a,b}` is hyper-bent **if and only if `m = 2`**, with explicit non-vacuity witnesses over
   `GaloisField 2 (2 * m)`.
-/

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace ARXC30043

open scoped BigOperators
open Polynomial

/-! ## Section 1: Exact Problem Definitions (Verbatim from `arXiv:2109.13421v1`) -/

/-- The finite-field trace polynomial `Tr_1^k(x) = x + x^2 + ⋯ + x^{2^{k-1}}` (`main.tex`, L295). -/
def trF {F : Type*} [CommSemiring F] (k : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range k, x ^ (2 ^ j)

/-- Multiplicative `±1` character `(-1)^z` on Boolean values `{0, 1} ⊂ F`:
maps `0 ↦ 1` and any nonzero (`1`) value to `-1`. -/
def signZ {F : Type*} [Zero F] [DecidableEq F] (z : F) : ℤ :=
  if z = 0 then 1 else -1

/-- Walsh coefficient `W_f(c) = ∑_{x ∈ F_{2^n}} (-1)^{f(x) + Tr_1^n(c x)}` (`main.tex`, Eq. (1), L198). -/
def walsh {F : Type*} [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (f : F → F) (c : F) : ℤ :=
  ∑ x : F, signZ (f x + trF n (c * x))

/-- A Boolean function `f` over `F_{2^{2m}}` is *bent* if `W_f(c) ∈ {2^m, -2^m}` for all `c ∈ F_{2^{2m}}`
(`main.tex`, L201–202). -/
def IsBent {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (f : F → F) : Prop :=
  ∀ c : F, walsh (2 * m) f c = (2 : ℤ) ^ m ∨ walsh (2 * m) f c = -((2 : ℤ) ^ m)

/-- Composition `x ↦ f(x^k)` with a power monomial. -/
def powerComp {F : Type*} [Monoid F] (f : F → F) (k : ℕ) : F → F :=
  fun x => f (x ^ k)

/-- A Boolean function `f` over `F_{2^{2m}}` is *hyper-bent* if `x ↦ f(x^k)` is bent for every `k`
coprime to `2^{2m} - 1` (`main.tex`, L205–206). -/
def IsHyperBent {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (f : F → F) : Prop :=
  ∀ k : ℕ, Nat.Coprime k (2 ^ (2 * m) - 1) → IsBent m (powerComp f k)

/-- Membership in the multiplicative subgroup `F_4^* = {b ∈ F | b ≠ 0 ∧ b^3 = 1} ⊂ F_{2^{2m}}^*`. -/
def IsInF4Star {F : Type*} [Field F] (b : F) : Prop :=
  b ≠ 0 ∧ b ^ 3 = 1

/-- Mesnager's binomial Boolean function (`main.tex`, Eq. (2), L239):
`f_{a,b}(x) = Tr_1^{2m}(a x^{2^m - 1}) + Tr_1^2(b x^{(2^{2m} - 1) / 3})`. -/
def mesnagerFn {F : Type*} [Field F] (m : ℕ) (a b : F) (x : F) : F :=
  trF (2 * m) (a * x ^ (2 ^ m - 1)) + trF 2 (b * x ^ ((2 ^ (2 * m) - 1) / 3))

/-- Binary Kloosterman sum over `F_{2^m}^* ⊂ F_{2^{2m}}^*` (`main.tex`, L160 & L242):
`K_m(c) = 1 + ∑_{x ∈ F_{2^m}^*} (-1)^{Tr_1^m(c x + x^{-1})}`. -/
def kloostermanSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (m : ℕ) (c : F) : ℤ :=
  1 + ∑ x ∈ Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ (2 ^ m - 1) = 1),
    signZ (trF m (c * x + x⁻¹))

/-! ## Section 2: Characteristic-2 Field Algebra and Trace Properties -/

private lemma ite_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

/-- Any finite field `F` of cardinality `2^(2m)` (`m ≥ 1`) automatically has characteristic `2`. -/
lemma charP_two_of_card_pow_two (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (_hm : 1 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m)) : CharP F 2 := by
  obtain ⟨p, hp_char, k, hp_prime, hcard_p⟩ := FiniteField.card' F
  have hk_pos : 0 < (k : ℕ) := k.prop
  have hp_dvd_pow : p ∣ 2 ^ (2 * m) := by
    rw [← hcard, hcard_p]
    exact dvd_pow_self p (by omega)
  have hp_dvd_two : p ∣ 2 := hp_prime.dvd_of_dvd_pow hp_dvd_pow
  have hp_eq : p = 2 := (Nat.dvd_prime Nat.prime_two).1 hp_dvd_two |>.resolve_left hp_prime.ne_one
  subst hp_eq
  exact hp_char

section CharTwoAlgebra

variable {F : Type*} [Field F]

lemma charTwo_add_self [CharP F 2] (x : F) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

lemma charTwo_neg_eq [CharP F 2] (x : F) : -x = x :=
  CharTwo.neg_eq x

lemma charTwo_sub_eq_add [CharP F 2] (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, charTwo_neg_eq]

lemma add_pow_two_pow [CharP F 2] (r : ℕ) (x y : F) :
    (x + y) ^ (2 ^ r) = x ^ (2 ^ r) + y ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

lemma sum_pow_two_pow [CharP F 2] {ι : Type*} (s : Finset ι) (g : ι → F) (r : ℕ) :
    (∑ i ∈ s, g i) ^ (2 ^ r) = ∑ i ∈ s, (g i) ^ (2 ^ r) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hpos : 2 ^ r ≠ 0 := by positivity
    simp [zero_pow hpos]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

lemma eq_zero_or_one_of_sq_eq (z : F) (hz : z ^ 2 = z) : z = 0 ∨ z = 1 := by
  have hmul : z * (z - 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.1 hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

lemma trF_zero (k : ℕ) : trF k (0 : F) = 0 := by
  unfold trF
  refine Finset.sum_eq_zero fun j _ => ?_
  have hpos : 2 ^ j ≠ 0 := by positivity
  exact zero_pow hpos

lemma trF_add [CharP F 2] (k : ℕ) (x y : F) : trF k (x + y) = trF k x + trF k y := by
  unfold trF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => add_pow_two_pow j x y

lemma trF_sq [CharP F 2] (k : ℕ) (x : F) : (trF k x) ^ 2 = trF k (x ^ 2) := by
  unfold trF
  have hsq : (∑ j ∈ Finset.range k, x ^ (2 ^ j)) ^ (2 ^ 1) =
      ∑ j ∈ Finset.range k, (x ^ (2 ^ j)) ^ (2 ^ 1) :=
    sum_pow_two_pow (Finset.range k) (fun j => x ^ (2 ^ j)) 1
  rw [pow_one] at hsq
  rw [hsq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

lemma trF_sq_add_self [CharP F 2] (k : ℕ) (x : F) :
    (trF k x) ^ 2 + trF k x = x ^ (2 ^ k) + x := by
  induction k with
  | zero =>
    simp [trF, charTwo_add_self]
  | succ k ih =>
    have hstep : trF (k + 1) x = trF k x + x ^ (2 ^ k) := by
      unfold trF
      rw [Finset.sum_range_succ]
    rw [hstep, add_pow_char, ← pow_mul]
    have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
    rw [hmul]
    calc ((trF k x) ^ 2 + x ^ (2 ^ (k + 1))) + (trF k x + x ^ (2 ^ k))
        = ((trF k x) ^ 2 + trF k x) + x ^ (2 ^ (k + 1)) + x ^ (2 ^ k) := by ring
      _ = (x ^ (2 ^ k) + x) + x ^ (2 ^ (k + 1)) + x ^ (2 ^ k) := by rw [ih]
      _ = x ^ (2 ^ (k + 1)) + x + (x ^ (2 ^ k) + x ^ (2 ^ k)) := by ring
      _ = x ^ (2 ^ (k + 1)) + x := by rw [charTwo_add_self, add_zero]

lemma trF_eq_zero_or_one_of_pow_eq [CharP F 2] {k : ℕ} {x : F} (hx : x ^ (2 ^ k) = x) :
    trF k x = 0 ∨ trF k x = 1 := by
  have h := trF_sq_add_self k x
  rw [hx, charTwo_add_self] at h
  have hsq : (trF k x) ^ 2 = trF k x := by
    calc (trF k x) ^ 2 = ((trF k x) ^ 2 + trF k x) + trF k x := by
          rw [add_assoc, charTwo_add_self, add_zero]
      _ = 0 + trF k x := by rw [h]
      _ = trF k x := zero_add _
  exact eq_zero_or_one_of_sq_eq (trF k x) hsq

lemma trF_two_pow_eq [CharP F 2] {k : ℕ} {x : F} (hx : x ^ (2 ^ k) = x) (r : ℕ) :
    trF k (x ^ (2 ^ r)) = trF k x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ← trF_sq, ← ih]
    have hpow : (x ^ (2 ^ r)) ^ (2 ^ k) = x ^ (2 ^ r) := by
      rw [← pow_mul, mul_comm, pow_mul, hx]
    rcases trF_eq_zero_or_one_of_pow_eq hpow with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num

lemma signZ_zero [DecidableEq F] : signZ (0 : F) = 1 := by
  simp [signZ]

lemma signZ_one [DecidableEq F] : signZ (1 : F) = -1 := by
  simp [signZ]

lemma signZ_mul [CharP F 2] [DecidableEq F] {u v : F}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    signZ (u + v) = signZ u * signZ v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [signZ]
  · simp [signZ]
  · simp [signZ]
  · rw [charTwo_add_self, signZ_zero, signZ_one]; norm_num

lemma signZ_add_decomp [CharP F 2] [DecidableEq F] {u v : F}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    signZ (u + v) = signZ u + signZ v - 1 + 4 * (if u * v = 0 then (0 : ℤ) else 1) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · simp [signZ]
  · simp [signZ]
  · simp [signZ]
  · rw [charTwo_add_self, mul_one, signZ_zero, signZ_one, ite_neg one_ne_zero]; norm_num

end CharTwoAlgebra

/-! ## Section 3: Non-Degeneracy of Trace and Fourier Orthogonality over `F` -/

section FiniteFieldFourier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
lemma pow_two_mul_eq_self {m : ℕ} (hcard : Fintype.card F = 2 ^ (2 * m)) (x : F) :
    x ^ (2 ^ (2 * m)) = x := by
  simpa [hcard] using FiniteField.pow_card x

omit [DecidableEq F] in
lemma pow_two_mul_sub_one_eq_one {m : ℕ} (hcard : Fintype.card F = 2 ^ (2 * m))
    {x : F} (hx : x ≠ 0) : x ^ (2 ^ (2 * m) - 1) = 1 := by
  simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx

omit [DecidableEq F] in
lemma trF_two_mul_bool [CharP F 2] {m : ℕ} (hcard : Fintype.card F = 2 ^ (2 * m)) (x : F) :
    trF (2 * m) x = 0 ∨ trF (2 * m) x = 1 :=
  trF_eq_zero_or_one_of_pow_eq (pow_two_mul_eq_self hcard x)

lemma trF_two_f4_bool [CharP F 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) {b : F} (hb : IsInF4Star b) (x : F) :
    trF 2 (b * x ^ ((2 ^ (2 * m) - 1) / 3)) = 0 ∨
    trF 2 (b * x ^ ((2 ^ (2 * m) - 1) / 3)) = 1 := by
  refine trF_eq_zero_or_one_of_pow_eq ?_
  by_cases hx : x = 0
  · subst hx
    have hpos : (2 ^ (2 * m) - 1) / 3 ≠ 0 := by
      have : 4 ≤ 2 ^ (2 * m) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp [zero_pow hpos]
  · have h3_dvd : 3 ∣ 2 ^ (2 * m) - 1 := by
      have hrec : ∀ n, 3 ∣ 4 ^ n - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
          have heq : 4 ^ (n + 1) - 1 = 3 * 4 ^ n + (4 ^ n - 1) := by
            rw [pow_succ]; omega
          rw [heq]
          exact dvd_add (dvd_mul_right 3 _) ih
      have h4 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; rfl
      rw [h4]
      exact hrec m
    have hpow3 : (b * x ^ ((2 ^ (2 * m) - 1) / 3)) ^ 3 = 1 := by
      rw [mul_pow, hb.2, one_mul, ← pow_mul, Nat.div_mul_cancel h3_dvd,
        pow_two_mul_sub_one_eq_one hcard hx]
    calc (b * x ^ ((2 ^ (2 * m) - 1) / 3)) ^ (2 ^ 2)
        = (b * x ^ ((2 ^ (2 * m) - 1) / 3)) ^ 3 * (b * x ^ ((2 ^ (2 * m) - 1) / 3)) := by ring
      _ = b * x ^ ((2 ^ (2 * m) - 1) / 3) := by rw [hpow3, one_mul]

omit [Fintype F] [DecidableEq F] in
lemma eval_finsetSum_eq {ι : Type*} (s : Finset ι) (f : ι → F[X]) (z : F) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

omit [Fintype F] [DecidableEq F] in
lemma coeff_finsetSum_eq {ι : Type*} (s : Finset ι) (f : ι → F[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

/-- The trace `Tr_1^{2m} : F → F` does not vanish identically because it is a polynomial of degree
`2^{2m-1} < 2^{2m} = |F|`. -/
lemma exists_trF_eq_one [CharP F 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) : ∃ z₀ : F, trF (2 * m) z₀ = 1 := by
  let N := 2 * m
  have hN : 2 ≤ N := by omega
  let P : F[X] := ∑ j ∈ Finset.range N, X ^ (2 ^ j)
  have hP_eval : ∀ z : F, P.eval z = trF N z := by
    intro z
    dsimp only [P, trF]
    rw [eval_finsetSum_eq]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hP_coeff : P.coeff (2 ^ (N - 1)) = 1 := by
    dsimp only [P]
    rw [coeff_finsetSum_eq, Finset.sum_eq_single (N - 1)]
    · simp
    · intro j _ hne
      rw [coeff_X_pow, ite_neg]
      intro heq
      exact hne ((Nat.pow_right_injective (by decide : 1 < 2)) heq.symm)
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.2 (by omega)))
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hP_coeff
    exact zero_ne_one hP_coeff
  have hP_deg : P.natDegree ≤ 2 ^ (N - 1) := by
    refine natDegree_sum_le_of_forall_le (Finset.range N) (fun j => (X : F[X]) ^ (2 ^ j)) ?_
    intro j hj
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.1 hj; omega)
  by_contra hall
  simp only [not_exists] at hall
  have hall0 : ∀ z : F, P.eval z = 0 := by
    intro z
    rw [hP_eval]
    rcases trF_two_mul_bool hcard z with h0 | h1
    · exact h0
    · exact False.elim (hall z h1)
  have hsub : (Finset.univ : Finset F).val ⊆ P.roots := by
    intro z _
    exact (mem_roots hP_ne).2 (hall0 z)
  have hcard_le : Fintype.card F ≤ P.natDegree :=
    Polynomial.card_le_degree_of_subset_roots hsub
  have hlt : 2 ^ (N - 1) < 2 ^ N :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have : 2 ^ N ≤ 2 ^ (N - 1) := by
    calc 2 ^ N = Fintype.card F := hcard.symm
      _ ≤ P.natDegree := hcard_le
      _ ≤ 2 ^ (N - 1) := hP_deg
  omega

/-- Additive character orthogonality on `F`:
`∑_{c ∈ F} (-1)^{Tr_1^{2m}(c y)} = 2^{2m}` if `y = 0`, and `0` if `y ≠ 0`. -/
lemma sum_signZ_trF_mul [CharP F 2] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (y : F) :
    (∑ c : F, signZ (trF (2 * m) (c * y))) = if y = 0 then (2 : ℤ) ^ (2 * m) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [trF_zero, signZ_zero, hcard]
  · rw [ite_neg hy]
    rcases exists_trF_eq_one hm hcard with ⟨z₀, hz₀⟩
    let c₀ : F := z₀ * y⁻¹
    have hc₀_tr : trF (2 * m) (c₀ * y) = 1 := by
      dsimp only [c₀]
      rw [mul_assoc, inv_mul_cancel₀ hy, mul_one, hz₀]
    let S := ∑ c : F, signZ (trF (2 * m) (c * y))
    have hbij : S = ∑ c : F, signZ (trF (2 * m) ((c + c₀) * y)) :=
      Fintype.sum_equiv (Equiv.addRight c₀)
        (fun c => signZ (trF (2 * m) ((c + c₀) * y)))
        (fun c => signZ (trF (2 * m) (c * y))) (fun _ => rfl) |>.symm
    have hshift : S = -S := by
      calc S = ∑ c : F, signZ (trF (2 * m) ((c + c₀) * y)) := hbij
        _ = ∑ c : F, -signZ (trF (2 * m) (c * y)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [add_mul, trF_add, hc₀_tr,
              signZ_mul (trF_two_mul_bool hcard (c * y)) (Or.inr rfl), signZ_one, mul_neg_one]
        _ = -S := by dsimp only [S]; rw [Finset.sum_neg_distrib]
    linarith

end FiniteFieldFourier

/-! ## Section 4: Subspace Cube Sums, Mod-8 Bent Criterion, and Frobenius Cube Lemmas -/

/-- Fixed-point-free involution on a `Finset` implies even cardinality. -/
lemma two_dvd_card_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α)
    (τ : α → α) (hmem : ∀ x ∈ s, τ x ∈ s) (hinvol : ∀ x ∈ s, τ (τ x) = x)
    (hfpf : ∀ x ∈ s, τ x ≠ x) : 2 ∣ s.card := by
  classical
  suffices ∀ n (t : Finset α),
      (∀ x ∈ t, τ x ∈ t) → (∀ x ∈ t, τ (τ x) = x) → (∀ x ∈ t, τ x ≠ x) → t.card = n → 2 ∣ n from
    this s.card s hmem hinvol hfpf rfl
  intro n
  refine Nat.strongRecOn n fun n ih t ht_mem ht_invol ht_fpf hcard => ?_
  rcases n with _ | n1
  · exact dvd_zero 2
  · have hne : t.Nonempty := Finset.card_pos.1 (by omega)
    rcases hne with ⟨x, hx⟩
    let y := τ x
    have hy : y ∈ t := ht_mem x hx
    have hyx : y ≠ x := ht_fpf x hx
    have hτy : τ y = x := ht_invol x hx
    rcases n1 with _ | m'
    · have hsub : ({x, y} : Finset α) ⊆ t := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact hx
        · rw [Finset.mem_singleton.1 hz']; exact hy
      have hcard2 : ({x, y} : Finset α).card = 2 := Finset.card_pair hyx.symm
      have hle := Finset.card_le_card hsub
      omega
    · let t' := (t.erase x).erase y
      have hy_er : y ∈ t.erase x := Finset.mem_erase.2 ⟨hyx, hy⟩
      have hcard_t' : t'.card = m' := by
        dsimp only [t']
        rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hx, hcard]
        omega
      have hmem' : ∀ z ∈ t', τ z ∈ t' := by
        intro z hz
        have hz1 := Finset.mem_erase.1 hz
        have hz2 := Finset.mem_erase.1 hz1.2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, ht_mem z hz2.2⟩⟩
        · intro hτz_eq_y
          have := congrArg τ hτz_eq_y
          rw [ht_invol z hz2.2, hτy] at this
          exact hz2.1 this
        · intro hτz_eq_x
          have := congrArg τ hτz_eq_x
          rw [ht_invol z hz2.2] at this
          exact hz1.1 this
      have hinvol' : ∀ z ∈ t', τ (τ z) = z := fun z hz =>
        ht_invol z (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2
      have hfpf' : ∀ z ∈ t', τ z ≠ z := fun z hz =>
        ht_fpf z (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2
      have hdvd : 2 ∣ m' := ih m' (by omega) t' hmem' hinvol' hfpf' hcard_t'
      rw [Nat.add_assoc]
      exact dvd_add hdvd (dvd_refl 2)

private abbrev snocFn {α : Type*} {k : ℕ} (v : Fin k → α) (y : α) : Fin (k + 1) → α :=
  @Fin.snoc k (fun _ => α) v y

/-- `F_2`-cube linear combination `∑_{s : Fin k} (if ε s then w s else 0)` in `F`. -/
def linComb {F : Type*} [AddCommMonoid F] {k : ℕ} (w : Fin k → F) (ε : Fin k → Bool) : F :=
  ∑ s : Fin k, if ε s then w s else 0

lemma linComb_scale {F : Type*} [Semiring F] {k : ℕ} (t : F) (w : Fin k → F)
    (ε : Fin k → Bool) : linComb (fun s => t * w s) ε = t * linComb w ε := by
  unfold linComb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases ε s <;> simp

lemma linComb_snoc {F : Type*} [AddCommMonoid F] {k : ℕ} (v : Fin k → F) (y : F)
    (ε : Fin k → Bool) (b : Bool) :
    linComb (snocFn v y) (snocFn ε b) = linComb v ε + (if b then y else 0) := by
  unfold linComb snocFn
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc]

/-- Splitting a sum over `Fin (k + 1) → Bool` into `b = false` and `b = true` at the last coordinate. -/
lemma sum_boolCube_snoc {R : Type*} [AddCommMonoid R] {k : ℕ}
    (Φ : (Fin (k + 1) → Bool) → R) :
    (∑ ε : Fin (k + 1) → Bool, Φ ε) =
    ∑ ε' : Fin k → Bool, (Φ (snocFn ε' false) + Φ (snocFn ε' true)) := by
  let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
    Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.snocEquiv_apply]
  rw [add_comm, ← Finset.sum_add_distrib]

/-- Product-sum identity over the Boolean hypercube `Fin k → Bool`. -/
lemma sum_boolCube_prod {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (u : Fin k → R),
      (∑ ε : Fin k → Bool, ∏ s : Fin k, (if ε s then u s else 1)) =
      ∏ s : Fin k, (1 + u s)
  | 0, u => by simp
  | k + 1, u => by
    rw [sum_boolCube_snoc]
    have hterm : ∀ (b : Bool) (ε' : Fin k → Bool),
        (∏ s : Fin (k + 1), (if snocFn ε' b s then u s else 1)) =
        (∏ s : Fin k, (if ε' s then u (Fin.castSucc s) else 1)) *
          (if b then u (Fin.last k) else 1) := by
      intro b ε'
      unfold snocFn
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc]
    simp_rw [hterm]
    have hcombine : ∀ ε' : Fin k → Bool,
        (∏ s : Fin k, (if ε' s then u (Fin.castSucc s) else 1)) * 1 +
        (∏ s : Fin k, (if ε' s then u (Fin.castSucc s) else 1)) * u (Fin.last k) =
        (∏ s : Fin k, (if ε' s then u (Fin.castSucc s) else 1)) * (1 + u (Fin.last k)) := by
      intro ε'; ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp_rw [hcombine, ← Finset.sum_mul, sum_boolCube_prod k (fun s => u (Fin.castSucc s)),
      Fin.prod_univ_castSucc]

/-- **Step A (`eight_dvd_cube_sum_of_isBent`):**
For `m ≥ 4`, any bent Boolean-valued function `g : F → F` (`∀ x, g x = 0 ∨ g x = 1`) on a finite
field `F` of order `2^(2m)` satisfies `8 ∣ ∑_{ε ∈ {0,1}^{m+2}} (-1)^{g(linComb w ε)}` for **every**
tuple `w : Fin (m + 2) → F`. -/
lemma eight_dvd_cube_sum_of_isBent {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {m : ℕ} (hm : 4 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m))
    {g : F → F} (hg_bool : ∀ x : F, g x = 0 ∨ g x = 1) (hg_bent : IsBent m g)
    (w : Fin (m + 2) → F) :
    (8 : ℤ) ∣ ∑ ε : Fin (m + 2) → Bool, signZ (g (linComb w ε)) := by
  let V_w : Finset F := Finset.univ.filter (fun c : F => ∀ s : Fin (m + 2), trF (2 * m) (c * w s) = 0)
  have hcube_char : ∀ c : F,
      (∑ ε : Fin (m + 2) → Bool, signZ (trF (2 * m) (c * linComb w ε))) =
      if c ∈ V_w then (2 : ℤ) ^ (m + 2) else 0 := by
    intro c
    have hexpand : ∀ ε : Fin (m + 2) → Bool,
        signZ (trF (2 * m) (c * linComb w ε)) =
        ∏ s : Fin (m + 2), (if ε s then signZ (trF (2 * m) (c * w s)) else 1) := by
      intro ε
      unfold linComb
      rw [Finset.mul_sum]
      have hrec : ∀ (S : Finset (Fin (m + 2))),
          signZ (trF (2 * m) (∑ s ∈ S, c * (if ε s then w s else 0))) =
          ∏ s ∈ S, (if ε s then signZ (trF (2 * m) (c * w s)) else 1) := by
        intro S
        induction S using Finset.induction with
        | empty => simp [trF_zero, signZ_zero]
        | @insert s S hs ih =>
          rw [Finset.sum_insert hs, trF_add,
            signZ_mul (trF_two_mul_bool hcard _) (trF_two_mul_bool hcard _),
            ih, Finset.prod_insert hs]
          congr 1
          cases ε s <;> simp [trF_zero, signZ_zero]
      exact hrec Finset.univ
    simp_rw [hexpand]
    rw [sum_boolCube_prod]
    by_cases hc : c ∈ V_w
    · rw [ite_pos hc]
      have hall := (Finset.mem_filter.1 hc).2
      have h2 : ∀ s : Fin (m + 2), (1 : ℤ) + signZ (trF (2 * m) (c * w s)) = 2 := by
        intro s; rw [hall s, signZ_zero]; rfl
      simp [h2]
    · rw [ite_neg hc]
      simp only [V_w, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc
      rcases hc with ⟨s₀, hs₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rcases trF_two_mul_bool hcard (c * w s₀) with h0 | h1
      · exact False.elim (hs₀ h0)
      · rw [h1, signZ_one]; norm_num
  have hway1 : (∑ c : F, walsh (2 * m) g c *
      (∑ ε : Fin (m + 2) → Bool, signZ (trF (2 * m) (c * linComb w ε)))) =
      (2 : ℤ) ^ (m + 2) * ∑ c ∈ V_w, walsh (2 * m) g c := by
    simp_rw [hcube_char, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr (by ext c; simp [V_w]) fun c _ => mul_comm _ _
  have hway2 : (∑ c : F, walsh (2 * m) g c *
      (∑ ε : Fin (m + 2) → Bool, signZ (trF (2 * m) (c * linComb w ε)))) =
      (2 : ℤ) ^ (2 * m) * ∑ ε : Fin (m + 2) → Bool, signZ (g (linComb w ε)) := by
    have hpoint : ∀ (c x : F) (ε : Fin (m + 2) → Bool),
        signZ (g x + trF (2 * m) (c * x)) * signZ (trF (2 * m) (c * linComb w ε)) =
        signZ (g x) * signZ (trF (2 * m) (c * (x + linComb w ε))) := by
      intro c x ε
      rw [signZ_mul (hg_bool x) (trF_two_mul_bool hcard (c * x)), mul_assoc,
        ← signZ_mul (trF_two_mul_bool hcard (c * x)) (trF_two_mul_bool hcard (c * linComb w ε)),
        ← trF_add, ← mul_add]
    calc (∑ c : F, walsh (2 * m) g c *
          (∑ ε : Fin (m + 2) → Bool, signZ (trF (2 * m) (c * linComb w ε))))
        = ∑ c : F, ∑ ε : Fin (m + 2) → Bool, ∑ x : F,
            signZ (g x) * signZ (trF (2 * m) (c * (x + linComb w ε))) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [walsh, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => hpoint c x ε
      _ = ∑ ε : Fin (m + 2) → Bool, ∑ c : F, ∑ x : F,
            signZ (g x) * signZ (trF (2 * m) (c * (x + linComb w ε))) := Finset.sum_comm
      _ = ∑ ε : Fin (m + 2) → Bool, ∑ x : F,
            signZ (g x) * (∑ c : F, signZ (trF (2 * m) (c * (x + linComb w ε)))) := by
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ ε : Fin (m + 2) → Bool, signZ (g (linComb w ε)) * (2 : ℤ) ^ (2 * m) := by
          refine Finset.sum_congr rfl fun ε _ => ?_
          simp_rw [sum_signZ_trF_mul (by omega : 1 ≤ m) hcard]
          rw [Finset.sum_eq_single (linComb w ε)]
          · rw [charTwo_add_self, ite_pos rfl]
          · intro x _ hne
            have hsum_ne : x + linComb w ε ≠ 0 := by
              intro h0
              apply hne
              calc x = x + (linComb w ε + linComb w ε) := by rw [charTwo_add_self, add_zero]
                _ = (x + linComb w ε) + linComb w ε := by ring
                _ = linComb w ε := by rw [h0, zero_add]
            rw [ite_neg hsum_ne, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      _ = (2 : ℤ) ^ (2 * m) * ∑ ε : Fin (m + 2) → Bool, signZ (g (linComb w ε)) := by
          rw [← Finset.sum_mul, mul_comm]
  have hpoisson : (2 : ℤ) ^ (m - 2) * (∑ ε : Fin (m + 2) → Bool, signZ (g (linComb w ε))) =
      ∑ c ∈ V_w, walsh (2 * m) g c := by
    have heq := hway2.symm.trans hway1
    have hpow_split : (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (m + 2) * (2 : ℤ) ^ (m - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_split, mul_assoc] at heq
    exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (m + 2) ≠ 0) heq
  -- Pigeonhole shows `V_w` contains a nonzero element `c₀ ≠ 0`, so `2 ∣ V_w.card`
  have heven_Vw : 2 ∣ V_w.card := by
    let evalTr : F → (Fin (m + 2) → Bool) := fun c s => decide (trF (2 * m) (c * w s) = 1)
    have hlt_card : Fintype.card (Fin (m + 2) → Bool) < Fintype.card F := by
      rw [hcard]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rcases Fintype.exists_ne_map_eq_of_card_lt evalTr hlt_card with ⟨c₁, c₂, hne, heval⟩
    let c₀ := c₁ + c₂
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      apply hne
      calc c₁ = c₁ + (c₂ + c₂) := by rw [charTwo_add_self, add_zero]
        _ = (c₁ + c₂) + c₂ := by ring
        _ = c₂ := by rw [show c₁ + c₂ = 0 from h0, zero_add]
    have hc₀_tr : ∀ s : Fin (m + 2), trF (2 * m) (c₀ * w s) = 0 := by
      intro s
      have hs := congrFun heval s
      dsimp only [evalTr] at hs
      rw [decide_eq_decide] at hs
      dsimp only [c₀]
      rw [add_mul, trF_add]
      rcases trF_two_mul_bool hcard (c₁ * w s) with h10 | h11 <;>
        rcases trF_two_mul_bool hcard (c₂ * w s) with h20 | h21
      · rw [h10, h20, add_zero]
      · exact False.elim (one_ne_zero (hs.2 h21 |>.symm.trans h10))
      · exact False.elim (one_ne_zero (hs.1 h11 |>.symm.trans h20))
      · rw [h11, h21, charTwo_add_self]
    refine two_dvd_card_of_fpf_invol V_w (fun c => c + c₀) ?_ ?_ ?_
    · intro c hc
      have hc' := (Finset.mem_filter.1 hc).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s => ?_⟩
      rw [add_mul, trF_add, hc' s, hc₀_tr s, add_zero]
    · intro c _
      rw [add_assoc, charTwo_add_self, add_zero]
    · intro c _ hfix
      exact hc₀_ne (add_left_cancel (hfix.trans (add_zero c).symm))
  -- Combine with `W_g(c) ≡ 2^m (mod 2^(m+1))`
  have hdvd_diff : (2 : ℤ) ^ (m + 1) ∣
      (∑ c ∈ V_w, walsh (2 * m) g c) - (V_w.card : ℤ) * (2 : ℤ) ^ m := by
    have hsum_sub : (∑ c ∈ V_w, walsh (2 * m) g c) - (V_w.card : ℤ) * (2 : ℤ) ^ m =
        ∑ c ∈ V_w, (walsh (2 * m) g c - (2 : ℤ) ^ m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_sub]
    refine Finset.dvd_sum fun c _ => ?_
    rcases hg_bent c with hpos | hneg
    · rw [hpos, sub_self]; exact dvd_zero _
    · rw [hneg]
      refine ⟨-1, ?_⟩
      rw [pow_succ]; ring
  rcases heven_Vw with ⟨qV, hqV⟩
  have hdvd_card_term : (2 : ℤ) ^ (m + 1) ∣ (V_w.card : ℤ) * (2 : ℤ) ^ m := by
    rw [hqV]
    push_cast
    refine ⟨(qV : ℤ), ?_⟩
    rw [pow_succ]; ring
  have hdvd_sum : (2 : ℤ) ^ (m + 1) ∣ ∑ c ∈ V_w, walsh (2 * m) g c := by
    have h := dvd_add hdvd_diff hdvd_card_term
    rwa [sub_add_cancel] at h
  rw [← hpoisson] at hdvd_sum
  have hexp : (2 : ℤ) ^ (m + 1) = (2 : ℤ) ^ (m - 2) * 8 := by
    have hm1 : m + 1 = (m - 2) + 3 := by omega
    rw [hm1, pow_add]; norm_num
  rw [hexp] at hdvd_sum
  exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (m - 2) ≠ 0)).1 hdvd_sum

/-- **Step B1 (`cube_sum_prod_two_pow_eq_zero`):**
In characteristic `2`, any product of strictly fewer than `k` Frobenius powers `(linComb w ε)^{2^{e(t)}}`
sums to `0` over the `k`-dimensional Boolean hypercube `Fin k → Bool`. -/
lemma cube_sum_prod_two_pow_eq_zero {F : Type*} [Field F] [CharP F 2] (e : ℕ → ℕ) :
    ∀ (k : ℕ) (w : Fin k → F) (T : Finset ℕ), T.card < k →
      (∑ ε : Fin k → Bool, ∏ t ∈ T, (linComb w ε) ^ (2 ^ e t)) = 0
  | 0, _, T, hlt => by omega
  | k + 1, w, T, hlt => by
    classical
    rw [sum_boolCube_snoc]
    let w' : Fin k → F := Fin.init w
    let y : F := w (Fin.last k)
    have hw_snoc : w = snocFn w' y := (Fin.snoc_init_self w).symm
    have hpair : ∀ ε' : Fin k → Bool,
        (∏ t ∈ T, (linComb w (snocFn ε' false)) ^ (2 ^ e t)) +
        (∏ t ∈ T, (linComb w (snocFn ε' true)) ^ (2 ^ e t)) =
        ∑ A ∈ T.powerset.erase T,
          (∏ t ∈ A, (linComb w' ε') ^ (2 ^ e t)) * (∏ t ∈ T \ A, y ^ (2 ^ e t)) := by
      intro ε'
      conv_lhs => rw [hw_snoc]
      rw [linComb_snoc, linComb_snoc]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hpow_sum : (∏ t ∈ T, (linComb w' ε' + y) ^ (2 ^ e t)) =
          ∑ A ∈ T.powerset,
            (∏ t ∈ A, (linComb w' ε') ^ (2 ^ e t)) * (∏ t ∈ T \ A, y ^ (2 ^ e t)) := by
        have hstep : (∏ t ∈ T, (linComb w' ε' + y) ^ (2 ^ e t)) =
            ∏ t ∈ T, ((linComb w' ε') ^ (2 ^ e t) + y ^ (2 ^ e t)) :=
          Finset.prod_congr rfl fun t _ => add_pow_two_pow (e t) _ _
        rw [hstep, Finset.prod_add]
      conv_lhs =>
        rw [hpow_sum, ← Finset.insert_erase (Finset.mem_powerset.2 (Finset.Subset.refl T)),
          Finset.sum_insert (Finset.notMem_erase T T.powerset)]
      simp only [sdiff_self, Finset.bot_eq_empty, Finset.prod_empty, mul_one,
        ← add_assoc, charTwo_add_self, zero_add]
    simp_rw [hpair]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun A hA => ?_
    rw [← Finset.sum_mul]
    have hA_mem := Finset.mem_erase.1 hA
    have hA_sub : A ⊆ T := Finset.mem_powerset.1 hA_mem.2
    have hA_ssub : A ⊂ T := ssubset_of_subset_of_ne hA_sub hA_mem.1
    have hA_lt : A.card < k := by
      have := Finset.card_lt_card hA_ssub
      omega
    rw [cube_sum_prod_two_pow_eq_zero e k w' A hA_lt, zero_mul]

/-- If a `{0, 1}`-valued function on `Fin (m + 2) → Bool` (`m ≥ 0`) sums to `0` in `F`, then
`4 ∣ ∑ ε, signZ (u ε)` in `ℤ`. -/
lemma four_dvd_sum_signZ_of_sum_eq_zero {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    {m : ℕ} {u : (Fin (m + 2) → Bool) → F}
    (hu_bool : ∀ ε, u ε = 0 ∨ u ε = 1)
    (hu_sum : (∑ ε : Fin (m + 2) → Bool, u ε) = 0) :
    (4 : ℤ) ∣ ∑ ε : Fin (m + 2) → Bool, signZ (u ε) := by
  let S₁ := (Finset.univ : Finset (Fin (m + 2) → Bool)).filter (fun ε => u ε = 1)
  have hcast : ((S₁.card : ℕ) : F) = 0 := by
    have hsum1 : (∑ ε : Fin (m + 2) → Bool, u ε) = ∑ _ε ∈ S₁, (1 : F) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε => u ε = 1)]
      have h0 : (∑ ε ∈ Finset.univ.filter (fun ε => ¬ u ε = 1), u ε) = 0 := by
        refine Finset.sum_eq_zero fun ε hε => ?_
        have hnot := (Finset.mem_filter.1 hε).2
        exact (hu_bool ε).resolve_right hnot
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun ε hε => (Finset.mem_filter.1 hε).2
    rw [← hu_sum, hsum1, Finset.sum_const, nsmul_one]
  have h2_dvd : 2 ∣ S₁.card := (CharP.cast_eq_zero_iff F 2 S₁.card).1 hcast
  have hsign_sum : (∑ ε : Fin (m + 2) → Bool, signZ (u ε)) =
      (2 : ℤ) ^ (m + 2) - 2 * (S₁.card : ℤ) := by
    have hpt : ∀ ε : Fin (m + 2) → Bool,
        signZ (u ε) = 1 - 2 * (if u ε = 1 then (1 : ℤ) else 0) := by
      intro ε
      rcases hu_bool ε with h0 | h1
      · rw [h0, signZ_zero, ite_neg zero_ne_one]; norm_num
      · rw [h1, signZ_one, ite_pos rfl]; norm_num
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_one, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, nsmul_one]
    push_cast
    rfl
  rw [hsign_sum]
  rcases h2_dvd with ⟨q₁, hq₁⟩
  have h4_pow : (4 : ℤ) ∣ (2 : ℤ) ^ (m + 2) := by
    refine ⟨(2 : ℤ) ^ m, ?_⟩
    rw [pow_add]; norm_num; ring
  have h4_sub : (4 : ℤ) ∣ 2 * (S₁.card : ℤ) := by
    rw [hq₁]; push_cast; exact ⟨(q₁ : ℤ), by ring⟩
  exact dvd_sub h4_pow h4_sub

/-- Mod-8 phase `(S / 4 : ℤ)` cast into `F` (`CharP F 2`). -/
def iotaF (F : Type*) [Field F] (S : ℤ) : F :=
  ((S / 4 : ℤ) : F)

lemma iotaF_eq_zero_of_eight_dvd {F : Type*} [Field F] [CharP F 2] {S : ℤ}
    (h8 : (8 : ℤ) ∣ S) : iotaF F S = 0 := by
  rcases h8 with ⟨q, rfl⟩
  unfold iotaF
  have hdiv : (8 * q) / 4 = 2 * q := by omega
  rw [hdiv]
  push_cast
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  rw [h2, zero_mul]

lemma iotaF_add_decomp {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    {m : ℕ} (hm : 1 ≤ m) {u v : (Fin (m + 2) → Bool) → F}
    (hu_bool : ∀ ε, u ε = 0 ∨ u ε = 1) (hv_bool : ∀ ε, v ε = 0 ∨ v ε = 1)
    (h4u : (4 : ℤ) ∣ ∑ ε : Fin (m + 2) → Bool, signZ (u ε))
    (h4v : (4 : ℤ) ∣ ∑ ε : Fin (m + 2) → Bool, signZ (v ε)) :
    iotaF F (∑ ε : Fin (m + 2) → Bool, signZ (u ε + v ε)) =
    iotaF F (∑ ε : Fin (m + 2) → Bool, signZ (u ε)) +
    iotaF F (∑ ε : Fin (m + 2) → Bool, signZ (v ε)) +
    ∑ ε : Fin (m + 2) → Bool, u ε * v ε := by
  rcases h4u with ⟨qu, hqu⟩
  rcases h4v with ⟨qv, hqv⟩
  let crossZ : ℤ := ∑ ε : Fin (m + 2) → Bool, if u ε * v ε = 0 then (0 : ℤ) else 1
  have hsum : (∑ ε : Fin (m + 2) → Bool, signZ (u ε + v ε)) =
      4 * (qu + qv - (2 : ℤ) ^ m + crossZ) := by
    have hpt : ∀ ε, signZ (u ε + v ε) =
        signZ (u ε) + signZ (v ε) - 1 + 4 * (if u ε * v ε = 0 then (0 : ℤ) else 1) :=
      fun ε => signZ_add_decomp (hu_bool ε) (hv_bool ε)
    simp_rw [hpt]
    have hsum4 : (∑ ε : Fin (m + 2) → Bool,
        (signZ (u ε) + signZ (v ε) - 1 + 4 * (if u ε * v ε = 0 then (0 : ℤ) else 1))) =
        (∑ ε, signZ (u ε)) + (∑ ε, signZ (v ε)) - (2 : ℤ) ^ (m + 2) + 4 * crossZ := by
      simp only [crossZ, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_one,
        ← Finset.mul_sum]
      push_cast
      rfl
    rw [hsum4, hqu, hqv]
    have hpow : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by rw [pow_add]; norm_num; ring
    rw [hpow]
    ring
  unfold iotaF
  rw [hsum, hqu, hqv]
  have hd1 : (4 * (qu + qv - (2 : ℤ) ^ m + crossZ)) / 4 = qu + qv - (2 : ℤ) ^ m + crossZ :=
    Int.mul_ediv_cancel_left _ (by decide)
  have hd2 : (4 * qu) / 4 = qu := Int.mul_ediv_cancel_left _ (by decide)
  have hd3 : (4 * qv) / 4 = qv := Int.mul_ediv_cancel_left _ (by decide)
  rw [hd1, hd2, hd3]
  have hpow0 : (((2 : ℤ) ^ m : ℤ) : F) = 0 := by
    push_cast
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    rw [h2, zero_pow (by omega)]
  have hcross_cast : (crossZ : F) = ∑ ε : Fin (m + 2) → Bool, u ε * v ε := by
    dsimp only [crossZ]
    push_cast
    refine Finset.sum_congr rfl fun ε _ => ?_
    rcases hu_bool ε with hu | hu <;> rcases hv_bool ε with hv | hv <;>
      simp [hu, hv]
  have hcast_lhs : (((qu + qv - (2 : ℤ) ^ m + crossZ : ℤ) : F)) =
      (qu : F) + (qv : F) - ((2 : F) ^ m) + (crossZ : F) := by push_cast; rfl
  rw [hcast_lhs, hcross_cast,
    show ((2 : F) ^ m) = 0 by rw [CharTwo.two_eq_zero, zero_pow (by omega)], sub_zero]

/-- **Step D (`exists_cube_sum_prod_two_pow_ne_zero`):**
For any subset `S ⊆ Finset.range N` (`|F| = 2^N`) with `S.card = k`, there exists a tuple
`v : Fin k → F` such that `∑_{ε : Fin k → Bool} ∏_{i ∈ S} (linComb v ε)^{2^i} ≠ 0`. -/
lemma sum_range_two_pow : ∀ n : ℕ, (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_pow n]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma exists_cube_sum_prod_two_pow_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {N : ℕ} (hcard : Fintype.card F = 2 ^ N) :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → S ⊆ Finset.range N →
      ∃ v : Fin k → F, (∑ ε : Fin k → Bool, ∏ i ∈ S, (linComb v ε) ^ (2 ^ i)) ≠ 0
  | 0, S, hcard_S, _ => by
    rw [Finset.card_eq_zero.1 hcard_S]
    refine ⟨Fin.elim0, ?_⟩
    simp
  | k + 1, S, hcard_S, hsub_S => by
    classical
    have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
    let imax := S.max' hS_ne
    have himax_mem : imax ∈ S := S.max'_mem hS_ne
    have himax_lt_N : imax < N := Finset.mem_range.1 (hsub_S himax_mem)
    let S' := S.erase imax
    have hS'_card : S'.card = k := by
      dsimp only [S']
      rw [Finset.card_erase_of_mem himax_mem, hcard_S]
      omega
    have hS'_sub_imax : S' ⊆ Finset.range imax := by
      intro j hj
      have hj_er := Finset.mem_erase.1 hj
      exact Finset.mem_range.2 (lt_of_le_of_ne (S.le_max' j hj_er.2) hj_er.1)
    have hS'_sub_N : S' ⊆ Finset.range N :=
      hS'_sub_imax.trans (Finset.range_mono (by omega))
    rcases exists_cube_sum_prod_two_pow_ne_zero hcard k S' hS'_card hS'_sub_N with ⟨v', hv'⟩
    let P : F[X] := ∑ ε' : Fin k → Bool,
      ((∏ i ∈ S, C ((linComb v' ε') ^ (2 ^ i))) +
       (∏ i ∈ S, (X ^ (2 ^ i) + C ((linComb v' ε') ^ (2 ^ i)))))
    have hP_eval : ∀ y : F,
        P.eval y = ∑ ε : Fin (k + 1) → Bool, ∏ i ∈ S, (linComb (snocFn v' y) ε) ^ (2 ^ i) := by
      intro y
      rw [sum_boolCube_snoc]
      dsimp only [P]
      rw [eval_finsetSum_eq]
      refine Finset.sum_congr rfl fun ε' _ => ?_
      rw [eval_add, eval_prod, eval_prod, linComb_snoc, linComb_snoc]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, eval_C, eval_add, eval_pow, eval_X]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [add_pow_two_pow, add_comm]
    -- Coefficient of `X ^ (2 ^ imax)` in `P` equals the inductive sum `≠ 0`
    have hP_coeff : P.coeff (2 ^ imax) =
        ∑ ε' : Fin k → Bool, ∏ j ∈ S', (linComb v' ε') ^ (2 ^ j) := by
      dsimp only [P]
      rw [coeff_finsetSum_eq]
      refine Finset.sum_congr rfl fun ε' _ => ?_
      rw [coeff_add]
      have hconst0 : (∏ i ∈ S, C ((linComb v' ε') ^ (2 ^ i))).coeff (2 ^ imax) = 0 := by
        rw [← map_prod, coeff_C, ite_neg (by positivity : 2 ^ imax ≠ 0)]
      rw [hconst0, zero_add, Finset.prod_add, coeff_finsetSum_eq]
      rw [Finset.sum_eq_single ({imax} : Finset ℕ)]
      · have hsdiff : S \ ({imax} : Finset ℕ) = S' := Finset.sdiff_singleton_eq_erase imax S
        rw [Finset.prod_singleton, hsdiff, ← map_prod, mul_comm, coeff_C_mul, coeff_X_pow,
          ite_pos rfl, mul_one]
      · intro A hA hne_A
        have hA_sub : A ⊆ S := Finset.mem_powerset.1 hA
        have hprod_X : ∀ B : Finset ℕ, (∏ i ∈ B, (X : F[X]) ^ (2 ^ i)) = X ^ (∑ i ∈ B, 2 ^ i) := by
          intro B
          induction B using Finset.induction with
          | empty => simp
          | @insert a B ha ihB =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ihB]
        rw [hprod_X A, ← map_prod, mul_comm, coeff_C_mul, coeff_X_pow, ite_neg]
        · rw [mul_zero]
        · intro hsum_eq
          by_cases him_in : imax ∈ A
          · have hne_er : (A.erase imax).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              apply hne_A
              ext x
              simp only [Finset.mem_singleton]
              constructor
              · intro hx
                by_contra hx_ne
                have : x ∈ A.erase imax := Finset.mem_erase.2 ⟨hx_ne, hx⟩
                rw [hempty] at this
                exact Finset.notMem_empty x this
              · rintro rfl; exact him_in
            rcases hne_er with ⟨t, ht⟩
            have hge1 : 1 ≤ ∑ i ∈ A.erase imax, 2 ^ i := by
              calc 1 ≤ 2 ^ t := Nat.one_le_two_pow
                _ ≤ ∑ i ∈ A.erase imax, 2 ^ i :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
            have hsplit := (Finset.add_sum_erase A (fun i => 2 ^ i) him_in).symm
            omega
          · have hA_sub_imax : A ⊆ Finset.range imax := by
              intro j hj
              exact hS'_sub_imax (Finset.mem_erase.2 ⟨fun h => him_in (h ▸ hj), hA_sub hj⟩)
            have hle : (∑ i ∈ A, 2 ^ i) ≤ ∑ i ∈ Finset.range imax, 2 ^ i :=
              Finset.sum_le_sum_of_subset hA_sub_imax
            rw [sum_range_two_pow] at hle
            have hpos_imax : 1 ≤ 2 ^ imax := Nat.one_le_two_pow
            omega
      · intro hnot
        exact False.elim (hnot (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 himax_mem)))
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hP_coeff
      exact hv' hP_coeff.symm
    have hP_deg : P.natDegree ≤ 2 ^ N - 1 := by
      refine natDegree_sum_le_of_forall_le Finset.univ _ fun ε' _ => ?_
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [← map_prod, natDegree_C]; exact Nat.zero_le _
      · refine le_trans (natDegree_prod_le S _) ?_
        calc (∑ i ∈ S, (X ^ (2 ^ i) + C ((linComb v' ε') ^ (2 ^ i))).natDegree)
            ≤ ∑ i ∈ S, 2 ^ i := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine le_trans (natDegree_add_le _ _) ?_
              simp
          _ ≤ ∑ i ∈ Finset.range N, 2 ^ i := Finset.sum_le_sum_of_subset hsub_S
          _ = 2 ^ N - 1 := sum_range_two_pow N
    by_contra hall
    simp only [not_exists, not_not] at hall
    have hall0 : ∀ y : F, P.eval y = 0 := fun y => by rw [hP_eval]; exact hall (snocFn v' y)
    have hsub : (Finset.univ : Finset F).val ⊆ P.roots := fun y _ => (mem_roots hP_ne).2 (hall0 y)
    have hcard_le : Fintype.card F ≤ P.natDegree :=
      Polynomial.card_le_degree_of_subset_roots hsub
    have hpos_N : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have : 2 ^ N ≤ 2 ^ N - 1 := by
      calc 2 ^ N = Fintype.card F := hcard.symm
        _ ≤ P.natDegree := hcard_le
        _ ≤ 2 ^ N - 1 := hP_deg
    omega

/-! ## Section 5: Binary Exponent Identities & Disproof of Hyper-Bentness for All Even `m ≥ 4` -/

lemma three_dvd_four_pow_sub_one (n : ℕ) : 3 ∣ 4 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    have heq : 4 ^ (n + 1) - 1 = 3 * 4 ^ n + (4 ^ n - 1) := by rw [pow_succ]; omega
    rw [heq]
    exact dvd_add (dvd_mul_right 3 _) ih

lemma three_dvd_two_pow_even_sub_one {m : ℕ} (hm_even : Even m) : 3 ∣ 2 ^ m - 1 := by
  rcases hm_even with ⟨r, rfl⟩
  have h4 : 2 ^ (r + r) = 4 ^ r := by
    have : r + r = 2 * r := by omega
    rw [this, pow_mul]; rfl
  rw [h4]
  exact three_dvd_four_pow_sub_one r

lemma sum_Ico_two_pow : ∀ n : ℕ, 2 ≤ n → (∑ i ∈ Finset.Ico 2 n, 2 ^ i) = 2 ^ n - 4
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp
  | n + 3, _ => by
    rw [Finset.sum_Ico_succ_top (by omega), sum_Ico_two_pow (n + 2) (by omega)]
    have h4 : 4 ≤ 2 ^ (n + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by
      rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; ring
    omega

lemma sum_even_two_pow : ∀ n : ℕ, 3 * (∑ s ∈ Finset.range n, 2 ^ (2 * s)) = 2 ^ (2 * n) - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_even_two_pow n]
    have h1 : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
    have hpow : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
      have : 2 * (n + 1) = 2 + 2 * n := by omega
      rw [this, pow_add]; rfl
    rw [hpow]
    omega

lemma sum_Ico_even_two_pow {r : ℕ} (hr : 2 ≤ r) :
    (∑ s ∈ Finset.Ico 2 r, 2 ^ (2 * s)) = (2 ^ (2 * r) - 1) / 3 - 5 := by
  have hsplit : Finset.range r = Finset.range 2 ∪ Finset.Ico 2 r := by
    ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 r) := by
    refine Finset.disjoint_left.2 fun s hs1 hs2 => ?_
    have := Finset.mem_range.1 hs1
    have := (Finset.mem_Ico.1 hs2).1
    omega
  have htot := sum_even_two_pow r
  rw [hsplit, Finset.sum_union hdisj] at htot
  have hbase : (∑ s ∈ Finset.range 2, 2 ^ (2 * s)) = 5 := by decide
  rw [hbase] at htot
  omega

/-- The witness exponent `k_m = 2^(2m) - 2^m + 1` is coprime to `2^(2m) - 1` for all even `m ≥ 2`. -/
lemma coprime_witnessExp {m : ℕ} (hm_ge2 : 2 ≤ m) (hm_even : Even m) :
    Nat.Coprime (2 ^ (2 * m) - 2 ^ m + 1) (2 ^ (2 * m) - 1) := by
  let km := 2 ^ (2 * m) - 2 ^ m + 1
  have h2m_ge4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge2
  have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  refine Nat.coprime_of_dvd' fun p hp hdvd_km hdvd_tot => ?_
  change p ∣ km at hdvd_km
  have hfac : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    rw [hsq]; zify [show 1 ≤ 2 ^ m by omega, show 1 ≤ 2 ^ m * 2 ^ m by nlinarith]; ring
  rw [hfac] at hdvd_tot
  rcases hp.dvd_mul.1 hdvd_tot with hdvd_sub | hdvd_add
  · have hkm_mod1 : km = (2 ^ m - 1) * 2 ^ m + 1 := by
      dsimp only [km]; rw [hsq]
      zify [show 1 ≤ 2 ^ m by omega, show 2 ^ m ≤ 2 ^ m * 2 ^ m by nlinarith]; ring
    rw [hkm_mod1] at hdvd_km
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hdvd_sub _)).1 hdvd_km
  · have hkm_mod3 : km = (2 ^ m - 2) * (2 ^ m + 1) + 3 := by
      dsimp only [km]; rw [hsq]
      zify [show 2 ≤ 2 ^ m by omega, show 2 ^ m ≤ 2 ^ m * 2 ^ m by nlinarith]; ring
    rw [hkm_mod3] at hdvd_km
    have hp_dvd_3 : p ∣ 3 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_add _)).1 hdvd_km
    have hp_eq_3 : p = 3 :=
      (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hp_dvd_3 |>.resolve_left hp.ne_one
    subst hp_eq_3
    have h3_sub := three_dvd_two_pow_even_sub_one hm_even
    have h2 : (2 ^ m + 1) = (2 ^ m - 1) + 2 := by omega
    rw [h2] at hdvd_add
    have h3_2 : 3 ∣ 2 := (Nat.dvd_add_right h3_sub).1 hdvd_add
    omega

/-- **Main Disproof Theorem for Even `m ≥ 4` (`mesnagerFn_not_hyperBent_of_even_ge_four`):**
For every even integer `m ≥ 4`, every finite field `F` of cardinality `2^(2m)`, every `a ∈ F^*`,
and every `b ∈ F_4^*`, `mesnagerFn m a b` is **NOT** hyper-bent: specifically, `k_m = 2^(2m) - 2^m + 1`
satisfies `gcd(k_m, 2^(2m) - 1) = 1` and `powerComp (mesnagerFn m a b) k_m` is not bent. -/
theorem mesnagerFn_not_hyperBent_of_even_ge_four
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm_ge4 : 4 ≤ m) (hm_even : Even m)
    (hcard : Fintype.card F = 2 ^ (2 * m))
    {a b : F} (ha : a ≠ 0) (hb : IsInF4Star b) :
    (∃ km : ℕ, Nat.Coprime km (2 ^ (2 * m) - 1) ∧ ¬ IsBent m (powerComp (mesnagerFn m a b) km)) ∧
    ¬ IsHyperBent m (mesnagerFn m a b) := by
  have : CharP F 2 := charP_two_of_card_pow_two F (by omega) hcard
  let km := 2 ^ (2 * m) - 2 ^ m + 1
  have hcop : Nat.Coprime km (2 ^ (2 * m) - 1) := coprime_witnessExp (by omega) hm_even
  suffices hnot_bent : ¬ IsBent m (powerComp (mesnagerFn m a b) km) by
    exact ⟨⟨km, hcop, hnot_bent⟩, fun hhb => hnot_bent (hhb km hcop)⟩
  intro hbent
  -- Arithmetic setup for `m = 2 * r`, `r ≥ 2`
  rcases hm_even with ⟨r, hr_eq⟩
  have hr : 2 ≤ r := by omega
  have hm_2r : m = 2 * r := by omega
  have h2m_ge16 : 16 ≤ 2 ^ m := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge4
  have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
  have hfac_tot : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    rw [hsq]; zify [show 1 ≤ 2 ^ m by omega, show 1 ≤ 2 ^ m * 2 ^ m by nlinarith]; ring
  have h3_m : 3 ∣ 2 ^ m - 1 := three_dvd_two_pow_even_sub_one ⟨r, hr_eq⟩
  have h3_2m : 3 ∣ 2 ^ (2 * m) - 1 := by
    rw [hfac_tot]; exact dvd_mul_of_dvd_left h3_m _
  let q3 := (2 ^ (2 * m) - 1) / 3
  have hq3_mul : 3 * q3 = 2 ^ (2 * m) - 1 := Nat.mul_div_cancel' h3_2m
  have hq3_fac : q3 = ((2 ^ m - 1) / 3) * (2 ^ m + 1) := by
    have hm3 : 3 * ((2 ^ m - 1) / 3) = 2 ^ m - 1 := Nat.mul_div_cancel' h3_m
    refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) ?_
    calc 3 * q3 = 2 ^ (2 * m) - 1 := hq3_mul
      _ = (2 ^ m - 1) * (2 ^ m + 1) := hfac_tot
      _ = (3 * ((2 ^ m - 1) / 3)) * (2 ^ m + 1) := by rw [hm3]
      _ = 3 * (((2 ^ m - 1) / 3) * (2 ^ m + 1)) := by ring
  -- Pure `ℕ` arithmetic setup for `Dm`, `Em`, binary supports `SD`, `SE`, and exponent divisibility
  have h2m_pos : 0 < 2 * m := by omega
  have hkm_pos : km ≠ 0 := by dsimp only [km]; omega
  have h1_pos : 2 ^ m - 1 ≠ 0 := by omega
  have h2_pos : 3 * (2 ^ m - 1) ≠ 0 := by omega
  have h3_pos : (2 ^ (2 * m) - 1) / 3 ≠ 0 := by
    have : 15 ≤ 2 ^ (2 * m) - 1 := by
      rw [hfac_tot]
      exact le_trans (by decide : 15 ≤ 15 * 17) (Nat.mul_le_mul (by omega) (by omega))
    omega
  let Dm := q3 - 3 * (2 ^ m - 1)
  have hDm_pos_le : 3 * (2 ^ m - 1) < q3 := by
    have : 9 * (2 ^ m - 1) < 2 ^ (2 * m) - 1 := by
      rw [hfac_tot]
      calc 9 * (2 ^ m - 1) = (2 ^ m - 1) * 9 := by ring
        _ < (2 ^ m - 1) * (2 ^ m + 1) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  let Em := (2 ^ (2 * m) - 1) - Dm
  have hDm_add_Em : Dm + Em = 2 ^ (2 * m) - 1 := by
    dsimp only [Em, Dm]; omega
  have hEm_pos : Em ≠ 0 := by
    dsimp only [Em, Dm, q3]; omega
  let SD_lo : Finset ℕ := insert 3 ((Finset.Ico 2 r).image (fun s => 2 * s))
  let SD_hi : Finset ℕ := insert (m + 1) ((Finset.Ico 2 r).image (fun s => m + 2 * s))
  let SD : Finset ℕ := SD_lo ∪ SD_hi
  have h3_notin_lo : 3 ∉ (Finset.Ico 2 r).image (fun s => 2 * s) := by
    intro hmem; rcases Finset.mem_image.1 hmem with ⟨s, _, hs⟩; omega
  have hm1_notin_hi : m + 1 ∉ (Finset.Ico 2 r).image (fun s => m + 2 * s) := by
    intro hmem; rcases Finset.mem_image.1 hmem with ⟨s, _, hs⟩; omega
  have hdisj_SD : Disjoint SD_lo SD_hi := by
    refine Finset.disjoint_left.2 fun i hi_lo hi_hi => ?_
    have hlt_m : i < m := by
      rcases Finset.mem_insert.1 hi_lo with rfl | hmem
      · omega
      · rcases Finset.mem_image.1 hmem with ⟨s, hs, rfl⟩
        have := (Finset.mem_Ico.1 hs).2; omega
    have hge_m : m ≤ i := by
      rcases Finset.mem_insert.1 hi_hi with rfl | hmem
      · omega
      · rcases Finset.mem_image.1 hmem with ⟨s, _, rfl⟩; omega
    omega
  have hSD_sub : SD ⊆ Finset.range (2 * m) := by
    intro i hi
    refine Finset.mem_range.2 ?_
    rcases Finset.mem_union.1 hi with hi_lo | hi_hi
    · rcases Finset.mem_insert.1 hi_lo with rfl | hmem
      · omega
      · rcases Finset.mem_image.1 hmem with ⟨s, hs, rfl⟩
        have := (Finset.mem_Ico.1 hs).2; omega
    · rcases Finset.mem_insert.1 hi_hi with rfl | hmem
      · omega
      · rcases Finset.mem_image.1 hmem with ⟨s, hs, rfl⟩
        have := (Finset.mem_Ico.1 hs).2; omega
  have hmul2_inj : Function.Injective (fun s : ℕ => 2 * s) :=
    fun x y (h : 2 * x = 2 * y) => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hadd_mul2_inj : Function.Injective (fun s : ℕ => m + 2 * s) :=
    fun x y (h : m + 2 * x = m + 2 * y) =>
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel h)
  have hSD_card : SD.card = m - 2 := by
    dsimp only [SD, SD_lo, SD_hi]
    rw [Finset.card_union_of_disjoint hdisj_SD,
      Finset.card_insert_of_notMem h3_notin_lo,
      Finset.card_insert_of_notMem hm1_notin_hi,
      Finset.card_image_of_injective _ hmul2_inj,
      Finset.card_image_of_injective _ hadd_mul2_inj,
      Nat.card_Ico]
    omega
  have hSD_sum : (∑ i ∈ SD, 2 ^ i) = Dm := by
    dsimp only [SD, SD_lo, SD_hi]
    rw [Finset.sum_union hdisj_SD,
      Finset.sum_insert h3_notin_lo,
      Finset.sum_insert hm1_notin_hi,
      Finset.sum_image (fun x _ y _ h => hmul2_inj h),
      Finset.sum_image (fun x _ y _ h => hadd_mul2_inj h)]
    have hhi_factor : (∑ x ∈ Finset.Ico 2 r, 2 ^ (m + 2 * x)) =
        2 ^ m * ∑ x ∈ Finset.Ico 2 r, 2 ^ (2 * x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => pow_add 2 m (2 * x)
    rw [hhi_factor, sum_Ico_even_two_pow hr]
    have h2r_eq : 2 ^ (2 * r) = 2 ^ m := by rw [hm_2r]
    rw [h2r_eq, pow_succ]
    have hm3 : 3 * ((2 ^ m - 1) / 3) = 2 ^ m - 1 := Nat.mul_div_cancel' h3_m
    have hge5 : 5 ≤ (2 ^ m - 1) / 3 := by omega
    dsimp only [Dm]
    rw [hq3_fac]
    zify [hge5, show 1 ≤ 2 ^ m by omega, show 3 * (2 ^ m - 1) ≤ ((2 ^ m - 1) / 3) * (2 ^ m + 1) by
      rw [← hq3_fac]; exact le_of_lt hDm_pos_le]
    ring
  let SE : Finset ℕ := Finset.range (2 * m) \ SD
  have hSE_sub : SE ⊆ Finset.range (2 * m) := Finset.sdiff_subset
  have hSE_card : SE.card = m + 2 := by
    dsimp only [SE]
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hSD_sub, Finset.card_range, hSD_card]
    omega
  have hSE_sum : (∑ i ∈ SE, 2 ^ i) = Em := by
    have htot := Finset.sum_sdiff hSD_sub (f := fun i => 2 ^ i)
    rw [sum_range_two_pow, hSD_sum] at htot
    exact Nat.eq_sub_of_add_eq htot
  have hnot_dvd_m_sub : ¬ (2 ^ m - 1 ∣ Dm) := by
    rintro ⟨q, hq⟩
    have h3Dm : 3 * Dm = (2 ^ m - 8) * (2 ^ m - 1) := by
      dsimp only [Dm]
      have h9 : 3 * (q3 - 3 * (2 ^ m - 1)) = 3 * q3 - 9 * (2 ^ m - 1) := by omega
      rw [h9, hq3_mul, hfac_tot]
      refine Nat.sub_eq_of_eq_add ?_
      rw [mul_comm (2 ^ m - 1) (2 ^ m + 1), ← add_mul]
      congr 1
      omega
    rw [hq] at h3Dm
    have hmul_eq : (3 * q) * (2 ^ m - 1) = (2 ^ m - 8) * (2 ^ m - 1) :=
      (by ring : (3 * q) * (2 ^ m - 1) = 3 * ((2 ^ m - 1) * q)).trans h3Dm
    have hcanc := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 ^ m - 1) hmul_eq
    have : 2 ^ m - 1 = (2 ^ m - 8) + 7 := by omega
    rw [← hcanc] at this
    rcases h3_m with ⟨k3, hk3⟩
    omega
  have hnot_dvd_m_add : ¬ (2 ^ m + 1 ∣ Dm) := by
    intro hdvd
    have hmod6 : Dm + 3 * (2 ^ m + 1) = (((2 ^ m - 1) / 3) * (2 ^ m + 1)) + 6 := by
      dsimp only [Dm]; rw [hq3_fac]; omega
    have hdvd_lhs : 2 ^ m + 1 ∣ Dm + 3 * (2 ^ m + 1) := dvd_add hdvd (dvd_mul_left _ _)
    rw [hmod6] at hdvd_lhs
    have hdvd6 : 2 ^ m + 1 ∣ 6 := (Nat.dvd_add_right (dvd_mul_left _ _)).1 hdvd_lhs
    have hle := Nat.le_of_dvd (by decide) hdvd6
    omega
  have hexp_unique : ∀ j ℓ : ℕ, j < 2 * m → (ℓ = 1 ∨ ℓ = 2) →
      (2 ^ (2 * m) - 1 ∣ Dm + 2 ^ j * (3 * (2 ^ m - 1)) + ℓ * q3 ↔ j = 0 ∧ ℓ = 2) := by
    intro j ℓ hj hℓ
    constructor
    · intro hdvd
      have hdvd_sub : 2 ^ m - 1 ∣ Dm + 2 ^ j * (3 * (2 ^ m - 1)) + ℓ * q3 := by
        rw [hfac_tot] at hdvd
        exact dvd_trans (dvd_mul_right _ _) hdvd
      have hdvd_mid : 2 ^ m - 1 ∣ 2 ^ j * (3 * (2 ^ m - 1)) :=
        dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      have hdvd_rem : 2 ^ m - 1 ∣ Dm + ℓ * q3 := by
        have : Dm + 2 ^ j * (3 * (2 ^ m - 1)) + ℓ * q3 =
            (Dm + ℓ * q3) + 2 ^ j * (3 * (2 ^ m - 1)) := by ring
        rw [this] at hdvd_sub
        exact (Nat.dvd_add_left hdvd_mid).1 hdvd_sub
      have hℓ2 : ℓ = 2 := by
        rcases hℓ with rfl | rfl
        · rcases hdvd_rem with ⟨q1, hq1⟩
          have h3_eq : 3 * (Dm + 1 * q3) = (2 * 2 ^ m - 7) * (2 ^ m - 1) := by
            dsimp only [Dm]
            have h1 : 3 * (q3 - 3 * (2 ^ m - 1) + 1 * q3) =
                2 * (3 * q3) - 9 * (2 ^ m - 1) := by omega
            rw [h1, hq3_mul, hfac_tot]
            refine Nat.sub_eq_of_eq_add ?_
            exact (calc (2 * 2 ^ m - 7) * (2 ^ m - 1) + 9 * (2 ^ m - 1)
                = ((2 * 2 ^ m - 7) + 9) * (2 ^ m - 1) := (add_mul _ _ _).symm
              _ = (2 * (2 ^ m + 1)) * (2 ^ m - 1) := by congr 1; omega
              _ = 2 * ((2 ^ m - 1) * (2 ^ m + 1)) := by ring).symm
          rw [hq1] at h3_eq
          have hmul_eq : (3 * q1) * (2 ^ m - 1) = (2 * 2 ^ m - 7) * (2 ^ m - 1) :=
            (by ring : (3 * q1) * (2 ^ m - 1) = 3 * ((2 ^ m - 1) * q1)).trans h3_eq
          have hcanc := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 ^ m - 1) hmul_eq
          rcases h3_m with ⟨k3, hk3⟩
          omega
        · rfl
      subst hℓ2
      refine ⟨?_, rfl⟩
      by_contra hj_ne0
      have hj_pos : 1 ≤ j := by omega
      have h2j_pos : 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj_pos
      have hsum_j : Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 2 * q3 =
          (2 ^ (2 * m) - 1) + 3 * (2 ^ j - 1) * (2 ^ m - 1) := by
        have hDm_add : Dm + 3 * (2 ^ m - 1) = q3 := Nat.sub_add_cancel hDm_pos_le.le
        have htot3 : q3 + 2 * q3 = 2 ^ (2 * m) - 1 := by omega
        have hpow_j : (2 ^ j - 1) + 1 = 2 ^ j := Nat.sub_add_cancel (by omega)
        calc Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 2 * q3
            = Dm + ((2 ^ j - 1) + 1) * (3 * (2 ^ m - 1)) + 2 * q3 := by rw [hpow_j]
          _ = (Dm + 3 * (2 ^ m - 1)) + 2 * q3 + 3 * (2 ^ j - 1) * (2 ^ m - 1) := by ring
          _ = (2 ^ (2 * m) - 1) + 3 * (2 ^ j - 1) * (2 ^ m - 1) := by rw [hDm_add, htot3]
      rw [hsum_j] at hdvd
      have hdvd_add_m : 2 ^ m + 1 ∣ 3 * (2 ^ j - 1) * (2 ^ m - 1) := by
        have hdvd_tot_m : 2 ^ m + 1 ∣ 2 ^ (2 * m) - 1 := by
          rw [hfac_tot]; exact dvd_mul_left _ _
        have hdvd' : 2 ^ m + 1 ∣ (2 ^ (2 * m) - 1) + 3 * (2 ^ j - 1) * (2 ^ m - 1) :=
          dvd_trans hdvd_tot_m hdvd
        exact (Nat.dvd_add_right hdvd_tot_m).1 hdvd'
      have hdvd_6 : 2 ^ m + 1 ∣ 6 * (2 ^ j - 1) := by
        have hrel : 3 * (2 ^ j - 1) * (2 ^ m - 1) + 6 * (2 ^ j - 1) =
            3 * (2 ^ j - 1) * (2 ^ m + 1) := by
          have hm1 : (2 ^ m - 1) + 2 = 2 ^ m + 1 := by omega
          calc 3 * (2 ^ j - 1) * (2 ^ m - 1) + 6 * (2 ^ j - 1)
              = 3 * (2 ^ j - 1) * ((2 ^ m - 1) + 2) := by ring
            _ = 3 * (2 ^ j - 1) * (2 ^ m + 1) := by rw [hm1]
        have hdvd_rhs : 2 ^ m + 1 ∣ 3 * (2 ^ j - 1) * (2 ^ m + 1) := dvd_mul_left _ _
        rw [← hrel] at hdvd_rhs
        exact (Nat.dvd_add_right hdvd_add_m).1 hdvd_rhs
      have hcop6 : Nat.Coprime (2 ^ m + 1) 6 := by
        refine Nat.coprime_of_dvd' fun p hp hp1 hp6 => ?_
        have hle6 := Nat.le_of_dvd (by decide) hp6
        have hp_ge2 := hp.two_le
        interval_cases p
        · have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
          have := (Nat.dvd_add_right this).1 hp1
          omega
        · rcases h3_m with ⟨k3, hk3⟩
          rcases hp1 with ⟨k3', hk3'⟩
          omega
        · exfalso; exact absurd hp (by decide)
        · omega
        · exfalso; exact absurd hp (by decide)
      have hdvd_2j : 2 ^ m + 1 ∣ 2 ^ j - 1 := hcop6.dvd_of_dvd_mul_left hdvd_6
      by_cases hj_le_m : j ≤ m
      · have hle_m : 2 ^ j - 1 ≤ 2 ^ m - 1 := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj_le_m
          omega
        have := Nat.le_of_dvd (by omega : 0 < 2 ^ j - 1) hdvd_2j
        omega
      · let t := j - m
        have ht_pos : 1 ≤ t := by omega
        have ht_lt : t < m := by omega
        have hj_eq : j = m + t := by omega
        have hrel_t : (2 ^ j - 1) + (2 ^ t + 1) = 2 ^ t * (2 ^ m + 1) := by
          rw [hj_eq, pow_add]
          have hpos_mt : 0 < 2 ^ m * 2 ^ t := by positivity
          calc (2 ^ m * 2 ^ t - 1) + (2 ^ t + 1)
              = (2 ^ m * 2 ^ t - 1 + 1) + 2 ^ t := by ring
            _ = 2 ^ m * 2 ^ t + 2 ^ t := by rw [Nat.sub_add_cancel hpos_mt]
            _ = 2 ^ t * (2 ^ m + 1) := by ring
        have hdvd_2t : 2 ^ m + 1 ∣ 2 ^ t + 1 := by
          have hdvd_rhs : 2 ^ m + 1 ∣ 2 ^ t * (2 ^ m + 1) := dvd_mul_left _ _
          rw [← hrel_t] at hdvd_rhs
          exact (Nat.dvd_add_right hdvd_2j).1 hdvd_rhs
        have h2t_lt : 2 ^ t < 2 ^ m := Nat.pow_lt_pow_right (by decide) ht_lt
        have hle_2t := Nat.le_of_dvd (Nat.succ_pos _) hdvd_2t
        omega
    · rintro ⟨rfl, rfl⟩
      dsimp only [Dm]
      have : (q3 - 3 * (2 ^ m - 1)) + 2 ^ 0 * (3 * (2 ^ m - 1)) + 2 * q3 =
          2 ^ (2 * m) - 1 := by omega
      rw [this]
  have h1_le_m : 1 ≤ m := by omega
  have hpos_2m_sub1 : 0 < 2 ^ m - 1 := by omega
  have hpos_2m_add1 : 0 < 2 ^ m + 1 := by omega
  have hSA_card : (insert 0 (insert (m + 1) (Finset.Ico 2 m))).card < m + 2 := by
    have h0_notin : 0 ∉ insert (m + 1) (Finset.Ico 2 m) := by simp
    have hm1_notin : m + 1 ∉ Finset.Ico 2 m := by simp
    rw [Finset.card_insert_of_notMem h0_notin, Finset.card_insert_of_notMem hm1_notin, Nat.card_Ico]
    omega
  have hSA_sum : (∑ i ∈ (insert 0 (insert (m + 1) (Finset.Ico 2 m)) : Finset ℕ), 2 ^ i) =
      3 * (2 ^ m - 1) := by
    have h0_notin : 0 ∉ insert (m + 1) (Finset.Ico 2 m) := by simp
    have hm1_notin : m + 1 ∉ Finset.Ico 2 m := by simp
    rw [Finset.sum_insert h0_notin, Finset.sum_insert hm1_notin,
      sum_Ico_two_pow m (by omega), pow_zero, pow_succ]
    omega
  have hSB_card : ((Finset.range m).image (fun t => 2 * t)).card < m + 2 := by
    rw [Finset.card_image_of_injective _ hmul2_inj, Finset.card_range]
    omega
  have hSB_sum : (∑ i ∈ (Finset.range m).image (fun t => 2 * t), 2 ^ i) = q3 := by
    dsimp only [q3]
    rw [Finset.sum_image (fun x _ y _ h => hmul2_inj h)]
    have h := sum_even_two_pow m
    omega
  have hkm_eq_prod : km = (2 ^ m - 1) * 2 ^ m + 1 := by
    dsimp only [km]
    have h1 : (2 ^ m - 1) * 2 ^ m + 2 ^ m = 2 ^ (2 * m) := by
      calc (2 ^ m - 1) * 2 ^ m + 2 ^ m
          = ((2 ^ m - 1) + 1) * 2 ^ m := by ring
        _ = 2 ^ m * 2 ^ m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ m)]
        _ = 2 ^ (2 * m) := hsq.symm
    omega
  have hexp1 : km * (2 ^ m - 1) = (2 ^ (2 * m) - 1) * (2 ^ m - 2) + 3 * (2 ^ m - 1) := by
    rw [hkm_eq_prod, hfac_tot]
    have hsub2 : (2 ^ m - 2) + 2 = 2 ^ m := by omega
    have hsub21 : (2 ^ m - 2) + 1 = 2 ^ m - 1 := by omega
    have hsub23 : (2 ^ m - 2) + 3 = 2 ^ m + 1 := by omega
    calc ((2 ^ m - 1) * 2 ^ m + 1) * (2 ^ m - 1)
        = (((2 ^ m - 2) + 1) * ((2 ^ m - 2) + 2) + 1) * ((2 ^ m - 2) + 1) := by rw [hsub2, hsub21]
      _ = ((2 ^ m - 2) + 1) * ((2 ^ m - 2) + 3) * (2 ^ m - 2) + 3 * ((2 ^ m - 2) + 1) := by ring
      _ = (2 ^ m - 1) * (2 ^ m + 1) * (2 ^ m - 2) + 3 * (2 ^ m - 1) := by rw [hsub21, hsub23]
  have hexp2 : km * q3 = (2 ^ (2 * m) - 1) * (((2 ^ m - 1) / 3) * 2 ^ m) + q3 := by
    have hm3 : 3 * ((2 ^ m - 1) / 3) = 2 ^ m - 1 := Nat.mul_div_cancel' h3_m
    rw [hkm_eq_prod, add_mul, one_mul]
    congr 1
    calc (2 ^ m - 1) * 2 ^ m * q3
        = (3 * ((2 ^ m - 1) / 3)) * 2 ^ m * q3 := by conv_lhs => rw [← hm3]
      _ = (3 * q3) * (((2 ^ m - 1) / 3) * 2 ^ m) := by ring
      _ = (2 ^ (2 * m) - 1) * (((2 ^ m - 1) / 3) * 2 ^ m) := by rw [hq3_mul]
  -- Simplify `g(x) = f_{a,b}(x^{km})` into `A(x) + B(x)`
  let A : F → F := fun x => trF (2 * m) (a * x ^ (3 * (2 ^ m - 1)))
  let B : F → F := fun x => trF 2 (b * x ^ q3)
  let g : F → F := powerComp (mesnagerFn m a b) km
  have hg_eq : ∀ x : F, g x = A x + B x := by
    intro x
    dsimp only [g, powerComp, mesnagerFn, A, B, q3]
    by_cases hx : x = 0
    · subst hx
      simp [zero_pow hkm_pos, zero_pow h1_pos, zero_pow h2_pos, zero_pow h3_pos]
    · have hx1 : x ^ (2 ^ (2 * m) - 1) = 1 := pow_two_mul_sub_one_eq_one hcard hx
      congr 2
      · rw [← pow_mul, hexp1, pow_add, pow_mul, hx1, one_pow, one_mul]
      · change b * (x ^ km) ^ q3 = b * x ^ q3
        rw [← pow_mul, hexp2, pow_add, pow_mul, hx1, one_pow, one_mul]
  have hA_bool : ∀ x : F, A x = 0 ∨ A x = 1 := fun x => trF_two_mul_bool hcard _
  have hB_bool : ∀ x : F, B x = 0 ∨ B x = 1 := fun x => trF_two_f4_bool h1_le_m hcard hb x
  have hg_bool : ∀ x : F, g x = 0 ∨ g x = 1 := by
    intro x
    rw [hg_eq]
    rcases hA_bool x with h0 | h1 <;> rcases hB_bool x with k0 | k1
    · rw [h0, k0, add_zero]; exact Or.inl rfl
    · rw [h0, k1, zero_add]; exact Or.inr rfl
    · rw [h1, k0, add_zero]; exact Or.inr rfl
    · rw [h1, k1, charTwo_add_self]; exact Or.inl rfl
  -- Step B: On EVERY `(m+2)`-tuple `w`, `∑ ε, A(linComb w ε) = 0` and `∑ ε, B(linComb w ε) = 0`
  have hpow_prod : ∀ (x : F) (S : Finset ℕ) (f : ℕ → ℕ),
      x ^ (∑ i ∈ S, f i) = ∏ i ∈ S, x ^ (f i) := by
    intro x S f
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert i S hi ih => rw [Finset.sum_insert hi, pow_add, ih, Finset.prod_insert hi]
  have hA_cube_zero : ∀ w : Fin (m + 2) → F,
      (∑ ε : Fin (m + 2) → Bool, A (linComb w ε)) = 0 := by
    intro w
    let SA : Finset ℕ := insert 0 (insert (m + 1) (Finset.Ico 2 m))
    dsimp only [A, trF]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm : ∀ ε : Fin (m + 2) → Bool,
        (a * (linComb w ε) ^ (3 * (2 ^ m - 1))) ^ (2 ^ j) =
        a ^ (2 ^ j) * ∏ i ∈ SA, (linComb w ε) ^ (2 ^ (i + j)) := by
      intro ε
      rw [mul_pow, ← hSA_sum, hpow_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
    simp_rw [hterm, ← Finset.mul_sum,
      cube_sum_prod_two_pow_eq_zero (fun i => i + j) (m + 2) w SA hSA_card, mul_zero]
  have hB_cube_zero : ∀ w : Fin (m + 2) → F,
      (∑ ε : Fin (m + 2) → Bool, B (linComb w ε)) = 0 := by
    intro w
    let SB : Finset ℕ := (Finset.range m).image (fun t => 2 * t)
    dsimp only [B, trF]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm : ∀ ε : Fin (m + 2) → Bool,
        (b * (linComb w ε) ^ q3) ^ (2 ^ j) =
        b ^ (2 ^ j) * ∏ i ∈ SB, (linComb w ε) ^ (2 ^ (i + j)) := by
      intro ε
      rw [mul_pow, ← hSB_sum, hpow_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
    simp_rw [hterm, ← Finset.mul_sum,
      cube_sum_prod_two_pow_eq_zero (fun i => i + j) (m + 2) w SB hSB_card, mul_zero]
  -- Combine Step A and Step B: for EVERY `w`, `iotaA w + iotaB w + ∑ ε, A(w ε) * B(w ε) = 0`!
  let iotaA : (Fin (m + 2) → F) → F :=
    fun w => iotaF F (∑ ε : Fin (m + 2) → Bool, signZ (A (linComb w ε)))
  let iotaB : (Fin (m + 2) → F) → F :=
    fun w => iotaF F (∑ ε : Fin (m + 2) → Bool, signZ (B (linComb w ε)))
  have hiota_eq : ∀ w : Fin (m + 2) → F,
      iotaA w + iotaB w + (∑ ε : Fin (m + 2) → Bool, A (linComb w ε) * B (linComb w ε)) = 0 := by
    intro w
    have h8 := eight_dvd_cube_sum_of_isBent hm_ge4 hcard hg_bool hbent w
    have h0 := iotaF_eq_zero_of_eight_dvd (F := F) h8
    have hsg_eq : (∑ ε : Fin (m + 2) → Bool, signZ (g (linComb w ε))) =
        ∑ ε : Fin (m + 2) → Bool, signZ (A (linComb w ε) + B (linComb w ε)) :=
      Finset.sum_congr rfl fun ε _ => by rw [hg_eq]
    rw [hsg_eq, iotaF_add_decomp h1_le_m
      (fun ε => hA_bool _) (fun ε => hB_bool _)
      (four_dvd_sum_signZ_of_sum_eq_zero (fun ε => hA_bool _) (hA_cube_zero w))
      (four_dvd_sum_signZ_of_sum_eq_zero (fun ε => hB_bool _) (hB_cube_zero w))] at h0
    exact h0
  -- Step D: Construct `v₀ : Fin (m + 2) → F` with `∑ ε, (linComb v₀ ε)^Em ≠ 0`
  rcases exists_cube_sum_prod_two_pow_ne_zero hcard (m + 2) SE hSE_card hSE_sub with ⟨v₀, hv₀⟩
  have hv₀_Em : (∑ ε : Fin (m + 2) → Bool, (linComb v₀ ε) ^ Em) ≠ 0 := by
    have heq : (∑ ε : Fin (m + 2) → Bool, (linComb v₀ ε) ^ Em) =
        ∑ ε : Fin (m + 2) → Bool, ∏ i ∈ SE, (linComb v₀ ε) ^ (2 ^ i) :=
      Finset.sum_congr rfl fun ε _ => by rw [← hSE_sum, hpow_prod]
    rw [heq]
    exact hv₀
  -- Step C: Sum `(t : F)^Dm * (iotaA (t • v₀) + iotaB (t • v₀) + cross (t • v₀))` over `t : Fˣ`!
  -- 1. `(2^m - 1) ∤ Dm`, so `∑ t : Fˣ, (t : F)^Dm * iotaA (t • v₀) = 0`
  have hsum_iotaA_zero :
      (∑ t : Fˣ, (t : F) ^ Dm * iotaA (fun s => (t : F) * v₀ s)) = 0 := by
    have hnot_tot : ¬ (Fintype.card F - 1 ∣ (2 ^ m + 1) * Dm) := by
      rw [hcard, hfac_tot, mul_comm (2 ^ m - 1) (2 ^ m + 1)]
      intro hdvd
      exact hnot_dvd_m_sub ((Nat.mul_dvd_mul_iff_left hpos_2m_add1).1 hdvd)
    have hex_x : ∃ x : Fˣ, x ^ ((2 ^ m + 1) * Dm) ≠ 1 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hnot_tot ((FiniteField.forall_pow_eq_one_iff F ((2 ^ m + 1) * Dm)).1 hall)
    rcases hex_x with ⟨x₀, hx₀⟩
    let y : Fˣ := x₀ ^ (2 ^ m + 1)
    have hy_m : (y : F) ^ (2 ^ m - 1) = 1 := by
      have hy_u : y ^ (2 ^ m - 1) = 1 := by
        dsimp only [y]
        rw [← pow_mul, mul_comm, ← hfac_tot, ← hcard, ← Fintype.card_units, pow_card_eq_one]
      exact congrArg Units.val hy_u
    have hy_Dm : (y : F) ^ Dm ≠ 1 := by
      intro h1
      apply hx₀
      apply Units.ext
      rw [Units.val_one]
      have : (x₀ ^ ((2 ^ m + 1) * Dm) : Fˣ).val = (y : F) ^ Dm := by
        dsimp only [y]; rw [pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      rw [this, h1]
    have hA_inv : ∀ t : Fˣ, iotaA (fun s => ((y * t : Fˣ) : F) * v₀ s) =
        iotaA (fun s => (t : F) * v₀ s) := by
      intro t
      dsimp only [iotaA]
      congr 1
      refine Finset.sum_congr rfl fun ε _ => ?_
      dsimp only [A]
      rw [linComb_scale, linComb_scale, Units.val_mul, mul_assoc ((y : F)) (t : F),
        mul_pow ((y : F)), show ((y : F) ^ (3 * (2 ^ m - 1))) = 1 by
          rw [mul_comm 3, pow_mul, hy_m, one_pow],
        one_mul]
    let SA_tot := ∑ t : Fˣ, (t : F) ^ Dm * iotaA (fun s => (t : F) * v₀ s)
    have hbij : SA_tot =
        ∑ t : Fˣ, ((y * t : Fˣ) : F) ^ Dm * iotaA (fun s => ((y * t : Fˣ) : F) * v₀ s) :=
      Fintype.sum_equiv (Equiv.mulLeft y)
        (fun t : Fˣ => ((y * t : Fˣ) : F) ^ Dm * iotaA (fun s => ((y * t : Fˣ) : F) * v₀ s))
        (fun z : Fˣ => (z : F) ^ Dm * iotaA (fun s => (z : F) * v₀ s))
        (fun _ => rfl) |>.symm
    have hshift : SA_tot = (y : F) ^ Dm * SA_tot := by
      calc SA_tot
          = ∑ t : Fˣ, ((y * t : Fˣ) : F) ^ Dm * iotaA (fun s => ((y * t : Fˣ) : F) * v₀ s) := hbij
        _ = (y : F) ^ Dm * SA_tot := by
            dsimp only [SA_tot]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hA_inv t, Units.val_mul, mul_pow, mul_assoc]
    have hzero : ((y : F) ^ Dm - 1) * SA_tot = 0 := by linear_combination hshift.symm
    rcases mul_eq_zero.1 hzero with h1 | h2
    · exact False.elim (hy_Dm (sub_eq_zero.1 h1))
    · exact h2
  -- 2. `(2^m + 1) ∤ Dm`, so `∑ t : Fˣ, (t : F)^Dm * iotaB (t • v₀) = 0`
  have hsum_iotaB_zero :
      (∑ t : Fˣ, (t : F) ^ Dm * iotaB (fun s => (t : F) * v₀ s)) = 0 := by
    have hnot_tot : ¬ (Fintype.card F - 1 ∣ (2 ^ m - 1) * Dm) := by
      rw [hcard, hfac_tot]
      intro hdvd
      exact hnot_dvd_m_add ((Nat.mul_dvd_mul_iff_left hpos_2m_sub1).1 hdvd)
    have hex_x : ∃ x : Fˣ, x ^ ((2 ^ m - 1) * Dm) ≠ 1 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hnot_tot ((FiniteField.forall_pow_eq_one_iff F ((2 ^ m - 1) * Dm)).1 hall)
    rcases hex_x with ⟨x₀, hx₀⟩
    let u : Fˣ := x₀ ^ (2 ^ m - 1)
    have hu_q3 : (u : F) ^ q3 = 1 := by
      have hu_m : u ^ (2 ^ m + 1) = 1 := by
        dsimp only [u]
        rw [← pow_mul, ← hfac_tot, ← hcard, ← Fintype.card_units, pow_card_eq_one]
      have hu_u : u ^ q3 = 1 := by
        rw [hq3_fac, mul_comm, pow_mul, hu_m, one_pow]
      exact congrArg Units.val hu_u
    have hu_Dm : (u : F) ^ Dm ≠ 1 := by
      intro h1
      apply hx₀
      apply Units.ext
      rw [Units.val_one]
      have : (x₀ ^ ((2 ^ m - 1) * Dm) : Fˣ).val = (u : F) ^ Dm := by
        dsimp only [u]; rw [pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      rw [this, h1]
    have hB_inv : ∀ t : Fˣ, iotaB (fun s => ((u * t : Fˣ) : F) * v₀ s) =
        iotaB (fun s => (t : F) * v₀ s) := by
      intro t
      dsimp only [iotaB]
      congr 1
      refine Finset.sum_congr rfl fun ε _ => ?_
      dsimp only [B]
      rw [linComb_scale, linComb_scale, Units.val_mul, mul_assoc ((u : F)) (t : F),
        mul_pow ((u : F)), hu_q3, one_mul]
    let SB_tot := ∑ t : Fˣ, (t : F) ^ Dm * iotaB (fun s => (t : F) * v₀ s)
    have hbij : SB_tot =
        ∑ t : Fˣ, ((u * t : Fˣ) : F) ^ Dm * iotaB (fun s => ((u * t : Fˣ) : F) * v₀ s) :=
      Fintype.sum_equiv (Equiv.mulLeft u)
        (fun t : Fˣ => ((u * t : Fˣ) : F) ^ Dm * iotaB (fun s => ((u * t : Fˣ) : F) * v₀ s))
        (fun z : Fˣ => (z : F) ^ Dm * iotaB (fun s => (z : F) * v₀ s))
        (fun _ => rfl) |>.symm
    have hshift : SB_tot = (u : F) ^ Dm * SB_tot := by
      calc SB_tot
          = ∑ t : Fˣ, ((u * t : Fˣ) : F) ^ Dm * iotaB (fun s => ((u * t : Fˣ) : F) * v₀ s) := hbij
        _ = (u : F) ^ Dm * SB_tot := by
            dsimp only [SB_tot]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hB_inv t, Units.val_mul, mul_pow, mul_assoc]
    have hzero : ((u : F) ^ Dm - 1) * SB_tot = 0 := by linear_combination hshift.symm
    rcases mul_eq_zero.1 hzero with h1 | h2
    · exact False.elim (hu_Dm (sub_eq_zero.1 h1))
    · exact h2
  -- 3. Evaluate the cross-term sum `∑ z : Fˣ, (z : F)^Dm * A z * B z = a * b^2`!
  have hcross_units :
      (∑ z : Fˣ, (z : F) ^ Dm * A (z : F) * B (z : F)) = a * b ^ 2 := by
    have hB_exp : ∀ z : F, B z = b * z ^ q3 + b ^ 2 * z ^ (2 * q3) := by
      intro z
      change (∑ j ∈ Finset.range 2, (b * z ^ q3) ^ (2 ^ j)) = b * z ^ q3 + b ^ 2 * z ^ (2 * q3)
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, pow_one, mul_pow, ← pow_mul, mul_comm q3 2]
    have hA_exp : ∀ z : F, A z =
        ∑ j ∈ Finset.range (2 * m), a ^ (2 ^ j) * z ^ (2 ^ j * (3 * (2 ^ m - 1))) := by
      intro z
      dsimp only [A, trF]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (3 * (2 ^ m - 1)) (2 ^ j)]
    have hterm_z : ∀ z : Fˣ, (z : F) ^ Dm * A (z : F) * B (z : F) =
        ∑ j ∈ Finset.range (2 * m),
          (a ^ (2 ^ j) * b * (z : F) ^ (Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 1 * q3) +
           a ^ (2 ^ j) * b ^ 2 * (z : F) ^ (Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 2 * q3)) := by
      intro z
      rw [hA_exp, hB_exp, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mul, pow_add, pow_add, pow_add, pow_add]
      ring
    simp_rw [hterm_z]
    rw [Finset.sum_comm]
    have hj_eval : ∀ j ∈ Finset.range (2 * m),
        (∑ z : Fˣ,
          (a ^ (2 ^ j) * b * (z : F) ^ (Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 1 * q3) +
           a ^ (2 ^ j) * b ^ 2 * (z : F) ^ (Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 2 * q3))) =
        if j = 0 then a * b ^ 2 else 0 := by
      intro j hj
      have hj_lt := Finset.mem_range.1 hj
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        FiniteField.sum_pow_units F, FiniteField.sum_pow_units F, hcard]
      have hnot1 : ¬ (2 ^ (2 * m) - 1 ∣ Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 1 * q3) := by
        intro hdvd
        exact absurd ((hexp_unique j 1 hj_lt (Or.inl rfl)).1 hdvd).2 (by decide)
      rw [if_neg hnot1, mul_zero, zero_add]
      by_cases hj0 : j = 0
      · subst hj0
        have hdvd2 : 2 ^ (2 * m) - 1 ∣ Dm + 2 ^ 0 * (3 * (2 ^ m - 1)) + 2 * q3 :=
          (hexp_unique 0 2 hj_lt (Or.inr rfl)).2 ⟨rfl, rfl⟩
        rw [if_pos hdvd2, if_pos rfl, charTwo_neg_eq, mul_one, pow_zero, pow_one]
      · have hnot2 : ¬ (2 ^ (2 * m) - 1 ∣ Dm + 2 ^ j * (3 * (2 ^ m - 1)) + 2 * q3) := by
          intro hdvd
          exact hj0 ((hexp_unique j 2 hj_lt (Or.inr rfl)).1 hdvd).1
        rw [if_neg hnot2, if_neg hj0, mul_zero]
    rw [Finset.sum_congr rfl hj_eval, Finset.sum_eq_single 0]
    · simp
    · intro j _ hne; rw [if_neg hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.2 h2m_pos))
  -- Factor the total cross sum `∑ t : Fˣ, (t : F)^Dm * ∑ ε, A(t * v₀ ε) * B(t * v₀ ε)`
  have hcross_factor :
      (∑ t : Fˣ, (t : F) ^ Dm *
        (∑ ε : Fin (m + 2) → Bool,
          A (linComb (fun s => (t : F) * v₀ s) ε) *
          B (linComb (fun s => (t : F) * v₀ s) ε))) =
      (∑ ε : Fin (m + 2) → Bool, (linComb v₀ ε) ^ Em) * (a * b ^ 2) := by
    simp_rw [linComb_scale, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hε_eval : ∀ ε : Fin (m + 2) → Bool,
        (∑ t : Fˣ, (t : F) ^ Dm * (A ((t : F) * linComb v₀ ε) * B ((t : F) * linComb v₀ ε))) =
        (linComb v₀ ε) ^ Em * (a * b ^ 2) := by
      intro ε
      by_cases hw0 : linComb v₀ ε = 0
      · have hA0 : A 0 = 0 := by
          dsimp only [A]
          rw [zero_pow h2_pos, mul_zero, trF_zero]
        rw [hw0, zero_pow hEm_pos, zero_mul]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [mul_zero, hA0, zero_mul, mul_zero]
      · let w_u : Fˣ := Units.mk0 (linComb v₀ ε) hw0
        have hw_Em : (linComb v₀ ε) ^ Em * (linComb v₀ ε) ^ Dm = 1 := by
          rw [← pow_add, add_comm Em Dm, hDm_add_Em]
          exact pow_two_mul_sub_one_eq_one hcard hw0
        have hbij := Fintype.sum_equiv (Equiv.mulRight w_u)
          (fun t : Fˣ => (linComb v₀ ε) ^ Em *
            (((t * w_u : Fˣ) : F) ^ Dm * A ((t * w_u : Fˣ) : F) * B ((t * w_u : Fˣ) : F)))
          (fun z : Fˣ => (linComb v₀ ε) ^ Em *
            ((z : F) ^ Dm * A (z : F) * B (z : F)))
          (fun _ => rfl)
        have hlhs_eq : (∑ t : Fˣ, (t : F) ^ Dm * (A ((t : F) * linComb v₀ ε) * B ((t : F) * linComb v₀ ε))) =
            ∑ t : Fˣ, (linComb v₀ ε) ^ Em *
              (((t * w_u : Fˣ) : F) ^ Dm * A ((t * w_u : Fˣ) : F) * B ((t * w_u : Fˣ) : F)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hval : ((t * w_u : Fˣ) : F) = (t : F) * linComb v₀ ε := rfl
          rw [hval, mul_pow ((t : F)) (linComb v₀ ε) Dm]
          calc (t : F) ^ Dm * (A ((t : F) * linComb v₀ ε) * B ((t : F) * linComb v₀ ε))
              = 1 * ((t : F) ^ Dm * (A ((t : F) * linComb v₀ ε) * B ((t : F) * linComb v₀ ε))) :=
                (one_mul _).symm
            _ = ((linComb v₀ ε) ^ Em * (linComb v₀ ε) ^ Dm) *
                  ((t : F) ^ Dm * (A ((t : F) * linComb v₀ ε) * B ((t : F) * linComb v₀ ε))) := by
                rw [hw_Em]
            _ = (linComb v₀ ε) ^ Em *
                  (((t : F) ^ Dm * (linComb v₀ ε) ^ Dm) *
                    A ((t : F) * linComb v₀ ε) * B ((t : F) * linComb v₀ ε)) := by ring
        rw [hlhs_eq, hbij, ← Finset.mul_sum, hcross_units]
    simp_rw [hε_eval, ← Finset.sum_mul]
  -- Assemble the contradiction `0 = (∑ ε, (linComb v₀ ε)^Em) * (a * b^2) ≠ 0`!
  have htot_zero :
      (∑ t : Fˣ, (t : F) ^ Dm *
        (iotaA (fun s => (t : F) * v₀ s) + iotaB (fun s => (t : F) * v₀ s) +
          ∑ ε : Fin (m + 2) → Bool,
            A (linComb (fun s => (t : F) * v₀ s) ε) *
            B (linComb (fun s => (t : F) * v₀ s) ε))) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hiota_eq, mul_zero]
  simp_rw [mul_add] at htot_zero
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsum_iotaA_zero, hsum_iotaB_zero, zero_add, zero_add, hcross_factor] at htot_zero
  have hab_ne : a * b ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hb.1)
  exact mul_ne_zero hv₀_Em hab_ne htot_zero

/-! ## Section 6: Complete Analysis of the Unique Small Exception `m = 2` (`n = 4`, `|F| = 16`) -/

section ExceptionMEqTwo

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over any field `F` of cardinality `16 = 2^(2*2)`, there exists `b₀ ∈ F_4^*` with `b₀ ≠ 1`,
and `F_4^* = {1, b₀, b₀^2}` has cardinality `3`. -/
lemma exists_gen_f4Star (hcard : Fintype.card F = 2 ^ (2 * 2)) :
    ∃ b₀ : F, b₀ ≠ 0 ∧ b₀ ≠ 1 ∧ b₀ ^ 3 = 1 ∧ b₀ ^ 2 + b₀ + 1 = 0 ∧
      Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ (2 ^ 2 - 1) = 1) = {1, b₀, b₀ ^ 2} := by
  have : CharP F 2 := charP_two_of_card_pow_two F (by decide : 1 ≤ 2) hcard
  have hnot5 : ¬ (Fintype.card F - 1 ∣ 5) := by rw [hcard]; decide
  have hex_u : ∃ u : Fˣ, u ^ 5 ≠ 1 := by
    by_contra hall; simp only [not_exists, not_not] at hall
    exact hnot5 ((FiniteField.forall_pow_eq_one_iff F 5).1 hall)
  rcases hex_u with ⟨u, hu⟩
  let b₀ : F := (u ^ 5 : Fˣ)
  have hb₀_ne0 : b₀ ≠ 0 := Units.ne_zero _
  have hb₀_ne1 : b₀ ≠ 1 := by
    intro h1; apply hu; apply Units.ext; exact h1
  have hb₀_pow3 : b₀ ^ 3 = 1 := by
    dsimp only [b₀]
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    have h15 : u ^ (5 * 3) = 1 := by
      have hcard_u : Fintype.card Fˣ = 15 := by rw [Fintype.card_units, hcard]; rfl
      simpa [hcard_u] using pow_card_eq_one (x := u)
    rw [h15, Units.val_one]
  have hb₀_quad : b₀ ^ 2 + b₀ + 1 = 0 := by
    have hfac : (b₀ - 1) * (b₀ ^ 2 + b₀ + 1) = 0 := by linear_combination hb₀_pow3
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hb₀_ne1)
  refine ⟨b₀, hb₀_ne0, hb₀_ne1, hb₀_pow3, hb₀_quad, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have h22 : 2 ^ 2 - 1 = 3 := rfl
  rw [h22]
  constructor
  · rintro ⟨_, hx3⟩
    have hprod : (x - 1) * (x - b₀) * (x - b₀ ^ 2) = x ^ 3 - 1 := by
      have h1b : (1 : F) + b₀ + b₀ ^ 2 = 0 := by linear_combination hb₀_quad
      have hb3 : b₀ ^ 3 = 1 := hb₀_pow3
      have hsum0 : b₀ + b₀ ^ 2 = 1 := by
        calc b₀ + b₀ ^ 2 = (1 + b₀ + b₀ ^ 2) + 1 := by
              rw [add_assoc (1 : F), add_comm (1 : F), add_assoc, charTwo_add_self, add_zero]
          _ = 1 := by rw [h1b, zero_add]
      simp only [charTwo_sub_eq_add]
      calc (x + 1) * (x + b₀) * (x + b₀ ^ 2)
          = x ^ 3 + x ^ 2 * (1 + b₀ + b₀ ^ 2) + x * (b₀ + b₀ ^ 2 + b₀ ^ 3) + b₀ ^ 3 := by ring
        _ = x ^ 3 + x ^ 2 * 0 + x * (1 + 1) + 1 := by rw [h1b, hsum0, hb3]
        _ = x ^ 3 + 1 := by rw [charTwo_add_self, mul_zero, mul_zero, add_zero, add_zero]
    have hzero : (x - 1) * (x - b₀) * (x - b₀ ^ 2) = 0 := by rw [hprod, hx3, sub_self]
    rcases mul_eq_zero.1 hzero with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h3))
  · rintro (rfl | rfl | rfl)
    · exact ⟨one_ne_zero, one_pow 3⟩
    · exact ⟨hb₀_ne0, hb₀_pow3⟩
    · exact ⟨pow_ne_zero 2 hb₀_ne0, by rw [← pow_mul, mul_comm, pow_mul, hb₀_pow3, one_pow]⟩

/-- For `m = 2` (`|F| = 16`) and `a ∈ F^*`, `K_2(a^5) = 4 ↔ a^5 = 1`. -/
theorem kloostermanSum_two_eq_four_iff (hcard : Fintype.card F = 2 ^ (2 * 2))
    {a : F} (ha : a ≠ 0) :
    kloostermanSum 2 (a ^ (2 ^ 2 + 1)) = 4 ↔ a ^ 5 = 1 := by
  have : CharP F 2 := charP_two_of_card_pow_two F (by decide : 1 ≤ 2) hcard
  rcases exists_gen_f4Star hcard with ⟨b₀, hb₀_ne0, hb₀_ne1, hb₀_pow3, hb₀_quad, hS⟩
  have hb₀2_ne1 : b₀ ^ 2 ≠ 1 := by
    intro h1
    have : b₀ = b₀ * b₀ ^ 2 := by rw [h1, mul_one]
    have hb : b₀ = 1 := by linear_combination this + hb₀_pow3
    exact hb₀_ne1 hb
  have hb₀_ne_sq : b₀ ≠ b₀ ^ 2 := by
    intro heq
    rcases eq_zero_or_one_of_sq_eq b₀ heq.symm with h0 | h1
    · exact hb₀_ne0 h0
    · exact hb₀_ne1 h1
  have h1_notin : (1 : F) ∉ ({b₀, b₀ ^ 2} : Finset F) := by
    simp [hb₀_ne1.symm, hb₀2_ne1.symm]
  have hb₀_notin : b₀ ∉ ({b₀ ^ 2} : Finset F) := by simp [hb₀_ne_sq]
  have hc_mem : a ^ 5 ∈ ({1, b₀, b₀ ^ 2} : Finset F) := by
    rw [← hS]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, pow_ne_zero 5 ha, ?_⟩
    rw [← pow_mul]
    exact pow_two_mul_sub_one_eq_one hcard ha
  have hb₀_sum1 : b₀ + b₀ ^ 2 = 1 := by
    calc b₀ + b₀ ^ 2 = (b₀ ^ 2 + b₀ + 1) + 1 := by
          rw [add_comm (b₀ ^ 2) b₀, add_assoc, charTwo_add_self, add_zero]
      _ = 1 := by rw [hb₀_quad, zero_add]
  have hb₀_inv : b₀⁻¹ = b₀ ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hb₀_pow3)
  have hb₀2_inv : (b₀ ^ 2)⁻¹ = b₀ :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact hb₀_pow3)
  have htr_1 : trF 2 (1 : F) = 0 := by
    unfold trF
    rw [Finset.sum_range_succ, Finset.sum_range_one, one_pow, one_pow, charTwo_add_self]
  have htr_b0 : trF 2 b₀ = 1 := by
    unfold trF
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one, hb₀_sum1]
  have htr_b02 : trF 2 (b₀ ^ 2) = 1 := by
    have hb4 : (b₀ ^ 2) ^ 2 = b₀ := by
      calc (b₀ ^ 2) ^ 2 = b₀ ^ 3 * b₀ := by ring
        _ = b₀ := by rw [hb₀_pow3, one_mul]
    unfold trF
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one, hb4,
      add_comm, hb₀_sum1]
  change kloostermanSum 2 (a ^ 5) = 4 ↔ a ^ 5 = 1
  unfold kloostermanSum
  rw [hS, Finset.sum_insert h1_notin, Finset.sum_insert hb₀_notin, Finset.sum_singleton]
  rcases Finset.mem_insert.1 hc_mem with h1 | hrest
  · rw [h1]
    simp only [one_mul, inv_one, charTwo_add_self, hb₀_inv, hb₀2_inv, hb₀_sum1,
      add_comm (b₀ ^ 2) b₀, trF_zero, htr_1, signZ_zero]
    norm_num
  · rcases Finset.mem_insert.1 hrest with hb1 | hb2
    · rw [hb1]
      have h1p : b₀ * 1 + (1 : F)⁻¹ = b₀ ^ 2 := by
        rw [mul_one, inv_one]
        calc b₀ + 1 = (b₀ + b₀ ^ 2) + b₀ ^ 2 + 1 := by
              rw [add_assoc b₀, charTwo_add_self, add_zero]
          _ = b₀ ^ 2 := by rw [hb₀_sum1, add_comm (1 : F), add_assoc, charTwo_add_self, add_zero]
      have h2p : b₀ * b₀ + b₀⁻¹ = 0 := by
        rw [hb₀_inv, ← sq, charTwo_add_self]
      have h3p : b₀ * b₀ ^ 2 + (b₀ ^ 2)⁻¹ = b₀ ^ 2 := by
        rw [← pow_succ', hb₀_pow3, hb₀2_inv, add_comm]
        simpa [mul_one, inv_one] using h1p
      rw [h1p, h2p, h3p, htr_b02, trF_zero, signZ_one, signZ_zero]
      constructor
      · omega
      · intro h; exact False.elim (hb₀_ne1 h)
    · have hc_sq := Finset.mem_singleton.1 hb2
      rw [hc_sq]
      have h1p : b₀ ^ 2 * 1 + (1 : F)⁻¹ = b₀ := by
        rw [mul_one, inv_one]
        calc b₀ ^ 2 + 1 = b₀ + (b₀ + b₀ ^ 2) + 1 := by
              rw [← add_assoc, charTwo_add_self, zero_add]
          _ = b₀ := by rw [hb₀_sum1, add_assoc, charTwo_add_self, add_zero]
      have h2p : b₀ ^ 2 * b₀ + b₀⁻¹ = b₀ := by
        rw [← pow_succ, hb₀_pow3, hb₀_inv, add_comm]
        simpa [mul_one, inv_one] using h1p
      have h3p : b₀ ^ 2 * b₀ ^ 2 + (b₀ ^ 2)⁻¹ = 0 := by
        have hb4 : b₀ ^ 2 * b₀ ^ 2 = b₀ := by
          calc b₀ ^ 2 * b₀ ^ 2 = b₀ ^ 3 * b₀ := by ring
            _ = b₀ := by rw [hb₀_pow3, one_mul]
        rw [hb4, hb₀2_inv, charTwo_add_self]
      rw [h1p, h2p, h3p, htr_b0, trF_zero, signZ_one, signZ_zero]
      constructor
      · omega
      · intro h; exact False.elim (hb₀2_ne1 h)

/-- For `m = 2` (`|F| = 16`), `mesnagerFn 2 a b` is bent whenever `a ≠ 0`, `a^5 = 1`, and `b ∈ F_4^*`. -/
lemma isBent_mesnagerFn_two (hcard : Fintype.card F = 2 ^ (2 * 2))
    {a b : F} (ha5 : a ^ 5 = 1) (hb : IsInF4Star b) :
    IsBent 2 (mesnagerFn 2 a b) := by
  have : CharP F 2 := charP_two_of_card_pow_two F (by decide : 1 ≤ 2) hcard
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at ha5; exact zero_ne_one ha5
  -- First prove `Q = mesnagerFn 2 1 1` is bent via quadratic polarization
  let Q : F → F := mesnagerFn 2 1 1
  have hQ_poly : ∀ z : F, Q z = z ^ 3 + z ^ 6 + z ^ 12 + z ^ 9 + z ^ 5 + z ^ 10 := by
    intro z
    have hz16 : z ^ 16 = z := pow_two_mul_eq_self hcard z
    have hz24 : z ^ 24 = z ^ 9 := by
      calc z ^ 24 = z ^ 16 * z ^ 8 := by ring
        _ = z ^ 9 := by rw [hz16]; ring
    dsimp only [Q, mesnagerFn, trF]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul]
    norm_num [← pow_mul]
    rw [hz24]
    ring
  have hQ_bool : ∀ z : F, Q z = 0 ∨ Q z = 1 := by
    intro z
    dsimp only [Q, mesnagerFn]
    rcases trF_two_mul_bool hcard (1 * z ^ (2 ^ 2 - 1)) with h0 | h1 <;>
      rcases trF_two_f4_bool (by decide : 1 ≤ 2) hcard ⟨one_ne_zero, one_pow 3⟩ z with k0 | k1
    · rw [h0, k0, add_zero]; exact Or.inl rfl
    · rw [h0, k1, zero_add]; exact Or.inr rfl
    · rw [h1, k0, add_zero]; exact Or.inr rfl
    · rw [h1, k1, charTwo_add_self]; exact Or.inl rfl
  have hQ_polar : ∀ z w : F, Q (z + w) + Q z + Q w = trF 4 (z * (trF 4 w + w)) := by
    intro z w
    have hp1 : (z + w) ^ 2 = z ^ 2 + w ^ 2 := add_pow_two_pow 1 z w
    have hp2 : (z + w) ^ 4 = z ^ 4 + w ^ 4 := add_pow_two_pow 2 z w
    have hp3 : (z + w) ^ 8 = z ^ 8 + w ^ 8 := add_pow_two_pow 3 z w
    have he3 : (z + w) ^ 3 = (z + w) * (z ^ 2 + w ^ 2) := by rw [← hp1]; ring
    have he5 : (z + w) ^ 5 = (z + w) * (z ^ 4 + w ^ 4) := by rw [← hp2]; ring
    have he6 : (z + w) ^ 6 = (z ^ 2 + w ^ 2) * (z ^ 4 + w ^ 4) := by rw [← hp1, ← hp2]; ring
    have he9 : (z + w) ^ 9 = (z + w) * (z ^ 8 + w ^ 8) := by rw [← hp3]; ring
    have he10 : (z + w) ^ 10 = (z ^ 2 + w ^ 2) * (z ^ 8 + w ^ 8) := by rw [← hp1, ← hp3]; ring
    have he12 : (z + w) ^ 12 = (z ^ 4 + w ^ 4) * (z ^ 8 + w ^ 8) := by rw [← hp2, ← hp3]; ring
    have htr_w_pow : ∀ r : ℕ, (trF 4 w) ^ (2 ^ r) = trF 4 w := by
      intro r
      rcases trF_two_mul_bool hcard w with h0 | h1
      · rw [h0, zero_pow (by positivity)]
      · rw [h1, one_pow]
    have htr_rhs : trF 4 (z * (trF 4 w + w)) =
        (z + z ^ 2 + z ^ 4 + z ^ 8) * (w + w ^ 2 + w ^ 4 + w ^ 8) +
        (z * w + z ^ 2 * w ^ 2 + z ^ 4 * w ^ 4 + z ^ 8 * w ^ 8) := by
      rw [mul_add, trF_add]
      have h1 : trF 4 (z * trF 4 w) = trF 4 z * trF 4 w := by
        change (∑ j ∈ Finset.range 4, (z * trF 4 w) ^ (2 ^ j)) =
          (∑ j ∈ Finset.range 4, z ^ (2 ^ j)) * trF 4 w
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, htr_w_pow j]
      rw [h1]
      unfold trF
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_pow]
      ring
    rw [hQ_poly (z + w), hQ_poly z, hQ_poly w, he3, he5, he6, he9, he10, he12, htr_rhs]
    have hchar2 : (2 : F) = 0 := CharTwo.two_eq_zero
    linear_combination
      (z ^ 3 + w ^ 3 + z ^ 6 + w ^ 6 + z ^ 12 + w ^ 12 + z ^ 9 + w ^ 9 + z ^ 5 + w ^ 5 +
       z ^ 10 + w ^ 10 - z * w - z ^ 2 * w ^ 2 - z ^ 4 * w ^ 4 - z ^ 8 * w ^ 8) * hchar2
  have hQ_bent : IsBent 2 Q := by
    intro c
    have hQc_bool : ∀ u : F, Q u + trF 4 (c * u) = 0 ∨ Q u + trF 4 (c * u) = 1 := by
      intro u
      rcases hQ_bool u with h0 | h1 <;> rcases trF_two_mul_bool hcard (c * u) with k0 | k1
      · rw [h0, k0, add_zero]; exact Or.inl rfl
      · rw [h0, k1, zero_add]; exact Or.inr rfl
      · rw [h1, k0, add_zero]; exact Or.inr rfl
      · rw [h1, k1, charTwo_add_self]; exact Or.inl rfl
    have hsq' : (walsh 4 Q c) ^ 2 = 16 := by
      have hshift_sum : walsh 4 Q c * walsh 4 Q c =
          ∑ z : F, ∑ w : F,
            signZ (Q z + trF 4 (c * z)) * signZ (Q (z + w) + trF 4 (c * (z + w))) := by
        rw [walsh, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.addLeft z)
          (fun w => signZ (Q z + trF 4 (c * z)) * signZ (Q (z + w) + trF 4 (c * (z + w))))
          (fun u => signZ (Q z + trF 4 (c * z)) * signZ (Q u + trF 4 (c * u)))
          (fun _ => rfl) |>.symm
      have hcomb : ∀ z w : F,
          signZ (Q z + trF 4 (c * z)) * signZ (Q (z + w) + trF 4 (c * (z + w))) =
          signZ (Q w + trF 4 (c * w)) * signZ (trF 4 (z * (trF 4 w + w))) := by
        intro z w
        rw [← signZ_mul (hQc_bool z) (hQc_bool (z + w))]
        have harg : (Q z + trF 4 (c * z)) + (Q (z + w) + trF 4 (c * (z + w))) =
            (Q w + trF 4 (c * w)) + trF 4 (z * (trF 4 w + w)) := by
          rw [mul_add, trF_add]
          have hchar2 : (2 : F) = 0 := CharTwo.two_eq_zero
          calc (Q z + trF 4 (c * z)) + (Q (z + w) + (trF 4 (c * z) + trF 4 (c * w)))
              = (Q (z + w) + Q z + Q w) + Q w + trF 4 (c * w) +
                  (trF 4 (c * z) + trF 4 (c * z)) - Q w * 2 := by ring
            _ = trF 4 (z * (trF 4 w + w)) + Q w + trF 4 (c * w) + 0 - Q w * 0 := by
                rw [hQ_polar, charTwo_add_self, hchar2]
            _ = (Q w + trF 4 (c * w)) + trF 4 (z * (trF 4 w + w)) := by ring
        rw [harg, signZ_mul (hQc_bool w) (trF_two_mul_bool hcard _)]
      rw [sq, hshift_sum]
      simp_rw [hcomb]
      rw [Finset.sum_comm]
      have hw_eval : ∀ w : F,
          (∑ z : F, signZ (Q w + trF 4 (c * w)) * signZ (trF 4 (z * (trF 4 w + w)))) =
          if w = 0 then 16 else 0 := by
        intro w
        rw [← Finset.mul_sum, sum_signZ_trF_mul (by decide : 1 ≤ 2) hcard (trF 4 w + w)]
        by_cases hw0 : w = 0
        · subst hw0
          have hQ0 : Q 0 = 0 := by rw [hQ_poly]; simp
          simp [hQ0, trF_zero, signZ_zero]
        · have hker_ne : trF 4 w + w ≠ 0 := by
            intro h0
            have hw_eq : w = trF 4 w := by
              calc w = (trF 4 w + w) + trF 4 w := by
                    rw [add_comm (trF 4 w), add_assoc, charTwo_add_self, add_zero]
                _ = trF 4 w := by rw [h0, zero_add]
            rcases trF_two_mul_bool hcard w with htr0 | htr1
            · exact hw0 (hw_eq.trans htr0)
            · have hw1 : w = 1 := hw_eq.trans htr1
              subst hw1
              have htr1_0 : trF 4 (1 : F) = 0 := by
                unfold trF
                rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                  Finset.sum_range_one]
                simp only [one_pow, charTwo_add_self, zero_add]
              exact one_ne_zero (htr1.symm.trans htr1_0)
          rw [ite_neg hker_ne, ite_neg hw0, mul_zero]
      simp_rw [hw_eval]
      simp
    have hfac : (walsh 4 Q c - 4) * (walsh 4 Q c + 4) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  -- Now transport `Q` to `mesnagerFn 2 a b` via the bijection `z ↦ (a^3 * b) * z`
  let u : F := a ^ 3 * b
  have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero 3 ha_ne) hb.1
  have hf_scale : ∀ z : F, mesnagerFn 2 a b (u * z) = Q z := by
    intro z
    dsimp only [mesnagerFn, Q, u]
    have ha_u3 : a * ((a ^ 3 * b) * z) ^ 3 = 1 * z ^ 3 := by
      calc a * ((a ^ 3 * b) * z) ^ 3
          = (a ^ 5) ^ 2 * b ^ 3 * z ^ 3 := by ring
        _ = 1 * z ^ 3 := by rw [ha5, hb.2]; ring
    have hb_u5 : b * ((a ^ 3 * b) * z) ^ 5 = 1 * z ^ 5 := by
      calc b * ((a ^ 3 * b) * z) ^ 5
          = (a ^ 5) ^ 3 * (b ^ 3) ^ 2 * z ^ 5 := by ring
        _ = 1 * z ^ 5 := by rw [ha5, hb.2]; ring
    change trF 4 (a * ((a ^ 3 * b) * z) ^ 3) + trF 2 (b * ((a ^ 3 * b) * z) ^ 5) =
      trF 4 (1 * z ^ 3) + trF 2 (1 * z ^ 5)
    rw [ha_u3, hb_u5]
  intro c
  have hwalsh_eq : walsh 4 (mesnagerFn 2 a b) c = walsh 4 Q (c * u) := by
    dsimp only [walsh]
    have hbij : (∑ x : F, signZ (mesnagerFn 2 a b x + trF 4 (c * x))) =
        ∑ z : F, signZ (mesnagerFn 2 a b (u * z) + trF 4 (c * (u * z))) := by
      refine Fintype.sum_equiv
        { toFun := fun z => u * z
          invFun := fun x => u⁻¹ * x
          left_inv := fun z => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
          right_inv := fun x => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul] }
        (fun z => signZ (mesnagerFn 2 a b (u * z) + trF 4 (c * (u * z))))
        (fun x => signZ (mesnagerFn 2 a b x + trF 4 (c * x)))
        (fun _ => rfl) |>.symm
    rw [hbij]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hf_scale z, ← mul_assoc]
  rw [hwalsh_eq]
  exact hQ_bent (c * u)

/-- **Unique Small Exception Theorem (`mesnagerFn_two_hyperBent_of_kloosterman_eq_four`):**
When `m = 2` (`n = 4`, `|F| = 16`), **every** function `mesnagerFn 2 a b` (`a ∈ F^*`, `b ∈ F_4^*`)
satisfying `K_2(a^5) = 4` IS both bent and **hyper-bent**! -/
theorem mesnagerFn_two_hyperBent_of_kloosterman_eq_four
    (hcard : Fintype.card F = 2 ^ (2 * 2))
    {a b : F} (ha : a ≠ 0) (hb : IsInF4Star b)
    (hK : kloostermanSum 2 (a ^ (2 ^ 2 + 1)) = 4) :
    IsBent 2 (mesnagerFn 2 a b) ∧ IsHyperBent 2 (mesnagerFn 2 a b) := by
  have : CharP F 2 := charP_two_of_card_pow_two F (by decide : 1 ≤ 2) hcard
  have ha5 : a ^ 5 = 1 := (kloostermanSum_two_eq_four_iff hcard ha).1 hK
  refine ⟨isBent_mesnagerFn_two hcard ha5 hb, ?_⟩
  intro k hcop
  have hk_ne0 : k ≠ 0 := by
    intro h0; subst h0; exact absurd hcop (by decide)
  let r := k % 15
  have hr_lt : r < 15 := Nat.mod_lt k (by decide)
  have hr_cop : Nat.Coprime r 15 := by
    have h15 : 2 ^ (2 * 2) - 1 = 15 := rfl
    rw [h15] at hcop
    have hsymm : Nat.gcd 15 k = 1 := hcop.symm
    rwa [Nat.gcd_rec] at hsymm
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_cop
    exact absurd hr_cop (by decide)
  have hpow_k : ∀ x : F, x ^ k = x ^ r := by
    intro x
    by_cases hx : x = 0
    · subst hx; rw [zero_pow hk_ne0, zero_pow (by omega : r ≠ 0)]
    · have hx15 : x ^ 15 = 1 := pow_two_mul_sub_one_eq_one hcard hx
      have hk_div := (Nat.div_add_mod k 15).symm
      rw [hk_div, pow_add, pow_mul, hx15, one_pow, one_mul]
  have hpow15 : ∀ x : F, ∀ q s : ℕ, 1 ≤ s → x ^ (15 * q + s) = x ^ s := by
    intro x q s hs
    by_cases hx : x = 0
    · subst hx; rw [zero_pow (by omega), zero_pow (by omega)]
    · have hx15 : x ^ 15 = 1 := pow_two_mul_sub_one_eq_one hcard hx
      rw [pow_add, pow_mul, hx15, one_pow, one_mul]
  have hb_sq_f4 : IsInF4Star (b ^ 2) :=
    ⟨pow_ne_zero 2 hb.1, by rw [← pow_mul, mul_comm, pow_mul, hb.2, one_pow]⟩
  have htr4_6 : ∀ x : F, trF 4 (a * x ^ 6) = trF 4 (a ^ 3 * x ^ 3) := by
    intro x
    rw [← trF_two_pow_eq (pow_two_mul_eq_self hcard (a * x ^ 6)) 3]
    congr 1
    calc (a * x ^ 6) ^ (2 ^ 3)
        = a ^ 5 * a ^ 3 * x ^ (15 * 3 + 3) := by ring
      _ = a ^ 3 * x ^ 3 := by rw [ha5, one_mul, hpow15 x 3 3 (by decide)]
  have htr4_12 : ∀ x : F, trF 4 (a * x ^ 12) = trF 4 (a ^ 4 * x ^ 3) := by
    intro x
    rw [← trF_two_pow_eq (pow_two_mul_eq_self hcard (a * x ^ 12)) 2]
    congr 1
    calc (a * x ^ 12) ^ (2 ^ 2)
        = a ^ 4 * x ^ (15 * 3 + 3) := by ring
      _ = a ^ 4 * x ^ 3 := by rw [hpow15 x 3 3 (by decide)]
  have htr4_9 : ∀ x : F, trF 4 (a * x ^ 9) = trF 4 (a ^ 2 * x ^ 3) := by
    intro x
    rw [← trF_two_pow_eq (pow_two_mul_eq_self hcard (a * x ^ 9)) 1]
    congr 1
    calc (a * x ^ 9) ^ (2 ^ 1)
        = a ^ 2 * x ^ (15 * 1 + 3) := by ring
      _ = a ^ 2 * x ^ 3 := by rw [hpow15 x 1 3 (by decide)]
  have htr2_10 : ∀ x : F, trF 2 (b * x ^ 10) = trF 2 (b ^ 2 * x ^ 5) := by
    intro x
    have hpow4 : (b * x ^ 10) ^ (2 ^ 2) = b * x ^ 10 := by
      by_cases hx : x = 0
      · subst hx; simp
      · have hx15 : x ^ 15 = 1 := pow_two_mul_sub_one_eq_one hcard hx
        calc (b * x ^ 10) ^ (2 ^ 2)
            = b ^ 3 * b * (x ^ 15) ^ 2 * x ^ 10 := by ring
          _ = b * x ^ 10 := by rw [hb.2, hx15]; ring
    rw [← trF_two_pow_eq hpow4 1]
    congr 1
    calc (b * x ^ 10) ^ (2 ^ 1)
        = b ^ 2 * x ^ (15 * 1 + 5) := by ring
      _ = b ^ 2 * x ^ 5 := by rw [hpow15 x 1 5 (by decide)]
  have ha2_5 : (a ^ 2) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ha5, one_pow]
  have ha3_5 : (a ^ 3) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ha5, one_pow]
  have ha4_5 : (a ^ 4) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ha5, one_pow]
  interval_cases r
  · -- r = 1
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 a b := by
      ext x; simp [powerComp, mesnagerFn, hpow_k x]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha5 hb
  · -- r = 2
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 (a ^ 3) (b ^ 2) := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a ^ 3 * x ^ 3) + trF 2 (b ^ 2 * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul, htr4_6 x, htr2_10 x]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha3_5 hb_sq_f4
  · exfalso; exact absurd hr_cop (by decide)
  · -- r = 4
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 (a ^ 4) b := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a ^ 4 * x ^ 3) + trF 2 (b * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul, show 4 * 5 = 15 * 1 + 5 from rfl,
        hpow15 x 1 5 (by decide), htr4_12 x]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha4_5 hb
  · exfalso; exact absurd hr_cop (by decide)
  · exfalso; exact absurd hr_cop (by decide)
  · -- r = 7
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 (a ^ 3) b := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a ^ 3 * x ^ 3) + trF 2 (b * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul,
        show 7 * 3 = 15 * 1 + 6 from rfl, hpow15 x 1 6 (by decide), htr4_6 x,
        show 7 * 5 = 15 * 2 + 5 from rfl, hpow15 x 2 5 (by decide)]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha3_5 hb
  · -- r = 8
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 (a ^ 2) (b ^ 2) := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a ^ 2 * x ^ 3) + trF 2 (b ^ 2 * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul,
        show 8 * 3 = 15 * 1 + 9 from rfl, hpow15 x 1 9 (by decide), htr4_9 x,
        show 8 * 5 = 15 * 2 + 10 from rfl, hpow15 x 2 10 (by decide), htr2_10 x]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha2_5 hb_sq_f4
  · exfalso; exact absurd hr_cop (by decide)
  · exfalso; exact absurd hr_cop (by decide)
  · -- r = 11
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 a (b ^ 2) := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a * x ^ 3) + trF 2 (b ^ 2 * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul,
        show 11 * 3 = 15 * 2 + 3 from rfl, hpow15 x 2 3 (by decide),
        show 11 * 5 = 15 * 3 + 10 from rfl, hpow15 x 3 10 (by decide), htr2_10 x]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha5 hb_sq_f4
  · exfalso; exact absurd hr_cop (by decide)
  · -- r = 13
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 (a ^ 2) b := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a ^ 2 * x ^ 3) + trF 2 (b * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul,
        show 13 * 3 = 15 * 2 + 9 from rfl, hpow15 x 2 9 (by decide), htr4_9 x,
        show 13 * 5 = 15 * 4 + 5 from rfl, hpow15 x 4 5 (by decide)]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha2_5 hb
  · -- r = 14
    have heq : powerComp (mesnagerFn 2 a b) k = mesnagerFn 2 (a ^ 4) (b ^ 2) := by
      ext x
      change trF 4 (a * (x ^ k) ^ 3) + trF 2 (b * (x ^ k) ^ 5) =
        trF 4 (a ^ 4 * x ^ 3) + trF 2 (b ^ 2 * x ^ 5)
      rw [hpow_k x, ← pow_mul, ← pow_mul,
        show 14 * 3 = 15 * 2 + 12 from rfl, hpow15 x 2 12 (by decide), htr4_12 x,
        show 14 * 5 = 15 * 4 + 10 from rfl, hpow15 x 4 10 (by decide), htr2_10 x]
    rw [heq]; exact isBent_mesnagerFn_two hcard ha4_5 hb_sq_f4

end ExceptionMEqTwo

/-! ## Section 7: Complete Resolution & Dichotomy of Tang et al.'s Section 4 Open Question -/

/-- **Main Theorem 1 (`tang_section4_conjecture_even_ge_four` — Affirmative Proof of Tang et al.'s
Conjecture for ALL Even `m ≥ 4`):**
For every even integer `m ≥ 4`, every finite field `F` of cardinality `2^(2m)`, and every pair
`(a, b) ∈ F^* × F_4^*` satisfying `K_m(a^{2^m + 1}) = 4` (Theorem 1 of `arXiv:2109.13421v1`),
the bent function `f_{a,b} = mesnagerFn m a b` is **NOT** hyper-bent. -/
theorem tang_section4_conjecture_even_ge_four
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm_ge4 : 4 ≤ m) (hm_even : Even m)
    (hcard : Fintype.card F = 2 ^ (2 * m))
    {a b : F} (ha : a ≠ 0) (hb : IsInF4Star b)
    (_hK : kloostermanSum m (a ^ (2 ^ m + 1)) = 4) :
    ¬ IsHyperBent m (mesnagerFn m a b) :=
  (mesnagerFn_not_hyperBent_of_even_ge_four F hm_ge4 hm_even hcard ha hb).2

/-- **Main Theorem 2 (`tang_section4_hyperBent_dichotomy` — Complete All-Even-`m` Dichotomy):**
Across **all** even positive integers `m` (`1 ≤ m`, `Even m`), for any finite field `F` with
`|F| = 2^(2m)` and any pair `(a, b) ∈ F^* × F_4^*` satisfying `K_m(a^{2^m + 1}) = 4`,
Mesnager's function `f_{a,b} = mesnagerFn m a b` is hyper-bent **if and only if `m = 2`**. -/
theorem tang_section4_hyperBent_dichotomy
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm_pos : 1 ≤ m) (hm_even : Even m)
    (hcard : Fintype.card F = 2 ^ (2 * m))
    {a b : F} (ha : a ≠ 0) (hb : IsInF4Star b)
    (hK : kloostermanSum m (a ^ (2 ^ m + 1)) = 4) :
    IsHyperBent m (mesnagerFn m a b) ↔ m = 2 := by
  constructor
  · intro hhb
    rcases hm_even with ⟨r, rfl⟩
    by_contra hm_ne2
    have hm_ge4 : 4 ≤ r + r := by omega
    exact (mesnagerFn_not_hyperBent_of_even_ge_four F hm_ge4 ⟨r, rfl⟩ hcard ha hb).2 hhb
  · rintro rfl
    exact (mesnagerFn_two_hyperBent_of_kloosterman_eq_four hcard ha hb hK).2

/-- Concrete non-vacuity and dichotomy instantiated directly over Mathlib's canonical
`GaloisField 2 (2 * m)`:
1. At `m = 2` (`GaloisField 2 4`), there exist `a ≠ 0` and `b ∈ F_4^*` with `K_2(a^5) = 4`,
   and `mesnagerFn 2 a b` is both bent and hyper-bent.
2. For every even `m ≥ 4` (`GaloisField 2 (2 * m)`), `F_4^*` is nonempty (including `b ≠ 1`)
   and for **every** `a ≠ 0` and `b ∈ F_4^*`, `mesnagerFn m a b` is **not** hyper-bent. -/
theorem tang_section4_galoisField_dichotomy :
    (letI : Fintype (GaloisField 2 (2 * 2)) := Fintype.ofFinite _
     letI : DecidableEq (GaloisField 2 (2 * 2)) := Classical.decEq _
     ∃ a b : GaloisField 2 (2 * 2),
       a ≠ 0 ∧ IsInF4Star b ∧ kloostermanSum 2 (a ^ (2 ^ 2 + 1)) = 4 ∧
       IsBent 2 (mesnagerFn 2 a b) ∧ IsHyperBent 2 (mesnagerFn 2 a b)) ∧
    (∀ m : ℕ, 4 ≤ m → Even m →
      letI : Fintype (GaloisField 2 (2 * m)) := Fintype.ofFinite _
      letI : DecidableEq (GaloisField 2 (2 * m)) := Classical.decEq _
      (∃ b : GaloisField 2 (2 * m), IsInF4Star b ∧ b ≠ 1) ∧
      (∀ a b : GaloisField 2 (2 * m), a ≠ 0 → IsInF4Star b →
        ¬ IsHyperBent m (mesnagerFn m a b))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · let : Fintype (GaloisField 2 (2 * 2)) := Fintype.ofFinite _
    let : DecidableEq (GaloisField 2 (2 * 2)) := Classical.decEq _
    have hcard4 : Fintype.card (GaloisField 2 (2 * 2)) = 2 ^ (2 * 2) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 (2 * 2) (by decide : 2 * 2 ≠ 0)
    rcases exists_gen_f4Star hcard4 with ⟨b₀, hb₀_ne0, _, hb₀_pow3, _, _⟩
    have hK1 : kloostermanSum 2 ((1 : GaloisField 2 (2 * 2)) ^ (2 ^ 2 + 1)) = 4 :=
      (kloostermanSum_two_eq_four_iff hcard4 one_ne_zero).2 (one_pow 5)
    have hbh := mesnagerFn_two_hyperBent_of_kloosterman_eq_four hcard4 one_ne_zero
      ⟨hb₀_ne0, hb₀_pow3⟩ hK1
    exact ⟨1, b₀, one_ne_zero, ⟨hb₀_ne0, hb₀_pow3⟩, hK1, hbh.1, hbh.2⟩
  · intro m hm_ge4 hm_even
    let : Fintype (GaloisField 2 (2 * m)) := Fintype.ofFinite _
    let : DecidableEq (GaloisField 2 (2 * m)) := Classical.decEq _
    have hcard : Fintype.card (GaloisField 2 (2 * m)) = 2 ^ (2 * m) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 (2 * m) (by omega : 2 * m ≠ 0)
    refine ⟨?_, fun a b ha hb =>
      (mesnagerFn_not_hyperBent_of_even_ge_four _ hm_ge4 hm_even hcard ha hb).2⟩
    let q3 := (2 ^ (2 * m) - 1) / 3
    have h2m_ge : 256 ≤ 2 ^ (2 * m) := by
      calc 256 = 2 ^ 8 := rfl
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3_dvd : 3 ∣ 2 ^ (2 * m) - 1 := by
      have : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; rfl
      rw [this]; exact three_dvd_four_pow_sub_one m
    have hnot_q3 : ¬ (Fintype.card (GaloisField 2 (2 * m)) - 1 ∣ q3) := by
      rw [hcard]
      intro hdvd
      have hle := Nat.le_of_dvd (by dsimp only [q3]; omega) hdvd
      dsimp only [q3] at hle
      omega
    have hex_u : ∃ u : (GaloisField 2 (2 * m))ˣ, u ^ q3 ≠ 1 := by
      by_contra hall; simp only [not_exists, not_not] at hall
      exact hnot_q3 ((FiniteField.forall_pow_eq_one_iff _ q3).1 hall)
    rcases hex_u with ⟨u, hu⟩
    let b : GaloisField 2 (2 * m) := (u ^ q3 : (GaloisField 2 (2 * m))ˣ)
    refine ⟨b, ⟨Units.ne_zero _, ?_⟩, ?_⟩
    · dsimp only [b]
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel h3_dvd]
      have hu1 : u ^ (2 ^ (2 * m) - 1) = 1 := by
        have hcu : Fintype.card (GaloisField 2 (2 * m))ˣ = 2 ^ (2 * m) - 1 := by
          rw [Fintype.card_units, hcard]
        simpa [hcu] using pow_card_eq_one (x := u)
      rw [hu1, Units.val_one]
    · intro h1; apply hu; apply Units.ext; exact h1

end ARXC30043


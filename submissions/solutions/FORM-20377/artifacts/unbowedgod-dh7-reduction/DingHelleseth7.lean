import Mathlib

/-!
# Ding and Helleseth's seventh open problem on optimal ternary cyclic codes

Ding and Helleseth (IEEE Trans. Inf. Theory 59 (2013), Open Problem 7.13; the subject of the source paper
of FORM-20377) ask: let `e = 3^h + 5` with `0 ≤ h ≤ m - 1` and let `m ≥ 5` be prime. Does the ternary cyclic
code `C(1,e)` have parameters `[3^m - 1, 3^m - 1 - 2m, 4]` for all `h`?

* `affirmative_low`: no nonzero codeword of weight at most 3 when `m > 3^h + 5`;
* `affirmative_high`: the same when `m > 5 * 3^(m-h) + 1`;
* `counterexample`: for `(m, h) = (19, 11)` there is a codeword of weight 3, for every choice of the field
  and of the primitive element (Ding and Helleseth checked the primes up to 17 by computer);
* `openProblem_false`: hence the answer to the question as posed is negative.

That the general answer is negative was already announced in the source paper (Ye and Liao, 2023).
-/

open Polynomial

namespace DingHelleseth

universe u

/-! ## The code -/

/-- Codewords of `C(1,e)`: ternary words `c` of length `3^m - 1` with `∑ c i α^i = ∑ c i α^(e i) = 0`. -/
def Code (m e : ℕ) {K : Type u} [Field K] [Algebra (ZMod 3) K] (α : K) :
    Set (Fin (3 ^ m - 1) → ZMod 3) :=
  {c | ∑ i, algebraMap (ZMod 3) K (c i) * α ^ (i : ℕ) = 0 ∧
    ∑ i, algebraMap (ZMod 3) K (c i) * α ^ (e * (i : ℕ)) = 0}

/-- minimum distance at least 4. -/
def DistFour (m e : ℕ) {K : Type u} [Field K] [Algebra (ZMod 3) K] (α : K) : Prop :=
  ∀ c ∈ Code m e α, c ≠ 0 → 4 ≤ hammingNorm c

/-- `α` is a primitive element. -/
def Primitive {K : Type u} [Field K] (α : K) : Prop := ∀ y : K, y ≠ 0 → ∃ k : ℕ, α ^ k = y

/-- Consequence of a positive answer to Open Problem 7.13: the minimum distance is never below 4. -/
def OpenProblem713 : Prop :=
  ∀ m : ℕ, m.Prime → 5 ≤ m → ∀ h : ℕ, h ≤ m - 1 →
    ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K], Fintype.card K = 3 ^ m →
      ∀ α : K, Primitive α → DistFour m (3 ^ h + 5) α

/-! ## Polynomial certificates over `ZMod 3` as lists of naturals -/

noncomputable def toPoly : List ℕ → (ZMod 3)[X]
  | [] => 0
  | a :: l => C (a : ZMod 3) + X * toPoly l

def add : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: l' => (a + b) % 3 :: add l l'

def smul (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => (c * a) % 3 :: smul c l

def mul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l, l' => add (smul a l') (0 :: mul l l')

/-- `p(X) ↦ p(X^3)`. -/
def spread : List ℕ → List ℕ
  | [] => []
  | a :: l => a :: 0 :: 0 :: spread l

def shift : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => 0 :: shift k l

def isZero : List ℕ → Bool
  | [] => true
  | a :: l => a % 3 == 0 && isZero l

def eqv : List ℕ → List ℕ → Bool
  | [], l => isZero l
  | a :: l, [] => a % 3 == 0 && isZero l
  | a :: l, b :: l' => a % 3 == b % 3 && eqv l l'

theorem cast_mod (a : ℕ) : ((a % 3 : ℕ) : ZMod 3) = a := ZMod.natCast_mod a 3

theorem toPoly_add (l l' : List ℕ) : toPoly (add l l') = toPoly l + toPoly l' := by
  induction l generalizing l' with
  | nil => simp [add, toPoly]
  | cons a l ih =>
    cases l' with
    | nil => simp [add, toPoly]
    | cons b l' =>
      simp only [add, toPoly, ih, cast_mod, Nat.cast_add, C_add]; ring

theorem toPoly_smul (c : ℕ) (l : List ℕ) : toPoly (smul c l) = C (c : ZMod 3) * toPoly l := by
  induction l with
  | nil => simp [smul, toPoly]
  | cons a l ih => simp only [smul, toPoly, ih, cast_mod, Nat.cast_mul, C_mul]; ring

theorem toPoly_mul (l l' : List ℕ) : toPoly (mul l l') = toPoly l * toPoly l' := by
  induction l with
  | nil => simp [mul, toPoly]
  | cons a l ih => simp only [mul, toPoly_add, toPoly_smul, toPoly, ih, Nat.cast_zero, C_0]; ring

theorem toPoly_shift (k : ℕ) (l : List ℕ) : toPoly (shift k l) = X ^ k * toPoly l := by
  induction k with
  | zero => simp [shift]
  | succ k ih => simp only [shift, toPoly, ih, Nat.cast_zero, C_0]; ring

theorem toPoly_spread (l : List ℕ) : toPoly (spread l) = toPoly l ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  induction l with
  | nil => simp [spread, toPoly]
  | cons a l ih =>
    simp only [spread, toPoly, ih, Nat.cast_zero, C_0]
    rw [add_pow_char, mul_pow, ← C_pow, ZMod.pow_card]
    ring

theorem toPoly_isZero (l : List ℕ) (h : isZero l = true) : toPoly l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
    have hb : ((a : ℕ) : ZMod 3) = 0 := by rw [← cast_mod, h.1, Nat.cast_zero]
    simp only [toPoly, hb, C_0, zero_add, ih h.2, mul_zero]

theorem toPoly_eq_of_eqv (l l' : List ℕ) (h : eqv l l' = true) : toPoly l = toPoly l' := by
  induction l generalizing l' with
  | nil =>
    rw [eqv] at h
    rw [toPoly_isZero l' h, toPoly]
  | cons a l ih =>
    cases l' with
    | nil =>
      simp only [eqv, Bool.and_eq_true, beq_iff_eq] at h
      have hb : ((a : ℕ) : ZMod 3) = 0 := by rw [← cast_mod, h.1, Nat.cast_zero]
      simp only [toPoly, hb, C_0, zero_add, toPoly_isZero l h.2, mul_zero]
    | cons b l' =>
      simp only [eqv, Bool.and_eq_true, beq_iff_eq] at h
      have hb : ((a : ℕ) : ZMod 3) = b := by rw [← cast_mod a, h.1, cast_mod]
      simp only [toPoly, hb, ih l' h.2]

/-- Checks `g^3 = g' + f q` along a chain of pairs `(g', q)`. -/
def chain (f : List ℕ) : List ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | g, (g', q) :: rest => eqv (spread g) (add g' (mul f q)) && chain f g' rest

def lastOf : List ℕ → List (List ℕ × List ℕ) → List ℕ
  | g, [] => g
  | _, (g', _) :: rest => lastOf g' rest

theorem chain_sound (f : List ℕ) (cert : List (List ℕ × List ℕ)) (g : List ℕ)
    (h : chain f g cert = true) :
    toPoly f ∣ toPoly g ^ 3 ^ cert.length - toPoly (lastOf g cert) := by
  induction cert generalizing g with
  | nil => simp [lastOf]
  | cons p rest ih =>
    obtain ⟨g', q⟩ := p
    simp only [chain, Bool.and_eq_true] at h
    have h1 := toPoly_eq_of_eqv _ _ h.1
    rw [toPoly_spread, toPoly_add, toPoly_mul] at h1
    have h2 := ih g' h.2
    have h3 : toPoly f ∣ (toPoly g ^ 3) ^ 3 ^ rest.length - toPoly g' ^ 3 ^ rest.length :=
      dvd_trans ⟨toPoly q, by rw [h1]; ring⟩ (sub_dvd_pow_sub_pow _ _ _)
    rw [List.length_cons, lastOf, pow_succ' 3 rest.length, pow_mul]
    have := dvd_add h3 h2
    rwa [sub_add_sub_cancel] at this

/-! ## The polynomial of degree 19 -/

/-- An irreducible polynomial of degree 19, as a coefficient list (constant term first). Irreducibility is
not used; the certificates show that it divides `X^(3^19) - X`. -/
def f19 : List ℕ :=
  [1, 0, 0, 0, 2, 2, 2, 1, 2, 1, 2, 0, 0, 1, 0, 1, 1, 2, 0, 1]

/-- Frobenius chain: the pairs `(X^(3^i) mod f19, quotient)` for `i = 1, ..., 19`. -/
def cert : List (List ℕ × List ℕ) := [
    ([0, 0, 0, 1], []),
    ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1], []),
    ([0, 1, 1, 2, 0, 0, 0, 2, 0, 0, 2, 1, 1, 0, 1, 1, 2, 1, 1], [0, 2, 2, 1, 0, 2, 1, 0, 1]),
    ([0, 1, 2, 2, 2, 2, 0, 2, 0, 2, 1, 1, 2, 1, 0, 1, 0, 2, 1], [0, 2, 1, 2, 1, 0, 1, 0, 2, 1, 1,
    2, 1, 2, 1, 2, 2, 0, 2, 0, 2, 2, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1]),
    ([0, 0, 2, 1, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 1, 2, 1, 1, 1], [0, 0, 1, 0, 0, 1, 1, 1, 2, 0, 1,
    0, 0, 1, 1, 2, 2, 0, 2, 0, 0, 1, 1, 2, 1, 2, 0, 2, 2, 0, 0, 0, 1, 1, 0, 1]),
    ([2, 2, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 1, 2, 1], [1, 1, 2, 2, 1, 2, 0, 2, 2, 0, 0,
    0, 0, 2, 1, 0, 1, 0, 1, 1, 2, 0, 2, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1]),
    ([0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 2, 0, 1], [2, 0, 0, 2, 0, 2, 2, 0, 1, 2, 1,
    0, 2, 1, 1, 0, 1, 2, 2, 1, 1, 1, 0, 1, 2, 2, 2, 0, 2, 1, 0, 0, 1, 1, 0, 1]),
    ([1, 0, 1, 2, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0, 1, 1], [2, 0, 2, 1, 1, 0, 2, 0, 0, 0, 1, 1,
    2, 2, 1, 2, 2, 2, 0, 2, 2, 0, 0, 2, 2, 1, 2, 2, 2, 1, 1, 0, 2, 1, 0, 1]),
    ([0, 0, 0, 1, 2, 2, 2, 1, 2, 0, 2, 0, 1, 1, 1, 2, 1, 0, 2], [1, 0, 0, 2, 2, 2, 0, 0, 0, 1, 1,
    2, 1, 1, 1, 2, 2, 0, 0, 0, 2, 0, 0, 0, 1, 2, 1, 2, 0, 0, 1, 0, 1]),
    ([1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2], [2, 2, 2, 2, 2, 1, 2, 0, 2, 1, 0,
    0, 2, 0, 1, 2, 2, 0, 1, 2, 1, 0, 0, 0, 0, 2, 0, 1, 1, 2, 2, 0, 1, 2, 0, 2]),
    ([0, 0, 2, 1, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1], [1, 0, 1, 0, 1, 1, 1, 2, 2, 2, 1, 2, 2,
    2, 0, 2, 2, 0, 2, 0, 2, 0, 1, 2, 0, 2, 2, 0, 1, 1, 2, 0, 1, 2, 0, 2]),
    ([2, 1, 2, 1, 1, 1, 2, 0, 0, 0, 0, 1, 2, 0, 1, 1, 2, 1], [1, 2, 1, 2, 0, 2, 1, 1, 2, 2, 1, 0,
    2, 1, 0, 0, 2, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 1, 0, 1]),
    ([0, 2, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1], [2, 1, 1, 1, 1, 0, 1, 1, 1, 2, 0, 1, 2, 1, 2,
    0, 1, 2, 1, 0, 1, 2, 2, 2, 0, 2, 1, 0, 0, 1, 1, 0, 1]),
    ([0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 1, 0, 2, 1, 1, 0, 2], [0, 1, 0, 2, 2, 1, 0, 2, 2, 1, 2, 0,
    1, 1, 2, 0, 2, 2, 1, 0, 2, 1, 0, 1]),
    ([2, 0, 0, 1, 2, 1, 0, 2, 0, 2, 0, 1, 1, 2, 1], [1, 0, 0, 1, 2, 0, 1, 1, 1, 0, 0, 0, 1, 0, 2,
    1, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 2, 2, 0, 1, 2, 0, 2]),
    ([2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 0, 0, 0, 2, 0, 2], [0, 0, 1, 1, 1, 1, 0, 1, 2, 1, 0, 1,
    2, 2, 2, 0, 2, 1, 0, 0, 1, 1, 0, 1]),
    ([1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 2, 0, 1, 1, 2, 2, 2, 0, 2], [1, 2, 2, 2, 0, 1, 1, 2, 0, 1, 2,
    0, 0, 0, 0, 2, 2, 1, 0, 2, 0, 2, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2]),
    ([1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 2, 1, 2, 0, 1], [0, 0, 2, 0, 0, 2, 0, 1, 1, 1, 0,
    0, 0, 1, 0, 2, 0, 0, 2, 0, 1, 1, 2, 0, 1, 2, 2, 2, 1, 0, 2, 0, 1, 2, 0, 2]),
    ([0, 1], [1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0, 1, 0, 2,
    2, 1, 1, 0, 2, 1, 0, 1])]

/-- `X^(3^11) mod f19`. -/
def g11 : List ℕ := [0, 0, 2, 1, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1, 1]

theorem chain_ok : chain f19 [0, 1] cert = true := by decide +kernel

theorem last_ok : eqv (lastOf [0, 1] cert) [0, 1] = true := by decide +kernel

theorem cert_length : cert.length = 19 := by decide +kernel

theorem chain_ok11 : chain f19 [0, 1] (cert.take 11) = true := by decide +kernel

theorem last_ok11 : eqv (lastOf [0, 1] (cert.take 11)) g11 = true := by decide +kernel

theorem cert_length11 : (cert.take 11).length = 11 := by decide +kernel

theorem equation_ok : eqv (mul [1, 2, 1, 1, 2, 1] (add g11 [1]))
    (add (add (shift 5 g11) [1]) (mul f19 [0, 2])) = true := by decide +kernel

theorem toPoly_X : toPoly [0, 1] = X := by simp [toPoly]

theorem f19_dvd : toPoly f19 ∣ X ^ 3 ^ 19 - X := by
  have h := chain_sound f19 cert [0, 1] chain_ok
  rwa [toPoly_eq_of_eqv _ _ last_ok, cert_length, toPoly_X] at h

theorem f19_dvd11 : toPoly f19 ∣ X ^ 3 ^ 11 - toPoly g11 := by
  have h := chain_sound f19 (cert.take 11) [0, 1] chain_ok11
  rwa [toPoly_eq_of_eqv _ _ last_ok11, cert_length11, toPoly_X] at h

theorem f19_dvd_equation :
    toPoly f19 ∣ (X + 1) ^ 5 * (toPoly g11 + 1) - X ^ 5 * toPoly g11 - 1 := by
  have h := toPoly_eq_of_eqv _ _ equation_ok
  have e2 : ((2 : ℕ) : ZMod 3) = (5 : ZMod 3) := by decide
  have e1 : ((1 : ℕ) : ZMod 3) = (10 : ZMod 3) := by decide
  have c5 : (C (5 : ZMod 3)) = (5 : (ZMod 3)[X]) := map_ofNat C 5
  have c10 : (C (10 : ZMod 3)) = (10 : (ZMod 3)[X]) := map_ofNat C 10
  have t1 : toPoly [1] = 1 := by simp [toPoly]
  have t5 : toPoly [1, 2, 1, 1, 2, 1] = (X + 1) ^ 5 := by
    have u : (10 : (ZMod 3)[X]) = 1 := by rw [← c10, ← C_1]; congr 1
    simp only [toPoly, e2, c5, Nat.cast_one, C_1]
    linear_combination (-(X : (ZMod 3)[X]) ^ 2 - X ^ 3) * u
  rw [toPoly_mul, toPoly_add, toPoly_add, toPoly_add, toPoly_mul, toPoly_shift, t1, t5] at h
  exact ⟨toPoly [0, 2], by linear_combination h⟩

/-! ## From a solution of `(x+1)^e = x^e + 1` to a codeword of weight 3 -/

section Field

variable {K : Type u} [Field K] [Algebra (ZMod 3) K]

theorem three_eq_zero : (3 : K) = 0 := by
  have h : algebraMap (ZMod 3) K 3 = 3 := map_ofNat (algebraMap (ZMod 3) K) 3
  rw [← h, show (3 : ZMod 3) = 0 by decide, map_zero]

theorem zmod3_cases : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = -1 := by decide

theorem add_one_pow_three_pow (x : K) (n : ℕ) : (x + 1) ^ 3 ^ n = x ^ 3 ^ n + 1 := by
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [add_pow_char_pow, one_pow]

theorem one_ne_neg_one : (1 : K) ≠ -1 := by
  intro h
  have h3 := three_eq_zero (K := K)
  have : (1 : K) = 0 := by linear_combination h3 - h
  exact one_ne_zero this

theorem Primitive.ne_zero {α : K} (hα : Primitive α) : α ≠ 0 := by
  rintro rfl
  obtain ⟨j, hj⟩ := hα (-1) (neg_ne_zero.2 one_ne_zero)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero] at hj; exact one_ne_neg_one hj
  · rw [zero_pow hj0.ne'] at hj; exact neg_ne_zero.2 one_ne_zero hj.symm

theorem exists_index [Fintype K] {m : ℕ} (hc : Fintype.card K = 3 ^ m) (α : K) (hα : Primitive α)
    (y : K) (hy : y ≠ 0) : ∃ i : Fin (3 ^ m - 1), α ^ (i : ℕ) = y := by
  obtain ⟨k, hk⟩ := hα y hy
  have hpos : 0 < 3 ^ m - 1 := by
    have := Fintype.one_lt_card (α := K)
    omega
  have hone : α ^ (3 ^ m - 1) = 1 := by
    rw [← hc]; exact FiniteField.pow_card_sub_one_eq_one α hα.ne_zero
  refine ⟨⟨k % (3 ^ m - 1), Nat.mod_lt _ hpos⟩, ?_⟩
  rw [← hk]
  conv_rhs => rw [← Nat.div_add_mod k (3 ^ m - 1), pow_add, pow_mul, hone, one_pow, one_mul]

theorem weight_three [Fintype K] {m e : ℕ} (hc : Fintype.card K = 3 ^ m) (α : K) (hα : Primitive α)
    (x : K) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ -1) (hx : (x + 1) ^ e = x ^ e + 1) :
    ∃ c ∈ Code m e α, c ≠ 0 ∧ hammingNorm c = 3 := by
  classical
  obtain ⟨a, ha⟩ := exists_index hc α hα (x + 1) (fun h => h2 (eq_neg_of_add_eq_zero_left h))
  obtain ⟨b, hb⟩ := exists_index hc α hα x h0
  obtain ⟨o, ho⟩ := exists_index hc α hα 1 one_ne_zero
  have hab : a ≠ b := by
    rintro rfl
    exact one_ne_zero (add_eq_left.1 (ha.symm.trans hb))
  have hao : a ≠ o := by
    rintro rfl
    exact h0 (add_eq_right.1 (ha.symm.trans ho))
  have hbo : b ≠ o := by
    rintro rfl
    exact h1 (hb.symm.trans ho)
  let c : Fin (3 ^ m - 1) → ZMod 3 := Pi.single a 1 - Pi.single b 1 - Pi.single o 1
  have hca : c a = 1 := by simp [c, hab, hao]
  have hcb : c b = -1 := by simp [c, hab.symm, hbo]
  have hco : c o = -1 := by simp [c, hao.symm, hbo.symm]
  have hcz : ∀ i, i ≠ a → i ≠ b → i ≠ o → c i = 0 := by
    intro i h1 h2 h3; simp [c, h1, h2, h3]
  have hsum : ∀ g : Fin (3 ^ m - 1) → K,
      ∑ i, algebraMap (ZMod 3) K (c i) * g i = g a - g b - g o := by
    intro g
    have : ∀ i, algebraMap (ZMod 3) K (c i) * g i =
        (Pi.single a (g a) : Fin (3 ^ m - 1) → K) i - (Pi.single b (g b) : Fin (3 ^ m - 1) → K) i
          - (Pi.single o (g o) : Fin (3 ^ m - 1) → K) i := by
      intro i
      by_cases hia : i = a
      · subst hia; rw [hca]; simp [hab, hao]
      · by_cases hib : i = b
        · subst hib; rw [hcb]; simp [hab.symm, hbo]
        · by_cases hio : i = o
          · subst hio; rw [hco]; simp [hao.symm, hbo.symm]
          · rw [hcz i hia hib hio]; simp [hia, hib, hio]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
  refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsum fun i => α ^ (i : ℕ), ha, hb, ho]; ring
  · rw [hsum fun i => α ^ (e * (i : ℕ)), mul_comm e, mul_comm e, mul_comm e, pow_mul, pow_mul,
      pow_mul, ha, hb, ho, hx, one_pow]; ring
  · intro h
    have := congrFun h a
    rw [hca, Pi.zero_apply] at this
    exact absurd this (by decide)
  · have : (Finset.univ.filter fun i => c i ≠ 0) = {a, b, o} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hcon
        push Not at hcon
        exact hi (hcz i hcon.1 hcon.2.1 hcon.2.2)
      · rintro (rfl | rfl | rfl)
        · rw [hca]; decide
        · rw [hcb]; decide
        · rw [hco]; decide
    rw [hammingNorm, this, Finset.card_eq_three]
    exact ⟨a, b, o, hab, hao, hbo, rfl⟩

/-- **Counterexample.** For `m = 19` and `h = 11` the code `C(1, 3^h + 5)` has a codeword of weight 3,
for every field with `3^19` elements and every primitive element. -/
theorem counterexample [Fintype K] (hc : Fintype.card K = 3 ^ 19) (α : K) (hα : Primitive α) :
    ∃ c ∈ Code 19 (3 ^ 11 + 5) α, c ≠ 0 ∧ hammingNorm c = 3 := by
  -- a root of `f19`
  have hdeg : (toPoly f19).natDegree ≠ 0 := by
    intro h0
    rw [natDegree_eq_zero] at h0
    obtain ⟨r, hr⟩ := h0
    have hcoef : (toPoly f19).coeff 7 = 1 := by
      simp [f19, toPoly, coeff_X_mul, coeff_C, coeff_add, coeff_one]
    rw [← hr, coeff_C] at hcoef
    simp at hcoef
  have hroot : ∃ z : K, aeval z (toPoly f19) = 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hsp := FiniteField.splits_X_pow_card_sub_X (K := K) (p := 3)
    rw [hc] at hsp
    have hne : (X ^ 3 ^ 19 - X : (ZMod 3)[X]) ≠ 0 := X_pow_sub_X_ne_zero (by norm_num)
    have hne' : map (algebraMap (ZMod 3) K) (X ^ 3 ^ 19 - X) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap (ZMod 3) K).injective).2 hne
    have hsf := Splits.of_dvd hsp hne' (Polynomial.map_dvd (algebraMap (ZMod 3) K) f19_dvd)
    obtain ⟨z, hz⟩ := Splits.exists_eval_eq_zero hsf (by
      rw [degree_map]
      intro h0
      exact hdeg (natDegree_eq_of_degree_eq_some h0))
    exact ⟨z, by rwa [eval_map_algebraMap] at hz⟩
  obtain ⟨x, hx⟩ := hroot
  have hy : x ^ 3 ^ 11 = aeval x (toPoly g11) := by
    obtain ⟨g, hg⟩ := f19_dvd11
    have := congrArg (aeval x) hg
    rw [map_mul, hx, zero_mul, map_sub, map_pow, aeval_X] at this
    exact sub_eq_zero.1 this
  have hN : (x + 1) ^ 5 * (x ^ 3 ^ 11 + 1) - x ^ 5 * x ^ 3 ^ 11 - 1 = 0 := by
    obtain ⟨g, hg⟩ := f19_dvd_equation
    have := congrArg (aeval x) hg
    rw [map_mul, hx, zero_mul] at this
    rw [hy]
    simpa using this
  have h3 := three_eq_zero (K := K)
  have hval : ∀ y : K, y = 0 ∨ y = 1 ∨ y = -1 → aeval y (toPoly f19) ≠ 0 := by
    rintro y (rfl | rfl | rfl) h
    · simp [f19, toPoly] at h
    · simp only [f19, toPoly, map_add, map_mul, aeval_C, aeval_X, map_natCast, map_zero, map_one,
        map_ofNat, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
      exact one_ne_zero (α := K) (by linear_combination h - 6 * h3)
    · simp only [f19, toPoly, map_add, map_mul, aeval_C, aeval_X, map_natCast, map_zero, map_one,
        map_ofNat, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
      exact one_ne_zero (α := K) (by linear_combination h)
  refine weight_three hc α hα x (fun h => hval x (Or.inl h) hx)
    (fun h => hval x (Or.inr (Or.inl h)) hx) (fun h => hval x (Or.inr (Or.inr h)) hx) ?_
  rw [pow_add, pow_add, add_one_pow_three_pow]
  linear_combination hN

end Field

/-- **The answer to Open Problem 7.13 is negative.** -/
theorem openProblem_false : ¬ OpenProblem713 := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let K := GaloisField 3 19
  have : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 3 ^ 19 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 19 (by norm_num)]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hα : Primitive (g : K) := by
    intro y hy
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 y hy)))
    refine ⟨k, ?_⟩
    have := congrArg Units.val hk
    simpa using this
  obtain ⟨c, hcC, hc0, hcw⟩ := counterexample hc (g : K) hα
  have := h 19 (by norm_num) (by norm_num) 11 (by norm_num) K hc (g : K) hα c hcC hc0
  omega

/-! ## Affirmative range -/

section Affirmative

variable {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 3) K]

/-- If `m` is prime and `x` is a root of a nonzero polynomial over `ZMod 3` of degree less than `m`,
then `x` lies in the prime field. -/
theorem mem_prime_field {m : ℕ} (hm : m.Prime) (hc : Fintype.card K = 3 ^ m) (P : (ZMod 3)[X])
    (hP : P ≠ 0) (hd : P.natDegree < m) (x : K) (hx : aeval x P = 0) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hint : IsIntegral (ZMod 3) x := Algebra.IsIntegral.isIntegral x
  have hfin : Module.finrank (ZMod 3) K = m := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 3) (V := K)
    rw [hc, ZMod.card] at h1
    exact (Nat.pow_right_injective (le_refl 2) |> fun _ =>
      Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1).symm
  have hdvd : (minpoly (ZMod 3) x).natDegree ∣ m := by
    rw [← hfin]; exact minpoly.degree_dvd hint
  have hle : (minpoly (ZMod 3) x).natDegree ≤ P.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd _ _ hx) hP
  have hone : (minpoly (ZMod 3) x).natDegree = 1 := by
    rcases (Nat.dvd_prime hm).1 hdvd with h | h
    · exact h
    · omega
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one (ZMod 3) x (by
    rw [degree_eq_natDegree (minpoly.ne_zero hint), hone]; rfl)
  have hcases : a = 0 ∨ a = 1 ∨ a = -1 := zmod3_cases a
  rw [← ha]
  rcases hcases with rfl | rfl | rfl
  · left; simp
  · right; left; simp
  · right; right; simp

/-- `C(1,e)` has minimum distance at least 4 as soon as `e` is even and the two equations of Ding and
Helleseth have only the trivial solutions. -/
theorem dist_of_equations {m e : ℕ} (he : Even e) (he0 : e ≠ 0) (hc : Fintype.card K = 3 ^ m) (α : K)
    (hα : Primitive α) (C2 : ∀ x : K, (x + 1) ^ e + x ^ e + 1 = 0 → x = 1)
    (C3 : ∀ x : K, (x + 1) ^ e = x ^ e + 1 → x = 0) : DistFour m e α := by
  classical
  intro c hcC hc0
  by_contra hlt
  push Not at hlt
  obtain ⟨s1, s2⟩ := hcC
  -- the powers of `α` below `3^m - 1` are distinct and nonzero
  have hcard : 1 < 3 ^ m := by rw [← hc]; exact Fintype.one_lt_card
  have hα0 : α ≠ 0 := hα.ne_zero
  have hne0 : ∀ i : Fin (3 ^ m - 1), α ^ (i : ℕ) ≠ 0 := fun i => pow_ne_zero _ hα0
  have hsurj : Function.Surjective fun i : Fin (3 ^ m - 1) =>
      (⟨α ^ (i : ℕ), hne0 i⟩ : {y : K // y ≠ 0}) := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := exists_index hc α hα y hy
    exact ⟨i, Subtype.ext hi⟩
  have hcardeq : Fintype.card (Fin (3 ^ m - 1)) = Fintype.card {y : K // y ≠ 0} := by
    simp [hc]
  have hbij := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, hcardeq⟩
  have hinj : ∀ i j : Fin (3 ^ m - 1), α ^ (i : ℕ) = α ^ (j : ℕ) → i = j := fun i j h =>
    hbij.1 (Subtype.ext h)
  set S := Finset.univ.filter fun i => c i ≠ 0 with hS
  have hScard : S.card < 4 := hlt
  have r1 : ∑ i ∈ S, algebraMap (ZMod 3) K (c i) * α ^ (i : ℕ) = 0 := by
    rw [← s1]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have : c i = 0 := by by_contra h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [this, map_zero, zero_mul]
  have r2 : ∑ i ∈ S, algebraMap (ZMod 3) K (c i) * α ^ (e * (i : ℕ)) = 0 := by
    rw [← s2]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have : c i = 0 := by by_contra h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [this, map_zero, zero_mul]
  have hval : ∀ i ∈ S, algebraMap (ZMod 3) K (c i) = 1 ∨ algebraMap (ZMod 3) K (c i) = -1 := by
    intro i hi
    have hi0 : c i ≠ 0 := (Finset.mem_filter.1 hi).2
    have : c i = 1 ∨ c i = -1 := by
      exact (by decide : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = -1) _ hi0
    rcases this with h | h <;> rw [h] <;> simp
  -- signed values `y i = c i α^i`, with `(y i)^e = α^(e i)`
  let y : Fin (3 ^ m - 1) → K := fun i => algebraMap (ZMod 3) K (c i) * α ^ (i : ℕ)
  let s : Fin (3 ^ m - 1) → K := fun i => algebraMap (ZMod 3) K (c i)
  have hy0 : ∀ i ∈ S, y i ≠ 0 := by
    intro i hi
    rcases hval i hi with h | h
    · simp only [y, h, one_mul]; exact hne0 i
    · simp only [y, h, neg_one_mul]; exact neg_ne_zero.2 (hne0 i)
  have hye : ∀ i ∈ S, α ^ (e * (i : ℕ)) = y i ^ e := by
    intro i hi
    rcases hval i hi with h | h <;> simp only [y, h]
    · rw [one_mul, mul_comm e, pow_mul]
    · rw [neg_one_mul, he.neg_pow, mul_comm e, pow_mul]
  have hne : S ≠ ∅ := by
    intro h
    refine hc0 (funext fun i => ?_)
    by_contra hi
    have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    rw [h] at this; simp at this
  have key : ∀ u v : K, v ≠ 0 → (u + v) ^ e = u ^ e + v ^ e → u = 0 := by
    intro u v hv h
    have h1 : (u / v + 1) ^ e = (u / v) ^ e + 1 := by
      rw [div_add_one hv, div_pow, div_pow, h, add_div, div_self (pow_ne_zero _ hv)]
    have := C3 _ h1
    rcases div_eq_zero_iff.1 this with h2 | h2
    · exact h2
    · exact absurd h2 hv
  have key2 : ∀ u v : K, v ≠ 0 → (u + v) ^ e + u ^ e + v ^ e = 0 → u = v := by
    intro u v hv h
    have h1 : (u / v + 1) ^ e + (u / v) ^ e + 1 = 0 := by
      rw [div_add_one hv, div_pow, div_pow, ← add_div, div_add_one (pow_ne_zero _ hv), h, zero_div]
    have := C2 _ h1
    rwa [div_eq_one_iff_eq hv] at this
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    omega
  have h3 := three_eq_zero (K := K)
  rcases hcases with hk | hk | hk
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hk
    rw [ha, Finset.sum_singleton] at r1
    exact hy0 a (by rw [ha]; simp) r1
  · obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.1 hk
    have haS : a ∈ S := by rw [hT]; simp
    have hbS : b ∈ S := by rw [hT]; simp
    rw [hT, Finset.sum_pair hab] at r1 r2
    rw [hye a haS, hye b hbS] at r2
    have r1' : y a = - y b := eq_neg_of_add_eq_zero_left r1
    rw [r1', he.neg_pow] at r2
    have hpe : y b ^ e ≠ 0 := pow_ne_zero _ (hy0 b hbS)
    rcases hval a haS with ha | ha <;> rcases hval b hbS with hb | hb <;> rw [ha, hb] at r2
    · exact one_ne_neg_one (K := K) (mul_right_cancel₀ hpe (by linear_combination r2))
    · refine hab (hinj a b ?_)
      simpa [y, ha, hb] using r1'
    · refine hab (hinj a b ?_)
      simpa [y, ha, hb] using r1'
    · exact one_ne_neg_one (K := K) (mul_right_cancel₀ hpe (by linear_combination -r2))
  · obtain ⟨a, b, d, hab, had, hbd, hT⟩ := Finset.card_eq_three.1 hk
    have haS : a ∈ S := by rw [hT]; simp
    have hbS : b ∈ S := by rw [hT]; simp
    have hdS : d ∈ S := by rw [hT]; simp
    rw [hT, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at r1 r2
    rw [hye a haS, hye b hbS, hye d hdS] at r2
    have r1' : y a + (y b + y d) = 0 := r1
    have sb : y b = -(y a + y d) := by linear_combination r1'
    have sa : y a = -(y b + y d) := by linear_combination r1'
    have sd : y d = -(y a + y b) := by linear_combination r1'
    have ea : y a ^ e = (y b + y d) ^ e := by rw [sa, he.neg_pow]
    have eb : y b ^ e = (y a + y d) ^ e := by rw [sb, he.neg_pow]
    have ed : y d ^ e = (y a + y b) ^ e := by rw [sd, he.neg_pow]
    have allsame : y b = y d → y a = y b := by
      intro h
      rw [sa, ← h]; linear_combination (-(y b)) * h3
    rcases hval a haS with ha | ha <;> rcases hval b hbS with hb | hb <;>
      rcases hval d hdS with hd | hd <;> rw [ha, hb, hd] at r2
    · have := key2 (y b) (y d) (hy0 d hdS) (by rw [← ea]; linear_combination r2)
      exact hbd (hinj b d (by simpa [y, hb, hd] using this))
    · exact hy0 a haS (key (y a) (y b) (hy0 b hbS) (by rw [← ed]; linear_combination -r2))
    · exact hy0 a haS (key (y a) (y d) (hy0 d hdS) (by rw [← eb]; linear_combination -r2))
    · exact hy0 b hbS (key (y b) (y d) (hy0 d hdS) (by rw [← ea]; linear_combination r2))
    · exact hy0 b hbS (key (y b) (y d) (hy0 d hdS) (by rw [← ea]; linear_combination -r2))
    · exact hy0 a haS (key (y a) (y d) (hy0 d hdS) (by rw [← eb]; linear_combination r2))
    · exact hy0 a haS (key (y a) (y b) (hy0 b hbS) (by rw [← ed]; linear_combination r2))
    · have := key2 (y b) (y d) (hy0 d hdS) (by rw [← ea]; linear_combination -r2)
      exact hbd (hinj b d (by simpa [y, hb, hd] using this))

/-- shared end of the two affirmative theorems. -/
theorem dist_of_prime_field {m e : ℕ} (he : Even e) (he0 : e ≠ 0) (hc : Fintype.card K = 3 ^ m)
    (α : K) (hα : Primitive α)
    (H2 : ∀ x : K, (x + 1) ^ e + x ^ e + 1 = 0 → x = 0 ∨ x = 1 ∨ x = -1)
    (H3 : ∀ x : K, (x + 1) ^ e = x ^ e + 1 → x = 0 ∨ x = 1 ∨ x = -1) : DistFour m e α := by
  have h3 := three_eq_zero (K := K)
  have h2 : (2 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h3 - h)
  have e2 : (1 + 1 : K) ^ e = 1 := by
    rw [show (1 + 1 : K) = -1 by linear_combination h3, he.neg_one_pow]
  refine dist_of_equations he he0 hc α hα (fun x hx => ?_) (fun x hx => ?_)
  · rcases H2 x hx with rfl | rfl | rfl
    · rw [zero_add, one_pow, zero_pow he0] at hx
      exact absurd (by linear_combination hx) h2
    · rfl
    · rw [neg_add_cancel, zero_pow he0, he.neg_one_pow] at hx
      exact absurd (by linear_combination hx) h2
  · rcases H3 x hx with rfl | rfl | rfl
    · rfl
    · rw [e2, one_pow] at hx
      exact absurd (by linear_combination -hx) (one_ne_zero (α := K))
    · rw [neg_add_cancel, zero_pow he0, he.neg_one_pow] at hx
      exact absurd (by linear_combination -hx) h2

theorem even_exp (h : ℕ) : Even (3 ^ h + 5) :=
  Odd.add_odd (Odd.pow (by decide)) (by decide)

/-- **Affirmative range, small `h`.** If `m` is prime and `m > 3^h + 5`, then `C(1, 3^h + 5)` has
minimum distance at least 4. -/
theorem affirmative_low {m h : ℕ} (hm : m.Prime) (hlt : 3 ^ h + 5 < m)
    (hc : Fintype.card K = 3 ^ m) (α : K) (hα : Primitive α) : DistFour m (3 ^ h + 5) α := by
  have heven := even_exp h
  have he0 : 3 ^ h + 5 ≠ 0 := Nat.succ_ne_zero _
  generalize 3 ^ h + 5 = e at heven he0 hlt ⊢
  refine dist_of_prime_field heven he0 hc α hα (fun x hx => ?_) (fun x hx => ?_)
  · refine mem_prime_field hm hc ((X + 1) ^ e + X ^ e + 1) ?_ ?_ x (by simpa using hx)
    · intro h
      have := congrArg (eval 0) h
      simp [he0] at this
      exact absurd this (by decide)
    · refine lt_of_le_of_lt ?_ hlt
      compute_degree
  · refine mem_prime_field hm hc ((X + 1) ^ e - X ^ e - 1) ?_ ?_ x (by
      simp only [map_sub, map_pow, map_add, aeval_X, map_one, hx]; ring)
    · intro h
      have := congrArg (eval 1) h
      rw [show (eval 1 ((X + 1) ^ e - X ^ e - 1) : ZMod 3) = (1 + 1) ^ e - 1 ^ e - 1 by simp,
        show (1 + 1 : ZMod 3) = -1 by decide, heven.neg_one_pow, one_pow, eval_zero] at this
      exact absurd this (by decide)
    · refine lt_of_le_of_lt ?_ hlt
      compute_degree

/-- **Affirmative range, large `h`.** If `m` is prime, `m = h + k` and `m > 5 * 3^k + 1`, then
`C(1, 3^h + 5)` has minimum distance at least 4. -/
theorem affirmative_high {m h k : ℕ} (hm : m.Prime) (hmk : m = h + k) (hlt : 5 * 3 ^ k + 1 < m)
    (hc : Fintype.card K = 3 ^ m) (α : K) (hα : Primitive α) : DistFour m (3 ^ h + 5) α := by
  set q := 3 ^ k with hq
  have hq0 : q ≠ 0 := by positivity
  have hback : ∀ x : K, (x ^ 3 ^ h) ^ q = x := by
    intro x
    rw [← pow_mul, hq, ← pow_add, ← hmk, ← hc]
    exact FiniteField.pow_card x
  have heven := even_exp h
  have hpow : ∀ x : K, x ^ (3 ^ h + 5) = x ^ 3 ^ h * ((x ^ 3 ^ h) ^ q) ^ 5 := by
    intro x; rw [pow_add, hback]
  have hpow1 : ∀ x : K, (x + 1) ^ (3 ^ h + 5) = (x ^ 3 ^ h + 1) * ((x ^ 3 ^ h) ^ q + 1) ^ 5 := by
    intro x; rw [pow_add, hback, add_one_pow_three_pow]
  have hlift : ∀ x : K, (x ^ 3 ^ h = 0 ∨ x ^ 3 ^ h = 1 ∨ x ^ 3 ^ h = -1) →
      x = 0 ∨ x = 1 ∨ x = -1 := by
    intro x hx
    rw [← hback x]
    rcases hx with hx | hx | hx <;> rw [hx]
    · left; exact zero_pow hq0
    · right; left; exact one_pow q
    · right; right; exact Odd.neg_one_pow (Odd.pow (by decide))
  refine dist_of_prime_field (even_exp h) (Nat.succ_ne_zero _) hc α hα (fun x hx => hlift x ?_)
    (fun x hx => hlift x ?_)
  · rw [hpow1, hpow] at hx
    refine mem_prime_field hm hc ((X + 1) * (X ^ q + 1) ^ 5 + X * (X ^ q) ^ 5 + 1) ?_ ?_
      (x ^ 3 ^ h) (by simpa using hx)
    · intro h
      have := congrArg (eval 0) h
      simp [hq0] at this
      exact absurd this (by decide)
    · refine lt_of_le_of_lt ?_ hlt
      refine le_trans (natDegree_add_le _ _) (max_le
        (le_trans (natDegree_add_le _ _) (max_le ?_ ?_)) (by simp))
      · refine le_trans natDegree_mul_le ?_
        have h1 : ((X + 1 : (ZMod 3)[X])).natDegree ≤ 1 := by compute_degree
        have h2 : ((X ^ q + 1 : (ZMod 3)[X]) ^ 5).natDegree ≤ 5 * q := by
          refine le_trans natDegree_pow_le (Nat.mul_le_mul_left _ ?_)
          compute_degree
        omega
      · rw [← pow_mul]
        refine le_trans natDegree_mul_le ?_
        rw [natDegree_X_pow]
        have : (X : (ZMod 3)[X]).natDegree ≤ 1 := natDegree_X_le
        omega
  · rw [hpow1, hpow] at hx
    refine mem_prime_field hm hc ((X + 1) * (X ^ q + 1) ^ 5 - X * (X ^ q) ^ 5 - 1) ?_ ?_
      (x ^ 3 ^ h) (by
        simp only [map_sub, map_mul, map_pow, map_add, aeval_X, map_one, hx]; ring)
    · intro h
      have := congrArg (eval 1) h
      rw [show (eval 1 ((X + 1) * (X ^ q + 1) ^ 5 - X * (X ^ q) ^ 5 - 1) : ZMod 3) =
        (1 + 1) * (1 ^ q + 1) ^ 5 - 1 * (1 ^ q) ^ 5 - 1 by simp, one_pow, eval_zero] at this
      exact absurd this (by decide)
    · refine lt_of_le_of_lt ?_ hlt
      refine le_trans (natDegree_sub_le _ _) (max_le
        (le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)) (by simp))
      · refine le_trans natDegree_mul_le ?_
        have h1 : ((X + 1 : (ZMod 3)[X])).natDegree ≤ 1 := by compute_degree
        have h2 : ((X ^ q + 1 : (ZMod 3)[X]) ^ 5).natDegree ≤ 5 * q := by
          refine le_trans natDegree_pow_le (Nat.mul_le_mul_left _ ?_)
          compute_degree
        omega
      · rw [← pow_mul]
        refine le_trans natDegree_mul_le ?_
        rw [natDegree_X_pow]
        have : (X : (ZMod 3)[X]).natDegree ≤ 1 := natDegree_X_le
        omega

end Affirmative

end DingHelleseth

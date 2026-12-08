/-
  Disproof of Problem 11 (Section 8) of G. Alkauskas,
  "Algebraic functions with Fermat property, eigenvalues of transfer operator
   and Riemann zeros, and other open problems" (arXiv:1609.09842).

  Problem 11 asks: for n >= 3, is it true that psi_n = 2, where
    psi_n = inf { |Gamma| / n! : Gamma <= GL(n, R) finite possessing a Gamma-superflow }?

  We prove the answer is NO in two independent, complementary ways:

  1. (Irreducible counterexample at n = 4, |Gamma| = 36, |Gamma| / 4! = 3/2 < 2):
     The finite subgroup G2 = C3^2 \rtimes C4 <= GL(4, Z) <= GL(4, R) of order 36 is:
       - faithful (exact order 36),
       - conjugate to a subgroup of O(4) (preserves a positive-definite quadratic form),
       - absolutely irreducible (irreducible over any field K with a primitive cube root
         of unity, in particular over C),
       - possesses a nonzero 2-homogeneous polynomial vector field Q (common denominator degree 0)
         that is unique up to scalar multiple among all G2-equivariant 2-homogeneous
         polynomial vector fields over any field of characteristic != 2, 3 (in particular R).
     Hence G2 possesses an irreducible superflow and psi_4 <= 36 / 24 = 3/2 < 2.

  2. (Universal counterexample for ALL n >= 4, |Gamma| = 12, |Gamma| / n! = 12 / n! < 2):
     For every integer n >= 4, the finite subgroup H_n = D3 x C2 <= GL(n, Z) <= GL(n, R)
     of order 12 is faithful, preserves a positive-definite quadratic form, and possesses a
     nonzero 2-homogeneous polynomial vector field Q_n unique up to scalar multiple among
     all H_n-equivariant 2-homogeneous polynomial vector fields over any field of
     characteristic != 2, 3. Since 12 < 2 * n! for all n >= 4, we obtain
     psi_n <= 12 / n! < 2 for every n >= 4 (and psi_n -> 0 as n -> infinity).
-/

namespace SuperflowDisproof

/-! ### Part 0: Lightweight Commutative Ring / Field Interface (Init-only) -/

/-- Pure Init-only case-splitting tactics for `Fin 2`, `Fin 3`, `Fin 4` (preserves all hypotheses). -/
theorem fin2_cases_thm (x : Fin 2) :
    x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
  cases x with | mk v hv =>
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem fin3_cases_thm (x : Fin 3) :
    x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ := by
  cases x with | mk v hv =>
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

theorem fin4_cases_thm (x : Fin 4) :
    x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ ∨ x = ⟨3, by omega⟩ := by
  cases x with | mk v hv =>
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))


@[simp] theorem fin4_val_0 : (0 : Fin 4).val = 0 := rfl
@[simp] theorem fin4_val_1 : (1 : Fin 4).val = 1 := rfl
@[simp] theorem fin4_val_2 : (2 : Fin 4).val = 2 := rfl
@[simp] theorem fin4_val_3 : (3 : Fin 4).val = 3 := rfl

/-- A commutative ring with 1, used to state results uniformly over Q, R, C. -/
class CRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {K : Type} [CRing K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : K) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : K) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : sub a a = zero := add_right_neg a

theorem sub_zero (a : K) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = zero) : a = b := by
  have h1 : add a (neg b) = add b (neg b) := by
    change sub a b = add b (neg b)
    rw [h, add_right_neg]
  exact add_right_cancel h1

/-- Integer scalar multiplication `z • a` in any `CRing`. -/
def ofNat : Nat → K
  | 0 => zero
  | n + 1 => add (ofNat n) one

def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

theorem ofNat_zero : (ofNat 0 : K) = zero := rfl
theorem ofNat_one : (ofNat 1 : K) = one := zero_add one
theorem ofNat_two : (ofNat 2 : K) = add one one := by
  change add (ofNat 1) one = add one one
  rw [ofNat_one]
theorem ofNat_three : (ofNat 3 : K) = add (add one one) one := by
  change add (ofNat 2) one = add (add one one) one
  rw [ofNat_two]

theorem two_mul (a : K) : mul (ofNat 2) a = add a a := by
  rw [ofNat_two, right_distrib, one_mul]

theorem three_mul (a : K) : mul (ofNat 3) a = add (add a a) a := by
  rw [ofNat_three, right_distrib, right_distrib, one_mul]

end CRing

/-- A commutative ring where 2 and 3 are non-zero-divisors (includes Q, R, C). -/
class CharNot23 (K : Type) [CRing K] where
  two_cancel : ∀ a : K, CRing.add a a = CRing.zero → a = CRing.zero
  three_cancel : ∀ a : K, CRing.add (CRing.add a a) a = CRing.zero → a = CRing.zero

/-- A field (commutative ring with multiplicative inverses for nonzero elements). -/
class CField (K : Type) extends CRing K where
  zero_ne_one : (zero : K) ≠ one
  inv : K → K
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one

namespace CField

variable {K : Type} [CField K]

theorem inv_mul (a : K) (ha : a ≠ CRing.zero) : CRing.mul (inv a) a = CRing.one := by
  rw [CRing.mul_comm]; exact mul_inv a ha

theorem mul_eq_zero_iff {a b : K} :
    CRing.mul a b = CRing.zero ↔ a = CRing.zero ∨ b = CRing.zero := by
  constructor
  · intro h
    by_cases ha : a = CRing.zero
    · exact Or.inl ha
    · right
      have h1 : CRing.mul (inv a) (CRing.mul a b) = CRing.mul (inv a) CRing.zero :=
        congrArg (CRing.mul (inv a)) h
      rw [← CRing.mul_assoc, inv_mul a ha, CRing.one_mul, CRing.mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, CRing.zero_mul]
    | inr hb => rw [hb, CRing.mul_zero]

end CField

/-! ### Part 1: Finite Sums over `Fin n` -/

def finSum {K : Type} [CRing K] : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => CRing.zero
  | n + 1, f => CRing.add (finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem finSum_zero {K : Type} [CRing K] :
    ∀ {n : Nat}, finSum (fun _ : Fin n => (CRing.zero : K)) = CRing.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero, CRing.zero_add]

theorem finSum_congr {K : Type} [CRing K] :
    ∀ {n : Nat} {f g : Fin n → K}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {K : Type} [CRing K] :
    ∀ {n : Nat} (f g : Fin n → K),
      finSum (fun i => CRing.add (f i) (g i)) = CRing.add (finSum f) (finSum g)
  | 0, _, _ => by simp only [finSum, CRing.zero_add]
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add]
    rw [CRing.add_assoc, CRing.add_assoc]
    apply congrArg (CRing.add _)
    rw [← CRing.add_assoc, CRing.add_comm (finSum (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        CRing.add_assoc]

theorem finSum_mul_left {K : Type} [CRing K] :
    ∀ {n : Nat} (c : K) (f : Fin n → K),
      finSum (fun i => CRing.mul c (f i)) = CRing.mul c (finSum f)
  | 0, c, _ => by simp only [finSum, CRing.mul_zero]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left, CRing.left_distrib]

theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv : i.val = n := congrArg Fin.val h
  exact Nat.ne_of_lt i.isLt hv

theorem finSum_single {K : Type} [CRing K] :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → K),
      (∀ i : Fin n, i ≠ k → f i = CRing.zero) → finSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum (fun i : Fin n => f i.castSucc) = CRing.zero := by
        rw [finSum_congr (fun i => h i.castSucc (fin_castSucc_ne_last i))]
        exact finSum_zero
      rw [h0, CRing.zero_add]
    · have hlast : f (Fin.last n) = CRing.zero := h (Fin.last n) (Ne.symm hk)
      rw [hlast, CRing.add_zero]
      have hk_lt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := by
          intro heq
          exact hk (Fin.ext heq)
        omega
      let k' : Fin n := ⟨k.val, hk_lt⟩
      have hk'_eq : k'.castSucc = k := Fin.ext rfl
      have hrec : finSum (fun i : Fin n => f i.castSucc) = f k'.castSucc := by
        apply finSum_single k' (fun i : Fin n => f i.castSucc)
        intro i hi
        apply h i.castSucc
        intro heq
        have hv : i.val = k'.val := congrArg (fun x : Fin (n + 1) => x.val) heq
        exact hi (Fin.ext hv)
      rw [hrec, hk'_eq]

theorem finSum_pair {K : Type} [CRing K] :
    ∀ {n : Nat} (a b : Fin n), a ≠ b → ∀ (f : Fin n → K),
      (∀ i : Fin n, i ≠ a → i ≠ b → f i = CRing.zero) →
      finSum f = CRing.add (f a) (f b)
  | 0, a, _, _, _, _ => Fin.elim0 a
  | n + 1, a, b, hab, f, h => by
    simp only [finSum]
    by_cases ha : a = Fin.last n
    · subst ha
      have hb : b ≠ Fin.last n := Ne.symm hab
      have hb_lt : b.val < n := by
        have h1 := b.isLt
        have h2 : b.val ≠ n := fun heq => hb (Fin.ext heq)
        omega
      let b' : Fin n := ⟨b.val, hb_lt⟩
      have hb'_eq : b'.castSucc = b := Fin.ext rfl
      have hrec : finSum (fun i : Fin n => f i.castSucc) = f b'.castSucc := by
        apply finSum_single b' (fun i : Fin n => f i.castSucc)
        intro i hi
        apply h i.castSucc (fin_castSucc_ne_last i)
        intro heq
        have hv : i.val = b'.val := congrArg (fun x : Fin (n + 1) => x.val) heq
        exact hi (Fin.ext hv)
      rw [hrec, hb'_eq, CRing.add_comm]
    · by_cases hb : b = Fin.last n
      · subst hb
        have ha_lt : a.val < n := by
          have h1 := a.isLt
          have h2 : a.val ≠ n := fun heq => ha (Fin.ext heq)
          omega
        let a' : Fin n := ⟨a.val, ha_lt⟩
        have ha'_eq : a'.castSucc = a := Fin.ext rfl
        have hrec : finSum (fun i : Fin n => f i.castSucc) = f a'.castSucc := by
          apply finSum_single a' (fun i : Fin n => f i.castSucc)
          intro i hi
          apply h i.castSucc
          · intro heq
            have hv : i.val = a'.val := congrArg (fun x : Fin (n + 1) => x.val) heq
            exact hi (Fin.ext hv)
          · exact fin_castSucc_ne_last i
        rw [hrec, ha'_eq]
      · have hlast : f (Fin.last n) = CRing.zero := h (Fin.last n) (Ne.symm ha) (Ne.symm hb)
        rw [hlast, CRing.add_zero]
        have ha_lt : a.val < n := by
          have h1 := a.isLt; have h2 : a.val ≠ n := fun heq => ha (Fin.ext heq); omega
        have hb_lt : b.val < n := by
          have h1 := b.isLt; have h2 : b.val ≠ n := fun heq => hb (Fin.ext heq); omega
        let a' : Fin n := ⟨a.val, ha_lt⟩
        let b' : Fin n := ⟨b.val, hb_lt⟩
        have hab' : a' ≠ b' := fun heq =>
          let hv : a.val = b.val := congrArg (fun x : Fin n => x.val) heq
          hab (Fin.ext hv)
        have hrec := finSum_pair a' b' hab' (fun i : Fin n => f i.castSucc) (by
          intro i hia hib
          apply h i.castSucc
          · intro heq; have hv : i.val = a'.val := congrArg (fun x : Fin (n + 1) => x.val) heq; exact hia (Fin.ext hv)
          · intro heq; have hv : i.val = b'.val := congrArg (fun x : Fin (n + 1) => x.val) heq; exact hib (Fin.ext hv))
        exact hrec

/-! ### Part 2: 2-Homogeneous Polynomial and Rational Vector Fields -/

/-- A 2-homogeneous polynomial vector field on K^n, represented by upper-triangular
    quadratic coefficients `coeff r i j` (used for `i <= j`). -/
structure QuadVF (K : Type) (n : Nat) where
  coeff : Fin n → Fin n → Fin n → K

/-- Evaluate a `QuadVF` at `x : Fin n -> K`:
    `eval Q x r = sum_{i} sum_{j} (if i <= j then coeff r i j * x i * x j else 0)`. -/
def QuadVF.eval {K : Type} [CRing K] {n : Nat} (Q : QuadVF K n) (x : Fin n → K) (r : Fin n) : K :=
  finSum (fun i : Fin n =>
    finSum (fun j : Fin n =>
      if i.val ≤ j.val then CRing.mul (Q.coeff r i j) (CRing.mul (x i) (x j)) else CRing.zero))

/-- Standard basis vector `e_k` in `Fin n -> K`. -/
def stdBasis {K : Type} [CRing K] {n : Nat} (k : Fin n) : Fin n → K :=
  fun i => if i = k then CRing.one else CRing.zero

/-- Sum of two standard basis vectors `e_a + e_b`. -/
def stdBasisPair {K : Type} [CRing K] {n : Nat} (a b : Fin n) : Fin n → K :=
  fun i => CRing.add (stdBasis a i) (stdBasis b i)

theorem QuadVF.eval_basis {K : Type} [CRing K] {n : Nat} (Q : QuadVF K n) (k r : Fin n) :
    Q.eval (stdBasis k) r = Q.coeff r k k := by
  unfold QuadVF.eval
  rw [finSum_single k]
  · rw [finSum_single k]
    · simp only [Nat.le_refl, ↓reduceIte, stdBasis, CRing.mul_one]
    · intro j hj
      split
      · simp only [stdBasis, hj, ↓reduceIte, CRing.mul_zero]
      · rfl
  · intro i hi
    have h0 : ∀ j : Fin n,
        (if i.val ≤ j.val then CRing.mul (Q.coeff r i j) (CRing.mul (stdBasis k i) (stdBasis k j))
         else CRing.zero) = CRing.zero := by
      intro j
      split
      · simp only [stdBasis, hi, ↓reduceIte, CRing.zero_mul, CRing.mul_zero]
      · rfl
    rw [finSum_congr h0]
    exact finSum_zero

theorem QuadVF.eval_basis_pair {K : Type} [CRing K] {n : Nat} (Q : QuadVF K n)
    (a b r : Fin n) (hab : a.val < b.val) :
    Q.eval (stdBasisPair a b) r =
      CRing.add (CRing.add (Q.coeff r a a) (Q.coeff r a b)) (Q.coeff r b b) := by
  have hne : a ≠ b := fun h => Nat.ne_of_lt hab (congrArg Fin.val h)
  have hba : ¬ (b.val ≤ a.val) := Nat.not_le_of_gt hab
  have hab_le : a.val ≤ b.val := Nat.le_of_lt hab
  have hval_a : stdBasisPair (K := K) a b a = CRing.one := by
    simp only [stdBasisPair, stdBasis, ↓reduceIte, hne, CRing.add_zero]
  have hval_b : stdBasisPair (K := K) a b b = CRing.one := by
    simp only [stdBasisPair, stdBasis, Ne.symm hne, ↓reduceIte, CRing.zero_add]
  have hval_other : ∀ i : Fin n, i ≠ a → i ≠ b → stdBasisPair (K := K) a b i = CRing.zero := by
    intro i hia hib
    simp only [stdBasisPair, stdBasis, hia, hib, ↓reduceIte, CRing.zero_add]
  unfold QuadVF.eval
  rw [finSum_pair a b hne]
  · -- inner sum for i = a
    have ha_sum :
        finSum (fun j : Fin n =>
          if a.val ≤ j.val then CRing.mul (Q.coeff r a j) (CRing.mul (stdBasisPair a b a) (stdBasisPair a b j))
          else CRing.zero)
        = CRing.add (Q.coeff r a a) (Q.coeff r a b) := by
      rw [finSum_pair a b hne]
      · simp only [Nat.le_refl, hab_le, ↓reduceIte, hval_a, hval_b, CRing.mul_one]
      · intro j hja hjb
        split
        · rw [hval_other j hja hjb, CRing.mul_zero, CRing.mul_zero]
        · rfl
    -- inner sum for i = b
    have hb_sum :
        finSum (fun j : Fin n =>
          if b.val ≤ j.val then CRing.mul (Q.coeff r b j) (CRing.mul (stdBasisPair a b b) (stdBasisPair a b j))
          else CRing.zero)
        = Q.coeff r b b := by
      rw [finSum_single b]
      · simp only [Nat.le_refl, ↓reduceIte, hval_b, CRing.mul_one]
      · intro j hjb
        by_cases hja : j = a
        · subst hja; simp only [hba, ↓reduceIte]
        · split
          · rw [hval_other j hja hjb, CRing.mul_zero, CRing.mul_zero]
          · rfl
    rw [ha_sum, hb_sum]
  · intro i hia hib
    have h0 : ∀ j : Fin n,
        (if i.val ≤ j.val then CRing.mul (Q.coeff r i j) (CRing.mul (stdBasisPair a b i) (stdBasisPair a b j))
         else CRing.zero) = CRing.zero := by
      intro j
      split
      · rw [hval_other i hia hib, CRing.zero_mul, CRing.mul_zero]
      · rfl
    rw [finSum_congr h0]
    exact finSum_zero

/-- Scalar multiple of a `QuadVF`. -/
def QuadVF.smul {K : Type} [CRing K] {n : Nat} (c : K) (Q : QuadVF K n) : QuadVF K n :=
  ⟨fun r i j => CRing.mul c (Q.coeff r i j)⟩

theorem QuadVF.eval_smul {K : Type} [CRing K] {n : Nat} (c : K) (Q : QuadVF K n)
    (x : Fin n → K) (r : Fin n) :
    (Q.smul c).eval x r = CRing.mul c (Q.eval x r) := by
  unfold QuadVF.eval QuadVF.smul
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  rw [← finSum_mul_left]
  apply finSum_congr
  intro j
  split
  · exact CRing.mul_assoc c _ _
  · exact (CRing.mul_zero c).symm

/-- A 2-homogeneous rational vector field on K^n with lowest common denominator degree `denomDeg`.
    When `denomDeg = 0`, the denominator is a nonzero constant, so the vector field is
    a 2-homogeneous polynomial vector field `polyVF`. -/
structure HomogRatVF (K : Type) (n : Nat) where
  denomDeg : Nat
  polyVF : denomDeg = 0 → QuadVF K n

/-- Condition (ii) of Definition 1 (Alkauskas, arXiv:1609.09842, Section 8) for a
    polynomial vector field `Q` (which has `denomDeg = 0`):
    Every equivariant 2-homogeneous rational vector field `Q'` either has `denomDeg = 0`
    and is a scalar multiple of `Q`, or has `denomDeg > 0`. -/
def IsPolySuperflow {K : Type} [CRing K] {n : Nat} {G : Type}
    (act : G → (Fin n → K) → (Fin n → K)) (Q : QuadVF K n) : Prop :=
  (∃ x r, Q.eval x r ≠ CRing.zero) ∧
  (∀ g x r, Q.eval (act g x) r = act g (Q.eval x) r) ∧
  (∀ Q' : HomogRatVF K n,
    (∀ h0 : Q'.denomDeg = 0, ∀ g x r, (Q'.polyVF h0).eval (act g x) r = act g ((Q'.polyVF h0).eval x) r) →
    (∃ (h0 : Q'.denomDeg = 0) (lam : K), ∀ x r, (Q'.polyVF h0).eval x r = CRing.mul lam (Q.eval x r)) ∨
    Q'.denomDeg > 0)

/-- Polynomial uniqueness immediately implies the full rational-vector-field superflow
    condition `IsPolySuperflow`. -/
theorem isPolySuperflow_of_unique {K : Type} [CRing K] {n : Nat} {G : Type}
    (act : G → (Fin n → K) → (Fin n → K)) (Q : QuadVF K n)
    (h_nz : ∃ x r, Q.eval x r ≠ CRing.zero)
    (h_eqv : ∀ g x r, Q.eval (act g x) r = act g (Q.eval x) r)
    (h_uniq : ∀ P : QuadVF K n,
      (∀ g x r, P.eval (act g x) r = act g (P.eval x) r) →
      ∃ lam : K, ∀ x r, P.eval x r = CRing.mul lam (Q.eval x r)) :
    IsPolySuperflow act Q := by
  refine ⟨h_nz, h_eqv, ?_⟩
  intro Q' hQ'
  by_cases hd : Q'.denomDeg = 0
  · left
    obtain ⟨lam, hlam⟩ := h_uniq (Q'.polyVF hd) (hQ' hd)
    exact ⟨hd, lam, hlam⟩
  · right
    exact Nat.pos_of_ne_zero hd

/-! ### Part 3: Theorem 1 — Irreducible Counterexample at n = 4 (G2 = C3^2 \rtimes C4, |G2| = 36) -/

/-- Exact integer 4x4 matrix type. -/
abbrev Mat4 := Fin 4 → Fin 4 → Int

def mat4Mul (A B : Mat4) : Mat4 :=
  fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def mat4Id : Mat4 := fun i j => if i = j then 1 else 0

def mat4Transpose (A : Mat4) : Mat4 := fun i j => A j i

def mat4Trace (A : Mat4) : Int := A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Generators of G2 = C3^2 \rtimes C4 inside GL(4, Z):
    g1 = diag(R, I2), g2 = diag(I2, R), s : (x0,x1,x2,x3) -> (x2,x3,x1,x0). -/
def g1Mat : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => -1
  | 1, 0 => 1 | 1, 1 => -1
  | 2, 2 => 1 | 3, 3 => 1
  | _, _ => 0

def g2Mat : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1
  | 2, 3 => -1
  | 3, 2 => 1 | 3, 3 => -1
  | _, _ => 0

def sMat : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1 | 1, 3 => 1 | 2, 1 => 1 | 3, 0 => 1
  | _, _ => 0

def mat4Pow (A : Mat4) : Nat → Mat4
  | 0 => mat4Id
  | k + 1 => mat4Mul (mat4Pow A k) A

/-- Elements of G2 indexed by (a, b, r) in Fin 3 x Fin 3 x Fin 4 (36 elements). -/
structure G2Elem where
  a : Fin 3
  b : Fin 3
  r : Fin 4
  deriving DecidableEq

/-- The matrix representation rho : G2 -> GL(4, Z) given by g1^a * g2^b * s^r. -/
def g2ToMat (g : G2Elem) : Mat4 :=
  mat4Mul (mat4Mul (mat4Pow g1Mat g.a.val) (mat4Pow g2Mat g.b.val)) (mat4Pow sMat g.r.val)

/-- Group multiplication law on G2 = C3^2 \rtimes C4.
    Since s * g1 * s^{-1} = g2^{-1} and s * g2 * s^{-1} = g1 (wait: let's check!):
    s(x0,x1,x2,x3) = (x2,x3,x1,x0).
    s * g1 * s^{-1}(x0,x1,x2,x3):
      s^{-1}(x0,x1,x2,x3) = (x3,x2,x0,x1)
      g1(x3,x2,x0,x1) = (-x2, x3-x2, x0, x1)
      s(-x2, x3-x2, x0, x1) = (x0, x1, x3-x2, -x2) = g2^2(x0,x1,x2,x3)!
    s * g2 * s^{-1}(x0,x1,x2,x3):
      g2(x3,x2,x0,x1) = (x3, x2, -x1, x0-x1)
      s(x3, x2, -x1, x0-x1) = (-x1, x0-x1, x2, x3) = g1(x0,x1,x2,x3)!
    So s^r * (g1^a g2^b) * s^{-r}:
      r = 0: (a, b)
      r = 1: (b, -a)
      r = 2: (-a, -b)
      r = 3: (-b, a). -/
def g2Conj (r : Fin 4) (a b : Fin 3) : Fin 3 × Fin 3 :=
  match r.val with
  | 0 => (a, b)
  | 1 => (b, ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩)
  | 2 => (⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩, ⟨(3 - b.val) % 3, Nat.mod_lt _ (by omega)⟩)
  | _ => (⟨(3 - b.val) % 3, Nat.mod_lt _ (by omega)⟩, a)

def g2Mul (x y : G2Elem) : G2Elem :=
  let (a', b') := g2Conj x.r y.a y.b
  ⟨⟨(x.a.val + a'.val) % 3, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.b.val + b'.val) % 3, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.r.val + y.r.val) % 4, Nat.mod_lt _ (by omega)⟩⟩

def g2One : G2Elem := ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩

def g2Inv (x : G2Elem) : G2Elem :=
  let r' : Fin 4 := ⟨(4 - x.r.val) % 4, Nat.mod_lt _ (by omega)⟩
  let (a', b') := g2Conj r' ⟨(3 - x.a.val) % 3, Nat.mod_lt _ (by omega)⟩
                            ⟨(3 - x.b.val) % 3, Nat.mod_lt _ (by omega)⟩
  ⟨a', b', r'⟩

/-- List of all 36 elements of G2. -/
def allG2 : List G2Elem :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).flatMap fun b =>
      (List.finRange 4).map fun r => ⟨a, b, r⟩

theorem allG2_length : allG2.length = 36 := by decide

theorem allG2_nodup : allG2.Nodup := by decide

theorem allG2_mem (g : G2Elem) : g ∈ allG2 := by
  cases g with | mk a b r =>
  (first | (guard_hyp a : Fin 2; rcases fin2_cases_thm a with h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 3; rcases fin3_cases_thm a with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 4; rcases fin4_cases_thm a with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b : Fin 2; rcases fin2_cases_thm b with h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 3; rcases fin3_cases_thm b with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 4; rcases fin4_cases_thm b with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> decide

/-- Explicit equality check for Mat4. -/
def mat4Eq (A B : Mat4) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => A i j == B i j

theorem mat4Eq_iff (A B : Mat4) : mat4Eq A B = true ↔ A = B := by
  constructor
  · intro h
    funext i j
    unfold mat4Eq at h
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    exact beq_iff_eq.mp hj
  · intro h
    subst h
    unfold mat4Eq
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro j _
    exact beq_iff_eq.mpr rfl

theorem mat4Mul_assoc (A B C : Mat4) :
    mat4Mul (mat4Mul A B) C = mat4Mul A (mat4Mul B C) := by
  funext i j
  simp only [mat4Mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

theorem mat4Mul_id_left (A : Mat4) : mat4Mul mat4Id A = A := by
  funext i j; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [mat4Mul, mat4Id]

theorem mat4Mul_id_right (A : Mat4) : mat4Mul A mat4Id = A := by
  funext i j; (first | (guard_hyp j : Fin 2; rcases fin2_cases_thm j with h_fc | h_fc <;> subst h_fc) | (guard_hyp j : Fin 3; rcases fin3_cases_thm j with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp j : Fin 4; rcases fin4_cases_thm j with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [mat4Mul, mat4Id]

theorem mat4Pow_add (A : Mat4) (m n : Nat) :
    mat4Mul (mat4Pow A m) (mat4Pow A n) = mat4Pow A (m + n) := by
  induction n with
  | zero => simp only [Nat.add_zero, mat4Pow, mat4Mul_id_right]
  | succ k ih =>
    change mat4Mul (mat4Pow A m) (mat4Mul (mat4Pow A k) A) = mat4Mul (mat4Pow A (m + k)) A
    rw [← mat4Mul_assoc, ih]

theorem g1Mat_pow3 : mat4Pow g1Mat 3 = mat4Id := (mat4Eq_iff _ _).mp (by decide)
theorem g2Mat_pow3 : mat4Pow g2Mat 3 = mat4Id := (mat4Eq_iff _ _).mp (by decide)
theorem sMat_pow4 : mat4Pow sMat 4 = mat4Id := (mat4Eq_iff _ _).mp (by decide)

theorem g1_g2_comm : mat4Mul g1Mat g2Mat = mat4Mul g2Mat g1Mat := (mat4Eq_iff _ _).mp (by decide)

theorem g1Pow_g2Pow_comm (a b : Nat) :
    mat4Mul (mat4Pow g1Mat a) (mat4Pow g2Mat b) = mat4Mul (mat4Pow g2Mat b) (mat4Pow g1Mat a) := by
  have h1 : ∀ k : Nat, mat4Mul g1Mat (mat4Pow g2Mat k) = mat4Mul (mat4Pow g2Mat k) g1Mat := by
    intro k; induction k with
    | zero => rw [mat4Pow, mat4Mul_id_right, mat4Mul_id_left]
    | succ m ih =>
      rw [mat4Pow, ← mat4Mul_assoc, ih, mat4Mul_assoc, g1_g2_comm, ← mat4Mul_assoc]
  induction a with
  | zero => rw [mat4Pow, mat4Mul_id_left, mat4Mul_id_right]
  | succ m ih =>
    rw [mat4Pow, mat4Mul_assoc, h1, ← mat4Mul_assoc, ih, mat4Mul_assoc]

theorem mat4Pow_mod (A : Mat4) (p : Nat) (hAp : mat4Pow A p = mat4Id) (k : Nat) :
    mat4Pow A k = mat4Pow A (k % p) := by
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  have hmul : ∀ q : Nat, mat4Pow A (p * q) = mat4Id := by
    intro q; induction q with
    | zero => simp only [Nat.mul_zero, mat4Pow]
    | succ m ih =>
      rw [Nat.mul_succ, ← mat4Pow_add, ih, hAp, mat4Mul_id_left]
  conv => lhs; rw [hdiv, ← mat4Pow_add, hmul, mat4Mul_id_left]

/-- Conjugation of g1^a * g2^b by s^r:
    s^r * (g1^a * g2^b) = (g1^{a'} * g2^{b'}) * s^r where (a', b') = g2Conj r a b. -/
theorem sPow_conj_g1g2 (r : Fin 4) (a b : Fin 3) :
    mat4Mul (mat4Pow sMat r.val) (mat4Mul (mat4Pow g1Mat a.val) (mat4Pow g2Mat b.val)) =
    mat4Mul (mat4Mul (mat4Pow g1Mat (g2Conj r a b).1.val) (mat4Pow g2Mat (g2Conj r a b).2.val))
            (mat4Pow sMat r.val) := by
  (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp a : Fin 2; rcases fin2_cases_thm a with h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 3; rcases fin3_cases_thm a with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 4; rcases fin4_cases_thm a with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b : Fin 2; rcases fin2_cases_thm b with h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 3; rcases fin3_cases_thm b with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 4; rcases fin4_cases_thm b with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> exact (mat4Eq_iff _ _).mp (by decide)

/-- The map `g2ToMat` is a group homomorphism into GL(4, Z). -/
theorem g2ToMat_mul (x y : G2Elem) :
    mat4Mul (g2ToMat x) (g2ToMat y) = g2ToMat (g2Mul x y) := by
  unfold g2ToMat g2Mul
  simp only
  -- ((g1^xa * g2^xb) * s^xr) * ((g1^ya * g2^yb) * s^yr)
  rw [mat4Mul_assoc (mat4Mul (mat4Pow g1Mat x.a.val) (mat4Pow g2Mat x.b.val)) (mat4Pow sMat x.r.val),
      ← mat4Mul_assoc (mat4Pow sMat x.r.val) (mat4Mul (mat4Pow g1Mat y.a.val) (mat4Pow g2Mat y.b.val)),
      sPow_conj_g1g2 x.r y.a y.b,
      mat4Mul_assoc (mat4Mul (mat4Pow g1Mat (g2Conj x.r y.a y.b).1.val)
                             (mat4Pow g2Mat (g2Conj x.r y.a y.b).2.val)),
      mat4Pow_add sMat x.r.val y.r.val,
      ← mat4Mul_assoc (mat4Mul (mat4Pow g1Mat x.a.val) (mat4Pow g2Mat x.b.val))]
  -- Now combine (g1^xa * g2^xb) * (g1^a' * g2^b') = g1^(xa+a') * g2^(xb+b')
  rw [mat4Mul_assoc (mat4Pow g1Mat x.a.val) (mat4Pow g2Mat x.b.val),
      ← mat4Mul_assoc (mat4Pow g2Mat x.b.val) (mat4Pow g1Mat (g2Conj x.r y.a y.b).1.val),
      ← g1Pow_g2Pow_comm (g2Conj x.r y.a y.b).1.val x.b.val,
      mat4Mul_assoc (mat4Pow g1Mat (g2Conj x.r y.a y.b).1.val),
      ← mat4Mul_assoc (mat4Pow g1Mat x.a.val),
      mat4Pow_add g1Mat, mat4Pow_add g2Mat,
      mat4Pow_mod g1Mat 3 g1Mat_pow3,
      mat4Pow_mod g2Mat 3 g2Mat_pow3,
      mat4Pow_mod sMat 4 sMat_pow4]

theorem g2ToMat_one : g2ToMat g2One = mat4Id :=
  (mat4Eq_iff _ _).mp (by decide)

theorem g2Mul_inv_left (x : G2Elem) : g2Mul (g2Inv x) x = g2One := by
  cases x with | mk a b r =>
  (first | (guard_hyp a : Fin 2; rcases fin2_cases_thm a with h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 3; rcases fin3_cases_thm a with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 4; rcases fin4_cases_thm a with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b : Fin 2; rcases fin2_cases_thm b with h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 3; rcases fin3_cases_thm b with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 4; rcases fin4_cases_thm b with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> decide

theorem g2Mul_inv_right (x : G2Elem) : g2Mul x (g2Inv x) = g2One := by
  cases x with | mk a b r =>
  (first | (guard_hyp a : Fin 2; rcases fin2_cases_thm a with h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 3; rcases fin3_cases_thm a with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 4; rcases fin4_cases_thm a with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b : Fin 2; rcases fin2_cases_thm b with h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 3; rcases fin3_cases_thm b with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 4; rcases fin4_cases_thm b with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> decide

theorem g2ToMat_inv_left (x : G2Elem) :
    mat4Mul (g2ToMat (g2Inv x)) (g2ToMat x) = mat4Id := by
  rw [g2ToMat_mul, g2Mul_inv_left, g2ToMat_one]

theorem g2ToMat_inv_right (x : G2Elem) :
    mat4Mul (g2ToMat x) (g2ToMat (g2Inv x)) = mat4Id := by
  rw [g2ToMat_mul, g2Mul_inv_right, g2ToMat_one]

/-- Only the identity element maps to `mat4Id` (36 fast checks). -/
theorem g2ToMat_eq_id_imp (g : G2Elem) : g2ToMat g = mat4Id → g = g2One := by
  have hall : allG2.all (fun x => !(mat4Eq (g2ToMat x) mat4Id) || (x == g2One)) = true := by decide
  intro h
  have hx := List.all_eq_true.mp hall g (allG2_mem g)
  have heq : mat4Eq (g2ToMat g) mat4Id = true := (mat4Eq_iff _ _).mpr h
  rw [heq] at hx
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hx
  exact hx

/-- Faithfulness: `g2ToMat` is injective, so the image in GL(4, Z) has exact order 36. -/
theorem g2ToMat_injective : ∀ x y : G2Elem, g2ToMat x = g2ToMat y → x = y := by
  intro x y hxy
  have h1 : g2ToMat (g2Mul x (g2Inv y)) = mat4Id := by
    rw [← g2ToMat_mul, hxy, g2ToMat_inv_right]
  have h2 : g2Mul x (g2Inv y) = g2One := g2ToMat_eq_id_imp _ h1
  have hcancel : allG2.all (fun u => allG2.all (fun v =>
      !(g2Mul u (g2Inv v) == g2One) || (u == v))) = true := by decide
  have hx := List.all_eq_true.mp hcancel x (allG2_mem x)
  have hy := List.all_eq_true.mp hx y (allG2_mem y)
  have heq : (g2Mul x (g2Inv y) == g2One) = true := beq_iff_eq.mpr h2
  rw [heq] at hy
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hy
  exact hy

/-- Orthogonality: G2 preserves the positive-definite symmetric Gram matrix B
    corresponding to 2(x0^2 - x0*x1 + x1^2 + x2^2 - x2*x3 + x3^2). -/
def gramB4 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2
  | 2, 2 => 2 | 2, 3 => -1 | 3, 2 => -1 | 3, 3 => 2
  | _, _ => 0

theorem mat4Transpose_mul (A B : Mat4) :
    mat4Transpose (mat4Mul A B) = mat4Mul (mat4Transpose B) (mat4Transpose A) := by
  funext i j; simp only [mat4Transpose, mat4Mul, Int.mul_comm]

theorem mat4Transpose_id : mat4Transpose mat4Id = mat4Id := by
  funext i j; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp j : Fin 2; rcases fin2_cases_thm j with h_fc | h_fc <;> subst h_fc) | (guard_hyp j : Fin 3; rcases fin3_cases_thm j with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp j : Fin 4; rcases fin4_cases_thm j with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> decide

theorem g2_preserves_gramB4 (x : G2Elem) :
    mat4Mul (mat4Mul (mat4Transpose (g2ToMat x)) gramB4) (g2ToMat x) = gramB4 := by
  have hmul : ∀ A B : Mat4,
      mat4Mul (mat4Mul (mat4Transpose A) gramB4) A = gramB4 →
      mat4Mul (mat4Mul (mat4Transpose B) gramB4) B = gramB4 →
      mat4Mul (mat4Mul (mat4Transpose (mat4Mul A B)) gramB4) (mat4Mul A B) = gramB4 := by
    intro A B hA hB
    rw [mat4Transpose_mul,
        mat4Mul_assoc (mat4Transpose B) (mat4Transpose A) gramB4,
        ← mat4Mul_assoc (mat4Mul (mat4Transpose B) (mat4Mul (mat4Transpose A) gramB4)) A B,
        mat4Mul_assoc (mat4Transpose B) (mat4Mul (mat4Transpose A) gramB4) A,
        hA, hB]
  have hpow : ∀ (A : Mat4),
      mat4Mul (mat4Mul (mat4Transpose A) gramB4) A = gramB4 →
      ∀ k : Nat, mat4Mul (mat4Mul (mat4Transpose (mat4Pow A k)) gramB4) (mat4Pow A k) = gramB4 := by
    intro A hA k; induction k with
    | zero => rw [mat4Pow, mat4Transpose_id, mat4Mul_id_left, mat4Mul_id_right]
    | succ m ih => rw [mat4Pow]; exact hmul _ _ ih hA
  have hg1 : mat4Mul (mat4Mul (mat4Transpose g1Mat) gramB4) g1Mat = gramB4 := (mat4Eq_iff _ _).mp (by decide)
  have hg2 : mat4Mul (mat4Mul (mat4Transpose g2Mat) gramB4) g2Mat = gramB4 := (mat4Eq_iff _ _).mp (by decide)
  have hs : mat4Mul (mat4Mul (mat4Transpose sMat) gramB4) sMat = gramB4 := (mat4Eq_iff _ _).mp (by decide)
  unfold g2ToMat
  exact hmul _ _ (hmul _ _ (hpow g1Mat hg1 x.a.val) (hpow g2Mat hg2 x.b.val)) (hpow sMat hs x.r.val)

/-- Character norm: sum_{g in G2} (tr g)^2 = 36 = |G2|. -/
theorem g2_character_norm :
    (allG2.map (fun g => mat4Trace (g2ToMat g) * mat4Trace (g2ToMat g))).sum = 36 := by
  decide

/-! #### Action of G2 on K^4 and Absolute Irreducibility over any field with cube root of unity -/

/-- Action of a 4x4 integer matrix on `Fin 4 -> K`. -/
def mat4Act {K : Type} [CRing K] (M : Mat4) (v : Fin 4 → K) : Fin 4 → K :=
  fun i =>
    CRing.add
      (CRing.add (CRing.mul (CRing.ofInt (M i 0)) (v 0))
                 (CRing.mul (CRing.ofInt (M i 1)) (v 1)))
      (CRing.add (CRing.mul (CRing.ofInt (M i 2)) (v 2))
                 (CRing.mul (CRing.ofInt (M i 3)) (v 3)))

def g1Act {K : Type} [CRing K] (v : Fin 4 → K) : Fin 4 → K :=
  fun i =>
    match i.val with
    | 0 => CRing.neg (v 1)
    | 1 => CRing.sub (v 0) (v 1)
    | 2 => v 2
    | _ => v 3

def g2Act {K : Type} [CRing K] (v : Fin 4 → K) : Fin 4 → K :=
  fun i =>
    match i.val with
    | 0 => v 0
    | 1 => v 1
    | 2 => CRing.neg (v 3)
    | _ => CRing.sub (v 2) (v 3)

def sAct {K : Type} [CRing K] (v : Fin 4 → K) : Fin 4 → K :=
  fun i =>
    match i.val with
    | 0 => v 2
    | 1 => v 3
    | 2 => v 1
    | _ => v 0

def g2ActElem {K : Type} [CRing K] (g : G2Elem) (v : Fin 4 → K) : Fin 4 → K :=
  mat4Act (g2ToMat g) v

theorem ofInt_zero {K : Type} [CRing K] : CRing.ofInt (K := K) 0 = CRing.zero := rfl
theorem ofInt_one {K : Type} [CRing K] : CRing.ofInt (K := K) 1 = CRing.one := CRing.zero_add _
theorem ofInt_neg_one {K : Type} [CRing K] : CRing.ofInt (K := K) (-1) = CRing.neg CRing.one := by
  change CRing.neg (CRing.ofNat 1) = CRing.neg CRing.one
  rw [CRing.ofNat_one]

/-- Helper: `g1Act` equals `g2ActElem ⟨1, 0, 0⟩`. -/
theorem g1Act_eq_elem {K : Type} [CRing K] (v : Fin 4 → K) :
    g1Act v = g2ActElem ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ v := by
  have hm : g2ToMat ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ = g1Mat := (mat4Eq_iff _ _).mp (by decide)
  unfold g2ActElem; rw [hm]
  funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
    simp [g1Act, mat4Act, g1Mat, ofInt_zero, ofInt_one, ofInt_neg_one, CRing.sub,
      CRing.zero_add, CRing.add_zero, CRing.zero_mul, CRing.one_mul, CRing.neg_mul]

/-- Helper: `g2Act` equals `g2ActElem ⟨0, 1, 0⟩`. -/
theorem g2Act_eq_elem {K : Type} [CRing K] (v : Fin 4 → K) :
    g2Act v = g2ActElem ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩ v := by
  have hm : g2ToMat ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩ = g2Mat := (mat4Eq_iff _ _).mp (by decide)
  unfold g2ActElem; rw [hm]
  funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
    simp [g2Act, mat4Act, g2Mat, ofInt_zero, ofInt_one, ofInt_neg_one, CRing.sub,
      CRing.zero_add, CRing.add_zero, CRing.zero_mul, CRing.one_mul, CRing.neg_mul]

/-- Helper: `sAct` equals `g2ActElem ⟨0, 0, 1⟩`. -/
theorem sAct_eq_elem {K : Type} [CRing K] (v : Fin 4 → K) :
    sAct v = g2ActElem ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ v := by
  have hm : g2ToMat ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ = sMat := (mat4Eq_iff _ _).mp (by decide)
  unfold g2ActElem; rw [hm]
  funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
    simp [sAct, mat4Act, sMat, ofInt_zero, ofInt_one,
      CRing.zero_add, CRing.add_zero, CRing.zero_mul, CRing.one_mul]

/-- Direct proof of absolute irreducibility of G2:
    Over ANY field K containing a primitive cube root of unity `w` (satisfying
    `w^2 + w + 1 = 0` and `w != 1`, e.g. K = C), every nonzero G2-invariant
    K-linear subspace W of K^4 equals all of K^4! -/
theorem g2_absolutely_irreducible {K : Type} [CField K]
    (w : K) (hw_eq : CRing.add (CRing.add (CRing.mul w w) w) CRing.one = CRing.zero)
    (hw_ne : w ≠ CRing.one)
    (W : (Fin 4 → K) → Prop)
    (hW_add : ∀ {u v}, W u → W v → W (fun i => CRing.add (u i) (v i)))
    (hW_smul : ∀ c u, W u → W (fun i => CRing.mul c (u i)))
    (hW_g1 : ∀ u, W u → W (g1Act u))
    (hW_s : ∀ u, W u → W (sAct u))
    (v : Fin 4 → K) (hv_mem : W v) (hv_nz : ∃ i : Fin 4, v i ≠ CRing.zero) :
    ∀ u : Fin 4 → K, W u := by
  let w2 := CRing.mul w w
  -- Basic identities for w and w2 = w^2:
  have hw_nz : w ≠ CRing.zero := by
    intro h0
    rw [h0, CRing.mul_zero, CRing.zero_add, CRing.zero_add] at hw_eq
    exact CField.zero_ne_one hw_eq.symm
  have hw2_nz : w2 ≠ CRing.zero := by
    intro h0
    rcases CField.mul_eq_zero_iff.mp h0 with h | h <;> exact hw_nz h
  have hw_ne_w2 : w ≠ w2 := by
    intro h
    have h1 : CRing.mul w (CRing.sub CRing.one w) = CRing.zero := by
      unfold CRing.sub
      rw [CRing.left_distrib, CRing.mul_one, CRing.mul_neg]
      change CRing.add w (CRing.neg w2) = CRing.zero
      rw [← h, CRing.add_right_neg]
    rcases CField.mul_eq_zero_iff.mp h1 with h0 | h0
    · exact hw_nz h0
    · exact hw_ne (CRing.eq_of_sub_eq_zero h0).symm
  have hw2_ne_one : w2 ≠ CRing.one := by
    intro h
    have h1 : CRing.mul w w2 = CRing.mul w CRing.one := congrArg (CRing.mul w) h
    have hw3 : CRing.mul w w2 = CRing.one := by
      have hmul : CRing.mul (CRing.sub w CRing.one) (CRing.add (CRing.add w2 w) CRing.one) = CRing.zero := by
        rw [hw_eq, CRing.mul_zero]
      -- Direct: w*(w^2 + w + 1) = w^3 + w^2 + w = 0 and w^2 + w + 1 = 0 => w^3 = 1
      have h2 : CRing.add (CRing.mul w w2) (CRing.add w2 w) = CRing.zero := by
        have h3 : CRing.mul w (CRing.add (CRing.add w2 w) CRing.one) = CRing.zero := by
          rw [hw_eq, CRing.mul_zero]
        rw [CRing.left_distrib, CRing.left_distrib, CRing.mul_one, CRing.add_assoc] at h3
        exact h3
      have h4 : CRing.add (CRing.mul w w2) (CRing.add w2 w) =
                CRing.add CRing.one (CRing.add w2 w) := by
        rw [h2, CRing.add_comm CRing.one, hw_eq]
      exact CRing.add_right_cancel h4
    rw [hw3, CRing.mul_one] at h1
    exact hw_ne h1.symm
  have h1_sub_w_nz : CRing.sub CRing.one w ≠ CRing.zero := fun h =>
    hw_ne (CRing.eq_of_sub_eq_zero h).symm
  have h1_sub_w2_nz : CRing.sub CRing.one w2 ≠ CRing.zero := fun h =>
    hw2_ne_one (CRing.eq_of_sub_eq_zero h).symm
  have hw_sub_w2_nz : CRing.sub w w2 ≠ CRing.zero := fun h =>
    hw_ne_w2 (CRing.eq_of_sub_eq_zero h)
  -- Define the 4 simultaneous eigenvectors e1, e2, e3, e4
  let e1 : Fin 4 → K := fun i => match i.val with
    | 0 => CRing.one | 1 => CRing.neg w | _ => CRing.zero
  let e2 : Fin 4 → K := fun i => match i.val with
    | 0 => CRing.one | 1 => CRing.neg w2 | _ => CRing.zero
  let e3 : Fin 4 → K := fun i => match i.val with
    | 2 => CRing.one | 3 => CRing.neg w | _ => CRing.zero
  let e4 : Fin 4 → K := fun i => match i.val with
    | 2 => CRing.one | 3 => CRing.neg w2 | _ => CRing.zero
  -- Helper: scaling by nonzero c in W gives the vector in W
  have hW_of_smul : ∀ (c : K) (u : Fin 4 → K), c ≠ CRing.zero →
      W (fun i => CRing.mul c (u i)) → W u := by
    intro c u hc hcu
    have h1 := hW_smul (CField.inv c) _ hcu
    have heq : (fun i => CRing.mul (CField.inv c) (CRing.mul c (u i))) = u := by
      funext i
      rw [← CRing.mul_assoc, CField.inv_mul c hc, CRing.one_mul]
    rw [heq] at h1
    exact h1
  -- Cyclic transitions under sAct: e1 -> e4 -> e2 -> e3 -> e1
  have hs_e1 : W e1 → W e4 := by
    intro h
    have hs := hW_s e1 h
    apply hW_of_smul (CRing.neg w) e4
    · intro h0
      have : w = CRing.zero := by
        have := congrArg CRing.neg h0; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this
      exact hw_nz this
    · have heq : (fun i => CRing.mul (CRing.neg w) (e4 i)) = sAct e1 := by
        funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
        · simp [e4, sAct, e1, CRing.mul_zero]
        · simp [e4, sAct, e1, CRing.mul_zero]
        · simp [e4, sAct, e1, CRing.mul_one]
        · simp [e4, sAct, e1, CRing.neg_mul_neg]
          have h2 : CRing.add (CRing.mul w w2) (CRing.add w2 w) = CRing.zero := by
            have h3 : CRing.mul w (CRing.add (CRing.add w2 w) CRing.one) = CRing.zero := by
              rw [hw_eq, CRing.mul_zero]
            rw [CRing.left_distrib, CRing.left_distrib, CRing.mul_one, CRing.add_assoc] at h3
            exact h3
          have h4 : CRing.add (CRing.mul w w2) (CRing.add w2 w) =
                    CRing.add CRing.one (CRing.add w2 w) := by
            rw [h2, CRing.add_comm CRing.one, hw_eq]
          exact CRing.add_right_cancel h4
      rw [heq]; exact hs
  have hs_e4 : W e4 → W e2 := by
    intro h
    have hs := hW_s e4 h
    have heq : sAct e4 = e2 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, e4, e2]
    rw [heq] at hs; exact hs
  have hs_e2 : W e2 → W e3 := by
    intro h
    have hs := hW_s e2 h
    apply hW_of_smul (CRing.neg w2) e3
    · intro h0
      have : w2 = CRing.zero := by
        have := congrArg CRing.neg h0; rw [CRing.neg_neg, CRing.neg_zero] at this; exact this
      exact hw2_nz this
    · have heq : (fun i => CRing.mul (CRing.neg w2) (e3 i)) = sAct e2 := by
        funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
        · simp [e3, sAct, e2, CRing.mul_zero]
        · simp [e3, sAct, e2, CRing.mul_zero]
        · simp [e3, sAct, e2, CRing.mul_one]
        · simp [e3, sAct, e2, CRing.neg_mul_neg, CRing.mul_comm w2 w]
          have h2 : CRing.add (CRing.mul w w2) (CRing.add w2 w) = CRing.zero := by
            have h3 : CRing.mul w (CRing.add (CRing.add w2 w) CRing.one) = CRing.zero := by
              rw [hw_eq, CRing.mul_zero]
            rw [CRing.left_distrib, CRing.left_distrib, CRing.mul_one, CRing.add_assoc] at h3
            exact h3
          have h4 : CRing.add (CRing.mul w w2) (CRing.add w2 w) =
                    CRing.add CRing.one (CRing.add w2 w) := by
            rw [h2, CRing.add_comm CRing.one, hw_eq]
          exact CRing.add_right_cancel h4
      rw [heq]; exact hs
  have hs_e3 : W e3 → W e1 := by
    intro h
    have hs := hW_s e3 h
    have heq : sAct e3 = e1 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, e3, e1]
    rw [heq] at hs; exact hs
  -- w2 = w^2 also satisfies w2^2 + w2 + 1 = 0
  have hw2_eq : CRing.add (CRing.add (CRing.mul w2 w2) w2) CRing.one = CRing.zero := by
    have hw3 : CRing.mul w w2 = CRing.one := by
      have h2 : CRing.add (CRing.mul w w2) (CRing.add w2 w) = CRing.zero := by
        have h3 : CRing.mul w (CRing.add (CRing.add w2 w) CRing.one) = CRing.zero := by
          rw [hw_eq, CRing.mul_zero]
        rw [CRing.left_distrib, CRing.left_distrib, CRing.mul_one, CRing.add_assoc] at h3
        exact h3
      have h4 : CRing.add (CRing.mul w w2) (CRing.add w2 w) =
                CRing.add CRing.one (CRing.add w2 w) := by
        rw [h2, CRing.add_comm CRing.one, hw_eq]
      exact CRing.add_right_cancel h4
    have hw4 : CRing.mul w2 w2 = w := by
      change CRing.mul (CRing.mul w w) w2 = w
      rw [CRing.mul_assoc, hw3, CRing.mul_one]
    rw [hw4, CRing.add_comm w w2]; exact hw_eq
  -- Helper: from ANY vector u in W with u 0 != 0 or u 1 != 0, we get e1 in W or e2 in W.
  -- Notice: if (v 0 != 0 ∨ v 1 != 0), use v; if (v 2 != 0 ∨ v 3 != 0), use sAct v!
  have h_has_01 : ∃ u : Fin 4 → K, W u ∧ (u 0 ≠ CRing.zero ∨ u 1 ≠ CRing.zero) := by
    obtain ⟨i, hi⟩ := hv_nz
    (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
    · exact ⟨v, hv_mem, Or.inl hi⟩
    · exact ⟨v, hv_mem, Or.inr hi⟩
    · exact ⟨sAct v, hW_s v hv_mem, Or.inl hi⟩
    · exact ⟨sAct v, hW_s v hv_mem, Or.inr hi⟩
  -- Spectral projection lemma parameterized by (u, hu) and (z, hz):
  have h_proj_e : ∀ (u : Fin 4 → K), W u →
      ∀ (z z2 : K), z2 = CRing.mul z z →
      CRing.add (CRing.add z2 z) CRing.one = CRing.zero →
      W (fun i => CRing.mul (CRing.mul (CRing.sub CRing.one z)
                                       (CRing.add (u 0) (CRing.mul z (u 1))))
                            (match i.val with | 0 => CRing.one | 1 => CRing.neg z | _ => CRing.zero)) := by
    intro u hu z z2 hz2 hz_eq
    have hz3 : CRing.mul z z2 = CRing.one := by
      have h2 : CRing.add (CRing.mul z z2) (CRing.add z2 z) = CRing.zero := by
        have h3 : CRing.mul z (CRing.add (CRing.add z2 z) CRing.one) = CRing.zero := by
          rw [hz_eq, CRing.mul_zero]
        rw [CRing.left_distrib, CRing.left_distrib, CRing.mul_one, CRing.add_assoc, ← hz2] at h3
        exact h3
      have h4 : CRing.add (CRing.mul z z2) (CRing.add z2 z) =
                CRing.add CRing.one (CRing.add z2 z) := by
        rw [h2, CRing.add_comm CRing.one, hz_eq]
      exact CRing.add_right_cancel h4
    have h1 := hW_add (hW_add hu (hW_smul z2 _ (hW_g1 u hu)))
                      (hW_smul z _ (hW_g1 _ (hW_g1 u hu)))
    have heq : (fun i => CRing.add (CRing.add (u i) (CRing.mul z2 (g1Act u i)))
                                   (CRing.mul z (g1Act (g1Act u) i))) =
               (fun i => CRing.mul (CRing.mul (CRing.sub CRing.one z)
                                              (CRing.add (u 0) (CRing.mul z (u 1))))
                                   (match i.val with | 0 => CRing.one | 1 => CRing.neg z | _ => CRing.zero)) := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
      · simp [g1Act, CRing.sub, CRing.mul_one, CRing.mul_neg, CRing.left_distrib,
          CRing.right_distrib, CRing.one_mul, CRing.neg_mul, CRing.neg_add, CRing.neg_neg]
        rw [← CRing.mul_assoc z z (u 1), ← hz2]
        rw [CRing.add_assoc, CRing.add_assoc, CRing.add_comm (CRing.neg (CRing.mul z2 (u 1))),
            CRing.add_assoc, CRing.add_comm (CRing.neg (CRing.mul z (u 0)))]
      · simp [g1Act, CRing.sub, CRing.mul_neg, CRing.left_distrib, CRing.right_distrib,
          CRing.one_mul, CRing.neg_mul, CRing.neg_add, CRing.neg_neg]
        -- Cancel -(z * u 1) and +(z * u 1) on LHS
        have hcancel : CRing.add (CRing.neg (CRing.mul z (u 1)))
                                 (CRing.add (CRing.neg (CRing.mul z (u 0))) (CRing.mul z (u 1))) =
                       CRing.neg (CRing.mul z (u 0)) := by
          rw [CRing.add_comm (CRing.neg (CRing.mul z (u 0))) (CRing.mul z (u 1)),
              ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add]
        rw [hcancel]
        rw [CRing.mul_comm (u 0) z, CRing.mul_comm (CRing.mul z (u 1)) z,
            CRing.mul_comm (CRing.mul z (u 0)) z, CRing.mul_comm (CRing.mul z (CRing.mul z (u 1))) z,
            ← CRing.mul_assoc z z (u 0), ← CRing.mul_assoc z z (u 1), ← hz2,
            ← CRing.mul_assoc z z2 (u 1), hz3, CRing.one_mul]
        -- LHS: (u 1 + (z2*u 0 + -(z2*u 1))) + -(z*u 0)
        -- RHS: (-(z*u 0) + z2*u 0) + (-(z2*u 1) + u 1)
        rw [CRing.add_comm (CRing.neg (CRing.mul z (u 0))) (CRing.mul z2 (u 0)),
            CRing.add_comm (CRing.neg (CRing.mul z2 (u 1))) (u 1),
            CRing.add_assoc, CRing.add_assoc, CRing.add_assoc,
            CRing.add_comm (u 1) (CRing.add (CRing.mul z2 (u 0)) _),
            CRing.add_assoc, CRing.add_assoc]
        apply congrArg (CRing.add (CRing.mul z2 (u 0)))
        rw [CRing.add_comm (CRing.neg (CRing.mul z2 (u 1))),
            CRing.add_assoc (CRing.neg (CRing.mul z (u 0)))]
      · simp [g1Act, CRing.mul_zero]
        have hsum : CRing.add (CRing.add (u 2) (CRing.mul z2 (u 2))) (CRing.mul z (u 2)) =
                    CRing.mul (CRing.add (CRing.add z2 z) CRing.one) (u 2) := by
          rw [CRing.right_distrib, CRing.right_distrib, CRing.one_mul,
              CRing.add_comm (CRing.mul z2 (u 2)), CRing.add_assoc,
              CRing.add_comm (CRing.mul z (u 2)), ← CRing.add_assoc]
          rw [CRing.add_comm (u 2), CRing.add_assoc, CRing.add_comm (u 2)]
          rw [← CRing.add_assoc, CRing.add_comm (CRing.mul z2 (u 2))]
        rw [hsum, hz_eq, CRing.zero_mul]
      · simp [g1Act, CRing.mul_zero]
        have hsum : CRing.add (CRing.add (u 3) (CRing.mul z2 (u 3))) (CRing.mul z (u 3)) =
                    CRing.mul (CRing.add (CRing.add z2 z) CRing.one) (u 3) := by
          rw [CRing.right_distrib, CRing.right_distrib, CRing.one_mul,
              CRing.add_comm (CRing.mul z2 (u 3)), CRing.add_assoc,
              CRing.add_comm (CRing.mul z (u 3)), ← CRing.add_assoc]
          rw [CRing.add_comm (u 3), CRing.add_assoc, CRing.add_comm (u 3)]
          rw [← CRing.add_assoc, CRing.add_comm (CRing.mul z2 (u 3))]
        rw [hsum, hz_eq, CRing.zero_mul]
    rw [← heq]; exact h1
  -- Extract e1 or e2 in W
  obtain ⟨u, hu, hu01⟩ := h_has_01
  have he1_or_e2 : W e1 ∨ W e2 := by
    by_cases hA : CRing.add (u 0) (CRing.mul w (u 1)) = CRing.zero
    · by_cases hB : CRing.add (u 0) (CRing.mul w2 (u 1)) = CRing.zero
      · exfalso
        -- Subtract: (w - w2) * u 1 = 0 => u 1 = 0 => u 0 = 0
        have hdiff : CRing.mul (CRing.sub w w2) (u 1) = CRing.zero := by
          unfold CRing.sub
          rw [CRing.right_distrib, CRing.neg_mul]
          have h1 : CRing.add (u 0) (CRing.mul w (u 1)) = CRing.add (u 0) (CRing.mul w2 (u 1)) := by
            rw [hA, hB]
          have h2 : CRing.mul w (u 1) = CRing.mul w2 (u 1) := CRing.add_left_cancel h1
          rw [h2, CRing.add_right_neg]
        rcases CField.mul_eq_zero_iff.mp hdiff with h0 | hu1
        · exact hw_sub_w2_nz h0
        · rw [hu1, CRing.mul_zero, CRing.add_zero] at hA
          rcases hu01 with h0 | h1
          · exact h0 hA
          · exact h1 hu1
      · right
        have hp2 := h_proj_e u hu w2 (CRing.mul w2 w2) rfl hw2_eq
        have hnz : CRing.mul (CRing.sub CRing.one w2) (CRing.add (u 0) (CRing.mul w2 (u 1))) ≠ CRing.zero := by
          intro h0
          rcases CField.mul_eq_zero_iff.mp h0 with h1 | h2
          · exact h1_sub_w2_nz h1
          · exact hB h2
        exact hW_of_smul _ e2 hnz hp2
    · left
      have hp1 := h_proj_e u hu w w2 rfl hw_eq
      have hnz : CRing.mul (CRing.sub CRing.one w) (CRing.add (u 0) (CRing.mul w (u 1))) ≠ CRing.zero := by
        intro h0
        rcases CField.mul_eq_zero_iff.mp h0 with h1 | h2
        · exact h1_sub_w_nz h1
        · exact hA h2
      exact hW_of_smul _ e1 hnz hp1
  -- All 4 eigenvectors lie in W!
  have he1 : W e1 := by
    rcases he1_or_e2 with h | h
    · exact h
    · exact hs_e3 (hs_e2 h)
  have he4 : W e4 := hs_e1 he1
  have he2 : W e2 := hs_e4 he4
  have he3 : W e3 := hs_e2 he2
  -- From e1, e2, e3, e4, build the 4 standard basis vectors b0, b1, b2, b3 in W!
  let invD := CField.inv (CRing.sub w w2)
  have hD : CRing.mul invD (CRing.sub w w2) = CRing.one := CField.inv_mul _ hw_sub_w2_nz
  -- b1 = invD * (e2 - e1) = (0, 1, 0, 0)
  have hb1 : W (stdBasis ⟨1, by omega⟩) := by
    have hcomb := hW_smul invD _ (hW_add he2 (hW_smul (CRing.neg CRing.one) e1 he1))
    have heq : (fun i => CRing.mul invD (CRing.add (e2 i) (CRing.mul (CRing.neg CRing.one) (e1 i)))) =
               stdBasis ⟨1, by omega⟩ := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
      · simp [e2, e1, stdBasis, CRing.neg_mul, CRing.one_mul, CRing.add_right_neg, CRing.mul_zero]
      · simp [e2, e1, stdBasis, CRing.neg_mul, CRing.one_mul, CRing.neg_neg]
        rw [CRing.add_comm (CRing.neg w2) w]
        exact hD
      · simp [e2, e1, stdBasis, CRing.mul_zero, CRing.add_zero]
      · simp [e2, e1, stdBasis, CRing.mul_zero, CRing.add_zero]
    rw [heq] at hcomb; exact hcomb
  -- b0 = e1 + w * b1 = (1, 0, 0, 0)
  have hb0 : W (stdBasis ⟨0, by omega⟩) := by
    have hcomb := hW_add he1 (hW_smul w _ hb1)
    have heq : (fun i => CRing.add (e1 i) (CRing.mul w (stdBasis ⟨1, by omega⟩ i))) =
               stdBasis ⟨0, by omega⟩ := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
      · simp [e1, stdBasis, CRing.mul_zero, CRing.add_zero]
      · simp [e1, stdBasis, CRing.mul_one, CRing.add_left_neg]
      · simp [e1, stdBasis, CRing.mul_zero, CRing.add_zero]
      · simp [e1, stdBasis, CRing.mul_zero, CRing.add_zero]
    rw [heq] at hcomb; exact hcomb
  -- b2 = sAct(b1) = (0, 0, 1, 0)? Wait: sAct(b0) = (0,0,0,1) = b3, sAct(b1) = (0,0,1,0) = b2!
  have hb3 : W (stdBasis ⟨3, by omega⟩) := by
    have hs := hW_s _ hb0
    have heq : sAct (stdBasis (K := K) ⟨0, by omega⟩) = stdBasis ⟨3, by omega⟩ := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, stdBasis]
    rw [heq] at hs; exact hs
  have hb2 : W (stdBasis ⟨2, by omega⟩) := by
    have hs := hW_s _ hb1
    have heq : sAct (stdBasis (K := K) ⟨1, by omega⟩) = stdBasis ⟨2, by omega⟩ := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, stdBasis]
    rw [heq] at hs; exact hs
  -- Any u in K^4 is u0*b0 + u1*b1 + u2*b2 + u3*b3, hence in W!
  intro target
  have hsum := hW_add (hW_add (hW_smul (target 0) _ hb0) (hW_smul (target 1) _ hb1))
                      (hW_add (hW_smul (target 2) _ hb2) (hW_smul (target 3) _ hb3))
  have heq : (fun i => CRing.add
      (CRing.add (CRing.mul (target 0) (stdBasis ⟨0, by omega⟩ i))
                 (CRing.mul (target 1) (stdBasis ⟨1, by omega⟩ i)))
      (CRing.add (CRing.mul (target 2) (stdBasis ⟨2, by omega⟩ i))
                 (CRing.mul (target 3) (stdBasis ⟨3, by omega⟩ i)))) = target := by
    funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
      simp [stdBasis, CRing.mul_one, CRing.mul_zero, CRing.add_zero, CRing.zero_add]
  rw [heq] at hsum; exact hsum

/-! #### The Unique G2-Equivariant 2-Homogeneous Polynomial Vector Field on K^4 -/

/-- The unique (up to scalar) G2-equivariant quadratic vector field on K^4:
    Q(x0, x1, x2, x3) = (x0^2 - 2*x0*x1, x1^2 - 2*x0*x1, x2^2 - 2*x2*x3, x3^2 - 2*x2*x3). -/
def g2SuperflowVF {K : Type} [CRing K] : QuadVF K 4 where
  coeff r i j :=
    match r.val, i.val, j.val with
    | 0, 0, 0 => CRing.one
    | 0, 0, 1 => CRing.neg (CRing.ofNat 2)
    | 1, 0, 1 => CRing.neg (CRing.ofNat 2)
    | 1, 1, 1 => CRing.one
    | 2, 2, 2 => CRing.one
    | 2, 2, 3 => CRing.neg (CRing.ofNat 2)
    | 3, 2, 3 => CRing.neg (CRing.ofNat 2)
    | 3, 3, 3 => CRing.one
    | _, _, _ => CRing.zero

theorem g2SuperflowVF_eval {K : Type} [CRing K] (x : Fin 4 → K) (r : Fin 4) :
    g2SuperflowVF.eval x r =
      match r.val with
      | 0 => CRing.sub (CRing.mul (x 0) (x 0)) (CRing.add (CRing.mul (x 0) (x 1)) (CRing.mul (x 0) (x 1)))
      | 1 => CRing.sub (CRing.mul (x 1) (x 1)) (CRing.add (CRing.mul (x 0) (x 1)) (CRing.mul (x 0) (x 1)))
      | 2 => CRing.sub (CRing.mul (x 2) (x 2)) (CRing.add (CRing.mul (x 2) (x 3)) (CRing.mul (x 2) (x 3)))
      | _ => CRing.sub (CRing.mul (x 3) (x 3)) (CRing.add (CRing.mul (x 2) (x 3)) (CRing.mul (x 2) (x 3))) := by
  (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
    simp [QuadVF.eval, finSum, g2SuperflowVF, CRing.sub, CRing.zero_mul, CRing.one_mul,
      CRing.neg_mul, CRing.two_mul, CRing.zero_add, CRing.add_zero] <;>
    try rw [CRing.add_comm]

theorem g2SuperflowVF_nonzero {K : Type} [CField K] :
    ∃ x r, (g2SuperflowVF (K := K)).eval x r ≠ CRing.zero := by
  refine ⟨stdBasis ⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
  rw [QuadVF.eval_basis]
  exact Ne.symm CField.zero_ne_one

theorem cr_step1 {K : Type} [CRing K] (a b : K) :
    CRing.add a (CRing.add (CRing.add b (CRing.neg a)) (CRing.add b (CRing.neg a))) =
    CRing.add (CRing.neg a) (CRing.add b b) := by
  rw [← CRing.add_assoc a (CRing.add b (CRing.neg a)),
      CRing.add_comm a (CRing.add b (CRing.neg a)),
      CRing.add_assoc b (CRing.neg a) a, CRing.add_left_neg, CRing.add_zero,
      ← CRing.add_assoc b b (CRing.neg a), CRing.add_comm (CRing.add b b) (CRing.neg a)]

theorem cr_step2 {K : Type} [CRing K] (a b c : K) :
    CRing.add (CRing.add (CRing.add a (CRing.neg b)) (CRing.add (CRing.neg b) c))
              (CRing.add (CRing.add b (CRing.neg c)) (CRing.add b (CRing.neg c))) =
    CRing.add (CRing.add a (CRing.neg (CRing.add b b)))
              (CRing.add (CRing.neg c) (CRing.add b b)) := by
  have hL : CRing.add (CRing.add (CRing.add a (CRing.neg b)) (CRing.add (CRing.neg b) c))
                      (CRing.add (CRing.add b (CRing.neg c)) (CRing.add b (CRing.neg c))) =
            CRing.add a (CRing.neg c) := by
    rw [CRing.add_assoc a (CRing.neg b), CRing.add_assoc a]
    apply congrArg (CRing.add a)
    -- Goal: ((-b + (-b + c)) + ((b + -c) + (b + -c))) = -c
    have hbc : CRing.add (CRing.add (CRing.neg b) c) (CRing.add b (CRing.neg c)) = CRing.zero := by
      rw [CRing.add_assoc (CRing.neg b) c (CRing.add b (CRing.neg c)),
          CRing.add_comm b (CRing.neg c), ← CRing.add_assoc c (CRing.neg c) b,
          CRing.add_right_neg, CRing.zero_add, CRing.add_left_neg]
    have hbb : CRing.add (CRing.neg b) (CRing.add b (CRing.neg c)) = CRing.neg c := by
      rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add]
    rw [CRing.add_assoc (CRing.neg b) (CRing.add (CRing.neg b) c),
        ← CRing.add_assoc (CRing.add (CRing.neg b) c) (CRing.add b (CRing.neg c)),
        hbc, CRing.zero_add, hbb]
  have hR : CRing.add (CRing.add a (CRing.neg (CRing.add b b)))
                      (CRing.add (CRing.neg c) (CRing.add b b)) =
            CRing.add a (CRing.neg c) := by
    rw [CRing.add_assoc a, CRing.add_comm (CRing.neg c) (CRing.add b b),
        ← CRing.add_assoc (CRing.neg (CRing.add b b)) (CRing.add b b) (CRing.neg c),
        CRing.add_left_neg, CRing.zero_add]
  rw [hL, hR]

/-- Helper: `g2SuperflowVF` is equivariant under the 3 generators `g1Act`, `g2Act`, `sAct`. -/
theorem g2SuperflowVF_eqv_g1 {K : Type} [CRing K] (x : Fin 4 → K) (r : Fin 4) :
    g2SuperflowVF.eval (g1Act x) r = g1Act (g2SuperflowVF.eval x) r := by
  rw [g2SuperflowVF_eval]
  (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
  · simp [g1Act, g2SuperflowVF_eval, CRing.sub, CRing.neg_mul,
      CRing.left_distrib, CRing.mul_neg, CRing.neg_add, CRing.neg_neg]
    rw [CRing.mul_comm (x 1) (x 0)]
    exact cr_step1 (CRing.mul (x 1) (x 1)) (CRing.mul (x 0) (x 1))
  · simp [g1Act, g2SuperflowVF_eval, CRing.sub, CRing.left_distrib, CRing.right_distrib,
      CRing.mul_neg, CRing.neg_mul, CRing.neg_add, CRing.neg_neg]
    rw [CRing.mul_comm (x 1) (x 0), ← CRing.neg_add (CRing.mul (x 0) (x 1)) (CRing.mul (x 0) (x 1))]
    exact cr_step2 (CRing.mul (x 0) (x 0)) (CRing.mul (x 0) (x 1)) (CRing.mul (x 1) (x 1))
  · simp [g1Act, g2SuperflowVF_eval]
  · simp [g1Act, g2SuperflowVF_eval]

theorem g2SuperflowVF_eqv_g2 {K : Type} [CRing K] (x : Fin 4 → K) (r : Fin 4) :
    g2SuperflowVF.eval (g2Act x) r = g2Act (g2SuperflowVF.eval x) r := by
  rw [g2SuperflowVF_eval]
  (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
  · simp [g2Act, g2SuperflowVF_eval]
  · simp [g2Act, g2SuperflowVF_eval]
  · simp [g2Act, g2SuperflowVF_eval, CRing.sub, CRing.neg_mul,
      CRing.left_distrib, CRing.mul_neg, CRing.neg_add, CRing.neg_neg]
    rw [CRing.mul_comm (x 3) (x 2)]
    exact cr_step1 (CRing.mul (x 3) (x 3)) (CRing.mul (x 2) (x 3))
  · simp [g2Act, g2SuperflowVF_eval, CRing.sub, CRing.left_distrib, CRing.right_distrib,
      CRing.mul_neg, CRing.neg_mul, CRing.neg_add, CRing.neg_neg]
    rw [CRing.mul_comm (x 3) (x 2), ← CRing.neg_add (CRing.mul (x 2) (x 3)) (CRing.mul (x 2) (x 3))]
    exact cr_step2 (CRing.mul (x 2) (x 2)) (CRing.mul (x 2) (x 3)) (CRing.mul (x 3) (x 3))

theorem g2SuperflowVF_eqv_s {K : Type} [CRing K] (x : Fin 4 → K) (r : Fin 4) :
    g2SuperflowVF.eval (sAct x) r = sAct (g2SuperflowVF.eval x) r := by
  (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, g2SuperflowVF_eval]
  · rw [CRing.mul_comm (x 1) (x 0)]
  · rw [CRing.mul_comm (x 1) (x 0)]

/-- Helper: `mat4Act` respects `mat4Mul`. -/
theorem mat4Act_mul {K : Type} [CRing K] (A B : Mat4) (v : Fin 4 → K) :
    mat4Act (mat4Mul A B) v = mat4Act A (mat4Act B v) := by
  have hnat_add : ∀ m n : Nat, CRing.ofNat (K := K) (m + n) = CRing.add (CRing.ofNat m) (CRing.ofNat n) := by
    intro m n; induction n with
    | zero => simp only [Nat.add_zero, CRing.ofNat, CRing.add_zero]
    | succ k ih =>
      change CRing.add (CRing.ofNat (m + k)) CRing.one = CRing.add (CRing.ofNat m) (CRing.add (CRing.ofNat k) CRing.one)
      rw [ih, CRing.add_assoc]
  have hofInt_add : ∀ a b : Int, CRing.ofInt (K := K) (a + b) = CRing.add (CRing.ofInt a) (CRing.ofInt b) := by
    have hsub : ∀ m n : Nat, CRing.ofInt (K := K) (Int.ofNat m - Int.ofNat n) =
        CRing.sub (CRing.ofNat m) (CRing.ofNat n) := by
      intro m n
      by_cases h : n ≤ m
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        have h1 : Int.ofNat (n + d) - Int.ofNat n = Int.ofNat d := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [h1, CRing.ofInt, hnat_add, CRing.sub, CRing.add_comm (CRing.ofNat n),
            CRing.add_assoc, CRing.add_right_neg, CRing.add_zero]
      · have hlt : m < n := Nat.lt_of_not_le h
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
        have h1 : Int.ofNat m - Int.ofNat n = Int.negSucc d := by
          rw [hd]; simp only [Int.ofNat_eq_natCast]; omega
        rw [h1, CRing.ofInt, hd, CRing.sub]
        have h2 : CRing.ofNat (K := K) (m + d + 1) = CRing.add (CRing.ofNat m) (CRing.ofNat (d + 1)) := by
          rw [Nat.add_assoc, hnat_add]
        rw [h2, CRing.neg_add, CRing.add_comm (CRing.neg (CRing.ofNat m)),
            CRing.add_comm (CRing.ofNat m), CRing.add_assoc, CRing.add_left_neg, CRing.add_zero]
    intro a b
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change CRing.ofNat (m + n) = CRing.add (CRing.ofNat m) (CRing.ofNat n)
        exact hnat_add m n
      | negSucc n =>
        have h1 : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [h1, hsub]
        rfl
    | negSucc m =>
      cases b with
      | ofNat n =>
        have h1 : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [h1, hsub, CRing.sub, CRing.add_comm]
        rfl
      | negSucc n =>
        have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
        rw [h1]
        have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
        change CRing.neg (CRing.ofNat (m + n + 1 + 1)) =
               CRing.add (CRing.neg (CRing.ofNat (m + 1))) (CRing.neg (CRing.ofNat (n + 1)))
        rw [h2, hnat_add, CRing.neg_add]
  have hofInt_mul : ∀ a b : Int, CRing.ofInt (K := K) (a * b) = CRing.mul (CRing.ofInt a) (CRing.ofInt b) := by
    have hnat_mul : ∀ m n : Nat, CRing.ofNat (K := K) (m * n) = CRing.mul (CRing.ofNat m) (CRing.ofNat n) := by
      intro m n; induction n with
      | zero => simp only [Nat.mul_zero, CRing.ofNat, CRing.mul_zero]
      | succ k ih =>
        rw [Nat.mul_succ, hnat_add, ih, CRing.ofNat, CRing.left_distrib, CRing.mul_one]
    have hofInt_neg : ∀ z : Int, CRing.ofInt (K := K) (-z) = CRing.neg (CRing.ofInt z) := by
      intro z; cases z with
      | ofNat m =>
        cases m with
        | zero => exact CRing.neg_zero.symm
        | succ k => rfl
      | negSucc m =>
        change CRing.ofNat (m + 1) = CRing.neg (CRing.neg (CRing.ofNat (m + 1)))
        exact (CRing.neg_neg _).symm
    intro a b
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n => exact hnat_mul m n
      | negSucc n =>
        have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
          change (m : Int) * (-(↑(n + 1) : Int)) = -((m * (n + 1) : Nat) : Int)
          rw [Int.mul_neg, Int.natCast_mul]
        rw [h1, hofInt_neg]
        change CRing.neg (CRing.ofNat (m * (n + 1))) = CRing.mul (CRing.ofNat m) (CRing.neg (CRing.ofNat (n + 1)))
        rw [CRing.mul_neg, hnat_mul]
    | negSucc m =>
      cases b with
      | ofNat n =>
        have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
          change (-(↑(m + 1) : Int)) * (n : Int) = -(((m + 1) * n : Nat) : Int)
          rw [Int.neg_mul, Int.natCast_mul]
        rw [h1, hofInt_neg]
        change CRing.neg (CRing.ofNat ((m + 1) * n)) = CRing.mul (CRing.neg (CRing.ofNat (m + 1))) (CRing.ofNat n)
        rw [CRing.neg_mul, hnat_mul]
      | negSucc n =>
        have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
          change (-(↑(m + 1) : Int)) * (-(↑(n + 1) : Int)) = (((m + 1) * (n + 1) : Nat) : Int)
          rw [Int.neg_mul_neg, Int.natCast_mul]
        rw [h1]
        change CRing.ofNat ((m + 1) * (n + 1)) =
               CRing.mul (CRing.neg (CRing.ofNat (m + 1))) (CRing.neg (CRing.ofNat (n + 1)))
        rw [CRing.neg_mul_neg, hnat_mul]
  -- Now expand 4x4 matrix-vector product using distributivity and associativity
  funext i
  simp only [mat4Act, mat4Mul, hofInt_add, hofInt_mul]
  -- Helper to rearrange a 4x4 sum: sum_j (sum_k a_k * b_{k,j}) * v_j = sum_k a_k * (sum_j b_{k,j} * v_j)
  have h44 : ∀ (a0 a1 a2 a3 : K) (f0 f1 f2 f3 : Fin 4 → K),
      CRing.add
        (CRing.add (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.mul a0 (f0 0)) (CRing.mul a1 (f1 0))) (CRing.mul a2 (f2 0))) (CRing.mul a3 (f3 0))) (v 0))
                   (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.mul a0 (f0 1)) (CRing.mul a1 (f1 1))) (CRing.mul a2 (f2 1))) (CRing.mul a3 (f3 1))) (v 1)))
        (CRing.add (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.mul a0 (f0 2)) (CRing.mul a1 (f1 2))) (CRing.mul a2 (f2 2))) (CRing.mul a3 (f3 2))) (v 2))
                   (CRing.mul (CRing.add (CRing.add (CRing.add (CRing.mul a0 (f0 3)) (CRing.mul a1 (f1 3))) (CRing.mul a2 (f2 3))) (CRing.mul a3 (f3 3))) (v 3)))
      =
      CRing.add
        (CRing.add (CRing.mul a0 (CRing.add (CRing.add (CRing.mul (f0 0) (v 0)) (CRing.mul (f0 1) (v 1))) (CRing.add (CRing.mul (f0 2) (v 2)) (CRing.mul (f0 3) (v 3)))))
                   (CRing.mul a1 (CRing.add (CRing.add (CRing.mul (f1 0) (v 0)) (CRing.mul (f1 1) (v 1))) (CRing.add (CRing.mul (f1 2) (v 2)) (CRing.mul (f1 3) (v 3))))))
        (CRing.add (CRing.mul a2 (CRing.add (CRing.add (CRing.mul (f2 0) (v 0)) (CRing.mul (f2 1) (v 1))) (CRing.add (CRing.mul (f2 2) (v 2)) (CRing.mul (f2 3) (v 3)))))
                   (CRing.mul a3 (CRing.add (CRing.add (CRing.mul (f3 0) (v 0)) (CRing.mul (f3 1) (v 1))) (CRing.add (CRing.mul (f3 2) (v 2)) (CRing.mul (f3 3) (v 3)))))) := by
    intro a0 a1 a2 a3 f0 f1 f2 f3
    have hcol : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : K),
        CRing.add (CRing.add (CRing.add (CRing.add x0 x1) x2) x3)
                  (CRing.add (CRing.add (CRing.add y0 y1) y2) y3) =
        CRing.add (CRing.add (CRing.add (CRing.add x0 y0) (CRing.add x1 y1))
                             (CRing.add x2 y2)) (CRing.add x3 y3) := by
      intro x0 x1 x2 x3 y0 y1 y2 y3
      have h2 : ∀ p q r s : K, CRing.add (CRing.add p q) (CRing.add r s) =
          CRing.add (CRing.add p r) (CRing.add q s) := by
        intro p q r s
        rw [CRing.add_assoc, ← CRing.add_assoc q r s, CRing.add_comm q r,
            CRing.add_assoc r q s, ← CRing.add_assoc p r]
      rw [h2 (CRing.add (CRing.add x0 x1) x2) x3 (CRing.add (CRing.add y0 y1) y2) y3]
      apply congrArg (fun z => CRing.add z (CRing.add x3 y3))
      rw [h2 (CRing.add x0 x1) x2 (CRing.add y0 y1) y2]
      apply congrArg (fun z => CRing.add z (CRing.add x2 y2))
      exact h2 x0 x1 y0 y1
    simp only [CRing.right_distrib, CRing.left_distrib, CRing.mul_assoc]
    rw [hcol (CRing.mul a0 (CRing.mul (f0 0) (v 0))) (CRing.mul a1 (CRing.mul (f1 0) (v 0)))
             (CRing.mul a2 (CRing.mul (f2 0) (v 0))) (CRing.mul a3 (CRing.mul (f3 0) (v 0)))
             (CRing.mul a0 (CRing.mul (f0 1) (v 1))) (CRing.mul a1 (CRing.mul (f1 1) (v 1)))
             (CRing.mul a2 (CRing.mul (f2 1) (v 1))) (CRing.mul a3 (CRing.mul (f3 1) (v 1))),
        hcol (CRing.mul a0 (CRing.mul (f0 2) (v 2))) (CRing.mul a1 (CRing.mul (f1 2) (v 2)))
             (CRing.mul a2 (CRing.mul (f2 2) (v 2))) (CRing.mul a3 (CRing.mul (f3 2) (v 2)))
             (CRing.mul a0 (CRing.mul (f0 3) (v 3))) (CRing.mul a1 (CRing.mul (f1 3) (v 3)))
             (CRing.mul a2 (CRing.mul (f2 3) (v 3))) (CRing.mul a3 (CRing.mul (f3 3) (v 3))),
        hcol]
    rw [CRing.add_assoc (CRing.add _ _)]
  exact h44 (CRing.ofInt (A i 0)) (CRing.ofInt (A i 1)) (CRing.ofInt (A i 2)) (CRing.ofInt (A i 3))
            (fun j => CRing.ofInt (B 0 j)) (fun j => CRing.ofInt (B 1 j))
            (fun j => CRing.ofInt (B 2 j)) (fun j => CRing.ofInt (B 3 j))

theorem mat4Act_id {K : Type} [CRing K] (v : Fin 4 → K) : mat4Act mat4Id v = v := by
  funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
    simp [mat4Act, mat4Id, ofInt_zero, ofInt_one, CRing.zero_mul, CRing.one_mul,
      CRing.zero_add, CRing.add_zero]

/-- Equivariance of `g2SuperflowVF` under ALL 36 elements of G2. -/
theorem g2SuperflowVF_eqv {K : Type} [CRing K] (g : G2Elem) (x : Fin 4 → K) (r : Fin 4) :
    g2SuperflowVF.eval (g2ActElem g x) r = g2ActElem g (g2SuperflowVF.eval x) r := by
  -- Express g2ActElem g as iterated composition of g1Act, g2Act, sAct
  have hpow : ∀ (M : Mat4) (actM : (Fin 4 → K) → (Fin 4 → K)),
      (∀ u, mat4Act M u = actM u) →
      (∀ u r, g2SuperflowVF.eval (actM u) r = actM (g2SuperflowVF.eval u) r) →
      ∀ (k : Nat) (u : Fin 4 → K) (r : Fin 4),
        g2SuperflowVF.eval (mat4Act (mat4Pow M k) u) r =
        mat4Act (mat4Pow M k) (g2SuperflowVF.eval u) r := by
    intro M actM hM heqv k
    induction k with
    | zero =>
      intro u r; rw [mat4Pow, mat4Act_id, mat4Act_id]
    | succ m ih =>
      intro u r
      rw [mat4Pow, mat4Act_mul, mat4Act_mul, hM]
      have h1 : g2SuperflowVF.eval (mat4Act (mat4Pow M m) (actM u)) r =
                mat4Act (mat4Pow M m) (g2SuperflowVF.eval (actM u)) r := ih (actM u) r
      rw [h1]
      have h2 : g2SuperflowVF.eval (actM u) = actM (g2SuperflowVF.eval u) := funext (heqv u)
      rw [h2, ← hM]
  have hg1_m : ∀ u : Fin 4 → K, mat4Act g1Mat u = g1Act u := by
    intro u; funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
      simp [mat4Act, g1Mat, g1Act, ofInt_zero, ofInt_one, ofInt_neg_one, CRing.sub,
        CRing.zero_mul, CRing.one_mul, CRing.neg_mul, CRing.zero_add, CRing.add_zero]
  have hg2_m : ∀ u : Fin 4 → K, mat4Act g2Mat u = g2Act u := by
    intro u; funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
      simp [mat4Act, g2Mat, g2Act, ofInt_zero, ofInt_one, ofInt_neg_one, CRing.sub,
        CRing.zero_mul, CRing.one_mul, CRing.neg_mul, CRing.zero_add, CRing.add_zero]
  have hs_m : ∀ u : Fin 4 → K, mat4Act sMat u = sAct u := by
    intro u; funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
      simp [mat4Act, sMat, sAct, ofInt_zero, ofInt_one,
        CRing.zero_mul, CRing.one_mul, CRing.zero_add, CRing.add_zero]
  unfold g2ActElem g2ToMat
  rw [mat4Act_mul, mat4Act_mul, mat4Act_mul, mat4Act_mul]
  rw [hpow g1Mat g1Act hg1_m g2SuperflowVF_eqv_g1 g.a.val]
  have h2 : g2SuperflowVF.eval (mat4Act (mat4Pow g2Mat g.b.val) (mat4Act (mat4Pow sMat g.r.val) x)) =
            mat4Act (mat4Pow g2Mat g.b.val) (g2SuperflowVF.eval (mat4Act (mat4Pow sMat g.r.val) x)) :=
    funext (hpow g2Mat g2Act hg2_m g2SuperflowVF_eqv_g2 g.b.val _)
  rw [h2]
  have h3 : g2SuperflowVF.eval (mat4Act (mat4Pow sMat g.r.val) x) =
            mat4Act (mat4Pow sMat g.r.val) (g2SuperflowVF.eval x) :=
    funext (hpow sMat sAct hs_m g2SuperflowVF_eqv_s g.r.val _)
  rw [h3]

/-- Uniqueness of G2-equivariant 2-homogeneous polynomial vector fields over ANY
    commutative ring K with 2 and 3 non-zero-divisors (in particular Q, R, C). -/
theorem g2SuperflowVF_unique {K : Type} [CRing K] [CharNot23 K] (P : QuadVF K 4)
    (hP : ∀ g x r, P.eval (g2ActElem g x) r = g2ActElem g (P.eval x) r) :
    ∃ lam : K, ∀ x r, P.eval x r = CRing.mul lam (g2SuperflowVF.eval x r) := by
  -- Extract equivariance under the 3 generators g1, g2, s
  have hg1 : ∀ x r, P.eval (g1Act x) r = g1Act (P.eval x) r := by
    intro x r; rw [g1Act_eq_elem, g1Act_eq_elem]; exact hP _ x r
  have hg2 : ∀ x r, P.eval (g2Act x) r = g2Act (P.eval x) r := by
    intro x r; rw [g2Act_eq_elem, g2Act_eq_elem]; exact hP _ x r
  have hs : ∀ x r, P.eval (sAct x) r = sAct (P.eval x) r := by
    intro x r; rw [sAct_eq_elem, sAct_eq_elem]; exact hP _ x r
  -- Helper: evaluate P at any explicit vector v by expanding QuadVF.eval
  -- First, from s-equivariance, express P.eval x 1, P.eval x 2, P.eval x 3 in terms of P.eval _ 0:
  -- s(P(x)) = (P2(x), P3(x), P1(x), P0(x)), and P(s(x)) = P(x2, x3, x1, x0).
  have hP2 : ∀ x, P.eval x 2 = P.eval (sAct x) 0 := by
    intro x; exact (hs x 0).symm
  have hP3 : ∀ x, P.eval x 3 = P.eval (sAct x) 1 := by
    intro x; exact (hs x 1).symm
  have hP1 : ∀ x, P.eval x 1 = P.eval (sAct x) 2 := by
    intro x; exact (hs x 2).symm
  -- Hence P1(x0,x1,x2,x3) = P0(s^2(x)) = P0(x1,x0,x3,x2)!
  have hP1_s2 : ∀ x, P.eval x 1 = P.eval (sAct (sAct x)) 0 := by
    intro x; rw [hP1, hP2]
  -- Helper to extract coefficients of P_0 from g2-invariance: P0(x0, x1, -x3, x2 - x3) = P0(x0, x1, x2, x3)
  have hg2_0 : ∀ x, P.eval (g2Act x) 0 = P.eval x 0 := fun x => hg2 x 0
  -- Let c i j := P.coeff 0 i j for i <= j
  let c := P.coeff 0
  -- 1. Evaluate hg2_0 at e2 = (0,0,1,0): g2(e2) = (0,0,0,1) = e3 => c 3 3 = c 2 2
  have hc33 : c 3 3 = c 2 2 := by
    have h := hg2_0 (stdBasis 2)
    have hg : g2Act (stdBasis (K := K) 2) = stdBasis 3 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
        simp [g2Act, stdBasis, CRing.neg_zero, CRing.sub_zero]
    rw [hg, QuadVF.eval_basis, QuadVF.eval_basis] at h
    exact h
  -- 2. Evaluate hg2_0 at e3 = (0,0,0,1): g2(e3) = (0,0,-1,-1) => c 2 2 + c 2 3 + c 3 3 = c 3 3 => c 2 2 + c 2 3 = 0
  have hc23 : c 2 3 = CRing.neg (c 2 2) := by
    have h := hg2_0 (stdBasis 3)
    have hval : P.eval (g2Act (stdBasis 3)) 0 = CRing.add (CRing.add (c 2 2) (c 2 3)) (c 3 3) := by
      simp [QuadVF.eval, finSum, g2Act, stdBasis, CRing.sub, CRing.zero_add, CRing.add_zero,
        CRing.zero_mul, CRing.mul_zero, CRing.neg_mul_neg, CRing.mul_one, c]
    rw [hval, QuadVF.eval_basis] at h
    have h1 : CRing.add (c 2 2) (c 2 3) = CRing.zero := by
      have h2 : CRing.add (CRing.add (c 2 2) (c 2 3)) (c 3 3) = CRing.add CRing.zero (c 3 3) := by
        rw [h, CRing.zero_add]
      exact CRing.add_right_cancel h2
    exact (CRing.neg_eq_of_add_eq_zero h1).symm
  -- 3. Now use g1-equivariance at e2 = (0,0,1,0):
  --    g1(e2) = e2, and (g1(P(e2)))_0 = -P_1(e2) = -P_0(s^2(e2)) = -P_0(e3) = -c 3 3 = -c 2 2!
  --    So c 2 2 = -c 2 2 => c 2 2 + c 2 2 = 0 => c 2 2 = 0!
  have hc22 : c 2 2 = CRing.zero := by
    have h := hg1 (stdBasis 2) 0
    have hg : g1Act (stdBasis (K := K) 2) = stdBasis 2 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
        simp [g1Act, stdBasis, CRing.neg_zero, CRing.sub_self]
    have hs2 : sAct (sAct (stdBasis (K := K) 2)) = stdBasis 3 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, stdBasis]
    rw [hg] at h
    simp only [g1Act] at h
    rw [hP1_s2, hs2, QuadVF.eval_basis, QuadVF.eval_basis] at h
    change c 2 2 = CRing.neg (c 3 3) at h
    rw [hc33] at h
    apply CharNot23.two_cancel
    have h1 : CRing.add (c 2 2) (c 2 2) = CRing.add (c 2 2) (CRing.neg (c 2 2)) := by
      conv => lhs; arg 2; rw [h]
    rw [h1, CRing.add_right_neg]
  have hc33_0 : c 3 3 = CRing.zero := by rw [hc33, hc22]
  have hc23_0 : c 2 3 = CRing.zero := by rw [hc23, hc22, CRing.neg_zero]
  -- 4. Mixed terms c 0 2, c 0 3: use hg2_0 at e0+e2 and e0+e3!
  --    At e0+e2: g2(e0+e2) = e0+e3 => c 0 0 + c 0 3 + c 3 3 = c 0 0 + c 0 2 + c 2 2 => c 0 3 = c 0 2!
  have hc03_eq : c 0 3 = c 0 2 := by
    have h := hg2_0 (stdBasisPair 0 2)
    have hg : g2Act (stdBasisPair (K := K) 0 2) = stdBasisPair 0 3 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
        simp [g2Act, stdBasisPair, stdBasis, CRing.add_zero, CRing.zero_add,
          CRing.neg_zero, CRing.sub_zero]
    rw [hg, P.eval_basis_pair 0 3 0 (by decide), P.eval_basis_pair 0 2 0 (by decide)] at h
    change CRing.add (CRing.add (c 0 0) (c 0 3)) (c 3 3) =
           CRing.add (CRing.add (c 0 0) (c 0 2)) (c 2 2) at h
    rw [hc33_0, hc22, CRing.add_zero, CRing.add_zero] at h
    exact CRing.add_left_cancel h
  --    At e0+e3: g2(e0+e3) = (1, 0, -1, -1) => c 0 0 - c 0 2 - c 0 3 + 0 = c 0 0 + c 0 3 + 0
  --    => -c 0 2 - c 0 3 = c 0 3 => 3 * c 0 2 = 0 => c 0 2 = 0!
  have hc02 : c 0 2 = CRing.zero := by
    have h := hg2_0 (stdBasisPair 0 3)
    have hval : P.eval (g2Act (stdBasisPair 0 3)) 0 =
        CRing.add (CRing.add (c 0 0) (CRing.neg (c 0 2))) (CRing.neg (c 0 3)) := by
      simp [QuadVF.eval, finSum, g2Act, stdBasisPair, stdBasis, CRing.sub,
        CRing.zero_add, CRing.add_zero, CRing.neg_zero, CRing.mul_zero,
        CRing.mul_one, CRing.mul_neg, c, hc22, hc23_0, hc33_0]
    rw [hval, P.eval_basis_pair 0 3 0 (by decide)] at h
    change CRing.add (CRing.add (c 0 0) (CRing.neg (c 0 2))) (CRing.neg (c 0 3)) =
           CRing.add (CRing.add (c 0 0) (c 0 3)) (c 3 3) at h
    rw [hc33_0, CRing.add_zero, CRing.add_assoc (c 0 0)] at h
    have h1 : CRing.add (CRing.neg (c 0 2)) (CRing.neg (c 0 3)) = c 0 3 := CRing.add_left_cancel h
    rw [hc03_eq] at h1
    apply CharNot23.three_cancel
    have h2 : CRing.add (CRing.add (c 0 2) (c 0 2)) (CRing.add (CRing.neg (c 0 2)) (CRing.neg (c 0 2))) =
              CRing.add (CRing.add (c 0 2) (c 0 2)) (c 0 2) := congrArg (CRing.add _) h1
    rw [← CRing.neg_add, CRing.add_right_neg] at h2
    exact h2.symm
  have hc03 : c 0 3 = CRing.zero := by rw [hc03_eq, hc02]
  -- 5. Mixed terms c 1 2, c 1 3: exact same argument with e1+e2 and e1+e3!
  have hc13_eq : c 1 3 = c 1 2 := by
    have h := hg2_0 (stdBasisPair 1 2)
    have hg : g2Act (stdBasisPair (K := K) 1 2) = stdBasisPair 1 3 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
        simp [g2Act, stdBasisPair, stdBasis, CRing.add_zero, CRing.zero_add,
          CRing.neg_zero, CRing.sub_zero]
    rw [hg, P.eval_basis_pair 1 3 0 (by decide), P.eval_basis_pair 1 2 0 (by decide)] at h
    change CRing.add (CRing.add (c 1 1) (c 1 3)) (c 3 3) =
           CRing.add (CRing.add (c 1 1) (c 1 2)) (c 2 2) at h
    rw [hc33_0, hc22, CRing.add_zero, CRing.add_zero] at h
    exact CRing.add_left_cancel h
  have hc12 : c 1 2 = CRing.zero := by
    have h := hg2_0 (stdBasisPair 1 3)
    have hval : P.eval (g2Act (stdBasisPair 1 3)) 0 =
        CRing.add (CRing.add (c 1 1) (CRing.neg (c 1 2))) (CRing.neg (c 1 3)) := by
      simp [QuadVF.eval, finSum, g2Act, stdBasisPair, stdBasis, CRing.sub,
        CRing.zero_add, CRing.add_zero, CRing.neg_zero, CRing.mul_zero,
        CRing.mul_one, CRing.mul_neg, c, hc22, hc23_0, hc33_0]
    rw [hval, P.eval_basis_pair 1 3 0 (by decide)] at h
    change CRing.add (CRing.add (c 1 1) (CRing.neg (c 1 2))) (CRing.neg (c 1 3)) =
           CRing.add (CRing.add (c 1 1) (c 1 3)) (c 3 3) at h
    rw [hc33_0, CRing.add_zero, CRing.add_assoc (c 1 1)] at h
    have h1 : CRing.add (CRing.neg (c 1 2)) (CRing.neg (c 1 3)) = c 1 3 := CRing.add_left_cancel h
    rw [hc13_eq] at h1
    apply CharNot23.three_cancel
    have h2 : CRing.add (CRing.add (c 1 2) (c 1 2)) (CRing.add (CRing.neg (c 1 2)) (CRing.neg (c 1 2))) =
              CRing.add (CRing.add (c 1 2) (c 1 2)) (c 1 2) := congrArg (CRing.add _) h1
    rw [← CRing.neg_add, CRing.add_right_neg] at h2
    exact h2.symm
  have hc13 : c 1 3 = CRing.zero := by rw [hc13_eq, hc12]
  -- 6. Now determine c 1 1 and c 0 1 from g1-equivariance!
  --    At e0 = (1,0,0,0): g1(e0) = e1, and (g1(P(e0)))_0 = -P_1(e0) = -P_0(s^2(e0)) = -P_0(e1) = -c 1 1!
  --    So c 1 1 = -c 1 1 => c 1 1 = 0!
  have hc11 : c 1 1 = CRing.zero := by
    have h := hg1 (stdBasis 0) 0
    have hg : g1Act (stdBasis (K := K) 0) = stdBasis 1 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
        simp [g1Act, stdBasis, CRing.neg_zero, CRing.sub_zero]
    have hs2 : sAct (sAct (stdBasis (K := K) 0)) = stdBasis 1 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, stdBasis]
    rw [hg] at h
    simp only [g1Act] at h
    rw [hP1_s2, hs2, QuadVF.eval_basis, QuadVF.eval_basis] at h
    change c 1 1 = CRing.neg (c 1 1) at h
    apply CharNot23.two_cancel
    have h1 : CRing.add (c 1 1) (c 1 1) = CRing.add (c 1 1) (CRing.neg (c 1 1)) := by
      conv => lhs; arg 2; rw [h]
    rw [h1, CRing.add_right_neg]
  --    At e1 = (0,1,0,0): g1(e1) = (-1,-1,0,0) => P_0(-1,-1,0,0) = c 0 0 + c 0 1 + c 1 1 = c 0 0 + c 0 1.
  --    And (g1(P(e1)))_0 = -P_1(e1) = -P_0(s^2(e1)) = -P_0(e0) = -c 0 0!
  --    So c 0 0 + c 0 1 = -c 0 0 => c 0 1 = -(c 0 0 + c 0 0)!
  have hc01 : c 0 1 = CRing.neg (CRing.add (c 0 0) (c 0 0)) := by
    have h := hg1 (stdBasis 1) 0
    have hval : P.eval (g1Act (stdBasis 1)) 0 = CRing.add (CRing.add (c 0 0) (c 0 1)) (c 1 1) := by
      simp [QuadVF.eval, finSum, g1Act, stdBasis, CRing.sub, CRing.zero_add, CRing.add_zero,
        CRing.mul_zero, CRing.neg_mul_neg, CRing.mul_one, c]
    have hs2 : sAct (sAct (stdBasis (K := K) 1)) = stdBasis 0 := by
      funext i; (first | (guard_hyp i : Fin 2; rcases fin2_cases_thm i with h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 3; rcases fin3_cases_thm i with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp i : Fin 4; rcases fin4_cases_thm i with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [sAct, stdBasis]
    rw [hval] at h
    simp only [g1Act] at h
    rw [hP1_s2, hs2, QuadVF.eval_basis] at h
    change CRing.add (CRing.add (c 0 0) (c 0 1)) (c 1 1) = CRing.neg (c 0 0) at h
    rw [hc11, CRing.add_zero] at h
    symm
    apply CRing.neg_eq_of_add_eq_zero
    rw [CRing.add_assoc, h, CRing.add_right_neg]
  -- 7. Conclude P.eval x 0 = c 0 0 * g2SuperflowVF.eval x 0 for ALL x!
  have hP0_all : ∀ x : Fin 4 → K, P.eval x 0 = CRing.mul (c 0 0) (g2SuperflowVF.eval x 0) := by
    intro x
    rw [g2SuperflowVF_eval]
    simp [QuadVF.eval, finSum, CRing.sub, c,
      hc01, hc02, hc03, hc11, hc12, hc13, hc22, hc23_0, hc33_0,
      CRing.zero_mul, CRing.add_zero, CRing.zero_add, CRing.left_distrib,
      CRing.mul_neg, CRing.neg_mul, CRing.right_distrib, CRing.neg_add]
  -- 8. Conclude for all 4 components r in Fin 4 via s-equivariance!
  refine ⟨c 0 0, ?_⟩
  intro x r
  (first | (guard_hyp r : Fin 2; rcases fin2_cases_thm r with h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 3; rcases fin3_cases_thm r with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp r : Fin 4; rcases fin4_cases_thm r with h_fc | h_fc | h_fc | h_fc <;> subst h_fc))
  · exact hP0_all x
  · change P.eval x 1 = CRing.mul (c 0 0) (g2SuperflowVF.eval x 1)
    rw [hP1_s2, hP0_all]
    have hs2 : g2SuperflowVF.eval (sAct (sAct x)) 0 = g2SuperflowVF.eval x 1 := by
      simp [sAct, g2SuperflowVF_eval, CRing.mul_comm (x 1) (x 0)]
    rw [hs2]
  · change P.eval x 2 = CRing.mul (c 0 0) (g2SuperflowVF.eval x 2)
    rw [hP2, hP0_all]
    have hs1 : g2SuperflowVF.eval (sAct x) 0 = g2SuperflowVF.eval x 2 := by
      simp [sAct, g2SuperflowVF_eval]
    rw [hs1]
  · change P.eval x 3 = CRing.mul (c 0 0) (g2SuperflowVF.eval x 3)
    rw [hP3, hP1_s2, hP0_all]
    have hs3 : g2SuperflowVF.eval (sAct (sAct (sAct x))) 0 = g2SuperflowVF.eval x 3 := by
      simp [sAct, g2SuperflowVF_eval, CRing.mul_comm (x 3) (x 2)]
    rw [hs3]

/-- Main Theorem 1: G2 <= GL(4, Z) <= GL(4, R) (order 36, absolutely irreducible)
    possesses a polynomial superflow over any field K of characteristic != 2, 3 (in particular R),
    and |G2| = 36 < 48 = 2 * 4! (so psi_4 <= 36 / 24 = 3/2 < 2). -/
theorem theorem1_irreducible_n4_superflow {K : Type} [CField K] [CharNot23 K] :
    IsPolySuperflow (G := G2Elem) g2ActElem (g2SuperflowVF (K := K)) :=
  isPolySuperflow_of_unique g2ActElem g2SuperflowVF
    g2SuperflowVF_nonzero g2SuperflowVF_eqv g2SuperflowVF_unique

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem theorem1_order_strictly_less_than_two_fact4 :
    allG2.length < 2 * fact 4 := by
  decide

/-! ### Part 4: Theorem 2 — Universal Counterexample for ALL n >= 4 (H_n = D3 x C2, |H_n| = 12) -/

/-- Elements of H = D3 x C2 indexed by (a, b, c) in Fin 3 x Fin 2 x Fin 2 (12 elements). -/
structure H12Elem where
  a : Fin 3
  b : Fin 2
  c : Fin 2
  deriving DecidableEq

def allH12 : List H12Elem :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 2).flatMap fun b =>
      (List.finRange 2).map fun c => ⟨a, b, c⟩

theorem allH12_length : allH12.length = 12 := by decide
theorem allH12_nodup : allH12.Nodup := by decide

theorem allH12_mem (g : H12Elem) : g ∈ allH12 := by
  cases g with | mk a b c =>
  (first | (guard_hyp a : Fin 2; rcases fin2_cases_thm a with h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 3; rcases fin3_cases_thm a with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a : Fin 4; rcases fin4_cases_thm a with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b : Fin 2; rcases fin2_cases_thm b with h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 3; rcases fin3_cases_thm b with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b : Fin 4; rcases fin4_cases_thm b with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp c : Fin 2; rcases fin2_cases_thm c with h_fc | h_fc <;> subst h_fc) | (guard_hyp c : Fin 3; rcases fin3_cases_thm c with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp c : Fin 4; rcases fin4_cases_thm c with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> decide

/-- Generators of H_n = D3 x C2 acting on K^n (for any n >= 3):
    - rAct: acts by R = [[0,-1],[1,-1]] on (x0, x1) and identity on x_k (k >= 2).
    - jAct: swaps (x0, x1) and identity on x_k (k >= 2).
    - tauAct: identity on (x0, x1) and negates x_k (k >= 2). -/
def rAct {K : Type} [CRing K] {n : Nat} (hn : n ≥ 3) (x : Fin n → K) : Fin n → K :=
  fun i =>
    if i.val = 0 then CRing.neg (x ⟨1, by omega⟩)
    else if i.val = 1 then CRing.sub (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    else x i

def jAct {K : Type} [CRing K] {n : Nat} (hn : n ≥ 3) (x : Fin n → K) : Fin n → K :=
  fun i =>
    if i.val = 0 then x ⟨1, by omega⟩
    else if i.val = 1 then x ⟨0, by omega⟩
    else x i

def tauAct {K : Type} [CRing K] {n : Nat} (x : Fin n → K) : Fin n → K :=
  fun i =>
    if i.val < 2 then x i else CRing.neg (x i)

def iterAct {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterAct f k x)

def h12Act {K : Type} [CRing K] {n : Nat} (hn : n ≥ 3) (g : H12Elem) (x : Fin n → K) : Fin n → K :=
  iterAct (rAct hn) g.a.val (iterAct (jAct hn) g.b.val (iterAct tauAct g.c.val x))

/-- Group law on H12 = D3 x C2: (a1, b1, c1) * (a2, b2, c2).
    Since j * r * j = r^{-1}, if b1 = 1 then a2 is negated mod 3. -/
def h12Mul (x y : H12Elem) : H12Elem :=
  let a2' := if x.b.val = 0 then y.a.val else (3 - y.a.val) % 3
  ⟨⟨(x.a.val + a2') % 3, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.b.val + y.b.val) % 2, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.c.val + y.c.val) % 2, Nat.mod_lt _ (by omega)⟩⟩

/-- Faithfulness of H_n on K^n for every n >= 3 (over any field K of char != 2, 3):
    distinct elements of H12 act distinctly on K^n! -/
theorem h12Act_faithful {K : Type} [CField K] [CharNot23 K] {n : Nat} (hn : n ≥ 3) :
    ∀ g1 g2 : H12Elem, (∀ x : Fin n → K, h12Act hn g1 x = h12Act hn g2 x) → g1 = g2 := by
  have h01 : (CRing.one : K) ≠ CRing.zero := Ne.symm CField.zero_ne_one
  have hneg1_ne_1 : CRing.neg (CRing.one : K) ≠ CRing.one := by
    intro h
    have h2 : CRing.add (CRing.one : K) CRing.one = CRing.zero := by
      have : CRing.add (CRing.neg (CRing.one : K)) CRing.one = CRing.add CRing.one CRing.one :=
        congrArg (fun z => CRing.add z CRing.one) h
      rw [CRing.add_left_neg] at this; exact this.symm
    exact h01 (CharNot23.two_cancel CRing.one h2)
  have hneg1_ne_0 : CRing.neg (CRing.one : K) ≠ CRing.zero := by
    intro h
    have := congrArg CRing.neg h
    rw [CRing.neg_neg, CRing.neg_zero] at this
    exact h01 this
  intro g1 g2 heq
  -- Helper: rAct and jAct fix coordinate 2; tauAct fixes coordinates 0 and 1.
  have hr_fix2 : ∀ (k : Nat) (x : Fin n → K), iterAct (rAct hn) k x ⟨2, by omega⟩ = x ⟨2, by omega⟩ := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ m ih => intro x; simp [iterAct, rAct, ih]
  have hj_fix2 : ∀ (k : Nat) (x : Fin n → K), iterAct (jAct hn) k x ⟨2, by omega⟩ = x ⟨2, by omega⟩ := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ m ih => intro x; simp [iterAct, jAct, ih]
  -- First show g1.c = g2.c by evaluating at stdBasis ⟨2, by omega⟩ at index ⟨2, by omega⟩ (only 4 cases!)
  have hc : g1.c = g2.c := by
    have h2 := congrFun (heq (stdBasis ⟨2, by omega⟩)) ⟨2, by omega⟩
    unfold h12Act at h2
    rw [hr_fix2, hj_fix2, hr_fix2, hj_fix2] at h2
    cases g1 with | mk a1 b1 c1 =>
    cases g2 with | mk a2 b2 c2 =>
    simp only at h2 ⊢
    (first | (guard_hyp c1 : Fin 2; rcases fin2_cases_thm c1 with h_fc | h_fc <;> subst h_fc) | (guard_hyp c1 : Fin 3; rcases fin3_cases_thm c1 with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp c1 : Fin 4; rcases fin4_cases_thm c1 with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp c2 : Fin 2; rcases fin2_cases_thm c2 with h_fc | h_fc <;> subst h_fc) | (guard_hyp c2 : Fin 3; rcases fin3_cases_thm c2 with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp c2 : Fin 4; rcases fin4_cases_thm c2 with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> simp [iterAct, tauAct, stdBasis] at h2 ⊢
    all_goals first | rfl | exact absurd h2 hneg1_ne_1 | exact absurd h2.symm hneg1_ne_1
  -- Next show g1.a = g2.a and g1.b = g2.b by evaluating at e0 and e1 at coords 0 and 1
  have htau_fix01 : ∀ (k : Nat) (x : Fin n → K),
      (∀ i : Fin n, i.val ≥ 2 → x i = CRing.zero) → iterAct tauAct k x = x := by
    intro k; induction k with
    | zero => intro x _; rfl
    | succ m ih =>
      intro x hx
      simp only [iterAct, ih x hx]
      funext i; unfold tauAct; split
      · rfl
      · have hi : i.val ≥ 2 := by omega
        rw [hx i hi, CRing.neg_zero]
  cases g1 with | mk a1 b1 c1 =>
  cases g2 with | mk a2 b2 c2 =>
  simp only at hc
  subst hc
  have he0_tau : ∀ k : Nat, iterAct tauAct k (stdBasis (K := K) (n := n) ⟨0, by omega⟩) = stdBasis ⟨0, by omega⟩ :=
    fun k => htau_fix01 k _ (fun i hi => by
      have hne : i ≠ ⟨0, by omega⟩ := fun h => by
        have hv : i.val = 0 := congrArg Fin.val h; omega
      simp only [stdBasis, hne, ↓reduceIte])
  have he1_tau : ∀ k : Nat, iterAct tauAct k (stdBasis (K := K) (n := n) ⟨1, by omega⟩) = stdBasis ⟨1, by omega⟩ :=
    fun k => htau_fix01 k _ (fun i hi => by
      have hne : i ≠ ⟨1, by omega⟩ := fun h => by
        have hv : i.val = 1 := congrArg Fin.val h; omega
      simp only [stdBasis, hne, ↓reduceIte])
  have h00 := congrFun (heq (stdBasis ⟨0, by omega⟩)) ⟨0, by omega⟩
  have h01' := congrFun (heq (stdBasis ⟨0, by omega⟩)) ⟨1, by omega⟩
  have h10 := congrFun (heq (stdBasis ⟨1, by omega⟩)) ⟨0, by omega⟩
  have h11 := congrFun (heq (stdBasis ⟨1, by omega⟩)) ⟨1, by omega⟩
  unfold h12Act at h00 h01' h10 h11
  simp only [he0_tau, he1_tau] at h00 h01' h10 h11
  (first | (guard_hyp a1 : Fin 2; rcases fin2_cases_thm a1 with h_fc | h_fc <;> subst h_fc) | (guard_hyp a1 : Fin 3; rcases fin3_cases_thm a1 with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a1 : Fin 4; rcases fin4_cases_thm a1 with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b1 : Fin 2; rcases fin2_cases_thm b1 with h_fc | h_fc <;> subst h_fc) | (guard_hyp b1 : Fin 3; rcases fin3_cases_thm b1 with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b1 : Fin 4; rcases fin4_cases_thm b1 with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp a2 : Fin 2; rcases fin2_cases_thm a2 with h_fc | h_fc <;> subst h_fc) | (guard_hyp a2 : Fin 3; rcases fin3_cases_thm a2 with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp a2 : Fin 4; rcases fin4_cases_thm a2 with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;> (first | (guard_hyp b2 : Fin 2; rcases fin2_cases_thm b2 with h_fc | h_fc <;> subst h_fc) | (guard_hyp b2 : Fin 3; rcases fin3_cases_thm b2 with h_fc | h_fc | h_fc <;> subst h_fc) | (guard_hyp b2 : Fin 4; rcases fin4_cases_thm b2 with h_fc | h_fc | h_fc | h_fc <;> subst h_fc)) <;>
    simp [iterAct, rAct, jAct, stdBasis, CRing.sub,
      CRing.neg_zero, CRing.add_zero, CRing.zero_add, CRing.neg_neg,
      CRing.add_left_neg] at h00 h01' h10 h11 ⊢
  all_goals first
    | rfl
    | exact absurd h00 h01 | exact absurd h00.symm h01
    | exact absurd h00 hneg1_ne_0 | exact absurd h00.symm hneg1_ne_0
    | exact absurd h00 hneg1_ne_1 | exact absurd h00.symm hneg1_ne_1
    | exact absurd h01' h01 | exact absurd h01'.symm h01
    | exact absurd h01' hneg1_ne_0 | exact absurd h01'.symm hneg1_ne_0
    | exact absurd h01' hneg1_ne_1 | exact absurd h01'.symm hneg1_ne_1
    | exact absurd h10 h01 | exact absurd h10.symm h01
    | exact absurd h10 hneg1_ne_0 | exact absurd h10.symm hneg1_ne_0
    | exact absurd h10 hneg1_ne_1 | exact absurd h10.symm hneg1_ne_1
    | exact absurd h11 h01 | exact absurd h11.symm h01
    | exact absurd h11 hneg1_ne_0 | exact absurd h11.symm hneg1_ne_0
    | exact absurd h11 hneg1_ne_1 | exact absurd h11.symm hneg1_ne_1

/-- The unique (up to scalar) H_n-equivariant quadratic vector field on K^n (n >= 3):
    Q_0 = x0^2 - 2*x0*x1, Q_1 = x1^2 - 2*x0*x1, Q_k = 0 for k >= 2. -/
def h12SuperflowVF {K : Type} [CRing K] (n : Nat) : QuadVF K n where
  coeff r i j :=
    match r.val, i.val, j.val with
    | 0, 0, 0 => CRing.one
    | 0, 0, 1 => CRing.neg (CRing.ofNat 2)
    | 1, 0, 1 => CRing.neg (CRing.ofNat 2)
    | 1, 1, 1 => CRing.one
    | _, _, _ => CRing.zero

theorem h12SuperflowVF_eval {K : Type} [CRing K] {n : Nat} (hn : n ≥ 3) (x : Fin n → K) (r : Fin n) :
    (h12SuperflowVF n).eval x r =
      if r.val = 0 then
        CRing.sub (CRing.mul (x ⟨0, by omega⟩) (x ⟨0, by omega⟩))
                  (CRing.add (CRing.mul (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))
                             (CRing.mul (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)))
      else if r.val = 1 then
        CRing.sub (CRing.mul (x ⟨1, by omega⟩) (x ⟨1, by omega⟩))
                  (CRing.add (CRing.mul (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))
                             (CRing.mul (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)))
      else CRing.zero := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by
    have hv : i0.val = i1.val := congrArg Fin.val h
    simp only [i0, i1] at hv; omega
  unfold QuadVF.eval
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte]
    rw [finSum_single i0]
    · rw [finSum_pair i0 i1 h01]
      · simp only [i0, i1, h12SuperflowVF, hr0, Nat.le_refl, Nat.zero_le, ↓reduceIte,
          CRing.one_mul, CRing.neg_mul, CRing.two_mul, CRing.sub]
      · intro j hj0 hj1
        have hne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        split
        · simp only [i0, h12SuperflowVF, hr0]
          cases hj : j.val with
          | zero => exact absurd hj hne0
          | succ k =>
            cases k with
            | zero => exact absurd hj hne1
            | succ m => exact CRing.zero_mul _
        · rfl
    · intro i hi0
      have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hzero : ∀ j : Fin n,
          (if i.val ≤ j.val then CRing.mul ((h12SuperflowVF n).coeff r i j) (CRing.mul (x i) (x j))
           else CRing.zero) = CRing.zero := by
        intro j; split
        · simp only [h12SuperflowVF, hr0]
          cases hi : i.val with
          | zero => exact absurd hi hne0
          | succ k => exact CRing.zero_mul _
        · rfl
      rw [finSum_congr hzero]; exact finSum_zero
  · by_cases hr1 : r.val = 1
    · simp only [hr1, ↓reduceIte]
      rw [finSum_pair i0 i1 h01]
      · have hsum0 :
            finSum (fun j : Fin n =>
              if i0.val ≤ j.val then CRing.mul ((h12SuperflowVF n).coeff r i0 j) (CRing.mul (x i0) (x j))
              else CRing.zero) =
            CRing.neg (CRing.add (CRing.mul (x i0) (x i1)) (CRing.mul (x i0) (x i1))) := by
          rw [finSum_single i1]
          · simp only [i0, i1, h12SuperflowVF, hr1, Nat.zero_le, ↓reduceIte,
              CRing.neg_mul, CRing.two_mul]
          · intro j hj1
            have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            split
            · simp only [i0, h12SuperflowVF, hr1]
              cases hj : j.val with
              | zero => exact CRing.zero_mul _
              | succ k =>
                cases k with
                | zero => exact absurd hj hne1
                | succ m => exact CRing.zero_mul _
            · rfl
        have hsum1 :
            finSum (fun j : Fin n =>
              if i1.val ≤ j.val then CRing.mul ((h12SuperflowVF n).coeff r i1 j) (CRing.mul (x i1) (x j))
              else CRing.zero) =
            CRing.mul (x i1) (x i1) := by
          rw [finSum_single i1]
          · simp only [i1, h12SuperflowVF, hr1, Nat.le_refl, ↓reduceIte, CRing.one_mul]
          · intro j hj1
            have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            split
            · simp only [i1, h12SuperflowVF, hr1]
              cases hj : j.val with
              | zero => exact CRing.zero_mul _
              | succ k =>
                cases k with
                | zero => exact absurd hj hne1
                | succ m => exact CRing.zero_mul _
            · rfl
        rw [hsum0, hsum1, CRing.add_comm]
        rfl
      · intro i hi0 hi1
        have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        have hzero : ∀ j : Fin n,
            (if i.val ≤ j.val then CRing.mul ((h12SuperflowVF n).coeff r i j) (CRing.mul (x i) (x j))
             else CRing.zero) = CRing.zero := by
          intro j; split
          · simp only [h12SuperflowVF, hr1]
            cases hi : i.val with
            | zero => exact absurd hi hne0
            | succ k =>
              cases k with
              | zero => exact absurd hi hne1
              | succ m => exact CRing.zero_mul _
          · rfl
        rw [finSum_congr hzero]; exact finSum_zero
    · simp only [hr0, hr1, ↓reduceIte]
      have hzero : ∀ i : Fin n,
          finSum (fun j : Fin n =>
            if i.val ≤ j.val then CRing.mul ((h12SuperflowVF n).coeff r i j) (CRing.mul (x i) (x j))
            else CRing.zero) = CRing.zero := by
        intro i
        have hzj : ∀ j : Fin n,
            (if i.val ≤ j.val then CRing.mul ((h12SuperflowVF n).coeff r i j) (CRing.mul (x i) (x j))
             else CRing.zero) = CRing.zero := by
          intro j; split
          · simp only [h12SuperflowVF]
            cases hr : r.val with
            | zero => exact absurd hr hr0
            | succ k =>
              cases k with
              | zero => exact absurd hr hr1
              | succ m => exact CRing.zero_mul _
          · rfl
        rw [finSum_congr hzj]; exact finSum_zero
      rw [finSum_congr hzero]; exact finSum_zero

theorem h12SuperflowVF_nonzero {K : Type} [CField K] {n : Nat} (hn : n ≥ 3) :
    ∃ x r, (h12SuperflowVF (K := K) n).eval x r ≠ CRing.zero := by
  refine ⟨stdBasis ⟨0, by omega⟩, ⟨0, by omega⟩, ?_⟩
  rw [QuadVF.eval_basis]
  exact Ne.symm CField.zero_ne_one

theorem h12SuperflowVF_eqv {K : Type} [CRing K] {n : Nat} (hn : n ≥ 3)
    (g : H12Elem) (x : Fin n → K) (r : Fin n) :
    (h12SuperflowVF n).eval (h12Act hn g x) r = h12Act hn g ((h12SuperflowVF n).eval x) r := by
  have h_r : ∀ (u : Fin n → K) (r : Fin n),
      (h12SuperflowVF n).eval (rAct hn u) r = rAct hn ((h12SuperflowVF n).eval u) r := by
    intro u r
    rw [h12SuperflowVF_eval hn]
    by_cases hr0 : r.val = 0
    · simp [hr0, rAct, h12SuperflowVF_eval hn, CRing.sub, CRing.neg_mul,
        CRing.left_distrib, CRing.mul_neg, CRing.neg_add, CRing.neg_neg]
      rw [CRing.mul_comm (u ⟨1, by omega⟩) (u ⟨0, by omega⟩)]
      exact cr_step1 _ _
    · by_cases hr1 : r.val = 1
      · simp [hr1, rAct, h12SuperflowVF_eval hn, CRing.sub, CRing.left_distrib,
          CRing.right_distrib, CRing.mul_neg, CRing.neg_mul, CRing.neg_add, CRing.neg_neg]
        rw [CRing.mul_comm (u ⟨1, by omega⟩) (u ⟨0, by omega⟩),
            ← CRing.neg_add (CRing.mul (u ⟨0, by omega⟩) (u ⟨1, by omega⟩))
                            (CRing.mul (u ⟨0, by omega⟩) (u ⟨1, by omega⟩))]
        exact cr_step2 _ _ _
      · simp [hr0, hr1, rAct, h12SuperflowVF_eval hn]
  have h_j : ∀ (u : Fin n → K) (r : Fin n),
      (h12SuperflowVF n).eval (jAct hn u) r = jAct hn ((h12SuperflowVF n).eval u) r := by
    intro u r
    rw [h12SuperflowVF_eval hn]
    by_cases hr0 : r.val = 0
    · simp [hr0, jAct, h12SuperflowVF_eval hn, CRing.mul_comm (u ⟨1, by omega⟩) (u ⟨0, by omega⟩)]
    · by_cases hr1 : r.val = 1
      · simp [hr1, jAct, h12SuperflowVF_eval hn, CRing.mul_comm (u ⟨1, by omega⟩) (u ⟨0, by omega⟩)]
      · simp [hr0, hr1, jAct, h12SuperflowVF_eval hn]
  have h_tau : ∀ (u : Fin n → K) (r : Fin n),
      (h12SuperflowVF n).eval (tauAct u) r = tauAct ((h12SuperflowVF n).eval u) r := by
    intro u r
    rw [h12SuperflowVF_eval hn]
    by_cases hr0 : r.val = 0
    · simp [hr0, tauAct, h12SuperflowVF_eval hn]
    · by_cases hr1 : r.val = 1
      · simp [hr1, tauAct, h12SuperflowVF_eval hn]
      · have hge : ¬ (r.val < 2) := by omega
        simp [hr0, hr1, hge, tauAct, h12SuperflowVF_eval hn, CRing.neg_zero]
  have h_iter : ∀ (f : (Fin n → K) → (Fin n → K)),
      (∀ u r, (h12SuperflowVF n).eval (f u) r = f ((h12SuperflowVF n).eval u) r) →
      ∀ (k : Nat) (u : Fin n → K) (r : Fin n),
        (h12SuperflowVF n).eval (iterAct f k u) r = iterAct f k ((h12SuperflowVF n).eval u) r := by
    intro f hf k
    induction k with
    | zero => intro u r; rfl
    | succ m ih =>
      intro u r
      simp only [iterAct]
      rw [hf, funext (ih u)]
  unfold h12Act
  rw [h_iter (rAct hn) h_r g.a.val]
  have h2 : (h12SuperflowVF n).eval (iterAct (jAct hn) g.b.val (iterAct tauAct g.c.val x)) =
            iterAct (jAct hn) g.b.val ((h12SuperflowVF n).eval (iterAct tauAct g.c.val x)) :=
    funext (h_iter (jAct hn) h_j g.b.val _)
  rw [h2]
  have h3 : (h12SuperflowVF n).eval (iterAct tauAct g.c.val x) =
            iterAct tauAct g.c.val ((h12SuperflowVF n).eval x) :=
    funext (h_iter tauAct h_tau g.c.val _)
  rw [h3]

/-- Uniqueness of H_n-equivariant 2-homogeneous polynomial vector fields on K^n (n >= 3)
    over ANY commutative ring K with 2 and 3 non-zero-divisors (in particular Q, R, C). -/
theorem h12SuperflowVF_unique {K : Type} [CRing K] [CharNot23 K] {n : Nat} (hn : n ≥ 3)
    (P : QuadVF K n)
    (hP : ∀ g x r, P.eval (h12Act hn g x) r = h12Act hn g (P.eval x) r) :
    ∃ lam : K, ∀ x r, P.eval x r = CRing.mul lam ((h12SuperflowVF n).eval x r) := by
  have hr : ∀ x r, P.eval (rAct hn x) r = rAct hn (P.eval x) r :=
    fun x r => hP ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ x r
  have hj : ∀ x r, P.eval (jAct hn x) r = jAct hn (P.eval x) r :=
    fun x r => hP ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩⟩ x r
  have htau : ∀ x r, P.eval (tauAct x) r = tauAct (P.eval x) r :=
    fun x r => hP ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ x r
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  -- Helper: evaluate P at e_a - e_b (or similar) via tauAct
  -- Step 1: For every r with r >= 2, prove P.coeff r i j = 0 for all i <= j!
  --   1a. If i < 2 and j < 2: tauAct fixes e_i and e_i + e_j, but negates P_r => 2 * P_r = 0 => P_r = 0!
  have h_tau_fix_lt2 : ∀ (x : Fin n → K), (∀ k : Fin n, k.val ≥ 2 → x k = CRing.zero) →
      tauAct x = x := by
    intro x hx; funext k
    unfold tauAct
    split
    · rfl
    · have hk : k.val ≥ 2 := by omega
      rw [hx k hk, CRing.neg_zero]
  have h_tau_neg_ge2 : ∀ (x : Fin n → K), (∀ k : Fin n, k.val < 2 → x k = CRing.zero) →
      tauAct x = fun k => CRing.neg (x k) := by
    intro x hx; funext k
    unfold tauAct
    split
    · next hlt => rw [hx k hlt, CRing.neg_zero]
    · rfl
  have h_eval_neg : ∀ (x : Fin n → K) (r : Fin n),
      P.eval (fun k => CRing.neg (x k)) r = P.eval x r := by
    intro x r
    unfold QuadVF.eval
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    split
    · rw [CRing.neg_mul_neg]
    · rfl
  -- From tauAct: for r >= 2 and x supported on < 2, P.eval x r = 0
  have hPr_lt2 : ∀ (r : Fin n), r.val ≥ 2 → ∀ (x : Fin n → K),
      (∀ k : Fin n, k.val ≥ 2 → x k = CRing.zero) → P.eval x r = CRing.zero := by
    intro r hr_ge x hx
    have h := htau x r
    rw [h_tau_fix_lt2 x hx] at h
    unfold tauAct at h
    have hnot : ¬ (r.val < 2) := by omega
    simp only [hnot, ↓reduceIte] at h
    apply CharNot23.two_cancel
    have h1 : CRing.add (P.eval x r) (P.eval x r) = CRing.add (P.eval x r) (CRing.neg (P.eval x r)) := by
      conv => lhs; arg 2; rw [h]
    rw [h1, CRing.add_right_neg]
  -- From tauAct: for r >= 2 and x supported on >= 2, P.eval x r = 0
  have hPr_ge2 : ∀ (r : Fin n), r.val ≥ 2 → ∀ (x : Fin n → K),
      (∀ k : Fin n, k.val < 2 → x k = CRing.zero) → P.eval x r = CRing.zero := by
    intro r hr_ge x hx
    have h := htau x r
    rw [h_tau_neg_ge2 x hx, h_eval_neg] at h
    unfold tauAct at h
    have hnot : ¬ (r.val < 2) := by omega
    simp only [hnot, ↓reduceIte] at h
    apply CharNot23.two_cancel
    have h1 : CRing.add (P.eval x r) (P.eval x r) = CRing.add (P.eval x r) (CRing.neg (P.eval x r)) := by
      conv => lhs; arg 2; rw [h]
    rw [h1, CRing.add_right_neg]
  -- Extract vanishing of P.coeff r i j for r >= 2 when (i,j < 2) or (i,j >= 2)
  have hc_r_ge2_diag : ∀ (r i : Fin n), r.val ≥ 2 → P.coeff r i i = CRing.zero := by
    intro r i hr_ge
    rw [← QuadVF.eval_basis]
    by_cases hi : i.val < 2
    · apply hPr_lt2 r hr_ge
      intro k hk
      simp only [stdBasis]
      have hne : k ≠ i := fun h => by subst h; omega
      simp only [hne, ↓reduceIte]
    · apply hPr_ge2 r hr_ge
      intro k hk
      simp only [stdBasis]
      have hne : k ≠ i := fun h => by subst h; omega
      simp only [hne, ↓reduceIte]
  have hc_r_ge2_01 : ∀ (r : Fin n), r.val ≥ 2 → P.coeff r i0 i1 = CRing.zero := by
    intro r hr_ge
    have h := hPr_lt2 r hr_ge (stdBasisPair i0 i1) (by
      intro k hk
      have hne0 : k ≠ i0 := fun h => by subst h; simp only [i0] at hk; omega
      have hne1 : k ≠ i1 := fun h => by subst h; simp only [i1] at hk; omega
      simp only [stdBasisPair, stdBasis, hne0, hne1, ↓reduceIte, CRing.zero_add])
    rw [P.eval_basis_pair i0 i1 r (by simp only [i0, i1]; omega),
        hc_r_ge2_diag r i0 hr_ge, hc_r_ge2_diag r i1 hr_ge,
        CRing.zero_add, CRing.add_zero] at h
    exact h
  have hc_r_ge2_pair_ge2 : ∀ (r i j : Fin n), r.val ≥ 2 → i.val ≥ 2 → i.val < j.val →
      P.coeff r i j = CRing.zero := by
    intro r i j hr_ge hi_ge hij
    have h := hPr_ge2 r hr_ge (stdBasisPair i j) (by
      intro k hk
      have hnei : k ≠ i := fun h => by subst h; omega
      have hnej : k ≠ j := fun h => by subst h; omega
      simp only [stdBasisPair, stdBasis, hnei, hnej, ↓reduceIte, CRing.zero_add])
    rw [P.eval_basis_pair i j r hij,
        hc_r_ge2_diag r i hr_ge, hc_r_ge2_diag r j hr_ge,
        CRing.zero_add, CRing.add_zero] at h
    exact h
  -- Now for r >= 2, m >= 2: prove P.coeff r i0 m = 0 and P.coeff r i1 m = 0 using rAct!
  --   At e0 + e_m: rAct(e0 + e_m) = e1 + e_m, and (rAct P)_r = P_r => c_{r,1,m} = c_{r,0,m}!
  --   At e1 + e_m: rAct(e1 + e_m) = -e0 - e1 + e_m => -c_{r,0,m} - c_{r,1,m} = c_{r,1,m} => 3*c_{r,0,m} = 0!
  have hc_r_ge2_mixed : ∀ (r m : Fin n), r.val ≥ 2 → m.val ≥ 2 →
      P.coeff r i0 m = CRing.zero ∧ P.coeff r i1 m = CRing.zero := by
    intro r m hr_ge hm_ge
    have hnot0 : r.val ≠ 0 := by omega
    have hnot1 : r.val ≠ 1 := by omega
    have hr_fix : ∀ x, P.eval (rAct hn x) r = P.eval x r := by
      intro x; rw [hr x r]; unfold rAct; simp only [hnot0, hnot1, ↓reduceIte]
    -- 1. rAct(e0 + e_m) = e1 + e_m
    have heq01 : P.coeff r i1 m = P.coeff r i0 m := by
      have h := hr_fix (stdBasisPair i0 m)
      have hact : rAct hn (stdBasisPair (K := K) i0 m) = stdBasisPair i1 m := by
        funext k; unfold rAct
        have hi0_def : (⟨0, by omega⟩ : Fin n) = i0 := rfl
        have hi1_def : (⟨1, by omega⟩ : Fin n) = i1 := rfl
        by_cases hk0 : k.val = 0
        · have hkm : k ≠ m := fun heq => by subst heq; omega
          have hki1 : k ≠ i1 := fun heq => by subst heq; simp only [i1] at hk0; omega
          have hm1 : m ≠ i1 := fun heq => by subst heq; simp only [i1] at hm_ge; omega
          have h10 : i1 ≠ i0 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
          simp only [hk0, ↓reduceIte, hi1_def, stdBasisPair, stdBasis, h10, hm1.symm, hki1, hkm,
            CRing.zero_add, CRing.neg_zero]
        · by_cases hk1 : k.val = 1
          · have hki1 : k = i1 := Fin.ext hk1
            have hkm : k ≠ m := fun heq => by subst heq; omega
            have hm0 : i0 ≠ m := fun heq => by subst heq; simp only [i0] at hm_ge; omega
            have hm1 : i1 ≠ m := fun heq => by subst heq; simp only [i1] at hm_ge; omega
            have h10 : i1 ≠ i0 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
            subst hki1
            simp [i1, hi0_def, hi1_def, stdBasisPair, stdBasis, hm0, hm1, h10,
              CRing.add_zero, CRing.sub_zero]
          · have hki0 : k ≠ i0 := fun heq => by subst heq; exact hk0 rfl
            have hki1 : k ≠ i1 := fun heq => by subst heq; exact hk1 rfl
            simp only [hk0, hk1, ↓reduceIte, stdBasisPair, stdBasis, hki0, hki1, CRing.zero_add]
      rw [hact, P.eval_basis_pair i1 m r (by simp only [i1]; omega),
          P.eval_basis_pair i0 m r (by simp only [i0]; omega),
          hc_r_ge2_diag r i0 hr_ge, hc_r_ge2_diag r i1 hr_ge, hc_r_ge2_diag r m hr_ge,
          CRing.zero_add, CRing.zero_add, CRing.add_zero, CRing.add_zero] at h
      exact h
    -- 2. Evaluate at rAct(e1 + e_m) = -e0 - e1 + e_m
    let v : Fin n → K := rAct hn (stdBasisPair i1 m)
    have hv0 : v i0 = CRing.neg CRing.one := by
      have hi1_def : (⟨1, by omega⟩ : Fin n) = i1 := rfl
      have hm1 : i1 ≠ m := fun heq => by subst heq; simp only [i1] at hm_ge; omega
      simp [v, rAct, i0, hi1_def, stdBasisPair, stdBasis, hm1, CRing.add_zero]
    have hv1 : v i1 = CRing.neg CRing.one := by
      have hi0_def : (⟨0, by omega⟩ : Fin n) = i0 := rfl
      have hi1_def : (⟨1, by omega⟩ : Fin n) = i1 := rfl
      have hm0 : i0 ≠ m := fun heq => by subst heq; simp only [i0] at hm_ge; omega
      have hm1 : i1 ≠ m := fun heq => by subst heq; simp only [i1] at hm_ge; omega
      have h01 : i0 ≠ i1 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
      simp [v, rAct, i1, hi0_def, hi1_def, stdBasisPair, stdBasis, h01, hm0, hm1,
        CRing.add_zero, CRing.zero_sub]
    have hvm : v m = CRing.one := by
      have hm0 : m.val ≠ 0 := by omega
      have hm1 : m.val ≠ 1 := by omega
      have hmi1 : m ≠ i1 := fun heq => by subst heq; simp only [i1] at hm_ge; omega
      simp only [v, rAct, hm0, hm1, ↓reduceIte, stdBasisPair, stdBasis, hmi1, CRing.zero_add]
    have hv_other : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → k ≠ m → v k = CRing.zero := by
      intro k hk0 hk1 hkm
      have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have hk1' : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      simp only [v, rAct, hk0', hk1', ↓reduceIte, stdBasisPair, stdBasis, hk1, hkm, CRing.zero_add]
    -- Compute P.eval v r = -(c_{r,0,m}) + -(c_{r,1,m})
    have hPv : P.eval v r = CRing.add (CRing.neg (P.coeff r i0 m)) (CRing.neg (P.coeff r i1 m)) := by
      have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp only [i0, i1] at this; omega
      unfold QuadVF.eval
      -- Only i in {i0, i1, m} can have v i != 0, and for i = m the only j >= m with v j != 0 is j = m (coeff 0)
      rw [finSum_pair i0 i1 h01]
      · -- inner sum for i = i0: only j = m contributes (since coeff r i0 i0 = 0 and coeff r i0 i1 = 0)
        have hsum0 :
            finSum (fun j : Fin n =>
              if i0.val ≤ j.val then CRing.mul (P.coeff r i0 j) (CRing.mul (v i0) (v j))
              else CRing.zero) = CRing.neg (P.coeff r i0 m) := by
          rw [finSum_single m]
          · simp only [i0, Nat.zero_le, ↓reduceIte, hv0, hvm, CRing.mul_one, CRing.mul_neg, CRing.mul_one]
          · intro j hjm
            by_cases hj0 : j = i0
            · subst hj0; simp only [Nat.le_refl, ↓reduceIte, hc_r_ge2_diag r i0 hr_ge, CRing.zero_mul]
            · by_cases hj1 : j = i1
              · subst hj1; simp only [i0, Nat.zero_le, ↓reduceIte, hc_r_ge2_01 r hr_ge, CRing.zero_mul]
              · split
                · rw [hv_other j hj0 hj1 hjm, CRing.mul_zero, CRing.mul_zero]
                · rfl
        -- inner sum for i = i1: only j = m contributes
        have hsum1 :
            finSum (fun j : Fin n =>
              if i1.val ≤ j.val then CRing.mul (P.coeff r i1 j) (CRing.mul (v i1) (v j))
              else CRing.zero) = CRing.neg (P.coeff r i1 m) := by
          rw [finSum_single m]
          · have hle : i1.val ≤ m.val := by simp only [i1]; omega
            simp only [hle, ↓reduceIte, hv1, hvm, CRing.mul_one, CRing.mul_neg, CRing.mul_one]
          · intro j hjm
            by_cases hj0 : j = i0
            · subst hj0
              have hnot : ¬ (i1.val ≤ i0.val) := by simp only [i0, i1]; omega
              simp only [hnot, ↓reduceIte]
            · by_cases hj1 : j = i1
              · subst hj1; simp only [Nat.le_refl, ↓reduceIte, hc_r_ge2_diag r i1 hr_ge, CRing.zero_mul]
              · split
                · rw [hv_other j hj0 hj1 hjm, CRing.mul_zero, CRing.mul_zero]
                · rfl
        rw [hsum0, hsum1]
      · intro i hi0 hi1
        have hzj : ∀ j : Fin n,
            (if i.val ≤ j.val then CRing.mul (P.coeff r i j) (CRing.mul (v i) (v j))
             else CRing.zero) = CRing.zero := by
          intro j
          by_cases him : i = m
          · subst i
            by_cases hjm : j = m
            · subst j; simp only [Nat.le_refl, ↓reduceIte, hc_r_ge2_diag r m hr_ge, CRing.zero_mul]
            · split
              · next hle =>
                have hlt : m.val < j.val := by
                  have hne : m.val ≠ j.val := fun h => hjm (Fin.ext h.symm)
                  omega
                rw [hc_r_ge2_pair_ge2 r m j hr_ge hm_ge hlt, CRing.zero_mul]
              · rfl
          · split
            · rw [hv_other i hi0 hi1 him, CRing.zero_mul, CRing.mul_zero]
            · rfl
        rw [finSum_congr hzj]; exact finSum_zero
    have h := hr_fix (stdBasisPair i1 m)
    change P.eval v r = P.eval (stdBasisPair i1 m) r at h
    rw [hPv, P.eval_basis_pair i1 m r (by simp only [i1]; omega),
        hc_r_ge2_diag r i1 hr_ge, hc_r_ge2_diag r m hr_ge,
        CRing.zero_add, CRing.add_zero, heq01] at h
    have hc0 : P.coeff r i0 m = CRing.zero := by
      apply CharNot23.three_cancel
      have h2 : CRing.add (CRing.add (P.coeff r i0 m) (P.coeff r i0 m))
                          (CRing.add (CRing.neg (P.coeff r i0 m)) (CRing.neg (P.coeff r i0 m))) =
                CRing.add (CRing.add (P.coeff r i0 m) (P.coeff r i0 m)) (P.coeff r i0 m) :=
        congrArg (CRing.add _) h
      rw [← CRing.neg_add, CRing.add_right_neg] at h2
      exact h2.symm
    exact ⟨hc0, by rw [heq01, hc0]⟩
  -- Hence P.eval x r = 0 for ALL x and ALL r >= 2!
  have hP_ge2_zero : ∀ (r : Fin n), r.val ≥ 2 → ∀ (x : Fin n → K), P.eval x r = CRing.zero := by
    intro r hr_ge x
    unfold QuadVF.eval
    have hzi : ∀ i : Fin n,
        finSum (fun j : Fin n =>
          if i.val ≤ j.val then CRing.mul (P.coeff r i j) (CRing.mul (x i) (x j))
          else CRing.zero) = CRing.zero := by
      intro i
      have hzj : ∀ j : Fin n,
          (if i.val ≤ j.val then CRing.mul (P.coeff r i j) (CRing.mul (x i) (x j))
           else CRing.zero) = CRing.zero := by
        intro j; split
        · next hij =>
          by_cases heq : i = j
          · subst heq; rw [hc_r_ge2_diag r i hr_ge, CRing.zero_mul]
          · have hlt : i.val < j.val := by
              have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
              omega
            by_cases hi0 : i.val = 0
            · have hi_eq : i = i0 := Fin.ext hi0; subst hi_eq
              by_cases hj1 : j.val = 1
              · have hj_eq : j = i1 := Fin.ext hj1; subst hj_eq
                rw [hc_r_ge2_01 r hr_ge, CRing.zero_mul]
              · have hj2 : j.val ≥ 2 := by omega
                rw [(hc_r_ge2_mixed r j hr_ge hj2).1, CRing.zero_mul]
            · by_cases hi1 : i.val = 1
              · have hi_eq : i = i1 := Fin.ext hi1; subst hi_eq
                have hj2 : j.val ≥ 2 := by omega
                rw [(hc_r_ge2_mixed r j hr_ge hj2).2, CRing.zero_mul]
              · have hi2 : i.val ≥ 2 := by omega
                rw [hc_r_ge2_pair_ge2 r i j hr_ge hi2 hlt, CRing.zero_mul]
        · rfl
      rw [finSum_congr hzj]; exact finSum_zero
    rw [finSum_congr hzi]; exact finSum_zero
  -- Step 2: Now consider r in {i0, i1}.
  --   2a. By jAct: P_1(x) = P_0(jAct x)!
  have hP1_eq_j : ∀ x, P.eval x i1 = P.eval (jAct hn x) i0 := by
    intro x
    have h := hj x i0
    unfold jAct at h
    simp only [i0, ↓reduceIte] at h
    exact h.symm
  --   2b. For any x supported on >= 2, rAct fixes x, so:
  --       P_0(x) = -P_1(x) and P_1(x) = P_0(x) - P_1(x) => 3 * P_1(x) = 0 => P_1(x) = P_0(x) = 0!
  have hP01_ge2 : ∀ (x : Fin n → K), (∀ k : Fin n, k.val < 2 → x k = CRing.zero) →
      P.eval x i0 = CRing.zero ∧ P.eval x i1 = CRing.zero := by
    intro x hx
    have hrfix : rAct hn x = x := by
      funext k; unfold rAct
      by_cases hk0 : k.val = 0
      · have hx1 : x ⟨1, by omega⟩ = CRing.zero := hx ⟨1, by omega⟩ (Nat.lt_succ_self 1)
        have hxk : x k = CRing.zero := hx k (by omega)
        simp only [hk0, ↓reduceIte, hx1, hxk, CRing.neg_zero]
      · by_cases hk1 : k.val = 1
        · have hx0 : x ⟨0, by omega⟩ = CRing.zero := hx ⟨0, by omega⟩ (by exact Nat.zero_lt_two)
          have hx1 : x ⟨1, by omega⟩ = CRing.zero := hx ⟨1, by omega⟩ (Nat.lt_succ_self 1)
          have hxk : x k = CRing.zero := hx k (by omega)
          simp [hk1, hx0, hx1, hxk, CRing.sub_self]
        · simp only [hk0, hk1, ↓reduceIte]
    have h0 := hr x i0
    have h1 := hr x i1
    rw [hrfix] at h0 h1
    unfold rAct at h0 h1
    simp only [i0, i1, ↓reduceIte] at h0 h1
    -- h0 : P_0 = -P_1, h1 : P_1 = P_0 - P_1 = -P_1 - P_1 => 3 * P_1 = 0
    have hP1z : P.eval x i1 = CRing.zero := by
      apply CharNot23.three_cancel
      rw [h0, CRing.sub] at h1
      have h2 : CRing.add (CRing.add (P.eval x i1) (P.eval x i1)) (P.eval x i1) =
                CRing.add (CRing.add (P.eval x i1) (P.eval x i1))
                          (CRing.add (CRing.neg (P.eval x i1)) (CRing.neg (P.eval x i1))) :=
        congrArg (CRing.add _) h1
      rw [← CRing.neg_add, CRing.add_right_neg] at h2
      exact h2
    have hP0z : P.eval x i0 = CRing.zero := by
      rw [h0, hP1z, CRing.neg_zero]
    exact ⟨hP0z, hP1z⟩
  have hc0_diag_ge2 : ∀ (m : Fin n), m.val ≥ 2 → P.coeff i0 m m = CRing.zero := by
    intro m hm
    rw [← QuadVF.eval_basis]
    exact (hP01_ge2 (stdBasis m) (fun k hk => by
      have hne : k ≠ m := fun h => by subst h; omega
      simp only [stdBasis, hne, ↓reduceIte])).1
  have hc0_pair_ge2 : ∀ (a b : Fin n), a.val ≥ 2 → a.val < b.val → P.coeff i0 a b = CRing.zero := by
    intro a b ha hab
    have h := (hP01_ge2 (stdBasisPair a b) (fun k hk => by
      have hnea : k ≠ a := fun h => by subst h; omega
      have hneb : k ≠ b := fun h => by subst h; omega
      simp only [stdBasisPair, stdBasis, hnea, hneb, ↓reduceIte, CRing.zero_add])).1
    rw [P.eval_basis_pair a b i0 hab, hc0_diag_ge2 a ha, hc0_diag_ge2 b (by omega),
        CRing.zero_add, CRing.add_zero] at h
    exact h
  --   2c. Mixed terms P.coeff i0 i0 m and P.coeff i0 i1 m (m >= 2): killed by tauAct!
  --       tauAct(e_a + e_m) = e_a - e_m (for a in {i0, i1}), and tauAct fixes P_0!
  --       So P_0(e_a - e_m) = P_0(e_a + e_m) => c_{0,a,a} - c_{0,a,m} = c_{0,a,a} + c_{0,a,m} => 2*c_{0,a,m} = 0!
  have hc0_mixed : ∀ (a m : Fin n), a.val < 2 → m.val ≥ 2 → P.coeff i0 a m = CRing.zero := by
    intro a m ha hm
    have ham : a.val < m.val := by omega
    have hne : a ≠ m := fun h => by subst h; omega
    have h := htau (stdBasisPair a m) i0
    unfold tauAct at h
    simp only [i0] at h
    -- Evaluate P.eval (tauAct (e_a + e_m)) i0
    let w : Fin n → K := tauAct (stdBasisPair a m)
    have hwa : w a = CRing.one := by
      simp only [w, tauAct, ha, ↓reduceIte, stdBasisPair, stdBasis, hne, CRing.add_zero]
    have hwm : w m = CRing.neg CRing.one := by
      have hnot : ¬ (m.val < 2) := by omega
      simp only [w, tauAct, hnot, ↓reduceIte, stdBasisPair, stdBasis, hne.symm, CRing.zero_add]
    have hw_other : ∀ k : Fin n, k ≠ a → k ≠ m → w k = CRing.zero := by
      intro k hka hkm
      unfold w tauAct
      simp only [stdBasisPair, stdBasis, hka, hkm, ↓reduceIte, CRing.zero_add]
      split <;> simp only [CRing.neg_zero]
    have hPw : P.eval w i0 = CRing.add (P.coeff i0 a a) (CRing.neg (P.coeff i0 a m)) := by
      unfold QuadVF.eval
      rw [finSum_pair a m hne]
      · have hsa :
            finSum (fun j : Fin n =>
              if a.val ≤ j.val then CRing.mul (P.coeff i0 a j) (CRing.mul (w a) (w j))
              else CRing.zero) = CRing.add (P.coeff i0 a a) (CRing.neg (P.coeff i0 a m)) := by
          rw [finSum_pair a m hne]
          · simp only [Nat.le_refl, Nat.le_of_lt ham, ↓reduceIte, hwa, hwm,
              CRing.mul_one, CRing.mul_neg]
          · intro j hja hjm; split
            · rw [hw_other j hja hjm, CRing.mul_zero, CRing.mul_zero]
            · rfl
        have hsm :
            finSum (fun j : Fin n =>
              if m.val ≤ j.val then CRing.mul (P.coeff i0 m j) (CRing.mul (w m) (w j))
              else CRing.zero) = CRing.zero := by
          rw [finSum_single m]
          · simp only [Nat.le_refl, ↓reduceIte, hc0_diag_ge2 m hm, CRing.zero_mul]
          · intro j hjm
            by_cases hja : j = a
            · split
              · next hle => exfalso; rw [hja] at hle; omega
              · rfl
            · split
              · rw [hw_other j hja hjm, CRing.mul_zero, CRing.mul_zero]
              · rfl
        rw [hsa, hsm, CRing.add_zero]
      · intro i hia him
        have hzj : ∀ j : Fin n,
            (if i.val ≤ j.val then CRing.mul (P.coeff i0 i j) (CRing.mul (w i) (w j))
             else CRing.zero) = CRing.zero := by
          intro j; split
          · rw [hw_other i hia him, CRing.zero_mul, CRing.mul_zero]
          · rfl
        rw [finSum_congr hzj]; exact finSum_zero
    change P.eval w i0 = P.eval (stdBasisPair a m) i0 at h
    rw [hPw, P.eval_basis_pair a m i0 ham, hc0_diag_ge2 m hm, CRing.add_zero] at h
    have hneg : CRing.neg (P.coeff i0 a m) = P.coeff i0 a m := CRing.add_left_cancel h
    apply CharNot23.two_cancel
    have h1 : CRing.add (P.coeff i0 a m) (P.coeff i0 a m) =
              CRing.add (CRing.neg (P.coeff i0 a m)) (P.coeff i0 a m) :=
      congrArg (fun z => CRing.add z (P.coeff i0 a m)) hneg.symm
    rw [h1, CRing.add_left_neg]
  --   2d. Determine P.coeff i0 i1 i1 = 0 and P.coeff i0 i0 i1 = -2 * P.coeff i0 i0 i0 via rAct + jAct!
  have hc0_11 : P.coeff i0 i1 i1 = CRing.zero := by
    have h := hr (stdBasis i0) i0
    have hi0_def : (⟨0, by omega⟩ : Fin n) = i0 := rfl
    have hi1_def : (⟨1, by omega⟩ : Fin n) = i1 := rfl
    have hact : rAct hn (stdBasis (K := K) i0) = stdBasis i1 := by
      funext k; unfold rAct
      by_cases hk0 : k.val = 0
      · have hki1 : k ≠ i1 := fun heq => by subst heq; simp only [i1] at hk0; omega
        have h10 : i1 ≠ i0 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
        simp only [hk0, ↓reduceIte, hi1_def, stdBasis, h10, hki1, CRing.neg_zero]
      · by_cases hk1 : k.val = 1
        · have hki1 : k = i1 := Fin.ext hk1
          have h10 : i1 ≠ i0 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
          subst hki1
          simp [i1, hi0_def, hi1_def, stdBasis, h10, CRing.sub_zero]
        · have hki0 : k ≠ i0 := fun heq => by subst heq; exact hk0 rfl
          have hki1 : k ≠ i1 := fun heq => by subst heq; exact hk1 rfl
          simp only [hk0, hk1, ↓reduceIte, stdBasis, hki0, hki1]
    have hj0 : jAct hn (stdBasis (K := K) i0) = stdBasis i1 := by
      funext k; unfold jAct
      by_cases hk0 : k.val = 0
      · have hki1 : k ≠ i1 := fun heq => by subst heq; simp only [i1] at hk0; omega
        have h10 : i1 ≠ i0 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
        simp only [hk0, ↓reduceIte, hi1_def, stdBasis, h10, hki1]
      · by_cases hk1 : k.val = 1
        · have hki1 : k = i1 := Fin.ext hk1
          subst hki1
          simp [i1, hi0_def, stdBasis]
        · have hki0 : k ≠ i0 := fun heq => by subst heq; exact hk0 rfl
          have hki1 : k ≠ i1 := fun heq => by subst heq; exact hk1 rfl
          simp only [hk0, hk1, ↓reduceIte, stdBasis, hki0, hki1]
    rw [hact] at h
    unfold rAct at h
    simp only [i0, ↓reduceIte, hi1_def] at h
    rw [hP1_eq_j, hj0, QuadVF.eval_basis] at h
    apply CharNot23.two_cancel
    have h1 : CRing.add (P.coeff i0 i1 i1) (P.coeff i0 i1 i1) =
              CRing.add (P.coeff i0 i1 i1) (CRing.neg (P.coeff i0 i1 i1)) := by
      conv => lhs; arg 2; rw [h]
    rw [h1, CRing.add_right_neg]
  have hc0_01 : P.coeff i0 i0 i1 = CRing.neg (CRing.add (P.coeff i0 i0 i0) (P.coeff i0 i0 i0)) := by
    have h := hr (stdBasis i1) i0
    have hi0_def : (⟨0, by omega⟩ : Fin n) = i0 := rfl
    have hi1_def : (⟨1, by omega⟩ : Fin n) = i1 := rfl
    let w : Fin n → K := rAct hn (stdBasis i1)
    have h01 : i0 ≠ i1 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
    have hw0 : w i0 = CRing.neg CRing.one := by
      simp [w, rAct, i0, hi1_def, stdBasis]
    have hw1 : w i1 = CRing.neg CRing.one := by
      simp [w, rAct, i1, hi0_def, hi1_def, stdBasis, h01, CRing.zero_sub]
    have hw_other : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → w k = CRing.zero := by
      intro k hk0 hk1
      have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have hk1' : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      simp only [w, rAct, hk0', hk1', ↓reduceIte, stdBasis, hk1]
    have hPw : P.eval w i0 = CRing.add (P.coeff i0 i0 i0) (P.coeff i0 i0 i1) := by
      unfold QuadVF.eval
      rw [finSum_pair i0 i1 h01]
      · have hs0 :
            finSum (fun j : Fin n =>
              if i0.val ≤ j.val then CRing.mul (P.coeff i0 i0 j) (CRing.mul (w i0) (w j))
              else CRing.zero) = CRing.add (P.coeff i0 i0 i0) (P.coeff i0 i0 i1) := by
          rw [finSum_pair i0 i1 h01]
          · simp only [i0, i1, Nat.le_refl, Nat.zero_le, ↓reduceIte, hw0, hw1,
              CRing.neg_mul_neg, CRing.mul_one]
          · intro j hj0 hj1; split
            · rw [hw_other j hj0 hj1, CRing.mul_zero, CRing.mul_zero]
            · rfl
        have hs1 :
            finSum (fun j : Fin n =>
              if i1.val ≤ j.val then CRing.mul (P.coeff i0 i1 j) (CRing.mul (w i1) (w j))
              else CRing.zero) = CRing.zero := by
          rw [finSum_single i1]
          · simp only [Nat.le_refl, ↓reduceIte, hc0_11, CRing.zero_mul]
          · intro j hj1
            by_cases hj0 : j = i0
            · subst j; have hnot : ¬ (i1.val ≤ i0.val) := by simp only [i0, i1]; omega
              simp only [hnot, ↓reduceIte]
            · split
              · rw [hw_other j hj0 hj1, CRing.mul_zero, CRing.mul_zero]
              · rfl
        rw [hs0, hs1, CRing.add_zero]
      · intro i hi0 hi1
        have hzj : ∀ j : Fin n,
            (if i.val ≤ j.val then CRing.mul (P.coeff i0 i j) (CRing.mul (w i) (w j))
             else CRing.zero) = CRing.zero := by
          intro j; split
          · rw [hw_other i hi0 hi1, CRing.zero_mul, CRing.mul_zero]
          · rfl
        rw [finSum_congr hzj]; exact finSum_zero
    have hj1 : jAct hn (stdBasis (K := K) i1) = stdBasis i0 := by
      funext k; unfold jAct
      by_cases hk0 : k.val = 0
      · have hki0 : k = i0 := Fin.ext hk0
        subst hki0
        simp [i0, hi1_def, stdBasis]
      · by_cases hk1 : k.val = 1
        · have hki0 : k ≠ i0 := fun heq => by subst heq; simp only [i0] at hk1; omega
          simp [hk1, hi0_def, stdBasis, h01, hki0]
        · have hki0 : k ≠ i0 := fun heq => by subst heq; exact hk0 rfl
          have hki1 : k ≠ i1 := fun heq => by subst heq; exact hk1 rfl
          simp only [hk0, hk1, ↓reduceIte, stdBasis, hki0, hki1]
    change P.eval w i0 = rAct hn (P.eval (stdBasis i1)) i0 at h
    unfold rAct at h
    simp only [i0, ↓reduceIte, hi1_def] at h
    rw [hPw, hP1_eq_j, hj1, QuadVF.eval_basis] at h
    symm
    apply CRing.neg_eq_of_add_eq_zero
    rw [CRing.add_assoc, h, CRing.add_right_neg]
  -- Step 3: Conclude P.eval x i0 = P.coeff i0 i0 i0 * (h12SuperflowVF n).eval x i0 for ALL x!
  have hP0_all : ∀ x : Fin n → K,
      P.eval x i0 = CRing.mul (P.coeff i0 i0 i0) ((h12SuperflowVF n).eval x i0) := by
    intro x
    have h01 : i0 ≠ i1 := fun heq => by have := congrArg Fin.val heq; simp only [i0, i1] at this; omega
    rw [h12SuperflowVF_eval hn]
    simp only [i0, ↓reduceIte, CRing.sub]
    unfold QuadVF.eval
    rw [finSum_single i0]
    · rw [finSum_pair i0 i1 h01]
      · simp only [i0, i1, Nat.le_refl, Nat.zero_le, ↓reduceIte, hc0_01,
          CRing.left_distrib, CRing.mul_neg, CRing.neg_mul, CRing.right_distrib]
      · intro j hj0 hj1
        have hj2 : j.val ≥ 2 := by
          have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
          omega
        split
        · rw [hc0_mixed i0 j (by simp only [i0]; omega) hj2, CRing.zero_mul]
        · rfl
    · intro i hi0
      have hzj : ∀ j : Fin n,
          (if i.val ≤ j.val then CRing.mul (P.coeff i0 i j) (CRing.mul (x i) (x j))
           else CRing.zero) = CRing.zero := by
        intro j; split
        · next hij =>
          by_cases hi1 : i = i1
          · subst hi1
            by_cases hj1 : j = i1
            · subst hj1; rw [hc0_11, CRing.zero_mul]
            · have hj2 : j.val ≥ 2 := by
                have hne : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
                simp only [i1] at hij; omega
              rw [hc0_mixed i1 j (by simp only [i1]; omega) hj2, CRing.zero_mul]
          · have hi2 : i.val ≥ 2 := by
              have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
              have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              omega
            by_cases heq : i = j
            · subst heq; rw [hc0_diag_ge2 i hi2, CRing.zero_mul]
            · have hlt : i.val < j.val := by
                have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
                omega
              rw [hc0_pair_ge2 i j hi2 hlt, CRing.zero_mul]
        · rfl
      rw [finSum_congr hzj]; exact finSum_zero
  -- Step 4: Conclude for ALL r in Fin n!
  refine ⟨P.coeff i0 i0 i0, ?_⟩
  intro x r
  by_cases hr0 : r.val = 0
  · have hreq : r = i0 := Fin.ext hr0; subst hreq; exact hP0_all x
  · by_cases hr1 : r.val = 1
    · have hreq : r = i1 := Fin.ext hr1; subst hreq
      rw [hP1_eq_j, hP0_all]
      have hjQ : (h12SuperflowVF n).eval (jAct hn x) i0 = (h12SuperflowVF n).eval x i1 := by
        simp [h12SuperflowVF_eval hn, jAct, i0, i1,
          CRing.mul_comm (x ⟨1, by omega⟩) (x ⟨0, by omega⟩)]
      rw [hjQ]
    · have hr2 : r.val ≥ 2 := by omega
      rw [hP_ge2_zero r hr2 x, h12SuperflowVF_eval hn]
      simp only [hr0, hr1, ↓reduceIte, CRing.mul_zero]

/-- Main Theorem 2: For EVERY n >= 3, H_n = D3 x C2 (order 12) possesses a polynomial
    superflow over any field K of characteristic != 2, 3 (in particular R). -/
theorem theorem2_all_n_superflow {K : Type} [CField K] [CharNot23 K] {n : Nat} (hn : n ≥ 3) :
    IsPolySuperflow (G := H12Elem) (h12Act hn) (h12SuperflowVF (K := K) n) :=
  isPolySuperflow_of_unique (h12Act hn) (h12SuperflowVF n)
    (h12SuperflowVF_nonzero hn) (h12SuperflowVF_eqv hn) (h12SuperflowVF_unique hn)

/-- For EVERY n >= 4, |H_n| = 12 < 2 * n!, so psi_n <= 12 / n! < 2! -/
theorem theorem2_order_strictly_less_than_two_fact (n : Nat) (hn : n ≥ 4) :
    allH12.length < 2 * fact n := by
  have hge : fact n ≥ 24 := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 3
      · subst hk; decide
      · have hk4 : k ≥ 4 := by omega
        have h1 := ih hk4
        simp only [fact]
        have h2 : (k + 1) * fact k ≥ 1 * 24 := Nat.mul_le_mul (by omega) h1
        omega
  have hlen : allH12.length = 12 := allH12_length
  omega

end SuperflowDisproof

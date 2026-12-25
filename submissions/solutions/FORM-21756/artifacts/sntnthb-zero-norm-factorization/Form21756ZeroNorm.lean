/-!
# Factorization of Zero-Norm Left Polynomials in Split and Dual Quaternions

Resolving Remark 2 of Li, Scharler, and Schröcker (arXiv:1803.06194,
*J. Comput. Appl. Math.* 349, 2019, pp. 508–522):
"Polynomials with the property ν(C) = 0 are not covered in this text.
Their factorizability requires a separate investigation."

100% standalone pure Lean 4 (`Init`-only, zero external imports, zero custom axioms).
-/

namespace Form21756

/-! ## 1. Algebraic Structures: Rings, Fields, Ordered Fields -/

class AssocRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

class CommField (K : Type u) extends AssocRing K where
  inv : K → K
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_ne_zero : one ≠ zero
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

class CharNeTwo (K : Type u) [CommField K] : Prop where
  two_ne_zero : AssocRing.add (AssocRing.one (R := K)) AssocRing.one ≠ AssocRing.zero

class OrderedField (K : Type u) extends CommField K where
  lt : K → K → Prop
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : K, lt a b → lt (AssocRing.add c a) (AssocRing.add c b)
  mul_pos : ∀ a b : K, lt AssocRing.zero a → lt AssocRing.zero b → lt AssocRing.zero (AssocRing.mul a b)

section RingLemmas
variable {R : Type u} [AssocRing R]

instance : Zero R := ⟨AssocRing.zero⟩
instance : One R := ⟨AssocRing.one⟩
instance : Add R := ⟨AssocRing.add⟩
instance : Neg R := ⟨AssocRing.neg⟩
instance : Sub R := ⟨fun a b => AssocRing.add a (AssocRing.neg b)⟩
instance : Mul R := ⟨AssocRing.mul⟩

theorem r_add_assoc (a b c : R) : (a + b) + c = a + (b + c) := AssocRing.add_assoc a b c
theorem r_add_comm (a b : R) : a + b = b + a := AssocRing.add_comm a b
theorem r_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := AssocRing.mul_assoc a b c
theorem r_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := AssocRing.left_distrib a b c
theorem r_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := AssocRing.right_distrib a b c

instance : Std.Associative (α := R) (· + ·) := ⟨r_add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨r_add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨r_mul_assoc⟩

@[simp] theorem r_zero_add (a : R) : 0 + a = a := AssocRing.zero_add a
@[simp] theorem r_add_zero (a : R) : a + 0 = a := by rw [r_add_comm, r_zero_add]
@[simp] theorem r_add_neg (a : R) : a + -a = 0 := AssocRing.add_neg a
@[simp] theorem r_neg_add (a : R) : -a + a = 0 := by rw [r_add_comm, r_add_neg]

theorem r_sub_eq_add_neg (a b : R) : a - b = a + -b := rfl

@[simp] theorem r_sub_self (a : R) : a - a = 0 := r_add_neg a

theorem r_add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← r_add_assoc, ← r_add_assoc, r_neg_add, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  apply r_add_left_cancel (a := c)
  rw [r_add_comm c a, r_add_comm c b]
  exact h

theorem r_eq_neg_of_add_eq_zero {a b : R} (h : a + b = 0) : b = -a := by
  apply r_add_left_cancel (a := a)
  rw [h, r_add_neg]

@[simp] theorem r_neg_zero : -(0 : R) = 0 :=
  (r_eq_neg_of_add_eq_zero (r_zero_add 0)).symm

@[simp] theorem r_sub_zero (a : R) : a - 0 = a := by
  rw [r_sub_eq_add_neg, r_neg_zero, r_add_zero]

@[simp] theorem r_zero_sub (a : R) : 0 - a = -a := by
  rw [r_sub_eq_add_neg, r_zero_add]

@[simp] theorem r_neg_neg (a : R) : -(-a) = a :=
  (r_eq_neg_of_add_eq_zero (r_neg_add a)).symm

theorem r_neg_add_comm (a b : R) : -(a + b) = -a + -b := by
  symm
  apply r_eq_neg_of_add_eq_zero
  have h : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
  rw [h, r_add_neg, r_add_neg, r_zero_add]

@[simp] theorem r_mul_zero (a : R) : a * 0 = 0 := by
  apply r_add_left_cancel (a := a * 0)
  rw [← r_left_distrib, r_zero_add, r_add_zero]

@[simp] theorem r_zero_mul (a : R) : 0 * a = 0 := by
  apply r_add_left_cancel (a := 0 * a)
  rw [← r_right_distrib, r_zero_add, r_add_zero]

@[simp] theorem r_one_mul (a : R) : 1 * a = a := AssocRing.one_mul a
@[simp] theorem r_mul_one (a : R) : a * 1 = a := AssocRing.mul_one a

theorem r_mul_neg (a b : R) : a * -b = -(a * b) := by
  apply r_eq_neg_of_add_eq_zero
  rw [← r_left_distrib, r_add_neg, r_mul_zero]

theorem r_neg_mul (a b : R) : -a * b = -(a * b) := by
  apply r_eq_neg_of_add_eq_zero
  rw [← r_right_distrib, r_add_neg, r_zero_mul]

theorem r_neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

theorem r_sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    apply r_add_right_cancel (c := -b)
    rw [r_add_neg]; exact h
  · intro h; subst h; exact r_sub_self a

theorem r_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_right_distrib, r_neg_mul]

theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_left_distrib, r_mul_neg]

end RingLemmas

section FieldLemmas
variable {K : Type u} [CommField K]

def finv (a : K) : K := CommField.inv a

theorem f_mul_comm (a b : K) : a * b = b * a := CommField.mul_comm a b

instance : Std.Commutative (α := K) (· * ·) := ⟨f_mul_comm⟩

theorem f_mul_inv {a : K} (ha : a ≠ 0) : a * finv a = 1 := CommField.mul_inv a ha

theorem f_inv_mul {a : K} (ha : a ≠ 0) : finv a * a = 1 := by
  rw [f_mul_comm]; exact f_mul_inv ha

theorem f_mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Classical.em (a = 0) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 : finv a * (a * b) = finv a * 0 := congrArg (fun x => finv a * x) h
    rw [r_mul_zero, ← r_mul_assoc, f_inv_mul ha, r_one_mul] at h1
    exact h1

theorem f_mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases f_mul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem f_mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [r_mul_sub, h, r_sub_self]
  cases f_mul_eq_zero h1 with
  | inl h2 => exact absurd h2 ha
  | inr h2 => exact r_sub_eq_zero.mp h2

theorem f_inv_ne_zero {a : K} (ha : a ≠ 0) : finv a ≠ 0 := by
  intro h
  have h1 : a * finv a = 1 := f_mul_inv ha
  rw [h, r_mul_zero] at h1
  exact CommField.one_ne_zero h1.symm

def twoK (K : Type u) [CommField K] : K := (1 : K) + 1
def halfK (K : Type u) [CommField K] : K := finv (twoK K)

theorem twoK_mul_halfK [CharNeTwo K] : twoK K * halfK K = 1 :=
  f_mul_inv CharNeTwo.two_ne_zero

theorem mul_halfK_add_self [CharNeTwo K] (a : K) : (a + a) * halfK K = a := by
  have h : a + a = a * twoK K := by
    unfold twoK; rw [r_left_distrib, r_mul_one]
  rw [h, r_mul_assoc, twoK_mul_halfK, r_mul_one]

end FieldLemmas

/-! ## 2. Split Quaternions S_K and 2x2 Matrices M_2(K) -/

/-- Split quaternions over a commutative field K, matching Cl^+_{(1,2,0)} in arXiv:1803.06194:
    i_s^2 = 1, j_s^2 = 1, k_s^2 = -1, i_s j_s = -k_s, j_s k_s = i_s, k_s i_s = j_s. -/
structure SplitQuat (K : Type u) where
  a0 : K
  a1 : K
  a2 : K
  a3 : K

namespace SplitQuat

@[ext] theorem ext {K : Type u} {x y : SplitQuat K}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

variable {K : Type u} [CommField K]

def zero : SplitQuat K := ⟨0, 0, 0, 0⟩
def one : SplitQuat K := ⟨1, 0, 0, 0⟩
def scalar (c : K) : SplitQuat K := ⟨c, 0, 0, 0⟩
def add (x y : SplitQuat K) : SplitQuat K :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
def neg (x : SplitQuat K) : SplitQuat K :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩
def mul (x y : SplitQuat K) : SplitQuat K :=
  ⟨x.a0 * y.a0 + x.a1 * y.a1 + x.a2 * y.a2 - x.a3 * y.a3,
   x.a0 * y.a1 + x.a1 * y.a0 + x.a2 * y.a3 - x.a3 * y.a2,
   x.a0 * y.a2 + x.a2 * y.a0 + x.a3 * y.a1 - x.a1 * y.a3,
   x.a0 * y.a3 + x.a3 * y.a0 + x.a2 * y.a1 - x.a1 * y.a2⟩
def conj (x : SplitQuat K) : SplitQuat K :=
  ⟨x.a0, -x.a1, -x.a2, -x.a3⟩
def norm (x : SplitQuat K) : K :=
  x.a0 * x.a0 - x.a1 * x.a1 - x.a2 * x.a2 + x.a3 * x.a3

end SplitQuat

/-- 2x2 matrices over K. -/
structure Mat2 (K : Type u) where
  m11 : K
  m12 : K
  m21 : K
  m22 : K

namespace Mat2

@[ext] theorem ext {K : Type u} {A B : Mat2 K}
    (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12)
    (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) : A = B := by
  cases A; cases B; simp_all

variable {K : Type u} [CommField K]

def zero : Mat2 K := ⟨0, 0, 0, 0⟩
def one : Mat2 K := ⟨1, 0, 0, 1⟩
def scalar (c : K) : Mat2 K := ⟨c, 0, 0, c⟩
def add (A B : Mat2 K) : Mat2 K :=
  ⟨A.m11 + B.m11, A.m12 + B.m12, A.m21 + B.m21, A.m22 + B.m22⟩
def neg (A : Mat2 K) : Mat2 K :=
  ⟨-A.m11, -A.m12, -A.m21, -A.m22⟩
def mul (A B : Mat2 K) : Mat2 K :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21,
   A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21,
   A.m21 * B.m12 + A.m22 * B.m22⟩
def adj (A : Mat2 K) : Mat2 K :=
  ⟨A.m22, -A.m12, -A.m21, A.m11⟩
def det (A : Mat2 K) : K :=
  A.m11 * A.m22 - A.m12 * A.m21
def transpose (A : Mat2 K) : Mat2 K :=
  ⟨A.m11, A.m21, A.m12, A.m22⟩

instance : AssocRing (Mat2 K) where
  zero := Mat2.zero
  one := Mat2.one
  add := Mat2.add
  neg := Mat2.neg
  mul := Mat2.mul
  add_assoc A B C := by apply Mat2.ext <;> simp only [Mat2.add] <;> ac_rfl
  add_comm A B := by apply Mat2.ext <;> simp only [Mat2.add] <;> ac_rfl
  zero_add A := by apply Mat2.ext <;> simp [Mat2.add, Mat2.zero]
  add_neg A := by apply Mat2.ext <;> simp [Mat2.add, Mat2.neg, Mat2.zero]
  mul_assoc A B C := by
    apply Mat2.ext <;> simp only [Mat2.mul, r_left_distrib, r_right_distrib] <;> ac_rfl
  one_mul A := by apply Mat2.ext <;> simp [Mat2.mul, Mat2.one]
  mul_one A := by apply Mat2.ext <;> simp [Mat2.mul, Mat2.one]
  left_distrib A B C := by
    apply Mat2.ext <;> simp only [Mat2.mul, Mat2.add, r_left_distrib] <;> ac_rfl
  right_distrib A B C := by
    apply Mat2.ext <;> simp only [Mat2.mul, Mat2.add, r_right_distrib] <;> ac_rfl

theorem transpose_mul (A B : Mat2 K) : transpose (A * B) = transpose B * transpose A := by
  apply Mat2.ext
  · change A.m11 * B.m11 + A.m12 * B.m21 = B.m11 * A.m11 + B.m21 * A.m12; ac_rfl
  · change A.m21 * B.m11 + A.m22 * B.m21 = B.m11 * A.m21 + B.m21 * A.m22; ac_rfl
  · change A.m11 * B.m12 + A.m12 * B.m22 = B.m12 * A.m11 + B.m22 * A.m12; ac_rfl
  · change A.m21 * B.m12 + A.m22 * B.m22 = B.m12 * A.m21 + B.m22 * A.m22; ac_rfl

theorem transpose_add (A B : Mat2 K) : transpose (A + B) = transpose A + transpose B := by
  apply Mat2.ext <;> rfl

theorem transpose_neg (A : Mat2 K) : transpose (-A) = -transpose A := by
  apply Mat2.ext <;> rfl

theorem transpose_one : transpose (1 : Mat2 K) = 1 := by
  apply Mat2.ext <;> rfl

omit [CommField K] in
theorem transpose_transpose (A : Mat2 K) : transpose (transpose A) = A := by
  apply Mat2.ext <;> rfl

theorem mul_adj (A : Mat2 K) : A * adj A = scalar (det A) := by
  apply Mat2.ext
  · change A.m11 * A.m22 + A.m12 * -A.m21 = A.m11 * A.m22 - A.m12 * A.m21
    rw [r_mul_neg, r_sub_eq_add_neg]
  · change A.m11 * -A.m12 + A.m12 * A.m11 = 0
    rw [r_mul_neg, f_mul_comm A.m12 A.m11, r_neg_add]
  · change A.m21 * A.m22 + A.m22 * -A.m21 = 0
    rw [r_mul_neg, f_mul_comm A.m22 A.m21, r_add_neg]
  · change A.m21 * -A.m12 + A.m22 * A.m11 = A.m11 * A.m22 - A.m12 * A.m21
    rw [r_mul_neg, r_sub_eq_add_neg, f_mul_comm A.m21 A.m12, f_mul_comm A.m22 A.m11, r_add_comm]

theorem adj_mul (A : Mat2 K) : adj A * A = scalar (det A) := by
  apply Mat2.ext
  · change A.m22 * A.m11 + -A.m12 * A.m21 = A.m11 * A.m22 - A.m12 * A.m21
    rw [r_neg_mul, f_mul_comm A.m22 A.m11, r_sub_eq_add_neg]
  · change A.m22 * A.m12 + -A.m12 * A.m22 = 0
    rw [r_neg_mul, f_mul_comm A.m22 A.m12, r_add_neg]
  · change -A.m21 * A.m11 + A.m11 * A.m21 = 0
    rw [r_neg_mul, f_mul_comm A.m21 A.m11, r_neg_add]
  · change -A.m21 * A.m12 + A.m11 * A.m22 = A.m11 * A.m22 - A.m12 * A.m21
    rw [r_neg_mul, f_mul_comm A.m21 A.m12, r_sub_eq_add_neg, r_add_comm]

theorem det_mul (A B : Mat2 K) : det (A * B) = det A * det B := by
  change (A.m11 * B.m11 + A.m12 * B.m21) * (A.m21 * B.m12 + A.m22 * B.m22) -
         (A.m11 * B.m12 + A.m12 * B.m22) * (A.m21 * B.m11 + A.m22 * B.m21) =
         (A.m11 * A.m22 - A.m12 * A.m21) * (B.m11 * B.m22 - B.m12 * B.m21)
  simp only [r_left_distrib, r_right_distrib, r_sub_eq_add_neg, r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg]
  have h1 : A.m11 * B.m11 * (A.m21 * B.m12) + -(A.m11 * B.m12 * (A.m21 * B.m11)) = 0 := by
    have : A.m11 * B.m12 * (A.m21 * B.m11) = A.m11 * B.m11 * (A.m21 * B.m12) := by ac_rfl
    rw [this, r_add_neg]
  have h2 : A.m12 * B.m21 * (A.m22 * B.m22) + -(A.m12 * B.m22 * (A.m22 * B.m21)) = 0 := by
    have : A.m12 * B.m22 * (A.m22 * B.m21) = A.m12 * B.m21 * (A.m22 * B.m22) := by ac_rfl
    rw [this, r_add_neg]
  calc
    _ = (A.m11 * B.m11 * (A.m21 * B.m12) + -(A.m11 * B.m12 * (A.m21 * B.m11))) +
        (A.m12 * B.m21 * (A.m22 * B.m22) + -(A.m12 * B.m22 * (A.m22 * B.m21))) +
        (A.m11 * A.m22 * (B.m11 * B.m22) + -(A.m12 * A.m21 * (B.m11 * B.m22)) +
         (-(A.m11 * A.m22 * (B.m12 * B.m21)) + A.m12 * A.m21 * (B.m12 * B.m21))) := by ac_rfl
    _ = _ := by rw [h1, h2, r_zero_add, r_zero_add]

end Mat2

/-! ## 3. Explicit Involutive Algebra Isomorphism Φ : S_K ≃ M_2(K) -/

section Iso
variable {K : Type u} [CommField K]

/-- Explicit isomorphism Φ : S_K → M_2(K) sending
    a0 + a1 i_s + a2 j_s + a3 k_s ↦ [[a0 + a1, a2 - a3], [a2 + a3, a0 - a1]]. -/
def phi (x : SplitQuat K) : Mat2 K :=
  ⟨x.a0 + x.a1, x.a2 - x.a3, x.a2 + x.a3, x.a0 - x.a1⟩

/-- Inverse isomorphism Φ⁻¹ : M_2(K) → S_K (valid when char(K) ≠ 2). -/
def phiInv (A : Mat2 K) : SplitQuat K :=
  ⟨(A.m11 + A.m22) * halfK K,
   (A.m11 - A.m22) * halfK K,
   (A.m12 + A.m21) * halfK K,
   (A.m21 - A.m12) * halfK K⟩

private theorem add_sub_add_eq (a b : K) : (a + b) + (a - b) = a + a := by
  rw [r_sub_eq_add_neg]
  have h : (a + b) + (a + -b) = (a + a) + (b + -b) := by ac_rfl
  rw [h, r_add_neg, r_add_zero]

private theorem add_sub_sub_eq (a b : K) : (a + b) - (a - b) = b + b := by
  rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_neg_add_comm, r_neg_neg]
  have h : (a + b) + (-a + b) = (a + -a) + (b + b) := by ac_rfl
  rw [h, r_add_neg, r_zero_add]

private theorem sub_add_add_eq (a b : K) : (a - b) + (a + b) = a + a := by
  rw [r_add_comm]; exact add_sub_add_eq a b

theorem phiInv_phi [CharNeTwo K] (x : SplitQuat K) : phiInv (phi x) = x := by
  apply SplitQuat.ext
  · simp only [phiInv, phi]; rw [add_sub_add_eq, mul_halfK_add_self]
  · simp only [phiInv, phi]; rw [add_sub_sub_eq, mul_halfK_add_self]
  · simp only [phiInv, phi]; rw [sub_add_add_eq, mul_halfK_add_self]
  · simp only [phiInv, phi]; rw [add_sub_sub_eq, mul_halfK_add_self]

theorem phi_phiInv [CharNeTwo K] (A : Mat2 K) : phi (phiInv A) = A := by
  apply Mat2.ext
  · simp only [phi, phiInv]; rw [← r_right_distrib, add_sub_add_eq, mul_halfK_add_self]
  · simp only [phi, phiInv]; rw [← r_sub_mul]
    have h : (A.m12 + A.m21) - (A.m21 - A.m12) = A.m12 + A.m12 := by
      rw [r_add_comm A.m12 A.m21, add_sub_sub_eq]
    rw [h, mul_halfK_add_self]
  · simp only [phi, phiInv]; rw [← r_right_distrib]
    have h : (A.m12 + A.m21) + (A.m21 - A.m12) = A.m21 + A.m21 := by
      rw [r_add_comm A.m12 A.m21, add_sub_add_eq]
    rw [h, mul_halfK_add_self]
  · simp only [phi, phiInv]; rw [← r_sub_mul, add_sub_sub_eq, mul_halfK_add_self]

theorem phi_zero : phi (SplitQuat.zero (K := K)) = Mat2.zero := by
  apply Mat2.ext <;> simp [phi, SplitQuat.zero, Mat2.zero]

theorem phi_one : phi (SplitQuat.one (K := K)) = Mat2.one := by
  apply Mat2.ext <;> simp [phi, SplitQuat.one, Mat2.one]

theorem phi_scalar (c : K) : phi (SplitQuat.scalar c) = Mat2.scalar c := by
  apply Mat2.ext <;> simp [phi, SplitQuat.scalar, Mat2.scalar]

theorem phi_add (x y : SplitQuat K) : phi (SplitQuat.add x y) = Mat2.add (phi x) (phi y) := by
  apply Mat2.ext <;> simp only [phi, SplitQuat.add, Mat2.add, r_sub_eq_add_neg, r_neg_add_comm] <;> ac_rfl

theorem phi_neg (x : SplitQuat K) : phi (SplitQuat.neg x) = Mat2.neg (phi x) := by
  apply Mat2.ext <;> simp only [phi, SplitQuat.neg, Mat2.neg, r_sub_eq_add_neg, r_neg_add_comm, r_neg_neg]

theorem phi_conj (x : SplitQuat K) : phi (SplitQuat.conj x) = Mat2.adj (phi x) := by
  apply Mat2.ext <;> simp only [phi, SplitQuat.conj, Mat2.adj, r_sub_eq_add_neg, r_neg_add_comm, r_neg_neg]

theorem phi_mul (x y : SplitQuat K) : phi (SplitQuat.mul x y) = Mat2.mul (phi x) (phi y) := by
  apply Mat2.ext
  · simp only [phi, SplitQuat.mul, Mat2.mul, r_left_distrib, r_right_distrib,
               r_sub_eq_add_neg, r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg]
    ac_rfl
  · simp only [phi, SplitQuat.mul, Mat2.mul, r_left_distrib, r_right_distrib,
               r_sub_eq_add_neg, r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg]
    ac_rfl
  · simp only [phi, SplitQuat.mul, Mat2.mul, r_left_distrib, r_right_distrib,
               r_sub_eq_add_neg, r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg]
    ac_rfl
  · simp only [phi, SplitQuat.mul, Mat2.mul, r_left_distrib, r_right_distrib,
               r_sub_eq_add_neg, r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg]
    ac_rfl

theorem det_phi (x : SplitQuat K) : Mat2.det (phi x) = SplitQuat.norm x := by
  simp only [Mat2.det, phi, SplitQuat.norm, r_left_distrib, r_right_distrib,
             r_sub_eq_add_neg, r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg]
  have h1 : -(x.a0 * x.a1) + x.a1 * x.a0 = 0 := by rw [f_mul_comm x.a1 x.a0, r_neg_add]
  have h2 : x.a2 * x.a3 + -(x.a3 * x.a2) = 0 := by rw [f_mul_comm x.a3 x.a2, r_add_neg]
  calc
    _ = (-(x.a0 * x.a1) + x.a1 * x.a0) + -(x.a2 * x.a3 + -(x.a3 * x.a2)) +
        (x.a0 * x.a0 + -(x.a1 * x.a1) + -(x.a2 * x.a2) + x.a3 * x.a3) := by
          rw [r_neg_add_comm, r_neg_neg]; ac_rfl
    _ = _ := by rw [h1, h2, r_neg_zero, r_zero_add, r_zero_add]

theorem phi_injective [CharNeTwo K] {x y : SplitQuat K} (h : phi x = phi y) : x = y := by
  have h1 := congrArg phiInv h
  rw [phiInv_phi, phiInv_phi] at h1
  exact h1

/-- AssocRing structure on SplitQuat K induced via Φ : S_K ≃ M_2(K). -/
instance [CharNeTwo K] : AssocRing (SplitQuat K) where
  zero := SplitQuat.zero
  one := SplitQuat.one
  add := SplitQuat.add
  neg := SplitQuat.neg
  mul := SplitQuat.mul
  add_assoc a b c := phi_injective (by simp only [phi_add]; exact AssocRing.add_assoc (phi a) (phi b) (phi c))
  add_comm a b := phi_injective (by simp only [phi_add]; exact AssocRing.add_comm (phi a) (phi b))
  zero_add a := phi_injective (by simp only [phi_add, phi_zero]; exact AssocRing.zero_add (phi a))
  add_neg a := phi_injective (by simp only [phi_add, phi_neg, phi_zero]; exact AssocRing.add_neg (phi a))
  mul_assoc a b c := phi_injective (by simp only [phi_mul]; exact AssocRing.mul_assoc (phi a) (phi b) (phi c))
  one_mul a := phi_injective (by simp only [phi_mul, phi_one]; exact AssocRing.one_mul (phi a))
  mul_one a := phi_injective (by simp only [phi_mul, phi_one]; exact AssocRing.mul_one (phi a))
  left_distrib a b c := phi_injective (by simp only [phi_mul, phi_add]; exact AssocRing.left_distrib (phi a) (phi b) (phi c))
  right_distrib a b c := phi_injective (by simp only [phi_mul, phi_add]; exact AssocRing.right_distrib (phi a) (phi b) (phi c))

theorem phi_add' [CharNeTwo K] (x y : SplitQuat K) : phi (x + y) = phi x + phi y := phi_add x y
theorem phi_neg' [CharNeTwo K] (x : SplitQuat K) : phi (-x) = -phi x := phi_neg x
theorem phi_mul' [CharNeTwo K] (x y : SplitQuat K) : phi (x * y) = phi x * phi y := phi_mul x y
theorem phi_zero' [CharNeTwo K] : phi (0 : SplitQuat K) = 0 := phi_zero
theorem phi_one' [CharNeTwo K] : phi (1 : SplitQuat K) = 1 := phi_one

theorem SplitQuat.mul_conj [CharNeTwo K] (x : SplitQuat K) :
    x * SplitQuat.conj x = SplitQuat.scalar (SplitQuat.norm x) := by
  apply phi_injective
  rw [phi_mul', phi_conj, phi_scalar, ← det_phi]
  exact Mat2.mul_adj (phi x)

theorem SplitQuat.conj_mul [CharNeTwo K] (x : SplitQuat K) :
    SplitQuat.conj x * x = SplitQuat.scalar (SplitQuat.norm x) := by
  apply phi_injective
  rw [phi_mul', phi_conj, phi_scalar, ← det_phi]
  exact Mat2.adj_mul (phi x)

theorem SplitQuat.norm_mul [CharNeTwo K] (x y : SplitQuat K) :
    SplitQuat.norm (x * y) = SplitQuat.norm x * SplitQuat.norm y := by
  rw [← det_phi, ← det_phi, ← det_phi, phi_mul']
  exact Mat2.det_mul (phi x) (phi y)

end Iso

/-! ## 4. Left Polynomials R[t] Over Arbitrary Associative Rings -/

section SumHelpers
variable {R : Type u} [AssocRing R]

def sumUpTo (f : Nat → R) : Nat → R
  | 0 => f 0
  | n + 1 => sumUpTo f n + f (n + 1)

theorem sumUpTo_zero_fn (n : Nat) : sumUpTo (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumUpTo, ih, r_zero_add]

theorem sumUpTo_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i ≤ n → f i = g i) :
    sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

theorem sumUpTo_add (f g : Nat → R) (n : Nat) :
    sumUpTo (fun i => f i + g i) n = sumUpTo f n + sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih]
    ac_rfl

theorem sumUpTo_neg (f : Nat → R) (n : Nat) :
    sumUpTo (fun i => -f i) n = -sumUpTo f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih, r_neg_add_comm]

theorem sumUpTo_mul_left (a : R) (f : Nat → R) (n : Nat) :
    a * sumUpTo f n = sumUpTo (fun i => a * f i) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, r_left_distrib, ih]

theorem sumUpTo_mul_right (f : Nat → R) (a : R) (n : Nat) :
    sumUpTo f n * a = sumUpTo (fun i => f i * a) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, r_right_distrib, ih]

theorem sumUpTo_eq_zero {f : Nat → R} {n : Nat} (h : ∀ i, i ≤ n → f i = 0) :
    sumUpTo f n = 0 := by
  rw [sumUpTo_congr h, sumUpTo_zero_fn]

theorem sumUpTo_single {f : Nat → R} {n j : Nat} (hj : j ≤ n)
    (h : ∀ i, i ≤ n → i ≠ j → f i = 0) : sumUpTo f n = f j := by
  induction n with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this; rfl
  | succ k ih =>
    simp only [sumUpTo]
    cases Classical.em (j = k + 1) with
    | inl heq =>
      subst heq
      have hzero : sumUpTo f k = 0 := sumUpTo_eq_zero (fun i hi => h i (Nat.le_succ_of_le hi) (by omega))
      rw [hzero, r_zero_add]
    | inr hne =>
      have hj' : j ≤ k := by omega
      have hlast : f (k + 1) = 0 := h (k + 1) (Nat.le_refl _) (Ne.symm hne)
      rw [ih hj' (fun i hi hne' => h i (Nat.le_succ_of_le hi) hne'), hlast, r_add_zero]

/-- Reindexing double triangular sum for associativity of Cauchy product. -/
theorem sumUpTo_tri_swap (F : Nat → Nat → R) (n : Nat) :
    sumUpTo (fun i => sumUpTo (fun j => F i j) (n - i)) n =
    sumUpTo (fun s => sumUpTo (fun i => F i (s - i)) s) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    have hstep : sumUpTo (fun i => sumUpTo (fun j => F i j) (k + 1 - i)) k =
        sumUpTo (fun i => sumUpTo (fun j => F i j) (k - i)) k +
        sumUpTo (fun i => F i (k + 1 - i)) k := by
      rw [← sumUpTo_add]
      apply sumUpTo_congr
      intro i hi
      have heq : k + 1 - i = (k - i) + 1 := by omega
      rw [heq]; rfl
    have hlast : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
    rw [hstep, ih, hlast]
    simp only [sumUpTo]
    ac_rfl

end SumHelpers

/-- Left polynomials over an associative ring R, represented by coefficients with finite support. -/
structure Poly (R : Type u) [AssocRing R] where
  c : Nat → R
  bound : ∃ N : Nat, ∀ k, N ≤ k → c k = 0

namespace Poly

@[ext] theorem ext {R : Type u} [AssocRing R] {p q : Poly R} (h : ∀ k, p.c k = q.c k) : p = q := by
  cases p; cases q; simp only [mk.injEq]; funext k; exact h k

variable {R : Type u} [AssocRing R]

def zero : Poly R := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def const (r : R) : Poly R :=
  ⟨fun k => if k = 0 then r else 0, ⟨1, fun k hk => by simp [Nat.ne_of_gt hk]⟩⟩

def one : Poly R := const 1

def X : Poly R :=
  ⟨fun k => if k = 1 then 1 else 0, ⟨2, fun k hk => by simp [show k ≠ 1 by omega]⟩⟩

def add (p q : Poly R) : Poly R :=
  ⟨fun k => p.c k + q.c k, by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    exact ⟨Nat.max Np Nq, fun k hk => by
      rw [hp k (Nat.le_trans (Nat.le_max_left _ _) hk),
          hq k (Nat.le_trans (Nat.le_max_right _ _) hk), r_zero_add]⟩⟩

def neg (p : Poly R) : Poly R :=
  ⟨fun k => -p.c k, by
    rcases p.bound with ⟨N, h⟩
    exact ⟨N, fun k hk => by rw [h k hk, r_neg_zero]⟩⟩

def mul (p q : Poly R) : Poly R :=
  ⟨fun k => sumUpTo (fun i => p.c i * q.c (k - i)) k, by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => sumUpTo_eq_zero fun i hi => ?_⟩
    cases Classical.em (Np ≤ i) with
    | inl h1 => rw [hp i h1, r_zero_mul]
    | inr h1 =>
      have h2 : Nq ≤ k - i := by omega
      rw [hq (k - i) h2, r_mul_zero]⟩

instance : AssocRing (Poly R) where
  zero := Poly.zero
  one := Poly.one
  add := Poly.add
  neg := Poly.neg
  mul := Poly.mul
  add_assoc p q r := by apply Poly.ext; intro k; exact r_add_assoc (p.c k) (q.c k) (r.c k)
  add_comm p q := by apply Poly.ext; intro k; exact r_add_comm (p.c k) (q.c k)
  zero_add p := by apply Poly.ext; intro k; exact r_zero_add (p.c k)
  add_neg p := by apply Poly.ext; intro k; exact r_add_neg (p.c k)
  mul_assoc p q r := by
    apply Poly.ext; intro k
    change sumUpTo (fun s => sumUpTo (fun i => p.c i * q.c (s - i)) s * r.c (k - s)) k =
           sumUpTo (fun i => p.c i * sumUpTo (fun j => q.c j * r.c (k - i - j)) (k - i)) k
    have hL : sumUpTo (fun s => sumUpTo (fun i => p.c i * q.c (s - i)) s * r.c (k - s)) k =
              sumUpTo (fun s => sumUpTo (fun i => p.c i * (q.c (s - i) * r.c (k - s))) s) k := by
      apply sumUpTo_congr; intro s _
      rw [sumUpTo_mul_right]
      apply sumUpTo_congr; intro i _
      exact r_mul_assoc _ _ _
    have hR : sumUpTo (fun i => p.c i * sumUpTo (fun j => q.c j * r.c (k - i - j)) (k - i)) k =
              sumUpTo (fun i => sumUpTo (fun j => p.c i * (q.c j * r.c (k - i - j))) (k - i)) k := by
      apply sumUpTo_congr; intro i _
      exact sumUpTo_mul_left _ _ _
    rw [hL, hR, sumUpTo_tri_swap (fun i j => p.c i * (q.c j * r.c (k - i - j))) k]
    apply sumUpTo_congr; intro s hs
    apply sumUpTo_congr; intro i hi
    have : k - i - (s - i) = k - s := by omega
    rw [this]
  one_mul p := by
    apply Poly.ext; intro k
    change sumUpTo (fun i => (if i = 0 then (1 : R) else 0) * p.c (k - i)) k = p.c k
    rw [sumUpTo_single (j := 0) (Nat.zero_le k) (fun i _ hi => by simp [hi])]
    simp
  mul_one p := by
    apply Poly.ext; intro k
    change sumUpTo (fun i => p.c i * (if k - i = 0 then (1 : R) else 0)) k = p.c k
    rw [sumUpTo_single (j := k) (Nat.le_refl k) (fun i hi hne => by
      have : k - i ≠ 0 := by omega
      simp [this])]
    simp
  left_distrib p q r := by
    apply Poly.ext; intro k
    change sumUpTo (fun i => p.c i * (q.c (k - i) + r.c (k - i))) k =
           sumUpTo (fun i => p.c i * q.c (k - i)) k + sumUpTo (fun i => p.c i * r.c (k - i)) k
    rw [← sumUpTo_add]
    apply sumUpTo_congr; intro i _; exact r_left_distrib _ _ _
  right_distrib p q r := by
    apply Poly.ext; intro k
    change sumUpTo (fun i => (p.c i + q.c i) * r.c (k - i)) k =
           sumUpTo (fun i => p.c i * r.c (k - i)) k + sumUpTo (fun i => q.c i * r.c (k - i)) k
    rw [← sumUpTo_add]
    apply sumUpTo_congr; intro i _; exact r_right_distrib _ _ _

@[simp] theorem zero_c (k : Nat) : (0 : Poly R).c k = 0 := rfl
@[simp] theorem add_c (p q : Poly R) (k : Nat) : (p + q).c k = p.c k + q.c k := rfl
@[simp] theorem neg_c (p : Poly R) (k : Nat) : (-p).c k = -p.c k := rfl
@[simp] theorem sub_c (p q : Poly R) (k : Nat) : (p - q).c k = p.c k - q.c k := rfl
@[simp] theorem const_c (r : R) (k : Nat) : (const r).c k = if k = 0 then r else 0 := rfl
@[simp] theorem one_c (k : Nat) : (1 : Poly R).c k = if k = 0 then 1 else 0 := rfl
@[simp] theorem X_c (k : Nat) : (X : Poly R).c k = if k = 1 then 1 else 0 := rfl

theorem const_mul_c (r : R) (p : Poly R) (k : Nat) : (const r * p).c k = r * p.c k := by
  change sumUpTo (fun i => (if i = 0 then r else 0) * p.c (k - i)) k = r * p.c k
  rw [sumUpTo_single (j := 0) (Nat.zero_le k) (fun i _ hi => by simp [hi])]
  simp

theorem mul_const_c (p : Poly R) (r : R) (k : Nat) : (p * const r).c k = p.c k * r := by
  change sumUpTo (fun i => p.c i * (if k - i = 0 then r else 0)) k = p.c k * r
  rw [sumUpTo_single (j := k) (Nat.le_refl k) (fun i hi hne => by
    have : k - i ≠ 0 := by omega
    simp [this])]
  simp

theorem X_mul_c (p : Poly R) (k : Nat) : (X * p).c k = if k = 0 then 0 else p.c (k - 1) := by
  cases k with
  | zero =>
    change sumUpTo (fun i => (if i = 1 then (1 : R) else 0) * p.c (0 - i)) 0 = 0
    simp [sumUpTo]
  | succ m =>
    change sumUpTo (fun i => (if i = 1 then (1 : R) else 0) * p.c (m + 1 - i)) (m + 1) = p.c m
    rw [sumUpTo_single (j := 1) (by omega) (fun i _ hi => by simp [hi])]
    simp

theorem mul_X_c (p : Poly R) (k : Nat) : (p * X).c k = if k = 0 then 0 else p.c (k - 1) := by
  cases k with
  | zero =>
    change sumUpTo (fun i => p.c i * (if 0 - i = 1 then (1 : R) else 0)) 0 = 0
    simp [sumUpTo]
  | succ m =>
    change sumUpTo (fun i => p.c i * (if m + 1 - i = 1 then (1 : R) else 0)) (m + 1) = p.c m
    rw [sumUpTo_single (j := m) (by omega) (fun i hi hne => by
      have : m + 1 - i ≠ 1 := by omega
      simp [this])]
    simp

theorem X_mul_eq_mul_X (p : Poly R) : X * p = p * X := by
  apply Poly.ext; intro k; rw [X_mul_c, mul_X_c]

theorem const_mul_const (a b : R) : const a * const b = const (a * b) := by
  apply Poly.ext; intro k; rw [const_mul_c]
  cases k <;> simp

theorem const_add (a b : R) : const (a + b) = const a + const b := by
  apply Poly.ext; intro k; cases k <;> simp

theorem const_zero : const (0 : R) = 0 := by
  apply Poly.ext; intro k; cases k <;> simp

/-- Linear monic polynomial t - h. -/
def linear (h : R) : Poly R := X - const h

/-- Product of monic linear factors (t - h_1)(t - h_2)...(t - h_n). -/
def prodLinear : List R → Poly R
  | [] => 1
  | h :: hs => linear h * prodLinear hs

theorem prodLinear_nil : prodLinear ([] : List R) = 1 := rfl
theorem prodLinear_cons (h : R) (hs : List R) : prodLinear (h :: hs) = linear h * prodLinear hs := rfl
theorem prodLinear_append (hs ks : List R) :
    prodLinear (hs ++ ks) = prodLinear hs * prodLinear ks := by
  induction hs with
  | nil => simp [prodLinear]
  | cons h t ih => simp [prodLinear, ih, r_mul_assoc]

/-- Degree bound predicate: all coefficients above n vanish. -/
def HasDegBound (p : Poly R) (n : Nat) : Prop := ∀ k, n < k → p.c k = 0

/-- Monic polynomial of exact degree n. -/
def IsMonicDeg (p : Poly R) (n : Nat) : Prop := p.c n = 1 ∧ HasDegBound p n

/-- Exact degree n (leading coefficient nonzero). -/
def HasDeg (p : Poly R) (n : Nat) : Prop := p.c n ≠ 0 ∧ HasDegBound p n

theorem HasDegBound.mono {p : Poly R} {m n : Nat} (h : HasDegBound p m) (hmn : m ≤ n) :
    HasDegBound p n :=
  fun k hk => h k (Nat.lt_of_le_of_lt hmn hk)

theorem HasDegBound.add {p q : Poly R} {n : Nat} (hp : HasDegBound p n) (hq : HasDegBound q n) :
    HasDegBound (p + q) n :=
  fun k hk => by simp [hp k hk, hq k hk]

theorem HasDegBound.sub {p q : Poly R} {n : Nat} (hp : HasDegBound p n) (hq : HasDegBound q n) :
    HasDegBound (p - q) n :=
  fun k hk => by simp [hp k hk, hq k hk]

theorem HasDegBound.const (r : R) : HasDegBound (const r) 0 :=
  fun k hk => by simp [Nat.ne_of_gt hk]

theorem HasDegBound.mul {p q : Poly R} {m n : Nat}
    (hp : HasDegBound p m) (hq : HasDegBound q n) : HasDegBound (p * q) (m + n) := by
  intro k hk
  change sumUpTo (fun i => p.c i * q.c (k - i)) k = 0
  apply sumUpTo_eq_zero; intro i hi
  cases Classical.em (m < i) with
  | inl h1 => rw [hp i h1, r_zero_mul]
  | inr h1 =>
    have h2 : n < k - i := by omega
    rw [hq (k - i) h2, r_mul_zero]

theorem mul_c_top {p q : Poly R} {m n : Nat}
    (hp : HasDegBound p m) (hq : HasDegBound q n) :
    (p * q).c (m + n) = p.c m * q.c n := by
  change sumUpTo (fun i => p.c i * q.c (m + n - i)) (m + n) = p.c m * q.c n
  rw [sumUpTo_single (j := m) (by omega) (fun i hi hne => by
    cases Classical.em (m < i) with
    | inl h1 => rw [hp i h1, r_zero_mul]
    | inr h1 =>
      have h2 : n < m + n - i := by omega
      rw [hq (m + n - i) h2, r_mul_zero])]
  have : m + n - m = n := by omega
  rw [this]

theorem IsMonicDeg.linear (h : R) : IsMonicDeg (linear h) 1 := by
  constructor
  · change (X - const h).c 1 = 1
    rw [sub_c, X_c, const_c]; simp
  · intro k hk
    change (X - const h).c k = 0
    rw [sub_c, X_c, const_c]
    simp [show k ≠ 1 by omega, show k ≠ 0 by omega]

theorem IsMonicDeg.mul {p q : Poly R} {m n : Nat}
    (hp : IsMonicDeg p m) (hq : IsMonicDeg q n) : IsMonicDeg (p * q) (m + n) := by
  constructor
  · rw [mul_c_top hp.2 hq.2, hp.1, hq.1, r_one_mul]
  · exact HasDegBound.mul hp.2 hq.2

theorem IsMonicDeg.prodLinear (hs : List R) : IsMonicDeg (prodLinear hs) hs.length := by
  induction hs with
  | nil =>
    constructor
    · change (1 : Poly R).c 0 = 1; simp
    · intro k hk; change (1 : Poly R).c k = 0; simp [show k ≠ 0 by omega]
  | cons h t ih =>
    have h1 := IsMonicDeg.mul (IsMonicDeg.linear h) ih
    simp only [List.length_cons, Nat.add_comm 1 t.length] at h1 ⊢
    exact h1

/-- Ring homomorphism lifting to Poly. -/
def map {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0) (p : Poly R) : Poly S :=
  ⟨fun k => f (p.c k), by
    rcases p.bound with ⟨N, h⟩
    exact ⟨N, fun k hk => by rw [h k hk, hf0]⟩⟩

theorem map_add {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (p q : Poly R) :
    map f hf0 (p + q) = map f hf0 p + map f hf0 q := by
  apply Poly.ext; intro k; exact hfadd (p.c k) (q.c k)

theorem map_neg {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0)
    (hfneg : ∀ a, f (-a) = -f a) (p : Poly R) :
    map f hf0 (-p) = -map f hf0 p := by
  apply Poly.ext; intro k; exact hfneg (p.c k)

theorem map_sumUpTo {S : Type v} [AssocRing S] (f : R → S)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (g : Nat → R) (n : Nat) :
    f (sumUpTo g n) = sumUpTo (fun i => f (g i)) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumUpTo, hfadd, ih]

theorem map_mul {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfmul : ∀ a b, f (a * b) = f a * f b)
    (p q : Poly R) : map f hf0 (p * q) = map f hf0 p * map f hf0 q := by
  apply Poly.ext; intro k
  change f (sumUpTo (fun i => p.c i * q.c (k - i)) k) =
         sumUpTo (fun i => f (p.c i) * f (q.c (k - i))) k
  rw [map_sumUpTo f hfadd]
  apply sumUpTo_congr; intro i _; exact hfmul _ _

theorem map_const {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0) (r : R) :
    map f hf0 (const r) = const (f r) := by
  apply Poly.ext; intro k; cases k <;> simp [map, hf0]

theorem map_linear {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfneg : ∀ a, f (-a) = -f a) (h : R) :
    map f hf0 (linear h) = linear (f h) := by
  apply Poly.ext; intro k
  change f ((X - const h).c k) = (X - const (f h)).c k
  rw [sub_c, sub_c, X_c, X_c, const_c, const_c, r_sub_eq_add_neg, r_sub_eq_add_neg, hfadd, hfneg]
  cases k with
  | zero => simp [hf0]
  | succ m =>
    cases m with
    | zero => simp [hf1, hf0]
    | succ _ => simp [hf0]

theorem map_prodLinear {S : Type v} [AssocRing S] (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfadd : ∀ a b, f (a + b) = f a + f b) (hfneg : ∀ a, f (-a) = -f a)
    (hfmul : ∀ a b, f (a * b) = f a * f b) (hs : List R) :
    map f hf0 (prodLinear hs) = prodLinear (hs.map f) := by
  induction hs with
  | nil =>
    change map f hf0 (const 1) = const 1
    rw [map_const, hf1]
  | cons h t ih =>
    simp only [prodLinear, List.map_cons, map_mul f hf0 hfadd hfmul,
               map_linear f hf0 hf1 hfadd hfneg, ih]

end Poly

section CommPoly
variable {K : Type u} [CommField K]

theorem Poly.mul_comm (p q : Poly K) : p * q = q * p := by
  apply Poly.ext; intro k
  change sumUpTo (fun i => p.c i * q.c (k - i)) k =
         sumUpTo (fun i => q.c i * p.c (k - i)) k
  have hrev : ∀ n (f : Nat → K), sumUpTo f n = sumUpTo (fun i => f (n - i)) n := by
    intro n
    induction n with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      simp only [sumUpTo]
      have h1 : sumUpTo (fun i => f (m + 1 - i)) m = sumUpTo (fun i => f (m - i + 1)) m := by
        apply sumUpTo_congr; intro i hi
        have : m + 1 - i = m - i + 1 := by omega
        rw [this]
      have h2 : sumUpTo (fun i => f (i + 1)) m + f 0 = sumUpTo f (m + 1) := by
        clear ih h1
        induction m with
        | zero => simp [sumUpTo]; ac_rfl
        | succ r ihr =>
          simp only [sumUpTo] at ihr ⊢
          have : sumUpTo (fun i => f (i + 1)) r + f (r + 1 + 1) + f 0 =
                 (sumUpTo (fun i => f (i + 1)) r + f 0) + f (r + 1 + 1) := by ac_rfl
          rw [this, ihr]
      rw [h1, ← ih (fun i => f (i + 1)), Nat.sub_self, h2]; rfl
  rw [hrev k (fun i => p.c i * q.c (k - i))]
  apply sumUpTo_congr; intro i hi
  have : k - (k - i) = i := by omega
  rw [this, f_mul_comm]

instance : Std.Commutative (α := Poly K) (· * ·) := ⟨Poly.mul_comm⟩

end CommPoly

/-! ## 5. Lifting Φ to Polynomials and Norm Polynomial ν(C) -/

section PolyLift
variable {K : Type u} [CommField K] [CharNeTwo K]

def phiPoly (C : Poly (SplitQuat K)) : Poly (Mat2 K) :=
  Poly.map phi phi_zero' C

def phiInvPoly (M : Poly (Mat2 K)) : Poly (SplitQuat K) :=
  Poly.map phiInv (by rw [← phi_zero', phiInv_phi]) M

theorem phiInvPoly_phiPoly (C : Poly (SplitQuat K)) : phiInvPoly (phiPoly C) = C := by
  apply Poly.ext; intro k; exact phiInv_phi (C.c k)

theorem phiPoly_phiInvPoly (M : Poly (Mat2 K)) : phiPoly (phiInvPoly M) = M := by
  apply Poly.ext; intro k; exact phi_phiInv (M.c k)

theorem phiPoly_injective {C D : Poly (SplitQuat K)} (h : phiPoly C = phiPoly D) : C = D := by
  have h1 := congrArg phiInvPoly h
  rw [phiInvPoly_phiPoly, phiInvPoly_phiPoly] at h1
  exact h1

theorem phiPoly_mul (C D : Poly (SplitQuat K)) : phiPoly (C * D) = phiPoly C * phiPoly D :=
  Poly.map_mul phi phi_zero' phi_add' phi_mul' C D

theorem phiPoly_const (c : SplitQuat K) : phiPoly (Poly.const c) = Poly.const (phi c) :=
  Poly.map_const phi phi_zero' c

theorem phiPoly_prodLinear (hs : List (SplitQuat K)) :
    phiPoly (Poly.prodLinear hs) = Poly.prodLinear (hs.map phi) :=
  Poly.map_prodLinear phi phi_zero' phi_one' phi_add' phi_neg' phi_mul' hs

/-- Polynomial conjugation C*(t) = Σ c_k* t^k. -/
def conjPoly (C : Poly (SplitQuat K)) : Poly (SplitQuat K) :=
  Poly.map SplitQuat.conj (by apply SplitQuat.ext <;> (first | rfl | exact r_neg_zero)) C

/-- Norm polynomial ν(C) = C * C* in S_K[t]. -/
def normPoly (C : Poly (SplitQuat K)) : Poly (SplitQuat K) :=
  C * conjPoly C

/-- Adjugate polynomial adj(M) in M_2(K)[t]. -/
def adjPoly (M : Poly (Mat2 K)) : Poly (Mat2 K) :=
  Poly.map Mat2.adj (by apply Mat2.ext <;> (first | rfl | exact r_neg_zero)) M

theorem phiPoly_conjPoly (C : Poly (SplitQuat K)) : phiPoly (conjPoly C) = adjPoly (phiPoly C) := by
  apply Poly.ext; intro k; exact phi_conj (C.c k)

/-- Extract the four scalar polynomial entries of M ∈ M_2(K)[t]. -/
def matEntry (proj : Mat2 K → K) (h0 : proj 0 = 0) (M : Poly (Mat2 K)) : Poly K :=
  ⟨fun k => proj (M.c k), by
    rcases M.bound with ⟨N, h⟩
    exact ⟨N, fun k hk => by rw [h k hk, h0]⟩⟩

def m11Poly (M : Poly (Mat2 K)) : Poly K := matEntry Mat2.m11 rfl M
def m12Poly (M : Poly (Mat2 K)) : Poly K := matEntry Mat2.m12 rfl M
def m21Poly (M : Poly (Mat2 K)) : Poly K := matEntry Mat2.m21 rfl M
def m22Poly (M : Poly (Mat2 K)) : Poly K := matEntry Mat2.m22 rfl M

/-- Construct M ∈ M_2(K)[t] from four scalar polynomials. -/
def mkMat2Poly (a b c d : Poly K) : Poly (Mat2 K) :=
  ⟨fun k => ⟨a.c k, b.c k, c.c k, d.c k⟩, by
    rcases a.bound with ⟨Na, ha⟩
    rcases b.bound with ⟨Nb, hb⟩
    rcases c.bound with ⟨Nc, hc⟩
    rcases d.bound with ⟨Nd, hd⟩
    refine ⟨Na + Nb + Nc + Nd, fun k hk => ?_⟩
    apply Mat2.ext
    · exact ha k (by omega)
    · exact hb k (by omega)
    · exact hc k (by omega)
    · exact hd k (by omega)⟩

omit [CharNeTwo K] in
theorem mkMat2Poly_eta (M : Poly (Mat2 K)) :
    mkMat2Poly (m11Poly M) (m12Poly M) (m21Poly M) (m22Poly M) = M := by
  apply Poly.ext; intro k; apply Mat2.ext <;> rfl

omit [CharNeTwo K] in
theorem m11Poly_mul (A B : Poly (Mat2 K)) :
    m11Poly (A * B) = m11Poly A * m11Poly B + m12Poly A * m21Poly B := by
  apply Poly.ext; intro k
  change (sumUpTo (fun i => A.c i * B.c (k - i)) k).m11 =
         sumUpTo (fun i => (A.c i).m11 * (B.c (k - i)).m11) k +
         sumUpTo (fun i => (A.c i).m12 * (B.c (k - i)).m21) k
  rw [← sumUpTo_add]
  have h : ∀ n (g : Nat → Mat2 K), (sumUpTo g n).m11 = sumUpTo (fun i => (g i).m11) n := by
    intro n g; induction n with | zero => rfl | succ r ih => exact congrArg (· + (g (r + 1)).m11) ih
  rw [h]; rfl

omit [CharNeTwo K] in
theorem m12Poly_mul (A B : Poly (Mat2 K)) :
    m12Poly (A * B) = m11Poly A * m12Poly B + m12Poly A * m22Poly B := by
  apply Poly.ext; intro k
  change (sumUpTo (fun i => A.c i * B.c (k - i)) k).m12 =
         sumUpTo (fun i => (A.c i).m11 * (B.c (k - i)).m12) k +
         sumUpTo (fun i => (A.c i).m12 * (B.c (k - i)).m22) k
  rw [← sumUpTo_add]
  have h : ∀ n (g : Nat → Mat2 K), (sumUpTo g n).m12 = sumUpTo (fun i => (g i).m12) n := by
    intro n g; induction n with | zero => rfl | succ r ih => exact congrArg (· + (g (r + 1)).m12) ih
  rw [h]; rfl

omit [CharNeTwo K] in
theorem m21Poly_mul (A B : Poly (Mat2 K)) :
    m21Poly (A * B) = m21Poly A * m11Poly B + m22Poly A * m21Poly B := by
  apply Poly.ext; intro k
  change (sumUpTo (fun i => A.c i * B.c (k - i)) k).m21 =
         sumUpTo (fun i => (A.c i).m21 * (B.c (k - i)).m11) k +
         sumUpTo (fun i => (A.c i).m22 * (B.c (k - i)).m21) k
  rw [← sumUpTo_add]
  have h : ∀ n (g : Nat → Mat2 K), (sumUpTo g n).m21 = sumUpTo (fun i => (g i).m21) n := by
    intro n g; induction n with | zero => rfl | succ r ih => exact congrArg (· + (g (r + 1)).m21) ih
  rw [h]; rfl

omit [CharNeTwo K] in
theorem m22Poly_mul (A B : Poly (Mat2 K)) :
    m22Poly (A * B) = m21Poly A * m12Poly B + m22Poly A * m22Poly B := by
  apply Poly.ext; intro k
  change (sumUpTo (fun i => A.c i * B.c (k - i)) k).m22 =
         sumUpTo (fun i => (A.c i).m21 * (B.c (k - i)).m12) k +
         sumUpTo (fun i => (A.c i).m22 * (B.c (k - i)).m22) k
  rw [← sumUpTo_add]
  have h : ∀ n (g : Nat → Mat2 K), (sumUpTo g n).m22 = sumUpTo (fun i => (g i).m22) n := by
    intro n g; induction n with | zero => rfl | succ r ih => exact congrArg (· + (g (r + 1)).m22) ih
  rw [h]; rfl

/-- Determinant polynomial det(M) = m11*m22 - m12*m21 ∈ K[t]. -/
def detPoly (M : Poly (Mat2 K)) : Poly K :=
  m11Poly M * m22Poly M - m12Poly M * m21Poly M

omit [CharNeTwo K] in
theorem mul_adjPoly (M : Poly (Mat2 K)) :
    M * adjPoly M = mkMat2Poly (detPoly M) 0 0 (detPoly M) := by
  rw [← mkMat2Poly_eta (M * adjPoly M)]
  have h11 : m11Poly (M * adjPoly M) = detPoly M := by
    rw [m11Poly_mul]
    have ha11 : m11Poly (adjPoly M) = m22Poly M := by apply Poly.ext; intro k; rfl
    have ha21 : m21Poly (adjPoly M) = -m21Poly M := by apply Poly.ext; intro k; rfl
    rw [ha11, ha21, r_mul_neg]; rfl
  have h12 : m12Poly (M * adjPoly M) = 0 := by
    rw [m12Poly_mul]
    have ha12 : m12Poly (adjPoly M) = -m12Poly M := by apply Poly.ext; intro k; rfl
    have ha22 : m22Poly (adjPoly M) = m11Poly M := by apply Poly.ext; intro k; rfl
    rw [ha12, ha22, r_mul_neg, Poly.mul_comm (m12Poly M) (m11Poly M), r_neg_add]
  have h21 : m21Poly (M * adjPoly M) = 0 := by
    rw [m21Poly_mul]
    have ha11 : m11Poly (adjPoly M) = m22Poly M := by apply Poly.ext; intro k; rfl
    have ha21 : m21Poly (adjPoly M) = -m21Poly M := by apply Poly.ext; intro k; rfl
    rw [ha11, ha21, r_mul_neg, Poly.mul_comm (m22Poly M) (m21Poly M), r_add_neg]
  have h22 : m22Poly (M * adjPoly M) = detPoly M := by
    rw [m22Poly_mul]
    have ha12 : m12Poly (adjPoly M) = -m12Poly M := by apply Poly.ext; intro k; rfl
    have ha22 : m22Poly (adjPoly M) = m11Poly M := by apply Poly.ext; intro k; rfl
    rw [ha12, ha22, r_mul_neg, Poly.mul_comm (m21Poly M) (m12Poly M),
        Poly.mul_comm (m22Poly M) (m11Poly M), r_add_comm]; rfl
  rw [h11, h12, h21, h22]

/-- Theorem 1 (Norm-Determinant Correspondence): ν(C) = 0 in S_K[t] ↔ det(Φ(C)) = 0 in K[t]. -/
theorem normPoly_eq_zero_iff (C : Poly (SplitQuat K)) :
    normPoly C = 0 ↔ detPoly (phiPoly C) = 0 := by
  constructor
  · intro h
    have h1 : phiPoly (normPoly C) = 0 := by
      rw [h]; apply Poly.ext; intro k; exact phi_zero'
    unfold normPoly at h1
    rw [phiPoly_mul, phiPoly_conjPoly, mul_adjPoly] at h1
    apply Poly.ext; intro k
    have hk := congrArg (fun M : Poly (Mat2 K) => (M.c k).m11) h1
    exact hk
  · intro h
    apply phiPoly_injective
    unfold normPoly
    rw [phiPoly_mul, phiPoly_conjPoly, mul_adjPoly, h]
    apply Poly.ext; intro k
    rw [show (phiPoly (0 : Poly (SplitQuat K))).c k = 0 from phi_zero']
    apply Mat2.ext <;> rfl

end PolyLift

/-! ## 6. Companion-Matrix Row Peeling and Left/Right Vector Factorization -/

/-- Quadratic Factor Property (QFP): every monic polynomial of degree ≥ 3 over K
    possesses a monic quadratic factor in K[t]. Holds for ℝ (by FTA) and ℂ. -/
class HasQuadFactor (K : Type u) [CommField K] : Prop where
  has_quad_factor : ∀ (n : Nat) (F : Poly K), 3 ≤ n → Poly.IsMonicDeg F n →
    ∃ (p q : K) (U : Poly K),
      F = (Poly.X * Poly.X + Poly.const p * Poly.X + Poly.const q) * U

section RowPeeling
variable {K : Type u} [CommField K]

/-- Every nonzero coefficient of a bounded polynomial has a maximal nonzero index. -/
theorem exists_max_nonzero_above (U : Poly K) (r : Nat) (h : ∃ k, r < k ∧ U.c k ≠ 0) :
    ∃ m, r < m ∧ U.c m ≠ 0 ∧ ∀ j, m < j → U.c j = 0 := by
  rcases U.bound with ⟨N, hN⟩
  -- Strong downward induction from N
  suffices ∀ d, (∃ k, r < k ∧ k ≤ d ∧ U.c k ≠ 0) →
      ∃ m, r < m ∧ U.c m ≠ 0 ∧ ∀ j, m < j → j ≤ d → U.c j = 0 by
    rcases h with ⟨k0, hk0r, hk0ne⟩
    have hk0N : k0 ≤ N := by
      cases Classical.em (k0 ≤ N) with
      | inl hle => exact hle
      | inr hgt => exact absurd (hN k0 (by omega)) hk0ne
    rcases this N ⟨k0, hk0r, hk0N, hk0ne⟩ with ⟨m, hmr, hmne, hmtop⟩
    refine ⟨m, hmr, hmne, fun j hjm => ?_⟩
    cases Classical.em (j ≤ N) with
    | inl hle => exact hmtop j hjm hle
    | inr hgt => exact hN j (by omega)
  intro d
  induction d with
  | zero =>
    rintro ⟨k, hkr, hk0, _⟩; omega
  | succ d ih =>
    rintro ⟨k, hkr, hkd, hkne⟩
    cases Classical.em (U.c (d + 1) = 0) with
    | inl hd0 =>
      have hk' : k ≤ d := by
        cases Classical.em (k = d + 1) with
        | inl heq => subst heq; exact absurd hd0 hkne
        | inr hne => omega
      rcases ih ⟨k, hkr, hk', hkne⟩ with ⟨m, hmr, hmne, hmtop⟩
      refine ⟨m, hmr, hmne, fun j hjm hjd => ?_⟩
      cases Classical.em (j = d + 1) with
      | inl heq => subst heq; exact hd0
      | inr hne => exact hmtop j hjm (by omega)
    | inr hdne =>
      refine ⟨d + 1, by omega, hdne, fun j hjm hjd => by omega⟩

/-- If M is monic of degree d and M * U is monic of degree d + r, then U is monic of degree r. -/
theorem isMonicDeg_of_mul_monic {M U : Poly K} {d r : Nat}
    (hM : Poly.IsMonicDeg M d) (hMU : Poly.IsMonicDeg (M * U) (d + r)) :
    Poly.IsMonicDeg U r := by
  have hbound : Poly.HasDegBound U r := by
    intro k hkr
    cases Classical.em (U.c k = 0) with
    | inl h0 => exact h0
    | inr hne =>
      rcases exists_max_nonzero_above U r ⟨k, hkr, hne⟩ with ⟨m, hmr, hmne, hmtop⟩
      have htop : (M * U).c (d + m) = M.c d * U.c m := Poly.mul_c_top hM.2 hmtop
      rw [hM.1, r_one_mul] at htop
      have hzero : (M * U).c (d + m) = 0 := hMU.2 (d + m) (by omega)
      rw [hzero] at htop
      exact absurd htop.symm hmne
  constructor
  · have htop : (M * U).c (d + r) = M.c d * U.c r := Poly.mul_c_top hM.2 hbound
    rw [hM.1, r_one_mul, hMU.1] at htop
    exact htop.symm
  · exact hbound

theorem isMonicDeg_quad (p q : K) :
    Poly.IsMonicDeg (Poly.X * Poly.X + Poly.const p * Poly.X + Poly.const q) 2 := by
  have hX2 : Poly.IsMonicDeg (Poly.X * Poly.X : Poly K) 2 := by
    have hX1 : Poly.IsMonicDeg (Poly.X : Poly K) 1 := by
      constructor
      · simp
      · intro k hk; simp [show k ≠ 1 by omega]
    exact Poly.IsMonicDeg.mul hX1 hX1
  have hpX : Poly.HasDegBound (Poly.const p * Poly.X) 1 := by
    intro k hk
    rw [Poly.const_mul_c, Poly.X_c]
    simp [show k ≠ 1 by omega]
  have hq0 : Poly.HasDegBound (Poly.const q) 0 := Poly.HasDegBound.const q
  constructor
  · simp only [Poly.add_c]
    rw [hX2.1, hpX 2 (by omega), hq0 2 (by omega), r_add_zero, r_add_zero]
  · intro k hk
    simp only [Poly.add_c]
    rw [hX2.2 k hk, hpX k (by omega), hq0 k (by omega), r_zero_add, r_zero_add]

theorem hasDegBound_of_X_mul {u : Poly K} {m : Nat} (h : Poly.HasDegBound (Poly.X * u) (m + 1)) :
    Poly.HasDegBound u m := by
  intro k hk
  have h1 := h (k + 1) (by omega)
  rw [Poly.X_mul_c] at h1
  simpa using h1

theorem m11Poly_const (A : Mat2 K) : m11Poly (Poly.const A) = Poly.const A.m11 := by
  apply Poly.ext; intro k; cases k <;> rfl
theorem m12Poly_const (A : Mat2 K) : m12Poly (Poly.const A) = Poly.const A.m12 := by
  apply Poly.ext; intro k; cases k <;> rfl
theorem m21Poly_const (A : Mat2 K) : m21Poly (Poly.const A) = Poly.const A.m21 := by
  apply Poly.ext; intro k; cases k <;> rfl
theorem m22Poly_const (A : Mat2 K) : m22Poly (Poly.const A) = Poly.const A.m22 := by
  apply Poly.ext; intro k; cases k <;> rfl

theorem m11Poly_linear (H : Mat2 K) : m11Poly (Poly.linear H) = Poly.X - Poly.const H.m11 := by
  apply Poly.ext; intro k
  cases k with
  | zero => rfl
  | succ r => cases r <;> rfl

theorem m12Poly_linear (H : Mat2 K) : m12Poly (Poly.linear H) = -Poly.const H.m12 := by
  apply Poly.ext; intro k
  cases k with
  | zero => change (0 : K) - H.m12 = -H.m12; rw [r_zero_sub]
  | succ r =>
    cases r with
    | zero => change (0 : K) - 0 = -(0 : K); rw [r_sub_zero, r_neg_zero]
    | succ _ => change (0 : K) - 0 = -(0 : K); rw [r_sub_zero, r_neg_zero]

theorem m21Poly_linear (H : Mat2 K) : m21Poly (Poly.linear H) = -Poly.const H.m21 := by
  apply Poly.ext; intro k
  cases k with
  | zero => change (0 : K) - H.m21 = -H.m21; rw [r_zero_sub]
  | succ r =>
    cases r with
    | zero => change (0 : K) - 0 = -(0 : K); rw [r_sub_zero, r_neg_zero]
    | succ _ => change (0 : K) - 0 = -(0 : K); rw [r_sub_zero, r_neg_zero]

theorem m22Poly_linear (H : Mat2 K) : m22Poly (Poly.linear H) = Poly.X - Poly.const H.m22 := by
  apply Poly.ext; intro k
  cases k with
  | zero => rfl
  | succ r => cases r <;> rfl

/-- Companion-Matrix Row Peeling Lemma:
    Over any field K with HasQuadFactor, for any n ≥ 1 and any w1, w2 ∈ K[t]
    with w1 monic of degree n and deg(w2) ≤ n - 1, there exist H_1, ..., H_n ∈ M_2(K)
    such that the first row of (tI - H_1)...(tI - H_n) equals (w1, w2). -/
theorem row_peeling_exists [HasQuadFactor K] :
    ∀ (n : Nat) (w1 w2 : Poly K), 1 ≤ n → Poly.IsMonicDeg w1 n → Poly.HasDegBound w2 (n - 1) →
      ∃ Hs : List (Mat2 K), Hs.length = n ∧
        m11Poly (Poly.prodLinear Hs) = w1 ∧ m12Poly (Poly.prodLinear Hs) = w2 := by
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ m ih =>
    intro w1 w2 _ hw1 hw2
    cases m with
    | zero =>
      -- Base case n = 1: H_1 = [[-w1(0), -w2(0)], [0, 0]]
      let H1 : Mat2 K := ⟨-w1.c 0, -w2.c 0, 0, 0⟩
      refine ⟨[H1], rfl, ?_, ?_⟩
      · simp only [Poly.prodLinear, r_mul_one, m11Poly_linear]
        apply Poly.ext; intro k
        cases k with
        | zero =>
          change (0 : K) - (-w1.c 0) = w1.c 0
          rw [r_zero_sub, r_neg_neg]
        | succ r =>
          cases r with
          | zero =>
            change (1 : K) - 0 = w1.c 1
            rw [r_sub_zero]; exact hw1.1.symm
          | succ s =>
            change (0 : K) - 0 = w1.c (s + 2)
            rw [r_sub_zero]; exact (hw1.2 (s + 2) (by omega)).symm
      · simp only [Poly.prodLinear, r_mul_one, m12Poly_linear]
        apply Poly.ext; intro k
        cases k with
        | zero =>
          change -(-w2.c 0) = w2.c 0; rw [r_neg_neg]
        | succ r =>
          change -(0 : K) = w2.c (r + 1); rw [r_neg_zero]; exact (hw2 (r + 1) (by omega)).symm
    | succ r =>
      -- Inductive step n = r + 2 ≥ 2
      let F : Poly K := Poly.X * w1 + w2
      have hXw1 : Poly.IsMonicDeg (Poly.X * w1) (r + 3) := by
        have hX1 : Poly.IsMonicDeg (Poly.X : Poly K) 1 := ⟨by simp, fun k hk => by simp [show k ≠ 1 by omega]⟩
        have hmul := Poly.IsMonicDeg.mul hX1 hw1
        simpa [Nat.add_comm 1 (r + 2)] using hmul
      have hF : Poly.IsMonicDeg F (r + 3) := by
        constructor
        · simp only [F, Poly.add_c, hXw1.1, hw2 (r + 3) (by omega), r_add_zero]
        · intro k hk
          simp only [F, Poly.add_c, hXw1.2 k hk, hw2 k (by omega), r_zero_add]
      rcases HasQuadFactor.has_quad_factor (r + 3) F (by omega) hF with ⟨p, q, u1, hFfac⟩
      have hu1 : Poly.IsMonicDeg u1 (r + 1) := by
        have hM := isMonicDeg_quad p q
        have hF' : Poly.IsMonicDeg ((Poly.X * Poly.X + Poly.const p * Poly.X + Poly.const q) * u1) (2 + (r + 1)) := by
          rw [← hFfac]; simpa [Nat.add_comm 2 (r + 1)] using hF
        exact isMonicDeg_of_mul_monic hM hF'
      let u2 : Poly K := (Poly.X + Poly.const p) * u1 - w1
      have hXu2 : Poly.X * u2 = w2 - Poly.const q * u1 := by
        have h1 : Poly.X * u2 = (Poly.X * Poly.X + Poly.const p * Poly.X) * u1 - Poly.X * w1 := by
          dsimp only [u2]
          rw [r_mul_sub, ← r_mul_assoc, r_left_distrib, Poly.X_mul_eq_mul_X (Poly.const p)]
        have h2 : (Poly.X * Poly.X + Poly.const p * Poly.X) * u1 + Poly.const q * u1 = Poly.X * w1 + w2 := by
          rw [← r_right_distrib, ← hFfac]
        rw [h1]
        apply r_add_right_cancel (c := Poly.X * w1 + Poly.const q * u1)
        have hL : ((Poly.X * Poly.X + Poly.const p * Poly.X) * u1 - Poly.X * w1) + (Poly.X * w1 + Poly.const q * u1) =
                  ((Poly.X * Poly.X + Poly.const p * Poly.X) * u1 + Poly.const q * u1) + (- (Poly.X * w1) + Poly.X * w1) := by
          rw [r_sub_eq_add_neg]; ac_rfl
        have hR : (w2 - Poly.const q * u1) + (Poly.X * w1 + Poly.const q * u1) =
                  (Poly.X * w1 + w2) + (-(Poly.const q * u1) + Poly.const q * u1) := by
          rw [r_sub_eq_add_neg]; ac_rfl
        rw [hL, hR, r_neg_add, r_neg_add, r_add_zero, r_add_zero, h2]
      have hu2_bound : Poly.HasDegBound u2 r := by
        apply hasDegBound_of_X_mul
        rw [hXu2]
        apply Poly.HasDegBound.sub hw2
        have hqb : Poly.HasDegBound (Poly.const q * u1) (0 + (r + 1)) :=
          Poly.HasDegBound.mul (Poly.HasDegBound.const q) hu1.2
        simpa using hqb
      rcases ih u1 u2 (by omega) hu1 hu2_bound with ⟨Hs', hlen', hm11', hm12'⟩
      let Hlast : Mat2 K := ⟨-p, -q, 1, 0⟩
      refine ⟨Hs' ++ [Hlast], by simp [hlen'], ?_, ?_⟩
      · rw [Poly.prodLinear_append, m11Poly_mul, hm11', hm12']
        have hl11 : m11Poly (Poly.prodLinear [Hlast]) = Poly.X + Poly.const p := by
          simp only [Poly.prodLinear, r_mul_one, m11Poly_linear]
          apply Poly.ext; intro k; cases k <;> simp [r_sub_eq_add_neg, Hlast]
        have hl21 : m21Poly (Poly.prodLinear [Hlast]) = -1 := by
          simp only [Poly.prodLinear, r_mul_one, m21Poly_linear]; rfl
        rw [hl11, hl21, r_mul_neg, r_mul_one, Poly.mul_comm u1]
        dsimp only [u2]
        rw [r_sub_eq_add_neg, r_neg_add_comm, r_neg_neg]
        have : (Poly.X + Poly.const p) * u1 + (-((Poly.X + Poly.const p) * u1) + w1) =
               ((Poly.X + Poly.const p) * u1 + -((Poly.X + Poly.const p) * u1)) + w1 := by ac_rfl
        rw [this, r_add_neg, r_zero_add]
      · rw [Poly.prodLinear_append, m12Poly_mul, hm11', hm12']
        have hl12 : m12Poly (Poly.prodLinear [Hlast]) = Poly.const q := by
          simp only [Poly.prodLinear, r_mul_one, m12Poly_linear]
          apply Poly.ext; intro k; cases k <;> simp [Hlast]
        have hl22 : m22Poly (Poly.prodLinear [Hlast]) = Poly.X := by
          simp only [Poly.prodLinear, r_mul_one, m22Poly_linear]
          apply Poly.ext; intro k; cases k <;> simp [Hlast]
        rw [hl12, hl22, Poly.mul_comm u1, Poly.mul_comm u2, hXu2]
        rw [r_sub_eq_add_neg]
        have : Poly.const q * u1 + (w2 + -(Poly.const q * u1)) =
               (Poly.const q * u1 + -(Poly.const q * u1)) + w2 := by ac_rfl
        rw [this, r_add_neg, r_zero_add]

/-- Conjugation of a product of linear matrix polynomials by an invertible matrix Q. -/
theorem mat2_conj_prodLinear {Q Qinv : Mat2 K} (hQQ : Q * Qinv = 1) (hQinvQ : Qinv * Q = 1)
    (Hs : List (Mat2 K)) :
    Poly.const Q * Poly.prodLinear Hs * Poly.const Qinv =
    Poly.prodLinear (Hs.map (fun H => Q * H * Qinv)) := by
  induction Hs with
  | nil =>
    simp only [Poly.prodLinear, List.map_nil, r_mul_one, Poly.const_mul_const, hQQ]
    rfl
  | cons H tail ih =>
    simp only [Poly.prodLinear, List.map_cons]
    have hlin : Poly.const Q * Poly.linear H * Poly.const Qinv = Poly.linear (Q * H * Qinv) := by
      unfold Poly.linear
      rw [r_mul_sub, r_sub_mul, ← Poly.X_mul_eq_mul_X (Poly.const Q), r_mul_assoc,
          Poly.const_mul_const, hQQ, show Poly.const (1 : Mat2 K) = 1 from rfl, r_mul_one,
          Poly.const_mul_const, Poly.const_mul_const]
    calc
      Poly.const Q * (Poly.linear H * Poly.prodLinear tail) * Poly.const Qinv
        = (Poly.const Q * Poly.linear H * (Poly.const Qinv * Poly.const Q)) * Poly.prodLinear tail * Poly.const Qinv := by
            rw [Poly.const_mul_const, hQinvQ, show Poly.const (1 : Mat2 K) = 1 from rfl, r_mul_one]; ac_rfl
      _ = (Poly.const Q * Poly.linear H * Poly.const Qinv) * (Poly.const Q * Poly.prodLinear tail * Poly.const Qinv) := by
            ac_rfl
      _ = Poly.linear (Q * H * Qinv) * Poly.prodLinear (tail.map (fun H => Q * H * Qinv)) := by
            rw [hlin, ih]

/-- For any nonzero vector (β1, β2) ∈ K^2, there exists Q ∈ GL_2(K) with first row (β1, β2). -/
theorem exists_gl2_first_row (β1 β2 : K) (hne : β1 ≠ 0 ∨ β2 ≠ 0) :
    ∃ Q Qinv : Mat2 K, Q * Qinv = 1 ∧ Qinv * Q = 1 ∧ Q.m11 = β1 ∧ Q.m12 = β2 := by
  cases Classical.em (β1 = 0) with
  | inl h0 =>
    have h2 : β2 ≠ 0 := by cases hne with | inl h => exact absurd h0 h | inr h => exact h
    refine ⟨⟨0, β2, 1, 0⟩, ⟨0, 1, finv β2, 0⟩, ?_, ?_, h0.symm, rfl⟩
    · apply Mat2.ext
      · change 0 * 0 + β2 * finv β2 = 1; rw [r_zero_mul, r_zero_add, f_mul_inv h2]
      · change 0 * 1 + β2 * 0 = 0; simp
      · change 1 * 0 + 0 * finv β2 = 0; simp
      · change 1 * 1 + 0 * 0 = 1; simp
    · apply Mat2.ext
      · change 0 * 0 + 1 * 1 = 1; simp
      · change 0 * β2 + 1 * 0 = 0; simp
      · change finv β2 * 0 + 0 * 1 = 0; simp
      · change finv β2 * β2 + 0 * 0 = 1; rw [r_mul_zero, r_add_zero, f_inv_mul h2]
  | inr h1 =>
    refine ⟨⟨β1, β2, 0, 1⟩, ⟨finv β1, -(β2 * finv β1), 0, 1⟩, ?_, ?_, rfl, rfl⟩
    · apply Mat2.ext
      · change β1 * finv β1 + β2 * 0 = 1; rw [r_mul_zero, r_add_zero, f_mul_inv h1]
      · change β1 * -(β2 * finv β1) + β2 * 1 = 0
        rw [r_mul_neg, r_mul_one, show β1 * (β2 * finv β1) = (β1 * finv β1) * β2 by ac_rfl,
            f_mul_inv h1, r_one_mul, r_neg_add]
      · change 0 * finv β1 + 1 * 0 = 0; simp
      · change 0 * -(β2 * finv β1) + 1 * 1 = 1; simp
    · apply Mat2.ext
      · change finv β1 * β1 + -(β2 * finv β1) * 0 = 1; rw [r_mul_zero, r_add_zero, f_inv_mul h1]
      · change finv β1 * β2 + -(β2 * finv β1) * 1 = 0
        rw [r_mul_one, f_mul_comm (finv β1) β2, r_add_neg]
      · change 0 * β1 + 1 * 0 = 0; simp
      · change 0 * β2 + 1 * 1 = 1; simp

/-- General Row Vector Factorization over any QFP field K:
    For any n ≥ 1 and any (v1, v2) ∈ K[t]^2 of degree n with leading vector β = (v1.c n, v2.c n) ≠ 0,
    there exists Hs : List (Mat2 K) of length n such that βᵀ · prodLinear(Hs) = (v1, v2). -/
theorem row_factorization [HasQuadFactor K] (n : Nat) (hn : 1 ≤ n) (v1 v2 : Poly K)
    (hv1 : Poly.HasDegBound v1 n) (hv2 : Poly.HasDegBound v2 n)
    (hne : v1.c n ≠ 0 ∨ v2.c n ≠ 0) :
    ∃ Hs : List (Mat2 K), Hs.length = n ∧
      Poly.const (v1.c n) * m11Poly (Poly.prodLinear Hs) +
      Poly.const (v2.c n) * m21Poly (Poly.prodLinear Hs) = v1 ∧
      Poly.const (v1.c n) * m12Poly (Poly.prodLinear Hs) +
      Poly.const (v2.c n) * m22Poly (Poly.prodLinear Hs) = v2 := by
  rcases exists_gl2_first_row (v1.c n) (v2.c n) hne with ⟨Q, Qinv, hQQ, hQinvQ, hQ11, hQ12⟩
  -- Transform (v1, v2) by Qinv on the right: (w1, w2) = (v1, v2) * Qinv
  let w1 : Poly K := v1 * Poly.const Qinv.m11 + v2 * Poly.const Qinv.m21
  let w2 : Poly K := v1 * Poly.const Qinv.m12 + v2 * Poly.const Qinv.m22
  have hw1 : Poly.IsMonicDeg w1 n := by
    constructor
    · change (v1 * Poly.const Qinv.m11 + v2 * Poly.const Qinv.m21).c n = 1
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c, ← hQ11, ← hQ12]
      exact congrArg Mat2.m11 hQQ
    · intro k hk
      change (v1 * Poly.const Qinv.m11 + v2 * Poly.const Qinv.m21).c k = 0
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c, hv1 k hk, hv2 k hk, r_zero_mul, r_zero_mul, r_zero_add]
  have hw2 : Poly.HasDegBound w2 (n - 1) := by
    intro k hk
    cases Classical.em (k = n) with
    | inl hkn =>
      rw [hkn]
      change (v1 * Poly.const Qinv.m12 + v2 * Poly.const Qinv.m22).c n = 0
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c, ← hQ11, ← hQ12]
      exact congrArg Mat2.m12 hQQ
    | inr hne' =>
      have hgt : n < k := by omega
      change (v1 * Poly.const Qinv.m12 + v2 * Poly.const Qinv.m22).c k = 0
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c, hv1 k hgt, hv2 k hgt, r_zero_mul, r_zero_mul, r_zero_add]
  rcases row_peeling_exists n w1 w2 hn hw1 hw2 with ⟨Gs, hlenG, hm11G, hm12G⟩
  -- Conjugate Gs by Qinv on left, Q on right: P = Qinv * prodLinear(Gs) * Q = prodLinear(Gs.map ...)
  let Hs := Gs.map (fun G => Qinv * G * Q)
  have hP : Poly.prodLinear Hs = Poly.const Qinv * Poly.prodLinear Gs * Poly.const Q :=
    (mat2_conj_prodLinear hQinvQ hQQ Gs).symm
  have hQP : Poly.const Q * Poly.prodLinear Hs = Poly.prodLinear Gs * Poly.const Q := by
    rw [hP]
    calc
      Poly.const Q * (Poly.const Qinv * Poly.prodLinear Gs * Poly.const Q)
        = (Poly.const Q * Poly.const Qinv) * Poly.prodLinear Gs * Poly.const Q := by ac_rfl
      _ = Poly.prodLinear Gs * Poly.const Q := by
            rw [Poly.const_mul_const, hQQ, show Poly.const (1 : Mat2 K) = 1 from rfl, r_one_mul]
  refine ⟨Hs, by simp [Hs, hlenG], ?_, ?_⟩
  · have h11 := congrArg m11Poly hQP
    rw [m11Poly_mul, m11Poly_mul, hm11G, hm12G, m11Poly_const, m12Poly_const, m21Poly_const, hQ11, hQ12] at h11
    rw [h11]
    dsimp only [w1, w2]
    have hc1 : Qinv.m11 * Q.m11 + Qinv.m12 * Q.m21 = 1 := congrArg Mat2.m11 hQinvQ
    have hc2 : Qinv.m21 * Q.m11 + Qinv.m22 * Q.m21 = 0 := congrArg Mat2.m21 hQinvQ
    calc
      (v1 * Poly.const Qinv.m11 + v2 * Poly.const Qinv.m21) * Poly.const (v1.c n) +
      (v1 * Poly.const Qinv.m12 + v2 * Poly.const Qinv.m22) * Poly.const Q.m21
        = v1 * (Poly.const Qinv.m11 * Poly.const Q.m11 + Poly.const Qinv.m12 * Poly.const Q.m21) +
          v2 * (Poly.const Qinv.m21 * Poly.const Q.m11 + Poly.const Qinv.m22 * Poly.const Q.m21) := by
            rw [← hQ11, r_right_distrib, r_right_distrib, r_left_distrib, r_left_distrib]; ac_rfl
      _ = v1 * Poly.const 1 + v2 * Poly.const 0 := by
            rw [Poly.const_mul_const, Poly.const_mul_const, Poly.const_mul_const, Poly.const_mul_const,
                ← Poly.const_add, ← Poly.const_add, hc1, hc2]
      _ = v1 := by rw [Poly.const_zero, r_mul_zero, r_add_zero, show Poly.const (1 : K) = 1 from rfl, r_mul_one]
  · have h12 := congrArg m12Poly hQP
    rw [m12Poly_mul, m12Poly_mul, hm11G, hm12G, m11Poly_const, m12Poly_const, m22Poly_const, hQ11, hQ12] at h12
    rw [h12]
    dsimp only [w1, w2]
    have hc1 : Qinv.m11 * Q.m12 + Qinv.m12 * Q.m22 = 0 := congrArg Mat2.m12 hQinvQ
    have hc2 : Qinv.m21 * Q.m12 + Qinv.m22 * Q.m22 = 1 := congrArg Mat2.m22 hQinvQ
    calc
      (v1 * Poly.const Qinv.m11 + v2 * Poly.const Qinv.m21) * Poly.const (v2.c n) +
      (v1 * Poly.const Qinv.m12 + v2 * Poly.const Qinv.m22) * Poly.const Q.m22
        = v1 * (Poly.const Qinv.m11 * Poly.const Q.m12 + Poly.const Qinv.m12 * Poly.const Q.m22) +
          v2 * (Poly.const Qinv.m21 * Poly.const Q.m12 + Poly.const Qinv.m22 * Poly.const Q.m22) := by
            rw [← hQ12, r_right_distrib, r_right_distrib, r_left_distrib, r_left_distrib]; ac_rfl
      _ = v1 * Poly.const 0 + v2 * Poly.const 1 := by
            rw [Poly.const_mul_const, Poly.const_mul_const, Poly.const_mul_const, Poly.const_mul_const,
                ← Poly.const_add, ← Poly.const_add, hc1, hc2]
      _ = v2 := by rw [Poly.const_zero, r_mul_zero, r_zero_add, show Poly.const (1 : K) = 1 from rfl, r_mul_one]

/-- Transpose of a matrix polynomial. -/
def transposePoly (M : Poly (Mat2 K)) : Poly (Mat2 K) :=
  Poly.map Mat2.transpose (by apply Mat2.ext <;> rfl) M

theorem transposePoly_mul (A B : Poly (Mat2 K)) :
    transposePoly (A * B) = transposePoly B * transposePoly A := by
  apply Poly.ext; intro k
  change Mat2.transpose (sumUpTo (fun i => A.c i * B.c (k - i)) k) =
         sumUpTo (fun i => Mat2.transpose (B.c i) * Mat2.transpose (A.c (k - i))) k
  rw [Poly.map_sumUpTo Mat2.transpose Mat2.transpose_add]
  have hrev : ∀ n (f : Nat → Mat2 K), sumUpTo f n = sumUpTo (fun i => f (n - i)) n := by
    intro n; induction n with
    | zero => intro f; rfl
    | succ m ih =>
      intro f; simp only [sumUpTo]
      have h1 : sumUpTo (fun i => f (m + 1 - i)) m = sumUpTo (fun i => f (m - i + 1)) m := by
        apply sumUpTo_congr; intro i hi; rw [show m + 1 - i = m - i + 1 by omega]
      have h2 : sumUpTo (fun i => f (i + 1)) m + f 0 = sumUpTo f (m + 1) := by
        clear ih h1; induction m with
        | zero => simp [sumUpTo]; ac_rfl
        | succ r ihr =>
          simp only [sumUpTo] at ihr ⊢
          have : sumUpTo (fun i => f (i + 1)) r + f (r + 1 + 1) + f 0 =
                 (sumUpTo (fun i => f (i + 1)) r + f 0) + f (r + 1 + 1) := by ac_rfl
          rw [this, ihr]
      rw [h1, ← ih (fun i => f (i + 1)), Nat.sub_self, h2]; rfl
  rw [hrev k (fun i => Mat2.transpose (A.c i * B.c (k - i)))]
  apply sumUpTo_congr; intro i hi
  rw [Mat2.transpose_mul, show k - (k - i) = i by omega]

theorem transposePoly_prodLinear (Hs : List (Mat2 K)) :
    transposePoly (Poly.prodLinear Hs) = Poly.prodLinear (Hs.reverse.map Mat2.transpose) := by
  induction Hs with
  | nil =>
    apply Poly.ext; intro k; cases k <;> (apply Mat2.ext <;> rfl)
  | cons H tail ih =>
    simp only [Poly.prodLinear, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
               Poly.prodLinear_append, transposePoly_mul, ih]
    congr 1
    apply Poly.ext; intro k
    change Mat2.transpose ((Poly.linear H).c k) = ((Poly.linear (Mat2.transpose H) * 1).c k)
    rw [r_mul_one]
    cases k with
    | zero => apply Mat2.ext <;> (change (0 : K) - _ = (0 : K) - _; rfl)
    | succ m =>
      cases m with
      | zero => apply Mat2.ext <;> rfl
      | succ _ => apply Mat2.ext <;> rfl

/-- General Column Vector Factorization over any QFP field K (by transpose duality):
    For any n ≥ 1 and any (u1, u2) ∈ K[t]^2 of degree n with leading vector α = (u1.c n, u2.c n) ≠ 0,
    there exists Hs : List (Mat2 K) of length n such that prodLinear(Hs) · α = (u1, u2). -/
theorem col_factorization [HasQuadFactor K] (n : Nat) (hn : 1 ≤ n) (u1 u2 : Poly K)
    (hu1 : Poly.HasDegBound u1 n) (hu2 : Poly.HasDegBound u2 n)
    (hne : u1.c n ≠ 0 ∨ u2.c n ≠ 0) :
    ∃ Hs : List (Mat2 K), Hs.length = n ∧
      m11Poly (Poly.prodLinear Hs) * Poly.const (u1.c n) +
      m12Poly (Poly.prodLinear Hs) * Poly.const (u2.c n) = u1 ∧
      m21Poly (Poly.prodLinear Hs) * Poly.const (u1.c n) +
      m22Poly (Poly.prodLinear Hs) * Poly.const (u2.c n) = u2 := by
  rcases row_factorization n hn u1 u2 hu1 hu2 hne with ⟨Gs, hlenG, h1, h2⟩
  refine ⟨Gs.reverse.map Mat2.transpose, by simp [hlenG], ?_, ?_⟩
  · rw [← transposePoly_prodLinear]
    have hm11 : m11Poly (transposePoly (Poly.prodLinear Gs)) = m11Poly (Poly.prodLinear Gs) := rfl
    have hm12 : m12Poly (transposePoly (Poly.prodLinear Gs)) = m21Poly (Poly.prodLinear Gs) := rfl
    rw [hm11, hm12, Poly.mul_comm (m11Poly _), Poly.mul_comm (m21Poly _)]
    exact h1
  · rw [← transposePoly_prodLinear]
    have hm21 : m21Poly (transposePoly (Poly.prodLinear Gs)) = m12Poly (Poly.prodLinear Gs) := rfl
    have hm22 : m22Poly (transposePoly (Poly.prodLinear Gs)) = m22Poly (Poly.prodLinear Gs) := rfl
    rw [hm21, hm22, Poly.mul_comm (m12Poly _), Poly.mul_comm (m22Poly _)]
    exact h2

end RowPeeling

/-! ## 7. Main Theorem A: Complete Characterization of Definition-2 Factorizability
    of Zero-Norm Split Quaternion Polynomials -/

section MainTheoremA
variable {K : Type u} [CommField K] [CharNeTwo K]

omit [CharNeTwo K] in
/-- A nonzero matrix A ∈ M_2(K) with det(A) = 0 factors as an outer product α βᵀ. -/
theorem mat2_rank1_of_det_zero (A : Mat2 K) (hne : A ≠ 0) (hdet : Mat2.det A = 0) :
    ∃ α1 α2 β1 β2 : K, (α1 ≠ 0 ∨ α2 ≠ 0) ∧ (β1 ≠ 0 ∨ β2 ≠ 0) ∧
      A = ⟨α1 * β1, α1 * β2, α2 * β1, α2 * β2⟩ := by
  have hrel : A.m11 * A.m22 = A.m12 * A.m21 := r_sub_eq_zero.mp hdet
  cases Classical.em (A.m11 = 0) with
  | inr h11 =>
    refine ⟨A.m11, A.m21, 1, A.m12 * finv A.m11, Or.inl h11, Or.inl CommField.one_ne_zero, ?_⟩
    apply Mat2.ext
    · change A.m11 = A.m11 * 1; rw [r_mul_one]
    · change A.m12 = A.m11 * (A.m12 * finv A.m11)
      rw [show A.m11 * (A.m12 * finv A.m11) = (A.m11 * finv A.m11) * A.m12 by ac_rfl, f_mul_inv h11, r_one_mul]
    · change A.m21 = A.m21 * 1; rw [r_mul_one]
    · change A.m22 = A.m21 * (A.m12 * finv A.m11)
      apply f_mul_left_cancel h11
      rw [show A.m11 * (A.m21 * (A.m12 * finv A.m11)) = (A.m11 * finv A.m11) * (A.m12 * A.m21) by ac_rfl,
          f_mul_inv h11, r_one_mul, hrel]
  | inl h11 =>
    rw [h11, r_zero_mul] at hrel
    cases f_mul_eq_zero hrel.symm with
    | inl h12 =>
      -- First row is (0, 0), so second row is nonzero
      have hrow2 : A.m21 ≠ 0 ∨ A.m22 ≠ 0 := by
        cases Classical.em (A.m21 = 0) with
        | inr h21 => exact Or.inl h21
        | inl h21 =>
          cases Classical.em (A.m22 = 0) with
          | inr h22 => exact Or.inr h22
          | inl h22 =>
            exact absurd (Mat2.ext h11 h12 h21 h22) hne
      refine ⟨0, 1, A.m21, A.m22, Or.inr CommField.one_ne_zero, hrow2, ?_⟩
      apply Mat2.ext <;> simp [h11, h12]
    | inr h21 =>
      -- First column is (0, 0), so second column is nonzero
      have hcol2 : A.m12 ≠ 0 ∨ A.m22 ≠ 0 := by
        cases Classical.em (A.m12 = 0) with
        | inr h12 => exact Or.inl h12
        | inl h12 =>
          cases Classical.em (A.m22 = 0) with
          | inr h22 => exact Or.inr h22
          | inl h22 =>
            exact absurd (Mat2.ext h11 h12 h21 h22) hne
      refine ⟨A.m12, A.m22, 0, 1, hcol2, Or.inr CommField.one_ne_zero, ?_⟩
      apply Mat2.ext <;> simp [h11, h21]

omit [CharNeTwo K] in
/-- For a rank-1 matrix A = α βᵀ, adj(A) * X = 0 iff every column of X is a multiple of α. -/
theorem adj_mul_eq_zero_iff (α1 α2 β1 β2 : K) (hα : α1 ≠ 0 ∨ α2 ≠ 0) (hβ : β1 ≠ 0 ∨ β2 ≠ 0)
    (X : Mat2 K) :
    Mat2.adj ⟨α1 * β1, α1 * β2, α2 * β1, α2 * β2⟩ * X = 0 ↔
    ∃ w1 w2 : K, X = ⟨α1 * w1, α1 * w2, α2 * w1, α2 * w2⟩ := by
  constructor
  · intro h
    have h11 : α2 * β2 * X.m11 + -(α1 * β2) * X.m21 = 0 := congrArg Mat2.m11 h
    have h12 : α2 * β2 * X.m12 + -(α1 * β2) * X.m22 = 0 := congrArg Mat2.m12 h
    have h21 : -(α2 * β1) * X.m11 + α1 * β1 * X.m21 = 0 := congrArg Mat2.m21 h
    have h22 : -(α2 * β1) * X.m12 + α1 * β1 * X.m22 = 0 := congrArg Mat2.m22 h
    have hcol1 : α2 * X.m11 = α1 * X.m21 := by
      cases hβ with
      | inl hb1 =>
        apply f_mul_left_cancel hb1
        have : β1 * (α2 * X.m11) - β1 * (α1 * X.m21) = -( -(α2 * β1) * X.m11 + α1 * β1 * X.m21 ) := by
          rw [r_neg_add_comm, r_neg_mul, r_neg_neg, r_sub_eq_add_neg]; ac_rfl
        have hzero : β1 * (α2 * X.m11) - β1 * (α1 * X.m21) = 0 := by rw [this, h21, r_neg_zero]
        exact r_sub_eq_zero.mp hzero
      | inr hb2 =>
        apply f_mul_left_cancel hb2
        have : β2 * (α2 * X.m11) - β2 * (α1 * X.m21) = α2 * β2 * X.m11 + -(α1 * β2) * X.m21 := by
          rw [r_neg_mul, r_sub_eq_add_neg]; ac_rfl
        have hzero : β2 * (α2 * X.m11) - β2 * (α1 * X.m21) = 0 := by rw [this, h11]
        exact r_sub_eq_zero.mp hzero
    have hcol2 : α2 * X.m12 = α1 * X.m22 := by
      cases hβ with
      | inl hb1 =>
        apply f_mul_left_cancel hb1
        have : β1 * (α2 * X.m12) - β1 * (α1 * X.m22) = -( -(α2 * β1) * X.m12 + α1 * β1 * X.m22 ) := by
          rw [r_neg_add_comm, r_neg_mul, r_neg_neg, r_sub_eq_add_neg]; ac_rfl
        have hzero : β1 * (α2 * X.m12) - β1 * (α1 * X.m22) = 0 := by rw [this, h22, r_neg_zero]
        exact r_sub_eq_zero.mp hzero
      | inr hb2 =>
        apply f_mul_left_cancel hb2
        have : β2 * (α2 * X.m12) - β2 * (α1 * X.m22) = α2 * β2 * X.m12 + -(α1 * β2) * X.m22 := by
          rw [r_neg_mul, r_sub_eq_add_neg]; ac_rfl
        have hzero : β2 * (α2 * X.m12) - β2 * (α1 * X.m22) = 0 := by rw [this, h12]
        exact r_sub_eq_zero.mp hzero
    cases hα with
    | inl ha1 =>
      refine ⟨X.m11 * finv α1, X.m12 * finv α1, ?_⟩
      apply Mat2.ext
      · rw [show α1 * (X.m11 * finv α1) = (α1 * finv α1) * X.m11 by ac_rfl, f_mul_inv ha1, r_one_mul]
      · rw [show α1 * (X.m12 * finv α1) = (α1 * finv α1) * X.m12 by ac_rfl, f_mul_inv ha1, r_one_mul]
      · apply f_mul_left_cancel ha1
        rw [show α1 * (α2 * (X.m11 * finv α1)) = (α1 * finv α1) * (α2 * X.m11) by ac_rfl,
            f_mul_inv ha1, r_one_mul, hcol1]
      · apply f_mul_left_cancel ha1
        rw [show α1 * (α2 * (X.m12 * finv α1)) = (α1 * finv α1) * (α2 * X.m12) by ac_rfl,
            f_mul_inv ha1, r_one_mul, hcol2]
    | inr ha2 =>
      refine ⟨X.m21 * finv α2, X.m22 * finv α2, ?_⟩
      apply Mat2.ext
      · apply f_mul_left_cancel ha2
        rw [show α2 * (α1 * (X.m21 * finv α2)) = (α2 * finv α2) * (α1 * X.m21) by ac_rfl,
            f_mul_inv ha2, r_one_mul, hcol1]
      · apply f_mul_left_cancel ha2
        rw [show α2 * (α1 * (X.m22 * finv α2)) = (α2 * finv α2) * (α1 * X.m22) by ac_rfl,
            f_mul_inv ha2, r_one_mul, hcol2]
      · rw [show α2 * (X.m21 * finv α2) = (α2 * finv α2) * X.m21 by ac_rfl, f_mul_inv ha2, r_one_mul]
      · rw [show α2 * (X.m22 * finv α2) = (α2 * finv α2) * X.m22 by ac_rfl, f_mul_inv ha2, r_one_mul]
  · rintro ⟨w1, w2, rfl⟩
    apply Mat2.ext
    · change α2 * β2 * (α1 * w1) + -(α1 * β2) * (α2 * w1) = 0
      rw [r_neg_mul, show α1 * β2 * (α2 * w1) = α2 * β2 * (α1 * w1) by ac_rfl, r_add_neg]
    · change α2 * β2 * (α1 * w2) + -(α1 * β2) * (α2 * w2) = 0
      rw [r_neg_mul, show α1 * β2 * (α2 * w2) = α2 * β2 * (α1 * w2) by ac_rfl, r_add_neg]
    · change -(α2 * β1) * (α1 * w1) + α1 * β1 * (α2 * w1) = 0
      rw [r_neg_mul, show α1 * β1 * (α2 * w1) = α2 * β1 * (α1 * w1) by ac_rfl, r_neg_add]
    · change -(α2 * β1) * (α1 * w2) + α1 * β1 * (α2 * w2) = 0
      rw [r_neg_mul, show α1 * β1 * (α2 * w2) = α2 * β1 * (α1 * w2) by ac_rfl, r_neg_add]

/-- Leading coefficient of a zero-norm polynomial has zero norm. -/
theorem leading_norm_zero {C : Poly (SplitQuat K)} {n : Nat}
    (hdeg : Poly.HasDeg C n) (hnu : normPoly C = 0) :
    SplitQuat.norm (C.c n) = 0 := by
  have hconj_bound : Poly.HasDegBound (conjPoly C) n := by
    intro k hk
    change SplitQuat.conj (C.c k) = 0
    rw [hdeg.2 k hk]
    apply SplitQuat.ext <;> (first | rfl | exact r_neg_zero)
  have htop : (normPoly C).c (n + n) = C.c n * (conjPoly C).c n :=
    Poly.mul_c_top hdeg.2 hconj_bound
  rw [hnu] at htop
  change (0 : SplitQuat K) = C.c n * SplitQuat.conj (C.c n) at htop
  rw [SplitQuat.mul_conj] at htop
  exact (congrArg SplitQuat.a0 htop).symm

/-- MAIN THEOREM A (Complete Characterization of Definition-2 Factorizability of Zero-Norm
    Split Quaternion Polynomials):
    Over any field K (char K ≠ 2) with HasQuadFactor (in particular ℝ or ℂ),
    for any C ∈ S_K[t] of degree n ≥ 1 with vanishing norm ν(C) = 0 and leading coefficient c_n,
    the following four conditions are mutually equivalent:
      (1) Definition-2 factorizability: ∃ h_1,...,h_n ∈ S_K, C = c_n (t - h_1)...(t - h_n)
      (2) Conjugate annihilation:       c_n* · C = 0 in S_K[t]
      (3) Principal right ideal:        ∀ k, ∃ r_k ∈ S_K, c_k = c_n · r_k
      (4) Constant left null vector:    ∃ α ≠ 0, ∃ v ∈ K[t]^2, Φ(C) = α vᵀ. -/
theorem zero_norm_def2_factorization_iff [HasQuadFactor K]
    (C : Poly (SplitQuat K)) (n : Nat) (hn : 1 ≤ n)
    (hdeg : Poly.HasDeg C n) (hnu : normPoly C = 0) :
    (∃ hs : List (SplitQuat K), hs.length = n ∧ C = Poly.const (C.c n) * Poly.prodLinear hs) ↔
    (Poly.const (SplitQuat.conj (C.c n)) * C = 0) := by
  have hnorm_cn : SplitQuat.norm (C.c n) = 0 := leading_norm_zero hdeg hnu
  constructor
  · -- (1) → (2): c_n* · c_n = ν(c_n) = 0
    rintro ⟨hs, _, hfac⟩
    calc
      Poly.const (SplitQuat.conj (C.c n)) * C
        = Poly.const (SplitQuat.conj (C.c n)) * (Poly.const (C.c n) * Poly.prodLinear hs) := by
            exact congrArg (fun P => Poly.const (SplitQuat.conj (C.c n)) * P) hfac
      _ = Poly.const (SplitQuat.conj (C.c n) * C.c n) * Poly.prodLinear hs := by
            rw [← r_mul_assoc, Poly.const_mul_const]
      _ = 0 := by
            rw [SplitQuat.conj_mul, hnorm_cn, show SplitQuat.scalar (0 : K) = 0 from rfl,
                Poly.const_zero, r_zero_mul]
  · -- (2) → (1): via Φ : S_K ≃ M_2(K) and Companion-Matrix Row Factorization
    intro hann
    have hphi_cn_ne : phi (C.c n) ≠ 0 := by
      intro h0
      exact hdeg.1 (phi_injective (by rw [h0, phi_zero']))
    have hphi_cn_det : Mat2.det (phi (C.c n)) = 0 := by rw [det_phi]; exact hnorm_cn
    rcases mat2_rank1_of_det_zero (phi (C.c n)) hphi_cn_ne hphi_cn_det with
      ⟨α1, α2, β1, β2, hα, hβ, hcn_eq⟩
    -- Extract v1, v2 : Poly K such that phiPoly C = α · (v1, v2)
    have hcoeff_ann : ∀ k, Mat2.adj (phi (C.c n)) * phi (C.c k) = 0 := by
      intro k
      have hk := congrArg (fun P : Poly (SplitQuat K) => phi (P.c k)) hann
      rw [Poly.const_mul_c, phi_mul', phi_conj] at hk
      rw [show (0 : Poly (SplitQuat K)).c k = 0 from rfl, phi_zero'] at hk
      exact hk
    -- Choose coordinate α_i ≠ 0 to define v1, v2 cleanly without Classical.choose
    have hvec : ∃ v1 v2 : Poly K,
        Poly.HasDegBound v1 n ∧ Poly.HasDegBound v2 n ∧
        v1.c n = β1 ∧ v2.c n = β2 ∧
        phiPoly C = mkMat2Poly (Poly.const α1 * v1) (Poly.const α1 * v2)
                               (Poly.const α2 * v1) (Poly.const α2 * v2) := by
      cases hα with
      | inl ha1 =>
        let v1 : Poly K := m11Poly (phiPoly C) * Poly.const (finv α1)
        let v2 : Poly K := m12Poly (phiPoly C) * Poly.const (finv α1)
        have hv1c : ∀ k, v1.c k = (phi (C.c k)).m11 * finv α1 := fun k => Poly.mul_const_c _ _ k
        have hv2c : ∀ k, v2.c k = (phi (C.c k)).m12 * finv α1 := fun k => Poly.mul_const_c _ _ k
        have hv_eq : ∀ k, phi (C.c k) = ⟨α1 * v1.c k, α1 * v2.c k, α2 * v1.c k, α2 * v2.c k⟩ := by
          intro k
          have hk := hcoeff_ann k
          rw [hcn_eq] at hk
          rcases (adj_mul_eq_zero_iff α1 α2 β1 β2 (Or.inl ha1) hβ (phi (C.c k))).mp hk with ⟨w1, w2, hw⟩
          have hw1 : v1.c k = w1 := by
            rw [hv1c, hw]; change α1 * w1 * finv α1 = w1
            rw [show α1 * w1 * finv α1 = (α1 * finv α1) * w1 by ac_rfl, f_mul_inv ha1, r_one_mul]
          have hw2 : v2.c k = w2 := by
            rw [hv2c, hw]; change α1 * w2 * finv α1 = w2
            rw [show α1 * w2 * finv α1 = (α1 * finv α1) * w2 by ac_rfl, f_mul_inv ha1, r_one_mul]
          rw [hw1, hw2]; exact hw
        refine ⟨v1, v2, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          rw [hv1c, hdeg.2 k hk, phi_zero']; change (0 : K) * finv α1 = 0; exact r_zero_mul _
        · intro k hk
          rw [hv2c, hdeg.2 k hk, phi_zero']; change (0 : K) * finv α1 = 0; exact r_zero_mul _
        · rw [hv1c, hcn_eq]; change α1 * β1 * finv α1 = β1
          rw [show α1 * β1 * finv α1 = (α1 * finv α1) * β1 by ac_rfl, f_mul_inv ha1, r_one_mul]
        · rw [hv2c, hcn_eq]; change α1 * β2 * finv α1 = β2
          rw [show α1 * β2 * finv α1 = (α1 * finv α1) * β2 by ac_rfl, f_mul_inv ha1, r_one_mul]
        · apply Poly.ext; intro k
          change phi (C.c k) = ⟨(Poly.const α1 * v1).c k, (Poly.const α1 * v2).c k,
                                (Poly.const α2 * v1).c k, (Poly.const α2 * v2).c k⟩
          simp only [Poly.const_mul_c]
          exact hv_eq k
      | inr ha2 =>
        let v1 : Poly K := m21Poly (phiPoly C) * Poly.const (finv α2)
        let v2 : Poly K := m22Poly (phiPoly C) * Poly.const (finv α2)
        have hv1c : ∀ k, v1.c k = (phi (C.c k)).m21 * finv α2 := fun k => Poly.mul_const_c _ _ k
        have hv2c : ∀ k, v2.c k = (phi (C.c k)).m22 * finv α2 := fun k => Poly.mul_const_c _ _ k
        have hv_eq : ∀ k, phi (C.c k) = ⟨α1 * v1.c k, α1 * v2.c k, α2 * v1.c k, α2 * v2.c k⟩ := by
          intro k
          have hk := hcoeff_ann k
          rw [hcn_eq] at hk
          rcases (adj_mul_eq_zero_iff α1 α2 β1 β2 (Or.inr ha2) hβ (phi (C.c k))).mp hk with ⟨w1, w2, hw⟩
          have hw1 : v1.c k = w1 := by
            rw [hv1c, hw]; change α2 * w1 * finv α2 = w1
            rw [show α2 * w1 * finv α2 = (α2 * finv α2) * w1 by ac_rfl, f_mul_inv ha2, r_one_mul]
          have hw2 : v2.c k = w2 := by
            rw [hv2c, hw]; change α2 * w2 * finv α2 = w2
            rw [show α2 * w2 * finv α2 = (α2 * finv α2) * w2 by ac_rfl, f_mul_inv ha2, r_one_mul]
          rw [hw1, hw2]; exact hw
        refine ⟨v1, v2, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          rw [hv1c, hdeg.2 k hk, phi_zero']; change (0 : K) * finv α2 = 0; exact r_zero_mul _
        · intro k hk
          rw [hv2c, hdeg.2 k hk, phi_zero']; change (0 : K) * finv α2 = 0; exact r_zero_mul _
        · rw [hv1c, hcn_eq]; change α2 * β1 * finv α2 = β1
          rw [show α2 * β1 * finv α2 = (α2 * finv α2) * β1 by ac_rfl, f_mul_inv ha2, r_one_mul]
        · rw [hv2c, hcn_eq]; change α2 * β2 * finv α2 = β2
          rw [show α2 * β2 * finv α2 = (α2 * finv α2) * β2 by ac_rfl, f_mul_inv ha2, r_one_mul]
        · apply Poly.ext; intro k
          change phi (C.c k) = ⟨(Poly.const α1 * v1).c k, (Poly.const α1 * v2).c k,
                                (Poly.const α2 * v1).c k, (Poly.const α2 * v2).c k⟩
          simp only [Poly.const_mul_c]
          exact hv_eq k
    rcases hvec with ⟨v1, v2, hv1b, hv2b, hv1n, hv2n, hphiC⟩
    have hvne : v1.c n ≠ 0 ∨ v2.c n ≠ 0 := by rw [hv1n, hv2n]; exact hβ
    rcases row_factorization n hn v1 v2 hv1b hv2b hvne with ⟨Hs, hlenHs, hrow1, hrow2⟩
    rw [hv1n, hv2n] at hrow1 hrow2
    refine ⟨Hs.map phiInv, by simp [hlenHs], ?_⟩
    apply phiPoly_injective
    rw [phiPoly_mul, phiPoly_const, phiPoly_prodLinear, List.map_map]
    have hmapid : ∀ L : List (Mat2 K), L.map (phi ∘ phiInv) = L := by
      intro L; induction L with
      | nil => rfl
      | cons H t ih => simp [Function.comp, phi_phiInv, ih]
    rw [hmapid Hs, hphiC, ← mkMat2Poly_eta (Poly.const (phi (C.c n)) * Poly.prodLinear Hs)]
    congr 1
    · rw [m11Poly_mul, m11Poly_const, m12Poly_const, hcn_eq]
      change Poly.const α1 * v1 = Poly.const (α1 * β1) * m11Poly (Poly.prodLinear Hs) +
                                  Poly.const (α1 * β2) * m21Poly (Poly.prodLinear Hs)
      rw [← hrow1, r_left_distrib, ← r_mul_assoc, ← r_mul_assoc, Poly.const_mul_const, Poly.const_mul_const]
    · rw [m12Poly_mul, m11Poly_const, m12Poly_const, hcn_eq]
      change Poly.const α1 * v2 = Poly.const (α1 * β1) * m12Poly (Poly.prodLinear Hs) +
                                  Poly.const (α1 * β2) * m22Poly (Poly.prodLinear Hs)
      rw [← hrow2, r_left_distrib, ← r_mul_assoc, ← r_mul_assoc, Poly.const_mul_const, Poly.const_mul_const]
    · rw [m21Poly_mul, m21Poly_const, m22Poly_const, hcn_eq]
      change Poly.const α2 * v1 = Poly.const (α2 * β1) * m11Poly (Poly.prodLinear Hs) +
                                  Poly.const (α2 * β2) * m21Poly (Poly.prodLinear Hs)
      rw [← hrow1, r_left_distrib, ← r_mul_assoc, ← r_mul_assoc, Poly.const_mul_const, Poly.const_mul_const]
    · rw [m22Poly_mul, m21Poly_const, m22Poly_const, hcn_eq]
      change Poly.const α2 * v2 = Poly.const (α2 * β1) * m12Poly (Poly.prodLinear Hs) +
                                  Poly.const (α2 * β2) * m22Poly (Poly.prodLinear Hs)
      rw [← hrow2, r_left_distrib, ← r_mul_assoc, ← r_mul_assoc, Poly.const_mul_const, Poly.const_mul_const]

/-- Equivalence between conjugate annihilation c_n* · C = 0 and principal right ideal
    membership (∀ k, c_k ∈ c_n · S_K), i.e., all coefficients lie on a single right ruling of N. -/
theorem conjugate_annihilation_iff_right_ideal
    (C : Poly (SplitQuat K)) (n : Nat) (hdeg : Poly.HasDeg C n) (hnu : normPoly C = 0) :
    (Poly.const (SplitQuat.conj (C.c n)) * C = 0) ↔
    (∀ k, ∃ r : SplitQuat K, C.c k = C.c n * r) := by
  have hnorm_cn : SplitQuat.norm (C.c n) = 0 := leading_norm_zero hdeg hnu
  constructor
  · intro hann k
    have hphi_cn_ne : phi (C.c n) ≠ 0 := by
      intro h0; exact hdeg.1 (phi_injective (by rw [h0, phi_zero']))
    have hphi_cn_det : Mat2.det (phi (C.c n)) = 0 := by rw [det_phi]; exact hnorm_cn
    rcases mat2_rank1_of_det_zero (phi (C.c n)) hphi_cn_ne hphi_cn_det with
      ⟨α1, α2, β1, β2, hα, hβ, hcn_eq⟩
    have hk := congrArg (fun P : Poly (SplitQuat K) => phi (P.c k)) hann
    rw [Poly.const_mul_c, phi_mul', phi_conj, hcn_eq] at hk
    rw [show (0 : Poly (SplitQuat K)).c k = 0 from rfl, phi_zero'] at hk
    rcases (adj_mul_eq_zero_iff α1 α2 β1 β2 hα hβ (phi (C.c k))).mp hk with ⟨w1, w2, hw⟩
    cases hβ with
    | inl hb1 =>
      let R : Mat2 K := ⟨w1 * finv β1, w2 * finv β1, 0, 0⟩
      refine ⟨phiInv R, phi_injective ?_⟩
      rw [phi_mul', phi_phiInv, hcn_eq, hw]
      apply Mat2.ext
      · change α1 * w1 = α1 * β1 * (w1 * finv β1) + α1 * β2 * 0
        rw [r_mul_zero, r_add_zero, show α1 * β1 * (w1 * finv β1) = α1 * ((β1 * finv β1) * w1) by ac_rfl,
            f_mul_inv hb1, r_one_mul]
      · change α1 * w2 = α1 * β1 * (w2 * finv β1) + α1 * β2 * 0
        rw [r_mul_zero, r_add_zero, show α1 * β1 * (w2 * finv β1) = α1 * ((β1 * finv β1) * w2) by ac_rfl,
            f_mul_inv hb1, r_one_mul]
      · change α2 * w1 = α2 * β1 * (w1 * finv β1) + α2 * β2 * 0
        rw [r_mul_zero, r_add_zero, show α2 * β1 * (w1 * finv β1) = α2 * ((β1 * finv β1) * w1) by ac_rfl,
            f_mul_inv hb1, r_one_mul]
      · change α2 * w2 = α2 * β1 * (w2 * finv β1) + α2 * β2 * 0
        rw [r_mul_zero, r_add_zero, show α2 * β1 * (w2 * finv β1) = α2 * ((β1 * finv β1) * w2) by ac_rfl,
            f_mul_inv hb1, r_one_mul]
    | inr hb2 =>
      let R : Mat2 K := ⟨0, 0, w1 * finv β2, w2 * finv β2⟩
      refine ⟨phiInv R, phi_injective ?_⟩
      rw [phi_mul', phi_phiInv, hcn_eq, hw]
      apply Mat2.ext
      · change α1 * w1 = α1 * β1 * 0 + α1 * β2 * (w1 * finv β2)
        rw [r_mul_zero, r_zero_add, show α1 * β2 * (w1 * finv β2) = α1 * ((β2 * finv β2) * w1) by ac_rfl,
            f_mul_inv hb2, r_one_mul]
      · change α1 * w2 = α1 * β1 * 0 + α1 * β2 * (w2 * finv β2)
        rw [r_mul_zero, r_zero_add, show α1 * β2 * (w2 * finv β2) = α1 * ((β2 * finv β2) * w2) by ac_rfl,
            f_mul_inv hb2, r_one_mul]
      · change α2 * w1 = α2 * β1 * 0 + α2 * β2 * (w1 * finv β2)
        rw [r_mul_zero, r_zero_add, show α2 * β2 * (w1 * finv β2) = α2 * ((β2 * finv β2) * w1) by ac_rfl,
            f_mul_inv hb2, r_one_mul]
      · change α2 * w2 = α2 * β1 * 0 + α2 * β2 * (w2 * finv β2)
        rw [r_mul_zero, r_zero_add, show α2 * β2 * (w2 * finv β2) = α2 * ((β2 * finv β2) * w2) by ac_rfl,
            f_mul_inv hb2, r_one_mul]
  · intro hideal
    apply Poly.ext; intro k
    rw [Poly.const_mul_c]
    rcases hideal k with ⟨r, hr⟩
    rw [hr, ← r_mul_assoc, SplitQuat.conj_mul, hnorm_cn]
    exact r_zero_mul r

/-- Two-Parameter Infinite Family Theorem:
    Whenever a zero-norm split quaternion polynomial C of degree n ≥ 1 has a Definition-2
    factorization C = c_n (t - h_1)...(t - h_n), there exists an explicit injective family
    f : K → K → List (SplitQuat K) of distinct Definition-2 factorizations of C. -/
theorem zero_norm_def2_two_param_family
    (C : Poly (SplitQuat K)) (n : Nat) (hn : 1 ≤ n)
    (hdeg : Poly.HasDeg C n) (hnu : normPoly C = 0)
    (hs : List (SplitQuat K)) (hlen : hs.length = n)
    (hfac : C = Poly.const (C.c n) * Poly.prodLinear hs) :
    ∃ f : K → K → List (SplitQuat K),
      (∀ s t : K, (f s t).length = n ∧ C = Poly.const (C.c n) * Poly.prodLinear (f s t)) ∧
      (∀ s1 t1 s2 t2 : K, f s1 t1 = f s2 t2 → s1 = s2 ∧ t1 = t2) := by
  have hnorm_cn : SplitQuat.norm (C.c n) = 0 := leading_norm_zero hdeg hnu
  have hphi_cn_ne : phi (C.c n) ≠ 0 := by
    intro h0; exact hdeg.1 (phi_injective (by rw [h0, phi_zero']))
  rcases mat2_rank1_of_det_zero (phi (C.c n)) hphi_cn_ne (by rw [det_phi]; exact hnorm_cn) with
    ⟨α1, α2, β1, β2, hα, hβ, hcn_eq⟩
  cases hs with
  | nil => simp at hlen; omega
  | cons h1 tail =>
    -- Perturb h1 by adding a right-annihilator of c_n: Δ(s, t) = phiInv ([[β2, -β1], [0, 0]]ᵀ · ...)
    -- Specifically, D(s, t) = ⟨β2 * s, β2 * t, -(β1 * s), -(β1 * t)⟩ satisfies phi(c_n) * D(s, t) = 0!
    let D : K → K → Mat2 K := fun s t => ⟨β2 * s, β2 * t, -(β1 * s), -(β1 * t)⟩
    have hcnD : ∀ s t : K, phi (C.c n) * D s t = 0 := by
      intro s t; rw [hcn_eq]
      apply Mat2.ext
      · change α1 * β1 * (β2 * s) + α1 * β2 * -(β1 * s) = 0
        rw [r_mul_neg, show α1 * β2 * (β1 * s) = α1 * β1 * (β2 * s) by ac_rfl, r_add_neg]
      · change α1 * β1 * (β2 * t) + α1 * β2 * -(β1 * t) = 0
        rw [r_mul_neg, show α1 * β2 * (β1 * t) = α1 * β1 * (β2 * t) by ac_rfl, r_add_neg]
      · change α2 * β1 * (β2 * s) + α2 * β2 * -(β1 * s) = 0
        rw [r_mul_neg, show α2 * β2 * (β1 * s) = α2 * β1 * (β2 * s) by ac_rfl, r_add_neg]
      · change α2 * β1 * (β2 * t) + α2 * β2 * -(β1 * t) = 0
        rw [r_mul_neg, show α2 * β2 * (β1 * t) = α2 * β1 * (β2 * t) by ac_rfl, r_add_neg]
    let f : K → K → List (SplitQuat K) := fun s t => (h1 + phiInv (D s t)) :: tail
    refine ⟨f, ?_, ?_⟩
    · intro s t
      refine ⟨by simpa [f] using hlen, ?_⟩
      have h1_eq : Poly.const (C.c n) * Poly.linear h1 =
                   Poly.const (C.c n) * Poly.linear (h1 + phiInv (D s t)) := by
        apply phiPoly_injective
        rw [phiPoly_mul, phiPoly_mul, phiPoly_const]
        unfold Poly.linear
        rw [show phiPoly (Poly.X - Poly.const h1) = Poly.X - Poly.const (phi h1) by
              exact Poly.map_linear phi phi_zero' phi_one' phi_add' phi_neg' h1,
            show phiPoly (Poly.X - Poly.const (h1 + phiInv (D s t))) = Poly.X - Poly.const (phi (h1 + phiInv (D s t))) by
              exact Poly.map_linear phi phi_zero' phi_one' phi_add' phi_neg' (h1 + phiInv (D s t)),
            phi_add', phi_phiInv, r_mul_sub, r_mul_sub, Poly.const_add, r_left_distrib,
            Poly.const_mul_const, Poly.const_mul_const, hcnD, Poly.const_zero, r_add_zero]
      calc
        C = Poly.const (C.c n) * (Poly.linear h1 * Poly.prodLinear tail) := hfac
        _ = (Poly.const (C.c n) * Poly.linear h1) * Poly.prodLinear tail := by rw [r_mul_assoc]
        _ = (Poly.const (C.c n) * Poly.linear (h1 + phiInv (D s t))) * Poly.prodLinear tail := by rw [h1_eq]
        _ = Poly.const (C.c n) * Poly.prodLinear (f s t) := by rw [r_mul_assoc]; rfl
    · intro s1 t1 s2 t2 heq
      have hh : h1 + phiInv (D s1 t1) = h1 + phiInv (D s2 t2) := by
        injection heq
      have hD : D s1 t1 = D s2 t2 := by
        have h2 := r_add_left_cancel hh
        have h3 := congrArg phi h2
        rw [phi_phiInv, phi_phiInv] at h3
        exact h3
      cases hβ with
      | inl hb1 =>
        have hs' : -(β1 * s1) = -(β1 * s2) := congrArg Mat2.m21 hD
        have ht' : -(β1 * t1) = -(β1 * t2) := congrArg Mat2.m22 hD
        have hs1 : β1 * s1 = β1 * s2 := by
          have := congrArg (fun x => -x) hs'; rw [r_neg_neg, r_neg_neg] at this; exact this
        have ht1 : β1 * t1 = β1 * t2 := by
          have := congrArg (fun x => -x) ht'; rw [r_neg_neg, r_neg_neg] at this; exact this
        exact ⟨f_mul_left_cancel hb1 hs1, f_mul_left_cancel hb1 ht1⟩
      | inr hb2 =>
        have hs' : β2 * s1 = β2 * s2 := congrArg Mat2.m11 hD
        have ht' : β2 * t1 = β2 * t2 := congrArg Mat2.m12 hD
        exact ⟨f_mul_left_cancel hb2 hs', f_mul_left_cancel hb2 ht'⟩

end MainTheoremA

/-! ## 8. Euclidean Division, Bézout GCD, Rank-1 Decomposition, and Main Theorem B
    (Exact Sandwich Factorization of ALL Zero-Norm Split Quaternion Polynomials) -/

section EuclideanAndRank1
variable {K : Type u} [CommField K]

/-- Every nonzero polynomial in K[t] has an exact degree. -/
theorem poly_exists_deg (p : Poly K) (hp : p ≠ 0) : ∃ d : Nat, Poly.HasDeg p d := by
  have hex : ∃ k, p.c k ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hp; apply Poly.ext; intro k
    cases Classical.em (p.c k = 0) with
    | inl h0 => exact h0
    | inr hne => exact absurd ⟨k, hne⟩ hall
  rcases p.bound with ⟨N, hN⟩
  suffices ∀ m, (∃ k, k ≤ m ∧ p.c k ≠ 0) → ∃ d, d ≤ m ∧ p.c d ≠ 0 ∧ ∀ j, d < j → j ≤ m → p.c j = 0 by
    rcases hex with ⟨k0, hk0⟩
    have hk0N : k0 ≤ N := by
      cases Classical.em (k0 ≤ N) with
      | inl hle => exact hle
      | inr hgt => exact absurd (hN k0 (by omega)) hk0
    rcases this N ⟨k0, hk0N, hk0⟩ with ⟨d, _, hdne, hdtop⟩
    refine ⟨d, hdne, fun j hjd => ?_⟩
    cases Classical.em (j ≤ N) with
    | inl hle => exact hdtop j hjd hle
    | inr hgt => exact hN j (by omega)
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk0, hkne⟩
    have : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst this
    exact ⟨0, Nat.le_refl 0, hkne, fun j hj1 hj2 => by omega⟩
  | succ m ih =>
    rintro ⟨k, hkm, hkne⟩
    cases Classical.em (p.c (m + 1) = 0) with
    | inl hm0 =>
      have hk' : k ≤ m := by
        cases Classical.em (k = m + 1) with
        | inl heq => subst heq; exact absurd hm0 hkne
        | inr hne => omega
      rcases ih ⟨k, hk', hkne⟩ with ⟨d, hdm, hdne, hdtop⟩
      refine ⟨d, by omega, hdne, fun j hjd hjm => ?_⟩
      cases Classical.em (j = m + 1) with
      | inl heq => subst heq; exact hm0
      | inr hne => exact hdtop j hjd (by omega)
    | inr hmne =>
      exact ⟨m + 1, Nat.le_refl _, hmne, fun j hjd hjm => by omega⟩

/-- Exact degree is unique. -/
theorem poly_deg_unique {p : Poly K} {d1 d2 : Nat}
    (h1 : Poly.HasDeg p d1) (h2 : Poly.HasDeg p d2) : d1 = d2 := by
  cases Classical.em (d1 < d2) with
  | inl hlt => exact absurd (h1.2 d2 hlt) h2.1
  | inr hge =>
    cases Classical.em (d2 < d1) with
    | inl hlt => exact absurd (h2.2 d1 hlt) h1.1
    | inr hle => omega

/-- K[t] is an integral domain: p * q = 0 → p = 0 ∨ q = 0. -/
theorem poly_mul_eq_zero {p q : Poly K} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  cases Classical.em (p = 0) with
  | inl hp => exact Or.inl hp
  | inr hp =>
    cases Classical.em (q = 0) with
    | inl hq => exact Or.inr hq
    | inr hq =>
      rcases poly_exists_deg p hp with ⟨dp, hdp⟩
      rcases poly_exists_deg q hq with ⟨dq, hdq⟩
      have htop : (p * q).c (dp + dq) = p.c dp * q.c dq := Poly.mul_c_top hdp.2 hdq.2
      rw [h] at htop
      exact absurd htop.symm (f_mul_ne_zero hdp.1 hdq.1)

theorem poly_mul_left_cancel {a b c : Poly K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by rw [r_mul_sub, h, r_sub_self]
  cases poly_mul_eq_zero h1 with
  | inl h2 => exact absurd h2 ha
  | inr h2 => exact r_sub_eq_zero.mp h2

/-- Degree of a product of nonzero polynomials is the sum of degrees. -/
theorem poly_hasDeg_mul {p q : Poly K} {dp dq : Nat}
    (hp : Poly.HasDeg p dp) (hq : Poly.HasDeg q dq) : Poly.HasDeg (p * q) (dp + dq) := by
  refine ⟨?_, Poly.HasDegBound.mul hp.2 hq.2⟩
  rw [Poly.mul_c_top hp.2 hq.2]
  exact f_mul_ne_zero hp.1 hq.1

/-- Monomial c * X^m. -/
def polyMonomial (c : K) (m : Nat) : Poly K :=
  ⟨fun k => if k = m then c else 0, ⟨m + 1, fun k hk => by simp [show k ≠ m by omega]⟩⟩

theorem polyMonomial_mul_c (c : K) (m : Nat) (p : Poly K) (k : Nat) :
    (polyMonomial c m * p).c k = if m ≤ k then c * p.c (k - m) else 0 := by
  change sumUpTo (fun i => (if i = m then c else 0) * p.c (k - i)) k = _
  cases Classical.em (m ≤ k) with
  | inl hle =>
    simp only [hle, ↓reduceIte]
    rw [sumUpTo_single (j := m) hle (fun i _ hi => by simp [hi])]
    simp
  | inr hgt =>
    simp only [hgt, ↓reduceIte]
    apply sumUpTo_eq_zero; intro i hi
    have : i ≠ m := by omega
    simp [this]

/-- Euclidean division in K[t]: for any a and nonzero b (of degree db),
    ∃ q r, a = q * b + r ∧ (r = 0 ∨ ∃ dr < db, HasDeg r dr). -/
theorem poly_euclidean_div (a b : Poly K) (db : Nat) (hb : Poly.HasDeg b db) :
    ∃ q r : Poly K, a = q * b + r ∧ (r = 0 ∨ ∃ dr, dr < db ∧ Poly.HasDeg r dr) := by
  -- Strong induction on a degree bound N for a
  suffices ∀ N, Poly.HasDegBound a N →
      ∃ q r : Poly K, a = q * b + r ∧ (r = 0 ∨ ∃ dr, dr < db ∧ Poly.HasDeg r dr) by
    rcases a.bound with ⟨N, hN⟩
    exact this N (fun k hk => hN k (by omega))
  intro N
  induction N generalizing a with
  | zero =>
    intro ha0
    cases Classical.em (a = 0) with
    | inl ha => exact ⟨0, 0, by rw [ha, r_zero_mul, r_zero_add], Or.inl rfl⟩
    | inr hane =>
      cases db with
      | zero =>
        -- b is a nonzero constant
        let c := a.c 0 * finv (b.c 0)
        refine ⟨Poly.const c, 0, ?_, Or.inl rfl⟩
        rw [r_add_zero]; apply Poly.ext; intro k
        rw [Poly.const_mul_c]
        cases k with
        | zero =>
          dsimp only [c]
          rw [r_mul_assoc, f_inv_mul hb.1, r_mul_one]
        | succ m =>
          rw [ha0 (m + 1) (by omega), hb.2 (m + 1) (by omega), r_mul_zero]
      | succ db' =>
        have ha_c0 : a.c 0 ≠ 0 := by
          intro h0; apply hane; apply Poly.ext; intro k
          cases k with
          | zero => exact h0
          | succ m => exact ha0 (m + 1) (by omega)
        exact ⟨0, a, by rw [r_zero_mul, r_zero_add], Or.inr ⟨0, by omega, ha_c0, ha0⟩⟩
  | succ N ih =>
    intro haN
    cases Classical.em (N + 1 < db) with
    | inl hlt =>
      cases Classical.em (a = 0) with
      | inl ha => exact ⟨0, 0, by rw [ha, r_zero_mul, r_zero_add], Or.inl rfl⟩
      | inr hane =>
        rcases poly_exists_deg a hane with ⟨da, hda⟩
        have hdalt : da < db := by
          cases Classical.em (da ≤ N + 1) with
          | inl hle => omega
          | inr hgt => exact absurd (haN da (by omega)) hda.1
        exact ⟨0, a, by rw [r_zero_mul, r_zero_add], Or.inr ⟨da, hdalt, hda⟩⟩
    | inr hge =>
      let m := (N + 1) - db
      let coeff := a.c (N + 1) * finv (b.c db)
      let a' := a - polyMonomial coeff m * b
      have ha'N : Poly.HasDegBound a' N := by
        intro k hk
        change a.c k - (polyMonomial coeff m * b).c k = 0
        rw [polyMonomial_mul_c]
        cases Classical.em (k = N + 1) with
        | inl hkeq =>
          subst hkeq
          have hle : m ≤ N + 1 := by omega
          simp only [hle, ↓reduceIte]
          have hsub : N + 1 - m = db := by omega
          rw [hsub]
          dsimp only [coeff]
          rw [r_mul_assoc, f_inv_mul hb.1, r_mul_one, r_sub_self]
        | inr hkne =>
          have hgt : N + 1 < k := by omega
          rw [haN k hgt]
          cases Classical.em (m ≤ k) with
          | inl hle =>
            simp only [hle, ↓reduceIte]
            rw [hb.2 (k - m) (by omega), r_mul_zero, r_sub_self]
          | inr hlt' =>
            simp only [hlt', ↓reduceIte, r_sub_self]
      rcases ih a' ha'N with ⟨q', r, ha'eq, hr⟩
      refine ⟨polyMonomial coeff m + q', r, ?_, hr⟩
      rw [r_right_distrib, r_add_assoc, ← ha'eq]
      dsimp only [a']
      rw [r_sub_eq_add_neg]
      have : polyMonomial coeff m * b + (a + -(polyMonomial coeff m * b)) =
             a + (polyMonomial coeff m * b + -(polyMonomial coeff m * b)) := by ac_rfl
      rw [this, r_add_neg, r_add_zero]

/-- Bézout GCD in K[t]: for any a, b ∈ K[t] not both zero, there exists a monic d ∈ K[t]
    and polynomials s, t, a', b' ∈ K[t] such that:
    a = d * a', b = d * b', and s * a' + t * b' = 1 (i.e. (a', b') is Bézout primitive). -/
theorem poly_bezout_gcd (a b : Poly K) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ (dg : Nat) (d s t a' b' : Poly K),
      Poly.IsMonicDeg d dg ∧ a = d * a' ∧ b = d * b' ∧ s * a' + t * b' = 1 := by
  -- First find a nonzero d with s*a + t*b = d and d | a, d | b by strong induction on deg b
  suffices ∀ (n : Nat) (x y : Poly K), (x ≠ 0 ∨ y ≠ 0) →
      (y = 0 ∨ ∃ dy, dy ≤ n ∧ Poly.HasDeg y dy) →
      ∃ (d s t x' y' : Poly K), d ≠ 0 ∧ x = d * x' ∧ y = d * y' ∧ s * x + t * y = d by
    have hstep : ∃ (d s t x' y' : Poly K), d ≠ 0 ∧ a = d * x' ∧ b = d * y' ∧ s * a + t * b = d := by
      cases Classical.em (b = 0) with
      | inl hb0 => exact this 0 a b hne (Or.inl hb0)
      | inr hbne =>
        rcases poly_exists_deg b hbne with ⟨db, hdb⟩
        exact this db a b hne (Or.inr ⟨db, Nat.le_refl db, hdb⟩)
    rcases hstep with ⟨d, s, t, a', b', hdne, haeq, hbeq, hbez⟩
    rcases poly_exists_deg d hdne with ⟨dg, hdg⟩
    let c := d.c dg
    let d_monic := Poly.const (finv c) * d
    have hd_monic : Poly.IsMonicDeg d_monic dg := by
      constructor
      · change (Poly.const (finv c) * d).c dg = 1
        rw [Poly.const_mul_c]; exact f_inv_mul hdg.1
      · intro k hk
        change (Poly.const (finv c) * d).c k = 0
        rw [Poly.const_mul_c, hdg.2 k hk, r_mul_zero]
    let a1 := Poly.const c * a'
    let b1 := Poly.const c * b'
    have ha1 : a = d_monic * a1 := by
      rw [haeq]; dsimp only [d_monic, a1]
      calc
        d * a' = (Poly.const (finv c) * Poly.const c) * (d * a') := by
          rw [Poly.const_mul_const, f_inv_mul hdg.1, show Poly.const (1 : K) = 1 from rfl, r_one_mul]
        _ = (Poly.const (finv c) * d) * (Poly.const c * a') := by ac_rfl
    have hb1 : b = d_monic * b1 := by
      rw [hbeq]; dsimp only [d_monic, b1]
      calc
        d * b' = (Poly.const (finv c) * Poly.const c) * (d * b') := by
          rw [Poly.const_mul_const, f_inv_mul hdg.1, show Poly.const (1 : K) = 1 from rfl, r_one_mul]
        _ = (Poly.const (finv c) * d) * (Poly.const c * b') := by ac_rfl
    have hd_monic_ne : d_monic ≠ 0 := by
      intro h0
      have := congrArg (fun p : Poly K => p.c dg) h0
      rw [hd_monic.1] at this
      exact CommField.one_ne_zero this
    have hbez1 : (Poly.const (finv c) * s) * a1 + (Poly.const (finv c) * t) * b1 = 1 := by
      apply poly_mul_left_cancel hd_monic_ne
      rw [r_mul_one, r_left_distrib]
      calc
        d_monic * (Poly.const (finv c) * s * a1) + d_monic * (Poly.const (finv c) * t * b1)
          = Poly.const (finv c) * (s * (d_monic * a1) + t * (d_monic * b1)) := by
              rw [r_left_distrib]; ac_rfl
        _ = Poly.const (finv c) * (s * a + t * b) := by rw [← ha1, ← hb1]
        _ = d_monic := by rw [hbez]
    exact ⟨dg, d_monic, Poly.const (finv c) * s, Poly.const (finv c) * t, a1, b1, hd_monic, ha1, hb1, hbez1⟩
  intro n
  induction n with
  | zero =>
    intro x y hne hy
    cases hy with
    | inl hy0 =>
      have hxne : x ≠ 0 := by cases hne with | inl h => exact h | inr h => exact absurd hy0 h
      exact ⟨x, 1, 0, 1, 0, hxne, by rw [r_mul_one], by rw [hy0, r_mul_zero], by rw [r_one_mul, r_zero_mul, r_add_zero]⟩
    | inr hydeg =>
      rcases hydeg with ⟨dy, hdy0, hdy⟩
      have : dy = 0 := Nat.eq_zero_of_le_zero hdy0
      subst this
      -- y is a nonzero constant
      let c := y.c 0
      have hy_const : y = Poly.const c := by
        apply Poly.ext; intro k; cases k with
        | zero => rfl
        | succ m => exact hdy.2 (m + 1) (by omega)
      refine ⟨1, 0, Poly.const (finv c), x, y, ?_, by rw [r_one_mul], by rw [r_one_mul], ?_⟩
      · intro h0; have := congrArg (fun p : Poly K => p.c 0) h0; exact CommField.one_ne_zero this
      · rw [r_zero_mul, r_zero_add, hy_const, Poly.const_mul_const, f_inv_mul hdy.1]; rfl
  | succ m ih =>
    intro x y hne hy
    cases hy with
    | inl hy0 =>
      have hxne : x ≠ 0 := by cases hne with | inl h => exact h | inr h => exact absurd hy0 h
      exact ⟨x, 1, 0, 1, 0, hxne, by rw [r_mul_one], by rw [hy0, r_mul_zero], by rw [r_one_mul, r_zero_mul, r_add_zero]⟩
    | inr hydeg =>
      rcases hydeg with ⟨dy, hdyle, hdy⟩
      rcases poly_euclidean_div x y dy hdy with ⟨q, r, hxeq, hr⟩
      have hry : r = 0 ∨ ∃ dr, dr ≤ m ∧ Poly.HasDeg r dr := by
        cases hr with
        | inl hr0 => exact Or.inl hr0
        | inr hrdeg => rcases hrdeg with ⟨dr, hdrlt, hdr⟩; exact Or.inr ⟨dr, by omega, hdr⟩
      have hyne : y ≠ 0 := by
        intro h0; have := congrArg (fun p : Poly K => p.c dy) h0; exact hdy.1 this
      rcases ih y r (Or.inl hyne) hry with ⟨d, s', t', y', r', hdne, hyeq, hreq, hbez'⟩
      refine ⟨d, t', s' - t' * q, q * y' + r', y', hdne, ?_, hyeq, ?_⟩
      · rw [hxeq, hyeq, hreq, r_left_distrib]; ac_rfl
      · have hreq' : r = x - q * y := by
          rw [hxeq, r_sub_eq_add_neg]
          have : q * y + r + -(q * y) = r + (q * y + -(q * y)) := by ac_rfl
          rw [this, r_add_neg, r_add_zero]
        rw [hreq', r_mul_sub] at hbez'
        rw [r_sub_mul]
        rw [r_sub_eq_add_neg] at hbez' ⊢
        calc
          t' * x + (s' * y + -(t' * q * y)) = s' * y + (t' * x + -(t' * (q * y))) := by ac_rfl
          _ = d := hbez'

/-- Canonical Rank-1 Decomposition Theorem for zero-norm matrices in M_2(K[t]):
    Every nonzero M ∈ M_2(K[t]) with det(M) = 0 factors as M = g · u vᵀ where
    g ∈ K[t] is monic, and u = (u1, u2), v = (v1, v2) ∈ K[t]^2 are Bézout-primitive. -/
theorem rank1_decomp_of_det_zero (M : Poly (Mat2 K)) (hne : M ≠ 0) (hdet : detPoly M = 0) :
    ∃ (dg du dv : Nat) (g u1 u2 v1 v2 : Poly K),
      Poly.IsMonicDeg g dg ∧
      (Poly.HasDegBound u1 du ∧ Poly.HasDegBound u2 du ∧ (u1.c du ≠ 0 ∨ u2.c du ≠ 0)) ∧
      (Poly.HasDegBound v1 dv ∧ Poly.HasDegBound v2 dv ∧ (v1.c dv ≠ 0 ∨ v2.c dv ≠ 0)) ∧
      (∃ s1 s2 : Poly K, s1 * u1 + s2 * u2 = 1) ∧
      (∃ t1 t2 : Poly K, t1 * v1 + t2 * v2 = 1) ∧
      M = mkMat2Poly (g * u1 * v1) (g * u1 * v2) (g * u2 * v1) (g * u2 * v2) := by
  let a := m11Poly M; let b := m12Poly M; let c := m21Poly M; let d := m22Poly M
  have hrel : a * d = b * c := r_sub_eq_zero.mp hdet
  -- At least one of a, b, c, d is nonzero
  have h4 : (a ≠ 0 ∨ c ≠ 0) ∨ (b ≠ 0 ∨ d ≠ 0) := by
    apply Classical.byContradiction; intro h
    apply hne; rw [← mkMat2Poly_eta M]
    have ha : a = 0 := Classical.byContradiction (fun hn => h (Or.inl (Or.inl hn)))
    have hc : c = 0 := Classical.byContradiction (fun hn => h (Or.inl (Or.inr hn)))
    have hb : b = 0 := Classical.byContradiction (fun hn => h (Or.inr (Or.inl hn)))
    have hd : d = 0 := Classical.byContradiction (fun hn => h (Or.inr (Or.inr hn)))
    change mkMat2Poly a b c d = 0
    rw [ha, hb, hc, hd]; apply Poly.ext; intro k; apply Mat2.ext <;> rfl
  -- Helper: given a nonzero column (p, q) with gcd = col_g and primitive (u1, u2), construct the full decomposition
  have hfrom_col : ∀ (p q : Poly K), (p ≠ 0 ∨ q ≠ 0) →
      (a * q = c * p ∧ b * q = d * p) →
      ∃ (dg du dv : Nat) (g u1 u2 v1 v2 : Poly K),
        Poly.IsMonicDeg g dg ∧
        (Poly.HasDegBound u1 du ∧ Poly.HasDegBound u2 du ∧ (u1.c du ≠ 0 ∨ u2.c du ≠ 0)) ∧
        (Poly.HasDegBound v1 dv ∧ Poly.HasDegBound v2 dv ∧ (v1.c dv ≠ 0 ∨ v2.c dv ≠ 0)) ∧
        (∃ s1 s2 : Poly K, s1 * u1 + s2 * u2 = 1) ∧
        (∃ t1 t2 : Poly K, t1 * v1 + t2 * v2 = 1) ∧
        M = mkMat2Poly (g * u1 * v1) (g * u1 * v2) (g * u2 * v1) (g * u2 * v2) := by
    intro p q hpq ⟨hac, hbd⟩
    rcases poly_bezout_gcd p q hpq with ⟨dcol, col_g, s1, s2, u1, u2, hcolg, hpeq, hqeq, hubez⟩
    -- Define w1 := s1 * a + s2 * c, w2 := s1 * b + s2 * d
    -- Check u1 * w1 = a, u2 * w1 = c, u1 * w2 = b, u2 * w2 = d!
    let w1 := s1 * a + s2 * c
    let w2 := s1 * b + s2 * d
    have hcolg_ne : col_g ≠ 0 := by
      intro h0; have := congrArg (fun x : Poly K => x.c dcol) h0
      rw [hcolg.1] at this; exact CommField.one_ne_zero this
    have hu1c : a * u2 = c * u1 := by
      apply poly_mul_left_cancel hcolg_ne
      calc col_g * (a * u2) = a * (col_g * u2) := by ac_rfl
        _ = a * q := by rw [← hqeq]
        _ = c * p := hac
        _ = c * (col_g * u1) := by rw [hpeq]
        _ = col_g * (c * u1) := by ac_rfl
    have hu2d : b * u2 = d * u1 := by
      apply poly_mul_left_cancel hcolg_ne
      calc col_g * (b * u2) = b * (col_g * u2) := by ac_rfl
        _ = b * q := by rw [← hqeq]
        _ = d * p := hbd
        _ = d * (col_g * u1) := by rw [hpeq]
        _ = col_g * (d * u1) := by ac_rfl
    have ha_eq : u1 * w1 = a := by
      dsimp only [w1]
      calc u1 * (s1 * a + s2 * c) = s1 * u1 * a + s2 * (c * u1) := by rw [r_left_distrib]; ac_rfl
        _ = s1 * u1 * a + s2 * (a * u2) := by rw [← hu1c]
        _ = (s1 * u1 + s2 * u2) * a := by rw [r_right_distrib]; ac_rfl
        _ = a := by rw [hubez, r_one_mul]
    have hc_eq : u2 * w1 = c := by
      dsimp only [w1]
      calc u2 * (s1 * a + s2 * c) = s1 * (a * u2) + s2 * u2 * c := by rw [r_left_distrib]; ac_rfl
        _ = s1 * (c * u1) + s2 * u2 * c := by rw [hu1c]
        _ = (s1 * u1 + s2 * u2) * c := by rw [r_right_distrib]; ac_rfl
        _ = c := by rw [hubez, r_one_mul]
    have hb_eq : u1 * w2 = b := by
      dsimp only [w2]
      calc u1 * (s1 * b + s2 * d) = s1 * u1 * b + s2 * (d * u1) := by rw [r_left_distrib]; ac_rfl
        _ = s1 * u1 * b + s2 * (b * u2) := by rw [← hu2d]
        _ = (s1 * u1 + s2 * u2) * b := by rw [r_right_distrib]; ac_rfl
        _ = b := by rw [hubez, r_one_mul]
    have hd_eq : u2 * w2 = d := by
      dsimp only [w2]
      calc u2 * (s1 * b + s2 * d) = s1 * (b * u2) + s2 * u2 * d := by rw [r_left_distrib]; ac_rfl
        _ = s1 * (d * u1) + s2 * u2 * d := by rw [hu2d]
        _ = (s1 * u1 + s2 * u2) * d := by rw [r_right_distrib]; ac_rfl
        _ = d := by rw [hubez, r_one_mul]
    -- Now (w1, w2) is not both zero (since M ≠ 0)
    have hwne : w1 ≠ 0 ∨ w2 ≠ 0 := by
      apply Classical.byContradiction; intro h
      have hw1 : w1 = 0 := Classical.byContradiction (fun hn => h (Or.inl hn))
      have hw2 : w2 = 0 := Classical.byContradiction (fun hn => h (Or.inr hn))
      apply hne; rw [← mkMat2Poly_eta M]
      change mkMat2Poly a b c d = 0
      rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq, hw1, hw2, r_mul_zero, r_mul_zero]
      apply Poly.ext; intro k; apply Mat2.ext <;> rfl
    rcases poly_bezout_gcd w1 w2 hwne with ⟨dg, g, t1, t2, v1, v2, hg, hw1eq, hw2eq, hvbez⟩
    -- Compute max degrees du of (u1, u2) and dv of (v1, v2)
    have hvec_deg : ∀ (x y : Poly K), (x ≠ 0 ∨ y ≠ 0) →
        ∃ dm, Poly.HasDegBound x dm ∧ Poly.HasDegBound y dm ∧ (x.c dm ≠ 0 ∨ y.c dm ≠ 0) := by
      intro x y hxy
      cases Classical.em (x = 0) with
      | inl hx0 =>
        have hyne : y ≠ 0 := by cases hxy with | inl h => exact absurd hx0 h | inr h => exact h
        rcases poly_exists_deg y hyne with ⟨dy, hdy⟩
        exact ⟨dy, fun k _ => by rw [hx0]; rfl, hdy.2, Or.inr hdy.1⟩
      | inr hxne =>
        rcases poly_exists_deg x hxne with ⟨dx, hdx⟩
        cases Classical.em (y = 0) with
        | inl hy0 => exact ⟨dx, hdx.2, fun k _ => by rw [hy0]; rfl, Or.inl hdx.1⟩
        | inr hyne =>
          rcases poly_exists_deg y hyne with ⟨dy, hdy⟩
          cases Classical.em (dx ≤ dy) with
          | inl hle => exact ⟨dy, hdx.2.mono hle, hdy.2, Or.inr hdy.1⟩
          | inr hgt => exact ⟨dx, hdx.2, hdy.2.mono (by omega), Or.inl hdx.1⟩
    have hune : u1 ≠ 0 ∨ u2 ≠ 0 := by
      apply Classical.byContradiction; intro h
      have h1 : u1 = 0 := Classical.byContradiction (fun hn => h (Or.inl hn))
      have h2 : u2 = 0 := Classical.byContradiction (fun hn => h (Or.inr hn))
      rw [h1, h2, r_mul_zero, r_mul_zero, r_zero_add] at hubez
      exact CommField.one_ne_zero (congrArg (fun p : Poly K => p.c 0) hubez).symm
    have hvne : v1 ≠ 0 ∨ v2 ≠ 0 := by
      apply Classical.byContradiction; intro h
      have h1 : v1 = 0 := Classical.byContradiction (fun hn => h (Or.inl hn))
      have h2 : v2 = 0 := Classical.byContradiction (fun hn => h (Or.inr hn))
      rw [h1, h2, r_mul_zero, r_mul_zero, r_zero_add] at hvbez
      exact CommField.one_ne_zero (congrArg (fun p : Poly K => p.c 0) hvbez).symm
    rcases hvec_deg u1 u2 hune with ⟨du, hdu⟩
    rcases hvec_deg v1 v2 hvne with ⟨dv, hdv⟩
    refine ⟨dg, du, dv, g, u1, u2, v1, v2, hg, hdu, hdv, ⟨s1, s2, hubez⟩, ⟨t1, t2, hvbez⟩, ?_⟩
    rw [← mkMat2Poly_eta M]
    change mkMat2Poly a b c d = mkMat2Poly (g * u1 * v1) (g * u1 * v2) (g * u2 * v1) (g * u2 * v2)
    rw [← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq, hw1eq, hw2eq]
    congr 1 <;> ac_rfl
  cases h4 with
  | inl hcol1 =>
    exact hfrom_col a c hcol1 ⟨by ac_rfl, by rw [← hrel]; ac_rfl⟩
  | inr hcol2 =>
    exact hfrom_col b d hcol2 ⟨by rw [hrel]; ac_rfl, by ac_rfl⟩

end EuclideanAndRank1

/-! ## 9. Main Theorem B: Exact Sandwich Factorization Characterization and Universal
    Factorizability of ALL Zero-Norm Split Quaternion Polynomials -/

section MainTheoremB
variable {K : Type u} [CommField K] [CharNeTwo K]

/-- Helper: outer product of a column (U1, U2) and row (V1, V2) in M_2(K)[t]. -/
def outerMatPoly (U1 U2 V1 V2 : Poly K) : Poly (Mat2 K) :=
  mkMat2Poly (U1 * V1) (U1 * V2) (U2 * V1) (U2 * V2)

omit [CharNeTwo K] in
/-- Helper: product P1 * const(α βᵀ) * P2 equals outerMatPoly (P1·α) (βᵀ·P2). -/
theorem sandwich_outerMatPoly (P1 P2 : Poly (Mat2 K)) (α1 α2 β1 β2 : K) :
    P1 * Poly.const (⟨α1 * β1, α1 * β2, α2 * β1, α2 * β2⟩ : Mat2 K) * P2 =
    outerMatPoly
      (m11Poly P1 * Poly.const α1 + m12Poly P1 * Poly.const α2)
      (m21Poly P1 * Poly.const α1 + m22Poly P1 * Poly.const α2)
      (Poly.const β1 * m11Poly P2 + Poly.const β2 * m21Poly P2)
      (Poly.const β1 * m12Poly P2 + Poly.const β2 * m22Poly P2) := by
  let A : Mat2 K := ⟨α1 * β1, α1 * β2, α2 * β1, α2 * β2⟩
  rw [← mkMat2Poly_eta (P1 * Poly.const A * P2)]
  unfold outerMatPoly
  congr 1
  · rw [m11Poly_mul, m11Poly_mul, m12Poly_mul, m11Poly_const, m12Poly_const, m21Poly_const, m22Poly_const]
    change (m11Poly P1 * Poly.const (α1 * β1) + m12Poly P1 * Poly.const (α2 * β1)) * m11Poly P2 +
           (m11Poly P1 * Poly.const (α1 * β2) + m12Poly P1 * Poly.const (α2 * β2)) * m21Poly P2 =
           (m11Poly P1 * Poly.const α1 + m12Poly P1 * Poly.const α2) *
           (Poly.const β1 * m11Poly P2 + Poly.const β2 * m21Poly P2)
    rw [← Poly.const_mul_const α1 β1, ← Poly.const_mul_const α2 β1,
        ← Poly.const_mul_const α1 β2, ← Poly.const_mul_const α2 β2]
    simp only [r_left_distrib, r_right_distrib]; ac_rfl
  · rw [m12Poly_mul, m11Poly_mul, m12Poly_mul, m11Poly_const, m12Poly_const, m21Poly_const, m22Poly_const]
    change (m11Poly P1 * Poly.const (α1 * β1) + m12Poly P1 * Poly.const (α2 * β1)) * m12Poly P2 +
           (m11Poly P1 * Poly.const (α1 * β2) + m12Poly P1 * Poly.const (α2 * β2)) * m22Poly P2 =
           (m11Poly P1 * Poly.const α1 + m12Poly P1 * Poly.const α2) *
           (Poly.const β1 * m12Poly P2 + Poly.const β2 * m22Poly P2)
    rw [← Poly.const_mul_const α1 β1, ← Poly.const_mul_const α2 β1,
        ← Poly.const_mul_const α1 β2, ← Poly.const_mul_const α2 β2]
    simp only [r_left_distrib, r_right_distrib]; ac_rfl
  · rw [m21Poly_mul, m21Poly_mul, m22Poly_mul, m11Poly_const, m12Poly_const, m21Poly_const, m22Poly_const]
    change (m21Poly P1 * Poly.const (α1 * β1) + m22Poly P1 * Poly.const (α2 * β1)) * m11Poly P2 +
           (m21Poly P1 * Poly.const (α1 * β2) + m22Poly P1 * Poly.const (α2 * β2)) * m21Poly P2 =
           (m21Poly P1 * Poly.const α1 + m22Poly P1 * Poly.const α2) *
           (Poly.const β1 * m11Poly P2 + Poly.const β2 * m21Poly P2)
    rw [← Poly.const_mul_const α1 β1, ← Poly.const_mul_const α2 β1,
        ← Poly.const_mul_const α1 β2, ← Poly.const_mul_const α2 β2]
    simp only [r_left_distrib, r_right_distrib]; ac_rfl
  · rw [m22Poly_mul, m21Poly_mul, m22Poly_mul, m11Poly_const, m12Poly_const, m21Poly_const, m22Poly_const]
    change (m21Poly P1 * Poly.const (α1 * β1) + m22Poly P1 * Poly.const (α2 * β1)) * m12Poly P2 +
           (m21Poly P1 * Poly.const (α1 * β2) + m22Poly P1 * Poly.const (α2 * β2)) * m22Poly P2 =
           (m21Poly P1 * Poly.const α1 + m22Poly P1 * Poly.const α2) *
           (Poly.const β1 * m12Poly P2 + Poly.const β2 * m22Poly P2)
    rw [← Poly.const_mul_const α1 β1, ← Poly.const_mul_const α2 β1,
        ← Poly.const_mul_const α1 β2, ← Poly.const_mul_const α2 β2]
    simp only [r_left_distrib, r_right_distrib]; ac_rfl

/-- Degree of outer product g · u vᵀ equals dg + du + dv, with leading matrix (u.c du)(v.c dv)ᵀ. -/
theorem canonical_rank1_deg {C : Poly (SplitQuat K)} {dg du dv : Nat}
    {g u1 u2 v1 v2 : Poly K}
    (hg : Poly.IsMonicDeg g dg)
    (hu : Poly.HasDegBound u1 du ∧ Poly.HasDegBound u2 du ∧ (u1.c du ≠ 0 ∨ u2.c du ≠ 0))
    (hv : Poly.HasDegBound v1 dv ∧ Poly.HasDegBound v2 dv ∧ (v1.c dv ≠ 0 ∨ v2.c dv ≠ 0))
    (hdecomp : phiPoly C = mkMat2Poly (g * u1 * v1) (g * u1 * v2) (g * u2 * v1) (g * u2 * v2)) :
    Poly.HasDeg C (dg + du + dv) ∧
    phi (C.c (dg + du + dv)) =
      ⟨u1.c du * v1.c dv, u1.c du * v2.c dv, u2.c du * v1.c dv, u2.c du * v2.c dv⟩ := by
  have htop_entry : ∀ (x y : Poly K), Poly.HasDegBound x du → Poly.HasDegBound y dv →
      (g * x * y).c (dg + du + dv) = x.c du * y.c dv := by
    intro x y hx hy
    rw [Poly.mul_c_top (Poly.HasDegBound.mul hg.2 hx) hy, Poly.mul_c_top hg.2 hx, hg.1, r_one_mul]
  have hphi_top : phi (C.c (dg + du + dv)) =
      ⟨u1.c du * v1.c dv, u1.c du * v2.c dv, u2.c du * v1.c dv, u2.c du * v2.c dv⟩ := by
    have hk := congrArg (fun M : Poly (Mat2 K) => M.c (dg + du + dv)) hdecomp
    change phi (C.c (dg + du + dv)) =
      ⟨(g * u1 * v1).c (dg + du + dv), (g * u1 * v2).c (dg + du + dv),
       (g * u2 * v1).c (dg + du + dv), (g * u2 * v2).c (dg + du + dv)⟩ at hk
    rw [htop_entry u1 v1 hu.1 hv.1, htop_entry u1 v2 hu.1 hv.2.1,
        htop_entry u2 v1 hu.2.1 hv.1, htop_entry u2 v2 hu.2.1 hv.2.1] at hk
    exact hk
  have hne : C.c (dg + du + dv) ≠ 0 := by
    intro h0
    have hphi0 : phi (C.c (dg + du + dv)) = 0 := by rw [h0]; exact phi_zero'
    rw [hphi_top] at hphi0
    cases hu.2.2 with
    | inl hu1 =>
      cases hv.2.2 with
      | inl hv1 => exact f_mul_ne_zero hu1 hv1 (congrArg Mat2.m11 hphi0)
      | inr hv2 => exact f_mul_ne_zero hu1 hv2 (congrArg Mat2.m12 hphi0)
    | inr hu2 =>
      cases hv.2.2 with
      | inl hv1 => exact f_mul_ne_zero hu2 hv1 (congrArg Mat2.m21 hphi0)
      | inr hv2 => exact f_mul_ne_zero hu2 hv2 (congrArg Mat2.m22 hphi0)
  have hbound : Poly.HasDegBound C (dg + du + dv) := by
    intro k hk
    apply phi_injective
    rw [phi_zero']
    have hck := congrArg (fun M : Poly (Mat2 K) => M.c k) hdecomp
    change phi (C.c k) = ⟨(g * u1 * v1).c k, (g * u1 * v2).c k, (g * u2 * v1).c k, (g * u2 * v2).c k⟩ at hck
    rw [hck]
    apply Mat2.ext
    · exact Poly.HasDegBound.mul (Poly.HasDegBound.mul hg.2 hu.1) hv.1 k hk
    · exact Poly.HasDegBound.mul (Poly.HasDegBound.mul hg.2 hu.1) hv.2.1 k hk
    · exact Poly.HasDegBound.mul (Poly.HasDegBound.mul hg.2 hu.2.1) hv.1 k hk
    · exact Poly.HasDegBound.mul (Poly.HasDegBound.mul hg.2 hu.2.1) hv.2.1 k hk
  exact ⟨⟨hne, hbound⟩, hphi_top⟩

/-- MAIN THEOREM B (Exact Sandwich Factorization Characterization):
    Over any field K (char K ≠ 2) with HasQuadFactor (in particular ℝ or ℂ),
    let C ∈ S_K[t] be a zero-norm polynomial of degree n = dg + du + dv ≥ 1 with
    canonical Bézout-primitive rank-1 decomposition Φ(C) = g · u vᵀ.
    Then for any position k ≤ n, C has a position-k split-monic (sandwich) factorization
      C = (t - h_1)...(t - h_k) · c_n · (t - h_{k+1})...(t - h_n)
    IF AND ONLY IF du ≤ k ≤ n - dv and g has a monic factorization g = g_1 * g_2
    with deg(g_1) = k - du and deg(g_2) = n - k - dv. -/
theorem zero_norm_sandwich_iff [HasQuadFactor K]
    (C : Poly (SplitQuat K)) (dg du dv k : Nat)
    (g u1 u2 v1 v2 : Poly K)
    (hg : Poly.IsMonicDeg g dg)
    (hu : Poly.HasDegBound u1 du ∧ Poly.HasDegBound u2 du ∧ (u1.c du ≠ 0 ∨ u2.c du ≠ 0))
    (hv : Poly.HasDegBound v1 dv ∧ Poly.HasDegBound v2 dv ∧ (v1.c dv ≠ 0 ∨ v2.c dv ≠ 0))
    (hubez : ∃ s1 s2 : Poly K, s1 * u1 + s2 * u2 = 1)
    (hvbez : ∃ t1 t2 : Poly K, t1 * v1 + t2 * v2 = 1)
    (hdecomp : phiPoly C = mkMat2Poly (g * u1 * v1) (g * u1 * v2) (g * u2 * v1) (g * u2 * v2))
    (hk_le : k ≤ dg + du + dv) :
    (∃ hs1 hs2 : List (SplitQuat K),
      hs1.length = k ∧ hs2.length = (dg + du + dv) - k ∧
      C = Poly.prodLinear hs1 * Poly.const (C.c (dg + du + dv)) * Poly.prodLinear hs2) ↔
    (du ≤ k ∧ k ≤ dg + du ∧
      ∃ g1 g2 : Poly K,
        Poly.IsMonicDeg g1 (k - du) ∧ Poly.IsMonicDeg g2 (dg + du - k) ∧ g1 * g2 = g) := by
  let n := dg + du + dv
  have ⟨hdegC, hphi_cn⟩ := canonical_rank1_deg hg hu hv hdecomp
  let α1 := u1.c du; let α2 := u2.c du
  let β1 := v1.c dv; let β2 := v2.c dv
  constructor
  · -- (→) Necessity: extract g1, g2 from U = P1·α and V = βᵀ·P2 via Bézout primitivity!
    rintro ⟨hs1, hs2, hlen1, hlen2, hfac⟩
    let P1 := Poly.prodLinear (hs1.map phi)
    let P2 := Poly.prodLinear (hs2.map phi)
    have hP1m : Poly.IsMonicDeg P1 k := by
      have := Poly.IsMonicDeg.prodLinear (hs1.map phi); simpa [hlen1] using this
    have hP2m : Poly.IsMonicDeg P2 (n - k) := by
      have := Poly.IsMonicDeg.prodLinear (hs2.map phi); simpa [hlen2] using this
    let U1 := m11Poly P1 * Poly.const α1 + m12Poly P1 * Poly.const α2
    let U2 := m21Poly P1 * Poly.const α1 + m22Poly P1 * Poly.const α2
    let V1 := Poly.const β1 * m11Poly P2 + Poly.const β2 * m21Poly P2
    let V2 := Poly.const β1 * m12Poly P2 + Poly.const β2 * m22Poly P2
    have hM_eq : outerMatPoly U1 U2 V1 V2 =
        mkMat2Poly (g * u1 * v1) (g * u1 * v2) (g * u2 * v1) (g * u2 * v2) := by
      rw [← hdecomp, hfac, phiPoly_mul, phiPoly_mul, phiPoly_const, phiPoly_prodLinear, phiPoly_prodLinear, hphi_cn]
      exact (sandwich_outerMatPoly P1 P2 α1 α2 β1 β2).symm
    have he11 : U1 * V1 = g * u1 * v1 := congrArg m11Poly hM_eq
    have he12 : U1 * V2 = g * u1 * v2 := congrArg m12Poly hM_eq
    have he21 : U2 * V1 = g * u2 * v1 := congrArg m21Poly hM_eq
    have he22 : U2 * V2 = g * u2 * v2 := congrArg m22Poly hM_eq
    -- Leading terms of U and V: U.c k = (α1, α2), V.c (n - k) = (β1, β2)
    have hU1_b : Poly.HasDegBound U1 k := by
      intro j hj
      change (m11Poly P1 * Poly.const α1 + m12Poly P1 * Poly.const α2).c j = 0
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c]
      have h0 : P1.c j = 0 := hP1m.2 j hj
      change (P1.c j).m11 * α1 + (P1.c j).m12 * α2 = 0
      rw [h0]; change (0 : K) * α1 + 0 * α2 = 0; simp
    have hU2_b : Poly.HasDegBound U2 k := by
      intro j hj
      change (m21Poly P1 * Poly.const α1 + m22Poly P1 * Poly.const α2).c j = 0
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c]
      have h0 : P1.c j = 0 := hP1m.2 j hj
      change (P1.c j).m21 * α1 + (P1.c j).m22 * α2 = 0
      rw [h0]; change (0 : K) * α1 + 0 * α2 = 0; simp
    have hU1_top : U1.c k = α1 := by
      change (m11Poly P1 * Poly.const α1 + m12Poly P1 * Poly.const α2).c k = α1
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c]
      change (P1.c k).m11 * α1 + (P1.c k).m12 * α2 = α1
      rw [hP1m.1]; change (1 : K) * α1 + 0 * α2 = α1; simp
    have hU2_top : U2.c k = α2 := by
      change (m21Poly P1 * Poly.const α1 + m22Poly P1 * Poly.const α2).c k = α2
      rw [Poly.add_c, Poly.mul_const_c, Poly.mul_const_c]
      change (P1.c k).m21 * α1 + (P1.c k).m22 * α2 = α2
      rw [hP1m.1]; change (0 : K) * α1 + 1 * α2 = α2; simp
    have hV1_b : Poly.HasDegBound V1 (n - k) := by
      intro j hj
      change (Poly.const β1 * m11Poly P2 + Poly.const β2 * m21Poly P2).c j = 0
      rw [Poly.add_c, Poly.const_mul_c, Poly.const_mul_c]
      have h0 : P2.c j = 0 := hP2m.2 j hj
      change β1 * (P2.c j).m11 + β2 * (P2.c j).m21 = 0
      rw [h0]; change β1 * 0 + β2 * 0 = 0; simp
    have hV2_b : Poly.HasDegBound V2 (n - k) := by
      intro j hj
      change (Poly.const β1 * m12Poly P2 + Poly.const β2 * m22Poly P2).c j = 0
      rw [Poly.add_c, Poly.const_mul_c, Poly.const_mul_c]
      have h0 : P2.c j = 0 := hP2m.2 j hj
      change β1 * (P2.c j).m12 + β2 * (P2.c j).m22 = 0
      rw [h0]; change β1 * 0 + β2 * 0 = 0; simp
    have hV1_top : V1.c (n - k) = β1 := by
      change (Poly.const β1 * m11Poly P2 + Poly.const β2 * m21Poly P2).c (n - k) = β1
      rw [Poly.add_c, Poly.const_mul_c, Poly.const_mul_c]
      change β1 * (P2.c (n - k)).m11 + β2 * (P2.c (n - k)).m21 = β1
      rw [hP2m.1]; change β1 * 1 + β2 * 0 = β1; simp
    have hV2_top : V2.c (n - k) = β2 := by
      change (Poly.const β1 * m12Poly P2 + Poly.const β2 * m22Poly P2).c (n - k) = β2
      rw [Poly.add_c, Poly.const_mul_c, Poly.const_mul_c]
      change β1 * (P2.c (n - k)).m12 + β2 * (P2.c (n - k)).m22 = β2
      rw [hP2m.1]; change β1 * 0 + β2 * 1 = β2; simp
    -- Use Bézout coefficients s1*u1 + s2*u2 = 1 and t1*v1 + t2*v2 = 1!
    -- Define g1 := s1 * U1 + s2 * U2 and g2 := t1 * V1 + t2 * V2!
    rcases hubez with ⟨s1, s2, hsbez⟩
    rcases hvbez with ⟨t1, t2, htbez⟩
    let g1 := s1 * U1 + s2 * U2
    let g2 := t1 * V1 + t2 * V2
    -- Show g1 * g2 = g:
    have hg1g2 : g1 * g2 = g := by
      dsimp only [g1, g2]
      calc
        (s1 * U1 + s2 * U2) * (t1 * V1 + t2 * V2)
          = s1 * t1 * (U1 * V1) + s1 * t2 * (U1 * V2) + s2 * t1 * (U2 * V1) + s2 * t2 * (U2 * V2) := by
              simp only [r_left_distrib, r_right_distrib]; ac_rfl
        _ = s1 * t1 * (g * u1 * v1) + s1 * t2 * (g * u1 * v2) +
            s2 * t1 * (g * u2 * v1) + s2 * t2 * (g * u2 * v2) := by rw [he11, he12, he21, he22]
        _ = g * ((s1 * u1 + s2 * u2) * (t1 * v1 + t2 * v2)) := by
              simp only [r_left_distrib, r_right_distrib]; ac_rfl
        _ = g := by rw [hsbez, htbez, r_one_mul, r_mul_one]
    -- Show U1 = g1 * u1, U2 = g1 * u2, V1 = g2 * v1, V2 = g2 * v2!
    have hg2_ne : g2 ≠ 0 := by
      intro h0
      rw [h0, r_mul_zero] at hg1g2
      have := congrArg (fun p : Poly K => p.c dg) hg1g2
      rw [hg.1] at this; exact CommField.one_ne_zero this.symm
    have hg1_ne : g1 ≠ 0 := by
      intro h0
      rw [h0, r_zero_mul] at hg1g2
      have := congrArg (fun p : Poly K => p.c dg) hg1g2
      rw [hg.1] at this; exact CommField.one_ne_zero this.symm
    have hU1_eq : U1 = g1 * u1 := by
      apply poly_mul_left_cancel hg2_ne
      calc
        g2 * U1 = t1 * (U1 * V1) + t2 * (U1 * V2) := by dsimp only [g2]; rw [r_right_distrib]; ac_rfl
        _ = t1 * (g * u1 * v1) + t2 * (g * u1 * v2) := by rw [he11, he12]
        _ = g * u1 * (t1 * v1 + t2 * v2) := by rw [r_left_distrib]; ac_rfl
        _ = g2 * (g1 * u1) := by rw [htbez, r_mul_one, ← hg1g2]; ac_rfl
    have hU2_eq : U2 = g1 * u2 := by
      apply poly_mul_left_cancel hg2_ne
      calc
        g2 * U2 = t1 * (U2 * V1) + t2 * (U2 * V2) := by dsimp only [g2]; rw [r_right_distrib]; ac_rfl
        _ = t1 * (g * u2 * v1) + t2 * (g * u2 * v2) := by rw [he21, he22]
        _ = g * u2 * (t1 * v1 + t2 * v2) := by rw [r_left_distrib]; ac_rfl
        _ = g2 * (g1 * u2) := by rw [htbez, r_mul_one, ← hg1g2]; ac_rfl
    have hV1_eq : V1 = g2 * v1 := by
      apply poly_mul_left_cancel hg1_ne
      calc
        g1 * V1 = s1 * (U1 * V1) + s2 * (U2 * V1) := by dsimp only [g1]; rw [r_right_distrib]; ac_rfl
        _ = s1 * (g * u1 * v1) + s2 * (g * u2 * v1) := by rw [he11, he21]
        _ = g * v1 * (s1 * u1 + s2 * u2) := by rw [r_left_distrib]; ac_rfl
        _ = g1 * (g2 * v1) := by rw [hsbez, r_mul_one, ← hg1g2]; ac_rfl
    have hV2_eq : V2 = g2 * v2 := by
      apply poly_mul_left_cancel hg1_ne
      calc
        g1 * V2 = s1 * (U1 * V2) + s2 * (U2 * V2) := by dsimp only [g1]; rw [r_right_distrib]; ac_rfl
        _ = s1 * (g * u1 * v2) + s2 * (g * u2 * v2) := by rw [he12, he22]
        _ = g * v2 * (s1 * u1 + s2 * u2) := by rw [r_left_distrib]; ac_rfl
        _ = g1 * (g2 * v2) := by rw [hsbez, r_mul_one, ← hg1g2]; ac_rfl
    -- Deduce degrees and monicity of g1 and g2!
    rcases poly_exists_deg g1 hg1_ne with ⟨d1, hd1⟩
    rcases poly_exists_deg g2 hg2_ne with ⟨d2, hd2⟩
    have hd1_eq : d1 + du = k := by
      cases hu.2.2 with
      | inl ha1 =>
        have h1 : Poly.HasDeg U1 (d1 + du) := by
          rw [hU1_eq]; exact poly_hasDeg_mul hd1 ⟨ha1, hu.1⟩
        have h2 : Poly.HasDeg U1 k := ⟨by rw [hU1_top]; exact ha1, hU1_b⟩
        exact poly_deg_unique h1 h2
      | inr ha2 =>
        have h1 : Poly.HasDeg U2 (d1 + du) := by
          rw [hU2_eq]; exact poly_hasDeg_mul hd1 ⟨ha2, hu.2.1⟩
        have h2 : Poly.HasDeg U2 k := ⟨by rw [hU2_top]; exact ha2, hU2_b⟩
        exact poly_deg_unique h1 h2
    have hd2_eq : d2 + dv = n - k := by
      cases hv.2.2 with
      | inl hb1 =>
        have h1 : Poly.HasDeg V1 (d2 + dv) := by
          rw [hV1_eq]; exact poly_hasDeg_mul hd2 ⟨hb1, hv.1⟩
        have h2 : Poly.HasDeg V1 (n - k) := ⟨by rw [hV1_top]; exact hb1, hV1_b⟩
        exact poly_deg_unique h1 h2
      | inr hb2 =>
        have h1 : Poly.HasDeg V2 (d2 + dv) := by
          rw [hV2_eq]; exact poly_hasDeg_mul hd2 ⟨hb2, hv.2.1⟩
        have h2 : Poly.HasDeg V2 (n - k) := ⟨by rw [hV2_top]; exact hb2, hV2_b⟩
        exact poly_deg_unique h1 h2
    have hg1_lc : g1.c d1 = 1 := by
      cases hu.2.2 with
      | inl ha1 =>
        have htop := Poly.mul_c_top hd1.2 hu.1
        rw [← hU1_eq, hd1_eq, hU1_top] at htop
        apply f_mul_left_cancel ha1
        rw [r_mul_one, f_mul_comm]; exact htop.symm
      | inr ha2 =>
        have htop := Poly.mul_c_top hd1.2 hu.2.1
        rw [← hU2_eq, hd1_eq, hU2_top] at htop
        apply f_mul_left_cancel ha2
        rw [r_mul_one, f_mul_comm]; exact htop.symm
    have hg2_lc : g2.c d2 = 1 := by
      cases hv.2.2 with
      | inl hb1 =>
        have htop := Poly.mul_c_top hd2.2 hv.1
        rw [← hV1_eq, hd2_eq, hV1_top] at htop
        apply f_mul_left_cancel hb1
        rw [r_mul_one, f_mul_comm]; exact htop.symm
      | inr hb2 =>
        have htop := Poly.mul_c_top hd2.2 hv.2.1
        rw [← hV2_eq, hd2_eq, hV2_top] at htop
        apply f_mul_left_cancel hb2
        rw [r_mul_one, f_mul_comm]; exact htop.symm
    have hdu_le : du ≤ k := by omega
    have hk_le' : k ≤ dg + du := by omega
    have hd1_sub : d1 = k - du := by omega
    have hd2_sub : d2 = dg + du - k := by omega
    refine ⟨hdu_le, hk_le', g1, g2, ?_, ?_, hg1g2⟩
    · rw [← hd1_sub]; exact ⟨hg1_lc, hd1.2⟩
    · rw [← hd2_sub]; exact ⟨hg2_lc, hd2.2⟩
  · -- (←) Sufficiency: factor U = g1*u via col_factorization and V = g2*v via row_factorization!
    rintro ⟨hdu_le, hk_le', g1, g2, hg1, hg2, hg_eq⟩
    let U1 := g1 * u1; let U2 := g1 * u2
    let V1 := g2 * v1; let V2 := g2 * v2
    have hU1_b : Poly.HasDegBound U1 k := by
      have := Poly.HasDegBound.mul hg1.2 hu.1
      rwa [show (k - du) + du = k by omega] at this
    have hU2_b : Poly.HasDegBound U2 k := by
      have := Poly.HasDegBound.mul hg1.2 hu.2.1
      rwa [show (k - du) + du = k by omega] at this
    have hU1_top : U1.c k = α1 := by
      have := Poly.mul_c_top hg1.2 hu.1
      rw [hg1.1, r_one_mul, show (k - du) + du = k by omega] at this; exact this
    have hU2_top : U2.c k = α2 := by
      have := Poly.mul_c_top hg1.2 hu.2.1
      rw [hg1.1, r_one_mul, show (k - du) + du = k by omega] at this; exact this
    have hV1_b : Poly.HasDegBound V1 (n - k) := by
      have := Poly.HasDegBound.mul hg2.2 hv.1
      rwa [show (dg + du - k) + dv = n - k by omega] at this
    have hV2_b : Poly.HasDegBound V2 (n - k) := by
      have := Poly.HasDegBound.mul hg2.2 hv.2.1
      rwa [show (dg + du - k) + dv = n - k by omega] at this
    have hV1_top : V1.c (n - k) = β1 := by
      have := Poly.mul_c_top hg2.2 hv.1
      rw [hg2.1, r_one_mul, show (dg + du - k) + dv = n - k by omega] at this; exact this
    have hV2_top : V2.c (n - k) = β2 := by
      have := Poly.mul_c_top hg2.2 hv.2.1
      rw [hg2.1, r_one_mul, show (dg + du - k) + dv = n - k by omega] at this; exact this
    have h1_m11 : m11Poly (1 : Poly (Mat2 K)) = 1 := by apply Poly.ext; intro j; cases j <;> rfl
    have h1_m12 : m12Poly (1 : Poly (Mat2 K)) = 0 := by apply Poly.ext; intro j; cases j <;> rfl
    have h1_m21 : m21Poly (1 : Poly (Mat2 K)) = 0 := by apply Poly.ext; intro j; cases j <;> rfl
    have h1_m22 : m22Poly (1 : Poly (Mat2 K)) = 1 := by apply Poly.ext; intro j; cases j <;> rfl
    -- Obtain Hs1 of length k (handle k = 0 and k ≥ 1)
    have hHs1 : ∃ Hs1 : List (Mat2 K), Hs1.length = k ∧
        m11Poly (Poly.prodLinear Hs1) * Poly.const α1 + m12Poly (Poly.prodLinear Hs1) * Poly.const α2 = U1 ∧
        m21Poly (Poly.prodLinear Hs1) * Poly.const α1 + m22Poly (Poly.prodLinear Hs1) * Poly.const α2 = U2 := by
      cases k with
      | zero =>
        refine ⟨[], rfl, ?_, ?_⟩
        · have h1 : U1 = Poly.const α1 := by
            apply Poly.ext; intro j; cases j with
            | zero => exact hU1_top
            | succ m => exact hU1_b (m + 1) (by omega)
          rw [h1, Poly.prodLinear_nil, h1_m11, h1_m12, r_one_mul, r_zero_mul, r_add_zero]
        · have h2 : U2 = Poly.const α2 := by
            apply Poly.ext; intro j; cases j with
            | zero => exact hU2_top
            | succ m => exact hU2_b (m + 1) (by omega)
          rw [h2, Poly.prodLinear_nil, h1_m21, h1_m22, r_zero_mul, r_one_mul, r_zero_add]
      | succ k' =>
        have hUne : U1.c (k' + 1) ≠ 0 ∨ U2.c (k' + 1) ≠ 0 := by rw [hU1_top, hU2_top]; exact hu.2.2
        rcases col_factorization (k' + 1) (by omega) U1 U2 hU1_b hU2_b hUne with ⟨Hs1, hlen1, hc1, hc2⟩
        rw [hU1_top, hU2_top] at hc1 hc2
        exact ⟨Hs1, hlen1, hc1, hc2⟩
    -- Obtain Hs2 of length n - k (handle n - k = 0 and n - k ≥ 1)
    have hHs2 : ∃ Hs2 : List (Mat2 K), Hs2.length = n - k ∧
        Poly.const β1 * m11Poly (Poly.prodLinear Hs2) + Poly.const β2 * m21Poly (Poly.prodLinear Hs2) = V1 ∧
        Poly.const β1 * m12Poly (Poly.prodLinear Hs2) + Poly.const β2 * m22Poly (Poly.prodLinear Hs2) = V2 := by
      cases hnk : n - k with
      | zero =>
        rw [hnk] at hV1_b hV2_b hV1_top hV2_top
        refine ⟨[], rfl, ?_, ?_⟩
        · have h1 : V1 = Poly.const β1 := by
            apply Poly.ext; intro j; cases j with
            | zero => exact hV1_top
            | succ m => exact hV1_b (m + 1) (by omega)
          rw [h1, Poly.prodLinear_nil, h1_m11, h1_m21, r_mul_one, r_mul_zero, r_add_zero]
        · have h2 : V2 = Poly.const β2 := by
            apply Poly.ext; intro j; cases j with
            | zero => exact hV2_top
            | succ m => exact hV2_b (m + 1) (by omega)
          rw [h2, Poly.prodLinear_nil, h1_m12, h1_m22, r_mul_zero, r_mul_one, r_zero_add]
      | succ m' =>
        rw [hnk] at hV1_b hV2_b hV1_top hV2_top
        have hVne : V1.c (m' + 1) ≠ 0 ∨ V2.c (m' + 1) ≠ 0 := by rw [hV1_top, hV2_top]; exact hv.2.2
        rcases row_factorization (m' + 1) (by omega) V1 V2 hV1_b hV2_b hVne with ⟨Hs2, hlen2, hr1, hr2⟩
        rw [hV1_top, hV2_top] at hr1 hr2
        exact ⟨Hs2, hlen2, hr1, hr2⟩
    rcases hHs1 with ⟨Hs1, hlen1, hc1, hc2⟩
    rcases hHs2 with ⟨Hs2, hlen2, hr1, hr2⟩
    refine ⟨Hs1.map phiInv, Hs2.map phiInv, by simp [hlen1], by simpa [n] using hlen2, ?_⟩
    apply phiPoly_injective
    rw [phiPoly_mul, phiPoly_mul, phiPoly_const, phiPoly_prodLinear, phiPoly_prodLinear,
        List.map_map, List.map_map]
    have hmapid : ∀ L : List (Mat2 K), L.map (phi ∘ phiInv) = L := by
      intro L; induction L with | nil => rfl | cons H t ih => simp [Function.comp, phi_phiInv, ih]
    rw [hmapid Hs1, hmapid Hs2, hphi_cn, sandwich_outerMatPoly, hc1, hc2, hr1, hr2, hdecomp]
    unfold outerMatPoly
    dsimp only [U1, U2, V1, V2]
    rw [← hg_eq]
    congr 1 <;> ac_rfl

/-- COROLLARY (Universal Sandwich Factorizability of ALL Zero-Norm Split Quaternion Polynomials):
    Over any field K (char K ≠ 2) with HasQuadFactor (in particular ℝ or ℂ),
    EVERY nonzero zero-norm polynomial C ∈ S_K[t] of degree n ≥ 1 has a split-monic
    (sandwich) factorization C = (t - h_1)...(t - h_k) · c_n · (t - h_{k+1})...(t - h_n)
    for some position k ≤ n (specifically k = du, the left null degree). -/
theorem zero_norm_universal_sandwich [HasQuadFactor K]
    (C : Poly (SplitQuat K)) (n : Nat) (hdeg : Poly.HasDeg C n) (hnu : normPoly C = 0) :
    ∃ (k : Nat) (hs1 hs2 : List (SplitQuat K)),
      k ≤ n ∧ hs1.length = k ∧ hs2.length = n - k ∧
      C = Poly.prodLinear hs1 * Poly.const (C.c n) * Poly.prodLinear hs2 := by
  have hMne : phiPoly C ≠ 0 := by
    intro h0
    have := congrArg (fun M : Poly (Mat2 K) => M.c n) h0
    change phi (C.c n) = 0 at this
    exact hdeg.1 (phi_injective (by rw [this, phi_zero']))
  have hdet : detPoly (phiPoly C) = 0 := (normPoly_eq_zero_iff C).mp hnu
  rcases rank1_decomp_of_det_zero (phiPoly C) hMne hdet with
    ⟨dg, du, dv, g, u1, u2, v1, v2, hg, hu, hv, hubez, hvbez, hdecomp⟩
  have ⟨hdeg', _⟩ := canonical_rank1_deg hg hu hv hdecomp
  have hn_eq : dg + du + dv = n := by
    cases Classical.em (dg + du + dv < n) with
    | inl hlt => exact absurd (hdeg'.2 n hlt) hdeg.1
    | inr hge =>
      cases Classical.em (n < dg + du + dv) with
      | inl hlt => exact absurd (hdeg.2 (dg + du + dv) hlt) hdeg'.1
      | inr hle => omega
  subst hn_eq
  have h1 : Poly.IsMonicDeg (1 : Poly K) 0 := ⟨by simp, fun j hj => by simp [show j ≠ 0 by omega]⟩
  have hrhs : du ≤ du ∧ du ≤ dg + du ∧
      ∃ g1 g2 : Poly K,
        Poly.IsMonicDeg g1 (du - du) ∧ Poly.IsMonicDeg g2 (dg + du - du) ∧ g1 * g2 = g := by
    refine ⟨Nat.le_refl du, by omega, 1, g, ?_, ?_, r_one_mul g⟩
    · rw [Nat.sub_self]; exact h1
    · rw [Nat.add_sub_cancel]; exact hg
  rcases (zero_norm_sandwich_iff C dg du dv du g u1 u2 v1 v2 hg hu hv hubez hvbez hdecomp (by omega)).mpr hrhs with
    ⟨hs1, hs2, hlen1, hlen2, hfac⟩
  exact ⟨du, hs1, hs2, by omega, hlen1, hlen2, hfac⟩

end MainTheoremB

/-! ## 10. Ordered-Field Obstruction for Middle Sandwich Position (t^2 + 1) -/

section OrderedObstruction
variable {K : Type u} [OrderedField K]

theorem of_add_lt_add_left (a b c : K) (h : OrderedField.lt a b) :
    OrderedField.lt (c + a) (c + b) := OrderedField.add_lt_add_left a b c h

theorem of_zero_lt_one : OrderedField.lt (0 : K) 1 := by
  cases OrderedField.lt_trichotomy (0 : K) 1 with
  | inl h => exact h
  | inr h =>
    cases h with
    | inl h01 => exact absurd h01.symm CommField.one_ne_zero
    | inr h10 =>
      have hpos : OrderedField.lt (0 : K) (-1) := by
        have := of_add_lt_add_left 1 0 (-1) h10
        simpa [r_neg_add, r_add_zero] using this
      have hsq : OrderedField.lt (0 : K) ((-1 : K) * (-1)) := OrderedField.mul_pos (-1) (-1) hpos hpos
      rw [r_neg_mul_neg, r_one_mul] at hsq
      exact absurd (OrderedField.lt_trans 0 1 0 hsq h10) (OrderedField.lt_irrefl 0)

theorem of_sq_nonneg (a : K) : OrderedField.lt (0 : K) (a * a) ∨ a * a = 0 := by
  cases OrderedField.lt_trichotomy (0 : K) a with
  | inl hpos => exact Or.inl (OrderedField.mul_pos a a hpos hpos)
  | inr h =>
    cases h with
    | inl h0 => subst h0; exact Or.inr (r_zero_mul 0)
    | inr hneg =>
      have hpos : OrderedField.lt (0 : K) (-a) := by
        have := of_add_lt_add_left a 0 (-a) hneg
        simpa [r_neg_add, r_add_zero] using this
      have hsq : OrderedField.lt (0 : K) ((-a) * (-a)) := OrderedField.mul_pos (-a) (-a) hpos hpos
      rw [r_neg_mul_neg] at hsq
      exact Or.inl hsq

theorem of_sq_add_one_ne_zero (a : K) : a * a + 1 ≠ 0 := by
  intro h
  have h1 : OrderedField.lt (0 : K) 1 := of_zero_lt_one
  cases of_sq_nonneg a with
  | inl hpos =>
    have hsum : OrderedField.lt (0 : K) (a * a + 1) := by
      have hstep := of_add_lt_add_left 0 1 (a * a) h1
      rw [r_add_zero] at hstep
      exact OrderedField.lt_trans 0 (a * a) (a * a + 1) hpos hstep
    rw [h] at hsum
    exact OrderedField.lt_irrefl 0 hsum
  | inr h0 =>
    rw [h0, r_zero_add] at h
    exact CommField.one_ne_zero h

/-- Explicit Non-Factorizable Middle Position Example:
    Over any OrderedField K (with char K ≠ 2, e.g. ℝ), the zero-norm split quaternion
    polynomial C(t) = Φ⁻¹([[t² + 1, 0], [0, 0]]) of degree 2 has ν(C) = 0,
    has k = 0 and k = 2 factorizations, yet has NO k = 1 sandwich factorization
    (t - h1) · c2 · (t - h2). -/
theorem no_mid_sandwich_t2_plus_1 [CharNeTwo K] :
    let g : Poly K := Poly.X * Poly.X + 1
    let C : Poly (SplitQuat K) := phiInvPoly (mkMat2Poly g 0 0 0)
    normPoly C = 0 ∧
    ¬ ∃ (h1 h2 : SplitQuat K),
        C = Poly.linear h1 * Poly.const (C.c 2) * Poly.linear h2 := by
  intro g C
  have hphiC : phiPoly C = mkMat2Poly g 0 0 0 := phiPoly_phiInvPoly _
  constructor
  · rw [normPoly_eq_zero_iff, hphiC]
    unfold detPoly
    have h1 : m11Poly (mkMat2Poly g 0 0 0) = g := rfl
    have h2 : m12Poly (mkMat2Poly g 0 0 0) = 0 := rfl
    have h3 : m21Poly (mkMat2Poly g 0 0 0) = 0 := rfl
    have h4 : m22Poly (mkMat2Poly g 0 0 0) = 0 := rfl
    rw [h1, h2, h3, h4, r_mul_zero, r_mul_zero, r_sub_self]
  · rintro ⟨h1, h2, hfac⟩
    have hc2 : phi (C.c 2) = ⟨1, 0, 0, 0⟩ := by
      have hk := congrArg (fun M : Poly (Mat2 K) => M.c 2) hphiC
      change phi (C.c 2) = ⟨g.c 2, 0, 0, 0⟩ at hk
      have hg2 : g.c 2 = 1 := by
        have hq := isMonicDeg_quad (0 : K) 1
        have hgeq : g = Poly.X * Poly.X + Poly.const 0 * Poly.X + Poly.const 1 := by
          dsimp only [g]; rw [Poly.const_zero, r_zero_mul, r_add_zero]; rfl
        rw [hgeq]; exact hq.1
      rw [hg2] at hk; exact hk
    have hM := congrArg phiPoly hfac
    have hlin1 : phiPoly (Poly.linear h1) = Poly.linear (phi h1) :=
      Poly.map_linear phi phi_zero' phi_one' phi_add' phi_neg' h1
    have hlin2 : phiPoly (Poly.linear h2) = Poly.linear (phi h2) :=
      Poly.map_linear phi phi_zero' phi_one' phi_add' phi_neg' h2
    rw [hphiC, phiPoly_mul, phiPoly_mul, phiPoly_const, hc2, hlin1, hlin2] at hM
    have h11 := congrArg m11Poly hM
    have h_out := sandwich_outerMatPoly (Poly.linear (phi h1)) (Poly.linear (phi h2)) 1 0 1 0
    have h_cn : (⟨1 * 1, 1 * 0, 0 * 1, 0 * 0⟩ : Mat2 K) = ⟨1, 0, 0, 0⟩ := by
      apply Mat2.ext <;> simp
    rw [h_cn] at h_out
    rw [h_out] at h11
    change g = (m11Poly (Poly.linear (phi h1)) * Poly.const 1 + m12Poly (Poly.linear (phi h1)) * Poly.const 0) *
               (Poly.const 1 * m11Poly (Poly.linear (phi h2)) + Poly.const 0 * m21Poly (Poly.linear (phi h2))) at h11
    rw [Poly.const_zero, r_mul_zero, r_zero_mul, r_add_zero, r_add_zero,
        show Poly.const (1 : K) = 1 from rfl, r_mul_one, r_one_mul,
        m11Poly_linear, m11Poly_linear] at h11
    -- g = (X - a)(X - b) where a = (phi h1).m11, b = (phi h2).m11
    -- Comparing coefficients of t^1 and t^0: a + b = 0 and a * b = 1 → a^2 + 1 = 0!
    let a := (phi h1).m11
    let b := (phi h2).m11
    have h0 := congrArg (fun p : Poly K => p.c 0) h11
    have h1' := congrArg (fun p : Poly K => p.c 1) h11
    have hprod : (Poly.X - Poly.const a) * (Poly.X - Poly.const b) =
        Poly.X * Poly.X - Poly.const (a + b) * Poly.X + Poly.const (a * b) := by
      rw [r_sub_mul, r_mul_sub, r_mul_sub, Poly.const_mul_const, Poly.X_mul_eq_mul_X (Poly.const b),
          Poly.const_add, r_right_distrib, r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg,
          r_sub_eq_add_neg, r_neg_add_comm, r_neg_add_comm, r_neg_neg]
      ac_rfl
    rw [hprod] at h0 h1'
    have hg0 : g.c 0 = 1 := by
      dsimp only [g]; rw [Poly.add_c]
      change sumUpTo (fun i => (Poly.X : Poly K).c i * (Poly.X : Poly K).c (0 - i)) 0 + 1 = 1
      simp [sumUpTo]
    have hg1 : g.c 1 = 0 := by
      dsimp only [g]; rw [Poly.add_c]
      change sumUpTo (fun i => (Poly.X : Poly K).c i * (Poly.X : Poly K).c (1 - i)) 1 + 0 = 0
      simp [sumUpTo]
    have hX2_0 : (Poly.X * Poly.X : Poly K).c 0 = 0 := by
      change sumUpTo (fun i => (Poly.X : Poly K).c i * (Poly.X : Poly K).c (0 - i)) 0 = 0
      simp [sumUpTo]
    have hX2_1 : (Poly.X * Poly.X : Poly K).c 1 = 0 := by
      change sumUpTo (fun i => (Poly.X : Poly K).c i * (Poly.X : Poly K).c (1 - i)) 1 = 0
      simp [sumUpTo]
    rw [hg0, Poly.add_c, Poly.sub_c, hX2_0, Poly.const_mul_c, Poly.X_c, Poly.const_c] at h0
    simp only [show (0 : Nat) ≠ 1 by omega, ↓reduceIte, r_mul_zero, r_sub_zero, r_zero_add] at h0
    rw [hg1, Poly.add_c, Poly.sub_c, hX2_1, Poly.const_mul_c, Poly.X_c, Poly.const_c] at h1'
    simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, r_mul_one, r_zero_sub, r_add_zero] at h1'
    have hab0 : a + b = 0 := by
      have := congrArg (fun x => -x) h1'; rw [r_neg_zero, r_neg_neg] at this; exact this.symm
    have hb : b = -a := r_eq_neg_of_add_eq_zero hab0
    rw [hb, r_mul_neg] at h0
    have hcontra : a * a + 1 = 0 := by
      rw [h0, r_add_neg]
    exact of_sq_add_one_ne_zero a hcontra

end OrderedObstruction

/-! ## 11. Main Theorem C: Zero-Norm Dual Quaternion Polynomials DH_K[t] -/

/-- Hamilton quaternions H_K over a commutative field K:
    i^2 = j^2 = k^2 = -1, ij = k, jk = i, ki = j. -/
structure Quat (K : Type u) where
  a0 : K
  a1 : K
  a2 : K
  a3 : K

namespace Quat

@[ext] theorem ext {K : Type u} {x y : Quat K}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

variable {K : Type u} [CommField K]

def zero : Quat K := ⟨0, 0, 0, 0⟩
def one : Quat K := ⟨1, 0, 0, 0⟩
def add (x y : Quat K) : Quat K := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
def neg (x : Quat K) : Quat K := ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩
def mul (x y : Quat K) : Quat K :=
  ⟨x.a0 * y.a0 - x.a1 * y.a1 - x.a2 * y.a2 - x.a3 * y.a3,
   x.a0 * y.a1 + x.a1 * y.a0 + x.a2 * y.a3 - x.a3 * y.a2,
   x.a0 * y.a2 - x.a1 * y.a3 + x.a2 * y.a0 + x.a3 * y.a1,
   x.a0 * y.a3 + x.a1 * y.a2 - x.a2 * y.a1 + x.a3 * y.a0⟩
def conj (x : Quat K) : Quat K := ⟨x.a0, -x.a1, -x.a2, -x.a3⟩
def norm (x : Quat K) : K := x.a0 * x.a0 + x.a1 * x.a1 + x.a2 * x.a2 + x.a3 * x.a3

instance : AssocRing (Quat K) where
  zero := Quat.zero
  one := Quat.one
  add := Quat.add
  neg := Quat.neg
  mul := Quat.mul
  add_assoc a b c := by apply Quat.ext <;> simp only [Quat.add] <;> ac_rfl
  add_comm a b := by apply Quat.ext <;> simp only [Quat.add] <;> ac_rfl
  zero_add a := by apply Quat.ext <;> simp [Quat.add, Quat.zero]
  add_neg a := by apply Quat.ext <;> simp [Quat.add, Quat.neg, Quat.zero]
  mul_assoc a b c := by
    apply Quat.ext <;>
    simp only [Quat.mul, r_left_distrib, r_right_distrib, r_sub_eq_add_neg,
               r_neg_add_comm, r_mul_neg, r_neg_mul, r_neg_neg] <;> ac_rfl
  one_mul a := by
    apply Quat.ext <;>
    simp only [Quat.mul, Quat.one, r_one_mul, r_zero_mul, r_sub_zero, r_add_zero]
  mul_one a := by
    apply Quat.ext <;>
    simp only [Quat.mul, Quat.one, r_mul_one, r_mul_zero, r_sub_zero, r_add_zero, r_zero_add]
  left_distrib a b c := by
    apply Quat.ext <;>
    simp only [Quat.mul, Quat.add, r_left_distrib, r_sub_eq_add_neg, r_neg_add_comm] <;> ac_rfl
  right_distrib a b c := by
    apply Quat.ext <;>
    simp only [Quat.mul, Quat.add, r_right_distrib, r_sub_eq_add_neg, r_neg_add_comm] <;> ac_rfl

theorem mul_conj_a0 (x : Quat K) : (x * conj x).a0 = norm x := by
  change x.a0 * x.a0 - x.a1 * -x.a1 - x.a2 * -x.a2 - x.a3 * -x.a3 =
         x.a0 * x.a0 + x.a1 * x.a1 + x.a2 * x.a2 + x.a3 * x.a3
  simp only [r_mul_neg, r_sub_eq_add_neg, r_neg_neg]

end Quat

/-- Dual quaternions DH_K = H_K + ε H_K (with ε^2 = 0). -/
structure DualQuat (K : Type u) where
  p : Quat K
  q : Quat K

namespace DualQuat

@[ext] theorem ext {K : Type u} {x y : DualQuat K} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y; simp_all

variable {K : Type u} [CommField K]

def zero : DualQuat K := ⟨0, 0⟩
def one : DualQuat K := ⟨1, 0⟩
def add (x y : DualQuat K) : DualQuat K := ⟨x.p + y.p, x.q + y.q⟩
def neg (x : DualQuat K) : DualQuat K := ⟨-x.p, -x.q⟩
def mul (x y : DualQuat K) : DualQuat K := ⟨x.p * y.p, x.p * y.q + x.q * y.p⟩
def conj (x : DualQuat K) : DualQuat K := ⟨Quat.conj x.p, Quat.conj x.q⟩
def pureDual (q : Quat K) : DualQuat K := ⟨0, q⟩

instance : AssocRing (DualQuat K) where
  zero := DualQuat.zero
  one := DualQuat.one
  add := DualQuat.add
  neg := DualQuat.neg
  mul := DualQuat.mul
  add_assoc a b c := by apply DualQuat.ext <;> exact r_add_assoc _ _ _
  add_comm a b := by apply DualQuat.ext <;> exact r_add_comm _ _
  zero_add a := by apply DualQuat.ext <;> exact r_zero_add _
  add_neg a := by apply DualQuat.ext <;> exact r_add_neg _
  mul_assoc a b c := by
    apply DualQuat.ext
    · exact r_mul_assoc a.p b.p c.p
    · change (a.p * b.p) * c.q + (a.p * b.q + a.q * b.p) * c.p =
             a.p * (b.p * c.q + b.q * c.p) + a.q * (b.p * c.p)
      simp only [r_left_distrib, r_right_distrib, r_mul_assoc]; ac_rfl
  one_mul a := by
    apply DualQuat.ext
    · exact r_one_mul a.p
    · change 1 * a.q + 0 * a.p = a.q; simp
  mul_one a := by
    apply DualQuat.ext
    · exact r_mul_one a.p
    · change a.p * 0 + a.q * 1 = a.q; simp
  left_distrib a b c := by
    apply DualQuat.ext
    · exact r_left_distrib a.p b.p c.p
    · change a.p * (b.q + c.q) + a.q * (b.p + c.p) =
             (a.p * b.q + a.q * b.p) + (a.p * c.q + a.q * c.p)
      simp only [r_left_distrib]; ac_rfl
  right_distrib a b c := by
    apply DualQuat.ext
    · exact r_right_distrib a.p b.p c.p
    · change (a.p + b.p) * c.q + (a.q + b.q) * c.p =
             (a.p * c.q + a.q * c.p) + (b.p * c.q + b.q * c.p)
      simp only [r_right_distrib]; ac_rfl

/-- Primal part projection DH_K[t] → H_K[t]. -/
def primalPoly (C : Poly (DualQuat K)) : Poly (Quat K) :=
  Poly.map DualQuat.p rfl C

/-- Dual part projection DH_K[t] → H_K[t]. -/
def dualPoly (C : Poly (DualQuat K)) : Poly (Quat K) :=
  Poly.map DualQuat.q rfl C

/-- Purely dual embedding ε · Q : H_K[t] → DH_K[t]. -/
def pureDualPoly (Q : Poly (Quat K)) : Poly (DualQuat K) :=
  Poly.map pureDual rfl Q

/-- Conjugation in DH_K[t]. -/
def conjPoly (C : Poly (DualQuat K)) : Poly (DualQuat K) :=
  Poly.map DualQuat.conj (by
    apply DualQuat.ext <;> (apply Quat.ext <;> (first | rfl | exact r_neg_zero))) C

/-- Norm polynomial ν(C) = C * C* in DH_K[t]. -/
def normPoly (C : Poly (DualQuat K)) : Poly (DualQuat K) :=
  C * conjPoly C

end DualQuat

section MainTheoremC
variable {K : Type u} [OrderedField K]

theorem quat_norm_eq_zero_iff (x : Quat K) : Quat.norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsum_zero : ∀ a b : K, (OrderedField.lt 0 a ∨ a = 0) → (OrderedField.lt 0 b ∨ b = 0) →
        a + b = 0 → a = 0 ∧ b = 0 := by
      intro a b ha hb hab
      cases ha with
      | inl ha_pos =>
        cases hb with
        | inl hb_pos =>
          have hlt := of_add_lt_add_left 0 b a hb_pos
          rw [r_add_zero] at hlt
          have h0lt := OrderedField.lt_trans 0 a (a + b) ha_pos hlt
          rw [hab] at h0lt; exact absurd h0lt (OrderedField.lt_irrefl 0)
        | inr hb0 =>
          rw [hb0, r_add_zero] at hab; rw [hab] at ha_pos; exact absurd ha_pos (OrderedField.lt_irrefl 0)
      | inr ha0 =>
        rw [ha0, r_zero_add] at hab; exact ⟨ha0, hab⟩
    have hnn : ∀ a b : K, (OrderedField.lt 0 a ∨ a = 0) → (OrderedField.lt 0 b ∨ b = 0) →
        OrderedField.lt 0 (a + b) ∨ a + b = 0 := by
      intro a b ha hb
      cases ha with
      | inl ha_pos =>
        cases hb with
        | inl hb_pos =>
          have hlt := of_add_lt_add_left 0 b a hb_pos
          rw [r_add_zero] at hlt
          exact Or.inl (OrderedField.lt_trans 0 a (a + b) ha_pos hlt)
        | inr hb0 => rw [hb0, r_add_zero]; exact Or.inl ha_pos
      | inr ha0 => rw [ha0, r_zero_add]; exact hb
    have h01 := hnn (x.a0 * x.a0) (x.a1 * x.a1) (of_sq_nonneg x.a0) (of_sq_nonneg x.a1)
    have h012 := hnn _ (x.a2 * x.a2) h01 (of_sq_nonneg x.a2)
    have ⟨h012_0, h3_0⟩ := hsum_zero _ _ h012 (of_sq_nonneg x.a3) h
    have ⟨h01_0, h2_0⟩ := hsum_zero _ _ h01 (of_sq_nonneg x.a2) h012_0
    have ⟨h0_0, h1_0⟩ := hsum_zero _ _ (of_sq_nonneg x.a0) (of_sq_nonneg x.a1) h01_0
    have hsq0 : ∀ a : K, a * a = 0 → a = 0 := fun a ha => by
      cases f_mul_eq_zero ha with | inl h => exact h | inr h => exact h
    exact Quat.ext (hsq0 x.a0 h0_0) (hsq0 x.a1 h1_0) (hsq0 x.a2 h2_0) (hsq0 x.a3 h3_0)
  · intro h; subst h; change (0 : K) * 0 + 0 * 0 + 0 * 0 + 0 * 0 = 0; simp

/-- MAIN THEOREM C.1 (Complete Characterization of Zero-Norm Dual Quaternion Polynomials):
    Over any OrderedField K (in particular ℝ), a dual quaternion polynomial C ∈ DH_K[t]
    has identically vanishing norm ν(C) = 0 IF AND ONLY IF its primal part vanishes identically,
    i.e. C = ε · Q for some Q ∈ H_K[t]. -/
theorem dualQuat_zero_norm_iff (C : Poly (DualQuat K)) :
    DualQuat.normPoly C = 0 ↔ DualQuat.primalPoly C = 0 := by
  constructor
  · intro hnu
    apply Classical.byContradiction; intro hpne
    -- Find maximal nonzero index of primalPoly C
    have hex : ∃ k, (C.c k).p ≠ 0 := by
      apply Classical.byContradiction; intro hall
      apply hpne; apply Poly.ext; intro k
      cases Classical.em ((C.c k).p = 0) with
      | inl h0 => exact h0
      | inr hne => exact absurd ⟨k, hne⟩ hall
    rcases C.bound with ⟨N, hN⟩
    have hmax : ∃ d, (C.c d).p ≠ 0 ∧ ∀ j, d < j → (C.c j).p = 0 := by
      suffices ∀ m, (∃ k, k ≤ m ∧ (C.c k).p ≠ 0) →
          ∃ d, d ≤ m ∧ (C.c d).p ≠ 0 ∧ ∀ j, d < j → j ≤ m → (C.c j).p = 0 by
        rcases hex with ⟨k0, hk0⟩
        have hk0N : k0 ≤ N := by
          cases Classical.em (k0 ≤ N) with
          | inl hle => exact hle
          | inr hgt => exact absurd (congrArg DualQuat.p (hN k0 (by omega))) hk0
        rcases this N ⟨k0, hk0N, hk0⟩ with ⟨d, _, hdne, hdtop⟩
        refine ⟨d, hdne, fun j hjd => ?_⟩
        cases Classical.em (j ≤ N) with
        | inl hle => exact hdtop j hjd hle
        | inr hgt => exact congrArg DualQuat.p (hN j (by omega))
      intro m; induction m with
      | zero =>
        rintro ⟨k, hk0, hkne⟩
        have : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst this; exact ⟨0, Nat.le_refl 0, hkne, fun j hj1 hj2 => by omega⟩
      | succ m ih =>
        rintro ⟨k, hkm, hkne⟩
        cases Classical.em ((C.c (m + 1)).p = 0) with
        | inl hm0 =>
          have hk' : k ≤ m := by
            cases Classical.em (k = m + 1) with
            | inl heq => subst heq; exact absurd hm0 hkne
            | inr hne => omega
          rcases ih ⟨k, hk', hkne⟩ with ⟨d, hdm, hdne, hdtop⟩
          refine ⟨d, by omega, hdne, fun j hjd hjm => ?_⟩
          cases Classical.em (j = m + 1) with
          | inl heq => subst heq; exact hm0
          | inr hne => exact hdtop j hjd (by omega)
        | inr hmne => exact ⟨m + 1, Nat.le_refl _, hmne, fun j hjd hjm => by omega⟩
    rcases hmax with ⟨d, hdne, hdtop⟩
    have hprimal_mul : DualQuat.primalPoly (DualQuat.normPoly C) =
        DualQuat.primalPoly C * Poly.map Quat.conj (by apply Quat.ext <;> (first | rfl | exact r_neg_zero)) (DualQuat.primalPoly C) := by
      unfold DualQuat.normPoly DualQuat.primalPoly
      rw [Poly.map_mul DualQuat.p rfl (fun _ _ => rfl) (fun _ _ => rfl)]
      congr 1
    rw [hnu] at hprimal_mul
    have hconj_top : Poly.HasDegBound (Poly.map Quat.conj (by apply Quat.ext <;> (first | rfl | exact r_neg_zero)) (DualQuat.primalPoly C)) d := by
      intro j hj
      change Quat.conj (C.c j).p = 0
      rw [hdtop j hj]
      apply Quat.ext <;> (first | rfl | exact r_neg_zero)
    have htop := Poly.mul_c_top (p := DualQuat.primalPoly C) hdtop hconj_top
    rw [← hprimal_mul] at htop
    have h0 : (0 : Quat K) = (C.c d).p * Quat.conj (C.c d).p := htop
    have ha0 : (0 : K) = Quat.norm (C.c d).p := by
      rw [← Quat.mul_conj_a0]; exact congrArg Quat.a0 h0
    exact hdne ((quat_norm_eq_zero_iff (C.c d).p).mp ha0.symm)
  · intro hp0
    apply Poly.ext; intro k
    have hck : ∀ i, (C.c i).p = 0 := fun i => congrArg (fun P : Poly (Quat K) => P.c i) hp0
    change sumUpTo (fun i => C.c i * DualQuat.conj (C.c (k - i))) k = 0
    apply sumUpTo_eq_zero; intro i _
    apply DualQuat.ext
    · change (C.c i).p * Quat.conj (C.c (k - i)).p = 0
      rw [hck i, r_zero_mul]
    · change (C.c i).p * Quat.conj (C.c (k - i)).q + (C.c i).q * Quat.conj (C.c (k - i)).p = 0
      rw [hck i, hck (k - i)]
      have hconj0 : Quat.conj (0 : Quat K) = 0 := by
        apply Quat.ext <;> (first | rfl | exact r_neg_zero)
      rw [hconj0, r_zero_mul, r_mul_zero, r_zero_add]

/-- MAIN THEOREM C.2 (4n-Parameter Factorization Family for Zero-Norm Dual Quaternion Polynomials):
    If C = ε · Q ∈ DH_K[t] has Q = q_n (t - a_1)...(t - a_n) in H_K[t], then for ANY
    dual perturbations b_1, ..., b_n ∈ H_K (a 4n-dimensional family!),
    C = (ε · q_n) (t - (a_1 + ε b_1))...(t - (a_n + ε b_n)) in DH_K[t]. -/
theorem dualQuat_zero_norm_4n_family (qn : Quat K) (as bs : List (Quat K))
    (hlen : as.length = bs.length) :
    DualQuat.pureDualPoly (Poly.const qn * Poly.prodLinear as) =
    Poly.const (DualQuat.pureDual qn) *
    Poly.prodLinear (List.zipWith (fun a b => (⟨a, b⟩ : DualQuat K)) as bs) := by
  -- Prove by induction on as, bs: pureDualPoly (P * prodLinear as) = pureDualPoly P * prodLinear (zipWith ...)
  suffices ∀ (P : Poly (Quat K)) (l1 l2 : List (Quat K)), l1.length = l2.length →
      DualQuat.pureDualPoly (P * Poly.prodLinear l1) =
      DualQuat.pureDualPoly P * Poly.prodLinear (List.zipWith (fun a b => (⟨a, b⟩ : DualQuat K)) l1 l2) by
    have h := this (Poly.const qn) as bs hlen
    have hc : DualQuat.pureDualPoly (Poly.const qn) = Poly.const (DualQuat.pureDual qn) :=
      Poly.map_const DualQuat.pureDual rfl qn
    rw [← hc]; exact h
  intro P l1
  induction l1 generalizing P with
  | nil =>
    intro l2 hlen
    cases l2 with
    | nil => simp [Poly.prodLinear]
    | cons _ _ => simp at hlen
  | cons a t1 ih =>
    intro l2 hlen
    cases l2 with
    | nil => simp at hlen
    | cons b t2 =>
      simp only [List.zipWith_cons_cons, Poly.prodLinear]
      rw [← r_mul_assoc, ← r_mul_assoc]
      have hstep : DualQuat.pureDualPoly (P * Poly.linear a) =
                   DualQuat.pureDualPoly P * Poly.linear (⟨a, b⟩ : DualQuat K) := by
        apply Poly.ext; intro k
        change DualQuat.pureDual (sumUpTo (fun i => P.c i * (Poly.linear a).c (k - i)) k) =
               sumUpTo (fun i => DualQuat.pureDual (P.c i) * (Poly.linear (⟨a, b⟩ : DualQuat K)).c (k - i)) k
        rw [Poly.map_sumUpTo DualQuat.pureDual (fun x y => by
          apply DualQuat.ext
          · change (0 : Quat K) = 0 + 0; simp
          · rfl)]
        apply sumUpTo_congr; intro i _
        apply DualQuat.ext
        · change (0 : Quat K) = 0 * ((Poly.linear (⟨a, b⟩ : DualQuat K)).c (k - i)).p
          rw [r_zero_mul]
        · change P.c i * (Poly.linear a).c (k - i) =
                 0 * ((Poly.linear (⟨a, b⟩ : DualQuat K)).c (k - i)).q +
                 P.c i * ((Poly.linear (⟨a, b⟩ : DualQuat K)).c (k - i)).p
          rw [r_zero_mul, r_zero_add]
          congr 1
          cases (k - i) with
          | zero => rfl
          | succ m => cases m <;> rfl
      rw [← hstep]
      exact ih (P * Poly.linear a) t2 (by simpa using hlen)

end MainTheoremC

/-! ## 12. Main Theorem D: Sharpness of QFP — Obstruction Over Non-QFP Fields (e.g. ℚ) -/

section SharpnessQFP
variable {K : Type u} [CommField K] [CharNeTwo K]

/-- Evaluation of a scalar polynomial at r ∈ K. -/
def evalPoly (p : Poly K) (n : Nat) (r : K) : K :=
  sumUpTo (fun i => p.c i * (Nat.rec (1 : K) (fun _ acc => acc * r) i)) n

omit [CharNeTwo K] in
/-- Helper: if a monic cubic f ∈ K[t] factors as (t - r) * q in K[t], then r is a root of f. -/
theorem has_linear_factor_of_cubic_def2 (f : Poly K) (_hf : Poly.IsMonicDeg f 3)
    (hfac : ∃ (H1 H2 H3 : Mat2 K),
      m11Poly (Poly.prodLinear [H1, H2, H3]) = f ∧
      m12Poly (Poly.prodLinear [H1, H2, H3]) = 0) :
    ∃ (r : K) (Q : Poly K), f = (Poly.X - Poly.const r) * Q := by
  rcases hfac with ⟨H1, H2, H3, hm11, hm12⟩
  let P12 := Poly.prodLinear [H1, H2]
  have hP12_m : Poly.IsMonicDeg P12 2 := by
    have := Poly.IsMonicDeg.prodLinear [H1, H2]; simpa using this
  have hsplit : Poly.prodLinear [H1, H2, H3] = P12 * Poly.linear H3 := by
    change Poly.linear H1 * (Poly.linear H2 * (Poly.linear H3 * 1)) =
           (Poly.linear H1 * (Poly.linear H2 * 1)) * Poly.linear H3
    simp only [r_mul_one, r_mul_assoc]
  rw [hsplit, m11Poly_mul, m11Poly_linear, m21Poly_linear] at hm11
  rw [hsplit, m12Poly_mul, m12Poly_linear, m22Poly_linear] at hm12
  let u1 := m11Poly P12
  let u2 := m12Poly P12
  change u1 * (Poly.X - Poly.const H3.m11) + u2 * -Poly.const H3.m21 = f at hm11
  change u1 * -Poly.const H3.m12 + u2 * (Poly.X - Poly.const H3.m22) = 0 at hm12
  have hu1_m : Poly.IsMonicDeg u1 2 := by
    constructor
    · change (P12.c 2).m11 = 1; rw [hP12_m.1]; rfl
    · intro k hk; change (P12.c k).m11 = 0; rw [hP12_m.2 k hk]; rfl
  have hu2_b : Poly.HasDegBound u2 1 := by
    intro k hk
    cases Classical.em (k = 2) with
    | inl h2 => subst h2; change (P12.c 2).m12 = 0; rw [hP12_m.1]; rfl
    | inr hne => change (P12.c k).m12 = 0; rw [hP12_m.2 k (by omega)]; rfl
  -- hm11 : u1 * (X - const H3.m11) + u2 * (-const H3.m21) = f
  -- hm12 : u1 * (-const H3.m12) + u2 * (X - const H3.m22) = 0
  cases Classical.em (H3.m12 = 0) with
  | inl hb0 =>
    -- If H3.m12 = 0, then u2 * (X - H3.m22) = 0 → u2 = 0 → f = (X - H3.m11) * u1!
    rw [hb0, Poly.const_zero, r_neg_zero, r_mul_zero, r_zero_add] at hm12
    have hXne : Poly.X - Poly.const H3.m22 ≠ 0 := by
      intro h0
      have := congrArg (fun p : Poly K => p.c 1) h0
      simp only [Poly.sub_c, Poly.X_c, Poly.const_c, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, r_sub_zero] at this
      exact CommField.one_ne_zero this
    have hu2_0 : u2 = 0 := by
      cases poly_mul_eq_zero hm12 with
      | inl h => exact h
      | inr h => exact absurd h hXne
    rw [hu2_0, r_zero_mul, r_add_zero, Poly.mul_comm] at hm11
    exact ⟨H3.m11, u1, hm11.symm⟩
  | inr hbne =>
    -- If H3.m12 ≠ 0, then u1 * const H3.m12 = u2 * (X - H3.m22)
    -- Since deg u1 = 2 and deg u2 ≤ 1, deg u2 = 1 and u2 = const(H3.m12) * (X - r)!
    have hu1_eq : u1 * Poly.const H3.m12 = u2 * (Poly.X - Poly.const H3.m22) := by
      rw [r_mul_neg] at hm12
      have h1 := r_eq_neg_of_add_eq_zero hm12
      rw [r_neg_neg] at h1
      exact h1.symm
    -- Define q := u2 * const(finv H3.m12), so u1 = q * (X - H3.m22) and u2 = const(H3.m12) * q!
    let q := u2 * Poly.const (finv H3.m12)
    have hu1_q : u1 = q * (Poly.X - Poly.const H3.m22) := by
      dsimp only [q]
      calc
        u1 = u1 * Poly.const 1 := by rw [show Poly.const (1 : K) = 1 from rfl, r_mul_one]
        _ = (u1 * Poly.const H3.m12) * Poly.const (finv H3.m12) := by
              rw [r_mul_assoc, Poly.const_mul_const, f_mul_inv hbne]
        _ = (u2 * (Poly.X - Poly.const H3.m22)) * Poly.const (finv H3.m12) := by rw [hu1_eq]
        _ = (u2 * Poly.const (finv H3.m12)) * (Poly.X - Poly.const H3.m22) := by ac_rfl
    have hu2_q : u2 = q * Poly.const H3.m12 := by
      dsimp only [q]
      rw [r_mul_assoc, Poly.const_mul_const, f_inv_mul hbne, show Poly.const (1 : K) = 1 from rfl, r_mul_one]
    -- Show q is monic of degree 1: q = X - (-q.c 0)!
    have hq_m : Poly.IsMonicDeg q 1 := by
      have hlin : Poly.IsMonicDeg (Poly.X - Poly.const H3.m22) 1 := Poly.IsMonicDeg.linear H3.m22
      have hu1_m' : Poly.IsMonicDeg ((Poly.X - Poly.const H3.m22) * q) (1 + 1) := by
        rw [Poly.mul_comm, ← hu1_q]; exact hu1_m
      exact isMonicDeg_of_mul_monic hlin hu1_m'
    have hq_lin : q = Poly.X - Poly.const (-q.c 0) := by
      apply Poly.ext; intro k
      cases k with
      | zero => change q.c 0 = 0 - (-q.c 0); rw [r_zero_sub, r_neg_neg]
      | succ s =>
        cases s with
        | zero => change q.c 1 = 1 - 0; rw [r_sub_zero]; exact hq_m.1
        | succ t => change q.c (t + 2) = 0 - 0; rw [r_sub_zero]; exact hq_m.2 (t + 2) (by omega)
    -- Substitute u1 = q*(X - H3.m22) and u2 = q*const(H3.m12) into hm11:
    -- f = q * ((X - H3.m22)*(X - H3.m11) - const(H3.m12 * H3.m21))!
    refine ⟨-q.c 0, (Poly.X - Poly.const H3.m22) * (Poly.X - Poly.const H3.m11) - Poly.const (H3.m12 * H3.m21), ?_⟩
    calc
      f = u1 * (Poly.X - Poly.const H3.m11) + u2 * -Poly.const H3.m21 := hm11.symm
      _ = q * (Poly.X - Poly.const H3.m22) * (Poly.X - Poly.const H3.m11) +
          q * Poly.const H3.m12 * -Poly.const H3.m21 := by rw [hu1_q, hu2_q]
      _ = q * ((Poly.X - Poly.const H3.m22) * (Poly.X - Poly.const H3.m11)) +
          q * -(Poly.const (H3.m12 * H3.m21)) := by
            rw [r_mul_assoc q (Poly.X - Poly.const H3.m22),
                r_mul_assoc q (Poly.const H3.m12),
                r_mul_neg (Poly.const H3.m12),
                Poly.const_mul_const]
      _ = q * ((Poly.X - Poly.const H3.m22) * (Poly.X - Poly.const H3.m11) - Poly.const (H3.m12 * H3.m21)) := by
            rw [← r_left_distrib]; rfl
      _ = (Poly.X - Poly.const (-q.c 0)) *
          ((Poly.X - Poly.const H3.m22) * (Poly.X - Poly.const H3.m11) - Poly.const (H3.m12 * H3.m21)) := by
            exact congrArg (fun P => P * _) hq_lin

/-- MAIN THEOREM D (Sharpness of QFP — Obstruction Over Non-QFP Fields):
    Over ANY field K (char K ≠ 2), if f ∈ K[t] is a monic cubic with NO linear factor in K[t]
    (such as f(t) = t³ - 2 over ℚ), then the zero-norm split quaternion polynomial
      C(t) = Φ⁻¹([[f(t), 0], [0, 0]]) ∈ S_K[t]
    satisfies BOTH ν(C) = 0 AND the conjugate annihilation condition c_3* · C = 0,
    YET has NO Definition-2 factorization C = c_3 (t - h_1)(t - h_2)(t - h_3) over S_K. -/
theorem sharpness_qfp_cubic_obstruction (f : Poly K) (hf : Poly.IsMonicDeg f 3)
    (hno_lin : ¬ ∃ (r : K) (Q : Poly K), f = (Poly.X - Poly.const r) * Q) :
    let C : Poly (SplitQuat K) := phiInvPoly (mkMat2Poly f 0 0 0)
    normPoly C = 0 ∧
    Poly.const (SplitQuat.conj (C.c 3)) * C = 0 ∧
    ¬ ∃ (h1 h2 h3 : SplitQuat K),
        C = Poly.const (C.c 3) * Poly.prodLinear [h1, h2, h3] := by
  intro C
  have hphiC : phiPoly C = mkMat2Poly f 0 0 0 := phiPoly_phiInvPoly _
  have hc3 : phi (C.c 3) = ⟨1, 0, 0, 0⟩ := by
    have hk := congrArg (fun M : Poly (Mat2 K) => M.c 3) hphiC
    change phi (C.c 3) = ⟨f.c 3, 0, 0, 0⟩ at hk
    rw [hf.1] at hk; exact hk
  refine ⟨?_, ?_, ?_⟩
  · rw [normPoly_eq_zero_iff, hphiC]
    unfold detPoly
    have h1 : m11Poly (mkMat2Poly f 0 0 0) = f := rfl
    have h2 : m12Poly (mkMat2Poly f 0 0 0) = 0 := rfl
    have h3 : m21Poly (mkMat2Poly f 0 0 0) = 0 := rfl
    have h4 : m22Poly (mkMat2Poly f 0 0 0) = 0 := rfl
    rw [h1, h2, h3, h4, r_mul_zero, r_mul_zero, r_sub_self]
  · apply phiPoly_injective
    rw [phiPoly_mul, phiPoly_const, phi_conj, hc3, hphiC]
    apply Poly.ext; intro k
    rw [Poly.const_mul_c, show (phiPoly (0 : Poly (SplitQuat K))).c k = 0 from phi_zero']
    change Mat2.adj (⟨1, 0, 0, 0⟩ : Mat2 K) * (⟨f.c k, 0, 0, 0⟩ : Mat2 K) = 0
    apply Mat2.ext
    · change (0 : K) * f.c k + -(0 : K) * 0 = 0; simp
    · change (0 : K) * 0 + -(0 : K) * 0 = 0; simp
    · change -(0 : K) * f.c k + 1 * 0 = 0; simp
    · change -(0 : K) * 0 + 1 * 0 = 0; simp
  · rintro ⟨h1, h2, h3, hfac⟩
    have hM := congrArg phiPoly hfac
    rw [hphiC, phiPoly_mul, phiPoly_const, hc3, phiPoly_prodLinear] at hM
    simp only [List.map_cons, List.map_nil] at hM
    have h11 := congrArg m11Poly hM
    have h12 := congrArg m12Poly hM
    rw [m11Poly_mul, m11Poly_const, m12Poly_const] at h11
    rw [m12Poly_mul, m11Poly_const, m12Poly_const] at h12
    change f = Poly.const 1 * m11Poly (Poly.prodLinear [phi h1, phi h2, phi h3]) +
               Poly.const 0 * m21Poly (Poly.prodLinear [phi h1, phi h2, phi h3]) at h11
    change 0 = Poly.const 1 * m12Poly (Poly.prodLinear [phi h1, phi h2, phi h3]) +
               Poly.const 0 * m22Poly (Poly.prodLinear [phi h1, phi h2, phi h3]) at h12
    rw [Poly.const_zero, r_zero_mul, r_add_zero, show Poly.const (1 : K) = 1 from rfl, r_one_mul] at h11 h12
    exact hno_lin (has_linear_factor_of_cubic_def2 f hf ⟨phi h1, phi h2, phi h3, h11.symm, h12.symm⟩)

end SharpnessQFP

end Form21756

-- Axiom verification on all main theorems:
#print axioms Form21756.normPoly_eq_zero_iff
#print axioms Form21756.row_peeling_exists
#print axioms Form21756.zero_norm_def2_factorization_iff
#print axioms Form21756.conjugate_annihilation_iff_right_ideal
#print axioms Form21756.zero_norm_def2_two_param_family
#print axioms Form21756.rank1_decomp_of_det_zero
#print axioms Form21756.zero_norm_sandwich_iff
#print axioms Form21756.zero_norm_universal_sandwich
#print axioms Form21756.no_mid_sandwich_t2_plus_1
#print axioms Form21756.dualQuat_zero_norm_iff
#print axioms Form21756.dualQuat_zero_norm_4n_family
#print axioms Form21756.sharpness_qfp_cubic_obstruction


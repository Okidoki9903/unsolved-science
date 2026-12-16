/-
  FORM-20857 (Part 3): Evolution Algebras — Question 11 (`q:fields`) & Conjecture 6 (`c:uniqueidemp`, n = 3)
  Reference: I. Kaygorodov, C. Martín González, A. Viruel,
             "Evolution algebras: a survey of results and a list of open problems", arXiv:2610.22248.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace EvolutionQ11

/-! ## Section 1: Field Interface and Basic Algebra -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

instance [Field K] : Zero K := ⟨Field.zero⟩
instance [Field K] : One K := ⟨Field.one⟩
instance [Field K] : Add K := ⟨Field.add⟩
instance [Field K] : Neg K := ⟨Field.neg⟩
instance [Field K] : Sub K := ⟨fun a b => Field.add a (Field.neg b)⟩
instance [Field K] : Mul K := ⟨Field.mul⟩
instance [Field K] : Div K := ⟨fun a b => Field.mul a (Field.inv b)⟩

instance [Field K] : Std.Associative (α := K) (· + ·) := ⟨Field.add_assoc⟩
instance [Field K] : Std.Commutative (α := K) (· + ·) := ⟨Field.add_comm⟩
instance [Field K] : Std.Associative (α := K) (· * ·) := ⟨Field.mul_assoc⟩
instance [Field K] : Std.Commutative (α := K) (· * ·) := ⟨Field.mul_comm⟩

def ofNatF {K : Type u} [Field K] : Nat → K
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

instance [Field K] (n : Nat) : OfNat K n := ⟨ofNatF n⟩

def fpow {K : Type u} [Field K] (a : K) : Nat → K
  | 0 => 1
  | n + 1 => fpow a n * a

instance [Field K] : HPow K Nat K := ⟨fpow⟩

class CharNe2 (K : Type u) [Field K] : Prop where
  two_ne_zero : (2 : K) ≠ 0

class CharNe3 (K : Type u) [Field K] : Prop where
  three_ne_zero : (3 : K) ≠ 0

section FieldLemmas
variable {K : Type u} [Field K]

theorem f_add_assoc (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem f_add_comm (a b : K) : a + b = b + a := Field.add_comm a b
theorem f_zero_add (a : K) : 0 + a = a := Field.zero_add a
theorem f_add_zero (a : K) : a + 0 = a := by rw [f_add_comm, f_zero_add]
theorem f_add_neg (a : K) : a + (-a) = 0 := Field.add_neg a
theorem f_neg_add (a : K) : (-a) + a = 0 := by rw [f_add_comm, f_add_neg]
theorem f_sub_eq (a b : K) : a - b = a + (-b) := rfl
theorem f_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem f_mul_comm (a b : K) : a * b = b * a := Field.mul_comm a b
theorem f_one_mul (a : K) : 1 * a = a := Field.one_mul a
theorem f_mul_one (a : K) : a * 1 = a := by rw [f_mul_comm, f_one_mul]
theorem f_left_distrib (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem f_right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]
theorem f_one_ne_zero : (1 : K) ≠ 0 := Field.one_ne_zero
theorem f_mul_inv (a : K) (h : a ≠ 0) : a * Field.inv a = 1 := Field.mul_inv_cancel a h
theorem f_inv_mul (a : K) (h : a ≠ 0) : Field.inv a * a = 1 := by rw [f_mul_comm, f_mul_inv a h]
theorem f_div_eq (a b : K) : a / b = a * Field.inv b := rfl

theorem f_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← f_add_assoc, ← f_add_assoc, f_neg_add, f_zero_add, f_zero_add] at h1
  exact h1

theorem f_add_right_cancel {a b c : K} (h : b + a = c + a) : b = c := by
  rw [f_add_comm b a, f_add_comm c a] at h
  exact f_add_left_cancel h

theorem f_neg_unique {a b : K} (h : a + b = 0) : b = -a := by
  apply f_add_left_cancel (a := a)
  rw [h, f_add_neg]

theorem f_neg_zero : -(0 : K) = 0 := (f_neg_unique (f_zero_add 0)).symm

theorem f_neg_neg (a : K) : -(-a) = a := (f_neg_unique (f_neg_add a)).symm

theorem f_neg_add_rev (a b : K) : -(a + b) = (-a) + (-b) := by
  symm; apply f_neg_unique
  calc (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
        rw [f_add_assoc, ← f_add_assoc b (-a), f_add_comm b (-a), f_add_assoc (-a) b, ← f_add_assoc]
    _ = 0 + 0 := by rw [f_add_neg, f_add_neg]
    _ = 0 := f_zero_add 0

theorem f_sub_self (a : K) : a - a = 0 := f_add_neg a

theorem f_sub_eq_zero {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a + (-b)) + b = 0 + b := congrArg (fun x => x + b) h
    rw [f_add_assoc, f_neg_add, f_add_zero, f_zero_add] at h1
    exact h1
  · intro h; subst h; exact f_sub_self a

theorem f_mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← f_left_distrib, f_zero_add, f_add_zero]
  exact f_add_left_cancel h

theorem f_zero_mul (a : K) : 0 * a = 0 := by rw [f_mul_comm, f_mul_zero]

theorem f_mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply f_neg_unique
  rw [← f_left_distrib, f_add_neg, f_mul_zero]

theorem f_neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [f_mul_comm, f_mul_neg, f_mul_comm]

theorem f_neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

theorem f_left_distrib_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [f_sub_eq, f_left_distrib, f_mul_neg, ← f_sub_eq]

theorem f_right_distrib_sub (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [f_sub_eq, f_right_distrib, f_neg_mul, ← f_sub_eq]

theorem f_mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : Field.inv a * (a * b) = Field.inv a * 0 := congrArg (fun x => Field.inv a * x) h
    rw [← f_mul_assoc, f_inv_mul a ha, f_one_mul, f_mul_zero] at h1
    exact h1

theorem f_mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases f_mul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem f_mul_left_cancel {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : Field.inv a * (a * b) = Field.inv a * (a * c) := congrArg (fun x => Field.inv a * x) h
  rw [← f_mul_assoc, ← f_mul_assoc, f_inv_mul a ha, f_one_mul, f_one_mul] at h1
  exact h1

theorem f_mul_right_cancel {a b c : K} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  rw [f_mul_comm b a, f_mul_comm c a] at h
  exact f_mul_left_cancel ha h

theorem f_div_mul_cancel (a b : K) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [f_div_eq, f_mul_assoc, f_inv_mul b hb, f_mul_one]

theorem f_mul_div_cancel (a b : K) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [f_mul_comm, f_div_mul_cancel a b hb]

theorem f_inv_ne_zero {a : K} (ha : a ≠ 0) : Field.inv a ≠ 0 := by
  intro h
  have h1 := f_mul_inv a ha
  rw [h, f_mul_zero] at h1
  exact f_one_ne_zero h1.symm

theorem f_div_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 :=
  f_mul_ne_zero ha (f_inv_ne_zero hb)

theorem f_eq_of_neg_eq {a b : K} (h : -a = -b) : a = b := by
  have := congrArg (fun x => -x) h
  rw [f_neg_neg, f_neg_neg] at this
  exact this

theorem f_neg_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun x => -x) h
  rw [f_neg_neg, f_neg_zero] at this
  exact this

theorem f_pow_zero (a : K) : a ^ 0 = 1 := rfl
theorem f_pow_one (a : K) : a ^ 1 = a := f_one_mul a
theorem f_pow_succ (a : K) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem f_pow_two (a : K) : a ^ 2 = a * a := by rw [f_pow_succ, f_pow_one]
theorem f_pow_three (a : K) : a ^ 3 = a * a * a := by rw [f_pow_succ, f_pow_two]
theorem f_pow_ne_zero {a : K} (ha : a ≠ 0) : ∀ n : Nat, a ^ n ≠ 0
  | 0 => f_one_ne_zero
  | n + 1 => f_mul_ne_zero (f_pow_ne_zero ha n) ha

theorem f_two_eq : (2 : K) = 1 + 1 := rfl
theorem f_three_eq : (3 : K) = (1 + 1) + 1 := rfl
theorem f_two_mul (a : K) : (2 : K) * a = a + a := by
  rw [f_two_eq, f_right_distrib, f_one_mul]
theorem f_three_mul (a : K) : (3 : K) * a = a + a + a := by
  rw [f_three_eq, f_right_distrib, f_right_distrib, f_one_mul]

end FieldLemmas

/-! ## Section 2: Evolution Algebras, Perfection, Idempotents, and `InF2` / `InF3` -/

/-- A 2-dimensional evolution algebra specified by its structure matrix `M`
    (so `e_i^2 = ∑_j M i j * e_j`, and `x` is an idempotent iff `M^T x^(2) = x`). -/
structure EvoAlg2 (K : Type u) [Field K] where
  m00 : K
  m01 : K
  m10 : K
  m11 : K

def EvoAlg2.det {K : Type u} [Field K] (A : EvoAlg2 K) : K :=
  A.m00 * A.m11 - A.m01 * A.m10

def EvoAlg2.IsPerfect {K : Type u} [Field K] (A : EvoAlg2 K) : Prop :=
  A.det ≠ 0

def EvoAlg2.IsIdemp {K : Type u} [Field K] (A : EvoAlg2 K) (x0 x1 : K) : Prop :=
  A.m00 * (x0 * x0) + A.m10 * (x1 * x1) = x0 ∧
  A.m01 * (x0 * x0) + A.m11 * (x1 * x1) = x1

def EvoAlg2.HasNonzeroIdemp {K : Type u} [Field K] (A : EvoAlg2 K) : Prop :=
  ∃ x0 x1 : K, (x0 ≠ 0 ∨ x1 ≠ 0) ∧ A.IsIdemp x0 x1

/-- A 3-dimensional evolution algebra specified by its structure matrix `M`
    (so `e_i^2 = ∑_j M i j * e_j`, and `x` is an idempotent iff `M^T x^(2) = x`). -/
structure EvoAlg3 (K : Type u) [Field K] where
  m00 : K
  m01 : K
  m02 : K
  m10 : K
  m11 : K
  m12 : K
  m20 : K
  m21 : K
  m22 : K

def EvoAlg3.det {K : Type u} [Field K] (A : EvoAlg3 K) : K :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21)
  - A.m01 * (A.m10 * A.m22 - A.m12 * A.m20)
  + A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

def EvoAlg3.IsPerfect {K : Type u} [Field K] (A : EvoAlg3 K) : Prop :=
  A.det ≠ 0

def EvoAlg3.IsIdemp {K : Type u} [Field K] (A : EvoAlg3 K) (x0 x1 x2 : K) : Prop :=
  A.m00 * (x0 * x0) + A.m10 * (x1 * x1) + A.m20 * (x2 * x2) = x0 ∧
  A.m01 * (x0 * x0) + A.m11 * (x1 * x1) + A.m21 * (x2 * x2) = x1 ∧
  A.m02 * (x0 * x0) + A.m12 * (x1 * x1) + A.m22 * (x2 * x2) = x2

def EvoAlg3.HasNonzeroIdemp {K : Type u} [Field K] (A : EvoAlg3 K) : Prop :=
  ∃ x0 x1 x2 : K, (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) ∧ A.IsIdemp x0 x1 x2

/-- The class `F_2`: fields over which every 2D perfect evolution algebra has a non-zero idempotent. -/
def InF2 (K : Type u) [Field K] : Prop :=
  ∀ A : EvoAlg2 K, A.IsPerfect → A.HasNonzeroIdemp

/-- The class `F_3`: fields over which every 3D perfect evolution algebra has a non-zero idempotent. -/
def InF3 (K : Type u) [Field K] : Prop :=
  ∀ A : EvoAlg3 K, A.IsPerfect → A.HasNonzeroIdemp

/-! ### Cardano's Formula and `InF2` -/

section CardanoAndF2
variable {K : Type u} [Field K]

/-- Every depressed cubic `y^3 + p*y + q = 0` has a root when `char ≠ 2, 3` and `K` has square & cube roots. -/
theorem depressed_cubic_root [CharNe2 K] [CharNe3 K]
    (hsqrt : ∀ a : K, ∃ r : K, r * r = a)
    (hcbrt : ∀ a : K, ∃ r : K, r * r * r = a)
    (p q : K) : ∃ y : K, y * y * y + p * y + q = 0 := by
  by_cases hp : p = 0
  · subst hp
    obtain ⟨y, hy⟩ := hcbrt (-q)
    refine ⟨y, ?_⟩
    rw [hy, f_zero_mul, f_add_zero, f_neg_add]
  · have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
    have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
    have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
    have h27 : (3 : K) * (3 : K) * (3 : K) ≠ 0 := f_mul_ne_zero (f_mul_ne_zero h3 h3) h3
    let disc : K := (q * q) / ((2 : K) * (2 : K)) + (p * p * p) / ((3 : K) * (3 : K) * (3 : K))
    obtain ⟨Δ, hΔ⟩ := hsqrt disc
    let w1 : K := -(q / (2 : K)) + Δ
    let w2 : K := -(q / (2 : K)) - Δ
    have hw_prod : w1 * w2 = -(p * p * p / ((3 : K) * (3 : K) * (3 : K))) := by
      have hsq : (-(q / (2 : K)) + Δ) * (-(q / (2 : K)) - Δ)
                 = (q / (2 : K)) * (q / (2 : K)) - Δ * Δ := by
        rw [f_sub_eq, f_left_distrib, f_right_distrib, f_right_distrib]
        rw [f_neg_mul_neg, f_mul_neg, f_neg_mul, f_mul_neg, f_neg_neg, f_mul_comm Δ (q / 2)]
        rw [f_add_assoc, ← f_add_assoc (-(q / 2 * Δ)), f_neg_add, f_zero_add, f_sub_eq, f_mul_neg]
      change (-(q / (2 : K)) + Δ) * (-(q / (2 : K)) - Δ) = _
      rw [hsq, hΔ]
      have hq2 : (q / (2 : K)) * (q / (2 : K)) = (q * q) / ((2 : K) * (2 : K)) := by
        apply f_mul_right_cancel h4
        rw [f_div_mul_cancel _ _ h4]
        calc (q / 2 * (q / 2)) * (2 * 2)
            = ((q / 2) * 2) * ((q / 2) * 2) := by ac_rfl
          _ = q * q := by rw [f_div_mul_cancel q 2 h2]
      rw [hq2, f_sub_eq, f_neg_add_rev, ← f_add_assoc, f_add_neg, f_zero_add]
    have hw1_ne : w1 ≠ 0 := by
      intro hw1
      rw [hw1, f_zero_mul] at hw_prod
      have hnum : p * p * p / ((3 : K) * (3 : K) * (3 : K)) = 0 := by
        apply f_eq_of_neg_eq; rw [f_neg_zero]; exact hw_prod.symm
      exact f_div_ne_zero (f_mul_ne_zero (f_mul_ne_zero hp hp) hp) h27 hnum
    obtain ⟨u, hu⟩ := hcbrt w1
    have hu_ne : u ≠ 0 := by
      intro h; rw [h, f_zero_mul, f_zero_mul] at hu; exact hw1_ne hu.symm
    have h3u : (3 : K) * u ≠ 0 := f_mul_ne_zero h3 hu_ne
    let y : K := u - p / ((3 : K) * u)
    refine ⟨y, ?_⟩
    -- Prove y^3 + p*y + q = 0 using u^3 = w1 and -(p/(3u))^3 = w2!
    let v : K := p / ((3 : K) * u)
    have hv_mul : (3 : K) * u * v = p := f_mul_div_cancel p ((3 : K) * u) h3u
    have hv3 : v * v * v = -w2 := by
      apply f_mul_left_cancel hw1_ne
      rw [f_mul_neg, hw_prod, f_neg_neg]
      rw [← hu]
      apply f_mul_right_cancel h27
      rw [f_div_mul_cancel _ _ h27]
      calc (u * u * u) * (v * v * v) * ((3 : K) * 3 * 3)
          = ((3 : K) * u * v) * ((3 : K) * u * v) * ((3 : K) * u * v) := by ac_rfl
        _ = p * p * p := by rw [hv_mul]
    have hsum_w : w1 + w2 = -q := by
      change (-(q / 2) + Δ) + (-(q / 2) - Δ) = -q
      rw [f_sub_eq]
      calc (-(q / 2) + Δ) + (-(q / 2) + -Δ)
          = (-(q / 2) + -(q / 2)) + (Δ + -Δ) := by ac_rfl
        _ = -(q / 2 + q / 2) + 0 := by rw [← f_neg_add_rev, f_add_neg]
        _ = -q := by rw [f_add_zero, ← f_two_mul, f_mul_div_cancel q 2 h2]
    have hexpand : (u - v) * (u - v) * (u - v)
        = (u * u * u - v * v * v) - ((3 : K) * u * v) * (u - v) := by
      apply f_add_right_cancel (a := ((3 : K) * u * v) * (u - v))
      rw [f_sub_eq (u * u * u - v * v * v), f_add_assoc, f_neg_add, f_add_zero]
      have h1 : (u - v) * (u - v) = u * u + -(u * v) + -(u * v) + v * v := by
        rw [f_sub_eq, f_left_distrib, f_right_distrib, f_right_distrib,
            f_mul_neg, f_neg_mul, f_neg_mul_neg, f_mul_comm v u]
        ac_rfl
      rw [h1, f_sub_eq u v, f_left_distrib, f_left_distrib,
          f_right_distrib, f_right_distrib, f_right_distrib,
          f_right_distrib, f_right_distrib, f_right_distrib,
          f_three_mul, f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
      repeat rw [f_mul_neg]
      repeat rw [f_neg_mul]
      repeat rw [f_neg_neg]
      rw [f_right_distrib, f_right_distrib, f_neg_add_rev, f_neg_add_rev]
      have h_uv_u : u * v * u = u * u * v := by ac_rfl
      have h_vv_u : v * v * u = u * v * v := by ac_rfl
      rw [h_uv_u, h_vv_u]
      generalize u * u * u = A
      generalize u * u * v = B
      generalize u * v * v = C
      generalize v * v * v = D
      rw [f_sub_eq]
      calc A + -B + -B + C + (-B + C + C + -D) + (B + B + B + (-C + -C + -C))
          = (A + -D) + ((-B + B) + (-B + B) + (-B + B)) + ((C + -C) + (C + -C) + (C + -C)) := by ac_rfl
        _ = A + -D := by simp only [f_neg_add, f_add_neg, f_add_zero]
    change (u - v) * (u - v) * (u - v) + p * (u - v) + q = 0
    rw [hexpand, hv_mul, f_sub_eq (u * u * u - v * v * v)]
    rw [f_add_assoc (u * u * u - v * v * v) (-(p * (u - v))) (p * (u - v)), f_neg_add, f_add_zero]
    rw [hu, hv3, f_sub_eq, f_neg_neg, hsum_w, f_neg_add]

/-- Every monic cubic `x^3 + a*x^2 + b*x + c = 0` has a root in `K` when `char ≠ 2, 3` and `K` has square & cube roots. -/
theorem monic_cubic_root [CharNe2 K] [CharNe3 K]
    (hsqrt : ∀ a : K, ∃ r : K, r * r = a)
    (hcbrt : ∀ a : K, ∃ r : K, r * r * r = a)
    (a b c : K) : ∃ x : K, x * x * x + a * (x * x) + b * x + c = 0 := by
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  let s : K := a / (3 : K)
  have h3s : (3 : K) * s = a := f_mul_div_cancel a 3 h3
  let p : K := b - (3 : K) * (s * s)
  let q : K := c - b * s + (2 : K) * (s * s * s)
  obtain ⟨y, hy⟩ := depressed_cubic_root hsqrt hcbrt p q
  refine ⟨y - s, ?_⟩
  -- Verify (y - s)^3 + 3s*(y - s)^2 + b*(y - s) + c = y^3 + (b - 3s^2)*y + (c - b*s + 2s^3)
  have hid : (y - s) * (y - s) * (y - s) + ((3 : K) * s) * ((y - s) * (y - s)) + b * (y - s) + c
      = y * y * y + (b - (3 : K) * (s * s)) * y + (c - b * s + (2 : K) * (s * s * s)) := by
    have hys2 : (y - s) * (y - s) = y * y + -(y * s) + -(y * s) + s * s := by
      rw [f_sub_eq, f_left_distrib, f_right_distrib, f_right_distrib,
          f_mul_neg, f_neg_mul, f_neg_mul_neg, f_mul_comm s y]
      ac_rfl
    -- Notice (y-s)^3 + 3s(y-s)^2 = (y-s)^2 * ((y-s) + 3s) = (y-s)^2 * (y + 2s)!
    have hfac : (y - s) * (y - s) * (y - s) + ((3 : K) * s) * ((y - s) * (y - s))
        = ((y - s) * (y - s)) * (y + (2 : K) * s) := by
      rw [f_mul_comm ((3 : K) * s) ((y - s) * (y - s)), ← f_left_distrib]
      congr 1
      rw [f_sub_eq, f_add_assoc, f_three_mul, f_two_mul,
          ← f_add_assoc (-s), ← f_add_assoc (-s), f_neg_add, f_zero_add]
    rw [hfac, hys2]
    -- Expand (y^2 - 2ys + s^2)*(y + 2s) = y^3 - 3*s^2*y + 2*s^3!
    have hprod : (y * y + -(y * s) + -(y * s) + s * s) * (y + (2 : K) * s)
        = y * y * y - (3 : K) * (s * s) * y + (2 : K) * (s * s * s) := by
      rw [f_left_distrib, f_right_distrib, f_right_distrib, f_right_distrib,
          f_two_mul, f_left_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
      repeat rw [f_neg_mul]
      have h1 : y * y * s = y * s * y := by ac_rfl
      have h2 : y * s * s = s * s * y := by ac_rfl
      rw [h1, h2, f_three_mul, f_right_distrib, f_right_distrib]
      generalize y * y * y = Y3
      generalize y * s * y = Y2S
      generalize s * s * y = YS2
      generalize s * s * s = S3
      rw [f_sub_eq, f_neg_add_rev, f_neg_add_rev, f_two_mul]
      calc Y3 + -Y2S + -Y2S + YS2 + ((Y2S + -YS2 + -YS2 + S3) + (Y2S + -YS2 + -YS2 + S3))
          = (Y3 + (-YS2 + -YS2 + -YS2) + (S3 + S3)) + ((-Y2S + Y2S) + (-Y2S + Y2S) + (YS2 + -YS2)) := by ac_rfl
        _ = Y3 + (-YS2 + -YS2 + -YS2) + (S3 + S3) := by simp only [f_neg_add, f_add_neg, f_add_zero]
    rw [hprod, f_left_distrib_sub, f_right_distrib_sub]
    generalize y * y * y = Y3
    generalize (3 : K) * (s * s) * y = T1
    generalize (2 : K) * (s * s * s) = T2
    generalize b * y = BY
    generalize b * s = BS
    repeat rw [f_sub_eq]
    ac_rfl
  rw [← h3s, hid]
  exact hy

/-- Every 2-dimensional perfect evolution algebra over `K` has a non-zero idempotent
    provided every monic cubic polynomial over `K` has a root in `K`. -/
theorem inF2_of_monic_cubic_roots
    (hcubic : ∀ a b c : K, ∃ x : K, x * x * x + a * (x * x) + b * x + c = 0) :
    InF2 K := by
  intro A hperf
  -- Work with M^T x^(2) = x:
  -- eq0: m00 * x0^2 + m10 * x1^2 = x0
  -- eq1: m01 * x0^2 + m11 * x1^2 = x1
  -- Case 1: m10 = 0
  by_cases hm10 : A.m10 = 0
  · have hm00 : A.m00 ≠ 0 := by
      intro h0
      apply hperf
      unfold EvoAlg2.det
      rw [h0, hm10, f_zero_mul, f_mul_zero, f_sub_self]
    have hm11 : A.m11 ≠ 0 := by
      intro h0
      apply hperf
      unfold EvoAlg2.det
      rw [h0, hm10, f_mul_zero, f_mul_zero, f_sub_self]
    refine ⟨0, Field.inv A.m11, Or.inr (f_inv_ne_zero hm11), ?_, ?_⟩
    · rw [f_zero_mul, f_mul_zero, hm10, f_zero_mul, f_zero_add]
    · rw [f_zero_mul, f_mul_zero, f_zero_add, ← f_mul_assoc, f_mul_inv A.m11 hm11, f_one_mul]
  · -- Case 2: m01 = 0
    by_cases hm01 : A.m01 = 0
    · have hm00 : A.m00 ≠ 0 := by
        intro h0; apply hperf; unfold EvoAlg2.det
        rw [h0, hm01, f_zero_mul, f_zero_mul, f_sub_self]
      refine ⟨Field.inv A.m00, 0, Or.inl (f_inv_ne_zero hm00), ?_, ?_⟩
      · rw [f_zero_mul, f_mul_zero, f_add_zero, ← f_mul_assoc, f_mul_inv A.m00 hm00, f_one_mul]
      · rw [hm01, f_zero_mul, f_zero_mul, f_mul_zero, f_zero_add]
    · -- Case 3: m10 ≠ 0 and m01 ≠ 0
      -- Eliminate x1^2 from eq0: x1^2 = (x0 - m00 * x0^2) / m10
      -- Substitute into eq1: x1 = m01 * x0^2 + m11 * (x0 - m00 * x0^2) / m10
      --                        = (m11 / m10) * x0 + ((m01 * m10 - m11 * m00) / m10) * x0^2
      --                        = (m11 / m10) * x0 - (det / m10) * x0^2!
      -- Let p = m11 / m10, q = -det / m10 (note q ≠ 0 since det ≠ 0!).
      -- Then x1 = p * x0 + q * x0^2 = x0 * (p + q * x0).
      -- Plugging back into eq0: m00 * x0^2 + m10 * x0^2 * (p + q * x0)^2 = x0.
      -- Dividing by x0 (for x0 ≠ 0):
      --   m10 * q^2 * x0^3 + 2 * m10 * p * q * x0^2 + (m00 + m10 * p^2) * x0 - 1 = 0!
      let d : K := A.det
      have hd : d ≠ 0 := hperf
      let p : K := A.m11 / A.m10
      let q : K := -d / A.m10
      have hq : q ≠ 0 := f_div_ne_zero (f_neg_ne_zero hd) hm10
      have hlead : A.m10 * (q * q) ≠ 0 := f_mul_ne_zero hm10 (f_mul_ne_zero hq hq)
      let c2 : K := (A.m10 * ((p * q) + (p * q))) / (A.m10 * (q * q))
      let c1 : K := (A.m00 + A.m10 * (p * p)) / (A.m10 * (q * q))
      let c0 : K := -(1 : K) / (A.m10 * (q * q))
      obtain ⟨x0, hx0⟩ := hcubic c2 c1 c0
      have hx0_ne : x0 ≠ 0 := by
        intro h0
        rw [h0, f_zero_mul, f_zero_mul, f_mul_zero, f_mul_zero,
            f_zero_add, f_zero_add, f_zero_add] at hx0
        exact f_div_ne_zero (f_neg_ne_zero f_one_ne_zero) hlead hx0
      -- Multiply hx0 by A.m10 * (q * q):
      have hpoly : (A.m10 * (q * q)) * (x0 * x0 * x0)
          + (A.m10 * (p * q + p * q)) * (x0 * x0)
          + (A.m00 + A.m10 * (p * p)) * x0 + -(1 : K) = 0 := by
        have hmul := congrArg (fun z => (A.m10 * (q * q)) * z) hx0
        rw [f_mul_zero] at hmul
        rw [f_left_distrib, f_left_distrib, f_left_distrib] at hmul
        have h_c2 : (A.m10 * (q * q)) * (c2 * (x0 * x0)) = (A.m10 * (p * q + p * q)) * (x0 * x0) := by
          rw [← f_mul_assoc, f_mul_div_cancel _ _ hlead]
        have h_c1 : (A.m10 * (q * q)) * (c1 * x0) = (A.m00 + A.m10 * (p * p)) * x0 := by
          rw [← f_mul_assoc, f_mul_div_cancel _ _ hlead]
        have h_c0 : (A.m10 * (q * q)) * c0 = -(1 : K) := f_mul_div_cancel _ _ hlead
        rw [h_c2, h_c1, h_c0] at hmul
        exact hmul
      let x1 : K := p * x0 + q * (x0 * x0)
      have heq0 : A.m00 * (x0 * x0) + A.m10 * (x1 * x1) = x0 := by
        -- Show A.m00 * x0^2 + A.m10 * x1^2 - x0 = x0 * hpoly_lhs = 0
        apply f_sub_eq_zero.mp
        have hx1sq : x1 * x1 = (p * p) * (x0 * x0) + (p * q + p * q) * (x0 * x0 * x0)
            + (q * q) * (x0 * x0 * x0 * x0) := by
          change (p * x0 + q * (x0 * x0)) * (p * x0 + q * (x0 * x0)) = _
          rw [f_left_distrib, f_right_distrib, f_right_distrib]
          have t1 : (p * x0) * (p * x0) = (p * p) * (x0 * x0) := by
            rw [f_mul_assoc, ← f_mul_assoc x0 p x0, f_mul_comm x0 p, f_mul_assoc p x0 x0, ← f_mul_assoc]
          have t2 : (q * (x0 * x0)) * (p * x0) = (p * q) * (x0 * x0 * x0) := by
            rw [f_mul_comm (q * (x0 * x0)) (p * x0), f_mul_assoc, ← f_mul_assoc x0 q,
                f_mul_comm x0 q, f_mul_assoc q x0 (x0 * x0), ← f_mul_assoc p q, f_mul_assoc x0 x0 x0]
          have t3 : (p * x0) * (q * (x0 * x0)) = (p * q) * (x0 * x0 * x0) := by
            rw [f_mul_assoc, ← f_mul_assoc x0 q, f_mul_comm x0 q,
                f_mul_assoc q x0 (x0 * x0), ← f_mul_assoc p q, f_mul_assoc x0 x0 x0]
          have t4 : (q * (x0 * x0)) * (q * (x0 * x0)) = (q * q) * (x0 * x0 * x0 * x0) := by
            rw [f_mul_assoc, ← f_mul_assoc (x0 * x0) q, f_mul_comm (x0 * x0) q,
                f_mul_assoc q (x0 * x0) (x0 * x0), ← f_mul_assoc q q, ← f_mul_assoc (x0 * x0) x0 x0]
          rw [t1, t2, t3, t4, f_right_distrib, f_add_assoc ((p * p) * (x0 * x0))]
          rw [← f_add_assoc ((p * q) * (x0 * x0 * x0)) ((p * q) * (x0 * x0 * x0)),
              ← f_add_assoc ((p * p) * (x0 * x0))]
        have hfac : A.m00 * (x0 * x0) + A.m10 * (x1 * x1) - x0
            = x0 * ((A.m10 * (q * q)) * (x0 * x0 * x0)
                    + (A.m10 * (p * q + p * q)) * (x0 * x0)
                    + (A.m00 + A.m10 * (p * p)) * x0 + -(1 : K)) := by
          rw [hx1sq, f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib]
          rw [f_right_distrib, f_left_distrib, f_sub_eq, f_mul_neg, f_mul_one]
          have a1 : x0 * ((A.m10 * (q * q)) * (x0 * x0 * x0))
              = A.m10 * ((q * q) * (x0 * x0 * x0 * x0)) := by ac_rfl
          have a2 : x0 * ((A.m10 * (p * q + p * q)) * (x0 * x0))
              = A.m10 * ((p * q + p * q) * (x0 * x0 * x0)) := by ac_rfl
          have a3 : x0 * ((A.m00 + A.m10 * (p * p)) * x0)
              = A.m00 * (x0 * x0) + A.m10 * ((p * p) * (x0 * x0)) := by
            rw [f_right_distrib, f_left_distrib]
            congr 1 <;> ac_rfl
          rw [a1, a2, a3, f_right_distrib (p * q) (p * q), f_left_distrib A.m10]
          ac_rfl
        rw [hfac, hpoly, f_mul_zero]
      have heq1 : A.m01 * (x0 * x0) + A.m11 * (x1 * x1) = x1 := by
        -- From heq0: A.m10 * (x1 * x1) = x0 - A.m00 * (x0 * x0)
        have hx1sq_eq : A.m10 * (x1 * x1) = x0 - A.m00 * (x0 * x0) := by
          apply f_add_left_cancel (a := A.m00 * (x0 * x0))
          rw [heq0, f_sub_eq, f_add_comm x0, ← f_add_assoc, f_add_neg, f_zero_add]
        apply f_mul_left_cancel hm10
        rw [f_left_distrib, f_mul_comm A.m10 (A.m11 * (x1 * x1)), f_mul_assoc A.m11 (x1 * x1) A.m10,
            f_mul_comm (x1 * x1) A.m10, hx1sq_eq, f_left_distrib_sub]
        -- LHS = m10 * (m01 * x0^2) + (m11 * x0 - m11 * (m00 * x0^2))
        -- RHS = m10 * x1 = m10 * (p * x0 + q * x0^2) = m11 * x0 + (-d) * x0^2
        have hrhs : A.m10 * x1 = A.m11 * x0 + (-d) * (x0 * x0) := by
          change A.m10 * (p * x0 + q * (x0 * x0)) = _
          rw [f_left_distrib, ← f_mul_assoc, ← f_mul_assoc,
              f_mul_div_cancel A.m11 A.m10 hm10, f_mul_div_cancel (-d) A.m10 hm10]
        rw [hrhs]
        -- Show m10 * (m01 * x0^2) + (m11 * x0 - m11 * (m00 * x0^2)) = m11 * x0 + (-d) * x0^2
        have hdet : (-d) * (x0 * x0) = A.m10 * (A.m01 * (x0 * x0)) - A.m11 * (A.m00 * (x0 * x0)) := by
          change (-(A.m00 * A.m11 - A.m01 * A.m10)) * (x0 * x0) = _
          rw [f_sub_eq, f_neg_add_rev, f_neg_neg, f_right_distrib, f_neg_mul,
              f_mul_comm A.m01 A.m10, f_mul_comm A.m00 A.m11, f_mul_assoc, f_mul_assoc,
              f_add_comm, ← f_sub_eq]
        rw [hdet, f_sub_eq, f_sub_eq, ← f_add_assoc,
            f_add_comm (A.m10 * (A.m01 * (x0 * x0))) (A.m11 * x0), f_add_assoc]
      exact ⟨x0, x1, Or.inl hx0_ne, heq0, heq1⟩

/-- If `t ≠ 0` has no cube root in `K`, then `K ∉ F_2`. -/
theorem not_inF2_of_no_cbrt (t : K) (ht : t ≠ 0) (hnocbrt : ∀ x : K, x * x * x ≠ t) :
    ¬ InF2 K := by
  intro hF2
  -- Evolution algebra e0^2 = e1, e1^2 = t⁻¹ e0:
  -- m00 = 0, m01 = 1, m10 = t⁻¹, m11 = 0
  let A : EvoAlg2 K := ⟨0, 1, Field.inv t, 0⟩
  have hperf : A.IsPerfect := by
    unfold EvoAlg2.IsPerfect EvoAlg2.det
    show (0 : K) * 0 - 1 * Field.inv t ≠ 0
    rw [f_zero_mul, f_one_mul, f_sub_eq, f_zero_add]
    exact f_neg_ne_zero (f_inv_ne_zero ht)
  obtain ⟨x0, x1, hnz, heq0, heq1⟩ := hF2 A hperf
  -- heq0: 0 * x0^2 + t⁻¹ * x1^2 = x0  =>  t⁻¹ * x1^2 = x0
  -- heq1: 1 * x0^2 + 0 * x1^2 = x1    =>  x0^2 = x1
  rw [f_zero_mul, f_zero_add] at heq0
  rw [f_one_mul, f_zero_mul, f_add_zero] at heq1
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    rw [h0, f_zero_mul] at heq1
    cases hnz with
    | inl h => exact h h0
    | inr h => exact h heq1.symm
  -- Substitute x1 = x0^2 into heq0: t⁻¹ * (x0^2 * x0^2) = x0
  rw [← heq1] at heq0
  have h4 : (x0 * x0) * (x0 * x0) = t * x0 := by
    have := congrArg (fun z => t * z) heq0
    rw [← f_mul_assoc, f_mul_inv t ht, f_one_mul] at this
    exact this
  have h3 : (x0 * x0 * x0) * x0 = t * x0 := by
    rw [← f_mul_assoc (x0 * x0) x0 x0] at h4
    exact h4
  exact hnocbrt x0 (f_mul_right_cancel hx0_ne h3)

end CardanoAndF2

/-! ## Section 3: The 3D Z_3-Circulant Perturbation Family `A_3(t)` -/

section Circulant3D
set_option linter.unusedSectionVars false
variable {K : Type u} [Field K] [CharNe2 K] [CharNe3 K]

/-- Structure matrix `M_3(t)` with `(M_3(t))^T = F * D_t⁻¹ * F⁻¹`, where
    `D_t = [[1, 0, 0], [t, 2, 0], [0, 0, 9/4]]` and `ω^2 + ω + 1 = 0`. -/
def evo3Circ (ω t : K) : EvoAlg3 K :=
  let c3 : K := (3 : K)
  let c6 : K := (2 : K) * c3
  let c27 : K := c3 * c3 * c3
  let c54 : K := (2 : K) * c27
  let c35 : K := (35 : K)
  let c5 : K := (5 : K)
  -- M^T entries:
  -- row 0: (35/54 - t/6,      -t/6 - ω/54 + 1/6,     -t/6 + ω/54 + 5/27)
  -- row 1: (-t*ω/6 + ω/54 + 5/27, -t*ω/6 + 35/54,    -t*ω/6 - ω/54 + 1/6)
  -- row 2: (t*ω/6 + t/6 - ω/54 + 1/6, t*ω/6 + t/6 + ω/54 + 5/27, t*ω/6 + t/6 + 35/54)
  -- Remember EvoAlg3 stores M, and IsIdemp uses M^T (so m_ji is row i, col j of M^T)!
  let a00 := c35 / c54 - t / c6
  let a01 := -(t / c6) - ω / c54 + (1 : K) / c6
  let a02 := -(t / c6) + ω / c54 + c5 / c27
  let a10 := -(t * ω / c6) + ω / c54 + c5 / c27
  let a11 := -(t * ω / c6) + c35 / c54
  let a12 := -(t * ω / c6) - ω / c54 + (1 : K) / c6
  let a20 := t * ω / c6 + t / c6 - ω / c54 + (1 : K) / c6
  let a21 := t * ω / c6 + t / c6 + ω / c54 + c5 / c27
  let a22 := t * ω / c6 + t / c6 + c35 / c54
  -- Store transpose so M^T = [[a00, a01, a02], [a10, a11, a12], [a20, a21, a22]]:
  ⟨a00, a10, a20,
   a01, a11, a21,
   a02, a12, a22⟩

/-- Instead of expanding ugly fractions, we prove directly that `(evo3Circ ω t)^T`
    acts in DFT coordinates as `D_t⁻¹ = [[1, 0, 0], [-t/2, 1/2, 0], [0, 0, 4/9]]`! -/
private def dft0 (x0 x1 x2 : K) : K := (x0 + x1 + x2) / (3 : K)
private def dft1 (ω x0 x1 x2 : K) : K := (x0 + (ω * ω) * x1 + ω * x2) / (3 : K)
private def dft2 (ω x0 x1 x2 : K) : K := (x0 + ω * x1 + (ω * ω) * x2) / (3 : K)

omit [CharNe2 K] in
theorem idft_eq (ω : K) (hω : ω * ω + ω + 1 = 0) (x0 x1 x2 : K) :
    let u0 := dft0 x0 x1 x2
    let u1 := dft1 ω x0 x1 x2
    let u2 := dft2 ω x0 x1 x2
    u0 + u1 + u2 = x0 ∧
    u0 + ω * u1 + (ω * ω) * u2 = x1 ∧
    u0 + (ω * ω) * u1 + ω * u2 = x2 := by
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have hω3 : ω * ω * ω = 1 := by
    have h1 : (ω - 1) * (ω * ω + ω + 1) = 0 := by rw [hω, f_mul_zero]
    rw [f_left_distrib, f_left_distrib, f_right_distrib_sub, f_right_distrib_sub,
        f_right_distrib_sub, f_one_mul, f_one_mul, f_one_mul, f_mul_one, f_mul_comm ω (ω * ω)] at h1
    -- (ω^3 - ω^2) + (ω^2 - ω) + (ω - 1) = ω^3 - 1 = 0
    have h2 : (ω * ω * ω - ω * ω) + (ω * ω - ω) + (ω - 1) = ω * ω * ω - 1 := by
      rw [f_sub_eq, f_sub_eq, f_sub_eq, f_sub_eq]
      rw [f_add_assoc (ω * ω * ω) (-(ω * ω)), ← f_add_assoc (-(ω * ω)) (ω * ω),
          f_neg_add, f_zero_add, f_add_assoc (ω * ω * ω) (-ω),
          ← f_add_assoc (-ω) ω, f_neg_add, f_zero_add]
    rw [h2] at h1
    exact f_sub_eq_zero.mp h1
  have hω4 : (ω * ω) * (ω * ω) = ω := by
    rw [← f_mul_assoc, hω3, f_one_mul]
  have hsum : 1 + ω + ω * ω = 0 := by
    rw [f_add_comm 1 ω, f_add_comm (ω + 1) (ω * ω), ← f_add_assoc]; exact hω
  have hsum' : 1 + ω * ω + ω = 0 := by
    rw [f_add_assoc, f_add_comm (ω * ω) ω, ← f_add_assoc]; exact hsum
  have hmul3 : ∀ a b c : K, a / (3 : K) + b / (3 : K) + c / (3 : K) = (a + b + c) / (3 : K) := by
    intro a b c; rw [f_div_eq, f_div_eq, f_div_eq, f_div_eq, ← f_right_distrib, ← f_right_distrib]
  have hscale3 : ∀ s a : K, s * (a / (3 : K)) = (s * a) / (3 : K) := by
    intro s a; rw [f_div_eq, f_div_eq, f_mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · -- u0 + u1 + u2 = x0
    unfold dft0 dft1 dft2
    rw [hmul3]
    apply f_mul_right_cancel h3
    rw [f_div_mul_cancel _ _ h3, f_mul_comm x0 3, f_three_mul]
    have hcol : (x0 + x1 + x2) + (x0 + ω * ω * x1 + ω * x2) + (x0 + ω * x1 + ω * ω * x2)
        = (x0 + x0 + x0) + (1 + ω * ω + ω) * x1 + (1 + ω + ω * ω) * x2 := by
      rw [f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_one_mul]
      ac_rfl
    rw [hcol, hsum', hsum, f_zero_mul, f_zero_mul, f_add_zero, f_add_zero]
  · -- u0 + ω * u1 + ω^2 * u2 = x1
    unfold dft0 dft1 dft2
    rw [hscale3, hscale3, hmul3]
    apply f_mul_right_cancel h3
    rw [f_div_mul_cancel _ _ h3, f_mul_comm x1 3, f_three_mul]
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib,
        ← f_mul_assoc ω (ω * ω), f_mul_comm ω (ω * ω), hω3, f_one_mul,
        ← f_mul_assoc ω ω x2, ← f_mul_assoc (ω * ω) ω x1, hω3, f_one_mul,
        ← f_mul_assoc (ω * ω) (ω * ω) x2, hω4]
    have hcol : (x0 + x1 + x2) + (ω * x0 + x1 + ω * ω * x2) + (ω * ω * x0 + x1 + ω * x2)
        = (1 + ω + ω * ω) * x0 + (x1 + x1 + x1) + (1 + ω * ω + ω) * x2 := by
      rw [f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_one_mul]
      ac_rfl
    rw [hcol, hsum, hsum', f_zero_mul, f_zero_mul, f_zero_add, f_add_zero]
  · -- u0 + ω^2 * u1 + ω * u2 = x2
    unfold dft0 dft1 dft2
    rw [hscale3, hscale3, hmul3]
    apply f_mul_right_cancel h3
    rw [f_div_mul_cancel _ _ h3, f_mul_comm x2 3, f_three_mul]
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib,
        ← f_mul_assoc (ω * ω) (ω * ω) x1, hω4,
        ← f_mul_assoc (ω * ω) ω x2, hω3, f_one_mul,
        ← f_mul_assoc ω ω x1, ← f_mul_assoc ω (ω * ω) x2, f_mul_comm ω (ω * ω), hω3, f_one_mul]
    have hcol : (x0 + x1 + x2) + (ω * ω * x0 + ω * x1 + x2) + (ω * x0 + ω * ω * x1 + x2)
        = (1 + ω * ω + ω) * x0 + (1 + ω + ω * ω) * x1 + (x2 + x2 + x2) := by
      rw [f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_one_mul]
      ac_rfl
    rw [hcol, hsum', hsum, f_zero_mul, f_zero_mul, f_zero_add, f_zero_add]

/-- The inverse DFT identity: `dft (idft u) = u`. -/
theorem dft_idft (ω : K) (hω : ω * ω + ω + 1 = 0) (u0 u1 u2 : K) :
    let x0 := u0 + u1 + u2
    let x1 := u0 + ω * u1 + (ω * ω) * u2
    let x2 := u0 + (ω * ω) * u1 + ω * u2
    dft0 x0 x1 x2 = u0 ∧
    dft1 ω x0 x1 x2 = u1 ∧
    dft2 ω x0 x1 x2 = u2 := by
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have hω3 : ω * ω * ω = 1 := by
    have h1 : (ω - 1) * (ω * ω + ω + 1) = 0 := by rw [hω, f_mul_zero]
    rw [f_left_distrib, f_left_distrib, f_right_distrib_sub, f_right_distrib_sub,
        f_right_distrib_sub, f_one_mul, f_one_mul, f_one_mul, f_mul_one, f_mul_comm ω (ω * ω)] at h1
    have h2 : (ω * ω * ω - ω * ω) + (ω * ω - ω) + (ω - 1) = ω * ω * ω - 1 := by
      rw [f_sub_eq, f_sub_eq, f_sub_eq, f_sub_eq]
      rw [f_add_assoc (ω * ω * ω) (-(ω * ω)), ← f_add_assoc (-(ω * ω)) (ω * ω),
          f_neg_add, f_zero_add, f_add_assoc (ω * ω * ω) (-ω),
          ← f_add_assoc (-ω) ω, f_neg_add, f_zero_add]
    rw [h2] at h1
    exact f_sub_eq_zero.mp h1
  have hω4 : (ω * ω) * (ω * ω) = ω := by rw [← f_mul_assoc, hω3, f_one_mul]
  have hsum : 1 + ω + ω * ω = 0 := by
    rw [f_add_comm 1 ω, f_add_comm (ω + 1) (ω * ω), ← f_add_assoc]; exact hω
  have hsum' : 1 + ω * ω + ω = 0 := by
    rw [f_add_assoc, f_add_comm (ω * ω) ω, ← f_add_assoc]; exact hsum
  refine ⟨?_, ?_, ?_⟩
  · unfold dft0
    apply f_mul_right_cancel h3
    rw [f_div_mul_cancel _ _ h3, f_mul_comm u0 3, f_three_mul]
    have hcol : (u0 + u1 + u2) + (u0 + ω * u1 + ω * ω * u2) + (u0 + ω * ω * u1 + ω * u2)
        = (u0 + u0 + u0) + (1 + ω + ω * ω) * u1 + (1 + ω * ω + ω) * u2 := by
      rw [f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_one_mul]
      ac_rfl
    rw [hcol, hsum, hsum', f_zero_mul, f_zero_mul, f_add_zero, f_add_zero]
  · unfold dft1
    apply f_mul_right_cancel h3
    rw [f_div_mul_cancel _ _ h3, f_mul_comm u1 3, f_three_mul]
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib,
        ← f_mul_assoc (ω * ω) ω u1, hω3, f_one_mul,
        ← f_mul_assoc (ω * ω) (ω * ω) u2, hω4,
        ← f_mul_assoc ω (ω * ω) u1, f_mul_comm ω (ω * ω), hω3, f_one_mul,
        ← f_mul_assoc ω ω u2]
    have hcol : (u0 + u1 + u2) + (ω * ω * u0 + u1 + ω * u2) + (ω * u0 + u1 + ω * ω * u2)
        = (1 + ω * ω + ω) * u0 + (u1 + u1 + u1) + (1 + ω + ω * ω) * u2 := by
      rw [f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_one_mul]
      ac_rfl
    rw [hcol, hsum', hsum, f_zero_mul, f_zero_mul, f_zero_add, f_add_zero]
  · unfold dft2
    apply f_mul_right_cancel h3
    rw [f_div_mul_cancel _ _ h3, f_mul_comm u2 3, f_three_mul]
    rw [f_left_distrib, f_left_distrib, f_left_distrib, f_left_distrib,
        ← f_mul_assoc ω ω u1, ← f_mul_assoc ω (ω * ω) u2, f_mul_comm ω (ω * ω), hω3, f_one_mul,
        ← f_mul_assoc (ω * ω) (ω * ω) u1, hω4, ← f_mul_assoc (ω * ω) ω u2, hω3, f_one_mul]
    have hcol : (u0 + u1 + u2) + (ω * u0 + ω * ω * u1 + u2) + (ω * ω * u0 + ω * u1 + u2)
        = (1 + ω + ω * ω) * u0 + (1 + ω * ω + ω) * u1 + (u2 + u2 + u2) := by
      rw [f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_one_mul]
      ac_rfl
    rw [hcol, hsum, hsum', f_zero_mul, f_zero_mul, f_zero_add, f_zero_add]

/-- Action of `(M_3(t))^T = F * D_t⁻¹ * F⁻¹` on a vector `(v0, v1, v2)`. -/
def applyCircT (ω t v0 v1 v2 : K) : K × K × K :=
  let u0 := dft0 v0 v1 v2
  let u1 := dft1 ω v0 v1 v2
  let u2 := dft2 ω v0 v1 v2
  let w0 := u0
  let w1 := -(t / (2 : K)) * u0 + u1 / (2 : K)
  let w2 := ((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) * u2
  (w0 + w1 + w2, w0 + ω * w1 + (ω * ω) * w2, w0 + (ω * ω) * w1 + ω * w2)

/-- The 3D evolution algebra `A_3(t)` defined directly from its action `applyCircT`. -/
def evo3CircClean (ω t : K) : EvoAlg3 K :=
  let c0 := applyCircT ω t 1 0 0
  let c1 := applyCircT ω t 0 1 0
  let c2 := applyCircT ω t 0 0 1
  ⟨c0.1, c0.2.1, c0.2.2,
   c1.1, c1.2.1, c1.2.2,
   c2.1, c2.2.1, c2.2.2⟩

/-- Linearity of `dft0`, `dft1`, `dft2` and `applyCircT`. -/
private theorem dft0_lin (v0 v1 v2 : K) :
    dft0 v0 v1 v2 = v0 * dft0 1 0 0 + v1 * dft0 0 1 0 + v2 * dft0 0 0 1 := by
  unfold dft0
  simp only [f_add_zero, f_zero_add, f_div_eq, f_one_mul]
  rw [f_right_distrib, f_right_distrib]

private theorem dft1_lin (ω v0 v1 v2 : K) :
    dft1 ω v0 v1 v2 = v0 * dft1 ω 1 0 0 + v1 * dft1 ω 0 1 0 + v2 * dft1 ω 0 0 1 := by
  unfold dft1
  simp only [f_mul_zero, f_mul_one, f_add_zero, f_zero_add, f_div_eq]
  rw [f_right_distrib, f_right_distrib, f_one_mul]
  congr 1
  · congr 1; ac_rfl
  · ac_rfl

private theorem dft2_lin (ω v0 v1 v2 : K) :
    dft2 ω v0 v1 v2 = v0 * dft2 ω 1 0 0 + v1 * dft2 ω 0 1 0 + v2 * dft2 ω 0 0 1 := by
  unfold dft2
  simp only [f_mul_zero, f_mul_one, f_add_zero, f_zero_add, f_div_eq]
  rw [f_right_distrib, f_right_distrib, f_one_mul]
  congr 1
  · congr 1; ac_rfl
  · ac_rfl

theorem applyCircT_eq_mat (ω t v0 v1 v2 : K) :
    let A := evo3CircClean ω t
    let r := applyCircT ω t v0 v1 v2
    A.m00 * v0 + A.m10 * v1 + A.m20 * v2 = r.1 ∧
    A.m01 * v0 + A.m11 * v1 + A.m21 * v2 = r.2.1 ∧
    A.m02 * v0 + A.m12 * v1 + A.m22 * v2 = r.2.2 := by
  have hlin : ∀ (α β γ : K),
      (α * dft0 1 0 0 + β * dft1 ω 1 0 0 + γ * dft2 ω 1 0 0) * v0
      + (α * dft0 0 1 0 + β * dft1 ω 0 1 0 + γ * dft2 ω 0 1 0) * v1
      + (α * dft0 0 0 1 + β * dft1 ω 0 0 1 + γ * dft2 ω 0 0 1) * v2
      = α * dft0 v0 v1 v2 + β * dft1 ω v0 v1 v2 + γ * dft2 ω v0 v1 v2 := by
    intro α β γ
    rw [dft0_lin v0 v1 v2, dft1_lin ω v0 v1 v2, dft2_lin ω v0 v1 v2]
    repeat rw [f_right_distrib]
    repeat rw [f_left_distrib]
    have s : ∀ a b c : K, a * b * c = a * (c * b) := fun a b c => by ac_rfl
    repeat rw [s]
    ac_rfl
  -- Express each component of applyCircT as α * u0 + β * u1 + γ * u2!
  have hcomp : ∀ (s1 s2 a0 a1 a2 : K),
      a0 + s1 * (-(t / (2 : K)) * a0 + a1 / (2 : K)) + s2 * (((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) * a2)
      = (1 + s1 * -(t / (2 : K))) * a0 + (s1 * Field.inv (2 : K)) * a1
        + (s2 * (((2 : K) * (2 : K)) / ((3 : K) * (3 : K)))) * a2 := by
    intro s1 s2 a0 a1 a2
    rw [f_left_distrib, f_right_distrib, f_one_mul, f_div_eq a1 (2 : K)]
    have e1 : s1 * (-(t / (2 : K)) * a0) = s1 * -(t / (2 : K)) * a0 := by ac_rfl
    have e2 : s1 * (a1 * Field.inv (2 : K)) = s1 * Field.inv (2 : K) * a1 := by ac_rfl
    have e3 : s2 * (((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) * a2)
        = s2 * (((2 : K) * (2 : K)) / ((3 : K) * (3 : K))) * a2 := by ac_rfl
    rw [e1, e2, e3]; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · show (evo3CircClean ω t).m00 * v0 + (evo3CircClean ω t).m10 * v1 + (evo3CircClean ω t).m20 * v2
         = (applyCircT ω t v0 v1 v2).1
    unfold evo3CircClean applyCircT
    simp only
    have h1 := fun a0 a1 a2 => hcomp 1 1 a0 a1 a2
    simp only [f_one_mul] at h1
    rw [h1, h1, h1, h1]
    exact hlin _ _ _
  · show (evo3CircClean ω t).m01 * v0 + (evo3CircClean ω t).m11 * v1 + (evo3CircClean ω t).m21 * v2
         = (applyCircT ω t v0 v1 v2).2.1
    unfold evo3CircClean applyCircT
    simp only
    rw [hcomp ω (ω * ω), hcomp ω (ω * ω), hcomp ω (ω * ω), hcomp ω (ω * ω)]
    exact hlin _ _ _
  · show (evo3CircClean ω t).m02 * v0 + (evo3CircClean ω t).m12 * v1 + (evo3CircClean ω t).m22 * v2
         = (applyCircT ω t v0 v1 v2).2.2
    unfold evo3CircClean applyCircT
    simp only
    rw [hcomp (ω * ω) ω, hcomp (ω * ω) ω, hcomp (ω * ω) ω, hcomp (ω * ω) ω]
    exact hlin _ _ _

/-- Universal 3×3 matrix lemma: if `M^T` is injective (`M^T v = 0 → v = 0`), then `M.det ≠ 0`. -/
theorem det3_ne_zero_of_inj (A : EvoAlg3 K)
    (hinj : ∀ v0 v1 v2 : K,
      A.m00 * v0 + A.m10 * v1 + A.m20 * v2 = 0 →
      A.m01 * v0 + A.m11 * v1 + A.m21 * v2 = 0 →
      A.m02 * v0 + A.m12 * v1 + A.m22 * v2 = 0 →
      v0 = 0 ∧ v1 = 0 ∧ v2 = 0) : A.IsPerfect := by
  intro hdet
  -- Cofactors of row 0, 1, 2 of A^T (= columns of adj(A^T)):
  -- Column 0 of adj(A^T): v = (c00, c10, c20) where
  let c00 := A.m11 * A.m22 - A.m12 * A.m21
  let c10 := A.m02 * A.m21 - A.m01 * A.m22
  let c20 := A.m01 * A.m12 - A.m02 * A.m11
  have hcol0_0 : A.m00 * c00 + A.m10 * c10 + A.m20 * c20 = 0 := by
    -- This equals A.det = 0!
    have heq : A.m00 * c00 + A.m10 * c10 + A.m20 * c20 = A.det := by
      unfold EvoAlg3.det
      simp only [c00, c10, c20]
      repeat rw [f_left_distrib_sub]
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      have t1 : A.m10 * (A.m02 * A.m21) = A.m02 * (A.m10 * A.m21) := by ac_rfl
      have t2 : A.m10 * (A.m01 * A.m22) = A.m01 * (A.m10 * A.m22) := by ac_rfl
      have t3 : A.m20 * (A.m01 * A.m12) = A.m01 * (A.m12 * A.m20) := by ac_rfl
      have t4 : A.m20 * (A.m02 * A.m11) = A.m02 * (A.m11 * A.m20) := by ac_rfl
      rw [t1, t2, t3, t4]
      ac_rfl
    rw [heq]; exact hdet
  have hcol0_1 : A.m01 * c00 + A.m11 * c10 + A.m21 * c20 = 0 := by
    simp only [c00, c10, c20]
    repeat rw [f_left_distrib_sub]
    repeat rw [f_sub_eq]
    have t1 : A.m01 * (A.m11 * A.m22) = A.m11 * (A.m01 * A.m22) := by ac_rfl
    have t2 : A.m01 * (A.m12 * A.m21) = A.m21 * (A.m01 * A.m12) := by ac_rfl
    have t3 : A.m11 * (A.m02 * A.m21) = A.m21 * (A.m02 * A.m11) := by ac_rfl
    rw [t1, t2, t3]
    generalize A.m11 * (A.m01 * A.m22) = X1
    generalize A.m21 * (A.m01 * A.m12) = X2
    generalize A.m21 * (A.m02 * A.m11) = X3
    calc (X1 + -X2) + (X3 + -X1) + (X2 + -X3)
        = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
      _ = 0 := by simp only [f_add_neg, f_add_zero]
  have hcol0_2 : A.m02 * c00 + A.m12 * c10 + A.m22 * c20 = 0 := by
    simp only [c00, c10, c20]
    repeat rw [f_left_distrib_sub]
    repeat rw [f_sub_eq]
    have t1 : A.m02 * (A.m11 * A.m22) = A.m22 * (A.m02 * A.m11) := by ac_rfl
    have t2 : A.m02 * (A.m12 * A.m21) = A.m12 * (A.m02 * A.m21) := by ac_rfl
    have t3 : A.m12 * (A.m01 * A.m22) = A.m22 * (A.m01 * A.m12) := by ac_rfl
    rw [t1, t2, t3]
    generalize A.m22 * (A.m02 * A.m11) = X1
    generalize A.m12 * (A.m02 * A.m21) = X2
    generalize A.m22 * (A.m01 * A.m12) = X3
    calc (X1 + -X2) + (X2 + -X3) + (X3 + -X1)
        = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
      _ = 0 := by simp only [f_add_neg, f_add_zero]
  have ⟨hc00, hc10, hc20⟩ := hinj c00 c10 c20 hcol0_0 hcol0_1 hcol0_2
  -- So all three 2x2 minors of rows 1 & 2 of A^T vanish!
  -- Now test the vector v = (A.m11, -A.m01, 0) or (A.m12, -A.m02, 0) or (A.m21, 0, -A.m01)...
  -- Even simpler: check the 2×2 submatrix of rows 1,2:
  -- Case 1: A.m01 = 0 ∧ A.m02 = 0
  by_cases h01 : A.m01 = 0
  · by_cases h02 : A.m02 = 0
    · -- Column 0 of A^T has rows 1,2 = 0. If A.m00 = 0 then (1,0,0) in ker!
      by_cases h00 : A.m00 = 0
      · have ⟨h1, _, _⟩ := hinj 1 0 0
          (by rw [h00, f_zero_mul, f_mul_zero, f_mul_zero, f_zero_add, f_add_zero])
          (by rw [h01, f_zero_mul, f_mul_zero, f_mul_zero, f_zero_add, f_add_zero])
          (by rw [h02, f_zero_mul, f_mul_zero, f_mul_zero, f_zero_add, f_add_zero])
        exact f_one_ne_zero h1
      · -- A.m00 ≠ 0 and c00 = A.m11*A.m22 - A.m12*A.m21 = 0!
        -- So columns 1,2 of rows 1,2 have det = 0!
        by_cases h11 : A.m11 = 0
        · by_cases h12 : A.m12 = 0
          · -- Column 1 of rows 1,2 is 0; take v = (-A.m10, A.m00, 0) ≠ 0!
            have ⟨_, h2, _⟩ := hinj (-A.m10) A.m00 0
              (by rw [f_mul_neg, f_mul_comm A.m00 A.m10, f_neg_add, f_mul_zero, f_add_zero])
              (by rw [h01, h11, f_zero_mul, f_zero_mul, f_mul_zero, f_zero_add, f_add_zero])
              (by rw [h02, h12, f_zero_mul, f_zero_mul, f_mul_zero, f_zero_add, f_add_zero])
            exact h00 h2
          · -- h11 = 0, h12 ≠ 0, and c00 = -A.m12*A.m21 = 0 => A.m21 = 0!
            have h21 : A.m21 = 0 := by
              have : -(A.m12 * A.m21) = 0 := by
                have := hc00; simp only [c00] at this; rw [h11, f_zero_mul, f_sub_eq, f_zero_add] at this; exact this
              have hprod : A.m12 * A.m21 = 0 := by apply f_eq_of_neg_eq; rw [f_neg_zero]; exact this
              cases f_mul_eq_zero hprod with
              | inl h => exact absurd h h12
              | inr h => exact h
            -- Take v = (A.m10*A.m22 - A.m20*A.m12, -A.m00*A.m22, A.m00*A.m12) ≠ 0 (since A.m00*A.m12 ≠ 0)!
            have ⟨_, _, h3⟩ := hinj (A.m10 * A.m22 - A.m20 * A.m12) (-(A.m00 * A.m22)) (A.m00 * A.m12)
              (by rw [f_left_distrib_sub, f_mul_neg, f_sub_eq]
                  have s1 : A.m00 * (A.m10 * A.m22) = A.m10 * (A.m00 * A.m22) := by ac_rfl
                  have s2 : A.m00 * (A.m20 * A.m12) = A.m20 * (A.m00 * A.m12) := by ac_rfl
                  rw [s1, s2]
                  generalize A.m10 * (A.m00 * A.m22) = P; generalize A.m20 * (A.m00 * A.m12) = Q
                  calc P + -Q + -P + Q = (P + -P) + (-Q + Q) := by ac_rfl
                    _ = 0 := by simp only [f_add_neg, f_neg_add, f_add_zero])
              (by rw [h01, h11, h21, f_zero_mul, f_zero_mul, f_zero_mul, f_zero_add, f_add_zero])
              (by rw [h02, f_zero_mul, f_zero_add, f_mul_neg]
                  have s1 : A.m12 * (A.m00 * A.m22) = A.m22 * (A.m00 * A.m12) := by ac_rfl
                  rw [s1, f_neg_add])
            exact f_mul_ne_zero h00 h12 h3
        · -- h11 ≠ 0: take v = (A.m10*A.m21 - A.m20*A.m11, -A.m00*A.m21, A.m00*A.m11) ≠ 0!
          have ⟨_, _, h3⟩ := hinj (A.m10 * A.m21 - A.m20 * A.m11) (-(A.m00 * A.m21)) (A.m00 * A.m11)
            (by rw [f_left_distrib_sub, f_mul_neg, f_sub_eq]
                have s1 : A.m00 * (A.m10 * A.m21) = A.m10 * (A.m00 * A.m21) := by ac_rfl
                have s2 : A.m00 * (A.m20 * A.m11) = A.m20 * (A.m00 * A.m11) := by ac_rfl
                rw [s1, s2]
                generalize A.m10 * (A.m00 * A.m21) = P; generalize A.m20 * (A.m00 * A.m11) = Q
                calc P + -Q + -P + Q = (P + -P) + (-Q + Q) := by ac_rfl
                  _ = 0 := by simp only [f_add_neg, f_neg_add, f_add_zero])
            (by rw [h01, f_zero_mul, f_zero_add, f_mul_neg]
                have s1 : A.m11 * (A.m00 * A.m21) = A.m21 * (A.m00 * A.m11) := by ac_rfl
                rw [s1, f_neg_add])
            (by rw [h02, f_zero_mul, f_zero_add, f_mul_neg]
                have s1 : A.m22 * (A.m00 * A.m11) - A.m12 * (A.m00 * A.m21) = A.m00 * c00 := by
                  simp only [c00]; rw [f_left_distrib_sub]; congr 1 <;> ac_rfl
                rw [f_add_comm, ← f_sub_eq, s1, hc00, f_mul_zero])
          exact f_mul_ne_zero h00 h11 h3
    · -- h01 = 0, h02 ≠ 0! From hc10 = A.m02*A.m21 = 0 => A.m21 = 0, hc20 = -A.m02*A.m11 = 0 => A.m11 = 0!
      have h21 : A.m21 = 0 := by
        have := hc10; simp only [c10] at this; rw [h01, f_zero_mul, f_sub_eq, f_neg_zero, f_add_zero] at this
        cases f_mul_eq_zero this with
        | inl h => exact absurd h h02
        | inr h => exact h
      have h11 : A.m11 = 0 := by
        have := hc20; simp only [c20] at this; rw [h01, f_zero_mul, f_sub_eq, f_zero_add] at this
        have hp : A.m02 * A.m11 = 0 := by apply f_eq_of_neg_eq; rw [f_neg_zero]; exact this
        cases f_mul_eq_zero hp with
        | inl h => exact absurd h h02
        | inr h => exact h
      -- Now row 1 of A^T is ALL ZEROS (h01, h11, h21)!
      -- Take v = (A.m10*A.m22 - A.m20*A.m12, A.m20*A.m02 - A.m00*A.m22, A.m00*A.m12 - A.m10*A.m02)
      -- Wait: if that's 0, then rows 0 and 2 are proportional, so take (A.m12, -A.m02, 0) or (A.m22, 0, -A.m02)!
      let v0 := A.m10 * A.m22 - A.m20 * A.m12
      let v1 := A.m20 * A.m02 - A.m00 * A.m22
      let v2 := A.m00 * A.m12 - A.m10 * A.m02
      have hv : v0 = 0 ∧ v1 = 0 ∧ v2 = 0 := hinj v0 v1 v2
        (by simp only [v0, v1, v2, f_sub_eq, f_left_distrib, f_mul_neg]
            have s1 : A.m00 * (A.m10 * A.m22) = A.m10 * (A.m00 * A.m22) := by ac_rfl
            have s2 : A.m00 * (A.m20 * A.m12) = A.m20 * (A.m00 * A.m12) := by ac_rfl
            have s3 : A.m10 * (A.m20 * A.m02) = A.m20 * (A.m10 * A.m02) := by ac_rfl
            rw [s1, s2, s3]
            generalize A.m10 * (A.m00 * A.m22) = X1; generalize A.m20 * (A.m00 * A.m12) = X2; generalize A.m20 * (A.m10 * A.m02) = X3
            calc (X1 + -X2) + (X3 + -X1) + (X2 + -X3) = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
              _ = 0 := by simp only [f_add_neg, f_add_zero])
        (by rw [h01, h11, h21, f_zero_mul, f_zero_mul, f_zero_mul, f_zero_add, f_add_zero])
        (by simp only [v0, v1, v2, f_sub_eq, f_left_distrib, f_mul_neg]
            have s1 : A.m02 * (A.m10 * A.m22) = A.m22 * (A.m10 * A.m02) := by ac_rfl
            have s2 : A.m02 * (A.m20 * A.m12) = A.m12 * (A.m20 * A.m02) := by ac_rfl
            have s3 : A.m12 * (A.m00 * A.m22) = A.m22 * (A.m00 * A.m12) := by ac_rfl
            rw [s1, s2, s3]
            generalize A.m22 * (A.m10 * A.m02) = X1; generalize A.m12 * (A.m20 * A.m02) = X2; generalize A.m22 * (A.m00 * A.m12) = X3
            calc (X1 + -X2) + (X2 + -X3) + (X3 + -X1) = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
              _ = 0 := by simp only [f_add_neg, f_add_zero])
      -- Now v2 = A.m00 * A.m12 - A.m10 * A.m02 = 0, so (A.m12, -A.m02, 0) is in ker(A^T) and ≠ 0!
      have ⟨_, h_neg, _⟩ := hinj A.m12 (-A.m02) 0
        (by rw [f_mul_zero, f_add_zero, f_mul_neg, ← f_sub_eq]; exact hv.2.2)
        (by rw [h01, h11, h21, f_zero_mul, f_zero_mul, f_zero_mul, f_zero_add, f_add_zero])
        (by rw [f_mul_zero, f_add_zero, f_mul_neg, f_mul_comm A.m02 A.m12, f_add_neg])
      exact f_neg_ne_zero h02 h_neg
  · -- h01 ≠ 0!
    -- From hc20 = A.m01*A.m12 - A.m02*A.m11 = 0 and hc10 = A.m02*A.m21 - A.m01*A.m22 = 0:
    -- Row 2 of A^T is (A.m02 / A.m01) * Row 1 of A^T!
    -- Take cross product of Row 0 and Row 1:
    let v0 := A.m10 * A.m21 - A.m20 * A.m11
    let v1 := A.m20 * A.m01 - A.m00 * A.m21
    let v2 := A.m00 * A.m11 - A.m10 * A.m01
    have hrow2 : A.m02 * v0 + A.m12 * v1 + A.m22 * v2 = 0 := by
      -- Multiply by A.m01 ≠ 0:
      apply f_mul_left_cancel h01
      rw [f_mul_zero, f_left_distrib, f_left_distrib]
      have h12 : A.m01 * A.m12 = A.m02 * A.m11 := f_sub_eq_zero.mp hc20
      have h22 : A.m01 * A.m22 = A.m02 * A.m21 := (f_sub_eq_zero.mp hc10).symm
      rw [← f_mul_assoc A.m01 A.m12 v1, h12, ← f_mul_assoc A.m01 A.m22 v2, h22]
      have hfac : A.m01 * (A.m02 * v0) + (A.m02 * A.m11) * v1 + (A.m02 * A.m21) * v2
          = A.m02 * (A.m01 * v0 + A.m11 * v1 + A.m21 * v2) := by
        rw [f_left_distrib, f_left_distrib]
        congr 1
        · congr 1 <;> ac_rfl
        · ac_rfl
      rw [hfac]
      have hrow1 : A.m01 * v0 + A.m11 * v1 + A.m21 * v2 = 0 := by
        simp only [v0, v1, v2, f_sub_eq, f_left_distrib, f_mul_neg]
        have s1 : A.m01 * (A.m10 * A.m21) = A.m21 * (A.m10 * A.m01) := by ac_rfl
        have s2 : A.m01 * (A.m20 * A.m11) = A.m11 * (A.m20 * A.m01) := by ac_rfl
        have s3 : A.m11 * (A.m00 * A.m21) = A.m21 * (A.m00 * A.m11) := by ac_rfl
        rw [s1, s2, s3]
        generalize A.m21 * (A.m10 * A.m01) = X1; generalize A.m11 * (A.m20 * A.m01) = X2; generalize A.m21 * (A.m00 * A.m11) = X3
        calc (X1 + -X2) + (X2 + -X3) + (X3 + -X1) = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
          _ = 0 := by simp only [f_add_neg, f_add_zero]
      rw [hrow1, f_mul_zero]
    have hv : v0 = 0 ∧ v1 = 0 ∧ v2 = 0 := hinj v0 v1 v2
      (by simp only [v0, v1, v2, f_sub_eq, f_left_distrib, f_mul_neg]
          have s1 : A.m00 * (A.m10 * A.m21) = A.m10 * (A.m00 * A.m21) := by ac_rfl
          have s2 : A.m00 * (A.m20 * A.m11) = A.m20 * (A.m00 * A.m11) := by ac_rfl
          have s3 : A.m10 * (A.m20 * A.m01) = A.m20 * (A.m10 * A.m01) := by ac_rfl
          rw [s1, s2, s3]
          generalize A.m10 * (A.m00 * A.m21) = X1; generalize A.m20 * (A.m00 * A.m11) = X2; generalize A.m20 * (A.m10 * A.m01) = X3
          calc (X1 + -X2) + (X3 + -X1) + (X2 + -X3) = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
            _ = 0 := by simp only [f_add_neg, f_add_zero])
      (by simp only [v0, v1, v2, f_sub_eq, f_left_distrib, f_mul_neg]
          have s1 : A.m01 * (A.m10 * A.m21) = A.m21 * (A.m10 * A.m01) := by ac_rfl
          have s2 : A.m01 * (A.m20 * A.m11) = A.m11 * (A.m20 * A.m01) := by ac_rfl
          have s3 : A.m11 * (A.m00 * A.m21) = A.m21 * (A.m00 * A.m11) := by ac_rfl
          rw [s1, s2, s3]
          generalize A.m21 * (A.m10 * A.m01) = X1; generalize A.m11 * (A.m20 * A.m01) = X2; generalize A.m21 * (A.m00 * A.m11) = X3
          calc (X1 + -X2) + (X2 + -X3) + (X3 + -X1) = (X1 + -X1) + (X2 + -X2) + (X3 + -X3) := by ac_rfl
            _ = 0 := by simp only [f_add_neg, f_add_zero])
      hrow2
    -- Now v2 = A.m00*A.m11 - A.m10*A.m01 = 0, so (A.m11, -A.m01, 0) is in ker(A^T) and ≠ 0!
    have ⟨_, h_neg, _⟩ := hinj A.m11 (-A.m01) 0
      (by rw [f_mul_zero, f_add_zero, f_mul_neg, ← f_sub_eq]; exact hv.2.2)
      (by rw [f_mul_zero, f_add_zero, f_mul_neg, f_mul_comm A.m01 A.m11, f_add_neg])
      (by rw [f_mul_zero, f_add_zero, f_mul_neg, ← f_sub_eq]
          have := hc20; simp only [c20] at this
          rw [f_mul_comm A.m02 A.m11, f_mul_comm A.m12 A.m01]
          apply f_eq_of_neg_eq; rw [f_neg_zero, f_sub_eq, f_neg_add_rev, f_neg_neg, f_add_comm, ← f_sub_eq, f_mul_comm A.m11 A.m02]; exact this)
    exact f_neg_ne_zero h01 h_neg

/-- `evo3CircClean ω t` is PERFECT for EVERY `t : K`! -/
theorem evo3CircClean_isPerfect (ω t : K) (hω : ω * ω + ω + 1 = 0) :
    (evo3CircClean ω t).IsPerfect := by
  apply det3_ne_zero_of_inj
  intro v0 v1 v2 h0 h1 h2
  have hm := applyCircT_eq_mat ω t v0 v1 v2
  have r0 : (applyCircT ω t v0 v1 v2).1 = 0 := hm.1.symm.trans h0
  have r1 : (applyCircT ω t v0 v1 v2).2.1 = 0 := hm.2.1.symm.trans h1
  have r2 : (applyCircT ω t v0 v1 v2).2.2 = 0 := hm.2.2.symm.trans h2
  have hd := dft_idft ω hω (dft0 v0 v1 v2)
    (-(t / (2 : K)) * dft0 v0 v1 v2 + dft1 ω v0 v1 v2 / (2 : K))
    (((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) * dft2 ω v0 v1 v2)
  change dft0 (applyCircT ω t v0 v1 v2).1 (applyCircT ω t v0 v1 v2).2.1 (applyCircT ω t v0 v1 v2).2.2 = _ ∧
         dft1 ω (applyCircT ω t v0 v1 v2).1 (applyCircT ω t v0 v1 v2).2.1 (applyCircT ω t v0 v1 v2).2.2 = _ ∧
         dft2 ω (applyCircT ω t v0 v1 v2).1 (applyCircT ω t v0 v1 v2).2.1 (applyCircT ω t v0 v1 v2).2.2 = _ at hd
  rw [r0, r1, r2] at hd
  have hzero0 : dft0 (0 : K) 0 0 = 0 := by unfold dft0; rw [f_zero_add, f_zero_add, f_div_eq, f_zero_mul]
  have hzero1 : dft1 ω (0 : K) 0 0 = 0 := by unfold dft1; rw [f_mul_zero, f_mul_zero, f_zero_add, f_zero_add, f_div_eq, f_zero_mul]
  have hzero2 : dft2 ω (0 : K) 0 0 = 0 := by unfold dft2; rw [f_mul_zero, f_mul_zero, f_zero_add, f_zero_add, f_div_eq, f_zero_mul]
  have hu0 : dft0 v0 v1 v2 = 0 := hd.1.symm.trans hzero0
  have hu1 : dft1 ω v0 v1 v2 = 0 := by
    have h := hd.2.1.symm.trans hzero1
    rw [hu0, f_mul_zero, f_zero_add] at h
    have := congrArg (fun z => z * (2 : K)) h
    rw [f_div_mul_cancel _ _ CharNe2.two_ne_zero, f_zero_mul] at this
    exact this
  have hu2 : dft2 ω v0 v1 v2 = 0 := by
    have h := hd.2.2.symm.trans hzero2
    have h49 : ((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) ≠ 0 :=
      f_div_ne_zero (f_mul_ne_zero CharNe2.two_ne_zero CharNe2.two_ne_zero)
                    (f_mul_ne_zero CharNe3.three_ne_zero CharNe3.three_ne_zero)
    cases f_mul_eq_zero h with
    | inl hc => exact absurd hc h49
    | inr hz => exact hz
  have hid := idft_eq ω hω v0 v1 v2
  rw [hu0, hu1, hu2] at hid
  simp only [f_mul_zero, f_zero_add] at hid
  exact ⟨hid.1.symm, hid.2.1.symm, hid.2.2.symm⟩

/-- Exact DFT characterization of idempotents of `evo3CircClean ω t` in shifted coordinates
    `y_k = x_k - 1`, `z = F⁻¹ y`. -/
theorem evo3CircClean_idemp_dft (ω t x0 x1 x2 : K) (hω : ω * ω + ω + 1 = 0) :
    (evo3CircClean ω t).IsIdemp x0 x1 x2 ↔
    let z0 := dft0 (x0 - 1) (x1 - 1) (x2 - 1)
    let z1 := dft1 ω (x0 - 1) (x1 - 1) (x2 - 1)
    let z2 := dft2 ω (x0 - 1) (x1 - 1) (x2 - 1)
    z0 * z0 + (2 : K) * z1 * z2 = -z0 ∧
    z2 * z2 + (2 : K) * z0 * z1 = t * (z0 + 1) ∧
    z1 * z1 + (2 : K) * z0 * z2 = z2 / ((2 : K) * (2 : K)) := by
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
  have h9 : (3 : K) * (3 : K) ≠ 0 := f_mul_ne_zero h3 h3
  have hω3 : ω * ω * ω = 1 := by
    have h1 : (ω - 1) * (ω * ω + ω + 1) = 0 := by rw [hω, f_mul_zero]
    rw [f_left_distrib, f_left_distrib, f_right_distrib_sub, f_right_distrib_sub,
        f_right_distrib_sub, f_one_mul, f_one_mul, f_one_mul, f_mul_one, f_mul_comm ω (ω * ω)] at h1
    have h2' : (ω * ω * ω - ω * ω) + (ω * ω - ω) + (ω - 1) = ω * ω * ω - 1 := by
      rw [f_sub_eq, f_sub_eq, f_sub_eq, f_sub_eq]
      rw [f_add_assoc (ω * ω * ω) (-(ω * ω)), ← f_add_assoc (-(ω * ω)) (ω * ω),
          f_neg_add, f_zero_add, f_add_assoc (ω * ω * ω) (-ω),
          ← f_add_assoc (-ω) ω, f_neg_add, f_zero_add]
    rw [h2'] at h1
    exact f_sub_eq_zero.mp h1
  have hω4 : (ω * ω) * (ω * ω) = ω := by rw [← f_mul_assoc, hω3, f_one_mul]
  let z0 := dft0 (x0 - 1) (x1 - 1) (x2 - 1)
  let z1 := dft1 ω (x0 - 1) (x1 - 1) (x2 - 1)
  let z2 := dft2 ω (x0 - 1) (x1 - 1) (x2 - 1)
  -- Express x0, x1, x2 in terms of z0 + 1, z1, z2 via idft_eq:
  have hx := idft_eq ω hω (x0 - 1) (x1 - 1) (x2 - 1)
  have hx0 : x0 = (z0 + 1) + z1 + z2 := by
    have h : z0 + z1 + z2 = x0 - 1 := hx.1
    calc x0 = (x0 - 1) + 1 := by rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
      _ = (z0 + z1 + z2) + 1 := by rw [h]
      _ = (z0 + 1) + z1 + z2 := by ac_rfl
  have hx1 : x1 = (z0 + 1) + ω * z1 + (ω * ω) * z2 := by
    have h : z0 + ω * z1 + (ω * ω) * z2 = x1 - 1 := hx.2.1
    calc x1 = (x1 - 1) + 1 := by rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
      _ = (z0 + ω * z1 + (ω * ω) * z2) + 1 := by rw [h]
      _ = (z0 + 1) + ω * z1 + (ω * ω) * z2 := by ac_rfl
  have hx2 : x2 = (z0 + 1) + (ω * ω) * z1 + ω * z2 := by
    have h : z0 + (ω * ω) * z1 + ω * z2 = x2 - 1 := hx.2.2
    calc x2 = (x2 - 1) + 1 := by rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
      _ = (z0 + (ω * ω) * z1 + ω * z2) + 1 := by rw [h]
      _ = (z0 + 1) + (ω * ω) * z1 + ω * z2 := by ac_rfl
  -- Compute DFT of (x0^2, x1^2, x2^2) using convolution of (z0+1, z1, z2)!
  let u0 := z0 + 1
  have hsq : ∀ (u r : K), r * r * r = 1 →
      (u + r * z1 + (r * r) * z2) * (u + r * z1 + (r * r) * z2)
      = (u * u + (2 : K) * z1 * z2)
        + r * (z2 * z2 + (2 : K) * u * z1)
        + (r * r) * (z1 * z1 + (2 : K) * u * z2) := by
    intro u r hr3
    have hr4 : (r * r) * (r * r) = r := by rw [← f_mul_assoc, hr3, f_one_mul]
    rw [f_left_distrib, f_left_distrib, f_right_distrib, f_right_distrib,
        f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
    rw [f_left_distrib, f_left_distrib, f_two_mul, f_two_mul]
    rw [f_right_distrib, f_right_distrib, f_right_distrib, f_left_distrib, f_left_distrib]
    have t1 : (r * z1) * (r * z1) = (r * r) * (z1 * z1) := by ac_rfl
    have t2 : ((r * r) * z2) * ((r * r) * z2) = r * (z2 * z2) := by
      calc ((r * r) * z2) * ((r * r) * z2) = ((r * r) * (r * r)) * (z2 * z2) := by ac_rfl
        _ = r * (z2 * z2) := by rw [hr4]
    have t3 : (r * z1) * ((r * r) * z2) = z1 * z2 := by
      calc (r * z1) * ((r * r) * z2) = (r * r * r) * (z1 * z2) := by ac_rfl
        _ = z1 * z2 := by rw [hr3, f_one_mul]
    have t4 : ((r * r) * z2) * (r * z1) = z1 * z2 := by rw [f_mul_comm, t3]
    have t5 : u * (r * z1) = r * (u * z1) := by ac_rfl
    have t6 : (r * z1) * u = r * (u * z1) := by ac_rfl
    have t7 : u * ((r * r) * z2) = (r * r) * (u * z2) := by ac_rfl
    have t8 : ((r * r) * z2) * u = (r * r) * (u * z2) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]
    ac_rfl
  have hx0sq : x0 * x0 = (u0 * u0 + (2 : K) * z1 * z2)
      + (z2 * z2 + (2 : K) * u0 * z1) + (z1 * z1 + (2 : K) * u0 * z2) := by
    have h := hsq u0 1 (by rw [f_one_mul, f_one_mul])
    simp only [f_one_mul] at h
    rw [hx0]; exact h
  have hx1sq : x1 * x1 = (u0 * u0 + (2 : K) * z1 * z2)
      + ω * (z2 * z2 + (2 : K) * u0 * z1) + (ω * ω) * (z1 * z1 + (2 : K) * u0 * z2) := by
    rw [hx1]; exact hsq u0 ω hω3
  have hx2sq : x2 * x2 = (u0 * u0 + (2 : K) * z1 * z2)
      + (ω * ω) * (z2 * z2 + (2 : K) * u0 * z1) + ω * (z1 * z1 + (2 : K) * u0 * z2) := by
    have h := hsq u0 (ω * ω) (by rw [hω4, f_mul_comm ω (ω * ω), hω3])
    rw [hω4] at h
    rw [hx2]; exact h
  let c0 := u0 * u0 + (2 : K) * z1 * z2
  let c1 := z2 * z2 + (2 : K) * u0 * z1
  let c2 := z1 * z1 + (2 : K) * u0 * z2
  have hdft_sq := dft_idft ω hω c0 c1 c2
  rw [← hx0sq, ← hx1sq, ← hx2sq] at hdft_sq
  have hdft_x := dft_idft ω hω u0 z1 z2
  rw [← hx0, ← hx1, ← hx2] at hdft_x
  -- Now IsIdemp x0 x1 x2 ↔ applyCircT ω t (x0^2) (x1^2) (x2^2) = (x0, x1, x2)
  -- ↔ DFT(applyCircT ...) = DFT(x) ↔ (c0, -t/2 * c0 + c1/2, 4/9 * c2) = (u0, z1, z2)!
  have hm := applyCircT_eq_mat ω t (x0 * x0) (x1 * x1) (x2 * x2)
  constructor
  · intro ⟨hi0, hi1, hi2⟩
    have r0 : (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).1 = x0 := hm.1.symm.trans hi0
    have r1 : (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.1 = x1 := hm.2.1.symm.trans hi1
    have r2 : (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.2 = x2 := hm.2.2.symm.trans hi2
    have hact := dft_idft ω hω (dft0 (x0 * x0) (x1 * x1) (x2 * x2))
      (-(t / (2 : K)) * dft0 (x0 * x0) (x1 * x1) (x2 * x2) + dft1 ω (x0 * x0) (x1 * x1) (x2 * x2) / (2 : K))
      (((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) * dft2 ω (x0 * x0) (x1 * x1) (x2 * x2))
    change dft0 (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).1
                (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.1
                (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.2 = _ ∧
           dft1 ω (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).1
                  (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.1
                  (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.2 = _ ∧
           dft2 ω (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).1
                  (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.1
                  (applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2)).2.2 = _ at hact
    rw [r0, r1, r2, hdft_x.1, hdft_x.2.1, hdft_x.2.2, hdft_sq.1, hdft_sq.2.1, hdft_sq.2.2] at hact
    have eq0 : c0 = u0 := hact.1.symm
    have eq1 : c1 = t * u0 + (2 : K) * z1 := by
      have h := hact.2.1.symm
      rw [eq0] at h
      have h' := congrArg (fun a => (2 : K) * a) h
      rw [f_left_distrib, ← f_mul_assoc, f_mul_neg, f_mul_div_cancel t 2 h2,
          f_mul_div_cancel c1 2 h2, f_neg_mul] at h'
      apply f_add_left_cancel (a := -(t * u0))
      rw [h', f_mul_comm 2 z1, ← f_add_assoc, f_neg_add, f_zero_add, f_mul_comm z1 2]
    have eq2 : c2 = ((3 : K) * (3 : K)) / ((2 : K) * (2 : K)) * z2 := by
      have h := hact.2.2.symm
      have h' := congrArg (fun a => ((3 : K) * (3 : K)) / ((2 : K) * (2 : K)) * a) h
      have hinv : ((3 : K) * (3 : K)) / ((2 : K) * (2 : K)) * (((2 : K) * (2 : K)) / ((3 : K) * (3 : K))) = 1 := by
        apply f_mul_right_cancel h4
        rw [f_one_mul]
        apply f_mul_right_cancel h9
        calc (((3 : K) * 3) / (2 * 2) * ((2 * 2) / (3 * 3))) * (2 * 2) * (3 * 3)
            = (((3 : K) * 3) / (2 * 2) * (2 * 2)) * (((2 : K) * 2) / (3 * 3) * (3 * 3)) := by ac_rfl
          _ = ((3 : K) * 3) * (2 * 2) := by rw [f_div_mul_cancel _ _ h4, f_div_mul_cancel _ _ h9]
          _ = (2 * 2) * (3 * 3) := by ac_rfl
      rw [← f_mul_assoc, hinv, f_one_mul] at h'
      exact h'
    -- Now simplify c0 = u0, c1 = t*u0 + 2*z1, c2 = 9/4 * z2 in terms of z0, z1, z2!
    refine ⟨?_, ?_, ?_⟩
    · -- z0^2 + 2*z1*z2 = -z0 from (z0+1)^2 + 2*z1*z2 = z0 + 1
      have h : (z0 + 1) * (z0 + 1) + (2 : K) * z1 * z2 = z0 + 1 := eq0
      rw [f_left_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_mul_one, f_one_mul] at h
      apply f_add_right_cancel (a := z0 + z0 + 1)
      have hl : (z0 * z0 + (2 : K) * z1 * z2) + (z0 + z0 + 1) = z0 * z0 + z0 + (z0 + 1) + (2 : K) * z1 * z2 := by ac_rfl
      have hr : -z0 + (z0 + z0 + 1) = z0 + 1 := by
        calc -z0 + (z0 + z0 + 1) = (-z0 + z0) + (z0 + 1) := by ac_rfl
          _ = z0 + 1 := by rw [f_neg_add, f_zero_add]
      rw [hl, hr]; exact h
    · -- z2^2 + 2*z0*z1 = t*(z0 + 1) from z2^2 + 2*(z0+1)*z1 = t*(z0+1) + 2*z1
      have h : z2 * z2 + (2 : K) * (z0 + 1) * z1 = t * (z0 + 1) + (2 : K) * z1 := eq1
      rw [f_left_distrib, f_mul_one, f_right_distrib] at h
      apply f_add_right_cancel (a := (2 : K) * z1)
      change (z2 * z2 + (2 : K) * z0 * z1) + (2 : K) * z1 = t * (z0 + 1) + (2 : K) * z1
      rw [← h]; ac_rfl
    · -- z1^2 + 2*z0*z2 = z2 / 4 from z1^2 + 2*(z0+1)*z2 = 9/4 * z2
      have h : z1 * z1 + (2 : K) * (z0 + 1) * z2 = ((3 : K) * (3 : K)) / ((2 : K) * (2 : K)) * z2 := eq2
      rw [f_left_distrib, f_mul_one, f_right_distrib] at h
      apply f_add_right_cancel (a := (2 : K) * z2)
      have h94 : z2 / ((2 : K) * (2 : K)) + (2 : K) * z2 = ((3 : K) * (3 : K)) / ((2 : K) * (2 : K)) * z2 := by
        apply f_mul_right_cancel h4
        rw [f_right_distrib, f_div_mul_cancel _ _ h4, f_mul_comm (((3 : K) * 3) / (2 * 2)) z2,
            f_mul_assoc z2, f_div_mul_cancel _ _ h4]
        -- Goal: z2 + 2*z2*(2*2) = z2*(3*3)
        have h1_8 : (1 : K) + (2 : K) * ((2 : K) * (2 : K)) = (3 : K) * (3 : K) := by
          rw [f_three_eq, f_two_eq]
          repeat rw [f_left_distrib]
          repeat rw [f_right_distrib]
          simp only [f_one_mul]
          ac_rfl
        calc z2 + (2 : K) * z2 * ((2 : K) * (2 : K))
            = z2 * ((1 : K) + (2 : K) * ((2 : K) * (2 : K))) := by
              rw [f_left_distrib, f_mul_one]; congr 1; ac_rfl
          _ = z2 * ((3 : K) * (3 : K)) := by rw [h1_8]
      change (z1 * z1 + (2 : K) * z0 * z2) + (2 : K) * z2 = z2 / ((2 : K) * (2 : K)) + (2 : K) * z2
      rw [h94, ← h]; ac_rfl
  · -- Converse direction: DFT equations → IsIdemp
    intro ⟨e0, e1, e2⟩
    have eq0 : c0 = u0 := by
      change (z0 + 1) * (z0 + 1) + (2 : K) * z1 * z2 = z0 + 1
      rw [f_left_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_mul_one, f_one_mul]
      calc z0 * z0 + z0 + (z0 + 1) + (2 : K) * z1 * z2
          = (z0 * z0 + (2 : K) * z1 * z2) + (z0 + z0 + 1) := by ac_rfl
        _ = -z0 + (z0 + z0 + 1) := by rw [e0]
        _ = (-z0 + z0) + (z0 + 1) := by ac_rfl
        _ = z0 + 1 := by rw [f_neg_add, f_zero_add]
    have eq1 : -(t / (2 : K)) * c0 + c1 / (2 : K) = z1 := by
      have hc1 : c1 = t * u0 + (2 : K) * z1 := by
        change z2 * z2 + (2 : K) * (z0 + 1) * z1 = t * (z0 + 1) + (2 : K) * z1
        rw [f_left_distrib, f_mul_one, f_right_distrib]
        calc z2 * z2 + ((2 : K) * z0 * z1 + (2 : K) * z1)
            = (z2 * z2 + (2 : K) * z0 * z1) + (2 : K) * z1 := by ac_rfl
          _ = t * (z0 + 1) + (2 : K) * z1 := by rw [e1]
      rw [eq0, hc1]
      apply f_mul_left_cancel h2
      rw [f_left_distrib, ← f_mul_assoc, f_mul_neg, f_mul_div_cancel t 2 h2,
          f_mul_div_cancel (t * u0 + (2 : K) * z1) 2 h2, f_neg_mul, ← f_add_assoc, f_neg_add, f_zero_add]
    have eq2 : ((2 : K) * (2 : K)) / ((3 : K) * (3 : K)) * c2 = z2 := by
      have h1_8 : (1 : K) + (2 : K) * ((2 : K) * (2 : K)) = (3 : K) * (3 : K) := by
        rw [f_three_eq, f_two_eq]; repeat rw [f_left_distrib]; repeat rw [f_right_distrib]
        simp only [f_one_mul]; ac_rfl
      have hc2 : ((2 : K) * (2 : K)) * c2 = ((3 : K) * (3 : K)) * z2 := by
        change ((2 : K) * (2 : K)) * (z1 * z1 + (2 : K) * (z0 + 1) * z2) = ((3 : K) * (3 : K)) * z2
        rw [f_left_distrib (2 : K) z0 1, f_mul_one, f_right_distrib]
        have hstep : z1 * z1 + ((2 : K) * z0 * z2 + (2 : K) * z2) = z2 / ((2 : K) * (2 : K)) + (2 : K) * z2 := by
          calc z1 * z1 + ((2 : K) * z0 * z2 + (2 : K) * z2)
              = (z1 * z1 + (2 : K) * z0 * z2) + (2 : K) * z2 := by ac_rfl
            _ = z2 / ((2 : K) * (2 : K)) + (2 : K) * z2 := by rw [e2]
        rw [hstep, f_left_distrib, f_mul_div_cancel z2 ((2 : K) * (2 : K)) h4]
        calc z2 + (2 : K) * (2 : K) * ((2 : K) * z2)
            = ((1 : K) + (2 : K) * ((2 : K) * (2 : K))) * z2 := by
              rw [f_right_distrib, f_one_mul]; congr 1; ac_rfl
          _ = ((3 : K) * (3 : K)) * z2 := by rw [h1_8]
      apply f_mul_left_cancel h9
      rw [← f_mul_assoc, f_mul_div_cancel _ _ h9, hc2]
    -- Now applyCircT ω t (x0^2) (x1^2) (x2^2) = idft (u0, z1, z2) = (x0, x1, x2)!
    have hact : applyCircT ω t (x0 * x0) (x1 * x1) (x2 * x2) = (x0, x1, x2) := by
      rw [eq0] at eq1
      simp only [applyCircT, hdft_sq.1, hdft_sq.2.1, hdft_sq.2.2, eq0, eq1, eq2]
      rw [← hx0, ← hx1, ← hx2]
    exact ⟨hm.1.trans (congrArg Prod.fst hact),
           hm.2.1.trans (congrArg (fun p => p.2.1) hact),
           hm.2.2.trans (congrArg (fun p => p.2.2) hact)⟩

/-- **Conjecture 6 (`c:uniqueidemp`), n = 3, m = 2**:
    At `t = 0`, `evo3CircClean ω 0` is a perfect 3D evolution algebra whose ONLY idempotents
    are `(0, 0, 0)` and `(1, 1, 1)` (a UNIQUE non-zero idempotent)! -/
theorem evo3CircClean_zero_unique_idemp (ω : K) (hω : ω * ω + ω + 1 = 0) (x0 x1 x2 : K) :
    (evo3CircClean ω 0).IsIdemp x0 x1 x2 ↔ (x0 = 0 ∧ x1 = 0 ∧ x2 = 0) ∨ (x0 = 1 ∧ x1 = 1 ∧ x2 = 1) := by
  rw [evo3CircClean_idemp_dft ω 0 x0 x1 x2 hω]
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
  have h9 : (3 : K) * (3 : K) ≠ 0 := f_mul_ne_zero h3 h3
  constructor
  · intro ⟨e0, e1, e2⟩
    rw [f_zero_mul] at e1
    let z0 := dft0 (x0 - 1) (x1 - 1) (x2 - 1)
    let z1 := dft1 ω (x0 - 1) (x1 - 1) (x2 - 1)
    let z2 := dft2 ω (x0 - 1) (x1 - 1) (x2 - 1)
    change z0 * z0 + (2 : K) * z1 * z2 = -z0 at e0
    change z2 * z2 + (2 : K) * z0 * z1 = 0 at e1
    change z1 * z1 + (2 : K) * z0 * z2 = z2 / ((2 : K) * (2 : K)) at e2
    have hz2 : z2 = 0 := by
      by_cases h : z2 = 0
      · exact h
      · -- Multiply e1 by z1: z1 * z2^2 = -2 * z0 * z1^2
        -- From e2: z1^2 = z2 * (1/4 - 2*z0)
        -- So z1 * z2^2 = -2 * z0 * z2 * (1/4 - 2*z0) => z1 * z2 = 4*z0^2 - z0/2!
        have hz1sq : z1 * z1 = z2 * ((1 : K) / ((2 : K) * (2 : K)) - (2 : K) * z0) := by
          apply f_add_right_cancel (a := (2 : K) * z0 * z2)
          rw [e2, f_left_distrib_sub, f_sub_eq, f_add_assoc]
          have h1 : -(z2 * ((2 : K) * z0)) + (2 : K) * z0 * z2 = 0 := by
            have : z2 * ((2 : K) * z0) = (2 : K) * z0 * z2 := by ac_rfl
            rw [this, f_neg_add]
          rw [h1, f_add_zero, f_div_eq z2, f_div_eq 1, f_one_mul]
        have hz2sq : z2 * z2 = -((2 : K) * z0 * z1) := f_neg_unique (by rw [f_add_comm]; exact e1)
        have hmul : z1 * (z2 * z2) = -((2 : K) * z0 * (z1 * z1)) := by
          rw [hz2sq, f_mul_neg]; congr 1; ac_rfl
        rw [hz1sq] at hmul
        have hdiv : z1 * z2 = -((2 : K) * z0 * ((1 : K) / ((2 : K) * (2 : K)) - (2 : K) * z0)) := by
          apply f_mul_right_cancel h
          calc (z1 * z2) * z2 = z1 * (z2 * z2) := by ac_rfl
            _ = -((2 : K) * z0 * (z2 * ((1 : K) / ((2 : K) * (2 : K)) - (2 : K) * z0))) := hmul
            _ = -((2 : K) * z0 * ((1 : K) / ((2 : K) * (2 : K)) - (2 : K) * z0)) * z2 := by
              rw [f_neg_mul]; congr 1; ac_rfl
        -- Plug hdiv into e0: z0^2 + 2 * (z1*z2) = -z0 => 9*z0^2 = 0!
        have h2z1z2 : (2 : K) * z1 * z2 = (2 : K) * (2 : K) * (2 : K) * (z0 * z0) - z0 := by
          have : (2 : K) * z1 * z2 = (2 : K) * (z1 * z2) := by ac_rfl
          rw [this, hdiv, f_mul_neg, f_left_distrib_sub, f_left_distrib_sub,
              f_sub_eq, f_neg_add_rev, f_neg_neg]
          have t1 : (2 : K) * ((2 : K) * z0 * ((1 : K) / ((2 : K) * (2 : K)))) = z0 := by
            calc (2 : K) * ((2 : K) * z0 * ((1 : K) / ((2 : K) * (2 : K))))
                = z0 * (((2 : K) * (2 : K)) * ((1 : K) / ((2 : K) * (2 : K)))) := by ac_rfl
              _ = z0 := by rw [f_mul_div_cancel 1 ((2 : K) * (2 : K)) h4, f_mul_one]
          have t2 : (2 : K) * ((2 : K) * z0 * ((2 : K) * z0)) = (2 : K) * (2 : K) * (2 : K) * (z0 * z0) := by ac_rfl
          rw [t1, t2, f_add_comm, f_sub_eq]
        rw [h2z1z2, f_sub_eq] at e0
        have h9z0 : ((3 : K) * (3 : K)) * (z0 * z0) = 0 := by
          have h1_8 : (1 : K) + (2 : K) * (2 : K) * (2 : K) = (3 : K) * (3 : K) := by
            rw [f_three_eq, f_two_eq]; repeat rw [f_left_distrib]; repeat rw [f_right_distrib]
            simp only [f_one_mul]; ac_rfl
          have h0 : z0 * z0 + (2 : K) * (2 : K) * (2 : K) * (z0 * z0) = 0 := by
            apply f_add_right_cancel (a := -z0)
            rw [f_zero_add, f_add_assoc, e0]
          rw [← h1_8, f_right_distrib, f_one_mul]; exact h0
        have hz0 : z0 = 0 := by
          cases f_mul_eq_zero h9z0 with
          | inl hc => exact absurd hc h9
          | inr hsq => cases f_mul_eq_zero hsq with | inl h0 => exact h0 | inr h0 => exact h0
        rw [hz0, f_mul_zero, f_zero_mul, f_add_zero] at e1
        cases f_mul_eq_zero e1 with | inl h0 => exact absurd h0 h | inr h0 => exact absurd h0 h
    have hz1 : z1 = 0 := by
      rw [hz2, f_mul_zero, f_add_zero, f_div_eq, f_zero_mul] at e2
      cases f_mul_eq_zero e2 with | inl h0 => exact h0 | inr h0 => exact h0
    rw [hz1, hz2, f_mul_zero, f_add_zero] at e0
    have hz0 : z0 = 0 ∨ z0 = -(1 : K) := by
      have hfac : z0 * (z0 + 1) = 0 := by
        rw [f_left_distrib, f_mul_one, e0, f_neg_add]
      cases f_mul_eq_zero hfac with
      | inl h0 => exact Or.inl h0
      | inr h1 => exact Or.inr (f_neg_unique (by rw [f_add_comm]; exact h1))
    have hid := idft_eq ω hω (x0 - 1) (x1 - 1) (x2 - 1)
    change z0 + z1 + z2 = x0 - 1 ∧ z0 + ω * z1 + ω * ω * z2 = x1 - 1 ∧ z0 + ω * ω * z1 + ω * z2 = x2 - 1 at hid
    rw [hz1, hz2] at hid
    simp only [f_mul_zero, f_add_zero] at hid
    cases hz0 with
    | inl h0 =>
      right
      rw [h0] at hid
      exact ⟨(f_sub_eq_zero.mp hid.1.symm), (f_sub_eq_zero.mp hid.2.1.symm), (f_sub_eq_zero.mp hid.2.2.symm)⟩
    | inr h1 =>
      left
      rw [h1] at hid
      have to0 : ∀ a : K, -(1 : K) = a - 1 → a = 0 := by
        intro a ha
        apply f_add_right_cancel (a := -(1 : K))
        rw [f_zero_add, ← f_sub_eq]; exact ha.symm
      exact ⟨to0 x0 hid.1, to0 x1 hid.2.1, to0 x2 hid.2.2⟩
  · intro h
    cases h with
    | inl h0 =>
      rcases h0 with ⟨rfl, rfl, rfl⟩
      have hsub : (0 : K) - 1 = -1 := by rw [f_sub_eq, f_zero_add]
      have hd := dft_idft ω hω (-1) 0 0
      simp only [f_mul_zero, f_add_zero] at hd
      rw [hsub, hd.1, hd.2.1, hd.2.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [f_neg_mul_neg, f_one_mul, f_mul_zero, f_add_zero, f_neg_neg]
      · rw [f_zero_mul, f_mul_zero, f_zero_add, f_zero_mul]
      · rw [f_zero_mul, f_mul_zero, f_zero_add, f_div_eq, f_zero_mul]
    | inr h1 =>
      rcases h1 with ⟨rfl, rfl, rfl⟩
      have hsub : (1 : K) - 1 = 0 := f_sub_self 1
      have hd := dft_idft ω hω 0 0 0
      simp only [f_mul_zero, f_add_zero] at hd
      rw [hsub, hd.1, hd.2.1, hd.2.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [f_zero_mul, f_mul_zero, f_zero_add, f_neg_zero]
      · rw [f_zero_mul, f_mul_zero, f_zero_add, f_zero_mul]
      · rw [f_zero_mul, f_mul_zero, f_zero_add, f_div_eq, f_zero_mul]

/-- **Key Algebraic Elimination for `A_3(t)` (`t ≠ 0`)**:
    Every non-zero idempotent `(x0, x1, x2)` of `evo3CircClean ω t` satisfies
    `729 * z0^7 = t^3 * (z0 + 1)^2 * (1 - 8 * z0)^2`, where `z0 = dft0 (x0 - 1) (x1 - 1) (x2 - 1)`
    with `z0 ≠ 0`, `z0 + 1 ≠ 0`, and `1 - 8 * z0 ≠ 0`! -/
theorem evo3CircClean_nonzero_idemp_eq7 (ω t x0 x1 x2 : K) (hω : ω * ω + ω + 1 = 0)
    (ht : t ≠ 0) (hnz : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0)
    (hid : (evo3CircClean ω t).IsIdemp x0 x1 x2) :
    let z0 := dft0 (x0 - 1) (x1 - 1) (x2 - 1)
    let c9 : K := (3 : K) * (3 : K)
    let c8 : K := (2 : K) * (2 : K) * (2 : K)
    z0 ≠ 0 ∧ (z0 + 1) ≠ 0 ∧ (1 - c8 * z0) ≠ 0 ∧
    (c9 * c9 * c9) * (z0 ^ 7) = (t ^ 3) * ((z0 + 1) ^ 2) * ((1 - c8 * z0) ^ 2) := by
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
  have h9 : (3 : K) * (3 : K) ≠ 0 := f_mul_ne_zero h3 h3
  have hdft := (evo3CircClean_idemp_dft ω t x0 x1 x2 hω).mp hid
  let z0 := dft0 (x0 - 1) (x1 - 1) (x2 - 1)
  let z1 := dft1 ω (x0 - 1) (x1 - 1) (x2 - 1)
  let z2 := dft2 ω (x0 - 1) (x1 - 1) (x2 - 1)
  have e0 : z0 * z0 + (2 : K) * z1 * z2 = -z0 := hdft.1
  have e1 : z2 * z2 + (2 : K) * z0 * z1 = t * (z0 + 1) := hdft.2.1
  have e2 : z1 * z1 + (2 : K) * z0 * z2 = z2 / ((2 : K) * (2 : K)) := hdft.2.2
  -- First prove z2 ≠ 0!
  have hz2_ne : z2 ≠ 0 := by
    intro hz2
    rw [hz2, f_mul_zero, f_add_zero, f_div_eq, f_zero_mul] at e2
    have hz1 : z1 = 0 := by cases f_mul_eq_zero e2 with | inl h => exact h | inr h => exact h
    rw [hz2, hz1, f_zero_mul, f_mul_zero, f_zero_add] at e1
    have hu0 : z0 + 1 = 0 := by
      cases f_mul_eq_zero e1.symm with
      | inl h => exact absurd h ht
      | inr h => exact h
    have hz0 : z0 = -(1 : K) := f_neg_unique (by rw [f_add_comm]; exact hu0)
    have hback := idft_eq ω hω (x0 - 1) (x1 - 1) (x2 - 1)
    change z0 + z1 + z2 = x0 - 1 ∧ z0 + ω * z1 + ω * ω * z2 = x1 - 1 ∧ z0 + ω * ω * z1 + ω * z2 = x2 - 1 at hback
    rw [hz0, hz1, hz2] at hback
    simp only [f_mul_zero, f_add_zero] at hback
    have to0 : ∀ a : K, -(1 : K) = a - 1 → a = 0 := fun a ha => by
      apply f_add_right_cancel (a := -(1 : K)); rw [f_zero_add, ← f_sub_eq]; exact ha.symm
    rcases hnz with h | h | h
    · exact h (to0 x0 hback.1)
    · exact h (to0 x1 hback.2.1)
    · exact h (to0 x2 hback.2.2)
  -- From e0: 2 * z1 * z2 = -z0 * (z0 + 1)
  have h2z1z2 : (2 : K) * z1 * z2 = -(z0 * (z0 + 1)) := by
    apply f_add_left_cancel (a := z0 * z0)
    rw [e0, f_left_distrib, f_mul_one, f_neg_add_rev, ← f_add_assoc, f_add_neg, f_zero_add]
  -- Multiply e2 by 4 * z2^2: (2*z1*z2)^2 = z2^3 * (1 - 8*z0)
  let c8 : K := (2 : K) * (2 : K) * (2 : K)
  let c9 : K := (3 : K) * (3 : K)
  have hcube : (z0 * (z0 + 1)) * (z0 * (z0 + 1)) = (z2 * z2 * z2) * (1 - c8 * z0) := by
    have h4e2 := congrArg (fun a => ((2 : K) * (2 : K)) * (z2 * z2) * a) e2
    rw [f_left_distrib] at h4e2
    have hl1 : ((2 : K) * (2 : K)) * (z2 * z2) * (z1 * z1) = ((2 : K) * z1 * z2) * ((2 : K) * z1 * z2) := by ac_rfl
    have hl2 : ((2 : K) * (2 : K)) * (z2 * z2) * ((2 : K) * z0 * z2) = (z2 * z2 * z2) * (c8 * z0) := by
      simp only [c8]; ac_rfl
    have hr : ((2 : K) * (2 : K)) * (z2 * z2) * (z2 / ((2 : K) * (2 : K))) = z2 * z2 * z2 := by
      calc ((2 : K) * (2 : K)) * (z2 * z2) * (z2 / ((2 : K) * (2 : K)))
          = (z2 * z2) * (((2 : K) * (2 : K)) * (z2 / ((2 : K) * (2 : K)))) := by ac_rfl
        _ = (z2 * z2) * z2 := by rw [f_mul_div_cancel z2 ((2 : K) * (2 : K)) h4]
    rw [hl1, hl2, hr, h2z1z2, f_neg_mul_neg] at h4e2
    apply f_add_right_cancel (a := (z2 * z2 * z2) * (c8 * z0))
    rw [h4e2, f_left_distrib_sub, f_mul_one, f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
  -- Next prove z0 ≠ 0, z0 + 1 ≠ 0, 1 - 8*z0 ≠ 0!
  have hz0_ne : z0 ≠ 0 := by
    intro hz0
    rw [hz0, f_zero_mul, f_zero_mul, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero, f_mul_one] at hcube
    exact f_mul_ne_zero (f_mul_ne_zero hz2_ne hz2_ne) hz2_ne hcube.symm
  have hu0_ne : z0 + 1 ≠ 0 := by
    intro hu0
    rw [hu0, f_mul_zero, f_zero_mul] at hcube
    -- Also from e1: z2^2 + 2*z0*z1 = 0, and h2z1z2: 2*z1*z2 = 0 => z1 = 0 => z2^2 = 0!
    rw [hu0, f_mul_zero, f_neg_zero] at h2z1z2
    have hz1 : z1 = 0 := by
      cases f_mul_eq_zero h2z1z2 with
      | inl h => cases f_mul_eq_zero h with | inl h' => exact absurd h' h2 | inr h' => exact h'
      | inr h => exact absurd h hz2_ne
    rw [hz1, f_mul_zero, f_add_zero, hu0, f_mul_zero] at e1
    exact f_mul_ne_zero hz2_ne hz2_ne e1
  have h18_ne : 1 - c8 * z0 ≠ 0 := by
    intro h18
    rw [h18, f_mul_zero] at hcube
    exact f_mul_ne_zero (f_mul_ne_zero hz0_ne hu0_ne) (f_mul_ne_zero hz0_ne hu0_ne) hcube
  -- Multiply e1 by z2: z2^3 + z0 * (2*z1*z2) = t * (z0 + 1) * z2
  -- => z2^3 - z0^2 * (z0 + 1) = t * (z0 + 1) * z2
  -- Multiply by (1 - c8 * z0) and substitute z2^3 * (1 - c8*z0) = z0^2 * (z0+1)^2:
  -- => z0^2 * (z0 + 1)^2 - z0^2 * (z0 + 1) * (1 - c8 * z0) = t * (z0 + 1) * z2 * (1 - c8 * z0)
  -- => c9 * z0^3 * (z0 + 1) = t * (z0 + 1) * z2 * (1 - c8 * z0)
  -- Cancel (z0 + 1) ≠ 0: c9 * z0^3 = t * z2 * (1 - c8 * z0)!
  have hz2_lin : c9 * (z0 * z0 * z0) = t * z2 * (1 - c8 * z0) := by
    have he1z2 : z2 * z2 * z2 - (z0 * z0) * (z0 + 1) = t * (z0 + 1) * z2 := by
      have h := congrArg (fun a => a * z2) e1
      rw [f_right_distrib] at h
      have hm : (2 : K) * z0 * z1 * z2 = z0 * ((2 : K) * z1 * z2) := by ac_rfl
      rw [hm, h2z1z2, f_mul_neg, ← f_mul_assoc, ← f_sub_eq] at h
      exact h
    have hmul := congrArg (fun a => a * (1 - c8 * z0)) he1z2
    rw [f_right_distrib_sub, ← hcube] at hmul
    -- LHS = (z0*(z0+1))^2 - z0^2*(z0+1)*(1 - 8*z0) = (z0+1) * (9 * z0^3)
    have h1_8 : (1 : K) + c8 = c9 := by
      simp only [c8, c9]; rw [f_three_eq, f_two_eq]
      repeat rw [f_left_distrib]; repeat rw [f_right_distrib]
      simp only [f_one_mul]; ac_rfl
    have hlhs : (z0 * (z0 + 1)) * (z0 * (z0 + 1)) - (z0 * z0) * (z0 + 1) * (1 - c8 * z0)
        = (z0 + 1) * (c9 * (z0 * z0 * z0)) := by
      calc (z0 * (z0 + 1)) * (z0 * (z0 + 1)) - (z0 * z0) * (z0 + 1) * (1 - c8 * z0)
          = ((z0 * z0) * (z0 + 1)) * (z0 + 1) - ((z0 * z0) * (z0 + 1)) * (1 - c8 * z0) := by
            congr 1; ac_rfl
        _ = ((z0 * z0) * (z0 + 1)) * ((z0 + 1) - (1 - c8 * z0)) := by rw [← f_left_distrib_sub]
        _ = ((z0 * z0) * (z0 + 1)) * (c9 * z0) := by
            congr 1
            rw [f_sub_eq, f_sub_eq, f_neg_add_rev, f_neg_neg, ← h1_8, f_right_distrib, f_one_mul]
            calc z0 + 1 + (-1 + c8 * z0) = (z0 + c8 * z0) + (1 + -1) := by ac_rfl
              _ = z0 + c8 * z0 := by rw [f_add_neg, f_add_zero]
        _ = (z0 + 1) * (c9 * (z0 * z0 * z0)) := by ac_rfl
    rw [hlhs] at hmul
    have hrhs : t * (z0 + 1) * z2 * (1 - c8 * z0) = (z0 + 1) * (t * z2 * (1 - c8 * z0)) := by ac_rfl
    rw [hrhs] at hmul
    exact f_mul_left_cancel hu0_ne hmul
  -- Cube hz2_lin: (c9^3) * z0^9 = t^3 * z2^3 * (1 - c8*z0)^3
  -- Substitute z2^3 * (1 - c8*z0) = z0^2 * (z0+1)^2, and cancel z0^2 ≠ 0!
  refine ⟨hz0_ne, hu0_ne, h18_ne, ?_⟩
  have hpow7 : ∀ a : K, a ^ 7 = a * a * a * a * a * a * a := fun a => by
    simp only [HPow.hPow, fpow, f_one_mul]
  have hpow3 : ∀ a : K, a ^ 3 = a * a * a := fun a => by
    simp only [HPow.hPow, fpow, f_one_mul]
  have hpow2 : ∀ a : K, a ^ 2 = a * a := fun a => by
    simp only [HPow.hPow, fpow, f_one_mul]
  rw [hpow7, hpow3, hpow2, hpow2]
  apply f_mul_right_cancel (f_mul_ne_zero hz0_ne hz0_ne)
  calc (c9 * c9 * c9) * (z0 * z0 * z0 * z0 * z0 * z0 * z0) * (z0 * z0)
      = (c9 * (z0 * z0 * z0)) * (c9 * (z0 * z0 * z0)) * (c9 * (z0 * z0 * z0)) := by ac_rfl
    _ = (t * z2 * (1 - c8 * z0)) * (t * z2 * (1 - c8 * z0)) * (t * z2 * (1 - c8 * z0)) := by
        rw [hz2_lin]
    _ = (t * t * t) * ((z2 * z2 * z2) * (1 - c8 * z0)) * ((1 - c8 * z0) * (1 - c8 * z0)) := by ac_rfl
    _ = (t * t * t) * ((z0 * (z0 + 1)) * (z0 * (z0 + 1))) * ((1 - c8 * z0) * (1 - c8 * z0)) := by
        rw [← hcube]
    _ = (t * t * t) * ((z0 + 1) * (z0 + 1)) * ((1 - c8 * z0) * (1 - c8 * z0)) * (z0 * z0) := by ac_rfl

end Circulant3D

/-! ## Section 4: Rationals `Q` and Non-Archimedean Valuation Obstruction for `A_3(t)` -/

section RationalsAndValuation

/-- Raw rational pair `(num, den)` with `den > 0`. -/
structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QEquiv_refl (a : QRaw) : QEquiv a a := rfl
theorem QEquiv_symm {a b : QRaw} (h : QEquiv a b) : QEquiv b a := h.symm
theorem QEquiv_trans {a b c : QRaw} (hab : QEquiv a b) (hbc : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

def QSetoid : Setoid QRaw := ⟨QEquiv, ⟨QEquiv_refl, QEquiv_symm, QEquiv_trans⟩⟩

/-- Rational numbers `Q`, constructed from first principles. -/
def Q : Type := Quotient QSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QSetoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.zero : Q := Q.ofInt 0
def Q.one : Q := Q.ofInt 1

def Q.addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def Q.mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.invRaw (a : QRaw) : QRaw :=
  if h : a.num > 0 then ⟨a.den, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem Q.addRaw_resp {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (Q.addRaw a1 b1) (Q.addRaw a2 b2) := by
  unfold QEquiv Q.addRaw at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  rw [t1, t2]

private theorem Q.negRaw_resp {a1 a2 : QRaw} (ha : QEquiv a1 a2) :
    QEquiv (Q.negRaw a1) (Q.negRaw a2) := by
  unfold QEquiv Q.negRaw at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem Q.mulRaw_resp {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (Q.mulRaw a1 b1) (Q.mulRaw a2 b2) := by
  unfold QEquiv Q.mulRaw at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

private theorem Q.invRaw_resp {a1 a2 : QRaw} (ha : QEquiv a1 a2) :
    QEquiv (Q.invRaw a1) (Q.invRaw a2) := by
  unfold QEquiv Q.invRaw at *
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  split
  · rename_i h1
    have h2 : a2.num > 0 := by
      have hpos : a1.num * (a2.den : Int) > 0 := Int.mul_pos h1 hd2
      rw [ha] at hpos
      exact Classical.byContradiction fun hle => by
        have : a2.num * (a1.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    simp only [h2, ↓reduceDIte]
    have e1 : ((a1.num.toNat : Nat) : Int) = a1.num := by omega
    have e2 : ((a2.num.toNat : Nat) : Int) = a2.num := by omega
    rw [e1, e2, Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num]
    exact ha.symm
  · rename_i h1
    split
    · rename_i h1n
      have h2n : a2.num < 0 := by
        have hneg : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hneg
        exact Classical.byContradiction fun hge => by
          have : a2.num * (a1.den : Int) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          omega
      have h2np : ¬(a2.num > 0) := by omega
      simp only [h2np, h2n, ↓reduceDIte]
      have e1 : (((-a1.num).toNat : Nat) : Int) = -a1.num := by omega
      have e2 : (((-a2.num).toNat : Nat) : Int) = -a2.num := by omega
      rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num]
      exact ha.symm
    · rename_i h1n
      have hz1 : a1.num = 0 := by omega
      have hz2 : a2.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        cases Int.mul_eq_zero.mp ha.symm with
        | inl h => exact h
        | inr h => omega
      have h2p : ¬(a2.num > 0) := by omega
      have h2n : ¬(a2.num < 0) := by omega
      simp only [h2p, h2n, ↓reduceDIte]

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (Q.addRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (Q.addRaw_resp ha hb))
def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (Q.negRaw a))
  (fun _ _ ha => Quotient.sound (Q.negRaw_resp ha))
def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (Q.mulRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (Q.mulRaw_resp ha hb))
def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (Q.invRaw a))
  (fun _ _ ha => Quotient.sound (Q.invRaw_resp ha))

def Q.leRaw (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def Q.ltRaw (a b : QRaw) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem Q.leRaw_resp {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    Q.leRaw a1 b1 = Q.leRaw a2 b2 := by
  apply propext
  unfold Q.leRaw QEquiv at *
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  have he1 : (0 : Int) < b1.den := by have := b1.den_pos; omega
  have he2 : (0 : Int) < b2.den := by have := b2.den_pos; omega
  constructor
  · intro h
    have hmul : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        ≤ b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 he2))
    have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
      calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
        _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
        _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    have hr : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
      calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
        _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
        _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd1 he1)
  · intro h
    have hmul : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        ≤ b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd1 he1))
    have hl : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
      calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (a2.num * (a1.den : Int)) * ((b2.den : Int) * (b1.den : Int)) := by ac_rfl
        _ = (a1.num * (a2.den : Int)) * ((b2.den : Int) * (b1.den : Int)) := by rw [ha]
        _ = (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    have hr : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
      calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
          = (b2.num * (b1.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by ac_rfl
        _ = (b1.num * (b2.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by rw [hb]
        _ = (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd2 he2)

def Q.le : Q → Q → Prop := Quotient.lift₂ Q.leRaw (fun _ _ _ _ ha hb => Q.leRaw_resp ha hb)
def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

instance : Field Q where
  zero := Q.zero
  one := Q.one
  add := Q.add
  neg := Q.neg
  mul := Q.mul
  inv := Q.inv
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.addRaw
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1; (· ac_rfl); congr 1 <;> ac_rfl
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.addRaw
    simp only [Int.natCast_mul]
    rw [Int.add_comm (x.num * (y.den : Int)), Int.mul_comm (x.den : Int) (y.den : Int)]
  zero_add := by
    intro a
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.addRaw
    simp only [Int.zero_mul, Int.zero_add, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
  add_neg := by
    intro a
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.addRaw Q.negRaw
    simp only [Int.neg_mul, Int.add_right_neg, Int.zero_mul]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.mulRaw
    simp only [Int.natCast_mul, Int.mul_assoc]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.mulRaw
    simp only [Int.natCast_mul]; ac_rfl
  one_mul := by
    intro a
    refine Quotient.inductionOn a fun x => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.mulRaw
    simp only [Int.one_mul, Int.natCast_mul, Int.ofNat_one]
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
    change QEquiv _ _; unfold QEquiv Q.mulRaw Q.addRaw
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  one_ne_zero := by
    intro h
    have hq : (1 : Int) * (1 : Int) = (0 : Int) * (1 : Int) := Quotient.exact h
    omega
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
    change QEquiv _ _; unfold QEquiv Q.mulRaw Q.invRaw
    have hnz : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change QEquiv _ _; unfold QEquiv
      simp only [h0, Int.zero_mul]
    split
    · rename_i hp
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
      have e : ((x.num.toNat : Nat) : Int) = x.num := by omega
      rw [e, Int.mul_comm]
    · rename_i hp
      have hn : x.num < 0 := by omega
      simp only [hn, ↓reduceDIte, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
      have e : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
      rw [e, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem Q_le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem Q_le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) hab hbc
  change Q.leRaw x z
  change Q.leRaw x y at h1
  change Q.leRaw y z at h2
  unfold Q.leRaw at *
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hz : (0 : Int) < z.den := by have := z.den_pos; omega
  have h1' : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have h2' : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have heq1 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
  have heq2 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by ac_rfl
  have heq3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
  rw [heq2, heq1] at h1'
  rw [heq3] at h2'
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1' h2') hy

theorem Q_le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_) hab hba
  change Q.leRaw x y at h1; change Q.leRaw y x at h2
  unfold Q.leRaw at h1 h2; change QEquiv x y; unfold QEquiv
  exact Int.le_antisymm h1 h2

theorem Q_le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change Q.leRaw x y ∨ Q.leRaw y x
  unfold Q.leRaw
  exact Int.le_total _ _

theorem Q_lt_iff {a b : Q} : a < b ↔ a ≤ b ∧ a ≠ b := Iff.rfl

theorem Q_not_le_of_lt {a b : Q} (h : a < b) : ¬ (b ≤ a) := by
  intro hle
  exact h.2 (Q_le_antisymm h.1 hle)

theorem Q_lt_of_not_le {a b : Q} (h : ¬ (b ≤ a)) : a < b := by
  cases Q_le_total a b with
  | inl hle => exact ⟨hle, fun heq => h (heq ▸ Q_le_refl b)⟩
  | inr hle => exact absurd hle h

theorem Q_lt_irrefl (a : Q) : ¬ (a < a) := fun h => h.2 rfl

theorem Q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  ⟨Q_le_trans hab.1 hbc.1, fun heq => Q_not_le_of_lt hab (heq ▸ hbc.1)⟩

theorem Q_add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) h
  change Q.leRaw (Q.addRaw x z) (Q.addRaw y z)
  change Q.leRaw x y at hxy
  unfold Q.leRaw Q.addRaw at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have hd : (0 : Int) < (z.den : Int) * (z.den : Int) := by
    have hz : (0 : Int) < z.den := by have := z.den_pos; omega
    exact Int.mul_pos hz hz
  have h1 : x.num * (z.den : Int) * ((y.den : Int) * (z.den : Int))
      = (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
  have h2 : y.num * (z.den : Int) * ((x.den : Int) * (z.den : Int))
      = (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
  have h3 : z.num * (x.den : Int) * ((y.den : Int) * (z.den : Int))
      = z.num * (y.den : Int) * ((x.den : Int) * (z.den : Int)) := by ac_rfl
  rw [h1, h2, h3]
  exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hd)) _

theorem Q_add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c :=
  ⟨Q_add_le_add_right h.1 c, fun heq => h.2 (f_add_right_cancel heq)⟩

theorem Q_add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := Q_add_le_add_right hab c
  have h2 : b + c ≤ b + d := by rw [f_add_comm b c, f_add_comm b d]; exact Q_add_le_add_right hcd b
  exact Q_le_trans h1 h2

theorem Q_add_lt_add_of_le_of_lt {a b c d : Q} (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by
  have h1 : a + c ≤ b + c := Q_add_le_add_right hab c
  have h2 : b + c < b + d := by rw [f_add_comm b c, f_add_comm b d]; exact Q_add_lt_add_right hcd b
  exact ⟨Q_le_trans h1 h2.1, fun heq => Q_not_le_of_lt h2 (heq ▸ h1)⟩

theorem Q_zero_lt_one : (0 : Q) < (1 : Q) := by
  refine ⟨?_, f_one_ne_zero.symm⟩
  show (0 : Int) * (1 : Int) ≤ (1 : Int) * (1 : Int)
  omega

/-- A `Q`-valued non-archimedean valuation on a field `K`. -/
structure ValuationQ (K : Type u) [Field K] where
  val : K → Q
  val_mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b
  val_add_ge_min : ∀ a b : K, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
    (val a ≤ val b → val a ≤ val (a + b)) ∧ (val b ≤ val a → val b ≤ val (a + b))
  val_add_eq_of_lt : ∀ a b : K, a ≠ 0 → b ≠ 0 → val a < val b → a + b ≠ 0 ∧ val (a + b) = val a
  val_neg : ∀ a : K, a ≠ 0 → val (-a) = val a
  val_one : val 1 = 0

/-- **Valuation Obstruction Theorem**:
    Over ANY field `K` (`char ≠ 2, 3`) with `ω^2 + ω + 1 = 0`, `t ≠ 0`, and a `Q`-valued
    non-archimedean valuation `v` satisfying `v(2) = 0`, `v(3) = 0`, `v(t) = 1`, and
    `∀ x ≠ 0, 7 * v(x) ≠ 3`, the 3D perfect evolution algebra `evo3CircClean ω t` has
    NO non-zero idempotent, hence `¬ InF3 K`! -/
theorem not_inF3_of_valuation {K : Type u} [Field K] [CharNe2 K] [CharNe3 K]
    (ω t : K) (hω : ω * ω + ω + 1 = 0) (ht : t ≠ 0)
    (v : ValuationQ K)
    (hv2 : v.val (2 : K) = 0)
    (hv3 : v.val (3 : K) = 0)
    (hvt : v.val t = 1)
    (hno37 : ∀ x : K, x ≠ 0 → (7 : Q) * v.val x ≠ (3 : Q)) :
    ¬ InF3 K := by
  intro hF3
  have hperf := evo3CircClean_isPerfect ω t hω
  obtain ⟨x0, x1, x2, hnz, hid⟩ := hF3 (evo3CircClean ω t) hperf
  have heq7 := evo3CircClean_nonzero_idemp_eq7 ω t x0 x1 x2 hω ht hnz hid
  let z0 := dft0 (x0 - 1) (x1 - 1) (x2 - 1)
  let c8 : K := (2 : K) * (2 : K) * (2 : K)
  let c9 : K := (3 : K) * (3 : K)
  have hz0 : z0 ≠ 0 := heq7.1
  have hu0 : z0 + 1 ≠ 0 := heq7.2.1
  have h18 : 1 - c8 * z0 ≠ 0 := heq7.2.2.1
  have hpow : (c9 * c9 * c9) * (z0 ^ 7) = (t ^ 3) * ((z0 + 1) ^ 2) * ((1 - c8 * z0) ^ 2) := heq7.2.2.2
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have hc8_ne : c8 ≠ 0 := f_mul_ne_zero (f_mul_ne_zero h2 h2) h2
  have hc9_ne : c9 ≠ 0 := f_mul_ne_zero h3 h3
  have hc8_val : v.val c8 = 0 := by
    show v.val ((2 : K) * 2 * 2) = 0
    rw [v.val_mul _ _ (f_mul_ne_zero h2 h2) h2, v.val_mul _ _ h2 h2, hv2, f_zero_add, f_zero_add]
  have hc9_val : v.val c9 = 0 := by
    show v.val ((3 : K) * 3) = 0
    rw [v.val_mul _ _ h3 h3, hv3, f_zero_add]
  have hc729_val : v.val (c9 * c9 * c9) = 0 := by
    rw [v.val_mul _ _ (f_mul_ne_zero hc9_ne hc9_ne) hc9_ne, v.val_mul _ _ hc9_ne hc9_ne, hc9_val, f_zero_add, f_zero_add]
  -- Helper: v(a^n) = n * v(a)
  have val_pow : ∀ (a : K) (ha : a ≠ 0) (n : Nat), v.val (a ^ n) = ofNatF n * v.val a := by
    intro a ha n
    induction n with
    | zero =>
      rw [f_pow_zero, v.val_one]
      show (0 : Q) = (0 : Q) * v.val a
      rw [f_zero_mul]
    | succ k ih =>
      rw [f_pow_succ, v.val_mul _ _ (f_pow_ne_zero ha k) ha, ih]
      have hsucc : (ofNatF (k + 1) : Q) = ofNatF k + 1 := by
        cases k with
        | zero => show (1 : Q) = 0 + 1; rw [f_zero_add]
        | succ m => rfl
      rw [hsucc, f_right_distrib, f_one_mul]
  -- Compute v(LHS) = 7 * v(z0) and v(RHS) = 3 + 2 * v(z0 + 1) + 2 * v(1 - c8 * z0)
  have hval_eq : (7 : Q) * v.val z0 = (3 : Q) + (2 : Q) * v.val (z0 + 1) + (2 : Q) * v.val (1 - c8 * z0) := by
    have hv := congrArg v.val hpow
    rw [v.val_mul _ _ (f_mul_ne_zero (f_mul_ne_zero hc9_ne hc9_ne) hc9_ne) (f_pow_ne_zero hz0 7),
        hc729_val, f_zero_add, val_pow z0 hz0 7] at hv
    rw [v.val_mul _ _ (f_mul_ne_zero (f_pow_ne_zero ht 3) (f_pow_ne_zero hu0 2)) (f_pow_ne_zero h18 2),
        v.val_mul _ _ (f_pow_ne_zero ht 3) (f_pow_ne_zero hu0 2),
        val_pow t ht 3, hvt, f_mul_one, val_pow (z0 + 1) hu0 2, val_pow (1 - c8 * z0) h18 2] at hv
    exact hv
  -- Case split on v(z0) vs 0!
  have h01 : (0 : Q) < 1 := Q_zero_lt_one
  have h03 : (0 : Q) < (3 : Q) := by
    have h02 : (0 : Q) < (2 : Q) := Q_lt_trans h01 (by
      have := Q_add_lt_add_right h01 1; rw [f_zero_add] at this; exact this)
    have := Q_add_lt_add_right h01 (2 : Q); rw [f_zero_add, f_add_comm] at this
    exact Q_lt_trans h02 this
  by_cases hpos : (0 : Q) < v.val z0
  · -- Case 1: v(z0) > 0 => v(z0 + 1) = 0 and v(1 - c8*z0) = 0 => 7 * v(z0) = 3!
    have hv_u0 : v.val (z0 + 1) = 0 := by
      rw [f_add_comm]
      have h := v.val_add_eq_of_lt 1 z0 f_one_ne_zero hz0 (by rw [v.val_one]; exact hpos)
      rw [h.2, v.val_one]
    have hv_18 : v.val (1 - c8 * z0) = 0 := by
      rw [f_sub_eq]
      have hval_neg : v.val (-(c8 * z0)) = v.val z0 := by
        rw [v.val_neg _ (f_mul_ne_zero hc8_ne hz0), v.val_mul _ _ hc8_ne hz0, hc8_val, f_zero_add]
      have h := v.val_add_eq_of_lt 1 (-(c8 * z0)) f_one_ne_zero (f_neg_ne_zero (f_mul_ne_zero hc8_ne hz0))
        (by rw [v.val_one, hval_neg]; exact hpos)
      rw [h.2, v.val_one]
    rw [hv_u0, hv_18, f_mul_zero, f_add_zero, f_add_zero] at hval_eq
    exact hno37 z0 hz0 hval_eq
  · by_cases hzero : v.val z0 = 0
    · -- Case 2: v(z0) = 0 => LHS = 0, RHS ≥ 3 > 0, contradiction!
      have hu_ge : (0 : Q) ≤ v.val (z0 + 1) := by
        have h := (v.val_add_ge_min z0 1 hz0 f_one_ne_zero hu0).1 (by rw [hzero, v.val_one]; exact Q_le_refl 0)
        rw [hzero] at h; exact h
      have h18_ge : (0 : Q) ≤ v.val (1 - c8 * z0) := by
        rw [f_sub_eq]
        have hvn : v.val (-(c8 * z0)) = 0 := by
          rw [v.val_neg _ (f_mul_ne_zero hc8_ne hz0), v.val_mul _ _ hc8_ne hz0, hc8_val, hzero, f_zero_add]
        have h := (v.val_add_ge_min 1 (-(c8 * z0)) f_one_ne_zero (f_neg_ne_zero (f_mul_ne_zero hc8_ne hz0))
          (by rw [← f_sub_eq]; exact h18)).1 (by rw [v.val_one, hvn]; exact Q_le_refl 0)
        rw [v.val_one] at h; exact h
      have h2u : (0 : Q) ≤ (2 : Q) * v.val (z0 + 1) := by
        rw [f_two_mul]; have := Q_add_le_add hu_ge hu_ge; rw [f_zero_add] at this; exact this
      have h218 : (0 : Q) ≤ (2 : Q) * v.val (1 - c8 * z0) := by
        rw [f_two_mul]; have := Q_add_le_add h18_ge h18_ge; rw [f_zero_add] at this; exact this
      have hrhs_pos : (0 : Q) < (3 : Q) + (2 : Q) * v.val (z0 + 1) + (2 : Q) * v.val (1 - c8 * z0) := by
        have h1 := Q_add_lt_add_of_le_of_lt h2u h03
        rw [f_add_zero, f_add_comm] at h1
        have h2' := Q_add_lt_add_of_le_of_lt h218 h1
        rw [f_add_zero, f_add_comm] at h2'
        exact h2'
      rw [hzero, f_mul_zero] at hval_eq
      rw [← hval_eq] at hrhs_pos
      exact Q_lt_irrefl 0 hrhs_pos
    · -- Case 3: v(z0) < 0 => v(z0 + 1) = v(z0) and v(1 - c8*z0) = v(z0) => 7*v = 3 + 4*v => 3*v = 3 => v = 1 > 0!
      have hneg : v.val z0 < 0 := by
        cases Q_le_total (v.val z0) 0 with
        | inl hle => exact ⟨hle, hzero⟩
        | inr hge => exact absurd ⟨hge, fun h => hzero h.symm⟩ hpos
      have hv_u0 : v.val (z0 + 1) = v.val z0 := by
        have h := v.val_add_eq_of_lt z0 1 hz0 f_one_ne_zero (by rw [v.val_one]; exact hneg)
        exact h.2
      have hv_18 : v.val (1 - c8 * z0) = v.val z0 := by
        rw [f_sub_eq, f_add_comm]
        have hval_neg : v.val (-(c8 * z0)) = v.val z0 := by
          rw [v.val_neg _ (f_mul_ne_zero hc8_ne hz0), v.val_mul _ _ hc8_ne hz0, hc8_val, f_zero_add]
        have h := v.val_add_eq_of_lt (-(c8 * z0)) 1 (f_neg_ne_zero (f_mul_ne_zero hc8_ne hz0)) f_one_ne_zero
          (by rw [v.val_one, hval_neg]; exact hneg)
        rw [h.2, hval_neg]
      rw [hv_u0, hv_18] at hval_eq
      -- 7 * v = 3 + 2*v + 2*v => 3 * v = 3 => v = 1!
      have h7eq : (7 : Q) = (3 : Q) + (2 : Q) + (2 : Q) := by
        show (1 + 1 + 1 + 1 + 1 + 1 + 1 : Q) = (1 + 1 + 1 : Q) + (1 + 1) + (1 + 1); ac_rfl
      have h3v : (3 : Q) * v.val z0 = (3 : Q) := by
        apply f_add_right_cancel (a := (2 : Q) * v.val z0 + (2 : Q) * v.val z0)
        calc (3 : Q) * v.val z0 + ((2 : Q) * v.val z0 + (2 : Q) * v.val z0)
            = ((3 : Q) + (2 : Q) + (2 : Q)) * v.val z0 := by
              rw [f_right_distrib, f_right_distrib]; ac_rfl
          _ = (7 : Q) * v.val z0 := by rw [← h7eq]
          _ = (3 : Q) + (2 : Q) * v.val z0 + (2 : Q) * v.val z0 := hval_eq
          _ = (3 : Q) + ((2 : Q) * v.val z0 + (2 : Q) * v.val z0) := by ac_rfl
      have h3Q_ne : (3 : Q) ≠ 0 := fun h => Q_lt_irrefl 0 (h ▸ h03)
      have hv1 : v.val z0 = 1 := f_mul_left_cancel h3Q_ne (by rw [f_mul_one]; exact h3v)
      rw [hv1] at hneg
      exact Q_lt_irrefl 0 (Q_lt_trans h01 hneg)

end RationalsAndValuation

/-! ## Section 5: Formal Laurent Series `Laurent C` and 6-Power Puiseux Field `Puiseux6 C` -/

section PuiseuxField
set_option linter.unusedSectionVars false

/-- Finite sum `∑_{k=0}^{len-1} g (a + k)` in any field `C`. -/
def fsum {C : Type u} [Field C] (a : Int) : Nat → (Int → C) → C
  | 0, _ => 0
  | n + 1, g => fsum a n g + g (a + (n : Int))

section FsumLemmas
variable {C : Type u} [Field C]

theorem fsum_zero (a : Int) (n : Nat) : fsum a n (fun _ => (0 : C)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold fsum; rw [ih, f_zero_add]

theorem fsum_congr {a : Int} {n : Nat} {f g : Int → C}
    (h : ∀ k : Nat, k < n → f (a + k) = g (a + k)) :
    fsum a n f = fsum a n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold fsum
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem fsum_add (a : Int) (n : Nat) (f g : Int → C) :
    fsum a n (fun i => f i + g i) = fsum a n f + fsum a n g := by
  induction n with
  | zero => unfold fsum; rw [f_zero_add]
  | succ m ih => simp only [fsum]; rw [ih]; ac_rfl

theorem fsum_neg (a : Int) (n : Nat) (f : Int → C) :
    fsum a n (fun i => -f i) = -fsum a n f := by
  induction n with
  | zero => unfold fsum; exact f_neg_zero.symm
  | succ m ih => unfold fsum; rw [ih, f_neg_add_rev]

theorem fsum_mul_left (a : Int) (n : Nat) (c : C) (f : Int → C) :
    fsum a n (fun i => c * f i) = c * fsum a n f := by
  induction n with
  | zero => unfold fsum; rw [f_mul_zero]
  | succ m ih => unfold fsum; rw [ih, f_left_distrib]

theorem fsum_mul_right (a : Int) (n : Nat) (c : C) (f : Int → C) :
    fsum a n (fun i => f i * c) = fsum a n f * c := by
  induction n with
  | zero => unfold fsum; rw [f_zero_mul]
  | succ m ih => unfold fsum; rw [ih, f_right_distrib]

theorem fsum_eq_zero {a : Int} {n : Nat} {f : Int → C}
    (h : ∀ k : Nat, k < n → f (a + k) = 0) : fsum a n f = 0 := by
  rw [fsum_congr (g := fun _ => (0 : C)) h, fsum_zero]

theorem fsum_split (a : Int) (m n : Nat) (f : Int → C) :
    fsum a (m + n) f = fsum a m f + fsum (a + m) n f := by
  induction n with
  | zero => unfold fsum; rw [Nat.add_zero, f_add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc]
    change fsum a (m + k) f + f (a + ((m + k : Nat) : Int))
         = fsum a m f + (fsum (a + m) k f + f (a + (m : Int) + (k : Int)))
    rw [ih, f_add_assoc, show a + ((m + k : Nat) : Int) = a + (m : Int) + (k : Int) by omega]

theorem fsum_shift (a d : Int) (n : Nat) (f : Int → C) :
    fsum (a + d) n f = fsum a n (fun i => f (i + d)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold fsum; rw [ih]
    congr 1; congr 1; omega

theorem fsum_head (g : Int → C) (len : Nat) :
    fsum 0 (len + 1) g = g 0 + fsum 1 len g := by
  have h := fsum_split 0 1 len g
  rw [Nat.add_comm 1 len] at h
  rw [h]
  simp only [fsum, Int.ofNat_zero, Int.add_zero, f_zero_add]
  rfl

theorem fsum_rev (a : Int) (n : Nat) (f : Int → C) :
    fsum a n f = fsum 0 n (fun k => f (a + (n - 1 : Int) - k)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [fsum_head]
    simp only [fsum]
    rw [ih, f_add_comm]
    congr 1
    · congr 1; omega
    · have h1 : (1 : Int) = 0 + 1 := rfl
      rw [h1, fsum_shift 0 1 m]
      apply fsum_congr
      intro k _
      congr 1; omega

theorem fsum_single {a : Int} {n : Nat} {f : Int → C} {j : Nat} (hj : j < n)
    (hz : ∀ k : Nat, k < n → k ≠ j → f (a + k) = 0) :
    fsum a n f = f (a + j) := by
  have hsplit : n = j + (1 + (n - j - 1)) := by omega
  rw [hsplit, fsum_split, fsum_split]
  have h1 : fsum a j f = 0 := fsum_eq_zero (fun k hk => hz k (by omega) (by omega))
  have h2 : fsum (a + j) 1 f = f (a + j) := by
    simp only [fsum, Int.ofNat_zero, Int.add_zero, f_zero_add]
  have h3 : fsum (a + j + (1 : Nat)) (n - j - 1) f = 0 :=
    fsum_eq_zero (fun k hk => by
      have heq : a + j + (1 : Nat) + k = a + ((j + 1 + k : Nat) : Int) := by omega
      rw [heq]; exact hz (j + 1 + k) (by omega) (by omega))
  rw [h1, h2, h3, f_zero_add, f_add_zero]

theorem fsum_comm (a b : Int) (m n : Nat) (g : Int → Int → C) :
    fsum a m (fun i => fsum b n (fun j => g i j))
    = fsum b n (fun j => fsum a m (fun i => g i j)) := by
  induction m with
  | zero =>
    show (0 : C) = fsum b n (fun _ => (0 : C))
    exact (fsum_zero b n).symm
  | succ k ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

theorem fsum_extend_left {a1 a2 : Int} {n1 n2 : Nat} {f : Int → C}
    (hlo : a1 ≤ a2) (hend : a1 + n1 = a2 + n2)
    (hz : ∀ i : Int, a1 ≤ i → i < a2 → f i = 0) :
    fsum a1 n1 f = fsum a2 n2 f := by
  let d : Nat := (a2 - a1).toNat
  have hn1 : n1 = d + n2 := by omega
  have ha2 : a1 + (d : Int) = a2 := by omega
  rw [hn1, fsum_split, ha2]
  have h0 : fsum a1 d f = 0 := fsum_eq_zero (fun k hk => hz (a1 + k) (by omega) (by omega))
  rw [h0, f_zero_add]

theorem fsum_extend_right {a : Int} {n1 n2 : Nat} {f : Int → C}
    (hle : n1 ≤ n2)
    (hz : ∀ i : Int, a + n1 ≤ i → i < a + n2 → f i = 0) :
    fsum a n1 f = fsum a n2 f := by
  have hn2 : n2 = n1 + (n2 - n1) := by omega
  rw [hn2, fsum_split]
  have h0 : fsum (a + n1) (n2 - n1) f = 0 :=
    fsum_eq_zero (fun k hk => hz (a + n1 + k) (by omega) (by omega))
  rw [h0, f_add_zero]

theorem fsum_eq_of_support {a1 a2 : Int} {n1 n2 : Nat} {f : Int → C}
    (h1 : ∀ i : Int, f i ≠ 0 → a1 ≤ i ∧ i < a1 + n1)
    (h2 : ∀ i : Int, f i ≠ 0 → a2 ≤ i ∧ i < a2 + n2) :
    fsum a1 n1 f = fsum a2 n2 f := by
  let lo : Int := if a1 ≤ a2 then a1 else a2
  let hi : Int := if a1 + n1 ≤ a2 + n2 then a2 + n2 else a1 + n1
  let N : Nat := (hi - lo).toNat
  have hlo1 : lo ≤ a1 := by simp only [lo]; split <;> omega
  have hlo2 : lo ≤ a2 := by simp only [lo]; split <;> omega
  have hhi1 : a1 + n1 ≤ hi := by simp only [hi]; split <;> omega
  have hhi2 : a2 + n2 ≤ hi := by simp only [hi]; split <;> omega
  have hN : lo + N = hi := by simp only [N]; omega
  have e1 : fsum a1 n1 f = fsum lo N f := by
    have h1a : fsum a1 n1 f = fsum a1 (hi - a1).toNat f :=
      fsum_extend_right (by omega) (fun i hi_lo _ =>
        Classical.byContradiction fun hne => by have := (h1 i hne).2; omega)
    rw [h1a]
    symm
    exact fsum_extend_left hlo1 (by omega) (fun i _ hi_hi =>
      Classical.byContradiction fun hne => by have := (h1 i hne).1; omega)
  have e2 : fsum a2 n2 f = fsum lo N f := by
    have h2a : fsum a2 n2 f = fsum a2 (hi - a2).toNat f :=
      fsum_extend_right (by omega) (fun i hi_lo _ =>
        Classical.byContradiction fun hne => by have := (h2 i hne).2; omega)
    rw [h2a]
    symm
    exact fsum_extend_left hlo2 (by omega) (fun i _ hi_hi =>
      Classical.byContradiction fun hne => by have := (h2 i hne).1; omega)
  rw [e1, e2]

end FsumLemmas

/-- Formal Laurent series over a field `C`: functions `Int → C` vanishing below some integer bound. -/
structure Laurent (C : Type u) [Field C] where
  coeff : Int → C
  bdd : ∃ N : Int, ∀ i : Int, i < N → coeff i = 0

theorem Laurent.ext {C : Type u} [Field C] {f g : Laurent C}
    (h : ∀ i : Int, f.coeff i = g.coeff i) : f = g := by
  cases f; cases g; congr; exact funext h

section LaurentRing
variable {C : Type u} [Field C]

def Laurent.zero : Laurent C := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
def Laurent.one : Laurent C := ⟨fun i => if i = 0 then 1 else 0, ⟨0, fun i hi => by
  have : i ≠ 0 := by omega
  simp [this]⟩⟩

def Laurent.ofConst (c : C) : Laurent C :=
  ⟨fun i => if i = 0 then c else 0, ⟨0, fun i hi => by
    have : i ≠ 0 := by omega
    simp [this]⟩⟩

def Laurent.tVar : Laurent C :=
  ⟨fun i => if i = 1 then 1 else 0, ⟨1, fun i hi => by
    have : i ≠ 1 := by omega
    simp [this]⟩⟩

def Laurent.add (f g : Laurent C) : Laurent C :=
  ⟨fun i => f.coeff i + g.coeff i, by
    obtain ⟨Nf, hNf⟩ := f.bdd
    obtain ⟨Ng, hNg⟩ := g.bdd
    refine ⟨if Nf ≤ Ng then Nf else Ng, fun i hi => ?_⟩
    have hf : i < Nf := by split at hi <;> omega
    have hg : i < Ng := by split at hi <;> omega
    rw [hNf i hf, hNg i hg, f_zero_add]⟩

def Laurent.neg (f : Laurent C) : Laurent C :=
  ⟨fun i => -f.coeff i, by
    obtain ⟨Nf, hNf⟩ := f.bdd
    exact ⟨Nf, fun i hi => by rw [hNf i hi, f_neg_zero]⟩⟩

noncomputable def Laurent.lb (f : Laurent C) : Int := Classical.choose f.bdd
theorem Laurent.lb_spec (f : Laurent C) : ∀ i : Int, i < f.lb → f.coeff i = 0 :=
  Classical.choose_spec f.bdd

noncomputable def Laurent.mul (f g : Laurent C) : Laurent C :=
  ⟨fun n => fsum f.lb (n - f.lb - g.lb + 1).toNat (fun i => f.coeff i * g.coeff (n - i)), by
    refine ⟨f.lb + g.lb, fun n hn => ?_⟩
    have h0 : (n - f.lb - g.lb + 1).toNat = 0 := by omega
    rw [h0]; rfl⟩

/-- The Cauchy product `mul f g` at index `n` equals `fsum a len (fun i => f i * g (n - i))`
    for ANY interval `[a, a + len)` containing `[f.lb, n - g.lb]`. -/
theorem Laurent.mul_coeff_eq (f g : Laurent C) (n a : Int) (len : Nat)
    (hlo : a ≤ f.lb) (hhi : n - g.lb < a + len) :
    (Laurent.mul f g).coeff n = fsum a len (fun i => f.coeff i * g.coeff (n - i)) := by
  apply fsum_eq_of_support
  · intro i hne
    have hf : f.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
    have hg : g.coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
    have hi1 : f.lb ≤ i := Classical.byContradiction fun h => hf (f.lb_spec i (by omega))
    have hi2 : g.lb ≤ n - i := Classical.byContradiction fun h => hg (g.lb_spec (n - i) (by omega))
    omega
  · intro i hne
    have hf : f.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
    have hg : g.coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
    have hi1 : f.lb ≤ i := Classical.byContradiction fun h => hf (f.lb_spec i (by omega))
    have hi2 : g.lb ≤ n - i := Classical.byContradiction fun h => hg (g.lb_spec (n - i) (by omega))
    omega

/-- Least integer `v` where `f.coeff v ≠ 0` (defined for `f ≠ 0`). -/
private theorem nat_exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : ∃ k < m, P k
    · obtain ⟨k, hkm, hk⟩ := hlt
      exact ih k hkm hk
    · exact ⟨m, hn, fun k hkm hk => hlt ⟨k, hkm, hk⟩⟩

theorem Laurent.exists_val {f : Laurent C} (hf : f ≠ Laurent.zero) :
    ∃ v : Int, f.coeff v ≠ 0 ∧ ∀ i : Int, i < v → f.coeff i = 0 := by
  have hex : ∃ n : Nat, f.coeff (f.lb + n) ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hf
    apply Laurent.ext
    intro i
    by_cases hlt : i < f.lb
    · exact f.lb_spec i hlt
    · have hge : f.lb ≤ i := by omega
      have : f.coeff (f.lb + ((i - f.lb).toNat : Int)) = 0 :=
        Classical.byContradiction fun hne => hall ⟨(i - f.lb).toNat, hne⟩
      have heq : f.lb + ((i - f.lb).toNat : Int) = i := by omega
      rw [heq] at this; exact this
  obtain ⟨m, hm, hmin⟩ := nat_exists_min hex
  refine ⟨f.lb + m, hm, fun i hi => ?_⟩
  by_cases hlt : i < f.lb
  · exact f.lb_spec i hlt
  · apply Classical.byContradiction
    intro hne
    have hk : (i - f.lb).toNat < m := by omega
    have heq : f.lb + ((i - f.lb).toNat : Int) = i := by omega
    exact hmin (i - f.lb).toNat hk (by rw [heq]; exact hne)

noncomputable def Laurent.val {f : Laurent C} (hf : f ≠ Laurent.zero) : Int :=
  Classical.choose (Laurent.exists_val hf)

theorem Laurent.val_ne_zero {f : Laurent C} (hf : f ≠ Laurent.zero) :
    f.coeff (Laurent.val hf) ≠ 0 :=
  (Classical.choose_spec (Laurent.exists_val hf)).1

theorem Laurent.val_min {f : Laurent C} (hf : f ≠ Laurent.zero) :
    ∀ i : Int, i < Laurent.val hf → f.coeff i = 0 :=
  (Classical.choose_spec (Laurent.exists_val hf)).2

theorem Laurent.val_unique {f : Laurent C} (hf : f ≠ Laurent.zero) {v : Int}
    (hv1 : f.coeff v ≠ 0) (hv2 : ∀ i : Int, i < v → f.coeff i = 0) :
    Laurent.val hf = v := by
  have h1 : ¬ (Laurent.val hf < v) := fun h => Laurent.val_ne_zero hf (hv2 _ h)
  have h2 : ¬ (v < Laurent.val hf) := fun h => hv1 (Laurent.val_min hf _ h)
  omega

/-- Recursive inverse of a formal power series `u : Nat → C` with `u 0 ≠ 0`. -/
def invFPS (u : Nat → C) : Nat → C
  | 0 => Field.inv (u 0)
  | n + 1 => -(Field.inv (u 0)) * fsum 0 (n + 1) (fun k =>
      if k.toNat ≤ n then invFPS u k.toNat * u (n + 1 - k.toNat) else 0)

theorem invFPS_spec (u : Nat → C) (hu0 : u 0 ≠ 0) :
    ∀ n : Nat, fsum 0 (n + 1) (fun k => invFPS u k.toNat * u (n - k.toNat)) = if n = 0 then 1 else 0 := by
  intro n
  cases n with
  | zero =>
    simp only [fsum, invFPS, Int.ofNat_zero, Int.add_zero, Int.toNat_zero, Nat.sub_zero, f_zero_add, ↓reduceIte]
    exact f_inv_mul (u 0) hu0
  | succ m =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    change fsum 0 (m + 1) (fun k => invFPS u k.toNat * u (m + 1 - k.toNat))
         + invFPS u (0 + ((m + 1 : Nat) : Int)).toNat * u (m + 1 - (0 + ((m + 1 : Nat) : Int)).toNat) = 0
    -- Split off the last term k = m + 1:
    have hlast : invFPS u (0 + ((m + 1 : Nat) : Int)).toNat * u (m + 1 - (0 + ((m + 1 : Nat) : Int)).toNat)
        = invFPS u (m + 1) * u 0 := by
      have e : (0 + ((m + 1 : Nat) : Int)).toNat = m + 1 := by omega
      rw [e, Nat.sub_self]
    rw [hlast]
    have hprev : fsum 0 (m + 1) (fun k => invFPS u k.toNat * u (m + 1 - k.toNat))
        = fsum 0 (m + 1) (fun k => if k.toNat ≤ m then invFPS u k.toNat * u (m + 1 - k.toNat) else 0) := by
      apply fsum_congr
      intro k hk
      have ek : (0 + (k : Int)).toNat = k := by omega
      have hle : k ≤ m := by omega
      simp only [ek, hle, ↓reduceIte]
    rw [hprev]
    have hdef : invFPS u (m + 1) = -(Field.inv (u 0)) * fsum 0 (m + 1) (fun k =>
        if k.toNat ≤ m then invFPS u k.toNat * u (m + 1 - k.toNat) else 0) := by
      conv => lhs; unfold invFPS
    rw [hdef, f_neg_mul, f_neg_mul, f_mul_assoc, f_mul_comm (fsum _ _ _) (u 0), ← f_mul_assoc,
        f_inv_mul (u 0) hu0, f_one_mul, f_add_neg]

/-- Multiplicative inverse in `Laurent C`. -/
noncomputable def Laurent.inv (f : Laurent C) : Laurent C :=
  letI := Classical.propDecidable
  if hf : f = Laurent.zero then Laurent.zero
  else
    let v := Laurent.val hf
    let u : Nat → C := fun n => f.coeff (v + n)
    ⟨fun i => if i < -v then 0 else invFPS u (i + v).toNat,
     ⟨-v, fun i hi => by simp [hi]⟩⟩

noncomputable instance : Field (Laurent C) where
  zero := Laurent.zero
  one := Laurent.one
  add := Laurent.add
  neg := Laurent.neg
  mul := Laurent.mul
  inv := Laurent.inv
  add_assoc a b c := Laurent.ext fun i => f_add_assoc _ _ _
  add_comm a b := Laurent.ext fun i => f_add_comm _ _
  zero_add a := Laurent.ext fun i => f_zero_add _
  add_neg a := Laurent.ext fun i => f_add_neg _
  mul_assoc a b c := Laurent.ext fun n => by
    let N : Nat := (n - a.lb - b.lb - c.lb + 1).toNat
    have hdouble :
        fsum a.lb N (fun i => fsum b.lb N (fun j => a.coeff i * b.coeff j * c.coeff (n - i - j)))
        = fsum a.lb N (fun i => a.coeff i * (Laurent.mul b c).coeff (n - i)) := by
      apply fsum_congr
      intro k hk
      have hbc : (Laurent.mul b c).coeff (n - (a.lb + (k : Int)))
          = fsum b.lb N (fun j => b.coeff j * c.coeff (n - (a.lb + (k : Int)) - j)) := by
        apply fsum_eq_of_support
        · intro j hne
          have hb : b.coeff j ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have hc : c.coeff (n - (a.lb + (k : Int)) - j) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hj1 : b.lb ≤ j := Classical.byContradiction fun h => hb (b.lb_spec j (by omega))
          have hj2 : c.lb ≤ n - (a.lb + (k : Int)) - j := Classical.byContradiction fun h => hc (c.lb_spec _ (by omega))
          omega
        · intro j hne
          have hb : b.coeff j ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have hc : c.coeff (n - (a.lb + (k : Int)) - j) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hj1 : b.lb ≤ j := Classical.byContradiction fun h => hb (b.lb_spec j (by omega))
          have hj2 : c.lb ≤ n - (a.lb + (k : Int)) - j := Classical.byContradiction fun h => hc (c.lb_spec _ (by omega))
          omega
      rw [hbc, ← fsum_mul_left]
      apply fsum_congr
      intro m _
      exact f_mul_assoc _ _ _
    have hrhs : (Laurent.mul a (Laurent.mul b c)).coeff n
        = fsum a.lb N (fun i => a.coeff i * (Laurent.mul b c).coeff (n - i)) := by
      apply fsum_eq_of_support
      · intro i hne
        have ha : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hbc : (Laurent.mul b c).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hi1 : a.lb ≤ i := Classical.byContradiction fun h => ha (a.lb_spec i (by omega))
        have hi2 : (Laurent.mul b c).lb ≤ n - i :=
          Classical.byContradiction fun h => hbc ((Laurent.mul b c).lb_spec (n - i) (by omega))
        omega
      · intro i hne
        have ha : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hbc : (Laurent.mul b c).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hi1 : a.lb ≤ i := Classical.byContradiction fun h => ha (a.lb_spec i (by omega))
        have hi2 : b.lb + c.lb ≤ n - i := Classical.byContradiction fun h => hbc (by
          show fsum b.lb (n - i - b.lb - c.lb + 1).toNat _ = 0
          have h0 : (n - i - b.lb - c.lb + 1).toNat = 0 := by omega
          rw [h0]; rfl)
        omega
    have hlhs : (Laurent.mul (Laurent.mul a b) c).coeff n
        = fsum (a.lb + b.lb) N (fun k => (Laurent.mul a b).coeff k * c.coeff (n - k)) := by
      apply fsum_eq_of_support
      · intro k hne
        have hab : (Laurent.mul a b).coeff k ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hc : c.coeff (n - k) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hk1 : (Laurent.mul a b).lb ≤ k :=
          Classical.byContradiction fun h => hab ((Laurent.mul a b).lb_spec k (by omega))
        have hk2 : c.lb ≤ n - k := Classical.byContradiction fun h => hc (c.lb_spec (n - k) (by omega))
        omega
      · intro k hne
        have hab : (Laurent.mul a b).coeff k ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hc : c.coeff (n - k) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hk1 : a.lb + b.lb ≤ k := Classical.byContradiction fun h => hab (by
          show fsum a.lb (k - a.lb - b.lb + 1).toNat _ = 0
          have h0 : (k - a.lb - b.lb + 1).toNat = 0 := by omega
          rw [h0]; rfl)
        have hk2 : c.lb ≤ n - k := Classical.byContradiction fun h => hc (c.lb_spec (n - k) (by omega))
        omega
    have hlhs2 : fsum (a.lb + b.lb) N (fun k => (Laurent.mul a b).coeff k * c.coeff (n - k))
        = fsum a.lb N (fun i => fsum b.lb N (fun j => a.coeff i * b.coeff j * c.coeff (n - i - j))) := by
      calc fsum (a.lb + b.lb) N (fun k => (Laurent.mul a b).coeff k * c.coeff (n - k))
          = fsum (a.lb + b.lb) N (fun k => fsum a.lb N (fun i => a.coeff i * b.coeff (k - i) * c.coeff (n - k))) := by
            apply fsum_congr
            intro m hm
            have hab : (Laurent.mul a b).coeff (a.lb + b.lb + (m : Int))
                = fsum a.lb N (fun i => a.coeff i * b.coeff (a.lb + b.lb + (m : Int) - i)) := by
              apply fsum_eq_of_support
              · intro i hne
                have ha : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
                have hb : b.coeff (a.lb + b.lb + (m : Int) - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
                have hi1 : a.lb ≤ i := Classical.byContradiction fun h => ha (a.lb_spec i (by omega))
                have hi2 : b.lb ≤ a.lb + b.lb + (m : Int) - i := Classical.byContradiction fun h => hb (b.lb_spec _ (by omega))
                omega
              · intro i hne
                have ha : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
                have hb : b.coeff (a.lb + b.lb + (m : Int) - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
                have hi1 : a.lb ≤ i := Classical.byContradiction fun h => ha (a.lb_spec i (by omega))
                have hi2 : b.lb ≤ a.lb + b.lb + (m : Int) - i := Classical.byContradiction fun h => hb (b.lb_spec _ (by omega))
                omega
            rw [hab, ← fsum_mul_right]
        _ = fsum a.lb N (fun i => fsum (a.lb + b.lb) N (fun k => a.coeff i * b.coeff (k - i) * c.coeff (n - k))) :=
            fsum_comm _ _ _ _ _
        _ = fsum a.lb N (fun i => fsum b.lb N (fun j => a.coeff i * b.coeff j * c.coeff (n - i - j))) := by
            apply fsum_congr
            intro m hm
            let i := a.lb + (m : Int)
            have hshift : fsum (a.lb + b.lb) N (fun k => a.coeff i * b.coeff (k - i) * c.coeff (n - k))
                = fsum (a.lb + b.lb - i) N (fun j => a.coeff i * b.coeff j * c.coeff (n - i - j)) := by
              have h1 := fsum_shift (a.lb + b.lb - i) i N (fun k => a.coeff i * b.coeff (k - i) * c.coeff (n - k))
              have h2 : a.lb + b.lb - i + i = a.lb + b.lb := by omega
              rw [h2] at h1
              rw [h1]
              apply fsum_congr
              intro r _
              have e1 : a.lb + b.lb - i + (r : Int) + i - i = a.lb + b.lb - i + (r : Int) := by omega
              have e2 : n - (a.lb + b.lb - i + (r : Int) + i) = n - i - (a.lb + b.lb - i + (r : Int)) := by omega
              rw [e1, e2]
            rw [hshift]
            apply fsum_eq_of_support
            · intro j hne
              have hb : b.coeff j ≠ 0 := fun h => hne (by rw [h, f_mul_zero, f_zero_mul])
              have hc : c.coeff (n - i - j) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
              have hj1 : b.lb ≤ j := Classical.byContradiction fun h => hb (b.lb_spec j (by omega))
              have hj2 : c.lb ≤ n - i - j := Classical.byContradiction fun h => hc (c.lb_spec _ (by omega))
              omega
            · intro j hne
              have hb : b.coeff j ≠ 0 := fun h => hne (by rw [h, f_mul_zero, f_zero_mul])
              have hc : c.coeff (n - i - j) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
              have hj1 : b.lb ≤ j := Classical.byContradiction fun h => hb (b.lb_spec j (by omega))
              have hj2 : c.lb ≤ n - i - j := Classical.byContradiction fun h => hc (c.lb_spec _ (by omega))
              omega
    rw [hlhs, hlhs2, hdouble, ← hrhs]
  mul_comm a b := Laurent.ext fun n => by
    -- fsum a.lb len (fun i => a i * b (n - i)) = fsum b.lb len' (fun j => b j * a (n - j))
    let N : Nat := (n - a.lb - b.lb + 1).toNat
    have h1 : (Laurent.mul a b).coeff n = fsum a.lb N (fun i => a.coeff i * b.coeff (n - i)) := rfl
    have h2 : (Laurent.mul b a).coeff n = fsum b.lb N (fun j => b.coeff j * a.coeff (n - j)) := by
      have : (n - b.lb - a.lb + 1).toNat = N := by omega
      show fsum b.lb (n - b.lb - a.lb + 1).toNat _ = _; rw [this]
    rw [h1, h2, fsum_rev a.lb N]
    have hb0 : b.lb = 0 + b.lb := (Int.zero_add b.lb).symm
    rw [hb0, fsum_shift 0 b.lb N]
    apply fsum_congr
    intro k hk
    have e1 : a.lb + (N - 1 : Int) - (0 + (k : Int)) = n - (0 + (k : Int) + b.lb) := by omega
    have e2 : n - (n - (0 + (k : Int) + b.lb)) = 0 + (k : Int) + b.lb := by omega
    rw [e1, e2, f_mul_comm]
  one_mul a := Laurent.ext fun n => by
    have h0 : (Laurent.mul (Laurent.one (C := C)) a).coeff n
        = fsum 0 1 (fun i => (Laurent.one (C := C)).coeff i * a.coeff (n - i)) := by
      apply fsum_eq_of_support
      · intro i hne
        have h1 : (Laurent.one (C := C)).coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have h2 : a.coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hi1 : (Laurent.one (C := C)).lb ≤ i :=
          Classical.byContradiction fun h => h1 ((Laurent.one (C := C)).lb_spec i (by omega))
        have hi2 : a.lb ≤ n - i := Classical.byContradiction fun h => h2 (a.lb_spec (n - i) (by omega))
        omega
      · intro i hne
        have h1 : (Laurent.one (C := C)).coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hi : i = 0 := Classical.byContradiction fun h => h1 (by unfold Laurent.one; simp [h])
        omega
    rw [h0]
    simp only [fsum, Laurent.one, Int.ofNat_zero, Int.add_zero, Int.sub_zero, ↓reduceIte, f_zero_add, f_one_mul]
  left_distrib a b c := Laurent.ext fun n => by
    let lo : Int := if b.lb ≤ c.lb then b.lb else c.lb
    let len : Nat := (n - a.lb - lo + 1).toNat
    have h1 : (Laurent.mul a (Laurent.add b c)).coeff n
        = fsum a.lb len (fun i => a.coeff i * (b.coeff (n - i) + c.coeff (n - i))) := by
      apply fsum_eq_of_support
      · intro i hne
        have ha : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hbc : (Laurent.add b c).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hi1 : a.lb ≤ i := Classical.byContradiction fun h => ha (a.lb_spec i (by omega))
        have hi2 : (Laurent.add b c).lb ≤ n - i :=
          Classical.byContradiction fun h => hbc ((Laurent.add b c).lb_spec (n - i) (by omega))
        omega
      · intro i hne
        have ha : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have hbc : b.coeff (n - i) + c.coeff (n - i) ≠ 0 := fun h =>
          hne (by change a.coeff i * (b.coeff (n - i) + c.coeff (n - i)) = 0; rw [h, f_mul_zero])
        have hi1 : a.lb ≤ i := Classical.byContradiction fun h => ha (a.lb_spec i (by omega))
        have hi2 : lo ≤ n - i := Classical.byContradiction fun h => by
          have hb : n - i < b.lb := by simp only [lo] at h; split at h <;> omega
          have hc : n - i < c.lb := by simp only [lo] at h; split at h <;> omega
          exact hbc (by rw [b.lb_spec _ hb, c.lb_spec _ hc, f_zero_add])
        omega
    have h2 : (Laurent.mul a b).coeff n = fsum a.lb len (fun i => a.coeff i * b.coeff (n - i)) :=
      Laurent.mul_coeff_eq a b n a.lb len (Int.le_refl _) (by simp only [len, lo]; split <;> omega)
    have h3 : (Laurent.mul a c).coeff n = fsum a.lb len (fun i => a.coeff i * c.coeff (n - i)) :=
      Laurent.mul_coeff_eq a c n a.lb len (Int.le_refl _) (by simp only [len, lo]; split <;> omega)
    show (Laurent.mul a (Laurent.add b c)).coeff n = (Laurent.mul a b).coeff n + (Laurent.mul a c).coeff n
    rw [h1, h2, h3, ← fsum_add]
    apply fsum_congr
    intro k _
    exact f_left_distrib _ _ _
  one_ne_zero := by
    intro h
    have := congrArg (fun f => f.coeff 0) h
    simp only [Laurent.one, Laurent.zero, ↓reduceIte] at this
    exact f_one_ne_zero this
  mul_inv_cancel a ha := Laurent.ext fun n => by
    let v := Laurent.val ha
    let u : Nat → C := fun k => a.coeff (v + k)
    have hu0 : u 0 ≠ 0 := by show a.coeff (v + (0 : Nat)) ≠ 0; rw [Int.ofNat_zero, Int.add_zero]; exact Laurent.val_ne_zero ha
    have hinv_coeff : ∀ i : Int, (Laurent.inv a).coeff i = if i < -v then 0 else invFPS u (i + v).toNat := by
      intro i; unfold Laurent.inv; simp only [ha, ↓reduceDIte]
      by_cases h : i < -v <;> simp [h, v, u]
    by_cases hn : n < 0
    · -- For n < 0, every term a i * a⁻¹ (n - i) is 0 (either i < v or n - i < -v)!
      have h0 : (Laurent.mul a (Laurent.inv a)).coeff n = 0 := by
        apply fsum_eq_zero
        intro k _
        let i := a.lb + (k : Int)
        by_cases hi : i < v
        · rw [Laurent.val_min ha i hi, f_zero_mul]
        · rw [hinv_coeff (n - i)]
          have hlt : n - i < -v := by omega
          simp only [hlt, ↓reduceIte, f_mul_zero]
      rw [h0]; unfold Laurent.one
      have hne : n ≠ 0 := by omega
      simp [hne]
    · -- For n ≥ 0, support is contained in [v, v + n], which corresponds to invFPS_spec!
      let m : Nat := n.toNat
      have hm : (m : Int) = n := by omega
      have hsum : (Laurent.mul a (Laurent.inv a)).coeff n
          = fsum v (m + 1) (fun i => a.coeff i * (Laurent.inv a).coeff (n - i)) := by
        apply fsum_eq_of_support
        · intro i hne
          have h1 : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2 : (Laurent.inv a).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : a.lb ≤ i := Classical.byContradiction fun h => h1 (a.lb_spec i (by omega))
          have hi2 : (Laurent.inv a).lb ≤ n - i :=
            Classical.byContradiction fun h => h2 ((Laurent.inv a).lb_spec (n - i) (by omega))
          omega
        · intro i hne
          have h1 : a.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2 : (Laurent.inv a).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : v ≤ i := Classical.byContradiction fun h => h1 (Laurent.val_min ha i (by omega))
          have hi2 : -v ≤ n - i := Classical.byContradiction fun h => h2 (by
            rw [hinv_coeff]; simp [show n - i < -v by omega])
          omega
      rw [hsum, fsum_rev v (m + 1)]
      have hcongr : fsum 0 (m + 1) (fun k => a.coeff (v + ((m + 1 : Nat) - 1 : Int) - k)
                                             * (Laurent.inv a).coeff (n - (v + ((m + 1 : Nat) - 1 : Int) - k)))
          = fsum 0 (m + 1) (fun k => invFPS u k.toNat * u (m - k.toNat)) := by
        apply fsum_congr
        intro k hk
        rw [hinv_coeff]
        have e1 : n - (v + ((m + 1 : Nat) - 1 : Int) - (0 + (k : Int))) = -v + (k : Int) := by omega
        have e2 : ¬ (-v + (k : Int) < -v) := by omega
        have e3 : (-v + (k : Int) + v).toNat = k := by omega
        have e4 : (0 + (k : Int)).toNat = k := by omega
        have e5 : v + ((m + 1 : Nat) - 1 : Int) - (0 + (k : Int)) = v + ((m - k : Nat) : Int) := by omega
        rw [e1, ite_eq_right_iff.mpr (fun h => absurd h e2), e3, e4, e5, f_mul_comm]
      rw [hcongr, invFPS_spec u hu0 m]
      unfold Laurent.one
      by_cases hm0 : m = 0
      · have hn0 : n = 0 := by omega
        simp [hm0, hn0]
      · have hn0 : n ≠ 0 := by omega
        simp [hm0, hn0]

/-! ### Valuation Properties, `sqrtFPS`, `cbrtFPS`, and `stretch6` on `Laurent C` -/

theorem Laurent.val_mul {f g : Laurent C} (hf : f ≠ 0) (hg : g ≠ 0) :
    Laurent.val (f_mul_ne_zero hf hg) = Laurent.val hf + Laurent.val hg := by
  let vf := Laurent.val hf
  let vg := Laurent.val hg
  apply Laurent.val_unique
  · -- coeff at vf + vg is f.coeff vf * g.coeff vg ≠ 0!
    have hcoeff : (f * g).coeff (vf + vg) = f.coeff vf * g.coeff vg := by
      have hsum : (f * g).coeff (vf + vg)
          = fsum vf 1 (fun i => f.coeff i * g.coeff (vf + vg - i)) := by
        apply fsum_eq_of_support
        · intro i hne
          have h1 : f.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2 : g.coeff (vf + vg - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : f.lb ≤ i := Classical.byContradiction fun h => h1 (f.lb_spec i (by omega))
          have hi2 : g.lb ≤ vf + vg - i := Classical.byContradiction fun h => h2 (g.lb_spec _ (by omega))
          omega
        · intro i hne
          have h1 : f.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2 : g.coeff (vf + vg - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : vf ≤ i := Classical.byContradiction fun h => h1 (Laurent.val_min hf i (by omega))
          have hi2 : vg ≤ vf + vg - i := Classical.byContradiction fun h => h2 (Laurent.val_min hg _ (by omega))
          omega
      rw [hsum]
      simp only [fsum, Int.ofNat_zero, Int.add_zero, f_zero_add]
      have e : vf + vg - vf = vg := by omega
      rw [e]
    rw [hcoeff]
    exact f_mul_ne_zero (Laurent.val_ne_zero hf) (Laurent.val_ne_zero hg)
  · intro n hn
    apply fsum_eq_zero
    intro k _
    let i := f.lb + (k : Int)
    by_cases hi : i < vf
    · rw [Laurent.val_min hf i hi, f_zero_mul]
    · rw [Laurent.val_min hg (n - i) (by omega), f_mul_zero]

theorem Laurent.val_neg {f : Laurent C} (hf : f ≠ 0) :
    Laurent.val (f_neg_ne_zero hf) = Laurent.val hf := by
  apply Laurent.val_unique
  · exact f_neg_ne_zero (Laurent.val_ne_zero hf)
  · intro i hi
    show -(f.coeff i) = 0
    rw [Laurent.val_min hf i hi, f_neg_zero]

theorem Laurent.val_add_ge_min {f g : Laurent C} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    (Laurent.val hf ≤ Laurent.val hg → Laurent.val hf ≤ Laurent.val hfg) ∧
    (Laurent.val hg ≤ Laurent.val hf → Laurent.val hg ≤ Laurent.val hfg) := by
  constructor
  · intro hle
    apply Classical.byContradiction
    intro hlt
    have h1 : f.coeff (Laurent.val hfg) = 0 := Laurent.val_min hf _ (by omega)
    have h2 : g.coeff (Laurent.val hfg) = 0 := Laurent.val_min hg _ (by omega)
    have h3 : (f + g).coeff (Laurent.val hfg) = 0 := by
      show f.coeff _ + g.coeff _ = 0; rw [h1, h2, f_zero_add]
    exact Laurent.val_ne_zero hfg h3
  · intro hle
    apply Classical.byContradiction
    intro hlt
    have h1 : f.coeff (Laurent.val hfg) = 0 := Laurent.val_min hf _ (by omega)
    have h2 : g.coeff (Laurent.val hfg) = 0 := Laurent.val_min hg _ (by omega)
    have h3 : (f + g).coeff (Laurent.val hfg) = 0 := by
      show f.coeff _ + g.coeff _ = 0; rw [h1, h2, f_zero_add]
    exact Laurent.val_ne_zero hfg h3

theorem Laurent.val_add_eq_of_lt {f g : Laurent C} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlt : Laurent.val hf < Laurent.val hg) :
    ∃ hfg : f + g ≠ 0, Laurent.val hfg = Laurent.val hf := by
  have hne : f + g ≠ 0 := by
    intro h0
    have hc := congrArg (fun x => x.coeff (Laurent.val hf)) h0
    have hg0 : g.coeff (Laurent.val hf) = 0 := Laurent.val_min hg _ hlt
    change f.coeff (Laurent.val hf) + g.coeff (Laurent.val hf) = 0 at hc
    rw [hg0, f_add_zero] at hc
    exact Laurent.val_ne_zero hf hc
  refine ⟨hne, Laurent.val_unique hne ?_ ?_⟩
  · show f.coeff (Laurent.val hf) + g.coeff (Laurent.val hf) ≠ 0
    rw [Laurent.val_min hg _ hlt, f_add_zero]
    exact Laurent.val_ne_zero hf
  · intro i hi
    show f.coeff i + g.coeff i = 0
    rw [Laurent.val_min hf i hi, Laurent.val_min hg i (by omega), f_zero_add]

theorem Laurent.val_ofConst {c : C} (hc : c ≠ 0) :
    ∃ h : Laurent.ofConst c ≠ 0, Laurent.val h = 0 := by
  have hne : Laurent.ofConst c ≠ 0 := fun h => by
    have := congrArg (fun x => x.coeff 0) h
    simp only [Laurent.ofConst, ↓reduceIte] at this
    exact hc this
  refine ⟨hne, Laurent.val_unique hne ?_ ?_⟩
  · simp [Laurent.ofConst, hc]
  · intro i hi; simp [Laurent.ofConst, show i ≠ 0 by omega]

theorem Laurent.val_tVar : ∃ h : (Laurent.tVar (C := C)) ≠ 0, Laurent.val h = 1 := by
  have hne : (Laurent.tVar (C := C)) ≠ 0 := fun h => by
    have := congrArg (fun x => x.coeff 1) h
    simp only [Laurent.tVar, ↓reduceIte] at this
    exact f_one_ne_zero this
  refine ⟨hne, Laurent.val_unique hne ?_ ?_⟩
  · simp [Laurent.tVar, f_one_ne_zero]
  · intro i hi; simp [Laurent.tVar, show i ≠ 1 by omega]

theorem Laurent.ofConst_add (a b : C) :
    Laurent.ofConst (a + b) = Laurent.ofConst a + Laurent.ofConst b := by
  apply Laurent.ext; intro i; unfold Laurent.ofConst
  change (if i = 0 then a + b else 0) = (if i = 0 then a else 0) + (if i = 0 then b else 0)
  by_cases h : i = 0
  · simp [h]
  · simp [h, f_zero_add]

theorem Laurent.ofConst_mul (a b : C) :
    Laurent.ofConst (a * b) = Laurent.ofConst a * Laurent.ofConst b := by
  apply Laurent.ext; intro n
  have h0 : (Laurent.ofConst a * Laurent.ofConst b).coeff n
      = fsum 0 1 (fun i => (Laurent.ofConst a).coeff i * (Laurent.ofConst b).coeff (n - i)) := by
    apply fsum_eq_of_support
    · intro i hne
      have h1 : (Laurent.ofConst a).coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
      have h2 : (Laurent.ofConst b).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
      have hi1 : (Laurent.ofConst a).lb ≤ i :=
        Classical.byContradiction fun h => h1 ((Laurent.ofConst a).lb_spec i (by omega))
      have hi2 : (Laurent.ofConst b).lb ≤ n - i :=
        Classical.byContradiction fun h => h2 ((Laurent.ofConst b).lb_spec (n - i) (by omega))
      omega
    · intro i hne
      have h1 : (Laurent.ofConst a).coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
      have hi : i = 0 := Classical.byContradiction fun h => h1 (by unfold Laurent.ofConst; simp [h])
      omega
  rw [h0]
  simp only [fsum, Laurent.ofConst, Int.ofNat_zero, Int.add_zero, Int.sub_zero, ↓reduceIte, f_zero_add]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, f_mul_zero]

/-- Recursive square root of a formal power series `u : Nat → C` with `u 0 = 1`. -/
def sqrtFPS (u : Nat → C) : Nat → C
  | 0 => 1
  | n + 1 => (u (n + 1) - fsum 1 n (fun k =>
      if 1 ≤ k.toNat ∧ k.toNat ≤ n then sqrtFPS u k.toNat * sqrtFPS u (n + 1 - k.toNat) else 0)) / (2 : C)

theorem sqrtFPS_spec [CharNe2 C] (u : Nat → C) (hu0 : u 0 = 1) :
    ∀ n : Nat, fsum 0 (n + 1) (fun k => sqrtFPS u k.toNat * sqrtFPS u (n - k.toNat)) = u n := by
  intro n
  cases n with
  | zero =>
    simp only [fsum, sqrtFPS, Int.ofNat_zero, Int.add_zero, Int.toNat_zero, Nat.sub_zero,
               f_zero_add, f_one_mul, hu0]
  | succ m =>
    -- Split [0, m+2) = {0} ∪ [1, m+1) ∪ {m+1}:
    rw [fsum_head]
    have hsplit : m + 1 = m + 1 := rfl
    change sqrtFPS u (0 : Int).toNat * sqrtFPS u (m + 1 - (0 : Int).toNat)
           + (fsum 1 m (fun k => sqrtFPS u k.toNat * sqrtFPS u (m + 1 - k.toNat))
              + sqrtFPS u (1 + (m : Int)).toNat * sqrtFPS u (m + 1 - (1 + (m : Int)).toNat)) = u (m + 1)
    have e0 : (0 : Int).toNat = 0 := rfl
    have em : (1 + (m : Int)).toNat = m + 1 := by omega
    rw [e0, em, Nat.sub_zero, Nat.sub_self]
    have hs0 : sqrtFPS u 0 = 1 := by unfold sqrtFPS; rfl
    rw [hs0, f_one_mul, f_mul_one]
    have hmid : fsum 1 m (fun k => sqrtFPS u k.toNat * sqrtFPS u (m + 1 - k.toNat))
        = fsum 1 m (fun k => if 1 ≤ k.toNat ∧ k.toNat ≤ m
            then sqrtFPS u k.toNat * sqrtFPS u (m + 1 - k.toNat) else 0) := by
      apply fsum_congr
      intro k hk
      have ek : (1 + (k : Int)).toNat = k + 1 := by omega
      have h1 : 1 ≤ k + 1 := by omega
      have h2 : k + 1 ≤ m := by omega
      simp only [ek, h1, h2, and_self, ↓reduceIte]
    rw [hmid]
    have hdef : sqrtFPS u (m + 1) = (u (m + 1) - fsum 1 m (fun k =>
        if 1 ≤ k.toNat ∧ k.toNat ≤ m then sqrtFPS u k.toNat * sqrtFPS u (m + 1 - k.toNat) else 0)) / (2 : C) := by
      conv => lhs; unfold sqrtFPS
    generalize fsum 1 m (fun k => if 1 ≤ k.toNat ∧ k.toNat ≤ m
        then sqrtFPS u k.toNat * sqrtFPS u (m + 1 - k.toNat) else 0) = S at hdef ⊢
    rw [hdef]
    calc (u (m + 1) - S) / 2 + (S + (u (m + 1) - S) / 2)
        = (2 : C) * ((u (m + 1) - S) / 2) + S := by rw [f_two_mul]; ac_rfl
      _ = (u (m + 1) - S) + S := by rw [f_mul_div_cancel _ _ CharNe2.two_ne_zero]
      _ = u (m + 1) := by rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]

/-- Recursive cube root of a formal power series `u : Nat → C` with `u 0 = 1`. -/
def cbrtFPS (u : Nat → C) : Nat → C
  | 0 => 1
  | n + 1 => (u (n + 1) - fsum 0 (n + 1) (fun i => fsum 0 (n + 1) (fun j =>
      if i.toNat ≤ n ∧ j.toNat ≤ n ∧ i.toNat + j.toNat ≤ n + 1 ∧ n + 1 - i.toNat - j.toNat ≤ n
      then cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (n + 1 - i.toNat - j.toNat)
      else 0))) / (3 : C)

theorem cbrtFPS_spec [CharNe3 C] (u : Nat → C) (hu0 : u 0 = 1) :
    ∀ n : Nat,
      fsum 0 (n + 1) (fun i => fsum 0 (n + 1 - i.toNat) (fun j =>
        cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (n - i.toNat - j.toNat))) = u n := by
  intro n
  cases n with
  | zero =>
    simp only [fsum, cbrtFPS, Int.ofNat_zero, Int.add_zero, Int.toNat_zero, Nat.sub_zero,
               f_zero_add, f_one_mul, hu0]
  | succ m =>
    have hc0 : cbrtFPS u 0 = 1 := by unfold cbrtFPS; rfl
    -- Rewrite the double sum over i ∈ [0, m+1], j ∈ [0, m+1-i] by splitting off:
    -- (i = m+1, j = 0), (i = 0, j = m+1), (i = 0, j = 0, k = m+1)!
    -- First peel off i = m+1 from outer sum:
    change fsum 0 (m + 1) (fun i => fsum 0 (m + 1 + 1 - i.toNat) (fun j =>
             cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - i.toNat - j.toNat)))
         + fsum 0 (m + 1 + 1 - (0 + ((m + 1 : Nat) : Int)).toNat) (fun j =>
             cbrtFPS u (0 + ((m + 1 : Nat) : Int)).toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (0 + ((m + 1 : Nat) : Int)).toNat - j.toNat))
         = u (m + 1)
    -- Term i = m+1 is just cbrtFPS u (m+1):
    have h_i_last : fsum 0 (m + 1 + 1 - (0 + ((m + 1 : Nat) : Int)).toNat) (fun j =>
             cbrtFPS u (0 + ((m + 1 : Nat) : Int)).toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (0 + ((m + 1 : Nat) : Int)).toNat - j.toNat))
        = cbrtFPS u (m + 1) := by
      have e1 : (0 + ((m + 1 : Nat) : Int)).toNat = m + 1 := by omega
      have e2 : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [e1, e2, Nat.sub_self]
      simp only [fsum, Int.ofNat_zero, Int.add_zero, Int.toNat_zero, Nat.sub_zero, f_zero_add, hc0, f_mul_one]
    rw [h_i_last]
    -- In the remaining outer sum i ∈ [0, m], compare each inner sum with the truncated double sum S:
    let S : C := fsum 0 (m + 1) (fun i => fsum 0 (m + 1) (fun j =>
      if i.toNat ≤ m ∧ j.toNat ≤ m ∧ i.toNat + j.toNat ≤ m + 1 ∧ m + 1 - i.toNat - j.toNat ≤ m
      then cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - i.toNat - j.toNat)
      else 0))
    have houter : fsum 0 (m + 1) (fun i => fsum 0 (m + 1 + 1 - i.toNat) (fun j =>
             cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - i.toNat - j.toNat)))
        = S + (cbrtFPS u (m + 1) + cbrtFPS u (m + 1)) := by
      -- Peel off i = 0 from both outer sums!
      rw [fsum_head]
      have hS_head : S = fsum 0 (m + 1) (fun j =>
          if (0 : Int).toNat ≤ m ∧ j.toNat ≤ m ∧ (0 : Int).toNat + j.toNat ≤ m + 1 ∧ m + 1 - (0 : Int).toNat - j.toNat ≤ m
          then cbrtFPS u (0 : Int).toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (0 : Int).toNat - j.toNat)
          else 0)
          + fsum 1 m (fun i => fsum 0 (m + 1) (fun j =>
          if i.toNat ≤ m ∧ j.toNat ≤ m ∧ i.toNat + j.toNat ≤ m + 1 ∧ m + 1 - i.toNat - j.toNat ≤ m
          then cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - i.toNat - j.toNat)
          else 0)) := fsum_head _ m
      rw [hS_head]
      -- First prove the tail sums for i ∈ [1, m] are EQUAL!
      have htail : fsum 1 m (fun i => fsum 0 (m + 1 + 1 - i.toNat) (fun j =>
             cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - i.toNat - j.toNat)))
          = fsum 1 m (fun i => fsum 0 (m + 1) (fun j =>
             if i.toNat ≤ m ∧ j.toNat ≤ m ∧ i.toNat + j.toNat ≤ m + 1 ∧ m + 1 - i.toNat - j.toNat ≤ m
             then cbrtFPS u i.toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - i.toNat - j.toNat)
             else 0)) := by
        apply fsum_congr
        intro k hk
        have ei : (1 + (k : Int)).toNat = k + 1 := by omega
        rw [ei]
        -- Inner sum on LHS has length m + 1 - k ≤ m + 1; extend right to m + 1!
        have hlen : m + 1 + 1 - (k + 1) ≤ m + 1 := by omega
        calc fsum 0 (m + 1 + 1 - (k + 1)) (fun j =>
               cbrtFPS u (k + 1) * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (k + 1) - j.toNat))
            = fsum 0 (m + 1 + 1 - (k + 1)) (fun j =>
               if k + 1 ≤ m ∧ j.toNat ≤ m ∧ k + 1 + j.toNat ≤ m + 1 ∧ m + 1 - (k + 1) - j.toNat ≤ m
               then cbrtFPS u (k + 1) * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (k + 1) - j.toNat)
               else 0) := by
              apply fsum_congr
              intro r hr
              have er : (0 + (r : Int)).toNat = r := by omega
              have c1 : k + 1 ≤ m := by omega
              have c2 : r ≤ m := by omega
              have c3 : k + 1 + r ≤ m + 1 := by omega
              have c4 : m + 1 - (k + 1) - r ≤ m := by omega
              simp only [er, c1, c2, c3, c4, and_self, ↓reduceIte]
          _ = fsum 0 (m + 1) (fun j =>
               if k + 1 ≤ m ∧ j.toNat ≤ m ∧ k + 1 + j.toNat ≤ m + 1 ∧ m + 1 - (k + 1) - j.toNat ≤ m
               then cbrtFPS u (k + 1) * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (k + 1) - j.toNat)
               else 0) :=
              fsum_extend_right hlen (fun j hj1 hj2 => by
                have hfalse : ¬ (k + 1 + j.toNat ≤ m + 1) := by omega
                simp [hfalse])
      -- Now prove the i = 0 sum equals (S's i=0 sum) + cbrtFPS u (m+1) + cbrtFPS u (m+1)!
      have hi0 : fsum 0 (m + 1 + 1 - (0 : Int).toNat) (fun j =>
            cbrtFPS u (0 : Int).toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (0 : Int).toNat - j.toNat))
          = fsum 0 (m + 1) (fun j =>
            if (0 : Int).toNat ≤ m ∧ j.toNat ≤ m ∧ (0 : Int).toNat + j.toNat ≤ m + 1 ∧ m + 1 - (0 : Int).toNat - j.toNat ≤ m
            then cbrtFPS u (0 : Int).toNat * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - (0 : Int).toNat - j.toNat)
            else 0)
            + (cbrtFPS u (m + 1) + cbrtFPS u (m + 1)) := by
        have e0 : (0 : Int).toNat = 0 := rfl
        rw [e0, Nat.sub_zero, Nat.sub_zero]
        -- Peel off j = m + 1 from LHS, then j = 0 from both LHS and RHS!
        change (fsum 0 (m + 1) (fun j => cbrtFPS u 0 * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - j.toNat))
                + cbrtFPS u 0 * cbrtFPS u (0 + ((m + 1 : Nat) : Int)).toNat * cbrtFPS u (m + 1 - (0 + ((m + 1 : Nat) : Int)).toNat)) = _
        have ejm : (0 + ((m + 1 : Nat) : Int)).toNat = m + 1 := by omega
        rw [ejm, Nat.sub_self, hc0, f_one_mul, f_mul_one]
        rw [fsum_head, fsum_head]
        have hj0_l : (1 : C) * cbrtFPS u (0 : Int).toNat * cbrtFPS u (m + 1 - (0 : Int).toNat) = cbrtFPS u (m + 1) := by
          rw [e0, Nat.sub_zero, hc0, f_one_mul, f_one_mul]
        have hj0_r : (if 0 ≤ m ∧ (0 : Int).toNat ≤ m ∧ 0 + (0 : Int).toNat ≤ m + 1 ∧ m + 1 - (0 : Int).toNat ≤ m
            then (1 : C) * cbrtFPS u (0 : Int).toNat * cbrtFPS u (m + 1 - (0 : Int).toNat) else 0) = 0 := by
          rw [e0, Nat.sub_zero]
          have hf : ¬ (m + 1 ≤ m) := by omega
          simp [hf]
        rw [hj0_r, hj0_l, f_zero_add]
        have hjmid : fsum 1 m (fun j => (1 : C) * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - j.toNat))
            = fsum 1 m (fun j =>
              if 0 ≤ m ∧ j.toNat ≤ m ∧ 0 + j.toNat ≤ m + 1 ∧ m + 1 - j.toNat ≤ m
              then (1 : C) * cbrtFPS u j.toNat * cbrtFPS u (m + 1 - j.toNat) else 0) := by
          apply fsum_congr
          intro k hk
          have ek : (1 + (k : Int)).toNat = k + 1 := by omega
          have c1 : 0 ≤ m := Nat.zero_le m
          have c2 : k + 1 ≤ m := by omega
          have c3 : 0 + (k + 1) ≤ m + 1 := by omega
          have c4 : m + 1 - (k + 1) ≤ m := by omega
          simp only [ek, c1, c2, c3, c4, and_self, ↓reduceIte]
        rw [hjmid]
        ac_rfl
      rw [htail, hi0]
      ac_rfl
    rw [houter]
    have hdef : cbrtFPS u (m + 1) = (u (m + 1) - S) / (3 : C) := by
      conv => lhs; unfold cbrtFPS
    rw [hdef]
    calc S + ((u (m + 1) - S) / 3 + (u (m + 1) - S) / 3) + (u (m + 1) - S) / 3
        = (3 : C) * ((u (m + 1) - S) / 3) + S := by rw [f_three_mul]; ac_rfl
      _ = (u (m + 1) - S) + S := by rw [f_mul_div_cancel _ _ CharNe3.three_ne_zero]
      _ = u (m + 1) := by rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]

/-- Stretch a Laurent series by 6: `(stretch6 f)(6i) = f(i)` and `0` otherwise. -/
def Laurent.stretch6 (f : Laurent C) : Laurent C :=
  ⟨fun i => if i % 6 = 0 then f.coeff (i / 6) else 0, by
    obtain ⟨N, hN⟩ := f.bdd
    refine ⟨6 * N, fun i hi => ?_⟩
    by_cases hm : i % 6 = 0
    · simp only [hm, ↓reduceIte]
      exact hN (i / 6) (by omega)
    · simp [hm]⟩

theorem Laurent.stretch6_inj {f g : Laurent C} (h : Laurent.stretch6 f = Laurent.stretch6 g) :
    f = g := by
  apply Laurent.ext
  intro i
  have hc := congrArg (fun x => x.coeff (6 * i)) h
  unfold Laurent.stretch6 at hc
  have hm : (6 * i) % 6 = 0 := by omega
  have hd : (6 * i) / 6 = i := by omega
  simp only [hm, hd, ↓reduceIte] at hc
  exact hc

theorem Laurent.stretch6_zero : Laurent.stretch6 (0 : Laurent C) = 0 := by
  apply Laurent.ext; intro i; unfold Laurent.stretch6
  show (if i % 6 = 0 then (0 : C) else 0) = 0
  split <;> rfl

theorem Laurent.stretch6_one : Laurent.stretch6 (1 : Laurent C) = 1 := by
  apply Laurent.ext; intro i; unfold Laurent.stretch6
  change (if i % 6 = 0 then (if i / 6 = 0 then (1 : C) else 0) else 0) = if i = 0 then 1 else 0
  by_cases hi : i = 0
  · subst hi; simp
  · have h : ¬ (i % 6 = 0 ∧ i / 6 = 0) := by omega
    by_cases hm : i % 6 = 0
    · have hd : i / 6 ≠ 0 := by omega
      simp [hi, hm, hd]
    · simp [hi, hm]

theorem Laurent.stretch6_ofConst (c : C) :
    Laurent.stretch6 (Laurent.ofConst c) = Laurent.ofConst c := by
  apply Laurent.ext; intro i; unfold Laurent.stretch6 Laurent.ofConst
  change (if i % 6 = 0 then (if i / 6 = 0 then c else 0) else 0) = if i = 0 then c else 0
  by_cases hi : i = 0
  · subst hi; simp
  · by_cases hm : i % 6 = 0
    · have hd : i / 6 ≠ 0 := by omega
      simp [hi, hm, hd]
    · simp [hi, hm]

theorem Laurent.stretch6_add (f g : Laurent C) :
    Laurent.stretch6 (f + g) = Laurent.stretch6 f + Laurent.stretch6 g := by
  apply Laurent.ext; intro i; unfold Laurent.stretch6
  change (if i % 6 = 0 then f.coeff (i / 6) + g.coeff (i / 6) else 0)
       = (if i % 6 = 0 then f.coeff (i / 6) else 0) + (if i % 6 = 0 then g.coeff (i / 6) else 0)
  by_cases hm : i % 6 = 0
  · simp [hm]
  · simp [hm, f_zero_add]

theorem Laurent.stretch6_neg (f : Laurent C) :
    Laurent.stretch6 (-f) = -Laurent.stretch6 f := by
  apply Laurent.ext; intro i; unfold Laurent.stretch6
  change (if i % 6 = 0 then -(f.coeff (i / 6)) else 0) = -(if i % 6 = 0 then f.coeff (i / 6) else 0)
  by_cases hm : i % 6 = 0
  · simp [hm]
  · simp [hm, f_neg_zero]

theorem Laurent.stretch6_mul (f g : Laurent C) :
    Laurent.stretch6 (f * g) = Laurent.stretch6 f * Laurent.stretch6 g := by
  apply Laurent.ext; intro n
  by_cases hmn : n % 6 = 0
  · -- n = 6 * q:
    let q := n / 6
    have hnq : n = 6 * q := by omega
    have hlhs : (Laurent.stretch6 (f * g)).coeff n = (f * g).coeff q := by
      unfold Laurent.stretch6; simp [hmn, q]
    rw [hlhs]
    -- On RHS, only multiples of 6 contribute to the sum!
    let A := f.lb
    let N := (q - f.lb - g.lb + 1).toNat
    have hrhs : (Laurent.stretch6 f * Laurent.stretch6 g).coeff n
        = fsum (6 * A) (6 * N) (fun i => (Laurent.stretch6 f).coeff i * (Laurent.stretch6 g).coeff (n - i)) := by
      apply fsum_eq_of_support
      · intro i hne
        have h1 : (Laurent.stretch6 f).coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have h2 : (Laurent.stretch6 g).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hi1 : (Laurent.stretch6 f).lb ≤ i :=
          Classical.byContradiction fun h => h1 ((Laurent.stretch6 f).lb_spec i (by omega))
        have hi2 : (Laurent.stretch6 g).lb ≤ n - i :=
          Classical.byContradiction fun h => h2 ((Laurent.stretch6 g).lb_spec (n - i) (by omega))
        omega
      · intro i hne
        have h1 : (Laurent.stretch6 f).coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
        have h2 : (Laurent.stretch6 g).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
        have hm1 : i % 6 = 0 := Classical.byContradiction fun h => h1 (by unfold Laurent.stretch6; simp [h])
        have hm2 : (n - i) % 6 = 0 := Classical.byContradiction fun h => h2 (by unfold Laurent.stretch6; simp [h])
        have hf1 : f.coeff (i / 6) ≠ 0 := fun h => h1 (by unfold Laurent.stretch6; simp [hm1, h])
        have hg1 : g.coeff ((n - i) / 6) ≠ 0 := fun h => h2 (by unfold Laurent.stretch6; simp [hm2, h])
        have hi1 : f.lb ≤ i / 6 := Classical.byContradiction fun h => hf1 (f.lb_spec _ (by omega))
        have hi2 : g.lb ≤ (n - i) / 6 := Classical.byContradiction fun h => hg1 (g.lb_spec _ (by omega))
        omega
    rw [hrhs]
    -- Prove by induction on N that fsum (6*A) (6*N) (...) = fsum A N (fun j => f j * g (q - j))!
    have hstep : ∀ (len : Nat),
        fsum (6 * A) (6 * len) (fun i => (Laurent.stretch6 f).coeff i * (Laurent.stretch6 g).coeff (6 * q - i))
        = fsum A len (fun j => f.coeff j * g.coeff (q - j)) := by
      intro len
      induction len with
      | zero => rfl
      | succ m ih =>
        have hmul6 : 6 * (m + 1) = 6 * m + 6 := by omega
        rw [hmul6, fsum_split, ih]
        change fsum A m (fun j => f.coeff j * g.coeff (q - j))
             + fsum (6 * A + (6 * m : Nat)) 6 (fun i => (Laurent.stretch6 f).coeff i * (Laurent.stretch6 g).coeff (6 * q - i))
             = fsum A m (fun j => f.coeff j * g.coeff (q - j)) + f.coeff (A + m) * g.coeff (q - (A + m))
        congr 1
        rw [fsum_single (j := 0) (by omega) (fun k hk hne => by
          show (Laurent.stretch6 f).coeff _ * (Laurent.stretch6 g).coeff _ = 0
          unfold Laurent.stretch6
          have hnm : (6 * A + 6 * (m : Int) + (k : Int)) % 6 ≠ 0 := by omega
          simp [Int.natCast_mul, hnm, f_zero_mul])]
        show (Laurent.stretch6 f).coeff _ * (Laurent.stretch6 g).coeff _ = _
        unfold Laurent.stretch6
        have e1 : (6 * A + ((6 * m : Nat) : Int) + ((0 : Nat) : Int)) % 6 = 0 := by omega
        have e2 : (6 * A + ((6 * m : Nat) : Int) + ((0 : Nat) : Int)) / 6 = A + m := by omega
        have e3 : (6 * q - (6 * A + ((6 * m : Nat) : Int) + ((0 : Nat) : Int))) % 6 = 0 := by omega
        have e4 : (6 * q - (6 * A + ((6 * m : Nat) : Int) + ((0 : Nat) : Int))) / 6 = q - (A + m) := by omega
        simp only [e1, e2, e3, e4, ↓reduceIte]
    rw [hnq] at hrhs ⊢
    exact (hstep N).symm
  · -- n % 6 ≠ 0: both sides are 0!
    have hlhs : (Laurent.stretch6 (f * g)).coeff n = 0 := by unfold Laurent.stretch6; simp [hmn]
    rw [hlhs]
    symm
    apply fsum_eq_zero
    intro k _
    let i := (Laurent.stretch6 f).lb + (k : Int)
    show (Laurent.stretch6 f).coeff i * (Laurent.stretch6 g).coeff (n - i) = 0
    by_cases hmi : i % 6 = 0
    · have hmn' : (n - i) % 6 ≠ 0 := by omega
      unfold Laurent.stretch6; simp [hmn', f_mul_zero]
    · unfold Laurent.stretch6; simp [hmi, f_zero_mul]

theorem Laurent.stretch6_val {f : Laurent C} (hf : f ≠ 0) :
    ∃ hs : Laurent.stretch6 f ≠ 0, Laurent.val hs = 6 * Laurent.val hf := by
  have hs : Laurent.stretch6 f ≠ 0 := fun h =>
    hf (Laurent.stretch6_inj (h.trans Laurent.stretch6_zero.symm))
  refine ⟨hs, Laurent.val_unique hs ?_ ?_⟩
  · unfold Laurent.stretch6
    have hm : (6 * Laurent.val hf) % 6 = 0 := by omega
    have hd : (6 * Laurent.val hf) / 6 = Laurent.val hf := by omega
    simp only [hm, hd, ↓reduceIte]
    exact Laurent.val_ne_zero hf
  · intro i hi
    unfold Laurent.stretch6
    by_cases hm : i % 6 = 0
    · simp only [hm, ↓reduceIte]
      exact Laurent.val_min hf (i / 6) (by omega)
    · simp [hm]

/-- Iterated `stretch6`: `stretch6N k f` stretches by `6^k`. -/
def Laurent.stretch6N : Nat → Laurent C → Laurent C
  | 0, f => f
  | k + 1, f => Laurent.stretch6 (Laurent.stretch6N k f)

theorem Laurent.stretch6N_add_exp (a b : Nat) (f : Laurent C) :
    Laurent.stretch6N (a + b) f = Laurent.stretch6N a (Laurent.stretch6N b f) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    show Laurent.stretch6 (Laurent.stretch6N (k + b) f) = Laurent.stretch6 (Laurent.stretch6N k (Laurent.stretch6N b f))
    rw [ih]

theorem Laurent.stretch6N_comm (a b : Nat) (f : Laurent C) :
    Laurent.stretch6N a (Laurent.stretch6N b f) = Laurent.stretch6N b (Laurent.stretch6N a f) := by
  rw [← Laurent.stretch6N_add_exp, Nat.add_comm, Laurent.stretch6N_add_exp]

theorem Laurent.stretch6N_inj (k : Nat) {f g : Laurent C}
    (h : Laurent.stretch6N k f = Laurent.stretch6N k g) : f = g := by
  induction k with
  | zero => exact h
  | succ m ih => exact ih (Laurent.stretch6_inj h)

theorem Laurent.stretch6N_zero (k : Nat) : Laurent.stretch6N k (0 : Laurent C) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => unfold Laurent.stretch6N; rw [ih, Laurent.stretch6_zero]

theorem Laurent.stretch6N_one (k : Nat) : Laurent.stretch6N k (1 : Laurent C) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => unfold Laurent.stretch6N; rw [ih, Laurent.stretch6_one]

theorem Laurent.stretch6N_ofConst (k : Nat) (c : C) :
    Laurent.stretch6N k (Laurent.ofConst c) = Laurent.ofConst c := by
  induction k with
  | zero => rfl
  | succ m ih => unfold Laurent.stretch6N; rw [ih, Laurent.stretch6_ofConst]

theorem Laurent.stretch6N_add (k : Nat) (f g : Laurent C) :
    Laurent.stretch6N k (f + g) = Laurent.stretch6N k f + Laurent.stretch6N k g := by
  induction k with
  | zero => rfl
  | succ m ih => unfold Laurent.stretch6N; rw [ih, Laurent.stretch6_add]

theorem Laurent.stretch6N_neg (k : Nat) (f : Laurent C) :
    Laurent.stretch6N k (-f) = -Laurent.stretch6N k f := by
  induction k with
  | zero => rfl
  | succ m ih => unfold Laurent.stretch6N; rw [ih, Laurent.stretch6_neg]

theorem Laurent.stretch6N_mul (k : Nat) (f g : Laurent C) :
    Laurent.stretch6N k (f * g) = Laurent.stretch6N k f * Laurent.stretch6N k g := by
  induction k with
  | zero => rfl
  | succ m ih => unfold Laurent.stretch6N; rw [ih, Laurent.stretch6_mul]

theorem Laurent.stretch6N_inv (k : Nat) (f : Laurent C) (hf : f ≠ 0) :
    Laurent.stretch6N k (Field.inv f) = Field.inv (Laurent.stretch6N k f) := by
  have hne : Laurent.stretch6N k f ≠ 0 := fun h =>
    hf (Laurent.stretch6N_inj k (h.trans (Laurent.stretch6N_zero k).symm))
  apply f_mul_left_cancel hne
  rw [← Laurent.stretch6N_mul, f_mul_inv f hf, Laurent.stretch6N_one, f_mul_inv _ hne]

theorem Laurent.stretch6N_val (k : Nat) {f : Laurent C} (hf : f ≠ 0) :
    ∃ hs : Laurent.stretch6N k f ≠ 0, Laurent.val hs = (6 ^ k : Nat) * Laurent.val hf := by
  induction k with
  | zero =>
    refine ⟨hf, ?_⟩
    simp [Laurent.stretch6N]
  | succ m ih =>
    obtain ⟨hm, hvm⟩ := ih
    obtain ⟨hs, hvs⟩ := Laurent.stretch6_val hm
    refine ⟨hs, ?_⟩
    exact hvs.trans (by
      rw [hvm]
      show (6 : Int) * (((6 ^ m : Nat) : Int) * Laurent.val hf) = ((6 ^ (m + 1) : Nat) : Int) * Laurent.val hf
      rw [Nat.pow_succ, Int.natCast_mul]
      change (6 : Int) * (((6 ^ m : Nat) : Int) * Laurent.val hf) = (((6 ^ m : Nat) : Int) * (6 : Int)) * Laurent.val hf
      ac_rfl)

/-- Every non-zero `Laurent C` element `f` has a square root after `stretch6`, provided `C` has square roots! -/
theorem Laurent.exists_sqrt_stretch6 [CharNe2 C]
    (hsqrt : ∀ a : C, ∃ r : C, r * r = a)
    (f : Laurent C) : ∃ r : Laurent C, r * r = Laurent.stretch6 f := by
  by_cases hf : f = 0
  · subst hf; refine ⟨0, ?_⟩; rw [f_zero_mul, Laurent.stretch6_zero]
  · obtain ⟨hs, hvs⟩ := Laurent.stretch6_val hf
    let v := Laurent.val hf
    -- stretch6 f has valuation 6 * v = 2 * (3 * v)!
    let g := Laurent.stretch6 f
    let c0 := g.coeff (6 * v)
    have hc0 : c0 ≠ 0 := by
      have : g.coeff (Laurent.val hs) ≠ 0 := Laurent.val_ne_zero hs
      rw [hvs] at this; exact this
    obtain ⟨rc, hrc⟩ := hsqrt c0
    let u : Nat → C := fun n => g.coeff (6 * v + n) / c0
    have hu0 : u 0 = 1 := by
      show g.coeff (6 * v + (0 : Nat)) / c0 = 1
      rw [Int.ofNat_zero, Int.add_zero, f_div_eq, f_mul_inv c0 hc0]
    let s : Nat → C := sqrtFPS u
    let r : Laurent C := ⟨fun i => if i < 3 * v then 0 else rc * s (i - 3 * v).toNat,
      ⟨3 * v, fun i hi => by simp [hi]⟩⟩
    refine ⟨r, Laurent.ext fun n => ?_⟩
    by_cases hn : n < 6 * v
    · have hlhs : (r * r).coeff n = 0 := by
        apply fsum_eq_zero; intro k _
        let i := r.lb + (k : Int)
        by_cases hi : i < 3 * v
        · show (if i < 3 * v then 0 else _) * _ = 0; simp [hi, f_zero_mul]
        · show _ * (if n - i < 3 * v then 0 else _) = 0
          have hlt : n - i < 3 * v := by omega
          simp [hlt, f_mul_zero]
      rw [hlhs]
      symm; exact Laurent.val_min hs n (by rw [hvs]; exact hn)
    · let m : Nat := (n - 6 * v).toNat
      have hm : 6 * v + (m : Int) = n := by omega
      have hsum : (r * r).coeff n = fsum (3 * v) (m + 1) (fun i => r.coeff i * r.coeff (n - i)) := by
        apply fsum_eq_of_support
        · intro i hne
          have h1 : r.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2 : r.coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : r.lb ≤ i := Classical.byContradiction fun h => h1 (r.lb_spec i (by omega))
          have hi2 : r.lb ≤ n - i := Classical.byContradiction fun h => h2 (r.lb_spec (n - i) (by omega))
          omega
        · intro i hne
          have h1 : r.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2 : r.coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : 3 * v ≤ i := Classical.byContradiction fun h => h1 (by show (if i < 3 * v then 0 else _) = 0; simp [show i < 3 * v by omega])
          have hi2 : 3 * v ≤ n - i := Classical.byContradiction fun h => h2 (by show (if n - i < 3 * v then 0 else _) = 0; simp [show n - i < 3 * v by omega])
          omega
      rw [hsum]
      have hshift : fsum (3 * v) (m + 1) (fun i => r.coeff i * r.coeff (n - i))
          = (rc * rc) * fsum 0 (m + 1) (fun k => s k.toNat * s (m - k.toNat)) := by
        have h0 : 3 * v = 0 + 3 * v := (Int.zero_add _).symm
        rw [h0, fsum_shift 0 (3 * v) (m + 1), ← fsum_mul_left]
        apply fsum_congr
        intro k hk
        show (if 0 + (k : Int) + 3 * v < 3 * v then 0 else rc * s (0 + (k : Int) + 3 * v - 3 * v).toNat)
           * (if n - (0 + (k : Int) + 3 * v) < 3 * v then 0 else rc * s (n - (0 + (k : Int) + 3 * v) - 3 * v).toNat)
           = rc * rc * (s (0 + (k : Int)).toNat * s (m - (0 + (k : Int)).toNat))
        have c1 : ¬ (0 + (k : Int) + 3 * v < 3 * v) := by omega
        have c2 : ¬ (n - (0 + (k : Int) + 3 * v) < 3 * v) := by omega
        have e1 : (0 + (k : Int) + 3 * v - 3 * v).toNat = k := by omega
        have e2 : (n - (0 + (k : Int) + 3 * v) - 3 * v).toNat = m - k := by omega
        have e3 : (0 + (k : Int)).toNat = k := by omega
        simp only [c1, c2, ↓reduceIte, e1, e2, e3]
        ac_rfl
      rw [hshift, hrc, sqrtFPS_spec u hu0 m]
      show c0 * (g.coeff (6 * v + m) / c0) = g.coeff n
      rw [f_mul_div_cancel _ _ hc0, hm]

/-- Every non-zero `Laurent C` element `f` has a cube root after `stretch6`, provided `C` has cube roots! -/
theorem Laurent.exists_cbrt_stretch6 [CharNe3 C]
    (hcbrt : ∀ a : C, ∃ r : C, r * r * r = a)
    (f : Laurent C) : ∃ r : Laurent C, r * r * r = Laurent.stretch6 f := by
  by_cases hf : f = 0
  · subst hf; refine ⟨0, ?_⟩; rw [f_zero_mul, f_zero_mul, Laurent.stretch6_zero]
  · obtain ⟨hs, hvs⟩ := Laurent.stretch6_val hf
    let v := Laurent.val hf
    -- stretch6 f has valuation 6 * v = 3 * (2 * v)!
    let g := Laurent.stretch6 f
    let c0 := g.coeff (6 * v)
    have hc0 : c0 ≠ 0 := by
      have : g.coeff (Laurent.val hs) ≠ 0 := Laurent.val_ne_zero hs
      rw [hvs] at this; exact this
    obtain ⟨rc, hrc⟩ := hcbrt c0
    let u : Nat → C := fun n => g.coeff (6 * v + n) / c0
    have hu0 : u 0 = 1 := by
      show g.coeff (6 * v + (0 : Nat)) / c0 = 1
      rw [Int.ofNat_zero, Int.add_zero, f_div_eq, f_mul_inv c0 hc0]
    let s : Nat → C := cbrtFPS u
    let r : Laurent C := ⟨fun i => if i < 2 * v then 0 else rc * s (i - 2 * v).toNat,
      ⟨2 * v, fun i hi => by simp [hi]⟩⟩
    have hr_van : ∀ i : Int, i < 2 * v → r.coeff i = 0 := fun i hi => by show (if i < 2 * v then 0 else _) = 0; simp [hi]
    have hrr_van : ∀ i : Int, i < 4 * v → (r * r).coeff i = 0 := fun i hi => by
      apply fsum_eq_zero; intro k _
      let j := r.lb + (k : Int)
      by_cases hj : j < 2 * v
      · rw [hr_van j hj, f_zero_mul]
      · rw [hr_van (i - j) (by omega), f_mul_zero]
    refine ⟨r, Laurent.ext fun n => ?_⟩
    by_cases hn : n < 6 * v
    · have hlhs : (r * r * r).coeff n = 0 := by
        apply fsum_eq_zero; intro k _
        let i := (r * r).lb + (k : Int)
        by_cases hi : i < 4 * v
        · rw [hrr_van i hi, f_zero_mul]
        · rw [hr_van (n - i) (by omega), f_mul_zero]
      rw [hlhs]
      symm; exact Laurent.val_min hs n (by rw [hvs]; exact hn)
    · let m : Nat := (n - 6 * v).toNat
      have hm : 6 * v + (m : Int) = n := by omega
      -- Rewrite (r * r * r).coeff n as double sum over i ∈ [2v, 2v+m], j ∈ [2v, 4v+m-i]:
      have h1 : (r * (r * r)).coeff n = fsum (2 * v) (m + 1) (fun i => r.coeff i * (r * r).coeff (n - i)) := by
        apply fsum_eq_of_support
        · intro i hne
          have h1' : r.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2' : (r * r).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : r.lb ≤ i := Classical.byContradiction fun h => h1' (r.lb_spec i (by omega))
          have hi2 : (r * r).lb ≤ n - i := Classical.byContradiction fun h => h2' ((r * r).lb_spec (n - i) (by omega))
          omega
        · intro i hne
          have h1' : r.coeff i ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
          have h2' : (r * r).coeff (n - i) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
          have hi1 : 2 * v ≤ i := Classical.byContradiction fun h => h1' (hr_van i (by omega))
          have hi2 : 4 * v ≤ n - i := Classical.byContradiction fun h => h2' (hrr_van (n - i) (by omega))
          omega
      rw [f_mul_assoc, h1]
      have hshift : fsum (2 * v) (m + 1) (fun i => r.coeff i * (r * r).coeff (n - i))
          = (rc * rc * rc) * fsum 0 (m + 1) (fun i => fsum 0 (m + 1 - i.toNat) (fun j =>
              s i.toNat * s j.toNat * s (m - i.toNat - j.toNat))) := by
        have h0 : 2 * v = 0 + 2 * v := (Int.zero_add _).symm
        rw [h0, fsum_shift 0 (2 * v) (m + 1), ← fsum_mul_left]
        apply fsum_congr
        intro a ha
        have ea : (0 + (a : Int)).toNat = a := by omega
        -- Expand (r * r).coeff (n - (2v + a)) as fsum (2v) (m + 1 - a):
        have hrr : (r * r).coeff (n - (0 + (a : Int) + 2 * v))
            = fsum (2 * v) (m + 1 - a) (fun j => r.coeff j * r.coeff (n - (0 + (a : Int) + 2 * v) - j)) := by
          apply fsum_eq_of_support
          · intro j hne
            have h1' : r.coeff j ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
            have h2' : r.coeff (n - (0 + (a : Int) + 2 * v) - j) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
            have hj1 : r.lb ≤ j := Classical.byContradiction fun h => h1' (r.lb_spec j (by omega))
            have hj2 : r.lb ≤ n - (0 + (a : Int) + 2 * v) - j := Classical.byContradiction fun h => h2' (r.lb_spec _ (by omega))
            omega
          · intro j hne
            have h1' : r.coeff j ≠ 0 := fun h => hne (by rw [h, f_zero_mul])
            have h2' : r.coeff (n - (0 + (a : Int) + 2 * v) - j) ≠ 0 := fun h => hne (by rw [h, f_mul_zero])
            have hj1 : 2 * v ≤ j := Classical.byContradiction fun h => h1' (hr_van j (by omega))
            have hj2 : 2 * v ≤ n - (0 + (a : Int) + 2 * v) - j := Classical.byContradiction fun h => h2' (hr_van _ (by omega))
            omega
        rw [hrr, h0, fsum_shift 0 (2 * v) (m + 1 - a), ea, ← fsum_mul_left, ← fsum_mul_left]
        apply fsum_congr
        intro b hb
        have eb : (0 + (b : Int)).toNat = b := by omega
        have c1 : ¬ ((a : Int) + 2 * v < 2 * v) := by omega
        have c2 : ¬ ((b : Int) + 2 * v < 2 * v) := by omega
        have c3 : ¬ (n - ((a : Int) + 2 * v) - ((b : Int) + 2 * v) < 2 * v) := by omega
        have e1 : ((a : Int) + 2 * v - 2 * v).toNat = a := by omega
        have e2 : ((b : Int) + 2 * v - 2 * v).toNat = b := by omega
        have e3 : (n - ((a : Int) + 2 * v) - ((b : Int) + 2 * v) - 2 * v).toNat = m - a - b := by omega
        simp only [r, Int.zero_add, c1, c2, c3, ↓reduceIte, e1, e2, e3]
        ac_rfl
      rw [hshift, hrc, cbrtFPS_spec u hu0 m]
      show c0 * (g.coeff (6 * v + m) / c0) = g.coeff n
      rw [f_mul_div_cancel _ _ hc0, hm]

end LaurentRing

/-! ### Direct Limit Field `Puiseux6 C = ⋃_{k ≥ 0} C((t^{1/6^k}))` -/

section Puiseux6Def
variable {C : Type u} [Field C]

structure P6Raw (C : Type u) [Field C] where
  lvl : Nat
  ser : Laurent C

def P6Equiv (a b : P6Raw C) : Prop :=
  Laurent.stretch6N b.lvl a.ser = Laurent.stretch6N a.lvl b.ser

theorem P6Equiv_refl (a : P6Raw C) : P6Equiv a a := rfl
theorem P6Equiv_symm {a b : P6Raw C} (h : P6Equiv a b) : P6Equiv b a := h.symm
theorem P6Equiv_trans {a b c : P6Raw C} (hab : P6Equiv a b) (hbc : P6Equiv b c) : P6Equiv a c := by
  unfold P6Equiv at *
  apply Laurent.stretch6N_inj b.lvl
  calc Laurent.stretch6N b.lvl (Laurent.stretch6N c.lvl a.ser)
      = Laurent.stretch6N c.lvl (Laurent.stretch6N b.lvl a.ser) := Laurent.stretch6N_comm _ _ _
    _ = Laurent.stretch6N c.lvl (Laurent.stretch6N a.lvl b.ser) := by rw [hab]
    _ = Laurent.stretch6N a.lvl (Laurent.stretch6N c.lvl b.ser) := Laurent.stretch6N_comm _ _ _
    _ = Laurent.stretch6N a.lvl (Laurent.stretch6N b.lvl c.ser) := by rw [hbc]
    _ = Laurent.stretch6N b.lvl (Laurent.stretch6N a.lvl c.ser) := Laurent.stretch6N_comm _ _ _

def P6Setoid (C : Type u) [Field C] : Setoid (P6Raw C) :=
  ⟨P6Equiv, ⟨P6Equiv_refl, P6Equiv_symm, P6Equiv_trans⟩⟩

/-- The 6-power Puiseux field `Puiseux6 C = ⋃_{k ≥ 0} C((t^{1/6^k}))`. -/
def Puiseux6 (C : Type u) [Field C] : Type u := Quotient (P6Setoid C)

def Puiseux6.mk (k : Nat) (f : Laurent C) : Puiseux6 C := Quotient.mk (P6Setoid C) ⟨k, f⟩
def Puiseux6.ofConst (c : C) : Puiseux6 C := Puiseux6.mk 0 (Laurent.ofConst c)
def Puiseux6.tVar : Puiseux6 C := Puiseux6.mk 0 Laurent.tVar

noncomputable def P6.addRaw (a b : P6Raw C) : P6Raw C :=
  ⟨a.lvl + b.lvl, Laurent.stretch6N b.lvl a.ser + Laurent.stretch6N a.lvl b.ser⟩
noncomputable def P6.negRaw (a : P6Raw C) : P6Raw C := ⟨a.lvl, -a.ser⟩
noncomputable def P6.mulRaw (a b : P6Raw C) : P6Raw C :=
  ⟨a.lvl + b.lvl, Laurent.stretch6N b.lvl a.ser * Laurent.stretch6N a.lvl b.ser⟩
noncomputable def P6.invRaw (a : P6Raw C) : P6Raw C := ⟨a.lvl, Field.inv a.ser⟩

private theorem P6.addRaw_resp {a1 a2 b1 b2 : P6Raw C} (ha : P6Equiv a1 a2) (hb : P6Equiv b1 b2) :
    P6Equiv (P6.addRaw a1 b1) (P6.addRaw a2 b2) := by
  unfold P6Equiv P6.addRaw at *
  rw [Laurent.stretch6N_add, Laurent.stretch6N_add]
  congr 1
  · rw [Laurent.stretch6N_add_exp, Laurent.stretch6N_add_exp]
    calc Laurent.stretch6N a2.lvl (Laurent.stretch6N b2.lvl (Laurent.stretch6N b1.lvl a1.ser))
        = Laurent.stretch6N b2.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N a2.lvl a1.ser)) := by
          rw [Laurent.stretch6N_comm a2.lvl b2.lvl, Laurent.stretch6N_comm a2.lvl b1.lvl]
      _ = Laurent.stretch6N b2.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N a1.lvl a2.ser)) := by rw [ha]
      _ = Laurent.stretch6N a1.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N b2.lvl a2.ser)) := by
          rw [Laurent.stretch6N_comm b1.lvl a1.lvl, Laurent.stretch6N_comm b2.lvl a1.lvl, Laurent.stretch6N_comm b2.lvl b1.lvl]
  · rw [Laurent.stretch6N_add_exp, Laurent.stretch6N_add_exp]
    calc Laurent.stretch6N a2.lvl (Laurent.stretch6N b2.lvl (Laurent.stretch6N a1.lvl b1.ser))
        = Laurent.stretch6N a2.lvl (Laurent.stretch6N a1.lvl (Laurent.stretch6N b2.lvl b1.ser)) := by
          rw [Laurent.stretch6N_comm b2.lvl a1.lvl]
      _ = Laurent.stretch6N a2.lvl (Laurent.stretch6N a1.lvl (Laurent.stretch6N b1.lvl b2.ser)) := by rw [hb]
      _ = Laurent.stretch6N a1.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N a2.lvl b2.ser)) := by
          rw [Laurent.stretch6N_comm a2.lvl a1.lvl, Laurent.stretch6N_comm a2.lvl b1.lvl]

private theorem P6.negRaw_resp {a1 a2 : P6Raw C} (ha : P6Equiv a1 a2) :
    P6Equiv (P6.negRaw a1) (P6.negRaw a2) := by
  unfold P6Equiv P6.negRaw at *
  rw [Laurent.stretch6N_neg, Laurent.stretch6N_neg, ha]

private theorem P6.mulRaw_resp {a1 a2 b1 b2 : P6Raw C} (ha : P6Equiv a1 a2) (hb : P6Equiv b1 b2) :
    P6Equiv (P6.mulRaw a1 b1) (P6.mulRaw a2 b2) := by
  unfold P6Equiv P6.mulRaw at *
  rw [Laurent.stretch6N_mul, Laurent.stretch6N_mul]
  congr 1
  · rw [Laurent.stretch6N_add_exp, Laurent.stretch6N_add_exp]
    calc Laurent.stretch6N a2.lvl (Laurent.stretch6N b2.lvl (Laurent.stretch6N b1.lvl a1.ser))
        = Laurent.stretch6N b2.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N a2.lvl a1.ser)) := by
          rw [Laurent.stretch6N_comm a2.lvl b2.lvl, Laurent.stretch6N_comm a2.lvl b1.lvl]
      _ = Laurent.stretch6N b2.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N a1.lvl a2.ser)) := by rw [ha]
      _ = Laurent.stretch6N a1.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N b2.lvl a2.ser)) := by
          rw [Laurent.stretch6N_comm b1.lvl a1.lvl, Laurent.stretch6N_comm b2.lvl a1.lvl, Laurent.stretch6N_comm b2.lvl b1.lvl]
  · rw [Laurent.stretch6N_add_exp, Laurent.stretch6N_add_exp]
    calc Laurent.stretch6N a2.lvl (Laurent.stretch6N b2.lvl (Laurent.stretch6N a1.lvl b1.ser))
        = Laurent.stretch6N a2.lvl (Laurent.stretch6N a1.lvl (Laurent.stretch6N b2.lvl b1.ser)) := by
          rw [Laurent.stretch6N_comm b2.lvl a1.lvl]
      _ = Laurent.stretch6N a2.lvl (Laurent.stretch6N a1.lvl (Laurent.stretch6N b1.lvl b2.ser)) := by rw [hb]
      _ = Laurent.stretch6N a1.lvl (Laurent.stretch6N b1.lvl (Laurent.stretch6N a2.lvl b2.ser)) := by
          rw [Laurent.stretch6N_comm a2.lvl a1.lvl, Laurent.stretch6N_comm a2.lvl b1.lvl]

private theorem P6.invRaw_resp {a1 a2 : P6Raw C} (ha : P6Equiv a1 a2) :
    P6Equiv (P6.invRaw a1) (P6.invRaw a2) := by
  unfold P6Equiv P6.invRaw at *
  by_cases h1 : a1.ser = 0
  · have h2 : a2.ser = 0 := by
      apply Laurent.stretch6N_inj a1.lvl
      rw [← ha, h1, Laurent.stretch6N_zero, Laurent.stretch6N_zero]
    rw [h1, h2]
    have hinv0 : Field.inv (0 : Laurent C) = 0 := by
      show Laurent.inv Laurent.zero = Laurent.zero
      unfold Laurent.inv; simp only [↓reduceDIte]
    rw [hinv0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]
  · have h2 : a2.ser ≠ 0 := fun h => h1 (Laurent.stretch6N_inj a2.lvl (by rw [ha, h, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    rw [Laurent.stretch6N_inv _ _ h1, Laurent.stretch6N_inv _ _ h2, ha]

noncomputable instance : Field (Puiseux6 C) where
  zero := Puiseux6.mk 0 0
  one := Puiseux6.mk 0 1
  add := Quotient.lift₂ (fun a b => Quotient.mk (P6Setoid C) (P6.addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (P6.addRaw_resp ha hb))
  neg := Quotient.lift (fun a => Quotient.mk (P6Setoid C) (P6.negRaw a))
    (fun _ _ ha => Quotient.sound (P6.negRaw_resp ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk (P6Setoid C) (P6.mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (P6.mulRaw_resp ha hb))
  inv := Quotient.lift (fun a => Quotient.mk (P6Setoid C) (P6.invRaw a))
    (fun _ _ ha => Quotient.sound (P6.invRaw_resp ha))
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.addRaw
    simp only [Laurent.stretch6N_add, ← Laurent.stretch6N_add_exp]
    rw [f_add_assoc]
    congr 1; (· congr 1; omega); congr 1 <;> (congr 1; omega))
  add_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.addRaw
    simp only [Laurent.stretch6N_add, ← Laurent.stretch6N_add_exp]
    rw [f_add_comm]; congr 1 <;> (congr 1; omega))
  zero_add a := Quotient.inductionOn a fun x => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.addRaw
    simp only [Laurent.stretch6N_zero, f_zero_add, ← Laurent.stretch6N_add_exp]; congr 1; omega)
  add_neg a := Quotient.inductionOn a fun x => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.addRaw P6.negRaw
    simp only [Laurent.stretch6N_neg, f_add_neg, Laurent.stretch6N_zero])
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.mulRaw
    simp only [Laurent.stretch6N_mul, ← Laurent.stretch6N_add_exp]
    rw [f_mul_assoc]
    congr 1; (· congr 1; omega); congr 1 <;> (congr 1; omega))
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.mulRaw
    simp only [Laurent.stretch6N_mul, ← Laurent.stretch6N_add_exp]
    rw [f_mul_comm]; congr 1 <;> (congr 1; omega))
  one_mul a := Quotient.inductionOn a fun x => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.mulRaw
    simp only [Laurent.stretch6N_one, f_one_mul, ← Laurent.stretch6N_add_exp]; congr 1; omega)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.mulRaw P6.addRaw
    simp only [Laurent.stretch6N_mul, Laurent.stretch6N_add, ← Laurent.stretch6N_add_exp]
    rw [f_left_distrib]
    congr 1 <;> (congr 1 <;> (congr 1; omega)))
  one_ne_zero := fun h => by
    have hq : Laurent.stretch6N 0 (1 : Laurent C) = Laurent.stretch6N 0 0 := Quotient.exact h
    exact f_one_ne_zero hq
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => Quotient.sound (by
    change P6Equiv _ _; unfold P6Equiv P6.mulRaw P6.invRaw
    have hnz : x.ser ≠ 0 := fun h0 => hx (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    rw [Laurent.stretch6N_inv _ _ hnz, f_mul_inv _ (fun h => hnz (Laurent.stretch6N_inj x.lvl (h.trans (Laurent.stretch6N_zero _).symm))),
        Laurent.stretch6N_one, Laurent.stretch6N_one])) ha

theorem Puiseux6.mk_stretch6 (k : Nat) (f : Laurent C) :
    Puiseux6.mk (k + 1) (Laurent.stretch6 f) = Puiseux6.mk k f := by
  apply Quotient.sound
  change P6Equiv _ _; unfold P6Equiv
  show Laurent.stretch6N k (Laurent.stretch6N 1 f) = Laurent.stretch6N (k + 1) f
  rw [← Laurent.stretch6N_add_exp, Nat.add_comm]

theorem Puiseux6.ofConst_add (a b : C) :
    Puiseux6.ofConst (a + b) = Puiseux6.ofConst a + Puiseux6.ofConst b := by
  apply Quotient.sound; change P6Equiv _ _; unfold P6Equiv P6.addRaw
  simp only [Laurent.stretch6N, Laurent.ofConst_add]

theorem Puiseux6.ofConst_mul (a b : C) :
    Puiseux6.ofConst (a * b) = Puiseux6.ofConst a * Puiseux6.ofConst b := by
  apply Quotient.sound; change P6Equiv _ _; unfold P6Equiv P6.mulRaw
  simp only [Laurent.stretch6N, Laurent.ofConst_mul]

theorem Puiseux6.ofConst_one : Puiseux6.ofConst (1 : C) = (1 : Puiseux6 C) := rfl

theorem Puiseux6.ofConst_ne_zero {c : C} (hc : c ≠ 0) : Puiseux6.ofConst c ≠ 0 := by
  intro h
  have hq : Laurent.ofConst c = 0 := Quotient.exact h
  have := congrArg (fun x => x.coeff 0) hq
  simp only [Laurent.ofConst, ↓reduceIte] at this
  exact hc this

instance [CharNe2 C] : CharNe2 (Puiseux6 C) where
  two_ne_zero := by
    have h : (2 : Puiseux6 C) = Puiseux6.ofConst (2 : C) := by
      rw [f_two_eq, f_two_eq, Puiseux6.ofConst_add, Puiseux6.ofConst_one]
    rw [h]; exact Puiseux6.ofConst_ne_zero CharNe2.two_ne_zero

instance [CharNe3 C] : CharNe3 (Puiseux6 C) where
  three_ne_zero := by
    have h : (3 : Puiseux6 C) = Puiseux6.ofConst (3 : C) := by
      rw [f_three_eq, f_three_eq, Puiseux6.ofConst_add, Puiseux6.ofConst_add, Puiseux6.ofConst_one]
    rw [h]; exact Puiseux6.ofConst_ne_zero CharNe3.three_ne_zero

/-- Valuation `Puiseux6 C → Q` sending `(k, f)` (for `f ≠ 0`) to `val(f) / 6^k`. -/
noncomputable def P6.valRaw (a : P6Raw C) : Q :=
  letI := Classical.propDecidable
  if h : a.ser = 0 then 0
  else Q.mk (Laurent.val h) (6 ^ a.lvl) (Nat.pow_pos (Nat.succ_pos 5))

private theorem P6.valRaw_resp {a b : P6Raw C} (hab : P6Equiv a b) :
    P6.valRaw a = P6.valRaw b := by
  unfold P6.valRaw P6Equiv at *
  by_cases ha : a.ser = 0
  · have hb : b.ser = 0 := Laurent.stretch6N_inj a.lvl (by rw [← hab, ha, Laurent.stretch6N_zero, Laurent.stretch6N_zero])
    simp [ha, hb]
  · have hb : b.ser ≠ 0 := fun h => ha (Laurent.stretch6N_inj b.lvl (by rw [hab, h, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    simp only [ha, hb, ↓reduceDIte]
    apply Quotient.sound
    change QEquiv _ _; unfold QEquiv
    obtain ⟨hsa, hva⟩ := Laurent.stretch6N_val b.lvl ha
    obtain ⟨hsb, hvb⟩ := Laurent.stretch6N_val a.lvl hb
    have hval_eq : Laurent.val hsa = Laurent.val hsb := by
      apply Laurent.val_unique hsa
      · rw [hab]; exact Laurent.val_ne_zero hsb
      · intro i hi; rw [hab]; exact Laurent.val_min hsb i hi
    rw [hva, hvb] at hval_eq
    simpa [Int.mul_comm] using hval_eq

noncomputable def Puiseux6.valQ : Puiseux6 C → Q :=
  Quotient.lift P6.valRaw (fun _ _ h => P6.valRaw_resp h)

private theorem six_pow_not_div_7 (k : Nat) (v : Int) :
    (7 : Int) * v ≠ (3 : Int) * ((6 ^ k : Nat) : Int) := by
  have hmod : ((6 ^ k : Nat) : Int) % 7 = 1 ∨ ((6 ^ k : Nat) : Int) % 7 = 6 := by
    induction k with
    | zero => left; omega
    | succ m ih =>
      rw [Nat.pow_succ, Int.natCast_mul]
      cases ih with
      | inl h => right; omega
      | inr h => left; omega
  omega

/-- `Puiseux6 C` carries a `Q`-valued non-archimedean valuation with `v(2) = v(3) = 0`,
    `v(t) = 1`, and `∀ x ≠ 0, 7 * v(x) ≠ 3`! -/
noncomputable def Puiseux6.valuation : ValuationQ (Puiseux6 C) where
  val := Puiseux6.valQ
  val_mul a b ha hb := Quotient.inductionOn₂ a b (fun x y hx hy => by
    have hnx : x.ser ≠ 0 := fun h0 => hx (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    have hny : y.ser ≠ 0 := fun h0 => hy (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    obtain ⟨hsx, hvx⟩ := Laurent.stretch6N_val y.lvl hnx
    obtain ⟨hsy, hvy⟩ := Laurent.stretch6N_val x.lvl hny
    have hprod : Laurent.stretch6N y.lvl x.ser * Laurent.stretch6N x.lvl y.ser ≠ 0 := f_mul_ne_zero hsx hsy
    show P6.valRaw (P6.mulRaw x y) = P6.valRaw x + P6.valRaw y
    unfold P6.valRaw P6.mulRaw
    simp only [hprod, hnx, hny, ↓reduceDIte]
    apply Quotient.sound
    change QEquiv _ _; unfold QEquiv Q.addRaw
    dsimp only
    simp only [Int.natCast_mul]
    have hm : Laurent.val hprod = Laurent.val hsx + Laurent.val hsy := Laurent.val_mul hsx hsy
    rw [hm, hvx, hvy, Nat.pow_add, Int.natCast_mul, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl) ha hb
  val_add_ge_min a b ha hb hab := Quotient.inductionOn₂ a b (fun x y hx hy hxy => by
    have hnx : x.ser ≠ 0 := fun h0 => hx (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    have hny : y.ser ≠ 0 := fun h0 => hy (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    obtain ⟨hsx, hvx⟩ := Laurent.stretch6N_val y.lvl hnx
    obtain ⟨hsy, hvy⟩ := Laurent.stretch6N_val x.lvl hny
    have hsum : Laurent.stretch6N y.lvl x.ser + Laurent.stretch6N x.lvl y.ser ≠ 0 := fun h0 =>
      hxy (Quotient.sound (by
        change P6Equiv _ _; unfold P6Equiv P6.addRaw; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    have hge := Laurent.val_add_ge_min hsx hsy hsum
    change (P6.valRaw x ≤ P6.valRaw y → P6.valRaw x ≤ P6.valRaw (P6.addRaw x y)) ∧
           (P6.valRaw y ≤ P6.valRaw x → P6.valRaw y ≤ P6.valRaw (P6.addRaw x y))
    unfold P6.valRaw P6.addRaw
    simp only [hnx, hny, hsum, ↓reduceDIte]
    have h6x : (0 : Int) < ((6 ^ x.lvl : Nat) : Int) := by have := Nat.pow_pos (a := 6) (n := x.lvl) (by omega); omega
    have h6y : (0 : Int) < ((6 ^ y.lvl : Nat) : Int) := by have := Nat.pow_pos (a := 6) (n := y.lvl) (by omega); omega
    constructor
    · intro hle
      change Q.leRaw _ _ at hle ⊢; unfold Q.leRaw at hle ⊢; dsimp only at hle ⊢
      have h1 : Laurent.val hsx ≤ Laurent.val hsy := by
        rw [hvx, hvy]; simpa [Int.mul_comm] using hle
      have h2 := hge.1 h1
      rw [hvx] at h2
      rw [Nat.pow_add, Int.natCast_mul]
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt h6x)
      calc Laurent.val hnx * (((6 ^ x.lvl : Nat) : Int) * ((6 ^ y.lvl : Nat) : Int))
          = (((6 ^ y.lvl : Nat) : Int) * Laurent.val hnx) * ((6 ^ x.lvl : Nat) : Int) := by ac_rfl
        _ ≤ Laurent.val hsum * ((6 ^ x.lvl : Nat) : Int) := h3
    · intro hle
      change Q.leRaw _ _ at hle ⊢; unfold Q.leRaw at hle ⊢; dsimp only at hle ⊢
      have h1 : Laurent.val hsy ≤ Laurent.val hsx := by
        rw [hvx, hvy]; simpa [Int.mul_comm] using hle
      have h2 := hge.2 h1
      rw [hvy] at h2
      rw [Nat.pow_add, Int.natCast_mul]
      have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt h6y)
      calc Laurent.val hny * (((6 ^ x.lvl : Nat) : Int) * ((6 ^ y.lvl : Nat) : Int))
          = (((6 ^ x.lvl : Nat) : Int) * Laurent.val hny) * ((6 ^ y.lvl : Nat) : Int) := by ac_rfl
        _ ≤ Laurent.val hsum * ((6 ^ y.lvl : Nat) : Int) := h3) ha hb hab
  val_add_eq_of_lt a b ha hb hlt := Quotient.inductionOn₂ a b (fun x y hx hy hlt' => by
    have hnx : x.ser ≠ 0 := fun h0 => hx (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    have hny : y.ser ≠ 0 := fun h0 => hy (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    obtain ⟨hsx, hvx⟩ := Laurent.stretch6N_val y.lvl hnx
    obtain ⟨hsy, hvy⟩ := Laurent.stretch6N_val x.lvl hny
    have hlt_int : Laurent.val hsx < Laurent.val hsy := by
      rcases hlt' with ⟨hle, hne⟩
      change P6.valRaw x ≤ P6.valRaw y at hle
      change P6.valRaw x ≠ P6.valRaw y at hne
      unfold P6.valRaw at hle hne
      simp only [hnx, hny, ↓reduceDIte] at hle hne
      change Q.leRaw _ _ at hle; unfold Q.leRaw at hle; dsimp only at hle
      have hne_int : Laurent.val hnx * ((6 ^ y.lvl : Nat) : Int) ≠ Laurent.val hny * ((6 ^ x.lvl : Nat) : Int) :=
        fun heq => hne (Quotient.sound heq)
      rw [hvx, hvy]
      have hc1 : ((6 ^ y.lvl : Nat) : Int) * Laurent.val hnx = Laurent.val hnx * ((6 ^ y.lvl : Nat) : Int) := Int.mul_comm _ _
      have hc2 : ((6 ^ x.lvl : Nat) : Int) * Laurent.val hny = Laurent.val hny * ((6 ^ x.lvl : Nat) : Int) := Int.mul_comm _ _
      omega
    obtain ⟨hsum, hvsum⟩ := Laurent.val_add_eq_of_lt hsx hsy hlt_int
    have hne_q : Puiseux6.mk (x.lvl + y.lvl) (Laurent.stretch6N y.lvl x.ser + Laurent.stretch6N x.lvl y.ser) ≠ 0 := fun h0 => by
      have hq := Quotient.exact h0
      change P6Equiv (P6.addRaw x y) ⟨0, 0⟩ at hq; unfold P6Equiv P6.addRaw at hq
      simp only [Laurent.stretch6N, Laurent.stretch6N_zero] at hq
      exact hsum hq
    refine ⟨hne_q, ?_⟩
    show P6.valRaw (P6.addRaw x y) = P6.valRaw x
    unfold P6.valRaw P6.addRaw
    simp only [hsum, hnx, ↓reduceDIte]
    apply Quotient.sound
    change QEquiv _ _; unfold QEquiv; dsimp only
    rw [hvsum, hvx, Nat.pow_add, Int.natCast_mul]
    ac_rfl) ha hb hlt
  val_neg a ha := Quotient.inductionOn a (fun x hx => by
    have hnx : x.ser ≠ 0 := fun h0 => hx (Quotient.sound (by
      change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
    have hnn : -x.ser ≠ 0 := f_neg_ne_zero hnx
    show P6.valRaw (P6.negRaw x) = P6.valRaw x
    unfold P6.valRaw P6.negRaw
    simp only [hnn, hnx, ↓reduceDIte]
    rw [Laurent.val_neg hnx]) ha
  val_one := by
    show P6.valRaw ⟨0, 1⟩ = 0
    unfold P6.valRaw
    have h1 : (1 : Laurent C) ≠ 0 := f_one_ne_zero
    simp only [h1, ↓reduceDIte]
    apply Quotient.sound
    change QEquiv _ _; unfold QEquiv; dsimp only
    obtain ⟨hc, hvc⟩ := Laurent.val_ofConst (C := C) (c := 1) f_one_ne_zero
    have hv1 : Laurent.val h1 = 0 := by
      have : Laurent.val h1 = Laurent.val hc := Laurent.val_unique h1 (Laurent.val_ne_zero hc) (Laurent.val_min hc)
      rw [this, hvc]
    rw [hv1]

/-- **Main Structural Theorem for `Puiseux6 C`**:
    For ANY field `C` (`char ≠ 2, 3`) containing `ω` (`ω^2 + ω + 1 = 0`) and closed under
    square roots and cube roots, the field `Puiseux6 C` satisfies `InF2 (Puiseux6 C)`
    and `¬ InF3 (Puiseux6 C)`! -/
theorem puiseux6_inF2_and_not_inF3 [CharNe2 C] [CharNe3 C]
    (ω : C) (hω : ω * ω + ω + 1 = 0)
    (hsqrt : ∀ a : C, ∃ r : C, r * r = a)
    (hcbrt : ∀ a : C, ∃ r : C, r * r * r = a) :
    InF2 (Puiseux6 C) ∧ ¬ InF3 (Puiseux6 C) := by
  constructor
  · -- InF2 (Puiseux6 C): every element has a square root and a cube root, so Cardano applies!
    apply inF2_of_monic_cubic_roots
    apply monic_cubic_root
    · intro a
      refine Quotient.inductionOn a fun x => ?_
      obtain ⟨r, hr⟩ := Laurent.exists_sqrt_stretch6 hsqrt x.ser
      refine ⟨Puiseux6.mk (x.lvl + 1) r, ?_⟩
      apply Quotient.sound
      change P6Equiv (P6.mulRaw ⟨x.lvl + 1, r⟩ ⟨x.lvl + 1, r⟩) x
      unfold P6Equiv P6.mulRaw
      rw [← Laurent.stretch6N_mul, hr]
      show Laurent.stretch6N x.lvl (Laurent.stretch6N (x.lvl + 1) (Laurent.stretch6N 1 x.ser))
         = Laurent.stretch6N (x.lvl + 1 + (x.lvl + 1)) x.ser
      simp only [← Laurent.stretch6N_add_exp]; congr 1; omega
    · intro a
      refine Quotient.inductionOn a fun x => ?_
      obtain ⟨r, hr⟩ := Laurent.exists_cbrt_stretch6 hcbrt x.ser
      refine ⟨Puiseux6.mk (x.lvl + 1) r, ?_⟩
      apply Quotient.sound
      change P6Equiv (P6.mulRaw (P6.mulRaw ⟨x.lvl + 1, r⟩ ⟨x.lvl + 1, r⟩) ⟨x.lvl + 1, r⟩) x
      unfold P6Equiv P6.mulRaw
      simp only [Laurent.stretch6N_mul, ← Laurent.stretch6N_add_exp]
      have h1 : x.lvl + (x.lvl + 1 + (x.lvl + 1)) = x.lvl + (x.lvl + 1) + (x.lvl + 1) := by omega
      have h2 : Laurent.stretch6N (x.lvl + (x.lvl + 1) + (x.lvl + 1)) (r * r * r)
          = Laurent.stretch6N (x.lvl + (x.lvl + 1) + (x.lvl + 1)) (Laurent.stretch6 x.ser) := by rw [hr]
      simp only [Laurent.stretch6N_mul] at h2
      have h3 : x.lvl + (x.lvl + 1 + (x.lvl + 1)) = x.lvl + (x.lvl + 1) + (x.lvl + 1) := h1
      -- Rewrite all three stretch6N exponents to match:
      have e1 : x.lvl + ((x.lvl + 1) + (x.lvl + 1)) = x.lvl + (x.lvl + 1) + (x.lvl + 1) := by omega
      rw [e1, ← Laurent.stretch6N_mul, ← Laurent.stretch6N_mul, hr]
      show Laurent.stretch6N (x.lvl + (x.lvl + 1) + (x.lvl + 1)) (Laurent.stretch6N 1 x.ser)
         = Laurent.stretch6N (x.lvl + 1 + (x.lvl + 1) + (x.lvl + 1)) x.ser
      rw [← Laurent.stretch6N_add_exp]; congr 1; omega
  · -- ¬ InF3 (Puiseux6 C): apply not_inF3_of_valuation with ω_P6, t_P6, and Puiseux6.valuation!
    have hω_p6 : Puiseux6.ofConst ω * Puiseux6.ofConst ω + Puiseux6.ofConst ω + 1 = 0 := by
      rw [← Puiseux6.ofConst_mul, ← Puiseux6.ofConst_add, ← Puiseux6.ofConst_one, ← Puiseux6.ofConst_add, hω]
      apply Quotient.sound; change P6Equiv _ _; unfold P6Equiv
      apply Laurent.ext; intro i
      change (if i = 0 then (0 : C) else 0) = 0
      split <;> rfl
    have ht_ne : (Puiseux6.tVar (C := C)) ≠ 0 := fun h => by
      have hq : (Laurent.tVar (C := C)) = 0 := Quotient.exact h
      have := congrArg (fun x => x.coeff 1) hq
      simp only [Laurent.tVar, ↓reduceIte] at this
      exact f_one_ne_zero this
    apply not_inF3_of_valuation (Puiseux6.ofConst ω) Puiseux6.tVar hω_p6 ht_ne Puiseux6.valuation
    · -- v(2) = 0
      have h2eq : (2 : Puiseux6 C) = Puiseux6.ofConst (2 : C) := by
        rw [f_two_eq, f_two_eq, Puiseux6.ofConst_add, Puiseux6.ofConst_one]
      rw [h2eq]
      show P6.valRaw ⟨0, Laurent.ofConst (2 : C)⟩ = 0
      unfold P6.valRaw
      obtain ⟨h2ne, hv2⟩ := Laurent.val_ofConst (C := C) (c := (2 : C)) CharNe2.two_ne_zero
      simp only [h2ne, ↓reduceDIte]
      apply Quotient.sound; change QEquiv _ _; unfold QEquiv; dsimp only
      rw [hv2]
    · -- v(3) = 0
      have h3eq : (3 : Puiseux6 C) = Puiseux6.ofConst (3 : C) := by
        rw [f_three_eq, f_three_eq, Puiseux6.ofConst_add, Puiseux6.ofConst_add, Puiseux6.ofConst_one]
      rw [h3eq]
      show P6.valRaw ⟨0, Laurent.ofConst (3 : C)⟩ = 0
      unfold P6.valRaw
      obtain ⟨h3ne, hv3⟩ := Laurent.val_ofConst (C := C) (c := (3 : C)) CharNe3.three_ne_zero
      simp only [h3ne, ↓reduceDIte]
      apply Quotient.sound; change QEquiv _ _; unfold QEquiv; dsimp only
      rw [hv3]
    · -- v(t) = 1
      show P6.valRaw ⟨0, Laurent.tVar⟩ = 1
      unfold P6.valRaw
      obtain ⟨htne, hvt⟩ := Laurent.val_tVar (C := C)
      simp only [htne, ↓reduceDIte]
      apply Quotient.sound; change QEquiv _ _; unfold QEquiv; dsimp only
      rw [hvt]
    · -- ∀ x ≠ 0, 7 * v(x) ≠ 3
      intro x hx
      refine Quotient.inductionOn x (fun r hr => ?_) hx
      have hnr : r.ser ≠ 0 := fun h0 => hr (Quotient.sound (by
        change P6Equiv _ _; unfold P6Equiv; rw [h0, Laurent.stretch6N_zero, Laurent.stretch6N_zero]))
      show (7 : Q) * P6.valRaw r ≠ (3 : Q)
      unfold P6.valRaw
      simp only [hnr, ↓reduceDIte]
      intro heq
      have h7eq : (7 : Q) = Q.ofInt 7 := by
        apply Quotient.sound; change QEquiv _ _; unfold QEquiv Q.addRaw; decide
      have h3eq : (3 : Q) = Q.ofInt 3 := by
        apply Quotient.sound; change QEquiv _ _; unfold QEquiv Q.addRaw; decide
      rw [h7eq, h3eq] at heq
      have hq := Quotient.exact heq
      change QEquiv _ _ at hq; unfold QEquiv Q.mulRaw at hq; dsimp only at hq
      simp only [Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul] at hq
      exact six_pow_not_div_7 r.lvl (Laurent.val hnr) hq

end Puiseux6Def

end PuiseuxField

/-! ## Section 6: Conjecture 6 (`c:uniqueidemp`) in Dimension 3 -/

section Conjecture6Dim3
set_option linter.unusedSectionVars false
variable {K : Type u} [Field K] [CharNe2 K] [CharNe3 K]

/-- Exact cardinality predicate: `A` has exactly `m` distinct idempotents, witnessed by a
    list `L` of length `m` of pairwise distinct idempotents covering all idempotents of `A`. -/
def PairwiseDistinct {α : Type u} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ PairwiseDistinct xs

def EvoAlg3.HasExactIdempCount (A : EvoAlg3 K) (m : Nat) : Prop :=
  ∃ L : List (K × K × K),
    L.length = m ∧
    PairwiseDistinct L ∧
    (∀ p : K × K × K, A.IsIdemp p.1 p.2.1 p.2.2 ↔ p ∈ L)

/-- Helper: quadratic equation `x^2 - x + c = 0` when `c = 1/4` has unique root `1/2`. -/
private theorem quad_double_root (x : K) :
    x * x - x + (1 : K) / ((2 : K) * (2 : K)) = 0 ↔ x = (1 : K) / (2 : K) := by
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
  have hfac : x * x - x + (1 : K) / ((2 : K) * (2 : K)) = (x - (1 : K) / (2 : K)) * (x - (1 : K) / (2 : K)) := by
    rw [f_sub_eq x, f_left_distrib, f_right_distrib, f_right_distrib,
        f_mul_neg, f_neg_mul, f_neg_mul_neg]
    have hsq : ((1 : K) / (2 : K)) * ((1 : K) / (2 : K)) = (1 : K) / ((2 : K) * (2 : K)) := by
      apply f_mul_right_cancel h4
      rw [f_div_mul_cancel 1 _ h4]
      calc ((1 : K) / 2 * ((1 : K) / 2)) * (2 * 2)
          = ((1 : K) / 2 * 2) * ((1 : K) / 2 * 2) := by ac_rfl
        _ = 1 * 1 := by rw [f_div_mul_cancel 1 2 h2]
        _ = 1 := f_one_mul 1
    have hmid : -(x * ((1 : K) / (2 : K))) + -(((1 : K) / (2 : K)) * x) = -x := by
      rw [f_mul_comm ((1 : K) / 2) x, ← f_neg_add_rev, ← f_two_mul]
      congr 1
      calc (2 : K) * (x * ((1 : K) / (2 : K))) = x * ((2 : K) * ((1 : K) / (2 : K))) := by ac_rfl
        _ = x := by rw [f_mul_div_cancel 1 2 h2, f_mul_one]
    rw [hsq, f_sub_eq (x * x)]
    calc x * x + -x + (1 : K) / (2 * 2)
        = x * x + (-(x * ((1 : K) / 2)) + -(((1 : K) / 2) * x)) + (1 : K) / (2 * 2) := by rw [hmid]
      _ = x * x + -(((1 : K) / 2) * x) + (-(x * ((1 : K) / 2)) + (1 : K) / (2 * 2)) := by ac_rfl
  rw [hfac]
  constructor
  · intro h
    cases f_mul_eq_zero h with
    | inl h1 => exact f_sub_eq_zero.mp h1
    | inr h1 => exact f_sub_eq_zero.mp h1
  · intro h; rw [h, f_sub_self, f_zero_mul]

/-- Helper: `x * x = x ↔ x = 0 ∨ x = 1`. -/
private theorem sq_eq_self_iff (x : K) : x * x = x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have h0 : x * (x - 1) = 0 := by
      rw [f_left_distrib_sub, f_mul_one, h, f_sub_self]
    cases f_mul_eq_zero h0 with
    | inl hx => exact Or.inl hx
    | inr hx => exact Or.inr (f_sub_eq_zero.mp hx)
  · intro h; cases h with
    | inl hx => rw [hx, f_zero_mul]
    | inr hx => rw [hx, f_one_mul]

/-- Helper: 2D algebra `U_2` (`e0^2 = 3/4 e0 + 1/4 e1`, `e1^2 = 1/4 e0 + 3/4 e1`)
    has only two solutions `(0, 0)` and `(1, 1)`. -/
private theorem u2_solutions (x0 x1 : K) :
    ((3 : K) / ((2 : K) * (2 : K)) * (x0 * x0) + (1 : K) / ((2 : K) * (2 : K)) * (x1 * x1) = x0 ∧
     (1 : K) / ((2 : K) * (2 : K)) * (x0 * x0) + (3 : K) / ((2 : K) * (2 : K)) * (x1 * x1) = x1) ↔
    (x0 = 0 ∧ x1 = 0) ∨ (x0 = 1 ∧ x1 = 1) := by
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
  have h31 : (3 : K) + 1 = (2 : K) * (2 : K) := by
    rw [f_three_eq, f_two_eq, f_left_distrib, f_right_distrib, f_one_mul]; ac_rfl
  have h3m1 : (3 : K) - 1 = (2 : K) := by
    rw [f_three_eq, f_two_eq, f_sub_eq, f_add_assoc, f_add_neg, f_add_zero]
  constructor
  · intro ⟨e0, e1⟩
    -- Add: x0^2 + x1^2 = x0 + x1; Subtract: (1/2)(x0^2 - x1^2) = x0 - x1 => (x0 - x1)(x0 + x1 - 2) = 0!
    have hadd : x0 * x0 + x1 * x1 = x0 + x1 := by
      have hsum_e : ((3 : K) / ((2 : K) * (2 : K)) * (x0 * x0) + (1 : K) / ((2 : K) * (2 : K)) * (x1 * x1))
          + ((1 : K) / ((2 : K) * (2 : K)) * (x0 * x0) + (3 : K) / ((2 : K) * (2 : K)) * (x1 * x1)) = x0 + x1 := by
        rw [e0, e1]
      have hs := congrArg (fun a => a * ((2 : K) * (2 : K))) hsum_e
      apply f_mul_right_cancel h4
      rw [← hs]
      repeat rw [f_right_distrib]
      have s3 : ∀ a : K, (3 : K) / ((2 : K) * (2 : K)) * a * ((2 : K) * (2 : K)) = (3 : K) * a := fun a => by
        calc (3 : K) / (2 * 2) * a * (2 * 2) = ((3 : K) / (2 * 2) * (2 * 2)) * a := by ac_rfl
          _ = (3 : K) * a := by rw [f_div_mul_cancel _ _ h4]
      have s1 : ∀ a : K, (1 : K) / ((2 : K) * (2 : K)) * a * ((2 : K) * (2 : K)) = a := fun a => by
        calc (1 : K) / (2 * 2) * a * (2 * 2) = ((1 : K) / (2 * 2) * (2 * 2)) * a := by ac_rfl
          _ = a := by rw [f_div_mul_cancel _ _ h4, f_one_mul]
      rw [s3, s1, s1, s3, ← h31]
      rw [f_left_distrib (x0 * x0) (3 : K) 1, f_left_distrib (x1 * x1) (3 : K) 1, f_mul_one, f_mul_one]
      ac_rfl
    have hsub : (x0 - x1) * (x0 + x1 - (2 : K)) = 0 := by
      have hdiff_e : ((3 : K) / ((2 : K) * (2 : K)) * (x0 * x0) + (1 : K) / ((2 : K) * (2 : K)) * (x1 * x1))
          - ((1 : K) / ((2 : K) * (2 : K)) * (x0 * x0) + (3 : K) / ((2 : K) * (2 : K)) * (x1 * x1)) = x0 - x1 := by
        rw [e0, e1]
      have hd := congrArg (fun a => a * ((2 : K) * (2 : K))) hdiff_e
      have hsub2 : (2 : K) * (x0 * x0 - x1 * x1) = ((2 : K) * (2 : K)) * (x0 - x1) := by
        calc (2 : K) * (x0 * x0 - x1 * x1)
            = ((3 : K) - 1) * (x0 * x0) - ((3 : K) - 1) * (x1 * x1) := by rw [h3m1, f_left_distrib_sub]
          _ = ((3 : K) / (2 * 2) * (x0 * x0) + (1 : K) / (2 * 2) * (x1 * x1)
               - ((1 : K) / (2 * 2) * (x0 * x0) + (3 : K) / (2 * 2) * (x1 * x1))) * ((2 : K) * (2 : K)) := by
              rw [f_right_distrib_sub _ _ ((2 : K) * (2 : K)), f_right_distrib, f_right_distrib]
              have s3 : ∀ a : K, (3 : K) / ((2 : K) * (2 : K)) * a * ((2 : K) * (2 : K)) = (3 : K) * a := fun a => by
                calc (3 : K) / (2 * 2) * a * (2 * 2) = ((3 : K) / (2 * 2) * (2 * 2)) * a := by ac_rfl
                  _ = (3 : K) * a := by rw [f_div_mul_cancel _ _ h4]
              have s1 : ∀ a : K, (1 : K) / ((2 : K) * (2 : K)) * a * ((2 : K) * (2 : K)) = a := fun a => by
                calc (1 : K) / (2 * 2) * a * (2 * 2) = ((1 : K) / (2 * 2) * (2 * 2)) * a := by ac_rfl
                  _ = a := by rw [f_div_mul_cancel _ _ h4, f_one_mul]
              rw [s3, s1, s1, s3, f_right_distrib_sub, f_right_distrib_sub, f_one_mul, f_one_mul]
              repeat rw [f_sub_eq]
              repeat rw [f_neg_add_rev]
              repeat rw [f_neg_neg]
              ac_rfl
          _ = (x0 - x1) * ((2 : K) * (2 : K)) := hd
          _ = ((2 : K) * (2 : K)) * (x0 - x1) := by ac_rfl
      have hsub3 : (x0 - x1) * (x0 + x1) = (2 : K) * (x0 - x1) := by
        apply f_mul_left_cancel h2
        have hsq : (x0 - x1) * (x0 + x1) = x0 * x0 - x1 * x1 := by
          rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_mul_comm x1 x0]
          repeat rw [f_sub_eq]
          calc x0 * x0 + -(x0 * x1) + (x0 * x1 + -(x1 * x1))
              = (x0 * x0 + -(x1 * x1)) + (-(x0 * x1) + x0 * x1) := by ac_rfl
            _ = x0 * x0 + -(x1 * x1) := by rw [f_neg_add, f_add_zero]
        rw [hsq, hsub2]; ac_rfl
      rw [f_left_distrib_sub, hsub3, f_mul_comm (x0 - x1) 2, f_sub_self]
    cases f_mul_eq_zero hsub with
    | inl heq =>
      have hx : x0 = x1 := f_sub_eq_zero.mp heq
      rw [← hx] at hadd
      have hsq : x0 * x0 = x0 := by
        apply f_mul_left_cancel h2; rw [f_two_mul, f_two_mul]; exact hadd
      cases (sq_eq_self_iff x0).mp hsq with
      | inl h0 => exact Or.inl ⟨h0, hx.symm.trans h0⟩
      | inr h1 => exact Or.inr ⟨h1, hx.symm.trans h1⟩
    | inr hsum2 =>
      -- x0 + x1 = 2, and x0^2 + x1^2 = 2 => (x0 - 1)^2 + (x1 - 1)^2 = 0, wait: x1 = 2 - x0 => 2*(x0 - 1)^2 = 0!
      have hx1 : x1 = (2 : K) - x0 := by
        apply f_add_left_cancel (a := x0)
        rw [f_sub_eq_zero.mp hsum2, f_sub_eq, f_add_comm 2 (-x0), ← f_add_assoc, f_add_neg, f_zero_add]
      have hsq1 : (2 : K) * ((x0 - 1) * (x0 - 1)) = 0 := by
        have h2eq : x0 * x0 + ((2 : K) - x0) * ((2 : K) - x0) = (2 : K) := by
          rw [← hx1, hadd, f_sub_eq_zero.mp hsum2]
        have hexp : x0 * x0 + ((2 : K) - x0) * ((2 : K) - x0) - (2 : K)
            = (2 : K) * ((x0 - 1) * (x0 - 1)) := by
          rw [f_sub_eq 2 x0, f_sub_eq x0 1]
          repeat rw [f_left_distrib]
          repeat rw [f_right_distrib]
          repeat rw [f_mul_neg]
          repeat rw [f_neg_mul]
          repeat rw [f_neg_neg]
          repeat rw [f_one_mul]
          repeat rw [f_mul_one]
          have h4' : (2 : K) * (2 : K) = (2 : K) + (1 : K) + (1 : K) := by
            rw [f_two_eq, f_left_distrib, f_right_distrib, f_one_mul]; ac_rfl
          rw [f_left_distrib (2 : K) (x0 * x0) (-x0), f_left_distrib (2 : K) (-x0) 1,
              f_mul_neg, f_sub_eq, h4', f_two_mul (x0 * x0), f_two_mul x0, f_mul_comm x0 2, f_two_mul x0,
              f_two_mul (1 : K), f_neg_add_rev]
          calc x0 * x0 + (2 + 1 + 1 + (-x0 + -x0) + (-x0 + -x0 + x0 * x0)) + -2
              = (x0 * x0 + x0 * x0 + (-x0 + -x0) + (-x0 + -x0 + (1 + 1))) + (2 + -2) := by ac_rfl
            _ = x0 * x0 + x0 * x0 + (-x0 + -x0) + (-x0 + -x0 + (1 + 1)) := by
                rw [f_add_neg, f_add_zero]
        rw [← hexp, h2eq, f_sub_self]
      cases f_mul_eq_zero hsq1 with
      | inl h => exact absurd h h2
      | inr h =>
        have hx0 : x0 = 1 := by
          cases f_mul_eq_zero h with | inl h' => exact f_sub_eq_zero.mp h' | inr h' => exact f_sub_eq_zero.mp h'
        have hx1' : x1 = 1 := by
          rw [hx1, hx0, f_two_eq, f_sub_eq, f_add_assoc, f_add_neg, f_add_zero]
        exact Or.inr ⟨hx0, hx1'⟩
  · intro h; cases h with
    | inl h0 => rcases h0 with ⟨rfl, rfl⟩; simp [f_mul_zero, f_zero_add]
    | inr h1 =>
      rcases h1 with ⟨rfl, rfl⟩
      have hsum : (3 : K) / ((2 : K) * (2 : K)) + (1 : K) / ((2 : K) * (2 : K)) = 1 := by
        apply f_mul_right_cancel h4
        rw [f_right_distrib, f_div_mul_cancel _ _ h4, f_div_mul_cancel _ _ h4, f_one_mul, h31]
      simp only [f_mul_one, hsum, f_add_comm ((1 : K) / (2 * 2)), and_self]

/-- **Bonus Theorem: Conjecture 6 (`c:uniqueidemp`) in Dimension 3**:
    Over ANY field `K` (`char ≠ 2, 3`) containing `ω` (`ω^2 + ω + 1 = 0`) and closed under
    square roots (in particular `K = ℂ`), for EVERY `m ∈ {2, 3, 4, 5, 6, 7, 8}` there exists
    a 3-dimensional perfect evolution `K`-algebra with EXACTLY `m` distinct idempotents! -/
theorem conjecture6_dim3 (ω : K) (hω : ω * ω + ω + 1 = 0)
    (hsqrt : ∀ a : K, ∃ r : K, r * r = a)
    (m : Nat) (hm1 : 2 ≤ m) (hm2 : m ≤ 8) :
    ∃ A : EvoAlg3 K, A.IsPerfect ∧ A.HasExactIdempCount m := by
  have h2 : (2 : K) ≠ 0 := CharNe2.two_ne_zero
  have h3 : (3 : K) ≠ 0 := CharNe3.three_ne_zero
  have h4 : (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h2 h2
  have h8 : (2 : K) * (2 : K) * (2 : K) ≠ 0 := f_mul_ne_zero h4 h2
  have h01 : (0 : K) ≠ 1 := f_one_ne_zero.symm
  have hhalf_ne0 : (1 : K) / (2 : K) ≠ 0 := f_div_ne_zero f_one_ne_zero h2
  have hhalf_ne1 : (1 : K) / (2 : K) ≠ 1 := fun h => by
    have := congrArg (fun a => a * (2 : K)) h
    rw [f_div_mul_cancel 1 2 h2, f_one_mul, f_two_eq] at this
    have : (0 : K) = 1 := f_add_left_cancel (a := (1 : K)) (by rw [f_add_zero]; exact this)
    exact f_one_ne_zero this.symm
  -- Helper for lower-triangular 3D det:
  have hdet_u2 : ((3 : K) / (2 * 2)) * ((3 : K) / (2 * 2)) - ((1 : K) / (2 * 2)) * ((1 : K) / (2 * 2)) ≠ 0 := by
    intro h0
    have hmul := congrArg (fun a => a * ((2 : K) * (2 : K)) * ((2 : K) * (2 : K))) h0
    rw [f_zero_mul, f_zero_mul, f_right_distrib_sub, f_right_distrib_sub] at hmul
    have s : ∀ c : K, c / ((2 : K) * (2 : K)) * (c / ((2 : K) * (2 : K))) * ((2 : K) * (2 : K)) * ((2 : K) * (2 : K)) = c * c := fun c => by
      calc c / (2 * 2) * (c / (2 * 2)) * (2 * 2) * (2 * 2)
          = (c / (2 * 2) * (2 * 2)) * (c / (2 * 2) * (2 * 2)) := by ac_rfl
        _ = c * c := by rw [f_div_mul_cancel _ _ h4]
    rw [s 3, s 1, f_one_mul] at hmul
    have h8eq : (3 : K) * (3 : K) - 1 = (2 : K) * (2 : K) * (2 : K) := by
      have h18 : (1 : K) + (2 : K) * (2 : K) * (2 : K) = (3 : K) * (3 : K) := by
        rw [f_three_eq, f_two_eq]; repeat rw [f_left_distrib]; repeat rw [f_right_distrib]
        simp only [f_one_mul]; ac_rfl
      apply f_add_right_cancel (a := (1 : K))
      rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero, f_add_comm, h18]
    rw [h8eq] at hmul
    exact h8 hmul
  -- Case split on m ∈ {2, 3, 4, 5, 6, 7, 8}:
  have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- m = 2: evo3CircClean ω 0!
    refine ⟨evo3CircClean ω 0, evo3CircClean_isPerfect ω 0 hω,
            [(0, 0, 0), (1, 1, 1)], rfl, ?_, ?_⟩
    · refine ⟨fun y hy heq => ?_, fun _ hy => absurd hy (List.not_mem_nil), trivial⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [hy] at heq
      exact h01 (congrArg Prod.fst heq)
    · intro ⟨x0, x1, x2⟩
      rw [evo3CircClean_zero_unique_idemp ω hω]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  · -- m = 3: U_2 extended by x2^2 + (1/4)*x0^2 = x2!
    let A : EvoAlg3 K :=
      ⟨(3 : K) / (2 * 2), (1 : K) / (2 * 2), (1 : K) / (2 * 2),
       (1 : K) / (2 * 2), (3 : K) / (2 * 2), 0,
       0, 0, 1⟩
    refine ⟨A, ?_, [(0, 0, 0), (0, 0, 1), (1, 1, (1 : K) / 2)], rfl, ?_, ?_⟩
    · unfold EvoAlg3.IsPerfect EvoAlg3.det
      show (3 : K) / (2 * 2) * ((3 : K) / (2 * 2) * 1 - 0 * 0)
         - (1 : K) / (2 * 2) * ((1 : K) / (2 * 2) * 1 - 0 * 0)
         + (1 : K) / (2 * 2) * ((1 : K) / (2 * 2) * 0 - (3 : K) / (2 * 2) * 0) ≠ 0
      simp only [f_mul_one, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero]
      exact hdet_u2
    · refine ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun _ hy => absurd hy (List.not_mem_nil), trivial⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy] at heq; exact h01 (congrArg Prod.fst heq)
    · intro ⟨x0, x1, x2⟩
      unfold EvoAlg3.IsIdemp
      simp only [A, f_zero_mul, f_add_zero, f_one_mul]
      constructor
      · intro ⟨e0, e1, e2⟩
        cases (u2_solutions x0 x1).mp ⟨e0, e1⟩ with
        | inl h0 =>
          rcases h0 with ⟨rfl, rfl⟩
          rw [f_zero_mul, f_mul_zero, f_zero_add] at e2
          cases (sq_eq_self_iff x2).mp e2 with
          | inl hx2 => subst hx2; simp
          | inr hx2 => subst hx2; simp
        | inr h1 =>
          rcases h1 with ⟨rfl, rfl⟩
          rw [f_one_mul, f_mul_one] at e2
          have hq : x2 * x2 - x2 + (1 : K) / (2 * 2) = 0 := by
            rw [f_sub_eq, f_add_comm (x2 * x2) (-x2), f_add_assoc, f_add_comm (x2 * x2), e2, f_neg_add]
          have hx2 := (quad_double_root x2).mp hq
          subst hx2; simp
      · intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hu := (u2_solutions (0 : K) 0).mpr (Or.inl ⟨rfl, rfl⟩)
          exact ⟨hu.1, hu.2, by rw [f_zero_mul, f_mul_zero, f_zero_add]⟩
        · have hu := (u2_solutions (0 : K) 0).mpr (Or.inl ⟨rfl, rfl⟩)
          exact ⟨hu.1, hu.2, by rw [f_zero_mul, f_mul_zero, f_zero_add, f_one_mul]⟩
        · have hu := (u2_solutions (1 : K) 1).mpr (Or.inr ⟨rfl, rfl⟩)
          have hq := (quad_double_root ((1 : K) / 2)).mpr rfl
          refine ⟨hu.1, hu.2, ?_⟩
          rw [f_one_mul, f_mul_one]
          apply f_add_right_cancel (a := -((1 : K) / 2))
          rw [f_add_neg]; rw [f_sub_eq] at hq
          calc (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2)
              = (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2) + (1 : K) / (2 * 2) := by ac_rfl
            _ = 0 := hq
  · -- m = 4: U_2 ⊕ A_1!
    let A : EvoAlg3 K :=
      ⟨(3 : K) / (2 * 2), (1 : K) / (2 * 2), 0,
       (1 : K) / (2 * 2), (3 : K) / (2 * 2), 0,
       0, 0, 1⟩
    refine ⟨A, ?_, [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)], rfl, ?_, ?_⟩
    · unfold EvoAlg3.IsPerfect EvoAlg3.det
      show (3 : K) / (2 * 2) * ((3 : K) / (2 * 2) * 1 - 0 * 0)
         - (1 : K) / (2 * 2) * ((1 : K) / (2 * 2) * 1 - 0 * 0)
         + 0 * ((1 : K) / (2 * 2) * 0 - (3 : K) / (2 * 2) * 0) ≠ 0
      simp only [f_mul_one, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero]
      exact hdet_u2
    · refine ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun _ hy => absurd hy (List.not_mem_nil), trivial⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy] at heq; exact h01 (congrArg (fun p => p.2.2) heq)
    · intro ⟨x0, x1, x2⟩
      unfold EvoAlg3.IsIdemp
      simp only [A, f_zero_mul, f_add_zero, f_zero_add, f_one_mul]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · intro ⟨e0, e1, e2⟩
        have h12 := (u2_solutions x0 x1).mp ⟨e0, e1⟩
        have h3' := (sq_eq_self_iff x2).mp e2
        rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3' with rfl | rfl <;> simp
      · intro h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hu := (u2_solutions (0 : K) 0).mpr (Or.inl ⟨rfl, rfl⟩)
          exact ⟨hu.1, hu.2, f_zero_mul 0⟩
        · have hu := (u2_solutions (0 : K) 0).mpr (Or.inl ⟨rfl, rfl⟩)
          exact ⟨hu.1, hu.2, f_one_mul 1⟩
        · have hu := (u2_solutions (1 : K) 1).mpr (Or.inr ⟨rfl, rfl⟩)
          exact ⟨hu.1, hu.2, f_zero_mul 0⟩
        · have hu := (u2_solutions (1 : K) 1).mpr (Or.inr ⟨rfl, rfl⟩)
          exact ⟨hu.1, hu.2, f_one_mul 1⟩
  · -- m = 5: x0^2 = x0, (1/4)*x0^2 + x1^2 = x1, (1/4)*x0^2 + x2^2 = x2!
    let A : EvoAlg3 K :=
      ⟨1, (1 : K) / (2 * 2), (1 : K) / (2 * 2),
       0, 1, 0,
       0, 0, 1⟩
    refine ⟨A, ?_, [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, (1 : K) / 2, (1 : K) / 2)], rfl, ?_, ?_⟩
    · unfold EvoAlg3.IsPerfect EvoAlg3.det
      simp only [A, f_mul_one, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero]
      exact f_one_ne_zero
    · refine ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun _ hy => absurd hy (List.not_mem_nil), trivial⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy] at heq; exact h01 (congrArg Prod.fst heq)
    · intro ⟨x0, x1, x2⟩
      unfold EvoAlg3.IsIdemp
      simp only [A, f_zero_mul, f_add_zero, f_one_mul]
      constructor
      · intro ⟨e0, e1, e2⟩
        cases (sq_eq_self_iff x0).mp e0 with
        | inl hx0 =>
          subst hx0; rw [f_zero_mul, f_mul_zero, f_zero_add] at e1 e2
          cases (sq_eq_self_iff x1).mp e1 with
          | inl hx1 => subst hx1; cases (sq_eq_self_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
          | inr hx1 => subst hx1; cases (sq_eq_self_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
        | inr hx0 =>
          subst hx0; rw [f_one_mul, f_mul_one] at e1 e2
          have hx1 := (quad_double_root x1).mp (by
            rw [f_sub_eq, f_add_comm (x1 * x1) (-x1), f_add_assoc, f_add_comm (x1 * x1), e1, f_neg_add])
          have hx2 := (quad_double_root x2).mp (by
            rw [f_sub_eq, f_add_comm (x2 * x2) (-x2), f_add_assoc, f_add_comm (x2 * x2), e2, f_neg_add])
          subst hx1; subst hx2; simp
      · intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [f_mul_zero, f_zero_add]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · have hq := (quad_double_root ((1 : K) / 2)).mpr rfl
          have hhalf : (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) = (1 : K) / 2 := by
            apply f_add_right_cancel (a := -((1 : K) / 2))
            rw [f_add_neg]; rw [f_sub_eq] at hq
            calc (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2)
                = (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2) + (1 : K) / (2 * 2) := by ac_rfl
              _ = 0 := hq
          exact ⟨f_one_mul 1, by rw [f_one_mul, f_mul_one]; exact hhalf, by rw [f_one_mul, f_mul_one]; exact hhalf⟩
  · -- m = 6: x0^2 = x0, (1/4)*x0^2 + x1^2 = x1, x2^2 = x2!
    let A : EvoAlg3 K :=
      ⟨1, (1 : K) / (2 * 2), 0,
       0, 1, 0,
       0, 0, 1⟩
    refine ⟨A, ?_, [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, (1 : K) / 2, 0), (1, (1 : K) / 2, 1)], rfl, ?_, ?_⟩
    · unfold EvoAlg3.IsPerfect EvoAlg3.det
      simp only [A, f_mul_one, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero]
      exact f_one_ne_zero
    · refine ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun _ hy => absurd hy (List.not_mem_nil), trivial⟩⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy] at heq; exact h01 (congrArg (fun p => p.2.2) heq)
    · intro ⟨x0, x1, x2⟩
      unfold EvoAlg3.IsIdemp
      simp only [A, f_zero_mul, f_add_zero, f_zero_add, f_one_mul]
      constructor
      · intro ⟨e0, e1, e2⟩
        cases (sq_eq_self_iff x0).mp e0 with
        | inl hx0 =>
          subst hx0; rw [f_zero_mul, f_mul_zero, f_zero_add] at e1
          cases (sq_eq_self_iff x1).mp e1 with
          | inl hx1 => subst hx1; cases (sq_eq_self_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
          | inr hx1 => subst hx1; cases (sq_eq_self_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
        | inr hx0 =>
          subst hx0; rw [f_one_mul, f_mul_one] at e1
          have hx1 := (quad_double_root x1).mp (by
            rw [f_sub_eq, f_add_comm (x1 * x1) (-x1), f_add_assoc, f_add_comm (x1 * x1), e1, f_neg_add])
          subst hx1
          cases (sq_eq_self_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
      · intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        have hhalf : (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) = (1 : K) / 2 := by
          have hq := (quad_double_root ((1 : K) / 2)).mpr rfl
          apply f_add_right_cancel (a := -((1 : K) / 2))
          rw [f_add_neg]; rw [f_sub_eq] at hq
          calc (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2)
              = (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2) + (1 : K) / (2 * 2) := by ac_rfl
            _ = 0 := hq
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [f_mul_zero, f_zero_add]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · exact ⟨f_one_mul 1, by rw [f_one_mul, f_mul_one]; exact hhalf, f_zero_mul 0⟩
        · exact ⟨f_one_mul 1, by rw [f_one_mul, f_mul_one]; exact hhalf, f_one_mul 1⟩
  · -- m = 7: x0^2 = x0, x1^2 = x1, (1/8)*x0^2 + (1/8)*x1^2 + x2^2 = x2!
    -- At (0,0): x2 ∈ {0, 1} (2 roots)
    -- At (0,1) and (1,0): x2^2 - x2 + 1/8 = 0 has discriminant 1 - 1/2 = 1/2 ≠ 0, so 2 distinct roots r1, r2!
    -- At (1,1): x2^2 - x2 + 1/4 = 0 has unique root 1/2!
    obtain ⟨s, hs⟩ := hsqrt ((1 : K) / (2 : K))
    have hs_ne : s ≠ 0 := fun h => by rw [h, f_zero_mul] at hs; exact hhalf_ne0 hs.symm
    let r1 : K := (1 + s) / (2 : K)
    let r2 : K := (1 - s) / (2 : K)
    have hr_ne : r1 ≠ r2 := fun h => by
      have hm := congrArg (fun a => a * (2 : K)) h
      simp only [r1, r2] at hm
      rw [f_div_mul_cancel _ _ h2, f_div_mul_cancel _ _ h2, f_sub_eq] at hm
      have hsn : s = -s := f_add_left_cancel hm
      have h2s : (2 : K) * s = 0 := by rw [f_two_mul]; calc s + s = s + -s := by rw [← hsn]
        _ = 0 := f_add_neg s
      cases f_mul_eq_zero h2s with | inl h' => exact h2 h' | inr h' => exact hs_ne h'
    have hq8_iff : ∀ x : K, (1 : K) / ((2 : K) * (2 : K) * (2 : K)) + x * x = x ↔ x = r1 ∨ x = r2 := by
      intro x
      have hfac : x * x - x + (1 : K) / ((2 : K) * (2 : K) * (2 : K)) = (x - r1) * (x - r2) := by
        have hsum_r : r1 + r2 = 1 := by
          apply f_mul_right_cancel h2
          simp only [r1, r2]; rw [f_right_distrib, f_div_mul_cancel _ _ h2, f_div_mul_cancel _ _ h2, f_one_mul, f_sub_eq, f_two_eq]
          calc 1 + s + (1 + -s) = (1 + 1) + (s + -s) := by ac_rfl
            _ = 1 + 1 := by rw [f_add_neg, f_add_zero]
        have hprod_r : r1 * r2 = (1 : K) / ((2 : K) * (2 : K) * (2 : K)) := by
          apply f_mul_right_cancel h8
          rw [f_div_mul_cancel 1 _ h8]
          calc r1 * r2 * ((2 : K) * (2 : K) * (2 : K))
              = (r1 * (2 : K)) * (r2 * (2 : K)) * (2 : K) := by ac_rfl
            _ = (1 + s) * (1 - s) * (2 : K) := by simp only [r1, r2]; rw [f_div_mul_cancel _ _ h2, f_div_mul_cancel _ _ h2]
            _ = (1 - s * s) * (2 : K) := by
                congr 1; rw [f_sub_eq 1 s, f_left_distrib, f_right_distrib, f_right_distrib,
                             f_one_mul, f_mul_one, f_mul_neg, f_one_mul, f_mul_neg, f_sub_eq]
                calc 1 + s + (-s + -(s * s)) = 1 + -(s * s) + (s + -s) := by ac_rfl
                  _ = 1 + -(s * s) := by rw [f_add_neg, f_add_zero]
            _ = (1 - (1 : K) / (2 : K)) * (2 : K) := by rw [hs]
            _ = 1 := by
                rw [f_right_distrib_sub, f_one_mul, f_div_mul_cancel 1 2 h2, f_two_eq, f_sub_eq,
                    f_add_assoc, f_add_neg, f_add_zero]
        rw [f_sub_eq x r1, f_sub_eq x r2, f_left_distrib, f_right_distrib, f_right_distrib,
            f_mul_neg, f_neg_mul, f_neg_mul_neg, hprod_r, f_sub_eq (x * x)]
        have hmid : -(x * r2) + -(r1 * x) = -x := by
          rw [f_mul_comm r1 x, ← f_neg_add_rev, ← f_left_distrib, f_add_comm r2 r1, hsum_r, f_mul_one]
        calc x * x + -x + (1 : K) / (2 * 2 * 2)
            = x * x + (-(x * r2) + -(r1 * x)) + (1 : K) / (2 * 2 * 2) := by rw [hmid]
          _ = x * x + -(r1 * x) + (-(x * r2) + (1 : K) / (2 * 2 * 2)) := by ac_rfl
      constructor
      · intro h
        have h0 : (x - r1) * (x - r2) = 0 := by
          rw [← hfac, f_sub_eq, f_add_comm (x * x) (-x), f_add_assoc, f_add_comm (x * x), h, f_neg_add]
        cases f_mul_eq_zero h0 with
        | inl h1 => exact Or.inl (f_sub_eq_zero.mp h1)
        | inr h2' => exact Or.inr (f_sub_eq_zero.mp h2')
      · intro h
        have h0 : x * x - x + (1 : K) / ((2 : K) * (2 : K) * (2 : K)) = 0 := by
          rw [hfac]; cases h with | inl h1 => rw [h1, f_sub_self, f_zero_mul] | inr h2' => rw [h2', f_sub_self, f_mul_zero]
        apply f_add_right_cancel (a := -x)
        rw [f_add_neg]; rw [f_sub_eq] at h0
        calc (1 : K) / (2 * 2 * 2) + x * x + -x = x * x + -x + (1 : K) / (2 * 2 * 2) := by ac_rfl
          _ = 0 := h0
    have h18_18 : (1 : K) / ((2 : K) * (2 : K) * (2 : K)) + (1 : K) / ((2 : K) * (2 : K) * (2 : K))
        = (1 : K) / ((2 : K) * (2 : K)) := by
      apply f_mul_right_cancel h8
      rw [f_right_distrib, f_div_mul_cancel 1 _ h8]
      calc (1 : K) + 1 = (2 : K) := f_two_eq.symm
        _ = (1 : K) / ((2 : K) * (2 : K)) * ((2 : K) * (2 : K)) * (2 : K) := by rw [f_div_mul_cancel 1 _ h4, f_one_mul]
        _ = (1 : K) / ((2 : K) * (2 : K)) * ((2 : K) * (2 : K) * (2 : K)) := by ac_rfl
    let A : EvoAlg3 K :=
      ⟨1, 0, (1 : K) / (2 * 2 * 2),
       0, 1, (1 : K) / (2 * 2 * 2),
       0, 0, 1⟩
    refine ⟨A, ?_, [(0, 0, 0), (0, 0, 1), (0, 1, r1), (0, 1, r2), (1, 0, r1), (1, 0, r2), (1, 1, (1 : K) / 2)], rfl, ?_, ?_⟩
    · unfold EvoAlg3.IsPerfect EvoAlg3.det
      simp only [A, f_mul_one, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero]
      exact f_one_ne_zero
    · refine ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun _ hy => absurd hy (List.not_mem_nil), trivial⟩⟩⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hr_ne (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hr_ne (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy] at heq; exact h01 (congrArg (fun p => p.2.1) heq)
    · intro ⟨x0, x1, x2⟩
      unfold EvoAlg3.IsIdemp
      simp only [A, f_zero_mul, f_add_zero, f_zero_add, f_one_mul]
      constructor
      · intro ⟨e0, e1, e2⟩
        cases (sq_eq_self_iff x0).mp e0 with
        | inl hx0 =>
          subst hx0; rw [f_zero_mul, f_mul_zero, f_zero_add] at e2
          cases (sq_eq_self_iff x1).mp e1 with
          | inl hx1 =>
            subst hx1; rw [f_zero_mul, f_mul_zero, f_zero_add] at e2
            cases (sq_eq_self_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
          | inr hx1 =>
            subst hx1; rw [f_one_mul, f_mul_one] at e2
            cases (hq8_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
        | inr hx0 =>
          subst hx0; rw [f_one_mul, f_mul_one] at e2
          cases (sq_eq_self_iff x1).mp e1 with
          | inl hx1 =>
            subst hx1; rw [f_zero_mul, f_mul_zero, f_add_zero] at e2
            cases (hq8_iff x2).mp e2 with | inl h => subst h; simp | inr h => subst h; simp
          | inr hx1 =>
            subst hx1; rw [f_one_mul, f_mul_one, h18_18] at e2
            have hx2 := (quad_double_root x2).mp (by
              rw [f_sub_eq, f_add_comm (x2 * x2) (-x2), f_add_assoc, f_add_comm (x2 * x2), e2, f_neg_add])
            subst hx2; simp
      · intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        have hhalf : (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) = (1 : K) / 2 := by
          have hq := (quad_double_root ((1 : K) / 2)).mpr rfl
          apply f_add_right_cancel (a := -((1 : K) / 2))
          rw [f_add_neg]; rw [f_sub_eq] at hq
          calc (1 : K) / (2 * 2) + (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2)
              = (1 : K) / 2 * ((1 : K) / 2) + -((1 : K) / 2) + (1 : K) / (2 * 2) := by ac_rfl
            _ = 0 := hq
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [f_mul_zero, f_zero_add]
        · simp [f_mul_zero, f_zero_add, f_one_mul]
        · exact ⟨f_zero_mul 0, f_one_mul 1, by rw [f_zero_mul, f_mul_zero, f_zero_add, f_one_mul, f_mul_one]; exact (hq8_iff r1).mpr (Or.inl rfl)⟩
        · exact ⟨f_zero_mul 0, f_one_mul 1, by rw [f_zero_mul, f_mul_zero, f_zero_add, f_one_mul, f_mul_one]; exact (hq8_iff r2).mpr (Or.inr rfl)⟩
        · exact ⟨f_one_mul 1, f_zero_mul 0, by rw [f_zero_mul, f_mul_zero, f_add_zero, f_one_mul, f_mul_one]; exact (hq8_iff r1).mpr (Or.inl rfl)⟩
        · exact ⟨f_one_mul 1, f_zero_mul 0, by rw [f_zero_mul, f_mul_zero, f_add_zero, f_one_mul, f_mul_one]; exact (hq8_iff r2).mpr (Or.inr rfl)⟩
        · exact ⟨f_one_mul 1, f_one_mul 1, by rw [f_one_mul, f_mul_one, h18_18]; exact hhalf⟩
  · -- m = 8: A_1 ⊕ A_1 ⊕ A_1 (identity matrix I_3)!
    let A : EvoAlg3 K := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
    refine ⟨A, ?_, [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)], rfl, ?_, ?_⟩
    · unfold EvoAlg3.IsPerfect EvoAlg3.det
      simp only [A, f_mul_one, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero]
      exact f_one_ne_zero
    · refine ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun y hy heq => ?_, ⟨fun _ hy => absurd hy (List.not_mem_nil), trivial⟩⟩⟩⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
        · exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> exact h01 (congrArg Prod.fst heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact h01 (congrArg (fun p => p.2.2) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
        · exact h01 (congrArg (fun p => p.2.1) heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact h01 (congrArg (fun p => p.2.1) heq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy] at heq; exact h01 (congrArg (fun p => p.2.2) heq)
    · intro ⟨x0, x1, x2⟩
      unfold EvoAlg3.IsIdemp
      simp only [A, f_zero_mul, f_add_zero, f_zero_add, f_one_mul]
      rw [sq_eq_self_iff, sq_eq_self_iff, sq_eq_self_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · intro ⟨h0, h1, h2'⟩
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl <;> simp
      · intro h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

end Conjecture6Dim3

/-! ## Section 7: First-Principles Construction of `R`, `Complex`, and `K7 := Puiseux6 Complex` -/

section RealAndComplex
open Classical

private theorem f_mul_inv_cancel {K : Type u} [Field K] (a : K) (ha : a ≠ 0) :
    a * Field.inv a = 1 := Field.mul_inv_cancel a ha

/-! ### 7.1 Additional Order and Absolute-Value Lemmas on `Q` -/

theorem Q_neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q_add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← f_add_assoc, f_add_neg, f_zero_add]
  have hr : b + (-a + -b) = -a := by
    calc b + (-a + -b) = (b + -b) + -a := by ac_rfl
      _ = -a := by rw [f_add_neg, f_zero_add]
  rw [hl, hr] at h1
  exact h1

theorem Q_neg_lt_neg {a b : Q} (h : a < b) : -b < -a :=
  ⟨Q_neg_le_neg h.1, fun heq => h.2 (by
    have := congrArg (fun x => -x) heq
    rw [f_neg_neg, f_neg_neg] at this; exact this.symm)⟩

theorem Q_sub_nonneg_iff {a b : Q} : (0 : Q) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := Q_add_le_add_right h a
    rw [f_zero_add, f_sub_eq, f_add_assoc, f_neg_add, f_add_zero] at h1
    exact h1
  · intro h
    have h1 := Q_add_le_add_right h (-a)
    rw [f_add_neg, ← f_sub_eq] at h1
    exact h1

theorem Q_sub_pos_iff {a b : Q} : (0 : Q) < b - a ↔ a < b := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨Q_sub_nonneg_iff.mp h1, fun heq => h2 ?_⟩
    rw [heq, f_sub_self]
  · intro ⟨h1, h2⟩
    refine ⟨Q_sub_nonneg_iff.mpr h1, fun heq => h2 (f_sub_eq_zero.mp heq.symm).symm⟩

theorem Q_mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  change Q.leRaw ⟨0, 1, Nat.zero_lt_one⟩ (Q.mulRaw x y)
  change Q.leRaw ⟨0, 1, Nat.zero_lt_one⟩ x at hx
  change Q.leRaw ⟨0, 1, Nat.zero_lt_one⟩ y at hy
  unfold Q.leRaw Q.mulRaw at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  exact Int.mul_nonneg hx hy

theorem Q_mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b :=
  ⟨Q_mul_nonneg ha.1 hb.1, (f_mul_ne_zero ha.2.symm hb.2.symm).symm⟩

theorem Q_mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  rw [← Q_sub_nonneg_iff, ← f_left_distrib_sub]
  exact Q_mul_nonneg hc (Q_sub_nonneg_iff.mpr h)

theorem Q_mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]
  exact Q_mul_le_mul_of_nonneg_left h hc

theorem Q_mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : c * a < c * b :=
  ⟨Q_mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 (f_mul_left_cancel hc.2.symm heq)⟩

theorem Q_mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : a * c < b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]
  exact Q_mul_lt_mul_of_pos_left h hc

theorem Q_inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < Field.inv a := by
  apply Q_lt_of_not_le
  intro hle
  have hneg : (0 : Q) ≤ -(Field.inv a) := by
    have := Q_neg_le_neg hle; rw [f_neg_zero] at this; exact this
  have hm : (0 : Q) ≤ a * (-(Field.inv a)) := Q_mul_nonneg ha.1 hneg
  rw [f_mul_neg, f_mul_inv_cancel a ha.2.symm] at hm
  have h10 : (1 : Q) ≤ (0 : Q) := by
    have := Q_neg_le_neg hm; rw [f_neg_neg, f_neg_zero] at this; exact this
  exact Q_not_le_of_lt Q_zero_lt_one h10

theorem Q_div_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a / b :=
  Q_mul_pos ha (Q_inv_pos hb)

theorem Q_zero_lt_two : (0 : Q) < (2 : Q) := by
  rw [f_two_eq]
  exact Q_add_lt_add_of_le_of_lt (Q_le_trans (Q_le_refl 0) Q_zero_lt_one.1) Q_zero_lt_one

theorem Q_half_pos {ε : Q} (hε : (0 : Q) < ε) : (0 : Q) < ε / (2 : Q) :=
  Q_div_pos hε Q_zero_lt_two

theorem Q_half_add_half (a : Q) : a / (2 : Q) + a / (2 : Q) = a := by
  have h2 : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
  rw [← f_two_mul, f_mul_comm, f_div_mul_cancel a 2 h2]

theorem Q_ofNat_nonneg (n : Nat) : (0 : Q) ≤ Q.ofInt (n : Int) := by
  show Q.leRaw ⟨0, 1, Nat.zero_lt_one⟩ ⟨(n : Int), 1, Nat.zero_lt_one⟩
  unfold Q.leRaw; simp only; omega

theorem Q_ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < Q.ofInt (n : Int) := by
  refine ⟨Q_ofNat_nonneg n, fun h => ?_⟩
  have hq : (0 : Int) * (1 : Int) = (n : Int) * (1 : Int) := Quotient.exact h
  omega

theorem Q_arch (x : Q) : ∃ n : Nat, x < Q.ofInt (n : Int) := by
  refine Quotient.inductionOn x fun r => ?_
  refine ⟨r.num.natAbs + 1, ?_, ?_⟩
  · show Q.leRaw r ⟨((r.num.natAbs + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
    unfold Q.leRaw; simp only [Int.natCast_add, Int.ofNat_one, Int.mul_one]
    have hd : (1 : Int) ≤ r.den := by have := r.den_pos; omega
    have h1 : r.num ≤ (r.num.natAbs : Int) := by omega
    have h2 : (r.num.natAbs : Int) + 1 ≤ ((r.num.natAbs : Int) + 1) * (r.den : Int) := by
      have := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ (r.num.natAbs : Int) + 1)
      rw [Int.mul_one] at this; exact this
    omega
  · intro heq
    have hq : r.num * (1 : Int) = ((r.num.natAbs + 1 : Nat) : Int) * (r.den : Int) := Quotient.exact heq
    simp only [Int.natCast_add, Int.ofNat_one, Int.mul_one] at hq
    have hd : (1 : Int) ≤ r.den := by have := r.den_pos; omega
    have h1 : r.num ≤ (r.num.natAbs : Int) := by omega
    have h2 : (r.num.natAbs : Int) + 1 ≤ ((r.num.natAbs : Int) + 1) * (r.den : Int) := by
      have := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ (r.num.natAbs : Int) + 1)
      rw [Int.mul_one] at this; exact this
    omega

noncomputable def Q.abs (a : Q) : Q := if (0 : Q) ≤ a then a else -a

theorem Q_abs_nonneg (a : Q) : (0 : Q) ≤ Q.abs a := by
  unfold Q.abs
  split
  · assumption
  · rename_i h
    have hlt := Q_lt_of_not_le h
    have := Q_neg_le_neg hlt.1
    rw [f_neg_zero] at this
    exact this

theorem Q_abs_zero : Q.abs (0 : Q) = (0 : Q) := by
  have h0 : (0 : Q) ≤ (0 : Q) := Q_le_refl 0
  simp only [Q.abs, h0, ↓reduceIte]

theorem Q_abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  unfold Q.abs
  by_cases h : (0 : Q) ≤ a
  · by_cases h0 : a = 0
    · subst h0; simp only [f_neg_zero]
    · have hlt : (0 : Q) < a := ⟨h, fun heq => h0 heq.symm⟩
      have hn : ¬ ((0 : Q) ≤ -a) := fun hle => by
        have := Q_neg_le_neg hle; rw [f_neg_zero, f_neg_neg] at this
        exact Q_not_le_of_lt hlt this
      simp only [hn, h, ↓reduceIte, f_neg_neg]
  · have hlt : a < (0 : Q) := Q_lt_of_not_le h
    have hn : (0 : Q) ≤ -a := by
      have := Q_neg_le_neg hlt.1; rw [f_neg_zero] at this; exact this
    simp only [hn, h, ↓reduceIte]

theorem Q_le_abs (a : Q) : a ≤ Q.abs a := by
  unfold Q.abs
  split
  · exact Q_le_refl a
  · rename_i h
    have hlt : a < 0 := Q_lt_of_not_le h
    have hna : (0 : Q) ≤ -a := by have := Q_neg_le_neg hlt.1; rw [f_neg_zero] at this; exact this
    exact Q_le_trans hlt.1 hna

theorem Q_neg_le_abs (a : Q) : -a ≤ Q.abs a := by
  rw [← Q_abs_neg a]; exact Q_le_abs (-a)

theorem Q_abs_le_iff {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q_le_trans (Q_le_abs a) h⟩
    have := Q_neg_le_neg (Q_le_trans (Q_neg_le_abs a) h)
    rw [f_neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    unfold Q.abs; split
    · exact h2
    · have := Q_neg_le_neg h1; rw [f_neg_neg] at this; exact this

theorem Q_abs_lt_iff {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := Q_le_trans (Q_neg_le_abs a) h.1
      have hne : -a ≠ b := fun heq => h.2 (Q_le_antisymm h.1 (heq ▸ Q_neg_le_abs a))
      have h2 := Q_neg_lt_neg ⟨h1, hne⟩
      rw [f_neg_neg] at h2; exact h2
    · exact ⟨Q_le_trans (Q_le_abs a) h.1, fun heq => h.2 (Q_le_antisymm h.1 (heq ▸ Q_le_abs a))⟩
  · intro ⟨h1, h2⟩
    unfold Q.abs; split
    · exact h2
    · have := Q_neg_lt_neg h1; rw [f_neg_neg] at this; exact this

theorem Q_abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q_abs_le_iff]
  refine ⟨?_, Q_add_le_add (Q_le_abs a) (Q_le_abs b)⟩
  rw [f_neg_add_rev]
  have ha : -Q.abs a ≤ a := by have := Q_neg_le_neg (Q_neg_le_abs a); rw [f_neg_neg] at this; exact this
  have hb : -Q.abs b ≤ b := by have := Q_neg_le_neg (Q_neg_le_abs b); rw [f_neg_neg] at this; exact this
  exact Q_add_le_add ha hb

theorem Q_abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q_abs_neg (a - b)]
  congr 1
  rw [f_sub_eq, f_sub_eq, f_neg_add_rev, f_neg_neg, f_add_comm]

theorem Q_abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  unfold Q.abs
  by_cases ha : (0 : Q) ≤ a <;> by_cases hb : (0 : Q) ≤ b
  · have hab := Q_mul_nonneg ha hb
    simp only [ha, hb, hab, ↓reduceIte]
  · have hnb : (0 : Q) ≤ -b := by have := Q_neg_le_neg (Q_lt_of_not_le hb).1; rw [f_neg_zero] at this; exact this
    have hprod : (0 : Q) ≤ -(a * b) := by rw [← f_mul_neg]; exact Q_mul_nonneg ha hnb
    by_cases hp : (0 : Q) ≤ a * b
    · have h0 : a * b = 0 := Q_le_antisymm (by have := Q_neg_le_neg hprod; rw [f_neg_neg, f_neg_zero] at this; exact this) hp
      have h0' : a * (-b) = 0 := by rw [f_mul_neg, h0, f_neg_zero]
      simp only [ha, hb, ↓reduceIte, h0, h0', Q_le_refl 0]
    · simp only [ha, hb, hp, ↓reduceIte, f_mul_neg]
  · have hna : (0 : Q) ≤ -a := by have := Q_neg_le_neg (Q_lt_of_not_le ha).1; rw [f_neg_zero] at this; exact this
    have hprod : (0 : Q) ≤ -(a * b) := by rw [← f_neg_mul]; exact Q_mul_nonneg hna hb
    by_cases hp : (0 : Q) ≤ a * b
    · have h0 : a * b = 0 := Q_le_antisymm (by have := Q_neg_le_neg hprod; rw [f_neg_neg, f_neg_zero] at this; exact this) hp
      have h0' : (-a) * b = 0 := by rw [f_neg_mul, h0, f_neg_zero]
      simp only [ha, hb, ↓reduceIte, h0, h0', Q_le_refl 0]
    · simp only [ha, hb, hp, ↓reduceIte, f_neg_mul]
  · have hna : (0 : Q) ≤ -a := by have := Q_neg_le_neg (Q_lt_of_not_le ha).1; rw [f_neg_zero] at this; exact this
    have hnb : (0 : Q) ≤ -b := by have := Q_neg_le_neg (Q_lt_of_not_le hb).1; rw [f_neg_zero] at this; exact this
    have hp : (0 : Q) ≤ a * b := by rw [← f_neg_mul_neg]; exact Q_mul_nonneg hna hnb
    simp only [ha, hb, hp, ↓reduceIte, f_neg_mul_neg]

theorem Q_abs_eq_zero {a : Q} : Q.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle : Q.abs a ≤ 0 := h ▸ Q_le_refl 0
    have ⟨h1, h2⟩ := Q_abs_le_iff.mp hle
    rw [f_neg_zero] at h1
    exact Q_le_antisymm h2 h1
  · intro h; rw [h, Q_abs_zero]

/-! ### 7.2 Cauchy Real Numbers `R` -/

def IsCauchy (s : Nat → Q) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (s m - s n) < ε

structure RCauchy where
  seq : Nat → Q
  cauchy : IsCauchy seq

def REquiv (s t : RCauchy) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (s.seq n - t.seq n) < ε

theorem REquiv_refl (s : RCauchy) : REquiv s s := fun ε hε =>
  ⟨0, fun n _ => by rw [f_sub_self, Q_abs_zero]; exact hε⟩

theorem REquiv_symm {s t : RCauchy} (h : REquiv s t) : REquiv t s := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q_abs_sub_comm]; exact hN n hn⟩

theorem REquiv_trans {s t u : RCauchy} (h1 : REquiv s t) (h2 : REquiv t u) : REquiv s u :=
  fun ε hε => by
    obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q_half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q_half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have e1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have e2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have htri : Q.abs (s.seq n - u.seq n) ≤ Q.abs (s.seq n - t.seq n) + Q.abs (t.seq n - u.seq n) := by
      have hsplit : s.seq n - u.seq n = (s.seq n - t.seq n) + (t.seq n - u.seq n) := by
        repeat rw [f_sub_eq]
        calc s.seq n + -u.seq n = s.seq n + (-t.seq n + t.seq n) + -u.seq n := by rw [f_neg_add, f_add_zero]
          _ = s.seq n + -t.seq n + (t.seq n + -u.seq n) := by ac_rfl
      rw [hsplit]; exact Q_abs_add_le _ _
    have hlt : Q.abs (s.seq n - t.seq n) + Q.abs (t.seq n - u.seq n) < ε := by
      rw [← Q_half_add_half ε]
      exact Q_add_lt_add_of_le_of_lt e1.1 e2
    exact ⟨Q_le_trans htri hlt.1, fun heq => Q_not_le_of_lt hlt (heq ▸ htri)⟩

instance RSetoid : Setoid RCauchy where
  r := REquiv
  iseqv := ⟨REquiv_refl, REquiv_symm, REquiv_trans⟩

def R : Type := Quotient RSetoid
def R.mk (x : RCauchy) : R := Quotient.mk RSetoid x

def RCauchy.const (q : Q) : RCauchy where
  seq _ := q
  cauchy ε hε := ⟨0, fun _ _ _ _ => by rw [f_sub_self, Q_abs_zero]; exact hε⟩

def R.ofQ (q : Q) : R := Quotient.mk RSetoid (RCauchy.const q)

/-- Every Cauchy sequence is bounded in absolute value by some positive rational. -/
theorem RCauchy.bounded (s : RCauchy) : ∃ B : Q, (0 : Q) < B ∧ ∀ n : Nat, Q.abs (s.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := s.cauchy 1 Q_zero_lt_one
  -- Compute a bound on the prefix {0, ..., N}:
  have hpref : ∀ k : Nat, ∃ M : Q, (0 : Q) ≤ M ∧ ∀ i : Nat, i ≤ k → Q.abs (s.seq i) ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨Q.abs (s.seq 0), Q_abs_nonneg _, fun i hi => by have h0 : i = 0 := Nat.le_zero.mp hi; rw [h0]; exact Q_le_refl _⟩
    | succ k ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      refine ⟨M + Q.abs (s.seq (k + 1)), Q_add_le_add hM0 (Q_abs_nonneg _), fun i hi => ?_⟩
      by_cases hk : i ≤ k
      · have h1 := hM i hk
        have h2 : M + 0 ≤ M + Q.abs (s.seq (k + 1)) := by
          rw [f_add_comm M 0, f_add_comm M]; exact Q_add_le_add_right (Q_abs_nonneg _) M
        rw [f_add_zero] at h2
        exact Q_le_trans h1 h2
      · have : i = k + 1 := by omega
        subst this
        have h2 : 0 + Q.abs (s.seq (k + 1)) ≤ M + Q.abs (s.seq (k + 1)) :=
          Q_add_le_add_right hM0 _
        rw [f_zero_add] at h2; exact h2
  obtain ⟨M, hM0, hM⟩ := hpref N
  refine ⟨M + 1, Q_add_lt_add_of_le_of_lt hM0 Q_zero_lt_one, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q_le_trans (hM n hn) (by
      have := Q_add_le_add_right Q_zero_lt_one.1 M
      rw [f_zero_add, f_add_comm] at this; exact this)
  · have hge : N ≤ n := by omega
    have hd := hN n N hge (Nat.le_refl N)
    have hsplit : s.seq n = (s.seq n - s.seq N) + s.seq N := by
      rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
    rw [hsplit]
    have h1 := Q_abs_add_le (s.seq n - s.seq N) (s.seq N)
    have h2 := Q_add_le_add hd.1 (hM N (Nat.le_refl N))
    rw [f_add_comm (1 : Q) M] at h2
    exact Q_le_trans h1 h2

def RCauchy.add (s t : RCauchy) : RCauchy where
  seq n := s.seq n + t.seq n
  cauchy ε hε := by
    obtain ⟨N1, hN1⟩ := s.cauchy (ε / 2) (Q_half_pos hε)
    obtain ⟨N2, hN2⟩ := t.cauchy (ε / 2) (Q_half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have e1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have e2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsplit : (s.seq m + t.seq m) - (s.seq n + t.seq n) = (s.seq m - s.seq n) + (t.seq m - t.seq n) := by
      repeat rw [f_sub_eq]
      rw [f_neg_add_rev]; ac_rfl
    rw [hsplit]
    have htri := Q_abs_add_le (s.seq m - s.seq n) (t.seq m - t.seq n)
    have hlt : Q.abs (s.seq m - s.seq n) + Q.abs (t.seq m - t.seq n) < ε := by
      rw [← Q_half_add_half ε]; exact Q_add_lt_add_of_le_of_lt e1.1 e2
    exact ⟨Q_le_trans htri hlt.1, fun heq => Q_not_le_of_lt hlt (heq ▸ htri)⟩

def RCauchy.neg (s : RCauchy) : RCauchy where
  seq n := -s.seq n
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := s.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hsplit : -s.seq m - -s.seq n = -(s.seq m - s.seq n) := by
      repeat rw [f_sub_eq]
      rw [f_neg_add_rev, f_neg_neg, f_add_comm]
    rw [hsplit, Q_abs_neg]
    exact hN m n hm hn

def RCauchy.mul (s t : RCauchy) : RCauchy where
  seq n := s.seq n * t.seq n
  cauchy ε hε := by
    obtain ⟨Bs, hBs0, hBs⟩ := s.bounded
    obtain ⟨Bt, hBt0, hBt⟩ := t.bounded
    obtain ⟨N1, hN1⟩ := s.cauchy (ε / ((2 : Q) * Bt)) (Q_div_pos hε (Q_mul_pos Q_zero_lt_two hBt0))
    obtain ⟨N2, hN2⟩ := t.cauchy (ε / ((2 : Q) * Bs)) (Q_div_pos hε (Q_mul_pos Q_zero_lt_two hBs0))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have e1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have e2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsplit : s.seq m * t.seq m - s.seq n * t.seq n
        = (s.seq m - s.seq n) * t.seq m + s.seq n * (t.seq m - t.seq n) := by
      rw [f_right_distrib_sub, f_left_distrib_sub]
      repeat rw [f_sub_eq]
      calc s.seq m * t.seq m + -(s.seq n * t.seq n)
          = s.seq m * t.seq m + (-(s.seq n * t.seq m) + s.seq n * t.seq m) + -(s.seq n * t.seq n) := by
            rw [f_neg_add, f_add_zero]
        _ = s.seq m * t.seq m + -(s.seq n * t.seq m) + (s.seq n * t.seq m + -(s.seq n * t.seq n)) := by ac_rfl
    rw [hsplit]
    have htri := Q_abs_add_le ((s.seq m - s.seq n) * t.seq m) (s.seq n * (t.seq m - t.seq n))
    rw [Q_abs_mul, Q_abs_mul] at htri
    have hb1 : Q.abs (s.seq m - s.seq n) * Q.abs (t.seq m) < ε / 2 := by
      have h1 : Q.abs (s.seq m - s.seq n) * Q.abs (t.seq m) ≤ Q.abs (s.seq m - s.seq n) * Bt :=
        Q_mul_le_mul_of_nonneg_left (hBt m) (Q_abs_nonneg _)
      have h2 : Q.abs (s.seq m - s.seq n) * Bt < ε / ((2 : Q) * Bt) * Bt :=
        Q_mul_lt_mul_of_pos_right e1 hBt0
      have h3 : ε / ((2 : Q) * Bt) * Bt = ε / 2 := by
        have h2ne : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
        have hBne : Bt ≠ 0 := hBt0.2.symm
        apply f_mul_right_cancel h2ne
        rw [f_div_mul_cancel _ _ h2ne]
        calc ε / ((2 : Q) * Bt) * Bt * (2 : Q) = ε / ((2 : Q) * Bt) * ((2 : Q) * Bt) := by ac_rfl
          _ = ε := f_div_mul_cancel _ _ (f_mul_ne_zero h2ne hBne)
      rw [h3] at h2
      exact ⟨Q_le_trans h1 h2.1, fun heq => Q_not_le_of_lt h2 (heq ▸ h1)⟩
    have hb2 : Q.abs (s.seq n) * Q.abs (t.seq m - t.seq n) < ε / 2 := by
      have h1 : Q.abs (s.seq n) * Q.abs (t.seq m - t.seq n) ≤ Bs * Q.abs (t.seq m - t.seq n) :=
        Q_mul_le_mul_of_nonneg_right (hBs n) (Q_abs_nonneg _)
      have h2 : Bs * Q.abs (t.seq m - t.seq n) < Bs * (ε / ((2 : Q) * Bs)) :=
        Q_mul_lt_mul_of_pos_left e2 hBs0
      have h3 : Bs * (ε / ((2 : Q) * Bs)) = ε / 2 := by
        have h2ne : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
        have hBne : Bs ≠ 0 := hBs0.2.symm
        apply f_mul_right_cancel h2ne
        rw [f_div_mul_cancel _ _ h2ne]
        calc Bs * (ε / ((2 : Q) * Bs)) * (2 : Q) = ε / ((2 : Q) * Bs) * ((2 : Q) * Bs) := by ac_rfl
          _ = ε := f_div_mul_cancel _ _ (f_mul_ne_zero h2ne hBne)
      rw [h3] at h2
      exact ⟨Q_le_trans h1 h2.1, fun heq => Q_not_le_of_lt h2 (heq ▸ h1)⟩
    have hlt : Q.abs (s.seq m - s.seq n) * Q.abs (t.seq m) + Q.abs (s.seq n) * Q.abs (t.seq m - t.seq n) < ε := by
      rw [← Q_half_add_half ε]; exact Q_add_lt_add_of_le_of_lt hb1.1 hb2
    exact ⟨Q_le_trans htri hlt.1, fun heq => Q_not_le_of_lt hlt (heq ▸ htri)⟩

/-- A Cauchy sequence not equivalent to `0` is eventually bounded away from `0`. -/
theorem RCauchy.bounded_away_from_zero {s : RCauchy} (hne : ¬ REquiv s (RCauchy.const 0)) :
    ∃ δ : Q, (0 : Q) < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (s.seq n) := by
  -- Since ¬ REquiv s 0, there exists ε > 0 such that ∀ N, ∃ n ≥ N, ¬ (|s n| < ε).
  have hex : ∃ ε : Q, (0 : Q) < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (s.seq n) := by
    apply Classical.byContradiction
    intro hno
    apply hne
    intro ε hε
    apply Classical.byContradiction
    intro hnoN
    apply hno
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hno_n
    apply hnoN
    refine ⟨N, fun n hn => ?_⟩
    rw [RCauchy.const, f_sub_eq, f_neg_zero, f_add_zero]
    apply Q_lt_of_not_le
    intro hle
    exact hno_n ⟨n, hn, hle⟩
  obtain ⟨ε, hε, hinf⟩ := hex
  obtain ⟨N0, hN0⟩ := s.cauchy (ε / 2) (Q_half_pos hε)
  obtain ⟨m, hm, hsm⟩ := hinf N0
  refine ⟨ε / 2, Q_half_pos hε, N0, fun n hn => ?_⟩
  have hd := hN0 m n hm hn
  have hsplit : s.seq m = (s.seq m - s.seq n) + s.seq n := by
    rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
  have htri : Q.abs (s.seq m) ≤ Q.abs (s.seq m - s.seq n) + Q.abs (s.seq n) := by
    have h := Q_abs_add_le (s.seq m - s.seq n) (s.seq n)
    rwa [← hsplit] at h
  have h1 : ε ≤ ε / 2 + Q.abs (s.seq n) :=
    Q_le_trans (Q_le_trans hsm htri) (Q_add_le_add_right hd.1 (Q.abs (s.seq n)))
  have h2 := Q_add_le_add_right h1 (-(ε / 2))
  have hl : ε + -(ε / 2) = ε / 2 := by
    calc ε + -(ε / 2) = (ε / 2 + ε / 2) + -(ε / 2) := by rw [Q_half_add_half]
      _ = ε / 2 := by rw [f_add_assoc, f_add_neg, f_add_zero]
  have hr : ε / 2 + Q.abs (s.seq n) + -(ε / 2) = Q.abs (s.seq n) := by
    calc ε / 2 + Q.abs (s.seq n) + -(ε / 2) = Q.abs (s.seq n) + (ε / 2 + -(ε / 2)) := by ac_rfl
      _ = Q.abs (s.seq n) := by rw [f_add_neg, f_add_zero]
  rw [hl, hr] at h2
  exact h2

noncomputable def RCauchy.inv (s : RCauchy) : RCauchy :=
  if h : REquiv s (RCauchy.const 0) then RCauchy.const 0
  else
    let hba := RCauchy.bounded_away_from_zero h
    let δ := Classical.choose hba
    let hδ := Classical.choose_spec hba
    let N0 := Classical.choose hδ.2
    let hN0 := Classical.choose_spec hδ.2
    { seq := fun n => if n < N0 then 0 else Field.inv (s.seq n)
      cauchy := fun ε hε => by
        have hδ_pos : (0 : Q) < δ := hδ.1
        have hδ2 : (0 : Q) < δ * δ := Q_mul_pos hδ_pos hδ_pos
        obtain ⟨N1, hN1⟩ := s.cauchy (ε * (δ * δ)) (Q_mul_pos hε hδ2)
        refine ⟨max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : ¬ (m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
        have hn0 : ¬ (n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
        simp only [hm0, hn0, ↓reduceIte]
        have hsm_ge : δ ≤ Q.abs (s.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left N0 N1) hm)
        have hsn_ge : δ ≤ Q.abs (s.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left N0 N1) hn)
        have hsm_pos : (0 : Q) < Q.abs (s.seq m) :=
          ⟨Q_le_trans hδ_pos.1 hsm_ge, fun heq => Q_not_le_of_lt hδ_pos (heq ▸ hsm_ge)⟩
        have hsn_pos : (0 : Q) < Q.abs (s.seq n) :=
          ⟨Q_le_trans hδ_pos.1 hsn_ge, fun heq => Q_not_le_of_lt hδ_pos (heq ▸ hsn_ge)⟩
        have hsm_ne : s.seq m ≠ 0 := fun h0 => by rw [h0, Q_abs_zero] at hsm_pos; exact hsm_pos.2 rfl
        have hsn_ne : s.seq n ≠ 0 := fun h0 => by rw [h0, Q_abs_zero] at hsn_pos; exact hsn_pos.2 rfl
        have hdiff : Field.inv (s.seq m) - Field.inv (s.seq n)
            = (s.seq n - s.seq m) * Field.inv (s.seq m) * Field.inv (s.seq n) := by
          rw [f_right_distrib_sub, f_right_distrib_sub]
          have t1 : s.seq n * Field.inv (s.seq m) * Field.inv (s.seq n) = Field.inv (s.seq m) := by
            calc s.seq n * Field.inv (s.seq m) * Field.inv (s.seq n)
                = (s.seq n * Field.inv (s.seq n)) * Field.inv (s.seq m) := by ac_rfl
              _ = Field.inv (s.seq m) := by rw [f_mul_inv_cancel _ hsn_ne, f_one_mul]
          have t2 : s.seq m * Field.inv (s.seq m) * Field.inv (s.seq n) = Field.inv (s.seq n) := by
            rw [f_mul_inv_cancel _ hsm_ne, f_one_mul]
          rw [t1, t2]
        rw [hdiff, Q_abs_mul, Q_abs_mul, Q_abs_sub_comm]
        have hinv_abs : ∀ x : Q, x ≠ 0 → Q.abs (Field.inv x) = Field.inv (Q.abs x) := fun x hx => by
          have hax : Q.abs x ≠ 0 := fun h0 => hx (Q_abs_eq_zero.mp h0)
          apply f_mul_left_cancel hax
          rw [← Q_abs_mul, f_mul_inv_cancel x hx, f_mul_inv_cancel _ hax]
          have h01 : (0 : Q) ≤ 1 := Q_zero_lt_one.1
          simp only [Q.abs, h01, ↓reduceIte]
        rw [hinv_abs _ hsm_ne, hinv_abs _ hsn_ne]
        have hmul_pos : (0 : Q) < Q.abs (s.seq m) * Q.abs (s.seq n) := Q_mul_pos hsm_pos hsn_pos
        have hmul_ge : δ * δ ≤ Q.abs (s.seq m) * Q.abs (s.seq n) :=
          Q_le_trans (Q_mul_le_mul_of_nonneg_right hsm_ge hδ_pos.1)
                     (Q_mul_le_mul_of_nonneg_left hsn_ge (Q_abs_nonneg _))
        have hlt_num : Q.abs (s.seq m - s.seq n) < ε * (δ * δ) :=
          hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        have hlt_prod : Q.abs (s.seq m - s.seq n) < ε * (Q.abs (s.seq m) * Q.abs (s.seq n)) :=
          ⟨Q_le_trans hlt_num.1 (Q_mul_le_mul_of_nonneg_left hmul_ge hε.1),
           fun heq => Q_not_le_of_lt hlt_num (heq ▸ Q_mul_le_mul_of_nonneg_left hmul_ge hε.1)⟩
        have hinv_pos := Q_inv_pos hmul_pos
        have hres := Q_mul_lt_mul_of_pos_right hlt_prod hinv_pos
        have hprod_inv : Field.inv (Q.abs (s.seq m) * Q.abs (s.seq n))
            = Field.inv (Q.abs (s.seq m)) * Field.inv (Q.abs (s.seq n)) := by
          apply f_mul_left_cancel hmul_pos.2.symm
          rw [f_mul_inv_cancel _ hmul_pos.2.symm]
          symm
          calc Q.abs (s.seq m) * Q.abs (s.seq n) * (Field.inv (Q.abs (s.seq m)) * Field.inv (Q.abs (s.seq n)))
              = (Q.abs (s.seq m) * Field.inv (Q.abs (s.seq m))) * (Q.abs (s.seq n) * Field.inv (Q.abs (s.seq n))) := by ac_rfl
            _ = 1 := by rw [f_mul_inv_cancel _ hsm_pos.2.symm, f_mul_inv_cancel _ hsn_pos.2.symm, f_one_mul]
        rw [hprod_inv, ← f_mul_assoc] at hres
        have hrhs : ε * (Q.abs (s.seq m) * Q.abs (s.seq n)) * (Field.inv (Q.abs (s.seq m)) * Field.inv (Q.abs (s.seq n))) = ε := by
          rw [← hprod_inv, f_mul_assoc, f_mul_inv_cancel _ hmul_pos.2.symm, f_mul_one]
        rw [hrhs] at hres
        exact hres }

private theorem RCauchy.add_resp {s1 s2 t1 t2 : RCauchy} (hs : REquiv s1 s2) (ht : REquiv t1 t2) :
    REquiv (RCauchy.add s1 t1) (RCauchy.add s2 t2) := fun ε hε => by
  obtain ⟨N1, hN1⟩ := hs (ε / 2) (Q_half_pos hε)
  obtain ⟨N2, hN2⟩ := ht (ε / 2) (Q_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show Q.abs ((s1.seq n + t1.seq n) - (s2.seq n + t2.seq n)) < ε
  have hsplit : (s1.seq n + t1.seq n) - (s2.seq n + t2.seq n) = (s1.seq n - s2.seq n) + (t1.seq n - t2.seq n) := by
    repeat rw [f_sub_eq]
    rw [f_neg_add_rev]; ac_rfl
  rw [hsplit]
  have htri := Q_abs_add_le (s1.seq n - s2.seq n) (t1.seq n - t2.seq n)
  have hlt : Q.abs (s1.seq n - s2.seq n) + Q.abs (t1.seq n - t2.seq n) < ε := by
    rw [← Q_half_add_half ε]; exact Q_add_lt_add_of_le_of_lt e1.1 e2
  exact ⟨Q_le_trans htri hlt.1, fun heq => Q_not_le_of_lt hlt (heq ▸ htri)⟩

private theorem RCauchy.neg_resp {s1 s2 : RCauchy} (hs : REquiv s1 s2) :
    REquiv (RCauchy.neg s1) (RCauchy.neg s2) := fun ε hε => by
  obtain ⟨N, hN⟩ := hs ε hε
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (-s1.seq n - -s2.seq n) < ε
  have hsplit : -s1.seq n - -s2.seq n = -(s1.seq n - s2.seq n) := by
    repeat rw [f_sub_eq]
    rw [f_neg_add_rev, f_neg_neg, f_add_comm]
  rw [hsplit, Q_abs_neg]; exact hN n hn

private theorem RCauchy.mul_resp {s1 s2 t1 t2 : RCauchy} (hs : REquiv s1 s2) (ht : REquiv t1 t2) :
    REquiv (RCauchy.mul s1 t1) (RCauchy.mul s2 t2) := fun ε hε => by
  obtain ⟨B1, hB10, hB1⟩ := s2.bounded
  obtain ⟨B2, hB20, hB2⟩ := t1.bounded
  obtain ⟨N1, hN1⟩ := hs (ε / ((2 : Q) * B2)) (Q_div_pos hε (Q_mul_pos Q_zero_lt_two hB20))
  obtain ⟨N2, hN2⟩ := ht (ε / ((2 : Q) * B1)) (Q_div_pos hε (Q_mul_pos Q_zero_lt_two hB10))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show Q.abs (s1.seq n * t1.seq n - s2.seq n * t2.seq n) < ε
  have hsplit : s1.seq n * t1.seq n - s2.seq n * t2.seq n
      = (s1.seq n - s2.seq n) * t1.seq n + s2.seq n * (t1.seq n - t2.seq n) := by
    rw [f_right_distrib_sub, f_left_distrib_sub]
    repeat rw [f_sub_eq]
    calc s1.seq n * t1.seq n + -(s2.seq n * t2.seq n)
        = s1.seq n * t1.seq n + (-(s2.seq n * t1.seq n) + s2.seq n * t1.seq n) + -(s2.seq n * t2.seq n) := by
          rw [f_neg_add, f_add_zero]
      _ = s1.seq n * t1.seq n + -(s2.seq n * t1.seq n) + (s2.seq n * t1.seq n + -(s2.seq n * t2.seq n)) := by ac_rfl
  rw [hsplit]
  have htri := Q_abs_add_le ((s1.seq n - s2.seq n) * t1.seq n) (s2.seq n * (t1.seq n - t2.seq n))
  rw [Q_abs_mul, Q_abs_mul] at htri
  have hb1 : Q.abs (s1.seq n - s2.seq n) * Q.abs (t1.seq n) < ε / 2 := by
    have h1 := Q_mul_le_mul_of_nonneg_left (hB2 n) (Q_abs_nonneg (s1.seq n - s2.seq n))
    have h2 := Q_mul_lt_mul_of_pos_right e1 hB20
    have h3 : ε / ((2 : Q) * B2) * B2 = ε / 2 := by
      have h2ne : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
      apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel _ _ h2ne]
      calc ε / ((2 : Q) * B2) * B2 * 2 = ε / ((2 : Q) * B2) * (2 * B2) := by ac_rfl
        _ = ε := f_div_mul_cancel _ _ (f_mul_ne_zero h2ne hB20.2.symm)
    rw [h3] at h2
    exact ⟨Q_le_trans h1 h2.1, fun heq => Q_not_le_of_lt h2 (heq ▸ h1)⟩
  have hb2 : Q.abs (s2.seq n) * Q.abs (t1.seq n - t2.seq n) < ε / 2 := by
    have h1 := Q_mul_le_mul_of_nonneg_right (hB1 n) (Q_abs_nonneg (t1.seq n - t2.seq n))
    have h2 := Q_mul_lt_mul_of_pos_left e2 hB10
    have h3 : B1 * (ε / ((2 : Q) * B1)) = ε / 2 := by
      have h2ne : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
      apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel _ _ h2ne]
      calc B1 * (ε / ((2 : Q) * B1)) * 2 = ε / ((2 : Q) * B1) * (2 * B1) := by ac_rfl
        _ = ε := f_div_mul_cancel _ _ (f_mul_ne_zero h2ne hB10.2.symm)
    rw [h3] at h2
    exact ⟨Q_le_trans h1 h2.1, fun heq => Q_not_le_of_lt h2 (heq ▸ h1)⟩
  have hlt : Q.abs (s1.seq n - s2.seq n) * Q.abs (t1.seq n) + Q.abs (s2.seq n) * Q.abs (t1.seq n - t2.seq n) < ε := by
    rw [← Q_half_add_half ε]; exact Q_add_lt_add_of_le_of_lt hb1.1 hb2
  exact ⟨Q_le_trans htri hlt.1, fun heq => Q_not_le_of_lt hlt (heq ▸ htri)⟩

private theorem RCauchy.mul_inv_cancel_raw {s : RCauchy} (h : ¬ REquiv s (RCauchy.const 0)) :
    REquiv (RCauchy.mul s (RCauchy.inv s)) (RCauchy.const 1) := by
  unfold RCauchy.inv
  simp only [h, ↓reduceDIte]
  intro ε hε
  let hba := RCauchy.bounded_away_from_zero h
  let δ := Classical.choose hba
  let hδ := Classical.choose_spec hba
  let N0 := Classical.choose hδ.2
  let hN0 := Classical.choose_spec hδ.2
  refine ⟨N0, fun n hn => ?_⟩
  have hge : ¬ (n < N0) := by omega
  show Q.abs (s.seq n * (if n < N0 then 0 else Field.inv (s.seq n)) - 1) < ε
  simp only [hge, ↓reduceIte]
  have hsm_ge : δ ≤ Q.abs (s.seq n) := hN0 n hn
  have hsn_ne : s.seq n ≠ 0 := fun h0 => by
    rw [h0, Q_abs_zero] at hsm_ge; exact Q_not_le_of_lt hδ.1 hsm_ge
  rw [f_mul_inv_cancel _ hsn_ne, f_sub_self, Q_abs_zero]
  exact hε

private theorem RCauchy.inv_resp {s1 s2 : RCauchy} (hs : REquiv s1 s2) :
    REquiv (RCauchy.inv s1) (RCauchy.inv s2) := by
  by_cases h1 : REquiv s1 (RCauchy.const 0)
  · have h2 : REquiv s2 (RCauchy.const 0) := REquiv_trans (REquiv_symm hs) h1
    unfold RCauchy.inv; simp only [h1, h2, ↓reduceDIte]; exact REquiv_refl _
  · have h2 : ¬ REquiv s2 (RCauchy.const 0) := fun h2 => h1 (REquiv_trans hs h2)
    -- s1⁻¹ = s1⁻¹ * (s2 * s2⁻¹) = (s1⁻¹ * s1) * s2⁻¹ = s2⁻¹!
    have hmul1 : REquiv (RCauchy.mul s1 (RCauchy.inv s1)) (RCauchy.const 1) := RCauchy.mul_inv_cancel_raw h1
    have hmul2 : REquiv (RCauchy.mul s2 (RCauchy.inv s2)) (RCauchy.const 1) := RCauchy.mul_inv_cancel_raw h2
    have step1 : REquiv (RCauchy.inv s1) (RCauchy.mul (RCauchy.inv s1) (RCauchy.mul s2 (RCauchy.inv s2))) := by
      have h1r : REquiv (RCauchy.inv s1) (RCauchy.mul (RCauchy.inv s1) (RCauchy.const 1)) := fun ε hε =>
        ⟨0, fun n _ => by show Q.abs ((RCauchy.inv s1).seq n - (RCauchy.inv s1).seq n * 1) < ε
                          rw [f_mul_one, f_sub_self, Q_abs_zero]; exact hε⟩
      exact REquiv_trans h1r (RCauchy.mul_resp (REquiv_refl _) (REquiv_symm hmul2))
    have step2 : REquiv (RCauchy.mul (RCauchy.inv s1) (RCauchy.mul s2 (RCauchy.inv s2)))
                        (RCauchy.mul (RCauchy.mul s1 (RCauchy.inv s1)) (RCauchy.inv s2)) := by
      have hre : REquiv (RCauchy.mul (RCauchy.inv s1) (RCauchy.mul s1 (RCauchy.inv s2)))
                        (RCauchy.mul (RCauchy.mul s1 (RCauchy.inv s1)) (RCauchy.inv s2)) := fun ε hε =>
        ⟨0, fun n _ => by
          show Q.abs ((RCauchy.inv s1).seq n * (s1.seq n * (RCauchy.inv s2).seq n)
                    - (s1.seq n * (RCauchy.inv s1).seq n) * (RCauchy.inv s2).seq n) < ε
          have heq : (RCauchy.inv s1).seq n * (s1.seq n * (RCauchy.inv s2).seq n)
                   = (s1.seq n * (RCauchy.inv s1).seq n) * (RCauchy.inv s2).seq n := by ac_rfl
          rw [heq, f_sub_self, Q_abs_zero]; exact hε⟩
      exact REquiv_trans (RCauchy.mul_resp (REquiv_refl _) (RCauchy.mul_resp (REquiv_symm hs) (REquiv_refl _))) hre
    have step3 : REquiv (RCauchy.mul (RCauchy.mul s1 (RCauchy.inv s1)) (RCauchy.inv s2)) (RCauchy.inv s2) := by
      have h1l : REquiv (RCauchy.mul (RCauchy.const 1) (RCauchy.inv s2)) (RCauchy.inv s2) := fun ε hε =>
        ⟨0, fun n _ => by show Q.abs (1 * (RCauchy.inv s2).seq n - (RCauchy.inv s2).seq n) < ε
                          rw [f_one_mul, f_sub_self, Q_abs_zero]; exact hε⟩
      exact REquiv_trans (RCauchy.mul_resp hmul1 (REquiv_refl _)) h1l
    exact REquiv_trans step1 (REquiv_trans step2 step3)

def R.add : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk RSetoid (RCauchy.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.add_resp ha hb))
def R.neg : R → R := Quotient.lift (fun a => Quotient.mk RSetoid (RCauchy.neg a))
  (fun _ _ ha => Quotient.sound (RCauchy.neg_resp ha))
def R.mul : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk RSetoid (RCauchy.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.mul_resp ha hb))
noncomputable def R.inv : R → R := Quotient.lift (fun a => Quotient.mk RSetoid (RCauchy.inv a))
  (fun _ _ ha => Quotient.sound (RCauchy.inv_resp ha))

noncomputable instance : Field R where
  zero := R.ofQ 0
  one := R.ofQ 1
  add := R.add
  neg := R.neg
  mul := R.mul
  inv := R.inv
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((x.seq n + y.seq n + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
                      rw [f_add_assoc, f_sub_self, Q_abs_zero]; exact hε⟩
  add_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
                      rw [f_add_comm, f_sub_self, Q_abs_zero]; exact hε⟩
  zero_add a := Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((0 + x.seq n) - x.seq n) < ε
                      rw [f_zero_add, f_sub_self, Q_abs_zero]; exact hε⟩
  add_neg a := Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((x.seq n + -x.seq n) - 0) < ε
                      rw [f_add_neg, f_sub_self, Q_abs_zero]; exact hε⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((x.seq n * y.seq n * z.seq n) - (x.seq n * (y.seq n * z.seq n))) < ε
                      rw [f_mul_assoc, f_sub_self, Q_abs_zero]; exact hε⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((x.seq n * y.seq n) - (y.seq n * x.seq n)) < ε
                      rw [f_mul_comm, f_sub_self, Q_abs_zero]; exact hε⟩
  one_mul a := Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((1 * x.seq n) - x.seq n) < ε
                      rw [f_one_mul, f_sub_self, Q_abs_zero]; exact hε⟩
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs ((x.seq n * (y.seq n + z.seq n)) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
                      rw [f_left_distrib, f_sub_self, Q_abs_zero]; exact hε⟩
  one_ne_zero := fun h => by
    have heq : REquiv (RCauchy.const 1) (RCauchy.const 0) := Quotient.exact h
    obtain ⟨N, hN⟩ := heq 1 Q_zero_lt_one
    have hlt := hN N (Nat.le_refl N)
    show False
    simp only [RCauchy.const, f_sub_eq, f_neg_zero, f_add_zero] at hlt
    have h01 : (0 : Q) ≤ 1 := Q_zero_lt_one.1
    have habs : Q.abs (1 : Q) = 1 := by simp only [Q.abs, h01, ↓reduceIte]
    rw [habs] at hlt
    exact Q_lt_irrefl 1 hlt
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => Quotient.sound (by
    have hne : ¬ REquiv x (RCauchy.const 0) := fun h0 => hx (Quotient.sound h0)
    exact RCauchy.mul_inv_cancel_raw hne)) ha

theorem R_ofQ_zero : R.ofQ 0 = (0 : R) := rfl
theorem R_ofQ_one : R.ofQ 1 = (1 : R) := rfl
theorem R_ofQ_add (a b : Q) : R.ofQ (a + b) = R.ofQ a + R.ofQ b :=
  Quotient.sound (REquiv_refl _)
theorem R_ofQ_neg (a : Q) : R.ofQ (-a) = -R.ofQ a :=
  Quotient.sound (REquiv_refl _)
theorem R_ofQ_mul (a b : Q) : R.ofQ (a * b) = R.ofQ a * R.ofQ b :=
  Quotient.sound (REquiv_refl _)
theorem R_ofQ_sub (a b : Q) : R.ofQ (a - b) = R.ofQ a - R.ofQ b := by
  rw [f_sub_eq, R_ofQ_add, R_ofQ_neg, ← f_sub_eq]

/-- Order on `R`: `0 ≤ a` iff `a` is eventually `≥ -ε` for every `ε > 0`. -/
def R.nonnegRaw (s : RCauchy) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε ≤ s.seq n

private theorem R.nonnegRaw_resp {s t : RCauchy} (h : REquiv s t) :
    R.nonnegRaw s = R.nonnegRaw t := by
  apply propext
  have dir : ∀ a b : RCauchy, REquiv a b → R.nonnegRaw a → R.nonnegRaw b := fun a b hab ha ε hε => by
    obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q_half_pos hε)
    obtain ⟨N2, hN2⟩ := hab (ε / 2) (Q_half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := (Q_abs_lt_iff.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).2.1
    -- a.seq n - b.seq n ≤ ε/2 => -(ε/2) ≤ b.seq n - a.seq n => -ε ≤ b.seq n!
    have h3 : -(ε / 2) ≤ b.seq n - a.seq n := by
      have := Q_neg_le_neg h2
      have hneg : -(a.seq n - b.seq n) = b.seq n - a.seq n := by
        repeat rw [f_sub_eq]
        rw [f_neg_add_rev, f_neg_neg, f_add_comm]
      rw [hneg] at this; exact this
    have hsum := Q_add_le_add h1 h3
    have hl : -(ε / 2) + -(ε / 2) = -ε := by rw [← f_neg_add_rev, Q_half_add_half]
    have hr : a.seq n + (b.seq n - a.seq n) = b.seq n := by
      rw [f_sub_eq]; calc a.seq n + (b.seq n + -a.seq n) = b.seq n + (a.seq n + -a.seq n) := by ac_rfl
        _ = b.seq n := by rw [f_add_neg, f_add_zero]
    rw [hl, hr] at hsum; exact hsum
  exact ⟨dir s t h, dir t s (REquiv_symm h)⟩

def R.nonneg : R → Prop := Quotient.lift R.nonnegRaw (fun _ _ h => R.nonnegRaw_resp h)
def R.le (a b : R) : Prop := R.nonneg (b - a)
def R.lt (a b : R) : Prop := R.le a b ∧ a ≠ b

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

theorem R_nonneg_iff {a : R} : (0 : R) ≤ a ↔ R.nonneg a := by
  change R.nonneg (a - 0) ↔ R.nonneg a
  rw [f_sub_eq, f_neg_zero, f_add_zero]

theorem R_le_refl (a : R) : a ≤ a := by
  change R.nonneg (a - a); rw [f_sub_self]
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  have := Q_neg_le_neg hε.1; rw [f_neg_zero] at this; exact this

theorem R_nonneg_add {a b : R} (ha : R.nonneg a) (hb : R.nonneg b) : R.nonneg (a + b) := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  intro ε hε
  obtain ⟨N1, hN1⟩ := hx (ε / 2) (Q_half_pos hε)
  obtain ⟨N2, hN2⟩ := hy (ε / 2) (Q_half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hs := Q_add_le_add h1 h2
  rw [← f_neg_add_rev, Q_half_add_half] at hs
  exact hs

theorem R_le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change R.nonneg (c - a)
  have hsplit : c - a = (c - b) + (b - a) := by
    repeat rw [f_sub_eq]
    calc c + -a = c + (-b + b) + -a := by rw [f_neg_add, f_add_zero]
      _ = c + -b + (b + -a) := by ac_rfl
  rw [hsplit]
  exact R_nonneg_add hbc hab

theorem R_le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  have haux : ∀ z : R, R.nonneg z → R.nonneg (-z) → z = 0 := fun z =>
    Quotient.inductionOn z fun x hx1 hx2 => Quotient.sound fun ε hε => by
      obtain ⟨N1, hN1⟩ := hx1 (ε / 2) (Q_half_pos hε)
      obtain ⟨N2, hN2⟩ := hx2 (ε / 2) (Q_half_pos hε)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      show Q.abs (x.seq n - 0) < ε
      rw [f_sub_eq, f_neg_zero, f_add_zero]
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2 : x.seq n ≤ ε / 2 := by
        have := Q_neg_le_neg (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
        change -(-x.seq n) ≤ -(-(ε / 2)) at this
        rw [f_neg_neg, f_neg_neg] at this
        exact this
      have hle : Q.abs (x.seq n) ≤ ε / 2 := Q_abs_le_iff.mpr ⟨h1, h2⟩
      have hlt : ε / 2 < ε := by
        have := Q_add_lt_add_of_le_of_lt (Q_le_refl (ε / 2)) (Q_half_pos hε)
        rw [f_add_zero, Q_half_add_half] at this; exact this
      exact ⟨Q_le_trans hle hlt.1, fun heq => Q_not_le_of_lt hlt (heq ▸ hle)⟩
  have hzero : b - a = 0 := haux (b - a) hab (by
    change R.nonneg (a - b) at hba
    have hneg : a - b = -(b - a) := by
      repeat rw [f_sub_eq]
      rw [f_neg_add_rev, f_neg_neg, f_add_comm]
    rw [hneg] at hba; exact hba)
  exact (f_sub_eq_zero.mp hzero).symm

theorem R_nonneg_total (a : R) : R.nonneg a ∨ R.nonneg (-a) := by
  refine Quotient.inductionOn a fun x => ?_
  by_cases h : R.nonnegRaw x
  · exact Or.inl h
  · right
    -- ¬ R.nonnegRaw x => ∃ ε0 > 0, ∀ N, ∃ n ≥ N, x.seq n < -ε0.
    -- Combined with Cauchy, eventually x.seq n ≤ 0, so -x.seq n ≥ 0 ≥ -ε!
    have hex : ∃ ε0 : Q, (0 : Q) < ε0 ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ x.seq n < -ε0 := by
      apply Classical.byContradiction; intro hno; apply h
      intro ε hε; apply Classical.byContradiction; intro hnoN
      apply hno; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro hnon; apply hnoN
      refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro hnotle
      exact hnon ⟨n, hn, Q_lt_of_not_le hnotle⟩
    obtain ⟨ε0, hε0, hinf⟩ := hex
    obtain ⟨N0, hN0⟩ := x.cauchy (ε0 / 2) (Q_half_pos hε0)
    obtain ⟨m, hm, hxm⟩ := hinf N0
    intro ε hε
    refine ⟨N0, fun n hn => ?_⟩
    have hd := (Q_abs_lt_iff.mp (hN0 n m hn hm)).2.1
    -- x.seq n - x.seq m ≤ ε0/2 and x.seq m ≤ -ε0 => x.seq n ≤ -(ε0/2) ≤ 0 ≤ ε!
    have hxn : x.seq n ≤ -(ε0 / 2) := by
      have h1 := Q_add_le_add hd hxm.1
      have hl : x.seq n - x.seq m + x.seq m = x.seq n := by
        rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero]
      have hr : ε0 / 2 + -ε0 = -(ε0 / 2) := by
        calc ε0 / 2 + -ε0 = ε0 / 2 + -(ε0 / 2 + ε0 / 2) := by rw [Q_half_add_half]
          _ = (ε0 / 2 + -(ε0 / 2)) + -(ε0 / 2) := by rw [f_neg_add_rev]; ac_rfl
          _ = -(ε0 / 2) := by rw [f_add_neg, f_zero_add]
      rw [hl, hr] at h1; exact h1
    have hpos : (0 : Q) ≤ -x.seq n := by
      have h1 := Q_neg_le_neg hxn; rw [f_neg_neg] at h1
      exact Q_le_trans (Q_half_pos hε0).1 h1
    have hne : -ε ≤ (0 : Q) := by have := Q_neg_le_neg hε.1; rw [f_neg_zero] at this; exact this
    exact Q_le_trans hne hpos

theorem R_le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  cases R_nonneg_total (b - a) with
  | inl h => exact Or.inl h
  | inr h =>
    right; change R.nonneg (a - b)
    have : a - b = -(b - a) := by repeat rw [f_sub_eq]
                                  rw [f_neg_add_rev, f_neg_neg, f_add_comm]
    rw [this]; exact h

theorem R_not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  fun hle => h.2 (R_le_antisymm h.1 hle)

theorem R_lt_of_not_le {a b : R} (h : ¬ (b ≤ a)) : a < b := by
  cases R_le_total a b with
  | inl hle => exact ⟨hle, fun heq => h (heq ▸ R_le_refl b)⟩
  | inr hle => exact absurd hle h

theorem R_add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  change R.nonneg ((b + c) - (a + c))
  have : (b + c) - (a + c) = b - a := by
    repeat rw [f_sub_eq]
    rw [f_neg_add_rev]
    calc b + c + (-a + -c) = b + -a + (c + -c) := by ac_rfl
      _ = b + -a := by rw [f_add_neg, f_add_zero]
  rw [this]; exact h

theorem R_add_le_add {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 := R_add_le_add_right hab c
  have h2 : b + c ≤ b + d := by rw [f_add_comm b c, f_add_comm b d]; exact R_add_le_add_right hcd b
  exact R_le_trans h1 h2

theorem R_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  change R.nonneg (-a - -b)
  have : -a - -b = b - a := by repeat rw [f_sub_eq]
                               rw [f_neg_neg, f_add_comm]
  rw [this]; exact h

theorem R_sub_nonneg_iff {a b : R} : (0 : R) ≤ b - a ↔ a ≤ b := by
  rw [R_nonneg_iff]; exact Iff.rfl

theorem R_mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  rw [R_nonneg_iff] at ha hb ⊢
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  obtain ⟨Bx, hBx0, hBx⟩ := x.bounded
  obtain ⟨By, hBy0, hBy⟩ := y.bounded
  intro ε hε
  let B : Q := Bx + By + 1
  have hB0 : (0 : Q) < B := by
    have h1 : (0 : Q) ≤ Bx + By := Q_add_le_add hBx0.1 hBy0.1
    exact Q_add_lt_add_of_le_of_lt h1 Q_zero_lt_one
  have hBx_le : Bx ≤ B := by
    have h1 : (0 : Q) ≤ By + 1 := Q_add_le_add hBy0.1 Q_zero_lt_one.1
    have h2 := Q_add_le_add_right h1 Bx
    rw [f_zero_add, f_add_comm (By + 1) Bx, ← f_add_assoc] at h2; exact h2
  have hBy_le : By ≤ B := by
    have h1 : (0 : Q) ≤ Bx + 1 := Q_add_le_add hBx0.1 Q_zero_lt_one.1
    have h2 := Q_add_le_add_right h1 By
    rw [f_zero_add] at h2
    calc By ≤ Bx + 1 + By := h2
      _ = Bx + By + 1 := by ac_rfl
  let δ : Q := ε / ((2 : Q) * B)
  have hδ0 : (0 : Q) < δ := Q_div_pos hε (Q_mul_pos Q_zero_lt_two hB0)
  obtain ⟨N1, hN1⟩ := hx δ hδ0
  obtain ⟨N2, hN2⟩ := hy δ hδ0
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hx1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy1 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  -- Either x.seq n ≥ 0 and y.seq n ≥ 0 (product ≥ 0 ≥ -ε),
  -- or x.seq n < 0 (so -δ ≤ x.seq n < 0 and |x.seq n * y.seq n| ≤ δ * By ≤ ε/2 ≤ ε),
  -- or y.seq n < 0 (similarly)!
  by_cases hxp : (0 : Q) ≤ x.seq n
  · by_cases hyp : (0 : Q) ≤ y.seq n
    · have hne : -ε ≤ (0 : Q) := by have := Q_neg_le_neg hε.1; rw [f_neg_zero] at this; exact this
      exact Q_le_trans hne (Q_mul_nonneg hxp hyp)
    · have hylt : y.seq n < 0 := Q_lt_of_not_le hyp
      have hyabs : Q.abs (y.seq n) ≤ δ := Q_abs_le_iff.mpr ⟨hy1, Q_le_trans hylt.1 hδ0.1⟩
      have hprod : Q.abs (x.seq n * y.seq n) ≤ ε := by
        rw [Q_abs_mul]
        have h1 : Q.abs (x.seq n) * Q.abs (y.seq n) ≤ Bx * δ :=
          Q_le_trans (Q_mul_le_mul_of_nonneg_right (hBx n) (Q_abs_nonneg _))
                     (Q_mul_le_mul_of_nonneg_left hyabs hBx0.1)
        have h2 : Bx * δ ≤ B * δ := Q_mul_le_mul_of_nonneg_right hBx_le hδ0.1
        have h3 : B * δ = ε / 2 := by
          have h2ne : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
          apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel _ _ h2ne]
          calc B * (ε / ((2 : Q) * B)) * 2 = ε / ((2 : Q) * B) * (2 * B) := by ac_rfl
            _ = ε := f_div_mul_cancel _ _ (f_mul_ne_zero h2ne hB0.2.symm)
        have h4 : ε / 2 ≤ ε := by
          have := Q_add_le_add_right (Q_half_pos hε).1 (ε / 2)
          rw [f_zero_add, Q_half_add_half] at this; exact this
        exact Q_le_trans (Q_le_trans h1 h2) (h3 ▸ h4)
      exact (Q_abs_le_iff.mp hprod).1
  · have hxlt : x.seq n < 0 := Q_lt_of_not_le hxp
    have hxabs : Q.abs (x.seq n) ≤ δ := Q_abs_le_iff.mpr ⟨hx1, Q_le_trans hxlt.1 hδ0.1⟩
    have hprod : Q.abs (x.seq n * y.seq n) ≤ ε := by
      rw [Q_abs_mul]
      have h1 : Q.abs (x.seq n) * Q.abs (y.seq n) ≤ δ * By :=
        Q_le_trans (Q_mul_le_mul_of_nonneg_right hxabs (Q_abs_nonneg _))
                   (Q_mul_le_mul_of_nonneg_left (hBy n) hδ0.1)
      have h2 : δ * By ≤ δ * B := Q_mul_le_mul_of_nonneg_left hBy_le hδ0.1
      have h3 : δ * B = ε / 2 := by
        have h2ne : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
        apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel _ _ h2ne]
        calc ε / ((2 : Q) * B) * B * 2 = ε / ((2 : Q) * B) * (2 * B) := by ac_rfl
          _ = ε := f_div_mul_cancel _ _ (f_mul_ne_zero h2ne hB0.2.symm)
      have h4 : ε / 2 ≤ ε := by
        have := Q_add_le_add_right (Q_half_pos hε).1 (ε / 2)
        rw [f_zero_add, Q_half_add_half] at this; exact this
      exact Q_le_trans (Q_le_trans h1 h2) (h3 ▸ h4)
    exact (Q_abs_le_iff.mp hprod).1

theorem R_sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  cases R_le_total 0 a with
  | inl h => exact R_mul_nonneg h h
  | inr h =>
    have hn : (0 : R) ≤ -a := by have := R_neg_le_neg h; rw [f_neg_zero] at this; exact this
    rw [← f_neg_mul_neg]; exact R_mul_nonneg hn hn

theorem R_mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  rw [← R_sub_nonneg_iff, ← f_left_distrib_sub]
  exact R_mul_nonneg hc (R_sub_nonneg_iff.mpr h)

theorem R_mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]
  exact R_mul_le_mul_of_nonneg_left h hc

theorem R_zero_lt_one : (0 : R) < (1 : R) := by
  refine ⟨?_, f_one_ne_zero.symm⟩
  change (0 : R) ≤ 1
  rw [R_nonneg_iff]
  intro ε hε
  exact ⟨0, fun _ _ => Q_le_trans (by have := Q_neg_le_neg hε.1; rw [f_neg_zero] at this; exact this) Q_zero_lt_one.1⟩

theorem R_zero_lt_two : (0 : R) < (2 : R) := by
  have h1 : (0 : R) ≤ (2 : R) := by
    rw [f_two_eq]; exact R_add_le_add R_zero_lt_one.1 R_zero_lt_one.1
  refine ⟨h1, fun heq => ?_⟩
  have h2 : (1 : R) ≤ (0 : R) := by
    have := R_add_le_add_right R_zero_lt_one.1 (1 : R)
    rw [f_zero_add, ← f_two_eq, ← heq] at this; exact this
  exact R_not_le_of_lt R_zero_lt_one h2

instance : CharNe2 R where
  two_ne_zero := R_zero_lt_two.2.symm

theorem R_zero_lt_three : (0 : R) < (3 : R) := by
  have h1 : (0 : R) ≤ (3 : R) := by
    rw [f_three_eq]; exact R_add_le_add R_zero_lt_two.1 R_zero_lt_one.1
  refine ⟨h1, fun heq => ?_⟩
  have h2 : (1 : R) ≤ (0 : R) := by
    have := R_add_le_add_right R_zero_lt_two.1 (1 : R)
    rw [f_zero_add, f_two_eq, ← f_three_eq, ← heq] at this; exact this
  exact R_not_le_of_lt R_zero_lt_one h2

instance : CharNe3 R where
  three_ne_zero := R_zero_lt_three.2.symm

theorem R_ofQ_le_iff {a b : Q} : R.ofQ a ≤ R.ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    change R.nonneg (R.ofQ b - R.ofQ a) at h
    rw [← R_ofQ_sub] at h
    apply Classical.byContradiction
    intro hnot
    have hlt : b < a := Q_lt_of_not_le hnot
    have hpos : (0 : Q) < a - b := Q_sub_pos_iff.mpr hlt
    obtain ⟨N, hN⟩ := h ((a - b) / 2) (Q_half_pos hpos)
    have hle := hN N (Nat.le_refl N)
    show False
    change -((a - b) / 2) ≤ b - a at hle
    have hneg : b - a = -(a - b) := by repeat rw [f_sub_eq]
                                       rw [f_neg_add_rev, f_neg_neg, f_add_comm]
    rw [hneg] at hle
    have h2 := Q_neg_le_neg hle
    rw [f_neg_neg, f_neg_neg] at h2
    have h3 : (a - b) / 2 < a - b := by
      have := Q_add_lt_add_of_le_of_lt (Q_le_refl ((a - b) / 2)) (Q_half_pos hpos)
      rw [f_add_zero, Q_half_add_half] at this; exact this
    exact Q_not_le_of_lt h3 h2
  · intro h
    change R.nonneg (R.ofQ b - R.ofQ a)
    rw [← R_ofQ_sub]
    intro ε hε
    refine ⟨0, fun _ _ => ?_⟩
    have hne : -ε ≤ (0 : Q) := by have := Q_neg_le_neg hε.1; rw [f_neg_zero] at this; exact this
    exact Q_le_trans hne (Q_sub_nonneg_iff.mpr h)

theorem R_dense_Q (a : R) (ε : Q) (hε : (0 : Q) < ε) :
    ∃ q : Q, a - R.ofQ ε ≤ R.ofQ q ∧ R.ofQ q ≤ a + R.ofQ ε := by
  refine Quotient.inductionOn a fun x => ?_
  obtain ⟨N, hN⟩ := x.cauchy (ε / 2) (Q_half_pos hε)
  refine ⟨x.seq N, ?_, ?_⟩
  · change R.nonneg (R.ofQ (x.seq N) - (R.mk x - R.ofQ ε))
    intro δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hd := (Q_abs_lt_iff.mp (hN n N hn (Nat.le_refl N))).2.1
    show -δ ≤ x.seq N + -(x.seq n + -ε)
    have hr : x.seq N + -(x.seq n + -ε) = ε - (x.seq n - x.seq N) := by
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      ac_rfl
    rw [hr]
    have h1 : (0 : Q) ≤ ε - (x.seq n - x.seq N) :=
      Q_sub_nonneg_iff.mpr (Q_le_trans hd (by
        have := Q_add_le_add_right (Q_half_pos hε).1 (ε / 2)
        rw [f_zero_add, Q_half_add_half] at this; exact this))
    exact Q_le_trans (by have := Q_neg_le_neg hδ.1; rw [f_neg_zero] at this; exact this) h1
  · change R.nonneg ((R.mk x + R.ofQ ε) - R.ofQ (x.seq N))
    intro δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hd := (Q_abs_lt_iff.mp (hN N n (Nat.le_refl N) hn)).2.1
    show -δ ≤ (x.seq n + ε) + -x.seq N
    have hr : (x.seq n + ε) + -x.seq N = ε - (x.seq N - x.seq n) := by
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      ac_rfl
    rw [hr]
    have h1 : (0 : Q) ≤ ε - (x.seq N - x.seq n) :=
      Q_sub_nonneg_iff.mpr (Q_le_trans hd (by
        have := Q_add_le_add_right (Q_half_pos hε).1 (ε / 2)
        rw [f_zero_add, Q_half_add_half] at this; exact this))
    exact Q_le_trans (by have := Q_neg_le_neg hδ.1; rw [f_neg_zero] at this; exact this) h1

theorem R_arch (a : R) : ∃ n : Nat, a ≤ R.ofQ (Q.ofInt (n : Int)) := by
  obtain ⟨q, hq, _⟩ := R_dense_Q a 1 Q_zero_lt_one
  obtain ⟨n, hn⟩ := Q_arch (q + 1)
  refine ⟨n, R_le_trans ?_ (R_ofQ_le_iff.mpr hn.1)⟩
  have h1 := R_add_le_add_right hq (R.ofQ 1)
  rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero, ← R_ofQ_add] at h1
  exact h1

/-! ### 7.3 Bisection Intermediate Value Theorem on `R` and Real Roots -/

theorem R_pos_exists_Q {a : R} (ha : (0 : R) < a) : ∃ δ : Q, (0 : Q) < δ ∧ R.ofQ δ ≤ a := by
  obtain ⟨hnn, hne⟩ := ha
  refine Quotient.inductionOn a (fun x hx hne' => ?_) hnn hne
  have hne0 : ¬ REquiv x (RCauchy.const 0) := fun h0 => hne' (Quotient.sound h0).symm
  obtain ⟨δ, hδ0, N0, hN0⟩ := RCauchy.bounded_away_from_zero hne0
  -- Since R.nonneg x, eventually x.seq n ≥ -(δ/2), while |x.seq n| ≥ δ, so x.seq n ≥ δ!
  have hxnn : R.nonnegRaw x := by
    have h0 : R.nonneg (R.mk x - 0) := hx
    rw [f_sub_eq, f_neg_zero, f_add_zero] at h0; exact h0
  obtain ⟨N1, hN1⟩ := hxnn (δ / 2) (Q_half_pos hδ0)
  refine ⟨δ, hδ0, ?_⟩
  change R.nonneg (R.mk x - R.ofQ δ)
  intro ε hε
  refine ⟨max N0 N1, fun n hn => ?_⟩
  have h1 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN1 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hge : δ ≤ x.seq n := by
    by_cases hp : (0 : Q) ≤ x.seq n
    · unfold Q.abs at h1; simp only [hp, ↓reduceIte] at h1; exact h1
    · unfold Q.abs at h1; simp only [hp, ↓reduceIte] at h1
      have hneg := Q_neg_le_neg h1; rw [f_neg_neg] at hneg
      have hcontra := Q_le_trans h2 hneg
      -- -(δ/2) ≤ -δ => δ ≤ δ/2, impossible!
      have h3 := Q_neg_le_neg hcontra; rw [f_neg_neg, f_neg_neg] at h3
      have h4 : δ / 2 < δ := by
        have := Q_add_lt_add_of_le_of_lt (Q_le_refl (δ / 2)) (Q_half_pos hδ0)
        rw [f_add_zero, Q_half_add_half] at this; exact this
      exact absurd h3 (Q_not_le_of_lt h4)
  show -ε ≤ x.seq n + -δ
  have hsub : (0 : Q) ≤ x.seq n - δ := Q_sub_nonneg_iff.mpr hge
  rw [f_sub_eq] at hsub
  exact Q_le_trans (by have := Q_neg_le_neg hε.1; rw [f_neg_zero] at this; exact this) hsub

theorem R_le_of_forall_pos_Q {a b : R} (h : ∀ ε : Q, (0 : Q) < ε → a ≤ b + R.ofQ ε) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := R_lt_of_not_le hnot
  have hpos : (0 : R) < a - b := by
    refine ⟨R_sub_nonneg_iff.mpr hlt.1, fun heq => hlt.2 (f_sub_eq_zero.mp heq.symm).symm⟩
  obtain ⟨δ, hδ0, hδle⟩ := R_pos_exists_Q hpos
  have hle := h (δ / 2) (Q_half_pos hδ0)
  have h1 := R_add_le_add_right hle (-b)
  have hl : a + -b = a - b := (f_sub_eq a b).symm
  have hr : b + R.ofQ (δ / 2) + -b = R.ofQ (δ / 2) := by
    calc b + R.ofQ (δ / 2) + -b = R.ofQ (δ / 2) + (b + -b) := by ac_rfl
      _ = R.ofQ (δ / 2) := by rw [f_add_neg, f_add_zero]
  rw [hl, hr] at h1
  have hcontra : δ ≤ δ / 2 := R_ofQ_le_iff.mp (R_le_trans hδle h1)
  have hlt2 : δ / 2 < δ := by
    have := Q_add_lt_add_of_le_of_lt (Q_le_refl (δ / 2)) (Q_half_pos hδ0)
    rw [f_add_zero, Q_half_add_half] at this; exact this
  exact Q_not_le_of_lt hlt2 hcontra

theorem R_ofNat_pow2_eq (n : Nat) :
    R.ofQ (Q.ofInt ((2 ^ (n + 1) : Nat) : Int)) = (2 : R) * R.ofQ (Q.ofInt ((2 ^ n : Nat) : Int)) := by
  have hq : Q.ofInt ((2 ^ (n + 1) : Nat) : Int) = (2 : Q) * Q.ofInt ((2 ^ n : Nat) : Int) := by
    apply Quotient.sound
    change QEquiv _ _; unfold QEquiv Q.mulRaw Q.addRaw
    have h2n : ((2 ^ (n + 1) : Nat) : Int) = (2 : Int) * ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_comm]; simp only [Int.natCast_mul]; rfl
    show ((2 ^ (n + 1) : Nat) : Int) * (1 * 1 : Nat) = ((1 * 1 + 1 * 1) * ((2 ^ n : Nat) : Int)) * 1
    rw [h2n]; omega
  rw [hq, R_ofQ_mul]
  exact congrArg (fun x => x * _) (by rw [f_two_eq, f_two_eq]; exact R_ofQ_add 1 1)

theorem R_div_two_pow_small (B : R) (_hB : (0 : R) ≤ B) (ε : Q) (hε : (0 : Q) < ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ R.ofQ (Q.ofInt ((2 ^ n : Nat) : Int)) * R.ofQ ε := by
  obtain ⟨M, hM⟩ := R_arch B
  obtain ⟨K, hK⟩ := Q_arch (Q.ofInt (M : Int) / ε)
  refine ⟨K + 1, fun n hn => ?_⟩
  have hpow : K + 1 ≤ 2 ^ n := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hQ1 : Q.ofInt (M : Int) / ε < Q.ofInt ((2 ^ n : Nat) : Int) := by
    have hKle : Q.ofInt (K : Int) ≤ Q.ofInt ((2 ^ n : Nat) : Int) := by
      show Q.leRaw ⟨(K : Int), 1, Nat.zero_lt_one⟩ ⟨((2 ^ n : Nat) : Int), 1, Nat.zero_lt_one⟩
      unfold Q.leRaw; simp only; omega
    exact ⟨Q_le_trans hK.1 hKle, fun heq => Q_not_le_of_lt hK (heq ▸ hKle)⟩
  have hQ2 : Q.ofInt (M : Int) ≤ Q.ofInt ((2 ^ n : Nat) : Int) * ε := by
    have hm := Q_mul_le_mul_of_nonneg_right hQ1.1 hε.1
    rw [f_div_mul_cancel _ _ hε.2.symm] at hm; exact hm
  rw [← R_ofQ_mul]
  exact R_le_trans hM (R_ofQ_le_iff.mpr hQ2)

/-- **Bisection Intermediate Value Theorem on `R`**:
    Any Lipschitz function `f : R → R` on `[a, b]` with `f a ≤ 0 ≤ f b` has a root `c ∈ [a, b]`. -/
theorem R_bisection_ivt (f : R → R) (a b M : R) (hab : a ≤ b) (hM : (0 : R) ≤ M)
    (hfa : f a ≤ 0) (hfb : (0 : R) ≤ f b)
    (hlip : ∀ x y : R, a ≤ x → x ≤ y → y ≤ b →
      -(M * (y - x)) ≤ f y - f x ∧ f y - f x ≤ M * (y - x)) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  let bisect : Nat → R × R := Nat.rec (a, b) (fun _ p =>
    let m := (p.1 + p.2) / (2 : R)
    if f m ≤ 0 then (m, p.2) else (p.1, m))
  let l : Nat → R := fun n => (bisect n).1
  let r : Nat → R := fun n => (bisect n).2
  have h2ne : (2 : R) ≠ 0 := CharNe2.two_ne_zero
  have h2pos : (0 : R) ≤ (2 : R) := R_zero_lt_two.1
  have hmid_bounds : ∀ x y : R, x ≤ y →
      x ≤ (x + y) / (2 : R) ∧ (x + y) / (2 : R) ≤ y ∧
      (2 : R) * ((x + y) / (2 : R) - x) = y - x ∧
      (2 : R) * (y - (x + y) / (2 : R)) = y - x := by
    intro x y hxy
    have hhalf_eq : (2 : R) * ((x + y) / (2 : R)) = x + y := by
      rw [f_mul_comm, f_div_mul_cancel _ _ h2ne]
    have h2l : (2 : R) * ((x + y) / (2 : R) - x) = y - x := by
      rw [f_left_distrib_sub, hhalf_eq, f_two_mul x]
      repeat rw [f_sub_eq]
      rw [f_neg_add_rev]
      calc x + y + (-x + -x) = y + -x + (x + -x) := by ac_rfl
        _ = y + -x := by rw [f_add_neg, f_add_zero]
    have h2r : (2 : R) * (y - (x + y) / (2 : R)) = y - x := by
      rw [f_left_distrib_sub, hhalf_eq, f_two_mul y]
      repeat rw [f_sub_eq]
      rw [f_neg_add_rev]
      calc y + y + (-x + -y) = y + -x + (y + -y) := by ac_rfl
        _ = y + -x := by rw [f_add_neg, f_add_zero]
    have hinv2 : (0 : R) ≤ (1 : R) / (2 : R) := by
      have hq : (0 : Q) ≤ (1 : Q) / (2 : Q) := (Q_half_pos Q_zero_lt_one).1
      have hr := R_ofQ_le_iff.mpr hq
      have hhalf : R.ofQ ((1 : Q) / (2 : Q)) = (1 : R) / (2 : R) := by
        apply f_mul_right_cancel h2ne
        rw [f_div_mul_cancel 1 2 h2ne]
        have h2q : R.ofQ (2 : Q) = (2 : R) := by rw [f_two_eq, f_two_eq, R_ofQ_add]; rfl
        rw [← h2q, ← R_ofQ_mul, f_div_mul_cancel 1 2 Q_zero_lt_two.2.symm]; rfl
      rw [hhalf] at hr; exact hr
    have hl : x ≤ (x + y) / (2 : R) := by
      rw [← R_sub_nonneg_iff]
      have hmul := R_mul_nonneg hinv2 (R_sub_nonneg_iff.mpr hxy)
      have heq : (1 : R) / (2 : R) * (y - x) = (x + y) / (2 : R) - x := by
        apply f_mul_left_cancel h2ne
        rw [h2l, ← f_mul_assoc, f_mul_comm (2 : R), f_div_mul_cancel 1 2 h2ne, f_one_mul]
      rw [heq] at hmul; exact hmul
    have hr' : (x + y) / (2 : R) ≤ y := by
      rw [← R_sub_nonneg_iff]
      have hmul := R_mul_nonneg hinv2 (R_sub_nonneg_iff.mpr hxy)
      have heq : (1 : R) / (2 : R) * (y - x) = y - (x + y) / (2 : R) := by
        apply f_mul_left_cancel h2ne
        rw [h2r, ← f_mul_assoc, f_mul_comm (2 : R), f_div_mul_cancel 1 2 h2ne, f_one_mul]
      rw [heq] at hmul; exact hmul
    exact ⟨hl, hr', h2l, h2r⟩
  have hinv : ∀ n : Nat,
      a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b ∧ f (l n) ≤ 0 ∧ (0 : R) ≤ f (r n) ∧
      (r n - l n) * R.ofQ (Q.ofInt ((2 ^ n : Nat) : Int)) = b - a := by
    intro n
    induction n with
    | zero =>
      refine ⟨R_le_refl a, hab, R_le_refl b, hfa, hfb, ?_⟩
      show (b - a) * R.ofQ (Q.ofInt 1) = b - a
      have : R.ofQ (Q.ofInt 1) = 1 := rfl
      rw [this, f_mul_one]
    | succ k ih =>
      rcases ih with ⟨ha, hlr, hb, hfl, hfr, hlen⟩
      obtain ⟨hml, hmr, h2l, h2r⟩ := hmid_bounds (l k) (r k) hlr
      by_cases hm : f ((l k + r k) / 2) ≤ 0
      · have hstep : bisect (k + 1) = ((l k + r k) / 2, r k) := by
          dsimp only [bisect]; exact ite_eq_left_iff.mpr (fun hn => absurd hm hn)
        have hl' : l (k + 1) = (l k + r k) / 2 := by rw [show l (k + 1) = (bisect (k + 1)).1 from rfl, hstep]
        have hr' : r (k + 1) = r k := by rw [show r (k + 1) = (bisect (k + 1)).2 from rfl, hstep]
        rw [hl', hr']
        refine ⟨R_le_trans ha hml, hmr, hb, hm, hfr, ?_⟩
        rw [R_ofNat_pow2_eq k]
        calc (r k - (l k + r k) / 2) * (2 * R.ofQ (Q.ofInt ((2 ^ k : Nat) : Int)))
            = (2 * (r k - (l k + r k) / 2)) * R.ofQ (Q.ofInt ((2 ^ k : Nat) : Int)) := by ac_rfl
          _ = (r k - l k) * R.ofQ (Q.ofInt ((2 ^ k : Nat) : Int)) := by rw [h2r]
          _ = b - a := hlen
      · have hstep : bisect (k + 1) = (l k, (l k + r k) / 2) := by
          dsimp only [bisect]; exact ite_eq_right_iff.mpr (fun hp => absurd hp hm)
        have hl' : l (k + 1) = l k := by rw [show l (k + 1) = (bisect (k + 1)).1 from rfl, hstep]
        have hr' : r (k + 1) = (l k + r k) / 2 := by rw [show r (k + 1) = (bisect (k + 1)).2 from rfl, hstep]
        rw [hl', hr']
        have hfm : (0 : R) ≤ f ((l k + r k) / 2) := (R_lt_of_not_le hm).1
        refine ⟨ha, hml, R_le_trans hmr hb, hfl, hfm, ?_⟩
        rw [R_ofNat_pow2_eq k]
        calc ((l k + r k) / 2 - l k) * (2 * R.ofQ (Q.ofInt ((2 ^ k : Nat) : Int)))
            = (2 * ((l k + r k) / 2 - l k)) * R.ofQ (Q.ofInt ((2 ^ k : Nat) : Int)) := by ac_rfl
          _ = (r k - l k) * R.ofQ (Q.ofInt ((2 ^ k : Nat) : Int)) := by rw [h2l]
          _ = b - a := hlen
  have hmono : ∀ m n : Nat, m ≤ n → l m ≤ l n ∧ r n ≤ r m := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; exact ⟨R_le_refl _, R_le_refl _⟩
    | succ k ih =>
      by_cases hk : m ≤ k
      · obtain ⟨hlk, hrk⟩ := ih hk
        obtain ⟨_, hlr, _, _, _, _⟩ := hinv k
        obtain ⟨hml, hmr, _, _⟩ := hmid_bounds (l k) (r k) hlr
        have hstep : l k ≤ l (k + 1) ∧ r (k + 1) ≤ r k := by
          by_cases hm : f ((l k + r k) / 2) ≤ 0
          · simp only [l, r, bisect, hm, ↓reduceIte]; exact ⟨hml, R_le_refl _⟩
          · simp only [l, r, bisect, hm, ↓reduceIte]; exact ⟨R_le_refl _, hmr⟩
        exact ⟨R_le_trans hlk hstep.1, R_le_trans hstep.2 hrk⟩
      · have : m = k + 1 := by omega
        subst this; exact ⟨R_le_refl _, R_le_refl _⟩
  -- Pick rational approximations q n within 1 / (n + 1) of l n:
  let eps : Nat → Q := fun n => (1 : Q) / Q.ofInt ((n + 1 : Nat) : Int)
  have heps_pos : ∀ n : Nat, (0 : Q) < eps n := fun n =>
    Q_div_pos Q_zero_lt_one (Q_ofNat_pos (Nat.succ_pos n))
  let q : Nat → Q := fun n => Classical.choose (R_dense_Q (l n) (eps n) (heps_pos n))
  have hq_spec : ∀ n : Nat, l n - R.ofQ (eps n) ≤ R.ofQ (q n) ∧ R.ofQ (q n) ≤ l n + R.ofQ (eps n) :=
    fun n => Classical.choose_spec (R_dense_Q (l n) (eps n) (heps_pos n))
  -- Prove q is Cauchy:
  have hq_cauchy : IsCauchy q := by
    intro ε hε
    have hε4 : (0 : Q) < ε / ((2 : Q) * (2 : Q)) := Q_div_pos hε (Q_mul_pos Q_zero_lt_two Q_zero_lt_two)
    obtain ⟨N1, hN1⟩ := Q_arch ((1 : Q) / (ε / ((2 : Q) * (2 : Q))))
    obtain ⟨N2, hN2⟩ := R_div_two_pow_small (b - a) (R_sub_nonneg_iff.mpr hab) (ε / ((2 : Q) * (2 : Q))) hε4
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heps_lt : ∀ k : Nat, max N1 N2 ≤ k → eps k < ε / ((2 : Q) * (2 : Q)) := fun k hk => by
      have hk1 : N1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
      have hQ1 : (1 : Q) / (ε / ((2 : Q) * (2 : Q))) < Q.ofInt ((k + 1 : Nat) : Int) := by
        have hle : Q.ofInt (N1 : Int) ≤ Q.ofInt ((k + 1 : Nat) : Int) := by
          show Q.leRaw ⟨(N1 : Int), 1, Nat.zero_lt_one⟩ ⟨((k + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
          unfold Q.leRaw; simp only; omega
        exact ⟨Q_le_trans hN1.1 hle, fun heq => Q_not_le_of_lt hN1 (heq ▸ hle)⟩
      have hposk : (0 : Q) < Q.ofInt ((k + 1 : Nat) : Int) := Q_ofNat_pos (Nat.succ_pos k)
      have hmul := Q_mul_lt_mul_of_pos_left hQ1 (Q_div_pos hε4 hposk)
      have hl : (ε / (2 * 2)) / Q.ofInt ((k + 1 : Nat) : Int) * ((1 : Q) / (ε / (2 * 2))) = eps k := by
        show (ε / (2 * 2)) * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) * (1 * Field.inv (ε / (2 * 2)))
           = 1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int))
        calc (ε / (2 * 2)) * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) * (1 * Field.inv (ε / (2 * 2)))
            = ((ε / (2 * 2)) * Field.inv (ε / (2 * 2))) * (1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int))) := by ac_rfl
          _ = 1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) := by rw [f_mul_inv_cancel _ hε4.2.symm, f_one_mul]
      have hr : (ε / (2 * 2)) / Q.ofInt ((k + 1 : Nat) : Int) * Q.ofInt ((k + 1 : Nat) : Int) = ε / (2 * 2) :=
        f_div_mul_cancel _ _ hposk.2.symm
      rw [hl, hr] at hmul; exact hmul
    have hdiff_l : ∀ i j : Nat, max N1 N2 ≤ i → i ≤ j → l j - l i ≤ R.ofQ (ε / ((2 : Q) * (2 : Q))) := fun i j hi hij => by
      have hi2 : N2 ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
      have h1 : l j ≤ r i := R_le_trans (hinv j).2.1 (hmono i j hij).2
      have h2 : l j - l i ≤ r i - l i := R_add_le_add_right h1 (-l i)
      have h3 : r i - l i ≤ R.ofQ (ε / ((2 : Q) * (2 : Q))) := by
        have hpow_le := hN2 i hi2
        rw [← (hinv i).2.2.2.2.2] at hpow_le
        have hpos2 : (0 : R) ≤ R.ofQ (Field.inv (Q.ofInt ((2 ^ i : Nat) : Int))) :=
          R_ofQ_le_iff.mpr (Q_inv_pos (Q_ofNat_pos (Nat.pow_pos (Nat.succ_pos 1)))).1
        have hmul := R_mul_le_mul_of_nonneg_right hpow_le hpos2
        have h2i_ne : Q.ofInt ((2 ^ i : Nat) : Int) ≠ 0 := (Q_ofNat_pos (Nat.pow_pos (Nat.succ_pos 1))).2.symm
        have hl : (r i - l i) * R.ofQ (Q.ofInt ((2 ^ i : Nat) : Int)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ i : Nat) : Int)))
            = r i - l i := by
          rw [f_mul_assoc, ← R_ofQ_mul, f_mul_inv_cancel _ h2i_ne, R_ofQ_one, f_mul_one]
        have hr : R.ofQ (Q.ofInt ((2 ^ i : Nat) : Int)) * R.ofQ (ε / (2 * 2)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ i : Nat) : Int)))
            = R.ofQ (ε / (2 * 2)) := by
          calc R.ofQ (Q.ofInt ((2 ^ i : Nat) : Int)) * R.ofQ (ε / (2 * 2)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ i : Nat) : Int)))
              = (R.ofQ (Q.ofInt ((2 ^ i : Nat) : Int)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ i : Nat) : Int)))) * R.ofQ (ε / (2 * 2)) := by ac_rfl
            _ = R.ofQ (ε / (2 * 2)) := by rw [← R_ofQ_mul, f_mul_inv_cancel _ h2i_ne, R_ofQ_one, f_one_mul]
        rw [hl, hr] at hmul; exact hmul
      exact R_le_trans h2 h3
    -- Bound |q m - q n| ≤ (3/4) ε < ε:
    have hbound : ∀ i j : Nat, max N1 N2 ≤ i → max N1 N2 ≤ j → i ≤ j →
        Q.abs (q i - q j) < ε := fun i j hi hj hij => by
      have hi1 := hq_spec i
      have hj1 := hq_spec j
      have hli_le : l i ≤ l j := (hmono i j hij).1
      have hlj_diff : l j - l i ≤ R.ofQ (ε / (2 * 2)) := hdiff_l i j hi hij
      have h1 : R.ofQ (q i - q j) ≤ R.ofQ (eps i + eps j) := by
        rw [R_ofQ_sub, R_ofQ_add]
        have hu1 := hi1.2
        have hu2 : -R.ofQ (q j) ≤ -(l j - R.ofQ (eps j)) := R_neg_le_neg hj1.1
        have hsum := R_add_le_add hu1 hu2
        have hr : l i + R.ofQ (eps i) + -(l j - R.ofQ (eps j)) = (l i - l j) + (R.ofQ (eps i) + R.ofQ (eps j)) := by
          repeat rw [f_sub_eq]
          rw [f_neg_add_rev, f_neg_neg]; ac_rfl
        rw [← f_sub_eq, hr] at hsum
        have hneg : l i - l j ≤ 0 := by
          have := R_neg_le_neg (R_sub_nonneg_iff.mpr hli_le)
          rw [f_neg_zero, f_sub_eq, f_neg_add_rev, f_neg_neg, f_add_comm, ← f_sub_eq] at this; exact this
        have hsum2 := R_add_le_add_right hneg (R.ofQ (eps i) + R.ofQ (eps j))
        rw [f_zero_add] at hsum2
        exact R_le_trans hsum hsum2
      have h2 : R.ofQ (q j - q i) ≤ R.ofQ (ε / (2 * 2) + eps i + eps j) := by
        rw [R_ofQ_sub, R_ofQ_add, R_ofQ_add]
        have hu1 := hj1.2
        have hu2 : -R.ofQ (q i) ≤ -(l i - R.ofQ (eps i)) := R_neg_le_neg hi1.1
        have hsum := R_add_le_add hu1 hu2
        have hr : l j + R.ofQ (eps j) + -(l i - R.ofQ (eps i)) = (l j - l i) + R.ofQ (eps i) + R.ofQ (eps j) := by
          repeat rw [f_sub_eq]
          rw [f_neg_add_rev, f_neg_neg]; ac_rfl
        rw [← f_sub_eq, hr] at hsum
        have hsum2 := R_add_le_add_right (R_add_le_add_right hlj_diff (R.ofQ (eps i))) (R.ofQ (eps j))
        exact R_le_trans hsum hsum2
      have hq1 : q i - q j ≤ eps i + eps j := R_ofQ_le_iff.mp h1
      have hq2 : q j - q i ≤ ε / (2 * 2) + eps i + eps j := R_ofQ_le_iff.mp h2
      have he3 : ε / (2 * 2) + eps i + eps j < ε := by
        have hi_lt := heps_lt i hi
        have hj_lt := heps_lt j hj
        have h34 : ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2) < ε := by
          have h4_eq : ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2) = ε := by
            have h12 : ε / (2 * 2) + ε / (2 * 2) = ε / 2 := by
              have h2neQ : (2 : Q) ≠ 0 := Q_zero_lt_two.2.symm
              apply f_mul_right_cancel h2neQ
              rw [f_div_mul_cancel _ _ h2neQ, f_right_distrib]
              have hq' : ε / (2 * 2) * 2 = ε / 2 := by
                apply f_mul_right_cancel h2neQ
                rw [f_div_mul_cancel _ _ h2neQ, f_mul_assoc, f_div_mul_cancel _ _ (f_mul_ne_zero h2neQ h2neQ)]
              rw [hq', Q_half_add_half]
            calc ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2)
                = (ε / (2 * 2) + ε / (2 * 2)) + (ε / (2 * 2) + ε / (2 * 2)) := by ac_rfl
              _ = ε / 2 + ε / 2 := by rw [h12]
              _ = ε := Q_half_add_half ε
          have hstep := Q_add_lt_add_of_le_of_lt (Q_le_refl (ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2))) hε4
          rw [f_add_zero, h4_eq] at hstep; exact hstep
        have hsum_le : ε / (2 * 2) + eps i + eps j ≤ ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2) :=
          Q_add_le_add (Q_add_le_add (Q_le_refl _) hi_lt.1) hj_lt.1
        exact ⟨Q_le_trans hsum_le h34.1, fun heq =>
          Q_not_le_of_lt h34 (Eq.subst (motive := fun x => x ≤ ε / (2 * 2) + ε / (2 * 2) + ε / (2 * 2)) heq hsum_le)⟩
      have hlt_upper : q i - q j < ε := by
        have hle' : eps i + eps j ≤ ε / (2 * 2) + eps i + eps j := by
          have := Q_add_le_add_right hε4.1 (eps i + eps j)
          rw [f_zero_add, ← f_add_assoc] at this; exact this
        have hle2 := Q_le_trans hq1 hle'
        exact ⟨Q_le_trans hle2 he3.1, fun heq => Q_not_le_of_lt he3 (heq ▸ hle2)⟩
      have hlt_lower : -ε < q i - q j := by
        have hlt2 : q j - q i < ε := ⟨Q_le_trans hq2 he3.1, fun heq => Q_not_le_of_lt he3 (heq ▸ hq2)⟩
        have hneg := Q_neg_lt_neg hlt2
        have hsw : -(q j - q i) = q i - q j := by
          repeat rw [f_sub_eq]
          rw [f_neg_add_rev, f_neg_neg, f_add_comm]
        rw [hsw] at hneg; exact hneg
      exact Q_abs_lt_iff.mpr ⟨hlt_lower, hlt_upper⟩
    by_cases hmn : m ≤ n
    · exact hbound m n hm hn hmn
    · rw [Q_abs_sub_comm]; exact hbound n m hn hm (by omega)
  let c : R := Quotient.mk RSetoid ⟨q, hq_cauchy⟩
  -- Prove ∀ n, l n ≤ c ∧ c ≤ r n:
  have hc_in : ∀ n : Nat, l n ≤ c ∧ c ≤ r n := by
    intro n
    constructor
    · apply R_le_of_forall_pos_Q
      intro ε hε
      obtain ⟨N1, hN1⟩ := Q_arch ((1 : Q) / (ε / 2))
      -- By Cauchy of q, pick k ≥ max n N1 such that |c - q k| ≤ ε/2:
      obtain ⟨N2, hN2⟩ := hq_cauchy (ε / 2) (Q_half_pos hε)
      let k := max n (max N1 N2)
      have hkn : n ≤ k := Nat.le_max_left _ _
      have hk1 : N1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hk2 : N2 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have heps_le : eps k ≤ ε / 2 := by
        have hposk : (0 : Q) < Q.ofInt ((k + 1 : Nat) : Int) := Q_ofNat_pos (Nat.succ_pos k)
        have hQ1 : (1 : Q) / (ε / 2) ≤ Q.ofInt ((k + 1 : Nat) : Int) := by
          have hle : Q.ofInt (N1 : Int) ≤ Q.ofInt ((k + 1 : Nat) : Int) := by
            show Q.leRaw ⟨(N1 : Int), 1, Nat.zero_lt_one⟩ ⟨((k + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
            unfold Q.leRaw; simp only; omega
          exact Q_le_trans hN1.1 hle
        have hmul := Q_mul_le_mul_of_nonneg_left hQ1 (Q_div_pos (Q_half_pos hε) hposk).1
        have hl : (ε / 2) / Q.ofInt ((k + 1 : Nat) : Int) * ((1 : Q) / (ε / 2)) = eps k := by
          show (ε / 2) * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) * (1 * Field.inv (ε / 2))
             = 1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int))
          calc (ε / 2) * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) * (1 * Field.inv (ε / 2))
              = ((ε / 2) * Field.inv (ε / 2)) * (1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int))) := by ac_rfl
            _ = 1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) := by rw [f_mul_inv_cancel _ (Q_half_pos hε).2.symm, f_one_mul]
        have hr : (ε / 2) / Q.ofInt ((k + 1 : Nat) : Int) * Q.ofInt ((k + 1 : Nat) : Int) = ε / 2 :=
          f_div_mul_cancel _ _ hposk.2.symm
        rw [hl, hr] at hmul; exact hmul
      have hqk_le_c : R.ofQ (q k) ≤ c + R.ofQ (ε / 2) := by
        change R.nonneg ((c + R.ofQ (ε / 2)) - R.ofQ (q k))
        intro δ hδ
        refine ⟨N2, fun m hm => ?_⟩
        have hd := (Q_abs_lt_iff.mp (hN2 k m hk2 hm)).2.1
        show -δ ≤ (q m + ε / 2) + -q k
        have hr : (q m + ε / 2) + -q k = ε / 2 - (q k - q m) := by
          repeat rw [f_sub_eq]
          rw [f_neg_add_rev, f_neg_neg]; ac_rfl
        rw [hr]
        exact Q_le_trans (by have := Q_neg_le_neg hδ.1; rw [f_neg_zero] at this; exact this)
                         (Q_sub_nonneg_iff.mpr hd)
      have hln_le_qk : l n ≤ R.ofQ (q k) + R.ofQ (ε / 2) := by
        have h1 := R_le_trans (hmono n k hkn).1 (by
          have := R_add_le_add_right (hq_spec k).1 (R.ofQ (eps k))
          rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero] at this; exact this)
        exact R_le_trans h1 (R_add_le_add (R_le_refl _) (R_ofQ_le_iff.mpr heps_le))
      have hsum := R_le_trans hln_le_qk (R_add_le_add_right hqk_le_c (R.ofQ (ε / 2)))
      rw [f_add_assoc, ← R_ofQ_add, Q_half_add_half] at hsum; exact hsum
    · apply R_le_of_forall_pos_Q
      intro ε hε
      obtain ⟨N1, hN1⟩ := Q_arch ((1 : Q) / (ε / 2))
      obtain ⟨N2, hN2⟩ := hq_cauchy (ε / 2) (Q_half_pos hε)
      let k := max n (max N1 N2)
      have hkn : n ≤ k := Nat.le_max_left _ _
      have hk1 : N1 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hk2 : N2 ≤ k := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have heps_le : eps k ≤ ε / 2 := by
        have hposk : (0 : Q) < Q.ofInt ((k + 1 : Nat) : Int) := Q_ofNat_pos (Nat.succ_pos k)
        have hQ1 : (1 : Q) / (ε / 2) ≤ Q.ofInt ((k + 1 : Nat) : Int) := by
          have hle : Q.ofInt (N1 : Int) ≤ Q.ofInt ((k + 1 : Nat) : Int) := by
            show Q.leRaw ⟨(N1 : Int), 1, Nat.zero_lt_one⟩ ⟨((k + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
            unfold Q.leRaw; simp only; omega
          exact Q_le_trans hN1.1 hle
        have hmul := Q_mul_le_mul_of_nonneg_left hQ1 (Q_div_pos (Q_half_pos hε) hposk).1
        have hl : (ε / 2) / Q.ofInt ((k + 1 : Nat) : Int) * ((1 : Q) / (ε / 2)) = eps k := by
          show (ε / 2) * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) * (1 * Field.inv (ε / 2))
             = 1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int))
          calc (ε / 2) * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) * (1 * Field.inv (ε / 2))
              = ((ε / 2) * Field.inv (ε / 2)) * (1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int))) := by ac_rfl
            _ = 1 * Field.inv (Q.ofInt ((k + 1 : Nat) : Int)) := by rw [f_mul_inv_cancel _ (Q_half_pos hε).2.symm, f_one_mul]
        have hr : (ε / 2) / Q.ofInt ((k + 1 : Nat) : Int) * Q.ofInt ((k + 1 : Nat) : Int) = ε / 2 :=
          f_div_mul_cancel _ _ hposk.2.symm
        rw [hl, hr] at hmul; exact hmul
      have hc_le_qk : c ≤ R.ofQ (q k) + R.ofQ (ε / 2) := by
        change R.nonneg ((R.ofQ (q k) + R.ofQ (ε / 2)) - c)
        intro δ hδ
        refine ⟨N2, fun m hm => ?_⟩
        have hd := (Q_abs_lt_iff.mp (hN2 m k hm hk2)).2.1
        show -δ ≤ (q k + ε / 2) + -q m
        have hr : (q k + ε / 2) + -q m = ε / 2 - (q m - q k) := by
          repeat rw [f_sub_eq]
          rw [f_neg_add_rev, f_neg_neg]; ac_rfl
        rw [hr]
        exact Q_le_trans (by have := Q_neg_le_neg hδ.1; rw [f_neg_zero] at this; exact this)
                         (Q_sub_nonneg_iff.mpr hd)
      have hqk_le_rn : R.ofQ (q k) ≤ r n + R.ofQ (ε / 2) := by
        have h1 := R_le_trans (hq_spec k).2 (R_add_le_add (R_le_trans (hinv k).2.1 (hmono n k hkn).2) (R_ofQ_le_iff.mpr heps_le))
        exact h1
      have hsum := R_le_trans hc_le_qk (R_add_le_add_right hqk_le_rn (R.ofQ (ε / 2)))
      rw [f_add_assoc, ← R_ofQ_add, Q_half_add_half] at hsum; exact hsum
  -- Now prove a ≤ c ≤ b and f c = 0:
  have hac : a ≤ c := (hc_in 0).1
  have hcb : c ≤ b := (hc_in 0).2
  have hfc_le : f c ≤ 0 := by
    apply R_le_of_forall_pos_Q
    intro ε hε
    rw [f_zero_add]
    obtain ⟨N, hN⟩ := R_div_two_pow_small (M * (b - a)) (R_mul_nonneg hM (R_sub_nonneg_iff.mpr hab)) ε hε
    have h1 := (hlip (l N) c (hinv N).1 (hc_in N).1 hcb).2
    have h2 : f c ≤ f (l N) + M * (c - l N) := by
      have := R_add_le_add_right h1 (f (l N))
      rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero, f_add_comm] at this; exact this
    have h3 : f (l N) + M * (c - l N) ≤ M * (r N - l N) := by
      have hcl : c - l N ≤ r N - l N := R_add_le_add_right (hc_in N).2 (-l N)
      have hm := R_mul_le_mul_of_nonneg_left hcl hM
      have hadd := R_add_le_add (hinv N).2.2.2.1 hm
      rw [f_zero_add] at hadd; exact hadd
    have h4 : M * (r N - l N) ≤ R.ofQ ε := by
      have hpow := hN N (Nat.le_refl N)
      rw [← (hinv N).2.2.2.2.2] at hpow
      have hpos2 : (0 : R) ≤ R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int))) :=
        R_ofQ_le_iff.mpr (Q_inv_pos (Q_ofNat_pos (Nat.pow_pos (Nat.succ_pos 1)))).1
      have h2n_ne : Q.ofInt ((2 ^ N : Nat) : Int) ≠ 0 := (Q_ofNat_pos (Nat.pow_pos (Nat.succ_pos 1))).2.symm
      have hmul := R_mul_le_mul_of_nonneg_right hpow hpos2
      have hl : M * ((r N - l N) * R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int))) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))
          = M * (r N - l N) := by
        calc M * ((r N - l N) * R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int))) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))
            = (M * (r N - l N)) * (R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))) := by ac_rfl
          _ = M * (r N - l N) := by rw [← R_ofQ_mul, f_mul_inv_cancel _ h2n_ne, R_ofQ_one, f_mul_one]
      have hr : R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ ε * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int))) = R.ofQ ε := by
        calc R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ ε * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))
            = (R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))) * R.ofQ ε := by ac_rfl
          _ = R.ofQ ε := by rw [← R_ofQ_mul, f_mul_inv_cancel _ h2n_ne, R_ofQ_one, f_one_mul]
      rw [hl, hr] at hmul; exact hmul
    exact R_le_trans h2 (R_le_trans h3 h4)
  have hfc_ge : (0 : R) ≤ f c := by
    apply R_le_of_forall_pos_Q
    intro ε hε
    obtain ⟨N, hN⟩ := R_div_two_pow_small (M * (b - a)) (R_mul_nonneg hM (R_sub_nonneg_iff.mpr hab)) ε hε
    have h1 := (hlip c (r N) hac (hc_in N).2 (hinv N).2.2.1).2
    -- f (r N) - f c ≤ M * (r N - c) => f (r N) ≤ f c + M * (r N - c) ≤ f c + R.ofQ ε!
    have h2 : f (r N) ≤ f c + M * (r N - c) := by
      have := R_add_le_add_right h1 (f c)
      rw [f_sub_eq, f_add_assoc, f_neg_add, f_add_zero, f_add_comm] at this; exact this
    have h3 : M * (r N - c) ≤ M * (r N - l N) := by
      have hrc : r N - c ≤ r N - l N := by
        rw [f_sub_eq, f_sub_eq, f_add_comm (r N), f_add_comm (r N)]
        exact R_add_le_add_right (R_neg_le_neg (hc_in N).1) (r N)
      exact R_mul_le_mul_of_nonneg_left hrc hM
    have h4 : M * (r N - l N) ≤ R.ofQ ε := by
      have hpow := hN N (Nat.le_refl N)
      rw [← (hinv N).2.2.2.2.2] at hpow
      have hpos2 : (0 : R) ≤ R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int))) :=
        R_ofQ_le_iff.mpr (Q_inv_pos (Q_ofNat_pos (Nat.pow_pos (Nat.succ_pos 1)))).1
      have h2n_ne : Q.ofInt ((2 ^ N : Nat) : Int) ≠ 0 := (Q_ofNat_pos (Nat.pow_pos (Nat.succ_pos 1))).2.symm
      have hmul := R_mul_le_mul_of_nonneg_right hpow hpos2
      have hl : M * ((r N - l N) * R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int))) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))
          = M * (r N - l N) := by
        calc M * ((r N - l N) * R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int))) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))
            = (M * (r N - l N)) * (R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))) := by ac_rfl
          _ = M * (r N - l N) := by rw [← R_ofQ_mul, f_mul_inv_cancel _ h2n_ne, R_ofQ_one, f_mul_one]
      have hr : R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ ε * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int))) = R.ofQ ε := by
        calc R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ ε * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))
            = (R.ofQ (Q.ofInt ((2 ^ N : Nat) : Int)) * R.ofQ (Field.inv (Q.ofInt ((2 ^ N : Nat) : Int)))) * R.ofQ ε := by ac_rfl
          _ = R.ofQ ε := by rw [← R_ofQ_mul, f_mul_inv_cancel _ h2n_ne, R_ofQ_one, f_one_mul]
      rw [hl, hr] at hmul; exact hmul
    exact R_le_trans (hinv N).2.2.2.2.1 (R_le_trans h2 (R_add_le_add (R_le_refl _) (R_le_trans h3 h4)))
  exact ⟨c, hac, hcb, R_le_antisymm hfc_le hfc_ge⟩

/-- Every non-negative real number has a non-negative square root. -/
theorem R_has_sqrt {a : R} (ha : (0 : R) ≤ a) : ∃ r : R, (0 : R) ≤ r ∧ r * r = a := by
  have hb0 : (0 : R) ≤ a + 1 := R_add_le_add ha R_zero_lt_one.1
  have hM : (0 : R) ≤ (2 : R) * (a + 1) := R_mul_nonneg R_zero_lt_two.1 hb0
  have hfa : (0 : R) * 0 - a ≤ 0 := by
    rw [f_zero_mul, f_sub_eq, f_zero_add]
    have := R_neg_le_neg ha; rw [f_neg_zero] at this; exact this
  have hfb : (0 : R) ≤ (a + 1) * (a + 1) - a := by
    have heq : (a + 1) * (a + 1) - a = a * a + a + 1 := by
      rw [f_left_distrib, f_right_distrib, f_right_distrib, f_one_mul, f_mul_one, f_sub_eq]
      calc a * a + a + (a + 1) + -a = (a * a + a + 1) + (a + -a) := by ac_rfl
        _ = a * a + a + 1 := by rw [f_add_neg, f_add_zero]
    rw [heq]; exact R_add_le_add (R_add_le_add (R_sq_nonneg a) ha) R_zero_lt_one.1
  obtain ⟨c, hc0, _, hfc⟩ := R_bisection_ivt (fun x => x * x - a) 0 (a + 1) ((2 : R) * (a + 1)) hb0 hM hfa hfb (fun x y hx0 hxy hyb => by
    have hdiff : (y * y - a) - (x * x - a) = (y + x) * (y - x) := by
      rw [f_left_distrib_sub, f_right_distrib, f_right_distrib]
      repeat rw [f_sub_eq]
      rw [f_neg_add_rev, f_neg_neg, f_mul_comm x y]
      calc y * y + -a + (-(x * x) + a) = (y * y + -(x * x)) + (-a + a) := by ac_rfl
        _ = y * y + -(x * x) := by rw [f_neg_add, f_add_zero]
        _ = y * y + -(x * x) + (y * x + -(y * x)) := by rw [f_add_neg, f_add_zero]
        _ = y * y + y * x + -(y * x + x * x) := by rw [f_neg_add_rev]; ac_rfl
    rw [hdiff]
    have hsum_nn : (0 : R) ≤ y + x := R_add_le_add (R_le_trans hx0 hxy) hx0
    have hsum_le : y + x ≤ (2 : R) * (a + 1) := by
      rw [f_two_mul]; exact R_add_le_add hyb (R_le_trans hxy hyb)
    have hdy : (0 : R) ≤ y - x := R_sub_nonneg_iff.mpr hxy
    refine ⟨?_, R_mul_le_mul_of_nonneg_right hsum_le hdy⟩
    have h1 : (0 : R) ≤ (y + x) * (y - x) := R_mul_nonneg hsum_nn hdy
    have h2 : -((2 : R) * (a + 1) * (y - x)) ≤ (0 : R) := by
      have := R_neg_le_neg (R_mul_nonneg hM hdy); rw [f_neg_zero] at this; exact this
    exact R_le_trans h2 h1)
  exact ⟨c, hc0, f_sub_eq_zero.mp hfc⟩

/-- Every real number has a real cube root. -/
theorem R_has_cbrt (a : R) : ∃ r : R, r * r * r = a := by
  have hpos : ∀ t : R, (0 : R) ≤ t → ∃ r : R, r * r * r = t := fun t ht => by
    have hb0 : (0 : R) ≤ t + 1 := R_add_le_add ht R_zero_lt_one.1
    have hM : (0 : R) ≤ (3 : R) * ((t + 1) * (t + 1)) := R_mul_nonneg R_zero_lt_three.1 (R_sq_nonneg _)
    have hfa : (0 : R) * 0 * 0 - t ≤ 0 := by
      rw [f_zero_mul, f_zero_mul, f_sub_eq, f_zero_add]
      have := R_neg_le_neg ht; rw [f_neg_zero] at this; exact this
    have hfb : (0 : R) ≤ (t + 1) * (t + 1) * (t + 1) - t := by
      have hge1 : (1 : R) ≤ t + 1 := by
        have := R_add_le_add_right ht 1; rw [f_zero_add] at this; exact this
      have hsq : (1 : R) ≤ (t + 1) * (t + 1) := by
        have := R_mul_le_mul_of_nonneg_left hge1 hb0
        rw [f_mul_one] at this; exact R_le_trans hge1 this
      have hcu : t + 1 ≤ (t + 1) * (t + 1) * (t + 1) := by
        have := R_mul_le_mul_of_nonneg_left hsq hb0
        rw [f_mul_one, ← f_mul_assoc] at this; exact this
      have hsub : (0 : R) ≤ (t + 1) * (t + 1) * (t + 1) - (t + 1) := R_sub_nonneg_iff.mpr hcu
      have heq : (t + 1) * (t + 1) * (t + 1) - t = ((t + 1) * (t + 1) * (t + 1) - (t + 1)) + 1 := by
        repeat rw [f_sub_eq]
        rw [f_neg_add_rev]
        calc (t + 1) * (t + 1) * (t + 1) + -t
            = (t + 1) * (t + 1) * (t + 1) + -t + (-1 + 1) := by rw [f_neg_add, f_add_zero]
          _ = (t + 1) * (t + 1) * (t + 1) + (-t + -1) + 1 := by ac_rfl
      rw [heq]; exact R_add_le_add hsub R_zero_lt_one.1
    obtain ⟨c, _, _, hfc⟩ := R_bisection_ivt (fun x => x * x * x - t) 0 (t + 1) ((3 : R) * ((t + 1) * (t + 1))) hb0 hM hfa hfb (fun x y hx0 hxy hyb => by
      have hdiff : (y * y * y - t) - (x * x * x - t) = (y * y + y * x + x * x) * (y - x) := by
        rw [f_left_distrib_sub, f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
        repeat rw [f_sub_eq]
        rw [f_neg_add_rev, f_neg_neg]
        have s1 : y * y * x = y * x * y := by ac_rfl
        have s2 : y * x * x = x * x * y := by ac_rfl
        rw [s1, s2]
        calc y * y * y + -t + (-(x * x * x) + t)
            = (y * y * y + -(x * x * x)) + (-t + t) := by ac_rfl
          _ = y * y * y + -(x * x * x) := by rw [f_neg_add, f_add_zero]
          _ = y * y * y + -(x * x * x) + (y * x * y + -(y * x * y)) + (x * x * y + -(x * x * y)) := by
              rw [f_add_neg, f_add_neg, f_add_zero, f_add_zero]
          _ = y * y * y + y * x * y + x * x * y + -(y * x * y + x * x * y + x * x * x) := by
              repeat rw [f_neg_add_rev]
              ac_rfl
      rw [hdiff]
      have hy0 : (0 : R) ≤ y := R_le_trans hx0 hxy
      have hxb : x ≤ t + 1 := R_le_trans hxy hyb
      have hq_nn : (0 : R) ≤ y * y + y * x + x * x :=
        R_add_le_add (R_add_le_add (R_sq_nonneg y) (R_mul_nonneg hy0 hx0)) (R_sq_nonneg x)
      have hq_le : y * y + y * x + x * x ≤ (3 : R) * ((t + 1) * (t + 1)) := by
        have h1 : y * y ≤ (t + 1) * (t + 1) := R_le_trans (R_mul_le_mul_of_nonneg_left hyb hy0) (R_mul_le_mul_of_nonneg_right hyb hb0)
        have h2 : y * x ≤ (t + 1) * (t + 1) := R_le_trans (R_mul_le_mul_of_nonneg_left hxb hy0) (R_mul_le_mul_of_nonneg_right hyb hb0)
        have h3 : x * x ≤ (t + 1) * (t + 1) := R_le_trans (R_mul_le_mul_of_nonneg_left hxb hx0) (R_mul_le_mul_of_nonneg_right hxb hb0)
        have h3m : (3 : R) * ((t + 1) * (t + 1)) = (t + 1) * (t + 1) + (t + 1) * (t + 1) + (t + 1) * (t + 1) := by
          rw [f_three_eq, f_right_distrib, f_right_distrib, f_one_mul]
        rw [h3m]; exact R_add_le_add (R_add_le_add h1 h2) h3
      have hdy : (0 : R) ≤ y - x := R_sub_nonneg_iff.mpr hxy
      refine ⟨?_, R_mul_le_mul_of_nonneg_right hq_le hdy⟩
      exact R_le_trans (by have := R_neg_le_neg (R_mul_nonneg hM hdy); rw [f_neg_zero] at this; exact this)
                       (R_mul_nonneg hq_nn hdy))
    exact ⟨c, f_sub_eq_zero.mp hfc⟩
  cases R_le_total 0 a with
  | inl h => exact hpos a h
  | inr h =>
    have hn : (0 : R) ≤ -a := by have := R_neg_le_neg h; rw [f_neg_zero] at this; exact this
    obtain ⟨r, hr⟩ := hpos (-a) hn
    refine ⟨-r, ?_⟩
    rw [f_neg_mul_neg, f_mul_neg, hr, f_neg_neg]

/-- Trigonometric trisection cubic on `[1/2, 1]`: for any `u ∈ [-1, 1]`,
    there exists `c ∈ [1/2, 1]` with `4 c^3 - 3 c = u`. -/
theorem R_trig_cubic {u : R} (hu1 : -(1 : R) ≤ u) (hu2 : u ≤ (1 : R)) :
    ∃ c : R, (1 : R) / (2 : R) ≤ c ∧ c ≤ (1 : R) ∧
      ((2 : R) * (2 : R)) * (c * c * c) - (3 : R) * c = u := by
  have h2ne : (2 : R) ≠ 0 := CharNe2.two_ne_zero
  have hhalf_le1 : (1 : R) / (2 : R) ≤ (1 : R) := by
    have hq : (1 : Q) / (2 : Q) ≤ (1 : Q) := by
      have := Q_add_le_add_right (Q_half_pos Q_zero_lt_one).1 ((1 : Q) / 2)
      rw [f_zero_add, Q_half_add_half] at this; exact this
    have hr := R_ofQ_le_iff.mpr hq
    have hhalf : R.ofQ ((1 : Q) / (2 : Q)) = (1 : R) / (2 : R) := by
      apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel 1 2 h2ne]
      have h2q : R.ofQ (2 : Q) = (2 : R) := by rw [f_two_eq, f_two_eq, R_ofQ_add]; rfl
      rw [← h2q, ← R_ofQ_mul, f_div_mul_cancel 1 2 Q_zero_lt_two.2.symm]; rfl
    rw [hhalf] at hr; exact hr
  have hhalf_nn : (0 : R) ≤ (1 : R) / (2 : R) := by
    have hq : (0 : Q) ≤ (1 : Q) / (2 : Q) := (Q_half_pos Q_zero_lt_one).1
    have hr := R_ofQ_le_iff.mpr hq
    have hhalf : R.ofQ ((1 : Q) / (2 : Q)) = (1 : R) / (2 : R) := by
      apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel 1 2 h2ne]
      have h2q : R.ofQ (2 : Q) = (2 : R) := by rw [f_two_eq, f_two_eq, R_ofQ_add]; rfl
      rw [← h2q, ← R_ofQ_mul, f_div_mul_cancel 1 2 Q_zero_lt_two.2.symm]; rfl
    rw [hhalf] at hr; exact hr
  let c4 : R := (2 : R) * (2 : R)
  let M : R := c4 * (3 : R)
  have hM : (0 : R) ≤ M := R_mul_nonneg (R_mul_nonneg R_zero_lt_two.1 R_zero_lt_two.1) R_zero_lt_three.1
  have hfa : c4 * (((1 : R) / 2) * ((1 : R) / 2) * ((1 : R) / 2)) - (3 : R) * ((1 : R) / 2) - u ≤ 0 := by
    have hval : c4 * (((1 : R) / 2) * ((1 : R) / 2) * ((1 : R) / 2)) - (3 : R) * ((1 : R) / 2) = -(1 : R) := by
      apply f_mul_right_cancel h2ne
      rw [f_right_distrib_sub, f_neg_mul, f_one_mul]
      have t1 : c4 * (((1 : R) / 2) * ((1 : R) / 2) * ((1 : R) / 2)) * 2 = 1 := by
        calc (2 * 2) * (((1 : R) / 2) * ((1 : R) / 2) * ((1 : R) / 2)) * 2
            = ((1 : R) / 2 * 2) * ((1 : R) / 2 * 2) * ((1 : R) / 2 * 2) := by ac_rfl
          _ = 1 := by rw [f_div_mul_cancel 1 2 h2ne, f_one_mul, f_one_mul]
      have t2 : (3 : R) * ((1 : R) / 2) * 2 = 3 := by
        rw [f_mul_assoc, f_div_mul_cancel 1 2 h2ne, f_mul_one]
      rw [t1, t2, f_three_eq, f_two_eq, f_sub_eq, f_neg_add_rev, f_neg_add_rev]
      calc (1 : R) + (-1 + -1 + -1) = (1 + -1) + (-1 + -1) := by ac_rfl
        _ = -1 + -1 := by rw [f_add_neg, f_zero_add]
    rw [hval]
    have h1 : -(1 : R) - u ≤ 0 := by
      have := R_neg_le_neg (R_sub_nonneg_iff.mpr hu1)
      rw [f_neg_zero, f_sub_eq, f_neg_add_rev, f_neg_neg, f_add_comm, ← f_sub_eq] at this; exact this
    exact h1
  have hfb : (0 : R) ≤ c4 * ((1 : R) * 1 * 1) - (3 : R) * 1 - u := by
    have hval : c4 * ((1 : R) * 1 * 1) - (3 : R) * 1 = 1 := by
      rw [f_one_mul, f_mul_one, f_mul_one]
      show (2 : R) * 2 - 3 = 1
      rw [f_two_eq, f_three_eq, f_left_distrib, f_right_distrib, f_one_mul, f_sub_eq, f_neg_add_rev, f_neg_add_rev]
      calc (1 : R) + 1 + (1 + 1) + (-1 + -1 + -1) = 1 + (1 + -1) + (1 + -1) + (1 + -1) := by ac_rfl
        _ = 1 := by rw [f_add_neg, f_add_zero, f_add_zero, f_add_zero]
    rw [hval]; exact R_sub_nonneg_iff.mpr hu2
  obtain ⟨c, hc1, hc2, hfc⟩ := R_bisection_ivt (fun x => c4 * (x * x * x) - (3 : R) * x - u)
      ((1 : R) / 2) 1 M hhalf_le1 hM hfa hfb (fun x y hx1 hxy hy1 => by
    have hdiff : (c4 * (y * y * y) - (3 : R) * y - u) - (c4 * (x * x * x) - (3 : R) * x - u)
        = (c4 * (y * y + y * x + x * x) - (3 : R)) * (y - x) := by
      have hcu : y * y * y - x * x * x = (y * y + y * x + x * x) * (y - x) := by
        rw [f_left_distrib_sub, f_right_distrib, f_right_distrib, f_right_distrib, f_right_distrib]
        repeat rw [f_sub_eq]
        have s1 : y * y * x = y * x * y := by ac_rfl
        have s2 : y * x * x = x * x * y := by ac_rfl
        rw [s1, s2]
        calc y * y * y + -(x * x * x)
            = y * y * y + -(x * x * x) + (y * x * y + -(y * x * y)) + (x * x * y + -(x * x * y)) := by
              rw [f_add_neg, f_add_neg, f_add_zero, f_add_zero]
          _ = y * y * y + y * x * y + x * x * y + -(y * x * y + x * x * y + x * x * x) := by
              repeat rw [f_neg_add_rev]
              ac_rfl
      rw [f_right_distrib_sub, f_mul_assoc c4, ← hcu, f_left_distrib_sub, f_left_distrib_sub]
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      calc c4 * (y * y * y) + -(3 * y) + -u + (-(c4 * (x * x * x)) + 3 * x + u)
          = c4 * (y * y * y) + -(c4 * (x * x * x)) + (-(3 * y) + 3 * x) + (-u + u) := by ac_rfl
        _ = c4 * (y * y * y) + -(c4 * (x * x * x)) + (-(3 * y) + 3 * x) := by rw [f_neg_add, f_add_zero]
    rw [hdiff]
    have hx0 : (0 : R) ≤ x := R_le_trans hhalf_nn hx1
    have hy0 : (0 : R) ≤ y := R_le_trans hx0 hxy
    have hx_le1 : x ≤ 1 := R_le_trans hxy hy1
    have hq_ge : (3 : R) ≤ c4 * (y * y + y * x + x * x) := by
      have h14 : (1 : R) / c4 ≤ x * x := by
        have h1 := R_mul_le_mul_of_nonneg_left hx1 hhalf_nn
        have h2 := R_mul_le_mul_of_nonneg_right hx1 hx0
        have heq : (1 : R) / 2 * ((1 : R) / 2) = (1 : R) / c4 := by
          apply f_mul_right_cancel (f_mul_ne_zero h2ne h2ne)
          rw [f_div_mul_cancel 1 _ (f_mul_ne_zero h2ne h2ne)]
          calc (1 : R) / 2 * ((1 : R) / 2) * (2 * 2) = ((1 : R) / 2 * 2) * ((1 : R) / 2 * 2) := by ac_rfl
            _ = 1 := by rw [f_div_mul_cancel 1 2 h2ne, f_one_mul]
        rw [heq] at h1; exact R_le_trans h1 h2
      have h14y : (1 : R) / c4 ≤ y * y := by
        have hy12 := R_le_trans hx1 hxy
        have h1 := R_mul_le_mul_of_nonneg_left hy12 hhalf_nn
        have h2 := R_mul_le_mul_of_nonneg_right hy12 hy0
        have heq : (1 : R) / 2 * ((1 : R) / 2) = (1 : R) / c4 := by
          apply f_mul_right_cancel (f_mul_ne_zero h2ne h2ne)
          rw [f_div_mul_cancel 1 _ (f_mul_ne_zero h2ne h2ne)]
          calc (1 : R) / 2 * ((1 : R) / 2) * (2 * 2) = ((1 : R) / 2 * 2) * ((1 : R) / 2 * 2) := by ac_rfl
            _ = 1 := by rw [f_div_mul_cancel 1 2 h2ne, f_one_mul]
        rw [heq] at h1; exact R_le_trans h1 h2
      have h14xy : (1 : R) / c4 ≤ y * x := by
        have h1 := R_mul_le_mul_of_nonneg_left hx1 hhalf_nn
        have h2 := R_mul_le_mul_of_nonneg_right (R_le_trans hx1 hxy) hx0
        have heq : (1 : R) / 2 * ((1 : R) / 2) = (1 : R) / c4 := by
          apply f_mul_right_cancel (f_mul_ne_zero h2ne h2ne)
          rw [f_div_mul_cancel 1 _ (f_mul_ne_zero h2ne h2ne)]
          calc (1 : R) / 2 * ((1 : R) / 2) * (2 * 2) = ((1 : R) / 2 * 2) * ((1 : R) / 2 * 2) := by ac_rfl
            _ = 1 := by rw [f_div_mul_cancel 1 2 h2ne, f_one_mul]
        rw [heq] at h1; exact R_le_trans h1 h2
      have hsum := R_add_le_add (R_add_le_add h14y h14xy) h14
      have hmul := R_mul_le_mul_of_nonneg_left hsum (R_mul_nonneg R_zero_lt_two.1 R_zero_lt_two.1)
      have hl : c4 * ((1 : R) / c4 + (1 : R) / c4 + (1 : R) / c4) = 3 := by
        rw [f_left_distrib, f_left_distrib, f_mul_comm c4, f_div_mul_cancel 1 c4 (f_mul_ne_zero h2ne h2ne), f_three_eq]
      rw [hl] at hmul; exact hmul
    have hq_le : c4 * (y * y + y * x + x * x) - (3 : R) ≤ M := by
      have h1 : y * y ≤ 1 := by
        have := R_le_trans (R_mul_le_mul_of_nonneg_left hy1 hy0) (R_mul_le_mul_of_nonneg_right hy1 R_zero_lt_one.1)
        rw [f_one_mul] at this; exact this
      have h2 : y * x ≤ 1 := by
        have := R_le_trans (R_mul_le_mul_of_nonneg_left hx_le1 hy0) (R_mul_le_mul_of_nonneg_right hy1 R_zero_lt_one.1)
        rw [f_one_mul] at this; exact this
      have h3 : x * x ≤ 1 := by
        have := R_le_trans (R_mul_le_mul_of_nonneg_left hx_le1 hx0) (R_mul_le_mul_of_nonneg_right hx_le1 R_zero_lt_one.1)
        rw [f_one_mul] at this; exact this
      have hsum : y * y + y * x + x * x ≤ 3 := by
        rw [f_three_eq]; exact R_add_le_add (R_add_le_add h1 h2) h3
      have hmul : c4 * (y * y + y * x + x * x) ≤ M :=
        R_mul_le_mul_of_nonneg_left hsum (R_mul_nonneg R_zero_lt_two.1 R_zero_lt_two.1)
      have hsub : c4 * (y * y + y * x + x * x) - 3 ≤ c4 * (y * y + y * x + x * x) := by
        have := R_add_le_add_right (by have := R_neg_le_neg R_zero_lt_three.1; rw [f_neg_zero] at this; exact this) (c4 * (y * y + y * x + x * x))
        rw [f_zero_add, f_add_comm, ← f_sub_eq] at this; exact this
      exact R_le_trans hsub hmul
    have hdy : (0 : R) ≤ y - x := R_sub_nonneg_iff.mpr hxy
    refine ⟨?_, R_mul_le_mul_of_nonneg_right hq_le hdy⟩
    exact R_le_trans (by have := R_neg_le_neg (R_mul_nonneg hM hdy); rw [f_neg_zero] at this; exact this)
                     (R_mul_nonneg (R_sub_nonneg_iff.mpr hq_ge) hdy))
  exact ⟨c, hc1, hc2, f_sub_eq_zero.mp hfc⟩

/-! ### 7.4 Complex Numbers `Complex = R × R`, `K7 := Puiseux6 Complex`, and Main Theorems -/

structure Complex where
  re : R
  im : R

noncomputable def Complex.add (z w : Complex) : Complex := ⟨z.re + w.re, z.im + w.im⟩
noncomputable def Complex.neg (z : Complex) : Complex := ⟨-z.re, -z.im⟩
noncomputable def Complex.mul (z w : Complex) : Complex :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
noncomputable def Complex.inv (z : Complex) : Complex :=
  let n := z.re * z.re + z.im * z.im
  ⟨z.re / n, -(z.im / n)⟩

theorem R_sum_sq_eq_zero {a b : R} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : (0 : R) ≤ a * a := R_sq_nonneg a
  have hb : (0 : R) ≤ b * b := R_sq_nonneg b
  have ha0 : a * a = 0 := by
    apply R_le_antisymm _ ha
    have h1 := R_add_le_add_right hb (a * a)
    rw [f_zero_add, f_add_comm, h] at h1; exact h1
  have hb0 : b * b = 0 := by
    rw [ha0, f_zero_add] at h; exact h
  exact ⟨by cases f_mul_eq_zero ha0 with | inl h' => exact h' | inr h' => exact h',
         by cases f_mul_eq_zero hb0 with | inl h' => exact h' | inr h' => exact h'⟩

noncomputable instance : Field Complex where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := Complex.add
  neg := Complex.neg
  mul := Complex.mul
  inv := Complex.inv
  add_assoc a b c := by
    cases a; cases b; cases c; unfold Complex.add; simp only [f_add_assoc]
  add_comm a b := by
    cases a; cases b; unfold Complex.add; simp only [f_add_comm]
  zero_add a := by
    cases a; unfold Complex.add; simp only [f_zero_add]
  add_neg a := by
    cases a; unfold Complex.add Complex.neg; simp only [f_add_neg]
  mul_assoc a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    unfold Complex.mul; simp only
    congr 1
    · repeat rw [f_left_distrib_sub]
      repeat rw [f_right_distrib_sub]
      repeat rw [f_left_distrib]
      repeat rw [f_right_distrib]
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      ac_rfl
    · repeat rw [f_left_distrib_sub]
      repeat rw [f_right_distrib_sub]
      repeat rw [f_left_distrib]
      repeat rw [f_right_distrib]
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      ac_rfl
  mul_comm a b := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    unfold Complex.mul; simp only
    congr 1
    · rw [f_mul_comm a1 b1, f_mul_comm a2 b2]
    · rw [f_mul_comm a1 b2, f_mul_comm a2 b1, f_add_comm]
  one_mul a := by
    cases a with | mk a1 a2 =>
    unfold Complex.mul; simp only [f_one_mul, f_zero_mul, f_sub_eq, f_neg_zero, f_add_zero]
  left_distrib a b c := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    unfold Complex.mul Complex.add; simp only
    congr 1
    · rw [f_left_distrib, f_left_distrib]; repeat rw [f_sub_eq]
      rw [f_neg_add_rev]; ac_rfl
    · rw [f_left_distrib, f_left_distrib]; ac_rfl
  one_ne_zero := fun h => f_one_ne_zero (congrArg Complex.re h)
  mul_inv_cancel a ha := by
    cases a with | mk a1 a2 =>
    have hn : a1 * a1 + a2 * a2 ≠ 0 := fun h0 => by
      obtain ⟨h1, h2⟩ := R_sum_sq_eq_zero h0
      exact ha (by subst h1; subst h2; rfl)
    unfold Complex.mul Complex.inv; simp only
    congr 1
    · rw [f_sub_eq, f_mul_neg, f_neg_neg]
      apply f_mul_right_cancel hn
      rw [f_right_distrib, f_one_mul]
      have t1 : a1 * (a1 / (a1 * a1 + a2 * a2)) * (a1 * a1 + a2 * a2) = a1 * a1 := by
        rw [f_mul_assoc, f_div_mul_cancel _ _ hn]
      have t2 : a2 * (a2 / (a1 * a1 + a2 * a2)) * (a1 * a1 + a2 * a2) = a2 * a2 := by
        rw [f_mul_assoc, f_div_mul_cancel _ _ hn]
      rw [t1, t2]
    · rw [f_mul_neg]
      apply f_mul_right_cancel hn
      rw [f_right_distrib, f_neg_mul, f_zero_mul]
      have t1 : a1 * (a2 / (a1 * a1 + a2 * a2)) * (a1 * a1 + a2 * a2) = a1 * a2 := by
        rw [f_mul_assoc, f_div_mul_cancel _ _ hn]
      have t2 : a2 * (a1 / (a1 * a1 + a2 * a2)) * (a1 * a1 + a2 * a2) = a1 * a2 := by
        rw [f_mul_assoc, f_div_mul_cancel _ _ hn, f_mul_comm]
      rw [t1, t2, f_neg_add]

instance : CharNe2 Complex where
  two_ne_zero := fun h => CharNe2.two_ne_zero (congrArg Complex.re h)

instance : CharNe3 Complex where
  three_ne_zero := fun h => CharNe3.three_ne_zero (congrArg Complex.re h)

/-- `Complex` contains a primitive cube root of unity `ω` (`ω^2 + ω + 1 = 0`). -/
theorem Complex_exists_omega : ∃ ω : Complex, ω * ω + ω + 1 = 0 := by
  obtain ⟨s3, _, hs3⟩ := R_has_sqrt R_zero_lt_three.1
  have h2ne : (2 : R) ≠ 0 := CharNe2.two_ne_zero
  have h4ne : (2 : R) * (2 : R) ≠ 0 := f_mul_ne_zero h2ne h2ne
  refine ⟨⟨-(1 : R) / 2, s3 / 2⟩, ?_⟩
  change Complex.mk
    ((-(1 : R) / 2) * (-(1 : R) / 2) - (s3 / 2) * (s3 / 2) + (-(1 : R) / 2) + 1)
    ((-(1 : R) / 2) * (s3 / 2) + (s3 / 2) * (-(1 : R) / 2) + (s3 / 2) + 0) = Complex.mk 0 0
  congr 1
  · -- (-1/2)^2 - (s3/2)^2 + (-1/2) + 1 = (1 - 3 - 2 + 4)/4 = 0:
    apply f_mul_right_cancel h4ne
    rw [f_zero_mul]
    repeat rw [f_right_distrib]
    rw [f_right_distrib_sub, f_one_mul]
    have t1 : (-(1 : R) / 2) * (-(1 : R) / 2) * (2 * 2) = 1 := by
      calc (-(1 : R) / 2) * (-(1 : R) / 2) * (2 * 2) = (-(1 : R) / 2 * 2) * (-(1 : R) / 2 * 2) := by ac_rfl
        _ = (-(1 : R)) * (-(1 : R)) := by rw [f_div_mul_cancel _ _ h2ne]
        _ = 1 := by rw [f_neg_mul_neg, f_one_mul]
    have t2 : (s3 / 2) * (s3 / 2) * (2 * 2) = 3 := by
      calc (s3 / 2) * (s3 / 2) * (2 * 2) = (s3 / 2 * 2) * (s3 / 2 * 2) := by ac_rfl
        _ = s3 * s3 := by rw [f_div_mul_cancel _ _ h2ne]
        _ = 3 := hs3
    have t3 : (-(1 : R) / 2) * (2 * 2) = -(2 : R) := by
      rw [← f_mul_assoc, f_div_mul_cancel _ _ h2ne, f_neg_mul, f_one_mul]
    rw [t1, t2, t3, f_sub_eq, f_three_eq, f_two_eq, f_left_distrib, f_right_distrib, f_one_mul]
    repeat rw [f_neg_add_rev]
    calc (1 : R) + (-1 + -1 + -1) + (-1 + -1) + (1 + 1 + (1 + 1))
        = (1 + -1) + (1 + -1) + (1 + -1) + (1 + -1) + (1 + -1) := by ac_rfl
      _ = 0 := by rw [f_add_neg, f_add_zero, f_add_zero, f_add_zero, f_add_zero]
  · -- (-1/2)*(s3/2) + (s3/2)*(-1/2) + s3/2 + 0 = 0:
    rw [f_add_zero]
    apply f_mul_right_cancel h2ne
    rw [f_zero_mul, f_right_distrib, f_right_distrib, f_div_mul_cancel s3 2 h2ne]
    have t1 : (-(1 : R) / 2) * (s3 / 2) * 2 = -(s3 / 2) := by
      rw [f_mul_assoc, f_div_mul_cancel s3 2 h2ne]
      apply f_mul_right_cancel h2ne
      rw [f_neg_mul, f_div_mul_cancel s3 2 h2ne]
      calc (-(1 : R) / 2) * s3 * 2 = (-(1 : R) / 2 * 2) * s3 := by ac_rfl
        _ = -s3 := by rw [f_div_mul_cancel _ _ h2ne, f_neg_mul, f_one_mul]
    have t2 : (s3 / 2) * (-(1 : R) / 2) * 2 = -(s3 / 2) := by
      rw [f_mul_comm (s3 / 2)]; exact t1
    rw [t1, t2, ← f_neg_add_rev]
    have hsum : s3 / 2 + s3 / 2 = s3 := by
      rw [← f_two_mul, f_mul_comm, f_div_mul_cancel s3 2 h2ne]
    rw [hsum, f_neg_add]

/-- Every complex number has a complex square root. -/
theorem Complex_has_sqrt (z : Complex) : ∃ w : Complex, w * w = z := by
  cases z with | mk a b =>
  have h2ne : (2 : R) ≠ 0 := CharNe2.two_ne_zero
  have h2pos : (0 : R) ≤ (2 : R) := R_zero_lt_two.1
  have hhalf_nn : (0 : R) ≤ (1 : R) / (2 : R) := by
    have hq : (0 : Q) ≤ (1 : Q) / (2 : Q) := (Q_half_pos Q_zero_lt_one).1
    have hr := R_ofQ_le_iff.mpr hq
    have hhalf : R.ofQ ((1 : Q) / (2 : Q)) = (1 : R) / (2 : R) := by
      apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel 1 2 h2ne]
      have h2q : R.ofQ (2 : Q) = (2 : R) := by rw [f_two_eq, f_two_eq, R_ofQ_add]; rfl
      rw [← h2q, ← R_ofQ_mul, f_div_mul_cancel 1 2 Q_zero_lt_two.2.symm]; rfl
    rw [hhalf] at hr; exact hr
  obtain ⟨r, hr0, hr_sq⟩ := R_has_sqrt (R_add_le_add (R_sq_nonneg a) (R_sq_nonneg b))
  have ha_le_r : a ≤ r := by
    by_cases h : a ≤ r
    · exact h
    · have hlt : r < a := R_lt_of_not_le h
      have ha0 : (0 : R) ≤ a := R_le_trans hr0 hlt.1
      have hsq : r * r ≤ a * a := R_le_trans (R_mul_le_mul_of_nonneg_left hlt.1 hr0) (R_mul_le_mul_of_nonneg_right hlt.1 ha0)
      have hsq_ge : a * a ≤ r * r := by
        rw [hr_sq]; have := R_add_le_add_right (R_sq_nonneg b) (a * a)
        rw [f_zero_add, f_add_comm] at this; exact this
      have heq_sq : a * a = r * r := R_le_antisymm hsq_ge hsq
      have hfac : (a - r) * (a + r) = 0 := by
        rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_mul_comm r a]
        repeat rw [f_sub_eq]
        calc a * a + -(a * r) + (a * r + -(r * r)) = (a * a + -(r * r)) + (-(a * r) + a * r) := by ac_rfl
          _ = 0 := by rw [heq_sq, f_add_neg, f_neg_add, f_add_zero]
      cases f_mul_eq_zero hfac with
      | inl h1 => exact absurd (f_sub_eq_zero.mp h1).symm hlt.2
      | inr h1 =>
        have hpos : (0 : R) ≤ a + r := R_add_le_add ha0 hr0
        have ha_zero : a = 0 := by
          have : a ≤ 0 := by
            have := R_add_le_add_right hr0 a; rw [f_zero_add, f_add_comm, h1] at this; exact this
          exact R_le_antisymm this ha0
        have hr_zero : r = 0 := by rw [ha_zero, f_zero_add] at h1; exact h1
        exact absurd (hr_zero.trans ha_zero.symm) hlt.2
  have hna_le_r : -a ≤ r := by
    by_cases h : -a ≤ r
    · exact h
    · have hlt : r < -a := R_lt_of_not_le h
      have ha0 : (0 : R) ≤ -a := R_le_trans hr0 hlt.1
      have hsq : r * r ≤ (-a) * (-a) := R_le_trans (R_mul_le_mul_of_nonneg_left hlt.1 hr0) (R_mul_le_mul_of_nonneg_right hlt.1 ha0)
      rw [f_neg_mul_neg] at hsq
      have hsq_ge : a * a ≤ r * r := by
        rw [hr_sq]; have := R_add_le_add_right (R_sq_nonneg b) (a * a)
        rw [f_zero_add, f_add_comm] at this; exact this
      have heq_sq : (-a) * (-a) = r * r := by rw [f_neg_mul_neg]; exact R_le_antisymm hsq_ge hsq
      have hfac : (-a - r) * (-a + r) = 0 := by
        rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_mul_comm r (-a)]
        repeat rw [f_sub_eq]
        calc (-a) * (-a) + -((-a) * r) + ((-a) * r + -(r * r)) = ((-a) * (-a) + -(r * r)) + (-((-a) * r) + (-a) * r) := by ac_rfl
          _ = 0 := by rw [heq_sq, f_add_neg, f_neg_add, f_add_zero]
      cases f_mul_eq_zero hfac with
      | inl h1 => exact absurd (f_sub_eq_zero.mp h1).symm hlt.2
      | inr h1 =>
        have ha_zero : -a = 0 := by
          have : -a ≤ 0 := by
            have := R_add_le_add_right hr0 (-a); rw [f_zero_add, f_add_comm, h1] at this; exact this
          exact R_le_antisymm this ha0
        have hr_zero : r = 0 := by rw [ha_zero, f_zero_add] at h1; exact h1
        exact absurd (hr_zero.trans ha_zero.symm) hlt.2
  have hplus_nn : (0 : R) ≤ (r + a) / (2 : R) := by
    have h1 : (0 : R) ≤ r + a := by
      have := R_sub_nonneg_iff.mpr hna_le_r
      rw [f_sub_eq, f_neg_neg] at this; exact this
    have heq : (r + a) / (2 : R) = (r + a) * ((1 : R) / (2 : R)) := by
      apply f_mul_right_cancel h2ne
      rw [f_div_mul_cancel _ _ h2ne, f_mul_assoc, f_div_mul_cancel 1 2 h2ne, f_mul_one]
    rw [heq]; exact R_mul_nonneg h1 hhalf_nn
  have hminus_nn : (0 : R) ≤ (r - a) / (2 : R) := by
    have h1 : (0 : R) ≤ r - a := R_sub_nonneg_iff.mpr ha_le_r
    have heq : (r - a) / (2 : R) = (r - a) * ((1 : R) / (2 : R)) := by
      apply f_mul_right_cancel h2ne
      rw [f_div_mul_cancel _ _ h2ne, f_mul_assoc, f_div_mul_cancel 1 2 h2ne, f_mul_one]
    rw [heq]; exact R_mul_nonneg h1 hhalf_nn
  obtain ⟨u, hu0, hu_sq⟩ := R_has_sqrt hplus_nn
  obtain ⟨v0, hv0, hv_sq⟩ := R_has_sqrt hminus_nn
  have huv_sq : ((2 : R) * u * v0) * ((2 : R) * u * v0) = b * b := by
    calc ((2 : R) * u * v0) * ((2 : R) * u * v0)
        = (u * u * 2) * (v0 * v0 * 2) := by ac_rfl
      _ = (r + a) * (r - a) := by rw [hu_sq, hv_sq, f_div_mul_cancel _ _ h2ne, f_div_mul_cancel _ _ h2ne]
      _ = r * r - a * a := by
          rw [f_left_distrib_sub, f_right_distrib, f_right_distrib, f_mul_comm a r]
          repeat rw [f_sub_eq]
          rw [f_neg_add_rev]
          calc r * r + r * a + (-(r * a) + -(a * a)) = (r * r + -(a * a)) + (r * a + -(r * a)) := by ac_rfl
            _ = r * r + -(a * a) := by rw [f_add_neg, f_add_zero]
      _ = b * b := by
          rw [hr_sq, f_sub_eq]
          calc a * a + b * b + -(a * a) = b * b + (a * a + -(a * a)) := by ac_rfl
            _ = b * b := by rw [f_add_neg, f_add_zero]
  have hre : u * u - v0 * v0 = a := by
    apply f_mul_right_cancel h2ne
    rw [f_right_distrib_sub, hu_sq, hv_sq, f_div_mul_cancel _ _ h2ne, f_div_mul_cancel _ _ h2ne, f_mul_comm a 2, f_two_mul a]
    repeat rw [f_sub_eq]
    rw [f_neg_add_rev, f_neg_neg]
    calc r + a + (-r + a) = a + a + (r + -r) := by ac_rfl
      _ = a + a := by rw [f_add_neg, f_add_zero]
  have hfac : ((2 : R) * u * v0 - b) * ((2 : R) * u * v0 + b) = 0 := by
    rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_mul_comm b ((2 : R) * u * v0)]
    repeat rw [f_sub_eq]
    calc ((2 : R) * u * v0) * ((2 : R) * u * v0) + -(((2 : R) * u * v0) * b) + (((2 : R) * u * v0) * b + -(b * b))
        = (((2 : R) * u * v0) * ((2 : R) * u * v0) + -(b * b)) + (-(((2 : R) * u * v0) * b) + ((2 : R) * u * v0) * b) := by ac_rfl
      _ = 0 := by rw [huv_sq, f_add_neg, f_neg_add, f_add_zero]
  cases f_mul_eq_zero hfac with
  | inl hpos =>
    refine ⟨⟨u, v0⟩, ?_⟩
    change Complex.mk (u * u - v0 * v0) (u * v0 + v0 * u) = Complex.mk a b
    congr 1
    rw [f_mul_comm v0 u, ← f_two_mul, ← f_mul_assoc]
    exact f_sub_eq_zero.mp hpos
  | inr hneg =>
    refine ⟨⟨u, -v0⟩, ?_⟩
    change Complex.mk (u * u - (-v0) * (-v0)) (u * (-v0) + (-v0) * u) = Complex.mk a b
    congr 1
    · rw [f_neg_mul_neg]; exact hre
    · rw [f_mul_neg, f_neg_mul, f_mul_comm v0 u, ← f_neg_add_rev, ← f_two_mul, ← f_mul_assoc]
      apply f_add_left_cancel (a := (2 : R) * u * v0)
      rw [f_add_neg]; exact hneg.symm

/-- Every complex number has a complex cube root (using `R_has_cbrt` and `R_trig_cubic` on `[1/2, 1]`). -/
theorem Complex_has_cbrt (z : Complex) : ∃ w : Complex, w * w * w = z := by
  cases z with | mk a b =>
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩
    exact ⟨0, by rw [f_zero_mul, f_zero_mul]; rfl⟩
  · have hn_ne : a * a + b * b ≠ 0 := fun h0 => hz (R_sum_sq_eq_zero h0)
    obtain ⟨r, hr0, hr_sq⟩ := R_has_sqrt (R_add_le_add (R_sq_nonneg a) (R_sq_nonneg b))
    have hr_ne : r ≠ 0 := fun h0 => hn_ne (by rw [← hr_sq, h0, f_zero_mul])
    have hr_pos : (0 : R) < r := ⟨hr0, hr_ne.symm⟩
    have hr_inv_nn : (0 : R) ≤ Field.inv r := by
      cases R_le_total 0 (Field.inv r) with
      | inl h => exact h
      | inr h =>
        have hn : (0 : R) ≤ -Field.inv r := by have := R_neg_le_neg h; rw [f_neg_zero] at this; exact this
        have hm := R_mul_nonneg hr0 hn
        rw [f_mul_neg, f_mul_inv_cancel r hr_ne] at hm
        have h10 : (1 : R) ≤ 0 := by have := R_neg_le_neg hm; rw [f_neg_neg, f_neg_zero] at this; exact this
        exact absurd h10 (R_not_le_of_lt R_zero_lt_one)
    let u : R := a / r
    let v : R := b / r
    have huv1 : u * u + v * v = 1 := by
      apply f_mul_right_cancel (f_mul_ne_zero hr_ne hr_ne)
      rw [f_right_distrib, f_one_mul]
      have t1 : u * u * (r * r) = a * a := by
        calc (a / r) * (a / r) * (r * r) = (a / r * r) * (a / r * r) := by ac_rfl
          _ = a * a := by rw [f_div_mul_cancel a r hr_ne]
      have t2 : v * v * (r * r) = b * b := by
        calc (b / r) * (b / r) * (r * r) = (b / r * r) * (b / r * r) := by ac_rfl
          _ = b * b := by rw [f_div_mul_cancel b r hr_ne]
      rw [t1, t2, hr_sq]
    have hu_sq_le1 : u * u ≤ 1 := by
      have := R_add_le_add_right (R_sq_nonneg v) (u * u)
      rw [f_zero_add, f_add_comm, huv1] at this; exact this
    have hu_le1 : u ≤ 1 := by
      by_cases h : u ≤ 1
      · exact h
      · have hlt : 1 < u := R_lt_of_not_le h
        have hu0 : (0 : R) ≤ u := R_le_trans R_zero_lt_one.1 hlt.1
        have hsq : 1 ≤ u * u := by
          have := R_mul_le_mul_of_nonneg_left hlt.1 hu0
          rw [f_mul_one] at this; exact R_le_trans hlt.1 this
        have heq : u * u = 1 := R_le_antisymm hu_sq_le1 hsq
        have hfac : (u - 1) * (u + 1) = 0 := by
          rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_one_mul, f_mul_one]
          repeat rw [f_sub_eq]
          calc u * u + -u + (u + -1) = (u * u + -1) + (-u + u) := by ac_rfl
            _ = 0 := by rw [heq, f_add_neg, f_neg_add, f_add_zero]
        cases f_mul_eq_zero hfac with
        | inl h1 => exact absurd (f_sub_eq_zero.mp h1).symm hlt.2
        | inr h1 =>
          have : (1 : R) ≤ 0 := by
            have := R_add_le_add_right hu0 1; rw [f_zero_add, h1] at this; exact this
          exact absurd this (R_not_le_of_lt R_zero_lt_one)
    have hu_ge_neg1 : -(1 : R) ≤ u := by
      by_cases h : -(1 : R) ≤ u
      · exact h
      · have hlt : u < -(1 : R) := R_lt_of_not_le h
        have hnu : (1 : R) ≤ -u := by
          have := R_neg_le_neg hlt.1; rw [f_neg_neg] at this; exact this
        have hnu0 : (0 : R) ≤ -u := R_le_trans R_zero_lt_one.1 hnu
        have hsq : 1 ≤ (-u) * (-u) := by
          have := R_mul_le_mul_of_nonneg_left hnu hnu0
          rw [f_mul_one] at this; exact R_le_trans hnu this
        rw [f_neg_mul_neg] at hsq
        have heq : (-u) * (-u) = 1 := by rw [f_neg_mul_neg]; exact R_le_antisymm hu_sq_le1 hsq
        have hfac : (-u - 1) * (-u + 1) = 0 := by
          rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_one_mul, f_mul_one]
          repeat rw [f_sub_eq]
          calc (-u) * (-u) + -(-u) + (-u + -1) = ((-u) * (-u) + -1) + (-(-u) + -u) := by ac_rfl
            _ = 0 := by rw [heq, f_add_neg, f_neg_add, f_add_zero]
        cases f_mul_eq_zero hfac with
        | inl h1 =>
          have hu1 : u = -(1 : R) := by
            have := congrArg (fun x => -x) (f_sub_eq_zero.mp h1)
            rw [f_neg_neg] at this; exact this
          exact absurd hu1 hlt.2
        | inr h1 =>
          have : (1 : R) ≤ 0 := by
            have := R_add_le_add_right hnu0 1; rw [f_zero_add, h1] at this; exact this
          exact absurd this (R_not_le_of_lt R_zero_lt_one)
    obtain ⟨c, hc1, hc2, hcu⟩ := R_trig_cubic hu_ge_neg1 hu_le1
    have hc0 : (0 : R) ≤ c := by
      have h2ne : (2 : R) ≠ 0 := CharNe2.two_ne_zero
      have hhalf_nn : (0 : R) ≤ (1 : R) / (2 : R) := by
        have hq : (0 : Q) ≤ (1 : Q) / (2 : Q) := (Q_half_pos Q_zero_lt_one).1
        have hr := R_ofQ_le_iff.mpr hq
        have hhalf : R.ofQ ((1 : Q) / (2 : Q)) = (1 : R) / (2 : R) := by
          apply f_mul_right_cancel h2ne; rw [f_div_mul_cancel 1 2 h2ne]
          have h2q : R.ofQ (2 : Q) = (2 : R) := by rw [f_two_eq, f_two_eq, R_ofQ_add]; rfl
          rw [← h2q, ← R_ofQ_mul, f_div_mul_cancel 1 2 Q_zero_lt_two.2.symm]; rfl
        rw [hhalf] at hr; exact hr
      exact R_le_trans hhalf_nn hc1
    have hcsq_le1 : c * c ≤ 1 := by
      have := R_le_trans (R_mul_le_mul_of_nonneg_left hc2 hc0) (R_mul_le_mul_of_nonneg_right hc2 R_zero_lt_one.1)
      rw [f_one_mul] at this; exact this
    obtain ⟨s0, _, hs0_sq⟩ := R_has_sqrt (R_sub_nonneg_iff.mpr hcsq_le1)
    -- For z0 = (c, s0), z0^3 = (u, s0 * (4 c^2 - 1)), and u^2 + (s0 * (4 c^2 - 1))^2 = (c^2 + s0^2)^3 = 1 = u^2 + v^2!
    let w0 : Complex := ⟨c, s0⟩
    have hcube_re : (w0 * w0 * w0).re = u := by
      change (c * c - s0 * s0) * c - (c * s0 + s0 * c) * s0 = u
      rw [← hcu, hs0_sq]
      rw [f_right_distrib_sub, f_right_distrib_sub, f_right_distrib, f_one_mul,
          f_mul_comm s0 c, f_mul_assoc c s0 s0, hs0_sq, f_left_distrib_sub, f_mul_one]
      have h4m : ((2 : R) * (2 : R)) * (c * c * c) = c * c * c + c * c * c + c * c * c + c * c * c := by
        rw [f_mul_assoc (2 : R) 2 (c * c * c), f_two_mul, f_two_mul]; ac_rfl
      have h3m : (3 : R) * c = c + c + c := by
        rw [f_three_eq, f_right_distrib, f_right_distrib, f_one_mul]
      have hccc : c * (c * c) = c * c * c := (f_mul_assoc c c c).symm
      rw [h4m, h3m, hccc]
      repeat rw [f_sub_eq]
      repeat rw [f_neg_add_rev]
      repeat rw [f_neg_neg]
      ac_rfl
    have hnorm3 : (w0 * w0 * w0).re * (w0 * w0 * w0).re + (w0 * w0 * w0).im * (w0 * w0 * w0).im = 1 := by
      have hnorm_mul : ∀ p q : Complex,
          (p * q).re * (p * q).re + (p * q).im * (p * q).im
          = (p.re * p.re + p.im * p.im) * (q.re * q.re + q.im * q.im) := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩
        change (p1 * q1 - p2 * q2) * (p1 * q1 - p2 * q2) + (p1 * q2 + p2 * q1) * (p1 * q2 + p2 * q1)
             = (p1 * p1 + p2 * p2) * (q1 * q1 + q2 * q2)
        repeat rw [f_left_distrib_sub]
        repeat rw [f_right_distrib_sub]
        repeat rw [f_left_distrib]
        repeat rw [f_right_distrib]
        repeat rw [f_sub_eq]
        repeat rw [f_neg_add_rev]
        repeat rw [f_neg_neg]
        have hcross : p1 * q1 * (p2 * q2) = p1 * q2 * (p2 * q1) := by ac_rfl
        have hcross2 : p2 * q2 * (p1 * q1) = p1 * q2 * (p2 * q1) := by ac_rfl
        have hcross3 : p2 * q1 * (p1 * q2) = p1 * q2 * (p2 * q1) := by ac_rfl
        rw [hcross, hcross2, hcross3]
        calc p1 * q1 * (p1 * q1) + -(p1 * q2 * (p2 * q1)) + (-(p1 * q2 * (p2 * q1)) + p2 * q2 * (p2 * q2))
             + (p1 * q2 * (p1 * q2) + p1 * q2 * (p2 * q1) + (p1 * q2 * (p2 * q1) + p2 * q1 * (p2 * q1)))
            = (p1 * p1 * (q1 * q1) + p2 * p2 * (q1 * q1) + (p1 * p1 * (q2 * q2) + p2 * p2 * (q2 * q2)))
              + (-(p1 * q2 * (p2 * q1)) + p1 * q2 * (p2 * q1)) + (-(p1 * q2 * (p2 * q1)) + p1 * q2 * (p2 * q1)) := by ac_rfl
          _ = p1 * p1 * (q1 * q1) + p2 * p2 * (q1 * q1) + (p1 * p1 * (q2 * q2) + p2 * p2 * (q2 * q2)) := by
              rw [f_neg_add, f_add_zero, f_add_zero]
      have hw0_norm : w0.re * w0.re + w0.im * w0.im = 1 := by
        change c * c + s0 * s0 = 1
        rw [hs0_sq, f_sub_eq]
        calc c * c + (1 + -(c * c)) = 1 + (c * c + -(c * c)) := by ac_rfl
          _ = 1 := by rw [f_add_neg, f_add_zero]
      rw [hnorm_mul (w0 * w0) w0, hnorm_mul w0 w0, hw0_norm, f_one_mul, f_one_mul]
    rw [hcube_re] at hnorm3
    have him_sq : (w0 * w0 * w0).im * (w0 * w0 * w0).im = v * v :=
      f_add_left_cancel (a := u * u) (hnorm3.trans huv1.symm)
    have hfac : ((w0 * w0 * w0).im - v) * ((w0 * w0 * w0).im + v) = 0 := by
      rw [f_left_distrib, f_right_distrib_sub, f_right_distrib_sub, f_mul_comm v (w0 * w0 * w0).im]
      repeat rw [f_sub_eq]
      calc (w0 * w0 * w0).im * (w0 * w0 * w0).im + -((w0 * w0 * w0).im * v) + ((w0 * w0 * w0).im * v + -(v * v))
          = ((w0 * w0 * w0).im * (w0 * w0 * w0).im + -(v * v)) + (-((w0 * w0 * w0).im * v) + (w0 * w0 * w0).im * v) := by ac_rfl
        _ = 0 := by rw [him_sq, f_add_neg, f_neg_add, f_add_zero]
    obtain ⟨ρ, hρ⟩ := R_has_cbrt r
    have hscale : ∀ s : R, (⟨ρ * c, ρ * s⟩ : Complex) * ⟨ρ * c, ρ * s⟩ * ⟨ρ * c, ρ * s⟩
        = ⟨r * ((⟨c, s⟩ : Complex) * ⟨c, s⟩ * ⟨c, s⟩).re, r * ((⟨c, s⟩ : Complex) * ⟨c, s⟩ * ⟨c, s⟩).im⟩ := by
      intro s
      have hfact : (⟨ρ * c, ρ * s⟩ : Complex) = (⟨ρ, 0⟩ : Complex) * ⟨c, s⟩ := by
        change Complex.mk (ρ * c) (ρ * s) = Complex.mk (ρ * c - 0 * s) (ρ * s + 0 * c)
        simp only [f_zero_mul, f_sub_eq, f_neg_zero, f_add_zero]
      rw [hfact]
      have hreord : ((⟨ρ, 0⟩ : Complex) * ⟨c, s⟩) * ((⟨ρ, 0⟩ : Complex) * ⟨c, s⟩) * ((⟨ρ, 0⟩ : Complex) * ⟨c, s⟩)
          = ((⟨ρ, 0⟩ : Complex) * ⟨ρ, 0⟩ * ⟨ρ, 0⟩) * ((⟨c, s⟩ : Complex) * ⟨c, s⟩ * ⟨c, s⟩) := by ac_rfl
      rw [hreord]
      have hρ3 : (⟨ρ, 0⟩ : Complex) * ⟨ρ, 0⟩ * ⟨ρ, 0⟩ = ⟨r, 0⟩ := by
        change Complex.mk ((ρ * ρ - 0 * 0) * ρ - (ρ * 0 + 0 * ρ) * 0)
                          ((ρ * ρ - 0 * 0) * 0 + (ρ * 0 + 0 * ρ) * ρ) = Complex.mk r 0
        simp only [f_zero_mul, f_mul_zero, f_sub_eq, f_neg_zero, f_add_zero, hρ]
      rw [hρ3]
      change Complex.mk _ _ = Complex.mk _ _
      simp only [f_zero_mul, f_sub_eq, f_neg_zero, f_add_zero]
    cases f_mul_eq_zero hfac with
    | inl hpos =>
      refine ⟨⟨ρ * c, ρ * s0⟩, ?_⟩
      rw [hscale s0, hcube_re, f_sub_eq_zero.mp hpos]
      change Complex.mk (r * (a / r)) (r * (b / r)) = Complex.mk a b
      rw [f_mul_comm r, f_div_mul_cancel a r hr_ne, f_mul_comm r, f_div_mul_cancel b r hr_ne]
    | inr hneg =>
      refine ⟨⟨ρ * c, ρ * (-s0)⟩, ?_⟩
      rw [hscale (-s0)]
      have hconj_re : ((⟨c, -s0⟩ : Complex) * ⟨c, -s0⟩ * ⟨c, -s0⟩).re = (w0 * w0 * w0).re := by
        change (c * c - (-s0) * (-s0)) * c - (c * (-s0) + (-s0) * c) * (-s0)
             = (c * c - s0 * s0) * c - (c * s0 + s0 * c) * s0
        rw [f_neg_mul_neg, f_mul_neg c s0, f_neg_mul s0 c, ← f_neg_add_rev, f_neg_mul_neg]
      have hconj_im : ((⟨c, -s0⟩ : Complex) * ⟨c, -s0⟩ * ⟨c, -s0⟩).im = -(w0 * w0 * w0).im := by
        change (c * c - (-s0) * (-s0)) * (-s0) + (c * (-s0) + (-s0) * c) * c
             = -((c * c - s0 * s0) * s0 + (c * s0 + s0 * c) * c)
        rw [f_neg_mul_neg, f_mul_neg, f_mul_neg, f_neg_mul, ← f_neg_add_rev, f_neg_mul, f_neg_add_rev, f_add_comm]
      have hneg_im : -(w0 * w0 * w0).im = v := by
        apply f_add_left_cancel (a := (w0 * w0 * w0).im)
        rw [f_add_neg]; exact hneg.symm
      rw [hconj_re, hcube_re, hconj_im, hneg_im]
      change Complex.mk (r * (a / r)) (r * (b / r)) = Complex.mk a b
      rw [f_mul_comm r, f_div_mul_cancel a r hr_ne, f_mul_comm r, f_div_mul_cancel b r hr_ne]

/-- Our explicit characteristic-0 separating field `K7 := Puiseux6 Complex`. -/
abbrev K7 : Type := Puiseux6 Complex

/-- **Main Unconditional Theorem 1 (Question 11, `q:fields`, second subquestion)**:
    In characteristic 0, `K7 = Puiseux6(ℂ) = ⋃_{k ≥ 0} ℂ((t^{1/6^k}))` satisfies
    `K7 ∈ F_2` and `K7 ∉ F_3`! Hence `F_2 ⊈ F_3`, and the class `F_n` depends on `n`. -/
theorem K7_in_F2_and_not_in_F3 : InF2 K7 ∧ ¬ InF3 K7 := by
  obtain ⟨ω, hω⟩ := Complex_exists_omega
  exact puiseux6_inF2_and_not_inF3 ω hω Complex_has_sqrt Complex_has_cbrt

/-- Existential form of the unconditional separation `F_2 ⊈ F_3`. -/
theorem question11_F2_not_subset_F3 : ∃ (K : Type) (_ : Field K), InF2 K ∧ ¬ InF3 K :=
  ⟨K7, inferInstance, K7_in_F2_and_not_in_F3⟩

/-- **Bonus Unconditional Theorem (Conjecture 6, `c:uniqueidemp`, dimension 3 over `ℂ`)**:
    For every `m ∈ {2, 3, 4, 5, 6, 7, 8}`, there exists a 3-dimensional perfect complex
    evolution algebra having EXACTLY `m` distinct idempotents. -/
theorem conjecture6_dim3_complex (m : Nat) (hm1 : 2 ≤ m) (hm2 : m ≤ 8) :
    ∃ A : EvoAlg3 Complex, A.IsPerfect ∧ A.HasExactIdempCount m := by
  obtain ⟨ω, hω⟩ := Complex_exists_omega
  exact conjecture6_dim3 ω hω Complex_has_sqrt m hm1 hm2

end RealAndComplex

end EvolutionQ11

#print axioms EvolutionQ11.question11_F2_not_subset_F3
#print axioms EvolutionQ11.K7_in_F2_and_not_in_F3
#print axioms EvolutionQ11.puiseux6_inF2_and_not_inF3
#print axioms EvolutionQ11.not_inF3_of_valuation
#print axioms EvolutionQ11.inF2_of_monic_cubic_roots
#print axioms EvolutionQ11.not_inF2_of_no_cbrt
#print axioms EvolutionQ11.evo3CircClean_zero_unique_idemp
#print axioms EvolutionQ11.evo3CircClean_nonzero_idemp_eq7
#print axioms EvolutionQ11.conjecture6_dim3
#print axioms EvolutionQ11.conjecture6_dim3_complex

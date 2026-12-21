/-
  Complete Resolution of Open Problem 39 from:
    A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
    "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
    Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
    DOI: 10.54216/jnfs.030204.

  Open Problem 39:
    "Find irreducible polynomials in an n-cyclic refined neutrosophic ring."

  Self-contained pure Lean 4 (Init-only, zero external imports, standard axioms only).
-/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace NeutrosophicIrreduciblePoly

/-! ## Section 1: Core Commutative Ring and Field Infrastructure -/

class CRing (R : Type u) where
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
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Positive natural number typeclass so `CRing` / `NontrivialCRing` instances
    on `CyclicGroupRing R n`, `NCRing R n`, and `TruncPoly K q` synthesize automatically. -/
class PosNat (n : Nat) : Prop where
  pos : 0 < n

instance (n : Nat) : PosNat (n + 1) := ⟨Nat.zero_lt_succ n⟩

instance (R : Type u) [CRing R] : Zero R := ⟨CRing.zero⟩
instance (R : Type u) [CRing R] : One R := ⟨CRing.one⟩
instance (R : Type u) [CRing R] : Add R := ⟨CRing.add⟩
instance (R : Type u) [CRing R] : Neg R := ⟨CRing.neg⟩
instance (R : Type u) [CRing R] : Sub R := ⟨fun a b => CRing.add a (CRing.neg b)⟩
instance (R : Type u) [CRing R] : Mul R := ⟨CRing.mul⟩

def rpow {R : Type u} [CRing R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow a n * a

def natCast {R : Type u} [CRing R] : Nat → R
  | 0 => 0
  | n + 1 => natCast n + 1

section CRingLemmas
variable {R : Type u} [CRing R]

theorem add_assoc' (a b c : R) : a + b + c = a + (b + c) := CRing.add_assoc a b c
theorem add_comm' (a b : R) : a + b = b + a := CRing.add_comm a b
theorem zero_add' (a : R) : 0 + a = a := CRing.zero_add a
theorem add_zero' (a : R) : a + 0 = a := by rw [add_comm', zero_add']
theorem add_neg' (a : R) : a + (-a) = 0 := CRing.add_neg a
theorem neg_add' (a : R) : (-a) + a = 0 := by rw [add_comm', add_neg']
theorem mul_assoc' (a b c : R) : a * b * c = a * (b * c) := CRing.mul_assoc a b c
theorem mul_comm' (a b : R) : a * b = b * a := CRing.mul_comm a b
theorem one_mul' (a : R) : 1 * a = a := CRing.one_mul a
theorem mul_one' (a : R) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : R) : a * (b + c) = a * b + a * c := CRing.left_distrib a b c
theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc', ← add_assoc', neg_add', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm' a c, add_comm' b c] at h
  exact add_left_cancel' h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a)
  rw [add_neg', h]

theorem neg_zero' : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (zero_add' 0)

theorem neg_neg' (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add' a)

theorem neg_add_distrib (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc', ← add_assoc' b (-a), add_comm' b (-a), add_assoc' (-a) b, ← add_assoc']
    _ = 0 + 0 := by rw [add_neg', add_neg']
    _ = 0 := zero_add' 0

theorem mul_zero' (a : R) : a * 0 = 0 := by
  apply add_left_cancel' (a := a * 0)
  rw [← left_distrib', zero_add', add_zero']

theorem zero_mul' (a : R) : 0 * a = 0 := by
  rw [mul_comm', mul_zero']

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib', add_neg', mul_zero']

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm', mul_neg', mul_comm']

theorem neg_mul_neg' (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem sub_def' (a b : R) : a - b = a + (-b) := rfl

theorem sub_self' (a : R) : a - a = 0 := add_neg' a

theorem sub_eq_zero_iff (a b : R) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a + (-b) + b = 0 + b := congrArg (· + b) h
    rw [add_assoc', neg_add', add_zero', zero_add'] at h1
    exact h1
  · intro h
    rw [h, sub_self']

theorem rpow_zero (a : R) : rpow a 0 = 1 := rfl
theorem rpow_succ (a : R) (n : Nat) : rpow a (n + 1) = rpow a n * a := rfl
theorem rpow_one (a : R) : rpow a 1 = a := one_mul' a

theorem rpow_add (a : R) (m n : Nat) : rpow a (m + n) = rpow a m * rpow a n := by
  induction n with
  | zero => rw [Nat.add_zero, rpow_zero, mul_one']
  | succ n ih =>
    rw [Nat.add_succ, rpow_succ, ih, rpow_succ, mul_assoc']

theorem rpow_mul_distrib (a b : R) (n : Nat) : rpow (a * b) n = rpow a n * rpow b n := by
  induction n with
  | zero => simp [rpow, one_mul']
  | succ n ih =>
    rw [rpow_succ, rpow_succ, rpow_succ, ih]
    rw [mul_assoc', mul_assoc']
    congr 1
    rw [← mul_assoc', mul_comm' (rpow b n) a, mul_assoc']

theorem natCast_add (m n : Nat) : (natCast (m + n) : R) = natCast m + natCast n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (add_zero' _).symm
  | succ n ih => rw [Nat.add_succ, natCast, ih, natCast, add_assoc']

theorem natCast_mul (m n : Nat) : (natCast (m * n) : R) = natCast m * natCast n := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (mul_zero' _).symm
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, left_distrib', mul_one']

end CRingLemmas

class NontrivialCRing (R : Type u) extends CRing R where
  one_ne_zero : (1 : R) ≠ 0

class Field (F : Type u) extends NontrivialCRing F where
  inv : F → F
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

section FieldLemmas
variable {F : Type u} [Field F]

theorem mul_inv_cancel' {a : F} (h : a ≠ 0) : a * Field.inv a = 1 :=
  Field.mul_inv_cancel a h

theorem inv_mul_cancel' {a : F} (h : a ≠ 0) : Field.inv a * a = 1 := by
  rw [mul_comm', mul_inv_cancel' h]

theorem field_mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : Field.inv a * (a * b) = Field.inv a * 0 := congrArg (Field.inv a * ·) h
    rw [← mul_assoc', inv_mul_cancel' ha, one_mul', mul_zero'] at h1
    exact h1

end FieldLemmas

/-! ### Units, Irreducibility, Homomorphisms, and Isomorphisms -/

def IsUnit {R : Type u} [CRing R] (a : R) : Prop :=
  ∃ b : R, a * b = 1

def Irreducible {R : Type u} [CRing R] (p : R) : Prop :=
  p ≠ 0 ∧ ¬ IsUnit p ∧ ∀ a b : R, p = a * b → IsUnit a ∨ IsUnit b

def IsNilpotent {R : Type u} [CRing R] (a : R) : Prop :=
  ∃ k : Nat, rpow a k = 0

def IsReduced (R : Type u) [CRing R] : Prop :=
  ∀ a : R, IsNilpotent a → a = 0

section UnitIrredLemmas
variable {R : Type u} [CRing R]

theorem isUnit_one : IsUnit (1 : R) := ⟨1, one_mul' 1⟩

theorem isUnit_mul {a b : R} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a * b) := by
  rcases ha with ⟨a', ha'⟩
  rcases hb with ⟨b', hb'⟩
  refine ⟨b' * a', ?_⟩
  rw [mul_assoc', ← mul_assoc' b b', hb', one_mul', ha']

theorem isUnit_of_mul_isUnit_left {a b : R} (h : IsUnit (a * b)) : IsUnit a := by
  rcases h with ⟨c, hc⟩
  exact ⟨b * c, by rw [← mul_assoc', hc]⟩

theorem isUnit_of_mul_isUnit_right {a b : R} (h : IsUnit (a * b)) : IsUnit b := by
  rw [mul_comm'] at h
  exact isUnit_of_mul_isUnit_left h

theorem irreducible_mul_unit {p u : R} (hp : Irreducible p) (hu : IsUnit u) :
    Irreducible (p * u) := by
  rcases hu with ⟨v, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 : p * u * v = 0 * v := congrArg (· * v) h0
    rw [mul_assoc', hv, mul_one', zero_mul'] at h1
    exact hp.1 h1
  · intro hpu
    exact hp.2.1 (isUnit_of_mul_isUnit_left hpu)
  · intro a b hab
    have hpab : p = a * (b * v) := by
      have h1 : p * u * v = a * b * v := congrArg (· * v) hab
      rw [mul_assoc' p u v, hv, mul_one', mul_assoc' a b v] at h1
      exact h1
    rcases hp.2.2 a (b * v) hpab with ha | hbv
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hbv)

end UnitIrredLemmas

theorem not_isUnit_zero {R : Type u} [NontrivialCRing R] : ¬ IsUnit (0 : R) := by
  rintro ⟨b, hb⟩
  rw [zero_mul'] at hb
  exact NontrivialCRing.one_ne_zero hb.symm

theorem field_isUnit_iff {F : Type u} [Field F] (a : F) : IsUnit a ↔ a ≠ 0 := by
  constructor
  · intro hu ha
    rw [ha] at hu
    exact not_isUnit_zero hu
  · intro ha
    exact ⟨Field.inv a, mul_inv_cancel' ha⟩

structure RingHom (A : Type u) (B : Type v) [CRing A] [CRing B] where
  toFun : A → B
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y : A, toFun (x * y) = toFun x * toFun y

theorem RingHom.map_neg {A : Type u} {B : Type v} [CRing A] [CRing B]
    (f : RingHom A B) (x : A) : f.toFun (-x) = -(f.toFun x) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← f.map_add, add_neg', f.map_zero]

theorem RingHom.map_sub {A : Type u} {B : Type v} [CRing A] [CRing B]
    (f : RingHom A B) (x y : A) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_def', f.map_add, f.map_neg, sub_def']

theorem RingHom.map_isUnit {A : Type u} {B : Type v} [CRing A] [CRing B]
    (f : RingHom A B) {x : A} (hx : IsUnit x) : IsUnit (f.toFun x) := by
  rcases hx with ⟨y, hy⟩
  exact ⟨f.toFun y, by rw [← f.map_mul, hy, f.map_one]⟩

theorem RingHom.map_rpow {A : Type u} {B : Type v} [CRing A] [CRing B]
    (f : RingHom A B) (x : A) (k : Nat) : f.toFun (rpow x k) = rpow (f.toFun x) k := by
  induction k with
  | zero => exact f.map_one
  | succ k ih => rw [rpow_succ, f.map_mul, ih, rpow_succ]

structure RingEquiv (A : Type u) (B : Type v) [CRing A] [CRing B] extends RingHom A B where
  invFun : B → A
  left_inv : ∀ x : A, invFun (toFun x) = x
  right_inv : ∀ y : B, toFun (invFun y) = y

def RingEquiv.symm {A : Type u} {B : Type v} [CRing A] [CRing B]
    (e : RingEquiv A B) : RingEquiv B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_zero := by
    have h := congrArg e.invFun e.map_zero
    rw [e.left_inv] at h
    exact h.symm
  map_one := by
    have h := congrArg e.invFun e.map_one
    rw [e.left_inv] at h
    exact h.symm
  map_add := fun x y => by
    have h : e.toFun (e.invFun (x + y)) = e.toFun (e.invFun x + e.invFun y) := by
      rw [e.right_inv, e.map_add, e.right_inv, e.right_inv]
    have h2 := congrArg e.invFun h
    rw [e.left_inv, e.left_inv] at h2
    exact h2
  map_mul := fun x y => by
    have h : e.toFun (e.invFun (x * y)) = e.toFun (e.invFun x * e.invFun y) := by
      rw [e.right_inv, e.map_mul, e.right_inv, e.right_inv]
    have h2 := congrArg e.invFun h
    rw [e.left_inv, e.left_inv] at h2
    exact h2

def RingEquiv.trans {A : Type u} {B : Type v} {C : Type w} [CRing A] [CRing B] [CRing C]
    (e1 : RingEquiv A B) (e2 : RingEquiv B C) : RingEquiv A C where
  toFun := fun x => e2.toFun (e1.toFun x)
  invFun := fun z => e1.invFun (e2.invFun z)
  left_inv := fun x => by rw [e2.left_inv, e1.left_inv]
  right_inv := fun z => by rw [e1.right_inv, e2.right_inv]
  map_zero := by rw [e1.map_zero, e2.map_zero]
  map_one := by rw [e1.map_one, e2.map_one]
  map_add := fun x y => by rw [e1.map_add, e2.map_add]
  map_mul := fun x y => by rw [e1.map_mul, e2.map_mul]

theorem RingEquiv.isUnit_iff {A : Type u} {B : Type v} [CRing A] [CRing B]
    (e : RingEquiv A B) (x : A) : IsUnit x ↔ IsUnit (e.toFun x) := by
  constructor
  · exact e.toRingHom.map_isUnit
  · intro h
    have h2 := e.symm.toRingHom.map_isUnit h
    simpa [RingEquiv.symm, e.left_inv] using h2

private theorem RingEquiv.irreducible_mp {A : Type u} {B : Type v} [CRing A] [CRing B]
    (e : RingEquiv A B) {x : A} (hx : Irreducible x) : Irreducible (e.toFun x) := by
  rcases hx with ⟨hx0, hxu, hxf⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hx0
    have h1 : e.symm.toFun (e.toFun x) = e.symm.toFun 0 := congrArg e.symm.toFun h0
    rw [e.symm.map_zero] at h1
    simpa [RingEquiv.symm, e.left_inv] using h1
  · intro hu
    exact hxu ((e.isUnit_iff x).mpr hu)
  · intro a b hab
    have h1 : x = e.symm.toFun a * e.symm.toFun b := by
      have h2 := congrArg e.symm.toFun hab
      rw [e.symm.map_mul] at h2
      simpa [RingEquiv.symm, e.left_inv] using h2
    rcases hxf (e.symm.toFun a) (e.symm.toFun b) h1 with ha | hb
    · left
      have := (e.isUnit_iff (e.symm.toFun a)).mp ha
      simpa [RingEquiv.symm, e.right_inv] using this
    · right
      have := (e.isUnit_iff (e.symm.toFun b)).mp hb
      simpa [RingEquiv.symm, e.right_inv] using this

theorem RingEquiv.irreducible_iff {A : Type u} {B : Type v} [CRing A] [CRing B]
    (e : RingEquiv A B) (x : A) : Irreducible x ↔ Irreducible (e.toFun x) := by
  constructor
  · exact e.irreducible_mp
  · intro h
    have h2 := e.symm.irreducible_mp h
    simpa [RingEquiv.symm, e.left_inv] using h2

/-! ### Finite Sums -/

def natSum {R : Type u} [CRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

section NatSumLemmas
variable {R : Type u} [CRing R]

theorem natSum_zero (f : Nat → R) : natSum 0 f = 0 := rfl
theorem natSum_succ (n : Nat) (f : Nat → R) : natSum (n + 1) f = natSum n f + f n := rfl

theorem natSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_succ, natSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natSum_eq_zero {n : Nat} {f : Nat → R} (h : ∀ i, i < n → f i = 0) :
    natSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero']

theorem natSum_add (n : Nat) (f g : Nat → R) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => exact (add_zero' 0).symm
  | succ n ih =>
    rw [natSum_succ, natSum_succ, natSum_succ, ih]
    rw [add_assoc', add_assoc']
    congr 1
    rw [← add_assoc', add_comm' (natSum n g) (f n), add_assoc']

theorem natSum_neg (n : Nat) (f : Nat → R) :
    natSum n (fun i => -(f i)) = -(natSum n f) := by
  induction n with
  | zero => exact neg_zero'.symm
  | succ n ih =>
    rw [natSum_succ, natSum_succ, ih, neg_add_distrib]

theorem natSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => exact (mul_zero' c).symm
  | succ n ih => rw [natSum_succ, natSum_succ, ih, left_distrib']

theorem natSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    natSum n (fun i => f i * c) = natSum n f * c := by
  induction n with
  | zero => exact (zero_mul' c).symm
  | succ n ih => rw [natSum_succ, natSum_succ, ih, right_distrib']

theorem natSum_comm (m n : Nat) (f : Nat → Nat → R) :
    natSum m (fun i => natSum n (fun j => f i j)) =
    natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [natSum_zero]
    symm
    exact natSum_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    rw [natSum_succ, ih]
    symm
    calc natSum n (fun j => natSum m (fun i => f i j) + f m j)
        = natSum n (fun j => natSum m (fun i => f i j)) + natSum n (fun j => f m j) :=
          natSum_add n _ _

theorem natSum_succ_left (n : Nat) (f : Nat → R) :
    natSum (n + 1) f = f 0 + natSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [natSum, zero_add', add_zero']
  | succ n ih =>
    rw [natSum_succ, ih, natSum_succ, add_assoc']

theorem natSum_reverse (n : Nat) (f : Nat → R) :
    natSum n (fun i => f (n - 1 - i)) = natSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_succ_left]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hcongr : natSum n (fun i => f (n + 1 - 1 - (i + 1))) = natSum n (fun i => f (n - 1 - i)) := by
      apply natSum_congr
      intro i hi
      congr 1
      omega
    rw [hcongr, ih, natSum_succ, add_comm']

theorem natSum_map {A : Type u} {B : Type v} [CRing A] [CRing B]
    (φ : RingHom A B) (n : Nat) (f : Nat → A) :
    φ.toFun (natSum n f) = natSum n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ n ih => rw [natSum_succ, φ.map_add, ih, natSum_succ]

theorem natSum_single (n k : Nat) (hk : k < n) (f : Nat → R)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) :
    natSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [natSum_succ]
    by_cases hkn : k = n
    · subst hkn
      rw [natSum_eq_zero (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add']
    · have hk' : k < n := by omega
      rw [ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 n (Nat.lt_succ_self n) (Ne.symm hkn), add_zero']

end NatSumLemmas

/-! ## Section 2: Direct Product & Finite Product Irreducibility Theorems -/

instance prodCRing (A : Type u) (B : Type v) [CRing A] [CRing B] : CRing (A × B) where
  zero := (0, 0)
  one := (1, 1)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := fun x y => (x.1 * y.1, x.2 * y.2)
  add_assoc := fun a b c => Prod.ext (add_assoc' _ _ _) (add_assoc' _ _ _)
  add_comm := fun a b => Prod.ext (add_comm' _ _) (add_comm' _ _)
  zero_add := fun a => Prod.ext (zero_add' _) (zero_add' _)
  add_neg := fun a => Prod.ext (add_neg' _) (add_neg' _)
  mul_assoc := fun a b c => Prod.ext (mul_assoc' _ _ _) (mul_assoc' _ _ _)
  mul_comm := fun a b => Prod.ext (mul_comm' _ _) (mul_comm' _ _)
  one_mul := fun a => Prod.ext (one_mul' _) (one_mul' _)
  left_distrib := fun a b c => Prod.ext (left_distrib' _ _ _) (left_distrib' _ _ _)

instance prodNontrivialCRing (A : Type u) (B : Type v) [NontrivialCRing A] [CRing B] :
    NontrivialCRing (A × B) where
  one_ne_zero := fun h => NontrivialCRing.one_ne_zero (congrArg Prod.fst h)

theorem prod_isUnit_iff {A : Type u} {B : Type v} [CRing A] [CRing B] (a : A) (b : B) :
    IsUnit (a, b) ↔ IsUnit a ∧ IsUnit b := by
  constructor
  · rintro ⟨⟨a', b'⟩, h⟩
    exact ⟨⟨a', congrArg Prod.fst h⟩, ⟨b', congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    exact ⟨(a', b'), Prod.ext ha' hb'⟩

/-- **Theorem (Exact Product Irreducibility Criterion):**
    In the direct product `A × B` of any two nontrivial commutative rings,
    `(a, b)` is irreducible if and only if either `a` is irreducible in `A` and `b` is a unit in `B`,
    or `a` is a unit in `A` and `b` is irreducible in `B`. -/
theorem prod_irreducible_iff {A : Type u} {B : Type v}
    [NontrivialCRing A] [NontrivialCRing B] (a : A) (b : B) :
    Irreducible (a, b) ↔ (Irreducible a ∧ IsUnit b) ∨ (IsUnit a ∧ Irreducible b) := by
  constructor
  · rintro ⟨hab0, habu, habf⟩
    have hsplit : (a, b) = (a, (1 : B)) * ((1 : A), b) :=
      Prod.ext (mul_one' a).symm (one_mul' b).symm
    rcases habf (a, 1) (1, b) hsplit with ha1 | h1b
    · right
      have ha : IsUnit a := ((prod_isUnit_iff a 1).mp ha1).1
      refine ⟨ha, ?_, ?_, ?_⟩
      · intro hb0
        subst hb0
        have hzero : (a, (0 : B)) = ((1 : A), (0 : B)) * (a, (0 : B)) :=
          Prod.ext (one_mul' a).symm (zero_mul' 0).symm
        rcases habf (1, 0) (a, 0) hzero with h1 | h2
        · exact not_isUnit_zero ((prod_isUnit_iff 1 (0 : B)).mp h1).2
        · exact not_isUnit_zero ((prod_isUnit_iff a (0 : B)).mp h2).2
      · intro hb
        exact habu ((prod_isUnit_iff a b).mpr ⟨ha, hb⟩)
      · intro b1 b2 hbb
        have hfact : (a, b) = (a, b1) * (1, b2) :=
          Prod.ext (mul_one' a).symm hbb
        rcases habf (a, b1) (1, b2) hfact with h1 | h2
        · exact Or.inl ((prod_isUnit_iff a b1).mp h1).2
        · exact Or.inr ((prod_isUnit_iff 1 b2).mp h2).2
    · left
      have hb : IsUnit b := ((prod_isUnit_iff 1 b).mp h1b).2
      refine ⟨⟨?_, ?_, ?_⟩, hb⟩
      · intro ha0
        subst ha0
        have hzero : ((0 : A), b) = ((0 : A), (1 : B)) * ((0 : A), b) :=
          Prod.ext (zero_mul' 0).symm (one_mul' b).symm
        rcases habf (0, 1) (0, b) hzero with h1 | h2
        · exact not_isUnit_zero ((prod_isUnit_iff (0 : A) 1).mp h1).1
        · exact not_isUnit_zero ((prod_isUnit_iff (0 : A) b).mp h2).1
      · intro ha
        exact habu ((prod_isUnit_iff a b).mpr ⟨ha, hb⟩)
      · intro a1 a2 haa
        have hfact : (a, b) = (a1, b) * (a2, 1) :=
          Prod.ext haa (mul_one' b).symm
        rcases habf (a1, b) (a2, 1) hfact with h1 | h2
        · exact Or.inl ((prod_isUnit_iff a1 b).mp h1).1
        · exact Or.inr ((prod_isUnit_iff a2 1).mp h2).1
  · rintro (⟨⟨ha0, hau, haf⟩, hb⟩ | ⟨ha, ⟨hb0, hbu, hbf⟩⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro h; exact ha0 (congrArg Prod.fst h)
      · intro hu; exact hau ((prod_isUnit_iff a b).mp hu).1
      · intro x y hxy
        have h1 : a = x.1 * y.1 := congrArg Prod.fst hxy
        have h2 : b = x.2 * y.2 := congrArg Prod.snd hxy
        have hx2 : IsUnit x.2 := isUnit_of_mul_isUnit_left (h2 ▸ hb)
        have hy2 : IsUnit y.2 := isUnit_of_mul_isUnit_right (h2 ▸ hb)
        rcases haf x.1 y.1 h1 with hx1 | hy1
        · exact Or.inl ((prod_isUnit_iff x.1 x.2).mpr ⟨hx1, hx2⟩)
        · exact Or.inr ((prod_isUnit_iff y.1 y.2).mpr ⟨hy1, hy2⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro h; exact hb0 (congrArg Prod.snd h)
      · intro hu; exact hbu ((prod_isUnit_iff a b).mp hu).2
      · intro x y hxy
        have h1 : a = x.1 * y.1 := congrArg Prod.fst hxy
        have h2 : b = x.2 * y.2 := congrArg Prod.snd hxy
        have hx1 : IsUnit x.1 := isUnit_of_mul_isUnit_left (h1 ▸ ha)
        have hy1 : IsUnit y.1 := isUnit_of_mul_isUnit_right (h1 ▸ ha)
        rcases hbf x.2 y.2 h2 with hx2 | hy2
        · exact Or.inl ((prod_isUnit_iff x.1 x.2).mpr ⟨hx1, hx2⟩)
        · exact Or.inr ((prod_isUnit_iff y.1 y.2).mpr ⟨hy1, hy2⟩)

/-! ### Finite Product Rings `∀ i : Fin m, R i` -/

instance piCRing {m : Nat} (R : Fin m → Type u) [∀ i, CRing (R i)] : CRing (∀ i : Fin m, R i) where
  zero := fun _ => 0
  one := fun _ => 1
  add := fun f g i => f i + g i
  neg := fun f i => -(f i)
  mul := fun f g i => f i * g i
  add_assoc := fun a b c => funext fun i => add_assoc' _ _ _
  add_comm := fun a b => funext fun i => add_comm' _ _
  zero_add := fun a => funext fun i => zero_add' _
  add_neg := fun a => funext fun i => add_neg' _
  mul_assoc := fun a b c => funext fun i => mul_assoc' _ _ _
  mul_comm := fun a b => funext fun i => mul_comm' _ _
  one_mul := fun a => funext fun i => one_mul' _
  left_distrib := fun a b c => funext fun i => left_distrib' _ _ _

theorem pi_isUnit_iff {m : Nat} {R : Fin m → Type u} [∀ i, CRing (R i)]
    (f : ∀ i : Fin m, R i) : IsUnit f ↔ ∀ i : Fin m, IsUnit (f i) := by
  constructor
  · rintro ⟨g, hg⟩ i
    exact ⟨g i, congrFun hg i⟩
  · intro h
    refine ⟨fun i => Classical.choose (h i), funext fun i => Classical.choose_spec (h i)⟩

/-- **Theorem (Finite Product Irreducibility Criterion):**
    In a finite direct product `∏_{i : Fin m} R_i` of nontrivial commutative rings,
    `f` is irreducible if and only if there is a (necessarily unique) index `j` such that
    `f j` is irreducible in `R j` and `f i` is a unit in `R i` for all `i ≠ j`. -/
theorem pi_irreducible_iff {m : Nat} {R : Fin m → Type u} [∀ i, NontrivialCRing (R i)]
    (f : ∀ i : Fin m, R i) :
    Irreducible f ↔ ∃ j : Fin m, Irreducible (f j) ∧ ∀ i : Fin m, i ≠ j → IsUnit (f i) := by
  constructor
  · rintro ⟨hf0, hfu, hff⟩
    have hnotall : ∃ j : Fin m, ¬ IsUnit (f j) := by
      apply Classical.byContradiction
      intro hall
      apply hfu
      rw [pi_isUnit_iff]
      intro i
      apply Classical.byContradiction
      intro hni
      exact hall ⟨i, hni⟩
    rcases hnotall with ⟨j, hnj⟩
    refine ⟨j, ⟨?_, hnj, ?_⟩, ?_⟩
    · intro hfj0
      -- Factor f = e_j * f where e_j is 0 at j and 1 elsewhere
      let e : ∀ i : Fin m, R i := fun i => if i = j then 0 else 1
      have hfac : f = e * f := by
        funext i
        change f i = e i * f i
        by_cases hij : i = j
        · subst hij; simp [e, hfj0, zero_mul']
        · simp [e, hij, one_mul']
      rcases hff e f hfac with he | hf'
      · have hej : IsUnit (e j) := (pi_isUnit_iff e).mp he j
        simp [e] at hej
        exact not_isUnit_zero hej
      · exact hfu hf'
    · intro a b hab
      let g : ∀ i : Fin m, R i := fun i => if h : i = j then h ▸ a else f i
      let k : ∀ i : Fin m, R i := fun i => if h : i = j then h ▸ b else 1
      have hfac : f = g * k := by
        funext i
        change f i = g i * k i
        by_cases hij : i = j
        · subst hij; simp [g, k, hab]
        · simp [g, k, hij, mul_one']
      rcases hff g k hfac with hg | hk
      · have hgj := (pi_isUnit_iff g).mp hg j
        simp [g] at hgj
        exact Or.inl hgj
      · have hkj := (pi_isUnit_iff k).mp hk j
        simp [k] at hkj
        exact Or.inr hkj
    · intro i hij
      let g : ∀ l : Fin m, R l := fun l => if l = j then f l else 1
      let k : ∀ l : Fin m, R l := fun l => if l = j then 1 else f l
      have hfac : f = g * k := by
        funext l
        change f l = g l * k l
        by_cases hlj : l = j
        · subst hlj; simp [g, k, mul_one']
        · simp [g, k, hlj, one_mul']
      rcases hff g k hfac with hg | hk
      · have hgj := (pi_isUnit_iff g).mp hg j
        simp [g] at hgj
        exact False.elim (hnj hgj)
      · have hki := (pi_isUnit_iff k).mp hk i
        simp [k, hij] at hki
        exact hki
  · rintro ⟨j, ⟨hfj0, hfju, hfjf⟩, hother⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact hfj0 (congrFun h0 j)
    · intro hu
      exact hfju ((pi_isUnit_iff f).mp hu j)
    · intro a b hab
      have hfj : f j = a j * b j := congrFun hab j
      rcases hfjf (a j) (b j) hfj with haj | hbj
      · left
        rw [pi_isUnit_iff]
        intro i
        by_cases hij : i = j
        · subst hij; exact haj
        · exact isUnit_of_mul_isUnit_left (congrFun hab i ▸ hother i hij)
      · right
        rw [pi_isUnit_iff]
        intro i
        by_cases hij : i = j
        · subst hij; exact hbj
        · exact isUnit_of_mul_isUnit_right (congrFun hab i ▸ hother i hij)

/-! ## Section 3: Polynomial Rings `Poly R` -/

structure Poly (R : Type u) [CRing R] where
  coeff : Nat → R
  finite_support : ∃ N : Nat, ∀ k : Nat, N ≤ k → coeff k = 0

namespace Poly

theorem ext {R : Type u} [CRing R] {p q : Poly R} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  congr
  exact funext h

def zero {R : Type u} [CRing R] : Poly R where
  coeff := fun _ => 0
  finite_support := ⟨0, fun _ _ => rfl⟩

def C {R : Type u} [CRing R] (a : R) : Poly R where
  coeff := fun k => if k = 0 then a else 0
  finite_support := ⟨1, fun k hk => by
    have : k ≠ 0 := by omega
    simp [this]⟩

def one {R : Type u} [CRing R] : Poly R := C 1

def X {R : Type u} [CRing R] : Poly R where
  coeff := fun k => if k = 1 then 1 else 0
  finite_support := ⟨2, fun k hk => by
    have : k ≠ 1 := by omega
    simp [this]⟩

def add {R : Type u} [CRing R] (p q : Poly R) : Poly R where
  coeff := fun k => p.coeff k + q.coeff k
  finite_support := by
    rcases p.finite_support with ⟨Np, hp⟩
    rcases q.finite_support with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun k hk => ?_⟩
    rw [hp k (Nat.le_trans (Nat.le_max_left _ _) hk),
        hq k (Nat.le_trans (Nat.le_max_right _ _) hk), add_zero']

def neg {R : Type u} [CRing R] (p : Poly R) : Poly R where
  coeff := fun k => -(p.coeff k)
  finite_support := by
    rcases p.finite_support with ⟨Np, hp⟩
    refine ⟨Np, fun k hk => ?_⟩
    rw [hp k hk, neg_zero']

def mul {R : Type u} [CRing R] (p q : Poly R) : Poly R where
  coeff := fun k => natSum (k + 1) (fun i => p.coeff i * q.coeff (k - i))
  finite_support := by
    rcases p.finite_support with ⟨Np, hp⟩
    rcases q.finite_support with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    apply natSum_eq_zero
    intro i hi
    by_cases hip : Np ≤ i
    · rw [hp i hip, zero_mul']
    · have hki : Nq ≤ k - i := by omega
      rw [hq (k - i) hki, mul_zero']

private theorem mul_assoc_aux {R : Type u} [CRing R] (p q r : Poly R) (k : Nat) :
    natSum (k + 1) (fun i => natSum (i + 1) (fun j => p.coeff j * q.coeff (i - j)) * r.coeff (k - i)) =
    natSum (k + 1) (fun j => p.coeff j * natSum (k - j + 1) (fun m => q.coeff m * r.coeff (k - j - m))) := by
  -- Express both sides as double sum over j ≤ k, i ≤ k with indicator j ≤ i
  have hL : natSum (k + 1) (fun i => natSum (i + 1) (fun j => p.coeff j * q.coeff (i - j)) * r.coeff (k - i)) =
            natSum (k + 1) (fun i => natSum (k + 1) (fun j => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (k - i) else 0)) := by
    apply natSum_congr
    intro i hi
    rw [← natSum_mul_right]
    have hsplit : ∀ m, i + 1 ≤ m →
        natSum m (fun j => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (k - i) else 0) =
        natSum (i + 1) (fun j => p.coeff j * q.coeff (i - j) * r.coeff (k - i)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hmi : m = i
        · subst hmi
          apply natSum_congr
          intro j hj
          have : j ≤ m := by omega
          simp [this]
        · have hle : i + 1 ≤ m := by omega
          rw [natSum_succ, ih hle]
          have hnot : ¬ (m ≤ i) := by omega
          simp [hnot, add_zero']
    exact (hsplit (k + 1) (by omega)).symm
  rw [hL, natSum_comm]
  apply natSum_congr
  intro j hj
  rw [← natSum_mul_left]
  -- Now compare ∑_{i=0}^k (if j ≤ i then p_j * q_{i-j} * r_{k-i} else 0)
  -- with ∑_{m=0}^{k-j} p_j * (q_m * r_{k-j-m})
  have hshift : ∀ t, j + t ≤ k + 1 →
      natSum (j + t) (fun i => if j ≤ i then p.coeff j * q.coeff (i - j) * r.coeff (k - i) else 0) =
      natSum t (fun m => p.coeff j * (q.coeff m * r.coeff (k - j - m))) := by
    intro t _
    induction t with
    | zero =>
      rw [Nat.add_zero, natSum_zero]
      apply natSum_eq_zero
      intro i hi
      have : ¬ (j ≤ i) := by omega
      simp [this]
    | succ t ih =>
      rw [Nat.add_succ, natSum_succ, natSum_succ, ih (by omega)]
      congr 1
      have hge : j ≤ j + t := by omega
      simp only [hge, ite_true]
      have h1 : j + t - j = t := by omega
      have h2 : k - (j + t) = k - j - t := by omega
      rw [h1, h2, mul_assoc']
  have hk : j + (k - j + 1) = k + 1 := by omega
  rw [← hk]
  exact hshift (k - j + 1) (by omega)

instance polyCRing (R : Type u) [CRing R] : CRing (Poly R) where
  zero := Poly.zero
  one := Poly.one
  add := Poly.add
  neg := Poly.neg
  mul := Poly.mul
  add_assoc := fun a b c => Poly.ext fun k => add_assoc' _ _ _
  add_comm := fun a b => Poly.ext fun k => add_comm' _ _
  zero_add := fun a => Poly.ext fun k => zero_add' _
  add_neg := fun a => Poly.ext fun k => add_neg' _
  mul_assoc := fun a b c => Poly.ext fun k => mul_assoc_aux a b c k
  mul_comm := fun a b => Poly.ext fun k => by
    change natSum (k + 1) (fun i => a.coeff i * b.coeff (k - i)) =
           natSum (k + 1) (fun i => b.coeff i * a.coeff (k - i))
    rw [← natSum_reverse (k + 1) (fun i => b.coeff i * a.coeff (k - i))]
    apply natSum_congr
    intro i hi
    have h1 : k + 1 - 1 - i = k - i := by omega
    have h2 : k - (k - i) = i := by omega
    rw [h1, h2, mul_comm']
  one_mul := fun a => Poly.ext fun k => by
    change natSum (k + 1) (fun i => (if i = 0 then (1 : R) else 0) * a.coeff (k - i)) = a.coeff k
    rw [natSum_single (k + 1) 0 (Nat.zero_lt_succ k)]
    · simp [one_mul']
    · intro i _ hi; simp [hi, zero_mul']
  left_distrib := fun a b c => Poly.ext fun k => by
    change natSum (k + 1) (fun i => a.coeff i * (b.coeff (k - i) + c.coeff (k - i))) =
           natSum (k + 1) (fun i => a.coeff i * b.coeff (k - i)) +
           natSum (k + 1) (fun i => a.coeff i * c.coeff (k - i))
    rw [← natSum_add]
    apply natSum_congr
    intro i _
    exact left_distrib' _ _ _

instance polyNontrivialCRing (R : Type u) [NontrivialCRing R] : NontrivialCRing (Poly R) where
  one_ne_zero := fun h => by
    have h0 : (1 : Poly R).coeff 0 = (0 : Poly R).coeff 0 := congrArg (fun p => p.coeff 0) h
    exact NontrivialCRing.one_ne_zero h0

theorem coeff_zero {R : Type u} [CRing R] (k : Nat) : (0 : Poly R).coeff k = 0 := rfl
theorem coeff_C {R : Type u} [CRing R] (a : R) (k : Nat) : (C a).coeff k = if k = 0 then a else 0 := rfl
theorem coeff_one {R : Type u} [CRing R] (k : Nat) : (1 : Poly R).coeff k = if k = 0 then 1 else 0 := rfl
theorem coeff_X {R : Type u} [CRing R] (k : Nat) : (X : Poly R).coeff k = if k = 1 then 1 else 0 := rfl
theorem coeff_add {R : Type u} [CRing R] (p q : Poly R) (k : Nat) : (p + q).coeff k = p.coeff k + q.coeff k := rfl
theorem coeff_neg {R : Type u} [CRing R] (p : Poly R) (k : Nat) : (-p).coeff k = -(p.coeff k) := rfl
theorem coeff_mul {R : Type u} [CRing R] (p q : Poly R) (k : Nat) :
    (p * q).coeff k = natSum (k + 1) (fun i => p.coeff i * q.coeff (k - i)) := rfl

theorem coeff_C_mul {R : Type u} [CRing R] (a : R) (p : Poly R) (k : Nat) :
    (C a * p).coeff k = a * p.coeff k := by
  rw [coeff_mul, natSum_single (k + 1) 0 (Nat.zero_lt_succ k)]
  · simp [coeff_C]
  · intro i _ hi; simp [coeff_C, hi, zero_mul']

theorem coeff_mul_zero {R : Type u} [CRing R] (p q : Poly R) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_mul, natSum, zero_add']

theorem C_add {R : Type u} [CRing R] (a b : R) : C (a + b) = C a + C b := by
  apply Poly.ext; intro k
  by_cases hk : k = 0
  · simp [coeff_C, coeff_add, hk]
  · simp [coeff_C, coeff_add, hk, add_zero']

theorem C_mul {R : Type u} [CRing R] (a b : R) : C (a * b) = C a * C b := by
  apply Poly.ext; intro k
  rw [coeff_C_mul, coeff_C, coeff_C]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, mul_zero']

theorem coeff_X_pow {R : Type u} [CRing R] (d k : Nat) :
    (rpow (X : Poly R) d).coeff k = if k = d then 1 else 0 := by
  induction d generalizing k with
  | zero => exact coeff_one k
  | succ d ih =>
    rw [rpow_succ, coeff_mul]
    by_cases hk : k = d + 1
    · subst hk
      rw [natSum_single (d + 1 + 1) d (by omega)]
      · simp [ih, coeff_X, one_mul']
      · intro i hi hne
        rw [ih i]
        simp [hne, zero_mul']
    · simp only [hk, ite_false]
      apply natSum_eq_zero
      intro i hi
      rw [ih i]
      by_cases hid : i = d
      · subst hid
        have hkd : k - i ≠ 1 := by omega
        rw [if_pos rfl, coeff_X, if_neg hkd, mul_zero']
      · rw [if_neg hid, zero_mul']

def C_hom (R : Type u) [CRing R] : RingHom R (Poly R) where
  toFun := C
  map_zero := Poly.ext fun k => by by_cases hk : k = 0 <;> simp [coeff_C, coeff_zero, hk]
  map_one := rfl
  map_add := C_add
  map_mul := C_mul

def evalZero (R : Type u) [CRing R] : RingHom (Poly R) R where
  toFun := fun p => p.coeff 0
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := coeff_mul_zero

def map {A : Type u} {B : Type v} [CRing A] [CRing B] (φ : RingHom A B) :
    RingHom (Poly A) (Poly B) where
  toFun := fun p => {
    coeff := fun k => φ.toFun (p.coeff k)
    finite_support := by
      rcases p.finite_support with ⟨N, hN⟩
      exact ⟨N, fun k hk => by rw [hN k hk, φ.map_zero]⟩
  }
  map_zero := Poly.ext fun _ => φ.map_zero
  map_one := Poly.ext fun k => by by_cases hk : k = 0 <;> simp [coeff_one, hk, φ.map_one, φ.map_zero]
  map_add := fun p q => Poly.ext fun _ => φ.map_add _ _
  map_mul := fun p q => Poly.ext fun k => by
    change φ.toFun (natSum (k + 1) (fun i => p.coeff i * q.coeff (k - i))) =
           natSum (k + 1) (fun i => φ.toFun (p.coeff i) * φ.toFun (q.coeff (k - i)))
    rw [natSum_map]
    apply natSum_congr
    intro i _
    exact φ.map_mul _ _

def mapEquiv {A : Type u} {B : Type v} [CRing A] [CRing B] (e : RingEquiv A B) :
    RingEquiv (Poly A) (Poly B) where
  toRingHom := map e.toRingHom
  invFun := (map e.symm.toRingHom).toFun
  left_inv := fun p => Poly.ext fun k => e.left_inv (p.coeff k)
  right_inv := fun q => Poly.ext fun k => e.right_inv (q.coeff k)

def prodEquiv (A : Type u) (B : Type v) [CRing A] [CRing B] :
    RingEquiv (Poly (A × B)) (Poly A × Poly B) where
  toFun := fun p => (
    { coeff := fun k => (p.coeff k).1
      finite_support := by
        rcases p.finite_support with ⟨N, hN⟩
        exact ⟨N, fun k hk => congrArg Prod.fst (hN k hk)⟩ },
    { coeff := fun k => (p.coeff k).2
      finite_support := by
        rcases p.finite_support with ⟨N, hN⟩
        exact ⟨N, fun k hk => congrArg Prod.snd (hN k hk)⟩ }
  )
  invFun := fun pq => {
    coeff := fun k => (pq.1.coeff k, pq.2.coeff k)
    finite_support := by
      rcases pq.1.finite_support with ⟨N1, h1⟩
      rcases pq.2.finite_support with ⟨N2, h2⟩
      refine ⟨max N1 N2, fun k hk => Prod.ext
        (h1 k (Nat.le_trans (Nat.le_max_left _ _) hk))
        (h2 k (Nat.le_trans (Nat.le_max_right _ _) hk))⟩
  }
  left_inv := fun p => Poly.ext fun _ => rfl
  right_inv := fun pq => Prod.ext (Poly.ext fun _ => rfl) (Poly.ext fun _ => rfl)
  map_zero := Prod.ext (Poly.ext fun _ => rfl) (Poly.ext fun _ => rfl)
  map_one := Prod.ext
    (Poly.ext fun k => by
      change (if k = 0 then ((1 : A), (1 : B)) else ((0 : A), (0 : B))).1 = if k = 0 then (1 : A) else 0
      by_cases hk : k = 0 <;> simp [hk])
    (Poly.ext fun k => by
      change (if k = 0 then ((1 : A), (1 : B)) else ((0 : A), (0 : B))).2 = if k = 0 then (1 : B) else 0
      by_cases hk : k = 0 <;> simp [hk])
  map_add := fun _ _ => Prod.ext (Poly.ext fun _ => rfl) (Poly.ext fun _ => rfl)
  map_mul := fun p q => by
    have h1 : ∀ n (f : Nat → A × B), (natSum n f).1 = natSum n (fun i => (f i).1) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ih =>
        change (natSum n f).1 + (f n).1 = natSum n (fun i => (f i).1) + (f n).1
        rw [ih]
    have h2 : ∀ n (f : Nat → A × B), (natSum n f).2 = natSum n (fun i => (f i).2) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ih =>
        change (natSum n f).2 + (f n).2 = natSum n (fun i => (f i).2) + (f n).2
        rw [ih]
    exact Prod.ext
      (Poly.ext fun k => h1 (k + 1) _)
      (Poly.ext fun k => h2 (k + 1) _)

def piEquiv {m : Nat} (R : Fin m → Type u) [∀ i, CRing (R i)] :
    RingEquiv (Poly (∀ i : Fin m, R i)) (∀ i : Fin m, Poly (R i)) where
  toFun := fun p i => {
    coeff := fun k => p.coeff k i
    finite_support := by
      rcases p.finite_support with ⟨N, hN⟩
      exact ⟨N, fun k hk => congrFun (hN k hk) i⟩
  }
  invFun := fun f => {
    coeff := fun k i => (f i).coeff k
    finite_support := by
      have hex : ∀ (r : Nat), r ≤ m →
          ∃ N : Nat, ∀ (i : Fin m), i.val < r → ∀ k, N ≤ k → (f i).coeff k = 0 := by
        intro r
        induction r with
        | zero => intro _; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ r ih =>
          intro hr
          rcases ih (by omega) with ⟨N1, hN1⟩
          rcases (f ⟨r, by omega⟩).finite_support with ⟨N2, hN2⟩
          refine ⟨max N1 N2, fun i hi k hk => ?_⟩
          by_cases hir : i.val < r
          · exact hN1 i hir k (Nat.le_trans (Nat.le_max_left _ _) hk)
          · have heq : i = ⟨r, Nat.lt_of_succ_le hr⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hir))
            rw [heq]
            exact hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
      rcases hex m (Nat.le_refl m) with ⟨N, hN⟩
      exact ⟨N, fun k hk => funext fun i => hN i i.isLt k hk⟩
  }
  left_inv := fun p => Poly.ext fun _ => funext fun _ => rfl
  right_inv := fun f => funext fun _ => Poly.ext fun _ => rfl
  map_zero := funext fun _ => Poly.ext fun _ => rfl
  map_one := funext fun i => Poly.ext fun k => by
    change (if k = 0 then (1 : ∀ j : Fin m, R j) else 0) i = if k = 0 then (1 : R i) else 0
    by_cases hk : k = 0 <;> simp [hk] <;> rfl
  map_add := fun _ _ => funext fun _ => Poly.ext fun _ => rfl
  map_mul := fun p q => funext fun i => Poly.ext fun k => by
    have heval : ∀ n (g : Nat → ∀ j : Fin m, R j), natSum n g i = natSum n (fun t => g t i) := by
      intro n g; induction n with
      | zero => rfl
      | succ n ih =>
        change (natSum n g i) + g n i = natSum n (fun t => g t i) + g n i
        rw [ih]
    exact heval (k + 1) _

/-! ### Polynomials over a Field: Degree, Units, and Integral Domain Property -/

/-- Find the largest index `< N` where `p.coeff k ≠ 0`, or `0` if none. -/
private theorem exists_top_coeff {F : Type u} [Field F] {p : Poly F} (hp : p ≠ 0) :
    ∃ d : Nat, p.coeff d ≠ 0 ∧ ∀ k : Nat, d < k → p.coeff k = 0 := by
  rcases p.finite_support with ⟨N, hN⟩
  suffices ∀ M : Nat, (∀ k, M ≤ k → p.coeff k = 0) →
      ∃ d : Nat, p.coeff d ≠ 0 ∧ ∀ k : Nat, d < k → p.coeff k = 0 from this N hN
  intro M
  induction M with
  | zero =>
    intro h0
    exfalso
    exact hp (Poly.ext fun k => h0 k (Nat.zero_le k))
  | succ M ih =>
    intro hM
    by_cases hlast : p.coeff M = 0
    · apply ih
      intro k hk
      by_cases hkm : k = M
      · subst hkm; exact hlast
      · exact hM k (by omega)
    · exact ⟨M, hlast, fun k hk => hM k (by omega)⟩

theorem field_mul_ne_zero {F : Type u} [Field F] {p q : Poly F} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 := by
  rcases exists_top_coeff hp with ⟨dp, hdp, hdp_gt⟩
  rcases exists_top_coeff hq with ⟨dq, hdq, hdq_gt⟩
  intro h0
  have hc : (p * q).coeff (dp + dq) = 0 := congrArg (fun r => r.coeff (dp + dq)) h0
  rw [coeff_mul] at hc
  have hsingle : natSum (dp + dq + 1) (fun i => p.coeff i * q.coeff (dp + dq - i)) =
      p.coeff dp * q.coeff dq := by
    rw [natSum_single (dp + dq + 1) dp (by omega)]
    · have : dp + dq - dp = dq := by omega
      rw [this]
    · intro i hi hne
      by_cases hlt : dp < i
      · rw [hdp_gt i hlt, zero_mul']
      · have hgt : dq < dp + dq - i := by omega
        rw [hdq_gt (dp + dq - i) hgt, mul_zero']
  rw [hsingle] at hc
  rcases field_mul_eq_zero hc with h1 | h2
  · exact hdp h1
  · exact hdq h2

theorem field_isUnit_iff {F : Type u} [Field F] (p : Poly F) :
    IsUnit p ↔ ∃ c : F, c ≠ 0 ∧ p = C c := by
  constructor
  · rintro ⟨q, hq⟩
    have hp0 : p ≠ 0 := by
      intro h; subst h; rw [zero_mul'] at hq
      exact NontrivialCRing.one_ne_zero hq.symm
    have hq0 : q ≠ 0 := by
      intro h; subst h; rw [mul_zero'] at hq
      exact NontrivialCRing.one_ne_zero hq.symm
    rcases exists_top_coeff hp0 with ⟨dp, hdp, hdp_gt⟩
    rcases exists_top_coeff hq0 with ⟨dq, hdq, hdq_gt⟩
    have htop : (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
      rw [coeff_mul, natSum_single (dp + dq + 1) dp (by omega)]
      · have : dp + dq - dp = dq := by omega
        rw [this]
      · intro i hi hne
        by_cases hlt : dp < i
        · rw [hdp_gt i hlt, zero_mul']
        · have hgt : dq < dp + dq - i := by omega
          rw [hdq_gt (dp + dq - i) hgt, mul_zero']
    have hne : (p * q).coeff (dp + dq) ≠ 0 := by
      rw [htop]
      intro h0
      rcases field_mul_eq_zero h0 with h1 | h2
      · exact hdp h1
      · exact hdq h2
    rw [hq, coeff_one] at hne
    have hsum0 : dp + dq = 0 := by
      by_cases h0 : dp + dq = 0
      · exact h0
      · rw [if_neg h0] at hne
        exact absurd rfl hne
    have hdp0 : dp = 0 := by omega
    subst hdp0
    refine ⟨p.coeff 0, hdp, Poly.ext fun k => ?_⟩
    by_cases hk : k = 0
    · subst hk; simp [coeff_C]
    · simp [coeff_C, hk, hdp_gt k (by omega)]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨C (Field.inv c), ?_⟩
    rw [← C_mul, mul_inv_cancel' hc]
    rfl

theorem field_irreducible_nonconst {F : Type u} [Field F] {p : Poly F} (hp : Irreducible p) :
    ¬ ∃ c : F, p = C c := by
  rintro ⟨c, rfl⟩
  by_cases hc : c = 0
  · subst hc
    exact hp.1 (Poly.ext fun k => by by_cases hk : k = 0 <;> simp [coeff_C, coeff_zero, hk])
  · exact hp.2.1 ((field_isUnit_iff (C c)).mpr ⟨c, hc, rfl⟩)

end Poly

/-! ## Section 4: Cyclic Group Ring `R[C_n]` and n-Cyclic Refined Neutrosophic Ring `R_n(I)` -/

section CyclicSumHelpers
variable {R : Type u} [CRing R]

theorem natSum_cyclic_succ {n : Nat} (hn : 0 < n) (f : Nat → R) :
    natSum n (fun i => f ((i + 1) % n)) = natSum n (fun i => f (i % n)) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [natSum_succ, natSum_succ_left]
    have hlast : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
    have hzero : 0 % (m + 1) = 0 := Nat.zero_mod (m + 1)
    rw [hlast, hzero, add_comm']

theorem natSum_cyclic_shift {n : Nat} (hn : 0 < n) (s : Nat) (f : Nat → R) :
    natSum n (fun i => f ((i + s) % n)) = natSum n (fun i => f (i % n)) := by
  induction s with
  | zero =>
    apply natSum_congr; intro i _; simp
  | succ s ih =>
    have hstep : natSum n (fun i => f ((i + (s + 1)) % n)) =
                 natSum n (fun i => f (((i + 1) % n + s) % n)) := by
      apply natSum_congr; intro i _
      congr 1
      have h1 : i + (s + 1) = (i + 1) + s := by omega
      rw [h1, Nat.mod_add_mod]
    rw [hstep]
    have h1 := natSum_cyclic_succ hn (fun j => f ((j + s) % n))
    rw [h1]
    have h2 : natSum n (fun i => f ((i % n + s) % n)) = natSum n (fun i => f ((i + s) % n)) := by
      apply natSum_congr; intro i _
      congr 1
      rw [Nat.mod_add_mod]
    rw [h2, ih]

theorem natSum_cyclic_neg {n : Nat} (hn : 0 < n) (f : Nat → R) :
    natSum n (fun i => f ((n - i) % n)) = natSum n (fun i => f (i % n)) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [natSum_succ_left, natSum_succ_left]
    have h0 : (m + 1 - 0) % (m + 1) = 0 := by simp
    have h0' : 0 % (m + 1) = 0 := Nat.zero_mod _
    rw [h0, h0']
    congr 1
    rw [← natSum_reverse m (fun i => f ((i + 1) % (m + 1)))]
    apply natSum_congr
    intro i hi
    congr 1
    have h1 : m + 1 - (i + 1) = m - 1 - i + 1 := by omega
    rw [h1]

end CyclicSumHelpers

/-- The cyclic group ring `R[C_n]` for `n ≥ 1`. -/
structure CyclicGroupRing (R : Type u) (n : Nat) where
  coeff : Fin n → R

namespace CyclicGroupRing

theorem ext {R : Type u} {n : Nat} {a b : CyclicGroupRing R n}
    (h : ∀ i : Fin n, a.coeff i = b.coeff i) : a = b := by
  cases a; cases b; congr; exact funext h

def get {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (a : CyclicGroupRing R n) (i : Nat) : R :=
  a.coeff ⟨i % n, Nat.mod_lt i hn⟩

theorem get_mod {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (a : CyclicGroupRing R n) (i : Nat) :
    a.get hn (i % n) = a.get hn i := by
  simp [get, Nat.mod_mod]

theorem get_fin {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (a : CyclicGroupRing R n) (i : Fin n) :
    a.get hn i.val = a.coeff i := by
  simp [get, Nat.mod_eq_of_lt i.isLt]

def zero {R : Type u} [CRing R] (n : Nat) : CyclicGroupRing R n := ⟨fun _ => 0⟩

def one {R : Type u} [CRing R] {n : Nat} (_hn : 0 < n) : CyclicGroupRing R n :=
  ⟨fun i => if i.val = 0 then 1 else 0⟩

def add {R : Type u} [CRing R] {n : Nat} (a b : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun i => a.coeff i + b.coeff i⟩

def neg {R : Type u} [CRing R] {n : Nat} (a : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun i => -(a.coeff i)⟩

def mul {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (a b : CyclicGroupRing R n) :
    CyclicGroupRing R n :=
  ⟨fun k => natSum n (fun i => a.get hn i * b.get hn (k.val + n - i))⟩

private theorem mul_comm_aux {R : Type u} [CRing R] {n : Nat} (hn : 0 < n)
    (a b : CyclicGroupRing R n) (k : Fin n) :
    natSum n (fun i => a.get hn i * b.get hn (k.val + n - i)) =
    natSum n (fun i => b.get hn i * a.get hn (k.val + n - i)) := by
  have h1 : natSum n (fun i => a.get hn i * b.get hn (k.val + n - i)) =
            natSum n (fun i => a.get hn (i % n) * b.get hn ((k.val + n - i % n) % n)) := by
    apply natSum_congr; intro i hi
    have him : i % n = i := Nat.mod_eq_of_lt hi
    rw [him, get_mod]
  rw [h1]
  have hstep1 : natSum n (fun i => b.get hn (i % n) * a.get hn ((k.val + n - i % n) % n)) =
                natSum n (fun i => b.get hn ((n - i) % n) * a.get hn ((k.val + n - (n - i) % n) % n)) := by
    have hneg := natSum_cyclic_neg hn (fun j => b.get hn (j % n) * a.get hn ((k.val + n - j % n) % n))
    simp only [Nat.mod_mod] at hneg
    exact hneg.symm
  have hstep2 : natSum n (fun i => b.get hn ((n - i) % n) * a.get hn ((k.val + n - (n - i) % n) % n)) =
                natSum n (fun i => b.get hn ((k.val + n - i % n) % n) * a.get hn (i % n)) := by
    have hs := natSum_cyclic_shift hn (n - k.val)
      (fun j => b.get hn ((n - j % n) % n) * a.get hn ((k.val + j % n) % n))
    simp only [Nat.mod_mod] at hs
    have hL : natSum n (fun i => b.get hn ((n - i) % n) * a.get hn ((k.val + n - (n - i) % n) % n)) =
              natSum n (fun i => b.get hn ((n - i % n) % n) * a.get hn ((k.val + i % n) % n)) := by
      apply natSum_congr; intro i hi
      have him : i % n = i := Nat.mod_eq_of_lt hi
      rw [him]
      congr 2
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hni : (n - i) % n = n - i := Nat.mod_eq_of_lt (by omega)
        rw [hni]
        have heq : k.val + n - (n - i) = k.val + i := by omega
        rw [heq]
    rw [hL, ← hs]
    apply natSum_congr; intro i hi
    have him : i % n = i := Nat.mod_eq_of_lt hi
    have hklt := k.isLt
    have hmod1 : (n - (i + (n - k.val)) % n) % n = (k.val + n - i % n) % n := by
      rw [him]
      by_cases hle : i < k.val
      · have h1 : (i + (n - k.val)) % n = i + (n - k.val) := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n - (i + (n - k.val)) = k.val - i := by omega
        have h3 : k.val + n - i = (k.val - i) + n := by omega
        rw [h2, h3, Nat.add_mod_right]
      · have h1 : i + (n - k.val) = (i - k.val) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - k.val < n)]
        have h2 : n - (i - k.val) = k.val + n - i := by omega
        rw [h2]
    have hmod2 : (k.val + (i + (n - k.val)) % n) % n = i % n := by
      rw [Nat.add_mod_mod]
      have h1 : k.val + (i + (n - k.val)) = i + n := by omega
      rw [h1, Nat.add_mod_right]
    rw [hmod1, hmod2]
  have hRHS : natSum n (fun i => b.get hn i * a.get hn (k.val + n - i)) =
              natSum n (fun i => b.get hn (i % n) * a.get hn ((k.val + n - i % n) % n)) := by
    apply natSum_congr; intro i hi
    have him : i % n = i := Nat.mod_eq_of_lt hi
    rw [him, get_mod]
  rw [hRHS, hstep1, hstep2]
  apply natSum_congr; intro i _
  exact mul_comm' _ _

private theorem mul_assoc_aux {R : Type u} [CRing R] {n : Nat} (hn : 0 < n)
    (a b c : CyclicGroupRing R n) (k : Fin n) :
    natSum n (fun i => natSum n (fun j => a.get hn j * b.get hn (i % n + n - j)) * c.get hn (k.val + n - i)) =
    natSum n (fun j => a.get hn j * natSum n (fun m => b.get hn m * c.get hn ((k.val + n - j) % n + n - m))) := by
  have hL : natSum n (fun i => natSum n (fun j => a.get hn j * b.get hn (i % n + n - j)) * c.get hn (k.val + n - i)) =
            natSum n (fun j => natSum n (fun i => a.get hn j * (b.get hn (i % n + n - j) * c.get hn (k.val + n - i)))) := by
    have h1 : natSum n (fun i => natSum n (fun j => a.get hn j * b.get hn (i % n + n - j)) * c.get hn (k.val + n - i)) =
              natSum n (fun i => natSum n (fun j => a.get hn j * (b.get hn (i % n + n - j) * c.get hn (k.val + n - i)))) := by
      apply natSum_congr; intro i _
      rw [← natSum_mul_right]
      apply natSum_congr; intro j _
      exact mul_assoc' _ _ _
    rw [h1, natSum_comm]
  rw [hL]
  apply natSum_congr; intro j hj
  rw [← natSum_mul_left]
  -- Reindex i = (m + j) % n via natSum_cyclic_shift
  have hshift := natSum_cyclic_shift hn j
    (fun m => b.get hn ((m % n + n - j) % n) * c.get hn ((k.val + n - m % n) % n))
  simp only [Nat.mod_mod] at hshift
  have hL2 : natSum n (fun i => a.get hn j * (b.get hn (i % n + n - j) * c.get hn (k.val + n - i))) =
             a.get hn j * natSum n (fun i => b.get hn ((i % n + n - j) % n) * c.get hn ((k.val + n - i % n) % n)) := by
    rw [← natSum_mul_left]
    apply natSum_congr; intro i hi
    have him : i % n = i := Nat.mod_eq_of_lt hi
    rw [him, get_mod, get_mod]
  rw [hL2, ← hshift, ← natSum_mul_left]
  apply natSum_congr; intro m hm
  congr 1
  have hklt := k.isLt
  have hmod1 : ((m + j) % n + n - j) % n = m % n := by
    by_cases hlt : m + j < n
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : m + j + n - j = m + n := by omega
      rw [h1, Nat.add_mod_right]
    · have h1 : m + j = (m + j - n) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m + j - n < n)]
      have h2 : m + j - n + n - j = m := by omega
      rw [h2]
  have hmod2 : (k.val + n - (m + j) % n) % n = ((k.val + n - j) % n + n - m) % n := by
    have hA : (k.val + n - (m + j) % n) % n = (k.val + 2 * n - j - m) % n := by
      by_cases hlt : m + j < n
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : k.val + 2 * n - j - m = (k.val + n - (m + j)) + n := by omega
        rw [h1, Nat.add_mod_right]
      · have h1 : m + j = (m + j - n) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m + j - n < n)]
        have h2 : k.val + n - (m + j - n) = k.val + 2 * n - j - m := by omega
        rw [h2]
    have hB : ((k.val + n - j) % n + n - m) % n = (k.val + 2 * n - j - m) % n := by
      by_cases hlt : k.val < j
      · rw [Nat.mod_eq_of_lt (by omega : k.val + n - j < n)]
        have h1 : k.val + n - j + n - m = k.val + 2 * n - j - m := by omega
        rw [h1]
      · have h1 : k.val + n - j = (k.val - j) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - j < n)]
        have h2 : k.val + 2 * n - j - m = (k.val - j + n - m) + n := by omega
        rw [h2, Nat.add_mod_right]
    rw [hA, hB]
  rw [← get_mod hn b m, ← get_mod hn c ((k.val + n - j) % n + n - m), ← hmod1, ← hmod2]

@[instance_reducible]
def mkCRing (R : Type u) [CRing R] (n : Nat) (hn : 0 < n) : CRing (CyclicGroupRing R n) where
  zero := zero n
  one := one hn
  add := add
  neg := neg
  mul := mul hn
  add_assoc := fun a b c => ext fun i => add_assoc' _ _ _
  add_comm := fun a b => ext fun i => add_comm' _ _
  zero_add := fun a => ext fun i => zero_add' _
  add_neg := fun a => ext fun i => add_neg' _
  mul_assoc := fun a b c => ext fun k => mul_assoc_aux hn a b c k
  mul_comm := fun a b => ext fun k => mul_comm_aux hn a b k
  one_mul := fun a => ext fun k => by
    change natSum n (fun i => (one hn).get hn i * a.get hn (k.val + n - i)) = a.coeff k
    rw [natSum_single n 0 hn]
    · simp only [one, get, Nat.zero_mod, ite_true, one_mul', Nat.sub_zero]
      have hmod : (k.val + n) % n = k.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      congr 1; exact Fin.ext hmod
    · intro i hi hne
      simp only [one, get, Nat.mod_eq_of_lt hi, hne, ite_false, zero_mul']
  left_distrib := fun a b c => ext fun k => by
    change natSum n (fun i => a.get hn i * (b.get hn (k.val + n - i) + c.get hn (k.val + n - i))) =
           natSum n (fun i => a.get hn i * b.get hn (k.val + n - i)) +
           natSum n (fun i => a.get hn i * c.get hn (k.val + n - i))
    rw [← natSum_add]
    apply natSum_congr; intro i _
    exact left_distrib' _ _ _

@[instance_reducible]
def mkNontrivialCRing (R : Type u) [NontrivialCRing R] (n : Nat) (hn : 0 < n) :
    NontrivialCRing (CyclicGroupRing R n) where
  toCRing := mkCRing R n hn
  one_ne_zero := fun h => by
    have h0 : (one hn).coeff ⟨0, hn⟩ = (zero n).coeff ⟨0, hn⟩ :=
      congrArg (fun x => x.coeff ⟨0, hn⟩) h
    exact NontrivialCRing.one_ne_zero h0

/-- Augmentation homomorphism `ε : R[C_n] → R`, sending `∑ c_i g^i ↦ ∑ c_i`. -/
def augmentation {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    @RingHom (CyclicGroupRing R n) R (mkCRing R n hn) _ :=
  letI := mkCRing R n hn
  { toFun := fun a => natSum n (fun i => a.get hn i)
    map_zero := natSum_eq_zero (fun _ _ => rfl)
    map_one := by
      rw [natSum_single n 0 hn]
      · change (if (0 % n) = 0 then (1 : R) else 0) = 1
        rw [Nat.zero_mod, if_pos rfl]
      · intro i hi hne
        change (if (i % n) = 0 then (1 : R) else 0) = 0
        rw [Nat.mod_eq_of_lt hi, if_neg hne]
    map_add := fun a b => by
      change natSum n (fun i => a.get hn i + b.get hn i) = _
      exact natSum_add n _ _
    map_mul := fun a b => by
      change natSum n (fun k => natSum n (fun i => a.get hn i * b.get hn (k % n + n - i))) =
             natSum n (fun i => a.get hn i) * natSum n (fun j => b.get hn j)
      rw [natSum_comm, ← natSum_mul_right]
      apply natSum_congr; intro i hi
      rw [natSum_mul_left]
      congr 1
      calc natSum n (fun k => b.get hn (k % n + n - i))
          = natSum n (fun k => b.get hn ((k + (n - i)) % n)) := by
              apply natSum_congr; intro k hk
              rw [← get_mod hn b]
              congr 1
              rw [Nat.mod_eq_of_lt hk]
              have : k + n - i = k + (n - i) := by omega
              rw [this]
        _ = natSum n (fun k => b.get hn (k % n)) :=
              natSum_cyclic_shift hn (n - i) (fun k => b.get hn k)
        _ = natSum n (fun k => b.get hn k) :=
              natSum_congr (fun k _ => get_mod hn b k) }

end CyclicGroupRing

/-- The n-cyclic refined neutrosophic ring `R_n(I)` (Basheer-Ahmad-Ali 2022, Def. [20]):
    elements are `a_0 + a_1 I_1 + ... + a_n I_n`, where `indet ⟨k, _⟩` stores `a_{k+1}`
    (so `indet ⟨n - 1, _⟩` is the coefficient of `I_n`), with `I_i I_j = I_{(i+j) mod n}`. -/
structure NCRing (R : Type u) (n : Nat) where
  a0 : R
  indet : Fin n → R

namespace NCRing

theorem ext {R : Type u} {n : Nat} {x y : NCRing R n}
    (h0 : x.a0 = y.a0) (hi : ∀ k : Fin n, x.indet k = y.indet k) : x = y := by
  cases x; cases y; congr; exact funext hi

def zero {R : Type u} [CRing R] (n : Nat) : NCRing R n := ⟨0, fun _ => 0⟩
def one {R : Type u} [CRing R] (n : Nat) : NCRing R n := ⟨1, fun _ => 0⟩
def add {R : Type u} [CRing R] {n : Nat} (x y : NCRing R n) : NCRing R n :=
  ⟨x.a0 + y.a0, fun k => x.indet k + y.indet k⟩
def neg {R : Type u} [CRing R] {n : Nat} (x : NCRing R n) : NCRing R n :=
  ⟨-(x.a0), fun k => -(x.indet k)⟩

def getIndet {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x : NCRing R n) (i : Nat) : R :=
  x.indet ⟨i % n, Nat.mod_lt i hn⟩

def mul {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x y : NCRing R n) : NCRing R n :=
  ⟨x.a0 * y.a0,
   fun k => x.a0 * y.indet k + x.indet k * y.a0 +
     natSum n (fun i => x.getIndet hn i * y.getIndet hn (k.val + 2 * n - i - 1))⟩

/-- Forward map `Φ : R_n(I) → R × R[C_n]`, sending
    `a_0 + ∑_{k=1}^n a_k I_k ↦ (a_0, (a_0 + a_n) e + ∑_{k=1}^{n-1} a_k g^k)`. -/
def toProd {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x : NCRing R n) :
    R × CyclicGroupRing R n :=
  (x.a0, ⟨fun j => if j.val = 0 then x.a0 + x.indet ⟨n - 1, by omega⟩
                   else x.indet ⟨j.val - 1, by omega⟩⟩)

/-- Inverse map `Φ⁻¹ : R × R[C_n] → R_n(I)`. -/
def ofProd {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (p : R × CyclicGroupRing R n) :
    NCRing R n :=
  ⟨p.1, fun k => if hk : k.val + 1 = n then p.2.coeff ⟨0, hn⟩ - p.1
                 else p.2.coeff ⟨k.val + 1, by omega⟩⟩

theorem ofProd_toProd {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x : NCRing R n) :
    ofProd hn (toProd hn x) = x := by
  refine ext rfl (fun k => ?_)
  dsimp [ofProd, toProd]
  have hklt := k.isLt
  by_cases hk : k.val + 1 = n
  · simp only [hk, dite_true, ite_true]
    have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkeq, sub_def', add_comm' x.a0, add_assoc', add_neg', add_zero']
  · simp only [hk, dite_false]
    have hne : k.val + 1 ≠ 0 := by omega
    simp only [hne, ite_false]

theorem toProd_ofProd {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (p : R × CyclicGroupRing R n) :
    toProd hn (ofProd hn p) = p := by
  refine Prod.ext rfl (CyclicGroupRing.ext fun j => ?_)
  dsimp [toProd, ofProd]
  have hjlt := j.isLt
  by_cases hj : j.val = 0
  · simp only [hj, ite_true]
    have hlast : n - 1 + 1 = n := by omega
    simp only [hlast, dite_true, sub_def']
    rw [add_comm' (p.2.coeff ⟨0, hn⟩) (-p.1), ← add_assoc', add_neg', zero_add']
    congr 1; exact Fin.ext (by dsimp; omega)
  · simp only [hj, ite_false]
    have hnot : ¬ (j.val - 1 + 1 = n) := by omega
    simp only [hnot, dite_false]
    congr 1; exact Fin.ext (by dsimp; omega)

theorem toProd_add {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x y : NCRing R n) :
    letI := CyclicGroupRing.mkCRing R n hn
    toProd hn (add x y) = toProd hn x + toProd hn y := by
  letI := CyclicGroupRing.mkCRing R n hn
  refine Prod.ext rfl (CyclicGroupRing.ext fun j => ?_)
  change (toProd hn (add x y)).2.coeff j = (toProd hn x).2.coeff j + (toProd hn y).2.coeff j
  dsimp [toProd, add]
  by_cases hj : j.val = 0
  · simp only [hj, ite_true]
    rw [add_assoc', add_assoc']
    congr 1
    rw [← add_assoc', add_comm' y.a0 (x.indet _), add_assoc']
  · simp only [hj, ite_false]

theorem toProd_mul {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x y : NCRing R n) :
    letI := CyclicGroupRing.mkCRing R n hn
    toProd hn (mul hn x y) = toProd hn x * toProd hn y := by
  letI := CyclicGroupRing.mkCRing R n hn
  refine Prod.ext rfl (CyclicGroupRing.ext fun j => ?_)
  change (toProd hn (mul hn x y)).2.coeff j =
         natSum n (fun i => (toProd hn x).2.get hn i * (toProd hn y).2.get hn (j.val + n - i))
  -- Split off i = 0 from the RHS sum and compare term-by-term with the shifted LHS sum
  -- Define shifted representation: for 0 ≤ r < n,
  --   (toProd x).2.get hn ((r + 1) % n) = x.getIndet hn r + (if r = n - 1 then x.a0 else 0)
  have hshift := natSum_cyclic_succ hn
    (fun i => (toProd hn x).2.get hn (i % n) * (toProd hn y).2.get hn ((j.val + n - i % n) % n))
  simp only [Nat.mod_mod] at hshift
  have hRHS_eq : natSum n (fun i => (toProd hn x).2.get hn i * (toProd hn y).2.get hn (j.val + n - i)) =
                 natSum n (fun i => (toProd hn x).2.get hn ((i + 1) % n) *
                                    (toProd hn y).2.get hn ((j.val + n - (i + 1) % n) % n)) := by
    rw [hshift]
    apply natSum_congr; intro i hi
    have him : i % n = i := Nat.mod_eq_of_lt hi
    rw [him, CyclicGroupRing.get_mod]
  rw [hRHS_eq]
  -- Let k be the indet index corresponding to j: k = (j + n - 1) % n
  let k : Fin n := ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
  have h_eval : ∀ (z : NCRing R n) (r : Nat), r < n →
      (toProd hn z).2.get hn ((r + 1) % n) =
      z.getIndet hn r + if r = n - 1 then z.a0 else 0 := by
    intro z r hr
    rw [CyclicGroupRing.get_mod]
    dsimp [CyclicGroupRing.get, toProd, getIndet]
    by_cases hrn : r = n - 1
    · subst hrn
      have h0 : (n - 1 + 1) % n = 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      simp only [h0, ite_true]
      rw [add_comm' z.a0]
      have hrm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt hr
      congr 1; congr 1; exact Fin.ext (by dsimp; exact hrm.symm)
    · have hlt : r + 1 < n := by omega
      have hmod : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt hlt
      have hne : r + 1 ≠ 0 := by omega
      have hrm : r % n = r := Nat.mod_eq_of_lt hr
      simp only [hmod, hne, hrn, ite_false, add_zero']
      congr 1; exact Fin.ext (by dsimp; omega)
  have h_eval2 : ∀ (z : NCRing R n) (r : Nat), r < n →
      (toProd hn z).2.get hn ((j.val + n - (r + 1) % n) % n) =
      z.getIndet hn (k.val + 2 * n - r - 1) + if r = k.val then z.a0 else 0 := by
    intro z r hr
    have hidx : (j.val + n - (r + 1) % n) % n = ((k.val + 2 * n - r - 1) % n + 1) % n := by
      have hjlt := j.isLt
      have hkval : k.val = (j.val + n - 1) % n := rfl
      -- Check both cases j = 0 and j > 0
      by_cases hj0 : j.val = 0
      · have hk1 : k.val = n - 1 := by rw [hkval, hj0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        by_cases hrn : r = n - 1
        · subst hrn
          have h1 : (n - 1 + 1) % n = 0 := by
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [hj0, hk1, h1]
          have h2 : n - 1 + 2 * n - (n - 1) - 1 = 2 * n - 1 := by omega
          rw [h2]
          have h3 : (2 * n - 1) % n = n - 1 := by
            have : 2 * n - 1 = (n - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h3]
          simp [h1]
        · have h1 : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hj0, hk1, h1]
          have h2 : n - 1 + 2 * n - r - 1 = (n - 2 - r) + 2 * n := by omega
          have h2' : (n - 1 + 2 * n - r - 1) % n = n - 2 - r := by
            rw [h2, show 2 * n = n + n by omega, ← Nat.add_assoc,
                Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2']
          congr 1; omega
      · have hk1 : k.val = j.val - 1 := by
          rw [hkval]
          have : j.val + n - 1 = (j.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hrn : r = n - 1
        · subst hrn
          have h1 : (n - 1 + 1) % n = 0 := by
            have : n - 1 + 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [hk1, h1]
          have h2 : (j.val - 1 + 2 * n - (n - 1) - 1) % n = j.val - 1 := by
            have : j.val - 1 + 2 * n - (n - 1) - 1 = (j.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h2, Nat.sub_zero, Nat.add_mod_right]
          congr 1; omega
        · have h1 : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hk1, h1]
          by_cases hcmp : r + 1 ≤ j.val
          · have h2 : (j.val - 1 + 2 * n - r - 1) % n = (j.val + n - r - 2) % n := by
              have : j.val - 1 + 2 * n - r - 1 = (j.val + n - r - 2) + n := by omega
              rw [this, Nat.add_mod_right]
            by_cases heq : r + 1 = j.val
            · have h3 : (j.val - 1 + 2 * n - r - 1) % n = n - 1 := by
                have : j.val - 1 + 2 * n - r - 1 = (n - 1) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h3]
              have h4 : j.val + n - (r + 1) = n := by omega
              have h5 : n - 1 + 1 = n := by omega
              rw [h4, h5, Nat.mod_self]
            · have h3 : (j.val - 1 + 2 * n - r - 1) % n = j.val - r - 2 := by
                have : j.val - 1 + 2 * n - r - 1 = (j.val - r - 2) + n + n := by omega
                rw [this, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h3]
              have h4 : j.val + n - (r + 1) = (j.val - r - 1) + n := by omega
              rw [h4, Nat.add_mod_right]
              congr 1; omega
          · have h3 : (j.val - 1 + 2 * n - r - 1) % n = j.val + n - r - 2 := by
              have : j.val - 1 + 2 * n - r - 1 = (j.val + n - r - 2) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h3]
            congr 1; omega
    rw [hidx]
    have hm := h_eval z ((k.val + 2 * n - r - 1) % n) (Nat.mod_lt _ hn)
    rw [hm]
    have hgi : z.getIndet hn ((k.val + 2 * n - r - 1) % n) = z.getIndet hn (k.val + 2 * n - r - 1) := by
      dsimp [getIndet]; congr 1; exact Fin.ext (Nat.mod_mod _ _)
    rw [hgi]
    congr 1
    have hiff : (k.val + 2 * n - r - 1) % n = n - 1 ↔ r = k.val := by
      have hklt := k.isLt
      constructor
      · intro h
        by_cases hle : r ≤ k.val
        · by_cases heq : r = k.val
          · exact heq
          · have : k.val + 2 * n - r - 1 = (k.val - r - 1) + n + n := by omega
            rw [this, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
            omega
        · have : k.val + 2 * n - r - 1 = (k.val + n - r - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
      · intro h; subst h
        have : k.val + 2 * n - k.val - 1 = (n - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hrk : r = k.val
    · rw [if_pos (hiff.mpr hrk), if_pos hrk]
    · rw [if_neg (fun h => hrk (hiff.mp h)), if_neg hrk]
  -- Now expand the RHS sum using h_eval and h_eval2
  have hexpand :
      natSum n (fun i => (toProd hn x).2.get hn ((i + 1) % n) *
                         (toProd hn y).2.get hn ((j.val + n - (i + 1) % n) % n)) =
      natSum n (fun i => x.getIndet hn i * y.getIndet hn (k.val + 2 * n - i - 1)) +
      natSum n (fun i => x.getIndet hn i * (if i = k.val then y.a0 else 0)) +
      natSum n (fun i => (if i = n - 1 then x.a0 else 0) * y.getIndet hn (k.val + 2 * n - i - 1)) +
      natSum n (fun i => (if i = n - 1 then x.a0 else 0) * (if i = k.val then y.a0 else 0)) := by
    rw [← natSum_add, ← natSum_add, ← natSum_add]
    apply natSum_congr; intro i hi
    rw [h_eval x i hi, h_eval2 y i hi]
    rw [right_distrib', left_distrib', left_distrib', ← add_assoc']
  rw [hexpand]
  -- Evaluate the three single-term sums
  have hsum2 : natSum n (fun i => x.getIndet hn i * (if i = k.val then y.a0 else 0)) =
               x.indet k * y.a0 := by
    rw [natSum_single n k.val k.isLt]
    · simp only [ite_true, getIndet]
      congr 2; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
    · intro i _ hne; simp only [hne, ite_false, mul_zero']
  have hsum3 : natSum n (fun i => (if i = n - 1 then x.a0 else 0) * y.getIndet hn (k.val + 2 * n - i - 1)) =
               x.a0 * y.indet k := by
    rw [natSum_single n (n - 1) (by omega)]
    · simp only [ite_true, getIndet]
      congr 2
      apply Fin.ext
      dsimp
      have hklt := k.isLt
      have : k.val + 2 * n - (n - 1) - 1 = k.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
    · intro i _ hne; simp only [hne, ite_false, zero_mul']
  have hsum4 : natSum n (fun i => (if i = n - 1 then x.a0 else 0) * (if i = k.val then y.a0 else 0)) =
               if j.val = 0 then x.a0 * y.a0 else 0 := by
    rw [natSum_single n (n - 1) (by omega)]
    · simp only [ite_true]
      have hiff : n - 1 = k.val ↔ j.val = 0 := by
        have hjlt := j.isLt
        dsimp [k]
        by_cases hj0 : j.val = 0
        · simp [hj0, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        · have : j.val + n - 1 = (j.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          constructor <;> intro h <;> omega
      by_cases hj0 : j.val = 0
      · rw [if_pos (hiff.mpr hj0), if_pos hj0]
      · rw [if_neg (fun h => hj0 (hiff.mp h)), if_neg hj0, mul_zero']
    · intro i _ hne; simp only [hne, ite_false, zero_mul']
  rw [hsum2, hsum3, hsum4]
  -- Match with LHS
  dsimp [toProd, mul]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ite_true]
    have hkeq : k = ⟨n - 1, by omega⟩ := Fin.ext (by
      dsimp [k]; rw [hj0]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)])
    rw [hkeq]
    -- Rearrange 4-term sum: a0*b0 + (a0*yk + xk*b0 + S) = S + xk*b0 + a0*yk + a0*b0
    rw [add_comm' (x.a0 * y.a0), add_assoc' (x.a0 * y.indet _),
        add_comm' (x.a0 * y.indet _), add_comm' (x.indet _ * y.a0)]
  · simp only [hj0, ite_false, add_zero']
    have hkeq : k = ⟨j.val - 1, by omega⟩ := Fin.ext (by
      dsimp [k]
      have : j.val + n - 1 = (j.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
    rw [hkeq]
    rw [add_comm' (x.a0 * y.indet _ + x.indet _ * y.a0),
        add_comm' (x.a0 * y.indet _), ← add_assoc']

theorem toProd_zero {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    letI := CyclicGroupRing.mkCRing R n hn
    toProd hn (zero n) = (0 : R × CyclicGroupRing R n) := by
  letI := CyclicGroupRing.mkCRing R n hn
  refine Prod.ext rfl (CyclicGroupRing.ext fun j => ?_)
  dsimp [toProd, zero]
  change (if j.val = 0 then (0 : R) + 0 else 0) = 0
  by_cases hj : j.val = 0 <;> simp [hj, add_zero']

theorem toProd_one {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    letI := CyclicGroupRing.mkCRing R n hn
    toProd hn (one n) = (1 : R × CyclicGroupRing R n) := by
  letI := CyclicGroupRing.mkCRing R n hn
  refine Prod.ext rfl (CyclicGroupRing.ext fun j => ?_)
  dsimp [toProd, one]
  change (if j.val = 0 then (1 : R) + 0 else 0) = if j.val = 0 then 1 else 0
  by_cases hj : j.val = 0 <;> simp [hj, add_zero']

theorem toProd_neg {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x : NCRing R n) :
    letI := CyclicGroupRing.mkCRing R n hn
    toProd hn (neg x) = -(toProd hn x) := by
  letI := CyclicGroupRing.mkCRing R n hn
  refine Prod.ext rfl (CyclicGroupRing.ext fun j => ?_)
  dsimp [toProd, neg]
  change (if j.val = 0 then -x.a0 + -(x.indet _) else -(x.indet _)) =
         -(if j.val = 0 then x.a0 + x.indet _ else x.indet _)
  by_cases hj : j.val = 0
  · simp [hj, neg_add_distrib]
  · simp [hj]

/-- Transport commutative ring structure onto `NCRing R n` via `toProd` / `ofProd`. -/
@[instance_reducible]
def mkCRing (R : Type u) [CRing R] (n : Nat) (hn : 0 < n) : CRing (NCRing R n) :=
  letI := CyclicGroupRing.mkCRing R n hn
  let inj : ∀ x y : NCRing R n, toProd hn x = toProd hn y → x = y := fun x y h => by
    have h1 := congrArg (ofProd hn) h
    rw [ofProd_toProd, ofProd_toProd] at h1
    exact h1
  { zero := zero n
    one := one n
    add := add
    neg := neg
    mul := mul hn
    add_assoc := fun a b c => inj _ _ (by simp only [toProd_add, add_assoc'])
    add_comm := fun a b => inj _ _ (by simp only [toProd_add, add_comm'])
    zero_add := fun a => inj _ _ (by rw [toProd_add, toProd_zero, zero_add'])
    add_neg := fun a => inj _ _ (by rw [toProd_add, toProd_neg, toProd_zero, add_neg'])
    mul_assoc := fun a b c => inj _ _ (by simp only [toProd_mul, mul_assoc'])
    mul_comm := fun a b => inj _ _ (by simp only [toProd_mul, mul_comm'])
    one_mul := fun a => inj _ _ (by rw [toProd_mul, toProd_one, one_mul'])
    left_distrib := fun a b c => inj _ _ (by simp only [toProd_mul, toProd_add, left_distrib']) }

@[instance_reducible]
def mkNontrivialCRing (R : Type u) [NontrivialCRing R] (n : Nat) (hn : 0 < n) :
    NontrivialCRing (NCRing R n) where
  toCRing := mkCRing R n hn
  one_ne_zero := fun h => NontrivialCRing.one_ne_zero (congrArg NCRing.a0 h)

/-- **Universal Structure Isomorphism:** `R_n(I) ≃+* R × R[C_n]` for every commutative ring `R` and `n ≥ 1`. -/
def ncRingEquiv (R : Type u) [CRing R] (n : Nat) (hn : 0 < n) :
    @RingEquiv (NCRing R n) (R × CyclicGroupRing R n)
      (mkCRing R n hn) (@prodCRing R (CyclicGroupRing R n) _ (CyclicGroupRing.mkCRing R n hn)) :=
  letI := CyclicGroupRing.mkCRing R n hn
  letI := mkCRing R n hn
  { toFun := toProd hn
    invFun := ofProd hn
    left_inv := ofProd_toProd hn
    right_inv := toProd_ofProd hn
    map_zero := toProd_zero hn
    map_one := toProd_one hn
    map_add := toProd_add hn
    map_mul := toProd_mul hn }

instance instCRingCyclicGroupRing (R : Type u) [CRing R] (n : Nat) [PosNat n] :
    CRing (CyclicGroupRing R n) := CyclicGroupRing.mkCRing R n PosNat.pos

instance instNontrivialCyclicGroupRing (R : Type u) [NontrivialCRing R] (n : Nat) [PosNat n] :
    NontrivialCRing (CyclicGroupRing R n) := CyclicGroupRing.mkNontrivialCRing R n PosNat.pos

instance instCRingNCRing (R : Type u) [CRing R] (n : Nat) [PosNat n] :
    CRing (NCRing R n) := mkCRing R n PosNat.pos

instance instNontrivialNCRing (R : Type u) [NontrivialCRing R] (n : Nat) [PosNat n] :
    NontrivialCRing (NCRing R n) := mkNontrivialCRing R n PosNat.pos

/-- **Theorem 1 (Canonical Polynomial Ring Decomposition):**
    `R_n(I)[X] ≃+* R[X] × R[C_n][X]` for every commutative ring `R` and every `n ≥ 1`. -/
def ncPolyEquiv (R : Type u) [CRing R] (n : Nat) [PosNat n] :
    RingEquiv (Poly (NCRing R n)) (Poly R × Poly (CyclicGroupRing R n)) :=
  (Poly.mapEquiv (ncRingEquiv R n PosNat.pos)).trans (Poly.prodEquiv R (CyclicGroupRing R n))

/-- Canonical embedding of `R` into `R_n(I)` as classical elements `a ↦ a + 0 I_1 + ... + 0 I_n`. -/
def classicalEmbed (R : Type u) [CRing R] (n : Nat) [PosNat n] :
    RingHom R (NCRing R n) where
  toFun := fun a => ⟨a, fun _ => 0⟩
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => ext rfl (fun _ => (add_zero' 0).symm)
  map_mul := fun a b => ext rfl (fun _ => by
    change (0 : R) = a * 0 + 0 * b + natSum n (fun _ => (0 : R) * 0)
    rw [mul_zero', zero_mul', add_zero', zero_add']
    exact (natSum_eq_zero (fun _ _ => zero_mul' 0)).symm)

/-- Canonical embedding of classical polynomials `R[X] → R_n(I)[X]`. -/
def classicalPolyEmbed (R : Type u) [CRing R] (n : Nat) [PosNat n] :
    RingHom (Poly R) (Poly (NCRing R n)) :=
  Poly.map (classicalEmbed R n)

/-! ## Section 5: Universal Irreducibility Characterization & Classical Reducibility Collapse -/

/-- **Theorem 2 (Universal Irreducibility Criterion for `R_n(I)[X]`):**
    For EVERY nontrivial commutative ring `R` and EVERY `n ≥ 1`, a polynomial `P ∈ R_n(I)[X]`
    is irreducible if and only if its image `(P₀, P̃) ∈ R[X] × R[C_n][X]` under `ncPolyEquiv`
    has one irreducible component and one unit component. -/
theorem ncPoly_irreducible_iff (R : Type u) [NontrivialCRing R] (n : Nat) [PosNat n]
    (P : Poly (NCRing R n)) :
    Irreducible P ↔
      (Irreducible ((ncPolyEquiv R n).toFun P).1 ∧ IsUnit ((ncPolyEquiv R n).toFun P).2) ∨
      (IsUnit ((ncPolyEquiv R n).toFun P).1 ∧ Irreducible ((ncPolyEquiv R n).toFun P).2) := by
  rw [(ncPolyEquiv R n).irreducible_iff P]
  exact prod_irreducible_iff ((ncPolyEquiv R n).toFun P).1 ((ncPolyEquiv R n).toFun P).2

/-- **Theorem 3 (Universal Classical Reducibility Collapse):**
    For EVERY nontrivial commutative ring `R`, EVERY `n ≥ 1`, and EVERY non-unit classical
    polynomial `f ∈ R[X]` (in particular, every classical irreducible polynomial over `R`),
    its image in `R_n(I)[X]` is NEVER irreducible! -/
theorem classical_poly_not_irreducible (R : Type u) [NontrivialCRing R] (n : Nat) [PosNat n]
    (f : Poly R) (hf : ¬ IsUnit f) :
    ¬ Irreducible ((classicalPolyEmbed R n).toFun f) := by
  intro hirr
  rw [ncPoly_irreducible_iff R n] at hirr
  have hfst : ((ncPolyEquiv R n).toFun ((classicalPolyEmbed R n).toFun f)).1 = f :=
    Poly.ext fun _ => rfl
  have hsnd_aug : (Poly.map (CyclicGroupRing.augmentation (R := R) (n := n) PosNat.pos)).toFun
      ((ncPolyEquiv R n).toFun ((classicalPolyEmbed R n).toFun f)).2 = f := by
    apply Poly.ext; intro k
    change natSum n (fun i =>
      (CyclicGroupRing.mk (fun j : Fin n => if j.val = 0 then f.coeff k + 0 else 0)).get PosNat.pos i) =
      f.coeff k
    rw [natSum_single n 0 PosNat.pos]
    · dsimp [CyclicGroupRing.get]; simp [Nat.zero_mod, add_zero']
    · intro i hi hne
      dsimp [CyclicGroupRing.get]; simp [Nat.mod_eq_of_lt hi, hne]
  rcases hirr with ⟨_, hu2⟩ | ⟨hu1, _⟩
  · have hfu : IsUnit f := by
      rw [← hsnd_aug]
      exact (Poly.map (CyclicGroupRing.augmentation (R := R) (n := n) PosNat.pos)).map_isUnit hu2
    exact hf hfu
  · rw [hfst] at hu1
    exact hf hu1

/-! ## Section 6: Complete Semisimple Classification (`char(F) ∤ n`) -/

def semisimpleComps {F : Type u} [Field F] {n r : Nat} [PosNat n]
    (K : Fin r → Type v) [∀ j, Field (K j)]
    (split : RingEquiv (CyclicGroupRing F n) (∀ j : Fin r, K j))
    (P : Poly (NCRing F n)) : ∀ j : Fin r, Poly (K j) :=
  (Poly.piEquiv K).toFun ((Poly.mapEquiv split).toFun ((ncPolyEquiv F n).toFun P).2)

/-- **Theorem 4 (Complete Semisimple Classification of Irreducible Polynomials):**
    Whenever `F[C_n]` decomposes as a finite direct product of fields `∏_{j : Fin r} K_j`
    (which holds by Maschke's theorem + CRT whenever `char(F) ∤ n`), a polynomial `P ∈ F_n(I)[X]`
    is irreducible if and only if in `F[X] × ∏_{j : Fin r} K_j[X]`:
      - EITHER `P₀` is irreducible in `F[X]` and every `P_j` is a nonzero constant in `K_j`,
      - OR `P₀` is a nonzero constant in `F`, there is a unique `j` with `P_j` irreducible in `K_j[X]`,
        and every `P_i` (`i ≠ j`) is a nonzero constant in `K_i`. -/
theorem semisimple_irreducible_iff {F : Type u} [Field F] {n r : Nat} [PosNat n]
    (K : Fin r → Type v) [∀ j, Field (K j)]
    (split : RingEquiv (CyclicGroupRing F n) (∀ j : Fin r, K j))
    (P : Poly (NCRing F n)) :
    Irreducible P ↔
      (Irreducible ((ncPolyEquiv F n).toFun P).1 ∧
        ∀ j : Fin r, ∃ c : K j, c ≠ 0 ∧ semisimpleComps K split P j = Poly.C c) ∨
      ((∃ c : F, c ≠ 0 ∧ ((ncPolyEquiv F n).toFun P).1 = Poly.C c) ∧
        ∃ j : Fin r, Irreducible (semisimpleComps K split P j) ∧
          ∀ i : Fin r, i ≠ j → ∃ c : K i, c ≠ 0 ∧ semisimpleComps K split P i = Poly.C c) := by
  let e : RingEquiv (Poly (CyclicGroupRing F n)) (∀ j : Fin r, Poly (K j)) :=
    (Poly.mapEquiv split).trans (Poly.piEquiv K)
  rw [ncPoly_irreducible_iff F n P]
  have hu1 : IsUnit ((ncPolyEquiv F n).toFun P).1 ↔
      ∃ c : F, c ≠ 0 ∧ ((ncPolyEquiv F n).toFun P).1 = Poly.C c :=
    Poly.field_isUnit_iff _
  have hu2 : IsUnit ((ncPolyEquiv F n).toFun P).2 ↔
      ∀ j : Fin r, ∃ c : K j, c ≠ 0 ∧ semisimpleComps K split P j = Poly.C c := by
    rw [e.isUnit_iff, pi_isUnit_iff]
    constructor
    · intro h j; exact (Poly.field_isUnit_iff _).mp (h j)
    · intro h j; exact (Poly.field_isUnit_iff _).mpr (h j)
  have hi2 : Irreducible ((ncPolyEquiv F n).toFun P).2 ↔
      ∃ j : Fin r, Irreducible (semisimpleComps K split P j) ∧
        ∀ i : Fin r, i ≠ j → ∃ c : K i, c ≠ 0 ∧ semisimpleComps K split P i = Poly.C c := by
    rw [e.irreducible_iff, pi_irreducible_iff]
    constructor
    · rintro ⟨j, hj, hother⟩
      exact ⟨j, hj, fun i hij => (Poly.field_isUnit_iff _).mp (hother i hij)⟩
    · rintro ⟨j, hj, hother⟩
      exact ⟨j, hj, fun i hij => (Poly.field_isUnit_iff _).mpr (hother i hij)⟩
  rw [hu1, hu2, hi2]

private theorem field_rpow_eq_zero {L : Type u} [Field L] (a : L) (m : Nat)
    (h : rpow a m = 0) : a = 0 := by
  induction m with
  | zero => exact absurd h NontrivialCRing.one_ne_zero
  | succ m ih =>
    rw [rpow_succ] at h
    rcases field_mul_eq_zero h with h1 | h2
    · exact ih h1
    · exact h2

private theorem ofProd_zero_eq {R : Type u} [CRing R] {n : Nat} [PosNat n] :
    ofProd PosNat.pos (0 : R × CyclicGroupRing R n) = (0 : NCRing R n) := by
  refine ext rfl (fun i => ?_)
  dsimp [ofProd]
  change (if hk : i.val + 1 = n then (0 : R) - 0 else 0) = 0
  by_cases hi : i.val + 1 = n
  · simp only [hi, dite_true, sub_def', neg_zero', add_zero']
  · simp only [hi, dite_false]

/-- In the semisimple regime, `F_n(I)` is reduced (zero is the only nilpotent element). -/
theorem semisimple_reduced {F : Type u} [Field F] {n r : Nat} [PosNat n]
    (K : Fin r → Type v) [∀ j, Field (K j)]
    (split : RingEquiv (CyclicGroupRing F n) (∀ j : Fin r, K j)) :
    IsReduced (NCRing F n) := by
  intro x ⟨k, hk⟩
  have hprod : rpow (toProd PosNat.pos x) k = 0 := by
    have h1 := (ncRingEquiv F n PosNat.pos).toRingHom.map_rpow x k
    rw [hk, (ncRingEquiv F n PosNat.pos).map_zero] at h1
    exact h1.symm
  have h1 : (toProd PosNat.pos x).1 = 0 := field_rpow_eq_zero _ k (by
    have hp : ∀ (a : F × CyclicGroupRing F n) (m : Nat), (rpow a m).1 = rpow a.1 m := by
      intro a m; induction m with
      | zero => rfl
      | succ m ih => change (rpow a m).1 * a.1 = rpow a.1 m * a.1; rw [ih]
    rw [← hp, hprod]; rfl)
  have h2 : (toProd PosNat.pos x).2 = 0 := by
    have h20 : rpow (toProd PosNat.pos x).2 k = 0 := by
      have hp : ∀ (a : F × CyclicGroupRing F n) (m : Nat), (rpow a m).2 = rpow a.2 m := by
        intro a m; induction m with
        | zero => rfl
        | succ m ih => change (rpow a m).2 * a.2 = rpow a.2 m * a.2; rw [ih]
      rw [← hp, hprod]; rfl
    have hsp : rpow (split.toFun (toProd PosNat.pos x).2) k = 0 := by
      rw [← split.toRingHom.map_rpow, h20, split.map_zero]
    have hsp0 : split.toFun (toProd PosNat.pos x).2 = 0 := by
      funext j
      apply field_rpow_eq_zero (L := K j) _ k
      have hpi : ∀ (g : ∀ i : Fin r, K i) (m : Nat), rpow g m j = rpow (g j) m := by
        intro g m; induction m with
        | zero => rfl
        | succ m ih => change rpow g m j * g j = rpow (g j) m * g j; rw [ih]
      rw [← hpi, hsp]; rfl
    have hinv := congrArg split.symm.toFun hsp0
    rw [split.symm.map_zero] at hinv
    simpa [RingEquiv.symm, split.left_inv] using hinv
  have htot : toProd PosNat.pos x = 0 := Prod.ext h1 h2
  have hback := congrArg (ofProd PosNat.pos) htot
  rw [ofProd_toProd, ofProd_zero_eq] at hback
  exact hback

/-- In the semisimple regime, EVERY unit of `F_n(I)[X]` is a constant polynomial. -/
theorem semisimple_no_nonconst_units {F : Type u} [Field F] {n r : Nat} [PosNat n]
    (K : Fin r → Type v) [∀ j, Field (K j)]
    (split : RingEquiv (CyclicGroupRing F n) (∀ j : Fin r, K j))
    (P : Poly (NCRing F n)) (hu : IsUnit P) :
    ∃ c : NCRing F n, P = Poly.C c := by
  let e : RingEquiv (Poly (CyclicGroupRing F n)) (∀ j : Fin r, Poly (K j)) :=
    (Poly.mapEquiv split).trans (Poly.piEquiv K)
  have huprod := ((ncPolyEquiv F n).isUnit_iff P).mp hu
  rcases (prod_isUnit_iff _ _).mp huprod with ⟨hu1, hu2⟩
  rcases (Poly.field_isUnit_iff _).mp hu1 with ⟨c0, _, hc0⟩
  have hu2' := (pi_isUnit_iff _).mp ((e.isUnit_iff _).mp hu2)
  refine ⟨P.coeff 0, Poly.ext fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk; simp [Poly.coeff_C]
  · simp only [Poly.coeff_C, hk, ite_false]
    have h1 : (toProd PosNat.pos (P.coeff k)).1 = 0 := by
      have hcoef : ((ncPolyEquiv F n).toFun P).1.coeff k = (Poly.C c0).coeff k :=
        congrArg (fun q => q.coeff k) hc0
      rw [Poly.coeff_C, if_neg hk] at hcoef
      exact hcoef
    have h2 : split.toFun (toProd PosNat.pos (P.coeff k)).2 = 0 := by
      funext j
      rcases (Poly.field_isUnit_iff _).mp (hu2' j) with ⟨cj, _, hcj⟩
      have hcoef : (e.toFun ((ncPolyEquiv F n).toFun P).2 j).coeff k = (Poly.C cj).coeff k :=
        congrArg (fun q => q.coeff k) hcj
      rw [Poly.coeff_C, if_neg hk] at hcoef
      exact hcoef
    have h2' : (toProd PosNat.pos (P.coeff k)).2 = 0 := by
      have hinv := congrArg split.symm.toFun h2
      rw [split.symm.map_zero] at hinv
      simpa [RingEquiv.symm, split.left_inv] using hinv
    have htot : toProd PosNat.pos (P.coeff k) = 0 := Prod.ext h1 h2'
    have hback := congrArg (ofProd PosNat.pos) htot
    rw [ofProd_toProd, ofProd_zero_eq] at hback
    exact hback

/-- In the semisimple regime, NO constant (degree-0) polynomial in `F_n(I)[X]` is irreducible! -/
theorem semisimple_no_const_irreducibles {F : Type u} [Field F] {n r : Nat} [PosNat n]
    (K : Fin r → Type v) [∀ j, Field (K j)]
    (split : RingEquiv (CyclicGroupRing F n) (∀ j : Fin r, K j))
    (c : NCRing F n) :
    ¬ Irreducible (Poly.C c) := by
  intro hirr
  rw [semisimple_irreducible_iff K split (Poly.C c)] at hirr
  rcases hirr with ⟨hirr1, _⟩ | ⟨_, j, hirrj, _⟩
  · apply Poly.field_irreducible_nonconst hirr1
    refine ⟨(toProd PosNat.pos c).1, Poly.ext fun k => ?_⟩
    change (toProd PosNat.pos ((Poly.C c).coeff k)).1 = (Poly.C (toProd PosNat.pos c).1).coeff k
    by_cases hk : k = 0
    · subst hk; rfl
    · simp [Poly.coeff_C, hk]; rfl
  · apply Poly.field_irreducible_nonconst hirrj
    refine ⟨split.toFun (toProd PosNat.pos c).2 j, Poly.ext fun k => ?_⟩
    change split.toFun (toProd PosNat.pos ((Poly.C c).coeff k)).2 j =
           (Poly.C (split.toFun (toProd PosNat.pos c).2 j)).coeff k
    by_cases hk : k = 0
    · subst hk; rfl
    · simp only [Poly.coeff_C, hk, ite_false]
      have h0 : (toProd PosNat.pos (0 : NCRing F n)).2 = 0 :=
        congrArg Prod.snd (ncRingEquiv F n PosNat.pos).map_zero
      rw [h0, split.map_zero]; rfl

/-! ### Explicit Unconditional Semisimple Splittings -/

/-- For `n = 1` over ANY field `F`, `F[C_1] ≃+* F`. -/
def cyclicGroupRing_one_equiv (F : Type u) [Field F] :
    RingEquiv (CyclicGroupRing F 1) (∀ _ : Fin 1, F) where
  toFun := fun a _ => a.coeff ⟨0, by omega⟩
  invFun := fun f => ⟨fun _ => f ⟨0, by omega⟩⟩
  left_inv := fun a => CyclicGroupRing.ext fun i => by
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi]
  right_inv := fun f => funext fun i => by
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi]
  map_zero := rfl
  map_one := funext fun _ => rfl
  map_add := fun _ _ => rfl
  map_mul := fun a b => funext fun _ => by
    change natSum 1 (fun i => a.get PosNat.pos i * b.get PosNat.pos (0 + 1 - i)) =
           a.coeff ⟨0, by omega⟩ * b.coeff ⟨0, by omega⟩
    simp [natSum, zero_add', CyclicGroupRing.get]

/-- For `n = 2` over ANY field `F` with `2 ≠ 0`, `F[C_2] ≃+* F × F` (encoded as `Fin 2 → F`). -/
def cyclicGroupRing_two_equiv (F : Type u) [Field F] (h2 : (1 : F) + 1 ≠ 0) :
    RingEquiv (CyclicGroupRing F 2) (∀ _ : Fin 2, F) :=
  let inv2 : F := Field.inv ((1 : F) + 1)
  have h2inv : ((1 : F) + 1) * inv2 = 1 := mul_inv_cancel' h2
  have hadd_add_sub : ∀ x y : F, (x + y) + (x - y) = x * ((1 : F) + 1) := fun x y => by
    calc (x + y) + (x - y)
        = (x + y) + (x + (-y)) := rfl
      _ = x + (y + (x + (-y))) := add_assoc' _ _ _
      _ = x + ((y + x) + (-y)) := by rw [← add_assoc' y x (-y)]
      _ = x + ((x + y) + (-y)) := by rw [add_comm' y x]
      _ = x + (x + (y + (-y))) := by rw [add_assoc' x y (-y)]
      _ = x + (x + 0) := by rw [add_neg']
      _ = x + x := by rw [add_zero']
      _ = x * ((1 : F) + 1) := by rw [left_distrib', mul_one']
  have hadd_sub_sub : ∀ x y : F, (x + y) - (x - y) = y * ((1 : F) + 1) := fun x y => by
    calc (x + y) - (x - y)
        = (x + y) + (-(x + (-y))) := rfl
      _ = (x + y) + ((-x) + y) := by rw [neg_add_distrib, neg_neg']
      _ = x + (y + ((-x) + y)) := add_assoc' _ _ _
      _ = x + ((y + (-x)) + y) := by rw [← add_assoc' y (-x) y]
      _ = x + (((-x) + y) + y) := by rw [add_comm' y (-x)]
      _ = x + ((-x) + (y + y)) := by rw [add_assoc' (-x) y y]
      _ = (x + (-x)) + (y + y) := (add_assoc' x (-x) (y + y)).symm
      _ = 0 + (y + y) := by rw [add_neg']
      _ = y + y := zero_add' _
      _ = y * ((1 : F) + 1) := by rw [left_distrib', mul_one']
  { toFun := fun a j =>
      if j.val = 0 then a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩
      else a.coeff ⟨0, by omega⟩ - a.coeff ⟨1, by omega⟩
    invFun := fun f =>
      ⟨fun i => if i.val = 0 then (f ⟨0, by omega⟩ + f ⟨1, by omega⟩) * inv2
                else (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) * inv2⟩
    left_inv := fun a => CyclicGroupRing.ext fun i => by
      have hilt := i.isLt
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hieq]
        change ((a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩) +
                (a.coeff ⟨0, by omega⟩ - a.coeff ⟨1, by omega⟩)) * inv2 = a.coeff ⟨0, by omega⟩
        rw [hadd_add_sub, mul_assoc', h2inv, mul_one']
      · have hieq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]
        change ((a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩) -
                (a.coeff ⟨0, by omega⟩ - a.coeff ⟨1, by omega⟩)) * inv2 = a.coeff ⟨1, by omega⟩
        rw [hadd_sub_sub, mul_assoc', h2inv, mul_one']
    right_inv := fun f => funext fun j => by
      have hjlt := j.isLt
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hjeq]
        change (f ⟨0, by omega⟩ + f ⟨1, by omega⟩) * inv2 +
               (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) * inv2 = f ⟨0, by omega⟩
        rw [← right_distrib', hadd_add_sub, mul_assoc', h2inv, mul_one']
      · have hjeq : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]
        change (f ⟨0, by omega⟩ + f ⟨1, by omega⟩) * inv2 -
               (f ⟨0, by omega⟩ - f ⟨1, by omega⟩) * inv2 = f ⟨1, by omega⟩
        rw [sub_def', ← neg_mul', ← right_distrib', ← sub_def', hadd_sub_sub, mul_assoc', h2inv, mul_one']
    map_zero := funext fun j => by
      change (if j.val = 0 then (0 : F) + 0 else (0 : F) - 0) = 0
      by_cases hj : j.val = 0
      · simp [hj, add_zero']
      · simp [hj, sub_def', neg_zero', add_zero']
    map_one := funext fun j => by
      change (if j.val = 0 then (1 : F) + 0 else (1 : F) - 0) = 1
      by_cases hj : j.val = 0
      · simp [hj, add_zero']
      · simp [hj, sub_def', neg_zero', add_zero']
    map_add := fun a b => funext fun j => by
      change (if j.val = 0 then (a.coeff ⟨0, _⟩ + b.coeff ⟨0, _⟩) + (a.coeff ⟨1, _⟩ + b.coeff ⟨1, _⟩)
              else (a.coeff ⟨0, _⟩ + b.coeff ⟨0, _⟩) - (a.coeff ⟨1, _⟩ + b.coeff ⟨1, _⟩)) =
             (if j.val = 0 then a.coeff ⟨0, _⟩ + a.coeff ⟨1, _⟩ else a.coeff ⟨0, _⟩ - a.coeff ⟨1, _⟩) +
             (if j.val = 0 then b.coeff ⟨0, _⟩ + b.coeff ⟨1, _⟩ else b.coeff ⟨0, _⟩ - b.coeff ⟨1, _⟩)
      by_cases hj : j.val = 0
      · simp only [hj, ite_true]
        rw [add_assoc', add_assoc']; congr 1
        rw [← add_assoc', add_comm' (b.coeff ⟨0, _⟩), add_assoc']
      · simp only [hj, ite_false]
        rw [sub_def', sub_def', sub_def', neg_add_distrib, add_assoc', add_assoc']; congr 1
        rw [← add_assoc', add_comm' (b.coeff ⟨0, _⟩), add_assoc']
    map_mul := fun a b => funext fun j => by
      have hc0 : (a * b).coeff ⟨0, by omega⟩ =
          a.coeff ⟨0, by omega⟩ * b.coeff ⟨0, by omega⟩ +
          a.coeff ⟨1, by omega⟩ * b.coeff ⟨1, by omega⟩ := by
        change natSum 2 (fun i => a.get PosNat.pos i * b.get PosNat.pos (0 + 2 - i)) = _
        rw [natSum_succ, natSum_succ, natSum_zero, zero_add']
        dsimp [CyclicGroupRing.get]
      have hc1 : (a * b).coeff ⟨1, by omega⟩ =
          a.coeff ⟨0, by omega⟩ * b.coeff ⟨1, by omega⟩ +
          a.coeff ⟨1, by omega⟩ * b.coeff ⟨0, by omega⟩ := by
        change natSum 2 (fun i => a.get PosNat.pos i * b.get PosNat.pos (1 + 2 - i)) = _
        rw [natSum_succ, natSum_succ, natSum_zero, zero_add']
        dsimp [CyclicGroupRing.get]
      change (if j.val = 0 then (a * b).coeff ⟨0, _⟩ + (a * b).coeff ⟨1, _⟩
              else (a * b).coeff ⟨0, _⟩ - (a * b).coeff ⟨1, _⟩) =
             (if j.val = 0 then a.coeff ⟨0, _⟩ + a.coeff ⟨1, _⟩ else a.coeff ⟨0, _⟩ - a.coeff ⟨1, _⟩) *
             (if j.val = 0 then b.coeff ⟨0, _⟩ + b.coeff ⟨1, _⟩ else b.coeff ⟨0, _⟩ - b.coeff ⟨1, _⟩)
      by_cases hj : j.val = 0
      · simp only [hj, ite_true]
        rw [hc0, hc1]
        let a0 := a.coeff ⟨0, by omega⟩; let a1 := a.coeff ⟨1, by omega⟩
        let b0 := b.coeff ⟨0, by omega⟩; let b1 := b.coeff ⟨1, by omega⟩
        change (a0 * b0 + a1 * b1) + (a0 * b1 + a1 * b0) = (a0 + a1) * (b0 + b1)
        calc (a0 * b0 + a1 * b1) + (a0 * b1 + a1 * b0)
            = a0 * b0 + (a1 * b1 + (a0 * b1 + a1 * b0)) := add_assoc' _ _ _
          _ = a0 * b0 + ((a0 * b1 + a1 * b0) + a1 * b1) := by rw [add_comm' (a1 * b1)]
          _ = a0 * b0 + ((a1 * b0 + a0 * b1) + a1 * b1) := by rw [add_comm' (a0 * b1) (a1 * b0)]
          _ = a0 * b0 + (a1 * b0 + (a0 * b1 + a1 * b1)) := by rw [add_assoc' (a1 * b0)]
          _ = (a0 * b0 + a1 * b0) + (a0 * b1 + a1 * b1) := (add_assoc' _ _ _).symm
          _ = (a0 + a1) * (b0 + b1) := by rw [left_distrib', right_distrib', right_distrib']
      · simp only [hj, ite_false]
        rw [hc0, hc1]
        let a0 := a.coeff ⟨0, by omega⟩; let a1 := a.coeff ⟨1, by omega⟩
        let b0 := b.coeff ⟨0, by omega⟩; let b1 := b.coeff ⟨1, by omega⟩
        change (a0 * b0 + a1 * b1) - (a0 * b1 + a1 * b0) = (a0 - a1) * (b0 - b1)
        calc (a0 * b0 + a1 * b1) - (a0 * b1 + a1 * b0)
            = (a0 * b0 + a1 * b1) + (-(a0 * b1) + -(a1 * b0)) := by rw [sub_def', neg_add_distrib]
          _ = a0 * b0 + (a1 * b1 + (-(a0 * b1) + -(a1 * b0))) := add_assoc' _ _ _
          _ = a0 * b0 + ((-(a0 * b1) + -(a1 * b0)) + a1 * b1) := by rw [add_comm' (a1 * b1)]
          _ = a0 * b0 + ((-(a1 * b0) + -(a0 * b1)) + a1 * b1) := by rw [add_comm' (-(a0 * b1))]
          _ = a0 * b0 + (-(a1 * b0) + (-(a0 * b1) + a1 * b1)) := by rw [add_assoc' (-(a1 * b0))]
          _ = (a0 * b0 + -(a1 * b0)) + (-(a0 * b1) + a1 * b1) := (add_assoc' _ _ _).symm
          _ = (a0 - a1) * (b0 - b1) := by
                rw [sub_def', sub_def', left_distrib', right_distrib', right_distrib',
                    mul_neg', neg_mul', neg_mul_neg'] }

end NCRing

/-! ## Section 7: Modular / Non-Semisimple Theory (`char(F) | n`) & Local Artinian Factors `K[t]/(t^q)` -/

/-- The local Artinian principal ideal ring `K[t]/(t^q)` for a field `K` and `q ≥ 1`. -/
structure TruncPoly (K : Type u) (q : Nat) where
  coeff : Fin q → K

namespace TruncPoly

theorem ext {K : Type u} {q : Nat} {a b : TruncPoly K q}
    (h : ∀ i : Fin q, a.coeff i = b.coeff i) : a = b := by
  cases a; cases b; congr; exact funext h

def get {K : Type u} [CRing K] {q : Nat} (a : TruncPoly K q) (i : Nat) : K :=
  if h : i < q then a.coeff ⟨i, h⟩ else 0

theorem get_lt {K : Type u} [CRing K] {q : Nat} (a : TruncPoly K q) {i : Nat} (hi : i < q) :
    a.get i = a.coeff ⟨i, hi⟩ := by
  simp [get, hi]

def zero {K : Type u} [CRing K] (q : Nat) : TruncPoly K q := ⟨fun _ => 0⟩

def one {K : Type u} [CRing K] (q : Nat) : TruncPoly K q :=
  ⟨fun i => if i.val = 0 then 1 else 0⟩

def add {K : Type u} [CRing K] {q : Nat} (a b : TruncPoly K q) : TruncPoly K q :=
  ⟨fun i => a.coeff i + b.coeff i⟩

def neg {K : Type u} [CRing K] {q : Nat} (a : TruncPoly K q) : TruncPoly K q :=
  ⟨fun i => -(a.coeff i)⟩

def mul {K : Type u} [CRing K] {q : Nat} (a b : TruncPoly K q) : TruncPoly K q :=
  ⟨fun k => natSum (k.val + 1) (fun i => a.get i * b.get (k.val - i))⟩

private theorem mul_assoc_aux {K : Type u} [CRing K] {q : Nat}
    (a b c : TruncPoly K q) (k : Fin q) :
    natSum (k.val + 1) (fun i => (mul a b).get i * c.get (k.val - i)) =
    natSum (k.val + 1) (fun j => a.get j * (mul b c).get (k.val - j)) := by
  have hklt := k.isLt
  have hL1 : natSum (k.val + 1) (fun i => (mul a b).get i * c.get (k.val - i)) =
             natSum (k.val + 1) (fun i => natSum (i + 1) (fun j => a.get j * b.get (i - j)) * c.get (k.val - i)) := by
    apply natSum_congr; intro i hi
    rw [get_lt _ (by omega : i < q)]
    rfl
  have hR1 : natSum (k.val + 1) (fun j => a.get j * (mul b c).get (k.val - j)) =
             natSum (k.val + 1) (fun j => a.get j * natSum (k.val - j + 1) (fun m => b.get m * c.get (k.val - j - m))) := by
    apply natSum_congr; intro j hj
    rw [get_lt _ (by omega : k.val - j < q)]
    rfl
  rw [hL1, hR1]
  -- Identical double-sum identity to Poly.mul_assoc_aux
  have hL : natSum (k.val + 1) (fun i => natSum (i + 1) (fun j => a.get j * b.get (i - j)) * c.get (k.val - i)) =
            natSum (k.val + 1) (fun i => natSum (k.val + 1) (fun j => if j ≤ i then a.get j * b.get (i - j) * c.get (k.val - i) else 0)) := by
    apply natSum_congr; intro i hi
    rw [← natSum_mul_right]
    have hsplit : ∀ m, i + 1 ≤ m →
        natSum m (fun j => if j ≤ i then a.get j * b.get (i - j) * c.get (k.val - i) else 0) =
        natSum (i + 1) (fun j => a.get j * b.get (i - j) * c.get (k.val - i)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hmi : m = i
        · subst hmi
          apply natSum_congr; intro j hj
          have : j ≤ m := by omega
          simp [this]
        · rw [natSum_succ, ih (by omega)]
          have hnot : ¬ (m ≤ i) := by omega
          simp [hnot, add_zero']
    exact (hsplit (k.val + 1) (by omega)).symm
  rw [hL, natSum_comm]
  apply natSum_congr; intro j hj
  rw [← natSum_mul_left]
  have hshift : ∀ t, j + t ≤ k.val + 1 →
      natSum (j + t) (fun i => if j ≤ i then a.get j * b.get (i - j) * c.get (k.val - i) else 0) =
      natSum t (fun m => a.get j * (b.get m * c.get (k.val - j - m))) := by
    intro t _
    induction t with
    | zero =>
      rw [Nat.add_zero, natSum_zero]
      apply natSum_eq_zero; intro i hi
      have : ¬ (j ≤ i) := by omega
      simp [this]
    | succ t ih =>
      rw [Nat.add_succ, natSum_succ, natSum_succ, ih (by omega)]
      congr 1
      have hge : j ≤ j + t := by omega
      simp only [hge, ite_true]
      have h1 : j + t - j = t := by omega
      have h2 : k.val - (j + t) = k.val - j - t := by omega
      rw [h1, h2, mul_assoc']
  have hkeq : j + (k.val - j + 1) = k.val + 1 := by omega
  rw [← hkeq]
  exact hshift (k.val - j + 1) (by omega)

instance instCRingTruncPoly (K : Type u) [CRing K] (q : Nat) : CRing (TruncPoly K q) where
  zero := zero q
  one := one q
  add := add
  neg := neg
  mul := mul
  add_assoc := fun a b c => ext fun _ => add_assoc' _ _ _
  add_comm := fun a b => ext fun _ => add_comm' _ _
  zero_add := fun a => ext fun _ => zero_add' _
  add_neg := fun a => ext fun _ => add_neg' _
  mul_assoc := fun a b c => ext fun k => mul_assoc_aux a b c k
  mul_comm := fun a b => ext fun k => by
    change natSum (k.val + 1) (fun i => a.get i * b.get (k.val - i)) =
           natSum (k.val + 1) (fun i => b.get i * a.get (k.val - i))
    rw [← natSum_reverse (k.val + 1) (fun i => b.get i * a.get (k.val - i))]
    apply natSum_congr; intro i hi
    have h1 : k.val + 1 - 1 - i = k.val - i := by omega
    have h2 : k.val - (k.val - i) = i := by omega
    rw [h1, h2, mul_comm']
  one_mul := fun a => ext fun k => by
    change natSum (k.val + 1) (fun i => (one q).get i * a.get (k.val - i)) = a.coeff k
    rw [natSum_single (k.val + 1) 0 (Nat.zero_lt_succ k.val)]
    · rw [get_lt _ (by have := k.isLt; omega : 0 < q), Nat.sub_zero, get_lt _ k.isLt]
      simp [one, one_mul']
    · intro i hi hne
      rw [get_lt _ (by have := k.isLt; omega : i < q)]
      simp [one, hne, zero_mul']
  left_distrib := fun a b c => ext fun k => by
    change natSum (k.val + 1) (fun i => a.get i * (add b c).get (k.val - i)) =
           natSum (k.val + 1) (fun i => a.get i * b.get (k.val - i)) +
           natSum (k.val + 1) (fun i => a.get i * c.get (k.val - i))
    rw [← natSum_add]
    apply natSum_congr; intro i hi
    have hlt : k.val - i < q := by have := k.isLt; omega
    have hadd : (add b c).get (k.val - i) = b.get (k.val - i) + c.get (k.val - i) := by
      rw [get_lt _ hlt, get_lt _ hlt, get_lt _ hlt]; rfl
    rw [hadd, left_distrib']

instance instNontrivialTruncPoly (K : Type u) [NontrivialCRing K] (q : Nat) [PosNat q] :
    NontrivialCRing (TruncPoly K q) where
  one_ne_zero := fun h => by
    have h0 : (one q).coeff ⟨0, PosNat.pos⟩ = (zero q).coeff ⟨0, PosNat.pos⟩ :=
      congrArg (fun x => x.coeff ⟨0, PosNat.pos⟩) h
    exact NontrivialCRing.one_ne_zero h0

/-- Embed `K → K[t]/(t^q)` as constants. -/
def ofBase {K : Type u} [CRing K] (q : Nat) : RingHom K (TruncPoly K q) where
  toFun := fun c => ⟨fun i => if i.val = 0 then c else 0⟩
  map_zero := ext fun i => by
    change (if i.val = 0 then (0 : K) else 0) = 0
    by_cases hi : i.val = 0 <;> simp [hi]
  map_one := rfl
  map_add := fun a b => ext fun i => by
    change (if i.val = 0 then a + b else 0) = (if i.val = 0 then a else 0) + (if i.val = 0 then b else 0)
    by_cases hi : i.val = 0 <;> simp [hi, add_zero']
  map_mul := fun a b => ext fun k => by
    change (if k.val = 0 then a * b else 0) =
           natSum (k.val + 1) (fun i =>
             (TruncPoly.mk (fun j : Fin q => if j.val = 0 then a else 0)).get i *
             (TruncPoly.mk (fun j : Fin q => if j.val = 0 then b else 0)).get (k.val - i))
    rw [natSum_single (k.val + 1) 0 (Nat.zero_lt_succ k.val)]
    · rw [get_lt _ (by have := k.isLt; omega : 0 < q), Nat.sub_zero, get_lt _ k.isLt]
      by_cases hk : k.val = 0 <;> simp [hk, mul_zero']
    · intro i hi hne
      rw [get_lt _ (by have := k.isLt; omega : i < q)]
      simp [hne, zero_mul']

/-- Reduction modulo `(t)`: `π : K[t]/(t^q) → K`. -/
def modT {K : Type u} [CRing K] {q : Nat} [PosNat q] : RingHom (TruncPoly K q) K where
  toFun := fun a => a.coeff ⟨0, PosNat.pos⟩
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun a b => by
    change natSum 1 (fun i => a.get i * b.get (0 - i)) = a.coeff ⟨0, PosNat.pos⟩ * b.coeff ⟨0, PosNat.pos⟩
    rw [natSum_succ, natSum_zero, zero_add', Nat.sub_zero, get_lt _ PosNat.pos, get_lt _ PosNat.pos]

/-- Polynomial reduction modulo `(t)`: `π : (K[t]/(t^q))[X] → K[X]`. -/
def polyModT {K : Type u} [CRing K] {q : Nat} [PosNat q] :
    RingHom (Poly (TruncPoly K q)) (Poly K) :=
  Poly.map modT

/-- The nilpotent generator `t ∈ K[t]/(t^q)` (for `q ≥ 2`). -/
def tElem {K : Type u} [CRing K] {q : Nat} (_hq : 2 ≤ q) : TruncPoly K q :=
  ⟨fun i => if i.val = 1 then 1 else 0⟩

theorem mul_tElem_coeff {K : Type u} [CRing K] {q : Nat} (hq : 2 ≤ q)
    (a : TruncPoly K q) (k : Fin q) :
    (tElem hq * a).coeff k = if hk : k.val = 0 then 0 else a.coeff ⟨k.val - 1, by have := k.isLt; omega⟩ := by
  change natSum (k.val + 1) (fun i => (tElem hq).get i * a.get (k.val - i)) = _
  by_cases hk : k.val = 0
  · simp only [hk, dite_true]
    rw [natSum_succ, natSum_zero, zero_add', get_lt _ (by omega : 0 < q)]
    simp [tElem, zero_mul']
  · simp only [hk, dite_false]
    rw [natSum_single (k.val + 1) 1 (by omega)]
    · rw [get_lt _ (by omega : 1 < q), get_lt _ (by have := k.isLt; omega : k.val - 1 < q)]
      simp [tElem, one_mul']
    · intro i hi hne
      rw [get_lt _ (by have := k.isLt; omega : i < q)]
      simp [tElem, hne, zero_mul']

theorem rpow_tElem_coeff {K : Type u} [CRing K] {q : Nat} (hq : 2 ≤ q) (m : Nat) (k : Fin q) :
    (rpow (tElem hq : TruncPoly K q) m).coeff k = if k.val = m then 1 else 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [rpow_succ, mul_comm', mul_tElem_coeff hq]
    by_cases hk : k.val = 0
    · simp only [hk, dite_true]
      have : (0 : Nat) ≠ m + 1 := by omega
      simp [this]
    · simp only [hk, dite_false, ih]
      by_cases hkm : k.val = m + 1
      · have h1 : k.val - 1 = m := by omega
        simp [hkm, h1]
      · have h1 : k.val - 1 ≠ m := by omega
        simp [hkm, h1]

theorem rpow_tElem_zero {K : Type u} [CRing K] {q : Nat} (hq : 2 ≤ q) :
    rpow (tElem hq : TruncPoly K q) q = 0 := by
  apply ext; intro k
  rw [rpow_tElem_coeff hq q k]
  have : k.val ≠ q := Nat.ne_of_lt k.isLt
  simp [this]; rfl

theorem tElem_ne_zero {K : Type u} [NontrivialCRing K] {q : Nat} (hq : 2 ≤ q) :
    (tElem hq : TruncPoly K q) ≠ 0 := by
  intro h
  have h1 : (tElem hq : TruncPoly K q).coeff ⟨1, by omega⟩ = (0 : TruncPoly K q).coeff ⟨1, by omega⟩ :=
    congrArg (fun x => x.coeff ⟨1, by omega⟩) h
  exact NontrivialCRing.one_ne_zero h1

/-- If `a ∈ K[t]/(t^q)` has `modT a = 0`, then `a = t * a'` for an explicit `a'`. -/
theorem eq_tElem_mul_of_modT_zero {K : Type u} [CRing K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (a : TruncPoly K q) (ha : modT.toFun a = 0) :
    ∃ a' : TruncPoly K q, a = tElem hq * a' := by
  refine ⟨⟨fun i => if h : i.val + 1 < q then a.coeff ⟨i.val + 1, h⟩ else 0⟩, ext fun k => ?_⟩
  rw [mul_tElem_coeff hq]
  by_cases hk : k.val = 0
  · simp only [hk, dite_true]
    have hkeq : k = ⟨0, PosNat.pos⟩ := Fin.ext hk
    rw [hkeq]; exact ha
  · simp only [hk, dite_false]
    have hlt : k.val - 1 + 1 < q := by have := k.isLt; omega
    simp only [hlt, dite_true]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- If `f ∈ (K[t]/(t^q))[X]` has `polyModT f = 0`, then `f = C t * f'` for an explicit `f'`. -/
theorem poly_eq_C_tElem_mul_of_modT_zero {K : Type u} [CRing K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (f : Poly (TruncPoly K q)) (hf : polyModT.toFun f = 0) :
    ∃ f' : Poly (TruncPoly K q), f = Poly.C (tElem hq) * f' := by
  let shift : TruncPoly K q → TruncPoly K q :=
    fun a => ⟨fun i => if h : i.val + 1 < q then a.coeff ⟨i.val + 1, h⟩ else 0⟩
  refine ⟨{
    coeff := fun d => shift (f.coeff d)
    finite_support := by
      rcases f.finite_support with ⟨N, hN⟩
      refine ⟨N, fun d hd => ext fun i => ?_⟩
      dsimp [shift]
      by_cases hi : i.val + 1 < q
      · simp only [hi, dite_true, hN d hd]; rfl
      · simp only [hi, dite_false]; rfl
  }, Poly.ext fun d => ?_⟩
  rw [Poly.coeff_C_mul]
  apply ext; intro k
  rw [mul_tElem_coeff hq]
  by_cases hk : k.val = 0
  · simp only [hk, dite_true]
    have hkeq : k = ⟨0, PosNat.pos⟩ := Fin.ext hk
    rw [hkeq]
    exact congrArg (fun p => p.coeff d) hf
  · simp only [hk, dite_false]
    dsimp [shift]
    have hlt : k.val - 1 + 1 < q := by have := k.isLt; omega
    simp only [hlt, dite_true]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Geometric series inverse: if `z^q = 0` in any commutative ring, then `1 - z` is a unit. -/
theorem isUnit_one_sub_of_nilpotent {R : Type u} [CRing R] {z : R} {q : Nat} (hz : rpow z q = 0) :
    IsUnit (1 - z) := by
  refine ⟨natSum q (fun i => rpow z i), ?_⟩
  have hgeom : ∀ m : Nat, (1 - z) * natSum m (fun i => rpow z i) = 1 - rpow z m := by
    intro m
    induction m with
    | zero =>
      rw [natSum_zero, mul_zero', rpow_zero, sub_self']
    | succ m ih =>
      rw [natSum_succ, left_distrib', ih]
      have hterm : (1 - z) * rpow z m = rpow z m - rpow z (m + 1) := by
        rw [sub_def', right_distrib', one_mul', neg_mul', mul_comm' z (rpow z m), ← rpow_succ, sub_def']
      rw [hterm, sub_def', sub_def', sub_def', add_assoc', ← add_assoc' (-rpow z m),
          neg_add', zero_add']
  rw [hgeom q, hz, sub_def', neg_zero', add_zero']

/-- **Theorem 5 (Exact Unit Characterization in `(K[t]/(t^q))[X]`):**
    A polynomial `u ∈ (K[t]/(t^q))[X]` is a unit if and only if its mod-`(t)` reduction
    `π(u) ∈ K[X]` is a unit (i.e. a nonzero constant in `K`). -/
theorem truncPoly_isUnit_iff {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (u : Poly (TruncPoly K q)) :
    IsUnit u ↔ IsUnit (polyModT.toFun u) := by
  constructor
  · exact polyModT.map_isUnit
  · intro hu
    rcases (Poly.field_isUnit_iff _).mp hu with ⟨c, hc, hcu⟩
    let cInv : Poly (TruncPoly K q) := Poly.C ((ofBase q).toFun (Field.inv c))
    let z : Poly (TruncPoly K q) := 1 - cInv * u
    have hz0 : polyModT.toFun z = 0 := by
      rw [polyModT.map_sub, polyModT.map_one, polyModT.map_mul, hcu]
      have hcInv_mod : polyModT.toFun cInv = Poly.C (Field.inv c) := by
        apply Poly.ext; intro k
        change modT.toFun ((Poly.C ((ofBase q).toFun (Field.inv c))).coeff k) = _
        by_cases hk : k = 0
        · subst hk; rfl
        · simp [Poly.coeff_C, hk]; rfl
      rw [hcInv_mod, ← Poly.C_mul, inv_mul_cancel' hc]
      exact sub_self' (1 : Poly K)
    rcases poly_eq_C_tElem_mul_of_modT_zero hq z hz0 with ⟨z', hz'⟩
    have hznil : rpow z q = 0 := by
      rw [hz', rpow_mul_distrib]
      have htq : rpow (Poly.C (tElem hq : TruncPoly K q)) q = 0 := by
        change rpow ((Poly.C_hom (TruncPoly K q)).toFun (tElem hq)) q = 0
        rw [← (Poly.C_hom (TruncPoly K q)).map_rpow, rpow_tElem_zero hq,
            (Poly.C_hom (TruncPoly K q)).map_zero]
      rw [htq, zero_mul']
    have h1z : IsUnit (1 - z) := isUnit_one_sub_of_nilpotent hznil
    have h1z_eq : 1 - z = cInv * u := by
      dsimp [z]
      rw [sub_def', sub_def', neg_add_distrib, neg_neg', ← add_assoc', add_neg', zero_add']
    rw [h1z_eq] at h1z
    exact isUnit_of_mul_isUnit_right (a := cInv) (b := u) h1z

/-- **Theorem 6 (Constant / Degree-0 Irreducible Polynomial in `(K[t]/(t^q))[X]`):**
    For every field `K` and every `q ≥ 2`, the constant polynomial `C t` is IRREDUCIBLE in `(K[t]/(t^q))[X]`! -/
theorem truncPoly_t_irreducible {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q) :
    Irreducible (Poly.C (tElem hq : TruncPoly K q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply tElem_ne_zero (K := K) hq
    exact congrArg (fun p => p.coeff 0) h0
  · intro hu
    have hmod : polyModT.toFun (Poly.C (tElem hq : TruncPoly K q)) = 0 := by
      apply Poly.ext; intro k
      change modT.toFun ((Poly.C (tElem hq : TruncPoly K q)).coeff k) = 0
      by_cases hk : k = 0
      · subst hk; rfl
      · simp [Poly.coeff_C, hk]; rfl
    have hu' := polyModT.map_isUnit hu
    rw [hmod] at hu'
    exact not_isUnit_zero hu'
  · intro g h hgh
    have hmod : polyModT.toFun (Poly.C (tElem hq : TruncPoly K q)) = 0 := by
      apply Poly.ext; intro k
      change modT.toFun ((Poly.C (tElem hq : TruncPoly K q)).coeff k) = 0
      by_cases hk : k = 0
      · subst hk; rfl
      · simp [Poly.coeff_C, hk]; rfl
    have hmul0 : polyModT.toFun g * polyModT.toFun h = 0 := by
      rw [← polyModT.map_mul, ← hgh, hmod]
    have hzero_or : polyModT.toFun g = 0 ∨ polyModT.toFun h = 0 := by
      by_cases hg0 : polyModT.toFun g = 0
      · exact Or.inl hg0
      · by_cases hh0 : polyModT.toFun h = 0
        · exact Or.inr hh0
        · exact absurd hmul0 (Poly.field_mul_ne_zero hg0 hh0)
    -- Helper: if C t = C t * w then polyModT w = 1
    have hcancel : ∀ w : Poly (TruncPoly K q),
        Poly.C (tElem hq) = Poly.C (tElem hq) * w → polyModT.toFun w = 1 := by
      intro w hw
      apply Poly.ext; intro k
      have hc : (Poly.C (tElem hq)).coeff k = (Poly.C (tElem hq) * w).coeff k :=
        congrArg (fun p => p.coeff k) hw
      rw [Poly.coeff_C_mul] at hc
      have h1 : ((Poly.C (tElem hq)).coeff k).coeff ⟨1, by omega⟩ =
                (tElem hq * w.coeff k).coeff ⟨1, by omega⟩ :=
        congrArg (fun a => a.coeff ⟨1, by omega⟩) hc
      rw [mul_tElem_coeff hq] at h1
      simp only [show (1 : Nat) ≠ 0 by omega, dite_false] at h1
      change (w.coeff k).coeff ⟨0, PosNat.pos⟩ = if k = 0 then 1 else 0
      rw [← h1]
      by_cases hk : k = 0
      · subst hk; rfl
      · simp [Poly.coeff_C, hk]; rfl
    rcases hzero_or with hg0 | hh0
    · right
      rcases poly_eq_C_tElem_mul_of_modT_zero hq g hg0 with ⟨g', hg'⟩
      rw [hg', mul_assoc'] at hgh
      have h1 := hcancel (g' * h) hgh
      rw [polyModT.map_mul] at h1
      exact (truncPoly_isUnit_iff hq h).mpr (isUnit_of_mul_isUnit_right (h1 ▸ isUnit_one))
    · left
      rcases poly_eq_C_tElem_mul_of_modT_zero hq h hh0 with ⟨h', hh'⟩
      have hgh' : Poly.C (tElem hq) = Poly.C (tElem hq) * (g * h') := by
        calc Poly.C (tElem hq) = g * h := hgh
          _ = g * (Poly.C (tElem hq) * h') := by rw [hh']
          _ = (Poly.C (tElem hq) * h') * g := mul_comm' _ _
          _ = Poly.C (tElem hq) * (h' * g) := mul_assoc' _ _ _
          _ = Poly.C (tElem hq) * (g * h') := by rw [mul_comm' h' g]
      have h1 := hcancel (g * h') hgh'
      rw [polyModT.map_mul] at h1
      exact (truncPoly_isUnit_iff hq g).mpr (isUnit_of_mul_isUnit_left (h1 ▸ isUnit_one))

/-- **Theorem 7 (Complete Classification of Irreducibles in `(t) ⊆ (K[t]/(t^q))[X]`):**
    For `f ∈ (K[t]/(t^q))[X]` with `π(f) = 0`, `f` is irreducible if and only if
    `f = C t * u` for some unit `u ∈ (K[t]/(t^q))[X]^\times`. -/
theorem truncPoly_ideal_t_irreducible_iff {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (f : Poly (TruncPoly K q)) (hf : polyModT.toFun f = 0) :
    Irreducible f ↔ ∃ u : Poly (TruncPoly K q), IsUnit u ∧ f = Poly.C (tElem hq) * u := by
  constructor
  · intro hirr
    rcases poly_eq_C_tElem_mul_of_modT_zero hq f hf with ⟨u, hu⟩
    rcases hirr.2.2 (Poly.C (tElem hq)) u hu with ht | hu'
    · exact absurd ht (truncPoly_t_irreducible hq).2.1
    · exact ⟨u, hu', hu⟩
  · rintro ⟨u, hu, rfl⟩
    exact irreducible_mul_unit (truncPoly_t_irreducible hq) hu

/-- **Theorem 8 (Irreducibility Lifting from `K[X]` to `(K[t]/(t^q))[X]`):**
    If `π(f)` is irreducible in `K[X]`, then `f` is ALWAYS irreducible in `(K[t]/(t^q))[X]`. -/
theorem truncPoly_lift_irreducible {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (f : Poly (TruncPoly K q)) (hf : Irreducible (polyModT.toFun f)) :
    Irreducible f := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0; subst h0; exact hf.1 polyModT.map_zero
  · intro hu; exact hf.2.1 (polyModT.map_isUnit hu)
  · intro a b hab
    have hmod : polyModT.toFun f = polyModT.toFun a * polyModT.toFun b := by
      rw [hab, polyModT.map_mul]
    rcases hf.2.2 (polyModT.toFun a) (polyModT.toFun b) hmod with ha | hb
    · exact Or.inl ((truncPoly_isUnit_iff hq a).mpr ha)
    · exact Or.inr ((truncPoly_isUnit_iff hq b).mpr hb)

/-- **Theorem 9 (Hensel Obstruction Theorem in `(K[t]/(t^q))[X]`):**
    If `π(f) = a₀ * b₀` in `K[X]` with Bézout identity `u₀ * a₀ + v₀ * b₀ = 1`
    and neither `a₀` nor `b₀` is a unit in `K[X]`, then `f` is REDUCIBLE in `(K[t]/(t^q))[X]`! -/
theorem truncPoly_hensel_reducible {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (f : Poly (TruncPoly K q)) (a₀ b₀ u₀ v₀ : Poly K)
    (hfac : polyModT.toFun f = a₀ * b₀)
    (hbez : u₀ * a₀ + v₀ * b₀ = 1)
    (ha : ¬ IsUnit a₀) (hb : ¬ IsUnit b₀) :
    ¬ Irreducible f := by
  let lift : Poly K → Poly (TruncPoly K q) := (Poly.map (ofBase q)).toFun
  have hmod_lift : ∀ p : Poly K, polyModT.toFun (lift p) = p := fun p =>
    Poly.ext fun k => rfl
  let tP : Poly (TruncPoly K q) := Poly.C (tElem hq)
  -- Inductive Hensel lift: for every m, ∃ g h w, π g = a₀, π h = b₀, f - g * h = t^m * w
  have hlift : ∀ m : Nat, ∃ g h w : Poly (TruncPoly K q),
      polyModT.toFun g = a₀ ∧ polyModT.toFun h = b₀ ∧ f - g * h = rpow tP m * w := by
    intro m
    induction m with
    | zero =>
      refine ⟨lift a₀, lift b₀, f - lift a₀ * lift b₀, hmod_lift a₀, hmod_lift b₀, ?_⟩
      rw [rpow_zero, one_mul']
    | succ m ih =>
      rcases ih with ⟨g, h, w, hg, hh, hrem⟩
      let u := lift u₀
      let v := lift v₀
      -- u * g + v * h ≡ 1 (mod t), so 1 - (u * g + v * h) = t * z
      have hbez_mod : polyModT.toFun (1 - (u * g + v * h)) = 0 := by
        rw [polyModT.map_sub, polyModT.map_one, polyModT.map_add, polyModT.map_mul,
            polyModT.map_mul, hmod_lift u₀, hmod_lift v₀, hg, hh, hbez, sub_self']
      rcases poly_eq_C_tElem_mul_of_modT_zero hq _ hbez_mod with ⟨z, hz⟩
      -- Note: 1 - (u*g + v*h) = tP * z  ==>  u*g + v*h = 1 - tP * z
      have hughv : u * g + v * h = 1 - tP * z := by
        have h1 : (1 : Poly (TruncPoly K q)) = tP * z + (u * g + v * h) := by
          have h0 := congrArg (· + (u * g + v * h)) hz
          rw [sub_def', add_assoc', neg_add', add_zero'] at h0
          exact h0
        calc u * g + v * h
            = (u * g + v * h) + (tP * z + -(tP * z)) := by rw [add_neg', add_zero']
          _ = (tP * z + (u * g + v * h)) + -(tP * z) := by
                rw [← add_assoc', add_comm' (u * g + v * h) (tP * z)]
          _ = 1 - tP * z := by rw [← h1]; rfl
      by_cases hm0 : m = 0
      · -- Base step m = 0: f - g * h has modT = 0, so f - g * h = tP * w1 directly!
        have hfgh0 : polyModT.toFun (f - g * h) = 0 := by
          rw [polyModT.map_sub, polyModT.map_mul, hfac, hg, hh, sub_self']
        rcases poly_eq_C_tElem_mul_of_modT_zero hq _ hfgh0 with ⟨w1, hw1⟩
        refine ⟨g, h, w1, hg, hh, ?_⟩
        rw [hm0, rpow_one]; exact hw1
      · -- Inductive step m ≥ 1: g' = g + t^m * v * w, h' = h + t^m * u * w
        let g' := g + rpow tP m * v * w
        let h' := h + rpow tP m * u * w
        have htm_mod : polyModT.toFun (rpow tP m) = 0 := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [polyModT.map_rpow, rpow_succ]
          have ht0 : polyModT.toFun tP = 0 := by
            apply Poly.ext; intro k
            change modT.toFun ((Poly.C (tElem hq : TruncPoly K q)).coeff k) = 0
            by_cases hk : k = 0
            · subst hk; rfl
            · simp [Poly.coeff_C, hk]; rfl
          rw [ht0, mul_zero']
        have hg' : polyModT.toFun g' = a₀ := by
          dsimp [g']
          rw [polyModT.map_add, polyModT.map_mul, polyModT.map_mul, htm_mod, zero_mul', zero_mul',
              add_zero', hg]
        have hh' : polyModT.toFun h' = b₀ := by
          dsimp [h']
          rw [polyModT.map_add, polyModT.map_mul, polyModT.map_mul, htm_mod, zero_mul', zero_mul',
              add_zero', hh]
        -- Write rpow tP m * rpow tP m = rpow tP (m + 1) * rpow tP (m - 1)
        have htm2 : rpow tP m * rpow tP m = rpow tP (m + 1) * rpow tP (m - 1) := by
          rw [← rpow_add, ← rpow_add]
          congr 1; omega
        refine ⟨g', h', z * w - rpow tP (m - 1) * (v * w) * (u * w), hg', hh', ?_⟩
        -- Verify f - g' * h' = t^{m+1} * (z*w - t^{m-1}*(v*w)*(u*w))
        have hprod : g' * h' = g * h + rpow tP m * (u * g + v * h) * w +
                               (rpow tP m * rpow tP m) * ((v * w) * (u * w)) := by
          dsimp [g', h']
          rw [left_distrib', right_distrib', right_distrib']
          have hmid1 : g * (rpow tP m * u * w) = rpow tP m * (u * g) * w := by
            calc g * (rpow tP m * u * w)
                = (rpow tP m * u * w) * g := mul_comm' _ _
              _ = (rpow tP m * u) * (w * g) := mul_assoc' _ _ _
              _ = (rpow tP m * u) * (g * w) := by rw [mul_comm' w g]
              _ = ((rpow tP m * u) * g) * w := (mul_assoc' _ _ _).symm
              _ = (rpow tP m * (u * g)) * w := by rw [mul_assoc' (rpow tP m) u g]
          have hmid2 : rpow tP m * v * w * h = rpow tP m * (v * h) * w := by
            calc rpow tP m * v * w * h
                = (rpow tP m * v) * (w * h) := mul_assoc' _ _ _
              _ = (rpow tP m * v) * (h * w) := by rw [mul_comm' w h]
              _ = ((rpow tP m * v) * h) * w := (mul_assoc' _ _ _).symm
              _ = (rpow tP m * (v * h)) * w := by rw [mul_assoc' (rpow tP m) v h]
          have hmid : g * (rpow tP m * u * w) + rpow tP m * v * w * h =
                      rpow tP m * (u * g + v * h) * w := by
            rw [hmid1, hmid2, left_distrib', right_distrib']
          have hlast : rpow tP m * v * w * (rpow tP m * u * w) =
                       rpow tP m * rpow tP m * (v * w * (u * w)) := by
            calc rpow tP m * v * w * (rpow tP m * u * w)
                = (rpow tP m * (v * w)) * (rpow tP m * (u * w)) := by
                    rw [mul_assoc' (rpow tP m) v w, mul_assoc' (rpow tP m) u w]
              _ = rpow tP m * ((v * w) * (rpow tP m * (u * w))) := mul_assoc' _ _ _
              _ = rpow tP m * (((v * w) * rpow tP m) * (u * w)) := by rw [← mul_assoc' (v * w)]
              _ = rpow tP m * ((rpow tP m * (v * w)) * (u * w)) := by rw [mul_comm' (v * w) (rpow tP m)]
              _ = rpow tP m * (rpow tP m * ((v * w) * (u * w))) := by rw [mul_assoc' (rpow tP m)]
              _ = (rpow tP m * rpow tP m) * ((v * w) * (u * w)) := (mul_assoc' _ _ _).symm
          rw [add_assoc' (g * h), ← add_assoc' (rpow tP m * v * w * h),
              add_comm' (rpow tP m * v * w * h) (g * (rpow tP m * u * w)), hmid, ← add_assoc', hlast]
        rw [hprod, hughv, htm2]
        have hf_eq : f = g * h + rpow tP m * w := by
          have h1 : f - g * h + g * h = rpow tP m * w + g * h := congrArg (· + g * h) hrem
          rw [sub_def', add_assoc', neg_add', add_zero', add_comm'] at h1
          exact h1
        rw [hf_eq]
        have hstep : rpow tP m * (1 - tP * z) * w = rpow tP m * w - rpow tP (m + 1) * (z * w) := by
          calc rpow tP m * (1 - tP * z) * w
              = (rpow tP m * 1 + rpow tP m * (-(tP * z))) * w := by rw [sub_def', left_distrib']
            _ = (rpow tP m + -(rpow tP m * (tP * z))) * w := by rw [mul_one', mul_neg']
            _ = rpow tP m * w + (-(rpow tP m * tP * z)) * w := by
                  rw [right_distrib', mul_assoc' (rpow tP m) tP z]
            _ = rpow tP m * w + -(rpow tP (m + 1) * (z * w)) := by
                  rw [neg_mul', ← rpow_succ, mul_assoc' (rpow tP (m + 1)) z w]
            _ = rpow tP m * w - rpow tP (m + 1) * (z * w) := rfl
        rw [hstep]
        let A := g * h
        let B := rpow tP m * w
        let C1 := rpow tP (m + 1) * (z * w)
        let C2 := rpow tP (m + 1) * rpow tP (m - 1) * (v * w * (u * w))
        have hcancel_ab : (A + B) - (A + (B - C1) + C2) = C1 - C2 := by
          calc (A + B) - (A + (B - C1) + C2)
              = (A + B) + ((-(A + (B + (-C1)))) + (-C2)) := by rw [sub_def', sub_def', neg_add_distrib]
            _ = (A + B) + (((-A) + ((-B) + C1)) + (-C2)) := by
                  rw [neg_add_distrib, neg_add_distrib, neg_neg']
            _ = ((A + B) + ((-A) + (-B))) + (C1 + (-C2)) := by
                  rw [← add_assoc', ← add_assoc' (-A) (-B) C1, ← add_assoc' (A + B), add_assoc']
            _ = ((A + (-A)) + (B + (-B))) + (C1 - C2) := by
                  congr 1
                  rw [add_assoc' A B, ← add_assoc' B (-A), add_comm' B (-A),
                      add_assoc' (-A) B, ← add_assoc']
            _ = C1 - C2 := by rw [add_neg', add_neg', add_zero', zero_add']
        rw [hcancel_ab]
        dsimp [C1, C2]
        calc rpow tP (m + 1) * (z * w) - rpow tP (m + 1) * rpow tP (m - 1) * (v * w * (u * w))
            = rpow tP (m + 1) * (z * w) + -(rpow tP (m + 1) * (rpow tP (m - 1) * (v * w * (u * w)))) := by
                rw [sub_def', mul_assoc' (rpow tP (m + 1))]
          _ = rpow tP (m + 1) * (z * w) + rpow tP (m + 1) * (-(rpow tP (m - 1) * (v * w) * (u * w))) := by
                rw [mul_neg', mul_assoc' (rpow tP (m - 1)) (v * w) (u * w)]
          _ = rpow tP (m + 1) * (z * w - rpow tP (m - 1) * (v * w) * (u * w)) := by
                rw [← left_distrib', ← sub_def']
  -- Apply hlift at m = q: tP^q = 0, so f = g * h!
  rcases hlift q with ⟨g, h, w, hg, hh, hrem⟩
  have htq : rpow tP q = 0 := by
    change rpow ((Poly.C_hom (TruncPoly K q)).toFun (tElem hq)) q = 0
    rw [← (Poly.C_hom (TruncPoly K q)).map_rpow, rpow_tElem_zero hq,
        (Poly.C_hom (TruncPoly K q)).map_zero]
  rw [htq, zero_mul', sub_eq_zero_iff] at hrem
  intro hirr
  rcases hirr.2.2 g h hrem with hgu | hhu
  · exact ha (hg ▸ polyModT.map_isUnit hgu)
  · exact hb (hh ▸ polyModT.map_isUnit hhu)

/-- The `t^1`-coefficient projection `π₁ : (K[t]/(t^q))[X] → K[X]` (linear map, for `q ≥ 2`). -/
def polyT1 {K : Type u} [CRing K] {q : Nat} (hq : 2 ≤ q) (f : Poly (TruncPoly K q)) : Poly K where
  coeff := fun d => (f.coeff d).coeff ⟨1, by omega⟩
  finite_support := by
    rcases f.finite_support with ⟨N, hN⟩
    exact ⟨N, fun d hd => by rw [hN d hd]; rfl⟩

/-- **Leibniz rule for `π₁`:** `π₁(g * h) = π(g) * π₁(h) + π₁(g) * π(h)` in `K[X]`. -/
theorem polyT1_mul {K : Type u} [CRing K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (g h : Poly (TruncPoly K q)) :
    polyT1 hq (g * h) = polyModT.toFun g * polyT1 hq h + polyT1 hq g * polyModT.toFun h := by
  apply Poly.ext; intro d
  change (natSum (d + 1) (fun i => g.coeff i * h.coeff (d - i))).coeff ⟨1, by omega⟩ =
         natSum (d + 1) (fun i => (g.coeff i).coeff ⟨0, PosNat.pos⟩ * (h.coeff (d - i)).coeff ⟨1, by omega⟩) +
         natSum (d + 1) (fun i => (g.coeff i).coeff ⟨1, by omega⟩ * (h.coeff (d - i)).coeff ⟨0, PosNat.pos⟩)
  have hsum_coeff : ∀ (n : Nat) (F : Nat → TruncPoly K q),
      (natSum n F).coeff ⟨1, by omega⟩ = natSum n (fun i => (F i).coeff ⟨1, by omega⟩) := by
    intro n F; induction n with
    | zero => rfl
    | succ n ih =>
      change (natSum n F).coeff ⟨1, by omega⟩ + (F n).coeff ⟨1, by omega⟩ = _
      rw [ih]; rfl
  rw [hsum_coeff, ← natSum_add]
  apply natSum_congr; intro i _
  change natSum 2 (fun j => (g.coeff i).get j * (h.coeff (d - i)).get (1 - j)) = _
  rw [natSum_succ, natSum_succ, natSum_zero, zero_add']
  rw [get_lt _ (by omega : 0 < q), get_lt _ (by omega : 1 < q),
      get_lt _ (by omega : 1 < q), get_lt _ (by omega : 0 < q)]

/-- Primality in a commutative ring `R`. -/
def IsPrime {R : Type u} [CRing R] (p : R) : Prop :=
  p ≠ 0 ∧ ¬ IsUnit p ∧ ∀ a b : R, (∃ q : R, a * b = p * q) → (∃ q : R, a = p * q) ∨ (∃ q : R, b = p * q)

/-- `X` is prime in `K[X]` for every field `K`. -/
theorem poly_X_isPrime {K : Type u} [Field K] : IsPrime (Poly.X : Poly K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun p => p.coeff 1) h0
    exact NontrivialCRing.one_ne_zero h1
  · intro hu
    rcases (Poly.field_isUnit_iff _).mp hu with ⟨c, _, hc⟩
    have h1 := congrArg (fun p => p.coeff 1) hc
    exact NontrivialCRing.one_ne_zero h1
  · intro a b ⟨q, hq⟩
    have h0 : a.coeff 0 * b.coeff 0 = 0 := by
      have hc := congrArg (fun p => p.coeff 0) hq
      rw [Poly.coeff_mul_zero, Poly.coeff_mul_zero, Poly.coeff_X] at hc
      simp only [show (0 : Nat) ≠ 1 by omega, ite_false, zero_mul'] at hc
      exact hc
    have hdivX : ∀ p : Poly K, p.coeff 0 = 0 → ∃ r : Poly K, p = Poly.X * r := by
      intro p hp0
      refine ⟨{
        coeff := fun k => p.coeff (k + 1)
        finite_support := by
          rcases p.finite_support with ⟨N, hN⟩
          exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩
      }, Poly.ext fun k => ?_⟩
      rw [Poly.coeff_mul]
      by_cases hk : k = 0
      · subst hk; rw [natSum_succ, natSum_zero, zero_add', Poly.coeff_X]
        simp only [show (0 : Nat) ≠ 1 by omega, ite_false, zero_mul', hp0]
      · rw [natSum_single (k + 1) 1 (by omega)]
        · rw [Poly.coeff_X, if_pos rfl, one_mul']
          change p.coeff k = p.coeff (k - 1 + 1)
          congr 1; omega
        · intro i _ hne
          rw [Poly.coeff_X, if_neg hne, zero_mul']
    rcases field_mul_eq_zero h0 with ha0 | hb0
    · exact Or.inl (hdivX a ha0)
    · exact Or.inr (hdivX b hb0)

/-- **Theorem 10 (Eisenstein Irreducibility Criterion in `(K[t]/(t^q))[X]`):**
    If `f ∈ (K[t]/(t^q))[X]` (`q ≥ 2`) satisfies:
      - `π(f) = C c * p^e` with `c ≠ 0`, `e ≥ 1`, and `p` prime in `K[X]`,
      - `p ∤ π₁(f)` in `K[X]`,
    then `f` is **IRREDUCIBLE** in `(K[t]/(t^q))[X]`! (Even when `e ≥ 2`, so `π(f)` is reducible!) -/
theorem truncPoly_eisenstein_irreducible {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (f : Poly (TruncPoly K q)) (c : K) (hc : c ≠ 0) (p : Poly K) (hp : IsPrime p)
    (e : Nat) (he : 1 ≤ e)
    (hmod : polyModT.toFun f = Poly.C c * rpow p e)
    (heis : ∀ r : Poly K, polyT1 hq f ≠ p * r) :
    Irreducible f := by
  -- Helper: if p is prime and p^m = a * b, then either a is a unit or p ∣ a
  have hdiv_or_unit : ∀ (m : Nat) (a b : Poly K), a * b = Poly.C c * rpow p m →
      IsUnit a ∨ (∃ r : Poly K, a = p * r) := by
    intro m
    induction m with
    | zero =>
      intro a b hab
      rw [rpow_zero, mul_one'] at hab
      left
      exact isUnit_of_mul_isUnit_left (hab ▸ (Poly.field_isUnit_iff _).mpr ⟨c, hc, rfl⟩)
    | succ m ih =>
      intro a b hab
      rw [rpow_succ] at hab
      have hpdiv : ∃ r : Poly K, a * b = p * r :=
        ⟨Poly.C c * rpow p m, by rw [hab, ← mul_assoc', mul_comm' (Poly.C c * rpow p m) p]⟩
      rcases hp.2.2 a b hpdiv with ha | hb
      · exact Or.inr ha
      · rcases hb with ⟨b', rfl⟩
        have hcancel : a * b' = Poly.C c * rpow p m := by
          have hsub : p * (a * b' - Poly.C c * rpow p m) = 0 := by
            rw [sub_def', left_distrib', mul_neg', ← mul_assoc', mul_comm' p a, mul_assoc', hab,
                ← mul_assoc' (Poly.C c) (rpow p m) p, mul_comm' (Poly.C c * rpow p m) p, add_neg']
          by_cases h0 : a * b' - Poly.C c * rpow p m = 0
          · exact (sub_eq_zero_iff _ _).mp h0
          · exact absurd hsub (Poly.field_mul_ne_zero hp.1 h0)
        exact ih a b' hcancel
  refine ⟨?_, ?_, ?_⟩
  · intro h0; subst h0
    rw [polyModT.map_zero] at hmod
    have hpne : rpow p e ≠ 0 := by
      clear hmod he
      induction e with
      | zero => exact NontrivialCRing.one_ne_zero
      | succ k ih => rw [rpow_succ]; exact Poly.field_mul_ne_zero ih hp.1
    have hcne : (Poly.C c : Poly K) ≠ 0 := by
      intro h; exact hc (congrArg (fun r => r.coeff 0) h)
    exact Poly.field_mul_ne_zero hcne hpne hmod.symm
  · intro hu
    have hu' := polyModT.map_isUnit hu
    rw [hmod] at hu'
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [rpow_succ] at hu'
    exact hp.2.1 (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu'))
  · intro g h hgh
    have hmod_gh : polyModT.toFun g * polyModT.toFun h = Poly.C c * rpow p e := by
      rw [← polyModT.map_mul, ← hgh, hmod]
    rcases hdiv_or_unit e (polyModT.toFun g) (polyModT.toFun h) hmod_gh with hgu | ⟨rg, hrg⟩
    · exact Or.inl ((truncPoly_isUnit_iff hq g).mpr hgu)
    · have hmod_hg : polyModT.toFun h * polyModT.toFun g = Poly.C c * rpow p e := by
        rw [mul_comm', hmod_gh]
      rcases hdiv_or_unit e (polyModT.toFun h) (polyModT.toFun g) hmod_hg with hhu | ⟨rh, hrh⟩
      · exact Or.inr ((truncPoly_isUnit_iff hq h).mpr hhu)
      · exfalso
        -- Both π(g) and π(h) are divisible by p, so by Leibniz rule p ∣ π₁(g * h) = π₁(f)!
        have ht1 : polyT1 hq f = p * (rg * polyT1 hq h + polyT1 hq g * rh) := by
          rw [hgh, polyT1_mul hq, hrg, hrh, left_distrib', mul_assoc',
              mul_comm' (polyT1 hq g) (p * rh), mul_assoc' p rh (polyT1 hq g),
              mul_comm' rh (polyT1 hq g)]
        exact heis _ ht1

/-- **Corollary (Explicit Eisenstein Irreducibles `X^e + t`):**
    For every field `K`, every `q ≥ 2`, and every `e ≥ 2`, the polynomial `X^e + C t`
    is **IRREDUCIBLE** in `(K[t]/(t^q))[X]`, even though its mod-`(t)` reduction `X^e` is reducible! -/
theorem truncPoly_X_pow_plus_t_irreducible {K : Type u} [Field K] {q : Nat} [PosNat q] (hq : 2 ≤ q)
    (e : Nat) (he : 1 ≤ e) :
    Irreducible (rpow (Poly.X : Poly (TruncPoly K q)) e + Poly.C (tElem hq)) := by
  apply truncPoly_eisenstein_irreducible hq _ 1 NontrivialCRing.one_ne_zero Poly.X poly_X_isPrime e he
  · rw [polyModT.map_add, polyModT.map_rpow]
    have hX : polyModT.toFun (Poly.X : Poly (TruncPoly K q)) = Poly.X := by
      apply Poly.ext; intro k
      change modT.toFun ((Poly.X : Poly (TruncPoly K q)).coeff k) = (Poly.X : Poly K).coeff k
      by_cases hk : k = 1
      · subst hk; rfl
      · simp [Poly.coeff_X, hk]; rfl
    have ht : polyModT.toFun (Poly.C (tElem hq : TruncPoly K q)) = 0 := by
      apply Poly.ext; intro k
      change modT.toFun ((Poly.C (tElem hq : TruncPoly K q)).coeff k) = 0
      by_cases hk : k = 0
      · subst hk; rfl
      · simp [Poly.coeff_C, hk]; rfl
    rw [hX, ht, add_zero']
    exact (one_mul' _).symm
  · intro r hr
    have h0 := congrArg (fun p => p.coeff 0) hr
    rw [Poly.coeff_mul_zero, Poly.coeff_X] at h0
    simp only [show (0 : Nat) ≠ 1 by omega, ite_false, zero_mul'] at h0
    -- Compute (polyT1 (X^e + C t)).coeff 0 = 1
    have hL : (polyT1 hq (rpow (Poly.X : Poly (TruncPoly K q)) e + Poly.C (tElem hq))).coeff 0 = 1 := by
      change ((rpow (Poly.X : Poly (TruncPoly K q)) e).coeff 0 +
              (Poly.C (tElem hq : TruncPoly K q)).coeff 0).coeff ⟨1, by omega⟩ = 1
      rw [Poly.coeff_X_pow]
      have he0 : (0 : Nat) ≠ e := by omega
      simp only [he0, ite_false, zero_add', Poly.coeff_C, ite_true]
      rfl
    rw [hL] at h0
    exact NontrivialCRing.one_ne_zero h0

end TruncPoly

/-! ### Modular Phenomena Directly in `F_n(I)[X]` When `char(F) | n` (i.e., `natCast n = 0` in `F`) -/

namespace NCRing

/-- **Theorem 11 (Modular Nilpotency):**
    Whenever `n ≥ 1` and `(natCast n : F) = 0` (i.e. `char(F) | n`), the element
    `s = I_1 + I_2 + ... + I_n ∈ F_n(I)` is nonzero and satisfies `s^2 = 0`.
    Hence `F_n(I)` is NOT reduced! -/
theorem modular_nilpotent {F : Type u} [Field F] (n : Nat) [PosNat n]
    (hn0 : (natCast n : F) = 0) :
    let s : NCRing F n := ⟨0, fun _ => 1⟩
    s ≠ 0 ∧ s * s = 0 ∧ ¬ IsReduced (NCRing F n) := by
  let s : NCRing F n := ⟨0, fun _ => 1⟩
  have hsne : s ≠ 0 := by
    intro h
    have h0 := congrArg (fun x => x.indet ⟨0, PosNat.pos⟩) h
    exact NontrivialCRing.one_ne_zero h0
  have hsq : s * s = 0 := by
    refine ext (mul_zero' 0) (fun k => ?_)
    change (0 : F) * 1 + 1 * 0 + natSum n (fun _ => (1 : F) * 1) = 0
    rw [zero_mul', mul_zero', add_zero', zero_add']
    have hsum1 : ∀ m : Nat, natSum m (fun _ => (1 : F) * 1) = natCast m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [natSum_succ, ih, one_mul', natCast]
    rw [hsum1 n, hn0]
  refine ⟨hsne, hsq, fun hred => hsne (hred s ⟨2, ?_⟩)⟩
  rw [rpow_succ, rpow_one, hsq]

/-- **Theorem 12 (Modular Non-Constant Units of Every Degree):**
    Whenever `n ≥ 1` and `(natCast n : F) = 0`, for EVERY `d ≥ 1`, the polynomial
    `1 + C(I_1 + ... + I_n) * X^d` is a **non-constant unit** of `F_n(I)[X]`! -/
theorem modular_nonconst_units {F : Type u} [Field F] (n : Nat) [PosNat n]
    (hn0 : (natCast n : F) = 0) (d : Nat) (hd : 1 ≤ d) :
    let s : NCRing F n := ⟨0, fun _ => 1⟩
    let u : Poly (NCRing F n) := 1 + Poly.C s * rpow Poly.X d
    IsUnit u ∧ ¬ ∃ c : NCRing F n, u = Poly.C c := by
  rcases modular_nilpotent n hn0 with ⟨hsne, hsq, _⟩
  let s : NCRing F n := ⟨0, fun _ => 1⟩
  let u : Poly (NCRing F n) := 1 + Poly.C s * rpow Poly.X d
  refine ⟨⟨1 - Poly.C s * rpow Poly.X d, ?_⟩, ?_⟩
  · -- (1 + C s * X^d) * (1 - C s * X^d) = 1 - (C s)^2 * X^{2d} = 1
    rw [sub_def', left_distrib', mul_one', mul_neg', right_distrib', one_mul', neg_add_distrib,
        add_assoc' 1, ← add_assoc' (Poly.C s * rpow Poly.X d), add_neg', zero_add']
    have hsqP : (Poly.C s * rpow Poly.X d) * (Poly.C s * rpow Poly.X d) = 0 := by
      have hC0 : Poly.C (0 : NCRing F n) = 0 := (Poly.C_hom (NCRing F n)).map_zero
      rw [mul_assoc' (Poly.C s), ← mul_assoc' (rpow Poly.X d) (Poly.C s),
          mul_comm' (rpow Poly.X d) (Poly.C s), mul_assoc' (Poly.C s),
          ← mul_assoc' (Poly.C s) (Poly.C s), ← Poly.C_mul, hsq, hC0, zero_mul']
    rw [hsqP, neg_zero', add_zero']
  · rintro ⟨c, hc⟩
    have hcd := congrArg (fun p => p.coeff d) hc
    rw [Poly.coeff_add, Poly.coeff_one, Poly.coeff_C_mul, Poly.coeff_X_pow, Poly.coeff_C] at hcd
    have hd0 : d ≠ 0 := by omega
    simp only [hd0, ite_false, ite_true, zero_add', mul_one'] at hcd
    exact hsne hcd

/-- **Theorem 13 (Existence of Constant / Degree-0 Irreducibles from Local Artinian Factors):**
    Whenever `F[C_n] ≃+* (F[t]/(t^q)) × B` (for `q ≥ 2`, `B` any nontrivial commutative ring)
    or `F[C_n] ≃+* F[t]/(t^q)`, `F_n(I)[X]` possesses a **constant (degree-0) irreducible polynomial**! -/
theorem modular_const_irreducible_direct {F : Type u} [Field F] {n q : Nat} [PosNat n] [PosNat q]
    (hq : 2 ≤ q) (e : RingEquiv (CyclicGroupRing F n) (TruncPoly F q)) :
    ∃ c : NCRing F n, Irreducible (Poly.C c) := by
  let c : NCRing F n := ofProd PosNat.pos (1, e.invFun (TruncPoly.tElem hq))
  refine ⟨c, ?_⟩
  rw [ncPoly_irreducible_iff F n (Poly.C c)]
  right
  have h1 : ((ncPolyEquiv F n).toFun (Poly.C c)).1 = 1 := by
    apply Poly.ext; intro k
    change (toProd PosNat.pos ((Poly.C c).coeff k)).1 = (1 : Poly F).coeff k
    by_cases hk : k = 0
    · subst hk
      change (toProd PosNat.pos c).1 = 1
      dsimp [c]; rw [toProd_ofProd]
    · simp only [Poly.coeff_C, Poly.coeff_one, hk, ite_false]; rfl
  have h2 : (Poly.mapEquiv e).toFun ((ncPolyEquiv F n).toFun (Poly.C c)).2 =
            Poly.C (TruncPoly.tElem hq) := by
    apply Poly.ext; intro k
    change e.toFun (toProd PosNat.pos ((Poly.C c).coeff k)).2 =
           (Poly.C (TruncPoly.tElem hq)).coeff k
    by_cases hk : k = 0
    · subst hk
      change e.toFun (toProd PosNat.pos c).2 = TruncPoly.tElem hq
      dsimp [c]; rw [toProd_ofProd, e.right_inv]
    · simp only [Poly.coeff_C, hk, ite_false]
      have h0 : (toProd PosNat.pos (0 : NCRing F n)).2 = 0 :=
        congrArg Prod.snd (ncRingEquiv F n PosNat.pos).map_zero
      rw [h0, e.map_zero]
  refine ⟨h1 ▸ isUnit_one, ?_⟩
  rw [(Poly.mapEquiv e).irreducible_iff, h2]
  exact TruncPoly.truncPoly_t_irreducible hq

theorem modular_const_irreducible_factor {F : Type u} [Field F] {B : Type v} [NontrivialCRing B]
    {n q : Nat} [PosNat n] [PosNat q] (hq : 2 ≤ q)
    (e : RingEquiv (CyclicGroupRing F n) (TruncPoly F q × B)) :
    ∃ c : NCRing F n, Irreducible (Poly.C c) := by
  let c : NCRing F n := ofProd PosNat.pos (1, e.invFun (TruncPoly.tElem hq, 1))
  refine ⟨c, ?_⟩
  rw [ncPoly_irreducible_iff F n (Poly.C c)]
  right
  have h1 : ((ncPolyEquiv F n).toFun (Poly.C c)).1 = 1 := by
    apply Poly.ext; intro k
    change (toProd PosNat.pos ((Poly.C c).coeff k)).1 = (1 : Poly F).coeff k
    by_cases hk : k = 0
    · subst hk
      change (toProd PosNat.pos c).1 = 1
      dsimp [c]; rw [toProd_ofProd]
    · simp only [Poly.coeff_C, Poly.coeff_one, hk, ite_false]; rfl
  let ePoly := (Poly.mapEquiv e).trans (Poly.prodEquiv (TruncPoly F q) B)
  have h2 : ePoly.toFun ((ncPolyEquiv F n).toFun (Poly.C c)).2 =
            (Poly.C (TruncPoly.tElem hq), 1) := by
    apply Prod.ext
    · apply Poly.ext; intro k
      change (e.toFun (toProd PosNat.pos ((Poly.C c).coeff k)).2).1 =
             (Poly.C (TruncPoly.tElem hq)).coeff k
      by_cases hk : k = 0
      · subst hk
        change (e.toFun (toProd PosNat.pos c).2).1 = TruncPoly.tElem hq
        dsimp [c]; rw [toProd_ofProd, e.right_inv]
      · simp only [Poly.coeff_C, hk, ite_false]
        have h0 : (toProd PosNat.pos (0 : NCRing F n)).2 = 0 :=
          congrArg Prod.snd (ncRingEquiv F n PosNat.pos).map_zero
        rw [h0, e.map_zero]; rfl
    · apply Poly.ext; intro k
      change (e.toFun (toProd PosNat.pos ((Poly.C c).coeff k)).2).2 = (1 : Poly B).coeff k
      by_cases hk : k = 0
      · subst hk
        change (e.toFun (toProd PosNat.pos c).2).2 = 1
        dsimp [c]; rw [toProd_ofProd, e.right_inv]
      · simp only [Poly.coeff_C, Poly.coeff_one, hk, ite_false]
        have h0 : (toProd PosNat.pos (0 : NCRing F n)).2 = 0 :=
          congrArg Prod.snd (ncRingEquiv F n PosNat.pos).map_zero
        rw [h0, e.map_zero]; rfl
  refine ⟨h1 ▸ isUnit_one, ?_⟩
  rw [ePoly.irreducible_iff, h2]
  exact (prod_irreducible_iff _ _).mpr (Or.inl ⟨TruncPoly.truncPoly_t_irreducible hq, isUnit_one⟩)

/-- **Explicit Unconditional Modular Isomorphism for `n = 2`, `char(F) = 2`:**
    When `(1 : F) + 1 = 0`, `F[C_2] ≃+* F[t]/(t^2)` via `a + b g ↦ (a + b) + b t`. -/
def cyclicGroupRing_two_char2_equiv (F : Type u) [Field F] (h2 : (1 : F) + 1 = 0) :
    RingEquiv (CyclicGroupRing F 2) (TruncPoly F 2) :=
  have hneg : ∀ x : F, -x = x := fun x =>
    neg_eq_of_add_eq_zero (by
      have h : x + x = x * ((1 : F) + 1) := by rw [left_distrib', mul_one']
      rw [h, h2, mul_zero'])
  have hadd_self : ∀ x : F, x + x = 0 := fun x => by
    have h : x + x = x * ((1 : F) + 1) := by rw [left_distrib', mul_one']
    rw [h, h2, mul_zero']
  { toFun := fun a =>
      ⟨fun j => if j.val = 0 then a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩
                else a.coeff ⟨1, by omega⟩⟩
    invFun := fun b =>
      ⟨fun i => if i.val = 0 then b.coeff ⟨0, by omega⟩ + b.coeff ⟨1, by omega⟩
                else b.coeff ⟨1, by omega⟩⟩
    left_inv := fun a => CyclicGroupRing.ext fun i => by
      have hilt := i.isLt
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hieq]
        change (a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩) + a.coeff ⟨1, by omega⟩ =
               a.coeff ⟨0, by omega⟩
        rw [add_assoc', hadd_self, add_zero']
      · have hieq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]; rfl
    right_inv := fun b => TruncPoly.ext fun j => by
      have hjlt := j.isLt
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hjeq]
        change (b.coeff ⟨0, by omega⟩ + b.coeff ⟨1, by omega⟩) + b.coeff ⟨1, by omega⟩ =
               b.coeff ⟨0, by omega⟩
        rw [add_assoc', hadd_self, add_zero']
      · have hjeq : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjeq]; rfl
    map_zero := TruncPoly.ext fun j => by
      change (if j.val = 0 then (0 : F) + 0 else 0) = 0
      by_cases hj : j.val = 0 <;> simp [hj, add_zero']
    map_one := TruncPoly.ext fun j => by
      change (if j.val = 0 then (1 : F) + 0 else 0) = if j.val = 0 then 1 else 0
      by_cases hj : j.val = 0 <;> simp [hj, add_zero']
    map_add := fun a b => TruncPoly.ext fun j => by
      change (if j.val = 0 then (a.coeff ⟨0, _⟩ + b.coeff ⟨0, _⟩) + (a.coeff ⟨1, _⟩ + b.coeff ⟨1, _⟩)
              else a.coeff ⟨1, _⟩ + b.coeff ⟨1, _⟩) =
             (if j.val = 0 then a.coeff ⟨0, _⟩ + a.coeff ⟨1, _⟩ else a.coeff ⟨1, _⟩) +
             (if j.val = 0 then b.coeff ⟨0, _⟩ + b.coeff ⟨1, _⟩ else b.coeff ⟨1, _⟩)
      by_cases hj : j.val = 0
      · simp only [hj, ite_true]
        rw [add_assoc', add_assoc']; congr 1
        rw [← add_assoc', add_comm' (b.coeff ⟨0, _⟩), add_assoc']
      · simp only [hj, ite_false]
    map_mul := fun a b => TruncPoly.ext fun j => by
      have hc0 : (a * b).coeff ⟨0, by omega⟩ =
          a.coeff ⟨0, by omega⟩ * b.coeff ⟨0, by omega⟩ +
          a.coeff ⟨1, by omega⟩ * b.coeff ⟨1, by omega⟩ := by
        change natSum 2 (fun i => a.get PosNat.pos i * b.get PosNat.pos (0 + 2 - i)) = _
        rw [natSum_succ, natSum_succ, natSum_zero, zero_add']; dsimp [CyclicGroupRing.get]
      have hc1 : (a * b).coeff ⟨1, by omega⟩ =
          a.coeff ⟨0, by omega⟩ * b.coeff ⟨1, by omega⟩ +
          a.coeff ⟨1, by omega⟩ * b.coeff ⟨0, by omega⟩ := by
        change natSum 2 (fun i => a.get PosNat.pos i * b.get PosNat.pos (1 + 2 - i)) = _
        rw [natSum_succ, natSum_succ, natSum_zero, zero_add']; dsimp [CyclicGroupRing.get]
      by_cases hj : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hjeq]
        change (a * b).coeff ⟨0, by omega⟩ + (a * b).coeff ⟨1, by omega⟩ =
               natSum 1 (fun i =>
                 (TruncPoly.mk (fun k : Fin 2 => if k.val = 0 then a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩ else a.coeff ⟨1, by omega⟩)).get i *
                 (TruncPoly.mk (fun k : Fin 2 => if k.val = 0 then b.coeff ⟨0, by omega⟩ + b.coeff ⟨1, by omega⟩ else b.coeff ⟨1, by omega⟩)).get (0 - i))
        rw [natSum_succ, natSum_zero, zero_add', hc0, hc1]
        let a0 := a.coeff ⟨0, by omega⟩; let a1 := a.coeff ⟨1, by omega⟩
        let b0 := b.coeff ⟨0, by omega⟩; let b1 := b.coeff ⟨1, by omega⟩
        change (a0 * b0 + a1 * b1) + (a0 * b1 + a1 * b0) = (a0 + a1) * (b0 + b1)
        calc (a0 * b0 + a1 * b1) + (a0 * b1 + a1 * b0)
            = a0 * b0 + (a1 * b1 + (a0 * b1 + a1 * b0)) := add_assoc' _ _ _
          _ = a0 * b0 + ((a0 * b1 + a1 * b0) + a1 * b1) := by rw [add_comm' (a1 * b1)]
          _ = a0 * b0 + ((a1 * b0 + a0 * b1) + a1 * b1) := by rw [add_comm' (a0 * b1) (a1 * b0)]
          _ = a0 * b0 + (a1 * b0 + (a0 * b1 + a1 * b1)) := by rw [add_assoc' (a1 * b0)]
          _ = (a0 * b0 + a1 * b0) + (a0 * b1 + a1 * b1) := (add_assoc' _ _ _).symm
          _ = (a0 + a1) * (b0 + b1) := by rw [left_distrib', right_distrib', right_distrib']
      · have hjeq : j = ⟨1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hjeq]
        change (a * b).coeff ⟨1, by omega⟩ =
               natSum 2 (fun i =>
                 (TruncPoly.mk (fun k : Fin 2 => if k.val = 0 then a.coeff ⟨0, by omega⟩ + a.coeff ⟨1, by omega⟩ else a.coeff ⟨1, by omega⟩)).get i *
                 (TruncPoly.mk (fun k : Fin 2 => if k.val = 0 then b.coeff ⟨0, by omega⟩ + b.coeff ⟨1, by omega⟩ else b.coeff ⟨1, by omega⟩)).get (1 - i))
        rw [natSum_succ, natSum_succ, natSum_zero, zero_add', hc1]
        let a0 := a.coeff ⟨0, by omega⟩; let a1 := a.coeff ⟨1, by omega⟩
        let b0 := b.coeff ⟨0, by omega⟩; let b1 := b.coeff ⟨1, by omega⟩
        change a0 * b1 + a1 * b0 = (a0 + a1) * b1 + a1 * (b0 + b1)
        calc a0 * b1 + a1 * b0
            = a0 * b1 + (a1 * b0 + 0) := by rw [add_zero']
          _ = a0 * b1 + (a1 * b0 + (a1 * b1 + a1 * b1)) := by rw [hadd_self]
          _ = a0 * b1 + ((a1 * b0 + a1 * b1) + a1 * b1) := by rw [← add_assoc' (a1 * b0)]
          _ = a0 * b1 + (a1 * b1 + (a1 * b0 + a1 * b1)) := by rw [add_comm' (a1 * b0 + a1 * b1)]
          _ = (a0 * b1 + a1 * b1) + (a1 * b0 + a1 * b1) := (add_assoc' _ _ _).symm
          _ = (a0 + a1) * b1 + a1 * (b0 + b1) := by rw [right_distrib', left_distrib'] }

/-- **Theorem 14 (Complete Unconditional Dichotomy for `F_2(I)[X]` Across ALL Fields `F`):**
    For EVERY field `F`:
      - `(1 : F) + 1 = 0` (`char(F) = 2`)
      ↔ `¬ IsReduced (NCRing F 2)`
      ↔ `∃ u : Poly (NCRing F 2), IsUnit u ∧ ¬ ∃ c, u = Poly.C c`
      ↔ `∃ c : NCRing F 2, Irreducible (Poly.C c)`. -/
theorem dichotomy_n2 (F : Type u) [Field F] :
    (((1 : F) + 1 = 0) ↔ ¬ IsReduced (NCRing F 2)) ∧
    (((1 : F) + 1 = 0) ↔ ∃ u : Poly (NCRing F 2), IsUnit u ∧ ¬ ∃ c, u = Poly.C c) ∧
    (((1 : F) + 1 = 0) ↔ ∃ c : NCRing F 2, Irreducible (Poly.C c)) := by
  have h2cast : (natCast 2 : F) = (1 : F) + 1 := by
    simp [natCast, zero_add']
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h2
    exact (modular_nilpotent 2 (h2cast.trans h2)).2.2
  · intro hnred
    apply Classical.byContradiction
    intro hne
    exact hnred (semisimple_reduced (fun _ : Fin 2 => F) (cyclicGroupRing_two_equiv F hne))
  · intro h2
    rcases modular_nonconst_units 2 (h2cast.trans h2) 1 (Nat.le_refl 1) with ⟨hu, hnc⟩
    exact ⟨_, hu, hnc⟩
  · rintro ⟨u, hu, hnc⟩
    apply Classical.byContradiction
    intro hne
    exact hnc (semisimple_no_nonconst_units (fun _ : Fin 2 => F) (cyclicGroupRing_two_equiv F hne) u hu)
  · intro h2
    exact modular_const_irreducible_direct (by omega : 2 ≤ 2) (cyclicGroupRing_two_char2_equiv F h2)
  · rintro ⟨c, hc⟩
    apply Classical.byContradiction
    intro hne
    exact semisimple_no_const_irreducibles (fun _ : Fin 2 => F) (cyclicGroupRing_two_equiv F hne) c hc

end NCRing
end NeutrosophicIrreduciblePoly

-- Axiom verification of all main theorems:
#print axioms NeutrosophicIrreduciblePoly.prod_irreducible_iff
#print axioms NeutrosophicIrreduciblePoly.pi_irreducible_iff
#print axioms NeutrosophicIrreduciblePoly.NCRing.ncPoly_irreducible_iff
#print axioms NeutrosophicIrreduciblePoly.NCRing.classical_poly_not_irreducible
#print axioms NeutrosophicIrreduciblePoly.NCRing.semisimple_irreducible_iff
#print axioms NeutrosophicIrreduciblePoly.NCRing.semisimple_no_nonconst_units
#print axioms NeutrosophicIrreduciblePoly.NCRing.semisimple_no_const_irreducibles
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_isUnit_iff
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_t_irreducible
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_ideal_t_irreducible_iff
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_lift_irreducible
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_hensel_reducible
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_eisenstein_irreducible
#print axioms NeutrosophicIrreduciblePoly.TruncPoly.truncPoly_X_pow_plus_t_irreducible
#print axioms NeutrosophicIrreduciblePoly.NCRing.modular_nilpotent
#print axioms NeutrosophicIrreduciblePoly.NCRing.modular_nonconst_units
#print axioms NeutrosophicIrreduciblePoly.NCRing.modular_const_irreducible_direct
#print axioms NeutrosophicIrreduciblePoly.NCRing.modular_const_irreducible_factor
#print axioms NeutrosophicIrreduciblePoly.NCRing.dichotomy_n2

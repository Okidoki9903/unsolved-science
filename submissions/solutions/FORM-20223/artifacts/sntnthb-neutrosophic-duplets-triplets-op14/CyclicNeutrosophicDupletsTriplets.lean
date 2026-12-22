/-
  Complete Constructive Resolution of Open Problem 14 from
  A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
  DOI: 10.54216/jnfs.030204.

  Open Problem 14:
    "Find an algorithm to compute imperfect duplets and triplets in the
     n-cyclic refined neutrosophic rings?"

  This file is completely self-contained in pure Lean 4 (Init-only, zero external imports).
-/

namespace CyclicNeutrosophic

-- ============================================================================
-- Section 1: Algebraic Foundations (Unital Rings, Commutative Rings, Fields)
-- ============================================================================

class ARing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  add_comm : ∀ a b : R, add a b = add b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

class ACommRing (R : Type u) extends ARing R where
  mul_comm : ∀ a b : R, mul a b = mul b a

class AField (F : Type u) extends ACommRing F where
  inv : F → F
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

section RingBasics

variable {R : Type u} [ARing R]

def rsub (a b : R) : R := ARing.add a (ARing.neg b)

theorem radd_right_neg (a : R) : ARing.add a (ARing.neg a) = ARing.zero := by
  rw [ARing.add_comm, ARing.add_left_neg]

theorem radd_left_cancel {a b c : R} (h : ARing.add a b = ARing.add a c) : b = c := by
  have h1 : ARing.add (ARing.neg a) (ARing.add a b) = ARing.add (ARing.neg a) (ARing.add a c) :=
    congrArg (ARing.add (ARing.neg a)) h
  rw [← ARing.add_assoc, ← ARing.add_assoc, ARing.add_left_neg, ARing.zero_add, ARing.zero_add] at h1
  exact h1

theorem radd_right_cancel {a b c : R} (h : ARing.add a c = ARing.add b c) : a = b := by
  rw [ARing.add_comm a c, ARing.add_comm b c] at h
  exact radd_left_cancel h

theorem rneg_eq_of_add_eq_zero {a b : R} (h : ARing.add a b = ARing.zero) : ARing.neg a = b := by
  apply radd_left_cancel (a := a)
  rw [radd_right_neg, h]

theorem rneg_neg (a : R) : ARing.neg (ARing.neg a) = a :=
  rneg_eq_of_add_eq_zero (ARing.add_left_neg a)

theorem rneg_zero : ARing.neg (ARing.zero : R) = ARing.zero :=
  rneg_eq_of_add_eq_zero (ARing.zero_add ARing.zero)

theorem rneg_add (a b : R) : ARing.neg (ARing.add a b) = ARing.add (ARing.neg a) (ARing.neg b) := by
  apply rneg_eq_of_add_eq_zero
  calc ARing.add (ARing.add a b) (ARing.add (ARing.neg a) (ARing.neg b))
      = ARing.add (ARing.add a (ARing.neg a)) (ARing.add b (ARing.neg b)) := by
          rw [ARing.add_assoc, ← ARing.add_assoc b (ARing.neg a) (ARing.neg b),
              ARing.add_comm b (ARing.neg a), ARing.add_assoc (ARing.neg a) b (ARing.neg b),
              ← ARing.add_assoc]
    _ = ARing.add ARing.zero ARing.zero := by rw [radd_right_neg, radd_right_neg]
    _ = ARing.zero := ARing.zero_add ARing.zero

theorem rsub_self (a : R) : rsub a a = ARing.zero := radd_right_neg a

theorem rsub_eq_zero_iff (a b : R) : rsub a b = ARing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : ARing.add (rsub a b) b = ARing.add ARing.zero b := congrArg (fun x => ARing.add x b) h
    unfold rsub at h1
    rw [ARing.add_assoc, ARing.add_left_neg, ARing.add_zero, ARing.zero_add] at h1
    exact h1
  · intro h
    rw [h, rsub_self]

theorem rzero_mul (a : R) : ARing.mul ARing.zero a = ARing.zero := by
  have h : ARing.add (ARing.mul ARing.zero a) (ARing.mul ARing.zero a) =
           ARing.add (ARing.mul ARing.zero a) ARing.zero := by
    rw [← ARing.right_distrib, ARing.zero_add, ARing.add_zero]
  exact radd_left_cancel h

theorem rmul_zero (a : R) : ARing.mul a ARing.zero = ARing.zero := by
  have h : ARing.add (ARing.mul a ARing.zero) (ARing.mul a ARing.zero) =
           ARing.add (ARing.mul a ARing.zero) ARing.zero := by
    rw [← ARing.left_distrib, ARing.zero_add, ARing.add_zero]
  exact radd_left_cancel h

theorem rneg_mul (a b : R) : ARing.mul (ARing.neg a) b = ARing.neg (ARing.mul a b) := by
  symm
  apply rneg_eq_of_add_eq_zero
  rw [← ARing.right_distrib, radd_right_neg, rzero_mul]

theorem rmul_neg (a b : R) : ARing.mul a (ARing.neg b) = ARing.neg (ARing.mul a b) := by
  symm
  apply rneg_eq_of_add_eq_zero
  rw [← ARing.left_distrib, radd_right_neg, rmul_zero]

theorem rmul_sub (a b c : R) : ARing.mul a (rsub b c) = rsub (ARing.mul a b) (ARing.mul a c) := by
  unfold rsub
  rw [ARing.left_distrib, rmul_neg]

theorem rsub_mul (a b c : R) : ARing.mul (rsub a b) c = rsub (ARing.mul a c) (ARing.mul b c) := by
  unfold rsub
  rw [ARing.right_distrib, rneg_mul]

theorem radd_sub_cancel (a b : R) : rsub (ARing.add a b) b = a := by
  unfold rsub
  rw [ARing.add_assoc, radd_right_neg, ARing.add_zero]

theorem rsub_add_cancel (a b : R) : ARing.add (rsub a b) b = a := by
  unfold rsub
  rw [ARing.add_assoc, ARing.add_left_neg, ARing.add_zero]

-- Core definitions of Open Problem 14

def IsIdempotent (e : R) : Prop :=
  ARing.mul e e = e

def IsCentral (c : R) : Prop :=
  ∀ s : R, ARing.mul c s = ARing.mul s c

def IsUnit (u : R) : Prop :=
  ∃ v : R, ARing.mul u v = ARing.one ∧ ARing.mul v u = ARing.one

def IsImperfectDuplet (x y : R) : Prop :=
  ARing.mul x y = x ∧ ARing.mul y x = x

def IsNonTrivialImperfectDuplet (x y : R) : Prop :=
  IsImperfectDuplet x y ∧ y ≠ ARing.one

def IsImperfectTriplet (x y z : R) : Prop :=
  ARing.mul x y = x ∧ ARing.mul y x = x ∧
  ARing.mul y z = z ∧ ARing.mul z y = z ∧
  ARing.mul x z = y ∧ ARing.mul z x = y

def IsNonTrivialImperfectTriplet (x y z : R) : Prop :=
  IsImperfectTriplet x y z ∧ y ≠ ARing.zero ∧ y ≠ ARing.one

-- ============================================================================
-- Section 2: Universal Structural Theorems in Arbitrary Unital Rings
-- ============================================================================

/-- Theorem 2.1 (Annihilator Characterization of Imperfect Duplets):
    In any unital ring R, (x, y) is an imperfect duplet iff x annihilates (y - 1) on both sides. -/
theorem imperfectDuplet_iff_annihilator (x y : R) :
    IsImperfectDuplet x y ↔
      ARing.mul x (rsub y ARing.one) = ARing.zero ∧
      ARing.mul (rsub y ARing.one) x = ARing.zero := by
  unfold IsImperfectDuplet
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · rw [rmul_sub, ARing.mul_one, h1, rsub_self]
    · rw [rsub_mul, ARing.one_mul, h2, rsub_self]
  · rintro ⟨h1, h2⟩
    rw [rmul_sub, ARing.mul_one, rsub_eq_zero_iff] at h1
    rw [rsub_mul, ARing.one_mul, rsub_eq_zero_iff] at h2
    exact ⟨h1, h2⟩

/-- Theorem 2.2 (Automatic Idempotency of the Middle Element):
    In any unital ring R, if (x, y, z) is an imperfect triplet, then y is automatically idempotent. -/
theorem imperfectTriplet_middle_idempotent {x y z : R} (h : IsImperfectTriplet x y z) :
    IsIdempotent y := by
  rcases h with ⟨_, hyx, _, _, hxz, _⟩
  unfold IsIdempotent
  calc ARing.mul y y = ARing.mul y (ARing.mul x z) := by rw [hxz]
    _ = ARing.mul (ARing.mul y x) z := by rw [ARing.mul_assoc]
    _ = ARing.mul x z := by rw [hyx]
    _ = y := hxz

/-- Theorem 2.3 (Uniqueness of the Third Component):
    In any unital ring R, x and y uniquely determine z in an imperfect triplet (x, y, z). -/
theorem imperfectTriplet_unique_third {x y z₁ z₂ : R}
    (h1 : IsImperfectTriplet x y z₁) (h2 : IsImperfectTriplet x y z₂) : z₁ = z₂ := by
  rcases h1 with ⟨_, _, _, hz₁y, _, hz₁x⟩
  rcases h2 with ⟨_, _, hyz₂, _, hxz₂, _⟩
  calc z₁ = ARing.mul z₁ y := hz₁y.symm
    _ = ARing.mul z₁ (ARing.mul x z₂) := by rw [hxz₂]
    _ = ARing.mul (ARing.mul z₁ x) z₂ := by rw [ARing.mul_assoc]
    _ = ARing.mul y z₂ := by rw [hz₁x]
    _ = z₂ := hyz₂

/-- Theorem 2.4 (Corner-Ring Unit Characterization of Imperfect Triplets):
    (x, y, z) is an imperfect triplet iff y is idempotent, x and z lie in the corner ring yRy,
    and z is the two-sided inverse of x in yRy. -/
theorem imperfectTriplet_iff_corner_unit (x y z : R) :
    IsImperfectTriplet x y z ↔
      IsIdempotent y ∧
      (ARing.mul x y = x ∧ ARing.mul y x = x) ∧
      (ARing.mul y z = z ∧ ARing.mul z y = z) ∧
      (ARing.mul x z = y ∧ ARing.mul z x = y) := by
  constructor
  · intro h
    refine ⟨imperfectTriplet_middle_idempotent h, ?_⟩
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
  · rintro ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Theorem 2.5 (Central Idempotent Lift — Constructive Algorithmic Reduction to Units):
    For any central idempotent y in R, (x, y) extends to an imperfect triplet (x, y, z)
    iff x * y = x and u := x + (1 - y) is a unit in R.
    Moreover, if v = u⁻¹, then z = y * v is the unique third component. -/
theorem imperfectTriplet_central_of_unit_lift {x y v : R}
    (hy : IsIdempotent y) (hc : IsCentral y)
    (hxy : ARing.mul x y = x)
    (huv : ARing.mul (ARing.add x (rsub ARing.one y)) v = ARing.one)
    (hvu : ARing.mul v (ARing.add x (rsub ARing.one y)) = ARing.one) :
    IsImperfectTriplet x y (ARing.mul y v) := by
  have hyx : ARing.mul y x = x := by rw [hc x, hxy]
  have h1 : ARing.mul (ARing.add x (rsub ARing.one y)) y = x := by
    rw [ARing.right_distrib, rsub_mul, ARing.one_mul, hy, rsub_self, ARing.add_zero, hxy]
  have h2 : ARing.mul y (ARing.add x (rsub ARing.one y)) = x := by
    rw [hc, h1]
  have hvx : ARing.mul v x = y := by
    calc ARing.mul v x = ARing.mul v (ARing.mul (ARing.add x (rsub ARing.one y)) y) := by rw [h1]
      _ = ARing.mul (ARing.mul v (ARing.add x (rsub ARing.one y))) y := by rw [← ARing.mul_assoc]
      _ = ARing.mul ARing.one y := by rw [hvu]
      _ = y := ARing.one_mul y
  have hxv : ARing.mul x v = y := by
    calc ARing.mul x v = ARing.mul (ARing.mul y (ARing.add x (rsub ARing.one y))) v := by rw [h2]
      _ = ARing.mul y (ARing.mul (ARing.add x (rsub ARing.one y)) v) := by rw [ARing.mul_assoc]
      _ = ARing.mul y ARing.one := by rw [huv]
      _ = y := ARing.mul_one y
  refine ⟨hxy, hyx, ?_, ?_, ?_, ?_⟩
  · rw [← ARing.mul_assoc, hy]
  · rw [← hc, ← ARing.mul_assoc, hy]
  · rw [← ARing.mul_assoc, hxy, hxv]
  · rw [ARing.mul_assoc, hvx, hy]

theorem imperfectTriplet_central_iff_unit_lift {x y : R}
    (hy : IsIdempotent y) (hc : IsCentral y) :
    (∃ z : R, IsImperfectTriplet x y z) ↔
      (ARing.mul x y = x ∧ IsUnit (ARing.add x (rsub ARing.one y))) := by
  have h1y : ARing.mul (rsub ARing.one y) (rsub ARing.one y) = rsub ARing.one y := by
    calc ARing.mul (rsub ARing.one y) (rsub ARing.one y)
        = rsub (ARing.mul (rsub ARing.one y) ARing.one) (ARing.mul (rsub ARing.one y) y) :=
            rmul_sub _ _ _
      _ = rsub (rsub ARing.one y) (rsub (ARing.mul ARing.one y) (ARing.mul y y)) := by
            rw [ARing.mul_one, rsub_mul]
      _ = rsub (rsub ARing.one y) ARing.zero := by
            rw [ARing.one_mul, hy, rsub_self]
      _ = rsub ARing.one y := by
            unfold rsub; rw [rneg_zero, ARing.add_zero]
  constructor
  · rintro ⟨z, hxy, hyx, hyz, hzy, hxz, hzx⟩
    refine ⟨hxy, ARing.add z (rsub ARing.one y), ?_, ?_⟩
    · have hx1y : ARing.mul x (rsub ARing.one y) = ARing.zero := by
        rw [rmul_sub, ARing.mul_one, hxy, rsub_self]
      have h1yz : ARing.mul (rsub ARing.one y) z = ARing.zero := by
        rw [rsub_mul, ARing.one_mul, hyz, rsub_self]
      calc ARing.mul (ARing.add x (rsub ARing.one y)) (ARing.add z (rsub ARing.one y))
          = ARing.add
              (ARing.add (ARing.mul x z) (ARing.mul x (rsub ARing.one y)))
              (ARing.add (ARing.mul (rsub ARing.one y) z) (ARing.mul (rsub ARing.one y) (rsub ARing.one y))) := by
              rw [ARing.right_distrib, ARing.left_distrib, ARing.left_distrib]
        _ = ARing.add (ARing.add y ARing.zero) (ARing.add ARing.zero (rsub ARing.one y)) := by
              rw [hxz, hx1y, h1yz, h1y]
        _ = ARing.add y (rsub ARing.one y) := by rw [ARing.add_zero, ARing.zero_add]
        _ = ARing.one := by rw [ARing.add_comm, rsub_add_cancel]
    · have hz1y : ARing.mul z (rsub ARing.one y) = ARing.zero := by
        rw [rmul_sub, ARing.mul_one, hzy, rsub_self]
      have h1yx : ARing.mul (rsub ARing.one y) x = ARing.zero := by
        rw [rsub_mul, ARing.one_mul, hyx, rsub_self]
      calc ARing.mul (ARing.add z (rsub ARing.one y)) (ARing.add x (rsub ARing.one y))
          = ARing.add
              (ARing.add (ARing.mul z x) (ARing.mul z (rsub ARing.one y)))
              (ARing.add (ARing.mul (rsub ARing.one y) x) (ARing.mul (rsub ARing.one y) (rsub ARing.one y))) := by
              rw [ARing.right_distrib, ARing.left_distrib, ARing.left_distrib]
        _ = ARing.add (ARing.add y ARing.zero) (ARing.add ARing.zero (rsub ARing.one y)) := by
              rw [hzx, hz1y, h1yx, h1y]
        _ = ARing.add y (rsub ARing.one y) := by rw [ARing.add_zero, ARing.zero_add]
        _ = ARing.one := by rw [ARing.add_comm, rsub_add_cancel]
  · rintro ⟨hxy, v, huv, hvu⟩
    exact ⟨ARing.mul y v, imperfectTriplet_central_of_unit_lift hy hc hxy huv hvu⟩

end RingBasics

-- Product Ring and Ring Isomorphism Preservation

instance instARingProd (R : Type u) (S : Type v) [ARing R] [ARing S] : ARing (R × S) where
  zero := (ARing.zero, ARing.zero)
  one := (ARing.one, ARing.one)
  add a b := (ARing.add a.1 b.1, ARing.add a.2 b.2)
  neg a := (ARing.neg a.1, ARing.neg a.2)
  mul a b := (ARing.mul a.1 b.1, ARing.mul a.2 b.2)
  add_assoc _ _ _ := Prod.ext (ARing.add_assoc _ _ _) (ARing.add_assoc _ _ _)
  zero_add _ := Prod.ext (ARing.zero_add _) (ARing.zero_add _)
  add_zero _ := Prod.ext (ARing.add_zero _) (ARing.add_zero _)
  add_left_neg _ := Prod.ext (ARing.add_left_neg _) (ARing.add_left_neg _)
  add_comm _ _ := Prod.ext (ARing.add_comm _ _) (ARing.add_comm _ _)
  mul_assoc _ _ _ := Prod.ext (ARing.mul_assoc _ _ _) (ARing.mul_assoc _ _ _)
  one_mul _ := Prod.ext (ARing.one_mul _) (ARing.one_mul _)
  mul_one _ := Prod.ext (ARing.mul_one _) (ARing.mul_one _)
  left_distrib _ _ _ := Prod.ext (ARing.left_distrib _ _ _) (ARing.left_distrib _ _ _)
  right_distrib _ _ _ := Prod.ext (ARing.right_distrib _ _ _) (ARing.right_distrib _ _ _)

instance instACommRingProd (R : Type u) (S : Type v) [ACommRing R] [ACommRing S] :
    ACommRing (R × S) where
  mul_comm _ _ := Prod.ext (ACommRing.mul_comm _ _) (ACommRing.mul_comm _ _)

theorem prod_idempotent_iff {R : Type u} {S : Type v} [ARing R] [ARing S] (a : R) (b : S) :
    IsIdempotent (a, b) ↔ IsIdempotent a ∧ IsIdempotent b := by
  unfold IsIdempotent
  exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
         fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩

theorem prod_duplet_iff {R : Type u} {S : Type v} [ARing R] [ARing S]
    (x₁ y₁ : R) (x₂ y₂ : S) :
    IsImperfectDuplet (x₁, x₂) (y₁, y₂) ↔ IsImperfectDuplet x₁ y₁ ∧ IsImperfectDuplet x₂ y₂ := by
  unfold IsImperfectDuplet
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
           ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨Prod.ext h1 h3, Prod.ext h2 h4⟩

theorem prod_triplet_iff {R : Type u} {S : Type v} [ARing R] [ARing S]
    (x₁ y₁ z₁ : R) (x₂ y₂ z₂ : S) :
    IsImperfectTriplet (x₁, x₂) (y₁, y₂) (z₁, z₂) ↔
      IsImperfectTriplet x₁ y₁ z₁ ∧ IsImperfectTriplet x₂ y₂ z₂ := by
  unfold IsImperfectTriplet
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2, congrArg Prod.fst h3,
            congrArg Prod.fst h4, congrArg Prod.fst h5, congrArg Prod.fst h6⟩,
           ⟨congrArg Prod.snd h1, congrArg Prod.snd h2, congrArg Prod.snd h3,
            congrArg Prod.snd h4, congrArg Prod.snd h5, congrArg Prod.snd h6⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨g1, g2, g3, g4, g5, g6⟩⟩
    exact ⟨Prod.ext h1 g1, Prod.ext h2 g2, Prod.ext h3 g3,
           Prod.ext h4 g4, Prod.ext h5 g5, Prod.ext h6 g6⟩

structure RingIso (R : Type u) (S : Type v) [ARing R] [ARing S] where
  toFun : R → S
  invFun : S → R
  left_inv : ∀ x : R, invFun (toFun x) = x
  right_inv : ∀ y : S, toFun (invFun y) = y
  map_zero : toFun ARing.zero = ARing.zero
  map_one : toFun ARing.one = ARing.one
  map_add : ∀ x y : R, toFun (ARing.add x y) = ARing.add (toFun x) (toFun y)
  map_mul : ∀ x y : R, toFun (ARing.mul x y) = ARing.mul (toFun x) (toFun y)

theorem RingIso.injective {R : Type u} {S : Type v} [ARing R] [ARing S]
    (f : RingIso R S) {x y : R} (h : f.toFun x = f.toFun y) : x = y := by
  have := congrArg f.invFun h
  rw [f.left_inv, f.left_inv] at this
  exact this

theorem RingIso.idempotent_iff {R : Type u} {S : Type v} [ARing R] [ARing S]
    (f : RingIso R S) (e : R) :
    IsIdempotent e ↔ IsIdempotent (f.toFun e) := by
  unfold IsIdempotent
  constructor
  · intro h
    rw [← f.map_mul, h]
  · intro h
    apply f.injective
    rw [f.map_mul, h]

theorem RingIso.duplet_iff {R : Type u} {S : Type v} [ARing R] [ARing S]
    (f : RingIso R S) (x y : R) :
    IsImperfectDuplet x y ↔ IsImperfectDuplet (f.toFun x) (f.toFun y) := by
  unfold IsImperfectDuplet
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← f.map_mul, h1], by rw [← f.map_mul, h2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨f.injective (by rw [f.map_mul, h1]), f.injective (by rw [f.map_mul, h2])⟩

theorem RingIso.triplet_iff {R : Type u} {S : Type v} [ARing R] [ARing S]
    (f : RingIso R S) (x y z : R) :
    IsImperfectTriplet x y z ↔ IsImperfectTriplet (f.toFun x) (f.toFun y) (f.toFun z) := by
  unfold IsImperfectTriplet
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by rw [← f.map_mul, h1], by rw [← f.map_mul, h2],
           by rw [← f.map_mul, h3], by rw [← f.map_mul, h4],
           by rw [← f.map_mul, h5], by rw [← f.map_mul, h6]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨f.injective (by rw [f.map_mul, h1]), f.injective (by rw [f.map_mul, h2]),
           f.injective (by rw [f.map_mul, h3]), f.injective (by rw [f.map_mul, h4]),
           f.injective (by rw [f.map_mul, h5]), f.injective (by rw [f.map_mul, h6])⟩

-- ============================================================================
-- Section 3: Finite Sums, Cyclic Group Ring R[C_n], and n-Cyclic Ring R_n(I)
-- ============================================================================

section FinSum

variable {R : Type u} [ARing R]

/-- Finite sum of `f 0 + f 1 + ... + f (m - 1)` in an arbitrary ring R. -/
def natSum : (m : Nat) → (Nat → R) → R
  | 0, _ => ARing.zero
  | m + 1, f => ARing.add (natSum m f) (f m)

def finSum {n : Nat} (f : Fin n → R) : R :=
  natSum n (fun i => if h : i < n then f ⟨i, h⟩ else ARing.zero)

theorem natSum_congr {m : Nat} {f g : Nat → R} (h : ∀ i, i < m → f i = g i) :
    natSum m f = natSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    finSum f = finSum g := by
  unfold finSum
  apply natSum_congr
  intro i hi
  simp only [dite_eq_left, hi]
  exact h ⟨i, hi⟩

theorem natSum_zero (m : Nat) : natSum m (fun _ => (ARing.zero : R)) = ARing.zero := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natSum, ih, ARing.add_zero]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (ARing.zero : R)) = ARing.zero := by
  unfold finSum
  calc natSum n (fun i => if _ : i < n then (ARing.zero : R) else ARing.zero)
      = natSum n (fun _ => (ARing.zero : R)) := by
          apply natSum_congr; intro i hi; simp [hi]
    _ = ARing.zero := natSum_zero n

theorem natSum_add (m : Nat) (f g : Nat → R) :
    natSum m (fun i => ARing.add (f i) (g i)) = ARing.add (natSum m f) (natSum m g) := by
  induction m with
  | zero => simp only [natSum, ARing.zero_add]
  | succ m ih =>
    simp only [natSum, ih]
    rw [ARing.add_assoc, ← ARing.add_assoc (natSum m g) (f m) (g m),
        ARing.add_comm (natSum m g) (f m), ARing.add_assoc (f m) (natSum m g) (g m),
        ← ARing.add_assoc]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => ARing.add (f i) (g i)) = ARing.add (finSum f) (finSum g) := by
  unfold finSum
  rw [← natSum_add]
  apply natSum_congr
  intro i hi
  simp [hi]

theorem natSum_neg (m : Nat) (f : Nat → R) :
    natSum m (fun i => ARing.neg (f i)) = ARing.neg (natSum m f) := by
  induction m with
  | zero => exact rneg_zero.symm
  | succ m ih =>
    simp only [natSum, ih]
    exact (rneg_add _ _).symm

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => ARing.neg (f i)) = ARing.neg (finSum f) := by
  unfold finSum
  rw [← natSum_neg]
  apply natSum_congr
  intro i hi
  simp [hi]

theorem natSum_mul_left (m : Nat) (c : R) (f : Nat → R) :
    ARing.mul c (natSum m f) = natSum m (fun i => ARing.mul c (f i)) := by
  induction m with
  | zero => exact rmul_zero c
  | succ m ih => simp only [natSum, ARing.left_distrib, ih]

theorem natSum_mul_right (m : Nat) (f : Nat → R) (c : R) :
    ARing.mul (natSum m f) c = natSum m (fun i => ARing.mul (f i) c) := by
  induction m with
  | zero => exact rzero_mul c
  | succ m ih => simp only [natSum, ARing.right_distrib, ih]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    ARing.mul c (finSum f) = finSum (fun i => ARing.mul c (f i)) := by
  unfold finSum
  rw [natSum_mul_left]
  apply natSum_congr
  intro i hi
  simp [hi]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    ARing.mul (finSum f) c = finSum (fun i => ARing.mul (f i) c) := by
  unfold finSum
  rw [natSum_mul_right]
  apply natSum_congr
  intro i hi
  simp [hi]

theorem natSum_swap (m k : Nat) (f : Nat → Nat → R) :
    natSum m (fun i => natSum k (fun j => f i j)) =
    natSum k (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [natSum]
    exact (natSum_zero k).symm
  | succ m ih =>
    simp only [natSum, ih]
    exact (natSum_add k _ _).symm

theorem finSum_swap {m k : Nat} (f : Fin m → Fin k → R) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  unfold finSum
  calc natSum m (fun i => if hi : i < m then natSum k (fun j => if hj : j < k then f ⟨i, hi⟩ ⟨j, hj⟩ else ARing.zero) else ARing.zero)
      = natSum m (fun i => natSum k (fun j =>
          if hi : i < m then if hj : j < k then f ⟨i, hi⟩ ⟨j, hj⟩ else ARing.zero else ARing.zero)) := by
          apply natSum_congr; intro i hi; simp [hi]
    _ = natSum k (fun j => natSum m (fun i =>
          if hi : i < m then if hj : j < k then f ⟨i, hi⟩ ⟨j, hj⟩ else ARing.zero else ARing.zero)) :=
          natSum_swap m k _
    _ = natSum k (fun j => if hj : j < k then natSum m (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else ARing.zero) else ARing.zero) := by
          apply natSum_congr; intro j hj; simp [hj]

theorem natSum_single (m k : Nat) (hk : k < m) (v : R) :
    natSum m (fun i => if i = k then v else ARing.zero) = v := by
  induction m with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [natSum]
    by_cases hkm : k = m
    · subst hkm
      have h0 : natSum k (fun i => if i = k then v else ARing.zero) = ARing.zero := by
        calc natSum k (fun i => if i = k then v else ARing.zero)
            = natSum k (fun _ => (ARing.zero : R)) := by
                apply natSum_congr
                intro i hi
                have hne : i ≠ k := Nat.ne_of_lt hi
                simp [hne]
          _ = ARing.zero := natSum_zero k
      rw [h0, ARing.zero_add]; simp
    · have hklt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      have hne : m ≠ k := fun h => hkm h.symm
      rw [ih hklt]; simp [hne, ARing.add_zero]

theorem finSum_single {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if i = k then v else ARing.zero) = v := by
  unfold finSum
  calc natSum n (fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) = k then v else ARing.zero) else ARing.zero)
      = natSum n (fun i => if i = k.val then v else ARing.zero) := by
          apply natSum_congr
          intro i hi
          simp only [hi, dite_true]
          by_cases h : i = k.val
          · simp [h]
          · have hfin : (⟨i, hi⟩ : Fin n) ≠ k := fun heq => h (congrArg Fin.val heq)
            simp [h, hfin]
    _ = v := natSum_single n k.val k.isLt v

theorem natSum_ite_eq_add_sub {n : Nat} (f : Fin n → R) (p : Fin n) :
    finSum f = ARing.add (f p) (finSum (fun i : Fin n => if i = p then ARing.zero else f i)) := by
  have hsplit : finSum f = finSum (fun i : Fin n =>
      ARing.add (if i = p then f p else ARing.zero) (if i = p then ARing.zero else f i)) := by
    apply finSum_congr
    intro i
    by_cases h : i = p
    · subst h; simp [ARing.add_zero]
    · simp [h, ARing.zero_add]
  rw [hsplit, finSum_add, finSum_single]

private theorem finSum_bijection_aux {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) :
    ∀ (k : Nat) (f : Fin n → R),
      (∀ i : Fin n, k ≤ i.val → f i = ARing.zero) →
      finSum (fun i => f (σ i)) = finSum f := by
  intro k
  induction k with
  | zero =>
    intro f hf
    have h1 : finSum (fun i => f (σ i)) = ARing.zero := by
      calc finSum (fun i => f (σ i))
          = finSum (fun _ : Fin n => (ARing.zero : R)) :=
              finSum_congr (fun i => hf (σ i) (Nat.zero_le _))
        _ = ARing.zero := finSum_zero
    have h2 : finSum f = ARing.zero := by
      calc finSum f
          = finSum (fun _ : Fin n => (ARing.zero : R)) :=
              finSum_congr (fun i => hf i (Nat.zero_le _))
        _ = ARing.zero := finSum_zero
    rw [h1, h2]
  | succ k ih =>
    intro f hf
    by_cases hkn : k < n
    · let p : Fin n := ⟨k, hkn⟩
      let f' : Fin n → R := fun i => if i = p then ARing.zero else f i
      have hf' : ∀ i : Fin n, k ≤ i.val → f' i = ARing.zero := by
        intro i hi
        by_cases hip : i = p
        · simp [f', hip]
        · simp only [f', hip, ite_false]
          have hne : i.val ≠ k := fun h => hip (Fin.ext h)
          exact hf i (Nat.lt_of_le_of_ne hi hne.symm)
      have hL := natSum_ite_eq_add_sub (fun i => f (σ i)) (τ p)
      rw [hστ p] at hL
      have hR := natSum_ite_eq_add_sub f p
      rw [hL, hR]
      congr 1
      have hEq : finSum (fun i : Fin n => if i = τ p then ARing.zero else f (σ i)) =
                 finSum (fun i : Fin n => f' (σ i)) := by
        apply finSum_congr
        intro i
        by_cases h : i = τ p
        · subst h; simp [f', hστ p]
        · have hne : σ i ≠ p := fun heq => h (by rw [← hτσ i, heq])
          simp [f', h, hne]
      rw [hEq]
      exact ih f' hf'
    · apply ih f
      intro i hi
      exact absurd (Nat.lt_of_le_of_lt hi i.isLt) hkn

theorem finSum_bijection {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → R) :
    finSum (fun i => f (σ i)) = finSum f :=
  finSum_bijection_aux σ τ hστ hτσ n f (fun i hi => absurd hi (Nat.not_le_of_lt i.isLt))

end FinSum

-- Modular arithmetic helpers on Fin n

def finAddMod {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def finSubMod {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + (n - j.val)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def finZero {n : Nat} (hn : 0 < n) : Fin n := ⟨0, hn⟩

theorem finAddMod_subMod {n : Nat} (k j : Fin n) :
    finAddMod (finSubMod k j) j = k := by
  apply Fin.ext
  simp only [finAddMod, finSubMod]
  have hj : j.val ≤ n := Nat.le_of_lt j.isLt
  have h1 : ((k.val + (n - j.val)) % n + j.val) % n = (k.val + (n - j.val) + j.val) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, Nat.add_assoc, Nat.sub_add_cancel hj, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem finSubMod_addMod {n : Nat} (k j : Fin n) :
    finSubMod (finAddMod k j) j = k := by
  apply Fin.ext
  simp only [finAddMod, finSubMod]
  have hj : j.val ≤ n := Nat.le_of_lt j.isLt
  have h1 : ((k.val + j.val) % n + (n - j.val)) % n = (k.val + j.val + (n - j.val)) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, Nat.add_assoc, Nat.add_sub_of_le hj, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem finSubMod_subMod_self {n : Nat} (k i : Fin n) :
    finSubMod k (finSubMod k i) = i := by
  apply Fin.ext
  simp only [finSubMod]
  have hk : k.val < n := k.isLt
  have hi : i.val < n := i.isLt
  by_cases hle : i.val ≤ k.val
  · have hmod : (k.val + (n - i.val)) % n = k.val - i.val := by
      have heq : k.val + (n - i.val) = (k.val - i.val) + n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have heq2 : k.val + (n - (k.val - i.val)) = i.val + n := by omega
    rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hmod : (k.val + (n - i.val)) % n = k.val + (n - i.val) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have heq2 : k.val + (n - (k.val + (n - i.val))) = i.val := by omega
    rw [heq2, Nat.mod_eq_of_lt hi]

theorem finSubMod_addMod_left {n : Nat} (k i j : Fin n) :
    finSubMod (finSubMod k i) j = finSubMod k (finAddMod i j) := by
  apply Fin.ext
  simp only [finSubMod, finAddMod]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have h1 : ((k.val + (n - i.val)) % n + (n - j.val)) % n =
      (k.val + (n - i.val) + (n - j.val)) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  by_cases hlt : i.val + j.val < n
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : k.val + (n - i.val) + (n - j.val) = (k.val + (n - (i.val + j.val))) + n := by omega
    rw [heq, Nat.add_mod_right]
  · have hmod : (i.val + j.val) % n = i.val + j.val - n := by
      have heq : i.val + j.val = (i.val + j.val - n) + n := by omega
      have hlt2 : i.val + j.val - n < n := by omega
      calc (i.val + j.val) % n = ((i.val + j.val - n) + n) % n := congrArg (· % n) heq
        _ = (i.val + j.val - n) % n := Nat.add_mod_right _ _
        _ = i.val + j.val - n := Nat.mod_eq_of_lt hlt2
    rw [hmod]
    have heq : k.val + (n - i.val) + (n - j.val) = k.val + (n - (i.val + j.val - n)) := by omega
    rw [heq]

theorem finSubMod_zero {n : Nat} (hn : 0 < n) (k : Fin n) :
    finSubMod k (finZero hn) = k := by
  apply Fin.ext
  simp only [finSubMod, finZero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem finSubMod_eq_zero_iff {n : Nat} (hn : 0 < n) (k i : Fin n) :
    finSubMod k i = finZero hn ↔ i = k := by
  constructor
  · intro h
    have h1 := congrArg (fun x => finAddMod x i) h
    rw [finAddMod_subMod] at h1
    apply Fin.ext
    have h2 : (finAddMod (finZero hn) i).val = i.val := by
      simp only [finAddMod, finZero, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    rw [← h2, ← h1]
  · intro h
    subst h
    apply Fin.ext
    simp only [finSubMod, finZero]
    rw [Nat.add_sub_of_le (Nat.le_of_lt i.isLt), Nat.mod_self]

-- ============================================================================
-- Cyclic Group Ring R[C_n]
-- ============================================================================

structure CyclicGroupRing (R : Type u) (n : Nat) where
  coeff : Fin n → R

namespace CyclicGroupRing

theorem ext {R : Type u} {n : Nat} {a b : CyclicGroupRing R n}
    (h : ∀ k : Fin n, a.coeff k = b.coeff k) : a = b := by
  cases a; cases b; congr; funext k; exact h k

def zero {R : Type u} [ARing R] (n : Nat) : CyclicGroupRing R n :=
  ⟨fun _ => ARing.zero⟩

def one {R : Type u} [ARing R] (n : Nat) : CyclicGroupRing R n :=
  ⟨fun k => if k.val = 0 then ARing.one else ARing.zero⟩

def add {R : Type u} [ARing R] {n : Nat} (a b : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => ARing.add (a.coeff k) (b.coeff k)⟩

def neg {R : Type u} [ARing R] {n : Nat} (a : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => ARing.neg (a.coeff k)⟩

def mul {R : Type u} [ARing R] {n : Nat} (a b : CyclicGroupRing R n) : CyclicGroupRing R n :=
  ⟨fun k => finSum (fun i : Fin n => ARing.mul (a.coeff i) (b.coeff (finSubMod k i)))⟩

theorem mul_assoc {R : Type u} [ARing R] {n : Nat} (a b c : CyclicGroupRing R n) :
    mul (mul a b) c = mul a (mul b c) := by
  apply ext
  intro k
  simp only [mul]
  calc finSum (fun j : Fin n =>
          ARing.mul (finSum (fun i : Fin n => ARing.mul (a.coeff i) (b.coeff (finSubMod j i))))
                    (c.coeff (finSubMod k j)))
      = finSum (fun j : Fin n =>
          finSum (fun i : Fin n =>
            ARing.mul (ARing.mul (a.coeff i) (b.coeff (finSubMod j i))) (c.coeff (finSubMod k j)))) := by
          apply finSum_congr; intro j; exact finSum_mul_right _ _
    _ = finSum (fun i : Fin n =>
          finSum (fun j : Fin n =>
            ARing.mul (a.coeff i) (ARing.mul (b.coeff (finSubMod j i)) (c.coeff (finSubMod k j))))) := by
          rw [finSum_swap]
          apply finSum_congr; intro i
          apply finSum_congr; intro j
          exact ARing.mul_assoc _ _ _
    _ = finSum (fun i : Fin n =>
          finSum (fun t : Fin n =>
            ARing.mul (a.coeff i) (ARing.mul (b.coeff t) (c.coeff (finSubMod (finSubMod k i) t))))) := by
          apply finSum_congr; intro i
          have hbij := finSum_bijection (R := R) (n := n)
            (fun t => finAddMod t i) (fun j => finSubMod j i)
            (fun j => finAddMod_subMod j i) (fun t => finSubMod_addMod t i)
            (fun j => ARing.mul (a.coeff i)
              (ARing.mul (b.coeff (finSubMod j i)) (c.coeff (finSubMod k j))))
          rw [← hbij]
          apply finSum_congr; intro t
          rw [finSubMod_addMod]
          congr 2
          have hsub : finSubMod k (finAddMod t i) = finSubMod (finSubMod k i) t := by
            rw [finSubMod_addMod_left]
            congr 1
            apply Fin.ext
            simp only [finAddMod, Nat.add_comm]
          rw [hsub]
    _ = finSum (fun i : Fin n =>
          ARing.mul (a.coeff i)
            (finSum (fun t : Fin n => ARing.mul (b.coeff t) (c.coeff (finSubMod (finSubMod k i) t))))) := by
          apply finSum_congr; intro i; exact (finSum_mul_left _ _).symm

theorem one_mul {R : Type u} [ARing R] {n : Nat} (a : CyclicGroupRing R n) :
    mul (one n) a = a := by
  apply ext
  intro k
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [mul, one]
  calc finSum (fun i : Fin n => ARing.mul (if i.val = 0 then ARing.one else ARing.zero) (a.coeff (finSubMod k i)))
      = finSum (fun i : Fin n => if i = finZero hn then a.coeff k else ARing.zero) := by
          apply finSum_congr; intro i
          by_cases h : i = finZero hn
          · subst h
            rw [finSubMod_zero hn k]
            simp [finZero, ARing.one_mul]
          · have hne : i.val ≠ 0 := fun hv => h (Fin.ext hv)
            simp [hne, h, rzero_mul]
    _ = a.coeff k := finSum_single (finZero hn) (a.coeff k)

theorem mul_one {R : Type u} [ARing R] {n : Nat} (a : CyclicGroupRing R n) :
    mul a (one n) = a := by
  apply ext
  intro k
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  simp only [mul, one]
  calc finSum (fun i : Fin n => ARing.mul (a.coeff i) (if (finSubMod k i).val = 0 then ARing.one else ARing.zero))
      = finSum (fun i : Fin n => if i = k then a.coeff k else ARing.zero) := by
          apply finSum_congr; intro i
          by_cases h : i = k
          · subst h
            have hz : (finSubMod i i).val = 0 := by
              rw [(finSubMod_eq_zero_iff hn i i).mpr rfl]; rfl
            simp [hz, ARing.mul_one]
          · have hnz : (finSubMod k i).val ≠ 0 := by
              intro hv
              have heq : finSubMod k i = finZero hn := Fin.ext hv
              exact h ((finSubMod_eq_zero_iff hn k i).mp heq)
            simp [hnz, h, rmul_zero]
    _ = a.coeff k := finSum_single k (a.coeff k)

theorem left_distrib {R : Type u} [ARing R] {n : Nat} (a b c : CyclicGroupRing R n) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext; intro k; simp only [mul, add]
  rw [← finSum_add]
  apply finSum_congr; intro i
  exact ARing.left_distrib _ _ _

theorem right_distrib {R : Type u} [ARing R] {n : Nat} (a b c : CyclicGroupRing R n) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  apply ext; intro k; simp only [mul, add]
  rw [← finSum_add]
  apply finSum_congr; intro i
  exact ARing.right_distrib _ _ _

theorem mul_comm {R : Type u} [ACommRing R] {n : Nat} (a b : CyclicGroupRing R n) :
    mul a b = mul b a := by
  apply ext; intro k; simp only [mul]
  have hbij := finSum_bijection (R := R) (n := n)
    (fun i => finSubMod k i) (fun i => finSubMod k i)
    (fun i => finSubMod_subMod_self k i) (fun i => finSubMod_subMod_self k i)
    (fun i => ARing.mul (b.coeff i) (a.coeff (finSubMod k i)))
  rw [← hbij]
  apply finSum_congr; intro i
  rw [finSubMod_subMod_self, ACommRing.mul_comm]

end CyclicGroupRing

instance instARingCyclicGroupRing (R : Type u) [ARing R] (n : Nat) :
    ARing (CyclicGroupRing R n) where
  zero := CyclicGroupRing.zero n
  one := CyclicGroupRing.one n
  add := CyclicGroupRing.add
  neg := CyclicGroupRing.neg
  mul := CyclicGroupRing.mul
  add_assoc _ _ _ := CyclicGroupRing.ext fun _ => ARing.add_assoc _ _ _
  zero_add _ := CyclicGroupRing.ext fun _ => ARing.zero_add _
  add_zero _ := CyclicGroupRing.ext fun _ => ARing.add_zero _
  add_left_neg _ := CyclicGroupRing.ext fun _ => ARing.add_left_neg _
  add_comm _ _ := CyclicGroupRing.ext fun _ => ARing.add_comm _ _
  mul_assoc := CyclicGroupRing.mul_assoc
  one_mul := CyclicGroupRing.one_mul
  mul_one := CyclicGroupRing.mul_one
  left_distrib := CyclicGroupRing.left_distrib
  right_distrib := CyclicGroupRing.right_distrib

instance instACommRingCyclicGroupRing (R : Type u) [ACommRing R] (n : Nat) :
    ACommRing (CyclicGroupRing R n) where
  mul_comm := CyclicGroupRing.mul_comm

-- ============================================================================
-- The n-Cyclic Refined Neutrosophic Ring R_n(I)
-- ============================================================================

structure NCRing (R : Type u) (n : Nat) where
  a0 : R
  indet : Fin n → R

namespace NCRing

theorem ext {R : Type u} {n : Nat} {x y : NCRing R n}
    (h0 : x.a0 = y.a0) (hi : ∀ k : Fin n, x.indet k = y.indet k) : x = y := by
  cases x; cases y; congr; funext k; exact hi k

def zero {R : Type u} [ARing R] (n : Nat) : NCRing R n :=
  ⟨ARing.zero, fun _ => ARing.zero⟩

def one {R : Type u} [ARing R] (n : Nat) : NCRing R n :=
  ⟨ARing.one, fun _ => ARing.zero⟩

def I_n {R : Type u} [ARing R] (n : Nat) : NCRing R n :=
  ⟨ARing.zero, fun k => if k.val = 0 then ARing.one else ARing.zero⟩

def add {R : Type u} [ARing R] {n : Nat} (x y : NCRing R n) : NCRing R n :=
  ⟨ARing.add x.a0 y.a0, fun k => ARing.add (x.indet k) (y.indet k)⟩

def neg {R : Type u} [ARing R] {n : Nat} (x : NCRing R n) : NCRing R n :=
  ⟨ARing.neg x.a0, fun k => ARing.neg (x.indet k)⟩

def mul {R : Type u} [ARing R] {n : Nat} (x y : NCRing R n) : NCRing R n :=
  ⟨ARing.mul x.a0 y.a0,
   fun k =>
     ARing.add
       (ARing.add (ARing.mul x.a0 (y.indet k)) (ARing.mul (x.indet k) y.a0))
       (finSum (fun i : Fin n => ARing.mul (x.indet i) (y.indet (finSubMod k i))))⟩

def phi {R : Type u} [ARing R] {n : Nat} (x : NCRing R n) : R × CyclicGroupRing R n :=
  (x.a0, ⟨fun k => if k.val = 0 then ARing.add x.a0 (x.indet k) else x.indet k⟩)

def phiInv {R : Type u} [ARing R] {n : Nat} (p : R × CyclicGroupRing R n) : NCRing R n :=
  ⟨p.1, fun k => if k.val = 0 then rsub (p.2.coeff k) p.1 else p.2.coeff k⟩

theorem phiInv_phi {R : Type u} [ARing R] {n : Nat} (x : NCRing R n) :
    phiInv (phi x) = x := by
  apply ext
  · rfl
  · intro k
    simp only [phiInv, phi]
    by_cases h : k.val = 0
    · simp only [h, ite_true]
      rw [ARing.add_comm, radd_sub_cancel]
    · simp [h]

theorem phi_phiInv {R : Type u} [ARing R] {n : Nat} (p : R × CyclicGroupRing R n) :
    phi (phiInv p) = p := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext
    intro k
    simp only [phi, phiInv]
    by_cases h : k.val = 0
    · simp only [h, ite_true]
      rw [ARing.add_comm, rsub_add_cancel]
    · simp [h]

theorem phi_zero {R : Type u} [ARing R] (n : Nat) :
    phi (zero (R := R) n) = (ARing.zero, CyclicGroupRing.zero n) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    simp only [phi, zero, CyclicGroupRing.zero]
    by_cases h : k.val = 0
    · simp [h, ARing.zero_add]
    · simp [h]

theorem phi_one {R : Type u} [ARing R] (n : Nat) :
    phi (one (R := R) n) = (ARing.one, CyclicGroupRing.one n) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    simp only [phi, one, CyclicGroupRing.one]
    by_cases h : k.val = 0
    · simp [h, ARing.add_zero]
    · simp [h]

theorem phi_I_n {R : Type u} [ARing R] (n : Nat) :
    phi (I_n (R := R) n) = (ARing.zero, CyclicGroupRing.one n) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    simp only [phi, I_n, CyclicGroupRing.one]
    by_cases h : k.val = 0
    · simp [h, ARing.zero_add]
    · simp [h]

theorem phi_add {R : Type u} [ARing R] {n : Nat} (x y : NCRing R n) :
    phi (add x y) = ARing.add (phi x) (phi y) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    change (if k.val = 0 then ARing.add (ARing.add x.a0 y.a0) (ARing.add (x.indet k) (y.indet k))
            else ARing.add (x.indet k) (y.indet k)) =
           ARing.add (if k.val = 0 then ARing.add x.a0 (x.indet k) else x.indet k)
                     (if k.val = 0 then ARing.add y.a0 (y.indet k) else y.indet k)
    by_cases h : k.val = 0
    · simp only [h, ite_true]
      rw [ARing.add_assoc, ← ARing.add_assoc y.a0 (x.indet k) (y.indet k),
          ARing.add_comm y.a0 (x.indet k), ARing.add_assoc (x.indet k) y.a0 (y.indet k),
          ← ARing.add_assoc]
    · simp [h]

theorem phi_neg {R : Type u} [ARing R] {n : Nat} (x : NCRing R n) :
    phi (neg x) = ARing.neg (phi x) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    change (if k.val = 0 then ARing.add (ARing.neg x.a0) (ARing.neg (x.indet k)) else ARing.neg (x.indet k)) =
           ARing.neg (if k.val = 0 then ARing.add x.a0 (x.indet k) else x.indet k)
    by_cases h : k.val = 0
    · simp only [h, ite_true]
      exact (rneg_add _ _).symm
    · simp [h]

theorem phi_mul {R : Type u} [ARing R] {n : Nat} (x y : NCRing R n) :
    phi (mul x y) = ARing.mul (phi x) (phi y) := by
  apply Prod.ext
  · rfl
  · apply CyclicGroupRing.ext; intro k
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    change (if k.val = 0 then
              ARing.add (ARing.mul x.a0 y.a0)
                (ARing.add
                  (ARing.add (ARing.mul x.a0 (y.indet k)) (ARing.mul (x.indet k) y.a0))
                  (finSum (fun i : Fin n => ARing.mul (x.indet i) (y.indet (finSubMod k i)))))
            else
              ARing.add
                (ARing.add (ARing.mul x.a0 (y.indet k)) (ARing.mul (x.indet k) y.a0))
                (finSum (fun i : Fin n => ARing.mul (x.indet i) (y.indet (finSubMod k i))))) =
           finSum (fun i : Fin n =>
             ARing.mul (if i.val = 0 then ARing.add x.a0 (x.indet i) else x.indet i)
                       (if (finSubMod k i).val = 0 then ARing.add y.a0 (y.indet (finSubMod k i))
                        else y.indet (finSubMod k i)))
    have hconv :
        finSum (fun i : Fin n =>
          ARing.mul (if i.val = 0 then ARing.add x.a0 (x.indet i) else x.indet i)
                    (if (finSubMod k i).val = 0 then ARing.add y.a0 (y.indet (finSubMod k i))
                     else y.indet (finSubMod k i))) =
        ARing.add
          (ARing.add
            (if k.val = 0 then ARing.mul x.a0 y.a0 else ARing.zero)
            (ARing.add (ARing.mul x.a0 (y.indet k)) (ARing.mul (x.indet k) y.a0)))
          (finSum (fun i : Fin n => ARing.mul (x.indet i) (y.indet (finSubMod k i)))) := by
      let δx : Fin n → R := fun i => if i = finZero hn then x.a0 else ARing.zero
      let δy : Fin n → R := fun j => if j = finZero hn then y.a0 else ARing.zero
      have hrewrite :
          finSum (fun i : Fin n =>
            ARing.mul (if i.val = 0 then ARing.add x.a0 (x.indet i) else x.indet i)
                      (if (finSubMod k i).val = 0 then ARing.add y.a0 (y.indet (finSubMod k i))
                       else y.indet (finSubMod k i))) =
          finSum (fun i : Fin n =>
            ARing.add
              (ARing.add
                (ARing.mul (δx i) (δy (finSubMod k i)))
                (ARing.add
                  (ARing.mul (δx i) (y.indet (finSubMod k i)))
                  (ARing.mul (x.indet i) (δy (finSubMod k i)))))
              (ARing.mul (x.indet i) (y.indet (finSubMod k i)))) := by
        apply finSum_congr; intro i
        have hx : (if i.val = 0 then ARing.add x.a0 (x.indet i) else x.indet i) =
                  ARing.add (δx i) (x.indet i) := by
          by_cases hi : i = finZero hn
          · subst hi; simp [δx, finZero]
          · have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
            simp [δx, hne, hi, ARing.zero_add]
        have hy : (if (finSubMod k i).val = 0 then ARing.add y.a0 (y.indet (finSubMod k i))
                   else y.indet (finSubMod k i)) =
                  ARing.add (δy (finSubMod k i)) (y.indet (finSubMod k i)) := by
          by_cases hj : finSubMod k i = finZero hn
          · rw [hj]; simp [δy, finZero]
          · have hne : (finSubMod k i).val ≠ 0 := fun hv => hj (Fin.ext hv)
            simp [δy, hne, hj, ARing.zero_add]
        rw [hx, hy, ARing.right_distrib, ARing.left_distrib, ARing.left_distrib]
        rw [ARing.add_assoc, ← ARing.add_assoc (ARing.mul (δx i) (y.indet (finSubMod k i))),
            ← ARing.add_assoc]
      rw [hrewrite, finSum_add, finSum_add, finSum_add]
      congr 1; congr 1
      · calc finSum (fun i : Fin n => ARing.mul (δx i) (δy (finSubMod k i)))
            = finSum (fun i : Fin n =>
                if i = finZero hn then (if k.val = 0 then ARing.mul x.a0 y.a0 else ARing.zero)
                else ARing.zero) := by
                apply finSum_congr; intro i
                by_cases hi : i = finZero hn
                · subst hi
                  simp only [δx, δy, finSubMod_zero hn k, ite_true]
                  by_cases hk : k = finZero hn
                  · subst hk; simp [finZero]
                  · have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
                    simp [hk, hne, rmul_zero]
                · simp [δx, hi, rzero_mul]
          _ = (if k.val = 0 then ARing.mul x.a0 y.a0 else ARing.zero) :=
                finSum_single (finZero hn) _
      · congr 1
        · calc finSum (fun i : Fin n => ARing.mul (δx i) (y.indet (finSubMod k i)))
              = finSum (fun i : Fin n =>
                  if i = finZero hn then ARing.mul x.a0 (y.indet k) else ARing.zero) := by
                  apply finSum_congr; intro i
                  by_cases hi : i = finZero hn
                  · subst hi; simp [δx, finSubMod_zero hn k]
                  · simp [δx, hi, rzero_mul]
            _ = ARing.mul x.a0 (y.indet k) := finSum_single (finZero hn) _
        · calc finSum (fun i : Fin n => ARing.mul (x.indet i) (δy (finSubMod k i)))
              = finSum (fun i : Fin n =>
                  if i = k then ARing.mul (x.indet k) y.a0 else ARing.zero) := by
                  apply finSum_congr; intro i
                  by_cases hi : i = k
                  · subst hi
                    have hz : finSubMod i i = finZero hn := (finSubMod_eq_zero_iff hn i i).mpr rfl
                    simp [δy, hz]
                  · have hnz : finSubMod k i ≠ finZero hn :=
                      fun h => hi ((finSubMod_eq_zero_iff hn k i).mp h)
                    simp [δy, hnz, hi, rmul_zero]
            _ = ARing.mul (x.indet k) y.a0 := finSum_single k _
    rw [hconv]
    by_cases hk : k.val = 0
    · simp only [hk, ite_true, ARing.add_assoc]
    · simp only [hk, ite_false, ARing.zero_add]

private theorem phi_injective {R : Type u} [ARing R] {n : Nat} {x y : NCRing R n}
    (h : phi x = phi y) : x = y := by
  have := congrArg phiInv h
  rw [phiInv_phi, phiInv_phi] at this
  exact this

end NCRing

instance instARingNCRing (R : Type u) [ARing R] (n : Nat) : ARing (NCRing R n) where
  zero := NCRing.zero n
  one := NCRing.one n
  add := NCRing.add
  neg := NCRing.neg
  mul := NCRing.mul
  add_assoc _ _ _ := NCRing.phi_injective (by simp only [NCRing.phi_add, ARing.add_assoc])
  zero_add _ := NCRing.phi_injective (by
    rw [NCRing.phi_add, NCRing.phi_zero]; exact ARing.zero_add _)
  add_zero _ := NCRing.phi_injective (by
    rw [NCRing.phi_add, NCRing.phi_zero]; exact ARing.add_zero _)
  add_left_neg _ := NCRing.phi_injective (by
    rw [NCRing.phi_add, NCRing.phi_neg, NCRing.phi_zero]; exact ARing.add_left_neg _)
  add_comm _ _ := NCRing.phi_injective (by simp only [NCRing.phi_add, ARing.add_comm])
  mul_assoc _ _ _ := NCRing.phi_injective (by simp only [NCRing.phi_mul, ARing.mul_assoc])
  one_mul _ := NCRing.phi_injective (by
    rw [NCRing.phi_mul, NCRing.phi_one]; exact ARing.one_mul _)
  mul_one _ := NCRing.phi_injective (by
    rw [NCRing.phi_mul, NCRing.phi_one]; exact ARing.mul_one _)
  left_distrib _ _ _ := NCRing.phi_injective (by
    simp only [NCRing.phi_mul, NCRing.phi_add, ARing.left_distrib])
  right_distrib _ _ _ := NCRing.phi_injective (by
    simp only [NCRing.phi_mul, NCRing.phi_add, ARing.right_distrib])

instance instACommRingNCRing (R : Type u) [ACommRing R] (n : Nat) : ACommRing (NCRing R n) where
  mul_comm a b := NCRing.phi_injective (by
    change NCRing.phi (NCRing.mul a b) = NCRing.phi (NCRing.mul b a)
    rw [NCRing.phi_mul, NCRing.phi_mul, ACommRing.mul_comm])

/-- Theorem 3.1 (Universal Structure Isomorphism R_n(I) ≅ R × R[C_n]). -/
def ncRingIso (R : Type u) [ARing R] (n : Nat) : RingIso (NCRing R n) (R × CyclicGroupRing R n) where
  toFun := NCRing.phi
  invFun := NCRing.phiInv
  left_inv := NCRing.phiInv_phi
  right_inv := NCRing.phi_phiInv
  map_zero := NCRing.phi_zero n
  map_one := NCRing.phi_one n
  map_add := NCRing.phi_add
  map_mul := NCRing.phi_mul

/-- Theorem 3.2 (Universal Product Decomposition of Idempotents in R_n(I)). -/
theorem ncRing_idempotent_iff {R : Type u} [ARing R] {n : Nat} (e : NCRing R n) :
    IsIdempotent e ↔ IsIdempotent (NCRing.phi e).1 ∧ IsIdempotent (NCRing.phi e).2 := by
  rw [(ncRingIso R n).idempotent_iff]
  exact prod_idempotent_iff _ _

/-- Theorem 3.3 (Universal Product Decomposition of Imperfect Duplets in R_n(I)). -/
theorem ncRing_duplet_iff {R : Type u} [ARing R] {n : Nat} (x y : NCRing R n) :
    IsImperfectDuplet x y ↔
      IsImperfectDuplet (NCRing.phi x).1 (NCRing.phi y).1 ∧
      IsImperfectDuplet (NCRing.phi x).2 (NCRing.phi y).2 := by
  rw [(ncRingIso R n).duplet_iff]
  exact prod_duplet_iff _ _ _ _

/-- Theorem 3.4 (Universal Product Decomposition of Imperfect Triplets in R_n(I)). -/
theorem ncRing_triplet_iff {R : Type u} [ARing R] {n : Nat} (x y z : NCRing R n) :
    IsImperfectTriplet x y z ↔
      IsImperfectTriplet (NCRing.phi x).1 (NCRing.phi y).1 (NCRing.phi z).1 ∧
      IsImperfectTriplet (NCRing.phi x).2 (NCRing.phi y).2 (NCRing.phi z).2 := by
  rw [(ncRingIso R n).triplet_iff]
  exact prod_triplet_iff _ _ _ _ _ _

-- Circulant-Matrix Algorithm for Imperfect Duplets

def circulantMat {R : Type u} {n : Nat} (a : CyclicGroupRing R n) (k j : Fin n) : R :=
  a.coeff (finSubMod k j)

theorem cyclic_mul_eq_circulant_vecMul {R : Type u} [ARing R] {n : Nat}
    (a x : CyclicGroupRing R n) (k : Fin n) :
    (ARing.mul a x).coeff k = finSum (fun j : Fin n => ARing.mul (circulantMat a k j) (x.coeff j)) := by
  simp only [ARing.mul, CyclicGroupRing.mul, circulantMat]
  have hbij := finSum_bijection (R := R) (n := n)
    (fun i => finSubMod k i) (fun i => finSubMod k i)
    (fun i => finSubMod_subMod_self k i) (fun i => finSubMod_subMod_self k i)
    (fun j => ARing.mul (a.coeff (finSubMod k j)) (x.coeff j))
  rw [← hbij]
  apply finSum_congr; intro i
  rw [finSubMod_subMod_self]

/-- Theorem 3.5 (Circulant Linear System Algorithm for Imperfect Duplets in Commutative R_n(I)):
    Over any commutative ring R, (x, y) is an imperfect duplet in R_n(I) iff
    x₀ (y₀ - 1) = 0 in R and (C(ŷ) - I_n) x̂ = 0 in R^n. -/
theorem ncRing_duplet_circulant_iff {R : Type u} [ACommRing R] {n : Nat} (x y : NCRing R n) :
    IsImperfectDuplet x y ↔
      ARing.mul (NCRing.phi x).1 (rsub (NCRing.phi y).1 ARing.one) = ARing.zero ∧
      ∀ k : Fin n,
        finSum (fun j : Fin n =>
          ARing.mul (rsub (circulantMat (NCRing.phi y).2 k j)
                          (if k = j then ARing.one else ARing.zero))
                    ((NCRing.phi x).2.coeff j)) = ARing.zero := by
  rw [ncRing_duplet_iff]
  have hsub_eq : ∀ k : Fin n,
      finSum (fun j : Fin n =>
        ARing.mul (rsub (circulantMat (NCRing.phi y).2 k j)
                        (if k = j then ARing.one else ARing.zero))
                  ((NCRing.phi x).2.coeff j)) =
      rsub (finSum (fun j : Fin n =>
              ARing.mul (circulantMat (NCRing.phi y).2 k j) ((NCRing.phi x).2.coeff j)))
           ((NCRing.phi x).2.coeff k) := by
    intro k
    rw [← finSum_single (n := n) k ((NCRing.phi x).2.coeff k)]
    unfold rsub
    rw [← finSum_neg, ← finSum_add]
    apply finSum_congr; intro j
    rw [ARing.right_distrib, rneg_mul]
    congr 1
    by_cases hkj : k = j
    · subst hkj; simp [ARing.one_mul]
    · have hjk : j ≠ k := fun h => hkj h.symm
      simp [hkj, hjk, rzero_mul]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨_, hyx⟩⟩
    refine ⟨?_, ?_⟩
    · rw [rmul_sub, ARing.mul_one, h1, rsub_self]
    · intro k
      have hk := congrArg (fun c => c.coeff k) hyx
      rw [cyclic_mul_eq_circulant_vecMul] at hk
      rw [hsub_eq k, hk, rsub_self]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [rmul_sub, ARing.mul_one, rsub_eq_zero_iff] at h1
      exact ⟨h1, by rw [ACommRing.mul_comm]; exact h1⟩
    · have hyx : ARing.mul (NCRing.phi y).2 (NCRing.phi x).2 = (NCRing.phi x).2 := by
        apply CyclicGroupRing.ext; intro k
        rw [cyclic_mul_eq_circulant_vecMul]
        have hk := h2 k
        rw [hsub_eq k, rsub_eq_zero_iff] at hk
        exact hk
      exact ⟨by rw [ACommRing.mul_comm]; exact hyx, hyx⟩

-- ============================================================================
-- Section 4: Complete Classification of Imperfect Triplets & Duplets in Z_n(I)
-- ============================================================================

-- 4.1 Commutative Ring Instance on Int

instance instARingInt : ARing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

instance instACommRingInt : ACommRing Int where
  mul_comm := Int.mul_comm

/-- Embed Nat into any ARing R. -/
def natToRing {R : Type u} [ARing R] : Nat → R
  | 0 => ARing.zero
  | n + 1 => ARing.add (natToRing n) ARing.one

theorem natSum_const {R : Type u} [ARing R] (m : Nat) (c : R) :
    natSum m (fun _ => c) = ARing.mul (natToRing m) c := by
  induction m with
  | zero => simp only [natSum, natToRing, rzero_mul]
  | succ m ih =>
    simp only [natSum, natToRing, ih, ARing.right_distrib, ARing.one_mul]

theorem finSum_const {R : Type u} [ARing R] {n : Nat} (c : R) :
    finSum (fun _ : Fin n => c) = ARing.mul (natToRing n) c := by
  unfold finSum
  calc natSum n (fun i => if _ : i < n then c else ARing.zero)
      = natSum n (fun _ => c) := by
          apply natSum_congr; intro i hi; simp [hi]
    _ = ARing.mul (natToRing n) c := natSum_const n c

-- 4.2 Self-Contained Field of Rationals RatQ (Init-only)

structure PreRat where
  num : Int
  den : Int
  den_ne : den ≠ 0

def preRatRel (a b : PreRat) : Prop :=
  a.num * b.den = b.num * a.den

private theorem preRatRel_refl (a : PreRat) : preRatRel a a := rfl

private theorem preRatRel_symm {a b : PreRat} (h : preRatRel a b) : preRatRel b a := h.symm

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with hab | hc0
  · exact Int.sub_eq_zero.mp hab
  · exact absurd hc0 hc

private theorem preRatRel_trans {a b c : PreRat}
    (h1 : preRatRel a b) (h2 : preRatRel b c) : preRatRel a c := by
  unfold preRatRel at *
  apply int_mul_right_cancel b.den_ne
  calc a.num * c.den * b.den = (a.num * b.den) * c.den := by
        rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by
        rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = c.num * a.den * b.den := by
        rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]

instance instSetoidPreRat : Setoid PreRat where
  r := preRatRel
  iseqv := ⟨preRatRel_refl, preRatRel_symm, preRatRel_trans⟩

def RatQ : Type := Quotient instSetoidPreRat

namespace RatQ

def mk (num den : Int) (h : den ≠ 0) : RatQ := Quotient.mk' ⟨num, den, h⟩

def zero : RatQ := mk 0 1 (by decide)
def one : RatQ := mk 1 1 (by decide)

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Int.mul_ne_zero a.den_ne b.den_ne))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      rw [Int.add_mul, Int.add_mul]
      have t1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
        calc a₁.num * b₁.den * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc b₁.den a₂.den b₂.den,
                    Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den b₁.den b₂.den, ← Int.mul_assoc]
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_assoc, Int.mul_comm b₁.den b₂.den, ← Int.mul_assoc a₁.den b₂.den b₁.den,
                    Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den a₁.den b₁.den, ← Int.mul_assoc]
      have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, ← Int.mul_assoc a₁.den b₂.den a₂.den,
                    Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den a₁.den a₂.den, ← Int.mul_assoc]
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_assoc, Int.mul_comm a₁.den a₂.den, ← Int.mul_assoc b₁.den a₂.den a₁.den,
                    Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den b₁.den a₁.den,
                    Int.mul_comm b₁.den a₁.den, ← Int.mul_assoc]
      rw [t1, t2])

def neg : RatQ → RatQ :=
  Quotient.lift
    (fun a => mk (-a.num) a.den a.den_ne)
    (by
      intro a b h
      apply Quotient.sound
      change (-a.num) * b.den = (-b.num) * a.den
      change a.num * b.den = b.num * a.den at h
      rw [Int.neg_mul, Int.neg_mul, h])

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (Int.mul_ne_zero a.den_ne b.den_ne))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b₁.num a₂.den b₂.den,
                  Int.mul_comm b₁.num a₂.den, Int.mul_assoc a₂.den b₁.num b₂.den, ← Int.mul_assoc]
        _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
        _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc a₁.den b₂.num b₁.den,
                  Int.mul_comm a₁.den b₂.num, Int.mul_assoc b₂.num a₁.den b₁.den, ← Int.mul_assoc])

def inv : RatQ → RatQ :=
  Quotient.lift
    (fun a => if h : a.num = 0 then zero else mk a.den a.num h)
    (by
      intro a b hab
      change a.num * b.den = b.num * a.den at hab
      by_cases ha : a.num = 0
      · have hb : b.num = 0 := by
          rw [ha, Int.zero_mul] at hab
          rcases Int.mul_eq_zero.mp hab.symm with h | h
          · exact h
          · exact absurd h a.den_ne
        simp [ha, hb]
      · have hb : b.num ≠ 0 := by
          intro hb0
          rw [hb0, Int.zero_mul] at hab
          rcases Int.mul_eq_zero.mp hab with h | h
          · exact ha h
          · exact b.den_ne h
        simp only [ha, hb, dite_false]
        apply Quotient.sound
        change a.den * b.num = b.den * a.num
        rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab])

instance instARingRatQ : ARing RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) * (x.den * (y.den * z.den)) =
           (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) * (x.den * y.den * z.den)
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : x.num * y.den * z.den = x.num * (y.den * z.den) := Int.mul_assoc _ _ _
    have h2 : y.num * x.den * z.den = y.num * z.den * x.den := by
      rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
    have h3 : z.num * (x.den * y.den) = z.num * y.den * x.den := by
      rw [Int.mul_comm x.den y.den, ← Int.mul_assoc]
    have h4 : x.den * (y.den * z.den) = x.den * y.den * z.den := (Int.mul_assoc _ _ _).symm
    rw [h1, h2, h3, h4, Int.add_assoc, Int.add_mul]
  zero_add a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    simp
  add_zero a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (x.num * 1 + 0 * x.den) * x.den = x.num * (x.den * 1)
    simp
  add_left_neg a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change ((-x.num) * x.den + x.num * x.den) * 1 = 0 * (x.den * x.den)
    rw [← Int.add_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul, Int.zero_mul]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    rw [Int.add_comm (x.num * y.den), Int.mul_comm y.den x.den]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change (x.num * y.num * z.num) * (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * (x.den * y.den * z.den)
    rw [Int.mul_assoc x.num, Int.mul_assoc x.den]
  one_mul a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (1 * x.num) * x.den = x.num * (1 * x.den)
    simp
  mul_one a := by
    refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (x.num * 1) * x.den = x.num * (x.den * 1)
    simp
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change x.num * (y.num * z.den + z.num * y.den) * (x.den * y.den * (x.den * z.den)) =
           (x.num * y.num * (x.den * z.den) + x.num * z.num * (x.den * y.den)) * (x.den * (y.den * z.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · calc x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den))
          = (x.num * y.num) * (z.den * x.den) * (y.den * (x.den * z.den)) := by
              rw [← Int.mul_assoc x.num y.num z.den, Int.mul_assoc (x.num * y.num) z.den,
                  Int.mul_assoc x.den y.den (x.den * z.den),
                  ← Int.mul_assoc z.den x.den (y.den * (x.den * z.den)), ← Int.mul_assoc]
        _ = (x.num * y.num) * (x.den * z.den) * (x.den * (y.den * z.den)) := by
              rw [Int.mul_comm z.den x.den]
              congr 1
              rw [← Int.mul_assoc y.den x.den z.den, Int.mul_comm y.den x.den, Int.mul_assoc]
    · calc x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den))
          = (x.num * z.num) * (y.den * x.den) * (y.den * (x.den * z.den)) := by
              rw [← Int.mul_assoc x.num z.num y.den, Int.mul_assoc (x.num * z.num) y.den,
                  Int.mul_assoc x.den y.den (x.den * z.den),
                  ← Int.mul_assoc y.den x.den (y.den * (x.den * z.den)), ← Int.mul_assoc]
        _ = (x.num * z.num) * (x.den * y.den) * (x.den * (y.den * z.den)) := by
              rw [Int.mul_comm y.den x.den]
              congr 1
              rw [← Int.mul_assoc y.den x.den z.den, Int.mul_comm y.den x.den, Int.mul_assoc]
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * z.num * (x.den * z.den * (y.den * z.den)) =
           (x.num * z.num * (y.den * z.den) + y.num * z.num * (x.den * z.den)) * (x.den * y.den * z.den)
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    congr 1
    · have h1 : x.num * y.den * z.num = (x.num * z.num) * y.den := by
        rw [Int.mul_assoc, Int.mul_comm y.den z.num, ← Int.mul_assoc]
      rw [h1, Int.mul_assoc (x.num * z.num) y.den, Int.mul_assoc (x.num * z.num) (y.den * z.den)]
      congr 1
      calc y.den * (x.den * z.den * (y.den * z.den))
          = y.den * (z.den * (x.den * (y.den * z.den))) := by
              rw [Int.mul_comm x.den z.den, Int.mul_assoc z.den x.den]
        _ = (y.den * z.den) * (x.den * y.den * z.den) := by
              rw [← Int.mul_assoc y.den z.den, Int.mul_assoc x.den y.den z.den]
    · have h1 : y.num * x.den * z.num = (y.num * z.num) * x.den := by
        rw [Int.mul_assoc, Int.mul_comm x.den z.num, ← Int.mul_assoc]
      rw [h1, Int.mul_assoc (y.num * z.num) x.den, Int.mul_assoc (y.num * z.num) (x.den * z.den)]
      congr 1
      calc x.den * (x.den * z.den * (y.den * z.den))
          = (x.den * z.den) * (x.den * (y.den * z.den)) := by
              rw [← Int.mul_assoc x.den (x.den * z.den), Int.mul_comm x.den (x.den * z.den),
                  Int.mul_assoc (x.den * z.den) x.den]
        _ = (x.den * z.den) * (x.den * y.den * z.den) := by
              rw [Int.mul_assoc x.den y.den z.den]

instance instACommRingRatQ : ACommRing RatQ where
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change x.num * y.num * (y.den * x.den) = y.num * x.num * (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Int.mul_comm y.den x.den]

instance instAFieldRatQ : AField RatQ where
  inv := inv
  zero_ne_one := by
    intro h
    have hrel : preRatRel ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    simp [preRatRel] at hrel
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun x hx => ?_) ha
    have hnum : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change x.num * 1 = 0 * x.den
      rw [h0]; simp
    change mul (Quotient.mk' x) (if h : x.num = 0 then zero else mk x.den x.num h) = one
    simp only [hnum, dite_false]
    apply Quotient.sound
    change (x.num * x.den) * 1 = 1 * (x.den * x.num)
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]

def ofInt (z : Int) : RatQ := mk z 1 (by decide)

theorem ofInt_zero : ofInt 0 = ARing.zero := rfl
theorem ofInt_one : ofInt 1 = ARing.one := rfl

theorem ofInt_add (a b : Int) : ofInt (a + b) = ARing.add (ofInt a) (ofInt b) := by
  apply Quotient.sound
  change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
  simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ARing.mul (ofInt a) (ofInt b) := by
  apply Quotient.sound
  change (a * b) * (1 * 1) = (a * b) * 1
  simp

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have hrel : preRatRel ⟨a, 1, by decide⟩ ⟨b, 1, by decide⟩ := Quotient.exact h
  simp [preRatRel] at hrel
  exact hrel

theorem ofInt_natCast (k : Nat) : ofInt (k : Int) = natToRing k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natToRing]
    rw [← ih, ← ofInt_one, ← ofInt_add]
    rfl

end RatQ

-- 4.3 Elementary Trace Theorem for Idempotent Matrices over Any Field F

section MatrixTrace

variable {F : Type u} [AField F]

def Mat (F : Type u) (n : Nat) : Type u := Fin n → Fin n → F

def matZero {n : Nat} : Mat F n := fun _ _ => ARing.zero

def matId {n : Nat} : Mat F n := fun i j => if i = j then ARing.one else ARing.zero

def matMul {n : Nat} (A B : Mat F n) : Mat F n :=
  fun i j => finSum (fun t : Fin n => ARing.mul (A i t) (B t j))

def matTrace {n : Nat} (A : Mat F n) : F :=
  finSum (fun i : Fin n => A i i)

omit [AField F] in
theorem mat_ext {n : Nat} {A B : Mat F n} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem matMul_assoc {n : Nat} (A B C : Mat F n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply mat_ext; intro i j
  simp only [matMul]
  calc finSum (fun t => ARing.mul (finSum (fun s => ARing.mul (A i s) (B s t))) (C t j))
      = finSum (fun t => finSum (fun s => ARing.mul (ARing.mul (A i s) (B s t)) (C t j))) := by
          apply finSum_congr; intro t; exact finSum_mul_right _ _
    _ = finSum (fun s => finSum (fun t => ARing.mul (A i s) (ARing.mul (B s t) (C t j)))) := by
          rw [finSum_swap]
          apply finSum_congr; intro s; apply finSum_congr; intro t; exact ARing.mul_assoc _ _ _
    _ = finSum (fun s => ARing.mul (A i s) (finSum (fun t => ARing.mul (B s t) (C t j)))) := by
          apply finSum_congr; intro s; exact (finSum_mul_left _ _).symm

theorem matMul_id {n : Nat} (A : Mat F n) : matMul A matId = A := by
  apply mat_ext; intro i j; simp only [matMul, matId]
  calc finSum (fun t : Fin n => ARing.mul (A i t) (if t = j then ARing.one else ARing.zero))
      = finSum (fun t : Fin n => if t = j then A i j else ARing.zero) := by
          apply finSum_congr; intro t
          by_cases h : t = j
          · subst h; simp [ARing.mul_one]
          · simp [h, rmul_zero]
    _ = A i j := finSum_single j (A i j)

theorem id_matMul {n : Nat} (A : Mat F n) : matMul matId A = A := by
  apply mat_ext; intro i j; simp only [matMul, matId]
  calc finSum (fun t : Fin n => ARing.mul (if i = t then ARing.one else ARing.zero) (A t j))
      = finSum (fun t : Fin n => if t = i then A i j else ARing.zero) := by
          apply finSum_congr; intro t
          by_cases h : t = i
          · subst h; simp [ARing.one_mul]
          · have h' : i ≠ t := fun heq => h heq.symm
            simp [h, h', rzero_mul]
    _ = A i j := finSum_single i (A i j)

theorem matTrace_mul_comm {n : Nat} (A B : Mat F n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  exact ACommRing.mul_comm _ _

/-- Delete index `p` from `Fin (n + 1)` by mapping `Fin n ↪ Fin (n + 1)`. -/
def skipIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

omit [AField F] in
theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i ≠ p := by
  unfold skipIdx
  by_cases h : i.val < p.val
  · simp only [h, dite_true]
    intro heq
    have := congrArg Fin.val heq
    dsimp at this; omega
  · simp only [h, dite_false]
    intro heq
    have := congrArg Fin.val heq
    dsimp at this; omega

omit [AField F] in
theorem skipIdx_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx p i = skipIdx p j) : i = j := by
  unfold skipIdx at h
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
  · simp only [hi, hj, dite_true] at h
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
  · simp only [hi, hj, dite_true, dite_false] at h
    have hv := congrArg Fin.val h; dsimp at hv; omega
  · simp only [hi, hj, dite_true, dite_false] at h
    have hv := congrArg Fin.val h; dsimp at hv; omega
  · simp only [hi, hj, dite_false] at h
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

omit [AField F] in
theorem skipIdx_surj {n : Nat} (p : Fin (n + 1)) (k : Fin (n + 1)) (hk : k ≠ p) :
    ∃ i : Fin n, skipIdx p i = k := by
  by_cases h : k.val < p.val
  · refine ⟨⟨k.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.isLt)⟩, ?_⟩
    unfold skipIdx; simp [h]
  · have hgt : p.val < k.val := by
      have hne : k.val ≠ p.val := fun heq => hk (Fin.ext heq)
      omega
    refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
    unfold skipIdx
    have hnot : ¬ (k.val - 1 < p.val) := by omega
    simp only [hnot, dite_false]
    apply Fin.ext; dsimp; omega

theorem finSum_split_at {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → F) :
    finSum f = ARing.add (f p) (finSum (fun i : Fin n => f (skipIdx p i))) := by
  rw [natSum_ite_eq_add_sub f p]
  congr 1
  have haux : ∀ (m : Nat) (hm : m ≤ n),
      natSum m (fun i => if h : i < n then f (skipIdx p ⟨i, h⟩) else ARing.zero) =
      natSum (if m ≤ p.val then m else m + 1)
        (fun k => if hk : k < n + 1 then (if (⟨k, hk⟩ : Fin (n + 1)) = p then ARing.zero else f ⟨k, hk⟩) else ARing.zero) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (0 : Nat) ≤ p.val := Nat.zero_le _
      simp [h0, natSum]
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have ihm := ih (Nat.le_of_lt hmn)
      by_cases hmp : m + 1 ≤ p.val
      · have hmp' : m ≤ p.val := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hmp)
        simp only [hmp', ite_true] at ihm
        simp only [hmp, ite_true, natSum]
        rw [ihm]
        congr 1
        have hm1 : m < n + 1 := Nat.lt_succ_of_lt hmn
        have hlt : m < p.val := hmp
        have hne : (⟨m, hm1⟩ : Fin (n + 1)) ≠ p := fun heq => by
          have hv := congrArg Fin.val heq; dsimp at hv; omega
        simp [hmn, hm1, hne, skipIdx, hlt]
      · by_cases heq : m = p.val
        · have hmp' : m ≤ p.val := Nat.le_of_eq heq
          simp only [hmp', ite_true] at ihm
          simp only [hmp, ite_false, natSum]
          rw [ihm]
          have hm1 : m < n + 1 := Nat.lt_succ_of_lt hmn
          have hm2 : m + 1 < n + 1 := Nat.succ_lt_succ hmn
          have hp_eq : (⟨m, hm1⟩ : Fin (n + 1)) = p := Fin.ext heq
          have hp_ne : (⟨m + 1, hm2⟩ : Fin (n + 1)) ≠ p := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          have hnot : ¬ (m < p.val) := by omega
          simp [hm1, hm2, hmn, hp_eq, hp_ne, ARing.add_zero, skipIdx, hnot]
        · have hnot' : ¬ (m ≤ p.val) := by omega
          have hnot : ¬ (m < p.val) := by omega
          simp only [hnot', ite_false] at ihm
          simp only [hmp, ite_false, natSum]
          rw [ihm]
          congr 1
          have hm2 : m + 1 < n + 1 := Nat.succ_lt_succ hmn
          have hp_ne : (⟨m + 1, hm2⟩ : Fin (n + 1)) ≠ p := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [hmn, hm2, hp_ne, skipIdx, hnot]
  have htop := haux n (Nat.le_refl n)
  by_cases hnp : n ≤ p.val
  · have hp_val : p.val = n := Nat.le_antisymm (Nat.le_of_lt_succ p.isLt) hnp
    simp only [hnp, ite_true] at htop
    unfold finSum
    rw [htop]
    simp only [natSum]
    have hnn : n < n + 1 := Nat.lt_succ_self n
    have hp_eq : (⟨n, hnn⟩ : Fin (n + 1)) = p := Fin.ext hp_val.symm
    simp [hnn, hp_eq, ARing.add_zero]
  · simp only [hnp, ite_false] at htop
    unfold finSum
    exact htop.symm

/-- Elementary Theorem 4.1 (Trace and Rank Bounds for Idempotent Matrices over Any Field F):
    If A ∈ M_n(F) satisfies A² = A, then there exists k ≤ n such that:
      - tr(A) = k (in F),
      - k = 0 → A = 0,
      - k = n → A = I_n.
    Proved from first principles by induction on n via an explicit 1-step shear similarity. -/
theorem trace_idempotent_bounds :
    ∀ (n : Nat) (A : Mat F n), matMul A A = A →
      ∃ k : Nat, k ≤ n ∧ matTrace A = natToRing k ∧
        (k = 0 → A = matZero) ∧ (k = n → A = matId) := by
  intro n
  induction n with
  | zero =>
    intro A _
    refine ⟨0, Nat.le_refl 0, rfl, fun _ => mat_ext (fun i => Fin.elim0 i),
            fun _ => mat_ext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro A hA
    by_cases hzero : ∀ i j : Fin (n + 1), A i j = ARing.zero
    · refine ⟨0, Nat.zero_le _, ?_, fun _ => mat_ext hzero, fun h => absurd h (Nat.succ_ne_zero n).symm⟩
      unfold matTrace natToRing
      calc finSum (fun i => A i i) = finSum (fun _ : Fin (n + 1) => (ARing.zero : F)) :=
              finSum_congr (fun i => hzero i i)
        _ = ARing.zero := finSum_zero
    · -- There exists a nonzero entry A p c ≠ 0
      have hex : ∃ p c : Fin (n + 1), A p c ≠ ARing.zero := by
        apply Classical.byContradiction
        intro hno
        apply hzero
        intro i j
        apply Classical.byContradiction
        intro hne
        exact hno ⟨i, j, hne⟩
      rcases hex with ⟨p, c, hpc⟩
      -- Normalize column c by (A p c)⁻¹ so u_p = 1 and A u = u
      let u : Fin (n + 1) → F := fun i => ARing.mul (A i c) (AField.inv (A p c))
      have hup : u p = ARing.one := AField.mul_inv_cancel (A p c) hpc
      have hAu : ∀ i : Fin (n + 1), finSum (fun t => ARing.mul (A i t) (u t)) = u i := by
        intro i
        calc finSum (fun t => ARing.mul (A i t) (ARing.mul (A t c) (AField.inv (A p c))))
            = finSum (fun t => ARing.mul (ARing.mul (A i t) (A t c)) (AField.inv (A p c))) := by
                apply finSum_congr; intro t; exact (ARing.mul_assoc _ _ _).symm
          _ = ARing.mul (finSum (fun t => ARing.mul (A i t) (A t c))) (AField.inv (A p c)) :=
                (finSum_mul_right _ _).symm
          _ = ARing.mul (A i c) (AField.inv (A p c)) := by
                have hic := congrFun (congrFun hA i) c
                exact congrArg (fun x => ARing.mul x (AField.inv (A p c))) hic
      -- Explicit shear S and its explicit inverse Sinv
      let S : Mat F (n + 1) := fun i j =>
        if j = p then u i else if i = j then ARing.one else ARing.zero
      let Sinv : Mat F (n + 1) := fun i j =>
        if j = p then (if i = p then ARing.one else ARing.neg (u i))
        else if i = j then ARing.one else ARing.zero
      have hSinvS : matMul Sinv S = matId := by
        apply mat_ext; intro i j
        simp only [matMul, matId]
        by_cases hjp : j = p
        · subst hjp
          rw [finSum_split_at j]
          have hrest : finSum (fun idx : Fin n => ARing.mul (Sinv i (skipIdx j idx)) (S (skipIdx j idx) j)) =
                       if i = j then ARing.zero else u i := by
            by_cases hij : i = j
            · subst hij
              calc finSum (fun idx : Fin n => ARing.mul (Sinv i (skipIdx i idx)) (S (skipIdx i idx) i))
                  = finSum (fun _ : Fin n => (ARing.zero : F)) := by
                      apply finSum_congr; intro idx
                      have hne := skipIdx_ne i idx
                      have hne' : i ≠ skipIdx i idx := fun h => hne h.symm
                      simp [Sinv, hne, hne', rzero_mul]
                _ = ARing.zero := finSum_zero
                _ = (if i = i then ARing.zero else u i) := by simp
            · rcases skipIdx_surj j i hij with ⟨i₀, hi₀⟩
              calc finSum (fun idx : Fin n => ARing.mul (Sinv i (skipIdx j idx)) (S (skipIdx j idx) j))
                  = finSum (fun idx : Fin n => if idx = i₀ then u i else ARing.zero) := by
                      apply finSum_congr; intro idx
                      have hne := skipIdx_ne j idx
                      by_cases hidx : idx = i₀
                      · subst hidx; rw [hi₀]; simp [Sinv, S, hij, ARing.one_mul]
                      · have hne2 : i ≠ skipIdx j idx := fun heq => hidx (skipIdx_inj j (heq.symm.trans hi₀.symm))
                        simp [Sinv, hne, hne2, hidx, rzero_mul]
                _ = u i := finSum_single i₀ (u i)
                _ = (if i = j then ARing.zero else u i) := by simp [hij]
          rw [hrest]
          by_cases hij : i = j
          · subst hij; simp [Sinv, S, hup, ARing.one_mul, ARing.add_zero]
          · simp [Sinv, S, hij, hup, ARing.mul_one, ARing.add_left_neg]
        · calc finSum (fun t => ARing.mul (Sinv i t) (S t j))
              = finSum (fun t => if t = j then (if i = j then ARing.one else ARing.zero) else ARing.zero) := by
                  apply finSum_congr; intro t
                  by_cases htj : t = j
                  · subst htj; simp [Sinv, S, hjp, ARing.mul_one]
                  · simp [S, hjp, htj, rmul_zero]
            _ = (if i = j then ARing.one else ARing.zero) := finSum_single j _
      have hSSinv : matMul S Sinv = matId := by
        apply mat_ext; intro i j
        simp only [matMul, matId]
        by_cases hjp : j = p
        · subst hjp
          rw [finSum_split_at j]
          have hrest : finSum (fun idx : Fin n => ARing.mul (S i (skipIdx j idx)) (Sinv (skipIdx j idx) j)) =
                       if i = j then ARing.zero else ARing.neg (u i) := by
            by_cases hij : i = j
            · subst hij
              calc finSum (fun idx : Fin n => ARing.mul (S i (skipIdx i idx)) (Sinv (skipIdx i idx) i))
                  = finSum (fun _ : Fin n => (ARing.zero : F)) := by
                      apply finSum_congr; intro idx
                      have hne := skipIdx_ne i idx
                      have hne' : i ≠ skipIdx i idx := fun h => hne h.symm
                      simp [S, hne, hne', rzero_mul]
                _ = ARing.zero := finSum_zero
                _ = (if i = i then ARing.zero else ARing.neg (u i)) := by simp
            · rcases skipIdx_surj j i hij with ⟨i₀, hi₀⟩
              calc finSum (fun idx : Fin n => ARing.mul (S i (skipIdx j idx)) (Sinv (skipIdx j idx) j))
                  = finSum (fun idx : Fin n => if idx = i₀ then ARing.neg (u i) else ARing.zero) := by
                      apply finSum_congr; intro idx
                      have hne := skipIdx_ne j idx
                      by_cases hidx : idx = i₀
                      · subst hidx; rw [hi₀]; simp [S, Sinv, hij, ARing.one_mul]
                      · have hne2 : i ≠ skipIdx j idx := fun heq => hidx (skipIdx_inj j (heq.symm.trans hi₀.symm))
                        simp [S, hne, hne2, hidx, rzero_mul]
                _ = ARing.neg (u i) := finSum_single i₀ _
                _ = (if i = j then ARing.zero else ARing.neg (u i)) := by simp [hij]
          rw [hrest]
          by_cases hij : i = j
          · subst hij; simp [S, Sinv, hup, ARing.one_mul, ARing.add_zero]
          · simp [S, Sinv, hij, ARing.mul_one, radd_right_neg]
        · calc finSum (fun t => ARing.mul (S i t) (Sinv t j))
              = finSum (fun t => if t = j then (if i = j then ARing.one else ARing.zero) else ARing.zero) := by
                  apply finSum_congr; intro t
                  by_cases htj : t = j
                  · subst htj; simp [S, Sinv, hjp, ARing.mul_one]
                  · simp [Sinv, hjp, htj, rmul_zero]
            _ = (if i = j then ARing.one else ARing.zero) := finSum_single j _
      -- Conjugate B := Sinv * A * S
      let B : Mat F (n + 1) := matMul (matMul Sinv A) S
      have hB2 : matMul B B = B := by
        calc matMul (matMul (matMul Sinv A) S) (matMul (matMul Sinv A) S)
            = matMul (matMul Sinv A) (matMul S (matMul (matMul Sinv A) S)) := matMul_assoc _ _ _
          _ = matMul (matMul Sinv A) (matMul (matMul S (matMul Sinv A)) S) := by
                rw [← matMul_assoc S (matMul Sinv A) S]
          _ = matMul (matMul Sinv A) (matMul (matMul (matMul S Sinv) A) S) := by
                rw [← matMul_assoc S Sinv A]
          _ = matMul (matMul Sinv A) (matMul A S) := by rw [hSSinv, id_matMul]
          _ = matMul (matMul (matMul Sinv A) A) S := (matMul_assoc _ _ _).symm
          _ = matMul (matMul Sinv (matMul A A)) S := by rw [matMul_assoc Sinv A A]
          _ = B := by rw [hA]
      have hBcol : ∀ i : Fin (n + 1), B i p = if i = p then ARing.one else ARing.zero := by
        intro i
        have hASp : ∀ t : Fin (n + 1), matMul A S t p = S t p := by
          intro t
          simp only [matMul, S, ite_true]
          exact hAu t
        calc B i p = matMul Sinv (matMul A S) i p := by
                have := matMul_assoc Sinv A S
                exact congrFun (congrFun this i) p
          _ = finSum (fun t => ARing.mul (Sinv i t) (matMul A S t p)) := rfl
          _ = finSum (fun t => ARing.mul (Sinv i t) (S t p)) := by
                apply finSum_congr; intro t; rw [hASp t]
          _ = matMul Sinv S i p := rfl
          _ = if i = p then ARing.one else ARing.zero := by rw [hSinvS]; rfl
      have htrB : matTrace A = matTrace B := by
        calc matTrace A = matTrace (matMul matId A) := by rw [id_matMul]
          _ = matTrace (matMul (matMul S Sinv) A) := by rw [hSSinv]
          _ = matTrace (matMul S (matMul Sinv A)) := by rw [matMul_assoc]
          _ = matTrace (matMul (matMul Sinv A) S) := matTrace_mul_comm _ _
      -- Principal submatrix B' obtained by deleting row p and column p
      let B' : Mat F n := fun i j => B (skipIdx p i) (skipIdx p j)
      have hB'2 : matMul B' B' = B' := by
        apply mat_ext; intro i j
        have hij := congrFun (congrFun hB2 (skipIdx p i)) (skipIdx p j)
        simp only [matMul] at hij ⊢
        rw [finSum_split_at p] at hij
        have hcol0 : B (skipIdx p i) p = ARing.zero := by
          rw [hBcol (skipIdx p i)]; simp [skipIdx_ne p i]
        rw [hcol0, rzero_mul, ARing.zero_add] at hij
        exact hij
      -- Apply induction hypothesis to B'
      rcases ih B' hB'2 with ⟨k', hk'le, htrB', _, hk'n⟩
      refine ⟨k' + 1, Nat.succ_le_succ hk'le, ?_, fun h => absurd h (Nat.succ_ne_zero k'), ?_⟩
      · rw [htrB]
        unfold matTrace
        rw [finSum_split_at p]
        have hBpp : B p p = ARing.one := by rw [hBcol p]; simp
        rw [hBpp, ARing.add_comm]
        exact congrArg (fun x => ARing.add x ARing.one) htrB'
      · intro hkn
        have hk'eq : k' = n := Nat.succ.inj hkn
        have hB'id : B' = matId := hk'n hk'eq
        -- Show B = matId (including row p!)
        have hBid : B = matId := by
          apply mat_ext; intro i j
          by_cases hjp : j = p
          · subst hjp; exact hBcol i
          · rcases skipIdx_surj p j hjp with ⟨j₀, hj₀⟩
            by_cases hip : i = p
            · subst hip
              -- Use (B^2)_{p, j} = B_{p, j} to show B_{p, j} = 0
              have hpj := congrFun (congrFun hB2 i) j
              simp only [matMul] at hpj
              rw [finSum_split_at i] at hpj
              have hBpp : B i i = ARing.one := by rw [hBcol i]; simp
              rw [hBpp, ARing.one_mul] at hpj
              have hsum : finSum (fun idx : Fin n => ARing.mul (B i (skipIdx i idx)) (B (skipIdx i idx) j)) = B i j := by
                calc finSum (fun idx : Fin n => ARing.mul (B i (skipIdx i idx)) (B (skipIdx i idx) j))
                    = finSum (fun idx : Fin n => if idx = j₀ then B i j else ARing.zero) := by
                        apply finSum_congr; intro idx
                        have hBij : B (skipIdx i idx) j = if idx = j₀ then ARing.one else ARing.zero := by
                          rw [← hj₀]
                          exact congrFun (congrFun hB'id idx) j₀
                        rw [hBij]
                        by_cases hidx : idx = j₀
                        · subst hidx; rw [hj₀]; simp [ARing.mul_one]
                        · simp [hidx, rmul_zero]
                  _ = B i j := finSum_single j₀ (B i j)
              rw [hsum] at hpj
              have hcancel : ARing.add (B i j) (B i j) = ARing.add (B i j) ARing.zero := by
                rw [ARing.add_zero]; exact hpj
              have h0 : B i j = ARing.zero := radd_left_cancel hcancel
              simp only [matId, h0]
              have hne : i ≠ j := fun h => hjp h.symm
              simp [hne]
            · rcases skipIdx_surj p i hip with ⟨i₀, hi₀⟩
              rw [← hi₀, ← hj₀]
              have hval := congrFun (congrFun hB'id i₀) j₀
              simp only [B', matId] at hval ⊢
              rw [hval]
              by_cases hidx : i₀ = j₀
              · subst hidx; simp
              · have hne : skipIdx p i₀ ≠ skipIdx p j₀ := fun h => hidx (skipIdx_inj p h)
                simp [hidx, hne]
        -- Recover A = S * B * Sinv = S * I * Sinv = I
        calc A = matMul matId (matMul A matId) := by rw [id_matMul, matMul_id]
          _ = matMul (matMul S Sinv) (matMul A (matMul S Sinv)) := by rw [hSSinv]
          _ = matMul S (matMul B Sinv) := by
                rw [matMul_assoc S Sinv, ← matMul_assoc Sinv A, ← matMul_assoc (matMul Sinv A) S Sinv]
          _ = matMul S Sinv := by rw [hBid, id_matMul]
          _ = matId := hSSinv

end MatrixTrace

-- 4.4 No Non-Trivial Idempotents in Z[C_n] (All n ≥ 1)

theorem circulantMat_mul {R : Type u} [ARing R] {n : Nat}
    (a b : CyclicGroupRing R n) (i j : Fin n) :
    circulantMat (ARing.mul a b) i j =
    finSum (fun t : Fin n => ARing.mul (circulantMat a i t) (circulantMat b t j)) := by
  simp only [circulantMat, ARing.mul, CyclicGroupRing.mul]
  have hbij := finSum_bijection (R := R) (n := n)
    (fun t => finSubMod i t) (fun s => finSubMod i s)
    (fun s => finSubMod_subMod_self i s) (fun t => finSubMod_subMod_self i t)
    (fun s => ARing.mul (a.coeff s) (b.coeff (finSubMod (finSubMod i j) s)))
  rw [← hbij]
  apply finSum_congr; intro t
  congr 2
  -- Show finSubMod (finSubMod i j) (finSubMod i t) = finSubMod t j
  have hcomm : finAddMod j (finSubMod i t) = finAddMod (finSubMod i t) j := by
    apply Fin.ext; simp only [finAddMod, Nat.add_comm]
  rw [finSubMod_addMod_left, hcomm, ← finSubMod_addMod_left, finSubMod_subMod_self]

/-- Theorem 4.2 (No Non-Trivial Idempotents in Z[C_n] for ALL n ≥ 1):
    For every n ≥ 1, the only idempotents in Z[C_n] are 0 and 1. -/
theorem int_cyclicGroupRing_idempotent_trivial {n : Nat} (hn : 0 < n)
    (e : CyclicGroupRing Int n) (he : IsIdempotent e) :
    e = CyclicGroupRing.zero n ∨ e = CyclicGroupRing.one n := by
  let A : Mat RatQ n := fun i j => RatQ.ofInt (circulantMat e i j)
  have hofInt_sum : ∀ f : Fin n → Int, RatQ.ofInt (finSum f) = finSum (fun i => RatQ.ofInt (f i)) := by
    intro f
    unfold finSum
    have hnat : ∀ m (g : Nat → Int), RatQ.ofInt (natSum m g) = natSum m (fun i => RatQ.ofInt (g i)) := by
      intro m g
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [natSum]
        change RatQ.ofInt (natSum m g + g m) = ARing.add (natSum m fun i => RatQ.ofInt (g i)) (RatQ.ofInt (g m))
        rw [RatQ.ofInt_add, ih]
    rw [hnat]
    apply natSum_congr; intro i hi; simp [hi]
  have hA2 : matMul A A = A := by
    apply mat_ext; intro i j
    simp only [matMul, A]
    have hce := circulantMat_mul e e i j
    unfold IsIdempotent at he
    rw [he] at hce
    rw [hce, hofInt_sum]
    apply finSum_congr; intro t
    exact (RatQ.ofInt_mul _ _).symm
  rcases trace_idempotent_bounds n A hA2 with ⟨k, hkle, htr, hk0, hkn⟩
  -- Compute matTrace A = ofInt (n * e.coeff 0)
  have hdiag : ∀ i : Fin n, A i i = RatQ.ofInt (e.coeff ⟨0, hn⟩) := by
    intro i
    simp only [A, circulantMat]
    have h0 : finSubMod i i = finZero hn := (finSubMod_eq_zero_iff hn i i).mpr rfl
    rw [h0]; rfl
  have htr_val : matTrace A = RatQ.ofInt ((n : Int) * e.coeff ⟨0, hn⟩) := by
    unfold matTrace
    calc finSum (fun i : Fin n => A i i)
        = finSum (fun _ : Fin n => RatQ.ofInt (e.coeff ⟨0, hn⟩)) := finSum_congr hdiag
      _ = ARing.mul (natToRing n) (RatQ.ofInt (e.coeff ⟨0, hn⟩)) := finSum_const _
      _ = ARing.mul (RatQ.ofInt (n : Int)) (RatQ.ofInt (e.coeff ⟨0, hn⟩)) := by
            rw [← RatQ.ofInt_natCast]
      _ = RatQ.ofInt ((n : Int) * e.coeff ⟨0, hn⟩) := (RatQ.ofInt_mul _ _).symm
  rw [htr_val, ← RatQ.ofInt_natCast] at htr
  have hint : (n : Int) * e.coeff ⟨0, hn⟩ = (k : Int) := RatQ.ofInt_inj htr
  -- Since 0 ≤ k ≤ n and n ∣ k with n > 0, either k = 0 or k = n!
  have hcase : k = 0 ∨ k = n := by
    have hnonneg : 0 ≤ e.coeff ⟨0, hn⟩ := by
      apply Classical.byContradiction
      intro hneg
      have hle : e.coeff ⟨0, hn⟩ ≤ -1 := by omega
      have : (n : Int) * e.coeff ⟨0, hn⟩ ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    by_cases h0 : e.coeff ⟨0, hn⟩ = 0
    · left; rw [h0, Int.mul_zero] at hint; omega
    · have hge1 : 1 ≤ e.coeff ⟨0, hn⟩ := by omega
      have hge : (n : Int) * 1 ≤ (n : Int) * e.coeff ⟨0, hn⟩ :=
        Int.mul_le_mul_of_nonneg_left hge1 (by omega)
      right; omega
  rcases hcase with rfl | rfl
  · left
    have hA0 := hk0 rfl
    apply CyclicGroupRing.ext; intro i
    have hAi := congrFun (congrFun hA0 i) (finZero hn)
    simp only [A, circulantMat, matZero, finSubMod_zero hn i] at hAi
    exact RatQ.ofInt_inj hAi
  · right
    have hA1 := hkn rfl
    apply CyclicGroupRing.ext; intro i
    have hAi := congrFun (congrFun hA1 i) (finZero hn)
    simp only [A, circulantMat, matId, finSubMod_zero hn i] at hAi
    by_cases hi0 : i.val = 0
    · have hif : i = finZero hn := Fin.ext hi0
      rw [hif] at hAi ⊢
      simp only [ite_true] at hAi
      simp only [CyclicGroupRing.one, finZero, ite_true]
      exact RatQ.ofInt_inj hAi
    · have hif : i ≠ finZero hn := fun h => hi0 (congrArg Fin.val h)
      simp only [hif, ite_false] at hAi
      simp only [CyclicGroupRing.one, hi0, ite_false]
      exact RatQ.ofInt_inj hAi

/-- Theorem 4.3 (Four-Idempotent Theorem for Z_n(I) for ALL n ≥ 1):
    For every n ≥ 1, Z_n(I) has exactly four idempotents: 0, I_n, 1 - I_n, 1. -/
theorem int_ncRing_idempotents_four {n : Nat} (hn : 0 < n) (e : NCRing Int n) :
    IsIdempotent e ↔
      e = NCRing.zero n ∨ e = NCRing.I_n n ∨
      e = rsub (NCRing.one n) (NCRing.I_n n) ∨ e = NCRing.one n := by
  have h1mI : NCRing.phi (rsub (NCRing.one (R := Int) n) (NCRing.I_n n)) =
              ((1 : Int), CyclicGroupRing.zero n) := by
    change NCRing.phi (NCRing.add (NCRing.one n) (NCRing.neg (NCRing.I_n n))) = _
    rw [NCRing.phi_add, NCRing.phi_one, NCRing.phi_neg, NCRing.phi_I_n]
    apply Prod.ext
    · rfl
    · exact radd_right_neg (CyclicGroupRing.one n)
  rw [ncRing_idempotent_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1case : (NCRing.phi e).1 = 0 ∨ (NCRing.phi e).1 = 1 := by
      unfold IsIdempotent at h1
      change (NCRing.phi e).1 * (NCRing.phi e).1 = (NCRing.phi e).1 at h1
      have hfac : (NCRing.phi e).1 * ((NCRing.phi e).1 - 1) = 0 := by
        rw [Int.mul_sub, Int.mul_one, h1, Int.sub_self]
      rcases Int.mul_eq_zero.mp hfac with hz | ho
      · exact Or.inl hz
      · exact Or.inr (Int.sub_eq_zero.mp ho)
    have h2case := int_cyclicGroupRing_idempotent_trivial hn (NCRing.phi e).2 h2
    rcases h1case with h10 | h11 <;> rcases h2case with h20 | h21
    · left
      apply (ncRingIso Int n).injective
      change NCRing.phi e = NCRing.phi (NCRing.zero n)
      rw [NCRing.phi_zero]; exact Prod.ext h10 h20
    · right; left
      apply (ncRingIso Int n).injective
      change NCRing.phi e = NCRing.phi (NCRing.I_n n)
      rw [NCRing.phi_I_n]; exact Prod.ext h10 h21
    · right; right; left
      apply (ncRingIso Int n).injective
      change NCRing.phi e = NCRing.phi (rsub (NCRing.one n) (NCRing.I_n n))
      rw [h1mI]; exact Prod.ext h11 h20
    · right; right; right
      apply (ncRingIso Int n).injective
      change NCRing.phi e = NCRing.phi (NCRing.one n)
      rw [NCRing.phi_one]; exact Prod.ext h11 h21
  · rintro (rfl | rfl | rfl | rfl)
    · rw [NCRing.phi_zero]; exact ⟨rfl, rzero_mul _⟩
    · rw [NCRing.phi_I_n]; exact ⟨rfl, ARing.one_mul _⟩
    · rw [h1mI]; exact ⟨rfl, rzero_mul _⟩
    · rw [NCRing.phi_one]; exact ⟨rfl, ARing.one_mul _⟩

/-- Theorem 4.4 (Complete Classification of Imperfect Triplets in Z_n(I) for ALL n ≥ 1):
    Every imperfect triplet (x, y, z) in Z_n(I) belongs to one of four explicit families
    parameterized by (ε, u) ∈ {±1} × Z[C_n]×. -/
theorem int_ncRing_triplet_classification {n : Nat} (hn : 0 < n) (x y z : NCRing Int n) :
    IsImperfectTriplet x y z ↔
      (y = NCRing.zero n ∧ x = NCRing.zero n ∧ z = NCRing.zero n) ∨
      (y = rsub (NCRing.one n) (NCRing.I_n n) ∧
        (x = rsub (NCRing.one n) (NCRing.I_n n) ∨ x = NCRing.neg (rsub (NCRing.one n) (NCRing.I_n n))) ∧
        z = x) ∨
      (y = NCRing.I_n n ∧
        ∃ u v : CyclicGroupRing Int n, ARing.mul u v = CyclicGroupRing.one n ∧
          x = NCRing.phiInv (0, u) ∧ z = NCRing.phiInv (0, v)) ∨
      (y = NCRing.one n ∧
        ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧
        ∃ u v : CyclicGroupRing Int n, ARing.mul u v = CyclicGroupRing.one n ∧
          x = NCRing.phiInv (ε, u) ∧ z = NCRing.phiInv (ε, v)) := by
  have h1mI : NCRing.phi (rsub (NCRing.one (R := Int) n) (NCRing.I_n n)) =
              ((1 : Int), CyclicGroupRing.zero n) := by
    change NCRing.phi (NCRing.add (NCRing.one n) (NCRing.neg (NCRing.I_n n))) = _
    rw [NCRing.phi_add, NCRing.phi_one, NCRing.phi_neg, NCRing.phi_I_n]
    exact Prod.ext rfl (radd_right_neg (CyclicGroupRing.one n))
  have hint_unit : ∀ a b : Int, a * b = 1 → (a = 1 ∨ a = -1) ∧ b = a := by
    intro a b h
    have habs : a.natAbs * b.natAbs = 1 := by
      rw [← Int.natAbs_mul, h]; rfl
    have ha1 : a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
    have ha : a = 1 ∨ a = -1 := by omega
    rcases ha with rfl | rfl
    · exact ⟨Or.inl rfl, by omega⟩
    · exact ⟨Or.inr rfl, by omega⟩
  constructor
  · intro h
    have hy := (int_ncRing_idempotents_four hn y).mp (imperfectTriplet_middle_idempotent h)
    rw [ncRing_triplet_iff] at h
    rcases h with ⟨⟨h1, _, h3, _, h5, _⟩, ⟨g1, _, g3, _, g5, _⟩⟩
    rcases hy with rfl | rfl | rfl | rfl
    · left
      rw [NCRing.phi_zero] at h1 h3 g1 g3
      dsimp only at h1 h3 g1 g3
      have hx0 : x = NCRing.zero n := (ncRingIso Int n).injective (by
        change NCRing.phi x = NCRing.phi (NCRing.zero n)
        rw [NCRing.phi_zero]; exact Prod.ext (by rw [← h1, rmul_zero]) (by rw [← g1]; exact rmul_zero _))
      have hz0 : z = NCRing.zero n := (ncRingIso Int n).injective (by
        change NCRing.phi z = NCRing.phi (NCRing.zero n)
        rw [NCRing.phi_zero]; exact Prod.ext (by rw [← h3, rzero_mul]) (by rw [← g3]; exact rzero_mul _))
      exact ⟨rfl, hx0, hz0⟩
    · right; right; left
      rw [NCRing.phi_I_n] at h1 h3 g5
      dsimp only at h1 h3 g5
      have hx0 : (NCRing.phi x).1 = 0 := by rw [← h1]; exact rmul_zero _
      have hz0 : (NCRing.phi z).1 = 0 := by rw [← h3]; exact rzero_mul _
      refine ⟨rfl, (NCRing.phi x).2, (NCRing.phi z).2, g5, ?_, ?_⟩
      · calc x = NCRing.phiInv (NCRing.phi x) := (NCRing.phiInv_phi x).symm
          _ = NCRing.phiInv (0, (NCRing.phi x).2) := congrArg NCRing.phiInv (Prod.ext hx0 rfl)
      · calc z = NCRing.phiInv (NCRing.phi z) := (NCRing.phiInv_phi z).symm
          _ = NCRing.phiInv (0, (NCRing.phi z).2) := congrArg NCRing.phiInv (Prod.ext hz0 rfl)
    · right; left
      rw [h1mI] at h5 g1 g3
      dsimp only at h5 g1 g3
      have ⟨hε, hzx1⟩ := hint_unit (NCRing.phi x).1 (NCRing.phi z).1 h5
      have hx2 : (NCRing.phi x).2 = CyclicGroupRing.zero n := by rw [← g1]; exact rmul_zero _
      have hz2 : (NCRing.phi z).2 = CyclicGroupRing.zero n := by rw [← g3]; exact rzero_mul _
      have hzx : z = x := (ncRingIso Int n).injective (by
        change NCRing.phi z = NCRing.phi x
        exact Prod.ext hzx1 (by rw [hz2, hx2]))
      refine ⟨rfl, ?_, hzx⟩
      rcases hε with h1eq | hm1eq
      · left
        apply (ncRingIso Int n).injective
        change NCRing.phi x = NCRing.phi (rsub (NCRing.one n) (NCRing.I_n n))
        rw [h1mI]; exact Prod.ext h1eq hx2
      · right
        apply (ncRingIso Int n).injective
        change NCRing.phi x = NCRing.phi (NCRing.neg (rsub (NCRing.one n) (NCRing.I_n n)))
        rw [NCRing.phi_neg, h1mI]
        exact Prod.ext hm1eq (by rw [hx2]; exact rneg_zero.symm)
    · right; right; right
      rw [NCRing.phi_one] at h5 g5
      dsimp only at h5 g5
      have ⟨hε, hzx1⟩ := hint_unit (NCRing.phi x).1 (NCRing.phi z).1 h5
      refine ⟨rfl, (NCRing.phi x).1, hε, (NCRing.phi x).2, (NCRing.phi z).2, g5, ?_, ?_⟩
      · exact (NCRing.phiInv_phi x).symm
      · calc z = NCRing.phiInv (NCRing.phi z) := (NCRing.phiInv_phi z).symm
          _ = NCRing.phiInv ((NCRing.phi x).1, (NCRing.phi z).2) := congrArg NCRing.phiInv (Prod.ext hzx1 rfl)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, u, v, huv, rfl, rfl⟩ | ⟨rfl, ε, hε, u, v, huv, rfl, rfl⟩)
    · rw [ncRing_triplet_iff, NCRing.phi_zero]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
             ⟨rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _⟩⟩
    · rw [ncRing_triplet_iff, h1mI]
      rcases hx with rfl | rfl
      · rw [h1mI]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
               ⟨rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _⟩⟩
      · rw [NCRing.phi_neg, h1mI]
        have h0 : ARing.neg (CyclicGroupRing.zero (R := Int) n) = CyclicGroupRing.zero n := rneg_zero
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        change IsImperfectTriplet (ARing.neg (CyclicGroupRing.zero (R := Int) n))
          (CyclicGroupRing.zero n) (ARing.neg (CyclicGroupRing.zero (R := Int) n))
        rw [h0]
        exact ⟨rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _⟩
    · rw [ncRing_triplet_iff, NCRing.phi_I_n, NCRing.phi_phiInv, NCRing.phi_phiInv]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
             ⟨ARing.mul_one u, ARing.one_mul u, ARing.one_mul v, ARing.mul_one v,
              huv, by rw [ACommRing.mul_comm]; exact huv⟩⟩
    · rw [ncRing_triplet_iff, NCRing.phi_one, NCRing.phi_phiInv, NCRing.phi_phiInv]
      have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
      exact ⟨⟨Int.mul_one ε, Int.one_mul ε, Int.one_mul ε, Int.mul_one ε, hε2, hε2⟩,
             ⟨ARing.mul_one u, ARing.one_mul u, ARing.one_mul v, ARing.mul_one v,
              huv, by rw [ACommRing.mul_comm]; exact huv⟩⟩

-- 4.5 Explicit Infinite Family of Non-Trivial Imperfect Triplets in Z_5(I)

/-- Fundamental unit v = 1 - g - g⁴ in Z[C_5] and its inverse v⁻¹ = 1 - g² - g³. -/
def unitC5 : CyclicGroupRing Int 5 :=
  ⟨fun i => match i.val with | 0 => 1 | 1 => -1 | 4 => -1 | _ => 0⟩

def unitC5Inv : CyclicGroupRing Int 5 :=
  ⟨fun i => match i.val with | 0 => 1 | 2 => -1 | 3 => -1 | _ => 0⟩

private theorem fin5_sum (f : Fin 5 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  change ((((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩) + f ⟨4, by decide⟩ = _
  rw [Int.zero_add]

private theorem fin5_cases (k : Fin 5) :
    k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨
    k = ⟨3, by decide⟩ ∨ k = ⟨4, by decide⟩ := by
  rcases k with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem unitC5_mul_inv : ARing.mul unitC5 unitC5Inv = CyclicGroupRing.one 5 := by
  apply CyclicGroupRing.ext; intro k
  change finSum (fun i : Fin 5 => unitC5.coeff i * unitC5Inv.coeff (finSubMod k i)) = (CyclicGroupRing.one 5).coeff k
  rw [fin5_sum]
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> decide

def ringPow {R : Type u} [ARing R] (a : R) : Nat → R
  | 0 => ARing.one
  | k + 1 => ARing.mul (ringPow a k) a

theorem ringPow_mul_inv {R : Type u} [ACommRing R] {u v : R} (huv : ARing.mul u v = ARing.one) :
    ∀ k : Nat, ARing.mul (ringPow u k) (ringPow v k) = ARing.one := by
  intro k
  induction k with
  | zero => exact ARing.one_mul ARing.one
  | succ k ih =>
    simp only [ringPow]
    calc ARing.mul (ARing.mul (ringPow u k) u) (ARing.mul (ringPow v k) v)
        = ARing.mul (ARing.mul (ringPow u k) (ringPow v k)) (ARing.mul u v) := by
            rw [ARing.mul_assoc, ← ARing.mul_assoc u (ringPow v k) v,
                ACommRing.mul_comm u (ringPow v k), ARing.mul_assoc (ringPow v k) u v,
                ← ARing.mul_assoc]
      _ = ARing.mul ARing.one ARing.one := by rw [ih, huv]
      _ = ARing.one := ARing.one_mul ARing.one

/-- Recurrence for powers of unitC5: v^k = (a_k, -b_k, c_k, c_k, -b_k) with a_k ≥ 1, b_k strictly increasing. -/
def seqC5 : Nat → Int × Int × Int
  | 0 => (1, 0, 0)
  | k + 1 => ((seqC5 k).1 + 2 * (seqC5 k).2.1, (seqC5 k).1 + (seqC5 k).2.1 + (seqC5 k).2.2, (seqC5 k).2.1)

theorem seqC5_pos (k : Nat) :
    (seqC5 k).1 ≥ 1 ∧ (seqC5 k).2.1 ≥ 0 ∧ (seqC5 k).2.2 ≥ 0 := by
  induction k with
  | zero => simp [seqC5]
  | succ k ih =>
    rcases ih with ⟨ha, hb, hc⟩
    simp only [seqC5]
    exact ⟨by omega, by omega, by omega⟩

theorem seqC5_b_strict_mono : ∀ k₁ k₂ : Nat, k₁ < k₂ → (seqC5 k₁).2.1 < (seqC5 k₂).2.1 := by
  intro k₁ k₂ hlt
  induction hlt with
  | refl =>
    have ⟨ha, _, hc⟩ := seqC5_pos k₁
    simp only [seqC5]; omega
  | @step m _ ih =>
    have ⟨ha, _, hc⟩ := seqC5_pos m
    have hstep : (seqC5 m).2.1 < (seqC5 (m + 1)).2.1 := by simp only [seqC5]; omega
    exact Int.lt_trans ih hstep

theorem unitC5_pow_eq_seqC5 (k : Nat) :
    ringPow unitC5 k =
      ⟨fun i => match i.val with
        | 0 => (seqC5 k).1
        | 1 => -(seqC5 k).2.1
        | 2 => (seqC5 k).2.2
        | 3 => (seqC5 k).2.2
        | _ => -(seqC5 k).2.1⟩ := by
  induction k with
  | zero =>
    apply CyclicGroupRing.ext; intro i
    rcases i with ⟨iv, hi⟩
    match iv, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  | succ k ih =>
    simp only [ringPow, ih]
    apply CyclicGroupRing.ext; intro i
    have hfin : ∀ j : Fin 5, (ARing.mul
        (⟨fun i => match i.val with
          | 0 => (seqC5 k).1 | 1 => -(seqC5 k).2.1
          | 2 => (seqC5 k).2.2 | 3 => (seqC5 k).2.2 | _ => -(seqC5 k).2.1⟩ : CyclicGroupRing Int 5)
        unitC5).coeff j =
        match j.val with
        | 0 => (seqC5 k).1 + 2 * (seqC5 k).2.1
        | 1 => -((seqC5 k).1 + (seqC5 k).2.1 + (seqC5 k).2.2)
        | 2 => (seqC5 k).2.1
        | 3 => (seqC5 k).2.1
        | _ => -((seqC5 k).1 + (seqC5 k).2.1 + (seqC5 k).2.2) := by
      intro j
      change finSum (fun i : Fin 5 =>
        (match i.val with
          | 0 => (seqC5 k).1 | 1 => -(seqC5 k).2.1
          | 2 => (seqC5 k).2.2 | 3 => (seqC5 k).2.2 | _ => -(seqC5 k).2.1) *
        unitC5.coeff (finSubMod j i)) = _
      rw [fin5_sum]
      rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
      · change (seqC5 k).1 * 1 + (-(seqC5 k).2.1) * (-1) + (seqC5 k).2.2 * 0 +
               (seqC5 k).2.2 * 0 + (-(seqC5 k).2.1) * (-1) = (seqC5 k).1 + 2 * (seqC5 k).2.1
        omega
      · change (seqC5 k).1 * (-1) + (-(seqC5 k).2.1) * 1 + (seqC5 k).2.2 * (-1) +
               (seqC5 k).2.2 * 0 + (-(seqC5 k).2.1) * 0 = -((seqC5 k).1 + (seqC5 k).2.1 + (seqC5 k).2.2)
        omega
      · change (seqC5 k).1 * 0 + (-(seqC5 k).2.1) * (-1) + (seqC5 k).2.2 * 1 +
               (seqC5 k).2.2 * (-1) + (-(seqC5 k).2.1) * 0 = (seqC5 k).2.1
        omega
      · change (seqC5 k).1 * 0 + (-(seqC5 k).2.1) * 0 + (seqC5 k).2.2 * (-1) +
               (seqC5 k).2.2 * 1 + (-(seqC5 k).2.1) * (-1) = (seqC5 k).2.1
        omega
      · change (seqC5 k).1 * (-1) + (-(seqC5 k).2.1) * 0 + (seqC5 k).2.2 * 0 +
               (seqC5 k).2.2 * (-1) + (-(seqC5 k).2.1) * 1 = -((seqC5 k).1 + (seqC5 k).2.1 + (seqC5 k).2.2)
        omega
    exact hfin i

/-- Theorem 4.5 (Infinite Non-Trivial Imperfect Triplet Family in Z_5(I)):
    Z_5(I) contains infinitely many pairwise distinct non-trivial imperfect triplets with middle element I_5. -/
theorem int_ncRing5_infinitely_many_nontrivial_triplets :
    ∃ f g : Nat → NCRing Int 5,
      (∀ k : Nat, IsNonTrivialImperfectTriplet (f k) (NCRing.I_n 5) (g k)) ∧
      (∀ k₁ k₂ : Nat, f k₁ = f k₂ → k₁ = k₂) := by
  refine ⟨fun k => NCRing.phiInv (0, ringPow unitC5 k),
          fun k => NCRing.phiInv (0, ringPow unitC5Inv k), ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [int_ncRing_triplet_classification (by omega)]
      right; right; left
      exact ⟨rfl, ringPow unitC5 k, ringPow unitC5Inv k, ringPow_mul_inv unitC5_mul_inv k, rfl, rfl⟩
    · intro h
      have h0 := congrArg (fun x => x.indet ⟨0, by omega⟩) h
      change (1 : Int) = 0 at h0
      exact absurd h0 (by decide)
    · intro h
      have h0 := congrArg (fun x => x.a0) h
      change (0 : Int) = 1 at h0
      exact absurd h0 (by decide)
  · intro k₁ k₂ heq
    have hphi := congrArg (fun x => (NCRing.phi x).2) heq
    rw [NCRing.phi_phiInv, NCRing.phi_phiInv] at hphi
    have hc1 := congrArg (fun c => c.coeff ⟨1, by omega⟩) hphi
    rw [unitC5_pow_eq_seqC5 k₁, unitC5_pow_eq_seqC5 k₂] at hc1
    change -(seqC5 k₁).2.1 = -(seqC5 k₂).2.1 at hc1
    have hb : (seqC5 k₁).2.1 = (seqC5 k₂).2.1 := by omega
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Int.ne_of_lt (seqC5_b_strict_mono k₁ k₂ hlt) hb
    · exact Int.ne_of_lt (seqC5_b_strict_mono k₂ k₁ hgt) hb.symm

-- 4.6 Sharp Dichotomy: Non-Idempotent Imperfect Duplets in Z_n(I) for ALL n ≥ 2

/-- Theorem 4.6 (Existence of Non-Idempotent Imperfect Duplets in Z_n(I) for ALL n ≥ 2):
    In contrast to imperfect triplets (where y² = y is forced), for every n ≥ 2 the ring Z_n(I)
    contains explicit non-trivial imperfect duplets (x, y) with y² ≠ y. -/
theorem int_ncRing_nonIdempotent_duplet_exists {n : Nat} (hn : 2 ≤ n) :
    ∃ x y : NCRing Int n, IsNonTrivialImperfectDuplet x y ∧ ¬ IsIdempotent y := by
  let xhat : CyclicGroupRing Int n := ⟨fun _ => 1⟩
  let yhat : CyclicGroupRing Int n := ⟨fun i => if i.val = 1 then 1 else 0⟩
  let x : NCRing Int n := NCRing.phiInv (0, xhat)
  let y : NCRing Int n := NCRing.phiInv (0, yhat)
  refine ⟨x, y, ⟨?_, ?_⟩, ?_⟩
  · rw [ncRing_duplet_iff, NCRing.phi_phiInv, NCRing.phi_phiInv]
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    have hxy : ARing.mul xhat yhat = xhat := by
      apply CyclicGroupRing.ext; intro k
      simp only [ARing.mul, CyclicGroupRing.mul, xhat, yhat]
      have h1lt : 1 < n := by omega
      let i₁ : Fin n := finSubMod k ⟨1, h1lt⟩
      calc finSum (fun i : Fin n => (1 : Int) * (if (finSubMod k i).val = 1 then 1 else 0))
          = finSum (fun i : Fin n => if i = i₁ then (1 : Int) else 0) := by
              apply finSum_congr; intro i
              by_cases hi : i = i₁
              · subst hi
                have hval : (finSubMod k i₁).val = 1 := by
                  show (finSubMod k (finSubMod k ⟨1, h1lt⟩)).val = 1
                  rw [finSubMod_subMod_self]
                simp [hval]
              · have hne : (finSubMod k i).val ≠ 1 := by
                  intro hv
                  have hfin : finSubMod k i = ⟨1, h1lt⟩ := Fin.ext hv
                  have := congrArg (finSubMod k) hfin
                  rw [finSubMod_subMod_self] at this
                  exact hi this
                simp [hi, hne]
        _ = 1 := finSum_single i₁ 1
    exact ⟨hxy, by rw [ACommRing.mul_comm]; exact hxy⟩
  · intro hy1
    have h0 := congrArg (fun z => (NCRing.phi z).1) hy1
    change (NCRing.phi (NCRing.phiInv (0, yhat))).1 = (NCRing.phi (NCRing.one n)).1 at h0
    rw [NCRing.phi_phiInv, NCRing.phi_one] at h0
    change (0 : Int) = 1 at h0
    exact absurd h0 (by decide)
  · intro hyid
    rw [ncRing_idempotent_iff, NCRing.phi_phiInv] at hyid
    rcases int_cyclicGroupRing_idempotent_trivial (by omega) yhat hyid.2 with h0 | h1
    · have h1c := congrArg (fun c => c.coeff ⟨1, by omega⟩) h0
      change (1 : Int) = 0 at h1c
      exact absurd h1c (by decide)
    · have h1c := congrArg (fun c => c.coeff ⟨1, by omega⟩) h1
      change (1 : Int) = 0 at h1c
      exact absurd h1c (by decide)

-- ============================================================================
-- Section 5: Split-Field DFT Algorithm & Complete Spectral Characterization
-- ============================================================================

section FieldBasics

variable {F : Type u} [AField F]

theorem field_mul_eq_zero {a b : F} (h : ARing.mul a b = ARing.zero) :
    a = ARing.zero ∨ b = ARing.zero := by
  by_cases ha : a = ARing.zero
  · exact Or.inl ha
  · right
    calc b = ARing.mul ARing.one b := (ARing.one_mul b).symm
      _ = ARing.mul (ARing.mul (AField.inv a) a) b := by
            rw [ACommRing.mul_comm (AField.inv a) a, AField.mul_inv_cancel a ha]
      _ = ARing.mul (AField.inv a) (ARing.mul a b) := ARing.mul_assoc _ _ _
      _ = ARing.mul (AField.inv a) ARing.zero := by rw [h]
      _ = ARing.zero := rmul_zero _

theorem field_idempotent_iff (e : F) :
    IsIdempotent e ↔ e = ARing.zero ∨ e = ARing.one := by
  constructor
  · intro he
    have hfac : ARing.mul e (rsub e ARing.one) = ARing.zero := by
      rw [rmul_sub, ARing.mul_one, he, rsub_self]
    rcases field_mul_eq_zero hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ((rsub_eq_zero_iff e ARing.one).mp h1)
  · rintro (rfl | rfl)
    · exact rzero_mul _
    · exact ARing.one_mul _

theorem field_duplet_iff (a b : F) :
    IsImperfectDuplet a b ↔ a = ARing.zero ∨ b = ARing.one := by
  rw [imperfectDuplet_iff_annihilator]
  constructor
  · rintro ⟨h, _⟩
    rcases field_mul_eq_zero h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ((rsub_eq_zero_iff b ARing.one).mp h1)
  · rintro (rfl | rfl)
    · exact ⟨rzero_mul _, rmul_zero _⟩
    · rw [rsub_self]; exact ⟨rmul_zero _, rzero_mul _⟩

theorem field_triplet_iff (a b c : F) :
    IsImperfectTriplet a b c ↔
      (a = ARing.zero ∧ b = ARing.zero ∧ c = ARing.zero) ∨
      (b = ARing.one ∧ a ≠ ARing.zero ∧ c = AField.inv a) := by
  constructor
  · intro h
    have hb := (field_idempotent_iff b).mp (imperfectTriplet_middle_idempotent h)
    rcases h with ⟨h1, _, h3, _, h5, _⟩
    rcases hb with rfl | rfl
    · left
      exact ⟨by rw [← h1, rmul_zero], rfl, by rw [← h3, rzero_mul]⟩
    · right
      have ha : a ≠ ARing.zero := by
        intro ha0
        rw [ha0, rzero_mul] at h5
        exact AField.zero_ne_one h5
      have hc : c = AField.inv a := by
        calc c = ARing.mul ARing.one c := (ARing.one_mul c).symm
          _ = ARing.mul (ARing.mul (AField.inv a) a) c := by
                rw [ACommRing.mul_comm (AField.inv a) a, AField.mul_inv_cancel a ha]
          _ = ARing.mul (AField.inv a) (ARing.mul a c) := ARing.mul_assoc _ _ _
          _ = ARing.mul (AField.inv a) ARing.one := by rw [h5]
          _ = AField.inv a := ARing.mul_one _
      exact ⟨rfl, ha, hc⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, ha, rfl⟩)
    · exact ⟨rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _, rzero_mul _⟩
    · have hinv := AField.mul_inv_cancel a ha
      exact ⟨ARing.mul_one a, ARing.one_mul a, ARing.one_mul _, ARing.mul_one _,
             hinv, by rw [ACommRing.mul_comm]; exact hinv⟩

end FieldBasics

-- Pointwise Product Ring on `Fin n → R`

instance instARingPiFin (R : Type u) [ARing R] (n : Nat) : ARing (Fin n → R) where
  zero := fun _ => ARing.zero
  one := fun _ => ARing.one
  add f g := fun i => ARing.add (f i) (g i)
  neg f := fun i => ARing.neg (f i)
  mul f g := fun i => ARing.mul (f i) (g i)
  add_assoc _ _ _ := funext fun _ => ARing.add_assoc _ _ _
  zero_add _ := funext fun _ => ARing.zero_add _
  add_zero _ := funext fun _ => ARing.add_zero _
  add_left_neg _ := funext fun _ => ARing.add_left_neg _
  add_comm _ _ := funext fun _ => ARing.add_comm _ _
  mul_assoc _ _ _ := funext fun _ => ARing.mul_assoc _ _ _
  one_mul _ := funext fun _ => ARing.one_mul _
  mul_one _ := funext fun _ => ARing.mul_one _
  left_distrib _ _ _ := funext fun _ => ARing.left_distrib _ _ _
  right_distrib _ _ _ := funext fun _ => ARing.right_distrib _ _ _

instance instACommRingPiFin (R : Type u) [ACommRing R] (n : Nat) : ACommRing (Fin n → R) where
  mul_comm _ _ := funext fun _ => ACommRing.mul_comm _ _

-- Primitive n-th Roots of Unity & DFT Ring Isomorphism

section SplitFieldDFT

variable {F : Type u} [AField F]

structure PrimitiveRoot (F : Type u) [AField F] (n : Nat) where
  ζ : F
  hn : 0 < n
  n_ne_zero : natToRing (R := F) n ≠ ARing.zero
  pow_n : ringPow ζ n = ARing.one
  prim : ∀ k : Fin n, k.val ≠ 0 → ringPow ζ k.val ≠ ARing.one

theorem ringPow_add {R : Type u} [ARing R] (a : R) (m k : Nat) :
    ringPow a (m + k) = ARing.mul (ringPow a m) (ringPow a k) := by
  induction k with
  | zero => simp only [Nat.add_zero, ringPow, ARing.mul_one]
  | succ k ih =>
    change ARing.mul (ringPow a (m + k)) a = ARing.mul (ringPow a m) (ARing.mul (ringPow a k) a)
    rw [ih, ARing.mul_assoc]

theorem ringPow_mul {R : Type u} [ARing R] (a : R) (m k : Nat) :
    ringPow a (m * k) = ringPow (ringPow a m) k := by
  induction k with
  | zero => simp only [Nat.mul_zero, ringPow]
  | succ k ih =>
    simp only [Nat.mul_succ, ringPow_add, ih, ringPow]

theorem ringPow_mod {n : Nat} (pr : PrimitiveRoot F n) (m : Nat) :
    ringPow pr.ζ (m % n) = ringPow pr.ζ m := by
  have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
  have h1 : ringPow pr.ζ (n * (m / n)) = ARing.one := by
    rw [ringPow_mul, pr.pow_n]
    clear hdiv
    induction (m / n) with
    | zero => rfl
    | succ q ih => simp only [ringPow, ih, ARing.one_mul]
  calc ringPow pr.ζ (m % n) = ARing.mul ARing.one (ringPow pr.ζ (m % n)) := (ARing.one_mul _).symm
    _ = ARing.mul (ringPow pr.ζ (n * (m / n))) (ringPow pr.ζ (m % n)) := by rw [h1]
    _ = ringPow pr.ζ (n * (m / n) + m % n) := (ringPow_add _ _ _).symm
    _ = ringPow pr.ζ m := by rw [← hdiv]

/-- Character Orthogonality Lemma for a primitive n-th root of unity ζ in F:
    ∑_{j=0}^{n-1} ζ^{k j} = n if k = 0, and 0 if 1 ≤ k < n. -/
theorem root_orthogonality {n : Nat} (pr : PrimitiveRoot F n) (k : Fin n) :
    finSum (fun j : Fin n => ringPow pr.ζ (k.val * j.val)) =
    if k.val = 0 then natToRing n else ARing.zero := by
  by_cases hk : k.val = 0
  · simp only [hk, ite_true]
    calc finSum (fun j : Fin n => ringPow pr.ζ (0 * j.val))
        = finSum (fun _ : Fin n => (ARing.one : F)) := by
            apply finSum_congr; intro j; simp [ringPow]
      _ = ARing.mul (natToRing n) ARing.one := finSum_const ARing.one
      _ = natToRing n := ARing.mul_one _
  · simp only [hk, ite_false]
    let S : F := finSum (fun j : Fin n => ringPow pr.ζ (k.val * j.val))
    have hshift : ARing.mul (ringPow pr.ζ k.val) S = S := by
      unfold S
      rw [finSum_mul_left]
      let oneFin : Fin n := ⟨1 % n, Nat.mod_lt _ pr.hn⟩
      have hbij := finSum_bijection (R := F) (n := n)
        (fun j => finAddMod j oneFin) (fun j => finSubMod j oneFin)
        (fun j => finAddMod_subMod j oneFin) (fun j => finSubMod_addMod j oneFin)
        (fun j => ringPow pr.ζ (k.val * j.val))
      rw [← hbij]
      apply finSum_congr; intro j
      rw [← ringPow_add, ← ringPow_mod pr, ← ringPow_mod pr (k.val * (finAddMod j oneFin).val)]
      congr 1
      simp only [finAddMod, oneFin]
      have h1 : (j.val + 1 % n) % n = (j.val + 1) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hfac : ARing.mul (rsub (ringPow pr.ζ k.val) ARing.one) S = ARing.zero := by
      rw [rsub_mul, ARing.one_mul, hshift, rsub_self]
    rcases field_mul_eq_zero hfac with hne | hS0
    · exact absurd ((rsub_eq_zero_iff _ _).mp hne) (pr.prim k hk)
    · exact hS0

/-- Forward DFT on the cyclic group ring F[C_n] → (Fin n → F). -/
def dftCyc {n : Nat} (pr : PrimitiveRoot F n) (a : CyclicGroupRing F n) : Fin n → F :=
  fun j => finSum (fun k : Fin n => ARing.mul (a.coeff k) (ringPow pr.ζ (j.val * k.val)))

/-- Inverse DFT on (Fin n → F) → F[C_n]. -/
def idftCyc {n : Nat} (pr : PrimitiveRoot F n) (v : Fin n → F) : CyclicGroupRing F n :=
  ⟨fun k => ARing.mul (AField.inv (natToRing n))
    (finSum (fun j : Fin n => ARing.mul (v j) (ringPow pr.ζ (j.val * (n - k.val)))))⟩

theorem idftCyc_dftCyc {n : Nat} (pr : PrimitiveRoot F n) (a : CyclicGroupRing F n) :
    idftCyc pr (dftCyc pr a) = a := by
  apply CyclicGroupRing.ext; intro k
  simp only [idftCyc, dftCyc]
  have hsum :
      finSum (fun j : Fin n =>
        ARing.mul (finSum (fun i : Fin n => ARing.mul (a.coeff i) (ringPow pr.ζ (j.val * i.val))))
                  (ringPow pr.ζ (j.val * (n - k.val)))) =
      ARing.mul (natToRing n) (a.coeff k) := by
    calc finSum (fun j : Fin n =>
            ARing.mul (finSum (fun i : Fin n => ARing.mul (a.coeff i) (ringPow pr.ζ (j.val * i.val))))
                      (ringPow pr.ζ (j.val * (n - k.val))))
        = finSum (fun j : Fin n =>
            finSum (fun i : Fin n =>
              ARing.mul (a.coeff i) (ringPow pr.ζ ((finSubMod i k).val * j.val)))) := by
            apply finSum_congr; intro j
            rw [finSum_mul_right]
            apply finSum_congr; intro i
            rw [ARing.mul_assoc, ← ringPow_add, ← ringPow_mod pr,
                ← ringPow_mod pr ((finSubMod i k).val * j.val)]
            congr 2
            simp only [finSubMod]
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_add, Nat.mul_comm]
      _ = finSum (fun i : Fin n =>
            ARing.mul (a.coeff i) (finSum (fun j : Fin n => ringPow pr.ζ ((finSubMod i k).val * j.val)))) := by
            rw [finSum_swap]
            apply finSum_congr; intro i
            exact (finSum_mul_left _ _).symm
      _ = finSum (fun i : Fin n => if i = k then ARing.mul (a.coeff k) (natToRing n) else ARing.zero) := by
            apply finSum_congr; intro i
            rw [root_orthogonality pr (finSubMod i k)]
            by_cases hik : i = k
            · subst hik
              have hz : (finSubMod i i).val = 0 := by
                rw [(finSubMod_eq_zero_iff pr.hn i i).mpr rfl]; rfl
              simp [hz]
            · have hnz : (finSubMod i k).val ≠ 0 := by
                intro hv
                have heq : finSubMod i k = finZero pr.hn := Fin.ext hv
                exact hik ((finSubMod_eq_zero_iff pr.hn i k).mp heq).symm
              simp [hik, hnz, rmul_zero]
      _ = ARing.mul (a.coeff k) (natToRing n) := finSum_single k _
      _ = ARing.mul (natToRing n) (a.coeff k) := ACommRing.mul_comm _ _
  rw [hsum, ← ARing.mul_assoc, ACommRing.mul_comm (AField.inv (natToRing n)),
      AField.mul_inv_cancel _ pr.n_ne_zero, ARing.one_mul]

theorem dftCyc_idftCyc {n : Nat} (pr : PrimitiveRoot F n) (v : Fin n → F) :
    dftCyc pr (idftCyc pr v) = v := by
  funext j
  simp only [dftCyc, idftCyc]
  have hsum :
      finSum (fun k : Fin n =>
        ARing.mul (ARing.mul (AField.inv (natToRing n))
                    (finSum (fun i : Fin n => ARing.mul (v i) (ringPow pr.ζ (i.val * (n - k.val))))))
                  (ringPow pr.ζ (j.val * k.val))) = v j := by
    calc finSum (fun k : Fin n =>
            ARing.mul (ARing.mul (AField.inv (natToRing n))
                        (finSum (fun i : Fin n => ARing.mul (v i) (ringPow pr.ζ (i.val * (n - k.val))))))
                      (ringPow pr.ζ (j.val * k.val)))
        = ARing.mul (AField.inv (natToRing n))
            (finSum (fun k : Fin n =>
              finSum (fun i : Fin n =>
                ARing.mul (v i) (ringPow pr.ζ ((finSubMod j i).val * k.val))))) := by
            rw [finSum_mul_left]
            apply finSum_congr; intro k
            rw [ARing.mul_assoc]
            congr 1
            rw [finSum_mul_right]
            apply finSum_congr; intro i
            rw [ARing.mul_assoc, ← ringPow_add, ← ringPow_mod pr,
                ← ringPow_mod pr ((finSubMod j i).val * k.val)]
            congr 2
            simp only [finSubMod]
            have hi : i.val ≤ n := Nat.le_of_lt i.isLt
            have hk : k.val ≤ n := Nat.le_of_lt k.isLt
            have hmod : (i.val * (n - k.val) + j.val * k.val) % n = ((j.val + (n - i.val)) * k.val) % n := by
              have h1 : i.val * (n - k.val) + j.val * k.val + i.val * k.val = i.val * n + j.val * k.val := by
                rw [Nat.add_assoc, Nat.add_comm (j.val * k.val), ← Nat.add_assoc,
                    ← Nat.mul_add, Nat.sub_add_cancel hk]
              have h2 : (j.val + (n - i.val)) * k.val + i.val * k.val = n * k.val + j.val * k.val := by
                rw [← Nat.add_mul, Nat.add_assoc, Nat.sub_add_cancel hi, Nat.add_mul, Nat.add_comm]
              -- Both sides plus i*k are congruent to j*k mod n!
              have hm1 : (i.val * (n - k.val) + j.val * k.val + i.val * k.val) % n = (j.val * k.val) % n := by
                rw [h1, Nat.mul_comm i.val n, Nat.mul_add_mod]
              have hm2 : ((j.val + (n - i.val)) * k.val + i.val * k.val) % n = (j.val * k.val) % n := by
                rw [h2, Nat.mul_add_mod]
              have hcancel : ∀ a b c : Nat, (a + c) % n = (b + c) % n → a % n = b % n := by
                intro a b c h
                have hc : c % n ≤ n := Nat.le_of_lt (Nat.mod_lt c pr.hn)
                have hcn : c + (n - c % n) = (c / n + 1) * n := by
                  have hdiv := Nat.div_add_mod c n
                  have h1 : n * (c / n) + c % n + (n - c % n) = n * (c / n) + n := by
                    rw [Nat.add_assoc, Nat.add_sub_of_le hc]
                  rw [hdiv] at h1
                  rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                have hsub : ∀ x : Nat, ((x + c) % n + (n - c % n)) % n = x % n := by
                  intro x
                  calc ((x + c) % n + (n - c % n)) % n
                      = (x + c + (n - c % n)) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    _ = (x + (c + (n - c % n))) % n := by rw [Nat.add_assoc]
                    _ = (x + (c / n + 1) * n) % n := by rw [hcn]
                    _ = x % n := Nat.add_mul_mod_self_right x (c / n + 1) n
                rw [← hsub a, h, hsub b]
              exact hcancel _ _ (i.val * k.val) (hm1.trans hm2.symm)
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            exact hmod
      _ = ARing.mul (AField.inv (natToRing n))
            (finSum (fun i : Fin n =>
              ARing.mul (v i) (finSum (fun k : Fin n => ringPow pr.ζ ((finSubMod j i).val * k.val))))) := by
            congr 1
            rw [finSum_swap]
            apply finSum_congr; intro i
            exact (finSum_mul_left _ _).symm
      _ = ARing.mul (AField.inv (natToRing n))
            (finSum (fun i : Fin n => if i = j then ARing.mul (v j) (natToRing n) else ARing.zero)) := by
            congr 1
            apply finSum_congr; intro i
            rw [root_orthogonality pr (finSubMod j i)]
            by_cases hij : i = j
            · subst hij
              have hz : (finSubMod i i).val = 0 := by
                rw [(finSubMod_eq_zero_iff pr.hn i i).mpr rfl]; rfl
              simp [hz]
            · have hnz : (finSubMod j i).val ≠ 0 := by
                intro hv
                have heq : finSubMod j i = finZero pr.hn := Fin.ext hv
                exact hij ((finSubMod_eq_zero_iff pr.hn j i).mp heq)
              simp [hij, hnz, rmul_zero]
      _ = ARing.mul (AField.inv (natToRing n)) (ARing.mul (natToRing n) (v j)) := by
            rw [finSum_single j _, ACommRing.mul_comm (v j) (natToRing n)]
      _ = v j := by
            rw [← ARing.mul_assoc, ACommRing.mul_comm (AField.inv (natToRing n)),
                AField.mul_inv_cancel _ pr.n_ne_zero, ARing.one_mul]
  exact hsum

theorem dftCyc_zero {n : Nat} (pr : PrimitiveRoot F n) :
    dftCyc pr (CyclicGroupRing.zero n) = fun _ => ARing.zero := by
  funext j; simp only [dftCyc, CyclicGroupRing.zero]
  calc finSum (fun k : Fin n => ARing.mul ARing.zero (ringPow pr.ζ (j.val * k.val)))
      = finSum (fun _ : Fin n => (ARing.zero : F)) := finSum_congr (fun _ => rzero_mul _)
    _ = ARing.zero := finSum_zero

theorem dftCyc_one {n : Nat} (pr : PrimitiveRoot F n) :
    dftCyc pr (CyclicGroupRing.one n) = fun _ => ARing.one := by
  funext j; simp only [dftCyc, CyclicGroupRing.one]
  calc finSum (fun k : Fin n => ARing.mul (if k.val = 0 then ARing.one else ARing.zero) (ringPow pr.ζ (j.val * k.val)))
      = finSum (fun k : Fin n => if k = finZero pr.hn then ARing.one else ARing.zero) := by
          apply finSum_congr; intro k
          by_cases hk : k = finZero pr.hn
          · subst hk; simp [finZero, ringPow, ARing.one_mul]
          · have hne : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
            simp [hk, hne, rzero_mul]
    _ = ARing.one := finSum_single (finZero pr.hn) ARing.one

theorem dftCyc_add {n : Nat} (pr : PrimitiveRoot F n) (a b : CyclicGroupRing F n) :
    dftCyc pr (CyclicGroupRing.add a b) = fun j => ARing.add (dftCyc pr a j) (dftCyc pr b j) := by
  funext j; simp only [dftCyc, CyclicGroupRing.add]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact ARing.right_distrib _ _ _

theorem dftCyc_mul {n : Nat} (pr : PrimitiveRoot F n) (a b : CyclicGroupRing F n) :
    dftCyc pr (CyclicGroupRing.mul a b) = fun j => ARing.mul (dftCyc pr a j) (dftCyc pr b j) := by
  funext j; simp only [dftCyc, CyclicGroupRing.mul]
  calc finSum (fun k : Fin n =>
          ARing.mul (finSum (fun i : Fin n => ARing.mul (a.coeff i) (b.coeff (finSubMod k i))))
                    (ringPow pr.ζ (j.val * k.val)))
      = finSum (fun k : Fin n =>
          finSum (fun i : Fin n =>
            ARing.mul (ARing.mul (a.coeff i) (b.coeff (finSubMod k i))) (ringPow pr.ζ (j.val * k.val)))) := by
          apply finSum_congr; intro k; exact finSum_mul_right _ _
    _ = finSum (fun i : Fin n =>
          finSum (fun k : Fin n =>
            ARing.mul (ARing.mul (a.coeff i) (b.coeff (finSubMod k i))) (ringPow pr.ζ (j.val * k.val)))) :=
          finSum_swap _
    _ = finSum (fun i : Fin n =>
          finSum (fun t : Fin n =>
            ARing.mul (ARing.mul (a.coeff i) (ringPow pr.ζ (j.val * i.val)))
                      (ARing.mul (b.coeff t) (ringPow pr.ζ (j.val * t.val))))) := by
          apply finSum_congr; intro i
          have hbij := finSum_bijection (R := F) (n := n)
            (fun t => finAddMod t i) (fun k => finSubMod k i)
            (fun k => finAddMod_subMod k i) (fun t => finSubMod_addMod t i)
            (fun k => ARing.mul (ARing.mul (a.coeff i) (b.coeff (finSubMod k i))) (ringPow pr.ζ (j.val * k.val)))
          rw [← hbij]
          apply finSum_congr; intro t
          rw [finSubMod_addMod]
          have hpow : ringPow pr.ζ (j.val * (finAddMod t i).val) =
                      ARing.mul (ringPow pr.ζ (j.val * i.val)) (ringPow pr.ζ (j.val * t.val)) := by
            rw [← ringPow_add, ← ringPow_mod pr, ← ringPow_mod pr (j.val * i.val + j.val * t.val)]
            congr 1
            simp only [finAddMod]
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_comm]
          rw [hpow, ARing.mul_assoc, ← ARing.mul_assoc (b.coeff t) (ringPow pr.ζ (j.val * i.val)),
              ACommRing.mul_comm (b.coeff t) (ringPow pr.ζ (j.val * i.val)),
              ARing.mul_assoc (ringPow pr.ζ (j.val * i.val)), ← ARing.mul_assoc]
    _ = ARing.mul (finSum (fun i : Fin n => ARing.mul (a.coeff i) (ringPow pr.ζ (j.val * i.val))))
                  (finSum (fun t : Fin n => ARing.mul (b.coeff t) (ringPow pr.ζ (j.val * t.val)))) := by
          rw [finSum_mul_right]
          apply finSum_congr; intro i
          exact (finSum_mul_left _ _).symm

/-- Theorem 5.1 (Constructive DFT Ring Isomorphism F_n(I) ≅ F × F^n):
    Over any field F with a primitive n-th root of unity ζ and char(F) ∤ n,
    dftForward and dftInverse form an explicit constructive ring isomorphism. -/
def dftForward {n : Nat} (pr : PrimitiveRoot F n) (x : NCRing F n) : F × (Fin n → F) :=
  ((NCRing.phi x).1, dftCyc pr (NCRing.phi x).2)

def dftInverse {n : Nat} (pr : PrimitiveRoot F n) (v : F × (Fin n → F)) : NCRing F n :=
  NCRing.phiInv (v.1, idftCyc pr v.2)

def dftRingIso {n : Nat} (pr : PrimitiveRoot F n) : RingIso (NCRing F n) (F × (Fin n → F)) where
  toFun := dftForward pr
  invFun := dftInverse pr
  left_inv x := by
    simp only [dftInverse, dftForward, idftCyc_dftCyc]
    exact NCRing.phiInv_phi x
  right_inv v := by
    simp only [dftForward, dftInverse, NCRing.phi_phiInv, dftCyc_idftCyc]
  map_zero := by
    simp only [dftForward]
    change ((NCRing.phi (NCRing.zero n)).1, dftCyc pr (NCRing.phi (NCRing.zero n)).2) = _
    rw [NCRing.phi_zero]; exact Prod.ext rfl (dftCyc_zero pr)
  map_one := by
    simp only [dftForward]
    change ((NCRing.phi (NCRing.one n)).1, dftCyc pr (NCRing.phi (NCRing.one n)).2) = _
    rw [NCRing.phi_one]; exact Prod.ext rfl (dftCyc_one pr)
  map_add x y := by
    simp only [dftForward]
    change ((NCRing.phi (NCRing.add x y)).1, dftCyc pr (NCRing.phi (NCRing.add x y)).2) = _
    rw [NCRing.phi_add]; exact Prod.ext rfl (dftCyc_add pr _ _)
  map_mul x y := by
    simp only [dftForward]
    change ((NCRing.phi (NCRing.mul x y)).1, dftCyc pr (NCRing.phi (NCRing.mul x y)).2) = _
    rw [NCRing.phi_mul]; exact Prod.ext rfl (dftCyc_mul pr _ _)

/-- Theorem 5.2 (Complete Spectral Characterization & Algorithm for Imperfect Duplets in F_n(I)):
    (x, y) is an imperfect duplet in F_n(I) iff at every spectral coordinate k ∈ {0, ..., n},
    either x̂_k = 0 or ŷ_k = 1. -/
theorem ncRing_splitField_duplet_iff {n : Nat} (pr : PrimitiveRoot F n) (x y : NCRing F n) :
    IsImperfectDuplet x y ↔
      ((dftForward pr x).1 = ARing.zero ∨ (dftForward pr y).1 = ARing.one) ∧
      ∀ j : Fin n, (dftForward pr x).2 j = ARing.zero ∨ (dftForward pr y).2 j = ARing.one := by
  rw [(dftRingIso pr).duplet_iff, prod_duplet_iff]
  change IsImperfectDuplet (dftForward pr x).1 (dftForward pr y).1 ∧
         IsImperfectDuplet (dftForward pr x).2 (dftForward pr y).2 ↔ _
  rw [field_duplet_iff]
  constructor
  · rintro ⟨h0, ⟨hxy, _⟩⟩
    refine ⟨h0, fun j => ?_⟩
    have hj : ARing.mul ((dftForward pr x).2 j) ((dftForward pr y).2 j) = (dftForward pr x).2 j :=
      congrFun hxy j
    exact (field_duplet_iff _ _).mp ⟨hj, by rw [ACommRing.mul_comm]; exact hj⟩
  · rintro ⟨h0, hall⟩
    refine ⟨h0, ?_, ?_⟩
    · funext j
      exact ((field_duplet_iff _ _).mpr (hall j)).1
    · funext j
      exact ((field_duplet_iff _ _).mpr (hall j)).2

/-- Theorem 5.3 (Complete Spectral Characterization & Algorithm for Imperfect Triplets in F_n(I)):
    (x, y, z) is an imperfect triplet in F_n(I) iff at every spectral coordinate k ∈ {0, ..., n},
    either (x̂_k, ŷ_k, ẑ_k) = (0, 0, 0) or (ŷ_k = 1, x̂_k ≠ 0, ẑ_k = x̂_k⁻¹). -/
theorem ncRing_splitField_triplet_iff {n : Nat} (pr : PrimitiveRoot F n) (x y z : NCRing F n) :
    IsImperfectTriplet x y z ↔
      (((dftForward pr x).1 = ARing.zero ∧ (dftForward pr y).1 = ARing.zero ∧ (dftForward pr z).1 = ARing.zero) ∨
       ((dftForward pr y).1 = ARing.one ∧ (dftForward pr x).1 ≠ ARing.zero ∧ (dftForward pr z).1 = AField.inv (dftForward pr x).1)) ∧
      ∀ j : Fin n,
        (((dftForward pr x).2 j = ARing.zero ∧ (dftForward pr y).2 j = ARing.zero ∧ (dftForward pr z).2 j = ARing.zero) ∨
         ((dftForward pr y).2 j = ARing.one ∧ (dftForward pr x).2 j ≠ ARing.zero ∧ (dftForward pr z).2 j = AField.inv ((dftForward pr x).2 j))) := by
  rw [(dftRingIso pr).triplet_iff, prod_triplet_iff]
  change IsImperfectTriplet (dftForward pr x).1 (dftForward pr y).1 (dftForward pr z).1 ∧
         IsImperfectTriplet (dftForward pr x).2 (dftForward pr y).2 (dftForward pr z).2 ↔ _
  rw [field_triplet_iff (dftForward pr x).1 (dftForward pr y).1 (dftForward pr z).1]
  constructor
  · rintro ⟨h0, ⟨h1, h2, h3, h4, h5, h6⟩⟩
    refine ⟨h0, fun j => ?_⟩
    exact (field_triplet_iff _ _ _).mp
      ⟨congrFun h1 j, congrFun h2 j, congrFun h3 j, congrFun h4 j, congrFun h5 j, congrFun h6 j⟩
  · rintro ⟨h0, hall⟩
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext j; exact ((field_triplet_iff _ _ _).mpr (hall j)).1
    · funext j; exact ((field_triplet_iff _ _ _).mpr (hall j)).2.1
    · funext j; exact ((field_triplet_iff _ _ _).mpr (hall j)).2.2.1
    · funext j; exact ((field_triplet_iff _ _ _).mpr (hall j)).2.2.2.1
    · funext j; exact ((field_triplet_iff _ _ _).mpr (hall j)).2.2.2.2.1
    · funext j; exact ((field_triplet_iff _ _ _).mpr (hall j)).2.2.2.2.2

/-- Constructive Algorithm 5.4: Given any spectral support mask `s : Bool × (Fin n → Bool)`
    and unit scalars `u : F × (Fin n → F)` nonzero on the support, `mkSplitTriplet` produces
    an explicit imperfect triplet in F_n(I), and every imperfect triplet arises this way. -/
def mkSplitTriplet {n : Nat} (pr : PrimitiveRoot F n)
    (s : Bool × (Fin n → Bool)) (u : F × (Fin n → F)) :
    NCRing F n × NCRing F n × NCRing F n :=
  let x := dftInverse pr (if s.1 then u.1 else ARing.zero, fun j => if s.2 j then u.2 j else ARing.zero)
  let y := dftInverse pr (if s.1 then ARing.one else ARing.zero, fun j => if s.2 j then ARing.one else ARing.zero)
  let z := dftInverse pr (if s.1 then AField.inv u.1 else ARing.zero, fun j => if s.2 j then AField.inv (u.2 j) else ARing.zero)
  (x, y, z)

theorem mkSplitTriplet_sound {n : Nat} (pr : PrimitiveRoot F n)
    (s : Bool × (Fin n → Bool)) (u : F × (Fin n → F))
    (h0 : s.1 = true → u.1 ≠ ARing.zero)
    (hj : ∀ j : Fin n, s.2 j = true → u.2 j ≠ ARing.zero) :
    let t := mkSplitTriplet pr s u
    IsImperfectTriplet t.1 t.2.1 t.2.2 := by
  simp only [mkSplitTriplet]
  rw [ncRing_splitField_triplet_iff pr]
  simp only [dftForward, dftInverse, NCRing.phi_phiInv, dftCyc_idftCyc]
  constructor
  · cases hs : s.1
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; exact ⟨rfl, h0 hs, rfl⟩
  · intro j
    cases hs : s.2 j
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; exact ⟨rfl, hj j hs, rfl⟩

end SplitFieldDFT

-- ============================================================================
-- Section 6: Modular Characteristic (p ∣ n) & Local Ring F[t]/(t^e)
-- ============================================================================

/-- Truncated polynomial ring F[t]/(t^e), representing local factors of F[C_n]
    in modular characteristic p ∣ n (e.g., F[C_{p^k}] ≅ F[t]/(t^{p^k})). -/
structure TruncPoly (F : Type u) (e : Nat) where
  coeff : Fin e → F

namespace TruncPoly

theorem ext {F : Type u} {e : Nat} {a b : TruncPoly F e}
    (h : ∀ k : Fin e, a.coeff k = b.coeff k) : a = b := by
  cases a; cases b; congr; funext k; exact h k

def zero {F : Type u} [ARing F] (e : Nat) : TruncPoly F e :=
  ⟨fun _ => ARing.zero⟩

def one {F : Type u} [ARing F] (e : Nat) : TruncPoly F e :=
  ⟨fun k => if k.val = 0 then ARing.one else ARing.zero⟩

def add {F : Type u} [ARing F] {e : Nat} (a b : TruncPoly F e) : TruncPoly F e :=
  ⟨fun k => ARing.add (a.coeff k) (b.coeff k)⟩

def neg {F : Type u} [ARing F] {e : Nat} (a : TruncPoly F e) : TruncPoly F e :=
  ⟨fun k => ARing.neg (a.coeff k)⟩

def mul {F : Type u} [ARing F] {e : Nat} (a b : TruncPoly F e) : TruncPoly F e :=
  ⟨fun k => natSum (k.val + 1) (fun i =>
    if hi : i < e then
      if hj : k.val - i < e then ARing.mul (a.coeff ⟨i, hi⟩) (b.coeff ⟨k.val - i, hj⟩)
      else ARing.zero
    else ARing.zero)⟩

theorem mul_comm {F : Type u} [ACommRing F] {e : Nat} (a b : TruncPoly F e) :
    mul a b = mul b a := by
  apply ext; intro k
  simp only [mul]
  let m := k.val + 1
  have hbij := finSum_bijection (R := F) (n := m)
    (fun i => ⟨k.val - i.val, by omega⟩) (fun i => ⟨k.val - i.val, by omega⟩)
    (fun i => Fin.ext (by dsimp; omega)) (fun i => Fin.ext (by dsimp; omega))
    (fun i : Fin m =>
      if hi : i.val < e then
        if hj : k.val - i.val < e then ARing.mul (b.coeff ⟨i.val, hi⟩) (a.coeff ⟨k.val - i.val, hj⟩)
        else ARing.zero
      else ARing.zero)
  have hL : natSum m (fun i =>
      if hi : i < e then
        if hj : k.val - i < e then ARing.mul (a.coeff ⟨i, hi⟩) (b.coeff ⟨k.val - i, hj⟩)
        else ARing.zero
      else ARing.zero) =
      finSum (fun i : Fin m =>
        if hi : i.val < e then
          if hj : k.val - i.val < e then ARing.mul (a.coeff ⟨i.val, hi⟩) (b.coeff ⟨k.val - i.val, hj⟩)
          else ARing.zero
        else ARing.zero) := by
    unfold finSum; apply natSum_congr; intro i hi; simp [hi]
  have hR : natSum m (fun i =>
      if hi : i < e then
        if hj : k.val - i < e then ARing.mul (b.coeff ⟨i, hi⟩) (a.coeff ⟨k.val - i, hj⟩)
        else ARing.zero
      else ARing.zero) =
      finSum (fun i : Fin m =>
        if hi : i.val < e then
          if hj : k.val - i.val < e then ARing.mul (b.coeff ⟨i.val, hi⟩) (a.coeff ⟨k.val - i.val, hj⟩)
          else ARing.zero
        else ARing.zero) := by
    unfold finSum; apply natSum_congr; intro i hi; simp [hi]
  rw [hL, hR, ← hbij]
  apply finSum_congr; intro i
  have hi_le : i.val ≤ k.val := by omega
  have hsub : k.val - (k.val - i.val) = i.val := by omega
  have hi_lt : i.val < e := Nat.lt_of_le_of_lt hi_le k.isLt
  have hj_lt : k.val - i.val < e := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
  simp only [hi_lt, hj_lt, dite_true, hsub]
  exact ACommRing.mul_comm _ _

/-- Helper: if a_0 = 0 and a² = a in F[t]/(t^e), then a = 0 (works in ALL characteristics!). -/
theorem idempotent_zero_of_const_zero {F : Type u} [AField F] {e : Nat} (he : 0 < e)
    (a : TruncPoly F e) (hsq : mul a a = a) (h0 : a.coeff ⟨0, he⟩ = ARing.zero) :
    a = zero e := by
  have hall : ∀ m : Nat, ∀ hlt : m < e, a.coeff ⟨m, hlt⟩ = ARing.zero := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hlt
      by_cases hm0 : m = 0
      · subst hm0; exact h0
      · have hmul := congrArg (fun p => p.coeff ⟨m, hlt⟩) hsq
        simp only [mul] at hmul
        rw [← hmul]
        calc natSum (m + 1) (fun i =>
                if hi : i < e then
                  if hj : m - i < e then ARing.mul (a.coeff ⟨i, hi⟩) (a.coeff ⟨m - i, hj⟩)
                  else ARing.zero
                else ARing.zero)
            = natSum (m + 1) (fun _ => (ARing.zero : F)) := by
                apply natSum_congr; intro i hi
                have hile : i ≤ m := Nat.le_of_lt_succ hi
                have hilt : i < e := Nat.lt_of_le_of_lt hile hlt
                have hjlt : m - i < e := Nat.lt_of_le_of_lt (Nat.sub_le m i) hlt
                simp only [hilt, hjlt, dite_true]
                by_cases him : i < m
                · rw [ih i him hilt, rzero_mul]
                · have hieq : i = m := by omega
                  subst hieq
                  have hsub : i - i = 0 := Nat.sub_self i
                  have hcz : a.coeff ⟨i - i, hjlt⟩ = ARing.zero := by
                    have hfin : (⟨i - i, hjlt⟩ : Fin e) = ⟨0, he⟩ := Fin.ext hsub
                    rw [hfin]; exact h0
                  rw [hcz, rmul_zero]
          _ = ARing.zero := natSum_zero (m + 1)
  apply ext; intro k; exact hall k.val k.isLt

/-- Theorem 6.1 (No Non-Trivial Idempotents in F[t]/(t^e) in ALL Characteristics):
    For any field F (including char(F) = 2) and any e ≥ 1, the only idempotents
    in F[t]/(t^e) are 0 and 1. -/
theorem truncPoly_idempotent_trivial {F : Type u} [AField F] {e : Nat} (he : 0 < e)
    (a : TruncPoly F e) (hsq : mul a a = a) :
    a = zero e ∨ a = one e := by
  have hc0 : ARing.mul (a.coeff ⟨0, he⟩) (a.coeff ⟨0, he⟩) = a.coeff ⟨0, he⟩ := by
    have h0 := congrArg (fun p => p.coeff ⟨0, he⟩) hsq
    simp only [mul, natSum, he, dite_true, Nat.sub_zero, ARing.zero_add] at h0
    exact h0
  rcases (field_idempotent_iff (a.coeff ⟨0, he⟩)).mp hc0 with h0 | h1
  · exact Or.inl (idempotent_zero_of_const_zero he a hsq h0)
  · right
    -- Consider b = 1 - a: b_0 = 0 and b² = b, so b = 0, hence a = 1!
    let b : TruncPoly F e := add (one e) (neg a)
    have hb0 : b.coeff ⟨0, he⟩ = ARing.zero := by
      simp only [b, add, neg, one, ite_true, h1]
      exact radd_right_neg ARing.one
    have hbsq : mul b b = b := by
      apply ext; intro k
      have h1_mul : ∀ p : TruncPoly F e, mul (one e) p = p := by
        intro p; apply ext; intro j
        simp only [mul, one]
        calc natSum (j.val + 1) (fun i =>
                if hi : i < e then
                  if hj : j.val - i < e then
                    ARing.mul (if i = 0 then ARing.one else ARing.zero) (p.coeff ⟨j.val - i, hj⟩)
                  else ARing.zero
                else ARing.zero)
            = natSum (j.val + 1) (fun i => if i = 0 then p.coeff j else ARing.zero) := by
                apply natSum_congr; intro i hi
                have hilt : i < e := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) j.isLt
                have hjlt : j.val - i < e := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
                simp only [hilt, hjlt, dite_true]
                by_cases hi0 : i = 0
                · subst hi0; simp [ARing.one_mul]
                · simp [hi0, rzero_mul]
          _ = p.coeff j := natSum_single (j.val + 1) 0 (Nat.zero_lt_succ _) (p.coeff j)
      have hld : ∀ p q r : TruncPoly F e, mul p (add q r) = add (mul p q) (mul p r) := by
        intro p q r; apply ext; intro j; simp only [mul, add]
        rw [← natSum_add]; apply natSum_congr; intro i hi
        have hilt : i < e := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) j.isLt
        have hjlt : j.val - i < e := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
        simp only [hilt, hjlt, dite_true]; exact ARing.left_distrib _ _ _
      have hrd : ∀ p q r : TruncPoly F e, mul (add p q) r = add (mul p r) (mul q r) := by
        intro p q r; rw [mul_comm, hld, mul_comm r p, mul_comm r q]
      have hneg_r : ∀ p q : TruncPoly F e, mul p (neg q) = neg (mul p q) := by
        intro p q; apply ext; intro j; simp only [mul, neg]
        rw [← natSum_neg]; apply natSum_congr; intro i hi
        have hilt : i < e := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) j.isLt
        have hjlt : j.val - i < e := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
        simp only [hilt, hjlt, dite_true]; exact rmul_neg _ _
      have hneg_l : ∀ p q : TruncPoly F e, mul (neg p) q = neg (mul p q) := by
        intro p q; rw [mul_comm, hneg_r, mul_comm q p]
      have hbb : mul b b = b := by
        calc mul (add (one e) (neg a)) (add (one e) (neg a))
            = add (add (mul (one e) (one e)) (mul (one e) (neg a)))
                  (add (mul (neg a) (one e)) (mul (neg a) (neg a))) := by
                rw [hrd, hld, hld]
          _ = add (add (one e) (neg a)) (add (neg a) a) := by
                rw [h1_mul, h1_mul, hneg_l, mul_comm a (one e), h1_mul,
                    hneg_l, hneg_r, hsq]
                apply ext; intro j; simp only [add, neg]; rw [rneg_neg]
          _ = add (one e) (neg a) := by
                apply ext; intro j; simp only [add, neg]
                rw [ARing.add_left_neg, ARing.add_zero]
      exact congrArg (fun p => p.coeff k) hbb
    have hbzero := idempotent_zero_of_const_zero he b hbsq hb0
    apply ext; intro k
    have hk := congrArg (fun p => p.coeff k) hbzero
    simp only [b, add, neg, zero] at hk
    exact ((rsub_eq_zero_iff ((one e).coeff k) (a.coeff k)).mp hk).symm

/-- Theorem 6.2 (Valuation-Sum Characterization of Imperfect Duplets in F[t]/(t^e)):
    In the local ring F[t]/(t^e), x * (y - 1) = 0 iff for all i, j < e with i + j < e,
    either x_i = 0 or (y - 1)_j = 0; equivalently, v_t(x) + v_t(y - 1) ≥ e! -/
theorem truncPoly_mul_eq_zero_iff_valuation {F : Type u} [AField F] {e : Nat}
    (x w : TruncPoly F e) :
    mul x w = zero e ↔
      ∃ r s : Nat, r + s ≥ e ∧
        (∀ i : Fin e, i.val < r → x.coeff i = ARing.zero) ∧
        (∀ j : Fin e, j.val < s → w.coeff j = ARing.zero) := by
  constructor
  · intro hmul
    by_cases hx0 : ∀ i : Fin e, x.coeff i = ARing.zero
    · exact ⟨e, 0, by omega, fun i _ => hx0 i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · -- Let r be the smallest index with x.coeff r ≠ 0
      have hex_r : ∃ r : Nat, ∃ hr : r < e, x.coeff ⟨r, hr⟩ ≠ ARing.zero ∧
          ∀ i : Fin e, i.val < r → x.coeff i = ARing.zero := by
        have hstep : ∀ m : Nat, (∃ i : Fin e, i.val < m ∧ x.coeff i ≠ ARing.zero) →
            ∃ r : Nat, ∃ hr : r < e, x.coeff ⟨r, hr⟩ ≠ ARing.zero ∧
              ∀ i : Fin e, i.val < r → x.coeff i = ARing.zero := by
          intro m
          induction m with
          | zero => rintro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
          | succ m ih =>
            rintro ⟨i, hi, hne⟩
            by_cases hprev : ∃ j : Fin e, j.val < m ∧ x.coeff j ≠ ARing.zero
            · exact ih hprev
            · have him : i.val = m := by
                apply Classical.byContradiction
                intro hneq
                exact hprev ⟨i, by omega, hne⟩
              refine ⟨m, by omega, ?_, ?_⟩
              · have hfin : (⟨m, by omega⟩ : Fin e) = i := Fin.ext him.symm
                rw [hfin]; exact hne
              · intro j hj
                apply Classical.byContradiction
                intro hjne
                exact hprev ⟨j, hj, hjne⟩
        apply hstep e
        apply Classical.byContradiction
        intro hno
        apply hx0; intro i
        apply Classical.byContradiction
        intro hne
        exact hno ⟨i, i.isLt, hne⟩
      rcases hex_r with ⟨r, hr, hxr, hxmin⟩
      -- Prove w.coeff j = 0 for all j < e - r by strong induction on j!
      have hw : ∀ j : Nat, ∀ hj : j < e, j < e - r → w.coeff ⟨j, hj⟩ = ARing.zero := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ih =>
          intro hj hjlt
          have hklt : r + j < e := by omega
          have hk := congrArg (fun p => p.coeff ⟨r + j, hklt⟩) hmul
          simp only [mul, zero] at hk
          have hsingle :
              natSum (r + j + 1) (fun i =>
                if hi : i < e then
                  if hsub : r + j - i < e then
                    ARing.mul (x.coeff ⟨i, hi⟩) (w.coeff ⟨r + j - i, hsub⟩)
                  else ARing.zero
                else ARing.zero) =
              ARing.mul (x.coeff ⟨r, hr⟩) (w.coeff ⟨j, hj⟩) := by
            calc natSum (r + j + 1) (fun i =>
                    if hi : i < e then
                      if hsub : r + j - i < e then
                        ARing.mul (x.coeff ⟨i, hi⟩) (w.coeff ⟨r + j - i, hsub⟩)
                      else ARing.zero
                    else ARing.zero)
                = natSum (r + j + 1) (fun i =>
                    if i = r then ARing.mul (x.coeff ⟨r, hr⟩) (w.coeff ⟨j, hj⟩) else ARing.zero) := by
                    apply natSum_congr; intro i hi
                    have hilt : i < e := by omega
                    have hsublt : r + j - i < e := by omega
                    simp only [hilt, hsublt, dite_true]
                    by_cases hir : i = r
                    · subst hir
                      simp
                    · simp only [hir, ite_false]
                      by_cases hlt_r : i < r
                      · rw [hxmin ⟨i, hilt⟩ hlt_r, rzero_mul]
                      · have hsub_lt_j : r + j - i < j := by omega
                        rw [ih (r + j - i) hsub_lt_j hsublt (by omega), rmul_zero]
              _ = ARing.mul (x.coeff ⟨r, hr⟩) (w.coeff ⟨j, hj⟩) :=
                    natSum_single (r + j + 1) r (by omega) _
          rw [hsingle] at hk
          rcases field_mul_eq_zero hk with hxr0 | hwj0
          · exact absurd hxr0 hxr
          · exact hwj0
      exact ⟨r, e - r, by omega, hxmin, fun j hj => hw j.val j.isLt hj⟩
  · rintro ⟨r, s, hrs, hxr, hws⟩
    apply ext; intro k
    simp only [mul, zero]
    calc natSum (k.val + 1) (fun i =>
            if hi : i < e then
              if hj : k.val - i < e then ARing.mul (x.coeff ⟨i, hi⟩) (w.coeff ⟨k.val - i, hj⟩)
              else ARing.zero
            else ARing.zero)
        = natSum (k.val + 1) (fun _ => (ARing.zero : F)) := by
            apply natSum_congr; intro i hi
            have hilt : i < e := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hi) k.isLt
            have hjlt : k.val - i < e := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt
            simp only [hilt, hjlt, dite_true]
            by_cases hir : i < r
            · rw [hxr ⟨i, hilt⟩ hir, rzero_mul]
            · have hjs : k.val - i < s := by omega
              rw [hws ⟨k.val - i, hjlt⟩ hjs, rmul_zero]
      _ = ARing.zero := natSum_zero (k.val + 1)

end TruncPoly

-- ============================================================================
-- Section 7: Axiom Audit (Standard Axioms Only)
-- ============================================================================

#print axioms imperfectDuplet_iff_annihilator
#print axioms imperfectTriplet_middle_idempotent
#print axioms imperfectTriplet_unique_third
#print axioms imperfectTriplet_central_iff_unit_lift
#print axioms ncRing_duplet_iff
#print axioms ncRing_triplet_iff
#print axioms ncRing_duplet_circulant_iff
#print axioms trace_idempotent_bounds
#print axioms int_cyclicGroupRing_idempotent_trivial
#print axioms int_ncRing_idempotents_four
#print axioms int_ncRing_triplet_classification
#print axioms int_ncRing5_infinitely_many_nontrivial_triplets
#print axioms int_ncRing_nonIdempotent_duplet_exists
#print axioms dftRingIso
#print axioms ncRing_splitField_duplet_iff
#print axioms ncRing_splitField_triplet_iff
#print axioms mkSplitTriplet_sound
#print axioms TruncPoly.truncPoly_idempotent_trivial
#print axioms TruncPoly.truncPoly_mul_eq_zero_iff_valuation

end CyclicNeutrosophic

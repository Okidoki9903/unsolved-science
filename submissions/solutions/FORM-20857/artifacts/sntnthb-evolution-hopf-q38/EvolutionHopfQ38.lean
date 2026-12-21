/-
Complete Negative Resolution of Question 38 (q:hopf) from:
  I. Kaygorodov, C. Martin Gonzalez, and A. Viruel,
  "Evolution algebras: a survey of results and a list of open problems",
  arXiv:2610.22248 (October 2026).

Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports,
zero custom axioms, complete machine-checked proofs).
-/

namespace EvolutionHopfQ38

/-! ## 1. Algebraic Foundations (from first principles) -/

class KField (K : Type) where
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
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one

namespace KField

variable {K : Type} [KField K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : K) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, neg_add, zero_add, ← add_assoc, neg_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : b = neg a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem neg_zero : neg (zero : K) = zero := by
  symm; exact neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : K) : neg (neg a) = a := by
  symm; exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_rev (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  symm; apply neg_eq_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
      = add (add a (neg a)) (add b (neg b)) := by
          rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a) b, ← add_assoc]
    _ = add zero zero := by rw [add_neg, add_neg]
    _ = zero := zero_add zero

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem inv_mul (a : K) (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv a ha]

theorem mul_eq_zero {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha : a = zero
  · exact Or.inl ha
  · right
    calc b = mul one b := (one_mul b).symm
      _ = mul (mul (inv a) a) b := by rw [inv_mul a ha]
      _ = mul (inv a) (mul a b) := mul_assoc _ _ _
      _ = mul (inv a) zero := by rw [h]
      _ = zero := mul_zero _

theorem sub_self (a : K) : sub a a = zero := add_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  unfold sub at h1
  rw [add_assoc, neg_add, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : K} (h : a = b) : sub a b = zero := by
  rw [h]; exact sub_self b

theorem sub_ne_zero_of_ne {a b : K} (h : a ≠ b) : sub a b ≠ zero := by
  intro h0; exact h (eq_of_sub_eq_zero h0)

theorem idempotent_dichotomy {a : K} (h : mul a a = a) : a = zero ∨ a = one := by
  have h1 : mul a (sub a one) = zero := by
    unfold sub
    rw [left_distrib, h, mul_neg, mul_one, add_neg]
  cases mul_eq_zero h1 with
  | inl ha => exact Or.inl ha
  | inr h2 => exact Or.inr (eq_of_sub_eq_zero h2)

theorem mul_left_cancel {a b c : K} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  calc b = mul one b := (one_mul b).symm
    _ = mul (mul (inv a) a) b := by rw [inv_mul a ha]
    _ = mul (inv a) (mul a b) := mul_assoc _ _ _
    _ = mul (inv a) (mul a c) := by rw [h]
    _ = mul (mul (inv a) a) c := (mul_assoc _ _ _).symm
    _ = mul one c := by rw [inv_mul a ha]
    _ = c := one_mul c

end KField

/-- Commutative associative K-algebra (not necessarily unital). -/
class CommAssocAlg (K : Type) [KField K] (X : Type) where
  zero : X
  add : X → X → X
  neg : X → X
  mul : X → X → X
  smul : K → X → X
  add_assoc : ∀ x y z : X, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : X, add x y = add y x
  zero_add : ∀ x : X, add zero x = x
  add_neg : ∀ x : X, add x (neg x) = zero
  mul_assoc : ∀ x y z : X, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y : X, mul x y = mul y x
  left_distrib : ∀ x y z : X, mul x (add y z) = add (mul x y) (mul x z)
  smul_add : ∀ c : K, ∀ x y : X, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d : K, ∀ x : X, smul (KField.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d : K, ∀ x : X, smul (KField.mul c d) x = smul c (smul d x)
  one_smul : ∀ x : X, smul KField.one x = x
  smul_mul_left : ∀ c : K, ∀ x y : X, mul (smul c x) y = smul c (mul x y)

/-- Unital commutative associative K-algebra. -/
class UnitalCommAssocAlg (K : Type) [KField K] (H : Type) extends CommAssocAlg K H where
  one : H
  one_mul : ∀ x : H, mul one x = x

/-- Commutative associative K-algebra with K-linear involution *. -/
class InvolutionAlg (K : Type) [KField K] (X : Type) extends CommAssocAlg K X where
  star : X → X
  star_add : ∀ x y : X, star (add x y) = add (star x) (star y)
  star_smul : ∀ c : K, ∀ x : X, star (smul c x) = smul c (star x)
  star_mul : ∀ x y : X, star (mul x y) = mul (star x) (star y)
  star_star : ∀ x : X, star (star x) = x

section AlgOps

variable {K : Type} [KField K] {X : Type} [CommAssocAlg K X]

def aZero : X := CommAssocAlg.zero (K := K)
def aAdd (x y : X) : X := CommAssocAlg.add (K := K) x y
def aNeg (x : X) : X := CommAssocAlg.neg (K := K) x
def aSub (x y : X) : X := aAdd (K := K) x (aNeg (K := K) y)
def aMul (x y : X) : X := CommAssocAlg.mul (K := K) x y
def aSmul (c : K) (x : X) : X := CommAssocAlg.smul (K := K) c x

theorem aAdd_assoc (x y z : X) : aAdd (K := K) (aAdd (K := K) x y) z = aAdd (K := K) x (aAdd (K := K) y z) :=
  CommAssocAlg.add_assoc (K := K) x y z

theorem aAdd_comm (x y : X) : aAdd (K := K) x y = aAdd (K := K) y x :=
  CommAssocAlg.add_comm (K := K) x y

theorem aZero_add (x : X) : aAdd (K := K) (aZero (K := K)) x = x :=
  CommAssocAlg.zero_add (K := K) x

theorem aAdd_neg (x : X) : aAdd (K := K) x (aNeg (K := K) x) = aZero (K := K) :=
  CommAssocAlg.add_neg (K := K) x

theorem aMul_assoc (x y z : X) : aMul (K := K) (aMul (K := K) x y) z = aMul (K := K) x (aMul (K := K) y z) :=
  CommAssocAlg.mul_assoc (K := K) x y z

theorem aMul_comm (x y : X) : aMul (K := K) x y = aMul (K := K) y x :=
  CommAssocAlg.mul_comm (K := K) x y

theorem aLeft_distrib (x y z : X) : aMul (K := K) x (aAdd (K := K) y z) = aAdd (K := K) (aMul (K := K) x y) (aMul (K := K) x z) :=
  CommAssocAlg.left_distrib (K := K) x y z

theorem aSmul_add (c : K) (x y : X) : aSmul c (aAdd (K := K) x y) = aAdd (K := K) (aSmul c x) (aSmul c y) :=
  CommAssocAlg.smul_add c x y

theorem aAdd_smul (c d : K) (x : X) : aSmul (KField.add c d) x = aAdd (K := K) (aSmul c x) (aSmul d x) :=
  CommAssocAlg.add_smul c d x

theorem aMul_smul (c d : K) (x : X) : aSmul (KField.mul c d) x = aSmul c (aSmul d x) :=
  CommAssocAlg.mul_smul c d x

theorem aOne_smul (x : X) : aSmul (KField.one (K := K)) x = x :=
  CommAssocAlg.one_smul x

theorem aSmul_mul_left (c : K) (x y : X) : aMul (K := K) (aSmul c x) y = aSmul c (aMul (K := K) x y) :=
  CommAssocAlg.smul_mul_left c x y

theorem aAdd_zero (x : X) : aAdd (K := K) x (aZero (K := K)) = x := by
  rw [aAdd_comm, aZero_add]

theorem aNeg_add (x : X) : aAdd (K := K) (aNeg (K := K) x) x = aZero (K := K) := by
  rw [aAdd_comm, aAdd_neg]

theorem aAdd_left_cancel {x y z : X} (h : aAdd (K := K) x y = aAdd (K := K) x z) : y = z := by
  have h1 := congrArg (aAdd (K := K) (aNeg (K := K) x)) h
  rw [← aAdd_assoc, aNeg_add, aZero_add, ← aAdd_assoc, aNeg_add, aZero_add] at h1
  exact h1

theorem aAdd_right_cancel {x y z : X} (h : aAdd (K := K) x z = aAdd (K := K) y z) : x = y := by
  rw [aAdd_comm x z, aAdd_comm y z] at h
  exact aAdd_left_cancel (K := K) h

theorem aRight_distrib (x y z : X) : aMul (K := K) (aAdd (K := K) x y) z = aAdd (K := K) (aMul (K := K) x z) (aMul (K := K) y z) := by
  rw [aMul_comm, aLeft_distrib, aMul_comm z x, aMul_comm z y]

theorem aSmul_mul_right (c : K) (x y : X) : aMul (K := K) x (aSmul c y) = aSmul c (aMul (K := K) x y) := by
  rw [aMul_comm, aSmul_mul_left, aMul_comm]

theorem aNeg_eq_of_add_eq_zero {x y : X} (h : aAdd (K := K) x y = aZero (K := K)) : y = aNeg (K := K) x := by
  apply aAdd_left_cancel (K := K) (x := x); rw [h, aAdd_neg]

theorem aNeg_zero : aNeg (K := K) (aZero (K := K) (X := X)) = aZero (K := K) := by
  symm; exact aNeg_eq_of_add_eq_zero (K := K) (aZero_add _)

theorem aNeg_neg (x : X) : aNeg (K := K) (aNeg (K := K) x) = x := by
  symm; exact aNeg_eq_of_add_eq_zero (K := K) (aNeg_add (K := K) x)

theorem aNeg_add_rev (x y : X) : aNeg (K := K) (aAdd (K := K) x y) = aAdd (K := K) (aNeg (K := K) x) (aNeg (K := K) y) := by
  symm; apply aNeg_eq_of_add_eq_zero (K := K)
  calc aAdd (K := K) (aAdd (K := K) x y) (aAdd (K := K) (aNeg (K := K) x) (aNeg (K := K) y))
      = aAdd (K := K) (aAdd (K := K) x (aNeg (K := K) x)) (aAdd (K := K) y (aNeg (K := K) y)) := by
          rw [aAdd_assoc, ← aAdd_assoc y (aNeg (K := K) x), aAdd_comm y (aNeg (K := K) x),
              aAdd_assoc (aNeg (K := K) x) y, ← aAdd_assoc]
    _ = aAdd (K := K) (aZero (K := K)) (aZero (K := K)) := by rw [aAdd_neg, aAdd_neg]
    _ = aZero (K := K) := aZero_add _

theorem aMul_zero (x : X) : aMul (K := K) x (aZero (K := K)) = aZero (K := K) := by
  have h : aAdd (K := K) (aMul (K := K) x (aZero (K := K))) (aMul (K := K) x (aZero (K := K)))
      = aAdd (K := K) (aMul (K := K) x (aZero (K := K))) (aZero (K := K)) := by
    rw [← aLeft_distrib, aZero_add, aAdd_zero]
  exact aAdd_left_cancel (K := K) h

theorem aZero_mul (x : X) : aMul (K := K) (aZero (K := K)) x = aZero (K := K) := by
  rw [aMul_comm, aMul_zero]

theorem aMul_neg (x y : X) : aMul (K := K) x (aNeg (K := K) y) = aNeg (K := K) (aMul (K := K) x y) := by
  apply aNeg_eq_of_add_eq_zero (K := K)
  rw [← aLeft_distrib, aAdd_neg, aMul_zero]

theorem aNeg_mul (x y : X) : aMul (K := K) (aNeg (K := K) x) y = aNeg (K := K) (aMul (K := K) x y) := by
  rw [aMul_comm, aMul_neg, aMul_comm]

theorem aZero_smul (x : X) : aSmul (KField.zero (K := K)) x = aZero (K := K) := by
  have h : aAdd (K := K) (aSmul (KField.zero (K := K)) x) (aSmul (KField.zero (K := K)) x)
      = aAdd (K := K) (aSmul (KField.zero (K := K)) x) (aZero (K := K)) := by
    rw [← aAdd_smul, KField.zero_add, aAdd_zero]
  exact aAdd_left_cancel (K := K) h

theorem aSmul_zero (c : K) : aSmul c (aZero (K := K) (X := X)) = aZero (K := K) := by
  have h : aAdd (K := K) (aSmul c (aZero (K := K) (X := X))) (aSmul c (aZero (K := K)))
      = aAdd (K := K) (aSmul c (aZero (K := K))) (aZero (K := K)) := by
    rw [← aSmul_add, aZero_add, aAdd_zero]
  exact aAdd_left_cancel (K := K) h

theorem aNeg_smul (c : K) (x : X) : aSmul (KField.neg c) x = aNeg (K := K) (aSmul c x) := by
  apply aNeg_eq_of_add_eq_zero (K := K)
  rw [← aAdd_smul, KField.add_neg, aZero_smul]

theorem aSmul_neg (c : K) (x : X) : aSmul c (aNeg (K := K) x) = aNeg (K := K) (aSmul c x) := by
  apply aNeg_eq_of_add_eq_zero (K := K)
  rw [← aSmul_add, aAdd_neg, aSmul_zero]

theorem aSmul_eq_zero_imp {c : K} {x : X} (hc : c ≠ KField.zero) (h : aSmul c x = aZero (K := K)) :
    x = aZero (K := K) := by
  calc x = aSmul (KField.one (K := K)) x := (aOne_smul x).symm
    _ = aSmul (KField.mul (KField.inv c) c) x := by rw [KField.inv_mul c hc]
    _ = aSmul (KField.inv c) (aSmul c x) := aMul_smul _ _ _
    _ = aSmul (KField.inv c) (aZero (K := K)) := by rw [h]
    _ = aZero (K := K) := aSmul_zero _

theorem aEq_of_sub_eq_zero {x y : X} (h : aSub (K := K) x y = aZero (K := K)) : x = y := by
  have h1 := congrArg (fun z => aAdd (K := K) z y) h
  unfold aSub at h1
  rw [aAdd_assoc, aNeg_add, aAdd_zero, aZero_add] at h1
  exact h1

theorem aSub_self (x : X) : aSub (K := K) x x = aZero (K := K) := aAdd_neg (K := K) x

theorem aSub_smul (c d : K) (x : X) : aSmul (KField.sub c d) x = aSub (K := K) (aSmul c x) (aSmul d x) := by
  unfold KField.sub aSub
  rw [aAdd_smul, aNeg_smul]

theorem aAdd_swap3 (a b c : X) :
    aAdd (K := K) (aAdd (K := K) a b) c = aAdd (K := K) (aAdd (K := K) c b) a := by
  calc aAdd (K := K) (aAdd (K := K) a b) c
      = aAdd (K := K) c (aAdd (K := K) a b) := aAdd_comm _ _
    _ = aAdd (K := K) c (aAdd (K := K) b a) := by rw [aAdd_comm a b]
    _ = aAdd (K := K) (aAdd (K := K) c b) a := (aAdd_assoc _ _ _).symm

theorem aAdd_acbd (a b c d : X) :
    aAdd (K := K) (aAdd (K := K) a b) (aAdd (K := K) c d) =
      aAdd (K := K) (aAdd (K := K) a c) (aAdd (K := K) b d) := by
  calc aAdd (K := K) (aAdd (K := K) a b) (aAdd (K := K) c d)
      = aAdd (K := K) a (aAdd (K := K) b (aAdd (K := K) c d)) := aAdd_assoc _ _ _
    _ = aAdd (K := K) a (aAdd (K := K) (aAdd (K := K) b c) d) := by rw [aAdd_assoc]
    _ = aAdd (K := K) a (aAdd (K := K) (aAdd (K := K) c b) d) := by rw [aAdd_comm b c]
    _ = aAdd (K := K) a (aAdd (K := K) c (aAdd (K := K) b d)) := by rw [aAdd_assoc]
    _ = aAdd (K := K) (aAdd (K := K) a c) (aAdd (K := K) b d) := (aAdd_assoc _ _ _).symm

theorem aAdd_adbc (a b c d : X) :
    aAdd (K := K) (aAdd (K := K) a b) (aAdd (K := K) c d) =
      aAdd (K := K) (aAdd (K := K) a d) (aAdd (K := K) b c) := by
  rw [aAdd_comm c d, aAdd_acbd]

end AlgOps

section StarOps

variable {K : Type} [KField K] {X : Type} [InvolutionAlg K X]

theorem aStar_add (x y : X) :
    InvolutionAlg.star (K := K) (aAdd (K := K) x y) =
      aAdd (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) y) :=
  InvolutionAlg.star_add (K := K) x y

theorem aStar_smul (c : K) (x : X) :
    InvolutionAlg.star (K := K) (aSmul c x) = aSmul c (InvolutionAlg.star (K := K) x) :=
  InvolutionAlg.star_smul (K := K) c x

theorem aStar_mul (x y : X) :
    InvolutionAlg.star (K := K) (aMul (K := K) x y) =
      aMul (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) y) :=
  InvolutionAlg.star_mul (K := K) x y

theorem aStar_star (x : X) :
    InvolutionAlg.star (K := K) (InvolutionAlg.star (K := K) x) = x :=
  InvolutionAlg.star_star (K := K) x

end StarOps

theorem UnitalCommAssocAlg.mul_one {K : Type} [KField K] {H : Type} [UnitalCommAssocAlg K H]
    (x : H) : aMul (K := K) x (UnitalCommAssocAlg.one (K := K)) = x := by
  rw [aMul_comm]; exact UnitalCommAssocAlg.one_mul (K := K) x

theorem InvolutionAlg.star_zero {K : Type} [KField K] {X : Type} [InvolutionAlg K X] :
    InvolutionAlg.star (K := K) (aZero (K := K) (X := X)) = aZero (K := K) := by
  have h := InvolutionAlg.star_smul (K := K) (X := X) KField.zero (aZero (K := K))
  change InvolutionAlg.star (K := K) (aSmul (KField.zero (K := K)) (aZero (K := K) (X := X))) =
    aSmul (KField.zero (K := K)) (InvolutionAlg.star (K := K) (aZero (K := K) (X := X))) at h
  rw [aZero_smul, aZero_smul] at h
  exact h

theorem InvolutionAlg.star_neg {K : Type} [KField K] {X : Type} [InvolutionAlg K X] (x : X) :
    InvolutionAlg.star (K := K) (aNeg (K := K) x) =
      aNeg (K := K) (InvolutionAlg.star (K := K) x) := by
  apply aNeg_eq_of_add_eq_zero (K := K)
  have h := InvolutionAlg.star_add (K := K) x (aNeg (K := K) x)
  change InvolutionAlg.star (K := K) (aAdd (K := K) x (aNeg (K := K) x)) =
    aAdd (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) (aNeg (K := K) x)) at h
  rw [← h, aAdd_neg, InvolutionAlg.star_zero]

/-- Ground field K as a unital commutative associative K-algebra. -/
instance KField.instUnitalCommAssocAlg (K : Type) [KField K] : UnitalCommAssocAlg K K where
  zero := KField.zero
  one := KField.one
  add := KField.add
  neg := KField.neg
  mul := KField.mul
  smul := KField.mul
  add_assoc := KField.add_assoc
  add_comm := KField.add_comm
  zero_add := KField.zero_add
  add_neg := KField.add_neg
  mul_assoc := KField.mul_assoc
  mul_comm := KField.mul_comm
  one_mul := KField.one_mul
  left_distrib := KField.left_distrib
  smul_add := KField.left_distrib
  add_smul := KField.right_distrib
  mul_smul := KField.mul_assoc
  one_smul := KField.one_mul
  smul_mul_left := KField.mul_assoc

/-- K-algebra homomorphism (not necessarily unital). -/
structure KAlgHom (K : Type) [KField K] (A B : Type) [CommAssocAlg K A] [CommAssocAlg K B] where
  toFun : A → B
  map_add : ∀ x y, toFun (aAdd (K := K) x y) = aAdd (K := K) (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (aSmul (K := K) c x) = aSmul (K := K) c (toFun x)
  map_mul : ∀ x y, toFun (aMul (K := K) x y) = aMul (K := K) (toFun x) (toFun y)

/-- Unital K-algebra homomorphism. -/
structure UnitalKAlgHom (K : Type) [KField K] (A B : Type)
    [UnitalCommAssocAlg K A] [UnitalCommAssocAlg K B] extends KAlgHom K A B where
  map_one : toFun (UnitalCommAssocAlg.one (K := K)) = UnitalCommAssocAlg.one (K := K)

theorem UnitalKAlgHom.ext {K : Type} [KField K] {A B : Type}
    [UnitalCommAssocAlg K A] [UnitalCommAssocAlg K B]
    {f g : UnitalKAlgHom K A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk f1 hf1 =>
  cases g with | mk g1 hg1 =>
  cases f1; cases g1
  have hfun : _ = _ := funext h
  simp only at hfun
  subst hfun
  rfl

/-- Star-homomorphism of associative K-algebras with involution. -/
structure StarKAlgHom (K : Type) [KField K] (A B : Type)
    [InvolutionAlg K A] [InvolutionAlg K B] extends KAlgHom K A B where
  map_star : ∀ x, toFun (InvolutionAlg.star (K := K) x) = InvolutionAlg.star (K := K) (toFun x)

theorem StarKAlgHom.ext {K : Type} [KField K] {A B : Type}
    [InvolutionAlg K A] [InvolutionAlg K B]
    {f g : StarKAlgHom K A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk f1 hf1 =>
  cases g with | mk g1 hg1 =>
  cases f1; cases g1
  have hfun : _ = _ := funext h
  simp only at hfun
  subst hfun
  rfl

/-- K-algebra isomorphism (without requiring unit-preservation in the definition). -/
structure KAlgEquiv (K : Type) [KField K] (A B : Type) [CommAssocAlg K A] [CommAssocAlg K B] where
  toHom : KAlgHom K A B
  invHom : KAlgHom K B A
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Any K-algebra isomorphism between unital K-algebras automatically preserves 1. -/
theorem KAlgEquiv.map_one {K : Type} [KField K] {A B : Type}
    [UnitalCommAssocAlg K A] [UnitalCommAssocAlg K B]
    (e : KAlgEquiv K A B) :
    e.toHom.toFun (UnitalCommAssocAlg.one (K := K)) = UnitalCommAssocAlg.one (K := K) := by
  have h1 : aMul (K := K) (e.toHom.toFun (UnitalCommAssocAlg.one (K := K))) (UnitalCommAssocAlg.one (K := K))
      = e.toHom.toFun (UnitalCommAssocAlg.one (K := K)) := UnitalCommAssocAlg.mul_one _
  have h2 : aMul (K := K) (e.toHom.toFun (UnitalCommAssocAlg.one (K := K))) (UnitalCommAssocAlg.one (K := K))
      = UnitalCommAssocAlg.one (K := K) := by
    calc aMul (K := K) (e.toHom.toFun (UnitalCommAssocAlg.one (K := K))) (UnitalCommAssocAlg.one (K := K))
        = aMul (K := K) (e.toHom.toFun (UnitalCommAssocAlg.one (K := K)))
            (e.toHom.toFun (e.invHom.toFun (UnitalCommAssocAlg.one (K := K)))) := by rw [e.right_inv]
      _ = e.toHom.toFun (aMul (K := K) (UnitalCommAssocAlg.one (K := K))
            (e.invHom.toFun (UnitalCommAssocAlg.one (K := K)))) := (e.toHom.map_mul _ _).symm
      _ = e.toHom.toFun (e.invHom.toFun (UnitalCommAssocAlg.one (K := K))) := by
            rw [show aMul (K := K) (UnitalCommAssocAlg.one (K := K)) _ = _ from UnitalCommAssocAlg.one_mul _]
      _ = UnitalCommAssocAlg.one (K := K) := e.right_inv _
  exact h1.symm.trans h2

/-! ## 2. Finite Sums and Evolution Algebras -/

def finSum {α : Type} (zero : α) (add : α → α → α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f => add (finSum zero add (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem finSum_zero {K : Type} [KField K] : ∀ {n : Nat},
    finSum (KField.zero (K := K)) KField.add (fun _ : Fin n => KField.zero) = KField.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero (n := n), KField.zero_add]

theorem finSum_add {K : Type} [KField K] : ∀ {n : Nat} (f g : Fin n → K),
    finSum KField.zero KField.add (fun i => KField.add (f i) (g i)) =
      KField.add (finSum KField.zero KField.add f) (finSum KField.zero KField.add g)
  | 0, _, _ => (KField.zero_add KField.zero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (n := n)]
    let s1 := finSum KField.zero KField.add (fun i : Fin n => f i.castSucc)
    let s2 := finSum KField.zero KField.add (fun i : Fin n => g i.castSucc)
    let a := f (Fin.last n)
    let b := g (Fin.last n)
    change KField.add (KField.add s1 s2) (KField.add a b) =
      KField.add (KField.add s1 a) (KField.add s2 b)
    calc KField.add (KField.add s1 s2) (KField.add a b)
        = KField.add s1 (KField.add s2 (KField.add a b)) := KField.add_assoc _ _ _
      _ = KField.add s1 (KField.add (KField.add s2 a) b) := by rw [KField.add_assoc]
      _ = KField.add s1 (KField.add (KField.add a s2) b) := by rw [KField.add_comm s2 a]
      _ = KField.add s1 (KField.add a (KField.add s2 b)) := by rw [KField.add_assoc]
      _ = KField.add (KField.add s1 a) (KField.add s2 b) := (KField.add_assoc _ _ _).symm

theorem finSum_mul_left {K : Type} [KField K] : ∀ {n : Nat} (c : K) (f : Fin n → K),
    finSum KField.zero KField.add (fun i => KField.mul c (f i)) =
      KField.mul c (finSum KField.zero KField.add f)
  | 0, c, _ => (KField.mul_zero c).symm
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left (n := n), KField.left_distrib]

theorem finSum_single {K : Type} [KField K] : ∀ {n : Nat} (i : Fin n) (f : Fin n → K),
    (∀ j : Fin n, j ≠ i → f j = KField.zero) →
    finSum KField.zero KField.add f = f i
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, f, hf => by
    simp only [finSum]
    by_cases hi : i = Fin.last n
    · subst hi
      have h0 : finSum KField.zero KField.add (fun j : Fin n => f j.castSucc) = KField.zero := by
        have heq : (fun j : Fin n => f j.castSucc) = (fun _ : Fin n => KField.zero) := by
          funext j
          apply hf j.castSucc
          intro h; exact Nat.ne_of_lt j.isLt (congrArg Fin.val h)
        rw [heq]; exact finSum_zero
      rw [h0, KField.zero_add]
    · have hlt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
      let i' : Fin n := ⟨i.val, hlt⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hlast : f (Fin.last n) = KField.zero := hf (Fin.last n) (Ne.symm hi)
      rw [hlast, KField.add_zero]
      have ih := finSum_single i' (fun j : Fin n => f j.castSucc) (fun j hj => by
        apply hf j.castSucc
        intro h; apply hj
        exact Fin.ext ((congrArg Fin.val h).trans (congrArg Fin.val hi').symm))
      rw [ih, hi']

/-- Natural basis vector e_i in K^n. -/
def basisVec {K : Type} [KField K] {n : Nat} (i : Fin n) : Fin n → K :=
  fun j => if j = i then KField.one else KField.zero

def vecAdd {K : Type} [KField K] {n : Nat} (u v : Fin n → K) : Fin n → K :=
  fun j => KField.add (u j) (v j)

def vecSmul {K : Type} [KField K] {n : Nat} (c : K) (u : Fin n → K) : Fin n → K :=
  fun j => KField.mul c (u j)

def vecZero {K : Type} [KField K] {n : Nat} : Fin n → K :=
  fun _ => KField.zero

/-- An n-dimensional evolution K-algebra with natural basis {e_i} and structure matrix ω
    where e_i^2 = ∑_j ω_{i, j} e_j and e_i e_k = 0 for i ≠ k. -/
structure EvoAlg (K : Type) [KField K] (n : Nat) where
  omega : Fin n → Fin n → K

def EvoAlg.mul {K : Type} [KField K] {n : Nat} (E : EvoAlg K n) (u v : Fin n → K) : Fin n → K :=
  fun j => finSum KField.zero KField.add (fun i => KField.mul (KField.mul (u i) (v i)) (E.omega i j))

theorem EvoAlg.mul_basis_self {K : Type} [KField K] {n : Nat} (E : EvoAlg K n) (i : Fin n) :
    E.mul (basisVec i) (basisVec i) = E.omega i := by
  funext j
  unfold EvoAlg.mul basisVec
  rw [finSum_single i]
  · simp [KField.one_mul]
  · intro k hk
    simp [hk, KField.zero_mul]

theorem EvoAlg.mul_basis_ne {K : Type} [KField K] {n : Nat} (E : EvoAlg K n)
    {i k : Fin n} (h : i ≠ k) :
    E.mul (basisVec i) (basisVec k) = vecZero := by
  funext j
  unfold EvoAlg.mul basisVec vecZero
  have hfun : (fun r : Fin n => KField.mul (KField.mul (if r = i then KField.one else KField.zero)
        (if r = k then KField.one else KField.zero)) (E.omega r j)) = fun _ => KField.zero := by
    funext r
    by_cases hri : r = i
    · subst hri; simp [h, KField.mul_zero, KField.zero_mul]
    · simp [hri, KField.zero_mul]
  rw [hfun]; exact finSum_zero

/-- An evolution algebra E is perfect (E^2 = E) if every basis vector e_j is a K-linear
    combination of the squares e_i^2. -/
def IsPerfect {K : Type} [KField K] {n : Nat} (E : EvoAlg K n) : Prop :=
  ∀ j : Fin n, ∃ coeffs : Fin n → K,
    ∀ r : Fin n,
      finSum KField.zero KField.add (fun i => KField.mul (coeffs i) (E.mul (basisVec i) (basisVec i) r)) =
        basisVec j r

/-- Automorphism of an evolution algebra E. -/
structure EvoAut {K : Type} [KField K] {n : Nat} (E : EvoAlg K n) where
  toFun : (Fin n → K) → (Fin n → K)
  invFun : (Fin n → K) → (Fin n → K)
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ u, toFun (invFun u) = u
  map_add : ∀ u v, toFun (vecAdd u v) = vecAdd (toFun u) (toFun v)
  map_smul : ∀ c u, toFun (vecSmul c u) = vecSmul c (toFun u)
  map_mul : ∀ u v, toFun (E.mul u v) = E.mul (toFun u) (toFun v)

def EvoAut.id {K : Type} [KField K] {n : Nat} (E : EvoAlg K n) : EvoAut E where
  toFun := fun u => u
  invFun := fun u => u
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl

theorem EvoAut.ext {K : Type} [KField K] {n : Nat} {E : EvoAlg K n}
    {f g : EvoAut E} (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  have hf : f.toFun = g.toFun := funext h
  have hi : f.invFun = g.invFun := by
    funext v
    calc f.invFun v = f.invFun (g.toFun (g.invFun v)) := by rw [g.right_inv]
      _ = f.invFun (f.toFun (g.invFun v)) := by rw [← hf]
      _ = g.invFun v := f.left_inv _
  cases f; cases g; simp only at hf hi; subst hf; subst hi; rfl

/-- Involution product polynomial p(a, b) = l0*ab + l1*ab* + l2*a*b + l3*a*b*. -/
structure RepPoly (K : Type) where
  l0 : K
  l1 : K
  l2 : K
  l3 : K

def evalP {K : Type} [KField K] {X : Type} [InvolutionAlg K X]
    (p : RepPoly K) (a b : X) : X :=
  aAdd (K := K)
    (aAdd (K := K)
      (aSmul p.l0 (aMul (K := K) a b))
      (aSmul p.l1 (aMul (K := K) a (InvolutionAlg.star (K := K) b))))
    (aAdd (K := K)
      (aSmul p.l2 (aMul (K := K) (InvolutionAlg.star (K := K) a) b))
      (aSmul p.l3 (aMul (K := K) (InvolutionAlg.star (K := K) a)
                                 (InvolutionAlg.star (K := K) b))))

/-- Associative and commutative representation of E relative to p into (X, *). -/
structure IsAssocCommRep {K : Type} [KField K] {n : Nat} (E : EvoAlg K n)
    (X : Type) [InvolutionAlg K X] (p : RepPoly K) (σ : (Fin n → K) → X) : Prop where
  map_add : ∀ u v, σ (vecAdd u v) = aAdd (K := K) (σ u) (σ v)
  map_smul : ∀ c u, σ (vecSmul c u) = aSmul c (σ u)
  map_mul : ∀ u v, σ (E.mul u v) = evalP p (σ u) (σ v)

def IsFaithful {α β : Type} (σ : α → β) : Prop :=
  ∀ x y, σ x = σ y → x = y

/-- Tight universal p-algebra (T, *, ρ) of an evolution algebra E relative to p. -/
structure IsTightUniversalPAlg {K : Type} [KField K] {n : Nat} (E : EvoAlg K n)
    (p : RepPoly K) (T : Type) [InvolutionAlg K T] (ρ : (Fin n → K) → T) : Prop where
  isRep : IsAssocCommRep E T p ρ
  universal : ∀ (B : Type) [InvolutionAlg K B] (σ : (Fin n → K) → B),
    IsAssocCommRep E B p σ →
    ∃ F : StarKAlgHom K T B,
      (∀ u, F.toFun (ρ u) = σ u) ∧
      (∀ G : StarKAlgHom K T B, (∀ u, G.toFun (ρ u) = σ u) → G = F)

/-- H represents the affine automorphism group scheme Aut(E) (at K-points):
    Hom_{Alg_K}(H, K) is in bijection with Aut_K(E). -/
structure RepresentsAutScheme {K : Type} [KField K] {n : Nat} (E : EvoAlg K n)
    (H : Type) [UnitalCommAssocAlg K H] where
  toAut : UnitalKAlgHom K H K → EvoAut E
  ofAut : EvoAut E → UnitalKAlgHom K H K
  left_inv : ∀ h, ofAut (toAut h) = h
  right_inv : ∀ f, toAut (ofAut f) = f

/-! ## 3. Negative Resolution of Question 38, Part 1 (All Fields K, All Dimensions n >= 3) -/

/-- Pigeonhole principle: no injection Fin (n + 1) → Fin n exists. -/
theorem no_inj_succ_to_self : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    (∀ a b, f a = f b → a = b) → False
  | 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f, hf => by
    let last : Fin (n + 2) := Fin.last (n + 1)
    let y : Fin (n + 1) := f last
    -- Define g : Fin (n + 1) → Fin n by removing y from the codomain
    let dropY (z : Fin (n + 1)) (hz : z ≠ y) : Fin n :=
      if hlt : z.val < y.val then
        ⟨z.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ y.isLt)⟩
      else
        ⟨z.val - 1, by
          have hgt : y.val < z.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hz (Fin.ext h.symm))
          have hpos : 0 < z.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
          have hle : z.val ≤ n := Nat.le_of_lt_succ z.isLt
          exact Nat.sub_lt_left_of_lt_add hpos (by omega)⟩
    have hne : ∀ i : Fin (n + 1), f i.castSucc ≠ y := by
      intro i h
      have heq := hf i.castSucc last h
      exact Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
    let g : Fin (n + 1) → Fin n := fun i => dropY (f i.castSucc) (hne i)
    apply no_inj_succ_to_self g
    intro a b hab
    have hfab : f a.castSucc = f b.castSucc := by
      have ha := hne a
      have hb := hne b
      simp only [g, dropY] at hab
      by_cases h1 : (f a.castSucc).val < y.val <;> by_cases h2 : (f b.castSucc).val < y.val
      · simp only [h1, h2, ↓reduceDIte] at hab
        exact Fin.ext (congrArg (fun x : Fin n => x.val) hab)
      · simp only [h1, h2, ↓reduceDIte] at hab
        have hgt : y.val < (f b.castSucc).val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hb (Fin.ext h.symm))
        have hval : (f a.castSucc).val = (f b.castSucc).val - 1 := congrArg Fin.val hab
        have : y.val ≤ (f b.castSucc).val - 1 := Nat.le_sub_one_of_lt hgt
        exact False.elim (Nat.not_lt_of_ge this (hval ▸ h1))
      · simp only [h1, h2, ↓reduceDIte] at hab
        have hgt : y.val < (f a.castSucc).val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun h => ha (Fin.ext h.symm))
        have hval : (f a.castSucc).val - 1 = (f b.castSucc).val := congrArg Fin.val hab
        have : y.val ≤ (f a.castSucc).val - 1 := Nat.le_sub_one_of_lt hgt
        exact False.elim (Nat.not_lt_of_ge this (hval.symm ▸ h2))
      · simp only [h1, h2, ↓reduceDIte] at hab
        have hgt1 : y.val < (f a.castSucc).val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun h => ha (Fin.ext h.symm))
        have hgt2 : y.val < (f b.castSucc).val :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (fun h => hb (Fin.ext h.symm))
        have hval : (f a.castSucc).val - 1 = (f b.castSucc).val - 1 := congrArg Fin.val hab
        have hpos1 : 1 ≤ (f a.castSucc).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt1
        have hpos2 : 1 ≤ (f b.castSucc).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt2
        have heqval : (f a.castSucc).val = (f b.castSucc).val := by omega
        exact Fin.ext heqval
    have hcs : a.castSucc = b.castSucc := hf a.castSucc b.castSucc hfab
    exact Fin.ext (congrArg (fun x : Fin (n + 2) => x.val) hcs)

/-- Diagonal n-dimensional evolution algebra K^n: e_i^2 = e_i, e_i e_j = 0 (i ≠ j). -/
def diagEvo (K : Type) [KField K] (n : Nat) : EvoAlg K n where
  omega := fun i j => if i = j then KField.one else KField.zero

theorem diagEvo_mul {K : Type} [KField K] {n : Nat} (u v : Fin n → K) :
    (diagEvo K n).mul u v = fun j => KField.mul (u j) (v j) := by
  funext j
  unfold EvoAlg.mul diagEvo
  rw [finSum_single j]
  · simp [KField.mul_one]
  · intro i hi
    simp [hi, KField.mul_zero]

theorem diagEvo_isPerfect (K : Type) [KField K] (n : Nat) : IsPerfect (diagEvo K n) := by
  intro j
  refine ⟨basisVec j, ?_⟩
  intro r
  rw [finSum_single j]
  · rw [EvoAlg.mul_basis_self]
    unfold basisVec diagEvo
    by_cases hrj : r = j
    · subst hrj; simp [KField.one_mul]
    · have hjr : j ≠ r := Ne.symm hrj
      simp [hrj, hjr, KField.mul_zero]
  · intro i hi
    unfold basisVec
    simp [hi, KField.zero_mul]

/-- K^n as a unital commutative associative K-algebra with identity involution. -/
instance diagUnitalAlg (K : Type) [KField K] (n : Nat) : UnitalCommAssocAlg K (Fin n → K) where
  zero := vecZero
  one := fun _ => KField.one
  add := vecAdd
  neg := fun u j => KField.neg (u j)
  mul := fun u v j => KField.mul (u j) (v j)
  smul := vecSmul
  add_assoc := fun u v w => funext fun j => KField.add_assoc (u j) (v j) (w j)
  add_comm := fun u v => funext fun j => KField.add_comm (u j) (v j)
  zero_add := fun u => funext fun j => KField.zero_add (u j)
  add_neg := fun u => funext fun j => KField.add_neg (u j)
  mul_assoc := fun u v w => funext fun j => KField.mul_assoc (u j) (v j) (w j)
  mul_comm := fun u v => funext fun j => KField.mul_comm (u j) (v j)
  one_mul := fun u => funext fun j => KField.one_mul (u j)
  left_distrib := fun u v w => funext fun j => KField.left_distrib (u j) (v j) (w j)
  smul_add := fun c u v => funext fun j => KField.left_distrib c (u j) (v j)
  add_smul := fun c d u => funext fun j => KField.right_distrib c d (u j)
  mul_smul := fun c d u => funext fun j => KField.mul_assoc c d (u j)
  one_smul := fun u => funext fun j => KField.one_mul (u j)
  smul_mul_left := fun c u v => funext fun j => KField.mul_assoc c (u j) (v j)

instance diagInvAlg (K : Type) [KField K] (n : Nat) : InvolutionAlg K (Fin n → K) where
  toCommAssocAlg := (diagUnitalAlg K n).toCommAssocAlg
  star := fun u => u
  star_add := fun _ _ => rfl
  star_smul := fun _ _ => rfl
  star_mul := fun _ _ => rfl
  star_star := fun _ => rfl

/-- The involution product p(a, b) = a b* (as in CCGMMR25 for A_1 = K^2). -/
def p_abStar (K : Type) [KField K] : RepPoly K :=
  ⟨KField.zero, KField.one, KField.zero, KField.zero⟩

theorem evalP_abStar {K : Type} [KField K] {X : Type} [InvolutionAlg K X] (a b : X) :
    evalP (p_abStar K) a b = aMul (K := K) a (InvolutionAlg.star (K := K) b) := by
  unfold evalP p_abStar
  rw [aZero_smul, aOne_smul, aZero_smul, aZero_smul, aZero_add, aZero_add, aAdd_zero]

/-- For every field K and every n, (K^n, id) with ρ = id is a faithful tight universal
    p-algebra of diagEvo K n for p(a, b) = a b*. -/
theorem diagEvo_faithful_tight_universal (K : Type) [KField K] (n : Nat) :
    IsFaithful (fun u : Fin n → K => u) ∧
    IsTightUniversalPAlg (diagEvo K n) (p_abStar K) (Fin n → K) (fun u => u) := by
  constructor
  · intro x y h; exact h
  · refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ?_⟩
    · intro u v
      rw [evalP_abStar, diagEvo_mul]
      rfl
    · intro B instB σ hσ
      let u1 : Fin n → K := fun _ => KField.one
      have hstar : ∀ z : Fin n → K, InvolutionAlg.star (K := K) (σ z) = σ z := by
        intro z
        have h1 : σ z = aMul (K := K) (σ z) (InvolutionAlg.star (K := K) (σ u1)) := by
          have hz : (diagEvo K n).mul z u1 = z := by
            rw [diagEvo_mul]; funext j; exact KField.mul_one (z j)
          have hm := hσ.map_mul z u1
          rw [hz, evalP_abStar] at hm
          exact hm
        have h2 : σ z = aMul (K := K) (σ u1) (InvolutionAlg.star (K := K) (σ z)) := by
          have hz : (diagEvo K n).mul u1 z = z := by
            rw [diagEvo_mul]; funext j; exact KField.one_mul (z j)
          have hm := hσ.map_mul u1 z
          rw [hz, evalP_abStar] at hm
          exact hm
        calc InvolutionAlg.star (K := K) (σ z)
            = InvolutionAlg.star (K := K) (aMul (K := K) (σ u1) (InvolutionAlg.star (K := K) (σ z))) :=
                congrArg (InvolutionAlg.star (K := K)) h2
          _ = aMul (K := K) (InvolutionAlg.star (K := K) (σ u1))
                (InvolutionAlg.star (K := K) (InvolutionAlg.star (K := K) (σ z))) :=
                InvolutionAlg.star_mul (K := K) _ _
          _ = aMul (K := K) (InvolutionAlg.star (K := K) (σ u1)) (σ z) := by
                rw [InvolutionAlg.star_star (K := K)]
          _ = aMul (K := K) (σ z) (InvolutionAlg.star (K := K) (σ u1)) := aMul_comm _ _
          _ = σ z := h1.symm
      let F : StarKAlgHom K (Fin n → K) B := {
        toFun := σ
        map_add := hσ.map_add
        map_smul := hσ.map_smul
        map_mul := fun u v => by
          have hm := hσ.map_mul u v
          rw [diagEvo_mul, evalP_abStar, hstar v] at hm
          exact hm
        map_star := fun u => (hstar u).symm
      }
      refine ⟨F, fun _ => rfl, ?_⟩
      intro G hG
      exact StarKAlgHom.ext hG

/-- Uniqueness of tight universal p-algebras up to K-algebra isomorphism. -/
theorem tightUniversal_equiv {K : Type} [KField K] {n : Nat} {E : EvoAlg K n} {p : RepPoly K}
    {T1 T2 : Type} [InvolutionAlg K T1] [InvolutionAlg K T2]
    {ρ1 : (Fin n → K) → T1} {ρ2 : (Fin n → K) → T2}
    (h1 : IsTightUniversalPAlg E p T1 ρ1) (h2 : IsTightUniversalPAlg E p T2 ρ2) :
    Nonempty (KAlgEquiv K T1 T2) := by
  rcases h1.universal T2 ρ2 h2.isRep with ⟨F, hF, _⟩
  rcases h2.universal T1 ρ1 h1.isRep with ⟨G, hG, _⟩
  let GF : StarKAlgHom K T1 T1 := {
    toFun := fun x => G.toFun (F.toFun x)
    map_add := fun x y => by rw [F.map_add, G.map_add]
    map_smul := fun c x => by rw [F.map_smul, G.map_smul]
    map_mul := fun x y => by rw [F.map_mul, G.map_mul]
    map_star := fun x => by rw [F.map_star, G.map_star]
  }
  let id1 : StarKAlgHom K T1 T1 := {
    toFun := fun x => x
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_mul := fun _ _ => rfl
    map_star := fun _ => rfl
  }
  let FG : StarKAlgHom K T2 T2 := {
    toFun := fun x => F.toFun (G.toFun x)
    map_add := fun x y => by rw [G.map_add, F.map_add]
    map_smul := fun c x => by rw [G.map_smul, F.map_smul]
    map_mul := fun x y => by rw [G.map_mul, F.map_mul]
    map_star := fun x => by rw [G.map_star, F.map_star]
  }
  let id2 : StarKAlgHom K T2 T2 := {
    toFun := fun x => x
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_mul := fun _ _ => rfl
    map_star := fun _ => rfl
  }
  rcases h1.universal T1 ρ1 h1.isRep with ⟨U1, _, hU1⟩
  have hGF : GF = id1 := (hU1 GF (fun u => by simp [GF, hF, hG])).trans (hU1 id1 (fun _ => rfl)).symm
  rcases h2.universal T2 ρ2 h2.isRep with ⟨U2, _, hU2⟩
  have hFG : FG = id2 := (hU2 FG (fun u => by simp [FG, hG, hF])).trans (hU2 id2 (fun _ => rfl)).symm
  exact ⟨{
    toHom := F.toKAlgHom
    invHom := G.toKAlgHom
    left_inv := fun x => congrArg (fun h => h.toFun x) hGF
    right_inv := fun y => congrArg (fun h => h.toFun y) hFG
  }⟩

/-- Helper: decomposing a vector in K^n as a finite sum of scaled basis vectors. -/
def vecFinSum {K : Type} [KField K] {n : Nat} : {m : Nat} → (Fin m → (Fin n → K)) → (Fin n → K)
  | 0, _ => vecZero
  | m + 1, f => vecAdd (vecFinSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

theorem vecFinSum_apply {K : Type} [KField K] {n : Nat} :
    ∀ {m : Nat} (f : Fin m → (Fin n → K)) (r : Fin n),
      vecFinSum f r = finSum KField.zero KField.add (fun i => f i r)
  | 0, _, _ => rfl
  | m + 1, f, r => by
    simp only [vecFinSum, vecAdd, finSum]
    rw [vecFinSum_apply (m := m)]

theorem vec_eq_vecFinSum_basis {K : Type} [KField K] {n : Nat} (u : Fin n → K) :
    u = vecFinSum (fun i : Fin n => vecSmul (u i) (basisVec i)) := by
  funext r
  rw [vecFinSum_apply]
  rw [finSum_single r]
  · simp [vecSmul, basisVec, KField.mul_one]
  · intro i hi
    have hri : r ≠ i := Ne.symm hi
    simp [vecSmul, basisVec, hri, KField.mul_zero]

theorem map_vecFinSum {K : Type} [KField K] {n : Nat}
    (φ : UnitalKAlgHom K (Fin n → K) K) :
    ∀ {m : Nat} (f : Fin m → (Fin n → K)),
      φ.toFun (vecFinSum f) = finSum KField.zero KField.add (fun i => φ.toFun (f i))
  | 0, _ => by
    simp only [vecFinSum, finSum]
    have hz : vecZero (K := K) (n := n) = aSmul (K := K) KField.zero (vecZero (K := K) (n := n)) :=
      (aZero_smul (K := K) _).symm
    have h := φ.map_smul KField.zero (vecZero (K := K) (n := n))
    rw [← hz] at h
    rw [h]
    exact KField.zero_mul _
  | m + 1, f => by
    simp only [vecFinSum, finSum]
    have ha := φ.map_add (vecFinSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))
    change φ.toFun (vecAdd (vecFinSum (fun i : Fin m => f i.castSucc)) (f (Fin.last m))) =
      KField.add (φ.toFun (vecFinSum (fun i : Fin m => f i.castSucc))) (φ.toFun (f (Fin.last m))) at ha
    rw [ha, map_vecFinSum φ (m := m)]

theorem finSum_ne_zero_exists {K : Type} [KField K] :
    ∀ {n : Nat} (f : Fin n → K),
      finSum KField.zero KField.add f ≠ KField.zero → ∃ i : Fin n, f i ≠ KField.zero
  | 0, _, h => False.elim (h rfl)
  | n + 1, f, h => by
    simp only [finSum] at h
    by_cases hlast : f (Fin.last n) = KField.zero
    · rw [hlast, KField.add_zero] at h
      rcases finSum_ne_zero_exists (n := n) (fun i : Fin n => f i.castSucc) h with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, hlast⟩

/-- Every unital K-algebra homomorphism K^n → K is a coordinate projection π_i. -/
theorem diagTightAlg_hom_eq_eval {K : Type} [KField K] {n : Nat}
    (φ : UnitalKAlgHom K (Fin n → K) K) :
    ∃ i : Fin n, ∀ u : Fin n → K, φ.toFun u = u i := by
  have h1 : (fun _ : Fin n => (KField.one (K := K))) = vecFinSum (fun i : Fin n => basisVec i) := by
    have h := vec_eq_vecFinSum_basis (fun _ : Fin n => (KField.one (K := K)))
    have hfun : (fun i : Fin n => vecSmul (KField.one (K := K)) (basisVec i)) =
        fun i : Fin n => basisVec i := by
      funext i j; exact KField.one_mul _
    rw [hfun] at h; exact h
  have hsum : finSum KField.zero KField.add (fun i : Fin n => φ.toFun (basisVec i)) = KField.one := by
    rw [← map_vecFinSum φ, ← h1]
    exact φ.map_one
  have hne : finSum KField.zero KField.add (fun i : Fin n => φ.toFun (basisVec i)) ≠ KField.zero (K := K) := by
    rw [hsum]; exact Ne.symm KField.zero_ne_one
  rcases finSum_ne_zero_exists _ hne with ⟨i, hi⟩
  have hbi : φ.toFun (basisVec i) = KField.one := by
    have hidem : aMul (K := K) (basisVec (K := K) i) (basisVec (K := K) i) = basisVec (K := K) i := by
      funext j
      change KField.mul (basisVec i j) (basisVec i j) = basisVec i j
      unfold basisVec
      by_cases hji : j = i
      · subst hji; simp [KField.one_mul]
      · simp [hji, KField.zero_mul]
    have hmul := φ.map_mul (basisVec i) (basisVec i)
    rw [hidem] at hmul
    cases KField.idempotent_dichotomy hmul.symm with
    | inl h0 => exact False.elim (hi h0)
    | inr h1 => exact h1
  have hbj : ∀ j : Fin n, j ≠ i → φ.toFun (basisVec j) = KField.zero := by
    intro j hji
    have horth : aMul (K := K) (basisVec (K := K) i) (basisVec (K := K) j) = vecZero := by
      funext r
      change KField.mul (basisVec i r) (basisVec j r) = KField.zero
      unfold basisVec
      by_cases hri : r = i
      · subst hri; simp [Ne.symm hji, KField.mul_zero]
      · simp [hri, KField.zero_mul]
    have hmul := φ.map_mul (basisVec i) (basisVec j)
    rw [horth, hbi] at hmul
    have hz : φ.toFun (vecZero (K := K) (n := n)) = KField.zero := by
      have h0 : vecZero (K := K) (n := n) = aSmul (K := K) (KField.zero (K := K)) (vecZero (K := K) (n := n)) :=
        (aZero_smul (K := K) _).symm
      have hm := φ.map_smul (KField.zero (K := K)) (vecZero (K := K) (n := n))
      rw [← h0] at hm; rw [hm]; exact KField.zero_mul _
    rw [hz] at hmul
    change KField.zero = KField.mul KField.one (φ.toFun (basisVec j)) at hmul
    rw [KField.one_mul] at hmul
    exact hmul.symm
  refine ⟨i, fun u => ?_⟩
  conv => lhs; rw [vec_eq_vecFinSum_basis u]
  rw [map_vecFinSum φ]
  rw [finSum_single i]
  · have hs := φ.map_smul (u i) (basisVec i)
    change φ.toFun (vecSmul (u i) (basisVec i)) = KField.mul (u i) (φ.toFun (basisVec i)) at hs
    rw [hs, hbi, KField.mul_one]
  · intro j hji
    have hs := φ.map_smul (u j) (basisVec j)
    change φ.toFun (vecSmul (u j) (basisVec j)) = KField.mul (u j) (φ.toFun (basisVec j)) at hs
    rw [hs, hbj j hji, KField.mul_zero]

/-- Any bijection π of Fin n induces an automorphism of diagEvo K n. -/
def diagEvo_aut_of_perm {K : Type} [KField K] {n : Nat}
    (π πinv : Fin n → Fin n)
    (h1 : ∀ i, πinv (π i) = i) (h2 : ∀ i, π (πinv i) = i) :
    EvoAut (diagEvo K n) where
  toFun := fun u i => u (πinv i)
  invFun := fun u i => u (π i)
  left_inv := fun u => funext fun i => by simp [h1]
  right_inv := fun u => funext fun i => by simp [h2]
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun u v => by
    rw [diagEvo_mul, diagEvo_mul]

/-- Explicit transposition swap 0 k on Fin n. -/
def finSwap {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem finSwap_invol {n : Nat} (a b : Fin n) (i : Fin n) :
    finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases hia : i = a
  · subst hia
    by_cases hab : b = i
    · subst hab; simp
    · simp [hab]
  · by_cases hib : i = b
    · subst hib; simp [hia]
    · simp [hia, hib]

/-- Explicit 3-cycle (0 1 2) on Fin n for n ≥ 3. -/
def finCycle3 {n : Nat} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  else if i.val = 1 then ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  else if i.val = 2 then ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  else i

def finCycle3Inv {n : Nat} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  else if i.val = 1 then ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  else if i.val = 2 then ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  else i

theorem finCycle3_left_inv {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    finCycle3Inv hn (finCycle3 hn i) = i := by
  unfold finCycle3 finCycle3Inv
  by_cases h0 : i.val = 0
  · simp [h0]; exact Fin.ext h0.symm
  · by_cases h1 : i.val = 1
    · simp [h1]; exact Fin.ext h1.symm
    · by_cases h2 : i.val = 2
      · simp [h2]; exact Fin.ext h2.symm
      · simp [h0, h1, h2]

theorem finCycle3_right_inv {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    finCycle3 hn (finCycle3Inv hn i) = i := by
  unfold finCycle3 finCycle3Inv
  by_cases h0 : i.val = 0
  · simp [h0]; exact Fin.ext h0.symm
  · by_cases h1 : i.val = 1
    · simp [h1]; exact Fin.ext h1.symm
    · by_cases h2 : i.val = 2
      · simp [h2]; exact Fin.ext h2.symm
      · simp [h0, h1, h2]

/-- n + 1 pairwise distinct automorphisms of diagEvo K n for every n ≥ 3. -/
def diagEvo_autFamily (K : Type) [KField K] {n : Nat} (hn : 3 ≤ n) :
    Fin (n + 1) → EvoAut (diagEvo K n) := fun k =>
  if h0 : k.val = 0 then
    EvoAut.id (diagEvo K n)
  else if hlt : k.val < n then
    let a : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
    let b : Fin n := ⟨k.val, hlt⟩
    diagEvo_aut_of_perm (finSwap a b) (finSwap a b) (finSwap_invol a b) (finSwap_invol a b)
  else
    diagEvo_aut_of_perm (finCycle3 hn) (finCycle3Inv hn)
      (finCycle3_left_inv hn) (finCycle3_right_inv hn)

theorem diagEvo_autFamily_inj (K : Type) [KField K] {n : Nat} (hn : 3 ≤ n) :
    ∀ a b : Fin (n + 1), diagEvo_autFamily K hn a = diagEvo_autFamily K hn b → a = b := by
  -- Evaluate an automorphism on basisVec 0 at coordinate j to extract its permutation image of 0,
  -- and on basisVec 1 at coordinate 2 to distinguish swap(0, 1) from cycle(0 1 2).
  let f0 : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  let f1 : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  let f2 : Fin n := ⟨2, Nat.lt_of_lt_of_le (by decide) hn⟩
  -- Helper: evaluate φ(basisVec j) at r
  have eval_id : ∀ j r : Fin n, (EvoAut.id (diagEvo K n)).toFun (basisVec j) r =
      (if r = j then KField.one else KField.zero) := fun _ _ => rfl
  have eval_swap : ∀ (b j r : Fin n),
      (diagEvo_aut_of_perm (K := K) (finSwap f0 b) (finSwap f0 b)
        (finSwap_invol f0 b) (finSwap_invol f0 b)).toFun (basisVec j) r =
      (if finSwap f0 b r = j then KField.one else KField.zero) := fun _ _ _ => rfl
  have eval_cyc : ∀ j r : Fin n,
      (diagEvo_aut_of_perm (K := K) (finCycle3 hn) (finCycle3Inv hn)
        (finCycle3_left_inv hn) (finCycle3_right_inv hn)).toFun (basisVec j) r =
      (if finCycle3Inv hn r = j then KField.one else KField.zero) := fun _ _ => rfl
  -- Image of f0 under the permutation associated to k
  have img0 : ∀ (k : Fin (n + 1)) (r : Fin n),
      (diagEvo_autFamily K hn k).toFun (basisVec f0) r = KField.one ↔
      (if h0 : k.val = 0 then r.val = 0
       else if hlt : k.val < n then r.val = k.val
       else r.val = 1) := by
    intro k r
    unfold diagEvo_autFamily
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte, eval_id]
      constructor
      · intro h
        by_cases hrf : r = f0
        · exact congrArg Fin.val hrf
        · simp [hrf] at h; exact False.elim (KField.zero_ne_one h)
      · intro h; have hrf : r = f0 := Fin.ext h; simp [hrf]
    · by_cases hlt : k.val < n
      · simp only [h0, hlt, ↓reduceDIte]
        let bk : Fin n := ⟨k.val, hlt⟩
        change (if finSwap f0 bk r = f0 then KField.one else KField.zero) = KField.one ↔ r.val = k.val
        constructor
        · intro h
          by_cases hs : finSwap f0 bk r = f0
          · have h2 := congrArg (finSwap f0 bk) hs
            rw [finSwap_invol] at h2
            unfold finSwap at h2; simp at h2
            exact congrArg Fin.val h2
          · simp [hs] at h; exact False.elim (KField.zero_ne_one h)
        · intro h
          have hrb : r = bk := Fin.ext h
          have hbf0 : bk ≠ f0 := fun heq => h0 (congrArg Fin.val heq)
          have hs : finSwap f0 bk r = f0 := by
            rw [hrb]; unfold finSwap; simp [hbf0]
          simp [hs]
      · simp only [h0, hlt, ↓reduceDIte, eval_cyc]
        constructor
        · intro h
          by_cases hs : finCycle3Inv hn r = f0
          · have h2 := congrArg (finCycle3 hn) hs
            rw [finCycle3_right_inv] at h2
            unfold finCycle3 at h2; simp [f0] at h2
            exact congrArg Fin.val h2
          · simp [hs] at h; exact False.elim (KField.zero_ne_one h)
        · intro h
          have hrf : r = f1 := Fin.ext h
          have hs : finCycle3Inv hn r = f0 := by
            rw [hrf]; unfold finCycle3Inv; simp [f1, f0]
          simp [hs]
  intro a b hab
  have hsame : ∀ r : Fin n,
      (if h0 : a.val = 0 then r.val = 0 else if hlt : a.val < n then r.val = a.val else r.val = 1) ↔
      (if h0 : b.val = 0 then r.val = 0 else if hlt : b.val < n then r.val = b.val else r.val = 1) := by
    intro r
    rw [← img0 a r, ← img0 b r, hab]
  by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
  · exact Fin.ext (ha0.trans hb0.symm)
  · have h := (hsame f0).mp (by simp [ha0, f0])
    by_cases hblt : b.val < n
    · simp [hb0, hblt, f0] at h; exact False.elim (hb0 h.symm)
    · simp [hb0, hblt, f0] at h
  · have h := (hsame f0).mpr (by simp [hb0, f0])
    by_cases halt : a.val < n
    · simp [ha0, halt, f0] at h; exact False.elim (ha0 h.symm)
    · simp [ha0, halt, f0] at h
  · by_cases halt : a.val < n <;> by_cases hblt : b.val < n
    · have h := (hsame ⟨a.val, halt⟩).mp (by simp [ha0, halt])
      simp [hb0, hblt] at h
      exact Fin.ext h
    · -- a < n, b = n: from hsame we get a.val = 1, then distinguish swap(0, 1) from cycle(0 1 2) at (basisVec f1, f2)
      have ha1 : a.val = 1 := by
        have h := (hsame ⟨a.val, halt⟩).mp (by simp [ha0, halt])
        simp [hb0, hblt] at h
        exact h
      have h12 := congrArg (fun φ => φ.toFun (basisVec f1) f2) hab
      unfold diagEvo_autFamily at h12
      simp only [ha0, halt, hb0, hblt, ↓reduceDIte, eval_cyc] at h12
      have hba : (⟨a.val, halt⟩ : Fin n) = f1 := Fin.ext ha1
      rw [hba] at h12
      change (if finSwap f0 f1 f2 = f1 then KField.one else KField.zero) =
             (if finCycle3Inv hn f2 = f1 then KField.one else KField.zero) at h12
      have hsw : finSwap f0 f1 f2 = f2 := by
        unfold finSwap
        have h20 : f2 ≠ f0 := fun h => by have := congrArg Fin.val h; simp [f2, f0] at this
        have h21 : f2 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f2, f1] at this
        simp [h20, h21]
      have h21 : f2 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f2, f1] at this
      have hcy : finCycle3Inv hn f2 = f1 := by
        unfold finCycle3Inv; simp [f2, f1]
      rw [hsw, hcy] at h12
      simp [h21] at h12
      exact False.elim (KField.zero_ne_one h12)
    · -- a = n, b < n: symmetric
      have hb1 : b.val = 1 := by
        have h := (hsame ⟨b.val, hblt⟩).mpr (by simp [hb0, hblt])
        simp [ha0, halt] at h
        exact h
      have h12 := congrArg (fun φ => φ.toFun (basisVec f1) f2) hab
      unfold diagEvo_autFamily at h12
      simp only [ha0, halt, hb0, hblt, ↓reduceDIte, eval_cyc] at h12
      have hbb : (⟨b.val, hblt⟩ : Fin n) = f1 := Fin.ext hb1
      rw [hbb] at h12
      change (if finCycle3Inv hn f2 = f1 then KField.one else KField.zero) =
             (if finSwap f0 f1 f2 = f1 then KField.one else KField.zero) at h12
      have hsw : finSwap f0 f1 f2 = f2 := by
        unfold finSwap
        have h20 : f2 ≠ f0 := fun h => by have := congrArg Fin.val h; simp [f2, f0] at this
        have h21 : f2 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f2, f1] at this
        simp [h20, h21]
      have h21 : f2 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f2, f1] at this
      have hcy : finCycle3Inv hn f2 = f1 := by
        unfold finCycle3Inv; simp [f2, f1]
      rw [hsw, hcy] at h12
      simp [h21] at h12
      exact False.elim (KField.zero_ne_one h12.symm)
    · -- a = n, b = n
      have hae : a.val = n := Nat.le_antisymm (Nat.le_of_lt_succ a.isLt) (Nat.le_of_not_lt halt)
      have hbe : b.val = n := Nat.le_antisymm (Nat.le_of_lt_succ b.isLt) (Nat.le_of_not_lt hblt)
      exact Fin.ext (hae.trans hbe.symm)

/-- MAIN THEOREM (Question 38, Part 1 — Complete Negative Resolution):
    For EVERY field K and EVERY dimension n ≥ 3, the perfect n-dimensional evolution
    algebra A = diagEvo K n has a faithful tight universal p-algebra (for p(a,b) = ab*),
    and NO faithful tight universal p-algebra T of A is isomorphic (as a K-algebra)
    to any unital commutative associative algebra H representing Aut(A). -/
theorem q38_part1_refuted (K : Type) [KField K] {n : Nat} (hn : 3 ≤ n)
    (H : Type) [UnitalCommAssocAlg K H] (hRep : RepresentsAutScheme (diagEvo K n) H)
    (T : Type) [InvolutionAlg K T] (ρ : (Fin n → K) → T)
    (hTight : IsTightUniversalPAlg (diagEvo K n) (p_abStar K) T ρ) :
    KAlgEquiv K T H → False := by
  intro eTH
  rcases tightUniversal_equiv (diagEvo_faithful_tight_universal K n).2 hTight with ⟨eKT⟩
  -- Compose eKT : K^n ≃ T and eTH : T ≃ H to get eKH : K^n ≃ H
  let eKH : KAlgEquiv K (Fin n → K) H := {
    toHom := {
      toFun := fun x => eTH.toHom.toFun (eKT.toHom.toFun x)
      map_add := fun x y => by rw [eKT.toHom.map_add, eTH.toHom.map_add]
      map_smul := fun c x => by rw [eKT.toHom.map_smul, eTH.toHom.map_smul]
      map_mul := fun x y => by rw [eKT.toHom.map_mul, eTH.toHom.map_mul]
    }
    invHom := {
      toFun := fun y => eKT.invHom.toFun (eTH.invHom.toFun y)
      map_add := fun x y => by rw [eTH.invHom.map_add, eKT.invHom.map_add]
      map_smul := fun c x => by rw [eTH.invHom.map_smul, eKT.invHom.map_smul]
      map_mul := fun x y => by rw [eTH.invHom.map_mul, eKT.invHom.map_mul]
    }
    left_inv := fun x => by simp [eTH.left_inv, eKT.left_inv]
    right_inv := fun y => by simp [eKT.right_inv, eTH.right_inv]
  }
  have he1 : eKH.toHom.toFun (UnitalCommAssocAlg.one (K := K)) = UnitalCommAssocAlg.one (K := K) :=
    KAlgEquiv.map_one eKH
  -- Pull back any UnitalKAlgHom K H K along eKH to UnitalKAlgHom K (Fin n → K) K
  let pull : UnitalKAlgHom K H K → UnitalKAlgHom K (Fin n → K) K := fun h => {
    toFun := fun u => h.toFun (eKH.toHom.toFun u)
    map_add := fun x y => by rw [eKH.toHom.map_add, h.map_add]
    map_smul := fun c x => by rw [eKH.toHom.map_smul, h.map_smul]
    map_mul := fun x y => by rw [eKH.toHom.map_mul, h.map_mul]
    map_one := by rw [he1, h.map_one]
  }
  -- Choose the coordinate index for each k : Fin (n + 1)
  let idx : Fin (n + 1) → Fin n := fun k =>
    Classical.choose (diagTightAlg_hom_eq_eval (pull (hRep.ofAut (diagEvo_autFamily K hn k))))
  have hidx : ∀ k u, (pull (hRep.ofAut (diagEvo_autFamily K hn k))).toFun u = u (idx k) := fun k =>
    Classical.choose_spec (diagTightAlg_hom_eq_eval (pull (hRep.ofAut (diagEvo_autFamily K hn k))))
  -- Show idx : Fin (n + 1) → Fin n is injective
  apply no_inj_succ_to_self idx
  intro a b hab
  have hpull : pull (hRep.ofAut (diagEvo_autFamily K hn a)) =
               pull (hRep.ofAut (diagEvo_autFamily K hn b)) := by
    apply UnitalKAlgHom.ext
    intro u
    rw [hidx a u, hidx b u, hab]
  have hhom : hRep.ofAut (diagEvo_autFamily K hn a) = hRep.ofAut (diagEvo_autFamily K hn b) := by
    apply UnitalKAlgHom.ext
    intro y
    have h1 := congrArg (fun f => f.toFun (eKH.invHom.toFun y)) hpull
    simp only [pull, eKH.right_inv] at h1
    exact h1
  have haut : diagEvo_autFamily K hn a = diagEvo_autFamily K hn b := by
    have h1 := congrArg hRep.toAut hhom
    rw [hRep.right_inv, hRep.right_inv] at h1
    exact h1
  exact diagEvo_autFamily_inj K hn a b haut

/-! ## 4. Negative Resolution of Question 38, Part 2 (Direction <=):
        Aut(A) != 1 does NOT imply existence of a faithful associative commutative representation. -/

/-- The 3-dimensional perfect evolution K-algebra E3:
    e0^2 = e0, e1^2 = e0 + e1, e2^2 = e0 + e2, e_i e_j = 0 (i != j). -/
def E3 (K : Type) [KField K] : EvoAlg K 3 where
  omega := fun i j =>
    if i.val = 0 then (if j.val = 0 then KField.one else KField.zero)
    else if i.val = 1 then (if j.val = 0 ∨ j.val = 1 then KField.one else KField.zero)
    else (if j.val = 0 ∨ j.val = 2 then KField.one else KField.zero)

theorem E3_isPerfect (K : Type) [KField K] : IsPerfect (E3 K) := by
  intro j
  by_cases hj0 : j.val = 0
  · refine ⟨fun i => if i.val = 0 then KField.one else KField.zero, fun r => ?_⟩
    simp only [finSum, EvoAlg.mul_basis_self, E3, basisVec, Fin.castSucc, Fin.last]
    have h0 : j = ⟨0, by decide⟩ := Fin.ext hj0
    subst h0
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp [KField.one_mul, KField.zero_mul, KField.zero_add, KField.add_zero]
    | 1 => simp [KField.one_mul, KField.zero_mul, KField.add_zero]
    | 2 => simp [KField.one_mul, KField.zero_mul, KField.add_zero]
  · by_cases hj1 : j.val = 1
    · refine ⟨fun i => if i.val = 0 then KField.neg KField.one
                        else if i.val = 1 then KField.one else KField.zero, fun r => ?_⟩
      simp only [finSum, EvoAlg.mul_basis_self, E3, basisVec, Fin.castSucc, Fin.last]
      have h1 : j = ⟨1, by decide⟩ := Fin.ext hj1
      subst h1
      rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [KField.mul_one, KField.zero_add, KField.add_zero, KField.neg_add]
      | 1 => simp [KField.one_mul, KField.mul_zero, KField.zero_add, KField.add_zero]
      | 2 => simp [KField.zero_mul, KField.mul_zero, KField.add_zero]
    · have hj2 : j.val = 2 := by omega
      refine ⟨fun i => if i.val = 0 then KField.neg KField.one
                        else if i.val = 2 then KField.one else KField.zero, fun r => ?_⟩
      simp only [finSum, EvoAlg.mul_basis_self, E3, basisVec, Fin.castSucc, Fin.last]
      have h2 : j = ⟨2, by decide⟩ := Fin.ext hj2
      subst h2
      rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [KField.mul_one, KField.zero_add, KField.add_zero, KField.neg_add]
      | 1 => simp [KField.zero_mul, KField.mul_zero, KField.add_zero]
      | 2 => simp [KField.one_mul, KField.mul_zero, KField.zero_add, KField.add_zero]

/-- Explicit non-identity automorphism of E3 swapping e1 <-> e2 and fixing e0. -/
def E3_swap (K : Type) [KField K] : EvoAut (E3 K) where
  toFun := fun u r => if r.val = 1 then u ⟨2, by decide⟩ else if r.val = 2 then u ⟨1, by decide⟩ else u r
  invFun := fun u r => if r.val = 1 then u ⟨2, by decide⟩ else if r.val = 2 then u ⟨1, by decide⟩ else u r
  left_inv := fun u => funext fun ⟨rv, hrv⟩ => by match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  right_inv := fun u => funext fun ⟨rv, hrv⟩ => by match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  map_add := fun u v => funext fun ⟨rv, hrv⟩ => by match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  map_smul := fun c u => funext fun ⟨rv, hrv⟩ => by match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  map_mul := fun u v => funext fun ⟨rv, hrv⟩ => by
    have hsum3 : ∀ f : Fin 3 → K,
        finSum KField.zero KField.add f =
          KField.add (KField.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) (f ⟨2, by decide⟩) := fun f => by
      simp [finSum, Fin.castSucc, Fin.last, KField.zero_add]
    match rv with
    | 0 =>
      have h01 : (0 : Nat) ≠ 1 := by decide
      have h02 : (0 : Nat) ≠ 2 := by decide
      simp only [h01, h02, ↓reduceIte, EvoAlg.mul]
      rw [hsum3, hsum3]
      simp only [E3, true_or, ↓reduceIte]
      have h10 : (1 : Nat) ≠ 0 := by decide
      have h20 : (2 : Nat) ≠ 0 := by decide
      have h21 : (2 : Nat) ≠ 1 := by decide
      simp only [h01, h02, h10, h20, h21, ↓reduceIte, KField.mul_one]
      rw [KField.add_assoc, KField.add_comm (KField.mul (u ⟨1, by decide⟩) (v ⟨1, by decide⟩)), ← KField.add_assoc]
    | 1 =>
      simp only [↓reduceIte, EvoAlg.mul]
      rw [hsum3, hsum3]
      simp [E3, KField.mul_one, KField.mul_zero, KField.zero_add, KField.add_zero]
    | 2 =>
      have h21 : (2 : Nat) ≠ 1 := by decide
      simp only [h21, ↓reduceIte, EvoAlg.mul]
      rw [hsum3, hsum3]
      simp [E3, KField.mul_one, KField.mul_zero, KField.zero_add, KField.add_zero]

theorem E3_aut_nontrivial (K : Type) [KField K] :
    E3_swap K ≠ EvoAut.id (E3 K) := by
  intro h
  have h1 := congrArg (fun φ => φ.toFun (basisVec ⟨1, by decide⟩) ⟨2, by decide⟩) h
  simp [E3_swap, EvoAut.id, basisVec] at h1
  exact KField.zero_ne_one h1.symm

/-- Applying * to evalP p a b gives evalP p (a*) (b*). -/
theorem star_evalP {K : Type} [KField K] {X : Type} [InvolutionAlg K X]
    (p : RepPoly K) (a b : X) :
    InvolutionAlg.star (K := K) (evalP p a b) =
      evalP p (InvolutionAlg.star (K := K) a) (InvolutionAlg.star (K := K) b) := by
  unfold evalP
  rw [aStar_add, aStar_add, aStar_add,
      aStar_smul, aStar_smul, aStar_smul, aStar_smul,
      aStar_mul, aStar_mul, aStar_mul, aStar_mul,
      aStar_star, aStar_star]

/-- Helper for Subcase 2c (l1 = l2 = 1): given normalized equations in any commutative
    associative K-algebra X with involution, x = 0. -/
theorem a31_normalized_kills_x {K : Type} [KField K] {X : Type} [InvolutionAlg K X]
    (a b : K) (_hab : a ≠ b) (x y : X)
    (hp1 : aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) x x))
             (aAdd (K := K) (aMul (K := K) x (InvolutionAlg.star (K := K) x))
                            (aMul (K := K) x (InvolutionAlg.star (K := K) x))))
             (aSmul a (aMul (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) x)))
           = InvolutionAlg.star (K := K) x)
    (hp2 : aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) x x))
             (aAdd (K := K) (aMul (K := K) x (InvolutionAlg.star (K := K) x))
                            (aMul (K := K) x (InvolutionAlg.star (K := K) x))))
             (aSmul b (aMul (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) x)))
           = x)
    (hp3 : aAdd (K := K) (aAdd (K := K) (aSmul (KField.add a b) (aMul (K := K) x y))
             (aMul (K := K) x (InvolutionAlg.star (K := K) y)))
             (aMul (K := K) (InvolutionAlg.star (K := K) x) y)
           = aZero (K := K))
    (hp4 : aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) y y))
             (aAdd (K := K) (aMul (K := K) y (InvolutionAlg.star (K := K) y))
                            (aMul (K := K) y (InvolutionAlg.star (K := K) y))))
             (aSmul a (aMul (K := K) (InvolutionAlg.star (K := K) y) (InvolutionAlg.star (K := K) y)))
           = aAdd (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) y))
    (hp5 : aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) y y))
             (aAdd (K := K) (aMul (K := K) y (InvolutionAlg.star (K := K) y))
                            (aMul (K := K) y (InvolutionAlg.star (K := K) y))))
             (aSmul b (aMul (K := K) (InvolutionAlg.star (K := K) y) (InvolutionAlg.star (K := K) y)))
           = aAdd (K := K) x y)
    (hxy : aMul (K := K) x y = aMul (K := K) (InvolutionAlg.star (K := K) x) (InvolutionAlg.star (K := K) y)) :
    x = aZero (K := K) := by
  let z := InvolutionAlg.star (K := K) x
  let t := InvolutionAlg.star (K := K) y
  change aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) x x))
           (aAdd (K := K) (aMul (K := K) x z) (aMul (K := K) x z)))
           (aSmul a (aMul (K := K) z z)) = z at hp1
  change aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) x x))
           (aAdd (K := K) (aMul (K := K) x z) (aMul (K := K) x z)))
           (aSmul b (aMul (K := K) z z)) = x at hp2
  change aAdd (K := K) (aAdd (K := K) (aSmul (KField.add a b) (aMul (K := K) x y))
           (aMul (K := K) x t)) (aMul (K := K) z y) = aZero (K := K) at hp3
  change aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) y y))
           (aAdd (K := K) (aMul (K := K) y t) (aMul (K := K) y t)))
           (aSmul a (aMul (K := K) t t)) = aAdd (K := K) z t at hp4
  change aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) y y))
           (aAdd (K := K) (aMul (K := K) y t) (aMul (K := K) y t)))
           (aSmul b (aMul (K := K) t t)) = aAdd (K := K) x y at hp5
  change aMul (K := K) x y = aMul (K := K) z t at hxy
  -- Step 1: Prove x * x * x = x * z * z via the two 3-line eliminations
  have h_txy : aMul (K := K) (aMul (K := K) t t) z = aMul (K := K) (aMul (K := K) t x) y := by
    calc aMul (K := K) (aMul (K := K) t t) z
        = aMul (K := K) t (aMul (K := K) z t) := by rw [aMul_assoc, aMul_comm t z]
      _ = aMul (K := K) t (aMul (K := K) x y) := by rw [← hxy]
      _ = aMul (K := K) (aMul (K := K) t x) y := (aMul_assoc _ _ _).symm
  have h_eq1 : aAdd (K := K) (aMul (K := K) (aMul (K := K) x x) x) (aMul (K := K) (aMul (K := K) x x) y) =
               aMul (K := K) (aMul (K := K) t x) y := by
    have hA := congrArg (aMul (K := K) (aMul (K := K) t t)) hp1
    have hB := congrArg (aMul (K := K) (aMul (K := K) x x)) hp5
    rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aSmul_mul_right, aSmul_mul_right] at hA
    rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib, aSmul_mul_right, aSmul_mul_right] at hB
    -- Align the three terms on the LHS of hA with those of hB using z*t = x*y
    have m1 : aMul (K := K) (aMul (K := K) t t) (aMul (K := K) x x) =
              aMul (K := K) (aMul (K := K) x x) (aMul (K := K) t t) := aMul_comm _ _
    have m2 : aMul (K := K) (aMul (K := K) t t) (aMul (K := K) x z) =
              aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y t) := by
      calc aMul (K := K) (aMul (K := K) t t) (aMul (K := K) x z)
          = aMul (K := K) (aMul (K := K) t x) (aMul (K := K) z t) := by
              rw [aMul_assoc, aMul_comm t (aMul (K := K) x z), aMul_assoc, aMul_comm z t, ← aMul_assoc, aMul_comm t x]
        _ = aMul (K := K) (aMul (K := K) t x) (aMul (K := K) x y) := by rw [← hxy]
        _ = aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y t) := by
              rw [aMul_comm t x, aMul_assoc, ← aMul_assoc t x y, aMul_comm t x, aMul_assoc, ← aMul_assoc, aMul_comm t y]
    have m3 : aMul (K := K) (aMul (K := K) t t) (aMul (K := K) z z) =
              aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y y) := by
      calc aMul (K := K) (aMul (K := K) t t) (aMul (K := K) z z)
          = aMul (K := K) (aMul (K := K) z t) (aMul (K := K) z t) := by
              rw [aMul_assoc, ← aMul_assoc t z z, aMul_comm t z, aMul_assoc z t z, aMul_comm t z, ← aMul_assoc, aMul_comm t z]
        _ = aMul (K := K) (aMul (K := K) x y) (aMul (K := K) x y) := by rw [← hxy]
        _ = aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y y) := by
              rw [aMul_assoc, ← aMul_assoc y x y, aMul_comm y x, aMul_assoc, ← aMul_assoc]
    rw [m1, m2, m3, h_txy] at hA
    -- Reorder LHS of hA to match LHS of hB
    have hord : aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) t t)))
                  (aAdd (K := K) (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y t))
                                 (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y t))))
                  (aSmul a (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y y))) =
                aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y y)))
                  (aAdd (K := K) (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y t))
                                 (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) y t))))
                  (aSmul b (aMul (K := K) (aMul (K := K) x x) (aMul (K := K) t t))) := aAdd_swap3 _ _ _
    rw [hord, hB] at hA
    exact hA
  have h_eq2 : aAdd (K := K) (aMul (K := K) (aMul (K := K) x z) z) (aMul (K := K) (aMul (K := K) x x) y) =
               aMul (K := K) (aMul (K := K) t x) y := by
    have hA := congrArg (aMul (K := K) (aMul (K := K) t y)) hp2
    have hB := congrArg (aMul (K := K) (aMul (K := K) x z)) hp4
    rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aSmul_mul_right, aSmul_mul_right] at hA
    rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib, aSmul_mul_right, aSmul_mul_right] at hB
    have n1 : aMul (K := K) (aMul (K := K) t y) (aMul (K := K) x x) =
              aMul (K := K) (aMul (K := K) x z) (aMul (K := K) t t) := by
      calc aMul (K := K) (aMul (K := K) t y) (aMul (K := K) x x)
          = aMul (K := K) (aMul (K := K) t x) (aMul (K := K) x y) := by
              rw [aMul_assoc, ← aMul_assoc y x x, aMul_comm y x, aMul_assoc x y x, aMul_comm y x, ← aMul_assoc]
        _ = aMul (K := K) (aMul (K := K) t x) (aMul (K := K) z t) := by rw [hxy]
        _ = aMul (K := K) (aMul (K := K) x z) (aMul (K := K) t t) := by
              rw [aMul_comm t x, aMul_assoc, ← aMul_assoc t z t, aMul_comm t z, aMul_assoc, ← aMul_assoc]
    have n2 : aMul (K := K) (aMul (K := K) t y) (aMul (K := K) x z) =
              aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y t) := by
      rw [aMul_comm (aMul (K := K) t y), aMul_comm t y]
    have n3 : aMul (K := K) (aMul (K := K) t y) (aMul (K := K) z z) =
              aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y y) := by
      calc aMul (K := K) (aMul (K := K) t y) (aMul (K := K) z z)
          = aMul (K := K) (aMul (K := K) y z) (aMul (K := K) z t) := by
              rw [aMul_comm t y, aMul_assoc, ← aMul_assoc t z z, aMul_comm t z, aMul_assoc z t z, aMul_comm t z, ← aMul_assoc]
        _ = aMul (K := K) (aMul (K := K) y z) (aMul (K := K) x y) := by rw [← hxy]
        _ = aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y y) := by
              rw [aMul_comm y z, aMul_assoc, ← aMul_assoc y x y, aMul_comm y x, aMul_assoc, ← aMul_assoc, aMul_comm z x]
    have n4 : aMul (K := K) (aMul (K := K) t y) x = aMul (K := K) (aMul (K := K) t x) y := by
      rw [aMul_assoc, aMul_comm y x, ← aMul_assoc]
    have n5 : aMul (K := K) (aMul (K := K) x z) t = aMul (K := K) (aMul (K := K) x x) y := by
      rw [aMul_assoc, ← hxy, ← aMul_assoc]
    rw [n1, n2, n3, n4] at hA
    rw [n5] at hB
    have hord : aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) t t)))
                  (aAdd (K := K) (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y t))
                                 (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y t))))
                  (aSmul b (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y y))) =
                aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y y)))
                  (aAdd (K := K) (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y t))
                                 (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) y t))))
                  (aSmul a (aMul (K := K) (aMul (K := K) x z) (aMul (K := K) t t))) := aAdd_swap3 _ _ _
    rw [hord, hB] at hA
    exact hA
  have hcube : aMul (K := K) (aMul (K := K) x x) x = aMul (K := K) (aMul (K := K) x z) z :=
    aAdd_right_cancel (K := K) (h_eq1.trans h_eq2.symm)
  -- Step 2: x*p1 and x*p2 give x*z = x*x, hence z*z = x*x, hence z = x
  have hx2_eq_xz : aMul (K := K) x z = aMul (K := K) x x := by
    have h1 := congrArg (aMul (K := K) x) hp1
    have h2 := congrArg (aMul (K := K) x) hp2
    rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aSmul_mul_right, aSmul_mul_right] at h1 h2
    have hc1 : aMul (K := K) x (aMul (K := K) x x) = aMul (K := K) (aMul (K := K) x x) x := (aMul_assoc _ _ _).symm
    have hc2 : aMul (K := K) x (aMul (K := K) z z) = aMul (K := K) (aMul (K := K) x z) z := (aMul_assoc _ _ _).symm
    rw [hc1, hc2, ← hcube] at h1 h2
    have hord : aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) (aMul (K := K) x x) x))
                  (aAdd (K := K) (aMul (K := K) x (aMul (K := K) x z)) (aMul (K := K) x (aMul (K := K) x z))))
                  (aSmul a (aMul (K := K) (aMul (K := K) x x) x)) =
                aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) (aMul (K := K) x x) x))
                  (aAdd (K := K) (aMul (K := K) x (aMul (K := K) x z)) (aMul (K := K) x (aMul (K := K) x z))))
                  (aSmul b (aMul (K := K) (aMul (K := K) x x) x)) := aAdd_swap3 _ _ _
    rw [hord, h2] at h1
    exact h1.symm
  have hz2_eq_x2 : aMul (K := K) z z = aMul (K := K) x x := by
    have hs := congrArg (InvolutionAlg.star (K := K)) hx2_eq_xz
    rw [aStar_mul, aStar_mul, aStar_star] at hs
    change aMul (K := K) z x = aMul (K := K) z z at hs
    rw [aMul_comm z x, hx2_eq_xz] at hs
    exact hs.symm
  have hz_eq_x : z = x := by
    rw [hz2_eq_x2] at hp1 hp2
    have hord : aAdd (K := K) (aAdd (K := K) (aSmul b (aMul (K := K) x x))
                  (aAdd (K := K) (aMul (K := K) x z) (aMul (K := K) x z)))
                  (aSmul a (aMul (K := K) x x)) =
                aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) x x))
                  (aAdd (K := K) (aMul (K := K) x z) (aMul (K := K) x z)))
                  (aSmul b (aMul (K := K) x x)) := aAdd_swap3 _ _ _
    rw [hord, hp2] at hp1
    exact hp1.symm
  -- Step 3: Substitute z = x into hp2, hp3, hp4, hp5
  rw [hz_eq_x] at hp2 hp3 hp4
  let two : K := KField.add KField.one KField.one
  let s : K := KField.add (KField.add a b) KField.one
  have hq1 : aSmul (KField.add s KField.one) (aMul (K := K) x x) = x := by
    have h1 : aAdd (K := K) (aSmul a (aMul (K := K) x x)) (aSmul b (aMul (K := K) x x)) =
              aSmul (KField.add a b) (aMul (K := K) x x) := (aAdd_smul a b _).symm
    have h2 : aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x x) =
              aSmul two (aMul (K := K) x x) := by
      unfold two; rw [aAdd_smul, aOne_smul]
    calc aSmul (KField.add s KField.one) (aMul (K := K) x x)
        = aAdd (K := K) (aSmul (KField.add a b) (aMul (K := K) x x))
            (aSmul two (aMul (K := K) x x)) := by
            unfold s two
            rw [KField.add_assoc, aAdd_smul]
      _ = aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) x x)) (aSmul b (aMul (K := K) x x)))
            (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x x)) := by rw [h1, h2]
      _ = aAdd (K := K) (aAdd (K := K) (aSmul a (aMul (K := K) x x))
            (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x x)))
            (aSmul b (aMul (K := K) x x)) := by
            rw [aAdd_assoc, aAdd_comm (aSmul b _), ← aAdd_assoc]
      _ = x := hp2
  have hq2 : aAdd (K := K) (aSmul s (aMul (K := K) x y)) (aMul (K := K) x t) = aZero (K := K) := by
    unfold s
    rw [aAdd_smul, aOne_smul]
    calc aAdd (K := K) (aAdd (K := K) (aSmul (KField.add a b) (aMul (K := K) x y)) (aMul (K := K) x y)) (aMul (K := K) x t)
        = aAdd (K := K) (aAdd (K := K) (aSmul (KField.add a b) (aMul (K := K) x y)) (aMul (K := K) x t)) (aMul (K := K) x y) := by
            rw [aAdd_assoc, aAdd_comm (aMul (K := K) x y) (aMul (K := K) x t), ← aAdd_assoc]
      _ = aZero (K := K) := hp3
  have hq2s : aAdd (K := K) (aSmul s (aMul (K := K) x t)) (aMul (K := K) x y) = aZero (K := K) := by
    have hs := congrArg (InvolutionAlg.star (K := K)) hq2
    rw [aStar_add, aStar_smul, aStar_mul, aStar_mul,
        InvolutionAlg.star_zero] at hs
    change aAdd (K := K) (aSmul s (aMul (K := K) z t)) (aMul (K := K) z (InvolutionAlg.star (K := K) t)) = aZero (K := K) at hs
    have htt : InvolutionAlg.star (K := K) t = y := aStar_star (K := K) y
    rw [hz_eq_x, htt] at hs
    exact hs
  -- Step 4: Case split on s*s = 1 vs s*s ≠ 1
  by_cases hs2 : KField.mul s s = KField.one
  · -- Either s = -1 or s = 1
    have hfac : KField.mul (KField.sub s KField.one) (KField.add s KField.one) = KField.zero := by
      unfold KField.sub
      rw [KField.right_distrib, KField.left_distrib, KField.neg_mul, KField.one_mul,
          KField.mul_one, hs2, KField.neg_add_rev]
      calc KField.add (KField.add KField.one s) (KField.add (KField.neg s) (KField.neg KField.one))
          = KField.add KField.one (KField.add (KField.add s (KField.neg s)) (KField.neg KField.one)) := by
              rw [KField.add_assoc, ← KField.add_assoc s]
        _ = KField.add KField.one (KField.neg KField.one) := by rw [KField.add_neg, KField.zero_add]
        _ = KField.zero := KField.add_neg _
    cases KField.mul_eq_zero hfac with
    | inr hs_neg1 =>
      -- s + 1 = 0 => x = 0 immediately from hq1
      rw [hs_neg1, aZero_smul] at hq1
      exact hq1.symm
    | inl hs_one_sub =>
      have hs1 : s = KField.one := KField.eq_of_sub_eq_zero hs_one_sub
      -- Then a + b = 0, b = -a, s + 1 = 2, x*(t + y) = 0
      have hab0 : KField.add a b = KField.zero := by
        have h : KField.add (KField.add a b) KField.one = KField.add KField.zero KField.one := by
          rw [KField.zero_add]; exact hs1
        exact KField.add_right_cancel h
      have hb_neg : b = KField.neg a := KField.neg_eq_of_add_eq_zero hab0
      have hx_yt : aAdd (K := K) (aMul (K := K) x y) (aMul (K := K) x t) = aZero (K := K) := by
        rw [hs1, aOne_smul] at hq2; exact hq2
      have hx_t2_y2 : aSub (K := K) (aMul (K := K) x (aMul (K := K) t t))
                                    (aMul (K := K) x (aMul (K := K) y y)) = aZero (K := K) := by
        have hmul : aMul (K := K) (aAdd (K := K) (aMul (K := K) x y) (aMul (K := K) x t))
                                  (aSub (K := K) t y) = aZero (K := K) := by
          rw [hx_yt, aZero_mul]
        unfold aSub at hmul ⊢
        rw [aRight_distrib, aLeft_distrib, aLeft_distrib, aMul_neg, aMul_neg] at hmul
        have c1 : aMul (K := K) (aMul (K := K) x y) t = aMul (K := K) (aMul (K := K) x t) y := by
          rw [aMul_assoc, aMul_comm y t, ← aMul_assoc]
        rw [c1] at hmul
        -- (xty + (-xyy)) + (xtt + (-xty)) = xtt + (-xyy)
        let u := aMul (K := K) (aMul (K := K) x t) y
        let v := aNeg (K := K) (aMul (K := K) (aMul (K := K) x y) y)
        let w := aMul (K := K) (aMul (K := K) x t) t
        have hsimp' : aAdd (K := K) (aAdd (K := K) u v) (aAdd (K := K) w (aNeg (K := K) u)) =
                      aAdd (K := K) w v := by
          calc aAdd (K := K) (aAdd (K := K) u v) (aAdd (K := K) w (aNeg (K := K) u))
              = aAdd (K := K) u (aAdd (K := K) v (aAdd (K := K) (aNeg (K := K) u) w)) := by
                  rw [aAdd_assoc, aAdd_comm w (aNeg (K := K) u)]
            _ = aAdd (K := K) u (aAdd (K := K) (aNeg (K := K) u) (aAdd (K := K) v w)) := by
                  rw [← aAdd_assoc v, aAdd_comm v (aNeg (K := K) u), aAdd_assoc]
            _ = aAdd (K := K) (aAdd (K := K) u (aNeg (K := K) u)) (aAdd (K := K) w v) := by
                  rw [← aAdd_assoc, aAdd_comm v w]
            _ = aAdd (K := K) w v := by rw [aAdd_neg, aZero_add]
        change aAdd (K := K) (aAdd (K := K) u v) (aAdd (K := K) w (aNeg (K := K) u)) = aZero (K := K) at hmul
        rw [hsimp'] at hmul
        change aAdd (K := K) (aMul (K := K) (aMul (K := K) x t) t)
          (aNeg (K := K) (aMul (K := K) (aMul (K := K) x y) y)) = aZero (K := K) at hmul
        rw [aMul_assoc, aMul_assoc] at hmul
        exact hmul
      have hx_t2_eq_y2 : aMul (K := K) x (aMul (K := K) t t) = aMul (K := K) x (aMul (K := K) y y) :=
        aEq_of_sub_eq_zero (K := K) hx_t2_y2
      -- Multiply hp4 and hp5 by x: the a and b = -a terms cancel!
      have hx4 : aAdd (K := K) (aMul (K := K) x (aMul (K := K) y t)) (aMul (K := K) x (aMul (K := K) y t)) =
                 aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x t) := by
        have h := congrArg (aMul (K := K) x) hp4
        rw [hb_neg, aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib,
            aSmul_mul_right, aSmul_mul_right, aNeg_smul, hx_t2_eq_y2] at h
        rw [aAdd_assoc, aAdd_comm (aAdd (K := K) _ _) (aSmul a _), ← aAdd_assoc, aNeg_add, aZero_add] at h
        exact h
      have hx5 : aAdd (K := K) (aMul (K := K) x (aMul (K := K) y t)) (aMul (K := K) x (aMul (K := K) y t)) =
                 aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x y) := by
        have h := congrArg (aMul (K := K) x) hp5
        rw [hb_neg, aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib,
            aSmul_mul_right, aSmul_mul_right, aNeg_smul, hx_t2_eq_y2] at h
        rw [aAdd_assoc, aAdd_comm (aAdd (K := K) _ _) (aNeg (K := K) _), ← aAdd_assoc, aAdd_neg, aZero_add] at h
        exact h
      have hxt_eq_xy : aMul (K := K) x t = aMul (K := K) x y :=
        aAdd_left_cancel (K := K) (hx4.symm.trans hx5)
      have h2xt : aAdd (K := K) (aMul (K := K) x t) (aMul (K := K) x t) = aZero (K := K) := by
        rw [← hxt_eq_xy] at hx_yt; exact hx_yt
      -- Add hx4 to itself: LHS = (2xt)*(2y) = 0, RHS = 2x^2 + 2xt = 2x^2
      have h2x2 : aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x x) = aZero (K := K) := by
        have hsum : aAdd (K := K)
            (aAdd (K := K) (aMul (K := K) x (aMul (K := K) y t)) (aMul (K := K) x (aMul (K := K) y t)))
            (aAdd (K := K) (aMul (K := K) x (aMul (K := K) y t)) (aMul (K := K) x (aMul (K := K) y t))) =
            aAdd (K := K)
            (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x t))
            (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x t)) := by
          rw [hx4]
        have hlhs : aAdd (K := K) (aMul (K := K) x (aMul (K := K) y t)) (aMul (K := K) x (aMul (K := K) y t)) =
                    aZero (K := K) := by
          have hm : aMul (K := K) x (aMul (K := K) y t) = aMul (K := K) (aMul (K := K) x t) y := by
            rw [aMul_comm y t, ← aMul_assoc]
          rw [hm, ← aRight_distrib, h2xt, aZero_mul]
        rw [hlhs, aZero_add] at hsum
        have hrhs : aAdd (K := K) (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x t))
                      (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x t)) =
                    aAdd (K := K) (aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x x))
                      (aAdd (K := K) (aMul (K := K) x t) (aMul (K := K) x t)) := by
          let p := aMul (K := K) x x
          let q := aMul (K := K) x t
          calc aAdd (K := K) (aAdd (K := K) p q) (aAdd (K := K) p q)
              = aAdd (K := K) p (aAdd (K := K) q (aAdd (K := K) p q)) := aAdd_assoc _ _ _
            _ = aAdd (K := K) p (aAdd (K := K) (aAdd (K := K) q p) q) := by rw [aAdd_assoc]
            _ = aAdd (K := K) p (aAdd (K := K) (aAdd (K := K) p q) q) := by rw [aAdd_comm q p]
            _ = aAdd (K := K) p (aAdd (K := K) p (aAdd (K := K) q q)) := by rw [aAdd_assoc]
            _ = aAdd (K := K) (aAdd (K := K) p p) (aAdd (K := K) q q) := (aAdd_assoc _ _ _).symm
        rw [hrhs, h2xt, aAdd_zero] at hsum
        exact hsum.symm
      rw [hs1, aAdd_smul, aOne_smul, h2x2] at hq1
      exact hq1.symm
  · -- s*s ≠ 1: (1 - s^2)*(xy) = 0 => xy = 0 and xt = 0 => x^2 = 0 => x = 0
    have h1ms2 : KField.sub KField.one (KField.mul s s) ≠ KField.zero :=
      KField.sub_ne_zero_of_ne (Ne.symm hs2)
    have hxy0 : aMul (K := K) x y = aZero (K := K) := by
      apply aSmul_eq_zero_imp (c := KField.sub KField.one (KField.mul s s)) h1ms2
      rw [aSub_smul, aOne_smul, aMul_smul]
      have hxt_neg : aMul (K := K) x t = aNeg (K := K) (aSmul s (aMul (K := K) x y)) :=
        aNeg_eq_of_add_eq_zero (K := K) hq2
      rw [hxt_neg, aSmul_neg] at hq2s
      unfold aSub
      rw [aAdd_comm]
      exact hq2s
    have hxt0 : aMul (K := K) x t = aZero (K := K) := by
      rw [hxy0, aSmul_zero, aZero_add] at hq2; exact hq2
    have hx2_0 : aMul (K := K) x x = aZero (K := K) := by
      have h := congrArg (aMul (K := K) x) hp4
      rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib,
          aSmul_mul_right, aSmul_mul_right] at h
      have m1 : aMul (K := K) x (aMul (K := K) y y) = aZero (K := K) := by
        rw [← aMul_assoc, hxy0, aZero_mul]
      have m2 : aMul (K := K) x (aMul (K := K) y t) = aZero (K := K) := by
        rw [← aMul_assoc, hxy0, aZero_mul]
      have m3 : aMul (K := K) x (aMul (K := K) t t) = aZero (K := K) := by
        rw [← aMul_assoc, hxt0, aZero_mul]
      rw [m1, m2, m3, hxt0, aSmul_zero, aSmul_zero, aZero_add, aZero_add, aAdd_zero, aAdd_zero] at h
      exact h.symm
    rw [hx2_0, aSmul_zero] at hq1
    exact hq1.symm

/-- Core obstruction theorem: any associative commutative representation of A_{3,1}
    (and hence of E3) sends e0 to 0 over EVERY field K and for EVERY p. -/
theorem a31_rep_kills_x {K : Type} [KField K] {X : Type} [InvolutionAlg K X]
    (p : RepPoly K) (x y : X)
    (hx : evalP p x x = x)
    (hy : evalP p y y = aAdd (K := K) x y)
    (hxy : evalP p x y = aZero (K := K))
    (hyx : evalP p y x = aZero (K := K)) :
    x = aZero (K := K) := by
  rcases p with ⟨l0, l1, l2, l3⟩
  let p : RepPoly K := ⟨l0, l1, l2, l3⟩
  let z := InvolutionAlg.star (K := K) x
  let t := InvolutionAlg.star (K := K) y
  have hz : evalP p z z = z := by
    have h := congrArg (InvolutionAlg.star (K := K)) hx
    rw [star_evalP] at h; exact h
  have ht : evalP p t t = aAdd (K := K) z t := by
    have h := congrArg (InvolutionAlg.star (K := K)) hy
    rw [star_evalP, aStar_add] at h; exact h
  have hzt : evalP p z t = aZero (K := K) := by
    have h := congrArg (InvolutionAlg.star (K := K)) hxy
    rw [star_evalP, InvolutionAlg.star_zero] at h; exact h
  have htz : evalP p t z = aZero (K := K) := by
    have h := congrArg (InvolutionAlg.star (K := K)) hyx
    rw [star_evalP, InvolutionAlg.star_zero] at h; exact h
  let lam := KField.add (KField.add l0 l1) (KField.add l2 l3)
  -- Helper: when u* = u and v* = v, evalP p u v = lam • (u * v)
  have evalP_sym : ∀ u v : X, InvolutionAlg.star (K := K) u = u →
      InvolutionAlg.star (K := K) v = v →
      evalP p u v = aSmul lam (aMul (K := K) u v) := by
    intro u v hu hv
    unfold evalP lam
    rw [hu, hv, aAdd_smul, aAdd_smul, aAdd_smul]
  -- Case 1: l0 = l3
  by_cases h03 : l0 = l3
  · have hzx : z = x := by
      have h1 : evalP p x x = evalP p z z := by
        unfold evalP; rw [aStar_star]
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x x)) (aSmul l1 (aMul (K := K) x z)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) z x)) (aSmul l3 (aMul (K := K) z z))) =
               aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) z z)) (aSmul l1 (aMul (K := K) z x)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) x z)) (aSmul l3 (aMul (K := K) x x)))
        rw [h03, aMul_comm z x]
        let A := aSmul l3 (aMul (K := K) x x)
        let B := aSmul l1 (aMul (K := K) x z)
        let C := aSmul l2 (aMul (K := K) x z)
        let D := aSmul l3 (aMul (K := K) z z)
        calc aAdd (K := K) (aAdd (K := K) A B) (aAdd (K := K) C D)
            = aAdd (K := K) D (aAdd (K := K) B (aAdd (K := K) C A)) := by
                rw [aAdd_comm (aAdd (K := K) A B), aAdd_assoc, aAdd_comm C, aAdd_assoc, aAdd_comm A B,
                    aAdd_assoc, aAdd_comm A C]
          _ = aAdd (K := K) (aAdd (K := K) D B) (aAdd (K := K) C A) := (aAdd_assoc _ _ _).symm
      rw [hx, hz] at h1; exact h1.symm
    have hty : t = y := by
      have h1 : evalP p y y = evalP p t t := by
        unfold evalP; rw [aStar_star]
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) y y)) (aSmul l1 (aMul (K := K) y t)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) t y)) (aSmul l3 (aMul (K := K) t t))) =
               aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) t t)) (aSmul l1 (aMul (K := K) t y)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) y t)) (aSmul l3 (aMul (K := K) y y)))
        rw [h03, aMul_comm t y]
        let A := aSmul l3 (aMul (K := K) y y)
        let B := aSmul l1 (aMul (K := K) y t)
        let C := aSmul l2 (aMul (K := K) y t)
        let D := aSmul l3 (aMul (K := K) t t)
        calc aAdd (K := K) (aAdd (K := K) A B) (aAdd (K := K) C D)
            = aAdd (K := K) D (aAdd (K := K) B (aAdd (K := K) C A)) := by
                rw [aAdd_comm (aAdd (K := K) A B), aAdd_assoc, aAdd_comm C, aAdd_assoc, aAdd_comm A B,
                    aAdd_assoc, aAdd_comm A C]
          _ = aAdd (K := K) (aAdd (K := K) D B) (aAdd (K := K) C A) := (aAdd_assoc _ _ _).symm
      rw [hy, ht, hzx] at h1
      exact (aAdd_left_cancel (K := K) h1).symm
    have hx' : aSmul lam (aMul (K := K) x x) = x := by rw [← evalP_sym x x hzx hzx]; exact hx
    have hy' : aSmul lam (aMul (K := K) y y) = aAdd (K := K) x y := by rw [← evalP_sym y y hty hty]; exact hy
    have hxy' : aSmul lam (aMul (K := K) x y) = aZero (K := K) := by rw [← evalP_sym x y hzx hty]; exact hxy
    have hm := congrArg (aMul (K := K) (aSmul lam x)) hy'
    rw [aSmul_mul_left, aSmul_mul_right, aLeft_distrib, aSmul_mul_left, aSmul_mul_left, hx', hxy', aAdd_zero] at hm
    have h0 : aSmul lam (aSmul lam (aMul (K := K) x (aMul (K := K) y y))) = aZero (K := K) := by
      rw [← aMul_assoc, ← aSmul_mul_left, hxy', aZero_mul, aSmul_zero]
    rw [h0] at hm; exact hm.symm
  · -- Case 2: l0 ≠ l3. First prove xy = zt from evalP p x y - evalP p t z = (l0 - l3)(xy - zt) = 0
    have hxy_eq_zt : aMul (K := K) x y = aMul (K := K) z t := by
      apply aEq_of_sub_eq_zero (K := K)
      apply aSmul_eq_zero_imp (c := KField.sub l0 l3) (KField.sub_ne_zero_of_ne h03)
      rw [aSub_smul]
      have hdiff : evalP p x y = evalP p t z := hxy.trans htz.symm
      unfold evalP at hdiff
      rw [aStar_star, aStar_star] at hdiff
      change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
               (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) =
             aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) t z)) (aSmul l1 (aMul (K := K) t x)))
               (aAdd (K := K) (aSmul l2 (aMul (K := K) y z)) (aSmul l3 (aMul (K := K) y x))) at hdiff
      rw [aMul_comm t z, aMul_comm t x, aMul_comm y z, aMul_comm y x] at hdiff
      -- Cancel the common middle terms l1*(xt) + l2*(zy)
      let M := aAdd (K := K) (aSmul l1 (aMul (K := K) x t)) (aSmul l2 (aMul (K := K) z y))
      have hre1 : aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
                    (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) =
                  aAdd (K := K) M (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l3 (aMul (K := K) z t))) := by
        let A := aSmul l0 (aMul (K := K) x y)
        let B := aSmul l1 (aMul (K := K) x t)
        let C := aSmul l2 (aMul (K := K) z y)
        let D := aSmul l3 (aMul (K := K) z t)
        calc aAdd (K := K) (aAdd (K := K) A B) (aAdd (K := K) C D)
            = aAdd (K := K) A (aAdd (K := K) (aAdd (K := K) B C) D) := by rw [aAdd_assoc, ← aAdd_assoc B C D]
          _ = aAdd (K := K) (aAdd (K := K) B C) (aAdd (K := K) A D) := by
                rw [← aAdd_assoc, aAdd_comm A (aAdd (K := K) B C), aAdd_assoc]
      have hre2 : aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) z t)) (aSmul l1 (aMul (K := K) x t)))
                    (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) x y))) =
                  aAdd (K := K) M (aAdd (K := K) (aSmul l0 (aMul (K := K) z t)) (aSmul l3 (aMul (K := K) x y))) := by
        let A := aSmul l0 (aMul (K := K) z t)
        let B := aSmul l1 (aMul (K := K) x t)
        let C := aSmul l2 (aMul (K := K) z y)
        let D := aSmul l3 (aMul (K := K) x y)
        calc aAdd (K := K) (aAdd (K := K) A B) (aAdd (K := K) C D)
            = aAdd (K := K) A (aAdd (K := K) (aAdd (K := K) B C) D) := by rw [aAdd_assoc, ← aAdd_assoc B C D]
          _ = aAdd (K := K) (aAdd (K := K) B C) (aAdd (K := K) A D) := by
                rw [← aAdd_assoc, aAdd_comm A (aAdd (K := K) B C), aAdd_assoc]
      rw [hre1, hre2] at hdiff
      have hcand := aAdd_left_cancel (K := K) hdiff
      -- l0*xy + l3*zt = l0*zt + l3*xy => (l0 - l3)*(xy - zt) = 0
      unfold aSub
      rw [aSmul_add, aSmul_neg, aSmul_add, aSmul_neg, aNeg_add_rev, aNeg_neg]
      let p0 := aSmul l0 (aMul (K := K) x y)
      let p3 := aSmul l3 (aMul (K := K) x y)
      let q0 := aSmul l0 (aMul (K := K) z t)
      let q3 := aSmul l3 (aMul (K := K) z t)
      calc aAdd (K := K) (aAdd (K := K) p0 (aNeg (K := K) q0)) (aAdd (K := K) (aNeg (K := K) p3) q3)
          = aAdd (K := K) (aAdd (K := K) p0 q3) (aAdd (K := K) (aNeg (K := K) q0) (aNeg (K := K) p3)) :=
              aAdd_adbc _ _ _ _
        _ = aAdd (K := K) (aAdd (K := K) q0 p3) (aNeg (K := K) (aAdd (K := K) q0 p3)) := by
              rw [hcand, aNeg_add_rev]
        _ = aZero (K := K) := aAdd_neg _
    -- Subcase split on l1 vs l2
    by_cases h12 : l1 = l2
    · -- Subcase 2b & 2c: l1 = l2
      by_cases h1_zero : l1 = KField.zero
      · -- Subcase 2b: l1 = l2 = 0
        have h2_zero : l2 = KField.zero := h12.symm.trans h1_zero
        have hx0 : aAdd (K := K) (aSmul l0 (aMul (K := K) x x)) (aSmul l3 (aMul (K := K) z z)) = x := by
          unfold evalP at hx; rw [h1_zero, h2_zero, aZero_smul, aZero_smul, aAdd_zero, aZero_add] at hx; exact hx
        have hz0 : aAdd (K := K) (aSmul l0 (aMul (K := K) z z)) (aSmul l3 (aMul (K := K) x x)) = z := by
          simp only [evalP, p] at hz; rw [aStar_star, h1_zero, h2_zero, aZero_smul, aZero_smul, aAdd_zero, aZero_add] at hz; exact hz
        have hy0 : aAdd (K := K) (aSmul l0 (aMul (K := K) y y)) (aSmul l3 (aMul (K := K) t t)) = aAdd (K := K) x y := by
          unfold evalP at hy; rw [h1_zero, h2_zero, aZero_smul, aZero_smul, aAdd_zero, aZero_add] at hy; exact hy
        have hxy_sum : aSmul (KField.add l0 l3) (aMul (K := K) x y) = aZero (K := K) := by
          unfold evalP at hxy; rw [h1_zero, h2_zero, aZero_smul, aZero_smul, aAdd_zero, aZero_add] at hxy
          change aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l3 (aMul (K := K) z t)) = aZero (K := K) at hxy
          rw [← hxy_eq_zt, ← aAdd_smul] at hxy; exact hxy
        by_cases h03sum : KField.add l0 l3 = KField.zero
        · -- l0 + l3 = 0 => x + z = 0 => z = -x => z^2 = x^2 => x = (l0 + l3)*x^2 = 0
          have hxz0 : aAdd (K := K) x z = aZero (K := K) := by
            calc aAdd (K := K) x z
                = aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x x)) (aSmul l3 (aMul (K := K) z z)))
                    (aAdd (K := K) (aSmul l0 (aMul (K := K) z z)) (aSmul l3 (aMul (K := K) x x))) := by rw [hx0, hz0]
              _ = aAdd (K := K) (aSmul (KField.add l0 l3) (aMul (K := K) x x))
                    (aSmul (KField.add l0 l3) (aMul (K := K) z z)) := by
                    rw [aAdd_smul, aAdd_smul]
                    have h := aAdd_adbc (K := K) (aSmul l0 (aMul (K := K) x x)) (aSmul l3 (aMul (K := K) z z))
                                                 (aSmul l0 (aMul (K := K) z z)) (aSmul l3 (aMul (K := K) x x))
                    rw [aAdd_comm (aSmul l3 (aMul (K := K) z z)) (aSmul l0 (aMul (K := K) z z))] at h
                    exact h
              _ = aZero (K := K) := by rw [h03sum, aZero_smul, aZero_smul, aZero_add]
          have hz_neg : z = aNeg (K := K) x := aNeg_eq_of_add_eq_zero (K := K) hxz0
          rw [hz_neg, aNeg_mul, aMul_neg, aNeg_neg, ← aAdd_smul, h03sum, aZero_smul] at hx0
          exact hx0.symm
        · -- l0 + l3 ≠ 0 => xy = 0
          have hxy0 : aMul (K := K) x y = aZero (K := K) := aSmul_eq_zero_imp h03sum hxy_sum
          by_cases hl3 : l3 = KField.zero
          · rw [hl3, aZero_smul, aAdd_zero] at hx0 hy0
            have hm := congrArg (aMul (K := K) x) hy0
            rw [aSmul_mul_right, aLeft_distrib, ← aMul_assoc, hxy0, aZero_mul, aSmul_zero, aAdd_zero] at hm
            rw [← hm, aSmul_zero] at hx0; exact hx0.symm
          · have hz2y : aMul (K := K) (aMul (K := K) z z) y = aZero (K := K) := by
              apply aSmul_eq_zero_imp hl3
              have hm := congrArg (fun u => aMul (K := K) u y) hx0
              rw [aRight_distrib, aSmul_mul_left, aSmul_mul_left, aMul_assoc, hxy0, aMul_zero, aSmul_zero, aZero_add] at hm
              exact hm
            have hzy0 : aMul (K := K) z y = aZero (K := K) := by
              have hm := congrArg (fun u => aMul (K := K) u y) hz0
              rw [aRight_distrib, aSmul_mul_left, aSmul_mul_left, hz2y, aSmul_zero, aZero_add,
                  aMul_assoc, hxy0, aMul_zero, aSmul_zero] at hm
              exact hm.symm
            have hxt0 : aMul (K := K) x t = aZero (K := K) := by
              have hs := congrArg (InvolutionAlg.star (K := K)) hzy0
              rw [aStar_mul, aStar_star, InvolutionAlg.star_zero] at hs
              exact hs
            have hx2_0 : aMul (K := K) x x = aZero (K := K) := by
              have hm := congrArg (aMul (K := K) x) hy0
              rw [aLeft_distrib, aLeft_distrib, aSmul_mul_right, aSmul_mul_right] at hm
              have m1 : aMul (K := K) x (aMul (K := K) y y) = aZero (K := K) := by rw [← aMul_assoc, hxy0, aZero_mul]
              have m2 : aMul (K := K) x (aMul (K := K) t t) = aZero (K := K) := by rw [← aMul_assoc, hxt0, aZero_mul]
              rw [m1, m2, hxy0, aSmul_zero, aSmul_zero, aZero_add, aAdd_zero] at hm
              exact hm.symm
            have hz2_0 : aMul (K := K) z z = aZero (K := K) := by
              have hs := congrArg (InvolutionAlg.star (K := K)) hx2_0
              rw [aStar_mul, InvolutionAlg.star_zero] at hs; exact hs
            rw [hx2_0, hz2_0, aSmul_zero, aSmul_zero, aZero_add] at hx0
            exact hx0.symm
      · -- Subcase 2c: l1 = l2 = c ≠ 0. Rescale x' = c•x, y' = c•y and apply a31_normalized_kills_x!
        let c := l1
        let a := KField.mul (KField.inv c) l0
        let b := KField.mul (KField.inv c) l3
        have hca : KField.mul c a = l0 := by
          unfold a; rw [← KField.mul_assoc, KField.mul_inv c h1_zero, KField.one_mul]
        have hcb : KField.mul c b = l3 := by
          unfold b; rw [← KField.mul_assoc, KField.mul_inv c h1_zero, KField.one_mul]
        have hab : a ≠ b := by
          intro h; apply h03; rw [← hca, ← hcb, h]
        let x' := aSmul c x
        let y' := aSmul c y
        have hzx' : InvolutionAlg.star (K := K) x' = aSmul c z := aStar_smul (K := K) c x
        have hty' : InvolutionAlg.star (K := K) y' = aSmul c t := aStar_smul (K := K) c y
        have hscale : ∀ (k : K) (u v : X),
            aSmul k (aMul (K := K) (aSmul c u) (aSmul c v)) = aSmul c (aSmul (KField.mul c k) (aMul (K := K) u v)) := by
          intro k u v
          rw [aSmul_mul_left, aSmul_mul_right, ← aMul_smul, ← aMul_smul, ← aMul_smul,
              KField.mul_comm (KField.mul k c) c, KField.mul_comm k c]
        have hscale1 : ∀ (u v : X),
            aMul (K := K) (aSmul c u) (aSmul c v) = aSmul c (aSmul c (aMul (K := K) u v)) := by
          intro u v
          rw [aSmul_mul_left, aSmul_mul_right]
        have h2c : ∀ (u : X), aAdd (K := K) (aSmul c (aSmul c u)) (aSmul c (aSmul c u)) =
            aSmul c (aAdd (K := K) (aSmul c u) (aSmul c u)) := fun u => (aSmul_add c _ _).symm
        have hreassoc4 : ∀ A B C D : X,
            aAdd (K := K) (aAdd (K := K) A (aAdd (K := K) B C)) D =
              aAdd (K := K) (aAdd (K := K) A B) (aAdd (K := K) C D) := fun A B C D => by
          rw [← aAdd_assoc A B C, aAdd_assoc (aAdd (K := K) A B) C D]
        have hx'0 : x' = aZero (K := K) := by
          apply a31_normalized_kills_x a b hab x' y'
          · -- hp1 (from hz scaled by c)
            rw [hzx', hscale b x x, hscale1 x z, h2c, hscale a z z, hcb, hca, ← aSmul_add, ← aSmul_add]
            apply congrArg (aSmul c)
            unfold evalP at hz; rw [aStar_star] at hz
            change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) z z)) (aSmul l1 (aMul (K := K) z x)))
                     (aAdd (K := K) (aSmul l2 (aMul (K := K) x z)) (aSmul l3 (aMul (K := K) x x))) = z at hz
            rw [← h12, aMul_comm z x] at hz
            rw [aAdd_swap3, hreassoc4]
            exact hz
          · -- hp2 (from hx scaled by c)
            rw [hzx', hscale a x x, hscale1 x z, h2c, hscale b z z, hca, hcb, ← aSmul_add, ← aSmul_add]
            apply congrArg (aSmul c)
            unfold evalP at hx
            change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x x)) (aSmul l1 (aMul (K := K) x z)))
                     (aAdd (K := K) (aSmul l2 (aMul (K := K) z x)) (aSmul l3 (aMul (K := K) z z))) = x at hx
            rw [← h12, aMul_comm z x] at hx
            rw [hreassoc4]
            exact hx
          · -- hp3 (from hxy scaled by c, using xy = zt)
            rw [hzx', hty', hscale (KField.add a b) x y, hscale1 x t, hscale1 z y,
                KField.left_distrib, hca, hcb, aAdd_smul]
            rw [← aSmul_add, ← aSmul_add]
            have h0 : aAdd (K := K) (aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l3 (aMul (K := K) x y)))
                        (aSmul c (aMul (K := K) x t))) (aSmul c (aMul (K := K) z y)) = aZero (K := K) := by
              unfold evalP at hxy
              change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
                       (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) = aZero (K := K) at hxy
              rw [← h12, ← hxy_eq_zt] at hxy
              let A := aSmul l0 (aMul (K := K) x y)
              let B := aSmul c (aMul (K := K) x t)
              let C := aSmul c (aMul (K := K) z y)
              let D := aSmul l3 (aMul (K := K) x y)
              calc aAdd (K := K) (aAdd (K := K) (aAdd (K := K) A D) B) C
                  = aAdd (K := K) (aAdd (K := K) A B) (aAdd (K := K) C D) := by
                      rw [aAdd_assoc A D B, aAdd_comm D B, ← aAdd_assoc A B D, aAdd_assoc, aAdd_comm D C]
                _ = aZero (K := K) := hxy
            rw [h0, aSmul_zero]
          · -- hp4 (from ht scaled by c)
            rw [hzx', hty', hscale b y y, hscale1 y t, h2c, hscale a t t, hcb, hca, ← aSmul_add, ← aSmul_add, ← aSmul_add c z t]
            apply congrArg (aSmul c)
            unfold evalP at ht; rw [aStar_star] at ht
            change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) t t)) (aSmul l1 (aMul (K := K) t y)))
                     (aAdd (K := K) (aSmul l2 (aMul (K := K) y t)) (aSmul l3 (aMul (K := K) y y))) =
                   aAdd (K := K) z t at ht
            rw [← h12, aMul_comm t y] at ht
            rw [aAdd_swap3, hreassoc4]
            exact ht
          · -- hp5 (from hy scaled by c)
            rw [hty', hscale a y y, hscale1 y t, h2c, hscale b t t, hca, hcb, ← aSmul_add, ← aSmul_add]
            change aSmul c _ = aAdd (K := K) (aSmul c x) (aSmul c y)
            rw [← aSmul_add c x y]
            apply congrArg (aSmul c)
            unfold evalP at hy
            change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) y y)) (aSmul l1 (aMul (K := K) y t)))
                     (aAdd (K := K) (aSmul l2 (aMul (K := K) t y)) (aSmul l3 (aMul (K := K) t t))) =
                   aAdd (K := K) x y at hy
            rw [← h12, aMul_comm t y] at hy
            rw [hreassoc4]
            exact hy
          · -- hxy'
            rw [hzx', hty', hscale1 x y, hscale1 z t, hxy_eq_zt]
        exact aSmul_eq_zero_imp h1_zero hx'0
    · -- Subcase 2a: l0 ≠ l3 and l1 ≠ l2
      have hxt_eq_zy : aMul (K := K) x t = aMul (K := K) z y := by
        apply aEq_of_sub_eq_zero (K := K)
        apply aSmul_eq_zero_imp (c := KField.sub l1 l2) (KField.sub_ne_zero_of_ne h12)
        have hdiff : evalP p x y = evalP p y x := hxy.trans hyx.symm
        unfold evalP at hdiff
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) =
               aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) y x)) (aSmul l1 (aMul (K := K) y z)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) t x)) (aSmul l3 (aMul (K := K) t z))) at hdiff
        rw [aMul_comm y x, aMul_comm y z, aMul_comm t x, aMul_comm t z] at hdiff
        let M := aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l3 (aMul (K := K) z t))
        have hre1 : aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
                      (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) =
                    aAdd (K := K) M (aAdd (K := K) (aSmul l1 (aMul (K := K) x t)) (aSmul l2 (aMul (K := K) z y))) :=
          aAdd_adbc _ _ _ _
        have hre2 : aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) z y)))
                      (aAdd (K := K) (aSmul l2 (aMul (K := K) x t)) (aSmul l3 (aMul (K := K) z t))) =
                    aAdd (K := K) M (aAdd (K := K) (aSmul l1 (aMul (K := K) z y)) (aSmul l2 (aMul (K := K) x t))) :=
          aAdd_adbc _ _ _ _
        rw [hre1, hre2] at hdiff
        have hcand := aAdd_left_cancel (K := K) hdiff
        rw [aSub_smul]; unfold aSub
        rw [aSmul_add, aSmul_neg, aSmul_add, aSmul_neg, aNeg_add_rev, aNeg_neg]
        let p1 := aSmul l1 (aMul (K := K) x t)
        let p2 := aSmul l2 (aMul (K := K) x t)
        let q1 := aSmul l1 (aMul (K := K) z y)
        let q2 := aSmul l2 (aMul (K := K) z y)
        calc aAdd (K := K) (aAdd (K := K) p1 (aNeg (K := K) q1)) (aAdd (K := K) (aNeg (K := K) p2) q2)
            = aAdd (K := K) (aAdd (K := K) p1 q2) (aAdd (K := K) (aNeg (K := K) q1) (aNeg (K := K) p2)) :=
                aAdd_adbc _ _ _ _
          _ = aAdd (K := K) (aAdd (K := K) q1 p2) (aNeg (K := K) (aAdd (K := K) q1 p2)) := by
                rw [hcand, aNeg_add_rev]
          _ = aZero (K := K) := aAdd_neg _
      -- Next: z*y^2 = z*t^2
      have hzy2_eq_zt2 : aMul (K := K) z (aMul (K := K) y y) = aMul (K := K) z (aMul (K := K) t t) := by
        calc aMul (K := K) z (aMul (K := K) y y)
            = aMul (K := K) (aMul (K := K) z y) y := (aMul_assoc _ _ _).symm
          _ = aMul (K := K) (aMul (K := K) x t) y := by rw [← hxt_eq_zy]
          _ = aMul (K := K) (aMul (K := K) x y) t := by rw [aMul_assoc, aMul_comm t y, ← aMul_assoc]
          _ = aMul (K := K) (aMul (K := K) z t) t := by rw [hxy_eq_zt]
          _ = aMul (K := K) z (aMul (K := K) t t) := aMul_assoc _ _ _
      -- From hxy = 0 with xy = zt and xt = zy: (l0+l3)*zt + (l1+l2)*zy = 0
      have hlin : aAdd (K := K) (aSmul (KField.add l0 l3) (aMul (K := K) z t))
                    (aSmul (KField.add l1 l2) (aMul (K := K) z y)) = aZero (K := K) := by
        unfold evalP at hxy
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) = aZero (K := K) at hxy
        rw [hxy_eq_zt, hxt_eq_zy] at hxy
        rw [aAdd_smul, aAdd_smul]
        exact (aAdd_adbc _ _ _ _).symm.trans hxy
      -- Multiply ht by z: z*(z + t) = t * ((l0+l3)*zt + (l1+l2)*zy) = 0
      have hz2_zt : aAdd (K := K) (aMul (K := K) z z) (aMul (K := K) z t) = aZero (K := K) := by
        have hm := congrArg (aMul (K := K) z) ht
        unfold evalP at hm
        rw [aStar_star, aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib,
            aSmul_mul_right, aSmul_mul_right, aSmul_mul_right, aSmul_mul_right,
            hzy2_eq_zt2, aMul_comm t y] at hm
        have hsimp : aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) z (aMul (K := K) t t)))
                       (aSmul l1 (aMul (K := K) z (aMul (K := K) y t))))
                       (aAdd (K := K) (aSmul l2 (aMul (K := K) z (aMul (K := K) y t)))
                       (aSmul l3 (aMul (K := K) z (aMul (K := K) t t)))) =
                     aMul (K := K) (aAdd (K := K) (aSmul (KField.add l0 l3) (aMul (K := K) z t))
                       (aSmul (KField.add l1 l2) (aMul (K := K) z y))) t := by
          rw [aRight_distrib, aSmul_mul_left, aSmul_mul_left, aMul_assoc, aMul_assoc, aAdd_smul, aAdd_smul]
          exact aAdd_adbc _ _ _ _
        rw [hsimp, hlin, aZero_mul] at hm
        exact hm.symm
      have hx2_xy : aAdd (K := K) (aMul (K := K) x x) (aMul (K := K) x y) = aZero (K := K) := by
        have hs := congrArg (InvolutionAlg.star (K := K)) hz2_zt
        rw [aStar_add, aStar_mul, aStar_mul,
            aStar_star, aStar_star, InvolutionAlg.star_zero] at hs
        exact hs
      have hx2_eq_z2 : aMul (K := K) x x = aMul (K := K) z z := by
        rw [← hxy_eq_zt] at hz2_zt
        exact aAdd_right_cancel (K := K) (hx2_xy.trans hz2_zt.symm)
      -- From hx and hz with x^2 = z^2: z = x
      have hz_eq_x : z = x := by
        unfold evalP at hx hz
        rw [aStar_star] at hz
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x x)) (aSmul l1 (aMul (K := K) x z)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) z x)) (aSmul l3 (aMul (K := K) z z))) = x at hx
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) z z)) (aSmul l1 (aMul (K := K) z x)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) x z)) (aSmul l3 (aMul (K := K) x x))) = z at hz
        rw [← hx2_eq_z2, aMul_comm z x] at hx hz
        exact hz.symm.trans hx
      -- Now z = x => xt = zy = xy, x = lam*x^2, and lam*(xy) = 0
      rw [hz_eq_x] at hxt_eq_zy
      have hx_lam : aSmul lam (aMul (K := K) x x) = x := by
        rw [← evalP_sym x x hz_eq_x hz_eq_x]; exact hx
      have hxy_lam : aSmul lam (aMul (K := K) x y) = aZero (K := K) := by
        unfold evalP at hxy
        change aAdd (K := K) (aAdd (K := K) (aSmul l0 (aMul (K := K) x y)) (aSmul l1 (aMul (K := K) x t)))
                 (aAdd (K := K) (aSmul l2 (aMul (K := K) z y)) (aSmul l3 (aMul (K := K) z t))) = aZero (K := K) at hxy
        rw [hz_eq_x, hxt_eq_zy] at hxy
        unfold lam; rw [aAdd_smul, aAdd_smul, aAdd_smul]
        exact hxy
      by_cases hlam : lam = KField.zero
      · rw [hlam, aZero_smul] at hx_lam; exact hx_lam.symm
      · have hxy0 : aMul (K := K) x y = aZero (K := K) := aSmul_eq_zero_imp hlam hxy_lam
        have hxt0 : aMul (K := K) x t = aZero (K := K) := hxt_eq_zy.trans hxy0
        have hx2_0 : aMul (K := K) x x = aZero (K := K) := by
          have hm := congrArg (aMul (K := K) x) hy
          unfold evalP at hm
          rw [aLeft_distrib, aLeft_distrib, aLeft_distrib, aLeft_distrib,
              aSmul_mul_right, aSmul_mul_right, aSmul_mul_right, aSmul_mul_right] at hm
          have m1 : aMul (K := K) x (aMul (K := K) y y) = aZero (K := K) := by rw [← aMul_assoc, hxy0, aZero_mul]
          have m2 : aMul (K := K) x (aMul (K := K) y t) = aZero (K := K) := by rw [← aMul_assoc, hxy0, aZero_mul]
          have m3 : aMul (K := K) x (aMul (K := K) t y) = aZero (K := K) := by rw [← aMul_assoc, hxt0, aZero_mul]
          have m4 : aMul (K := K) x (aMul (K := K) t t) = aZero (K := K) := by rw [← aMul_assoc, hxt0, aZero_mul]
          rw [m1, m2, m3, m4, hxy0, aSmul_zero, aSmul_zero, aSmul_zero, aSmul_zero,
              aZero_add, aZero_add, aAdd_zero] at hm
          exact hm.symm
        rw [hx2_0, aSmul_zero] at hx_lam; exact hx_lam.symm

/-- MAIN THEOREM (Question 38, Part 2 — Converse Refuted over EVERY Field K):
    The 3-dimensional perfect evolution algebra E3 has a nontrivial automorphism group
    (E3_swap != id), yet for EVERY associative commutative K-algebra with involution (X, *)
    and EVERY polynomial p, any representation σ : E3 → X satisfies σ(e0) = 0 and is NOT faithful. -/
theorem E3_no_faithful_rep (K : Type) [KField K] (X : Type) [InvolutionAlg K X]
    (p : RepPoly K) (σ : (Fin 3 → K) → X) (hσ : IsAssocCommRep (E3 K) X p σ) :
    σ (basisVec ⟨0, by decide⟩) = aZero (K := K) ∧ ¬ IsFaithful σ := by
  let e0 : Fin 3 → K := basisVec ⟨0, by decide⟩
  let e1 : Fin 3 → K := basisVec ⟨1, by decide⟩
  have he00 : (E3 K).mul e0 e0 = e0 := by
    rw [EvoAlg.mul_basis_self]
    funext ⟨rv, hrv⟩; match rv with | 0 => rfl | 1 => rfl | 2 => rfl
  have he11 : (E3 K).mul e1 e1 = vecAdd e0 e1 := by
    rw [EvoAlg.mul_basis_self]
    funext ⟨rv, hrv⟩
    match rv with
    | 0 => simp [E3, vecAdd, e0, e1, basisVec, KField.add_zero]
    | 1 => simp [E3, vecAdd, e0, e1, basisVec, KField.zero_add]
    | 2 => simp [E3, vecAdd, e0, e1, basisVec, KField.zero_add]
  have he01 : (E3 K).mul e0 e1 = vecZero := EvoAlg.mul_basis_ne (E3 K) (by decide)
  have he10 : (E3 K).mul e1 e0 = vecZero := EvoAlg.mul_basis_ne (E3 K) (by decide)
  have hσ0 : σ vecZero = aZero (K := K) := by
    have hz : vecZero (K := K) (n := 3) = vecSmul KField.zero (vecZero (K := K) (n := 3)) :=
      funext fun _ => (KField.zero_mul _).symm
    have hs := hσ.map_smul KField.zero (vecZero (K := K) (n := 3))
    rw [← hz] at hs; rw [hs]; exact aZero_smul _
  have hx : evalP p (σ e0) (σ e0) = σ e0 := by
    have h := hσ.map_mul e0 e0; rw [he00] at h; exact h.symm
  have hy : evalP p (σ e1) (σ e1) = aAdd (K := K) (σ e0) (σ e1) := by
    have h := hσ.map_mul e1 e1; rw [he11, hσ.map_add] at h; exact h.symm
  have hxy : evalP p (σ e0) (σ e1) = aZero (K := K) := by
    have h := hσ.map_mul e0 e1; rw [he01, hσ0] at h; exact h.symm
  have hyx : evalP p (σ e1) (σ e0) = aZero (K := K) := by
    have h := hσ.map_mul e1 e0; rw [he10, hσ0] at h; exact h.symm
  have hkill : σ e0 = aZero (K := K) := a31_rep_kills_x p (σ e0) (σ e1) hx hy hxy hyx
  refine ⟨hkill, fun hfaith => ?_⟩
  have heq : e0 = vecZero := hfaith e0 vecZero (hkill.trans hσ0.symm)
  have h0 := congrArg (fun u => u ⟨0, by decide⟩) heq
  exact KField.zero_ne_one h0.symm

/-! ## 5. Negative Resolution of Question 38, Part 2 (Direction =>):
        Aut(A) = 1 does NOT imply non-existence of a faithful associative commutative representation. -/

/-- Helper: any evolution algebra automorphism sends 0 to 0. -/
theorem EvoAut.map_zero {K : Type} [KField K] {n : Nat} {E : EvoAlg K n} (φ : EvoAut E) :
    φ.toFun vecZero = vecZero := by
  have hz : vecZero (K := K) (n := n) = vecSmul KField.zero (vecZero (K := K) (n := n)) :=
    funext fun _ => (KField.zero_mul _).symm
  have hs := φ.map_smul KField.zero (vecZero (K := K) (n := n))
  rw [← hz] at hs
  rw [hs]
  funext j; exact KField.zero_mul _

/-- Dimension 1 over EVERY field K: diagEvo K 1 is perfect, has trivial automorphism group,
    and possesses a faithful associative commutative representation. -/
theorem diagEvo_dim1_aut_trivial (K : Type) [KField K] :
    ∀ φ : EvoAut (diagEvo K 1), φ = EvoAut.id (diagEvo K 1) := by
  intro φ
  let e0 : Fin 1 → K := basisVec ⟨0, by decide⟩
  let c : K := φ.toFun e0 ⟨0, by decide⟩
  have he00 : (diagEvo K 1).mul e0 e0 = e0 := by
    rw [diagEvo_mul]; funext ⟨rv, hrv⟩
    have hr : rv = 0 := by omega
    subst hr; exact KField.one_mul _
  have hm := congrArg (fun u => u ⟨0, by decide⟩) (φ.map_mul e0 e0)
  rw [he00, diagEvo_mul] at hm
  have hc1 : c = KField.one := by
    cases KField.idempotent_dichotomy hm.symm with
    | inr h1 => exact h1
    | inl h0 =>
      have hfe0 : φ.toFun e0 = vecZero := funext fun ⟨rv, hrv⟩ => by
        have hr : rv = 0 := by omega
        subst hr; exact h0
      have heq : e0 = vecZero := by
        calc e0 = φ.invFun (φ.toFun e0) := (φ.left_inv e0).symm
          _ = φ.invFun vecZero := by rw [hfe0]
          _ = φ.invFun (φ.toFun vecZero) := by rw [φ.map_zero]
          _ = vecZero := φ.left_inv vecZero
      have h1 := congrArg (fun u => u ⟨0, by decide⟩) heq
      exact False.elim (KField.zero_ne_one h1.symm)
  apply EvoAut.ext
  intro u
  have hu : u = vecSmul (u ⟨0, by decide⟩) e0 := funext fun ⟨rv, hrv⟩ => by
    have hr : rv = 0 := by omega
    subst hr; exact (KField.mul_one _).symm
  conv => lhs; rw [hu, φ.map_smul]
  funext ⟨rv, hrv⟩
  have hr : rv = 0 := by omega
  subst hr
  change KField.mul (u ⟨0, by decide⟩) c = u ⟨0, by decide⟩
  rw [hc1, KField.mul_one]

/-- Exact rational numbers Q constructed from Int via Quotient (zero external imports). -/
structure RatPair where
  num : Int
  den : Int
  den_ne : den ≠ 0

def ratSetoid : Setoid RatPair where
  r p q := p.num * q.den = q.num * p.den
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {p q r} hpq hqr => by
      have h1 : p.num * r.den * q.den = r.num * p.den * q.den := by
        calc p.num * r.den * q.den
            = (p.num * q.den) * r.den := by rw [Int.mul_assoc, Int.mul_comm r.den q.den, ← Int.mul_assoc]
          _ = (q.num * p.den) * r.den := by rw [hpq]
          _ = (q.num * r.den) * p.den := by rw [Int.mul_assoc, Int.mul_comm p.den r.den, ← Int.mul_assoc]
          _ = (r.num * q.den) * p.den := by rw [hqr]
          _ = r.num * p.den * q.den := by rw [Int.mul_assoc, Int.mul_comm q.den p.den, ← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_right q.den_ne h1
  }

def RatQ : Type := Quotient ratSetoid

namespace RatQ

def mk (n d : Int) (hd : d ≠ 0) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def zero : RatQ := mk 0 1 (by decide)
def one : RatQ := mk 1 1 (by decide)

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun p q => mk (p.num * q.den + q.num * p.den) (p.den * q.den) (Int.mul_ne_zero p.den_ne q.den_ne))
    (fun p1 q1 p2 q2 hp hq => by
      apply Quotient.sound
      change (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) =
             (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den)
      change p1.num * p2.den = p2.num * p1.den at hp
      change q1.num * q2.den = q2.num * q1.den at hq
      rw [Int.add_mul, Int.add_mul]
      have t1 : p1.num * q1.den * (p2.den * q2.den) = p2.num * q2.den * (p1.den * q1.den) := by
        calc p1.num * q1.den * (p2.den * q2.den)
            = (p1.num * p2.den) * (q1.den * q2.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc q1.den, Int.mul_comm q1.den p2.den,
                    Int.mul_assoc p2.den, ← Int.mul_assoc]
          _ = (p2.num * p1.den) * (q1.den * q2.den) := by rw [hp]
          _ = p2.num * q2.den * (p1.den * q1.den) := by
                rw [Int.mul_assoc, Int.mul_comm q1.den q2.den, ← Int.mul_assoc p1.den,
                    Int.mul_comm p1.den q2.den, Int.mul_assoc q2.den, ← Int.mul_assoc]
      have t2 : q1.num * p1.den * (p2.den * q2.den) = q2.num * p2.den * (p1.den * q1.den) := by
        calc q1.num * p1.den * (p2.den * q2.den)
            = (q1.num * q2.den) * (p1.den * p2.den) := by
                rw [Int.mul_assoc, Int.mul_comm p2.den q2.den, ← Int.mul_assoc p1.den,
                    Int.mul_comm p1.den q2.den, Int.mul_assoc q2.den, ← Int.mul_assoc]
          _ = (q2.num * q1.den) * (p1.den * p2.den) := by rw [hq]
          _ = q2.num * p2.den * (p1.den * q1.den) := by
                rw [Int.mul_assoc, Int.mul_comm p1.den p2.den, ← Int.mul_assoc q1.den,
                    Int.mul_comm q1.den p2.den, Int.mul_assoc p2.den, Int.mul_comm q1.den p1.den, ← Int.mul_assoc]
      rw [t1, t2])

def neg : RatQ → RatQ :=
  Quotient.lift (fun p => mk (-p.num) p.den p.den_ne) (fun p q h => by
    apply Quotient.sound
    change (-p.num) * q.den = (-q.num) * p.den
    change p.num * q.den = q.num * p.den at h
    rw [Int.neg_mul, Int.neg_mul, h])

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun p q => mk (p.num * q.num) (p.den * q.den) (Int.mul_ne_zero p.den_ne q.den_ne))
    (fun p1 q1 p2 q2 hp hq => by
      apply Quotient.sound
      change (p1.num * q1.num) * (p2.den * q2.den) = (p2.num * q2.num) * (p1.den * q1.den)
      change p1.num * p2.den = p2.num * p1.den at hp
      change q1.num * q2.den = q2.num * q1.den at hq
      calc (p1.num * q1.num) * (p2.den * q2.den)
          = (p1.num * p2.den) * (q1.num * q2.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc q1.num, Int.mul_comm q1.num p2.den,
                  Int.mul_assoc p2.den, ← Int.mul_assoc]
        _ = (p2.num * p1.den) * (q2.num * q1.den) := by rw [hp, hq]
        _ = (p2.num * q2.num) * (p1.den * q1.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc p1.den, Int.mul_comm p1.den q2.num,
                  Int.mul_assoc q2.num, ← Int.mul_assoc])

def inv : RatQ → RatQ :=
  Quotient.lift
    (fun p => if h : p.num = 0 then zero else mk p.den p.num h)
    (fun p q h => by
      change p.num * q.den = q.num * p.den at h
      by_cases hp : p.num = 0
      · have hq : q.num = 0 := by
          rw [hp, Int.zero_mul] at h
          rcases Int.mul_eq_zero.mp h.symm with h1 | h2
          · exact h1
          · exact False.elim (p.den_ne h2)
        simp [hp, hq]
      · have hq : q.num ≠ 0 := by
          intro hq0; rw [hq0, Int.zero_mul] at h
          rcases Int.mul_eq_zero.mp h with h1 | h2
          · exact hp h1
          · exact q.den_ne h2
        simp only [hp, hq, ↓reduceDIte]
        apply Quotient.sound
        change p.den * q.num = q.den * p.num
        rw [Int.mul_comm p.den q.num, Int.mul_comm q.den p.num, h])

instance : KField RatQ where
  zero := RatQ.zero
  one := RatQ.one
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  inv := RatQ.inv
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    change ((p.num * q.den + q.num * p.den) * r.den + r.num * (p.den * q.den)) * (p.den * (q.den * r.den)) =
           (p.num * (q.den * r.den) + (q.num * r.den + r.num * q.den) * p.den) * ((p.den * q.den) * r.den)
    rw [Int.mul_assoc p.den q.den r.den]
    apply congrArg (· * (p.den * (q.den * r.den)))
    rw [Int.add_mul, Int.add_mul, Int.add_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have s2 : q.num * (p.den * r.den) = q.num * (r.den * p.den) := by rw [Int.mul_comm p.den r.den]
    have s3 : r.num * (p.den * q.den) = r.num * (q.den * p.den) := by rw [Int.mul_comm p.den q.den]
    rw [s2, s3, Int.mul_assoc r.num q.den p.den]
  add_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    change (p.num * q.den + q.num * p.den) * (q.den * p.den) =
           (q.num * p.den + p.num * q.den) * (p.den * q.den)
    rw [Int.add_comm (p.num * q.den), Int.mul_comm q.den p.den]
  zero_add := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    change (0 * p.den + p.num * 1) * p.den = p.num * (1 * p.den)
    simp [Int.zero_mul, Int.mul_one, Int.one_mul, Int.zero_add]
  add_neg := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    change (p.num * p.den + (-p.num) * p.den) * 1 = 0 * (p.den * p.den)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    change (p.num * q.num * r.num) * (p.den * (q.den * r.den)) =
           (p.num * (q.num * r.num)) * (p.den * q.den * r.den)
    rw [Int.mul_assoc p.num, Int.mul_assoc p.den]
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    change (p.num * q.num) * (q.den * p.den) = (q.num * p.num) * (p.den * q.den)
    rw [Int.mul_comm p.num q.num, Int.mul_comm q.den p.den]
  one_mul := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    change (1 * p.num) * p.den = p.num * (1 * p.den)
    simp [Int.one_mul]
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    change (p.num * (q.num * r.den + r.num * q.den)) * ((p.den * q.den) * (p.den * r.den)) =
           ((p.num * q.num) * (p.den * r.den) + (p.num * r.num) * (p.den * q.den)) * (p.den * (q.den * r.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : p.num * (q.num * r.den) * (p.den * q.den * (p.den * r.den)) =
              p.num * q.num * (p.den * r.den) * (p.den * (q.den * r.den)) := by
      have h1 : p.num * (q.num * r.den) = (p.num * q.num) * r.den := (Int.mul_assoc _ _ _).symm
      rw [h1, Int.mul_assoc (p.num * q.num) r.den, Int.mul_assoc (p.num * q.num) (p.den * r.den)]
      apply congrArg ((p.num * q.num) * ·)
      calc r.den * (p.den * q.den * (p.den * r.den))
          = (p.den * r.den) * (r.den * (p.den * q.den)) := by
              rw [Int.mul_comm (p.den * q.den) (p.den * r.den), ← Int.mul_assoc,
                  Int.mul_comm r.den (p.den * r.den), Int.mul_assoc]
        _ = (p.den * r.den) * (p.den * (q.den * r.den)) := by
              rw [Int.mul_comm r.den (p.den * q.den), Int.mul_assoc p.den q.den r.den]
    have t2 : p.num * (r.num * q.den) * (p.den * q.den * (p.den * r.den)) =
              p.num * r.num * (p.den * q.den) * (p.den * (q.den * r.den)) := by
      have h1 : p.num * (r.num * q.den) = (p.num * r.num) * q.den := (Int.mul_assoc _ _ _).symm
      rw [h1, Int.mul_assoc (p.num * r.num) q.den, Int.mul_assoc (p.num * r.num) (p.den * q.den)]
      apply congrArg ((p.num * r.num) * ·)
      calc q.den * (p.den * q.den * (p.den * r.den))
          = (p.den * q.den) * (q.den * (p.den * r.den)) := by
              rw [← Int.mul_assoc, Int.mul_comm q.den (p.den * q.den), Int.mul_assoc]
        _ = (p.den * q.den) * (p.den * (q.den * r.den)) := by
              rw [← Int.mul_assoc q.den p.den r.den, Int.mul_comm q.den p.den, Int.mul_assoc p.den q.den r.den]
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have h1 : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv := fun a ha => Quotient.inductionOn a (fun p hp => by
    have hnum : p.num ≠ 0 := by
      intro h0; apply hp; apply Quotient.sound
      change p.num * 1 = 0 * p.den
      rw [h0]; simp
    change RatQ.mul (Quotient.mk ratSetoid p) (if h : p.num = 0 then zero else mk p.den p.num h) = one
    simp only [hnum, ↓reduceDIte]
    apply Quotient.sound
    change (p.num * p.den) * 1 = 1 * (p.den * p.num)
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]) ha

def two : RatQ := KField.add (KField.one (K := RatQ)) KField.one
def half : RatQ := KField.inv two

theorem two_ne_zero : two ≠ KField.zero := by
  intro h
  have h1 : ((1 : Int) * 1 + 1 * 1) * 1 = 0 * (1 * 1) := Quotient.exact h
  omega

theorem two_mul_half : KField.mul two half = KField.one := KField.mul_inv two two_ne_zero
theorem half_mul_two : KField.mul half two = KField.one := KField.inv_mul two two_ne_zero

/-- Strict monotonicity of x ↦ x^3 on Int implies a^3 = b^3 → a = b. -/
theorem int_cube_inj {a b : Int} (h : a * a * a = b * b * b) : a = b := by
  have hsq_nonneg : ∀ z : Int, 0 ≤ z * z := fun z => by
    cases Int.lt_trichotomy z 0 with
    | inl hneg =>
      have : 0 < (-z) * (-z) := Int.mul_pos (by omega) (by omega)
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; omega
    | inr hrest => cases hrest with
      | inl h0 => subst h0; simp
      | inr hp => have := Int.mul_pos hp hp; omega
  have hlt : ∀ x y : Int, x < y → x * x * x < y * y * y := by
    intro x y hxy
    have hpos : 0 < y - x := by omega
    have hq : 0 < x * x + x * y + y * y := by
      have h4 : 4 * (x * x + x * y + y * y) = (2 * x + y) * (2 * x + y) + 3 * (y * y) := by
        rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
        have e1 : 2 * x * (2 * x) = 4 * (x * x) := by
          rw [Int.mul_assoc, ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc 2 x x, ← Int.mul_assoc]; rfl
        have e2 : 2 * x * y = 2 * (x * y) := Int.mul_assoc 2 x y
        have e3 : y * (2 * x) = 2 * (x * y) := by rw [Int.mul_comm y (2 * x), Int.mul_assoc]
        rw [e1, e2, e3]; omega
      have hsq1 : 0 ≤ (2 * x + y) * (2 * x + y) := hsq_nonneg _
      have hsq2 : 0 ≤ y * y := hsq_nonneg _
      by_cases hy : y = 0
      · subst hy
        have hx0 : x ≠ 0 := by omega
        have hxpos : 0 < x * x := by
          cases Int.lt_trichotomy x 0 with
          | inl hneg =>
            have : 0 < (-x) * (-x) := Int.mul_pos (by omega) (by omega)
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
          | inr hrest => cases hrest with
            | inl h0 => exact False.elim (hx0 h0)
            | inr hp => exact Int.mul_pos hp hp
        simp [Int.mul_zero, Int.add_zero]; exact hxpos
      · have hypos : 0 < y * y := by
          cases Int.lt_trichotomy y 0 with
          | inl hneg =>
            have : 0 < (-y) * (-y) := Int.mul_pos (by omega) (by omega)
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this; exact this
          | inr hrest => cases hrest with
            | inl h0 => exact False.elim (hy h0)
            | inr hp => exact Int.mul_pos hp hp
        omega
    have hdiff : y * y * y - x * x * x = (y - x) * (x * x + x * y + y * y) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have c1 : y * (x * x) = x * (x * y) := by rw [Int.mul_comm y (x * x), Int.mul_assoc]
      have c2 : y * (x * y) = x * (y * y) := by rw [← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]
      have c3 : y * (y * y) = y * y * y := (Int.mul_assoc _ _ _).symm
      have c4 : x * (x * x) = x * x * x := (Int.mul_assoc _ _ _).symm
      rw [c1, c2, c3, c4]; omega
    have hprod : 0 < (y - x) * (x * x + x * y + y * y) := Int.mul_pos hpos hq
    omega
  cases Int.lt_trichotomy a b with
  | inl h1 => exact False.elim (Int.ne_of_lt (hlt a b h1) h)
  | inr hrest => cases hrest with
    | inl heq => exact heq
    | inr h2 => exact False.elim (Int.ne_of_gt (hlt b a h2) h)

theorem cube_eq_one_imp {r : RatQ} (h : KField.mul (KField.mul r r) r = KField.one) :
    r = KField.one := by
  refine Quotient.inductionOn r (fun p hp => ?_) h
  have h1 : (p.num * p.num * p.num) * 1 = 1 * (p.den * p.den * p.den) := Quotient.exact hp
  rw [Int.mul_one, Int.one_mul] at h1
  have heq : p.num = p.den := int_cube_inj h1
  apply Quotient.sound
  change p.num * 1 = 1 * p.den
  rw [Int.mul_one, Int.one_mul, heq]

/-- Infinite descent on Int: 2 * a^3 = b^3 has no solution with b ≠ 0. -/
theorem int_no_two_cube : ∀ (n : Nat) (a b : Int), b.natAbs ≤ n → b ≠ 0 →
    2 * (a * a * a) ≠ b * b * b
  | 0, a, b, hle, hb => by
    have : b.natAbs = 0 := Nat.eq_zero_of_le_zero hle
    exact False.elim (hb (Int.natAbs_eq_zero.mp this))
  | n + 1, a, b, hle, hb => by
    intro heq
    have even_of_cube_even : ∀ x : Int, (x * x * x) % 2 = 0 → x % 2 = 0 := by
      intro x hx
      have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      cases h01 with
      | inl h0 => exact h0
      | inr h1 =>
        rw [Int.mul_emod (x * x) x 2, Int.mul_emod x x 2, h1] at hx
        omega
    have hmul8 : ∀ z : Int, 2 * z * (2 * z) * (2 * z) = 8 * (z * z * z) := fun z => by
      have h1 : 2 * z * (2 * z) = 4 * (z * z) := by
        rw [Int.mul_assoc, ← Int.mul_assoc z 2 z, Int.mul_comm z 2, Int.mul_assoc 2 z z, ← Int.mul_assoc]; rfl
      rw [h1, Int.mul_assoc, ← Int.mul_assoc (z * z) 2 z, Int.mul_comm (z * z) 2, Int.mul_assoc 2 (z * z) z, ← Int.mul_assoc]
      rfl
    have hb_even : b % 2 = 0 := even_of_cube_even b (by omega)
    let b' : Int := b / 2
    have hb_eq : b = 2 * b' := by omega
    have hb'_ne : b' ≠ 0 := by omega
    have ha3 : a * a * a = 4 * (b' * b' * b') := by
      rw [hb_eq, hmul8] at heq; omega
    have ha_even : a % 2 = 0 := even_of_cube_even a (by omega)
    let a' : Int := a / 2
    have ha_eq : a = 2 * a' := by omega
    have hrec : 2 * (a' * a' * a') = b' * b' * b' := by
      rw [ha_eq, hmul8] at ha3; omega
    have hlt : b'.natAbs ≤ n := by omega
    exact int_no_two_cube n a' b' hlt hb'_ne hrec

theorem no_two_mul_cube_eq_one {r : RatQ} :
    KField.mul two (KField.mul (KField.mul r r) r) ≠ KField.one := by
  refine Quotient.inductionOn r (fun p hp => ?_)
  have h1 : ((1 * 1 + 1 * 1) * (p.num * p.num * p.num)) * 1 =
            1 * ((1 * 1) * (p.den * p.den * p.den)) := Quotient.exact hp
  have h2 : 2 * (p.num * p.num * p.num) = p.den * p.den * p.den := by omega
  exact int_no_two_cube p.den.natAbs p.num p.den (Nat.le_refl _) p.den_ne h2

end RatQ

/-- The 2-dimensional non-associative simple perfect evolution Q-algebra A_{2,2}:
    e0^2 = e1, e1^2 = 2 e0, e0 e1 = 0. -/
def A22 : EvoAlg RatQ 2 where
  omega := fun i j =>
    if i.val = 0 then (if j.val = 1 then KField.one else KField.zero)
    else (if j.val = 0 then RatQ.two else KField.zero)

theorem A22_isPerfect : IsPerfect A22 := by
  intro j
  by_cases hj0 : j.val = 0
  · refine ⟨fun i => if i.val = 1 then RatQ.half else KField.zero, fun r => ?_⟩
    have h0 : j = ⟨0, by decide⟩ := Fin.ext hj0; subst h0
    simp only [finSum, EvoAlg.mul_basis_self, A22, basisVec, Fin.castSucc, Fin.last]
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp [KField.zero_mul, KField.zero_add, RatQ.half_mul_two]
    | 1 => simp [KField.zero_mul, KField.mul_zero, KField.zero_add]
  · have hj1 : j.val = 1 := by omega
    refine ⟨fun i => if i.val = 0 then KField.one else KField.zero, fun r => ?_⟩
    have h1 : j = ⟨1, by decide⟩ := Fin.ext hj1; subst h1
    simp only [finSum, EvoAlg.mul_basis_self, A22, basisVec, Fin.castSucc, Fin.last]
    rcases r with ⟨rv, hrv⟩
    match rv with
    | 0 => simp [KField.zero_mul, KField.mul_zero, KField.zero_add]
    | 1 => simp [KField.one_mul, KField.zero_mul, KField.zero_add, KField.add_zero]

theorem A22_not_associative :
    ∃ u v w : Fin 2 → RatQ, A22.mul (A22.mul u v) w ≠ A22.mul u (A22.mul v w) := by
  let e0 : Fin 2 → RatQ := basisVec ⟨0, by decide⟩
  let e1 : Fin 2 → RatQ := basisVec ⟨1, by decide⟩
  refine ⟨e0, e0, e1, ?_⟩
  intro h
  have h0 := congrArg (fun u => u ⟨0, by decide⟩) h
  have he00 : A22.mul e0 e0 = e1 := by
    rw [EvoAlg.mul_basis_self]
    funext ⟨rv, hrv⟩; match rv with | 0 => rfl | 1 => rfl
  have he01 : A22.mul e0 e1 = vecZero := EvoAlg.mul_basis_ne A22 (by decide)
  have he11 : A22.mul e1 e1 ⟨0, by decide⟩ = RatQ.two := by
    rw [EvoAlg.mul_basis_self]; rfl
  have hz : A22.mul e0 vecZero ⟨0, by decide⟩ = KField.zero := by
    simp [EvoAlg.mul, finSum, vecZero, KField.mul_zero, KField.zero_mul, KField.zero_add]
  rw [he00, he01, he11, hz] at h0
  exact RatQ.two_ne_zero h0

theorem A22_aut_trivial : ∀ φ : EvoAut A22, φ = EvoAut.id A22 := by
  intro φ
  let e0 : Fin 2 → RatQ := basisVec ⟨0, by decide⟩
  let e1 : Fin 2 → RatQ := basisVec ⟨1, by decide⟩
  let a : RatQ := φ.toFun e0 ⟨0, by decide⟩
  let b : RatQ := φ.toFun e0 ⟨1, by decide⟩
  let c : RatQ := φ.toFun e1 ⟨0, by decide⟩
  let d : RatQ := φ.toFun e1 ⟨1, by decide⟩
  have hmul2 : ∀ u v : Fin 2 → RatQ,
      A22.mul u v ⟨0, by decide⟩ = KField.mul (KField.mul (u ⟨1, by decide⟩) (v ⟨1, by decide⟩)) RatQ.two ∧
      A22.mul u v ⟨1, by decide⟩ = KField.mul (u ⟨0, by decide⟩) (v ⟨0, by decide⟩) := fun u v => by
    constructor <;> simp [EvoAlg.mul, finSum, A22, Fin.castSucc, Fin.last,
      KField.mul_zero, KField.mul_one, KField.zero_add, KField.add_zero]
  have he00 : A22.mul e0 e0 = e1 := by
    rw [EvoAlg.mul_basis_self]; funext ⟨rv, hrv⟩; match rv with | 0 => rfl | 1 => rfl
  have he11 : A22.mul e1 e1 = vecSmul RatQ.two e0 := by
    rw [EvoAlg.mul_basis_self]; funext ⟨rv, hrv⟩
    match rv with
    | 0 => simp [A22, vecSmul, e0, basisVec, KField.mul_one]
    | 1 => simp [A22, vecSmul, e0, basisVec, KField.mul_zero]
  have he01 : A22.mul e0 e1 = vecZero := EvoAlg.mul_basis_ne A22 (by decide)
  -- Extract the 6 equations for a, b, c, d
  have hm00 := φ.map_mul e0 e0; rw [he00] at hm00
  have hc : c = KField.mul (KField.mul b b) RatQ.two := (congrArg (fun u => u ⟨0, by decide⟩) hm00).trans (hmul2 _ _).1
  have hd : d = KField.mul a a := (congrArg (fun u => u ⟨1, by decide⟩) hm00).trans (hmul2 _ _).2
  have hm11 := φ.map_mul e1 e1; rw [he11, φ.map_smul] at hm11
  have h2a : KField.mul RatQ.two a = KField.mul (KField.mul d d) RatQ.two :=
    (congrArg (fun u => u ⟨0, by decide⟩) hm11).trans (hmul2 _ _).1
  have h2b : KField.mul RatQ.two b = KField.mul c c :=
    (congrArg (fun u => u ⟨1, by decide⟩) hm11).trans (hmul2 _ _).2
  have hm01 := φ.map_mul e0 e1; rw [he01, φ.map_zero] at hm01
  have hac : KField.mul a c = KField.zero := by
    have h := (congrArg (fun u => u ⟨1, by decide⟩) hm01).trans (hmul2 _ _).2
    exact h.symm
  -- From hac and hc: a * (b^2 * 2) = 0 => a = 0 ∨ b = 0
  have hab_zero : a = KField.zero ∨ b = KField.zero := by
    rw [hc] at hac
    cases KField.mul_eq_zero hac with
    | inl ha => exact Or.inl ha
    | inr h2 =>
      cases KField.mul_eq_zero h2 with
      | inl hbb => cases KField.mul_eq_zero hbb with | inl hb => exact Or.inr hb | inr hb => exact Or.inr hb
      | inr htwo => exact False.elim (RatQ.two_ne_zero htwo)
  -- Cannot have both a = 0 and b = 0 (since φ is bijective)
  have hnotboth : ¬ (a = KField.zero ∧ b = KField.zero) := by
    intro ⟨ha0, hb0⟩
    have hfe0 : φ.toFun e0 = vecZero := funext fun ⟨rv, hrv⟩ => by match rv with | 0 => exact ha0 | 1 => exact hb0
    have heq : e0 = vecZero := by
      calc e0 = φ.invFun (φ.toFun e0) := (φ.left_inv e0).symm
        _ = φ.invFun vecZero := by rw [hfe0]
        _ = φ.invFun (φ.toFun vecZero) := by rw [φ.map_zero]
        _ = vecZero := φ.left_inv vecZero
    exact KField.zero_ne_one (congrArg (fun u => u ⟨0, by decide⟩) heq).symm
  cases hab_zero with
  | inl ha0 =>
    -- Case a = 0, b ≠ 0 => 2 * b^3 = 1, contradicting RatQ.no_two_mul_cube_eq_one
    have hb_ne : b ≠ KField.zero := fun hb0 => hnotboth ⟨ha0, hb0⟩
    rw [hc] at h2b
    have h2b3 : KField.mul RatQ.two (KField.mul (KField.mul b b) b) = KField.one := by
      apply KField.mul_left_cancel (a := b) hb_ne
      apply KField.mul_left_cancel (a := RatQ.two) RatQ.two_ne_zero
      -- 2 * (b * (2 * b^3)) = (b^2 * 2) * (b^2 * 2) = 2 * b = 2 * (b * 1)
      have hlhs : KField.mul RatQ.two (KField.mul b (KField.mul RatQ.two (KField.mul (KField.mul b b) b))) =
                  KField.mul (KField.mul (KField.mul b b) RatQ.two) (KField.mul (KField.mul b b) RatQ.two) := by
        have mA := KField.mul_assoc (K := RatQ)
        have mC := KField.mul_comm (K := RatQ)
        calc KField.mul RatQ.two (KField.mul b (KField.mul RatQ.two (KField.mul (KField.mul b b) b)))
            = KField.mul (KField.mul RatQ.two RatQ.two) (KField.mul b (KField.mul (KField.mul b b) b)) := by
                rw [← mA b RatQ.two, mC b RatQ.two, mA RatQ.two b, ← mA RatQ.two RatQ.two]
          _ = KField.mul (KField.mul RatQ.two RatQ.two) (KField.mul (KField.mul b b) (KField.mul b b)) := by
                rw [← mA b (KField.mul b b) b, mC b (KField.mul b b), mA (KField.mul b b) b b]
          _ = KField.mul (KField.mul (KField.mul b b) RatQ.two) (KField.mul (KField.mul b b) RatQ.two) := by
                rw [mA, ← mA RatQ.two (KField.mul b b), mC RatQ.two (KField.mul b b),
                    mA (KField.mul b b) RatQ.two, ← mA, mC RatQ.two (KField.mul b b)]
      rw [hlhs, ← h2b, KField.mul_one]
    exact False.elim (RatQ.no_two_mul_cube_eq_one h2b3)
  | inr hb0 =>
    -- Case b = 0, a ≠ 0 => a^3 = 1 => a = 1, c = 0, d = 1 => φ = id
    have ha_ne : a ≠ KField.zero := fun ha0 => hnotboth ⟨ha0, hb0⟩
    rw [hd, KField.mul_comm (KField.mul (KField.mul a a) (KField.mul a a)) RatQ.two] at h2a
    have ha4 : a = KField.mul (KField.mul a a) (KField.mul a a) :=
      KField.mul_left_cancel RatQ.two_ne_zero h2a
    have ha3 : KField.mul (KField.mul a a) a = KField.one := by
      apply KField.mul_left_cancel (a := a) ha_ne
      rw [KField.mul_one, KField.mul_comm a (KField.mul (KField.mul a a) a),
          KField.mul_assoc (KField.mul a a) a a]
      exact ha4.symm
    have ha1 : a = KField.one := RatQ.cube_eq_one_imp ha3
    have hc0 : c = KField.zero := by rw [hc, hb0, KField.zero_mul, KField.zero_mul]
    have hd1 : d = KField.one := by rw [hd, ha1, KField.one_mul]
    apply EvoAut.ext
    intro u
    have hu : u = vecAdd (vecSmul (u ⟨0, by decide⟩) e0) (vecSmul (u ⟨1, by decide⟩) e1) := by
      funext ⟨rv, hrv⟩
      match rv with
      | 0 => simp [vecAdd, vecSmul, e0, e1, basisVec, KField.mul_one, KField.mul_zero, KField.add_zero]
      | 1 => simp [vecAdd, vecSmul, e0, e1, basisVec, KField.mul_one, KField.mul_zero, KField.zero_add]
    conv => lhs; rw [hu, φ.map_add, φ.map_smul, φ.map_smul]
    funext ⟨rv, hrv⟩
    match rv with
    | 0 =>
      change KField.add (KField.mul (u ⟨0, by decide⟩) a) (KField.mul (u ⟨1, by decide⟩) c) = u ⟨0, by decide⟩
      rw [ha1, hc0, KField.mul_one, KField.mul_zero, KField.add_zero]
    | 1 =>
      change KField.add (KField.mul (u ⟨0, by decide⟩) b) (KField.mul (u ⟨1, by decide⟩) d) = u ⟨1, by decide⟩
      rw [hb0, hd1, KField.mul_zero, KField.mul_one, KField.zero_add]

/-- Explicit 6-dimensional commutative associative Q-algebra with involution
    R1 x R2 = Q[u]/(u^3 - 2) x Q[v]/(v^3 - 4) realizing a faithful representation of A_{2,2}. -/
structure CubicAlg (c : RatQ) where
  x0 : RatQ
  x1 : RatQ
  x2 : RatQ

namespace CubicAlg

def zero (c : RatQ) : CubicAlg c := ⟨KField.zero, KField.zero, KField.zero⟩
def add {c : RatQ} (p q : CubicAlg c) : CubicAlg c :=
  ⟨KField.add p.x0 q.x0, KField.add p.x1 q.x1, KField.add p.x2 q.x2⟩
def neg {c : RatQ} (p : CubicAlg c) : CubicAlg c :=
  ⟨KField.neg p.x0, KField.neg p.x1, KField.neg p.x2⟩
def smul {c : RatQ} (k : RatQ) (p : CubicAlg c) : CubicAlg c :=
  ⟨KField.mul k p.x0, KField.mul k p.x1, KField.mul k p.x2⟩
def mul {c : RatQ} (p q : CubicAlg c) : CubicAlg c :=
  ⟨KField.add (KField.mul p.x0 q.x0)
     (KField.mul c (KField.add (KField.mul p.x1 q.x2) (KField.mul p.x2 q.x1))),
   KField.add (KField.add (KField.mul p.x0 q.x1) (KField.mul p.x1 q.x0))
     (KField.mul c (KField.mul p.x2 q.x2)),
   KField.add (KField.add (KField.mul p.x0 q.x2) (KField.mul p.x1 q.x1))
     (KField.mul p.x2 q.x0)⟩

-- Helper: prove equality in RatQ from field ring identities by lifting to Int
private theorem q_add_comm (a b : RatQ) : KField.add a b = KField.add b a := KField.add_comm a b
private theorem q_mul_comm (a b : RatQ) : KField.mul a b = KField.mul b a := KField.mul_comm a b

theorem mul_comm {c : RatQ} (p q : CubicAlg c) : mul p q = mul q p := by
  unfold mul
  congr 1
  · rw [KField.mul_comm p.x0 q.x0, KField.add_comm (KField.mul p.x1 q.x2),
        KField.mul_comm p.x2 q.x1, KField.mul_comm p.x1 q.x2]
  · rw [KField.add_comm (KField.mul p.x0 q.x1), KField.mul_comm p.x1 q.x0,
        KField.mul_comm p.x0 q.x1, KField.mul_comm p.x2 q.x2]
  · rw [KField.add_assoc, KField.add_comm (KField.mul p.x1 q.x1), ← KField.add_assoc,
        KField.add_comm (KField.mul p.x0 q.x2), KField.mul_comm p.x2 q.x0,
        KField.mul_comm p.x0 q.x2, KField.mul_comm p.x1 q.x1,
        KField.add_assoc, KField.add_comm (KField.mul q.x2 p.x0), ← KField.add_assoc]

theorem left_distrib {c : RatQ} (p q r : CubicAlg c) :
    mul p (add q r) = add (mul p q) (mul p r) := by
  unfold mul add
  have h4 : ∀ a b d e : RatQ,
      KField.add (KField.add a b) (KField.add d e) = KField.add (KField.add a d) (KField.add b e) := fun a b d e =>
    aAdd_acbd (K := RatQ) a b d e
  congr 1
  · dsimp only
    rw [KField.left_distrib p.x0, KField.left_distrib p.x1, KField.left_distrib p.x2, h4,
        KField.left_distrib c, h4]
  · dsimp only
    rw [KField.left_distrib p.x0, KField.left_distrib p.x1, KField.left_distrib p.x2,
        KField.left_distrib c, h4 (KField.mul p.x0 q.x1), h4]
  · dsimp only
    rw [KField.left_distrib p.x0, KField.left_distrib p.x1, KField.left_distrib p.x2,
        h4 (KField.mul p.x0 q.x2), h4]

theorem smul_mul_left {c : RatQ} (k : RatQ) (p q : CubicAlg c) :
    mul (smul k p) q = smul k (mul p q) := by
  unfold mul smul
  have hck : ∀ x : RatQ, KField.mul c (KField.mul k x) = KField.mul k (KField.mul c x) := fun x => by
    rw [← KField.mul_assoc, KField.mul_comm c k, KField.mul_assoc]
  congr 1
  · dsimp only
    rw [KField.left_distrib k, KField.mul_assoc, KField.mul_assoc, KField.mul_assoc,
        ← KField.left_distrib k, hck]
  · dsimp only
    rw [KField.left_distrib, KField.left_distrib, KField.mul_assoc, KField.mul_assoc,
        KField.mul_assoc, hck]
  · dsimp only
    rw [KField.left_distrib, KField.left_distrib, KField.mul_assoc, KField.mul_assoc, KField.mul_assoc]

theorem right_distrib {c : RatQ} (p q r : CubicAlg c) :
    mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem smul_mul_right {c : RatQ} (k : RatQ) (p q : CubicAlg c) :
    mul p (smul k q) = smul k (mul p q) := by
  rw [mul_comm, smul_mul_left, mul_comm]

def basisU (c : RatQ) (i : Fin 3) : CubicAlg c :=
  if i.val = 0 then ⟨KField.one, KField.zero, KField.zero⟩
  else if i.val = 1 then ⟨KField.zero, KField.one, KField.zero⟩
  else ⟨KField.zero, KField.zero, KField.one⟩

theorem decomp {c : RatQ} (p : CubicAlg c) :
    p = add (add (smul p.x0 (basisU c ⟨0, by decide⟩))
                 (smul p.x1 (basisU c ⟨1, by decide⟩)))
            (smul p.x2 (basisU c ⟨2, by decide⟩)) := by
  rcases p with ⟨x0, x1, x2⟩
  simp [add, smul, basisU, KField.mul_one, KField.mul_zero, KField.zero_add, KField.add_zero]

theorem mul_assoc_basis {c : RatQ} (i j k : Fin 3) :
    mul (mul (basisU c i) (basisU c j)) (basisU c k) =
      mul (basisU c i) (mul (basisU c j) (basisU c k)) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
  match iv, jv, kv with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 =>
    simp [mul, basisU, KField.one_mul, KField.mul_one, KField.zero_mul, KField.mul_zero,
          KField.zero_add, KField.add_zero]

theorem mul_assoc {c : RatQ} (p q r : CubicAlg c) :
    mul (mul p q) r = mul p (mul q r) := by
  have hL : ∀ p1 p2 q r : CubicAlg c,
      mul (mul p1 q) r = mul p1 (mul q r) →
      mul (mul p2 q) r = mul p2 (mul q r) →
      mul (mul (add p1 p2) q) r = mul (add p1 p2) (mul q r) := fun p1 p2 q r h1 h2 => by
    rw [right_distrib, right_distrib, right_distrib, h1, h2]
  have hM : ∀ p q1 q2 r : CubicAlg c,
      mul (mul p q1) r = mul p (mul q1 r) →
      mul (mul p q2) r = mul p (mul q2 r) →
      mul (mul p (add q1 q2)) r = mul p (mul (add q1 q2) r) := fun p q1 q2 r h1 h2 => by
    rw [left_distrib, right_distrib, right_distrib, left_distrib, h1, h2]
  have hR : ∀ p q r1 r2 : CubicAlg c,
      mul (mul p q) r1 = mul p (mul q r1) →
      mul (mul p q) r2 = mul p (mul q r2) →
      mul (mul p q) (add r1 r2) = mul p (mul q (add r1 r2)) := fun p q r1 r2 h1 h2 => by
    rw [left_distrib, left_distrib, left_distrib, h1, h2]
  have hSL : ∀ (k : RatQ) (p q r : CubicAlg c),
      mul (mul p q) r = mul p (mul q r) →
      mul (mul (smul k p) q) r = mul (smul k p) (mul q r) := fun k p q r h => by
    rw [smul_mul_left, smul_mul_left, smul_mul_left, h]
  have hSM : ∀ (k : RatQ) (p q r : CubicAlg c),
      mul (mul p q) r = mul p (mul q r) →
      mul (mul p (smul k q)) r = mul p (mul (smul k q) r) := fun k p q r h => by
    rw [smul_mul_right, smul_mul_left, smul_mul_left, smul_mul_right, h]
  have hSR : ∀ (k : RatQ) (p q r : CubicAlg c),
      mul (mul p q) r = mul p (mul q r) →
      mul (mul p q) (smul k r) = mul p (mul q (smul k r)) := fun k p q r h => by
    rw [smul_mul_right, smul_mul_right, smul_mul_right, h]
  have h_all_r : ∀ (i j : Fin 3) (r : CubicAlg c),
      mul (mul (basisU c i) (basisU c j)) r = mul (basisU c i) (mul (basisU c j) r) := fun i j r => by
    rw [decomp r]
    exact hR _ _ _ _ (hR _ _ _ _ (hSR _ _ _ _ (mul_assoc_basis i j ⟨0, by decide⟩))
                                 (hSR _ _ _ _ (mul_assoc_basis i j ⟨1, by decide⟩)))
                     (hSR _ _ _ _ (mul_assoc_basis i j ⟨2, by decide⟩))
  have h_all_qr : ∀ (i : Fin 3) (q r : CubicAlg c),
      mul (mul (basisU c i) q) r = mul (basisU c i) (mul q r) := fun i q r => by
    rw [decomp q]
    exact hM _ _ _ _ (hM _ _ _ _ (hSM _ _ _ _ (h_all_r i ⟨0, by decide⟩ r))
                                 (hSM _ _ _ _ (h_all_r i ⟨1, by decide⟩ r)))
                     (hSM _ _ _ _ (h_all_r i ⟨2, by decide⟩ r))
  rw [decomp p]
  exact hL _ _ _ _ (hL _ _ _ _ (hSL _ _ _ _ (h_all_qr ⟨0, by decide⟩ q r))
                               (hSL _ _ _ _ (h_all_qr ⟨1, by decide⟩ q r)))
                   (hSL _ _ _ _ (h_all_qr ⟨2, by decide⟩ q r))

end CubicAlg

def RatQ.four : RatQ := KField.mul RatQ.two RatQ.two

/-- Product algebra A22RepAlg = Q[u]/(u^3 - 2) × Q[v]/(v^3 - 4) with involution
    (a0 + a1 u + a2 u^2, b0 + b1 v + b2 v^2)* = (b0 + 2 b2 u + b1 u^2, a0 + a2 v + (1/2) a1 v^2). -/
abbrev A22RepAlg := CubicAlg RatQ.two × CubicAlg RatQ.four

def phi12 (p : CubicAlg RatQ.two) : CubicAlg RatQ.four :=
  ⟨p.x0, p.x2, KField.mul RatQ.half p.x1⟩

def phi21 (q : CubicAlg RatQ.four) : CubicAlg RatQ.two :=
  ⟨q.x0, KField.mul RatQ.two q.x2, q.x1⟩

def a22Star (z : A22RepAlg) : A22RepAlg :=
  (phi21 z.2, phi12 z.1)

theorem a22Star_star (z : A22RepAlg) : a22Star (a22Star z) = z := by
  rcases z with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  unfold a22Star phi12 phi21
  simp only [← KField.mul_assoc, RatQ.two_mul_half, RatQ.half_mul_two, KField.one_mul]

theorem phi12_mul (p q : CubicAlg RatQ.two) :
    phi12 (CubicAlg.mul p q) = CubicAlg.mul (phi12 p) (phi12 q) := by
  have hadd : ∀ u v : CubicAlg RatQ.two, phi12 (CubicAlg.add u v) = CubicAlg.add (phi12 u) (phi12 v) := fun u v => by
    unfold phi12 CubicAlg.add; congr 1; exact KField.left_distrib _ _ _
  have hsmul : ∀ (k : RatQ) (u : CubicAlg RatQ.two), phi12 (CubicAlg.smul k u) = CubicAlg.smul k (phi12 u) := fun k u => by
    unfold phi12 CubicAlg.smul; congr 1; rw [← KField.mul_assoc, KField.mul_comm RatQ.half k, KField.mul_assoc]
  have h4hh : KField.mul RatQ.four (KField.mul RatQ.half RatQ.half) = KField.one := by
    unfold RatQ.four
    rw [KField.mul_assoc, ← KField.mul_assoc RatQ.two RatQ.half, RatQ.two_mul_half, KField.one_mul, RatQ.two_mul_half]
  have h4h : KField.mul RatQ.four RatQ.half = RatQ.two := by
    unfold RatQ.four; rw [KField.mul_assoc, RatQ.two_mul_half, KField.mul_one]
  have hbasis : ∀ i j : Fin 3,
      phi12 (CubicAlg.mul (CubicAlg.basisU RatQ.two i) (CubicAlg.basisU RatQ.two j)) =
      CubicAlg.mul (phi12 (CubicAlg.basisU RatQ.two i)) (phi12 (CubicAlg.basisU RatQ.two j)) := by
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [phi12, CubicAlg.mul, CubicAlg.basisU,
            KField.one_mul, KField.mul_one, KField.zero_mul, KField.mul_zero,
            KField.zero_add, KField.add_zero, RatQ.half_mul_two, h4hh, h4h]
  have hL : ∀ p1 p2 q : CubicAlg RatQ.two,
      phi12 (CubicAlg.mul p1 q) = CubicAlg.mul (phi12 p1) (phi12 q) →
      phi12 (CubicAlg.mul p2 q) = CubicAlg.mul (phi12 p2) (phi12 q) →
      phi12 (CubicAlg.mul (CubicAlg.add p1 p2) q) = CubicAlg.mul (phi12 (CubicAlg.add p1 p2)) (phi12 q) :=
    fun p1 p2 q h1 h2 => by rw [CubicAlg.right_distrib, hadd, hadd, CubicAlg.right_distrib, h1, h2]
  have hR : ∀ p q1 q2 : CubicAlg RatQ.two,
      phi12 (CubicAlg.mul p q1) = CubicAlg.mul (phi12 p) (phi12 q1) →
      phi12 (CubicAlg.mul p q2) = CubicAlg.mul (phi12 p) (phi12 q2) →
      phi12 (CubicAlg.mul p (CubicAlg.add q1 q2)) = CubicAlg.mul (phi12 p) (phi12 (CubicAlg.add q1 q2)) :=
    fun p q1 q2 h1 h2 => by rw [CubicAlg.left_distrib, hadd, hadd, CubicAlg.left_distrib, h1, h2]
  have hSL : ∀ (k : RatQ) (p q : CubicAlg RatQ.two),
      phi12 (CubicAlg.mul p q) = CubicAlg.mul (phi12 p) (phi12 q) →
      phi12 (CubicAlg.mul (CubicAlg.smul k p) q) = CubicAlg.mul (phi12 (CubicAlg.smul k p)) (phi12 q) :=
    fun k p q h => by rw [CubicAlg.smul_mul_left, hsmul, hsmul, CubicAlg.smul_mul_left, h]
  have hSR : ∀ (k : RatQ) (p q : CubicAlg RatQ.two),
      phi12 (CubicAlg.mul p q) = CubicAlg.mul (phi12 p) (phi12 q) →
      phi12 (CubicAlg.mul p (CubicAlg.smul k q)) = CubicAlg.mul (phi12 p) (phi12 (CubicAlg.smul k q)) :=
    fun k p q h => by rw [CubicAlg.smul_mul_right, hsmul, hsmul, CubicAlg.smul_mul_right, h]
  have hallq : ∀ (i : Fin 3) (q : CubicAlg RatQ.two),
      phi12 (CubicAlg.mul (CubicAlg.basisU RatQ.two i) q) = CubicAlg.mul (phi12 (CubicAlg.basisU RatQ.two i)) (phi12 q) :=
    fun i q => by
      rw [CubicAlg.decomp q]
      exact hR _ _ _ (hR _ _ _ (hSR _ _ _ (hbasis i ⟨0, by decide⟩))
                               (hSR _ _ _ (hbasis i ⟨1, by decide⟩)))
                     (hSR _ _ _ (hbasis i ⟨2, by decide⟩))
  rw [CubicAlg.decomp p]
  exact hL _ _ _ (hL _ _ _ (hSL _ _ _ (hallq ⟨0, by decide⟩ q))
                           (hSL _ _ _ (hallq ⟨1, by decide⟩ q)))
                 (hSL _ _ _ (hallq ⟨2, by decide⟩ q))

theorem phi21_mul (p q : CubicAlg RatQ.four) :
    phi21 (CubicAlg.mul p q) = CubicAlg.mul (phi21 p) (phi21 q) := by
  have hadd : ∀ u v : CubicAlg RatQ.four, phi21 (CubicAlg.add u v) = CubicAlg.add (phi21 u) (phi21 v) := fun u v => by
    unfold phi21 CubicAlg.add; congr 1; exact KField.left_distrib _ _ _
  have hsmul : ∀ (k : RatQ) (u : CubicAlg RatQ.four), phi21 (CubicAlg.smul k u) = CubicAlg.smul k (phi21 u) := fun k u => by
    unfold phi21 CubicAlg.smul; congr 1; rw [← KField.mul_assoc, KField.mul_comm RatQ.two k, KField.mul_assoc]
  have hbasis : ∀ i j : Fin 3,
      phi21 (CubicAlg.mul (CubicAlg.basisU RatQ.four i) (CubicAlg.basisU RatQ.four j)) =
      CubicAlg.mul (phi21 (CubicAlg.basisU RatQ.four i)) (phi21 (CubicAlg.basisU RatQ.four j)) := by
    intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [phi21, CubicAlg.mul, CubicAlg.basisU, RatQ.four,
            KField.one_mul, KField.mul_one, KField.zero_mul, KField.mul_zero,
            KField.zero_add, KField.add_zero]
  have hL : ∀ p1 p2 q : CubicAlg RatQ.four,
      phi21 (CubicAlg.mul p1 q) = CubicAlg.mul (phi21 p1) (phi21 q) →
      phi21 (CubicAlg.mul p2 q) = CubicAlg.mul (phi21 p2) (phi21 q) →
      phi21 (CubicAlg.mul (CubicAlg.add p1 p2) q) = CubicAlg.mul (phi21 (CubicAlg.add p1 p2)) (phi21 q) :=
    fun p1 p2 q h1 h2 => by rw [CubicAlg.right_distrib, hadd, hadd, CubicAlg.right_distrib, h1, h2]
  have hR : ∀ p q1 q2 : CubicAlg RatQ.four,
      phi21 (CubicAlg.mul p q1) = CubicAlg.mul (phi21 p) (phi21 q1) →
      phi21 (CubicAlg.mul p q2) = CubicAlg.mul (phi21 p) (phi21 q2) →
      phi21 (CubicAlg.mul p (CubicAlg.add q1 q2)) = CubicAlg.mul (phi21 p) (phi21 (CubicAlg.add q1 q2)) :=
    fun p q1 q2 h1 h2 => by rw [CubicAlg.left_distrib, hadd, hadd, CubicAlg.left_distrib, h1, h2]
  have hSL : ∀ (k : RatQ) (p q : CubicAlg RatQ.four),
      phi21 (CubicAlg.mul p q) = CubicAlg.mul (phi21 p) (phi21 q) →
      phi21 (CubicAlg.mul (CubicAlg.smul k p) q) = CubicAlg.mul (phi21 (CubicAlg.smul k p)) (phi21 q) :=
    fun k p q h => by rw [CubicAlg.smul_mul_left, hsmul, hsmul, CubicAlg.smul_mul_left, h]
  have hSR : ∀ (k : RatQ) (p q : CubicAlg RatQ.four),
      phi21 (CubicAlg.mul p q) = CubicAlg.mul (phi21 p) (phi21 q) →
      phi21 (CubicAlg.mul p (CubicAlg.smul k q)) = CubicAlg.mul (phi21 p) (phi21 (CubicAlg.smul k q)) :=
    fun k p q h => by rw [CubicAlg.smul_mul_right, hsmul, hsmul, CubicAlg.smul_mul_right, h]
  have hallq : ∀ (i : Fin 3) (q : CubicAlg RatQ.four),
      phi21 (CubicAlg.mul (CubicAlg.basisU RatQ.four i) q) = CubicAlg.mul (phi21 (CubicAlg.basisU RatQ.four i)) (phi21 q) :=
    fun i q => by
      rw [CubicAlg.decomp q]
      exact hR _ _ _ (hR _ _ _ (hSR _ _ _ (hbasis i ⟨0, by decide⟩))
                               (hSR _ _ _ (hbasis i ⟨1, by decide⟩)))
                     (hSR _ _ _ (hbasis i ⟨2, by decide⟩))
  rw [CubicAlg.decomp p]
  exact hL _ _ _ (hL _ _ _ (hSL _ _ _ (hallq ⟨0, by decide⟩ q))
                           (hSL _ _ _ (hallq ⟨1, by decide⟩ q)))
                 (hSL _ _ _ (hallq ⟨2, by decide⟩ q))

theorem a22Star_mul (z w : A22RepAlg) :
    a22Star (CubicAlg.mul z.1 w.1, CubicAlg.mul z.2 w.2) =
      (CubicAlg.mul (a22Star z).1 (a22Star w).1, CubicAlg.mul (a22Star z).2 (a22Star w).2) := by
  unfold a22Star
  rw [phi21_mul, phi12_mul]

instance instA22RepAlg : InvolutionAlg RatQ A22RepAlg where
  zero := (CubicAlg.zero RatQ.two, CubicAlg.zero RatQ.four)
  add := fun p q => (CubicAlg.add p.1 q.1, CubicAlg.add p.2 q.2)
  neg := fun p => (CubicAlg.neg p.1, CubicAlg.neg p.2)
  mul := fun p q => (CubicAlg.mul p.1 q.1, CubicAlg.mul p.2 q.2)
  smul := fun k p => (CubicAlg.smul k p.1, CubicAlg.smul k p.2)
  add_assoc := fun p q r => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩; rcases q with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩; rcases r with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.add, KField.add_assoc]
  add_comm := fun p q => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩; rcases q with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.add, KField.add_comm]
  zero_add := fun p => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.zero, CubicAlg.add, KField.zero_add]
  add_neg := fun p => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.zero, CubicAlg.add, CubicAlg.neg, KField.add_neg]
  mul_assoc := fun p q r => by
    show (CubicAlg.mul (CubicAlg.mul p.1 q.1) r.1, CubicAlg.mul (CubicAlg.mul p.2 q.2) r.2) =
         (CubicAlg.mul p.1 (CubicAlg.mul q.1 r.1), CubicAlg.mul p.2 (CubicAlg.mul q.2 r.2))
    rw [CubicAlg.mul_assoc, CubicAlg.mul_assoc]
  mul_comm := fun p q => by
    show (CubicAlg.mul p.1 q.1, CubicAlg.mul p.2 q.2) = (CubicAlg.mul q.1 p.1, CubicAlg.mul q.2 p.2)
    rw [CubicAlg.mul_comm p.1, CubicAlg.mul_comm p.2]
  left_distrib := fun p q r => by
    show (CubicAlg.mul p.1 (CubicAlg.add q.1 r.1), CubicAlg.mul p.2 (CubicAlg.add q.2 r.2)) =
         (CubicAlg.add (CubicAlg.mul p.1 q.1) (CubicAlg.mul p.1 r.1),
          CubicAlg.add (CubicAlg.mul p.2 q.2) (CubicAlg.mul p.2 r.2))
    rw [CubicAlg.left_distrib, CubicAlg.left_distrib]
  smul_add := fun k p q => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩; rcases q with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.smul, CubicAlg.add, KField.left_distrib]
  add_smul := fun k l p => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.smul, CubicAlg.add, KField.right_distrib]
  mul_smul := fun k l p => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.smul, KField.mul_assoc]
  one_smul := fun p => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [CubicAlg.smul, KField.one_mul]
  smul_mul_left := fun k p q => by
    show (CubicAlg.mul (CubicAlg.smul k p.1) q.1, CubicAlg.mul (CubicAlg.smul k p.2) q.2) =
         (CubicAlg.smul k (CubicAlg.mul p.1 q.1), CubicAlg.smul k (CubicAlg.mul p.2 q.2))
    rw [CubicAlg.smul_mul_left, CubicAlg.smul_mul_left]
  star := a22Star
  star_add := fun p q => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩; rcases q with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp [a22Star, phi12, phi21, CubicAlg.add, KField.left_distrib]
  star_smul := fun k p => by
    rcases p with ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    simp only [a22Star, phi12, phi21, CubicAlg.smul]
    congr 1 <;> congr 1 <;> rw [← KField.mul_assoc, KField.mul_comm _ k, KField.mul_assoc]
  star_mul := a22Star_mul
  star_star := a22Star_star

/-- The involution product p(a, b) = a* b*. -/
def p_starStar : RepPoly RatQ := ⟨KField.zero, KField.zero, KField.zero, KField.one⟩

def a22RepMap (w : Fin 2 → RatQ) : A22RepAlg :=
  (⟨KField.zero, w ⟨0, by decide⟩, KField.zero⟩,
   ⟨KField.zero, w ⟨1, by decide⟩, KField.zero⟩)

theorem A22_has_faithful_rep :
    IsFaithful a22RepMap ∧ IsAssocCommRep A22 A22RepAlg p_starStar a22RepMap := by
  constructor
  · intro u v h
    funext ⟨rv, hrv⟩
    match rv with
    | 0 => exact congrArg (fun z : A22RepAlg => z.1.x1) h
    | 1 => exact congrArg (fun z : A22RepAlg => z.2.x1) h
  · refine ⟨?_, ?_, ?_⟩
    · intro u v
      simp [a22RepMap, vecAdd, aAdd, CommAssocAlg.add, CubicAlg.add, KField.zero_add]
    · intro k u
      simp [a22RepMap, vecSmul, aSmul, CommAssocAlg.smul, CubicAlg.smul, KField.mul_zero]
    · intro u v
      have hmul : evalP p_starStar (a22RepMap u) (a22RepMap v) =
          aMul (K := RatQ) (a22Star (a22RepMap u)) (a22Star (a22RepMap v)) := by
        unfold evalP p_starStar
        rw [aZero_smul, aZero_smul, aZero_smul, aOne_smul, aZero_add, aZero_add, aZero_add]
        rfl
      rw [hmul]
      have h2 : A22.mul u v ⟨0, by decide⟩ = KField.mul (KField.mul (u ⟨1, by decide⟩) (v ⟨1, by decide⟩)) RatQ.two ∧
                A22.mul u v ⟨1, by decide⟩ = KField.mul (u ⟨0, by decide⟩) (v ⟨0, by decide⟩) := by
        constructor <;> simp [EvoAlg.mul, finSum, A22, Fin.castSucc, Fin.last,
          KField.mul_zero, KField.mul_one, KField.zero_add, KField.add_zero]
      unfold a22RepMap
      rw [h2.1, h2.2]
      change (⟨KField.zero, KField.mul (KField.mul (u ⟨1, by decide⟩) (v ⟨1, by decide⟩)) RatQ.two, KField.zero⟩,
              ⟨KField.zero, KField.mul (u ⟨0, by decide⟩) (v ⟨0, by decide⟩), KField.zero⟩) =
             (CubicAlg.mul (a22Star (⟨KField.zero, u ⟨0, by decide⟩, KField.zero⟩,
                                     ⟨KField.zero, u ⟨1, by decide⟩, KField.zero⟩)).1
                           (a22Star (⟨KField.zero, v ⟨0, by decide⟩, KField.zero⟩,
                                     ⟨KField.zero, v ⟨1, by decide⟩, KField.zero⟩)).1,
              CubicAlg.mul (a22Star (⟨KField.zero, u ⟨0, by decide⟩, KField.zero⟩,
                                     ⟨KField.zero, u ⟨1, by decide⟩, KField.zero⟩)).2
                           (a22Star (⟨KField.zero, v ⟨0, by decide⟩, KField.zero⟩,
                                     ⟨KField.zero, v ⟨1, by decide⟩, KField.zero⟩)).2)
      simp only [a22Star, phi12, phi21, CubicAlg.mul, RatQ.four,
                 KField.zero_mul, KField.mul_zero, KField.zero_add, KField.add_zero]
      congr 1
      · congr 1
        rw [KField.mul_comm RatQ.two]
      · congr 1
        have h3 : KField.mul (KField.mul RatQ.two RatQ.two)
                    (KField.mul (KField.mul RatQ.half (u ⟨0, by decide⟩))
                                (KField.mul RatQ.half (v ⟨0, by decide⟩))) =
                  KField.mul (u ⟨0, by decide⟩) (v ⟨0, by decide⟩) := by
          have mA := KField.mul_assoc (K := RatQ)
          have mC := KField.mul_comm (K := RatQ)
          have h2h : KField.mul RatQ.two RatQ.half = KField.one := RatQ.two_mul_half
          have hmid : KField.mul (KField.mul RatQ.half (u ⟨0, by decide⟩))
                                 (KField.mul RatQ.half (v ⟨0, by decide⟩)) =
                      KField.mul (KField.mul RatQ.half RatQ.half)
                                 (KField.mul (u ⟨0, by decide⟩) (v ⟨0, by decide⟩)) := by
            rw [mA RatQ.half (u ⟨0, by decide⟩), ← mA (u ⟨0, by decide⟩) RatQ.half,
                mC (u ⟨0, by decide⟩) RatQ.half, mA RatQ.half (u ⟨0, by decide⟩), ← mA]
          rw [hmid, ← mA]
          have h4hh : KField.mul (KField.mul RatQ.two RatQ.two) (KField.mul RatQ.half RatQ.half) = KField.one := by
            rw [mA RatQ.two RatQ.two, ← mA RatQ.two RatQ.half RatQ.half, h2h, KField.one_mul, h2h]
          rw [h4hh, KField.one_mul]
        exact h3.symm

/-! ## 6. Master Combined Negative Resolution of Question 38 (q:hopf) -/

/-- Complete negative resolution of BOTH parts of Question 38 (q:hopf) from arXiv:2610.22248:
    (1) For EVERY field K and EVERY dimension n ≥ 3, the perfect evolution algebra K^n has a
        faithful tight universal p-algebra (for p(a,b) = a b*), yet NO tight universal p-algebra
        of K^n is isomorphic as a K-algebra to any unital algebra H representing Aut(K^n).
    (2) Over EVERY field K, the 3-dimensional perfect evolution algebra E3 has nontrivial
        automorphism group (E3_swap ≠ id), yet has NO faithful associative commutative
        representation for ANY polynomial p.
    (3) Over EVERY field K, the 1-dimensional perfect evolution algebra K^1 has trivial
        automorphism group, yet HAS a faithful associative commutative representation.
    (4) Over Q (RatQ), the 2-dimensional non-associative perfect evolution algebra A_{2,2}
        has trivial automorphism group, yet HAS a faithful associative commutative representation. -/
theorem question38_complete_negative_resolution :
    (∀ (K : Type) [KField K] {n : Nat} (_hn : 3 ≤ n)
       (H : Type) [UnitalCommAssocAlg K H] (_hRep : RepresentsAutScheme (diagEvo K n) H)
       (T : Type) [InvolutionAlg K T] (ρ : (Fin n → K) → T)
       (_hTight : IsTightUniversalPAlg (diagEvo K n) (p_abStar K) T ρ),
       KAlgEquiv K T H → False) ∧
    (∀ (K : Type) [KField K],
       IsPerfect (E3 K) ∧
       (E3_swap K ≠ EvoAut.id (E3 K)) ∧
       (∀ (X : Type) [InvolutionAlg K X] (p : RepPoly K) (σ : (Fin 3 → K) → X),
          IsAssocCommRep (E3 K) X p σ → ¬ IsFaithful σ)) ∧
    (∀ (K : Type) [KField K],
       IsPerfect (diagEvo K 1) ∧
       (∀ φ : EvoAut (diagEvo K 1), φ = EvoAut.id (diagEvo K 1)) ∧
       (IsFaithful (fun u : Fin 1 → K => u) ∧
        IsAssocCommRep (diagEvo K 1) (Fin 1 → K) (p_abStar K) (fun u => u))) ∧
    (IsPerfect A22 ∧
     (∃ u v w : Fin 2 → RatQ, A22.mul (A22.mul u v) w ≠ A22.mul u (A22.mul v w)) ∧
     (∀ φ : EvoAut A22, φ = EvoAut.id A22) ∧
     (IsFaithful a22RepMap ∧ IsAssocCommRep A22 A22RepAlg p_starStar a22RepMap)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n hn H _ hRep T _ ρ hTight
    exact q38_part1_refuted K hn H hRep T ρ hTight
  · intro K _
    exact ⟨E3_isPerfect K, E3_aut_nontrivial K,
           fun X _ p σ hσ => (E3_no_faithful_rep K X p σ hσ).2⟩
  · intro K _
    exact ⟨diagEvo_isPerfect K 1, diagEvo_dim1_aut_trivial K,
           (diagEvo_faithful_tight_universal K 1).1,
           (diagEvo_faithful_tight_universal K 1).2.isRep⟩
  · exact ⟨A22_isPerfect, A22_not_associative, A22_aut_trivial, A22_has_faithful_rep⟩

end EvolutionHopfQ38

#print axioms EvolutionHopfQ38.q38_part1_refuted
#print axioms EvolutionHopfQ38.E3_no_faithful_rep
#print axioms EvolutionHopfQ38.diagEvo_dim1_aut_trivial
#print axioms EvolutionHopfQ38.A22_aut_trivial
#print axioms EvolutionHopfQ38.A22_has_faithful_rep
#print axioms EvolutionHopfQ38.question38_complete_negative_resolution


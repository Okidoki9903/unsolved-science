/-
  Rigidity of the Generic Four-Dimensional Nilpotent Evolution Algebra within N_4

  Resolves the explicit yes/no subquestion of Question 19 (label `q:degen`) in:
    I. Kaygorodov, C. Martín González, and A. Viruel,
    "Evolution algebras: a survey of results and a list of open problems",
    arXiv:2610.22248 (October 2026):

      "Is the generic nilpotent evolution algebra of Proposition~\ref{prop:nil}
       rigid within \mathcal{N}_n when n=4?"

  Answer: YES (both geometrically and formally).

  Main theorems formalized in pure Lean 4 (Init-only, zero external imports):
  1. `polyObstruction_SUT4`: For every strictly upper triangular 4D nilpotent
     evolution algebra M over any commutative ring R, the degree-6 non-associative
     polynomial expression
       P(x) = ((x * x) * (x * x)) * (x * x) - (x * (x * x)) * (x * (x * x))
     evaluates identically to (0, 0, 0, a12^2 * a13 * a23 * a34 * x0^6).
  2. `orbit_A0_eq_open_locus`: Over any quadratically closed field K (in particular,
     any algebraically closed field of any characteristic, including char K = 2),
     for every A in N_4(K):
       A ≅ A_0  <->  ∃ x : V4 K, P_A(x) ≠ 0.
     Thus the GL_4(K)-orbit O(A_0) is Zariski-open in N_4(K): it is the exact
     intersection of N_4(K) with the Zariski-open complement of the closed
     polynomial-identity locus {A : ∀ x, P_A(x) = 0}.
  3. `universal_degeneration`: Over any quadratically closed field K, every
     M in N_4(K) is the t = 0 specialization of an explicit 1-parameter family
     M_t in N_4(K) with M_t ≅ A_0 for all t outside a finite set of at most
     4 scalars. Hence O(A_0) is Zariski-dense in N_4(K) and A_0 is the unique
     rigid algebra in N_4(K).
  4. `formal_rigidity_A0_in_N4`: Over any field K with char K ≠ 2, every formal
     deformation M_t in SUT4(K[[t]]) of A_0 (reducing to A_0 modulo t) is
     formally equivalent to the trivial deformation A_0[[t]] via an explicit
     K[[t]]-algebra isomorphism reducing to the identity modulo t.
-/

namespace RigidityNilpotentEvo4

-- ============================================================================
-- Section 1: Commutative Rings, Fields, and Quadratically Closed Fields
-- ============================================================================

class CommRing (R : Type) extends Zero R, One R, Add R, Neg R, Mul R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

instance [CommRing R] : Sub R := ⟨fun a b => a + (-b)⟩

namespace CommRing

variable {R : Type} [CommRing R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem neg_add_cancel (a : R) : -a + a = 0 := by
  rw [CommRing.add_comm, CommRing.add_neg_cancel]

theorem mul_one (a : R) : a * 1 = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  have h2 : (-a + a) + b = (-a + a) + c := by
    rw [CommRing.add_assoc, CommRing.add_assoc]; exact h1
  rw [neg_add_cancel, CommRing.zero_add, CommRing.zero_add] at h2
  exact h2

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  apply add_left_cancel (a := c)
  rw [CommRing.add_comm c a, CommRing.add_comm c b]
  exact h

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  have h : a * 0 + a * 0 = a * (0 + 0) := (CommRing.left_distrib a 0 0).symm
  rw [CommRing.zero_add] at h
  rw [h, add_zero]

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, CommRing.add_neg_cancel]

theorem neg_zero : -(0 : R) = 0 :=
  (neg_unique (add_zero (0 : R))).symm

theorem neg_neg (a : R) : -(-a) = a :=
  (neg_unique (neg_add_cancel a)).symm

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply (neg_unique ?_).symm
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := CommRing.add_assoc _ _ _
    _ = a + ((-a + -b) + b) := by rw [CommRing.add_comm b (-a + -b)]
    _ = a + (-a + (-b + b)) := by rw [CommRing.add_assoc]
    _ = a + (-a + 0) := by rw [neg_add_cancel]
    _ = a + -a := by rw [add_zero]
    _ = 0 := CommRing.add_neg_cancel a

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply neg_unique
  rw [← CommRing.left_distrib, CommRing.add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CommRing.mul_comm, mul_neg, CommRing.mul_comm]

theorem sub_def (a b : R) : a - b = a + -b := rfl

theorem sub_self (a : R) : a - a = 0 := CommRing.add_neg_cancel a

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_def, neg_zero, add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [sub_def, CommRing.zero_add]

theorem sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a + -b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [CommRing.add_assoc, neg_add_cancel, add_zero, CommRing.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_def, sub_def, CommRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_def, sub_def, right_distrib, neg_mul]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_def, CommRing.add_assoc, CommRing.add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_def, CommRing.add_assoc, neg_add_cancel, add_zero]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CommRing.add_assoc, CommRing.add_comm a b, CommRing.add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CommRing.mul_assoc, CommRing.mul_comm a b, CommRing.mul_assoc]

end CommRing

class Field (K : Type) extends CommRing K where
  one_ne_zero : (1 : K) ≠ 0
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = 1
  inv_zero : inv 0 = 0

namespace Field

variable {K : Type} [Field K]

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : Field.inv a * a = 1 := by
  rw [CommRing.mul_comm, Field.mul_inv_cancel a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : Field.inv a * (a * b) = Field.inv a * 0 := congrArg (fun x => Field.inv a * x) hab
  rw [← CommRing.mul_assoc, inv_mul_cancel ha, CommRing.one_mul, CommRing.mul_zero] at h1
  exact hb h1

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exact False.elim (mul_ne_zero ha hb h)

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : Field.inv a ≠ 0 := by
  intro h
  have h1 := Field.mul_inv_cancel a ha
  rw [h, CommRing.mul_zero] at h1
  exact Field.one_ne_zero h1.symm

end Field

/-- A quadratically closed field (every algebraically closed field of any
    characteristic satisfies this condition). -/
class QuadClosedField (K : Type) extends Field K where
  exists_sqrt : ∀ a : K, ∃ s : K, s * s = a

-- ============================================================================
-- Section 2: Four-Dimensional Algebras, Isomorphisms, and N_4
-- ============================================================================

/-- Coordinate vectors in R^4. -/
structure V4 (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

namespace V4

@[ext]
theorem ext {R : Type} {u v : V4 R} (h0 : u.c0 = v.c0) (h1 : u.c1 = v.c1)
    (h2 : u.c2 = v.c2) (h3 : u.c3 = v.c3) : u = v := by
  cases u; cases v; cases h0; cases h1; cases h2; cases h3; rfl

variable {R : Type} [CommRing R]

def zero : V4 R := ⟨0, 0, 0, 0⟩
def add (u v : V4 R) : V4 R := ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3⟩
def neg (u : V4 R) : V4 R := ⟨-u.c0, -u.c1, -u.c2, -u.c3⟩
def sub (u v : V4 R) : V4 R := ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3⟩
def smul (r : R) (u : V4 R) : V4 R := ⟨r * u.c0, r * u.c1, r * u.c2, r * u.c3⟩
def e0 : V4 R := ⟨1, 0, 0, 0⟩

instance : Zero (V4 R) := ⟨V4.zero⟩
instance : Add (V4 R) := ⟨V4.add⟩
instance : Neg (V4 R) := ⟨V4.neg⟩
instance : Sub (V4 R) := ⟨V4.sub⟩

@[simp] theorem add_c0 (u v : V4 R) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] theorem add_c1 (u v : V4 R) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] theorem add_c2 (u v : V4 R) : (u + v).c2 = u.c2 + v.c2 := rfl
@[simp] theorem add_c3 (u v : V4 R) : (u + v).c3 = u.c3 + v.c3 := rfl
@[simp] theorem sub_c0 (u v : V4 R) : (u - v).c0 = u.c0 - v.c0 := rfl
@[simp] theorem sub_c1 (u v : V4 R) : (u - v).c1 = u.c1 - v.c1 := rfl
@[simp] theorem sub_c2 (u v : V4 R) : (u - v).c2 = u.c2 - v.c2 := rfl
@[simp] theorem sub_c3 (u v : V4 R) : (u - v).c3 = u.c3 - v.c3 := rfl
@[simp] theorem neg_c0 (u : V4 R) : (-u).c0 = -u.c0 := rfl
@[simp] theorem neg_c1 (u : V4 R) : (-u).c1 = -u.c1 := rfl
@[simp] theorem neg_c2 (u : V4 R) : (-u).c2 = -u.c2 := rfl
@[simp] theorem neg_c3 (u : V4 R) : (-u).c3 = -u.c3 := rfl

end V4

/-- A 4-dimensional R-algebra structure on V4 R. -/
structure Alg4 (R : Type) [CommRing R] where
  mul : V4 R → V4 R → V4 R
  mul_add_left : ∀ x y z, mul (x + y) z = mul x z + mul y z
  mul_add_right : ∀ x y z, mul x (y + z) = mul x y + mul x z
  mul_smul_left : ∀ r x y, mul (V4.smul r x) y = V4.smul r (mul x y)
  mul_smul_right : ∀ r x y, mul x (V4.smul r y) = V4.smul r (mul x y)

/-- An R-algebra isomorphism between two 4-dimensional R-algebras. -/
structure AlgIso {R : Type} [CommRing R] (A B : Alg4 R) where
  toFun : V4 R → V4 R
  invFun : V4 R → V4 R
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ r x, toFun (V4.smul r x) = V4.smul r (toFun x)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

namespace AlgIso

variable {R : Type} [CommRing R]

theorem map_zero {A B : Alg4 R} (φ : AlgIso A B) : φ.toFun 0 = 0 := by
  have h := φ.map_smul 0 0
  have h0 : V4.smul (0 : R) (0 : V4 R) = 0 := by
    apply V4.ext <;> exact CommRing.zero_mul 0
  rw [h0] at h
  rw [h]
  apply V4.ext <;> exact CommRing.zero_mul _

theorem map_neg {A B : Alg4 R} (φ : AlgIso A B) (x : V4 R) :
    φ.toFun (-x) = -(φ.toFun x) := by
  have h := φ.map_smul (-1 : R) x
  have h1 : V4.smul (-1 : R) x = -x := by
    apply V4.ext <;> dsimp [V4.smul, Neg.neg, V4.neg] <;>
      rw [CommRing.neg_mul, CommRing.one_mul]
  have h2 : V4.smul (-1 : R) (φ.toFun x) = -(φ.toFun x) := by
    apply V4.ext <;> dsimp [V4.smul, Neg.neg, V4.neg] <;>
      rw [CommRing.neg_mul, CommRing.one_mul]
  rw [h1, h2] at h
  exact h

theorem map_sub {A B : Alg4 R} (φ : AlgIso A B) (x y : V4 R) :
    φ.toFun (x - y) = φ.toFun x - φ.toFun y := by
  have h1 : x - y = x + (-y) := by apply V4.ext <;> rfl
  have h2 : φ.toFun x - φ.toFun y = φ.toFun x + -(φ.toFun y) := by apply V4.ext <;> rfl
  rw [h1, h2, φ.map_add, map_neg]

def refl (A : Alg4 R) : AlgIso A A where
  toFun := id
  invFun := id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul := fun _ _ => rfl

def symm {A B : Alg4 R} (φ : AlgIso A B) : AlgIso B A where
  toFun := φ.invFun
  invFun := φ.toFun
  map_add := fun x y => by
    have h := congrArg φ.invFun (φ.map_add (φ.invFun x) (φ.invFun y))
    rw [φ.left_inv, φ.right_inv, φ.right_inv] at h
    exact h.symm
  map_smul := fun r x => by
    have h := congrArg φ.invFun (φ.map_smul r (φ.invFun x))
    rw [φ.left_inv, φ.right_inv] at h
    exact h.symm
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_mul := fun x y => by
    have h := congrArg φ.invFun (φ.map_mul (φ.invFun x) (φ.invFun y))
    rw [φ.left_inv, φ.right_inv, φ.right_inv] at h
    exact h.symm

def trans {A B C : Alg4 R} (φ : AlgIso A B) (ψ : AlgIso B C) : AlgIso A C where
  toFun := fun x => ψ.toFun (φ.toFun x)
  invFun := fun z => φ.invFun (ψ.invFun z)
  map_add := fun x y => by rw [φ.map_add, ψ.map_add]
  map_smul := fun r x => by rw [φ.map_smul, ψ.map_smul]
  left_inv := fun x => by rw [ψ.left_inv, φ.left_inv]
  right_inv := fun z => by rw [φ.right_inv, ψ.right_inv]
  map_mul := fun x y => by rw [φ.map_mul, ψ.map_mul]

end AlgIso

/-- Strictly upper triangular 4x4 structure matrix of a 4-dimensional nilpotent
    evolution algebra:
      e_1^2 = a12 e_2 + a13 e_3 + a14 e_4
      e_2^2 =           a23 e_3 + a24 e_4
      e_3^2 =                     a34 e_4
      e_4^2 = 0,   e_i e_j = 0 (i ≠ j). -/
structure SUT4 (R : Type) where
  a12 : R
  a13 : R
  a14 : R
  a23 : R
  a24 : R
  a34 : R

namespace SUT4

variable {R : Type} [CommRing R]

def mulFun (M : SUT4 R) (x y : V4 R) : V4 R :=
  ⟨0,
   M.a12 * (x.c0 * y.c0),
   M.a13 * (x.c0 * y.c0) + M.a23 * (x.c1 * y.c1),
   M.a14 * (x.c0 * y.c0) + M.a24 * (x.c1 * y.c1) + M.a34 * (x.c2 * y.c2)⟩

def toAlg (M : SUT4 R) : Alg4 R where
  mul := mulFun M
  mul_add_left := fun x y z => by
    apply V4.ext
    · simp only [mulFun, V4.add_c0]; rw [CommRing.zero_add]
    · simp only [mulFun, V4.add_c0, V4.add_c1]
      rw [CommRing.right_distrib, CommRing.left_distrib]
    · simp only [mulFun, V4.add_c0, V4.add_c1, V4.add_c2]
      rw [CommRing.right_distrib, CommRing.right_distrib,
          CommRing.left_distrib, CommRing.left_distrib]
      rw [CommRing.add_assoc, CommRing.add_left_comm (M.a13 * (y.c0 * z.c0)),
          ← CommRing.add_assoc]
    · simp only [mulFun, V4.add_c0, V4.add_c1, V4.add_c2, V4.add_c3]
      rw [CommRing.right_distrib, CommRing.right_distrib, CommRing.right_distrib,
          CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib]
      let A1 := M.a14 * (x.c0 * z.c0)
      let A2 := M.a14 * (y.c0 * z.c0)
      let B1 := M.a24 * (x.c1 * z.c1)
      let B2 := M.a24 * (y.c1 * z.c1)
      let C1 := M.a34 * (x.c2 * z.c2)
      let C2 := M.a34 * (y.c2 * z.c2)
      show ((A1 + A2) + (B1 + B2)) + (C1 + C2) = ((A1 + B1) + C1) + ((A2 + B2) + C2)
      calc ((A1 + A2) + (B1 + B2)) + (C1 + C2)
          = (A1 + (A2 + (B1 + B2))) + (C1 + C2) := by rw [CommRing.add_assoc A1 A2]
        _ = (A1 + (B1 + (A2 + B2))) + (C1 + C2) := by rw [CommRing.add_left_comm A2 B1 B2]
        _ = ((A1 + B1) + (A2 + B2)) + (C1 + C2) := by rw [← CommRing.add_assoc A1 B1]
        _ = (A1 + B1) + ((A2 + B2) + (C1 + C2)) := CommRing.add_assoc _ _ _
        _ = (A1 + B1) + (C1 + ((A2 + B2) + C2)) := by rw [CommRing.add_left_comm (A2 + B2) C1 C2]
        _ = ((A1 + B1) + C1) + ((A2 + B2) + C2) := (CommRing.add_assoc _ _ _).symm
  mul_add_right := fun x y z => by
    apply V4.ext
    · simp only [mulFun, V4.add_c0]; rw [CommRing.zero_add]
    · simp only [mulFun, V4.add_c0, V4.add_c1]
      rw [CommRing.left_distrib, CommRing.left_distrib]
    · simp only [mulFun, V4.add_c0, V4.add_c1, V4.add_c2]
      rw [CommRing.left_distrib, CommRing.left_distrib,
          CommRing.left_distrib, CommRing.left_distrib]
      rw [CommRing.add_assoc, CommRing.add_left_comm (M.a13 * (x.c0 * z.c0)),
          ← CommRing.add_assoc]
    · simp only [mulFun, V4.add_c0, V4.add_c1, V4.add_c2, V4.add_c3]
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib,
          CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib]
      let A1 := M.a14 * (x.c0 * y.c0)
      let A2 := M.a14 * (x.c0 * z.c0)
      let B1 := M.a24 * (x.c1 * y.c1)
      let B2 := M.a24 * (x.c1 * z.c1)
      let C1 := M.a34 * (x.c2 * y.c2)
      let C2 := M.a34 * (x.c2 * z.c2)
      show ((A1 + A2) + (B1 + B2)) + (C1 + C2) = ((A1 + B1) + C1) + ((A2 + B2) + C2)
      calc ((A1 + A2) + (B1 + B2)) + (C1 + C2)
          = (A1 + (A2 + (B1 + B2))) + (C1 + C2) := by rw [CommRing.add_assoc A1 A2]
        _ = (A1 + (B1 + (A2 + B2))) + (C1 + C2) := by rw [CommRing.add_left_comm A2 B1 B2]
        _ = ((A1 + B1) + (A2 + B2)) + (C1 + C2) := by rw [← CommRing.add_assoc A1 B1]
        _ = (A1 + B1) + ((A2 + B2) + (C1 + C2)) := CommRing.add_assoc _ _ _
        _ = (A1 + B1) + (C1 + ((A2 + B2) + C2)) := by rw [CommRing.add_left_comm (A2 + B2) C1 C2]
        _ = ((A1 + B1) + C1) + ((A2 + B2) + C2) := (CommRing.add_assoc _ _ _).symm
  mul_smul_left := fun r x y => by
    apply V4.ext
    · dsimp [mulFun, V4.smul]; rw [CommRing.mul_zero]
    · dsimp [mulFun, V4.smul]
      rw [CommRing.mul_assoc r x.c0 y.c0, CommRing.mul_left_comm M.a12 r]
    · dsimp [mulFun, V4.smul]
      rw [CommRing.left_distrib,
          CommRing.mul_assoc r x.c0 y.c0, CommRing.mul_left_comm M.a13 r,
          CommRing.mul_assoc r x.c1 y.c1, CommRing.mul_left_comm M.a23 r]
    · dsimp [mulFun, V4.smul]
      rw [CommRing.left_distrib, CommRing.left_distrib,
          CommRing.mul_assoc r x.c0 y.c0, CommRing.mul_left_comm M.a14 r,
          CommRing.mul_assoc r x.c1 y.c1, CommRing.mul_left_comm M.a24 r,
          CommRing.mul_assoc r x.c2 y.c2, CommRing.mul_left_comm M.a34 r]
  mul_smul_right := fun r x y => by
    apply V4.ext
    · dsimp [mulFun, V4.smul]; rw [CommRing.mul_zero]
    · dsimp [mulFun, V4.smul]
      rw [CommRing.mul_left_comm x.c0 r y.c0, CommRing.mul_left_comm M.a12 r]
    · dsimp [mulFun, V4.smul]
      rw [CommRing.left_distrib,
          CommRing.mul_left_comm x.c0 r y.c0, CommRing.mul_left_comm M.a13 r,
          CommRing.mul_left_comm x.c1 r y.c1, CommRing.mul_left_comm M.a23 r]
    · dsimp [mulFun, V4.smul]
      rw [CommRing.left_distrib, CommRing.left_distrib,
          CommRing.mul_left_comm x.c0 r y.c0, CommRing.mul_left_comm M.a14 r,
          CommRing.mul_left_comm x.c1 r y.c1, CommRing.mul_left_comm M.a24 r,
          CommRing.mul_left_comm x.c2 r y.c2, CommRing.mul_left_comm M.a34 r]

/-- The canonical representative of the generic 4-dimensional nilpotent
    evolution algebra: e_1^2 = e_2 + e_3, e_2^2 = e_3, e_3^2 = e_4, e_4^2 = 0. -/
def M0 : SUT4 R := ⟨1, 1, 0, 1, 0, 1⟩

/-- The algebra with all six strictly upper triangular entries equal to 1
    (as in Proposition 20(3) of arXiv:2610.22248). -/
def MAllOnes : SUT4 R := ⟨1, 1, 1, 1, 1, 1⟩

def A0 : Alg4 R := (M0 : SUT4 R).toAlg

end SUT4

/-- Membership in the variety N_4(K) of 4-dimensional nilpotent evolution algebras
    (by Casas-Ladra-Omirov-Rozikov, every nilpotent evolution algebra has a
    strictly upper triangular structure matrix in some natural basis). -/
def IsNilpEvo4 {R : Type} [CommRing R] (A : Alg4 R) : Prop :=
  ∃ M : SUT4 R, Nonempty (AlgIso A M.toAlg)

-- ============================================================================
-- Section 3: The Master Degree-6 Polynomial Obstruction (All Characteristics)
-- ============================================================================

/-- The degree-6 non-associative polynomial expression
      P_A(x) = ((x * x) * (x * x)) * (x * x) - (x * (x * x)) * (x * (x * x)). -/
def polyObstruction {R : Type} [CommRing R] (A : Alg4 R) (x : V4 R) : V4 R :=
  let x2 := A.mul x x
  let x2_sq := A.mul x2 x2
  let lhs := A.mul x2_sq x2
  let x_x2 := A.mul x x2
  let rhs := A.mul x_x2 x_x2
  lhs - rhs

/-- The polynomial obstruction is natural under algebra isomorphisms. -/
theorem map_polyObstruction {R : Type} [CommRing R] {A B : Alg4 R}
    (φ : AlgIso A B) (x : V4 R) :
    φ.toFun (polyObstruction A x) = polyObstruction B (φ.toFun x) := by
  dsimp [polyObstruction]
  rw [φ.map_sub, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul, φ.map_mul]

/-- The Zariski-open condition ∃ x, P_A(x) ≠ 0 is invariant under isomorphism. -/
theorem exists_polyObstruction_ne_zero_iff {R : Type} [CommRing R] {A B : Alg4 R}
    (φ : AlgIso A B) :
    (∃ x : V4 R, polyObstruction A x ≠ 0) ↔ (∃ y : V4 R, polyObstruction B y ≠ 0) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨φ.toFun x, ?_⟩
    intro h0
    rw [← map_polyObstruction φ x] at h0
    have h1 := congrArg φ.invFun h0
    rw [φ.left_inv] at h1
    have h2 : φ.invFun 0 = 0 := (AlgIso.symm φ).map_zero
    rw [h2] at h1
    exact hx h1
  · rintro ⟨y, hy⟩
    refine ⟨φ.invFun y, ?_⟩
    intro h0
    have h1 := congrArg φ.toFun h0
    rw [map_polyObstruction φ (φ.invFun y), φ.right_inv, φ.map_zero] at h1
    exact hy h1

/-- Exact evaluation of the master polynomial obstruction on any strictly upper
    triangular 4-dimensional nilpotent evolution algebra over ANY commutative ring. -/
theorem polyObstruction_SUT4 {R : Type} [CommRing R] (M : SUT4 R) (x : V4 R) :
    polyObstruction M.toAlg x =
      ⟨0, 0, 0,
       M.a12 * M.a12 * M.a13 * M.a23 * M.a34 *
         (x.c0 * x.c0 * (x.c0 * x.c0) * (x.c0 * x.c0))⟩ := by
  dsimp [polyObstruction, SUT4.toAlg, SUT4.mulFun]
  apply V4.ext
  · simp only [V4.sub_c0, CommRing.sub_self]
  · simp only [V4.sub_c1, CommRing.zero_mul, CommRing.mul_zero, CommRing.sub_self]
  · simp only [V4.sub_c2, CommRing.zero_mul, CommRing.mul_zero, CommRing.zero_add, CommRing.sub_self]
  · simp only [V4.sub_c3, CommRing.zero_mul, CommRing.mul_zero, CommRing.zero_add]
    let s0 := x.c0 * x.c0
    let s1 := x.c1 * x.c1
    let P := M.a12 * s0
    let Q := M.a13 * s0 + M.a23 * s1
    let L := M.a34 * (M.a23 * (P * P) * Q)
    let K := M.a34 * ((M.a23 * (x.c1 * P)) * (M.a23 * (x.c1 * P)))
    show L - K = M.a12 * M.a12 * M.a13 * M.a23 * M.a34 * (s0 * s0 * s0)
    -- First expand L = T1 + T2 where T2 = K:
    have hL : L = M.a34 * (M.a23 * (P * P) * (M.a13 * s0)) +
                  M.a34 * (M.a23 * (P * P) * (M.a23 * s1)) := by
      dsimp [L, Q]
      rw [CommRing.left_distrib, CommRing.left_distrib]
    have hT2 : M.a34 * (M.a23 * (P * P) * (M.a23 * s1)) = K := by
      dsimp [K, s1]
      apply congrArg (fun z => M.a34 * z)
      -- Goal: a23 * (P * P) * (a23 * (x.c1 * x.c1)) = (a23 * (x.c1 * P)) * (a23 * (x.c1 * P))
      calc M.a23 * (P * P) * (M.a23 * (x.c1 * x.c1))
          = M.a23 * M.a23 * ((P * P) * (x.c1 * x.c1)) := by
              rw [CommRing.mul_assoc, CommRing.mul_left_comm (P * P) M.a23,
                  ← CommRing.mul_assoc]
        _ = M.a23 * M.a23 * ((x.c1 * P) * (x.c1 * P)) := by
              apply congrArg (fun z => M.a23 * M.a23 * z)
              calc (P * P) * (x.c1 * x.c1)
                  = P * (P * (x.c1 * x.c1)) := CommRing.mul_assoc _ _ _
                _ = P * (x.c1 * (P * x.c1)) := by rw [CommRing.mul_left_comm P x.c1 x.c1]
                _ = (P * x.c1) * (P * x.c1) := (CommRing.mul_assoc _ _ _).symm
                _ = (x.c1 * P) * (x.c1 * P) := by rw [CommRing.mul_comm P x.c1]
        _ = (M.a23 * (x.c1 * P)) * (M.a23 * (x.c1 * P)) := by
              rw [CommRing.mul_assoc, CommRing.mul_left_comm M.a23 (x.c1 * P),
                  ← CommRing.mul_assoc]
    have hT1 : M.a34 * (M.a23 * (P * P) * (M.a13 * s0)) =
        M.a12 * M.a12 * M.a13 * M.a23 * M.a34 * (s0 * s0 * s0) := by
      dsimp [P]
      have hPP : (M.a12 * s0) * (M.a12 * s0) = (M.a12 * M.a12) * (s0 * s0) := by
        rw [CommRing.mul_assoc, CommRing.mul_left_comm s0 M.a12, ← CommRing.mul_assoc]
      rw [hPP]
      calc M.a34 * (M.a23 * (M.a12 * M.a12 * (s0 * s0)) * (M.a13 * s0))
          = M.a34 * (M.a23 * (M.a12 * M.a12 * M.a13 * (s0 * s0 * s0))) := by
              apply congrArg (fun z => M.a34 * z)
              rw [CommRing.mul_assoc M.a23]
              apply congrArg (fun z => M.a23 * z)
              rw [CommRing.mul_assoc (M.a12 * M.a12),
                  CommRing.mul_left_comm (s0 * s0) M.a13 s0,
                  ← CommRing.mul_assoc (M.a12 * M.a12)]
        _ = M.a34 * (M.a23 * (M.a12 * M.a12 * M.a13)) * (s0 * s0 * s0) := by
              rw [← CommRing.mul_assoc M.a23, ← CommRing.mul_assoc M.a34]
        _ = M.a12 * M.a12 * M.a13 * M.a23 * M.a34 * (s0 * s0 * s0) := by
              apply congrArg (fun z => z * (s0 * s0 * s0))
              rw [CommRing.mul_comm M.a23 (M.a12 * M.a12 * M.a13),
                  CommRing.mul_comm M.a34]
    rw [hL, hT2, CommRing.add_sub_cancel, hT1]

/-- Over any field K, the master obstruction fails to vanish on M.toAlg
    if and only if all four entries a12, a13, a23, a34 are non-zero. -/
theorem exists_polyObstruction_SUT4_iff {K : Type} [Field K] (M : SUT4 K) :
    (∃ x : V4 K, polyObstruction M.toAlg x ≠ 0) ↔
      (M.a12 ≠ 0 ∧ M.a13 ≠ 0 ∧ M.a23 ≠ 0 ∧ M.a34 ≠ 0) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [polyObstruction_SUT4] at hx
    have hcoeff : M.a12 * M.a12 * M.a13 * M.a23 * M.a34 ≠ 0 := by
      intro h0
      apply hx
      rw [h0, CommRing.zero_mul]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hcoeff; rw [h]; simp only [CommRing.zero_mul]
    · intro h; apply hcoeff; rw [h]; simp only [CommRing.mul_zero, CommRing.zero_mul]
    · intro h; apply hcoeff; rw [h]; simp only [CommRing.mul_zero, CommRing.zero_mul]
    · intro h; apply hcoeff; rw [h]; simp only [CommRing.mul_zero]
  · rintro ⟨h12, h13, h23, h34⟩
    refine ⟨V4.e0, ?_⟩
    rw [polyObstruction_SUT4]
    intro h0
    have hc3 : M.a12 * M.a12 * M.a13 * M.a23 * M.a34 *
        ((1 : K) * 1 * (1 * 1) * (1 * 1)) = 0 := congrArg V4.c3 h0
    simp only [CommRing.mul_one] at hc3
    have hne : M.a12 * M.a12 * M.a13 * M.a23 * M.a34 ≠ 0 :=
      Field.mul_ne_zero (Field.mul_ne_zero (Field.mul_ne_zero (Field.mul_ne_zero h12 h12) h13) h23) h34
    exact hne hc3

-- ============================================================================
-- Section 4: Universal Isomorphism Construction over Any Commutative Ring
-- ============================================================================

/-- Given a strictly upper triangular structure matrix M over ANY commutative ring R
    together with units u1, u2, u3, u4 and offsets d2, d3 satisfying the six
    structural normalization equations, constructs an explicit R-algebra isomorphism
    from M.toAlg to A0. -/
def SUT4.mkIsoA0 {R : Type} [CommRing R] (M : SUT4 R)
    (u1 u2 u3 u4 u1i u2i u3i u4i d2 d3 : R)
    (hu1 : u1 * u1i = 1) (hu2 : u2 * u2i = 1) (hu3 : u3 * u3i = 1) (hu4 : u4 * u4i = 1)
    (heq12 : u2 * M.a12 = u1 * u1)
    (heq13 : u3 * M.a13 = u1 * u1)
    (heq23 : u3 * M.a23 = u2 * u2)
    (heq34 : u4 * M.a34 = u3 * u3)
    (heq24 : d3 * M.a23 + u4 * M.a24 = 0)
    (heq14 : d2 * M.a12 + d3 * M.a13 + u4 * M.a14 = 0) :
    AlgIso M.toAlg (SUT4.A0 : Alg4 R) where
  toFun := fun x =>
    ⟨u1 * x.c0, u2 * x.c1, u3 * x.c2, d2 * x.c1 + d3 * x.c2 + u4 * x.c3⟩
  invFun := fun y =>
    ⟨u1i * y.c0, u2i * y.c1, u3i * y.c2,
     u4i * (y.c3 - d2 * (u2i * y.c1) - d3 * (u3i * y.c2))⟩
  map_add := fun x y => by
    apply V4.ext
    · simp only [V4.add_c0]; exact CommRing.left_distrib _ _ _
    · simp only [V4.add_c1]; exact CommRing.left_distrib _ _ _
    · simp only [V4.add_c2]; exact CommRing.left_distrib _ _ _
    · simp only [V4.add_c1, V4.add_c2, V4.add_c3]
      rw [CommRing.left_distrib, CommRing.left_distrib, CommRing.left_distrib]
      let A1 := d2 * x.c1; let A2 := d2 * y.c1
      let B1 := d3 * x.c2; let B2 := d3 * y.c2
      let C1 := u4 * x.c3; let C2 := u4 * y.c3
      show ((A1 + A2) + (B1 + B2)) + (C1 + C2) = ((A1 + B1) + C1) + ((A2 + B2) + C2)
      calc ((A1 + A2) + (B1 + B2)) + (C1 + C2)
          = (A1 + (A2 + (B1 + B2))) + (C1 + C2) := by rw [CommRing.add_assoc A1 A2]
        _ = (A1 + (B1 + (A2 + B2))) + (C1 + C2) := by rw [CommRing.add_left_comm A2 B1 B2]
        _ = ((A1 + B1) + (A2 + B2)) + (C1 + C2) := by rw [← CommRing.add_assoc A1 B1]
        _ = (A1 + B1) + ((A2 + B2) + (C1 + C2)) := CommRing.add_assoc _ _ _
        _ = (A1 + B1) + (C1 + ((A2 + B2) + C2)) := by rw [CommRing.add_left_comm (A2 + B2) C1 C2]
        _ = ((A1 + B1) + C1) + ((A2 + B2) + C2) := (CommRing.add_assoc _ _ _).symm
  map_smul := fun r x => by
    apply V4.ext
    · dsimp [V4.smul]; exact CommRing.mul_left_comm _ _ _
    · dsimp [V4.smul]; exact CommRing.mul_left_comm _ _ _
    · dsimp [V4.smul]; exact CommRing.mul_left_comm _ _ _
    · dsimp [V4.smul]
      rw [CommRing.left_distrib, CommRing.left_distrib,
          CommRing.mul_left_comm d2 r, CommRing.mul_left_comm d3 r,
          CommRing.mul_left_comm u4 r]
  left_inv := fun x => by
    have hu1' : u1i * u1 = 1 := by rw [CommRing.mul_comm, hu1]
    have hu2' : u2i * u2 = 1 := by rw [CommRing.mul_comm, hu2]
    have hu3' : u3i * u3 = 1 := by rw [CommRing.mul_comm, hu3]
    have hu4' : u4i * u4 = 1 := by rw [CommRing.mul_comm, hu4]
    apply V4.ext
    · dsimp; rw [← CommRing.mul_assoc, hu1', CommRing.one_mul]
    · dsimp; rw [← CommRing.mul_assoc, hu2', CommRing.one_mul]
    · dsimp; rw [← CommRing.mul_assoc, hu3', CommRing.one_mul]
    · dsimp
      rw [← CommRing.mul_assoc u2i u2 x.c1, hu2', CommRing.one_mul,
          ← CommRing.mul_assoc u3i u3 x.c2, hu3', CommRing.one_mul]
      have hsub : d2 * x.c1 + d3 * x.c2 + u4 * x.c3 - d2 * x.c1 - d3 * x.c2 = u4 * x.c3 := by
        calc d2 * x.c1 + d3 * x.c2 + u4 * x.c3 - d2 * x.c1 - d3 * x.c2
            = (u4 * x.c3 + d3 * x.c2 + d2 * x.c1) - d2 * x.c1 - d3 * x.c2 := by
                rw [CommRing.add_comm (d2 * x.c1) (d3 * x.c2),
                    CommRing.add_comm (d3 * x.c2 + d2 * x.c1) (u4 * x.c3),
                    ← CommRing.add_assoc]
          _ = (u4 * x.c3 + d3 * x.c2) - d3 * x.c2 := by rw [CommRing.add_sub_cancel]
          _ = u4 * x.c3 := CommRing.add_sub_cancel _ _
      rw [hsub, ← CommRing.mul_assoc, hu4', CommRing.one_mul]
  right_inv := fun y => by
    apply V4.ext
    · dsimp; rw [← CommRing.mul_assoc, hu1, CommRing.one_mul]
    · dsimp; rw [← CommRing.mul_assoc, hu2, CommRing.one_mul]
    · dsimp; rw [← CommRing.mul_assoc, hu3, CommRing.one_mul]
    · dsimp
      rw [← CommRing.mul_assoc u4 u4i, hu4, CommRing.one_mul]
      let A := d2 * (u2i * y.c1)
      let B := d3 * (u3i * y.c2)
      show A + B + (y.c3 - A - B) = y.c3
      calc A + B + (y.c3 - A - B)
          = A + ((y.c3 - A - B) + B) := by rw [CommRing.add_assoc, CommRing.add_comm B]
        _ = A + (y.c3 - A) := by rw [CommRing.sub_add_cancel]
        _ = (y.c3 - A) + A := CommRing.add_comm _ _
        _ = y.c3 := CommRing.sub_add_cancel _ _
  map_mul := fun x y => by
    apply V4.ext
    · dsimp [SUT4.toAlg, SUT4.A0, SUT4.M0, SUT4.mulFun]; exact CommRing.mul_zero u1
    · dsimp [SUT4.toAlg, SUT4.A0, SUT4.M0, SUT4.mulFun]
      rw [CommRing.one_mul, ← CommRing.mul_assoc u2 M.a12, heq12]
      rw [CommRing.mul_assoc, CommRing.mul_left_comm u1 x.c0 y.c0, ← CommRing.mul_assoc]
    · dsimp [SUT4.toAlg, SUT4.A0, SUT4.M0, SUT4.mulFun]
      rw [CommRing.one_mul, CommRing.one_mul, CommRing.left_distrib,
          ← CommRing.mul_assoc u3 M.a13, heq13,
          ← CommRing.mul_assoc u3 M.a23, heq23]
      have h0 : u1 * u1 * (x.c0 * y.c0) = (u1 * x.c0) * (u1 * y.c0) := by
        rw [CommRing.mul_assoc, CommRing.mul_left_comm u1 x.c0 y.c0, ← CommRing.mul_assoc]
      have h1 : u2 * u2 * (x.c1 * y.c1) = (u2 * x.c1) * (u2 * y.c1) := by
        rw [CommRing.mul_assoc, CommRing.mul_left_comm u2 x.c1 y.c1, ← CommRing.mul_assoc]
      rw [h0, h1]
    · dsimp [SUT4.toAlg, SUT4.A0, SUT4.M0, SUT4.mulFun]
      simp only [CommRing.zero_mul, CommRing.zero_add, CommRing.one_mul]
      rw [CommRing.left_distrib d3, CommRing.left_distrib u4, CommRing.left_distrib u4]
      have h1 : d2 * (M.a12 * (x.c0 * y.c0)) +
          (d3 * (M.a13 * (x.c0 * y.c0)) + d3 * (M.a23 * (x.c1 * y.c1))) +
          (u4 * (M.a14 * (x.c0 * y.c0)) + u4 * (M.a24 * (x.c1 * y.c1)) +
           u4 * (M.a34 * (x.c2 * y.c2))) =
          (d2 * M.a12 + d3 * M.a13 + u4 * M.a14) * (x.c0 * y.c0) +
          (d3 * M.a23 + u4 * M.a24) * (x.c1 * y.c1) +
          (u4 * M.a34) * (x.c2 * y.c2) := by
        rw [CommRing.right_distrib, CommRing.right_distrib, CommRing.right_distrib]
        rw [← CommRing.mul_assoc d2 M.a12, ← CommRing.mul_assoc d3 M.a13,
            ← CommRing.mul_assoc d3 M.a23, ← CommRing.mul_assoc u4 M.a14,
            ← CommRing.mul_assoc u4 M.a24, ← CommRing.mul_assoc u4 M.a34]
        let A1 := d2 * M.a12 * (x.c0 * y.c0)
        let A2 := d3 * M.a13 * (x.c0 * y.c0)
        let A3 := u4 * M.a14 * (x.c0 * y.c0)
        let B2 := d3 * M.a23 * (x.c1 * y.c1)
        let B3 := u4 * M.a24 * (x.c1 * y.c1)
        let C3 := u4 * M.a34 * (x.c2 * y.c2)
        show A1 + (A2 + B2) + (A3 + B3 + C3) = A1 + A2 + A3 + (B2 + B3) + C3
        calc A1 + (A2 + B2) + (A3 + B3 + C3)
            = (A1 + A2 + B2) + ((A3 + B3) + C3) := by rw [← CommRing.add_assoc A1 A2 B2]
          _ = ((A1 + A2 + B2) + (A3 + B3)) + C3 := (CommRing.add_assoc _ _ _).symm
          _ = ((A1 + A2) + (B2 + (A3 + B3))) + C3 := by rw [CommRing.add_assoc (A1 + A2) B2]
          _ = ((A1 + A2) + (A3 + (B2 + B3))) + C3 := by rw [CommRing.add_left_comm B2 A3 B3]
          _ = ((A1 + A2 + A3) + (B2 + B3)) + C3 := by rw [← CommRing.add_assoc (A1 + A2) A3]
      rw [h1, heq14, heq24, heq34, CommRing.zero_mul, CommRing.zero_mul,
          CommRing.zero_add, CommRing.zero_add]
      rw [CommRing.mul_assoc, CommRing.mul_left_comm u3 x.c2 y.c2, ← CommRing.mul_assoc]

/-- The algebra with all six strictly upper triangular entries equal to 1
    is isomorphic to A0 over EVERY field K. -/
theorem iso_A0_allOnes {K : Type} [Field K] :
    Nonempty (AlgIso (SUT4.MAllOnes : SUT4 K).toAlg SUT4.A0) := by
  refine ⟨SUT4.mkIsoA0 SUT4.MAllOnes 1 1 1 1 1 1 1 1 0 (-1)
    (CommRing.one_mul 1) (CommRing.one_mul 1) (CommRing.one_mul 1) (CommRing.one_mul 1)
    rfl rfl rfl rfl ?_ ?_⟩
  · dsimp [SUT4.MAllOnes]; rw [CommRing.mul_one, CommRing.one_mul, CommRing.neg_add_cancel]
  · dsimp [SUT4.MAllOnes]
    rw [CommRing.zero_mul, CommRing.zero_add, CommRing.mul_one, CommRing.one_mul,
        CommRing.neg_add_cancel]

-- ============================================================================
-- Section 5: Geometric Rigidity of A_0 within N_4 (All Characteristics)
-- ============================================================================

/-- Over any quadratically closed field K (in particular, any algebraically closed
    field of any characteristic), every strictly upper triangular 4D nilpotent
    evolution algebra with a12, a13, a23, a34 all non-zero is isomorphic to A_0. -/
theorem iso_A0_of_nonzero {K : Type} [QuadClosedField K] (M : SUT4 K)
    (h12 : M.a12 ≠ 0) (h13 : M.a13 ≠ 0) (h23 : M.a23 ≠ 0) (h34 : M.a34 ≠ 0) :
    Nonempty (AlgIso M.toAlg SUT4.A0) := by
  have target_ne : M.a12 * M.a12 * M.a23 * Field.inv M.a13 ≠ 0 :=
    Field.mul_ne_zero (Field.mul_ne_zero (Field.mul_ne_zero h12 h12) h23) (Field.inv_ne_zero h13)
  obtain ⟨u1, hu1_sq⟩ := QuadClosedField.exists_sqrt (M.a12 * M.a12 * M.a23 * Field.inv M.a13)
  have hu1_ne : u1 ≠ 0 := by
    intro h0
    rw [h0, CommRing.mul_zero] at hu1_sq
    exact target_ne hu1_sq.symm
  let u2 : K := u1 * u1 * Field.inv M.a12
  let u3 : K := u1 * u1 * Field.inv M.a13
  let u4 : K := u3 * u3 * Field.inv M.a34
  let d3 : K := -(u4 * M.a24 * Field.inv M.a23)
  let d2 : K := -((d3 * M.a13 + u4 * M.a14) * Field.inv M.a12)
  have hu2_ne : u2 ≠ 0 :=
    Field.mul_ne_zero (Field.mul_ne_zero hu1_ne hu1_ne) (Field.inv_ne_zero h12)
  have hu3_ne : u3 ≠ 0 :=
    Field.mul_ne_zero (Field.mul_ne_zero hu1_ne hu1_ne) (Field.inv_ne_zero h13)
  have hu4_ne : u4 ≠ 0 :=
    Field.mul_ne_zero (Field.mul_ne_zero hu3_ne hu3_ne) (Field.inv_ne_zero h34)
  refine ⟨SUT4.mkIsoA0 M u1 u2 u3 u4
    (Field.inv u1) (Field.inv u2) (Field.inv u3) (Field.inv u4) d2 d3
    (Field.mul_inv_cancel u1 hu1_ne)
    (Field.mul_inv_cancel u2 hu2_ne)
    (Field.mul_inv_cancel u3 hu3_ne)
    (Field.mul_inv_cancel u4 hu4_ne)
    ?_ ?_ ?_ ?_ ?_ ?_⟩
  · -- u2 * M.a12 = u1 * u1
    dsimp [u2]
    rw [CommRing.mul_assoc, Field.inv_mul_cancel h12, CommRing.mul_one]
  · -- u3 * M.a13 = u1 * u1
    dsimp [u3]
    rw [CommRing.mul_assoc, Field.inv_mul_cancel h13, CommRing.mul_one]
  · -- u3 * M.a23 = u2 * u2
    dsimp [u2, u3]
    -- u2 * u2 = (u1*u1) * (u1*u1) * (inv a12 * inv a12)
    --         = (u1*u1) * (a12*a12*a23*inv a13) * (inv a12 * inv a12)
    --         = (u1*u1) * inv a13 * a23 = u3 * a23
    have hinv12 : M.a12 * M.a12 * (Field.inv M.a12 * Field.inv M.a12) = 1 := by
      calc M.a12 * M.a12 * (Field.inv M.a12 * Field.inv M.a12)
          = (M.a12 * Field.inv M.a12) * (M.a12 * Field.inv M.a12) := by
              rw [CommRing.mul_assoc, CommRing.mul_left_comm M.a12 (Field.inv M.a12),
                  ← CommRing.mul_assoc]
        _ = 1 * 1 := by rw [Field.mul_inv_cancel M.a12 h12]
        _ = 1 := CommRing.one_mul 1
    calc u1 * u1 * Field.inv M.a13 * M.a23
        = u1 * u1 * (M.a23 * Field.inv M.a13) := by
            rw [CommRing.mul_assoc, CommRing.mul_comm (Field.inv M.a13) M.a23]
      _ = u1 * u1 * (1 * (M.a23 * Field.inv M.a13)) := by rw [CommRing.one_mul]
      _ = u1 * u1 * ((M.a12 * M.a12 * (Field.inv M.a12 * Field.inv M.a12)) *
            (M.a23 * Field.inv M.a13)) := by rw [hinv12]
      _ = u1 * u1 * ((M.a12 * M.a12 * M.a23 * Field.inv M.a13) *
            (Field.inv M.a12 * Field.inv M.a12)) := by
            apply congrArg (fun z => u1 * u1 * z)
            rw [CommRing.mul_assoc (M.a12 * M.a12),
                CommRing.mul_comm (Field.inv M.a12 * Field.inv M.a12) (M.a23 * Field.inv M.a13),
                ← CommRing.mul_assoc (M.a12 * M.a12),
                ← CommRing.mul_assoc (M.a12 * M.a12) M.a23]
      _ = u1 * u1 * ((u1 * u1) * (Field.inv M.a12 * Field.inv M.a12)) := by rw [hu1_sq]
      _ = (u1 * u1 * Field.inv M.a12) * (u1 * u1 * Field.inv M.a12) := by
            rw [← CommRing.mul_assoc, CommRing.mul_assoc (u1 * u1) (u1 * u1),
                CommRing.mul_left_comm (u1 * u1) (Field.inv M.a12),
                ← CommRing.mul_assoc]
  · -- u4 * M.a34 = u3 * u3
    dsimp [u4]
    rw [CommRing.mul_assoc, Field.inv_mul_cancel h34, CommRing.mul_one]
  · -- d3 * M.a23 + u4 * M.a24 = 0
    dsimp [d3]
    rw [CommRing.neg_mul, CommRing.mul_assoc, Field.inv_mul_cancel h23, CommRing.mul_one,
        CommRing.neg_add_cancel]
  · -- d2 * M.a12 + d3 * M.a13 + u4 * M.a14 = 0
    dsimp [d2]
    rw [CommRing.neg_mul, CommRing.mul_assoc, Field.inv_mul_cancel h12, CommRing.mul_one,
        CommRing.add_assoc, CommRing.neg_add_cancel]

/-- MAIN THEOREM 1 (Geometric Rigidity / Zariski-Openness of O(A_0) in N_4):
    Over any quadratically closed field K (in particular, any algebraically closed
    field of ANY characteristic, including char K = 2), for every 4-dimensional
    nilpotent evolution algebra A in N_4(K):
      A ≅ A_0  <->  ∃ x : V4 K, ((x^2)^2 * x^2) ≠ (x * x^2)^2.
    Therefore the GL_4(K)-orbit O(A_0) is the exact intersection of N_4(K) with
    the Zariski-open complement of the closed polynomial-identity variety
    {A : ∀ x, ((x^2)^2 * x^2) = (x * x^2)^2}. -/
theorem orbit_A0_eq_open_locus {K : Type} [QuadClosedField K] (A : Alg4 K)
    (hA : IsNilpEvo4 A) :
    Nonempty (AlgIso A SUT4.A0) ↔ (∃ x : V4 K, polyObstruction A x ≠ 0) := by
  obtain ⟨M, ⟨φ⟩⟩ := hA
  constructor
  · rintro ⟨ψ⟩
    have hA0 : ∃ x : V4 K, polyObstruction (SUT4.A0 : Alg4 K) x ≠ 0 := by
      rw [SUT4.A0, exists_polyObstruction_SUT4_iff]
      exact ⟨Field.one_ne_zero, Field.one_ne_zero, Field.one_ne_zero, Field.one_ne_zero⟩
    exact (exists_polyObstruction_ne_zero_iff ψ).mpr hA0
  · intro hobs
    have hM : ∃ y : V4 K, polyObstruction M.toAlg y ≠ 0 :=
      (exists_polyObstruction_ne_zero_iff φ).mp hobs
    obtain ⟨h12, h13, h23, h34⟩ := (exists_polyObstruction_SUT4_iff M).mp hM
    obtain ⟨ψ⟩ := iso_A0_of_nonzero M h12 h13 h23 h34
    exact ⟨AlgIso.trans φ ψ⟩

/-- MAIN THEOREM 2 (Universal 1-Parameter Degeneration / Zariski-Density of O(A_0)):
    Over any quadratically closed field K, every M in N_4(K) is the t = 0
    specialization of an explicit 1-parameter family M_t in N_4(K) such that
    M_t ≅ A_0 for all t outside the finite set {-M.a12, -M.a13, -M.a23, -M.a34}.
    Consequently O(A_0) is Zariski-dense in N_4(K), A_0 degenerates to every
    algebra in N_4(K), and A_0 is the unique rigid algebra in N_4(K). -/
def degenFamily {R : Type} [CommRing R] (M : SUT4 R) (t : R) : SUT4 R :=
  ⟨M.a12 + t, M.a13 + t, M.a14, M.a23 + t, M.a24, M.a34 + t⟩

theorem degenFamily_zero {R : Type} [CommRing R] (M : SUT4 R) :
    degenFamily M 0 = M := by
  dsimp [degenFamily]
  rw [CommRing.add_zero, CommRing.add_zero, CommRing.add_zero, CommRing.add_zero]

theorem universal_degeneration {K : Type} [QuadClosedField K] (M : SUT4 K) (t : K)
    (ht12 : t ≠ -M.a12) (ht13 : t ≠ -M.a13) (ht23 : t ≠ -M.a23) (ht34 : t ≠ -M.a34) :
    Nonempty (AlgIso (degenFamily M t).toAlg SUT4.A0) := by
  apply iso_A0_of_nonzero
  · intro h; exact ht12 (CommRing.neg_unique h)
  · intro h; exact ht13 (CommRing.neg_unique h)
  · intro h; exact ht23 (CommRing.neg_unique h)
  · intro h; exact ht34 (CommRing.neg_unique h)

-- ============================================================================
-- Section 6: Formal Power Series K[[t]] and Formal Rigidity within N_4
-- ============================================================================

/-- Formal power series over a commutative ring R, represented by coefficient
    sequences Nat -> R. -/
abbrev FPS (R : Type) : Type := Nat → R

namespace FPS

variable {R : Type} [CommRing R]

/-- Finite sum ∑_{i=0}^{n-1} f i. -/
def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

/-- Bounded finite sum passing i < n to enable well-founded recursion. -/
def finSumB : (n : Nat) → ((i : Nat) → i < n → R) → R
  | 0, _ => 0
  | n + 1, f =>
      finSumB n (fun i hi => f i (Nat.lt_trans hi (Nat.lt_succ_self n))) +
        f n (Nat.lt_succ_self n)

theorem finSumB_eq_finSum (f : Nat → R) (n : Nat) :
    finSumB n (fun i _ => f i) = finSum f n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [finSumB, finSum]
    rw [ih]

theorem finSum_zero (n : Nat) : finSum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [finSum]; rw [ih, CommRing.zero_add]

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun i => f i + g i) n = finSum f n + finSum g n := by
  induction n with
  | zero => dsimp [finSum]; exact (CommRing.zero_add 0).symm
  | succ k ih =>
    dsimp [finSum]
    rw [ih]
    calc finSum f k + finSum g k + (f k + g k)
        = finSum f k + (finSum g k + (f k + g k)) := CommRing.add_assoc _ _ _
      _ = finSum f k + (f k + (finSum g k + g k)) := by rw [CommRing.add_left_comm (finSum g k) (f k) (g k)]
      _ = (finSum f k + f k) + (finSum g k + g k) := (CommRing.add_assoc _ _ _).symm

theorem finSum_neg (f : Nat → R) (n : Nat) :
    finSum (fun i => -f i) n = -(finSum f n) := by
  induction n with
  | zero => exact CommRing.neg_zero.symm
  | succ k ih => dsimp [finSum]; rw [ih, CommRing.neg_add]

theorem finSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    c * finSum f n = finSum (fun i => c * f i) n := by
  induction n with
  | zero => exact CommRing.mul_zero c
  | succ k ih => dsimp [finSum]; rw [CommRing.left_distrib, ih]

theorem finSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    finSum f n * c = finSum (fun i => f i * c) n := by
  induction n with
  | zero => exact CommRing.zero_mul c
  | succ k ih => dsimp [finSum]; rw [CommRing.right_distrib, ih]

theorem finSum_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))),
        h k (Nat.lt_succ_self k)]

theorem finSum_succ_first (f : Nat → R) (n : Nat) :
    finSum f (n + 1) = f 0 + finSum (fun i => f (i + 1)) n := by
  induction n with
  | zero => dsimp [finSum]; rw [CommRing.zero_add, CommRing.add_zero]
  | succ k ih =>
    show finSum f (k + 1) + f (k + 1) = f 0 + (finSum (fun i => f (i + 1)) k + f (k + 1))
    rw [ih, CommRing.add_assoc]

theorem finSum_rev (f : Nat → R) (n : Nat) :
    finSum (fun i => f (n - i)) (n + 1) = finSum f (n + 1) := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ_first (fun i => f (k + 1 - i)) (k + 1)]
    have h0 : k + 1 - 0 = k + 1 := Nat.sub_zero (k + 1)
    rw [h0]
    have htail : finSum (fun i => f (k + 1 - (i + 1))) (k + 1) =
        finSum (fun i => f (k - i)) (k + 1) := by
      apply finSum_congr
      intro i _
      rw [Nat.succ_sub_succ]
    rw [htail, ih f, CommRing.add_comm]
    rfl

/-- Cauchy product of formal power series: (f * g) n = ∑_{i=0}^{n} f i * g (n - i). -/
def mul (f g : FPS R) : FPS R :=
  fun n => finSum (fun i => f i * g (n - i)) (n + 1)

def zero : FPS R := fun _ => 0
def one : FPS R := fun n => if n = 0 then 1 else 0
def add (f g : FPS R) : FPS R := fun n => f n + g n
def neg (f : FPS R) : FPS R := fun n => -f n

/-- Double sum swap for proving associativity of the Cauchy product:
    ∑_{i=0}^{n} ∑_{j=0}^{i} F(j, i - j, n - i) = ∑_{j=0}^{n} ∑_{k=0}^{n - j} F(j, k, n - j - k). -/
theorem finSum_cauchy_assoc (F : Nat → Nat → Nat → R) (n : Nat) :
    finSum (fun i => finSum (fun j => F j (i - j) (n - i)) (i + 1)) (n + 1) =
    finSum (fun j => finSum (fun k => F j k (n - j - k)) (n - j + 1)) (n + 1) := by
  induction n generalizing F with
  | zero => rfl
  | succ m ih =>
    -- Split the outer sum on LHS at i = 0 vs i = i' + 1:
    -- Actually, split the inner sum on RHS at j = m + 1 vs j ≤ m, and on LHS at i = m + 1 vs i ≤ m!
    -- Even cleaner: split LHS at i = 0 (gives F 0 0 (m+1)) and i = i'+1,
    -- and split RHS at j = 0 (gives ∑_{k=0}^{m+1} F 0 k (m+1-k)) vs j = j'+1.
    rw [finSum_succ_first (fun i => finSum (fun j => F j (i - j) (m + 1 - i)) (i + 1)) (m + 1)]
    rw [finSum_succ_first (fun j => finSum (fun k => F j k (m + 1 - j - k)) (m + 1 - j + 1)) (m + 1)]
    -- In the first term of LHS: i = 0, finSum ... 1 = 0 + F 0 0 (m + 1).
    have hL0 : finSum (fun j => F j (0 - j) (m + 1 - 0)) 1 = F 0 0 (m + 1) := by
      dsimp [finSum]; rw [CommRing.zero_add]
    -- In the first term of RHS: j = 0, split k = 0 vs k = k'+1.
    have hR0 : finSum (fun k => F 0 k (m + 1 - 0 - k)) (m + 1 - 0 + 1) =
        F 0 0 (m + 1) + finSum (fun k => F 0 (k + 1) (m - k)) (m + 1) := by
      rw [Nat.sub_zero, finSum_succ_first]
      apply congrArg (fun z => F 0 0 (m + 1) + z)
      apply finSum_congr
      intro k _
      rw [Nat.succ_sub_succ]
    -- In the second term of LHS: i = i' + 1, split inner sum at j = 0 vs j = j' + 1:
    have hLtail : finSum (fun i => finSum (fun j => F j (i + 1 - j) (m + 1 - (i + 1))) (i + 2)) (m + 1) =
        finSum (fun i => F 0 (i + 1) (m - i)) (m + 1) +
        finSum (fun i => finSum (fun j => F (j + 1) (i - j) (m - i)) (i + 1)) (m + 1) := by
      rw [← finSum_add]
      apply finSum_congr
      intro i _
      rw [finSum_succ_first, Nat.succ_sub_succ, Nat.sub_zero]
      apply congrArg (fun z => F 0 (i + 1) (m - i) + z)
      apply finSum_congr
      intro j _
      rw [Nat.succ_sub_succ]
    -- In the second term of RHS: j = j' + 1:
    have hRtail : finSum (fun j => finSum (fun k => F (j + 1) k (m + 1 - (j + 1) - k)) (m + 1 - (j + 1) + 1)) (m + 1) =
        finSum (fun j => finSum (fun k => F (j + 1) k (m - j - k)) (m - j + 1)) (m + 1) := by
      apply finSum_congr
      intro j _
      rw [Nat.succ_sub_succ]
    rw [hL0, hR0, hLtail, hRtail, ← CommRing.add_assoc]
    apply congrArg (fun z => F 0 0 (m + 1) + finSum (fun i => F 0 (i + 1) (m - i)) (m + 1) + z)
    exact ih (fun j k l => F (j + 1) k l)

instance : CommRing (FPS R) where
  zero := FPS.zero
  one := FPS.one
  add := FPS.add
  neg := FPS.neg
  mul := FPS.mul
  add_assoc := fun f g h => funext fun n => CommRing.add_assoc (f n) (g n) (h n)
  add_comm := fun f g => funext fun n => CommRing.add_comm (f n) (g n)
  zero_add := fun f => funext fun n => CommRing.zero_add (f n)
  add_neg_cancel := fun f => funext fun n => CommRing.add_neg_cancel (f n)
  mul_comm := fun f g => funext fun n => by
    show finSum (fun i => f i * g (n - i)) (n + 1) = finSum (fun i => g i * f (n - i)) (n + 1)
    rw [← finSum_rev (fun i => f i * g (n - i)) n]
    apply finSum_congr
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp hi
    rw [Nat.sub_sub_self hle, CommRing.mul_comm]
  one_mul := fun f => funext fun n => by
    show finSum (fun i => (if i = 0 then (1 : R) else 0) * f (n - i)) (n + 1) = f n
    rw [finSum_succ_first]
    simp only [Nat.sub_zero, ite_true, CommRing.one_mul]
    have hzero : finSum (fun i => (if i + 1 = 0 then (1 : R) else 0) * f (n - (i + 1))) n = 0 := by
      calc finSum (fun i => (if i + 1 = 0 then (1 : R) else 0) * f (n - (i + 1))) n
          = finSum (fun _ => (0 : R)) n := by
              apply finSum_congr
              intro i _
              simp only [Nat.succ_ne_zero, ite_false, CommRing.zero_mul]
        _ = 0 := finSum_zero n
    rw [hzero, CommRing.add_zero]
  left_distrib := fun f g h => funext fun n => by
    show finSum (fun i => f i * (g (n - i) + h (n - i))) (n + 1) =
         finSum (fun i => f i * g (n - i)) (n + 1) + finSum (fun i => f i * h (n - i)) (n + 1)
    rw [← finSum_add]
    apply finSum_congr
    intro i _
    exact CommRing.left_distrib (f i) (g (n - i)) (h (n - i))
  mul_assoc := fun f g h => funext fun n => by
    show finSum (fun i => finSum (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
         finSum (fun j => f j * finSum (fun k => g k * h (n - j - k)) (n - j + 1)) (n + 1)
    have hL : finSum (fun i => finSum (fun j => f j * g (i - j)) (i + 1) * h (n - i)) (n + 1) =
        finSum (fun i => finSum (fun j => f j * g (i - j) * h (n - i)) (i + 1)) (n + 1) := by
      apply finSum_congr
      intro i _
      exact finSum_mul_right _ (h (n - i)) (i + 1)
    have hR : finSum (fun j => f j * finSum (fun k => g k * h (n - j - k)) (n - j + 1)) (n + 1) =
        finSum (fun j => finSum (fun k => f j * g k * h (n - j - k)) (n - j + 1)) (n + 1) := by
      apply finSum_congr
      intro j _
      rw [finSum_mul_left]
      apply finSum_congr
      intro k _
      exact (CommRing.mul_assoc (f j) (g k) (h (n - j - k))).symm
    rw [hL, hR]
    exact finSum_cauchy_assoc (fun j k l => f j * g k * h l) n

theorem mul_zero_eval (f g : FPS R) : (f * g) 0 = f 0 * g 0 := by
  show finSum (fun i => f i * g (0 - i)) 1 = f 0 * g 0
  dsimp [finSum]; rw [CommRing.zero_add]

theorem add_zero_eval (f g : FPS R) : (f + g) 0 = f 0 + g 0 := rfl
theorem neg_zero_eval (f : FPS R) : (-f) 0 = -(f 0) := rfl

/-- Constant-term projection V4 (FPS R) -> V4 R (reduction modulo t). -/
def eval0 (x : V4 (FPS R)) : V4 R := ⟨x.c0 0, x.c1 0, x.c2 0, x.c3 0⟩

/-- Recursive inverse of a formal power series u with u 0 ≠ 0 over a field K. -/
def invSeries {K : Type} [Field K] (u : FPS K) : Nat → K
  | 0 => Field.inv (u 0)
  | n + 1 =>
      -(Field.inv (u 0)) *
        finSumB (n + 1) (fun i _ =>
          have : n - i < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n i)
          u (i + 1) * invSeries u (n - i))

theorem invSeries_zero {K : Type} [Field K] (u : FPS K) :
    invSeries u 0 = Field.inv (u 0) := by
  unfold invSeries; rfl

theorem invSeries_succ {K : Type} [Field K] (u : FPS K) (n : Nat) :
    invSeries u (n + 1) =
      -(Field.inv (u 0)) * finSum (fun i => u (i + 1) * invSeries u (n - i)) (n + 1) := by
  conv => lhs; unfold invSeries
  rw [finSumB_eq_finSum]

theorem mul_invSeries {K : Type} [Field K] (u : FPS K) (hu : u 0 ≠ 0) :
    u * invSeries u = 1 := by
  funext n
  cases n with
  | zero =>
    show finSum (fun i => u i * invSeries u (0 - i)) 1 = 1
    dsimp [finSum]
    rw [CommRing.zero_add, invSeries_zero, Field.mul_inv_cancel (u 0) hu]
  | succ m =>
    show finSum (fun i => u i * invSeries u (m + 1 - i)) (m + 2) = 0
    rw [finSum_succ_first]
    rw [Nat.sub_zero]
    have htail : finSum (fun i => u (i + 1) * invSeries u (m + 1 - (i + 1))) (m + 1) =
        finSum (fun i => u (i + 1) * invSeries u (m - i)) (m + 1) := by
      apply finSum_congr
      intro i _
      rw [Nat.succ_sub_succ]
    rw [htail, invSeries_succ]
    rw [← CommRing.mul_assoc, CommRing.mul_neg, Field.mul_inv_cancel (u 0) hu,
        CommRing.neg_mul, CommRing.one_mul, CommRing.neg_add_cancel]

/-- Recursive Hensel square root of a formal power series u with u 0 = 1
    over a field K of characteristic ≠ 2. -/
def sqrtSeries {K : Type} [Field K] (u : FPS K) : Nat → K
  | 0 => 1
  | n + 1 =>
      Field.inv ((1 : K) + 1) *
        (u (n + 1) - finSumB n (fun i hi =>
          have : i + 1 < n + 1 := Nat.succ_lt_succ hi
          have : n - i < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n i)
          sqrtSeries u (i + 1) * sqrtSeries u (n - i)))

theorem sqrtSeries_zero {K : Type} [Field K] (u : FPS K) :
    sqrtSeries u 0 = 1 := by
  unfold sqrtSeries; rfl

theorem sqrtSeries_succ {K : Type} [Field K] (u : FPS K) (n : Nat) :
    sqrtSeries u (n + 1) =
      Field.inv ((1 : K) + 1) *
        (u (n + 1) - finSum (fun i => sqrtSeries u (i + 1) * sqrtSeries u (n - i)) n) := by
  conv => lhs; unfold sqrtSeries
  rw [finSumB_eq_finSum]

theorem sqrtSeries_sq {K : Type} [Field K] (h2 : (1 : K) + 1 ≠ 0)
    (u : FPS K) (hu0 : u 0 = 1) :
    sqrtSeries u * sqrtSeries u = u := by
  funext n
  cases n with
  | zero =>
    show finSum (fun i => sqrtSeries u i * sqrtSeries u (0 - i)) 1 = u 0
    dsimp [finSum]
    rw [CommRing.zero_add, sqrtSeries_zero, CommRing.one_mul, hu0]
  | succ m =>
    show finSum (fun i => sqrtSeries u i * sqrtSeries u (m + 1 - i)) (m + 2) = u (m + 1)
    show finSum (fun i => sqrtSeries u i * sqrtSeries u (m + 1 - i)) (m + 1) +
         sqrtSeries u (m + 1) * sqrtSeries u (m + 1 - (m + 1)) = u (m + 1)
    rw [Nat.sub_self]
    rw [finSum_succ_first (fun i => sqrtSeries u i * sqrtSeries u (m + 1 - i)) m]
    rw [Nat.sub_zero]
    have hmid : finSum (fun i => sqrtSeries u (i + 1) * sqrtSeries u (m + 1 - (i + 1))) m =
        finSum (fun i => sqrtSeries u (i + 1) * sqrtSeries u (m - i)) m := by
      apply finSum_congr
      intro i _
      rw [Nat.succ_sub_succ]
    rw [hmid, sqrtSeries_zero, CommRing.one_mul, CommRing.mul_one]
    let S := finSum (fun i => sqrtSeries u (i + 1) * sqrtSeries u (m - i)) m
    let a := sqrtSeries u (m + 1)
    show a + S + a = u (m + 1)
    have ha : ((1 : K) + 1) * a = u (m + 1) - S := by
      dsimp [a]
      rw [sqrtSeries_succ, ← CommRing.mul_assoc, Field.mul_inv_cancel ((1 : K) + 1) h2,
          CommRing.one_mul]
    have h2a : a + a = ((1 : K) + 1) * a := by
      rw [CommRing.right_distrib, CommRing.one_mul]
    calc a + S + a
        = (a + a) + S := by rw [CommRing.add_assoc, CommRing.add_comm S a, ← CommRing.add_assoc]
      _ = ((1 : K) + 1) * a + S := by rw [h2a]
      _ = (u (m + 1) - S) + S := by rw [ha]
      _ = u (m + 1) := CommRing.sub_add_cancel _ _

end FPS

/-- A formal deformation of M0 within N_4(K[[t]]): a strictly upper triangular
    structure matrix over K[[t]] whose constant term (reduction modulo t) equals M0. -/
def IsFormalDeformationOfA0 {K : Type} [Field K] (Mt : SUT4 (FPS K)) : Prop :=
  Mt.a12 0 = 1 ∧ Mt.a13 0 = 1 ∧ Mt.a14 0 = 0 ∧
  Mt.a23 0 = 1 ∧ Mt.a24 0 = 0 ∧ Mt.a34 0 = 1

/-- MAIN THEOREM 3 (Formal Rigidity of A_0 within N_4):
    Over any field K with char K ≠ 2 (i.e. 1 + 1 ≠ 0), EVERY formal deformation
    Mt in SUT4(K[[t]]) of A_0 is formally equivalent to the trivial deformation
    A_0[[t]]: there exists an explicit K[[t]]-algebra isomorphism
      Φ : AlgIso Mt.toAlg SUT4.A0
    whose reduction modulo t is the identity map on V4 K. -/
theorem formal_rigidity_A0_in_N4 {K : Type} [Field K] (h2 : (1 : K) + 1 ≠ 0)
    (Mt : SUT4 (FPS K)) (hdef : IsFormalDeformationOfA0 Mt) :
    ∃ Φ : AlgIso Mt.toAlg (SUT4.A0 : Alg4 (FPS K)),
      ∀ x : V4 (FPS K), FPS.eval0 (Φ.toFun x) = FPS.eval0 x := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hdef
  have h12_ne : Mt.a12 0 ≠ 0 := by rw [h12]; exact Field.one_ne_zero
  have h13_ne : Mt.a13 0 ≠ 0 := by rw [h13]; exact Field.one_ne_zero
  have h23_ne : Mt.a23 0 ≠ 0 := by rw [h23]; exact Field.one_ne_zero
  have h34_ne : Mt.a34 0 ≠ 0 := by rw [h34]; exact Field.one_ne_zero
  let inv12 : FPS K := FPS.invSeries Mt.a12
  let inv13 : FPS K := FPS.invSeries Mt.a13
  let inv23 : FPS K := FPS.invSeries Mt.a23
  let inv34 : FPS K := FPS.invSeries Mt.a34
  have hm12 : Mt.a12 * inv12 = 1 := FPS.mul_invSeries Mt.a12 h12_ne
  have hm13 : Mt.a13 * inv13 = 1 := FPS.mul_invSeries Mt.a13 h13_ne
  have hm23 : Mt.a23 * inv23 = 1 := FPS.mul_invSeries Mt.a23 h23_ne
  have hm34 : Mt.a34 * inv34 = 1 := FPS.mul_invSeries Mt.a34 h34_ne
  have hinv_one : Field.inv (1 : K) = 1 := by
    have h := Field.mul_inv_cancel (1 : K) Field.one_ne_zero
    rw [CommRing.one_mul] at h
    exact h
  have hi12_0 : inv12 0 = 1 := by dsimp [inv12]; rw [FPS.invSeries_zero, h12, hinv_one]
  have hi13_0 : inv13 0 = 1 := by dsimp [inv13]; rw [FPS.invSeries_zero, h13, hinv_one]
  have hi23_0 : inv23 0 = 1 := by dsimp [inv23]; rw [FPS.invSeries_zero, h23, hinv_one]
  have hi34_0 : inv34 0 = 1 := by dsimp [inv34]; rw [FPS.invSeries_zero, h34, hinv_one]
  -- Define target series W = a12^2 * a23 * a13^{-1}, which has W(0) = 1:
  let W : FPS K := Mt.a12 * Mt.a12 * Mt.a23 * inv13
  have hW0 : W 0 = 1 := by
    dsimp [W]
    rw [FPS.mul_zero_eval, FPS.mul_zero_eval, FPS.mul_zero_eval,
        h12, h23, hi13_0, CommRing.one_mul, CommRing.one_mul, CommRing.one_mul]
  let u1 : FPS K := FPS.sqrtSeries W
  have hu1_sq : u1 * u1 = W := FPS.sqrtSeries_sq h2 W hW0
  have hu1_0 : u1 0 = 1 := FPS.sqrtSeries_zero W
  let u2 : FPS K := u1 * u1 * inv12
  let u3 : FPS K := u1 * u1 * inv13
  let u4 : FPS K := u3 * u3 * inv34
  let d3 : FPS K := -(u4 * Mt.a24 * inv23)
  let d2 : FPS K := -((d3 * Mt.a13 + u4 * Mt.a14) * inv12)
  have hu2_0 : u2 0 = 1 := by
    dsimp [u2]
    rw [FPS.mul_zero_eval, FPS.mul_zero_eval, hu1_0, hi12_0, CommRing.one_mul, CommRing.one_mul]
  have hu3_0 : u3 0 = 1 := by
    dsimp [u3]
    rw [FPS.mul_zero_eval, FPS.mul_zero_eval, hu1_0, hi13_0, CommRing.one_mul, CommRing.one_mul]
  have hu4_0 : u4 0 = 1 := by
    dsimp [u4]
    rw [FPS.mul_zero_eval, FPS.mul_zero_eval, hu3_0, hi34_0, CommRing.one_mul, CommRing.one_mul]
  have hd3_0 : d3 0 = 0 := by
    dsimp [d3]
    rw [FPS.neg_zero_eval, FPS.mul_zero_eval, FPS.mul_zero_eval, h24,
        CommRing.mul_zero, CommRing.zero_mul, CommRing.neg_zero]
  have hd2_0 : d2 0 = 0 := by
    dsimp [d2]
    rw [FPS.neg_zero_eval, FPS.mul_zero_eval, FPS.add_zero_eval,
        FPS.mul_zero_eval, FPS.mul_zero_eval, hd3_0, h14,
        CommRing.zero_mul, CommRing.mul_zero, CommRing.zero_add,
        CommRing.zero_mul, CommRing.neg_zero]
  have hu1_ne : u1 0 ≠ 0 := by rw [hu1_0]; exact Field.one_ne_zero
  have hu2_ne : u2 0 ≠ 0 := by rw [hu2_0]; exact Field.one_ne_zero
  have hu3_ne : u3 0 ≠ 0 := by rw [hu3_0]; exact Field.one_ne_zero
  have hu4_ne : u4 0 ≠ 0 := by rw [hu4_0]; exact Field.one_ne_zero
  have hm12' : inv12 * Mt.a12 = 1 := by rw [CommRing.mul_comm, hm12]
  have hm13' : inv13 * Mt.a13 = 1 := by rw [CommRing.mul_comm, hm13]
  have hm23' : inv23 * Mt.a23 = 1 := by rw [CommRing.mul_comm, hm23]
  have hm34' : inv34 * Mt.a34 = 1 := by rw [CommRing.mul_comm, hm34]
  let Φ : AlgIso Mt.toAlg (SUT4.A0 : Alg4 (FPS K)) :=
    SUT4.mkIsoA0 Mt u1 u2 u3 u4
      (FPS.invSeries u1) (FPS.invSeries u2) (FPS.invSeries u3) (FPS.invSeries u4) d2 d3
      (FPS.mul_invSeries u1 hu1_ne)
      (FPS.mul_invSeries u2 hu2_ne)
      (FPS.mul_invSeries u3 hu3_ne)
      (FPS.mul_invSeries u4 hu4_ne)
      (by dsimp [u2]; rw [CommRing.mul_assoc, hm12', CommRing.mul_one])
      (by dsimp [u3]; rw [CommRing.mul_assoc, hm13', CommRing.mul_one])
      (by
        dsimp [u2, u3]
        have hinv12sq : Mt.a12 * Mt.a12 * (inv12 * inv12) = 1 := by
          calc Mt.a12 * Mt.a12 * (inv12 * inv12)
              = (Mt.a12 * inv12) * (Mt.a12 * inv12) := by
                  rw [CommRing.mul_assoc, CommRing.mul_left_comm Mt.a12 inv12,
                      ← CommRing.mul_assoc]
            _ = 1 * 1 := by rw [hm12]
            _ = 1 := CommRing.one_mul 1
        calc u1 * u1 * inv13 * Mt.a23
            = u1 * u1 * (Mt.a23 * inv13) := by
                rw [CommRing.mul_assoc, CommRing.mul_comm inv13 Mt.a23]
          _ = u1 * u1 * (1 * (Mt.a23 * inv13)) := by rw [CommRing.one_mul]
          _ = u1 * u1 * ((Mt.a12 * Mt.a12 * (inv12 * inv12)) * (Mt.a23 * inv13)) := by
                rw [hinv12sq]
          _ = u1 * u1 * ((Mt.a12 * Mt.a12 * Mt.a23 * inv13) * (inv12 * inv12)) := by
                apply congrArg (fun z => u1 * u1 * z)
                rw [CommRing.mul_assoc (Mt.a12 * Mt.a12),
                    CommRing.mul_comm (inv12 * inv12) (Mt.a23 * inv13),
                    ← CommRing.mul_assoc (Mt.a12 * Mt.a12),
                    ← CommRing.mul_assoc (Mt.a12 * Mt.a12) Mt.a23]
          _ = u1 * u1 * ((u1 * u1) * (inv12 * inv12)) := by rw [hu1_sq]
          _ = (u1 * u1 * inv12) * (u1 * u1 * inv12) := by
                rw [← CommRing.mul_assoc, CommRing.mul_assoc (u1 * u1) (u1 * u1),
                    CommRing.mul_left_comm (u1 * u1) inv12, ← CommRing.mul_assoc])
      (by dsimp [u4]; rw [CommRing.mul_assoc, hm34', CommRing.mul_one])
      (by dsimp [d3]; rw [CommRing.neg_mul, CommRing.mul_assoc, hm23', CommRing.mul_one,
                          CommRing.neg_add_cancel])
      (by dsimp [d2]; rw [CommRing.neg_mul, CommRing.mul_assoc, hm12', CommRing.mul_one,
                          CommRing.add_assoc, CommRing.neg_add_cancel])
  refine ⟨Φ, fun x => ?_⟩
  apply V4.ext
  · dsimp [FPS.eval0, Φ, SUT4.mkIsoA0]
    rw [FPS.mul_zero_eval, hu1_0, CommRing.one_mul]
  · dsimp [FPS.eval0, Φ, SUT4.mkIsoA0]
    rw [FPS.mul_zero_eval, hu2_0, CommRing.one_mul]
  · dsimp [FPS.eval0, Φ, SUT4.mkIsoA0]
    rw [FPS.mul_zero_eval, hu3_0, CommRing.one_mul]
  · dsimp [FPS.eval0, Φ, SUT4.mkIsoA0]
    rw [FPS.add_zero_eval, FPS.add_zero_eval,
        FPS.mul_zero_eval, FPS.mul_zero_eval, FPS.mul_zero_eval,
        hd2_0, hd3_0, hu4_0,
        CommRing.zero_mul, CommRing.zero_mul, CommRing.zero_add,
        CommRing.zero_add, CommRing.one_mul]

end RigidityNilpotentEvo4

-- ============================================================================
-- Axiom Verification
-- ============================================================================

#print axioms RigidityNilpotentEvo4.polyObstruction_SUT4
#print axioms RigidityNilpotentEvo4.iso_A0_allOnes
#print axioms RigidityNilpotentEvo4.orbit_A0_eq_open_locus
#print axioms RigidityNilpotentEvo4.universal_degeneration
#print axioms RigidityNilpotentEvo4.formal_rigidity_A0_in_N4

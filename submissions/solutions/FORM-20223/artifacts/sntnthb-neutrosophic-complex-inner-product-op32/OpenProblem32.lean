/-
  Open Problem 32 from Basheer, Ahmad, and Ali (2022),
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems, Vol. 3, No. 2, pp. 37-42,
  DOI: 10.54216/jnfs.030204.

  Problem statement:
    "Define complex inner product n-cyclic refined neutrosophic vector spaces."

  Complete standalone Lean 4 (v4.36.0, Init-only) resolution for all n >= 1:
    1. Canonical *-algebra structure on the n-cyclic refined neutrosophic complex ring K_n(I)
       with group-ring involution (a_0 + sum a_k I_k)* = conj(a_0) + sum conj(a_{n-k}) I_k + conj(a_n) I_n.
    2. Discrete Fourier Transform *-algebra isomorphism Phi : K_n(I) -> K^{n+1} and
       orthogonal self-adjoint idempotent decomposition e_0, e_1, ..., e_n.
    3. Spectral positive cone K_n(I)_+ and partial order, plus the Obstruction Theorem
       proving naive coefficient-wise conjugation fails spectral positivity for EVERY n >= 3.
    4. Axiomatic definition of Complex Inner Product n-Cyclic Refined Neutrosophic Vector Spaces
       (pre-Hilbert C*-modules over K_n(I)), Peirce module decomposition, and the Complete
       Classification Bijection with (n+1)-tuples of classical complex inner product spaces.
    5. Fundamental theorems for all n >= 1: K_n(I)-valued Cauchy-Schwarz inequality,
       Parallelogram Law, Complex Polarization Identity, Pythagorean Theorem, and Bessel's Inequality.
    6. Canonical sesquilinear extension V -> V_n(I) with explicit closed-form coefficient formula.
-/

namespace CyclicNeutrosophicInnerProduct

universe u v

/-! ### Section 1: Ordered Fields and Complex Extensions -/

class OrderedField (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_neg_cancel : ∀ a : F, add a (neg a) = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero
  le_refl : ∀ a : F, le a a
  le_trans : ∀ a b c : F, le a b → le b c → le a c
  le_antisymm : ∀ a b : F, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  add_le_add_left : ∀ a b c : F, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : F, le zero a → le zero b → le zero (mul a b)

namespace OrderedField

variable {F : Type u} [OrderedField F]

def sub (a b : F) : F := add a (neg b)

@[simp] theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

@[simp] theorem neg_add_cancel (a : F) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

@[simp] theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

@[simp] theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

@[simp] theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

@[simp] theorem neg_zero : neg (zero : F) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

@[simp] theorem neg_neg (a : F) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : F) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (neg a) (add b (neg b))) := by
        rw [← add_assoc b (neg a) (neg b), add_comm b (neg a), add_assoc]
    _ = add a (add (neg a) zero) := by rw [add_neg_cancel]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_neg_cancel a

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : sub a a = zero := add_neg_cancel a

theorem sub_zero (a : F) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : F) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem eq_of_sub_eq_zero {a b : F} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  unfold sub at h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero {a b : F} (h : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha : a = zero
  · exact Or.inl ha
  · right
    calc
      b = mul one b := (one_mul b).symm
      _ = mul (mul (inv a) a) b := by rw [inv_mul_cancel ha]
      _ = mul (inv a) (mul a b) := mul_assoc _ _ _
      _ = mul (inv a) zero := by rw [h]
      _ = zero := mul_zero _

theorem add_le_add_right {a b : F} (c : F) (h : le a b) : le (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b c h

theorem add_le_add {a b c d : F} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans _ (add b c) _ (add_le_add_right c h1) (add_le_add_left c d b h2)

theorem add_nonneg {a b : F} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem neg_nonneg_of_nonpos {a : F} (h : le a zero) : le zero (neg a) := by
  have h1 := add_le_add_left a zero (neg a) h
  rw [neg_add_cancel, add_zero] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : F} (h : le zero (neg a)) : le a zero := by
  have h1 := add_le_add_left zero (neg a) a h
  rw [add_zero, add_neg_cancel] at h1
  exact h1

theorem le_iff_sub_nonneg {a b : F} : le a b ↔ le zero (sub b a) := by
  constructor
  · intro h
    have h1 := add_le_add_right (neg a) h
    rw [add_neg_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right a h
    unfold sub at h1
    rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1

theorem sq_nonneg (a : F) : le zero (mul a a) := by
  rcases le_total zero a with h | h
  · exact mul_nonneg a a h h
  · have hn : le zero (neg a) := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg (neg a) (neg a) hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_le_one : le (zero : F) one := by
  have h := sq_nonneg (one : F)
  rw [one_mul] at h
  exact h

theorem eq_zero_of_add_eq_zero_of_nonneg {a b : F}
    (ha : le zero a) (hb : le zero b) (h : add a b = zero) : a = zero ∧ b = zero := by
  have h1 : le a zero := by
    have := add_le_add_left zero b a hb
    rw [add_zero, h] at this
    exact this
  have ha0 : a = zero := le_antisymm a zero h1 ha
  rw [ha0, zero_add] at h
  exact ⟨ha0, h⟩

theorem sum_sq_eq_zero {a b : F} (h : add (mul a a) (mul b b) = zero) : a = zero ∧ b = zero := by
  have ⟨ha2, hb2⟩ := eq_zero_of_add_eq_zero_of_nonneg (sq_nonneg a) (sq_nonneg b) h
  have ha : a = zero := by rcases mul_eq_zero ha2 with h1 | h1 <;> exact h1
  have hb : b = zero := by rcases mul_eq_zero hb2 with h1 | h1 <;> exact h1
  exact ⟨ha, hb⟩

theorem sq_eq_one_of_nonneg {r : F} (hr : le zero r) (h : mul r r = one) : r = one := by
  have hdiff : mul (sub r one) (add r one) = zero := by
    unfold sub
    rw [right_distrib, left_distrib, left_distrib, neg_mul, one_mul, mul_one, neg_mul, one_mul]
    rw [h]
    calc
      add (add one r) (add (neg r) (neg one))
        = add one (add r (add (neg r) (neg one))) := add_assoc _ _ _
      _ = add one (add (add r (neg r)) (neg one)) := by rw [← add_assoc r (neg r) (neg one)]
      _ = add one (add zero (neg one)) := by rw [add_neg_cancel]
      _ = add one (neg one) := by rw [zero_add]
      _ = zero := add_neg_cancel one
  rcases mul_eq_zero hdiff with h1 | h2
  · exact eq_of_sub_eq_zero h1
  · have hpos := eq_zero_of_add_eq_zero_of_nonneg hr zero_le_one h2
    exact absurd hpos.2 one_ne_zero

def natCast : Nat → F
  | 0 => zero
  | n + 1 => add (natCast n) one

theorem natCast_nonneg (n : Nat) : le zero (natCast (F := F) n) := by
  induction n with
  | zero => exact le_refl zero
  | succ k ih => exact add_nonneg ih zero_le_one

theorem natCast_pos_ne_zero {n : Nat} (hn : 0 < n) : natCast (F := F) n ≠ zero := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    intro h
    have hpair := eq_zero_of_add_eq_zero_of_nonneg (natCast_nonneg k) zero_le_one h
    exact one_ne_zero hpair.2

theorem two_ne_zero : natCast (F := F) 2 ≠ zero := natCast_pos_ne_zero (by omega)
theorem four_ne_zero : natCast (F := F) 4 ≠ zero := natCast_pos_ne_zero (by omega)

end OrderedField

/-! ### Complex Numbers `ComplexOver F` -/

structure ComplexOver (F : Type u) where
  re : F
  im : F

namespace ComplexOver

variable {F : Type u} [OrderedField F]

open OrderedField

def zero : ComplexOver F := ⟨OrderedField.zero, OrderedField.zero⟩
def one : ComplexOver F := ⟨OrderedField.one, OrderedField.zero⟩
def I : ComplexOver F := ⟨OrderedField.zero, OrderedField.one⟩
def ofReal (a : F) : ComplexOver F := ⟨a, OrderedField.zero⟩

def add (z w : ComplexOver F) : ComplexOver F :=
  ⟨OrderedField.add z.re w.re, OrderedField.add z.im w.im⟩

def neg (z : ComplexOver F) : ComplexOver F :=
  ⟨OrderedField.neg z.re, OrderedField.neg z.im⟩

def sub (z w : ComplexOver F) : ComplexOver F := add z (neg w)

def mul (z w : ComplexOver F) : ComplexOver F :=
  ⟨OrderedField.sub (OrderedField.mul z.re w.re) (OrderedField.mul z.im w.im),
   OrderedField.add (OrderedField.mul z.re w.im) (OrderedField.mul z.im w.re)⟩

def conj (z : ComplexOver F) : ComplexOver F :=
  ⟨z.re, OrderedField.neg z.im⟩

def normSq (z : ComplexOver F) : F :=
  OrderedField.add (OrderedField.mul z.re z.re) (OrderedField.mul z.im z.im)

def smulReal (r : F) (z : ComplexOver F) : ComplexOver F :=
  ⟨OrderedField.mul r z.re, OrderedField.mul r z.im⟩

def inv (z : ComplexOver F) : ComplexOver F :=
  smulReal (OrderedField.inv (normSq z)) (conj z)

def pow (z : ComplexOver F) : Nat → ComplexOver F
  | 0 => one
  | k + 1 => mul (pow z k) z

def isRealPos (z : ComplexOver F) : Prop :=
  z.im = OrderedField.zero ∧ OrderedField.le OrderedField.zero z.re

instance : Zero (ComplexOver F) := ⟨zero⟩
instance : One (ComplexOver F) := ⟨one⟩
instance : Add (ComplexOver F) := ⟨add⟩
instance : Neg (ComplexOver F) := ⟨neg⟩
instance : Sub (ComplexOver F) := ⟨sub⟩
instance : Mul (ComplexOver F) := ⟨mul⟩

omit [OrderedField F] in
@[ext] theorem ext {z w : ComplexOver F} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

theorem add_comm (z w : ComplexOver F) : z + w = w + z := by
  apply ext <;> exact OrderedField.add_comm _ _

theorem add_assoc (a b c : ComplexOver F) : (a + b) + c = a + (b + c) := by
  apply ext <;> exact OrderedField.add_assoc _ _ _

theorem zero_add (z : ComplexOver F) : (0 : ComplexOver F) + z = z := by
  apply ext <;> exact OrderedField.zero_add _

theorem add_zero (z : ComplexOver F) : z + 0 = z := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (z : ComplexOver F) : z + (-z) = 0 := by
  apply ext <;> exact OrderedField.add_neg_cancel _

theorem neg_add_cancel (z : ComplexOver F) : (-z) + z = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (z w : ComplexOver F) : z - w = z + (-w) := rfl

theorem mul_comm (z w : ComplexOver F) : z * w = w * z := by
  apply ext
  · show OrderedField.sub (OrderedField.mul z.re w.re) (OrderedField.mul z.im w.im) =
         OrderedField.sub (OrderedField.mul w.re z.re) (OrderedField.mul w.im z.im)
    rw [OrderedField.mul_comm z.re w.re, OrderedField.mul_comm z.im w.im]
  · show OrderedField.add (OrderedField.mul z.re w.im) (OrderedField.mul z.im w.re) =
         OrderedField.add (OrderedField.mul w.re z.im) (OrderedField.mul w.im z.re)
    rw [OrderedField.mul_comm z.re w.im, OrderedField.mul_comm z.im w.re, OrderedField.add_comm]

theorem one_mul (z : ComplexOver F) : (1 : ComplexOver F) * z = z := by
  apply ext
  · show OrderedField.sub (OrderedField.mul OrderedField.one z.re)
           (OrderedField.mul OrderedField.zero z.im) = z.re
    rw [OrderedField.one_mul, OrderedField.zero_mul, OrderedField.sub_zero]
  · show OrderedField.add (OrderedField.mul OrderedField.one z.im)
           (OrderedField.mul OrderedField.zero z.re) = z.im
    rw [OrderedField.one_mul, OrderedField.zero_mul, OrderedField.add_zero]

theorem mul_one (z : ComplexOver F) : z * 1 = z := by
  rw [mul_comm, one_mul]

theorem zero_mul (z : ComplexOver F) : (0 : ComplexOver F) * z = 0 := by
  apply ext
  · show OrderedField.sub (OrderedField.mul OrderedField.zero z.re)
           (OrderedField.mul OrderedField.zero z.im) = OrderedField.zero
    rw [OrderedField.zero_mul, OrderedField.zero_mul, OrderedField.sub_self]
  · show OrderedField.add (OrderedField.mul OrderedField.zero z.im)
           (OrderedField.mul OrderedField.zero z.re) = OrderedField.zero
    rw [OrderedField.zero_mul, OrderedField.zero_mul, OrderedField.zero_add]

theorem mul_zero (z : ComplexOver F) : z * 0 = 0 := by
  rw [mul_comm, zero_mul]

-- Helper for re-arranging 4-term sums in OrderedField
private theorem add4_rearr {F : Type u} [OrderedField F] (a b c d : F) :
    OrderedField.add (OrderedField.add a b) (OrderedField.add c d) =
    OrderedField.add (OrderedField.add a c) (OrderedField.add b d) := by
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc b c d,
      OrderedField.add_comm b c, OrderedField.add_assoc c b d, ← OrderedField.add_assoc]

theorem left_distrib (a b c : ComplexOver F) : a * (b + c) = a * b + a * c := by
  apply ext
  · show OrderedField.sub (OrderedField.mul a.re (OrderedField.add b.re c.re))
           (OrderedField.mul a.im (OrderedField.add b.im c.im)) =
         OrderedField.add
           (OrderedField.sub (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im))
           (OrderedField.sub (OrderedField.mul a.re c.re) (OrderedField.mul a.im c.im))
    unfold OrderedField.sub
    rw [OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.neg_add]
    exact add4_rearr _ _ _ _
  · show OrderedField.add (OrderedField.mul a.re (OrderedField.add b.im c.im))
           (OrderedField.mul a.im (OrderedField.add b.re c.re)) =
         OrderedField.add
           (OrderedField.add (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re))
           (OrderedField.add (OrderedField.mul a.re c.im) (OrderedField.mul a.im c.re))
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    exact add4_rearr _ _ _ _

theorem right_distrib (a b c : ComplexOver F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : ComplexOver F) : (a * b) * c = a * (b * c) := by
  apply ext
  · show OrderedField.sub
           (OrderedField.mul (OrderedField.sub (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im)) c.re)
           (OrderedField.mul (OrderedField.add (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re)) c.im) =
         OrderedField.sub
           (OrderedField.mul a.re (OrderedField.sub (OrderedField.mul b.re c.re) (OrderedField.mul b.im c.im)))
           (OrderedField.mul a.im (OrderedField.add (OrderedField.mul b.re c.im) (OrderedField.mul b.im c.re)))
    unfold OrderedField.sub
    rw [OrderedField.right_distrib, OrderedField.right_distrib,
        OrderedField.left_distrib, OrderedField.left_distrib,
        OrderedField.neg_mul, OrderedField.mul_neg,
        OrderedField.neg_add, OrderedField.neg_add,
        OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc]
    -- Both sides are sums of 4 terms: (ar*br*cr + -(ai*bi*cr)) + (-(ar*bi*ci) + -(ai*br*ci))
    -- vs (ar*br*cr + -(ar*bi*ci)) + (-(ai*br*ci) + -(ai*bi*cr))
    rw [add4_rearr (OrderedField.mul a.re (OrderedField.mul b.re c.re))
          (OrderedField.neg (OrderedField.mul a.im (OrderedField.mul b.im c.re)))
          (OrderedField.neg (OrderedField.mul a.re (OrderedField.mul b.im c.im)))
          (OrderedField.neg (OrderedField.mul a.im (OrderedField.mul b.re c.im)))]
    rw [OrderedField.add_comm (OrderedField.neg (OrderedField.mul a.im (OrderedField.mul b.im c.re)))
          (OrderedField.neg (OrderedField.mul a.im (OrderedField.mul b.re c.im)))]
  · show OrderedField.add
           (OrderedField.mul (OrderedField.sub (OrderedField.mul a.re b.re) (OrderedField.mul a.im b.im)) c.im)
           (OrderedField.mul (OrderedField.add (OrderedField.mul a.re b.im) (OrderedField.mul a.im b.re)) c.re) =
         OrderedField.add
           (OrderedField.mul a.re (OrderedField.add (OrderedField.mul b.re c.im) (OrderedField.mul b.im c.re)))
           (OrderedField.mul a.im (OrderedField.sub (OrderedField.mul b.re c.re) (OrderedField.mul b.im c.im)))
    unfold OrderedField.sub
    rw [OrderedField.right_distrib, OrderedField.right_distrib,
        OrderedField.left_distrib, OrderedField.left_distrib,
        OrderedField.neg_mul, OrderedField.mul_neg,
        OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc, OrderedField.mul_assoc]
    rw [add4_rearr (OrderedField.mul a.re (OrderedField.mul b.re c.im))
          (OrderedField.neg (OrderedField.mul a.im (OrderedField.mul b.im c.im)))
          (OrderedField.mul a.re (OrderedField.mul b.im c.re))
          (OrderedField.mul a.im (OrderedField.mul b.re c.re))]
    rw [OrderedField.add_comm (OrderedField.neg (OrderedField.mul a.im (OrderedField.mul b.im c.im)))
          (OrderedField.mul a.im (OrderedField.mul b.re c.re))]

theorem neg_mul (z w : ComplexOver F) : (-z) * w = -(z * w) := by
  apply ext
  · show OrderedField.sub (OrderedField.mul (OrderedField.neg z.re) w.re)
           (OrderedField.mul (OrderedField.neg z.im) w.im) =
         OrderedField.neg (OrderedField.sub (OrderedField.mul z.re w.re) (OrderedField.mul z.im w.im))
    unfold OrderedField.sub
    rw [OrderedField.neg_mul, OrderedField.neg_mul, OrderedField.neg_add]
  · show OrderedField.add (OrderedField.mul (OrderedField.neg z.re) w.im)
           (OrderedField.mul (OrderedField.neg z.im) w.re) =
         OrderedField.neg (OrderedField.add (OrderedField.mul z.re w.im) (OrderedField.mul z.im w.re))
    rw [OrderedField.neg_mul, OrderedField.neg_mul, OrderedField.neg_add]

theorem mul_neg (z w : ComplexOver F) : z * (-w) = -(z * w) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (z w : ComplexOver F) : -(z + w) = (-z) + (-w) := by
  apply ext <;> exact OrderedField.neg_add _ _

theorem neg_neg (z : ComplexOver F) : -(-z) = z := by
  apply ext <;> exact OrderedField.neg_neg _

theorem neg_zero : -(0 : ComplexOver F) = 0 := by
  apply ext <;> exact OrderedField.neg_zero

theorem sub_self (z : ComplexOver F) : z - z = 0 := add_neg_cancel z

theorem eq_of_sub_eq_zero {z w : ComplexOver F} (h : z - w = 0) : z = w := by
  have h1 : (z - w) + w = 0 + w := congrArg (fun x => x + w) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem conj_conj (z : ComplexOver F) : conj (conj z) = z := by
  apply ext
  · rfl
  · exact OrderedField.neg_neg z.im

theorem conj_zero : conj (0 : ComplexOver F) = 0 := by
  apply ext
  · rfl
  · exact OrderedField.neg_zero

theorem conj_one : conj (1 : ComplexOver F) = 1 := by
  apply ext
  · rfl
  · exact OrderedField.neg_zero

theorem conj_ofReal (a : F) : conj (ofReal a) = ofReal a := by
  apply ext
  · rfl
  · exact OrderedField.neg_zero

theorem conj_add (z w : ComplexOver F) : conj (z + w) = conj z + conj w := by
  apply ext
  · rfl
  · exact OrderedField.neg_add z.im w.im

theorem conj_neg (z : ComplexOver F) : conj (-z) = -conj z := by
  apply ext
  · rfl
  · rfl

theorem conj_sub (z w : ComplexOver F) : conj (z - w) = conj z - conj w := by
  rw [sub_eq_add_neg, conj_add, conj_neg, sub_eq_add_neg]

theorem conj_mul (z w : ComplexOver F) : conj (z * w) = conj z * conj w := by
  apply ext
  · show OrderedField.sub (OrderedField.mul z.re w.re) (OrderedField.mul z.im w.im) =
         OrderedField.sub (OrderedField.mul z.re w.re) (OrderedField.mul (OrderedField.neg z.im) (OrderedField.neg w.im))
    rw [OrderedField.neg_mul_neg]
  · show OrderedField.neg (OrderedField.add (OrderedField.mul z.re w.im) (OrderedField.mul z.im w.re)) =
         OrderedField.add (OrderedField.mul z.re (OrderedField.neg w.im)) (OrderedField.mul (OrderedField.neg z.im) w.re)
    rw [OrderedField.neg_add, OrderedField.mul_neg, OrderedField.neg_mul]

theorem mul_conj_eq_ofReal_normSq (z : ComplexOver F) : z * conj z = ofReal (normSq z) := by
  apply ext
  · show OrderedField.sub (OrderedField.mul z.re z.re) (OrderedField.mul z.im (OrderedField.neg z.im)) =
         OrderedField.add (OrderedField.mul z.re z.re) (OrderedField.mul z.im z.im)
    unfold OrderedField.sub
    rw [OrderedField.mul_neg, OrderedField.neg_neg]
  · show OrderedField.add (OrderedField.mul z.re (OrderedField.neg z.im)) (OrderedField.mul z.im z.re) =
         OrderedField.zero
    rw [OrderedField.mul_neg, OrderedField.mul_comm z.im z.re, OrderedField.neg_add_cancel]

theorem normSq_nonneg (z : ComplexOver F) : OrderedField.le OrderedField.zero (normSq z) :=
  OrderedField.add_nonneg (OrderedField.sq_nonneg z.re) (OrderedField.sq_nonneg z.im)

theorem normSq_eq_zero_iff (z : ComplexOver F) : normSq z = OrderedField.zero ↔ z = 0 := by
  constructor
  · intro h
    have ⟨hre, him⟩ := OrderedField.sum_sq_eq_zero h
    exact ext hre him
  · intro h
    rw [h]
    show OrderedField.add (OrderedField.mul OrderedField.zero OrderedField.zero)
           (OrderedField.mul OrderedField.zero OrderedField.zero) = OrderedField.zero
    rw [OrderedField.zero_mul, OrderedField.zero_add]

theorem normSq_conj (z : ComplexOver F) : normSq (conj z) = normSq z := by
  unfold normSq conj
  dsimp
  rw [OrderedField.neg_mul_neg]

theorem normSq_mul (z w : ComplexOver F) : normSq (z * w) = OrderedField.mul (normSq z) (normSq w) := by
  have h : ofReal (normSq (z * w)) = ofReal (OrderedField.mul (normSq z) (normSq w)) := by
    calc
      ofReal (normSq (z * w))
        = (z * w) * conj (z * w) := (mul_conj_eq_ofReal_normSq _).symm
      _ = (z * w) * (conj z * conj w) := by rw [conj_mul]
      _ = (z * conj z) * (w * conj w) := by
          rw [mul_assoc, ← mul_assoc w (conj z) (conj w), mul_comm w (conj z),
              mul_assoc (conj z) w (conj w), ← mul_assoc]
      _ = ofReal (normSq z) * ofReal (normSq w) := by
          rw [mul_conj_eq_ofReal_normSq, mul_conj_eq_ofReal_normSq]
      _ = ofReal (OrderedField.mul (normSq z) (normSq w)) := by
          apply ext
          · show OrderedField.sub (OrderedField.mul (normSq z) (normSq w))
                   (OrderedField.mul OrderedField.zero OrderedField.zero) =
                 OrderedField.mul (normSq z) (normSq w)
            rw [OrderedField.zero_mul, OrderedField.sub_zero]
          · show OrderedField.add (OrderedField.mul (normSq z) OrderedField.zero)
                   (OrderedField.mul OrderedField.zero (normSq w)) = OrderedField.zero
            rw [OrderedField.mul_zero, OrderedField.zero_mul, OrderedField.zero_add]
  exact congrArg ComplexOver.re h

theorem ofReal_mul (a b : F) : ofReal (OrderedField.mul a b) = ofReal a * ofReal b := by
  apply ext
  · show OrderedField.mul a b = OrderedField.sub (OrderedField.mul a b)
           (OrderedField.mul OrderedField.zero OrderedField.zero)
    rw [OrderedField.zero_mul, OrderedField.sub_zero]
  · show OrderedField.zero = OrderedField.add (OrderedField.mul a OrderedField.zero)
           (OrderedField.mul OrderedField.zero b)
    rw [OrderedField.mul_zero, OrderedField.zero_mul, OrderedField.zero_add]

theorem ofReal_add (a b : F) : ofReal (OrderedField.add a b) = ofReal a + ofReal b := by
  apply ext
  · rfl
  · exact (OrderedField.zero_add OrderedField.zero).symm

theorem smulReal_eq_ofReal_mul (r : F) (z : ComplexOver F) : smulReal r z = ofReal r * z := by
  apply ext
  · show OrderedField.mul r z.re = OrderedField.sub (OrderedField.mul r z.re) (OrderedField.mul OrderedField.zero z.im)
    rw [OrderedField.zero_mul, OrderedField.sub_zero]
  · show OrderedField.mul r z.im = OrderedField.add (OrderedField.mul r z.im) (OrderedField.mul OrderedField.zero z.re)
    rw [OrderedField.zero_mul, OrderedField.add_zero]

theorem mul_inv_cancel {z : ComplexOver F} (hz : z ≠ 0) : z * inv z = 1 := by
  have hns : normSq z ≠ OrderedField.zero := by
    intro h; exact hz ((normSq_eq_zero_iff z).mp h)
  unfold inv
  rw [smulReal_eq_ofReal_mul, ← mul_assoc, mul_comm z (ofReal _), mul_assoc,
      mul_conj_eq_ofReal_normSq, ← ofReal_mul, OrderedField.inv_mul_cancel hns]
  rfl

theorem mul_eq_zero {z w : ComplexOver F} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    calc
      w = 1 * w := (one_mul w).symm
      _ = (inv z * z) * w := by rw [mul_comm (inv z) z, mul_inv_cancel hz]
      _ = inv z * (z * w) := mul_assoc _ _ _
      _ = inv z * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem pow_zero (z : ComplexOver F) : pow z 0 = 1 := rfl
theorem pow_succ (z : ComplexOver F) (k : Nat) : pow z (k + 1) = pow z k * z := rfl
theorem pow_one (z : ComplexOver F) : pow z 1 = z := one_mul z

theorem pow_add (z : ComplexOver F) (a b : Nat) : pow z (a + b) = pow z a * pow z b := by
  induction b with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (z : ComplexOver F) (a b : Nat) : pow z (a * b) = pow (pow z a) b := by
  induction b with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem conj_pow (z : ComplexOver F) (k : Nat) : conj (pow z k) = pow (conj z) k := by
  induction k with
  | zero => exact conj_one
  | succ m ih => rw [pow_succ, pow_succ, conj_mul, ih]

theorem pow_one_eq_one (k : Nat) : pow (1 : ComplexOver F) k = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, one_mul]

theorem isRealPos_mul_conj (z : ComplexOver F) : isRealPos (z * conj z) := by
  rw [mul_conj_eq_ofReal_normSq]
  exact ⟨rfl, normSq_nonneg z⟩

theorem isRealPos_zero : isRealPos (0 : ComplexOver F) :=
  ⟨rfl, OrderedField.le_refl OrderedField.zero⟩

theorem isRealPos_one : isRealPos (1 : ComplexOver F) :=
  ⟨rfl, OrderedField.zero_le_one⟩

theorem isRealPos_add {z w : ComplexOver F} (hz : isRealPos z) (hw : isRealPos w) :
    isRealPos (z + w) := by
  refine ⟨?_, OrderedField.add_nonneg hz.2 hw.2⟩
  show OrderedField.add z.im w.im = OrderedField.zero
  rw [hz.1, hw.1, OrderedField.zero_add]

theorem isRealPos_mul {z w : ComplexOver F} (hz : isRealPos z) (hw : isRealPos w) :
    isRealPos (z * w) := by
  constructor
  · show OrderedField.add (OrderedField.mul z.re w.im) (OrderedField.mul z.im w.re) = OrderedField.zero
    rw [hz.1, hw.1, OrderedField.mul_zero, OrderedField.zero_mul, OrderedField.zero_add]
  · show OrderedField.le OrderedField.zero
           (OrderedField.sub (OrderedField.mul z.re w.re) (OrderedField.mul z.im w.im))
    rw [hz.1, hw.1, OrderedField.zero_mul, OrderedField.sub_zero]
    exact OrderedField.mul_nonneg z.re w.re hz.2 hw.2

theorem eq_zero_of_isRealPos_neg {z : ComplexOver F} (h1 : isRealPos z) (h2 : isRealPos (-z)) :
    z = 0 := by
  have hre : z.re = OrderedField.zero :=
    OrderedField.le_antisymm z.re OrderedField.zero (OrderedField.nonpos_of_neg_nonneg h2.2) h1.2
  exact ext hre h1.1

end ComplexOver

/-! ### Section 2: Finite Sums and Primitive Roots of Unity -/

class AddCommGrp (A : Type u) extends Zero A, Add A, Neg A where
  add_comm : ∀ a b : A, a + b = b + a
  add_assoc : ∀ a b c : A, (a + b) + c = a + (b + c)
  zero_add : ∀ a : A, 0 + a = a
  add_neg_cancel : ∀ a : A, a + (-a) = 0

instance (F : Type u) [OrderedField F] : AddCommGrp (ComplexOver F) where
  add_comm := ComplexOver.add_comm
  add_assoc := ComplexOver.add_assoc
  zero_add := ComplexOver.zero_add
  add_neg_cancel := ComplexOver.add_neg_cancel

def finSum {A : Type u} [AddCommGrp A] : (n : Nat) → (Fin n → A) → A
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

namespace FinSum

variable {A : Type u} [AddCommGrp A]

theorem add_zero_grp (a : A) : a + 0 = a := by
  rw [AddCommGrp.add_comm, AddCommGrp.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → A} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih, AddCommGrp.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → A) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => exact (AddCommGrp.zero_add 0).symm
  | succ k ih =>
    unfold finSum
    rw [ih]
    rw [AddCommGrp.add_assoc, ← AddCommGrp.add_assoc (finSum k _) (f _) (g _),
        AddCommGrp.add_comm (finSum k _) (f _), AddCommGrp.add_assoc (f _),
        ← AddCommGrp.add_assoc]

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → A) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero => exact (finSum_zero m).symm
  | succ k ih =>
    change finSum k (fun i => finSum m (fun j => f i.castSucc j)) + finSum m (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) =
           finSum m (fun j => finSum k (fun i => f i.castSucc j) + f ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih, ← finSum_add]

theorem finSum_single {n : Nat} (j : Fin n) (a : A) :
    finSum n (fun i => if i = j then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    change finSum k (fun i => if i.castSucc = j then a else 0) +
           (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j then a else 0) = a
    by_cases hj : j.val < k
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq; have hval : k = j.val := congrArg Fin.val heq; omega
      simp only [hne, ite_false]
      rw [add_zero_grp]
      have hcongr : ∀ i : Fin k,
          (if i.castSucc = j then a else (0 : A)) =
          (if i = ⟨j.val, hj⟩ then a else 0) := by
        intro i
        by_cases h : i.val = j.val
        · have h1 : i.castSucc = j := Fin.ext h
          have h2 : i = ⟨j.val, hj⟩ := Fin.ext h
          split
          · rfl
          · exact absurd h1 (by assumption)
        · have h1 : i.castSucc ≠ j := fun heq => h (congrArg Fin.val heq)
          have h2 : i ≠ ⟨j.val, hj⟩ := fun heq => h (congrArg Fin.val heq)
          simp only [h1, h2, ite_false]
      rw [finSum_congr hcongr]
      exact ih ⟨j.val, hj⟩
    · have hjeq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j := by
        apply Fin.ext; dsimp; omega
      simp only [hjeq, ite_true]
      have hzero : finSum k (fun i : Fin k => if i.castSucc = j then a else (0 : A)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : A))]
        · exact finSum_zero k
        · intro i
          have hne : i.castSucc ≠ j := by
            intro heq; have hval : i.val = j.val := congrArg Fin.val heq; omega
          simp only [hne, ite_false]
      rw [hzero, AddCommGrp.zero_add]

-- Bijection invariance for finSum
theorem finSum_bijective {n : Nat} (σ : Fin n → Fin n) (σ_inv : Fin n → Fin n)
    (hleft : ∀ i, σ_inv (σ i) = i) (hright : ∀ i, σ (σ_inv i) = i) (f : Fin n → A) :
    finSum n (fun i => f (σ i)) = finSum n f := by
  calc
    finSum n (fun i => f (σ i))
      = finSum n (fun i => finSum n (fun j => if j = σ i then f j else 0)) := by
          apply finSum_congr; intro i
          rw [← finSum_single (σ i) (f (σ i))]
          apply finSum_congr; intro j
          by_cases h : j = σ i
          · split
            · rw [h]
            · exact absurd h (by assumption)
          · simp only [h, ite_false]
    _ = finSum n (fun j => finSum n (fun i => if j = σ i then f j else 0)) :=
          finSum_swap _
    _ = finSum n (fun j => finSum n (fun i => if i = σ_inv j then f j else 0)) := by
          apply finSum_congr; intro j; apply finSum_congr; intro i
          by_cases h : j = σ i
          · have h' : i = σ_inv j := by rw [h, hleft]
            split
            · rfl
            · exact absurd h (by assumption)
          · have h' : i ≠ σ_inv j := by
              intro heq; apply h; rw [heq, hright]
            simp only [h, h', ite_false]
    _ = finSum n f := by
          apply finSum_congr; intro j; exact finSum_single (σ_inv j) (f j)

-- ComplexOver-specific finSum lemmas
theorem finSum_mul_left {F : Type u} [OrderedField F] {n : Nat} (c : ComplexOver F)
    (f : Fin n → ComplexOver F) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => exact ComplexOver.mul_zero c
  | succ k ih =>
    unfold finSum
    change c * (finSum k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) =
           finSum k (fun i => c * f i.castSucc) + c * f ⟨k, Nat.lt_succ_self k⟩
    rw [ComplexOver.left_distrib, ih]

theorem finSum_mul_right {F : Type u} [OrderedField F] {n : Nat} (c : ComplexOver F)
    (f : Fin n → ComplexOver F) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [ComplexOver.mul_comm, finSum_mul_left]
  apply finSum_congr; intro i; exact ComplexOver.mul_comm c (f i)

theorem conj_finSum {F : Type u} [OrderedField F] {n : Nat} (f : Fin n → ComplexOver F) :
    ComplexOver.conj (finSum n f) = finSum n (fun i => ComplexOver.conj (f i)) := by
  induction n with
  | zero => exact ComplexOver.conj_zero
  | succ k ih =>
    unfold finSum
    change ComplexOver.conj (finSum k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) =
           finSum k (fun i => ComplexOver.conj (f i.castSucc)) + ComplexOver.conj (f ⟨k, Nat.lt_succ_self k⟩)
    rw [ComplexOver.conj_add, ih]

theorem finSum_const_one {F : Type u} [OrderedField F] (n : Nat) :
    finSum n (fun _ => (1 : ComplexOver F)) = ComplexOver.ofReal (OrderedField.natCast n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    change finSum k (fun _ => (1 : ComplexOver F)) + 1 =
           ComplexOver.ofReal (OrderedField.add (OrderedField.natCast k) OrderedField.one)
    rw [ih, ComplexOver.ofReal_add]
    rfl

end FinSum

/-! ### Primitive n-th Root of Unity and Fourier Orthogonality -/

structure PrimRootOfUnity (F : Type u) [OrderedField F] (n : Nat) where
  hn : 0 < n
  ω : ComplexOver F
  pow_n : ComplexOver.pow ω n = 1
  normSq_eq_one : ComplexOver.normSq ω = OrderedField.one
  prim : ∀ k : Nat, 0 < k → k < n → ComplexOver.pow ω k ≠ 1

namespace PrimRootOfUnity

variable {F : Type u} [OrderedField F] {n : Nat}

theorem pow_mod (r : PrimRootOfUnity F n) (k : Nat) :
    ComplexOver.pow r.ω (k % n) = ComplexOver.pow r.ω k := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  conv => rhs; rw [hdiv]
  rw [ComplexOver.pow_add, ComplexOver.pow_mul, r.pow_n, ComplexOver.pow_one_eq_one, ComplexOver.one_mul]

theorem mul_conj_eq_one (r : PrimRootOfUnity F n) : r.ω * ComplexOver.conj r.ω = 1 := by
  rw [ComplexOver.mul_conj_eq_ofReal_normSq, r.normSq_eq_one]; rfl

theorem conj_pow_eq_pow_neg (r : PrimRootOfUnity F n) (k : Nat) :
    ComplexOver.conj (ComplexOver.pow r.ω k) = ComplexOver.pow r.ω ((n - k % n) % n) := by
  have hmul : ComplexOver.pow r.ω k * ComplexOver.pow r.ω ((n - k % n) % n) = 1 := by
    rw [← pow_mod r k, ← ComplexOver.pow_add, ← pow_mod r]
    have hlt : k % n < n := Nat.mod_lt k r.hn
    have hsum : (k % n + (n - k % n) % n) % n = 0 := by
      by_cases h0 : k % n = 0
      · rw [h0]; simp
      · have hsub : n - k % n < n := by omega
        rw [Nat.mod_eq_of_lt hsub]
        have : k % n + (n - k % n) = n := by omega
        rw [this, Nat.mod_self]
    rw [hsum]; rfl
  have hconj : ∀ m : Nat, ComplexOver.pow r.ω m * ComplexOver.conj (ComplexOver.pow r.ω m) = 1 := by
    intro m
    rw [ComplexOver.conj_pow]
    induction m with
    | zero => exact ComplexOver.one_mul 1
    | succ q ih =>
      rw [ComplexOver.pow_succ, ComplexOver.pow_succ]
      calc
        (ComplexOver.pow r.ω q * r.ω) * (ComplexOver.pow (ComplexOver.conj r.ω) q * ComplexOver.conj r.ω)
          = (ComplexOver.pow r.ω q * ComplexOver.pow (ComplexOver.conj r.ω) q) * (r.ω * ComplexOver.conj r.ω) := by
            rw [ComplexOver.mul_assoc, ← ComplexOver.mul_assoc r.ω,
                ComplexOver.mul_comm r.ω (ComplexOver.pow (ComplexOver.conj r.ω) q),
                ComplexOver.mul_assoc, ← ComplexOver.mul_assoc]
        _ = 1 * 1 := by rw [ih, mul_conj_eq_one r]
        _ = 1 := ComplexOver.one_mul 1
  have hdiff : ComplexOver.pow r.ω k * (ComplexOver.conj (ComplexOver.pow r.ω k) -
      ComplexOver.pow r.ω ((n - k % n) % n)) = 0 := by
    rw [ComplexOver.sub_eq_add_neg, ComplexOver.left_distrib, ComplexOver.mul_neg, hconj k, hmul]
    exact ComplexOver.add_neg_cancel 1
  rcases ComplexOver.mul_eq_zero hdiff with hzero | hsub
  · exfalso
    have : (1 : ComplexOver F) = 0 := by
      rw [← hconj k, hzero, ComplexOver.zero_mul]
    exact OrderedField.one_ne_zero (congrArg ComplexOver.re this)
  · exact ComplexOver.eq_of_sub_eq_zero hsub

theorem geom_sum_of_dvd (r : PrimRootOfUnity F n) {d : Nat} (hd : d % n = 0) :
    finSum n (fun k : Fin n => ComplexOver.pow r.ω (d * k.val)) =
    ComplexOver.ofReal (OrderedField.natCast n) := by
  have h1 : ∀ k : Fin n, ComplexOver.pow r.ω (d * k.val) = 1 := by
    intro k
    rw [← pow_mod r (d * k.val)]
    have : (d * k.val) % n = 0 := by rw [Nat.mul_mod, hd, Nat.zero_mul, Nat.zero_mod]
    rw [this]; rfl
  rw [FinSum.finSum_congr h1, FinSum.finSum_const_one]

theorem geom_sum_of_not_dvd (r : PrimRootOfUnity F n) {d : Nat} (hd : d % n ≠ 0) :
    finSum n (fun k : Fin n => ComplexOver.pow r.ω (d * k.val)) = 0 := by
  let z := ComplexOver.pow r.ω d
  have hz_ne_one : z ≠ 1 := by
    show ComplexOver.pow r.ω d ≠ 1
    rw [← pow_mod r d]
    exact r.prim (d % n) (Nat.pos_of_ne_zero hd) (Nat.mod_lt d r.hn)
  have hzn : ComplexOver.pow z n = 1 := by
    change ComplexOver.pow (ComplexOver.pow r.ω d) n = 1
    rw [← ComplexOver.pow_mul, Nat.mul_comm, ComplexOver.pow_mul, r.pow_n, ComplexOver.pow_one_eq_one]
  let S := finSum n (fun k : Fin n => ComplexOver.pow z k.val)
  have hS_eq : finSum n (fun k : Fin n => ComplexOver.pow r.ω (d * k.val)) = S := by
    apply FinSum.finSum_congr; intro k; exact ComplexOver.pow_mul r.ω d k.val
  rw [hS_eq]
  -- Show (z - 1) * S = 0 by telescoping via cyclic shift k ↦ (k + 1) % n
  have hzS : z * S = S := by
    rw [FinSum.finSum_mul_left]
    have hshift : finSum n (fun k : Fin n => z * ComplexOver.pow z k.val) =
                  finSum n (fun k : Fin n => ComplexOver.pow z ((k.val + 1) % n)) := by
      apply FinSum.finSum_congr; intro k
      rw [ComplexOver.mul_comm, ← ComplexOver.pow_succ]
      by_cases hlt : k.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : k.val + 1 = n := by omega
        rw [heq, Nat.mod_self, hzn]; rfl
    rw [hshift]
    let σ : Fin n → Fin n := fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ r.hn⟩
    let σ_inv : Fin n → Fin n := fun k => ⟨(k.val + n - 1) % n, Nat.mod_lt _ r.hn⟩
    have hleft : ∀ i : Fin n, σ_inv (σ i) = i := by
      intro i; apply Fin.ext; dsimp [σ, σ_inv]
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
        have : i.val + 1 + n - 1 = i.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      · have heq : i.val + 1 = n := by omega
        rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    have hright : ∀ i : Fin n, σ (σ_inv i) = i := by
      intro i; apply Fin.ext; dsimp [σ, σ_inv]
      by_cases h0 : i.val = 0
      · have hmod : (0 + n - 1) % n = n - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by have := r.hn; omega)
        rw [h0, hmod]
        have : n - 1 + 1 = n := by have := r.hn; omega
        rw [this, Nat.mod_self]
      · have : (i.val + n - 1) % n = i.val - 1 := by
          have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]
        have h2 : i.val - 1 + 1 = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt i.isLt]
    exact FinSum.finSum_bijective σ σ_inv hleft hright (fun k => ComplexOver.pow z k.val)
  have hprod : (z - 1) * S = 0 := by
    rw [ComplexOver.sub_eq_add_neg, ComplexOver.right_distrib, ComplexOver.neg_mul,
        ComplexOver.one_mul, hzS, ComplexOver.add_neg_cancel]
  rcases ComplexOver.mul_eq_zero hprod with h1 | h2
  · exact absurd (ComplexOver.eq_of_sub_eq_zero h1) hz_ne_one
  · exact h2

end PrimRootOfUnity

/-! ### Section 3: The n-Cyclic Refined Neutrosophic Complex Ring K_n(I) -/

/--
  Elements of K_n(I) = { a_0 + a_1 I_1 + ... + a_n I_n | a_j in K }.
  We index the cyclic indeterminacies by `Fin n` with index `0` representing `I_n`
  (the cyclic identity) and index `k` (1 <= k <= n-1) representing `I_k`.
  Then `I_j * I_k = I_{(j + k) % n}` with zero off-by-one arithmetic.
-/
structure CyclicComplex (F : Type u) (n : Nat) where
  a0 : ComplexOver F
  coeff : Fin n → ComplexOver F

namespace CyclicComplex

variable {F : Type u} [OrderedField F] {n : Nat}

omit [OrderedField F] in
@[ext] theorem ext {x y : CyclicComplex F n}
    (h0 : x.a0 = y.a0) (hc : ∀ k : Fin n, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; cases h0; congr; funext k; exact hc k

def zero : CyclicComplex F n := ⟨0, fun _ => 0⟩
def one : CyclicComplex F n := ⟨1, fun _ => 0⟩
def ofComplex (c : ComplexOver F) : CyclicComplex F n := ⟨c, fun _ => 0⟩

def add (x y : CyclicComplex F n) : CyclicComplex F n :=
  ⟨x.a0 + y.a0, fun k => x.coeff k + y.coeff k⟩

def neg (x : CyclicComplex F n) : CyclicComplex F n :=
  ⟨-x.a0, fun k => -x.coeff k⟩

def sub (x y : CyclicComplex F n) : CyclicComplex F n := add x (neg y)

def mul (x y : CyclicComplex F n) : CyclicComplex F n :=
  ⟨x.a0 * y.a0, fun k =>
    x.a0 * y.coeff k + x.coeff k * y.a0 +
    finSum n (fun j : Fin n =>
      x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)⟩

/-- Canonical group-ring *-involution: conj(a_0) + sum conj(a_{(n-k) % n}) I_k. -/
def star (x : CyclicComplex F n) : CyclicComplex F n :=
  ⟨ComplexOver.conj x.a0, fun k =>
    ComplexOver.conj (x.coeff ⟨(n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)⟩

/-- Naive coefficient-wise conjugation (shown to fail positivity for all n >= 3). -/
def naiveConj (x : CyclicComplex F n) : CyclicComplex F n :=
  ⟨ComplexOver.conj x.a0, fun k => ComplexOver.conj (x.coeff k)⟩

instance : Zero (CyclicComplex F n) := ⟨zero⟩
instance : One (CyclicComplex F n) := ⟨one⟩
instance : Add (CyclicComplex F n) := ⟨add⟩
instance : Neg (CyclicComplex F n) := ⟨neg⟩
instance : Sub (CyclicComplex F n) := ⟨sub⟩
instance : Mul (CyclicComplex F n) := ⟨mul⟩

theorem add_comm (x y : CyclicComplex F n) : x + y = y + x := by
  apply ext
  · exact ComplexOver.add_comm _ _
  · intro k; exact ComplexOver.add_comm _ _

theorem add_assoc (x y z : CyclicComplex F n) : (x + y) + z = x + (y + z) := by
  apply ext
  · exact ComplexOver.add_assoc _ _ _
  · intro k; exact ComplexOver.add_assoc _ _ _

theorem zero_add (x : CyclicComplex F n) : (0 : CyclicComplex F n) + x = x := by
  apply ext
  · exact ComplexOver.zero_add _
  · intro k; exact ComplexOver.zero_add _

theorem add_zero (x : CyclicComplex F n) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : CyclicComplex F n) : x + (-x) = 0 := by
  apply ext
  · exact ComplexOver.add_neg_cancel _
  · intro k; exact ComplexOver.add_neg_cancel _

theorem neg_add_cancel (x : CyclicComplex F n) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

instance : AddCommGrp (CyclicComplex F n) where
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

theorem star_star (x : CyclicComplex F n) : star (star x) = x := by
  apply ext
  · exact ComplexOver.conj_conj x.a0
  · intro k
    show ComplexOver.conj (ComplexOver.conj (x.coeff _)) = x.coeff k
    rw [ComplexOver.conj_conj]
    congr 1; apply Fin.ext; dsimp
    have hk := k.isLt
    by_cases h0 : k.val = 0
    · rw [h0]; simp
    · have h1 : n - k.val < n := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : n - (n - k.val) = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt hk]

theorem star_zero : star (0 : CyclicComplex F n) = 0 := by
  apply ext
  · exact ComplexOver.conj_zero
  · intro _; exact ComplexOver.conj_zero

theorem star_one : star (1 : CyclicComplex F n) = 1 := by
  apply ext
  · exact ComplexOver.conj_one
  · intro _; exact ComplexOver.conj_zero

theorem star_add (x y : CyclicComplex F n) : star (x + y) = star x + star y := by
  apply ext
  · exact ComplexOver.conj_add _ _
  · intro k; exact ComplexOver.conj_add _ _

theorem star_neg (x : CyclicComplex F n) : star (-x) = -star x := by
  apply ext
  · exact ComplexOver.conj_neg _
  · intro k; exact ComplexOver.conj_neg _

theorem star_sub (x y : CyclicComplex F n) : star (x - y) = star x - star y := by
  exact star_add x (-y)

/-! ### Section 4: Discrete Fourier Transform *-Algebra Isomorphism -/

def chi0 (x : CyclicComplex F n) : ComplexOver F := x.a0

def chi (r : PrimRootOfUnity F n) (m : Fin n) (x : CyclicComplex F n) : ComplexOver F :=
  x.a0 + finSum n (fun k : Fin n => x.coeff k * ComplexOver.pow r.ω (m.val * k.val))

theorem chi0_zero : chi0 (0 : CyclicComplex F n) = 0 := rfl
theorem chi0_one : chi0 (1 : CyclicComplex F n) = 1 := rfl
theorem chi0_add (x y : CyclicComplex F n) : chi0 (x + y) = chi0 x + chi0 y := rfl
theorem chi0_neg (x : CyclicComplex F n) : chi0 (-x) = -chi0 x := rfl
theorem chi0_sub (x y : CyclicComplex F n) : chi0 (x - y) = chi0 x - chi0 y := rfl
theorem chi0_mul (x y : CyclicComplex F n) : chi0 (x * y) = chi0 x * chi0 y := rfl
theorem chi0_star (x : CyclicComplex F n) : chi0 (star x) = ComplexOver.conj (chi0 x) := rfl

theorem chi_zero (r : PrimRootOfUnity F n) (m : Fin n) : chi r m 0 = 0 := by
  unfold chi
  show (0 : ComplexOver F) + finSum n (fun k : Fin n => (0 : ComplexOver F) * ComplexOver.pow r.ω (m.val * k.val)) = 0
  rw [FinSum.finSum_congr (g := fun _ => (0 : ComplexOver F)) (fun _ => ComplexOver.zero_mul _),
      FinSum.finSum_zero, ComplexOver.zero_add]

theorem chi_one (r : PrimRootOfUnity F n) (m : Fin n) : chi r m 1 = 1 := by
  unfold chi
  show (1 : ComplexOver F) + finSum n (fun k : Fin n => (0 : ComplexOver F) * ComplexOver.pow r.ω (m.val * k.val)) = 1
  rw [FinSum.finSum_congr (g := fun _ => (0 : ComplexOver F)) (fun _ => ComplexOver.zero_mul _),
      FinSum.finSum_zero, ComplexOver.add_zero]

theorem chi_add (r : PrimRootOfUnity F n) (m : Fin n) (x y : CyclicComplex F n) :
    chi r m (x + y) = chi r m x + chi r m y := by
  unfold chi
  show (x.a0 + y.a0) + finSum n (fun k : Fin n => (x.coeff k + y.coeff k) * ComplexOver.pow r.ω (m.val * k.val)) =
       (x.a0 + finSum n (fun k : Fin n => x.coeff k * ComplexOver.pow r.ω (m.val * k.val))) +
       (y.a0 + finSum n (fun k : Fin n => y.coeff k * ComplexOver.pow r.ω (m.val * k.val)))
  rw [FinSum.finSum_congr (fun k => ComplexOver.right_distrib (x.coeff k) (y.coeff k) _),
      FinSum.finSum_add]
  rw [ComplexOver.add_assoc, ← ComplexOver.add_assoc y.a0,
      ComplexOver.add_comm y.a0 (finSum n _), ComplexOver.add_assoc, ← ComplexOver.add_assoc]

theorem chi_neg (r : PrimRootOfUnity F n) (m : Fin n) (x : CyclicComplex F n) :
    chi r m (-x) = -chi r m x := by
  have h : chi r m x + chi r m (-x) = 0 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have h1 := congrArg (fun t => (-chi r m x) + t) h
  rw [← ComplexOver.add_assoc, ComplexOver.neg_add_cancel, ComplexOver.zero_add,
      ComplexOver.add_zero] at h1
  exact h1

theorem chi_sub (r : PrimRootOfUnity F n) (m : Fin n) (x y : CyclicComplex F n) :
    chi r m (x - y) = chi r m x - chi r m y := by
  show chi r m (x + (-y)) = chi r m x + (-chi r m y)
  rw [chi_add, chi_neg]

-- Modular arithmetic helpers
private theorem mod_add_neg_zero {n a : Nat} (hn : 0 < n) : (a + (n - a % n) % n) % n = 0 := by
  rw [Nat.add_mod, Nat.mod_mod]
  have hlt := Nat.mod_lt a hn
  by_cases h0 : a % n = 0
  · rw [h0]; simp
  · have hmod : (n - a % n) % n = n - a % n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hsum : a % n + (n - a % n) = n := by omega
    rw [hsum, Nat.mod_self]

private theorem mod_cancel_left {n a x y : Nat} (hn : 0 < n) (h : (a + x) % n = (a + y) % n) :
    x % n = y % n := by
  have h1 : ((n - a % n) % n + (a + x)) % n = ((n - a % n) % n + (a + y)) % n := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have hcan : ∀ t : Nat, ((n - a % n) % n + (a + t)) % n = t % n := by
    intro t
    rw [← Nat.add_assoc, Nat.add_comm ((n - a % n) % n) a, Nat.add_mod,
        mod_add_neg_zero hn, Nat.zero_add, Nat.mod_mod]
  rw [hcan x, hcan y] at h1
  exact h1

private theorem mod_eq_neg_mod_of_add_mod_zero {n a b : Nat} (hn : 0 < n) (h : (a + b) % n = 0) :
    a % n = (n - b % n) % n := by
  have ha : a % n < n := Nat.mod_lt a hn
  have hb : b % n < n := Nat.mod_lt b hn
  have h2 : (a % n + b % n) % n = 0 := by rw [← Nat.add_mod]; exact h
  by_cases hb0 : b % n = 0
  · rw [hb0, Nat.sub_zero, Nat.mod_self]
    rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h2
    exact h2
  · have hlt : n - b % n < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : a % n + b % n = n := by
      rcases Nat.dvd_of_mod_eq_zero h2 with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero => rw [Nat.mul_one] at hq; exact hq
        | succ q'' =>
          have : n * (q'' + 1 + 1) = n * q'' + n + n := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
    omega

theorem chi_star (r : PrimRootOfUnity F n) (m : Fin n) (x : CyclicComplex F n) :
    chi r m (star x) = ComplexOver.conj (chi r m x) := by
  unfold chi star
  dsimp
  rw [ComplexOver.conj_add, FinSum.conj_finSum]
  congr 1
  let σ : Fin n → Fin n := fun k => ⟨(n - k.val) % n, Nat.mod_lt _ r.hn⟩
  have hinv : ∀ i : Fin n, σ (σ i) = i := by
    intro i; apply Fin.ext; dsimp [σ]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0]; simp
    · have h1 : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - (n - i.val) = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
  rw [← FinSum.finSum_bijective σ σ hinv hinv (fun k => ComplexOver.conj (x.coeff k * ComplexOver.pow r.ω (m.val * k.val)))]
  apply FinSum.finSum_congr; intro k
  rw [ComplexOver.conj_mul, r.conj_pow_eq_pow_neg]
  congr 1
  rw [← r.pow_mod (m.val * k.val)]
  have hsum : (m.val * k.val + m.val * ((n - k.val) % n)) % n = 0 := by
    rw [← Nat.mul_add, Nat.mul_mod]
    have hk := k.isLt
    have h1 : (k.val + (n - k.val) % n) % n = 0 := by
      by_cases h0 : k.val = 0
      · rw [h0]; simp
      · have hsub : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have : k.val + (n - k.val) = n := by omega
        rw [this, Nat.mod_self]
    rw [h1, Nat.mul_zero, Nat.zero_mod]
  rw [mod_eq_neg_mod_of_add_mod_zero r.hn hsum]

theorem chi_mul (r : PrimRootOfUnity F n) (m : Fin n) (x y : CyclicComplex F n) :
    chi r m (x * y) = chi r m x * chi r m y := by
  change (mul x y).a0 + finSum n (fun k : Fin n => (mul x y).coeff k * ComplexOver.pow r.ω (m.val * k.val)) =
         (x.a0 + finSum n (fun k : Fin n => x.coeff k * ComplexOver.pow r.ω (m.val * k.val))) *
         (y.a0 + finSum n (fun k : Fin n => y.coeff k * ComplexOver.pow r.ω (m.val * k.val)))
  unfold mul
  dsimp
  -- Expand RHS: (x.a0 + Sx) * (y.a0 + Sy) = x.a0*y.a0 + x.a0*Sy + Sx*y.a0 + Sx*Sy
  let Sx := finSum n (fun k : Fin n => x.coeff k * ComplexOver.pow r.ω (m.val * k.val))
  let Sy := finSum n (fun k : Fin n => y.coeff k * ComplexOver.pow r.ω (m.val * k.val))
  have hrhs : (x.a0 + Sx) * (y.a0 + Sy) = x.a0 * y.a0 + (x.a0 * Sy + Sx * y.a0 + Sx * Sy) := by
    rw [ComplexOver.left_distrib, ComplexOver.right_distrib, ComplexOver.right_distrib]
    rw [ComplexOver.add_assoc, ComplexOver.add_assoc]
    congr 1
    rw [← ComplexOver.add_assoc (x.a0 * Sy), ComplexOver.add_comm (x.a0 * Sy) (Sx * y.a0)]
    rw [ComplexOver.add_assoc, ComplexOver.add_comm (Sx * y.a0)]
  rw [hrhs]
  congr 1
  -- Expand LHS finSum into 3 sums
  have hlhs_split :
      finSum n (fun k : Fin n =>
        (x.a0 * y.coeff k + x.coeff k * y.a0 +
         finSum n (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) *
        ComplexOver.pow r.ω (m.val * k.val)) =
      (finSum n (fun k : Fin n => (x.a0 * y.coeff k) * ComplexOver.pow r.ω (m.val * k.val)) +
       finSum n (fun k : Fin n => (x.coeff k * y.a0) * ComplexOver.pow r.ω (m.val * k.val))) +
      finSum n (fun k : Fin n =>
        finSum n (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) *
        ComplexOver.pow r.ω (m.val * k.val)) := by
    rw [FinSum.finSum_congr (fun k => by
          rw [ComplexOver.right_distrib, ComplexOver.right_distrib]),
        FinSum.finSum_add, FinSum.finSum_add]
  rw [hlhs_split]
  -- Match term 1: x.a0 * Sy
  have ht1 : finSum n (fun k : Fin n => (x.a0 * y.coeff k) * ComplexOver.pow r.ω (m.val * k.val)) = x.a0 * Sy := by
    rw [FinSum.finSum_mul_left]
    apply FinSum.finSum_congr; intro k; exact ComplexOver.mul_assoc _ _ _
  -- Match term 2: Sx * y.a0
  have ht2 : finSum n (fun k : Fin n => (x.coeff k * y.a0) * ComplexOver.pow r.ω (m.val * k.val)) = Sx * y.a0 := by
    rw [FinSum.finSum_mul_right]
    apply FinSum.finSum_congr; intro k
    rw [ComplexOver.mul_assoc, ComplexOver.mul_comm y.a0, ← ComplexOver.mul_assoc]
  -- Match term 3: convolution sum = Sx * Sy
  have ht3 :
      finSum n (fun k : Fin n =>
        finSum n (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) *
        ComplexOver.pow r.ω (m.val * k.val)) = Sx * Sy := by
    rw [FinSum.finSum_congr (fun k => FinSum.finSum_mul_right (ComplexOver.pow r.ω (m.val * k.val)) _)]
    rw [FinSum.finSum_swap]
    rw [FinSum.finSum_mul_right]
    apply FinSum.finSum_congr; intro j
    rw [FinSum.finSum_mul_left]
    -- Reindex k ↦ l = (k + n - j) % n, inverse l ↦ (l + j) % n
    let σ : Fin n → Fin n := fun l => ⟨(l.val + j.val) % n, Nat.mod_lt _ r.hn⟩
    let σ_inv : Fin n → Fin n := fun k => ⟨(k.val + n - j.val) % n, Nat.mod_lt _ r.hn⟩
    have hleft : ∀ l : Fin n, σ_inv (σ l) = l := by
      intro l; apply Fin.ext; dsimp [σ, σ_inv]
      have hl := l.isLt; have hj := j.isLt
      by_cases hlt : l.val + j.val < n
      · rw [Nat.mod_eq_of_lt hlt]
        have : l.val + j.val + n - j.val = l.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
      · have hmod : (l.val + j.val) % n = l.val + j.val - n := by
          have heq : l.val + j.val = (l.val + j.val - n) + n := by omega
          have hlt2 : l.val + j.val - n < n := by omega
          conv => lhs; rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have : l.val + j.val - n + n - j.val = l.val := by omega
        rw [this, Nat.mod_eq_of_lt hl]
    have hright : ∀ k : Fin n, σ (σ_inv k) = k := by
      intro k; apply Fin.ext; dsimp [σ, σ_inv]
      have hk := k.isLt; have hj := j.isLt
      by_cases hle : j.val ≤ k.val
      · have hmod : (k.val + n - j.val) % n = k.val - j.val := by
          have heq : k.val + n - j.val = (k.val - j.val) + n := by omega
          have hlt2 : k.val - j.val < n := by omega
          conv => lhs; rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have : k.val - j.val + j.val = k.val := by omega
        rw [this, Nat.mod_eq_of_lt hk]
      · have hmod : (k.val + n - j.val) % n = k.val + n - j.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : k.val + n - j.val + j.val = k.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [← FinSum.finSum_bijective σ σ_inv hleft hright]
    apply FinSum.finSum_congr; intro l
    have hidx : (⟨((σ l).val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (σ l).isLt)⟩ : Fin n) = l :=
      hleft l
    rw [hidx]
    have hpow : ComplexOver.pow r.ω (m.val * (σ l).val) =
                ComplexOver.pow r.ω (m.val * j.val) * ComplexOver.pow r.ω (m.val * l.val) := by
      rw [← ComplexOver.pow_add, ← Nat.mul_add, ← r.pow_mod (m.val * (σ l).val), ← r.pow_mod (m.val * (j.val + l.val))]
      congr 1
      dsimp [σ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_comm l.val j.val]
    rw [hpow]
    calc
      (x.coeff j * y.coeff l) * (ComplexOver.pow r.ω (m.val * j.val) * ComplexOver.pow r.ω (m.val * l.val))
        = x.coeff j * (y.coeff l * (ComplexOver.pow r.ω (m.val * j.val) * ComplexOver.pow r.ω (m.val * l.val))) :=
          ComplexOver.mul_assoc _ _ _
      _ = x.coeff j * (ComplexOver.pow r.ω (m.val * j.val) * (y.coeff l * ComplexOver.pow r.ω (m.val * l.val))) := by
          rw [← ComplexOver.mul_assoc (y.coeff l), ComplexOver.mul_comm (y.coeff l), ComplexOver.mul_assoc]
      _ = (x.coeff j * ComplexOver.pow r.ω (m.val * j.val)) * (y.coeff l * ComplexOver.pow r.ω (m.val * l.val)) :=
          (ComplexOver.mul_assoc _ _ _).symm
  rw [ht1, ht2, ht3]

/-! ### Inverse DFT and *-Algebra Isomorphism -/

def invDFT (r : PrimRootOfUnity F n) (z0 : ComplexOver F) (z : Fin n → ComplexOver F) :
    CyclicComplex F n :=
  let invN := ComplexOver.ofReal (OrderedField.inv (OrderedField.natCast (F := F) n))
  ⟨z0, fun k =>
    let avg := invN * finSum n (fun m : Fin n => z m * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val)))
    if k.val = 0 then avg - z0 else avg⟩

theorem chi0_invDFT (r : PrimRootOfUnity F n) (z0 : ComplexOver F) (z : Fin n → ComplexOver F) :
    chi0 (invDFT r z0 z) = z0 := rfl

theorem chi_invDFT (r : PrimRootOfUnity F n) (z0 : ComplexOver F) (z : Fin n → ComplexOver F)
    (j : Fin n) : chi r j (invDFT r z0 z) = z j := by
  unfold chi invDFT
  dsimp
  let invN := ComplexOver.ofReal (OrderedField.inv (OrderedField.natCast (F := F) n))
  let g : Fin n → ComplexOver F := fun k =>
    (invN * finSum n (fun m : Fin n => z m * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val)))) *
    ComplexOver.pow r.ω (j.val * k.val)
  -- Separate the `- z0` at k = 0
  have hsplit :
      finSum n (fun k : Fin n =>
        (if k.val = 0 then
           invN * finSum n (fun m : Fin n => z m * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val))) - z0
         else
           invN * finSum n (fun m : Fin n => z m * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val)))) *
        ComplexOver.pow r.ω (j.val * k.val)) =
      finSum n g + (-z0) := by
    have hpt : ∀ k : Fin n,
        (if k.val = 0 then
           invN * finSum n (fun m : Fin n => z m * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val))) - z0
         else
           invN * finSum n (fun m : Fin n => z m * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val)))) *
        ComplexOver.pow r.ω (j.val * k.val) =
        g k + (if k = ⟨0, r.hn⟩ then -z0 else 0) := by
      intro k
      by_cases h0 : k.val = 0
      · have hk0 : k = ⟨0, r.hn⟩ := Fin.ext h0
        simp only [hk0, ite_true]
        dsimp [g]
        rw [ComplexOver.sub_eq_add_neg, ComplexOver.right_distrib,
            ComplexOver.neg_mul, ComplexOver.pow_zero, ComplexOver.mul_one, ComplexOver.mul_one]
      · have hk0 : k ≠ ⟨0, r.hn⟩ := fun h => h0 (congrArg Fin.val h)
        simp only [h0, hk0, ite_false]
        rw [ComplexOver.add_zero]
    rw [FinSum.finSum_congr hpt, FinSum.finSum_add, FinSum.finSum_single]
  rw [hsplit]
  -- Cancel z0 + (finSum n g + (-z0)) = finSum n g
  have hcancel : z0 + (finSum n g + (-z0)) = finSum n g := by
    rw [ComplexOver.add_comm (finSum n g) (-z0), ← ComplexOver.add_assoc,
        ComplexOver.add_neg_cancel, ComplexOver.zero_add]
  rw [hcancel]
  -- Evaluate finSum n g = z j by Fubini + Fourier orthogonality
  have hg : finSum n g = invN * finSum n (fun m : Fin n =>
      z m * finSum n (fun k : Fin n => ComplexOver.pow r.ω ((j.val + n - m.val) * k.val))) := by
    dsimp [g]
    rw [FinSum.finSum_congr (fun k => ComplexOver.mul_assoc invN _ _),
        ← FinSum.finSum_mul_left]
    congr 1
    rw [FinSum.finSum_congr (fun k => FinSum.finSum_mul_right (ComplexOver.pow r.ω (j.val * k.val)) _),
        FinSum.finSum_swap]
    apply FinSum.finSum_congr; intro m
    rw [FinSum.finSum_mul_left]
    apply FinSum.finSum_congr; intro k
    rw [ComplexOver.mul_assoc]
    congr 1
    rw [r.conj_pow_eq_pow_neg, ← ComplexOver.pow_add, ← r.pow_mod, ← r.pow_mod ((j.val + n - m.val) * k.val)]
    congr 1
    have h1 : (m.val * k.val + ((j.val + n - m.val) * k.val)) % n = (j.val * k.val) % n := by
      rw [← Nat.add_mul]
      have hm := m.isLt
      have : m.val + (j.val + n - m.val) = j.val + n := by omega
      rw [this, Nat.add_mul, Nat.mul_comm n k.val, Nat.add_mul_mod_self_right]
    have h2 : (((n - (m.val * k.val) % n) % n) + j.val * k.val) % n = ((j.val + n - m.val) * k.val) % n := by
      apply mod_cancel_left (a := m.val * k.val) r.hn
      rw [← Nat.add_assoc, Nat.add_mod, mod_add_neg_zero r.hn, Nat.zero_add, Nat.mod_mod]
      exact h1.symm
    exact h2
  rw [hg]
  have horth : ∀ m : Fin n,
      z m * finSum n (fun k : Fin n => ComplexOver.pow r.ω ((j.val + n - m.val) * k.val)) =
      if m = j then z j * ComplexOver.ofReal (OrderedField.natCast n) else 0 := by
    intro m
    by_cases hmj : m = j
    · simp only [hmj, ite_true]
      have hdvd : (j.val + n - j.val) % n = 0 := by
        have : j.val + n - j.val = n := by omega
        rw [this, Nat.mod_self]
      rw [r.geom_sum_of_dvd hdvd]
    · simp only [hmj, ite_false]
      have hndvd : (j.val + n - m.val) % n ≠ 0 := by
        intro h0
        have hm := m.isLt; have hj := j.isLt
        apply hmj; apply Fin.ext
        by_cases hle : m.val ≤ j.val
        · have : j.val + n - m.val = (j.val - m.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0
          omega
      rw [r.geom_sum_of_not_dvd hndvd, ComplexOver.mul_zero]
  rw [FinSum.finSum_congr horth, FinSum.finSum_single]
  rw [ComplexOver.mul_comm (z j), ← ComplexOver.mul_assoc]
  dsimp [invN]
  rw [← ComplexOver.ofReal_mul, OrderedField.inv_mul_cancel (OrderedField.natCast_pos_ne_zero r.hn)]
  exact ComplexOver.one_mul (z j)

theorem invDFT_dft (r : PrimRootOfUnity F n) (x : CyclicComplex F n) :
    invDFT r (chi0 x) (fun m => chi r m x) = x := by
  apply ext
  · rfl
  · intro k
    unfold invDFT chi chi0
    dsimp
    let invN := ComplexOver.ofReal (OrderedField.inv (OrderedField.natCast (F := F) n))
    -- Compute S := finSum m ((x.a0 + finSum j (x.coeff j * ω^{m*j})) * conj(ω^{m*k}))
    have hinner :
        finSum n (fun m : Fin n =>
          (x.a0 + finSum n (fun j : Fin n => x.coeff j * ComplexOver.pow r.ω (m.val * j.val))) *
          ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val))) =
        (if k.val = 0 then x.a0 * ComplexOver.ofReal (OrderedField.natCast n) else 0) +
        x.coeff k * ComplexOver.ofReal (OrderedField.natCast n) := by
      rw [FinSum.finSum_congr (fun m => ComplexOver.right_distrib x.a0 _ _), FinSum.finSum_add]
      congr 1
      · -- First sum: x.a0 * finSum m conj(ω^{m*k})
        rw [← FinSum.finSum_mul_left]
        have hconj_sum :
            finSum n (fun m : Fin n => ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val))) =
            ComplexOver.conj (finSum n (fun m : Fin n => ComplexOver.pow r.ω (k.val * m.val))) := by
          rw [FinSum.conj_finSum]
          apply FinSum.finSum_congr; intro m; rw [Nat.mul_comm]
        rw [hconj_sum]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ite_true]
          have hdvd : (0 : Nat) % n = 0 := Nat.zero_mod n
          rw [r.geom_sum_of_dvd hdvd, ComplexOver.conj_ofReal]
        · simp only [hk0, ite_false]
          have hndvd : k.val % n ≠ 0 := by rw [Nat.mod_eq_of_lt k.isLt]; exact hk0
          rw [r.geom_sum_of_not_dvd hndvd, ComplexOver.conj_zero, ComplexOver.mul_zero]
      · -- Second sum: finSum m (finSum j (x.coeff j * ω^{m*j})) * conj(ω^{m*k})
        rw [FinSum.finSum_congr (fun m => FinSum.finSum_mul_right _ _), FinSum.finSum_swap]
        have hterm : ∀ j : Fin n,
            finSum n (fun m : Fin n =>
              (x.coeff j * ComplexOver.pow r.ω (m.val * j.val)) *
              ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val))) =
            if j = k then x.coeff k * ComplexOver.ofReal (OrderedField.natCast n) else 0 := by
          intro j
          rw [FinSum.finSum_congr (fun m => ComplexOver.mul_assoc (x.coeff j) _ _),
              ← FinSum.finSum_mul_left]
          have hpow : ∀ m : Fin n,
              ComplexOver.pow r.ω (m.val * j.val) * ComplexOver.conj (ComplexOver.pow r.ω (m.val * k.val)) =
              ComplexOver.pow r.ω ((j.val + n - k.val) * m.val) := by
            intro m
            rw [r.conj_pow_eq_pow_neg, ← ComplexOver.pow_add, ← r.pow_mod, ← r.pow_mod ((j.val + n - k.val) * m.val)]
            congr 1
            have hk := k.isLt
            apply mod_cancel_left (a := m.val * k.val) r.hn
            have h1 : (m.val * k.val + (j.val + n - k.val) * m.val) % n = (m.val * j.val) % n := by
              rw [Nat.mul_comm (j.val + n - k.val) m.val, ← Nat.mul_add]
              have : k.val + (j.val + n - k.val) = j.val + n := by omega
              rw [this, Nat.mul_add, Nat.mul_comm m.val n, Nat.add_mul_mod_self_left]
            have h2 : (m.val * k.val + (m.val * j.val + (n - (m.val * k.val) % n) % n)) % n = (m.val * j.val) % n := by
              have hre : m.val * k.val + (m.val * j.val + (n - (m.val * k.val) % n) % n) =
                         (m.val * k.val + (n - (m.val * k.val) % n) % n) + m.val * j.val := by omega
              rw [hre, Nat.add_mod, mod_add_neg_zero r.hn, Nat.zero_add, Nat.mod_mod]
            exact h2.trans h1.symm
          rw [FinSum.finSum_congr hpow]
          by_cases hjk : j = k
          · simp only [hjk, ite_true]
            have hdvd : (k.val + n - k.val) % n = 0 := by
              have : k.val + n - k.val = n := by omega
              rw [this, Nat.mod_self]
            rw [r.geom_sum_of_dvd hdvd]
          · simp only [hjk, ite_false]
            have hndvd : (j.val + n - k.val) % n ≠ 0 := by
              intro h0
              have hj := j.isLt; have hk := k.isLt
              apply hjk; apply Fin.ext
              by_cases hle : k.val ≤ j.val
              · have : j.val + n - k.val = (j.val - k.val) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
                omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h0
                omega
            rw [r.geom_sum_of_not_dvd hndvd, ComplexOver.mul_zero]
        rw [FinSum.finSum_congr hterm, FinSum.finSum_single]
    rw [hinner]
    have hinv_cancel : invN * ComplexOver.ofReal (OrderedField.natCast n) = 1 := by
      dsimp [invN]
      rw [← ComplexOver.ofReal_mul, OrderedField.inv_mul_cancel (OrderedField.natCast_pos_ne_zero r.hn)]
      rfl
    by_cases hk0 : k.val = 0
    · simp only [hk0, ite_true]
      rw [ComplexOver.left_distrib]
      rw [ComplexOver.mul_comm x.a0, ← ComplexOver.mul_assoc, hinv_cancel, ComplexOver.one_mul]
      rw [ComplexOver.mul_comm (x.coeff k), ← ComplexOver.mul_assoc, hinv_cancel, ComplexOver.one_mul]
      rw [ComplexOver.sub_eq_add_neg, ComplexOver.add_comm x.a0, ComplexOver.add_assoc,
          ComplexOver.add_neg_cancel, ComplexOver.add_zero]
    · simp only [hk0, ite_false]
      rw [ComplexOver.zero_add]
      rw [ComplexOver.mul_comm (x.coeff k), ← ComplexOver.mul_assoc, hinv_cancel, ComplexOver.one_mul]

/-- Character extensionality: two elements of K_n(I) are equal iff all n+1 Fourier characters agree. -/
theorem ext_by_chars (r : PrimRootOfUnity F n) {x y : CyclicComplex F n}
    (h0 : chi0 x = chi0 y) (hm : ∀ m : Fin n, chi r m x = chi r m y) : x = y := by
  rw [← invDFT_dft r x, ← invDFT_dft r y, h0]
  congr 1; funext m; exact hm m

-- Instant ring laws via ext_by_chars (when a primitive root exists, and also valid universally)
theorem mul_comm_of_root (r : PrimRootOfUnity F n) (x y : CyclicComplex F n) : x * y = y * x := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_mul, ComplexOver.mul_comm]
  · intro m; rw [chi_mul, chi_mul, ComplexOver.mul_comm]

theorem mul_assoc_of_root (r : PrimRootOfUnity F n) (x y z : CyclicComplex F n) :
    (x * y) * z = x * (y * z) := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_mul, chi0_mul, chi0_mul, ComplexOver.mul_assoc]
  · intro m; rw [chi_mul, chi_mul, chi_mul, chi_mul, ComplexOver.mul_assoc]

theorem one_mul_of_root (r : PrimRootOfUnity F n) (x : CyclicComplex F n) : 1 * x = x := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_one, ComplexOver.one_mul]
  · intro m; rw [chi_mul, chi_one, ComplexOver.one_mul]

theorem mul_one_of_root (r : PrimRootOfUnity F n) (x : CyclicComplex F n) : x * 1 = x := by
  rw [mul_comm_of_root r, one_mul_of_root r]

theorem zero_mul_of_root (r : PrimRootOfUnity F n) (x : CyclicComplex F n) : 0 * x = 0 := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_zero, ComplexOver.zero_mul]
  · intro m; rw [chi_mul, chi_zero, ComplexOver.zero_mul]

theorem mul_zero_of_root (r : PrimRootOfUnity F n) (x : CyclicComplex F n) : x * 0 = 0 := by
  rw [mul_comm_of_root r, zero_mul_of_root r]

theorem left_distrib_of_root (r : PrimRootOfUnity F n) (x y z : CyclicComplex F n) :
    x * (y + z) = x * y + x * z := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_add, chi0_add, chi0_mul, chi0_mul, ComplexOver.left_distrib]
  · intro m; rw [chi_mul, chi_add, chi_add, chi_mul, chi_mul, ComplexOver.left_distrib]

theorem right_distrib_of_root (r : PrimRootOfUnity F n) (x y z : CyclicComplex F n) :
    (x + y) * z = x * z + y * z := by
  rw [mul_comm_of_root r, left_distrib_of_root r, mul_comm_of_root r z x, mul_comm_of_root r z y]

theorem star_mul_of_root (r : PrimRootOfUnity F n) (x y : CyclicComplex F n) :
    star (x * y) = star x * star y := by
  apply ext_by_chars r
  · rw [chi0_star, chi0_mul, chi0_mul, chi0_star, chi0_star, ComplexOver.conj_mul]
  · intro m; rw [chi_star, chi_mul, chi_mul, chi_star, chi_star, ComplexOver.conj_mul]

theorem neg_mul_of_root (r : PrimRootOfUnity F n) (x y : CyclicComplex F n) :
    (-x) * y = -(x * y) := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_neg, chi0_neg, chi0_mul, ComplexOver.neg_mul]
  · intro m; rw [chi_mul, chi_neg, chi_neg, chi_mul, ComplexOver.neg_mul]

theorem mul_neg_of_root (r : PrimRootOfUnity F n) (x y : CyclicComplex F n) :
    x * (-y) = -(x * y) := by
  rw [mul_comm_of_root r, neg_mul_of_root r, mul_comm_of_root r]

/-! ### Canonical Orthogonal Self-Adjoint Idempotents -/

def e0 (r : PrimRootOfUnity F n) : CyclicComplex F n :=
  invDFT r 1 (fun _ => 0)

def e (r : PrimRootOfUnity F n) (m : Fin n) : CyclicComplex F n :=
  invDFT r 0 (fun j => if j = m then 1 else 0)

theorem chi0_e0 (r : PrimRootOfUnity F n) : chi0 (e0 r) = 1 := chi0_invDFT r _ _
theorem chi_e0 (r : PrimRootOfUnity F n) (m : Fin n) : chi r m (e0 r) = 0 := chi_invDFT r _ _ m
theorem chi0_e (r : PrimRootOfUnity F n) (m : Fin n) : chi0 (e r m) = 0 := chi0_invDFT r _ _
theorem chi_e (r : PrimRootOfUnity F n) (m j : Fin n) :
    chi r j (e r m) = if j = m then 1 else 0 := chi_invDFT r _ _ j

theorem e0_idem (r : PrimRootOfUnity F n) : e0 r * e0 r = e0 r := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_e0, ComplexOver.one_mul]
  · intro m; rw [chi_mul, chi_e0, ComplexOver.zero_mul]

theorem e_idem (r : PrimRootOfUnity F n) (m : Fin n) : e r m * e r m = e r m := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_e, ComplexOver.zero_mul]
  · intro j; rw [chi_mul, chi_e]
    by_cases h : j = m
    · simp only [h, ite_true, ComplexOver.one_mul]
    · simp only [h, ite_false, ComplexOver.zero_mul]

theorem e0_mul_e (r : PrimRootOfUnity F n) (m : Fin n) : e0 r * e r m = 0 := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_e0, chi0_e, chi0_zero, ComplexOver.mul_zero]
  · intro j; rw [chi_mul, chi_e0, chi_zero, ComplexOver.zero_mul]

theorem e_mul_e_of_ne (r : PrimRootOfUnity F n) {m k : Fin n} (hne : m ≠ k) :
    e r m * e r k = 0 := by
  apply ext_by_chars r
  · rw [chi0_mul, chi0_e, chi0_zero, ComplexOver.zero_mul]
  · intro j; rw [chi_mul, chi_e, chi_e, chi_zero]
    by_cases h1 : j = m
    · subst h1
      simp only [ite_true, hne, ite_false, ComplexOver.mul_zero]
    · simp only [h1, ite_false, ComplexOver.zero_mul]

theorem star_e0 (r : PrimRootOfUnity F n) : star (e0 r) = e0 r := by
  apply ext_by_chars r
  · rw [chi0_star, chi0_e0, ComplexOver.conj_one]
  · intro j; rw [chi_star, chi_e0, ComplexOver.conj_zero]

theorem star_e (r : PrimRootOfUnity F n) (m : Fin n) : star (e r m) = e r m := by
  apply ext_by_chars r
  · rw [chi0_star, chi0_e, ComplexOver.conj_zero]
  · intro j; rw [chi_star, chi_e]
    by_cases h : j = m
    · simp only [h, ite_true, ComplexOver.conj_one]
    · simp only [h, ite_false, ComplexOver.conj_zero]

theorem chi0_finSum {k : Nat} (f : Fin k → CyclicComplex F n) :
    chi0 (finSum k f) = finSum k (fun i => chi0 (f i)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    change chi0 (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) =
           finSum m (fun i => chi0 (f i.castSucc)) + chi0 (f ⟨m, Nat.lt_succ_self m⟩)
    rw [chi0_add, ih]

theorem chi_finSum (r : PrimRootOfUnity F n) (j : Fin n) {k : Nat} (f : Fin k → CyclicComplex F n) :
    chi r j (finSum k f) = finSum k (fun i => chi r j (f i)) := by
  induction k with
  | zero => exact chi_zero r j
  | succ m ih =>
    unfold finSum
    change chi r j (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) =
           finSum m (fun i => chi r j (f i.castSucc)) + chi r j (f ⟨m, Nat.lt_succ_self m⟩)
    rw [chi_add, ih]

theorem partition_of_unity (r : PrimRootOfUnity F n) :
    e0 r + finSum n (fun m : Fin n => e r m) = 1 := by
  apply ext_by_chars r
  · rw [chi0_add, chi0_e0, chi0_finSum,
        FinSum.finSum_congr (fun m => chi0_e r m), FinSum.finSum_zero, ComplexOver.add_zero, chi0_one]
  · intro j
    rw [chi_add, chi_e0, ComplexOver.zero_add, chi_finSum, chi_one]
    have hpt : ∀ m : Fin n, chi r j (e r m) = if m = j then (1 : ComplexOver F) else 0 := by
      intro m; rw [chi_e]
      by_cases h : m = j
      · simp only [h, ite_true]
      · have h' : j ≠ m := Ne.symm h
        simp only [h, h', ite_false]
    rw [FinSum.finSum_congr hpt, FinSum.finSum_single]

theorem chi0_ofComplex (c : ComplexOver F) : chi0 (ofComplex (n := n) c) = c := rfl

theorem chi_ofComplex (r : PrimRootOfUnity F n) (m : Fin n) (c : ComplexOver F) :
    chi r m (ofComplex c) = c := by
  unfold chi ofComplex
  dsimp
  rw [FinSum.finSum_congr (g := fun _ => (0 : ComplexOver F)) (fun _ => ComplexOver.zero_mul _),
      FinSum.finSum_zero, ComplexOver.add_zero]

theorem spectral_expansion (r : PrimRootOfUnity F n) (x : CyclicComplex F n) :
    x = ofComplex (chi0 x) * e0 r + finSum n (fun m : Fin n => ofComplex (chi r m x) * e r m) := by
  apply ext_by_chars r
  · rw [chi0_add, chi0_mul, chi0_ofComplex, chi0_e0, ComplexOver.mul_one,
        chi0_finSum, FinSum.finSum_congr (fun m => by rw [chi0_mul, chi0_e, ComplexOver.mul_zero]),
        FinSum.finSum_zero, ComplexOver.add_zero]
  · intro j
    rw [chi_add, chi_mul, chi_e0, ComplexOver.mul_zero, ComplexOver.zero_add, chi_finSum]
    have hpt : ∀ m : Fin n, chi r j (ofComplex (chi r m x) * e r m) =
        if m = j then chi r j x else 0 := by
      intro m; rw [chi_mul, chi_ofComplex, chi_e]
      by_cases h : m = j
      · subst h; simp only [ite_true, ComplexOver.mul_one]
      · have h' : j ≠ m := Ne.symm h
        simp only [h, h', ite_false, ComplexOver.mul_zero]
    rw [FinSum.finSum_congr hpt, FinSum.finSum_single]

/-! ### Section 5: Spectral Positive Cone, Partial Order, and Obstruction Theorem -/

/-- Spectral positive cone K_n(I)_+: elements whose n+1 Fourier characters are all real and >= 0. -/
def IsPos (r : PrimRootOfUnity F n) (x : CyclicComplex F n) : Prop :=
  ComplexOver.isRealPos (chi0 x) ∧ ∀ m : Fin n, ComplexOver.isRealPos (chi r m x)

/-- Canonical spectral partial order on K_n(I): x <= y iff y - x in K_n(I)_+. -/
def Le (r : PrimRootOfUnity F n) (x y : CyclicComplex F n) : Prop :=
  IsPos r (y - x)

theorem isPos_zero (r : PrimRootOfUnity F n) : IsPos r 0 :=
  ⟨ComplexOver.isRealPos_zero, fun m => by rw [chi_zero]; exact ComplexOver.isRealPos_zero⟩

theorem isPos_one (r : PrimRootOfUnity F n) : IsPos r 1 :=
  ⟨ComplexOver.isRealPos_one, fun m => by rw [chi_one]; exact ComplexOver.isRealPos_one⟩

theorem isPos_add {r : PrimRootOfUnity F n} {x y : CyclicComplex F n}
    (hx : IsPos r x) (hy : IsPos r y) : IsPos r (x + y) := by
  refine ⟨ComplexOver.isRealPos_add hx.1 hy.1, fun m => ?_⟩
  rw [chi_add]
  exact ComplexOver.isRealPos_add (hx.2 m) (hy.2 m)

theorem isPos_mul {r : PrimRootOfUnity F n} {x y : CyclicComplex F n}
    (hx : IsPos r x) (hy : IsPos r y) : IsPos r (x * y) := by
  refine ⟨ComplexOver.isRealPos_mul hx.1 hy.1, fun m => ?_⟩
  rw [chi_mul]
  exact ComplexOver.isRealPos_mul (hx.2 m) (hy.2 m)

theorem isPos_mul_star_self (r : PrimRootOfUnity F n) (x : CyclicComplex F n) :
    IsPos r (x * star x) := by
  refine ⟨?_, fun m => ?_⟩
  · rw [chi0_mul, chi0_star]; exact ComplexOver.isRealPos_mul_conj _
  · rw [chi_mul, chi_star]; exact ComplexOver.isRealPos_mul_conj _

theorem isPos_star_mul_self (r : PrimRootOfUnity F n) (x : CyclicComplex F n) :
    IsPos r (star x * x) := by
  rw [mul_comm_of_root r]; exact isPos_mul_star_self r x

theorem isPos_antisymm {r : PrimRootOfUnity F n} {x : CyclicComplex F n}
    (h1 : IsPos r x) (h2 : IsPos r (-x)) : x = 0 := by
  apply ext_by_chars r
  · rw [chi0_zero]; exact ComplexOver.eq_zero_of_isRealPos_neg h1.1 h2.1
  · intro m; rw [chi_zero]
    have h2m : ComplexOver.isRealPos (-chi r m x) := by rw [← chi_neg]; exact h2.2 m
    exact ComplexOver.eq_zero_of_isRealPos_neg (h1.2 m) h2m

theorem le_refl (r : PrimRootOfUnity F n) (x : CyclicComplex F n) : Le r x x := by
  unfold Le
  have h : x - x = 0 := add_neg_cancel x
  rw [h]; exact isPos_zero r

theorem le_trans {r : PrimRootOfUnity F n} {x y z : CyclicComplex F n}
    (hxy : Le r x y) (hyz : Le r y z) : Le r x z := by
  unfold Le at *
  have hsum : z - x = (z - y) + (y - x) := by
    apply ext_by_chars r
    · rw [chi0_sub, chi0_add, chi0_sub, chi0_sub]
      rw [ComplexOver.sub_eq_add_neg, ComplexOver.sub_eq_add_neg, ComplexOver.sub_eq_add_neg]
      rw [ComplexOver.add_assoc, ← ComplexOver.add_assoc (-chi0 y),
          ComplexOver.neg_add_cancel, ComplexOver.zero_add]
    · intro m
      rw [chi_sub, chi_add, chi_sub, chi_sub]
      rw [ComplexOver.sub_eq_add_neg, ComplexOver.sub_eq_add_neg, ComplexOver.sub_eq_add_neg]
      rw [ComplexOver.add_assoc, ← ComplexOver.add_assoc (-chi r m y),
          ComplexOver.neg_add_cancel, ComplexOver.zero_add]
  rw [hsum]
  exact isPos_add hyz hxy

theorem le_antisymm {r : PrimRootOfUnity F n} {x y : CyclicComplex F n}
    (hxy : Le r x y) (hyx : Le r y x) : x = y := by
  have hneg : -(y - x) = x - y := by
    apply ext_by_chars r
    · rw [chi0_neg, chi0_sub, chi0_sub, ComplexOver.sub_eq_add_neg, ComplexOver.sub_eq_add_neg,
          ComplexOver.neg_add, ComplexOver.neg_neg, ComplexOver.add_comm]
    · intro m
      rw [chi_neg, chi_sub, chi_sub, ComplexOver.sub_eq_add_neg, ComplexOver.sub_eq_add_neg,
          ComplexOver.neg_add, ComplexOver.neg_neg, ComplexOver.add_comm]
  have hzero : y - x = 0 := isPos_antisymm hxy (by rw [hneg]; exact hyx)
  apply ext_by_chars r
  · have h0 : chi0 y - chi0 x = 0 := by rw [← chi0_sub, hzero, chi0_zero]
    exact (ComplexOver.eq_of_sub_eq_zero h0).symm
  · intro m
    have hm : chi r m y - chi r m x = 0 := by rw [← chi_sub, hzero, chi_zero]
    exact (ComplexOver.eq_of_sub_eq_zero hm).symm

/-- The cyclic generator I_1 (for n >= 2). -/
def I1 (_hn2 : 1 < n) : CyclicComplex F n :=
  ⟨0, fun k => if k.val = 1 then 1 else 0⟩

theorem chi_I1 (r : PrimRootOfUnity F n) (hn2 : 1 < n) (m : Fin n) :
    chi r m (I1 hn2) = ComplexOver.pow r.ω m.val := by
  unfold chi I1
  dsimp
  rw [ComplexOver.zero_add]
  have hpt : ∀ k : Fin n,
      (if k.val = 1 then (1 : ComplexOver F) else 0) * ComplexOver.pow r.ω (m.val * k.val) =
      if k = ⟨1, hn2⟩ then ComplexOver.pow r.ω m.val else 0 := by
    intro k
    by_cases h1 : k.val = 1
    · have hk1 : k = ⟨1, hn2⟩ := Fin.ext h1
      simp only [hk1, ite_true, ComplexOver.one_mul, Nat.mul_one]
    · have hk1 : k ≠ ⟨1, hn2⟩ := fun h => h1 (congrArg Fin.val h)
      simp only [h1, hk1, ite_false, ComplexOver.zero_mul]
  rw [FinSum.finSum_congr hpt, FinSum.finSum_single]

theorem naiveConj_I1 (hn2 : 1 < n) : naiveConj (I1 (F := F) hn2) = I1 hn2 := by
  apply ext
  · exact ComplexOver.conj_zero
  · intro k
    unfold naiveConj I1
    dsimp
    by_cases h1 : k.val = 1
    · simp only [h1, ite_true, ComplexOver.conj_one]
    · simp only [h1, ite_false, ComplexOver.conj_zero]

/--
  OBSTRUCTION THEOREM FOR NAIVE CONJUGATION (ALL n >= 3):
  Naive coefficient-wise conjugation violates spectral positivity for every n >= 3.
  Specifically, chi_1(I_1 * naiveConj(I_1)) = omega^2, which is never in F_{>= 0}
  because |omega^2|^2 = 1 and omega^2 != 1 for a primitive n-th root of unity with n >= 3.
-/
theorem naive_conj_obstruction (r : PrimRootOfUnity F n) (hn3 : 3 ≤ n) :
    ¬ IsPos r (I1 (by omega : 1 < n) * naiveConj (I1 (by omega : 1 < n))) := by
  intro hpos
  have hn2 : 1 < n := by omega
  have h1 := hpos.2 ⟨1, hn2⟩
  rw [naiveConj_I1 hn2, chi_mul, chi_I1 r hn2 ⟨1, hn2⟩] at h1
  -- h1 : isRealPos (r.ω^1 * r.ω^1) = isRealPos (r.ω^2)
  have hsq : ComplexOver.pow r.ω 1 * ComplexOver.pow r.ω 1 = ComplexOver.pow r.ω 2 := by
    rw [← ComplexOver.pow_add]
  rw [hsq] at h1
  have hre_nonneg : OrderedField.le OrderedField.zero (ComplexOver.pow r.ω 2).re := h1.2
  have him_zero : (ComplexOver.pow r.ω 2).im = OrderedField.zero := h1.1
  have hns : ComplexOver.normSq (ComplexOver.pow r.ω 2) = OrderedField.one := by
    have h2 : ComplexOver.pow r.ω 2 = r.ω * r.ω := by
      show (1 * r.ω) * r.ω = r.ω * r.ω
      rw [ComplexOver.one_mul]
    rw [h2, ComplexOver.normSq_mul, r.normSq_eq_one, OrderedField.one_mul]
  have hre_sq : OrderedField.mul (ComplexOver.pow r.ω 2).re (ComplexOver.pow r.ω 2).re = OrderedField.one := by
    unfold ComplexOver.normSq at hns
    rw [him_zero, OrderedField.zero_mul, OrderedField.add_zero] at hns
    exact hns
  have hre_one : (ComplexOver.pow r.ω 2).re = OrderedField.one :=
    OrderedField.sq_eq_one_of_nonneg hre_nonneg hre_sq
  have hw2 : ComplexOver.pow r.ω 2 = 1 := ComplexOver.ext hre_one him_zero
  exact r.prim 2 (by omega) (by omega) hw2

end CyclicComplex

/-! ### Section 6: Complex Inner Product n-Cyclic Refined Neutrosophic Vector Spaces (Open Problem 32) -/

/-- A complex n-cyclic refined neutrosophic vector space is a unital module over K_n(I). -/
class CyclicModule (F : Type u) [OrderedField F] (n : Nat) (M : Type v) extends AddCommGrp M where
  smul : CyclicComplex F n → M → M
  one_smul : ∀ x : M, smul 1 x = x
  mul_smul : ∀ (a b : CyclicComplex F n) (x : M), smul (a * b) x = smul a (smul b x)
  smul_add : ∀ (a : CyclicComplex F n) (x y : M), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : CyclicComplex F n) (x : M), smul (a + b) x = smul a x + smul b x

namespace CyclicModule

variable {F : Type u} [OrderedField F] {n : Nat} {M : Type v} [CyclicModule F n M]

theorem add_zero (x : M) : x + 0 = x := by
  rw [AddCommGrp.add_comm, AddCommGrp.zero_add]

theorem neg_add_cancel (x : M) : (-x) + x = 0 := by
  rw [AddCommGrp.add_comm, AddCommGrp.add_neg_cancel]

theorem add_left_cancel {x y z : M} (h : x + y = x + z) : y = z := by
  have h1 := congrArg (fun t => (-x) + t) h
  rw [← AddCommGrp.add_assoc, ← AddCommGrp.add_assoc, neg_add_cancel,
      AddCommGrp.zero_add, AddCommGrp.zero_add] at h1
  exact h1

theorem zero_smul (x : M) : CyclicModule.smul (F := F) (n := n) 0 x = 0 := by
  have h : CyclicModule.smul (F := F) (n := n) 0 x + CyclicModule.smul (F := F) (n := n) 0 x =
           CyclicModule.smul (F := F) (n := n) 0 x + 0 := by
    rw [← CyclicModule.add_smul, CyclicComplex.zero_add, add_zero]
  exact add_left_cancel h

theorem smul_zero (a : CyclicComplex F n) : CyclicModule.smul (F := F) (n := n) a (0 : M) = 0 := by
  have h : CyclicModule.smul a (0 : M) + CyclicModule.smul a (0 : M) = CyclicModule.smul a (0 : M) + 0 := by
    rw [← CyclicModule.smul_add, AddCommGrp.zero_add, add_zero]
  exact add_left_cancel h

theorem neg_smul (a : CyclicComplex F n) (x : M) :
    CyclicModule.smul (-a) x = -CyclicModule.smul a x := by
  apply add_left_cancel (F := F) (n := n) (x := CyclicModule.smul a x)
  rw [← CyclicModule.add_smul (F := F) (n := n), CyclicComplex.add_neg_cancel,
      zero_smul (F := F) (n := n), AddCommGrp.add_neg_cancel]

theorem smul_neg (a : CyclicComplex F n) (x : M) :
    CyclicModule.smul a (-x) = -CyclicModule.smul a x := by
  apply add_left_cancel (F := F) (n := n) (x := CyclicModule.smul a x)
  rw [← CyclicModule.smul_add (F := F) (n := n), AddCommGrp.add_neg_cancel,
      smul_zero (F := F) (n := n), AddCommGrp.add_neg_cancel]

theorem smul_finSum {k : Nat} (a : CyclicComplex F n) (f : Fin k → M) :
    CyclicModule.smul a (finSum k f) = finSum k (fun i => CyclicModule.smul a (f i)) := by
  induction k with
  | zero => exact smul_zero a
  | succ m ih =>
    change CyclicModule.smul a (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) =
           finSum m (fun i => CyclicModule.smul a (f i.castSucc)) + CyclicModule.smul a (f ⟨m, Nat.lt_succ_self m⟩)
    rw [CyclicModule.smul_add, ih]

theorem finSum_smul {k : Nat} (f : Fin k → CyclicComplex F n) (x : M) :
    CyclicModule.smul (finSum k f) x = finSum k (fun i => CyclicModule.smul (f i) x) := by
  induction k with
  | zero => exact zero_smul x
  | succ m ih =>
    change CyclicModule.smul (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) x =
           finSum m (fun i => CyclicModule.smul (f i.castSucc) x) + CyclicModule.smul (f ⟨m, Nat.lt_succ_self m⟩) x
    rw [CyclicModule.add_smul, ih]

/-- Corollary of the Obstruction Theorem: NO naive-conjugation inner product can exist for n >= 3. -/
theorem no_naive_conj_inner_product (r : PrimRootOfUnity F n) (hn3 : 3 ≤ n)
    (u : M) (ip : M → M → CyclicComplex F n)
    (hu : ip u u = 1)
    (hlin : ∀ (a : CyclicComplex F n) (x y : M), ip (CyclicModule.smul a x) y = a * ip x y)
    (hsym : ∀ x y : M, ip x y = CyclicComplex.naiveConj (ip y x))
    (hpos : ∀ x : M, CyclicComplex.IsPos r (ip x x)) : False := by
  have hn2 : 1 < n := by omega
  let a := CyclicComplex.I1 (F := F) hn2
  have h1 : ip (CyclicModule.smul a u) (CyclicModule.smul a u) = a * CyclicComplex.naiveConj a := by
    rw [hlin a u (CyclicModule.smul a u)]
    rw [hsym u (CyclicModule.smul a u), hlin a u u, hu, CyclicComplex.mul_one_of_root r]
  have h2 := hpos (CyclicModule.smul a u)
  rw [h1] at h2
  exact CyclicComplex.naive_conj_obstruction r hn3 h2

/-! ### Peirce Spectral Decomposition of any K_n(I)-Module -/

def peirce0 (r : PrimRootOfUnity F n) (x : M) : M :=
  CyclicModule.smul (CyclicComplex.e0 r) x

def peirce (r : PrimRootOfUnity F n) (m : Fin n) (x : M) : M :=
  CyclicModule.smul (CyclicComplex.e r m) x

theorem peirce_decomp (r : PrimRootOfUnity F n) (x : M) :
    x = peirce0 r x + finSum n (fun m : Fin n => peirce r m x) := by
  calc
    x = CyclicModule.smul 1 x := (CyclicModule.one_smul x).symm
    _ = CyclicModule.smul (CyclicComplex.e0 r + finSum n (fun m : Fin n => CyclicComplex.e r m)) x := by
        rw [CyclicComplex.partition_of_unity r]
    _ = CyclicModule.smul (CyclicComplex.e0 r) x +
        CyclicModule.smul (finSum n (fun m : Fin n => CyclicComplex.e r m)) x :=
        CyclicModule.add_smul _ _ _
    _ = peirce0 r x + finSum n (fun m : Fin n => peirce r m x) := by
        rw [finSum_smul]; rfl

theorem peirce0_idem (r : PrimRootOfUnity F n) (x : M) :
    peirce0 r (peirce0 r x) = peirce0 r x := by
  unfold peirce0
  rw [← CyclicModule.mul_smul, CyclicComplex.e0_idem r]

theorem peirce_idem (r : PrimRootOfUnity F n) (m : Fin n) (x : M) :
    peirce r m (peirce r m x) = peirce r m x := by
  unfold peirce
  rw [← CyclicModule.mul_smul, CyclicComplex.e_idem r m]

theorem peirce0_smul (r : PrimRootOfUnity F n) (a : CyclicComplex F n) (x : M) :
    peirce0 r (CyclicModule.smul a x) =
    CyclicModule.smul (CyclicComplex.ofComplex (n := n) (CyclicComplex.chi0 a)) (peirce0 r x) := by
  unfold peirce0
  rw [← CyclicModule.mul_smul, ← CyclicModule.mul_smul]
  have h : CyclicComplex.e0 r * a = CyclicComplex.ofComplex (n := n) (CyclicComplex.chi0 a) * CyclicComplex.e0 r := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_mul, CyclicComplex.chi0_mul, CyclicComplex.chi0_e0,
          CyclicComplex.chi0_ofComplex, ComplexOver.one_mul, ComplexOver.mul_one]
    · intro j
      rw [CyclicComplex.chi_mul, CyclicComplex.chi_mul, CyclicComplex.chi_e0,
          ComplexOver.zero_mul, ComplexOver.mul_zero]
  rw [h]

theorem peirce_smul (r : PrimRootOfUnity F n) (m : Fin n) (a : CyclicComplex F n) (x : M) :
    peirce r m (CyclicModule.smul a x) =
    CyclicModule.smul (CyclicComplex.ofComplex (n := n) (CyclicComplex.chi r m a)) (peirce r m x) := by
  unfold peirce
  rw [← CyclicModule.mul_smul, ← CyclicModule.mul_smul]
  have h : CyclicComplex.e r m * a = CyclicComplex.ofComplex (n := n) (CyclicComplex.chi r m a) * CyclicComplex.e r m := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_mul, CyclicComplex.chi0_mul, CyclicComplex.chi0_e,
          ComplexOver.zero_mul, ComplexOver.mul_zero]
    · intro j
      rw [CyclicComplex.chi_mul, CyclicComplex.chi_mul, CyclicComplex.chi_e, CyclicComplex.chi_ofComplex]
      by_cases hj : j = m
      · subst hj; simp only [ite_true, ComplexOver.one_mul, ComplexOver.mul_one]
      · simp only [hj, ite_false, ComplexOver.zero_mul, ComplexOver.mul_zero]
  rw [h]

theorem peirce0_add (r : PrimRootOfUnity F n) (x y : M) :
    peirce0 r (x + y) = peirce0 r x + peirce0 r y := CyclicModule.smul_add _ _ _

theorem peirce_add (r : PrimRootOfUnity F n) (m : Fin n) (x y : M) :
    peirce r m (x + y) = peirce r m x + peirce r m y := CyclicModule.smul_add _ _ _

theorem peirce0_zero (r : PrimRootOfUnity F n) : peirce0 r (0 : M) = 0 := smul_zero _
theorem peirce_zero (r : PrimRootOfUnity F n) (m : Fin n) : peirce r m (0 : M) = 0 := smul_zero _

end CyclicModule

/-! ### Classical Complex Vector Spaces and Inner Products -/

class ComplexVecSpace (F : Type u) [OrderedField F] (V : Type v) extends AddCommGrp V where
  smul : ComplexOver F → V → V
  one_smul : ∀ x : V, smul 1 x = x
  mul_smul : ∀ (a b : ComplexOver F) (x : V), smul (a * b) x = smul a (smul b x)
  smul_add : ∀ (a : ComplexOver F) (x y : V), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : ComplexOver F) (x : V), smul (a + b) x = smul a x + smul b x

structure ClassicalInnerProduct (F : Type u) [OrderedField F] (V : Type v) [ComplexVecSpace F V] where
  ip : V → V → ComplexOver F
  ip_add_left : ∀ x y z : V, ip (x + y) z = ip x z + ip y z
  ip_smul_left : ∀ (c : ComplexOver F) (x y : V), ip (ComplexVecSpace.smul c x) y = c * ip x y
  ip_conj_symm : ∀ x y : V, ip x y = ComplexOver.conj (ip y x)
  ip_pos : ∀ x : V, ComplexOver.isRealPos (ip x x)
  ip_eq_zero_imp : ∀ x : V, ip x x = 0 → x = 0

namespace ClassicalInnerProduct

variable {F : Type u} [OrderedField F] {V : Type v} [ComplexVecSpace F V]

theorem ip_add_right (H : ClassicalInnerProduct F V) (x y z : V) :
    H.ip x (y + z) = H.ip x y + H.ip x z := by
  rw [H.ip_conj_symm, H.ip_add_left, ComplexOver.conj_add, ← H.ip_conj_symm, ← H.ip_conj_symm]

theorem ip_smul_right (H : ClassicalInnerProduct F V) (c : ComplexOver F) (x y : V) :
    H.ip x (ComplexVecSpace.smul c y) = ComplexOver.conj c * H.ip x y := by
  rw [H.ip_conj_symm, H.ip_smul_left, ComplexOver.conj_mul, ← H.ip_conj_symm]

theorem ip_neg_left (H : ClassicalInnerProduct F V) (x y : V) :
    H.ip (-x) y = -H.ip x y := by
  have h : H.ip x y + H.ip (-x) y = 0 := by
    rw [← H.ip_add_left, AddCommGrp.add_neg_cancel]
    have h0 : H.ip 0 y + H.ip 0 y = H.ip 0 y + 0 := by
      rw [← H.ip_add_left, AddCommGrp.zero_add, ComplexOver.add_zero]
    have h1 := congrArg (fun t => (-H.ip 0 y) + t) h0
    rw [← ComplexOver.add_assoc, ← ComplexOver.add_assoc, ComplexOver.neg_add_cancel,
        ComplexOver.zero_add, ComplexOver.zero_add] at h1
    exact h1
  have h1 := congrArg (fun t => (-H.ip x y) + t) h
  rw [← ComplexOver.add_assoc, ComplexOver.neg_add_cancel, ComplexOver.zero_add, ComplexOver.add_zero] at h1
  exact h1

theorem ip_neg_right (H : ClassicalInnerProduct F V) (x y : V) :
    H.ip x (-y) = -H.ip x y := by
  rw [H.ip_conj_symm, ip_neg_left, ComplexOver.conj_neg, ← H.ip_conj_symm]

theorem ip_zero_right (H : ClassicalInnerProduct F V) (x : V) : H.ip x 0 = 0 := by
  have h : H.ip x 0 + H.ip x 0 = H.ip x 0 + 0 := by
    rw [← ip_add_right, AddCommGrp.zero_add, ComplexOver.add_zero]
  have h1 := congrArg (fun t => (-H.ip x 0) + t) h
  rw [← ComplexOver.add_assoc, ← ComplexOver.add_assoc, ComplexOver.neg_add_cancel,
      ComplexOver.zero_add, ComplexOver.zero_add] at h1
  exact h1

/-- Classical complex Cauchy-Schwarz inequality over any ordered field F. -/
theorem cauchy_schwarz (H : ClassicalInnerProduct F V) (u v : V) :
    OrderedField.le (ComplexOver.normSq (H.ip u v))
      (OrderedField.mul (H.ip u u).re (H.ip v v).re) := by
  by_cases hv : H.ip v v = 0
  · have hv0 : v = 0 := H.ip_eq_zero_imp v hv
    rw [hv0, ip_zero_right]
    have hns : ComplexOver.normSq (0 : ComplexOver F) = OrderedField.zero :=
      (ComplexOver.normSq_eq_zero_iff 0).mpr rfl
    rw [hns]
    exact OrderedField.mul_nonneg _ _ (H.ip_pos u).2 (H.ip_pos 0).2
  · let b := (H.ip v v).re
    have hvv_eq : H.ip v v = ComplexOver.ofReal b :=
      ComplexOver.ext rfl (H.ip_pos v).1
    have hb_nonneg : OrderedField.le OrderedField.zero b := (H.ip_pos v).2
    have hb_ne : b ≠ OrderedField.zero := by
      intro hb0
      apply hv
      rw [hvv_eq, hb0]; rfl
    let w : V := ComplexVecSpace.smul (ComplexOver.ofReal b) u +
                 (-(ComplexVecSpace.smul (H.ip u v) v))
    have hw_pos := H.ip_pos w
    have hw_calc : H.ip w w =
        ComplexOver.ofReal (OrderedField.mul b
          (OrderedField.sub (OrderedField.mul b (H.ip u u).re) (ComplexOver.normSq (H.ip u v)))) := by
      dsimp [w]
      rw [H.ip_add_left, ip_add_right, ip_add_right,
          ip_neg_right, ip_neg_left, ip_neg_left, ip_neg_right, ComplexOver.neg_neg]
      rw [H.ip_smul_left, ip_smul_right, H.ip_smul_left, ip_smul_right,
          H.ip_smul_left, ip_smul_right, H.ip_smul_left, ip_smul_right]
      rw [ComplexOver.conj_ofReal, hvv_eq]
      have huu_eq : H.ip u u = ComplexOver.ofReal (H.ip u u).re :=
        ComplexOver.ext rfl (H.ip_pos u).1
      rw [huu_eq]
      have hvu : H.ip v u = ComplexOver.conj (H.ip u v) := H.ip_conj_symm v u
      rw [hvu]
      -- Simplify each of the 4 terms:
      -- T1 = ofReal b * (ofReal b * ofReal (H.ip u u).re)
      -- T2 = -(ofReal b * (conj (H.ip u v) * H.ip u v))
      -- T3 = -(H.ip u v * (ofReal b * conj (H.ip u v)))
      -- T4 = H.ip u v * (conj (H.ip u v) * ofReal b)
      have hT34 : -(H.ip u v * (ComplexOver.ofReal b * ComplexOver.conj (H.ip u v))) +
                   (H.ip u v * (ComplexOver.conj (H.ip u v) * ComplexOver.ofReal b)) = 0 := by
        rw [ComplexOver.mul_comm (ComplexOver.ofReal b) (ComplexOver.conj (H.ip u v)),
            ComplexOver.neg_add_cancel]
      rw [ComplexOver.add_assoc, hT34, ComplexOver.add_zero]
      rw [ComplexOver.mul_comm (ComplexOver.conj (H.ip u v)) (H.ip u v),
          ComplexOver.mul_conj_eq_ofReal_normSq]
      rw [← ComplexOver.ofReal_mul, ← ComplexOver.ofReal_mul, ← ComplexOver.ofReal_mul]
      apply ComplexOver.ext
      · show OrderedField.add (OrderedField.mul b (OrderedField.mul b (H.ip u u).re))
               (OrderedField.neg (OrderedField.mul b (ComplexOver.normSq (H.ip u v)))) =
             OrderedField.mul b (OrderedField.sub (OrderedField.mul b (H.ip u u).re) (ComplexOver.normSq (H.ip u v)))
        unfold OrderedField.sub
        rw [OrderedField.left_distrib, OrderedField.mul_neg]
      · show OrderedField.add OrderedField.zero (OrderedField.neg OrderedField.zero) = OrderedField.zero
        rw [OrderedField.neg_zero, OrderedField.zero_add]
    rw [hw_calc] at hw_pos
    have hre : OrderedField.le OrderedField.zero
        (OrderedField.mul b (OrderedField.sub (OrderedField.mul b (H.ip u u).re) (ComplexOver.normSq (H.ip u v)))) :=
      hw_pos.2
    have hinv_nonneg : OrderedField.le OrderedField.zero (OrderedField.inv b) := by
      have h1 := OrderedField.mul_nonneg _ _ (OrderedField.sq_nonneg (OrderedField.inv b)) hb_nonneg
      rw [OrderedField.mul_assoc, OrderedField.inv_mul_cancel hb_ne, OrderedField.mul_one] at h1
      exact h1
    have hsub := OrderedField.mul_nonneg _ _ hinv_nonneg hre
    rw [← OrderedField.mul_assoc, OrderedField.inv_mul_cancel hb_ne, OrderedField.one_mul] at hsub
    rw [OrderedField.mul_comm b (H.ip u u).re] at hsub
    exact OrderedField.le_iff_sub_nonneg.mpr hsub

end ClassicalInnerProduct

/-! ### Definition of Complex Inner Product n-Cyclic Refined Neutrosophic Vector Space -/

/--
  RESOLUTION OF OPEN PROBLEM 32 (Basheer-Ahmad-Ali 2022):
  A complex n-cyclic refined neutrosophic inner product on a K_n(I)-module M
  is a K_n(I)-valued sesquilinear form (pre-Hilbert C*-module structure) with
  respect to the canonical group-ring *-involution and spectral positive cone K_n(I)_+.
-/
structure CyclicInnerProduct (F : Type u) [OrderedField F] {n : Nat}
    (r : PrimRootOfUnity F n) (M : Type v) [CyclicModule F n M] where
  ip : M → M → CyclicComplex F n
  ip_add_left : ∀ x y z : M, ip (x + y) z = ip x z + ip y z
  ip_smul_left : ∀ (a : CyclicComplex F n) (x y : M), ip (CyclicModule.smul a x) y = a * ip x y
  ip_conj_symm : ∀ x y : M, ip x y = CyclicComplex.star (ip y x)
  ip_pos : ∀ x : M, CyclicComplex.IsPos r (ip x x)
  ip_eq_zero_imp : ∀ x : M, ip x x = 0 → x = 0

namespace CyclicInnerProduct

variable {F : Type u} [OrderedField F] {n : Nat} {r : PrimRootOfUnity F n}
variable {M : Type v} [CyclicModule F n M]

theorem ip_add_right (H : CyclicInnerProduct F r M) (x y z : M) :
    H.ip x (y + z) = H.ip x y + H.ip x z := by
  rw [H.ip_conj_symm, H.ip_add_left, CyclicComplex.star_add, ← H.ip_conj_symm, ← H.ip_conj_symm]

theorem ip_smul_right (H : CyclicInnerProduct F r M) (a : CyclicComplex F n) (x y : M) :
    H.ip x (CyclicModule.smul a y) = CyclicComplex.star a * H.ip x y := by
  rw [H.ip_conj_symm, H.ip_smul_left, CyclicComplex.star_mul_of_root r, ← H.ip_conj_symm]

theorem ip_zero_left (H : CyclicInnerProduct F r M) (y : M) : H.ip 0 y = 0 := by
  have h : H.ip 0 y = H.ip (CyclicModule.smul (F := F) (n := n) 0 (0 : M)) y := by
    rw [CyclicModule.zero_smul (F := F) (n := n)]
  rw [h, H.ip_smul_left, CyclicComplex.zero_mul_of_root r]

theorem ip_zero_right (H : CyclicInnerProduct F r M) (x : M) : H.ip x 0 = 0 := by
  rw [H.ip_conj_symm, ip_zero_left, CyclicComplex.star_zero]

theorem ip_neg_left (H : CyclicInnerProduct F r M) (x y : M) : H.ip (-x) y = -H.ip x y := by
  have h : -x = CyclicModule.smul (F := F) (n := n) (-1) x := by
    rw [CyclicModule.neg_smul, CyclicModule.one_smul]
  rw [h, H.ip_smul_left, CyclicComplex.neg_mul_of_root r, CyclicComplex.one_mul_of_root r]

theorem ip_neg_right (H : CyclicInnerProduct F r M) (x y : M) : H.ip x (-y) = -H.ip x y := by
  rw [H.ip_conj_symm, ip_neg_left, CyclicComplex.star_neg, ← H.ip_conj_symm]

theorem ip_finSum_left (H : CyclicInnerProduct F r M) {k : Nat} (f : Fin k → M) (y : M) :
    H.ip (finSum k f) y = finSum k (fun i => H.ip (f i) y) := by
  induction k with
  | zero => exact ip_zero_left H y
  | succ m ih =>
    change H.ip (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) y =
           finSum m (fun i => H.ip (f i.castSucc) y) + H.ip (f ⟨m, Nat.lt_succ_self m⟩) y
    rw [H.ip_add_left, ih]

theorem ip_finSum_right (H : CyclicInnerProduct F r M) {k : Nat} (x : M) (f : Fin k → M) :
    H.ip x (finSum k f) = finSum k (fun i => H.ip x (f i)) := by
  induction k with
  | zero => exact ip_zero_right H x
  | succ m ih =>
    change H.ip x (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) =
           finSum m (fun i => H.ip x (f i.castSucc)) + H.ip x (f ⟨m, Nat.lt_succ_self m⟩)
    rw [ip_add_right, ih]

/-! ### Peirce Orthogonality and Complete Classification Theorem -/

theorem peirce0_ortho_peirce (H : CyclicInnerProduct F r M) (m : Fin n) (x y : M) :
    H.ip (CyclicModule.peirce0 r x) (CyclicModule.peirce r m y) = 0 := by
  unfold CyclicModule.peirce0 CyclicModule.peirce
  rw [H.ip_smul_left, ip_smul_right, CyclicComplex.star_e r m,
      ← CyclicComplex.mul_assoc_of_root r, CyclicComplex.e0_mul_e r m,
      CyclicComplex.zero_mul_of_root r]

theorem peirce_ortho_peirce (H : CyclicInnerProduct F r M) {m j : Fin n} (hne : m ≠ j) (x y : M) :
    H.ip (CyclicModule.peirce r m x) (CyclicModule.peirce r j y) = 0 := by
  unfold CyclicModule.peirce
  rw [H.ip_smul_left, ip_smul_right, CyclicComplex.star_e r j,
      ← CyclicComplex.mul_assoc_of_root r, CyclicComplex.e_mul_e_of_ne r hne,
      CyclicComplex.zero_mul_of_root r]

theorem chi0_ip_eq (H : CyclicInnerProduct F r M) (x y : M) :
    CyclicComplex.chi0 (H.ip x y) =
    CyclicComplex.chi0 (H.ip (CyclicModule.peirce0 r x) (CyclicModule.peirce0 r y)) := by
  unfold CyclicModule.peirce0
  rw [H.ip_smul_left, ip_smul_right, CyclicComplex.star_e0 r,
      CyclicComplex.chi0_mul, CyclicComplex.chi0_mul, CyclicComplex.chi0_e0,
      ComplexOver.one_mul, ComplexOver.one_mul]

theorem chi_ip_eq (H : CyclicInnerProduct F r M) (m : Fin n) (x y : M) :
    CyclicComplex.chi r m (H.ip x y) =
    CyclicComplex.chi r m (H.ip (CyclicModule.peirce r m x) (CyclicModule.peirce r m y)) := by
  unfold CyclicModule.peirce
  rw [H.ip_smul_left, ip_smul_right, CyclicComplex.star_e r m,
      CyclicComplex.chi_mul, CyclicComplex.chi_mul, CyclicComplex.chi_e]
  simp only [ite_true, ComplexOver.one_mul]

/-- The 0-th Peirce summand M_0 = e_0 M as a classical complex vector space over K. -/
structure Peirce0 (r : PrimRootOfUnity F n) (M : Type v) [CyclicModule F n M] where
  val : M
  prop : CyclicModule.peirce0 r val = val

/-- The m-th Peirce summand M_m = e_m M as a classical complex vector space over K. -/
structure PeirceM (r : PrimRootOfUnity F n) (m : Fin n) (M : Type v) [CyclicModule F n M] where
  val : M
  prop : CyclicModule.peirce r m val = val

@[ext] theorem Peirce0.ext {a b : Peirce0 r M} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

@[ext] theorem PeirceM.ext {m : Fin n} {a b : PeirceM r m M} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : Zero (Peirce0 r M) := ⟨⟨0, CyclicModule.peirce0_zero r⟩⟩
instance : Add (Peirce0 r M) := ⟨fun x y => ⟨x.val + y.val, by rw [CyclicModule.peirce0_add, x.prop, y.prop]⟩⟩
instance : Neg (Peirce0 r M) := ⟨fun x => ⟨-x.val, by
  change CyclicModule.smul (CyclicComplex.e0 r) (-x.val) = -x.val
  rw [CyclicModule.smul_neg]
  exact congrArg (-·) x.prop⟩⟩

instance : AddCommGrp (Peirce0 r M) where
  add_comm x y := Peirce0.ext (AddCommGrp.add_comm x.val y.val)
  add_assoc x y z := Peirce0.ext (AddCommGrp.add_assoc x.val y.val z.val)
  zero_add x := Peirce0.ext (AddCommGrp.zero_add x.val)
  add_neg_cancel x := Peirce0.ext (AddCommGrp.add_neg_cancel x.val)

instance : ComplexVecSpace F (Peirce0 r M) where
  smul c x := ⟨CyclicModule.smul (CyclicComplex.ofComplex c) x.val, by
    rw [CyclicModule.peirce0_smul, CyclicComplex.chi0_ofComplex, x.prop]⟩
  one_smul x := Peirce0.ext (CyclicModule.one_smul x.val)
  mul_smul a b x := Peirce0.ext (by
    change CyclicModule.smul (CyclicComplex.ofComplex (a * b)) x.val =
           CyclicModule.smul (CyclicComplex.ofComplex a) (CyclicModule.smul (CyclicComplex.ofComplex b) x.val)
    rw [← CyclicModule.mul_smul]
    congr 1
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_mul, CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_ofComplex]
    · intro j; rw [CyclicComplex.chi_ofComplex, CyclicComplex.chi_mul, CyclicComplex.chi_ofComplex, CyclicComplex.chi_ofComplex])
  smul_add a x y := Peirce0.ext (CyclicModule.smul_add _ x.val y.val)
  add_smul a b x := Peirce0.ext (by
    change CyclicModule.smul (CyclicComplex.ofComplex (a + b)) x.val =
           CyclicModule.smul (CyclicComplex.ofComplex a) x.val + CyclicModule.smul (CyclicComplex.ofComplex b) x.val
    rw [← CyclicModule.add_smul]
    congr 1
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_add, CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_ofComplex]
    · intro j; rw [CyclicComplex.chi_ofComplex, CyclicComplex.chi_add, CyclicComplex.chi_ofComplex, CyclicComplex.chi_ofComplex])

instance (m : Fin n) : Zero (PeirceM r m M) := ⟨⟨0, CyclicModule.peirce_zero r m⟩⟩
instance (m : Fin n) : Add (PeirceM r m M) := ⟨fun x y => ⟨x.val + y.val, by rw [CyclicModule.peirce_add, x.prop, y.prop]⟩⟩
instance (m : Fin n) : Neg (PeirceM r m M) := ⟨fun x => ⟨-x.val, by
  change CyclicModule.smul (CyclicComplex.e r m) (-x.val) = -x.val
  rw [CyclicModule.smul_neg]
  exact congrArg (-·) x.prop⟩⟩

instance (m : Fin n) : AddCommGrp (PeirceM r m M) where
  add_comm x y := PeirceM.ext (AddCommGrp.add_comm x.val y.val)
  add_assoc x y z := PeirceM.ext (AddCommGrp.add_assoc x.val y.val z.val)
  zero_add x := PeirceM.ext (AddCommGrp.zero_add x.val)
  add_neg_cancel x := PeirceM.ext (AddCommGrp.add_neg_cancel x.val)

instance (m : Fin n) : ComplexVecSpace F (PeirceM r m M) where
  smul c x := ⟨CyclicModule.smul (CyclicComplex.ofComplex c) x.val, by
    rw [CyclicModule.peirce_smul, CyclicComplex.chi_ofComplex, x.prop]⟩
  one_smul x := PeirceM.ext (CyclicModule.one_smul x.val)
  mul_smul a b x := PeirceM.ext (by
    change CyclicModule.smul (CyclicComplex.ofComplex (a * b)) x.val =
           CyclicModule.smul (CyclicComplex.ofComplex a) (CyclicModule.smul (CyclicComplex.ofComplex b) x.val)
    rw [← CyclicModule.mul_smul]
    congr 1
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_mul, CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_ofComplex]
    · intro j; rw [CyclicComplex.chi_ofComplex, CyclicComplex.chi_mul, CyclicComplex.chi_ofComplex, CyclicComplex.chi_ofComplex])
  smul_add a x y := PeirceM.ext (CyclicModule.smul_add _ x.val y.val)
  add_smul a b x := PeirceM.ext (by
    change CyclicModule.smul (CyclicComplex.ofComplex (a + b)) x.val =
           CyclicModule.smul (CyclicComplex.ofComplex a) x.val + CyclicModule.smul (CyclicComplex.ofComplex b) x.val
    rw [← CyclicModule.add_smul]
    congr 1
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_add, CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_ofComplex]
    · intro j; rw [CyclicComplex.chi_ofComplex, CyclicComplex.chi_add, CyclicComplex.chi_ofComplex, CyclicComplex.chi_ofComplex])

/-- Projection helpers into Peirce summands. -/
def proj0 (r : PrimRootOfUnity F n) (x : M) : Peirce0 r M :=
  ⟨CyclicModule.peirce0 r x, CyclicModule.peirce0_idem r x⟩

def projM (r : PrimRootOfUnity F n) (m : Fin n) (x : M) : PeirceM r m M :=
  ⟨CyclicModule.peirce r m x, CyclicModule.peirce_idem r m x⟩

/-- Forward map of the Classification Theorem: extract the (n+1) classical inner products. -/
def toClassical0 (H : CyclicInnerProduct F r M) : ClassicalInnerProduct F (Peirce0 r M) where
  ip x y := CyclicComplex.chi0 (H.ip x.val y.val)
  ip_add_left x y z := by
    show CyclicComplex.chi0 (H.ip (x.val + y.val) z.val) = _
    rw [H.ip_add_left, CyclicComplex.chi0_add]
  ip_smul_left c x y := by
    show CyclicComplex.chi0 (H.ip (CyclicModule.smul (CyclicComplex.ofComplex c) x.val) y.val) = _
    rw [H.ip_smul_left, CyclicComplex.chi0_mul, CyclicComplex.chi0_ofComplex]
  ip_conj_symm x y := by
    rw [H.ip_conj_symm, CyclicComplex.chi0_star]
  ip_pos x := (H.ip_pos x.val).1
  ip_eq_zero_imp x hx := by
    apply Peirce0.ext
    apply H.ip_eq_zero_imp x.val
    apply CyclicComplex.ext_by_chars r
    · rw [hx, CyclicComplex.chi0_zero]
    · intro j
      rw [← x.prop]
      unfold CyclicModule.peirce0
      rw [H.ip_smul_left, CyclicComplex.chi_mul, CyclicComplex.chi_e0,
          ComplexOver.zero_mul, CyclicComplex.chi_zero]

def toClassicalM (H : CyclicInnerProduct F r M) (m : Fin n) :
    ClassicalInnerProduct F (PeirceM r m M) where
  ip x y := CyclicComplex.chi r m (H.ip x.val y.val)
  ip_add_left x y z := by
    show CyclicComplex.chi r m (H.ip (x.val + y.val) z.val) = _
    rw [H.ip_add_left, CyclicComplex.chi_add]
  ip_smul_left c x y := by
    show CyclicComplex.chi r m (H.ip (CyclicModule.smul (CyclicComplex.ofComplex c) x.val) y.val) = _
    rw [H.ip_smul_left, CyclicComplex.chi_mul, CyclicComplex.chi_ofComplex]
  ip_conj_symm x y := by
    rw [H.ip_conj_symm, CyclicComplex.chi_star]
  ip_pos x := (H.ip_pos x.val).2 m
  ip_eq_zero_imp x hx := by
    apply PeirceM.ext
    apply H.ip_eq_zero_imp x.val
    apply CyclicComplex.ext_by_chars r
    · rw [← x.prop]
      unfold CyclicModule.peirce
      rw [H.ip_smul_left, CyclicComplex.chi0_mul, CyclicComplex.chi0_e,
          ComplexOver.zero_mul, CyclicComplex.chi0_zero]
    · intro j
      by_cases hjm : j = m
      · rw [hjm, hx, CyclicComplex.chi_zero]
      · rw [← x.prop]
        unfold CyclicModule.peirce
        rw [H.ip_smul_left, CyclicComplex.chi_mul, CyclicComplex.chi_e]
        simp only [hjm, ite_false, ComplexOver.zero_mul, CyclicComplex.chi_zero]

/-- Backward map of the Classification Theorem: synthesize a K_n(I)-inner product from any (n+1)-tuple. -/
def ofClassicalTuple (H0 : ClassicalInnerProduct F (Peirce0 r M))
    (Hm : ∀ m : Fin n, ClassicalInnerProduct F (PeirceM r m M)) :
    CyclicInnerProduct F r M where
  ip x y := CyclicComplex.invDFT r (H0.ip (proj0 r x) (proj0 r y))
              (fun m => (Hm m).ip (projM r m x) (projM r m y))
  ip_add_left x y z := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_invDFT, CyclicComplex.chi0_add,
          CyclicComplex.chi0_invDFT, CyclicComplex.chi0_invDFT]
      have hproj : proj0 r (x + y) = proj0 r x + proj0 r y :=
        Peirce0.ext (CyclicModule.peirce0_add r x y)
      rw [hproj, H0.ip_add_left]
    · intro m
      rw [CyclicComplex.chi_invDFT, CyclicComplex.chi_add,
          CyclicComplex.chi_invDFT, CyclicComplex.chi_invDFT]
      have hproj : projM r m (x + y) = projM r m x + projM r m y :=
        PeirceM.ext (CyclicModule.peirce_add r m x y)
      rw [hproj, (Hm m).ip_add_left]
  ip_smul_left a x y := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_invDFT, CyclicComplex.chi0_mul, CyclicComplex.chi0_invDFT]
      have hproj : proj0 r (CyclicModule.smul a x) =
                   ComplexVecSpace.smul (CyclicComplex.chi0 a) (proj0 r x) :=
        Peirce0.ext (CyclicModule.peirce0_smul r a x)
      rw [hproj, H0.ip_smul_left]
    · intro m
      rw [CyclicComplex.chi_invDFT, CyclicComplex.chi_mul, CyclicComplex.chi_invDFT]
      have hproj : projM r m (CyclicModule.smul a x) =
                   ComplexVecSpace.smul (CyclicComplex.chi r m a) (projM r m x) :=
        PeirceM.ext (CyclicModule.peirce_smul r m a x)
      rw [hproj, (Hm m).ip_smul_left]
  ip_conj_symm x y := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_invDFT, CyclicComplex.chi0_star, CyclicComplex.chi0_invDFT, H0.ip_conj_symm]
    · intro m
      rw [CyclicComplex.chi_invDFT, CyclicComplex.chi_star, CyclicComplex.chi_invDFT, (Hm m).ip_conj_symm]
  ip_pos x := by
    refine ⟨?_, fun m => ?_⟩
    · rw [CyclicComplex.chi0_invDFT]; exact H0.ip_pos (proj0 r x)
    · rw [CyclicComplex.chi_invDFT]; exact (Hm m).ip_pos (projM r m x)
  ip_eq_zero_imp x hx := by
    have h0 : H0.ip (proj0 r x) (proj0 r x) = 0 := by
      have := congrArg CyclicComplex.chi0 hx
      rw [CyclicComplex.chi0_invDFT, CyclicComplex.chi0_zero] at this
      exact this
    have hm : ∀ m : Fin n, (Hm m).ip (projM r m x) (projM r m x) = 0 := by
      intro m
      have := congrArg (CyclicComplex.chi r m) hx
      rw [CyclicComplex.chi_invDFT, CyclicComplex.chi_zero] at this
      exact this
    have hx0 : CyclicModule.peirce0 r x = 0 := congrArg Peirce0.val (H0.ip_eq_zero_imp (proj0 r x) h0)
    have hxm : ∀ m : Fin n, CyclicModule.peirce r m x = 0 := fun m =>
      congrArg PeirceM.val ((Hm m).ip_eq_zero_imp (projM r m x) (hm m))
    rw [CyclicModule.peirce_decomp r x, hx0,
        FinSum.finSum_congr hxm, FinSum.finSum_zero, AddCommGrp.zero_add]

/-- Bijection (Round-trip 1): reconstructing from extracted classical inner products recovers H. -/
theorem classification_roundtrip_cyclic (H : CyclicInnerProduct F r M) (x y : M) :
    (ofClassicalTuple (toClassical0 H) (toClassicalM H)).ip x y = H.ip x y := by
  apply CyclicComplex.ext_by_chars r
  · unfold ofClassicalTuple toClassical0 proj0
    dsimp
    rw [CyclicComplex.chi0_invDFT, ← chi0_ip_eq H x y]
  · intro m
    unfold ofClassicalTuple toClassicalM projM
    dsimp
    rw [CyclicComplex.chi_invDFT, ← chi_ip_eq H m x y]

/-- Bijection (Round-trip 2a): extracting the 0-th classical inner product recovers H0. -/
theorem classification_roundtrip_classical0
    (H0 : ClassicalInnerProduct F (Peirce0 r M))
    (Hm : ∀ m : Fin n, ClassicalInnerProduct F (PeirceM r m M))
    (x y : Peirce0 r M) :
    (toClassical0 (ofClassicalTuple H0 Hm)).ip x y = H0.ip x y := by
  unfold toClassical0 ofClassicalTuple proj0
  dsimp
  rw [CyclicComplex.chi0_invDFT]
  have hx : (⟨CyclicModule.peirce0 r x.val, CyclicModule.peirce0_idem r x.val⟩ : Peirce0 r M) = x :=
    Peirce0.ext x.prop
  have hy : (⟨CyclicModule.peirce0 r y.val, CyclicModule.peirce0_idem r y.val⟩ : Peirce0 r M) = y :=
    Peirce0.ext y.prop
  rw [hx, hy]

/-- Bijection (Round-trip 2b): extracting the m-th classical inner product recovers Hm m. -/
theorem classification_roundtrip_classicalM
    (H0 : ClassicalInnerProduct F (Peirce0 r M))
    (Hm : ∀ m : Fin n, ClassicalInnerProduct F (PeirceM r m M))
    (m : Fin n) (x y : PeirceM r m M) :
    (toClassicalM (ofClassicalTuple H0 Hm) m).ip x y = (Hm m).ip x y := by
  unfold toClassicalM ofClassicalTuple projM
  dsimp
  rw [CyclicComplex.chi_invDFT]
  have hx : (⟨CyclicModule.peirce r m x.val, CyclicModule.peirce_idem r m x.val⟩ : PeirceM r m M) = x :=
    PeirceM.ext x.prop
  have hy : (⟨CyclicModule.peirce r m y.val, CyclicModule.peirce_idem r m y.val⟩ : PeirceM r m M) = y :=
    PeirceM.ext y.prop
  rw [hx, hy]

/-! ### Section 7: Fundamental Analytic and Geometric Theorems for All n >= 1 -/

/--
  K_n(I)-VALUED CAUCHY-SCHWARZ INEQUALITY (ALL n >= 1):
    <x, y> * <x, y>* <= <x, x> * <y, y>   in the spectral partial order on K_n(I).
-/
theorem cauchy_schwarz (H : CyclicInnerProduct F r M) (x y : M) :
    CyclicComplex.Le r (H.ip x y * CyclicComplex.star (H.ip x y)) (H.ip x x * H.ip y y) := by
  unfold CyclicComplex.Le CyclicComplex.IsPos
  constructor
  · rw [CyclicComplex.chi0_sub, CyclicComplex.chi0_mul, CyclicComplex.chi0_mul,
        CyclicComplex.chi0_star, ComplexOver.mul_conj_eq_ofReal_normSq]
    have h0 := (toClassical0 H).cauchy_schwarz (proj0 r x) (proj0 r y)
    have hxy : CyclicComplex.chi0 (H.ip x y) = (toClassical0 H).ip (proj0 r x) (proj0 r y) :=
      chi0_ip_eq H x y
    have hxx : CyclicComplex.chi0 (H.ip x x) = (toClassical0 H).ip (proj0 r x) (proj0 r x) :=
      chi0_ip_eq H x x
    have hyy : CyclicComplex.chi0 (H.ip y y) = (toClassical0 H).ip (proj0 r y) (proj0 r y) :=
      chi0_ip_eq H y y
    rw [hxy, hxx, hyy]
    have hpx := ((toClassical0 H).ip_pos (proj0 r x)).1
    have hpy := ((toClassical0 H).ip_pos (proj0 r y)).1
    constructor
    · show OrderedField.add
             (OrderedField.add (OrderedField.mul _ ((toClassical0 H).ip (proj0 r y) (proj0 r y)).im)
                               (OrderedField.mul ((toClassical0 H).ip (proj0 r x) (proj0 r x)).im _))
             (OrderedField.neg OrderedField.zero) = OrderedField.zero
      rw [hpx, hpy, OrderedField.mul_zero, OrderedField.zero_mul, OrderedField.zero_add,
          OrderedField.neg_zero, OrderedField.zero_add]
    · show OrderedField.le OrderedField.zero
             (OrderedField.add
               (OrderedField.sub (OrderedField.mul _ _) (OrderedField.mul ((toClassical0 H).ip (proj0 r x) (proj0 r x)).im
                                                                          ((toClassical0 H).ip (proj0 r y) (proj0 r y)).im))
               (OrderedField.neg (ComplexOver.normSq ((toClassical0 H).ip (proj0 r x) (proj0 r y)))))
      rw [hpx, hpy, OrderedField.zero_mul, OrderedField.sub_zero]
      exact OrderedField.le_iff_sub_nonneg.mp h0
  · intro m
    rw [CyclicComplex.chi_sub, CyclicComplex.chi_mul, CyclicComplex.chi_mul,
        CyclicComplex.chi_star, ComplexOver.mul_conj_eq_ofReal_normSq]
    have hm := (toClassicalM H m).cauchy_schwarz (projM r m x) (projM r m y)
    have hxy : CyclicComplex.chi r m (H.ip x y) = (toClassicalM H m).ip (projM r m x) (projM r m y) :=
      chi_ip_eq H m x y
    have hxx : CyclicComplex.chi r m (H.ip x x) = (toClassicalM H m).ip (projM r m x) (projM r m x) :=
      chi_ip_eq H m x x
    have hyy : CyclicComplex.chi r m (H.ip y y) = (toClassicalM H m).ip (projM r m y) (projM r m y) :=
      chi_ip_eq H m y y
    rw [hxy, hxx, hyy]
    have hpx := ((toClassicalM H m).ip_pos (projM r m x)).1
    have hpy := ((toClassicalM H m).ip_pos (projM r m y)).1
    constructor
    · show OrderedField.add
             (OrderedField.add (OrderedField.mul _ ((toClassicalM H m).ip (projM r m y) (projM r m y)).im)
                               (OrderedField.mul ((toClassicalM H m).ip (projM r m x) (projM r m x)).im _))
             (OrderedField.neg OrderedField.zero) = OrderedField.zero
      rw [hpx, hpy, OrderedField.mul_zero, OrderedField.zero_mul, OrderedField.zero_add,
          OrderedField.neg_zero, OrderedField.zero_add]
    · show OrderedField.le OrderedField.zero
             (OrderedField.add
               (OrderedField.sub (OrderedField.mul _ _) (OrderedField.mul ((toClassicalM H m).ip (projM r m x) (projM r m x)).im
                                                                          ((toClassicalM H m).ip (projM r m y) (projM r m y)).im))
               (OrderedField.neg (ComplexOver.normSq ((toClassicalM H m).ip (projM r m x) (projM r m y)))))
      rw [hpx, hpy, OrderedField.zero_mul, OrderedField.sub_zero]
      exact OrderedField.le_iff_sub_nonneg.mp hm

/--
  PARALLELOGRAM LAW (ALL n >= 1):
    <x + y, x + y> + <x - y, x - y> = (<x, x> + <x, x>) + (<y, y> + <y, y>).
-/
theorem parallelogram_law (H : CyclicInnerProduct F r M) (x y : M) :
    H.ip (x + y) (x + y) + H.ip (x + (-y)) (x + (-y)) =
    (H.ip x x + H.ip x x) + (H.ip y y + H.ip y y) := by
  rw [H.ip_add_left, ip_add_right, ip_add_right,
      H.ip_add_left, ip_add_right, ip_add_right,
      ip_neg_right, ip_neg_left, ip_neg_left, ip_neg_right]
  have hneg_neg : -(-H.ip y y) = H.ip y y := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_neg, CyclicComplex.chi0_neg, ComplexOver.neg_neg]
    · intro m; rw [CyclicComplex.chi_neg, CyclicComplex.chi_neg, ComplexOver.neg_neg]
  rw [hneg_neg]
  -- Cancel the cross terms <x, y>, -<x, y>, <y, x>, -<y, x>
  apply CyclicComplex.ext_by_chars r
  · simp only [CyclicComplex.chi0_add, CyclicComplex.chi0_neg]
    let a := CyclicComplex.chi0 (H.ip x x)
    let b := CyclicComplex.chi0 (H.ip x y)
    let c := CyclicComplex.chi0 (H.ip y x)
    let d := CyclicComplex.chi0 (H.ip y y)
    change ((a + b) + (c + d)) + ((a + -b) + (-c + d)) = (a + a) + (d + d)
    have h1 : (a + b) + (a + -b) = a + a := by
      rw [ComplexOver.add_assoc a b, ← ComplexOver.add_assoc b a (-b),
          ComplexOver.add_comm b a, ComplexOver.add_assoc a b (-b),
          ComplexOver.add_neg_cancel, ComplexOver.add_zero]
    have h2 : (c + d) + (-c + d) = d + d := by
      rw [ComplexOver.add_assoc c d, ← ComplexOver.add_assoc d (-c) d,
          ComplexOver.add_comm d (-c), ComplexOver.add_assoc (-c) d d,
          ← ComplexOver.add_assoc c (-c), ComplexOver.add_neg_cancel, ComplexOver.zero_add]
    calc
      ((a + b) + (c + d)) + ((a + -b) + (-c + d))
        = ((a + b) + (a + -b)) + ((c + d) + (-c + d)) := by
            rw [ComplexOver.add_assoc (a + b), ← ComplexOver.add_assoc (c + d) (a + -b),
                ComplexOver.add_comm (c + d) (a + -b), ComplexOver.add_assoc (a + -b),
                ← ComplexOver.add_assoc]
      _ = (a + a) + (d + d) := by rw [h1, h2]
  · intro m
    simp only [CyclicComplex.chi_add, CyclicComplex.chi_neg]
    let a := CyclicComplex.chi r m (H.ip x x)
    let b := CyclicComplex.chi r m (H.ip x y)
    let c := CyclicComplex.chi r m (H.ip y x)
    let d := CyclicComplex.chi r m (H.ip y y)
    change ((a + b) + (c + d)) + ((a + -b) + (-c + d)) = (a + a) + (d + d)
    have h1 : (a + b) + (a + -b) = a + a := by
      rw [ComplexOver.add_assoc a b, ← ComplexOver.add_assoc b a (-b),
          ComplexOver.add_comm b a, ComplexOver.add_assoc a b (-b),
          ComplexOver.add_neg_cancel, ComplexOver.add_zero]
    have h2 : (c + d) + (-c + d) = d + d := by
      rw [ComplexOver.add_assoc c d, ← ComplexOver.add_assoc d (-c) d,
          ComplexOver.add_comm d (-c), ComplexOver.add_assoc (-c) d d,
          ← ComplexOver.add_assoc c (-c), ComplexOver.add_neg_cancel, ComplexOver.zero_add]
    calc
      ((a + b) + (c + d)) + ((a + -b) + (-c + d))
        = ((a + b) + (a + -b)) + ((c + d) + (-c + d)) := by
            rw [ComplexOver.add_assoc (a + b), ← ComplexOver.add_assoc (c + d) (a + -b),
                ComplexOver.add_comm (c + d) (a + -b), ComplexOver.add_assoc (a + -b),
                ← ComplexOver.add_assoc]
      _ = (a + a) + (d + d) := by rw [h1, h2]

/--
  PYTHAGOREAN THEOREM (ALL n >= 1):
    <x, y> = 0  ==>  <x + y, x + y> = <x, x> + <y, y>.
-/
theorem pythagorean_theorem (H : CyclicInnerProduct F r M) {x y : M}
    (hortho : H.ip x y = 0) :
    H.ip (x + y) (x + y) = H.ip x x + H.ip y y := by
  have hyx : H.ip y x = 0 := by
    rw [H.ip_conj_symm, hortho, CyclicComplex.star_zero]
  rw [H.ip_add_left, ip_add_right, ip_add_right, hortho, hyx,
      CyclicComplex.add_zero, CyclicComplex.zero_add]

/--
  COMPLEX POLARIZATION IDENTITY (ALL n >= 1):
    4 <x, y> = <x + y, x + y> - <x - y, x - y>
               + i <x + i y, x + i y> - i <x - i y, x - i y>.
-/
theorem polarization_identity (H : CyclicInnerProduct F r M) (x y : M) :
    CyclicComplex.ofComplex (ComplexOver.ofReal (OrderedField.natCast (F := F) 4)) * H.ip x y =
    (H.ip (x + y) (x + y) - H.ip (x + (-y)) (x + (-y))) +
    (CyclicComplex.ofComplex ComplexOver.I *
       H.ip (x + CyclicModule.smul (CyclicComplex.ofComplex (n := n) (ComplexOver.I (F := F))) y)
            (x + CyclicModule.smul (CyclicComplex.ofComplex (n := n) (ComplexOver.I (F := F))) y) -
     CyclicComplex.ofComplex ComplexOver.I *
       H.ip (x + (-CyclicModule.smul (CyclicComplex.ofComplex (n := n) (ComplexOver.I (F := F))) y))
            (x + (-CyclicModule.smul (CyclicComplex.ofComplex (n := n) (ComplexOver.I (F := F))) y))) := by
  let ic : CyclicComplex F n := CyclicComplex.ofComplex ComplexOver.I
  have hstar_ic : CyclicComplex.star ic = -ic := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_star, CyclicComplex.chi0_neg, CyclicComplex.chi0_ofComplex]
      apply ComplexOver.ext
      · exact OrderedField.neg_zero.symm
      · rfl
    · intro m
      rw [CyclicComplex.chi_star, CyclicComplex.chi_neg, CyclicComplex.chi_ofComplex]
      apply ComplexOver.ext
      · exact OrderedField.neg_zero.symm
      · rfl
  have hic_sq : ic * ic = -1 := by
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_mul, CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_neg, CyclicComplex.chi0_one]
      apply ComplexOver.ext
      · show OrderedField.sub (OrderedField.mul OrderedField.zero OrderedField.zero)
               (OrderedField.mul OrderedField.one OrderedField.one) = OrderedField.neg OrderedField.one
        rw [OrderedField.zero_mul, OrderedField.one_mul, OrderedField.zero_sub]
      · show OrderedField.add (OrderedField.mul OrderedField.zero OrderedField.one)
               (OrderedField.mul OrderedField.one OrderedField.zero) = OrderedField.neg OrderedField.zero
        rw [OrderedField.zero_mul, OrderedField.mul_zero, OrderedField.zero_add, OrderedField.neg_zero]
    · intro m
      rw [CyclicComplex.chi_mul, CyclicComplex.chi_ofComplex, CyclicComplex.chi_neg, CyclicComplex.chi_one]
      apply ComplexOver.ext
      · show OrderedField.sub (OrderedField.mul OrderedField.zero OrderedField.zero)
               (OrderedField.mul OrderedField.one OrderedField.one) = OrderedField.neg OrderedField.one
        rw [OrderedField.zero_mul, OrderedField.one_mul, OrderedField.zero_sub]
      · show OrderedField.add (OrderedField.mul OrderedField.zero OrderedField.one)
               (OrderedField.mul OrderedField.one OrderedField.zero) = OrderedField.neg OrderedField.zero
        rw [OrderedField.zero_mul, OrderedField.mul_zero, OrderedField.zero_add, OrderedField.neg_zero]
  -- Simplify each difference: <u+v, u+v> - <u-v, u-v> = 2(<u,v> + <v,u>)
  have hdiff : ∀ u v : M,
      H.ip (u + v) (u + v) - H.ip (u + (-v)) (u + (-v)) =
      (H.ip u v + H.ip u v) + (H.ip v u + H.ip v u) := by
    intro u v
    rw [H.ip_add_left, ip_add_right, ip_add_right,
        H.ip_add_left, ip_add_right, ip_add_right,
        ip_neg_right, ip_neg_left, ip_neg_left, ip_neg_right]
    apply CyclicComplex.ext_by_chars r
    · simp only [CyclicComplex.chi0_sub, CyclicComplex.chi0_add, CyclicComplex.chi0_neg]
      let a := CyclicComplex.chi0 (H.ip u u)
      let b := CyclicComplex.chi0 (H.ip u v)
      let c := CyclicComplex.chi0 (H.ip v u)
      let d := CyclicComplex.chi0 (H.ip v v)
      change ((a + b) + (c + d)) + -((a + -b) + (-c + -(-d))) = (b + b) + (c + c)
      rw [ComplexOver.neg_neg, ComplexOver.neg_add, ComplexOver.neg_add, ComplexOver.neg_add,
          ComplexOver.neg_neg, ComplexOver.neg_neg]
      have h1 : (a + b) + (-a + b) = b + b := by
        rw [ComplexOver.add_assoc a b, ← ComplexOver.add_assoc b (-a) b,
            ComplexOver.add_comm b (-a), ComplexOver.add_assoc (-a) b b,
            ← ComplexOver.add_assoc a (-a), ComplexOver.add_neg_cancel, ComplexOver.zero_add]
      have h2 : (c + d) + (c + -d) = c + c := by
        rw [ComplexOver.add_assoc c d, ← ComplexOver.add_assoc d c (-d),
            ComplexOver.add_comm d c, ComplexOver.add_assoc c d (-d),
            ComplexOver.add_neg_cancel, ComplexOver.add_zero]
      calc
        ((a + b) + (c + d)) + ((-a + b) + (c + -d))
          = ((a + b) + (-a + b)) + ((c + d) + (c + -d)) := by
              rw [ComplexOver.add_assoc (a + b), ← ComplexOver.add_assoc (c + d) (-a + b),
                  ComplexOver.add_comm (c + d) (-a + b), ComplexOver.add_assoc (-a + b),
                  ← ComplexOver.add_assoc]
        _ = (b + b) + (c + c) := by rw [h1, h2]
    · intro m
      simp only [CyclicComplex.chi_sub, CyclicComplex.chi_add, CyclicComplex.chi_neg]
      let a := CyclicComplex.chi r m (H.ip u u)
      let b := CyclicComplex.chi r m (H.ip u v)
      let c := CyclicComplex.chi r m (H.ip v u)
      let d := CyclicComplex.chi r m (H.ip v v)
      change ((a + b) + (c + d)) + -((a + -b) + (-c + -(-d))) = (b + b) + (c + c)
      rw [ComplexOver.neg_neg, ComplexOver.neg_add, ComplexOver.neg_add, ComplexOver.neg_add,
          ComplexOver.neg_neg, ComplexOver.neg_neg]
      have h1 : (a + b) + (-a + b) = b + b := by
        rw [ComplexOver.add_assoc a b, ← ComplexOver.add_assoc b (-a) b,
            ComplexOver.add_comm b (-a), ComplexOver.add_assoc (-a) b b,
            ← ComplexOver.add_assoc a (-a), ComplexOver.add_neg_cancel, ComplexOver.zero_add]
      have h2 : (c + d) + (c + -d) = c + c := by
        rw [ComplexOver.add_assoc c d, ← ComplexOver.add_assoc d c (-d),
            ComplexOver.add_comm d c, ComplexOver.add_assoc c d (-d),
            ComplexOver.add_neg_cancel, ComplexOver.add_zero]
      calc
        ((a + b) + (c + d)) + ((-a + b) + (c + -d))
          = ((a + b) + (-a + b)) + ((c + d) + (c + -d)) := by
              rw [ComplexOver.add_assoc (a + b), ← ComplexOver.add_assoc (c + d) (-a + b),
                  ComplexOver.add_comm (c + d) (-a + b), ComplexOver.add_assoc (-a + b),
                  ← ComplexOver.add_assoc]
        _ = (b + b) + (c + c) := by rw [h1, h2]
  -- Factor ic out of the second difference
  have hfac :
      ic * H.ip (x + CyclicModule.smul ic y) (x + CyclicModule.smul ic y) -
      ic * H.ip (x + (-CyclicModule.smul ic y)) (x + (-CyclicModule.smul ic y)) =
      ic * (H.ip (x + CyclicModule.smul ic y) (x + CyclicModule.smul ic y) -
            H.ip (x + (-CyclicModule.smul ic y)) (x + (-CyclicModule.smul ic y))) := by
    change _ + -(ic * _) = ic * (_ + -_)
    rw [CyclicComplex.left_distrib_of_root r, CyclicComplex.mul_neg_of_root r]
  change CyclicComplex.ofComplex (ComplexOver.ofReal (OrderedField.natCast (F := F) 4)) * H.ip x y =
         (H.ip (x + y) (x + y) - H.ip (x + (-y)) (x + (-y))) +
         (ic * H.ip (x + CyclicModule.smul ic y) (x + CyclicModule.smul ic y) -
          ic * H.ip (x + (-CyclicModule.smul ic y)) (x + (-CyclicModule.smul ic y)))
  rw [hfac, hdiff x y, hdiff x (CyclicModule.smul ic y)]
  rw [ip_smul_right, H.ip_smul_left, hstar_ic]
  -- Now ic * ((-ic * <x, y> + -ic * <x, y>) + (ic * <y, x> + ic * <y, x>))
  -- = (<x, y> + <x, y>) + (-(<y, x> + <y, x>))
  have h2nd :
      ic * ((-ic * H.ip x y + -ic * H.ip x y) + (ic * H.ip y x + ic * H.ip y x)) =
      (H.ip x y + H.ip x y) + -(H.ip y x + H.ip y x) := by
    rw [CyclicComplex.left_distrib_of_root r, CyclicComplex.left_distrib_of_root r,
        CyclicComplex.left_distrib_of_root r]
    rw [CyclicComplex.neg_mul_of_root r ic, CyclicComplex.mul_neg_of_root r ic,
        ← CyclicComplex.mul_assoc_of_root r ic ic, hic_sq,
        CyclicComplex.neg_mul_of_root r, CyclicComplex.one_mul_of_root r]
    have hnn : ∀ z : CyclicComplex F n, -(-z) = z := by
      intro z; apply CyclicComplex.ext_by_chars r
      · rw [CyclicComplex.chi0_neg, CyclicComplex.chi0_neg, ComplexOver.neg_neg]
      · intro m; rw [CyclicComplex.chi_neg, CyclicComplex.chi_neg, ComplexOver.neg_neg]
    have hneg_add : ∀ a b : CyclicComplex F n, -(a + b) = (-a) + (-b) := by
      intro a b; apply CyclicComplex.ext_by_chars r
      · rw [CyclicComplex.chi0_neg, CyclicComplex.chi0_add, CyclicComplex.chi0_add,
            CyclicComplex.chi0_neg, CyclicComplex.chi0_neg, ComplexOver.neg_add]
      · intro m; rw [CyclicComplex.chi_neg, CyclicComplex.chi_add, CyclicComplex.chi_add,
            CyclicComplex.chi_neg, CyclicComplex.chi_neg, ComplexOver.neg_add]
    rw [hneg_add, hnn, ← CyclicComplex.mul_assoc_of_root r ic ic, hic_sq,
        CyclicComplex.neg_mul_of_root r, CyclicComplex.one_mul_of_root r]
  rw [h2nd]
  -- Finally, 4 * z = (z + z) + (z + z)
  have h4 : CyclicComplex.ofComplex (ComplexOver.ofReal (OrderedField.natCast (F := F) 4)) * H.ip x y =
            (H.ip x y + H.ip x y) + (H.ip x y + H.ip x y) := by
    apply CyclicComplex.ext_by_chars r
    · simp only [CyclicComplex.chi0_mul, CyclicComplex.chi0_ofComplex, CyclicComplex.chi0_add]
      show ComplexOver.ofReal (OrderedField.add (OrderedField.add (OrderedField.add (OrderedField.add OrderedField.zero OrderedField.one) OrderedField.one) OrderedField.one) OrderedField.one) * _ = _
      rw [OrderedField.zero_add, ComplexOver.ofReal_add, ComplexOver.ofReal_add, ComplexOver.ofReal_add]
      rw [ComplexOver.right_distrib, ComplexOver.right_distrib, ComplexOver.right_distrib]
      have h1 : ComplexOver.ofReal (OrderedField.one : F) * CyclicComplex.chi0 (H.ip x y) =
                CyclicComplex.chi0 (H.ip x y) := ComplexOver.one_mul _
      rw [h1, ComplexOver.add_assoc]
    · intro m
      simp only [CyclicComplex.chi_mul, CyclicComplex.chi_ofComplex, CyclicComplex.chi_add]
      show ComplexOver.ofReal (OrderedField.add (OrderedField.add (OrderedField.add (OrderedField.add OrderedField.zero OrderedField.one) OrderedField.one) OrderedField.one) OrderedField.one) * _ = _
      rw [OrderedField.zero_add, ComplexOver.ofReal_add, ComplexOver.ofReal_add, ComplexOver.ofReal_add]
      rw [ComplexOver.right_distrib, ComplexOver.right_distrib, ComplexOver.right_distrib]
      have h1 : ComplexOver.ofReal (OrderedField.one : F) * CyclicComplex.chi r m (H.ip x y) =
                CyclicComplex.chi r m (H.ip x y) := ComplexOver.one_mul _
      rw [h1, ComplexOver.add_assoc]
  rw [h4]
  let p := H.ip x y + H.ip x y
  let q := H.ip y x + H.ip y x
  change p + p = (p + q) + (p + (-q))
  rw [CyclicComplex.add_assoc p q, ← CyclicComplex.add_assoc q p (-q),
      CyclicComplex.add_comm q p, CyclicComplex.add_assoc p q (-q),
      CyclicComplex.add_neg_cancel, CyclicComplex.add_zero, ← CyclicComplex.add_assoc]

/--
  BESSEL'S INEQUALITY (ALL n >= 1):
    For any finite orthonormal family u : Fin k -> M (<u_i, u_j> = delta_{ij} * 1),
      sum_{j=0}^{k-1} <x, u_j> <x, u_j>* <= <x, x>   in K_n(I)_+.
-/
theorem bessel_inequality (H : CyclicInnerProduct F r M) {k : Nat} (u : Fin k → M)
    (horth : ∀ i j : Fin k, H.ip (u i) (u j) = if i = j then 1 else 0) (x : M) :
    CyclicComplex.Le r (finSum k (fun j : Fin k => H.ip x (u j) * CyclicComplex.star (H.ip x (u j)))) (H.ip x x) := by
  let proj : M := finSum k (fun j : Fin k => CyclicModule.smul (H.ip x (u j)) (u j))
  let S : CyclicComplex F n := finSum k (fun j : Fin k => H.ip x (u j) * CyclicComplex.star (H.ip x (u j)))
  have h1 : H.ip x proj = S := by
    dsimp [proj, S]
    rw [ip_finSum_right]
    apply FinSum.finSum_congr; intro j
    rw [ip_smul_right, CyclicComplex.mul_comm_of_root r]
  have h2 : H.ip proj x = S := by
    rw [H.ip_conj_symm, h1]
    dsimp [S]
    apply CyclicComplex.ext_by_chars r
    · rw [CyclicComplex.chi0_star, CyclicComplex.chi0_finSum, FinSum.conj_finSum]
      apply FinSum.finSum_congr; intro j
      rw [CyclicComplex.chi0_mul, CyclicComplex.chi0_star, ComplexOver.conj_mul,
          ComplexOver.conj_conj, ComplexOver.mul_comm]
    · intro m
      rw [CyclicComplex.chi_star, CyclicComplex.chi_finSum, FinSum.conj_finSum]
      apply FinSum.finSum_congr; intro j
      rw [CyclicComplex.chi_mul, CyclicComplex.chi_star, ComplexOver.conj_mul,
          ComplexOver.conj_conj, ComplexOver.mul_comm]
  have h3 : H.ip proj proj = S := by
    dsimp [proj, S]
    rw [ip_finSum_left]
    apply FinSum.finSum_congr; intro i
    rw [ip_finSum_right]
    have hpt : ∀ j : Fin k,
        H.ip (CyclicModule.smul (H.ip x (u i)) (u i)) (CyclicModule.smul (H.ip x (u j)) (u j)) =
        if j = i then H.ip x (u i) * CyclicComplex.star (H.ip x (u i)) else 0 := by
      intro j
      rw [H.ip_smul_left, ip_smul_right, horth i j]
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, CyclicComplex.mul_one_of_root r]
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, hij, ite_false, CyclicComplex.mul_zero_of_root r]
    rw [FinSum.finSum_congr hpt, FinSum.finSum_single]
  have hpos := H.ip_pos (x + (-proj))
  have hexpand : H.ip (x + (-proj)) (x + (-proj)) = H.ip x x - S := by
    rw [H.ip_add_left, ip_add_right, ip_add_right, ip_neg_right, ip_neg_left, ip_neg_left, ip_neg_right,
        h1, h2, h3]
    apply CyclicComplex.ext_by_chars r
    · simp only [CyclicComplex.chi0_add, CyclicComplex.chi0_neg, CyclicComplex.chi0_sub]
      rw [ComplexOver.neg_neg, ComplexOver.neg_add_cancel, ComplexOver.add_zero]
      rfl
    · intro m
      simp only [CyclicComplex.chi_add, CyclicComplex.chi_neg, CyclicComplex.chi_sub]
      rw [ComplexOver.neg_neg, ComplexOver.neg_add_cancel, ComplexOver.add_zero]
      rfl
  rw [hexpand] at hpos
  exact hpos

end CyclicInnerProduct

/-! ### Section 8: Canonical Sesquilinear Extension V -> V_n(I) -/

/--
  The n-cyclic refined neutrosophic extension V_n(I) = { v_0 + sum_{k=1}^n v_k I_k | v_k in V }
  of any classical complex vector space V (with index 0 representing I_n).
-/
structure CyclicVec (F : Type u) (n : Nat) (V : Type v) where
  v0 : V
  vk : Fin n → V

namespace CyclicVec

variable {F : Type u} [OrderedField F] {n : Nat} {V : Type v} [ComplexVecSpace F V]

omit [OrderedField F] [ComplexVecSpace F V] in
@[ext] theorem ext {x y : CyclicVec F n V}
    (h0 : x.v0 = y.v0) (hk : ∀ k : Fin n, x.vk k = y.vk k) : x = y := by
  cases x; cases y; cases h0; congr; funext k; exact hk k

def zero : CyclicVec F n V := ⟨0, fun _ => 0⟩
def add (x y : CyclicVec F n V) : CyclicVec F n V := ⟨x.v0 + y.v0, fun k => x.vk k + y.vk k⟩
def neg (x : CyclicVec F n V) : CyclicVec F n V := ⟨-x.v0, fun k => -x.vk k⟩

def smul (a : CyclicComplex F n) (x : CyclicVec F n V) : CyclicVec F n V :=
  ⟨ComplexVecSpace.smul a.a0 x.v0, fun k =>
    ComplexVecSpace.smul a.a0 (x.vk k) + ComplexVecSpace.smul (a.coeff k) x.v0 +
    finSum n (fun j : Fin n =>
      ComplexVecSpace.smul (a.coeff j)
        (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))⟩

instance : Zero (CyclicVec F n V) := ⟨zero⟩
instance : Add (CyclicVec F n V) := ⟨add⟩
instance : Neg (CyclicVec F n V) := ⟨neg⟩

instance : AddCommGrp (CyclicVec F n V) where
  add_comm _ _ := ext (AddCommGrp.add_comm _ _) (fun _ => AddCommGrp.add_comm _ _)
  add_assoc _ _ _ := ext (AddCommGrp.add_assoc _ _ _) (fun _ => AddCommGrp.add_assoc _ _ _)
  zero_add _ := ext (AddCommGrp.zero_add _) (fun _ => AddCommGrp.zero_add _)
  add_neg_cancel _ := ext (AddCommGrp.add_neg_cancel _) (fun _ => AddCommGrp.add_neg_cancel _)

-- Helper lemmas for ComplexVecSpace
private theorem cvs_add_zero (x : V) : x + 0 = x := by
  rw [AddCommGrp.add_comm, AddCommGrp.zero_add]

private theorem cvs_zero_smul (x : V) : ComplexVecSpace.smul (0 : ComplexOver F) x = 0 := by
  have h : ComplexVecSpace.smul (0 : ComplexOver F) x + ComplexVecSpace.smul (0 : ComplexOver F) x =
           ComplexVecSpace.smul (0 : ComplexOver F) x + 0 := by
    rw [← ComplexVecSpace.add_smul, ComplexOver.zero_add, cvs_add_zero]
  have h1 := congrArg (fun t => (-ComplexVecSpace.smul (0 : ComplexOver F) x) + t) h
  rw [← AddCommGrp.add_assoc, ← AddCommGrp.add_assoc, AddCommGrp.add_comm (-_) _,
      AddCommGrp.add_neg_cancel, AddCommGrp.zero_add, AddCommGrp.zero_add] at h1
  exact h1

private theorem cvs_smul_zero (c : ComplexOver F) : ComplexVecSpace.smul c (0 : V) = 0 := by
  have h : ComplexVecSpace.smul c (0 : V) + ComplexVecSpace.smul c (0 : V) =
           ComplexVecSpace.smul c (0 : V) + 0 := by
    rw [← ComplexVecSpace.smul_add, AddCommGrp.zero_add, cvs_add_zero]
  have h1 := congrArg (fun t => (-ComplexVecSpace.smul c (0 : V)) + t) h
  rw [← AddCommGrp.add_assoc, ← AddCommGrp.add_assoc, AddCommGrp.add_comm (-_) _,
      AddCommGrp.add_neg_cancel, AddCommGrp.zero_add, AddCommGrp.zero_add] at h1
  exact h1

private theorem cvs_smul_finSum {k : Nat} (c : ComplexOver F) (f : Fin k → V) :
    ComplexVecSpace.smul c (finSum k f) = finSum k (fun i => ComplexVecSpace.smul c (f i)) := by
  induction k with
  | zero => exact cvs_smul_zero c
  | succ m ih =>
    change ComplexVecSpace.smul c (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) =
           finSum m (fun i => ComplexVecSpace.smul c (f i.castSucc)) + ComplexVecSpace.smul c (f ⟨m, Nat.lt_succ_self m⟩)
    rw [ComplexVecSpace.smul_add, ih]

private theorem cvs_finSum_smul {k : Nat} (f : Fin k → ComplexOver F) (x : V) :
    ComplexVecSpace.smul (finSum k f) x = finSum k (fun i => ComplexVecSpace.smul (f i) x) := by
  induction k with
  | zero => exact cvs_zero_smul x
  | succ m ih =>
    change ComplexVecSpace.smul (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) x =
           finSum m (fun i => ComplexVecSpace.smul (f i.castSucc) x) + ComplexVecSpace.smul (f ⟨m, Nat.lt_succ_self m⟩) x
    rw [ComplexVecSpace.add_smul, ih]

/-- Vector Fourier characters vChi0 and vChi on V_n(I). -/
def vChi0 (v : CyclicVec F n V) : V := v.v0

def vChi (r : PrimRootOfUnity F n) (m : Fin n) (v : CyclicVec F n V) : V :=
  v.v0 + finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (v.vk k))

theorem vChi0_add (x y : CyclicVec F n V) : vChi0 (x + y) = vChi0 x + vChi0 y := rfl

theorem vChi_add (r : PrimRootOfUnity F n) (m : Fin n) (x y : CyclicVec F n V) :
    vChi r m (x + y) = vChi r m x + vChi r m y := by
  unfold vChi
  change (x.v0 + y.v0) + finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (x.vk k + y.vk k)) =
         (x.v0 + finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (x.vk k))) +
         (y.v0 + finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (y.vk k)))
  rw [FinSum.finSum_congr (fun k => ComplexVecSpace.smul_add _ (x.vk k) (y.vk k)), FinSum.finSum_add]
  rw [AddCommGrp.add_assoc, ← AddCommGrp.add_assoc y.v0, AddCommGrp.add_comm y.v0 (finSum n _),
      AddCommGrp.add_assoc, ← AddCommGrp.add_assoc]

theorem vChi0_smul (a : CyclicComplex F n) (x : CyclicVec F n V) :
    vChi0 (smul a x) = ComplexVecSpace.smul (CyclicComplex.chi0 a) (vChi0 x) := rfl

theorem vChi_smul (r : PrimRootOfUnity F n) (m : Fin n) (a : CyclicComplex F n) (x : CyclicVec F n V) :
    vChi r m (smul a x) = ComplexVecSpace.smul (CyclicComplex.chi r m a) (vChi r m x) := by
  unfold vChi smul CyclicComplex.chi
  dsimp
  let Sa := finSum n (fun k : Fin n => a.coeff k * ComplexOver.pow r.ω (m.val * k.val))
  let Sx := finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (x.vk k))
  have hrhs : ComplexVecSpace.smul (a.a0 + Sa) (x.v0 + Sx) =
              ComplexVecSpace.smul a.a0 x.v0 +
              (ComplexVecSpace.smul a.a0 Sx + ComplexVecSpace.smul Sa x.v0 + ComplexVecSpace.smul Sa Sx) := by
    rw [ComplexVecSpace.smul_add, ComplexVecSpace.add_smul, ComplexVecSpace.add_smul,
        AddCommGrp.add_assoc, AddCommGrp.add_assoc]
    congr 1
    rw [← AddCommGrp.add_assoc (ComplexVecSpace.smul a.a0 Sx),
        AddCommGrp.add_comm (ComplexVecSpace.smul a.a0 Sx) (ComplexVecSpace.smul Sa x.v0),
        AddCommGrp.add_assoc, AddCommGrp.add_comm (ComplexVecSpace.smul Sa x.v0)]
  rw [hrhs]
  congr 1
  rw [FinSum.finSum_congr (fun k => by
        rw [ComplexVecSpace.smul_add, ComplexVecSpace.smul_add]),
      FinSum.finSum_add, FinSum.finSum_add]
  have ht1 : finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val))
      (ComplexVecSpace.smul a.a0 (x.vk k))) = ComplexVecSpace.smul a.a0 Sx := by
    rw [cvs_smul_finSum]
    apply FinSum.finSum_congr; intro k
    rw [← ComplexVecSpace.mul_smul, ← ComplexVecSpace.mul_smul, ComplexOver.mul_comm]
  have ht2 : finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val))
      (ComplexVecSpace.smul (a.coeff k) x.v0)) = ComplexVecSpace.smul Sa x.v0 := by
    dsimp [Sa]
    rw [cvs_finSum_smul]
    apply FinSum.finSum_congr; intro k
    rw [← ComplexVecSpace.mul_smul, ComplexOver.mul_comm]
  have ht3 : finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val))
      (finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j)
        (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)))) =
      ComplexVecSpace.smul Sa Sx := by
    rw [FinSum.finSum_congr (fun k => cvs_smul_finSum _ _), FinSum.finSum_swap]
    dsimp [Sa]
    rw [cvs_finSum_smul]
    apply FinSum.finSum_congr; intro j
    dsimp [Sx]
    rw [cvs_smul_finSum]
    let σ : Fin n → Fin n := fun l => ⟨(l.val + j.val) % n, Nat.mod_lt _ r.hn⟩
    let σ_inv : Fin n → Fin n := fun k => ⟨(k.val + n - j.val) % n, Nat.mod_lt _ r.hn⟩
    have hleft : ∀ l : Fin n, σ_inv (σ l) = l := by
      intro l; apply Fin.ext; dsimp [σ, σ_inv]
      have hl := l.isLt; have hj := j.isLt
      by_cases hlt : l.val + j.val < n
      · rw [Nat.mod_eq_of_lt hlt]
        have : l.val + j.val + n - j.val = l.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
      · have hmod : (l.val + j.val) % n = l.val + j.val - n := by
          have heq : l.val + j.val = (l.val + j.val - n) + n := by omega
          have hlt2 : l.val + j.val - n < n := by omega
          conv => lhs; rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have : l.val + j.val - n + n - j.val = l.val := by omega
        rw [this, Nat.mod_eq_of_lt hl]
    have hright : ∀ k : Fin n, σ (σ_inv k) = k := by
      intro k; apply Fin.ext; dsimp [σ, σ_inv]
      have hk := k.isLt; have hj := j.isLt
      by_cases hle : j.val ≤ k.val
      · have hmod : (k.val + n - j.val) % n = k.val - j.val := by
          have heq : k.val + n - j.val = (k.val - j.val) + n := by omega
          have hlt2 : k.val - j.val < n := by omega
          conv => lhs; rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        have : k.val - j.val + j.val = k.val := by omega
        rw [this, Nat.mod_eq_of_lt hk]
      · have hmod : (k.val + n - j.val) % n = k.val + n - j.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : k.val + n - j.val + j.val = k.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    rw [← FinSum.finSum_bijective σ σ_inv hleft hright]
    apply FinSum.finSum_congr; intro l
    have hidx : (⟨((σ l).val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (σ l).isLt)⟩ : Fin n) = l :=
      hleft l
    rw [hidx, ← ComplexVecSpace.mul_smul, ← ComplexVecSpace.mul_smul]
    congr 1
    have hpow : ComplexOver.pow r.ω (m.val * (σ l).val) =
                ComplexOver.pow r.ω (m.val * j.val) * ComplexOver.pow r.ω (m.val * l.val) := by
      rw [← ComplexOver.pow_add, ← Nat.mul_add, ← r.pow_mod (m.val * (σ l).val), ← r.pow_mod (m.val * (j.val + l.val))]
      congr 1
      dsimp [σ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_comm l.val j.val]
    rw [hpow, ComplexOver.mul_comm (ComplexOver.pow r.ω (m.val * j.val) * ComplexOver.pow r.ω (m.val * l.val)) (a.coeff j),
        ← ComplexOver.mul_assoc]
  rw [ht1, ht2, ht3]

/--
  Explicit closed-form sesquilinear extension of a classical complex inner product H on V
  to V_n(I), written directly in the basis {1, I_1, ..., I_n} without DFT.
-/
def extIP (H : ClassicalInnerProduct F V) (v w : CyclicVec F n V) : CyclicComplex F n :=
  ⟨H.ip v.v0 w.v0, fun k =>
    H.ip (v.vk k) w.v0 +
    H.ip v.v0 (w.vk ⟨(n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) +
    finSum n (fun j : Fin n =>
      H.ip (v.vk j) (w.vk ⟨(j.val + n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))⟩

theorem chi0_extIP (H : ClassicalInnerProduct F V) (v w : CyclicVec F n V) :
    CyclicComplex.chi0 (extIP H v w) = H.ip (vChi0 v) (vChi0 w) := rfl

private theorem cip_finSum_left (H : ClassicalInnerProduct F V) {k : Nat} (f : Fin k → V) (y : V) :
    H.ip (finSum k f) y = finSum k (fun i => H.ip (f i) y) := by
  induction k with
  | zero =>
    unfold finSum
    rw [H.ip_conj_symm, H.ip_zero_right, ComplexOver.conj_zero]
  | succ m ih =>
    change H.ip (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) y =
           finSum m (fun i => H.ip (f i.castSucc) y) + H.ip (f ⟨m, Nat.lt_succ_self m⟩) y
    rw [H.ip_add_left, ih]

private theorem cip_finSum_right (H : ClassicalInnerProduct F V) {k : Nat} (x : V) (f : Fin k → V) :
    H.ip x (finSum k f) = finSum k (fun i => H.ip x (f i)) := by
  induction k with
  | zero => exact H.ip_zero_right x
  | succ m ih =>
    change H.ip x (finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩) =
           finSum m (fun i => H.ip x (f i.castSucc)) + H.ip x (f ⟨m, Nat.lt_succ_self m⟩)
    rw [H.ip_add_right, ih]

/--
  EXACT FOURIER FACTORIZATION OF THE EXPLICIT SESQUILINEAR EXTENSION:
    chi_m(extIP H v w) = H.ip (vChi_m v) (vChi_m w)   for every m = 0, ..., n-1.
-/
theorem chi_extIP (r : PrimRootOfUnity F n) (H : ClassicalInnerProduct F V)
    (m : Fin n) (v w : CyclicVec F n V) :
    CyclicComplex.chi r m (extIP H v w) = H.ip (vChi r m v) (vChi r m w) := by
  unfold CyclicComplex.chi extIP vChi
  dsimp
  let Sv := finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (v.vk k))
  let Sw := finSum n (fun k : Fin n => ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * k.val)) (w.vk k))
  have hrhs : H.ip (v.v0 + Sv) (w.v0 + Sw) =
              H.ip v.v0 w.v0 + (H.ip Sv w.v0 + H.ip v.v0 Sw + H.ip Sv Sw) := by
    rw [H.ip_add_left, H.ip_add_right, H.ip_add_right, ComplexOver.add_assoc, ComplexOver.add_assoc]
    congr 1
    rw [← ComplexOver.add_assoc (H.ip v.v0 Sw), ComplexOver.add_comm (H.ip v.v0 Sw) (H.ip Sv w.v0),
        ComplexOver.add_assoc]
  rw [hrhs]
  congr 1
  rw [FinSum.finSum_congr (fun k => by rw [ComplexOver.right_distrib, ComplexOver.right_distrib]),
      FinSum.finSum_add, FinSum.finSum_add]
  have ht1 : finSum n (fun k : Fin n => H.ip (v.vk k) w.v0 * ComplexOver.pow r.ω (m.val * k.val)) = H.ip Sv w.v0 := by
    dsimp [Sv]
    rw [cip_finSum_left]
    apply FinSum.finSum_congr; intro k
    rw [H.ip_smul_left, ComplexOver.mul_comm]
  have ht2 : finSum n (fun k : Fin n =>
      H.ip v.v0 (w.vk ⟨(n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) *
      ComplexOver.pow r.ω (m.val * k.val)) = H.ip v.v0 Sw := by
    dsimp [Sw]
    rw [cip_finSum_right]
    let σ : Fin n → Fin n := fun k => ⟨(n - k.val) % n, Nat.mod_lt _ r.hn⟩
    have hinv : ∀ i : Fin n, σ (σ i) = i := by
      intro i; apply Fin.ext; dsimp [σ]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0]; simp
      · have h1 : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n - (n - i.val) = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt hi]
    rw [← FinSum.finSum_bijective σ σ hinv hinv (fun l => H.ip v.v0 (ComplexVecSpace.smul (ComplexOver.pow r.ω (m.val * l.val)) (w.vk l)))]
    apply FinSum.finSum_congr; intro k
    rw [H.ip_smul_right, ComplexOver.mul_comm, r.conj_pow_eq_pow_neg]
    congr 1
    rw [← r.pow_mod (m.val * k.val)]
    have hsum : (m.val * k.val + m.val * (σ k).val) % n = 0 := by
      rw [← Nat.mul_add, Nat.mul_mod]
      dsimp [σ]
      have hk := k.isLt
      have h1 : (k.val + (n - k.val) % n) % n = 0 := by
        by_cases h0 : k.val = 0
        · rw [h0]; simp
        · have hsub : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          have : k.val + (n - k.val) = n := by omega
          rw [this, Nat.mod_self]
      rw [h1, Nat.mul_zero, Nat.zero_mod]
    have hmod : (m.val * k.val) % n = (n - (m.val * (σ k).val) % n) % n := by
      have ha := Nat.mod_lt (m.val * k.val) r.hn
      have hb := Nat.mod_lt (m.val * (σ k).val) r.hn
      have h2 : ((m.val * k.val) % n + (m.val * (σ k).val) % n) % n = 0 := by rw [← Nat.add_mod]; exact hsum
      by_cases hb0 : (m.val * (σ k).val) % n = 0
      · rw [hb0, Nat.sub_zero, Nat.mod_self]
        rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt ha] at h2
        exact h2
      · have hlt : n - (m.val * (σ k).val) % n < n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        rcases Nat.dvd_of_mod_eq_zero h2 with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' =>
          cases q' with
          | zero => rw [Nat.mul_one] at hq; omega
          | succ q'' =>
            have : n * (q'' + 1 + 1) = n * q'' + n + n := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            omega
    rw [hmod]
  have ht3 : finSum n (fun k : Fin n =>
      finSum n (fun j : Fin n =>
        H.ip (v.vk j) (w.vk ⟨(j.val + n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) *
      ComplexOver.pow r.ω (m.val * k.val)) = H.ip Sv Sw := by
    rw [FinSum.finSum_congr (fun k => FinSum.finSum_mul_right _ _), FinSum.finSum_swap]
    dsimp [Sv, Sw]
    rw [cip_finSum_left]
    apply FinSum.finSum_congr; intro j
    rw [cip_finSum_right]
    let σ : Fin n → Fin n := fun l => ⟨(j.val + n - l.val) % n, Nat.mod_lt _ r.hn⟩
    have hinv : ∀ l : Fin n, σ (σ l) = l := by
      intro l; apply Fin.ext; dsimp [σ]
      have hl := l.isLt; have hj := j.isLt
      by_cases hle : l.val ≤ j.val
      · have h1 : (j.val + n - l.val) % n = j.val - l.val := by
          have heq : j.val + n - l.val = (j.val - l.val) + n := by omega
          conv => lhs; rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : j.val + n - (j.val - l.val) = l.val + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
      · have h1 : (j.val + n - l.val) % n = j.val + n - l.val := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : j.val + n - (j.val + n - l.val) = l.val := by omega
        rw [h2, Nat.mod_eq_of_lt hl]
    rw [← FinSum.finSum_bijective σ σ hinv hinv]
    apply FinSum.finSum_congr; intro l
    have hidx : (⟨(j.val + n - (σ l).val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (σ l).isLt)⟩ : Fin n) = l :=
      hinv l
    rw [hidx, H.ip_smul_left, H.ip_smul_right, r.conj_pow_eq_pow_neg]
    rw [← ComplexOver.mul_assoc, ComplexOver.mul_comm (ComplexOver.pow r.ω (m.val * j.val)) _,
        ComplexOver.mul_comm (H.ip (v.vk j) (w.vk l)) _]
    congr 1
    rw [← ComplexOver.pow_add, ← r.pow_mod (m.val * (σ l).val),
        ← r.pow_mod ((n - (m.val * l.val) % n) % n + m.val * j.val)]
    congr 1
    -- Show (m * ((j + n - l) % n)) % n = ((n - (m * l) % n) % n + m * j) % n
    have hsum1 : (m.val * l.val + m.val * (σ l).val) % n = (m.val * j.val) % n := by
      rw [← Nat.mul_add]
      dsimp [σ]
      have hl := l.isLt; have hj := j.isLt
      have h1 : (l.val + (j.val + n - l.val) % n) % n = j.val % n := by
        by_cases hle : l.val ≤ j.val
        · have hm1 : (j.val + n - l.val) % n = j.val - l.val := by
            have heq : j.val + n - l.val = (j.val - l.val) + n := by omega
            conv => lhs; rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1]; congr 1; omega
        · have hm1 : (j.val + n - l.val) % n = j.val + n - l.val := Nat.mod_eq_of_lt (by omega)
          rw [hm1]; have hjl : l.val + (j.val + n - l.val) = j.val + n := by omega
          rw [hjl, Nat.add_mod_right]
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
    have hsum2 : (m.val * l.val + ((n - (m.val * l.val) % n) % n + m.val * j.val)) % n = (m.val * j.val) % n := by
      rw [← Nat.add_assoc, Nat.add_mod]
      have h0 : (m.val * l.val + (n - (m.val * l.val) % n) % n) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_mod]
        have hlt := Nat.mod_lt (m.val * l.val) r.hn
        by_cases hml0 : (m.val * l.val) % n = 0
        · rw [hml0]; simp
        · have hsub : (n - (m.val * l.val) % n) % n = n - (m.val * l.val) % n := Nat.mod_eq_of_lt (by omega)
          rw [hsub]; have : (m.val * l.val) % n + (n - (m.val * l.val) % n) = n := by omega
          rw [this, Nat.mod_self]
      rw [h0, Nat.zero_add, Nat.mod_mod]
    have hcancel : ∀ a x y : Nat, (a + x) % n = (a + y) % n → x % n = y % n := by
      intro a x y hxy
      have h1' : ((n - a % n) % n + (a + x)) % n = ((n - a % n) % n + (a + y)) % n := by
        rw [Nat.add_mod, hxy, ← Nat.add_mod]
      have hcan : ∀ t : Nat, ((n - a % n) % n + (a + t)) % n = t % n := by
        intro t
        rw [← Nat.add_assoc, Nat.add_comm ((n - a % n) % n) a, Nat.add_mod]
        have ha0 : (a + (n - a % n) % n) % n = 0 := by
          rw [Nat.add_mod, Nat.mod_mod]
          have hlt := Nat.mod_lt a r.hn
          by_cases h0 : a % n = 0
          · rw [h0]; simp
          · have hsub : (n - a % n) % n = n - a % n := Nat.mod_eq_of_lt (by omega)
            rw [hsub]; have : a % n + (n - a % n) = n := by omega
            rw [this, Nat.mod_self]
        rw [ha0, Nat.zero_add, Nat.mod_mod]
      rw [hcan x, hcan y] at h1'
      exact h1'
    exact hcancel (m.val * l.val) _ _ (hsum1.trans hsum2.symm)
  rw [ht1, ht2, ht3]

/-- CyclicVec F n V is canonically a unital K_n(I)-module for every n. -/
instance : CyclicModule F n (CyclicVec F n V) where
  smul := smul
  one_smul x := by
    apply ext
    · exact ComplexVecSpace.one_smul x.v0
    · intro k
      unfold smul
      change ComplexVecSpace.smul (1 : ComplexOver F) (x.vk k) + ComplexVecSpace.smul (0 : ComplexOver F) x.v0 +
             finSum n (fun j : Fin n => ComplexVecSpace.smul (0 : ComplexOver F) _) = x.vk k
      rw [ComplexVecSpace.one_smul, cvs_zero_smul, cvs_add_zero,
          FinSum.finSum_congr (fun _ => cvs_zero_smul _), FinSum.finSum_zero, cvs_add_zero]
  mul_smul a b x := by
    apply ext
    · exact ComplexVecSpace.mul_smul a.a0 b.a0 x.v0
    · intro k
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      change (smul (CyclicComplex.mul a b) x).vk k = (smul a (smul b x)).vk k
      unfold smul CyclicComplex.mul
      dsimp
      rw [ComplexVecSpace.mul_smul, ComplexVecSpace.add_smul, ComplexVecSpace.add_smul,
          ComplexVecSpace.mul_smul, ComplexVecSpace.mul_smul, cvs_finSum_smul]
      rw [ComplexVecSpace.smul_add, ComplexVecSpace.smul_add, cvs_smul_finSum]
      have hR_split :
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (a.coeff j)
              (ComplexVecSpace.smul b.a0 (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) +
               ComplexVecSpace.smul (b.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) x.v0 +
               finSum n (fun l : Fin n => ComplexVecSpace.smul (b.coeff l)
                 (x.vk ⟨(((k.val + n - j.val) % n) + n - l.val) % n, Nat.mod_lt _ hn⟩)))) =
          (finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j)
             (ComplexVecSpace.smul b.a0 (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) +
           finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j)
             (ComplexVecSpace.smul (b.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) x.v0))) +
          finSum n (fun j : Fin n => finSum n (fun l : Fin n => ComplexVecSpace.smul (a.coeff j)
             (ComplexVecSpace.smul (b.coeff l)
               (x.vk ⟨(((k.val + n - j.val) % n) + n - l.val) % n, Nat.mod_lt _ hn⟩)))) := by
        rw [FinSum.finSum_congr (fun j => by
              rw [ComplexVecSpace.smul_add, ComplexVecSpace.smul_add, cvs_smul_finSum]),
            FinSum.finSum_add, FinSum.finSum_add]
      rw [hR_split]
      have hdouble :
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (finSum n (fun i : Fin n =>
              a.coeff i * b.coeff ⟨(j.val + n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) =
          finSum n (fun i : Fin n => finSum n (fun l : Fin n =>
            ComplexVecSpace.smul (a.coeff i) (ComplexVecSpace.smul (b.coeff l)
              (x.vk ⟨(((k.val + n - i.val) % n) + n - l.val) % n, Nat.mod_lt _ hn⟩)))) := by
        rw [FinSum.finSum_congr (fun j => cvs_finSum_smul _ _), FinSum.finSum_swap]
        apply FinSum.finSum_congr; intro i
        let σ : Fin n → Fin n := fun l => ⟨(l.val + i.val) % n, Nat.mod_lt _ hn⟩
        let σ_inv : Fin n → Fin n := fun j => ⟨(j.val + n - i.val) % n, Nat.mod_lt _ hn⟩
        have hleft : ∀ l : Fin n, σ_inv (σ l) = l := by
          intro l; apply Fin.ext; dsimp [σ, σ_inv]
          have hl := l.isLt; have hi := i.isLt
          by_cases hlt : l.val + i.val < n
          · rw [Nat.mod_eq_of_lt hlt]; have : l.val + i.val + n - i.val = l.val + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
          · have hm : (l.val + i.val) % n = l.val + i.val - n := by
              have heq : l.val + i.val = (l.val + i.val - n) + n := by omega
              conv => lhs; rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; have : l.val + i.val - n + n - i.val = l.val := by omega
            rw [this, Nat.mod_eq_of_lt hl]
        have hright : ∀ j : Fin n, σ (σ_inv j) = j := by
          intro j; apply Fin.ext; dsimp [σ, σ_inv]
          have hj := j.isLt; have hi := i.isLt
          by_cases hle : i.val ≤ j.val
          · have hm : (j.val + n - i.val) % n = j.val - i.val := by
              have heq : j.val + n - i.val = (j.val - i.val) + n := by omega
              conv => lhs; rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; have : j.val - i.val + i.val = j.val := by omega
            rw [this, Nat.mod_eq_of_lt hj]
          · have hm : (j.val + n - i.val) % n = j.val + n - i.val := Nat.mod_eq_of_lt (by omega)
            rw [hm]; have : j.val + n - i.val + i.val = j.val + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        rw [← FinSum.finSum_bijective σ σ_inv hleft hright]
        apply FinSum.finSum_congr; intro l
        have hidx1 : (⟨((σ l).val + n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (σ l).isLt)⟩ : Fin n) = l :=
          hleft l
        have hidx2 : (⟨(k.val + n - (σ l).val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩ : Fin n) =
                     ⟨(((k.val + n - i.val) % n) + n - l.val) % n, Nat.mod_lt _ hn⟩ := by
          apply Fin.ext; dsimp [σ]
          have hk := k.isLt; have hi := i.isLt; have hl := l.isLt
          have hA : ((l.val + i.val) % n + (k.val + n - (l.val + i.val) % n) % n) % n = k.val % n := by
            have hlt := Nat.mod_lt (l.val + i.val) hn
            by_cases hle : (l.val + i.val) % n ≤ k.val
            · have hm : (k.val + n - (l.val + i.val) % n) % n = k.val - (l.val + i.val) % n := by
                have heq : k.val + n - (l.val + i.val) % n = (k.val - (l.val + i.val) % n) + n := by omega
                conv => lhs; rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm]; have : (l.val + i.val) % n + (k.val - (l.val + i.val) % n) = k.val := by omega
              rw [this]
            · have hm : (k.val + n - (l.val + i.val) % n) % n = k.val + n - (l.val + i.val) % n := Nat.mod_eq_of_lt (by omega)
              rw [hm]; have : (l.val + i.val) % n + (k.val + n - (l.val + i.val) % n) = k.val + n := by omega
              rw [this, Nat.add_mod_right]
          have hB : ((l.val + i.val) % n + (((k.val + n - i.val) % n + n - l.val) % n)) % n = k.val % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : (l.val + ((k.val + n - i.val) % n + n - l.val) % n) % n = (k.val + n - i.val) % n := by
              have hlt := Nat.mod_lt (k.val + n - i.val) hn
              by_cases hle : l.val ≤ (k.val + n - i.val) % n
              · have hm : ((k.val + n - i.val) % n + n - l.val) % n = (k.val + n - i.val) % n - l.val := by
                  have heq : (k.val + n - i.val) % n + n - l.val = ((k.val + n - i.val) % n - l.val) + n := by omega
                  conv => lhs; rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm]; have : l.val + ((k.val + n - i.val) % n - l.val) = (k.val + n - i.val) % n := by omega
                rw [this, Nat.mod_mod]
              · have hm : ((k.val + n - i.val) % n + n - l.val) % n = (k.val + n - i.val) % n + n - l.val := Nat.mod_eq_of_lt (by omega)
                rw [hm]; have : l.val + ((k.val + n - i.val) % n + n - l.val) = (k.val + n - i.val) % n + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_mod]
            have hre : l.val + i.val + ((k.val + n - i.val) % n + n - l.val) % n =
                       i.val + (l.val + ((k.val + n - i.val) % n + n - l.val) % n) := by omega
            rw [hre, Nat.add_mod, h1, ← Nat.add_mod]
            have hki : i.val + (k.val + n - i.val) = k.val + n := by omega
            rw [hki, Nat.add_mod_right]
          have hcancel : ∀ a x y : Nat, (a + x) % n = (a + y) % n → x % n = y % n := by
            intro a x y hxy
            have h1' : ((n - a % n) % n + (a + x)) % n = ((n - a % n) % n + (a + y)) % n := by
              rw [Nat.add_mod, hxy, ← Nat.add_mod]
            have hcan : ∀ t : Nat, ((n - a % n) % n + (a + t)) % n = t % n := by
              intro t
              rw [← Nat.add_assoc, Nat.add_comm ((n - a % n) % n) a, Nat.add_mod]
              have ha0 : (a + (n - a % n) % n) % n = 0 := by
                rw [Nat.add_mod, Nat.mod_mod]
                have hlt := Nat.mod_lt a hn
                by_cases h0 : a % n = 0
                · rw [h0]; simp
                · have hsub : (n - a % n) % n = n - a % n := Nat.mod_eq_of_lt (by omega)
                  rw [hsub]; have : a % n + (n - a % n) = n := by omega
                  rw [this, Nat.mod_self]
              rw [ha0, Nat.zero_add, Nat.mod_mod]
            rw [hcan x, hcan y] at h1'
            exact h1'
          have hres := hcancel ((l.val + i.val) % n) _ _ (hA.trans hB.symm)
          rw [Nat.mod_mod, Nat.mod_mod] at hres
          exact hres
        rw [hidx1, hidx2, ComplexVecSpace.mul_smul]
      have hterm_a0b :
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (a.a0 * b.coeff j)
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) =
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul a.a0 (ComplexVecSpace.smul (b.coeff j)
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) := by
        apply FinSum.finSum_congr; intro j; exact ComplexVecSpace.mul_smul _ _ _
      have hterm_ab0 :
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (a.coeff j * b.a0)
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) =
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (a.coeff j) (ComplexVecSpace.smul b.a0
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) := by
        apply FinSum.finSum_congr; intro j; exact ComplexVecSpace.mul_smul _ _ _
      have hterm_ab_v0 :
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (a.coeff j * b.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) x.v0) =
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (a.coeff j) (ComplexVecSpace.smul (b.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) x.v0)) := by
        apply FinSum.finSum_congr; intro j; exact ComplexVecSpace.mul_smul _ _ _
      have hL_split :
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul
              (a.a0 * b.coeff j + a.coeff j * b.a0 +
               finSum n (fun i : Fin n => a.coeff i * b.coeff ⟨(j.val + n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) =
          (finSum n (fun j : Fin n => ComplexVecSpace.smul (a.a0 * b.coeff j)
             (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) +
           finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j * b.a0)
             (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) +
          finSum n (fun j : Fin n =>
            ComplexVecSpace.smul (finSum n (fun i : Fin n => a.coeff i * b.coeff ⟨(j.val + n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩))
              (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) := by
        rw [FinSum.finSum_congr (fun j => by rw [ComplexVecSpace.add_smul, ComplexVecSpace.add_smul]),
            FinSum.finSum_add, FinSum.finSum_add]
      rw [hL_split, hterm_a0b, hterm_ab0, hterm_ab_v0, hdouble]
      let t1 := ComplexVecSpace.smul a.a0 (ComplexVecSpace.smul b.a0 (x.vk k))
      let t2 := ComplexVecSpace.smul a.a0 (ComplexVecSpace.smul (b.coeff k) x.v0)
      let t3 := ComplexVecSpace.smul (a.coeff k) (ComplexVecSpace.smul b.a0 x.v0)
      let t4 := finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (ComplexVecSpace.smul (b.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩) x.v0))
      let t5 := finSum n (fun j : Fin n => ComplexVecSpace.smul a.a0 (ComplexVecSpace.smul (b.coeff j) (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)))
      let t6 := finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (ComplexVecSpace.smul b.a0 (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)))
      let t7 := finSum n (fun i : Fin n => finSum n (fun l : Fin n => ComplexVecSpace.smul (a.coeff i) (ComplexVecSpace.smul (b.coeff l) (x.vk ⟨(((k.val + n - i.val) % n) + n - l.val) % n, Nat.mod_lt _ hn⟩))))
      change (t1 + ((t2 + t3) + t4)) + ((t5 + t6) + t7) = ((t1 + t2) + t5) + t3 + ((t6 + t4) + t7)
      simp only [AddCommGrp.add_assoc]
      congr 1; congr 1
      -- Goal: t3 + (t4 + (t5 + (t6 + t7))) = t5 + (t3 + (t6 + (t4 + t7)))
      rw [AddCommGrp.add_comm t5 (t3 + (t6 + (t4 + t7))), AddCommGrp.add_assoc t3]
      congr 1
      -- Goal: t4 + (t5 + (t6 + t7)) = t6 + (t4 + t7) + t5
      rw [AddCommGrp.add_comm (t6 + (t4 + t7)) t5, AddCommGrp.add_comm t6 (t4 + t7),
          AddCommGrp.add_assoc t4 t7 t6, AddCommGrp.add_comm t7 t6,
          AddCommGrp.add_comm t5 (t4 + (t6 + t7)), AddCommGrp.add_assoc t4 (t6 + t7) t5,
          AddCommGrp.add_comm (t6 + t7) t5]
  smul_add a x y := by
    apply ext
    · exact ComplexVecSpace.smul_add a.a0 x.v0 y.v0
    · intro k
      unfold smul
      change ComplexVecSpace.smul a.a0 (x.vk k + y.vk k) + ComplexVecSpace.smul (a.coeff k) (x.v0 + y.v0) +
             finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (x.vk _ + y.vk _)) =
             (ComplexVecSpace.smul a.a0 (x.vk k) + ComplexVecSpace.smul (a.coeff k) x.v0 +
              finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (x.vk _))) +
             (ComplexVecSpace.smul a.a0 (y.vk k) + ComplexVecSpace.smul (a.coeff k) y.v0 +
              finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (y.vk _)))
      rw [ComplexVecSpace.smul_add, ComplexVecSpace.smul_add,
          FinSum.finSum_congr (fun j => ComplexVecSpace.smul_add _ _ _), FinSum.finSum_add]
      let a1 := ComplexVecSpace.smul a.a0 (x.vk k)
      let b1 := ComplexVecSpace.smul a.a0 (y.vk k)
      let a2 := ComplexVecSpace.smul (a.coeff k) x.v0
      let b2 := ComplexVecSpace.smul (a.coeff k) y.v0
      let a3 := finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))
      let b3 := finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (y.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))
      change (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3)
      have h1 : (a1 + b1) + (a2 + b2) = (a1 + a2) + (b1 + b2) := by
        rw [AddCommGrp.add_assoc, ← AddCommGrp.add_assoc b1 a2 b2,
            AddCommGrp.add_comm b1 a2, AddCommGrp.add_assoc a2 b1 b2, ← AddCommGrp.add_assoc]
      rw [h1, AddCommGrp.add_assoc (a1 + a2), ← AddCommGrp.add_assoc (b1 + b2) a3 b3,
          AddCommGrp.add_comm (b1 + b2) a3, AddCommGrp.add_assoc a3 (b1 + b2) b3,
          ← AddCommGrp.add_assoc]
  add_smul a b x := by
    apply ext
    · exact ComplexVecSpace.add_smul a.a0 b.a0 x.v0
    · intro k
      unfold smul
      change ComplexVecSpace.smul (a.a0 + b.a0) (x.vk k) + ComplexVecSpace.smul (a.coeff k + b.coeff k) x.v0 +
             finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j + b.coeff j) _) =
             (ComplexVecSpace.smul a.a0 (x.vk k) + ComplexVecSpace.smul (a.coeff k) x.v0 +
              finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) _)) +
             (ComplexVecSpace.smul b.a0 (x.vk k) + ComplexVecSpace.smul (b.coeff k) x.v0 +
              finSum n (fun j : Fin n => ComplexVecSpace.smul (b.coeff j) _))
      rw [ComplexVecSpace.add_smul, ComplexVecSpace.add_smul,
          FinSum.finSum_congr (fun j => ComplexVecSpace.add_smul _ _ _), FinSum.finSum_add]
      let a1 := ComplexVecSpace.smul a.a0 (x.vk k)
      let b1 := ComplexVecSpace.smul b.a0 (x.vk k)
      let a2 := ComplexVecSpace.smul (a.coeff k) x.v0
      let b2 := ComplexVecSpace.smul (b.coeff k) x.v0
      let a3 := finSum n (fun j : Fin n => ComplexVecSpace.smul (a.coeff j) (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))
      let b3 := finSum n (fun j : Fin n => ComplexVecSpace.smul (b.coeff j) (x.vk ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))
      change (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3)
      have h1 : (a1 + b1) + (a2 + b2) = (a1 + a2) + (b1 + b2) := by
        rw [AddCommGrp.add_assoc, ← AddCommGrp.add_assoc b1 a2 b2,
            AddCommGrp.add_comm b1 a2, AddCommGrp.add_assoc a2 b1 b2, ← AddCommGrp.add_assoc]
      rw [h1, AddCommGrp.add_assoc (a1 + a2), ← AddCommGrp.add_assoc (b1 + b2) a3 b3,
          AddCommGrp.add_comm (b1 + b2) a3, AddCommGrp.add_assoc a3 (b1 + b2) b3,
          ← AddCommGrp.add_assoc]

/--
  CANONICAL EXTENSION THEOREM (ALL n >= 1):
  Every classical complex inner product space (V, H) canonically induces a
  complex n-cyclic refined neutrosophic inner product space on V_n(I) via
  the explicit closed-form sesquilinear extension `extIP H`.
-/
def canonicalExtension (r : PrimRootOfUnity F n) (H : ClassicalInnerProduct F V) :
    CyclicInnerProduct F r (CyclicVec F n V) where
  ip := extIP H
  ip_add_left x y z := by
    apply CyclicComplex.ext_by_chars r
    · rw [chi0_extIP, vChi0_add, H.ip_add_left, CyclicComplex.chi0_add, chi0_extIP, chi0_extIP]
    · intro m
      rw [chi_extIP, vChi_add, H.ip_add_left, CyclicComplex.chi_add, chi_extIP, chi_extIP]
  ip_smul_left a x y := by
    apply CyclicComplex.ext_by_chars r
    · change CyclicComplex.chi0 (extIP H (smul a x) y) = _
      rw [chi0_extIP, vChi0_smul, H.ip_smul_left, CyclicComplex.chi0_mul, chi0_extIP]
    · intro m
      change CyclicComplex.chi r m (extIP H (smul a x) y) = _
      rw [chi_extIP, vChi_smul, H.ip_smul_left, CyclicComplex.chi_mul, chi_extIP]
  ip_conj_symm x y := by
    apply CyclicComplex.ext_by_chars r
    · rw [chi0_extIP, CyclicComplex.chi0_star, chi0_extIP, H.ip_conj_symm]
    · intro m
      rw [chi_extIP, CyclicComplex.chi_star, chi_extIP, H.ip_conj_symm]
  ip_pos x := by
    refine ⟨?_, fun m => ?_⟩
    · rw [chi0_extIP]; exact H.ip_pos (vChi0 x)
    · rw [chi_extIP]; exact H.ip_pos (vChi r m x)
  ip_eq_zero_imp x hx := by
    have hv0_ip : H.ip x.v0 x.v0 = 0 := by
      have := congrArg CyclicComplex.chi0 hx
      rw [chi0_extIP, CyclicComplex.chi0_zero] at this
      exact this
    have hv0 : x.v0 = 0 := H.ip_eq_zero_imp x.v0 hv0_ip
    have hvchi : ∀ m : Fin n, vChi r m x = 0 := by
      intro m
      have := congrArg (CyclicComplex.chi r m) hx
      rw [chi_extIP, CyclicComplex.chi_zero] at this
      exact H.ip_eq_zero_imp (vChi r m x) this
    apply ext hv0
    intro k
    let w : CyclicVec F n V := ⟨0, fun j => if j = k then x.vk k else 0⟩
    have hxw : extIP H x w = 0 := by
      apply CyclicComplex.ext_by_chars r
      · rw [chi0_extIP, CyclicComplex.chi0_zero]
        exact H.ip_zero_right _
      · intro m
        rw [chi_extIP, hvchi m, CyclicComplex.chi_zero,
            H.ip_conj_symm, H.ip_zero_right, ComplexOver.conj_zero]
    have hc0 := congrArg (fun z => z.coeff ⟨0, r.hn⟩) hxw
    unfold extIP at hc0
    dsimp at hc0
    rw [hv0, H.ip_zero_right, ComplexOver.zero_add] at hc0
    have hzero_left : H.ip (0 : V) (w.vk ⟨n % n, Nat.mod_lt _ r.hn⟩) = 0 := by
      rw [H.ip_conj_symm, H.ip_zero_right, ComplexOver.conj_zero]
    rw [hzero_left, ComplexOver.zero_add] at hc0
    have hpt : ∀ j : Fin n,
        H.ip (x.vk j) (w.vk ⟨(j.val + n) % n, Nat.mod_lt _ r.hn⟩) =
        if j = k then H.ip (x.vk k) (x.vk k) else 0 := by
      intro j
      have hjidx : (⟨(j.val + n) % n, Nat.mod_lt _ r.hn⟩ : Fin n) = j := by
        apply Fin.ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [hjidx]
      dsimp [w]
      by_cases hjk : j = k
      · subst hjk; simp only [ite_true]
      · simp only [hjk, ite_false, H.ip_zero_right]
    rw [FinSum.finSum_congr hpt, FinSum.finSum_single] at hc0
    exact H.ip_eq_zero_imp (x.vk k) hc0

end CyclicVec

end CyclicNeutrosophicInnerProduct

-- Axiom audit for all principal theorems
#print axioms CyclicNeutrosophicInnerProduct.CyclicComplex.chi_invDFT
#print axioms CyclicNeutrosophicInnerProduct.CyclicComplex.invDFT_dft
#print axioms CyclicNeutrosophicInnerProduct.CyclicComplex.partition_of_unity
#print axioms CyclicNeutrosophicInnerProduct.CyclicComplex.spectral_expansion
#print axioms CyclicNeutrosophicInnerProduct.CyclicComplex.naive_conj_obstruction
#print axioms CyclicNeutrosophicInnerProduct.CyclicModule.no_naive_conj_inner_product
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.classification_roundtrip_cyclic
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.classification_roundtrip_classical0
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.classification_roundtrip_classicalM
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.cauchy_schwarz
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.parallelogram_law
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.pythagorean_theorem
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.polarization_identity
#print axioms CyclicNeutrosophicInnerProduct.CyclicInnerProduct.bessel_inequality
#print axioms CyclicNeutrosophicInnerProduct.CyclicVec.chi_extIP
#print axioms CyclicNeutrosophicInnerProduct.CyclicVec.canonicalExtension


/-
  Refutation of Smarandache's Unsolved Problem 9 (parts (a), (c), and polyhedral (b))
  from "Thirty-Six Unsolved Problems in Number Theory" (arXiv:math/0010143, p. 11).

  Main Results (formalized from first principles in pure Init-only Lean 4.36.0):
  1. Problem 9(a) (3D Spheres): For every ordered commutative ring R (including ℝ, ℚ, ℤ),
     every m ≥ 5, and every n ∈ ℕ, the n points P_k = (k+1, (k+1)^2, (k+1)^3) on the
     twisted cubic (3D moment curve) are pairwise distinct, four-by-four non-coplanar,
     and contain NO m distinct points on any sphere. Hence no minimum n exists.
  2. Problem 9(c) (2D Circles): For every ordered commutative ring R, every m ≥ 4,
     and every n ∈ ℕ, the n points Q_k = (k+1, (k+1)^2) on the positive half-parabola
     are pairwise distinct, three-by-three non-collinear, and contain NO m distinct
     points on any circle. Hence no minimum n exists.
  3. Problem 9(b) (Polyhedra / Cubes): For every F ∈ ℕ, every m ≥ 3*F + 1 (in particular
     m ≥ 19 for any cube, F = 6), and every n ∈ ℕ, the same n-point set P_k contains
     NO m distinct points on any union of F planes.

  Core Algebraic Engine:
  - Complete homogeneous symmetric polynomials h_d(xs) satisfy the exact divided-difference
    identity:  h_{d+1}(x :: xs) - h_{d+1}(y :: xs) = (x - y) * h_d(x :: y :: xs).
  - Exact sum-of-squares identity:  2 * h_2(xs) = (h_1(xs))^2 + ∑_{x ∈ xs} x^2 ≥ 0.
  - Thus for any sphere equation on (t, t^2, t^3), the 4th divided difference at any 5
    distinct parameters is 1 + h_2(t1, t2, t3, t4, t5) ≥ 1 > 0, giving a contradiction
    (beating the naive Bézout bound of 6 to the sharp bound of 4).
-/

namespace SmarandacheProblem9

/-! ## Section 1: Ordered Commutative Rings -/

/-- Standard axioms of an ordered commutative ring with `0 < 1`
    (satisfied by ℝ, ℚ, ℤ, and every ordered field). -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ {a b c : R}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : R, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b : R}, lt a b → ∀ c : R, lt (add c a) (add c b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

section RingBasics

variable {R : Type} [OrderedCommRing R]

local notation "r0" => OrderedCommRing.zero
local notation "r1" => OrderedCommRing.one
local infixl:65 " +ᵣ " => OrderedCommRing.add
local infixl:70 " *ᵣ " => OrderedCommRing.mul
local prefix:75 "-ᵣ" => OrderedCommRing.neg
local infix:50 " <ᵣ " => OrderedCommRing.lt

def rSub (a b : R) : R := a +ᵣ (-ᵣb)
def rLe (a b : R) : Prop := a <ᵣ b ∨ a = b

local infixl:65 " -ᵣ " => rSub
local infix:50 " ≤ᵣ " => rLe

theorem add_zero (a : R) : a +ᵣ r0 = a := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.zero_add]

theorem add_right_neg (a : R) : a +ᵣ (-ᵣa) = r0 := by
  rw [OrderedCommRing.add_comm, OrderedCommRing.add_left_neg]

theorem mul_one (a : R) : a *ᵣ r1 = a := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.one_mul]

theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [OrderedCommRing.mul_comm, OrderedCommRing.left_distrib,
      OrderedCommRing.mul_comm c a, OrderedCommRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 : (-ᵣc) +ᵣ (c +ᵣ a) = (-ᵣc) +ᵣ (c +ᵣ b) := congrArg (OrderedCommRing.add (-ᵣc)) h
  rw [← OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc,
      OrderedCommRing.add_left_neg, OrderedCommRing.zero_add,
      OrderedCommRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a +ᵣ c = b +ᵣ c) : a = b := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : a *ᵣ r0 = r0 := by
  have h : a *ᵣ r0 +ᵣ a *ᵣ r0 = a *ᵣ r0 +ᵣ r0 := by
    rw [← OrderedCommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : r0 *ᵣ a = r0 := by
  rw [OrderedCommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a +ᵣ b = r0) : b = -ᵣa := by
  have h1 : a +ᵣ b = a +ᵣ (-ᵣa) := by rw [h, add_right_neg]
  exact add_left_cancel h1

theorem neg_neg (a : R) : -ᵣ(-ᵣa) = a :=
  (neg_eq_of_add_eq_zero (OrderedCommRing.add_left_neg a)).symm

theorem neg_zero : -ᵣ(r0 : R) = r0 :=
  (neg_eq_of_add_eq_zero (add_zero r0)).symm

theorem neg_add (a b : R) : -ᵣ(a +ᵣ b) = (-ᵣa) +ᵣ (-ᵣb) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb))
      = (a +ᵣ (-ᵣa)) +ᵣ (b +ᵣ (-ᵣb)) := by
          rw [OrderedCommRing.add_assoc, ← OrderedCommRing.add_assoc b (-ᵣa) (-ᵣb),
              OrderedCommRing.add_comm b (-ᵣa), OrderedCommRing.add_assoc (-ᵣa) b (-ᵣb),
              ← OrderedCommRing.add_assoc]
    _ = r0 +ᵣ r0 := by rw [add_right_neg, add_right_neg]
    _ = r0 := add_zero r0

theorem mul_neg (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  apply neg_eq_of_add_eq_zero
  rw [← OrderedCommRing.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [OrderedCommRing.mul_comm, mul_neg, OrderedCommRing.mul_comm]

theorem neg_mul_neg (a b : R) : (-ᵣa) *ᵣ (-ᵣb) = a *ᵣ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : a -ᵣ a = r0 := add_right_neg a

theorem sub_zero (a : R) : a -ᵣ r0 = a := by
  unfold rSub
  rw [neg_zero, add_zero]

theorem zero_sub (a : R) : r0 -ᵣ a = -ᵣa := OrderedCommRing.zero_add (-ᵣa)

theorem sub_eq_zero_iff {a b : R} : a -ᵣ b = r0 ↔ a = b := by
  unfold rSub
  constructor
  · intro h
    have h1 : (a +ᵣ (-ᵣb)) +ᵣ b = r0 +ᵣ b := congrArg (fun x => x +ᵣ b) h
    rw [OrderedCommRing.add_assoc, OrderedCommRing.add_left_neg, add_zero,
        OrderedCommRing.zero_add] at h1
    exact h1
  · intro h
    rw [h, add_right_neg]

theorem mul_sub (a b c : R) : a *ᵣ (b -ᵣ c) = a *ᵣ b -ᵣ a *ᵣ c := by
  unfold rSub
  rw [OrderedCommRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : (a -ᵣ b) *ᵣ c = a *ᵣ c -ᵣ b *ᵣ c := by
  unfold rSub
  rw [right_distrib, neg_mul]

theorem add_sub_add_cancel (a b c : R) : (a +ᵣ c) -ᵣ (b +ᵣ c) = a -ᵣ b := by
  unfold rSub
  rw [neg_add, OrderedCommRing.add_assoc,
      ← OrderedCommRing.add_assoc c (-ᵣb) (-ᵣc),
      OrderedCommRing.add_comm c (-ᵣb),
      OrderedCommRing.add_assoc (-ᵣb) c (-ᵣc),
      add_right_neg, add_zero]

/-! ### Order properties -/

theorem add_lt_add_right {a b : R} (h : a <ᵣ b) (c : R) : a +ᵣ c <ᵣ b +ᵣ c := by
  rw [OrderedCommRing.add_comm a c, OrderedCommRing.add_comm b c]
  exact OrderedCommRing.add_lt_add_left h c

theorem add_pos {a b : R} (ha : r0 <ᵣ a) (hb : r0 <ᵣ b) : r0 <ᵣ a +ᵣ b := by
  have h1 : r0 +ᵣ b <ᵣ a +ᵣ b := add_lt_add_right ha b
  rw [OrderedCommRing.zero_add] at h1
  exact OrderedCommRing.lt_trans hb h1

theorem add_nonneg {a b : R} (ha : r0 ≤ᵣ a) (hb : r0 ≤ᵣ b) : r0 ≤ᵣ a +ᵣ b := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (add_pos ha hb)
    · rw [← hb, add_zero]; exact Or.inl ha
  · rw [← ha, OrderedCommRing.zero_add]; exact hb

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : r0 <ᵣ a) (hb : r0 ≤ᵣ b) : r0 <ᵣ a +ᵣ b := by
  rcases hb with hb | hb
  · exact add_pos ha hb
  · rw [← hb, add_zero]; exact ha

theorem neg_pos_of_neg {a : R} (h : a <ᵣ r0) : r0 <ᵣ -ᵣa := by
  have h1 := OrderedCommRing.add_lt_add_left h (-ᵣa)
  rw [OrderedCommRing.add_left_neg, add_zero] at h1
  exact h1

theorem sq_nonneg (a : R) : r0 ≤ᵣ a *ᵣ a := by
  rcases OrderedCommRing.lt_trichotomy r0 a with h | h | h
  · exact Or.inl (OrderedCommRing.mul_pos h h)
  · rw [← h, mul_zero]; exact Or.inr rfl
  · have hn : r0 <ᵣ -ᵣa := neg_pos_of_neg h
    have hp : r0 <ᵣ (-ᵣa) *ᵣ (-ᵣa) := OrderedCommRing.mul_pos hn hn
    rw [neg_mul_neg] at hp
    exact Or.inl hp

theorem ne_of_lt {a b : R} (h : a <ᵣ b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact OrderedCommRing.lt_irrefl b h

theorem ne_of_gt {a b : R} (h : b <ᵣ a) : a ≠ b :=
  (ne_of_lt h).symm

/-- An ordered commutative ring has no zero divisors. -/
theorem mul_eq_zero {a b : R} (h : a *ᵣ b = r0) : a = r0 ∨ b = r0 := by
  rcases OrderedCommRing.lt_trichotomy r0 a with ha | ha | ha
  · rcases OrderedCommRing.lt_trichotomy r0 b with hb | hb | hb
    · exfalso; exact ne_of_gt (OrderedCommRing.mul_pos ha hb) h
    · exact Or.inr hb.symm
    · exfalso
      have hp : r0 <ᵣ a *ᵣ (-ᵣb) := OrderedCommRing.mul_pos ha (neg_pos_of_neg hb)
      rw [mul_neg, h, neg_zero] at hp
      exact OrderedCommRing.lt_irrefl r0 hp
  · exact Or.inl ha.symm
  · rcases OrderedCommRing.lt_trichotomy r0 b with hb | hb | hb
    · exfalso
      have hp : r0 <ᵣ (-ᵣa) *ᵣ b := OrderedCommRing.mul_pos (neg_pos_of_neg ha) hb
      rw [neg_mul, h, neg_zero] at hp
      exact OrderedCommRing.lt_irrefl r0 hp
    · exact Or.inr hb.symm
    · exfalso
      have hp : r0 <ᵣ (-ᵣa) *ᵣ (-ᵣb) := OrderedCommRing.mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb)
      rw [neg_mul_neg, h] at hp
      exact OrderedCommRing.lt_irrefl r0 hp

theorem mul_left_cancel_zero {a b : R} (ha : a ≠ r0) (h : a *ᵣ b = r0) : b = r0 := by
  rcases mul_eq_zero h with h1 | h2
  · exact False.elim (ha h1)
  · exact h2

/-! ### Natural number embedding `natCast` -/

def natCast : Nat → R
  | 0 => r0
  | n + 1 => natCast n +ᵣ r1

theorem natCast_lt_succ (n : Nat) : natCast (R := R) n <ᵣ natCast (R := R) (n + 1) := by
  show natCast (R := R) n <ᵣ natCast (R := R) n +ᵣ r1
  have h := OrderedCommRing.add_lt_add_left (OrderedCommRing.zero_lt_one (R := R)) (natCast (R := R) n)
  rw [add_zero] at h
  exact h

theorem natCast_strictMono {m n : Nat} (h : m < n) : natCast (R := R) m <ᵣ natCast (R := R) n := by
  induction h with
  | refl => exact natCast_lt_succ m
  | step _ ih => exact OrderedCommRing.lt_trans ih (natCast_lt_succ _)

theorem natCast_pos {n : Nat} (h : 0 < n) : r0 <ᵣ natCast (R := R) n :=
  natCast_strictMono h

theorem natCast_inj {m n : Nat} (h : natCast (R := R) m = natCast (R := R) n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exact False.elim (ne_of_lt (natCast_strictMono hlt) h)
  · exact heq
  · exact False.elim (ne_of_gt (natCast_strictMono hgt) h)

/-! ### Powers -/

def rPow (x : R) : Nat → R
  | 0 => r1
  | n + 1 => x *ᵣ rPow x n

theorem rPow_mul (t : R) (m n : Nat) : rPow t m *ᵣ rPow t n = rPow t (m + n) := by
  induction m with
  | zero => simp only [rPow, OrderedCommRing.one_mul, Nat.zero_add]
  | succ m ih =>
    simp only [rPow, Nat.succ_add]
    rw [OrderedCommRing.mul_assoc, ih]

/-! ## Section 2: Complete Homogeneous Symmetric Polynomials & Divided Differences -/

/-- Complete homogeneous symmetric polynomial `h d xs` of degree `d` in the list `xs`. -/
def hSym : Nat → List R → R
  | 0, _ => r1
  | _ + 1, [] => r0
  | d + 1, x :: xs => x *ᵣ hSym d (x :: xs) +ᵣ hSym (d + 1) xs

theorem hSym_zero (xs : List R) : hSym 0 xs = r1 := by simp [hSym]
theorem hSym_nil (d : Nat) : hSym (d + 1) ([] : List R) = r0 := by simp [hSym]
theorem hSym_cons (d : Nat) (x : R) (xs : List R) :
    hSym (d + 1) (x :: xs) = x *ᵣ hSym d (x :: xs) +ᵣ hSym (d + 1) xs := by simp [hSym]

theorem hSym_singleton (d : Nat) (x : R) : hSym d [x] = rPow x d := by
  induction d with
  | zero => rw [hSym_zero]; rfl
  | succ d ih =>
    rw [hSym_cons, hSym_nil, ih, add_zero]
    rfl

/-- Fundamental divided-difference identity for complete homogeneous symmetric polynomials:
    `h_{d+1}(x :: xs) - h_{d+1}(y :: xs) = (x - y) * h_d(x :: y :: xs)`. -/
theorem hSym_sub (d : Nat) (x y : R) (xs : List R) :
    hSym (d + 1) (x :: xs) -ᵣ hSym (d + 1) (y :: xs) = (x -ᵣ y) *ᵣ hSym d (x :: y :: xs) := by
  induction d with
  | zero =>
    rw [hSym_cons 0 x xs, hSym_cons 0 y xs, hSym_zero, hSym_zero, hSym_zero,
        mul_one, mul_one, mul_one, add_sub_add_cancel]
  | succ d ih =>
    have hstep :
        hSym (d + 2) (x :: xs) -ᵣ hSym (d + 2) (y :: xs)
        = x *ᵣ hSym (d + 1) (x :: xs) -ᵣ y *ᵣ hSym (d + 1) (y :: xs) := by
      rw [hSym_cons (d + 1) x xs, hSym_cons (d + 1) y xs, add_sub_add_cancel]
    rw [hstep]
    have hsplit :
        x *ᵣ hSym (d + 1) (x :: xs) -ᵣ y *ᵣ hSym (d + 1) (y :: xs)
        = x *ᵣ (hSym (d + 1) (x :: xs) -ᵣ hSym (d + 1) (y :: xs))
          +ᵣ (x -ᵣ y) *ᵣ hSym (d + 1) (y :: xs) := by
      rw [mul_sub, sub_mul]
      unfold rSub
      rw [OrderedCommRing.add_assoc,
          ← OrderedCommRing.add_assoc (-ᵣ(x *ᵣ hSym (d + 1) (y :: xs))),
          OrderedCommRing.add_left_neg, OrderedCommRing.zero_add]
    rw [hsplit, ih]
    have hcomm :
        x *ᵣ ((x -ᵣ y) *ᵣ hSym d (x :: y :: xs))
        = (x -ᵣ y) *ᵣ (x *ᵣ hSym d (x :: y :: xs)) := by
      rw [← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm x (x -ᵣ y),
          OrderedCommRing.mul_assoc]
    rw [hcomm, ← OrderedCommRing.left_distrib, ← hSym_cons d x (y :: xs)]

/-! ### Sum-of-squares identity for `h_2` -/

def sumSq : List R → R
  | [] => r0
  | x :: xs => x *ᵣ x +ᵣ sumSq xs

theorem sumSq_nonneg (xs : List R) : r0 ≤ᵣ sumSq xs := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    show r0 ≤ᵣ x *ᵣ x +ᵣ sumSq xs
    exact add_nonneg (sq_nonneg x) ih

private theorem ac_rearr_4 (a b c d : R) :
    (a +ᵣ a) +ᵣ b +ᵣ (c +ᵣ d) = (a +ᵣ b +ᵣ c) +ᵣ (a +ᵣ d) := by
  calc (a +ᵣ a) +ᵣ b +ᵣ (c +ᵣ d)
      = a +ᵣ (a +ᵣ b) +ᵣ (c +ᵣ d) := by rw [OrderedCommRing.add_assoc a a b]
    _ = a +ᵣ (b +ᵣ a) +ᵣ (c +ᵣ d) := by rw [OrderedCommRing.add_comm a b]
    _ = (a +ᵣ b) +ᵣ (a +ᵣ (c +ᵣ d)) := by
          rw [← OrderedCommRing.add_assoc a b a, OrderedCommRing.add_assoc (a +ᵣ b) a (c +ᵣ d)]
    _ = (a +ᵣ b) +ᵣ ((c +ᵣ a) +ᵣ d) := by
          rw [← OrderedCommRing.add_assoc a c d, OrderedCommRing.add_comm a c]
    _ = (a +ᵣ b) +ᵣ (c +ᵣ (a +ᵣ d)) := by rw [OrderedCommRing.add_assoc c a d]
    _ = (a +ᵣ b +ᵣ c) +ᵣ (a +ᵣ d) := by rw [← OrderedCommRing.add_assoc (a +ᵣ b) c (a +ᵣ d)]

/-- Exact ring identity: `2 * h_2(xs) = (h_1(xs))^2 + ∑_{x ∈ xs} x^2`. -/
theorem two_mul_hSym_two (xs : List R) :
    (r1 +ᵣ r1) *ᵣ hSym 2 xs = hSym 1 xs *ᵣ hSym 1 xs +ᵣ sumSq xs := by
  induction xs with
  | nil =>
    rw [hSym_nil 1, hSym_nil 0]
    show (r1 +ᵣ r1) *ᵣ r0 = r0 *ᵣ r0 +ᵣ r0
    rw [mul_zero, zero_mul, add_zero]
  | cons x xs ih =>
    have hh1 : hSym 1 (x :: xs) = x +ᵣ hSym 1 xs := by
      rw [hSym_cons 0 x xs, hSym_zero, mul_one]
    have hh2 : hSym 2 (x :: xs) = x *ᵣ x +ᵣ x *ᵣ hSym 1 xs +ᵣ hSym 2 xs := by
      rw [hSym_cons 1 x xs, hh1, OrderedCommRing.left_distrib]
    have h2 : (r1 +ᵣ r1) *ᵣ hSym 2 (x :: xs)
        = (x *ᵣ x +ᵣ x *ᵣ x) +ᵣ (x *ᵣ hSym 1 xs +ᵣ x *ᵣ hSym 1 xs) +ᵣ
          (r1 +ᵣ r1) *ᵣ hSym 2 xs := by
      rw [hh2, OrderedCommRing.left_distrib, OrderedCommRing.left_distrib]
      have hdup : ∀ u : R, (r1 +ᵣ r1) *ᵣ u = u +ᵣ u := fun u => by
        rw [right_distrib, OrderedCommRing.one_mul]
      rw [hdup (x *ᵣ x), hdup (x *ᵣ hSym 1 xs)]
    rw [h2, ih, hh1]
    show (x *ᵣ x +ᵣ x *ᵣ x) +ᵣ (x *ᵣ hSym 1 xs +ᵣ x *ᵣ hSym 1 xs) +ᵣ
           (hSym 1 xs *ᵣ hSym 1 xs +ᵣ sumSq xs)
         = (x +ᵣ hSym 1 xs) *ᵣ (x +ᵣ hSym 1 xs) +ᵣ (x *ᵣ x +ᵣ sumSq xs)
    have hsq : (x +ᵣ hSym 1 xs) *ᵣ (x +ᵣ hSym 1 xs)
        = x *ᵣ x +ᵣ (x *ᵣ hSym 1 xs +ᵣ x *ᵣ hSym 1 xs) +ᵣ hSym 1 xs *ᵣ hSym 1 xs := by
      rw [OrderedCommRing.left_distrib, right_distrib, right_distrib,
          OrderedCommRing.mul_comm (hSym 1 xs) x]
      rw [OrderedCommRing.add_assoc (x *ᵣ x), OrderedCommRing.add_assoc (x *ᵣ x),
          ← OrderedCommRing.add_assoc (x *ᵣ hSym 1 xs) (x *ᵣ hSym 1 xs)]
    rw [hsq]
    exact ac_rearr_4 (x *ᵣ x) (x *ᵣ hSym 1 xs +ᵣ x *ᵣ hSym 1 xs) (hSym 1 xs *ᵣ hSym 1 xs) (sumSq xs)

theorem one_add_hSym_two_ne_zero (xs : List R) : r1 +ᵣ hSym 2 xs ≠ r0 := by
  intro h
  have h2 : (r1 +ᵣ r1) *ᵣ (r1 +ᵣ hSym 2 xs) = r0 := by rw [h, mul_zero]
  rw [OrderedCommRing.left_distrib, mul_one, two_mul_hSym_two] at h2
  have hpos2 : r0 <ᵣ r1 +ᵣ r1 := add_pos (OrderedCommRing.zero_lt_one (R := R)) (OrderedCommRing.zero_lt_one (R := R))
  have hnonneg : r0 ≤ᵣ hSym 1 xs *ᵣ hSym 1 xs +ᵣ sumSq xs :=
    add_nonneg (sq_nonneg (hSym 1 xs)) (sumSq_nonneg xs)
  have hpos : r0 <ᵣ (r1 +ᵣ r1) +ᵣ (hSym 1 xs *ᵣ hSym 1 xs +ᵣ sumSq xs) :=
    add_pos_of_pos_of_nonneg hpos2 hnonneg
  exact ne_of_gt hpos h2

/-! ## Section 3: 3D Geometry — Non-Coplanarity & Non-Cosphericity on the Moment Curve -/

abbrev Point3 (R : Type) := R × R × R

/-- The 3D moment curve (twisted cubic): `t ↦ (t, t^2, t^3)`. -/
def moment3 (t : R) : Point3 R := (t, rPow t 2, rPow t 3)

/-- A plane `A*x + B*y + C*z + D = 0` with `(A, B, C) ≠ (0, 0, 0)`. -/
structure Plane3 (R : Type) [OrderedCommRing R] where
  A : R
  B : R
  C : R
  D : R
  nondeg : A ≠ r0 ∨ B ≠ r0 ∨ C ≠ r0

def OnPlane3 (pl : Plane3 R) (p : Point3 R) : Prop :=
  pl.A *ᵣ p.1 +ᵣ pl.B *ᵣ p.2.1 +ᵣ pl.C *ᵣ p.2.2 +ᵣ pl.D = r0

def Coplanar4 (p1 p2 p3 p4 : Point3 R) : Prop :=
  ∃ pl : Plane3 R, OnPlane3 pl p1 ∧ OnPlane3 pl p2 ∧ OnPlane3 pl p3 ∧ OnPlane3 pl p4

/-- Helper: linear combination of `hSym` for a cubic polynomial `C*h_3 + B*h_2 + A*h_1 + D*h_0`. -/
private def planePoly (A B C D : R) (k : Nat) (xs : List R) : R :=
  match k with
  | 0 => C *ᵣ hSym 3 xs +ᵣ B *ᵣ hSym 2 xs +ᵣ A *ᵣ hSym 1 xs +ᵣ D *ᵣ hSym 0 xs
  | 1 => C *ᵣ hSym 2 xs +ᵣ B *ᵣ hSym 1 xs +ᵣ A *ᵣ hSym 0 xs
  | 2 => C *ᵣ hSym 1 xs +ᵣ B *ᵣ hSym 0 xs
  | _ => C *ᵣ hSym 0 xs

private theorem ac_plane_zero (x1 x2 x3 D : R) :
    x3 +ᵣ x2 +ᵣ x1 +ᵣ D = x1 +ᵣ x2 +ᵣ x3 +ᵣ D := by
  calc x3 +ᵣ x2 +ᵣ x1 +ᵣ D
      = (x3 +ᵣ (x2 +ᵣ x1)) +ᵣ D := by rw [OrderedCommRing.add_assoc x3 x2 x1]
    _ = ((x2 +ᵣ x1) +ᵣ x3) +ᵣ D := by rw [OrderedCommRing.add_comm x3 (x2 +ᵣ x1)]
    _ = ((x1 +ᵣ x2) +ᵣ x3) +ᵣ D := by rw [OrderedCommRing.add_comm x2 x1]

private theorem planePoly_zero_eq (pl : Plane3 R) (t : R) :
    planePoly pl.A pl.B pl.C pl.D 0 [t]
    = pl.A *ᵣ (moment3 t).1 +ᵣ pl.B *ᵣ (moment3 t).2.1 +ᵣ pl.C *ᵣ (moment3 t).2.2 +ᵣ pl.D := by
  simp only [planePoly, moment3, hSym_singleton]
  have hr0 : rPow t 0 = r1 := rfl
  have hr1 : rPow t 1 = t := by simp only [rPow, mul_one]
  rw [hr0, hr1, mul_one]
  exact ac_plane_zero (pl.A *ᵣ t) (pl.B *ᵣ rPow t 2) (pl.C *ᵣ rPow t 3) pl.D

private theorem linear_sub_factor (a b c d e f g : R)
    (h1 : a -ᵣ b = g *ᵣ e) (h2 : c -ᵣ d = g *ᵣ f) :
    (a +ᵣ c) -ᵣ (b +ᵣ d) = g *ᵣ (e +ᵣ f) := by
  rw [OrderedCommRing.left_distrib, ← h1, ← h2]
  unfold rSub
  rw [neg_add, OrderedCommRing.add_assoc,
      ← OrderedCommRing.add_assoc c (-ᵣb) (-ᵣd),
      OrderedCommRing.add_comm c (-ᵣb),
      OrderedCommRing.add_assoc (-ᵣb) c (-ᵣd),
      ← OrderedCommRing.add_assoc]

private theorem scale_sub_factor (c a b g e : R) (h : a -ᵣ b = g *ᵣ e) :
    c *ᵣ a -ᵣ c *ᵣ b = g *ᵣ (c *ᵣ e) := by
  rw [← mul_sub, h, ← OrderedCommRing.mul_assoc, OrderedCommRing.mul_comm c g,
      OrderedCommRing.mul_assoc]

private theorem planePoly_step0 (A B C D x y : R) (xs : List R) :
    planePoly A B C D 0 (x :: xs) -ᵣ planePoly A B C D 0 (y :: xs)
    = (x -ᵣ y) *ᵣ planePoly A B C D 1 (x :: y :: xs) := by
  simp only [planePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · apply linear_sub_factor
    · exact scale_sub_factor C _ _ _ _ (hSym_sub 2 x y xs)
    · exact scale_sub_factor B _ _ _ _ (hSym_sub 1 x y xs)
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor A _ _ _ _ h0

private theorem planePoly_step1 (A B C D x y : R) (xs : List R) :
    planePoly A B C D 1 (x :: xs) -ᵣ planePoly A B C D 1 (y :: xs)
    = (x -ᵣ y) *ᵣ planePoly A B C D 2 (x :: y :: xs) := by
  simp only [planePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · exact scale_sub_factor C _ _ _ _ (hSym_sub 1 x y xs)
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor B _ _ _ _ h0

private theorem planePoly_step2 (A B C D x y : R) (xs : List R) :
    planePoly A B C D 2 (x :: xs) -ᵣ planePoly A B C D 2 (y :: xs)
    = (x -ᵣ y) *ᵣ planePoly A B C D 3 (x :: y :: xs) := by
  simp only [planePoly, hSym_zero]
  rw [add_sub_add_cancel]
  have h0 := hSym_sub 0 x y xs
  rw [hSym_zero] at h0
  exact scale_sub_factor C _ _ _ _ h0

/-- Any 4 distinct points on the 3D moment curve `(t, t^2, t^3)` are non-coplanar. -/
theorem moment3_non_coplanar {t1 t2 t3 t4 : R}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4) :
    ¬ Coplanar4 (moment3 t1) (moment3 t2) (moment3 t3) (moment3 t4) := by
  rintro ⟨pl, hp1, hp2, hp3, hp4⟩
  have z1 : planePoly pl.A pl.B pl.C pl.D 0 [t1] = r0 := by rw [planePoly_zero_eq]; exact hp1
  have z2 : planePoly pl.A pl.B pl.C pl.D 0 [t2] = r0 := by rw [planePoly_zero_eq]; exact hp2
  have z3 : planePoly pl.A pl.B pl.C pl.D 0 [t3] = r0 := by rw [planePoly_zero_eq]; exact hp3
  have z4 : planePoly pl.A pl.B pl.C pl.D 0 [t4] = r0 := by rw [planePoly_zero_eq]; exact hp4
  have d1 : ∀ u : R, u ≠ t1 → planePoly pl.A pl.B pl.C pl.D 0 [u] = r0 →
      planePoly pl.A pl.B pl.C pl.D 1 [u, t1] = r0 := by
    intro u hne hu
    have hs := planePoly_step0 pl.A pl.B pl.C pl.D u t1 []
    rw [hu, z1, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q12 : planePoly pl.A pl.B pl.C pl.D 1 [t2, t1] = r0 := d1 t2 h12.symm z2
  have q13 : planePoly pl.A pl.B pl.C pl.D 1 [t3, t1] = r0 := d1 t3 h13.symm z3
  have q14 : planePoly pl.A pl.B pl.C pl.D 1 [t4, t1] = r0 := d1 t4 h14.symm z4
  have d2 : ∀ u : R, u ≠ t2 → planePoly pl.A pl.B pl.C pl.D 1 [u, t1] = r0 →
      planePoly pl.A pl.B pl.C pl.D 2 [u, t2, t1] = r0 := by
    intro u hne hu
    have hs := planePoly_step1 pl.A pl.B pl.C pl.D u t2 [t1]
    rw [hu, q12, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q23 : planePoly pl.A pl.B pl.C pl.D 2 [t3, t2, t1] = r0 := d2 t3 h23.symm q13
  have q24 : planePoly pl.A pl.B pl.C pl.D 2 [t4, t2, t1] = r0 := d2 t4 h24.symm q14
  have q34 : planePoly pl.A pl.B pl.C pl.D 3 [t4, t3, t2, t1] = r0 := by
    have hs := planePoly_step2 pl.A pl.B pl.C pl.D t4 t3 [t2, t1]
    rw [q24, q23, sub_self] at hs
    exact mul_left_cancel_zero (fun h => h34.symm (sub_eq_zero_iff.mp h)) hs.symm
  have hC : pl.C = r0 := by
    simp only [planePoly, hSym_zero, mul_one] at q34
    exact q34
  have hB : pl.B = r0 := by
    simp only [planePoly, hC, zero_mul, OrderedCommRing.zero_add, hSym_zero, mul_one] at q23
    exact q23
  have hA : pl.A = r0 := by
    simp only [planePoly, hC, hB, zero_mul, OrderedCommRing.zero_add, hSym_zero, mul_one] at q12
    exact q12
  rcases pl.nondeg with h | h | h
  · exact h hA
  · exact h hB
  · exact h hC

/-! ### 3D Spheres -/

/-- A sphere in `R^3` with center `(cx, cy, cz)` and squared radius `r2`. -/
structure Sphere3 (R : Type) where
  cx : R
  cy : R
  cz : R
  r2 : R

def OnSphere3 (S : Sphere3 R) (p : Point3 R) : Prop :=
  (p.1 -ᵣ S.cx) *ᵣ (p.1 -ᵣ S.cx)
  +ᵣ (p.2.1 -ᵣ S.cy) *ᵣ (p.2.1 -ᵣ S.cy)
  +ᵣ (p.2.2 -ᵣ S.cz) *ᵣ (p.2.2 -ᵣ S.cz) = S.r2

/-- General spherical quadric `x^2 + y^2 + z^2 + A*x + B*y + C*z + D = 0`. -/
def OnSphereQuadric3 (A B C D : R) (p : Point3 R) : Prop :=
  p.1 *ᵣ p.1 +ᵣ p.2.1 *ᵣ p.2.1 +ᵣ p.2.2 *ᵣ p.2.2
  +ᵣ A *ᵣ p.1 +ᵣ B *ᵣ p.2.1 +ᵣ C *ᵣ p.2.2 +ᵣ D = r0

private theorem expand_sq_sub (x c : R) :
    (x -ᵣ c) *ᵣ (x -ᵣ c) = x *ᵣ x +ᵣ (-ᵣ(c +ᵣ c)) *ᵣ x +ᵣ c *ᵣ c := by
  rw [sub_mul, mul_sub, mul_sub, neg_mul, right_distrib, OrderedCommRing.mul_comm c x]
  unfold rSub
  rw [neg_add, neg_neg, neg_add, OrderedCommRing.add_assoc, OrderedCommRing.add_assoc,
      OrderedCommRing.add_assoc]

private theorem ac_sphere3_quadric (x2 y2 z2 ax by_ cz cx2 cy2 cz2 : R) :
    x2 +ᵣ y2 +ᵣ z2 +ᵣ ax +ᵣ by_ +ᵣ cz +ᵣ (cx2 +ᵣ cy2 +ᵣ cz2)
    = (x2 +ᵣ ax +ᵣ cx2) +ᵣ (y2 +ᵣ by_ +ᵣ cy2) +ᵣ (z2 +ᵣ cz +ᵣ cz2) := by
  have h1 : x2 +ᵣ y2 +ᵣ z2 +ᵣ ax +ᵣ by_ +ᵣ cz
      = (x2 +ᵣ ax) +ᵣ (y2 +ᵣ by_) +ᵣ (z2 +ᵣ cz) := by
    have ha : x2 +ᵣ y2 +ᵣ z2 +ᵣ ax = (x2 +ᵣ ax) +ᵣ y2 +ᵣ z2 := by
      rw [OrderedCommRing.add_assoc x2 y2 z2, OrderedCommRing.add_assoc x2 (y2 +ᵣ z2) ax,
          OrderedCommRing.add_comm (y2 +ᵣ z2) ax, ← OrderedCommRing.add_assoc x2 ax (y2 +ᵣ z2),
          ← OrderedCommRing.add_assoc (x2 +ᵣ ax) y2 z2]
    rw [ha]
    have hb : (x2 +ᵣ ax) +ᵣ y2 +ᵣ z2 +ᵣ by_ = (x2 +ᵣ ax) +ᵣ (y2 +ᵣ by_) +ᵣ z2 := by
      rw [OrderedCommRing.add_assoc (x2 +ᵣ ax) y2 z2,
          OrderedCommRing.add_assoc (x2 +ᵣ ax) (y2 +ᵣ z2) by_,
          OrderedCommRing.add_assoc y2 z2 by_,
          OrderedCommRing.add_comm z2 by_,
          ← OrderedCommRing.add_assoc y2 by_ z2,
          ← OrderedCommRing.add_assoc (x2 +ᵣ ax) (y2 +ᵣ by_) z2]
    rw [hb, OrderedCommRing.add_assoc ((x2 +ᵣ ax) +ᵣ (y2 +ᵣ by_)) z2 cz]
  rw [h1]
  have h2 : ∀ u v w : R, u +ᵣ v +ᵣ w +ᵣ (cx2 +ᵣ cy2 +ᵣ cz2)
      = (u +ᵣ cx2) +ᵣ (v +ᵣ cy2) +ᵣ (w +ᵣ cz2) := fun u v w => by
    calc u +ᵣ v +ᵣ w +ᵣ (cx2 +ᵣ cy2 +ᵣ cz2)
        = (u +ᵣ v) +ᵣ (w +ᵣ ((cx2 +ᵣ cy2) +ᵣ cz2)) := by
            rw [OrderedCommRing.add_assoc (u +ᵣ v) w]
      _ = (u +ᵣ v) +ᵣ ((cx2 +ᵣ cy2) +ᵣ (w +ᵣ cz2)) := by
            rw [← OrderedCommRing.add_assoc w (cx2 +ᵣ cy2) cz2,
                OrderedCommRing.add_comm w (cx2 +ᵣ cy2),
                OrderedCommRing.add_assoc (cx2 +ᵣ cy2) w cz2]
      _ = ((u +ᵣ v) +ᵣ (cx2 +ᵣ cy2)) +ᵣ (w +ᵣ cz2) := by
            rw [← OrderedCommRing.add_assoc (u +ᵣ v)]
      _ = ((u +ᵣ cx2) +ᵣ (v +ᵣ cy2)) +ᵣ (w +ᵣ cz2) := by
            congr 1
            rw [OrderedCommRing.add_assoc u v (cx2 +ᵣ cy2),
                ← OrderedCommRing.add_assoc v cx2 cy2,
                OrderedCommRing.add_comm v cx2,
                OrderedCommRing.add_assoc cx2 v cy2,
                ← OrderedCommRing.add_assoc u cx2 (v +ᵣ cy2)]
  exact h2 (x2 +ᵣ ax) (y2 +ᵣ by_) (z2 +ᵣ cz)

theorem onSphere3_imp_quadric (S : Sphere3 R) (p : Point3 R) (h : OnSphere3 S p) :
    OnSphereQuadric3 (-ᵣ(S.cx +ᵣ S.cx)) (-ᵣ(S.cy +ᵣ S.cy)) (-ᵣ(S.cz +ᵣ S.cz))
      (S.cx *ᵣ S.cx +ᵣ S.cy *ᵣ S.cy +ᵣ S.cz *ᵣ S.cz -ᵣ S.r2) p := by
  unfold OnSphere3 at h
  unfold OnSphereQuadric3
  rw [expand_sq_sub p.1 S.cx, expand_sq_sub p.2.1 S.cy, expand_sq_sub p.2.2 S.cz] at h
  have hsub : ((p.1 *ᵣ p.1 +ᵣ (-ᵣ(S.cx +ᵣ S.cx)) *ᵣ p.1 +ᵣ S.cx *ᵣ S.cx)
              +ᵣ (p.2.1 *ᵣ p.2.1 +ᵣ (-ᵣ(S.cy +ᵣ S.cy)) *ᵣ p.2.1 +ᵣ S.cy *ᵣ S.cy)
              +ᵣ (p.2.2 *ᵣ p.2.2 +ᵣ (-ᵣ(S.cz +ᵣ S.cz)) *ᵣ p.2.2 +ᵣ S.cz *ᵣ S.cz)) -ᵣ S.r2 = r0 :=
    sub_eq_zero_iff.mpr h
  rw [← hsub]
  unfold rSub
  rw [← OrderedCommRing.add_assoc _ (S.cx *ᵣ S.cx +ᵣ S.cy *ᵣ S.cy +ᵣ S.cz *ᵣ S.cz) (-ᵣS.r2)]
  congr 1
  exact ac_sphere3_quadric (p.1 *ᵣ p.1) (p.2.1 *ᵣ p.2.1) (p.2.2 *ᵣ p.2.2)
    ((-ᵣ(S.cx +ᵣ S.cx)) *ᵣ p.1) ((-ᵣ(S.cy +ᵣ S.cy)) *ᵣ p.2.1) ((-ᵣ(S.cz +ᵣ S.cz)) *ᵣ p.2.2)
    (S.cx *ᵣ S.cx) (S.cy *ᵣ S.cy) (S.cz *ᵣ S.cz)

/-- Divided-difference sequence for `S(t) = t^6 + t^4 + C*t^3 + (B+1)*t^2 + A*t + D`. -/
private def spherePoly (A B C D : R) (k : Nat) (xs : List R) : R :=
  match k with
  | 0 => hSym 6 xs +ᵣ hSym 4 xs +ᵣ C *ᵣ hSym 3 xs +ᵣ (B +ᵣ r1) *ᵣ hSym 2 xs
         +ᵣ A *ᵣ hSym 1 xs +ᵣ D *ᵣ hSym 0 xs
  | 1 => hSym 5 xs +ᵣ hSym 3 xs +ᵣ C *ᵣ hSym 2 xs +ᵣ (B +ᵣ r1) *ᵣ hSym 1 xs
         +ᵣ A *ᵣ hSym 0 xs
  | 2 => hSym 4 xs +ᵣ hSym 2 xs +ᵣ C *ᵣ hSym 1 xs +ᵣ (B +ᵣ r1) *ᵣ hSym 0 xs
  | 3 => hSym 3 xs +ᵣ hSym 1 xs +ᵣ C *ᵣ hSym 0 xs
  | _ => hSym 2 xs +ᵣ hSym 0 xs

private theorem ac_sphere_zero (t2 t4 t6 at_ bt2 ct3 : R) :
    t6 +ᵣ t4 +ᵣ ct3 +ᵣ (bt2 +ᵣ t2) +ᵣ at_
    = t2 +ᵣ t4 +ᵣ t6 +ᵣ at_ +ᵣ bt2 +ᵣ ct3 := by
  calc t6 +ᵣ t4 +ᵣ ct3 +ᵣ (bt2 +ᵣ t2) +ᵣ at_
      = (t6 +ᵣ t4) +ᵣ (ct3 +ᵣ (bt2 +ᵣ t2) +ᵣ at_) := by
          rw [OrderedCommRing.add_assoc (t6 +ᵣ t4) ct3 (bt2 +ᵣ t2),
              OrderedCommRing.add_assoc (t6 +ᵣ t4) (ct3 +ᵣ (bt2 +ᵣ t2)) at_]
    _ = (t6 +ᵣ t4) +ᵣ (t2 +ᵣ (at_ +ᵣ bt2 +ᵣ ct3)) := by
          congr 1
          calc ct3 +ᵣ (bt2 +ᵣ t2) +ᵣ at_
              = ct3 +ᵣ (t2 +ᵣ bt2) +ᵣ at_ := by rw [OrderedCommRing.add_comm bt2 t2]
            _ = (t2 +ᵣ (ct3 +ᵣ bt2)) +ᵣ at_ := by
                  rw [← OrderedCommRing.add_assoc ct3 t2 bt2,
                      OrderedCommRing.add_comm ct3 t2,
                      OrderedCommRing.add_assoc t2 ct3 bt2]
            _ = t2 +ᵣ ((bt2 +ᵣ ct3) +ᵣ at_) := by
                  rw [OrderedCommRing.add_assoc t2 (ct3 +ᵣ bt2) at_,
                      OrderedCommRing.add_comm ct3 bt2]
            _ = t2 +ᵣ (at_ +ᵣ bt2 +ᵣ ct3) := by
                  rw [OrderedCommRing.add_comm (bt2 +ᵣ ct3) at_,
                      ← OrderedCommRing.add_assoc at_ bt2 ct3]
    _ = (t2 +ᵣ t4 +ᵣ t6) +ᵣ (at_ +ᵣ bt2 +ᵣ ct3) := by
          rw [← OrderedCommRing.add_assoc (t6 +ᵣ t4) t2,
              OrderedCommRing.add_comm (t6 +ᵣ t4) t2,
              OrderedCommRing.add_comm t6 t4,
              ← OrderedCommRing.add_assoc t2 t4 t6]
    _ = (t2 +ᵣ t4 +ᵣ t6) +ᵣ at_ +ᵣ bt2 +ᵣ ct3 := by
          rw [← OrderedCommRing.add_assoc (t2 +ᵣ t4 +ᵣ t6),
              ← OrderedCommRing.add_assoc (t2 +ᵣ t4 +ᵣ t6)]

private theorem spherePoly_zero_eq (A B C D t : R) :
    spherePoly A B C D 0 [t]
    = (moment3 t).1 *ᵣ (moment3 t).1
      +ᵣ (moment3 t).2.1 *ᵣ (moment3 t).2.1
      +ᵣ (moment3 t).2.2 *ᵣ (moment3 t).2.2
      +ᵣ A *ᵣ (moment3 t).1 +ᵣ B *ᵣ (moment3 t).2.1 +ᵣ C *ᵣ (moment3 t).2.2 +ᵣ D := by
  simp only [spherePoly, moment3, hSym_singleton]
  have h0 : rPow t 0 = r1 := rfl
  have h1 : rPow t 1 = t := by simp only [rPow, mul_one]
  have h2 : t *ᵣ t = rPow t 2 := by simp only [rPow, mul_one]
  have h4 : rPow t 2 *ᵣ rPow t 2 = rPow t 4 := rPow_mul t 2 2
  have h6 : rPow t 3 *ᵣ rPow t 3 = rPow t 6 := rPow_mul t 3 3
  rw [h0, h1, h2, h4, h6, mul_one, right_distrib, OrderedCommRing.one_mul]
  congr 1
  exact ac_sphere_zero (rPow t 2) (rPow t 4) (rPow t 6) (A *ᵣ t) (B *ᵣ rPow t 2) (C *ᵣ rPow t 3)

private theorem spherePoly_step0 (A B C D x y : R) (xs : List R) :
    spherePoly A B C D 0 (x :: xs) -ᵣ spherePoly A B C D 0 (y :: xs)
    = (x -ᵣ y) *ᵣ spherePoly A B C D 1 (x :: y :: xs) := by
  simp only [spherePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · apply linear_sub_factor
    · apply linear_sub_factor
      · apply linear_sub_factor
        · exact hSym_sub 5 x y xs
        · exact hSym_sub 3 x y xs
      · exact scale_sub_factor C _ _ _ _ (hSym_sub 2 x y xs)
    · exact scale_sub_factor (B +ᵣ r1) _ _ _ _ (hSym_sub 1 x y xs)
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor A _ _ _ _ h0

private theorem spherePoly_step1 (A B C D x y : R) (xs : List R) :
    spherePoly A B C D 1 (x :: xs) -ᵣ spherePoly A B C D 1 (y :: xs)
    = (x -ᵣ y) *ᵣ spherePoly A B C D 2 (x :: y :: xs) := by
  simp only [spherePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · apply linear_sub_factor
    · apply linear_sub_factor
      · exact hSym_sub 4 x y xs
      · exact hSym_sub 2 x y xs
    · exact scale_sub_factor C _ _ _ _ (hSym_sub 1 x y xs)
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor (B +ᵣ r1) _ _ _ _ h0

private theorem spherePoly_step2 (A B C D x y : R) (xs : List R) :
    spherePoly A B C D 2 (x :: xs) -ᵣ spherePoly A B C D 2 (y :: xs)
    = (x -ᵣ y) *ᵣ spherePoly A B C D 3 (x :: y :: xs) := by
  simp only [spherePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · apply linear_sub_factor
    · exact hSym_sub 3 x y xs
    · exact hSym_sub 1 x y xs
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor C _ _ _ _ h0

private theorem spherePoly_step3 (A B C D x y : R) (xs : List R) :
    spherePoly A B C D 3 (x :: xs) -ᵣ spherePoly A B C D 3 (y :: xs)
    = (x -ᵣ y) *ᵣ spherePoly A B C D 4 (x :: y :: xs) := by
  simp only [spherePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · exact hSym_sub 2 x y xs
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact h0

/-- **Sharp Intersection Theorem (3D Moment Curve vs. Spheres)**:
    No 5 distinct points on `(t, t^2, t^3)` lie on any sphere quadric
    `x^2 + y^2 + z^2 + A*x + B*y + C*z + D = 0`. -/
theorem moment3_no_five_on_quadric (A B C D : R) {t1 t2 t3 t4 t5 : R}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h15 : t1 ≠ t5)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h25 : t2 ≠ t5)
    (h34 : t3 ≠ t4) (h35 : t3 ≠ t5) (h45 : t4 ≠ t5)
    (hp1 : OnSphereQuadric3 A B C D (moment3 t1))
    (hp2 : OnSphereQuadric3 A B C D (moment3 t2))
    (hp3 : OnSphereQuadric3 A B C D (moment3 t3))
    (hp4 : OnSphereQuadric3 A B C D (moment3 t4))
    (hp5 : OnSphereQuadric3 A B C D (moment3 t5)) : False := by
  have z1 : spherePoly A B C D 0 [t1] = r0 := by rw [spherePoly_zero_eq]; exact hp1
  have z2 : spherePoly A B C D 0 [t2] = r0 := by rw [spherePoly_zero_eq]; exact hp2
  have z3 : spherePoly A B C D 0 [t3] = r0 := by rw [spherePoly_zero_eq]; exact hp3
  have z4 : spherePoly A B C D 0 [t4] = r0 := by rw [spherePoly_zero_eq]; exact hp4
  have z5 : spherePoly A B C D 0 [t5] = r0 := by rw [spherePoly_zero_eq]; exact hp5
  have d1 : ∀ u : R, u ≠ t1 → spherePoly A B C D 0 [u] = r0 →
      spherePoly A B C D 1 [u, t1] = r0 := by
    intro u hne hu
    have hs := spherePoly_step0 A B C D u t1 []
    rw [hu, z1, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q12 := d1 t2 h12.symm z2
  have q13 := d1 t3 h13.symm z3
  have q14 := d1 t4 h14.symm z4
  have q15 := d1 t5 h15.symm z5
  have d2 : ∀ u : R, u ≠ t2 → spherePoly A B C D 1 [u, t1] = r0 →
      spherePoly A B C D 2 [u, t2, t1] = r0 := by
    intro u hne hu
    have hs := spherePoly_step1 A B C D u t2 [t1]
    rw [hu, q12, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q23 := d2 t3 h23.symm q13
  have q24 := d2 t4 h24.symm q14
  have q25 := d2 t5 h25.symm q15
  have d3 : ∀ u : R, u ≠ t3 → spherePoly A B C D 2 [u, t2, t1] = r0 →
      spherePoly A B C D 3 [u, t3, t2, t1] = r0 := by
    intro u hne hu
    have hs := spherePoly_step2 A B C D u t3 [t2, t1]
    rw [hu, q23, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q34 := d3 t4 h34.symm q24
  have q35 := d3 t5 h35.symm q25
  have q45 : spherePoly A B C D 4 [t5, t4, t3, t2, t1] = r0 := by
    have hs := spherePoly_step3 A B C D t5 t4 [t3, t2, t1]
    rw [q35, q34, sub_self] at hs
    exact mul_left_cancel_zero (fun h => h45.symm (sub_eq_zero_iff.mp h)) hs.symm
  simp only [spherePoly, hSym_zero] at q45
  rw [OrderedCommRing.add_comm] at q45
  exact one_add_hSym_two_ne_zero [t5, t4, t3, t2, t1] q45

theorem moment3_no_five_on_sphere (S : Sphere3 R) {t1 t2 t3 t4 t5 : R}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h15 : t1 ≠ t5)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h25 : t2 ≠ t5)
    (h34 : t3 ≠ t4) (h35 : t3 ≠ t5) (h45 : t4 ≠ t5)
    (hp1 : OnSphere3 S (moment3 t1))
    (hp2 : OnSphere3 S (moment3 t2))
    (hp3 : OnSphere3 S (moment3 t3))
    (hp4 : OnSphere3 S (moment3 t4))
    (hp5 : OnSphere3 S (moment3 t5)) : False :=
  moment3_no_five_on_quadric _ _ _ _ h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    (onSphere3_imp_quadric S _ hp1) (onSphere3_imp_quadric S _ hp2)
    (onSphere3_imp_quadric S _ hp3) (onSphere3_imp_quadric S _ hp4)
    (onSphere3_imp_quadric S _ hp5)

/-! ## Section 4: 2D Geometry — Non-Collinearity & Non-Concyclicity on the Positive Half-Parabola -/

abbrev Point2 (R : Type) := R × R

/-- The parabola `t ↦ (t, t^2)`. -/
def parabola2 (t : R) : Point2 R := (t, rPow t 2)

/-- A line `A*x + B*y + C = 0` with `(A, B) ≠ (0, 0)`. -/
structure Line2 (R : Type) [OrderedCommRing R] where
  A : R
  B : R
  C : R
  nondeg : A ≠ r0 ∨ B ≠ r0

def OnLine2 (L : Line2 R) (p : Point2 R) : Prop :=
  L.A *ᵣ p.1 +ᵣ L.B *ᵣ p.2 +ᵣ L.C = r0

def Collinear3 (p1 p2 p3 : Point2 R) : Prop :=
  ∃ L : Line2 R, OnLine2 L p1 ∧ OnLine2 L p2 ∧ OnLine2 L p3

/-- Any 3 distinct points on `(t, t^2)` are non-collinear. -/
theorem parabola2_non_collinear {t1 t2 t3 : R}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    ¬ Collinear3 (parabola2 t1) (parabola2 t2) (parabola2 t3) := by
  rintro ⟨L, hp1, hp2, hp3⟩
  have heq : ∀ t : R, OnLine2 L (parabola2 t) →
      L.B *ᵣ hSym 2 [t] +ᵣ L.A *ᵣ hSym 1 [t] +ᵣ L.C = r0 := by
    intro t ht
    unfold OnLine2 parabola2 at ht
    simp only [hSym_singleton]
    have h1 : rPow t 1 = t := by simp only [rPow, mul_one]
    rw [h1, OrderedCommRing.add_comm (L.B *ᵣ rPow t 2) (L.A *ᵣ t)]
    exact ht
  have z1 := heq t1 hp1
  have z2 := heq t2 hp2
  have z3 := heq t3 hp3
  have d1 : ∀ u : R, u ≠ t1 →
      L.B *ᵣ hSym 2 [u] +ᵣ L.A *ᵣ hSym 1 [u] +ᵣ L.C = r0 →
      L.B *ᵣ hSym 1 [u, t1] +ᵣ L.A *ᵣ hSym 0 [u, t1] = r0 := by
    intro u hne hu
    have hs : (L.B *ᵣ hSym 2 [u] +ᵣ L.A *ᵣ hSym 1 [u] +ᵣ L.C)
              -ᵣ (L.B *ᵣ hSym 2 [t1] +ᵣ L.A *ᵣ hSym 1 [t1] +ᵣ L.C)
              = (u -ᵣ t1) *ᵣ (L.B *ᵣ hSym 1 [u, t1] +ᵣ L.A *ᵣ hSym 0 [u, t1]) := by
      rw [add_sub_add_cancel]
      apply linear_sub_factor
      · exact scale_sub_factor L.B _ _ _ _ (hSym_sub 1 u t1 [])
      · exact scale_sub_factor L.A _ _ _ _ (hSym_sub 0 u t1 [])
    rw [hu, z1, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q12 := d1 t2 h12.symm z2
  have q13 := d1 t3 h13.symm z3
  have hB : L.B = r0 := by
    have hs : (L.B *ᵣ hSym 1 [t3, t1] +ᵣ L.A *ᵣ hSym 0 [t3, t1])
              -ᵣ (L.B *ᵣ hSym 1 [t2, t1] +ᵣ L.A *ᵣ hSym 0 [t2, t1])
              = (t3 -ᵣ t2) *ᵣ (L.B *ᵣ hSym 0 [t3, t2, t1]) := by
      rw [hSym_zero [t3, t1], hSym_zero [t2, t1], add_sub_add_cancel]
      exact scale_sub_factor L.B _ _ _ _ (hSym_sub 0 t3 t2 [t1])
    rw [q13, q12, sub_self] at hs
    have hb0 := mul_left_cancel_zero (fun h => h23.symm (sub_eq_zero_iff.mp h)) hs.symm
    rw [hSym_zero, mul_one] at hb0
    exact hb0
  have hA : L.A = r0 := by
    rw [hB, zero_mul, OrderedCommRing.zero_add, hSym_zero, mul_one] at q12
    exact q12
  rcases L.nondeg with h | h
  · exact h hA
  · exact h hB

/-- A circle in `R^2` with center `(cx, cy)` and squared radius `r2`. -/
structure Circle2 (R : Type) where
  cx : R
  cy : R
  r2 : R

def OnCircle2 (C : Circle2 R) (p : Point2 R) : Prop :=
  (p.1 -ᵣ C.cx) *ᵣ (p.1 -ᵣ C.cx) +ᵣ (p.2 -ᵣ C.cy) *ᵣ (p.2 -ᵣ C.cy) = C.r2

def OnCircleQuadric2 (A B D : R) (p : Point2 R) : Prop :=
  p.1 *ᵣ p.1 +ᵣ p.2 *ᵣ p.2 +ᵣ A *ᵣ p.1 +ᵣ B *ᵣ p.2 +ᵣ D = r0

private theorem ac_circle2_quadric (x2 y2 ax by_ cx2 cy2 : R) :
    x2 +ᵣ y2 +ᵣ ax +ᵣ by_ +ᵣ (cx2 +ᵣ cy2)
    = (x2 +ᵣ ax +ᵣ cx2) +ᵣ (y2 +ᵣ by_ +ᵣ cy2) := by
  calc x2 +ᵣ y2 +ᵣ ax +ᵣ by_ +ᵣ (cx2 +ᵣ cy2)
      = ((x2 +ᵣ ax) +ᵣ (y2 +ᵣ by_)) +ᵣ (cx2 +ᵣ cy2) := by
          congr 1
          rw [OrderedCommRing.add_assoc x2 y2 ax, OrderedCommRing.add_comm y2 ax,
              ← OrderedCommRing.add_assoc x2 ax y2, OrderedCommRing.add_assoc (x2 +ᵣ ax) y2 by_]
    _ = (x2 +ᵣ ax +ᵣ cx2) +ᵣ (y2 +ᵣ by_ +ᵣ cy2) := by
          rw [OrderedCommRing.add_assoc (x2 +ᵣ ax) (y2 +ᵣ by_) (cx2 +ᵣ cy2),
              ← OrderedCommRing.add_assoc (y2 +ᵣ by_) cx2 cy2,
              OrderedCommRing.add_comm (y2 +ᵣ by_) cx2,
              OrderedCommRing.add_assoc cx2 (y2 +ᵣ by_) cy2,
              ← OrderedCommRing.add_assoc (x2 +ᵣ ax) cx2]

theorem onCircle2_imp_quadric (C : Circle2 R) (p : Point2 R) (h : OnCircle2 C p) :
    OnCircleQuadric2 (-ᵣ(C.cx +ᵣ C.cx)) (-ᵣ(C.cy +ᵣ C.cy))
      (C.cx *ᵣ C.cx +ᵣ C.cy *ᵣ C.cy -ᵣ C.r2) p := by
  unfold OnCircle2 at h
  unfold OnCircleQuadric2
  rw [expand_sq_sub p.1 C.cx, expand_sq_sub p.2 C.cy] at h
  have hsub : ((p.1 *ᵣ p.1 +ᵣ (-ᵣ(C.cx +ᵣ C.cx)) *ᵣ p.1 +ᵣ C.cx *ᵣ C.cx)
              +ᵣ (p.2 *ᵣ p.2 +ᵣ (-ᵣ(C.cy +ᵣ C.cy)) *ᵣ p.2 +ᵣ C.cy *ᵣ C.cy)) -ᵣ C.r2 = r0 :=
    sub_eq_zero_iff.mpr h
  rw [← hsub]
  unfold rSub
  rw [← OrderedCommRing.add_assoc _ (C.cx *ᵣ C.cx +ᵣ C.cy *ᵣ C.cy) (-ᵣC.r2)]
  congr 1
  exact ac_circle2_quadric (p.1 *ᵣ p.1) (p.2 *ᵣ p.2)
    ((-ᵣ(C.cx +ᵣ C.cx)) *ᵣ p.1) ((-ᵣ(C.cy +ᵣ C.cy)) *ᵣ p.2)
    (C.cx *ᵣ C.cx) (C.cy *ᵣ C.cy)

private def circlePoly (A B D : R) (k : Nat) (xs : List R) : R :=
  match k with
  | 0 => hSym 4 xs +ᵣ (B +ᵣ r1) *ᵣ hSym 2 xs +ᵣ A *ᵣ hSym 1 xs +ᵣ D *ᵣ hSym 0 xs
  | 1 => hSym 3 xs +ᵣ (B +ᵣ r1) *ᵣ hSym 1 xs +ᵣ A *ᵣ hSym 0 xs
  | 2 => hSym 2 xs +ᵣ (B +ᵣ r1) *ᵣ hSym 0 xs
  | _ => hSym 1 xs

private theorem ac_circle_zero (t2 t4 at_ bt2 : R) :
    t4 +ᵣ (bt2 +ᵣ t2) +ᵣ at_ = t2 +ᵣ t4 +ᵣ at_ +ᵣ bt2 := by
  calc t4 +ᵣ (bt2 +ᵣ t2) +ᵣ at_
      = t4 +ᵣ (t2 +ᵣ bt2) +ᵣ at_ := by rw [OrderedCommRing.add_comm bt2 t2]
    _ = (t2 +ᵣ t4) +ᵣ (bt2 +ᵣ at_) := by
          rw [← OrderedCommRing.add_assoc t4 t2 bt2, OrderedCommRing.add_comm t4 t2,
              OrderedCommRing.add_assoc (t2 +ᵣ t4) bt2 at_]
    _ = t2 +ᵣ t4 +ᵣ at_ +ᵣ bt2 := by
          rw [OrderedCommRing.add_comm bt2 at_, ← OrderedCommRing.add_assoc (t2 +ᵣ t4) at_ bt2]

private theorem circlePoly_zero_eq (A B D t : R) :
    circlePoly A B D 0 [t]
    = (parabola2 t).1 *ᵣ (parabola2 t).1 +ᵣ (parabola2 t).2 *ᵣ (parabola2 t).2
      +ᵣ A *ᵣ (parabola2 t).1 +ᵣ B *ᵣ (parabola2 t).2 +ᵣ D := by
  simp only [circlePoly, parabola2, hSym_singleton]
  have h0 : rPow t 0 = r1 := rfl
  have h1 : rPow t 1 = t := by simp only [rPow, mul_one]
  have h2 : t *ᵣ t = rPow t 2 := by simp only [rPow, mul_one]
  have h4 : rPow t 2 *ᵣ rPow t 2 = rPow t 4 := rPow_mul t 2 2
  rw [h0, h1, h2, h4, mul_one, right_distrib, OrderedCommRing.one_mul]
  congr 1
  exact ac_circle_zero (rPow t 2) (rPow t 4) (A *ᵣ t) (B *ᵣ rPow t 2)

private theorem circlePoly_step0 (A B D x y : R) (xs : List R) :
    circlePoly A B D 0 (x :: xs) -ᵣ circlePoly A B D 0 (y :: xs)
    = (x -ᵣ y) *ᵣ circlePoly A B D 1 (x :: y :: xs) := by
  simp only [circlePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · apply linear_sub_factor
    · exact hSym_sub 3 x y xs
    · exact scale_sub_factor (B +ᵣ r1) _ _ _ _ (hSym_sub 1 x y xs)
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor A _ _ _ _ h0

private theorem circlePoly_step1 (A B D x y : R) (xs : List R) :
    circlePoly A B D 1 (x :: xs) -ᵣ circlePoly A B D 1 (y :: xs)
    = (x -ᵣ y) *ᵣ circlePoly A B D 2 (x :: y :: xs) := by
  simp only [circlePoly, hSym_zero]
  rw [add_sub_add_cancel]
  apply linear_sub_factor
  · exact hSym_sub 2 x y xs
  · have h0 := hSym_sub 0 x y xs
    rw [hSym_zero] at h0
    exact scale_sub_factor (B +ᵣ r1) _ _ _ _ h0

private theorem circlePoly_step2 (A B D x y : R) (xs : List R) :
    circlePoly A B D 2 (x :: xs) -ᵣ circlePoly A B D 2 (y :: xs)
    = (x -ᵣ y) *ᵣ circlePoly A B D 3 (x :: y :: xs) := by
  simp only [circlePoly, hSym_zero]
  rw [add_sub_add_cancel]
  exact hSym_sub 1 x y xs

/-- **Sharp Intersection Theorem (2D Positive Half-Parabola vs. Circles)**:
    No 4 distinct positive points on `(t, t^2)` (`t > 0`) lie on any circle. -/
theorem parabola2_no_four_pos_on_circle (C : Circle2 R) {t1 t2 t3 t4 : R}
    (ht1 : r0 <ᵣ t1) (ht2 : r0 <ᵣ t2) (ht3 : r0 <ᵣ t3) (ht4 : r0 <ᵣ t4)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    (hp1 : OnCircle2 C (parabola2 t1))
    (hp2 : OnCircle2 C (parabola2 t2))
    (hp3 : OnCircle2 C (parabola2 t3))
    (hp4 : OnCircle2 C (parabola2 t4)) : False := by
  let A := -ᵣ(C.cx +ᵣ C.cx)
  let B := -ᵣ(C.cy +ᵣ C.cy)
  let D := C.cx *ᵣ C.cx +ᵣ C.cy *ᵣ C.cy -ᵣ C.r2
  have z1 : circlePoly A B D 0 [t1] = r0 := by
    rw [circlePoly_zero_eq]; exact onCircle2_imp_quadric C _ hp1
  have z2 : circlePoly A B D 0 [t2] = r0 := by
    rw [circlePoly_zero_eq]; exact onCircle2_imp_quadric C _ hp2
  have z3 : circlePoly A B D 0 [t3] = r0 := by
    rw [circlePoly_zero_eq]; exact onCircle2_imp_quadric C _ hp3
  have z4 : circlePoly A B D 0 [t4] = r0 := by
    rw [circlePoly_zero_eq]; exact onCircle2_imp_quadric C _ hp4
  have d1 : ∀ u : R, u ≠ t1 → circlePoly A B D 0 [u] = r0 →
      circlePoly A B D 1 [u, t1] = r0 := by
    intro u hne hu
    have hs := circlePoly_step0 A B D u t1 []
    rw [hu, z1, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q12 := d1 t2 h12.symm z2
  have q13 := d1 t3 h13.symm z3
  have q14 := d1 t4 h14.symm z4
  have d2 : ∀ u : R, u ≠ t2 → circlePoly A B D 1 [u, t1] = r0 →
      circlePoly A B D 2 [u, t2, t1] = r0 := by
    intro u hne hu
    have hs := circlePoly_step1 A B D u t2 [t1]
    rw [hu, q12, sub_self] at hs
    exact mul_left_cancel_zero (fun h => hne (sub_eq_zero_iff.mp h)) hs.symm
  have q23 := d2 t3 h23.symm q13
  have q24 := d2 t4 h24.symm q14
  have q34 : circlePoly A B D 3 [t4, t3, t2, t1] = r0 := by
    have hs := circlePoly_step2 A B D t4 t3 [t2, t1]
    rw [q24, q23, sub_self] at hs
    exact mul_left_cancel_zero (fun h => h34.symm (sub_eq_zero_iff.mp h)) hs.symm
  simp only [circlePoly] at q34
  rw [hSym_cons 0 t4, hSym_cons 0 t3, hSym_cons 0 t2, hSym_cons 0 t1,
      hSym_zero, hSym_zero, hSym_zero, hSym_zero, hSym_nil 0,
      mul_one, mul_one, mul_one, mul_one, add_zero] at q34
  have hpos : r0 <ᵣ t4 +ᵣ (t3 +ᵣ (t2 +ᵣ t1)) :=
    add_pos ht4 (add_pos ht3 (add_pos ht2 ht1))
  exact ne_of_gt hpos q34

/-! ## Section 5: Main Refutation Theorems for Smarandache's Problem 9 -/

/-- Explicit `n`-point configuration in `R^3` on the moment curve:
    `P_k = (k+1, (k+1)^2, (k+1)^3)` for `k ∈ Fin n`. -/
def config3 (n : Nat) (k : Fin n) : Point3 R :=
  moment3 (natCast (k.val + 1))

theorem config3_injective (n : Nat) : ∀ i j : Fin n, config3 (R := R) n i = config3 n j → i = j := by
  intro i j h
  have h1 : natCast (R := R) (i.val + 1) = natCast (j.val + 1) := congrArg Prod.fst h
  have hv : i.val + 1 = j.val + 1 := natCast_inj h1
  exact Fin.ext (Nat.succ.inj hv)

/-- **MAIN THEOREM 1 — Complete Refutation of Smarandache's Problem 9(a) (3D Spheres)**:
    For every `m ≥ 5` and every `n ∈ ℕ`, there exists an `n`-point configuration `P : Fin n → R³`
    that is injective, four-by-four non-coplanar, and has NO `m` distinct points lying on any sphere.
    Consequently, no minimum `n(m)` exists for any `m ≥ 5`. -/
theorem refutation_problem_9a (m : Nat) (hm : 5 ≤ m) (n : Nat) :
    ∃ P : Fin n → Point3 R,
      (∀ i j : Fin n, P i = P j → i = j) ∧
      (∀ i1 i2 i3 i4 : Fin n,
        i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 → i3 ≠ i4 →
        ¬ Coplanar4 (P i1) (P i2) (P i3) (P i4)) ∧
      (∀ S : Sphere3 R, ∀ idx : Fin m → Fin n,
        (∀ a b : Fin m, idx a = idx b → a = b) →
        ¬ (∀ a : Fin m, OnSphere3 S (P (idx a)))) := by
  refine ⟨config3 n, config3_injective n, ?_, ?_⟩
  · intro i1 i2 i3 i4 h12 h13 h14 h23 h24 h34
    have neC : ∀ {a b : Fin n}, a ≠ b → natCast (R := R) (a.val + 1) ≠ natCast (b.val + 1) := by
      intro a b hab heq
      exact hab (Fin.ext (Nat.succ.inj (natCast_inj heq)))
    exact moment3_non_coplanar (neC h12) (neC h13) (neC h14) (neC h23) (neC h24) (neC h34)
  · intro S idx hinj hall
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    let j2 : Fin m := ⟨2, by omega⟩
    let j3 : Fin m := ⟨3, by omega⟩
    let j4 : Fin m := ⟨4, by omega⟩
    have neT : ∀ {a b : Fin m}, a.val ≠ b.val →
        natCast (R := R) ((idx a).val + 1) ≠ natCast ((idx b).val + 1) := by
      intro a b hab heq
      have hidx : idx a = idx b := Fin.ext (Nat.succ.inj (natCast_inj heq))
      exact hab (congrArg Fin.val (hinj a b hidx))
    exact moment3_no_five_on_sphere S
      (neT (by simp [j0, j1] : j0.val ≠ j1.val))
      (neT (by simp [j0, j2] : j0.val ≠ j2.val))
      (neT (by simp [j0, j3] : j0.val ≠ j3.val))
      (neT (by simp [j0, j4] : j0.val ≠ j4.val))
      (neT (by simp [j1, j2] : j1.val ≠ j2.val))
      (neT (by simp [j1, j3] : j1.val ≠ j3.val))
      (neT (by simp [j1, j4] : j1.val ≠ j4.val))
      (neT (by simp [j2, j3] : j2.val ≠ j3.val))
      (neT (by simp [j2, j4] : j2.val ≠ j4.val))
      (neT (by simp [j3, j4] : j3.val ≠ j4.val))
      (hall j0) (hall j1) (hall j2) (hall j3) (hall j4)

/-- Explicit `n`-point configuration in `R^2` on the positive half-parabola:
    `Q_k = (k+1, (k+1)^2)` for `k ∈ Fin n`. -/
def config2 (n : Nat) (k : Fin n) : Point2 R :=
  parabola2 (natCast (k.val + 1))

theorem config2_injective (n : Nat) : ∀ i j : Fin n, config2 (R := R) n i = config2 n j → i = j := by
  intro i j h
  have h1 : natCast (R := R) (i.val + 1) = natCast (j.val + 1) := congrArg Prod.fst h
  exact Fin.ext (Nat.succ.inj (natCast_inj h1))

/-- **MAIN THEOREM 2 — Complete Refutation of Smarandache's Problem 9(c) (2D Circles)**:
    For every `m ≥ 4` and every `n ∈ ℕ`, there exists an `n`-point configuration `Q : Fin n → R²`
    that is injective, three-by-three non-collinear, and has NO `m` distinct points lying on any circle.
    Consequently, no minimum `n(m)` exists for any `m ≥ 4`. -/
theorem refutation_problem_9c (m : Nat) (hm : 4 ≤ m) (n : Nat) :
    ∃ Q : Fin n → Point2 R,
      (∀ i j : Fin n, Q i = Q j → i = j) ∧
      (∀ i1 i2 i3 : Fin n, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        ¬ Collinear3 (Q i1) (Q i2) (Q i3)) ∧
      (∀ C : Circle2 R, ∀ idx : Fin m → Fin n,
        (∀ a b : Fin m, idx a = idx b → a = b) →
        ¬ (∀ a : Fin m, OnCircle2 C (Q (idx a)))) := by
  refine ⟨config2 n, config2_injective n, ?_, ?_⟩
  · intro i1 i2 i3 h12 h13 h23
    have neC : ∀ {a b : Fin n}, a ≠ b → natCast (R := R) (a.val + 1) ≠ natCast (b.val + 1) := by
      intro a b hab heq
      exact hab (Fin.ext (Nat.succ.inj (natCast_inj heq)))
    exact parabola2_non_collinear (neC h12) (neC h13) (neC h23)
  · intro C idx hinj hall
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    let j2 : Fin m := ⟨2, by omega⟩
    let j3 : Fin m := ⟨3, by omega⟩
    have neT : ∀ {a b : Fin m}, a.val ≠ b.val →
        natCast (R := R) ((idx a).val + 1) ≠ natCast ((idx b).val + 1) := by
      intro a b hab heq
      have hidx : idx a = idx b := Fin.ext (Nat.succ.inj (natCast_inj heq))
      exact hab (congrArg Fin.val (hinj a b hidx))
    exact parabola2_no_four_pos_on_circle C
      (natCast_pos (Nat.succ_pos _)) (natCast_pos (Nat.succ_pos _))
      (natCast_pos (Nat.succ_pos _)) (natCast_pos (Nat.succ_pos _))
      (neT (by simp [j0, j1] : j0.val ≠ j1.val))
      (neT (by simp [j0, j2] : j0.val ≠ j2.val))
      (neT (by simp [j0, j3] : j0.val ≠ j3.val))
      (neT (by simp [j1, j2] : j1.val ≠ j2.val))
      (neT (by simp [j1, j3] : j1.val ≠ j3.val))
      (neT (by simp [j2, j3] : j2.val ≠ j3.val))
      (hall j0) (hall j1) (hall j2) (hall j3)

/-! ### Section 5b: Pigeonhole & Problem 9(b) for Polyhedra / Cubes -/

private def countP {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

private def sumCounts {α : Type} (f : α → Nat) (l : List α) : Nat → Nat
  | 0 => 0
  | F + 1 => countP (fun x => f x == F) l + sumCounts f l F

private theorem sumCounts_cons_ge {α : Type} (f : α → Nat) (x : α) (xs : List α)
    (F : Nat) (hge : F ≤ f x) :
    sumCounts f (x :: xs) F = sumCounts f xs F := by
  induction F with
  | zero => rfl
  | succ k ih =>
    simp only [sumCounts, countP]
    have hne : (f x == k) = false := by
      cases h : (f x == k)
      · rfl
      · have := beq_iff_eq.mp h; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [ih (by omega)]

private theorem sumCounts_cons_lt {α : Type} (f : α → Nat) (x : α) (xs : List α)
    (F : Nat) (hx : f x < F) :
    sumCounts f (x :: xs) F = 1 + sumCounts f xs F := by
  induction F with
  | zero => omega
  | succ F ih =>
    simp only [sumCounts, countP]
    by_cases heq : f x = F
    · have h1 : (f x == F) = true := beq_iff_eq.mpr heq
      simp only [h1, ↓reduceIte]
      rw [sumCounts_cons_ge f x xs F (by omega)]
      omega
    · have h1 : (f x == F) = false := by
        cases h : (f x == F)
        · rfl
        · exact False.elim (heq (beq_iff_eq.mp h))
      simp only [h1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [ih (by omega)]
      omega

private theorem sumCounts_nil {α : Type} (f : α → Nat) (F : Nat) :
    sumCounts f ([] : List α) F = 0 := by
  induction F with
  | zero => rfl
  | succ k ih => simp only [sumCounts, countP, ih]

private theorem sumCounts_eq_length {α : Type} (f : α → Nat) (F : Nat) (l : List α)
    (hbd : ∀ x, x ∈ l → f x < F) :
    sumCounts f l F = l.length := by
  induction l with
  | nil => exact sumCounts_nil f F
  | cons x xs ih =>
    rw [sumCounts_cons_lt f x xs F (hbd x (List.Mem.head xs))]
    rw [ih (fun y hy => hbd y (List.Mem.tail x hy))]
    simp only [List.length]; omega

private theorem exists_bucket_ge {α : Type} (f : α → Nat) (l : List α) (F k : Nat)
    (hsum : F * k + 1 ≤ sumCounts f l F) :
    ∃ c : Nat, c < F ∧ k + 1 ≤ countP (fun x => f x == c) l := by
  induction F with
  | zero => simp only [sumCounts] at hsum; omega
  | succ F ih =>
    simp only [sumCounts] at hsum
    by_cases hge : k + 1 ≤ countP (fun x => f x == F) l
    · exact ⟨F, Nat.lt_succ_self F, hge⟩
    · have hrest : F * k + 1 ≤ sumCounts f l F := by
        have hmul : (F + 1) * k = F * k + k := Nat.succ_mul F k
        omega
      rcases ih hrest with ⟨c, hc, hcnt⟩
      exact ⟨c, Nat.lt_succ_of_lt hc, hcnt⟩

private theorem filter_length_eq_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = countP p l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter, countP]
    cases p x <;> simp [ih] <;> omega

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) {l : List α} (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    rw [hf y x hfy] at hy
    exact hnd.1 hy

private theorem finList_spec (m : Nat) :
    ∃ l : List (Fin m), l.length = m ∧ l.Nodup := by
  induction m with
  | zero => exact ⟨[], rfl, List.nodup_nil⟩
  | succ m ih =>
    rcases ih with ⟨l, hlen, hnd⟩
    let lift : Fin m → Fin (m + 1) := fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    refine ⟨top :: l.map lift, ?_, ?_⟩
    · simp [hlen]
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
        have hval : x.val = m := congrArg Fin.val hx
        omega
      · exact nodup_map_inj lift (fun a b hab => Fin.ext (congrArg (Fin.val (n := m + 1)) hab)) hnd

/-- Pigeonhole principle for `Fin m → Fin F` with `m ≥ 3*F + 1`:
    some fiber has 4 pairwise distinct elements. -/
theorem pigeonhole_four {m F : Nat} (hm : 3 * F + 1 ≤ m) (f : Fin m → Fin F) :
    ∃ c : Fin F, ∃ a1 a2 a3 a4 : Fin m,
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      f a1 = c ∧ f a2 = c ∧ f a3 = c ∧ f a4 = c := by
  rcases finList_spec m with ⟨l, hlen, hnd⟩
  have hsum : sumCounts (fun x : Fin m => (f x).val) l F = m := by
    rw [sumCounts_eq_length (fun x => (f x).val) F l (fun x _ => (f x).isLt), hlen]
  have hge : F * 3 + 1 ≤ sumCounts (fun x : Fin m => (f x).val) l F := by
    rw [hsum, Nat.mul_comm]; exact hm
  rcases exists_bucket_ge (fun x : Fin m => (f x).val) l F 3 hge with ⟨c, hc, hcnt⟩
  let p : Fin m → Bool := fun x => (f x).val == c
  have hflen : 4 ≤ (l.filter p).length := by rw [filter_length_eq_countP]; exact hcnt
  have hfnd : (l.filter p).Nodup := hnd.filter p
  generalize hfl : l.filter p = fl at hflen hfnd
  match fl, hflen, hfnd, hfl with
  | a1 :: a2 :: a3 :: a4 :: rest, _, hfnd, hfl =>
    have hmem : ∀ x, x ∈ a1 :: a2 :: a3 :: a4 :: rest → f x = ⟨c, hc⟩ := by
      intro x hx
      rw [← hfl] at hx
      have hp : p x = true := (List.mem_filter.mp hx).2
      exact Fin.ext (beq_iff_eq.mp hp)
    rw [List.nodup_cons] at hfnd
    rcases hfnd with ⟨h1not, hfnd2⟩
    rw [List.nodup_cons] at hfnd2
    rcases hfnd2 with ⟨h2not, hfnd3⟩
    rw [List.nodup_cons] at hfnd3
    rcases hfnd3 with ⟨h3not, _⟩
    refine ⟨⟨c, hc⟩, a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_, ?_,
      hmem a1 (by simp), hmem a2 (by simp), hmem a3 (by simp), hmem a4 (by simp)⟩
    · intro h; exact h1not (by rw [h]; simp)
    · intro h; exact h1not (by rw [h]; simp)
    · intro h; exact h1not (by rw [h]; simp)
    · intro h; exact h2not (by rw [h]; simp)
    · intro h; exact h2not (by rw [h]; simp)
    · intro h; exact h3not (by rw [h]; simp)

/-- **MAIN THEOREM 3 — Refutation of Smarandache's Problem 9(b) for Any Polyhedron / Union of `F` Planes**:
    For every `F ∈ ℕ`, every `m ≥ 3*F + 1`, and every `n ∈ ℕ`, the `n`-point moment curve
    configuration `P : Fin n → R³` is injective, four-by-four non-coplanar, and has NO `m`
    distinct points lying on ANY union of `F` planes (in particular, `m ≥ 19` for any cube, `F = 6`). -/
theorem refutation_problem_9b_polyhedra (F m : Nat) (hm : 3 * F + 1 ≤ m) (n : Nat) :
    ∃ P : Fin n → Point3 R,
      (∀ i j : Fin n, P i = P j → i = j) ∧
      (∀ i1 i2 i3 i4 : Fin n,
        i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 → i3 ≠ i4 →
        ¬ Coplanar4 (P i1) (P i2) (P i3) (P i4)) ∧
      (∀ planes : Fin F → Plane3 R, ∀ idx : Fin m → Fin n,
        (∀ a b : Fin m, idx a = idx b → a = b) →
        ¬ (∀ a : Fin m, ∃ f : Fin F, OnPlane3 (planes f) (P (idx a)))) := by
  refine ⟨config3 n, config3_injective n, ?_, ?_⟩
  · intro i1 i2 i3 i4 h12 h13 h14 h23 h24 h34
    have neC : ∀ {a b : Fin n}, a ≠ b → natCast (R := R) (a.val + 1) ≠ natCast (b.val + 1) := by
      intro a b hab heq
      exact hab (Fin.ext (Nat.succ.inj (natCast_inj heq)))
    exact moment3_non_coplanar (neC h12) (neC h13) (neC h14) (neC h23) (neC h24) (neC h34)
  · intro planes idx hinj hall
    have hchoice : ∃ face : Fin m → Fin F,
        ∀ a : Fin m, OnPlane3 (planes (face a)) (config3 (R := R) n (idx a)) :=
      ⟨fun a => Classical.choose (hall a), fun a => Classical.choose_spec (hall a)⟩
    rcases hchoice with ⟨face, hface⟩
    rcases pigeonhole_four hm face with ⟨c, a1, a2, a3, a4, h12, h13, h14, h23, h24, h34,
      hf1, hf2, hf3, hf4⟩
    have neT : ∀ {a b : Fin m}, a ≠ b →
        natCast (R := R) ((idx a).val + 1) ≠ natCast ((idx b).val + 1) := by
      intro a b hab heq
      exact hab (hinj a b (Fin.ext (Nat.succ.inj (natCast_inj heq))))
    have hcop : Coplanar4 (config3 (R := R) n (idx a1)) (config3 (R := R) n (idx a2))
                          (config3 (R := R) n (idx a3)) (config3 (R := R) n (idx a4)) := by
      refine ⟨planes c, ?_, ?_, ?_, ?_⟩
      · rw [← hf1]; exact hface a1
      · rw [← hf2]; exact hface a2
      · rw [← hf3]; exact hface a3
      · rw [← hf4]; exact hface a4
    exact moment3_non_coplanar (neT h12) (neT h13) (neT h14) (neT h23) (neT h24) (neT h34) hcop

/-- Corollary for any **Cube** (`F = 6` faces): for every `m ≥ 19` and `n ∈ ℕ`,
    no `m` distinct points of `config3 n` lie on the 6 boundary planes of any cube. -/
theorem refutation_problem_9b_cube (m : Nat) (hm : 19 ≤ m) (n : Nat) :
    ∃ P : Fin n → Point3 R,
      (∀ i j : Fin n, P i = P j → i = j) ∧
      (∀ i1 i2 i3 i4 : Fin n,
        i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 → i3 ≠ i4 →
        ¬ Coplanar4 (P i1) (P i2) (P i3) (P i4)) ∧
      (∀ planes : Fin 6 → Plane3 R, ∀ idx : Fin m → Fin n,
        (∀ a b : Fin m, idx a = idx b → a = b) →
        ¬ (∀ a : Fin m, ∃ f : Fin 6, OnPlane3 (planes f) (P (idx a)))) :=
  refutation_problem_9b_polyhedra 6 m hm n

end RingBasics

/-! ## Section 6: Concrete Axiom-Free Instantiation on `Int` -/

instance : OrderedCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  lt := (· < ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  lt_irrefl := Int.lt_irrefl
  lt_trans := Int.lt_trans
  lt_trichotomy := Int.lt_trichotomy
  add_lt_add_left := fun h c => Int.add_lt_add_left h c
  mul_pos := Int.mul_pos
  zero_lt_one := by decide

/-- Concrete instantiation of Problem 9(a) over `ℤ³`. -/
theorem refutation_problem_9a_int (m : Nat) (hm : 5 ≤ m) (n : Nat) :
    ∃ P : Fin n → Point3 Int,
      (∀ i j : Fin n, P i = P j → i = j) ∧
      (∀ i1 i2 i3 i4 : Fin n,
        i1 ≠ i2 → i1 ≠ i3 → i1 ≠ i4 → i2 ≠ i3 → i2 ≠ i4 → i3 ≠ i4 →
        ¬ Coplanar4 (P i1) (P i2) (P i3) (P i4)) ∧
      (∀ S : Sphere3 Int, ∀ idx : Fin m → Fin n,
        (∀ a b : Fin m, idx a = idx b → a = b) →
        ¬ (∀ a : Fin m, OnSphere3 S (P (idx a)))) :=
  refutation_problem_9a (R := Int) m hm n

/-- Concrete instantiation of Problem 9(c) over `ℤ²`. -/
theorem refutation_problem_9c_int (m : Nat) (hm : 4 ≤ m) (n : Nat) :
    ∃ Q : Fin n → Point2 Int,
      (∀ i j : Fin n, Q i = Q j → i = j) ∧
      (∀ i1 i2 i3 : Fin n, i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        ¬ Collinear3 (Q i1) (Q i2) (Q i3)) ∧
      (∀ C : Circle2 Int, ∀ idx : Fin m → Fin n,
        (∀ a b : Fin m, idx a = idx b → a = b) →
        ¬ (∀ a : Fin m, OnCircle2 C (Q (idx a)))) :=
  refutation_problem_9c (R := Int) m hm n

end SmarandacheProblem9

#print axioms SmarandacheProblem9.moment3_non_coplanar
#print axioms SmarandacheProblem9.moment3_no_five_on_sphere
#print axioms SmarandacheProblem9.parabola2_non_collinear
#print axioms SmarandacheProblem9.parabola2_no_four_pos_on_circle
#print axioms SmarandacheProblem9.refutation_problem_9a
#print axioms SmarandacheProblem9.refutation_problem_9c
#print axioms SmarandacheProblem9.refutation_problem_9b_polyhedra
#print axioms SmarandacheProblem9.refutation_problem_9b_cube
#print axioms SmarandacheProblem9.refutation_problem_9a_int
#print axioms SmarandacheProblem9.refutation_problem_9c_int

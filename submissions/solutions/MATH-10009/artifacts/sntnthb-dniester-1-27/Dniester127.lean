/-!
# Resolution of Dniester Notebook Problem 1.27 (A. T. Gainov)

Problem 1.27 (A. T. Gainov, *The Dniester Notebook*, 4th edition, 1993):
"Is it possible to define by a finite number of identities the variety of
power-commutative algebras over a field of characteristic 0?"

Answer: **No.**

For every integer `n ≥ 2` and every field `F` of characteristic `0`, we construct
an explicit graded non-associative `F`-algebra `A_n` (commutative in degrees `≤ 2n`,
with a 1-dimensional skew-symmetric top component at degree `2n + 1`) such that:
1. `A_n` satisfies every power-commutative identity `u(x) * v(x) = v(x) * u(x)`
   of total degree `deg(u) + deg(v) ≤ 2n`, and hence satisfies every polynomial
   identity of total degree `≤ 2n` of the variety of power-commutative algebras;
2. `A_n` is not power-commutative: at degree `2n + 1`,
   `P_n(e_1) * P_{n+1}(e_1) ≠ P_{n+1}(e_1) * P_n(e_1)`.

Consequently, no finite set of polynomial identities over any field of
characteristic `0` can define the variety of power-commutative algebras.
-/

set_option autoImplicit false

universe u v

namespace Dniester127

/-! ## Section 1: Fields of Characteristic 0 and Non-Associative Algebras -/

class CharZeroField (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  neg_add : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a : F, a ≠ zero → mul a (inv a) = one
  natCast_ne_zero : ∀ n : Nat, n ≠ 0 →
    Nat.rec zero (fun _ acc => add acc one) n ≠ zero

namespace CharZeroField

variable {F : Type u} [CharZeroField F]

def sub (a b : F) : F := add a (neg b)

def natCast : Nat → F
  | 0 => zero
  | n + 1 => add (natCast n) one

def fpow (a : F) : Nat → F
  | 0 => one
  | n + 1 => mul a (fpow a n)

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_neg (a : F) : add a (neg a) = zero := by
  rw [add_comm, neg_add]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_zero : neg (zero : F) = zero := by
  have h : add (zero : F) (neg zero) = add zero zero := by
    rw [add_neg, zero_add]
  exact add_left_cancel h

theorem neg_neg (a : F) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by
    rw [add_neg, neg_add]
  exact add_left_cancel h

theorem neg_add_distrib (a b : F) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg]
    have h2 : add (add a b) (add (neg a) (neg b)) = add (add a (neg a)) (add b (neg b)) := by
      rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a) b, ← add_assoc]
    rw [h2, add_neg, add_neg, zero_add]
  exact add_left_cancel h

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : F) : sub a a = zero := add_neg a

theorem sub_zero (a : F) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : F) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem sub_eq_zero {a b : F} (h : sub a b = zero) : a = b := by
  unfold sub at h
  have h1 : add (add a (neg b)) b = add zero b := congrArg (fun t => add t b) h
  rw [add_assoc, neg_add, add_zero, zero_add] at h1
  exact h1

theorem eq_of_sub_eq_zero {a b : F} : sub a b = zero ↔ a = b :=
  ⟨sub_eq_zero, fun h => h ▸ sub_self a⟩

theorem mul_sub (a b c : F) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : F) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem neg_sub (a b : F) : neg (sub a b) = sub b a := by
  unfold sub; rw [neg_add_distrib, neg_neg, add_comm]

theorem add_sub_assoc (a b c : F) : add a (sub b c) = sub (add a b) c := by
  unfold sub; rw [add_assoc]

theorem sub_add_eq_sub_sub (a b c : F) : sub a (add b c) = sub (sub a b) c := by
  unfold sub; rw [neg_add_distrib, ← add_assoc]

theorem sub_sub_eq_add_sub (a b c : F) : sub (sub a b) c = sub a (add b c) :=
  (sub_add_eq_sub_sub a b c).symm

theorem add_comm_mid (a b c d : F) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem sub_add_sub (a b c d : F) :
    add (sub a b) (sub c d) = sub (add a c) (add b d) := by
  unfold sub
  rw [add_comm_mid, neg_add_distrib]

theorem sub_sub_sub (a b c d : F) :
    sub (sub a b) (sub c d) = sub (add a d) (add b c) := by
  unfold sub
  rw [neg_add_distrib, neg_neg, add_comm (neg c) d, add_comm_mid, ← neg_add_distrib]

theorem inv_mul_cancel {a b : F} (ha : a ≠ zero) (h : mul a b = zero) : b = zero := by
  have h1 : mul (inv a) (mul a b) = mul (inv a) zero := congrArg (mul (inv a)) h
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv a ha, one_mul, mul_zero] at h1
  exact h1

theorem natCast_eq_rec (n : Nat) :
    (natCast n : F) = Nat.rec zero (fun _ acc => add acc one) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natCast]; rw [ih]

theorem natCast_ne_zero' (n : Nat) (hn : n ≠ 0) : (natCast n : F) ≠ zero := by
  rw [natCast_eq_rec]
  exact natCast_ne_zero n hn

theorem natCast_add (m n : Nat) : (natCast (m + n) : F) = add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, natCast, ih, natCast, add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : F) = mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, left_distrib, mul_one]

theorem two_mul (a : F) : mul (natCast 2) a = add a a := by
  simp only [natCast, zero_add, right_distrib, one_mul]

theorem mul_two (a : F) : mul a (natCast 2) = add a a := by
  rw [mul_comm, two_mul]

theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = mul (fpow a m) (fpow a n) := by
  induction m with
  | zero => simp [fpow, one_mul]
  | succ k ih =>
    rw [Nat.succ_add, fpow, fpow, ih, mul_assoc]

/-! ### Finite sums over ranges `[a, b)` -/

def sumAux (f : Nat → F) : Nat → Nat → F
  | _, 0 => zero
  | a, k + 1 => add (sumAux f a k) (f (a + k))

def sumRange (a b : Nat) (f : Nat → F) : F :=
  sumAux f a (b - a)

theorem sumAux_zero (a : Nat) (f : Nat → F) : sumAux f a 0 = zero := rfl

theorem sumAux_succ (a k : Nat) (f : Nat → F) :
    sumAux f a (k + 1) = add (sumAux f a k) (f (a + k)) := rfl

theorem sumAux_succ_left (a k : Nat) (f : Nat → F) :
    sumAux f a (k + 1) = add (f a) (sumAux f (a + 1) k) := by
  induction k with
  | zero => simp [sumAux, zero_add, add_zero]
  | succ m ih =>
    rw [sumAux_succ, ih, sumAux_succ, add_assoc]
    have h : a + (m + 1) = a + 1 + m := by omega
    rw [h]

theorem sumAux_congr (a len : Nat) {f g : Nat → F}
    (h : ∀ i, i < len → f (a + i) = g (a + i)) :
    sumAux f a len = sumAux g a len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sumAux_succ, sumAux_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_congr (a b : Nat) {f g : Nat → F}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    sumRange a b f = sumRange a b g := by
  unfold sumRange
  apply sumAux_congr
  intro i hi
  exact h (a + i) (by omega) (by omega)

theorem sumRange_empty {a b : Nat} (h : b ≤ a) (f : Nat → F) :
    sumRange a b f = zero := by
  unfold sumRange
  have h0 : b - a = 0 := by omega
  rw [h0]; rfl

theorem sumAux_zero_fun (a len : Nat) : sumAux (fun _ => (zero : F)) a len = zero := by
  induction len with
  | zero => rfl
  | succ k ih => rw [sumAux_succ, ih, zero_add]

theorem sumRange_zero_fun (a b : Nat) {f : Nat → F}
    (h : ∀ k, a ≤ k → k < b → f k = zero) : sumRange a b f = zero := by
  rw [sumRange_congr a b h]
  exact sumAux_zero_fun a (b - a)

theorem sumAux_add (a len : Nat) (f g : Nat → F) :
    sumAux (fun k => add (f k) (g k)) a len = add (sumAux f a len) (sumAux g a len) := by
  induction len with
  | zero => simp [sumAux, zero_add]
  | succ k ih =>
    rw [sumAux_succ, sumAux_succ, sumAux_succ, ih, add_comm_mid]

theorem sumRange_add (a b : Nat) (f g : Nat → F) :
    sumRange a b (fun k => add (f k) (g k)) = add (sumRange a b f) (sumRange a b g) :=
  sumAux_add a (b - a) f g

theorem sumAux_neg (a len : Nat) (f : Nat → F) :
    sumAux (fun k => neg (f k)) a len = neg (sumAux f a len) := by
  induction len with
  | zero => simp [sumAux, neg_zero]
  | succ k ih =>
    rw [sumAux_succ, sumAux_succ, ih, neg_add_distrib]

theorem sumRange_neg (a b : Nat) (f : Nat → F) :
    sumRange a b (fun k => neg (f k)) = neg (sumRange a b f) :=
  sumAux_neg a (b - a) f

theorem sumRange_sub (a b : Nat) (f g : Nat → F) :
    sumRange a b (fun k => sub (f k) (g k)) = sub (sumRange a b f) (sumRange a b g) := by
  unfold sub
  rw [sumRange_add, sumRange_neg]

theorem sumAux_mul_left (c : F) (a len : Nat) (f : Nat → F) :
    sumAux (fun k => mul c (f k)) a len = mul c (sumAux f a len) := by
  induction len with
  | zero => simp [sumAux, mul_zero]
  | succ k ih =>
    rw [sumAux_succ, sumAux_succ, ih, left_distrib]

theorem sumRange_mul_left (c : F) (a b : Nat) (f : Nat → F) :
    sumRange a b (fun k => mul c (f k)) = mul c (sumRange a b f) :=
  sumAux_mul_left c a (b - a) f

theorem sumRange_mul_right (c : F) (a b : Nat) (f : Nat → F) :
    sumRange a b (fun k => mul (f k) c) = mul (sumRange a b f) c := by
  rw [sumRange_congr a b (fun k _ _ => mul_comm (f k) c), sumRange_mul_left, mul_comm]

theorem sumRange_succ_right {a b : Nat} (h : a ≤ b) (f : Nat → F) :
    sumRange a (b + 1) f = add (sumRange a b f) (f b) := by
  unfold sumRange
  have h1 : b + 1 - a = (b - a) + 1 := by omega
  have h2 : a + (b - a) = b := by omega
  rw [h1, sumAux_succ, h2]

theorem sumRange_succ_left {a b : Nat} (h : a < b) (f : Nat → F) :
    sumRange a b f = add (f a) (sumRange (a + 1) b f) := by
  unfold sumRange
  have h1 : b - a = (b - (a + 1)) + 1 := by omega
  rw [h1, sumAux_succ_left]

theorem sumRange_shift (a b d : Nat) (f : Nat → F) :
    sumRange (a + d) (b + d) f = sumRange a b (fun k => f (k + d)) := by
  unfold sumRange
  have h1 : b + d - (a + d) = b - a := by omega
  rw [h1]
  induction (b - a) with
  | zero => rfl
  | succ k ih =>
    rw [sumAux_succ, sumAux_succ, ih]
    have h2 : a + d + k = a + k + d := by omega
    rw [h2]

theorem sumRange_split {a c b : Nat} (hac : a ≤ c) (hcb : c ≤ b) (f : Nat → F) :
    sumRange a b f = add (sumRange a c f) (sumRange c b f) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hc; simp [sumRange, sumAux, zero_add]
  | succ m ih =>
    by_cases hcm : c ≤ m
    · rw [sumRange_succ_right (by omega), sumRange_succ_right hcm, ih hcm, add_assoc]
    · have hc : c = m + 1 := by omega
      subst hc
      rw [sumRange_empty (Nat.le_refl _), add_zero]

theorem sumRange_single {a b k : Nat} (hak : a ≤ k) (hkb : k < b)
    (f : Nat → F) (h0 : ∀ j, a ≤ j → j < b → j ≠ k → f j = zero) :
    sumRange a b f = f k := by
  rw [sumRange_split hak (by omega : k ≤ b)]
  rw [sumRange_zero_fun a k (fun j hj1 hj2 => h0 j hj1 (by omega) (by omega))]
  rw [zero_add, sumRange_succ_left hkb]
  rw [sumRange_zero_fun (k + 1) b (fun j hj1 hj2 => h0 j (by omega) hj2 (by omega))]
  rw [add_zero]

end CharZeroField

/-! ### Non-Associative `F`-Algebras -/

structure Alg (F : Type u) [CharZeroField F] where
  Carrier : Type v
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : F → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (CharZeroField.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (CharZeroField.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul CharZeroField.one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_mul : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  mul_smul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)

/-! ## Section 2: Commutative Binary Trees `CTree` -/

inductive CTree : Type
  | leaf : CTree
  | node : CTree → CTree → CTree
  deriving DecidableEq

namespace CTree

def deg : CTree → Nat
  | leaf => 1
  | node l r => deg l + deg r

theorem deg_pos (t : CTree) : 1 ≤ deg t := by
  induction t with
  | leaf => exact Nat.le_refl 1
  | node l r ihl _ => simp [deg]; omega

theorem deg_eq_one_iff (t : CTree) : deg t = 1 ↔ t = leaf := by
  cases t with
  | leaf => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | node l r =>
    have hl := deg_pos l
    have hr := deg_pos r
    constructor
    · intro h; simp [deg] at h; omega
    · intro h; cases h

def cmp : CTree → CTree → Ordering
  | leaf, leaf => .eq
  | leaf, node _ _ => .lt
  | node _ _, leaf => .gt
  | node l1 r1, node l2 r2 =>
    match compare (deg l1 + deg r1) (deg l2 + deg r2) with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match cmp l1 l2 with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmp r1 r2

def le (a b : CTree) : Bool :=
  match cmp a b with
  | .gt => false
  | _ => true

def mkNode (a b : CTree) : CTree :=
  if le a b then node a b else node b a

theorem deg_mkNode (a b : CTree) : deg (mkNode a b) = deg a + deg b := by
  unfold mkNode
  split <;> simp [deg, Nat.add_comm]

theorem mkNode_leaf_left (t : CTree) : mkNode leaf t = node leaf t := by
  unfold mkNode le
  cases t <;> rfl

def P : Nat → CTree
  | 0 => leaf
  | 1 => leaf
  | k + 2 => node leaf (P (k + 1))

theorem deg_P : ∀ k : Nat, 1 ≤ k → deg (P k) = k
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | k + 2, _ => by
    simp only [P, deg]
    rw [deg_P (k + 1) (by omega)]
    omega

def applyL : Nat → CTree → CTree
  | 0, w => w
  | r + 1, w => node leaf (applyL r w)

theorem deg_applyL (r : Nat) (w : CTree) : deg (applyL r w) = r + deg w := by
  induction r with
  | zero => simp [applyL]
  | succ k ih => simp [applyL, deg, ih]; omega

theorem applyL_P (r k : Nat) (hk : 1 ≤ k) : applyL r (P k) = P (r + k) := by
  induction r with
  | zero => simp [applyL]
  | succ m ih =>
    simp only [applyL, ih]
    have h : m + 1 + k = (m + k - 1) + 2 := by omega
    have h2 : m + k = (m + k - 1) + 1 := by omega
    rw [h, P, ← h2]

theorem applyL_add (r s : Nat) (w : CTree) : applyL (r + s) w = applyL r (applyL s w) := by
  induction r with
  | zero => simp [applyL]
  | succ m ih =>
    rw [Nat.succ_add, applyL, applyL, ih]

theorem P_ne_applyL_of_lt_deg {k r : Nat} {w : CTree} (hk : 1 ≤ k) (h : k < r + deg w) :
    P k ≠ applyL r w := by
  intro heq
  have hd := congrArg deg heq
  rw [deg_P k hk, deg_applyL] at hd
  omega

theorem P_eq_leaf_iff {k : Nat} (hk : 1 ≤ k) : P k = leaf ↔ k = 1 := by
  constructor
  · intro h
    have hd := congrArg deg h
    rw [deg_P k hk] at hd
    exact hd
  · intro h; subst h; rfl

end CTree

/-! ## Section 3: The Algebra `A_n` -/

section AlgebraAn

variable {F : Type u} [CharZeroField F]
open CharZeroField CTree

def lstar (v : CTree → F) (w : CTree) : F :=
  v (CTree.node CTree.leaf w)

def lstarPow : Nat → (CTree → F) → (CTree → F)
  | 0, v => v
  | r + 1, v => lstarPow r (lstar v)

omit [CharZeroField F] in
theorem lstarPow_apply (r : Nat) (v : CTree → F) (w : CTree) :
    lstarPow r v w = v (applyL r w) := by
  induction r generalizing v with
  | zero => rfl
  | succ m ih =>
    simp only [lstarPow, ih, lstar]
    rfl

omit [CharZeroField F] in
theorem lstarPow_add (r s : Nat) (v : CTree → F) :
    lstarPow (r + s) v = lstarPow r (lstarPow s v) := by
  funext w
  rw [lstarPow_apply, lstarPow_apply, lstarPow_apply, Nat.add_comm, applyL_add]

omit [CharZeroField F] in
theorem lstarPow_succ_right (r : Nat) (v : CTree → F) :
    lstarPow (r + 1) v = lstar (lstarPow r v) := by
  funext w
  rw [lstarPow_apply, lstar, lstarPow_apply]
  have h : applyL r (node leaf w) = applyL (r + 1) w := by
    have h1 : node leaf w = applyL 1 w := rfl
    rw [h1, ← applyL_add]
  rw [h]

def mulTree (n : Nat) (a b : CTree → F) (t : CTree) : F :=
  if CTree.deg t > 2 * n then zero
  else match t with
    | CTree.leaf => zero
    | CTree.node u v =>
      if u = v then mul (natCast 2) (mul (a u) (b u))
      else add (mul (a u) (b v)) (mul (a v) (b u))

theorem mulTree_comm (n : Nat) (a b : CTree → F) :
    mulTree n a b = mulTree n b a := by
  funext t
  cases t with
  | leaf =>
    unfold mulTree; split <;> rfl
  | node u v =>
    unfold mulTree
    split
    · rfl
    · simp only
      split
      · rw [mul_comm (a u) (b u)]
      · rw [mul_comm (a u) (b v), mul_comm (a v) (b u), add_comm]

theorem mulTree_add_left (n : Nat) (a1 a2 b : CTree → F) :
    mulTree n (fun t => add (a1 t) (a2 t)) b =
    fun t => add (mulTree n a1 b t) (mulTree n a2 b t) := by
  funext t
  cases t with
  | leaf =>
    unfold mulTree; split <;> rw [zero_add]
  | node u v =>
    unfold mulTree
    split
    · rw [zero_add]
    · simp only
      split
      · rw [right_distrib, left_distrib]
      · rw [right_distrib, right_distrib, add_comm_mid]

theorem mulTree_add_right (n : Nat) (a b1 b2 : CTree → F) :
    mulTree n a (fun t => add (b1 t) (b2 t)) =
    fun t => add (mulTree n a b1 t) (mulTree n a b2 t) := by
  rw [mulTree_comm, mulTree_add_left]
  funext t
  rw [mulTree_comm n b1 a, mulTree_comm n b2 a]

theorem mulTree_smul_left (n : Nat) (c : F) (a b : CTree → F) :
    mulTree n (fun t => mul c (a t)) b = fun t => mul c (mulTree n a b t) := by
  funext t
  cases t with
  | leaf =>
    unfold mulTree; split <;> rw [mul_zero]
  | node u v =>
    unfold mulTree
    split
    · rw [mul_zero]
    · simp only
      split
      · rw [← mul_assoc, ← mul_assoc, mul_comm (natCast 2) c, mul_assoc, mul_assoc]
      · rw [left_distrib, mul_assoc, mul_assoc]

theorem mulTree_smul_right (n : Nat) (c : F) (a b : CTree → F) :
    mulTree n a (fun t => mul c (b t)) = fun t => mul c (mulTree n a b t) := by
  rw [mulTree_comm, mulTree_smul_left]
  funext t
  rw [mulTree_comm n b a]

theorem lstar_mulTree (n : Nat) (a b : CTree → F) (w : CTree) (hw : CTree.deg w < 2 * n) :
    lstar (mulTree n a b) w = add (mul (a leaf) (b w)) (mul (b leaf) (a w)) := by
  unfold lstar mulTree
  have hd : ¬ (deg (node leaf w) > 2 * n) := by simp [deg]; omega
  simp only [hd, ite_false]
  by_cases h : leaf = w
  · subst h
    simp only [ite_true]
    rw [two_mul, mul_comm (b leaf) (a leaf)]
  · simp only [h, ite_false]
    rw [mul_comm (a w) (b leaf)]

def evalD : Nat → (CTree → F) → F
  | 0, _ => zero
  | 1, v => v (P 2)
  | m + 2, v =>
      sub (neg (v (node (P (m + 2)) (P (m + 2)))))
        (sumRange 2 (m + 2) (fun k =>
          if _hk : 2 ≤ k then
            evalD (m + 2 - k + 1) (fun w => v (node (P k) (applyL (k - 2) w)))
          else zero))
termination_by m _ => m
decreasing_by omega

def evalS : Nat → (CTree → F) → F
  | 0, _ => zero
  | 1, v => evalD 1 v
  | m + 2, v => add (evalS (m + 1) (lstarPow 2 v)) (evalD (m + 2) v)

def beta (n : Nat) (a b : CTree → F) : F :=
  sumRange 1 (n + 1) (fun k =>
    sub (mul (a (P k)) (evalS (n - k + 1) (lstarPow (k - 1) b)))
        (mul (b (P k)) (evalS (n - k + 1) (lstarPow (k - 1) a))))

theorem evalD_zero_eq (v : CTree → F) : evalD 0 v = zero := by
  unfold evalD; rfl

theorem evalD_one_eq (v : CTree → F) : evalD 1 v = v (P 2) := by
  unfold evalD; rfl

theorem evalD_succ_succ (m : Nat) (v : CTree → F) :
    evalD (m + 2) v =
      sub (neg (v (node (P (m + 2)) (P (m + 2)))))
        (sumRange 2 (m + 2) (fun k =>
          evalD (m + 2 - k + 1) (fun w => v (node (P k) (applyL (k - 2) w))))) := by
  conv => lhs; unfold evalD
  congr 1
  apply sumRange_congr
  intro k hk1 _
  simp only [hk1, dite_true]

theorem evalD_congr : ∀ (m : Nat) (v1 v2 : CTree → F),
    (∀ t, deg t = 2 * m → v1 t = v2 t) → evalD m v1 = evalD m v2
  | 0, v1, v2, _ => by rw [evalD_zero_eq, evalD_zero_eq]
  | 1, v1, v2, h => by rw [evalD_one_eq, evalD_one_eq]; exact h (P 2) rfl
  | m + 2, v1, v2, h => by
    rw [evalD_succ_succ, evalD_succ_succ]
    have h1 : v1 (node (P (m + 2)) (P (m + 2))) = v2 (node (P (m + 2)) (P (m + 2))) := by
      apply h
      simp only [deg]
      rw [deg_P (m + 2) (by omega)]
      omega
    rw [h1]
    congr 1
    apply sumRange_congr
    intro k hk1 hk2
    apply evalD_congr (m + 2 - k + 1)
    intro w hw
    apply h
    simp only [deg]
    rw [deg_P k (by omega), deg_applyL]
    omega
termination_by m _ _ _ => m
decreasing_by omega

theorem evalD_add : ∀ (m : Nat) (v1 v2 : CTree → F),
    evalD m (fun t => add (v1 t) (v2 t)) = add (evalD m v1) (evalD m v2)
  | 0, _, _ => by rw [evalD_zero_eq, evalD_zero_eq, evalD_zero_eq, zero_add]
  | 1, _, _ => by rw [evalD_one_eq, evalD_one_eq, evalD_one_eq]
  | m + 2, v1, v2 => by
    rw [evalD_succ_succ, evalD_succ_succ, evalD_succ_succ]
    rw [neg_add_distrib]
    have hsum : sumRange 2 (m + 2) (fun k =>
          evalD (m + 2 - k + 1) (fun w => add (v1 (node (P k) (applyL (k - 2) w)))
                                              (v2 (node (P k) (applyL (k - 2) w))))) =
        add (sumRange 2 (m + 2) (fun k =>
              evalD (m + 2 - k + 1) (fun w => v1 (node (P k) (applyL (k - 2) w)))))
            (sumRange 2 (m + 2) (fun k =>
              evalD (m + 2 - k + 1) (fun w => v2 (node (P k) (applyL (k - 2) w))))) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro k hk1 hk2
      exact evalD_add (m + 2 - k + 1) _ _
    rw [hsum, sub_add_sub]
termination_by m _ _ => m
decreasing_by omega

theorem evalD_smul : ∀ (m : Nat) (c : F) (v : CTree → F),
    evalD m (fun t => mul c (v t)) = mul c (evalD m v)
  | 0, c, _ => by rw [evalD_zero_eq, evalD_zero_eq, mul_zero]
  | 1, _, _ => by rw [evalD_one_eq, evalD_one_eq]
  | m + 2, c, v => by
    rw [evalD_succ_succ, evalD_succ_succ]
    rw [← mul_neg, mul_sub]
    congr 1
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro k hk1 hk2
    exact evalD_smul (m + 2 - k + 1) c _
termination_by m _ _ => m
decreasing_by omega

theorem evalD_zero (m : Nat) : evalD m (fun _ => (zero : F)) = zero := by
  have h := evalD_smul m (zero : F) (fun _ => (zero : F))
  have h2 : (fun _ : CTree => mul (zero : F) zero) = fun _ => zero := by
    funext _; exact zero_mul zero
  rw [h2, zero_mul] at h
  exact h

theorem evalS_congr : ∀ (m : Nat) (v1 v2 : CTree → F),
    (∀ t, deg t = 2 * m → v1 t = v2 t) → evalS m v1 = evalS m v2
  | 0, _, _, _ => rfl
  | 1, v1, v2, h => evalD_congr 1 v1 v2 h
  | m + 2, v1, v2, h => by
    simp only [evalS]
    rw [evalS_congr (m + 1) (lstarPow 2 v1) (lstarPow 2 v2), evalD_congr (m + 2) v1 v2 h]
    intro t ht
    rw [lstarPow_apply, lstarPow_apply]
    apply h
    rw [deg_applyL]; omega

theorem evalS_add : ∀ (m : Nat) (v1 v2 : CTree → F),
    evalS m (fun t => add (v1 t) (v2 t)) = add (evalS m v1) (evalS m v2)
  | 0, _, _ => (zero_add zero).symm
  | 1, v1, v2 => evalD_add 1 v1 v2
  | m + 2, v1, v2 => by
    simp only [evalS]
    have h1 : lstarPow 2 (fun t => add (v1 t) (v2 t)) =
              fun t => add (lstarPow 2 v1 t) (lstarPow 2 v2 t) := by
      funext t; simp [lstarPow_apply]
    rw [h1, evalS_add (m + 1), evalD_add (m + 2), add_comm_mid]

theorem evalS_smul : ∀ (m : Nat) (c : F) (v : CTree → F),
    evalS m (fun t => mul c (v t)) = mul c (evalS m v)
  | 0, c, _ => (mul_zero c).symm
  | 1, c, v => evalD_smul 1 c v
  | m + 2, c, v => by
    simp only [evalS]
    have h1 : lstarPow 2 (fun t => mul c (v t)) = fun t => mul c (lstarPow 2 v t) := by
      funext t; simp [lstarPow_apply]
    rw [h1, evalS_smul (m + 1), evalD_smul (m + 2), left_distrib]

theorem beta_skew (n : Nat) (a b : CTree → F) : beta n a b = neg (beta n b a) := by
  unfold beta
  rw [← sumRange_neg]
  apply sumRange_congr
  intro k _ _
  rw [neg_sub]

theorem beta_self (n : Nat) (a : CTree → F) : beta n a a = zero := by
  unfold beta
  exact sumRange_zero_fun 1 (n + 1) (fun k _ _ => sub_self _)

theorem beta_add_left (n : Nat) (a1 a2 b : CTree → F) :
    beta n (fun t => add (a1 t) (a2 t)) b = add (beta n a1 b) (beta n a2 b) := by
  unfold beta
  rw [← sumRange_add]
  apply sumRange_congr
  intro k _ _
  have h1 : lstarPow (k - 1) (fun t => add (a1 t) (a2 t)) =
            fun t => add (lstarPow (k - 1) a1 t) (lstarPow (k - 1) a2 t) := by
    funext t; simp [lstarPow_apply]
  rw [h1, evalS_add, right_distrib, left_distrib, sub_add_sub]

theorem beta_add_right (n : Nat) (a b1 b2 : CTree → F) :
    beta n a (fun t => add (b1 t) (b2 t)) = add (beta n a b1) (beta n a b2) := by
  rw [beta_skew, beta_add_left, neg_add_distrib, ← beta_skew, ← beta_skew]

theorem beta_smul_left (n : Nat) (c : F) (a b : CTree → F) :
    beta n (fun t => mul c (a t)) b = mul c (beta n a b) := by
  unfold beta
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro k _ _
  have h1 : lstarPow (k - 1) (fun t => mul c (a t)) =
            fun t => mul c (lstarPow (k - 1) a t) := by
    funext t; simp [lstarPow_apply]
  rw [h1, evalS_smul, mul_sub, mul_assoc, ← mul_assoc (b (P k)) c, mul_comm (b (P k)) c, mul_assoc]

theorem beta_smul_right (n : Nat) (c : F) (a b : CTree → F) :
    beta n a (fun t => mul c (b t)) = mul c (beta n a b) := by
  rw [beta_skew, beta_smul_left, ← mul_neg, ← beta_skew]

def An (F : Type u) [CharZeroField F] (n : Nat) : Alg F where
  Carrier := (CTree → F) × F
  zero := (fun _ => zero, zero)
  add x y := (fun t => add (x.1 t) (y.1 t), add x.2 y.2)
  neg x := (fun t => neg (x.1 t), neg x.2)
  smul c x := (fun t => mul c (x.1 t), mul c x.2)
  mul x y := (mulTree n x.1 y.1, beta n x.1 y.1)
  add_assoc x y z := by
    apply Prod.ext
    · funext t; exact add_assoc _ _ _
    · exact add_assoc _ _ _
  add_comm x y := by
    apply Prod.ext
    · funext t; exact add_comm _ _
    · exact add_comm _ _
  zero_add x := by
    apply Prod.ext
    · funext t; exact zero_add _
    · exact zero_add _
  neg_add x := by
    apply Prod.ext
    · funext t; exact neg_add _
    · exact neg_add _
  smul_add c x y := by
    apply Prod.ext
    · funext t; exact left_distrib _ _ _
    · exact left_distrib _ _ _
  add_smul c d x := by
    apply Prod.ext
    · funext t; exact right_distrib _ _ _
    · exact right_distrib _ _ _
  mul_smul c d x := by
    apply Prod.ext
    · funext t; exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
  one_smul x := by
    apply Prod.ext
    · funext t; exact one_mul _
    · exact one_mul _
  mul_add x y z := by
    apply Prod.ext
    · exact mulTree_add_right n x.1 y.1 z.1
    · exact beta_add_right n x.1 y.1 z.1
  add_mul x y z := by
    apply Prod.ext
    · exact mulTree_add_left n x.1 y.1 z.1
    · exact beta_add_left n x.1 y.1 z.1
  smul_mul c x y := by
    apply Prod.ext
    · exact mulTree_smul_left n c x.1 y.1
    · exact beta_smul_left n c x.1 y.1
  mul_smul_right c x y := by
    apply Prod.ext
    · exact mulTree_smul_right n c x.1 y.1
    · exact beta_smul_right n c x.1 y.1

end AlgebraAn

/-! ## Section 4: Core Algebraic Identities for `A_n` -/

section CoreIdentities

variable {F : Type u} [CharZeroField F]
open CharZeroField CTree

theorem evalS_succ_succ (m : Nat) (v : CTree → F) :
    evalS (m + 2) v = add (evalS (m + 1) (lstarPow 2 v)) (evalD (m + 2) v) := rfl

theorem evalS_one (v : CTree → F) : evalS 1 v = v (P 2) := by
  simp only [evalS, evalD_one_eq]

theorem evalS_sub_evalD {m : Nat} (hm : 2 ≤ m) (v : CTree → F) :
    sub (evalS m v) (evalD m v) = evalS (m - 1) (lstarPow 2 v) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  simp only [evalS]
  unfold sub
  rw [add_assoc, add_neg, add_zero]

theorem evalD_mulTree (n m : Nat) (hm2 : 2 ≤ m) (hmn : m ≤ n) (a b : CTree → F) :
    evalD m (mulTree n a b) =
      sub (neg (mul (natCast 2) (mul (a (P m)) (b (P m)))))
        (sumRange 2 m (fun k =>
          add (mul (a (P k)) (evalD (m - k + 1) (lstarPow (k - 2) b)))
              (mul (b (P k)) (evalD (m - k + 1) (lstarPow (k - 2) a))))) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rw [evalD_succ_succ]
  have htop : mulTree n a b (node (P (r + 2)) (P (r + 2))) =
      mul (natCast 2) (mul (a (P (r + 2))) (b (P (r + 2)))) := by
    unfold mulTree
    have hd : ¬ (deg (node (P (r + 2)) (P (r + 2))) > 2 * n) := by
      simp only [deg]; rw [deg_P (r + 2) (by omega)]; omega
    simp only [hd, ite_false, ite_true]
  rw [htop]
  congr 1
  apply sumRange_congr
  intro k hk1 hk2
  have h1 : evalD (r + 2 - k + 1) (fun w => mulTree n a b (node (P k) (applyL (k - 2) w))) =
      evalD (r + 2 - k + 1) (fun w =>
        add (mul (a (P k)) (lstarPow (k - 2) b w))
            (mul (b (P k)) (lstarPow (k - 2) a w))) := by
    apply evalD_congr
    intro w hw
    unfold mulTree
    have hd : ¬ (deg (node (P k) (applyL (k - 2) w)) > 2 * n) := by
      simp only [deg]; rw [deg_P k (by omega), deg_applyL]; omega
    have hne : P k ≠ applyL (k - 2) w :=
      P_ne_applyL_of_lt_deg (by omega) (by omega)
    simp only [hd, ite_false, hne, ite_false, lstarPow_apply]
    rw [mul_comm (a (applyL (k - 2) w)) (b (P k))]
  rw [h1, evalD_add, evalD_smul, evalD_smul]

theorem lstarPow_mulTree_x_v (n r : Nat) (x v : CTree → F) (hv : v leaf = zero)
    (w : CTree) (hw : r + deg w < 2 * n) :
    lstarPow (r + 1) (mulTree n x v) w = mul (x leaf) (lstarPow r v w) := by
  rw [lstarPow_succ_right, lstarPow_apply]
  have h1 : lstar (lstarPow r (mulTree n x v)) w = lstar (mulTree n x v) (applyL r w) := by
    unfold lstar
    rw [lstarPow_apply]
    have heq : applyL r (node leaf w) = node leaf (applyL r w) := by
      have ha : node leaf w = applyL 1 w := rfl
      have hb : node leaf (applyL r w) = applyL 1 (applyL r w) := rfl
      rw [ha, hb, ← applyL_add, ← applyL_add, Nat.add_comm]
    rw [heq]
  rw [h1, lstar_mulTree n x v (applyL r w) (by rw [deg_applyL]; exact hw)]
  rw [hv, zero_mul, add_zero]

theorem mulTree_x_v_P (n k : Nat) (hk2 : 2 ≤ k) (hkn : k ≤ 2 * n)
    (x v : CTree → F) (hv : v leaf = zero) :
    mulTree n x v (P k) = mul (x leaf) (v (P (k - 1))) := by
  have hPk : P k = node leaf (P (k - 1)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rfl
  rw [hPk]
  have h := lstar_mulTree n x v (P (k - 1)) (by rw [deg_P (k - 1) (by omega)]; omega)
  unfold lstar at h
  rw [h, hv, zero_mul, add_zero]

theorem mulTree_x_x_P (n k : Nat) (hk2 : 2 ≤ k) (hkn : k ≤ 2 * n) (x : CTree → F) :
    mulTree n x x (P k) = mul (natCast 2) (mul (x leaf) (x (P (k - 1)))) := by
  have hPk : P k = node leaf (P (k - 1)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rfl
  rw [hPk]
  have h := lstar_mulTree n x x (P (k - 1)) (by rw [deg_P (k - 1) (by omega)]; omega)
  unfold lstar at h
  rw [h, two_mul]

theorem lstarPow_mulTree_x_x (n r : Nat) (x : CTree → F)
    (w : CTree) (hw : r + deg w < 2 * n) :
    lstarPow (r + 1) (mulTree n x x) w = mul (natCast 2) (mul (x leaf) (lstarPow r x w)) := by
  rw [lstarPow_succ_right, lstarPow_apply]
  have h1 : lstar (lstarPow r (mulTree n x x)) w = lstar (mulTree n x x) (applyL r w) := by
    unfold lstar
    rw [lstarPow_apply]
    have ha : node leaf w = applyL 1 w := rfl
    have hb : node leaf (applyL r w) = applyL 1 (applyL r w) := rfl
    rw [ha, hb, ← applyL_add, ← applyL_add, Nat.add_comm]
  rw [h1, lstar_mulTree n x x (applyL r w) (by rw [deg_applyL]; exact hw), two_mul]

private theorem master_arith (A0 Pnv DX DV SX SV SVn : F) :
    add (add A0 (sub (neg (mul (natCast 2) Pnv)) (add DX DV)))
        (add (sub SX SV) (sub Pnv SVn)) =
    sub (add A0 (sub SX DX)) (add (add DV (add SV SVn)) Pnv) := by
  rw [two_mul Pnv]
  unfold sub
  rw [neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_add_distrib, neg_add_distrib]
  calc add (add A0 (add (add (neg Pnv) (neg Pnv)) (add (neg DX) (neg DV))))
           (add (add SX (neg SV)) (add Pnv (neg SVn)))
      = add (add A0 (add (add (neg Pnv) (neg Pnv)) Pnv))
            (add (add (neg DX) (neg DV)) (add (add SX (neg SV)) (neg SVn))) := by
        rw [← add_assoc (add SX (neg SV)) Pnv (neg SVn), add_comm (add SX (neg SV)) Pnv,
            add_assoc Pnv (add SX (neg SV)) (neg SVn)]
        rw [add_assoc A0, add_comm_mid (add (neg Pnv) (neg Pnv)) (add (neg DX) (neg DV)) Pnv (add (add SX (neg SV)) (neg SVn))]
        rw [← add_assoc A0]
    _ = add (add A0 (neg Pnv))
            (add (add (neg DX) (neg DV)) (add (add SX (neg SV)) (neg SVn))) := by
        rw [add_assoc (neg Pnv) (neg Pnv) Pnv, neg_add, add_zero]
    _ = add (add A0 (add SX (neg DX)))
            (add (add (neg DV) (add (neg SV) (neg SVn))) (neg Pnv)) := by
        rw [add_assoc SX (neg SV) (neg SVn)]
        rw [add_comm_mid (neg DX) (neg DV) SX (add (neg SV) (neg SVn))]
        rw [add_comm (neg DX) SX]
        rw [add_comm_mid A0 (neg Pnv) (add SX (neg DX)) (add (neg DV) (add (neg SV) (neg SVn)))]
        rw [add_comm (neg Pnv) (add (neg DV) (add (neg SV) (neg SVn)))]

private theorem beta_xx_arith (A0 Pn2 DX SX SV SVn : F)
    (hcancel : sub (add A0 (sub SX DX)) (add SV SVn) = zero) :
    add (add A0 (sub (neg Pn2) DX)) (add (sub SX SV) (sub Pn2 SVn)) = zero := by
  rw [← hcancel]
  unfold sub
  rw [neg_add_distrib]
  calc add (add A0 (add (neg Pn2) (neg DX))) (add (add SX (neg SV)) (add Pn2 (neg SVn)))
      = add (add A0 (add (neg Pn2) Pn2)) (add (add (neg DX) (add SX (neg SV))) (neg SVn)) := by
        rw [← add_assoc (add SX (neg SV)) Pn2 (neg SVn), add_comm (add SX (neg SV)) Pn2,
            add_assoc Pn2 (add SX (neg SV)) (neg SVn)]
        rw [add_assoc A0, add_comm_mid (neg Pn2) (neg DX) Pn2 (add (add SX (neg SV)) (neg SVn))]
        rw [← add_assoc A0, add_assoc (neg DX)]
    _ = add (add A0 zero) (add (add (neg DX) (add SX (neg SV))) (neg SVn)) := by
        rw [neg_add]
    _ = add (add A0 (add SX (neg DX))) (add (neg SV) (neg SVn)) := by
        rw [add_zero, add_comm (neg DX) (add SX (neg SV)), add_assoc SX (neg SV) (neg DX)]
        rw [add_comm (neg SV) (neg DX), ← add_assoc SX (neg DX) (neg SV)]
        rw [add_assoc (add SX (neg DX)) (neg SV) (neg SVn), ← add_assoc A0]

/-- The Master Identity: for `n ≥ 2` and `v leaf = 0`,
`beta n x (mulTree n x v) = x leaf * beta (n - 1) x (lstar v)`. -/
theorem master_identity (n : Nat) (hn : 2 ≤ n) (x v : CTree → F) (hv : v leaf = zero) :
    beta n x (mulTree n x v) = mul (x leaf) (beta (n - 1) x (lstar v)) := by
  unfold beta
  rw [sumRange_succ_left (by omega : 1 < n + 1)]
  have hm1 : mulTree n x v (P 1) = zero := by
    unfold mulTree P; split <;> rfl
  rw [hm1, zero_mul, sub_zero]
  have hs1 : evalS (n - 1 + 1) (lstarPow (1 - 1) (mulTree n x v)) =
      add (mul (x leaf) (evalS (n - 1) (lstar v))) (evalD n (mulTree n x v)) := by
    have hnn : n - 1 + 1 = n := by omega
    rw [hnn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    change evalS (m + 2) (mulTree (m + 2) x v) = _
    rw [evalS_succ_succ]
    congr 1
    have hcongr : evalS (m + 1) (lstarPow 2 (mulTree (m + 2) x v)) =
        evalS (m + 1) (fun w => mul (x leaf) (lstar v w)) := by
      apply evalS_congr
      intro w hw
      exact lstarPow_mulTree_x_v (m + 2) 1 x v hv w (by omega)
    rw [hcongr, evalS_smul]
  rw [hs1, left_distrib, evalD_mulTree n n hn (Nat.le_refl n) x v]
  rw [sumRange_succ_right (by omega : 2 ≤ n)]
  have hkn_eval : evalS (n - n + 1) (lstarPow (n - 1) (mulTree n x v)) =
      mul (x leaf) (v (P n)) := by
    have h1 : n - n + 1 = 1 := by omega
    rw [h1, evalS_one]
    have h2 : n - 1 = (n - 2) + 1 := by omega
    rw [h2, lstarPow_mulTree_x_v n (n - 2) x v hv (P 2) (by rw [deg_P 2 (by omega)]; omega)]
    rw [lstarPow_apply, applyL_P (n - 2) 2 (by omega)]
    have h3 : n - 2 + 2 = n := by omega
    rw [h3]
  have hmid : sumRange 2 n (fun k =>
      sub (mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (mulTree n x v))))
          (mul (mulTree n x v (P k)) (evalS (n - k + 1) (lstarPow (k - 1) x)))) =
      mul (x leaf) (sumRange 2 n (fun k =>
        sub (mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) v)))
            (mul (v (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x))))) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro k hk1 hk2
    have he : evalS (n - k + 1) (lstarPow (k - 1) (mulTree n x v)) =
        mul (x leaf) (evalS (n - k + 1) (lstarPow (k - 2) v)) := by
      have hcongr : evalS (n - k + 1) (lstarPow (k - 1) (mulTree n x v)) =
          evalS (n - k + 1) (fun w => mul (x leaf) (lstarPow (k - 2) v w)) := by
        apply evalS_congr
        intro w hw
        have hk' : k - 1 = (k - 2) + 1 := by omega
        rw [hk']
        exact lstarPow_mulTree_x_v n (k - 2) x v hv w (by omega)
      rw [hcongr, evalS_smul]
    rw [he, mulTree_x_v_P n k hk1 (by omega) x v hv]
    rw [mul_sub, ← mul_assoc (x (P k)), mul_comm (x (P k)) (x leaf), mul_assoc, mul_assoc]
  rw [hmid, hkn_eval, mulTree_x_v_P n n hn (by omega) x v hv]
  have hkn_term : sub (mul (x (P n)) (mul (x leaf) (v (P n))))
      (mul (mul (x leaf) (v (P (n - 1)))) (evalS (n - n + 1) (lstarPow (n - 1) x))) =
      mul (x leaf) (sub (mul (x (P n)) (v (P n)))
        (mul (v (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x)))) := by
    rw [mul_sub, ← mul_assoc (x (P n)), mul_comm (x (P n)) (x leaf), mul_assoc, mul_assoc]
  rw [hkn_term]
  have hP1 : x (P 1) = x leaf := rfl
  rw [hP1]
  rw [← left_distrib, ← left_distrib, ← left_distrib]
  congr 1
  rw [sumRange_add, sumRange_sub]
  have hRHS : sumRange 1 (n - 1 + 1) (fun k =>
      sub (mul (x (P k)) (evalS (n - 1 - k + 1) (lstarPow (k - 1) (lstar v))))
          (mul (lstar v (P k)) (evalS (n - 1 - k + 1) (lstarPow (k - 1) x)))) =
      sub (add (mul (x leaf) (evalS (n - 1) (lstar v)))
               (sumRange 2 n (fun k => mul (x (P k)) (evalS (n - 1 - k + 1) (lstarPow (k - 1) (lstar v))))))
          (sumRange 1 n (fun k => mul (v (P (k + 1))) (evalS (n - 1 - k + 1) (lstarPow (k - 1) x)))) := by
    have hnn : n - 1 + 1 = n := by omega
    rw [hnn, sumRange_sub]
    congr 1
    · rw [sumRange_succ_left (by omega : 1 < n)]
      have h1 : n - 1 - 1 + 1 = n - 1 := by omega
      rw [h1]; rfl
    · apply sumRange_congr
      intro k hk1 hk2
      have hlv : lstar v (P k) = v (P (k + 1)) := by
        unfold lstar
        have h : node leaf (P k) = P (k + 1) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rfl
        rw [h]
      rw [hlv]
  rw [hRHS]
  have hXsum : sub (sumRange 2 n (fun k => mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) v))))
                   (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) v)))) =
               sumRange 2 n (fun k => mul (x (P k)) (evalS (n - 1 - k + 1) (lstarPow (k - 1) (lstar v)))) := by
    rw [← sumRange_sub]
    apply sumRange_congr
    intro k hk1 hk2
    rw [← mul_sub, evalS_sub_evalD (by omega : 2 ≤ n - k + 1)]
    have h1 : n - k + 1 - 1 = n - 1 - k + 1 := by omega
    have h2 : lstarPow 2 (lstarPow (k - 2) v) = lstarPow (k - 1) (lstar v) := by
      rw [← lstarPow_add]
      have h3 : 2 + (k - 2) = (k - 1) + 1 := by omega
      rw [h3, lstarPow_add]; rfl
    rw [h1, h2]
  have hVsum :
      add (add (sumRange 2 n (fun k => mul (v (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x))))
               (add (sumRange 2 n (fun k => mul (v (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x))))
                    (mul (v (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x)))))
          (mul (x (P n)) (v (P n))) =
      sumRange 1 n (fun k => mul (v (P (k + 1))) (evalS (n - 1 - k + 1) (lstarPow (k - 1) x))) := by
    have h23 : add (sumRange 2 n (fun k => mul (v (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x))))
                   (mul (v (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x))) =
               sumRange 2 n (fun j => mul (v (P j)) (evalS (n - j) (lstarPow j x))) := by
      rw [← sumRange_succ_right (by omega : 2 ≤ n)]
      have hsh := sumRange_shift 1 n 1 (fun k => mul (v (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x)))
      rw [hsh, sumRange_succ_left (by omega : 1 < n)]
      have h0 : mul (v (P (1 + 1 - 1))) (evalS (n - (1 + 1) + 1) (lstarPow (1 + 1 - 1) x)) = zero := by
        have hP : P (1 + 1 - 1) = leaf := rfl
        rw [hP, hv, zero_mul]
      rw [h0, zero_add]
      apply sumRange_congr
      intro j hj1 hj2
      have h1 : j + 1 - 1 = j := by omega
      have h2 : n - (j + 1) + 1 = n - j := by omega
      rw [h1, h2]
    rw [h23, ← sumRange_add]
    have hcomb : sumRange 2 n (fun k =>
        add (mul (v (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))
            (mul (v (P k)) (evalS (n - k) (lstarPow k x)))) =
        sumRange 2 n (fun k => mul (v (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x))) := by
      apply sumRange_congr
      intro k hk1 hk2
      rw [← left_distrib, add_comm]
      have hsub := evalS_sub_evalD (by omega : 2 ≤ n - k + 1) (lstarPow (k - 2) x)
      have h1 : n - k + 1 - 1 = n - k := by omega
      have h2 : lstarPow 2 (lstarPow (k - 2) x) = lstarPow k x := by
        rw [← lstarPow_add]; congr 1; omega
      rw [h1, h2] at hsub
      rw [← hsub]
      unfold sub; rw [add_assoc, neg_add, add_zero]
    rw [hcomb]
    have hlast : mul (x (P n)) (v (P n)) =
        mul (v (P n)) (evalS (n - n + 1) (lstarPow (n - 2) x)) := by
      have h1 : n - n + 1 = 1 := by omega
      rw [h1, evalS_one, lstarPow_apply, applyL_P (n - 2) 2 (by omega)]
      have h2 : n - 2 + 2 = n := by omega
      rw [h2, mul_comm]
    rw [hlast, ← sumRange_succ_right (by omega : 2 ≤ n)]
    have hsh := sumRange_shift 1 n 1 (fun k => mul (v (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x)))
    rw [hsh]
    apply sumRange_congr
    intro k hk1 hk2
    have h1 : n - (k + 1) + 1 = n - 1 - k + 1 := by omega
    have h2 : k + 1 - 2 = k - 1 := by omega
    rw [h1, h2]
  rw [← hXsum, ← hVsum]
  exact master_arith _ _ _ _ _ _ _

theorem beta_x_xx (n : Nat) (hn : 2 ≤ n) (x : CTree → F) :
    beta n x (mulTree n x x) = zero := by
  unfold beta
  rw [sumRange_succ_left (by omega : 1 < n + 1)]
  have hm1 : mulTree n x x (P 1) = zero := by unfold mulTree P; split <;> rfl
  rw [hm1, zero_mul, sub_zero]
  have hs1 : evalS (n - 1 + 1) (lstarPow (1 - 1) (mulTree n x x)) =
      add (mul (natCast 2) (mul (x leaf) (evalS (n - 1) (lstar x)))) (evalD n (mulTree n x x)) := by
    have hnn : n - 1 + 1 = n := by omega
    rw [hnn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    change evalS (m + 2) (mulTree (m + 2) x x) = _
    rw [evalS_succ_succ]
    congr 1
    have hcongr : evalS (m + 1) (lstarPow 2 (mulTree (m + 2) x x)) =
        evalS (m + 1) (fun w => mul (natCast 2) (mul (x leaf) (lstar x w))) := by
      apply evalS_congr
      intro w hw
      exact lstarPow_mulTree_x_x (m + 2) 1 x w (by omega)
    rw [hcongr, evalS_smul, evalS_smul]
  rw [hs1, left_distrib, evalD_mulTree n n hn (Nat.le_refl n) x x]
  rw [sumRange_succ_right (by omega : 2 ≤ n)]
  have hkn_eval : evalS (n - n + 1) (lstarPow (n - 1) (mulTree n x x)) =
      mul (natCast 2) (mul (x leaf) (x (P n))) := by
    have h1 : n - n + 1 = 1 := by omega
    rw [h1, evalS_one]
    have h2 : n - 1 = (n - 2) + 1 := by omega
    rw [h2, lstarPow_mulTree_x_x n (n - 2) x (P 2) (by rw [deg_P 2 (by omega)]; omega)]
    rw [lstarPow_apply, applyL_P (n - 2) 2 (by omega)]
    have h3 : n - 2 + 2 = n := by omega
    rw [h3]
  have hmid : sumRange 2 n (fun k =>
      sub (mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (mulTree n x x))))
          (mul (mulTree n x x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) x)))) =
      mul (natCast 2) (mul (x leaf) (sumRange 2 n (fun k =>
        sub (mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x)))
            (mul (x (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x)))))) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left]
    apply sumRange_congr
    intro k hk1 hk2
    have he : evalS (n - k + 1) (lstarPow (k - 1) (mulTree n x x)) =
        mul (natCast 2) (mul (x leaf) (evalS (n - k + 1) (lstarPow (k - 2) x))) := by
      have hcongr : evalS (n - k + 1) (lstarPow (k - 1) (mulTree n x x)) =
          evalS (n - k + 1) (fun w => mul (natCast 2) (mul (x leaf) (lstarPow (k - 2) x w))) := by
        apply evalS_congr
        intro w hw
        have hk' : k - 1 = (k - 2) + 1 := by omega
        rw [hk']
        exact lstarPow_mulTree_x_x n (k - 2) x w (by omega)
      rw [hcongr, evalS_smul, evalS_smul]
    rw [he, mulTree_x_x_P n k hk1 (by omega) x]
    rw [mul_sub, mul_sub]
    congr 1
    · rw [← mul_assoc (x (P k)), mul_comm (x (P k)) (natCast 2), mul_assoc,
          ← mul_assoc (x (P k)), mul_comm (x (P k)) (x leaf), mul_assoc]
    · rw [mul_assoc, mul_assoc]
  rw [hmid, hkn_eval, mulTree_x_x_P n n hn (by omega) x]
  have hdsum : sumRange 2 n (fun k =>
      add (mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))
          (mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))) =
      mul (natCast 2) (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr
    intro k _ _
    exact (two_mul _).symm
  rw [hdsum]
  have hP1 : x (P 1) = x leaf := rfl
  rw [hP1]
  have ht1 : mul (x leaf) (mul (natCast 2) (mul (x leaf) (evalS (n - 1) (lstar x)))) =
      mul (natCast 2) (mul (x leaf) (mul (x leaf) (evalS (n - 1) (lstar x)))) := by
    rw [← mul_assoc (x leaf) (natCast 2), mul_comm (x leaf) (natCast 2), mul_assoc]
  have ht2 : mul (x leaf) (sub (neg (mul (natCast 2) (mul (x (P n)) (x (P n)))))
        (mul (natCast 2) (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))))) =
      mul (natCast 2) (mul (x leaf) (sub (neg (mul (x (P n)) (x (P n))))
        (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))))) := by
    rw [mul_sub, mul_sub, mul_sub, mul_neg, mul_neg, mul_neg]
    congr 1
    · rw [← mul_assoc (x leaf) (natCast 2), mul_comm (x leaf) (natCast 2), mul_assoc]
    · rw [← mul_assoc (x leaf) (natCast 2), mul_comm (x leaf) (natCast 2), mul_assoc]
  have ht3 : sub (mul (x (P n)) (mul (natCast 2) (mul (x leaf) (x (P n)))))
        (mul (mul (natCast 2) (mul (x leaf) (x (P (n - 1))))) (evalS (n - n + 1) (lstarPow (n - 1) x))) =
      mul (natCast 2) (mul (x leaf) (sub (mul (x (P n)) (x (P n)))
        (mul (x (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x))))) := by
    rw [mul_sub, mul_sub]
    congr 1
    · rw [← mul_assoc (x (P n)), mul_comm (x (P n)) (natCast 2), mul_assoc,
          ← mul_assoc (x (P n)), mul_comm (x (P n)) (x leaf), mul_assoc]
    · rw [mul_assoc, mul_assoc]
  rw [ht1, ht2, ht3, ← left_distrib, ← left_distrib, ← left_distrib,
      ← left_distrib, ← left_distrib, ← left_distrib]
  suffices hinner :
      add (add (mul (x leaf) (evalS (n - 1) (lstar x)))
               (sub (neg (mul (x (P n)) (x (P n))))
                    (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x))))))
          (add (sumRange 2 n (fun k => sub (mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x)))
                                           (mul (x (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x)))))
               (sub (mul (x (P n)) (x (P n)))
                    (mul (x (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x))))) = zero by
    rw [hinner, mul_zero, mul_zero]
  rw [sumRange_sub]
  have hpos : add (mul (x leaf) (evalS (n - 1) (lstar x)))
                  (sub (sumRange 2 n (fun k => mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x))))
                       (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x))))) =
              sumRange 1 n (fun k => mul (x (P k)) (evalS (n - k) (lstarPow k x))) := by
    rw [← sumRange_sub]
    have h2 : sumRange 2 n (fun k => sub (mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x)))
                                         (mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x)))) =
              sumRange 2 n (fun k => mul (x (P k)) (evalS (n - k) (lstarPow k x))) := by
      apply sumRange_congr
      intro k hk1 hk2
      rw [← mul_sub, evalS_sub_evalD (by omega : 2 ≤ n - k + 1)]
      have h1 : n - k + 1 - 1 = n - k := by omega
      have h3 : lstarPow 2 (lstarPow (k - 2) x) = lstarPow k x := by
        rw [← lstarPow_add]; congr 1; omega
      rw [h1, h3]
    rw [h2, sumRange_succ_left (by omega : 1 < n)]
    rfl
  have hneg : add (sumRange 2 n (fun k => mul (x (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x))))
                  (mul (x (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x))) =
              sumRange 1 n (fun k => mul (x (P k)) (evalS (n - k) (lstarPow k x))) := by
    rw [← sumRange_succ_right (by omega : 2 ≤ n)]
    rw [sumRange_shift 1 n 1 (fun k => mul (x (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x)))]
    apply sumRange_congr
    intro k hk1 hk2
    have h1 : k + 1 - 1 = k := by omega
    have h2 : n - (k + 1) + 1 = n - k := by omega
    rw [h1, h2]
  have hcancel : sub (add (mul (x leaf) (evalS (n - 1) (lstar x)))
                          (sub (sumRange 2 n (fun k => mul (x (P k)) (evalS (n - k + 1) (lstarPow (k - 2) x))))
                               (sumRange 2 n (fun k => mul (x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) x))))))
                     (add (sumRange 2 n (fun k => mul (x (P (k - 1))) (evalS (n - k + 1) (lstarPow (k - 1) x))))
                          (mul (x (P (n - 1))) (evalS (n - n + 1) (lstarPow (n - 1) x)))) = zero := by
    rw [hpos, hneg, sub_self]
  exact beta_xx_arith _ _ _ _ _ _ hcancel

/-! ### 1-Variable Non-Associative Trees and Evaluation in `A_n` -/

inductive Tree1 : Type
  | var : Tree1
  | mul : Tree1 → Tree1 → Tree1
  deriving DecidableEq

namespace Tree1

def deg : Tree1 → Nat
  | var => 1
  | mul l r => deg l + deg r

theorem deg_pos (t : Tree1) : 1 ≤ deg t := by
  induction t with
  | var => exact Nat.le_refl 1
  | mul l r ihl _ => simp [deg]; omega

theorem deg_eq_one_iff (t : Tree1) : deg t = 1 ↔ t = var := by
  cases t with
  | var => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mul l r =>
    have hl := deg_pos l; have hr := deg_pos r
    constructor
    · intro h; simp [deg] at h; omega
    · intro h; cases h

def evalAlg {F : Type u} [CharZeroField F] (A : Alg F) : Tree1 → A.Carrier → A.Carrier
  | var, x => x
  | mul l r, x => A.mul (evalAlg A l x) (evalAlg A r x)

def comb : Nat → Tree1
  | 0 => var
  | 1 => var
  | k + 2 => mul var (comb (k + 1))

theorem deg_comb : ∀ k : Nat, 1 ≤ k → deg (comb k) = k
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | k + 2, _ => by
    simp only [comb, deg]
    rw [deg_comb (k + 1) (by omega)]
    omega

def isComb : Tree1 → Bool
  | var => true
  | mul l r => (l == var && isComb r) || (r == var && isComb l)

theorem isComb_comb : ∀ k : Nat, 1 ≤ k → isComb (comb k) = true
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | k + 2, _ => by
    simp only [comb, isComb, beq_self_eq_true, Bool.true_and]
    rw [isComb_comb (k + 1) (by omega)]
    rfl

end Tree1

def eval1 (n : Nat) : Tree1 → (CTree → F) → (CTree → F)
  | Tree1.var, x => x
  | Tree1.mul l r, x => mulTree n (eval1 n l x) (eval1 n r x)

theorem evalAlg_An_fst (n : Nat) (T : Tree1) (a : (An F n).Carrier) :
    (Tree1.evalAlg (An F n) T a).1 = eval1 n T a.1 := by
  induction T with
  | var => rfl
  | mul l r ihl ihr =>
    change mulTree n (Tree1.evalAlg (An F n) l a).1 (Tree1.evalAlg (An F n) r a).1 =
      mulTree n (eval1 n l a.1) (eval1 n r a.1)
    rw [ihl, ihr]

theorem eval1_ge2_leaf (n : Nat) (T : Tree1) (hT : 2 ≤ T.deg) (x : CTree → F) :
    eval1 n T x leaf = zero := by
  cases T with
  | var => simp [Tree1.deg] at hT
  | mul l r =>
    simp only [eval1, mulTree]
    split <;> rfl

theorem eval1_comb_eq (n : Nat) (T : Tree1) (h : T.isComb = true) (x : CTree → F) :
    eval1 n T x = eval1 n (Tree1.comb T.deg) x := by
  induction T with
  | var => rfl
  | mul l r ihl ihr =>
    simp only [Tree1.isComb, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hr⟩ | ⟨rfl, hl⟩
    · have hd : (Tree1.mul Tree1.var r).deg = r.deg + 1 := by simp [Tree1.deg]; omega
      have hrc : Tree1.comb (r.deg + 1) = Tree1.mul Tree1.var (Tree1.comb r.deg) := by
        obtain ⟨j, hj⟩ : ∃ j, r.deg = j + 1 := ⟨r.deg - 1, by have := r.deg_pos; omega⟩
        rw [hj]; rfl
      rw [hd, hrc]
      simp only [eval1]
      rw [ihr hr]
    · have hd : (Tree1.mul l Tree1.var).deg = l.deg + 1 := by simp [Tree1.deg]
      have hlc : Tree1.comb (l.deg + 1) = Tree1.mul Tree1.var (Tree1.comb l.deg) := by
        obtain ⟨j, hj⟩ : ∃ j, l.deg = j + 1 := ⟨l.deg - 1, by have := l.deg_pos; omega⟩
        rw [hj]; rfl
      rw [hd, hlc]
      simp only [eval1]
      rw [mulTree_comm, ihl hl]

theorem eval1_comb_P (n r k : Nat) (hr : 2 ≤ r) (hk : 1 ≤ k) (x : CTree → F) :
    eval1 n (Tree1.comb r) x (P k) =
      if r ≤ k ∧ k ≤ 2 * n then
        mul (natCast 2) (mul (fpow (x leaf) (r - 1)) (x (P (k - r + 1))))
      else zero := by
  induction r generalizing k with
  | zero => omega
  | succ r' ih =>
    by_cases hr2 : r' = 1
    · subst hr2
      change mulTree n x x (P k) = _
      by_cases hk1 : k = 1
      · subst hk1
        have hif : ¬ (2 ≤ 1 ∧ 1 ≤ 2 * n) := by omega
        simp only [hif, ite_false]
        unfold mulTree P; split <;> rfl
      · by_cases hkn : k ≤ 2 * n
        · have hif : 2 ≤ k ∧ k ≤ 2 * n := ⟨by omega, hkn⟩
          simp only [hif, and_self, ite_true]
          rw [mulTree_x_x_P n k (by omega) hkn x]
          have h1 : 2 - 1 = 1 := rfl
          have h2 : k - 2 + 1 = k - 1 := by omega
          rw [h1, h2, fpow, fpow, mul_one]
        · have hif : ¬ (2 ≤ k ∧ k ≤ 2 * n) := by omega
          simp only [hif, ite_false]
          unfold mulTree
          have hd : deg (P k) > 2 * n := by rw [deg_P k hk]; omega
          simp only [hd, ite_true]
    · have hr' : 2 ≤ r' := by omega
      have hcomb : Tree1.comb (r' + 1) = Tree1.mul Tree1.var (Tree1.comb r') := by
        obtain ⟨j, rfl⟩ : ∃ j, r' = j + 1 := ⟨r' - 1, by omega⟩
        rfl
      rw [hcomb]
      simp only [eval1]
      by_cases hk1 : k = 1
      · subst hk1
        have hif : ¬ (r' + 1 ≤ 1 ∧ 1 ≤ 2 * n) := by omega
        simp only [hif, ite_false]
        unfold mulTree P; split <;> rfl
      · by_cases hkn : k ≤ 2 * n
        · have hv0 : eval1 n (Tree1.comb r') x leaf = zero :=
            eval1_ge2_leaf n (Tree1.comb r') (by rw [Tree1.deg_comb r' (by omega)]; omega) x
          rw [mulTree_x_v_P n k (by omega) hkn x _ hv0]
          rw [ih (k - 1) hr' (by omega)]
          by_cases hkr : r' + 1 ≤ k
          · have hif1 : r' ≤ k - 1 ∧ k - 1 ≤ 2 * n := ⟨by omega, by omega⟩
            have hif2 : r' + 1 ≤ k ∧ k ≤ 2 * n := ⟨hkr, hkn⟩
            simp only [hif1, hif2, and_self, ite_true]
            have hf1 : r' + 1 - 1 = (r' - 1) + 1 := by omega
            have hf2 : k - 1 - r' + 1 = k - (r' + 1) + 1 := by omega
            rw [hf1, hf2, fpow]
            rw [← mul_assoc (x leaf) (natCast 2), mul_comm (x leaf) (natCast 2), mul_assoc, mul_assoc]
          · have hif1 : ¬ (r' ≤ k - 1 ∧ k - 1 ≤ 2 * n) := by omega
            have hif2 : ¬ (r' + 1 ≤ k ∧ k ≤ 2 * n) := by omega
            simp only [hif1, hif2, ite_false, mul_zero]
        · have hif : ¬ (r' + 1 ≤ k ∧ k ≤ 2 * n) := by omega
          simp only [hif, ite_false]
          unfold mulTree
          have hd : deg (P k) > 2 * n := by rw [deg_P k hk]; omega
          simp only [hd, ite_true]

theorem eval1_noncomb_P (n : Nat) (T : Tree1) (h : T.isComb = false) (k : Nat) (hk : 1 ≤ k)
    (x : CTree → F) : eval1 n T x (P k) = zero := by
  induction T generalizing k with
  | var => simp [Tree1.isComb] at h
  | mul l r ihl ihr =>
    simp only [eval1]
    by_cases hk1 : k = 1
    · subst hk1; unfold mulTree P; split <;> rfl
    · by_cases hkn : k ≤ 2 * n
      · have hPk : P k = node leaf (P (k - 1)) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩; rfl
        rw [hPk]
        have hl := lstar_mulTree n (eval1 n l x) (eval1 n r x) (P (k - 1))
          (by rw [deg_P (k - 1) (by omega)]; omega)
        unfold lstar at hl
        rw [hl]
        simp only [Tree1.isComb, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
        rcases h with ⟨hl1, hr1⟩
        have ht1 : mul (eval1 n l x leaf) (eval1 n r x (P (k - 1))) = zero := by
          rcases hl1 with hlv | hrc
          · have hd : 2 ≤ l.deg := by
              have := l.deg_pos; have hne : l.deg ≠ 1 := fun heq => hlv ((Tree1.deg_eq_one_iff l).mp heq); omega
            rw [eval1_ge2_leaf n l hd x, zero_mul]
          · rw [ihr hrc (k - 1) (by omega), mul_zero]
        have ht2 : mul (eval1 n r x leaf) (eval1 n l x (P (k - 1))) = zero := by
          rcases hr1 with hrv | hlc
          · have hd : 2 ≤ r.deg := by
              have := r.deg_pos; have hne : r.deg ≠ 1 := fun heq => hrv ((Tree1.deg_eq_one_iff r).mp heq); omega
            rw [eval1_ge2_leaf n r hd x, zero_mul]
          · rw [ihl hlc (k - 1) (by omega), mul_zero]
        rw [ht1, ht2, zero_add]
      · unfold mulTree
        have hd : deg (P k) > 2 * n := by rw [deg_P k hk]; omega
        simp only [hd, ite_true]

theorem eval1_same_upto (n1 n2 : Nat) (T : Tree1) (x : CTree → F)
    (t : CTree) (ht1 : deg t ≤ 2 * n1) (ht2 : deg t ≤ 2 * n2) :
    eval1 n1 T x t = eval1 n2 T x t := by
  induction T generalizing t with
  | var => rfl
  | mul l r ihl ihr =>
    simp only [eval1]
    cases t with
    | leaf =>
      unfold mulTree
      have h1 : ¬ (deg leaf > 2 * n1) := by omega
      have h2 : ¬ (deg leaf > 2 * n2) := by omega
      simp only [h1, h2, ite_false]
    | node u v =>
      unfold mulTree
      have h1 : ¬ (deg (node u v) > 2 * n1) := by omega
      have h2 : ¬ (deg (node u v) > 2 * n2) := by omega
      simp only [h1, h2, ite_false]
      have hu1 : deg u ≤ 2 * n1 := by simp [deg] at ht1; omega
      have hu2 : deg u ≤ 2 * n2 := by simp [deg] at ht2; omega
      have hv1 : deg v ≤ 2 * n1 := by simp [deg] at ht1; omega
      have hv2 : deg v ≤ 2 * n2 := by simp [deg] at ht2; omega
      rw [ihl u hu1 hu2, ihr u hu1 hu2, ihl v hv1 hv2, ihr v hv1 hv2]

theorem lstarPow_comb (n s r : Nat) (hr : 2 ≤ r) (x : CTree → F) (w : CTree)
    (hw : s + deg w ≤ 2 * n) :
    lstarPow s (eval1 n (Tree1.comb r) x) w =
      if s + 1 < r then
        mul (fpow (x leaf) s) (eval1 n (Tree1.comb (r - s)) x w)
      else
        mul (natCast 2) (mul (fpow (x leaf) (r - 1)) (lstarPow (s - (r - 1)) x w)) := by
  induction s generalizing r w with
  | zero =>
    have hlt : 0 + 1 < r := by omega
    simp only [hlt, ite_true, lstarPow, fpow, one_mul, Nat.sub_zero]
  | succ s' ih =>
    by_cases hr2 : r = 2
    · subst hr2
      have hnot : ¬ (s' + 1 + 1 < 2) := by omega
      simp only [hnot, ite_false]
      have h1 : s' + 1 - (2 - 1) = s' := by omega
      have h2 : 2 - 1 = 1 := rfl
      rw [h1, h2, fpow, fpow, mul_one]
      exact lstarPow_mulTree_x_x n s' x w (by omega)
    · have hr3 : 3 ≤ r := by omega
      have hcomb : Tree1.comb r = Tree1.mul Tree1.var (Tree1.comb (r - 1)) := by
        obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
        rfl
      rw [hcomb]
      simp only [eval1]
      have hv0 : eval1 n (Tree1.comb (r - 1)) x leaf = zero :=
        eval1_ge2_leaf n (Tree1.comb (r - 1)) (by rw [Tree1.deg_comb (r - 1) (by omega)]; omega) x
      rw [lstarPow_mulTree_x_v n s' x _ hv0 w (by omega)]
      rw [ih (r - 1) (by omega) w (by omega)]
      by_cases hlt : s' + 1 < r - 1
      · have hlt2 : s' + 1 + 1 < r := by omega
        simp only [hlt, hlt2, ite_true]
        have hf1 : r - 1 - s' = r - (s' + 1) := by omega
        rw [hf1, ← mul_assoc, ← fpow]
      · have hlt2 : ¬ (s' + 1 + 1 < r) := by omega
        simp only [hlt, hlt2, ite_false]
        have hf2 : s' - (r - 1 - 1) = s' + 1 - (r - 1) := by omega
        have hf1 : fpow (x leaf) (r - 1) = mul (x leaf) (fpow (x leaf) (r - 1 - 1)) := by
          obtain ⟨m, hm⟩ : ∃ m, r - 1 = m + 1 := ⟨r - 1 - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel]; rfl
        rw [hf2, hf1]
        rw [← mul_assoc (x leaf) (natCast 2), mul_comm (x leaf) (natCast 2), mul_assoc, mul_assoc]

/-- Theorem A: For all `n ≥ 2` and `a, b ≥ 2` with `a + b ≤ 2 * n - 1`,
`evalD n (mulTree n (eval1 n (comb a) x) (eval1 n (comb b) x)) = 0`. -/
theorem evalD_comb_comb (n a b : Nat) (hn : 2 ≤ n) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a + b ≤ 2 * n - 1) (x : CTree → F) :
    evalD n (mulTree n (eval1 n (Tree1.comb a) x) (eval1 n (Tree1.comb b) x)) = zero := by
  -- WLOG a ≤ b by commutativity of mulTree
  suffices hle : ∀ a b : Nat, 2 ≤ a → a ≤ b → a + b ≤ 2 * n - 1 →
      evalD n (mulTree n (eval1 n (Tree1.comb a) x) (eval1 n (Tree1.comb b) x)) = zero by
    by_cases h : a ≤ b
    · exact hle a b ha h hab
    · rw [mulTree_comm]
      exact hle b a hb (by omega) (by omega)
  intro a b ha hab' hsum
  have han : a ≤ n - 1 := by omega
  have h1 : evalD n (mulTree n (eval1 n (Tree1.comb a) x) (eval1 n (Tree1.comb b) x)) =
      sub (neg (mul (natCast 2) (mul (eval1 n (Tree1.comb a) x (P n)) (eval1 n (Tree1.comb b) x (P n)))))
        (sumRange 2 n (fun k =>
          add (mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb b) x))))
              (mul (eval1 n (Tree1.comb b) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x)))))) :=
    evalD_mulTree n n hn (Nat.le_refl n) _ _
  rw [h1, sumRange_add]
  -- Evaluate the first sum: for k < a, eval1 n (comb a) x (P k) = 0, so it starts at k = a!
  have hS1_split : sumRange 2 n (fun k =>
        mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb b) x)))) =
      add (mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
               (evalD (n - a + 1) (eval1 n (Tree1.comb (b - a + 2)) x)))
          (sumRange (a + 1) n (fun k =>
            mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb b) x))))) := by
    rw [sumRange_split ha (by omega : a ≤ n)]
    rw [sumRange_zero_fun 2 a (fun k hk1 hk2 => by
      rw [eval1_comb_P n a k ha (by omega) x]
      have hnot : ¬ (a ≤ k ∧ k ≤ 2 * n) := by omega
      simp only [hnot, ite_false, zero_mul])]
    rw [zero_add, sumRange_succ_left (by omega : a < n)]
    congr 1
    rw [eval1_comb_P n a a ha (by omega) x]
    have hcond : a ≤ a ∧ a ≤ 2 * n := ⟨Nat.le_refl a, by omega⟩
    simp only [hcond, and_self, ite_true]
    have haa : a - a + 1 = 1 := by omega
    rw [haa]
    have hd_eq : evalD (n - a + 1) (lstarPow (a - 2) (eval1 n (Tree1.comb b) x)) =
        mul (fpow (x leaf) (a - 2)) (evalD (n - a + 1) (eval1 n (Tree1.comb (b - a + 2)) x)) := by
      rw [← evalD_smul]
      apply evalD_congr
      intro w hw
      rw [lstarPow_comb n (a - 2) b (by omega) x w (by omega)]
      have hlt : a - 2 + 1 < b := by omega
      simp only [hlt, ite_true]
      have hba : b - (a - 2) = b - a + 2 := by omega
      rw [hba]
    rw [hd_eq]
    have hP1 : P 1 = leaf := rfl
    rw [hP1]
    have hpow : mul (mul (fpow (x leaf) (a - 1)) (x leaf)) (fpow (x leaf) (a - 2)) =
        fpow (x leaf) (2 * a - 2) := by
      have h1' : mul (fpow (x leaf) (a - 1)) (x leaf) = fpow (x leaf) a := by
        rw [mul_comm, ← fpow]; congr 1; omega
      rw [h1', ← fpow_add]; congr 1; omega
    rw [← mul_assoc (mul (natCast 2) _), mul_assoc (natCast 2), hpow]
  -- Now expand `evalD (n - a + 1) (eval1 n (comb (b - a + 2)) x)` using `evalD_mulTree`!
  -- Notice `comb (b - a + 2) = mul var (comb (b - a + 1))`!
  have hcomb_ba : Tree1.comb (b - a + 2) = Tree1.mul Tree1.var (Tree1.comb (b - a + 1)) := by
    obtain ⟨j, hj⟩ : ∃ j, b - a + 2 = j + 2 := ⟨b - a, by omega⟩
    have hj1 : b - a + 1 = j + 1 := by omega
    rw [hj, hj1]; rfl
  have hexp : evalD (n - a + 1) (eval1 n (Tree1.comb (b - a + 2)) x) =
      sub (neg (mul (natCast 2) (mul (x (P (n - a + 1))) (eval1 n (Tree1.comb (b - a + 1)) x (P (n - a + 1))))))
        (sumRange 2 (n - a + 1) (fun j =>
          add (mul (x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) (eval1 n (Tree1.comb (b - a + 1)) x))))
              (mul (eval1 n (Tree1.comb (b - a + 1)) x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x))))) := by
    rw [hcomb_ba]
    exact evalD_mulTree n (n - a + 1) (by omega) (by omega) x (eval1 n (Tree1.comb (b - a + 1)) x)
  by_cases heq_ab : a = b
  · subst heq_ab
    -- When a = b, the two sums in `evalD_mulTree` are IDENTICAL!
    rw [hS1_split]
    have hba2 : a - a + 2 = 2 := by omega
    have hba1 : a - a + 1 = 1 := by omega
    rw [hba2] at hexp
    rw [hba1] at hexp
    rw [hba2, hexp, sumRange_add]
    -- Piece 1: top term
    have htop : mul (natCast 2) (mul (eval1 n (Tree1.comb a) x (P n)) (eval1 n (Tree1.comb a) x (P n))) =
        mul (natCast 2) (mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
          (mul (natCast 2) (mul (x (P (n - a + 1))) (x (P (n - a + 1)))))) := by
      rw [eval1_comb_P n a n ha (by omega) x]
      have hc : a ≤ n ∧ n ≤ 2 * n := ⟨by omega, by omega⟩
      simp only [hc, and_self, ite_true]
      have hp : mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (a - 1)) = fpow (x leaf) (2 * a - 2) := by
        rw [← fpow_add]; congr 1; omega
      rw [← hp]
      have hmid : ∀ (c2 fp xn : F),
          mul c2 (mul (mul c2 (mul fp xn)) (mul c2 (mul fp xn))) =
          mul c2 (mul (mul c2 (mul fp fp)) (mul c2 (mul xn xn))) := by
        intro c2 fp xn
        have h1' : mul (mul fp xn) (mul fp xn) = mul (mul fp fp) (mul xn xn) := by
          rw [mul_assoc fp xn, ← mul_assoc xn fp, mul_comm xn fp, mul_assoc fp xn, ← mul_assoc fp fp]
        have hL : mul c2 (mul (mul c2 (mul fp xn)) (mul c2 (mul fp xn))) =
            mul c2 (mul c2 (mul c2 (mul (mul fp fp) (mul xn xn)))) := by
          rw [mul_assoc c2 (mul fp xn), ← mul_assoc (mul fp xn) c2, mul_comm (mul fp xn) c2,
              mul_assoc c2 (mul fp xn), h1']
        have hR : mul c2 (mul (mul c2 (mul fp fp)) (mul c2 (mul xn xn))) =
            mul c2 (mul c2 (mul c2 (mul (mul fp fp) (mul xn xn)))) := by
          rw [mul_assoc c2 (mul fp fp), ← mul_assoc (mul fp fp) c2, mul_comm (mul fp fp) c2,
              mul_assoc c2 (mul fp fp)]
        rw [hL, hR]
      exact hmid (natCast 2) (fpow (x leaf) (a - 1)) (x (P (n - a + 1)))
    have htail : sumRange (a + 1) n (fun k =>
          mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x)))) =
        add (mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
              (sumRange 2 (n - a + 1) (fun j => mul (x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x)))))
            (mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
              (sumRange 2 (n - a + 1) (fun j => mul (x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x))))) := by
      have hsh : sumRange (a + 1) n (fun k =>
            mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x)))) =
          sumRange 2 (n - a + 1) (fun j =>
            mul (eval1 n (Tree1.comb a) x (P (j + (a - 1))))
                (evalD (n - (j + (a - 1)) + 1) (lstarPow (j + (a - 1) - 2) (eval1 n (Tree1.comb a) x)))) := by
        have h1' : 2 + (a - 1) = a + 1 := by omega
        have h2' : (n - a + 1) + (a - 1) = n := by omega
        have h0 := sumRange_shift 2 (n - a + 1) (a - 1) (fun k =>
            mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x))))
        rw [h1', h2'] at h0
        exact h0
      rw [hsh, ← two_mul, ← mul_assoc, ← sumRange_mul_left]
      apply sumRange_congr
      intro j hj1 hj2
      rw [eval1_comb_P n a (j + (a - 1)) ha (by omega) x]
      have hc : a ≤ j + (a - 1) ∧ j + (a - 1) ≤ 2 * n := ⟨by omega, by omega⟩
      simp only [hc, and_self, ite_true]
      have hja : j + (a - 1) - a + 1 = j := by omega
      have hnj : n - (j + (a - 1)) + 1 = n - a + 1 - j + 1 := by omega
      rw [hja, hnj]
      have hd_eq : evalD (n - a + 1 - j + 1) (lstarPow (j + (a - 1) - 2) (eval1 n (Tree1.comb a) x)) =
          mul (natCast 2) (mul (fpow (x leaf) (a - 1)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x))) := by
        rw [← evalD_smul, ← evalD_smul]
        apply evalD_congr
        intro w hw
        rw [lstarPow_comb n (j + (a - 1) - 2) a ha x w (by omega)]
        have hnot : ¬ (j + (a - 1) - 2 + 1 < a) := by omega
        simp only [hnot, ite_false]
        have hsub : j + (a - 1) - 2 - (a - 1) = j - 2 := by omega
        rw [hsub]
      rw [hd_eq]
      have hp : mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (a - 1)) = fpow (x leaf) (2 * a - 2) := by
        rw [← fpow_add]; congr 1; omega
      rw [← hp]
      have hre : ∀ (c2 fp xj d : F),
          mul (mul c2 (mul fp xj)) (mul c2 (mul fp d)) =
          mul (mul c2 (mul c2 (mul fp fp))) (mul xj d) := by
        intro c2 fp xj d
        have h1' : mul (mul fp xj) (mul fp d) = mul (mul fp fp) (mul xj d) := by
          rw [mul_assoc fp xj, ← mul_assoc xj fp, mul_comm xj fp, mul_assoc fp xj, ← mul_assoc fp fp]
        rw [mul_assoc c2 (mul fp xj), ← mul_assoc (mul fp xj) c2, mul_comm (mul fp xj) c2,
            mul_assoc c2 (mul fp xj), h1', ← mul_assoc c2 (mul fp fp), ← mul_assoc c2 (mul c2 (mul fp fp))]
      exact hre (natCast 2) (fpow (x leaf) (a - 1)) (x (P j)) _
    rw [htop, htail]
    have halg : ∀ (M X U : F),
        sub (neg (mul (natCast 2) (mul M X)))
            (add (add (mul M (sub (neg X) (add U U))) (add (mul M U) (mul M U)))
                 (add (mul M (sub (neg X) (add U U))) (add (mul M U) (mul M U)))) = zero := by
      intro M X U
      have hsimp : add (mul M (sub (neg X) (add U U))) (add (mul M U) (mul M U)) = neg (mul M X) := by
        rw [mul_sub, mul_neg, left_distrib]
        unfold sub
        rw [add_assoc, neg_add, add_zero]
      rw [hsimp, ← two_mul, mul_neg, sub_self]
    exact halg (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
               (mul (natCast 2) (mul (x (P (n - a + 1))) (x (P (n - a + 1)))))
               (sumRange 2 (n - a + 1) (fun j => mul (x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x))))
  · -- Case a < b:
    have hab_lt : a < b := by omega
    have hba2 : 2 ≤ b - a + 1 := by omega
    rw [hS1_split, hexp, sumRange_add]
    -- 1. Top term:
    have htop : mul (natCast 2) (mul (eval1 n (Tree1.comb a) x (P n)) (eval1 n (Tree1.comb b) x (P n))) =
        mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
            (mul (natCast 2) (mul (x (P (n - a + 1))) (eval1 n (Tree1.comb (b - a + 1)) x (P (n - a + 1))))) := by
      rw [eval1_comb_P n a n ha (by omega) x, eval1_comb_P n b n (by omega) (by omega) x,
          eval1_comb_P n (b - a + 1) (n - a + 1) hba2 (by omega) x]
      have hca : a ≤ n ∧ n ≤ 2 * n := ⟨by omega, by omega⟩
      simp only [hca, and_self, ite_true]
      by_cases hbn : b ≤ n
      · have hcb : b ≤ n ∧ n ≤ 2 * n := ⟨hbn, by omega⟩
        have hcc : b - a + 1 ≤ n - a + 1 ∧ n - a + 1 ≤ 2 * n := ⟨by omega, by omega⟩
        simp only [hcb, hcc, and_self, ite_true]
        have hidx : n - a + 1 - (b - a + 1) + 1 = n - b + 1 := by omega
        rw [hidx]
        have hp1 : mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (b - 1)) = fpow (x leaf) (a + b - 2) := by
          rw [← fpow_add]; congr 1; omega
        have hp2 : mul (fpow (x leaf) (2 * a - 2)) (fpow (x leaf) (b - a + 1 - 1)) = fpow (x leaf) (a + b - 2) := by
          rw [← fpow_add]; congr 1; omega
        have hre : ∀ (c2 fa fb f2a fba x1 x2 : F),
            mul fa fb = mul f2a fba →
            mul c2 (mul (mul c2 (mul fa x1)) (mul c2 (mul fb x2))) =
            mul (mul c2 f2a) (mul c2 (mul x1 (mul c2 (mul fba x2)))) := by
          intro c2 fa fb f2a fba x1 x2 hfp
          have hL : mul c2 (mul (mul c2 (mul fa x1)) (mul c2 (mul fb x2))) =
              mul (mul c2 (mul c2 c2)) (mul (mul fa fb) (mul x1 x2)) := by
            have h1' : mul (mul fa x1) (mul fb x2) = mul (mul fa fb) (mul x1 x2) := by
              rw [mul_assoc fa x1, ← mul_assoc x1 fb, mul_comm x1 fb, mul_assoc fb x1, ← mul_assoc fa fb]
            rw [mul_assoc c2 (mul fa x1), ← mul_assoc (mul fa x1) c2, mul_comm (mul fa x1) c2,
                mul_assoc c2 (mul fa x1), h1', ← mul_assoc c2 c2, ← mul_assoc (mul c2 c2) c2,
                mul_comm (mul c2 c2) c2]
          have hR : mul (mul c2 f2a) (mul c2 (mul x1 (mul c2 (mul fba x2)))) =
              mul (mul c2 (mul c2 c2)) (mul (mul f2a fba) (mul x1 x2)) := by
            have h2' : mul x1 (mul c2 (mul fba x2)) = mul c2 (mul fba (mul x1 x2)) := by
              rw [← mul_assoc x1 c2, mul_comm x1 c2, mul_assoc c2 x1,
                  ← mul_assoc x1 fba, mul_comm x1 fba, mul_assoc fba x1]
            rw [h2', ← mul_assoc c2 c2, mul_assoc c2 f2a,
                ← mul_assoc f2a (mul c2 c2), mul_comm f2a (mul c2 c2),
                mul_assoc (mul c2 c2) f2a, ← mul_assoc c2 (mul c2 c2), ← mul_assoc f2a fba]
          rw [hL, hR, hfp]
        exact hre (natCast 2) (fpow (x leaf) (a - 1)) (fpow (x leaf) (b - 1))
                  (fpow (x leaf) (2 * a - 2)) (fpow (x leaf) (b - a + 1 - 1))
                  (x (P (n - a + 1))) (x (P (n - b + 1))) (by rw [hp1, hp2])
      · have hcc : ¬ (b - a + 1 ≤ n - a + 1 ∧ n - a + 1 ≤ 2 * n) := by omega
        simp only [hbn, false_and, hcc, ite_false, mul_zero]
    -- 2. T1 = M * U1:
    have hT1 : sumRange (a + 1) n (fun k =>
          mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb b) x)))) =
        mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
            (sumRange 2 (n - a + 1) (fun j =>
              mul (x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) (eval1 n (Tree1.comb (b - a + 1)) x))))) := by
      have hsh : sumRange (a + 1) n (fun k =>
            mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb b) x)))) =
          sumRange 2 (n - a + 1) (fun j =>
            mul (eval1 n (Tree1.comb a) x (P (j + (a - 1))))
                (evalD (n - (j + (a - 1)) + 1) (lstarPow (j + (a - 1) - 2) (eval1 n (Tree1.comb b) x)))) := by
        have h1' : 2 + (a - 1) = a + 1 := by omega
        have h2' : (n - a + 1) + (a - 1) = n := by omega
        have h0 := sumRange_shift 2 (n - a + 1) (a - 1) (fun k =>
            mul (eval1 n (Tree1.comb a) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb b) x))))
        rw [h1', h2'] at h0
        exact h0
      rw [hsh, ← sumRange_mul_left]
      apply sumRange_congr
      intro j hj1 hj2
      rw [eval1_comb_P n a (j + (a - 1)) ha (by omega) x]
      have hc : a ≤ j + (a - 1) ∧ j + (a - 1) ≤ 2 * n := ⟨by omega, by omega⟩
      simp only [hc, and_self, ite_true]
      have hja : j + (a - 1) - a + 1 = j := by omega
      have hnj : n - (j + (a - 1)) + 1 = n - a + 1 - j + 1 := by omega
      rw [hja, hnj]
      have hd_eq : evalD (n - a + 1 - j + 1) (lstarPow (j + (a - 1) - 2) (eval1 n (Tree1.comb b) x)) =
          mul (fpow (x leaf) (a - 1))
              (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) (eval1 n (Tree1.comb (b - a + 1)) x))) := by
        rw [← evalD_smul]
        apply evalD_congr
        intro w hw
        rw [lstarPow_comb n (j + (a - 1) - 2) b (by omega) x w (by omega)]
        rw [lstarPow_comb n (j - 2) (b - a + 1) hba2 x w (by omega)]
        by_cases hlt : j - 2 + 1 < b - a + 1
        · have hlt2 : j + (a - 1) - 2 + 1 < b := by omega
          simp only [hlt, hlt2, ite_true]
          have hsub : b - (j + (a - 1) - 2) = b - a + 1 - (j - 2) := by omega
          have hp : fpow (x leaf) (j + (a - 1) - 2) = mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (j - 2)) := by
            rw [← fpow_add]; congr 1; omega
          rw [hsub, hp, mul_assoc]
        · have hlt2 : ¬ (j + (a - 1) - 2 + 1 < b) := by omega
          simp only [hlt, hlt2, ite_false]
          have hsub : j + (a - 1) - 2 - (b - 1) = j - 2 - (b - a + 1 - 1) := by omega
          have hp : fpow (x leaf) (b - 1) = mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (b - a + 1 - 1)) := by
            rw [← fpow_add]; congr 1; omega
          rw [hsub, hp, ← mul_assoc (fpow (x leaf) (a - 1)) (natCast 2),
              mul_comm (fpow (x leaf) (a - 1)) (natCast 2), mul_assoc, mul_assoc]
      rw [hd_eq]
      have hp : mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (a - 1)) = fpow (x leaf) (2 * a - 2) := by
        rw [← fpow_add]; congr 1; omega
      rw [← hp]
      have hre : ∀ (c2 fp xj d : F),
          mul (mul c2 (mul fp xj)) (mul fp d) = mul (mul c2 (mul fp fp)) (mul xj d) := by
        intro c2 fp xj d
        rw [mul_assoc c2 (mul fp xj), mul_assoc fp xj, ← mul_assoc xj fp, mul_comm xj fp,
            mul_assoc fp xj, ← mul_assoc fp fp, ← mul_assoc c2 (mul fp fp)]
      exact hre (natCast 2) (fpow (x leaf) (a - 1)) (x (P j)) _
    -- 3. S2 = M * U2:
    have hS2 : sumRange 2 n (fun k =>
          mul (eval1 n (Tree1.comb b) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x)))) =
        mul (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
            (sumRange 2 (n - a + 1) (fun j =>
              mul (eval1 n (Tree1.comb (b - a + 1)) x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x)))) := by
      rw [sumRange_split (by omega : 2 ≤ a + 1) (by omega : a + 1 ≤ n)]
      rw [sumRange_zero_fun 2 (a + 1) (fun k hk1 hk2 => by
        rw [eval1_comb_P n b k (by omega) (by omega) x]
        have hnot : ¬ (b ≤ k ∧ k ≤ 2 * n) := by omega
        simp only [hnot, ite_false, zero_mul])]
      rw [zero_add]
      have hsh : sumRange (a + 1) n (fun k =>
            mul (eval1 n (Tree1.comb b) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x)))) =
          sumRange 2 (n - a + 1) (fun j =>
            mul (eval1 n (Tree1.comb b) x (P (j + (a - 1))))
                (evalD (n - (j + (a - 1)) + 1) (lstarPow (j + (a - 1) - 2) (eval1 n (Tree1.comb a) x)))) := by
        have h1' : 2 + (a - 1) = a + 1 := by omega
        have h2' : (n - a + 1) + (a - 1) = n := by omega
        have h0 := sumRange_shift 2 (n - a + 1) (a - 1) (fun k =>
            mul (eval1 n (Tree1.comb b) x (P k)) (evalD (n - k + 1) (lstarPow (k - 2) (eval1 n (Tree1.comb a) x))))
        rw [h1', h2'] at h0
        exact h0
      rw [hsh, ← sumRange_mul_left]
      apply sumRange_congr
      intro j hj1 hj2
      have hnj : n - (j + (a - 1)) + 1 = n - a + 1 - j + 1 := by omega
      rw [hnj]
      have hB_eq : eval1 n (Tree1.comb b) x (P (j + (a - 1))) =
          mul (fpow (x leaf) (a - 1)) (eval1 n (Tree1.comb (b - a + 1)) x (P j)) := by
        rw [eval1_comb_P n b (j + (a - 1)) (by omega) (by omega) x,
            eval1_comb_P n (b - a + 1) j hba2 (by omega) x]
        by_cases hbj : b - a + 1 ≤ j
        · have hc1 : b ≤ j + (a - 1) ∧ j + (a - 1) ≤ 2 * n := ⟨by omega, by omega⟩
          have hc2 : b - a + 1 ≤ j ∧ j ≤ 2 * n := ⟨hbj, by omega⟩
          simp only [hc1, hc2, and_self, ite_true]
          have hidx : j + (a - 1) - b + 1 = j - (b - a + 1) + 1 := by omega
          have hp : fpow (x leaf) (b - 1) = mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (b - a + 1 - 1)) := by
            rw [← fpow_add]; congr 1; omega
          rw [hidx, hp, ← mul_assoc (fpow (x leaf) (a - 1)) (natCast 2),
              mul_comm (fpow (x leaf) (a - 1)) (natCast 2), mul_assoc, mul_assoc]
        · have hc1 : ¬ (b ≤ j + (a - 1) ∧ j + (a - 1) ≤ 2 * n) := by omega
          have hc2 : ¬ (b - a + 1 ≤ j ∧ j ≤ 2 * n) := by omega
          simp only [hc1, hc2, ite_false, mul_zero]
      have hd_eq : evalD (n - a + 1 - j + 1) (lstarPow (j + (a - 1) - 2) (eval1 n (Tree1.comb a) x)) =
          mul (natCast 2) (mul (fpow (x leaf) (a - 1)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x))) := by
        rw [← evalD_smul, ← evalD_smul]
        apply evalD_congr
        intro w hw
        rw [lstarPow_comb n (j + (a - 1) - 2) a ha x w (by omega)]
        have hnot : ¬ (j + (a - 1) - 2 + 1 < a) := by omega
        simp only [hnot, ite_false]
        have hsub : j + (a - 1) - 2 - (a - 1) = j - 2 := by omega
        rw [hsub]
      rw [hB_eq, hd_eq]
      have hp : mul (fpow (x leaf) (a - 1)) (fpow (x leaf) (a - 1)) = fpow (x leaf) (2 * a - 2) := by
        rw [← fpow_add]; congr 1; omega
      rw [← hp]
      have hre : ∀ (c2 fp cj d : F),
          mul (mul fp cj) (mul c2 (mul fp d)) = mul (mul c2 (mul fp fp)) (mul cj d) := by
        intro c2 fp cj d
        rw [← mul_assoc (mul fp cj) c2, mul_comm (mul fp cj) c2, mul_assoc c2 (mul fp cj),
            mul_assoc fp cj, ← mul_assoc cj fp, mul_comm cj fp, mul_assoc fp cj,
            ← mul_assoc fp fp, ← mul_assoc c2 (mul fp fp)]
      exact hre (natCast 2) (fpow (x leaf) (a - 1)) (eval1 n (Tree1.comb (b - a + 1)) x (P j)) _
    rw [htop, hT1, hS2]
    have halg : ∀ (M X U1 U2 : F),
        sub (neg (mul M X))
            (add (add (mul M (sub (neg X) (add U1 U2))) (mul M U1)) (mul M U2)) = zero := by
      intro M X U1 U2
      rw [mul_sub, mul_neg, left_distrib]
      change sub (neg (mul M X))
          (add (add (add (neg (mul M X)) (neg (add (mul M U1) (mul M U2)))) (mul M U1)) (mul M U2)) = zero
      rw [add_assoc (neg (mul M X)), add_assoc (neg (mul M X)),
          add_assoc (neg (add (mul M U1) (mul M U2))), neg_add, add_zero, sub_self]
    exact halg (mul (natCast 2) (fpow (x leaf) (2 * a - 2)))
               (mul (natCast 2) (mul (x (P (n - a + 1))) (eval1 n (Tree1.comb (b - a + 1)) x (P (n - a + 1)))))
               (sumRange 2 (n - a + 1) (fun j =>
                 mul (x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) (eval1 n (Tree1.comb (b - a + 1)) x)))))
               (sumRange 2 (n - a + 1) (fun j =>
                 mul (eval1 n (Tree1.comb (b - a + 1)) x (P j)) (evalD (n - a + 1 - j + 1) (lstarPow (j - 2) x))))

omit [CharZeroField F] in
theorem lstarPow_eq_applyL (r : Nat) (v : CTree → F) (w : CTree) :
    lstarPow r v w = v (applyL r w) := by
  induction r generalizing v w with
  | zero => rfl
  | succ r' ih =>
    change lstarPow r' (lstar v) w = v (applyL (r' + 1) w)
    rw [ih (lstar v) w]
    rfl

omit [CharZeroField F] in
theorem lstarPow_one (v : CTree → F) (w : CTree) : lstarPow 1 v w = lstar v w := rfl

theorem neg_sumRange (a b : Nat) (f : Nat → F) :
    neg (sumRange a b f) = sumRange a b (fun k => neg (f k)) := by
  induction b with
  | zero => simp only [sumRange_empty (Nat.zero_le a), neg_zero]
  | succ b' ih =>
    by_cases h : a ≤ b'
    · rw [sumRange_succ_right h, sumRange_succ_right h, neg_add_distrib, ih]
    · rw [sumRange_empty (by omega : b' + 1 ≤ a), sumRange_empty (by omega : b' + 1 ≤ a), neg_zero]

omit [CharZeroField F] in
theorem lstarPow_succ_eq (k : Nat) (v : CTree → F) (w : CTree) :
    lstarPow (k + 1) v w = lstar v (applyL k w) := by
  rw [lstarPow_eq_applyL]; rfl

omit [CharZeroField F] in
theorem lstarPow_P (k r : Nat) (v : CTree → F) (hk : 1 ≤ k) :
    lstarPow r v (P k) = v (P (k + r)) := by
  rw [lstarPow_eq_applyL, applyL_P r k hk]
  have h : r + k = k + r := by omega
  rw [h]

theorem evalS_zero (m : Nat) : evalS m (fun _ : CTree => (zero : F)) = zero := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    cases m' with
    | zero => exact evalD_one_eq _
    | succ m'' =>
      simp only [evalS]
      have h0 : lstarPow 2 (fun _ : CTree => (zero : F)) = fun _ => zero := rfl
      rw [h0, ih, evalD_zero, zero_add]

theorem beta_antisymm (n : Nat) (a b : CTree → F) :
    beta n a b = neg (beta n b a) := by
  unfold beta
  rw [neg_sumRange]
  apply sumRange_congr
  intro k hk1 hk2
  rw [neg_sub]

theorem beta_zero_right (n : Nat) (a : CTree → F) :
    beta n a (fun _ => zero) = zero := by
  unfold beta
  apply sumRange_zero_fun
  intro k hk1 hk2
  have h0 : lstarPow (k - 1) (fun _ : CTree => (zero : F)) = fun _ => zero := by
    funext w; rw [lstarPow_eq_applyL]
  rw [h0, evalS_zero, mul_zero, zero_mul, sub_zero]

theorem beta_congr_right (n : Nat) (a b1 b2 : CTree → F)
    (hb : ∀ w : CTree, deg w ≤ 2 * n → b1 w = b2 w) :
    beta n a b1 = beta n a b2 := by
  unfold beta
  apply sumRange_congr
  intro k hk1 hk2
  have hPk : b1 (P k) = b2 (P k) := hb (P k) (by rw [deg_P k hk1]; omega)
  have hS : evalS (n - k + 1) (lstarPow (k - 1) b1) = evalS (n - k + 1) (lstarPow (k - 1) b2) := by
    apply evalS_congr
    intro w hw
    rw [lstarPow_eq_applyL, lstarPow_eq_applyL]
    apply hb
    rw [deg_applyL]; omega
  rw [hPk, hS]

theorem add_sub_cancel_right (a b : F) : sub (add a b) b = a := by
  unfold sub
  rw [add_assoc, add_comm b (neg b), neg_add, add_zero]

def Tree1.prependVar : Nat → Tree1 → Tree1
  | 0, U => U
  | s + 1, U => Tree1.mul Tree1.var (Tree1.prependVar s U)

theorem Tree1.deg_prependVar (s : Nat) (U : Tree1) :
    (Tree1.prependVar s U).deg = s + U.deg := by
  induction s with
  | zero => simp [Tree1.prependVar]
  | succ s' ih => simp [Tree1.prependVar, Tree1.deg, ih]; omega

theorem Tree1.isComb_prependVar (s : Nat) (U : Tree1) (hU : U.isComb = false) :
    (Tree1.prependVar s U).isComb = false := by
  induction s with
  | zero => exact hU
  | succ s' ih =>
    simp only [Tree1.prependVar, Tree1.isComb, ih, Bool.and_false, Bool.false_or]
    cases h : Tree1.prependVar s' U with
    | var => rw [h] at ih; simp [Tree1.isComb] at ih
    | mul _ _ => rfl

/-- Decomposition of any non-comb `Tree1` into `s` leading `var`s and a heavy core `mul U1 U2`
with `2 ≤ U1.deg` and `2 ≤ U2.deg`. -/
theorem noncomb_decomp (n : Nat) (T : Tree1) (hT : T.isComb = false) (x : CTree → F) :
    ∃ (s : Nat) (U1 U2 : Tree1),
      2 ≤ U1.deg ∧ 2 ≤ U2.deg ∧
      s + U1.deg + U2.deg = T.deg ∧
      eval1 n T x = eval1 n (Tree1.prependVar s (Tree1.mul U1 U2)) x := by
  induction T with
  | var => simp [Tree1.isComb] at hT
  | mul l r ihl ihr =>
    cases l with
    | var =>
      have hr : r.isComb = false := by
        cases hrc : r.isComb
        · rfl
        · simp [Tree1.isComb, hrc] at hT
      obtain ⟨s, U1, U2, h1, h2, hdeg, heq⟩ := ihr hr
      refine ⟨s + 1, U1, U2, h1, h2, ?_, ?_⟩
      · simp [Tree1.deg]; omega
      · simp only [eval1, Tree1.prependVar, heq]
    | mul l1 l2 =>
      cases r with
      | var =>
        have hl : (Tree1.mul l1 l2).isComb = false := by
          have hstep : ((Tree1.mul l1 l2).mul Tree1.var).isComb = (Tree1.mul l1 l2).isComb := by
            simp [Tree1.isComb]
          rw [← hstep]; exact hT
        obtain ⟨s, U1, U2, h1, h2, hdeg, heq⟩ := ihl hl
        refine ⟨s + 1, U1, U2, h1, h2, ?_, ?_⟩
        · simp [Tree1.deg] at hdeg ⊢; omega
        · change mulTree n (eval1 n (Tree1.mul l1 l2) x) x =
            mulTree n x (eval1 n (Tree1.prependVar s (Tree1.mul U1 U2)) x)
          rw [mulTree_comm, heq]
      | mul r1 r2 =>
        refine ⟨0, Tree1.mul l1 l2, Tree1.mul r1 r2, ?_, ?_, ?_, rfl⟩
        · have := l1.deg_pos; have := l2.deg_pos; simp [Tree1.deg]; omega
        · have := r1.deg_pos; have := r2.deg_pos; simp [Tree1.deg]; omega
        · simp [Tree1.deg]

theorem lstar_eval1_heavy (n : Nat) (U1 U2 : Tree1) (h1 : 2 ≤ U1.deg) (h2 : 2 ≤ U2.deg)
    (x : CTree → F) (w : CTree) :
    lstar (eval1 n (Tree1.mul U1 U2) x) w = zero := by
  change mulTree n (eval1 n U1 x) (eval1 n U2 x) (node leaf w) = zero
  unfold mulTree
  dsimp only
  split
  · rfl
  · split
    · have ha : eval1 n U1 x leaf = zero := eval1_ge2_leaf n U1 h1 x
      rw [ha, zero_mul, mul_zero]
    · have ha : eval1 n U1 x leaf = zero := eval1_ge2_leaf n U1 h1 x
      have hb : eval1 n U2 x leaf = zero := eval1_ge2_leaf n U2 h2 x
      rw [ha, hb, zero_mul, mul_zero, add_zero]

theorem lstarPow_prependVar (n k s : Nat) (U1 U2 : Tree1) (h1 : 2 ≤ U1.deg) (h2 : 2 ≤ U2.deg)
    (x : CTree → F) (w : CTree) (hw : k + deg w ≤ 2 * n) :
    lstarPow k (eval1 n (Tree1.prependVar s (Tree1.mul U1 U2)) x) w =
      if k ≤ s then
        mul (fpow (x leaf) k) (eval1 n (Tree1.prependVar (s - k) (Tree1.mul U1 U2)) x w)
      else zero := by
  induction k generalizing s w with
  | zero =>
    have h0 : 0 ≤ s := Nat.zero_le s
    simp only [h0, ite_true, lstarPow, fpow, one_mul, Nat.sub_zero]
  | succ k' ih =>
    cases s with
    | zero =>
      have hnot : ¬ (k' + 1 ≤ 0) := by omega
      simp only [hnot, ite_false, Tree1.prependVar]
      rw [lstarPow_succ_eq]
      exact lstar_eval1_heavy n U1 U2 h1 h2 x (applyL k' w)
    | succ s' =>
      simp only [Tree1.prependVar, eval1]
      have hv0 : eval1 n (Tree1.prependVar s' (Tree1.mul U1 U2)) x leaf = zero := by
        apply eval1_ge2_leaf
        rw [Tree1.deg_prependVar]
        simp [Tree1.deg]; omega
      rw [lstarPow_mulTree_x_v n k' x _ hv0 w (by omega)]
      rw [ih s' w (by omega)]
      by_cases hk : k' ≤ s'
      · have hk2 : k' + 1 ≤ s' + 1 := by omega
        simp only [hk, hk2, ite_true]
        have hsub : s' + 1 - (k' + 1) = s' - k' := by omega
        rw [hsub, ← mul_assoc, ← fpow]
      · have hk2 : ¬ (k' + 1 ≤ s' + 1) := by omega
        simp only [hk, hk2, ite_false, mul_zero]

theorem eval1_heavy_isComb (U1 U2 : Tree1) (h1 : 2 ≤ U1.deg) (h2 : 2 ≤ U2.deg) :
    (Tree1.mul U1 U2).isComb = false := by
  cases U1 with
  | var => simp [Tree1.deg] at h1
  | mul _ _ =>
    cases U2 with
    | var => simp [Tree1.deg] at h2
    | mul _ _ => rfl

/-- Helper: if `v (P k) = 0` for all `k ≥ 1`, then
`sumRange 1 m (fun j => x (P j) * evalD (m - j + 1) (lstarPow (j - 1) v)) =
 sub (beta m x v) (beta (m - 1) x (lstarPow 2 v))` for `2 ≤ m`. -/
theorem sum_x_evalD_eq_beta_diff (m : Nat) (hm : 2 ≤ m) (x v : CTree → F)
    (hvP : ∀ k : Nat, 1 ≤ k → v (P k) = zero) :
    sumRange 1 m (fun j => mul (x (P j)) (evalD (m - j + 1) (lstarPow (j - 1) v))) =
      sub (beta m x v) (beta (m - 1) x (lstarPow 2 v)) := by
  -- First, beta m x v = sumRange 1 (m + 1) (fun j => x(P j) * evalS (m - j + 1) (lstarPow (j - 1) v))
  have hb1 : beta m x v =
      sumRange 1 (m + 1) (fun j => mul (x (P j)) (evalS (m - j + 1) (lstarPow (j - 1) v))) := by
    unfold beta
    apply sumRange_congr
    intro j hj1 hj2
    rw [hvP j hj1, zero_mul, sub_zero]
  -- At j = m, evalS 1 (lstarPow (m - 1) v) = v (P (m + 1)) = 0!
  have hb1' : beta m x v =
      sumRange 1 m (fun j => mul (x (P j)) (evalS (m - j + 1) (lstarPow (j - 1) v))) := by
    rw [hb1, sumRange_succ_right (by omega : 1 ≤ m)]
    have hm1 : m - m + 1 = 1 := by omega
    rw [hm1, evalS, evalD_one_eq]
    have hl : lstarPow (m - 1) v (P 2) = zero := by
      rw [lstarPow_P 2 (m - 1) v (by omega)]
      exact hvP (2 + (m - 1)) (by omega)
    rw [hl, mul_zero, add_zero]
  -- Second, beta (m - 1) x (lstarPow 2 v) = sumRange 1 m (fun j => x(P j) * evalS (m - j) (lstarPow (j + 1) v))
  have hb2 : beta (m - 1) x (lstarPow 2 v) =
      sumRange 1 m (fun j => mul (x (P j)) (evalS (m - j) (lstarPow (j + 1) v))) := by
    unfold beta
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    apply sumRange_congr
    intro j hj1 hj2
    have hlvP : lstarPow 2 v (P j) = zero := by
      rw [lstarPow_P j 2 v hj1]
      exact hvP (j + 2) (by omega)
    rw [hlvP, zero_mul, sub_zero]
    have h1 : m - 1 - j + 1 = m - j := by omega
    rw [h1]
    congr 2
    funext w
    rw [lstarPow_eq_applyL, lstarPow_eq_applyL, lstarPow_eq_applyL, ← applyL_add]
    have h2 : 2 + (j - 1) = j + 1 := by omega
    rw [h2]
  rw [hb1', hb2, ← sumRange_sub]
  apply sumRange_congr
  intro j hj1 hj2
  rw [← mul_sub]
  congr 1
  -- Goal: evalD (m - j + 1) (lstarPow (j - 1) v) = sub (evalS (m - j + 1) (lstarPow (j - 1) v)) (evalS (m - j) (lstarPow (j + 1) v))
  obtain ⟨d, hd⟩ : ∃ d, m - j + 1 = d + 2 := ⟨m - j - 1, by omega⟩
  have hd1 : m - j = d + 1 := by omega
  rw [hd, hd1, evalS]
  have hcomp : lstarPow 2 (lstarPow (j - 1) v) = lstarPow (j + 1) v := by
    funext w
    rw [lstarPow_eq_applyL, lstarPow_eq_applyL, lstarPow_eq_applyL, ← applyL_add]
    have h2 : j - 1 + 2 = j + 1 := by omega
    rw [h2]
  rw [hcomp, add_comm, add_sub_cancel_right]

/-- Theorem B: For all `n ≥ 1`, all `Q : Tree1` with `Q.deg ≤ 2 * n - 1`, and all `x : CTree → F`,
`beta n x (eval1 n Q x) = 0`. -/
theorem beta_x_Q (n : Nat) :
    ∀ (m : Nat), m ≤ n → 1 ≤ m → ∀ (Q : Tree1), Q.deg ≤ 2 * m - 1 → ∀ (x : CTree → F),
      beta m x (eval1 m Q x) = zero := by
  induction n with
  | zero =>
    intro m hm h1; omega
  | succ n' ih =>
    intro m hmn hm1 Q hQ x
    by_cases hm_le : m ≤ n'
    · exact ih m hm_le hm1 Q hQ x
    · have hm_eq : m = n' + 1 := by omega
      subst hm_eq
      by_cases hn0 : n' = 0
      · subst hn0
        cases Q with
        | var => exact beta_self 1 x
        | mul l r =>
          have := l.deg_pos; have := r.deg_pos
          simp [Tree1.deg] at hQ; omega
      · have hm2 : 2 ≤ n' + 1 := by omega
        cases Q with
        | var => exact beta_self (n' + 1) x
        | mul A B =>
          -- Helper for the `mul var U` case:
          have h_var_U : ∀ (U : Tree1), U.deg + 1 ≤ 2 * (n' + 1) - 1 →
              beta (n' + 1) x (mulTree (n' + 1) x (eval1 (n' + 1) U x)) = zero := by
            intro U hU
            cases U with
            | var => exact beta_x_xx (n' + 1) hm2 x
            | mul U1 U2 =>
              have hUdeg : 2 ≤ (Tree1.mul U1 U2).deg := by
                have := U1.deg_pos; have := U2.deg_pos; simp [Tree1.deg]; omega
              have hv0 : eval1 (n' + 1) (Tree1.mul U1 U2) x leaf = zero :=
                eval1_ge2_leaf (n' + 1) (Tree1.mul U1 U2) hUdeg x
              rw [master_identity (n' + 1) hm2 x _ hv0]
              have hsub1 : n' + 1 - 1 = n' := by omega
              rw [hsub1]
              suffices h0 : beta n' x (lstar (eval1 (n' + 1) (Tree1.mul U1 U2) x)) = zero by
                rw [h0, mul_zero]
              cases hcomb : (Tree1.mul U1 U2).isComb
              · -- U is non-comb
                obtain ⟨s, W1, W2, hw1, hw2, hdegW, heqW⟩ := noncomb_decomp (n' + 1) (Tree1.mul U1 U2) hcomb x
                rw [heqW]
                cases s with
                | zero =>
                  have h0 : lstar (eval1 (n' + 1) (Tree1.prependVar 0 (Tree1.mul W1 W2)) x) = fun _ => zero := by
                    funext w; exact lstar_eval1_heavy (n' + 1) W1 W2 hw1 hw2 x w
                  rw [h0, beta_zero_right]
                | succ s' =>
                  have hcongr : beta n' x (lstar (eval1 (n' + 1) (Tree1.prependVar (s' + 1) (Tree1.mul W1 W2)) x)) =
                      beta n' x (fun w => mul (x leaf) (eval1 n' (Tree1.prependVar s' (Tree1.mul W1 W2)) x w)) := by
                    apply beta_congr_right
                    intro w hw
                    have hl := lstarPow_prependVar (n' + 1) 1 (s' + 1) W1 W2 hw1 hw2 x w (by omega)
                    have h1le : 1 ≤ s' + 1 := by omega
                    simp only [h1le, ite_true, lstarPow_one, fpow, mul_one] at hl
                    have hsub : s' + 1 - 1 = s' := by omega
                    rw [hl, hsub]
                    congr 1
                    exact eval1_same_upto (n' + 1) n' (Tree1.prependVar s' (Tree1.mul W1 W2)) x w (by omega) hw
                  rw [hcongr, beta_smul_right]
                  have hdeg' : (Tree1.prependVar s' (Tree1.mul W1 W2)).deg ≤ 2 * n' - 1 := by
                    rw [Tree1.deg_prependVar]; simp [Tree1.deg]; omega
                  rw [ih n' (Nat.le_refl n') (by omega) _ hdeg' x, mul_zero]
              · -- U is comb
                rw [eval1_comb_eq (n' + 1) (Tree1.mul U1 U2) hcomb x]
                by_cases hU2 : (Tree1.mul U1 U2).deg = 2
                · rw [hU2]
                  have hcongr : beta n' x (lstar (eval1 (n' + 1) (Tree1.comb 2) x)) =
                      beta n' x (fun w => mul (natCast 2) (mul (x leaf) (x w))) := by
                    apply beta_congr_right
                    intro w hw
                    have hl := lstarPow_comb (n' + 1) 1 2 (by omega) x w (by omega)
                    have hnot : ¬ (1 + 1 < 2) := by omega
                    simp only [hnot, ite_false, lstarPow_one] at hl
                    have h1 : 2 - 1 = 1 := rfl
                    have h0 : 1 - 1 = 0 := rfl
                    rw [hl, h1, h0, fpow, fpow, mul_one, lstarPow]
                  rw [hcongr, beta_smul_right, beta_smul_right, beta_self, mul_zero, mul_zero]
                · have hU3 : 3 ≤ (Tree1.mul U1 U2).deg := by omega
                  have hcongr : beta n' x (lstar (eval1 (n' + 1) (Tree1.comb (Tree1.mul U1 U2).deg) x)) =
                      beta n' x (fun w => mul (x leaf) (eval1 n' (Tree1.comb ((Tree1.mul U1 U2).deg - 1)) x w)) := by
                    apply beta_congr_right
                    intro w hw
                    have hl := lstarPow_comb (n' + 1) 1 (Tree1.mul U1 U2).deg (by omega) x w (by omega)
                    have hlt : 1 + 1 < (Tree1.mul U1 U2).deg := by omega
                    simp only [hlt, ite_true, lstarPow_one, fpow, mul_one] at hl
                    rw [hl]
                    congr 1
                    exact eval1_same_upto (n' + 1) n' (Tree1.comb ((Tree1.mul U1 U2).deg - 1)) x w (by omega) hw
                  rw [hcongr, beta_smul_right]
                  have hdeg' : (Tree1.comb ((Tree1.mul U1 U2).deg - 1)).deg ≤ 2 * n' - 1 := by
                    rw [Tree1.deg_comb _ (by omega)]; omega
                  rw [ih n' (Nat.le_refl n') (by omega) _ hdeg' x, mul_zero]
          cases A with
          | var =>
            simp only [eval1]
            exact h_var_U B (by simp [Tree1.deg] at hQ; omega)
          | mul A1 A2 =>
            cases B with
            | var =>
              simp only [eval1]
              rw [mulTree_comm]
              exact h_var_U (Tree1.mul A1 A2) (by simp [Tree1.deg] at hQ ⊢; omega)
            | mul B1 B2 =>
              -- Both A = mul A1 A2 and B = mul B1 B2 have deg ≥ 2!
              have hAdeg : 2 ≤ (Tree1.mul A1 A2).deg := by
                have := A1.deg_pos; have := A2.deg_pos; simp [Tree1.deg]; omega
              have hBdeg : 2 ≤ (Tree1.mul B1 B2).deg := by
                have := B1.deg_pos; have := B2.deg_pos; simp [Tree1.deg]; omega
              have hQnc : (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)).isComb = false := rfl
              -- Step 1: beta (n'+1) x (eval1 (n'+1) Q x) = x leaf * evalD (n'+1) (eval1 (n'+1) Q x)
              have hbeta_eq : beta (n' + 1) x (eval1 (n' + 1) (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)) x) =
                  mul (x leaf) (evalD (n' + 1) (eval1 (n' + 1) (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)) x)) := by
                unfold beta
                rw [sumRange_succ_left (by omega : 1 < n' + 1 + 1)]
                have htail0 : sumRange 2 (n' + 1 + 1) (fun k =>
                    sub (mul (x (P k)) (evalS (n' + 1 - k + 1) (lstarPow (k - 1) (eval1 (n' + 1) (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)) x))))
                        (mul (eval1 (n' + 1) (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)) x (P k)) (evalS (n' + 1 - k + 1) (lstarPow (k - 1) x)))) = zero := by
                  apply sumRange_zero_fun
                  intro k hk1 hk2
                  rw [eval1_noncomb_P (n' + 1) _ hQnc k (by omega) x, zero_mul, sub_zero]
                  have hl0 : lstarPow (k - 1) (eval1 (n' + 1) (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)) x) = fun _ => zero := by
                    funext w
                    obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
                    rw [hj, lstarPow_succ_eq]
                    exact lstar_eval1_heavy (n' + 1) (Tree1.mul A1 A2) (Tree1.mul B1 B2) hAdeg hBdeg x (applyL j w)
                  rw [hl0, evalS_zero, mul_zero]
                rw [htail0, add_zero]
                rw [eval1_noncomb_P (n' + 1) _ hQnc 1 (by omega) x, zero_mul, sub_zero]
                have h1 : n' + 1 - 1 + 1 = n' + 1 := by omega
                have h0 : 1 - 1 = 0 := rfl
                rw [h1, h0, lstarPow]
                have hP1 : P 1 = leaf := rfl
                rw [hP1]
                congr 1
                obtain ⟨d, hd⟩ : ∃ d, n' + 1 = d + 2 := ⟨n' - 1, by omega⟩
                rw [hd, evalS]
                have hl2 : lstarPow 2 (eval1 (n' + 1) (Tree1.mul (Tree1.mul A1 A2) (Tree1.mul B1 B2)) x) = fun _ => zero := by
                  funext w
                  rw [lstarPow_succ_eq]
                  exact lstar_eval1_heavy (n' + 1) (Tree1.mul A1 A2) (Tree1.mul B1 B2) hAdeg hBdeg x (applyL 1 w)
                rw [hd] at hl2
                rw [hl2, evalS_zero, zero_add]
              rw [hbeta_eq]
              suffices hD0 : evalD (n' + 1) (mulTree (n' + 1) (eval1 (n' + 1) (Tree1.mul A1 A2) x) (eval1 (n' + 1) (Tree1.mul B1 B2) x)) = zero by
                change mul (x leaf) (evalD (n' + 1) (mulTree (n' + 1) (eval1 (n' + 1) (Tree1.mul A1 A2) x) (eval1 (n' + 1) (Tree1.mul B1 B2) x))) = zero
                rw [hD0, mul_zero]
              -- Helper for one comb, one non-comb:
              have h_comb_noncomb : ∀ (C D : Tree1), 2 ≤ C.deg → C.isComb = true → D.isComb = false →
                  C.deg + D.deg ≤ 2 * (n' + 1) - 1 →
                  evalD (n' + 1) (mulTree (n' + 1) (eval1 (n' + 1) C x) (eval1 (n' + 1) D x)) = zero := by
                intro C D hCdeg hCc hDnc hCD
                rw [eval1_comb_eq (n' + 1) C hCc x]
                rw [evalD_mulTree (n' + 1) (n' + 1) hm2 (Nat.le_refl _) _ _]
                rw [eval1_noncomb_P (n' + 1) D hDnc (n' + 1) (by omega) x, mul_zero, mul_zero, neg_zero]
                have hsum_eq : sumRange 2 (n' + 1) (fun k =>
                    add (mul (eval1 (n' + 1) (Tree1.comb C.deg) x (P k)) (evalD (n' + 1 - k + 1) (lstarPow (k - 2) (eval1 (n' + 1) D x))))
                        (mul (eval1 (n' + 1) D x (P k)) (evalD (n' + 1 - k + 1) (lstarPow (k - 2) (eval1 (n' + 1) (Tree1.comb C.deg) x))))) =
                    sumRange 2 (n' + 1) (fun k =>
                      mul (eval1 (n' + 1) (Tree1.comb C.deg) x (P k)) (evalD (n' + 1 - k + 1) (lstarPow (k - 2) (eval1 (n' + 1) D x)))) := by
                  apply sumRange_congr
                  intro k hk1 hk2
                  rw [eval1_noncomb_P (n' + 1) D hDnc k (by omega) x, zero_mul, add_zero]
                rw [hsum_eq]
                suffices hS0 : sumRange 2 (n' + 1) (fun k =>
                    mul (eval1 (n' + 1) (Tree1.comb C.deg) x (P k)) (evalD (n' + 1 - k + 1) (lstarPow (k - 2) (eval1 (n' + 1) D x)))) = zero by
                  rw [hS0, sub_zero]
                by_cases hCa : n' + 1 ≤ C.deg
                · apply sumRange_zero_fun
                  intro k hk1 hk2
                  rw [eval1_comb_P (n' + 1) C.deg k hCdeg (by omega) x]
                  have hnot : ¬ (C.deg ≤ k ∧ k ≤ 2 * (n' + 1)) := by omega
                  simp only [hnot, ite_false, zero_mul]
                · have hCa_lt : C.deg < n' + 1 := by omega
                  rw [sumRange_split hCdeg (by omega : C.deg ≤ n' + 1)]
                  rw [sumRange_zero_fun 2 C.deg (fun k hk1 hk2 => by
                    rw [eval1_comb_P (n' + 1) C.deg k hCdeg (by omega) x]
                    have hnot : ¬ (C.deg ≤ k ∧ k ≤ 2 * (n' + 1)) := by omega
                    simp only [hnot, ite_false, zero_mul])]
                  rw [zero_add]
                  obtain ⟨s, W1, W2, hw1, hw2, hdegW, heqW⟩ := noncomb_decomp (n' + 1) D hDnc x
                  rw [heqW]
                  by_cases hs : s < C.deg - 2
                  · apply sumRange_zero_fun
                    intro k hk1 hk2
                    have hd0 : evalD (n' + 1 - k + 1) (lstarPow (k - 2) (eval1 (n' + 1) (Tree1.prependVar s (Tree1.mul W1 W2)) x)) = zero := by
                      rw [← evalD_zero (n' + 1 - k + 1)]
                      apply evalD_congr
                      intro w hw
                      rw [lstarPow_prependVar (n' + 1) (k - 2) s W1 W2 hw1 hw2 x w (by omega)]
                      have hnot : ¬ (k - 2 ≤ s) := by omega
                      simp only [hnot, ite_false]
                    rw [hd0, mul_zero]
                  · have hs_ge : C.deg - 2 ≤ s := by omega
                    -- Shift k = j + (C.deg - 1) for 1 ≤ j < m where m = n' + 1 - C.deg + 1
                    have h1' : 1 + (C.deg - 1) = C.deg := by omega
                    have h2' : (n' + 1 - C.deg + 1) + (C.deg - 1) = n' + 1 := by omega
                    have hsh := sumRange_shift 1 (n' + 1 - C.deg + 1) (C.deg - 1) (fun k =>
                        mul (eval1 (n' + 1) (Tree1.comb C.deg) x (P k))
                            (evalD (n' + 1 - k + 1) (lstarPow (k - 2) (eval1 (n' + 1) (Tree1.prependVar s (Tree1.mul W1 W2)) x))))
                    rw [h1', h2'] at hsh
                    rw [hsh]
                    have hVnc : (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)).isComb = false :=
                      Tree1.isComb_prependVar _ _ (eval1_heavy_isComb W1 W2 hw1 hw2)
                    have hfact : sumRange 1 (n' + 1 - C.deg + 1) (fun j =>
                        mul (eval1 (n' + 1) (Tree1.comb C.deg) x (P (j + (C.deg - 1))))
                            (evalD (n' + 1 - (j + (C.deg - 1)) + 1)
                              (lstarPow (j + (C.deg - 1) - 2) (eval1 (n' + 1) (Tree1.prependVar s (Tree1.mul W1 W2)) x)))) =
                        mul (mul (natCast 2) (fpow (x leaf) (2 * C.deg - 3)))
                            (sumRange 1 (n' + 1 - C.deg + 1) (fun j =>
                              mul (x (P j))
                                  (evalD (n' + 1 - C.deg + 1 - j + 1)
                                    (lstarPow (j - 1) (eval1 (n' + 1 - C.deg + 1) (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)) x))))) := by
                      rw [← sumRange_mul_left]
                      apply sumRange_congr
                      intro j hj1 hj2
                      rw [eval1_comb_P (n' + 1) C.deg (j + (C.deg - 1)) hCdeg (by omega) x]
                      have hc : C.deg ≤ j + (C.deg - 1) ∧ j + (C.deg - 1) ≤ 2 * (n' + 1) := ⟨by omega, by omega⟩
                      simp only [hc, and_self, ite_true]
                      have hja : j + (C.deg - 1) - C.deg + 1 = j := by omega
                      have hnj : n' + 1 - (j + (C.deg - 1)) + 1 = n' + 1 - C.deg + 1 - j + 1 := by omega
                      rw [hja, hnj]
                      have hd_eq : evalD (n' + 1 - C.deg + 1 - j + 1)
                          (lstarPow (j + (C.deg - 1) - 2) (eval1 (n' + 1) (Tree1.prependVar s (Tree1.mul W1 W2)) x)) =
                          mul (fpow (x leaf) (C.deg - 2))
                              (evalD (n' + 1 - C.deg + 1 - j + 1)
                                (lstarPow (j - 1) (eval1 (n' + 1 - C.deg + 1) (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)) x))) := by
                        rw [← evalD_smul]
                        apply evalD_congr
                        intro w hw
                        rw [lstarPow_prependVar (n' + 1) (j + (C.deg - 1) - 2) s W1 W2 hw1 hw2 x w (by omega)]
                        rw [lstarPow_prependVar (n' + 1 - C.deg + 1) (j - 1) (s - (C.deg - 2)) W1 W2 hw1 hw2 x w (by omega)]
                        by_cases hle : j - 1 ≤ s - (C.deg - 2)
                        · have hle2 : j + (C.deg - 1) - 2 ≤ s := by omega
                          simp only [hle, hle2, ite_true]
                          have hsub : s - (j + (C.deg - 1) - 2) = s - (C.deg - 2) - (j - 1) := by omega
                          have hp : fpow (x leaf) (j + (C.deg - 1) - 2) =
                              mul (fpow (x leaf) (C.deg - 2)) (fpow (x leaf) (j - 1)) := by
                            rw [← fpow_add]; congr 1; omega
                          rw [hsub, hp, mul_assoc]
                          congr 2
                          exact eval1_same_upto (n' + 1) (n' + 1 - C.deg + 1) _ x w (by omega) (by omega)
                        · have hle2 : ¬ (j + (C.deg - 1) - 2 ≤ s) := by omega
                          simp only [hle, hle2, ite_false, mul_zero]
                      rw [hd_eq]
                      have hp : mul (fpow (x leaf) (C.deg - 1)) (fpow (x leaf) (C.deg - 2)) =
                          fpow (x leaf) (2 * C.deg - 3) := by
                        rw [← fpow_add]; congr 1; omega
                      rw [← hp]
                      have hre : ∀ (c2 f1 f2 xj d : F),
                          mul (mul c2 (mul f1 xj)) (mul f2 d) = mul (mul c2 (mul f1 f2)) (mul xj d) := by
                        intro c2 f1 f2 xj d
                        rw [mul_assoc c2 (mul f1 xj), mul_assoc f1 xj, ← mul_assoc xj f2,
                            mul_comm xj f2, mul_assoc f2 xj, ← mul_assoc f1 f2, ← mul_assoc c2 (mul f1 f2)]
                      exact hre (natCast 2) (fpow (x leaf) (C.deg - 1)) (fpow (x leaf) (C.deg - 2)) (x (P j)) _
                    rw [hfact]
                    rw [sum_x_evalD_eq_beta_diff (n' + 1 - C.deg + 1) (by omega) x _
                        (fun k hk => eval1_noncomb_P _ _ hVnc k hk x)]
                    have hVdeg : (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)).deg ≤
                        2 * (n' + 1 - C.deg + 1) - 1 := by
                      rw [Tree1.deg_prependVar]; simp [Tree1.deg]; omega
                    have hb1_0 : beta (n' + 1 - C.deg + 1) x
                        (eval1 (n' + 1 - C.deg + 1) (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)) x) = zero :=
                      ih (n' + 1 - C.deg + 1) (by omega) (by omega) _ hVdeg x
                    have hb2_0 : beta (n' + 1 - C.deg + 1 - 1) x
                        (lstarPow 2 (eval1 (n' + 1 - C.deg + 1) (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)) x)) = zero := by
                      by_cases hs2 : 2 ≤ s - (C.deg - 2)
                      · have hcongr : beta (n' + 1 - C.deg + 1 - 1) x
                            (lstarPow 2 (eval1 (n' + 1 - C.deg + 1) (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)) x)) =
                            beta (n' + 1 - C.deg + 1 - 1) x
                              (fun w => mul (fpow (x leaf) 2)
                                (eval1 (n' + 1 - C.deg + 1 - 1) (Tree1.prependVar (s - (C.deg - 2) - 2) (Tree1.mul W1 W2)) x w)) := by
                          apply beta_congr_right
                          intro w hw
                          rw [lstarPow_prependVar (n' + 1 - C.deg + 1) 2 (s - (C.deg - 2)) W1 W2 hw1 hw2 x w (by omega)]
                          simp only [hs2, ite_true]
                          congr 1
                          exact eval1_same_upto (n' + 1 - C.deg + 1) (n' + 1 - C.deg + 1 - 1) _ x w (by omega) hw
                        rw [hcongr, beta_smul_right]
                        have hV2deg : (Tree1.prependVar (s - (C.deg - 2) - 2) (Tree1.mul W1 W2)).deg ≤
                            2 * (n' + 1 - C.deg + 1 - 1) - 1 := by
                          rw [Tree1.deg_prependVar]; simp [Tree1.deg]; omega
                        rw [ih (n' + 1 - C.deg + 1 - 1) (by omega) (by omega) _ hV2deg x, mul_zero]
                      · have hcongr : beta (n' + 1 - C.deg + 1 - 1) x
                            (lstarPow 2 (eval1 (n' + 1 - C.deg + 1) (Tree1.prependVar (s - (C.deg - 2)) (Tree1.mul W1 W2)) x)) =
                            beta (n' + 1 - C.deg + 1 - 1) x (fun _ => zero) := by
                          apply beta_congr_right
                          intro w hw
                          rw [lstarPow_prependVar (n' + 1 - C.deg + 1) 2 (s - (C.deg - 2)) W1 W2 hw1 hw2 x w (by omega)]
                          simp only [hs2, ite_false]
                        rw [hcongr, beta_zero_right]
                    rw [hb1_0, hb2_0, sub_zero, mul_zero]
              -- Now dispatch the 4 combinations of (A.isComb, B.isComb):
              cases hAc : (Tree1.mul A1 A2).isComb
              · cases hBc : (Tree1.mul B1 B2).isComb
                · -- Both non-comb
                  rw [evalD_mulTree (n' + 1) (n' + 1) hm2 (Nat.le_refl _) _ _]
                  rw [eval1_noncomb_P (n' + 1) _ hAc (n' + 1) (by omega) x, zero_mul, mul_zero, neg_zero]
                  rw [sumRange_zero_fun 2 (n' + 1) (fun k hk1 hk2 => by
                    rw [eval1_noncomb_P (n' + 1) _ hAc k (by omega) x,
                        eval1_noncomb_P (n' + 1) _ hBc k (by omega) x, zero_mul, zero_mul, add_zero])]
                  rw [sub_zero]
                · -- A non-comb, B comb
                  rw [mulTree_comm]
                  exact h_comb_noncomb (Tree1.mul B1 B2) (Tree1.mul A1 A2) hBdeg hBc hAc
                    (by simp [Tree1.deg] at hQ ⊢; omega)
              · cases hBc : (Tree1.mul B1 B2).isComb
                · -- A comb, B non-comb
                  exact h_comb_noncomb (Tree1.mul A1 A2) (Tree1.mul B1 B2) hAdeg hAc hBc
                    (by simp [Tree1.deg] at hQ ⊢; omega)
                · -- Both comb! Theorem A!
                  rw [eval1_comb_eq (n' + 1) (Tree1.mul A1 A2) hAc x,
                      eval1_comb_eq (n' + 1) (Tree1.mul B1 B2) hBc x]
                  exact evalD_comb_comb (n' + 1) (Tree1.mul A1 A2).deg (Tree1.mul B1 B2).deg
                    hm2 hAdeg hBdeg (by simp [Tree1.deg] at hQ ⊢; omega) x

/-- Theorem C: For all `n ≥ 1` and all `T1, T2 : Tree1` with `T1.deg + T2.deg ≤ 2 * n`,
`beta n (eval1 n T1 x) (eval1 n T2 x) = 0`. -/
theorem beta_P_Q (n : Nat) (hn : 1 ≤ n) (T1 T2 : Tree1) (hdeg : T1.deg + T2.deg ≤ 2 * n)
    (x : CTree → F) :
    beta n (eval1 n T1 x) (eval1 n T2 x) = zero := by
  -- Helper when T1 is comb:
  have h_comb_any : ∀ (C D : Tree1), C.isComb = true → C.deg + D.deg ≤ 2 * n →
      beta n (eval1 n C x) (eval1 n D x) = zero := by
    intro C D hCc hCD
    by_cases hC1 : C.deg = 1
    · have hCv : C = Tree1.var := by
        cases C with
        | var => rfl
        | mul l r => have := l.deg_pos; have := r.deg_pos; simp [Tree1.deg] at hC1; omega
      subst hCv
      exact beta_x_Q n n (Nat.le_refl n) hn D (by simp [Tree1.deg] at hCD; omega) x
    · have hC2 : 2 ≤ C.deg := by have := C.deg_pos; omega
      rw [eval1_comb_eq n C hCc x]
      cases hDc : D.isComb
      · -- D is non-comb
        unfold beta
        have hsum_eq : sumRange 1 (n + 1) (fun k =>
            sub (mul (eval1 n (Tree1.comb C.deg) x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n D x))))
                (mul (eval1 n D x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.comb C.deg) x))))) =
            sumRange 1 (n + 1) (fun k =>
              mul (eval1 n (Tree1.comb C.deg) x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n D x)))) := by
          apply sumRange_congr
          intro k hk1 hk2
          rw [eval1_noncomb_P n D hDc k hk1 x, zero_mul, sub_zero]
        rw [hsum_eq]
        by_cases hCn : n < C.deg
        · apply sumRange_zero_fun
          intro k hk1 hk2
          rw [eval1_comb_P n C.deg k hC2 hk1 x]
          have hnot : ¬ (C.deg ≤ k ∧ k ≤ 2 * n) := by omega
          simp only [hnot, ite_false, zero_mul]
        · have hCn_le : C.deg ≤ n := by omega
          rw [sumRange_split (by omega : 1 ≤ C.deg) (by omega : C.deg ≤ n + 1)]
          rw [sumRange_zero_fun 1 C.deg (fun k hk1 hk2 => by
            rw [eval1_comb_P n C.deg k hC2 hk1 x]
            have hnot : ¬ (C.deg ≤ k ∧ k ≤ 2 * n) := by omega
            simp only [hnot, ite_false, zero_mul])]
          rw [zero_add]
          obtain ⟨s, W1, W2, hw1, hw2, hdegW, heqW⟩ := noncomb_decomp n D hDc x
          rw [heqW]
          by_cases hs : s < C.deg - 1
          · apply sumRange_zero_fun
            intro k hk1 hk2
            have hs0 : evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.prependVar s (Tree1.mul W1 W2)) x)) = zero := by
              rw [← evalS_zero (n - k + 1)]
              apply evalS_congr
              intro w hw
              rw [lstarPow_prependVar n (k - 1) s W1 W2 hw1 hw2 x w (by omega)]
              have hnot : ¬ (k - 1 ≤ s) := by omega
              simp only [hnot, ite_false]
            rw [hs0, mul_zero]
          · have hs_ge : C.deg - 1 ≤ s := by omega
            have h1' : 1 + (C.deg - 1) = C.deg := by omega
            have h2' : (n - C.deg + 1 + 1) + (C.deg - 1) = n + 1 := by omega
            have hsh := sumRange_shift 1 (n - C.deg + 1 + 1) (C.deg - 1) (fun k =>
                mul (eval1 n (Tree1.comb C.deg) x (P k))
                    (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.prependVar s (Tree1.mul W1 W2)) x))))
            rw [h1', h2'] at hsh
            rw [hsh]
            have hVnc : (Tree1.prependVar (s - (C.deg - 1)) (Tree1.mul W1 W2)).isComb = false :=
              Tree1.isComb_prependVar _ _ (eval1_heavy_isComb W1 W2 hw1 hw2)
            have hfact : sumRange 1 (n - C.deg + 1 + 1) (fun j =>
                mul (eval1 n (Tree1.comb C.deg) x (P (j + (C.deg - 1))))
                    (evalS (n - (j + (C.deg - 1)) + 1)
                      (lstarPow (j + (C.deg - 1) - 1) (eval1 n (Tree1.prependVar s (Tree1.mul W1 W2)) x)))) =
                mul (mul (natCast 2) (fpow (x leaf) (2 * C.deg - 2)))
                    (beta (n - C.deg + 1) x (eval1 (n - C.deg + 1) (Tree1.prependVar (s - (C.deg - 1)) (Tree1.mul W1 W2)) x)) := by
              unfold beta
              rw [← sumRange_mul_left]
              apply sumRange_congr
              intro j hj1 hj2
              rw [eval1_noncomb_P _ _ hVnc j hj1 x, zero_mul, sub_zero]
              rw [eval1_comb_P n C.deg (j + (C.deg - 1)) hC2 (by omega) x]
              have hc : C.deg ≤ j + (C.deg - 1) ∧ j + (C.deg - 1) ≤ 2 * n := ⟨by omega, by omega⟩
              simp only [hc, and_self, ite_true]
              have hja : j + (C.deg - 1) - C.deg + 1 = j := by omega
              have hnj : n - (j + (C.deg - 1)) + 1 = n - C.deg + 1 - j + 1 := by omega
              rw [hja, hnj]
              have hs_eq : evalS (n - C.deg + 1 - j + 1)
                  (lstarPow (j + (C.deg - 1) - 1) (eval1 n (Tree1.prependVar s (Tree1.mul W1 W2)) x)) =
                  mul (fpow (x leaf) (C.deg - 1))
                      (evalS (n - C.deg + 1 - j + 1)
                        (lstarPow (j - 1) (eval1 (n - C.deg + 1) (Tree1.prependVar (s - (C.deg - 1)) (Tree1.mul W1 W2)) x))) := by
                rw [← evalS_smul]
                apply evalS_congr
                intro w hw
                rw [lstarPow_prependVar n (j + (C.deg - 1) - 1) s W1 W2 hw1 hw2 x w (by omega)]
                rw [lstarPow_prependVar (n - C.deg + 1) (j - 1) (s - (C.deg - 1)) W1 W2 hw1 hw2 x w (by omega)]
                by_cases hle : j - 1 ≤ s - (C.deg - 1)
                · have hle2 : j + (C.deg - 1) - 1 ≤ s := by omega
                  simp only [hle, hle2, ite_true]
                  have hsub : s - (j + (C.deg - 1) - 1) = s - (C.deg - 1) - (j - 1) := by omega
                  have hp : fpow (x leaf) (j + (C.deg - 1) - 1) =
                      mul (fpow (x leaf) (C.deg - 1)) (fpow (x leaf) (j - 1)) := by
                    rw [← fpow_add]; congr 1; omega
                  rw [hsub, hp, mul_assoc]
                  congr 2
                  exact eval1_same_upto n (n - C.deg + 1) _ x w (by omega) (by omega)
                · have hle2 : ¬ (j + (C.deg - 1) - 1 ≤ s) := by omega
                  simp only [hle, hle2, ite_false, mul_zero]
              rw [hs_eq]
              have hp : mul (fpow (x leaf) (C.deg - 1)) (fpow (x leaf) (C.deg - 1)) =
                  fpow (x leaf) (2 * C.deg - 2) := by
                rw [← fpow_add]; congr 1; omega
              rw [← hp]
              have hre : ∀ (c2 fp xj d : F),
                  mul (mul c2 (mul fp xj)) (mul fp d) = mul (mul c2 (mul fp fp)) (mul xj d) := by
                intro c2 fp xj d
                rw [mul_assoc c2 (mul fp xj), mul_assoc fp xj, ← mul_assoc xj fp,
                    mul_comm xj fp, mul_assoc fp xj, ← mul_assoc fp fp, ← mul_assoc c2 (mul fp fp)]
              exact hre (natCast 2) (fpow (x leaf) (C.deg - 1)) (x (P j)) _
            rw [hfact]
            have hVdeg : (Tree1.prependVar (s - (C.deg - 1)) (Tree1.mul W1 W2)).deg ≤
                2 * (n - C.deg + 1) - 1 := by
              rw [Tree1.deg_prependVar]; simp [Tree1.deg]; omega
            rw [beta_x_Q (n - C.deg + 1) (n - C.deg + 1) (Nat.le_refl _) (by omega) _ hVdeg x, mul_zero]
      · -- Both C and D are comb!
        rw [eval1_comb_eq n D hDc x]
        -- WLOG C.deg ≤ D.deg
        suffices hcomb_le : ∀ (r q : Nat), 2 ≤ r → r ≤ q → r + q ≤ 2 * n →
            beta n (eval1 n (Tree1.comb r) x) (eval1 n (Tree1.comb q) x) = zero by
          by_cases hD1 : D.deg = 1
          · have hDv : Tree1.comb D.deg = Tree1.var := by rw [hD1]; rfl
            rw [hDv, beta_antisymm]
            have h0 := beta_x_Q n n (Nat.le_refl n) hn (Tree1.comb C.deg)
              (by rw [Tree1.deg_comb C.deg (by omega)]; omega) x
            simp only [eval1, h0, neg_zero]
          · have hD2 : 2 ≤ D.deg := by have := D.deg_pos; omega
            by_cases hle : C.deg ≤ D.deg
            · exact hcomb_le C.deg D.deg hC2 hle hCD
            · rw [beta_antisymm, hcomb_le D.deg C.deg hD2 (by omega) (by omega), neg_zero]
        intro r q hr hrq hrqn
        by_cases heq : r = q
        · subst heq; exact beta_self n _
        · have hlt : r < q := by omega
          have hrn : r ≤ n - 1 := by omega
          have hqr2 : 2 ≤ q - r + 1 := by omega
          unfold beta
          rw [sumRange_split (by omega : 1 ≤ r) (by omega : r ≤ n + 1)]
          rw [sumRange_zero_fun 1 r (fun k hk1 hk2 => by
            rw [eval1_comb_P n r k hr hk1 x, eval1_comb_P n q k (by omega) hk1 x]
            have h1 : ¬ (r ≤ k ∧ k ≤ 2 * n) := by omega
            have h2 : ¬ (q ≤ k ∧ k ≤ 2 * n) := by omega
            simp only [h1, h2, ite_false, zero_mul, sub_zero])]
          rw [zero_add]
          have h1' : 1 + (r - 1) = r := by omega
          have h2' : (n - r + 1 + 1) + (r - 1) = n + 1 := by omega
          have hsh := sumRange_shift 1 (n - r + 1 + 1) (r - 1) (fun k =>
              sub (mul (eval1 n (Tree1.comb r) x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.comb q) x))))
                  (mul (eval1 n (Tree1.comb q) x (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.comb r) x)))))
          rw [h1', h2'] at hsh
          rw [hsh]
          have hfact : sumRange 1 (n - r + 1 + 1) (fun j =>
              sub (mul (eval1 n (Tree1.comb r) x (P (j + (r - 1))))
                       (evalS (n - (j + (r - 1)) + 1) (lstarPow (j + (r - 1) - 1) (eval1 n (Tree1.comb q) x))))
                  (mul (eval1 n (Tree1.comb q) x (P (j + (r - 1))))
                       (evalS (n - (j + (r - 1)) + 1) (lstarPow (j + (r - 1) - 1) (eval1 n (Tree1.comb r) x))))) =
              mul (mul (natCast 2) (fpow (x leaf) (2 * r - 2)))
                  (beta (n - r + 1) x (eval1 (n - r + 1) (Tree1.comb (q - r + 1)) x)) := by
            unfold beta
            rw [← sumRange_mul_left]
            apply sumRange_congr
            intro j hj1 hj2
            rw [mul_sub]
            have hnj : n - (j + (r - 1)) + 1 = n - r + 1 - j + 1 := by omega
            rw [hnj]
            have hp : mul (fpow (x leaf) (r - 1)) (fpow (x leaf) (r - 1)) = fpow (x leaf) (2 * r - 2) := by
              rw [← fpow_add]; congr 1; omega
            congr 1
            · -- First term
              rw [eval1_comb_P n r (j + (r - 1)) hr (by omega) x]
              have hc : r ≤ j + (r - 1) ∧ j + (r - 1) ≤ 2 * n := ⟨by omega, by omega⟩
              simp only [hc, and_self, ite_true]
              have hja : j + (r - 1) - r + 1 = j := by omega
              rw [hja]
              have hs_eq : evalS (n - r + 1 - j + 1) (lstarPow (j + (r - 1) - 1) (eval1 n (Tree1.comb q) x)) =
                  mul (fpow (x leaf) (r - 1))
                      (evalS (n - r + 1 - j + 1) (lstarPow (j - 1) (eval1 (n - r + 1) (Tree1.comb (q - r + 1)) x))) := by
                rw [← evalS_smul]
                apply evalS_congr
                intro w hw
                rw [lstarPow_comb n (j + (r - 1) - 1) q (by omega) x w (by omega)]
                rw [lstarPow_comb (n - r + 1) (j - 1) (q - r + 1) hqr2 x w (by omega)]
                by_cases hlt' : j - 1 + 1 < q - r + 1
                · have hlt2 : j + (r - 1) - 1 + 1 < q := by omega
                  simp only [hlt', hlt2, ite_true]
                  have hsub : q - (j + (r - 1) - 1) = q - r + 1 - (j - 1) := by omega
                  have hp' : fpow (x leaf) (j + (r - 1) - 1) =
                      mul (fpow (x leaf) (r - 1)) (fpow (x leaf) (j - 1)) := by
                    rw [← fpow_add]; congr 1; omega
                  rw [hsub, hp', mul_assoc]
                  congr 2
                  exact eval1_same_upto n (n - r + 1) _ x w (by omega) (by omega)
                · have hlt2 : ¬ (j + (r - 1) - 1 + 1 < q) := by omega
                  simp only [hlt', hlt2, ite_false]
                  have hsub : j + (r - 1) - 1 - (q - 1) = j - 1 - (q - r + 1 - 1) := by omega
                  have hp' : fpow (x leaf) (q - 1) =
                      mul (fpow (x leaf) (r - 1)) (fpow (x leaf) (q - r + 1 - 1)) := by
                    rw [← fpow_add]; congr 1; omega
                  rw [hsub, hp', ← mul_assoc (fpow (x leaf) (r - 1)) (natCast 2),
                      mul_comm (fpow (x leaf) (r - 1)) (natCast 2), mul_assoc, mul_assoc]
              rw [hs_eq, ← hp]
              have hre : ∀ (c2 fp xj d : F),
                  mul (mul c2 (mul fp xj)) (mul fp d) = mul (mul c2 (mul fp fp)) (mul xj d) := by
                intro c2 fp xj d
                rw [mul_assoc c2 (mul fp xj), mul_assoc fp xj, ← mul_assoc xj fp,
                    mul_comm xj fp, mul_assoc fp xj, ← mul_assoc fp fp, ← mul_assoc c2 (mul fp fp)]
              exact hre (natCast 2) (fpow (x leaf) (r - 1)) (x (P j)) _
            · -- Second term
              have hq_eq : eval1 n (Tree1.comb q) x (P (j + (r - 1))) =
                  mul (fpow (x leaf) (r - 1)) (eval1 (n - r + 1) (Tree1.comb (q - r + 1)) x (P j)) := by
                rw [eval1_comb_P n q (j + (r - 1)) (by omega) (by omega) x,
                    eval1_comb_P (n - r + 1) (q - r + 1) j hqr2 hj1 x]
                by_cases hqj : q - r + 1 ≤ j
                · have hc1 : q ≤ j + (r - 1) ∧ j + (r - 1) ≤ 2 * n := ⟨by omega, by omega⟩
                  have hc2 : q - r + 1 ≤ j ∧ j ≤ 2 * (n - r + 1) := ⟨hqj, by omega⟩
                  simp only [hc1, hc2, and_self, ite_true]
                  have hidx : j + (r - 1) - q + 1 = j - (q - r + 1) + 1 := by omega
                  have hp' : fpow (x leaf) (q - 1) =
                      mul (fpow (x leaf) (r - 1)) (fpow (x leaf) (q - r + 1 - 1)) := by
                    rw [← fpow_add]; congr 1; omega
                  rw [hidx, hp', ← mul_assoc (fpow (x leaf) (r - 1)) (natCast 2),
                      mul_comm (fpow (x leaf) (r - 1)) (natCast 2), mul_assoc, mul_assoc]
                · have hc1 : ¬ (q ≤ j + (r - 1) ∧ j + (r - 1) ≤ 2 * n) := by omega
                  have hc2 : ¬ (q - r + 1 ≤ j ∧ j ≤ 2 * (n - r + 1)) := by omega
                  simp only [hc1, hc2, ite_false, mul_zero]
              have hs_eq : evalS (n - r + 1 - j + 1) (lstarPow (j + (r - 1) - 1) (eval1 n (Tree1.comb r) x)) =
                  mul (natCast 2) (mul (fpow (x leaf) (r - 1)) (evalS (n - r + 1 - j + 1) (lstarPow (j - 1) x))) := by
                rw [← evalS_smul, ← evalS_smul]
                apply evalS_congr
                intro w hw
                rw [lstarPow_comb n (j + (r - 1) - 1) r hr x w (by omega)]
                have hnot : ¬ (j + (r - 1) - 1 + 1 < r) := by omega
                simp only [hnot, ite_false]
                have hsub : j + (r - 1) - 1 - (r - 1) = j - 1 := by omega
                rw [hsub]
              rw [hq_eq, hs_eq, ← hp]
              have hre : ∀ (c2 fp cj d : F),
                  mul (mul fp cj) (mul c2 (mul fp d)) = mul (mul c2 (mul fp fp)) (mul cj d) := by
                intro c2 fp cj d
                rw [← mul_assoc (mul fp cj) c2, mul_comm (mul fp cj) c2, mul_assoc c2 (mul fp cj),
                    mul_assoc fp cj, ← mul_assoc cj fp, mul_comm cj fp, mul_assoc fp cj,
                    ← mul_assoc fp fp, ← mul_assoc c2 (mul fp fp)]
              exact hre (natCast 2) (fpow (x leaf) (r - 1)) (eval1 (n - r + 1) (Tree1.comb (q - r + 1)) x (P j)) _
          rw [hfact]
          have hdeg' : (Tree1.comb (q - r + 1)).deg ≤ 2 * (n - r + 1) - 1 := by
            rw [Tree1.deg_comb _ (by omega)]; omega
          rw [beta_x_Q (n - r + 1) (n - r + 1) (Nat.le_refl _) (by omega) _ hdeg' x, mul_zero]
  cases h1 : T1.isComb
  · cases h2 : T2.isComb
    · unfold beta
      apply sumRange_zero_fun
      intro k hk1 hk2
      rw [eval1_noncomb_P n T1 h1 k hk1 x, eval1_noncomb_P n T2 h2 k hk1 x,
          zero_mul, zero_mul, sub_zero]
    · rw [beta_antisymm, h_comb_any T2 T1 h2 (by omega), neg_zero]
  · exact h_comb_any T1 T2 h1 hdeg

/-- Every pair of single-variable power trees of total degree `≤ 2 * n` commutes in `An F n`. -/
theorem An_power_comm_upto (n : Nat) (hn : 1 ≤ n) (T1 T2 : Tree1)
    (hdeg : T1.deg + T2.deg ≤ 2 * n) (a : (An F n).Carrier) :
    (An F n).mul (Tree1.evalAlg (An F n) T1 a) (Tree1.evalAlg (An F n) T2 a) =
    (An F n).mul (Tree1.evalAlg (An F n) T2 a) (Tree1.evalAlg (An F n) T1 a) := by
  change (mulTree n (Tree1.evalAlg (An F n) T1 a).1 (Tree1.evalAlg (An F n) T2 a).1,
          beta n (Tree1.evalAlg (An F n) T1 a).1 (Tree1.evalAlg (An F n) T2 a).1) =
         (mulTree n (Tree1.evalAlg (An F n) T2 a).1 (Tree1.evalAlg (An F n) T1 a).1,
          beta n (Tree1.evalAlg (An F n) T2 a).1 (Tree1.evalAlg (An F n) T1 a).1)
  rw [evalAlg_An_fst, evalAlg_An_fst]
  have h1 : mulTree n (eval1 n T1 a.1) (eval1 n T2 a.1) =
            mulTree n (eval1 n T2 a.1) (eval1 n T1 a.1) := mulTree_comm n _ _
  have h2 : beta n (eval1 n T1 a.1) (eval1 n T2 a.1) = zero := beta_P_Q n hn T1 T2 hdeg a.1
  have h3 : beta n (eval1 n T2 a.1) (eval1 n T1 a.1) = zero :=
    beta_P_Q n hn T2 T1 (by omega) a.1
  rw [h1, h2, h3]

/-- Theorem D: For every `n ≥ 2`, `An F n` is NOT power-commutative:
specifically, `comb n` and `comb (n + 1)` fail to commute on the generator `e1`. -/
theorem An_not_power_comm (n : Nat) (hn : 2 ≤ n) :
    ∃ (a : (An F n).Carrier),
      (An F n).mul (Tree1.evalAlg (An F n) (Tree1.comb n) a)
                   (Tree1.evalAlg (An F n) (Tree1.comb (n + 1)) a) ≠
      (An F n).mul (Tree1.evalAlg (An F n) (Tree1.comb (n + 1)) a)
                   (Tree1.evalAlg (An F n) (Tree1.comb n) a) := by
  let e1 : (An F n).Carrier := (fun t => if t = leaf then one else zero, zero)
  refine ⟨e1, ?_⟩
  intro heq
  have hsnd : beta n (Tree1.evalAlg (An F n) (Tree1.comb n) e1).1
                     (Tree1.evalAlg (An F n) (Tree1.comb (n + 1)) e1).1 =
              beta n (Tree1.evalAlg (An F n) (Tree1.comb (n + 1)) e1).1
                     (Tree1.evalAlg (An F n) (Tree1.comb n) e1).1 :=
    congrArg Prod.snd heq
  rw [evalAlg_An_fst, evalAlg_An_fst] at hsnd
  have hfpow1 : ∀ k : Nat, fpow (e1.1 leaf) k = one := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
      simp only [fpow, ih, mul_one]
      show (if leaf = leaf then (one : F) else zero) = one
      simp
  have hbeta_val : beta n (eval1 n (Tree1.comb n) e1.1) (eval1 n (Tree1.comb (n + 1)) e1.1) =
      natCast 4 := by
    unfold beta
    rw [sumRange_succ_right (by omega : 1 ≤ n)]
    have hrest : sumRange 1 n (fun k =>
        sub (mul (eval1 n (Tree1.comb n) e1.1 (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.comb (n + 1)) e1.1))))
            (mul (eval1 n (Tree1.comb (n + 1)) e1.1 (P k)) (evalS (n - k + 1) (lstarPow (k - 1) (eval1 n (Tree1.comb n) e1.1))))) = zero := by
      apply sumRange_zero_fun
      intro k hk1 hk2
      rw [eval1_comb_P n n k hn hk1 e1.1, eval1_comb_P n (n + 1) k (by omega) hk1 e1.1]
      have h1 : ¬ (n ≤ k ∧ k ≤ 2 * n) := by omega
      have h2 : ¬ (n + 1 ≤ k ∧ k ≤ 2 * n) := by omega
      simp only [h1, h2, ite_false, zero_mul, sub_zero]
    rw [hrest, zero_add]
    rw [eval1_comb_P n (n + 1) n (by omega) (by omega) e1.1]
    have h2 : ¬ (n + 1 ≤ n ∧ n ≤ 2 * n) := by omega
    simp only [h2, ite_false, zero_mul, sub_zero]
    rw [eval1_comb_P n n n hn (by omega) e1.1]
    have h1 : n ≤ n ∧ n ≤ 2 * n := ⟨Nat.le_refl n, by omega⟩
    simp only [h1, and_self, ite_true]
    have hnn1 : n - n + 1 = 1 := by omega
    rw [hnn1, hfpow1]
    have he1_leaf : e1.1 (P 1) = one := by
      show (if leaf = leaf then (one : F) else zero) = one; simp
    rw [he1_leaf, mul_one, mul_one]
    rw [evalS, evalD_one_eq, lstarPow_P 2 (n - 1) _ (by omega)]
    have h2n : 2 + (n - 1) = n + 1 := by omega
    rw [h2n, eval1_comb_P n (n + 1) (n + 1) (by omega) (by omega) e1.1]
    have h3 : n + 1 ≤ n + 1 ∧ n + 1 ≤ 2 * n := ⟨Nat.le_refl _, by omega⟩
    simp only [h3, and_self, ite_true]
    have hsub3 : n + 1 - (n + 1) + 1 = 1 := by omega
    rw [hsub3, hfpow1, he1_leaf, mul_one, mul_one]
    -- Goal: mul (natCast 2) (natCast 2) = natCast 4
    show mul (natCast 2) (natCast 2) = natCast 4
    rw [two_mul]
    simp only [natCast, zero_add, add_assoc]
  rw [hbeta_val] at hsnd
  rw [beta_antisymm, hbeta_val] at hsnd
  -- hsnd : natCast 4 = neg (natCast 4)
  have h8 : (natCast 8 : F) = zero := by
    have hadd : add (natCast 4 : F) (natCast 4 : F) = zero := by
      calc add (natCast 4 : F) (natCast 4 : F)
          = add (neg (natCast 4 : F)) (natCast 4 : F) := by rw [← hsnd]
        _ = zero := neg_add _
    have h44 : (natCast 8 : F) = add (natCast 4 : F) (natCast 4 : F) := by
      simp only [natCast, zero_add, add_assoc]
    rw [h44, hadd]
  exact natCast_ne_zero 8 (by omega) h8

end CoreIdentities

/-! ## Section 5: Non-Associative Polynomials, T-Ideals, and Disproof of Problem 1.27 -/

section PolynomialIdentities

open CharZeroField

variable {F : Type u} [CharZeroField F]

/-- Non-associative monomials in countably many variables `x_0, x_1, ...`. -/
inductive Mono : Type
  | var : Nat → Mono
  | mul : Mono → Mono → Mono
  deriving DecidableEq

namespace Mono

def deg : Mono → Nat
  | var _ => 1
  | mul l r => l.deg + r.deg

theorem deg_pos (m : Mono) : 1 ≤ m.deg := by
  induction m with
  | var _ => exact Nat.le_refl 1
  | mul l r ihl ihr => simp only [deg]; omega

def eval {F : Type u} [CharZeroField F] (A : Alg.{u, v} F) (env : Nat → A.Carrier) : Mono → A.Carrier
  | var i => env i
  | mul l r => A.mul (l.eval A env) (r.eval A env)

end Mono

/-- Embedding single-variable power trees into monomials in variable `0`. -/
def Tree1.toMono : Tree1 → Mono
  | Tree1.var => Mono.var 0
  | Tree1.mul l r => Mono.mul l.toMono r.toMono

theorem Tree1.deg_toMono (T : Tree1) : T.toMono.deg = T.deg := by
  induction T with
  | var => rfl
  | mul l r ihl ihr => simp only [Tree1.toMono, Mono.deg, Tree1.deg, ihl, ihr]

theorem Tree1.eval_toMono (A : Alg.{u, v} F) (env : Nat → A.Carrier) (T : Tree1) :
    T.toMono.eval A env = Tree1.evalAlg A T (env 0) := by
  induction T with
  | var => rfl
  | mul l r ihl ihr => simp only [Tree1.toMono, Mono.eval, Tree1.evalAlg, ihl, ihr]

/-- Elements of the free non-associative `F`-algebra `F{X}` represented as formal `F`-linear
combinations of non-associative monomials. -/
abbrev Poly (F : Type u) := List (F × Mono)

namespace Poly

def eval (A : Alg.{u, v} F) (env : Nat → A.Carrier) : Poly F → A.Carrier
  | [] => A.zero
  | (c, m) :: rest => A.add (A.smul c (m.eval A env)) (eval A env rest)

def deg : Poly F → Nat
  | [] => 0
  | (_, m) :: rest => Nat.max m.deg (deg rest)

def add (p q : Poly F) : Poly F := p ++ q

def smul (c : F) (p : Poly F) : Poly F := p.map (fun t => (CharZeroField.mul c t.1, t.2))

def neg (p : Poly F) : Poly F := smul (CharZeroField.neg one) p

def mul (p q : Poly F) : Poly F :=
  match p with
  | [] => []
  | (a, m) :: rest =>
    (q.map (fun t => (CharZeroField.mul a t.1, Mono.mul m t.2))) ++ mul rest q

def substMono (σ : Nat → Poly F) : Mono → Poly F
  | Mono.var i => σ i
  | Mono.mul l r => mul (substMono σ l) (substMono σ r)

def subst (σ : Nat → Poly F) : Poly F → Poly F
  | [] => []
  | (c, m) :: rest => add (smul c (substMono σ m)) (subst σ rest)

def homogPart (d : Nat) (p : Poly F) : Poly F :=
  p.filter (fun t => decide (t.2.deg = d))

def truncLe (N : Nat) (p : Poly F) : Poly F :=
  p.filter (fun t => decide (t.2.deg ≤ N))

def sumPolyAux (f : Nat → Poly F) (a : Nat) : Nat → Poly F
  | 0 => []
  | k + 1 => add (sumPolyAux f a k) (f (a + k))

def sumPolyRange (a b : Nat) (f : Nat → Poly F) : Poly F :=
  sumPolyAux f a (b - a)

theorem alg_add_zero (A : Alg.{u, v} F) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem alg_add_neg (A : Alg.{u, v} F) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add]

theorem alg_add_left_cancel (A : Alg.{u, v} F) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (fun t => A.add (A.neg x) t) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

theorem alg_zero_smul (A : Alg.{u, v} F) (x : A.Carrier) : A.smul zero x = A.zero := by
  have h : A.add (A.smul zero x) (A.smul zero x) = A.add (A.smul zero x) A.zero := by
    rw [← A.add_smul, zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

theorem alg_smul_zero (A : Alg.{u, v} F) (c : F) : A.smul c A.zero = A.zero := by
  have h : A.add (A.smul c A.zero) (A.smul c A.zero) = A.add (A.smul c A.zero) A.zero := by
    rw [← A.smul_add, A.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

theorem alg_neg_one_smul (A : Alg.{u, v} F) (x : A.Carrier) :
    A.smul (CharZeroField.neg one) x = A.neg x := by
  have h : A.add x (A.smul (CharZeroField.neg one) x) = A.add x (A.neg x) := by
    rw [alg_add_neg]
    calc A.add x (A.smul (CharZeroField.neg one) x)
        = A.add (A.smul one x) (A.smul (CharZeroField.neg one) x) := by rw [A.one_smul]
      _ = A.smul (CharZeroField.add one (CharZeroField.neg one)) x := by rw [← A.add_smul]
      _ = A.smul zero x := by rw [add_neg]
      _ = A.zero := alg_zero_smul A x
  exact alg_add_left_cancel A h

theorem alg_zero_mul (A : Alg.{u, v} F) (x : A.Carrier) : A.mul A.zero x = A.zero := by
  have h : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
    rw [← A.add_mul, A.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

theorem alg_mul_zero (A : Alg.{u, v} F) (x : A.Carrier) : A.mul x A.zero = A.zero := by
  have h : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
    rw [← A.mul_add, A.zero_add, alg_add_zero]
  exact alg_add_left_cancel A h

theorem eval_add (A : Alg.{u, v} F) (env : Nat → A.Carrier) (p q : Poly F) :
    eval A env (add p q) = A.add (eval A env p) (eval A env q) := by
  induction p with
  | nil => simp only [add, List.nil_append, eval, A.zero_add]
  | cons hd tl ih =>
    change A.add (A.smul hd.1 (hd.2.eval A env)) (eval A env (add tl q)) =
           A.add (A.add (A.smul hd.1 (hd.2.eval A env)) (eval A env tl)) (eval A env q)
    rw [ih, A.add_assoc]

theorem eval_smul (A : Alg.{u, v} F) (env : Nat → A.Carrier) (c : F) (p : Poly F) :
    eval A env (smul c p) = A.smul c (eval A env p) := by
  induction p with
  | nil => simp only [smul, List.map, eval, alg_smul_zero]
  | cons hd tl ih =>
    change A.add (A.smul (CharZeroField.mul c hd.1) (hd.2.eval A env)) (eval A env (smul c tl)) =
           A.smul c (A.add (A.smul hd.1 (hd.2.eval A env)) (eval A env tl))
    rw [ih, A.smul_add, A.mul_smul]

theorem eval_neg (A : Alg.{u, v} F) (env : Nat → A.Carrier) (p : Poly F) :
    eval A env (neg p) = A.neg (eval A env p) := by
  unfold neg
  rw [eval_smul, alg_neg_one_smul]

theorem eval_mul_term (A : Alg.{u, v} F) (env : Nat → A.Carrier) (a : F) (m : Mono) (q : Poly F) :
    eval A env (q.map (fun t => (CharZeroField.mul a t.1, Mono.mul m t.2))) =
    A.mul (A.smul a (m.eval A env)) (eval A env q) := by
  induction q with
  | nil => simp only [List.map, eval, alg_mul_zero]
  | cons hd tl ih =>
    simp only [List.map, eval, Mono.eval]
    rw [ih, A.mul_add, A.mul_smul_right, A.smul_mul, A.smul_mul, ← A.mul_smul, mul_comm]

theorem eval_mul (A : Alg.{u, v} F) (env : Nat → A.Carrier) (p q : Poly F) :
    eval A env (mul p q) = A.mul (eval A env p) (eval A env q) := by
  induction p with
  | nil => simp only [mul, eval, alg_zero_mul]
  | cons hd tl ih =>
    change eval A env (add (q.map (fun t => (CharZeroField.mul hd.1 t.1, Mono.mul hd.2 t.2))) (mul tl q)) =
           A.mul (A.add (A.smul hd.1 (hd.2.eval A env)) (eval A env tl)) (eval A env q)
    rw [eval_add, eval_mul_term, ih, A.add_mul]

theorem eval_substMono (A : Alg.{u, v} F) (env : Nat → A.Carrier) (σ : Nat → Poly F) (m : Mono) :
    eval A env (substMono σ m) = m.eval A (fun i => eval A env (σ i)) := by
  induction m with
  | var i => rfl
  | mul l r ihl ihr =>
    simp only [substMono, Mono.eval]
    rw [eval_mul, ihl, ihr]

theorem eval_subst (A : Alg.{u, v} F) (env : Nat → A.Carrier) (σ : Nat → Poly F) (p : Poly F) :
    eval A env (subst σ p) = eval A (fun i => eval A env (σ i)) p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    simp only [subst, eval]
    rw [eval_add, eval_smul, eval_substMono, ih]

theorem eval_sumPolyAux (A : Alg.{u, v} F) (env : Nat → A.Carrier) (f : Nat → Poly F)
    (a len : Nat) (h : ∀ i, i < len → eval A env (f (a + i)) = A.zero) :
    eval A env (sumPolyAux f a len) = A.zero := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [sumPolyAux]
    rw [eval_add, ih (fun i hi => h i (by omega)), h k (by omega), A.zero_add]

theorem eval_sumPolyRange_add (A : Alg.{u, v} F) (env : Nat → A.Carrier) (a b : Nat)
    (f g : Nat → Poly F) :
    eval A env (sumPolyRange a b (fun k => add (f k) (g k))) =
    A.add (eval A env (sumPolyRange a b f)) (eval A env (sumPolyRange a b g)) := by
  unfold sumPolyRange
  induction (b - a) with
  | zero => simp only [sumPolyAux, eval, A.zero_add]
  | succ k ih =>
    simp only [sumPolyAux]
    rw [eval_add, eval_add, eval_add, eval_add, ih]
    rw [A.add_assoc, A.add_assoc]
    congr 1
    rw [← A.add_assoc (eval A env (sumPolyAux g a k)),
        A.add_comm (eval A env (sumPolyAux g a k)), A.add_assoc]

theorem eval_sumPolyRange_succ_right (A : Alg.{u, v} F) (env : Nat → A.Carrier)
    {a b : Nat} (h : a ≤ b) (f : Nat → Poly F) :
    eval A env (sumPolyRange a (b + 1) f) =
    A.add (eval A env (sumPolyRange a b f)) (eval A env (f b)) := by
  unfold sumPolyRange
  have h1 : b + 1 - a = (b - a) + 1 := by omega
  have h2 : a + (b - a) = b := by omega
  rw [h1]
  simp only [sumPolyAux]
  rw [eval_add, h2]

theorem eval_sumPolyRange_empty (A : Alg.{u, v} F) (env : Nat → A.Carrier)
    {a b : Nat} (h : b ≤ a) (f : Nat → Poly F) :
    eval A env (sumPolyRange a b f) = A.zero := by
  unfold sumPolyRange
  have h0 : b - a = 0 := by omega
  rw [h0]; rfl

theorem eval_sumPolyRange_smul (A : Alg.{u, v} F) (env : Nat → A.Carrier)
    (a b : Nat) (c : F) (f : Nat → Poly F) :
    eval A env (sumPolyRange a b (fun k => smul c (f k))) =
    A.smul c (eval A env (sumPolyRange a b f)) := by
  unfold sumPolyRange
  induction (b - a) with
  | zero => simp only [sumPolyAux, eval, alg_smul_zero]
  | succ k ih =>
    simp only [sumPolyAux]
    rw [eval_add, eval_add, eval_smul, ih, A.smul_add]

theorem eval_sumPolyRange_congr (A : Alg.{u, v} F) (env : Nat → A.Carrier)
    (a b : Nat) (f g : Nat → Poly F)
    (h : ∀ k, a ≤ k → k < b → eval A env (f k) = eval A env (g k)) :
    eval A env (sumPolyRange a b f) = eval A env (sumPolyRange a b g) := by
  unfold sumPolyRange
  have haux : ∀ len, (∀ i, i < len → eval A env (f (a + i)) = eval A env (g (a + i))) →
      eval A env (sumPolyAux f a len) = eval A env (sumPolyAux g a len) := by
    intro len
    induction len with
    | zero => intro _; rfl
    | succ k ih =>
      intro hlen
      simp only [sumPolyAux]
      rw [eval_add, eval_add, ih (fun i hi => hlen i (by omega)), hlen k (by omega)]
  exact haux (b - a) (fun i hi => h (a + i) (by omega) (by omega))

theorem eval_mono_scale (A : Alg.{u, v} F) (env : Nat → A.Carrier) (c : F) (m : Mono) :
    m.eval A (fun i => A.smul c (env i)) = A.smul (fpow c m.deg) (m.eval A env) := by
  induction m with
  | var i =>
    simp only [Mono.eval, Mono.deg, fpow, mul_one]
  | mul l r ihl ihr =>
    simp only [Mono.eval, Mono.deg]
    rw [ihl, ihr, A.smul_mul, A.mul_smul_right, ← A.mul_smul, fpow_add]

theorem eval_subst_scale (A : Alg.{u, v} F) (env : Nat → A.Carrier) (c : F) (p : Poly F) :
    eval A env (subst (fun i => [(c, Mono.var i)]) p) =
    eval A (fun i => A.smul c (env i)) p := by
  rw [eval_subst]
  congr 1
  funext i
  simp only [eval, Mono.eval, alg_add_zero]

theorem eval_homog_decomp (A : Alg.{u, v} F) (env : Nat → A.Carrier) (c : F)
    (p : Poly F) (M : Nat) (hp : p.deg ≤ M) :
    eval A (fun i => A.smul c (env i)) p =
    eval A env (sumPolyRange 0 (M + 1) (fun d => smul (fpow c d) (homogPart d p))) := by
  induction p with
  | nil =>
    simp only [eval]
    symm
    apply eval_sumPolyAux
    intro i _
    simp only [homogPart, List.filter, smul, List.map, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    have hm : m.deg ≤ M := Nat.le_trans (Nat.le_max_left m.deg (deg tl)) hp
    have htl : deg tl ≤ M := Nat.le_trans (Nat.le_max_right m.deg (deg tl)) hp
    simp only [eval]
    rw [eval_mono_scale, ih htl, ← A.mul_smul]
    have hstep : eval A env (sumPolyRange 0 (M + 1) (fun d => smul (fpow c d) (homogPart d ((a, m) :: tl)))) =
        A.add (eval A env (sumPolyRange 0 (M + 1) (fun d =>
                if m.deg = d then [(CharZeroField.mul (fpow c d) a, m)] else [])))
              (eval A env (sumPolyRange 0 (M + 1) (fun d => smul (fpow c d) (homogPart d tl)))) := by
      rw [← eval_sumPolyRange_add]
      apply eval_sumPolyRange_congr
      intro d _ _
      simp only [homogPart, List.filter]
      by_cases hmd : m.deg = d
      · simp only [hmd, decide_true, smul, List.map, ite_true, add, List.cons_append, List.nil_append]
      · simp only [hmd, decide_false, ite_false, add, List.nil_append]
    rw [hstep]
    congr 1
    have hsingle : ∀ N : Nat, m.deg ≤ N →
        eval A env (sumPolyRange 0 (N + 1) (fun d =>
          if m.deg = d then [(CharZeroField.mul (fpow c d) a, m)] else [])) =
        A.smul (CharZeroField.mul a (fpow c m.deg)) (m.eval A env) := by
      intro N
      induction N with
      | zero =>
        intro hle
        have hm0 : m.deg = 0 := by omega
        rw [eval_sumPolyRange_succ_right A env (Nat.zero_le 0), eval_sumPolyRange_empty A env (Nat.le_refl 0),
            A.zero_add, hm0]
        simp only [ite_true, eval, alg_add_zero, mul_comm]
      | succ N' ihN =>
        intro hle
        rw [eval_sumPolyRange_succ_right A env (Nat.zero_le (N' + 1))]
        by_cases hmeq : m.deg = N' + 1
        · rw [hmeq]
          have h0 : eval A env (sumPolyRange 0 (N' + 1) (fun d =>
              if N' + 1 = d then [(CharZeroField.mul (fpow c d) a, m)] else [])) = A.zero := by
            apply eval_sumPolyAux
            intro i hi
            have hne : ¬ (N' + 1 = 0 + i) := by omega
            simp only [hne, ite_false, eval]
          rw [h0, A.zero_add]
          simp only [ite_true, eval, alg_add_zero, mul_comm]
        · have hlt : m.deg ≤ N' := by omega
          simp only [hmeq, ite_false, eval, alg_add_zero]
          exact ihN hlt
    exact (hsingle M hm).symm

theorem eval_truncLe_eq_sum_homog (A : Alg.{u, v} F) (env : Nat → A.Carrier) (N : Nat) (p : Poly F) :
    eval A env (truncLe N p) =
    eval A env (sumPolyRange 0 (N + 1) (fun d => homogPart d p)) := by
  induction p with
  | nil =>
    simp only [truncLe, List.filter, eval]
    symm
    apply eval_sumPolyAux
    intro i _
    simp only [homogPart, List.filter, eval]
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    have hstep : eval A env (sumPolyRange 0 (N + 1) (fun d => homogPart d ((a, m) :: tl))) =
        A.add (eval A env (sumPolyRange 0 (N + 1) (fun d => if m.deg = d then [(a, m)] else [])))
              (eval A env (sumPolyRange 0 (N + 1) (fun d => homogPart d tl))) := by
      rw [← eval_sumPolyRange_add]
      apply eval_sumPolyRange_congr
      intro d _ _
      simp only [homogPart, List.filter]
      by_cases hmd : m.deg = d
      · simp only [hmd, decide_true, ite_true, add, List.cons_append, List.nil_append]
      · simp only [hmd, decide_false, ite_false, add, List.nil_append]
    rw [hstep, ← ih]
    simp only [truncLe, List.filter]
    by_cases hmN : m.deg ≤ N
    · simp only [hmN, decide_true, eval]
      congr 1
      have hsingle : ∀ K : Nat, m.deg ≤ K →
          eval A env (sumPolyRange 0 (K + 1) (fun d => if m.deg = d then [(a, m)] else [])) =
          A.smul a (m.eval A env) := by
        intro K
        induction K with
        | zero =>
          intro hle
          have hm0 : m.deg = 0 := by omega
          rw [eval_sumPolyRange_succ_right A env (Nat.zero_le 0), eval_sumPolyRange_empty A env (Nat.le_refl 0),
              A.zero_add, hm0]
          simp only [ite_true, eval, alg_add_zero]
        | succ K' ihK =>
          intro hle
          rw [eval_sumPolyRange_succ_right A env (Nat.zero_le (K' + 1))]
          by_cases hmeq : m.deg = K' + 1
          · rw [hmeq]
            have h0 : eval A env (sumPolyRange 0 (K' + 1) (fun d => if K' + 1 = d then [(a, m)] else [])) = A.zero := by
              apply eval_sumPolyAux
              intro i hi
              have hne : ¬ (K' + 1 = 0 + i) := by omega
              simp only [hne, ite_false, eval]
            rw [h0, A.zero_add]
            simp only [ite_true, eval, alg_add_zero]
          · simp only [hmeq, ite_false, eval, alg_add_zero]
            exact ihK (by omega)
      exact (hsingle N hmN).symm
    · simp only [hmN, decide_false]
      have h0 : eval A env (sumPolyRange 0 (N + 1) (fun d => if m.deg = d then [(a, m)] else [])) = A.zero := by
        apply eval_sumPolyAux
        intro i hi
        have hne : ¬ (m.deg = 0 + i) := by omega
        simp only [hne, ite_false, eval]
      rw [h0, A.zero_add]

omit [CharZeroField F] in
theorem truncLe_of_deg_le (N : Nat) (p : Poly F) (h : deg p ≤ N) : truncLe N p = p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    have hm : m.deg ≤ N := Nat.le_trans (Nat.le_max_left m.deg (deg tl)) h
    have htl : deg tl ≤ N := Nat.le_trans (Nat.le_max_right m.deg (deg tl)) h
    simp only [truncLe, List.filter, hm, decide_true]
    exact congrArg ((a, m) :: ·) (ih htl)

omit [CharZeroField F] in
theorem truncLe_add (N : Nat) (p q : Poly F) :
    truncLe N (add p q) = add (truncLe N p) (truncLe N q) := by
  simp only [truncLe, add, List.filter_append]

theorem truncLe_smul (N : Nat) (c : F) (p : Poly F) :
    truncLe N (smul c p) = smul c (truncLe N p) := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [truncLe, smul, List.map, List.filter]
    by_cases h : m.deg ≤ N
    · simp only [h, decide_true, List.map]
      exact congrArg _ ih
    · simp only [h, decide_false]
      exact ih

theorem truncLe_mul_right_trunc (N : Nat) (r p : Poly F) :
    truncLe N (mul r (truncLe N p)) = truncLe N (mul r p) := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [mul, truncLe, List.filter_append]
    change List.filter (fun t => decide (t.2.deg ≤ N))
              (List.map (fun t => (CharZeroField.mul a t.1, Mono.mul m t.2)) (truncLe N p)) ++
            truncLe N (mul tl (truncLe N p)) =
           List.filter (fun t => decide (t.2.deg ≤ N))
              (List.map (fun t => (CharZeroField.mul a t.1, Mono.mul m t.2)) p) ++
            truncLe N (mul tl p)
    rw [ih]
    congr 1
    clear ih
    induction p with
    | nil => rfl
    | cons hd2 tl2 ih2 =>
      rcases hd2 with ⟨b, n⟩
      simp only [truncLe, List.filter, List.map, Mono.deg]
      by_cases hn : n.deg ≤ N
      · simp only [hn, decide_true, List.map, List.filter, Mono.deg]
        by_cases hmn : m.deg + n.deg ≤ N
        · simp only [hmn, decide_true]; exact congrArg _ ih2
        · simp only [hmn, decide_false]; exact ih2
      · have hmn : ¬ (m.deg + n.deg ≤ N) := by have := m.deg_pos; omega
        simp only [hn, hmn, decide_false]
        exact ih2

theorem truncLe_mul_left_trunc (N : Nat) (p r : Poly F) :
    truncLe N (mul (truncLe N p) r) = truncLe N (mul p r) := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [truncLe, List.filter]
    by_cases hm : m.deg ≤ N
    · simp only [hm, decide_true, mul, List.filter_append]
      exact congrArg (_ ++ ·) ih
    · simp only [hm, decide_false, mul, List.filter_append]
      have hempty : (r.map (fun t => (CharZeroField.mul a t.1, Mono.mul m t.2))).filter
          (fun t => decide (t.2.deg ≤ N)) = [] := by
        clear ih
        induction r with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨b, n⟩
          simp only [List.map, List.filter, Mono.deg]
          have hmn : ¬ (m.deg + n.deg ≤ N) := by have := n.deg_pos; omega
          simp only [hmn, decide_false]
          exact ih2
      rw [hempty, List.nil_append]
      exact ih

theorem substMono_deg_ge (σ : Nat → Poly F) (m : Mono) :
    ∀ t ∈ substMono σ m, m.deg ≤ t.2.deg := by
  induction m with
  | var i =>
    intro t _
    exact t.2.deg_pos
  | mul l r ihl ihr =>
    intro t ht
    simp only [substMono] at ht
    have hmul : ∀ (p q : Poly F), (∀ x ∈ p, l.deg ≤ x.2.deg) → (∀ y ∈ q, r.deg ≤ y.2.deg) →
        ∀ z ∈ mul p q, l.deg + r.deg ≤ z.2.deg := by
      intro p q hp hq
      induction p with
      | nil => intro z hz; simp [mul] at hz
      | cons hd tl ihtl =>
        intro z hz
        simp only [mul, List.mem_append, List.mem_map] at hz
        rcases hz with ⟨y, hy, rfl⟩ | htl_z
        · have hl := hp hd (List.mem_cons_self ..)
          have hr := hq y hy
          simp only [Mono.deg]; omega
        · exact ihtl (fun x hx => hp x (List.mem_cons_of_mem _ hx)) z htl_z
    exact hmul (substMono σ l) (substMono σ r) ihl ihr t ht

theorem truncLe_subst_trunc (N : Nat) (σ : Nat → Poly F) (p : Poly F) :
    truncLe N (subst σ (truncLe N p)) = truncLe N (subst σ p) := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, m⟩
    simp only [truncLe, List.filter]
    by_cases hm : m.deg ≤ N
    · simp only [hm, decide_true, subst, add, List.filter_append]
      exact congrArg (_ ++ ·) ih
    · simp only [hm, decide_false, subst, add, List.filter_append]
      have hempty : (smul a (substMono σ m)).filter (fun t => decide (t.2.deg ≤ N)) = [] := by
        have hall : ∀ t ∈ smul a (substMono σ m), ¬ (t.2.deg ≤ N) := by
          intro t ht
          simp only [smul, List.mem_map] at ht
          rcases ht with ⟨u, hu, rfl⟩
          have hge := substMono_deg_ge σ m u hu
          dsimp only at *
          omega
        generalize smul a (substMono σ m) = L at hall ⊢
        induction L with
        | nil => rfl
        | cons x xs ihxs =>
          have hx := hall x (List.mem_cons_self ..)
          simp only [List.filter, hx, decide_false]
          exact ihxs (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      rw [hempty, List.nil_append]
      exact ih

end Poly

/-- An algebra `A` satisfies polynomial identity `p` if `p` evaluates to `0` under all assignments. -/
def satisfies (A : Alg.{u, v} F) (p : Poly F) : Prop :=
  ∀ env : Nat → A.Carrier, Poly.eval A env p = A.zero

/-- An algebra `A` is power-commutative if all single-variable powers commute:
`u(a) * v(a) = v(a) * u(a)` for all binary trees `u, v` and all `a ∈ A`. -/
def IsPowerCommutative (A : Alg.{u, v} F) : Prop :=
  ∀ (T1 T2 : Tree1) (a : A.Carrier),
    A.mul (Tree1.evalAlg A T1 a) (Tree1.evalAlg A T2 a) =
    A.mul (Tree1.evalAlg A T2 a) (Tree1.evalAlg A T1 a)

/-- The polynomial `T1(x_0) * T2(x_0) - T2(x_0) * T1(x_0)`. -/
def pcPoly (T1 T2 : Tree1) : Poly F :=
  [(one, Mono.mul T1.toMono T2.toMono), (neg one, Mono.mul T2.toMono T1.toMono)]

theorem satisfies_pcPoly_iff (A : Alg.{u, v} F) (T1 T2 : Tree1) :
    satisfies A (pcPoly (F := F) T1 T2) ↔
    ∀ a : A.Carrier,
      A.mul (Tree1.evalAlg A T1 a) (Tree1.evalAlg A T2 a) =
      A.mul (Tree1.evalAlg A T2 a) (Tree1.evalAlg A T1 a) := by
  constructor
  · intro h a
    have h0 := h (fun _ => a)
    simp only [pcPoly, Poly.eval, Mono.eval, Tree1.eval_toMono, A.one_smul,
               Poly.alg_neg_one_smul, Poly.alg_add_zero] at h0
    have h1 := congrArg (fun t => A.add t (A.mul (Tree1.evalAlg A T2 a) (Tree1.evalAlg A T1 a))) h0
    rw [A.add_assoc, A.neg_add, Poly.alg_add_zero, A.zero_add] at h1
    exact h1
  · intro h env
    simp only [pcPoly, Poly.eval, Mono.eval, Tree1.eval_toMono, A.one_smul,
               Poly.alg_neg_one_smul, Poly.alg_add_zero]
    rw [h (env 0), Poly.alg_add_neg]

def G_PC : Poly F → Prop :=
  fun f => ∃ T1 T2 : Tree1, f = pcPoly T1 T2

def G_PC_upto (N : Nat) : Poly F → Prop :=
  fun f => ∃ T1 T2 : Tree1, T1.deg + T2.deg ≤ N ∧ f = pcPoly T1 T2

/-- The T-ideal generated by a set `G` of polynomial identities in `F{X}` (modulo free-algebra
equivalence `eval_congr` of polynomials that evaluate identically in every `F`-algebra). -/
inductive InTIdeal (G : Poly F → Prop) : Poly F → Prop
  | gen (g : Poly F) : G g → InTIdeal G g
  | zero : InTIdeal G []
  | add (p q : Poly F) : InTIdeal G p → InTIdeal G q → InTIdeal G (Poly.add p q)
  | smul (c : F) (p : Poly F) : InTIdeal G p → InTIdeal G (Poly.smul c p)
  | mul_left (r p : Poly F) : InTIdeal G p → InTIdeal G (Poly.mul r p)
  | mul_right (p r : Poly F) : InTIdeal G p → InTIdeal G (Poly.mul p r)
  | subst (σ : Nat → Poly F) (p : Poly F) : InTIdeal G p → InTIdeal G (Poly.subst σ p)
  | eval_congr (p q : Poly F) :
      (∀ (A : Alg.{u, u} F) (env : Nat → A.Carrier), Poly.eval A env p = Poly.eval A env q) →
      InTIdeal G p → InTIdeal G q

theorem inTIdeal_sound {G : Poly F → Prop} (A : Alg.{u, u} F)
    (hG : ∀ g, G g → satisfies A g) {f : Poly F} (hf : InTIdeal G f) :
    satisfies A f := by
  induction hf with
  | gen g hg => exact hG g hg
  | zero => intro env; rfl
  | add p q _ _ ihp ihq =>
    intro env; rw [Poly.eval_add, ihp env, ihq env, A.zero_add]
  | smul c p _ ihp =>
    intro env; rw [Poly.eval_smul, ihp env, Poly.alg_smul_zero]
  | mul_left r p _ ihp =>
    intro env; rw [Poly.eval_mul, ihp env, Poly.alg_mul_zero]
  | mul_right p r _ ihp =>
    intro env; rw [Poly.eval_mul, ihp env, Poly.alg_zero_mul]
  | subst σ p _ ihp =>
    intro env; rw [Poly.eval_subst]; exact ihp (fun i => Poly.eval A env (σ i))
  | eval_congr p q heq _ ihp =>
    intro env; rw [← heq A env]; exact ihp env

theorem inTIdeal_taut {G : Poly F → Prop} (p : Poly F)
    (hp : ∀ (A : Alg.{u, u} F) (env : Nat → A.Carrier), Poly.eval A env p = A.zero) :
    InTIdeal G p :=
  InTIdeal.eval_congr [] p (fun A env => (hp A env).symm) InTIdeal.zero

theorem inTIdeal_neg {G : Poly F → Prop} {p : Poly F} (hp : InTIdeal G p) :
    InTIdeal G (Poly.neg p) :=
  InTIdeal.smul (CharZeroField.neg one) p hp

/-! ### Finite-Difference Homogeneity Extraction over `CharZeroField F` -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt (a b : Nat) (h : a < b) : choose a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ b' => rfl
  | succ a' iha =>
    cases b with
    | zero => omega
    | succ b' => simp only [choose, iha b' (by omega), iha (b' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [choose, ih, choose_eq_zero_of_lt n' (n' + 1) (by omega)]

theorem choose_succ_self (n : Nat) : choose (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [choose, ih, choose_self, choose_eq_zero_of_lt n' (n' + 1) (by omega)]

theorem natCast_eq_rec (n : Nat) :
    (natCast n : F) = Nat.rec zero (fun _ acc => CharZeroField.add acc one) n := by
  induction n with
  | zero => rfl
  | succ n' ih => simp only [natCast, ih]

theorem natCast_ne_zero_f (n : Nat) (hn : n ≠ 0) : (natCast n : F) ≠ zero := by
  rw [natCast_eq_rec]
  exact natCast_ne_zero n hn

theorem natCast_add_nat (a b : Nat) :
    (natCast (a + b) : F) = CharZeroField.add (natCast a) (natCast b) := by
  induction b with
  | zero => simp only [Nat.add_zero, natCast, add_zero]
  | succ b' ih =>
    have h : a + (b' + 1) = (a + b') + 1 := by omega
    rw [h, natCast, natCast, ih, add_assoc]

theorem binomial_fpow (c : F) (d : Nat) :
    fpow (CharZeroField.add c one) d =
    sumRange 0 (d + 1) (fun k => CharZeroField.mul (natCast (choose d k)) (fpow c k)) := by
  induction d with
  | zero =>
    rw [sumRange_succ_right (Nat.zero_le 0), sumRange_empty (Nat.le_refl 0), zero_add]
    simp only [choose, fpow, natCast, zero_add, mul_one]
  | succ d' ih =>
    simp only [fpow]
    rw [ih, right_distrib, one_mul, ← sumRange_mul_left]
    -- First sum: sumRange 0 (d' + 1) (fun k => c * (choose d' k * c^k)) = sumRange 1 (d' + 2) (fun k => choose d' (k - 1) * c^k)
    have h1 : sumRange 0 (d' + 1) (fun k => CharZeroField.mul c (CharZeroField.mul (natCast (choose d' k)) (fpow c k))) =
        sumRange 1 (d' + 2) (fun k => CharZeroField.mul (natCast (choose d' (k - 1))) (fpow c k)) := by
      have hsh := sumRange_shift 0 (d' + 1) 1 (fun k => CharZeroField.mul (natCast (choose d' (k - 1))) (fpow c k))
      have ha : 0 + 1 = 1 := rfl
      have hb : d' + 1 + 1 = d' + 2 := rfl
      rw [ha, hb] at hsh
      rw [hsh]
      apply sumRange_congr
      intro k hk1 hk2
      have hksub : k + 1 - 1 = k := by omega
      rw [hksub, fpow, ← mul_assoc c, mul_comm c (natCast (choose d' k)), mul_assoc]
    rw [h1]
    -- Split RHS at k = 0 and k = d' + 1:
    rw [sumRange_succ_left (by omega : 0 < d' + 1 + 1)]
    rw [sumRange_succ_right (by omega : 1 ≤ d' + 1)]
    rw [sumRange_succ_right (by omega : 1 ≤ d' + 1)]
    rw [sumRange_succ_left (by omega : 0 < d' + 1)]
    -- Match k = 0, middle 1..d'+1, and k = d' + 1:
    have hk0 : CharZeroField.mul (natCast (choose (d' + 1) 0)) (fpow c 0) =
               CharZeroField.mul (natCast (choose d' 0)) (fpow c 0) := by
      simp only [choose]
    have hkd : CharZeroField.mul (natCast (choose (d' + 1) (d' + 1))) (fpow c (d' + 1)) =
               CharZeroField.mul (natCast (choose d' (d' + 1 - 1))) (fpow c (d' + 1)) := by
      have hsub : d' + 1 - 1 = d' := by omega
      rw [hsub, choose_self, choose_self]
    have hmid : sumRange 1 (d' + 1) (fun k => CharZeroField.mul (natCast (choose (d' + 1) k)) (fpow c k)) =
        CharZeroField.add
          (sumRange 1 (d' + 1) (fun k => CharZeroField.mul (natCast (choose d' (k - 1))) (fpow c k)))
          (sumRange 1 (d' + 1) (fun k => CharZeroField.mul (natCast (choose d' k)) (fpow c k))) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro k hk1 hk2
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hsub : j + 1 - 1 = j := by omega
      rw [hsub, choose, natCast_add_nat, right_distrib]
    rw [hk0, hkd, hmid]
    -- Rearrange `(A + B) + (C + D) = C + ((A + D) + B)`
    have hre : ∀ (A B C D : F),
        CharZeroField.add (CharZeroField.add A B) (CharZeroField.add C D) =
        CharZeroField.add C (CharZeroField.add (CharZeroField.add A D) B) := by
      intro A B C D
      rw [add_comm (CharZeroField.add A B) (CharZeroField.add C D),
          add_assoc C D, add_comm D (CharZeroField.add A B),
          add_assoc A B D, add_comm B D, ← add_assoc A D B]
    exact hre _ _ _ _

theorem binomial_diff (c : F) (d : Nat) :
    CharZeroField.sub (fpow (CharZeroField.add c one) d) (fpow c d) =
    sumRange 0 d (fun k => CharZeroField.mul (natCast (choose d k)) (fpow c k)) := by
  rw [binomial_fpow c d, sumRange_succ_right (Nat.zero_le d), choose_self]
  have h1 : (natCast 1 : F) = one := by simp only [natCast, zero_add]
  rw [h1, one_mul, add_sub_cancel_right]

theorem eval_smul_sumRange (A : Alg.{u, u} F) (a b : Nat) (s : Nat → F) (x : A.Carrier) :
    A.smul (sumRange a b s) x =
    (Nat.rec A.zero (fun k acc => A.add acc (A.smul (s (a + k)) x)) (b - a)) := by
  unfold sumRange
  induction (b - a) with
  | zero => exact Poly.alg_zero_smul A x
  | succ k ih =>
    rw [sumAux_succ, A.add_smul, ih]

theorem eval_sumPolyRange_smul_sum (A : Alg.{u, u} F) (env : Nat → A.Carrier)
    (a b : Nat) (s : Nat → F) (p : Poly F) :
    A.smul (sumRange a b s) (Poly.eval A env p) =
    Poly.eval A env (Poly.sumPolyRange a b (fun k => Poly.smul (s k) p)) := by
  unfold sumRange Poly.sumPolyRange
  induction (b - a) with
  | zero => exact Poly.alg_zero_smul A _
  | succ k ih =>
    rw [sumAux_succ, A.add_smul, ih]
    simp only [Poly.sumPolyAux]
    rw [Poly.eval_add, Poly.eval_smul]

theorem eval_diff_swap (A : Alg.{u, u} F) (env : Nat → A.Carrier) (c : F)
    (M' : Nat) (f : Nat → Poly F) :
    Poly.eval A env
      (Poly.add
        (Poly.sumPolyRange 0 (M' + 2) (fun d => Poly.smul (fpow (CharZeroField.add c one) d) (f d)))
        (Poly.neg (Poly.sumPolyRange 0 (M' + 2) (fun d => Poly.smul (fpow c d) (f d))))) =
    Poly.eval A env
      (Poly.sumPolyRange 0 (M' + 1) (fun k =>
        Poly.smul (fpow c k)
          (Poly.sumPolyRange (k + 1) (M' + 2) (fun d => Poly.smul (natCast (choose d k)) (f d))))) := by
  -- Prove for general upper bound N (by induction on N):
  suffices hgen : ∀ N : Nat,
      Poly.eval A env
        (Poly.add
          (Poly.sumPolyRange 0 (N + 1) (fun d => Poly.smul (fpow (CharZeroField.add c one) d) (f d)))
          (Poly.neg (Poly.sumPolyRange 0 (N + 1) (fun d => Poly.smul (fpow c d) (f d))))) =
      Poly.eval A env
        (Poly.sumPolyRange 0 N (fun k =>
          Poly.smul (fpow c k)
            (Poly.sumPolyRange (k + 1) (N + 1) (fun d => Poly.smul (natCast (choose d k)) (f d))))) by
    exact hgen (M' + 1)
  intro N
  induction N with
  | zero =>
    rw [Poly.eval_add, Poly.eval_neg,
        Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le 0),
        Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le 0),
        Poly.eval_sumPolyRange_empty A env (Nat.le_refl 0),
        Poly.eval_sumPolyRange_empty A env (Nat.le_refl 0),
        A.zero_add, A.zero_add, Poly.eval_smul, Poly.eval_smul, fpow, fpow, Poly.alg_add_neg]
    rfl
  | succ N' ih =>
    -- Split the d = N' + 1 term on LHS:
    have hLHS : Poly.eval A env
          (Poly.add
            (Poly.sumPolyRange 0 (N' + 2) (fun d => Poly.smul (fpow (CharZeroField.add c one) d) (f d)))
            (Poly.neg (Poly.sumPolyRange 0 (N' + 2) (fun d => Poly.smul (fpow c d) (f d))))) =
        A.add
          (Poly.eval A env
            (Poly.add
              (Poly.sumPolyRange 0 (N' + 1) (fun d => Poly.smul (fpow (CharZeroField.add c one) d) (f d)))
              (Poly.neg (Poly.sumPolyRange 0 (N' + 1) (fun d => Poly.smul (fpow c d) (f d))))))
          (A.smul (CharZeroField.sub (fpow (CharZeroField.add c one) (N' + 1)) (fpow c (N' + 1)))
                  (Poly.eval A env (f (N' + 1)))) := by
      rw [Poly.eval_add, Poly.eval_neg, Poly.eval_add, Poly.eval_neg]
      rw [Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le (N' + 1)),
          Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le (N' + 1))]
      rw [Poly.eval_smul, Poly.eval_smul]
      have hneg_add : ∀ x y : A.Carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
        intro x y
        have h : A.add (A.add x y) (A.neg (A.add x y)) = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
          rw [Poly.alg_add_neg, A.add_assoc x y, ← A.add_assoc y (A.neg x),
              A.add_comm y (A.neg x), A.add_assoc (A.neg x) y, Poly.alg_add_neg,
              Poly.alg_add_zero, Poly.alg_add_neg]
        exact Poly.alg_add_left_cancel A h
      rw [hneg_add]
      have hsub_smul : A.smul (CharZeroField.sub (fpow (CharZeroField.add c one) (N' + 1)) (fpow c (N' + 1)))
                          (Poly.eval A env (f (N' + 1))) =
          A.add (A.smul (fpow (CharZeroField.add c one) (N' + 1)) (Poly.eval A env (f (N' + 1))))
                (A.neg (A.smul (fpow c (N' + 1)) (Poly.eval A env (f (N' + 1))))) := by
        unfold CharZeroField.sub
        rw [A.add_smul]
        congr 1
        have h : CharZeroField.neg (fpow c (N' + 1)) = CharZeroField.mul (CharZeroField.neg one) (fpow c (N' + 1)) := by
          rw [neg_mul, one_mul]
        rw [h, A.mul_smul, Poly.alg_neg_one_smul]
      rw [hsub_smul]
      have hre : ∀ a b x y : A.Carrier, A.add (A.add a b) (A.add x y) = A.add (A.add a x) (A.add b y) := by
        intro a b x y
        rw [A.add_assoc a b, ← A.add_assoc b x, A.add_comm b x, A.add_assoc x b, ← A.add_assoc a x]
      exact hre _ _ _ _
    rw [hLHS, ih, binomial_diff c (N' + 1), eval_sumPolyRange_smul_sum]
    -- Now split k = N' from RHS and split d = N' + 1 from each inner sum for k < N':
    rw [Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le N')]
    rw [Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le N')]
    -- Match k = N' term:
    have hkN : Poly.eval A env (Poly.smul (fpow c N')
                  (Poly.sumPolyRange (N' + 1) (N' + 2) (fun d => Poly.smul (natCast (choose d N')) (f d)))) =
        Poly.eval A env (Poly.smul (CharZeroField.mul (natCast (choose (N' + 1) N')) (fpow c N')) (f (N' + 1))) := by
      rw [Poly.eval_smul, Poly.eval_sumPolyRange_succ_right A env (Nat.le_refl (N' + 1)),
          Poly.eval_sumPolyRange_empty A env (Nat.le_refl (N' + 1)), A.zero_add,
          Poly.eval_smul, Poly.eval_smul, ← A.mul_smul, mul_comm]
    rw [← A.add_assoc, hkN]
    congr 1
    rw [← Poly.eval_sumPolyRange_add]
    apply Poly.eval_sumPolyRange_congr
    intro k hk1 hk2
    rw [Poly.eval_add, Poly.eval_smul, Poly.eval_smul, Poly.eval_smul,
        Poly.eval_sumPolyRange_succ_right A env (by omega : k + 1 ≤ N' + 1),
        A.smul_add, Poly.eval_smul, ← A.mul_smul, mul_comm (fpow c k)]

theorem extract_poly_coeffs (P : Poly F → Prop)
    (hadd : ∀ p q, P p → P q → P (Poly.add p q))
    (hsmul : ∀ c p, P p → P (Poly.smul c p))
    (hcongr : ∀ p q, (∀ (A : Alg.{u, u} F) (env : Nat → A.Carrier), Poly.eval A env p = Poly.eval A env q) → P p → P q)
    (M : Nat) :
    ∀ (f : Nat → Poly F),
      (∀ c : F, P (Poly.sumPolyRange 0 (M + 1) (fun d => Poly.smul (fpow c d) (f d)))) →
      ∀ d, d ≤ M → P (f d) := by
  induction M with
  | zero =>
    intro f hf d hd
    have hd0 : d = 0 := by omega
    subst hd0
    apply hcongr _ (f 0) _ (hf zero)
    intro A env
    rw [Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le 0),
        Poly.eval_sumPolyRange_empty A env (Nat.le_refl 0),
        A.zero_add, Poly.eval_smul, fpow, A.one_smul]
  | succ M' ih =>
    intro f hf
    -- First, extract `P (f (M' + 1))` by taking `Q(c + 1) - Q(c)`:
    let g : Nat → Poly F := fun k =>
      Poly.sumPolyRange (k + 1) (M' + 2) (fun d => Poly.smul (natCast (choose d k)) (f d))
    have hg : ∀ c : F, P (Poly.sumPolyRange 0 (M' + 1) (fun k => Poly.smul (fpow c k) (g k))) := by
      intro c
      have hdiff : P (Poly.add
          (Poly.sumPolyRange 0 (M' + 2) (fun d => Poly.smul (fpow (CharZeroField.add c one) d) (f d)))
          (Poly.neg (Poly.sumPolyRange 0 (M' + 2) (fun d => Poly.smul (fpow c d) (f d))))) :=
        hadd _ _ (hf (CharZeroField.add c one)) (hsmul (CharZeroField.neg one) _ (hf c))
      exact hcongr _ _ (fun A env => eval_diff_swap A env c M' f) hdiff
    have hgM : P (g M') := ih g hg M' (Nat.le_refl M')
    have hscaled : P (Poly.smul (natCast (M' + 1)) (f (M' + 1))) := by
      apply hcongr (g M') _ _ hgM
      intro A env
      dsimp only [g]
      rw [Poly.eval_sumPolyRange_succ_right A env (Nat.le_refl (M' + 1)),
          Poly.eval_sumPolyRange_empty A env (Nat.le_refl (M' + 1)),
          A.zero_add, choose_succ_self]
    have htop : P (f (M' + 1)) := by
      have hne : (natCast (M' + 1) : F) ≠ zero := natCast_ne_zero_f (M' + 1) (by omega)
      have hinv := hsmul (inv (natCast (M' + 1))) _ hscaled
      apply hcongr _ (f (M' + 1)) _ hinv
      intro A env
      rw [Poly.eval_smul, Poly.eval_smul, ← A.mul_smul, mul_comm, mul_inv _ hne, A.one_smul]
    -- Now subtract the top term from `hf c` and apply IH at `M'`!
    have hrest : ∀ c : F, P (Poly.sumPolyRange 0 (M' + 1) (fun d => Poly.smul (fpow c d) (f d))) := by
      intro c
      have hsub := hadd _ _ (hf c) (hsmul (CharZeroField.neg one) _ (hsmul (fpow c (M' + 1)) _ htop))
      apply hcongr _ _ _ hsub
      intro A env
      rw [Poly.eval_add, Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le (M' + 1)),
          Poly.eval_smul, Poly.eval_smul, Poly.eval_smul, Poly.alg_neg_one_smul, A.add_assoc,
          Poly.alg_add_neg, Poly.alg_add_zero]
    intro d hd
    by_cases hdeq : d = M' + 1
    · subst hdeq; exact htop
    · exact ih f hrest d (by omega)

theorem inTIdeal_homogPart {G : Poly F → Prop} {p : Poly F} (hp : InTIdeal G p) (d : Nat) :
    InTIdeal G (Poly.homogPart d p) := by
  by_cases hd : d ≤ p.deg
  · refine extract_poly_coeffs (InTIdeal G) InTIdeal.add InTIdeal.smul InTIdeal.eval_congr
      p.deg (fun k => Poly.homogPart k p) ?_ d hd
    intro c
    have hsub : InTIdeal G (Poly.subst (fun i => [(c, Mono.var i)]) p) := InTIdeal.subst _ p hp
    apply InTIdeal.eval_congr _ _ _ hsub
    intro A env
    rw [Poly.eval_subst_scale, Poly.eval_homog_decomp A env c p p.deg (Nat.le_refl _)]
  · -- d > p.deg, so homogPart d p = []
    have hempty : Poly.homogPart d p = [] := by
      have hgt : Poly.deg p < d := by omega
      clear hp hd
      induction p with
      | nil => rfl
      | cons hd' tl ih =>
        rcases hd' with ⟨a, m⟩
        have hm_le : m.deg ≤ Poly.deg ((a, m) :: tl) := Nat.le_max_left m.deg (Poly.deg tl)
        have htl_le : Poly.deg tl ≤ Poly.deg ((a, m) :: tl) := Nat.le_max_right m.deg (Poly.deg tl)
        have hne : ¬ (m.deg = d) := by omega
        simp only [Poly.homogPart, List.filter, hne, decide_false]
        exact ih (Nat.lt_of_le_of_lt htl_le hgt)
    rw [hempty]
    exact InTIdeal.zero

theorem inTIdeal_truncLe {G : Poly F → Prop} (N : Nat) {p : Poly F} (hp : InTIdeal G p) :
    InTIdeal G (Poly.truncLe N p) := by
  have hsum : InTIdeal G (Poly.sumPolyRange 0 (N + 1) (fun d => Poly.homogPart d p)) := by
    suffices h : ∀ K : Nat, InTIdeal G (Poly.sumPolyRange 0 K (fun d => Poly.homogPart d p)) by
      exact h (N + 1)
    intro K
    induction K with
    | zero => exact InTIdeal.zero
    | succ K' ih =>
      apply InTIdeal.eval_congr
        (Poly.add (Poly.sumPolyRange 0 K' (fun d => Poly.homogPart d p)) (Poly.homogPart K' p))
      · intro A env
        rw [Poly.eval_add, Poly.eval_sumPolyRange_succ_right A env (Nat.zero_le K')]
      · exact InTIdeal.add _ _ ih (inTIdeal_homogPart hp K')
  exact InTIdeal.eval_congr _ _ (fun A env => (Poly.eval_truncLe_eq_sum_homog A env N p).symm) hsum

theorem eval_eq_truncLe (N : Nat) {p q : Poly F}
    (heq : ∀ (A : Alg.{u, u} F) (env : Nat → A.Carrier), Poly.eval A env p = Poly.eval A env q) :
    ∀ (A : Alg.{u, u} F) (env : Nat → A.Carrier),
      Poly.eval A env (Poly.truncLe N p) = Poly.eval A env (Poly.truncLe N q) := by
  -- Use `inTIdeal_truncLe` with `G := fun _ => False`!
  have hdiff : InTIdeal (fun _ : Poly F => False) (Poly.add p (Poly.neg q)) := by
    apply inTIdeal_taut
    intro A env
    rw [Poly.eval_add, Poly.eval_neg, heq A env, Poly.alg_add_neg]
  have htr := inTIdeal_truncLe N hdiff
  rw [Poly.truncLe_add, Poly.neg, Poly.truncLe_smul] at htr
  intro A env
  have h0 := inTIdeal_sound A (fun _ hf => False.elim hf) htr env
  rw [Poly.eval_add, Poly.eval_smul, Poly.alg_neg_one_smul] at h0
  have h1 := congrArg (fun t => A.add t (Poly.eval A env (Poly.truncLe N q))) h0
  rw [A.add_assoc, A.neg_add, Poly.alg_add_zero, A.zero_add] at h1
  exact h1

/-- Truncation Theorem for `G_PC`: every polynomial in the T-ideal of all power-commutativity
identities, when truncated to degree `≤ N`, lies in the T-ideal generated by power-commutativity
identities of degree `≤ N`. -/
theorem inTIdeal_G_PC_trunc (N : Nat) {f : Poly F} (hf : InTIdeal (G_PC (F := F)) f) :
    InTIdeal (G_PC_upto (F := F) N) (Poly.truncLe N f) := by
  induction hf with
  | gen g hg =>
    rcases hg with ⟨T1, T2, rfl⟩
    by_cases hdeg : T1.deg + T2.deg ≤ N
    · have htr : Poly.truncLe N (pcPoly (F := F) T1 T2) = pcPoly T1 T2 := by
        apply Poly.truncLe_of_deg_le
        simp only [pcPoly, Poly.deg, Mono.deg, Tree1.deg_toMono, Nat.max_def]
        split <;> split <;> omega
      rw [htr]
      exact InTIdeal.gen _ ⟨T1, T2, hdeg, rfl⟩
    · have htr : Poly.truncLe N (pcPoly (F := F) T1 T2) = [] := by
        have h1 : ¬ (T1.toMono.deg + T2.toMono.deg ≤ N) := by
          rw [Tree1.deg_toMono, Tree1.deg_toMono]; omega
        have h2 : ¬ (T2.toMono.deg + T1.toMono.deg ≤ N) := by
          rw [Tree1.deg_toMono, Tree1.deg_toMono]; omega
        simp only [Poly.truncLe, pcPoly, List.filter, Mono.deg, h1, h2, decide_false]
      rw [htr]
      exact InTIdeal.zero
  | zero => exact InTIdeal.zero
  | add p q _ _ ihp ihq =>
    rw [Poly.truncLe_add]
    exact InTIdeal.add _ _ ihp ihq
  | smul c p _ ihp =>
    rw [Poly.truncLe_smul]
    exact InTIdeal.smul c _ ihp
  | mul_left r p _ ihp =>
    have h1 := inTIdeal_truncLe N (InTIdeal.mul_left r _ ihp)
    rw [Poly.truncLe_mul_right_trunc] at h1
    exact h1
  | mul_right p r _ ihp =>
    have h1 := inTIdeal_truncLe N (InTIdeal.mul_right _ r ihp)
    rw [Poly.truncLe_mul_left_trunc] at h1
    exact h1
  | subst σ p _ ihp =>
    have h1 := inTIdeal_truncLe N (InTIdeal.subst σ _ ihp)
    rw [Poly.truncLe_subst_trunc] at h1
    exact h1
  | eval_congr p q heq _ ihp =>
    exact InTIdeal.eval_congr _ _ (eval_eq_truncLe N heq) ihp

/-! ### The Free Power-Commutative Algebra `FreePC F` -/

def pcRel (p q : Poly F) : Prop :=
  InTIdeal (G_PC (F := F)) (Poly.add p (Poly.neg q))

theorem pcRel_refl (p : Poly F) : pcRel p p := by
  apply inTIdeal_taut
  intro A env
  rw [Poly.eval_add, Poly.eval_neg, Poly.alg_add_neg]

theorem pcRel_symm {p q : Poly F} (h : pcRel p q) : pcRel q p := by
  have h1 := inTIdeal_neg h
  apply InTIdeal.eval_congr _ _ _ h1
  intro A env
  rw [Poly.eval_neg, Poly.eval_add, Poly.eval_neg, Poly.eval_add, Poly.eval_neg]
  have hneg_add : ∀ x y : A.Carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
    intro x y
    have hc : A.add (A.add x y) (A.neg (A.add x y)) = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
      rw [Poly.alg_add_neg, A.add_assoc x y, ← A.add_assoc y (A.neg x),
          A.add_comm y (A.neg x), A.add_assoc (A.neg x) y, Poly.alg_add_neg,
          Poly.alg_add_zero, Poly.alg_add_neg]
    exact Poly.alg_add_left_cancel A hc
  have hneg_neg : ∀ x : A.Carrier, A.neg (A.neg x) = x := by
    intro x
    have hc : A.add (A.neg x) (A.neg (A.neg x)) = A.add (A.neg x) x := by
      rw [Poly.alg_add_neg, A.neg_add]
    exact Poly.alg_add_left_cancel A hc
  rw [hneg_add, hneg_neg, A.add_comm]

theorem pcRel_trans {p q r : Poly F} (h1 : pcRel p q) (h2 : pcRel q r) : pcRel p r := by
  have hsum := InTIdeal.add _ _ h1 h2
  apply InTIdeal.eval_congr _ _ _ hsum
  intro A env
  rw [Poly.eval_add, Poly.eval_add, Poly.eval_add, Poly.eval_add,
      Poly.eval_neg, Poly.eval_neg]
  rw [A.add_assoc, ← A.add_assoc (A.neg (Poly.eval A env q)), A.neg_add, A.zero_add]

theorem pcRel_add {p1 p2 q1 q2 : Poly F} (h1 : pcRel p1 p2) (h2 : pcRel q1 q2) :
    pcRel (Poly.add p1 q1) (Poly.add p2 q2) := by
  have hsum := InTIdeal.add _ _ h1 h2
  apply InTIdeal.eval_congr _ _ _ hsum
  intro A env
  rw [Poly.eval_add, Poly.eval_add, Poly.eval_add, Poly.eval_add, Poly.eval_add,
      Poly.eval_neg, Poly.eval_neg, Poly.eval_neg, Poly.eval_add]
  have hneg_add : ∀ x y : A.Carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
    intro x y
    have hc : A.add (A.add x y) (A.neg (A.add x y)) = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
      rw [Poly.alg_add_neg, A.add_assoc x y, ← A.add_assoc y (A.neg x),
          A.add_comm y (A.neg x), A.add_assoc (A.neg x) y, Poly.alg_add_neg,
          Poly.alg_add_zero, Poly.alg_add_neg]
    exact Poly.alg_add_left_cancel A hc
  rw [hneg_add]
  rw [A.add_assoc, ← A.add_assoc (A.neg (Poly.eval A env p2)),
      A.add_comm (A.neg (Poly.eval A env p2)) (Poly.eval A env q1),
      A.add_assoc (Poly.eval A env q1), ← A.add_assoc (Poly.eval A env p1)]

theorem pcRel_smul (c : F) {p1 p2 : Poly F} (h : pcRel p1 p2) :
    pcRel (Poly.smul c p1) (Poly.smul c p2) := by
  have hs := InTIdeal.smul c _ h
  apply InTIdeal.eval_congr _ _ _ hs
  intro A env
  rw [Poly.eval_smul, Poly.eval_add, Poly.eval_neg, Poly.eval_add, Poly.eval_neg,
      Poly.eval_smul, Poly.eval_smul, A.smul_add]
  congr 1
  rw [← Poly.alg_neg_one_smul, ← Poly.alg_neg_one_smul, ← A.mul_smul, ← A.mul_smul, mul_comm]

theorem pcRel_mul {p1 p2 q1 q2 : Poly F} (h1 : pcRel p1 p2) (h2 : pcRel q1 q2) :
    pcRel (Poly.mul p1 q1) (Poly.mul p2 q2) := by
  have hm1 := InTIdeal.mul_right _ q1 h1
  have hm2 := InTIdeal.mul_left p2 _ h2
  have hsum := InTIdeal.add _ _ hm1 hm2
  apply InTIdeal.eval_congr _ _ _ hsum
  intro A env
  rw [Poly.eval_add, Poly.eval_mul, Poly.eval_mul, Poly.eval_add, Poly.eval_add,
      Poly.eval_neg, Poly.eval_neg, Poly.eval_add, Poly.eval_neg, Poly.eval_mul, Poly.eval_mul,
      A.add_mul, A.mul_add]
  have hneg_mul : ∀ x y : A.Carrier, A.mul (A.neg x) y = A.neg (A.mul x y) := by
    intro x y
    rw [← Poly.alg_neg_one_smul, A.smul_mul, Poly.alg_neg_one_smul]
  have hmul_neg : ∀ x y : A.Carrier, A.mul x (A.neg y) = A.neg (A.mul x y) := by
    intro x y
    rw [← Poly.alg_neg_one_smul, A.mul_smul_right, Poly.alg_neg_one_smul]
  rw [hneg_mul, hmul_neg, A.add_assoc, ← A.add_assoc (A.neg (A.mul (Poly.eval A env p2) (Poly.eval A env q1))),
      A.neg_add, A.zero_add]

def pcSetoid (F : Type u) [CharZeroField F] : Setoid (Poly F) where
  r := pcRel
  iseqv := ⟨pcRel_refl, pcRel_symm, pcRel_trans⟩

abbrev FreePCCarrier (F : Type u) [CharZeroField F] : Type u := Quotient (pcSetoid F)

def freePC_mk (p : Poly F) : FreePCCarrier F := Quotient.mk (pcSetoid F) p

def freePC_add : FreePCCarrier F → FreePCCarrier F → FreePCCarrier F :=
  Quotient.lift₂ (fun p q => freePC_mk (Poly.add p q))
    (fun _ _ _ _ hp hq => Quotient.sound (pcRel_add hp hq))

def freePC_smul (c : F) : FreePCCarrier F → FreePCCarrier F :=
  Quotient.lift (fun p => freePC_mk (Poly.smul c p))
    (fun _ _ h => Quotient.sound (pcRel_smul c h))

def freePC_neg : FreePCCarrier F → FreePCCarrier F :=
  freePC_smul (CharZeroField.neg one)

def freePC_mul : FreePCCarrier F → FreePCCarrier F → FreePCCarrier F :=
  Quotient.lift₂ (fun p q => freePC_mk (Poly.mul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (pcRel_mul hp hq))

theorem freePC_eq_of_eval_eq (p q : Poly F)
    (heq : ∀ (A : Alg.{u, u} F) (env : Nat → A.Carrier), Poly.eval A env p = Poly.eval A env q) :
    freePC_mk p = freePC_mk q := by
  apply Quotient.sound
  show pcRel p q
  apply inTIdeal_taut
  intro A env
  rw [Poly.eval_add, Poly.eval_neg, heq A env, Poly.alg_add_neg]

/-- The free power-commutative `F`-algebra on countably many generators. -/
def FreePC (F : Type u) [CharZeroField F] : Alg.{u, u} F where
  Carrier := FreePCCarrier F
  zero := freePC_mk []
  add := freePC_add
  neg := freePC_neg
  smul := freePC_smul
  mul := freePC_mul
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun p q r =>
    freePC_eq_of_eval_eq (Poly.add (Poly.add p q) r) (Poly.add p (Poly.add q r)) (fun A env => by
      simp only [Poly.eval_add, A.add_assoc]))
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun p q =>
    freePC_eq_of_eval_eq (Poly.add p q) (Poly.add q p) (fun A env => by
      simp only [Poly.eval_add, A.add_comm]))
  zero_add := fun x => Quotient.inductionOn x (fun p =>
    freePC_eq_of_eval_eq (Poly.add [] p) p (fun A env => by
      simp only [Poly.eval_add, Poly.eval, A.zero_add]))
  neg_add := fun x => Quotient.inductionOn x (fun p =>
    freePC_eq_of_eval_eq (Poly.add (Poly.smul (CharZeroField.neg one) p) p) [] (fun A env => by
      simp only [Poly.eval_add, Poly.eval_smul, Poly.alg_neg_one_smul, Poly.eval, A.neg_add]))
  smul_add := fun c x y => Quotient.inductionOn₂ x y (fun p q =>
    freePC_eq_of_eval_eq (Poly.smul c (Poly.add p q)) (Poly.add (Poly.smul c p) (Poly.smul c q)) (fun A env => by
      simp only [Poly.eval_smul, Poly.eval_add, A.smul_add]))
  add_smul := fun c d x => Quotient.inductionOn x (fun p =>
    freePC_eq_of_eval_eq (Poly.smul (CharZeroField.add c d) p) (Poly.add (Poly.smul c p) (Poly.smul d p)) (fun A env => by
      simp only [Poly.eval_smul, Poly.eval_add, A.add_smul]))
  mul_smul := fun c d x => Quotient.inductionOn x (fun p =>
    freePC_eq_of_eval_eq (Poly.smul (CharZeroField.mul c d) p) (Poly.smul c (Poly.smul d p)) (fun A env => by
      simp only [Poly.eval_smul, A.mul_smul]))
  one_smul := fun x => Quotient.inductionOn x (fun p =>
    freePC_eq_of_eval_eq (Poly.smul one p) p (fun A env => by
      simp only [Poly.eval_smul, A.one_smul]))
  mul_add := fun x y z => Quotient.inductionOn₃ x y z (fun p q r =>
    freePC_eq_of_eval_eq (Poly.mul p (Poly.add q r)) (Poly.add (Poly.mul p q) (Poly.mul p r)) (fun A env => by
      simp only [Poly.eval_mul, Poly.eval_add, A.mul_add]))
  add_mul := fun x y z => Quotient.inductionOn₃ x y z (fun p q r =>
    freePC_eq_of_eval_eq (Poly.mul (Poly.add p q) r) (Poly.add (Poly.mul p r) (Poly.mul q r)) (fun A env => by
      simp only [Poly.eval_mul, Poly.eval_add, A.add_mul]))
  smul_mul := fun c x y => Quotient.inductionOn₂ x y (fun p q =>
    freePC_eq_of_eval_eq (Poly.mul (Poly.smul c p) q) (Poly.smul c (Poly.mul p q)) (fun A env => by
      simp only [Poly.eval_mul, Poly.eval_smul, A.smul_mul]))
  mul_smul_right := fun c x y => Quotient.inductionOn₂ x y (fun p q =>
    freePC_eq_of_eval_eq (Poly.mul p (Poly.smul c q)) (Poly.smul c (Poly.mul p q)) (fun A env => by
      simp only [Poly.eval_mul, Poly.eval_smul, A.mul_smul_right]))

theorem freePC_mk_eq_iff (p q : Poly F) : freePC_mk p = freePC_mk q ↔ pcRel p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem eval_FreePC_mk (σ : Nat → Poly F) (p : Poly F) :
    Poly.eval (FreePC F) (fun i => freePC_mk (σ i)) p = freePC_mk (Poly.subst σ p) := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    have hm : m.eval (FreePC F) (fun i => freePC_mk (σ i)) = freePC_mk (Poly.substMono σ m) := by
      induction m with
      | var i => rfl
      | mul l r ihl ihr =>
        simp only [Mono.eval, Poly.substMono, ihl, ihr]
        rfl
    simp only [Poly.eval, Poly.subst, hm, ih]
    rfl

theorem eval_FreePC_universal (p : Poly F) :
    Poly.eval (FreePC F) (fun i => freePC_mk [(one, Mono.var i)]) p = freePC_mk p := by
  rw [eval_FreePC_mk]
  apply freePC_eq_of_eval_eq
  intro A env
  rw [Poly.eval_subst]
  congr 1
  funext i
  simp only [Poly.eval, Mono.eval, A.one_smul, Poly.alg_add_zero]

theorem FreePC_is_power_commutative : IsPowerCommutative (FreePC F) := by
  intro T1 T2
  rw [← satisfies_pcPoly_iff]
  intro env
  have h0 : ∃ p : Poly F, env 0 = freePC_mk p := Quotient.inductionOn (env 0) (fun p => ⟨p, rfl⟩)
  rcases h0 with ⟨p, hp⟩
  have hev : Poly.eval (FreePC F) env (pcPoly T1 T2) =
             Poly.eval (FreePC F) (fun _ => env 0) (pcPoly T1 T2) := by
    simp only [pcPoly, Poly.eval, Mono.eval]
    rw [Tree1.eval_toMono (FreePC F) env T1, Tree1.eval_toMono (FreePC F) env T2,
        Tree1.eval_toMono (FreePC F) (fun _ => env 0) T1, Tree1.eval_toMono (FreePC F) (fun _ => env 0) T2]
  rw [hev, hp, eval_FreePC_mk]
  change freePC_mk (Poly.subst (fun _ => p) (pcPoly T1 T2)) = freePC_mk []
  rw [freePC_mk_eq_iff]
  unfold pcRel
  have hpc : InTIdeal (G_PC (F := F)) (Poly.subst (fun _ => p) (pcPoly T1 T2)) :=
    InTIdeal.subst _ _ (InTIdeal.gen _ ⟨T1, T2, rfl⟩)
  apply InTIdeal.eval_congr _ _ _ hpc
  intro A envA
  rw [Poly.eval_add, Poly.eval_neg, Poly.eval]
  have hneg0 : A.neg A.zero = A.zero := by
    have h : A.add A.zero (A.neg A.zero) = A.add A.zero A.zero := by
      rw [Poly.alg_add_neg, A.zero_add]
    exact Poly.alg_add_left_cancel A h
  rw [hneg0, Poly.alg_add_zero]

theorem inTIdeal_of_satisfies_FreePC {f : Poly F} (hf : satisfies (FreePC F) f) :
    InTIdeal (G_PC (F := F)) f := by
  have h0 := hf (fun i => freePC_mk [(one, Mono.var i)])
  rw [eval_FreePC_universal] at h0
  have hrel : pcRel f [] := (freePC_mk_eq_iff f []).mp h0
  apply InTIdeal.eval_congr _ _ _ hrel
  intro A env
  rw [Poly.eval_add, Poly.eval_neg, Poly.eval]
  have hneg0 : A.neg A.zero = A.zero := by
    have h : A.add A.zero (A.neg A.zero) = A.add A.zero A.zero := by
      rw [Poly.alg_add_neg, A.zero_add]
    exact Poly.alg_add_left_cancel A h
  rw [hneg0, Poly.alg_add_zero]

def listMaxDeg : List (Poly F) → Nat
  | [] => 0
  | p :: rest => Nat.max p.deg (listMaxDeg rest)

omit [CharZeroField F] in
theorem deg_le_listMaxDeg {p : Poly F} {L : List (Poly F)} (h : p ∈ L) :
    p.deg ≤ listMaxDeg L := by
  induction L with
  | nil => cases h
  | cons hd tl ih =>
    simp only [listMaxDeg]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

/-- **Main Theorem (Negative Resolution of Dniester Notebook Problem 1.27, A. T. Gainov):**
Over any field `F` of characteristic `0`, the variety of power-commutative `F`-algebras
cannot be defined by any finite set of polynomial identities. -/
theorem dniester_1_27_disproved (F : Type u) [CharZeroField F] :
    ¬ ∃ (basis : List (Poly F)),
        ∀ (A : Alg.{u, u} F), (∀ f ∈ basis, satisfies A f) ↔ IsPowerCommutative A := by
  rintro ⟨basis, hbasis⟩
  -- Every identity in `basis` holds in `FreePC F`, hence lies in `InTIdeal G_PC`.
  have hfree : ∀ f ∈ basis, satisfies (FreePC F) f :=
    (hbasis (FreePC F)).mpr FreePC_is_power_commutative
  let M : Nat := listMaxDeg basis
  let n : Nat := M + 2
  have hn2 : 2 ≤ n := by omega
  have hAn_G : ∀ g, G_PC_upto (F := F) (2 * n) g → satisfies (An F n) g := by
    rintro g ⟨T1, T2, hdeg, rfl⟩
    rw [satisfies_pcPoly_iff]
    exact An_power_comm_upto n (by omega) T1 T2 hdeg
  have hAn_basis : ∀ f ∈ basis, satisfies (An F n) f := by
    intro f hf
    have hin : InTIdeal (G_PC (F := F)) f := inTIdeal_of_satisfies_FreePC (hfree f hf)
    have htr : InTIdeal (G_PC_upto (F := F) (2 * n)) (Poly.truncLe (2 * n) f) :=
      inTIdeal_G_PC_trunc (2 * n) hin
    have hdeg : f.deg ≤ 2 * n := by
      have hm := deg_le_listMaxDeg hf
      omega
    rw [Poly.truncLe_of_deg_le (2 * n) f hdeg] at htr
    exact inTIdeal_sound (An F n) hAn_G htr
  have hAn_pc : IsPowerCommutative (An F n) := (hbasis (An F n)).mp hAn_basis
  obtain ⟨a, hne⟩ := An_not_power_comm (F := F) n hn2
  exact hne (hAn_pc (Tree1.comb n) (Tree1.comb (n + 1)) a)

end PolynomialIdentities

#print axioms dniester_1_27_disproved

end Dniester127

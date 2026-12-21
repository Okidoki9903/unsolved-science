/-
  Resolution of Open Problem 17 from Basheer, Ahmad, and Ali (2022):
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems 3(2), pp. 37-42 (2022), DOI: 10.54216/jnfs.030204.

  Open Problem 17:
  "How can we find algebraic/transcendental elements in the n-cyclic refined neutrosophic ring?"

  Complete self-contained formalization in pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

set_option autoImplicit false

universe u v w

namespace NeutrosophicAlgebraic

/-! ## Part 1: Commutative Rings, Fields, Homomorphisms, Sums, and Frobenius -/

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

class Field (F : Type u) extends CRing F where
  inv : F → F
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

namespace CRing

variable {R : Type u} [CRing R]

def sub (a b : R) : R := CRing.add a (CRing.neg b)

theorem add_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem add_neg_cancel (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.neg_add_cancel]

theorem mul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 := congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.neg_add_cancel, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CRing.add a c = CRing.add b c) : a = b := by
  rw [CRing.add_comm a c, CRing.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : CRing.neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_zero : CRing.neg (CRing.zero : R) = CRing.zero :=
  neg_eq_of_add_eq_zero (CRing.zero_add CRing.zero)

theorem neg_neg (a : R) : CRing.neg (CRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CRing.neg_add_cancel a)

theorem neg_add (a b : R) :
    CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    CRing.add (CRing.add a b) (CRing.add (CRing.neg a) (CRing.neg b))
        = CRing.add (CRing.add a (CRing.neg a)) (CRing.add b (CRing.neg b)) := by
            rw [CRing.add_assoc, ← CRing.add_assoc b, CRing.add_comm b (CRing.neg a),
                CRing.add_assoc (CRing.neg a), ← CRing.add_assoc]
    _ = CRing.zero := by rw [add_neg_cancel, add_neg_cancel, CRing.zero_add]

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  apply add_left_cancel (a := CRing.mul CRing.zero a)
  rw [← right_distrib, CRing.zero_add, add_zero]

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  rw [CRing.mul_comm, zero_mul]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_neg_cancel, zero_mul]

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, neg_mul, CRing.mul_comm]

theorem neg_mul_neg (a b : R) : CRing.mul (CRing.neg a) (CRing.neg b) = CRing.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : sub a a = CRing.zero := add_neg_cancel a

theorem sub_zero (a : R) : sub a CRing.zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub CRing.zero a = CRing.neg a := by
  unfold sub; rw [CRing.zero_add]

theorem sub_eq_zero {a b : R} : sub a b = CRing.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => CRing.add x b) h
    simp only [sub, CRing.add_assoc, CRing.neg_add_cancel, add_zero, CRing.zero_add] at h1
    exact h1
  · intro h; rw [h, sub_self]

theorem add_sub_cancel (a b : R) : sub (CRing.add a b) b = a := by
  unfold sub; rw [CRing.add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : R) : CRing.add (sub a b) b = a := by
  unfold sub; rw [CRing.add_assoc, CRing.neg_add_cancel, add_zero]

theorem sub_mul (a b c : R) :
    CRing.mul (sub a b) c = sub (CRing.mul a c) (CRing.mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem mul_sub (a b c : R) :
    CRing.mul a (sub b c) = sub (CRing.mul a b) (CRing.mul a c) := by
  unfold sub; rw [CRing.left_distrib, mul_neg]

def npow (a : R) : Nat → R
  | 0 => CRing.one
  | k + 1 => CRing.mul (npow a k) a

theorem npow_zero (a : R) : npow a 0 = CRing.one := rfl
theorem npow_succ (a : R) (k : Nat) : npow a (k + 1) = CRing.mul (npow a k) a := rfl
theorem npow_one (a : R) : npow a 1 = a := by simp [npow, CRing.one_mul]

theorem npow_add (a : R) (m n : Nat) : npow a (m + n) = CRing.mul (npow a m) (npow a n) := by
  induction n with
  | zero => simp [npow, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, npow_succ, ih, npow_succ, CRing.mul_assoc]

theorem npow_mul (a : R) (m n : Nat) : npow a (m * n) = npow (npow a m) n := by
  induction n with
  | zero => simp [npow]
  | succ k ih =>
    rw [Nat.mul_succ, npow_add, ih, npow_succ]

theorem mul_npow (a b : R) (k : Nat) :
    npow (CRing.mul a b) k = CRing.mul (npow a k) (npow b k) := by
  induction k with
  | zero => simp [npow, CRing.one_mul]
  | succ k ih =>
    rw [npow_succ, ih, npow_succ, npow_succ]
    calc
      CRing.mul (CRing.mul (npow a k) (npow b k)) (CRing.mul a b)
          = CRing.mul (CRing.mul (npow a k) a) (CRing.mul (npow b k) b) := by
              rw [CRing.mul_assoc, ← CRing.mul_assoc (npow b k), CRing.mul_comm (npow b k) a,
                  CRing.mul_assoc a, ← CRing.mul_assoc]

theorem one_npow (k : Nat) : npow (CRing.one : R) k = CRing.one := by
  induction k with
  | zero => rfl
  | succ k ih => rw [npow_succ, ih, CRing.one_mul]

theorem zero_npow {k : Nat} (hk : 0 < k) : npow (CRing.zero : R) k = CRing.zero := by
  cases k with
  | zero => cases hk
  | succ m => rw [npow_succ, mul_zero]

def natCast : Nat → R
  | 0 => CRing.zero
  | n + 1 => CRing.add (natCast n) CRing.one

theorem natCast_zero : (natCast 0 : R) = CRing.zero := rfl
theorem natCast_one : (natCast 1 : R) = CRing.one := by simp [natCast, CRing.zero_add]

theorem natCast_add (m n : Nat) :
    (natCast (m + n) : R) = CRing.add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ k ih => rw [Nat.add_succ, natCast, ih, natCast, CRing.add_assoc]

theorem natCast_mul (m n : Nat) :
    (natCast (m * n) : R) = CRing.mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, CRing.left_distrib, mul_one]

/-- Finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => CRing.zero
  | n + 1, f => CRing.add (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                          (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih, CRing.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h _), h]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CRing.add (f i) (g i)) = CRing.add (finSum f) (finSum g) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    calc
      CRing.add (CRing.add (finSum fun i : Fin k => f ⟨i.val, _⟩)
                           (finSum fun i : Fin k => g ⟨i.val, _⟩))
                (CRing.add (f ⟨k, _⟩) (g ⟨k, _⟩))
          = CRing.add (CRing.add (finSum fun i : Fin k => f ⟨i.val, _⟩) (f ⟨k, _⟩))
                      (CRing.add (finSum fun i : Fin k => g ⟨i.val, _⟩) (g ⟨k, _⟩)) := by
              rw [CRing.add_assoc, ← CRing.add_assoc (finSum fun i : Fin k => g ⟨i.val, _⟩),
                  CRing.add_comm (finSum fun i : Fin k => g ⟨i.val, _⟩) (f ⟨k, _⟩),
                  CRing.add_assoc (f ⟨k, _⟩), ← CRing.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => CRing.neg (f i)) = CRing.neg (finSum f) := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ k ih => simp only [finSum]; rw [ih, neg_add]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => CRing.mul c (f i)) = CRing.mul c (finSum f) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih => simp only [finSum]; rw [ih, CRing.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => CRing.mul (f i) c) = CRing.mul (finSum f) c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ k ih => simp only [finSum]; rw [ih, right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_const {n : Nat} (c : R) :
    finSum (fun _ : Fin n => c) = CRing.mul (natCast n) c := by
  induction n with
  | zero => simp [finSum, natCast, zero_mul]
  | succ k ih =>
    simp only [finSum, natCast]
    rw [ih, right_distrib, CRing.one_mul]

theorem finSum_single {n : Nat} (j : Fin n) (f : Fin n → R)
    (h : ∀ i : Fin n, i ≠ j → f i = CRing.zero) :
    finSum f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases hj : j.val = k
    · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      subst hjk
      have hprev : finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = CRing.zero := by
        rw [← finSum_zero k]
        apply finSum_congr
        intro i
        apply h
        intro heq
        have := congrArg Fin.val heq
        exact Nat.ne_of_lt i.isLt this
      rw [hprev, CRing.zero_add]
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = CRing.zero := by
        apply h
        intro heq
        exact hj (congrArg Fin.val heq).symm
      rw [hlast, add_zero]
      exact ih ⟨j.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => by
        apply h
        intro heq
        apply hi
        exact Fin.ext (congrArg Fin.val heq : i.val = j.val))

theorem finSum_succ_first {n : Nat} (f : Fin (n + 1) → R) :
    finSum f = CRing.add (f ⟨0, Nat.zero_lt_succ n⟩)
                         (finSum (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add, add_zero]
  | succ k ih =>
    change CRing.add (finSum (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) = _
    rw [ih (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), CRing.add_assoc]
    rfl

/-- Reindexing a finite sum along a bijection `Fin n → Fin n`. -/
theorem finSum_bijection {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → R) :
    finSum (fun i => f (σ i)) = finSum f := by
  have hterm : ∀ i : Fin n,
      f (σ i) = finSum (fun j : Fin n => if σ i = j then f j else CRing.zero) := by
    intro i
    symm
    rw [finSum_single (σ i) (fun j => if σ i = j then f j else CRing.zero)]
    · simp
    · intro j hj; simp [Ne.symm hj]
  calc
    finSum (fun i => f (σ i))
        = finSum (fun i => finSum (fun j => if σ i = j then f j else CRing.zero)) :=
            finSum_congr hterm
    _ = finSum (fun j => finSum (fun i => if σ i = j then f j else CRing.zero)) :=
            finSum_comm _
    _ = finSum f := by
            apply finSum_congr
            intro j
            rw [finSum_single (τ j)]
            · simp [hστ j]
            · intro i hi
              have hne : σ i ≠ j := by
                intro heq; apply hi; rw [← hτσ i, heq]
              simp [hne]

theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin a → R) :
    finSum f = finSum (fun i : Fin b => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Splitting a finite sum over `Fin (q * m)` into nested sums over `Fin m` and `Fin q`. -/
theorem finSum_mul_split {q m : Nat} (f : Fin (q * m) → R) :
    finSum f =
    finSum (fun r : Fin m =>
      finSum (fun j : Fin q =>
        f ⟨r.val + j.val * m, by
          have hj : j.val + 1 ≤ q := j.isLt
          have h1 : r.val + j.val * m < m + j.val * m := Nat.add_lt_add_right r.isLt _
          have h2 : m + j.val * m = (j.val + 1) * m := by
            rw [Nat.succ_mul, Nat.add_comm]
          have h3 : (j.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m hj
          exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩)) := by
  induction q with
  | zero =>
    rw [finSum_cast (Nat.zero_mul m)]
    simp [finSum, finSum_zero]
  | succ q ih =>
    have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → R),
        finSum g = CRing.add
          (finSum (fun i : Fin a => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
          (finSum (fun r : Fin b => g ⟨a + r.val, Nat.add_lt_add_left r.isLt a⟩)) := by
      intro a b
      induction b with
      | zero =>
        intro g
        simp [finSum, add_zero]
      | succ b ihb =>
        intro g
        change CRing.add (finSum (fun i : Fin (a + b) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (g ⟨a + b, Nat.lt_succ_self (a + b)⟩) = _
        rw [ihb (fun i : Fin (a + b) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), CRing.add_assoc]
        rfl
    rw [finSum_cast (Nat.succ_mul q m), hsplit (q * m) m]
    rw [ih]
    rw [← finSum_add]
    apply finSum_congr
    intro r
    simp only [finSum]
    apply congrArg (CRing.add _)
    congr 1
    exact Fin.ext (Nat.add_comm (q * m) r.val)

end CRing

namespace Field

variable {F : Type u} [Field F]

theorem inv_mul_cancel {a : F} (ha : a ≠ CRing.zero) :
    CRing.mul (Field.inv a) a = CRing.one := by
  rw [CRing.mul_comm, Field.mul_inv_cancel a ha]

theorem eq_zero_of_mul_eq_zero {a b : F} (h : CRing.mul a b = CRing.zero) :
    a = CRing.zero ∨ b = CRing.zero := by
  by_cases ha : a = CRing.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (CRing.mul (Field.inv a)) h
    rw [← CRing.mul_assoc, inv_mul_cancel ha, CRing.one_mul, CRing.mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ CRing.zero) (hb : b ≠ CRing.zero) :
    CRing.mul a b ≠ CRing.zero := by
  intro h
  rcases eq_zero_of_mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem inv_ne_zero {a : F} (ha : a ≠ CRing.zero) : Field.inv a ≠ CRing.zero := by
  intro h
  have h1 := Field.mul_inv_cancel a ha
  rw [h, CRing.mul_zero] at h1
  exact Field.one_ne_zero h1.symm

end Field

structure RingHom (A : Type u) (B : Type v) [CRing A] [CRing B] where
  toFun : A → B
  map_zero : toFun CRing.zero = CRing.zero
  map_one : toFun CRing.one = CRing.one
  map_add : ∀ a b, toFun (CRing.add a b) = CRing.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (CRing.mul a b) = CRing.mul (toFun a) (toFun b)

namespace RingHom

def id (A : Type u) [CRing A] : RingHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def comp {A : Type u} {B : Type v} {C : Type w} [CRing A] [CRing B] [CRing C]
    (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

variable {A : Type u} {B : Type v} [CRing A] [CRing B] (f : RingHom A B)

theorem map_neg (a : A) : f.toFun (CRing.neg a) = CRing.neg (f.toFun a) := by
  symm
  apply CRing.neg_eq_of_add_eq_zero
  rw [← f.map_add, CRing.add_neg_cancel, f.map_zero]

theorem map_sub (a b : A) : f.toFun (CRing.sub a b) = CRing.sub (f.toFun a) (f.toFun b) := by
  unfold CRing.sub; rw [f.map_add, f.map_neg]

theorem map_npow (a : A) (k : Nat) : f.toFun (CRing.npow a k) = CRing.npow (f.toFun a) k := by
  induction k with
  | zero => exact f.map_one
  | succ k ih => rw [CRing.npow_succ, f.map_mul, ih, CRing.npow_succ]

theorem map_natCast (n : Nat) : f.toFun (CRing.natCast n) = CRing.natCast n := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => rw [CRing.natCast, f.map_add, ih, f.map_one, CRing.natCast]

theorem map_finSum {n : Nat} (g : Fin n → A) :
    f.toFun (CRing.finSum g) = CRing.finSum (fun i => f.toFun (g i)) := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih =>
    simp only [CRing.finSum]
    rw [f.map_add, ih]

theorem injective_of_field {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {a b : K} (h : ι.toFun a = ι.toFun b) : a = b := by
  apply Classical.byContradiction
  intro hne
  have hsub : CRing.sub a b ≠ CRing.zero := fun hs => hne (CRing.sub_eq_zero.mp hs)
  have h0 : ι.toFun (CRing.sub a b) = CRing.zero := by
    rw [ι.map_sub, h, CRing.sub_self]
  have h1 : (CRing.one : F) = CRing.zero := by
    calc
      CRing.one = ι.toFun CRing.one := ι.map_one.symm
      _ = ι.toFun (CRing.mul (CRing.sub a b) (Field.inv (CRing.sub a b))) := by
            rw [Field.mul_inv_cancel _ hsub]
      _ = CRing.mul (ι.toFun (CRing.sub a b)) (ι.toFun (Field.inv (CRing.sub a b))) :=
            ι.map_mul _ _
      _ = CRing.zero := by rw [h0, CRing.zero_mul]
  exact Field.one_ne_zero h1

theorem map_ne_zero_of_field {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {a : K} (ha : a ≠ CRing.zero) : ι.toFun a ≠ CRing.zero := by
  intro h
  apply ha
  apply injective_of_field ι
  rw [h, ι.map_zero]

end RingHom

/-! ### Binomial Theorem and Frobenius Endomorphism in Prime Characteristic -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => cases hb | succ _ => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => cases hb
        | succ b =>
          simp only [binom]
          rw [iha b (Nat.lt_of_succ_lt_succ hb), iha (b + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ hb))]
    simp only [binom, ih, hgt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => cases h | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => cases h
    | succ k =>
      simp only [binom]
      rw [ih (Nat.lt_of_succ_lt_succ h), ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h))]

theorem mul_binom_eq (n k : Nat) : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binom m 1 = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp [binom, ihm, Nat.add_comm]
      simp only [binom, h1]
      omega
    | succ k =>
      have hstep : binom (n + 2) (k + 2) = binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
      rw [hstep, Nat.mul_add, ih (k + 1)]
      have h2 : (k + 2) * binom (n + 1) (k + 1) =
                (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        rw [Nat.succ_mul]
      rw [h2, ih k]
      have h3 : (n + 1) * binom n k + binom (n + 1) (k + 1) + (n + 1) * binom n (k + 1)
              = (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
        rw [Nat.mul_add]
        omega
      rw [h3]
      change (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) =
             (n + 2) * binom (n + 1) (k + 1)
      rw [← Nat.succ_mul]

theorem gcd_eq_one_of_prime {p a : Nat} (hp : IsPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 _ hd with h1 | h2
  · exact h1
  · exfalso
    have hle : Nat.gcd a p ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a p)
    omega

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd a p = 1 := by
      rcases hp.2 (Nat.gcd a p) (Nat.gcd_dvd_right a p) with h1 | h2
      · exact h1
      · exfalso; exact ha (h2 ▸ Nat.gcd_dvd_left a p)
    exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hgcd)) h

theorem prime_dvd_binom {p i : Nat} (hp : IsPrime p) (hi0 : 0 < i) (hip : i < p) :
    p ∣ binom p i := by
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ p' =>
    cases i with
    | zero => cases hi0
    | succ i' =>
      have hmul := mul_binom_eq p' i'
      have hdvd : (p' + 1) ∣ (i' + 1) * binom (p' + 1) (i' + 1) := by
        rw [hmul]
        exact Nat.dvd_mul_right (p' + 1) (binom p' i')
      rcases prime_dvd_mul hp hdvd with h1 | h2
      · exfalso
        have hle : p' + 1 ≤ i' + 1 := Nat.le_of_dvd (Nat.succ_pos i') h1
        omega
      · exact h2

theorem binom_add_pow {R : Type u} [CRing R] (a b : R) (k : Nat) :
    CRing.npow (CRing.add a b) k =
    CRing.finSum (fun i : Fin (k + 1) =>
      CRing.mul (CRing.natCast (binom k i.val))
                (CRing.mul (CRing.npow a i.val) (CRing.npow b (k - i.val)))) := by
  induction k with
  | zero =>
    simp [CRing.npow, CRing.finSum, binom, CRing.natCast_one, CRing.zero_add, CRing.one_mul]
  | succ k ih =>
    rw [CRing.npow_succ, ih, CRing.left_distrib, ← CRing.finSum_mul_right, ← CRing.finSum_mul_right]
    -- First sum: multiply each term by a; second sum: multiply each term by b
    have hA : CRing.finSum (fun i : Fin (k + 1) =>
        CRing.mul (CRing.mul (CRing.natCast (binom k i.val))
                  (CRing.mul (CRing.npow a i.val) (CRing.npow b (k - i.val)))) a) =
        CRing.finSum (fun i : Fin (k + 1) =>
          CRing.mul (CRing.natCast (binom k i.val))
                    (CRing.mul (CRing.npow a (i.val + 1)) (CRing.npow b (k - i.val)))) := by
      apply CRing.finSum_congr; intro i
      rw [CRing.npow_succ]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_comm (CRing.npow b (k - i.val)) a,
          ← CRing.mul_assoc (CRing.npow a i.val)]
    have hB : CRing.finSum (fun i : Fin (k + 1) =>
        CRing.mul (CRing.mul (CRing.natCast (binom k i.val))
                  (CRing.mul (CRing.npow a i.val) (CRing.npow b (k - i.val)))) b) =
        CRing.finSum (fun i : Fin (k + 1) =>
          CRing.mul (CRing.natCast (binom k i.val))
                    (CRing.mul (CRing.npow a i.val) (CRing.npow b (k + 1 - i.val)))) := by
      apply CRing.finSum_congr; intro i
      have hsub : k + 1 - i.val = (k - i.val) + 1 := by omega
      rw [hsub, CRing.npow_succ, CRing.mul_assoc, CRing.mul_assoc]
    rw [hA, hB]
    have hR : CRing.finSum (fun i : Fin (k + 2) =>
        CRing.mul (CRing.natCast (binom (k + 1) i.val))
                  (CRing.mul (CRing.npow a i.val) (CRing.npow b (k + 1 - i.val)))) =
        CRing.add
          (CRing.mul (CRing.natCast (binom (k + 1) 0))
                     (CRing.mul (CRing.npow a 0) (CRing.npow b (k + 1 - 0))))
          (CRing.add
            (CRing.finSum (fun i : Fin k =>
              CRing.mul (CRing.natCast (binom (k + 1) (i.val + 1)))
                        (CRing.mul (CRing.npow a (i.val + 1)) (CRing.npow b (k + 1 - (i.val + 1))))))
            (CRing.mul (CRing.natCast (binom (k + 1) (k + 1)))
                       (CRing.mul (CRing.npow a (k + 1)) (CRing.npow b (k + 1 - (k + 1)))))) := by
      rw [CRing.finSum_succ_first]
      rfl
    have hBsplit : CRing.finSum (fun i : Fin (k + 1) =>
        CRing.mul (CRing.natCast (binom k i.val))
                  (CRing.mul (CRing.npow a i.val) (CRing.npow b (k + 1 - i.val)))) =
        CRing.add
          (CRing.mul (CRing.natCast (binom k 0))
                     (CRing.mul (CRing.npow a 0) (CRing.npow b (k + 1 - 0))))
          (CRing.finSum (fun i : Fin k =>
            CRing.mul (CRing.natCast (binom k (i.val + 1)))
                      (CRing.mul (CRing.npow a (i.val + 1)) (CRing.npow b (k + 1 - (i.val + 1)))))) :=
      CRing.finSum_succ_first _
    have hAsplit : CRing.finSum (fun i : Fin (k + 1) =>
        CRing.mul (CRing.natCast (binom k i.val))
                  (CRing.mul (CRing.npow a (i.val + 1)) (CRing.npow b (k - i.val)))) =
        CRing.add
          (CRing.finSum (fun i : Fin k =>
            CRing.mul (CRing.natCast (binom k i.val))
                      (CRing.mul (CRing.npow a (i.val + 1)) (CRing.npow b (k - i.val)))))
          (CRing.mul (CRing.natCast (binom k k))
                     (CRing.mul (CRing.npow a (k + 1)) (CRing.npow b (k - k)))) := rfl
    rw [hR, hBsplit, hAsplit]
    -- Rearrange (SA + lastA) + (firstB + SB) = firstB + ((SA + SB) + lastA)
    have hrearr : ∀ (x y z w : R),
        CRing.add (CRing.add x y) (CRing.add z w) =
        CRing.add z (CRing.add (CRing.add x w) y) := by
      intro x y z w
      rw [CRing.add_comm (CRing.add x y) (CRing.add z w), CRing.add_assoc,
          CRing.add_comm w (CRing.add x y), CRing.add_assoc x y w, CRing.add_comm y w,
          ← CRing.add_assoc x w y]
    rw [hrearr, ← CRing.finSum_add]
    have h0 : CRing.mul (CRing.natCast (binom k 0))
                (CRing.mul (CRing.npow a 0) (CRing.npow b (k + 1 - 0))) =
              CRing.mul (CRing.natCast (binom (k + 1) 0))
                (CRing.mul (CRing.npow a 0) (CRing.npow b (k + 1 - 0))) := by
      simp [binom]
    rw [h0]
    apply congrArg (CRing.add _)
    have hlast : CRing.mul (CRing.natCast (binom k k))
                   (CRing.mul (CRing.npow a (k + 1)) (CRing.npow b (k - k))) =
                 CRing.mul (CRing.natCast (binom (k + 1) (k + 1)))
                   (CRing.mul (CRing.npow a (k + 1)) (CRing.npow b (k + 1 - (k + 1)))) := by
      simp [binom_self]
    rw [hlast]
    apply congrArg (fun x => CRing.add x _)
    apply CRing.finSum_congr
    intro i
    have hsub1 : k + 1 - (i.val + 1) = k - i.val := by omega
    rw [hsub1]
    simp only [binom]
    rw [CRing.natCast_add, CRing.right_distrib]

theorem frobenius_add {R : Type u} [CRing R] {p : Nat} (hp : IsPrime p)
    (hchar : (CRing.natCast p : R) = CRing.zero) (a b : R) :
    CRing.npow (CRing.add a b) p = CRing.add (CRing.npow a p) (CRing.npow b p) := by
  rw [binom_add_pow]
  cases p with
  | zero => exact absurd hp.1 (by omega)
  | succ p' =>
    rw [CRing.finSum_succ_first]
    simp only [CRing.finSum]
    have hmid : CRing.finSum (fun i : Fin p' =>
        CRing.mul (CRing.natCast (binom (p' + 1) (i.val + 1)))
          (CRing.mul (CRing.npow a (i.val + 1)) (CRing.npow b (p' + 1 - (i.val + 1))))) =
        CRing.zero := by
      rw [← CRing.finSum_zero p']
      apply CRing.finSum_congr
      intro i
      have hdvd : (p' + 1) ∣ binom (p' + 1) (i.val + 1) :=
        prime_dvd_binom hp (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, CRing.natCast_mul, hchar, CRing.zero_mul, CRing.zero_mul]
    rw [hmid, CRing.zero_add]
    have h0 : CRing.mul (CRing.natCast (binom (p' + 1) 0))
                (CRing.mul (CRing.npow a 0) (CRing.npow b (p' + 1 - 0))) =
              CRing.npow b (p' + 1) := by
      simp [binom, CRing.natCast_one, CRing.npow_zero, CRing.one_mul]
    have hl : CRing.mul (CRing.natCast (binom (p' + 1) (p' + 1)))
                (CRing.mul (CRing.npow a (p' + 1)) (CRing.npow b (p' + 1 - (p' + 1)))) =
              CRing.npow a (p' + 1) := by
      simp [binom_self, CRing.natCast_one, CRing.npow_zero, CRing.one_mul, CRing.mul_one]
    rw [h0, hl, CRing.add_comm]

theorem frobenius_pow_add {R : Type u} [CRing R] {p : Nat} (hp : IsPrime p)
    (hchar : (CRing.natCast p : R) = CRing.zero) (e : Nat) (a b : R) :
    CRing.npow (CRing.add a b) (p ^ e) =
    CRing.add (CRing.npow a (p ^ e)) (CRing.npow b (p ^ e)) := by
  induction e with
  | zero => simp [CRing.npow_one]
  | succ e ih =>
    rw [Nat.pow_succ, CRing.npow_mul, ih, frobenius_add hp hchar,
        ← CRing.npow_mul, ← CRing.npow_mul]

theorem frobenius_pow_finSum {R : Type u} [CRing R] {p : Nat} (hp : IsPrime p)
    (hchar : (CRing.natCast p : R) = CRing.zero) (e : Nat) {n : Nat} (f : Fin n → R) :
    CRing.npow (CRing.finSum f) (p ^ e) =
    CRing.finSum (fun i => CRing.npow (f i) (p ^ e)) := by
  induction n with
  | zero =>
    simp only [CRing.finSum]
    have hpos : 0 < p ^ e := Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) hp.1)
    exact CRing.zero_npow hpos
  | succ k ih =>
    simp only [CRing.finSum]
    rw [frobenius_pow_add hp hchar, ih]

/-! ## Part 2: Univariate Polynomials over a Field and Irreducible Quotient Fields -/

section Polynomials

def polyEval {K : Type u} {A : Type v} [CRing K] [CRing A] (ι : RingHom K A) : List K → A → A
  | [], _ => CRing.zero
  | c :: cs, x => CRing.add (ι.toFun c) (CRing.mul x (polyEval ι cs x))

def NonzeroPoly {K : Type u} [CRing K] (p : List K) : Prop :=
  ∃ c, c ∈ p ∧ c ≠ CRing.zero

def IsAlgebraic {K : Type u} {A : Type v} [CRing K] [CRing A] (ι : RingHom K A) (x : A) : Prop :=
  ∃ p : List K, NonzeroPoly p ∧ polyEval ι p x = CRing.zero

def IsTranscendental {K : Type u} {A : Type v} [CRing K] [CRing A] (ι : RingHom K A) (x : A) : Prop :=
  ¬ IsAlgebraic ι x

def coeff {R : Type u} [CRing R] : List R → Nat → R
  | [], _ => CRing.zero
  | a :: _, 0 => a
  | _ :: as, i + 1 => coeff as i

theorem coeff_eq_zero_of_ge {R : Type u} [CRing R] (p : List R) {i : Nat} (hi : p.length ≤ i) :
    coeff p i = CRing.zero := by
  induction p generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih (Nat.le_of_succ_le_succ hi)

def polyAdd {R : Type u} [CRing R] : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => CRing.add a b :: polyAdd as bs

def polyNeg {R : Type u} [CRing R] : List R → List R
  | [] => []
  | a :: as => CRing.neg a :: polyNeg as

def polySub {R : Type u} [CRing R] (p q : List R) : List R :=
  polyAdd p (polyNeg q)

def polyScale {R : Type u} [CRing R] (c : R) : List R → List R
  | [] => []
  | a :: as => CRing.mul c a :: polyScale c as

def polyShift {R : Type u} [CRing R] : Nat → List R → List R
  | 0, p => p
  | k + 1, p => CRing.zero :: polyShift k p

def polyMul {R : Type u} [CRing R] : List R → List R → List R
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (CRing.zero :: polyMul as q)

def mapPoly {K : Type u} {F : Type v} [CRing K] [CRing F] (ι : RingHom K F) : List K → List F
  | [] => []
  | a :: as => ι.toFun a :: mapPoly ι as

theorem coeff_polyAdd {R : Type u} [CRing R] (p q : List R) (i : Nat) :
    coeff (polyAdd p q) i = CRing.add (coeff p i) (coeff q i) := by
  induction p generalizing q i with
  | nil => simp [polyAdd, coeff, CRing.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, coeff, CRing.add_zero]
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i => exact ih bs i

theorem coeff_polyNeg {R : Type u} [CRing R] (p : List R) (i : Nat) :
    coeff (polyNeg p) i = CRing.neg (coeff p i) := by
  induction p generalizing i with
  | nil => simp [polyNeg, coeff, CRing.neg_zero]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem coeff_polySub {R : Type u} [CRing R] (p q : List R) (i : Nat) :
    coeff (polySub p q) i = CRing.sub (coeff p i) (coeff q i) := by
  unfold polySub CRing.sub
  rw [coeff_polyAdd, coeff_polyNeg]

theorem coeff_polyScale {R : Type u} [CRing R] (c : R) (p : List R) (i : Nat) :
    coeff (polyScale c p) i = CRing.mul c (coeff p i) := by
  induction p generalizing i with
  | nil => simp [polyScale, coeff, CRing.mul_zero]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem coeff_polyShift {R : Type u} [CRing R] (k : Nat) (p : List R) (i : Nat) :
    coeff (polyShift k p) i = if i < k then CRing.zero else coeff p (i - k) := by
  induction k generalizing i with
  | zero => simp [polyShift]
  | succ k ih =>
    cases i with
    | zero => simp [polyShift, coeff]
    | succ i =>
      simp only [polyShift, coeff, ih]
      by_cases h : i < k
      · have h1 : i + 1 < k + 1 := Nat.succ_lt_succ h
        simp [h, h1]
      · have h1 : ¬ (i + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        have hsub : i + 1 - (k + 1) = i - k := by omega
        simp [h, h1, hsub]

theorem coeff_mapPoly {K : Type u} {F : Type v} [CRing K] [CRing F]
    (ι : RingHom K F) (p : List K) (i : Nat) :
    coeff (mapPoly ι p) i = ι.toFun (coeff p i) := by
  induction p generalizing i with
  | nil => simp [mapPoly, coeff, ι.map_zero]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem polyEval_polyAdd {K : Type u} {A : Type v} [CRing K] [CRing A]
    (ι : RingHom K A) (p q : List K) (x : A) :
    polyEval ι (polyAdd p q) x = CRing.add (polyEval ι p x) (polyEval ι q x) := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval, CRing.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyEval, CRing.add_zero]
    | cons b bs =>
      simp only [polyAdd, polyEval, ι.map_add, ih, CRing.left_distrib]
      rw [CRing.add_assoc, ← CRing.add_assoc (ι.toFun b), CRing.add_comm (ι.toFun b),
          CRing.add_assoc (CRing.mul x (polyEval ι as x)), ← CRing.add_assoc]

theorem polyEval_polyScale {K : Type u} {A : Type v} [CRing K] [CRing A]
    (ι : RingHom K A) (c : K) (p : List K) (x : A) :
    polyEval ι (polyScale c p) x = CRing.mul (ι.toFun c) (polyEval ι p x) := by
  induction p with
  | nil => simp [polyScale, polyEval, CRing.mul_zero]
  | cons a as ih =>
    simp only [polyScale, polyEval, ι.map_mul, ih, CRing.left_distrib]
    apply congrArg (CRing.add _)
    rw [← CRing.mul_assoc, CRing.mul_comm x (ι.toFun c), CRing.mul_assoc]

theorem polyEval_polyMul {K : Type u} {A : Type v} [CRing K] [CRing A]
    (ι : RingHom K A) (p q : List K) (x : A) :
    polyEval ι (polyMul p q) x = CRing.mul (polyEval ι p x) (polyEval ι q x) := by
  induction p with
  | nil => simp [polyMul, polyEval, CRing.zero_mul]
  | cons a as ih =>
    simp only [polyMul, polyEval, polyEval_polyAdd, polyEval_polyScale, ι.map_zero,
               CRing.zero_add, ih, CRing.right_distrib, CRing.mul_assoc]

theorem polyEval_mapPoly {K : Type u} {F : Type v} {A : Type w} [CRing K] [CRing F] [CRing A]
    (ι : RingHom K F) (ψ : RingHom F A) (p : List K) (x : A) :
    polyEval ψ (mapPoly ι p) x = polyEval (RingHom.comp ψ ι) p x := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [mapPoly, polyEval, RingHom.comp, ih]

theorem polyEval_comp {K : Type u} {A : Type v} {B : Type w} [CRing K] [CRing A] [CRing B]
    (ι : RingHom K A) (f : RingHom A B) (p : List K) (x : A) :
    f.toFun (polyEval ι p x) = polyEval (RingHom.comp f ι) p (f.toFun x) := by
  induction p with
  | nil => exact f.map_zero
  | cons a as ih =>
    simp only [polyEval, f.map_add, f.map_mul, ih, RingHom.comp]

theorem coeff_polyMul {R : Type u} [CRing R] (p q : List R) (k : Nat) :
    coeff (polyMul p q) k =
    CRing.finSum (fun i : Fin (k + 1) => CRing.mul (coeff p i.val) (coeff q (k - i.val))) := by
  induction p generalizing k with
  | nil =>
    simp only [polyMul, coeff]
    symm
    calc
      CRing.finSum (fun i : Fin (k + 1) => CRing.mul CRing.zero (coeff q (k - i.val)))
          = CRing.finSum (fun _ : Fin (k + 1) => (CRing.zero : R)) :=
            CRing.finSum_congr (fun i => CRing.zero_mul (coeff q (k - i.val)))
      _ = CRing.zero := CRing.finSum_zero (k + 1)
  | cons a as ih =>
    simp only [polyMul, coeff_polyAdd, coeff_polyScale]
    rw [CRing.finSum_succ_first]
    simp only [coeff, Nat.sub_zero]
    apply congrArg (CRing.add _)
    cases k with
    | zero =>
      simp [coeff, CRing.finSum]
    | succ k =>
      simp only [coeff]
      rw [ih k]
      apply CRing.finSum_congr
      intro i
      have hsub : k + 1 - (i.val + 1) = k - i.val := by omega
      rw [hsub]

theorem polyMul_comm_coeff {R : Type u} [CRing R] (p q : List R) (k : Nat) :
    coeff (polyMul p q) k = coeff (polyMul q p) k := by
  rw [coeff_polyMul, coeff_polyMul]
  let σ : Fin (k + 1) → Fin (k + 1) := fun i => ⟨k - i.val, by omega⟩
  have hinv : ∀ i : Fin (k + 1), σ (σ i) = i := fun i => Fin.ext (by dsimp [σ]; omega)
  rw [← CRing.finSum_bijection σ σ hinv hinv]
  apply CRing.finSum_congr
  intro i
  dsimp [σ]
  have hsub : k - (k - i.val) = i.val := by omega
  rw [hsub, CRing.mul_comm]

theorem polyMul_assoc_coeff {R : Type u} [CRing R] (p q r : List R) (k : Nat) :
    coeff (polyMul (polyMul p q) r) k = coeff (polyMul p (polyMul q r)) k := by
  -- Use finSum double sum over i + j + l = k
  induction p generalizing k with
  | nil => simp [polyMul, coeff]
  | cons a as ih =>
    simp only [polyMul, coeff_polyAdd, coeff_polyScale]
    have hmul_add : ∀ x y z : List R, ∀ m,
        coeff (polyMul (polyAdd x y) z) m =
        CRing.add (coeff (polyMul x z) m) (coeff (polyMul y z) m) := by
      intro x y z m
      rw [coeff_polyMul, coeff_polyMul, coeff_polyMul, ← CRing.finSum_add]
      apply CRing.finSum_congr; intro i
      rw [coeff_polyAdd, CRing.right_distrib]
    have hmul_scale : ∀ c (x z : List R) m,
        coeff (polyMul (polyScale c x) z) m = CRing.mul c (coeff (polyMul x z) m) := by
      intro c x z m
      rw [coeff_polyMul, coeff_polyMul, ← CRing.finSum_mul_left]
      apply CRing.finSum_congr; intro i
      rw [coeff_polyScale, CRing.mul_assoc]
    have hmul_zero_cons : ∀ (x z : List R) m,
        coeff (polyMul (CRing.zero :: x) z) m = coeff (CRing.zero :: polyMul x z) m := by
      intro x z m
      simp only [polyMul, coeff_polyAdd, coeff_polyScale, CRing.zero_mul, CRing.zero_add]
    rw [hmul_add, hmul_scale, hmul_zero_cons]
    cases k with
    | zero => simp [coeff, CRing.add_zero]
    | succ k =>
      simp only [coeff]
      rw [ih k]

theorem polyMul_left_distrib_coeff {R : Type u} [CRing R] (p q r : List R) (k : Nat) :
    coeff (polyMul p (polyAdd q r)) k =
    CRing.add (coeff (polyMul p q) k) (coeff (polyMul p r) k) := by
  rw [coeff_polyMul, coeff_polyMul, coeff_polyMul, ← CRing.finSum_add]
  apply CRing.finSum_congr; intro i
  rw [coeff_polyAdd, CRing.left_distrib]

theorem polyMul_one_coeff {R : Type u} [CRing R] (p : List R) (k : Nat) :
    coeff (polyMul [CRing.one] p) k = coeff p k := by
  simp only [polyMul, coeff_polyAdd, coeff_polyScale, CRing.one_mul]
  cases k with
  | zero => simp [coeff, CRing.add_zero]
  | succ _ => simp [coeff, CRing.add_zero]

/-! ### Trimmed Polynomials over a Field -/

open Classical in
noncomputable def trim {F : Type u} [Field F] : List F → List F
  | [] => []
  | a :: as =>
    match trim as with
    | [] => if a = CRing.zero then [] else [a]
    | bs => a :: bs

theorem coeff_trim {F : Type u} [Field F] (p : List F) (i : Nat) :
    coeff (trim p) i = coeff p i := by
  open Classical in
  induction p generalizing i with
  | nil => rfl
  | cons a as ih =>
    simp only [trim]
    cases h : trim as with
    | nil =>
      by_cases ha : a = CRing.zero
      · simp only [ha, ite_true]
        cases i with
        | zero => rfl
        | succ i =>
          have := ih i
          rw [h] at this
          exact this
      · simp only [ha, ite_false]
        cases i with
        | zero => rfl
        | succ i =>
          have := ih i
          rw [h] at this
          exact this
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i =>
        have := ih i
        rw [h] at this
        exact this

theorem trim_eq_nil_iff {F : Type u} [Field F] (p : List F) :
    trim p = [] ↔ ∀ i, coeff p i = CRing.zero := by
  open Classical in
  constructor
  · intro h i
    rw [← coeff_trim, h]; rfl
  · induction p with
    | nil => intro _; rfl
    | cons a as ih =>
      intro h
      have ha : a = CRing.zero := h 0
      have has : trim as = [] := ih (fun i => h (i + 1))
      simp [trim, has, ha]

theorem trim_eq_of_coeff {F : Type u} [Field F] {p q : List F}
    (h : ∀ i, coeff p i = coeff q i) : trim p = trim q := by
  open Classical in
  induction p generalizing q with
  | nil =>
    symm
    exact (trim_eq_nil_iff q).mpr (fun i => (h i).symm)
  | cons a as ih =>
    cases q with
    | nil =>
      exact (trim_eq_nil_iff (a :: as)).mpr h
    | cons b bs =>
      have hab : a = b := h 0
      have hbs : trim as = trim bs := ih (fun i => h (i + 1))
      simp only [trim, hbs, hab]

theorem trim_idempotent {F : Type u} [Field F] (p : List F) : trim (trim p) = trim p :=
  trim_eq_of_coeff (coeff_trim p)

theorem trim_ne_nil_iff_nonzero {F : Type u} [Field F] (p : List F) :
    trim p ≠ [] ↔ NonzeroPoly p := by
  open Classical in
  induction p with
  | nil =>
    constructor
    · intro h; exact absurd rfl h
    · rintro ⟨c, hc, _⟩; cases hc
  | cons a as ih =>
    simp only [trim]
    cases h : trim as with
    | nil =>
      by_cases ha : a = CRing.zero
      · simp only [ha, ite_true]
        constructor
        · intro hc; exact absurd rfl hc
        · rintro ⟨c, hc, hne⟩
          exfalso
          cases hc with
          | head => exact hne rfl
          | tail _ hmem =>
            exact (ih.mpr ⟨c, hmem, hne⟩) h
      · simp only [ha, ite_false]
        constructor
        · intro _; exact ⟨a, List.Mem.head as, ha⟩
        · intro _; exact List.cons_ne_nil _ _
    | cons b bs =>
      constructor
      · intro _
        have hne : trim as ≠ [] := by rw [h]; exact List.cons_ne_nil _ _
        rcases ih.mp hne with ⟨c, hmem, hc⟩
        exact ⟨c, List.Mem.tail a hmem, hc⟩
      · intro _; exact List.cons_ne_nil _ _

theorem coeff_trim_last_ne_zero {F : Type u} [Field F] (p : List F) (hp : trim p ≠ []) :
    coeff (trim p) ((trim p).length - 1) ≠ CRing.zero := by
  open Classical in
  induction p with
  | nil => exact absurd rfl hp
  | cons a as ih =>
    simp only [trim] at hp ⊢
    cases h : trim as with
    | nil =>
      rw [h] at hp
      by_cases ha : a = CRing.zero
      · simp [ha] at hp
      · simp [ha, coeff]
    | cons b bs =>
      have hne : trim as ≠ [] := by rw [h]; exact List.cons_ne_nil _ _
      have ih' := ih hne
      rw [h] at ih'
      simpa [coeff] using ih'

theorem trim_length_le {F : Type u} [Field F] (p : List F) : (trim p).length ≤ p.length := by
  open Classical in
  induction p with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [trim]
    cases h : trim as with
    | nil =>
      by_cases ha : a = CRing.zero
      · simp [ha]
      · simp [ha]
    | cons b bs =>
      rw [h] at ih
      simpa using Nat.succ_le_succ ih

theorem trim_length_le_of_coeff_zero {F : Type u} [Field F] (p : List F) (n : Nat)
    (h : ∀ i, n ≤ i → coeff p i = CRing.zero) : (trim p).length ≤ n := by
  apply Classical.byContradiction
  intro hlt
  have hgt : n < (trim p).length := Nat.lt_of_not_le hlt
  have hne : trim p ≠ [] := by
    intro heq; rw [heq] at hgt; exact Nat.not_lt_zero n hgt
  have hlast := coeff_trim_last_ne_zero p hne
  rw [coeff_trim] at hlast
  exact hlast (h ((trim p).length - 1) (by omega))

theorem polyEval_trim {F : Type u} {A : Type v} [Field F] [CRing A]
    (ι : RingHom F A) (p : List F) (x : A) :
    polyEval ι (trim p) x = polyEval ι p x := by
  open Classical in
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [trim, polyEval]
    cases h : trim as with
    | nil =>
      rw [h] at ih
      have has0 : polyEval ι as x = CRing.zero := ih.symm
      by_cases ha : a = CRing.zero
      · simp [ha, polyEval, ι.map_zero, has0, CRing.mul_zero, CRing.zero_add]
      · simp [ha, polyEval, has0, CRing.mul_zero, CRing.add_zero]
    | cons b bs =>
      rw [h] at ih
      change CRing.add (ι.toFun a) (CRing.mul x (polyEval ι (b :: bs) x)) = _
      rw [ih]

theorem polyEval_eq_of_coeff {F : Type u} {A : Type v} [Field F] [CRing A]
    (ι : RingHom F A) {p q : List F} (h : ∀ i, coeff p i = coeff q i) (x : A) :
    polyEval ι p x = polyEval ι q x := by
  rw [← polyEval_trim, trim_eq_of_coeff h, polyEval_trim]

theorem trim_polyMul_length {F : Type u} [Field F] (p q : List F)
    (hp : trim p ≠ []) (hq : trim q ≠ []) :
    (trim (polyMul p q)).length = (trim p).length + (trim q).length - 1 := by
  let lp := (trim p).length
  let lq := (trim q).length
  have hlp : 1 ≤ lp := by
    cases h : trim p with
    | nil => exact absurd h hp
    | cons _ _ => simp [lp, h]
  have hlq : 1 ≤ lq := by
    cases h : trim q with
    | nil => exact absurd h hq
    | cons _ _ => simp [lq, h]
  have hle : (trim (polyMul p q)).length ≤ lp + lq - 1 := by
    apply trim_length_le_of_coeff_zero
    intro i hi
    rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (i + 1)]
    apply CRing.finSum_congr
    intro j
    by_cases hj : lp ≤ j.val
    · have hp0 : coeff p j.val = CRing.zero := by
        rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim p) hj
      rw [hp0, CRing.zero_mul]
    · have hq0 : coeff q (i - j.val) = CRing.zero := by
        rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim q) (by omega)
      rw [hq0, CRing.mul_zero]
  have hne_top : coeff (polyMul p q) (lp + lq - 2) ≠ CRing.zero := by
    rw [coeff_polyMul]
    have hidx : lp - 1 < lp + lq - 2 + 1 := by omega
    rw [CRing.finSum_single ⟨lp - 1, hidx⟩]
    · have hsub : lp + lq - 2 - (lp - 1) = lq - 1 := by omega
      rw [hsub, ← coeff_trim p, ← coeff_trim q]
      exact Field.mul_ne_zero (coeff_trim_last_ne_zero p hp) (coeff_trim_last_ne_zero q hq)
    · intro j hj
      have hne : j.val ≠ lp - 1 := fun h => hj (Fin.ext h)
      by_cases hlt : j.val < lp - 1
      · have hq0 : coeff q (lp + lq - 2 - j.val) = CRing.zero := by
          rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim q) (by omega)
        rw [hq0, CRing.mul_zero]
      · have hp0 : coeff p j.val = CRing.zero := by
          rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim p) (by omega)
        rw [hp0, CRing.zero_mul]
  have hge : lp + lq - 1 ≤ (trim (polyMul p q)).length := by
    apply Classical.byContradiction
    intro hlt
    have h0 : coeff (trim (polyMul p q)) (lp + lq - 2) = CRing.zero :=
      coeff_eq_zero_of_ge (trim (polyMul p q)) (by omega)
    rw [coeff_trim] at h0
    exact hne_top h0
  omega

theorem trim_polyMul_ne_nil {F : Type u} [Field F] {p q : List F}
    (hp : trim p ≠ []) (hq : trim q ≠ []) : trim (polyMul p q) ≠ [] := by
  intro heq
  have hlen := trim_polyMul_length p q hp hq
  rw [heq] at hlen
  have hlp : 1 ≤ (trim p).length := by
    cases h : trim p with | nil => exact absurd h hp | cons _ _ => simp
  have hlq : 1 ≤ (trim q).length := by
    cases h : trim q with | nil => exact absurd h hq | cons _ _ => simp
  simp at hlen
  omega

theorem nonzeroPoly_polyMul {F : Type u} [Field F] {p q : List F}
    (hp : NonzeroPoly p) (hq : NonzeroPoly q) : NonzeroPoly (polyMul p q) :=
  (trim_ne_nil_iff_nonzero _).mp
    (trim_polyMul_ne_nil ((trim_ne_nil_iff_nonzero p).mpr hp) ((trim_ne_nil_iff_nonzero q).mpr hq))

/-! ### Euclidean Division & Bézout's Identity in `F[T]` -/

def PolyDvd {F : Type u} [Field F] (h g : List F) : Prop :=
  ∃ q : List F, trim (polyMul q h) = trim g

theorem polyDivMod_exists {F : Type u} [Field F] (b : List F) (hb : trim b ≠ []) :
    ∀ n : Nat, ∀ a : List F, (trim a).length ≤ n →
      ∃ q r : List F,
        (∀ i, coeff a i = coeff (polyAdd (polyMul q b) r) i) ∧
        (trim r).length < (trim b).length := by
  intro n
  induction n with
  | zero =>
    intro a ha
    have ha0 : trim a = [] := by
      cases h : trim a with | nil => rfl | cons _ _ => rw [h] at ha; simp at ha
    refine ⟨[], [], ?_, ?_⟩
    · intro i
      rw [← coeff_trim a, ha0]
      simp [polyMul, polyAdd, coeff]
    · simp only [trim, List.length]
      cases h : trim b with
      | nil => exact absurd h hb
      | cons _ _ => simp
  | succ n ih =>
    intro a ha
    by_cases hlt : (trim a).length < (trim b).length
    · refine ⟨[], a, ?_, hlt⟩
      intro i
      simp [polyMul, polyAdd]
    · have hge : (trim b).length ≤ (trim a).length := Nat.le_of_not_lt hlt
      have hbpos : 1 ≤ (trim b).length := by
        cases h : trim b with | nil => exact absurd h hb | cons _ _ => simp
      have hapos : 1 ≤ (trim a).length := Nat.le_trans hbpos hge
      let k := (trim a).length - (trim b).length
      let la := coeff (trim a) ((trim a).length - 1)
      let lb := coeff (trim b) ((trim b).length - 1)
      have hlb : lb ≠ CRing.zero := coeff_trim_last_ne_zero b hb
      let c := CRing.mul la (Field.inv lb)
      let term := polyShift k [c]
      let a' := polySub a (polyMul term b)
      -- Show (trim a').length ≤ n
      have ha'_len : (trim a').length ≤ n := by
        apply trim_length_le_of_coeff_zero
        intro i hi
        have hia : (trim a).length - 1 ≤ i := by omega
        by_cases heq : i = (trim a).length - 1
        · subst heq
          rw [coeff_polySub, ← coeff_trim a]
          -- Compute coeff (polyMul term b) ((trim a).length - 1)
          have htm : coeff (polyMul term b) ((trim a).length - 1) = la := by
            rw [coeff_polyMul]
            have hk_lt : k < (trim a).length - 1 + 1 := by omega
            rw [CRing.finSum_single ⟨k, hk_lt⟩]
            · have hsub : (trim a).length - 1 - k = (trim b).length - 1 := by omega
              rw [hsub, coeff_polyShift]
              simp only [Nat.lt_irrefl, ite_false, Nat.sub_self, coeff]
              rw [← coeff_trim b]
              change CRing.mul (CRing.mul la (Field.inv lb)) lb = la
              rw [CRing.mul_assoc, Field.inv_mul_cancel hlb, CRing.mul_one]
            · intro j hj
              have hne : j.val ≠ k := fun h => hj (Fin.ext h)
              rw [coeff_polyShift]
              by_cases hjk : j.val < k
              · simp [hjk, CRing.zero_mul]
              · have hgt : 1 ≤ j.val - k := by omega
                have hc0 : coeff [c] (j.val - k) = CRing.zero :=
                  coeff_eq_zero_of_ge [c] hgt
                simp [hjk, hc0, CRing.zero_mul]
          rw [htm, CRing.sub_self]
        · have hgt : (trim a).length ≤ i := by omega
          rw [coeff_polySub]
          have ha0 : coeff a i = CRing.zero := by
            rw [← coeff_trim a]; exact coeff_eq_zero_of_ge (trim a) hgt
          have htb0 : coeff (polyMul term b) i = CRing.zero := by
            rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (i + 1)]
            apply CRing.finSum_congr; intro j
            by_cases hjk : j.val = k
            · rw [hjk]
              have hb0 : coeff b (i - k) = CRing.zero := by
                rw [← coeff_trim b]; exact coeff_eq_zero_of_ge (trim b) (by omega)
              rw [hb0, CRing.mul_zero]
            · rw [coeff_polyShift]
              by_cases hltj : j.val < k
              · simp [hltj, CRing.zero_mul]
              · have h1 : 1 ≤ j.val - k := by omega
                have hc0 : coeff [c] (j.val - k) = CRing.zero := coeff_eq_zero_of_ge [c] h1
                simp [hltj, hc0, CRing.zero_mul]
          rw [ha0, htb0, CRing.sub_self]
      rcases ih a' ha'_len with ⟨q', r, hrem, hrlen⟩
      refine ⟨polyAdd term q', r, ?_, hrlen⟩
      intro i
      have h1 := hrem i
      rw [coeff_polySub] at h1
      rw [coeff_polyAdd] at h1 ⊢
      have hdist : coeff (polyMul (polyAdd term q') b) i =
                   CRing.add (coeff (polyMul term b) i) (coeff (polyMul q' b) i) := by
        rw [polyMul_comm_coeff, polyMul_left_distrib_coeff,
            polyMul_comm_coeff b term, polyMul_comm_coeff b q']
      rw [hdist, CRing.add_assoc, ← h1]
      symm
      rw [CRing.add_comm, CRing.sub_add_cancel]

theorem poly_bezout {F : Type u} [Field F] :
    ∀ n : Nat, ∀ a b : List F, (trim b).length ≤ n →
      ∃ g u v : List F,
        trim (polyAdd (polyMul u a) (polyMul v b)) = trim g ∧
        PolyDvd g a ∧ PolyDvd g b := by
  intro n
  induction n with
  | zero =>
    intro a b hb
    have hb0 : trim b = [] := by
      cases h : trim b with | nil => rfl | cons _ _ => rw [h] at hb; simp at hb
    refine ⟨a, [CRing.one], [], ?_, ⟨[CRing.one], ?_⟩, ⟨[], ?_⟩⟩
    · apply trim_eq_of_coeff; intro i
      rw [coeff_polyAdd, polyMul_one_coeff]
      simp [polyMul, coeff, CRing.add_zero]
    · apply trim_eq_of_coeff; intro i; exact polyMul_one_coeff a i
    · rw [hb0]; rfl
  | succ n ih =>
    intro a b hb
    by_cases hb0 : trim b = []
    · refine ⟨a, [CRing.one], [], ?_, ⟨[CRing.one], ?_⟩, ⟨[], ?_⟩⟩
      · apply trim_eq_of_coeff; intro i
        rw [coeff_polyAdd, polyMul_one_coeff]
        simp [polyMul, coeff, CRing.add_zero]
      · apply trim_eq_of_coeff; intro i; exact polyMul_one_coeff a i
      · rw [hb0]; rfl
    · rcases polyDivMod_exists b hb0 (trim a).length a (Nat.le_refl _) with ⟨q, r, hdiv, hrlen⟩
      have hrle : (trim r).length ≤ n := by omega
      rcases ih b r hrle with ⟨g, u, v, hbez, ⟨qb, hqb⟩, ⟨qr, hqr⟩⟩
      -- r = a - q*b, so g = u*b + v*(a - q*b) = v*a + (u - v*q)*b
      refine ⟨g, v, polySub u (polyMul v q), ?_, ?_, ⟨qb, hqb⟩⟩
      · rw [← hbez]
        apply trim_eq_of_coeff; intro i
        rw [coeff_polyAdd, coeff_polyAdd]
        have hr_eq : ∀ j, coeff r j = CRing.sub (coeff a j) (coeff (polyMul q b) j) := by
          intro j
          have h1 := hdiv j
          rw [coeff_polyAdd] at h1
          rw [h1, CRing.add_comm, CRing.add_sub_cancel]
        have hv_r : coeff (polyMul v r) i =
                    CRing.sub (coeff (polyMul v a) i) (coeff (polyMul (polyMul v q) b) i) := by
          rw [polyMul_assoc_coeff, coeff_polyMul, coeff_polyMul, coeff_polyMul]
          unfold CRing.sub
          rw [← CRing.finSum_neg, ← CRing.finSum_add]
          apply CRing.finSum_congr; intro j
          rw [hr_eq, CRing.mul_sub]
          rfl
        have hsub_mul : coeff (polyMul (polySub u (polyMul v q)) b) i =
                        CRing.sub (coeff (polyMul u b) i) (coeff (polyMul (polyMul v q) b) i) := by
          rw [polyMul_comm_coeff, coeff_polyMul]
          have h1 : coeff (polyMul u b) i = coeff (polyMul b u) i := polyMul_comm_coeff u b i
          have h2 : coeff (polyMul (polyMul v q) b) i = coeff (polyMul b (polyMul v q)) i :=
            polyMul_comm_coeff (polyMul v q) b i
          rw [h1, h2, coeff_polyMul, coeff_polyMul]
          unfold CRing.sub
          rw [← CRing.finSum_neg, ← CRing.finSum_add]
          apply CRing.finSum_congr; intro j
          rw [coeff_polySub, CRing.mul_sub]
          rfl
        rw [hv_r, hsub_mul]
        unfold CRing.sub
        rw [CRing.add_comm (coeff (polyMul v a) i), CRing.add_assoc,
            CRing.add_comm (CRing.neg _) (coeff (polyMul v a) i), ← CRing.add_assoc]
      · -- g | a because a = q*b + r = (q*qb + qr)*g
        refine ⟨polyAdd (polyMul q qb) qr, ?_⟩
        apply trim_eq_of_coeff; intro i
        rw [hdiv i, coeff_polyAdd]
        have hdist : coeff (polyMul (polyAdd (polyMul q qb) qr) g) i =
                     CRing.add (coeff (polyMul (polyMul q qb) g) i) (coeff (polyMul qr g) i) := by
          rw [polyMul_comm_coeff, polyMul_left_distrib_coeff,
              polyMul_comm_coeff g, polyMul_comm_coeff g]
        rw [hdist, polyMul_assoc_coeff]
        have hqb_c : ∀ j, coeff (polyMul qb g) j = coeff b j := by
          intro j; rw [← coeff_trim, hqb, coeff_trim]
        have hqr_c : coeff (polyMul qr g) i = coeff r i := by
          rw [← coeff_trim, hqr, coeff_trim]
        have hqqb : coeff (polyMul q (polyMul qb g)) i = coeff (polyMul q b) i := by
          rw [coeff_polyMul, coeff_polyMul]
          apply CRing.finSum_congr; intro j; rw [hqb_c]
        rw [hqqb, hqr_c]

/-! ### Irreducible Quotient Field `QuotField F h` (same universe `u` as `F`) -/

def Monic {F : Type u} [Field F] (h : List F) : Prop :=
  trim h ≠ [] ∧ coeff (trim h) ((trim h).length - 1) = CRing.one

def Irreducible {F : Type u} [Field F] (h : List F) : Prop :=
  2 ≤ (trim h).length ∧
  ∀ d : List F, PolyDvd d h → (trim d).length = 1 ∨ (trim d).length = (trim h).length

/-- Remainder of `a` modulo `h`, normalized by `trim`. -/
noncomputable def polyMod {F : Type u} [Field F] (a h : List F) (hh : trim h ≠ []) : List F :=
  trim (Classical.choose (Classical.choose_spec (polyDivMod_exists h hh (trim a).length a (Nat.le_refl _))))

theorem polyMod_spec {F : Type u} [Field F] (a h : List F) (hh : trim h ≠ []) :
    (∃ q : List F, ∀ i, coeff a i = coeff (polyAdd (polyMul q h) (polyMod a h hh)) i) ∧
    trim (polyMod a h hh) = polyMod a h hh ∧
    (polyMod a h hh).length < (trim h).length := by
  unfold polyMod
  let ex := polyDivMod_exists h hh (trim a).length a (Nat.le_refl _)
  let q := Classical.choose ex
  let r := Classical.choose (Classical.choose_spec ex)
  have hr := Classical.choose_spec (Classical.choose_spec ex)
  refine ⟨⟨q, fun i => ?_⟩, trim_idempotent r, hr.2⟩
  rw [hr.1 i, coeff_polyAdd, coeff_polyAdd, coeff_trim]

theorem polyMod_eq_of_sub_mul {F : Type u} [Field F] {a b h : List F} (hh : trim h ≠ [])
    (hcong : ∃ q : List F, ∀ i, coeff (polySub a b) i = coeff (polyMul q h) i) :
    polyMod a h hh = polyMod b h hh := by
  rcases polyMod_spec a h hh with ⟨⟨qa, hqa⟩, hta, hla⟩
  rcases polyMod_spec b h hh with ⟨⟨qb, hqb⟩, htb, hlb⟩
  rcases hcong with ⟨q0, hq0⟩
  let ra := polyMod a h hh
  let rb := polyMod b h hh
  -- Show ra - rb is a multiple of h, hence 0 since length < (trim h).length
  have hdiff : ∀ i, coeff (polySub ra rb) i =
                    coeff (polyMul (polySub q0 (polySub qa qb)) h) i := by
    intro i
    have ha := hqa i
    have hb := hqb i
    have hc := hq0 i
    rw [coeff_polyAdd] at ha hb
    rw [coeff_polySub] at hc ⊢
    -- q0*h = a - b = (qa*h + ra) - (qb*h + rb) = (qa - qb)*h + (ra - rb)
    have hmul_sub : ∀ x y : List F,
        coeff (polyMul (polySub x y) h) i =
        CRing.sub (coeff (polyMul x h) i) (coeff (polyMul y h) i) := by
      intro x y
      rw [polyMul_comm_coeff, polyMul_comm_coeff x h, polyMul_comm_coeff y h,
          coeff_polyMul, coeff_polyMul, coeff_polyMul]
      unfold CRing.sub
      rw [← CRing.finSum_neg, ← CRing.finSum_add]
      apply CRing.finSum_congr; intro j
      rw [coeff_polySub, CRing.mul_sub]; rfl
    rw [hmul_sub, hmul_sub, ← hc, ha, hb]
    unfold CRing.sub
    rw [CRing.neg_add, CRing.neg_add, CRing.neg_neg]
    -- (qa*h + ra) + (-qb*h + -rb) + (-qa*h + qb*h) = ra + -rb
    calc
      CRing.add (coeff ra i) (CRing.neg (coeff rb i))
          = CRing.add (CRing.add (coeff ra i) (CRing.neg (coeff rb i))) CRing.zero :=
              (CRing.add_zero _).symm
      _ = CRing.add (CRing.add (coeff ra i) (CRing.neg (coeff rb i)))
            (CRing.add (CRing.add (coeff (polyMul qa h) i) (CRing.neg (coeff (polyMul qa h) i)))
                       (CRing.add (CRing.neg (coeff (polyMul qb h) i)) (coeff (polyMul qb h) i))) := by
            rw [CRing.add_neg_cancel, CRing.neg_add_cancel, CRing.zero_add]
      _ = CRing.add
            (CRing.add (CRing.add (coeff (polyMul qa h) i) (coeff ra i))
                       (CRing.add (CRing.neg (coeff (polyMul qb h) i)) (CRing.neg (coeff rb i))))
            (CRing.add (CRing.neg (coeff (polyMul qa h) i)) (coeff (polyMul qb h) i)) := by
            -- Rearrange 6 summands by add_assoc / add_comm
            let x1 := coeff ra i
            let x2 := CRing.neg (coeff rb i)
            let y1 := coeff (polyMul qa h) i
            let y2 := CRing.neg (coeff (polyMul qa h) i)
            let z1 := CRing.neg (coeff (polyMul qb h) i)
            let z2 := coeff (polyMul qb h) i
            show CRing.add (CRing.add x1 x2) (CRing.add (CRing.add y1 y2) (CRing.add z1 z2)) =
                 CRing.add (CRing.add (CRing.add y1 x1) (CRing.add z1 x2)) (CRing.add y2 z2)
            rw [CRing.add_assoc (CRing.add y1 x1) (CRing.add z1 x2),
                CRing.add_comm (CRing.add z1 x2) (CRing.add y2 z2),
                ← CRing.add_assoc (CRing.add y1 x1) (CRing.add y2 z2),
                CRing.add_assoc y1 x1 (CRing.add y2 z2),
                CRing.add_comm x1 (CRing.add y2 z2),
                ← CRing.add_assoc y1 (CRing.add y2 z2) x1,
                ← CRing.add_assoc y1 y2 z2,
                CRing.add_assoc (CRing.add (CRing.add y1 y2) z2) x1 (CRing.add z1 x2),
                CRing.add_comm (CRing.add (CRing.add y1 y2) z2),
                ← CRing.add_assoc x1 z1 x2,
                CRing.add_comm x1 z1,
                CRing.add_assoc z1 x1 x2,
                CRing.add_comm z1 (CRing.add x1 x2),
                CRing.add_assoc (CRing.add x1 x2) z1,
                CRing.add_comm z1 (CRing.add (CRing.add y1 y2) z2),
                CRing.add_assoc (CRing.add y1 y2) z2 z1,
                CRing.add_comm z2 z1]
  have hlen_sub : (trim (polySub ra rb)).length < (trim h).length := by
    have hle : (trim (polySub ra rb)).length ≤ max ra.length rb.length := by
      apply trim_length_le_of_coeff_zero
      intro i hi
      rw [coeff_polySub]
      have h1 : coeff ra i = CRing.zero :=
        coeff_eq_zero_of_ge ra (Nat.le_trans (Nat.le_max_left _ _) hi)
      have h2 : coeff rb i = CRing.zero :=
        coeff_eq_zero_of_ge rb (Nat.le_trans (Nat.le_max_right _ _) hi)
      rw [h1, h2, CRing.sub_self]
    have hmax : max ra.length rb.length < (trim h).length := Nat.max_lt.mpr ⟨hla, hlb⟩
    exact Nat.lt_of_le_of_lt hle hmax
  have hzero : trim (polySub ra rb) = [] := by
    apply Classical.byContradiction
    intro hne
    have hq_ne : trim (polySub q0 (polySub qa qb)) ≠ [] := by
      intro hq0'
      apply hne
      rw [trim_eq_of_coeff hdiff]
      rw [trim_eq_nil_iff]
      intro i
      rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (i + 1)]
      apply CRing.finSum_congr; intro j
      have hc0 : coeff (polySub q0 (polySub qa qb)) j.val = CRing.zero := by
        rw [← coeff_trim, hq0']; rfl
      rw [hc0, CRing.zero_mul]
    have hlen_mul := trim_polyMul_length (polySub q0 (polySub qa qb)) h hq_ne hh
    rw [← trim_eq_of_coeff hdiff] at hlen_mul
    have hq_pos : 1 ≤ (trim (polySub q0 (polySub qa qb))).length := by
      cases hq' : trim (polySub q0 (polySub qa qb)) with
      | nil => exact absurd hq' hq_ne
      | cons _ _ => simp
    omega
  rw [← hta, ← htb]
  apply trim_eq_of_coeff
  intro i
  have h0 : coeff (polySub ra rb) i = CRing.zero := by
    rw [← coeff_trim, hzero]; rfl
  rw [coeff_polySub] at h0
  exact CRing.sub_eq_zero.mp h0

theorem polyMod_of_lt {F : Type u} [Field F] {a h : List F} (hh : trim h ≠ [])
    (ha : trim a = a) (hlt : a.length < (trim h).length) :
    polyMod a h hh = a := by
  rcases polyMod_spec a h hh with ⟨⟨q, hq⟩, htr, hlr⟩
  -- a - polyMod a h hh = q * h
  have hcong : ∀ i, coeff (polySub a (polyMod a h hh)) i = coeff (polyMul q h) i := by
    intro i
    rw [coeff_polySub, hq i, coeff_polyAdd, CRing.add_sub_cancel]
  -- If q != 0, length(q*h) >= length(h), contradiction
  have hzero : trim (polySub a (polyMod a h hh)) = [] := by
    apply Classical.byContradiction
    intro hne
    have hq_ne : trim q ≠ [] := by
      intro hq0
      apply hne
      rw [trim_eq_of_coeff hcong, trim_eq_nil_iff]
      intro i; rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (i + 1)]
      apply CRing.finSum_congr; intro j
      have hc0 : coeff q j.val = CRing.zero := by rw [← coeff_trim, hq0]; rfl
      rw [hc0, CRing.zero_mul]
    have hlen_mul := trim_polyMul_length q h hq_ne hh
    rw [← trim_eq_of_coeff hcong] at hlen_mul
    have hle : (trim (polySub a (polyMod a h hh))).length ≤ max a.length (polyMod a h hh).length := by
      apply trim_length_le_of_coeff_zero
      intro i hi
      rw [coeff_polySub,
          coeff_eq_zero_of_ge a (Nat.le_trans (Nat.le_max_left _ _) hi),
          coeff_eq_zero_of_ge (polyMod a h hh) (Nat.le_trans (Nat.le_max_right _ _) hi),
          CRing.sub_self]
    have hmax : max a.length (polyMod a h hh).length < (trim h).length := by omega
    have hq_pos : 1 ≤ (trim q).length := by
      cases hq' : trim q with | nil => exact absurd hq' hq_ne | cons _ _ => simp
    omega
  have hcoeff : ∀ i, coeff (polyMod a h hh) i = coeff a i := by
    intro i
    have h0 : coeff (polySub a (polyMod a h hh)) i = CRing.zero := by
      rw [← coeff_trim, hzero]; rfl
    rw [coeff_polySub] at h0
    exact (CRing.sub_eq_zero.mp h0).symm
  have htrim_eq := trim_eq_of_coeff hcoeff
  rw [htr, ha] at htrim_eq
  exact htrim_eq

/-- Quotient field `F[T] / (h)` for an irreducible polynomial `h ∈ F[T]`.
    Crucially lives in the same universe `Type u` as `F`! -/
structure QuotField (F : Type u) [Field F] (h : List F) (_hirr : Irreducible h) where
  val : List F
  isTrim : trim val = val
  lt_len : val.length < (trim h).length

theorem QuotField.ext {F : Type u} [Field F] {h : List F} {hirr : Irreducible h}
    {x y : QuotField F h hirr} (hval : x.val = y.val) : x = y := by
  cases x; cases y; simp at hval; subst hval; rfl

theorem trim_h_ne_nil_of_irred {F : Type u} [Field F] {h : List F} (hirr : Irreducible h) :
    trim h ≠ [] := by
  intro heq; have h2 := hirr.1; rw [heq] at h2; simp at h2

noncomputable def QuotField.mkMod {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    (a : List F) : QuotField F h hirr :=
  let hh := trim_h_ne_nil_of_irred hirr
  ⟨polyMod a h hh, (polyMod_spec a h hh).2.1, (polyMod_spec a h hh).2.2⟩

theorem QuotField.mkMod_eq_of_cong {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    {a b : List F} (hcong : ∃ q : List F, ∀ i, coeff (polySub a b) i = coeff (polyMul q h) i) :
    QuotField.mkMod hirr a = QuotField.mkMod hirr b :=
  QuotField.ext (polyMod_eq_of_sub_mul (trim_h_ne_nil_of_irred hirr) hcong)

theorem QuotField.mkMod_val {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    (x : QuotField F h hirr) : QuotField.mkMod hirr x.val = x :=
  QuotField.ext (polyMod_of_lt (trim_h_ne_nil_of_irred hirr) x.isTrim x.lt_len)

theorem polyMod_cong {F : Type u} [Field F] (a h : List F) (hh : trim h ≠ []) :
    ∃ q : List F, ∀ i, coeff (polySub a (polyMod a h hh)) i = coeff (polyMul q h) i := by
  rcases (polyMod_spec a h hh).1 with ⟨q, hq⟩
  refine ⟨q, fun i => ?_⟩
  rw [coeff_polySub, hq i, coeff_polyAdd, CRing.add_sub_cancel]

theorem polySub_cong_add {F : Type u} [Field F] {a1 a2 b1 b2 h : List F}
    (h1 : ∃ q1, ∀ i, coeff (polySub a1 b1) i = coeff (polyMul q1 h) i)
    (h2 : ∃ q2, ∀ i, coeff (polySub a2 b2) i = coeff (polyMul q2 h) i) :
    ∃ q, ∀ i, coeff (polySub (polyAdd a1 a2) (polyAdd b1 b2)) i = coeff (polyMul q h) i := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨polyAdd q1 q2, fun i => ?_⟩
  have hdist : coeff (polyMul (polyAdd q1 q2) h) i =
               CRing.add (coeff (polyMul q1 h) i) (coeff (polyMul q2 h) i) := by
    rw [polyMul_comm_coeff, polyMul_left_distrib_coeff, polyMul_comm_coeff h q1, polyMul_comm_coeff h q2]
  rw [hdist, ← hq1 i, ← hq2 i, coeff_polySub, coeff_polySub, coeff_polySub,
      coeff_polyAdd, coeff_polyAdd]
  unfold CRing.sub
  rw [CRing.neg_add]
  rw [CRing.add_assoc, ← CRing.add_assoc (coeff a2 i), CRing.add_comm (coeff a2 i) (CRing.neg (coeff b1 i)),
      CRing.add_assoc (CRing.neg (coeff b1 i)), ← CRing.add_assoc]

theorem polySub_cong_mul {F : Type u} [Field F] {a1 a2 b1 b2 h : List F}
    (h1 : ∃ q1, ∀ i, coeff (polySub a1 b1) i = coeff (polyMul q1 h) i)
    (h2 : ∃ q2, ∀ i, coeff (polySub a2 b2) i = coeff (polyMul q2 h) i) :
    ∃ q, ∀ i, coeff (polySub (polyMul a1 a2) (polyMul b1 b2)) i = coeff (polyMul q h) i := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  -- a1*a2 - b1*b2 = (a1 - b1)*a2 + b1*(a2 - b2) = (q1*a2 + b1*q2)*h
  refine ⟨polyAdd (polyMul q1 a2) (polyMul b1 q2), fun i => ?_⟩
  have hdist : coeff (polyMul (polyAdd (polyMul q1 a2) (polyMul b1 q2)) h) i =
               CRing.add (coeff (polyMul (polyMul q1 a2) h) i) (coeff (polyMul (polyMul b1 q2) h) i) := by
    rw [polyMul_comm_coeff, polyMul_left_distrib_coeff, polyMul_comm_coeff h, polyMul_comm_coeff h]
  have ht1 : coeff (polyMul (polyMul q1 a2) h) i =
             coeff (polyMul (polySub a1 b1) a2) i := by
    have hswap : coeff (polyMul (polyMul q1 a2) h) i = coeff (polyMul (polyMul q1 h) a2) i := by
      rw [polyMul_assoc_coeff, polyMul_assoc_coeff]
      apply congrArg (fun x => x)
      rw [coeff_polyMul, coeff_polyMul]
      apply CRing.finSum_congr; intro j; rw [polyMul_comm_coeff a2 h]
    rw [hswap, coeff_polyMul, coeff_polyMul]
    apply CRing.finSum_congr; intro j; rw [hq1]
  have ht2 : coeff (polyMul (polyMul b1 q2) h) i =
             coeff (polyMul b1 (polySub a2 b2)) i := by
    rw [polyMul_assoc_coeff, coeff_polyMul, coeff_polyMul]
    apply CRing.finSum_congr; intro j; rw [hq2]
  have he1 : coeff (polyMul (polySub a1 b1) a2) i =
             CRing.sub (coeff (polyMul a1 a2) i) (coeff (polyMul b1 a2) i) := by
    rw [polyMul_comm_coeff, polyMul_comm_coeff a1 a2, polyMul_comm_coeff b1 a2,
        coeff_polyMul, coeff_polyMul, coeff_polyMul]
    unfold CRing.sub
    rw [← CRing.finSum_neg, ← CRing.finSum_add]
    apply CRing.finSum_congr; intro j
    rw [coeff_polySub, CRing.mul_sub]; rfl
  have he2 : coeff (polyMul b1 (polySub a2 b2)) i =
             CRing.sub (coeff (polyMul b1 a2) i) (coeff (polyMul b1 b2) i) := by
    rw [coeff_polyMul, coeff_polyMul, coeff_polyMul]
    unfold CRing.sub
    rw [← CRing.finSum_neg, ← CRing.finSum_add]
    apply CRing.finSum_congr; intro j
    rw [coeff_polySub, CRing.mul_sub]; rfl
  rw [hdist, ht1, ht2, he1, he2, coeff_polySub]
  unfold CRing.sub
  rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg (coeff (polyMul b1 a2) i)),
      CRing.neg_add_cancel, CRing.zero_add]

theorem QuotField.mkMod_add {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    (a b : List F) :
    QuotField.mkMod hirr (polyAdd a b) =
    QuotField.mkMod hirr (polyAdd (QuotField.mkMod hirr a).val (QuotField.mkMod hirr b).val) :=
  QuotField.mkMod_eq_of_cong hirr
    (polySub_cong_add (polyMod_cong a h (trim_h_ne_nil_of_irred hirr))
                      (polyMod_cong b h (trim_h_ne_nil_of_irred hirr)))

theorem QuotField.mkMod_mul {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    (a b : List F) :
    QuotField.mkMod hirr (polyMul a b) =
    QuotField.mkMod hirr (polyMul (QuotField.mkMod hirr a).val (QuotField.mkMod hirr b).val) :=
  QuotField.mkMod_eq_of_cong hirr
    (polySub_cong_mul (polyMod_cong a h (trim_h_ne_nil_of_irred hirr))
                      (polyMod_cong b h (trim_h_ne_nil_of_irred hirr)))

/-- Inverse in `QuotField F h hirr` via Bézout's identity for irreducible `h`. -/
noncomputable def QuotField.invVal {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    (x : QuotField F h hirr) : QuotField F h hirr :=
  open Classical in
  if _hx : x.val = [] then QuotField.mkMod hirr []
  else
    let ex := poly_bezout (trim h).length x.val h (Nat.le_refl _)
    let g := Classical.choose ex
    let u := Classical.choose (Classical.choose_spec ex)
    let c := coeff (trim g) 0
    QuotField.mkMod hirr (polyScale (Field.inv c) u)

noncomputable instance QuotField.instField {F : Type u} [Field F] {h : List F} (hirr : Irreducible h) :
    Field (QuotField F h hirr) where
  zero := QuotField.mkMod hirr []
  one := QuotField.mkMod hirr [CRing.one]
  add := fun x y => QuotField.mkMod hirr (polyAdd x.val y.val)
  neg := fun x => QuotField.mkMod hirr (polyNeg x.val)
  mul := fun x y => QuotField.mkMod hirr (polyMul x.val y.val)
  inv := QuotField.invVal hirr
  add_assoc := fun x y z => by
    have hL : QuotField.mkMod hirr (polyAdd (QuotField.mkMod hirr (polyAdd x.val y.val)).val z.val) =
              QuotField.mkMod hirr (polyAdd (polyAdd x.val y.val) z.val) := by
      have := QuotField.mkMod_add hirr (polyAdd x.val y.val) z.val
      rw [QuotField.mkMod_val] at this
      exact this.symm
    have hR : QuotField.mkMod hirr (polyAdd x.val (QuotField.mkMod hirr (polyAdd y.val z.val)).val) =
              QuotField.mkMod hirr (polyAdd x.val (polyAdd y.val z.val)) := by
      have := QuotField.mkMod_add hirr x.val (polyAdd y.val z.val)
      rw [QuotField.mkMod_val] at this
      exact this.symm
    rw [hL, hR]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    simp [coeff_polySub, coeff_polyAdd, CRing.add_assoc, CRing.sub_self, polyMul, coeff]
  add_comm := fun x y => by
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    simp [coeff_polySub, coeff_polyAdd, CRing.add_comm, CRing.sub_self, polyMul, coeff]
  zero_add := fun x => by
    have h0 : (QuotField.mkMod hirr ([] : List F)).val = [] :=
      polyMod_of_lt (trim_h_ne_nil_of_irred hirr) rfl (by have := hirr.1; simp; omega)
    rw [h0]
    simp only [polyAdd]
    exact QuotField.mkMod_val hirr x
  neg_add_cancel := fun x => by
    have h1 : QuotField.mkMod hirr (polyAdd (QuotField.mkMod hirr (polyNeg x.val)).val x.val) =
              QuotField.mkMod hirr (polyAdd (polyNeg x.val) x.val) := by
      have := QuotField.mkMod_add hirr (polyNeg x.val) x.val
      rw [QuotField.mkMod_val] at this
      exact this.symm
    rw [h1]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    simp [coeff_polySub, coeff_polyAdd, coeff_polyNeg, CRing.neg_add_cancel, CRing.sub_self, polyMul, coeff]
  mul_assoc := fun x y z => by
    have hL : QuotField.mkMod hirr (polyMul (QuotField.mkMod hirr (polyMul x.val y.val)).val z.val) =
              QuotField.mkMod hirr (polyMul (polyMul x.val y.val) z.val) := by
      have := QuotField.mkMod_mul hirr (polyMul x.val y.val) z.val
      rw [QuotField.mkMod_val] at this
      exact this.symm
    have hR : QuotField.mkMod hirr (polyMul x.val (QuotField.mkMod hirr (polyMul y.val z.val)).val) =
              QuotField.mkMod hirr (polyMul x.val (polyMul y.val z.val)) := by
      have := QuotField.mkMod_mul hirr x.val (polyMul y.val z.val)
      rw [QuotField.mkMod_val] at this
      exact this.symm
    rw [hL, hR]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    simp [coeff_polySub, polyMul_assoc_coeff, CRing.sub_self, polyMul, coeff]
  mul_comm := fun x y => by
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    simp [coeff_polySub, polyMul_comm_coeff, CRing.sub_self, polyMul, coeff]
  one_mul := fun x => by
    have h1 : (QuotField.mkMod hirr ([CRing.one] : List F)).val = [CRing.one] := by
      apply polyMod_of_lt (trim_h_ne_nil_of_irred hirr)
      · open Classical in simp [trim, Field.one_ne_zero]
      · have := hirr.1; simp; omega
    rw [h1]
    rw [← QuotField.mkMod_val hirr x]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    rw [coeff_polySub, polyMul_one_coeff, QuotField.mkMod_val hirr x, CRing.sub_self]
    rfl
  left_distrib := fun x y z => by
    have hL : QuotField.mkMod hirr (polyMul x.val (QuotField.mkMod hirr (polyAdd y.val z.val)).val) =
              QuotField.mkMod hirr (polyMul x.val (polyAdd y.val z.val)) := by
      have := QuotField.mkMod_mul hirr x.val (polyAdd y.val z.val)
      rw [QuotField.mkMod_val] at this
      exact this.symm
    have hR : QuotField.mkMod hirr (polyAdd (QuotField.mkMod hirr (polyMul x.val y.val)).val
                                            (QuotField.mkMod hirr (polyMul x.val z.val)).val) =
              QuotField.mkMod hirr (polyAdd (polyMul x.val y.val) (polyMul x.val z.val)) :=
      (QuotField.mkMod_add hirr (polyMul x.val y.val) (polyMul x.val z.val)).symm
    rw [hL, hR]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    simp [coeff_polySub, coeff_polyAdd, polyMul_left_distrib_coeff, CRing.sub_self, polyMul, coeff]
  one_ne_zero := by
    intro heq
    have hval := congrArg QuotField.val heq
    have h1 : (QuotField.mkMod hirr ([CRing.one] : List F)).val = [CRing.one] := by
      apply polyMod_of_lt (trim_h_ne_nil_of_irred hirr)
      · open Classical in simp [trim, Field.one_ne_zero]
      · have := hirr.1; simp; omega
    have h0 : (QuotField.mkMod hirr ([] : List F)).val = [] :=
      polyMod_of_lt (trim_h_ne_nil_of_irred hirr) rfl (by have := hirr.1; simp; omega)
    rw [h1, h0] at hval
    cases hval
  mul_inv_cancel := fun x hx => by
    open Classical in
    have hxv : x.val ≠ [] := by
      intro hnil
      apply hx
      apply QuotField.ext
      rw [hnil]
      exact (polyMod_of_lt (trim_h_ne_nil_of_irred hirr) rfl (by have := hirr.1; simp; omega)).symm
    unfold QuotField.invVal
    rw [dite_eq_right (fun hc => absurd hc hxv)]
    let ex := poly_bezout (trim h).length x.val h (Nat.le_refl _)
    let g := Classical.choose ex
    let u := Classical.choose (Classical.choose_spec ex)
    let v := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))
    rcases hspec with ⟨hbez, hg_x, hg_h⟩
    have hglen : (trim g).length = 1 := by
      rcases hirr.2 g hg_h with h1 | h2
      · exact h1
      · exfalso
        rcases hg_x with ⟨qx, hqx⟩
        have htx_ne : trim x.val ≠ [] := by rw [x.isTrim]; exact hxv
        have htg_ne : trim g ≠ [] := by
          intro h0; rw [h0] at h2; have := hirr.1; simp at h2; omega
        have hqx_ne : trim qx ≠ [] := by
          intro hq0
          apply htx_ne
          rw [← hqx, trim_eq_nil_iff]
          intro i; rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (i + 1)]
          apply CRing.finSum_congr; intro j
          have hc0 : coeff qx j.val = CRing.zero := by rw [← coeff_trim, hq0]; rfl
          rw [hc0, CRing.zero_mul]
        have hlen := trim_polyMul_length qx g hqx_ne htg_ne
        rw [hqx, x.isTrim, h2] at hlen
        have hqp : 1 ≤ (trim qx).length := by
          cases hq' : trim qx with | nil => exact absurd hq' hqx_ne | cons _ _ => simp
        have := x.lt_len
        omega
    let c := coeff (trim g) 0
    have hc_ne : c ≠ CRing.zero := by
      have htg_ne : trim g ≠ [] := by
        intro h0; rw [h0] at hglen; simp at hglen
      have hlast := coeff_trim_last_ne_zero g htg_ne
      rw [hglen] at hlast
      exact hlast
    have htg_eq : ∀ i, coeff (trim g) i = coeff [c] i := by
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        rw [coeff_eq_zero_of_ge (trim g) (by omega)]
        rfl
    have hmul_eq : QuotField.mkMod hirr (polyMul x.val (QuotField.mkMod hirr (polyScale (Field.inv c) u)).val) =
                   QuotField.mkMod hirr (polyMul x.val (polyScale (Field.inv c) u)) := by
      have := QuotField.mkMod_mul hirr x.val (polyScale (Field.inv c) u)
      rw [QuotField.mkMod_val] at this
      exact this.symm
    change QuotField.mkMod hirr (polyMul x.val (QuotField.mkMod hirr (polyScale (Field.inv c) u)).val) =
           QuotField.mkMod hirr [CRing.one]
    rw [hmul_eq]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨polyScale (CRing.neg (Field.inv c)) v, fun i => ?_⟩
    have hbez_i : coeff (polyAdd (polyMul u x.val) (polyMul v h)) i = coeff [c] i := by
      rw [← coeff_trim, hbez, htg_eq]
    rw [coeff_polyAdd] at hbez_i
    have hmul_c : coeff (polyMul x.val (polyScale (Field.inv c) u)) i =
                  CRing.mul (Field.inv c) (coeff (polyMul u x.val) i) := by
      rw [polyMul_comm_coeff, coeff_polyMul, coeff_polyMul, ← CRing.finSum_mul_left]
      apply CRing.finSum_congr; intro j
      rw [coeff_polyScale, CRing.mul_assoc]
    have hmul_v : coeff (polyMul (polyScale (CRing.neg (Field.inv c)) v) h) i =
                  CRing.neg (CRing.mul (Field.inv c) (coeff (polyMul v h) i)) := by
      rw [coeff_polyMul, coeff_polyMul, ← CRing.finSum_mul_left, ← CRing.finSum_neg]
      apply CRing.finSum_congr; intro j
      rw [coeff_polyScale, CRing.neg_mul, CRing.neg_mul, CRing.mul_assoc]
    rw [coeff_polySub, hmul_c, hmul_v]
    have hscale_bez := congrArg (CRing.mul (Field.inv c)) hbez_i
    rw [CRing.left_distrib] at hscale_bez
    have h1_eq : CRing.mul (Field.inv c) (coeff [c] i) = coeff ([CRing.one] : List F) i := by
      cases i with
      | zero => exact Field.inv_mul_cancel hc_ne
      | succ _ => simp [coeff, CRing.mul_zero]
    rw [h1_eq] at hscale_bez
    rw [← hscale_bez]
    unfold CRing.sub
    rw [CRing.neg_add, CRing.add_comm (CRing.neg (CRing.mul (Field.inv c) (coeff (polyMul u x.val) i))),
        ← CRing.add_assoc, CRing.add_comm (CRing.mul (Field.inv c) (coeff (polyMul u x.val) i)),
        CRing.add_assoc, CRing.add_neg_cancel, CRing.add_zero]

noncomputable def quotEmbed {F : Type u} [Field F] {h : List F} (hirr : Irreducible h) :
    RingHom F (QuotField F h hirr) where
  toFun := fun c => QuotField.mkMod hirr [c]
  map_zero := by
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    cases i with
    | zero => simp [coeff_polySub, coeff, CRing.sub_self, polyMul]
    | succ _ => simp [coeff_polySub, coeff, CRing.sub_self, polyMul]
  map_one := rfl
  map_add := fun a b => by
    change QuotField.mkMod hirr [CRing.add a b] =
           QuotField.mkMod hirr (polyAdd (QuotField.mkMod hirr [a]).val (QuotField.mkMod hirr [b]).val)
    rw [← QuotField.mkMod_add hirr [a] [b]]
    rfl
  map_mul := fun a b => by
    change QuotField.mkMod hirr [CRing.mul a b] =
           QuotField.mkMod hirr (polyMul (QuotField.mkMod hirr [a]).val (QuotField.mkMod hirr [b]).val)
    rw [← QuotField.mkMod_mul hirr [a] [b]]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    cases i with
    | zero => simp [coeff_polySub, polyMul, polyAdd, polyScale, coeff, CRing.add_zero, CRing.sub_self]
    | succ i =>
      cases i with
      | zero => simp [coeff_polySub, polyMul, polyAdd, polyScale, coeff, CRing.sub_self]
      | succ _ => simp [coeff_polySub, polyMul, polyAdd, polyScale, coeff, CRing.sub_self]

noncomputable def quotRoot {F : Type u} [Field F] {h : List F} (hirr : Irreducible h) :
    QuotField F h hirr :=
  QuotField.mkMod hirr [CRing.zero, CRing.one]

theorem polyEval_quotRoot_eq_mkMod {F : Type u} [Field F] {h : List F} (hirr : Irreducible h)
    (p : List F) :
    polyEval (quotEmbed hirr) p (quotRoot hirr) = QuotField.mkMod hirr p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [polyEval, ih]
    change QuotField.mkMod hirr (polyAdd (QuotField.mkMod hirr [a]).val
             (QuotField.mkMod hirr (polyMul (QuotField.mkMod hirr [CRing.zero, CRing.one]).val
                                            (QuotField.mkMod hirr as).val)).val) =
           QuotField.mkMod hirr (a :: as)
    rw [← QuotField.mkMod_mul hirr [CRing.zero, CRing.one] as]
    rw [← QuotField.mkMod_add hirr [a] (polyMul [CRing.zero, CRing.one] as)]
    apply QuotField.mkMod_eq_of_cong hirr
    refine ⟨[], fun i => ?_⟩
    cases i with
    | zero =>
      simp [coeff_polySub, coeff_polyAdd, polyMul, coeff_polyScale, coeff, CRing.zero_mul,
            CRing.add_zero, CRing.sub_self]
    | succ i =>
      simp only [coeff_polySub, coeff_polyAdd, polyMul, coeff_polyScale, coeff, CRing.zero_mul,
                 CRing.zero_add, CRing.one_mul]
      cases i with
      | zero => simp [coeff, CRing.add_zero, CRing.sub_self]
      | succ _ => simp [coeff, CRing.add_zero, CRing.sub_self]

theorem polyEval_quotRoot_zero {F : Type u} [Field F] {h : List F} (hirr : Irreducible h) :
    polyEval (quotEmbed hirr) h (quotRoot hirr) = CRing.zero := by
  rw [polyEval_quotRoot_eq_mkMod hirr h]
  apply QuotField.mkMod_eq_of_cong hirr
  refine ⟨[CRing.one], fun i => ?_⟩
  rw [coeff_polySub, polyMul_one_coeff]
  simp [coeff, CRing.sub_zero]

end Polynomials

/-! ## Part 3: Finite-Dimensional Linear Dependence and Algebraic Closure -/

section LinearDependence

/-- Componentwise `CRing` on `Fin m → R`, allowing `fin_span_dep` to apply uniformly
    to both `K`-algebras and vector spaces `F^m`. -/
instance piCRing (m : Nat) (R : Type u) [CRing R] : CRing (Fin m → R) where
  zero := fun _ => CRing.zero
  one := fun _ => CRing.one
  add := fun f g i => CRing.add (f i) (g i)
  neg := fun f i => CRing.neg (f i)
  mul := fun f g i => CRing.mul (f i) (g i)
  add_assoc := fun f g h => funext fun i => CRing.add_assoc (f i) (g i) (h i)
  add_comm := fun f g => funext fun i => CRing.add_comm (f i) (g i)
  zero_add := fun f => funext fun i => CRing.zero_add (f i)
  neg_add_cancel := fun f => funext fun i => CRing.neg_add_cancel (f i)
  mul_assoc := fun f g h => funext fun i => CRing.mul_assoc (f i) (g i) (h i)
  mul_comm := fun f g => funext fun i => CRing.mul_comm (f i) (g i)
  one_mul := fun f => funext fun i => CRing.one_mul (f i)
  left_distrib := fun f g h => funext fun i => CRing.left_distrib (f i) (g i) (h i)

def diagHom (m : Nat) (R : Type u) [CRing R] : RingHom R (Fin m → R) where
  toFun := fun c _ => c
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Fundamental finite-dimensional linear dependence theorem:
    In any `K`-algebra `A` over a field `K`, any `N + 1` elements in the `K`-span of `N` elements
    are `K`-linearly dependent. -/
theorem fin_span_dep {K : Type u} {A : Type v} [Field K] [CRing A] (ι : RingHom K A) :
    ∀ N : Nat, ∀ (w : Fin N → A) (v : Fin (N + 1) → A),
      (∀ i : Fin (N + 1), ∃ α : Fin N → K,
        v i = CRing.finSum (fun j => CRing.mul (ι.toFun (α j)) (w j))) →
      ∃ c : Fin (N + 1) → K,
        (∃ i : Fin (N + 1), c i ≠ CRing.zero) ∧
        CRing.finSum (fun i => CRing.mul (ι.toFun (c i)) (v i)) = CRing.zero := by
  intro N
  induction N with
  | zero =>
    intro w v hspan
    refine ⟨fun _ => CRing.one, ⟨⟨0, Nat.zero_lt_succ 0⟩, Field.one_ne_zero⟩, ?_⟩
    rcases hspan ⟨0, Nat.zero_lt_succ 0⟩ with ⟨α, hα⟩
    simp only [CRing.finSum, CRing.zero_add, ι.map_one, CRing.one_mul]
    rw [hα]
    rfl
  | succ N ih =>
    intro w v hspan
    -- Choose coordinate matrix α i j
    let α : Fin (N + 2) → Fin (N + 1) → K := fun i => Classical.choose (hspan i)
    have hα : ∀ i : Fin (N + 2),
        v i = CRing.finSum (fun j : Fin (N + 1) => CRing.mul (ι.toFun (α i j)) (w j)) :=
      fun i => Classical.choose_spec (hspan i)
    let lastIdx : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    by_cases hall : ∀ i : Fin (N + 2), α i lastIdx = CRing.zero
    · -- All last coordinates vanish; drop the last vector and apply IH to first N+1 vectors
      let w' : Fin N → A := fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let v' : Fin (N + 1) → A := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hspan' : ∀ i : Fin (N + 1), ∃ β : Fin N → K,
          v' i = CRing.finSum (fun j => CRing.mul (ι.toFun (β j)) (w' j)) := by
        intro i
        refine ⟨fun j => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
        change v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = _
        rw [hα]
        simp only [CRing.finSum]
        rw [hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ι.map_zero, CRing.zero_mul, CRing.add_zero]
      rcases ih w' v' hspan' with ⟨c', ⟨i0, hi0⟩, hsum'⟩
      let c : Fin (N + 2) → K := fun i =>
        if h : i.val < N + 1 then c' ⟨i.val, h⟩ else CRing.zero
      refine ⟨c, ⟨⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩, ?_⟩, ?_⟩
      · simp [c, i0.isLt, hi0]
      · change CRing.add (CRing.finSum (fun i : Fin (N + 1) =>
                  CRing.mul (ι.toFun (c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                            (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                  (CRing.mul (ι.toFun (c ⟨N + 1, Nat.lt_succ_self (N + 1)⟩))
                             (v ⟨N + 1, Nat.lt_succ_self (N + 1)⟩)) = CRing.zero
        have hlast : c ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = CRing.zero := by
          simp [c]
        rw [hlast, ι.map_zero, CRing.zero_mul, CRing.add_zero]
        rw [← hsum']
        apply CRing.finSum_congr; intro i
        simp [c, i.isLt, v']
    · -- Some pivot i0 has α i0 lastIdx ≠ 0
      have hex : ∃ i0 : Fin (N + 2), α i0 lastIdx ≠ CRing.zero := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro i
        apply Classical.byContradiction
        intro hne
        exact hno ⟨i, hne⟩
      rcases hex with ⟨i0, hi0⟩
      -- Map Fin (N + 1) injectively into Fin (N + 2) avoiding i0
      let skip : Fin (N + 1) → Fin (N + 2) := fun i =>
        if i.val < i0.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      let ratio : Fin (N + 1) → K := fun i =>
        CRing.mul (α (skip i) lastIdx) (Field.inv (α i0 lastIdx))
      let w' : Fin N → A := fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let v' : Fin (N + 1) → A := fun i =>
        CRing.sub (v (skip i)) (CRing.mul (ι.toFun (ratio i)) (v i0))
      have hspan' : ∀ i : Fin (N + 1), ∃ β : Fin N → K,
          v' i = CRing.finSum (fun j => CRing.mul (ι.toFun (β j)) (w' j)) := by
        intro i
        refine ⟨fun j => CRing.sub (α (skip i) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                                   (CRing.mul (ratio i) (α i0 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)), ?_⟩
        change CRing.sub (v (skip i)) (CRing.mul (ι.toFun (ratio i)) (v i0)) = _
        rw [hα (skip i), hα i0]
        simp only [CRing.finSum]
        rw [CRing.left_distrib]
        -- Last term cancels: α (skip i) last - ratio i * α i0 last = 0
        have hcancel : CRing.mul (ι.toFun (ratio i)) (CRing.mul (ι.toFun (α i0 lastIdx)) (w lastIdx)) =
                       CRing.mul (ι.toFun (α (skip i) lastIdx)) (w lastIdx) := by
          rw [← CRing.mul_assoc, ← ι.map_mul]
          have hr : CRing.mul (ratio i) (α i0 lastIdx) = α (skip i) lastIdx := by
            dsimp [ratio]
            rw [CRing.mul_assoc, Field.inv_mul_cancel hi0, CRing.mul_one]
          rw [hr]
        rw [hcancel]
        -- (S1 + T) - (S2 + T) = S1 - S2
        have hsub_add : ∀ x y t : A,
            CRing.sub (CRing.add x t) (CRing.add y t) = CRing.sub x y := by
          intro x y t
          unfold CRing.sub
          rw [CRing.neg_add, CRing.add_assoc, ← CRing.add_assoc t, CRing.add_comm t (CRing.neg y),
              CRing.add_assoc (CRing.neg y), CRing.add_neg_cancel, CRing.add_zero]
        rw [hsub_add]
        rw [← CRing.finSum_mul_left]
        unfold CRing.sub
        rw [← CRing.finSum_neg, ← CRing.finSum_add]
        apply CRing.finSum_congr; intro j
        dsimp only [w', ratio]
        rw [ι.map_add, ι.map_neg, CRing.right_distrib, CRing.neg_mul,
            ι.map_mul, ι.map_mul, ι.map_mul, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      rcases ih w' v' hspan' with ⟨c', ⟨k0, hk0⟩, hsum'⟩
      -- Define c on Fin (N + 2): at i0 put -∑ c'_j * ratio_j, at skip j put c'_j
      let c : Fin (N + 2) → K := fun i =>
        if hlt : i.val < i0.val then c' ⟨i.val, by omega⟩
        else if heq : i.val = i0.val then
          CRing.neg (CRing.finSum (fun j : Fin (N + 1) => CRing.mul (c' j) (ratio j)))
        else c' ⟨i.val - 1, by omega⟩
      have hc_skip : ∀ j : Fin (N + 1), c (skip j) = c' j := by
        intro j
        dsimp [skip, c]
        by_cases hj : j.val < i0.val
        · simp [hj]
        · have h1 : ¬ (j.val + 1 < i0.val) := by omega
          have h2 : ¬ (j.val + 1 = i0.val) := by omega
          simp only [hj, ite_false, h1, h2, dite_false]
          exact congrArg c' (Fin.ext (Nat.add_sub_cancel j.val 1))
      have hc_i0 : c i0 = CRing.neg (CRing.finSum (fun j : Fin (N + 1) => CRing.mul (c' j) (ratio j))) := by
        simp [c]
      refine ⟨c, ⟨skip k0, by rw [hc_skip]; exact hk0⟩, ?_⟩
      -- Show ∑_{i : Fin (N+2)} ι(c i) * v i = ∑_{j : Fin (N+1)} ι(c' j) * v' j = 0
      -- Express ∑_{i : Fin (N+2)} f i = f i0 + ∑_{j : Fin (N+1)} f (skip j)
      have hsplit_i0 : ∀ (f : Fin (N + 2) → A),
          CRing.finSum f = CRing.add (f i0) (CRing.finSum (fun j : Fin (N + 1) => f (skip j))) := by
        intro f
        -- Bijection Fin (N + 2) ↔ Fin (N + 2) moving i0 to 0 and skip j to j + 1
        let σ : Fin (N + 2) → Fin (N + 2) := fun i =>
          if h0 : i.val = 0 then i0
          else skip ⟨i.val - 1, by omega⟩
        let τ : Fin (N + 2) → Fin (N + 2) := fun i =>
          if hlt : i.val < i0.val then ⟨i.val + 1, by omega⟩
          else if heq : i.val = i0.val then ⟨0, Nat.zero_lt_succ (N + 1)⟩
          else ⟨i.val, i.isLt⟩
        have hστ : ∀ i : Fin (N + 2), σ (τ i) = i := by
          intro i
          apply Fin.ext
          dsimp only [σ, τ, skip]
          by_cases h1 : i.val < i0.val
          · simp only [h1, dite_true]
            have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne, dite_false]
            have hlt' : i.val + 1 - 1 < i0.val := by omega
            simp only [hlt', ite_true]
            omega
          · simp only [h1, dite_false]
            by_cases h2 : i.val = i0.val
            · simp only [h2, dite_true]
            · simp only [h2, dite_false]
              have hne : i.val ≠ 0 := by omega
              simp only [hne, dite_false]
              have hlt' : ¬ (i.val - 1 < i0.val) := by omega
              simp only [hlt', ite_false]
              omega
        have hτσ : ∀ i : Fin (N + 2), τ (σ i) = i := by
          intro i
          apply Fin.ext
          dsimp only [σ, τ, skip]
          by_cases h0 : i.val = 0
          · simp only [h0, dite_true, Nat.lt_irrefl, dite_false]
          · simp only [h0, dite_false]
            by_cases hlt : i.val - 1 < i0.val
            · simp only [hlt, ite_true, dite_true]
              omega
            · simp only [hlt, ite_false]
              have h1 : ¬ (i.val - 1 + 1 < i0.val) := by omega
              have h2 : ¬ (i.val - 1 + 1 = i0.val) := by omega
              simp only [h1, h2, dite_false]
              omega
        rw [← CRing.finSum_bijection σ τ hστ hτσ f, CRing.finSum_succ_first]
        apply congrArg (CRing.add _)
        apply CRing.finSum_congr; intro j
        dsimp only [σ]
        have hne : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
        rw [dite_eq_right (fun hc => absurd hc hne)]
        exact congrArg (fun k => f (skip k)) (Fin.ext (Nat.add_sub_cancel j.val 1))
      rw [hsplit_i0 (fun i => CRing.mul (ι.toFun (c i)) (v i))]
      rw [hc_i0, ι.map_neg, ι.map_finSum, CRing.neg_mul, ← CRing.finSum_mul_right]
      have hterm : CRing.finSum (fun j : Fin (N + 1) =>
          CRing.mul (ι.toFun (c (skip j))) (v (skip j))) =
          CRing.finSum (fun j : Fin (N + 1) =>
            CRing.mul (ι.toFun (c' j)) (v (skip j))) :=
        CRing.finSum_congr (fun j => by rw [hc_skip])
      rw [hterm, ← CRing.finSum_neg, CRing.add_comm, ← CRing.finSum_add]
      rw [← hsum']
      apply CRing.finSum_congr; intro j
      dsimp [v']
      rw [CRing.mul_sub, ι.map_mul, CRing.mul_assoc]
      rfl

/-! ### Closure Properties of Algebraic Elements -/

def listOfFin {R : Type u} : {n : Nat} → (Fin n → R) → List R
  | 0, _ => []
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ :: listOfFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem mem_listOfFin {R : Type u} {n : Nat} (f : Fin n → R) (i : Fin n) :
    f i ∈ listOfFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases h : i.val with
    | zero =>
      have hi : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h
      rw [hi]; exact List.Mem.head _
    | succ m =>
      have hm : m < k := by have := i.isLt; omega
      have hi : i = ⟨m + 1, Nat.succ_lt_succ hm⟩ := Fin.ext h
      rw [hi]
      exact List.Mem.tail _ (ih (fun j : Fin k => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨m, hm⟩)

theorem polyEval_listOfFin {K : Type u} {A : Type v} [CRing K] [CRing A]
    (ι : RingHom K A) {n : Nat} (f : Fin n → K) (x : A) :
    polyEval ι (listOfFin f) x =
    CRing.finSum (fun i : Fin n => CRing.mul (ι.toFun (f i)) (CRing.npow x i.val)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [listOfFin, polyEval]
    rw [ih, CRing.finSum_succ_first]
    simp only [CRing.npow_zero, CRing.mul_one]
    apply congrArg (CRing.add _)
    rw [← CRing.finSum_mul_left]
    apply CRing.finSum_congr; intro i
    rw [CRing.npow_succ, CRing.mul_comm x (CRing.mul _ _), CRing.mul_assoc]

theorem isAlgebraic_of_span_powers {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) (x : A) (N : Nat) (w : Fin N → A)
    (hspan : ∀ k : Nat, ∃ α : Fin N → K,
      CRing.npow x k = CRing.finSum (fun j => CRing.mul (ι.toFun (α j)) (w j))) :
    IsAlgebraic ι x := by
  rcases fin_span_dep ι N w (fun i : Fin (N + 1) => CRing.npow x i.val) (fun i => hspan i.val) with
    ⟨c, ⟨i0, hi0⟩, hsum⟩
  refine ⟨listOfFin c, ⟨c i0, mem_listOfFin c i0, hi0⟩, ?_⟩
  rw [polyEval_listOfFin]
  exact hsum

theorem isAlgebraic_of_finite_span {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) (N : Nat) (w : Fin N → A)
    (hspan : ∀ y : A, ∃ α : Fin N → K,
      y = CRing.finSum (fun j => CRing.mul (ι.toFun (α j)) (w j))) (x : A) :
    IsAlgebraic ι x :=
  isAlgebraic_of_span_powers ι x N w (fun k => hspan (CRing.npow x k))

/-- If `x` is algebraic over `K`, then all powers of `x` lie in the `K`-span of `1, x, ..., x^(d-1)`. -/
theorem span_powers_of_isAlgebraic {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {x : A} (hx : IsAlgebraic ι x) :
    ∃ d : Nat, 1 ≤ d ∧ ∀ k : Nat, ∃ α : Fin d → K,
      CRing.npow x k = CRing.finSum (fun j : Fin d => CRing.mul (ι.toFun (α j)) (CRing.npow x j.val)) := by
  rcases hx with ⟨p, hp, heval⟩
  have htp : trim p ≠ [] := (trim_ne_nil_iff_nonzero p).mpr hp
  have hteval : polyEval ι (trim p) x = CRing.zero := by rw [polyEval_trim]; exact heval
  let m := (trim p).length
  have hm1 : 1 ≤ m := by
    cases h : trim p with | nil => exact absurd h htp | cons _ _ => simp [m, h]
  by_cases hm_eq : m = 1
  · -- Degree 0 nonzero poly kills x ⇒ 1 = 0 in A, so A is trivial!
    have hc0 : coeff (trim p) 0 ≠ CRing.zero := by
      have hlast := coeff_trim_last_ne_zero p htp
      rw [show (trim p).length - 1 = 0 by omega] at hlast
      exact hlast
    have h1 : trim p = [coeff (trim p) 0] := by
      cases h : trim p with
      | nil => exact absurd h htp
      | cons a as =>
        cases as with
        | nil => rfl
        | cons b bs =>
          have hlen : m = (a :: b :: bs).length := by simp [m, h]
          simp at hlen; omega
    rw [h1] at hteval
    simp only [polyEval, CRing.mul_zero, CRing.add_zero] at hteval
    have hone0 : (CRing.one : A) = CRing.zero := by
      calc
        CRing.one = ι.toFun CRing.one := ι.map_one.symm
        _ = ι.toFun (CRing.mul (coeff (trim p) 0) (Field.inv (coeff (trim p) 0))) := by
              rw [Field.mul_inv_cancel _ hc0]
        _ = CRing.mul (ι.toFun (coeff (trim p) 0)) (ι.toFun (Field.inv (coeff (trim p) 0))) :=
              ι.map_mul _ _
        _ = CRing.zero := by rw [hteval, CRing.zero_mul]
    refine ⟨1, Nat.le_refl 1, fun k => ⟨fun _ => CRing.zero, ?_⟩⟩
    have htriv : ∀ y : A, y = CRing.zero := fun y => by
      rw [← CRing.mul_one y, hone0, CRing.mul_zero]
    rw [htriv (CRing.npow x k), htriv (CRing.finSum _)]
  · -- m ≥ 2, so d = m - 1 ≥ 1
    let d := m - 1
    have hd1 : 1 ≤ d := by omega
    have hlead : coeff (trim p) d ≠ CRing.zero := coeff_trim_last_ne_zero p htp
    -- Express polyEval ι (trim p) x as finSum over Fin (d + 1)
    have hpoly_sum : ∀ (q : List K),
        polyEval ι q x =
        CRing.finSum (fun j : Fin q.length => CRing.mul (ι.toFun (coeff q j.val)) (CRing.npow x j.val)) := by
      intro q
      induction q with
      | nil => rfl
      | cons a as ih =>
        simp only [polyEval, List.length]
        rw [ih, CRing.finSum_succ_first]
        simp only [coeff, CRing.npow_zero, CRing.mul_one]
        apply congrArg (CRing.add _)
        rw [← CRing.finSum_mul_left]
        apply CRing.finSum_congr; intro j
        rw [CRing.npow_succ, CRing.mul_comm x (CRing.mul _ _), CRing.mul_assoc]
    -- Therefore x^d = -lead⁻¹ * ∑_{j < d} coeff_j * x^j
    have hxd : ∃ β : Fin d → K,
        CRing.npow x d = CRing.finSum (fun j : Fin d => CRing.mul (ι.toFun (β j)) (CRing.npow x j.val)) := by
      have hs := hpoly_sum (trim p)
      rw [hteval] at hs
      have hml : (trim p).length = d + 1 := by omega
      rw [CRing.finSum_cast hml] at hs
      simp only [CRing.finSum] at hs
      -- 0 = (∑_{j < d} ι(c_j) * x^j) + ι(lead) * x^d
      let invL := Field.inv (coeff (trim p) d)
      refine ⟨fun j => CRing.neg (CRing.mul invL (coeff (trim p) j.val)), ?_⟩
      have hmul := congrArg (CRing.mul (ι.toFun invL)) hs.symm
      rw [CRing.mul_zero, CRing.left_distrib, ← CRing.mul_assoc, ← ι.map_mul] at hmul
      have hinv : CRing.mul invL (coeff (trim p) d) = CRing.one := Field.inv_mul_cancel hlead
      rw [hinv, ι.map_one, CRing.one_mul] at hmul
      have hneg := CRing.neg_eq_of_add_eq_zero hmul
      rw [← hneg, ← CRing.finSum_mul_left, ← CRing.finSum_neg]
      apply CRing.finSum_congr; intro j
      rw [ι.map_neg, ι.map_mul, CRing.neg_mul, CRing.mul_assoc]
    rcases hxd with ⟨β, hβ⟩
    refine ⟨d, hd1, fun k => ?_⟩
    induction k with
    | zero =>
      refine ⟨fun j => if j.val = 0 then CRing.one else CRing.zero, ?_⟩
      rw [CRing.finSum_single ⟨0, hd1⟩]
      · simp [CRing.npow_zero, ι.map_one, CRing.one_mul]
      · intro j hj
        have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hne, ι.map_zero, CRing.zero_mul]
    | succ k ihk =>
      rcases ihk with ⟨α, hα⟩
      rw [CRing.npow_succ, hα, ← CRing.finSum_mul_right]
      -- Each term ι(α j) * x^(j+1): if j + 1 < d, already in basis; if j + 1 = d, substitute hβ!
      let α' : Fin d → K := fun j =>
        let shiftTerm := if h : 0 < j.val then α ⟨j.val - 1, by omega⟩ else CRing.zero
        CRing.add shiftTerm (CRing.mul (α ⟨d - 1, by omega⟩) (β j))
      refine ⟨α', ?_⟩
      -- Split ∑_{j : Fin d} into j < d - 1 and j = d - 1
      have hd_eq : d = (d - 1) + 1 := by omega
      rw [CRing.finSum_cast hd_eq]
      simp only [CRing.finSum]
      have hlast : CRing.mul (CRing.mul (ι.toFun (α ⟨d - 1, by omega⟩)) (CRing.npow x (d - 1))) x =
                   CRing.finSum (fun j : Fin d =>
                     CRing.mul (ι.toFun (CRing.mul (α ⟨d - 1, by omega⟩) (β j))) (CRing.npow x j.val)) := by
        rw [CRing.mul_assoc]
        have hpow : CRing.mul (CRing.npow x (d - 1)) x = CRing.npow x d := by
          rw [← CRing.npow_succ, show d - 1 + 1 = d by omega]
        rw [hpow, hβ, ← CRing.finSum_mul_left]
        apply CRing.finSum_congr; intro j
        rw [ι.map_mul, CRing.mul_assoc]
      have hfirst : CRing.finSum (fun j : Fin (d - 1) =>
          CRing.mul (CRing.mul (ι.toFun (α ⟨j.val, by omega⟩)) (CRing.npow x j.val)) x) =
          CRing.finSum (fun j : Fin d =>
            CRing.mul (ι.toFun (if h : 0 < j.val then α ⟨j.val - 1, by omega⟩ else CRing.zero))
                      (CRing.npow x j.val)) := by
        rw [CRing.finSum_cast (show d = (d - 1) + 1 by omega), CRing.finSum_succ_first]
        simp only [Nat.lt_irrefl, dite_false, ι.map_zero, CRing.zero_mul, CRing.zero_add]
        apply CRing.finSum_congr; intro j
        have hpos : 0 < j.val + 1 := Nat.succ_pos j.val
        simp only [hpos, dite_true, Nat.add_sub_cancel]
        rw [CRing.mul_assoc, ← CRing.npow_succ]
      rw [hfirst, hlast, ← CRing.finSum_add]
      apply CRing.finSum_congr; intro j
      dsimp [α']
      rw [ι.map_add, CRing.right_distrib]

theorem isAlgebraic_map {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) (c : K) : IsAlgebraic ι (ι.toFun c) := by
  refine ⟨[CRing.neg c, CRing.one], ⟨CRing.one, List.Mem.tail _ (List.Mem.head _), Field.one_ne_zero⟩, ?_⟩
  simp [polyEval, ι.map_neg, ι.map_one, CRing.mul_zero, CRing.add_zero, CRing.mul_one, CRing.neg_add_cancel]

theorem isAlgebraic_zero {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) : IsAlgebraic ι CRing.zero := by
  rw [← ι.map_zero]; exact isAlgebraic_map ι CRing.zero

theorem isAlgebraic_one {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) : IsAlgebraic ι CRing.one := by
  rw [← ι.map_one]; exact isAlgebraic_map ι CRing.one

/-- Helper: if `x` and `y` have finite power-spans, then any element of `K[x, y]`
    (such as `x + y`, `x - y`, `x * y`, `-x`) is algebraic over `K`. -/
theorem span_prod_closed {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {dx dy : Nat} {x y : A}
    (hx : ∀ k, ∃ α : Fin dx → K, CRing.npow x k = CRing.finSum (fun i => CRing.mul (ι.toFun (α i)) (CRing.npow x i.val)))
    (hy : ∀ k, ∃ β : Fin dy → K, CRing.npow y k = CRing.finSum (fun j => CRing.mul (ι.toFun (β j)) (CRing.npow y j.val)))
    (_hdx : 0 < dx) (hdy : 0 < dy) :
    let w : Fin (dx * dy) → A := fun idx =>
      CRing.mul (CRing.npow x (idx.val / dy)) (CRing.npow y (idx.val % dy))
    (∃ α : Fin (dx * dy) → K, CRing.one = CRing.finSum (fun idx => CRing.mul (ι.toFun (α idx)) (w idx))) ∧
    (∀ u v : A,
      (∃ α : Fin (dx * dy) → K, u = CRing.finSum (fun idx => CRing.mul (ι.toFun (α idx)) (w idx))) →
      (∃ β : Fin (dx * dy) → K, v = CRing.finSum (fun idx => CRing.mul (ι.toFun (β idx)) (w idx))) →
      (∃ γ : Fin (dx * dy) → K, CRing.add u v = CRing.finSum (fun idx => CRing.mul (ι.toFun (γ idx)) (w idx))) ∧
      (∃ γ : Fin (dx * dy) → K, CRing.mul u v = CRing.finSum (fun idx => CRing.mul (ι.toFun (γ idx)) (w idx)))) := by
  intro w
  -- Helper: any x^a * y^b lies in span of w
  have hmono : ∀ a b : Nat, ∃ γ : Fin (dx * dy) → K,
      CRing.mul (CRing.npow x a) (CRing.npow y b) =
      CRing.finSum (fun idx => CRing.mul (ι.toFun (γ idx)) (w idx)) := by
    intro a b
    rcases hx a with ⟨α, hα⟩
    rcases hy b with ⟨β, hβ⟩
    refine ⟨fun idx => CRing.mul (α ⟨idx.val / dy, Nat.div_lt_of_lt_mul (Nat.mul_comm dx dy ▸ idx.isLt)⟩)
                                 (β ⟨idx.val % dy, Nat.mod_lt idx.val hdy⟩), ?_⟩
    rw [hα, hβ]
    rw [CRing.finSum_mul_split (q := dx) (m := dy)]
    rw [CRing.finSum_comm]
    rw [← CRing.finSum_mul_right]
    apply CRing.finSum_congr; intro i
    rw [← CRing.finSum_mul_left]
    apply CRing.finSum_congr; intro j
    dsimp [w]
    have hdiv : (j.val + i.val * dy) / dy = i.val := by
      rw [Nat.add_mul_div_right _ _ hdy, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (j.val + i.val * dy) % dy = j.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    simp only [hdiv, hmod, ι.map_mul]
    rw [CRing.mul_assoc, ← CRing.mul_assoc (CRing.npow x i.val),
        CRing.mul_comm (CRing.npow x i.val) (ι.toFun (β j)),
        CRing.mul_assoc (ι.toFun (β j)), ← CRing.mul_assoc]
  constructor
  · have h0 := hmono 0 0
    simp only [CRing.npow_zero, CRing.one_mul] at h0
    exact h0
  · intro u v ⟨α, hα⟩ ⟨β, hβ⟩
    constructor
    · refine ⟨fun idx => CRing.add (α idx) (β idx), ?_⟩
      rw [hα, hβ, ← CRing.finSum_add]
      apply CRing.finSum_congr; intro idx
      rw [ι.map_add, CRing.right_distrib]
    · -- Expand u * v = ∑_i ∑_j α_i β_j * (w_i * w_j)
      have hpair : ∀ i j : Fin (dx * dy), ∃ γ : Fin (dx * dy) → K,
          CRing.mul (w i) (w j) = CRing.finSum (fun idx => CRing.mul (ι.toFun (γ idx)) (w idx)) := by
        intro i j
        dsimp [w]
        have heq : CRing.mul (CRing.mul (CRing.npow x (i.val / dy)) (CRing.npow y (i.val % dy)))
                             (CRing.mul (CRing.npow x (j.val / dy)) (CRing.npow y (j.val % dy))) =
                   CRing.mul (CRing.npow x (i.val / dy + j.val / dy))
                             (CRing.npow y (i.val % dy + j.val % dy)) := by
          rw [CRing.npow_add, CRing.npow_add, CRing.mul_assoc, ← CRing.mul_assoc (CRing.npow y (i.val % dy)),
              CRing.mul_comm (CRing.npow y (i.val % dy)) (CRing.npow x (j.val / dy)),
              CRing.mul_assoc (CRing.npow x (j.val / dy)), ← CRing.mul_assoc]
        rw [heq]
        exact hmono _ _
      let cmat : Fin (dx * dy) → Fin (dx * dy) → Fin (dx * dy) → K :=
        fun i j => Classical.choose (hpair i j)
      have hcmat : ∀ i j, CRing.mul (w i) (w j) =
          CRing.finSum (fun idx => CRing.mul (ι.toFun (cmat i j idx)) (w idx)) :=
        fun i j => Classical.choose_spec (hpair i j)
      refine ⟨fun idx => CRing.finSum (fun i => CRing.finSum (fun j =>
                CRing.mul (CRing.mul (α i) (β j)) (cmat i j idx))), ?_⟩
      rw [hα, hβ, ← CRing.finSum_mul_right]
      have hL : CRing.finSum (fun i => CRing.mul (CRing.mul (ι.toFun (α i)) (w i))
                  (CRing.finSum (fun j => CRing.mul (ι.toFun (β j)) (w j)))) =
                CRing.finSum (fun i => CRing.finSum (fun j => CRing.finSum (fun idx =>
                  CRing.mul (ι.toFun (CRing.mul (CRing.mul (α i) (β j)) (cmat i j idx))) (w idx)))) := by
        apply CRing.finSum_congr; intro i
        rw [← CRing.finSum_mul_left]
        apply CRing.finSum_congr; intro j
        have hrearr : CRing.mul (CRing.mul (ι.toFun (α i)) (w i)) (CRing.mul (ι.toFun (β j)) (w j)) =
                      CRing.mul (CRing.mul (ι.toFun (α i)) (ι.toFun (β j))) (CRing.mul (w i) (w j)) := by
          rw [CRing.mul_assoc, ← CRing.mul_assoc (w i), CRing.mul_comm (w i) (ι.toFun (β j)),
              CRing.mul_assoc (ι.toFun (β j)), ← CRing.mul_assoc]
        rw [hrearr, hcmat i j, ← CRing.finSum_mul_left]
        apply CRing.finSum_congr; intro idx
        rw [ι.map_mul, ι.map_mul, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      rw [hL]
      have hcomm1 : CRing.finSum (fun i => CRing.finSum (fun j => CRing.finSum (fun idx =>
            CRing.mul (ι.toFun (CRing.mul (CRing.mul (α i) (β j)) (cmat i j idx))) (w idx)))) =
          CRing.finSum (fun idx => CRing.finSum (fun i => CRing.finSum (fun j =>
            CRing.mul (ι.toFun (CRing.mul (CRing.mul (α i) (β j)) (cmat i j idx))) (w idx)))) := by
        rw [CRing.finSum_congr (fun i => CRing.finSum_comm _)]
        rw [CRing.finSum_comm]
      rw [hcomm1]
      apply CRing.finSum_congr; intro idx
      rw [ι.map_finSum, ← CRing.finSum_mul_right]
      apply CRing.finSum_congr; intro i
      rw [ι.map_finSum, ← CRing.finSum_mul_right]

theorem isAlgebraic_add {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {x y : A} (hx : IsAlgebraic ι x) (hy : IsAlgebraic ι y) :
    IsAlgebraic ι (CRing.add x y) := by
  rcases span_powers_of_isAlgebraic ι hx with ⟨dx, hdx, hsx⟩
  rcases span_powers_of_isAlgebraic ι hy with ⟨dy, hdy, hsy⟩
  have hcl := span_prod_closed ι hsx hsy hdx hdy
  let w : Fin (dx * dy) → A := fun idx =>
    CRing.mul (CRing.npow x (idx.val / dy)) (CRing.npow y (idx.val % dy))
  have hx_in : ∃ α : Fin (dx * dy) → K, x = CRing.finSum (fun idx => CRing.mul (ι.toFun (α idx)) (w idx)) := by
    rcases hsx 1 with ⟨α, hα⟩
    rcases hsy 0 with ⟨β, hβ⟩
    rw [CRing.npow_one] at hα
    rw [CRing.npow_zero] at hβ
    have h1 : x = CRing.mul x CRing.one := (CRing.mul_one x).symm
    -- Use hmono directly via mul with 1: actually x = x^1 * y^0
    refine ⟨fun idx => CRing.mul (α ⟨idx.val / dy, Nat.div_lt_of_lt_mul (Nat.mul_comm dx dy ▸ idx.isLt)⟩)
                                 (β ⟨idx.val % dy, Nat.mod_lt idx.val hdy⟩), ?_⟩
    rw [h1, hα, hβ]
    rw [CRing.finSum_mul_split (q := dx) (m := dy), CRing.finSum_comm, ← CRing.finSum_mul_right]
    apply CRing.finSum_congr; intro i
    rw [← CRing.finSum_mul_left]
    apply CRing.finSum_congr; intro j
    dsimp [w]
    have hdiv : (j.val + i.val * dy) / dy = i.val := by
      rw [Nat.add_mul_div_right _ _ hdy, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (j.val + i.val * dy) % dy = j.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    simp only [hdiv, hmod, ι.map_mul]
    rw [CRing.mul_assoc, ← CRing.mul_assoc (CRing.npow x i.val),
        CRing.mul_comm (CRing.npow x i.val) (ι.toFun (β j)),
        CRing.mul_assoc (ι.toFun (β j)), ← CRing.mul_assoc]
  have hy_in : ∃ α : Fin (dx * dy) → K, y = CRing.finSum (fun idx => CRing.mul (ι.toFun (α idx)) (w idx)) := by
    rcases hsx 0 with ⟨α, hα⟩
    rcases hsy 1 with ⟨β, hβ⟩
    rw [CRing.npow_zero] at hα
    rw [CRing.npow_one] at hβ
    have h1 : y = CRing.mul CRing.one y := (CRing.one_mul y).symm
    refine ⟨fun idx => CRing.mul (α ⟨idx.val / dy, Nat.div_lt_of_lt_mul (Nat.mul_comm dx dy ▸ idx.isLt)⟩)
                                 (β ⟨idx.val % dy, Nat.mod_lt idx.val hdy⟩), ?_⟩
    rw [h1, hα, hβ]
    rw [CRing.finSum_mul_split (q := dx) (m := dy), CRing.finSum_comm, ← CRing.finSum_mul_right]
    apply CRing.finSum_congr; intro i
    rw [← CRing.finSum_mul_left]
    apply CRing.finSum_congr; intro j
    dsimp [w]
    have hdiv : (j.val + i.val * dy) / dy = i.val := by
      rw [Nat.add_mul_div_right _ _ hdy, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (j.val + i.val * dy) % dy = j.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    simp only [hdiv, hmod, ι.map_mul]
    rw [CRing.mul_assoc, ← CRing.mul_assoc (CRing.npow x i.val),
        CRing.mul_comm (CRing.npow x i.val) (ι.toFun (β j)),
        CRing.mul_assoc (ι.toFun (β j)), ← CRing.mul_assoc]
  have hxy_in := (hcl.2 x y hx_in hy_in).1
  apply isAlgebraic_of_span_powers ι (CRing.add x y) (dx * dy) w
  intro k
  induction k with
  | zero => exact hcl.1
  | succ k ihk => exact (hcl.2 _ _ ihk hxy_in).2

theorem isAlgebraic_mul {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {x y : A} (hx : IsAlgebraic ι x) (hy : IsAlgebraic ι y) :
    IsAlgebraic ι (CRing.mul x y) := by
  rcases span_powers_of_isAlgebraic ι hx with ⟨dx, hdx, hsx⟩
  rcases span_powers_of_isAlgebraic ι hy with ⟨dy, hdy, hsy⟩
  have hcl := span_prod_closed ι hsx hsy hdx hdy
  let w : Fin (dx * dy) → A := fun idx =>
    CRing.mul (CRing.npow x (idx.val / dy)) (CRing.npow y (idx.val % dy))
  apply isAlgebraic_of_span_powers ι (CRing.mul x y) (dx * dy) w
  intro k
  rw [CRing.mul_npow]
  rcases hsx k with ⟨α, hα⟩
  rcases hsy k with ⟨β, hβ⟩
  refine ⟨fun idx => CRing.mul (α ⟨idx.val / dy, Nat.div_lt_of_lt_mul (Nat.mul_comm dx dy ▸ idx.isLt)⟩)
                               (β ⟨idx.val % dy, Nat.mod_lt idx.val hdy⟩), ?_⟩
  rw [hα, hβ]
  rw [CRing.finSum_mul_split (q := dx) (m := dy), CRing.finSum_comm, ← CRing.finSum_mul_right]
  apply CRing.finSum_congr; intro i
  rw [← CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro j
  dsimp [w]
  have hdiv : (j.val + i.val * dy) / dy = i.val := by
    rw [Nat.add_mul_div_right _ _ hdy, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (j.val + i.val * dy) % dy = j.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod, ι.map_mul]
  rw [CRing.mul_assoc, ← CRing.mul_assoc (CRing.npow x i.val),
      CRing.mul_comm (CRing.npow x i.val) (ι.toFun (β j)),
      CRing.mul_assoc (ι.toFun (β j)), ← CRing.mul_assoc]

theorem isAlgebraic_neg {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {x : A} (hx : IsAlgebraic ι x) :
    IsAlgebraic ι (CRing.neg x) := by
  have heq : CRing.neg x = CRing.mul (ι.toFun (CRing.neg CRing.one)) x := by
    rw [ι.map_neg, ι.map_one, CRing.neg_mul, CRing.one_mul]
  rw [heq]
  exact isAlgebraic_mul ι (isAlgebraic_map ι (CRing.neg CRing.one)) hx

theorem isAlgebraic_sub {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {x y : A} (hx : IsAlgebraic ι x) (hy : IsAlgebraic ι y) :
    IsAlgebraic ι (CRing.sub x y) :=
  isAlgebraic_add ι hx (isAlgebraic_neg ι hy)

theorem isAlgebraic_finSum {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {n : Nat} {f : Fin n → A} (hf : ∀ i, IsAlgebraic ι (f i)) :
    IsAlgebraic ι (CRing.finSum f) := by
  induction n with
  | zero => exact isAlgebraic_zero ι
  | succ k ih =>
    simp only [CRing.finSum]
    exact isAlgebraic_add ι (ih (fun i => hf _)) (hf _)

theorem isAlgebraic_of_mul_unit {K : Type u} {A : Type v} [Field K] [CRing A]
    (ι : RingHom K A) {c : K} (hc : c ≠ CRing.zero) {x : A}
    (h : IsAlgebraic ι (CRing.mul (ι.toFun c) x)) : IsAlgebraic ι x := by
  have heq : x = CRing.mul (ι.toFun (Field.inv c)) (CRing.mul (ι.toFun c) x) := by
    rw [← CRing.mul_assoc, ← ι.map_mul, Field.inv_mul_cancel hc, ι.map_one, CRing.one_mul]
  rw [heq]
  exact isAlgebraic_mul ι (isAlgebraic_map ι (Field.inv c)) h

theorem isAlgebraic_of_field_comp {K : Type u} {F : Type v} {E : Type w}
    [Field K] [Field F] [Field E] (ι : RingHom K F) (f : RingHom F E) {a : F}
    (h : IsAlgebraic (RingHom.comp f ι) (f.toFun a)) : IsAlgebraic ι a := by
  rcases h with ⟨p, hp, heval⟩
  refine ⟨p, hp, ?_⟩
  apply RingHom.injective_of_field f
  rw [polyEval_comp, f.map_zero]
  exact heval

/-! ### Monic Divisors of `K[T]`-Polynomials Have `K`-Algebraic Coefficients -/

theorem polyDvd_trans {F : Type u} [Field F] {a b c : List F}
    (hab : PolyDvd a b) (hbc : PolyDvd b c) : PolyDvd a c := by
  rcases hab with ⟨q1, hq1⟩
  rcases hbc with ⟨q2, hq2⟩
  refine ⟨polyMul q2 q1, ?_⟩
  rw [← hq2]
  apply trim_eq_of_coeff; intro i
  rw [polyMul_assoc_coeff, coeff_polyMul, coeff_polyMul]
  apply CRing.finSum_congr; intro j
  have h1 : coeff (polyMul q1 a) (i - j.val) = coeff b (i - j.val) := by
    rw [← coeff_trim, hq1, coeff_trim]
  rw [h1]

theorem polyDvd_mapPoly {F : Type u} {E : Type v} [Field F] [Field E]
    (f : RingHom F E) {a b : List F} (h : PolyDvd a b) :
    PolyDvd (mapPoly f a) (mapPoly f b) := by
  rcases h with ⟨q, hq⟩
  refine ⟨mapPoly f q, ?_⟩
  apply trim_eq_of_coeff; intro i
  rw [coeff_polyMul, coeff_mapPoly]
  have hqi : coeff (polyMul q a) i = coeff b i := by rw [← coeff_trim, hq, coeff_trim]
  rw [← hqi, coeff_polyMul, f.map_finSum]
  apply CRing.finSum_congr; intro j
  rw [f.map_mul, coeff_mapPoly, coeff_mapPoly]

theorem mapPoly_comp {K : Type u} {F : Type v} {E : Type w} [CRing K] [CRing F] [CRing E]
    (ι : RingHom K F) (f : RingHom F E) (p : List K) :
    mapPoly f (mapPoly ι p) = mapPoly (RingHom.comp f ι) p := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [mapPoly, ih, RingHom.comp]

theorem monic_dvd_alg_coeffs {K : Type u} [Field K] :
    ∀ d : Nat, ∀ (F : Type v) [Field F] (ι : RingHom K F) (h : List F) (H : List K),
      Monic h → (trim h).length = d + 1 → NonzeroPoly H →
      PolyDvd h (mapPoly ι H) →
      ∀ i : Nat, IsAlgebraic ι (coeff (trim h) i) := by
  intro d
  -- Strong induction on d
  suffices hstrong : ∀ D : Nat, ∀ d ≤ D,
      ∀ (F : Type v) [Field F] (ι : RingHom K F) (h : List F) (H : List K),
        Monic h → (trim h).length = d + 1 → NonzeroPoly H →
        PolyDvd h (mapPoly ι H) →
        ∀ i : Nat, IsAlgebraic ι (coeff (trim h) i) from
    fun F _ ι h H hm hl hH hdvd i => hstrong d d (Nat.le_refl d) F ι h H hm hl hH hdvd i
  intro D
  induction D with
  | zero =>
    intro d hd F _ ι h H hm hl _ _ i
    have hd0 : d = 0 := by omega
    subst hd0
    cases i with
    | zero =>
      have hc : coeff (trim h) 0 = CRing.one := by
        have := hm.2; rw [hl] at this; exact this
      rw [hc]; exact isAlgebraic_one ι
    | succ i =>
      rw [coeff_eq_zero_of_ge (trim h) (by omega)]
      exact isAlgebraic_zero ι
  | succ D ih =>
    intro d hd F _ ι h H hm hl hH hdvd i
    by_cases hd0 : d = 0
    · exact ih 0 (Nat.zero_le D) F ι h H hm (by omega) hH hdvd i
    · have hlen2 : 2 ≤ (trim h).length := by omega
      by_cases hirr : Irreducible h
      · -- Case 1: h is irreducible over F -> pass to E = QuotField F h hirr (still in Type v!)
        let E := QuotField F h hirr
        let emb : RingHom F E := quotEmbed hirr
        let ι' : RingHom K E := RingHom.comp emb ι
        let α : E := quotRoot hirr
        -- Step 1: α is algebraic over K (H(α) = 0)
        have hα_alg : IsAlgebraic ι' α := by
          refine ⟨H, hH, ?_⟩
          rw [← polyEval_mapPoly ι emb H α]
          rcases hdvd with ⟨q, hq⟩
          have hcoeff : ∀ j, coeff (mapPoly ι H) j = coeff (polyMul q h) j := by
            intro j; rw [← coeff_trim, ← hq, coeff_trim]
          rw [polyEval_eq_of_coeff emb hcoeff α, polyEval_polyMul, polyEval_quotRoot_zero hirr,
              CRing.mul_zero]
        -- Step 2: Divide mapPoly emb (trim h) by [-α, 1] in E[T]
        let lin : List E := [CRing.neg α, CRing.one]
        have hlin_trim : trim lin = lin := by
          open Classical in
          simp [lin, trim, Field.one_ne_zero]
        have hlin_ne : trim lin ≠ [] := by rw [hlin_trim]; exact List.cons_ne_nil _ _
        have hlin_len : (trim lin).length = 2 := by rw [hlin_trim]; rfl
        rcases polyDivMod_exists lin hlin_ne (trim (mapPoly emb (trim h))).length
                 (mapPoly emb (trim h)) (Nat.le_refl _) with ⟨q1, r1, hdiv1, hr1_len⟩
        -- Show trim r1 = [] by evaluating at α
        have hr1_zero : trim r1 = [] := by
          rw [hlin_len] at hr1_len
          have hr1_eval : polyEval (RingHom.id E) r1 α = CRing.zero := by
            have h1 := polyEval_eq_of_coeff (RingHom.id E) hdiv1 α
            rw [polyEval_polyAdd, polyEval_polyMul] at h1
            have hlin_eval : polyEval (RingHom.id E) lin α = CRing.zero := by
              simp [lin, polyEval, RingHom.id, CRing.mul_zero, CRing.add_zero,
                    CRing.mul_one, CRing.neg_add_cancel]
            have hh_eval : polyEval (RingHom.id E) (mapPoly emb (trim h)) α = CRing.zero := by
              rw [polyEval_mapPoly, show RingHom.comp (RingHom.id E) emb = emb from rfl,
                  polyEval_trim]
              exact polyEval_quotRoot_zero hirr
            rw [hh_eval, hlin_eval, CRing.mul_zero, CRing.zero_add] at h1
            exact h1.symm
          rw [← polyEval_trim] at hr1_eval
          cases htr : trim r1 with
          | nil => rfl
          | cons c cs =>
            rw [htr] at hr1_len hr1_eval
            cases cs with
            | nil =>
              simp [polyEval, RingHom.id, CRing.mul_zero, CRing.add_zero] at hr1_eval
              have hlast := coeff_trim_last_ne_zero r1 (by rw [htr]; exact List.cons_ne_nil _ _)
              rw [htr] at hlast
              exact absurd hr1_eval hlast
            | cons _ _ => simp at hr1_len; omega
        -- So mapPoly emb (trim h) = polyMul q1 lin (coeff-wise)
        have hfac : ∀ j, coeff (mapPoly emb (trim h)) j = coeff (polyMul q1 lin) j := by
          intro j
          rw [hdiv1 j, coeff_polyAdd]
          have hr0 : coeff r1 j = CRing.zero := by rw [← coeff_trim, hr1_zero]; rfl
          rw [hr0, CRing.add_zero]
        -- Length of trim (mapPoly emb (trim h)) is d + 1, and it is monic
        have hmap_len : (trim (mapPoly emb (trim h))).length = d + 1 := by
          have hle : (trim (mapPoly emb (trim h))).length ≤ d + 1 := by
            apply trim_length_le_of_coeff_zero
            intro j hj
            rw [coeff_mapPoly, coeff_eq_zero_of_ge (trim h) (by omega), emb.map_zero]
          have htop : coeff (mapPoly emb (trim h)) d = CRing.one := by
            rw [coeff_mapPoly]
            have hc1 : coeff (trim h) d = CRing.one := by
              have := hm.2; rw [hl] at this; exact this
            rw [hc1, emb.map_one]
          have hge : d + 1 ≤ (trim (mapPoly emb (trim h))).length := by
            apply Classical.byContradiction
            intro hlt
            have h0 : coeff (trim (mapPoly emb (trim h))) d = CRing.zero :=
              coeff_eq_zero_of_ge _ (by omega)
            rw [coeff_trim, htop] at h0
            exact Field.one_ne_zero h0
          omega
        have hq1_ne : trim q1 ≠ [] := by
          intro hq0
          have htop : coeff (mapPoly emb (trim h)) d = CRing.zero := by
            rw [hfac d, coeff_polyMul, ← CRing.finSum_zero (R := E) (d + 1)]
            apply CRing.finSum_congr; intro j
            have hc0 : coeff q1 j.val = CRing.zero := by rw [← coeff_trim, hq0]; rfl
            rw [hc0, CRing.zero_mul]
          have hc1 : coeff (trim h) d = CRing.one := by
            have := hm.2; rw [hl] at this; exact this
          rw [coeff_mapPoly, hc1, emb.map_one] at htop
          exact Field.one_ne_zero htop
        have hq1_len : (trim q1).length = d := by
          have hlen := trim_polyMul_length q1 lin hq1_ne hlin_ne
          rw [← trim_eq_of_coeff hfac, hmap_len, hlin_len] at hlen
          omega
        have hq1_monic : Monic q1 := by
          refine ⟨hq1_ne, ?_⟩
          have htop : coeff (polyMul q1 lin) d = CRing.one := by
            rw [← hfac d, coeff_mapPoly]
            have hc1 : coeff (trim h) d = CRing.one := by
              have := hm.2; rw [hl] at this; exact this
            rw [hc1, emb.map_one]
          rw [coeff_polyMul] at htop
          rw [CRing.finSum_single ⟨d - 1, by omega⟩] at htop
          · have hsub : d - (d - 1) = 1 := by omega
            rw [hsub] at htop
            simp only [lin, coeff, CRing.mul_one] at htop
            rw [coeff_trim, hq1_len]
            exact htop
          · intro j hj
            have hne : j.val ≠ d - 1 := fun hc => hj (Fin.ext hc)
            by_cases hlt : j.val < d - 1
            · have hl0 : coeff lin (d - j.val) = CRing.zero :=
                coeff_eq_zero_of_ge lin (by simp [lin]; omega)
              rw [hl0, CRing.mul_zero]
            · have hq0 : coeff q1 j.val = CRing.zero := by
                rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim q1) (by omega)
              rw [hq0, CRing.zero_mul]
        have hq1_dvd : PolyDvd q1 (mapPoly ι' H) := by
          have h1 : PolyDvd q1 (mapPoly emb (trim h)) :=
            ⟨lin, by rw [trim_eq_of_coeff (polyMul_comm_coeff lin q1), ← trim_eq_of_coeff hfac]⟩
          have h2 : PolyDvd (mapPoly emb (trim h)) (mapPoly emb h) := by
            refine ⟨[CRing.one], ?_⟩
            apply trim_eq_of_coeff; intro j
            rw [polyMul_one_coeff, coeff_mapPoly, coeff_trim, coeff_mapPoly]
          have h3 : PolyDvd (mapPoly emb h) (mapPoly ι' H) := by
            rw [← mapPoly_comp ι emb H]
            exact polyDvd_mapPoly emb hdvd
          exact polyDvd_trans h1 (polyDvd_trans h2 h3)
        -- Apply IH to q1 in E[T] of degree d - 1 ≤ D!
        have hq1_alg : ∀ j : Nat, IsAlgebraic ι' (coeff (trim q1) j) :=
          ih (d - 1) (by omega) E ι' q1 H hq1_monic (by omega) hH hq1_dvd
        -- Now emb(coeff (trim h) i) = coeff (polyMul q1 lin) i is algebraic over K!
        apply isAlgebraic_of_field_comp ι emb
        have hcoeff_eq : emb.toFun (coeff (trim h) i) = coeff (polyMul (trim q1) lin) i := by
          rw [← coeff_mapPoly, hfac i, coeff_polyMul, coeff_polyMul]
          apply CRing.finSum_congr; intro j; rw [coeff_trim]
        rw [hcoeff_eq, coeff_polyMul]
        apply isAlgebraic_finSum ι'
        intro j
        apply isAlgebraic_mul ι' (hq1_alg j.val)
        -- coeff lin (i - j.val) is either -α, 1, or 0
        cases hsub : i - j.val with
        | zero => exact isAlgebraic_neg ι' hα_alg
        | succ m =>
          cases m with
          | zero => exact isAlgebraic_one ι'
          | succ _ => exact isAlgebraic_zero ι'
      · -- Case 2: h is reducible over F -> factors as h = q1 * f1 with smaller degrees
        have hred : ∃ f : List F, PolyDvd f h ∧
            (trim f).length ≠ 1 ∧ (trim f).length ≠ (trim h).length := by
          apply Classical.byContradiction
          intro hno
          apply hirr
          refine ⟨hlen2, fun f hf => ?_⟩
          apply Classical.byContradiction
          intro hnor
          apply hno
          exact ⟨f, hf, fun h1 => hnor (Or.inl h1), fun h2 => hnor (Or.inr h2)⟩
        rcases hred with ⟨f, ⟨q, hqf⟩, hf1, hfh⟩
        have hth_ne : trim h ≠ [] := hm.1
        have hf_ne : trim f ≠ [] := by
          intro hf0
          apply hth_ne
          rw [← hqf, trim_eq_nil_iff]
          intro j; rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (j + 1)]
          apply CRing.finSum_congr; intro r
          have hc0 : coeff f (j - r.val) = CRing.zero := by rw [← coeff_trim, hf0]; rfl
          rw [hc0, CRing.mul_zero]
        have hq_ne : trim q ≠ [] := by
          intro hq0
          apply hth_ne
          rw [← hqf, trim_eq_nil_iff]
          intro j; rw [coeff_polyMul, ← CRing.finSum_zero (R := F) (j + 1)]
          apply CRing.finSum_congr; intro r
          have hc0 : coeff q r.val = CRing.zero := by rw [← coeff_trim, hq0]; rfl
          rw [hc0, CRing.zero_mul]
        have hlen_qf := trim_polyMul_length q f hq_ne hf_ne
        rw [hqf] at hlen_qf
        have hfp : 1 ≤ (trim f).length := by
          cases h' : trim f with | nil => exact absurd h' hf_ne | cons _ _ => simp
        have hqp : 1 ≤ (trim q).length := by
          cases h' : trim q with | nil => exact absurd h' hq_ne | cons _ _ => simp
        -- Scale f to monic f1 and q to monic q1
        let lf := coeff (trim f) ((trim f).length - 1)
        have hlf : lf ≠ CRing.zero := coeff_trim_last_ne_zero f hf_ne
        let f1 := polyScale (Field.inv lf) f
        let q1 := polyScale lf q
        have hprod1 : trim (polyMul q1 f1) = trim h := by
          rw [← hqf]
          apply trim_eq_of_coeff; intro j
          rw [coeff_polyMul, coeff_polyMul]
          apply CRing.finSum_congr; intro r
          rw [coeff_polyScale, coeff_polyScale]
          calc
            CRing.mul (CRing.mul lf (coeff q r.val)) (CRing.mul (Field.inv lf) (coeff f (j - r.val)))
                = CRing.mul (CRing.mul lf (Field.inv lf)) (CRing.mul (coeff q r.val) (coeff f (j - r.val))) := by
                    rw [CRing.mul_assoc, ← CRing.mul_assoc (coeff q r.val),
                        CRing.mul_comm (coeff q r.val) (Field.inv lf),
                        CRing.mul_assoc (Field.inv lf), ← CRing.mul_assoc]
            _ = CRing.mul (coeff q r.val) (coeff f (j - r.val)) := by
                    rw [Field.mul_inv_cancel lf hlf, CRing.one_mul]
        have hf1_len : (trim f1).length = (trim f).length := by
          have h1 : (trim f1).length ≤ (trim f).length := by
            apply trim_length_le_of_coeff_zero
            intro j hj
            rw [coeff_polyScale, ← coeff_trim f, coeff_eq_zero_of_ge (trim f) hj, CRing.mul_zero]
          have htop : coeff f1 ((trim f).length - 1) = CRing.one := by
            rw [coeff_polyScale, ← coeff_trim f]; exact Field.inv_mul_cancel hlf
          have h2 : (trim f).length ≤ (trim f1).length := by
            apply Classical.byContradiction; intro hlt
            have h0 : coeff (trim f1) ((trim f).length - 1) = CRing.zero :=
              coeff_eq_zero_of_ge (trim f1) (by omega)
            rw [coeff_trim, htop] at h0; exact Field.one_ne_zero h0
          omega
        have hf1_ne : trim f1 ≠ [] := by
          intro h0; rw [h0] at hf1_len; simp at hf1_len; omega
        have hf1_monic : Monic f1 := by
          refine ⟨hf1_ne, ?_⟩
          rw [coeff_trim, hf1_len, coeff_polyScale, ← coeff_trim f]
          exact Field.inv_mul_cancel hlf
        have hq1_len : (trim q1).length = (trim q).length := by
          have h1 : (trim q1).length ≤ (trim q).length := by
            apply trim_length_le_of_coeff_zero
            intro j hj
            rw [coeff_polyScale, ← coeff_trim q, coeff_eq_zero_of_ge (trim q) hj, CRing.mul_zero]
          have htop : coeff q1 ((trim q).length - 1) ≠ CRing.zero := by
            rw [coeff_polyScale, ← coeff_trim q]
            exact Field.mul_ne_zero hlf (coeff_trim_last_ne_zero q hq_ne)
          have h2 : (trim q).length ≤ (trim q1).length := by
            apply Classical.byContradiction; intro hlt
            have h0 : coeff (trim q1) ((trim q).length - 1) = CRing.zero :=
              coeff_eq_zero_of_ge (trim q1) (by omega)
            rw [coeff_trim] at h0; exact htop h0
          omega
        have hq1_ne : trim q1 ≠ [] := by
          intro h0; rw [h0] at hq1_len; simp at hq1_len; omega
        have hq1_monic : Monic q1 := by
          refine ⟨hq1_ne, ?_⟩
          -- lead(q1) * lead(f1) = lead(h) = 1, and lead(f1) = 1
          have htop : coeff (polyMul q1 f1) d = CRing.one := by
            rw [← coeff_trim, hprod1]
            have := hm.2; rw [hl] at this; exact this
          rw [coeff_polyMul] at htop
          have hidx : (trim q1).length - 1 < d + 1 := by omega
          rw [CRing.finSum_single ⟨(trim q1).length - 1, hidx⟩] at htop
          · have hsub : d - ((trim q1).length - 1) = (trim f1).length - 1 := by omega
            rw [hsub, ← coeff_trim q1, ← coeff_trim f1, hf1_monic.2, CRing.mul_one] at htop
            exact htop
          · intro j hj
            have hne : j.val ≠ (trim q1).length - 1 := fun hc => hj (Fin.ext hc)
            by_cases hlt : j.val < (trim q1).length - 1
            · have hf0 : coeff f1 (d - j.val) = CRing.zero := by
                rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim f1) (by omega)
              rw [hf0, CRing.mul_zero]
            · have hq0 : coeff q1 j.val = CRing.zero := by
                rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim q1) (by omega)
              rw [hq0, CRing.zero_mul]
        have hf1_dvd : PolyDvd f1 (mapPoly ι H) := polyDvd_trans ⟨q1, hprod1⟩ hdvd
        have hq1_dvd : PolyDvd q1 (mapPoly ι H) :=
          polyDvd_trans ⟨f1, by rw [trim_eq_of_coeff (polyMul_comm_coeff f1 q1)]; exact hprod1⟩ hdvd
        have hf1_alg := ih ((trim f1).length - 1) (by omega) F ι f1 H hf1_monic (by omega) hH hf1_dvd
        have hq1_alg := ih ((trim q1).length - 1) (by omega) F ι q1 H hq1_monic (by omega) hH hq1_dvd
        have hcoeff_h : coeff (trim h) i = coeff (polyMul (trim q1) (trim f1)) i := by
          rw [← hprod1, coeff_trim, coeff_polyMul, coeff_polyMul]
          apply CRing.finSum_congr; intro j; rw [coeff_trim, coeff_trim]
        rw [hcoeff_h, coeff_polyMul]
        apply isAlgebraic_finSum ι
        intro j
        exact isAlgebraic_mul ι (hq1_alg j.val) (hf1_alg (i - j.val))

end LinearDependence

/-! ## Part 4: Matrix Trace-Algebraicity Theorem (Zero Determinants!) -/

section MatrixTrace

abbrev Mat (m : Nat) (F : Type u) := Fin m → Fin m → F

def matZero {m : Nat} {F : Type u} [CRing F] : Mat m F := fun _ _ => CRing.zero

def matOne {m : Nat} {F : Type u} [CRing F] : Mat m F :=
  fun i j => if i = j then CRing.one else CRing.zero

def matAdd {m : Nat} {F : Type u} [CRing F] (A B : Mat m F) : Mat m F :=
  fun i j => CRing.add (A i j) (B i j)

def matScale {m : Nat} {F : Type u} [CRing F] (c : F) (A : Mat m F) : Mat m F :=
  fun i j => CRing.mul c (A i j)

def matMul {m : Nat} {F : Type u} [CRing F] (A B : Mat m F) : Mat m F :=
  fun i j => CRing.finSum (fun k : Fin m => CRing.mul (A i k) (B k j))

def matVec {m : Nat} {F : Type u} [CRing F] (A : Mat m F) (v : Fin m → F) : Fin m → F :=
  fun i => CRing.finSum (fun j : Fin m => CRing.mul (A i j) (v j))

def matPow {m : Nat} {F : Type u} [CRing F] (A : Mat m F) : Nat → Mat m F
  | 0 => matOne
  | k + 1 => matMul (matPow A k) A

def matEval {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat}
    (ι : RingHom K F) : List K → Mat m F → Mat m F
  | [], _ => matZero
  | c :: cs, A => matAdd (matScale (ι.toFun c) matOne) (matMul A (matEval ι cs A))

def matTrace {m : Nat} {F : Type u} [CRing F] (A : Mat m F) : F :=
  CRing.finSum (fun i : Fin m => A i i)

def stdBasis {m : Nat} {F : Type u} [CRing F] (j : Fin m) : Fin m → F :=
  fun i => if i = j then CRing.one else CRing.zero

theorem matMul_assoc {m : Nat} {F : Type u} [CRing F] (A B C : Mat m F) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp only [matMul]
  calc
    CRing.finSum (fun k => CRing.mul (CRing.finSum (fun r => CRing.mul (A i r) (B r k))) (C k j))
        = CRing.finSum (fun k => CRing.finSum (fun r => CRing.mul (CRing.mul (A i r) (B r k)) (C k j))) :=
            CRing.finSum_congr (fun k => (CRing.finSum_mul_right _ _).symm)
    _ = CRing.finSum (fun r => CRing.finSum (fun k => CRing.mul (CRing.mul (A i r) (B r k)) (C k j))) :=
            CRing.finSum_comm _
    _ = CRing.finSum (fun r => CRing.mul (A i r) (CRing.finSum (fun k => CRing.mul (B r k) (C k j)))) := by
            apply CRing.finSum_congr; intro r
            rw [← CRing.finSum_mul_left]
            apply CRing.finSum_congr; intro k
            exact CRing.mul_assoc _ _ _

theorem matOne_mul {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matMul matOne A = A := by
  funext i j
  dsimp only [matMul, matOne]
  rw [CRing.finSum_single i]
  · simp [CRing.one_mul]
  · intro k hk; simp [Ne.symm hk, CRing.zero_mul]

theorem matMul_one {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matMul A matOne = A := by
  funext i j
  dsimp only [matMul, matOne]
  rw [CRing.finSum_single j]
  · simp [CRing.mul_one]
  · intro k hk; simp [hk, CRing.mul_zero]

theorem matZero_mul {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matMul matZero A = matZero := by
  funext i j
  dsimp only [matMul, matZero]
  calc
    CRing.finSum (fun k : Fin m => CRing.mul CRing.zero (A k j))
        = CRing.finSum (fun _ : Fin m => (CRing.zero : F)) :=
            CRing.finSum_congr (fun k => CRing.zero_mul (A k j))
    _ = CRing.zero := CRing.finSum_zero m

theorem matMul_zero {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matMul A matZero = matZero := by
  funext i j
  dsimp only [matMul, matZero]
  calc
    CRing.finSum (fun k : Fin m => CRing.mul (A i k) CRing.zero)
        = CRing.finSum (fun _ : Fin m => (CRing.zero : F)) :=
            CRing.finSum_congr (fun k => CRing.mul_zero (A i k))
    _ = CRing.zero := CRing.finSum_zero m

theorem matAdd_zero {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matAdd A matZero = A := by
  funext i j; exact CRing.add_zero (A i j)

theorem matZero_add {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matAdd matZero A = A := by
  funext i j; exact CRing.zero_add (A i j)

theorem matAdd_assoc {m : Nat} {F : Type u} [CRing F] (A B C : Mat m F) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact CRing.add_assoc _ _ _

theorem matAdd_comm {m : Nat} {F : Type u} [CRing F] (A B : Mat m F) :
    matAdd A B = matAdd B A := by
  funext i j; exact CRing.add_comm _ _

theorem matMul_add {m : Nat} {F : Type u} [CRing F] (A B C : Mat m F) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matAdd]
  rw [← CRing.finSum_add]
  apply CRing.finSum_congr; intro k; exact CRing.left_distrib _ _ _

theorem matAdd_mul {m : Nat} {F : Type u} [CRing F] (A B C : Mat m F) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matAdd]
  rw [← CRing.finSum_add]
  apply CRing.finSum_congr; intro k; exact CRing.right_distrib _ _ _

theorem matScale_mul_left {m : Nat} {F : Type u} [CRing F] (c : F) (A B : Mat m F) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  dsimp only [matMul, matScale]
  rw [← CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro k; exact CRing.mul_assoc _ _ _

theorem matScale_mul_right {m : Nat} {F : Type u} [CRing F] (c : F) (A B : Mat m F) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  dsimp only [matMul, matScale]
  rw [← CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro k
  rw [← CRing.mul_assoc, CRing.mul_comm (A i k) c, CRing.mul_assoc]

theorem matScale_add {m : Nat} {F : Type u} [CRing F] (c : F) (A B : Mat m F) :
    matScale c (matAdd A B) = matAdd (matScale c A) (matScale c B) := by
  funext i j; exact CRing.left_distrib _ _ _

theorem matScale_zero {m : Nat} {F : Type u} [CRing F] (A : Mat m F) :
    matScale CRing.zero A = matZero := by
  funext i j; exact CRing.zero_mul _

theorem matScale_mul_scalar {m : Nat} {F : Type u} [CRing F] (c d : F) (A : Mat m F) :
    matScale (CRing.mul c d) A = matScale c (matScale d A) := by
  funext i j; exact CRing.mul_assoc _ _ _

theorem matVec_mul {m : Nat} {F : Type u} [CRing F] (A B : Mat m F) (v : Fin m → F) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  dsimp only [matVec, matMul]
  calc
    CRing.finSum (fun j => CRing.mul (CRing.finSum (fun k => CRing.mul (A i k) (B k j))) (v j))
        = CRing.finSum (fun j => CRing.finSum (fun k => CRing.mul (CRing.mul (A i k) (B k j)) (v j))) :=
            CRing.finSum_congr (fun j => (CRing.finSum_mul_right _ _).symm)
    _ = CRing.finSum (fun k => CRing.finSum (fun j => CRing.mul (CRing.mul (A i k) (B k j)) (v j))) :=
            CRing.finSum_comm _
    _ = CRing.finSum (fun k => CRing.mul (A i k) (CRing.finSum (fun j => CRing.mul (B k j) (v j)))) := by
            apply CRing.finSum_congr; intro k
            rw [← CRing.finSum_mul_left]
            apply CRing.finSum_congr; intro j
            exact CRing.mul_assoc _ _ _

theorem matVec_one {m : Nat} {F : Type u} [CRing F] (v : Fin m → F) :
    matVec matOne v = v := by
  funext i
  dsimp only [matVec, matOne]
  rw [CRing.finSum_single i]
  · simp [CRing.one_mul]
  · intro j hj; simp [Ne.symm hj, CRing.zero_mul]

theorem matVec_stdBasis {m : Nat} {F : Type u} [CRing F] (A : Mat m F) (j : Fin m) :
    matVec A (stdBasis j) = fun i => A i j := by
  funext i
  dsimp only [matVec, stdBasis]
  rw [CRing.finSum_single j]
  · simp [CRing.mul_one]
  · intro k hk; simp [hk, CRing.mul_zero]

theorem matVec_add {m : Nat} {F : Type u} [CRing F] (A B : Mat m F) (v : Fin m → F) :
    matVec (matAdd A B) v = CRing.add (matVec A v) (matVec B v) := by
  funext i
  dsimp only [matVec, matAdd]
  change CRing.finSum _ = CRing.add (CRing.finSum _) (CRing.finSum _)
  rw [← CRing.finSum_add]
  apply CRing.finSum_congr; intro j; exact CRing.right_distrib _ _ _

theorem matVec_scale {m : Nat} {F : Type u} [CRing F] (c : F) (A : Mat m F) (v : Fin m → F) :
    matVec (matScale c A) v = fun i => CRing.mul c (matVec A v i) := by
  funext i
  dsimp only [matVec, matScale]
  rw [← CRing.finSum_mul_left]
  apply CRing.finSum_congr; intro j; exact CRing.mul_assoc _ _ _

theorem matVec_linComb {m r : Nat} {F : Type u} [CRing F] (A : Mat m F)
    (c : Fin r → F) (u : Fin r → Fin m → F) :
    matVec A (CRing.finSum (fun j : Fin r => fun i => CRing.mul (c j) (u j i))) =
    CRing.finSum (fun j : Fin r => fun i => CRing.mul (c j) (matVec A (u j) i)) := by
  funext i
  have hpi : ∀ (k : Nat) (f : Fin k → Fin m → F) (idx : Fin m),
      CRing.finSum f idx = CRing.finSum (fun j => f j idx) := by
    intro k
    induction k with
    | zero => intro f idx; rfl
    | succ k ih =>
      intro f idx
      change CRing.add (CRing.finSum (fun j : Fin k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) idx) _ = _
      rw [ih]
      rfl
  dsimp only [matVec]
  rw [hpi]
  calc
    CRing.finSum (fun l => CRing.mul (A i l) (CRing.finSum (fun j => fun x => CRing.mul (c j) (u j x)) l))
        = CRing.finSum (fun l => CRing.mul (A i l) (CRing.finSum (fun j => CRing.mul (c j) (u j l)))) := by
            apply CRing.finSum_congr; intro l; rw [hpi]
    _ = CRing.finSum (fun l => CRing.finSum (fun j => CRing.mul (A i l) (CRing.mul (c j) (u j l)))) :=
            CRing.finSum_congr (fun l => (CRing.finSum_mul_left _ _).symm)
    _ = CRing.finSum (fun j => CRing.finSum (fun l => CRing.mul (A i l) (CRing.mul (c j) (u j l)))) :=
            CRing.finSum_comm _
    _ = CRing.finSum (fun j => CRing.mul (c j) (CRing.finSum (fun l => CRing.mul (A i l) (u j l)))) := by
            apply CRing.finSum_congr; intro j
            rw [← CRing.finSum_mul_left]
            apply CRing.finSum_congr; intro l
            rw [← CRing.mul_assoc, CRing.mul_comm (A i l) (c j), CRing.mul_assoc]

theorem matTrace_mul_comm {m : Nat} {F : Type u} [CRing F] (A B : Mat m F) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  dsimp only [matTrace, matMul]
  rw [CRing.finSum_comm]
  apply CRing.finSum_congr; intro j
  apply CRing.finSum_congr; intro i
  exact CRing.mul_comm _ _

theorem matTrace_conj {m : Nat} {F : Type u} [CRing F] {P Q : Mat m F}
    (hPQ : matMul P Q = matOne) (A : Mat m F) :
    matTrace (matMul Q (matMul A P)) = matTrace A := by
  rw [matTrace_mul_comm, matMul_assoc, hPQ, matMul_one]

theorem matEval_polyAdd {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat}
    (ι : RingHom K F) (p q : List K) (A : Mat m F) :
    matEval ι (polyAdd p q) A = matAdd (matEval ι p A) (matEval ι q A) := by
  induction p generalizing q with
  | nil => simp [polyAdd, matEval, matZero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, matEval, matAdd_zero]
    | cons b bs =>
      simp only [polyAdd, matEval, ι.map_add, ih, matMul_add]
      have hsc : matScale (CRing.add (ι.toFun a) (ι.toFun b)) (matOne (m := m)) =
                 matAdd (matScale (ι.toFun a) matOne) (matScale (ι.toFun b) matOne) := by
        funext i j; exact CRing.right_distrib _ _ _
      rw [hsc, matAdd_assoc, ← matAdd_assoc (matScale (ι.toFun b) matOne),
          matAdd_comm (matScale (ι.toFun b) matOne), matAdd_assoc (matMul A (matEval ι as A)),
          ← matAdd_assoc]

theorem matEval_polyScale {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat}
    (ι : RingHom K F) (c : K) (p : List K) (A : Mat m F) :
    matEval ι (polyScale c p) A = matScale (ι.toFun c) (matEval ι p A) := by
  induction p with
  | nil =>
    simp only [polyScale, matEval]
    funext i j; exact (CRing.mul_zero _).symm
  | cons a as ih =>
    simp only [polyScale, matEval, ι.map_mul, ih, matScale_add, matScale_mul_scalar, matScale_mul_right]

theorem matEval_polyMul {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat}
    (ι : RingHom K F) (p q : List K) (A : Mat m F) :
    matEval ι (polyMul p q) A = matMul (matEval ι p A) (matEval ι q A) := by
  induction p with
  | nil => simp [polyMul, matEval, matZero_mul]
  | cons a as ih =>
    simp only [polyMul, matEval, matEval_polyAdd, matEval_polyScale, ι.map_zero,
               matScale_zero, matZero_add, ih, matAdd_mul, matScale_mul_left, matOne_mul, matMul_assoc]

theorem matEval_mapPoly {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat}
    (ι : RingHom K F) (p : List K) (A : Mat m F) :
    matEval (RingHom.id F) (mapPoly ι p) A = matEval ι p A := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [mapPoly, matEval]
    rw [ih]
    rfl

theorem matEval_eq_of_coeff {F : Type u} [Field F] {m : Nat} {p q : List F}
    (h : ∀ i, coeff p i = coeff q i) (A : Mat m F) :
    matEval (RingHom.id F) p A = matEval (RingHom.id F) q A := by
  have htrim : ∀ r : List F, matEval (RingHom.id F) (trim r) A = matEval (RingHom.id F) r A := by
    intro r
    open Classical in
    induction r with
    | nil => rfl
    | cons a as ih =>
      simp only [trim, matEval]
      cases h' : trim as with
      | nil =>
        rw [h'] at ih
        have has0 : matEval (RingHom.id F) as A = matZero := ih.symm
        by_cases ha : a = CRing.zero
        · simp only [ha, ite_true, matEval]
          rw [has0, matMul_zero, matAdd_zero]
          exact (matScale_zero _).symm
        · simp only [ha, ite_false, matEval]
          rw [has0, matMul_zero, matAdd_zero]
      | cons b bs =>
        rw [h'] at ih
        change matAdd (matScale a matOne) (matMul A (matEval (RingHom.id F) (b :: bs) A)) = _
        rw [ih]; rfl
  rw [← htrim p, trim_eq_of_coeff h, htrim q]

theorem matEval_conj {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat}
    (ι : RingHom K F) {P Q : Mat m F} (hPQ : matMul P Q = matOne) (hQP : matMul Q P = matOne)
    (p : List K) (A : Mat m F) :
    matEval ι p (matMul Q (matMul A P)) = matMul Q (matMul (matEval ι p A) P) := by
  induction p with
  | nil => simp [matEval, matZero_mul, matMul_zero]
  | cons a as ih =>
    simp only [matEval, ih]
    rw [matAdd_mul, matMul_add]
    have h1 : matMul Q (matMul (matScale (ι.toFun a) matOne) P) = matScale (ι.toFun a) matOne := by
      rw [matScale_mul_left, matOne_mul, matScale_mul_right, hQP]
    have h2 : matMul (matMul Q (matMul A P)) (matMul Q (matMul (matEval ι as A) P)) =
              matMul Q (matMul (matMul A (matEval ι as A)) P) := by
      calc
        matMul (matMul Q (matMul A P)) (matMul Q (matMul (matEval ι as A) P))
            = matMul Q (matMul A (matMul (matMul P Q) (matMul (matEval ι as A) P))) := by
                rw [matMul_assoc, matMul_assoc, matMul_assoc, ← matMul_assoc P Q]
        _ = matMul Q (matMul (matMul A (matEval ι as A)) P) := by
                rw [hPQ, matOne_mul, matMul_assoc]
    rw [h1, h2]

theorem matEval_listOfFin_vec {F : Type u} [CRing F] {m k : Nat} (A : Mat m F)
    (f : Fin k → F) (v : Fin m → F) :
    matVec (matEval (RingHom.id F) (listOfFin f) A) v =
    CRing.finSum (fun j : Fin k => fun i => CRing.mul (f j) (matVec (matPow A j.val) v i)) := by
  induction k generalizing v with
  | zero =>
    funext i
    change CRing.finSum (fun j : Fin m => CRing.mul CRing.zero (v j)) = CRing.zero
    calc
      CRing.finSum (fun j : Fin m => CRing.mul CRing.zero (v j))
          = CRing.finSum (fun _ : Fin m => (CRing.zero : F)) :=
              CRing.finSum_congr (fun j => CRing.zero_mul (v j))
      _ = CRing.zero := CRing.finSum_zero m
  | succ k ih =>
    simp only [listOfFin, matEval]
    rw [matVec_add, matVec_scale, matVec_one, matVec_mul, ih]
    rw [CRing.finSum_succ_first]
    funext i
    change CRing.add (CRing.mul (f ⟨0, Nat.zero_lt_succ k⟩) (v i))
                     (matVec A (CRing.finSum (fun j : Fin k => fun x =>
                       CRing.mul (f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (matVec (matPow A j.val) v x))) i) = _
    rw [matVec_linComb]
    have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
        CRing.finSum g idx = CRing.finSum (fun j => g j idx) := by
      intro n
      induction n with
      | zero => intro g idx; rfl
      | succ n ihn =>
        intro g idx
        change CRing.add (CRing.finSum (fun j : Fin n => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) idx) _ = _
        rw [ihn]; rfl
    rw [hpi]
    change CRing.add (CRing.mul (f ⟨0, Nat.zero_lt_succ k⟩) (v i)) _ =
           CRing.add (CRing.mul (f ⟨0, Nat.zero_lt_succ k⟩) (matVec (matPow A 0) v i))
                     (CRing.finSum (fun j : Fin k => fun x =>
                       CRing.mul (f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (matVec (matPow A (j.val + 1)) v x)) i)
    rw [hpi, show matPow A 0 = matOne from rfl, matVec_one]
    apply congrArg (CRing.add _)
    apply CRing.finSum_congr; intro j
    apply congrArg (CRing.mul _)
    have hpow : matPow A (j.val + 1) = matMul A (matPow A j.val) := by
      clear ih
      induction j.val with
      | zero => simp [matPow, matOne_mul, matMul_one]
      | succ r ihr =>
        show matMul (matPow A (r + 1)) A = matMul A (matMul (matPow A r) A)
        rw [ihr, matMul_assoc]
    rw [hpow, matVec_mul]

/-! ### Linear Independence and Basis Extension in `F^m` -/

def LinIndep {m r : Nat} {F : Type u} [CRing F] (u : Fin r → Fin m → F) : Prop :=
  ∀ c : Fin r → F,
    CRing.finSum (fun j : Fin r => fun i => CRing.mul (c j) (u j i)) = (fun _ => CRing.zero) →
    ∀ j : Fin r, c j = CRing.zero

def InSpan {m r : Nat} {F : Type u} [CRing F] (u : Fin r → Fin m → F) (w : Fin m → F) : Prop :=
  ∃ α : Fin r → F, w = CRing.finSum (fun j : Fin r => fun i => CRing.mul (α j) (u j i))

theorem stdBasis_linIndep {m : Nat} {F : Type u} [CRing F] :
    LinIndep (fun j : Fin m => (stdBasis j : Fin m → F)) := by
  intro c hsum j
  have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
      CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
    intro n; induction n with
    | zero => intro g idx; rfl
    | succ n ihn =>
      intro g idx
      change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
      rw [ihn]; rfl
  have hj := congrFun hsum j
  rw [hpi] at hj
  rw [CRing.finSum_single j] at hj
  · simp [stdBasis, CRing.mul_one] at hj
    exact hj
  · intro l hl; simp [stdBasis, Ne.symm hl, CRing.mul_zero]

theorem stdBasis_spans {m : Nat} {F : Type u} [CRing F] (v : Fin m → F) :
    InSpan (fun j : Fin m => (stdBasis j : Fin m → F)) v := by
  refine ⟨v, ?_⟩
  funext i
  have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
      CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
    intro n; induction n with
    | zero => intro g idx; rfl
    | succ n ihn =>
      intro g idx
      change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
      rw [ihn]; rfl
  rw [hpi, CRing.finSum_single i]
  · simp [stdBasis, CRing.mul_one]
  · intro l hl; simp [stdBasis, Ne.symm hl, CRing.mul_zero]

theorem exists_not_inSpan_of_lt {m r : Nat} {F : Type u} [Field F]
    (hrm : r < m) (u : Fin r → Fin m → F) :
    ∃ w : Fin m → F, ¬ InSpan u w := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ j : Fin (r + 1), InSpan u (stdBasis ⟨j.val, by omega⟩) := by
    intro j
    apply Classical.byContradiction
    intro hnot
    exact hno ⟨stdBasis ⟨j.val, by omega⟩, hnot⟩
  rcases fin_span_dep (diagHom m F) r u
           (fun j : Fin (r + 1) => stdBasis ⟨j.val, by omega⟩) hall with
    ⟨c, ⟨j0, hj0⟩, hsum⟩
  have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
      CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
    intro n; induction n with
    | zero => intro g idx; rfl
    | succ n ihn =>
      intro g idx
      change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
      rw [ihn]; rfl
  have hval := congrFun hsum ⟨j0.val, by omega⟩
  rw [hpi] at hval
  rw [CRing.finSum_single j0] at hval
  · change CRing.mul (c j0) (stdBasis ⟨j0.val, by omega⟩ ⟨j0.val, by omega⟩) = CRing.zero at hval
    simp only [stdBasis, ite_true, CRing.mul_one] at hval
    exact hj0 hval
  · intro l hl
    have hne : (⟨j0.val, by omega⟩ : Fin m) ≠ ⟨l.val, by omega⟩ := by
      intro heq; apply hl; exact Fin.ext (congrArg Fin.val heq).symm
    change CRing.mul (c l) (stdBasis ⟨l.val, by omega⟩ ⟨j0.val, by omega⟩) = CRing.zero
    simp [stdBasis, hne, CRing.mul_zero]

theorem linIndep_snoc {m r : Nat} {F : Type u} [Field F] {u : Fin r → Fin m → F}
    {w : Fin m → F} (hu : LinIndep u) (hw : ¬ InSpan u w) :
    LinIndep (fun j : Fin (r + 1) =>
      if h : j.val < r then u ⟨j.val, h⟩ else w) := by
  intro c hsum j
  let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  have hlast_zero : c last = CRing.zero := by
    apply Classical.byContradiction
    intro hne
    apply hw
    refine ⟨fun l => CRing.neg (CRing.mul (Field.inv (c last)) (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩)), ?_⟩
    funext i
    have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
        CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
      intro n; induction n with
      | zero => intro g idx; rfl
      | succ n ihn =>
        intro g idx
        change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
        rw [ihn]; rfl
    have hi := congrFun hsum i
    rw [hpi] at hi ⊢
    change CRing.add (CRing.finSum (fun l : Fin r =>
              CRing.mul (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩)
                        ((if h : l.val < r then u ⟨l.val, h⟩ else w) i)))
            (CRing.mul (c last) ((if h : r < r then u ⟨r, h⟩ else w) i)) = CRing.zero at hi
    simp only [Nat.lt_irrefl, dite_false] at hi
    have hmul := congrArg (CRing.mul (Field.inv (c last))) hi
    rw [CRing.mul_zero, CRing.left_distrib, ← CRing.mul_assoc, Field.inv_mul_cancel hne, CRing.one_mul] at hmul
    have hneg := CRing.neg_eq_of_add_eq_zero hmul
    rw [← hneg, ← CRing.finSum_mul_left, ← CRing.finSum_neg]
    apply CRing.finSum_congr; intro l
    simp only [l.isLt, dite_true, CRing.neg_mul, CRing.mul_assoc]
  -- Now drop the last term and apply hu
  have hsum' : CRing.finSum (fun l : Fin r => fun i =>
      CRing.mul (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) (u l i)) = (fun _ => CRing.zero) := by
    funext i
    have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
        CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
      intro n; induction n with
      | zero => intro g idx; rfl
      | succ n ihn =>
        intro g idx
        change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
        rw [ihn]; rfl
    have hi := congrFun hsum i
    rw [hpi] at hi ⊢
    change CRing.add (CRing.finSum (fun l : Fin r =>
              CRing.mul (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩)
                        ((if h : l.val < r then u ⟨l.val, h⟩ else w) i)))
            (CRing.mul (c last) ((if h : r < r then u ⟨r, h⟩ else w) i)) = CRing.zero at hi
    rw [hlast_zero, CRing.zero_mul, CRing.add_zero] at hi
    rw [← hi]
    apply CRing.finSum_congr; intro l
    simp only [l.isLt, dite_true]
  by_cases hj : j.val < r
  · exact hu _ hsum' ⟨j.val, hj⟩
  · have hjeq : j = last := Fin.ext (show j.val = r by omega)
    rw [hjeq]; exact hlast_zero

theorem linIndep_extend {m : Nat} {F : Type u} [Field F] :
    ∀ d : Nat, ∀ (k : Nat) (hk : k + d = m) (u : Fin k → Fin m → F),
      LinIndep u →
      ∃ b : Fin m → Fin m → F,
        LinIndep b ∧ ∀ j : Fin k, b ⟨j.val, by omega⟩ = u j := by
  intro d
  induction d with
  | zero =>
    intro k hk u hu
    have hkm : k = m := by omega
    subst hkm
    exact ⟨u, hu, fun j => rfl⟩
  | succ d ih =>
    intro k hk u hu
    have hkm : k < m := by omega
    rcases exists_not_inSpan_of_lt hkm u with ⟨w, hw⟩
    let u' : Fin (k + 1) → Fin m → F := fun j =>
      if h : j.val < k then u ⟨j.val, h⟩ else w
    have hu' : LinIndep u' := linIndep_snoc hu hw
    rcases ih (k + 1) (by omega) u' hu' with ⟨b, hb, hbeq⟩
    refine ⟨b, hb, fun j => ?_⟩
    have h1 := hbeq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    dsimp only [u'] at h1
    simp only [j.isLt, dite_true] at h1
    exact h1

theorem linIndep_full_spans {m : Nat} {F : Type u} [Field F]
    {b : Fin m → Fin m → F} (hb : LinIndep b) (w : Fin m → F) : InSpan b w := by
  let v : Fin (m + 1) → Fin m → F := fun j =>
    if h : j.val < m then b ⟨j.val, h⟩ else w
  have hspan : ∀ j : Fin (m + 1), InSpan (fun l : Fin m => (stdBasis l : Fin m → F)) (v j) :=
    fun j => stdBasis_spans (v j)
  rcases fin_span_dep (diagHom m F) m (fun l : Fin m => (stdBasis l : Fin m → F)) v hspan with
    ⟨c, ⟨j0, hj0⟩, hsum⟩
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hlast_ne : c last ≠ CRing.zero := by
    intro h0
    have hsum' : CRing.finSum (fun l : Fin m => fun i =>
        CRing.mul (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) (b l i)) = (fun _ => CRing.zero) := by
      funext i
      have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
          CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
        intro n; induction n with
        | zero => intro g idx; rfl
        | succ n ihn =>
          intro g idx
          change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
          rw [ihn]; rfl
      have hi := congrFun hsum i
      rw [hpi] at hi ⊢
      change CRing.add (CRing.finSum (fun l : Fin m =>
                CRing.mul (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) (v ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩ i)))
              (CRing.mul (c last) (v last i)) = CRing.zero at hi
      rw [h0, CRing.zero_mul, CRing.add_zero] at hi
      rw [← hi]
      apply CRing.finSum_congr; intro l
      dsimp only [v]; simp only [l.isLt, dite_true]
    by_cases hj : j0.val < m
    · exact hj0 (hb _ hsum' ⟨j0.val, hj⟩)
    · have hjeq : j0 = last := Fin.ext (show j0.val = m by omega)
      rw [hjeq] at hj0; exact hj0 h0
  refine ⟨fun l => CRing.neg (CRing.mul (Field.inv (c last)) (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩)), ?_⟩
  funext i
  have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
      CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
    intro n; induction n with
    | zero => intro g idx; rfl
    | succ n ihn =>
      intro g idx
      change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
      rw [ihn]; rfl
  have hi := congrFun hsum i
  rw [hpi] at hi ⊢
  change CRing.add (CRing.finSum (fun l : Fin m =>
            CRing.mul (c ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) (v ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩ i)))
          (CRing.mul (c last) (v last i)) = CRing.zero at hi
  have hvlast : v last i = w i := by dsimp only [v, last]; simp [Nat.lt_irrefl]
  rw [hvlast] at hi
  have hmul := congrArg (CRing.mul (Field.inv (c last))) hi
  rw [CRing.mul_zero, CRing.left_distrib, ← CRing.mul_assoc, Field.inv_mul_cancel hlast_ne, CRing.one_mul] at hmul
  have hneg := CRing.neg_eq_of_add_eq_zero hmul
  rw [← hneg, ← CRing.finSum_mul_left, ← CRing.finSum_neg]
  apply CRing.finSum_congr; intro l
  dsimp only [v]; simp only [l.isLt, dite_true, CRing.neg_mul, CRing.mul_assoc]

theorem basis_matrix_invertible {m : Nat} {F : Type u} [Field F]
    (b : Fin m → Fin m → F) (hb : LinIndep b) :
    let B : Mat m F := fun i j => b j i
    ∃ Binv : Mat m F, matMul B Binv = matOne ∧ matMul Binv B = matOne := by
  intro B
  let Binv : Mat m F := fun r j => Classical.choose (linIndep_full_spans hb (stdBasis j)) r
  have hBBinv : matMul B Binv = matOne := by
    funext i j
    have hsp := Classical.choose_spec (linIndep_full_spans hb (stdBasis j))
    have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
        CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
      intro n; induction n with
      | zero => intro g idx; rfl
      | succ n ihn =>
        intro g idx
        change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
        rw [ihn]; rfl
    have hi := congrFun hsp i
    rw [hpi] at hi
    dsimp only [matMul, matOne, B, Binv]
    change CRing.finSum (fun k : Fin m => CRing.mul (b k i) (Classical.choose (linIndep_full_spans hb (stdBasis j)) k)) =
           stdBasis j i
    rw [hi]
    apply CRing.finSum_congr; intro k
    exact CRing.mul_comm _ _
  have hBinvB : matMul Binv B = matOne := by
    funext r j
    -- Show B * (col j (Binv * B) - e_j) = 0, then apply LinIndep b
    have hcol : CRing.finSum (fun l : Fin m => fun i =>
        CRing.mul (CRing.sub (matMul Binv B l j) (matOne l j)) (b l i)) = (fun _ => CRing.zero) := by
      funext i
      have hpi : ∀ (n : Nat) (g : Fin n → Fin m → F) (idx : Fin m),
          CRing.finSum g idx = CRing.finSum (fun l => g l idx) := by
        intro n; induction n with
        | zero => intro g idx; rfl
        | succ n ihn =>
          intro g idx
          change CRing.add (CRing.finSum (fun l : Fin n => g ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
          rw [ihn]; rfl
      rw [hpi]
      have h1 : CRing.finSum (fun l : Fin m => CRing.mul (matMul Binv B l j) (b l i)) = B i j := by
        have hassoc : matMul B (matMul Binv B) i j = B i j := by
          rw [← matMul_assoc, hBBinv, matOne_mul]
        rw [← hassoc]
        dsimp only [matMul, B]
        apply CRing.finSum_congr; intro l; exact CRing.mul_comm _ _
      have h2 : CRing.finSum (fun l : Fin m => CRing.mul (matOne l j) (b l i)) = B i j := by
        rw [CRing.finSum_single j]
        · simp [matOne, B, CRing.one_mul]
        · intro l hl; simp [matOne, hl, CRing.zero_mul]
      have hsub : CRing.finSum (fun l : Fin m => CRing.mul (CRing.sub (matMul Binv B l j) (matOne l j)) (b l i)) =
                  CRing.sub (CRing.finSum (fun l : Fin m => CRing.mul (matMul Binv B l j) (b l i)))
                            (CRing.finSum (fun l : Fin m => CRing.mul (matOne l j) (b l i))) := by
        unfold CRing.sub
        rw [← CRing.finSum_neg, ← CRing.finSum_add]
        apply CRing.finSum_congr; intro l
        rw [CRing.right_distrib, CRing.neg_mul]
      rw [hsub, h1, h2, CRing.sub_self]
    exact CRing.sub_eq_zero.mp (hb _ hcol r)
  exact ⟨Binv, hBBinv, hBinvB⟩

/-! ### Block Upper Triangular Reduction and Trace-Algebraicity Theorem -/

/-- Bottom-right `(m - k) × (m - k)` block of a block upper triangular matrix `A`. -/
def botRight {m k : Nat} {F : Type u} (hkm : k ≤ m) (A : Mat m F) : Mat (m - k) F :=
  fun i j => A ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩

def IsBlockUpper {m k : Nat} {F : Type u} [CRing F] (A : Mat m F) : Prop :=
  ∀ i j : Fin m, k ≤ i.val → j.val < k → A i j = CRing.zero

theorem isBlockUpper_mul {m k : Nat} {F : Type u} [CRing F] {A B : Mat m F}
    (hA : IsBlockUpper (k := k) A) (hB : IsBlockUpper (k := k) B) :
    IsBlockUpper (k := k) (matMul A B) := by
  intro i j hi hj
  dsimp only [matMul]
  rw [← CRing.finSum_zero (R := F) m]
  apply CRing.finSum_congr; intro r
  by_cases hr : r.val < k
  · rw [hA i r hi hr, CRing.zero_mul]
  · rw [hB r j (Nat.le_of_not_lt hr) hj, CRing.mul_zero]

theorem botRight_mul {m k : Nat} {F : Type u} [CRing F] (hkm : k ≤ m) {A B : Mat m F}
    (hA : IsBlockUpper (k := k) A) :
    botRight hkm (matMul A B) = matMul (botRight hkm A) (botRight hkm B) := by
  funext i j
  dsimp only [botRight, matMul]
  have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → F),
      CRing.finSum g = CRing.add
        (CRing.finSum (fun r : Fin a => g ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right a b)⟩))
        (CRing.finSum (fun r : Fin b => g ⟨a + r.val, Nat.add_lt_add_left r.isLt a⟩)) := by
    intro a b
    induction b with
    | zero => intro g; simp [CRing.finSum, CRing.add_zero]
    | succ b ihb =>
      intro g
      change CRing.add (CRing.finSum (fun r : Fin (a + b) => g ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                       (g ⟨a + b, Nat.lt_succ_self (a + b)⟩) = _
      rw [ihb (fun r : Fin (a + b) => g ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩), CRing.add_assoc]
      rfl
  rw [CRing.finSum_cast (show m = k + (m - k) by omega), hsplit k (m - k)]
  have hzero : CRing.finSum (fun r : Fin k =>
      CRing.mul (A ⟨k + i.val, by omega⟩ ⟨r.val, by omega⟩)
                (B ⟨r.val, by omega⟩ ⟨k + j.val, by omega⟩)) = CRing.zero := by
    rw [← CRing.finSum_zero (R := F) k]
    apply CRing.finSum_congr; intro r
    rw [hA ⟨k + i.val, by omega⟩ ⟨r.val, by omega⟩ (show k ≤ k + i.val by omega) r.isLt, CRing.zero_mul]
  rw [hzero, CRing.zero_add]

theorem matEval_isBlockUpper {K : Type u} {F : Type v} [CRing K] [CRing F] {m k : Nat}
    (ι : RingHom K F) (hkm : k ≤ m) (p : List K) {A : Mat m F}
    (hA : IsBlockUpper (k := k) A) :
    IsBlockUpper (k := k) (matEval ι p A) ∧
    botRight hkm (matEval ι p A) = matEval ι p (botRight hkm A) := by
  induction p with
  | nil =>
    refine ⟨fun _ _ _ _ => rfl, ?_⟩
    funext i j; rfl
  | cons a as ih =>
    rcases ih with ⟨ihB, ihR⟩
    constructor
    · intro i j hi hj
      dsimp only [matEval, matAdd, matScale, matOne]
      have hne : i ≠ j := fun heq => by have := congrArg Fin.val heq; omega
      simp only [hne, ite_false, CRing.mul_zero, CRing.zero_add]
      exact isBlockUpper_mul hA ihB i j hi hj
    · funext i j
      dsimp only [matEval, botRight, matAdd, matScale, matOne]
      have heq_iff : (⟨k + i.val, by omega⟩ : Fin m) = ⟨k + j.val, by omega⟩ ↔ i = j := by
        constructor
        · intro h
          have hv : k + i.val = k + j.val := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro h; subst h; rfl
      have hite : (if (⟨k + i.val, by omega⟩ : Fin m) = ⟨k + j.val, by omega⟩ then (CRing.one : F) else CRing.zero) =
                  (if i = j then CRing.one else CRing.zero) := by
        by_cases h : i = j
        · simp [h]
        · have h' : (⟨k + i.val, by omega⟩ : Fin m) ≠ ⟨k + j.val, by omega⟩ := fun hc => h (heq_iff.mp hc)
          simp [h, h']
      rw [hite]
      apply congrArg (CRing.add _)
      have hmul := congrFun (congrFun (botRight_mul hkm hA (B := matEval ι as A)) i) j
      rw [ihR] at hmul
      exact hmul

/-- Trace-Algebraicity Theorem (Zero Determinants!):
    If an `m × m` matrix `M` over a field `F ⊇ K` satisfies `P(M) = 0` for a nonzero polynomial
    `P ∈ K[T]`, then `Tr(M) ∈ F` is algebraic over `K`. -/
theorem matTrace_isAlgebraic {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) :
    ∀ m : Nat, ∀ (M : Mat m F) (P : List K),
      NonzeroPoly P → matEval ι P M = matZero →
      IsAlgebraic ι (matTrace M) := by
  -- Strong induction on m
  suffices hstrong : ∀ N : Nat, ∀ m ≤ N, ∀ (M : Mat m F) (P : List K),
      NonzeroPoly P → matEval ι P M = matZero → IsAlgebraic ι (matTrace M) from
    fun m M P hP hMP => hstrong m m (Nat.le_refl m) M P hP hMP
  intro N
  induction N with
  | zero =>
    intro m hm M _ _ _
    have hm0 : m = 0 := by omega
    subst hm0
    exact isAlgebraic_zero ι
  | succ N ih =>
    intro m hm M P hP hMP
    by_cases hm0 : m = 0
    · subst hm0; exact isAlgebraic_zero ι
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      let v0 : Fin m → F := stdBasis ⟨0, hmpos⟩
      -- Find least k ≥ 1 such that v0, M v0, ..., M^k v0 are linearly dependent
      let orb : Nat → Fin m → F := fun r => matVec (matPow M r) v0
      have hex_dep : ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧
          ¬ LinIndep (fun j : Fin (k + 1) => orb j.val) := by
        refine ⟨m, hmpos, Nat.le_refl m, ?_⟩
        intro hli
        rcases fin_span_dep (diagHom m F) m (fun l : Fin m => (stdBasis l : Fin m → F))
                 (fun j : Fin (m + 1) => orb j.val) (fun j => stdBasis_spans (orb j.val)) with
          ⟨c, ⟨j0, hj0⟩, hsum⟩
        exact hj0 (hli c hsum j0)
      -- Take minimal k with 1 ≤ k ≤ m and ¬ LinIndep (orb 0..k)
      have hmin : ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧
          LinIndep (fun j : Fin k => orb j.val) ∧
          ¬ LinIndep (fun j : Fin (k + 1) => orb j.val) := by
        -- Induction on bound b
        have hfind : ∀ b : Nat,
            (∃ k : Nat, 1 ≤ k ∧ k ≤ b ∧ ¬ LinIndep (fun j : Fin (k + 1) => orb j.val)) →
            ∃ k : Nat, 1 ≤ k ∧ k ≤ b ∧
              LinIndep (fun j : Fin k => orb j.val) ∧
              ¬ LinIndep (fun j : Fin (k + 1) => orb j.val) := by
          intro b
          induction b with
          | zero => rintro ⟨k, h1, h2, _⟩; omega
          | succ b ihb =>
            intro hex
            by_cases hprev : ∃ k : Nat, 1 ≤ k ∧ k ≤ b ∧ ¬ LinIndep (fun j : Fin (k + 1) => orb j.val)
            · rcases ihb hprev with ⟨k, h1, h2, h3, h4⟩
              exact ⟨k, h1, Nat.le_succ_of_le h2, h3, h4⟩
            · rcases hex with ⟨k, h1, h2, h4⟩
              have hkb : k = b + 1 := by
                apply Classical.byContradiction; intro hne
                exact hprev ⟨k, h1, by omega, h4⟩
              subst hkb
              refine ⟨b + 1, h1, Nat.le_refl _, ?_, h4⟩
              by_cases hb0 : b = 0
              · subst hb0
                intro c hsum j
                have hj0 : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
                rw [hj0]
                have hval := congrFun hsum ⟨0, hmpos⟩
                simp only [CRing.finSum, orb, matPow, matVec_one, v0, stdBasis,
                           CRing.zero_add, ite_true, CRing.mul_one] at hval
                exact hval
              · apply Classical.byContradiction; intro hnot
                exact hprev ⟨b, by omega, Nat.le_refl b, hnot⟩
        exact hfind m hex_dep
      rcases hmin with ⟨k, hk1, hkm, hli_k, hdep_k1⟩
      -- Since orb 0..k-1 is linearly independent and orb 0..k is dependent, orb k ∈ span(orb 0..k-1)
      have horb_k_inSpan : InSpan (fun j : Fin k => orb j.val) (orb k) := by
        apply Classical.byContradiction
        intro hnot
        have hli' := linIndep_snoc hli_k hnot
        apply hdep_k1
        intro c hsum j
        apply hli' c _ j
        rw [← hsum]
        apply CRing.finSum_congr; intro l
        funext i
        by_cases hl : l.val < k
        · simp [hl]
        · have hlk : l.val = k := by omega
          simp [hlk]
      rcases horb_k_inSpan with ⟨α, hα⟩
      -- Build monic polynomial g(T) = T^k - ∑_{j < k} α_j T^j of length k + 1
      let gCoeffs : Fin (k + 1) → F := fun j =>
        if h : j.val < k then CRing.neg (α ⟨j.val, h⟩) else CRing.one
      let g : List F := listOfFin gCoeffs
      have hg_coeff : ∀ i : Nat, coeff g i =
          if h : i < k + 1 then gCoeffs ⟨i, h⟩ else CRing.zero := by
        -- Prove for general listOfFin
        have hgen : ∀ (n : Nat) (f : Fin n → F) (i : Nat),
            coeff (listOfFin f) i = if h : i < n then f ⟨i, h⟩ else CRing.zero := by
          intro n
          induction n with
          | zero => intro f i; simp [listOfFin, coeff]
          | succ n ihn =>
            intro f i
            cases i with
            | zero => simp [listOfFin, coeff]
            | succ i =>
              simp only [listOfFin, coeff, ihn]
              by_cases h : i < n
              · have h' : i + 1 < n + 1 := Nat.succ_lt_succ h
                simp [h, h']
              · have h' : ¬ (i + 1 < n + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
                simp [h, h']
        exact hgen (k + 1) gCoeffs
      have hg_len : (trim g).length = k + 1 := by
        have hle : (trim g).length ≤ k + 1 := by
          apply trim_length_le_of_coeff_zero
          intro i hi
          rw [hg_coeff i]
          have hnot : ¬ (i < k + 1) := by omega
          simp [hnot]
        have htop : coeff g k = CRing.one := by
          rw [hg_coeff k]
          simp [gCoeffs, Nat.lt_irrefl]
        have hge : k + 1 ≤ (trim g).length := by
          apply Classical.byContradiction; intro hlt
          have h0 : coeff (trim g) k = CRing.zero := coeff_eq_zero_of_ge _ (by omega)
          rw [coeff_trim, htop] at h0
          exact Field.one_ne_zero h0
        omega
      have hg_ne : trim g ≠ [] := by intro h0; rw [h0] at hg_len; simp at hg_len
      have hg_monic : Monic g := by
        refine ⟨hg_ne, ?_⟩
        rw [coeff_trim, hg_len, Nat.add_sub_cancel, hg_coeff k]
        simp [gCoeffs, Nat.lt_irrefl]
      -- Show g(M) v0 = 0
      have hg_v0 : matVec (matEval (RingHom.id F) g M) v0 = (fun _ => CRing.zero) := by
        rw [matEval_listOfFin_vec]
        funext i
        have hpi : ∀ (n : Nat) (f : Fin n → Fin m → F) (idx : Fin m),
            CRing.finSum f idx = CRing.finSum (fun l => f l idx) := by
          intro n; induction n with
          | zero => intro f idx; rfl
          | succ n ihn =>
            intro f idx
            change CRing.add (CRing.finSum (fun l : Fin n => f ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
            rw [ihn]; rfl
        rw [hpi]
        change CRing.add (CRing.finSum (fun j : Fin k =>
                  CRing.mul (gCoeffs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (orb j.val i)))
                (CRing.mul (gCoeffs ⟨k, Nat.lt_succ_self k⟩) (orb k i)) = CRing.zero
        have hlast_g : gCoeffs ⟨k, Nat.lt_succ_self k⟩ = CRing.one := by
          simp [gCoeffs, Nat.lt_irrefl]
        rw [hlast_g, CRing.one_mul, congrFun hα i, hpi]
        have hneg_sum : CRing.finSum (fun j : Fin k =>
            CRing.mul (gCoeffs ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (orb j.val i)) =
            CRing.neg (CRing.finSum (fun j : Fin k => CRing.mul (α j) (orb j.val i))) := by
          rw [← CRing.finSum_neg]
          apply CRing.finSum_congr; intro j
          simp only [gCoeffs, j.isLt, dite_true, CRing.neg_mul]
        rw [hneg_sum, CRing.neg_add_cancel]
      -- Divide mapPoly ι P by g in F[T]: remainder r has length < k + 1 and r(M) v0 = 0 ⇒ r = 0 ⇒ g ∣ mapPoly ι P!
      have hg_dvd : PolyDvd g (mapPoly ι P) := by
        rcases polyDivMod_exists g hg_ne (trim (mapPoly ι P)).length (mapPoly ι P) (Nat.le_refl _) with
          ⟨q, r, hdiv, hrlen⟩
        rw [hg_len] at hrlen
        have hr_v0 : matVec (matEval (RingHom.id F) (trim r) M) v0 = (fun _ => CRing.zero) := by
          have h1 := matEval_eq_of_coeff hdiv M
          rw [matEval_mapPoly, hMP, matEval_polyAdd, matEval_polyMul] at h1
          have hvec := congrArg (fun A => matVec A v0) h1
          rw [matVec_add, matVec_mul, hg_v0] at hvec
          have hq0 : matVec (matEval (RingHom.id F) q M) (fun _ => CRing.zero) = (fun _ => CRing.zero) := by
            funext i; dsimp only [matVec]
            calc
              CRing.finSum (fun j : Fin m => CRing.mul (matEval (RingHom.id F) q M i j) CRing.zero)
                  = CRing.finSum (fun _ : Fin m => (CRing.zero : F)) :=
                      CRing.finSum_congr (fun j => CRing.mul_zero _)
              _ = CRing.zero := CRing.finSum_zero m
          have h0vec : matVec (matZero (m := m) (F := F)) v0 = (fun _ => CRing.zero) := by
            funext i; dsimp only [matVec, matZero]
            calc
              CRing.finSum (fun j : Fin m => CRing.mul CRing.zero (v0 j))
                  = CRing.finSum (fun _ : Fin m => (CRing.zero : F)) :=
                      CRing.finSum_congr (fun j => CRing.zero_mul _)
              _ = CRing.zero := CRing.finSum_zero m
          rw [hq0, h0vec] at hvec
          have hr_eq : matEval (RingHom.id F) (trim r) M = matEval (RingHom.id F) r M :=
            matEval_eq_of_coeff (coeff_trim r) M
          rw [hr_eq]
          funext i
          have hi := congrFun hvec i
          change CRing.zero = CRing.add CRing.zero (matVec (matEval (RingHom.id F) r M) v0 i) at hi
          rw [CRing.zero_add] at hi
          exact hi.symm
        -- Express r(M) v0 as ∑_{j < k} coeff(trim r, j) * orb j = 0, so by hli_k all coeffs are 0!
        have hr_zero : trim r = [] := by
          let rc : Fin k → F := fun j => coeff (trim r) j.val
          have hr_eq_list : ∀ i, coeff (trim r) i = coeff (listOfFin rc) i := by
            intro i
            have hgen : ∀ (n : Nat) (f : Fin n → F) (idx : Nat),
                coeff (listOfFin f) idx = if h : idx < n then f ⟨idx, h⟩ else CRing.zero := by
              intro n; induction n with
              | zero => intro f idx; simp [listOfFin, coeff]
              | succ n ihn =>
                intro f idx
                cases idx with
                | zero => simp [listOfFin, coeff]
                | succ idx =>
                  simp only [listOfFin, coeff, ihn]
                  by_cases h : idx < n
                  · have h' : idx + 1 < n + 1 := Nat.succ_lt_succ h; simp [h, h']
                  · have h' : ¬ (idx + 1 < n + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc); simp [h, h']
            rw [hgen k rc i]
            by_cases hi : i < k
            · simp [hi, rc]
            · simp only [hi, dite_false]
              exact coeff_eq_zero_of_ge (trim r) (by omega)
          rw [matEval_eq_of_coeff hr_eq_list M, matEval_listOfFin_vec] at hr_v0
          have hall0 := hli_k rc hr_v0
          rw [trim_eq_nil_iff]
          intro i
          by_cases hi : i < k
          · rw [← coeff_trim]; exact hall0 ⟨i, hi⟩
          · rw [← coeff_trim]; exact coeff_eq_zero_of_ge (trim r) (by omega)
        refine ⟨q, ?_⟩
        apply trim_eq_of_coeff; intro i
        rw [hdiv i, coeff_polyAdd]
        have hr0 : coeff r i = CRing.zero := by rw [← coeff_trim, hr_zero]; rfl
        rw [hr0, CRing.add_zero]
      -- By monic_dvd_alg_coeffs, α (k - 1) = -coeff(trim g, k - 1) is algebraic over K!
      have hα_last_alg : IsAlgebraic ι (α ⟨k - 1, by omega⟩) := by
        have hcoeff_alg := monic_dvd_alg_coeffs k F ι g P hg_monic hg_len hP hg_dvd (k - 1)
        rw [coeff_trim, hg_coeff (k - 1)] at hcoeff_alg
        have hlt1 : k - 1 < k + 1 := by omega
        have hlt2 : k - 1 < k := by omega
        simp only [hlt1, dite_true, gCoeffs, hlt2] at hcoeff_alg
        have hneg := isAlgebraic_neg ι hcoeff_alg
        rw [CRing.neg_neg] at hneg
        exact hneg
      -- Extend {orb 0, ..., orb (k-1)} to a basis b of F^m
      rcases linIndep_extend (m - k) k (by omega) (fun j : Fin k => orb j.val) hli_k with
        ⟨b, hb_li, hb_first⟩
      let B : Mat m F := fun i j => b j i
      rcases basis_matrix_invertible b hb_li with ⟨Binv, hBBinv, hBinvB⟩
      let M' : Mat m F := matMul Binv (matMul M B)
      -- Show M' is block upper triangular with top-left companion matrix of g!
      have hcol_M' : ∀ j : Fin k,
          (fun i : Fin m => M' i ⟨j.val, by omega⟩) =
          if h : j.val + 1 < k then stdBasis ⟨j.val + 1, by omega⟩
          else fun i => if hi : i.val < k then α ⟨i.val, hi⟩ else CRing.zero := by
        intro j
        have hMj : matVec M' (stdBasis ⟨j.val, by omega⟩) = fun i => M' i ⟨j.val, by omega⟩ :=
          matVec_stdBasis M' _
        rw [← hMj]
        dsimp only [M']
        rw [matVec_mul, matVec_mul]
        have hBj : matVec B (stdBasis ⟨j.val, by omega⟩) = orb j.val := by
          rw [matVec_stdBasis]
          funext i; dsimp only [B]; exact congrFun (hb_first j) i
        rw [hBj]
        have hMorb : matVec M (orb j.val) = orb (j.val + 1) := by
          dsimp only [orb]
          rw [← matVec_mul]
          have hpow : matMul M (matPow M j.val) = matPow M (j.val + 1) := by
            clear hMj hBj
            induction j.val with
            | zero => simp [matPow, matOne_mul, matMul_one]
            | succ r ihr =>
              show matMul M (matMul (matPow M r) M) = matMul (matPow M (r + 1)) M
              rw [← matMul_assoc, ihr]
          rw [hpow]
        rw [hMorb]
        by_cases hj : j.val + 1 < k
        · simp only [hj, dite_true]
          have hBnext : orb (j.val + 1) = matVec B (stdBasis ⟨j.val + 1, by omega⟩) := by
            rw [matVec_stdBasis]
            funext i; dsimp only [B]; exact (congrFun (hb_first ⟨j.val + 1, hj⟩) i).symm
          rw [hBnext, ← matVec_mul, hBinvB, matVec_one]
        · simp only [hj, dite_false]
          have hjk : j.val + 1 = k := by omega
          rw [hjk, hα]
          let w : Fin m → F := fun i => if hi : i.val < k then α ⟨i.val, hi⟩ else CRing.zero
          have hBw : CRing.finSum (fun l : Fin k => fun i => CRing.mul (α l) (orb l.val i)) = matVec B w := by
            funext i
            have hpi : ∀ (n : Nat) (f : Fin n → Fin m → F) (idx : Fin m),
                CRing.finSum f idx = CRing.finSum (fun l => f l idx) := by
              intro n; induction n with
              | zero => intro f idx; rfl
              | succ n ihn =>
                intro f idx
                change CRing.add (CRing.finSum (fun l : Fin n => f ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩) idx) _ = _
                rw [ihn]; rfl
            rw [hpi]
            dsimp only [matVec]
            have hsplit : ∀ (a c : Nat) (f : Fin (a + c) → F),
                CRing.finSum f = CRing.add
                  (CRing.finSum (fun r : Fin a => f ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right a c)⟩))
                  (CRing.finSum (fun r : Fin c => f ⟨a + r.val, Nat.add_lt_add_left r.isLt a⟩)) := by
              intro a c; induction c with
              | zero => intro f; simp [CRing.finSum, CRing.add_zero]
              | succ c ihc =>
                intro f
                change CRing.add (CRing.finSum (fun r : Fin (a + c) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                                 (f ⟨a + c, Nat.lt_succ_self (a + c)⟩) = _
                rw [ihc (fun r : Fin (a + c) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩), CRing.add_assoc]
                rfl
            rw [CRing.finSum_cast (show m = k + (m - k) by omega), hsplit k (m - k)]
            have htail0 : CRing.finSum (fun r : Fin (m - k) =>
                CRing.mul (B i ⟨k + r.val, by omega⟩) (w ⟨k + r.val, by omega⟩)) = CRing.zero := by
              rw [← CRing.finSum_zero (R := F) (m - k)]
              apply CRing.finSum_congr; intro r
              have hnot : ¬ (k + r.val < k) := by omega
              simp [w, hnot, CRing.mul_zero]
            rw [htail0, CRing.add_zero]
            apply CRing.finSum_congr; intro l
            simp only [w, l.isLt, dite_true, B]
            rw [congrFun (hb_first l) i, CRing.mul_comm]
          rw [hBw, ← matVec_mul, hBinvB, matVec_one]
      have hM'_upper : IsBlockUpper (k := k) M' := by
        intro i j hi hj
        have hcol := congrFun (hcol_M' ⟨j.val, hj⟩) i
        rw [hcol]
        by_cases hj1 : j.val + 1 < k
        · simp only [hj1, dite_true, stdBasis]
          have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun hc => by
            have hv : i.val = j.val + 1 := congrArg Fin.val hc
            omega
          simp [hne]
        · simp only [hj1, dite_false]
          have hnot : ¬ (i.val < k) := by omega
          simp [hnot]
      -- Bottom-right block M2 of size m - k < m satisfies P(M2) = 0
      let M2 : Mat (m - k) F := botRight hkm M'
      have hM2_eval : matEval ι P M2 = matZero := by
        have hconj := matEval_conj ι hBBinv hBinvB P M
        rw [hMP, matZero_mul, matMul_zero] at hconj
        have hbr := (matEval_isBlockUpper ι hkm P hM'_upper).2
        rw [← hbr, hconj]
        funext i j; rfl
      have hM2_alg : IsAlgebraic ι (matTrace M2) :=
        ih (m - k) (by omega) M2 P hP hM2_eval
      -- Compute matTrace M = matTrace M' = α (k - 1) + matTrace M2
      have htr_eq : matTrace M = CRing.add (α ⟨k - 1, by omega⟩) (matTrace M2) := by
        rw [← matTrace_conj hBBinv M]
        change matTrace M' = _
        dsimp only [matTrace, M2, botRight]
        have hsplit : ∀ (a c : Nat) (f : Fin (a + c) → F),
            CRing.finSum f = CRing.add
              (CRing.finSum (fun r : Fin a => f ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right a c)⟩))
              (CRing.finSum (fun r : Fin c => f ⟨a + r.val, Nat.add_lt_add_left r.isLt a⟩)) := by
          intro a c; induction c with
          | zero => intro f; simp [CRing.finSum, CRing.add_zero]
          | succ c ihc =>
            intro f
            change CRing.add (CRing.finSum (fun r : Fin (a + c) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩))
                             (f ⟨a + c, Nat.lt_succ_self (a + c)⟩) = _
            rw [ihc (fun r : Fin (a + c) => f ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩), CRing.add_assoc]
            rfl
        rw [CRing.finSum_cast (show m = k + (m - k) by omega), hsplit k (m - k)]
        apply congrArg (fun x => CRing.add x _)
        rw [CRing.finSum_single ⟨k - 1, by omega⟩]
        · have hcol := congrFun (hcol_M' ⟨k - 1, by omega⟩) ⟨k - 1, by omega⟩
          rw [hcol]
          have hnot : ¬ (k - 1 + 1 < k) := by omega
          have hlt : k - 1 < k := by omega
          simp [hnot, hlt]
        · intro r hr
          have hcol := congrFun (hcol_M' r) ⟨r.val, by omega⟩
          rw [hcol]
          have hr1 : r.val + 1 < k := by
            have hne : r.val ≠ k - 1 := fun hc => hr (Fin.ext hc)
            omega
          simp only [hr1, dite_true, stdBasis]
          have hne : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨r.val + 1, by omega⟩ := by
            intro hc
            have hv : r.val = r.val + 1 := congrArg Fin.val hc
            omega
          simp [hne]
      rw [htr_eq]
      exact isAlgebraic_add ι hα_last_alg hM2_alg

end MatrixTrace

/-! ## Part 5: `CyclicRing`, `NeutrosophicRing`, and Complete Resolution of Open Problem 17 -/

section CyclicAndNeutrosophic

/-- The cyclic group ring `R[C_n]` for `n ≥ 1`. -/
structure CyclicRing (R : Type u) (n : Nat) (_hn : 0 < n) where
  val : Fin n → R

theorem CyclicRing.ext {R : Type u} {n : Nat} {hn : 0 < n} {u v : CyclicRing R n hn}
    (h : ∀ k : Fin n, u.val k = v.val k) : u = v := by
  cases u; cases v; congr; funext k; exact h k

def cyclicSubIdx {n : Nat} (hn : 0 < n) (k i : Fin n) : Fin n :=
  ⟨(k.val + n - i.val) % n, Nat.mod_lt _ hn⟩

theorem cyclicSubIdx_inv {n : Nat} (hn : 0 < n) (k i : Fin n) :
    cyclicSubIdx hn k (cyclicSubIdx hn k i) = i := by
  apply Fin.ext
  dsimp only [cyclicSubIdx]
  by_cases h : i.val ≤ k.val
  · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
      rw [show k.val + n - i.val = (k.val - i.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    rw [show k.val + n - (k.val - i.val) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have h1 : (k.val + n - i.val) % n = k.val + n - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    rw [show k.val + n - (k.val + n - i.val) = i.val by omega,
        Nat.mod_eq_of_lt i.isLt]

theorem cyclicSubIdx_zero {n : Nat} (hn : 0 < n) (k : Fin n) :
    cyclicSubIdx hn k ⟨0, hn⟩ = k := by
  apply Fin.ext
  dsimp only [cyclicSubIdx]
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem cyclicSubIdx_self {n : Nat} (hn : 0 < n) (k : Fin n) :
    cyclicSubIdx hn k k = ⟨0, hn⟩ := by
  apply Fin.ext
  dsimp only [cyclicSubIdx]
  rw [show k.val + n - k.val = n by omega, Nat.mod_self]

theorem cyclicSubIdx_sub {n : Nat} (hn : 0 < n) (k a b : Fin n) :
    cyclicSubIdx hn (cyclicSubIdx hn k a) b =
    cyclicSubIdx hn k ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  dsimp only [cyclicSubIdx]
  -- Both sides are ≡ k - a - b (mod n); verify via modular arithmetic
  have hL : ((k.val + n - a.val) % n + n - b.val) % n = (k.val + 2 * n - a.val - b.val) % n := by
    by_cases h1 : a.val ≤ k.val
    · have hm1 : (k.val + n - a.val) % n = k.val - a.val := by
        rw [show k.val + n - a.val = (k.val - a.val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1]
      rw [show k.val + 2 * n - a.val - b.val = (k.val - a.val + n - b.val) + n by omega,
          Nat.add_mod_right]
    · have hm1 : (k.val + n - a.val) % n = k.val + n - a.val := Nat.mod_eq_of_lt (by omega)
      rw [hm1]
      congr 1; omega
  have hR : (k.val + n - (a.val + b.val) % n) % n = (k.val + 2 * n - a.val - b.val) % n := by
    by_cases h1 : a.val + b.val < n
    · rw [Nat.mod_eq_of_lt h1]
      rw [show k.val + 2 * n - a.val - b.val = (k.val + n - (a.val + b.val)) + n by omega,
          Nat.add_mod_right]
    · have hm1 : (a.val + b.val) % n = a.val + b.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1]
      congr 1; omega
  rw [hL, hR]

instance cyclicCRing (R : Type u) [CRing R] (n : Nat) (hn : 0 < n) : CRing (CyclicRing R n hn) where
  zero := ⟨fun _ => CRing.zero⟩
  one := ⟨fun k => if k.val = 0 then CRing.one else CRing.zero⟩
  add := fun u v => ⟨fun k => CRing.add (u.val k) (v.val k)⟩
  neg := fun u => ⟨fun k => CRing.neg (u.val k)⟩
  mul := fun u v => ⟨fun k => CRing.finSum (fun i : Fin n => CRing.mul (u.val i) (v.val (cyclicSubIdx hn k i)))⟩
  add_assoc := fun u v w => CyclicRing.ext fun k => CRing.add_assoc _ _ _
  add_comm := fun u v => CyclicRing.ext fun k => CRing.add_comm _ _
  zero_add := fun u => CyclicRing.ext fun k => CRing.zero_add _
  neg_add_cancel := fun u => CyclicRing.ext fun k => CRing.neg_add_cancel _
  mul_comm := fun u v => CyclicRing.ext fun k => by
    dsimp only []
    let σ : Fin n → Fin n := cyclicSubIdx hn k
    have hinv : ∀ i, σ (σ i) = i := cyclicSubIdx_inv hn k
    rw [← CRing.finSum_bijection σ σ hinv hinv]
    apply CRing.finSum_congr; intro i
    dsimp only [σ]; rw [cyclicSubIdx_inv hn k i, CRing.mul_comm]
  mul_assoc := fun u v w => CyclicRing.ext fun k => by
    dsimp only []
    calc
      CRing.finSum (fun i => CRing.mul (CRing.finSum (fun j => CRing.mul (u.val j) (v.val (cyclicSubIdx hn i j))))
                                       (w.val (cyclicSubIdx hn k i)))
          = CRing.finSum (fun i => CRing.finSum (fun j =>
              CRing.mul (CRing.mul (u.val j) (v.val (cyclicSubIdx hn i j))) (w.val (cyclicSubIdx hn k i)))) :=
              CRing.finSum_congr (fun i => (CRing.finSum_mul_right _ _).symm)
      _ = CRing.finSum (fun j => CRing.finSum (fun i =>
              CRing.mul (CRing.mul (u.val j) (v.val (cyclicSubIdx hn i j))) (w.val (cyclicSubIdx hn k i)))) :=
              CRing.finSum_comm _
      _ = CRing.finSum (fun j => CRing.mul (u.val j)
              (CRing.finSum (fun r => CRing.mul (v.val r) (w.val (cyclicSubIdx hn (cyclicSubIdx hn k j) r))))) := by
              apply CRing.finSum_congr; intro j
              rw [← CRing.finSum_mul_left]
              let σ : Fin n → Fin n := fun r => ⟨(j.val + r.val) % n, Nat.mod_lt _ hn⟩
              let τ : Fin n → Fin n := fun i => cyclicSubIdx hn i j
              have hστ : ∀ i : Fin n, σ (τ i) = i := by
                intro i; apply Fin.ext; dsimp only [σ, τ, cyclicSubIdx]
                by_cases h : j.val ≤ i.val
                · have hm : (i.val + n - j.val) % n = i.val - j.val := by
                    rw [show i.val + n - j.val = (i.val - j.val) + n by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hm, show j.val + (i.val - j.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
                · have hm : (i.val + n - j.val) % n = i.val + n - j.val := Nat.mod_eq_of_lt (by omega)
                  rw [hm, show j.val + (i.val + n - j.val) = i.val + n by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              have hτσ : ∀ r : Fin n, τ (σ r) = r := by
                intro r; apply Fin.ext; dsimp only [σ, τ, cyclicSubIdx]
                by_cases h : j.val + r.val < n
                · rw [Nat.mod_eq_of_lt h, show j.val + r.val + n - j.val = r.val + n by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
                · have hm : (j.val + r.val) % n = j.val + r.val - n := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hm, show j.val + r.val - n + n - j.val = r.val by omega, Nat.mod_eq_of_lt r.isLt]
              rw [← CRing.finSum_bijection σ τ hστ hτσ]
              apply CRing.finSum_congr; intro r
              have h1 : cyclicSubIdx hn (σ r) j = r := hτσ r
              rw [CRing.mul_assoc, h1, cyclicSubIdx_sub hn k j r]
  one_mul := fun u => CyclicRing.ext fun k => by
    dsimp only []
    rw [CRing.finSum_single ⟨0, hn⟩]
    · simp [cyclicSubIdx_zero, CRing.one_mul]
    · intro i hi
      have hne : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
      simp [hne, CRing.zero_mul]
  left_distrib := fun u v w => CyclicRing.ext fun k => by
    dsimp only []
    change CRing.finSum (fun i => CRing.mul (u.val i) (CRing.add (v.val (cyclicSubIdx hn k i)) (w.val (cyclicSubIdx hn k i)))) =
           CRing.add (CRing.finSum _) (CRing.finSum _)
    rw [← CRing.finSum_add]
    apply CRing.finSum_congr; intro i; exact CRing.left_distrib _ _ _

def cyclicEmbed {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    RingHom R (CyclicRing R n hn) where
  toFun := fun c => ⟨fun k => if k.val = 0 then c else CRing.zero⟩
  map_zero := CyclicRing.ext fun k => by
    change (if k.val = 0 then CRing.zero else CRing.zero) = (CRing.zero : R)
    by_cases h : k.val = 0 <;> simp [h]
  map_one := rfl
  map_add := fun a b => CyclicRing.ext fun k => by
    change (if k.val = 0 then CRing.add a b else CRing.zero) =
           CRing.add (if k.val = 0 then a else CRing.zero) (if k.val = 0 then b else CRing.zero)
    by_cases h : k.val = 0 <;> simp [h, CRing.zero_add]
  map_mul := fun a b => CyclicRing.ext fun k => by
    change (if k.val = 0 then CRing.mul a b else CRing.zero) =
           CRing.finSum (fun i : Fin n =>
             CRing.mul (if i.val = 0 then a else CRing.zero)
                       (if (cyclicSubIdx hn k i).val = 0 then b else CRing.zero))
    rw [CRing.finSum_single ⟨0, hn⟩]
    · simp only [ite_true, cyclicSubIdx_zero]
      by_cases h : k.val = 0 <;> simp [h, CRing.mul_zero]
    · intro i hi
      have hne : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
      simp [hne, CRing.zero_mul]

def cyclicBasis {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (r : Fin n) :
    CyclicRing R n hn :=
  ⟨fun k => if k = r then CRing.one else CRing.zero⟩

theorem cyclicBasis_mul {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (r s : Fin n) :
    CRing.mul (cyclicBasis (R := R) hn r) (cyclicBasis (R := R) hn s) =
    cyclicBasis (R := R) hn ⟨(r.val + s.val) % n, Nat.mod_lt _ hn⟩ := by
  apply CyclicRing.ext; intro k
  change CRing.finSum (fun i : Fin n =>
    CRing.mul (if i = r then CRing.one else CRing.zero)
              (if cyclicSubIdx hn k i = s then CRing.one else CRing.zero)) =
    (if k = ⟨(r.val + s.val) % n, Nat.mod_lt _ hn⟩ then CRing.one else CRing.zero)
  rw [CRing.finSum_single r]
  · simp only [ite_true, CRing.one_mul]
    have hiff : cyclicSubIdx hn k r = s ↔ k = ⟨(r.val + s.val) % n, Nat.mod_lt _ hn⟩ := by
      constructor
      · intro h
        apply Fin.ext
        have hv : (k.val + n - r.val) % n = s.val := congrArg Fin.val h
        by_cases hkr : r.val ≤ k.val
        · have hm : (k.val + n - r.val) % n = k.val - r.val := by
            rw [show k.val + n - r.val = (k.val - r.val) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm] at hv
          change k.val = (r.val + s.val) % n
          rw [show r.val + s.val = k.val by omega, Nat.mod_eq_of_lt k.isLt]
        · have hm : (k.val + n - r.val) % n = k.val + n - r.val := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hv
          change k.val = (r.val + s.val) % n
          rw [show r.val + s.val = k.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · intro h; subst h
        apply Fin.ext; dsimp only [cyclicSubIdx]
        by_cases hlt : r.val + s.val < n
        · rw [Nat.mod_eq_of_lt hlt, show r.val + s.val + n - r.val = s.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        · have hm : (r.val + s.val) % n = r.val + s.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm, show r.val + s.val - n + n - r.val = s.val by omega, Nat.mod_eq_of_lt s.isLt]
    by_cases hk : k = ⟨(r.val + s.val) % n, Nat.mod_lt _ hn⟩
    · have h1 : cyclicSubIdx hn k r = s := hiff.mpr hk
      split <;> first | rfl | contradiction
    · have hns : cyclicSubIdx hn k r ≠ s := fun hc => hk (hiff.mp hc)
      split <;> first | rfl | contradiction
  · intro i hi; simp [hi, CRing.zero_mul]

theorem cyclicBasis_npow {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (r : Fin n) (k : Nat) :
    CRing.npow (cyclicBasis (R := R) hn r) k =
    cyclicBasis (R := R) hn ⟨(k * r.val) % n, Nat.mod_lt _ hn⟩ := by
  induction k with
  | zero =>
    apply CyclicRing.ext; intro j
    simp only [CRing.npow_zero, Nat.zero_mul]
    change (if j.val = 0 then (CRing.one : R) else CRing.zero) =
           (if j = ⟨0 % n, Nat.mod_lt _ hn⟩ then CRing.one else CRing.zero)
    have hiff : j.val = 0 ↔ j = ⟨0 % n, Nat.mod_lt _ hn⟩ := by
      constructor
      · intro h; exact Fin.ext (by simp [h])
      · intro h; have := congrArg Fin.val h; simpa using this
    by_cases h : j.val = 0
    · have h1 := hiff.mp h
      split <;> first | rfl | contradiction
    · have h' : j ≠ ⟨0 % n, Nat.mod_lt _ hn⟩ := fun hc => h (hiff.mpr hc)
      split <;> first | rfl | contradiction
  | succ k ih =>
    rw [CRing.npow_succ, ih, cyclicBasis_mul]
    congr 1; apply Fin.ext
    change ((k * r.val) % n + r.val) % n = ((k + 1) * r.val) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

theorem cyclicBasis_isAlgebraic {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {n : Nat} (hn : 0 < n) (r : Fin n) :
    IsAlgebraic (RingHom.comp (cyclicEmbed hn) ι) (cyclicBasis hn r) := by
  -- Annihilated by T^n - 1
  let pCoeffs : Fin (n + 1) → K := fun j =>
    if j.val = 0 then CRing.neg CRing.one
    else if j.val = n then CRing.one
    else CRing.zero
  refine ⟨listOfFin pCoeffs, ⟨CRing.one, ?_, Field.one_ne_zero⟩, ?_⟩
  · have hmem := mem_listOfFin pCoeffs ⟨n, Nat.lt_succ_self n⟩
    have hval : pCoeffs ⟨n, Nat.lt_succ_self n⟩ = CRing.one := by
      dsimp only [pCoeffs]; simp [Nat.ne_of_gt hn]
    rw [hval] at hmem; exact hmem
  · rw [polyEval_listOfFin]
    rw [CRing.finSum_succ_first]
    have h0 : pCoeffs ⟨0, Nat.zero_lt_succ n⟩ = CRing.neg CRing.one := by simp [pCoeffs]
    rw [h0, (RingHom.comp (cyclicEmbed hn) ι).map_neg, (RingHom.comp (cyclicEmbed hn) ι).map_one,
        CRing.npow_zero, CRing.mul_one]
    have htail : CRing.finSum (fun i : Fin n =>
        CRing.mul ((RingHom.comp (cyclicEmbed hn) ι).toFun (pCoeffs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
                  (CRing.npow (cyclicBasis hn r) (i.val + 1))) = CRing.one := by
      rw [CRing.finSum_single ⟨n - 1, by omega⟩]
      · have hne : n - 1 + 1 = n := by omega
        have h1 : pCoeffs ⟨n - 1 + 1, Nat.succ_lt_succ (by omega)⟩ = CRing.one := by
          dsimp only [pCoeffs]; simp [hne, Nat.ne_of_gt hn]
        rw [h1, (RingHom.comp (cyclicEmbed hn) ι).map_one, CRing.one_mul, hne, cyclicBasis_npow]
        have hidx0 : (⟨(n * r.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
          Fin.ext (Nat.mul_mod_right n r.val)
        rw [hidx0]
        apply CyclicRing.ext; intro j
        change (if j = ⟨0, hn⟩ then (CRing.one : F) else CRing.zero) =
               (if j.val = 0 then CRing.one else CRing.zero)
        have hiff : j = ⟨0, hn⟩ ↔ j.val = 0 := ⟨fun h => by rw [h], fun h => Fin.ext h⟩
        by_cases hj : j.val = 0
        · have h1 := hiff.mpr hj
          split <;> first | rfl | contradiction
        · have hne' : j ≠ ⟨0, hn⟩ := fun hc => hj (hiff.mp hc)
          split <;> first | rfl | contradiction
      · intro i hi
        have hne2 : i.val + 1 ≠ n := by
          intro hc; apply hi; exact Fin.ext (show i.val = n - 1 by omega)
        have h0' : pCoeffs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = CRing.zero := by
          dsimp only [pCoeffs]; simp [hne2]
        rw [h0', (RingHom.comp (cyclicEmbed hn) ι).map_zero, CRing.zero_mul]
    rw [htail, CRing.neg_add_cancel]

theorem cyclic_eq_finSum_basis {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (u : CyclicRing R n hn) :
    u = CRing.finSum (fun r : Fin n => CRing.mul (cyclicEmbed hn |>.toFun (u.val r)) (cyclicBasis hn r)) := by
  apply CyclicRing.ext; intro k
  have hval_sum : ∀ (m : Nat) (f : Fin m → CyclicRing R n hn),
      (CRing.finSum f).val k = CRing.finSum (fun i => (f i).val k) := by
    intro m; induction m with
    | zero => intro f; rfl
    | succ m ihm =>
      intro f
      change CRing.add ((CRing.finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val k) _ = _
      rw [ihm]; rfl
  rw [hval_sum, CRing.finSum_single k]
  · change u.val k = CRing.finSum (fun i : Fin n =>
      CRing.mul (if i.val = 0 then u.val k else CRing.zero)
                (if cyclicSubIdx hn k i = k then CRing.one else CRing.zero))
    rw [CRing.finSum_single ⟨0, hn⟩]
    · simp [cyclicSubIdx_zero, CRing.mul_one]
    · intro i hi
      have hne : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
      simp [hne, CRing.zero_mul]
  · intro r hr
    change CRing.finSum (fun i : Fin n =>
      CRing.mul (if i.val = 0 then u.val r else CRing.zero)
                (if cyclicSubIdx hn k i = r then CRing.one else CRing.zero)) = CRing.zero
    rw [CRing.finSum_single ⟨0, hn⟩]
    · simp [cyclicSubIdx_zero, Ne.symm hr, CRing.mul_zero]
    · intro i hi
      have hne : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
      simp [hne, CRing.zero_mul]

/-- Regular representation matrix `L_u` of `u ∈ F[C_m]` in the standard basis. -/
def regMat {F : Type u} [CRing F] {m : Nat} (hm : 0 < m) (u : CyclicRing F m hm) : Mat m F :=
  fun i j => u.val (cyclicSubIdx hm i j)

theorem regMat_zero {F : Type u} [CRing F] {m : Nat} (hm : 0 < m) :
    regMat hm (CRing.zero : CyclicRing F m hm) = matZero := rfl

theorem regMat_one {F : Type u} [CRing F] {m : Nat} (hm : 0 < m) :
    regMat hm (CRing.one : CyclicRing F m hm) = matOne := by
  funext i j
  dsimp only [regMat, matOne]
  change (if (cyclicSubIdx hm i j).val = 0 then CRing.one else CRing.zero) =
         (if i = j then CRing.one else CRing.zero)
  have hiff : (cyclicSubIdx hm i j).val = 0 ↔ i = j := by
    constructor
    · intro h
      have h0 : cyclicSubIdx hm i j = ⟨0, hm⟩ := Fin.ext h
      have h1 := congrArg (cyclicSubIdx hm i) h0
      rw [cyclicSubIdx_inv, cyclicSubIdx_zero] at h1
      exact h1.symm
    · intro h; subst h; rw [cyclicSubIdx_self]
  by_cases hij : i = j
  · subst hij; rw [cyclicSubIdx_self]; simp
  · have hne : (cyclicSubIdx hm i j).val ≠ 0 := fun hc => hij (hiff.mp hc)
    simp [hij, hne]

theorem regMat_add {F : Type u} [CRing F] {m : Nat} (hm : 0 < m) (u v : CyclicRing F m hm) :
    regMat hm (CRing.add u v) = matAdd (regMat hm u) (regMat hm v) := rfl

theorem regMat_mul {F : Type u} [CRing F] {m : Nat} (hm : 0 < m) (u v : CyclicRing F m hm) :
    regMat hm (CRing.mul u v) = matMul (regMat hm u) (regMat hm v) := by
  funext i j
  dsimp only [regMat, matMul]
  change CRing.finSum (fun r : Fin m => CRing.mul (u.val r) (v.val (cyclicSubIdx hm (cyclicSubIdx hm i j) r))) =
         CRing.finSum (fun k : Fin m => CRing.mul (u.val (cyclicSubIdx hm i k)) (v.val (cyclicSubIdx hm k j)))
  let σ : Fin m → Fin m := fun k => cyclicSubIdx hm i k
  have hinv : ∀ k, σ (σ k) = k := cyclicSubIdx_inv hm i
  rw [← CRing.finSum_bijection σ σ hinv hinv]
  apply CRing.finSum_congr; intro k
  dsimp only [σ]
  apply congrArg (CRing.mul _)
  apply congrArg v.val
  rw [cyclicSubIdx_sub hm i j (cyclicSubIdx hm i k)]
  apply Fin.ext; dsimp only [cyclicSubIdx]
  -- (i + m - (j + (i + m - k) % m) % m) % m = (k + m - j) % m
  have h1 : (j.val + (i.val + m - k.val) % m) % m = (j.val + i.val + m - k.val) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [h1]
  -- Both sides are congruent to k - j (mod m)
  let t := j.val + i.val + m - k.val
  have ht_bound : t < 3 * m := by omega
  have hL : (i.val + m - t % m) % m = (k.val + m - j.val) % m := by
    by_cases h1 : t < m
    · rw [Nat.mod_eq_of_lt h1]
      rw [show i.val + m - t = k.val - j.val by omega]
      rw [show k.val + m - j.val = (k.val - j.val) + m by omega, Nat.add_mod_right]
    · by_cases h2 : t < 2 * m
      · have hmod : t % m = t - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        congr 1; omega
      · have hmod : t % m = t - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
              show t - m - m = t - 2 * m by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        rw [show i.val + m - (t - 2 * m) = (k.val + m - j.val) + m by omega, Nat.add_mod_right]
  exact hL

theorem regMat_polyEval {K : Type u} {F : Type v} [CRing K] [CRing F] {m : Nat} (hm : 0 < m)
    (ι : RingHom K F) (p : List K) (u : CyclicRing F m hm) :
    regMat hm (polyEval (RingHom.comp (cyclicEmbed hm) ι) p u) = matEval ι p (regMat hm u) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [polyEval, matEval, regMat_add, regMat_mul, ih]
    apply congrArg (fun x => matAdd x _)
    funext i j
    dsimp only [regMat, matScale, matOne, RingHom.comp, cyclicEmbed]
    have hiff : (cyclicSubIdx hm i j).val = 0 ↔ i = j := by
      constructor
      · intro h
        have h0 : cyclicSubIdx hm i j = ⟨0, hm⟩ := Fin.ext h
        have h1 := congrArg (cyclicSubIdx hm i) h0
        rw [cyclicSubIdx_inv, cyclicSubIdx_zero] at h1
        exact h1.symm
      · intro h; subst h; rw [cyclicSubIdx_self]
    by_cases hij : i = j
    · subst hij; rw [cyclicSubIdx_self]; simp [CRing.mul_one]
    · have hne : (cyclicSubIdx hm i j).val ≠ 0 := fun hc => hij (hiff.mp hc)
      simp [hij, hne, CRing.mul_zero]

theorem matTrace_regMat {F : Type u} [CRing F] {m : Nat} (hm : 0 < m) (u : CyclicRing F m hm) :
    matTrace (regMat hm u) = CRing.mul (CRing.natCast m) (u.val ⟨0, hm⟩) := by
  dsimp only [matTrace, regMat]
  rw [← CRing.finSum_const (n := m)]
  apply CRing.finSum_congr; intro i
  rw [cyclicSubIdx_self]

/-- Separable Coefficient Theorem for `F[C_m]`:
    When `m · 1_K ≠ 0` in `K`, an element `u ∈ F[C_m]` is algebraic over `K` if and only if
    every coefficient `u_r ∈ F` (`r ∈ Fin m`) is algebraic over `K`. -/
theorem cyclic_algebraic_iff_coeffs {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {m : Nat} (hm : 0 < m)
    (hm_ne : (CRing.natCast m : K) ≠ CRing.zero) (u : CyclicRing F m hm) :
    IsAlgebraic (RingHom.comp (cyclicEmbed hm) ι) u ↔ ∀ r : Fin m, IsAlgebraic ι (u.val r) := by
  constructor
  · intro hu r
    -- Multiply u by e_{-r}: its 0-th coordinate is u r
    let negR : Fin m := cyclicSubIdx hm ⟨0, hm⟩ r
    let v : CyclicRing F m hm := CRing.mul (cyclicBasis hm negR) u
    have hv_alg : IsAlgebraic (RingHom.comp (cyclicEmbed hm) ι) v :=
      isAlgebraic_mul _ (cyclicBasis_isAlgebraic ι hm negR) hu
    rcases hv_alg with ⟨P, hP, hPeval⟩
    have hMP : matEval ι P (regMat hm v) = matZero := by
      rw [← regMat_polyEval hm ι P v, hPeval]; rfl
    have htr_alg : IsAlgebraic ι (matTrace (regMat hm v)) :=
      matTrace_isAlgebraic ι m (regMat hm v) P hP hMP
    rw [matTrace_regMat hm v] at htr_alg
    -- Compute v.val ⟨0, hm⟩ = u.val r
    have hv0 : v.val ⟨0, hm⟩ = u.val r := by
      change CRing.finSum (fun i : Fin m =>
        CRing.mul (if i = negR then CRing.one else CRing.zero)
                  (u.val (cyclicSubIdx hm ⟨0, hm⟩ i))) = u.val r
      rw [CRing.finSum_single negR]
      · simp only [ite_true, CRing.one_mul]
        rw [cyclicSubIdx_inv hm ⟨0, hm⟩ r]
      · intro i hi; simp [hi, CRing.zero_mul]
    rw [hv0, ← ι.map_natCast m] at htr_alg
    exact isAlgebraic_of_mul_unit ι hm_ne htr_alg
  · intro hall
    rw [cyclic_eq_finSum_basis hm u]
    apply isAlgebraic_finSum (RingHom.comp (cyclicEmbed hm) ι)
    intro r
    apply isAlgebraic_mul _ _ (cyclicBasis_isAlgebraic ι hm r)
    rcases hall r with ⟨p, hp, heval⟩
    refine ⟨p, hp, ?_⟩
    rw [← polyEval_comp ι (cyclicEmbed hm) p (u.val r), heval, (cyclicEmbed hm).map_zero]

/-! ### Residue-Class Folding Homomorphism and Frobenius Kernel Nilpotency -/

def foldIdx {q m : Nat} (r : Fin m) (j : Fin q) : Fin (q * m) :=
  ⟨r.val + j.val * m, by
    have hj : j.val + 1 ≤ q := j.isLt
    have h1 : r.val + j.val * m < m + j.val * m := Nat.add_lt_add_right r.isLt _
    have h2 : m + j.val * m = (j.val + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
    have h3 : (j.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m hj
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩

def foldHom {R : Type u} [CRing R] {q m : Nat} (hq : 0 < q) (hm : 0 < m) :
    RingHom (CyclicRing R (q * m) (Nat.mul_pos hq hm)) (CyclicRing R m hm) where
  toFun := fun u => ⟨fun r => CRing.finSum (fun j : Fin q => u.val (foldIdx r j))⟩
  map_zero := CyclicRing.ext fun _ => CRing.finSum_zero q
  map_one := CyclicRing.ext fun r => by
    change CRing.finSum (fun j : Fin q => if (foldIdx r j).val = 0 then CRing.one else CRing.zero) =
           (if r.val = 0 then CRing.one else CRing.zero)
    by_cases hr : r.val = 0
    · simp only [hr, ite_true]
      rw [CRing.finSum_single ⟨0, hq⟩]
      · simp [foldIdx, hr]
      · intro j hj
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hc => hj (Fin.ext hc))
        have hne : (foldIdx r j).val ≠ 0 := by
          dsimp only [foldIdx]
          have : 1 * m ≤ j.val * m := Nat.mul_le_mul_right m hjpos
          omega
        exact ite_eq_right (fun hc => absurd hc hne)
    · simp only [hr, ite_false]
      calc
        CRing.finSum (fun j : Fin q => if (foldIdx r j).val = 0 then (CRing.one : R) else CRing.zero)
            = CRing.finSum (fun _ : Fin q => (CRing.zero : R)) := by
                apply CRing.finSum_congr; intro j
                have hne : (foldIdx r j).val ≠ 0 := by dsimp only [foldIdx]; omega
                exact ite_eq_right (fun hc => absurd hc hne)
        _ = CRing.zero := CRing.finSum_zero q
  map_add := fun u v => CyclicRing.ext fun r => CRing.finSum_add _ _
  map_mul := fun u v => CyclicRing.ext fun r => by
    -- LHS: ∑_{j : Fin q} ∑_{i : Fin (q*m)} u_i * v_{(r + j*m - i) mod qm}
    -- RHS: ∑_{s : Fin m} (∑_{a : Fin q} u_{s+am}) * (∑_{b : Fin q} v_{(r-s mod m) + bm})
    change CRing.finSum (fun j : Fin q =>
      CRing.finSum (fun i : Fin (q * m) =>
        CRing.mul (u.val i) (v.val (cyclicSubIdx (Nat.mul_pos hq hm) (foldIdx r j) i)))) =
      CRing.finSum (fun s : Fin m =>
        CRing.mul (CRing.finSum (fun a : Fin q => u.val (foldIdx s a)))
                  (CRing.finSum (fun b : Fin q => v.val (foldIdx (cyclicSubIdx hm r s) b))))
    rw [CRing.finSum_comm]
    rw [CRing.finSum_mul_split (q := q) (m := m)]
    apply CRing.finSum_congr; intro s
    rw [← CRing.finSum_mul_right]
    apply CRing.finSum_congr; intro a
    rw [← CRing.finSum_mul_left]
    -- Show ∑_{j : Fin q} u_{s+am} * v_{(r+jm - (s+am)) mod qm} = ∑_{b : Fin q} u_{s+am} * v_{(r-s mod m) + bm}
    -- Reindex b = (r + j*m - (s + a*m)) / m mod q
    let t : Fin m := cyclicSubIdx hm r s
    -- Note: (r.val + j.val * m + q * m - (s.val + a.val * m)) % (q * m)
    -- equals t.val + b * m where b = (j + q - a - carry) % q
    let carry : Nat := if s.val ≤ r.val then 0 else 1
    let σ : Fin q → Fin q := fun j => ⟨(j.val + 2 * q - a.val - carry) % q, Nat.mod_lt _ hq⟩
    let τ : Fin q → Fin q := fun b => ⟨(b.val + a.val + carry) % q, Nat.mod_lt _ hq⟩
    have hστ : ∀ b : Fin q, σ (τ b) = b := by
      intro b; apply Fin.ext; dsimp only [σ, τ]
      have h1 : ((b.val + a.val + carry) % q + 2 * q - a.val - carry) % q =
                (b.val + 2 * q) % q := by
        have hlt : b.val + a.val + carry < 3 * q := by
          have : carry ≤ 1 := by dsimp only [carry]; split <;> omega
          omega
        by_cases c1 : b.val + a.val + carry < q
        · rw [Nat.mod_eq_of_lt c1]; congr 1; omega
        · by_cases c2 : b.val + a.val + carry < 2 * q
          · have hm1 : (b.val + a.val + carry) % q = b.val + a.val + carry - q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hm1]
            rw [show b.val + a.val + carry - q + 2 * q - a.val - carry = b.val + q by omega,
                show b.val + 2 * q = b.val + q + q by omega,
                Nat.add_mod_right, Nat.add_mod_right, Nat.add_mod_right]
          · have hm1 : (b.val + a.val + carry) % q = b.val + a.val + carry - 2 * q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                  show b.val + a.val + carry - q - q = b.val + a.val + carry - 2 * q by omega,
                  Nat.mod_eq_of_lt (by omega)]
            rw [hm1]
            rw [show b.val + a.val + carry - 2 * q + 2 * q - a.val - carry = b.val by omega,
                show b.val + 2 * q = b.val + q + q by omega, Nat.add_mod_right, Nat.add_mod_right]
      rw [h1, show b.val + 2 * q = b.val + q + q by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    have hτσ : ∀ j : Fin q, τ (σ j) = j := by
      intro j; apply Fin.ext; dsimp only [σ, τ]
      have h1 : ((j.val + 2 * q - a.val - carry) % q + a.val + carry) % q =
                (j.val + 2 * q) % q := by
        have hc : carry ≤ 1 := by dsimp only [carry]; split <;> omega
        rw [Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1, show j.val + 2 * q = j.val + q + q by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [← CRing.finSum_bijection σ τ hστ hτσ (fun b => CRing.mul (u.val (foldIdx s a)) (v.val (foldIdx t b)))]
    apply CRing.finSum_congr; intro j
    apply congrArg (CRing.mul _)
    apply congrArg v.val
    apply Fin.ext
    dsimp only [cyclicSubIdx, foldIdx, t, σ]
    -- Show (r + jm + qm - (s + am)) % qm = ((r + m - s) % m) + ((j + 2q - a - carry) % q) * m
    have hqm : (r.val + j.val * m + q * m - (s.val + a.val * m)) % (q * m) =
               (r.val + m - s.val) % m + ((j.val + 2 * q - a.val - carry) % q) * m := by
      have hcarry_eq : r.val + carry * m = (r.val + m - s.val) % m + s.val := by
        dsimp only [carry]
        by_cases hsr : s.val ≤ r.val
        · simp only [hsr, ite_true, Nat.zero_mul, Nat.add_zero]
          have hm1 : (r.val + m - s.val) % m = r.val - s.val := by
            rw [show r.val + m - s.val = (r.val - s.val) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1]; omega
        · simp only [hsr, ite_false, Nat.one_mul]
          have hm1 : (r.val + m - s.val) % m = r.val + m - s.val := Nat.mod_eq_of_lt (by omega)
          rw [hm1]; omega
      have hnum : r.val + j.val * m + q * m - (s.val + a.val * m) + q * m =
                  (r.val + m - s.val) % m + (j.val + 2 * q - a.val - carry) * m := by
        have h1 : carry ≤ 1 := by dsimp only [carry]; split <;> omega
        have h2 : a.val + carry ≤ j.val + 2 * q := by omega
        have h3 : (j.val + 2 * q - a.val - carry) * m + (a.val + carry) * m = (j.val + 2 * q) * m := by
          rw [← Nat.add_mul]; congr 1; omega
        have h4 : (j.val + 2 * q) * m = j.val * m + q * m + q * m := by
          rw [Nat.add_mul, show 2 * q = q + q by omega, Nat.add_mul, Nat.add_assoc]
        have h5 : (a.val + carry) * m = a.val * m + carry * m := Nat.add_mul _ _ _
        have h6 : s.val + a.val * m ≤ r.val + j.val * m + q * m := by
          have : a.val + 1 ≤ q := a.isLt
          have : (a.val + 1) * m ≤ q * m := Nat.mul_le_mul_right m this
          rw [Nat.succ_mul] at this
          omega
        omega
      rw [← Nat.add_mod_right _ (q * m), hnum]
      -- (t0 + X * m) % (q * m) = t0 + (X % q) * m where t0 < m
      let t0 := (r.val + m - s.val) % m
      let X := j.val + 2 * q - a.val - carry
      have ht0 : t0 < m := Nat.mod_lt _ hm
      have hdiv : X = (X % q) + (X / q) * q := by
        have := Nat.div_add_mod X q
        rw [Nat.mul_comm] at this
        omega
      have hrewrite : t0 + X * m = (t0 + (X % q) * m) + (X / q) * (q * m) := by
        have hmul : X * m = (X % q) * m + (X / q) * (q * m) := by
          calc
            X * m = (X % q + X / q * q) * m := congrArg (· * m) hdiv
            _ = (X % q) * m + (X / q) * q * m := Nat.add_mul _ _ _
            _ = (X % q) * m + (X / q) * (q * m) := by rw [Nat.mul_assoc]
        rw [hmul, Nat.add_assoc]
      change (t0 + X * m) % (q * m) = t0 + (X % q) * m
      rw [hrewrite, Nat.add_mul_mod_self_right]
      apply Nat.mod_eq_of_lt
      have hxlt : X % q + 1 ≤ q := Nat.mod_lt X hq
      have h1 : t0 + (X % q) * m < m + (X % q) * m := Nat.add_lt_add_right ht0 _
      have h2 : m + (X % q) * m = (X % q + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right m hxlt)
    exact hqm

/-- Frobenius Kernel Nilpotency Lemma:
    If `p` is prime with `p · 1_F = 0` in `F`, then every element `z ∈ ker(foldHom : F[C_{p^e m}] → F[C_m])`
    satisfies `z^(p^e) = 0`. -/
theorem ker_foldHom_nilpotent {F : Type u} [CRing F] {p e m : Nat}
    (hp : IsPrime p) (hchar : (CRing.natCast p : F) = CRing.zero) (hm : 0 < m)
    {z : CyclicRing F (p ^ e * m) (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm)}
    (hz : (foldHom (Nat.pow_pos (by have := hp.1; omega)) hm).toFun z = CRing.zero) :
    CRing.npow z (p ^ e) = CRing.zero := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  have hn_pos : 0 < p ^ e * m := Nat.mul_pos hpe_pos hm
  have hchar_C : (CRing.natCast p : CyclicRing F (p ^ e * m) hn_pos) = CRing.zero := by
    rw [← (cyclicEmbed hn_pos).map_natCast p, hchar, (cyclicEmbed hn_pos).map_zero]
  rw [cyclic_eq_finSum_basis hn_pos z]
  rw [frobenius_pow_finSum hp hchar_C e]
  rw [CRing.finSum_mul_split (q := p ^ e) (m := m)]
  rw [← CRing.finSum_zero (R := CyclicRing F (p ^ e * m) hn_pos) m]
  apply CRing.finSum_congr; intro r
  have hbasis_same : ∀ j : Fin (p ^ e),
      CRing.npow (cyclicBasis (R := F) hn_pos (foldIdx r j)) (p ^ e) =
      cyclicBasis (R := F) hn_pos ⟨(p ^ e * r.val) % (p ^ e * m), Nat.mod_lt _ hn_pos⟩ := by
    intro j
    rw [cyclicBasis_npow]
    congr 1; apply Fin.ext
    dsimp only [foldIdx]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (p ^ e) j.val, Nat.mul_assoc,
        Nat.add_mul_mod_self_right]
  have hterm : CRing.finSum (fun j : Fin (p ^ e) =>
      CRing.npow (CRing.mul ((cyclicEmbed hn_pos).toFun (z.val (foldIdx r j)))
                            (cyclicBasis (R := F) hn_pos (foldIdx r j))) (p ^ e)) =
      CRing.mul ((cyclicEmbed hn_pos).toFun
                   (CRing.npow (CRing.finSum (fun j : Fin (p ^ e) => z.val (foldIdx r j))) (p ^ e)))
                (cyclicBasis (R := F) hn_pos ⟨(p ^ e * r.val) % (p ^ e * m), Nat.mod_lt _ hn_pos⟩) := by
    rw [frobenius_pow_finSum hp hchar e, (cyclicEmbed hn_pos).map_finSum, ← CRing.finSum_mul_right]
    apply CRing.finSum_congr; intro j
    rw [CRing.mul_npow, hbasis_same j, (cyclicEmbed hn_pos).map_npow]
  change CRing.finSum (fun j : Fin (p ^ e) =>
      CRing.npow (CRing.mul ((cyclicEmbed hn_pos).toFun (z.val (foldIdx r j)))
                            (cyclicBasis (R := F) hn_pos (foldIdx r j))) (p ^ e)) = CRing.zero
  rw [hterm]
  have hfold_r : CRing.finSum (fun j : Fin (p ^ e) => z.val (foldIdx r j)) = CRing.zero := by
    have := congrArg (fun u : CyclicRing F m hm => u.val r) hz
    exact this
  rw [hfold_r, CRing.zero_npow hpe_pos, (cyclicEmbed hn_pos).map_zero, CRing.zero_mul]

/-! ### The `n`-Cyclic Refined Neutrosophic Ring `R_n(I)` (Basheer, Ahmad, Ali 2022) -/

/-- The `n`-cyclic refined neutrosophic ring `R_n(I) = { a_0 + a_1 I_1 + ... + a_n I_n | a_k ∈ R }`,
    with cyclic indeterminacy multiplication `I_i I_j = I_{(i+j) mod n}` (where index `0 : Fin n`
    represents `I_n` and `k : Fin n` for `1 ≤ k < n` represents `I_k`). -/
structure NeutrosophicRing (R : Type u) (n : Nat) (_hn : 0 < n) where
  a0 : R
  a : Fin n → R

theorem NeutrosophicRing.ext {R : Type u} {n : Nat} {hn : 0 < n} {x y : NeutrosophicRing R n hn}
    (h0 : x.a0 = y.a0) (ha : ∀ k : Fin n, x.a k = y.a k) : x = y := by
  cases x; cases y; simp at h0; subst h0; congr; funext k; exact ha k

/-- Universal Structure Map `Φ : R_n(I) → R × R[C_n]`, component 1 (`a_0`). -/
def nrPhi0 {R : Type u} {n : Nat} {hn : 0 < n} (x : NeutrosophicRing R n hn) : R := x.a0

/-- Universal Structure Map `Φ : R_n(I) → R × R[C_n]`, component 2
    (`c_0 = a_0 + a_n`, `c_k = a_k` for `1 ≤ k < n`). -/
def nrPhiC {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x : NeutrosophicRing R n hn) :
    CyclicRing R n hn :=
  ⟨fun k => if k.val = 0 then CRing.add x.a0 (x.a k) else x.a k⟩

def nrPhiInv {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (a0 : R) (c : CyclicRing R n hn) :
    NeutrosophicRing R n hn :=
  ⟨a0, fun k => if k.val = 0 then CRing.sub (c.val k) a0 else c.val k⟩

theorem nrPhiInv_left {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x : NeutrosophicRing R n hn) :
    nrPhiInv hn (nrPhi0 x) (nrPhiC hn x) = x := by
  apply NeutrosophicRing.ext
  · rfl
  · intro k
    dsimp only [nrPhiInv, nrPhi0, nrPhiC]
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]; rw [CRing.add_comm, CRing.add_sub_cancel]
    · simp only [hk, ite_false]

theorem nrPhi_injective {R : Type u} [CRing R] {n : Nat} (hn : 0 < n)
    {x y : NeutrosophicRing R n hn} (h0 : nrPhi0 x = nrPhi0 y) (hC : nrPhiC hn x = nrPhiC hn y) :
    x = y := by
  rw [← nrPhiInv_left hn x, ← nrPhiInv_left hn y, h0, hC]

/-- Explicit `n`-cyclic refined neutrosophic multiplication on `R_n(I)`:
    `(a_0, a) · (b_0, b) = (a_0 b_0, k ↦ a_0 b_k + a_k b_0 + ∑_i a_i b_{k-i})`. -/
def nrMul {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x y : NeutrosophicRing R n hn) :
    NeutrosophicRing R n hn :=
  ⟨CRing.mul x.a0 y.a0,
   fun k => CRing.add (CRing.add (CRing.mul x.a0 (y.a k)) (CRing.mul (x.a k) y.a0))
                      (CRing.finSum (fun i : Fin n => CRing.mul (x.a i) (y.a (cyclicSubIdx hn k i))))⟩

theorem nrPhiC_mul {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) (x y : NeutrosophicRing R n hn) :
    nrPhiC hn (nrMul hn x y) = CRing.mul (nrPhiC hn x) (nrPhiC hn y) := by
  apply CyclicRing.ext; intro k
  dsimp only [nrPhiC, nrMul]
  change (if k.val = 0 then CRing.add (CRing.mul x.a0 y.a0)
            (CRing.add (CRing.add (CRing.mul x.a0 (y.a k)) (CRing.mul (x.a k) y.a0))
                       (CRing.finSum (fun i : Fin n => CRing.mul (x.a i) (y.a (cyclicSubIdx hn k i)))))
          else CRing.add (CRing.add (CRing.mul x.a0 (y.a k)) (CRing.mul (x.a k) y.a0))
                         (CRing.finSum (fun i : Fin n => CRing.mul (x.a i) (y.a (cyclicSubIdx hn k i))))) =
         CRing.finSum (fun i : Fin n =>
           CRing.mul (if i.val = 0 then CRing.add x.a0 (x.a i) else x.a i)
                     (if (cyclicSubIdx hn k i).val = 0 then CRing.add y.a0 (y.a (cyclicSubIdx hn k i))
                      else y.a (cyclicSubIdx hn k i)))
  -- Split RHS into: ∑_i x.a i * y.a (k-i) + (extra term at i=0) + (extra term at i=k)
  -- Express (if i=0 then x.a0 + x.a i else x.a i) = (if i=0 then x.a0 else 0) + x.a i
  have hterm : ∀ i : Fin n,
      CRing.mul (if i.val = 0 then CRing.add x.a0 (x.a i) else x.a i)
                (if (cyclicSubIdx hn k i).val = 0 then CRing.add y.a0 (y.a (cyclicSubIdx hn k i))
                 else y.a (cyclicSubIdx hn k i)) =
      CRing.add
        (CRing.add
          (CRing.mul (if i.val = 0 then x.a0 else CRing.zero)
                     (if (cyclicSubIdx hn k i).val = 0 then y.a0 else CRing.zero))
          (CRing.add
            (CRing.mul (if i.val = 0 then x.a0 else CRing.zero) (y.a (cyclicSubIdx hn k i)))
            (CRing.mul (x.a i) (if (cyclicSubIdx hn k i).val = 0 then y.a0 else CRing.zero))))
        (CRing.mul (x.a i) (y.a (cyclicSubIdx hn k i))) := by
    intro i
    by_cases hi : i.val = 0 <;> by_cases hki : (cyclicSubIdx hn k i).val = 0 <;>
      simp only [hi, hki, ite_true, ite_false, CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.add_zero]
    · rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib]
      rw [CRing.add_assoc (CRing.mul x.a0 y.a0), ← CRing.add_assoc (CRing.mul (x.a i) y.a0),
          CRing.add_comm (CRing.mul (x.a i) y.a0) (CRing.mul x.a0 (y.a (cyclicSubIdx hn k i))),
          ← CRing.add_assoc (CRing.mul x.a0 y.a0), CRing.add_assoc (CRing.mul x.a0 y.a0)]
    · rw [CRing.right_distrib]
    · rw [CRing.left_distrib]
  rw [CRing.finSum_congr hterm, CRing.finSum_add, CRing.finSum_add, CRing.finSum_add]
  have h1 : CRing.finSum (fun i : Fin n =>
      CRing.mul (if i.val = 0 then x.a0 else CRing.zero)
                (if (cyclicSubIdx hn k i).val = 0 then y.a0 else CRing.zero)) =
      if k.val = 0 then CRing.mul x.a0 y.a0 else CRing.zero := by
    rw [CRing.finSum_single ⟨0, hn⟩]
    · simp only [ite_true, cyclicSubIdx_zero]
      by_cases hk : k.val = 0 <;> simp [hk, CRing.mul_zero]
    · intro i hi
      have hne : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
      simp [hne, CRing.zero_mul]
  have h2 : CRing.finSum (fun i : Fin n =>
      CRing.mul (if i.val = 0 then x.a0 else CRing.zero) (y.a (cyclicSubIdx hn k i))) =
      CRing.mul x.a0 (y.a k) := by
    rw [CRing.finSum_single ⟨0, hn⟩]
    · simp [cyclicSubIdx_zero]
    · intro i hi
      have hne : i.val ≠ 0 := fun hc => hi (Fin.ext hc)
      simp [hne, CRing.zero_mul]
  have h3 : CRing.finSum (fun i : Fin n =>
      CRing.mul (x.a i) (if (cyclicSubIdx hn k i).val = 0 then y.a0 else CRing.zero)) =
      CRing.mul (x.a k) y.a0 := by
    rw [CRing.finSum_single k]
    · simp [cyclicSubIdx_self]
    · intro i hi
      have hne : (cyclicSubIdx hn k i).val ≠ 0 := by
        intro h0
        apply hi
        have h1' := congrArg (cyclicSubIdx hn k) (Fin.ext h0 : cyclicSubIdx hn k i = ⟨0, hn⟩)
        rw [cyclicSubIdx_inv, cyclicSubIdx_zero] at h1'
        exact h1'
      simp [hne, CRing.mul_zero]
  rw [h1, h2, h3]
  by_cases hk : k.val = 0 <;> simp only [hk, ite_true, ite_false, CRing.zero_add, CRing.add_assoc]

instance neutrosophicCRing (R : Type u) [CRing R] (n : Nat) (hn : 0 < n) :
    CRing (NeutrosophicRing R n hn) where
  zero := ⟨CRing.zero, fun _ => CRing.zero⟩
  one := ⟨CRing.one, fun _ => CRing.zero⟩
  add := fun x y => ⟨CRing.add x.a0 y.a0, fun k => CRing.add (x.a k) (y.a k)⟩
  neg := fun x => ⟨CRing.neg x.a0, fun k => CRing.neg (x.a k)⟩
  mul := nrMul hn
  add_assoc := fun x y z => NeutrosophicRing.ext (CRing.add_assoc _ _ _) (fun _ => CRing.add_assoc _ _ _)
  add_comm := fun x y => NeutrosophicRing.ext (CRing.add_comm _ _) (fun _ => CRing.add_comm _ _)
  zero_add := fun x => NeutrosophicRing.ext (CRing.zero_add _) (fun _ => CRing.zero_add _)
  neg_add_cancel := fun x => NeutrosophicRing.ext (CRing.neg_add_cancel _) (fun _ => CRing.neg_add_cancel _)
  mul_assoc := fun x y z => nrPhi_injective hn
    (CRing.mul_assoc x.a0 y.a0 z.a0)
    (by rw [nrPhiC_mul, nrPhiC_mul, nrPhiC_mul, nrPhiC_mul, CRing.mul_assoc])
  mul_comm := fun x y => nrPhi_injective hn
    (CRing.mul_comm x.a0 y.a0)
    (by rw [nrPhiC_mul, nrPhiC_mul, CRing.mul_comm])
  one_mul := fun x => nrPhi_injective hn
    (CRing.one_mul x.a0)
    (by
      rw [nrPhiC_mul]
      have h1 : nrPhiC hn ⟨CRing.one, fun _ => CRing.zero⟩ = CRing.one :=
        CyclicRing.ext fun k => by
          change (if k.val = 0 then CRing.add (CRing.one : R) CRing.zero else CRing.zero) =
                 (if k.val = 0 then CRing.one else CRing.zero)
          by_cases hk : k.val = 0 <;> simp [hk, CRing.add_zero]
      rw [h1, CRing.one_mul])
  left_distrib := fun x y z => nrPhi_injective hn
    (CRing.left_distrib x.a0 y.a0 z.a0)
    (by
      have hadd : ∀ u v : NeutrosophicRing R n hn,
          nrPhiC hn ⟨CRing.add u.a0 v.a0, fun k => CRing.add (u.a k) (v.a k)⟩ =
          CRing.add (nrPhiC hn u) (nrPhiC hn v) := fun u v => CyclicRing.ext fun k => by
        dsimp only [nrPhiC]
        change (if k.val = 0 then CRing.add (CRing.add u.a0 v.a0) (CRing.add (u.a k) (v.a k))
                else CRing.add (u.a k) (v.a k)) =
               CRing.add (if k.val = 0 then CRing.add u.a0 (u.a k) else u.a k)
                         (if k.val = 0 then CRing.add v.a0 (v.a k) else v.a k)
        by_cases hk : k.val = 0
        · simp only [hk, ite_true]
          rw [CRing.add_assoc, ← CRing.add_assoc v.a0, CRing.add_comm v.a0 (u.a k),
              CRing.add_assoc (u.a k), ← CRing.add_assoc]
        · simp only [hk, ite_false]
      rw [nrPhiC_mul, hadd, CRing.left_distrib, ← nrPhiC_mul, ← nrPhiC_mul, ← hadd])

def nrEmbed {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    RingHom R (NeutrosophicRing R n hn) where
  toFun := fun c => ⟨c, fun _ => CRing.zero⟩
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => NeutrosophicRing.ext rfl (fun _ => (CRing.zero_add CRing.zero).symm)
  map_mul := fun a b => NeutrosophicRing.ext rfl (fun k => by
    change CRing.zero = CRing.add (CRing.add (CRing.mul a CRing.zero) (CRing.mul CRing.zero b))
                          (CRing.finSum (fun _ : Fin n => CRing.mul CRing.zero CRing.zero))
    rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add, CRing.zero_add]
    symm
    calc
      CRing.finSum (fun _ : Fin n => CRing.mul (CRing.zero : R) CRing.zero)
          = CRing.finSum (fun _ : Fin n => (CRing.zero : R)) :=
              CRing.finSum_congr (fun _ => CRing.zero_mul CRing.zero)
      _ = CRing.zero := CRing.finSum_zero n)

def nrPhi0Hom {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    RingHom (NeutrosophicRing R n hn) R where
  toFun := nrPhi0
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def nrPhiCHom {R : Type u} [CRing R] {n : Nat} (hn : 0 < n) :
    RingHom (NeutrosophicRing R n hn) (CyclicRing R n hn) where
  toFun := nrPhiC hn
  map_zero := CyclicRing.ext fun k => by
    change (if k.val = 0 then CRing.add CRing.zero CRing.zero else CRing.zero) = (CRing.zero : R)
    by_cases hk : k.val = 0 <;> simp [hk, CRing.zero_add]
  map_one := CyclicRing.ext fun k => by
    change (if k.val = 0 then CRing.add CRing.one CRing.zero else CRing.zero) =
           (if k.val = 0 then CRing.one else CRing.zero)
    by_cases hk : k.val = 0 <;> simp [hk, CRing.add_zero]
  map_add := fun u v => CyclicRing.ext fun k => by
    dsimp only [nrPhiC]
    change (if k.val = 0 then CRing.add (CRing.add u.a0 v.a0) (CRing.add (u.a k) (v.a k))
            else CRing.add (u.a k) (v.a k)) =
           CRing.add (if k.val = 0 then CRing.add u.a0 (u.a k) else u.a k)
                     (if k.val = 0 then CRing.add v.a0 (v.a k) else v.a k)
    by_cases hk : k.val = 0
    · simp only [hk, ite_true]
      rw [CRing.add_assoc, ← CRing.add_assoc v.a0, CRing.add_comm v.a0 (u.a k),
          CRing.add_assoc (u.a k), ← CRing.add_assoc]
    · simp only [hk, ite_false]
  map_mul := nrPhiC_mul hn

theorem nr_algebraic_iff_phi {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {n : Nat} (hn : 0 < n) (x : NeutrosophicRing F n hn) :
    IsAlgebraic (RingHom.comp (nrEmbed hn) ι) x ↔
    IsAlgebraic ι x.a0 ∧ IsAlgebraic (RingHom.comp (cyclicEmbed hn) ι) (nrPhiC hn x) := by
  have hcomp0 : RingHom.comp (nrPhi0Hom hn) (RingHom.comp (nrEmbed hn) ι) = ι := by
    cases ι; rfl
  have hcompC : RingHom.comp (nrPhiCHom hn) (RingHom.comp (nrEmbed hn) ι) =
                RingHom.comp (cyclicEmbed hn) ι := by
    cases ι; simp only [RingHom.comp, nrPhiCHom, nrEmbed, cyclicEmbed]
    congr; funext k; apply CyclicRing.ext; intro j
    dsimp only [nrPhiC]
    by_cases hj : j.val = 0 <;> simp [hj, CRing.add_zero]
  constructor
  · rintro ⟨p, hp, heval⟩
    constructor
    · refine ⟨p, hp, ?_⟩
      have h := congrArg (nrPhi0Hom hn).toFun heval
      rw [polyEval_comp, hcomp0, (nrPhi0Hom hn).map_zero] at h
      exact h
    · refine ⟨p, hp, ?_⟩
      have h := congrArg (nrPhiCHom hn).toFun heval
      rw [polyEval_comp, hcompC, (nrPhiCHom hn).map_zero] at h
      exact h
  · rintro ⟨⟨p0, hp0, he0⟩, ⟨pC, hpC, heC⟩⟩
    refine ⟨polyMul p0 pC, nonzeroPoly_polyMul hp0 hpC, ?_⟩
    apply nrPhi_injective hn
    · change (nrPhi0Hom hn).toFun (polyEval (RingHom.comp (nrEmbed hn) ι) (polyMul p0 pC) x) =
             (nrPhi0Hom hn).toFun CRing.zero
      rw [polyEval_comp, hcomp0, polyEval_polyMul]
      dsimp only [nrPhi0Hom, nrPhi0]
      rw [he0, CRing.zero_mul]; rfl
    · change (nrPhiCHom hn).toFun (polyEval (RingHom.comp (nrEmbed hn) ι) (polyMul p0 pC) x) =
             (nrPhiCHom hn).toFun CRing.zero
      rw [polyEval_comp, hcompC, polyEval_polyMul]
      have hCeq : (nrPhiCHom hn).toFun x = nrPhiC hn x := rfl
      rw [hCeq, heC, CRing.mul_zero, (nrPhiCHom hn).map_zero]

/-! ### MAIN THEOREMS: Complete Resolution of Open Problem 17 -/

/-- **Main Theorem 1 (Separable / Coprime Case, including all characteristic-0 fields $\mathbb{Q} \subseteq \mathbb{R}, \mathbb{C}$):**
    When $n \cdot 1_K \neq 0$ in $K$, an element $x = a_0 + \sum_{k=1}^n a_k I_k \in F_n(I)$ is
    algebraic over $K$ if and only if EVERY coefficient $a_0, a_1, \dots, a_n \in F$ is algebraic over $K$. -/
theorem open_problem_17_coprime {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {n : Nat} (hn : 0 < n)
    (hn_ne : (CRing.natCast n : K) ≠ CRing.zero) (x : NeutrosophicRing F n hn) :
    IsAlgebraic (RingHom.comp (nrEmbed hn) ι) x ↔
    IsAlgebraic ι x.a0 ∧ ∀ k : Fin n, IsAlgebraic ι (x.a k) := by
  rw [nr_algebraic_iff_phi ι hn x, cyclic_algebraic_iff_coeffs ι hn hn_ne (nrPhiC hn x)]
  constructor
  · rintro ⟨ha0, hC⟩
    refine ⟨ha0, fun k => ?_⟩
    have hk := hC k
    dsimp only [nrPhiC] at hk
    by_cases h0 : k.val = 0
    · simp only [h0, ite_true] at hk
      have hsub := isAlgebraic_sub ι hk ha0
      rw [CRing.add_comm, CRing.add_sub_cancel] at hsub
      exact hsub
    · simp only [h0, ite_false] at hk
      exact hk
  · rintro ⟨ha0, hall⟩
    refine ⟨ha0, fun k => ?_⟩
    dsimp only [nrPhiC]
    by_cases h0 : k.val = 0
    · simp only [h0, ite_true]
      exact isAlgebraic_add ι ha0 (hall k)
    · simp only [h0, ite_false]
      exact hall k

/-- **Corollary 1 (Transcendental Elements in the Coprime / Characteristic-0 Case):**
    When $n \cdot 1_K \neq 0$ in $K$, $x \in F_n(I)$ is transcendental over $K$ if and only if
    at least one coefficient $a_0$ or $a_k$ ($k \in \text{Fin } n$) is transcendental over $K$. -/
theorem open_problem_17_transcendental_coprime {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {n : Nat} (hn : 0 < n)
    (hn_ne : (CRing.natCast n : K) ≠ CRing.zero) (x : NeutrosophicRing F n hn) :
    IsTranscendental (RingHom.comp (nrEmbed hn) ι) x ↔
    IsTranscendental ι x.a0 ∨ ∃ k : Fin n, IsTranscendental ι (x.a k) := by
  unfold IsTranscendental
  rw [open_problem_17_coprime ι hn hn_ne x]
  constructor
  · intro hnot
    by_cases ha0 : IsAlgebraic ι x.a0
    · right
      apply Classical.byContradiction; intro hno
      apply hnot
      refine ⟨ha0, fun k => ?_⟩
      apply Classical.byContradiction; intro hnk
      exact hno ⟨k, hnk⟩
    · exact Or.inl ha0
  · rintro (hna0 | ⟨k, hnk⟩) ⟨ha0, hall⟩
    · exact hna0 ha0
    · exact hnk (hall k)

/-- The `p^e`-fold residue-class sum `S_r(x) = ∑_{j=0}^{p^e - 1} a_{r + j m}` in `F`. -/
def residueSum {F : Type u} [CRing F] {p e m : Nat}
    (hp : IsPrime p) (hm : 0 < m)
    (x : NeutrosophicRing F (p ^ e * m) (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm))
    (r : Fin m) : F :=
  CRing.finSum (fun j : Fin (p ^ e) => x.a (foldIdx r j))

/-- **Main Theorem 2 (General Modular / Positive Characteristic Case):**
    Let `char(K) = p` (prime, `p · 1_K = 0`), `n = p^e · m` with `m · 1_K ≠ 0`.
    Then `x = a_0 + ∑ a_k I_k ∈ F_n(I)` is algebraic over `K` if and only if
    `a_0` is algebraic over `K` AND every residue-class sum `S_r(x)` (`r ∈ Fin m`) is algebraic over `K`! -/
theorem open_problem_17_modular {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {p e m : Nat}
    (hp : IsPrime p) (hcharK : (CRing.natCast p : K) = CRing.zero)
    (hm : 0 < m) (hm_ne : (CRing.natCast m : K) ≠ CRing.zero)
    (x : NeutrosophicRing F (p ^ e * m) (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm)) :
    IsAlgebraic (RingHom.comp (nrEmbed (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm)) ι) x ↔
    IsAlgebraic ι x.a0 ∧ ∀ r : Fin m, IsAlgebraic ι (residueSum hp hm x r) := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  have hn_pos : 0 < p ^ e * m := Nat.mul_pos hpe_pos hm
  have hcharF : (CRing.natCast p : F) = CRing.zero := by
    rw [← ι.map_natCast p, hcharK, ι.map_zero]
  rw [nr_algebraic_iff_phi ι hn_pos x]
  -- Relate algebraicity of u = nrPhiC hn_pos x in F[C_{p^e m}] to foldHom u in F[C_m]
  have hfold_comp : RingHom.comp (foldHom hpe_pos hm) (RingHom.comp (cyclicEmbed hn_pos) ι) =
                    RingHom.comp (cyclicEmbed hm) ι := by
    cases ι with | mk f _ _ _ _ =>
    simp only [RingHom.comp, foldHom, cyclicEmbed]
    congr; funext k; apply CyclicRing.ext; intro r
    by_cases hr : r.val = 0
    · simp only [hr, ite_true]
      rw [CRing.finSum_single ⟨0, hpe_pos⟩]
      · simp [foldIdx, hr]
      · intro j hj
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hc => hj (Fin.ext hc))
        have hne : (foldIdx r j).val ≠ 0 := by
          dsimp only [foldIdx]
          have : 1 * m ≤ j.val * m := Nat.mul_le_mul_right m hjpos
          omega
        exact ite_eq_right (fun hc => absurd hc hne)
    · simp only [hr, ite_false]
      calc
        CRing.finSum (fun j : Fin (p ^ e) => if (foldIdx r j).val = 0 then f k else CRing.zero)
            = CRing.finSum (fun _ : Fin (p ^ e) => (CRing.zero : F)) := by
                apply CRing.finSum_congr; intro j
                have hne : (foldIdx r j).val ≠ 0 := by dsimp only [foldIdx]; omega
                exact ite_eq_right (fun hc => absurd hc hne)
        _ = CRing.zero := CRing.finSum_zero (p ^ e)
  have hfold_alg_iff :
      IsAlgebraic (RingHom.comp (cyclicEmbed hn_pos) ι) (nrPhiC hn_pos x) ↔
      IsAlgebraic (RingHom.comp (cyclicEmbed hm) ι) ((foldHom hpe_pos hm).toFun (nrPhiC hn_pos x)) := by
    constructor
    · rintro ⟨P, hP, hPeval⟩
      refine ⟨P, hP, ?_⟩
      have h := congrArg (foldHom hpe_pos hm).toFun hPeval
      rw [polyEval_comp, hfold_comp, (foldHom hpe_pos hm).map_zero] at h
      exact h
    · rintro ⟨Q, hQ, hQeval⟩
      -- Q(nrPhiC x) ∈ ker(foldHom), so Q(nrPhiC x)^(p^e) = 0!
      have hker : (foldHom hpe_pos hm).toFun
          (polyEval (RingHom.comp (cyclicEmbed hn_pos) ι) Q (nrPhiC hn_pos x)) = CRing.zero := by
        rw [polyEval_comp, hfold_comp]
        exact hQeval
      have hnil := ker_foldHom_nilpotent hp hcharF hm hker
      -- Build Q^(p^e) as a nonzero polynomial in K[T]
      let polyPow : List K → Nat → List K := fun q k =>
        Nat.rec [CRing.one] (fun _ acc => polyMul acc q) k
      have hpolyPow_nz : ∀ k : Nat, NonzeroPoly (polyPow Q k) := by
        intro k; induction k with
        | zero => exact ⟨CRing.one, List.Mem.head _, Field.one_ne_zero⟩
        | succ k ihk => exact nonzeroPoly_polyMul ihk hQ
      have hpolyPow_eval : ∀ (k : Nat) (y : CyclicRing F (p ^ e * m) hn_pos),
          polyEval (RingHom.comp (cyclicEmbed hn_pos) ι) (polyPow Q k) y =
          CRing.npow (polyEval (RingHom.comp (cyclicEmbed hn_pos) ι) Q y) k := by
        intro k y; induction k with
        | zero =>
          simp [polyPow, polyEval, CRing.mul_zero, CRing.add_zero,
                (RingHom.comp (cyclicEmbed hn_pos) ι).map_one, CRing.npow_zero]
        | succ k ihk =>
          change polyEval _ (polyMul (polyPow Q k) Q) y = _
          rw [polyEval_polyMul, ihk, CRing.npow_succ]
      refine ⟨polyPow Q (p ^ e), hpolyPow_nz (p ^ e), ?_⟩
      rw [hpolyPow_eval, hnil]
  rw [hfold_alg_iff, cyclic_algebraic_iff_coeffs ι hm hm_ne]
  -- Compute ((foldHom (nrPhiC x)).val r) = if r = 0 then x.a0 + residueSum x r else residueSum x r
  have hfold_val : ∀ r : Fin m,
      ((foldHom hpe_pos hm).toFun (nrPhiC hn_pos x)).val r =
      if r.val = 0 then CRing.add x.a0 (residueSum hp hm x r) else residueSum hp hm x r := by
    intro r
    dsimp only [foldHom, nrPhiC, residueSum]
    by_cases hr : r.val = 0
    · simp only [hr, ite_true]
      -- Split j = 0 from j > 0
      have hterm : ∀ j : Fin (p ^ e),
          (if (foldIdx r j).val = 0 then CRing.add x.a0 (x.a (foldIdx r j)) else x.a (foldIdx r j)) =
          CRing.add (if j.val = 0 then x.a0 else CRing.zero) (x.a (foldIdx r j)) := by
        intro j
        by_cases hj : j.val = 0
        · simp [foldIdx, hr, hj]
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
          have hne : (foldIdx r j).val ≠ 0 := by
            dsimp only [foldIdx]
            have : 1 * m ≤ j.val * m := Nat.mul_le_mul_right m hjpos
            omega
          rw [ite_eq_right (fun hc => absurd hc hne), ite_eq_right (fun hc => absurd hc hj), CRing.zero_add]
      rw [CRing.finSum_congr hterm, CRing.finSum_add]
      apply congrArg (fun t => CRing.add t _)
      rw [CRing.finSum_single ⟨0, hpe_pos⟩]
      · simp
      · intro j hj
        have hne : j.val ≠ 0 := fun hc => hj (Fin.ext hc)
        simp [hne]
    · simp only [hr, ite_false]
      apply CRing.finSum_congr; intro j
      have hne : (foldIdx r j).val ≠ 0 := by dsimp only [foldIdx]; omega
      exact ite_eq_right (fun hc => absurd hc hne)
  constructor
  · rintro ⟨ha0, hfold⟩
    refine ⟨ha0, fun r => ?_⟩
    have hr := hfold r
    rw [hfold_val r] at hr
    by_cases h0 : r.val = 0
    · simp only [h0, ite_true] at hr
      have hsub := isAlgebraic_sub ι hr ha0
      rw [CRing.add_comm, CRing.add_sub_cancel] at hsub
      exact hsub
    · simp only [h0, ite_false] at hr
      exact hr
  · rintro ⟨ha0, hres⟩
    refine ⟨ha0, fun r => ?_⟩
    rw [hfold_val r]
    by_cases h0 : r.val = 0
    · simp only [h0, ite_true]
      exact isAlgebraic_add ι ha0 (hres r)
    · simp only [h0, ite_false]
      exact hres r

/-- **Corollary 2 (Transcendental Elements in the Modular / Positive Characteristic Case):** -/
theorem open_problem_17_transcendental_modular {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {p e m : Nat}
    (hp : IsPrime p) (hcharK : (CRing.natCast p : K) = CRing.zero)
    (hm : 0 < m) (hm_ne : (CRing.natCast m : K) ≠ CRing.zero)
    (x : NeutrosophicRing F (p ^ e * m) (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm)) :
    IsTranscendental (RingHom.comp (nrEmbed (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm)) ι) x ↔
    IsTranscendental ι x.a0 ∨ ∃ r : Fin m, IsTranscendental ι (residueSum hp hm x r) := by
  unfold IsTranscendental
  rw [open_problem_17_modular ι hp hcharK hm hm_ne x]
  constructor
  · intro hnot
    by_cases ha0 : IsAlgebraic ι x.a0
    · right
      apply Classical.byContradiction; intro hno
      apply hnot
      refine ⟨ha0, fun r => ?_⟩
      apply Classical.byContradiction; intro hnr
      exact hno ⟨r, hnr⟩
    · exact Or.inl ha0
  · rintro (hna0 | ⟨r, hnr⟩) ⟨ha0, hres⟩
    · exact hna0 ha0
    · exact hnr (hres r)

/-- **Main Theorem 3 (Explicit Modular Counterexample to the Naive Coordinatewise Criterion):**
    When `char(K) = p` (prime) divides `n = p^e · m` (`e ≥ 1`), for ANY transcendental element `t ∈ F`,
    the element `x = t I_m - t I_n ∈ F_n(I)` satisfies `x^(p^e) = 0` (hence is **algebraic** over `K`),
    even though BOTH of its nonzero coefficients `a_m = t` and `a_n = -t` are **transcendental** over `K`! -/
theorem open_problem_17_modular_counterexample {K : Type u} {F : Type v} [Field K] [Field F]
    (ι : RingHom K F) {p e m : Nat}
    (hp : IsPrime p) (hcharK : (CRing.natCast p : K) = CRing.zero)
    (he : 1 ≤ e) (hm : 0 < m) {t : F} (ht : IsTranscendental ι t) :
    let hn : 0 < p ^ e * m := Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hm
    ∃ x : NeutrosophicRing F (p ^ e * m) hn,
      CRing.npow x (p ^ e) = CRing.zero ∧
      IsAlgebraic (RingHom.comp (nrEmbed hn) ι) x ∧
      IsTranscendental ι (x.a ⟨0, hn⟩) ∧
      ∃ k : Fin (p ^ e * m), k.val = m ∧ IsTranscendental ι (x.a k) := by
  have hpe_ge2 : 2 ≤ p ^ e := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
    have hp1 : p ^ 1 = p := Nat.pow_one p
    have := hp.1; omega
  have hpe_pos : 0 < p ^ e := by omega
  have hn : 0 < p ^ e * m := Nat.mul_pos hpe_pos hm
  have hm_lt : m < p ^ e * m := by
    have : 2 * m ≤ p ^ e * m := Nat.mul_le_mul_right m hpe_ge2
    omega
  let x : NeutrosophicRing F (p ^ e * m) hn :=
    ⟨CRing.zero, fun k =>
      if k.val = 0 then CRing.neg t
      else if k.val = m then t
      else CRing.zero⟩
  have hcharF : (CRing.natCast p : F) = CRing.zero := by
    rw [← ι.map_natCast p, hcharK, ι.map_zero]
  have hnil : CRing.npow x (p ^ e) = CRing.zero := by
    apply nrPhi_injective hn
    · change (nrPhi0Hom hn).toFun (CRing.npow x (p ^ e)) = (nrPhi0Hom hn).toFun CRing.zero
      rw [(nrPhi0Hom hn).map_npow, (nrPhi0Hom hn).map_zero]
      exact CRing.zero_npow hpe_pos
    · change (nrPhiCHom hn).toFun (CRing.npow x (p ^ e)) = (nrPhiCHom hn).toFun CRing.zero
      rw [(nrPhiCHom hn).map_npow, (nrPhiCHom hn).map_zero]
      apply ker_foldHom_nilpotent hp hcharF hm
      apply CyclicRing.ext; intro r
      dsimp only [foldHom, nrPhiCHom, nrPhiC, x]
      by_cases hr : r.val = 0
      · -- j = 0 gives -t, j = 1 gives t, all j ≥ 2 give 0
        let fterm : Fin (p ^ e) → F := fun j =>
          if (foldIdx r j).val = 0 then
            CRing.add CRing.zero (if (foldIdx r j).val = 0 then CRing.neg t else if (foldIdx r j).val = m then t else CRing.zero)
          else if (foldIdx r j).val = 0 then CRing.neg t
          else if (foldIdx r j).val = m then t
          else CRing.zero
        change CRing.finSum fterm = CRing.zero
        have hpe_eq : p ^ e = (p ^ e - 2) + 2 := by omega
        rw [CRing.finSum_cast hpe_eq, CRing.finSum_succ_first, CRing.finSum_succ_first]
        have h0 : fterm ⟨0, hpe_pos⟩ = CRing.neg t := by
          dsimp only [fterm, foldIdx]; simp [hr, CRing.zero_add]
        have h1 : fterm ⟨1, by omega⟩ = t := by
          have hmne : m ≠ 0 := Nat.ne_of_gt hm
          dsimp only [fterm, foldIdx]; simp [hr, hmne]
        have hrest : CRing.finSum (fun j : Fin (p ^ e - 2) => fterm ⟨j.val + 1 + 1, by omega⟩) = CRing.zero := by
          calc
            CRing.finSum (fun j : Fin (p ^ e - 2) => fterm ⟨j.val + 1 + 1, by omega⟩)
                = CRing.finSum (fun _ : Fin (p ^ e - 2) => (CRing.zero : F)) := by
                    apply CRing.finSum_congr; intro j
                    let jj : Fin (p ^ e) := ⟨j.val + 1 + 1, by omega⟩
                    have hge2 : 2 * m ≤ jj.val * m := Nat.mul_le_mul_right m (by dsimp only [jj]; omega)
                    have hne0 : (foldIdx r jj).val ≠ 0 := by dsimp only [foldIdx]; omega
                    have hnem : (foldIdx r jj).val ≠ m := by dsimp only [foldIdx]; omega
                    change (if (foldIdx r jj).val = 0 then
                              CRing.add CRing.zero (if (foldIdx r jj).val = 0 then CRing.neg t else if (foldIdx r jj).val = m then t else CRing.zero)
                            else if (foldIdx r jj).val = 0 then CRing.neg t
                            else if (foldIdx r jj).val = m then t
                            else CRing.zero) = CRing.zero
                    rw [ite_eq_right (fun hc => absurd hc hne0),
                        ite_eq_right (fun hc => absurd hc hne0),
                        ite_eq_right (fun hc => absurd hc hnem)]
            _ = CRing.zero := CRing.finSum_zero (p ^ e - 2)
        have h0' : fterm ⟨0, hpe_eq ▸ Nat.zero_lt_succ _⟩ = CRing.neg t := h0
        have h1' : fterm ⟨1, hpe_eq ▸ Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ = t := h1
        rw [h0', h1', hrest, CRing.add_zero, CRing.neg_add_cancel]
      · -- r ≠ 0 ⇒ r + j*m is neither 0 nor m for all j!
        change CRing.finSum (fun j : Fin (p ^ e) =>
          if (foldIdx r j).val = 0 then
            CRing.add CRing.zero (if (foldIdx r j).val = 0 then CRing.neg t else if (foldIdx r j).val = m then t else CRing.zero)
          else if (foldIdx r j).val = 0 then CRing.neg t
          else if (foldIdx r j).val = m then t
          else CRing.zero) = CRing.zero
        calc
          CRing.finSum (fun j : Fin (p ^ e) =>
            if (foldIdx r j).val = 0 then
              CRing.add CRing.zero (if (foldIdx r j).val = 0 then CRing.neg t else if (foldIdx r j).val = m then t else CRing.zero)
            else if (foldIdx r j).val = 0 then CRing.neg t
            else if (foldIdx r j).val = m then t
            else CRing.zero)
              = CRing.finSum (fun _ : Fin (p ^ e) => (CRing.zero : F)) := by
                  apply CRing.finSum_congr; intro j
                  have hne0 : (foldIdx r j).val ≠ 0 := by dsimp only [foldIdx]; omega
                  have hnem : (foldIdx r j).val ≠ m := by
                    dsimp only [foldIdx]
                    by_cases hj : j.val = 0
                    · rw [hj, Nat.zero_mul, Nat.add_zero]; exact Nat.ne_of_lt r.isLt
                    · have : 1 * m ≤ j.val * m := Nat.mul_le_mul_right m (Nat.pos_of_ne_zero hj)
                      omega
                  rw [ite_eq_right (fun hc => absurd hc hne0),
                      ite_eq_right (fun hc => absurd hc hne0),
                      ite_eq_right (fun hc => absurd hc hnem)]
          _ = CRing.zero := CRing.finSum_zero (p ^ e)
  have halg : IsAlgebraic (RingHom.comp (nrEmbed hn) ι) x := by
    -- Annihilated by T^(p^e)
    let pCoeffs : Fin (p ^ e + 1) → K := fun j => if j.val = p ^ e then CRing.one else CRing.zero
    refine ⟨listOfFin pCoeffs, ⟨CRing.one, ?_, Field.one_ne_zero⟩, ?_⟩
    · have hmem := mem_listOfFin pCoeffs ⟨p ^ e, Nat.lt_succ_self _⟩
      simp only [pCoeffs, ite_true] at hmem
      exact hmem
    · rw [polyEval_listOfFin]
      rw [CRing.finSum_single ⟨p ^ e, Nat.lt_succ_self _⟩]
      · simp only [pCoeffs, ite_true, (RingHom.comp (nrEmbed hn) ι).map_one, CRing.one_mul]
        exact hnil
      · intro j hj
        have hne : j.val ≠ p ^ e := fun hc => hj (Fin.ext hc)
        simp [pCoeffs, hne, (RingHom.comp (nrEmbed hn) ι).map_zero, CRing.zero_mul]
  refine ⟨x, hnil, halg, ?_, ⟨⟨m, hm_lt⟩, rfl, ?_⟩⟩
  · -- x.a 0 = -t is transcendental
    intro hneg
    apply ht
    have h := isAlgebraic_neg ι hneg
    dsimp only [x] at h
    simp only [ite_true, CRing.neg_neg] at h
    exact h
  · -- x.a m = t is transcendental
    dsimp only [x]
    have hmne : m ≠ 0 := Nat.ne_of_gt hm
    simp only [hmne, ite_false, ite_true]
    exact ht

/-- **Main Theorem 4 (Over the Base Field $F$ Itself):**
    Every element `x ∈ F_n(I)` is algebraic over `F` itself (since `F_n(I)` is an `(n + 1)`-dimensional
    `F`-algebra); in particular, `F_n(I)` has NO transcendental elements over `F`. -/
theorem open_problem_17_over_base_field {F : Type u} [Field F] {n : Nat} (hn : 0 < n)
    (x : NeutrosophicRing F n hn) :
    IsAlgebraic (nrEmbed hn) x := by
  have h1 : IsAlgebraic (RingHom.id F) x.a0 := isAlgebraic_map (RingHom.id F) x.a0
  have h2 : ∀ k : Fin n, IsAlgebraic (RingHom.id F) (x.a k) :=
    fun k => isAlgebraic_map (RingHom.id F) (x.a k)
  have hC : IsAlgebraic (RingHom.comp (cyclicEmbed hn) (RingHom.id F)) (nrPhiC hn x) := by
    rw [cyclic_eq_finSum_basis hn (nrPhiC hn x)]
    apply isAlgebraic_finSum (RingHom.comp (cyclicEmbed hn) (RingHom.id F))
    intro r
    apply isAlgebraic_mul _ _ (cyclicBasis_isAlgebraic (RingHom.id F) hn r)
    exact isAlgebraic_map (RingHom.comp (cyclicEmbed hn) (RingHom.id F)) ((nrPhiC hn x).val r)
  have hiff := (nr_algebraic_iff_phi (RingHom.id F) hn x).mpr ⟨h1, hC⟩
  exact hiff

end CyclicAndNeutrosophic

end NeutrosophicAlgebraic

/-! ## Axiom Audit -/
#print axioms NeutrosophicAlgebraic.open_problem_17_coprime
#print axioms NeutrosophicAlgebraic.open_problem_17_transcendental_coprime
#print axioms NeutrosophicAlgebraic.open_problem_17_modular
#print axioms NeutrosophicAlgebraic.open_problem_17_transcendental_modular
#print axioms NeutrosophicAlgebraic.open_problem_17_modular_counterexample
#print axioms NeutrosophicAlgebraic.open_problem_17_over_base_field



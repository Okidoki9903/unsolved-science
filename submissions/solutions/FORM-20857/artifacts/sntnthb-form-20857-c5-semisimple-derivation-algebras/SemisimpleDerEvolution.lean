/-
  SemisimpleDerEvolution.lean
  Formalization of Conjecture 5 (Semisimple derivation algebras of evolution algebras)
  from arXiv:2610.22248 (Section 2.3, \label{c:so}).

  Zero external imports; pure Lean 4 core only.
-/

set_option autoImplicit false

section FieldTheory

class Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero

instance {K : Type} [Field K] : Zero K := ⟨Field.zero⟩
instance {K : Type} [Field K] : One K := ⟨Field.one⟩
instance {K : Type} [Field K] : OfNat K 0 := ⟨Field.zero⟩
instance {K : Type} [Field K] : OfNat K 1 := ⟨Field.one⟩
instance {K : Type} [Field K] : Add K := ⟨Field.add⟩
instance {K : Type} [Field K] : Neg K := ⟨Field.neg⟩
instance {K : Type} [Field K] : Sub K := ⟨fun a b => Field.add a (Field.neg b)⟩
instance {K : Type} [Field K] : Mul K := ⟨Field.mul⟩
instance {K : Type} [Field K] : Div K := ⟨fun a b => Field.mul a (Field.inv b)⟩

namespace Field

variable {K : Type} [Field K]

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := Field.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := Field.add_comm a b
theorem zero_add' (a : K) : (0 : K) + a = a := Field.zero_add a
theorem neg_add_cancel (a : K) : -a + a = (0 : K) := Field.add_left_neg a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := Field.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := Field.mul_comm a b
theorem one_mul' (a : K) : (1 : K) * a = a := Field.one_mul a
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := Field.left_distrib a b c
theorem mul_inv_cancel' {a : K} (ha : a ≠ (0 : K)) : a * Field.inv a = (1 : K) := Field.mul_inv_cancel a ha
theorem one_ne_zero' : (1 : K) ≠ (0 : K) := Field.one_ne_zero

theorem add_zero (a : K) : a + (0 : K) = a := by rw [add_comm', zero_add']
theorem add_neg_cancel (a : K) : a + -a = (0 : K) := by rw [add_comm', neg_add_cancel]
theorem sub_self (a : K) : a - a = (0 : K) := add_neg_cancel a
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem mul_one (a : K) : a * (1 : K) = a := by rw [mul_comm', one_mul']

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem zero_mul (a : K) : (0 : K) * a = (0 : K) := by
  have h : (0 : K) * a + (0 : K) * a = (0 : K) * a := by rw [← right_distrib, zero_add']
  have h2 := congrArg (fun x => x + -((0 : K) * a)) h
  rw [add_assoc', add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_zero (a : K) : a * (0 : K) = (0 : K) := by rw [mul_comm', zero_mul]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = (0 : K) := by rw [← right_distrib, neg_add_cancel, zero_mul]
  have h2 := congrArg (fun x => x + -(a * b)) h
  rw [add_assoc', add_neg_cancel, add_zero, zero_add'] at h2
  exact h2

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm', neg_mul, mul_comm']

theorem neg_neg (a : K) : -(-a) = a := by
  have h : -(-a) + (-a) = (0 : K) := neg_add_cancel (-a)
  have h2 := congrArg (fun x => x + a) h
  rw [add_assoc', neg_add_cancel, add_zero, zero_add'] at h2
  exact h2

theorem neg_zero : -(0 : K) = (0 : K) := by
  have h := neg_add_cancel (0 : K)
  rw [add_zero] at h
  exact h

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = (0 : K) := by
    calc (a + b) + (-a + -b)
      _ = ((a + b) + -a) + -b := by rw [← add_assoc']
      _ = ((b + a) + -a) + -b := by rw [add_comm' a b]
      _ = (b + (a + -a)) + -b := by rw [add_assoc' b a (-a)]
      _ = b + -b := by rw [add_neg_cancel, add_zero]
      _ = 0 := add_neg_cancel b
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← add_assoc', neg_add_cancel, zero_add', add_zero] at h2
  exact h2.symm

theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm', ← sub_eq_add_neg]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib', mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h2 := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel, zero_add', zero_add'] at h2
  exact h2

theorem sub_eq_zero {a b : K} (h : a - b = (0 : K)) : a = b := by
  have h2 := congrArg (fun x => x + b) h
  rw [sub_eq_add_neg, add_assoc', neg_add_cancel, add_zero, zero_add'] at h2
  exact h2

theorem eq_sub_zero {a b : K} (h : a = b) : a - b = (0 : K) := by rw [h, sub_self]

theorem inv_mul_cancel {a : K} (ha : a ≠ (0 : K)) : Field.inv a * a = (1 : K) := by
  rw [mul_comm', mul_inv_cancel' ha]

theorem div_mul_cancel {a b : K} (hb : b ≠ (0 : K)) : (a / b) * b = a := by
  change (a * Field.inv b) * b = a
  rw [mul_assoc', inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ (0 : K)) : b * (a / b) = a := by
  rw [mul_comm', div_mul_cancel hb]

theorem mul_eq_zero {a b : K} (h : a * b = (0 : K)) : a = (0 : K) ∨ b = (0 : K) := by
  by_cases ha : a = (0 : K)
  · exact Or.inl ha
  · right
    have h2 := congrArg (fun x => Field.inv a * x) h
    rw [← mul_assoc', inv_mul_cancel ha, one_mul', mul_zero] at h2
    exact h2

theorem mul_ne_zero {a b : K} (ha : a ≠ (0 : K)) (hb : b ≠ (0 : K)) : a * b ≠ (0 : K) := by
  intro h
  rcases mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : K} (ha : a ≠ (0 : K)) : Field.inv a ≠ (0 : K) := by
  intro h
  have h2 := mul_inv_cancel' ha
  rw [h, mul_zero] at h2
  exact one_ne_zero' h2.symm

def natCast (K : Type) [Field K] : Nat → K
  | 0 => 0
  | n + 1 => natCast K n + 1

class CharZero (K : Type) [Field K] : Prop where
  natCast_ne_zero : ∀ n : Nat, n ≠ 0 → natCast K n ≠ (0 : K)

theorem two_ne_zero_of_charZero (K : Type) [Field K] [CharZero K] : (1 + 1 : K) ≠ 0 := by
  have h : natCast K 2 ≠ 0 := CharZero.natCast_ne_zero 2 (by decide)
  change ((0 + 1) + 1 : K) ≠ 0 at h
  rw [zero_add'] at h
  exact h

def evalPoly {K : Type} [Field K] (p : List K) (x : K) : K :=
  match p with
  | [] => 0
  | a :: rest => a + x * evalPoly rest x

class IsAlgClosed (K : Type) [Field K] : Prop where
  exists_root : ∀ (p : List K), p.length ≥ 2 → p.getLast? ≠ some (0 : K) →
    ∃ x : K, evalPoly p x = 0

theorem hasSqrt_of_isAlgClosed (K : Type) [Field K] [IsAlgClosed K] :
    ∀ a : K, ∃ s : K, s * s = a := by
  intro a
  let p : List K := [-a, 0, 1]
  have hlen : p.length ≥ 2 := Nat.le_add_left 2 1
  have hlast : p.getLast? ≠ some (0 : K) := by
    change some (1 : K) ≠ some (0 : K)
    intro h
    exact one_ne_zero' (Option.some.inj h)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hlen hlast
  refine ⟨s, ?_⟩
  have hs' : -a + s * (0 + s * (1 + s * 0)) = 0 := hs
  rw [mul_zero, add_zero, mul_one, zero_add'] at hs'
  have h2 := congrArg (fun x => a + x) hs'
  rw [← add_assoc', add_neg_cancel, zero_add', add_zero] at h2
  exact h2

end Field

end FieldTheory

section LinearAlgebra

theorem fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg Fin.val h))

theorem fin_succ_ne_zero {n : Nat} (i : Fin n) : i.succ ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  exact Nat.succ_ne_zero i.val this

def finSuccAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
  else i.succ

theorem finSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : finSuccAbove p i ≠ p := by
  unfold finSuccAbove
  split
  · rename_i hlt
    intro h
    have := congrArg Fin.val h
    exact Nat.ne_of_lt hlt this
  · rename_i hge
    intro h
    have hv : i.val + 1 = p.val := congrArg Fin.val h
    have : p.val ≤ i.val := Nat.not_lt.mp hge
    omega

theorem fin_eq_or_exists_succAbove {n : Nat} (p k : Fin (n + 1)) :
    k = p ∨ ∃ i : Fin n, finSuccAbove p i = k := by
  by_cases hlt : k.val < p.val
  · right
    refine ⟨⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.isLt)⟩, ?_⟩
    unfold finSuccAbove
    have hlt' : k.val < p.val := hlt
    simp [hlt']
  · by_cases heq : k.val = p.val
    · left
      exact Fin.ext heq
    · right
      have hgt : p.val < k.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm heq)
      have hkpos : 0 < k.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      let i : Fin n := ⟨k.val - 1, by omega⟩
      refine ⟨i, ?_⟩
      unfold finSuccAbove
      have hnot : ¬ (i.val < p.val) := by
        change ¬ (k.val - 1 < p.val)
        omega
      simp only [hnot, ↓reduceIte]
      apply Fin.ext
      change (k.val - 1) + 1 = k.val
      omega

variable {K : Type} [Field K]

def sumFin : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

theorem sumFin_zero (n : Nat) : sumFin (fun (_ : Fin n) => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (0 : K) + sumFin (fun _ => (0 : K)) = 0
    rw [ih, Field.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero =>
    change (0 : K) = (0 : K) + (0 : K)
    rw [Field.add_zero]
  | succ n ih =>
    change (f 0 + g 0) + sumFin (fun i => f i.succ + g i.succ) =
      (f 0 + sumFin (fun i => f i.succ)) + (g 0 + sumFin (fun i => g i.succ))
    rw [ih]
    calc (f 0 + g 0) + (sumFin (fun i => f i.succ) + sumFin (fun i => g i.succ))
      _ = f 0 + (g 0 + (sumFin (fun i => f i.succ) + sumFin (fun i => g i.succ))) := by rw [Field.add_assoc']
      _ = f 0 + ((g 0 + sumFin (fun i => f i.succ)) + sumFin (fun i => g i.succ)) := by rw [Field.add_assoc']
      _ = f 0 + ((sumFin (fun i => f i.succ) + g 0) + sumFin (fun i => g i.succ)) := by rw [Field.add_comm' (g 0)]
      _ = f 0 + (sumFin (fun i => f i.succ) + (g 0 + sumFin (fun i => g i.succ))) := by rw [Field.add_assoc']
      _ = (f 0 + sumFin (fun i => f i.succ)) + (g 0 + sumFin (fun i => g i.succ)) := by rw [← Field.add_assoc']

theorem sumFin_neg {n : Nat} (f : Fin n → K) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero =>
    change (0 : K) = -(0 : K)
    exact Field.neg_zero.symm
  | succ n ih =>
    change -f 0 + sumFin (fun i => -f i.succ) = -(f 0 + sumFin (fun i => f i.succ))
    rw [ih, Field.neg_add]

theorem sumFin_sub {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  simp only [Field.sub_eq_add_neg]
  rw [sumFin_add, sumFin_neg]

theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero =>
    change (0 : K) = c * (0 : K)
    exact (Field.mul_zero c).symm
  | succ n ih =>
    change c * f 0 + sumFin (fun i => c * f i.succ) = c * (f 0 + sumFin (fun i => f i.succ))
    rw [ih, Field.left_distrib']

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero =>
    change (0 : K) = (0 : K) * c
    exact (Field.zero_mul c).symm
  | succ n ih =>
    change f 0 * c + sumFin (fun i => f i.succ * c) = (f 0 + sumFin (fun i => f i.succ)) * c
    rw [ih, Field.right_distrib]

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → K) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero =>
    change (0 : K) = sumFin (fun _ => (0 : K))
    rw [sumFin_zero]
  | succ n ih =>
    change sumFin (fun j => f 0 j) + sumFin (fun i => sumFin (fun j => f i.succ j)) =
      sumFin (fun j => f 0 j + sumFin (fun i => f i.succ j))
    rw [ih, sumFin_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]

theorem sumFin_single {n : Nat} (k : Fin n) (f : Fin n → K)
    (h : ∀ i, i ≠ k → f i = 0) : sumFin f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      have hrest : (fun i : Fin n => f i.succ) = fun _ => 0 := by
        funext i
        exact h i.succ (fin_succ_ne_zero i)
      change f 0 + sumFin (fun i => f i.succ) = f 0
      rw [hrest, sumFin_zero, Field.add_zero]
    | succ k' =>
      have h0 : f 0 = 0 := h 0 (fin_succ_ne_zero k').symm
      change f 0 + sumFin (fun i => f i.succ) = f k'.succ
      rw [h0, Field.zero_add']
      exact ih k' (fun i => f i.succ) (fun i hi => h i.succ (fun hEq => hi (fin_succ_inj hEq)))

abbrev Vec (K : Type) (n : Nat) := Fin n → K
abbrev Mat (K : Type) (n : Nat) := Fin n → Fin n → K

def vzero (K : Type) [Field K] (n : Nat) : Vec K n := fun _ => 0
def vadd {n : Nat} (x y : Vec K n) : Vec K n := fun i => x i + y i
def vneg {n : Nat} (x : Vec K n) : Vec K n := fun i => -x i
def vsub {n : Nat} (x y : Vec K n) : Vec K n := fun i => x i - y i
def smul {n : Nat} (c : K) (x : Vec K n) : Vec K n := fun i => c * x i

def basisVec {n : Nat} (k : Fin n) : Vec K n :=
  fun i => if i = k then 1 else 0

def dot {n : Nat} (x y : Vec K n) : K := sumFin (fun i => x i * y i)

def mulVec {n : Nat} (A : Mat K n) (x : Vec K n) : Vec K n :=
  fun i => sumFin (fun j => A i j * x j)

def matMul {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => sumFin (fun k => A i k * B k j)

def matId (K : Type) [Field K] (n : Nat) : Mat K n :=
  fun i j => if i = j then 1 else 0

@[simp] theorem vzero_apply {n : Nat} (i : Fin n) : vzero K n i = 0 := rfl
@[simp] theorem vadd_apply {n : Nat} (x y : Vec K n) (i : Fin n) : vadd x y i = x i + y i := rfl
@[simp] theorem vneg_apply {n : Nat} (x : Vec K n) (i : Fin n) : vneg x i = -x i := rfl
@[simp] theorem vsub_apply {n : Nat} (x y : Vec K n) (i : Fin n) : vsub x y i = x i - y i := rfl
@[simp] theorem smul_apply {n : Nat} (c : K) (x : Vec K n) (i : Fin n) : smul c x i = c * x i := rfl
@[simp] theorem basisVec_apply {n : Nat} (k i : Fin n) :
    (basisVec (K := K) k) i = if i = k then 1 else 0 := rfl
@[simp] theorem matId_apply {n : Nat} (i j : Fin n) :
    matId K n i j = if i = j then 1 else 0 := rfl

def matAdd {n : Nat} (A B : Mat K n) : Mat K n := fun i j => A i j + B i j
def matNeg {n : Nat} (A : Mat K n) : Mat K n := fun i j => -A i j
def matSub {n : Nat} (A B : Mat K n) : Mat K n := fun i j => A i j - B i j
def matSmul {n : Nat} (c : K) (A : Mat K n) : Mat K n := fun i j => c * A i j
def matBracket {n : Nat} (A B : Mat K n) : Mat K n := matSub (matMul A B) (matMul B A)
def matTrace {n : Nat} (A : Mat K n) : K := sumFin (fun i => A i i)

theorem dot_comm {n : Nat} (x y : Vec K n) : dot x y = dot y x :=
  sumFin_congr (fun i => Field.mul_comm' (x i) (y i))

theorem dot_vadd_left {n : Nat} (x y z : Vec K n) : dot (vadd x y) z = dot x z + dot y z := by
  unfold dot vadd
  rw [← sumFin_add]
  exact sumFin_congr (fun i => Field.right_distrib (x i) (y i) (z i))

theorem dot_vadd_right {n : Nat} (x y z : Vec K n) : dot x (vadd y z) = dot x y + dot x z := by
  rw [dot_comm, dot_vadd_left, dot_comm y x, dot_comm z x]

theorem dot_smul_left {n : Nat} (c : K) (x y : Vec K n) : dot (smul c x) y = c * dot x y := by
  unfold dot smul
  rw [← sumFin_mul_left]
  exact sumFin_congr (fun i => Field.mul_assoc' c (x i) (y i))

theorem dot_smul_right {n : Nat} (c : K) (x y : Vec K n) : dot x (smul c y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_zero_left {n : Nat} (y : Vec K n) : dot (vzero K n) y = 0 := by
  unfold dot vzero
  have : (fun i : Fin n => (0 : K) * y i) = fun _ => 0 := funext (fun i => Field.zero_mul (y i))
  rw [this, sumFin_zero]

theorem dot_basisVec_left {n : Nat} (k : Fin n) (y : Vec K n) :
    dot (basisVec k) y = y k := by
  unfold dot basisVec
  rw [sumFin_single k (fun i => (if i = k then (1 : K) else 0) * y i)]
  · simp [Field.one_mul']
  · intro i hi
    simp [hi, Field.zero_mul]

theorem dot_basisVec_right {n : Nat} (x : Vec K n) (k : Fin n) :
    dot x (basisVec k) = x k := by
  rw [dot_comm, dot_basisVec_left]

theorem mulVec_vadd {n : Nat} (A : Mat K n) (x y : Vec K n) :
    mulVec A (vadd x y) = vadd (mulVec A x) (mulVec A y) := by
  funext i
  exact dot_vadd_right (A i) x y

theorem mulVec_smul {n : Nat} (A : Mat K n) (c : K) (x : Vec K n) :
    mulVec A (smul c x) = smul c (mulVec A x) := by
  funext i
  exact dot_smul_right c (A i) x

theorem mulVec_vzero {n : Nat} (A : Mat K n) : mulVec A (vzero K n) = vzero K n := by
  funext i
  rw [vzero_apply]
  change dot (A i) (vzero K n) = 0
  rw [dot_comm, dot_zero_left]

theorem mulVec_basisVec {n : Nat} (A : Mat K n) (k : Fin n) :
    mulVec A (basisVec k) = fun i => A i k := by
  funext i
  exact dot_basisVec_right (A i) k

theorem mulVec_matMul {n : Nat} (A B : Mat K n) (x : Vec K n) :
    mulVec (matMul A B) x = mulVec A (mulVec B x) := by
  funext i
  unfold mulVec matMul
  have h1 : sumFin (fun j => sumFin (fun k => A i k * B k j) * x j) =
      sumFin (fun j => sumFin (fun k => A i k * (B k j * x j))) := by
    apply sumFin_congr; intro j
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro k
    exact Field.mul_assoc' (A i k) (B k j) (x j)
  rw [h1, sumFin_comm]
  apply sumFin_congr; intro k
  exact sumFin_mul_left (A i k) (fun j => B k j * x j)

theorem matMul_assoc {n : Nat} (A B C : Mat K n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : sumFin (fun k => sumFin (fun l => A i l * B l k) * C k j) =
      sumFin (fun k => sumFin (fun l => A i l * (B l k * C k j))) := by
    apply sumFin_congr; intro k
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro l
    exact Field.mul_assoc' (A i l) (B l k) (C k j)
  rw [h1, sumFin_comm]
  apply sumFin_congr; intro l
  exact sumFin_mul_left (A i l) (fun k => B l k * C k j)

theorem matMul_one_left {n : Nat} (A : Mat K n) :
    matMul (matId K n) A = A := by
  funext i j
  unfold matMul matId
  rw [sumFin_single i (fun k => (if i = k then (1 : K) else 0) * A k j)]
  · simp [Field.one_mul']
  · intro k hk
    simp [Ne.symm hk, Field.zero_mul]

theorem matMul_one_right {n : Nat} (A : Mat K n) :
    matMul A (matId K n) = A := by
  funext i j
  unfold matMul matId
  rw [sumFin_single j (fun k => A i k * (if k = j then (1 : K) else 0))]
  · simp [Field.mul_one]
  · intro k hk
    simp [hk, Field.mul_zero]

theorem mulVec_matId {n : Nat} (x : Vec K n) :
    mulVec (matId K n) x = x := by
  funext i
  unfold mulVec matId
  rw [sumFin_single i (fun k => (if i = k then (1 : K) else 0) * x k)]
  · simp [Field.one_mul']
  · intro k hk
    simp [Ne.symm hk, Field.zero_mul]

theorem matTrace_mul_comm {n : Nat} (A B : Mat K n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [sumFin_comm]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro k
  exact Field.mul_comm' (A k i) (B i k)

def inSpan {n : Nat} : List (Vec K n) → Vec K n → Prop
  | [], y => y = vzero K n
  | v :: vs, y => ∃ (c : K) (u : Vec K n), inSpan vs u ∧ y = vadd (smul c v) u

theorem inSpan_nil_iff {n : Nat} (y : Vec K n) : inSpan ([] : List (Vec K n)) y ↔ y = vzero K n :=
  Iff.rfl

theorem inSpan_zero {n : Nat} (L : List (Vec K n)) : inSpan L (vzero K n) := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    refine ⟨0, vzero K n, ih, ?_⟩
    funext i
    simp [vadd, smul, vzero, Field.zero_mul, Field.zero_add']

theorem inSpan_add {n : Nat} {L : List (Vec K n)} {x y : Vec K n}
    (hx : inSpan L x) (hy : inSpan L y) : inSpan L (vadd x y) := by
  induction L generalizing x y with
  | nil =>
    rw [inSpan_nil_iff] at hx hy ⊢
    funext i
    simp [hx, hy, Field.add_zero]
  | cons v vs ih =>
    rcases hx with ⟨cx, ux, hux, rfl⟩
    rcases hy with ⟨cy, uy, huy, rfl⟩
    refine ⟨cx + cy, vadd ux uy, ih hux huy, ?_⟩
    funext i
    simp only [vadd_apply, smul_apply]
    rw [Field.right_distrib]
    exact Eq.symm (calc (cx * v i + cy * v i) + (ux i + uy i)
      _ = cx * v i + (cy * v i + (ux i + uy i)) := by rw [Field.add_assoc']
      _ = cx * v i + ((cy * v i + ux i) + uy i) := by rw [← Field.add_assoc' (cy * v i)]
      _ = cx * v i + ((ux i + cy * v i) + uy i) := by rw [Field.add_comm' (cy * v i)]
      _ = cx * v i + (ux i + (cy * v i + uy i)) := by rw [Field.add_assoc']
      _ = (cx * v i + ux i) + (cy * v i + uy i) := by rw [← Field.add_assoc'])

theorem inSpan_smul {n : Nat} {L : List (Vec K n)} (c : K) {x : Vec K n}
    (hx : inSpan L x) : inSpan L (smul c x) := by
  induction L generalizing x with
  | nil =>
    rw [inSpan_nil_iff] at hx ⊢
    funext i
    simp [hx, Field.mul_zero]
  | cons v vs ih =>
    rcases hx with ⟨cx, ux, hux, rfl⟩
    refine ⟨c * cx, smul c ux, ih hux, ?_⟩
    funext i
    simp only [vadd_apply, smul_apply]
    rw [Field.left_distrib', Field.mul_assoc']

theorem inSpan_mem {n : Nat} {L : List (Vec K n)} {v : Vec K n} (hv : v ∈ L) : inSpan L v := by
  induction L with
  | nil => cases hv
  | cons a rest ih =>
    cases hv with
    | head _ =>
      refine ⟨1, vzero K n, inSpan_zero rest, ?_⟩
      funext i
      simp [Field.one_mul', Field.add_zero]
    | tail _ h =>
      refine ⟨0, v, ih h, ?_⟩
      funext i
      simp [Field.zero_mul, Field.zero_add']

theorem dot_eq_zero_of_inSpan {n : Nat} {L : List (Vec K n)} {f y : Vec K n}
    (hf : ∀ v ∈ L, dot f v = 0) (hy : inSpan L y) : dot f y = 0 := by
  induction L generalizing y with
  | nil =>
    rw [inSpan_nil_iff] at hy
    rw [hy, dot_comm, dot_zero_left]
  | cons v vs ih =>
    rcases hy with ⟨c, u, hu, rfl⟩
    rw [dot_vadd_right, dot_smul_right]
    have hv0 : dot f v = 0 := hf v (List.Mem.head _)
    have hu0 : dot f u = 0 := ih (fun w hw => hf w (List.Mem.tail _ hw)) hu
    rw [hv0, hu0, Field.mul_zero, Field.zero_add']

theorem mem_span_or_separating_functional :
    ∀ (n : Nat) (L : List (Vec K n)) (y : Vec K n),
      inSpan L y ∨ ∃ f : Vec K n, (∀ v ∈ L, dot f v = 0) ∧ dot f y ≠ 0
  | 0, _, _ => by
    left
    have : ∀ (L : List (Vec K 0)) (y : Vec K 0), inSpan L y := by
      intro L y
      induction L with
      | nil => funext i; exact Fin.elim0 i
      | cons v vs ih =>
        refine ⟨0, y, ih, ?_⟩
        funext i; exact Fin.elim0 i
    exact this _ _
  | n + 1, L, y => by
    let drop0 : Vec K (n + 1) → Vec K n := fun x i => x i.succ
    let cons0 : K → Vec K n → Vec K (n + 1) := fun a x i => Fin.cases a x i
    have hdot_cons : ∀ (a : K) (f' : Vec K n) (x : Vec K (n + 1)),
        dot (cons0 a f') x = a * x 0 + dot f' (drop0 x) := fun _ _ _ => rfl
    by_cases hAllZero : ∀ v ∈ L, v 0 = 0
    · by_cases hy0 : y 0 = 0
      · rcases mem_span_or_separating_functional n (L.map drop0) (drop0 y) with hspan | ⟨f', hf'L, hf'y⟩
        · left
          have lift : ∀ (M : List (Vec K (n + 1))) (z : Vec K (n + 1)),
              (∀ v ∈ M, v 0 = 0) → z 0 = 0 → inSpan (M.map drop0) (drop0 z) → inSpan M z := by
            intro M z hM hz hsp
            induction M generalizing z with
            | nil =>
              rw [List.map_nil, inSpan_nil_iff] at hsp
              funext i
              cases i using Fin.cases with
              | zero => exact hz
              | succ j => exact congrFun hsp j
            | cons v vs ihM =>
              rw [List.map_cons] at hsp
              rcases hsp with ⟨c, u', hu', hEq⟩
              let u : Vec K (n + 1) := cons0 0 u'
              have hu0 : u 0 = 0 := rfl
              have hdropu : drop0 u = u' := rfl
              refine ⟨c, u, ihM u (fun w hw => hM w (List.Mem.tail _ hw)) hu0 (by rw [hdropu]; exact hu'), ?_⟩
              funext i
              cases i using Fin.cases with
              | zero =>
                have hv0 := hM v (List.Mem.head _)
                simp [vadd, smul, hz, hv0, hu0, Field.mul_zero, Field.add_zero]
              | succ j =>
                exact congrFun hEq j
          exact lift L y hAllZero hy0 hspan
        · right
          refine ⟨cons0 0 f', ?_, ?_⟩
          · intro v hv
            rw [hdot_cons, hAllZero v hv, Field.zero_mul, Field.zero_add']
            exact hf'L (drop0 v) (List.mem_map_of_mem hv)
          · rw [hdot_cons, hy0, Field.zero_mul, Field.zero_add']
            exact hf'y
      · right
        refine ⟨cons0 1 (vzero K n), ?_, ?_⟩
        · intro v hv
          rw [hdot_cons, hAllZero v hv, Field.mul_zero, dot_zero_left, Field.add_zero]
        · rw [hdot_cons, Field.one_mul', dot_zero_left, Field.add_zero]
          exact hy0
    · have hex : ∃ v0 ∈ L, v0 0 ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hAllZero
        intro v hv
        apply Classical.byContradiction
        intro hv0
        exact hno ⟨v, hv, hv0⟩
      rcases hex with ⟨v0, hv0L, hv00⟩
      let elimVec : Vec K (n + 1) → Vec K n := fun v =>
        drop0 (vsub v (smul (v 0 / v0 0) v0))
      let y1 := vsub y (smul (y 0 / v0 0) v0)
      have hy1_0 : y1 0 = 0 := by
        change y 0 - (y 0 / v0 0) * v0 0 = 0
        rw [Field.div_mul_cancel hv00, Field.sub_self]
      rcases mem_span_or_separating_functional n (L.map elimVec) (drop0 y1) with hspan | ⟨f', hf'L, hf'y⟩
      · left
        have lift2 : ∀ (M : List (Vec K (n + 1))) (z : Vec K (n + 1)),
            (∀ v ∈ M, v ∈ L) → z 0 = 0 → inSpan (M.map elimVec) (drop0 z) → inSpan L z := by
          intro M z hM hz hsp
          induction M generalizing z with
          | nil =>
            rw [List.map_nil, inSpan_nil_iff] at hsp
            have hz0 : z = vzero K (n + 1) := by
              funext i
              cases i using Fin.cases with
              | zero => exact hz
              | succ j => exact congrFun hsp j
            rw [hz0]
            exact inSpan_zero L
          | cons v vs ihM =>
            rw [List.map_cons] at hsp
            rcases hsp with ⟨c, u', hu', hEq⟩
            let u : Vec K (n + 1) := cons0 0 u'
            have hu0 : u 0 = 0 := rfl
            have hu_in : inSpan L u := ihM u (fun w hw => hM w (List.Mem.tail _ hw)) hu0 hu'
            let v_elim : Vec K (n + 1) := vsub v (smul (v 0 / v0 0) v0)
            have hv_elim_in : inSpan L v_elim := by
              have h1 : inSpan L v := inSpan_mem (hM v (List.Mem.head _))
              have h2 : inSpan L (smul (-(v 0 / v0 0)) v0) :=
                inSpan_smul _ (inSpan_mem hv0L)
              have heq_sub : v_elim = vadd v (smul (-(v 0 / v0 0)) v0) := by
                funext i
                simp [v_elim, vadd, smul, Field.sub_eq_add_neg, Field.neg_mul]
              rw [heq_sub]
              exact inSpan_add h1 h2
            have hz_eq : z = vadd (smul c v_elim) u := by
              funext i
              cases i using Fin.cases with
              | zero =>
                have hv_elim0 : v_elim 0 = 0 := by
                  change v 0 - (v 0 / v0 0) * v0 0 = 0
                  rw [Field.div_mul_cancel hv00, Field.sub_self]
                simp [vadd, smul, hz, hv_elim0, hu0, Field.mul_zero, Field.add_zero]
              | succ j =>
                exact congrFun hEq j
            rw [hz_eq]
            exact inSpan_add (inSpan_smul c hv_elim_in) hu_in
        have hy1_in : inSpan L y1 := lift2 L y1 (fun _ h => h) hy1_0 hspan
        have hy_eq : y = vadd y1 (smul (y 0 / v0 0) v0) := by
          funext i
          simp [y1, vadd, smul, Field.sub_eq_add_neg, Field.add_assoc',
                Field.neg_add_cancel, Field.add_zero]
        rw [hy_eq]
        exact inSpan_add hy1_in (inSpan_smul _ (inSpan_mem hv0L))
      · right
        let a0 : K := -(dot f' (drop0 v0)) / v0 0
        let f : Vec K (n + 1) := cons0 a0 f'
        have hf_v0 : dot f v0 = 0 := by
          rw [hdot_cons]
          change (-(dot f' (drop0 v0)) / v0 0) * v0 0 + dot f' (drop0 v0) = 0
          rw [Field.div_mul_cancel hv00, Field.neg_add_cancel]
        refine ⟨f, ?_, ?_⟩
        · intro v hv
          have helim : dot f' (elimVec v) = 0 := hf'L (elimVec v) (List.mem_map_of_mem hv)
          have hsub : dot f (vsub v (smul (v 0 / v0 0) v0)) = 0 := by
            rw [hdot_cons]
            have h0 : (vsub v (smul (v 0 / v0 0) v0)) 0 = 0 := by
              change v 0 - (v 0 / v0 0) * v0 0 = 0
              rw [Field.div_mul_cancel hv00, Field.sub_self]
            rw [h0, Field.mul_zero, Field.zero_add']
            exact helim
          have hlin : dot f (vsub v (smul (v 0 / v0 0) v0)) =
              dot f v - (v 0 / v0 0) * dot f v0 := by
            have heq : vsub v (smul (v 0 / v0 0) v0) = vadd v (smul (-(v 0 / v0 0)) v0) := by
              funext i
              simp [vadd, smul, Field.sub_eq_add_neg, Field.neg_mul]
            rw [heq, dot_vadd_right, dot_smul_right, Field.neg_mul, Field.sub_eq_add_neg]
          rw [hlin, hf_v0, Field.mul_zero] at hsub
          exact Field.sub_eq_zero hsub
        · have hlin : dot f y1 = dot f y - (y 0 / v0 0) * dot f v0 := by
            have heq : y1 = vadd y (smul (-(y 0 / v0 0)) v0) := by
              funext i
              simp [y1, vadd, smul, Field.sub_eq_add_neg, Field.neg_mul]
            rw [heq, dot_vadd_right, dot_smul_right, Field.neg_mul, Field.sub_eq_add_neg]
          have hdot_y1 : dot f y1 = dot f' (drop0 y1) := by
            rw [hdot_cons, hy1_0, Field.mul_zero, Field.zero_add']
          intro hfy
          apply hf'y
          rw [← hdot_y1, hlin, hfy, hf_v0, Field.mul_zero, Field.sub_self]

theorem sumFin_finSuccAbove {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → K) :
    sumFin f = f p + sumFin (fun j : Fin n => f (finSuccAbove p j)) := by
  induction n with
  | zero =>
    have hp : p = 0 := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    subst hp
    change f 0 + (0 : K) = f 0 + (0 : K)
    rfl
  | succ n ih =>
    cases p using Fin.cases with
    | zero =>
      change f 0 + sumFin (fun j => f j.succ) = f 0 + sumFin (fun j => f (finSuccAbove 0 j))
      congr 1
    | succ k =>
      have h0 : finSuccAbove k.succ (0 : Fin (n + 1)) = 0 := by
        unfold finSuccAbove
        simp
      have hsucc : ∀ j : Fin n, finSuccAbove k.succ j.succ = (finSuccAbove k j).succ := by
        intro j
        unfold finSuccAbove
        by_cases h : j.val < k.val
        · have h' : j.succ.val < k.succ.val := Nat.succ_lt_succ h
          simp [h]
        · have h' : ¬ (j.succ.val < k.succ.val) := fun hs => h (Nat.lt_of_succ_lt_succ hs)
          simp [h]
      change f 0 + sumFin (fun i => f i.succ) =
        f k.succ + (f (finSuccAbove k.succ 0) + sumFin (fun j => f (finSuccAbove k.succ j.succ)))
      rw [h0, ih k (fun i => f i.succ)]
      have hcongr : sumFin (fun j : Fin n => f (finSuccAbove k.succ j.succ)) =
          sumFin (fun j : Fin n => f (finSuccAbove k j).succ) :=
        sumFin_congr (fun j => by rw [hsucc])
      rw [hcongr, ← Field.add_assoc', Field.add_comm' (f 0) (f k.succ), Field.add_assoc']

theorem surjective_implies_injective :
    ∀ (n : Nat) (A : Mat K n),
      (∀ y : Vec K n, ∃ x : Vec K n, mulVec A x = y) →
      (∀ x : Vec K n, mulVec A x = vzero K n → x = vzero K n)
  | 0, _, _, _, _ => by
    funext i; exact Fin.elim0 i
  | n + 1, A, hsurj, x, hx => by
    apply Classical.byContradiction
    intro hxne
    have hex : ∃ i0 : Fin (n + 1), x i0 ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      apply hxne
      funext i
      apply Classical.byContradiction
      intro hxi
      exact hno ⟨i, hxi⟩
    rcases hex with ⟨i0, hxi0⟩
    let A' : Mat K n := fun r c => A r.succ (finSuccAbove i0 c)
    have proj_eq : ∀ z : Vec K (n + 1), z i0 = 0 →
        ∀ r : Fin n, mulVec A z r.succ = mulVec A' (fun j => z (finSuccAbove i0 j)) r := by
      intro z hz r
      unfold mulVec
      rw [sumFin_finSuccAbove i0 (fun k => A r.succ k * z k)]
      rw [hz, Field.mul_zero, Field.zero_add']
    have hA'surj : ∀ y' : Vec K n, ∃ w : Vec K n, mulVec A' w = y' := by
      intro y'
      let y : Vec K (n + 1) := Fin.cases 0 y'
      obtain ⟨z, hz⟩ := hsurj y
      let c := z i0 / x i0
      let z' := vsub z (smul c x)
      have hz'i0 : z' i0 = 0 := by
        change z i0 - (z i0 / x i0) * x i0 = 0
        rw [Field.div_mul_cancel hxi0, Field.sub_self]
      have hAz' : mulVec A z' = y := by
        have heq : z' = vadd z (smul (-c) x) := by
          funext i
          simp [z', vadd, smul, Field.sub_eq_add_neg, Field.neg_mul]
        rw [heq, mulVec_vadd, mulVec_smul, hz, hx]
        funext i
        simp [Field.mul_zero, Field.add_zero]
      refine ⟨fun j => z' (finSuccAbove i0 j), ?_⟩
      funext r
      rw [← proj_eq z' hz'i0 r, hAz']
      rfl
    have hA'inj := surjective_implies_injective n A' hA'surj
    obtain ⟨z, hz⟩ := hsurj (basisVec 0)
    let c := z i0 / x i0
    let z' := vsub z (smul c x)
    have hz'i0 : z' i0 = 0 := by
      change z i0 - (z i0 / x i0) * x i0 = 0
      rw [Field.div_mul_cancel hxi0, Field.sub_self]
    have hAz' : mulVec A z' = basisVec 0 := by
      have heq : z' = vadd z (smul (-c) x) := by
        funext i
        simp [z', vadd, smul, Field.sub_eq_add_neg, Field.neg_mul]
      rw [heq, mulVec_vadd, mulVec_smul, hz, hx]
      funext i
      simp [Field.mul_zero, Field.add_zero]
    let w : Vec K n := fun j => z' (finSuccAbove i0 j)
    have hw0 : mulVec A' w = vzero K n := by
      funext r
      rw [← proj_eq z' hz'i0 r, hAz']
      change basisVec (K := K) 0 r.succ = 0
      simp [fin_succ_ne_zero r]
    have hw_zero := hA'inj w hw0
    have hz'_zero : z' = vzero K (n + 1) := by
      funext k
      rcases fin_eq_or_exists_succAbove i0 k with rfl | ⟨j, rfl⟩
      · exact hz'i0
      · exact congrFun hw_zero j
    rw [hz'_zero, mulVec_vzero] at hAz'
    have h01 : (0 : K) = 1 := by
      have := congrFun hAz' 0
      simpa [vzero, basisVec] using this
    exact Field.one_ne_zero' h01.symm

theorem span_eq_top_implies_invertible {n : Nat} (M : Mat K n)
    (h : ∀ f : Vec K n, (∀ j : Fin n, dot f (fun i => M i j) = 0) → f = vzero K n) :
    ∃ Minv : Mat K n, matMul M Minv = matId K n ∧ matMul Minv M = matId K n := by
  let cols : List (Vec K n) := (List.finRange n).map (fun j i => M i j)
  have hcol_mem : ∀ j : Fin n, (fun i => M i j) ∈ cols := by
    intro j
    exact List.mem_map_of_mem (List.mem_finRange j)
  have hinSpan_mulVec : ∀ y : Vec K n, inSpan cols y → ∃ x : Vec K n, mulVec M x = y := by
    intro y hy
    have gen : ∀ (L : List (Vec K n)), (∀ v ∈ L, ∃ j : Fin n, v = fun i => M i j) →
        ∀ z : Vec K n, inSpan L z → ∃ x : Vec K n, mulVec M x = z := by
      intro L hL z hz
      induction L generalizing z with
      | nil =>
        rw [inSpan_nil_iff] at hz
        refine ⟨vzero K n, ?_⟩
        rw [hz, mulVec_vzero]
      | cons v vs ih =>
        rcases hz with ⟨c, u, hu, rfl⟩
        obtain ⟨j, rfl⟩ := hL v (List.Mem.head _)
        obtain ⟨xu, hxu⟩ := ih (fun w hw => hL w (List.Mem.tail _ hw)) u hu
        refine ⟨vadd (smul c (basisVec j)) xu, ?_⟩
        rw [mulVec_vadd, mulVec_smul, mulVec_basisVec, hxu]
    apply gen cols _ y hy
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  have hsurj : ∀ y : Vec K n, ∃ x : Vec K n, mulVec M x = y := by
    intro y
    rcases mem_span_or_separating_functional n cols y with hsp | ⟨f, hf, hfy⟩
    · exact hinSpan_mulVec y hsp
    · exfalso
      have hf0 : f = vzero K n := h f (fun j => hf _ (hcol_mem j))
      rw [hf0, dot_zero_left] at hfy
      exact hfy rfl
  have hinj := surjective_implies_injective n M hsurj
  have hcols_inv : ∀ k : Fin n, ∃ c : Vec K n, mulVec M c = basisVec k :=
    fun k => hsurj (basisVec k)
  let Minv : Mat K n := fun i k => (Classical.choose (hcols_inv k)) i
  have hright : matMul M Minv = matId K n := by
    funext i k
    have hk := congrFun (Classical.choose_spec (hcols_inv k)) i
    exact hk
  have hleft : matMul Minv M = matId K n := by
    have hmul : ∀ v : Vec K n, mulVec (matMul Minv M) v = v := by
      intro v
      have hv : mulVec M (vsub (mulVec (matMul Minv M) v) v) = vzero K n := by
        have heq : vsub (mulVec (matMul Minv M) v) v =
            vadd (mulVec (matMul Minv M) v) (smul (-1 : K) v) := by
          funext i
          simp [vsub, vadd, smul, Field.sub_eq_add_neg, Field.neg_mul, Field.one_mul']
        rw [heq, mulVec_vadd, mulVec_smul, ← mulVec_matMul, ← matMul_assoc, hright,
            matMul_one_left]
        funext i
        simp [vadd, smul, vzero, Field.neg_mul, Field.one_mul', Field.add_neg_cancel]
      have h0 := hinj _ hv
      funext i
      exact Field.sub_eq_zero (congrFun h0 i)
    funext i k
    have hk := congrFun (hmul (basisVec k)) i
    rw [mulVec_basisVec] at hk
    exact hk
  exact ⟨Minv, hright, hleft⟩

theorem finSuccAbove_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : finSuccAbove p i = finSuccAbove p j) : i = j := by
  unfold finSuccAbove at h
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
  · simp only [hi, hj, ↓reduceIte] at h
    exact Fin.ext (Fin.mk.inj h)
  · simp only [hi, hj, ↓reduceIte] at h
    have hv : i.val = j.val + 1 := congrArg Fin.val h
    have hge : p.val ≤ j.val := Nat.not_lt.mp hj
    omega
  · simp only [hi, hj, ↓reduceIte] at h
    have hv : i.val + 1 = j.val := congrArg Fin.val h
    have hge : p.val ≤ i.val := Nat.not_lt.mp hi
    omega
  · simp only [hi, hj, ↓reduceIte] at h
    exact fin_succ_inj h

theorem matMul_zero_left {n : Nat} (A : Mat K n) : matMul (fun _ _ => (0 : K)) A = fun _ _ => 0 := by
  funext i j; unfold matMul
  have : (fun k : Fin n => (0 : K) * A k j) = fun _ => 0 := funext (fun k => Field.zero_mul _)
  rw [this, sumFin_zero]

theorem matMul_zero_right {n : Nat} (A : Mat K n) : matMul A (fun _ _ => (0 : K)) = fun _ _ => 0 := by
  funext i j; unfold matMul
  have : (fun k : Fin n => A i k * (0 : K)) = fun _ => 0 := funext (fun k => Field.mul_zero _)
  rw [this, sumFin_zero]

theorem matTrace_eq_zero_of_sq_zero :
    ∀ (n : Nat) (M : Mat K n), matMul M M = (fun _ _ => (0 : K)) → matTrace M = 0
  | 0, _, _ => rfl
  | n + 1, M, hsq => by
    have case_col0_zero : ∀ (A : Mat K (n + 1)),
        (∀ i : Fin (n + 1), A i 0 = 0) → matMul A A = (fun _ _ => 0) → matTrace A = 0 := by
      intro A hcol hAsq
      let A' : Mat K n := fun i j => A i.succ j.succ
      have hA'sq : matMul A' A' = fun _ _ => 0 := by
        funext i j
        have h0 := congrFun (congrFun hAsq i.succ) j.succ
        change sumFin (fun k : Fin (n + 1) => A i.succ k * A k j.succ) = 0 at h0
        change A i.succ 0 * A 0 j.succ + sumFin (fun k : Fin n => A' i k * A' k j) = 0 at h0
        rw [hcol i.succ, Field.zero_mul, Field.zero_add'] at h0
        exact h0
      have ihA := matTrace_eq_zero_of_sq_zero n A' hA'sq
      change A 0 0 + matTrace A' = 0
      rw [hcol 0, ihA, Field.add_zero]
    by_cases hcol0 : ∀ i : Fin (n + 1), M i 0 = 0
    · exact case_col0_zero M hcol0 hsq
    · have hex : ∃ i0 : Fin (n + 1), M i0 0 ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        apply hcol0; intro i
        apply Classical.byContradiction
        intro hne; exact hno ⟨i, hne⟩
      rcases hex with ⟨i0, hi0⟩
      let v : Vec K (n + 1) := fun i => M i 0
      let P : Mat K (n + 1) := fun i k =>
        Fin.cases (v i) (fun j => basisVec (finSuccAbove i0 j) i) k
      let Q : Mat K (n + 1) := fun r c =>
        Fin.cases
          (if c = i0 then (1 : K) / v i0 else 0)
          (fun j => if c = i0 then -(v (finSuccAbove i0 j)) / v i0
                    else if c = finSuccAbove i0 j then 1 else 0)
          r
      have hQP : matMul Q P = matId K (n + 1) := by
        funext r k
        unfold matMul
        cases k using Fin.cases with
        | zero =>
          have hPcol : ∀ c, P c 0 = v c := fun _ => rfl
          cases r using Fin.cases with
          | zero =>
            rw [sumFin_single i0 (fun c => Q 0 c * P c 0)]
            · change (if i0 = i0 then (1 : K) / v i0 else 0) * v i0 = 1
              simp only [↓reduceIte]
              exact Field.div_mul_cancel hi0
            · intro c hc
              change (if c = i0 then (1 : K) / v i0 else 0) * v c = 0
              simp [hc, Field.zero_mul]
          | succ j =>
            rw [sumFin_finSuccAbove i0 (fun c => Q j.succ c * P c 0)]
            have h1 : Q j.succ i0 * P i0 0 = -(v (finSuccAbove i0 j)) := by
              change (if i0 = i0 then -(v (finSuccAbove i0 j)) / v i0 else _) * v i0 = _
              simp only [↓reduceIte]
              exact Field.div_mul_cancel hi0
            have h2 : sumFin (fun l : Fin n => Q j.succ (finSuccAbove i0 l) * P (finSuccAbove i0 l) 0) =
                v (finSuccAbove i0 j) := by
              rw [sumFin_single j (fun l => Q j.succ (finSuccAbove i0 l) * P (finSuccAbove i0 l) 0)]
              · change (if finSuccAbove i0 j = i0 then _ else if finSuccAbove i0 j = finSuccAbove i0 j then (1 : K) else 0) * v (finSuccAbove i0 j) = _
                simp [finSuccAbove_ne i0 j, Field.one_mul']
              · intro l hl
                change (if finSuccAbove i0 l = i0 then _ else if finSuccAbove i0 l = finSuccAbove i0 j then (1 : K) else 0) * v (finSuccAbove i0 l) = 0
                have hne1 : finSuccAbove i0 l ≠ i0 := finSuccAbove_ne i0 l
                have hne2 : finSuccAbove i0 l ≠ finSuccAbove i0 j := fun h => hl (finSuccAbove_inj i0 h)
                simp [hne1, hne2, Field.zero_mul]
            rw [h1, h2, Field.neg_add_cancel]
            rfl
        | succ k' =>
          let p := finSuccAbove i0 k'
          have hPcol : ∀ c, P c k'.succ = if c = p then 1 else 0 := fun _ => rfl
          rw [sumFin_single p (fun c => Q r c * P c k'.succ)]
          · rw [hPcol p]
            simp only [↓reduceIte, Field.mul_one]
            cases r using Fin.cases with
            | zero =>
              change (if p = i0 then (1 : K) / v i0 else 0) = if 0 = k'.succ then 1 else 0
              have hpne : p ≠ i0 := finSuccAbove_ne i0 k'
              simp [hpne, (fin_succ_ne_zero k').symm]
            | succ j =>
              change (if p = i0 then _ else if p = finSuccAbove i0 j then (1 : K) else 0) =
                if j.succ = k'.succ then 1 else 0
              have hpne : p ≠ i0 := finSuccAbove_ne i0 k'
              by_cases hjk : j = k'
              · subst hjk
                dsimp only [p]
                simp [finSuccAbove_ne i0 j]
              · have hpne2 : p ≠ finSuccAbove i0 j := fun h => hjk (finSuccAbove_inj i0 h).symm
                have hsne : j.succ ≠ k'.succ := fun h => hjk (fin_succ_inj h)
                simp [hpne, hpne2, hsne]
          · intro c hc
            rw [hPcol c]
            simp [hc, Field.mul_zero]
      have hQsurj : ∀ y : Vec K (n + 1), ∃ x : Vec K (n + 1), mulVec Q x = y := by
        intro y
        refine ⟨mulVec P y, ?_⟩
        rw [← mulVec_matMul, hQP, mulVec_matId]
      have hQinj := surjective_implies_injective (n + 1) Q hQsurj
      have hPQ : matMul P Q = matId K (n + 1) := by
        funext i j
        have hv : mulVec Q (vsub (mulVec (matMul P Q) (basisVec j)) (basisVec j)) = vzero K (n + 1) := by
          have heq : vsub (mulVec (matMul P Q) (basisVec j)) (basisVec j) =
              vadd (mulVec (matMul P Q) (basisVec j)) (smul (-1 : K) (basisVec j)) := by
            funext r; simp [Field.sub_eq_add_neg, Field.neg_mul, Field.one_mul']
          rw [heq, mulVec_vadd, mulVec_smul, ← mulVec_matMul, ← matMul_assoc, hQP, matMul_one_left]
          funext r; simp [Field.neg_mul, Field.one_mul', Field.add_neg_cancel]
        have h0 := hQinj _ hv
        have hr := Field.sub_eq_zero (congrFun h0 i)
        rw [mulVec_basisVec] at hr
        exact hr
      let M1 := matMul (matMul Q M) P
      have hM1col0 : ∀ i : Fin (n + 1), M1 i 0 = 0 := by
        intro i
        have h1 : M1 i 0 = mulVec (matMul Q M) (mulVec P (basisVec 0)) i := by
          rw [← mulVec_matMul, mulVec_basisVec]
        have hP0 : mulVec P (basisVec 0) = v := by
          funext r; rw [mulVec_basisVec]; rfl
        have hMv : mulVec M v = vzero K (n + 1) := by
          funext r
          have hsq0 := congrFun (congrFun hsq r) 0
          change sumFin (fun k => M r k * v k) = 0 at hsq0
          exact hsq0
        rw [h1, hP0, mulVec_matMul, hMv, mulVec_vzero]
        rfl
      have hM1sq : matMul M1 M1 = (fun _ _ => 0) := by
        dsimp only [M1]
        calc matMul (matMul (matMul Q M) P) (matMul (matMul Q M) P)
          _ = matMul (matMul Q M) (matMul P (matMul (matMul Q M) P)) := by rw [matMul_assoc]
          _ = matMul (matMul Q M) (matMul P (matMul Q (matMul M P))) := by rw [matMul_assoc Q M P]
          _ = matMul (matMul Q M) (matMul (matMul P Q) (matMul M P)) := by rw [← matMul_assoc P Q]
          _ = matMul (matMul Q M) (matMul M P) := by rw [hPQ, matMul_one_left]
          _ = matMul Q (matMul (matMul M M) P) := by rw [matMul_assoc Q M, matMul_assoc M M P]
          _ = matMul Q (matMul (fun _ _ => 0) P) := by rw [hsq]
          _ = fun _ _ => 0 := by rw [matMul_zero_left, matMul_zero_right]
      have htr1 := case_col0_zero M1 hM1col0 hM1sq
      have htrEq : matTrace M1 = matTrace M := by
        dsimp only [M1]
        calc matTrace (matMul (matMul Q M) P)
          _ = matTrace (matMul Q (matMul M P)) := by rw [matMul_assoc]
          _ = matTrace (matMul (matMul M P) Q) := matTrace_mul_comm Q (matMul M P)
          _ = matTrace (matMul M (matMul P Q)) := by rw [matMul_assoc]
          _ = matTrace M := by rw [hPQ, matMul_one_right]
      rw [← htrEq]
      exact htr1

end LinearAlgebra

section LieAlgebras

variable {K : Type} [Field K]

structure LieAlgebra (K : Type) [Field K] (L : Type) where
  zero : L
  add : L → L → L
  neg : L → L
  smul : K → L → L
  bracket : L → L → L
  add_assoc : ∀ x y z : L, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : L, add x y = add y x
  zero_add : ∀ x : L, add zero x = x
  add_left_neg : ∀ x : L, add (neg x) x = zero
  smul_zero : ∀ c : K, smul c zero = zero
  zero_smul : ∀ x : L, smul 0 x = zero
  one_smul : ∀ x : L, smul 1 x = x
  smul_add : ∀ (c : K) (x y : L), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (a b : K) (x : L), smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : K) (x : L), smul (a * b) x = smul a (smul b x)
  bracket_add_left : ∀ x y z : L, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z : L, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ (c : K) (x y : L), bracket (smul c x) y = smul c (bracket x y)
  bracket_smul_right : ∀ (c : K) (x y : L), bracket x (smul c y) = smul c (bracket x y)
  bracket_self : ∀ x : L, bracket x x = zero
  jacobi : ∀ x y z : L,
    add (add (bracket x (bracket y z)) (bracket y (bracket z x))) (bracket z (bracket x y)) = zero

namespace LieAlgebra

theorem add_zero {L : Type} (LA : LieAlgebra K L) (x : L) : LA.add x LA.zero = x := by
  rw [LA.add_comm, LA.zero_add]

theorem neg_add_cancel {L : Type} (LA : LieAlgebra K L) (x : L) : LA.add (LA.neg x) x = LA.zero :=
  LA.add_left_neg x

theorem add_neg_cancel {L : Type} (LA : LieAlgebra K L) (x : L) : LA.add x (LA.neg x) = LA.zero := by
  rw [LA.add_comm, LA.add_left_neg]

theorem bracket_zero_left {L : Type} (LA : LieAlgebra K L) (y : L) :
    LA.bracket LA.zero y = LA.zero := by
  have h : LA.bracket (LA.smul 0 LA.zero) y = LA.smul 0 (LA.bracket LA.zero y) :=
    LA.bracket_smul_left 0 LA.zero y
  rw [LA.zero_smul, LA.zero_smul] at h
  exact h

theorem bracket_zero_right {L : Type} (LA : LieAlgebra K L) (x : L) :
    LA.bracket x LA.zero = LA.zero := by
  have h : LA.bracket x (LA.smul 0 LA.zero) = LA.smul 0 (LA.bracket x LA.zero) :=
    LA.bracket_smul_right 0 x LA.zero
  rw [LA.zero_smul, LA.zero_smul] at h
  exact h

theorem bracket_skew {L : Type} (LA : LieAlgebra K L) (x y : L) :
    LA.bracket x y = LA.neg (LA.bracket y x) := by
  have h : LA.bracket (LA.add x y) (LA.add x y) = LA.zero := LA.bracket_self _
  rw [LA.bracket_add_left, LA.bracket_add_right, LA.bracket_add_right,
      LA.bracket_self, LA.bracket_self, LA.zero_add, add_zero] at h
  have h2 := congrArg (fun z => LA.add z (LA.neg (LA.bracket y x))) h
  rw [LA.add_assoc, add_neg_cancel, add_zero, LA.zero_add] at h2
  exact h2

theorem neg_one_smul {L : Type} (LA : LieAlgebra K L) (x : L) :
    LA.smul (-1 : K) x = LA.neg x := by
  have h : LA.add (LA.smul (-1 : K) x) x = LA.zero := by
    calc LA.add (LA.smul (-1 : K) x) x
      _ = LA.add (LA.smul (-1 : K) x) (LA.smul 1 x) := by rw [LA.one_smul]
      _ = LA.smul (-1 + 1 : K) x := (LA.add_smul (-1) 1 x).symm
      _ = LA.smul 0 x := by rw [Field.neg_add_cancel]
      _ = LA.zero := LA.zero_smul x
  have h2 := congrArg (fun z => LA.add z (LA.neg x)) h
  rw [LA.add_assoc, add_neg_cancel, add_zero, LA.zero_add] at h2
  exact h2

theorem bracket_neg_right {L : Type} (LA : LieAlgebra K L) (x y : L) :
    LA.bracket x (LA.neg y) = LA.neg (LA.bracket x y) := by
  rw [← neg_one_smul LA y, LA.bracket_smul_right, neg_one_smul]

theorem neg_add {L : Type} (LA : LieAlgebra K L) (x y : L) :
    LA.neg (LA.add x y) = LA.add (LA.neg x) (LA.neg y) := by
  have h : LA.add (LA.add x y) (LA.add (LA.neg x) (LA.neg y)) = LA.zero := by
    calc LA.add (LA.add x y) (LA.add (LA.neg x) (LA.neg y))
      _ = LA.add (LA.add (LA.add x y) (LA.neg x)) (LA.neg y) := by rw [← LA.add_assoc]
      _ = LA.add (LA.add (LA.add y x) (LA.neg x)) (LA.neg y) := by rw [LA.add_comm x y]
      _ = LA.add (LA.add y (LA.add x (LA.neg x))) (LA.neg y) := by rw [LA.add_assoc y x]
      _ = LA.add y (LA.neg y) := by rw [add_neg_cancel, add_zero]
      _ = LA.zero := add_neg_cancel LA y
  have h2 := congrArg (fun z => LA.add (LA.neg (LA.add x y)) z) h
  rw [← LA.add_assoc, neg_add_cancel, LA.zero_add, add_zero] at h2
  exact h2.symm

end LieAlgebra

structure LieIdeal {L : Type} (LA : LieAlgebra K L) where
  mem : L → Prop
  zero_mem : mem LA.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (LA.add x y)
  smul_mem : ∀ (c : K) {x}, mem x → mem (LA.smul c x)
  bracket_mem : ∀ (x : L) {y}, mem y → mem (LA.bracket x y)

def IsAbelianIdeal {L : Type} (LA : LieAlgebra K L) (I : LieIdeal (K := K) LA) : Prop :=
  ∀ {x y}, I.mem x → I.mem y → LA.bracket x y = LA.zero

def HasNoNonzeroAbelianIdeal {L : Type} (LA : LieAlgebra K L) : Prop :=
  ∀ I : LieIdeal (K := K) LA, IsAbelianIdeal LA I → ∀ x, I.mem x → x = LA.zero

inductive InBracketSpan {L : Type} (LA : LieAlgebra K L) : L → Prop
  | zero : InBracketSpan LA LA.zero
  | bracket (x y : L) : InBracketSpan LA (LA.bracket x y)
  | add {x y : L} : InBracketSpan LA x → InBracketSpan LA y → InBracketSpan LA (LA.add x y)
  | smul (c : K) {x : L} : InBracketSpan LA x → InBracketSpan LA (LA.smul c x)

def IsPerfectLie {L : Type} (LA : LieAlgebra K L) : Prop :=
  ∀ x : L, InBracketSpan LA x

def sumLie {L : Type} (LA : LieAlgebra K L) : {d : Nat} → (Fin d → L) → L
  | 0, _ => LA.zero
  | _ + 1, f => LA.add (f 0) (sumLie LA (fun i => f i.succ))

structure LieBasis {L : Type} (LA : LieAlgebra K L) (d : Nat) where
  basis : Fin d → L
  coords : L → Vec K d
  sum_coords : ∀ x : L, x = sumLie LA (fun i => LA.smul (coords x i) (basis i))
  coords_linear_add : ∀ x y : L, coords (LA.add x y) = vadd (coords x) (coords y)
  coords_linear_smul : ∀ (c : K) (x : L), coords (LA.smul c x) = smul c (coords x)
  coords_basis : ∀ i : Fin d, coords (basis i) = basisVec i

def adMat {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) (x : L) : Mat K d :=
  fun i j => B.coords (LA.bracket x (B.basis j)) i

def killingForm {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) (x y : L) : K :=
  matTrace (matMul (adMat B x) (adMat B y))

def KillingFormNonDegenerate {L : Type} (LA : LieAlgebra K L) : Prop :=
  ∃ (d : Nat) (B : LieBasis (K := K) LA d),
    ∀ x : L, (∀ y : L, killingForm B x y = 0) → x = LA.zero

structure LieEquiv (K : Type) [Field K] {L₁ L₂ : Type}
    (LA₁ : LieAlgebra K L₁) (LA₂ : LieAlgebra K L₂) where
  toFun : L₁ → L₂
  invFun : L₂ → L₁
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (LA₁.add x y) = LA₂.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (LA₁.smul c x) = LA₂.smul c (toFun x)
  map_bracket : ∀ x y, toFun (LA₁.bracket x y) = LA₂.bracket (toFun x) (toFun y)

theorem coords_zero {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) :
    B.coords LA.zero = vzero K d := by
  have h := B.coords_linear_smul 0 LA.zero
  rw [LA.zero_smul] at h
  funext i
  have hi := congrFun h i
  simpa [Field.zero_mul] using hi

theorem coords_neg {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) (x : L) :
    B.coords (LA.neg x) = vneg (B.coords x) := by
  rw [← LieAlgebra.neg_one_smul LA x, B.coords_linear_smul]
  funext i
  simp [Field.neg_mul, Field.one_mul']

theorem adMat_add {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) (x y : L) :
    adMat B (LA.add x y) = matAdd (adMat B x) (adMat B y) := by
  funext i j
  unfold adMat matAdd
  rw [LA.bracket_add_left, B.coords_linear_add]
  rfl

theorem adMat_smul {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) (c : K) (x : L) :
    adMat B (LA.smul c x) = matSmul c (adMat B x) := by
  funext i j
  unfold adMat matSmul
  rw [LA.bracket_smul_left, B.coords_linear_smul]
  rfl

theorem coords_sumLie {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d) :
    ∀ (m : Nat) (f : Fin m → L) (i : Fin d),
      B.coords (sumLie LA f) i = sumFin (fun k => B.coords (f k) i)
  | 0, _, i => by
    change B.coords LA.zero i = 0
    rw [coords_zero, vzero_apply]
  | m + 1, f, i => by
    change B.coords (LA.add (f 0) (sumLie LA (fun k => f k.succ))) i =
      B.coords (f 0) i + sumFin (fun k => B.coords (f k.succ) i)
    rw [B.coords_linear_add, vadd_apply, coords_sumLie B m (fun k => f k.succ) i]

theorem bracket_sumLie_right {L : Type} (LA : LieAlgebra K L) (x : L) :
    ∀ (m : Nat) (f : Fin m → L),
      LA.bracket x (sumLie LA f) = sumLie LA (fun k => LA.bracket x (f k))
  | 0, _ => LA.bracket_zero_right x
  | m + 1, f => by
    change LA.bracket x (LA.add (f 0) (sumLie LA (fun k => f k.succ))) =
      LA.add (LA.bracket x (f 0)) (sumLie LA (fun k => LA.bracket x (f k.succ)))
    rw [LA.bracket_add_right, bracket_sumLie_right LA x m (fun k => f k.succ)]

theorem adMat_apply_coords {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x y : L) : B.coords (LA.bracket x y) = mulVec (adMat B x) (B.coords y) := by
  funext i
  have h1 : B.coords (LA.bracket x y) i =
      B.coords (LA.bracket x (sumLie LA (fun j => LA.smul (B.coords y j) (B.basis j)))) i :=
    congrArg (fun t => B.coords (LA.bracket x t) i) (B.sum_coords y)
  rw [h1, bracket_sumLie_right, coords_sumLie]
  unfold mulVec adMat
  apply sumFin_congr; intro j
  rw [LA.bracket_smul_right, B.coords_linear_smul, smul_apply, Field.mul_comm']

theorem adMat_bracket {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x y : L) : adMat B (LA.bracket x y) = matBracket (adMat B x) (adMat B y) := by
  funext i j
  unfold adMat matBracket matSub
  have hj : LA.bracket (LA.bracket x y) (B.basis j) =
      LA.add (LA.bracket x (LA.bracket y (B.basis j)))
             (LA.neg (LA.bracket y (LA.bracket x (B.basis j)))) := by
    have hjac := LA.jacobi x y (B.basis j)
    have hskew1 : LA.bracket (LA.bracket x y) (B.basis j) =
        LA.neg (LA.bracket (B.basis j) (LA.bracket x y)) := LieAlgebra.bracket_skew LA _ _
    have h2 : LA.bracket y (LA.bracket (B.basis j) x) =
        LA.neg (LA.bracket y (LA.bracket x (B.basis j))) := by
      rw [LieAlgebra.bracket_skew LA (B.basis j) x, LieAlgebra.bracket_neg_right]
    have h3 := congrArg (fun z => LA.add z (LA.neg (LA.bracket (B.basis j) (LA.bracket x y)))) hjac
    rw [LA.add_assoc, LieAlgebra.add_neg_cancel, LieAlgebra.add_zero, LA.zero_add] at h3
    rw [hskew1, ← h3, h2]
  rw [hj, B.coords_linear_add, vadd_apply, coords_neg, vneg_apply,
      adMat_apply_coords B x, adMat_apply_coords B y, adMat_apply_coords B y, adMat_apply_coords B x,
      ← mulVec_matMul, ← mulVec_matMul, B.coords_basis j, mulVec_basisVec, mulVec_basisVec,
      Field.sub_eq_add_neg]
  rfl

theorem matMul_matSub_left {n : Nat} (A B C : Mat K n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  unfold matMul matSub
  rw [← sumFin_sub]
  apply sumFin_congr; intro k
  exact Field.mul_sub (A i k) (B k j) (C k j)

theorem matMul_matSub_right {n : Nat} (A B C : Mat K n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  unfold matMul matSub
  rw [← sumFin_sub]
  apply sumFin_congr; intro k
  exact Field.sub_mul (A i k) (B i k) (C k j)

theorem matTrace_sub {n : Nat} (A B : Mat K n) :
    matTrace (matSub A B) = matTrace A - matTrace B := by
  unfold matTrace matSub
  exact sumFin_sub (fun i => A i i) (fun i => B i i)

theorem killingForm_assoc {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x y z : L) : killingForm B (LA.bracket x y) z = killingForm B x (LA.bracket y z) := by
  unfold killingForm
  rw [adMat_bracket B x y, adMat_bracket B y z]
  unfold matBracket
  rw [matMul_matSub_right, matMul_matSub_left, matTrace_sub, matTrace_sub]
  have h1 : matTrace (matMul (matMul (adMat B x) (adMat B y)) (adMat B z)) =
      matTrace (matMul (adMat B x) (matMul (adMat B y) (adMat B z))) := by
    rw [matMul_assoc]
  have h2 : matTrace (matMul (matMul (adMat B y) (adMat B x)) (adMat B z)) =
      matTrace (matMul (adMat B x) (matMul (adMat B z) (adMat B y))) := by
    calc matTrace (matMul (matMul (adMat B y) (adMat B x)) (adMat B z))
      _ = matTrace (matMul (adMat B y) (matMul (adMat B x) (adMat B z))) := by rw [matMul_assoc]
      _ = matTrace (matMul (matMul (adMat B x) (adMat B z)) (adMat B y)) := matTrace_mul_comm _ _
      _ = matTrace (matMul (adMat B x) (matMul (adMat B z) (adMat B y))) := by rw [matMul_assoc]
  rw [h1, h2]

theorem killingForm_symm {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x y : L) : killingForm B x y = killingForm B y x :=
  matTrace_mul_comm (adMat B x) (adMat B y)

theorem killingForm_add_right {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x y z : L) : killingForm B x (LA.add y z) = killingForm B x y + killingForm B x z := by
  unfold killingForm
  rw [adMat_add]
  unfold matTrace matMul matAdd
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_add]
  apply sumFin_congr; intro k
  exact Field.left_distrib' (adMat B x i k) (adMat B y k i) (adMat B z k i)

theorem killingForm_smul_right {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (c : K) (x y : L) : killingForm B x (LA.smul c y) = c * killingForm B x y := by
  unfold killingForm
  rw [adMat_smul]
  unfold matTrace matMul matSmul
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro k
  calc adMat B x i k * (c * adMat B y k i)
    _ = (adMat B x i k * c) * adMat B y k i := by rw [Field.mul_assoc']
    _ = (c * adMat B x i k) * adMat B y k i := by rw [Field.mul_comm' _ c]
    _ = c * (adMat B x i k * adMat B y k i) := by rw [Field.mul_assoc']

theorem killingForm_zero_right {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x : L) : killingForm B x LA.zero = 0 := by
  have h := killingForm_smul_right B 0 x LA.zero
  rw [LA.zero_smul, Field.zero_mul] at h
  exact h

theorem killingForm_sumLie_right {L : Type} {LA : LieAlgebra K L} {d : Nat} (B : LieBasis (K := K) LA d)
    (x : L) : ∀ (m : Nat) (f : Fin m → L),
      killingForm B x (sumLie LA f) = sumFin (fun k => killingForm B x (f k))
  | 0, _ => killingForm_zero_right B x
  | m + 1, f => by
    change killingForm B x (LA.add (f 0) (sumLie LA (fun k => f k.succ))) =
      killingForm B x (f 0) + sumFin (fun k => killingForm B x (f k.succ))
    rw [killingForm_add_right, killingForm_sumLie_right B x m (fun k => f k.succ)]

theorem sumLie_inBracketSpan {L : Type} (LA : LieAlgebra K L) :
    ∀ (m : Nat) (f : Fin m → L), (∀ i, InBracketSpan LA (f i)) → InBracketSpan LA (sumLie LA f)
  | 0, _, _ => InBracketSpan.zero
  | m + 1, f, hf => InBracketSpan.add (hf 0) (sumLie_inBracketSpan LA m (fun i => f i.succ) (fun i => hf i.succ))

theorem killingFormNonDegenerate_implies_no_abelian_ideal {L : Type} (LA : LieAlgebra K L)
    (hK : KillingFormNonDegenerate (K := K) LA) : HasNoNonzeroAbelianIdeal (K := K) LA := by
  rcases hK with ⟨d, B, hnondeg⟩
  intro I hIab x hxI
  apply hnondeg x
  intro y
  let M : Mat K d := matMul (adMat B x) (adMat B y)
  have hMsq : matMul M M = fun _ _ => 0 := by
    funext i j
    have hsub : ∀ z : L,
        mulVec M (B.coords z) = B.coords (LA.bracket x (LA.bracket y z)) := by
      intro z
      dsimp only [M]
      rw [mulVec_matMul, adMat_apply_coords, adMat_apply_coords]
    have hvec : mulVec (matMul M M) (basisVec j) = vzero K d := by
      rw [mulVec_matMul, ← B.coords_basis j, hsub (B.basis j),
          hsub (LA.bracket x (LA.bracket y (B.basis j)))]
      have h1 : I.mem (LA.bracket x (LA.bracket y (B.basis j))) := by
        rw [LieAlgebra.bracket_skew LA x, ← LieAlgebra.neg_one_smul LA]
        exact I.smul_mem (-1) (I.bracket_mem (LA.bracket y (B.basis j)) hxI)
      have h2 : I.mem (LA.bracket y (LA.bracket x (LA.bracket y (B.basis j)))) :=
        I.bracket_mem y h1
      have h3 : LA.bracket x (LA.bracket y (LA.bracket x (LA.bracket y (B.basis j)))) = LA.zero :=
        hIab hxI h2
      rw [h3, coords_zero]
    have hij := congrFun hvec i
    rw [mulVec_basisVec, vzero_apply] at hij
    exact hij
  exact matTrace_eq_zero_of_sq_zero d M hMsq

theorem sumLie_zero_const {L : Type} (LA : LieAlgebra K L) :
    ∀ (m : Nat), sumLie LA (fun (_ : Fin m) => LA.zero) = LA.zero
  | 0 => rfl
  | m + 1 => by
    change LA.add LA.zero (sumLie LA (fun _ => LA.zero)) = LA.zero
    rw [sumLie_zero_const LA m, LA.zero_add]

theorem killingFormNonDegenerate_implies_perfect {L : Type} (LA : LieAlgebra K L)
    (hK : KillingFormNonDegenerate (K := K) LA) : IsPerfectLie (K := K) LA := by
  have hnoab := killingFormNonDegenerate_implies_no_abelian_ideal LA hK
  rcases hK with ⟨d, B, hnondeg⟩
  let Kmat : Mat K d := fun i j => killingForm B (B.basis i) (B.basis j)
  have hKmat_inj : ∀ f : Vec K d, (∀ j : Fin d, dot f (fun i => Kmat i j) = 0) → f = vzero K d := by
    intro f hf
    let x := sumLie LA (fun i => LA.smul (f i) (B.basis i))
    have hfx : B.coords x = f := by
      funext k
      rw [coords_sumLie]
      rw [sumFin_single k (fun i => B.coords (LA.smul (f i) (B.basis i)) k)]
      · rw [B.coords_linear_smul, B.coords_basis, smul_apply, basisVec_apply]
        simp [Field.mul_one]
      · intro i hi
        rw [B.coords_linear_smul, B.coords_basis, smul_apply, basisVec_apply]
        simp [hi.symm, Field.mul_zero]
    have hx0 : x = LA.zero := by
      apply hnondeg x
      intro y
      have h1 : killingForm B x y = killingForm B x (sumLie LA (fun j => LA.smul (B.coords y j) (B.basis j))) :=
        congrArg (killingForm B x) (B.sum_coords y)
      rw [h1, killingForm_sumLie_right]
      have hterm : ∀ j : Fin d, killingForm B x (LA.smul (B.coords y j) (B.basis j)) = 0 := by
        intro j
        rw [killingForm_smul_right]
        have hxj : killingForm B x (B.basis j) = 0 := by
          dsimp only [x]
          rw [killingForm_symm, killingForm_sumLie_right]
          have hdot : dot f (fun i => Kmat i j) = 0 := hf j
          rw [← hdot]
          apply sumFin_congr; intro i
          rw [killingForm_smul_right, killingForm_symm]
        rw [hxj, Field.mul_zero]
      have : (fun j => killingForm B x (LA.smul (B.coords y j) (B.basis j))) = fun _ => 0 :=
        funext hterm
      rw [this, sumFin_zero]
    rw [← hfx, hx0, coords_zero]
  obtain ⟨Kinv, hKright, _⟩ := span_eq_top_implies_invertible Kmat hKmat_inj
  let brList : List (Vec K d) :=
    (List.finRange d).flatMap (fun i => (List.finRange d).map (fun j => B.coords (LA.bracket (B.basis i) (B.basis j))))
  have hbrList_span : ∀ v ∈ brList, InBracketSpan LA (sumLie LA (fun k => LA.smul (v k) (B.basis k))) := by
    intro v hv
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨i, _, hj⟩
    rw [List.mem_map] at hj
    rcases hj with ⟨j, _, rfl⟩
    rw [← B.sum_coords (LA.bracket (B.basis i) (B.basis j))]
    exact InBracketSpan.bracket (B.basis i) (B.basis j)
  have hinSpan_br : ∀ y : Vec K d, inSpan brList y →
      InBracketSpan LA (sumLie LA (fun k => LA.smul (y k) (B.basis k))) := by
    have gen : ∀ (M : List (Vec K d)),
        (∀ v ∈ M, InBracketSpan LA (sumLie LA (fun k => LA.smul (v k) (B.basis k)))) →
        ∀ z : Vec K d, inSpan M z →
          InBracketSpan LA (sumLie LA (fun k => LA.smul (z k) (B.basis k))) := by
      intro M hM z hz
      induction M generalizing z with
      | nil =>
        rw [inSpan_nil_iff] at hz
        have h0 : sumLie LA (fun k => LA.smul (z k) (B.basis k)) = LA.zero := by
          have : (fun k => LA.smul (z k) (B.basis k)) = fun _ => LA.zero := by
            funext k; rw [hz, vzero_apply, LA.zero_smul]
          rw [this]
          exact sumLie_zero_const LA d
        rw [h0]; exact InBracketSpan.zero
      | cons v vs ih =>
        rcases hz with ⟨c, u, hu, rfl⟩
        have hv_in := hM v (List.Mem.head _)
        have hu_in := ih (fun w hw => hM w (List.Mem.tail _ hw)) u hu
        have heq : sumLie LA (fun k => LA.smul (vadd (smul c v) u k) (B.basis k)) =
            LA.add (LA.smul c (sumLie LA (fun k => LA.smul (v k) (B.basis k))))
                   (sumLie LA (fun k => LA.smul (u k) (B.basis k))) := by
          have hlin : ∀ (m : Nat) (f g : Fin m → L),
              sumLie LA (fun k => LA.add (f k) (g k)) = LA.add (sumLie LA f) (sumLie LA g) := by
            intro m f g
            induction m with
            | zero => exact (LA.zero_add LA.zero).symm
            | succ m ihm =>
              change LA.add (LA.add (f 0) (g 0)) (sumLie LA (fun k => LA.add (f k.succ) (g k.succ))) =
                LA.add (LA.add (f 0) (sumLie LA (fun k => f k.succ)))
                       (LA.add (g 0) (sumLie LA (fun k => g k.succ)))
              rw [ihm]
              calc LA.add (LA.add (f 0) (g 0)) (LA.add (sumLie LA (fun k => f k.succ)) (sumLie LA (fun k => g k.succ)))
                _ = LA.add (f 0) (LA.add (g 0) (LA.add (sumLie LA (fun k => f k.succ)) (sumLie LA (fun k => g k.succ)))) := by rw [LA.add_assoc]
                _ = LA.add (f 0) (LA.add (LA.add (g 0) (sumLie LA (fun k => f k.succ))) (sumLie LA (fun k => g k.succ))) := by rw [← LA.add_assoc (g 0)]
                _ = LA.add (f 0) (LA.add (LA.add (sumLie LA (fun k => f k.succ)) (g 0)) (sumLie LA (fun k => g k.succ))) := by rw [LA.add_comm (g 0)]
                _ = LA.add (f 0) (LA.add (sumLie LA (fun k => f k.succ)) (LA.add (g 0) (sumLie LA (fun k => g k.succ)))) := by rw [LA.add_assoc]
                _ = LA.add (LA.add (f 0) (sumLie LA (fun k => f k.succ))) (LA.add (g 0) (sumLie LA (fun k => g k.succ))) := by rw [← LA.add_assoc]
          have hsm : ∀ (m : Nat) (f : Fin m → L),
              sumLie LA (fun k => LA.smul c (f k)) = LA.smul c (sumLie LA f) := by
            intro m f
            induction m with
            | zero => exact (LA.smul_zero c).symm
            | succ m ihm =>
              change LA.add (LA.smul c (f 0)) (sumLie LA (fun k => LA.smul c (f k.succ))) =
                LA.smul c (LA.add (f 0) (sumLie LA (fun k => f k.succ)))
              rw [ihm, LA.smul_add]
          have h1 : (fun k => LA.smul (vadd (smul c v) u k) (B.basis k)) =
              fun k => LA.add (LA.smul c (LA.smul (v k) (B.basis k))) (LA.smul (u k) (B.basis k)) := by
            funext k
            rw [vadd_apply, smul_apply, LA.add_smul, LA.mul_smul]
          rw [h1, hlin, hsm]
        rw [heq]
        exact InBracketSpan.add (InBracketSpan.smul c hv_in) hu_in
    intro y hy
    exact gen brList hbrList_span y hy
  intro x
  rw [B.sum_coords x]
  rcases mem_span_or_separating_functional d brList (B.coords x) with hsp | ⟨f, hfL, hfx⟩
  · exact hinSpan_br (B.coords x) hsp
  · exfalso
    let g := mulVec Kinv f
    let z := sumLie LA (fun i => LA.smul (g i) (B.basis i))
    have hKf : ∀ j : Fin d, killingForm B z (B.basis j) = f j := by
      intro j
      dsimp only [z]
      rw [killingForm_symm, killingForm_sumLie_right]
      have hmul : mulVec Kmat g = f := by
        dsimp only [g]
        rw [← mulVec_matMul, hKright, mulVec_matId]
      have hj := congrFun hmul j
      rw [← hj]
      unfold mulVec
      apply sumFin_congr; intro i
      rw [killingForm_smul_right, Field.mul_comm']
    have hKall : ∀ y : L, killingForm B z y = dot f (B.coords y) := by
      intro y
      have h1 : killingForm B z y = killingForm B z (sumLie LA (fun j => LA.smul (B.coords y j) (B.basis j))) :=
        congrArg (killingForm B z) (B.sum_coords y)
      rw [h1, killingForm_sumLie_right]
      unfold dot
      apply sumFin_congr; intro j
      rw [killingForm_smul_right, hKf j, Field.mul_comm']
    have hcent : ∀ i : Fin d, LA.bracket z (B.basis i) = LA.zero := by
      intro i
      apply hnondeg
      intro y
      have h1 : killingForm B (LA.bracket z (B.basis i)) y =
          killingForm B (LA.bracket z (B.basis i)) (sumLie LA (fun j => LA.smul (B.coords y j) (B.basis j))) :=
        congrArg (killingForm B (LA.bracket z (B.basis i))) (B.sum_coords y)
      rw [h1, killingForm_sumLie_right]
      have hterm : ∀ j : Fin d, killingForm B (LA.bracket z (B.basis i)) (LA.smul (B.coords y j) (B.basis j)) = 0 := by
        intro j
        rw [killingForm_smul_right, killingForm_assoc, hKall]
        have hmem : B.coords (LA.bracket (B.basis i) (B.basis j)) ∈ brList := by
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_map]
          exact ⟨j, List.mem_finRange j, rfl⟩
        rw [hfL _ hmem, Field.mul_zero]
      have : (fun j => killingForm B (LA.bracket z (B.basis i)) (LA.smul (B.coords y j) (B.basis j))) = fun _ => 0 :=
        funext hterm
      rw [this, sumFin_zero]
    have hcent_all : ∀ w : L, LA.bracket w z = LA.zero := by
      intro w
      rw [LieAlgebra.bracket_skew LA w z]
      have hzw : LA.bracket z w = LA.zero := by
        have h1 : LA.bracket z w = LA.bracket z (sumLie LA (fun i => LA.smul (B.coords w i) (B.basis i))) :=
          congrArg (LA.bracket z) (B.sum_coords w)
        rw [h1, bracket_sumLie_right]
        have hsum0 : ∀ (m : Nat) (q : Fin m → L), (∀ k, q k = LA.zero) → sumLie LA q = LA.zero := by
          intro m q hq
          induction m with
          | zero => rfl
          | succ m ihm =>
            change LA.add (q 0) (sumLie LA (fun k => q k.succ)) = LA.zero
            rw [hq 0, ihm _ (fun k => hq k.succ), LA.zero_add]
        apply hsum0
        intro i
        rw [LA.bracket_smul_right, hcent i, LA.smul_zero]
      rw [hzw, ← LieAlgebra.neg_one_smul LA LA.zero, LA.smul_zero]
    let Zideal : LieIdeal (K := K) LA :=
      { mem := fun u => ∃ c : K, u = LA.smul c z
        zero_mem := ⟨0, (LA.zero_smul z).symm⟩
        add_mem := @fun u v ⟨c1, h1⟩ ⟨c2, h2⟩ => ⟨c1 + c2, by rw [h1, h2, LA.add_smul]⟩
        smul_mem := @fun c u ⟨c1, h1⟩ => ⟨c * c1, by rw [h1, LA.mul_smul]⟩
        bracket_mem := @fun w u ⟨c1, h1⟩ => ⟨0, by rw [h1, LA.bracket_smul_right, hcent_all w, LA.smul_zero, LA.zero_smul]⟩ }
    have hZ_ab : IsAbelianIdeal (K := K) LA Zideal := by
      intro u v ⟨c1, h1⟩ ⟨c2, h2⟩
      rw [h1, h2, LA.bracket_smul_right, hcent_all, LA.smul_zero]
    have hz0 : z = LA.zero := hnoab Zideal hZ_ab z ⟨1, (LA.one_smul z).symm⟩
    have hf0 : dot f (B.coords x) = 0 := by
      rw [← hKall x, hz0, killingForm_symm, killingForm_zero_right]
    exact hfx hf0

end LieAlgebras

section EvolutionAlgebras

variable {K : Type} [Field K]

def evoMul {n : Nat} (ω : Mat K n) (x y : Vec K n) : Vec K n :=
  fun k => sumFin (fun i => (x i * y i) * ω i k)

theorem evoMul_comm {n : Nat} (ω : Mat K n) (x y : Vec K n) :
    evoMul ω x y = evoMul ω y x := by
  funext k; unfold evoMul
  apply sumFin_congr; intro i
  rw [Field.mul_comm' (x i) (y i)]

theorem evoMul_vadd_left {n : Nat} (ω : Mat K n) (x y z : Vec K n) :
    evoMul ω (vadd x y) z = vadd (evoMul ω x z) (evoMul ω y z) := by
  funext k; unfold evoMul; rw [vadd_apply, ← sumFin_add]
  apply sumFin_congr; intro i
  rw [vadd_apply, Field.right_distrib, Field.right_distrib]

theorem evoMul_vadd_right {n : Nat} (ω : Mat K n) (x y z : Vec K n) :
    evoMul ω x (vadd y z) = vadd (evoMul ω x y) (evoMul ω x z) := by
  rw [evoMul_comm ω x (vadd y z), evoMul_vadd_left, evoMul_comm ω y x, evoMul_comm ω z x]

theorem evoMul_smul_left {n : Nat} (ω : Mat K n) (c : K) (x y : Vec K n) :
    evoMul ω (smul c x) y = smul c (evoMul ω x y) := by
  funext k; unfold evoMul; rw [smul_apply, ← sumFin_mul_left]
  apply sumFin_congr; intro i
  rw [smul_apply, Field.mul_assoc' c (x i) (y i), Field.mul_assoc' c (x i * y i) (ω i k)]

theorem evoMul_smul_right {n : Nat} (ω : Mat K n) (c : K) (x y : Vec K n) :
    evoMul ω x (smul c y) = smul c (evoMul ω x y) := by
  rw [evoMul_comm ω x (smul c y), evoMul_smul_left, evoMul_comm ω y x]

theorem evoMul_basisVec {n : Nat} (ω : Mat K n) (i j : Fin n) :
    evoMul ω (basisVec i) (basisVec j) = if i = j then ω i else vzero K n := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    funext k; unfold evoMul
    rw [sumFin_single i (fun r => (basisVec (K := K) i r * basisVec (K := K) i r) * ω r k)]
    · simp [Field.one_mul']
    · intro r hr; simp [hr, Field.zero_mul]
  · simp only [hij, ↓reduceIte]
    funext k; unfold evoMul; rw [vzero_apply]
    have h0 : (fun r : Fin n => (basisVec (K := K) i r * basisVec (K := K) j r) * ω r k) = fun _ => 0 := by
      funext r
      by_cases hri : r = i
      · subst hri; simp [hij, Field.mul_zero, Field.zero_mul]
      · simp [hri, Field.zero_mul]
    rw [h0, sumFin_zero]

def IsDerivation {n : Nat} (ω : Mat K n) (D : Mat K n) : Prop :=
  ∀ x y : Vec K n,
    mulVec D (evoMul ω x y) = vadd (evoMul ω (mulVec D x) y) (evoMul ω x (mulVec D y))

theorem isDerivation_iff {n : Nat} (ω : Mat K n) (D : Mat K n) :
    IsDerivation ω D ↔
      (∀ i k : Fin n, i ≠ k → vadd (smul (D k i) (ω k)) (smul (D i k) (ω i)) = vzero K n) ∧
      (∀ i : Fin n, mulVec D (ω i) = smul ((1 + 1 : K) * D i i) (ω i)) := by
  constructor
  · intro hD
    constructor
    · intro i k hik
      have h := hD (basisVec i) (basisVec k)
      have hL : evoMul ω (basisVec i) (basisVec k) = vzero K n := by
        rw [evoMul_basisVec]
        simp [hik]
      rw [hL, mulVec_vzero] at h
      have h1 : evoMul ω (mulVec D (basisVec i)) (basisVec k) = smul (D k i) (ω k) := by
        funext m; unfold evoMul
        rw [mulVec_basisVec, sumFin_single k (fun r => (D r i * basisVec (K := K) k r) * ω r m)]
        · simp [Field.mul_one]
        · intro r hr; simp [hr, Field.mul_zero, Field.zero_mul]
      have h2 : evoMul ω (basisVec i) (mulVec D (basisVec k)) = smul (D i k) (ω i) := by
        funext m; unfold evoMul
        rw [mulVec_basisVec, sumFin_single i (fun r => (basisVec (K := K) i r * D r k) * ω r m)]
        · simp [Field.one_mul']
        · intro r hr; simp [hr, Field.zero_mul]
      rw [h1, h2] at h
      exact h.symm
    · intro i
      have h := hD (basisVec i) (basisVec i)
      have hL : evoMul ω (basisVec i) (basisVec i) = ω i := by
        rw [evoMul_basisVec]; simp
      have h1 : evoMul ω (mulVec D (basisVec i)) (basisVec i) = smul (D i i) (ω i) := by
        funext m; unfold evoMul
        rw [mulVec_basisVec, sumFin_single i (fun r => (D r i * basisVec (K := K) i r) * ω r m)]
        · simp [Field.mul_one]
        · intro r hr; simp [hr, Field.mul_zero, Field.zero_mul]
      have h2 : evoMul ω (basisVec i) (mulVec D (basisVec i)) = smul (D i i) (ω i) := by
        rw [evoMul_comm, h1]
      rw [hL, h1, h2] at h
      rw [h]
      funext m
      simp only [vadd_apply, smul_apply]
      have hd : D i i + D i i = (1 + 1 : K) * D i i := by
        rw [Field.right_distrib, Field.one_mul']
      rw [← Field.right_distrib, hd]
  · rintro ⟨hoff, hdiag⟩ x y
    funext m
    have hLHS : mulVec D (evoMul ω x y) m =
        sumFin (fun i => (x i * y i) * mulVec D (ω i) m) := by
      unfold mulVec evoMul
      have h1 : sumFin (fun k => D m k * sumFin (fun i => (x i * y i) * ω i k)) =
          sumFin (fun k => sumFin (fun i => (x i * y i) * (D m k * ω i k))) := by
        apply sumFin_congr; intro k
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        calc D m k * ((x i * y i) * ω i k)
          _ = (D m k * (x i * y i)) * ω i k := by rw [← Field.mul_assoc']
          _ = ((x i * y i) * D m k) * ω i k := by rw [Field.mul_comm' (D m k)]
          _ = (x i * y i) * (D m k * ω i k) := by rw [Field.mul_assoc']
      rw [h1, sumFin_comm]
      apply sumFin_congr; intro i
      exact sumFin_mul_left (x i * y i) (fun k => D m k * ω i k)
    have hRHS1 : evoMul ω (mulVec D x) y m =
        sumFin (fun i => x i * sumFin (fun k => y k * (D k i * ω k m))) := by
      unfold evoMul mulVec
      have h1 : sumFin (fun k => (sumFin (fun i => D k i * x i) * y k) * ω k m) =
          sumFin (fun k => sumFin (fun i => x i * (y k * (D k i * ω k m)))) := by
        apply sumFin_congr; intro k
        rw [← sumFin_mul_right, ← sumFin_mul_right]
        apply sumFin_congr; intro i
        calc ((D k i * x i) * y k) * ω k m
          _ = ((x i * D k i) * y k) * ω k m := by rw [Field.mul_comm' (D k i) (x i)]
          _ = (x i * (D k i * y k)) * ω k m := by rw [Field.mul_assoc' (x i)]
          _ = x i * ((D k i * y k) * ω k m) := by rw [Field.mul_assoc']
          _ = x i * ((y k * D k i) * ω k m) := by rw [Field.mul_comm' (D k i) (y k)]
          _ = x i * (y k * (D k i * ω k m)) := by rw [Field.mul_assoc']
      rw [h1, sumFin_comm]
      apply sumFin_congr; intro i
      exact sumFin_mul_left (x i) (fun k => y k * (D k i * ω k m))
    have hRHS2 : evoMul ω x (mulVec D y) m =
        sumFin (fun i => x i * sumFin (fun k => y k * (D i k * ω i m))) := by
      unfold evoMul mulVec
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left, ← sumFin_mul_right, ← sumFin_mul_left]
      apply sumFin_congr; intro k
      calc (x i * (D i k * y k)) * ω i m
        _ = x i * ((D i k * y k) * ω i m) := by rw [Field.mul_assoc']
        _ = x i * ((y k * D i k) * ω i m) := by rw [Field.mul_comm' (D i k) (y k)]
        _ = x i * (y k * (D i k * ω i m)) := by rw [Field.mul_assoc']
    rw [hLHS, vadd_apply, hRHS1, hRHS2, ← sumFin_add]
    apply sumFin_congr; intro i
    have hsum_k : sumFin (fun k => y k * (D k i * ω k m)) + sumFin (fun k => y k * (D i k * ω i m)) =
        sumFin (fun k => y k * (D k i * ω k m + D i k * ω i m)) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro k
      exact (Field.left_distrib' (y k) _ _).symm
    rw [← Field.left_distrib', hsum_k]
    rw [sumFin_single i (fun k => y k * (D k i * ω k m + D i k * ω i m))]
    · rw [hdiag i, smul_apply]
      calc (x i * y i) * (((1 + 1 : K) * D i i) * ω i m)
        _ = x i * (y i * (((1 + 1 : K) * D i i) * ω i m)) := by rw [Field.mul_assoc']
        _ = x i * (y i * (D i i * ω i m + D i i * ω i m)) := by
            congr 2; rw [Field.right_distrib, Field.one_mul', Field.right_distrib]
    · intro k hk
      have h0 := congrFun (hoff i k hk.symm) m
      simp only [vadd_apply, smul_apply, vzero_apply] at h0
      rw [Field.add_comm'] at h0
      rw [Field.add_comm' (D k i * ω k m) (D i k * ω i m), h0, Field.mul_zero]

theorem matAdd_comm {n : Nat} (A B : Mat K n) : matAdd A B = matAdd B A :=
  funext fun i => funext fun j => Field.add_comm' (A i j) (B i j)

theorem matAdd_assoc {n : Nat} (A B C : Mat K n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) :=
  funext fun i => funext fun j => Field.add_assoc' (A i j) (B i j) (C i j)

theorem matMul_add_left {n : Nat} (A B C : Mat K n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; unfold matMul matAdd; rw [← sumFin_add]
  apply sumFin_congr; intro k; exact Field.left_distrib' (A i k) (B k j) (C k j)

theorem matMul_add_right {n : Nat} (A B C : Mat K n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; unfold matMul matAdd; rw [← sumFin_add]
  apply sumFin_congr; intro k; exact Field.right_distrib (A i k) (B i k) (C k j)

theorem matMul_smul_left {n : Nat} (c : K) (A B : Mat K n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j; unfold matMul matSmul; rw [← sumFin_mul_left]
  apply sumFin_congr; intro k; exact Field.mul_assoc' c (A i k) (B k j)

theorem matMul_smul_right {n : Nat} (c : K) (A B : Mat K n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  funext i j; unfold matMul matSmul; rw [← sumFin_mul_left]
  apply sumFin_congr; intro k
  calc A i k * (c * B k j)
    _ = (A i k * c) * B k j := by rw [← Field.mul_assoc']
    _ = (c * A i k) * B k j := by rw [Field.mul_comm' (A i k) c]
    _ = c * (A i k * B k j) := by rw [Field.mul_assoc']

theorem add_sub_add_cancel_4 (a b c d : K) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Field.sub_eq_add_neg, Field.neg_add, Field.sub_eq_add_neg, Field.sub_eq_add_neg]
  calc (a + b) + (-c + -d)
    _ = a + (b + (-c + -d)) := by rw [Field.add_assoc']
    _ = a + ((b + -c) + -d) := by rw [← Field.add_assoc' b]
    _ = a + ((-c + b) + -d) := by rw [Field.add_comm' b (-c)]
    _ = a + (-c + (b + -d)) := by rw [Field.add_assoc']
    _ = (a + -c) + (b + -d) := by rw [← Field.add_assoc']

theorem swap4 (p q r s : K) : ((p + q) + (r + s)) = ((p + r) + (q + s)) := by
  calc ((p + q) + (r + s))
    _ = p + (q + (r + s)) := by rw [Field.add_assoc']
    _ = p + ((q + r) + s) := by rw [← Field.add_assoc' q]
    _ = p + ((r + q) + s) := by rw [Field.add_comm' q r]
    _ = p + (r + (q + s)) := by rw [Field.add_assoc']
    _ = (p + r) + (q + s) := by rw [← Field.add_assoc']

theorem jacobi_cancel_6 (a b c d e f : K) :
    (((a - b) - (c - d)) + ((c - e) - (f - b))) + ((f - d) - (a - e)) = 0 := by
  have hsub2 : ∀ x y z w : K, (x - y) - (z - w) = (x + -y) + (-z + w) := by
    intro x y z w
    rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
  rw [hsub2 a b c d, hsub2 c e f b, hsub2 f d a e]
  have hcancel_pair : ∀ x y z : K, (x + -y) + (y + z) = x + z := by
    intro x y z
    rw [Field.add_assoc' x (-y) (y + z), ← Field.add_assoc' (-y) y z, Field.neg_add_cancel, Field.zero_add']
  have h1 : ((a + -b) + (-c + d)) + ((c + -e) + (-f + b)) = (a + -e) + (d + -f) := by
    calc ((a + -b) + (-c + d)) + ((c + -e) + (-f + b))
      _ = ((a + -b) + (d + -c)) + ((c + -e) + (b + -f)) := by
          rw [Field.add_comm' (-c) d, Field.add_comm' (-f) b]
      _ = ((a + -b) + (b + -f)) + ((d + -c) + (c + -e)) := by
          calc ((a + -b) + (d + -c)) + ((c + -e) + (b + -f))
            _ = ((a + -b) + (d + -c)) + ((b + -f) + (c + -e)) := by rw [Field.add_comm' (c + -e) (b + -f)]
            _ = ((a + -b) + (b + -f)) + ((d + -c) + (c + -e)) := swap4 _ _ _ _
      _ = (a + -f) + (d + -e) := by rw [hcancel_pair a b (-f), hcancel_pair d c (-e)]
      _ = (a + d) + (-f + -e) := swap4 a (-f) d (-e)
      _ = (a + d) + (-e + -f) := by rw [Field.add_comm' (-f) (-e)]
      _ = (a + -e) + (d + -f) := (swap4 a (-e) d (-f)).symm
  rw [h1]
  calc ((a + -e) + (d + -f)) + ((f + -d) + (-a + e))
    _ = ((a + -e) + (-a + e)) + ((d + -f) + (f + -d)) := by
        rw [Field.add_comm' (f + -d) (-a + e)]
        exact swap4 (a + -e) (d + -f) (-a + e) (f + -d)
    _ = ((a + -e) + (e + -a)) + ((d + -f) + (f + -d)) := by rw [Field.add_comm' (-a) e]
    _ = (a + -a) + (d + -d) := by rw [hcancel_pair a e (-a), hcancel_pair d f (-d)]
    _ = 0 := by rw [Field.add_neg_cancel, Field.add_neg_cancel, Field.zero_add']

def MatLieAlgebra (K : Type) [Field K] (n : Nat) : LieAlgebra K (Mat K n) where
  zero := fun _ _ => 0
  add := matAdd
  neg := matNeg
  smul := matSmul
  bracket := matBracket
  add_assoc := matAdd_assoc
  add_comm := matAdd_comm
  zero_add A := funext fun i => funext fun j => Field.zero_add' (A i j)
  add_left_neg A := funext fun i => funext fun j => Field.neg_add_cancel (A i j)
  smul_zero c := funext fun i => funext fun j => Field.mul_zero c
  zero_smul A := funext fun i => funext fun j => Field.zero_mul (A i j)
  one_smul A := funext fun i => funext fun j => Field.one_mul' (A i j)
  smul_add c A B := funext fun i => funext fun j => Field.left_distrib' c (A i j) (B i j)
  add_smul a b A := funext fun i => funext fun j => Field.right_distrib a b (A i j)
  mul_smul a b A := funext fun i => funext fun j => Field.mul_assoc' a b (A i j)
  bracket_add_left A B C := by
    unfold matBracket
    rw [matMul_add_right, matMul_add_left]
    funext i j
    exact add_sub_add_cancel_4 _ _ _ _
  bracket_add_right A B C := by
    unfold matBracket
    rw [matMul_add_left, matMul_add_right]
    funext i j
    exact add_sub_add_cancel_4 _ _ _ _
  bracket_smul_left c A B := by
    unfold matBracket
    rw [matMul_smul_left, matMul_smul_right]
    funext i j; simp only [matSub, matSmul]; exact (Field.mul_sub c _ _).symm
  bracket_smul_right c A B := by
    unfold matBracket
    rw [matMul_smul_right, matMul_smul_left]
    funext i j; simp only [matSub, matSmul]; exact (Field.mul_sub c _ _).symm
  bracket_self A := funext fun i => funext fun j => Field.sub_self (matMul A A i j)
  jacobi A B C := by
    unfold matBracket
    rw [matMul_matSub_left, matMul_matSub_left, matMul_matSub_left,
        matMul_matSub_right, matMul_matSub_right, matMul_matSub_right]
    simp only [matMul_assoc]
    funext i j
    exact jacobi_cancel_6 _ _ _ _ _ _

def subLieAlgebra {L : Type} (LA : LieAlgebra K L) (P : L → Prop)
    (h0 : P LA.zero)
    (hadd : ∀ {x y}, P x → P y → P (LA.add x y))
    (hneg : ∀ {x}, P x → P (LA.neg x))
    (hsmul : ∀ (c : K) {x}, P x → P (LA.smul c x))
    (hbr : ∀ {x y}, P x → P y → P (LA.bracket x y)) :
    LieAlgebra K {x : L // P x} where
  zero := ⟨LA.zero, h0⟩
  add x y := ⟨LA.add x.1 y.1, hadd x.2 y.2⟩
  neg x := ⟨LA.neg x.1, hneg x.2⟩
  smul c x := ⟨LA.smul c x.1, hsmul c x.2⟩
  bracket x y := ⟨LA.bracket x.1 y.1, hbr x.2 y.2⟩
  add_assoc x y z := Subtype.ext (LA.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (LA.add_comm x.1 y.1)
  zero_add x := Subtype.ext (LA.zero_add x.1)
  add_left_neg x := Subtype.ext (LA.add_left_neg x.1)
  smul_zero c := Subtype.ext (LA.smul_zero c)
  zero_smul x := Subtype.ext (LA.zero_smul x.1)
  one_smul x := Subtype.ext (LA.one_smul x.1)
  smul_add c x y := Subtype.ext (LA.smul_add c x.1 y.1)
  add_smul a b x := Subtype.ext (LA.add_smul a b x.1)
  mul_smul a b x := Subtype.ext (LA.mul_smul a b x.1)
  bracket_add_left x y z := Subtype.ext (LA.bracket_add_left x.1 y.1 z.1)
  bracket_add_right x y z := Subtype.ext (LA.bracket_add_right x.1 y.1 z.1)
  bracket_smul_left c x y := Subtype.ext (LA.bracket_smul_left c x.1 y.1)
  bracket_smul_right c x y := Subtype.ext (LA.bracket_smul_right c x.1 y.1)
  bracket_self x := Subtype.ext (LA.bracket_self x.1)
  jacobi x y z := Subtype.ext (LA.jacobi x.1 y.1 z.1)

theorem cancel_der_bracket (a b c d e f : K) :
    ((a + b) + (c + d)) - ((c + e) + (f + b)) = (a - f) + (d - e) := by
  rw [Field.add_comm' c e, Field.add_comm' f b]
  rw [add_sub_add_cancel_4 (a + b) (c + d) (e + c) (b + f)]
  rw [add_sub_add_cancel_4 a b e c, add_sub_add_cancel_4 c d b f]
  rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg]
  calc ((a + -e) + (b + -c)) + ((c + -b) + (d + -f))
    _ = ((a + -e) + (d + -f)) + ((b + -c) + (c + -b)) := by
        rw [Field.add_comm' (c + -b) (d + -f)]
        exact swap4 (a + -e) (b + -c) (d + -f) (c + -b)
    _ = ((a + -e) + (d + -f)) + 0 := by
        congr 1
        calc (b + -c) + (c + -b)
          _ = (b + (-c + c)) + -b := by
              rw [Field.add_assoc' b (-c) (c + -b), ← Field.add_assoc' (-c) c (-b), ← Field.add_assoc' b]
          _ = b + -b := by rw [Field.neg_add_cancel, Field.add_zero]
          _ = 0 := Field.add_neg_cancel b
    _ = (a + -e) + (d + -f) := Field.add_zero _
    _ = (a + d) + (-e + -f) := swap4 a (-e) d (-f)
    _ = (a + d) + (-f + -e) := by rw [Field.add_comm' (-e) (-f)]
    _ = (a + -f) + (d + -e) := (swap4 a (-f) d (-e)).symm

theorem mulVec_matAdd {n : Nat} (A B : Mat K n) (v : Vec K n) :
    mulVec (matAdd A B) v = vadd (mulVec A v) (mulVec B v) := by
  funext i; unfold mulVec matAdd; rw [vadd_apply, ← sumFin_add]
  apply sumFin_congr; intro j; exact Field.right_distrib _ _ _

theorem mulVec_matNeg {n : Nat} (A : Mat K n) (v : Vec K n) :
    mulVec (matNeg A) v = vneg (mulVec A v) := by
  funext i; unfold mulVec matNeg; rw [vneg_apply, ← sumFin_neg]
  apply sumFin_congr; intro j; exact Field.neg_mul _ _

theorem mulVec_matSmul {n : Nat} (c : K) (A : Mat K n) (v : Vec K n) :
    mulVec (matSmul c A) v = smul c (mulVec A v) := by
  funext i; unfold mulVec matSmul; rw [smul_apply, ← sumFin_mul_left]
  apply sumFin_congr; intro j; exact Field.mul_assoc' _ _ _

theorem mulVec_matBracket {n : Nat} (A B : Mat K n) (v : Vec K n) :
    mulVec (matBracket A B) v = vsub (mulVec A (mulVec B v)) (mulVec B (mulVec A v)) := by
  funext i
  change mulVec (matSub (matMul A B) (matMul B A)) v i =
    mulVec A (mulVec B v) i - mulVec B (mulVec A v) i
  have hsub : mulVec (matSub (matMul A B) (matMul B A)) v i =
      mulVec (matMul A B) v i - mulVec (matMul B A) v i := by
    unfold mulVec matSub; rw [← sumFin_sub]
    apply sumFin_congr; intro j; exact Field.sub_mul _ _ _
  rw [hsub, mulVec_matMul, mulVec_matMul]

def DerLieAlg {n : Nat} (ω : Mat K n) : LieAlgebra K {D : Mat K n // IsDerivation ω D} :=
  subLieAlgebra (MatLieAlgebra K n) (IsDerivation ω)
    (fun x y => by
      change mulVec (fun _ _ => (0 : K)) (evoMul ω x y) =
        vadd (evoMul ω (mulVec (fun _ _ => (0 : K)) x) y) (evoMul ω x (mulVec (fun _ _ => (0 : K)) y))
      have hz : ∀ v : Vec K n, mulVec (fun _ _ => (0 : K)) v = vzero K n := by
        intro v; funext i; unfold mulVec; rw [vzero_apply]
        have : (fun j : Fin n => (0 : K) * v j) = fun _ => 0 := funext (fun j => Field.zero_mul _)
        rw [this, sumFin_zero]
      rw [hz, hz, hz]
      funext k; unfold evoMul; simp only [vadd_apply, vzero_apply]
      have h0L : (fun i : Fin n => ((0 : K) * y i) * ω i k) = fun _ => 0 :=
        funext (fun i => by rw [Field.zero_mul, Field.zero_mul])
      have h0R : (fun i : Fin n => (x i * (0 : K)) * ω i k) = fun _ => 0 :=
        funext (fun i => by rw [Field.mul_zero, Field.zero_mul])
      rw [h0L, h0R, sumFin_zero, Field.add_zero])
    (@fun A B hA hB x y => by
      change mulVec (matAdd A B) (evoMul ω x y) =
        vadd (evoMul ω (mulVec (matAdd A B) x) y) (evoMul ω x (mulVec (matAdd A B) y))
      rw [mulVec_matAdd, mulVec_matAdd, mulVec_matAdd, evoMul_vadd_left, evoMul_vadd_right, hA x y, hB x y]
      funext m; simp only [vadd_apply]
      exact (swap4 _ _ _ _).symm)
    (@fun A hA x y => by
      change mulVec (matNeg A) (evoMul ω x y) =
        vadd (evoMul ω (mulVec (matNeg A) x) y) (evoMul ω x (mulVec (matNeg A) y))
      have hevoL : ∀ u v : Vec K n, evoMul ω (vneg u) v = vneg (evoMul ω u v) := by
        intro u v; funext i; unfold evoMul; rw [vneg_apply, ← sumFin_neg]
        apply sumFin_congr; intro j; rw [vneg_apply, Field.neg_mul, Field.neg_mul]
      have hevoR : ∀ u v : Vec K n, evoMul ω u (vneg v) = vneg (evoMul ω u v) := by
        intro u v; rw [evoMul_comm, hevoL, evoMul_comm]
      rw [mulVec_matNeg, mulVec_matNeg, mulVec_matNeg, hevoL, hevoR, hA x y]
      funext m; simp only [vneg_apply, vadd_apply]; exact Field.neg_add _ _)
    (@fun c A hA x y => by
      change mulVec (matSmul c A) (evoMul ω x y) =
        vadd (evoMul ω (mulVec (matSmul c A) x) y) (evoMul ω x (mulVec (matSmul c A) y))
      rw [mulVec_matSmul, mulVec_matSmul, mulVec_matSmul, evoMul_smul_left, evoMul_smul_right, hA x y]
      funext m; simp only [smul_apply, vadd_apply]; exact Field.left_distrib' _ _ _)
    (@fun A B hA hB x y => by
      change mulVec (matBracket A B) (evoMul ω x y) =
        vadd (evoMul ω (mulVec (matBracket A B) x) y) (evoMul ω x (mulVec (matBracket A B) y))
      have hevo_subL : ∀ u v w : Vec K n,
          evoMul ω (vsub u v) w = vsub (evoMul ω u w) (evoMul ω v w) := by
        intro u v w; funext m; unfold evoMul; rw [vsub_apply, ← sumFin_sub]
        apply sumFin_congr; intro i
        rw [vsub_apply, Field.sub_mul, Field.sub_mul]
      have hevo_subR : ∀ u v w : Vec K n,
          evoMul ω u (vsub v w) = vsub (evoMul ω u v) (evoMul ω u w) := by
        intro u v w; rw [evoMul_comm ω u (vsub v w), hevo_subL, evoMul_comm ω v u, evoMul_comm ω w u]
      rw [mulVec_matBracket, mulVec_matBracket, mulVec_matBracket, hevo_subL, hevo_subR,
          hB x y, hA x y, mulVec_vadd, mulVec_vadd,
          hA (mulVec B x) y, hA x (mulVec B y), hB (mulVec A x) y, hB x (mulVec A y)]
      funext m
      simp only [vsub_apply, vadd_apply]
      rw [evoMul_comm ω (mulVec B x) (mulVec A y), evoMul_comm ω (mulVec A x) (mulVec B y)]
      rw [swap4 (evoMul ω (mulVec B (mulVec A x)) y m) (evoMul ω (mulVec B y) (mulVec A x) m)
          (evoMul ω (mulVec A y) (mulVec B x) m) (evoMul ω x (mulVec B (mulVec A y)) m),
          Field.add_comm' (evoMul ω (mulVec B (mulVec A x)) y m + evoMul ω (mulVec A y) (mulVec B x) m)
          (evoMul ω (mulVec B y) (mulVec A x) m + evoMul ω x (mulVec B (mulVec A y)) m)]
      exact cancel_der_bracket (evoMul ω (mulVec A (mulVec B x)) y m)
        (evoMul ω (mulVec A y) (mulVec B x) m) (evoMul ω (mulVec B y) (mulVec A x) m)
        (evoMul ω x (mulVec A (mulVec B y)) m)
        (evoMul ω x (mulVec B (mulVec A y)) m) (evoMul ω (mulVec B (mulVec A x)) y m))

theorem mulVec_der_zero_row {n : Nat} {ω : Mat K n} {D : Mat K n} (hD : IsDerivation ω D)
    {i : Fin n} (hi : ω i = vzero K n) :
    ∀ k : Fin n, ω k ≠ vzero K n → D k i = 0 := by
  intro k hk
  by_cases hik : i = k
  · subst hik; exact False.elim (hk hi)
  · have hoff := (isDerivation_iff ω D).mp hD |>.1 i k hik
    rw [hi] at hoff
    have heq : smul (D k i) (ω k) = vzero K n := by
      funext m
      have hm := congrFun hoff m
      simpa [Field.mul_zero, Field.add_zero] using hm
    apply Classical.byContradiction
    intro hne
    apply hk
    funext m
    have hm := congrFun heq m
    rw [smul_apply, vzero_apply] at hm
    rcases Field.mul_eq_zero hm with h0 | h0
    · exact False.elim (hne h0)
    · exact h0

open Classical in
theorem no_abelian_ideal_implies_nondeg {n : Nat} (ω : Mat K n)
    (hnoab : HasNoNonzeroAbelianIdeal (K := K) (DerLieAlg ω)) :
    ∀ i : Fin n, ω i ≠ vzero K n := by
  intro i0 hi0
  let v : Fin n → Vec K n := fun j => if ω j = vzero K n then basisVec j else ω j
  let isAnn : Vec K n → Prop := fun z => ∀ k : Fin n, ω k ≠ vzero K n → z k = 0
  have hAnn_add : ∀ {x y}, isAnn x → isAnn y → isAnn (vadd x y) := by
    intro x y hx hy k hk
    rw [vadd_apply, hx k hk, hy k hk, Field.zero_add']
  have hAnn_smul : ∀ (c : K) {x}, isAnn x → isAnn (smul c x) := by
    intro c x hx k hk
    rw [smul_apply, hx k hk, Field.mul_zero]
  have hAnn_der : ∀ (D : Mat K n), IsDerivation ω D → ∀ {z}, isAnn z → isAnn (mulVec D z) := by
    intro D hD z hz k hk
    unfold mulVec
    have h0 : (fun j => D k j * z j) = fun _ => 0 := by
      funext j
      by_cases hj : ω j = vzero K n
      · rw [mulVec_der_zero_row hD hj k hk, Field.zero_mul]
      · rw [hz j hj, Field.mul_zero]
    rw [h0, sumFin_zero]
  have hAnn_basis : isAnn (basisVec i0) := by
    intro k hk
    by_cases hki : k = i0
    · subst hki; exact False.elim (hk hi0)
    · simp [hki]
  have hA2_der : ∀ (D : Mat K n), IsDerivation ω D → ∀ i : Fin n,
      ∃ c : K, mulVec D (ω i) = smul c (ω i) := by
    intro D hD i
    exact ⟨(1 + 1 : K) * D i i, ((isDerivation_iff ω D).mp hD).2 i⟩
  by_cases hex : ∃ lam : Vec K n, lam ≠ vzero K n ∧ ∀ j : Fin n, dot lam (v j) = 0
  · rcases hex with ⟨lam, hlam_ne, hlam_orth⟩
    have hlam_omega : ∀ j : Fin n, dot lam (ω j) = 0 := by
      intro j
      by_cases hj : ω j = vzero K n
      · rw [hj, dot_comm, dot_zero_left]
      · have hvj : v j = ω j := by simp [v, hj]
        rw [← hvj]
        exact hlam_orth j
    have hlam_ann : ∀ {z}, isAnn z → dot lam z = 0 := by
      intro z hz
      unfold dot
      have h0 : (fun j => lam j * z j) = fun _ => 0 := by
        funext j
        by_cases hj : ω j = vzero K n
        · have hvj : v j = basisVec j := by simp [v, hj]
          have hdot := hlam_orth j
          rw [hvj, dot_basisVec_right] at hdot
          rw [hdot, Field.zero_mul]
        · rw [hz j hj, Field.mul_zero]
      rw [h0, sumFin_zero]
    let P : {D : Mat K n // IsDerivation ω D} → Prop := fun D =>
      (∀ j : Fin n, mulVec D.1 (ω j) = vzero K n) ∧
      (∀ z : Vec K n, isAnn z → mulVec D.1 z = vzero K n) ∧
      (∀ x : Vec K n, isAnn (mulVec D.1 x))
    have hP0 : P (DerLieAlg ω).zero := by
      have hz0 : ∀ u : Vec K n, mulVec (DerLieAlg ω).zero.1 u = vzero K n := by
        intro u; funext r; change sumFin (fun j => (0 : K) * u j) = 0
        have : (fun j : Fin n => (0 : K) * u j) = fun _ => 0 := funext (fun j => Field.zero_mul _)
        rw [this, sumFin_zero]
      refine ⟨fun j => hz0 (ω j), fun z _ => hz0 z, fun x k _ => ?_⟩
      rw [hz0 x, vzero_apply]
    have hPadd : ∀ {A B}, P A → P B → P ((DerLieAlg ω).add A B) := by
      intro A B hA hB
      have hmv : ∀ u, mulVec ((DerLieAlg ω).add A B).1 u = vadd (mulVec A.1 u) (mulVec B.1 u) :=
        fun u => mulVec_matAdd A.1 B.1 u
      refine ⟨fun j => ?_, fun z hz => ?_, fun x => ?_⟩
      · rw [hmv, hA.1 j, hB.1 j]; funext r; simp [Field.zero_add']
      · rw [hmv, hA.2.1 z hz, hB.2.1 z hz]; funext r; simp [Field.zero_add']
      · rw [hmv]; exact hAnn_add (hA.2.2 x) (hB.2.2 x)
    have hPsmul : ∀ (c : K) {A}, P A → P ((DerLieAlg ω).smul c A) := by
      intro c A hA
      have hmv : ∀ u, mulVec ((DerLieAlg ω).smul c A).1 u = smul c (mulVec A.1 u) :=
        fun u => mulVec_matSmul c A.1 u
      refine ⟨fun j => ?_, fun z hz => ?_, fun x => ?_⟩
      · rw [hmv, hA.1 j]; funext r; simp [Field.mul_zero]
      · rw [hmv, hA.2.1 z hz]; funext r; simp [Field.mul_zero]
      · rw [hmv]; exact hAnn_smul c (hA.2.2 x)
    have hPbr : ∀ (X : {D : Mat K n // IsDerivation ω D}) {A}, P A →
        P ((DerLieAlg ω).bracket X A) := by
      intro X A hA
      have hmv : ∀ u, mulVec ((DerLieAlg ω).bracket X A).1 u =
          vsub (mulVec X.1 (mulVec A.1 u)) (mulVec A.1 (mulVec X.1 u)) :=
        fun u => mulVec_matBracket X.1 A.1 u
      refine ⟨fun j => ?_, fun z hz => ?_, fun x => ?_⟩
      · rw [hmv, hA.1 j, mulVec_vzero]
        obtain ⟨c, hc⟩ := hA2_der X.1 X.2 j
        rw [hc, mulVec_smul, hA.1 j]
        funext r; simp [Field.mul_zero, Field.sub_self]
      · rw [hmv, hA.2.1 z hz, mulVec_vzero, hA.2.1 _ (hAnn_der X.1 X.2 hz)]
        funext r; simp [Field.sub_self]
      · rw [hmv]
        have h1 := hAnn_der X.1 X.2 (hA.2.2 x)
        have h2 := hA.2.2 (mulVec X.1 x)
        intro k hk
        rw [vsub_apply, h1 k hk, h2 k hk, Field.sub_self]
    let I : LieIdeal (K := K) (DerLieAlg ω) :=
      { mem := P
        zero_mem := hP0
        add_mem := hPadd
        smul_mem := hPsmul
        bracket_mem := hPbr }
    have hIab : IsAbelianIdeal (K := K) (DerLieAlg ω) I := by
      intro A B hA hB
      apply Subtype.ext
      funext r c
      have hmv : mulVec (matBracket A.1 B.1) (basisVec c) r =
          mulVec A.1 (mulVec B.1 (basisVec c)) r - mulVec B.1 (mulVec A.1 (basisVec c)) r := by
        rw [mulVec_matBracket, vsub_apply]
      have h1 := hA.2.1 _ (hB.2.2 (basisVec c))
      have h2 := hB.2.1 _ (hA.2.2 (basisVec c))
      have h0 : matBracket A.1 B.1 r c = 0 := by
        have := congrFun (mulVec_basisVec (matBracket A.1 B.1) c) r
        rw [← this, hmv, h1, h2, vzero_apply, Field.sub_self]
      exact h0
    let D0mat : Mat K n := fun r c => basisVec i0 r * lam c
    have hD0_mv : ∀ x : Vec K n, mulVec D0mat x = smul (dot lam x) (basisVec i0) := by
      intro x; funext r
      rw [smul_apply, Field.mul_comm' (dot lam x) (basisVec (K := K) i0 r)]
      unfold mulVec D0mat dot
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro c
      exact Field.mul_assoc' (basisVec (K := K) i0 r) (lam c) (x c)
    have hD0_der : IsDerivation ω D0mat := by
      intro x y
      rw [hD0_mv, hD0_mv, hD0_mv]
      have hxy : dot lam (evoMul ω x y) = 0 := by
        unfold dot evoMul
        have hswap : sumFin (fun k => lam k * sumFin (fun i => (x i * y i) * ω i k)) =
            sumFin (fun i => (x i * y i) * dot lam (ω i)) := by
          have h1 : sumFin (fun k => lam k * sumFin (fun i => (x i * y i) * ω i k)) =
              sumFin (fun k => sumFin (fun i => (x i * y i) * (lam k * ω i k))) := by
            apply sumFin_congr; intro k; rw [← sumFin_mul_left]
            apply sumFin_congr; intro i
            calc lam k * ((x i * y i) * ω i k)
              _ = (lam k * (x i * y i)) * ω i k := by rw [← Field.mul_assoc']
              _ = ((x i * y i) * lam k) * ω i k := by rw [Field.mul_comm' (lam k)]
              _ = (x i * y i) * (lam k * ω i k) := by rw [Field.mul_assoc']
          rw [h1, sumFin_comm]
          apply sumFin_congr; intro i
          exact sumFin_mul_left (x i * y i) (fun k => lam k * ω i k)
        rw [hswap]
        have h0 : (fun i => (x i * y i) * dot lam (ω i)) = fun _ => 0 := by
          funext i; rw [hlam_omega i, Field.mul_zero]
        rw [h0, sumFin_zero]
      have hevo0L : ∀ (a : K) (u : Vec K n), evoMul ω (smul a (basisVec i0)) u = vzero K n := by
        intro a u; funext k; unfold evoMul
        rw [vzero_apply, sumFin_single i0]
        · rw [smul_apply, basisVec_apply]; simp [hi0, Field.mul_zero]
        · intro r hr; rw [smul_apply, basisVec_apply]; simp [hr, Field.mul_zero, Field.zero_mul]
      have hevo0R : ∀ (a : K) (u : Vec K n), evoMul ω u (smul a (basisVec i0)) = vzero K n := by
        intro a u; rw [evoMul_comm]; exact hevo0L a u
      rw [hxy, hevo0L (dot lam x) y, hevo0R (dot lam y) x]
      funext r; simp [Field.zero_mul, Field.add_zero]
    let D0 : {D : Mat K n // IsDerivation ω D} := ⟨D0mat, hD0_der⟩
    have hD0_mem : P D0 := by
      refine ⟨fun j => ?_, fun z hz => ?_, fun x => ?_⟩
      · rw [hD0_mv, hlam_omega j]; funext r; simp [Field.zero_mul]
      · rw [hD0_mv, hlam_ann hz]; funext r; simp [Field.zero_mul]
      · rw [hD0_mv]; exact hAnn_smul _ hAnn_basis
    have hD0_zero := hnoab I hIab D0 hD0_mem
    have hD0_mat_zero : D0mat = fun _ _ => 0 := congrArg Subtype.val hD0_zero
    apply hlam_ne
    funext c
    have hc := congrFun (congrFun hD0_mat_zero i0) c
    change basisVec (K := K) i0 i0 * lam c = 0 at hc
    simpa [Field.one_mul'] using hc
  · have hspan : ∀ f : Vec K n, (∀ j : Fin n, dot f (v j) = 0) → f = vzero K n := by
      intro f hf
      apply Classical.byContradiction
      intro hne
      exact hex ⟨f, hne, hf⟩
    let M : Mat K n := fun i j => v j i
    obtain ⟨Minv, hMright, hMleft⟩ := span_eq_top_implies_invertible M hspan
    let PZ : Mat K n := fun i j => if i = j then (if ω i = vzero K n then 1 else 0) else 0
    let piZ : Mat K n := matMul (matMul M PZ) Minv
    have hpiZ_mul_M : ∀ u : Vec K n, mulVec piZ (mulVec M u) = mulVec M (mulVec PZ u) := by
      intro u
      dsimp only [piZ]
      rw [← mulVec_matMul, matMul_assoc (matMul M PZ) Minv M,
          matMul_assoc M PZ (matMul Minv M), hMleft, matMul_one_right, mulVec_matMul]
    have hpiZ_mv_vj : ∀ j : Fin n, mulVec piZ (v j) = if ω j = vzero K n then v j else vzero K n := by
      intro j
      have hvj : v j = mulVec M (basisVec j) := by
        funext i; rw [mulVec_basisVec]
      rw [hvj, hpiZ_mul_M]
      have hPZ : mulVec PZ (basisVec j) = if ω j = vzero K n then basisVec j else vzero K n := by
        funext i
        rw [mulVec_basisVec]
        by_cases hωj : ω j = vzero K n
        · by_cases hij : i = j <;> simp [PZ, hij, hωj]
        · by_cases hij : i = j <;> simp [PZ, hij, hωj]
      rw [hPZ]
      by_cases hωj : ω j = vzero K n
      · simp [hωj]
      · simp [hωj, mulVec_vzero]
    have hpiZ_omega : ∀ j : Fin n, mulVec piZ (ω j) = vzero K n := by
      intro j
      by_cases hj : ω j = vzero K n
      · rw [hj, mulVec_vzero]
      · have hvj : v j = ω j := by simp [v, hj]
        rw [← hvj, hpiZ_mv_vj j]
        simp [hj]
    have hpiZ_ann : ∀ {z}, isAnn z → mulVec piZ z = z := by
      intro z hz
      have hz_sum : z = mulVec M (fun j => if ω j = vzero K n then z j else 0) := by
        funext i; unfold mulVec M
        rw [sumFin_single i (fun j => v j i * (if ω j = vzero K n then z j else 0))]
        · by_cases hi : ω i = vzero K n
          · have hvi : v i = basisVec i := by simp [v, hi]
            rw [hvi, basisVec_apply]; simp [hi, Field.one_mul']
          · simp [hi, hz i hi, Field.mul_zero]
        · intro j hj
          by_cases hωj : ω j = vzero K n
          · have hvj : v j = basisVec j := by simp [v, hωj]
            rw [hvj, basisVec_apply]; simp [hj.symm, Field.zero_mul]
          · simp [hωj, Field.mul_zero]
      rw [hz_sum, hpiZ_mul_M]
      congr 1
      funext j
      unfold mulVec PZ
      rw [sumFin_single j]
      · by_cases hωj : ω j = vzero K n
        · simp [hωj, Field.one_mul']
        · simp [hωj, Field.zero_mul]
      · intro k hk; simp [hk.symm, Field.zero_mul]
    have hpiZ_img : ∀ x : Vec K n, isAnn (mulVec piZ x) := by
      intro x
      have hx : x = mulVec M (mulVec Minv x) := by
        rw [← mulVec_matMul, hMright, mulVec_matId]
      have h1 : mulVec piZ x = mulVec M (mulVec PZ (mulVec Minv x)) := by
        calc mulVec piZ x
          _ = mulVec piZ (mulVec M (mulVec Minv x)) := congrArg (mulVec piZ) hx
          _ = mulVec M (mulVec PZ (mulVec Minv x)) := hpiZ_mul_M (mulVec Minv x)
      rw [h1]
      intro k hk
      change sumFin (fun j => M k j * mulVec PZ (mulVec Minv x) j) = 0
      have h0 : (fun j => M k j * mulVec PZ (mulVec Minv x) j) = fun _ => 0 := by
        funext j
        by_cases hωj : ω j = vzero K n
        · have hvj : v j = basisVec j := by simp [v, hωj]
          by_cases hjk : j = k
          · subst hjk; exact False.elim (hk hωj)
          · change v j k * mulVec PZ (mulVec Minv x) j = 0
            rw [hvj, basisVec_apply]; simp [Ne.symm hjk, Field.zero_mul]
        · have hrow0 : mulVec PZ (mulVec Minv x) j = 0 := by
            change sumFin (fun l => PZ j l * mulVec Minv x l) = 0
            have hfun : (fun l => PZ j l * mulVec Minv x l) = fun _ => 0 := by
              funext l; simp [PZ, hωj, Field.zero_mul]
            rw [hfun, sumFin_zero]
          rw [hrow0, Field.mul_zero]
      rw [h0, sumFin_zero]
    have hpiZ_der : IsDerivation ω piZ := by
      intro x y
      have hxy : mulVec piZ (evoMul ω x y) = vzero K n := by
        funext m; unfold mulVec evoMul
        have hswap : sumFin (fun k => piZ m k * sumFin (fun i => (x i * y i) * ω i k)) =
            sumFin (fun i => (x i * y i) * mulVec piZ (ω i) m) := by
          have h1 : sumFin (fun k => piZ m k * sumFin (fun i => (x i * y i) * ω i k)) =
              sumFin (fun k => sumFin (fun i => (x i * y i) * (piZ m k * ω i k))) := by
            apply sumFin_congr; intro k; rw [← sumFin_mul_left]
            apply sumFin_congr; intro i
            calc piZ m k * ((x i * y i) * ω i k)
              _ = (piZ m k * (x i * y i)) * ω i k := by rw [← Field.mul_assoc']
              _ = ((x i * y i) * piZ m k) * ω i k := by rw [Field.mul_comm' (piZ m k)]
              _ = (x i * y i) * (piZ m k * ω i k) := by rw [Field.mul_assoc']
          rw [h1, sumFin_comm]
          apply sumFin_congr; intro i
          exact sumFin_mul_left (x i * y i) (fun k => piZ m k * ω i k)
        rw [hswap]
        have h0 : (fun i => (x i * y i) * mulVec piZ (ω i) m) = fun _ => 0 := by
          funext i; rw [hpiZ_omega i, vzero_apply, Field.mul_zero]
        rw [h0, sumFin_zero, vzero_apply]
      have hAnn_evoL : ∀ {z}, isAnn z → ∀ u, evoMul ω z u = vzero K n := by
        intro z hz u; funext m; unfold evoMul
        have h0 : (fun i => (z i * u i) * ω i m) = fun _ => 0 := by
          funext i
          by_cases hi : ω i = vzero K n
          · rw [hi, vzero_apply, Field.mul_zero]
          · rw [hz i hi, Field.zero_mul, Field.zero_mul]
        rw [h0, sumFin_zero, vzero_apply]
      have hAnn_evoR : ∀ u {z}, isAnn z → evoMul ω u z = vzero K n := by
        intro u z hz; rw [evoMul_comm]; exact hAnn_evoL hz u
      rw [hxy, hAnn_evoL (hpiZ_img x), hAnn_evoR x (hpiZ_img y)]
      funext m; simp [Field.add_zero]
    let piZD : {D : Mat K n // IsDerivation ω D} := ⟨piZ, hpiZ_der⟩
    have hcomm : ∀ D : {D : Mat K n // IsDerivation ω D},
        (DerLieAlg ω).bracket D piZD = (DerLieAlg ω).zero := by
      intro D
      apply Subtype.ext
      have hcomm_vec : ∀ x : Vec K n, mulVec D.1 (mulVec piZ x) = mulVec piZ (mulVec D.1 x) := by
        intro x
        let u := mulVec Minv x
        let uA : Vec K n := fun j => if ω j = vzero K n then 0 else u j
        let uZ : Vec K n := fun j => if ω j = vzero K n then u j else 0
        have hu : u = vadd uA uZ := by
          funext j; simp only [uA, uZ, vadd_apply]
          by_cases hj : ω j = vzero K n <;> simp [hj, Field.zero_add', Field.add_zero]
        have hx : x = vadd (mulVec M uA) (mulVec M uZ) := by
          have h1 : x = mulVec M u := by dsimp only [u]; rw [← mulVec_matMul, hMright, mulVec_matId]
          rw [h1, hu, mulVec_vadd]
        have hMZ_ann : isAnn (mulVec M uZ) := by
          intro k hk
          unfold mulVec M
          have h0 : (fun j => v j k * uZ j) = fun _ => 0 := by
            funext j
            by_cases hj : ω j = vzero K n
            · have hvj : v j = basisVec j := by simp [v, hj]
              by_cases hjk : j = k
              · subst hjk; exact False.elim (hk hj)
              · rw [hvj, basisVec_apply]; simp [Ne.symm hjk, Field.zero_mul]
            · simp [uZ, hj, Field.mul_zero]
          rw [h0, sumFin_zero]
        have hpiZ_MA : mulVec piZ (mulVec M uA) = vzero K n := by
          rw [hpiZ_mul_M]
          have hPZ_uA : mulVec PZ uA = vzero K n := by
            funext i; unfold mulVec PZ
            rw [sumFin_single i]
            · by_cases hi : ω i = vzero K n
              · simp [uA, hi, Field.mul_zero]
              · simp [hi, Field.zero_mul]
            · intro j hj; simp [hj.symm, Field.zero_mul]
          rw [hPZ_uA, mulVec_vzero]
        have hpiZ_DMA : mulVec piZ (mulVec D.1 (mulVec M uA)) = vzero K n := by
          have hmv : mulVec D.1 (mulVec M uA) =
              fun r => sumFin (fun j => uA j * mulVec D.1 (v j) r) := by
            funext r
            have h1 : mulVec M uA = fun k => sumFin (fun j => uA j * v j k) := by
              funext k; unfold mulVec M
              apply sumFin_congr; intro j; exact Field.mul_comm' _ _
            change sumFin (fun k => D.1 r k * mulVec M uA k) = _
            rw [h1]
            have hswap : sumFin (fun k => D.1 r k * sumFin (fun j => uA j * v j k)) =
                sumFin (fun j => uA j * sumFin (fun k => D.1 r k * v j k)) := by
              have h2 : sumFin (fun k => D.1 r k * sumFin (fun j => uA j * v j k)) =
                  sumFin (fun k => sumFin (fun j => uA j * (D.1 r k * v j k))) := by
                apply sumFin_congr; intro k; rw [← sumFin_mul_left]
                apply sumFin_congr; intro j
                calc D.1 r k * (uA j * v j k)
                  _ = (D.1 r k * uA j) * v j k := by rw [← Field.mul_assoc']
                  _ = (uA j * D.1 r k) * v j k := by rw [Field.mul_comm' (D.1 r k)]
                  _ = uA j * (D.1 r k * v j k) := by rw [Field.mul_assoc']
              rw [h2, sumFin_comm]
              apply sumFin_congr; intro j
              exact sumFin_mul_left (uA j) (fun k => D.1 r k * v j k)
            exact hswap
          funext i
          rw [vzero_apply]
          change sumFin (fun r => piZ i r * mulVec D.1 (mulVec M uA) r) = 0
          rw [hmv]
          have hswap2 : sumFin (fun r => piZ i r * sumFin (fun j => uA j * mulVec D.1 (v j) r)) =
              sumFin (fun j => uA j * mulVec piZ (mulVec D.1 (v j)) i) := by
            have h2 : sumFin (fun r => piZ i r * sumFin (fun j => uA j * mulVec D.1 (v j) r)) =
                sumFin (fun r => sumFin (fun j => uA j * (piZ i r * mulVec D.1 (v j) r))) := by
              apply sumFin_congr; intro r; rw [← sumFin_mul_left]
              apply sumFin_congr; intro j
              calc piZ i r * (uA j * mulVec D.1 (v j) r)
                _ = (piZ i r * uA j) * mulVec D.1 (v j) r := by rw [← Field.mul_assoc']
                _ = (uA j * piZ i r) * mulVec D.1 (v j) r := by rw [Field.mul_comm' (piZ i r)]
                _ = uA j * (piZ i r * mulVec D.1 (v j) r) := by rw [Field.mul_assoc']
            rw [h2, sumFin_comm]
            apply sumFin_congr; intro j
            exact sumFin_mul_left (uA j) (fun r => piZ i r * mulVec D.1 (v j) r)
          rw [hswap2]
          have h0 : (fun j => uA j * mulVec piZ (mulVec D.1 (v j)) i) = fun _ => 0 := by
            funext j
            by_cases hj : ω j = vzero K n
            · simp [uA, hj, Field.zero_mul]
            · have hvj : v j = ω j := by simp [v, hj]
              obtain ⟨c, hc⟩ := hA2_der D.1 D.2 j
              rw [hvj, hc, mulVec_smul, hpiZ_omega j, smul_apply, vzero_apply, Field.mul_zero, Field.mul_zero]
          rw [h0, sumFin_zero]
        have hLHS : mulVec D.1 (mulVec piZ x) = mulVec D.1 (mulVec M uZ) := by
          have h1 := congrArg (mulVec piZ) hx
          rw [mulVec_vadd, hpiZ_MA, hpiZ_ann hMZ_ann] at h1
          have h2 : vadd (vzero K n) (mulVec M uZ) = mulVec M uZ := by
            funext i; simp [Field.zero_add']
          rw [h2] at h1
          rw [h1]
        have hRHS : mulVec piZ (mulVec D.1 x) = mulVec D.1 (mulVec M uZ) := by
          have h1 := congrArg (fun t => mulVec piZ (mulVec D.1 t)) hx
          rw [mulVec_vadd, mulVec_vadd, hpiZ_DMA, hpiZ_ann (hAnn_der D.1 D.2 hMZ_ann)] at h1
          have h2 : vadd (vzero K n) (mulVec D.1 (mulVec M uZ)) = mulVec D.1 (mulVec M uZ) := by
            funext i; simp [Field.zero_add']
          rw [h2] at h1
          exact h1
        rw [hLHS, hRHS]
      funext r c
      change matBracket D.1 piZ r c = 0
      have hmv : mulVec (matBracket D.1 piZ) (basisVec c) r =
          mulVec D.1 (mulVec piZ (basisVec c)) r - mulVec piZ (mulVec D.1 (basisVec c)) r := by
        rw [mulVec_matBracket, vsub_apply]
      have := congrFun (mulVec_basisVec (matBracket D.1 piZ) c) r
      rw [← this, hmv, hcomm_vec (basisVec c), Field.sub_self]
    let Zpi : LieIdeal (K := K) (DerLieAlg ω) :=
      { mem := fun D => ∃ c : K, D = (DerLieAlg ω).smul c piZD
        zero_mem := ⟨0, ((DerLieAlg ω).zero_smul piZD).symm⟩
        add_mem := @fun A B ⟨c1, h1⟩ ⟨c2, h2⟩ => ⟨c1 + c2, by rw [h1, h2, (DerLieAlg ω).add_smul]⟩
        smul_mem := @fun c A ⟨c1, h1⟩ => ⟨c * c1, by rw [h1, (DerLieAlg ω).mul_smul]⟩
        bracket_mem := @fun X A ⟨c1, h1⟩ => ⟨0, by rw [h1, (DerLieAlg ω).bracket_smul_right, hcomm X, (DerLieAlg ω).smul_zero, (DerLieAlg ω).zero_smul]⟩ }
    have hZpi_ab : IsAbelianIdeal (K := K) (DerLieAlg ω) Zpi := by
      intro A B ⟨c1, h1⟩ ⟨c2, h2⟩
      rw [h1, h2, (DerLieAlg ω).bracket_smul_right, hcomm, (DerLieAlg ω).smul_zero]
    have hpiZ_zero := hnoab Zpi hZpi_ab piZD ⟨1, ((DerLieAlg ω).one_smul piZD).symm⟩
    have hpiZ_mat0 : piZ = fun _ _ => 0 := congrArg Subtype.val hpiZ_zero
    have h1 : mulVec piZ (basisVec i0) = basisVec i0 := hpiZ_ann hAnn_basis
    rw [hpiZ_mat0] at h1
    have h01 : (0 : K) = 1 := by
      have := congrFun h1 i0
      change sumFin (fun j => (0 : K) * basisVec (K := K) i0 j) = basisVec (K := K) i0 i0 at this
      have h0 : (fun j : Fin n => (0 : K) * basisVec (K := K) i0 j) = fun _ => 0 :=
        funext (fun j => Field.zero_mul _)
      rw [h0, sumFin_zero, basisVec_apply] at this; simp at this
      exact this
    exact Field.one_ne_zero' h01.symm

end EvolutionAlgebras

section DirectSumAndSO

variable {K : Type} [Field K]

def DirectSumLie {k : Nat} (L : Fin k → Type) (LA : (a : Fin k) → LieAlgebra K (L a)) :
    LieAlgebra K ((a : Fin k) → L a) where
  zero := fun a => (LA a).zero
  add f g := fun a => (LA a).add (f a) (g a)
  neg f := fun a => (LA a).neg (f a)
  smul c f := fun a => (LA a).smul c (f a)
  bracket f g := fun a => (LA a).bracket (f a) (g a)
  add_assoc f g h := funext (fun a => (LA a).add_assoc (f a) (g a) (h a))
  add_comm f g := funext (fun a => (LA a).add_comm (f a) (g a))
  zero_add f := funext (fun a => (LA a).zero_add (f a))
  add_left_neg f := funext (fun a => (LA a).add_left_neg (f a))
  smul_zero c := funext (fun a => (LA a).smul_zero c)
  zero_smul f := funext (fun a => (LA a).zero_smul (f a))
  one_smul f := funext (fun a => (LA a).one_smul (f a))
  smul_add c f g := funext (fun a => (LA a).smul_add c (f a) (g a))
  add_smul a b f := funext (fun idx => (LA idx).add_smul a b (f idx))
  mul_smul a b f := funext (fun idx => (LA idx).mul_smul a b (f idx))
  bracket_add_left f g h := funext (fun a => (LA a).bracket_add_left (f a) (g a) (h a))
  bracket_add_right f g h := funext (fun a => (LA a).bracket_add_right (f a) (g a) (h a))
  bracket_smul_left c f g := funext (fun a => (LA a).bracket_smul_left c (f a) (g a))
  bracket_smul_right c f g := funext (fun a => (LA a).bracket_smul_right c (f a) (g a))
  bracket_self f := funext (fun a => (LA a).bracket_self (f a))
  jacobi f g h := funext (fun a => (LA a).jacobi (f a) (g a) (h a))

def IsSkewMat {m : Nat} (A : Mat K m) : Prop :=
  ∀ i j : Fin m, A i j + A j i = 0

def soLieAlg (K : Type) [Field K] (m : Nat) : LieAlgebra K {A : Mat K m // IsSkewMat (K := K) A} :=
  subLieAlgebra (MatLieAlgebra K m) IsSkewMat
    (fun i j => Field.zero_add' 0)
    (@fun A B hA hB i j => by
      change (A i j + B i j) + (A j i + B j i) = 0
      rw [swap4 (A i j) (B i j) (A j i) (B j i), hA i j, hB i j, Field.zero_add'])
    (@fun A hA i j => by
      change -A i j + -A j i = 0
      rw [← Field.neg_add, hA i j, Field.neg_zero])
    (@fun c A hA i j => by
      change c * A i j + c * A j i = 0
      rw [← Field.left_distrib', hA i j, Field.mul_zero])
    (@fun A B hA hB i j => by
      change (matMul A B i j - matMul B A i j) + (matMul A B j i - matMul B A j i) = 0
      have h1 : matMul A B i j + matMul A B j i = matMul B A i j + matMul B A j i := by
        unfold matMul
        have hswap1 : sumFin (fun k => A j k * B k i) = sumFin (fun k => B i k * A k j) := by
          apply sumFin_congr; intro k
          have hAk : A j k = -A k j := by
            have := congrArg (fun x => x + -A k j) (hA j k)
            rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
            exact this
          have hBk : B k i = -B i k := by
            have := congrArg (fun x => x + -B i k) (hB k i)
            rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
            exact this
          rw [hAk, hBk, Field.neg_mul, Field.mul_neg, Field.neg_neg, Field.mul_comm']
        have hswap2 : sumFin (fun k => B j k * A k i) = sumFin (fun k => A i k * B k j) := by
          apply sumFin_congr; intro k
          have hBk : B j k = -B k j := by
            have := congrArg (fun x => x + -B k j) (hB j k)
            rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
            exact this
          have hAk : A k i = -A i k := by
            have := congrArg (fun x => x + -A i k) (hA k i)
            rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
            exact this
          rw [hBk, hAk, Field.neg_mul, Field.mul_neg, Field.neg_neg, Field.mul_comm']
        rw [hswap1, hswap2, Field.add_comm']
      rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg,
          swap4 (matMul A B i j) (-matMul B A i j) (matMul A B j i) (-matMul B A j i),
          ← Field.neg_add, ← Field.sub_eq_add_neg, h1, Field.sub_self])

def DirectSumSO (K : Type) [Field K] {k : Nat} (m : Fin k → Nat) :
    LieAlgebra K ((a : Fin k) → {A : Mat K (m a) // IsSkewMat (K := K) A}) :=
  DirectSumLie (fun a => {A : Mat K (m a) // IsSkewMat (K := K) A}) (fun a => soLieAlg K (m a))

def lieEquiv_trans {L₁ L₂ L₃ : Type}
    {LA₁ : LieAlgebra K L₁} {LA₂ : LieAlgebra K L₂} {LA₃ : LieAlgebra K L₃}
    (e₁ : LieEquiv K LA₁ LA₂) (e₂ : LieEquiv K LA₂ LA₃) : LieEquiv K LA₁ LA₃ where
  toFun x := e₂.toFun (e₁.toFun x)
  invFun z := e₁.invFun (e₂.invFun z)
  left_inv x := by rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by rw [e₁.right_inv, e₂.right_inv]
  map_add x y := by rw [e₁.map_add, e₂.map_add]
  map_smul c x := by rw [e₁.map_smul, e₂.map_smul]
  map_bracket x y := by rw [e₁.map_bracket, e₂.map_bracket]

def lieEquiv_directSum_congr {k : Nat} {L₁ L₂ : Fin k → Type}
    {LA₁ : (a : Fin k) → LieAlgebra K (L₁ a)}
    {LA₂ : (a : Fin k) → LieAlgebra K (L₂ a)}
    (e : ∀ a : Fin k, LieEquiv K (LA₁ a) (LA₂ a)) :
    LieEquiv K (DirectSumLie L₁ LA₁) (DirectSumLie L₂ LA₂) where
  toFun f a := (e a).toFun (f a)
  invFun g a := (e a).invFun (g a)
  left_inv f := funext (fun a => (e a).left_inv (f a))
  right_inv g := funext (fun a => (e a).right_inv (g a))
  map_add f g := funext (fun a => (e a).map_add (f a) (g a))
  map_smul c f := funext (fun a => (e a).map_smul c (f a))
  map_bracket f g := funext (fun a => (e a).map_bracket (f a) (g a))

theorem directSum_factor_no_abelian_ideal {k : Nat} {L : Fin k → Type}
    {LA : (a : Fin k) → LieAlgebra K (L a)}
    (hnoab : HasNoNonzeroAbelianIdeal (K := K) (DirectSumLie L LA))
    (a : Fin k) : HasNoNonzeroAbelianIdeal (K := K) (LA a) := by
  classical
  intro I hIab x hx
  let J : LieIdeal (K := K) (DirectSumLie L LA) :=
    { mem := fun f => I.mem (f a) ∧ ∀ b, b ≠ a → f b = (LA b).zero
      zero_mem := ⟨I.zero_mem, fun _ _ => rfl⟩
      add_mem := @fun f g ⟨hf, hfo⟩ ⟨hg, hgo⟩ =>
        ⟨I.add_mem hf hg, fun b hb => by
          change (LA b).add (f b) (g b) = (LA b).zero
          rw [hfo b hb, hgo b hb, (LA b).zero_add]⟩
      smul_mem := @fun c f ⟨hf, hfo⟩ =>
        ⟨I.smul_mem c hf, fun b hb => by
          change (LA b).smul c (f b) = (LA b).zero
          rw [hfo b hb, (LA b).smul_zero]⟩
      bracket_mem := @fun X f ⟨hf, hfo⟩ =>
        ⟨I.bracket_mem (X a) hf, fun b hb => by
          change (LA b).bracket (X b) (f b) = (LA b).zero
          rw [hfo b hb, LieAlgebra.bracket_zero_right]⟩ }
  have hJab : IsAbelianIdeal (K := K) (DirectSumLie L LA) J := by
    intro f g ⟨hf, hfo⟩ ⟨hg, hgo⟩
    funext b
    by_cases hba : b = a
    · subst hba; exact hIab hf hg
    · change (LA b).bracket (f b) (g b) = (LA b).zero
      rw [hfo b hba, LieAlgebra.bracket_zero_left]
  let fx : (b : Fin k) → L b := fun b => if h : b = a then h ▸ x else (LA b).zero
  have hfx : J.mem fx := by
    refine ⟨?_, fun b hb => by simp [fx, hb]⟩
    dsimp only [fx]
    simp only [↓reduceDIte]
    exact hx
  have h0 := hnoab J hJab fx hfx
  have ha0 := congrFun h0 a
  dsimp only [fx] at ha0
  simp only [↓reduceDIte] at ha0
  exact ha0

theorem lieEquiv_no_abelian_ideal {L₁ L₂ : Type}
    {LA₁ : LieAlgebra K L₁} {LA₂ : LieAlgebra K L₂}
    (e : LieEquiv K LA₁ LA₂)
    (hnoab : HasNoNonzeroAbelianIdeal (K := K) LA₁) :
    HasNoNonzeroAbelianIdeal (K := K) LA₂ := by
  intro I hIab y hy
  let J : LieIdeal (K := K) LA₁ :=
    { mem := fun x => I.mem (e.toFun x)
      zero_mem := by
        have h0 : e.toFun LA₁.zero = LA₂.zero := by
          have := e.map_smul 0 LA₁.zero
          rw [LA₁.zero_smul, LA₂.zero_smul] at this
          exact this
        rw [h0]; exact I.zero_mem
      add_mem := @fun x₁ x₂ h1 h2 => by rw [e.map_add]; exact I.add_mem h1 h2
      smul_mem := @fun c x h => by rw [e.map_smul]; exact I.smul_mem c h
      bracket_mem := @fun x₁ x₂ h2 => by rw [e.map_bracket]; exact I.bracket_mem (e.toFun x₁) h2 }
  have hJab : IsAbelianIdeal (K := K) LA₁ J := by
    intro x₁ x₂ h1 h2
    have hb : e.toFun (LA₁.bracket x₁ x₂) = LA₂.zero := by
      rw [e.map_bracket]; exact hIab h1 h2
    have h0 : e.toFun LA₁.zero = LA₂.zero := by
      have := e.map_smul 0 LA₁.zero
      rw [LA₁.zero_smul, LA₂.zero_smul] at this
      exact this
    rw [← h0] at hb
    have hinv := congrArg e.invFun hb
    rw [e.left_inv, e.left_inv] at hinv
    exact hinv
  have hx0 := hnoab J hJab (e.invFun y) (by change I.mem (e.toFun (e.invFun y)); rw [e.right_inv]; exact hy)
  have h0 : e.toFun LA₁.zero = LA₂.zero := by
    have := e.map_smul 0 LA₁.zero
    rw [LA₁.zero_smul, LA₂.zero_smul] at this
    exact this
  rw [← e.right_inv y, hx0, h0]

end DirectSumAndSO

section RayBlocks

open Classical in
section
variable {K : Type} [Field K]

def proportional {n : Nat} (ω : Mat K n) (i j : Fin n) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ω j = smul c (ω i)

theorem proportional_refl {n : Nat} (ω : Mat K n) (i : Fin n) : proportional ω i i :=
  ⟨1, Field.one_ne_zero', funext fun _m => (Field.one_mul' _).symm⟩

theorem proportional_symm {n : Nat} (ω : Mat K n) {i j : Fin n}
    (h : proportional ω i j) : proportional ω j i := by
  rcases h with ⟨c, hc, hij⟩
  refine ⟨1 / c, Field.mul_ne_zero Field.one_ne_zero' (Field.inv_ne_zero hc), ?_⟩
  funext m
  have hm := congrFun hij m
  rw [smul_apply] at hm
  rw [smul_apply, hm, ← Field.mul_assoc', Field.div_mul_cancel hc, Field.one_mul']

theorem proportional_trans {n : Nat} (ω : Mat K n) {i j k : Fin n}
    (hij : proportional ω i j) (hjk : proportional ω j k) : proportional ω i k := by
  rcases hij with ⟨c1, hc1, h1⟩
  rcases hjk with ⟨c2, hc2, h2⟩
  refine ⟨c2 * c1, Field.mul_ne_zero hc2 hc1, ?_⟩
  funext m
  have hm1 := congrFun h1 m
  have hm2 := congrFun h2 m
  rw [smul_apply, hm2, smul_apply, hm1, smul_apply, Field.mul_assoc']

noncomputable def rep {n : Nat} (ω : Mat K n) (i : Fin n) : Fin n :=
  ((List.finRange n).find? (fun j => decide (proportional ω i j))).getD i

theorem rep_prop {n : Nat} (ω : Mat K n) (i : Fin n) : proportional ω i (rep ω i) := by
  unfold rep
  cases hfind : (List.finRange n).find? (fun j => decide (proportional ω i j)) with
  | none => exact proportional_refl ω i
  | some j =>
    have hdec := List.find?_some hfind
    exact of_decide_eq_true hdec

theorem rep_eq_of_proportional {n : Nat} (ω : Mat K n) {i j : Fin n}
    (h : proportional ω i j) : rep ω i = rep ω j := by
  unfold rep
  have hfun : (fun r : Fin n => decide (proportional ω i r)) =
      (fun r : Fin n => decide (proportional ω j r)) := by
    funext r
    have hiff : proportional ω i r ↔ proportional ω j r :=
      ⟨fun hir => proportional_trans ω (proportional_symm ω h) hir,
       fun hjr => proportional_trans ω h hjr⟩
    simp [hiff]
  rw [hfun]
  cases hfind : (List.finRange n).find? (fun r => decide (proportional ω j r)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp [proportional_symm ω h] at hnone
  | some r => rfl

theorem rep_eq_iff {n : Nat} (ω : Mat K n) (i j : Fin n) :
    rep ω i = rep ω j ↔ proportional ω i j := by
  constructor
  · intro h
    have hi := rep_prop ω i
    have hj := rep_prop ω j
    rw [h] at hi
    exact proportional_trans ω hi (proportional_symm ω hj)
  · exact rep_eq_of_proportional ω

theorem rep_idem {n : Nat} (ω : Mat K n) (i : Fin n) : rep ω (rep ω i) = rep ω i :=
  (rep_eq_of_proportional ω (rep_prop ω i)).symm

noncomputable def blockScalar {n : Nat} (ω : Mat K n) (i : Fin n) : K :=
  Classical.choose (proportional_symm ω (rep_prop ω i))

theorem blockScalar_ne_zero {n : Nat} (ω : Mat K n) (i : Fin n) : blockScalar ω i ≠ 0 :=
  (Classical.choose_spec (proportional_symm ω (rep_prop ω i))).1

theorem omega_eq_smul_rep {n : Nat} (ω : Mat K n) (i : Fin n) :
    ω i = smul (blockScalar ω i) (ω (rep ω i)) :=
  (Classical.choose_spec (proportional_symm ω (rep_prop ω i))).2

noncomputable def repsList {n : Nat} (ω : Mat K n) : List (Fin n) :=
  (List.finRange n).filter (fun r => decide (rep ω r = r))

theorem mem_repsList {n : Nat} (ω : Mat K n) (r : Fin n) :
    r ∈ repsList ω ↔ rep ω r = r := by
  unfold repsList
  simp [List.mem_finRange]

def IsBlockSkew {n : Nat} (ω : Mat K n) (r : Fin n) (S : Mat K n) : Prop :=
  (∀ i j : Fin n, (rep ω i ≠ r ∨ rep ω j ≠ r) → S i j = 0) ∧
  (∀ i k : Fin n, rep ω i = r → rep ω k = r →
    blockScalar ω k * S k i + blockScalar ω i * S i k = 0)

def BlockU {n : Nat} (ω : Mat K n) (r : Fin n) (x : Vec K n) : Prop :=
  inSpan ((repsList ω).map (fun a i => if rep ω i = r then ω a i else 0)) x

def InBlockG {n : Nat} (ω : Mat K n) (r : Fin n) (S : Mat K n) : Prop :=
  IsBlockSkew ω r S ∧
  ∀ a : Fin n, rep ω a = a →
    mulVec S (fun i => if rep ω i = r then ω a i else 0) = vzero K n

noncomputable def blockGLieAlg {n : Nat} (ω : Mat K n) (r : Fin n) :
    LieAlgebra K {S : Mat K n // InBlockG ω r S} :=
  subLieAlgebra (MatLieAlgebra K n) (InBlockG ω r)
    (⟨⟨fun _ _ _ => rfl, fun i k _ _ => by
        change blockScalar ω k * 0 + blockScalar ω i * 0 = 0
        rw [Field.mul_zero, Field.mul_zero, Field.zero_add']⟩,
      fun a _ => by
        funext i; change mulVec (fun _ _ => 0) _ i = 0; unfold mulVec
        have : (fun j : Fin n => (0 : K) * (if rep ω j = r then ω a j else 0)) = fun _ => 0 :=
          funext (fun _ => Field.zero_mul _)
        rw [this, sumFin_zero]⟩)
    (@fun A B ⟨⟨hAsup, hAsk⟩, hAU⟩ ⟨⟨hBsup, hBSk⟩, hBU⟩ =>
      ⟨⟨fun i j hij => by change A i j + B i j = 0; rw [hAsup i j hij, hBsup i j hij, Field.zero_add'],
        fun i k hi hk => by
          change blockScalar ω k * (A k i + B k i) + blockScalar ω i * (A i k + B i k) = 0
          rw [Field.left_distrib', Field.left_distrib', swap4, hAsk i k hi hk, hBSk i k hi hk, Field.zero_add']⟩,
       fun a ha => by
         change mulVec (matAdd A B) _ = vzero K n
         rw [mulVec_matAdd, hAU a ha, hBU a ha]
         funext i; simp [Field.zero_add']⟩)
    (@fun A ⟨⟨hAsup, hAsk⟩, hAU⟩ =>
      ⟨⟨fun i j hij => by change -A i j = 0; rw [hAsup i j hij, Field.neg_zero],
        fun i k hi hk => by
          change blockScalar ω k * (-A k i) + blockScalar ω i * (-A i k) = 0
          rw [Field.mul_neg, Field.mul_neg, ← Field.neg_add, hAsk i k hi hk, Field.neg_zero]⟩,
       fun a ha => by
         change mulVec (matNeg A) _ = vzero K n
         rw [mulVec_matNeg, hAU a ha]
         funext i; simp [Field.neg_zero]⟩)
    (@fun c A ⟨⟨hAsup, hAsk⟩, hAU⟩ =>
      ⟨⟨fun i j hij => by change c * A i j = 0; rw [hAsup i j hij, Field.mul_zero],
        fun i k hi hk => by
          change blockScalar ω k * (c * A k i) + blockScalar ω i * (c * A i k) = 0
          have h1 : ∀ x y : K, x * (c * y) = c * (x * y) := fun x y => by
            rw [← Field.mul_assoc', Field.mul_comm' x c, Field.mul_assoc']
          rw [h1, h1, ← Field.left_distrib', hAsk i k hi hk, Field.mul_zero]⟩,
       fun a ha => by
         change mulVec (matSmul c A) _ = vzero K n
         rw [mulVec_matSmul, hAU a ha]
         funext i; simp [Field.mul_zero]⟩)
    (@fun A B ⟨⟨hAsup, hAsk⟩, hAU⟩ ⟨⟨hBsup, hBSk⟩, hBU⟩ => by
      have hbr_sup : ∀ i j : Fin n, (rep ω i ≠ r ∨ rep ω j ≠ r) → matBracket A B i j = 0 := by
        intro i j hij
        change sumFin (fun l => A i l * B l j) - sumFin (fun l => B i l * A l j) = 0
        rcases hij with hi | hj
        · have h1 : (fun l => A i l * B l j) = fun _ => 0 :=
            funext (fun l => by rw [hAsup i l (Or.inl hi), Field.zero_mul])
          have h2 : (fun l => B i l * A l j) = fun _ => 0 :=
            funext (fun l => by rw [hBsup i l (Or.inl hi), Field.zero_mul])
          rw [h1, h2, sumFin_zero, Field.sub_self]
        · have h1' : (fun l => A i l * B l j) = fun _ => 0 :=
            funext (fun l => by rw [hBsup l j (Or.inr hj), Field.mul_zero])
          have h2' : (fun l => B i l * A l j) = fun _ => 0 :=
            funext (fun l => by rw [hAsup l j (Or.inr hj), Field.mul_zero])
          rw [h1', h2', sumFin_zero, Field.sub_self]
      have hbr_sk : ∀ i k : Fin n, rep ω i = r → rep ω k = r →
          blockScalar ω k * matBracket A B k i + blockScalar ω i * matBracket A B i k = 0 := by
        intro i k hi hk
        change blockScalar ω k * (matMul A B k i - matMul B A k i) +
            blockScalar ω i * (matMul A B i k - matMul B A i k) = 0
        have hAB_eq : ∀ (X Y : Mat K n),
            (∀ a b, (rep ω a ≠ r ∨ rep ω b ≠ r) → X a b = 0) →
            (∀ a b, rep ω a = r → rep ω b = r → blockScalar ω b * X b a + blockScalar ω a * X a b = 0) →
            (∀ a b, (rep ω a ≠ r ∨ rep ω b ≠ r) → Y a b = 0) →
            (∀ a b, rep ω a = r → rep ω b = r → blockScalar ω b * Y b a + blockScalar ω a * Y a b = 0) →
            blockScalar ω k * matMul X Y k i = blockScalar ω i * matMul Y X i k := by
          intro X Y hXsup hXsk hYsup hYsk
          unfold matMul
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro l
          by_cases hl : rep ω l = r
          · have hXk : blockScalar ω k * X k l = -(blockScalar ω l * X l k) := by
              have := congrArg (fun z => z + -(blockScalar ω l * X l k)) (hXsk l k hl hk)
              rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
              exact this
            have hYi : blockScalar ω l * Y l i = -(blockScalar ω i * Y i l) := by
              have := congrArg (fun z => z + -(blockScalar ω i * Y i l)) (hYsk i l hi hl)
              rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
              exact this
            calc blockScalar ω k * (X k l * Y l i)
              _ = (blockScalar ω k * X k l) * Y l i := by rw [← Field.mul_assoc']
              _ = (-(blockScalar ω l * X l k)) * Y l i := by rw [hXk]
              _ = -((blockScalar ω l * X l k) * Y l i) := Field.neg_mul _ _
              _ = -((X l k * blockScalar ω l) * Y l i) := by
                  rw [Field.mul_comm' (blockScalar ω l) (X l k)]
              _ = -(X l k * (blockScalar ω l * Y l i)) := by
                  rw [Field.mul_assoc']
              _ = -(X l k * (-(blockScalar ω i * Y i l))) := by rw [hYi]
              _ = X l k * (blockScalar ω i * Y i l) := by rw [Field.mul_neg, Field.neg_neg]
              _ = blockScalar ω i * (Y i l * X l k) := by
                  rw [Field.mul_comm' (X l k), Field.mul_assoc', Field.mul_comm' (Y i l)]
          · rw [hXsup k l (Or.inr hl), Field.zero_mul, Field.mul_zero,
                hYsup i l (Or.inr hl), Field.zero_mul, Field.mul_zero]
        have h1 := hAB_eq A B hAsup hAsk hBsup hBSk
        have h2 := hAB_eq B A hBsup hBSk hAsup hAsk
        rw [Field.mul_sub, Field.mul_sub, h1, h2]
        rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg]
        rw [Field.add_assoc',
            ← Field.add_assoc' (-(blockScalar ω i * matMul A B i k))
              (blockScalar ω i * matMul A B i k) (-(blockScalar ω i * matMul B A i k)),
            Field.add_comm' (-(blockScalar ω i * matMul A B i k)) (blockScalar ω i * matMul A B i k),
            Field.add_neg_cancel, Field.zero_add', Field.add_neg_cancel]
      refine ⟨⟨hbr_sup, hbr_sk⟩, fun a ha => by
        change mulVec (matBracket A B) _ = vzero K n
        rw [mulVec_matBracket, hAU a ha, hBU a ha, mulVec_vzero, mulVec_vzero]
        funext i; simp [Field.sub_self]⟩)

theorem smul_eq_zero_of_vec_ne_zero {n : Nat} {c : K} {v : Vec K n}
    (hv : v ≠ vzero K n) (h : smul c v = vzero K n) : c = 0 := by
  apply Classical.byContradiction
  intro hc
  apply hv
  funext m
  have hm := congrFun h m
  rw [smul_apply, vzero_apply] at hm
  rcases Field.mul_eq_zero hm with h0 | h0
  · exact False.elim (hc h0)
  · exact h0

theorem smul_inj_left {n : Nat} {c₁ c₂ : K} {v : Vec K n}
    (hv : v ≠ vzero K n) (h : smul c₁ v = smul c₂ v) : c₁ = c₂ := by
  apply Field.sub_eq_zero
  apply smul_eq_zero_of_vec_ne_zero hv
  funext m
  have hm := congrFun h m
  simp only [smul_apply] at hm
  rw [smul_apply, vzero_apply, Field.sub_mul, hm, Field.sub_self]

theorem der_off_block_zero {n : Nat} {ω : Mat K n}
    (hnondeg : ∀ i : Fin n, ω i ≠ vzero K n)
    {D : Mat K n} (hD : IsDerivation ω D)
    {i k : Fin n} (hrep : rep ω i ≠ rep ω k) : D k i = 0 := by
  by_cases hik : i = k
  · subst hik; exact False.elim (hrep rfl)
  · apply Classical.byContradiction
    intro hki
    have hoff := ((isDerivation_iff ω D).mp hD).1 i k hik
    by_cases hdk : D i k = 0
    · have h0 : smul (D k i) (ω k) = vzero K n := by
        funext m
        have hm := congrFun hoff m
        rw [vadd_apply, smul_apply, smul_apply, vzero_apply, hdk, Field.zero_mul, Field.add_zero] at hm
        exact hm
      exact hnondeg k (by
        funext m
        have hm := congrFun h0 m
        rw [smul_apply, vzero_apply] at hm
        rcases Field.mul_eq_zero hm with h1 | h1
        · exact False.elim (hki h1)
        · exact h1)
    · have hprop : proportional ω i k := by
        refine ⟨-(D i k) / D k i, ?_, ?_⟩
        · apply Field.mul_ne_zero
          · intro hneg
            apply hdk
            have := congrArg Neg.neg hneg
            rw [Field.neg_neg, Field.neg_zero] at this
            exact this
          · exact Field.inv_ne_zero hki
        · funext m
          have hm := congrFun hoff m
          rw [vadd_apply, smul_apply, smul_apply, vzero_apply] at hm
          have h2 := congrArg (fun z => z + -(D i k * ω i m)) hm
          rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at h2
          rw [smul_apply]
          calc ω k m
            _ = (1 : K) * ω k m := (Field.one_mul' _).symm
            _ = (Field.inv (D k i) * D k i) * ω k m := by rw [Field.inv_mul_cancel hki]
            _ = Field.inv (D k i) * (D k i * ω k m) := Field.mul_assoc' _ _ _
            _ = Field.inv (D k i) * (-(D i k * ω i m)) := by rw [h2]
            _ = (-(D i k) * Field.inv (D k i)) * ω i m := by
                rw [← Field.neg_mul, ← Field.mul_assoc', Field.mul_comm' (Field.inv (D k i)) (-(D i k))]
      exact hrep (rep_eq_of_proportional ω hprop)

theorem der_diag_const {n : Nat} {ω : Mat K n}
    (h2 : (1 + 1 : K) ≠ 0) (hnondeg : ∀ i : Fin n, ω i ≠ vzero K n)
    {D : Mat K n} (hD : IsDerivation ω D)
    {i r : Fin n} (hrep : rep ω i = r) : D i i = D r r := by
  have hdi := ((isDerivation_iff ω D).mp hD).2 i
  have hdr := ((isDerivation_iff ω D).mp hD).2 r
  have hi_eq := omega_eq_smul_rep ω i
  rw [hrep] at hi_eq
  rw [hi_eq, mulVec_smul] at hdi
  have hci := blockScalar_ne_zero ω i
  have hmul : mulVec D (ω r) = smul ((1 + 1 : K) * D i i) (ω r) := by
    funext m
    have hm := congrFun hdi m
    simp only [smul_apply] at hm
    rw [smul_apply]
    calc mulVec D (ω r) m
      _ = (Field.inv (blockScalar ω i) * blockScalar ω i) * mulVec D (ω r) m := by
          rw [Field.inv_mul_cancel hci, Field.one_mul']
      _ = Field.inv (blockScalar ω i) * (blockScalar ω i * mulVec D (ω r) m) := Field.mul_assoc' _ _ _
      _ = Field.inv (blockScalar ω i) * (((1 + 1 : K) * D i i) * (blockScalar ω i * ω r m)) := by rw [hm]
      _ = (Field.inv (blockScalar ω i) * blockScalar ω i) * (((1 + 1 : K) * D i i) * ω r m) := by
          rw [← Field.mul_assoc' ((1 + 1 : K) * D i i) (blockScalar ω i) (ω r m),
              Field.mul_comm' ((1 + 1 : K) * D i i) (blockScalar ω i),
              Field.mul_assoc' (blockScalar ω i) ((1 + 1 : K) * D i i) (ω r m),
              ← Field.mul_assoc' (Field.inv (blockScalar ω i)) (blockScalar ω i) _]
      _ = ((1 + 1 : K) * D i i) * ω r m := by rw [Field.inv_mul_cancel hci, Field.one_mul']
  rw [hdr] at hmul
  have hcoeff := smul_inj_left (hnondeg r) hmul
  have hinv2 : Field.inv (1 + 1 : K) * ((1 + 1 : K) * D r r) =
      Field.inv (1 + 1 : K) * ((1 + 1 : K) * D i i) := congrArg _ hcoeff
  rw [← Field.mul_assoc', ← Field.mul_assoc', Field.inv_mul_cancel h2,
      Field.one_mul', Field.one_mul'] at hinv2
  exact hinv2.symm

theorem der_skew_in_block {n : Nat} {ω : Mat K n}
    (hnondeg : ∀ i : Fin n, ω i ≠ vzero K n)
    {D : Mat K n} (hD : IsDerivation ω D)
    {r i k : Fin n} (hi : rep ω i = r) (hk : rep ω k = r) (hik : i ≠ k) :
    blockScalar ω k * D k i + blockScalar ω i * D i k = 0 := by
  have hoff := ((isDerivation_iff ω D).mp hD).1 i k hik
  have hwi := omega_eq_smul_rep ω i
  have hwk := omega_eq_smul_rep ω k
  rw [hi] at hwi
  rw [hk] at hwk
  rw [hwk, hwi] at hoff
  have hcomb : smul (blockScalar ω k * D k i + blockScalar ω i * D i k) (ω r) = vzero K n := by
    funext m
    have hm := congrFun hoff m
    simp only [vadd_apply, smul_apply, vzero_apply] at hm ⊢
    rw [Field.right_distrib,
        Field.mul_comm' (blockScalar ω k) (D k i),
        Field.mul_comm' (blockScalar ω i) (D i k),
        Field.mul_assoc', Field.mul_assoc']
    exact hm
  exact smul_eq_zero_of_vec_ne_zero (hnondeg r) hcomb

theorem der_diag_eq_zero_of_perfect {n : Nat} {ω : Mat K n}
    (_h2 : (1 + 1 : K) ≠ 0) (hnondeg : ∀ i : Fin n, ω i ≠ vzero K n)
    (hperf : IsPerfectLie (K := K) (DerLieAlg ω))
    (D : {D : Mat K n // IsDerivation ω D}) (r : Fin n) (hrr : rep ω r = r) :
    D.1 r r = 0 := by
  have hrec : ∀ X : {D : Mat K n // IsDerivation ω D},
      InBracketSpan (DerLieAlg ω) X → X.1 r r = 0 := by
    intro X hX
    induction hX with
    | zero => rfl
    | add _ _ ihA ihB =>
      change _ + _ = 0
      rw [ihA, ihB, Field.zero_add']
    | smul c _ ihA =>
      change c * _ = 0
      rw [ihA, Field.mul_zero]
    | bracket A B =>
      have hbr_zero : blockScalar ω r * matBracket A.1 B.1 r r = 0 := by
        change blockScalar ω r * (matMul A.1 B.1 r r - matMul B.1 A.1 r r) = 0
        unfold matMul
        rw [← sumFin_sub, ← sumFin_mul_left]
        have h0 : (fun l => blockScalar ω r * (A.1 r l * B.1 l r - B.1 r l * A.1 l r)) = fun _ => 0 := by
          funext l
          by_cases hrl : rep ω l = r
          · by_cases hlr : l = r
            · subst hlr; rw [Field.mul_comm' (B.1 l l) (A.1 l l), Field.sub_self, Field.mul_zero]
            · have hA := der_skew_in_block hnondeg A.2 hrl hrr hlr
              have hB := der_skew_in_block hnondeg B.2 hrl hrr hlr
              have hArl : blockScalar ω r * A.1 r l = -(blockScalar ω l * A.1 l r) := by
                have := congrArg (fun z => z + -(blockScalar ω l * A.1 l r)) hA
                rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
                exact this
              have hBrl : blockScalar ω r * B.1 r l = -(blockScalar ω l * B.1 l r) := by
                have := congrArg (fun z => z + -(blockScalar ω l * B.1 l r)) hB
                rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at this
                exact this
              rw [Field.mul_sub, ← Field.mul_assoc', ← Field.mul_assoc', hArl, hBrl,
                  Field.neg_mul, Field.neg_mul, Field.mul_assoc', Field.mul_assoc',
                  Field.mul_comm' (A.1 l r) (B.1 l r), Field.sub_self]
          · have hrl' : rep ω r ≠ rep ω l := by rw [hrr]; exact Ne.symm hrl
            have hA0 : A.1 r l = 0 := der_off_block_zero hnondeg A.2 (Ne.symm hrl')
            have hB0 : B.1 r l = 0 := der_off_block_zero hnondeg B.2 (Ne.symm hrl')
            rw [hA0, hB0, Field.zero_mul, Field.zero_mul, Field.sub_self, Field.mul_zero]
        rw [h0, sumFin_zero]
      rcases Field.mul_eq_zero hbr_zero with hcr | hrr0
      · exact False.elim (blockScalar_ne_zero ω r hcr)
      · exact hrr0
  exact hrec D (hperf D)

theorem list_nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, hij => by
    exfalso
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : (x :: xs)[j + 1] ∈ xs := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    rw [← hij] at hmem
    exact hnot hmem
  | x :: xs, hnd, i + 1, 0, hi, _, hij => by
    exfalso
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : (x :: xs)[i + 1] ∈ xs := List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    rw [hij] at hmem
    exact hnot hmem
  | x :: xs, hnd, i + 1, j + 1, hi, hj, hij => by
    congr 1
    exact list_nodup_getElem_inj xs (List.nodup_cons.mp hnd).2 i j
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hij

theorem list_mem_exists_fin {α : Type} (l : List α) {x : α} (hx : x ∈ l) :
    ∃ a : Fin l.length, l[a.val] = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head _ => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    | tail _ h =>
      obtain ⟨a, ha⟩ := ih h
      exact ⟨⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩, ha⟩

theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Nodup → (l.filter p).Nodup
  | [], h => h
  | x :: xs, h => by
    have h1 := List.nodup_cons.mp h
    have ih := list_nodup_filter p xs h1.2
    dsimp only [List.filter]
    cases hpx : p x
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun hx => h1.1 (List.mem_filter.mp hx).1, ih⟩

noncomputable def derIsoDirectSumBlocks {n : Nat} (ω : Mat K n)
    (h2 : (1 + 1 : K) ≠ 0) (hnondeg : ∀ i : Fin n, ω i ≠ vzero K n)
    (hperf : IsPerfectLie (K := K) (DerLieAlg ω)) :
    LieEquiv K (DerLieAlg ω)
      (DirectSumLie (fun a : Fin (repsList ω).length =>
        {S : Mat K n // InBlockG ω ((repsList ω)[a]) S})
        (fun a => blockGLieAlg ω ((repsList ω)[a]))) :=
  let k := (repsList ω).length
  let rOf : Fin k → Fin n := fun a => (repsList ω)[a]
  have hrOf_idem : ∀ a : Fin k, rep ω (rOf a) = rOf a := fun a =>
    (mem_repsList ω (rOf a)).mp (List.getElem_mem a.isLt)
  have hnodup : (repsList ω).Nodup := by
    unfold repsList
    exact list_nodup_filter _ _ (List.nodup_finRange n)
  have hrOf_inj : ∀ a b : Fin k, rOf a = rOf b → a = b := fun a b hab =>
    Fin.ext (list_nodup_getElem_inj (repsList ω) hnodup a.val b.val a.isLt b.isLt hab)
  have hrep_exists : ∀ i : Fin n, ∃ a : Fin k, rOf a = rep ω i := by
    intro i
    have hmem : rep ω i ∈ repsList ω := (mem_repsList ω (rep ω i)).mpr (rep_idem ω i)
    exact list_mem_exists_fin (repsList ω) hmem
  let blockPart (D : {D : Mat K n // IsDerivation ω D}) (a : Fin k) :
      {S : Mat K n // InBlockG ω (rOf a) S} :=
    ⟨fun i j => if rep ω i = rOf a ∧ rep ω j = rOf a then D.1 i j else 0, by
      refine ⟨⟨fun i j hij => ?_, fun i k_idx hi hk => ?_⟩, fun b hb => ?_⟩
      · rcases hij with hi | hj
        · simp [hi]
        · simp [hj]
      · simp only [hi, hk, and_self, ↓reduceIte]
        by_cases hik : i = k_idx
        · subst hik
          have hdi0 : D.1 i i = 0 := by
            rw [der_diag_const h2 hnondeg D.2 hi]
            exact der_diag_eq_zero_of_perfect h2 hnondeg hperf D (rOf a) (hrOf_idem a)
          rw [hdi0, Field.mul_zero, Field.zero_add']
        · exact der_skew_in_block hnondeg D.2 hi hk hik
      · funext i
        rw [vzero_apply]
        by_cases hir : rep ω i = rOf a
        · unfold mulVec
          have hmatch : sumFin (fun j => (if rep ω i = rOf a ∧ rep ω j = rOf a then D.1 i j else 0) *
                (if rep ω j = rOf a then ω b j else 0)) =
              mulVec D.1 (ω b) i := by
            unfold mulVec
            apply sumFin_congr; intro j
            by_cases hjr : rep ω j = rOf a
            · simp [hir, hjr]
            · have hne : rep ω i ≠ rep ω j := by rw [hir]; exact fun h => hjr h.symm
              have h0 : D.1 i j = 0 := der_off_block_zero hnondeg D.2 (Ne.symm hne)
              simp [hjr, h0, Field.zero_mul]
          rw [hmatch]
          have hdiag := ((isDerivation_iff ω D.1).mp D.2).2 b
          have hb0 : D.1 b b = 0 := der_diag_eq_zero_of_perfect h2 hnondeg hperf D b hb
          rw [hdiag, hb0, Field.mul_zero, smul_apply, Field.zero_mul]
        · unfold mulVec
          have h0 : (fun j => (if rep ω i = rOf a ∧ rep ω j = rOf a then D.1 i j else 0) *
                (if rep ω j = rOf a then ω b j else 0)) = fun _ => 0 := by
            funext j; simp [hir, Field.zero_mul]
          rw [h0, sumFin_zero]⟩
  let sumBlocks (f : (a : Fin k) → {S : Mat K n // InBlockG ω (rOf a) S}) :
      {D : Mat K n // IsDerivation ω D} :=
    ⟨fun i j => sumFin (fun a => (f a).1 i j), by
      rw [isDerivation_iff]
      constructor
      · intro i k_idx hik
        funext m; rw [vadd_apply, smul_apply, smul_apply, vzero_apply]
        by_cases hrep : rep ω i = rep ω k_idx
        · obtain ⟨a, ha⟩ := hrep_exists i
          have hk_rep : rep ω k_idx = rOf a := by rw [← hrep, ha]
          have hi_rep : rep ω i = rOf a := ha.symm
          have hsum1 : sumFin (fun b => (f b).1 k_idx i) = (f a).1 k_idx i := by
            rw [sumFin_single a]
            intro b hb
            exact (f b).2.1.1 k_idx i (Or.inl (fun heq => hb (hrOf_inj b a (heq.symm.trans hk_rep))))
          have hsum2 : sumFin (fun b => (f b).1 i k_idx) = (f a).1 i k_idx := by
            rw [sumFin_single a]
            intro b hb
            exact (f b).2.1.1 i k_idx (Or.inl (fun heq => hb (hrOf_inj b a (heq.symm.trans hi_rep))))
          rw [hsum1, hsum2]
          have hwi := omega_eq_smul_rep ω i
          have hwk := omega_eq_smul_rep ω k_idx
          rw [hi_rep] at hwi
          rw [hk_rep] at hwk
          have hwi_m := congrFun hwi m
          have hwk_m := congrFun hwk m
          rw [smul_apply] at hwi_m hwk_m
          rw [hwk_m, hwi_m, ← Field.mul_assoc', ← Field.mul_assoc',
              Field.mul_comm' ((f a).1 k_idx i), Field.mul_comm' ((f a).1 i k_idx),
              ← Field.right_distrib, (f a).2.1.2 i k_idx hi_rep hk_rep, Field.zero_mul]
        · have hsum1 : sumFin (fun b => (f b).1 k_idx i) = 0 := by
            have h0 : (fun b => (f b).1 k_idx i) = fun _ => 0 := by
              funext b
              by_cases hkb : rep ω k_idx = rOf b
              · exact (f b).2.1.1 k_idx i (Or.inr (fun hib => hrep (hib.trans hkb.symm)))
              · exact (f b).2.1.1 k_idx i (Or.inl hkb)
            rw [h0, sumFin_zero]
          have hsum2 : sumFin (fun b => (f b).1 i k_idx) = 0 := by
            have h0 : (fun b => (f b).1 i k_idx) = fun _ => 0 := by
              funext b
              by_cases hib : rep ω i = rOf b
              · exact (f b).2.1.1 i k_idx (Or.inr (fun hkb => hrep (hib.trans hkb.symm)))
              · exact (f b).2.1.1 i k_idx (Or.inl hib)
            rw [h0, sumFin_zero]
          rw [hsum1, hsum2, Field.zero_mul, Field.zero_mul, Field.zero_add']
      · intro i
        have hii : sumFin (fun b => (f b).1 i i) = 0 := by
          have h0 : (fun b => (f b).1 i i) = fun _ => 0 := by
            funext b
            by_cases hib : rep ω i = rOf b
            · have h2c := (f b).2.1.2 i i hib hib
              have h2ci : (1 + 1 : K) * (blockScalar ω i * (f b).1 i i) = 0 := by
                rw [Field.right_distrib, Field.one_mul']
                exact h2c
              rcases Field.mul_eq_zero h2ci with h2z | hcz
              · exact False.elim (h2 h2z)
              · rcases Field.mul_eq_zero hcz with hc0 | hf0
                · exact False.elim (blockScalar_ne_zero ω i hc0)
                · exact hf0
            · exact (f b).2.1.1 i i (Or.inl hib)
          rw [h0, sumFin_zero]
        rw [hii, Field.mul_zero]
        funext m; rw [smul_apply, Field.zero_mul]
        unfold mulVec
        have hswap : sumFin (fun j => sumFin (fun b => (f b).1 m j) * ω i j) =
            sumFin (fun b => sumFin (fun j => (f b).1 m j * ω i j)) := by
          have h1 : sumFin (fun j => sumFin (fun b => (f b).1 m j) * ω i j) =
              sumFin (fun j => sumFin (fun b => (f b).1 m j * ω i j)) := by
            apply sumFin_congr; intro j; exact (sumFin_mul_right _ _).symm
          rw [h1, sumFin_comm]
        rw [hswap]
        have h0 : (fun b => sumFin (fun j => (f b).1 m j * ω i j)) = fun _ => 0 := by
          funext b
          by_cases hmb : rep ω m = rOf b
          · have hwi := omega_eq_smul_rep ω i
            rw [hwi]
            have hFb := congrFun ((f b).2.2 (rep ω i) (rep_idem ω i)) m
            rw [vzero_apply] at hFb
            have hmul : sumFin (fun j => (f b).1 m j * ω (rep ω i) j) = 0 := by
              rw [← hFb]
              unfold mulVec
              apply sumFin_congr; intro j
              by_cases hjb : rep ω j = rOf b
              · simp [hjb]
              · have hf0 := (f b).2.1.1 m j (Or.inr hjb)
                rw [hf0, Field.zero_mul, Field.zero_mul]
            have h1 : sumFin (fun j => (f b).1 m j * (smul (blockScalar ω i) (ω (rep ω i)) j)) =
                blockScalar ω i * sumFin (fun j => (f b).1 m j * ω (rep ω i) j) := by
              rw [← sumFin_mul_left]
              apply sumFin_congr; intro j
              rw [smul_apply, ← Field.mul_assoc', Field.mul_comm' ((f b).1 m j) (blockScalar ω i), Field.mul_assoc']
            rw [h1, hmul, Field.mul_zero]
          · have h1 : (fun j => (f b).1 m j * ω i j) = fun _ => 0 := by
              funext j; rw [(f b).2.1.1 m j (Or.inl hmb), Field.zero_mul]
            rw [h1, sumFin_zero]
        rw [h0, sumFin_zero]⟩
  { toFun := blockPart
    invFun := sumBlocks
    left_inv := fun D => by
      apply Subtype.ext; funext i j
      change sumFin (fun a => if rep ω i = rOf a ∧ rep ω j = rOf a then D.1 i j else 0) = D.1 i j
      by_cases hrep : rep ω i = rep ω j
      · obtain ⟨a, ha⟩ := hrep_exists i
        rw [sumFin_single a]
        · have hk : rep ω j = rOf a := by rw [← hrep, ha]
          simp [ha.symm, hk]
        · intro b hb
          have hne : rep ω i ≠ rOf b := fun h => hb (hrOf_inj b a (h.symm.trans ha.symm))
          simp [hne]
      · have h0 : (fun a => if rep ω i = rOf a ∧ rep ω j = rOf a then D.1 i j else 0) = fun _ => 0 := by
          funext a
          have hnot : ¬ (rep ω i = rOf a ∧ rep ω j = rOf a) := fun ⟨h1, h2⟩ => hrep (h1.trans h2.symm)
          simp [hnot]
        rw [h0, sumFin_zero]
        exact (der_off_block_zero hnondeg D.2 (Ne.symm hrep)).symm
    right_inv := fun f => by
      funext a; apply Subtype.ext; funext i j
      change (if rep ω i = rOf a ∧ rep ω j = rOf a then sumFin (fun b => (f b).1 i j) else 0) = (f a).1 i j
      by_cases hij : rep ω i = rOf a ∧ rep ω j = rOf a
      · simp [hij]
        rw [sumFin_single a]
        intro b hb
        exact (f b).2.1.1 i j (Or.inl (fun h => hb (hrOf_inj b a (h.symm.trans hij.1))))
      · simp [hij]
        have hnot : rep ω i ≠ rOf a ∨ rep ω j ≠ rOf a := by
          by_cases hi : rep ω i = rOf a
          · right; intro hj; exact hij ⟨hi, hj⟩
          · left; exact hi
        exact ((f a).2.1.1 i j hnot).symm
    map_add := fun A B => by
      funext a; apply Subtype.ext; funext i j
      change (if rep ω i = rOf a ∧ rep ω j = rOf a then A.1 i j + B.1 i j else 0) =
        (if rep ω i = rOf a ∧ rep ω j = rOf a then A.1 i j else 0) +
        (if rep ω i = rOf a ∧ rep ω j = rOf a then B.1 i j else 0)
      by_cases h : rep ω i = rOf a ∧ rep ω j = rOf a <;> simp [h, Field.add_zero]
    map_smul := fun c A => by
      funext a; apply Subtype.ext; funext i j
      change (if rep ω i = rOf a ∧ rep ω j = rOf a then c * A.1 i j else 0) =
        c * (if rep ω i = rOf a ∧ rep ω j = rOf a then A.1 i j else 0)
      by_cases h : rep ω i = rOf a ∧ rep ω j = rOf a <;> simp [h, Field.mul_zero]
    map_bracket := fun A B => by
      funext a; apply Subtype.ext; funext i j
      change (if rep ω i = rOf a ∧ rep ω j = rOf a then matBracket A.1 B.1 i j else 0) =
        matBracket (blockPart A a).1 (blockPart B a).1 i j
      by_cases hij : rep ω i = rOf a ∧ rep ω j = rOf a
      · simp [hij]
        unfold matBracket matSub matMul
        congr 1
        · apply sumFin_congr; intro l
          by_cases hl : rep ω l = rOf a
          · dsimp only [blockPart]; simp [hij.1, hij.2, hl]
          · have hne : rep ω i ≠ rep ω l := by rw [hij.1]; exact fun h => hl h.symm
            have hA0 : A.1 i l = 0 := der_off_block_zero hnondeg A.2 (Ne.symm hne)
            have hbp0 : (blockPart A a).1 i l = 0 := by dsimp only [blockPart]; simp [hl]
            rw [hA0, hbp0, Field.zero_mul, Field.zero_mul]
        · apply sumFin_congr; intro l
          by_cases hl : rep ω l = rOf a
          · dsimp only [blockPart]; simp [hij.1, hij.2, hl]
          · have hne : rep ω i ≠ rep ω l := by rw [hij.1]; exact fun h => hl h.symm
            have hB0 : B.1 i l = 0 := der_off_block_zero hnondeg B.2 (Ne.symm hne)
            have hbp0 : (blockPart B a).1 i l = 0 := by dsimp only [blockPart]; simp [hl]
            rw [hB0, hbp0, Field.zero_mul, Field.zero_mul]
      · simp [hij]
        have hnot : rep ω i ≠ rOf a ∨ rep ω j ≠ rOf a := by
          by_cases hi : rep ω i = rOf a
          · right; intro hj; exact hij ⟨hi, hj⟩
          · left; exact hi
        exact ((blockGLieAlg ω (rOf a)).bracket (blockPart A a) (blockPart B a)).2.1.1 i j hnot |>.symm }

end

end RayBlocks

section BilinearONB

variable {K : Type} [Field K]

def vsumFin {n m : Nat} (f : Fin m → Vec K n) : Vec K n :=
  fun i => sumFin (fun a => f a i)

@[simp] theorem vsumFin_apply {n m : Nat} (f : Fin m → Vec K n) (i : Fin n) :
    vsumFin f i = sumFin (fun a => f a i) := rfl

theorem vsumFin_zero {n : Nat} (f : Fin 0 → Vec K n) : vsumFin f = vzero K n := by
  funext i; rfl

theorem vsumFin_succ {n m : Nat} (f : Fin (m + 1) → Vec K n) :
    vsumFin f = vadd (f 0) (vsumFin (fun a => f a.succ)) := by
  funext i; rfl

theorem inSpan_vsub {n : Nat} {L : List (Vec K n)} {x y : Vec K n}
    (hx : inSpan L x) (hy : inSpan L y) : inSpan L (vsub x y) := by
  have heq : vsub x y = vadd x (smul (-1 : K) y) := by
    funext i
    simp [vsub, vadd, smul, Field.sub_eq_add_neg, Field.neg_mul, Field.one_mul']
  rw [heq]
  exact inSpan_add hx (inSpan_smul (-1) hy)

theorem vsumFin_inSpan {n : Nat} (L : List (Vec K n)) :
    ∀ {m : Nat} (f : Fin m → Vec K n), (∀ a : Fin m, inSpan L (f a)) → inSpan L (vsumFin f)
  | 0, f, _ => by
    rw [vsumFin_zero]
    exact inSpan_zero L
  | _ + 1, f, hf => by
    rw [vsumFin_succ]
    exact inSpan_add (hf 0) (vsumFin_inSpan L (fun a => f a.succ) (fun a => hf a.succ))

theorem inSpan_zero_of_all_zero {n : Nat} :
    ∀ (L : List (Vec K n)), (∀ v ∈ L, v = vzero K n) → ∀ x, inSpan L x → x = vzero K n
  | [], _, _, hx => hx
  | v :: vs, hL, _, ⟨c, u, hu, rfl⟩ => by
    have hv : v = vzero K n := hL v (List.Mem.head _)
    have hu0 : u = vzero K n := inSpan_zero_of_all_zero vs (fun w hw => hL w (List.Mem.tail _ hw)) u hu
    funext i
    simp [hv, hu0, Field.mul_zero, Field.add_zero]

theorem inSpan_map_linear {n : Nat} (T : Vec K n → Vec K n)
    (hT_add : ∀ x y, T (vadd x y) = vadd (T x) (T y))
    (hT_smul : ∀ c x, T (smul c x) = smul c (T x))
    (hT_zero : T (vzero K n) = vzero K n) :
    ∀ (L : List (Vec K n)) (x : Vec K n), inSpan L x → inSpan (L.map T) (T x)
  | [], _, hx => by
    rw [inSpan_nil_iff] at hx
    rw [hx, hT_zero, List.map_nil, inSpan_nil_iff]
  | v :: vs, _, ⟨c, u, hu, rfl⟩ => by
    rw [List.map_cons, hT_add, hT_smul]
    exact ⟨c, T u, inSpan_map_linear T hT_add hT_smul hT_zero vs u hu, rfl⟩

theorem inSpan_mono {n : Nat} {L₁ L₂ : List (Vec K n)} (hsub : ∀ v ∈ L₁, inSpan L₂ v) :
    ∀ {x : Vec K n}, inSpan L₁ x → inSpan L₂ x := by
  intro x hx
  induction L₁ generalizing x with
  | nil => rw [inSpan_nil_iff] at hx; rw [hx]; exact inSpan_zero L₂
  | cons v vs ih =>
    rcases hx with ⟨c, u, hu, rfl⟩
    exact inSpan_add (inSpan_smul c (hsub v (List.Mem.head _)))
      (ih (fun w hw => hsub w (List.Mem.tail _ hw)) hu)

structure SymBilinForm (K : Type) [Field K] (n : Nat) where
  b : Vec K n → Vec K n → K
  symm : ∀ x y, b x y = b y x
  add_left : ∀ x y z, b (vadd x y) z = b x z + b y z
  smul_left : ∀ c x y, b (smul c x) y = c * b x y

namespace SymBilinForm

theorem add_right {n : Nat} (B : SymBilinForm K n) (x y z : Vec K n) :
    B.b x (vadd y z) = B.b x y + B.b x z := by
  rw [B.symm, B.add_left, B.symm y x, B.symm z x]

theorem smul_right {n : Nat} (B : SymBilinForm K n) (c : K) (x y : Vec K n) :
    B.b x (smul c y) = c * B.b x y := by
  rw [B.symm, B.smul_left, B.symm]

theorem zero_left {n : Nat} (B : SymBilinForm K n) (y : Vec K n) :
    B.b (vzero K n) y = 0 := by
  have h0 : vzero K n = smul (0 : K) (vzero K n) := by
    funext i; simp [Field.zero_mul]
  rw [h0, B.smul_left, Field.zero_mul]

theorem zero_right {n : Nat} (B : SymBilinForm K n) (x : Vec K n) :
    B.b x (vzero K n) = 0 := by
  rw [B.symm, B.zero_left]

theorem sub_left {n : Nat} (B : SymBilinForm K n) (x y z : Vec K n) :
    B.b (vsub x y) z = B.b x z - B.b y z := by
  have heq : vsub x y = vadd x (smul (-1 : K) y) := by
    funext i; simp [vsub, vadd, smul, Field.sub_eq_add_neg, Field.neg_mul, Field.one_mul']
  rw [heq, B.add_left, B.smul_left, Field.neg_mul, Field.one_mul', Field.sub_eq_add_neg]

theorem sub_right {n : Nat} (B : SymBilinForm K n) (x y z : Vec K n) :
    B.b x (vsub y z) = B.b x y - B.b x z := by
  rw [B.symm, B.sub_left, B.symm y x, B.symm z x]

theorem vsumFin_left {n : Nat} (B : SymBilinForm K n) :
    ∀ {m : Nat} (f : Fin m → Vec K n) (y : Vec K n),
      B.b (vsumFin f) y = sumFin (fun a => B.b (f a) y)
  | 0, f, y => by rw [vsumFin_zero, B.zero_left]; rfl
  | _ + 1, f, y => by
    rw [vsumFin_succ, B.add_left, B.vsumFin_left]; rfl

theorem vsumFin_right {n : Nat} (B : SymBilinForm K n) {m : Nat}
    (x : Vec K n) (f : Fin m → Vec K n) :
    B.b x (vsumFin f) = sumFin (fun a => B.b x (f a)) := by
  rw [B.symm, B.vsumFin_left]
  exact sumFin_congr (fun a => B.symm (f a) x)

theorem eq_zero_of_inSpan {n : Nat} (B : SymBilinForm K n) (z : Vec K n) :
    ∀ (L : List (Vec K n)), (∀ v ∈ L, B.b z v = 0) → ∀ y, inSpan L y → B.b z y = 0
  | [], _, _, hy => by rw [inSpan_nil_iff] at hy; rw [hy, B.zero_right]
  | v :: vs, hL, _, ⟨c, u, hu, rfl⟩ => by
    rw [B.add_right, B.smul_right, hL v (List.Mem.head _),
        B.eq_zero_of_inSpan z vs (fun w hw => hL w (List.Mem.tail _ hw)) u hu,
        Field.mul_zero, Field.zero_add']

end SymBilinForm

theorem inSpan_remove_generator {n : Nat} :
    ∀ (L : List (Vec K n)) (u : Vec K n), inSpan L u → u ≠ vzero K n →
      ∃ (L_rest : List (Vec K n)),
        L_rest.length < L.length ∧
        (∀ w ∈ L_rest, inSpan L w) ∧
        (∀ y, inSpan L y → ∃ k : K, inSpan L_rest (vsub y (smul k u)))
  | [], u, hu, hne => by
    exfalso; exact hne hu
  | v :: vs, u, ⟨c, w, hw, hu_eq⟩, hne => by
    by_cases hc : c = 0
    · have hu_w : u = w := by
        rw [hu_eq, hc]
        funext i; simp [Field.zero_mul, Field.zero_add']
      have hw_span : inSpan vs u := hu_w ▸ hw
      obtain ⟨L_rest', hlen', hsub', hdecomp'⟩ := inSpan_remove_generator vs u hw_span hne
      refine ⟨v :: L_rest', Nat.succ_lt_succ hlen', ?_, ?_⟩
      · intro z hz
        cases hz with
        | head _ => exact inSpan_mem (List.Mem.head _)
        | tail _ h => exact inSpan_mono (fun t ht => inSpan_mem (List.Mem.tail _ ht)) (hsub' z h)
      · intro y ⟨cy, y', hy', hy_eq⟩
        obtain ⟨k, hk⟩ := hdecomp' y' hy'
        refine ⟨k, cy, vsub y' (smul k u), hk, ?_⟩
        rw [hy_eq]
        funext i
        simp only [vsub_apply, vadd_apply, smul_apply]
        rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.add_assoc']
    · refine ⟨vs, Nat.lt_succ_self _, fun w hw => inSpan_mem (List.Mem.tail _ hw), ?_⟩
      intro y ⟨cy, y', hy', hy_eq⟩
      let k := cy * Field.inv c
      refine ⟨k, ?_⟩
      have hsub_eq : vsub y (smul k u) = vsub y' (smul k w) := by
        rw [hy_eq, hu_eq]
        funext i
        simp only [vsub_apply, vadd_apply, smul_apply]
        have hkc : k * c = cy := by
          dsimp only [k]
          rw [Field.mul_assoc', Field.inv_mul_cancel hc, Field.mul_one]
        rw [Field.left_distrib', ← Field.mul_assoc' k c (v i), hkc]
        rw [Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.neg_add,
            Field.add_comm' (cy * v i) (y' i),
            Field.add_assoc',
            ← Field.add_assoc' (cy * v i) (-(cy * v i)) (-(k * w i)),
            Field.add_neg_cancel, Field.zero_add']
      rw [hsub_eq]
      exact inSpan_vsub hy' (inSpan_smul k hw)

theorem inSpan_closed {n : Nat} (P : Vec K n → Prop)
    (h0 : P (vzero K n))
    (hadd : ∀ x y, P x → P y → P (vadd x y))
    (hsmul : ∀ c x, P x → P (smul c x)) :
    ∀ (M : List (Vec K n)), (∀ v ∈ M, P v) → ∀ z, inSpan M z → P z
  | [], _, _, hz => by rw [inSpan_nil_iff] at hz; rw [hz]; exact h0
  | v :: vs, hM, _, ⟨c, u, hu, rfl⟩ =>
    hadd _ _ (hsmul c v (hM v (List.Mem.head _)))
      (inSpan_closed P h0 hadd hsmul vs (fun w hw => hM w (List.Mem.tail _ hw)) u hu)

theorem extract_onb_aux {n : Nat} (B : SymBilinForm K n)
    (h2 : (1 + 1 : K) ≠ 0) (hsqrt : ∀ a : K, ∃ s : K, s * s = a) :
    ∀ (N : Nat) (L : List (Vec K n)), L.length ≤ N →
      (∀ x, inSpan L x → (∀ y, inSpan L y → B.b x y = 0) → x = vzero K n) →
      ∃ (m : Nat) (onb : Fin m → Vec K n),
        (∀ a : Fin m, inSpan L (onb a)) ∧
        (∀ a c : Fin m, B.b (onb a) (onb c) = if a = c then 1 else 0) ∧
        (∀ x, inSpan L x ↔ ∃ coeffs : Fin m → K, x = vsumFin (fun a => smul (coeffs a) (onb a)))
  | N, L, hlen, hnondeg => by
    by_cases hAll0 : ∀ v ∈ L, v = vzero K n
    · refine ⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun x => ?_⟩
      constructor
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        rw [vsumFin_zero]
        exact inSpan_zero_of_all_zero L hAll0 x hx
      · rintro ⟨_, rfl⟩
        rw [vsumFin_zero]
        exact inSpan_zero L
    · have hexv : ∃ v ∈ L, v ≠ vzero K n := by
        apply Classical.byContradiction
        intro hno
        apply hAll0; intro v hv
        apply Classical.byContradiction
        intro hv0; exact hno ⟨v, hv, hv0⟩
      rcases hexv with ⟨v0, hv0L, hv0_ne⟩
      cases N with
      | zero =>
        exfalso
        cases L with
        | nil => cases hv0L
        | cons _ _ => exact Nat.not_succ_le_zero _ hlen
      | succ N' =>
        have hex_noniso : ∃ x, inSpan L x ∧ B.b x x ≠ 0 := by
          apply Classical.byContradiction
          intro hno
          have hall_iso : ∀ x, inSpan L x → B.b x x = 0 := fun x hx =>
            Classical.byContradiction (fun hne => hno ⟨x, hx, hne⟩)
          have hvy_zero : ∀ y, inSpan L y → B.b v0 y = 0 := by
            intro y hy
            have hxy := hall_iso (vadd v0 y) (inSpan_add (inSpan_mem hv0L) hy)
            rw [B.add_left, B.add_right, B.add_right, hall_iso v0 (inSpan_mem hv0L),
                hall_iso y hy, B.symm y v0, Field.zero_add', Field.add_zero] at hxy
            have h2b : (1 + 1 : K) * B.b v0 y = 0 := by
              rw [Field.right_distrib, Field.one_mul']; exact hxy
            have hinv := congrArg (fun z => Field.inv (1 + 1 : K) * z) h2b
            rw [← Field.mul_assoc', Field.inv_mul_cancel h2, Field.one_mul', Field.mul_zero] at hinv
            exact hinv
          exact hv0_ne (hnondeg v0 (inSpan_mem hv0L) hvy_zero)
        rcases hex_noniso with ⟨x, hx_span, hx_b⟩
        obtain ⟨s, hs⟩ := hsqrt (B.b x x)
        have hs_ne : s ≠ 0 := by
          intro hs0
          apply hx_b
          rw [← hs, hs0, Field.mul_zero]
        let u : Vec K n := smul (Field.inv s) x
        have hu_span : inSpan L u := inSpan_smul (Field.inv s) hx_span
        have hu_norm : B.b u u = 1 := by
          dsimp only [u]
          rw [B.smul_left, B.smul_right, ← hs]
          calc Field.inv s * (Field.inv s * (s * s))
            _ = Field.inv s * ((Field.inv s * s) * s) := by rw [← Field.mul_assoc' (Field.inv s) s s]
            _ = Field.inv s * ((1 : K) * s) := by rw [Field.inv_mul_cancel hs_ne]
            _ = Field.inv s * s := by rw [Field.one_mul']
            _ = 1 := Field.inv_mul_cancel hs_ne
        have hu_ne : u ≠ vzero K n := by
          intro hu0
          have h10 : (1 : K) = 0 := by rw [← hu_norm, hu0, B.zero_left]
          exact Field.one_ne_zero' h10
        obtain ⟨L_rest, hlen_rest, hrest_sub, hrest_decomp⟩ :=
          inSpan_remove_generator L u hu_span hu_ne
        let projU : Vec K n → Vec K n := fun w => vsub w (smul (B.b u w) u)
        have hproj_add : ∀ a b, projU (vadd a b) = vadd (projU a) (projU b) := by
          intro a b; funext i
          simp only [projU, vsub_apply, vadd_apply, smul_apply]
          rw [B.add_right, Field.right_distrib, Field.sub_eq_add_neg, Field.sub_eq_add_neg,
              Field.sub_eq_add_neg, Field.neg_add]
          rw [Field.add_assoc', ← Field.add_assoc' (b i) (-(B.b u a * u i)) (-(B.b u b * u i)),
              Field.add_comm' (b i) (-(B.b u a * u i)), Field.add_assoc', ← Field.add_assoc']
        have hproj_smul : ∀ c a, projU (smul c a) = smul c (projU a) := by
          intro c a; funext i
          simp only [projU, vsub_apply, smul_apply]
          rw [B.smul_right, Field.mul_sub, Field.mul_assoc']
        have hproj_zero : projU (vzero K n) = vzero K n := by
          funext i
          simp only [projU, vsub_apply, vzero_apply, smul_apply]
          rw [B.zero_right, Field.zero_mul, Field.sub_self]
        have hproj_orth : ∀ w, B.b u (projU w) = 0 := by
          intro w
          dsimp only [projU]
          rw [B.sub_right, B.smul_right, hu_norm, Field.mul_one, Field.sub_self]
        have hproj_inL : ∀ w, inSpan L w → inSpan L (projU w) :=
          fun w hw => inSpan_vsub hw (inSpan_smul _ hu_span)
        let L' := L_rest.map projU
        have hL'_len : L'.length ≤ N' := by
          have : L'.length = L_rest.length := List.length_map _
          omega
        have hL'_iff : ∀ z, inSpan L' z ↔ inSpan L z ∧ B.b u z = 0 := by
          intro z
          constructor
          · intro hz
            refine inSpan_closed (fun t => inSpan L t ∧ B.b u t = 0)
              ⟨inSpan_zero L, B.zero_right u⟩
              (fun a b ha hb => ⟨inSpan_add ha.1 hb.1, by rw [B.add_right, ha.2, hb.2, Field.add_zero]⟩)
              (fun c a ha => ⟨inSpan_smul c ha.1, by rw [B.smul_right, ha.2, Field.mul_zero]⟩)
              L' ?_ z hz
            intro v hv
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
            exact ⟨hproj_inL w (hrest_sub w hw), hproj_orth w⟩
          · rintro ⟨hzL, hz_orth⟩
            obtain ⟨k, hk⟩ := hrest_decomp z hzL
            have hmap := inSpan_map_linear projU hproj_add hproj_smul hproj_zero L_rest _ hk
            have hproj_id : projU (vsub z (smul k u)) = z := by
              have hb : B.b u (vsub z (smul k u)) = -k := by
                rw [B.sub_right, B.smul_right, hz_orth, hu_norm, Field.mul_one,
                    Field.sub_eq_add_neg, Field.zero_add']
              funext i
              simp only [projU, vsub_apply, smul_apply]
              rw [hb, Field.neg_mul, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.neg_neg,
                  Field.add_assoc', Field.neg_add_cancel, Field.add_zero]
            rw [hproj_id] at hmap
            exact hmap
        have hL'_nondeg : ∀ z, inSpan L' z → (∀ y, inSpan L' y → B.b z y = 0) → z = vzero K n := by
          intro z hz hzy
          have hz_pair := (hL'_iff z).mp hz
          apply hnondeg z hz_pair.1
          intro y hy
          have hyp : inSpan L' (projU y) := (hL'_iff (projU y)).mpr ⟨hproj_inL y hy, hproj_orth y⟩
          have h0 := hzy (projU y) hyp
          dsimp only [projU] at h0
          rw [B.sub_right, B.smul_right, B.symm z u, hz_pair.2, Field.mul_zero,
              Field.sub_eq_add_neg, Field.neg_zero, Field.add_zero] at h0
          exact h0
        obtain ⟨m', onb', honb'_span, honb'_orth, honb'_all⟩ :=
          extract_onb_aux B h2 hsqrt N' L' hL'_len hL'_nondeg
        let onb : Fin (m' + 1) → Vec K n := Fin.cases u onb'
        refine ⟨m' + 1, onb, ?_, ?_, ?_⟩
        · intro a
          cases a using Fin.cases with
          | zero => exact hu_span
          | succ j => exact ((hL'_iff (onb' j)).mp (honb'_span j)).1
        · intro a c
          cases a using Fin.cases with
          | zero =>
            cases c using Fin.cases with
            | zero => simp [onb, hu_norm]
            | succ j =>
              have hne : (0 : Fin (m' + 1)) ≠ j.succ := fun h => fin_succ_ne_zero j h.symm
              simp [onb, hne, ((hL'_iff (onb' j)).mp (honb'_span j)).2]
          | succ i =>
            cases c using Fin.cases with
            | zero =>
              have hne : i.succ ≠ (0 : Fin (m' + 1)) := fin_succ_ne_zero i
              simp [onb, hne, B.symm (onb' i) u, ((hL'_iff (onb' i)).mp (honb'_span i)).2]
            | succ j =>
              change B.b (onb' i) (onb' j) = if i.succ = j.succ then 1 else 0
              rw [honb'_orth i j]
              by_cases hij : i = j
              · subst hij; simp
              · have hne : i.succ ≠ j.succ := fun h => hij (fin_succ_inj h)
                simp [hij, hne]
        · intro y
          constructor
          · intro hy
            have hp_in : inSpan L' (projU y) := (hL'_iff (projU y)).mpr ⟨hproj_inL y hy, hproj_orth y⟩
            obtain ⟨coeffs', hcoeffs'⟩ := (honb'_all (projU y)).mp hp_in
            refine ⟨Fin.cases (B.b u y) coeffs', ?_⟩
            rw [vsumFin_succ]
            change y = vadd (smul (B.b u y) u) (vsumFin (fun j => smul (coeffs' j) (onb' j)))
            rw [← hcoeffs']
            funext i
            simp only [projU, vadd_apply, vsub_apply, smul_apply]
            rw [Field.sub_eq_add_neg, Field.add_comm' (y i), ← Field.add_assoc',
                Field.add_neg_cancel, Field.zero_add']
          · rintro ⟨coeffs, rfl⟩
            apply vsumFin_inSpan
            intro a
            apply inSpan_smul
            cases a using Fin.cases with
            | zero => exact hu_span
            | succ j => exact ((hL'_iff (onb' j)).mp (honb'_span j)).1

theorem extract_onb_of_nondeg {n : Nat} (B : SymBilinForm K n)
    (h2 : (1 + 1 : K) ≠ 0) (hsqrt : ∀ a : K, ∃ s : K, s * s = a)
    (L : List (Vec K n))
    (hnondeg : ∀ x, inSpan L x → (∀ y, inSpan L y → B.b x y = 0) → x = vzero K n) :
    ∃ (m : Nat) (onb : Fin m → Vec K n),
      (∀ a : Fin m, inSpan L (onb a)) ∧
      (∀ a c : Fin m, B.b (onb a) (onb c) = if a = c then 1 else 0) ∧
      (∀ x, inSpan L x ↔ ∃ coeffs : Fin m → K, x = vsumFin (fun a => smul (coeffs a) (onb a))) :=
  extract_onb_aux B h2 hsqrt L.length L (Nat.le_refl _) hnondeg

theorem onb_dot_vsumFin {n m : Nat} (B : SymBilinForm K n) (onb : Fin m → Vec K n)
    (honb : ∀ a c : Fin m, B.b (onb a) (onb c) = if a = c then 1 else 0)
    (coeffs : Fin m → K) (c : Fin m) :
    B.b (onb c) (vsumFin (fun a => smul (coeffs a) (onb a))) = coeffs c := by
  rw [B.vsumFin_right]
  rw [sumFin_single c]
  · rw [B.smul_right, honb c c]; simp [Field.mul_one]
  · intro a ha
    rw [B.smul_right, honb c a]; simp [Ne.symm ha, Field.mul_zero]

end BilinearONB

section RadicalTrichotomy

variable {K : Type} [Field K]

noncomputable def blockUList {n : Nat} (ω : Mat K n) (r : Fin n) : List (Vec K n) :=
  (repsList ω).map (fun a i => if rep ω i = r then ω a i else 0)

theorem blockU_iff {n : Nat} (ω : Mat K n) (r : Fin n) (x : Vec K n) :
    BlockU ω r x ↔ inSpan (blockUList ω r) x := Iff.rfl

def inW {n : Nat} (ω : Mat K n) (r : Fin n) (x : Vec K n) : Prop :=
  ∀ i : Fin n, rep ω i ≠ r → x i = 0

theorem inW_zero {n : Nat} (ω : Mat K n) (r : Fin n) : inW ω r (vzero K n) :=
  fun _ _ => rfl

theorem inW_add {n : Nat} (ω : Mat K n) (r : Fin n) {x y : Vec K n}
    (hx : inW ω r x) (hy : inW ω r y) : inW ω r (vadd x y) := by
  intro i hi
  simp only [vadd_apply, hx i hi, hy i hi, Field.add_zero]

theorem inW_smul {n : Nat} (ω : Mat K n) (r : Fin n) (c : K) {x : Vec K n}
    (hx : inW ω r x) : inW ω r (smul c x) := by
  intro i hi
  simp only [smul_apply, hx i hi, Field.mul_zero]

theorem blockU_inW {n : Nat} (ω : Mat K n) (r : Fin n) {x : Vec K n}
    (hx : BlockU ω r x) : inW ω r x := by
  refine inSpan_closed (inW ω r) (inW_zero ω r) (fun _ _ => inW_add ω r)
    (fun c _ => inW_smul ω r c) (blockUList ω r) ?_ x hx
  intro v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  intro i hi
  simp [hi]

noncomputable def bForm {n : Nat} (ω : Mat K n) (r : Fin n) (x y : Vec K n) : K :=
  sumFin (fun i => if rep ω i = r then blockScalar ω i * x i * y i else 0)

noncomputable def bSymmForm {n : Nat} (ω : Mat K n) (r : Fin n) : SymBilinForm K n where
  b := bForm ω r
  symm x y := by
    unfold bForm
    apply sumFin_congr; intro i
    by_cases hi : rep ω i = r
    · simp only [hi, ↓reduceIte]
      rw [Field.mul_assoc', Field.mul_comm' (x i) (y i), ← Field.mul_assoc']
    · simp [hi]
  add_left x y z := by
    unfold bForm
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    by_cases hi : rep ω i = r
    · simp only [hi, ↓reduceIte, vadd_apply]
      rw [Field.left_distrib', Field.right_distrib]
    · simp [hi, Field.add_zero]
  smul_left c x y := by
    unfold bForm
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro i
    by_cases hi : rep ω i = r
    · simp only [hi, ↓reduceIte, smul_apply]
      rw [← Field.mul_assoc' (blockScalar ω i) c (x i),
          Field.mul_comm' (blockScalar ω i) c,
          Field.mul_assoc' c (blockScalar ω i) (x i),
          Field.mul_assoc' c (blockScalar ω i * x i) (y i)]
    · simp [hi, Field.mul_zero]

theorem bForm_basisVec_right {n : Nat} (ω : Mat K n) (r : Fin n) (x : Vec K n)
    {i : Fin n} (hi : rep ω i = r) :
    bForm ω r x (basisVec i) = blockScalar ω i * x i := by
  unfold bForm
  rw [sumFin_single i]
  · simp [hi, Field.mul_one]
  · intro j hj
    by_cases hjr : rep ω j = r
    · simp [hjr, hj, Field.mul_zero]
    · simp [hjr]

theorem bForm_nondeg_on_W {n : Nat} (ω : Mat K n) (r : Fin n) {x : Vec K n}
    (hx : inW ω r x) (hzero : ∀ i : Fin n, rep ω i = r → bForm ω r x (basisVec i) = 0) :
    x = vzero K n := by
  funext i
  rw [vzero_apply]
  by_cases hi : rep ω i = r
  · have h := hzero i hi
    rw [bForm_basisVec_right ω r x hi] at h
    have hinv := congrArg (fun z => Field.inv (blockScalar ω i) * z) h
    rw [← Field.mul_assoc', Field.inv_mul_cancel (blockScalar_ne_zero ω i),
        Field.one_mul', Field.mul_zero] at hinv
    exact hinv
  · exact hx i hi

def inUperp {n : Nat} (ω : Mat K n) (r : Fin n) (x : Vec K n) : Prop :=
  inW ω r x ∧ ∀ u : Vec K n, BlockU ω r u → bForm ω r u x = 0

theorem inUperp_zero {n : Nat} (ω : Mat K n) (r : Fin n) : inUperp ω r (vzero K n) :=
  ⟨inW_zero ω r, fun u _ => (bSymmForm ω r).zero_right u⟩

theorem inUperp_add {n : Nat} (ω : Mat K n) (r : Fin n) {x y : Vec K n}
    (hx : inUperp ω r x) (hy : inUperp ω r y) : inUperp ω r (vadd x y) :=
  ⟨inW_add ω r hx.1 hy.1, fun u hu => by
    change (bSymmForm ω r).b u (vadd x y) = 0
    rw [(bSymmForm ω r).add_right]
    change bForm ω r u x + bForm ω r u y = 0
    rw [hx.2 u hu, hy.2 u hu, Field.add_zero]⟩

theorem inUperp_smul {n : Nat} (ω : Mat K n) (r : Fin n) (c : K) {x : Vec K n}
    (hx : inUperp ω r x) : inUperp ω r (smul c x) :=
  ⟨inW_smul ω r c hx.1, fun u hu => by
    change (bSymmForm ω r).b u (smul c x) = 0
    rw [(bSymmForm ω r).smul_right]
    change c * bForm ω r u x = 0
    rw [hx.2 u hu, Field.mul_zero]⟩

def inRad {n : Nat} (ω : Mat K n) (r : Fin n) (x : Vec K n) : Prop :=
  BlockU ω r x ∧ inUperp ω r x

theorem inRad_zero {n : Nat} (ω : Mat K n) (r : Fin n) : inRad ω r (vzero K n) :=
  ⟨inSpan_zero _, inUperp_zero ω r⟩

theorem inRad_add {n : Nat} (ω : Mat K n) (r : Fin n) {x y : Vec K n}
    (hx : inRad ω r x) (hy : inRad ω r y) : inRad ω r (vadd x y) :=
  ⟨inSpan_add hx.1 hy.1, inUperp_add ω r hx.2 hy.2⟩

theorem inRad_smul {n : Nat} (ω : Mat K n) (r : Fin n) (c : K) {x : Vec K n}
    (hx : inRad ω r x) : inRad ω r (smul c x) :=
  ⟨inSpan_smul c hx.1, inUperp_smul ω r c hx.2⟩

theorem bForm_symm {n : Nat} (ω : Mat K n) (r : Fin n) (x y : Vec K n) :
    bForm ω r x y = bForm ω r y x :=
  (bSymmForm ω r).symm x y

theorem mulVec_vsumFin {n m : Nat} (A : Mat K n) (f : Fin m → Vec K n) :
    mulVec A (vsumFin f) = vsumFin (fun a => mulVec A (f a)) := by
  funext i; unfold mulVec
  simp only [vsumFin_apply]
  have h1 : (fun j : Fin n => A i j * sumFin (fun a => f a j)) =
      fun j : Fin n => sumFin (fun a => A i j * f a j) := by
    funext j; exact (sumFin_mul_left (A i j) (fun a => f a j)).symm
  rw [h1, sumFin_comm]

theorem vec_eq_vsumFin_basisVec {n : Nat} (x : Vec K n) :
    x = vsumFin (fun j => smul (x j) (basisVec j)) := by
  funext i; simp only [vsumFin_apply]
  rw [sumFin_single i]
  · simp [Field.mul_one]
  · intro j hj; simp [Ne.symm hj, Field.mul_zero]

theorem inRad_vsumFin {n m : Nat} (ω : Mat K n) (r : Fin n) (f : Fin m → Vec K n)
    (hf : ∀ a : Fin m, inRad ω r (f a)) : inRad ω r (vsumFin f) :=
  ⟨vsumFin_inSpan (blockUList ω r) f (fun a => (hf a).1),
   ⟨fun i hi => by
      simp only [vsumFin_apply]
      have h0 : (fun a : Fin m => f a i) = fun _ => 0 := funext (fun a => (hf a).2.1 i hi)
      rw [h0, sumFin_zero],
    fun u hu => by
      change (bSymmForm ω r).b u (vsumFin f) = 0
      rw [(bSymmForm ω r).vsumFin_right]
      have h0 : (fun a : Fin m => (bSymmForm ω r).b u (f a)) = fun _ => 0 :=
        funext (fun a => (hf a).2.2 u hu)
      rw [h0, sumFin_zero]⟩⟩

theorem mulVec_inW_of_blockSkew {n : Nat} {ω : Mat K n} {r : Fin n} {S : Mat K n}
    (hS : IsBlockSkew ω r S) (x : Vec K n) : inW ω r (mulVec S x) := by
  intro i hi
  unfold mulVec
  have h0 : (fun j : Fin n => S i j * x j) = fun _ => 0 := by
    funext j; rw [hS.1 i j (Or.inl hi), Field.zero_mul]
  rw [h0, sumFin_zero]

theorem mulVec_eq_zero_of_blockU {n : Nat} {ω : Mat K n} {r : Fin n} {S : Mat K n}
    (hS : InBlockG ω r S) {u : Vec K n} (hu : BlockU ω r u) :
    mulVec S u = vzero K n := by
  refine inSpan_closed (fun v => mulVec S v = vzero K n)
    (by funext i; unfold mulVec; simp [Field.mul_zero, sumFin_zero])
    (fun a b ha hb => by rw [mulVec_vadd, ha, hb]; funext i; simp [Field.add_zero])
    (fun c a ha => by rw [mulVec_smul, ha]; funext i; simp [Field.mul_zero])
    (blockUList ω r) ?_ u hu
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact hS.2 a ((mem_repsList ω a).mp ha)

theorem bForm_blockSkew {n : Nat} {ω : Mat K n} {r : Fin n} {S : Mat K n}
    (hS : IsBlockSkew ω r S) (x y : Vec K n) :
    bForm ω r (mulVec S x) y + bForm ω r x (mulVec S y) = 0 := by
  unfold bForm mulVec
  have expand1 :
      sumFin (fun i => if rep ω i = r then blockScalar ω i * sumFin (fun j => S i j * x j) * y i else 0) =
      sumFin (fun i => sumFin (fun j =>
        if rep ω i = r ∧ rep ω j = r then (blockScalar ω i * S i j) * (x j * y i) else 0)) := by
    apply sumFin_congr; intro i
    by_cases hi : rep ω i = r
    · simp [hi]
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro j
      by_cases hj : rep ω j = r
      · simp [hj]
        rw [Field.mul_assoc' (blockScalar ω i) (S i j * x j) (y i),
            Field.mul_assoc' (S i j) (x j) (y i),
            ← Field.mul_assoc' (blockScalar ω i) (S i j) (x j * y i)]
      · simp [hj, hS.1 i j (Or.inr hj), Field.zero_mul, Field.mul_zero]
    · simp [hi, sumFin_zero]
  have expand2 :
      sumFin (fun i => if rep ω i = r then blockScalar ω i * x i * sumFin (fun j => S i j * y j) else 0) =
      sumFin (fun j => sumFin (fun i =>
        if rep ω i = r ∧ rep ω j = r then (blockScalar ω j * S j i) * (x j * y i) else 0)) := by
    have hpre :
        sumFin (fun i => if rep ω i = r then blockScalar ω i * x i * sumFin (fun j => S i j * y j) else 0) =
        sumFin (fun i => sumFin (fun j =>
          if rep ω j = r ∧ rep ω i = r then (blockScalar ω i * S i j) * (x i * y j) else 0)) := by
      apply sumFin_congr; intro i
      by_cases hi : rep ω i = r
      · simp [hi]
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        by_cases hj : rep ω j = r
        · simp [hj]
          rw [Field.mul_assoc' (blockScalar ω i) (x i) (S i j * y j),
              Field.mul_comm' (x i) (S i j * y j),
              Field.mul_assoc' (S i j) (y j) (x i),
              Field.mul_comm' (y j) (x i),
              ← Field.mul_assoc' (blockScalar ω i) (S i j) (x i * y j)]
        · simp [hj, hS.1 i j (Or.inr hj), Field.zero_mul, Field.mul_zero]
      · simp [hi, sumFin_zero]
    rw [hpre, sumFin_comm]
  rw [expand1, expand2, sumFin_comm (fun j i =>
    if rep ω i = r ∧ rep ω j = r then (blockScalar ω j * S j i) * (x j * y i) else 0),
    ← sumFin_add]
  have hzero : (fun i : Fin n => sumFin (fun j =>
      if rep ω i = r ∧ rep ω j = r then (blockScalar ω i * S i j) * (x j * y i) else 0) +
      sumFin (fun j =>
      if rep ω i = r ∧ rep ω j = r then (blockScalar ω j * S j i) * (x j * y i) else 0)) =
      fun _ => 0 := by
    funext i
    rw [← sumFin_add]
    have hinner : (fun j : Fin n =>
        (if rep ω i = r ∧ rep ω j = r then (blockScalar ω i * S i j) * (x j * y i) else 0) +
        (if rep ω i = r ∧ rep ω j = r then (blockScalar ω j * S j i) * (x j * y i) else 0)) =
        fun _ => 0 := by
      funext j
      by_cases hij : rep ω i = r ∧ rep ω j = r
      · simp [hij]
        rw [← Field.right_distrib, Field.add_comm' (blockScalar ω i * S i j),
            hS.2 i j hij.1 hij.2, Field.zero_mul]
      · simp [hij, Field.add_zero]
    rw [hinner, sumFin_zero]
  rw [hzero, sumFin_zero]

theorem bForm_skew_eq_neg {n : Nat} {ω : Mat K n} {r : Fin n} {S : Mat K n}
    (hS : IsBlockSkew ω r S) (x y : Vec K n) :
    bForm ω r x (mulVec S y) = -(bForm ω r (mulVec S x) y) := by
  have h := congrArg (fun z => -(bForm ω r (mulVec S x) y) + z) (bForm_blockSkew hS x y)
  rw [← Field.add_assoc', Field.neg_add_cancel, Field.zero_add', Field.add_zero] at h
  exact h

theorem mulVec_inUperp_of_blockG {n : Nat} {ω : Mat K n} {r : Fin n} {S : Mat K n}
    (hS : InBlockG ω r S) (x : Vec K n) : inUperp ω r (mulVec S x) := by
  refine ⟨mulVec_inW_of_blockSkew hS.1 x, fun u hu => ?_⟩
  rw [bForm_skew_eq_neg hS.1 u x, mulVec_eq_zero_of_blockU hS hu]
  change -((bSymmForm ω r).b (vzero K n) x) = 0
  rw [(bSymmForm ω r).zero_left, Field.neg_zero]

theorem mulVec_bracket {n : Nat} (A B : Mat K n) (x : Vec K n) :
    mulVec (matBracket A B) x = vsub (mulVec A (mulVec B x)) (mulVec B (mulVec A x)) := by
  funext i
  simp only [vsub_apply]
  rw [← mulVec_matMul A B x, ← mulVec_matMul B A x]
  unfold matBracket matSub mulVec
  rw [← sumFin_sub]
  apply sumFin_congr; intro j
  exact Field.sub_mul _ _ _

noncomputable def rank2Skew {n : Nat} (ω : Mat K n) (r : Fin n) (u v : Vec K n) : Mat K n :=
  fun i j => if rep ω i = r ∧ rep ω j = r then (u i * v j - v i * u j) * blockScalar ω j else 0

theorem rank2Skew_mulVec {n : Nat} (ω : Mat K n) (r : Fin n) {u v : Vec K n}
    (hu : inW ω r u) (hv : inW ω r v) (x : Vec K n) :
    mulVec (rank2Skew ω r u v) x =
      vsub (smul (bForm ω r v x) u) (smul (bForm ω r u x) v) := by
  funext i
  simp only [vsub_apply, smul_apply]
  by_cases hi : rep ω i = r
  · unfold mulVec rank2Skew bForm
    rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_sub]
    apply sumFin_congr; intro j
    by_cases hj : rep ω j = r
    · simp [hi, hj]
      rw [Field.sub_mul, Field.sub_mul]
      congr 1
      · calc (u i * v j * blockScalar ω j) * x j
          _ = u i * (v j * blockScalar ω j * x j) := by
              rw [Field.mul_assoc' (u i * v j) (blockScalar ω j) (x j),
                  Field.mul_assoc' (u i) (v j) (blockScalar ω j * x j),
                  ← Field.mul_assoc' (v j) (blockScalar ω j) (x j)]
          _ = (blockScalar ω j * v j * x j) * u i := by
              rw [Field.mul_comm' (v j) (blockScalar ω j),
                  Field.mul_comm' (u i) (blockScalar ω j * v j * x j)]
      · calc (v i * u j * blockScalar ω j) * x j
          _ = v i * (u j * blockScalar ω j * x j) := by
              rw [Field.mul_assoc' (v i * u j) (blockScalar ω j) (x j),
                  Field.mul_assoc' (v i) (u j) (blockScalar ω j * x j),
                  ← Field.mul_assoc' (u j) (blockScalar ω j) (x j)]
          _ = (blockScalar ω j * u j * x j) * v i := by
              rw [Field.mul_comm' (u j) (blockScalar ω j),
                  Field.mul_comm' (v i) (blockScalar ω j * u j * x j)]
    · simp [hi, hj, Field.zero_mul, Field.sub_self]
  · unfold mulVec rank2Skew
    have h0 : (fun j : Fin n =>
        (if rep ω i = r ∧ rep ω j = r then (u i * v j - v i * u j) * blockScalar ω j else 0) * x j) =
        fun _ => 0 := by
      funext j; simp [hi, Field.zero_mul]
    rw [h0, sumFin_zero, hu i hi, hv i hi, Field.mul_zero, Field.mul_zero, Field.sub_self]

theorem rank2Skew_inBlockG {n : Nat} (ω : Mat K n) (r : Fin n) {u v : Vec K n}
    (hu : inUperp ω r u) (hv : inUperp ω r v) : InBlockG ω r (rank2Skew ω r u v) := by
  refine ⟨⟨fun i j hij => ?_, fun i k hi hk => ?_⟩, fun a ha => ?_⟩
  · unfold rank2Skew
    rcases hij with hij | hij <;> simp [hij]
  · unfold rank2Skew
    simp [hi, hk]
    have h1 : blockScalar ω k * ((u k * v i - v k * u i) * blockScalar ω i) =
        (blockScalar ω k * blockScalar ω i) * (u k * v i - v k * u i) := by
      rw [Field.mul_comm' (u k * v i - v k * u i) (blockScalar ω i),
          ← Field.mul_assoc' (blockScalar ω k) (blockScalar ω i)]
    have h2 : blockScalar ω i * ((u i * v k - v i * u k) * blockScalar ω k) =
        (blockScalar ω k * blockScalar ω i) * (u i * v k - v i * u k) := by
      rw [Field.mul_comm' (u i * v k - v i * u k) (blockScalar ω k),
          ← Field.mul_assoc' (blockScalar ω i) (blockScalar ω k),
          Field.mul_comm' (blockScalar ω i) (blockScalar ω k)]
    rw [h1, h2, ← Field.left_distrib']
    have hcancel : (u k * v i - v k * u i) + (u i * v k - v i * u k) = 0 := by
      rw [Field.mul_comm' (u i) (v k), Field.mul_comm' (v i) (u k),
          Field.sub_eq_add_neg, Field.sub_eq_add_neg,
          Field.add_assoc',
          ← Field.add_assoc' (-(v k * u i)) (v k * u i) (-(u k * v i)),
          Field.neg_add_cancel, Field.zero_add', Field.add_neg_cancel]
    rw [hcancel, Field.mul_zero]
  · rw [rank2Skew_mulVec ω r hu.1 hv.1]
    have hU : BlockU ω r (fun i => if rep ω i = r then ω a i else 0) :=
      inSpan_mem (List.mem_map.mpr ⟨a, (mem_repsList ω a).mpr ha, rfl⟩)
    rw [bForm_symm ω r v, bForm_symm ω r u, hv.2 _ hU, hu.2 _ hU]
    funext i; simp [Field.zero_mul, Field.sub_self]

theorem block_g_zero_or_U_nondeg {n : Nat} (ω : Mat K n) (r : Fin n)
    (hnoab : HasNoNonzeroAbelianIdeal (K := K) (blockGLieAlg ω r)) :
    (∀ S : {S : Mat K n // InBlockG ω r S}, S.1 = fun _ _ => 0) ∨
    (∀ x : Vec K n, inRad ω r x → x = vzero K n) := by
  classical
  let LA := blockGLieAlg ω r
  let N_r : LieIdeal (K := K) LA :=
    { mem := fun S => ∀ x : Vec K n, inUperp ω r x → inRad ω r (mulVec S.1 x)
      zero_mem := fun x _ => by
        change inRad ω r (mulVec (fun _ _ => 0) x)
        have h0 : mulVec (fun _ _ => (0 : K)) x = vzero K n := by
          funext i; unfold mulVec; simp [Field.zero_mul, sumFin_zero]
        rw [h0]; exact inRad_zero ω r
      add_mem := fun {A B} hA hB x hx => by
        change inRad ω r (mulVec (matAdd A.1 B.1) x)
        rw [mulVec_matAdd]
        exact inRad_add ω r (hA x hx) (hB x hx)
      smul_mem := fun c {A} hA x hx => by
        change inRad ω r (mulVec (matSmul c A.1) x)
        rw [mulVec_matSmul]
        exact inRad_smul ω r c (hA x hx)
      bracket_mem := fun X {B} hB x hx => by
        change inRad ω r (mulVec (matBracket X.1 B.1) x)
        rw [mulVec_bracket]
        have hXB : mulVec X.1 (mulVec B.1 x) = vzero K n :=
          mulVec_eq_zero_of_blockU X.2 (hB x hx).1
        have hBX : inRad ω r (mulVec B.1 (mulVec X.1 x)) :=
          hB (mulVec X.1 x) (mulVec_inUperp_of_blockG X.2 x)
        have hneg : vsub (vzero K n) (mulVec B.1 (mulVec X.1 x)) =
            smul (-1 : K) (mulVec B.1 (mulVec X.1 x)) := by
          funext i; simp [Field.sub_eq_add_neg, Field.zero_add', Field.neg_mul, Field.one_mul']
        rw [hXB, hneg]
        exact inRad_smul ω r (-1) hBX }
  have hbr_vanish_Uperp : ∀ A B : {S : Mat K n // InBlockG ω r S},
      N_r.mem A → N_r.mem B →
      ∀ z : Vec K n, inUperp ω r z → mulVec (LA.bracket A B).1 z = vzero K n := by
    intro A B hA hB z hz
    change mulVec (matBracket A.1 B.1) z = vzero K n
    rw [mulVec_bracket, mulVec_eq_zero_of_blockU A.2 (hB z hz).1,
        mulVec_eq_zero_of_blockU B.2 (hA z hz).1]
    funext i; simp [Field.sub_self]
  have htriple : ∀ A B C : {S : Mat K n // InBlockG ω r S},
      N_r.mem A → N_r.mem B → N_r.mem C →
      LA.bracket C (LA.bracket A B) = LA.zero := by
    intro A B C hA hB hC
    apply Subtype.ext; funext i j
    have hmul_zero : ∀ y : Vec K n, mulVec (LA.bracket C (LA.bracket A B)).1 y = vzero K n := by
      intro y
      change mulVec (matBracket C.1 (LA.bracket A B).1) y = vzero K n
      rw [mulVec_bracket]
      have hCy_perp : inUperp ω r (mulVec C.1 y) := mulVec_inUperp_of_blockG C.2 y
      have hAB_Cy : mulVec (LA.bracket A B).1 (mulVec C.1 y) = vzero K n :=
        hbr_vanish_Uperp A B hA hB _ hCy_perp
      have hCAB_y : mulVec C.1 (mulVec (LA.bracket A B).1 y) = vzero K n := by
        apply bForm_nondeg_on_W ω r (mulVec_inW_of_blockSkew C.2.1 _)
        intro l _hl
        rw [bForm_symm]
        have hskew := bForm_skew_eq_neg C.2.1 (mulVec (LA.bracket A B).1 y) (basisVec l)
        rw [bForm_symm ω r (mulVec C.1 (mulVec (LA.bracket A B).1 y)) (basisVec l)] at hskew
        have hCw : inUperp ω r (mulVec C.1 (basisVec l)) := mulVec_inUperp_of_blockG C.2 (basisVec l)
        have hAB_Cw := hbr_vanish_Uperp A B hA hB _ hCw
        have hinner : bForm ω r (mulVec C.1 (basisVec l)) (mulVec (LA.bracket A B).1 y) = 0 := by
          rw [bForm_skew_eq_neg (LA.bracket A B).2.1 (mulVec C.1 (basisVec l)) y, hAB_Cw]
          change -((bSymmForm ω r).b (vzero K n) y) = 0
          rw [(bSymmForm ω r).zero_left, Field.neg_zero]
        have hneg := congrArg (fun z => -z) hskew
        rw [Field.neg_neg, bForm_symm, hinner, Field.neg_zero] at hneg
        exact hneg.symm
      rw [hCAB_y, hAB_Cy]
      funext m; simp [Field.sub_self]
    have hj := congrFun (hmul_zero (basisVec j)) i
    rw [mulVec_basisVec, vzero_apply] at hj
    exact hj
  have hLA_neg0 : LA.neg LA.zero = LA.zero := by
    rw [← LA.neg_one_smul, LA.smul_zero]
  have hN_zero : ∀ A : {S : Mat K n // InBlockG ω r S}, N_r.mem A → A = LA.zero := by
    let J_r : LieIdeal (K := K) LA :=
      { mem := fun Z => N_r.mem Z ∧ ∀ A : {S : Mat K n // InBlockG ω r S},
          N_r.mem A → LA.bracket A Z = LA.zero
        zero_mem := ⟨N_r.zero_mem, fun A _ => LA.bracket_zero_right A⟩
        add_mem := fun {Z1 Z2} h1 h2 => ⟨N_r.add_mem h1.1 h2.1, fun A hA => by
          rw [LA.bracket_add_right, h1.2 A hA, h2.2 A hA, LA.add_zero]⟩
        smul_mem := fun c {Z} hZ => ⟨N_r.smul_mem c hZ.1, fun A hA => by
          rw [LA.bracket_smul_right, hZ.2 A hA, LA.smul_zero]⟩
        bracket_mem := fun X {Z} hZ =>
          ⟨N_r.bracket_mem X hZ.1, fun A hA => by
            have hJ := LA.jacobi A X Z
            have hZA : LA.bracket Z A = LA.zero := by
              rw [LA.bracket_skew, hZ.2 A hA, hLA_neg0]
            have hAX : N_r.mem (LA.bracket A X) := by
              rw [LA.bracket_skew, ← LA.neg_one_smul]
              exact N_r.smul_mem (-1) (N_r.bracket_mem X hA)
            have hZ_AX : LA.bracket Z (LA.bracket A X) = LA.zero := by
              rw [LA.bracket_skew, hZ.2 (LA.bracket A X) hAX, hLA_neg0]
            rw [hZA, LA.bracket_zero_right, hZ_AX, LA.add_zero, LA.add_zero] at hJ
            exact hJ⟩ }
    have hJ_ab : IsAbelianIdeal LA J_r := fun {Z1 Z2} h1 h2 => h2.2 Z1 h1.1
    have hJ_zero := hnoab J_r hJ_ab
    have hN_ab : IsAbelianIdeal LA N_r := fun {A B} hA hB =>
      hJ_zero (LA.bracket A B) ⟨N_r.bracket_mem A hB, fun C hC => htriple A B C hA hB hC⟩
    exact hnoab N_r hN_ab
  by_cases hrad : ∀ x : Vec K n, inRad ω r x → x = vzero K n
  · exact Or.inr hrad
  · left
    have hexr : ∃ r0 : Vec K n, inRad ω r r0 ∧ r0 ≠ vzero K n := by
      apply Classical.byContradiction
      intro hno
      apply hrad; intro x hx
      apply Classical.byContradiction
      intro hne; exact hno ⟨x, hx, hne⟩
    rcases hexr with ⟨r0, hr0_rad, hr0_ne⟩
    intro S0
    have hcol_rad : ∀ j : Fin n, inRad ω r (mulVec S0.1 (basisVec j)) := by
      intro j
      let v := mulVec S0.1 (basisVec j)
      have hv_perp : inUperp ω r v := mulVec_inUperp_of_blockG S0.2 (basisVec j)
      let T : {S : Mat K n // InBlockG ω r S} :=
        ⟨rank2Skew ω r r0 v, rank2Skew_inBlockG ω r hr0_rad.2 hv_perp⟩
      have hTN : N_r.mem T := by
        intro x hx
        change inRad ω r (mulVec (rank2Skew ω r r0 v) x)
        rw [rank2Skew_mulVec ω r hr0_rad.2.1 hv_perp.1 x]
        have hr0x : bForm ω r r0 x = 0 := hx.2 r0 hr0_rad.1
        rw [hr0x]
        have heq : vsub (smul (bForm ω r v x) r0) (smul (0 : K) v) = smul (bForm ω r v x) r0 := by
          funext i; simp [Field.zero_mul, Field.sub_eq_add_neg, Field.neg_zero, Field.add_zero]
        rw [heq]
        exact inRad_smul ω r (bForm ω r v x) hr0_rad
      have hT0 : T = LA.zero := hN_zero T hTN
      have hTmul0 : ∀ x : Vec K n, mulVec (rank2Skew ω r r0 v) x = vzero K n := by
        intro x
        have hmat : rank2Skew ω r r0 v = fun _ _ => 0 := congrArg Subtype.val hT0
        rw [hmat]; funext i; unfold mulVec; simp [Field.zero_mul, sumFin_zero]
      by_cases hv0 : v = vzero K n
      · change inRad ω r v
        rw [hv0]; exact inRad_zero ω r
      · have hexi : ∃ i : Fin n, v i ≠ 0 := by
          apply Classical.byContradiction
          intro hno
          apply hv0; funext i
          apply Classical.byContradiction
          intro hne; exact hno ⟨i, hne⟩
        rcases hexi with ⟨i, hvi⟩
        have hir : rep ω i = r := by
          apply Classical.byContradiction
          intro hne; exact hvi (hv_perp.1 i hne)
        have hbi := hTmul0 (basisVec i)
        rw [rank2Skew_mulVec ω r hr0_rad.2.1 hv_perp.1 (basisVec i),
            bForm_basisVec_right ω r v hir,
            bForm_basisVec_right ω r r0 hir] at hbi
        have hrel : smul (blockScalar ω i * v i) r0 = smul (blockScalar ω i * r0 i) v := by
          funext m
          have hm := congrFun hbi m
          simp only [vsub_apply, smul_apply, vzero_apply] at hm
          have hadd := congrArg (fun z => z + (blockScalar ω i * r0 i) * v m) hm
          rw [Field.sub_eq_add_neg, Field.add_assoc', Field.neg_add_cancel,
              Field.add_zero, Field.zero_add'] at hadd
          exact hadd
        have hbv_ne : blockScalar ω i * v i ≠ 0 :=
          Field.mul_ne_zero (blockScalar_ne_zero ω i) hvi
        have hr0i : r0 i ≠ 0 := by
          intro hr0i0
          apply hr0_ne
          have h0 : smul (blockScalar ω i * v i) r0 = vzero K n := by
            rw [hrel, hr0i0, Field.mul_zero]
            funext m; simp [Field.zero_mul]
          funext m
          have hm := congrFun h0 m
          simp only [smul_apply, vzero_apply] at hm
          have hinv := congrArg (fun z => Field.inv (blockScalar ω i * v i) * z) hm
          rw [← Field.mul_assoc', Field.inv_mul_cancel hbv_ne, Field.one_mul', Field.mul_zero] at hinv
          exact hinv
        have hbr0_ne : blockScalar ω i * r0 i ≠ 0 :=
          Field.mul_ne_zero (blockScalar_ne_zero ω i) hr0i
        have hv_eq : v = smul (Field.inv (blockScalar ω i * r0 i) * (blockScalar ω i * v i)) r0 := by
          funext m
          have hm := congrArg (fun z => Field.inv (blockScalar ω i * r0 i) * z) (congrFun hrel m)
          simp only [smul_apply] at hm ⊢
          rw [← Field.mul_assoc' (Field.inv (blockScalar ω i * r0 i)) (blockScalar ω i * r0 i) (v m),
              Field.inv_mul_cancel hbr0_ne, Field.one_mul', ← Field.mul_assoc'] at hm
          exact hm.symm
        change inRad ω r v
        rw [hv_eq]
        exact inRad_smul ω r _ hr0_rad
    have hS0N : N_r.mem S0 := by
      intro x _
      rw [vec_eq_vsumFin_basisVec x, mulVec_vsumFin]
      apply inRad_vsumFin
      intro j
      rw [mulVec_smul]
      exact inRad_smul ω r (x j) (hcol_rad j)
    exact congrArg Subtype.val (hN_zero S0 hS0N)

end RadicalTrichotomy

section BlockSOIsoAndMain

variable {K : Type} [Field K]

theorem inW_sub {n : Nat} (ω : Mat K n) (r : Fin n) {x y : Vec K n}
    (hx : inW ω r x) (hy : inW ω r y) : inW ω r (vsub x y) := by
  intro i hi
  simp only [vsub_apply, hx i hi, hy i hi, Field.sub_self]

theorem bForm_add_right {n : Nat} (ω : Mat K n) (r : Fin n) (x y z : Vec K n) :
    bForm ω r x (vadd y z) = bForm ω r x y + bForm ω r x z :=
  (bSymmForm ω r).add_right x y z

theorem bForm_sub_right {n : Nat} (ω : Mat K n) (r : Fin n) (x y z : Vec K n) :
    bForm ω r x (vsub y z) = bForm ω r x y - bForm ω r x z :=
  (bSymmForm ω r).sub_right x y z

theorem bForm_smul_right {n : Nat} (ω : Mat K n) (r : Fin n) (c : K) (x y : Vec K n) :
    bForm ω r x (smul c y) = c * bForm ω r x y :=
  (bSymmForm ω r).smul_right c x y

theorem bForm_vsumFin_right {n m : Nat} (ω : Mat K n) (r : Fin n)
    (x : Vec K n) (f : Fin m → Vec K n) :
    bForm ω r x (vsumFin f) = sumFin (fun a => bForm ω r x (f a)) :=
  (bSymmForm ω r).vsumFin_right x f

theorem bForm_vsumFin_left {n m : Nat} (ω : Mat K n) (r : Fin n)
    (f : Fin m → Vec K n) (y : Vec K n) :
    bForm ω r (vsumFin f) y = sumFin (fun a => bForm ω r (f a) y) :=
  (bSymmForm ω r).vsumFin_left f y

theorem block_iso_so_of_nondeg {n : Nat} (ω : Mat K n) (r : Fin n)
    (h2 : (1 + 1 : K) ≠ 0) (hsqrt : ∀ a : K, ∃ s : K, s * s = a)
    (hrad : ∀ x : Vec K n, inRad ω r x → x = vzero K n) :
    ∃ (m : Nat), Nonempty (LieEquiv K (blockGLieAlg ω r) (soLieAlg K m)) := by
  classical
  have hU_nondeg : ∀ x, inSpan (blockUList ω r) x →
      (∀ y, inSpan (blockUList ω r) y → (bSymmForm ω r).b x y = 0) → x = vzero K n := by
    intro x hx hy
    apply hrad x
    refine ⟨hx, blockU_inW ω r hx, fun u hu => ?_⟩
    rw [bForm_symm]
    exact hy u hu
  obtain ⟨d, eU, heU_in, heU_orth, heU_span⟩ :=
    extract_onb_of_nondeg (bSymmForm ω r) h2 hsqrt (blockUList ω r) hU_nondeg
  let projU : Vec K n → Vec K n :=
    fun x => vsumFin (fun a : Fin d => smul (bForm ω r (eU a) x) (eU a))
  let projPerp : Vec K n → Vec K n := fun x => vsub x (projU x)
  have hprojU_inU : ∀ x : Vec K n, BlockU ω r (projU x) := by
    intro x
    apply vsumFin_inSpan
    intro a
    exact inSpan_smul _ (heU_in a)
  have hprojU_inW : ∀ x : Vec K n, inW ω r (projU x) :=
    fun x => blockU_inW ω r (hprojU_inU x)
  have hprojPerp_inW : ∀ {x : Vec K n}, inW ω r x → inW ω r (projPerp x) :=
    fun hx => inW_sub ω r hx (hprojU_inW _)
  have hprojPerp_eU : ∀ (x : Vec K n) (a : Fin d), bForm ω r (eU a) (projPerp x) = 0 := by
    intro x a
    dsimp only [projPerp, projU]
    have heU_orth' : ∀ a c : Fin d, bForm ω r (eU a) (eU c) = if a = c then 1 else 0 := heU_orth
    rw [bForm_sub_right, bForm_vsumFin_right, sumFin_single a]
    · rw [bForm_smul_right, heU_orth' a a]; simp [Field.mul_one, Field.sub_self]
    · intro c hc
      rw [bForm_smul_right, heU_orth' a c]; simp [Ne.symm hc, Field.mul_zero]
  have hprojPerp_inUperp : ∀ {x : Vec K n}, inW ω r x → inUperp ω r (projPerp x) := by
    intro x hx
    refine ⟨hprojPerp_inW hx, fun u hu => ?_⟩
    obtain ⟨coeffs, rfl⟩ := (heU_span u).mp hu
    rw [bForm_vsumFin_left]
    have h0 : (fun a : Fin d => bForm ω r (smul (coeffs a) (eU a)) (projPerp x)) = fun _ => 0 := by
      funext a
      rw [bForm_symm, bForm_smul_right, bForm_symm, hprojPerp_eU x a, Field.mul_zero]
    rw [h0, sumFin_zero]
  have hprojPerp_self : ∀ {x : Vec K n}, inUperp ω r x → projPerp x = x := by
    intro x hx
    dsimp only [projPerp, projU]
    have h0 : vsumFin (fun a : Fin d => smul (bForm ω r (eU a) x) (eU a)) = vzero K n := by
      funext i; simp only [vsumFin_apply, vzero_apply]
      have hz : (fun a : Fin d => smul (bForm ω r (eU a) x) (eU a) i) = fun _ => 0 := by
        funext a; simp only [smul_apply, hx.2 (eU a) (heU_in a), Field.zero_mul]
      rw [hz, sumFin_zero]
    rw [h0]; funext i; simp [Field.sub_eq_add_neg, Field.neg_zero, Field.add_zero]
  have hprojPerp_add : ∀ x y : Vec K n, projPerp (vadd x y) = vadd (projPerp x) (projPerp y) := by
    intro x y; funext i
    simp only [projPerp, projU, vsub_apply, vadd_apply, vsumFin_apply, smul_apply]
    have hsum : sumFin (fun a : Fin d => bForm ω r (eU a) (vadd x y) * eU a i) =
        sumFin (fun a : Fin d => bForm ω r (eU a) x * eU a i) +
        sumFin (fun a : Fin d => bForm ω r (eU a) y * eU a i) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro a
      rw [bForm_add_right, Field.right_distrib]
    rw [hsum, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.sub_eq_add_neg, Field.neg_add,
        Field.add_assoc', ← Field.add_assoc' (y i) (- _) (- _),
        Field.add_comm' (y i) (- _), Field.add_assoc', ← Field.add_assoc']
  have hprojPerp_smul : ∀ (c : K) (x : Vec K n), projPerp (smul c x) = smul c (projPerp x) := by
    intro c x; funext i
    simp only [projPerp, projU, vsub_apply, smul_apply, vsumFin_apply]
    have hsum : sumFin (fun a : Fin d => bForm ω r (eU a) (smul c x) * eU a i) =
        c * sumFin (fun a : Fin d => bForm ω r (eU a) x * eU a i) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro a
      rw [bForm_smul_right, Field.mul_assoc']
    rw [hsum, Field.mul_sub]
  have hprojPerp_zero : projPerp (vzero K n) = vzero K n := by
    funext i
    simp only [projPerp, projU, vsub_apply, vzero_apply, vsumFin_apply, smul_apply]
    have h0 : (fun a : Fin d => bForm ω r (eU a) (vzero K n) * eU a i) = fun _ => 0 := by
      funext a
      change (bSymmForm ω r).b (eU a) (vzero K n) * eU a i = 0
      rw [(bSymmForm ω r).zero_right, Field.zero_mul]
    rw [h0, sumFin_zero, Field.sub_self]
  let wGens : List (Vec K n) :=
    ((List.finRange n).filter (fun i => decide (rep ω i = r))).map basisVec
  have hwGens_iff : ∀ x : Vec K n, inSpan wGens x ↔ inW ω r x := by
    intro x
    constructor
    · intro hx
      refine inSpan_closed (inW ω r) (inW_zero ω r) (fun _ _ => inW_add ω r)
        (fun c _ => inW_smul ω r c) wGens ?_ x hx
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      have hjr : rep ω j = r := of_decide_eq_true (List.mem_filter.mp hj).2
      intro i hi
      have hij : i ≠ j := fun h => hi (h ▸ hjr)
      simp [hij]
    · intro hx
      rw [vec_eq_vsumFin_basisVec x]
      apply vsumFin_inSpan
      intro j
      by_cases hj : rep ω j = r
      · apply inSpan_smul
        apply inSpan_mem
        exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩, rfl⟩
      · have h0 : smul (x j) (basisVec j) = vzero K n := by
          rw [hx j hj]; funext i; simp [Field.zero_mul]
        rw [h0]; exact inSpan_zero wGens
  let perpList : List (Vec K n) := wGens.map projPerp
  have hperp_iff : ∀ x : Vec K n, inSpan perpList x ↔ inUperp ω r x := by
    intro x
    constructor
    · intro hx
      refine inSpan_closed (inUperp ω r) (inUperp_zero ω r) (fun _ _ => inUperp_add ω r)
        (fun c _ => inUperp_smul ω r c) perpList ?_ x hx
      intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact hprojPerp_inUperp ((hwGens_iff w).mp (inSpan_mem hw))
    · intro hx
      have hmap := inSpan_map_linear projPerp hprojPerp_add hprojPerp_smul hprojPerp_zero
        wGens x ((hwGens_iff x).mpr hx.1)
      rw [hprojPerp_self hx] at hmap
      exact hmap
  have hperp_nondeg : ∀ x, inSpan perpList x →
      (∀ y, inSpan perpList y → (bSymmForm ω r).b x y = 0) → x = vzero K n := by
    intro x hx hy
    have hxU : inUperp ω r x := (hperp_iff x).mp hx
    apply bForm_nondeg_on_W ω r hxU.1
    intro i hi
    have hbasis_W : inW ω r (basisVec i) := by
      intro j hj
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      simp [hij]
    have hsplit : basisVec i = vadd (projU (basisVec i)) (projPerp (basisVec i)) := by
      funext l
      simp only [projPerp, vadd_apply, vsub_apply]
      rw [Field.sub_eq_add_neg, Field.add_comm' (basisVec i l), ← Field.add_assoc',
          Field.add_neg_cancel, Field.zero_add']
    rw [hsplit, bForm_add_right]
    have h1 : bForm ω r x (projU (basisVec i)) = 0 := by
      rw [bForm_symm]; exact hxU.2 _ (hprojU_inU _)
    have h2 : bForm ω r x (projPerp (basisVec i)) = 0 :=
      hy _ ((hperp_iff _).mpr (hprojPerp_inUperp hbasis_W))
    rw [h1, h2, Field.add_zero]
  obtain ⟨m, onb, honb_in, honb_orth, honb_span⟩ :=
    extract_onb_of_nondeg (bSymmForm ω r) h2 hsqrt perpList hperp_nondeg
  have honb_perp : ∀ a : Fin m, inUperp ω r (onb a) :=
    fun a => (hperp_iff (onb a)).mp (honb_in a)
  have hy_expand : ∀ {y : Vec K n}, inUperp ω r y →
      y = vsumFin (fun b : Fin m => smul (bForm ω r (onb b) y) (onb b)) := by
    intro y hy
    obtain ⟨coeffs, rfl⟩ := (honb_span y).mp ((hperp_iff y).mpr hy)
    apply congrArg vsumFin; funext b
    change smul (coeffs b) (onb b) =
      smul ((bSymmForm ω r).b (onb b) (vsumFin fun a => smul (coeffs a) (onb a))) (onb b)
    rw [onb_dot_vsumFin (bSymmForm ω r) onb honb_orth coeffs b]
  let toMat (S : Mat K n) : Mat K m := fun a c => bForm ω r (onb a) (mulVec S (onb c))
  let fromMat (A : Mat K m) : Mat K n :=
    fun i j =>
      if rep ω i = r ∧ rep ω j = r then
        (sumFin (fun a : Fin m => sumFin (fun b : Fin m => A a b * onb a i * onb b j))) * blockScalar ω j
      else 0
  have hmulVec_fromMat : ∀ (A : Mat K m) (x : Vec K n),
      mulVec (fromMat A) x =
        vsumFin (fun a : Fin m => smul (sumFin (fun b : Fin m => A a b * bForm ω r (onb b) x)) (onb a)) := by
    intro A x
    funext i
    simp only [vsumFin_apply, smul_apply]
    by_cases hi : rep ω i = r
    · unfold mulVec fromMat bForm
      have step1 :
          sumFin (fun j : Fin n =>
            (if rep ω i = r ∧ rep ω j = r then
              sumFin (fun a => sumFin (fun b => A a b * onb a i * onb b j)) * blockScalar ω j else 0) * x j) =
          sumFin (fun j : Fin n =>
            sumFin (fun a : Fin m =>
              (sumFin (fun b : Fin m => A a b * (if rep ω j = r then blockScalar ω j * onb b j * x j else 0))) * onb a i)) := by
        apply sumFin_congr; intro j
        by_cases hj : rep ω j = r
        · simp only [hi, hj, and_self, ↓reduceIte]
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          apply sumFin_congr; intro a
          rw [← sumFin_mul_right, ← sumFin_mul_right]
          symm; rw [← sumFin_mul_right]; symm
          apply sumFin_congr; intro b
          calc (A a b * onb a i * onb b j) * blockScalar ω j * x j
            _ = (A a b * (onb b j * blockScalar ω j * x j)) * onb a i := by
                rw [Field.mul_assoc' (A a b) (onb a i) (onb b j),
                    Field.mul_comm' (onb a i) (onb b j),
                    ← Field.mul_assoc' (A a b) (onb b j) (onb a i),
                    Field.mul_assoc' (A a b * onb b j) (onb a i) (blockScalar ω j),
                    Field.mul_comm' (onb a i) (blockScalar ω j),
                    ← Field.mul_assoc' (A a b * onb b j) (blockScalar ω j) (onb a i),
                    Field.mul_assoc' (A a b * onb b j * blockScalar ω j) (onb a i) (x j),
                    Field.mul_comm' (onb a i) (x j),
                    ← Field.mul_assoc' (A a b * onb b j * blockScalar ω j) (x j) (onb a i),
                    Field.mul_assoc' (A a b) (onb b j) (blockScalar ω j),
                    Field.mul_assoc' (A a b) (onb b j * blockScalar ω j) (x j)]
            _ = (A a b * (blockScalar ω j * onb b j * x j)) * onb a i := by
                rw [Field.mul_comm' (onb b j) (blockScalar ω j)]
        · simp only [hi, hj, and_false, ↓reduceIte, Field.zero_mul, Field.mul_zero, sumFin_zero]
      rw [step1, sumFin_comm]
      apply sumFin_congr; intro a
      rw [sumFin_mul_right]
      have hswap :
          sumFin (fun j : Fin n => sumFin (fun b : Fin m =>
            A a b * (if rep ω j = r then blockScalar ω j * onb b j * x j else 0))) =
          sumFin (fun b : Fin m =>
            A a b * sumFin (fun j : Fin n => if rep ω j = r then blockScalar ω j * onb b j * x j else 0)) := by
        rw [sumFin_comm]
        apply sumFin_congr; intro b
        exact sumFin_mul_left (A a b) _
      rw [hswap]
    · unfold mulVec fromMat
      have hL : (fun j : Fin n =>
          (if rep ω i = r ∧ rep ω j = r then
            sumFin (fun a => sumFin (fun b => A a b * onb a i * onb b j)) * blockScalar ω j else 0) * x j) =
          fun _ => 0 := by
        funext j; simp [hi, Field.zero_mul]
      have hR : (fun a : Fin m => sumFin (fun b => A a b * bForm ω r (onb b) x) * onb a i) =
          fun _ => 0 := by
        funext a; rw [(honb_perp a).1 i hi, Field.mul_zero]
      rw [hL, hR, sumFin_zero, sumFin_zero]
  have hfromMat_inG : ∀ A : {A : Mat K m // IsSkewMat (K := K) A}, InBlockG ω r (fromMat A.1) := by
    intro A
    refine ⟨⟨fun i j hij => ?_, fun i k hi hk => ?_⟩, fun a ha => ?_⟩
    · dsimp only [fromMat]
      rcases hij with h1 | h1 <;> simp [h1]
    · dsimp only [fromMat]
      simp only [hi, hk, and_self, ↓reduceIte]
      have h1 : blockScalar ω k * (sumFin (fun a => sumFin (fun b => A.1 a b * onb a k * onb b i)) * blockScalar ω i) =
          (blockScalar ω k * blockScalar ω i) *
            sumFin (fun a => sumFin (fun b => A.1 a b * (onb a k * onb b i))) := by
        rw [Field.mul_comm' (sumFin _) (blockScalar ω i),
            ← Field.mul_assoc' (blockScalar ω k) (blockScalar ω i)]
        congr 1
        apply sumFin_congr; intro a
        apply sumFin_congr; intro b
        exact Field.mul_assoc' (A.1 a b) (onb a k) (onb b i)
      have h2' : blockScalar ω i * (sumFin (fun a => sumFin (fun b => A.1 a b * onb a i * onb b k)) * blockScalar ω k) =
          (blockScalar ω k * blockScalar ω i) *
            sumFin (fun a => sumFin (fun b => A.1 b a * (onb a k * onb b i))) := by
        rw [Field.mul_comm' (sumFin _) (blockScalar ω k),
            ← Field.mul_assoc' (blockScalar ω i) (blockScalar ω k),
            Field.mul_comm' (blockScalar ω i) (blockScalar ω k)]
        congr 1
        rw [sumFin_comm]
        apply sumFin_congr; intro a
        apply sumFin_congr; intro b
        rw [Field.mul_assoc' (A.1 b a) (onb b i) (onb a k),
            Field.mul_comm' (onb b i) (onb a k)]
      rw [h1, h2', ← Field.left_distrib', ← sumFin_add]
      have hz : (fun a : Fin m =>
          sumFin (fun b : Fin m => A.1 a b * (onb a k * onb b i)) +
          sumFin (fun b : Fin m => A.1 b a * (onb a k * onb b i))) = fun _ => 0 := by
        funext a
        rw [← sumFin_add]
        have hz2 : (fun b : Fin m =>
            A.1 a b * (onb a k * onb b i) + A.1 b a * (onb a k * onb b i)) = fun _ => 0 := by
          funext b
          rw [← Field.right_distrib, A.2 a b, Field.zero_mul]
        rw [hz2, sumFin_zero]
      rw [hz, sumFin_zero, Field.mul_zero]
    · rw [hmulVec_fromMat A.1]
      have hU : BlockU ω r (fun i => if rep ω i = r then ω a i else 0) :=
        inSpan_mem (List.mem_map.mpr ⟨a, (mem_repsList ω a).mpr ha, rfl⟩)
      funext i; simp only [vsumFin_apply, smul_apply, vzero_apply]
      have hz : (fun b : Fin m => sumFin (fun c =>
          A.1 b c * bForm ω r (onb c) (fun i => if rep ω i = r then ω a i else 0)) * onb b i) =
          fun _ => 0 := by
        funext b
        have hz2 : (fun c : Fin m =>
            A.1 b c * bForm ω r (onb c) (fun i => if rep ω i = r then ω a i else 0)) = fun _ => 0 := by
          funext c
          rw [bForm_symm, (honb_perp c).2 _ hU, Field.mul_zero]
        rw [hz2, sumFin_zero, Field.zero_mul]
      rw [hz, sumFin_zero]
  have htoMat_skew : ∀ S : {S : Mat K n // InBlockG ω r S}, IsSkewMat (K := K) (toMat S.1) := by
    intro S a c
    dsimp only [toMat]
    rw [bForm_symm ω r (onb c) (mulVec S.1 (onb a)), Field.add_comm']
    exact bForm_blockSkew S.2.1 (onb a) (onb c)
  have honb_orth' : ∀ a c : Fin m, bForm ω r (onb a) (onb c) = if a = c then 1 else 0 := honb_orth
  refine ⟨m, ⟨{
    toFun := fun S => ⟨toMat S.1, htoMat_skew S⟩
    invFun := fun A => ⟨fromMat A.1, hfromMat_inG A⟩
    left_inv := fun S => by
      apply Subtype.ext; funext i j
      change fromMat (toMat S.1) i j = S.1 i j
      rw [← congrFun (mulVec_basisVec (fromMat (toMat S.1)) j) i,
          ← congrFun (mulVec_basisVec S.1 j) i]
      by_cases hj : rep ω j = r
      · have hbasisW : inW ω r (basisVec j) := by
          intro l hl
          have hlj : l ≠ j := fun h => hl (h ▸ hj)
          simp [hlj]
        have hsplit : basisVec j = vadd (projU (basisVec j)) (projPerp (basisVec j)) := by
          funext l
          simp only [projPerp, vadd_apply, vsub_apply]
          rw [Field.sub_eq_add_neg, Field.add_comm' (basisVec j l), ← Field.add_assoc',
              Field.add_neg_cancel, Field.zero_add']
        have hS_perp : mulVec S.1 (basisVec j) = mulVec S.1 (projPerp (basisVec j)) := by
          have htmp := congrArg (mulVec S.1) hsplit
          rw [mulVec_vadd, mulVec_eq_zero_of_blockU S.2 (hprojU_inU (basisVec j))] at htmp
          rw [htmp]; funext l; simp [Field.zero_add']
        have hPerp_eq : projPerp (basisVec j) =
            vsumFin (fun b : Fin m => smul (bForm ω r (onb b) (basisVec j)) (onb b)) := by
          rw [hy_expand (hprojPerp_inUperp hbasisW)]
          apply congrArg vsumFin; funext b
          apply congrArg (fun c => smul c (onb b))
          have htmp := congrArg (bForm ω r (onb b)) hsplit
          have h0 : bForm ω r (onb b) (projU (basisVec j)) = 0 := by
            rw [bForm_symm]; exact (honb_perp b).2 _ (hprojU_inU _)
          rw [bForm_add_right, h0, Field.zero_add'] at htmp
          exact htmp.symm
        have hLHS := congrFun (hmulVec_fromMat (toMat S.1) (basisVec j)) i
        rw [hLHS]
        rw [hS_perp, hPerp_eq, mulVec_vsumFin]
        have hS_onb : ∀ b : Fin m, mulVec S.1 (onb b) =
            vsumFin (fun a : Fin m => smul (toMat S.1 a b) (onb a)) := fun b =>
          hy_expand (mulVec_inUperp_of_blockG S.2 (onb b))
        simp only [vsumFin_apply, smul_apply]
        have hexp : sumFin (fun b : Fin m =>
            mulVec S.1 (smul (bForm ω r (onb b) (basisVec j)) (onb b)) i) =
          sumFin (fun a : Fin m =>
            sumFin (fun b : Fin m => toMat S.1 a b * bForm ω r (onb b) (basisVec j)) * onb a i) := by
          have h1 : (fun b : Fin m => mulVec S.1 (smul (bForm ω r (onb b) (basisVec j)) (onb b)) i) =
              fun b : Fin m => sumFin (fun a : Fin m =>
                (toMat S.1 a b * bForm ω r (onb b) (basisVec j)) * onb a i) := by
            funext b
            rw [mulVec_smul, smul_apply, hS_onb b, vsumFin_apply, ← sumFin_mul_left]
            apply sumFin_congr; intro a
            rw [smul_apply, ← Field.mul_assoc', Field.mul_comm' (bForm ω r (onb b) (basisVec j)) (toMat S.1 a b)]
          rw [h1, sumFin_comm]
          apply sumFin_congr; intro a
          exact sumFin_mul_right _ _
        exact hexp.symm
      · have hS0 : S.1 i j = 0 := S.2.1.1 i j (Or.inr hj)
        have hF0 : fromMat (toMat S.1) i j = 0 := by
          dsimp only [fromMat]; simp [hj]
        have h1 : mulVec (fromMat (toMat S.1)) (basisVec j) i = fromMat (toMat S.1) i j :=
          congrFun (mulVec_basisVec _ j) i
        have h2' : mulVec S.1 (basisVec j) i = S.1 i j :=
          congrFun (mulVec_basisVec S.1 j) i
        rw [h1, h2', hF0, hS0]
    right_inv := fun A => by
      apply Subtype.ext; funext a c
      change bForm ω r (onb a) (mulVec (fromMat A.1) (onb c)) = A.1 a c
      rw [hmulVec_fromMat A.1 (onb c)]
      change (bSymmForm ω r).b (onb a) _ = A.1 a c
      rw [onb_dot_vsumFin (bSymmForm ω r) onb honb_orth _ a]
      rw [sumFin_single c]
      · rw [honb_orth' c c]; simp [Field.mul_one]
      · intro b hb; rw [honb_orth' b c]; simp [hb, Field.mul_zero]
    map_add := fun S1 S2 => by
      apply Subtype.ext; funext a c
      change bForm ω r (onb a) (mulVec (matAdd S1.1 S2.1) (onb c)) =
        bForm ω r (onb a) (mulVec S1.1 (onb c)) + bForm ω r (onb a) (mulVec S2.1 (onb c))
      rw [mulVec_matAdd, bForm_add_right]
    map_smul := fun t S => by
      apply Subtype.ext; funext a c
      change bForm ω r (onb a) (mulVec (matSmul t S.1) (onb c)) =
        t * bForm ω r (onb a) (mulVec S.1 (onb c))
      rw [mulVec_matSmul, bForm_smul_right]
    map_bracket := fun S1 S2 => by
      apply Subtype.ext; funext a c
      change bForm ω r (onb a) (mulVec (matBracket S1.1 S2.1) (onb c)) =
        matBracket (toMat S1.1) (toMat S2.1) a c
      rw [mulVec_bracket, bForm_sub_right]
      have hcomp : ∀ X Y : {S : Mat K n // InBlockG ω r S},
          bForm ω r (onb a) (mulVec X.1 (mulVec Y.1 (onb c))) =
            matMul (toMat X.1) (toMat Y.1) a c := by
        intro X Y
        have hy : mulVec Y.1 (onb c) =
            vsumFin (fun b : Fin m => smul (toMat Y.1 b c) (onb b)) :=
          hy_expand (mulVec_inUperp_of_blockG Y.2 (onb c))
        have hstep : bForm ω r (onb a) (mulVec X.1 (mulVec Y.1 (onb c))) =
            sumFin (fun b : Fin m => bForm ω r (onb a) (mulVec X.1 (smul (toMat Y.1 b c) (onb b)))) := by
          rw [hy, mulVec_vsumFin, bForm_vsumFin_right]
        rw [hstep]
        unfold matMul
        apply sumFin_congr; intro b
        rw [mulVec_smul, bForm_smul_right]
        exact Field.mul_comm' (toMat Y.1 b c) (toMat X.1 a b)
      rw [hcomp S1 S2, hcomp S2 S1]
      rfl }⟩⟩

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => exfalso; omega

theorem sumFin2_eq {α : Type} [Field α] (f : Fin 2 → α) :
    sumFin f = f 0 + f 1 := by
  change f 0 + (f 1 + 0) = f 0 + f 1
  rw [Field.add_zero]

theorem so_dim0_zero (A : {A : Mat K 0 // IsSkewMat (K := K) A}) :
    A.1 = fun _ _ => 0 := by
  funext i j; exact Fin.elim0 i

theorem so_dim1_zero (h2 : (1 + 1 : K) ≠ 0) (A : {A : Mat K 1 // IsSkewMat (K := K) A}) :
    A.1 = fun _ _ => 0 := by
  funext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  have hskew := A.2 0 0
  have h2A : (1 + 1 : K) * A.1 0 0 = 0 := by
    rw [Field.right_distrib, Field.one_mul']; exact hskew
  have hinv := congrArg (fun z => Field.inv (1 + 1 : K) * z) h2A
  rw [← Field.mul_assoc', Field.inv_mul_cancel h2, Field.one_mul', Field.mul_zero] at hinv
  exact hinv

theorem so_dim2_abelian (h2 : (1 + 1 : K) ≠ 0)
    (A B : {A : Mat K 2 // IsSkewMat (K := K) A}) :
    (soLieAlg K 2).bracket A B = (soLieAlg K 2).zero := by
  have hdiag : ∀ M : {M : Mat K 2 // IsSkewMat (K := K) M}, ∀ i : Fin 2, M.1 i i = 0 := by
    intro M i
    have h2M : (1 + 1 : K) * M.1 i i = 0 := by
      rw [Field.right_distrib, Field.one_mul']; exact M.2 i i
    have hinv := congrArg (fun z => Field.inv (1 + 1 : K) * z) h2M
    rw [← Field.mul_assoc', Field.inv_mul_cancel h2, Field.one_mul', Field.mul_zero] at hinv
    exact hinv
  have hoff : ∀ M : {M : Mat K 2 // IsSkewMat (K := K) M}, M.1 1 0 = -(M.1 0 1) := by
    intro M
    have h := congrArg (fun z => z + -(M.1 0 1)) (M.2 1 0)
    rw [Field.add_assoc', Field.add_neg_cancel, Field.add_zero, Field.zero_add'] at h
    exact h
  apply Subtype.ext; funext i j
  change matBracket A.1 B.1 i j = 0
  unfold matBracket matSub matMul
  rw [sumFin2_eq, sumFin2_eq]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · rw [hdiag A 0, hdiag B 0, hoff A, hoff B,
        Field.zero_mul, Field.zero_add', Field.zero_add',
        Field.mul_neg, Field.mul_neg, Field.mul_comm' (B.1 0 1) (A.1 0 1), Field.sub_self]
  · simp [hdiag A 0, hdiag A 1, hdiag B 0, hdiag B 1,
          Field.zero_mul, Field.mul_zero, Field.zero_add', Field.sub_self]
  · simp [hdiag A 0, hdiag A 1, hdiag B 0, hdiag B 1,
          Field.zero_mul, Field.mul_zero, Field.zero_add', Field.sub_self]
  · rw [hdiag A 1, hdiag B 1, hoff A, hoff B,
        Field.mul_zero, Field.add_zero, Field.add_zero,
        Field.neg_mul, Field.neg_mul, Field.mul_comm' (B.1 0 1) (A.1 0 1), Field.sub_self]

theorem so_dim_ge_three {m : Nat} (h2 : (1 + 1 : K) ≠ 0)
    (hnoab : HasNoNonzeroAbelianIdeal (K := K) (soLieAlg K m))
    (hne : ∃ A : {A : Mat K m // IsSkewMat (K := K) A}, A.1 ≠ fun _ _ => 0) :
    3 ≤ m := by
  by_cases hm : 3 ≤ m
  · exact hm
  · exfalso
    rcases hne with ⟨A, hA⟩
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact hA (so_dim0_zero A)
    · exact hA (so_dim1_zero h2 A)
    · let topIdeal : LieIdeal (K := K) (soLieAlg K 2) :=
        { mem := fun _ => True
          zero_mem := trivial
          add_mem := fun _ _ => trivial
          smul_mem := fun _ _ _ => trivial
          bracket_mem := fun _ _ _ => trivial }
      have htop_ab : IsAbelianIdeal (soLieAlg K 2) topIdeal :=
        fun {X Y} _ _ => so_dim2_abelian h2 X Y
      have h0 := hnoab topIdeal htop_ab A trivial
      exact hA (congrArg Subtype.val h0)

def isBlockNonzero {n : Nat} (ω : Mat K n) (r : Fin n) : Prop :=
  ∃ S : {S : Mat K n // InBlockG ω r S}, S.1 ≠ fun _ _ => 0

noncomputable def activeReps {n : Nat} (ω : Mat K n) : List (Fin n) :=
  letI := Classical.propDecidable
  (repsList ω).filter (fun r => decide (isBlockNonzero ω r))

theorem mem_activeReps {n : Nat} (ω : Mat K n) (r : Fin n) :
    r ∈ activeReps ω ↔ r ∈ repsList ω ∧ isBlockNonzero ω r := by
  unfold activeReps
  simp [List.mem_filter]

theorem dite_true' {P : Prop} [Decidable P] {α : Type} {t : P → α} {e : ¬ P → α} (h : P) :
    dite P t e = t h := by
  split
  · rfl
  · next hn => exact absurd h hn

theorem dite_false' {P : Prop} [Decidable P] {α : Type} {t : P → α} {e : ¬ P → α} (h : ¬ P) :
    dite P t e = e h := by
  split
  · next hp => exact absurd hp h
  · rfl

noncomputable def directSumBlocksIsoActive {n : Nat} (ω : Mat K n) :
    LieEquiv K
      (DirectSumLie (fun a : Fin (repsList ω).length =>
        {S : Mat K n // InBlockG ω ((repsList ω)[a.val]'a.isLt) S})
        (fun a => blockGLieAlg ω ((repsList ω)[a.val]'a.isLt)))
      (DirectSumLie (fun b : Fin (activeReps ω).length =>
        {S : Mat K n // InBlockG ω ((activeReps ω)[b.val]'b.isLt) S})
        (fun b => blockGLieAlg ω ((activeReps ω)[b.val]'b.isLt))) :=
  letI := Classical.propDecidable
  have hnodup_reps : (repsList ω).Nodup := by
    unfold repsList
    exact list_nodup_filter _ _ (List.nodup_finRange n)
  have hnodup_act : (activeReps ω).Nodup := by
    unfold activeReps
    exact list_nodup_filter _ _ hnodup_reps
  have hr_inj : ∀ a1 a2 : Fin (repsList ω).length,
      (repsList ω)[a1.val]'a1.isLt = (repsList ω)[a2.val]'a2.isLt → a1 = a2 := fun a1 a2 h =>
    Fin.ext (list_nodup_getElem_inj (repsList ω) hnodup_reps a1.val a2.val a1.isLt a2.isLt h)
  have hact_inj : ∀ b1 b2 : Fin (activeReps ω).length,
      (activeReps ω)[b1.val]'b1.isLt = (activeReps ω)[b2.val]'b2.isLt → b1 = b2 := fun b1 b2 h =>
    Fin.ext (list_nodup_getElem_inj (activeReps ω) hnodup_act b1.val b2.val b1.isLt b2.isLt h)
  have hmem_rep : ∀ b : Fin (activeReps ω).length, (activeReps ω)[b.val]'b.isLt ∈ repsList ω := fun b =>
    ((mem_activeReps ω ((activeReps ω)[b.val]'b.isLt)).mp (List.getElem_mem b.isLt)).1
  have hex_rep : ∀ b : Fin (activeReps ω).length,
      ∃ a : Fin (repsList ω).length, (repsList ω)[a.val]'a.isLt = (activeReps ω)[b.val]'b.isLt := fun b =>
    list_mem_exists_fin (repsList ω) (hmem_rep b)
  { toFun := fun f b =>
      let a := Classical.choose (hex_rep b)
      let ha : (repsList ω)[a.val]'a.isLt = (activeReps ω)[b.val]'b.isLt :=
        Classical.choose_spec (hex_rep b)
      ⟨(f a).1, Eq.mp (congrArg (fun r => InBlockG ω r (f a).1) ha) (f a).2⟩
    invFun := fun g a =>
      if h : (repsList ω)[a.val]'a.isLt ∈ activeReps ω then
        let b := Classical.choose (list_mem_exists_fin (activeReps ω) h)
        let hb : (activeReps ω)[b.val]'b.isLt = (repsList ω)[a.val]'a.isLt :=
          Classical.choose_spec (list_mem_exists_fin (activeReps ω) h)
        ⟨(g b).1, Eq.mp (congrArg (fun r => InBlockG ω r (g b).1) hb) (g b).2⟩
      else
        (blockGLieAlg ω ((repsList ω)[a.val]'a.isLt)).zero
    left_inv := fun f => by
      funext a
      apply Subtype.ext
      by_cases h : (repsList ω)[a.val]'a.isLt ∈ activeReps ω
      · rw [dite_true' h]
        let b := Classical.choose (list_mem_exists_fin (activeReps ω) h)
        let hb : (activeReps ω)[b.val]'b.isLt = (repsList ω)[a.val]'a.isLt :=
          Classical.choose_spec (list_mem_exists_fin (activeReps ω) h)
        let a' := Classical.choose (hex_rep b)
        let ha' : (repsList ω)[a'.val]'a'.isLt = (activeReps ω)[b.val]'b.isLt :=
          Classical.choose_spec (hex_rep b)
        have haa' : a' = a := hr_inj a' a (ha'.trans hb)
        change (f a').1 = (f a).1
        rw [haa']
      · rw [dite_false' h]
        have hnotnz : ¬ isBlockNonzero ω ((repsList ω)[a.val]'a.isLt) := fun hnz =>
          h ((mem_activeReps ω ((repsList ω)[a.val]'a.isLt)).mpr ⟨List.getElem_mem a.isLt, hnz⟩)
        have hfa0 : (f a).1 = fun _ _ => 0 :=
          Classical.byContradiction (fun hne => hnotnz ⟨f a, hne⟩)
        exact hfa0.symm
    right_inv := fun g => by
      funext b
      apply Subtype.ext
      let a := Classical.choose (hex_rep b)
      let ha : (repsList ω)[a.val]'a.isLt = (activeReps ω)[b.val]'b.isLt :=
        Classical.choose_spec (hex_rep b)
      have hact : (repsList ω)[a.val]'a.isLt ∈ activeReps ω :=
        Eq.mp (congrArg (fun r => r ∈ activeReps ω) ha.symm) (List.getElem_mem b.isLt)
      dsimp only
      rw [dite_true' hact]
      let b' := Classical.choose (list_mem_exists_fin (activeReps ω) hact)
      let hb' : (activeReps ω)[b'.val]'b'.isLt = (repsList ω)[a.val]'a.isLt :=
        Classical.choose_spec (list_mem_exists_fin (activeReps ω) hact)
      have hbb' : b' = b := hact_inj b' b (hb'.trans ha)
      change (g b').1 = (g b).1
      rw [hbb']
    map_add := fun f1 f2 => funext (fun _ => Subtype.ext rfl)
    map_smul := fun c f => funext (fun _ => Subtype.ext rfl)
    map_bracket := fun f1 f2 => funext (fun _ => Subtype.ext rfl) }

theorem lieEquiv_map_zero {L₁ L₂ : Type}
    {LA₁ : LieAlgebra K L₁} {LA₂ : LieAlgebra K L₂}
    (e : LieEquiv K LA₁ LA₂) : e.toFun LA₁.zero = LA₂.zero := by
  have h := e.map_smul 0 LA₁.zero
  rw [LA₁.zero_smul, LA₂.zero_smul] at h
  exact h

theorem lieEquiv_toFun_inj {L₁ L₂ : Type}
    {LA₁ : LieAlgebra K L₁} {LA₂ : LieAlgebra K L₂}
    (e : LieEquiv K LA₁ LA₂) {x y : L₁} (h : e.toFun x = e.toFun y) : x = y := by
  have hinv := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at hinv
  exact hinv

theorem block_no_abelian_of_mem {n : Nat} (ω : Mat K n)
    (hds : HasNoNonzeroAbelianIdeal (K := K)
      (DirectSumLie (fun a : Fin (repsList ω).length =>
        {S : Mat K n // InBlockG ω ((repsList ω)[a]) S})
        (fun a => blockGLieAlg ω ((repsList ω)[a]))))
    {r : Fin n} (hr : r ∈ repsList ω) :
    HasNoNonzeroAbelianIdeal (K := K) (blockGLieAlg ω r) := by
  obtain ⟨a, ha⟩ := list_mem_exists_fin (repsList ω) hr
  subst ha
  exact directSum_factor_no_abelian_ideal hds a

theorem conjecture5_from_no_abelian_ideal_and_perfect {n : Nat} (ω : Mat K n)
    (h2 : (1 + 1 : K) ≠ 0) (hsqrt : ∀ a : K, ∃ s : K, s * s = a)
    (hnoab : HasNoNonzeroAbelianIdeal (K := K) (DerLieAlg ω))
    (hperf : IsPerfectLie (K := K) (DerLieAlg ω)) :
    ∃ (k : Nat) (m : Fin k → Nat),
      (∀ a : Fin k, 3 ≤ m a) ∧
      Nonempty (LieEquiv K (DerLieAlg ω) (DirectSumSO K m)) := by
  classical
  have hnondeg : ∀ i : Fin n, ω i ≠ vzero K n :=
    no_abelian_ideal_implies_nondeg ω hnoab
  let e1 := derIsoDirectSumBlocks ω h2 hnondeg hperf
  have hds_noab := lieEquiv_no_abelian_ideal e1 hnoab
  let e2 := directSumBlocksIsoActive ω
  have hblock_exists : ∀ b : Fin (activeReps ω).length,
      ∃ (m : Nat), 3 ≤ m ∧
        Nonempty (LieEquiv K (blockGLieAlg ω ((activeReps ω)[b])) (soLieAlg K m)) := by
    intro b
    let r := (activeReps ω)[b]
    have hmem : r ∈ activeReps ω := List.getElem_mem b.isLt
    have hr_reps : r ∈ repsList ω := ((mem_activeReps ω r).mp hmem).1
    have hr_nz : isBlockNonzero ω r := ((mem_activeReps ω r).mp hmem).2
    have hr_noab : HasNoNonzeroAbelianIdeal (K := K) (blockGLieAlg ω r) :=
      block_no_abelian_of_mem ω hds_noab hr_reps
    have hrad : ∀ x : Vec K n, inRad ω r x → x = vzero K n := by
      rcases block_g_zero_or_U_nondeg ω r hr_noab with hzero | hrad
      · exfalso
        rcases hr_nz with ⟨S, hS⟩
        exact hS (hzero S)
      · exact hrad
    obtain ⟨m, ⟨eb⟩⟩ := block_iso_so_of_nondeg ω r h2 hsqrt hrad
    have hso_noab : HasNoNonzeroAbelianIdeal (K := K) (soLieAlg K m) :=
      lieEquiv_no_abelian_ideal eb hr_noab
    have hso_nz : ∃ A : {A : Mat K m // IsSkewMat (K := K) A}, A.1 ≠ fun _ _ => 0 := by
      rcases hr_nz with ⟨S, hS⟩
      refine ⟨eb.toFun S, fun hA => ?_⟩
      have hS0_eq : eb.toFun S = (soLieAlg K m).zero := Subtype.ext hA
      rw [← lieEquiv_map_zero eb] at hS0_eq
      exact hS (congrArg Subtype.val (lieEquiv_toFun_inj eb hS0_eq))
    exact ⟨m, so_dim_ge_three h2 hso_noab hso_nz, ⟨eb⟩⟩
  let m : Fin (activeReps ω).length → Nat := fun b => Classical.choose (hblock_exists b)
  let eb : ∀ b : Fin (activeReps ω).length,
      LieEquiv K (blockGLieAlg ω ((activeReps ω)[b])) (soLieAlg K (m b)) :=
    fun b => Classical.choice (Classical.choose_spec (hblock_exists b)).2
  refine ⟨(activeReps ω).length, m, fun b => (Classical.choose_spec (hblock_exists b)).1, ?_⟩
  exact ⟨lieEquiv_trans (lieEquiv_trans e1 e2) (lieEquiv_directSum_congr eb)⟩

theorem conjecture5_semisimple_derivation_algebra {n : Nat} (ω : Mat K n)
    [Field.CharZero K] [Field.IsAlgClosed K]
    (hsemisimple : KillingFormNonDegenerate (K := K) (DerLieAlg ω)) :
    ∃ (k : Nat) (m : Fin k → Nat),
      (∀ a : Fin k, 3 ≤ m a) ∧
      Nonempty (LieEquiv K (DerLieAlg ω) (DirectSumSO K m)) :=
  conjecture5_from_no_abelian_ideal_and_perfect ω
    (Field.two_ne_zero_of_charZero K)
    (Field.hasSqrt_of_isAlgClosed K)
    (killingFormNonDegenerate_implies_no_abelian_ideal (DerLieAlg ω) hsemisimple)
    (killingFormNonDegenerate_implies_perfect (DerLieAlg ω) hsemisimple)

end BlockSOIsoAndMain

#print axioms conjecture5_semisimple_derivation_algebra
#print axioms conjecture5_from_no_abelian_ideal_and_perfect







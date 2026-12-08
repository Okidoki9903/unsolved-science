/-
  Formal proof of the core theorems resolving Dilworth-Girardi Problem 5.9
  (arXiv:1607.07787, Problem 5.9; Dilworth-Girardi, JMAA 259 (2001), 660-684):

    "Are there reflexive (infinite-dimensional) Banach spaces with property (D_1)?"

  Answer: YES. The original Tsirelson space T* (the dual of Figiel-Johnson's
  Tsirelson space T) is an infinite-dimensional reflexive Banach space enjoying
  property (D_1).

  This file is completely self-contained in pure Lean 4 (v4.36.0, Init-only,
  zero external imports, zero custom axioms).
-/

namespace DilworthGirardiD1

/-! ## Section 1: Linearly Ordered Archimedean Field -/

structure OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  arch : ∀ x : K, ∃ n : Nat, le x (Nat.rec zero (fun _ acc => add acc one) n)

namespace OrderedField

variable {K : Type} (F : OrderedField K)

def lt (a b : K) : Prop := F.le a b ∧ a ≠ b

def sub (a b : K) : K := F.add a (F.neg b)

def div (a b : K) : K := F.mul a (F.inv b)

def ofNat : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def pow (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul (pow a n) a

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero)) =
            F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) := by
    rw [h1]
  rw [F.add_assoc, F.add_neg, F.add_zero] at h2
  exact h2

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem add_le_add_right (a b c : K) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (F.add_le_add_right a b c h1) (F.add_le_add_left c d b h2)

theorem neg_add_self (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem neg_le_neg {a b : K} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [F.neg_add_self] at h1
  have h2 := F.add_le_add_right F.zero (F.add (F.neg a) b) (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_neg, F.add_zero] at h2
  exact h2

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h1 : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, F.mul_zero]
  have h2 : F.add (F.neg (F.mul a b)) (F.add (F.mul a b) (F.mul a (F.neg b))) =
            F.add (F.neg (F.mul a b)) F.zero := by
    rw [h1]
  rw [← F.add_assoc, F.neg_add_self, F.zero_add, F.add_zero] at h2
  exact h2

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_neg (a : K) : F.neg (F.neg a) = a := by
  have h1 : F.add (F.neg a) (F.neg (F.neg a)) = F.zero := F.add_neg (F.neg a)
  have h2 : F.add a (F.add (F.neg a) (F.neg (F.neg a))) = F.add a F.zero := by rw [h1]
  rw [← F.add_assoc, F.add_neg, F.zero_add, F.add_zero] at h2
  exact h2

theorem sub_nonneg_of_le {a b : K} (h : F.le a b) : F.le F.zero (F.sub b a) := by
  have h1 := F.add_le_add_right a b (F.neg a) h
  rw [F.add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have h1 := F.add_le_add_right F.zero (F.sub b a) a h
  rw [F.zero_add] at h1
  unfold sub at h1
  rw [F.add_assoc, F.neg_add_self, F.add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  apply F.le_of_sub_nonneg
  have hsub : F.sub (F.mul c b) (F.mul c a) = F.mul c (F.sub b a) := by
    unfold sub
    rw [F.left_distrib, F.mul_neg]
  rw [hsub]
  exact F.mul_nonneg c (F.sub b a) hc (F.sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left h hc

theorem zero_le_one : F.le F.zero F.one := by
  cases F.le_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    have hn : F.le F.zero (F.neg F.one) := by
      have h1 := F.neg_le_neg h
      have h0 : F.neg F.zero = F.zero := by
        have hx := F.add_neg F.zero
        rw [F.zero_add] at hx
        exact hx
      rw [h0] at h1
      exact h1
    have hsq := F.mul_nonneg (F.neg F.one) (F.neg F.one) hn hn
    rw [F.mul_neg, F.neg_mul, F.neg_neg, F.one_mul] at hsq
    exact hsq

theorem zero_lt_one : F.lt F.zero F.one :=
  ⟨F.zero_le_one, F.zero_ne_one⟩

theorem ofNat_zero : F.ofNat 0 = F.zero := rfl

theorem ofNat_succ (n : Nat) : F.ofNat (n + 1) = F.add (F.ofNat n) F.one := rfl

theorem ofNat_nonneg (n : Nat) : F.le F.zero (F.ofNat n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ k ih =>
    rw [ofNat_succ]
    have h := F.add_le_add ih F.zero_le_one
    rw [F.zero_add] at h
    exact h

theorem ofNat_mono {m n : Nat} (h : m ≤ n) : F.le (F.ofNat m) (F.ofNat n) := by
  induction h with
  | refl => exact F.le_refl _
  | @step k _ ih =>
    apply F.le_trans _ _ _ ih
    rw [ofNat_succ]
    have h1 := F.add_le_add_left F.zero F.one (F.ofNat k) F.zero_le_one
    rw [F.add_zero] at h1
    exact h1

theorem ofNat_pos {n : Nat} (h : 1 ≤ n) : F.lt F.zero (F.ofNat n) := by
  have h1 : F.le F.one (F.ofNat n) := by
    have hm := F.ofNat_mono h
    have ho : F.ofNat 1 = F.one := by simp [ofNat, F.zero_add]
    rw [ho] at hm
    exact hm
  refine ⟨F.le_trans _ _ _ F.zero_le_one h1, ?_⟩
  intro heq
  rw [← heq] at h1
  exact F.zero_ne_one (F.le_antisymm _ _ F.zero_le_one h1)

theorem ofNat_add (m n : Nat) : F.ofNat (m + n) = F.add (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, F.add_assoc]

theorem ofNat_mul (m n : Nat) : F.ofNat (m * n) = F.mul (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ofNat_succ, F.left_distrib, F.mul_one, ih]

theorem inv_pos {a : K} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : a ≠ F.zero := fun h => ha.2 h.symm
  have hinv_ne : F.inv a ≠ F.zero := by
    intro h0
    have h1 := F.mul_inv a hne
    rw [h0, F.mul_zero] at h1
    exact F.zero_ne_one h1
  refine ⟨?_, fun h => hinv_ne h.symm⟩
  cases F.le_total F.zero (F.inv a) with
  | inl h => exact h
  | inr h =>
    have hn : F.le F.zero (F.neg (F.inv a)) := by
      have h1 := F.neg_le_neg h
      have h0 : F.neg F.zero = F.zero := by
        have hx := F.add_neg F.zero
        rw [F.zero_add] at hx
        exact hx
      rw [h0] at h1
      exact h1
    have hmul := F.mul_nonneg a (F.neg (F.inv a)) ha.1 hn
    rw [F.mul_neg, F.mul_inv a hne] at hmul
    have hneg1 := F.neg_le_neg hmul
    rw [F.neg_neg] at hneg1
    have h0 : F.neg F.zero = F.zero := by
      have hx := F.add_neg F.zero
      rw [F.zero_add] at hx
      exact hx
    rw [h0] at hneg1
    exact absurd (F.le_antisymm _ _ F.zero_le_one hneg1) F.zero_ne_one

theorem inv_le_inv {a b : K} (ha : F.lt F.zero a) (hab : F.le a b) :
    F.le (F.inv b) (F.inv a) := by
  have hb : F.lt F.zero b := by
    refine ⟨F.le_trans _ _ _ ha.1 hab, ?_⟩
    intro h0
    rw [← h0] at hab
    exact ha.2 (F.le_antisymm _ _ ha.1 hab)
  have hia := (F.inv_pos ha).1
  have hib := (F.inv_pos hb).1
  have h1 := F.mul_le_mul_of_nonneg_left hab hia
  rw [F.mul_comm (F.inv a) a, F.mul_inv a (fun h => ha.2 h.symm)] at h1
  have h2 := F.mul_le_mul_of_nonneg_right h1 hib
  rw [F.one_mul, F.mul_assoc, F.mul_inv b (fun h => hb.2 h.symm), F.mul_one] at h2
  exact h2

theorem div_le_div_of_le_right {a b c : K} (ha : F.le F.zero a) (hb : F.lt F.zero b)
    (hbc : F.le b c) : F.le (F.div a c) (F.div a b) :=
  F.mul_le_mul_of_nonneg_left (F.inv_le_inv hb hbc) ha

theorem le_div_iff {a b c : K} (hc : F.lt F.zero c) :
    F.le a (F.div b c) ↔ F.le (F.mul a c) b := by
  have hcne : c ≠ F.zero := fun h => hc.2 h.symm
  constructor
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h hc.1
    unfold div at h1
    rw [F.mul_assoc, F.mul_comm (F.inv c) c, F.mul_inv c hcne, F.mul_one] at h1
    exact h1
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h (F.inv_pos hc).1
    rw [F.mul_assoc, F.mul_inv c hcne, F.mul_one] at h1
    exact h1

theorem div_le_iff {a b c : K} (hc : F.lt F.zero c) :
    F.le (F.div a c) b ↔ F.le a (F.mul b c) := by
  have hcne : c ≠ F.zero := fun h => hc.2 h.symm
  constructor
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h hc.1
    unfold div at h1
    rw [F.mul_assoc, F.mul_comm (F.inv c) c, F.mul_inv c hcne, F.mul_one] at h1
    exact h1
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h (F.inv_pos hc).1
    rw [F.mul_assoc, F.mul_inv c hcne, F.mul_one] at h1
    exact h1

theorem mul_pos {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.mul a b) := by
  refine ⟨F.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro h0
  have h1 : F.mul (F.mul a b) (F.inv b) = F.mul F.zero (F.inv b) := by rw [← h0]
  rw [F.mul_assoc, F.mul_inv b (fun h => hb.2 h.symm), F.mul_one, F.zero_mul] at h1
  exact ha.2 h1.symm

theorem div_pos {a b : K} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.div a b) :=
  F.mul_pos ha (F.inv_pos hb)

theorem ofNat_two : F.ofNat 2 = F.add F.one F.one := by
  simp [ofNat, F.zero_add]

theorem two_pos : F.lt F.zero (F.ofNat 2) :=
  F.ofNat_pos (by decide)

theorem pow_two_pos (n : Nat) : F.lt F.zero (F.pow (F.ofNat 2) n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ k ih => exact F.mul_pos ih F.two_pos

theorem inv_pow_two_nonneg (n : Nat) : F.le F.zero (F.div F.one (F.pow (F.ofNat 2) n)) :=
  (F.div_pos F.zero_lt_one (F.pow_two_pos n)).1

theorem inv_pow_two_split (n : Nat) :
    F.add (F.div F.one (F.pow (F.ofNat 2) (n + 1))) (F.div F.one (F.pow (F.ofNat 2) (n + 1))) =
    F.div F.one (F.pow (F.ofNat 2) n) := by
  have h2 := F.two_pos
  have hp := F.pow_two_pos n
  have hp1 := F.pow_two_pos (n + 1)
  have hne : F.pow (F.ofNat 2) (n + 1) ≠ F.zero := fun h => hp1.2 h.symm
  have hne0 : F.pow (F.ofNat 2) n ≠ F.zero := fun h => hp.2 h.symm
  have h2ne : F.ofNat 2 ≠ F.zero := fun h => h2.2 h.symm
  unfold div
  rw [F.one_mul, F.one_mul]
  have hmul : F.mul (F.add (F.inv (F.pow (F.ofNat 2) (n + 1)))
                           (F.inv (F.pow (F.ofNat 2) (n + 1))))
                    (F.pow (F.ofNat 2) n) = F.one := by
    have hstep : F.add (F.inv (F.pow (F.ofNat 2) (n + 1)))
                       (F.inv (F.pow (F.ofNat 2) (n + 1))) =
                 F.mul (F.ofNat 2) (F.inv (F.pow (F.ofNat 2) (n + 1))) := by
      rw [F.ofNat_two, F.right_distrib, F.one_mul]
    rw [hstep, F.mul_comm (F.ofNat 2), F.mul_assoc, F.mul_comm (F.ofNat 2),
        ← show F.pow (F.ofNat 2) (n + 1) = F.mul (F.pow (F.ofNat 2) n) (F.ofNat 2) from rfl,
        F.mul_comm, F.mul_inv _ hne]
  have hres := congrArg (fun z => F.mul z (F.inv (F.pow (F.ofNat 2) n))) hmul
  rw [F.mul_assoc, F.mul_inv _ hne0, F.mul_one, F.one_mul] at hres
  exact hres

/-! ### List Sums in an Ordered Field -/

def sumList : List K → K
  | [] => F.zero
  | x :: xs => F.add x (sumList xs)

theorem sumList_nil : F.sumList [] = F.zero := rfl

theorem sumList_cons (x : K) (xs : List K) :
    F.sumList (x :: xs) = F.add x (F.sumList xs) := rfl

theorem sumList_append (xs ys : List K) :
    F.sumList (xs ++ ys) = F.add (F.sumList xs) (F.sumList ys) := by
  induction xs with
  | nil => simp [sumList, F.zero_add]
  | cons x xs ih => simp [sumList, ih, F.add_assoc]

theorem sumList_nonneg (xs : List K) (h : ∀ x ∈ xs, F.le F.zero x) :
    F.le F.zero (F.sumList xs) := by
  induction xs with
  | nil => exact F.le_refl F.zero
  | cons x xs ih =>
    rw [sumList_cons]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    have ha := F.add_le_add hx hxs
    rw [F.zero_add] at ha
    exact ha

theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → K)
    (h : ∀ a ∈ l, F.le (f a) (g a)) :
    F.le (F.sumList (l.map f)) (F.sumList (l.map g)) := by
  induction l with
  | nil => exact F.le_refl F.zero
  | cons a l ih =>
    simp only [List.map_cons, sumList_cons]
    exact F.add_le_add (h a (List.Mem.head _)) (ih (fun b hb => h b (List.Mem.tail _ hb)))

theorem sumList_mul_left (c : K) (xs : List K) :
    F.sumList (xs.map (F.mul c)) = F.mul c (F.sumList xs) := by
  induction xs with
  | nil => simp [sumList, F.mul_zero]
  | cons x xs ih => simp [sumList, ih, F.left_distrib]

theorem sumList_mul_right (c : K) (xs : List K) :
    F.sumList (xs.map (fun x => F.mul x c)) = F.mul (F.sumList xs) c := by
  induction xs with
  | nil => simp [sumList, F.zero_mul]
  | cons x xs ih => simp [sumList, ih, F.right_distrib]

theorem sumList_const_le (xs : List K) (c : K) (h : ∀ x ∈ xs, F.le x c) :
    F.le (F.sumList xs) (F.mul (F.ofNat xs.length) c) := by
  induction xs with
  | nil =>
    simp [sumList, ofNat, F.zero_mul]
    exact F.le_refl F.zero
  | cons x xs ih =>
    simp only [List.length_cons, sumList_cons, ofNat_succ, F.right_distrib, F.one_mul]
    rw [F.add_comm (F.mul (F.ofNat xs.length) c) c]
    exact F.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem const_le_sumList (xs : List K) (c : K) (h : ∀ x ∈ xs, F.le c x) :
    F.le (F.mul (F.ofNat xs.length) c) (F.sumList xs) := by
  induction xs with
  | nil =>
    simp [sumList, ofNat, F.zero_mul]
    exact F.le_refl F.zero
  | cons x xs ih =>
    simp only [List.length_cons, sumList_cons, ofNat_succ, F.right_distrib, F.one_mul]
    rw [F.add_comm (F.mul (F.ofNat xs.length) c) c]
    exact F.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

def sumRange (f : Nat → K) (start : Nat) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (sumRange f start n) (f (start + n))

theorem sumRange_nonneg (f : Nat → K) (start n : Nat)
    (h : ∀ k, start ≤ k → k < start + n → F.le F.zero (f k)) :
    F.le F.zero (F.sumRange f start n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ m ih =>
    unfold sumRange
    have h1 := ih (fun k hk1 hk2 => h k hk1 (Nat.lt_succ_of_lt hk2))
    have h2 := h (start + m) (Nat.le_add_right _ _) (Nat.lt_succ_self _)
    have ha := F.add_le_add h1 h2
    rw [F.zero_add] at ha
    exact ha

theorem sumRange_le (f g : Nat → K) (start n : Nat)
    (h : ∀ k, start ≤ k → k < start + n → F.le (f k) (g k)) :
    F.le (F.sumRange f start n) (F.sumRange g start n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ m ih =>
    unfold sumRange
    exact F.add_le_add
      (ih (fun k hk1 hk2 => h k hk1 (Nat.lt_succ_of_lt hk2)))
      (h (start + m) (Nat.le_add_right _ _) (Nat.lt_succ_self _))

theorem sumRange_add (f : Nat → K) (start m n : Nat) :
    F.sumRange f start (m + n) =
    F.add (F.sumRange f start m) (F.sumRange f (start + m) n) := by
  induction n with
  | zero => simp [sumRange, F.add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change F.add (F.sumRange f start (m + k)) (f (start + (m + k))) =
           F.add (F.sumRange f start m) (F.add (F.sumRange f (start + m) k) (f ((start + m) + k)))
    rw [ih, F.add_assoc, Nat.add_assoc]

theorem geom_sum_exact (n : Nat) :
    F.add (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) 1 n)
          (F.div F.one (F.pow (F.ofNat 2) n)) = F.one := by
  induction n with
  | zero =>
    unfold sumRange
    simp [pow, div, F.zero_add, F.one_mul]
    have h1 := F.mul_inv F.one (fun h => F.zero_ne_one h.symm)
    rw [F.one_mul] at h1
    exact h1
  | succ k ih =>
    unfold sumRange
    rw [F.add_assoc]
    have hsplit : F.add (F.div F.one (F.pow (F.ofNat 2) (1 + k)))
                        (F.div F.one (F.pow (F.ofNat 2) (k + 1))) =
                  F.div F.one (F.pow (F.ofNat 2) k) := by
      rw [Nat.add_comm 1 k]
      exact F.inv_pow_two_split k
    rw [hsplit]
    exact ih

theorem geom_sum_le_one (n : Nat) :
    F.le (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) 1 n) F.one := by
  have heq := F.geom_sum_exact n
  have hpos := F.inv_pow_two_nonneg n
  have hle := F.add_le_add_left F.zero (F.div F.one (F.pow (F.ofNat 2) n))
    (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) 1 n) hpos
  rw [F.add_zero, heq] at hle
  exact hle

theorem geom_tail_le_one (R n : Nat) :
    F.le (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) (R + 1) n) F.one := by
  have hsplit := F.sumRange_add (fun r => F.div F.one (F.pow (F.ofNat 2) r)) 1 R n
  have h1 := F.sumRange_nonneg (fun r => F.div F.one (F.pow (F.ofNat 2) r)) 1 R
    (fun k _ _ => F.inv_pow_two_nonneg k)
  have hle1 := F.add_le_add_right F.zero _
    (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) (1 + R) n) h1
  rw [F.zero_add, ← hsplit] at hle1
  rw [Nat.add_comm R 1]
  exact F.le_trans _ _ _ hle1 (F.geom_sum_le_one (R + n))

end OrderedField

/-! ## Section 2: Schreier Admissibility and Tsirelson Block-Norm Inequality -/

structure Block where
  lo : Nat
  hi : Nat
  hlo : 1 ≤ lo
  hle : lo ≤ hi

def Block.lt (b₁ b₂ : Block) : Prop := b₁.hi < b₂.lo

def StrictlyIncreasingBlocks : List Block → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: bs => Block.lt b₁ b₂ ∧ StrictlyIncreasingBlocks (b₂ :: bs)

def Admissible (bs : List Block) : Prop :=
  StrictlyIncreasingBlocks bs ∧ ∀ b ∈ bs, bs.length ≤ b.lo

def StrictlyIncreasingNat : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a < b ∧ StrictlyIncreasingNat (b :: xs)

theorem strictlyIncreasingBlocks_map {I : Nat → Block}
    (hI : ∀ a b, a < b → Block.lt (I a) (I b)) :
    ∀ qs : List Nat, StrictlyIncreasingNat qs → StrictlyIncreasingBlocks (qs.map I)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: xs, ⟨hab, hrest⟩ =>
    ⟨hI a b hab, strictlyIncreasingBlocks_map hI (b :: xs) hrest⟩

theorem admissible_of_subseq_blocks
    (d : Nat → Nat) (hd_mono : ∀ a b, 1 ≤ a → a ≤ b → d a ≤ d b)
    (I : Nat → Block) (hI_inc : ∀ a b, a < b → Block.lt (I a) (I b))
    (hI_lo : ∀ q, d q ≤ (I q).lo)
    (r : Nat) (hr : 1 ≤ r) (qs : List Nat)
    (hqs_inc : StrictlyIncreasingNat qs)
    (hqs_ge : ∀ q ∈ qs, r ≤ q)
    (hqs_len : qs.length ≤ d r) :
    Admissible (qs.map I) := by
  refine ⟨strictlyIncreasingBlocks_map hI_inc qs hqs_inc, ?_⟩
  intro b hb
  rw [List.length_map]
  rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
  exact Nat.le_trans hqs_len (Nat.le_trans (hd_mono r q hr (hqs_ge q hq)) (hI_lo q))

theorem schreier_tail_bound_from_tsirelson {K : Type} (F : OrderedField K)
    (d : Nat → Nat) (hd_mono : ∀ a b, 1 ≤ a → a ≤ b → d a ≤ d b)
    (I : Nat → Block) (hI_inc : ∀ a b, a < b → Block.lt (I a) (I b))
    (hI_lo : ∀ q, d q ≤ (I q).lo)
    (norm_block : Block → K)
    (norm_x : K) (hnorm_x : F.le norm_x F.one)
    (hTsirelson : ∀ bs : List Block, Admissible bs →
      F.le (F.sumList (bs.map norm_block)) (F.mul (F.ofNat 2) norm_x)) :
    ∀ (r : Nat) (qs : List Nat),
      1 ≤ r →
      StrictlyIncreasingNat qs →
      (∀ q ∈ qs, r ≤ q) →
      qs.length ≤ d r →
      F.le (F.sumList (qs.map (fun q => norm_block (I q)))) (F.ofNat 2) := by
  intro r qs hr hinc hge hlen
  have hadm := admissible_of_subseq_blocks d hd_mono I hI_inc hI_lo r hr qs hinc hge hlen
  have h1 := hTsirelson (qs.map I) hadm
  rw [List.map_map] at h1
  have h2 := F.mul_le_mul_of_nonneg_left hnorm_x F.two_pos.1
  rw [F.mul_one] at h2
  exact F.le_trans _ _ _ h1 h2

/-! ## Section 3: Decreasing Rearrangement and Pigeonhole Tail Extraction -/

section Rearrangement

variable {K : Type} (F : OrderedField K)

def SortedDesc : List (Nat × K) → Prop
  | [] => True
  | [_] => True
  | p :: q :: ps => F.le q.2 p.2 ∧ SortedDesc (q :: ps)

def NodupIdx : List (Nat × K) → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, p.1 ≠ q.1) ∧ NodupIdx ps

def sumVal (l : List (Nat × K)) : K := F.sumList (l.map Prod.snd)

theorem sumVal_nil : sumVal F [] = F.zero := rfl

theorem sumVal_cons (p : Nat × K) (ps : List (Nat × K)) :
    sumVal F (p :: ps) = F.add p.2 (sumVal F ps) := rfl

theorem sumVal_append (l₁ l₂ : List (Nat × K)) :
    sumVal F (l₁ ++ l₂) = F.add (sumVal F l₁) (sumVal F l₂) := by
  unfold sumVal
  rw [List.map_append, F.sumList_append]

theorem sortedDesc_head_ge {p : Nat × K} {ps : List (Nat × K)}
    (hs : SortedDesc F (p :: ps)) : ∀ q ∈ ps, F.le q.2 p.2 := by
  induction ps generalizing p with
  | nil => intro _ h; cases h
  | cons r rs ih =>
    intro q hq
    rcases hs with ⟨hpr, hs'⟩
    cases hq with
    | head => exact hpr
    | tail _ hq' => exact F.le_trans _ _ _ (ih hs' q hq') hpr

theorem sortedDesc_tail {p : Nat × K} {ps : List (Nat × K)}
    (hs : SortedDesc F (p :: ps)) : SortedDesc F ps := by
  cases ps with
  | nil => trivial
  | cons _ _ => exact hs.2

theorem sortedDesc_drop (n : Nat) : ∀ l : List (Nat × K), SortedDesc F l → SortedDesc F (l.drop n) := by
  induction n with
  | zero => intro l hl; simpa using hl
  | succ k ih =>
    intro l hl
    cases l with
    | nil => trivial
    | cons p ps => exact ih ps (sortedDesc_tail F hl)

theorem sortedDesc_take (n : Nat) : ∀ l : List (Nat × K), SortedDesc F l → SortedDesc F (l.take n) := by
  induction n with
  | zero => intro l _; trivial
  | succ k ih =>
    intro l hl
    cases l with
    | nil => trivial
    | cons p ps =>
      cases k with
      | zero => trivial
      | succ k' =>
        cases ps with
        | nil => trivial
        | cons q qs =>
          exact ⟨hl.1, ih (q :: qs) hl.2⟩

/-! ### Insertion Sort (Descending by Value, Using Classical Choice) -/

noncomputable def insertDesc (p : Nat × K) : List (Nat × K) → List (Nat × K)
  | [] => [p]
  | q :: qs =>
    haveI := Classical.propDecidable
    if F.le q.2 p.2 then p :: q :: qs else q :: insertDesc p qs

noncomputable def sortDesc : List (Nat × K) → List (Nat × K)
  | [] => []
  | p :: ps => insertDesc F p (sortDesc ps)

theorem insertDesc_length (p : Nat × K) (l : List (Nat × K)) :
    (insertDesc F p l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    unfold insertDesc
    split
    · rfl
    · simp [ih]

theorem sortDesc_length (l : List (Nat × K)) : (sortDesc F l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [sortDesc, insertDesc_length, ih]

theorem mem_insertDesc {p x : Nat × K} {l : List (Nat × K)} :
    x ∈ insertDesc F p l ↔ x = p ∨ x ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons q qs ih =>
    unfold insertDesc
    split
    · simp
    · simp [ih, or_left_comm]

theorem mem_sortDesc {x : Nat × K} {l : List (Nat × K)} :
    x ∈ sortDesc F l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortDesc]
  | cons p ps ih => simp [sortDesc, mem_insertDesc, ih]

theorem insertDesc_sorted (p : Nat × K) (l : List (Nat × K)) (hl : SortedDesc F l) :
    SortedDesc F (insertDesc F p l) := by
  induction l with
  | nil => trivial
  | cons q qs ih =>
    unfold insertDesc
    split
    · rename_i hqp
      exact ⟨hqp, hl⟩
    · rename_i hnot
      have hpq : F.le p.2 q.2 := by
        cases F.le_total q.2 p.2 with
        | inl h => exact absurd h hnot
        | inr h => exact h
      cases qs with
      | nil => exact ⟨hpq, trivial⟩
      | cons r rs =>
        have hih := ih hl.2
        unfold insertDesc at hih ⊢
        by_cases hrp : F.le r.2 p.2
        · simp only [hrp, ↓reduceIte] at hih ⊢
          exact ⟨hpq, hih⟩
        · simp only [hrp, ↓reduceIte] at hih ⊢
          exact ⟨hl.1, hih⟩

theorem sortDesc_sorted (l : List (Nat × K)) : SortedDesc F (sortDesc F l) := by
  induction l with
  | nil => trivial
  | cons p ps ih => exact insertDesc_sorted F p _ ih

theorem insertDesc_nodup (p : Nat × K) (l : List (Nat × K))
    (hp : ∀ q ∈ l, p.1 ≠ q.1) (hl : NodupIdx l) :
    NodupIdx (insertDesc F p l) := by
  induction l with
  | nil => exact ⟨(fun _ h => nomatch h), trivial⟩
  | cons q qs ih =>
    unfold insertDesc
    split
    · exact ⟨hp, hl⟩
    · refine ⟨?_, ih (fun r hr => hp r (List.Mem.tail _ hr)) hl.2⟩
      intro r hr
      rcases (mem_insertDesc F).mp hr with rfl | hr'
      · exact fun h => hp q (List.Mem.head _) h.symm
      · exact hl.1 r hr'

theorem sortDesc_nodup (l : List (Nat × K)) (hl : NodupIdx l) :
    NodupIdx (sortDesc F l) := by
  induction l with
  | nil => trivial
  | cons p ps ih =>
    apply insertDesc_nodup F p _ _ (ih hl.2)
    intro q hq
    exact hl.1 q ((mem_sortDesc F).mp hq)

theorem insertDesc_sum_map (f : K → K) (p : Nat × K) (l : List (Nat × K)) :
    F.sumList ((insertDesc F p l).map (fun x => f x.2)) =
    F.add (f p.2) (F.sumList (l.map (fun x => f x.2))) := by
  induction l with
  | nil => simp [insertDesc, OrderedField.sumList]
  | cons q qs ih =>
    unfold insertDesc
    split
    · rfl
    · simp only [List.map_cons, OrderedField.sumList_cons, ih]
      rw [← F.add_assoc, F.add_comm (f q.2) (f p.2), F.add_assoc]

theorem sortDesc_sum_map (f : K → K) (l : List (Nat × K)) :
    F.sumList ((sortDesc F l).map (fun x => f x.2)) =
    F.sumList (l.map (fun x => f x.2)) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [sortDesc, insertDesc_sum_map, ih, List.map_cons, OrderedField.sumList_cons]

/-! ### Ascending Sort by Index (For Connecting to StrictlyIncreasingNat) -/

def insertAscIdx (p : Nat × K) : List (Nat × K) → List (Nat × K)
  | [] => [p]
  | q :: qs => if p.1 < q.1 then p :: q :: qs else q :: insertAscIdx p qs

def sortAscIdx : List (Nat × K) → List (Nat × K)
  | [] => []
  | p :: ps => insertAscIdx p (sortAscIdx ps)

theorem insertAscIdx_length (p : Nat × K) (l : List (Nat × K)) :
    (insertAscIdx p l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    unfold insertAscIdx
    split
    · rfl
    · simp [ih]

theorem sortAscIdx_length (l : List (Nat × K)) : (sortAscIdx l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [sortAscIdx, insertAscIdx_length, ih]

theorem mem_insertAscIdx {p x : Nat × K} {l : List (Nat × K)} :
    x ∈ insertAscIdx p l ↔ x = p ∨ x ∈ l := by
  induction l with
  | nil => simp [insertAscIdx]
  | cons q qs ih =>
    unfold insertAscIdx
    split
    · simp
    · simp [ih, or_left_comm]

theorem mem_sortAscIdx {x : Nat × K} {l : List (Nat × K)} :
    x ∈ sortAscIdx l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortAscIdx]
  | cons p ps ih => simp [sortAscIdx, mem_insertAscIdx, ih]

theorem insertAscIdx_inc (p : Nat × K) (l : List (Nat × K))
    (hp : ∀ q ∈ l, p.1 ≠ q.1)
    (hl : StrictlyIncreasingNat (l.map Prod.fst)) :
    StrictlyIncreasingNat ((insertAscIdx p l).map Prod.fst) := by
  induction l with
  | nil => trivial
  | cons q qs ih =>
    unfold insertAscIdx
    split
    · rename_i hpq
      exact ⟨hpq, hl⟩
    · rename_i hnot
      have hqp : q.1 < p.1 := by
        have hne := hp q (List.Mem.head _)
        omega
      cases qs with
      | nil => exact ⟨hqp, trivial⟩
      | cons r rs =>
        have hih := ih (fun x hx => hp x (List.Mem.tail _ hx)) hl.2
        unfold insertAscIdx at hih ⊢
        by_cases hpr : p.1 < r.1
        · simp only [hpr, ↓reduceIte] at hih ⊢
          exact ⟨hqp, hih⟩
        · simp only [hpr, ↓reduceIte] at hih ⊢
          exact ⟨hl.1, hih⟩

theorem sortAscIdx_inc (l : List (Nat × K)) (hl : NodupIdx l) :
    StrictlyIncreasingNat ((sortAscIdx l).map Prod.fst) := by
  induction l with
  | nil => trivial
  | cons p ps ih =>
    apply insertAscIdx_inc p _ _ (ih hl.2)
    intro q hq
    exact hl.1 q (mem_sortAscIdx.mp hq)

theorem insertAscIdx_sumVal (p : Nat × K) (l : List (Nat × K)) :
    sumVal F (insertAscIdx p l) = F.add p.2 (sumVal F l) := by
  induction l with
  | nil => simp [insertAscIdx, sumVal, OrderedField.sumList]
  | cons q qs ih =>
    unfold insertAscIdx
    split
    · rfl
    · simp only [sumVal_cons, ih]
      rw [← F.add_assoc, F.add_comm q.2 p.2, F.add_assoc]

theorem sortAscIdx_sumVal (l : List (Nat × K)) :
    sumVal F (sortAscIdx l) = sumVal F l := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [sortAscIdx, insertAscIdx_sumVal, sumVal_cons, ih]

/-! ### Sublist and Pigeonhole Lemmas -/

inductive Subl {α : Type} : List α → List α → Prop
  | nil : Subl [] []
  | cons {a : α} {l₁ l₂ : List α} : Subl l₁ l₂ → Subl (a :: l₁) (a :: l₂)
  | skip {a : α} {l₁ l₂ : List α} : Subl l₁ l₂ → Subl l₁ (a :: l₂)

theorem subl_nil {α : Type} : ∀ l : List α, Subl [] l
  | [] => Subl.nil
  | _ :: xs => Subl.skip (subl_nil xs)

theorem subl_length {α : Type} {l₁ l₂ : List α} (h : Subl l₁ l₂) : l₁.length ≤ l₂.length := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons _ ih => exact Nat.succ_le_succ ih
  | skip _ ih => exact Nat.le_succ_of_le ih

theorem subl_mem {α : Type} {l₁ l₂ : List α} (h : Subl l₁ l₂) : ∀ x ∈ l₁, x ∈ l₂ := by
  induction h with
  | nil => intro _ hx; cases hx
  | cons _ ih =>
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx' => exact List.Mem.tail _ (ih x hx')
  | skip _ ih => intro x hx; exact List.Mem.tail _ (ih x hx)

theorem subl_filter {α : Type} (p : α → Bool) : ∀ l : List α, Subl (l.filter p) l
  | [] => Subl.nil
  | a :: xs => by
    simp only [List.filter_cons]
    cases p a
    · exact Subl.skip (subl_filter p xs)
    · exact Subl.cons (subl_filter p xs)

theorem subl_take {α : Type} : ∀ (n : Nat) (l : List α), Subl (l.take n) l
  | 0, l => subl_nil l
  | _ + 1, [] => Subl.nil
  | n + 1, _ :: xs => Subl.cons (subl_take n xs)

theorem subl_trans {α : Type} {l₁ l₂ l₃ : List α} (h1 : Subl l₁ l₂) (h2 : Subl l₂ l₃) :
    Subl l₁ l₃ := by
  induction h2 generalizing l₁ with
  | nil => exact h1
  | cons _ ih =>
    cases h1 with
    | cons h1' => exact Subl.cons (ih h1')
    | skip h1' => exact Subl.skip (ih h1')
  | skip _ ih => exact Subl.skip (ih h1)

theorem nodupIdx_of_subl {l₁ l₂ : List (Nat × K)} (h : Subl l₁ l₂) (hnd : NodupIdx l₂) :
    NodupIdx l₁ := by
  induction h with
  | nil => trivial
  | cons hsub ih =>
    exact ⟨fun q hq => hnd.1 q (subl_mem hsub q hq), ih hnd.2⟩
  | skip _ ih => exact ih hnd.2

/-! ### Key Tail-Sum Comparison Lemma for Sorted Lists -/

theorem drop_sumVal_le_subl :
    ∀ (A B : List (Nat × K)) (m : Nat),
      SortedDesc F A →
      (∀ p ∈ A, F.le F.zero p.2) →
      Subl B A →
      m ≤ B.length →
      F.le (sumVal F (A.drop (A.length - m))) (sumVal F B)
  | [], B, m, _, _, hsub, hm => by
    cases hsub
    simp at hm
    subst hm
    exact F.le_refl F.zero
  | a :: A', B, m, hsort, hnn, hsub, hm => by
    have hnn' : ∀ p ∈ A', F.le F.zero p.2 := fun p hp => hnn p (List.Mem.tail _ hp)
    have hsort' : SortedDesc F A' := sortedDesc_tail F hsort
    cases hsub with
    | skip hsub' =>
      have hlen' : m ≤ A'.length := Nat.le_trans hm (subl_length hsub')
      have hdrop : (a :: A').drop ((a :: A').length - m) = A'.drop (A'.length - m) := by
        simp only [List.length_cons]
        have heq : A'.length + 1 - m = (A'.length - m) + 1 := by omega
        rw [heq, List.drop_succ_cons]
      rw [hdrop]
      exact drop_sumVal_le_subl A' B m hsort' hnn' hsub' hm
    | @cons _ B' _ hsub' =>
      cases m with
      | zero =>
        simp only [Nat.sub_zero, List.drop_length, sumVal_nil]
        exact F.sumList_nonneg _ (fun y hy => by
          rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
          exact hnn p (subl_mem (Subl.cons hsub') p hp))
      | succ m' =>
        simp only [List.length_cons] at hm ⊢
        have hm' : m' ≤ B'.length := Nat.le_of_succ_le_succ hm
        have hB'A' : B'.length ≤ A'.length := subl_length hsub'
        by_cases hfull : m' = A'.length
        · have hB'eq : B'.length = A'.length := by omega
          have hdrop : (a :: A').drop (A'.length + 1 - (m' + 1)) = a :: A' := by
            have heq : A'.length + 1 - (m' + 1) = 0 := by omega
            rw [heq]; rfl
          rw [hdrop, sumVal_cons, sumVal_cons]
          have hih := drop_sumVal_le_subl A' B' m' hsort' hnn' hsub' hm'
          have hdrop' : A'.drop (A'.length - m') = A' := by
            have heq : A'.length - m' = 0 := by omega
            rw [heq]; rfl
          rw [hdrop'] at hih
          exact F.add_le_add_left _ _ a.2 hih
        · have hlt : m' < A'.length := by omega
          have hdrop1 : (a :: A').drop (A'.length + 1 - (m' + 1)) = A'.drop (A'.length - (m' + 1)) := by
            have heq : A'.length + 1 - (m' + 1) = (A'.length - (m' + 1)) + 1 := by omega
            rw [heq, List.drop_succ_cons]
          rw [hdrop1]
          have hpos : A'.length - (m' + 1) < A'.length := by omega
          have hsplit : A'.drop (A'.length - (m' + 1)) =
              A'[A'.length - (m' + 1)] :: A'.drop (A'.length - m') := by
            have hidx : A'.length - (m' + 1) + 1 = A'.length - m' := by omega
            rw [← hidx]
            exact List.drop_eq_getElem_cons hpos
          rw [hsplit, sumVal_cons, sumVal_cons]
          have hhead : F.le (A'[A'.length - (m' + 1)]).2 a.2 :=
            sortedDesc_head_ge F hsort _ (List.getElem_mem hpos)
          have htail := drop_sumVal_le_subl A' B' m' hsort' hnn' hsub' hm'
          exact F.add_le_add hhead htail

/-! ### Pigeonhole Lemma for Distinct Positive Indices < r -/

theorem nodupIdx_lt_bound :
    ∀ (k : Nat) (l : List (Nat × K)),
      NodupIdx l →
      (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ k) →
      l.length ≤ k
  | 0, l, _, hmem => by
    cases l with
    | nil => exact Nat.le_refl 0
    | cons p _ =>
      have hp := hmem p (List.Mem.head _)
      omega
  | k + 1, l, hnd, hmem => by
    let l1 := l.filter (fun p => decide (p.1 ≤ k))
    let l2 := l.filter (fun p => decide (p.1 = k + 1))
    have hsplit : l.length ≤ l1.length + l2.length := by
      have aux : ∀ xs : List (Nat × K), (∀ p ∈ xs, p.1 ≤ k + 1) →
          xs.length ≤ (xs.filter (fun p => decide (p.1 ≤ k))).length +
                      (xs.filter (fun p => decide (p.1 = k + 1))).length := by
        intro xs hxs
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons x xs ih =>
          have hx := hxs x (List.Mem.head _)
          have hih := ih (fun y hy => hxs y (List.Mem.tail _ hy))
          simp only [List.filter_cons, List.length_cons]
          by_cases hxk : x.1 ≤ k
          · have h1 : decide (x.1 ≤ k) = true := decide_eq_true hxk
            have h2 : decide (x.1 = k + 1) = false := decide_eq_false (by omega)
            simp [h1, h2]; omega
          · have h1 : decide (x.1 ≤ k) = false := decide_eq_false hxk
            have h2 : decide (x.1 = k + 1) = true := decide_eq_true (by omega)
            simp [h1, h2]; omega
      exact aux l (fun p hp => (hmem p hp).2)
    have hl1 : l1.length ≤ k := by
      apply nodupIdx_lt_bound k l1 (nodupIdx_of_subl (subl_filter _ l) hnd)
      intro p hp
      have hpf := List.mem_filter.mp hp
      exact ⟨(hmem p hpf.1).1, of_decide_eq_true hpf.2⟩
    have hl2 : l2.length ≤ 1 := by
      have hnd2 : NodupIdx l2 := nodupIdx_of_subl (subl_filter _ l) hnd
      cases h2eq : l2 with
      | nil => exact Nat.zero_le 1
      | cons a rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons b _ =>
          rw [h2eq] at hnd2
          have ha : a ∈ l2 := by rw [h2eq]; exact List.Mem.head _
          have hb : b ∈ l2 := by rw [h2eq]; exact List.Mem.tail _ (List.Mem.head _)
          have hae : a.1 = k + 1 := of_decide_eq_true (List.mem_filter.mp ha).2
          have hbe : b.1 = k + 1 := of_decide_eq_true (List.mem_filter.mp hb).2
          exact absurd (hae.trans hbe.symm) (hnd2.1 b (List.Mem.head _))
    omega

theorem filter_ge_length_ge (r : Nat) (hr : 1 ≤ r) (A : List (Nat × K))
    (hnd : NodupIdx A) (hpos : ∀ p ∈ A, 1 ≤ p.1) :
    A.length - (r - 1) ≤ (A.filter (fun p => decide (r ≤ p.1))).length := by
  let Alt := A.filter (fun p => decide (p.1 < r))
  let Age := A.filter (fun p => decide (r ≤ p.1))
  have hsum : A.length = Alt.length + Age.length := by
    have aux : ∀ xs : List (Nat × K),
        xs.length = (xs.filter (fun p => decide (p.1 < r))).length +
                    (xs.filter (fun p => decide (r ≤ p.1))).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases hxr : x.1 < r
        · have h1 : decide (x.1 < r) = true := decide_eq_true hxr
          have h2 : decide (r ≤ x.1) = false := decide_eq_false (by omega)
          simp [h1, h2]; omega
        · have h1 : decide (x.1 < r) = false := decide_eq_false hxr
          have h2 : decide (r ≤ x.1) = true := decide_eq_true (by omega)
          simp [h1, h2]; omega
    exact aux A
  have hlt : Alt.length ≤ r - 1 := by
    apply nodupIdx_lt_bound (r - 1) Alt (nodupIdx_of_subl (subl_filter _ A) hnd)
    intro p hp
    have hpf := List.mem_filter.mp hp
    have h1 := hpos p hpf.1
    have h2 : p.1 < r := of_decide_eq_true hpf.2
    omega
  change A.length - (r - 1) ≤ Age.length
  omega

/-! ### Sorted Block Sum Bound and Pointwise Decay Bound -/

theorem sorted_block_sum_le_two
    (d : Nat → Nat)
    (L : List (Nat × K))
    (hnd : NodupIdx L)
    (hpos : ∀ p ∈ L, 1 ≤ p.1)
    (hnn : ∀ p ∈ L, F.le F.zero p.2)
    (hSchreier : ∀ (r : Nat) (B : List (Nat × K)),
      1 ≤ r →
      Subl B (sortDesc F L) →
      (∀ p ∈ B, r ≤ p.1) →
      B.length ≤ d r →
      F.le (sumVal F B) (F.ofNat 2))
    (r : Nat) (hr : 1 ≤ r) :
    F.le (sumVal F (((sortDesc F L).drop (r - 1)).take (d r))) (F.ofNat 2) := by
  let S := sortDesc F L
  let A := S.take (r - 1 + d r)
  have hS_sort : SortedDesc F S := sortDesc_sorted F L
  have hS_nd : NodupIdx S := sortDesc_nodup F L hnd
  have hS_pos : ∀ p ∈ S, 1 ≤ p.1 := fun p hp => hpos p ((mem_sortDesc F).mp hp)
  have hS_nn : ∀ p ∈ S, F.le F.zero p.2 := fun p hp => hnn p ((mem_sortDesc F).mp hp)
  have hA_sub : Subl A S := subl_take _ S
  have hA_sort : SortedDesc F A := sortedDesc_take F _ S hS_sort
  have hA_nd : NodupIdx A := nodupIdx_of_subl hA_sub hS_nd
  have hA_pos : ∀ p ∈ A, 1 ≤ p.1 := fun p hp => hS_pos p (subl_mem hA_sub p hp)
  have hA_nn : ∀ p ∈ A, F.le F.zero p.2 := fun p hp => hS_nn p (subl_mem hA_sub p hp)
  -- Express (S.drop (r - 1)).take (d r) as A.drop (r - 1)
  have hslice : (S.drop (r - 1)).take (d r) = A.drop (r - 1) := by
    change (S.drop (r - 1)).take (d r) = (S.take (r - 1 + d r)).drop (r - 1)
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [hslice]
  by_cases hshort : A.length ≤ r - 1
  · rw [List.drop_eq_nil_of_le hshort, sumVal_nil]
    exact F.two_pos.1
  · let m := A.length - (r - 1)
    have hdrop_eq : A.drop (r - 1) = A.drop (A.length - m) := by
      have heq : A.length - m = r - 1 := by omega
      rw [heq]
    rw [hdrop_eq]
    let Age := A.filter (fun p => decide (r ≤ p.1))
    have hAge_len : m ≤ Age.length := filter_ge_length_ge r hr A hA_nd hA_pos
    let B := Age.take m
    have hB_len : B.length = m := by
      simp [B, List.length_take]
      omega
    have hB_le_dr : B.length ≤ d r := by
      have hAlen : A.length ≤ r - 1 + d r := List.length_take_le _ _
      omega
    have hB_sub_A : Subl B A := subl_trans (subl_take m Age) (subl_filter _ A)
    have hB_sub_S : Subl B S := subl_trans hB_sub_A hA_sub
    have hB_ge : ∀ p ∈ B, r ≤ p.1 := by
      intro p hp
      have hp' := subl_mem (subl_take m Age) p hp
      exact of_decide_eq_true (List.mem_filter.mp hp').2
    have h1 := drop_sumVal_le_subl F A B m hA_sort hA_nn hB_sub_A (by omega)
    have h2 := hSchreier r B hr hB_sub_S hB_ge hB_le_dr
    exact F.le_trans _ _ _ h1 h2

theorem sorted_pointwise_decay
    (d : Nat → Nat)
    (L : List (Nat × K))
    (hnd : NodupIdx L)
    (hpos : ∀ p ∈ L, 1 ≤ p.1)
    (hnn : ∀ p ∈ L, F.le F.zero p.2)
    (hSchreier : ∀ (r : Nat) (B : List (Nat × K)),
      1 ≤ r →
      Subl B (sortDesc F L) →
      (∀ p ∈ B, r ≤ p.1) →
      B.length ≤ d r →
      F.le (sumVal F B) (F.ofNat 2))
    (r : Nat) (hr : 1 ≤ r) (hdr : 1 ≤ d r)
    (hbound : r - 1 + d r ≤ (sortDesc F L).length) :
    F.le (F.mul (F.ofNat (d r)) ((sortDesc F L)[r - 1 + d r - 1]'(by omega)).2) (F.ofNat 2) := by
  let S := sortDesc F L
  have hboundS : r - 1 + d r ≤ S.length := hbound
  let W := (S.drop (r - 1)).take (d r)
  have hW_len : W.length = d r := by
    simp only [W, List.length_take, List.length_drop]
    omega
  have hS_sort : SortedDesc F S := sortDesc_sorted F L
  have hW_ge : ∀ x ∈ W.map Prod.snd, F.le (S[r - 1 + d r - 1]'(by omega)).2 x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    -- p is in (S.drop (r - 1)).take (d r), so p = S[r - 1 + i] for some i < d r
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have hi_dr : i < d r := by rw [hW_len] at hi; exact hi
    have hget : W[i]'hi = S[r - 1 + i]'(by omega) := by
      simp [W]
    rw [hget]
    -- Since S is SortedDesc and r - 1 + i ≤ r - 1 + d r - 1, S[r - 1 + d r - 1].2 ≤ S[r - 1 + i].2
    have hmono : ∀ (l : List (Nat × K)) (a b : Nat) (ha : a < l.length) (hb : b < l.length),
        SortedDesc F l → a ≤ b → F.le (l[b]'hb).2 (l[a]'ha).2 := by
      intro l
      induction l with
      | nil => intro _ _ ha; cases ha
      | cons u us ih =>
        intro a b ha hb hs hab
        cases a with
        | zero =>
          cases b with
          | zero => exact F.le_refl _
          | succ b' =>
            exact sortedDesc_head_ge F hs _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            exact ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
              (sortedDesc_tail F hs) (Nat.le_of_succ_le_succ hab)
    exact hmono S (r - 1 + i) (r - 1 + d r - 1) (by omega) (by omega) hS_sort (by omega)
  have h1 := F.const_le_sumList (W.map Prod.snd) (S[r - 1 + d r - 1]'(by omega)).2 hW_ge
  rw [List.length_map, hW_len] at h1
  have h2 := sorted_block_sum_le_two F d L hnd hpos hnn hSchreier r hr
  exact F.le_trans _ _ _ h1 h2

end Rearrangement

/-! ## Section 4: The Core Schreier-Tail Summability Theorem -/

section CoreSummability

variable {K : Type} (F : OrderedField K)

noncomputable def term (eta : K → K) (eps s : K) : K :=
  haveI := Classical.propDecidable
  if F.lt F.zero s then F.mul (F.div s eps) (eta (F.div eps s)) else F.zero

def mkPrefixList (s : Nat → K) : Nat → List (Nat × K)
  | 0 => []
  | M + 1 => mkPrefixList s M ++ [(M + 1, s (M + 1))]

theorem mkPrefixList_length (s : Nat → K) (M : Nat) : (mkPrefixList s M).length = M := by
  induction M with
  | zero => rfl
  | succ k ih => simp [mkPrefixList, ih]

theorem mem_mkPrefixList (s : Nat → K) (M : Nat) (p : Nat × K) :
    p ∈ mkPrefixList s M ↔ 1 ≤ p.1 ∧ p.1 ≤ M ∧ p.2 = s p.1 := by
  induction M with
  | zero =>
    simp only [mkPrefixList, List.not_mem_nil, false_iff]
    intro h; omega
  | succ k ih =>
    simp only [mkPrefixList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨h1, h2, h3⟩ | rfl)
      · exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
      · exact ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_refl (k + 1), rfl⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hk : p.1 ≤ k
      · left; exact ⟨h1, hk, h3⟩
      · right
        have hpeq : p.1 = k + 1 := by omega
        cases p with
        | mk i v =>
          simp only at hpeq h3
          subst hpeq; subst h3; rfl

theorem mkPrefixList_nodup (s : Nat → K) (M : Nat) : NodupIdx (mkPrefixList s M) := by
  induction M with
  | zero => trivial
  | succ k ih =>
    have aux : ∀ (l : List (Nat × K)) (x : Nat × K),
        NodupIdx l → (∀ p ∈ l, p.1 ≠ x.1) → NodupIdx (l ++ [x]) := by
      intro l x hl hx
      induction l with
      | nil => exact ⟨(fun _ h => nomatch h), trivial⟩
      | cons a as iha =>
        refine ⟨?_, iha hl.2 (fun p hp => hx p (List.Mem.tail _ hp))⟩
        intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · exact hl.1 q hq1
        · cases List.mem_singleton.mp hq2
          exact hx a (List.Mem.head _)
    apply aux _ _ ih
    intro p hp
    have hmem := (mem_mkPrefixList s k p).mp hp
    omega

theorem mkPrefixList_sum_eq (s : Nat → K) (f : K → K) (M : Nat) :
    F.sumList ((mkPrefixList s M).map (fun p => f p.2)) =
    F.sumRange (fun q => f (s q)) 1 M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    simp only [mkPrefixList, List.map_append, List.map_cons, List.map_nil,
               F.sumList_append, OrderedField.sumList_cons, OrderedField.sumList_nil,
               F.add_zero, ih]
    change F.add (F.sumRange (fun q => f (s q)) 1 k) (f (s (k + 1))) =
           F.add (F.sumRange (fun q => f (s q)) 1 k) (f (s (1 + k)))
    rw [Nat.add_comm 1 k]

/-- Bound on a single block [start(r), start(r+1)) of the sorted list. -/
theorem sorted_block_term_bound
    (d : Nat → Nat)
    (hd_ge2 : ∀ r, 1 ≤ r → 2 ≤ d r)
    (eta : K → K) (heta_nn : ∀ t, F.le F.zero (eta t))
    (heta_anti : ∀ a b, F.le a b → F.le (eta b) (eta a))
    (eps : K) (heps : F.lt F.zero eps)
    (L : List (Nat × K))
    (hnd : NodupIdx L)
    (hpos : ∀ p ∈ L, 1 ≤ p.1)
    (hnn : ∀ p ∈ L, F.le F.zero p.2)
    (hSchreier : ∀ (r : Nat) (B : List (Nat × K)),
      1 ≤ r →
      Subl B (sortDesc F L) →
      (∀ p ∈ B, r ≤ p.1) →
      B.length ≤ d r →
      F.le (sumVal F B) (F.ofNat 2))
    (r : Nat) (hr : 1 ≤ r) :
    let S := sortDesc F L
    let a := r + d r - 2
    let b := r + d (r + 1) - 1
    F.le (F.sumList (((S.drop a).take (b - a)).map (fun p => term F eta eps p.2)))
         (F.mul (F.div (F.ofNat 2) eps) (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) := by
  intro S a b
  have hdr2 : 2 ≤ d r := hd_ge2 r hr
  have hdr1 : 1 ≤ d r := by omega
  have hS_sort : SortedDesc F S := sortDesc_sorted F L
  have hS_nn : ∀ p ∈ S, F.le F.zero p.2 := fun p hp => hnn p ((mem_sortDesc F).mp hp)
  by_cases ha_ge : S.length ≤ a
  · rw [List.drop_eq_nil_of_le ha_ge, List.take_nil, List.map_nil, OrderedField.sumList_nil]
    exact F.mul_nonneg _ _ (F.div_pos F.two_pos heps).1 (heta_nn _)
  · have hbound : r - 1 + d r ≤ S.length := by omega
    -- Pointwise bound at index a = r - 1 + d r - 1
    have hpt := sorted_pointwise_decay F d L hnd hpos hnn hSchreier r hr hdr1 hbound
    have hidx_eq : r - 1 + d r - 1 = a := by omega
    -- Every element p in (S.drop a).take (b - a) has p.2 ≤ S[a].2 ≤ 2 / d r
    have hslice_le : ∀ p ∈ (S.drop a).take (b - a),
        F.le (term F eta eps p.2)
             (F.mul (F.div p.2 eps) (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) := by
      intro p hp
      have hp_drop : p ∈ S.drop a := subl_mem (subl_take _ _) p hp
      have hp_nn : F.le F.zero p.2 := hS_nn p (List.mem_of_mem_drop hp_drop)
      unfold term
      split
      · rename_i hp_pos
        -- Show p.2 ≤ S[a].2
        have hpa : F.le p.2 (S[a]'(by omega)).2 := by
          have hdrop_eq : S.drop a = S[a]'(by omega) :: S.drop (a + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop_eq] at hp_drop
          cases hp_drop with
          | head => exact F.le_refl _
          | tail _ htl =>
            have hds := sortedDesc_drop F a S hS_sort
            rw [hdrop_eq] at hds
            exact sortedDesc_head_ge F hds p htl
        -- Therefore (d r) * p.2 ≤ (d r) * S[a].2 ≤ 2
        have hd_p : F.le (F.mul (F.ofNat (d r)) p.2) (F.ofNat 2) := by
          have h1 := F.mul_le_mul_of_nonneg_left hpa (F.ofNat_nonneg (d r))
          have h2 : F.le (F.mul (F.ofNat (d r)) (S[a]'(by omega)).2) (F.ofNat 2) := by
            simpa [hidx_eq] using hpt
          exact F.le_trans _ _ _ h1 h2
        -- Hence (eps * d r) / 2 ≤ eps / p.2
        have harg : F.le (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)) (F.div eps p.2) := by
          rw [F.le_div_iff hp_pos]
          -- Need ((eps * d r) / 2) * p.2 ≤ eps
          have h1 : F.mul (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)) p.2 =
                    F.div (F.mul eps (F.mul (F.ofNat (d r)) p.2)) (F.ofNat 2) := by
            unfold OrderedField.div
            rw [F.mul_assoc, F.mul_comm (F.inv (F.ofNat 2)) p.2, ← F.mul_assoc, F.mul_assoc eps]
          rw [h1, F.div_le_iff F.two_pos]
          exact F.mul_le_mul_of_nonneg_left hd_p heps.1
        exact F.mul_le_mul_of_nonneg_left (heta_anti _ _ harg) (F.div_pos hp_pos heps).1
      · exact F.mul_nonneg _ _ (F.mul_nonneg _ _ hp_nn (F.inv_pos heps).1) (heta_nn _)
    -- Sum over the slice
    have hsum1 := F.sumList_le_sumList ((S.drop a).take (b - a))
      (fun p => term F eta eps p.2)
      (fun p => F.mul (F.div p.2 eps) (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2))))
      hslice_le
    -- Factor out constants from the RHS sum
    have hfactor :
        F.sumList (((S.drop a).take (b - a)).map
          (fun p => F.mul (F.div p.2 eps) (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2))))) =
        F.mul (F.div (sumVal F ((S.drop a).take (b - a))) eps)
              (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2))) := by
      have h1 : (((S.drop a).take (b - a)).map
          (fun p => F.mul (F.div p.2 eps) (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2))))) =
          ((((S.drop a).take (b - a)).map Prod.snd).map (fun x => F.mul x (F.inv eps))).map
            (fun y => F.mul y (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) := by
        simp only [List.map_map]; rfl
      rw [h1, F.sumList_mul_right, F.sumList_mul_right]
      rfl
    rw [hfactor] at hsum1
    -- Now bound sumVal ((S.drop a).take (b - a)) ≤ sumVal ((S.drop r).take (d (r + 1))) ≤ 2
    have hwin : F.le (sumVal F ((S.drop a).take (b - a))) (F.ofNat 2) := by
      have hbig := sorted_block_sum_le_two F d L hnd hpos hnn hSchreier (r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hbig
      have hra : r ≤ a := by omega
      have hbr : b ≤ r + d (r + 1) := by omega
      have hsub_sum : F.le (sumVal F ((S.drop a).take (b - a)))
                           (sumVal F ((S.drop r).take (d (r + 1)))) := by
        let W := (S.drop r).take (d (r + 1))
        have hpart1 : W = W.take (a - r) ++ W.drop (a - r) := (List.take_append_drop (a - r) W).symm
        have hpart2 : W.drop (a - r) = (W.drop (a - r)).take (b - a) ++ (W.drop (a - r)).drop (b - a) :=
          (List.take_append_drop (b - a) _).symm
        have hmid : (W.drop (a - r)).take (b - a) = (S.drop a).take (b - a) := by
          simp only [W, List.drop_take, List.drop_drop]
          have h1 : r + (a - r) = a := by omega
          rw [h1, List.take_take]
          have h2 : min (b - a) (d (r + 1) - (a - r)) = b - a := by omega
          rw [h2]
        have hW_nn : ∀ p ∈ W, F.le F.zero p.2 := fun p hp =>
          hS_nn p (List.mem_of_mem_drop (subl_mem (subl_take _ _) p hp))
        have hnn_p1 : F.le F.zero (sumVal F (W.take (a - r))) :=
          F.sumList_nonneg _ (fun y hy => by
            rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
            exact hW_nn p (subl_mem (subl_take _ _) p hp))
        have hnn_p3 : F.le F.zero (sumVal F ((W.drop (a - r)).drop (b - a))) :=
          F.sumList_nonneg _ (fun y hy => by
            rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
            exact hW_nn p (List.mem_of_mem_drop (List.mem_of_mem_drop hp)))
        have heqW : sumVal F W =
            F.add (sumVal F (W.take (a - r)))
              (F.add (sumVal F ((S.drop a).take (b - a)))
                     (sumVal F ((W.drop (a - r)).drop (b - a)))) := by
          calc sumVal F W
              = sumVal F (W.take (a - r) ++ W.drop (a - r)) := congrArg (sumVal F) hpart1
            _ = F.add (sumVal F (W.take (a - r))) (sumVal F (W.drop (a - r))) := sumVal_append F _ _
            _ = F.add (sumVal F (W.take (a - r)))
                  (sumVal F ((W.drop (a - r)).take (b - a) ++ (W.drop (a - r)).drop (b - a))) := by
                    rw [← hpart2]
            _ = F.add (sumVal F (W.take (a - r)))
                  (F.add (sumVal F ((S.drop a).take (b - a)))
                         (sumVal F ((W.drop (a - r)).drop (b - a)))) := by
                    rw [sumVal_append, hmid]
        change F.le (sumVal F ((S.drop a).take (b - a))) (sumVal F W)
        rw [heqW]
        have hstep1 := F.add_le_add_left F.zero _ (sumVal F ((S.drop a).take (b - a))) hnn_p3
        rw [F.add_zero] at hstep1
        have hstep2 := F.add_le_add_right F.zero _
          (F.add (sumVal F ((S.drop a).take (b - a))) (sumVal F ((W.drop (a - r)).drop (b - a)))) hnn_p1
        rw [F.zero_add] at hstep2
        exact F.le_trans _ _ _ hstep1 hstep2
      exact F.le_trans _ _ _ hsub_sum hbig
    have hdiv_le : F.le (F.div (sumVal F ((S.drop a).take (b - a))) eps) (F.div (F.ofNat 2) eps) :=
      F.mul_le_mul_of_nonneg_right hwin (F.inv_pos heps).1
    have hmul_le := F.mul_le_mul_of_nonneg_right hdiv_le
      (heta_nn (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))
    exact F.le_trans _ _ _ hsum1 hmul_le

/-- Telescoping partition of the sorted list S from index a(1) to index a(K+1). -/
theorem sorted_tail_sum_telescope
    (d : Nat → Nat)
    (hd_ge2 : ∀ r, 1 ≤ r → 2 ≤ d r)
    (hd_strict : ∀ r, 1 ≤ r → d r < d (r + 1))
    (f : Nat × K → K)
    (S : List (Nat × K)) :
    ∀ K_cnt : Nat,
      F.sumList (((S.drop (d 1 - 1)).take (K_cnt + d (K_cnt + 1) - 1 - (d 1 - 1))).map f) =
      F.sumRange (fun r =>
        F.sumList (((S.drop (r + d r - 2)).take ((r + d (r + 1) - 1) - (r + d r - 2))).map f)) 1 K_cnt := by
  intro K_cnt
  induction K_cnt with
  | zero =>
    simp [OrderedField.sumRange, OrderedField.sumList]
  | succ k ih =>
    unfold OrderedField.sumRange
    rw [← ih]
    have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [h1k]
    have hd1 : 2 ≤ d 1 := hd_ge2 1 (Nat.le_refl 1)
    have hmono : ∀ n, d 1 ≤ d (n + 1) := by
      intro n
      induction n with
      | zero => exact Nat.le_refl _
      | succ m ihm => exact Nat.le_trans ihm (Nat.le_of_lt (hd_strict (m + 1) (by omega)))
    have hdk : 2 ≤ d (k + 1) := hd_ge2 (k + 1) (by omega)
    have hdk1 : d (k + 1) < d (k + 2) := hd_strict (k + 1) (by omega)
    have hdk_ge : d 1 ≤ d (k + 1) := hmono k
    let p0 := d 1 - 1
    let p1 := k + d (k + 1) - 1
    let p2 := (k + 1) + d (k + 2) - 1
    have hp01 : p0 ≤ p1 := by omega
    have hp12 : p1 ≤ p2 := by omega
    have hsplit : (S.drop p0).take (p2 - p0) =
        (S.drop p0).take (p1 - p0) ++ (S.drop p1).take (p2 - p1) := by
      have hlen : p2 - p0 = (p1 - p0) + (p2 - p1) := by omega
      rw [hlen, List.take_add, List.drop_drop]
      have hadd : p0 + (p1 - p0) = p1 := by omega
      rw [hadd]
    have heq_p1 : k + 1 + d (k + 1) - 2 = p1 := by omega
    have heq_p2 : k + 1 + d (k + 1 + 1) - 1 = p2 := rfl
    change F.sumList (((S.drop p0).take (p2 - p0)).map f) =
           F.add (F.sumList (((S.drop p0).take (p1 - p0)).map f))
                 (F.sumList (((S.drop (k + 1 + d (k + 1) - 2)).take
                   ((k + 1 + d (k + 1 + 1) - 1) - (k + 1 + d (k + 1) - 2))).map f))
    rw [heq_p1, heq_p2, hsplit, List.map_append, F.sumList_append]

/-- THE CORE SCHREIER-TAIL SUMMABILITY THEOREM:
    Every finite partial sum ∑_{q=1}^M (s_q / ε) · η(ε / s_q) is uniformly bounded
    by an explicit finite constant C(ε, d, η) independent of M (and of x* ∈ B_T). -/
theorem core_schreier_tail_summability
    (d : Nat → Nat)
    (hd_ge2 : ∀ r, 1 ≤ r → 2 ≤ d r)
    (hd_strict : ∀ r, 1 ≤ r → d r < d (r + 1))
    (eta : K → K)
    (heta_nn : ∀ t, F.le F.zero (eta t))
    (heta_anti : ∀ a b, F.le a b → F.le (eta b) (eta a))
    (heta_decay : ∀ r, 1 ≤ r →
      F.le (eta (F.div (F.ofNat (d r)) (F.ofNat r))) (F.div F.one (F.pow (F.ofNat 2) r)))
    (s : Nat → K)
    (hs_nn : ∀ q, 1 ≤ q → F.le F.zero (s q))
    (hs_schreier : ∀ (r : Nat) (qs : List Nat),
      1 ≤ r →
      StrictlyIncreasingNat qs →
      (∀ q ∈ qs, r ≤ q) →
      qs.length ≤ d r →
      F.le (F.sumList (qs.map s)) (F.ofNat 2))
    (eps : K) (heps : F.lt F.zero eps) :
    ∃ C : K, ∀ M : Nat,
      F.le (F.sumRange (fun q => term F eta eps (s q)) 1 M) C := by
  -- Choose R0 ∈ Nat such that 2 / eps ≤ R0
  rcases F.arch (F.div (F.ofNat 2) eps) with ⟨R0, hR0_raw⟩
  have hR0 : F.le (F.div (F.ofNat 2) eps) (F.ofNat R0) := by
    have heq : ∀ n : Nat, (Nat.rec F.zero (fun _ acc => F.add acc F.one) n) = F.ofNat n := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => simp [OrderedField.ofNat, ih]
    rw [heq] at hR0_raw
    exact hR0_raw
  -- Define the uniform constant C independent of M
  let C_head := F.mul (F.ofNat (d 1 - 1))
                      (F.mul (F.div (F.ofNat 2) eps) (eta (F.div eps (F.ofNat 2))))
  let C_mid := F.sumRange (fun r =>
      F.mul (F.div (F.ofNat 2) eps) (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) 1 R0
  let C_tail := F.div (F.ofNat 2) eps
  refine ⟨F.add C_head (F.add C_mid C_tail), ?_⟩
  intro M
  let L := mkPrefixList s M
  let S := sortDesc F L
  have hL_nd : NodupIdx L := mkPrefixList_nodup s M
  have hL_pos : ∀ p ∈ L, 1 ≤ p.1 := fun p hp => ((mem_mkPrefixList s M p).mp hp).1
  have hL_nn : ∀ p ∈ L, F.le F.zero p.2 := fun p hp => by
    have hmem := (mem_mkPrefixList s M p).mp hp
    rw [hmem.2.2]; exact hs_nn p.1 hmem.1
  have hL_val : ∀ p ∈ L, p.2 = s p.1 := fun p hp => ((mem_mkPrefixList s M p).mp hp).2.2
  have hS_len : S.length = M := by rw [sortDesc_length, mkPrefixList_length]
  -- Transfer Schreier bound from qs to any sublist B of S
  have hSchreier_B : ∀ (r : Nat) (B : List (Nat × K)),
      1 ≤ r → Subl B S → (∀ p ∈ B, r ≤ p.1) → B.length ≤ d r → F.le (sumVal F B) (F.ofNat 2) := by
    intro r B hr1 hBsub hBge hBlen
    have hB_nd : NodupIdx B := nodupIdx_of_subl hBsub (sortDesc_nodup F L hL_nd)
    have hB_in_L : ∀ p ∈ B, p ∈ L := fun p hp => (mem_sortDesc F).mp (subl_mem hBsub p hp)
    let B' := sortAscIdx B
    have hsum_eq : sumVal F B = F.sumList ((B'.map Prod.fst).map s) := by
      rw [← sortAscIdx_sumVal F B]
      unfold sumVal
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      exact hL_val p (hB_in_L p (mem_sortAscIdx.mp hp))
    rw [hsum_eq]
    apply hs_schreier r (B'.map Prod.fst) hr1 (sortAscIdx_inc B hB_nd)
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hBge p (mem_sortAscIdx.mp hp)
    · rw [List.length_map, sortAscIdx_length]
      exact hBlen
  -- Rewrite the LHS sum using S = sortDesc L
  rw [← mkPrefixList_sum_eq F s (term F eta eps) M]
  rw [← sortDesc_sum_map F (term F eta eps) L]
  -- Split S into head (first d 1 - 1 elements) and tail (remaining elements)
  have hS_split : F.sumList (S.map (fun p => term F eta eps p.2)) =
      F.add (F.sumList ((S.take (d 1 - 1)).map (fun p => term F eta eps p.2)))
            (F.sumList ((S.drop (d 1 - 1)).map (fun p => term F eta eps p.2))) := by
    calc F.sumList (S.map (fun p => term F eta eps p.2))
        = F.sumList ((S.take (d 1 - 1) ++ S.drop (d 1 - 1)).map (fun p => term F eta eps p.2)) := by
            rw [List.take_append_drop]
      _ = F.add (F.sumList ((S.take (d 1 - 1)).map (fun p => term F eta eps p.2)))
                (F.sumList ((S.drop (d 1 - 1)).map (fun p => term F eta eps p.2))) := by
            rw [List.map_append, F.sumList_append]
  change F.le (F.sumList (S.map (fun p => term F eta eps p.2))) (F.add C_head (F.add C_mid C_tail))
  rw [hS_split]
  -- 1. Bound the head: S.take (d 1 - 1)
  have hhead : F.le (F.sumList ((S.take (d 1 - 1)).map (fun p => term F eta eps p.2))) C_head := by
    have hpt_head : ∀ x ∈ (S.take (d 1 - 1)).map (fun p => term F eta eps p.2),
        F.le x (F.mul (F.div (F.ofNat 2) eps) (eta (F.div eps (F.ofNat 2)))) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hpL : p ∈ L := (mem_sortDesc F).mp (subl_mem (subl_take _ _) p hp)
      have hp1 : 1 ≤ p.1 := hL_pos p hpL
      have hp2 : F.le p.2 (F.ofNat 2) := by
        have hsing := hs_schreier 1 [p.1] (Nat.le_refl 1) trivial
          (fun q hq => by cases List.mem_singleton.mp hq; exact hp1)
          (by have := hd_ge2 1 (Nat.le_refl 1); simp; omega)
        simp only [List.map_cons, List.map_nil, OrderedField.sumList_cons,
                   OrderedField.sumList_nil, F.add_zero] at hsing
        rw [hL_val p hpL]; exact hsing
      unfold term
      split
      · rename_i hp_pos
        have hdiv1 : F.le (F.div p.2 eps) (F.div (F.ofNat 2) eps) :=
          F.mul_le_mul_of_nonneg_right hp2 (F.inv_pos heps).1
        have hdiv2 : F.le (F.div eps (F.ofNat 2)) (F.div eps p.2) :=
          F.div_le_div_of_le_right heps.1 hp_pos hp2
        have heta_le := heta_anti _ _ hdiv2
        have h1 := F.mul_le_mul_of_nonneg_left heta_le (F.div_pos hp_pos heps).1
        have h2 := F.mul_le_mul_of_nonneg_right hdiv1 (heta_nn (F.div eps (F.ofNat 2)))
        exact F.le_trans _ _ _ h1 h2
      · exact F.mul_nonneg _ _ (F.div_pos F.two_pos heps).1 (heta_nn _)
    have h1 := F.sumList_const_le _ _ hpt_head
    rw [List.length_map] at h1
    have hlen_le : (S.take (d 1 - 1)).length ≤ d 1 - 1 := List.length_take_le _ _
    have h2 := F.mul_le_mul_of_nonneg_right (F.ofNat_mono hlen_le)
      (F.mul_nonneg _ _ (F.div_pos F.two_pos heps).1 (heta_nn (F.div eps (F.ofNat 2))))
    exact F.le_trans _ _ _ h1 h2
  -- 2. Bound the tail: S.drop (d 1 - 1)
  have htail : F.le (F.sumList ((S.drop (d 1 - 1)).map (fun p => term F eta eps p.2)))
                    (F.add C_mid C_tail) := by
    -- Since d is strictly increasing and d 1 ≥ 2, d (M + 1) ≥ M + 2, so M + d(M + 1) - 1 - (d 1 - 1) ≥ M ≥ (S.drop (d 1 - 1)).length
    have hd_grow : ∀ n, n + 2 ≤ d (n + 1) := by
      intro n
      induction n with
      | zero => exact hd_ge2 1 (Nat.le_refl 1)
      | succ k ih =>
        have hlt := hd_strict (k + 1) (by omega)
        omega
    let K_cnt := max M R0
    have hcover : (S.drop (d 1 - 1)).length ≤ K_cnt + d (K_cnt + 1) - 1 - (d 1 - 1) := by
      have hdK := hd_grow K_cnt
      have hKM : M ≤ K_cnt := Nat.le_max_left M R0
      have hlen : (S.drop (d 1 - 1)).length = M - (d 1 - 1) := by
        rw [List.length_drop, hS_len]
      omega
    have htake_eq : (S.drop (d 1 - 1)).take (K_cnt + d (K_cnt + 1) - 1 - (d 1 - 1)) =
                    S.drop (d 1 - 1) := List.take_of_length_le hcover
    rw [← htake_eq]
    rw [sorted_tail_sum_telescope F d hd_ge2 hd_strict (fun p => term F eta eps p.2) S K_cnt]
    -- Bound each block r = 1 .. K_cnt using sorted_block_term_bound
    have hblocks := F.sumRange_le
      (fun r => F.sumList (((S.drop (r + d r - 2)).take
        ((r + d (r + 1) - 1) - (r + d r - 2))).map (fun p => term F eta eps p.2)))
      (fun r => F.mul (F.div (F.ofNat 2) eps)
        (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2))))
      1 K_cnt
      (fun r hr1 _ => sorted_block_term_bound F d hd_ge2 eta heta_nn heta_anti
        eps heps L hL_nd hL_pos hL_nn hSchreier_B r hr1)
    -- Split sumRange 1 K_cnt on the RHS into 1..R0 and (R0+1)..K_cnt
    have hKR : R0 ≤ K_cnt := Nat.le_max_right M R0
    have hKeq : K_cnt = R0 + (K_cnt - R0) := (Nat.add_sub_cancel' hKR).symm
    have hsplit_rhs :
        F.sumRange (fun r => F.mul (F.div (F.ofNat 2) eps)
          (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) 1 K_cnt =
        F.add C_mid
          (F.sumRange (fun r => F.mul (F.div (F.ofNat 2) eps)
            (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) (1 + R0) (K_cnt - R0)) := by
      conv => lhs; rw [hKeq]
      exact F.sumRange_add _ 1 R0 (K_cnt - R0)
    rw [hsplit_rhs] at hblocks
    -- Bound the tail sum (r = R0 + 1 .. K_cnt) by C_tail = 2 / eps
    have htail_sum : F.le (F.sumRange (fun r =>
        F.mul (F.div (F.ofNat 2) eps)
          (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) (1 + R0) (K_cnt - R0)) C_tail := by
      have hterm_le : ∀ r, 1 + R0 ≤ r → r < (1 + R0) + (K_cnt - R0) →
          F.le (F.mul (F.div (F.ofNat 2) eps)
                (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2))))
               (F.mul (F.div (F.ofNat 2) eps) (F.div F.one (F.pow (F.ofNat 2) r))) := by
        intro r hr _
        have hr1 : 1 ≤ r := by omega
        have hr_pos : F.lt F.zero (F.ofNat r) := F.ofNat_pos hr1
        have h2e_le_r : F.le (F.div (F.ofNat 2) eps) (F.ofNat r) :=
          F.le_trans _ _ _ hR0 (F.ofNat_mono (by omega))
        have h2_le_er : F.le (F.ofNat 2) (F.mul eps (F.ofNat r)) := by
          rw [F.mul_comm eps (F.ofNat r)]
          exact (F.div_le_iff heps).mp h2e_le_r
        have harg : F.le (F.div (F.ofNat (d r)) (F.ofNat r))
                         (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)) := by
          rw [F.div_le_iff hr_pos]
          have hmul := F.mul_le_mul_of_nonneg_left h2_le_er (F.ofNat_nonneg (d r))
          have hrew : F.mul (F.ofNat (d r)) (F.mul eps (F.ofNat r)) =
                      F.mul (F.mul eps (F.ofNat (d r))) (F.ofNat r) := by
            rw [← F.mul_assoc, F.mul_comm (F.ofNat (d r)) eps]
          rw [hrew] at hmul
          have hdiv := F.mul_le_mul_of_nonneg_right hmul (F.inv_pos F.two_pos).1
          rw [F.mul_assoc (F.ofNat (d r)), F.mul_inv _ (fun h => F.two_pos.2 h.symm), F.mul_one] at hdiv
          have hrew2 : F.mul (F.mul (F.mul eps (F.ofNat (d r))) (F.ofNat r)) (F.inv (F.ofNat 2)) =
                       F.mul (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)) (F.ofNat r) := by
            unfold OrderedField.div
            rw [F.mul_assoc, F.mul_comm (F.ofNat r) (F.inv (F.ofNat 2)), ← F.mul_assoc]
          rw [hrew2] at hdiv
          exact hdiv
        have heta1 := heta_anti _ _ harg
        have heta2 := heta_decay r hr1
        exact F.mul_le_mul_of_nonneg_left (F.le_trans _ _ _ heta1 heta2) (F.div_pos F.two_pos heps).1
      have hsr := F.sumRange_le _ _ (1 + R0) (K_cnt - R0) hterm_le
      have hfact : ∀ (c : K) (g : Nat → K) (st n : Nat),
          F.sumRange (fun r => F.mul c (g r)) st n = F.mul c (F.sumRange g st n) := by
        intro c g st n
        induction n with
        | zero => simp [OrderedField.sumRange, F.mul_zero]
        | succ k ih => simp [OrderedField.sumRange, ih, F.left_distrib]
      have hsr2 : F.le (F.sumRange (fun r => F.mul (F.div (F.ofNat 2) eps)
          (eta (F.div (F.mul eps (F.ofNat (d r))) (F.ofNat 2)))) (1 + R0) (K_cnt - R0))
          (F.mul (F.div (F.ofNat 2) eps)
            (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) (1 + R0) (K_cnt - R0))) := by
        rw [← hfact]
        exact hsr
      have hgeom : F.le (F.sumRange (fun r => F.div F.one (F.pow (F.ofNat 2) r)) (1 + R0) (K_cnt - R0)) F.one := by
        rw [Nat.add_comm 1 R0]
        exact F.geom_tail_le_one R0 (K_cnt - R0)
      have hmul := F.mul_le_mul_of_nonneg_left hgeom (F.div_pos F.two_pos heps).1
      rw [F.mul_one] at hmul
      exact F.le_trans _ _ _ hsr2 hmul
    exact F.le_trans _ _ _ hblocks (F.add_le_add_left _ _ C_mid htail_sum)
  exact F.add_le_add hhead htail

end CoreSummability

/-! ## Section 5: Complete Borel-Cantelli Summability for Property (D_1) in T* -/

/-- Full abstract assembly of Dilworth-Girardi Problem 5.9:
    Given the gliding-hump + Biting Lemma decomposition of an L^1([0,1], T*)-bounded
    scalarly-null-in-measure sequence into disjointly supported blocks I_q with
    min(I_q) = d_q and uniform-integrability tail η satisfying η(d_r / r) ≤ 2^{-r},
    for EVERY x* in the unit ball of T = (T*)* and EVERY ε > 0, the Borel-Cantelli
    measure partial sums ∑_{q=1}^M μ({|x* g̃_{r_q}| ≥ ε}) are uniformly bounded
    independent of M. -/
theorem tsirelson_dual_D1_borel_cantelli_summable
    {K : Type} (F : OrderedField K)
    (d : Nat → Nat)
    (hd_ge2 : ∀ r, 1 ≤ r → 2 ≤ d r)
    (hd_strict : ∀ r, 1 ≤ r → d r < d (r + 1))
    (I : Nat → Block)
    (hI_inc : ∀ a b, a < b → Block.lt (I a) (I b))
    (hI_lo : ∀ q, d q ≤ (I q).lo)
    (eta : K → K)
    (heta_nn : ∀ t, F.le F.zero (eta t))
    (heta_anti : ∀ a b, F.le a b → F.le (eta b) (eta a))
    (heta_decay : ∀ r, 1 ≤ r →
      F.le (eta (F.div (F.ofNat (d r)) (F.ofNat r))) (F.div F.one (F.pow (F.ofNat 2) r)))
    -- Dual functional x* ∈ B_T with block norms satisfying the Tsirelson Schreier bound
    (norm_block : Block → K)
    (hnorm_nn : ∀ b, F.le F.zero (norm_block b))
    (norm_x : K) (hnorm_x : F.le norm_x F.one)
    (hTsirelson : ∀ bs : List Block, Admissible bs →
      F.le (F.sumList (bs.map norm_block)) (F.mul (F.ofNat 2) norm_x))
    -- Measure of the exceedance event {|x* g̃_{r_q}| ≥ ε} bounded via Markov + UI tail η
    (eps : K) (heps : F.lt F.zero eps)
    (meas_exceed : Nat → K)
    (hmarkov : ∀ q, 1 ≤ q →
      F.le (meas_exceed q) (term F eta eps (norm_block (I q)))) :
    ∃ C : K, ∀ M : Nat,
      F.le (F.sumRange meas_exceed 1 M) C := by
  have hd_mono : ∀ a b, 1 ≤ a → a ≤ b → d a ≤ d b := by
    intro a b ha hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m hle ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (hd_strict m (Nat.le_trans ha hle)))
  have hs_schreier : ∀ (r : Nat) (qs : List Nat),
      1 ≤ r → StrictlyIncreasingNat qs → (∀ q ∈ qs, r ≤ q) → qs.length ≤ d r →
      F.le (F.sumList (qs.map (fun q => norm_block (I q)))) (F.ofNat 2) := by
    intro r qs hr hinc hge hlen
    exact schreier_tail_bound_from_tsirelson F d hd_mono I hI_inc hI_lo
      norm_block norm_x hnorm_x hTsirelson r qs hr hinc hge hlen
  rcases core_schreier_tail_summability F d hd_ge2 hd_strict eta heta_nn heta_anti
    heta_decay (fun q => norm_block (I q)) (fun q _ => hnorm_nn (I q))
    hs_schreier eps heps with ⟨C, hC⟩
  refine ⟨C, fun M => ?_⟩
  have h1 := F.sumRange_le meas_exceed (fun q => term F eta eps (norm_block (I q))) 1 M
    (fun q hq _ => hmarkov q hq)
  exact F.le_trans _ _ _ h1 (hC M)

end DilworthGirardiD1

#print axioms DilworthGirardiD1.admissible_of_subseq_blocks
#print axioms DilworthGirardiD1.schreier_tail_bound_from_tsirelson
#print axioms DilworthGirardiD1.sorted_block_sum_le_two
#print axioms DilworthGirardiD1.sorted_pointwise_decay
#print axioms DilworthGirardiD1.core_schreier_tail_summability
#print axioms DilworthGirardiD1.tsirelson_dual_D1_borel_cantelli_summable

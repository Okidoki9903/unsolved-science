/-
  Complete Formal Resolution of Open Problem 23 from:
  A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
  DOI: 10.54216/jnfs.030204.

  Open Problem 23:
  "Can we define a geometrical system of n-cyclic refined neutrosophic points
   in a similar way of neutrosophic points? Is it Euclidean?"

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace NCyclicNeutrosophicGeometry

/-! ## Section 1: Ordered Fields and Finite Sums -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section FieldLemmas

private theorem ite_pos {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split <;> first | rfl | contradiction

private theorem ite_neg {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split <;> first | rfl | contradiction

variable {K : Type u} [OrderedField K]

abbrev sub (a b : K) : K := OrderedField.add a (OrderedField.neg b)

theorem add_zero (a : K) : OrderedField.add a OrderedField.zero = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : K) : OrderedField.add a (OrderedField.neg a) = OrderedField.zero := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem mul_one (a : K) : OrderedField.mul a OrderedField.one = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : K) :
    OrderedField.mul (OrderedField.add a b) c =
      OrderedField.add (OrderedField.mul a c) (OrderedField.mul b c) := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib,
      OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : OrderedField.add c a = OrderedField.add c b) : a = b := by
  have h1 := congrArg (OrderedField.add (OrderedField.neg c)) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc,
      OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : OrderedField.add a c = OrderedField.add b c) : a = b := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : OrderedField.add a b = OrderedField.zero) :
    OrderedField.neg a = b := by
  apply add_left_cancel (c := a)
  rw [add_right_neg, h]

theorem neg_neg (a : K) : OrderedField.neg (OrderedField.neg a) = a :=
  neg_eq_of_add_eq_zero (OrderedField.add_left_neg a)

theorem neg_zero : OrderedField.neg (OrderedField.zero : K) = OrderedField.zero :=
  neg_eq_of_add_eq_zero (add_zero OrderedField.zero)

theorem neg_add (a b : K) :
    OrderedField.neg (OrderedField.add a b) =
      OrderedField.add (OrderedField.neg a) (OrderedField.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (OrderedField.neg a),
      OrderedField.add_comm b (OrderedField.neg a), OrderedField.add_assoc (OrderedField.neg a) b,
      add_right_neg, add_zero, add_right_neg]

theorem mul_zero (a : K) : OrderedField.mul a OrderedField.zero = OrderedField.zero := by
  apply add_left_cancel (c := OrderedField.mul a OrderedField.zero)
  rw [← OrderedField.left_distrib, add_zero, add_zero]

theorem zero_mul (a : K) : OrderedField.mul OrderedField.zero a = OrderedField.zero := by
  rw [OrderedField.mul_comm, mul_zero]

theorem mul_neg (a b : K) :
    OrderedField.mul a (OrderedField.neg b) = OrderedField.neg (OrderedField.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) :
    OrderedField.mul (OrderedField.neg a) b = OrderedField.neg (OrderedField.mul a b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem neg_mul_neg (a b : K) :
    OrderedField.mul (OrderedField.neg a) (OrderedField.neg b) = OrderedField.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : sub a a = OrderedField.zero :=
  add_right_neg a

theorem add_sub_cancel (a b : K) : sub (OrderedField.add a b) b = a := by
  unfold sub
  rw [OrderedField.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : K) : OrderedField.add (sub a b) b = a := by
  unfold sub
  rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem sub_zero (a : K) : sub a OrderedField.zero = a := by
  unfold sub
  rw [neg_zero, add_zero]

theorem zero_sub (a : K) : sub OrderedField.zero a = OrderedField.neg a :=
  OrderedField.zero_add (OrderedField.neg a)

theorem mul_sub (a b c : K) :
    OrderedField.mul a (sub b c) = sub (OrderedField.mul a b) (OrderedField.mul a c) := by
  unfold sub
  rw [OrderedField.left_distrib, mul_neg]

theorem sub_mul (a b c : K) :
    OrderedField.mul (sub a b) c = sub (OrderedField.mul a c) (OrderedField.mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem neg_sub (a b : K) : OrderedField.neg (sub a b) = sub b a := by
  unfold sub
  rw [neg_add, neg_neg, OrderedField.add_comm]

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = OrderedField.zero) : a = b := by
  have h1 : OrderedField.add (sub a b) b = OrderedField.add OrderedField.zero b :=
    congrArg (fun x => OrderedField.add x b) h
  rw [sub_add_cancel, OrderedField.zero_add] at h1
  exact h1

theorem add_le_add_right {a b : K} (c : K) (h : OrderedField.le a b) :
    OrderedField.le (OrderedField.add a c) (OrderedField.add b c) := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_nonneg {a b : K} (ha : OrderedField.le OrderedField.zero a)
    (hb : OrderedField.le OrderedField.zero b) :
    OrderedField.le OrderedField.zero (OrderedField.add a b) := by
  have h1 := OrderedField.add_le_add_left OrderedField.zero b a hb
  rw [add_zero] at h1
  exact OrderedField.le_trans _ _ _ ha h1

theorem neg_nonneg_of_nonpos {a : K} (h : OrderedField.le a OrderedField.zero) :
    OrderedField.le OrderedField.zero (OrderedField.neg a) := by
  have h1 := OrderedField.add_le_add_left a OrderedField.zero (OrderedField.neg a) h
  rw [OrderedField.add_left_neg, add_zero] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : K} (h : OrderedField.le OrderedField.zero (OrderedField.neg a)) :
    OrderedField.le a OrderedField.zero := by
  have h1 := OrderedField.add_le_add_left OrderedField.zero (OrderedField.neg a) a h
  rw [add_zero, add_right_neg] at h1
  exact h1

theorem sub_nonneg_of_le {a b : K} (h : OrderedField.le a b) :
    OrderedField.le OrderedField.zero (sub b a) := by
  have h1 := add_le_add_right (OrderedField.neg a) h
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : OrderedField.le OrderedField.zero (sub b a)) :
    OrderedField.le a b := by
  have h1 := add_le_add_right a h
  rw [OrderedField.zero_add, sub_add_cancel] at h1
  exact h1

theorem sq_nonneg (a : K) : OrderedField.le OrderedField.zero (OrderedField.mul a a) := by
  cases OrderedField.le_total OrderedField.zero a with
  | inl h => exact OrderedField.mul_nonneg a a h h
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    have hsq := OrderedField.mul_nonneg _ _ hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem zero_le_one : OrderedField.le (OrderedField.zero : K) OrderedField.one := by
  have h := sq_nonneg (OrderedField.one : K)
  rw [OrderedField.one_mul] at h
  exact h

theorem add_eq_zero_of_nonneg {a b : K}
    (ha : OrderedField.le OrderedField.zero a)
    (hb : OrderedField.le OrderedField.zero b)
    (hab : OrderedField.add a b = OrderedField.zero) :
    a = OrderedField.zero ∧ b = OrderedField.zero := by
  have ha0 : OrderedField.le a OrderedField.zero := by
    have h1 := OrderedField.add_le_add_left OrderedField.zero b a hb
    rw [add_zero, hab] at h1
    exact h1
  have ea : a = OrderedField.zero := OrderedField.le_antisymm a OrderedField.zero ha0 ha
  rw [ea, OrderedField.zero_add] at hab
  exact ⟨ea, hab⟩

theorem two_ne_zero :
    OrderedField.add (OrderedField.one : K) OrderedField.one ≠ OrderedField.zero := by
  intro h
  have ⟨h1, _⟩ := add_eq_zero_of_nonneg (zero_le_one (K := K)) (zero_le_one (K := K)) h
  exact OrderedField.zero_ne_one h1.symm

theorem inv_nonneg {a : K} (ha : OrderedField.le OrderedField.zero a) (hne : a ≠ OrderedField.zero) :
    OrderedField.le OrderedField.zero (OrderedField.inv a) := by
  cases OrderedField.le_total OrderedField.zero (OrderedField.inv a) with
  | inl h => exact h
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    have hm := OrderedField.mul_nonneg a (OrderedField.neg (OrderedField.inv a)) ha hn
    rw [mul_neg, OrderedField.mul_inv_cancel a hne] at hm
    have h1 := nonpos_of_neg_nonneg hm
    have eq1 : (OrderedField.one : K) = OrderedField.zero :=
      OrderedField.le_antisymm _ _ h1 zero_le_one
    exact False.elim (OrderedField.zero_ne_one eq1.symm)

theorem sq_eq_zero_iff (a : K) : OrderedField.mul a a = OrderedField.zero ↔ a = OrderedField.zero := by
  constructor
  · intro h
    cases Classical.em (a = OrderedField.zero) with
    | inl h0 => exact h0
    | inr hne =>
      have h1 : OrderedField.mul (OrderedField.mul a a) (OrderedField.inv a) =
                OrderedField.mul OrderedField.zero (OrderedField.inv a) :=
        congrArg (fun x => OrderedField.mul x (OrderedField.inv a)) h
      rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel a hne, mul_one, zero_mul] at h1
      exact h1
  · intro h
    rw [h, mul_zero]

/-! ### Finite Sums over `Fin m` -/

def finSum : (m : Nat) → (Fin m → K) → K
  | 0, _ => OrderedField.zero
  | m + 1, f =>
    OrderedField.add
      (finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_congr {m : Nat} {f g : Fin m → K} (h : ∀ i, f i = g i) :
    finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_zero (m : Nat) : finSum m (fun _ => (OrderedField.zero : K)) = OrderedField.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, add_zero]

theorem finSum_add {m : Nat} (f g : Fin m → K) :
    finSum m (fun i => OrderedField.add (f i) (g i)) =
      OrderedField.add (finSum m f) (finSum m g) := by
  induction m with
  | zero => simp only [finSum, add_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    rw [OrderedField.add_assoc,
        ← OrderedField.add_assoc (finSum m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        OrderedField.add_comm (finSum m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨m, Nat.lt_succ_self m⟩),
        OrderedField.add_assoc (f ⟨m, Nat.lt_succ_self m⟩),
        ← OrderedField.add_assoc (finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))]

theorem finSum_neg {m : Nat} (f : Fin m → K) :
    finSum m (fun i => OrderedField.neg (f i)) = OrderedField.neg (finSum m f) := by
  induction m with
  | zero => simp only [finSum, neg_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, neg_add]

theorem finSum_sub {m : Nat} (f g : Fin m → K) :
    finSum m (fun i => sub (f i) (g i)) = sub (finSum m f) (finSum m g) := by
  unfold sub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {m : Nat} (c : K) (f : Fin m → K) :
    finSum m (fun i => OrderedField.mul c (f i)) = OrderedField.mul c (finSum m f) := by
  induction m with
  | zero => simp only [finSum, mul_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, OrderedField.left_distrib]

theorem finSum_mul_right {m : Nat} (f : Fin m → K) (c : K) :
    finSum m (fun i => OrderedField.mul (f i) c) = OrderedField.mul (finSum m f) c := by
  induction m with
  | zero => simp only [finSum, zero_mul]
  | succ m ih =>
    simp only [finSum]
    rw [ih, right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_single {m : Nat} (k : Fin m) (c : K) :
    finSum m (fun i => if i = k then c else OrderedField.zero) = c := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with
    | inl hlt =>
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro heq
        have : m = k.val := congrArg Fin.val heq
        omega
      simp only [hne, ↓reduceIte, add_zero]
      have hcongr :
          finSum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then c else OrderedField.zero) =
          finSum m (fun i => if i = ⟨k.val, hlt⟩ then c else OrderedField.zero) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = k.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k := Fin.ext hi
          have h2 : i = ⟨k.val, hlt⟩ := Fin.ext hi
          simp only [h2, ↓reduceIte]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := fun heq => hi (congrArg Fin.val heq)
          have h2 : i ≠ ⟨k.val, hlt⟩ := fun heq => hi (congrArg Fin.val heq)
          simp only [h1, h2, ↓reduceIte]
      rw [hcongr, ih ⟨k.val, hlt⟩]
    | inr heq =>
      have hk : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext heq.symm
      simp only [hk, ↓reduceIte]
      have hzero :
          finSum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then c else OrderedField.zero) =
          OrderedField.zero := by
        rw [finSum_congr (g := fun _ => OrderedField.zero)]
        · exact finSum_zero m
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := by
            intro h
            have : i.val = k.val := congrArg Fin.val h
            omega
          simp only [hne, ↓reduceIte]
      rw [hzero, OrderedField.zero_add]

theorem finSum_nonneg {m : Nat} {f : Fin m → K}
    (h : ∀ i, OrderedField.le OrderedField.zero (f i)) :
    OrderedField.le OrderedField.zero (finSum m f) := by
  induction m with
  | zero => exact OrderedField.le_refl OrderedField.zero
  | succ m ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_eq_zero_of_nonneg {m : Nat} {f : Fin m → K}
    (h : ∀ i, OrderedField.le OrderedField.zero (f i))
    (hsum : finSum m f = OrderedField.zero) :
    ∀ i, f i = OrderedField.zero := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum] at hsum
    have hpre := finSum_nonneg (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := h ⟨m, Nat.lt_succ_self m⟩
    have ⟨hsum_m, hlast0⟩ := add_eq_zero_of_nonneg hpre hlast hsum
    have ih' := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hsum_m
    intro i
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hlt => exact ih' ⟨i.val, hlt⟩
    | inr heq =>
      have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
      rw [this]
      exact hlast0

theorem finSum_sq_eq_zero_iff {m : Nat} (f : Fin m → K) :
    finSum m (fun i => OrderedField.mul (f i) (f i)) = OrderedField.zero ↔
      ∀ i, f i = OrderedField.zero := by
  constructor
  · intro h i
    have hsq := finSum_eq_zero_of_nonneg (fun j => sq_nonneg (f j)) h i
    exact (sq_eq_zero_iff (f i)).mp hsq
  · intro h
    rw [finSum_congr (g := fun _ => OrderedField.zero)]
    · exact finSum_zero m
    · intro i
      rw [h i, mul_zero]

/-! ### Reindexing `finSum` by Any Bijection on `Fin m` -/

private theorem finSum_update {m : Nat} (f : Fin m → K) (p : Fin m) (v : K) :
    OrderedField.add (finSum m (fun i => if i = p then v else f i)) (f p) =
      OrderedField.add (finSum m f) v := by
  induction m with
  | zero => exact Fin.elim0 p
  | succ m ih =>
    simp only [finSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p.isLt) with
    | inl hlt =>
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := by
        intro h; have h' : m = p.val := congrArg Fin.val h; omega
      simp only [hne, ↓reduceIte]
      have hcongr :
          finSum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = p then v
            else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum m (fun i => if i = ⟨p.val, hlt⟩ then v
            else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = p.val
        · have h2 : i = ⟨p.val, hlt⟩ := Fin.ext hi
          have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = p := Fin.ext hi
          rw [ite_pos h1, ite_pos h2]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ p := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨p.val, hlt⟩ := fun h => hi (congrArg Fin.val h)
          simp only [h1, h2, ↓reduceIte]
      rw [hcongr]
      rw [OrderedField.add_assoc,
          OrderedField.add_comm (f ⟨m, Nat.lt_succ_self m⟩) (f p),
          ← OrderedField.add_assoc]
      have ih' := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨p.val, hlt⟩
      have hfp : f ⟨p.val, Nat.lt_succ_of_lt hlt⟩ = f p := rfl
      rw [hfp] at ih'
      rw [ih', OrderedField.add_assoc, OrderedField.add_comm v (f ⟨m, Nat.lt_succ_self m⟩),
          ← OrderedField.add_assoc]
    | inr heq =>
      have hp : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = p := Fin.ext heq.symm
      simp only [hp, ↓reduceIte]
      have hcongr :
          finSum m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = p then v
            else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ p := by
          intro h; have h' : i.val = p.val := congrArg Fin.val h; omega
        simp only [hne, ↓reduceIte]
      rw [hcongr, ← hp, OrderedField.add_assoc, OrderedField.add_comm v, ← OrderedField.add_assoc]

private def swapLast {m : Nat} (p : Fin (m + 1)) (i : Fin (m + 1)) : Fin (m + 1) :=
  if i = p then ⟨m, Nat.lt_succ_self m⟩
  else if i = ⟨m, Nat.lt_succ_self m⟩ then p
  else i

private theorem swapLast_invol {m : Nat} (p i : Fin (m + 1)) :
    swapLast p (swapLast p i) = i := by
  unfold swapLast
  by_cases h1 : i = p
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = p
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = ⟨m, Nat.lt_succ_self m⟩
    · simp only [h2, ↓reduceIte]
    · simp only [h2, h1, ↓reduceIte]

private theorem finSum_swapLast {m : Nat} (p : Fin (m + 1)) (g : Fin (m + 1) → K) :
    finSum (m + 1) (fun i => g (swapLast p i)) = finSum (m + 1) g := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p.isLt) with
  | inr heq =>
    have hp : p = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
    apply finSum_congr
    intro i
    unfold swapLast
    rw [hp]
    by_cases h : i = ⟨m, Nat.lt_succ_self m⟩
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  | inl hlt =>
    simp only [finSum]
    have hlast : swapLast p ⟨m, Nat.lt_succ_self m⟩ = p := by
      unfold swapLast
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ p := by
        intro h; have h' : m = p.val := congrArg Fin.val h; omega
      simp only [hne, ↓reduceIte]
    rw [hlast]
    have hcongr :
        finSum m (fun i => g (swapLast p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        finSum m (fun i => if i = ⟨p.val, hlt⟩ then g ⟨m, Nat.lt_succ_self m⟩
          else g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      apply finSum_congr
      intro i
      unfold swapLast
      have hne_m : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
        intro h; have h' : i.val = m := congrArg Fin.val h; omega
      by_cases hi : i.val = p.val
      · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = p := Fin.ext hi
        have h2 : i = ⟨p.val, hlt⟩ := Fin.ext hi
        rw [ite_pos h1, ite_pos h2]
      · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ p := fun h => hi (congrArg Fin.val h)
        have h2 : i ≠ ⟨p.val, hlt⟩ := fun h => hi (congrArg Fin.val h)
        simp only [h1, h2, hne_m, ↓reduceIte]
    rw [hcongr]
    exact finSum_update (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨p.val, hlt⟩ (g ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_bij {m : Nat} (σ τ : Fin m → Fin m)
    (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i) (f : Fin m → K) :
    finSum m (fun i => f (σ i)) = finSum m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let p : Fin (m + 1) := τ last
    have hstep := finSum_swapLast p (fun i => f (σ i))
    rw [← hstep]
    let σ' : Fin (m + 1) → Fin (m + 1) := fun i => σ (swapLast p i)
    let τ' : Fin (m + 1) → Fin (m + 1) := fun i => swapLast p (τ i)
    have hσ'last : σ' last = last := by
      change σ (swapLast (τ last) last) = last
      unfold swapLast
      by_cases h : last = τ last
      · rw [ite_pos h]
        exact (congrArg σ h).trans (h1 last)
      · rw [ite_neg h, ite_pos rfl, h1]
    have hτ'last : τ' last = last := by
      change swapLast (τ last) (τ last) = last
      unfold swapLast
      rw [ite_pos rfl]
    have h1' : ∀ i, σ' (τ' i) = i := fun i => by
      change σ (swapLast p (swapLast p (τ i))) = i
      rw [swapLast_invol, h1]
    have h2' : ∀ i, τ' (σ' i) = i := fun i => by
      change swapLast p (τ (σ (swapLast p i))) = i
      rw [h2, swapLast_invol]
    have hlt_σ' : ∀ i : Fin m, (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < m := by
      intro i
      have hne : σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro heq
        have := congrArg τ' heq
        rw [h2', hτ'last] at this
        have : i.val = m := congrArg Fin.val this
        omega
      have hle := Nat.le_of_lt_succ (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      cases Nat.lt_or_eq_of_le hle with
      | inl h => exact h
      | inr h => exact False.elim (hne (Fin.ext h))
    have hlt_τ' : ∀ i : Fin m, (τ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < m := by
      intro i
      have hne : τ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
        intro heq
        have := congrArg σ' heq
        rw [h1', hσ'last] at this
        have : i.val = m := congrArg Fin.val this
        omega
      have hle := Nat.le_of_lt_succ (τ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
      cases Nat.lt_or_eq_of_le hle with
      | inl h => exact h
      | inr h => exact False.elim (hne (Fin.ext h))
    let σm : Fin m → Fin m := fun i => ⟨(σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_σ' i⟩
    let τm : Fin m → Fin m := fun i => ⟨(τ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_τ' i⟩
    have hm1 : ∀ i, σm (τm i) = i := fun i => by
      apply Fin.ext
      change (σ' (τ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val = i.val
      exact congrArg Fin.val (h1' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hm2 : ∀ i, τm (σm i) = i := fun i => by
      apply Fin.ext
      change (τ' (σ' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val = i.val
      exact congrArg Fin.val (h2' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [finSum]
    have hlast_eq : f (σ (swapLast p ⟨m, Nat.lt_succ_self m⟩)) = f ⟨m, Nat.lt_succ_self m⟩ :=
      congrArg f hσ'last
    rw [hlast_eq]
    have hpre :
        finSum m (fun i => f (σ (swapLast p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) =
        finSum m (fun i => f ⟨(σm i).val, Nat.lt_succ_of_lt (σm i).isLt⟩) :=
      finSum_congr (fun _ => rfl)
    rw [hpre, ih σm τm hm1 hm2 (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-! ### Cauchy-Schwarz Inequality over Any Ordered Field -/

theorem cauchy_schwarz {m : Nat} (u v : Fin m → K) :
    OrderedField.le
      (OrderedField.mul (finSum m (fun i => OrderedField.mul (u i) (v i)))
                        (finSum m (fun i => OrderedField.mul (u i) (v i))))
      (OrderedField.mul (finSum m (fun i => OrderedField.mul (u i) (u i)))
                        (finSum m (fun i => OrderedField.mul (v i) (v i)))) := by
  let S := finSum m (fun i => finSum m (fun j =>
    let d := sub (OrderedField.mul (u i) (v j)) (OrderedField.mul (u j) (v i))
    OrderedField.mul d d))
  have hS_nonneg : OrderedField.le OrderedField.zero S :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  let A := finSum m (fun i => OrderedField.mul (u i) (u i))
  let B := finSum m (fun i => OrderedField.mul (v i) (v i))
  let C := finSum m (fun i => OrderedField.mul (u i) (v i))
  have hS_eq : S = sub (OrderedField.add (OrderedField.mul A B) (OrderedField.mul A B))
                       (OrderedField.add (OrderedField.mul C C) (OrderedField.mul C C)) := by
    have hexpand : ∀ i j,
        OrderedField.mul
          (sub (OrderedField.mul (u i) (v j)) (OrderedField.mul (u j) (v i)))
          (sub (OrderedField.mul (u i) (v j)) (OrderedField.mul (u j) (v i))) =
        sub (OrderedField.add
              (OrderedField.mul (OrderedField.mul (u i) (u i)) (OrderedField.mul (v j) (v j)))
              (OrderedField.mul (OrderedField.mul (u j) (u j)) (OrderedField.mul (v i) (v i))))
            (OrderedField.add
              (OrderedField.mul (OrderedField.mul (u i) (v i)) (OrderedField.mul (u j) (v j)))
              (OrderedField.mul (OrderedField.mul (u i) (v i)) (OrderedField.mul (u j) (v j)))) := by
      intro i j
      rw [sub_mul, mul_sub, mul_sub]
      have t1 : OrderedField.mul (OrderedField.mul (u i) (v j)) (OrderedField.mul (u i) (v j)) =
                OrderedField.mul (OrderedField.mul (u i) (u i)) (OrderedField.mul (v j) (v j)) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (v j) (u i),
            OrderedField.mul_comm (v j) (u i), OrderedField.mul_assoc (u i) (v j),
            ← OrderedField.mul_assoc]
      have t2 : OrderedField.mul (OrderedField.mul (u j) (v i)) (OrderedField.mul (u j) (v i)) =
                OrderedField.mul (OrderedField.mul (u j) (u j)) (OrderedField.mul (v i) (v i)) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (v i) (u j),
            OrderedField.mul_comm (v i) (u j), OrderedField.mul_assoc (u j) (v i),
            ← OrderedField.mul_assoc]
      have t3 : OrderedField.mul (OrderedField.mul (u i) (v j)) (OrderedField.mul (u j) (v i)) =
                OrderedField.mul (OrderedField.mul (u i) (v i)) (OrderedField.mul (u j) (v j)) := by
        rw [OrderedField.mul_assoc, OrderedField.mul_comm (u j) (v i),
            ← OrderedField.mul_assoc (v j) (v i), OrderedField.mul_comm (v j) (v i),
            OrderedField.mul_assoc (v i) (v j), OrderedField.mul_comm (v j) (u j),
            ← OrderedField.mul_assoc]
      have t4 : OrderedField.mul (OrderedField.mul (u j) (v i)) (OrderedField.mul (u i) (v j)) =
                OrderedField.mul (OrderedField.mul (u i) (v i)) (OrderedField.mul (u j) (v j)) := by
        rw [OrderedField.mul_comm, t3]
      rw [t1, t2, t3, t4]
      generalize OrderedField.mul (OrderedField.mul (u i) (u i)) (OrderedField.mul (v j) (v j)) = x1
      generalize OrderedField.mul (OrderedField.mul (u j) (u j)) (OrderedField.mul (v i) (v i)) = x2
      generalize OrderedField.mul (OrderedField.mul (u i) (v i)) (OrderedField.mul (u j) (v j)) = x3
      unfold sub
      rw [neg_add, neg_add, neg_neg, OrderedField.add_assoc x1,
          ← OrderedField.add_assoc (OrderedField.neg x3) (OrderedField.neg x3) x2,
          OrderedField.add_comm (OrderedField.add (OrderedField.neg x3) (OrderedField.neg x3)) x2,
          ← OrderedField.add_assoc x1]
    change finSum m (fun i => finSum m (fun j => _)) = _
    rw [finSum_congr (fun i => finSum_congr (fun j => hexpand i j))]
    rw [finSum_congr (fun i => finSum_sub _ _), finSum_sub]
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
    rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
    have h1 : finSum m (fun i => finSum m (fun j =>
        OrderedField.mul (OrderedField.mul (u i) (u i)) (OrderedField.mul (v j) (v j)))) =
        OrderedField.mul A B := by
      rw [finSum_congr (fun i => finSum_mul_left (OrderedField.mul (u i) (u i)) (fun j => OrderedField.mul (v j) (v j)))]
      exact finSum_mul_right (fun i => OrderedField.mul (u i) (u i)) B
    have h2 : finSum m (fun i => finSum m (fun j =>
        OrderedField.mul (OrderedField.mul (u j) (u j)) (OrderedField.mul (v i) (v i)))) =
        OrderedField.mul A B := by
      rw [finSum_comm]
      exact h1
    have h3 : finSum m (fun i => finSum m (fun j =>
        OrderedField.mul (OrderedField.mul (u i) (v i)) (OrderedField.mul (u j) (v j)))) =
        OrderedField.mul C C := by
      rw [finSum_congr (fun i => finSum_mul_left (OrderedField.mul (u i) (v i)) (fun j => OrderedField.mul (u j) (v j)))]
      exact finSum_mul_right (fun i => OrderedField.mul (u i) (v i)) C
    rw [h1, h2, h3]
  rw [hS_eq] at hS_nonneg
  have h2le : OrderedField.le (OrderedField.add (OrderedField.mul C C) (OrderedField.mul C C))
                              (OrderedField.add (OrderedField.mul A B) (OrderedField.mul A B)) :=
    le_of_sub_nonneg hS_nonneg
  have h2sub : OrderedField.le OrderedField.zero
      (OrderedField.mul (OrderedField.add (OrderedField.one : K) OrderedField.one)
                        (sub (OrderedField.mul A B) (OrderedField.mul C C))) := by
    rw [right_distrib, OrderedField.one_mul]
    have hsub := sub_nonneg_of_le h2le
    unfold sub at hsub ⊢
    rw [neg_add, OrderedField.add_assoc (OrderedField.mul A B),
        ← OrderedField.add_assoc (OrderedField.mul A B) (OrderedField.neg (OrderedField.mul C C)),
        OrderedField.add_comm (OrderedField.mul A B) (OrderedField.neg (OrderedField.mul C C)),
        OrderedField.add_assoc (OrderedField.neg (OrderedField.mul C C)),
        ← OrderedField.add_assoc (OrderedField.mul A B)] at hsub
    exact hsub
  have h2nn : OrderedField.le (OrderedField.zero : K) (OrderedField.add OrderedField.one OrderedField.one) :=
    add_nonneg zero_le_one zero_le_one
  have hinv := inv_nonneg h2nn (two_ne_zero (K := K))
  have hm := OrderedField.mul_nonneg _ _ hinv h2sub
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv _),
      OrderedField.mul_inv_cancel _ (two_ne_zero (K := K)), OrderedField.one_mul] at hm
  exact le_of_sub_nonneg hm

end FieldLemmas

/-! ## Section 2: The n-Cyclic Refined Neutrosophic Ring and Universal Decomposition -/

section ModularFin

def addMod {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def subMod {n : Nat} (k i : Fin n) : Fin n :=
  ⟨(k.val + n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩

def negMod {n : Nat} (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem addMod_comm {n : Nat} (i j : Fin n) : addMod i j = addMod j i := by
  apply Fin.ext
  simp only [addMod, Nat.add_comm]

theorem addMod_assoc {n : Nat} (i j k : Fin n) : addMod (addMod i j) k = addMod i (addMod j k) := by
  apply Fin.ext
  simp only [addMod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

theorem subMod_subMod {n : Nat} (k i : Fin n) : subMod k (subMod k i) = i := by
  apply Fin.ext
  simp only [subMod]
  have hi := i.isLt
  have hk := k.isLt
  have h1 : (k.val + n - i.val) % n < n := Nat.mod_lt _ (by omega)
  have h2 : (k.val + n - (k.val + n - i.val) % n) % n = i.val := by
    by_cases hki : i.val ≤ k.val
    · have hmod : (k.val + n - i.val) % n = k.val - i.val := by
        have : k.val + n - i.val = (k.val - i.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : k.val + n - (k.val - i.val) = i.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hmod : (k.val + n - i.val) % n = k.val + n - i.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have : k.val + n - (k.val + n - i.val) = i.val := by omega
      rw [this, Nat.mod_eq_of_lt hi]
  exact h2

theorem addMod_subMod {n : Nat} (k i : Fin n) : addMod i (subMod k i) = k := by
  apply Fin.ext
  simp only [addMod, subMod]
  have hi := i.isLt
  have hk := k.isLt
  rw [Nat.add_mod_mod]
  have : i.val + (k.val + n - i.val) = k.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem subMod_addMod {n : Nat} (i j : Fin n) : subMod (addMod i j) i = j := by
  apply Fin.ext
  simp only [subMod, addMod]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hsum : i.val + j.val < n
  · rw [Nat.mod_eq_of_lt hsum]
    have : i.val + j.val + n - i.val = j.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (i.val + j.val) % n = i.val + j.val - n := by
      have h1 : i.val + j.val = (i.val + j.val - n) + n := by omega
      calc (i.val + j.val) % n = ((i.val + j.val - n) + n) % n := congrArg (· % n) h1
        _ = (i.val + j.val - n) % n := Nat.add_mod_right _ n
        _ = i.val + j.val - n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : i.val + j.val - n + n - i.val = j.val := by omega
    rw [this, Nat.mod_eq_of_lt hj]

theorem subMod_eq_iff {n : Nat} (k i j : Fin n) : subMod k i = j ↔ addMod i j = k := by
  constructor
  · intro h; rw [← h, addMod_subMod]
  · intro h; rw [← h, subMod_addMod]

theorem subMod_subMod_shift {n : Nat} (k i j : Fin n) :
    subMod (subMod k i) j = subMod k (addMod i j) := by
  rw [subMod_eq_iff]
  symm
  rw [subMod_eq_iff, ← addMod_assoc]
  exact addMod_subMod k (addMod i j)

theorem negMod_invol {n : Nat} (i : Fin n) : negMod (negMod i) = i := by
  apply Fin.ext
  simp only [negMod]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp only [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero]
  · have hmod : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : n - (n - i.val) = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

theorem subMod_zero_eq_negMod {n : Nat} (hn : 0 < n) (i : Fin n) :
    subMod ⟨0, hn⟩ i = negMod i := by
  apply Fin.ext
  simp only [subMod, negMod, Nat.zero_add]

theorem negMod_subMod {n : Nat} (k i : Fin n) :
    negMod (subMod k i) = subMod (negMod k) (negMod i) := by
  apply Fin.ext
  simp only [negMod, subMod]
  have hi := i.isLt
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · simp only [h0, Nat.zero_add, Nat.sub_zero, Nat.mod_self]
  · have hk_mod : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
    rw [hk_mod]
    by_cases hi0 : i.val = 0
    · simp only [hi0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk,
                 Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - k.val < n)]
    · have hi_mod : (n - i.val) % n = n - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hi_mod]
      by_cases hki : i.val ≤ k.val
      · have hm1 : (k.val + n - i.val) % n = k.val - i.val := by
          have : k.val + n - i.val = (k.val - i.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1]
        by_cases heq : i.val = k.val
        · simp only [heq, Nat.sub_self, Nat.sub_zero, Nat.mod_self]
          have : n - k.val + n - (n - k.val) = n := by omega
          rw [this, Nat.mod_self]
        · have : n - k.val + n - (n - i.val) = n - (k.val - i.val) := by omega
          rw [this]
      · have hm1 : (k.val + n - i.val) % n = k.val + n - i.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hm1]
        have hlhs : n - (k.val + n - i.val) = i.val - k.val := by omega
        have hrhs : n - k.val + n - (n - i.val) = (i.val - k.val) + n := by omega
        rw [hlhs, hrhs, Nat.add_mod_right]

end ModularFin

/--
  The n-cyclic refined neutrosophic ring `K_n(I)` over an ordered field `K`.
  An element `x = ⟨a0, coeff⟩` represents `a0 + ∑_{k=1}^{n} a_k I_k`, where
  index `0 : Fin n` corresponds to the idempotent `I_n` (since `n ≡ 0 (mod n)`)
  and index `k : Fin n` (`1 ≤ k < n`) corresponds to `I_k`.
  The cyclic multiplication rule `I_i * I_j = I_{(i+j) mod n}` is exact addition in `Fin n`.
-/
structure NCRing (K : Type u) (n : Nat) where
  a0 : K
  coeff : Fin n → K

section NCRingOps

variable {K : Type u} [OrderedField K]

omit [OrderedField K] in
theorem NCRing.ext {n : Nat} {x y : NCRing K n}
    (h0 : x.a0 = y.a0) (hc : ∀ k, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y
  simp only at h0 hc
  congr
  funext k
  exact hc k

def ncZero {n : Nat} : NCRing K n :=
  ⟨OrderedField.zero, fun _ => OrderedField.zero⟩

def ncOne {n : Nat} : NCRing K n :=
  ⟨OrderedField.one, fun _ => OrderedField.zero⟩

def ncAdd {n : Nat} (x y : NCRing K n) : NCRing K n :=
  ⟨OrderedField.add x.a0 y.a0, fun k => OrderedField.add (x.coeff k) (y.coeff k)⟩

def ncNeg {n : Nat} (x : NCRing K n) : NCRing K n :=
  ⟨OrderedField.neg x.a0, fun k => OrderedField.neg (x.coeff k)⟩

def ncSub {n : Nat} (x y : NCRing K n) : NCRing K n :=
  ncAdd x (ncNeg y)

def ncMul {n : Nat} (x y : NCRing K n) : NCRing K n :=
  ⟨OrderedField.mul x.a0 y.a0, fun k =>
    OrderedField.add
      (OrderedField.add (OrderedField.mul x.a0 (y.coeff k)) (OrderedField.mul (x.coeff k) y.a0))
      (finSum n (fun i => OrderedField.mul (x.coeff i) (y.coeff (subMod k i))))⟩

def basisI {n : Nat} (k : Fin n) : NCRing K n :=
  ⟨OrderedField.zero, fun j => if j = k then OrderedField.one else OrderedField.zero⟩

theorem basisI_mul {n : Nat} (i j : Fin n) :
    ncMul (basisI i : NCRing K n) (basisI j) = basisI (addMod i j) := by
  apply NCRing.ext
  · exact mul_zero OrderedField.zero
  · intro k
    simp only [ncMul, basisI, zero_mul, mul_zero, add_zero, OrderedField.zero_add]
    have hcongr :
        finSum n (fun r => OrderedField.mul
          (if r = i then (OrderedField.one : K) else OrderedField.zero)
          (if subMod k r = j then OrderedField.one else OrderedField.zero)) =
        finSum n (fun r => if r = i then
          (if subMod k i = j then (OrderedField.one : K) else OrderedField.zero)
          else OrderedField.zero) := by
      apply finSum_congr
      intro r
      by_cases hr : r = i
      · rw [ite_pos hr, ite_pos hr, hr, OrderedField.one_mul]
      · rw [ite_neg hr, ite_neg hr, zero_mul]
    rw [hcongr, finSum_single i]
    by_cases hk : k = addMod i j
    · rw [ite_pos hk, ite_pos ((subMod_eq_iff k i j).mpr hk.symm)]
    · have hne : ¬ (subMod k i = j) := fun h => hk ((subMod_eq_iff k i j).mp h).symm
      rw [ite_neg hne, ite_neg hk]

theorem ncAdd_assoc {n : Nat} (x y z : NCRing K n) :
    ncAdd (ncAdd x y) z = ncAdd x (ncAdd y z) :=
  NCRing.ext (OrderedField.add_assoc _ _ _) (fun _ => OrderedField.add_assoc _ _ _)

theorem ncAdd_comm {n : Nat} (x y : NCRing K n) : ncAdd x y = ncAdd y x :=
  NCRing.ext (OrderedField.add_comm _ _) (fun _ => OrderedField.add_comm _ _)

theorem ncZero_add {n : Nat} (x : NCRing K n) : ncAdd ncZero x = x :=
  NCRing.ext (OrderedField.zero_add _) (fun _ => OrderedField.zero_add _)

theorem ncAdd_zero {n : Nat} (x : NCRing K n) : ncAdd x ncZero = x :=
  NCRing.ext (add_zero _) (fun _ => add_zero _)

theorem ncAdd_left_neg {n : Nat} (x : NCRing K n) : ncAdd (ncNeg x) x = ncZero :=
  NCRing.ext (OrderedField.add_left_neg _) (fun _ => OrderedField.add_left_neg _)

theorem ncAdd_right_neg {n : Nat} (x : NCRing K n) : ncAdd x (ncNeg x) = ncZero :=
  NCRing.ext (add_right_neg _) (fun _ => add_right_neg _)

theorem ncSub_self {n : Nat} (x : NCRing K n) : ncSub x x = ncZero :=
  ncAdd_right_neg x

theorem ncOne_mul {n : Nat} (x : NCRing K n) : ncMul ncOne x = x := by
  apply NCRing.ext
  · exact OrderedField.one_mul x.a0
  · intro k
    simp only [ncMul, ncOne, OrderedField.one_mul, zero_mul, add_zero]
    rw [finSum_zero, add_zero]

theorem ncMul_comm {n : Nat} (x y : NCRing K n) : ncMul x y = ncMul y x := by
  apply NCRing.ext
  · exact OrderedField.mul_comm x.a0 y.a0
  · intro k
    simp only [ncMul]
    have h1 : OrderedField.add (OrderedField.mul x.a0 (y.coeff k)) (OrderedField.mul (x.coeff k) y.a0) =
              OrderedField.add (OrderedField.mul y.a0 (x.coeff k)) (OrderedField.mul (y.coeff k) x.a0) := by
      rw [OrderedField.add_comm, OrderedField.mul_comm (x.coeff k) y.a0, OrderedField.mul_comm x.a0 (y.coeff k)]
    rw [h1]
    congr 1
    have hbij := finSum_bij (subMod k) (subMod k) (subMod_subMod k) (subMod_subMod k)
      (fun i => OrderedField.mul (y.coeff i) (x.coeff (subMod k i)))
    rw [← hbij]
    apply finSum_congr
    intro i
    rw [subMod_subMod, OrderedField.mul_comm]

theorem ncMul_one {n : Nat} (x : NCRing K n) : ncMul x ncOne = x := by
  rw [ncMul_comm, ncOne_mul]

theorem ncZero_mul {n : Nat} (x : NCRing K n) : ncMul ncZero x = ncZero := by
  apply NCRing.ext
  · exact zero_mul x.a0
  · intro k
    simp only [ncMul, ncZero, zero_mul, add_zero, finSum_zero]

theorem ncMul_zero {n : Nat} (x : NCRing K n) : ncMul x ncZero = ncZero := by
  rw [ncMul_comm, ncZero_mul]

theorem ncLeft_distrib {n : Nat} (x y z : NCRing K n) :
    ncMul x (ncAdd y z) = ncAdd (ncMul x y) (ncMul x z) := by
  apply NCRing.ext
  · exact OrderedField.left_distrib _ _ _
  · intro k
    simp only [ncMul, ncAdd]
    rw [OrderedField.left_distrib x.a0, OrderedField.left_distrib (x.coeff k)]
    have hsum :
        finSum n (fun i => OrderedField.mul (x.coeff i) (OrderedField.add (y.coeff (subMod k i)) (z.coeff (subMod k i)))) =
        OrderedField.add
          (finSum n (fun i => OrderedField.mul (x.coeff i) (y.coeff (subMod k i))))
          (finSum n (fun i => OrderedField.mul (x.coeff i) (z.coeff (subMod k i)))) := by
      rw [← finSum_add]
      exact finSum_congr (fun i => OrderedField.left_distrib _ _ _)
    rw [hsum]
    generalize OrderedField.mul x.a0 (y.coeff k) = a1
    generalize OrderedField.mul x.a0 (z.coeff k) = a2
    generalize OrderedField.mul (x.coeff k) y.a0 = b1
    generalize OrderedField.mul (x.coeff k) z.a0 = b2
    generalize finSum n (fun i => OrderedField.mul (x.coeff i) (y.coeff (subMod k i))) = c1
    generalize finSum n (fun i => OrderedField.mul (x.coeff i) (z.coeff (subMod k i))) = c2
    rw [OrderedField.add_assoc a1 a2, ← OrderedField.add_assoc a2 b1 b2,
        OrderedField.add_comm a2 b1, OrderedField.add_assoc b1 a2 b2,
        ← OrderedField.add_assoc a1 b1,
        OrderedField.add_assoc (OrderedField.add a1 b1),
        ← OrderedField.add_assoc (OrderedField.add a2 b2) c1 c2,
        OrderedField.add_comm (OrderedField.add a2 b2) c1,
        OrderedField.add_assoc c1 (OrderedField.add a2 b2) c2,
        ← OrderedField.add_assoc (OrderedField.add a1 b1) c1]

theorem ncRight_distrib {n : Nat} (x y z : NCRing K n) :
    ncMul (ncAdd x y) z = ncAdd (ncMul x z) (ncMul y z) := by
  rw [ncMul_comm, ncLeft_distrib, ncMul_comm z x, ncMul_comm z y]

theorem ncMul_neg {n : Nat} (x y : NCRing K n) :
    ncMul x (ncNeg y) = ncNeg (ncMul x y) := by
  apply NCRing.ext
  · exact mul_neg _ _
  · intro k
    simp only [ncMul, ncNeg, mul_neg, finSum_neg, neg_add]

theorem ncNeg_mul {n : Nat} (x y : NCRing K n) :
    ncMul (ncNeg x) y = ncNeg (ncMul x y) := by
  rw [ncMul_comm, ncMul_neg, ncMul_comm]

theorem ncNeg_mul_neg {n : Nat} (x y : NCRing K n) :
    ncMul (ncNeg x) (ncNeg y) = ncMul x y := by
  rw [ncNeg_mul, ncMul_neg]
  apply NCRing.ext
  · simp only [ncNeg, neg_neg]
  · intro k; simp only [ncNeg, neg_neg]

/-! ### Universal Ring Decomposition `K_n(I) ≃ K × K[C_n]` -/

/-- The cyclic group ring `K[C_n]` represented as functions `Fin n → K` with cyclic convolution. -/
abbrev GroupRingCn (K : Type u) (n : Nat) := Fin n → K

def grAdd {n : Nat} (f g : GroupRingCn K n) : GroupRingCn K n :=
  fun k => OrderedField.add (f k) (g k)

def grMul {n : Nat} (f g : GroupRingCn K n) : GroupRingCn K n :=
  fun k => finSum n (fun i => OrderedField.mul (f i) (g (subMod k i)))

def grOne {n : Nat} (hn : 0 < n) : GroupRingCn K n :=
  fun k => if k = ⟨0, hn⟩ then OrderedField.one else OrderedField.zero

theorem grMul_assoc {n : Nat} (f g h : GroupRingCn K n) :
    grMul (grMul f g) h = grMul f (grMul g h) := by
  funext k
  simp only [grMul]
  have hlhs :
      finSum n (fun i => OrderedField.mul
        (finSum n (fun j => OrderedField.mul (f j) (g (subMod i j))))
        (h (subMod k i))) =
      finSum n (fun j => finSum n (fun i =>
        OrderedField.mul (f j) (OrderedField.mul (g (subMod i j)) (h (subMod k i))))) := by
    rw [finSum_congr (fun i => (finSum_mul_right _ _).symm), finSum_comm]
    apply finSum_congr
    intro j
    apply finSum_congr
    intro i
    exact OrderedField.mul_assoc _ _ _
  have hrhs :
      finSum n (fun j => OrderedField.mul (f j)
        (finSum n (fun r => OrderedField.mul (g r) (h (subMod (subMod k j) r))))) =
      finSum n (fun j => finSum n (fun r =>
        OrderedField.mul (f j) (OrderedField.mul (g r) (h (subMod (subMod k j) r))))) :=
    finSum_congr (fun j => (finSum_mul_left _ _).symm)
  rw [hlhs, hrhs]
  apply finSum_congr
  intro j
  have hbij := finSum_bij (fun r => addMod j r) (fun i => subMod i j)
    (fun i => addMod_subMod i j) (fun r => subMod_addMod j r)
    (fun i => OrderedField.mul (f j) (OrderedField.mul (g (subMod i j)) (h (subMod k i))))
  rw [← hbij]
  apply finSum_congr
  intro r
  rw [subMod_addMod, subMod_subMod_shift]

/-- Explicit ring isomorphism `Φ : K_n(I) → K × K[C_n]`. -/
def phi {n : Nat} (x : NCRing K n) : K × GroupRingCn K n :=
  (x.a0, fun k => if k.val = 0 then OrderedField.add x.a0 (x.coeff k) else x.coeff k)

/-- Explicit inverse `Ψ : K × K[C_n] → K_n(I)`. -/
def psi {n : Nat} (p : K × GroupRingCn K n) : NCRing K n :=
  ⟨p.1, fun k => if k.val = 0 then sub (p.2 k) p.1 else p.2 k⟩

theorem psi_phi {n : Nat} (x : NCRing K n) : psi (phi x) = x := by
  apply NCRing.ext
  · rfl
  · intro k
    simp only [psi, phi]
    by_cases h0 : k.val = 0
    · rw [ite_pos h0, ite_pos h0, OrderedField.add_comm, add_sub_cancel]
    · rw [ite_neg h0, ite_neg h0]

theorem phi_psi {n : Nat} (p : K × GroupRingCn K n) : phi (psi p) = p := by
  cases p with
  | mk a c =>
    simp only [phi, psi]
    congr 1
    funext k
    by_cases h0 : k.val = 0
    · rw [ite_pos h0, ite_pos h0, OrderedField.add_comm, sub_add_cancel]
    · rw [ite_neg h0, ite_neg h0]

theorem phi_add {n : Nat} (x y : NCRing K n) :
    phi (ncAdd x y) = (OrderedField.add (phi x).1 (phi y).1, grAdd (phi x).2 (phi y).2) := by
  simp only [phi, ncAdd]
  congr 1
  funext k
  dsimp only [grAdd]
  by_cases h0 : k.val = 0
  · rw [ite_pos h0, ite_pos h0, ite_pos h0]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc y.a0,
        OrderedField.add_comm y.a0 (x.coeff k), OrderedField.add_assoc (x.coeff k),
        ← OrderedField.add_assoc]
  · rw [ite_neg h0, ite_neg h0, ite_neg h0]

theorem phi_one {n : Nat} (hn : 0 < n) :
    phi (ncOne : NCRing K n) = (OrderedField.one, grOne hn) := by
  simp only [phi, ncOne]
  congr 1
  funext k
  unfold grOne
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0, hn⟩ := Fin.ext h0
    rw [ite_pos h0, ite_pos hk, add_zero]
  · have hk : k ≠ ⟨0, hn⟩ := fun h => h0 (congrArg Fin.val h)
    rw [ite_neg h0, ite_neg hk]

theorem phi_mul {n : Nat} (hn : 0 < n) (x y : NCRing K n) :
    phi (ncMul x y) = (OrderedField.mul (phi x).1 (phi y).1, grMul (phi x).2 (phi y).2) := by
  simp only [phi, ncMul]
  congr 1
  funext k
  unfold grMul
  have hphi_split : ∀ (z : NCRing K n) (i : Fin n),
      (if i.val = 0 then OrderedField.add z.a0 (z.coeff i) else z.coeff i) =
      OrderedField.add (if i = ⟨0, hn⟩ then z.a0 else OrderedField.zero) (z.coeff i) := by
    intro z i
    by_cases h0 : i.val = 0
    · rw [ite_pos h0, ite_pos (Fin.ext h0)]
    · rw [ite_neg h0, ite_neg (fun h => h0 (congrArg Fin.val h)), OrderedField.zero_add]
  have hrhs_expand :
      finSum n (fun i => OrderedField.mul
        (if i.val = 0 then OrderedField.add x.a0 (x.coeff i) else x.coeff i)
        (if (subMod k i).val = 0 then OrderedField.add y.a0 (y.coeff (subMod k i)) else y.coeff (subMod k i))) =
      OrderedField.add
        (OrderedField.add
          (if k = ⟨0, hn⟩ then OrderedField.mul x.a0 y.a0 else OrderedField.zero)
          (OrderedField.add (OrderedField.mul x.a0 (y.coeff k)) (OrderedField.mul (x.coeff k) y.a0)))
        (finSum n (fun i => OrderedField.mul (x.coeff i) (y.coeff (subMod k i)))) := by
    rw [finSum_congr (fun i => by
      rw [hphi_split x i, hphi_split y (subMod k i), right_distrib,
          OrderedField.left_distrib, OrderedField.left_distrib])]
    rw [finSum_add, finSum_add, finSum_add]
    have hA : finSum n (fun i => OrderedField.mul
        (if i = ⟨0, hn⟩ then x.a0 else OrderedField.zero)
        (if subMod k i = ⟨0, hn⟩ then y.a0 else OrderedField.zero)) =
        (if k = ⟨0, hn⟩ then OrderedField.mul x.a0 y.a0 else OrderedField.zero) := by
      have hc : finSum n (fun i => OrderedField.mul
          (if i = ⟨0, hn⟩ then x.a0 else OrderedField.zero)
          (if subMod k i = ⟨0, hn⟩ then y.a0 else OrderedField.zero)) =
          finSum n (fun i => if i = ⟨0, hn⟩ then
            (if subMod k ⟨0, hn⟩ = ⟨0, hn⟩ then OrderedField.mul x.a0 y.a0 else OrderedField.zero)
            else OrderedField.zero) := by
        apply finSum_congr
        intro i
        by_cases hi : i = ⟨0, hn⟩
        · rw [ite_pos hi, ite_pos hi, hi]
          by_cases hs : subMod k ⟨0, hn⟩ = ⟨0, hn⟩
          · rw [ite_pos hs, ite_pos hs]
          · rw [ite_neg hs, ite_neg hs, mul_zero]
        · rw [ite_neg hi, ite_neg hi, zero_mul]
      rw [hc, finSum_single ⟨0, hn⟩]
      have hsub0 : subMod k ⟨0, hn⟩ = k := by
        apply Fin.ext; simp only [subMod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rw [hsub0]
    have hB : finSum n (fun i => OrderedField.mul
        (if i = ⟨0, hn⟩ then x.a0 else OrderedField.zero)
        (y.coeff (subMod k i))) = OrderedField.mul x.a0 (y.coeff k) := by
      have hc : finSum n (fun i => OrderedField.mul
          (if i = ⟨0, hn⟩ then x.a0 else OrderedField.zero)
          (y.coeff (subMod k i))) =
          finSum n (fun i => if i = ⟨0, hn⟩ then OrderedField.mul x.a0 (y.coeff (subMod k ⟨0, hn⟩))
            else OrderedField.zero) := by
        apply finSum_congr
        intro i
        by_cases hi : i = ⟨0, hn⟩
        · rw [ite_pos hi, ite_pos hi, hi]
        · rw [ite_neg hi, ite_neg hi, zero_mul]
      rw [hc, finSum_single ⟨0, hn⟩]
      have hsub0 : subMod k ⟨0, hn⟩ = k := by
        apply Fin.ext; simp only [subMod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rw [hsub0]
    have hC : finSum n (fun i => OrderedField.mul (x.coeff i)
        (if subMod k i = ⟨0, hn⟩ then y.a0 else OrderedField.zero)) =
        OrderedField.mul (x.coeff k) y.a0 := by
      have hc : finSum n (fun i => OrderedField.mul (x.coeff i)
          (if subMod k i = ⟨0, hn⟩ then y.a0 else OrderedField.zero)) =
          finSum n (fun i => if i = k then OrderedField.mul (x.coeff k) y.a0 else OrderedField.zero) := by
        apply finSum_congr
        intro i
        have heq : subMod k i = ⟨0, hn⟩ ↔ i = k := by
          rw [subMod_eq_iff]
          constructor
          · intro h
            have h' : addMod i ⟨0, hn⟩ = i := by
              apply Fin.ext; simp only [addMod, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
            rw [h'] at h; exact h
          · intro h
            rw [h]; apply Fin.ext; simp only [addMod, Nat.add_zero, Nat.mod_eq_of_lt k.isLt]
        by_cases hi : i = k
        · rw [ite_pos (heq.mpr hi), ite_pos hi, hi]
        · rw [ite_neg (fun hs => hi (heq.mp hs)), ite_neg hi, mul_zero]
      rw [hc, finSum_single k]
    rw [hA, hB, hC]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.mul x.a0 (y.coeff k)),
        ← OrderedField.add_assoc]
  rw [hrhs_expand]
  by_cases h0 : k.val = 0
  · have hk : k = ⟨0, hn⟩ := Fin.ext h0
    rw [ite_pos h0, ite_pos hk, ← OrderedField.add_assoc]
  · have hk : k ≠ ⟨0, hn⟩ := fun h => h0 (congrArg Fin.val h)
    rw [ite_neg h0, ite_neg hk, OrderedField.zero_add]

theorem ncMul_assoc {n : Nat} (hn : 0 < n) (x y z : NCRing K n) :
    ncMul (ncMul x y) z = ncMul x (ncMul y z) := by
  have h : phi (ncMul (ncMul x y) z) = phi (ncMul x (ncMul y z)) := by
    rw [phi_mul hn, phi_mul hn, phi_mul hn, phi_mul hn]
    congr 1
    · exact OrderedField.mul_assoc _ _ _
    · exact grMul_assoc _ _ _
  have h' := congrArg psi h
  rw [psi_phi, psi_phi] at h'
  exact h'

/-- Finite sum in `NCRing K n`. -/
def ncFinSum {n : Nat} : (m : Nat) → (Fin m → NCRing K n) → NCRing K n
  | 0, _ => ncZero
  | m + 1, f =>
    ncAdd
      (ncFinSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

theorem ncFinSum_a0 {n m : Nat} (f : Fin m → NCRing K n) :
    (ncFinSum m f).a0 = finSum m (fun i => (f i).a0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ncFinSum, ncAdd, finSum]
    rw [ih]

theorem ncFinSum_coeff {n m : Nat} (f : Fin m → NCRing K n) (k : Fin n) :
    (ncFinSum m f).coeff k = finSum m (fun i => (f i).coeff k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ncFinSum, ncAdd, finSum]
    rw [ih]

theorem ncFinSum_congr {n m : Nat} {f g : Fin m → NCRing K n} (h : ∀ i, f i = g i) :
    ncFinSum m f = ncFinSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ncFinSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem ncFinSum_zero {n : Nat} (m : Nat) :
    ncFinSum m (fun _ => (ncZero : NCRing K n)) = ncZero := by
  apply NCRing.ext
  · rw [ncFinSum_a0]; exact finSum_zero m
  · intro k; rw [ncFinSum_coeff]; exact finSum_zero m

theorem ncFinSum_add {n m : Nat} (f g : Fin m → NCRing K n) :
    ncFinSum m (fun i => ncAdd (f i) (g i)) = ncAdd (ncFinSum m f) (ncFinSum m g) := by
  apply NCRing.ext
  · simp only [ncFinSum_a0, ncAdd]; exact finSum_add _ _
  · intro k; simp only [ncFinSum_coeff, ncAdd]; exact finSum_add _ _

theorem ncFinSum_mul_left {n m : Nat} (c : NCRing K n) (f : Fin m → NCRing K n) :
    ncFinSum m (fun i => ncMul c (f i)) = ncMul c (ncFinSum m f) := by
  induction m with
  | zero => simp only [ncFinSum, ncMul_zero]
  | succ m ih =>
    simp only [ncFinSum]
    rw [ih, ← ncLeft_distrib]

end NCRingOps

/-! ## Section 3: Geometrical System of n-Cyclic Refined Neutrosophic Points -/

section GeometrySystem

variable {K : Type u} [OrderedField K]

/-- A d-dimensional n-cyclic refined neutrosophic point. -/
abbrev NCPoint (K : Type u) (n d : Nat) := Fin d → NCRing K n

def ncPtZero {n d : Nat} : NCPoint K n d := fun _ => ncZero

def ncPtAdd {n d : Nat} (P Q : NCPoint K n d) : NCPoint K n d :=
  fun r => ncAdd (P r) (Q r)

def ncPtSub {n d : Nat} (P Q : NCPoint K n d) : NCPoint K n d :=
  fun r => ncSub (P r) (Q r)

def ncPtScale {n d : Nat} (lam : NCRing K n) (P : NCPoint K n d) : NCPoint K n d :=
  fun r => ncMul lam (P r)

/-- A unimodular line `A X + B Y + C = 0` in the n-cyclic refined neutrosophic plane. -/
structure NCLine (K : Type u) [OrderedField K] (n : Nat) where
  A : NCRing K n
  B : NCRing K n
  C : NCRing K n
  unimodular : ∃ U V : NCRing K n, ncAdd (ncMul U A) (ncMul V B) = ncOne

/-- Point-line incidence in the n-cyclic refined neutrosophic plane. -/
def onLine {n : Nat} (L : NCLine K n) (P : NCPoint K n 2) : Prop :=
  ncAdd (ncAdd (ncMul L.A (P ⟨0, by omega⟩)) (ncMul L.B (P ⟨1, by omega⟩))) L.C = ncZero

/-- Canonical `K_n(I)`-valued bilinear form on `K_n(I)^d`. -/
def ncDot {n d : Nat} (P Q : NCPoint K n d) : NCRing K n :=
  ncFinSum d (fun r => ncMul (P r) (Q r))

/-- Canonical `K_n(I)`-valued squared distance on `K_n(I)^d`. -/
def ncSqDist {n d : Nat} (P Q : NCPoint K n d) : NCRing K n :=
  ncDot (ncPtSub P Q) (ncPtSub P Q)

theorem ncSqDist_self {n d : Nat} (P : NCPoint K n d) : ncSqDist P P = ncZero := by
  unfold ncSqDist ncDot ncPtSub
  rw [ncFinSum_congr (g := fun _ => ncZero)]
  · exact ncFinSum_zero d
  · intro r
    rw [ncSub_self, ncMul_zero]

theorem ncSqDist_symm {n d : Nat} (P Q : NCPoint K n d) : ncSqDist P Q = ncSqDist Q P := by
  unfold ncSqDist ncDot ncPtSub
  apply ncFinSum_congr
  intro r
  have hneg : ncSub (P r) (Q r) = ncNeg (ncSub (Q r) (P r)) := by
    apply NCRing.ext
    · simp only [ncSub, ncAdd, ncNeg, neg_add, neg_neg, OrderedField.add_comm]
    · intro k; simp only [ncSub, ncAdd, ncNeg, neg_add, neg_neg, OrderedField.add_comm]
  rw [hneg, ncNeg_mul_neg]

theorem ncSqDist_trans_inv {n d : Nat} (P Q T : NCPoint K n d) :
    ncSqDist (ncPtAdd P T) (ncPtAdd Q T) = ncSqDist P Q := by
  unfold ncSqDist ncDot ncPtSub ncPtAdd
  apply ncFinSum_congr
  intro r
  have hsub : ncSub (ncAdd (P r) (T r)) (ncAdd (Q r) (T r)) = ncSub (P r) (Q r) := by
    apply NCRing.ext
    · simp only [ncSub, ncAdd, ncNeg, neg_add]
      rw [OrderedField.add_assoc, ← OrderedField.add_assoc (T r).a0,
          OrderedField.add_comm (T r).a0, OrderedField.add_assoc (OrderedField.neg (Q r).a0),
          add_right_neg, add_zero]
    · intro k
      simp only [ncSub, ncAdd, ncNeg, neg_add]
      rw [OrderedField.add_assoc, ← OrderedField.add_assoc ((T r).coeff k),
          OrderedField.add_comm ((T r).coeff k), OrderedField.add_assoc (OrderedField.neg ((Q r).coeff k)),
          add_right_neg, add_zero]
  rw [hsub]

theorem ncSqDist_scale {n d : Nat} (hn : 0 < n) (lam : NCRing K n) (P Q : NCPoint K n d) :
    ncSqDist (ncPtScale lam P) (ncPtScale lam Q) = ncMul (ncMul lam lam) (ncSqDist P Q) := by
  unfold ncSqDist ncDot ncPtSub ncPtScale
  rw [← ncFinSum_mul_left]
  apply ncFinSum_congr
  intro r
  have hd : ncSub (ncMul lam (P r)) (ncMul lam (Q r)) = ncMul lam (ncSub (P r) (Q r)) := by
    unfold ncSub
    rw [ncLeft_distrib, ncMul_neg]
  rw [hd, ncMul_assoc hn, ← ncMul_assoc hn (ncSub (P r) (Q r)) lam,
      ncMul_comm (ncSub (P r) (Q r)) lam, ncMul_assoc hn lam, ← ncMul_assoc hn]

theorem ncSqDist_parallelogram {n d : Nat} (P Q : NCPoint K n d) :
    ncAdd (ncSqDist (ncPtAdd P Q) ncPtZero) (ncSqDist (ncPtSub P Q) ncPtZero) =
      ncAdd (ncAdd (ncSqDist P ncPtZero) (ncSqDist P ncPtZero))
            (ncAdd (ncSqDist Q ncPtZero) (ncSqDist Q ncPtZero)) := by
  unfold ncSqDist ncDot ncPtSub ncPtAdd ncPtZero
  have hsub0 : ∀ x : NCRing K n, ncSub x ncZero = x := fun x => by
    apply NCRing.ext
    · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
  rw [← ncFinSum_add, ← ncFinSum_add, ← ncFinSum_add, ← ncFinSum_add]
  apply ncFinSum_congr
  intro r
  rw [hsub0, hsub0, hsub0, hsub0]
  unfold ncSub
  rw [ncRight_distrib, ncLeft_distrib, ncLeft_distrib,
      ncRight_distrib, ncLeft_distrib, ncLeft_distrib,
      ncMul_neg, ncNeg_mul, ncNeg_mul_neg, ncMul_comm (Q r) (P r)]
  generalize ncMul (P r) (P r) = a
  generalize ncMul (P r) (Q r) = b
  generalize ncMul (Q r) (Q r) = c
  have hcancel : ncAdd (ncAdd a b) (ncAdd a (ncNeg b)) = ncAdd a a := by
    rw [ncAdd_assoc a b, ncAdd_comm b (ncAdd a (ncNeg b)),
        ncAdd_assoc a (ncNeg b) b, ncAdd_left_neg, ncAdd_zero]
  have hcancel2 : ncAdd (ncAdd b c) (ncAdd (ncNeg b) c) = ncAdd c c := by
    rw [ncAdd_assoc b c, ← ncAdd_assoc c (ncNeg b) c, ncAdd_comm c (ncNeg b),
        ncAdd_assoc (ncNeg b) c c, ← ncAdd_assoc b (ncNeg b),
        ncAdd_right_neg, ncZero_add]
  rw [ncAdd_assoc (ncAdd a b) (ncAdd b c),
      ← ncAdd_assoc (ncAdd b c) (ncAdd a (ncNeg b)) (ncAdd (ncNeg b) c),
      ncAdd_comm (ncAdd b c) (ncAdd a (ncNeg b)),
      ncAdd_assoc (ncAdd a (ncNeg b)) (ncAdd b c) (ncAdd (ncNeg b) c),
      hcancel2, ← ncAdd_assoc (ncAdd a b) (ncAdd a (ncNeg b)), hcancel]

/-! ### Canonical `C_n`-Involution and Positive-Definite `K`-Valued Euclidean Inner Product -/

/-- Canonical ring involution `(a0 + ∑ a_k I_k)^* = a0 + ∑ a_k I_{n-k}` on `K_n(I)`. -/
def ncStar {n : Nat} (x : NCRing K n) : NCRing K n :=
  ⟨x.a0, fun k => x.coeff (negMod k)⟩

omit [OrderedField K] in
theorem ncStar_invol {n : Nat} (x : NCRing K n) : ncStar (ncStar x) = x := by
  apply NCRing.ext
  · rfl
  · intro k; simp only [ncStar, negMod_invol]

theorem ncStar_add {n : Nat} (x y : NCRing K n) :
    ncStar (ncAdd x y) = ncAdd (ncStar x) (ncStar y) :=
  NCRing.ext rfl (fun _ => rfl)

theorem ncStar_mul {n : Nat} (x y : NCRing K n) :
    ncStar (ncMul x y) = ncMul (ncStar x) (ncStar y) := by
  apply NCRing.ext
  · rfl
  · intro k
    simp only [ncStar, ncMul]
    congr 1
    have hbij := finSum_bij negMod negMod negMod_invol negMod_invol
      (fun i => OrderedField.mul (x.coeff i) (y.coeff (subMod (negMod k) i)))
    rw [← hbij]
    apply finSum_congr
    intro i
    rw [← negMod_subMod]

/-- Canonical `K`-linear trace functional `τ(a0 + ∑ a_k I_k) = 2 a0 + a_n ∈ K`. -/
def ncTrace {n : Nat} (hn : 0 < n) (x : NCRing K n) : K :=
  OrderedField.add (OrderedField.add x.a0 x.a0) (x.coeff ⟨0, hn⟩)

theorem ncTrace_add {n : Nat} (hn : 0 < n) (x y : NCRing K n) :
    ncTrace hn (ncAdd x y) = OrderedField.add (ncTrace hn x) (ncTrace hn y) := by
  simp only [ncTrace, ncAdd]
  generalize x.a0 = a; generalize y.a0 = b
  generalize x.coeff ⟨0, hn⟩ = c; generalize y.coeff ⟨0, hn⟩ = d
  rw [OrderedField.add_assoc a b, ← OrderedField.add_assoc b a b,
      OrderedField.add_comm b a, OrderedField.add_assoc a b b,
      ← OrderedField.add_assoc a a,
      OrderedField.add_assoc (OrderedField.add a a),
      ← OrderedField.add_assoc (OrderedField.add b b) c d,
      OrderedField.add_comm (OrderedField.add b b) c,
      OrderedField.add_assoc c (OrderedField.add b b) d,
      ← OrderedField.add_assoc (OrderedField.add a a) c]

/--
  Exact Parseval-style identity for `τ(x · y^*)`:
  `τ(x · y^*) = x.a0 * y.a0 + (x.a0 + x_n)(y.a0 + y_n) + ∑_{k≠0} x_k y_k`.
-/
theorem ncTrace_mul_star {n : Nat} (hn : 0 < n) (x y : NCRing K n) :
    ncTrace hn (ncMul x (ncStar y)) =
      OrderedField.add
        (OrderedField.mul x.a0 y.a0)
        (finSum n (fun k => OrderedField.mul ((phi x).2 k) ((phi y).2 k))) := by
  have hphi := congrArg (fun p => OrderedField.add p.1 (p.2 ⟨0, hn⟩)) (phi_mul hn x (ncStar y))
  dsimp only at hphi
  have hlhs : OrderedField.add (phi (ncMul x (ncStar y))).1 ((phi (ncMul x (ncStar y))).2 ⟨0, hn⟩) =
      ncTrace hn (ncMul x (ncStar y)) := by
    simp only [phi, ncTrace, ↓reduceIte, OrderedField.add_assoc]
  rw [hlhs] at hphi
  rw [hphi]
  congr 1
  simp only [grMul]
  apply finSum_congr
  intro k
  rw [subMod_zero_eq_negMod hn k]
  congr 1
  simp only [phi, ncStar]
  by_cases hk : k.val = 0
  · have hneg0 : (negMod k).val = 0 := by
      simp only [negMod, hk, Nat.sub_zero, Nat.mod_self]
    have hkeq : negMod k = k := Fin.ext (hneg0.trans hk.symm)
    rw [ite_pos hneg0, ite_pos hk, negMod_invol]
  · have hneg_ne : (negMod k).val ≠ 0 := by
      simp only [negMod]
      have hlt := k.isLt
      have hmod : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    rw [ite_neg hneg_ne, ite_neg hk, negMod_invol]

theorem ncTrace_mul_star_self_nonneg {n : Nat} (hn : 0 < n) (x : NCRing K n) :
    OrderedField.le OrderedField.zero (ncTrace hn (ncMul x (ncStar x))) := by
  rw [ncTrace_mul_star hn x x]
  exact add_nonneg (sq_nonneg x.a0) (finSum_nonneg (fun k => sq_nonneg ((phi x).2 k)))

theorem ncTrace_mul_star_self_eq_zero_iff {n : Nat} (hn : 0 < n) (x : NCRing K n) :
    ncTrace hn (ncMul x (ncStar x)) = OrderedField.zero ↔ x = ncZero := by
  constructor
  · intro h
    rw [ncTrace_mul_star hn x x] at h
    have ⟨ha0_sq, hsum_sq⟩ := add_eq_zero_of_nonneg
      (sq_nonneg x.a0) (finSum_nonneg (fun k => sq_nonneg ((phi x).2 k))) h
    have ha0 : x.a0 = OrderedField.zero := (sq_eq_zero_iff x.a0).mp ha0_sq
    have hphi2 : ∀ k, (phi x).2 k = OrderedField.zero :=
      (finSum_sq_eq_zero_iff (phi x).2).mp hsum_sq
    apply NCRing.ext
    · exact ha0
    · intro k
      have hk := hphi2 k
      simp only [phi] at hk
      by_cases h0 : k.val = 0
      · rw [ite_pos h0, ha0, OrderedField.zero_add] at hk
        exact hk
      · rw [ite_neg h0] at hk
        exact hk
  · intro h
    rw [h, ncZero_mul]
    simp only [ncTrace, ncZero, add_zero]

/-- Strictly positive-definite `K`-valued Euclidean inner product on `K_n(I)^d`. -/
def traceInner {n d : Nat} (hn : 0 < n) (P Q : NCPoint K n d) : K :=
  finSum d (fun r => ncTrace hn (ncMul (P r) (ncStar (Q r))))

theorem traceInner_symm {n d : Nat} (hn : 0 < n) (P Q : NCPoint K n d) :
    traceInner hn P Q = traceInner hn Q P := by
  unfold traceInner
  apply finSum_congr
  intro r
  rw [ncTrace_mul_star hn (P r) (Q r), ncTrace_mul_star hn (Q r) (P r),
      OrderedField.mul_comm (P r).a0 (Q r).a0]
  congr 1
  apply finSum_congr
  intro k
  exact OrderedField.mul_comm _ _

theorem traceInner_self_nonneg {n d : Nat} (hn : 0 < n) (P : NCPoint K n d) :
    OrderedField.le OrderedField.zero (traceInner hn P P) :=
  finSum_nonneg (fun r => ncTrace_mul_star_self_nonneg hn (P r))

theorem traceInner_self_eq_zero_iff {n d : Nat} (hn : 0 < n) (P : NCPoint K n d) :
    traceInner hn P P = OrderedField.zero ↔ P = ncPtZero := by
  constructor
  · intro h
    funext r
    have hr := finSum_eq_zero_of_nonneg (fun j => ncTrace_mul_star_self_nonneg hn (P j)) h r
    exact (ncTrace_mul_star_self_eq_zero_iff hn (P r)).mp hr
  · intro h
    rw [h]
    unfold traceInner ncPtZero
    rw [finSum_congr (g := fun _ => OrderedField.zero)]
    · exact finSum_zero d
    · intro r
      exact (ncTrace_mul_star_self_eq_zero_iff hn ncZero).mpr rfl

/-- Flatten `NCPoint K n d` into a `d * (n + 1)`-coordinate vector in `K` via `Φ`. -/
private def flattenPt {n d : Nat} (P : NCPoint K n d) (idx : Fin (d * (n + 1))) : K :=
  let r : Fin d := ⟨idx.val / (n + 1), Nat.div_lt_of_lt_mul (Nat.mul_comm d (n + 1) ▸ idx.isLt)⟩
  let s : Nat := idx.val % (n + 1)
  if h : s = 0 then (P r).a0
  else (phi (P r)).2 ⟨s - 1, by
    have hlt : s < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
    omega⟩

private theorem dite_pos {c : Prop} [Decidable c] {α : Sort u} {t : c → α} {e : ¬ c → α} (h : c) :
    (if hc : c then t hc else e hc) = t h := by
  split
  · rfl
  · contradiction

private theorem dite_neg {c : Prop} [Decidable c] {α : Sort u} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    (if hc : c then t hc else e hc) = e h := by
  split
  · contradiction
  · rfl

private theorem finSum_add_split {p q : Nat} (g : Fin (p + q) → K) :
    finSum (p + q) g =
      OrderedField.add
        (finSum p (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩))
        (finSum q (fun j => g ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)) := by
  induction q with
  | zero =>
    simp only [finSum, add_zero]
    exact finSum_congr (fun _ => rfl)
  | succ q ihq =>
    change OrderedField.add
        (finSum (p + q) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨p + q, Nat.lt_succ_self (p + q)⟩) = _
    rw [ihq (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), OrderedField.add_assoc]
    rfl

private theorem finSum_cast {m1 m2 : Nat} (heq : m1 = m2) (g : Fin m1 → K) :
    finSum m1 g = finSum m2 (fun i => g ⟨i.val, heq ▸ i.isLt⟩) := by
  subst heq; rfl

private theorem finSum_mul_split {a b : Nat} (f : Fin (a * b) → K) :
    finSum (a * b) f =
      finSum a (fun r => finSum b (fun s =>
        f ⟨r.val * b + s.val, by
          have hr : r.val + 1 ≤ a := r.isLt
          have h1 : r.val * b + s.val < r.val * b + b := Nat.add_lt_add_left s.isLt _
          have h2 : r.val * b + b = (r.val + 1) * b := by rw [Nat.succ_mul]
          have h3 : (r.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hr
          omega⟩)) := by
  induction a with
  | zero =>
    rw [finSum_cast (Nat.zero_mul b) f]
    rfl
  | succ a ih =>
    rw [finSum_cast (Nat.succ_mul a b) f, finSum_add_split]
    simp only [finSum]
    rw [ih]

private theorem finSum_succ_head (m : Nat) (g : Fin (m + 1) → K) :
    finSum (m + 1) g =
      OrderedField.add (g ⟨0, Nat.succ_pos m⟩)
        (finSum m (fun k => g ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) := by
  induction m with
  | zero =>
    simp only [finSum, OrderedField.zero_add, add_zero]
  | succ m ihm =>
    change OrderedField.add
        (finSum (m + 1) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) = _
    rw [ihm (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), OrderedField.add_assoc]
    rfl

private theorem flattenPt_head {n d : Nat} (P : NCPoint K n d) (r : Fin d)
    (hlt : r.val * (n + 1) + 0 < d * (n + 1)) :
    flattenPt P ⟨r.val * (n + 1) + 0, hlt⟩ = (P r).a0 := by
  unfold flattenPt
  have hmod : (r.val * (n + 1) + 0) % (n + 1) = 0 := by simp
  have hdiv : (r.val * (n + 1) + 0) / (n + 1) = r.val := by
    rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.succ_pos n)]
  rw [dite_pos hmod]
  have hr_eq : (⟨(r.val * (n + 1) + 0) / (n + 1),
      Nat.div_lt_of_lt_mul (Nat.mul_comm d (n + 1) ▸ hlt)⟩ : Fin d) = r := Fin.ext hdiv
  rw [hr_eq]

private theorem flattenPt_tail {n d : Nat} (P : NCPoint K n d) (r : Fin d) (k : Fin n)
    (hlt : r.val * (n + 1) + (k.val + 1) < d * (n + 1)) :
    flattenPt P ⟨r.val * (n + 1) + (k.val + 1), hlt⟩ = (phi (P r)).2 k := by
  unfold flattenPt
  have hklt : k.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
  have hmod : (r.val * (n + 1) + (k.val + 1)) % (n + 1) = k.val + 1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hklt]
  have hne : (r.val * (n + 1) + (k.val + 1)) % (n + 1) ≠ 0 := by omega
  have hdiv : (r.val * (n + 1) + (k.val + 1)) / (n + 1) = r.val := by
    rw [Nat.mul_comm r.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
        Nat.div_eq_of_lt hklt, Nat.add_zero]
  rw [dite_neg hne]
  have hr_eq : (⟨(r.val * (n + 1) + (k.val + 1)) / (n + 1),
      Nat.div_lt_of_lt_mul (Nat.mul_comm d (n + 1) ▸ hlt)⟩ : Fin d) = r := Fin.ext hdiv
  have hk_eq : (⟨(r.val * (n + 1) + (k.val + 1)) % (n + 1) - 1, by
      have : (r.val * (n + 1) + (k.val + 1)) % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
      omega⟩ : Fin n) = k := by
    apply Fin.ext
    dsimp only
    rw [hmod]
    omega
  rw [hr_eq, hk_eq]

theorem traceInner_eq_flatten_dot {n d : Nat} (hn : 0 < n) (P Q : NCPoint K n d) :
    traceInner hn P Q =
      finSum (d * (n + 1)) (fun idx => OrderedField.mul (flattenPt P idx) (flattenPt Q idx)) := by
  rw [finSum_mul_split]
  unfold traceInner
  apply finSum_congr
  intro r
  rw [ncTrace_mul_star hn (P r) (Q r), finSum_succ_head n]
  rw [flattenPt_head P r, flattenPt_head Q r]
  congr 1
  apply finSum_congr
  intro k
  rw [flattenPt_tail P r k, flattenPt_tail Q r k]

/-- Cauchy-Schwarz inequality for the `K`-valued Euclidean trace inner product on `K_n(I)^d`. -/
theorem traceInner_cauchy_schwarz {n d : Nat} (hn : 0 < n) (P Q : NCPoint K n d) :
    OrderedField.le
      (OrderedField.mul (traceInner hn P Q) (traceInner hn P Q))
      (OrderedField.mul (traceInner hn P P) (traceInner hn Q Q)) := by
  rw [traceInner_eq_flatten_dot hn P Q, traceInner_eq_flatten_dot hn P P,
      traceInner_eq_flatten_dot hn Q Q]
  exact cauchy_schwarz (flattenPt P) (flattenPt Q)

end GeometrySystem

/-! ## Section 4: Complete Resolution of Open Problem 23 (Non-Euclidean & Sharp Dichotomy) -/

section OpenProblem23Resolution

variable {K : Type u} [OrderedField K]

/-! ### Theorem 1: Failure of Euclid's First Postulate for ALL `n ≥ 1` -/

theorem ncOne_sub_I0_mul_I0 {n : Nat} (hn : 0 < n) :
    ncMul (ncSub (ncOne : NCRing K n) (basisI ⟨0, hn⟩)) (basisI ⟨0, hn⟩) = ncZero := by
  unfold ncSub
  rw [ncRight_distrib, ncOne_mul, ncNeg_mul, basisI_mul]
  have h00 : addMod (⟨0, hn⟩ : Fin n) ⟨0, hn⟩ = ⟨0, hn⟩ := by
    apply Fin.ext; simp only [addMod, Nat.add_zero, Nat.zero_mod]
  rw [h00, ncAdd_right_neg]

/--
  For every `n ≥ 1` and every ordered field `K`, Euclid's First Postulate fails in the
  n-cyclic refined neutrosophic plane `K_n(I)^2`: the two distinct points `O = (0, 0)`
  and `P = (I_n, 0)` lie on two distinct unimodular lines `L₁ : Y = 0` and
  `L₂ : (1 - I_n) X + Y = 0`, witnessed by `(1, 0) ∈ L₁ \ L₂`.
-/
theorem euclid_first_postulate_fails (n : Nat) (hn : 0 < n) :
    ∃ (O P : NCPoint K n 2) (L₁ L₂ : NCLine K n),
      O ≠ P ∧
      onLine L₁ O ∧ onLine L₁ P ∧
      onLine L₂ O ∧ onLine L₂ P ∧
      ∃ Q : NCPoint K n 2, onLine L₁ Q ∧ ¬ onLine L₂ Q := by
  let e : NCRing K n := basisI ⟨0, hn⟩
  let O : NCPoint K n 2 := ncPtZero
  let P : NCPoint K n 2 := fun r => if r.val = 0 then e else ncZero
  let L₁ : NCLine K n := {
    A := ncZero
    B := ncOne
    C := ncZero
    unimodular := ⟨ncZero, ncOne, by rw [ncZero_mul, ncOne_mul, ncZero_add]⟩
  }
  let L₂ : NCLine K n := {
    A := ncSub ncOne e
    B := ncOne
    C := ncZero
    unimodular := ⟨ncZero, ncOne, by rw [ncZero_mul, ncOne_mul, ncZero_add]⟩
  }
  refine ⟨O, P, L₁, L₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun pt : NCPoint K n 2 => (pt ⟨0, by omega⟩).coeff ⟨0, hn⟩) heq
    simp only [O, P, ncPtZero, ncZero, e, basisI, ↓reduceIte] at h0
    exact OrderedField.zero_ne_one h0
  · unfold onLine
    simp only [L₁, O, ncPtZero, ncZero_mul, ncOne_mul, ncAdd_zero]
  · unfold onLine
    simp only [L₁, P, Nat.one_ne_zero, ↓reduceIte, ncZero_mul, ncOne_mul, ncAdd_zero]
  · unfold onLine
    simp only [L₂, O, ncPtZero, ncMul_zero, ncAdd_zero]
  · unfold onLine
    simp only [L₂, P, Nat.one_ne_zero, ↓reduceIte, ncMul_zero, ncAdd_zero]
    exact ncOne_sub_I0_mul_I0 hn
  · let Q : NCPoint K n 2 := fun r => if r.val = 0 then ncOne else ncZero
    refine ⟨Q, ?_, ?_⟩
    · unfold onLine
      simp only [L₁, Q, Nat.one_ne_zero, ↓reduceIte, ncZero_mul, ncMul_zero, ncAdd_zero]
    · intro hon
      unfold onLine at hon
      simp only [L₂, Q, Nat.one_ne_zero, ↓reduceIte, ncMul_one, ncMul_zero, ncAdd_zero] at hon
      have ha0 := congrArg NCRing.a0 hon
      simp only [ncSub, ncAdd, ncNeg, ncOne, e, basisI, ncZero, neg_zero, add_zero] at ha0
      exact OrderedField.zero_ne_one ha0.symm

/-! ### Theorem 2A: Exact AH-Isometry and Formal Reality for `n = 1` and `n = 2` -/

/-- Exact ring isomorphism `K_1(I) ≃ K × K`. -/
def iso1 (x : NCRing K 1) : K × K :=
  (x.a0, OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩))

def iso1Inv (p : K × K) : NCRing K 1 :=
  ⟨p.1, fun _ => sub p.2 p.1⟩

theorem iso1Inv_iso1 (x : NCRing K 1) : iso1Inv (iso1 x) = x := by
  apply NCRing.ext
  · rfl
  · intro k
    have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hk]
    simp only [iso1Inv, iso1]
    rw [OrderedField.add_comm, add_sub_cancel]

theorem iso1_iso1Inv (p : K × K) : iso1 (iso1Inv p) = p := by
  cases p with
  | mk u v =>
    simp only [iso1, iso1Inv]
    congr 1
    rw [OrderedField.add_comm, sub_add_cancel]

theorem iso1_add (x y : NCRing K 1) :
    iso1 (ncAdd x y) = (OrderedField.add (iso1 x).1 (iso1 y).1,
                        OrderedField.add (iso1 x).2 (iso1 y).2) := by
  simp only [iso1, ncAdd]
  congr 1
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc y.a0,
      OrderedField.add_comm y.a0 (x.coeff ⟨0, by omega⟩),
      OrderedField.add_assoc (x.coeff ⟨0, by omega⟩), ← OrderedField.add_assoc]

theorem iso1_mul (x y : NCRing K 1) :
    iso1 (ncMul x y) = (OrderedField.mul (iso1 x).1 (iso1 y).1,
                        OrderedField.mul (iso1 x).2 (iso1 y).2) := by
  have h := phi_mul (n := 1) (by omega) x y
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p => p.2 ⟨0, by omega⟩) h
  dsimp only [phi, grMul, finSum] at h1 h2
  simp only [iso1, ↓reduceIte, OrderedField.zero_add] at h1 h2 ⊢
  have hsub : subMod (⟨0, by omega⟩ : Fin 1) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by omega)
  rw [hsub] at h2
  exact Prod.ext h1 h2

/-- For `n = 1`, `K_1(I)` is formally real and `ncSqDist` is non-degenerate in every dimension `d`. -/
theorem n1_formally_real (d : Nat) (P : NCPoint K 1 d) :
    ncSqDist P ncPtZero = ncZero ↔ P = ncPtZero := by
  constructor
  · intro h
    have hsub0 : ∀ x : NCRing K 1, ncSub x ncZero = x := fun x => by
      apply NCRing.ext
      · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
      · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    unfold ncSqDist ncDot ncPtSub ncPtZero at h
    rw [ncFinSum_congr (fun r => by rw [hsub0])] at h
    have hiso : ∀ m (f : Fin m → NCRing K 1),
        iso1 (ncFinSum m f) = (finSum m (fun i => (iso1 (f i)).1),
                               finSum m (fun i => (iso1 (f i)).2)) := by
      intro m f
      induction m with
      | zero =>
        simp only [ncFinSum, finSum, iso1, ncZero, add_zero]
      | succ m ih =>
        simp only [ncFinSum, finSum]
        rw [iso1_add, ih]
    have h0 := congrArg iso1 h
    rw [hiso] at h0
    simp only [iso1, ncZero, add_zero] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    dsimp only at h1 h2
    have h1' : finSum d (fun r => OrderedField.mul (iso1 (P r)).1 (iso1 (P r)).1) = OrderedField.zero := by
      rw [← h1]
      exact finSum_congr (fun r => congrArg Prod.fst (iso1_mul (P r) (P r)).symm)
    have h2' : finSum d (fun r => OrderedField.mul (iso1 (P r)).2 (iso1 (P r)).2) = OrderedField.zero := by
      rw [← h2]
      exact finSum_congr (fun r => congrArg Prod.snd (iso1_mul (P r) (P r)).symm)
    have hz1 := (finSum_sq_eq_zero_iff (fun r => (iso1 (P r)).1)).mp h1'
    have hz2 := (finSum_sq_eq_zero_iff (fun r => (iso1 (P r)).2)).mp h2'
    funext r
    have hpr : iso1 (P r) = (OrderedField.zero, OrderedField.zero) := Prod.ext (hz1 r) (hz2 r)
    have hinv := congrArg iso1Inv hpr
    rw [iso1Inv_iso1] at hinv
    rw [hinv]
    apply NCRing.ext
    · rfl
    · intro k; simp only [iso1Inv, ncPtZero, ncZero, sub_self]
  · intro h
    rw [h]
    exact ncSqDist_self ncPtZero

/-- Exact ring isomorphism `K_2(I) ≃ K × K × K`. -/
def iso2 (x : NCRing K 2) : K × K × K :=
  let c0 := OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)
  let c1 := x.coeff ⟨1, by omega⟩
  (x.a0, OrderedField.add c0 c1, sub c0 c1)

def iso2Inv (p : K × K × K) : NCRing K 2 :=
  let half : K := OrderedField.inv (OrderedField.add OrderedField.one OrderedField.one)
  let c0 : K := OrderedField.mul half (OrderedField.add p.2.1 p.2.2)
  let c1 : K := OrderedField.mul half (sub p.2.1 p.2.2)
  ⟨p.1, fun k => if k.val = 0 then sub c0 p.1 else c1⟩

private theorem half_add_half (a : K) :
    OrderedField.mul (OrderedField.inv (OrderedField.add OrderedField.one OrderedField.one))
      (OrderedField.add a a) = a := by
  have h2 : OrderedField.add a a =
      OrderedField.mul (OrderedField.add (OrderedField.one : K) OrderedField.one) a := by
    rw [right_distrib, OrderedField.one_mul]
  rw [h2, ← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv _),
      OrderedField.mul_inv_cancel _ (two_ne_zero (K := K)), OrderedField.one_mul]

theorem iso2Inv_iso2 (x : NCRing K 2) : iso2Inv (iso2 x) = x := by
  apply NCRing.ext
  · rfl
  · intro k
    simp only [iso2Inv, iso2]
    have hsum : OrderedField.add
        (OrderedField.add (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)) (x.coeff ⟨1, by omega⟩))
        (sub (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)) (x.coeff ⟨1, by omega⟩)) =
        OrderedField.add (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩))
                         (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)) := by
      unfold sub
      rw [OrderedField.add_assoc, ← OrderedField.add_assoc (x.coeff ⟨1, by omega⟩),
          OrderedField.add_comm (x.coeff ⟨1, by omega⟩) (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)),
          OrderedField.add_assoc (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)),
          add_right_neg, add_zero]
    have hdiff : sub
        (OrderedField.add (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)) (x.coeff ⟨1, by omega⟩))
        (sub (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)) (x.coeff ⟨1, by omega⟩)) =
        OrderedField.add (x.coeff ⟨1, by omega⟩) (x.coeff ⟨1, by omega⟩) := by
      unfold sub
      rw [neg_add, neg_neg, OrderedField.add_assoc,
          ← OrderedField.add_assoc (x.coeff ⟨1, by omega⟩),
          OrderedField.add_comm (x.coeff ⟨1, by omega⟩) (OrderedField.neg (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩))),
          ← OrderedField.add_assoc (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)),
          ← OrderedField.add_assoc (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩)),
          add_right_neg, OrderedField.zero_add]
    by_cases h0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [ite_pos h0, hsum, half_add_half, OrderedField.add_comm, add_sub_cancel, hk]
    · have hk : k = ⟨1, by omega⟩ := by
        apply Fin.ext; dsimp only; have hlt := k.isLt; omega
      rw [ite_neg h0, hdiff, half_add_half, hk]

theorem iso2_iso2Inv (p : K × K × K) : iso2 (iso2Inv p) = p := by
  cases p with
  | mk u vw =>
    cases vw with
    | mk v w =>
      simp only [iso2, iso2Inv, Nat.one_ne_zero, ↓reduceIte]
      rw [OrderedField.add_comm u, sub_add_cancel]
      have hv : OrderedField.add
          (OrderedField.mul (OrderedField.inv (OrderedField.add OrderedField.one OrderedField.one))
            (OrderedField.add v w))
          (OrderedField.mul (OrderedField.inv (OrderedField.add OrderedField.one OrderedField.one))
            (sub v w)) = v := by
        rw [← OrderedField.left_distrib]
        have h : OrderedField.add (OrderedField.add v w) (sub v w) = OrderedField.add v v := by
          unfold sub
          rw [OrderedField.add_assoc, ← OrderedField.add_assoc w v,
              OrderedField.add_comm w v, OrderedField.add_assoc v w,
              add_right_neg, add_zero]
        rw [h, half_add_half]
      have hw : sub
          (OrderedField.mul (OrderedField.inv (OrderedField.add OrderedField.one OrderedField.one))
            (OrderedField.add v w))
          (OrderedField.mul (OrderedField.inv (OrderedField.add OrderedField.one OrderedField.one))
            (sub v w)) = w := by
        rw [← mul_sub]
        have h : sub (OrderedField.add v w) (sub v w) = OrderedField.add w w := by
          unfold sub
          rw [neg_add, neg_neg, OrderedField.add_assoc, ← OrderedField.add_assoc w,
              OrderedField.add_comm w (OrderedField.neg v), ← OrderedField.add_assoc v,
              ← OrderedField.add_assoc v, add_right_neg, OrderedField.zero_add]
        rw [h, half_add_half]
      exact Prod.ext rfl (Prod.ext hv hw)

theorem iso2_add (x y : NCRing K 2) :
    iso2 (ncAdd x y) = (OrderedField.add (iso2 x).1 (iso2 y).1,
                        OrderedField.add (iso2 x).2.1 (iso2 y).2.1,
                        OrderedField.add (iso2 x).2.2 (iso2 y).2.2) := by
  simp only [iso2, ncAdd]
  have hc0 : OrderedField.add (OrderedField.add x.a0 y.a0)
        (OrderedField.add (x.coeff ⟨0, by omega⟩) (y.coeff ⟨0, by omega⟩)) =
      OrderedField.add (OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩))
        (OrderedField.add y.a0 (y.coeff ⟨0, by omega⟩)) := by
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc y.a0,
        OrderedField.add_comm y.a0 (x.coeff ⟨0, by omega⟩),
        OrderedField.add_assoc (x.coeff ⟨0, by omega⟩), ← OrderedField.add_assoc]
  rw [hc0]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.add y.a0 _),
        OrderedField.add_comm (OrderedField.add y.a0 _) (x.coeff ⟨1, by omega⟩),
        OrderedField.add_assoc (x.coeff ⟨1, by omega⟩), ← OrderedField.add_assoc]
  · dsimp only
    unfold sub
    rw [neg_add, OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.add y.a0 _),
        OrderedField.add_comm (OrderedField.add y.a0 _) (OrderedField.neg (x.coeff ⟨1, by omega⟩)),
        OrderedField.add_assoc (OrderedField.neg (x.coeff ⟨1, by omega⟩)), ← OrderedField.add_assoc]

theorem iso2_mul (x y : NCRing K 2) :
    iso2 (ncMul x y) = (OrderedField.mul (iso2 x).1 (iso2 y).1,
                        OrderedField.mul (iso2 x).2.1 (iso2 y).2.1,
                        OrderedField.mul (iso2 x).2.2 (iso2 y).2.2) := by
  have h := phi_mul (n := 2) (by omega) x y
  have h0 := congrArg (fun p => p.2 ⟨0, by omega⟩) h
  have h1 := congrArg (fun p => p.2 ⟨1, by omega⟩) h
  dsimp only [phi, grMul, finSum] at h0 h1
  have h00 : subMod (⟨0, by omega⟩ : Fin 2) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by decide
  have h01 : subMod (⟨0, by omega⟩ : Fin 2) ⟨1, by omega⟩ = ⟨1, by omega⟩ := by decide
  have h10 : subMod (⟨1, by omega⟩ : Fin 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by decide
  have h11 : subMod (⟨1, by omega⟩ : Fin 2) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by decide
  simp only [Nat.one_ne_zero, ↓reduceIte, OrderedField.zero_add, h00, h01, h10, h11] at h0 h1
  simp only [iso2]
  rw [h0, h1]
  generalize OrderedField.add x.a0 (x.coeff ⟨0, by omega⟩) = a0
  generalize x.coeff ⟨1, by omega⟩ = a1
  generalize OrderedField.add y.a0 (y.coeff ⟨0, by omega⟩) = b0
  generalize y.coeff ⟨1, by omega⟩ = b1
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (OrderedField.mul a1 b1),
        OrderedField.add_comm (OrderedField.mul a1 b1) (OrderedField.mul a0 b1),
        OrderedField.add_assoc (OrderedField.mul a0 b1),
        OrderedField.add_comm (OrderedField.mul a1 b1) (OrderedField.mul a1 b0),
        ← OrderedField.add_assoc (OrderedField.mul a0 b0)]
  · dsimp only
    rw [sub_mul, mul_sub, mul_sub]
    unfold sub
    rw [neg_add, neg_add, neg_neg, OrderedField.add_assoc (OrderedField.mul a0 b0),
        ← OrderedField.add_assoc (OrderedField.mul a1 b1),
        OrderedField.add_comm (OrderedField.mul a1 b1) (OrderedField.neg (OrderedField.mul a0 b1)),
        OrderedField.add_assoc (OrderedField.neg (OrderedField.mul a0 b1)),
        OrderedField.add_comm (OrderedField.mul a1 b1) (OrderedField.neg (OrderedField.mul a1 b0)),
        ← OrderedField.add_assoc (OrderedField.mul a0 b0)]

/-- For `n = 2`, `K_2(I)` is formally real and `ncSqDist` is non-degenerate in every dimension `d`. -/
theorem n2_formally_real (d : Nat) (P : NCPoint K 2 d) :
    ncSqDist P ncPtZero = ncZero ↔ P = ncPtZero := by
  constructor
  · intro h
    have hsub0 : ∀ x : NCRing K 2, ncSub x ncZero = x := fun x => by
      apply NCRing.ext
      · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
      · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    unfold ncSqDist ncDot ncPtSub ncPtZero at h
    rw [ncFinSum_congr (fun r => by rw [hsub0])] at h
    have hiso : ∀ m (f : Fin m → NCRing K 2),
        iso2 (ncFinSum m f) = (finSum m (fun i => (iso2 (f i)).1),
                               finSum m (fun i => (iso2 (f i)).2.1),
                               finSum m (fun i => (iso2 (f i)).2.2)) := by
      intro m f
      induction m with
      | zero =>
        simp only [ncFinSum, finSum, iso2, ncZero, add_zero, sub_zero]
      | succ m ih =>
        simp only [ncFinSum, finSum]
        rw [iso2_add, ih]
    have h0 := congrArg iso2 h
    rw [hiso] at h0
    simp only [iso2, ncZero, add_zero, sub_zero] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun p => p.2.1) h0
    have h3 := congrArg (fun p => p.2.2) h0
    dsimp only at h1 h2 h3
    have h1' : finSum d (fun r => OrderedField.mul (iso2 (P r)).1 (iso2 (P r)).1) = OrderedField.zero := by
      rw [← h1]
      exact finSum_congr (fun r => congrArg Prod.fst (iso2_mul (P r) (P r)).symm)
    have h2' : finSum d (fun r => OrderedField.mul (iso2 (P r)).2.1 (iso2 (P r)).2.1) = OrderedField.zero := by
      rw [← h2]
      exact finSum_congr (fun r => congrArg (fun p => p.2.1) (iso2_mul (P r) (P r)).symm)
    have h3' : finSum d (fun r => OrderedField.mul (iso2 (P r)).2.2 (iso2 (P r)).2.2) = OrderedField.zero := by
      rw [← h3]
      exact finSum_congr (fun r => congrArg (fun p => p.2.2) (iso2_mul (P r) (P r)).symm)
    have hz1 := (finSum_sq_eq_zero_iff (fun r => (iso2 (P r)).1)).mp h1'
    have hz2 := (finSum_sq_eq_zero_iff (fun r => (iso2 (P r)).2.1)).mp h2'
    have hz3 := (finSum_sq_eq_zero_iff (fun r => (iso2 (P r)).2.2)).mp h3'
    funext r
    have hpr : iso2 (P r) = (OrderedField.zero, OrderedField.zero, OrderedField.zero) :=
      Prod.ext (hz1 r) (Prod.ext (hz2 r) (hz3 r))
    have hinv := congrArg iso2Inv hpr
    rw [iso2Inv_iso2] at hinv
    rw [hinv]
    apply NCRing.ext
    · rfl
    · intro k
      simp only [iso2Inv, ncPtZero, ncZero, add_zero, sub_zero, mul_zero]
      by_cases hk : k.val = 0
      · rw [ite_pos hk]
      · rw [ite_neg hk]
  · intro h
    rw [h]
    exact ncSqDist_self ncPtZero

/-! ### Theorem 2B: Complete Breakdown of Formal Reality and Metric Non-Degeneracy for ALL `n ≥ 3` -/

private theorem basisI_sub_sq {n : Nat} (a b : Fin n) :
    ncMul (ncSub (basisI a : NCRing K n) (basisI b)) (ncSub (basisI a) (basisI b)) =
      ncSub
        (ncAdd (basisI (addMod a a)) (basisI (addMod b b)))
        (ncAdd (basisI (addMod a b)) (basisI (addMod a b))) := by
  unfold ncSub
  rw [ncRight_distrib, ncLeft_distrib, ncLeft_distrib,
      ncMul_neg, ncNeg_mul, ncNeg_mul_neg,
      basisI_mul, basisI_mul, basisI_mul, basisI_mul, addMod_comm b a]
  apply NCRing.ext
  · simp only [ncAdd, ncNeg, basisI, neg_zero, add_zero]
  · intro k
    simp only [ncAdd, ncNeg]
    generalize (basisI (addMod a a) : NCRing K n).coeff k = x1
    generalize (basisI (addMod b b) : NCRing K n).coeff k = x2
    generalize (basisI (addMod a b) : NCRing K n).coeff k = x3
    rw [neg_add, OrderedField.add_assoc x1,
        ← OrderedField.add_assoc (OrderedField.neg x3) (OrderedField.neg x3) x2,
        OrderedField.add_comm (OrderedField.add (OrderedField.neg x3) (OrderedField.neg x3)) x2,
        ← OrderedField.add_assoc x1]

private theorem finSum_basisI_bij {n : Nat} (σ τ : Fin n → Fin n)
    (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i) (k : Fin n) :
    finSum n (fun j => (basisI (σ j) : NCRing K n).coeff k) = OrderedField.one := by
  have hbij := finSum_bij σ τ h1 h2 (fun i => (basisI i : NCRing K n).coeff k)
  rw [hbij]
  have hcongr : finSum n (fun i => (basisI i : NCRing K n).coeff k) =
      finSum n (fun i => if i = k then (OrderedField.one : K) else OrderedField.zero) := by
    apply finSum_congr
    intro i
    simp only [basisI]
    by_cases hik : i = k
    · rw [ite_pos hik.symm, ite_pos hik]
    · rw [ite_neg (fun h => hik h.symm), ite_neg hik]
  rw [hcongr, finSum_single k]

/-- Case A: For every odd `n ≥ 3`, `∑_{j=0}^{n-1} (I_j - I_{j+1})^2 = 0` with nonzero point. -/
theorem odd_ge3_zero_sqDist (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    ∃ P : NCPoint K n n, P ≠ ncPtZero ∧ ncSqDist P ncPtZero = ncZero := by
  have hn_pos : 0 < n := by omega
  let step : Fin n := ⟨1, by omega⟩
  let P : NCPoint K n n := fun j => ncSub (basisI j) (basisI (addMod j step))
  refine ⟨P, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun pt : NCPoint K n n => (pt ⟨0, hn_pos⟩).coeff ⟨0, hn_pos⟩) heq
    simp only [P, ncPtZero, ncSub, ncAdd, ncNeg, ncZero, basisI] at h0
    have hne : (⟨0, hn_pos⟩ : Fin n) ≠ addMod ⟨0, hn_pos⟩ step := by
      intro h
      have hv := congrArg Fin.val h
      simp only [addMod, step, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      omega
    rw [ite_neg hne] at h0
    simp only [↓reduceIte, neg_zero, add_zero] at h0
    exact OrderedField.zero_ne_one h0.symm
  · have hsub0 : ∀ x : NCRing K n, ncSub x ncZero = x := fun x => by
      apply NCRing.ext
      · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
      · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    unfold ncSqDist ncDot ncPtSub ncPtZero
    rw [ncFinSum_congr (fun j => by rw [hsub0, basisI_sub_sq])]
    let h := (n + 1) / 2
    have h2h : 2 * h = n + 1 := by omega
    let dbl : Fin n → Fin n := fun j => addMod j j
    let half : Fin n → Fin n := fun j => ⟨(h * j.val) % n, Nat.mod_lt _ hn_pos⟩
    have hdbl_half : ∀ i : Fin n, dbl (half i) = i := by
      intro i
      apply Fin.ext
      simp only [dbl, half, addMod]
      have h1 : ((h * i.val) % n + (h * i.val) % n) % n = (2 * (h * i.val)) % n := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.two_mul]
      rw [h1, ← Nat.mul_assoc, h2h, Nat.add_mul, Nat.one_mul,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hhalf_dbl : ∀ i : Fin n, half (dbl i) = i := by
      intro i
      apply Fin.ext
      simp only [dbl, half, addMod]
      have h1 : (h * ((i.val + i.val) % n)) % n = (h * (2 * i.val)) % n := by
        rw [Nat.mul_mod_mod, Nat.two_mul]
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm h 2, h2h, Nat.add_mul, Nat.one_mul,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    apply NCRing.ext
    · rw [ncFinSum_a0]
      rw [finSum_congr (g := fun _ => OrderedField.zero)]
      · exact finSum_zero n
      · intro j; simp only [ncSub, ncAdd, ncNeg, basisI, add_zero, neg_zero]
    · intro k
      rw [ncFinSum_coeff]
      simp only [ncSub, ncAdd, ncNeg, ncZero]
      rw [finSum_add, finSum_add, finSum_neg, finSum_add]
      have s0 : finSum n (fun j => (basisI (addMod j j) : NCRing K n).coeff k) = OrderedField.one :=
        finSum_basisI_bij dbl half hdbl_half hhalf_dbl k
      let σ1 : Fin n → Fin n := fun j => addMod (dbl j) step
      let τ1 : Fin n → Fin n := fun i => half (subMod i step)
      have hσ1 : ∀ i, σ1 (τ1 i) = i := fun i => by
        simp only [σ1, τ1, hdbl_half]; rw [addMod_comm, addMod_subMod]
      have hτ1 : ∀ i, τ1 (σ1 i) = i := fun i => by
        simp only [σ1, τ1]; rw [addMod_comm, subMod_addMod, hhalf_dbl]
      have s1 : finSum n (fun j => (basisI (addMod j (addMod j step)) : NCRing K n).coeff k) = OrderedField.one := by
        have hc : ∀ j, addMod j (addMod j step) = σ1 j := fun j => (addMod_assoc j j step).symm
        rw [finSum_congr (fun j => by rw [hc j])]
        exact finSum_basisI_bij σ1 τ1 hσ1 hτ1 k
      let step2 : Fin n := addMod step step
      let σ2 : Fin n → Fin n := fun j => addMod (dbl j) step2
      let τ2 : Fin n → Fin n := fun i => half (subMod i step2)
      have hσ2 : ∀ i, σ2 (τ2 i) = i := fun i => by
        simp only [σ2, τ2, hdbl_half]; rw [addMod_comm, addMod_subMod]
      have hτ2 : ∀ i, τ2 (σ2 i) = i := fun i => by
        simp only [σ2, τ2]; rw [addMod_comm, subMod_addMod, hhalf_dbl]
      have s2 : finSum n (fun j => (basisI (addMod (addMod j step) (addMod j step)) : NCRing K n).coeff k) = OrderedField.one := by
        have hc : ∀ j, addMod (addMod j step) (addMod j step) = σ2 j := fun j => by
          simp only [σ2, dbl, step2]
          rw [addMod_assoc j step, ← addMod_assoc step j step,
              addMod_comm step j, addMod_assoc j step step, ← addMod_assoc j j]
        rw [finSum_congr (fun j => by rw [hc j])]
        exact finSum_basisI_bij σ2 τ2 hσ2 hτ2 k
      rw [s0, s1, s2, add_right_neg]

/-- Case B: For every `n = 4r` (`r ≥ 1`), planar degeneracy already holds in dimension `d = 2`. -/
theorem div4_zero_sqDist (n : Nat) (hn : 4 ≤ n) (h4 : n % 4 = 0) :
    ∃ P : NCPoint K n 2, P ≠ ncPtZero ∧ ncSqDist P ncPtZero = ncZero := by
  let r := n / 4
  have hr : 1 ≤ r := by omega
  have hnr : n = 4 * r := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let ir : Fin n := ⟨r, by omega⟩
  let i2r : Fin n := ⟨2 * r, by omega⟩
  let i3r : Fin n := ⟨3 * r, by omega⟩
  let P : NCPoint K n 2 := fun j =>
    if j.val = 0 then ncSub (basisI i0) (basisI i2r)
    else ncSub (basisI ir) (basisI i3r)
  refine ⟨P, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun pt : NCPoint K n 2 => (pt ⟨0, by omega⟩).coeff i0) heq
    simp only [P, ncPtZero, ncSub, ncAdd, ncNeg, ncZero, basisI, ↓reduceIte] at h0
    have hne : i0 ≠ i2r := by
      intro h; have := congrArg Fin.val h; simp only [i0, i2r] at this; omega
    rw [ite_neg hne, neg_zero, add_zero] at h0
    exact OrderedField.zero_ne_one h0.symm
  · have hsub0 : ∀ x : NCRing K n, ncSub x ncZero = x := fun x => by
      apply NCRing.ext
      · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
      · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    unfold ncSqDist ncDot ncPtSub ncPtZero
    simp only [ncFinSum, ncZero_add, P, Nat.one_ne_zero, ↓reduceIte, hsub0]
    rw [basisI_sub_sq, basisI_sub_sq]
    have e00 : addMod i0 i0 = i0 := Fin.ext (by simp only [addMod, i0, Nat.add_zero, Nat.zero_mod])
    have e22 : addMod i2r i2r = i0 := Fin.ext (by
      simp only [addMod, i2r, i0]; have h1 : 2 * r + 2 * r = n := by omega
      rw [h1, Nat.mod_self])
    have e02 : addMod i0 i2r = i2r := Fin.ext (by
      simp only [addMod, i0, i2r, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 * r < n)])
    have e11 : addMod ir ir = i2r := Fin.ext (by
      simp only [addMod, ir, i2r]; have h1 : r + r = 2 * r := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega : 2 * r < n)])
    have e33 : addMod i3r i3r = i2r := Fin.ext (by
      simp only [addMod, i3r, i2r]
      have h1 : 3 * r + 3 * r = 2 * r + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * r < n)])
    have e13 : addMod ir i3r = i0 := Fin.ext (by
      simp only [addMod, ir, i3r, i0]; have h1 : r + 3 * r = n := by omega
      rw [h1, Nat.mod_self])
    rw [e00, e22, e02, e11, e33, e13]
    unfold ncSub
    generalize ncAdd (basisI i0 : NCRing K n) (basisI i0) = A
    generalize ncAdd (basisI i2r : NCRing K n) (basisI i2r) = B
    rw [ncAdd_assoc A, ← ncAdd_assoc (ncNeg B) B, ncAdd_left_neg, ncZero_add, ncAdd_right_neg]

/-- Case C: For every `n = 2m` with `m ≥ 3` odd, `∑_{j=0}^{m-1} (I_{2j} - I_{2j+2})^2 = 0`. -/
theorem twice_odd_ge6_zero_sqDist (n : Nat) (hn : 6 ≤ n) (h4 : n % 4 = 2) :
    ∃ P : NCPoint K n (n / 2), P ≠ ncPtZero ∧ ncSqDist P ncPtZero = ncZero := by
  let m := n / 2
  have hm : 3 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have h2m : 2 * m = n := by omega
  have hm_odd : m % 2 = 1 := by omega
  let emb : Fin m → Fin n := fun j => ⟨2 * j.val, by omega⟩
  let step : Fin m := ⟨1, by omega⟩
  have hemb_add : ∀ a b : Fin m, addMod (emb a) (emb b) = emb (addMod a b) := by
    intro a b
    apply Fin.ext
    simp only [emb, addMod]
    have ha := a.isLt
    have hb := b.isLt
    by_cases hab : a.val + b.val < m
    · rw [Nat.mod_eq_of_lt hab]
      have h1 : 2 * a.val + 2 * b.val = 2 * (a.val + b.val) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · have hmodm : (a.val + b.val) % m = a.val + b.val - m := by
        have h1 : a.val + b.val = (a.val + b.val - m) + m := by omega
        calc (a.val + b.val) % m = ((a.val + b.val - m) + m) % m := congrArg (· % m) h1
          _ = (a.val + b.val - m) % m := Nat.add_mod_right _ m
          _ = a.val + b.val - m := Nat.mod_eq_of_lt (by omega)
      rw [hmodm]
      have h1 : 2 * a.val + 2 * b.val = 2 * (a.val + b.val - m) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let P : NCPoint K n m := fun j => ncSub (basisI (emb j)) (basisI (emb (addMod j step)))
  refine ⟨P, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun pt : NCPoint K n m => (pt ⟨0, hm_pos⟩).coeff ⟨0, hn_pos⟩) heq
    simp only [P, ncPtZero, ncSub, ncAdd, ncNeg, ncZero, basisI] at h0
    have he0 : (⟨0, hn_pos⟩ : Fin n) = emb ⟨0, hm_pos⟩ := Fin.ext (by simp only [emb, Nat.mul_zero])
    have hne : (⟨0, hn_pos⟩ : Fin n) ≠ emb (addMod ⟨0, hm_pos⟩ step) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [emb, addMod, step, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
      omega
    rw [ite_pos he0, ite_neg hne, neg_zero, add_zero] at h0
    exact OrderedField.zero_ne_one h0.symm
  · have hsub0 : ∀ x : NCRing K n, ncSub x ncZero = x := fun x => by
      apply NCRing.ext
      · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
      · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    unfold ncSqDist ncDot ncPtSub ncPtZero
    rw [ncFinSum_congr (fun j => by rw [hsub0, basisI_sub_sq])]
    let h := (m + 1) / 2
    have h2h : 2 * h = m + 1 := by omega
    let dbl : Fin m → Fin m := fun j => addMod j j
    let half : Fin m → Fin m := fun j => ⟨(h * j.val) % m, Nat.mod_lt _ hm_pos⟩
    have hdbl_half : ∀ i : Fin m, dbl (half i) = i := by
      intro i
      apply Fin.ext
      simp only [dbl, half, addMod]
      have h1 : ((h * i.val) % m + (h * i.val) % m) % m = (2 * (h * i.val)) % m := by
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.two_mul]
      rw [h1, ← Nat.mul_assoc, h2h, Nat.add_mul, Nat.one_mul,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hhalf_dbl : ∀ i : Fin m, half (dbl i) = i := by
      intro i
      apply Fin.ext
      simp only [dbl, half, addMod]
      have h1 : (h * ((i.val + i.val) % m)) % m = (h * (2 * i.val)) % m := by
        rw [Nat.mul_mod_mod, Nat.two_mul]
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm h 2, h2h, Nat.add_mul, Nat.one_mul,
          Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have hemb_sum : ∀ (σ τ : Fin m → Fin m) (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i) (k : Fin n),
        finSum m (fun j => (basisI (emb (σ j)) : NCRing K n).coeff k) =
          if k.val % 2 = 0 then OrderedField.one else OrderedField.zero := by
      intro σ τ h1 h2 k
      have hbij := finSum_bij σ τ h1 h2 (fun i => (basisI (emb i) : NCRing K n).coeff k)
      rw [hbij]
      by_cases hev : k.val % 2 = 0
      · rw [ite_pos hev]
        let t : Fin m := ⟨k.val / 2, by omega⟩
        have hcongr : finSum m (fun i => (basisI (emb i) : NCRing K n).coeff k) =
            finSum m (fun i => if i = t then (OrderedField.one : K) else OrderedField.zero) := by
          apply finSum_congr
          intro i
          simp only [basisI]
          have hiff : k = emb i ↔ i = t := by
            constructor
            · intro hk; apply Fin.ext; have hv := congrArg Fin.val hk; simp only [emb] at hv; simp only [t]; omega
            · intro hi; apply Fin.ext; have hv := congrArg Fin.val hi; simp only [t] at hv; simp only [emb]; omega
          by_cases hi : i = t
          · rw [ite_pos (hiff.mpr hi), ite_pos hi]
          · rw [ite_neg (fun hk => hi (hiff.mp hk)), ite_neg hi]
        rw [hcongr, finSum_single t]
      · rw [ite_neg hev]
        rw [finSum_congr (g := fun _ => OrderedField.zero)]
        · exact finSum_zero m
        · intro i
          simp only [basisI]
          have hne : k ≠ emb i := by
            intro hk; have hv := congrArg Fin.val hk; simp only [emb] at hv; omega
          rw [ite_neg hne]
    apply NCRing.ext
    · rw [ncFinSum_a0]
      rw [finSum_congr (g := fun _ => OrderedField.zero)]
      · exact finSum_zero m
      · intro j; simp only [ncSub, ncAdd, ncNeg, basisI, add_zero, neg_zero]
    · intro k
      rw [ncFinSum_coeff]
      simp only [ncSub, ncAdd, ncNeg, ncZero]
      rw [finSum_add, finSum_add, finSum_neg, finSum_add]
      have s0 : finSum m (fun j => (basisI (addMod (emb j) (emb j)) : NCRing K n).coeff k) =
          if k.val % 2 = 0 then OrderedField.one else OrderedField.zero := by
        rw [finSum_congr (fun j => by rw [hemb_add])]
        exact hemb_sum dbl half hdbl_half hhalf_dbl k
      let σ1 : Fin m → Fin m := fun j => addMod (dbl j) step
      let τ1 : Fin m → Fin m := fun i => half (subMod i step)
      have hσ1 : ∀ i, σ1 (τ1 i) = i := fun i => by
        simp only [σ1, τ1, hdbl_half]; rw [addMod_comm, addMod_subMod]
      have hτ1 : ∀ i, τ1 (σ1 i) = i := fun i => by
        simp only [σ1, τ1]; rw [addMod_comm, subMod_addMod, hhalf_dbl]
      have s1 : finSum m (fun j => (basisI (addMod (emb j) (emb (addMod j step))) : NCRing K n).coeff k) =
          if k.val % 2 = 0 then OrderedField.one else OrderedField.zero := by
        have hc : ∀ j, addMod (emb j) (emb (addMod j step)) = emb (σ1 j) := fun j => by
          rw [hemb_add, ← addMod_assoc]
        rw [finSum_congr (fun j => by rw [hc j])]
        exact hemb_sum σ1 τ1 hσ1 hτ1 k
      let step2 : Fin m := addMod step step
      let σ2 : Fin m → Fin m := fun j => addMod (dbl j) step2
      let τ2 : Fin m → Fin m := fun i => half (subMod i step2)
      have hσ2 : ∀ i, σ2 (τ2 i) = i := fun i => by
        simp only [σ2, τ2, hdbl_half]; rw [addMod_comm, addMod_subMod]
      have hτ2 : ∀ i, τ2 (σ2 i) = i := fun i => by
        simp only [σ2, τ2]; rw [addMod_comm, subMod_addMod, hhalf_dbl]
      have s2 : finSum m (fun j => (basisI (addMod (emb (addMod j step)) (emb (addMod j step))) : NCRing K n).coeff k) =
          if k.val % 2 = 0 then OrderedField.one else OrderedField.zero := by
        have hc : ∀ j, addMod (emb (addMod j step)) (emb (addMod j step)) = emb (σ2 j) := fun j => by
          rw [hemb_add]
          congr 1
          simp only [σ2, dbl, step2]
          rw [addMod_assoc j step, ← addMod_assoc step j step,
              addMod_comm step j, addMod_assoc j step step, ← addMod_assoc j j]
        rw [finSum_congr (fun j => by rw [hc j])]
        exact hemb_sum σ2 τ2 hσ2 hτ2 k
      rw [s0, s1, s2, add_right_neg]

/--
  Unified non-formally-real / metric-degeneracy theorem for ALL `n ≥ 3`:
  There exists a dimension `d ≥ 2` and a nonzero point `P ∈ K_n(I)^d` whose canonical
  squared distance from the origin is identically zero.
-/
theorem ge3_not_formally_real (n : Nat) (hn : 3 ≤ n) :
    ∃ (d : Nat) (P : NCPoint K n d), 2 ≤ d ∧ P ≠ ncPtZero ∧ ncSqDist P ncPtZero = ncZero := by
  by_cases hodd : n % 2 = 1
  · have ⟨P, hne, hsq⟩ := odd_ge3_zero_sqDist (K := K) n hn hodd
    exact ⟨n, P, by omega, hne, hsq⟩
  · by_cases h4 : n % 4 = 0
    · have ⟨P, hne, hsq⟩ := div4_zero_sqDist (K := K) n (by omega) h4
      exact ⟨2, P, by omega, hne, hsq⟩
    · have h42 : n % 4 = 2 := by omega
      have hn6 : 6 ≤ n := by omega
      have ⟨P, hne, hsq⟩ := twice_odd_ge6_zero_sqDist (K := K) n hn6 h42
      exact ⟨n / 2, P, by omega, hne, hsq⟩

/-! ### Theorem 2C: Impossibility of Any AH-Isometry / Ordered-Field Product Embedding for `n ≥ 3` -/

/-- A ring homomorphism from `K_n(I)` into an arbitrary product `∏_{s : ι} F s` of ordered fields. -/
structure RingHomToOrderedFieldProd (K : Type u) [OrderedField K] (n : Nat)
    (ι : Type v) (F : ι → Type w) [∀ s, OrderedField (F s)] where
  toFun : NCRing K n → ∀ s : ι, F s
  map_zero : ∀ s, toFun ncZero s = OrderedField.zero
  map_add : ∀ x y s, toFun (ncAdd x y) s = OrderedField.add (toFun x s) (toFun y s)
  map_mul : ∀ x y s, toFun (ncMul x y) s = OrderedField.mul (toFun x s) (toFun y s)

/--
  For every `n ≥ 3`, there is NO injective ring homomorphism from `K_n(I)` into ANY
  product of ordered fields `∏_{s : ι} F s`. Consequently, no AH-isometry from `K_n(I)^d`
  into a product of classical Euclidean spaces exists for any `n ≥ 3`.
-/
theorem ge3_no_ordered_field_product_embedding (n : Nat) (hn : 3 ≤ n)
    {ι : Type v} {F : ι → Type w} [∀ s, OrderedField (F s)]
    (φ : RingHomToOrderedFieldProd K n ι F) :
    ¬ (∀ x y : NCRing K n, φ.toFun x = φ.toFun y → x = y) := by
  intro hinj
  have ⟨d, P, _, hne, hsq⟩ := ge3_not_formally_real (K := K) n hn
  have hsub0 : ∀ x : NCRing K n, ncSub x ncZero = x := fun x => by
    apply NCRing.ext
    · simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
    · intro k; simp only [ncSub, ncAdd, ncNeg, ncZero, neg_zero, add_zero]
  unfold ncSqDist ncDot ncPtSub ncPtZero at hsq
  rw [ncFinSum_congr (fun r => by rw [hsub0])] at hsq
  have hmap_sum : ∀ (m : Nat) (f : Fin m → NCRing K n) (s : ι),
      φ.toFun (ncFinSum m f) s = finSum m (fun i => φ.toFun (f i) s) := by
    intro m f s
    induction m with
    | zero => exact φ.map_zero s
    | succ m ih =>
      simp only [ncFinSum, finSum]
      rw [φ.map_add, ih]
  have hP0 : ∀ r : Fin d, P r = ncZero := by
    intro r
    apply hinj (P r) ncZero
    funext s
    have hs := congrArg (fun x => φ.toFun x s) hsq
    rw [hmap_sum, φ.map_zero] at hs
    have hs' : finSum d (fun j => OrderedField.mul (φ.toFun (P j) s) (φ.toFun (P j) s)) =
        OrderedField.zero := by
      rw [← hs]
      exact finSum_congr (fun j => (φ.map_mul (P j) (P j) s).symm)
    have hzr := (finSum_sq_eq_zero_iff (fun j => φ.toFun (P j) s)).mp hs' r
    rw [hzr, φ.map_zero]
  apply hne
  funext r
  exact hP0 r

/-! ### Master Theorem: Complete Resolution of Open Problem 23 -/

/--
  Complete Resolution of Open Problem 23 (Basheer-Ahmad-Ali 2022, JNFS Vol. 3 No. 2):
  For any ordered field `K` and any `n ≥ 1`:
  1. Incidence geometry of `K_n(I)^2` is NEVER Euclidean (Euclid's First Postulate fails).
  2. Sharp `n ≤ 2` vs `n ≥ 3` dichotomy for formal reality and metric non-degeneracy:
     `n ≤ 2` iff `ncSqDist P 0 = 0 → P = 0` holds in every dimension `d`.
  3. For every `n ≥ 3`, no injective ring homomorphism into any product of ordered fields
     (hence no AH-isometry to classical Euclidean spaces) exists.
  4. For every `n ≥ 1` and `d ≥ 1`, the `K`-valued trace-involution inner product
     `traceInner` equips `K_n(I)^d` with a strictly positive-definite Euclidean inner
     product satisfying Cauchy-Schwarz.
-/
theorem open_problem_23_complete_resolution (n : Nat) (hn : 0 < n) :
    (∃ (O P : NCPoint K n 2) (L₁ L₂ : NCLine K n),
      O ≠ P ∧ onLine L₁ O ∧ onLine L₁ P ∧ onLine L₂ O ∧ onLine L₂ P ∧
      ∃ Q : NCPoint K n 2, onLine L₁ Q ∧ ¬ onLine L₂ Q)
    ∧
    ((n ≤ 2 ↔ ∀ (d : Nat) (P : NCPoint K n d), ncSqDist P ncPtZero = ncZero → P = ncPtZero))
    ∧
    (3 ≤ n → ∀ {ι : Type u} {F : ι → Type u} [∀ s, OrderedField (F s)]
      (φ : RingHomToOrderedFieldProd K n ι F),
      ¬ (∀ x y : NCRing K n, φ.toFun x = φ.toFun y → x = y))
    ∧
    (∀ (d : Nat) (P Q : NCPoint K n d),
      traceInner hn P Q = traceInner hn Q P ∧
      OrderedField.le OrderedField.zero (traceInner hn P P) ∧
      (traceInner hn P P = OrderedField.zero ↔ P = ncPtZero) ∧
      OrderedField.le
        (OrderedField.mul (traceInner hn P Q) (traceInner hn P Q))
        (OrderedField.mul (traceInner hn P P) (traceInner hn Q Q))) := by
  refine ⟨euclid_first_postulate_fails n hn, ?_, ?_, ?_⟩
  · constructor
    · intro hle d P hsq
      have hcases : n = 1 ∨ n = 2 := by omega
      cases hcases with
      | inl h1 => subst h1; exact (n1_formally_real d P).mp hsq
      | inr h2 => subst h2; exact (n2_formally_real d P).mp hsq
    · intro hfr
      by_cases hle : n ≤ 2
      · exact hle
      · have ⟨d, P, _, hne, hsq⟩ := ge3_not_formally_real (K := K) n (by omega)
        exact False.elim (hne (hfr d P hsq))
  · intro hn3 ι F _ φ
    exact ge3_no_ordered_field_product_embedding n hn3 φ
  · intro d P Q
    exact ⟨traceInner_symm hn P Q, traceInner_self_nonneg hn P,
           traceInner_self_eq_zero_iff hn P, traceInner_cauchy_schwarz hn P Q⟩

end OpenProblem23Resolution

/-! ## Section 5: Non-Vacuity — Concrete `OrderedField` Instance on Exact Rationals `RatQ` -/

section ConcreteRationals

structure PreRat where
  num : Int
  den : Int
  den_pos : 0 < den

private def preRatEq (a b : PreRat) : Prop :=
  a.num * b.den = b.num * a.den

private theorem preRatEq_refl (a : PreRat) : preRatEq a a := rfl

private theorem preRatEq_symm {a b : PreRat} (h : preRatEq a b) : preRatEq b a := h.symm

private theorem preRatEq_trans {a b c : PreRat} (hab : preRatEq a b) (hbc : preRatEq b c) :
    preRatEq a c := by
  unfold preRatEq at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hne : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hne h1

private def preRatSetoid : Setoid PreRat where
  r := preRatEq
  iseqv := ⟨preRatEq_refl, preRatEq_symm, preRatEq_trans⟩

/-- Exact rational numbers constructed in pure `Init`-only Lean 4. -/
def RatQ : Type := Quotient preRatSetoid

private def ratZero : RatQ := Quotient.mk preRatSetoid ⟨0, 1, by omega⟩
private def ratOne : RatQ := Quotient.mk preRatSetoid ⟨1, 1, by omega⟩

private def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => Quotient.mk preRatSetoid ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)
    (fun a₁ b₁ a₂ b₂ ha hb => by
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
                rw [Int.mul_comm b₁.den b₂.den, Int.mul_assoc, ← Int.mul_assoc a₁.den b₂.den b₁.den,
                    Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den a₁.den b₁.den, ← Int.mul_assoc]
      have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_comm a₂.den b₂.den, Int.mul_assoc, ← Int.mul_assoc a₁.den b₂.den a₂.den,
                    Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den a₁.den a₂.den, ← Int.mul_assoc]
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_comm a₁.den a₂.den, Int.mul_assoc, ← Int.mul_assoc b₁.den a₂.den a₁.den,
                    Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den b₁.den a₁.den,
                    Int.mul_comm b₁.den a₁.den, ← Int.mul_assoc]
      rw [t1, t2])

private def ratNeg : RatQ → RatQ :=
  Quotient.lift
    (fun a => Quotient.mk preRatSetoid ⟨-a.num, a.den, a.den_pos⟩)
    (fun a b h => by
      apply Quotient.sound
      change (-a.num) * b.den = (-b.num) * a.den
      change a.num * b.den = b.num * a.den at h
      rw [Int.neg_mul, Int.neg_mul, h])

private def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => Quotient.mk preRatSetoid ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)
    (fun a₁ b₁ a₂ b₂ ha hb => by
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

private def preRatInv (a : PreRat) : PreRat :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private def ratInv : RatQ → RatQ :=
  Quotient.lift
    (fun a => Quotient.mk preRatSetoid (preRatInv a))
    (fun a b h => by
      apply Quotient.sound
      change (preRatInv a).num * (preRatInv b).den = (preRatInv b).num * (preRatInv a).den
      change a.num * b.den = b.num * a.den at h
      have ha_pos := a.den_pos
      have hb_pos := b.den_pos
      unfold preRatInv
      by_cases ha1 : 0 < a.num
      · have hb1 : 0 < b.num := by
          have : 0 < a.num * b.den := Int.mul_pos ha1 hb_pos
          rw [h] at this
          exact Int.pos_of_mul_pos_left this (by omega)
        rw [dite_pos ha1, dite_pos hb1]
        dsimp only
        rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, h]
      · rw [dite_neg ha1]
        by_cases ha2 : a.num < 0
        · have hb1 : ¬ (0 < b.num) := by
            intro hbp
            have : 0 < b.num * a.den := Int.mul_pos hbp ha_pos
            rw [← h] at this
            have : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
            omega
          have hb2 : b.num < 0 := by
            have hneg : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
            rw [h] at hneg
            by_cases hbz : b.num = 0
            · rw [hbz, Int.zero_mul] at hneg; omega
            · omega
          rw [dite_pos ha2, dite_neg hb1, dite_pos hb2]
          dsimp only
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, h]
        · have haz : a.num = 0 := by omega
          have hbz : b.num = 0 := by
            rw [haz, Int.zero_mul] at h
            have hne : a.den ≠ 0 := by omega
            have h0 : b.num * a.den = 0 * a.den := by rw [← h, Int.zero_mul]
            exact Int.eq_of_mul_eq_mul_right hne h0
          have hb1 : ¬ (0 < b.num) := by omega
          have hb2 : ¬ (b.num < 0) := by omega
          rw [dite_neg ha2, dite_neg hb1, dite_neg hb2])

private def ratLe : RatQ → RatQ → Prop :=
  Quotient.lift₂
    (fun a b => a.num * b.den ≤ b.num * a.den)
    (fun a₁ b₁ a₂ b₂ ha hb => by
      change a₁.num * a₂.den = a₂.num * a₁.den at ha
      change b₁.num * b₂.den = b₂.num * b₁.den at hb
      apply propext
      have hpos1 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.den_pos b₂.den_pos
      have hpos2 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.den_pos b₁.den_pos
      have hl : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
        calc a₁.num * b₁.den * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
                rw [Int.mul_assoc, ← Int.mul_assoc b₁.den a₂.den b₂.den,
                    Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den b₁.den b₂.den, ← Int.mul_assoc]
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_comm b₁.den b₂.den, Int.mul_assoc, ← Int.mul_assoc a₁.den b₂.den b₁.den,
                    Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den a₁.den b₁.den, ← Int.mul_assoc]
      have hr : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
                rw [Int.mul_comm a₂.den b₂.den, Int.mul_assoc, ← Int.mul_assoc a₁.den b₂.den a₂.den,
                    Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den a₁.den a₂.den, ← Int.mul_assoc]
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
                rw [Int.mul_comm a₁.den a₂.den, Int.mul_assoc, ← Int.mul_assoc b₁.den a₂.den a₁.den,
                    Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den b₁.den a₁.den,
                    Int.mul_comm b₁.den a₁.den, ← Int.mul_assoc]
      constructor
      · intro h
        have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        rw [hl, hr] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos2
      · intro h
        have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        rw [← hl, ← hr] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos1)

instance : OrderedField RatQ where
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  le := ratLe
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
           (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
    have hd : a.den * (b.den * c.den) = a.den * b.den * c.den := (Int.mul_assoc a.den b.den c.den).symm
    rw [hd]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · exact Int.mul_assoc a.num b.den c.den
    · congr 1
      · rw [Int.mul_assoc b.num a.den c.den, Int.mul_comm a.den c.den, ← Int.mul_assoc b.num c.den a.den]
      · rw [Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
           (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
    simp
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change a.num * b.num * c.num * (a.den * (b.den * c.den)) =
           a.num * (b.num * c.num) * (a.den * b.den * c.den)
    rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change a.num * b.num * (b.den * a.den) = b.num * a.num * (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change 1 * a.num * a.den = a.num * (1 * a.den)
    simp
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change a.num * (b.num * c.den + c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
           (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
              a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
      rw [← Int.mul_assoc a.num b.num c.den, Int.mul_assoc (a.num * b.num) c.den,
          Int.mul_assoc (a.num * b.num) (a.den * c.den)]
      congr 1
      calc c.den * (a.den * b.den * (a.den * c.den))
          = c.den * ((a.den * b.den) * a.den * c.den) := by rw [← Int.mul_assoc (a.den * b.den) a.den c.den]
        _ = (a.den * c.den) * (a.den * (b.den * c.den)) := by
              rw [Int.mul_comm c.den ((a.den * b.den) * a.den * c.den),
                  Int.mul_assoc ((a.den * b.den) * a.den) c.den c.den,
                  Int.mul_assoc (a.den * b.den) a.den (c.den * c.den),
                  Int.mul_comm (a.den * b.den) (a.den * (c.den * c.den)),
                  Int.mul_assoc a.den (c.den * c.den) (a.den * b.den),
                  ← Int.mul_assoc (c.den * c.den) a.den b.den,
                  Int.mul_assoc c.den c.den a.den,
                  Int.mul_comm c.den a.den, ← Int.mul_assoc c.den a.den c.den,
                  Int.mul_assoc (c.den * a.den) c.den b.den,
                  Int.mul_comm c.den b.den, Int.mul_comm c.den a.den,
                  ← Int.mul_assoc a.den (a.den * c.den) (b.den * c.den),
                  Int.mul_comm a.den (a.den * c.den), Int.mul_assoc (a.den * c.den) a.den (b.den * c.den)]
    have t2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
              a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
      rw [← Int.mul_assoc a.num c.num b.den, Int.mul_assoc (a.num * c.num) b.den,
          Int.mul_assoc (a.num * c.num) (a.den * b.den)]
      congr 1
      calc b.den * (a.den * b.den * (a.den * c.den))
          = (a.den * b.den) * (b.den * (a.den * c.den)) := by
              rw [← Int.mul_assoc b.den (a.den * b.den) (a.den * c.den),
                  Int.mul_comm b.den (a.den * b.den), Int.mul_assoc (a.den * b.den) b.den (a.den * c.den)]
        _ = (a.den * b.den) * (a.den * (b.den * c.den)) := by
              rw [← Int.mul_assoc b.den a.den c.den, Int.mul_comm b.den a.den,
                  Int.mul_assoc a.den b.den c.den]
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have h' := Quotient.exact h
    change (0 : Int) * 1 = 1 * 1 at h'
    omega
  mul_inv_cancel := fun x => Quotient.inductionOn x fun a hne => by
    apply Quotient.sound
    change a.num * (preRatInv a).num * 1 = 1 * (a.den * (preRatInv a).den)
    have ha_ne : a.num ≠ 0 := by
      intro haz
      apply hne
      apply Quotient.sound
      change a.num * 1 = 0 * a.den
      rw [haz, Int.zero_mul, Int.zero_mul]
    unfold preRatInv
    by_cases h1 : 0 < a.num
    · rw [dite_pos h1]; dsimp only
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      rw [dite_neg h1, dite_pos h2]; dsimp only
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  le_refl := fun x => Quotient.inductionOn x fun a => Int.le_refl _
  le_antisymm := fun x y => Quotient.inductionOn₂ x y fun a b h1 h2 => by
    apply Quotient.sound
    exact Int.le_antisymm h1 h2
  le_trans := fun x y z => Quotient.inductionOn₃ x y z fun a b c h1 h2 => by
    have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (by have := c.den_pos; omega)
    have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
    have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    rw [hmid] at h1'
    have h3 : a.num * b.den * c.den ≤ c.num * b.den * a.den := Int.le_trans h1' h2'
    have hl : a.num * b.den * c.den = a.num * c.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
    have hr : c.num * b.den * a.den = c.num * a.den * b.den := by
      rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
    rw [hl, hr] at h3
    exact Int.le_of_mul_le_mul_right h3 b.den_pos
  le_total := fun x y => Quotient.inductionOn₂ x y fun a b => Int.le_total _ _
  add_le_add_left := fun x y z => Quotient.inductionOn₃ x y z fun a b c h => by
    change (c.num * a.den + a.num * c.den) * (c.den * b.den) ≤
           (c.num * b.den + b.num * c.den) * (c.den * a.den)
    rw [Int.add_mul, Int.add_mul]
    have hc_eq : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
      rw [Int.mul_assoc c.num a.den, Int.mul_assoc c.num b.den]
      congr 1
      rw [← Int.mul_assoc a.den c.den b.den, Int.mul_comm a.den c.den,
          Int.mul_assoc c.den a.den b.den, Int.mul_comm a.den b.den,
          ← Int.mul_assoc c.den b.den a.den, Int.mul_comm c.den b.den,
          Int.mul_assoc b.den c.den a.den]
    rw [hc_eq]
    have hpos : 0 ≤ c.den * c.den := by have := c.den_pos; exact Int.mul_nonneg (by omega) (by omega)
    have hmul : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h hpos
    have hl : a.num * c.den * (c.den * b.den) = a.num * b.den * (c.den * c.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c.den c.den b.den, Int.mul_comm (c.den * c.den) b.den,
          ← Int.mul_assoc]
    have hr : b.num * c.den * (c.den * a.den) = b.num * a.den * (c.den * c.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c.den c.den a.den, Int.mul_comm (c.den * c.den) a.den,
          ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.add_le_add_left hmul _
  mul_nonneg := fun x y => Quotient.inductionOn₂ x y fun a b ha hb => by
    change 0 * (a.den * b.den) ≤ a.num * b.num * 1
    change 0 * a.den ≤ a.num * 1 at ha
    change 0 * b.den ≤ b.num * 1 at hb
    simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb

/-- Concrete non-vacuous instantiation of the complete resolution over `RatQ`. -/
theorem open_problem_23_over_rationals (n : Nat) (hn : 0 < n) :
    (∃ (O P : NCPoint RatQ n 2) (L₁ L₂ : NCLine RatQ n),
      O ≠ P ∧ onLine L₁ O ∧ onLine L₁ P ∧ onLine L₂ O ∧ onLine L₂ P ∧
      ∃ Q : NCPoint RatQ n 2, onLine L₁ Q ∧ ¬ onLine L₂ Q)
    ∧
    ((n ≤ 2 ↔ ∀ (d : Nat) (P : NCPoint RatQ n d), ncSqDist P ncPtZero = ncZero → P = ncPtZero))
    ∧
    (3 ≤ n → ∀ {ι : Type} {F : ι → Type} [∀ s, OrderedField (F s)]
      (φ : RingHomToOrderedFieldProd RatQ n ι F),
      ¬ (∀ x y : NCRing RatQ n, φ.toFun x = φ.toFun y → x = y))
    ∧
    (∀ (d : Nat) (P Q : NCPoint RatQ n d),
      traceInner hn P Q = traceInner hn Q P ∧
      OrderedField.le OrderedField.zero (traceInner hn P P) ∧
      (traceInner hn P P = OrderedField.zero ↔ P = ncPtZero) ∧
      OrderedField.le
        (OrderedField.mul (traceInner hn P Q) (traceInner hn P Q))
        (OrderedField.mul (traceInner hn P P) (traceInner hn Q Q))) :=
  open_problem_23_complete_resolution (K := RatQ) n hn

end ConcreteRationals

end NCyclicNeutrosophicGeometry

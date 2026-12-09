/-
  Affine Euclidean Distance Critical Points of Probability Tensors
  ================================================================

  Resolution of Boege-Petrovic-Sturmfels Conjecture 20 (ISSAC 2022, arXiv:2112.10287)
  and Part 2, Problem 13 of Gesmundo (arXiv:2304.10570v1, "Geometry of Tensors:
  Open problems and research directions").

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace AffineEDProbabilityTensors

/-! ## Section 1: Ordered Fields from First Principles and Concrete Rational Instance -/

class OrderedField (F : Type) where
  zero : F
  one  : F
  add  : F → F → F
  neg  : F → F
  mul  : F → F → F
  inv  : F → F
  lt   : F → F → Prop
  le   : F → F → Prop
  add_comm        : ∀ a b : F, add a b = add b a
  add_assoc       : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add        : ∀ a : F, add zero a = a
  add_neg_self    : ∀ a : F, add a (neg a) = zero
  mul_comm        : ∀ a b : F, mul a b = mul b a
  mul_assoc       : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul         : ∀ a : F, mul one a = a
  left_distrib    : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one     : zero ≠ one
  mul_inv_cancel  : ∀ a : F, a ≠ zero → mul a (inv a) = one
  inv_zero        : inv zero = zero
  le_iff_lt_or_eq : ∀ a b : F, le a b ↔ lt a b ∨ a = b
  lt_irrefl       : ∀ a : F, ¬ lt a a
  lt_trans        : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_trichotomy   : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos         : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

section FieldOps

variable {F : Type} [OrderedField F]

@[reducible] def fzero : F := OrderedField.zero
@[reducible] def fone  : F := OrderedField.one
@[reducible] def fadd (a b : F) : F := OrderedField.add a b
@[reducible] def fneg (a : F) : F := OrderedField.neg a
@[reducible] def fsub (a b : F) : F := OrderedField.add a (OrderedField.neg b)
@[reducible] def fmul (a b : F) : F := OrderedField.mul a b
@[reducible] def finv (a : F) : F := OrderedField.inv a
@[reducible] def fdiv (a b : F) : F := OrderedField.mul a (OrderedField.inv b)
@[reducible] def flt (a b : F) : Prop := OrderedField.lt a b
@[reducible] def fle (a b : F) : Prop := OrderedField.le a b

scoped instance : Add F := ⟨fadd⟩
scoped instance : Neg F := ⟨fneg⟩
scoped instance : Sub F := ⟨fsub⟩
scoped instance : Mul F := ⟨fmul⟩
scoped instance : Div F := ⟨fdiv⟩
scoped instance : LT F  := ⟨flt⟩
scoped instance : LE F  := ⟨fle⟩

def fofNat : Nat → F
  | 0 => fzero
  | n + 1 => fofNat n + fone

scoped instance (n : Nat) : OfNat F n := ⟨fofNat n⟩

def fpow (a : F) : Nat → F
  | 0 => fone
  | n + 1 => fpow a n * a

scoped instance : HPow F Nat F := ⟨fpow⟩

-- Definitional bridges
theorem zero_def : (0 : F) = fzero := rfl
theorem one_def  : (1 : F) = fone  := OrderedField.zero_add fone
theorem two_def  : (2 : F) = fone + fone := by
  show OrderedField.add (OrderedField.add OrderedField.zero OrderedField.one) OrderedField.one =
       OrderedField.add OrderedField.one OrderedField.one
  rw [OrderedField.zero_add]

theorem le_iff_lt_or_eq (a b : F) : a ≤ b ↔ a < b ∨ a = b :=
  OrderedField.le_iff_lt_or_eq a b

theorem add_comm (a b : F) : a + b = b + a := OrderedField.add_comm a b
theorem add_assoc (a b c : F) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem zero_add (a : F) : (0 : F) + a = a := OrderedField.zero_add a
theorem add_zero (a : F) : a + (0 : F) = a := by rw [add_comm, zero_add]
theorem add_neg_self (a : F) : a + (-a) = (0 : F) := OrderedField.add_neg_self a
theorem neg_add_self (a : F) : (-a) + a = (0 : F) := by rw [add_comm, add_neg_self]
theorem mul_comm (a b : F) : a * b = b * a := OrderedField.mul_comm a b
theorem mul_assoc (a b c : F) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem one_mul (a : F) : (1 : F) * a = a := by rw [one_def]; exact OrderedField.one_mul a
theorem mul_one (a : F) : a * (1 : F) = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : F) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem sub_def (a b : F) : a - b = a + (-b) := rfl
theorem div_def (a b : F) : a / b = a * finv b := rfl

theorem add_left_cancel {a b c : F} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun x => (-c) + x) h
  rw [← add_assoc, ← add_assoc, neg_add_self, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : F} (h : a + b = (0 : F)) : b = -a := by
  apply add_left_cancel (c := a)
  rw [h, add_neg_self]

theorem neg_zero : (-(0 : F)) = (0 : F) :=
  (neg_unique (add_zero (0 : F))).symm

theorem neg_neg (a : F) : -(-a) = a :=
  (neg_unique (neg_add_self a)).symm

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := add_assoc _ _ _
    _ = a + (b + ((-b) + (-a))) := by rw [add_comm (-a) (-b)]
    _ = a + ((b + (-b)) + (-a)) := by rw [← add_assoc b (-b) (-a)]
    _ = a + ((0 : F) + (-a)) := by rw [add_neg_self]
    _ = a + (-a) := by rw [zero_add]
    _ = (0 : F) := add_neg_self a

theorem mul_zero (a : F) : a * (0 : F) = (0 : F) := by
  apply add_left_cancel (c := a * (0 : F))
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : F) : (0 : F) * a = (0 : F) := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  apply neg_unique
  rw [← left_distrib, add_neg_self, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : a - a = (0 : F) := add_neg_self a
theorem sub_zero (a : F) : a - (0 : F) = a := by rw [sub_def, neg_zero, add_zero]
theorem zero_sub (a : F) : (0 : F) - a = -a := zero_add (-a)

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_def, left_distrib, mul_neg, sub_def]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_def, right_distrib, neg_mul, sub_def]

theorem sub_eq_zero {a b : F} : a - b = (0 : F) ↔ a = b := by
  constructor
  · intro h
    apply add_right_cancel (c := -b)
    rw [← sub_def, h, add_neg_self]
  · intro h; rw [h]; exact sub_self b

theorem zero_ne_one : (0 : F) ≠ (1 : F) := by
  rw [zero_def, one_def]; exact OrderedField.zero_ne_one

theorem mul_inv_cancel {a : F} (ha : a ≠ (0 : F)) : a * finv a = (1 : F) := by
  rw [one_def]; exact OrderedField.mul_inv_cancel a ha

theorem inv_mul_cancel {a : F} (ha : a ≠ (0 : F)) : finv a * a = (1 : F) := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem mul_eq_zero {a b : F} (h : a * b = (0 : F)) : a = (0 : F) ∨ b = (0 : F) := by
  cases Classical.em (a = (0 : F)) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    calc b = (1 : F) * b := (one_mul b).symm
      _ = (finv a * a) * b := by rw [inv_mul_cancel ha]
      _ = finv a * (a * b) := mul_assoc _ _ _
      _ = finv a * (0 : F) := by rw [h]
      _ = (0 : F) := mul_zero _

theorem mul_ne_zero {a b : F} (ha : a ≠ (0 : F)) (hb : b ≠ (0 : F)) : a * b ≠ (0 : F) := by
  intro h
  rcases mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem div_mul_cancel {a b : F} (hb : b ≠ (0 : F)) : (a / b) * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : F} (hb : b ≠ (0 : F)) : (a * b) / b = a := by
  rw [div_def, mul_assoc, mul_inv_cancel hb, mul_one]

theorem mul_left_cancel {a b c : F} (hc : c ≠ (0 : F)) (h : c * a = c * b) : a = b := by
  have h1 : finv c * (c * a) = finv c * (c * b) := congrArg (fun x => finv c * x) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hc, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : F} (hc : c ≠ (0 : F)) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

-- Order lemmas
theorem le_refl (a : F) : a ≤ a :=
  (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b :=
  (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lt_irrefl (a : F) : ¬ (a < a) := OrderedField.lt_irrefl a
theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c := OrderedField.lt_trans a b c h1 h2
theorem lt_asymm {a b : F} (h : a < b) : ¬ (b < a) := fun h2 => lt_irrefl a (lt_trans h h2)
theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := fun heq => lt_irrefl a (heq ▸ h)
theorem ne_of_gt {a b : F} (h : b < a) : a ≠ b := fun heq => lt_irrefl a (heq ▸ h)

theorem le_trans {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [le_iff_lt_or_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [le_iff_lt_or_eq] at h1
  rcases h1 with h1 | rfl
  · exact lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [le_iff_lt_or_eq] at h2
  rcases h2 with h2 | rfl
  · exact lt_trans h1 h2
  · exact h1

theorem le_antisymm {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rw [le_iff_lt_or_eq] at h1 h2
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact False.elim (lt_asymm h1 h2)
    · exact h2.symm
  · exact h1

theorem not_lt_of_le {a b : F} (h : a ≤ b) : ¬ (b < a) :=
  fun hlt => lt_irrefl a (lt_of_le_of_lt h hlt)

theorem add_lt_add_left {a b : F} (c : F) (h : a < b) : c + a < c + b :=
  OrderedField.add_lt_add_left a b c h

theorem add_lt_add_right {a b : F} (c : F) (h : a < b) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left c h

theorem add_le_add_left {a b : F} (c : F) (h : a ≤ b) : c + a ≤ c + b := by
  rw [le_iff_lt_or_eq] at h ⊢
  rcases h with h | rfl
  · exact Or.inl (add_lt_add_left c h)
  · exact Or.inr rfl

theorem add_le_add_right {a b : F} (c : F) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left c h

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right c h1) (add_lt_add_left b h2)

theorem add_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem add_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h := add_lt_add ha hb; rw [add_zero] at h; exact h

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h := lt_of_le_of_lt (add_le_add_right (0 : F) ha) (add_lt_add_left a hb)
  rw [add_zero] at h; exact h

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : (0 : F) < a) (hb : (0 : F) ≤ b) : (0 : F) < a + b := by
  rw [add_comm]; exact add_pos_of_nonneg_of_pos hb ha

theorem neg_pos_of_neg {a : F} (ha : a < (0 : F)) : (0 : F) < -a := by
  have h := add_lt_add_left (-a) ha
  rw [neg_add_self, add_zero] at h; exact h

theorem neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < (0 : F) := by
  have h := add_lt_add_left (-a) ha
  rw [add_zero, neg_add_self] at h; exact h

theorem sub_pos {a b : F} : (0 : F) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right b h
    rw [zero_add, sub_def, add_assoc, neg_add_self, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right (-b) h
    rw [add_neg_self] at h1; exact h1

theorem sub_nonneg {a b : F} : (0 : F) ≤ a - b ↔ b ≤ a := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, sub_pos]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h.symm).symm
  · rintro (h | h)
    · exact Or.inl h
    · rw [h]; exact Or.inr (sub_self a).symm

theorem mul_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedField.mul_pos a b ha hb

theorem sq_pos {a : F} (ha : a ≠ (0 : F)) : (0 : F) < a * a := by
  rcases OrderedField.lt_trichotomy (0 : F) a with h | h | h
  · exact mul_pos h h
  · exact False.elim (ha h.symm)
  · rw [← neg_mul_neg]; exact mul_pos (neg_pos_of_neg h) (neg_pos_of_neg h)

theorem sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  cases Classical.em (a = (0 : F)) with
  | inl h => rw [h, mul_zero]; exact le_refl (0 : F)
  | inr h => exact le_of_lt (sq_pos h)

theorem zero_lt_one : (0 : F) < (1 : F) := by
  have h := sq_pos (zero_ne_one (F := F)).symm
  rw [mul_one] at h; exact h

theorem mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  rw [le_iff_lt_or_eq] at ha hb
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact le_of_lt (mul_pos ha hb)
    · rw [mul_zero]; exact le_refl (0 : F)
  · rw [zero_mul]; exact le_refl (0 : F)

theorem mul_lt_mul_of_pos_left {a b c : F} (hc : (0 : F) < c) (h : a < b) : c * a < c * b := by
  rw [← sub_pos, ← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : F} (hc : (0 : F) < c) (h : a < b) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hc h

theorem mul_le_mul_of_nonneg_left {a b c : F} (hc : (0 : F) ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  rw [← sub_nonneg, ← mul_sub]; exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (hc : (0 : F) ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hc h

theorem inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < finv a := by
  rcases OrderedField.lt_trichotomy (0 : F) (finv a) with h | h | h
  · exact h
  · exfalso
    have h1 := mul_inv_cancel (ne_of_gt ha)
    rw [← h, mul_zero] at h1
    exact zero_ne_one h1
  · exfalso
    have hp : (0 : F) < a * (-finv a) := mul_pos ha (neg_pos_of_neg h)
    rw [mul_neg, mul_inv_cancel (ne_of_gt ha)] at hp
    exact lt_asymm zero_lt_one (by
      have := neg_lt_zero_of_pos hp; rw [neg_neg] at this; exact this)

theorem div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b :=
  mul_pos ha (inv_pos hb)

theorem fofNat_pos {n : Nat} (hn : 0 < n) : (0 : F) < fofNat n := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      change (0 : F) < (0 : F) + fone
      rw [zero_add, ← one_def]; exact zero_lt_one
    | succ m =>
      change (0 : F) < fofNat (m + 1) + fone
      rw [← one_def]
      exact add_pos (ih (Nat.zero_lt_succ m)) zero_lt_one

theorem fofNat_ne_zero {n : Nat} (hn : 0 < n) : (fofNat n : F) ≠ (0 : F) :=
  ne_of_gt (fofNat_pos hn)

theorem nat_pos (n : Nat) (hn : 0 < n) : (0 : F) < OfNat.ofNat n :=
  fofNat_pos hn

theorem nat_ne_zero (n : Nat) (hn : 0 < n) : (OfNat.ofNat n : F) ≠ (0 : F) :=
  fofNat_ne_zero hn

theorem fofNat_add (m n : Nat) : (fofNat (m + n) : F) = fofNat m + fofNat n := by
  induction n with
  | zero => change fofNat m = fofNat m + (0 : F); rw [add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change fofNat (m + k) + fone = fofNat m + (fofNat k + fone)
    rw [ih, add_assoc]

theorem fofNat_mul (m n : Nat) : (fofNat (m * n) : F) = fofNat m * fofNat n := by
  induction n with
  | zero => change (0 : F) = fofNat m * (0 : F); rw [mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, fofNat_add]
    change fofNat (m * k) + fofNat m = fofNat m * (fofNat k + fone)
    rw [left_distrib, ← one_def, mul_one, ih]

theorem fofNat_pow (m n : Nat) : (fofNat (m ^ n) : F) = (fofNat m) ^ n := by
  induction n with
  | zero => exact one_def
  | succ k ih =>
    rw [Nat.pow_succ, fofNat_mul, ih]; rfl

theorem fofNat_lt {m n : Nat} (h : m < n) : (fofNat m : F) < fofNat n := by
  have hk : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rcases hk with ⟨k, rfl⟩
  rw [fofNat_add]
  have h1 := add_lt_add_left (fofNat m) (fofNat_pos (F := F) (Nat.zero_lt_succ k))
  rw [add_zero] at h1; exact h1

theorem nat_lt (m n : Nat) (h : m < n) : (OfNat.ofNat m : F) < OfNat.ofNat n :=
  fofNat_lt h

theorem pow_pos {a : F} (ha : (0 : F) < a) (n : Nat) : (0 : F) < a ^ n := by
  induction n with
  | zero => change (0 : F) < fone; rw [← one_def]; exact zero_lt_one
  | succ k ih => exact mul_pos ih ha

theorem pow_nonneg {a : F} (ha : (0 : F) ≤ a) (n : Nat) : (0 : F) ≤ a ^ n := by
  induction n with
  | zero => change (0 : F) ≤ fone; rw [← one_def]; exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih ha

theorem pow_mul_distr (a b : F) (n : Nat) : (a * b) ^ n = (a ^ n) * (b ^ n) := by
  induction n with
  | zero => change fone = fone * fone; rw [← one_def, mul_one]
  | succ k ih =>
    change ((a * b) ^ k) * (a * b) = ((a ^ k) * a) * ((b ^ k) * b)
    rw [ih]
    calc ((a ^ k) * (b ^ k)) * (a * b)
        = (a ^ k) * ((b ^ k) * (a * b)) := mul_assoc _ _ _
      _ = (a ^ k) * (((b ^ k) * a) * b) := by rw [← mul_assoc (b ^ k) a b]
      _ = (a ^ k) * ((a * (b ^ k)) * b) := by rw [mul_comm (b ^ k) a]
      _ = (a ^ k) * (a * ((b ^ k) * b)) := by rw [mul_assoc a (b ^ k) b]
      _ = ((a ^ k) * a) * ((b ^ k) * b) := (mul_assoc _ _ _).symm

def fofInt : Int → F
  | Int.ofNat n => fofNat n
  | Int.negSucc n => -(fofNat (n + 1))

scoped instance : NatCast F := ⟨fofNat⟩
scoped instance : IntCast F := ⟨fofInt⟩
scoped instance : SMul Nat F := ⟨fun n a => fofNat n * a⟩
scoped instance : SMul Int F := ⟨fun i a => fofInt i * a⟩

theorem fofInt_neg (i : Int) : (fofInt (-i) : F) = -(fofInt i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ k =>
      change fofInt (Int.negSucc k) = -(fofNat (k + 1))
      rfl
  | negSucc n =>
    change (fofNat (n + 1) : F) = -(-(fofNat (n + 1)))
    exact (neg_neg _).symm

scoped instance : Lean.Grind.CommRing F where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero _ := one_def.symm
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change fofNat n + fone = fofNat n + (1 : F)
    rw [one_def]
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := neg_add_self
  sub_eq_add_neg := sub_def
  neg_zsmul i a := by
    change fofInt (-i) * a = -(fofInt i * a)
    rw [fofInt_neg, neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := fofInt_neg
  mul_comm := mul_comm

end FieldOps

/-! ### Concrete Construction of the Rational Field `Rat0` -/

structure RatRaw where
  num : Int
  den : Nat
  hden : 0 < den

def ratEquiv (a b : RatRaw) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem ratEquiv_refl (a : RatRaw) : ratEquiv a a := rfl
theorem ratEquiv_symm {a b : RatRaw} (h : ratEquiv a b) : ratEquiv b a := h.symm

theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  change (0 : Int) < (n : Int); omega

theorem int_ofNat_ne_zero {n : Nat} (h : 0 < n) : Int.ofNat n ≠ 0 := by
  have := int_ofNat_pos h; omega

theorem int_ofNat_natAbs_pos {z : Int} (h : 0 ≤ z) : Int.ofNat z.natAbs = z := by
  change (z.natAbs : Int) = z; omega

theorem int_ofNat_natAbs_neg {z : Int} (h : z ≤ 0) : Int.ofNat z.natAbs = -z := by
  change (z.natAbs : Int) = -z; omega

theorem ratEquiv_trans {a b c : RatRaw} (h1 : ratEquiv a b) (h2 : ratEquiv b c) : ratEquiv a c := by
  unfold ratEquiv at *
  have hb : Int.ofNat b.den ≠ 0 := int_ofNat_ne_zero b.hden
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den =
              c.num * Int.ofNat a.den * Int.ofNat b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

def ratSetoid : Setoid RatRaw where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

def Rat0 : Type := Quotient ratSetoid

def ratRawZero : RatRaw := ⟨0, 1, Nat.zero_lt_one⟩
def ratRawOne  : RatRaw := ⟨1, 1, Nat.zero_lt_one⟩

def ratRawAdd (a b : RatRaw) : RatRaw :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
   Nat.mul_pos a.hden b.hden⟩

def ratRawNeg (a : RatRaw) : RatRaw := ⟨-a.num, a.den, a.hden⟩

def ratRawMul (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def ratRawInv (a : RatRaw) : RatRaw :=
  if h : a.num = 0 then ratRawZero
  else if 0 < a.num then
    ⟨Int.ofNat a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-(Int.ofNat a.den), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def ratRawLt (a b : RatRaw) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

theorem int_ofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem ratRawAdd_wd {a a' b b' : RatRaw} (ha : ratEquiv a a') (hb : ratEquiv b b') :
    ratEquiv (ratRawAdd a b) (ratRawAdd a' b') := by
  unfold ratEquiv ratRawAdd at *
  simp only [int_ofNat_mul]
  grind

theorem ratRawNeg_wd {a a' : RatRaw} (ha : ratEquiv a a') :
    ratEquiv (ratRawNeg a) (ratRawNeg a') := by
  unfold ratEquiv ratRawNeg at *; grind

theorem ratRawMul_wd {a a' b b' : RatRaw} (ha : ratEquiv a a') (hb : ratEquiv b b') :
    ratEquiv (ratRawMul a b) (ratRawMul a' b') := by
  unfold ratEquiv ratRawMul at *
  simp only [int_ofNat_mul]
  grind

theorem ratRawInv_wd {a a' : RatRaw} (ha : ratEquiv a a') :
    ratEquiv (ratRawInv a) (ratRawInv a') := by
  unfold ratEquiv at ha
  have hda : (0 : Int) < Int.ofNat a.den := int_ofNat_pos a.hden
  have hda' : (0 : Int) < Int.ofNat a'.den := int_ofNat_pos a'.hden
  unfold ratRawInv
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      rw [h0, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · omega
    simp [h0, h0', ratEquiv]
  · have h0' : a'.num ≠ 0 := by
      intro h; rw [h, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h1 | h1
      · exact h0 h1
      · omega
    by_cases hp : 0 < a.num
    · have hp' : 0 < a'.num := by
        have hpos : 0 < a.num * Int.ofNat a'.den := Int.mul_pos hp hda'
        rw [ha] at hpos
        exact Classical.byContradiction fun hle => by
          have hnp : a'.num * Int.ofNat a.den ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [h0, h0', hp, hp', ↓reduceDIte, ratEquiv]
      have hna : Int.ofNat a.num.natAbs = a.num := int_ofNat_natAbs_pos (by omega)
      have hna' : Int.ofNat a'.num.natAbs = a'.num := int_ofNat_natAbs_pos (by omega)
      grind
    · have hp' : ¬ (0 < a'.num) := by
        intro hpos'
        have h1 : 0 < a'.num * Int.ofNat a.den := Int.mul_pos hpos' hda
        rw [← ha] at h1
        have h2 : a.num * Int.ofNat a'.den ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      simp only [h0, h0', hp, hp', ↓reduceDIte, ratEquiv]
      have hna : Int.ofNat a.num.natAbs = -a.num := int_ofNat_natAbs_neg (by omega)
      have hna' : Int.ofNat a'.num.natAbs = -a'.num := int_ofNat_natAbs_neg (by omega)
      grind

theorem ratRawLt_wd {a a' b b' : RatRaw} (ha : ratEquiv a a') (hb : ratEquiv b b') :
    ratRawLt a b ↔ ratRawLt a' b' := by
  unfold ratRawLt ratEquiv at *
  have hpos1 : (0 : Int) < Int.ofNat a'.den * Int.ofNat b'.den :=
    Int.mul_pos (int_ofNat_pos a'.hden) (int_ofNat_pos b'.hden)
  have hpos2 : (0 : Int) < Int.ofNat a.den * Int.ofNat b.den :=
    Int.mul_pos (int_ofNat_pos a.hden) (int_ofNat_pos b.hden)
  have heqL : (a.num * Int.ofNat b.den) * (Int.ofNat a'.den * Int.ofNat b'.den) =
              (a'.num * Int.ofNat b'.den) * (Int.ofNat a.den * Int.ofNat b.den) := by grind
  have heqR : (b.num * Int.ofNat a.den) * (Int.ofNat a'.den * Int.ofNat b'.den) =
              (b'.num * Int.ofNat a'.den) * (Int.ofNat a.den * Int.ofNat b.den) := by grind
  constructor
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h hpos1
    rw [heqL, heqR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hpos2)
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h hpos2
    rw [← heqL, ← heqR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt hpos1)

def rat0Zero : Rat0 := Quotient.mk ratSetoid ratRawZero
def rat0One  : Rat0 := Quotient.mk ratSetoid ratRawOne
def rat0Add  : Rat0 → Rat0 → Rat0 :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (ratRawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (ratRawAdd_wd ha hb))
def rat0Neg  : Rat0 → Rat0 :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (ratRawNeg a))
    (fun _ _ ha => Quotient.sound (ratRawNeg_wd ha))
def rat0Mul  : Rat0 → Rat0 → Rat0 :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (ratRawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (ratRawMul_wd ha hb))
def rat0Inv  : Rat0 → Rat0 :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (ratRawInv a))
    (fun _ _ ha => Quotient.sound (ratRawInv_wd ha))
def rat0Lt   : Rat0 → Rat0 → Prop :=
  Quotient.lift₂ ratRawLt (fun _ _ _ _ ha hb => propext (ratRawLt_wd ha hb))
def rat0Le (x y : Rat0) : Prop := rat0Lt x y ∨ x = y

instance : OrderedField Rat0 where
  zero := rat0Zero
  one  := rat0One
  add  := rat0Add
  neg  := rat0Neg
  mul  := rat0Mul
  inv  := rat0Inv
  lt   := rat0Lt
  le   := rat0Le
  add_comm x y := by
    refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
    show ratEquiv (ratRawAdd a b) (ratRawAdd b a)
    unfold ratEquiv ratRawAdd; simp only [int_ofNat_mul]; grind
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
    show ratEquiv (ratRawAdd (ratRawAdd a b) c) (ratRawAdd a (ratRawAdd b c))
    unfold ratEquiv ratRawAdd; simp only [int_ofNat_mul]; grind
  zero_add x := by
    refine Quotient.inductionOn x fun a => Quotient.sound ?_
    show ratEquiv (ratRawAdd ratRawZero a) a
    unfold ratEquiv ratRawAdd ratRawZero; simp only [int_ofNat_mul]; grind
  add_neg_self x := by
    refine Quotient.inductionOn x fun a => Quotient.sound ?_
    show ratEquiv (ratRawAdd a (ratRawNeg a)) ratRawZero
    unfold ratEquiv ratRawAdd ratRawNeg ratRawZero; simp only [int_ofNat_mul]; grind
  mul_comm x y := by
    refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
    show ratEquiv (ratRawMul a b) (ratRawMul b a)
    unfold ratEquiv ratRawMul; simp only [int_ofNat_mul]; grind
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
    show ratEquiv (ratRawMul (ratRawMul a b) c) (ratRawMul a (ratRawMul b c))
    unfold ratEquiv ratRawMul; simp only [int_ofNat_mul]; grind
  one_mul x := by
    refine Quotient.inductionOn x fun a => Quotient.sound ?_
    show ratEquiv (ratRawMul ratRawOne a) a
    unfold ratEquiv ratRawMul ratRawOne; simp only [int_ofNat_mul]; grind
  left_distrib x y z := by
    refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
    show ratEquiv (ratRawMul a (ratRawAdd b c)) (ratRawAdd (ratRawMul a b) (ratRawMul a c))
    unfold ratEquiv ratRawMul ratRawAdd; simp only [int_ofNat_mul]; grind
  zero_ne_one := by
    intro h
    have heq : ratEquiv ratRawZero ratRawOne := Quotient.exact h
    unfold ratEquiv ratRawZero ratRawOne at heq
    exact absurd heq (by decide)
  mul_inv_cancel x hx := by
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    apply Quotient.sound
    have hnum : a.num ≠ 0 := by
      intro h0
      apply ha; apply Quotient.sound
      show ratEquiv a ratRawZero; unfold ratEquiv ratRawZero; simp [h0]
    show ratEquiv (ratRawMul a (ratRawInv a)) ratRawOne
    unfold ratEquiv ratRawMul ratRawInv ratRawOne
    by_cases hp : 0 < a.num
    · simp only [hnum, hp, ↓reduceDIte, int_ofNat_mul]
      have hna : Int.ofNat a.num.natAbs = a.num := int_ofNat_natAbs_pos (by omega)
      grind
    · simp only [hnum, hp, ↓reduceDIte, int_ofNat_mul]
      have hna : Int.ofNat a.num.natAbs = -a.num := int_ofNat_natAbs_neg (by omega)
      grind
  inv_zero := by
    apply Quotient.sound
    show ratEquiv (ratRawInv ratRawZero) ratRawZero
    unfold ratRawInv ratRawZero ratEquiv; simp
  le_iff_lt_or_eq _ _ := Iff.rfl
  lt_irrefl x := by
    refine Quotient.inductionOn x fun a h => ?_
    exact Int.lt_irrefl _ h
  lt_trans x y z := by
    refine Quotient.inductionOn₃ x y z fun a b c h1 h2 => ?_
    show ratRawLt a c
    unfold ratRawLt at *
    have hda : (0 : Int) < Int.ofNat a.den := int_ofNat_pos a.hden
    have hdb : (0 : Int) < Int.ofNat b.den := int_ofNat_pos b.hden
    have hdc : (0 : Int) < Int.ofNat c.den := int_ofNat_pos c.hden
    have hm1 := Int.mul_lt_mul_of_pos_right h1 hdc
    have hm2 := Int.mul_lt_mul_of_pos_right h2 hda
    have ht : a.num * Int.ofNat c.den * Int.ofNat b.den <
              c.num * Int.ofNat a.den * Int.ofNat b.den := by grind
    exact Int.lt_of_mul_lt_mul_right ht (Int.le_of_lt hdb)
  lt_trichotomy x y := by
    refine Quotient.inductionOn₂ x y fun a b => ?_
    rcases Int.lt_trichotomy (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left x y z := by
    refine Quotient.inductionOn₃ x y z fun a b c h => ?_
    show ratRawLt (ratRawAdd c a) (ratRawAdd c b)
    unfold ratRawLt ratRawAdd at *
    simp only [int_ofNat_mul]
    have hpos : (0 : Int) < Int.ofNat c.den * Int.ofNat c.den :=
      Int.mul_pos (int_ofNat_pos c.hden) (int_ofNat_pos c.hden)
    have hm := Int.mul_lt_mul_of_pos_right h hpos
    grind
  mul_pos x y := by
    refine Quotient.inductionOn₂ x y fun a b ha hb => ?_
    show ratRawLt ratRawZero (ratRawMul a b)
    have ha' : (0 : Int) < a.num := by
      change ratRawLt ratRawZero a at ha
      unfold ratRawLt ratRawZero at ha
      simp only [Int.zero_mul] at ha
      change (0 : Int) < a.num * 1 at ha
      omega
    have hb' : (0 : Int) < b.num := by
      change ratRawLt ratRawZero b at hb
      unfold ratRawLt ratRawZero at hb
      simp only [Int.zero_mul] at hb
      change (0 : Int) < b.num * 1 at hb
      omega
    unfold ratRawLt ratRawZero ratRawMul
    simp only [Int.zero_mul]
    change (0 : Int) < a.num * b.num * 1
    rw [Int.mul_one]
    exact Int.mul_pos ha' hb'

/-! ## Section 2: Global Algebraic Isomorphism of the Affine Segre Slice -/

section SegreSlice

variable {F : Type} [OrderedField F]

def bernoulli (q : F) (b : Bool) : F :=
  if b then 1 - q else q

def segreParam2 (q1 q2 : F) (i j : Bool) : F :=
  bernoulli q1 i * bernoulli q2 j

def segreParam3 (q1 q2 q3 : F) (i j k : Bool) : F :=
  bernoulli q1 i * bernoulli q2 j * bernoulli q3 k

def prodFin : (d : Nat) → (Fin d → F) → F
  | 0, _ => 1
  | d + 1, f => f ⟨0, Nat.zero_lt_succ d⟩ * prodFin d (fun i => f i.succ)

def segreParamD (d : Nat) (q : Fin d → F) (idx : Fin d → Bool) : F :=
  prodFin d (fun k => bernoulli (q k) (idx k))

def sumBoolCube : (d : Nat) → ((Fin d → Bool) → F) → F
  | 0, f => f (fun i => Fin.elim0 i)
  | d + 1, f =>
    sumBoolCube d (fun idx => f (Fin.cases false idx)) +
    sumBoolCube d (fun idx => f (Fin.cases true idx))

theorem sumBoolCube_add (d : Nat) (f g : (Fin d → Bool) → F) :
    sumBoolCube d (fun idx => f idx + g idx) = sumBoolCube d f + sumBoolCube d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolCube]
    rw [ih, ih]
    grind

theorem sumBoolCube_sub (d : Nat) (f g : (Fin d → Bool) → F) :
    sumBoolCube d (fun idx => f idx - g idx) = sumBoolCube d f - sumBoolCube d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolCube]
    rw [ih, ih]
    grind

theorem sumBoolCube_mul_left (d : Nat) (c : F) (f : (Fin d → Bool) → F) :
    sumBoolCube d (fun idx => c * f idx) = c * sumBoolCube d f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolCube]
    rw [ih, ih]
    grind

theorem sumBoolCube_prod (d : Nat) (g : Fin d → Bool → F) :
    sumBoolCube d (fun idx => prodFin d (fun k => g k (idx k))) =
    prodFin d (fun k => g k false + g k true) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [sumBoolCube, prodFin, Fin.cases_succ]
    have h0f : ∀ idx : Fin d → Bool, Fin.cases false idx ⟨0, Nat.zero_lt_succ d⟩ = false := fun _ => rfl
    have h0t : ∀ idx : Fin d → Bool, Fin.cases true idx ⟨0, Nat.zero_lt_succ d⟩ = true := fun _ => rfl
    simp only [h0f, h0t]
    rw [sumBoolCube_mul_left, sumBoolCube_mul_left, ih]
    grind

theorem segreParamD_sum_one (d : Nat) (q : Fin d → F) :
    sumBoolCube d (segreParamD d q) = 1 := by
  unfold segreParamD
  rw [sumBoolCube_prod]
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [prodFin]
    rw [ih (fun i => q i.succ)]
    unfold bernoulli
    simp only [Bool.false_eq_true, ↓reduceIte]
    grind

theorem segreParam2_sum_one (q1 q2 : F) :
    segreParam2 q1 q2 false false + segreParam2 q1 q2 false true +
    segreParam2 q1 q2 true false + segreParam2 q1 q2 true true = 1 := by
  unfold segreParam2 bernoulli; simp only [Bool.false_eq_true, ↓reduceIte]; grind

theorem segreParam2_marginals (q1 q2 : F) :
    segreParam2 q1 q2 false false + segreParam2 q1 q2 false true = q1 ∧
    segreParam2 q1 q2 false false + segreParam2 q1 q2 true false = q2 := by
  unfold segreParam2 bernoulli; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨by grind, by grind⟩

theorem segreParam3_sum_one (q1 q2 q3 : F) :
    segreParam3 q1 q2 q3 false false false + segreParam3 q1 q2 q3 false false true +
    segreParam3 q1 q2 q3 false true false  + segreParam3 q1 q2 q3 false true true +
    segreParam3 q1 q2 q3 true false false  + segreParam3 q1 q2 q3 true false true +
    segreParam3 q1 q2 q3 true true false   + segreParam3 q1 q2 q3 true true true = 1 := by
  unfold segreParam3 bernoulli; simp only [Bool.false_eq_true, ↓reduceIte]; grind

theorem segreParam3_marginals (q1 q2 q3 : F) :
    (segreParam3 q1 q2 q3 false false false + segreParam3 q1 q2 q3 false false true +
     segreParam3 q1 q2 q3 false true false  + segreParam3 q1 q2 q3 false true true = q1) ∧
    (segreParam3 q1 q2 q3 false false false + segreParam3 q1 q2 q3 false false true +
     segreParam3 q1 q2 q3 true false false  + segreParam3 q1 q2 q3 true false true = q2) ∧
    (segreParam3 q1 q2 q3 false false false + segreParam3 q1 q2 q3 false true false +
     segreParam3 q1 q2 q3 true false false  + segreParam3 q1 q2 q3 true true false = q3) := by
  unfold segreParam3 bernoulli; simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨by grind, by grind, by grind⟩

end SegreSlice

/-! ## Section 3: Theorem 1 — Conjecture 20 Holds for All 2×2 Probability Matrices -/

section Case2x2

variable {F : Type} [OrderedField F]

structure Mat2 (F : Type) where
  u00 : F
  u01 : F
  u10 : F
  u11 : F

structure ProbMat2 (F : Type) [OrderedField F] extends Mat2 F where
  h00  : (0 : F) ≤ u00
  h01  : (0 : F) ≤ u01
  h10  : (0 : F) ≤ u10
  h11  : (0 : F) ≤ u11
  hsum : u00 + u01 + u10 + u11 = 1

def distSq2 (U : Mat2 F) (q1 q2 : F) : F :=
  (q1 * q2 - U.u00) ^ 2 + (q1 * (1 - q2) - U.u01) ^ 2 +
  ((1 - q1) * q2 - U.u10) ^ 2 + ((1 - q1) * (1 - q2) - U.u11) ^ 2

def grad2_q1 (U : Mat2 F) (q1 q2 : F) : F :=
  2 * ((q1 * q2 - U.u00) * q2 + (q1 * (1 - q2) - U.u01) * (1 - q2) -
       ((1 - q1) * q2 - U.u10) * q2 - ((1 - q1) * (1 - q2) - U.u11) * (1 - q2))

def grad2_q2 (U : Mat2 F) (q1 q2 : F) : F :=
  2 * ((q1 * q2 - U.u00) * q1 - (q1 * (1 - q2) - U.u01) * q1 +
       ((1 - q1) * q2 - U.u10) * (1 - q1) - ((1 - q1) * (1 - q2) - U.u11) * (1 - q1))

def isCrit2 (U : Mat2 F) (q1 q2 : F) : Prop :=
  grad2_q1 U q1 q2 = 0 ∧ grad2_q2 U q1 q2 = 0

def whA (U : Mat2 F) : F := U.u00 + U.u01 - U.u10 - U.u11
def whB (U : Mat2 F) : F := U.u00 - U.u01 + U.u10 - U.u11
def whC (U : Mat2 F) : F := U.u00 - U.u01 - U.u10 + U.u11

theorem grad2_wh_eq (U : Mat2 F) (q1 q2 : F) :
    grad2_q1 U q1 q2 = (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) - (whA U + whC U * (2 * q2 - 1)) ∧
    grad2_q2 U q1 q2 = (2 * q2 - 1) * (1 + (2 * q1 - 1) ^ 2) - (whB U + whC U * (2 * q1 - 1)) := by
  unfold grad2_q1 grad2_q2 whA whB whC
  exact ⟨by grind, by grind⟩

def elimPoly2 (a b c Y : F) : F :=
  Y ^ 5 - b * Y ^ 4 + 2 * Y ^ 3 + (a * c - 2 * b) * Y ^ 2 + (1 + a ^ 2 - c ^ 2) * Y - (b + a * c)

def elimPoly2Deriv (a b c Y : F) : F :=
  5 * Y ^ 4 - 4 * b * Y ^ 3 + 6 * Y ^ 2 + 2 * (a * c - 2 * b) * Y + (1 + a ^ 2 - c ^ 2)

theorem crit2_implies_elimPoly2 (U : Mat2 F) {q1 q2 : F} (h : isCrit2 U q1 q2) :
    elimPoly2 (whA U) (whB U) (whC U) (2 * q2 - 1) = 0 ∧
    (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) = whA U + whC U * (2 * q2 - 1) := by
  rcases h with ⟨h1, h2⟩
  have hwh := grad2_wh_eq U q1 q2
  rw [hwh.1] at h1
  rw [hwh.2] at h2
  have hx : (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) = whA U + whC U * (2 * q2 - 1) :=
    sub_eq_zero.mp h1
  have hy : (2 * q2 - 1) * (1 + (2 * q1 - 1) ^ 2) = whB U + whC U * (2 * q1 - 1) :=
    sub_eq_zero.mp h2
  refine ⟨?_, hx⟩
  unfold elimPoly2
  grind

theorem elimPoly2_taylor (a b c m d : F) :
    elimPoly2 a b c (m + d) - elimPoly2 a b c (m - d) =
    2 * d * (elimPoly2Deriv a b c m + 2 * (5 * m ^ 2 - 2 * b * m + 1) * d ^ 2 + d ^ 4) := by
  unfold elimPoly2 elimPoly2Deriv
  grind

-- Helper: nonnegativity of elimPoly2Deriv for Y >= 0 and a >= c
private theorem elimPoly2Deriv_nonneg_pos_ge {a b c Y : F}
    (hY : (0 : F) ≤ Y)
    (hac : c ≤ a)
    (ha_lo : -1 ≤ a) (ha_hi : a ≤ 1)
    (_hb_lo : -1 ≤ b) (hb_hi : b ≤ 1)
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1)
    (hb_face : b ≤ 1 + c - a) :
    (0 : F) ≤ elimPoly2Deriv a b c Y := by
  have h2pos : (0 : F) < 2 := nat_pos 2 (by omega)
  have h2ne : (2 : F) ≠ 0 := ne_of_gt h2pos
  -- Case 1: 1 <= Y
  rcases OrderedField.lt_trichotomy (1 : F) Y with hY1 | hY1 | hY1
  · -- Y > 1: use |a|, |b|, |c| <= 1
    have hY_pos : (0 : F) < Y := lt_trans zero_lt_one hY1
    have hYm1 : (0 : F) ≤ Y - 1 := le_of_lt (sub_pos.mpr hY1)
    have h1mb : (0 : F) ≤ 1 - b := sub_nonneg.mpr hb_hi
    have h1_ac : (0 : F) ≤ 1 + a * c := by
      have h1 : (0 : F) ≤ (1 + a) * (1 + c) := mul_nonneg (by
        have := add_le_add_left (1 : F) ha_lo; rw [add_neg_self] at this; exact this) (by
        have := add_le_add_left (1 : F) hc_lo; rw [add_neg_self] at this; exact this)
      have h2 : (0 : F) ≤ (1 - a) * (1 - c) := mul_nonneg (sub_nonneg.mpr ha_hi) (sub_nonneg.mpr hc_hi)
      have hsum : (0 : F) ≤ (1 + a) * (1 + c) + (1 - a) * (1 - c) := add_nonneg h1 h2
      have heq : (1 + a) * (1 + c) + (1 - a) * (1 - c) = 2 * (1 + a * c) := by grind
      rw [heq] at hsum
      have hdiv := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos h2pos)) hsum
      rw [mul_zero, ← mul_assoc, inv_mul_cancel h2ne, one_mul] at hdiv
      exact hdiv
    have h1_c2 : (0 : F) ≤ 1 - c ^ 2 := by
      have h1 : (0 : F) ≤ (1 - c) * (1 + c) := mul_nonneg (sub_nonneg.mpr hc_hi) (by
        have := add_le_add_left (1 : F) hc_lo; rw [add_neg_self] at this; exact this)
      have heq : (1 - c) * (1 + c) = 1 - c ^ 2 := by grind
      rw [← heq]; exact h1
    have ha2 : (0 : F) ≤ a ^ 2 := by
      have heq : a ^ 2 = a * a := by grind
      rw [heq]; exact sq_nonneg a
    have hpoly_pos : (0 : F) ≤ 5 * Y ^ 4 - 4 * Y ^ 3 + 6 * Y ^ 2 - 6 * Y := by
      have heq : 5 * Y ^ 4 - 4 * Y ^ 3 + 6 * Y ^ 2 - 6 * Y =
                 Y * ((Y - 1) * (5 * Y ^ 2 + Y + 7) + 1) := by grind
      rw [heq]
      have hY2 : (0 : F) ≤ Y ^ 2 := by
        have : Y ^ 2 = Y * Y := by grind
        rw [this]; exact sq_nonneg Y
      have h5Y2 : (0 : F) ≤ 5 * Y ^ 2 := mul_nonneg (le_of_lt (nat_pos 5 (by omega))) hY2
      have h7 : (0 : F) ≤ 7 := le_of_lt (nat_pos 7 (by omega))
      have hinner : (0 : F) ≤ 5 * Y ^ 2 + Y + 7 := add_nonneg (add_nonneg h5Y2 hY) h7
      exact mul_nonneg hY (add_nonneg (mul_nonneg hYm1 hinner) (le_of_lt zero_lt_one))
    have hdiff : elimPoly2Deriv a b c Y =
        (5 * Y ^ 4 - 4 * Y ^ 3 + 6 * Y ^ 2 - 6 * Y) +
        4 * (1 - b) * (Y ^ 3 + Y) + 2 * (1 + a * c) * Y + (1 - c ^ 2) + a ^ 2 := by
      unfold elimPoly2Deriv; grind
    rw [hdiff]
    have hY3 : (0 : F) ≤ Y ^ 3 := pow_nonneg hY 3
    have h4 : (0 : F) ≤ 4 := le_of_lt (nat_pos 4 (by omega))
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hpoly_pos
      (mul_nonneg (mul_nonneg h4 h1mb) (add_nonneg hY3 hY)))
      (mul_nonneg (mul_nonneg (le_of_lt h2pos) h1_ac) hY)) h1_c2) ha2
  · -- Y = 1: same bound works directly
    subst hY1
    have h1mb : (0 : F) ≤ 1 - b := sub_nonneg.mpr hb_hi
    have h1_ac : (0 : F) ≤ 1 + a * c := by
      have h1 : (0 : F) ≤ (1 + a) * (1 + c) := mul_nonneg (by
        have := add_le_add_left (1 : F) ha_lo; rw [add_neg_self] at this; exact this) (by
        have := add_le_add_left (1 : F) hc_lo; rw [add_neg_self] at this; exact this)
      have h2 : (0 : F) ≤ (1 - a) * (1 - c) := mul_nonneg (sub_nonneg.mpr ha_hi) (sub_nonneg.mpr hc_hi)
      have hsum : (0 : F) ≤ 2 * (1 + a * c) := by
        have heq : (1 + a) * (1 + c) + (1 - a) * (1 - c) = 2 * (1 + a * c) := by grind
        rw [← heq]; exact add_nonneg h1 h2
      have hdiv := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos h2pos)) hsum
      rw [mul_zero, ← mul_assoc, inv_mul_cancel h2ne, one_mul] at hdiv
      exact hdiv
    have h1_c2 : (0 : F) ≤ 1 - c ^ 2 := by
      have h1 : (0 : F) ≤ (1 - c) * (1 + c) := mul_nonneg (sub_nonneg.mpr hc_hi) (by
        have := add_le_add_left (1 : F) hc_lo; rw [add_neg_self] at this; exact this)
      have heq : (1 - c) * (1 + c) = 1 - c ^ 2 := by grind
      rw [← heq]; exact h1
    have ha2 : (0 : F) ≤ a ^ 2 := by
      have heq : a ^ 2 = a * a := by grind
      rw [heq]; exact sq_nonneg a
    have hdiff : elimPoly2Deriv a b c 1 =
        1 + 8 * (1 - b) + 2 * (1 + a * c) + (1 - c ^ 2) + a ^ 2 := by
      unfold elimPoly2Deriv; grind
    rw [hdiff]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (le_of_lt zero_lt_one)
      (mul_nonneg (le_of_lt (nat_pos 8 (by omega))) h1mb))
      (mul_nonneg (le_of_lt h2pos) h1_ac)) h1_c2) ha2
  · -- 0 <= Y < 1: use s = a - c >= 0, t = a + c, b <= 1 - s
    have h1mY : (0 : F) ≤ 1 - Y := le_of_lt (sub_pos.mpr hY1)
    let s := a - c
    let t := a + c
    have hs0 : (0 : F) ≤ s := sub_nonneg.mpr hac
    have h1msb : (0 : F) ≤ (1 - s) - b := by
      have heq : (1 - s) - b = (1 + c - a) - b := by grind
      rw [heq]; exact sub_nonneg.mpr hb_face
    have h_step : (0 : F) ≤ 4 * ((1 - s) - b) * (Y ^ 3 + Y) :=
      mul_nonneg (mul_nonneg (le_of_lt (nat_pos 4 (by omega))) h1msb)
        (add_nonneg (pow_nonneg hY 3) hY)
    have ht_lo : (0 : F) ≤ t + 2 - s := by
      have heq : t + 2 - s = 2 * (1 + c) := by grind
      rw [heq]
      exact mul_nonneg (le_of_lt h2pos) (by
        have := add_le_add_left (1 : F) hc_lo; rw [add_neg_self] at this; exact this)
    have h2_elim : 2 * elimPoly2Deriv a b c Y =
        2 * (4 * ((1 - s) - b) * (Y ^ 3 + Y)) +
        (10 * Y ^ 4 - 8 * (1 - s) * Y ^ 3 + 12 * Y ^ 2 + Y * (t ^ 2 - s ^ 2) -
         8 * (1 - s) * Y + 2 * (1 + s * t)) := by
      unfold elimPoly2Deriv; grind
    have hR : (0 : F) ≤ 10 * Y ^ 4 - 8 * (1 - s) * Y ^ 3 + 12 * Y ^ 2 + Y * (t ^ 2 - s ^ 2) -
                         8 * (1 - s) * Y + 2 * (1 + s * t) := by
      rcases OrderedField.lt_trichotomy (1 : F) s with hs1 | hs1 | hs1
      · -- Case 1 < s <= 2: let u = s - 1 > 0, w = t + 2 - s >= 0
        let u := s - 1
        let w := t + 2 - s
        have hu0 : (0 : F) ≤ u := le_of_lt (sub_pos.mpr hs1)
        have hu1 : u ≤ 1 := by
          have hs2 : s ≤ 2 := by
            have hcl := add_le_add_left (1 : F) hc_lo
            rw [add_neg_self] at hcl
            have hnegc : -c ≤ 1 := by
              have := add_le_add_right (-c) hcl
              have hL : (0 : F) + -c = -c := by grind
              have hR' : (1 : F) + c + -c = 1 := by grind
              rw [hL, hR'] at this; exact this
            have h1 := add_le_add ha_hi hnegc
            have heq : a + -c = s := by grind
            have heq2 : (1 : F) + 1 = 2 := by grind
            rw [heq, heq2] at h1; exact h1
          have := add_le_add_right (-1 : F) hs2
          have hL : s + -1 = u := by grind
          have hR2 : (2 : F) + -1 = 1 := by grind
          rw [hL, hR2] at this; exact this
        have h1mu : (0 : F) ≤ 1 - u := sub_nonneg.mpr hu1
        have hlin : (0 : F) ≤ 1 + u - (1 - u) * Y := by
          have hle : (1 - u) * Y ≤ 1 - u := by
            have := mul_le_mul_of_nonneg_left h1mu (le_of_lt hY1)
            rw [mul_one] at this; exact this
          have h2 : (0 : F) ≤ (1 + u) - (1 - u) := by
            have heq : (1 + u) - (1 - u) = 2 * u := by grind
            rw [heq]; exact mul_nonneg (le_of_lt h2pos) hu0
          have heq : 1 + u - (1 - u) * Y = ((1 + u) - (1 - u)) + ((1 - u) - (1 - u) * Y) := by grind
          rw [heq]
          exact add_nonneg h2 (sub_nonneg.mpr hle)
        have hid : 10 * Y ^ 4 - 8 * (1 - s) * Y ^ 3 + 12 * Y ^ 2 + Y * (t ^ 2 - s ^ 2) -
                   8 * (1 - s) * Y + 2 * (1 + s * t) =
                   10 * Y ^ 4 + 8 * u * Y ^ 3 + 12 * Y ^ 2 + 4 * u * Y + 2 * u ^ 2 +
                   Y * w ^ 2 + 2 * (1 + u - (1 - u) * Y) * w := by grind
        rw [hid]
        have hu2 : (0 : F) ≤ u ^ 2 := by
          have : u ^ 2 = u * u := by grind
          rw [this]; exact sq_nonneg u
        have hw2 : (0 : F) ≤ w ^ 2 := by
          have : w ^ 2 = w * w := by grind
          rw [this]; exact sq_nonneg w
        exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (le_of_lt (nat_pos 10 (by omega))) (pow_nonneg hY 4))
          (mul_nonneg (mul_nonneg (le_of_lt (nat_pos 8 (by omega))) hu0) (pow_nonneg hY 3)))
          (mul_nonneg (le_of_lt (nat_pos 12 (by omega))) (pow_nonneg hY 2)))
          (mul_nonneg (mul_nonneg (le_of_lt (nat_pos 4 (by omega))) hu0) hY))
          (mul_nonneg (le_of_lt h2pos) hu2))
          (mul_nonneg hY hw2))
          (mul_nonneg (mul_nonneg (le_of_lt h2pos) hlin) ht_lo)
      · -- Case s = 1
        have hid : 10 * Y ^ 4 - 8 * (1 - s) * Y ^ 3 + 12 * Y ^ 2 + Y * (t ^ 2 - s ^ 2) -
                   8 * (1 - s) * Y + 2 * (1 + s * t) =
                   10 * Y ^ 4 + 12 * Y ^ 2 + Y * (t + 1) ^ 2 + 2 * (1 - Y) * (t + 1) := by
          rw [← hs1]; grind
        rw [hid]
        have ht1 : (0 : F) ≤ t + 1 := by
          have heq : t + 1 = t + 2 - s := by rw [← hs1]; grind
          rw [heq]; exact ht_lo
        have ht1sq : (0 : F) ≤ (t + 1) ^ 2 := by
          have : (t + 1) ^ 2 = (t + 1) * (t + 1) := by grind
          rw [this]; exact sq_nonneg (t + 1)
        exact add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (le_of_lt (nat_pos 10 (by omega))) (pow_nonneg hY 4))
          (mul_nonneg (le_of_lt (nat_pos 12 (by omega))) (pow_nonneg hY 2)))
          (mul_nonneg hY ht1sq))
          (mul_nonneg (mul_nonneg (le_of_lt h2pos) h1mY) ht1)
      · -- Case 0 <= s < 1: let v = 1 - s in (0, 1]
        let v := 1 - s
        have hv0 : (0 : F) ≤ v := le_of_lt (sub_pos.mpr hs1)
        have hv1 : v ≤ 1 := by
          have := add_le_add_left (1 : F) (by
            have := add_le_add_right (-s) hs0
            rw [add_neg_self, zero_add] at this; exact this)
          have hL : (1 : F) + -s = v := by grind
          rw [hL, add_zero] at this; exact this
        have h2mv2 : (0 : F) ≤ 2 - v ^ 2 := by
          have hv2 : v ^ 2 ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hv0 hv1
            rw [mul_one] at this
            have heq : v * v = v ^ 2 := by grind
            rw [heq] at this
            exact le_trans this hv1
          have h12 : (1 : F) ≤ 2 := le_of_lt (fofNat_lt (m := 1) (n := 2) (by omega))
          exact sub_nonneg.mpr (le_trans hv2 h12)
        have hid : 10 * Y ^ 4 - 8 * (1 - s) * Y ^ 3 + 12 * Y ^ 2 + Y * (t ^ 2 - s ^ 2) -
                   8 * (1 - s) * Y + 2 * (1 + s * t) =
                   2 * (v - 2 * Y) ^ 2 + 2 * (2 * Y ^ 2 - v * Y) ^ 2 + 2 * Y ^ 4 +
                   2 * (2 - v ^ 2) * Y ^ 2 + Y * (t + s) ^ 2 +
                   2 * s * (1 - Y) * (t + 2 - s) + 4 * Y * s * v := by grind
        rw [hid]
        have hsq1 : (0 : F) ≤ (v - 2 * Y) ^ 2 := by
          have : (v - 2 * Y) ^ 2 = (v - 2 * Y) * (v - 2 * Y) := by grind
          rw [this]; exact sq_nonneg _
        have hsq2 : (0 : F) ≤ (2 * Y ^ 2 - v * Y) ^ 2 := by
          have : (2 * Y ^ 2 - v * Y) ^ 2 = (2 * Y ^ 2 - v * Y) * (2 * Y ^ 2 - v * Y) := by grind
          rw [this]; exact sq_nonneg _
        have hsq3 : (0 : F) ≤ (t + s) ^ 2 := by
          have : (t + s) ^ 2 = (t + s) * (t + s) := by grind
          rw [this]; exact sq_nonneg _
        exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (le_of_lt h2pos) hsq1)
          (mul_nonneg (le_of_lt h2pos) hsq2))
          (mul_nonneg (le_of_lt h2pos) (pow_nonneg hY 4)))
          (mul_nonneg (mul_nonneg (le_of_lt h2pos) h2mv2) (pow_nonneg hY 2)))
          (mul_nonneg hY hsq3))
          (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt h2pos) hs0) h1mY) ht_lo))
          (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (nat_pos 4 (by omega))) hY) hs0) hv0)
    have h2ge : (0 : F) ≤ 2 * elimPoly2Deriv a b c Y := by
      rw [h2_elim]
      exact add_nonneg (mul_nonneg (le_of_lt h2pos) h_step) hR
    have hdiv := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos h2pos)) h2ge
    rw [mul_zero, ← mul_assoc, inv_mul_cancel h2ne, one_mul] at hdiv
    exact hdiv

-- Helper: bounds on Walsh-Hadamard coordinates of any ProbMat2
private theorem probMat2_wh_bounds (U : ProbMat2 F) :
    -1 ≤ whA U.toMat2 ∧ whA U.toMat2 ≤ 1 ∧
    -1 ≤ whB U.toMat2 ∧ whB U.toMat2 ≤ 1 ∧
    -1 ≤ whC U.toMat2 ∧ whC U.toMat2 ≤ 1 ∧
    whB U.toMat2 ≤ 1 + whC U.toMat2 - whA U.toMat2 ∧
    whB U.toMat2 ≤ 1 - whC U.toMat2 + whA U.toMat2 ∧
    -(whB U.toMat2) ≤ 1 - whC U.toMat2 - whA U.toMat2 ∧
    -(whB U.toMat2) ≤ 1 + whC U.toMat2 + whA U.toMat2 := by
  have h00 := U.h00; have h01 := U.h01; have h10 := U.h10; have h11 := U.h11
  have hs := U.hsum
  have h2pos : (0 : F) ≤ 2 := le_of_lt (nat_pos 2 (by omega))
  have h4pos : (0 : F) ≤ 4 := le_of_lt (nat_pos 4 (by omega))
  unfold whA whB whC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sub_nonneg]; have heq : (U.u00 + U.u01 - U.u10 - U.u11) - (-1) = 2 * (U.u00 + U.u01) := by grind
    rw [heq]; exact mul_nonneg h2pos (add_nonneg h00 h01)
  · rw [← sub_nonneg]; have heq : 1 - (U.u00 + U.u01 - U.u10 - U.u11) = 2 * (U.u10 + U.u11) := by grind
    rw [heq]; exact mul_nonneg h2pos (add_nonneg h10 h11)
  · rw [← sub_nonneg]; have heq : (U.u00 - U.u01 + U.u10 - U.u11) - (-1) = 2 * (U.u00 + U.u10) := by grind
    rw [heq]; exact mul_nonneg h2pos (add_nonneg h00 h10)
  · rw [← sub_nonneg]; have heq : 1 - (U.u00 - U.u01 + U.u10 - U.u11) = 2 * (U.u01 + U.u11) := by grind
    rw [heq]; exact mul_nonneg h2pos (add_nonneg h01 h11)
  · rw [← sub_nonneg]; have heq : (U.u00 - U.u01 - U.u10 + U.u11) - (-1) = 2 * (U.u00 + U.u11) := by grind
    rw [heq]; exact mul_nonneg h2pos (add_nonneg h00 h11)
  · rw [← sub_nonneg]; have heq : 1 - (U.u00 - U.u01 - U.u10 + U.u11) = 2 * (U.u01 + U.u10) := by grind
    rw [heq]; exact mul_nonneg h2pos (add_nonneg h01 h10)
  · rw [← sub_nonneg]
    have heq : (1 + (U.u00 - U.u01 - U.u10 + U.u11) - (U.u00 + U.u01 - U.u10 - U.u11)) -
               (U.u00 - U.u01 + U.u10 - U.u11) = 4 * U.u11 := by grind
    rw [heq]; exact mul_nonneg h4pos h11
  · rw [← sub_nonneg]
    have heq : (1 - (U.u00 - U.u01 - U.u10 + U.u11) + (U.u00 + U.u01 - U.u10 - U.u11)) -
               (U.u00 - U.u01 + U.u10 - U.u11) = 4 * U.u01 := by grind
    rw [heq]; exact mul_nonneg h4pos h01
  · rw [← sub_nonneg]
    have heq : (1 - (U.u00 - U.u01 - U.u10 + U.u11) - (U.u00 + U.u01 - U.u10 - U.u11)) -
               (-(U.u00 - U.u01 + U.u10 - U.u11)) = 4 * U.u10 := by grind
    rw [heq]; exact mul_nonneg h4pos h10
  · rw [← sub_nonneg]
    have heq : (1 + (U.u00 - U.u01 - U.u10 + U.u11) + (U.u00 + U.u01 - U.u10 - U.u11)) -
               (-(U.u00 - U.u01 + U.u10 - U.u11)) = 4 * U.u00 := by grind
    rw [heq]; exact mul_nonneg h4pos h00

theorem elimPoly2_deriv_nonneg (U : ProbMat2 F) (Y : F) :
    (0 : F) ≤ elimPoly2Deriv (whA U.toMat2) (whB U.toMat2) (whC U.toMat2) Y := by
  have hb := probMat2_wh_bounds U
  rcases hb with ⟨ha_lo, ha_hi, hb_lo, hb_hi, hc_lo, hc_hi, hf1, hf2, hf3, hf4⟩
  let a := whA U.toMat2
  let b := whB U.toMat2
  let c := whC U.toMat2
  have hneg_le : ∀ {x y : F}, x ≤ y → -y ≤ -x := fun {x y} h => by
    rw [← sub_nonneg] at h ⊢
    have heq : -x - (-y) = y - x := by grind
    rw [heq]; exact h
  rcases OrderedField.lt_trichotomy (0 : F) Y with hY | hY | hY
  · -- Y > 0
    rcases OrderedField.lt_trichotomy c a with hca | hca | hca
    · exact elimPoly2Deriv_nonneg_pos_ge (le_of_lt hY) (le_of_lt hca) ha_lo ha_hi hb_lo hb_hi hc_lo hc_hi hf1
    · exact elimPoly2Deriv_nonneg_pos_ge (le_of_lt hY) (by change c ≤ a; rw [hca]; exact le_refl a) ha_lo ha_hi hb_lo hb_hi hc_lo hc_hi hf1
    · -- a < c: flip (a, c) -> (-a, -c)
      have heq : elimPoly2Deriv a b c Y = elimPoly2Deriv (-a) b (-c) Y := by
        unfold elimPoly2Deriv; grind
      rw [heq]
      refine elimPoly2Deriv_nonneg_pos_ge (le_of_lt hY) (le_of_lt (by
        rw [← sub_pos]
        have h1 : -a - (-c) = c - a := by grind
        rw [h1]; exact sub_pos.mpr hca))
        (hneg_le ha_hi) (by have := hneg_le ha_lo; rw [neg_neg] at this; exact this)
        hb_lo hb_hi
        (hneg_le hc_hi) (by have := hneg_le hc_lo; rw [neg_neg] at this; exact this)
        (by
          have h1 : 1 + -c - -a = 1 - c + a := by grind
          rw [h1]; exact hf2)
  · -- Y = 0
    rw [← hY]
    have heq : elimPoly2Deriv a b c 0 = 1 + a ^ 2 - c ^ 2 := by unfold elimPoly2Deriv; grind
    rw [heq]
    have h1_c2 : (0 : F) ≤ 1 - c ^ 2 := by
      have h1 : (0 : F) ≤ (1 - c) * (1 + c) := mul_nonneg (sub_nonneg.mpr hc_hi) (by
        have := add_le_add_left (1 : F) hc_lo; rw [add_neg_self] at this; exact this)
      have heq2 : (1 - c) * (1 + c) = 1 - c ^ 2 := by grind
      rw [← heq2]; exact h1
    have ha2 : (0 : F) ≤ a ^ 2 := by
      have : a ^ 2 = a * a := by grind
      rw [this]; exact sq_nonneg a
    have heq3 : 1 + a ^ 2 - c ^ 2 = (1 - c ^ 2) + a ^ 2 := by grind
    rw [heq3]; exact add_nonneg h1_c2 ha2
  · -- Y < 0: flip (Y, b, c) -> (-Y, -b, -c)
    have hY' : (0 : F) ≤ -Y := le_of_lt (neg_pos_of_neg hY)
    have heq : elimPoly2Deriv a b c Y = elimPoly2Deriv a (-b) (-c) (-Y) := by
      unfold elimPoly2Deriv; grind
    rw [heq]
    rcases OrderedField.lt_trichotomy (-c) a with hca | hca | hca
    · exact elimPoly2Deriv_nonneg_pos_ge hY' (le_of_lt hca) ha_lo ha_hi
        (hneg_le hb_hi) (by have := hneg_le hb_lo; rw [neg_neg] at this; exact this)
        (hneg_le hc_hi) (by have := hneg_le hc_lo; rw [neg_neg] at this; exact this)
        (by
          have h1 : 1 + -c - a = 1 - c - a := by grind
          rw [h1]; exact hf3)
    · exact elimPoly2Deriv_nonneg_pos_ge hY' (by change -c ≤ a; rw [hca]; exact le_refl a) ha_lo ha_hi
        (hneg_le hb_hi) (by have := hneg_le hb_lo; rw [neg_neg] at this; exact this)
        (hneg_le hc_hi) (by have := hneg_le hc_lo; rw [neg_neg] at this; exact this)
        (by
          have h1 : 1 + -c - a = 1 - c - a := by grind
          rw [h1]; exact hf3)
    · have heq2 : elimPoly2Deriv a (-b) (-c) (-Y) = elimPoly2Deriv (-a) (-b) c (-Y) := by
        unfold elimPoly2Deriv; grind
      rw [heq2]
      refine elimPoly2Deriv_nonneg_pos_ge hY' (le_of_lt (by
        rw [← sub_pos]
        have h1 : -a - c = -c - a := by grind
        rw [h1]; exact sub_pos.mpr hca))
        (hneg_le ha_hi) (by have := hneg_le ha_lo; rw [neg_neg] at this; exact this)
        (hneg_le hb_hi) (by have := hneg_le hb_lo; rw [neg_neg] at this; exact this)
        hc_lo hc_hi
        (by
          have h1 : 1 + c - -a = 1 + c + a := by grind
          rw [h1]; exact hf4)

theorem elimPoly2_strictMono (U : ProbMat2 F) {Y1 Y2 : F} (h : Y1 < Y2) :
    elimPoly2 (whA U.toMat2) (whB U.toMat2) (whC U.toMat2) Y1 <
    elimPoly2 (whA U.toMat2) (whB U.toMat2) (whC U.toMat2) Y2 := by
  have h2pos : (0 : F) < 2 := nat_pos 2 (by omega)
  have h2ne : (2 : F) ≠ 0 := ne_of_gt h2pos
  let m := (Y1 + Y2) / 2
  let d := (Y2 - Y1) / 2
  have hd_pos : (0 : F) < d := div_pos (sub_pos.mpr h) h2pos
  have hY2_eq : Y2 = m + d := by
    have hmul : (m + d) * 2 = Y2 * 2 := by
      rw [right_distrib, div_mul_cancel h2ne, div_mul_cancel h2ne]; grind
    exact (mul_right_cancel h2ne hmul).symm
  have hY1_eq : Y1 = m - d := by
    have hmul : (m - d) * 2 = Y1 * 2 := by
      rw [sub_mul, div_mul_cancel h2ne, div_mul_cancel h2ne]; grind
    exact (mul_right_cancel h2ne hmul).symm
  rw [← sub_pos, hY2_eq, hY1_eq, elimPoly2_taylor]
  have hderiv : (0 : F) ≤ elimPoly2Deriv (whA U.toMat2) (whB U.toMat2) (whC U.toMat2) m :=
    elimPoly2_deriv_nonneg U m
  have hb := probMat2_wh_bounds U
  rcases hb with ⟨_, _, hb_lo, hb_hi, _, _, _, _, _, _⟩
  let b := whB U.toMat2
  have hquad_pos : (0 : F) < 5 * m ^ 2 - 2 * b * m + 1 := by
    have h4pos : (0 : F) < 4 := nat_pos 4 (by omega)
    have h1mb2 : (0 : F) ≤ 1 - b ^ 2 := by
      have h1 : (0 : F) ≤ (1 - b) * (1 + b) := mul_nonneg (sub_nonneg.mpr hb_hi) (by
        have := add_le_add_left (1 : F) hb_lo; rw [add_neg_self] at this; exact this)
      have heq : (1 - b) * (1 + b) = 1 - b ^ 2 := by grind
      rw [← heq]; exact h1
    have h4mul : 4 * (5 * m ^ 2 - 2 * b * m + 1) = (4 * m - b) ^ 2 + 4 * m ^ 2 + (1 - b ^ 2) + 3 := by grind
    have hpos4 : (0 : F) < 4 * (5 * m ^ 2 - 2 * b * m + 1) := by
      rw [h4mul]
      have hs1 : (0 : F) ≤ (4 * m - b) ^ 2 := by
        have : (4 * m - b) ^ 2 = (4 * m - b) * (4 * m - b) := by grind
        rw [this]; exact sq_nonneg _
      have hs2 : (0 : F) ≤ m ^ 2 := by
        have : m ^ 2 = m * m := by grind
        rw [this]; exact sq_nonneg _
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (add_nonneg hs1 (mul_nonneg (le_of_lt h4pos) hs2)) h1mb2)
        (nat_pos 3 (by omega))
    have hdiv := mul_lt_mul_of_pos_left (inv_pos h4pos) hpos4
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h4pos), one_mul] at hdiv
    exact hdiv
  have hd2_pos : (0 : F) < d ^ 2 := pow_pos hd_pos 2
  have hd4_pos : (0 : F) < d ^ 4 := pow_pos hd_pos 4
  have hinner : (0 : F) < elimPoly2Deriv (whA U.toMat2) b (whC U.toMat2) m +
                          2 * (5 * m ^ 2 - 2 * b * m + 1) * d ^ 2 + d ^ 4 :=
    add_pos (add_pos_of_nonneg_of_pos hderiv (mul_pos (mul_pos h2pos hquad_pos) hd2_pos)) hd4_pos
  exact mul_pos (mul_pos h2pos hd_pos) hinner

/-- Theorem 1 (Affirmative Resolution of Boege-Petrovic-Sturmfels Conjecture 20 for 2×2):
    For every nonnegative 2×2 probability matrix U ∈ Δ_3 and every ordered field F (in particular ℝ),
    the affine Euclidean distance problem on S_{2,2} ∩ {∑ p = 1} has at most one critical point in F². -/
theorem conjecture20_true_2x2 (U : ProbMat2 F) {q1 q2 q1' q2' : F}
    (h1 : isCrit2 U.toMat2 q1 q2) (h2 : isCrit2 U.toMat2 q1' q2') :
    q1 = q1' ∧ q2 = q2' := by
  have he1 := crit2_implies_elimPoly2 U.toMat2 h1
  have he2 := crit2_implies_elimPoly2 U.toMat2 h2
  have hYeq : 2 * q2 - 1 = 2 * q2' - 1 := by
    rcases OrderedField.lt_trichotomy (2 * q2 - 1) (2 * q2' - 1) with hlt | heq | hgt
    · exfalso
      have hmono := elimPoly2_strictMono U hlt
      rw [he1.1, he2.1] at hmono
      exact lt_irrefl 0 hmono
    · exact heq
    · exfalso
      have hmono := elimPoly2_strictMono U hgt
      rw [he1.1, he2.1] at hmono
      exact lt_irrefl 0 hmono
  have h2ne : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have hq2 : q2 = q2' := by
    have : 2 * q2 = 2 * q2' := by grind
    exact mul_left_cancel h2ne this
  have hpos_denom : (0 : F) < 1 + (2 * q2 - 1) ^ 2 := by
    have hsq : (0 : F) ≤ (2 * q2 - 1) ^ 2 := by
      have : (2 * q2 - 1) ^ 2 = (2 * q2 - 1) * (2 * q2 - 1) := by grind
      rw [this]; exact sq_nonneg _
    exact add_pos_of_pos_of_nonneg zero_lt_one hsq
  have hXeq : 2 * q1 - 1 = 2 * q1' - 1 := by
    have hmul : (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) = (2 * q1' - 1) * (1 + (2 * q2 - 1) ^ 2) := by
      rw [he1.2, hYeq, ← he2.2]
    exact mul_right_cancel (ne_of_gt hpos_denom) hmul
  have hq1 : q1 = q1' := by
    have : 2 * q1 = 2 * q1' := by grind
    exact mul_left_cancel h2ne this
  exact ⟨hq1, hq2⟩

end Case2x2

/-! ## Section 4: Theorem 2 — Signed 2×2 Probability Matrices Attain {1, 3, 5} Real Critical Points -/

section Signed2x2

variable {F : Type} [OrderedField F]

def U2_one : Mat2 F := ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4⟩
def U2_three : Mat2 F := ⟨3 / 4, -(1 / 4), -(1 / 4), 3 / 4⟩
def U2_five : Mat2 F := ⟨-(5 / 4), -(7 / 4), -(7 / 4), 23 / 4⟩

theorem U2_sums_one :
    (U2_one (F := F)).u00 + U2_one.u01 + U2_one.u10 + U2_one.u11 = 1 ∧
    (U2_three (F := F)).u00 + U2_three.u01 + U2_three.u10 + U2_three.u11 = 1 ∧
    (U2_five (F := F)).u00 + U2_five.u01 + U2_five.u10 + U2_five.u11 = 1 := by
  have h4 : (4 : F) ≠ 0 := nat_ne_zero 4 (by omega)
  unfold U2_one U2_three U2_five
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel h4
    simp only [right_distrib, div_mul_cancel h4]; grind
  · apply mul_right_cancel h4
    simp only [right_distrib, neg_mul, div_mul_cancel h4]; grind
  · apply mul_right_cancel h4
    simp only [right_distrib, neg_mul, div_mul_cancel h4]; grind

theorem signed2x2_one_real_crit (q1 q2 : F) :
    isCrit2 (U2_one (F := F)) q1 q2 ↔ q1 = 1 / 2 ∧ q2 = 1 / 2 := by
  have h4 : (4 : F) ≠ 0 := nat_ne_zero 4 (by omega)
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have hwhA : whA (U2_one (F := F)) = 0 := by unfold whA U2_one; grind
  have hwhB : whB (U2_one (F := F)) = 0 := by unfold whB U2_one; grind
  have hwhC : whC (U2_one (F := F)) = 0 := by unfold whC U2_one; grind
  constructor
  · intro h
    have hwh := grad2_wh_eq (U2_one (F := F)) q1 q2
    rcases h with ⟨h1, h2'⟩
    rw [hwh.1, hwhA, hwhC] at h1
    rw [hwh.2, hwhB, hwhC] at h2'
    have hp1 : (0 : F) < 1 + (2 * q2 - 1) ^ 2 := by
      have : (2 * q2 - 1) ^ 2 = (2 * q2 - 1) * (2 * q2 - 1) := by grind
      rw [this]; exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
    have hp2 : (0 : F) < 1 + (2 * q1 - 1) ^ 2 := by
      have : (2 * q1 - 1) ^ 2 = (2 * q1 - 1) * (2 * q1 - 1) := by grind
      rw [this]; exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
    have hX : (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) = 0 := by grind
    have hY : (2 * q2 - 1) * (1 + (2 * q1 - 1) ^ 2) = 0 := by grind
    rcases mul_eq_zero hX with hx | hx
    · rcases mul_eq_zero hY with hy | hy
      · constructor
        · apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
        · apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
      · exact False.elim (ne_of_gt hp2 hy)
    · exact False.elim (ne_of_gt hp1 hx)
  · rintro ⟨rfl, rfl⟩
    have hwh := grad2_wh_eq (U2_one (F := F)) (1 / 2) (1 / 2)
    unfold isCrit2
    rw [hwh.1, hwh.2, hwhA, hwhB, hwhC]
    have h2h : (2 : F) * (1 / 2) = 1 := by rw [mul_comm, div_mul_cancel h2]
    exact ⟨by grind, by grind⟩

theorem signed2x2_three_real_crits (q1 q2 : F) :
    isCrit2 (U2_three (F := F)) q1 q2 ↔
    (q1 = 0 ∧ q2 = 0) ∨ (q1 = 1 / 2 ∧ q2 = 1 / 2) ∨ (q1 = 1 ∧ q2 = 1) := by
  have h4 : (4 : F) ≠ 0 := nat_ne_zero 4 (by omega)
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have hwhA : whA (U2_three (F := F)) = 0 := by unfold whA U2_three; grind
  have hwhB : whB (U2_three (F := F)) = 0 := by unfold whB U2_three; grind
  have hwhC : whC (U2_three (F := F)) = 2 := by
    unfold whC U2_three
    apply mul_right_cancel h4
    simp only [sub_def, right_distrib, neg_neg, div_mul_cancel h4]; grind
  constructor
  · intro h
    have he := crit2_implies_elimPoly2 (U2_three (F := F)) h
    rw [hwhA, hwhB, hwhC] at he
    have hfac : elimPoly2 0 0 2 (2 * q2 - 1) =
                (2 * q2 - 1) * ((2 * q2 - 1) - 1) * ((2 * q2 - 1) + 1) * ((2 * q2 - 1) ^ 2 + 3) := by
      unfold elimPoly2; grind
    rw [hfac] at he
    have hp3 : (0 : F) < (2 * q2 - 1) ^ 2 + 3 := by
      have : (2 * q2 - 1) ^ 2 = (2 * q2 - 1) * (2 * q2 - 1) := by grind
      rw [this]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (nat_pos 3 (by omega))
    rcases mul_eq_zero he.1 with h123 | h3
    · rcases mul_eq_zero h123 with h12 | hm1
      · rcases mul_eq_zero h12 with h0 | hp1
        · -- 2*q2 - 1 = 0 => q2 = 1/2, q1 = 1/2
          right; left
          have hq2 : q2 = 1 / 2 := by apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
          have hX : 2 * q1 - 1 = 0 := by
            have := he.2; rw [h0] at this; grind
          have hq1 : q1 = 1 / 2 := by apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
          exact ⟨hq1, hq2⟩
        · -- 2*q2 - 1 = 1 => q2 = 1, q1 = 1
          right; right
          have hY1 : 2 * q2 - 1 = 1 := sub_eq_zero.mp hp1
          have hq2 : q2 = 1 := by apply mul_left_cancel h2; grind
          have hX : 2 * (2 * q1 - 1) = 2 := by
            have := he.2; rw [hY1] at this; grind
          have hX1 : 2 * q1 - 1 = 1 := mul_left_cancel h2 (by rw [hX, mul_one])
          have hq1 : q1 = 1 := by apply mul_left_cancel h2; grind
          exact ⟨hq1, hq2⟩
      · -- 2*q2 - 1 = -1 => q2 = 0, q1 = 0
        left
        have hYm1 : 2 * q2 - 1 = -1 := by grind
        have hq2 : q2 = 0 := by apply mul_left_cancel h2; grind
        have hX : 2 * (2 * q1 - 1) = 2 * (-1) := by
          have := he.2; rw [hYm1] at this; grind
        have hXm1 : 2 * q1 - 1 = -1 := mul_left_cancel h2 hX
        have hq1 : q1 = 0 := by apply mul_left_cancel h2; grind
        exact ⟨hq1, hq2⟩
    · exact False.elim (ne_of_gt hp3 h3)
  · intro h
    have hwh := grad2_wh_eq (U2_three (F := F)) q1 q2
    unfold isCrit2
    rw [hwh.1, hwh.2, hwhA, hwhB, hwhC]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by grind, by grind⟩
    · have h2h : (2 : F) * (1 / 2) = 1 := by rw [mul_comm, div_mul_cancel h2]
      exact ⟨by grind, by grind⟩
    · exact ⟨by grind, by grind⟩

theorem signed2x2_five_sign_changes :
    whA (U2_five (F := F)) = -7 ∧
    whB (U2_five (F := F)) = -7 ∧
    whC (U2_five (F := F)) = 8 ∧
    elimPoly2 (-7 : F) (-7) 8 (-6) < 0 ∧
    (0 : F) < elimPoly2 (-7 : F) (-7) 8 (-5) ∧
    elimPoly2 (-7 : F) (-7) 8 (-3) < 0 ∧
    (0 : F) < elimPoly2 (-7 : F) (-7) 8 (-(3 / 2)) ∧
    elimPoly2 (-7 : F) (-7) 8 (3 / 2) < 0 ∧
    (0 : F) < elimPoly2 (-7 : F) (-7) 8 2 := by
  have h4 : (4 : F) ≠ 0 := nat_ne_zero 4 (by omega)
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have h32_2 : (3 / 2 : F) * 2 = 3 := div_mul_cancel h2
  have hA : whA (U2_five (F := F)) = -7 := by
    unfold whA U2_five; apply mul_right_cancel h4
    simp only [sub_def, right_distrib, neg_mul, neg_neg, div_mul_cancel h4]; grind
  have hB : whB (U2_five (F := F)) = -7 := by
    unfold whB U2_five; apply mul_right_cancel h4
    simp only [sub_def, right_distrib, neg_mul, neg_neg, div_mul_cancel h4]; grind
  have hC : whC (U2_five (F := F)) = 8 := by
    unfold whC U2_five; apply mul_right_cancel h4
    simp only [sub_def, right_distrib, neg_mul, neg_neg, div_mul_cancel h4]; grind
  refine ⟨hA, hB, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- P(-6) = -501 < 0
    have heq : elimPoly2 (-7 : F) (-7) 8 (-6) = -(501 : F) := by unfold elimPoly2; grind
    rw [heq]; exact neg_lt_zero_of_pos (nat_pos 501 (by omega))
  · -- P(-5) = 83 > 0
    have heq : elimPoly2 (-7 : F) (-7) 8 (-5) = (83 : F) := by unfold elimPoly2; grind
    rw [heq]; exact nat_pos 83 (by omega)
  · -- P(-3) = -3 < 0
    have heq : elimPoly2 (-7 : F) (-7) 8 (-3) = -(3 : F) := by unfold elimPoly2; grind
    rw [heq]; exact neg_lt_zero_of_pos (nat_pos 3 (by omega))
  · -- 32 * P(-3/2) = 339 > 0
    have h32pos : (0 : F) < 32 := nat_pos 32 (by omega)
    have hmul : (32 : F) * elimPoly2 (-7 : F) (-7) 8 (-(3 / 2)) = 339 := by
      unfold elimPoly2
      have h2_5 : (32 : F) = 2 ^ 5 := by grind
      have hp5 : (-(3 / 2 : F)) ^ 5 * 32 = -243 := by
        have : (-(3 / 2 : F)) ^ 5 * 2 ^ 5 = (-(3 / 2 : F) * 2) ^ 5 := (pow_mul_distr _ _ 5).symm
        rw [h2_5, this, neg_mul, h32_2]; grind
      have hp4 : (-(3 / 2 : F)) ^ 4 * 32 = 162 := by
        have h1 : (-(3 / 2 : F)) ^ 4 * 2 ^ 4 = (-(3 / 2 : F) * 2) ^ 4 := (pow_mul_distr _ _ 4).symm
        rw [neg_mul, h32_2] at h1
        have : (32 : F) = 2 ^ 4 * 2 := by grind
        rw [this, ← mul_assoc, h1]; grind
      have hp3 : (-(3 / 2 : F)) ^ 3 * 32 = -108 := by
        have h1 : (-(3 / 2 : F)) ^ 3 * 2 ^ 3 = (-(3 / 2 : F) * 2) ^ 3 := (pow_mul_distr _ _ 3).symm
        rw [neg_mul, h32_2] at h1
        have : (32 : F) = 2 ^ 3 * 4 := by grind
        rw [this, ← mul_assoc, h1]; grind
      have hp2 : (-(3 / 2 : F)) ^ 2 * 32 = 72 := by
        have h1 : (-(3 / 2 : F)) ^ 2 * 2 ^ 2 = (-(3 / 2 : F) * 2) ^ 2 := (pow_mul_distr _ _ 2).symm
        rw [neg_mul, h32_2] at h1
        have : (32 : F) = 2 ^ 2 * 8 := by grind
        rw [this, ← mul_assoc, h1]; grind
      have hp1 : (-(3 / 2 : F)) * 32 = -48 := by
        have : (32 : F) = 2 * 16 := by grind
        rw [this, ← mul_assoc, neg_mul, h32_2]; grind
      grind
    have hpos : (0 : F) < 32 * elimPoly2 (-7 : F) (-7) 8 (-(3 / 2)) := by
      rw [hmul]; exact nat_pos 339 (by omega)
    have hdiv := mul_lt_mul_of_pos_left (inv_pos h32pos) hpos
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h32pos), one_mul] at hdiv
    exact hdiv
  · -- 32 * P(3/2) = -87 < 0
    have h32pos : (0 : F) < 32 := nat_pos 32 (by omega)
    have hmul : (32 : F) * elimPoly2 (-7 : F) (-7) 8 (3 / 2) = -(87 : F) := by
      unfold elimPoly2
      have h2_5 : (32 : F) = 2 ^ 5 := by grind
      have hp5 : (3 / 2 : F) ^ 5 * 32 = 243 := by
        have : (3 / 2 : F) ^ 5 * 2 ^ 5 = ((3 / 2 : F) * 2) ^ 5 := (pow_mul_distr _ _ 5).symm
        rw [h2_5, this, h32_2]; grind
      have hp4 : (3 / 2 : F) ^ 4 * 32 = 162 := by
        have h1 : (3 / 2 : F) ^ 4 * 2 ^ 4 = ((3 / 2 : F) * 2) ^ 4 := (pow_mul_distr _ _ 4).symm
        rw [h32_2] at h1
        have : (32 : F) = 2 ^ 4 * 2 := by grind
        rw [this, ← mul_assoc, h1]; grind
      have hp3 : (3 / 2 : F) ^ 3 * 32 = 108 := by
        have h1 : (3 / 2 : F) ^ 3 * 2 ^ 3 = ((3 / 2 : F) * 2) ^ 3 := (pow_mul_distr _ _ 3).symm
        rw [h32_2] at h1
        have : (32 : F) = 2 ^ 3 * 4 := by grind
        rw [this, ← mul_assoc, h1]; grind
      have hp2 : (3 / 2 : F) ^ 2 * 32 = 72 := by
        have h1 : (3 / 2 : F) ^ 2 * 2 ^ 2 = ((3 / 2 : F) * 2) ^ 2 := (pow_mul_distr _ _ 2).symm
        rw [h32_2] at h1
        have : (32 : F) = 2 ^ 2 * 8 := by grind
        rw [this, ← mul_assoc, h1]; grind
      have hp1 : (3 / 2 : F) * 32 = 48 := by
        have : (32 : F) = 2 * 16 := by grind
        rw [this, ← mul_assoc, h32_2]; grind
      grind
    have hneg : (32 : F) * elimPoly2 (-7 : F) (-7) 8 (3 / 2) < 0 := by
      rw [hmul]; exact neg_lt_zero_of_pos (nat_pos 87 (by omega))
    have hdiv := mul_lt_mul_of_pos_left (inv_pos h32pos) hneg
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h32pos), one_mul] at hdiv
    exact hdiv
  · -- P(2) = 27 > 0
    have heq : elimPoly2 (-7 : F) (-7) 8 2 = (27 : F) := by unfold elimPoly2; grind
    rw [heq]; exact nat_pos 27 (by omega)

end Signed2x2

/-! ## Section 5: Theorem 3 — Disproof of Conjecture 20 for 2×2×2 Strictly Positive Probability Tensors -/

section Case2x2x2

variable {F : Type} [OrderedField F]

/-- A 2×2×2 symmetric-GHZ-mixture probability tensor with Walsh-Hadamard parameter c:
    u_{000} = u_{111} = (1 + 3c)/8, and the other six entries equal (1 - c)/8. -/
def U3_family (c : F) (i j k : Bool) : F :=
  if i == j && j == k then (1 + 3 * c) / 8 else (1 - c) / 8

/-- Our explicit strictly positive counterexample tensor U* with c = 25/32:
    u_{000} = u_{111} = 107/256, other six entries = 7/256. -/
def U_star : Bool → Bool → Bool → F := U3_family (25 / 32)

/-- Companion strictly positive tensor U_{1/4} with c = 1/4:
    u_{000} = u_{111} = 7/32, other six entries = 3/32. -/
def U_quarter : Bool → Bool → Bool → F := U3_family (1 / 4)

theorem U3_family_strictly_positive {c : F} (hc0 : (0 : F) < c) (hc1 : c < 1) :
    ∀ i j k : Bool, (0 : F) < U3_family c i j k := by
  have h8 : (0 : F) < 8 := nat_pos 8 (by omega)
  have h3 : (0 : F) < 3 := nat_pos 3 (by omega)
  intro i j k
  unfold U3_family
  cases i <;> cases j <;> cases k <;> simp
  · exact div_pos (add_pos zero_lt_one (mul_pos h3 hc0)) h8
  · exact div_pos (sub_pos.mpr hc1) h8
  · exact div_pos (sub_pos.mpr hc1) h8
  · exact div_pos (sub_pos.mpr hc1) h8
  · exact div_pos (sub_pos.mpr hc1) h8
  · exact div_pos (sub_pos.mpr hc1) h8
  · exact div_pos (sub_pos.mpr hc1) h8
  · exact div_pos (add_pos zero_lt_one (mul_pos h3 hc0)) h8

theorem U3_family_sum_one (c : F) :
    U3_family c false false false + U3_family c false false true +
    U3_family c false true false  + U3_family c false true true +
    U3_family c true false false  + U3_family c true false true +
    U3_family c true true false   + U3_family c true true true = 1 := by
  have h8 : (8 : F) ≠ 0 := nat_ne_zero 8 (by omega)
  have hA : (1 + 3 * c) / 8 * 8 = 1 + 3 * c := div_mul_cancel h8
  have hB : (1 - c) / 8 * 8 = 1 - c := div_mul_cancel h8
  unfold U3_family
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  simp only [hft, htf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply mul_right_cancel h8
  grind

theorem U_star_entries :
    U_star (F := F) false false false = 107 / 256 ∧
    U_star (F := F) true true true = 107 / 256 ∧
    U_star (F := F) false false true = 7 / 256 := by
  have h256 : (256 : F) ≠ 0 := nat_ne_zero 256 (by omega)
  have h32 : (32 : F) ≠ 0 := nat_ne_zero 32 (by omega)
  have h8 : (8 : F) ≠ 0 := nat_ne_zero 8 (by omega)
  have h256_eq : (256 : F) = 8 * 32 := by grind
  have h25 : (25 / 32 : F) * 32 = 25 := div_mul_cancel h32
  have hA : (1 + 3 * (25 / 32 : F)) / 8 * 8 = 1 + 3 * (25 / 32) := div_mul_cancel h8
  have hB : (1 - (25 / 32 : F)) / 8 * 8 = 1 - (25 / 32) := div_mul_cancel h8
  unfold U_star U3_family
  have hft : (false == true) = false := rfl
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hft, Bool.and_false, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel h256; rw [div_mul_cancel h256]; grind
  · apply mul_right_cancel h256; rw [div_mul_cancel h256]; grind
  · apply mul_right_cancel h256; rw [div_mul_cancel h256]; grind

theorem U_star_strictly_positive : ∀ i j k : Bool, (0 : F) < U_star i j k := by
  have h32 : (0 : F) < 32 := nat_pos 32 (by omega)
  have hc0 : (0 : F) < 25 / 32 := div_pos (nat_pos 25 (by omega)) h32
  have hc1 : (25 / 32 : F) < 1 := by
    have hlt : (25 : F) < 32 := fofNat_lt (m := 25) (n := 32) (by omega)
    have hmul := mul_lt_mul_of_pos_right (inv_pos h32) hlt
    rw [mul_inv_cancel (ne_of_gt h32)] at hmul
    exact hmul
  exact U3_family_strictly_positive hc0 hc1

theorem U_star_sum_one :
    U_star (F := F) false false false + U_star false false true +
    U_star false true false  + U_star false true true +
    U_star true false false  + U_star true false true +
    U_star true true false   + U_star true true true = 1 :=
  U3_family_sum_one (25 / 32)

/-- Exact squared Euclidean distance for 2×2×2 tensors. -/
def distSq3 (U : Bool → Bool → Bool → F) (q1 q2 q3 : F) : F :=
  (segreParam3 q1 q2 q3 false false false - U false false false) ^ 2 +
  (segreParam3 q1 q2 q3 false false true  - U false false true)  ^ 2 +
  (segreParam3 q1 q2 q3 false true false  - U false true false)  ^ 2 +
  (segreParam3 q1 q2 q3 false true true   - U false true true)   ^ 2 +
  (segreParam3 q1 q2 q3 true false false  - U true false false)  ^ 2 +
  (segreParam3 q1 q2 q3 true false true   - U true false true)   ^ 2 +
  (segreParam3 q1 q2 q3 true true false   - U true true false)   ^ 2 +
  (segreParam3 q1 q2 q3 true true true    - U true true true)    ^ 2

/-- Exact partial derivatives of distSq3 with respect to q1, q2, q3. -/
def dbernoulli (b : Bool) : F := if b then -1 else 1

def grad3_q1 (U : Bool → Bool → Bool → F) (q1 q2 q3 : F) : F :=
  2 * (
    (segreParam3 q1 q2 q3 false false false - U false false false) * (dbernoulli false * bernoulli q2 false * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 false false true  - U false false true)  * (dbernoulli false * bernoulli q2 false * bernoulli q3 true) +
    (segreParam3 q1 q2 q3 false true false  - U false true false)  * (dbernoulli false * bernoulli q2 true  * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 false true true   - U false true true)   * (dbernoulli false * bernoulli q2 true  * bernoulli q3 true) +
    (segreParam3 q1 q2 q3 true false false  - U true false false)  * (dbernoulli true  * bernoulli q2 false * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 true false true   - U true false true)   * (dbernoulli true  * bernoulli q2 false * bernoulli q3 true) +
    (segreParam3 q1 q2 q3 true true false   - U true true false)   * (dbernoulli true  * bernoulli q2 true  * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 true true true    - U true true true)    * (dbernoulli true  * bernoulli q2 true  * bernoulli q3 true)
  )

def grad3_q2 (U : Bool → Bool → Bool → F) (q1 q2 q3 : F) : F :=
  2 * (
    (segreParam3 q1 q2 q3 false false false - U false false false) * (bernoulli q1 false * dbernoulli false * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 false false true  - U false false true)  * (bernoulli q1 false * dbernoulli false * bernoulli q3 true) +
    (segreParam3 q1 q2 q3 false true false  - U false true false)  * (bernoulli q1 false * dbernoulli true  * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 false true true   - U false true true)   * (bernoulli q1 false * dbernoulli true  * bernoulli q3 true) +
    (segreParam3 q1 q2 q3 true false false  - U true false false)  * (bernoulli q1 true  * dbernoulli false * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 true false true   - U true false true)   * (bernoulli q1 true  * dbernoulli false * bernoulli q3 true) +
    (segreParam3 q1 q2 q3 true true false   - U true true false)   * (bernoulli q1 true  * dbernoulli true  * bernoulli q3 false) +
    (segreParam3 q1 q2 q3 true true true    - U true true true)    * (bernoulli q1 true  * dbernoulli true  * bernoulli q3 true)
  )

def grad3_q3 (U : Bool → Bool → Bool → F) (q1 q2 q3 : F) : F :=
  2 * (
    (segreParam3 q1 q2 q3 false false false - U false false false) * (bernoulli q1 false * bernoulli q2 false * dbernoulli false) +
    (segreParam3 q1 q2 q3 false false true  - U false false true)  * (bernoulli q1 false * bernoulli q2 false * dbernoulli true) +
    (segreParam3 q1 q2 q3 false true false  - U false true false)  * (bernoulli q1 false * bernoulli q2 true  * dbernoulli false) +
    (segreParam3 q1 q2 q3 false true true   - U false true true)   * (bernoulli q1 false * bernoulli q2 true  * dbernoulli true) +
    (segreParam3 q1 q2 q3 true false false  - U true false false)  * (bernoulli q1 true  * bernoulli q2 false * dbernoulli false) +
    (segreParam3 q1 q2 q3 true false true   - U true false true)   * (bernoulli q1 true  * bernoulli q2 false * dbernoulli true) +
    (segreParam3 q1 q2 q3 true true false   - U true true false)   * (bernoulli q1 true  * bernoulli q2 true  * dbernoulli false) +
    (segreParam3 q1 q2 q3 true true true    - U true true true)    * (bernoulli q1 true  * bernoulli q2 true  * dbernoulli true)
  )

def isCrit3 (U : Bool → Bool → Bool → F) (q1 q2 q3 : F) : Prop :=
  grad3_q1 U q1 q2 q3 = 0 ∧ grad3_q2 U q1 q2 q3 = 0 ∧ grad3_q3 U q1 q2 q3 = 0

/-- Exact Walsh-Hadamard reduction of the 2×2×2 critical equations for U3_family c. -/
theorem grad3_family_wh_eq (c q1 q2 q3 : F) :
    2 * grad3_q1 (U3_family c) q1 q2 q3 =
      (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) * (1 + (2 * q3 - 1) ^ 2) -
      c * ((2 * q2 - 1) + (2 * q3 - 1)) ∧
    2 * grad3_q2 (U3_family c) q1 q2 q3 =
      (2 * q2 - 1) * (1 + (2 * q1 - 1) ^ 2) * (1 + (2 * q3 - 1) ^ 2) -
      c * ((2 * q1 - 1) + (2 * q3 - 1)) ∧
    2 * grad3_q3 (U3_family c) q1 q2 q3 =
      (2 * q3 - 1) * (1 + (2 * q1 - 1) ^ 2) * (1 + (2 * q2 - 1) ^ 2) -
      c * ((2 * q1 - 1) + (2 * q2 - 1)) := by
  have h8 : (8 : F) ≠ 0 := nat_ne_zero 8 (by omega)
  have h1 : (1 + 3 * c) / 8 * 8 = 1 + 3 * c := div_mul_cancel h8
  have h2 : (1 - c) / 8 * 8 = 1 - c := div_mul_cancel h8
  unfold grad3_q1 grad3_q2 grad3_q3 U3_family segreParam3 bernoulli dbernoulli
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hft, htf, Bool.and_false, Bool.false_and,
             Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel h8; grind
  · apply mul_right_cancel h8; grind
  · apply mul_right_cancel h8; grind

/-- Key algebraic lemma: for every c ∈ (0, 1], every real critical point of U3_family c
    must lie on the diagonal X = Y = Z! -/
theorem crit3_family_must_be_diagonal {c X Y Z : F}
    (hc0 : (0 : F) < c) (hc1 : c ≤ 1)
    (e1 : X * (1 + Y ^ 2) * (1 + Z ^ 2) = c * (Y + Z))
    (e2 : Y * (1 + X ^ 2) * (1 + Z ^ 2) = c * (X + Z))
    (e3 : Z * (1 + X ^ 2) * (1 + Y ^ 2) = c * (X + Y)) :
    X = Y ∧ Y = Z := by
  -- Helper: if two coordinates are equal (say A = B) then all three are equal (A = C)
  have htwo : ∀ {A C : F},
      A * (1 + A ^ 2) * (1 + C ^ 2) = c * (A + C) →
      C * (1 + A ^ 2) * (1 + A ^ 2) = c * (A + A) →
      A = C := by
    intro A C hA hC
    by_cases hA0 : A = 0
    · rw [hA0] at hC
      have hC0 : C = 0 := by grind
      rw [hA0, hC0]
    · -- Eliminate C = 2*c*A / (1 + A^2)^2; let u = 1 + A^2 >= 1
      let u := 1 + A ^ 2
      have hA2 : (0 : F) < A ^ 2 := by
        have : A ^ 2 = A * A := by grind
        rw [this]; exact sq_pos hA0
      have hu_pos : (0 : F) < u := add_pos zero_lt_one hA2
      have hpoly : A * ((u ^ 2 - 2 * c) * (u ^ 2 - c * u + 2 * c)) = 0 := by
        have h1 : C * u ^ 2 = 2 * c * A := by grind
        have h2 : A * u * (1 + C ^ 2) = c * (A + C) := by grind
        -- Multiply h2 by u^4 and substitute C * u^2 = 2*c*A
        have h3 : A * u * (u ^ 4 + (C * u ^ 2) ^ 2) = c * (A * u ^ 4 + (C * u ^ 2) * u ^ 2) := by grind
        rw [h1] at h3
        -- Since u = 1 + A^2, A^2 = u - 1, so:
        have hA2u : A ^ 2 = u - 1 := by grind
        have h4 : A * (u ^ 5 + 4 * c ^ 2 * (u - 1) * u - c * u ^ 4 - 2 * c ^ 2 * u ^ 2) = 0 := by
          have : (2 * c * A) ^ 2 = 4 * c ^ 2 * (u - 1) := by grind
          grind
        have h5 : u ^ 5 + 4 * c ^ 2 * (u - 1) * u - c * u ^ 4 - 2 * c ^ 2 * u ^ 2 =
                  u * ((u ^ 2 - 2 * c) * (u ^ 2 - c * u + 2 * c)) := by grind
        rw [h5] at h4
        have h6 : u * (A * ((u ^ 2 - 2 * c) * (u ^ 2 - c * u + 2 * c))) = 0 := by grind
        rcases mul_eq_zero h6 with hu0 | hrest
        · exact False.elim (ne_of_gt hu_pos hu0)
        · exact hrest
      rcases mul_eq_zero hpoly with hA0' | hfac
      · exact False.elim (hA0 hA0')
      · rcases mul_eq_zero hfac with hu2c | hquad
        · -- u^2 = 2*c => C * (2*c) = 2*c*A => C = A!
          have hu2 : u ^ 2 = 2 * c := sub_eq_zero.mp hu2c
          have h2c : (0 : F) < 2 * c := mul_pos (nat_pos 2 (by omega)) hc0
          have hCA : (2 * c) * C = (2 * c) * A := by
            have : C * u ^ 2 = 2 * c * A := by grind
            rw [hu2] at this; grind
          exact (mul_left_cancel (ne_of_gt h2c) hCA).symm
        · -- u^2 - c*u + 2*c > 0 since 4*(u^2 - c*u + 2*c) = (2u - c)^2 + c*(8 - c) > 0!
          exfalso
          have h8mc : (0 : F) < 8 - c := by
            have h18 : (1 : F) < 8 := fofNat_lt (m := 1) (n := 8) (by omega)
            exact sub_pos.mpr (lt_of_le_of_lt hc1 h18)
          have h4pos : (0 : F) < 4 * (u ^ 2 - c * u + 2 * c) := by
            have hid : 4 * (u ^ 2 - c * u + 2 * c) = (2 * u - c) ^ 2 + c * (8 - c) := by grind
            rw [hid]
            have hsq : (0 : F) ≤ (2 * u - c) ^ 2 := by
              have : (2 * u - c) ^ 2 = (2 * u - c) * (2 * u - c) := by grind
              rw [this]; exact sq_nonneg _
            exact add_pos_of_nonneg_of_pos hsq (mul_pos hc0 h8mc)
          rw [hquad, mul_zero] at h4pos
          exact lt_irrefl 0 h4pos
  -- Now split on whether any two of X, Y, Z are equal
  by_cases hXY : X = Y
  · rw [hXY] at e1 e3 ⊢
    exact ⟨rfl, htwo e1 e3⟩
  · by_cases hYZ : Y = Z
    · rw [hYZ] at e2 e1 ⊢
      have e2' : Z * (1 + Z ^ 2) * (1 + X ^ 2) = c * (Z + X) := by grind
      have e1' : X * (1 + Z ^ 2) * (1 + Z ^ 2) = c * (Z + Z) := by grind
      exact ⟨(htwo e2' e1').symm, rfl⟩
    · by_cases hXZ : X = Z
      · rw [hXZ] at e1 e2 ⊢
        have e1' : Z * (1 + Z ^ 2) * (1 + Y ^ 2) = c * (Z + Y) := by grind
        have e2' : Y * (1 + Z ^ 2) * (1 + Z ^ 2) = c * (Z + Z) := by grind
        exact ⟨htwo e1' e2', (htwo e1' e2').symm⟩
      · -- All three pairwise distinct: derive X*Y > 1, Y*Z > 1, X*Z > 1, then contradiction!
        exfalso
        have hdiff_gt1 : ∀ {A B C : F}, A ≠ B →
            A * (1 + B ^ 2) * (1 + C ^ 2) = c * (B + C) →
            B * (1 + A ^ 2) * (1 + C ^ 2) = c * (A + C) →
            1 < A * B := by
          intro A B C hAB hA hB
          have hsub : (A - B) * ((1 + C ^ 2) * (1 - A * B) + c) = 0 := by grind
          have hABne : A - B ≠ 0 := fun h => hAB (sub_eq_zero.mp h)
          rcases mul_eq_zero hsub with h0 | hfac
          · exact False.elim (hABne h0)
          · have h1C2 : (0 : F) < 1 + C ^ 2 := by
              have : C ^ 2 = C * C := by grind
              rw [this]; exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg C)
            have hprod : (1 + C ^ 2) * (A * B - 1) = c := by grind
            have hpos : (0 : F) < (1 + C ^ 2) * (A * B - 1) := by rw [hprod]; exact hc0
            have hdiv := mul_lt_mul_of_pos_left (inv_pos h1C2) hpos
            rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h1C2), one_mul] at hdiv
            exact sub_pos.mp hdiv
        have hXY1 : 1 < X * Y := hdiff_gt1 (C := Z) hXY e1 e2
        have hYZ1 : 1 < Y * Z := hdiff_gt1 (C := X) hYZ (by grind) (by grind)
        have hXZ1 : 1 < X * Z := hdiff_gt1 (C := Y) hXZ (by grind) (by grind)
        -- Show X, Y, Z all have the same sign (all > 0 or all < 0)
        rcases OrderedField.lt_trichotomy (0 : F) X with hXpos | hX0 | hXneg
        · -- X > 0 => Y > 0 and Z > 0
          have hYpos : (0 : F) < Y := by
            rcases OrderedField.lt_trichotomy (0 : F) Y with h | h | h
            · exact h
            · rw [← h, mul_zero] at hXY1; exact False.elim (lt_asymm zero_lt_one hXY1)
            · exfalso
              have hneg : (0 : F) < X * (-Y) := mul_pos hXpos (neg_pos_of_neg h)
              rw [mul_neg] at hneg
              have hlt0 : X * Y < 0 := by
                have := neg_lt_zero_of_pos hneg; rw [neg_neg] at this; exact this
              exact lt_asymm zero_lt_one (lt_trans hXY1 hlt0)
          have hZpos : (0 : F) < Z := by
            rcases OrderedField.lt_trichotomy (0 : F) Z with h | h | h
            · exact h
            · rw [← h, mul_zero] at hXZ1; exact False.elim (lt_asymm zero_lt_one hXZ1)
            · exfalso
              have hneg : (0 : F) < X * (-Z) := mul_pos hXpos (neg_pos_of_neg h)
              rw [mul_neg] at hneg
              have hlt0 : X * Z < 0 := by
                have := neg_lt_zero_of_pos hneg; rw [neg_neg] at this; exact this
              exact lt_asymm zero_lt_one (lt_trans hXZ1 hlt0)
          -- Now X*Y^2 > Y, X*Z^2 > Z, X > 0, X*Y^2*Z^2 > 0 => X*(1+Y^2)*(1+Z^2) > Y + Z >= c*(Y+Z)!
          have hXY2 : Y < X * Y ^ 2 := by
            have := mul_lt_mul_of_pos_right hYpos hXY1
            rw [one_mul] at this
            have heq : X * Y * Y = X * Y ^ 2 := by grind
            rw [heq] at this; exact this
          have hXZ2 : Z < X * Z ^ 2 := by
            have := mul_lt_mul_of_pos_right hZpos hXZ1
            rw [one_mul] at this
            have heq : X * Z * Z = X * Z ^ 2 := by grind
            rw [heq] at this; exact this
          have hXYZ : (0 : F) < X * Y ^ 2 * Z ^ 2 :=
            mul_pos (mul_pos hXpos (pow_pos hYpos 2)) (pow_pos hZpos 2)
          have hLHS : Y + Z < X * (1 + Y ^ 2) * (1 + Z ^ 2) := by
            have hexp : X * (1 + Y ^ 2) * (1 + Z ^ 2) = X + X * Y ^ 2 + X * Z ^ 2 + X * Y ^ 2 * Z ^ 2 := by grind
            rw [hexp]
            have h1 := add_lt_add hXY2 hXZ2
            have h2 := add_pos hXpos hXYZ
            have h3 := add_lt_add h1 h2
            rw [add_zero] at h3
            have hR : X * Y ^ 2 + X * Z ^ 2 + (X + X * Y ^ 2 * Z ^ 2) =
                      X + X * Y ^ 2 + X * Z ^ 2 + X * Y ^ 2 * Z ^ 2 := by grind
            rw [hR] at h3; exact h3
          have hRHS : c * (Y + Z) ≤ Y + Z := by
            have := mul_le_mul_of_nonneg_right (le_of_lt (add_pos hYpos hZpos)) hc1
            rw [one_mul] at this; exact this
          rw [e1] at hLHS
          exact not_lt_of_le hRHS hLHS
        · rw [← hX0, zero_mul] at hXY1; exact lt_asymm zero_lt_one hXY1
        · -- X < 0 => -X > 0, -Y > 0, -Z > 0: negate all three!
          have hXpos : (0 : F) < -X := neg_pos_of_neg hXneg
          have hXY1' : 1 < (-X) * (-Y) := by rw [neg_mul_neg]; exact hXY1
          have hXZ1' : 1 < (-X) * (-Z) := by rw [neg_mul_neg]; exact hXZ1
          have hYpos : (0 : F) < -Y := by
            rcases OrderedField.lt_trichotomy (0 : F) (-Y) with h | h | h
            · exact h
            · rw [← h, mul_zero] at hXY1'; exact False.elim (lt_asymm zero_lt_one hXY1')
            · exfalso
              have hneg : (0 : F) < (-X) * (-(-Y)) := mul_pos hXpos (neg_pos_of_neg h)
              rw [mul_neg] at hneg
              have hlt0 : (-X) * (-Y) < 0 := by
                have := neg_lt_zero_of_pos hneg; rw [neg_neg] at this; exact this
              exact lt_asymm zero_lt_one (lt_trans hXY1' hlt0)
          have hZpos : (0 : F) < -Z := by
            rcases OrderedField.lt_trichotomy (0 : F) (-Z) with h | h | h
            · exact h
            · rw [← h, mul_zero] at hXZ1'; exact False.elim (lt_asymm zero_lt_one hXZ1')
            · exfalso
              have hneg : (0 : F) < (-X) * (-(-Z)) := mul_pos hXpos (neg_pos_of_neg h)
              rw [mul_neg] at hneg
              have hlt0 : (-X) * (-Z) < 0 := by
                have := neg_lt_zero_of_pos hneg; rw [neg_neg] at this; exact this
              exact lt_asymm zero_lt_one (lt_trans hXZ1' hlt0)
          have hXY2 : -Y < (-X) * (-Y) ^ 2 := by
            have := mul_lt_mul_of_pos_right hYpos hXY1'
            rw [one_mul] at this
            have heq : (-X) * (-Y) * (-Y) = (-X) * (-Y) ^ 2 := by grind
            rw [heq] at this; exact this
          have hXZ2 : -Z < (-X) * (-Z) ^ 2 := by
            have := mul_lt_mul_of_pos_right hZpos hXZ1'
            rw [one_mul] at this
            have heq : (-X) * (-Z) * (-Z) = (-X) * (-Z) ^ 2 := by grind
            rw [heq] at this; exact this
          have hXYZ : (0 : F) < (-X) * (-Y) ^ 2 * (-Z) ^ 2 :=
            mul_pos (mul_pos hXpos (pow_pos hYpos 2)) (pow_pos hZpos 2)
          have hLHS : (-Y) + (-Z) < (-X) * (1 + (-Y) ^ 2) * (1 + (-Z) ^ 2) := by
            have hexp : (-X) * (1 + (-Y) ^ 2) * (1 + (-Z) ^ 2) =
                        (-X) + (-X) * (-Y) ^ 2 + (-X) * (-Z) ^ 2 + (-X) * (-Y) ^ 2 * (-Z) ^ 2 := by grind
            rw [hexp]
            have h1 := add_lt_add hXY2 hXZ2
            have h2 := add_pos hXpos hXYZ
            have h3 := add_lt_add h1 h2
            rw [add_zero] at h3
            have hR : (-X) * (-Y) ^ 2 + (-X) * (-Z) ^ 2 + ((-X) + (-X) * (-Y) ^ 2 * (-Z) ^ 2) =
                      (-X) + (-X) * (-Y) ^ 2 + (-X) * (-Z) ^ 2 + (-X) * (-Y) ^ 2 * (-Z) ^ 2 := by grind
            rw [hR] at h3; exact h3
          have e1' : (-X) * (1 + (-Y) ^ 2) * (1 + (-Z) ^ 2) = c * ((-Y) + (-Z)) := by grind
          have hRHS : c * ((-Y) + (-Z)) ≤ (-Y) + (-Z) := by
            have := mul_le_mul_of_nonneg_right (le_of_lt (add_pos hYpos hZpos)) hc1
            rw [one_mul] at this; exact this
          rw [e1'] at hLHS
          exact not_lt_of_le hRHS hLHS

/-- Theorem 3a (Complete Classification of Real Critical Points of U*):
    For the strictly positive 2×2×2 probability tensor U* ∈ Δ_7^o, the affine ED critical
    equations have EXACTLY THREE solutions in F³: (1/2,1/2,1/2), (3/4,3/4,3/4), (1/4,1/4,1/4). -/
theorem U_star_crits_complete (q1 q2 q3 : F) :
    isCrit3 (U_star (F := F)) q1 q2 q3 ↔
    (q1 = 1 / 2 ∧ q2 = 1 / 2 ∧ q3 = 1 / 2) ∨
    (q1 = 3 / 4 ∧ q2 = 3 / 4 ∧ q3 = 3 / 4) ∨
    (q1 = 1 / 4 ∧ q2 = 1 / 4 ∧ q3 = 1 / 4) := by
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have h4 : (4 : F) ≠ 0 := nat_ne_zero 4 (by omega)
  have h32 : (32 : F) ≠ 0 := nat_ne_zero 32 (by omega)
  have h32pos : (0 : F) < 32 := nat_pos 32 (by omega)
  have hc0 : (0 : F) < 25 / 32 := div_pos (nat_pos 25 (by omega)) h32pos
  have hc1 : (25 / 32 : F) ≤ 1 := by
    have hlt : (25 : F) < 32 := fofNat_lt (m := 25) (n := 32) (by omega)
    have hmul := mul_lt_mul_of_pos_right (inv_pos h32pos) hlt
    rw [mul_inv_cancel h32] at hmul
    exact le_of_lt hmul
  have hwh := grad3_family_wh_eq (25 / 32 : F) q1 q2 q3
  constructor
  · intro h
    rcases h with ⟨g1, g2, g3⟩
    unfold U_star at g1 g2 g3
    have e1 : (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) * (1 + (2 * q3 - 1) ^ 2) =
              (25 / 32) * ((2 * q2 - 1) + (2 * q3 - 1)) := by
      have := hwh.1; rw [g1, mul_zero] at this; exact sub_eq_zero.mp this.symm
    have e2 : (2 * q2 - 1) * (1 + (2 * q1 - 1) ^ 2) * (1 + (2 * q3 - 1) ^ 2) =
              (25 / 32) * ((2 * q1 - 1) + (2 * q3 - 1)) := by
      have := hwh.2.1; rw [g2, mul_zero] at this; exact sub_eq_zero.mp this.symm
    have e3 : (2 * q3 - 1) * (1 + (2 * q1 - 1) ^ 2) * (1 + (2 * q2 - 1) ^ 2) =
              (25 / 32) * ((2 * q1 - 1) + (2 * q2 - 1)) := by
      have := hwh.2.2; rw [g3, mul_zero] at this; exact sub_eq_zero.mp this.symm
    have hdiag := crit3_family_must_be_diagonal hc0 hc1 e1 e2 e3
    have hq12 : q1 = q2 := by
      have : 2 * q1 = 2 * q2 := by grind
      exact mul_left_cancel h2 this
    have hq23 : q2 = q3 := by
      have : 2 * q2 = 2 * q3 := by grind
      exact mul_left_cancel h2 this
    subst hq12; subst hq23
    let X := 2 * q1 - 1
    have hXeq : X * ((1 + X ^ 2) ^ 2 - 2 * (25 / 32)) = 0 := by grind
    have hmul16 : 16 * (X * ((1 + X ^ 2) ^ 2 - 2 * (25 / 32))) =
                  X * (2 * X - 1) * (2 * X + 1) * (4 * X ^ 2 + 9) := by
      have h25 : 16 * (2 * (25 / 32 : F)) = 25 := by
        have : (16 : F) * 2 = 32 := by grind
        rw [← mul_assoc, this, mul_comm, div_mul_cancel h32]
      grind
    rw [hXeq, mul_zero] at hmul16
    have hpos9 : (0 : F) < 4 * X ^ 2 + 9 := by
      have hsq : (0 : F) ≤ X ^ 2 := by
        have : X ^ 2 = X * X := by grind
        rw [this]; exact sq_nonneg X
      exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (nat_pos 4 (by omega))) hsq) (nat_pos 9 (by omega))
    rcases mul_eq_zero hmul16.symm with h123 | h9
    · rcases mul_eq_zero h123 with h12 | hm
      · rcases mul_eq_zero h12 with h0 | hp
        · left
          have hq : q1 = 1 / 2 := by apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
          exact ⟨hq, hq, hq⟩
        · right; left
          have hq : q1 = 3 / 4 := by apply mul_right_cancel h4; rw [div_mul_cancel h4]; grind
          exact ⟨hq, hq, hq⟩
      · right; right
        have hq : q1 = 1 / 4 := by apply mul_right_cancel h4; rw [div_mul_cancel h4]; grind
        exact ⟨hq, hq, hq⟩
    · exact False.elim (ne_of_gt hpos9 h9)
  · intro h
    unfold isCrit3 U_star
    have hcancel : ∀ a : F, 2 * a = 0 → a = 0 := fun a ha =>
      mul_left_cancel h2 (by rw [ha, mul_zero])
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h2h : (2 : F) * (1 / 2) = 1 := by rw [mul_comm, div_mul_cancel h2]
      exact ⟨hcancel _ (by rw [hwh.1]; grind), hcancel _ (by rw [hwh.2.1]; grind),
             hcancel _ (by rw [hwh.2.2]; grind)⟩
    · have h4_34 : (4 : F) * (3 / 4) = 3 := by rw [mul_comm, div_mul_cancel h4]
      have h2_34 : (2 : F) * (3 / 4) - 1 = 1 / 2 := by
        apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
      have hcalc : (1 / 2 : F) * (1 + (1 / 2) ^ 2) * (1 + (1 / 2) ^ 2) = (25 / 32) * ((1 / 2) + (1 / 2)) := by
        apply mul_right_cancel h32
        have h32_eq : (32 : F) = 2 * 2 ^ 2 * 2 ^ 2 := by grind
        have h2h : (1 / 2 : F) * 2 = 1 := div_mul_cancel h2
        have hp2 : (1 / 2 : F) ^ 2 * 2 ^ 2 = 1 := by rw [← pow_mul_distr, h2h]; grind
        have hL : (1 / 2 : F) * (1 + (1 / 2) ^ 2) * (1 + (1 / 2) ^ 2) * 32 = 25 := by
          have : (1 + (1 / 2 : F) ^ 2) * 2 ^ 2 = 5 := by rw [right_distrib, one_mul, hp2]; grind
          grind
        have hR : (25 / 32 : F) * ((1 / 2) + (1 / 2)) * 32 = 25 := by
          have hs : (1 / 2 : F) + (1 / 2) = 1 := by apply mul_right_cancel h2; rw [right_distrib, h2h]; grind
          rw [hs, mul_one, div_mul_cancel h32]
        rw [hL, hR]
      exact ⟨hcancel _ (by rw [hwh.1, h2_34, hcalc, sub_self]),
             hcancel _ (by rw [hwh.2.1, h2_34, hcalc, sub_self]),
             hcancel _ (by rw [hwh.2.2, h2_34, hcalc, sub_self])⟩
    · have h4_14 : (4 : F) * (1 / 4) = 1 := by rw [mul_comm, div_mul_cancel h4]
      have h2_14 : (2 : F) * (1 / 4) - 1 = -(1 / 2) := by
        apply mul_right_cancel h2; rw [neg_mul, div_mul_cancel h2]; grind
      have hcalc : (-(1 / 2 : F)) * (1 + (-(1 / 2)) ^ 2) * (1 + (-(1 / 2)) ^ 2) =
                   (25 / 32) * ((-(1 / 2)) + (-(1 / 2))) := by
        apply mul_right_cancel h32
        have h2h : (1 / 2 : F) * 2 = 1 := div_mul_cancel h2
        have hp2 : (1 / 2 : F) ^ 2 * 2 ^ 2 = 1 := by rw [← pow_mul_distr, h2h]; grind
        have hL : (-(1 / 2 : F)) * (1 + (-(1 / 2)) ^ 2) * (1 + (-(1 / 2)) ^ 2) * 32 = -25 := by
          have hsq : (-(1 / 2 : F)) ^ 2 = (1 / 2) ^ 2 := by grind
          rw [hsq]
          have : (1 + (1 / 2 : F) ^ 2) * 2 ^ 2 = 5 := by rw [right_distrib, one_mul, hp2]; grind
          grind
        have hR : (25 / 32 : F) * ((-(1 / 2)) + (-(1 / 2))) * 32 = -25 := by
          have hs : (-(1 / 2 : F)) + (-(1 / 2)) = -1 := by
            apply mul_right_cancel h2; rw [right_distrib, neg_mul, h2h]; grind
          rw [hs, mul_neg, mul_one, neg_mul, div_mul_cancel h32]
        rw [hL, hR]
      exact ⟨hcancel _ (by rw [hwh.1, h2_14, hcalc, sub_self]),
             hcancel _ (by rw [hwh.2.1, h2_14, hcalc, sub_self]),
             hcancel _ (by rw [hwh.2.2, h2_14, hcalc, sub_self])⟩

/-- Theorem 3b (Disproof of Boege-Petrovic-Sturmfels Conjecture 20 for 2×2×2):
    There exists a strictly positive 2×2×2 probability tensor U* ∈ Δ_7^o with at least three
    pairwise distinct critical points strictly inside (0,1)³. -/
theorem conjecture20_false_2x2x2 :
    (∀ i j k : Bool, (0 : F) < U_star i j k) ∧
    (U_star (F := F) false false false + U_star false false true +
     U_star false true false  + U_star false true true +
     U_star true false false  + U_star true false true +
     U_star true true false   + U_star true true true = 1) ∧
    isCrit3 (U_star (F := F)) (1 / 2) (1 / 2) (1 / 2) ∧
    isCrit3 (U_star (F := F)) (3 / 4) (3 / 4) (3 / 4) ∧
    isCrit3 (U_star (F := F)) (1 / 4) (1 / 4) (1 / 4) ∧
    (1 / 4 : F) < (1 / 2) ∧ (1 / 2 : F) < (3 / 4) ∧ (3 / 4 : F) < 1 ∧ (0 : F) < (1 / 4) := by
  have h4pos : (0 : F) < 4 := nat_pos 4 (by omega)
  have h4 : (4 : F) ≠ 0 := ne_of_gt h4pos
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have h12_eq : (1 / 2 : F) = 2 / 4 := by
    apply mul_right_cancel h4
    rw [div_mul_cancel h4]
    have : (4 : F) = 2 * 2 := by grind
    rw [this, ← mul_assoc, div_mul_cancel h2]; grind
  refine ⟨U_star_strictly_positive, U_star_sum_one,
    (U_star_crits_complete _ _ _).mpr (Or.inl ⟨rfl, rfl, rfl⟩),
    (U_star_crits_complete _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
    (U_star_crits_complete _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)),
    ?_, ?_, ?_, div_pos zero_lt_one h4pos⟩
  · rw [h12_eq]; exact mul_lt_mul_of_pos_right (inv_pos h4pos) (fofNat_lt (m := 1) (n := 2) (by omega))
  · rw [h12_eq]; exact mul_lt_mul_of_pos_right (inv_pos h4pos) (fofNat_lt (m := 2) (n := 3) (by omega))
  · have hmul := mul_lt_mul_of_pos_right (inv_pos h4pos) (nat_lt (F := F) 3 4 (by omega))
    rw [mul_inv_cancel h4] at hmul; exact hmul

/-- Theorem 3c (Non-degeneracy of all three critical points & strict global optimality of q^(±)):
    In Walsh-Hadamard coordinates, the symmetric 3×3 Hessian (1/2)H_X at (t,t,t) has diagonal
    entry a(t) = (1+t²)² and off-diagonal entry b(t) = 2t²(1+t²) - 25/32, with eigenvalues
    ev1 = a + 2b (mult 1) and ev2 = a - b (mult 2), and determinant ev1 * ev2².
    - At t = 0: ev1 = -9/16 < 0, ev2 = 57/32 > 0, det = -29241/16384 < 0 (non-degenerate saddle).
    - At t = ±1/2: ev1 = 5/4 > 0, ev2 = 55/32 > 0, det = 15125/4096 > 0 (strict local/global minima).
    - Objective values: distSq3(3/4) = distSq3(1/4) = 1651/8192 < 1875/8192 = distSq3(1/2). -/
def hess3Diag (t : F) : F := (1 + t ^ 2) ^ 2
def hess3Off (c t : F) : F := 2 * t ^ 2 * (1 + t ^ 2) - c
def hess3Det (c t : F) : F :=
  (hess3Diag t + 2 * hess3Off c t) * (hess3Diag t - hess3Off c t) ^ 2

theorem U_star_crits_nondegenerate :
    hess3Det (25 / 32 : F) 0 = -(29241 / 16384) ∧
    hess3Det (25 / 32 : F) 0 < 0 ∧
    hess3Det (25 / 32 : F) (1 / 2) = 15125 / 4096 ∧
    (0 : F) < hess3Det (25 / 32 : F) (1 / 2) ∧
    hess3Det (25 / 32 : F) (-(1 / 2)) = 15125 / 4096 ∧
    (0 : F) < hess3Diag (1 / 2) + 2 * hess3Off (25 / 32) (1 / 2) ∧
    (0 : F) < hess3Diag (1 / 2) - hess3Off (25 / 32) (1 / 2) := by
  have h32 : (32 : F) ≠ 0 := nat_ne_zero 32 (by omega)
  have h16384 : (16384 : F) ≠ 0 := nat_ne_zero 16384 (by omega)
  have h4096 : (4096 : F) ≠ 0 := nat_ne_zero 4096 (by omega)
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have h32_3 : (32 : F) ^ 3 = 32768 := by grind
  have h25_32 : (25 / 32 : F) * 32 = 25 := div_mul_cancel h32
  have h2h : (1 / 2 : F) * 2 = 1 := div_mul_cancel h2
  have hd0 : hess3Det (25 / 32 : F) 0 = -(29241 / 16384) := by
    unfold hess3Det hess3Diag hess3Off
    apply mul_right_cancel (nat_ne_zero 32768 (by omega))
    have hL : ((1 + (0 : F) ^ 2) ^ 2 + 2 * (2 * 0 ^ 2 * (1 + 0 ^ 2) - 25 / 32)) *
              ((1 + 0 ^ 2) ^ 2 - (2 * 0 ^ 2 * (1 + 0 ^ 2) - 25 / 32)) ^ 2 * 32768 = -58482 := by
      have hA : ((1 + (0 : F) ^ 2) ^ 2 + 2 * (2 * 0 ^ 2 * (1 + 0 ^ 2) - 25 / 32)) * 32 = -18 := by grind
      have hB : ((1 + (0 : F) ^ 2) ^ 2 - (2 * 0 ^ 2 * (1 + 0 ^ 2) - 25 / 32)) * 32 = 57 := by grind
      have hB2 : ((1 + (0 : F) ^ 2) ^ 2 - (2 * 0 ^ 2 * (1 + 0 ^ 2) - 25 / 32)) ^ 2 * 32 ^ 2 = 3249 := by
        rw [← pow_mul_distr, hB]; grind
      grind
    have hR : -(29241 / 16384 : F) * 32768 = -58482 := by
      have : (32768 : F) = 16384 * 2 := by grind
      rw [this, neg_mul, ← mul_assoc, div_mul_cancel h16384]; grind
    rw [hL, hR]
  have hd12 : hess3Det (25 / 32 : F) (1 / 2) = 15125 / 4096 := by
    unfold hess3Det hess3Diag hess3Off
    apply mul_right_cancel (nat_ne_zero 32768 (by omega))
    have hp2 : (1 / 2 : F) ^ 2 * 4 = 1 := by
      have : (4 : F) = 2 ^ 2 := by grind
      rw [this, ← pow_mul_distr, h2h]; grind
    have hA : ((1 + (1 / 2 : F) ^ 2) ^ 2 + 2 * (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) * 32 = 40 := by
      have h1 : (1 + (1 / 2 : F) ^ 2) * 4 = 5 := by rw [right_distrib, one_mul, hp2]; grind
      have h2' : (1 + (1 / 2 : F) ^ 2) ^ 2 * 16 = 25 := by
        have : (16 : F) = 4 ^ 2 := by grind
        rw [this, ← pow_mul_distr, h1]; grind
      grind
    have hB : ((1 + (1 / 2 : F) ^ 2) ^ 2 - (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) * 32 = 55 := by
      have h1 : (1 + (1 / 2 : F) ^ 2) * 4 = 5 := by rw [right_distrib, one_mul, hp2]; grind
      have h2' : (1 + (1 / 2 : F) ^ 2) ^ 2 * 16 = 25 := by
        have : (16 : F) = 4 ^ 2 := by grind
        rw [this, ← pow_mul_distr, h1]; grind
      grind
    have hB2 : ((1 + (1 / 2 : F) ^ 2) ^ 2 - (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) ^ 2 * 32 ^ 2 = 3025 := by
      rw [← pow_mul_distr, hB]; grind
    have hL : ((1 + (1 / 2 : F) ^ 2) ^ 2 + 2 * (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) *
              ((1 + (1 / 2) ^ 2) ^ 2 - (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) ^ 2 * 32768 = 121000 := by
      grind
    have hR : (15125 / 4096 : F) * 32768 = 121000 := by
      have : (32768 : F) = 4096 * 8 := by grind
      rw [this, ← mul_assoc, div_mul_cancel h4096]; grind
    rw [hL, hR]
  have hdm12 : hess3Det (25 / 32 : F) (-(1 / 2)) = hess3Det (25 / 32 : F) (1 / 2) := by
    unfold hess3Det hess3Diag hess3Off
    have hsq : (-(1 / 2 : F)) ^ 2 = (1 / 2) ^ 2 := by grind
    rw [hsq]
  have hev1 : (0 : F) < hess3Diag (1 / 2) + 2 * hess3Off (25 / 32) (1 / 2) := by
    unfold hess3Diag hess3Off
    have h32pos : (0 : F) < 32 := nat_pos 32 (by omega)
    have hp2 : (1 / 2 : F) ^ 2 * 4 = 1 := by
      have : (4 : F) = 2 ^ 2 := by grind
      rw [this, ← pow_mul_distr, h2h]; grind
    have hA : ((1 + (1 / 2 : F) ^ 2) ^ 2 + 2 * (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) * 32 = 40 := by
      have h1 : (1 + (1 / 2 : F) ^ 2) * 4 = 5 := by rw [right_distrib, one_mul, hp2]; grind
      have h2' : (1 + (1 / 2 : F) ^ 2) ^ 2 * 16 = 25 := by
        have : (16 : F) = 4 ^ 2 := by grind
        rw [this, ← pow_mul_distr, h1]; grind
      grind
    have hpos : (0 : F) < ((1 + (1 / 2 : F) ^ 2) ^ 2 + 2 * (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) * 32 := by
      rw [hA]; exact nat_pos 40 (by omega)
    have hdiv := mul_lt_mul_of_pos_right (inv_pos h32pos) hpos
    rw [zero_mul, mul_assoc, mul_inv_cancel h32, mul_one] at hdiv
    exact hdiv
  have hev2 : (0 : F) < hess3Diag (1 / 2) - hess3Off (25 / 32) (1 / 2) := by
    unfold hess3Diag hess3Off
    have h32pos : (0 : F) < 32 := nat_pos 32 (by omega)
    have hp2 : (1 / 2 : F) ^ 2 * 4 = 1 := by
      have : (4 : F) = 2 ^ 2 := by grind
      rw [this, ← pow_mul_distr, h2h]; grind
    have hB : ((1 + (1 / 2 : F) ^ 2) ^ 2 - (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) * 32 = 55 := by
      have h1 : (1 + (1 / 2 : F) ^ 2) * 4 = 5 := by rw [right_distrib, one_mul, hp2]; grind
      have h2' : (1 + (1 / 2 : F) ^ 2) ^ 2 * 16 = 25 := by
        have : (16 : F) = 4 ^ 2 := by grind
        rw [this, ← pow_mul_distr, h1]; grind
      grind
    have hpos : (0 : F) < ((1 + (1 / 2 : F) ^ 2) ^ 2 - (2 * (1 / 2) ^ 2 * (1 + (1 / 2) ^ 2) - 25 / 32)) * 32 := by
      rw [hB]; exact nat_pos 55 (by omega)
    have hdiv := mul_lt_mul_of_pos_right (inv_pos h32pos) hpos
    rw [zero_mul, mul_assoc, mul_inv_cancel h32, mul_one] at hdiv
    exact hdiv
  refine ⟨hd0, ?_, hd12, ?_, by rw [hdm12, hd12], hev1, hev2⟩
  · rw [hd0]; exact neg_lt_zero_of_pos (div_pos (nat_pos 29241 (by omega)) (nat_pos 16384 (by omega)))
  · rw [hd12]; exact div_pos (nat_pos 15125 (by omega)) (nat_pos 4096 (by omega))

theorem U_star_strictly_better_minima :
    distSq3 (U_star (F := F)) (3 / 4) (3 / 4) (3 / 4) = 1651 / 8192 ∧
    distSq3 (U_star (F := F)) (1 / 4) (1 / 4) (1 / 4) = 1651 / 8192 ∧
    distSq3 (U_star (F := F)) (1 / 2) (1 / 2) (1 / 2) = 1875 / 8192 ∧
    distSq3 (U_star (F := F)) (3 / 4) (3 / 4) (3 / 4) < distSq3 (U_star (F := F)) (1 / 2) (1 / 2) (1 / 2) := by
  have h8192 : (8192 : F) ≠ 0 := nat_ne_zero 8192 (by omega)
  have h256 : (256 : F) ≠ 0 := nat_ne_zero 256 (by omega)
  have h65536 : (65536 : F) ≠ 0 := nat_ne_zero 65536 (by omega)
  have h4 : (4 : F) ≠ 0 := nat_ne_zero 4 (by omega)
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have hent := U_star_entries (F := F)
  have hu_off : ∀ i j k : Bool, (i == j && j == k) = false → U_star (F := F) i j k = 7 / 256 := by
    intro i j k h
    have heq : U_star (F := F) i j k = U_star false false true := by
      unfold U_star U3_family; simp [h]
    rw [heq]; exact hent.2.2
  have h107 : (107 / 256 : F) * 256 = 107 := div_mul_cancel h256
  have h7 : (7 / 256 : F) * 256 = 7 := div_mul_cancel h256
  have h34 : (3 / 4 : F) * 4 = 3 := div_mul_cancel h4
  have h14 : (1 / 4 : F) * 4 = 1 := div_mul_cancel h4
  have h12 : (1 / 2 : F) * 2 = 1 := div_mul_cancel h2
  have hval34 : distSq3 (U_star (F := F)) (3 / 4) (3 / 4) (3 / 4) = 1651 / 8192 := by
    unfold distSq3 segreParam3 bernoulli
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hent.1, hent.2.1,
        hu_off false false true rfl, hu_off false true false rfl, hu_off false true true rfl,
        hu_off true false false rfl, hu_off true false true rfl, hu_off true true false rfl]
    apply mul_right_cancel h65536
    have hR : (1651 / 8192 : F) * 65536 = 13208 := by
      have : (65536 : F) = 8192 * 8 := by grind
      rw [this, ← mul_assoc, div_mul_cancel h8192]; grind
    have h65536_eq : (65536 : F) = 256 ^ 2 := by grind
    rw [hR]
    -- Each term (p - u)^2 * 256^2 = (256*p - 256*u)^2
    have h1m34 : (1 - 3 / 4 : F) * 4 = 1 := by rw [sub_mul, one_mul, h34]; grind
    have h64_4 : (256 : F) = 4 * 4 * 4 * 4 := by grind
    have hp1 : ((3 / 4 : F) * (3 / 4) * (3 / 4) - 107 / 256) * 256 = 1 := by grind
    have hp2 : ((3 / 4 : F) * (3 / 4) * (1 - 3 / 4) - 7 / 256) * 256 = 29 := by grind
    have hp3 : ((3 / 4 : F) * (1 - 3 / 4) * (1 - 3 / 4) - 7 / 256) * 256 = 5 := by grind
    have hp4 : ((1 - 3 / 4 : F) * (1 - 3 / 4) * (1 - 3 / 4) - 107 / 256) * 256 = -103 := by grind
    have hsq : ∀ x k : F, x * 256 = k → x ^ 2 * 65536 = k ^ 2 := fun x k hx => by
      rw [h65536_eq, ← pow_mul_distr, hx]
    have s1 := hsq _ 1 hp1
    have s2 := hsq _ 29 hp2
    have s3 := hsq _ 5 hp3
    have s4 := hsq _ (-103) hp4
    have hp2' : ((3 / 4 : F) * (1 - 3 / 4) * (3 / 4) - 7 / 256) * 256 = 29 := by grind
    have hp2'' : ((1 - 3 / 4 : F) * (3 / 4) * (3 / 4) - 7 / 256) * 256 = 29 := by grind
    have hp3' : ((1 - 3 / 4 : F) * (3 / 4) * (1 - 3 / 4) - 7 / 256) * 256 = 5 := by grind
    have hp3'' : ((1 - 3 / 4 : F) * (1 - 3 / 4) * (3 / 4) - 7 / 256) * 256 = 5 := by grind
    have s2' := hsq _ 29 hp2'
    have s2'' := hsq _ 29 hp2''
    have s3' := hsq _ 5 hp3'
    have s3'' := hsq _ 5 hp3''
    grind
  have hval14 : distSq3 (U_star (F := F)) (1 / 4) (1 / 4) (1 / 4) = 1651 / 8192 := by
    have hsym : distSq3 (U_star (F := F)) (1 / 4) (1 / 4) (1 / 4) =
                distSq3 (U_star (F := F)) (3 / 4) (3 / 4) (3 / 4) := by
      unfold distSq3 segreParam3 bernoulli
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hent.1, hent.2.1,
          hu_off false false true rfl, hu_off false true false rfl, hu_off false true true rfl,
          hu_off true false false rfl, hu_off true false true rfl, hu_off true true false rfl]
      have h1m14 : (1 - 1 / 4 : F) = 3 / 4 := by
        apply mul_right_cancel h4; rw [sub_mul, one_mul, h14, h34]; grind
      have h1m34 : (1 - 3 / 4 : F) = 1 / 4 := by
        apply mul_right_cancel h4; rw [sub_mul, one_mul, h34, h14]; grind
      rw [h1m14, h1m34]; grind
    rw [hsym, hval34]
  have hval12 : distSq3 (U_star (F := F)) (1 / 2) (1 / 2) (1 / 2) = 1875 / 8192 := by
    unfold distSq3 segreParam3 bernoulli
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hent.1, hent.2.1,
        hu_off false false true rfl, hu_off false true false rfl, hu_off false true true rfl,
        hu_off true false false rfl, hu_off true false true rfl, hu_off true true false rfl]
    apply mul_right_cancel h65536
    have hR : (1875 / 8192 : F) * 65536 = 15000 := by
      have : (65536 : F) = 8192 * 8 := by grind
      rw [this, ← mul_assoc, div_mul_cancel h8192]; grind
    have h65536_eq : (65536 : F) = 256 ^ 2 := by grind
    rw [hR]
    have h1m12 : (1 - 1 / 2 : F) = 1 / 2 := by
      apply mul_right_cancel h2; rw [sub_mul, one_mul, h12]; grind
    rw [h1m12]
    have hp1 : ((1 / 2 : F) * (1 / 2) * (1 / 2) - 107 / 256) * 256 = -75 := by grind
    have hp2 : ((1 / 2 : F) * (1 / 2) * (1 / 2) - 7 / 256) * 256 = 25 := by grind
    have hsq : ∀ x k : F, x * 256 = k → x ^ 2 * 65536 = k ^ 2 := fun x k hx => by
      rw [h65536_eq, ← pow_mul_distr, hx]
    have s1 := hsq _ (-75) hp1
    have s2 := hsq _ 25 hp2
    grind
  refine ⟨hval34, hval14, hval12, ?_⟩
  rw [hval34, hval12]
  exact mul_lt_mul_of_pos_right (inv_pos (nat_pos 8192 (by omega)))
    (fofNat_lt (m := 1651) (n := 1875) (by omega))

/-- Companion theorem: for U_{1/4} ∈ Δ_7^o (c = 1/4 ≤ 1/2), there is a UNIQUE real critical point
    (1/2, 1/2, 1/2). Thus BOTH 1 and 3 real critical points occur in Δ_7^o! -/
theorem U_quarter_unique_crit (q1 q2 q3 : F) :
    isCrit3 (U_quarter (F := F)) q1 q2 q3 ↔ q1 = 1 / 2 ∧ q2 = 1 / 2 ∧ q3 = 1 / 2 := by
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have h4pos : (0 : F) < 4 := nat_pos 4 (by omega)
  have h4 : (4 : F) ≠ 0 := ne_of_gt h4pos
  have hc0 : (0 : F) < 1 / 4 := div_pos zero_lt_one h4pos
  have hc1 : (1 / 4 : F) ≤ 1 := by
    have hmul := mul_lt_mul_of_pos_right (inv_pos h4pos) (nat_lt (F := F) 1 4 (by omega))
    rw [mul_inv_cancel h4] at hmul; exact le_of_lt hmul
  have hwh := grad3_family_wh_eq (1 / 4 : F) q1 q2 q3
  constructor
  · intro h
    rcases h with ⟨g1, g2, g3⟩
    unfold U_quarter at g1 g2 g3
    have e1 : (2 * q1 - 1) * (1 + (2 * q2 - 1) ^ 2) * (1 + (2 * q3 - 1) ^ 2) =
              (1 / 4) * ((2 * q2 - 1) + (2 * q3 - 1)) := by
      have := hwh.1; rw [g1, mul_zero] at this; exact sub_eq_zero.mp this.symm
    have e2 : (2 * q2 - 1) * (1 + (2 * q1 - 1) ^ 2) * (1 + (2 * q3 - 1) ^ 2) =
              (1 / 4) * ((2 * q1 - 1) + (2 * q3 - 1)) := by
      have := hwh.2.1; rw [g2, mul_zero] at this; exact sub_eq_zero.mp this.symm
    have e3 : (2 * q3 - 1) * (1 + (2 * q1 - 1) ^ 2) * (1 + (2 * q2 - 1) ^ 2) =
              (1 / 4) * ((2 * q1 - 1) + (2 * q2 - 1)) := by
      have := hwh.2.2; rw [g3, mul_zero] at this; exact sub_eq_zero.mp this.symm
    have hdiag := crit3_family_must_be_diagonal hc0 hc1 e1 e2 e3
    have hq12 : q1 = q2 := mul_left_cancel h2 (by grind)
    have hq23 : q2 = q3 := mul_left_cancel h2 (by grind)
    subst hq12; subst hq23
    let X := 2 * q1 - 1
    have hXeq : X * (2 * (1 + X ^ 2) ^ 2 - 1) = 0 := by
      have h1 : X * ((1 + X ^ 2) ^ 2 - 2 * (1 / 4)) = 0 := by grind
      have h4_14 : (1 / 4 : F) * 4 = 1 := div_mul_cancel h4
      have h2_14 : 2 * (2 * (1 / 4 : F)) = 1 := by grind
      have h2eq : 2 * (X * ((1 + X ^ 2) ^ 2 - 2 * (1 / 4))) = X * (2 * (1 + X ^ 2) ^ 2 - 1) := by grind
      rw [← h2eq, h1, mul_zero]
    have hpos : (0 : F) < 2 * (1 + X ^ 2) ^ 2 - 1 := by
      have hsq : (0 : F) ≤ X ^ 2 := by
        have : X ^ 2 = X * X := by grind
        rw [this]; exact sq_nonneg X
      have hsq4 : (0 : F) ≤ X ^ 4 := by
        have : X ^ 4 = X ^ 2 * X ^ 2 := by grind
        rw [this]; exact sq_nonneg (X ^ 2)
      have hid : 2 * (1 + X ^ 2) ^ 2 - 1 = 1 + 4 * X ^ 2 + 2 * X ^ 4 := by grind
      rw [hid]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt (nat_pos 4 (by omega))) hsq))
        (mul_nonneg (le_of_lt (nat_pos 2 (by omega))) hsq4)
    rcases mul_eq_zero hXeq with hX0 | h0
    · have hq : q1 = 1 / 2 := by apply mul_right_cancel h2; rw [div_mul_cancel h2]; grind
      exact ⟨hq, hq, hq⟩
    · exact False.elim (ne_of_gt hpos h0)
  · rintro ⟨rfl, rfl, rfl⟩
    unfold isCrit3 U_quarter
    have hcancel : ∀ a : F, 2 * a = 0 → a = 0 := fun a ha =>
      mul_left_cancel h2 (by rw [ha, mul_zero])
    have h2h : (2 : F) * (1 / 2) = 1 := by rw [mul_comm, div_mul_cancel h2]
    exact ⟨hcancel _ (by rw [hwh.1]; grind), hcancel _ (by rw [hwh.2.1]; grind),
           hcancel _ (by rw [hwh.2.2]; grind)⟩

end Case2x2x2

/-! ## Section 6: Theorem 4 — Infinite Family Disproving Conjecture 20 for Every Order d ≥ 3 -/

section AllOrdersD

variable {F : Type} [OrderedField F]

/-- Elementary Nat inequality: 5^k < 6^k - 2^k for all k ≥ 2. -/
theorem nat_five_pow_lt_six_sub_two : ∀ k : Nat, 2 ≤ k → 5 ^ k + 2 ^ k < 6 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero => decide
      | succ r =>
        have hprev : 5 ^ (r + 2) + 2 ^ (r + 2) < 6 ^ (r + 2) := ih (by omega)
        have h1 : 5 ^ (r + 2 + 1) + 2 ^ (r + 2 + 1) =
                  5 ^ (r + 2) * 5 + 2 ^ (r + 2) * 2 := rfl
        have h2 : 6 ^ (r + 2 + 1) = 6 ^ (r + 2) * 6 := rfl
        rw [h1, h2]
        omega

/-- Parameter c_d = 5^(d-1) / (6^(d-1) - 2^(d-1)) ∈ (0, 1) for every d ≥ 3. -/
def c_param (d : Nat) : F :=
  (5 : F) ^ (d - 1) / ((6 : F) ^ (d - 1) - (2 : F) ^ (d - 1))

theorem c_param_bounds {d : Nat} (hd : 3 ≤ d) :
    (0 : F) < c_param d ∧ c_param (F := F) d < 1 := by
  have hlt_nat : (5 : Nat) ^ (d - 1) + (2 : Nat) ^ (d - 1) < (6 : Nat) ^ (d - 1) :=
    nat_five_pow_lt_six_sub_two (d - 1) (by omega)
  have h5_eq : (fofNat ((5 : Nat) ^ (d - 1)) : F) = (5 : F) ^ (d - 1) := fofNat_pow 5 (d - 1)
  have h2_eq : (fofNat ((2 : Nat) ^ (d - 1)) : F) = (2 : F) ^ (d - 1) := fofNat_pow 2 (d - 1)
  have h6_eq : (fofNat ((6 : Nat) ^ (d - 1)) : F) = (6 : F) ^ (d - 1) := fofNat_pow 6 (d - 1)
  have hlt_F : (5 : F) ^ (d - 1) + (2 : F) ^ (d - 1) < (6 : F) ^ (d - 1) := by
    have := fofNat_lt (F := F) hlt_nat
    rw [fofNat_add, h5_eq, h2_eq, h6_eq] at this
    exact this
  have h5pos : (0 : F) < (5 : F) ^ (d - 1) := pow_pos (nat_pos 5 (by omega)) (d - 1)
  have hnum_lt_den : (5 : F) ^ (d - 1) < (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) := by
    rw [← sub_pos]
    have heq : (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) - (5 : F) ^ (d - 1) =
               (6 : F) ^ (d - 1) - ((5 : F) ^ (d - 1) + (2 : F) ^ (d - 1)) := by grind
    rw [heq]; exact sub_pos.mpr hlt_F
  have hden_pos : (0 : F) < (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) := lt_trans h5pos hnum_lt_den
  constructor
  · exact div_pos h5pos hden_pos
  · unfold c_param
    rw [div_def]
    have hmul := mul_lt_mul_of_pos_right (inv_pos hden_pos) hnum_lt_den
    rw [mul_inv_cancel (ne_of_gt hden_pos)] at hmul
    exact hmul

/-- Boolean predicates for the two all-0 and all-1 corners of {false, true}^d. -/
def isAllFalse : (d : Nat) → (Fin d → Bool) → Bool
  | 0, _ => true
  | d + 1, idx => !(idx ⟨0, Nat.zero_lt_succ d⟩) && isAllFalse d (fun i => idx i.succ)

def isAllTrue : (d : Nat) → (Fin d → Bool) → Bool
  | 0, _ => true
  | d + 1, idx => idx ⟨0, Nat.zero_lt_succ d⟩ && isAllTrue d (fun i => idx i.succ)

/-- The d-way strictly positive probability tensor U_d ∈ Δ_{2^d - 1}^o. -/
def U_d (d : Nat) (idx : Fin d → Bool) : F :=
  (1 - c_param d) / ((2 : F) ^ d) +
  (if isAllFalse d idx || isAllTrue d idx then c_param d / 2 else 0)

theorem sumBoolCube_const (d : Nat) (a : F) :
    sumBoolCube d (fun _ => a) = (2 : F) ^ d * a := by
  induction d with
  | zero =>
    simp only [sumBoolCube]
    change a = fone * a
    rw [← one_def, one_mul]
  | succ d ih =>
    simp only [sumBoolCube]
    rw [ih]
    grind

theorem sumBoolCube_allFalse (d : Nat) (a : F) :
    sumBoolCube d (fun idx => if isAllFalse d idx then a else 0) = a := by
  induction d with
  | zero => simp [sumBoolCube, isAllFalse]
  | succ d ih =>
    simp only [sumBoolCube, isAllFalse, Fin.cases_succ]
    have h0f : ∀ idx : Fin d → Bool, Fin.cases false idx ⟨0, Nat.zero_lt_succ d⟩ = false := fun _ => rfl
    have h0t : ∀ idx : Fin d → Bool, Fin.cases true idx ⟨0, Nat.zero_lt_succ d⟩ = true := fun _ => rfl
    simp only [h0f, h0t, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and,
               Bool.false_eq_true, ↓reduceIte]
    have hzero : sumBoolCube d (fun _ : Fin d → Bool => (0 : F)) = 0 := by
      rw [sumBoolCube_const, mul_zero]
    rw [ih, hzero, add_zero]

theorem sumBoolCube_allTrue (d : Nat) (a : F) :
    sumBoolCube d (fun idx => if isAllTrue d idx then a else 0) = a := by
  induction d with
  | zero => simp [sumBoolCube, isAllTrue]
  | succ d ih =>
    simp only [sumBoolCube, isAllTrue, Fin.cases_succ]
    have h0f : ∀ idx : Fin d → Bool, Fin.cases false idx ⟨0, Nat.zero_lt_succ d⟩ = false := fun _ => rfl
    have h0t : ∀ idx : Fin d → Bool, Fin.cases true idx ⟨0, Nat.zero_lt_succ d⟩ = true := fun _ => rfl
    simp only [h0f, h0t, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    have hzero : sumBoolCube d (fun _ : Fin d → Bool => (0 : F)) = 0 := by
      rw [sumBoolCube_const, mul_zero]
    rw [ih, hzero, zero_add]

theorem isAllFalse_and_allTrue_false {d : Nat} (hd : 1 ≤ d) (idx : Fin d → Bool) :
    ¬ (isAllFalse d idx = true ∧ isAllTrue d idx = true) := by
  cases d with
  | zero => omega
  | succ m =>
    simp only [isAllFalse, isAllTrue, Bool.and_eq_true, Bool.not_eq_true']
    intro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    rw [h1] at h2
    exact Bool.noConfusion h2

theorem U_d_strictly_positive {d : Nat} (hd : 3 ≤ d) (idx : Fin d → Bool) :
    (0 : F) < U_d d idx := by
  have hc := c_param_bounds (F := F) hd
  have h2d : (0 : F) < (2 : F) ^ d := pow_pos (nat_pos 2 (by omega)) d
  have hbase : (0 : F) < (1 - c_param d) / ((2 : F) ^ d) := div_pos (sub_pos.mpr hc.2) h2d
  unfold U_d
  cases h : (isAllFalse d idx || isAllTrue d idx)
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hbase
  · simp only [↓reduceIte]
    exact add_pos hbase (div_pos hc.1 (nat_pos 2 (by omega)))

theorem U_d_sum_one {d : Nat} (hd : 3 ≤ d) :
    sumBoolCube d (U_d (F := F) d) = 1 := by
  have h2d : (2 : F) ^ d ≠ 0 := ne_of_gt (pow_pos (nat_pos 2 (by omega)) d)
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  unfold U_d
  rw [sumBoolCube_add, sumBoolCube_const, mul_comm ((2 : F) ^ d), div_mul_cancel h2d]
  have hsplit : (fun idx : Fin d → Bool =>
      if isAllFalse d idx || isAllTrue d idx then c_param (F := F) d / 2 else 0) =
    (fun idx => (if isAllFalse d idx then c_param d / 2 else 0) +
                (if isAllTrue d idx then c_param d / 2 else 0)) := by
    funext idx
    cases hf : isAllFalse d idx <;> cases ht : isAllTrue d idx
    · simp [add_zero]
    · simp [zero_add]
    · simp [add_zero]
    · exact False.elim (isAllFalse_and_allTrue_false (by omega) idx ⟨hf, ht⟩)
  rw [hsplit, sumBoolCube_add, sumBoolCube_allFalse, sumBoolCube_allTrue]
  have hhalf : c_param (F := F) d / 2 + c_param d / 2 = c_param d := by
    apply mul_right_cancel h2; rw [right_distrib, div_mul_cancel h2]; grind
  rw [hhalf]; grind

/-- Exact k-th partial derivative of ∑_{idx} (segreParamD d q idx - U idx)² with respect to q_k. -/
def dSegreParamD (d : Nat) (q : Fin d → F) (k : Fin d) (idx : Fin d → Bool) : F :=
  prodFin d (fun j => if j = k then dbernoulli (idx j) else bernoulli (q j) (idx j))

def gradD_k (d : Nat) (U : (Fin d → Bool) → F) (q : Fin d → F) (k : Fin d) : F :=
  2 * sumBoolCube d (fun idx => (segreParamD d q idx - U idx) * dSegreParamD d q k idx)

def isCritD (d : Nat) (U : (Fin d → Bool) → F) (q : Fin d → F) : Prop :=
  ∀ k : Fin d, gradD_k d U q k = 0

-- Helper: product of a constant over Fin d
theorem prodFin_const (d : Nat) (a : F) : prodFin d (fun _ => a) = a ^ d := by
  induction d with
  | zero => exact one_def
  | succ m ih =>
    simp only [prodFin]
    rw [ih, mul_comm]
    rfl

-- Helper: product over Fin d with a single entry replaced at k
theorem prodFin_replace (d : Nat) (a b : F) (k : Fin d) :
    prodFin d (fun j => if j = k then b else a) = b * a ^ (d - 1) := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [prodFin]
      have h0eq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := rfl
      have hne : ∀ i : Fin m, (i.succ = (0 : Fin (m + 1))) = False := fun i => by
        simp [Fin.ext_iff]
      simp only [h0eq, ↓reduceIte, hne]
      rw [prodFin_const]
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
    | succ k' =>
      simp only [prodFin]
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := by
        intro h; exact Nat.noConfusion (congrArg Fin.val h)
      simp only [h0, ↓reduceIte]
      have hsucc : ∀ i : Fin m, (i.succ = k'.succ) ↔ (i = k') := fun i => by
        simp [Fin.ext_iff]
      have hfun : (fun i : Fin m => if i.succ = k'.succ then b else a) =
                  (fun i : Fin m => if i = k' then b else a) := by
        funext i; by_cases h : i = k'
        · subst h; simp
        · have h' : i.succ ≠ k'.succ := fun hs => h ((hsucc i).mp hs)
          simp [h, h']
      rw [hfun, ih k']
      cases m with
      | zero => exact Fin.elim0 k'
      | succ r =>
        have hs1 : r + 1 + 1 - 1 = r + 1 := by omega
        have hs2 : r + 1 - 1 = r := by omega
        rw [hs1, hs2]
        change a * (b * a ^ r) = b * (a ^ r * a)
        grind

-- Helper: sum of dSegreParamD over the Boolean cube is 0 (the uniform part of U_d vanishes!)
theorem sumBoolCube_dSegreParamD (d : Nat) (q : Fin d → F) (k : Fin d) :
    sumBoolCube d (dSegreParamD d q k) = 0 := by
  unfold dSegreParamD
  rw [sumBoolCube_prod d (fun j b => if j = k then dbernoulli b else bernoulli (q j) b)]
  -- The k-th factor is dbernoulli false + dbernoulli true = 1 + (-1) = 0
  have hzero : ∀ (n : Nat) (f : Fin n → F) (j : Fin n), f j = 0 → prodFin n f = 0 := by
    intro n f j hj
    induction n with
    | zero => exact Fin.elim0 j
    | succ m ih =>
      simp only [prodFin]
      cases j using Fin.cases with
      | zero =>
        change f 0 * prodFin m (fun i => f i.succ) = 0
        rw [hj, zero_mul]
      | succ j' => rw [ih (fun i => f i.succ) j' hj, mul_zero]
  refine hzero d _ k ?_
  simp only [↓reduceIte, dbernoulli, Bool.false_eq_true]
  grind

-- Helper: sum of segreParamD * dSegreParamD at constant q0
theorem sumBoolCube_segre_mul_dSegre_const (d : Nat) (q0 : F) (k : Fin d) :
    sumBoolCube d (fun idx => segreParamD d (fun _ => q0) idx * dSegreParamD d (fun _ => q0) k idx) =
    (2 * q0 - 1) * (q0 ^ 2 + (1 - q0) ^ 2) ^ (d - 1) := by
  have hprod_mul : ∀ (n : Nat) (f g : Fin n → F),
      prodFin n f * prodFin n g = prodFin n (fun j => f j * g j) := by
    intro n f g
    induction n with
    | zero => simp only [prodFin]; exact mul_one 1
    | succ m ih =>
      simp only [prodFin]
      rw [← ih (fun i => f i.succ) (fun i => g i.succ)]
      grind
  have hfun : (fun idx : Fin d → Bool =>
      segreParamD d (fun _ => q0) idx * dSegreParamD d (fun _ => q0) k idx) =
    (fun idx => prodFin d (fun j =>
      bernoulli q0 (idx j) * (if j = k then dbernoulli (idx j) else bernoulli q0 (idx j)))) := by
    funext idx; exact hprod_mul d _ _
  rw [hfun, sumBoolCube_prod d (fun j b => bernoulli q0 b * (if j = k then dbernoulli b else bernoulli q0 b))]
  have hfac : (fun j : Fin d =>
      bernoulli q0 false * (if j = k then dbernoulli false else bernoulli q0 false) +
      bernoulli q0 true  * (if j = k then dbernoulli true  else bernoulli q0 true)) =
    (fun j : Fin d => if j = k then 2 * q0 - 1 else q0 ^ 2 + (1 - q0) ^ 2) := by
    funext j
    by_cases h : j = k
    · simp only [h, ↓reduceIte, bernoulli, dbernoulli, Bool.false_eq_true]; grind
    · simp only [h, ↓reduceIte, bernoulli, Bool.false_eq_true]; grind
  rw [hfac]
  exact prodFin_replace d (q0 ^ 2 + (1 - q0) ^ 2) (2 * q0 - 1) k

-- Helper: evaluation of dSegreParamD at all-false and all-true corners
theorem sumBoolCube_allFalse_mul_dSegre (d : Nat) (q0 : F) (k : Fin d) :
    sumBoolCube d (fun idx => (if isAllFalse d idx then (1 : F) else 0) * dSegreParamD d (fun _ => q0) k idx) =
    q0 ^ (d - 1) := by
  have hsimp : (fun idx : Fin d → Bool =>
      (if isAllFalse d idx then (1 : F) else 0) * dSegreParamD d (fun _ => q0) k idx) =
    (fun idx => if isAllFalse d idx then q0 ^ (d - 1) else 0) := by
    funext idx
    cases h : isAllFalse d idx
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
    · simp only [↓reduceIte, one_mul]
      have hall : ∀ j : Fin d, idx j = false := by
        clear k
        induction d with
        | zero => intro j; exact Fin.elim0 j
        | succ m ih =>
          simp only [isAllFalse, Bool.and_eq_true, Bool.not_eq_true'] at h
          intro j
          cases j using Fin.cases with
          | zero => exact h.1
          | succ j' => exact ih (fun i => idx i.succ) h.2 j'
      unfold dSegreParamD
      have harg : (fun j : Fin d => if j = k then dbernoulli (idx j) else bernoulli q0 (idx j)) =
                  (fun j : Fin d => if j = k then (1 : F) else q0) := by
        funext j; rw [hall j]; simp [dbernoulli, bernoulli]
      rw [harg, prodFin_replace d q0 1 k, one_mul]
  rw [hsimp, sumBoolCube_allFalse]

theorem sumBoolCube_allTrue_mul_dSegre (d : Nat) (q0 : F) (k : Fin d) :
    sumBoolCube d (fun idx => (if isAllTrue d idx then (1 : F) else 0) * dSegreParamD d (fun _ => q0) k idx) =
    -((1 - q0) ^ (d - 1)) := by
  have hsimp : (fun idx : Fin d → Bool =>
      (if isAllTrue d idx then (1 : F) else 0) * dSegreParamD d (fun _ => q0) k idx) =
    (fun idx => if isAllTrue d idx then -((1 - q0) ^ (d - 1)) else 0) := by
    funext idx
    cases h : isAllTrue d idx
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
    · simp only [↓reduceIte, one_mul]
      have hall : ∀ j : Fin d, idx j = true := by
        clear k
        induction d with
        | zero => intro j; exact Fin.elim0 j
        | succ m ih =>
          simp only [isAllTrue, Bool.and_eq_true] at h
          intro j
          cases j using Fin.cases with
          | zero => exact h.1
          | succ j' => exact ih (fun i => idx i.succ) h.2 j'
      unfold dSegreParamD
      have harg : (fun j : Fin d => if j = k then dbernoulli (idx j) else bernoulli q0 (idx j)) =
                  (fun j : Fin d => if j = k then (-1 : F) else 1 - q0) := by
        funext j; rw [hall j]; simp [dbernoulli, bernoulli]
      rw [harg, prodFin_replace d (1 - q0) (-1) k, neg_mul, one_mul]
  rw [hsimp, sumBoolCube_allTrue]

/-- Exact closed-form gradient of the d-way affine ED objective for U_d at any diagonal point (q0,...,q0). -/
theorem gradD_U_d_diag {d : Nat} (hd : 3 ≤ d) (q0 : F) (k : Fin d) :
    gradD_k d (U_d d) (fun _ => q0) k =
    2 * ((2 * q0 - 1) * (q0 ^ 2 + (1 - q0) ^ 2) ^ (d - 1) -
         (c_param d / 2) * (q0 ^ (d - 1) - (1 - q0) ^ (d - 1))) := by
  unfold gradD_k
  congr 1
  have hsplit : (fun idx : Fin d → Bool =>
      (segreParamD d (fun _ => q0) idx - U_d d idx) * dSegreParamD d (fun _ => q0) k idx) =
    (fun idx => segreParamD d (fun _ => q0) idx * dSegreParamD d (fun _ => q0) k idx -
                U_d d idx * dSegreParamD d (fun _ => q0) k idx) := by
    funext idx; exact sub_mul _ _ _
  rw [hsplit, sumBoolCube_sub, sumBoolCube_segre_mul_dSegre_const]
  congr 1
  have hU_split : (fun idx : Fin d → Bool => U_d d idx * dSegreParamD d (fun _ => q0) k idx) =
    (fun idx =>
      ((1 - c_param d) / (2 : F) ^ d) * dSegreParamD d (fun _ => q0) k idx +
      ((c_param d / 2) * ((if isAllFalse d idx then (1 : F) else 0) * dSegreParamD d (fun _ => q0) k idx) +
       (c_param d / 2) * ((if isAllTrue d idx then (1 : F) else 0) * dSegreParamD d (fun _ => q0) k idx))) := by
    funext idx
    unfold U_d
    cases hf : isAllFalse d idx <;> cases ht : isAllTrue d idx
    · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, add_zero, zero_mul, mul_zero]
    · simp only [Bool.false_or, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero, zero_add, one_mul,
                 right_distrib]
    · simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero, add_zero, one_mul,
                 right_distrib]
    · exact False.elim (isAllFalse_and_allTrue_false (by omega) idx ⟨hf, ht⟩)
  rw [hU_split, sumBoolCube_add, sumBoolCube_add,
      sumBoolCube_mul_left, sumBoolCube_mul_left, sumBoolCube_mul_left,
      sumBoolCube_dSegreParamD, mul_zero, zero_add,
      sumBoolCube_allFalse_mul_dSegre, sumBoolCube_allTrue_mul_dSegre]
  grind

/-- Theorem 4 (Infinite Family Disproving Boege-Petrovic-Sturmfels Conjecture 20 for ALL d ≥ 3):
    For every order d ≥ 3 and every ordered field F (in particular ℝ), the strictly positive
    2^d probability tensor U_d ∈ Δ_{2^d - 1}^o has at least three pairwise distinct critical
    points strictly inside (0,1)^d: const(1/2), const(3/4), and const(1/4). -/
theorem conjecture20_false_all_d_ge_3 {d : Nat} (hd : 3 ≤ d) :
    (∀ idx : Fin d → Bool, (0 : F) < U_d d idx) ∧
    sumBoolCube d (U_d (F := F) d) = 1 ∧
    isCritD d (U_d d) (fun _ => (1 / 2 : F)) ∧
    isCritD d (U_d d) (fun _ => (3 / 4 : F)) ∧
    isCritD d (U_d d) (fun _ => (1 / 4 : F)) ∧
    (0 : F) < (1 / 4) ∧ (1 / 4 : F) < (1 / 2) ∧ (1 / 2 : F) < (3 / 4) ∧ (3 / 4 : F) < 1 := by
  have h2 : (2 : F) ≠ 0 := nat_ne_zero 2 (by omega)
  have h4pos : (0 : F) < 4 := nat_pos 4 (by omega)
  have h4 : (4 : F) ≠ 0 := ne_of_gt h4pos
  have h8 : (8 : F) ≠ 0 := nat_ne_zero 8 (by omega)
  have h12 : (1 / 2 : F) * 2 = 1 := div_mul_cancel h2
  have h34 : (3 / 4 : F) * 4 = 3 := div_mul_cancel h4
  have h14 : (1 / 4 : F) * 4 = 1 := div_mul_cancel h4
  have hc_den_ne : (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) ≠ 0 := by
    have hlt := nat_five_pow_lt_six_sub_two (d - 1) (by omega)
    have h5pos : (0 : F) < (5 : F) ^ (d - 1) := pow_pos (nat_pos 5 (by omega)) (d - 1)
    have hlt_F : (5 : F) ^ (d - 1) + (2 : F) ^ (d - 1) < (6 : F) ^ (d - 1) := by
      have := fofNat_lt (F := F) hlt
      rw [fofNat_add, fofNat_pow, fofNat_pow, fofNat_pow] at this; exact this
    have hpos : (0 : F) < (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) := by
      have h1 : (5 : F) ^ (d - 1) < (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) := by
        rw [← sub_pos]
        have heq : (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) - (5 : F) ^ (d - 1) =
                   (6 : F) ^ (d - 1) - ((5 : F) ^ (d - 1) + (2 : F) ^ (d - 1)) := by grind
        rw [heq]; exact sub_pos.mpr hlt_F
      exact lt_trans h5pos h1
    exact ne_of_gt hpos
  have h1m34 : (1 - 3 / 4 : F) = 1 / 4 := by
    apply mul_right_cancel h4; rw [sub_mul, one_mul, h34, h14]; grind
  have h1m14 : (1 - 1 / 4 : F) = 3 / 4 := by
    apply mul_right_cancel h4; rw [sub_mul, one_mul, h14, h34]; grind
  have hsq34 : (3 / 4 : F) ^ 2 + (1 / 4 : F) ^ 2 = 5 / 8 := by
    apply mul_right_cancel (nat_ne_zero 16 (by omega))
    have h16_4 : (16 : F) = 4 ^ 2 := by grind
    have h16_8 : (16 : F) = 8 * 2 := by grind
    rw [right_distrib, h16_4, ← pow_mul_distr, ← pow_mul_distr, h34, h14, ← h16_4, h16_8,
        ← mul_assoc, div_mul_cancel h8]
    grind
  have hkey_34 : (1 / 2 : F) * (5 / 8 : F) ^ (d - 1) =
                 (c_param d / 2) * ((3 / 4 : F) ^ (d - 1) - (1 / 4 : F) ^ (d - 1)) := by
    have h8k : (8 : F) ^ (d - 1) ≠ 0 := ne_of_gt (pow_pos (nat_pos 8 (by omega)) (d - 1))
    apply mul_right_cancel h2
    apply mul_right_cancel h8k
    apply mul_right_cancel hc_den_ne
    have hL : (1 / 2 : F) * (5 / 8 : F) ^ (d - 1) * 2 * (8 : F) ^ (d - 1) = (5 : F) ^ (d - 1) := by
      have h1 : (5 / 8 : F) ^ (d - 1) * (8 : F) ^ (d - 1) = (5 : F) ^ (d - 1) := by
        rw [← pow_mul_distr, div_mul_cancel h8]
      grind
    have hR1 : (c_param (F := F) d / 2) * 2 * ((6 : F) ^ (d - 1) - (2 : F) ^ (d - 1)) = (5 : F) ^ (d - 1) := by
      rw [div_mul_cancel h2]; unfold c_param; exact div_mul_cancel hc_den_ne
    have hR2 : ((3 / 4 : F) ^ (d - 1) - (1 / 4 : F) ^ (d - 1)) * (8 : F) ^ (d - 1) =
               (6 : F) ^ (d - 1) - (2 : F) ^ (d - 1) := by
      have h8_42 : (8 : F) = 4 * 2 := by grind
      have h34_8 : (3 / 4 : F) * 8 = 6 := by rw [h8_42, ← mul_assoc, h34]; grind
      have h14_8 : (1 / 4 : F) * 8 = 2 := by rw [h8_42, ← mul_assoc, h14]; grind
      rw [sub_mul, ← pow_mul_distr, ← pow_mul_distr, h34_8, h14_8]
    grind
  have h12_eq : (1 / 2 : F) = 2 / 4 := by
    apply mul_right_cancel h4
    rw [div_mul_cancel h4]
    have : (4 : F) = 2 * 2 := by grind
    rw [this, ← mul_assoc, h12]; grind
  refine ⟨U_d_strictly_positive hd, U_d_sum_one hd, ?_, ?_, ?_,
    div_pos zero_lt_one h4pos,
    by rw [h12_eq]; exact mul_lt_mul_of_pos_right (inv_pos h4pos) (nat_lt (F := F) 1 2 (by omega)),
    by rw [h12_eq]; exact mul_lt_mul_of_pos_right (inv_pos h4pos) (nat_lt (F := F) 2 3 (by omega)),
    by have hmul := mul_lt_mul_of_pos_right (inv_pos h4pos) (nat_lt (F := F) 3 4 (by omega))
       rw [mul_inv_cancel h4] at hmul; exact hmul⟩
  · -- q0 = 1/2
    intro k
    rw [gradD_U_d_diag hd (1 / 2 : F) k]
    have h1m12 : (1 - 1 / 2 : F) = 1 / 2 := by
      apply mul_right_cancel h2; rw [sub_mul, one_mul, h12]; grind
    have h2m1 : (2 : F) * (1 / 2) - 1 = 0 := by rw [mul_comm, h12, sub_self]
    rw [h1m12, h2m1, zero_mul, sub_self, mul_zero, sub_self, mul_zero]
  · -- q0 = 3/4
    intro k
    rw [gradD_U_d_diag hd (3 / 4 : F) k, h1m34, hsq34]
    have h2m1 : (2 : F) * (3 / 4) - 1 = 1 / 2 := by
      apply mul_right_cancel h2; rw [h12]; grind
    rw [h2m1, hkey_34, sub_self, mul_zero]
  · -- q0 = 1/4
    intro k
    rw [gradD_U_d_diag hd (1 / 4 : F) k, h1m14]
    have h2m1 : (2 : F) * (1 / 4) - 1 = -(1 / 2) := by
      apply mul_right_cancel h2; rw [neg_mul, h12]; grind
    have hsq14 : (1 / 4 : F) ^ 2 + (3 / 4 : F) ^ 2 = 5 / 8 := by rw [add_comm, hsq34]
    rw [h2m1, hsq14]
    have hkey_14 : (-(1 / 2 : F)) * (5 / 8 : F) ^ (d - 1) =
                   (c_param d / 2) * ((1 / 4 : F) ^ (d - 1) - (3 / 4 : F) ^ (d - 1)) := by
      grind
    rw [hkey_14, sub_self, mul_zero]

end AllOrdersD

end AffineEDProbabilityTensors

#print axioms AffineEDProbabilityTensors.conjecture20_true_2x2
#print axioms AffineEDProbabilityTensors.signed2x2_one_real_crit
#print axioms AffineEDProbabilityTensors.signed2x2_three_real_crits
#print axioms AffineEDProbabilityTensors.signed2x2_five_sign_changes
#print axioms AffineEDProbabilityTensors.U_star_crits_complete
#print axioms AffineEDProbabilityTensors.conjecture20_false_2x2x2
#print axioms AffineEDProbabilityTensors.U_star_crits_nondegenerate
#print axioms AffineEDProbabilityTensors.U_star_strictly_better_minima
#print axioms AffineEDProbabilityTensors.U_quarter_unique_crit
#print axioms AffineEDProbabilityTensors.conjecture20_false_all_d_ge_3
#print axioms AffineEDProbabilityTensors.segreParamD_sum_one


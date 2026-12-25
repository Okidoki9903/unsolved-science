/-
  Resolution of Conjecture 7 from:
  G. Ladas, G. Lugo, and F. J. Palladino,
  "Open problems and conjectures on rational systems in three dimensions",
  Sarajevo Journal of Mathematics, Vol. 8 (21), No. 2 (2012), pp. 311-321.

  Conjecture 7 (Camouzis-Ladas Special Case #70) asks whether the third-order
  rational difference equation
      z_{n+1} = (alpha + z_n) / (C * z_{n-1} + z_{n-2}),  n = 0, 1, ...
  with positive parameters alpha, C > 0 and nonnegative initial conditions
  (with positive denominators) has unbounded solutions in some range of the
  parameters.

  We prove constructively that over any Archimedean linearly ordered field K
  (such as the real numbers R or the rational numbers Q), for every pair of
  positive parameters (alpha, C) in the open two-dimensional region
      C >= 12   and   0 < alpha * C^4 <= 1 / 10000,
  there exist explicit strictly positive initial conditions z_0, z_1, z_2 > 0
  whose solution (z_n) remains strictly positive (hence denominators are never
  zero) and is unbounded above: for every M in K, there exists n with z_n > M.

  Standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace Conjecture7

/-! ## Section 1: Archimedean Linearly Ordered Field -/

class AOF (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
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
  le_iff_lt_or_eq : ∀ a b, le a b ↔ lt a b ∨ a = b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  archimedean : ∀ x : K, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section AOFBasics

variable {K : Type} [AOF K]

def sub (a b : K) : K := AOF.add a (AOF.neg b)
def div (a b : K) : K := AOF.mul a (AOF.inv b)
def natCast : Nat → K
  | 0 => AOF.zero
  | 1 => AOF.one
  | n + 2 => AOF.add (natCast (n + 1)) AOF.one
def npow (a : K) : Nat → K
  | 0 => AOF.one
  | n + 1 => AOF.mul (npow a n) a

instance : Add K := ⟨AOF.add⟩
instance : Sub K := ⟨sub⟩
instance : Neg K := ⟨AOF.neg⟩
instance : Mul K := ⟨AOF.mul⟩
instance : Div K := ⟨div⟩
instance : LT K := ⟨AOF.lt⟩
instance : LE K := ⟨AOF.le⟩
instance (n : Nat) : OfNat K n := ⟨natCast n⟩

theorem sub_def (a b : K) : a - b = a + (-b) := rfl
theorem div_def (a b : K) : a / b = a * AOF.inv b := rfl

theorem add_assoc (a b c : K) : (a + b) + c = a + (b + c) := AOF.add_assoc a b c
theorem add_comm (a b : K) : a + b = b + a := AOF.add_comm a b
theorem zero_add (a : K) : 0 + a = a := AOF.zero_add a
theorem add_left_neg (a : K) : (-a) + a = 0 := AOF.add_left_neg a
theorem mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := AOF.mul_assoc a b c
theorem mul_comm (a b : K) : a * b = b * a := AOF.mul_comm a b
theorem one_mul (a : K) : 1 * a = a := AOF.one_mul a
theorem left_distrib (a b c : K) : a * (b + c) = a * b + a * c := AOF.left_distrib a b c
theorem zero_ne_one : (0 : K) ≠ 1 := AOF.zero_ne_one
theorem mul_inv_cancel (a : K) (h : a ≠ 0) : a * AOF.inv a = 1 := AOF.mul_inv_cancel a h
theorem le_iff_lt_or_eq (a b : K) : a ≤ b ↔ a < b ∨ a = b := AOF.le_iff_lt_or_eq a b
theorem lt_irrefl (a : K) : ¬ (a < a) := AOF.lt_irrefl a
theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c := AOF.lt_trans a b c h1 h2
theorem lt_trichotomy (a b : K) : a < b ∨ a = b ∨ b < a := AOF.lt_trichotomy a b
theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := AOF.add_lt_add_left a b c h
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := AOF.mul_pos a b ha hb

theorem add_zero (a : K) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_right_neg (a : K) : a + (-a) = 0 := by rw [add_comm, add_left_neg]
theorem mul_one (a : K) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => (-c) + x) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_neg (a : K) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by rw [add_right_neg, add_left_neg]
  exact add_left_cancel h

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = a * b + (-(a * b)) := by
    rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]
  exact add_left_cancel h

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_self (a : K) : a - a = 0 := add_right_neg a

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [sub_def, add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [sub_def, add_assoc, add_right_neg, add_zero]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_def, sub_def, left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_def, sub_def, right_distrib, neg_mul]

theorem inv_mul_cancel {a : K} (h : a ≠ 0) : AOF.inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel a h]

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := by
  intro heq; rw [heq] at h; exact lt_irrefl b h

theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a := fun heq => ne_of_lt h heq.symm

theorem lt_asymm {a b : K} (h : a < b) : ¬ (b < a) :=
  fun h2 => lt_irrefl a (lt_trans h h2)

theorem le_refl (a : K) : a ≤ a := (le_iff_lt_or_eq a a).2 (Or.inr rfl)
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := (le_iff_lt_or_eq a b).2 (Or.inl h)

theorem le_trans {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (le_iff_lt_or_eq a b).1 h1 with hlt1 | rfl
  · rcases (le_iff_lt_or_eq b c).1 h2 with hlt2 | rfl
    · exact le_of_lt (lt_trans hlt1 hlt2)
    · exact le_of_lt hlt1
  · exact h2

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (le_iff_lt_or_eq b c).1 h2 with hlt2 | rfl
  · exact lt_trans h1 hlt2
  · exact h1

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (le_iff_lt_or_eq a b).1 h1 with hlt1 | rfl
  · exact lt_trans hlt1 h2
  · exact h2

theorem not_lt_of_le {a b : K} (h : a ≤ b) : ¬ (b < a) :=
  fun hlt => lt_irrefl b (lt_of_lt_of_le hlt h)

theorem le_of_not_lt {a b : K} (h : ¬ (b < a)) : a ≤ b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact le_of_lt hlt
  · exact le_refl a
  · exact False.elim (h hgt)

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_le_add_left {a b : K} (h : a ≤ b) (c : K) : c + a ≤ c + b := by
  rcases (le_iff_lt_or_eq a b).1 h with hlt | rfl
  · exact le_of_lt (add_lt_add_left hlt c)
  · exact le_refl _

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_lt_add {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb; rw [zero_add] at h; exact h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := add_le_add_left hb a; rw [add_zero] at h; exact lt_of_lt_of_le ha h

theorem sub_pos {a b : K} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [add_right_neg] at h1; exact h1

theorem sub_nonneg {a b : K} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_right_neg] at h1; exact h1

theorem neg_pos {a : K} : 0 < -a ↔ a < 0 := by
  have h : (0 : K) - a = -a := by rw [sub_def, zero_add]
  rw [← h]; exact sub_pos

theorem zero_lt_one : (0 : K) < 1 := by
  rcases lt_trichotomy (0 : K) 1 with h | h | h
  · exact h
  · exact False.elim (zero_ne_one h)
  · have hn : 0 < (-1 : K) := neg_pos.2 h
    have hp := mul_pos hn hn
    have heq : (-1 : K) * (-1) = 1 := by rw [neg_mul, mul_neg, neg_neg, one_mul]
    rw [heq] at hp
    exact False.elim (lt_asymm h hp)

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hp := mul_pos hc (sub_pos.2 h)
  rw [mul_sub] at hp; exact sub_pos.1 hp

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases (le_iff_lt_or_eq 0 c).1 hc with hcp | rfl
  · rcases (le_iff_lt_or_eq a b).1 h with hab | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hab hcp)
    · exact le_refl _
  · rw [zero_mul, zero_mul]; exact le_refl 0

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul {a b c d : K} (h1 : a < b) (h2 : c < d) (ha : 0 < a) (hc : 0 < c) :
    a * c < b * d :=
  lt_trans (mul_lt_mul_of_pos_right h1 hc) (mul_lt_mul_of_pos_left h2 (lt_trans ha h1))

theorem inv_pos {a : K} (ha : 0 < a) : 0 < AOF.inv a := by
  rcases lt_trichotomy (0 : K) (AOF.inv a) with h | h | h
  · exact h
  · have h1 := mul_inv_cancel a (ne_of_gt ha)
    rw [← h, mul_zero] at h1
    exact False.elim (zero_ne_one h1)
  · have hp := mul_pos ha (neg_pos.2 h)
    rw [mul_neg, mul_inv_cancel a (ne_of_gt ha)] at hp
    exact False.elim (lt_asymm zero_lt_one (neg_pos.1 hp))

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => x * AOF.inv b) h0
  rw [mul_assoc, mul_inv_cancel b hb, mul_one, zero_mul] at h1
  exact ha h1

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_def, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem mul_div_assoc (a b c : K) : a * (b / c) = (a * b) / c := by
  rw [div_def, div_def, ← mul_assoc]

theorem div_mul_eq_mul_div (a b c : K) : (a / b) * c = (a * c) / b := by
  rw [div_def, div_def, mul_assoc, mul_comm (AOF.inv b) c, ← mul_assoc]

theorem div_div {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c) := by
  have hbc := mul_ne_zero hb hc
  have h : ((a / b) / c) * (b * c) = a := by
    rw [mul_comm b c, ← mul_assoc, div_mul_cancel hc, div_mul_cancel hb]
  calc (a / b) / c = (((a / b) / c) * (b * c)) / (b * c) := (mul_div_cancel hbc).symm
    _ = a / (b * c) := by rw [h]

theorem mul_div_mul_right {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) : (a * c) / (b * c) = a / b := by
  have h1 : a * c = (a / b) * (b * c) := by rw [← mul_assoc, div_mul_cancel hb]
  rw [h1, mul_div_cancel (mul_ne_zero hb hc)]

theorem mul_div_mul_left {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) : (c * a) / (c * b) = a / b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_div_mul_right hb hc

theorem div_mul_div {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have h : (a / b) * (c / d) * (b * d) = a * c := by
    rw [mul_assoc (a / b), mul_comm (c / d), mul_assoc b d,
        mul_comm d (c / d), div_mul_cancel hd, ← mul_assoc, div_mul_cancel hb]
  rw [← h, mul_div_cancel (mul_ne_zero hb hd)]

theorem div_div_eq_mul_div {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b / c) = (a * c) / b := by
  have hbc : b / c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => x * c) h0
    rw [div_mul_cancel hc, zero_mul] at h1
    exact hb h1
  have h : ((a * c) / b) * (b / c) = a := by
    rw [div_mul_div hb hc]
    have h2 : (a * c) * b = a * (b * c) := by rw [mul_assoc, mul_comm c b]
    rw [h2, mul_div_cancel (mul_ne_zero hb hc)]
  calc a / (b / c) = (((a * c) / b) * (b / c)) / (b / c) := by rw [h]
    _ = (a * c) / b := mul_div_cancel hbc

theorem add_div (a b c : K) : (a + b) / c = a / c + b / c := by
  rw [div_def, div_def, div_def, right_distrib]

theorem sub_div (a b c : K) : (a - b) / c = a / c - b / c := by
  rw [div_def, div_def, div_def, sub_mul]

theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel a ha

theorem div_one (a : K) : a / 1 = a := by
  have h : (a / 1) * 1 = a := div_mul_cancel (ne_of_gt zero_lt_one)
  rw [mul_one] at h; exact h

theorem lt_div_iff {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1; exact h1

theorem div_lt_iff {a b c : K} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1; exact h1

theorem le_div_iff {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1; exact h1

theorem div_le_iff {a b c : K} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one] at h1; exact h1

theorem div_lt_div_of_pos_right {a b c : K} (h : a < b) (hc : 0 < c) : a / c < b / c :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

theorem div_le_div_of_pos_right {a b c : K} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem div_lt_div_of_pos_left {a b c : K} (ha : 0 < a) (hb : 0 < b) (h : b < c) :
    a / c < a / b := by
  have hc : 0 < c := lt_trans hb h
  rw [div_lt_iff hc, div_mul_eq_mul_div, lt_div_iff hb]
  exact mul_lt_mul_of_pos_left h ha

theorem div_le_div_of_pos_left {a b c : K} (ha : 0 < a) (hb : 0 < b) (h : b ≤ c) :
    a / c ≤ a / b := by
  rcases (le_iff_lt_or_eq b c).1 h with hlt | rfl
  · exact le_of_lt (div_lt_div_of_pos_left ha hb hlt)
  · exact le_refl _

theorem div_lt_div_iff {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [div_lt_iff hb, div_mul_eq_mul_div, lt_div_iff hd]

theorem div_le_div_iff {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff hb, div_mul_eq_mul_div, le_div_iff hd]

theorem sub_zero (a : K) : a - 0 = a := by
  have h0 : -(0 : K) = 0 := by
    have h := add_right_neg (0 : K); rw [zero_add] at h; exact h
  rw [sub_def, h0, add_zero]

theorem neg_add (a b : K) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + (-(a + b)) = (a + b) + ((-a) + (-b)) := by
    rw [add_right_neg]
    rw [add_assoc a b ((-a) + (-b)), ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), add_right_neg, add_zero, add_right_neg]
  exact add_left_cancel h

theorem sub_add_eq_sub_sub (a b c : K) : a - (b + c) = (a - b) - c := by
  rw [sub_def, sub_def, sub_def, neg_add, add_assoc]

theorem natCast_zero : (natCast 0 : K) = 0 := rfl
theorem natCast_one : (natCast 1 : K) = 1 := rfl
theorem natCast_succ (n : Nat) : (natCast (n + 1) : K) = natCast n + 1 := by
  cases n with
  | zero => exact (zero_add (1 : K)).symm
  | succ k => rfl

theorem natCast_add (m n : Nat) : (natCast (m + n) : K) = natCast m + natCast n := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero]
  | succ k ih => rw [Nat.add_succ, natCast_succ, ih, natCast_succ, add_assoc]

theorem natCast_mul (m n : Nat) : (natCast (m * n) : K) = natCast m * natCast n := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero, mul_zero]
  | succ k ih => rw [Nat.mul_succ, natCast_add, ih, natCast_succ, left_distrib, mul_one]

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : K) < natCast n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    induction k with
    | zero => exact zero_lt_one
    | succ j ih => rw [natCast_succ]; exact add_pos (ih (Nat.zero_lt_succ j)) zero_lt_one

theorem natCast_lt_natCast {m n : Nat} (h : m < n) : (natCast m : K) < natCast n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [natCast_succ, natCast_add]
  have hp : (0 : K) < natCast k + 1 := by
    cases k with
    | zero => rw [natCast_zero, zero_add]; exact zero_lt_one
    | succ j => exact add_pos (natCast_pos (Nat.zero_lt_succ j)) zero_lt_one
  have h1 := add_lt_add_left hp (natCast m)
  rw [add_zero, ← add_assoc] at h1
  exact h1

theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : (natCast m : K) ≤ natCast n := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (natCast_lt_natCast hlt)

theorem npow_zero (a : K) : npow a 0 = 1 := rfl
theorem npow_succ (a : K) (n : Nat) : npow a (n + 1) = npow a n * a := rfl

theorem npow_pos {a : K} (ha : 0 < a) (n : Nat) : 0 < npow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih ha

theorem npow_add (a : K) (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero => rw [Nat.add_zero, npow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, npow_succ, ih, npow_succ, mul_assoc]

theorem archimedean_natCast (x : K) : ∃ n : Nat, x < natCast n := by
  obtain ⟨n, hn⟩ := AOF.archimedean x
  have heq : ∀ m : Nat, (@Nat.rec (fun _ => K) AOF.zero (fun _ acc => AOF.add acc AOF.one) m) = natCast m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      change AOF.add (@Nat.rec (fun _ => K) AOF.zero (fun _ acc => AOF.add acc AOF.one) k) AOF.one = natCast (k + 1)
      rw [ih, natCast_succ]; rfl
  rw [heq n] at hn
  exact ⟨n, hn⟩

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [h1]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem natCast_two_pow (n : Nat) : (natCast (2 ^ n) : K) = npow (natCast 2) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, natCast_mul, ih, npow_succ]

theorem archimedean_two_pow (x : K) : ∃ n : Nat, x < npow (natCast 2) n := by
  obtain ⟨m, hm⟩ := archimedean_natCast x
  refine ⟨m, lt_trans hm ?_⟩
  rw [← natCast_two_pow]
  exact natCast_lt_natCast (nat_lt_two_pow m)

end AOFBasics

/-! ## Section 2: Third-Order Rational Recurrence (Eq. 11) and Normalization -/

section Recurrence

variable {K : Type} [AOF K]

def zStep (α C : K) (s : K × K × K) : K × K × K :=
  (s.2.1, s.2.2, (α + s.2.2) / (C * s.2.1 + s.1))

def zState (α C z0 z1 z2 : K) : Nat → K × K × K
  | 0 => (z0, z1, z2)
  | n + 1 => zStep α C (zState α C z0 z1 z2 n)

def zSeq (α C z0 z1 z2 : K) (n : Nat) : K :=
  (zState α C z0 z1 z2 n).1

theorem zSeq_0 (α C z0 z1 z2 : K) : zSeq α C z0 z1 z2 0 = z0 := rfl
theorem zSeq_1 (α C z0 z1 z2 : K) : zSeq α C z0 z1 z2 1 = z1 := rfl
theorem zSeq_2 (α C z0 z1 z2 : K) : zSeq α C z0 z1 z2 2 = z2 := rfl

theorem zState_snd1 (α C z0 z1 z2 : K) (n : Nat) :
    (zState α C z0 z1 z2 n).2.1 = zSeq α C z0 z1 z2 (n + 1) := rfl

theorem zState_snd2 (α C z0 z1 z2 : K) (n : Nat) :
    (zState α C z0 z1 z2 n).2.2 = zSeq α C z0 z1 z2 (n + 2) := rfl

theorem zSeq_rec (α C z0 z1 z2 : K) (n : Nat) :
    zSeq α C z0 z1 z2 (n + 3) =
      (α + zSeq α C z0 z1 z2 (n + 2)) /
        (C * zSeq α C z0 z1 z2 (n + 1) + zSeq α C z0 z1 z2 n) := rfl

def yStep (lam C : K) (s : K × K × K) : K × K × K :=
  (s.2.1, s.2.2, (lam + C * s.2.2) / (C * s.2.1 + s.1))

def yState (lam C y0 y1 y2 : K) : Nat → K × K × K
  | 0 => (y0, y1, y2)
  | n + 1 => yStep lam C (yState lam C y0 y1 y2 n)

def ySeq (lam C y0 y1 y2 : K) (n : Nat) : K :=
  (yState lam C y0 y1 y2 n).1

theorem ySeq_0 (lam C y0 y1 y2 : K) : ySeq lam C y0 y1 y2 0 = y0 := rfl
theorem ySeq_1 (lam C y0 y1 y2 : K) : ySeq lam C y0 y1 y2 1 = y1 := rfl
theorem ySeq_2 (lam C y0 y1 y2 : K) : ySeq lam C y0 y1 y2 2 = y2 := rfl

theorem ySeq_rec (lam C y0 y1 y2 : K) (n : Nat) :
    ySeq lam C y0 y1 y2 (n + 3) =
      (lam + C * ySeq lam C y0 y1 y2 (n + 2)) /
        (C * ySeq lam C y0 y1 y2 (n + 1) + ySeq lam C y0 y1 y2 n) := rfl

theorem yState_pos {lam C y0 y1 y2 : K}
    (hlam : 0 < lam) (hC : 0 < C) (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) (n : Nat) :
    0 < (yState lam C y0 y1 y2 n).1 ∧
    0 < (yState lam C y0 y1 y2 n).2.1 ∧
    0 < (yState lam C y0 y1 y2 n).2.2 := by
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ k ih =>
    rcases ih with ⟨ha, hb, hc⟩
    refine ⟨hb, hc, ?_⟩
    exact div_pos (add_pos hlam (mul_pos hC hc)) (add_pos (mul_pos hC hb) ha)

theorem ySeq_pos {lam C y0 y1 y2 : K}
    (hlam : 0 < lam) (hC : 0 < C) (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) (n : Nat) :
    0 < ySeq lam C y0 y1 y2 n :=
  (yState_pos hlam hC h0 h1 h2 n).1

theorem yState_eq_scale_zState {α C z0 z1 z2 : K}
    (hα : 0 < α) (hC : 0 < C) (h0 : 0 < z0) (h1 : 0 < z1) (h2 : 0 < z2) (n : Nat) :
    let s := zState α C z0 z1 z2 n
    yState (α * C * C) C (C * z0) (C * z1) (C * z2) n = (C * s.1, C * s.2.1, C * s.2.2) ∧
    0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 := by
  induction n with
  | zero => exact ⟨rfl, h0, h1, h2⟩
  | succ k ih =>
    rcases ih with ⟨heq, ha, hb, hc⟩
    have hden_pos : 0 < C * (zState α C z0 z1 z2 k).2.1 + (zState α C z0 z1 z2 k).1 :=
      add_pos (mul_pos hC hb) ha
    have hnum_pos : 0 < α + (zState α C z0 z1 z2 k).2.2 := add_pos hα hc
    refine ⟨?_, hb, hc, div_pos hnum_pos hden_pos⟩
    change yStep (α * C * C) C (yState (α * C * C) C (C * z0) (C * z1) (C * z2) k) =
      (C * (zState α C z0 z1 z2 k).2.1, C * (zState α C z0 z1 z2 k).2.2,
       C * ((α + (zState α C z0 z1 z2 k).2.2) / (C * (zState α C z0 z1 z2 k).2.1 + (zState α C z0 z1 z2 k).1)))
    rw [heq]
    unfold yStep
    dsimp only
    congr 1
    congr 1
    have hCne : C ≠ 0 := ne_of_gt hC
    have hden_ne : C * (zState α C z0 z1 z2 k).2.1 + (zState α C z0 z1 z2 k).1 ≠ 0 := ne_of_gt hden_pos
    have hnum : α * C * C + C * (C * (zState α C z0 z1 z2 k).2.2) =
        (C * (α + (zState α C z0 z1 z2 k).2.2)) * C := by
      rw [left_distrib, right_distrib, mul_comm C α]
      congr 1
      rw [← mul_assoc C C, mul_comm (C * C), ← mul_assoc, mul_comm (zState α C z0 z1 z2 k).2.2 C]
    have hden : C * (C * (zState α C z0 z1 z2 k).2.1) + C * (zState α C z0 z1 z2 k).1 =
        (C * (zState α C z0 z1 z2 k).2.1 + (zState α C z0 z1 z2 k).1) * C := by
      rw [right_distrib, mul_comm (C * (zState α C z0 z1 z2 k).2.1) C,
          mul_comm (zState α C z0 z1 z2 k).1 C]
    rw [hnum, hden, mul_div_mul_right hden_ne hCne, mul_div_assoc]

theorem ySeq_eq_mul_zSeq {α C z0 z1 z2 : K}
    (hα : 0 < α) (hC : 0 < C) (h0 : 0 < z0) (h1 : 0 < z1) (h2 : 0 < z2) (n : Nat) :
    ySeq (α * C * C) C (C * z0) (C * z1) (C * z2) n = C * zSeq α C z0 z1 z2 n := by
  have h := (yState_eq_scale_zState hα hC h0 h1 h2 n).1
  exact congrArg Prod.fst h

theorem zSeq_pos {α C z0 z1 z2 : K}
    (hα : 0 < α) (hC : 0 < C) (h0 : 0 < z0) (h1 : 0 < z1) (h2 : 0 < z2) (n : Nat) :
    0 < zSeq α C z0 z1 z2 n :=
  (yState_eq_scale_zState hα hC h0 h1 h2 n).2.1

/-! ## Section 3: Exact Ratio Invariant R_n = y_{n+2} * y_n / y_{n+1} (Lemma 1) -/

def RSeq (lam C y0 y1 y2 : K) (n : Nat) : K :=
  ySeq lam C y0 y1 y2 (n + 2) * ySeq lam C y0 y1 y2 n / ySeq lam C y0 y1 y2 (n + 1)

section Lemma1

variable {lam C y0 y1 y2 : K}

theorem R_step (hlam : 0 < lam) (hC : 0 < C) (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) (n : Nat) :
    RSeq lam C y0 y1 y2 (n + 1) =
      (lam + C * ySeq lam C y0 y1 y2 (n + 2)) /
        (RSeq lam C y0 y1 y2 n + C * ySeq lam C y0 y1 y2 (n + 2)) := by
  let y := ySeq lam C y0 y1 y2
  have hyn : 0 < y n := ySeq_pos hlam hC h0 h1 h2 n
  have hyn1 : 0 < y (n + 1) := ySeq_pos hlam hC h0 h1 h2 (n + 1)
  have hyn2 : 0 < y (n + 2) := ySeq_pos hlam hC h0 h1 h2 (n + 2)
  have hden_pos : 0 < C * y (n + 1) + y n := add_pos (mul_pos hC hyn1) hyn
  have hyn1_ne : y (n + 1) ≠ 0 := ne_of_gt hyn1
  have hyn2_ne : y (n + 2) ≠ 0 := ne_of_gt hyn2
  have hden_ne : C * y (n + 1) + y n ≠ 0 := ne_of_gt hden_pos
  have hR_pos : 0 < RSeq lam C y0 y1 y2 n := div_pos (mul_pos hyn2 hyn) hyn1
  have hRden_ne : RSeq lam C y0 y1 y2 n + C * y (n + 2) ≠ 0 :=
    ne_of_gt (add_pos hR_pos (mul_pos hC hyn2))
  unfold RSeq
  change y (n + 3) * y (n + 1) / y (n + 2) =
    (lam + C * y (n + 2)) / (y (n + 2) * y n / y (n + 1) + C * y (n + 2))
  change ((lam + C * y (n + 2)) / (C * y (n + 1) + y n)) * y (n + 1) / y (n + 2) = _
  rw [div_mul_eq_mul_div, div_div hden_ne hyn2_ne]
  have hden_eq : (C * y (n + 1) + y n) * y (n + 2) =
      (y (n + 2) * y n / y (n + 1) + C * y (n + 2)) * y (n + 1) := by
    rw [right_distrib (C * y (n + 1)) (y n) (y (n + 2)),
        right_distrib (y (n + 2) * y n / y (n + 1)) (C * y (n + 2)) (y (n + 1)),
        div_mul_cancel hyn1_ne, mul_comm (y (n + 2)) (y n), add_comm (y n * y (n + 2))]
    congr 1
    rw [mul_assoc, mul_comm (y (n + 1)) (y (n + 2)), ← mul_assoc]
  rw [hden_eq]
  exact mul_div_mul_right hRden_ne hyn1_ne

theorem R_bounds (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (n : Nat) :
    lam < RSeq lam C y0 y1 y2 n ∧ RSeq lam C y0 y1 y2 n < 1 := by
  induction n with
  | zero => exact ⟨hR0_lo, hR0_hi⟩
  | succ k ih =>
    rcases ih with ⟨hlo, hhi⟩
    rw [R_step hlam hC h0 h1 h2 k]
    let yk2 := ySeq lam C y0 y1 y2 (k + 2)
    let Rk := RSeq lam C y0 y1 y2 k
    have hyk2 : 0 < yk2 := ySeq_pos hlam hC h0 h1 h2 (k + 2)
    have hRk_pos : 0 < Rk := lt_trans hlam hlo
    have hden_pos : 0 < Rk + C * yk2 := add_pos hRk_pos (mul_pos hC hyk2)
    change lam < (lam + C * yk2) / (Rk + C * yk2) ∧ (lam + C * yk2) / (Rk + C * yk2) < 1
    constructor
    · rw [lt_div_iff hden_pos, left_distrib]
      have h1' : lam * Rk < lam := by
        have := mul_lt_mul_of_pos_left hhi hlam
        rw [mul_one] at this; exact this
      have h2' : lam * (C * yk2) < C * yk2 := by
        have := mul_lt_mul_of_pos_right hlam1 (mul_pos hC hyk2)
        rw [one_mul] at this; exact this
      exact add_lt_add h1' h2'
    · rw [div_lt_iff hden_pos, one_mul]
      exact add_lt_add_right hlo (C * yk2)

theorem y_mul_shift3 (hlam : 0 < lam) (hC : 0 < C) (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) (n : Nat) :
    ySeq lam C y0 y1 y2 (n + 3) * ySeq lam C y0 y1 y2 n =
      RSeq lam C y0 y1 y2 n * RSeq lam C y0 y1 y2 (n + 1) := by
  let y := ySeq lam C y0 y1 y2
  have hyn1_ne : y (n + 1) ≠ 0 := ne_of_gt (ySeq_pos hlam hC h0 h1 h2 (n + 1))
  have hyn2_ne : y (n + 2) ≠ 0 := ne_of_gt (ySeq_pos hlam hC h0 h1 h2 (n + 2))
  unfold RSeq
  change y (n + 3) * y n = (y (n + 2) * y n / y (n + 1)) * (y (n + 3) * y (n + 1) / y (n + 2))
  rw [div_mul_div hyn1_ne hyn2_ne]
  have hnum : (y (n + 2) * y n) * (y (n + 3) * y (n + 1)) =
      (y (n + 3) * y n) * (y (n + 1) * y (n + 2)) := by
    rw [mul_assoc, mul_comm (y n), mul_assoc (y (n + 3)), ← mul_assoc (y (n + 2))]
    rw [mul_comm (y (n + 2)) (y (n + 3)), mul_assoc (y (n + 3))]
    rw [mul_comm (y (n + 2)) (y (n + 1) * y n)]
    rw [mul_comm (y (n + 1)) (y n), mul_assoc (y n), ← mul_assoc (y (n + 3))]
  rw [hnum, mul_div_cancel (mul_ne_zero hyn1_ne hyn2_ne)]

theorem R_prod_bounds (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (n : Nat) :
    lam < RSeq lam C y0 y1 y2 n * RSeq lam C y0 y1 y2 (n + 1) ∧
    RSeq lam C y0 y1 y2 n * RSeq lam C y0 y1 y2 (n + 1) < 1 ∧
    RSeq lam C y0 y1 y2 n * RSeq lam C y0 y1 y2 (n + 1) < lam + C * ySeq lam C y0 y1 y2 (n + 2) := by
  rcases R_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi n with ⟨hlo, hhi⟩
  rcases R_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi (n + 1) with ⟨hlo1, hhi1⟩
  have hRk_pos : 0 < RSeq lam C y0 y1 y2 n := lt_trans hlam hlo
  have hyk2 : 0 < ySeq lam C y0 y1 y2 (n + 2) := ySeq_pos hlam hC h0 h1 h2 (n + 2)
  have hden_pos : 0 < RSeq lam C y0 y1 y2 n + C * ySeq lam C y0 y1 y2 (n + 2) :=
    add_pos hRk_pos (mul_pos hC hyk2)
  refine ⟨?_, ?_, ?_⟩
  · rw [R_step hlam hC h0 h1 h2 n, mul_div_assoc, lt_div_iff hden_pos]
    rw [left_distrib, left_distrib, mul_comm lam (RSeq lam C y0 y1 y2 n)]
    have hlt : lam * (C * ySeq lam C y0 y1 y2 (n + 2)) < RSeq lam C y0 y1 y2 n * (C * ySeq lam C y0 y1 y2 (n + 2)) :=
      mul_lt_mul_of_pos_right hlo (mul_pos hC hyk2)
    exact add_lt_add_left hlt (RSeq lam C y0 y1 y2 n * lam)
  · have h := mul_lt_mul hhi hhi1 hRk_pos (lt_trans hlam hlo1)
    rw [mul_one] at h; exact h
  · rw [R_step hlam hC h0 h1 h2 n, mul_div_assoc, div_lt_iff hden_pos]
    have hnum_pos : 0 < lam + C * ySeq lam C y0 y1 y2 (n + 2) := add_pos hlam (mul_pos hC hyk2)
    rw [mul_comm (RSeq lam C y0 y1 y2 n)]
    have hlt : RSeq lam C y0 y1 y2 n < RSeq lam C y0 y1 y2 n + C * ySeq lam C y0 y1 y2 (n + 2) := by
      have := add_lt_add_left (mul_pos hC hyk2) (RSeq lam C y0 y1 y2 n)
      rw [add_zero] at this; exact this
    exact mul_lt_mul_of_pos_left hlt hnum_pos

theorem R_large_lower (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (n : Nat) :
    1 - 1 / (C * ySeq lam C y0 y1 y2 (n + 2)) < RSeq lam C y0 y1 y2 (n + 1) := by
  rcases R_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi n with ⟨hlo, hhi⟩
  let yk2 := ySeq lam C y0 y1 y2 (n + 2)
  let Rk := RSeq lam C y0 y1 y2 n
  have hyk2 : 0 < yk2 := ySeq_pos hlam hC h0 h1 h2 (n + 2)
  have hCy : 0 < C * yk2 := mul_pos hC hyk2
  have hRk_pos : 0 < Rk := lt_trans hlam hlo
  have hden_pos : 0 < Rk + C * yk2 := add_pos hRk_pos hCy
  rw [R_step hlam hC h0 h1 h2 n]
  change 1 - 1 / (C * yk2) < (lam + C * yk2) / (Rk + C * yk2)
  rw [lt_div_iff hden_pos, sub_mul, one_mul]
  have h1' : 1 / (C * yk2) * (Rk + C * yk2) = Rk / (C * yk2) + 1 := by
    rw [left_distrib, div_mul_eq_mul_div, one_mul, div_mul_cancel (ne_of_gt hCy)]
  rw [h1']
  have h2' : Rk < lam + (Rk / (C * yk2) + 1) := by
    have hpos : 0 < lam + Rk / (C * yk2) := add_pos hlam (div_pos hRk_pos hCy)
    have hlt2 : 1 < (lam + Rk / (C * yk2)) + 1 := by
      have := add_lt_add_right hpos (1 : K); rw [zero_add] at this; exact this
    have hlt3 := lt_trans hhi hlt2
    rw [add_assoc] at hlt3
    exact hlt3
  have h3' := add_lt_add_right h2' (C * yk2)
  have h4' : (lam + (Rk / (C * yk2) + 1)) + C * yk2 = (lam + C * yk2) + (Rk / (C * yk2) + 1) := by
    rw [add_assoc, add_comm (Rk / (C * yk2) + 1) (C * yk2), ← add_assoc]
  rw [h4'] at h3'
  have h5' := add_lt_add_right h3' (-(Rk / (C * yk2) + 1))
  rw [← sub_def, ← sub_def, add_sub_cancel] at h5'
  exact h5'

theorem y_shift6 (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (k : Nat) :
    ySeq lam C y0 y1 y2 (k + 6) =
      (RSeq lam C y0 y1 y2 (k + 3) * RSeq lam C y0 y1 y2 (k + 4)) /
        (RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1)) * ySeq lam C y0 y1 y2 k := by
  let y := ySeq lam C y0 y1 y2
  let R := RSeq lam C y0 y1 y2
  have h1' : y (k + 3) * y k = R k * R (k + 1) := y_mul_shift3 hlam hC h0 h1 h2 k
  have h2' : y (k + 6) * y (k + 3) = R (k + 3) * R (k + 4) := y_mul_shift3 hlam hC h0 h1 h2 (k + 3)
  have hRp_ne : R k * R (k + 1) ≠ 0 :=
    ne_of_gt (lt_trans hlam (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k).1)
  have hmul : y (k + 6) * (R k * R (k + 1)) = (R (k + 3) * R (k + 4)) * y k := by
    rw [← h1', ← mul_assoc, h2']
  calc y (k + 6) = (y (k + 6) * (R k * R (k + 1))) / (R k * R (k + 1)) := (mul_div_cancel hRp_ne).symm
    _ = ((R (k + 3) * R (k + 4)) * y k) / (R k * R (k + 1)) := by rw [hmul]
    _ = (R (k + 3) * R (k + 4)) / (R k * R (k + 1)) * y k := (div_mul_eq_mul_div _ _ _).symm

theorem y_shift6_upper_div_lam (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (k : Nat) :
    ySeq lam C y0 y1 y2 (k + 6) < ySeq lam C y0 y1 y2 k / lam := by
  rw [y_shift6 hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k]
  have hyk : 0 < ySeq lam C y0 y1 y2 k := ySeq_pos hlam hC h0 h1 h2 k
  have hnum_lt : RSeq lam C y0 y1 y2 (k + 3) * RSeq lam C y0 y1 y2 (k + 4) < 1 :=
    (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi (k + 3)).2.1
  have hden_gt : lam < RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1) :=
    (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k).1
  have hden_pos : 0 < RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1) := lt_trans hlam hden_gt
  have hrat : (RSeq lam C y0 y1 y2 (k + 3) * RSeq lam C y0 y1 y2 (k + 4)) /
      (RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1)) < 1 / lam :=
    lt_trans (div_lt_div_of_pos_right hnum_lt hden_pos)
             (div_lt_div_of_pos_left zero_lt_one hlam hden_gt)
  have h4 : (1 / lam) * ySeq lam C y0 y1 y2 k = ySeq lam C y0 y1 y2 k / lam := by
    rw [div_mul_eq_mul_div, one_mul]
  rw [← h4]
  exact mul_lt_mul_of_pos_right hrat hyk

theorem y_shift6_upper_linear (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (k : Nat) :
    ySeq lam C y0 y1 y2 (k + 6) <
      (1 + (C / lam) * ySeq lam C y0 y1 y2 (k + 5)) * ySeq lam C y0 y1 y2 k := by
  rw [y_shift6 hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k]
  have hyk : 0 < ySeq lam C y0 y1 y2 k := ySeq_pos hlam hC h0 h1 h2 k
  have hnum_lt : RSeq lam C y0 y1 y2 (k + 3) * RSeq lam C y0 y1 y2 (k + 4) <
      lam + C * ySeq lam C y0 y1 y2 (k + 5) :=
    (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi (k + 3)).2.2
  have hden_gt : lam < RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1) :=
    (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k).1
  have hden_pos : 0 < RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1) := lt_trans hlam hden_gt
  have hnum_pos : 0 < lam + C * ySeq lam C y0 y1 y2 (k + 5) :=
    add_pos hlam (mul_pos hC (ySeq_pos hlam hC h0 h1 h2 (k + 5)))
  have hrat : (RSeq lam C y0 y1 y2 (k + 3) * RSeq lam C y0 y1 y2 (k + 4)) /
      (RSeq lam C y0 y1 y2 k * RSeq lam C y0 y1 y2 (k + 1)) <
      (lam + C * ySeq lam C y0 y1 y2 (k + 5)) / lam :=
    lt_trans (div_lt_div_of_pos_right hnum_lt hden_pos)
             (div_lt_div_of_pos_left hnum_pos hlam hden_gt)
  have heq : (lam + C * ySeq lam C y0 y1 y2 (k + 5)) / lam =
      1 + (C / lam) * ySeq lam C y0 y1 y2 (k + 5) := by
    rw [add_div, div_self (ne_of_gt hlam), div_mul_eq_mul_div]
  rw [heq] at hrat
  exact mul_lt_mul_of_pos_right hrat hyk

theorem R_magic_lower (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1) (k : Nat) :
    lam * (ySeq lam C y0 y1 y2 k + C) / (ySeq lam C y0 y1 y2 k + C * lam) <
      RSeq lam C y0 y1 y2 (k + 2) := by
  let y := ySeq lam C y0 y1 y2
  let R := RSeq lam C y0 y1 y2
  have hyk : 0 < y k := ySeq_pos hlam hC h0 h1 h2 k
  have hyk3 : 0 < y (k + 3) := ySeq_pos hlam hC h0 h1 h2 (k + 3)
  rcases R_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi (k + 1) with ⟨hlo1, hhi1⟩
  have hRk1_pos : 0 < R (k + 1) := lt_trans hlam hlo1
  have hprod : lam < y (k + 3) * y k := by
    rw [y_mul_shift3 hlam hC h0 h1 h2 k]
    exact (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k).1
  rw [R_step hlam hC h0 h1 h2 (k + 1)]
  change lam * (y k + C) / (y k + C * lam) < (lam + C * y (k + 3)) / (R (k + 1) + C * y (k + 3))
  have hden1 : 0 < y k + C * lam := add_pos hyk (mul_pos hC hlam)
  have hden2 : 0 < R (k + 1) + C * y (k + 3) := add_pos hRk1_pos (mul_pos hC hyk3)
  rw [div_lt_div_iff hden1 hden2]
  have hstep1 : (lam * (y k + C)) * (R (k + 1) + C * y (k + 3)) <
      (lam * (y k + C)) * (1 + C * y (k + 3)) :=
    mul_lt_mul_of_pos_left (add_lt_add_right hhi1 (C * y (k + 3)))
      (mul_pos hlam (add_pos hyk hC))
  have hstep2 : (lam * (y k + C)) * (1 + C * y (k + 3)) <
      (lam + C * y (k + 3)) * (y k + C * lam) := by
    have hpos : 0 < (1 - lam) * C * (y (k + 3) * y k - lam) :=
      mul_pos (mul_pos (sub_pos.2 hlam1) hC) (sub_pos.2 hprod)
    have hlt := add_lt_add_left hpos ((lam * (y k + C)) * (1 + C * y (k + 3)))
    rw [add_zero] at hlt
    have heq : (lam * (y k + C)) * (1 + C * y (k + 3)) + (1 - lam) * C * (y (k + 3) * y k - lam) =
        (lam + C * y (k + 3)) * (y k + C * lam) := by
      -- Prove via add_right_cancel with lam * C * (y (k+3) * y k) + C * lam
      -- Expand LHS + RHS using distributivity directly:
      have hA : (lam * (y k + C)) * (1 + C * y (k + 3)) =
          lam * y k + lam * C + lam * y k * (C * y (k + 3)) + lam * C * (C * y (k + 3)) := by
        rw [left_distrib, mul_one, left_distrib lam (y k) C, right_distrib, ← add_assoc]
      have hB : (lam + C * y (k + 3)) * (y k + C * lam) =
          lam * y k + lam * (C * lam) + C * y (k + 3) * y k + C * y (k + 3) * (C * lam) := by
        rw [right_distrib, left_distrib, left_distrib, ← add_assoc]
      have hC_eq : (1 - lam) * C * (y (k + 3) * y k - lam) =
          (C * y (k + 3) * y k - C * lam) - (lam * C * (y (k + 3) * y k) - lam * C * lam) := by
        rw [sub_mul, one_mul, sub_mul, mul_sub, mul_sub, mul_assoc C (y (k + 3)) (y k)]
      apply add_right_cancel (c := C * lam + lam * C * (y (k + 3) * y k))
      have hT1 : (1 - lam) * C * (y (k + 3) * y k - lam) + (C * lam + lam * C * (y (k + 3) * y k)) =
          C * y (k + 3) * y k + lam * C * lam := by
        rw [hC_eq]
        have hgen : ∀ X Y Z W : K, (X - Y) - (Z - W) + (Y + Z) = X + W := by
          intro X Y Z W
          have h1 : (X - Y) - (Z - W) = X + (-Y) + (-Z) + W := by
            rw [sub_def, sub_def, sub_def, neg_add, neg_neg, ← add_assoc]
          rw [h1]
          rw [add_assoc (X + (-Y) + (-Z)) W (Y + Z), add_comm W (Y + Z), ← add_assoc]
          rw [add_assoc (X + (-Y)) (-Z) (Y + Z), add_comm Y Z, ← add_assoc (-Z) Z Y,
              add_left_neg, zero_add, add_assoc X (-Y) Y, add_left_neg, add_zero]
        exact hgen _ _ _ _
      rw [add_assoc, hT1, hA, hB]
      have h1 : lam * y k * (C * y (k + 3)) = lam * C * (y (k + 3) * y k) := by
        rw [mul_assoc, mul_comm (y k) (C * y (k + 3)), mul_assoc C (y (k + 3)) (y k), ← mul_assoc]
      have h2 : lam * C * (C * y (k + 3)) = C * y (k + 3) * (C * lam) := by
        rw [mul_comm (lam * C) (C * y (k + 3)), mul_comm lam C]
      have h3 : lam * C = C * lam := mul_comm lam C
      have h4 : C * lam * lam = lam * (C * lam) := mul_comm (C * lam) lam
      rw [h1, h2, h3, h4]
      -- Now both sides are sums of the same 6 terms!
      -- LHS: (((lam*yk + C*lam) + lam*C*(yk3*yk)) + C*yk3*(C*lam)) + (C*yk3*yk + lam*(C*lam))
      -- RHS: (((lam*yk + lam*(C*lam)) + C*yk3*yk) + C*yk3*(C*lam)) + (C*lam + lam*C*(yk3*yk))
      -- Abstract as: (((a + b) + c) + d) + (e + f) = (((a + f) + e) + d) + (b + c)
      have hperm : ∀ a b c d e f : K,
          (((a + b) + c) + d) + (e + f) = (((a + f) + e) + d) + (b + c) := by
        intro a b c d e f
        rw [add_assoc a b c, add_assoc a f e, add_comm f e]
        -- ((a + (b+c)) + d) + (e+f) = ((a + (e+f)) + d) + (b+c)
        rw [add_assoc a (b + c) d, add_assoc a (e + f) d, add_assoc a ((b + c) + d) (e + f),
            add_assoc a ((e + f) + d) (b + c)]
        congr 1
        rw [add_assoc (b + c) d (e + f), add_comm d (e + f), ← add_assoc (b + c) (e + f) d,
            add_comm (b + c) (e + f), add_assoc (e + f) (b + c) d, add_comm (b + c) d,
            ← add_assoc (e + f) d (b + c)]
      exact hperm _ _ _ _ _ _
    rw [heq] at hlt
    exact hlt
  exact lt_trans hstep1 hstep2

end Lemma1

/-! ## Section 4: Elementary Rational Product & Geometric Sum Lemmas -/

def finSum (f : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_nonneg {f : Nat → K} (hf : ∀ j, 0 ≤ f j) (n : Nat) : 0 ≤ finSum f n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    have h := add_le_add ih (hf k)
    rw [zero_add] at h; exact h

theorem prod_le_div_sub_sum {a P : Nat → K} {d : K}
    (hd : 0 < d) (ha : ∀ j, 0 ≤ a j)
    (hP0 : P 0 ≤ d)
    (hPstep : ∀ j, P (j + 1) ≤ (1 + a j) * P j)
    (m : Nat) (hS : finSum a m < 1) :
    P m ≤ d / (1 - finSum a m) := by
  induction m with
  | zero =>
    change P 0 ≤ d / (1 - 0)
    rw [sub_zero, div_one]; exact hP0
  | succ k ih =>
    have hSk_le : finSum a k ≤ finSum a (k + 1) := by
      change finSum a k ≤ finSum a k + a k
      have h := add_le_add_left (ha k) (finSum a k)
      rw [add_zero] at h; exact h
    have hSk_lt : finSum a k < 1 := lt_of_le_of_lt hSk_le hS
    have hPk := ih hSk_lt
    have h1 : P (k + 1) ≤ (1 + a k) * (d / (1 - finSum a k)) :=
      le_trans (hPstep k) (mul_le_mul_of_nonneg_left hPk (le_of_lt (add_pos_of_pos_of_nonneg zero_lt_one (ha k))))
    have hden1 : 0 < 1 - finSum a k := sub_pos.2 hSk_lt
    have hden2 : 0 < 1 - finSum a (k + 1) := sub_pos.2 hS
    have h2 : (1 + a k) * (d / (1 - finSum a k)) ≤ d / (1 - finSum a (k + 1)) := by
      rw [mul_div_assoc, div_le_div_iff hden1 hden2]
      -- Goal: (1 + a k) * d * (1 - finSum a (k + 1)) ≤ d * (1 - finSum a k)
      have hnonneg : 0 ≤ a k * (finSum a k + a k) := by
        have hSk_nn : 0 ≤ finSum a k := finSum_nonneg ha k
        have hsum_nn : 0 ≤ finSum a k + a k := by
          have := add_le_add hSk_nn (ha k); rw [zero_add] at this; exact this
        have h := mul_le_mul_of_nonneg_left hsum_nn (ha k)
        rw [mul_zero] at h; exact h
      have hineq : (1 + a k) * (1 - finSum a (k + 1)) ≤ 1 - finSum a k := by
        change (1 + a k) * (1 - (finSum a k + a k)) ≤ 1 - finSum a k
        have heq : (1 + a k) * (1 - (finSum a k + a k)) + a k * (finSum a k + a k) = 1 - finSum a k := by
          rw [right_distrib, one_mul, mul_sub, mul_one, sub_add_eq_sub_sub]
          -- ((1 - S) - a) + (a - a*(S+a)) + a*(S+a) = 1 - S
          rw [add_assoc, sub_add_cancel, sub_add_cancel]
        have hlt := add_le_add_left hnonneg ((1 + a k) * (1 - (finSum a k + a k)))
        rw [add_zero, heq] at hlt
        exact hlt
      have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hd)
      have hre : (1 + a k) * d * (1 - finSum a (k + 1)) = d * ((1 + a k) * (1 - finSum a (k + 1))) := by
        rw [mul_comm (1 + a k) d, mul_assoc]
      rw [hre]
      exact hmul
    exact le_trans h1 h2

theorem geom_sum_bound {u : Nat → K} {U : K}
    (hu_nn : ∀ j, 0 ≤ u j)
    (hstep : ∀ j, j + 1 < m → natCast 2 * u j ≤ u (j + 1))
    (hm : 0 < m) (hlast : u (m - 1) ≤ U) :
    finSum u m ≤ natCast 2 * U := by
  -- Stronger inductive statement: finSum u (k + 1) ≤ 2 * u k
  have hstrong : ∀ k, (∀ j, j < k → natCast 2 * u j ≤ u (j + 1)) → finSum u (k + 1) ≤ natCast 2 * u k := by
    intro k
    induction k with
    | zero =>
      intro _
      change (0 : K) + u 0 ≤ natCast 2 * u 0
      rw [zero_add]
      have h2 : (natCast 2 : K) = 1 + 1 := rfl
      rw [h2, right_distrib, one_mul]
      have h := add_le_add_left (hu_nn 0) (u 0)
      rw [add_zero] at h; exact h
    | succ r ih =>
      intro hr
      change finSum u (r + 1) + u (r + 1) ≤ natCast 2 * u (r + 1)
      have hprev : finSum u (r + 1) ≤ natCast 2 * u r :=
        ih (fun j hj => hr j (Nat.lt_trans hj (Nat.lt_succ_self r)))
      have hstep_r : natCast 2 * u r ≤ u (r + 1) := hr r (Nat.lt_succ_self r)
      have h2 : (natCast 2 : K) = 1 + 1 := rfl
      rw [h2, right_distrib, one_mul]
      exact add_le_add (le_trans hprev hstep_r) (le_refl (u (r + 1)))
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ k =>
    have h1 := hstrong k (fun j hj => hstep j (Nat.add_lt_add_right hj 1))
    have h2 : natCast 2 * u k ≤ natCast 2 * U :=
      mul_le_mul_of_nonneg_left hlast (le_of_lt (natCast_pos (by decide : 0 < 2)))
    exact le_trans h1 h2

end Recurrence

/-! ## Section 5: Stage 1 (Drift), Stage 2 (4-Block Crossover), and Cycle Induction -/

section UnboundedProof

variable {K : Type} [AOF K]

def uStar (lam C : K) : K := lam * lam / (natCast 40 * C)
def vStar (lam C : K) : K := lam / (natCast 40 * C)
def initY0 (lam C : K) : K := npow lam 5 / (natCast 10000 * C)
def initY1 (lam C : K) : K := natCast 2 * initY0 lam C * initY0 lam C
def delta0 (lam C : K) : K := natCast 2 * initY1 lam C

def Good (lam C : K) (n : Nat) : Prop :=
  ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) n ≤ uStar lam C ∧
  ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) (n + 1) ≤ delta0 lam C ∧
  ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) (n + 2) ≤ vStar lam C

theorem mul_le_mul {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 (le_trans ha h1))

theorem npow_le_npow {a b : K} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : npow a n ≤ npow b n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have hnn : 0 ≤ npow a k := by
      rcases (le_iff_lt_or_eq 0 a).1 ha with hlt | rfl
      · exact le_of_lt (npow_pos hlt k)
      · cases k with
        | zero => exact le_of_lt zero_lt_one
        | succ r => rw [npow_succ, mul_zero]; exact le_refl 0
    exact mul_le_mul ih h hnn ha

theorem npow_one (n : Nat) : npow (1 : K) n = 1 := by
  induction n with
  | zero => rfl
  | succ r ih => rw [npow_succ, ih, mul_one]

theorem npow_le_of_le_one {a : K} (ha : 0 ≤ a) (h1 : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    npow a n ≤ npow a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [npow_add]
  have hk : npow a k ≤ 1 := by
    have h := npow_le_npow ha h1 k
    rw [npow_one] at h; exact h
  have hnn : 0 ≤ npow a m := by
    rcases (le_iff_lt_or_eq 0 a).1 ha with hlt | rfl
    · exact le_of_lt (npow_pos hlt m)
    · cases m with
      | zero => exact le_of_lt zero_lt_one
      | succ r => rw [npow_succ, mul_zero]; exact le_refl 0
  have h2 := mul_le_mul_of_nonneg_left hk hnn
  rw [mul_one] at h2; exact h2

theorem param_facts {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) :
    let lam := α * C * C
    0 < C ∧ 0 < lam ∧ lam * (C * C) ≤ 1 / natCast 10000 ∧
    lam * C ≤ 1 / natCast 120000 ∧ lam ≤ 1 / natCast 1000000 ∧ lam < 1 := by
  let lam := α * C * C
  have hC_pos : 0 < C := lt_of_lt_of_le (natCast_pos (by decide : 0 < 12)) hC
  have hlam_pos : 0 < lam := mul_pos (mul_pos hα hC_pos) hC_pos
  have hC4 : npow C 4 = C * C * C * C := by
    change 1 * C * C * C * C = C * C * C * C
    rw [one_mul]
  have hlamC2 : lam * (C * C) ≤ 1 / natCast 10000 := by
    have heq : lam * (C * C) = α * npow C 4 := by
      rw [hC4]
      change (α * C * C) * (C * C) = α * (C * C * C * C)
      have hL : (α * C * C) * (C * C) = α * (C * (C * (C * C))) := by
        rw [mul_assoc, mul_assoc]
      have hR : α * (C * C * C * C) = α * (C * (C * (C * C))) := by
        rw [mul_assoc C C C, mul_assoc C (C * C) C, mul_assoc C C C]
      rw [hL, hR]
    rw [heq]; exact hparam
  have hlamC : lam * C ≤ 1 / natCast 120000 := by
    rw [le_div_iff (natCast_pos (by decide : 0 < 120000))]
    have h120 : (natCast 120000 : K) = natCast 12 * natCast 10000 := by
      rw [← natCast_mul]
    rw [h120, ← mul_assoc]
    have h1 : lam * C * natCast 12 ≤ lam * (C * C) := by
      rw [mul_assoc lam C (natCast 12)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (le_of_lt hC_pos)) (le_of_lt hlam_pos)
    have h2 : lam * (C * C) * natCast 10000 ≤ 1 :=
      (le_div_iff (natCast_pos (by decide : 0 < 10000))).1 hlamC2
    exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (natCast_pos (by decide : 0 < 10000)))) h2
  have hlam_le : lam ≤ 1 / natCast 1000000 := by
    rw [le_div_iff (natCast_pos (by decide : 0 < 1000000))]
    have h100 : (natCast 100 : K) ≤ C * C := by
      have h10 : (natCast 10 : K) ≤ C := le_trans (natCast_le_natCast (by decide : 10 ≤ 12)) hC
      have h := mul_le_mul h10 h10 (le_of_lt (natCast_pos (by decide : 0 < 10))) (le_of_lt (natCast_pos (by decide : 0 < 10)))
      rw [← natCast_mul] at h; exact h
    have h1 : lam * natCast 100 ≤ lam * (C * C) :=
      mul_le_mul_of_nonneg_left h100 (le_of_lt hlam_pos)
    have h1m : (natCast 1000000 : K) = natCast 100 * natCast 10000 := by rw [← natCast_mul]
    rw [h1m, ← mul_assoc]
    have h2 : lam * (C * C) * natCast 10000 ≤ 1 :=
      (le_div_iff (natCast_pos (by decide : 0 < 10000))).1 hlamC2
    exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt (natCast_pos (by decide : 0 < 10000)))) h2
  have hlam_lt1 : lam < 1 := by
    have hlt : (1 : K) / natCast 1000000 < 1 := by
      rw [div_lt_iff (natCast_pos (by decide : 0 < 1000000)), one_mul]
      exact natCast_lt_natCast (by decide : 1 < 1000000)
    exact lt_of_le_of_lt hlam_le hlt
  exact ⟨hC_pos, hlam_pos, hlamC2, hlamC, hlam_le, hlam_lt1⟩

theorem init_facts {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) :
    let lam := α * C * C
    0 < initY0 lam C ∧ 0 < initY1 lam C ∧
    lam < RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) 0 ∧
    RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) 0 < 1 ∧
    Good lam C 0 ∧
    natCast 2 * delta0 lam C ≤ npow lam 6 / (natCast 1000 * C) := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, hlamC2, hlamC, hlam_le, hlam_lt1⟩
  let lam := α * C * C
  have h2_pos : (0 : K) < natCast 2 := natCast_pos (by decide : 0 < 2)
  have h40_pos : (0 : K) < natCast 40 := natCast_pos (by decide : 0 < 40)
  have h1000_pos : (0 : K) < natCast 1000 := natCast_pos (by decide : 0 < 1000)
  have h10000_pos : (0 : K) < natCast 10000 := natCast_pos (by decide : 0 < 10000)
  have hy0_pos : 0 < initY0 lam C :=
    div_pos (npow_pos hlam_pos 5) (mul_pos h10000_pos hC_pos)
  have hy1_pos : 0 < initY1 lam C :=
    mul_pos (mul_pos h2_pos hy0_pos) hy0_pos
  have hR0_eq : RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) 0 = 1 / natCast 2 := by
    unfold RSeq
    change initY0 lam C * initY0 lam C / (natCast 2 * initY0 lam C * initY0 lam C) = 1 / natCast 2
    have hsq_ne : initY0 lam C * initY0 lam C ≠ 0 := ne_of_gt (mul_pos hy0_pos hy0_pos)
    rw [mul_assoc (natCast 2)]
    calc initY0 lam C * initY0 lam C / (natCast 2 * (initY0 lam C * initY0 lam C))
        = (1 * (initY0 lam C * initY0 lam C)) / (natCast 2 * (initY0 lam C * initY0 lam C)) := by rw [one_mul]
      _ = 1 / natCast 2 := mul_div_mul_right (ne_of_gt h2_pos) hsq_ne
  have hR0_lo : lam < RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) 0 := by
    rw [hR0_eq]
    have hlt : (1 : K) / natCast 1000000 < 1 / natCast 2 :=
      div_lt_div_of_pos_left zero_lt_one h2_pos (natCast_lt_natCast (by decide : 2 < 1000000))
    exact lt_of_le_of_lt hlam_le hlt
  have hR0_hi : RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) 0 < 1 := by
    rw [hR0_eq, div_lt_iff h2_pos, one_mul]
    exact natCast_lt_natCast (by decide : 1 < 2)
  have hy0_le_u : initY0 lam C ≤ uStar lam C := by
    unfold initY0 uStar
    have h5 : npow lam 5 = lam * lam * npow lam 3 := by
      have h := npow_add lam 2 3
      have h2 : npow lam 2 = lam * lam := by change 1 * lam * lam = lam * lam; rw [one_mul]
      rw [h2] at h; exact h
    rw [h5]
    have hlam3_le : npow lam 3 ≤ 1 := npow_le_of_le_one (le_of_lt hlam_pos) (le_of_lt hlam_lt1) (by decide : 0 ≤ 3)
    have hnum : lam * lam * npow lam 3 ≤ lam * lam := by
      have h := mul_le_mul_of_nonneg_left hlam3_le (le_of_lt (mul_pos hlam_pos hlam_pos))
      rw [mul_one] at h; exact h
    have hden : natCast 40 * C ≤ natCast 10000 * C :=
      mul_le_mul_of_nonneg_right (natCast_le_natCast (by decide : 40 ≤ 10000)) (le_of_lt hC_pos)
    exact le_trans (div_le_div_of_pos_right hnum (mul_pos h10000_pos hC_pos))
                   (div_le_div_of_pos_left (mul_pos hlam_pos hlam_pos) (mul_pos h40_pos hC_pos) hden)
  have hu_le_v : uStar lam C ≤ vStar lam C := by
    unfold uStar vStar
    have hnum : lam * lam ≤ lam := by
      have h := mul_le_mul_of_nonneg_left (le_of_lt hlam_lt1) (le_of_lt hlam_pos)
      rw [mul_one] at h; exact h
    exact div_le_div_of_pos_right hnum (mul_pos h40_pos hC_pos)
  have hy1_le_d0 : initY1 lam C ≤ delta0 lam C := by
    unfold delta0
    have h := mul_le_mul_of_nonneg_right (natCast_le_natCast (by decide : 1 ≤ 2)) (le_of_lt hy1_pos)
    rw [natCast_one, one_mul] at h; exact h
  have hGood0 : Good lam C 0 := ⟨hy0_le_u, hy1_le_d0, le_trans hy0_le_u hu_le_v⟩
  have h2d0 : natCast 2 * delta0 lam C ≤ npow lam 6 / (natCast 1000 * C) := by
    -- 2 * delta0 = 8 * (lam^5 / (10000 * C))^2 = 8 * lam^10 / (10^8 * C^2) ≤ lam^6 / (1000 * C)
    -- Since lam^4 ≤ 1, 8 / (10^8 * C) ≤ 1 / 1000 (as 8 * 1000 ≤ 10^8 * 12)
    unfold delta0 initY1 initY0
    have hden_ne : natCast 10000 * C ≠ 0 := ne_of_gt (mul_pos h10000_pos hC_pos)
    have hpow10 : npow lam 5 * npow lam 5 = npow lam 6 * npow lam 4 := by
      rw [← npow_add, ← npow_add]
    have hlam4_le : npow lam 4 ≤ 1 :=
      npow_le_of_le_one (le_of_lt hlam_pos) (le_of_lt hlam_lt1) (by decide : 0 ≤ 4)
    have hsq : (npow lam 5 / (natCast 10000 * C)) * (npow lam 5 / (natCast 10000 * C)) =
        (npow lam 6 * npow lam 4) / ((natCast 10000 * C) * (natCast 10000 * C)) := by
      rw [div_mul_div hden_ne hden_ne, hpow10]
    have h8 : natCast 2 * (natCast 2 * (natCast 2 * (npow lam 5 / (natCast 10000 * C)) * (npow lam 5 / (natCast 10000 * C)))) =
        (natCast 8 * (npow lam 6 * npow lam 4)) / ((natCast 10000 * C) * (natCast 10000 * C)) := by
      rw [mul_assoc (natCast 2) (npow lam 5 / (natCast 10000 * C)), hsq]
      rw [← mul_assoc (natCast 2) (natCast 2), ← mul_assoc (natCast 2 * natCast 2) (natCast 2)]
      have h222 : (natCast 2 : K) * natCast 2 * natCast 2 = natCast 8 := by
        rw [← natCast_mul, ← natCast_mul]
      rw [h222, mul_div_assoc]
    rw [h8, div_le_div_iff (mul_pos (mul_pos h10000_pos hC_pos) (mul_pos h10000_pos hC_pos)) (mul_pos h1000_pos hC_pos)]
    -- Goal: (8 * (lam^6 * lam^4)) * (1000 * C) ≤ lam^6 * ((10000 * C) * (10000 * C))
    have hL : natCast 8 * (npow lam 6 * npow lam 4) * (natCast 1000 * C) ≤
        npow lam 6 * (natCast 8000 * C) := by
      have h1 : npow lam 6 * npow lam 4 ≤ npow lam 6 := by
        have := mul_le_mul_of_nonneg_left hlam4_le (le_of_lt (npow_pos hlam_pos 6))
        rw [mul_one] at this; exact this
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt (natCast_pos (by decide : 0 < 8)))) (le_of_lt (mul_pos h1000_pos hC_pos))
      have h3 : natCast 8 * npow lam 6 * (natCast 1000 * C) = npow lam 6 * (natCast 8000 * C) := by
        rw [mul_comm (natCast 8) (npow lam 6), mul_assoc (npow lam 6), ← mul_assoc (natCast 8), ← natCast_mul]
      rw [h3] at h2; exact h2
    have hR : natCast 8000 * C ≤ (natCast 10000 * C) * (natCast 10000 * C) := by
      have h1 : (natCast 8000 : K) ≤ natCast 10000 * (natCast 10000 * C) := by
        have h12 : (natCast 10000 : K) * natCast 12 ≤ natCast 10000 * C :=
          mul_le_mul_of_nonneg_left hC (le_of_lt h10000_pos)
        have h10000 : (natCast 8000 : K) ≤ natCast 10000 * (natCast 10000 * natCast 12) := by
          rw [← natCast_mul, ← natCast_mul]
          exact natCast_le_natCast (by decide : 8000 ≤ 10000 * (10000 * 12))
        exact le_trans h10000 (mul_le_mul_of_nonneg_left h12 (le_of_lt h10000_pos))
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hC_pos)
      have h3 : natCast 10000 * (natCast 10000 * C) * C = (natCast 10000 * C) * (natCast 10000 * C) := by
        rw [mul_assoc (natCast 10000) (natCast 10000 * C) C,
            mul_comm (natCast 10000 * C) C, ← mul_assoc (natCast 10000) C (natCast 10000 * C)]
      rw [h3] at h2; exact h2
    exact le_trans hL (mul_le_mul_of_nonneg_left hR (le_of_lt (npow_pos hlam_pos 6)))
  exact ⟨hy0_pos, hy1_pos, hR0_lo, hR0_hi, hGood0, h2d0⟩

/-- Helper: if `100 ≤ C * y (n + 2)` then `99 / 100 < R (n + 1)`. -/
theorem R_gt_99_100 {lam C y0 y1 y2 : K}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1)
    {n : Nat} (hCy : natCast 100 ≤ C * ySeq lam C y0 y1 y2 (n + 2)) :
    natCast 99 / natCast 100 < RSeq lam C y0 y1 y2 (n + 1) := by
  have h100 : (0 : K) < natCast 100 := natCast_pos (by decide : 0 < 100)
  have hCy_pos : 0 < C * ySeq lam C y0 y1 y2 (n + 2) := lt_of_lt_of_le h100 hCy
  have hinv : 1 / (C * ySeq lam C y0 y1 y2 (n + 2)) ≤ 1 / natCast 100 :=
    div_le_div_of_pos_left zero_lt_one h100 hCy
  have hsub : natCast 99 / natCast 100 ≤ 1 - 1 / (C * ySeq lam C y0 y1 y2 (n + 2)) := by
    have h99 : natCast 99 / natCast 100 = (1 : K) - 1 / natCast 100 := by
      have hsub100 : (natCast 100 : K) - 1 = natCast 99 := by
        have h : (natCast 99 : K) + 1 = natCast 100 := (natCast_succ 99).symm
        rw [← h, add_sub_cancel]
      calc natCast 99 / natCast 100 = ((natCast 100 : K) - 1) / natCast 100 := by rw [hsub100]
        _ = natCast 100 / natCast 100 - 1 / natCast 100 := sub_div _ _ _
        _ = 1 - 1 / natCast 100 := by rw [div_self (ne_of_gt h100)]
    rw [h99]
    have hneg : -(1 / natCast 100 : K) ≤ -(1 / (C * ySeq lam C y0 y1 y2 (n + 2))) := by
      have h := sub_nonneg.2 hinv
      have h2 := add_le_add_right h (-(1 / natCast 100 : K))
      rw [zero_add] at h2
      have h3 := add_le_add_left h2 (-(1 / (C * ySeq lam C y0 y1 y2 (n + 2))))
      -- Simpler: directly add (1 / Cy + 1 / 100) to both sides? No:
      have hneg_le : ∀ x y : K, x ≤ y → -y ≤ -x := by
        intro x y hxy
        have h1' := add_le_add_right hxy (-y)
        rw [add_right_neg] at h1'
        have h2' := add_le_add_left h1' (-x)
        rw [add_zero, ← add_assoc, add_left_neg, zero_add] at h2'
        exact h2'
      exact hneg_le _ _ hinv
    exact add_le_add_left hneg 1
  exact lt_of_le_of_lt hsub (R_large_lower hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi n)

/-- Helper: if `y k ≤ B` then `lam / B < y (k + 3)`. -/
theorem y_shift3_gt_of_le {lam C y0 y1 y2 B : K}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hC : 0 < C)
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2)
    (hR0_lo : lam < RSeq lam C y0 y1 y2 0) (hR0_hi : RSeq lam C y0 y1 y2 0 < 1)
    {k : Nat} (hB : 0 < B) (hyk : ySeq lam C y0 y1 y2 k ≤ B) :
    lam / B < ySeq lam C y0 y1 y2 (k + 3) := by
  have hyk_pos : 0 < ySeq lam C y0 y1 y2 k := ySeq_pos hlam hC h0 h1 h2 k
  have hprod : lam < ySeq lam C y0 y1 y2 (k + 3) * ySeq lam C y0 y1 y2 k := by
    rw [y_mul_shift3 hlam hC h0 h1 h2 k]
    exact (R_prod_bounds hlam hlam1 hC h0 h1 h2 hR0_lo hR0_hi k).1
  rw [div_lt_iff hB]
  exact lt_of_lt_of_le hprod (mul_le_mul_of_nonneg_left hyk (le_of_lt (ySeq_pos hlam hC h0 h1 h2 (k + 3))))

/-- Stage 1 single 6-step drift lemma. -/
theorem drift_step {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) {k : Nat}
    (hy0 : ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) k ≤ uStar (α * C * C) C)
    (hy1 : ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) (k + 1) ≤ natCast 2 * delta0 (α * C * C) C)
    (hy2 : ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) (k + 2) ≤ vStar (α * C * C) C) :
    let lam := α * C * C
    let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
    natCast 2 * y k < y (k + 6) ∧
    y (k + 6) < y k / lam ∧
    y (k + 8) < y (k + 2) ∧
    y (k + 7) < (1 + (C / lam) * y (k + 6)) * y (k + 1) := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, hlamC2, hlamC, hlam_le, hlam_lt1⟩
  rcases init_facts hα hC hparam with ⟨hi0, hi1, hR0_lo, hR0_hi, _, h2d0⟩
  let lam := α * C * C
  let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  let R := RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  have h40_pos : (0 : K) < natCast 40 := natCast_pos (by decide : 0 < 40)
  have h100_pos : (0 : K) < natCast 100 := natCast_pos (by decide : 0 < 100)
  have h1000_pos : (0 : K) < natCast 1000 := natCast_pos (by decide : 0 < 1000)
  -- Bounds on C * y (k + 3), C * y (k + 4), C * y (k + 5) ≥ 100:
  have hCy3 : natCast 100 ≤ C * y (k + 3) := by
    have hv : y k ≤ vStar lam C := by
      have hu : uStar lam C ≤ vStar lam C := by
        unfold uStar vStar
        have h := mul_le_mul_of_nonneg_left (le_of_lt hlam_lt1) (le_of_lt hlam_pos)
        rw [mul_one] at h
        exact div_le_div_of_pos_right h (mul_pos h40_pos hC_pos)
      exact le_trans hy0 hu
    have hgt : lam / vStar lam C < y (k + 3) :=
      y_shift3_gt_of_le hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi
        (div_pos hlam_pos (mul_pos h40_pos hC_pos)) hv
    have heq : lam / vStar lam C = natCast 40 * C := by
      unfold vStar
      rw [div_div_eq_mul_div (ne_of_gt hlam_pos) (ne_of_gt (mul_pos h40_pos hC_pos))]
      rw [mul_comm lam (natCast 40 * C), mul_div_cancel (ne_of_gt hlam_pos)]
    rw [heq] at hgt
    have h1 := mul_lt_mul_of_pos_left hgt hC_pos
    have h2 : natCast 100 ≤ C * (natCast 40 * C) := by
      have h12 : natCast 12 ≤ C := hC
      have h12_pos : (0 : K) < natCast 12 := natCast_pos (by decide : 0 < 12)
      have hmul : natCast 12 * (natCast 40 * natCast 12) ≤ C * (natCast 40 * C) :=
        mul_le_mul h12 (mul_le_mul_of_nonneg_left h12 (le_of_lt h40_pos))
          (le_of_lt h12_pos) (le_of_lt (mul_pos h40_pos h12_pos))
      have hnum : (natCast 100 : K) ≤ natCast 12 * (natCast 40 * natCast 12) := by
        rw [← natCast_mul, ← natCast_mul]
        exact natCast_le_natCast (by decide : 100 ≤ 12 * (40 * 12))
      exact le_trans hnum hmul
    exact le_of_lt (lt_of_le_of_lt h2 h1)
  have hCy4 : natCast 100 ≤ C * y (k + 4) := by
    have h1 : y (k + 1) ≤ vStar lam C := by
      have h2 : npow lam 6 / (natCast 1000 * C) ≤ vStar lam C := by
        unfold vStar
        have h6 : npow lam 6 ≤ lam := by
          have h := npow_le_of_le_one (le_of_lt hlam_pos) (le_of_lt hlam_lt1) (by decide : 1 ≤ 6)
          have h1' : npow lam 1 = lam := by change 1 * lam = lam; rw [one_mul]
          rw [h1'] at h; exact h
        have hden : natCast 40 * C ≤ natCast 1000 * C :=
          mul_le_mul_of_nonneg_right (natCast_le_natCast (by decide : 40 ≤ 1000)) (le_of_lt hC_pos)
        exact le_trans (div_le_div_of_pos_right h6 (mul_pos h1000_pos hC_pos))
                       (div_le_div_of_pos_left hlam_pos (mul_pos h40_pos hC_pos) hden)
      exact le_trans (le_trans hy1 h2d0) h2
    have hgt : lam / vStar lam C < y (k + 4) :=
      y_shift3_gt_of_le hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi
        (div_pos hlam_pos (mul_pos h40_pos hC_pos)) h1
    have heq : lam / vStar lam C = natCast 40 * C := by
      unfold vStar
      rw [div_div_eq_mul_div (ne_of_gt hlam_pos) (ne_of_gt (mul_pos h40_pos hC_pos))]
      rw [mul_comm lam (natCast 40 * C), mul_div_cancel (ne_of_gt hlam_pos)]
    rw [heq] at hgt
    have h2 : natCast 100 ≤ C * (natCast 40 * C) := by
      have h12_pos : (0 : K) < natCast 12 := natCast_pos (by decide : 0 < 12)
      have hmul : natCast 12 * (natCast 40 * natCast 12) ≤ C * (natCast 40 * C) :=
        mul_le_mul hC (mul_le_mul_of_nonneg_left hC (le_of_lt h40_pos))
          (le_of_lt h12_pos) (le_of_lt (mul_pos h40_pos h12_pos))
      have hnum : (natCast 100 : K) ≤ natCast 12 * (natCast 40 * natCast 12) := by
        rw [← natCast_mul, ← natCast_mul]
        exact natCast_le_natCast (by decide : 100 ≤ 12 * (40 * 12))
      exact le_trans hnum hmul
    exact le_of_lt (lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hgt hC_pos))
  have hCy5 : natCast 100 ≤ C * y (k + 5) := by
    have hgt : lam / vStar lam C < y (k + 5) :=
      y_shift3_gt_of_le hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi
        (div_pos hlam_pos (mul_pos h40_pos hC_pos)) hy2
    have heq : lam / vStar lam C = natCast 40 * C := by
      unfold vStar
      rw [div_div_eq_mul_div (ne_of_gt hlam_pos) (ne_of_gt (mul_pos h40_pos hC_pos))]
      rw [mul_comm lam (natCast 40 * C), mul_div_cancel (ne_of_gt hlam_pos)]
    rw [heq] at hgt
    have h2 : natCast 100 ≤ C * (natCast 40 * C) := by
      have h12_pos : (0 : K) < natCast 12 := natCast_pos (by decide : 0 < 12)
      have hmul : natCast 12 * (natCast 40 * natCast 12) ≤ C * (natCast 40 * C) :=
        mul_le_mul hC (mul_le_mul_of_nonneg_left hC (le_of_lt h40_pos))
          (le_of_lt h12_pos) (le_of_lt (mul_pos h40_pos h12_pos))
      have hnum : (natCast 100 : K) ≤ natCast 12 * (natCast 40 * natCast 12) := by
        rw [← natCast_mul, ← natCast_mul]
        exact natCast_le_natCast (by decide : 100 ≤ 12 * (40 * 12))
      exact le_trans hnum hmul
    exact le_of_lt (lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hgt hC_pos))
  have hR2 : natCast 99 / natCast 100 < R (k + 2) :=
    R_gt_99_100 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi hCy3
  have hR3 : natCast 99 / natCast 100 < R (k + 3) :=
    R_gt_99_100 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi hCy4
  have hR4 : natCast 99 / natCast 100 < R (k + 4) :=
    R_gt_99_100 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi hCy5
  have h99_pos : (0 : K) < natCast 99 / natCast 100 := div_pos (natCast_pos (by decide : 0 < 99)) h100_pos
  have hR34 : (natCast 99 / natCast 100) * (natCast 99 / natCast 100) < R (k + 3) * R (k + 4) :=
    mul_lt_mul hR3 hR4 h99_pos h99_pos
  have hR23 : (natCast 99 / natCast 100) * (natCast 99 / natCast 100) < R (k + 2) * R (k + 3) :=
    mul_lt_mul hR2 hR3 h99_pos h99_pos
  have hhalf_lt : (1 : K) / natCast 2 < (natCast 99 / natCast 100) * (natCast 99 / natCast 100) := by
    rw [div_mul_div (ne_of_gt h100_pos) (ne_of_gt h100_pos)]
    rw [div_lt_div_iff (natCast_pos (by decide : 0 < 2)) (mul_pos h100_pos h100_pos)]
    rw [one_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
    exact natCast_lt_natCast (by decide : 100 * 100 < 99 * 99 * 2)
  have hR34_gt : 1 / natCast 2 < R (k + 3) * R (k + 4) := lt_trans hhalf_lt hR34
  have hR23_gt : 1 / natCast 2 < R (k + 2) * R (k + 3) := lt_trans hhalf_lt hR23
  -- Now prove all 4 conclusions:
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 2 * y k < y (k + 6)
    have hsh6 : y (k + 6) = (R (k + 3) * R (k + 4)) / (R k * R (k + 1)) * y k :=
      y_shift6 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k
    change natCast 2 * y k < y (k + 6)
    rw [hsh6]
    have hyk_pos : 0 < y k := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 k
    have hRk01_lt : R k * R (k + 1) < natCast 2 * lam := by
      have h1 := (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k).2.2
      have hCy2 : C * y (k + 2) ≤ lam := by
        have h := mul_le_mul_of_nonneg_left hy2 (le_of_lt hC_pos)
        have heq : C * vStar lam C = lam / natCast 40 := by
          unfold vStar
          rw [mul_div_assoc, mul_comm C lam,
              mul_div_mul_right (ne_of_gt h40_pos) (ne_of_gt hC_pos)]
        rw [heq] at h
        have hlt40 : lam / natCast 40 ≤ lam := by
          rw [div_le_iff h40_pos]
          have h1' := mul_le_mul_of_nonneg_left (natCast_le_natCast (by decide : 1 ≤ 40)) (le_of_lt hlam_pos)
          rw [natCast_one, mul_one] at h1'; exact h1'
        exact le_trans h hlt40
      have h2 := lt_of_lt_of_le h1 (add_le_add_left hCy2 lam)
      have h2lam : lam + lam = natCast 2 * lam := by
        have h : (natCast 2 : K) = 1 + 1 := rfl
        rw [h, right_distrib, one_mul]
      rw [h2lam] at h2; exact h2
    have hRk01_pos : 0 < R k * R (k + 1) :=
      lt_trans hlam_pos (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k).1
    have hrat : natCast 2 < (R (k + 3) * R (k + 4)) / (R k * R (k + 1)) := by
      rw [lt_div_iff hRk01_pos]
      have h4lam : natCast 2 * (R k * R (k + 1)) < natCast 4 * lam := by
        have h := mul_lt_mul_of_pos_left hRk01_lt (natCast_pos (by decide : 0 < 2))
        rw [← mul_assoc (natCast 2) (natCast 2) lam, ← natCast_mul] at h; exact h
      have h4lam_le : natCast 4 * lam < 1 / natCast 2 := by
        have h1 : natCast 4 * lam ≤ natCast 4 / natCast 1000000 := by
          have h := mul_le_mul_of_nonneg_left hlam_le (le_of_lt (natCast_pos (by decide : 0 < 4)))
          rw [mul_div_assoc, mul_one] at h; exact h
        have h2 : (natCast 4 : K) / natCast 1000000 < 1 / natCast 2 := by
          rw [div_lt_div_iff (natCast_pos (by decide : 0 < 1000000)) (natCast_pos (by decide : 0 < 2))]
          rw [one_mul, ← natCast_mul]
          exact natCast_lt_natCast (by decide : 4 * 2 < 1000000)
        exact lt_of_le_of_lt h1 h2
      exact lt_trans (lt_trans h4lam h4lam_le) hR34_gt
    exact mul_lt_mul_of_pos_right hrat hyk_pos
  · exact y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k
  · -- y (k + 8) < y (k + 2)
    have hsh8 : y (k + 8) = (R (k + 5) * R (k + 6)) / (R (k + 2) * R (k + 3)) * y (k + 2) :=
      y_shift6 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 2)
    change y (k + 8) < y (k + 2)
    rw [hsh8]
    have hyk2_pos : 0 < y (k + 2) := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (k + 2)
    have hR56_lt : R (k + 5) * R (k + 6) < natCast 2 * lam := by
      have h1 := (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 5)).2.2
      have hy7_lt : y (k + 7) < y (k + 1) / lam :=
        y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 1)
      have hCy7 : C * y (k + 7) ≤ lam := by
        have hle1 : y (k + 7) ≤ (npow lam 6 / (natCast 1000 * C)) / lam :=
          le_trans (le_of_lt hy7_lt) (div_le_div_of_pos_right (le_trans hy1 h2d0) hlam_pos)
        have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt hC_pos)
        have hpow6 : npow lam 6 = npow lam 5 * lam := rfl
        have hsimp : C * ((npow lam 6 / (natCast 1000 * C)) / lam) = npow lam 5 / natCast 1000 := by
          rw [hpow6, div_div (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt hlam_pos)]
          rw [mul_div_mul_right (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt hlam_pos)]
          rw [mul_div_assoc, mul_comm C (npow lam 5),
              mul_div_mul_right (ne_of_gt h1000_pos) (ne_of_gt hC_pos)]
        rw [hsimp] at hmul
        have h5le : npow lam 5 ≤ lam := by
          have h := npow_le_of_le_one (le_of_lt hlam_pos) (le_of_lt hlam_lt1) (by decide : 1 ≤ 5)
          have h1' : npow lam 1 = lam := by change 1 * lam = lam; rw [one_mul]
          rw [h1'] at h; exact h
        have hle2 : npow lam 5 / natCast 1000 ≤ lam := by
          rw [div_le_iff h1000_pos]
          have h1' := mul_le_mul_of_nonneg_left (natCast_le_natCast (by decide : 1 ≤ 1000)) (le_of_lt hlam_pos)
          rw [natCast_one, mul_one] at h1'
          exact le_trans h5le h1'
        exact le_trans hmul hle2
      have h2 := lt_of_lt_of_le h1 (add_le_add_left hCy7 lam)
      have h2lam : lam + lam = natCast 2 * lam := by
        have h : (natCast 2 : K) = 1 + 1 := rfl
        rw [h, right_distrib, one_mul]
      rw [h2lam] at h2; exact h2
    have hR23_pos : 0 < R (k + 2) * R (k + 3) := lt_trans (div_pos zero_lt_one (natCast_pos (by decide : 0 < 2))) hR23_gt
    have hrat : (R (k + 5) * R (k + 6)) / (R (k + 2) * R (k + 3)) < 1 := by
      rw [div_lt_iff hR23_pos, one_mul]
      have h2lam_lt : natCast 2 * lam < 1 / natCast 2 := by
        have h1 : natCast 2 * lam ≤ natCast 2 / natCast 1000000 := by
          have h := mul_le_mul_of_nonneg_left hlam_le (le_of_lt (natCast_pos (by decide : 0 < 2)))
          rw [mul_div_assoc, mul_one] at h; exact h
        have h2 : (natCast 2 : K) / natCast 1000000 < 1 / natCast 2 := by
          rw [div_lt_div_iff (natCast_pos (by decide : 0 < 1000000)) (natCast_pos (by decide : 0 < 2))]
          rw [one_mul, ← natCast_mul]
          exact natCast_lt_natCast (by decide : 2 * 2 < 1000000)
        exact lt_of_le_of_lt h1 h2
      exact lt_trans (lt_trans hR56_lt h2lam_lt) hR23_gt
    have hfin := mul_lt_mul_of_pos_right hrat hyk2_pos
    rw [one_mul] at hfin; exact hfin
  · exact y_shift6_upper_linear hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 1)

/-- Helper: either all `f j ≤ B` for `j ≤ M`, or there is a least `m ≤ M` with `B < f m`. -/
theorem all_le_or_exists_least_gt {f : Nat → K} {B : K} (M : Nat) :
    (∀ j : Nat, j ≤ M → f j ≤ B) ∨
    (∃ m : Nat, m ≤ M ∧ B < f m ∧ ∀ j : Nat, j < m → f j ≤ B) := by
  induction M with
  | zero =>
    rcases lt_trichotomy B (f 0) with hlt | heq | hgt
    · exact Or.inr ⟨0, Nat.le_refl 0, hlt, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    · exact Or.inl (fun j hj => by rw [Nat.le_zero.1 hj, heq]; exact le_refl _)
    · exact Or.inl (fun j hj => by rw [Nat.le_zero.1 hj]; exact le_of_lt hgt)
  | succ k ih =>
    rcases ih with hall | ⟨m, hmle, hmlt, hmmin⟩
    · rcases lt_trichotomy B (f (k + 1)) with hlt | heq | hgt
      · exact Or.inr ⟨k + 1, Nat.le_refl _, hlt, fun j hj => hall j (Nat.lt_succ_iff.1 hj)⟩
      · refine Or.inl (fun j hj => ?_)
        rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
        · rw [heq]; exact le_refl _
        · exact hall j (Nat.lt_succ_iff.1 hjlt)
      · refine Or.inl (fun j hj => ?_)
        rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
        · exact le_of_lt hgt
        · exact hall j (Nat.lt_succ_iff.1 hjlt)
    · exact Or.inr ⟨m, Nat.le_trans hmle (Nat.le_succ k), hmlt, hmmin⟩

/-- Stage 1 (Drift): starting from `Good lam C n`, the sequence drifts by 6-step blocks
    until `y (n + 6 * m)` first exceeds `uStar`, while `y (n + 6 * m + 1) < (11 / 10) * y (n + 1)`. -/
theorem stage1_drift {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) {n : Nat}
    (hGood : Good (α * C * C) C n) :
    let lam := α * C * C
    let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
    ∃ m : Nat, 0 < m ∧
      uStar lam C < y (n + 6 * m) ∧
      y (n + 6 * m) < uStar lam C / lam ∧
      y (n + 6 * m + 1) ≤ (natCast 11 / natCast 10) * y (n + 1) := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, hlamC2, hlamC, hlam_le, hlam_lt1⟩
  rcases init_facts hα hC hparam with ⟨hi0, hi1, hR0_lo, hR0_hi, _, h2d0⟩
  let lam := α * C * C
  let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  have hyn_pos : 0 < y n := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 n
  have hyn1_pos : 0 < y (n + 1) := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n + 1)
  have h10_pos : (0 : K) < natCast 10 := natCast_pos (by decide : 0 < 10)
  have h20_pos : (0 : K) < natCast 20 := natCast_pos (by decide : 0 < 20)
  have h40_pos : (0 : K) < natCast 40 := natCast_pos (by decide : 0 < 40)
  have h11_10_le2 : (natCast 11 / natCast 10 : K) ≤ natCast 2 := by
    rw [div_le_iff h10_pos, ← natCast_mul]
    exact natCast_le_natCast (by decide : 11 ≤ 2 * 10)
  have hinv_19_20 : (1 : K) / (1 - 1 / natCast 20) < natCast 11 / natCast 10 := by
    have hsub : (1 : K) - 1 / natCast 20 = natCast 19 / natCast 20 := by
      have h19 : (natCast 20 : K) - 1 = natCast 19 := by
        have h : (natCast 19 : K) + 1 = natCast 20 := (natCast_succ 19).symm
        rw [← h, add_sub_cancel]
      calc (1 : K) - 1 / natCast 20 = natCast 20 / natCast 20 - 1 / natCast 20 := by rw [div_self (ne_of_gt h20_pos)]
        _ = (natCast 20 - 1) / natCast 20 := (sub_div _ _ _).symm
        _ = natCast 19 / natCast 20 := by rw [h19]
    rw [hsub, div_div_eq_mul_div (ne_of_gt (natCast_pos (by decide : 0 < 19))) (ne_of_gt h20_pos), one_mul]
    rw [div_lt_div_iff (natCast_pos (by decide : 0 < 19)) h10_pos, ← natCast_mul, ← natCast_mul]
    exact natCast_lt_natCast (by decide : 20 * 10 < 11 * 19)
  -- Helper invariant for all prefixes where y (n + 6 * j) ≤ uStar for j < r:
  have hprefix : ∀ r : Nat, (∀ j : Nat, j < r → y (n + 6 * j) ≤ uStar lam C) →
      (npow (natCast 2) r * y n ≤ y (n + 6 * r)) ∧
      (y (n + 6 * r + 1) ≤ (natCast 11 / natCast 10) * y (n + 1)) ∧
      (y (n + 6 * r + 2) ≤ vStar lam C) ∧
      (∀ j : Nat, j < r → natCast 2 * y (n + 6 * j) < y (n + 6 * (j + 1))) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨?_, ?_, ?_, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      · rw [Nat.mul_zero, Nat.add_zero, npow_zero, one_mul]; exact le_refl _
      · rw [Nat.mul_zero, Nat.add_zero]
        have h1 : (1 : K) ≤ natCast 11 / natCast 10 := by
          rw [le_div_iff h10_pos, one_mul]; exact natCast_le_natCast (by decide : 10 ≤ 11)
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hyn1_pos)
        rw [one_mul] at h2; exact h2
      · rw [Nat.mul_zero, Nat.add_zero]; exact hGood.2.2
    | succ k ih =>
      intro hall
      have ihk := ih (fun j hj => hall j (Nat.lt_trans hj (Nat.lt_succ_self k)))
      rcases ihk with ⟨hpow_k, hy1_k, hy2_k, hstep_k⟩
      have hy0_k : y (n + 6 * k) ≤ uStar lam C := hall k (Nat.lt_succ_self k)
      have hy1_le2d : y (n + 6 * k + 1) ≤ natCast 2 * delta0 lam C :=
        le_trans hy1_k (mul_le_mul h11_10_le2 hGood.2.1 (le_of_lt (div_pos (natCast_pos (by decide : 0 < 11)) h10_pos)) (le_of_lt hyn1_pos))
      have hd := drift_step hα hC hparam hy0_k hy1_le2d hy2_k
      have hidx6 : n + 6 * (k + 1) = (n + 6 * k) + 6 := by omega
      have hidx7 : n + 6 * (k + 1) + 1 = (n + 6 * k) + 7 := by omega
      have hidx8 : n + 6 * (k + 1) + 2 = (n + 6 * k) + 8 := by omega
      have hstep_all : ∀ j : Nat, j < k + 1 → natCast 2 * y (n + 6 * j) < y (n + 6 * (j + 1)) := by
        intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hj) with rfl | hjlt
        · rw [hidx6]; exact hd.1
        · exact hstep_k j hjlt
      -- Bound y (n + 6 * (k + 1) + 1) via prod_le_div_sub_sum:
      have hS_bound : finSum (fun j => (C / lam) * y (n + 6 * (j + 1))) (k + 1) ≤ 1 / natCast 20 := by
        -- Split off the last term j = k:
        change finSum (fun j => (C / lam) * y (n + 6 * (j + 1))) k + (C / lam) * y (n + 6 * (k + 1)) ≤ 1 / natCast 20
        have hlast : (C / lam) * y (n + 6 * (k + 1)) ≤ 1 / natCast 40 := by
          have hlt : y (n + 6 * (k + 1)) < uStar lam C / lam := by
            rw [hidx6]
            exact lt_of_lt_of_le hd.2.1 (div_le_div_of_pos_right hy0_k hlam_pos)
          have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (div_pos hC_pos hlam_pos))
          have hsimp : (C / lam) * (uStar lam C / lam) = 1 / natCast 40 := by
            unfold uStar
            rw [div_div (ne_of_gt (mul_pos h40_pos hC_pos)) (ne_of_gt hlam_pos)]
            rw [div_mul_div (ne_of_gt hlam_pos) (mul_ne_zero (ne_of_gt (mul_pos h40_pos hC_pos)) (ne_of_gt hlam_pos))]
            have hnum : C * (lam * lam) = 1 * (C * (lam * lam)) := (one_mul _).symm
            have hden : lam * (natCast 40 * C * lam) = natCast 40 * (C * (lam * lam)) := by
              rw [mul_assoc (natCast 40) C lam, mul_comm lam (natCast 40 * (C * lam)),
                  mul_assoc (natCast 40) (C * lam) lam, mul_assoc C lam lam]
            rw [hnum, hden, mul_div_mul_right (ne_of_gt h40_pos) (ne_of_gt (mul_pos hC_pos (mul_pos hlam_pos hlam_pos)))]
          rw [hsimp] at h1; exact h1
        have hprev : finSum (fun j => (C / lam) * y (n + 6 * (j + 1))) k ≤ 1 / natCast 40 := by
          cases k with
          | zero =>
            change (0 : K) ≤ 1 / natCast 40
            exact le_of_lt (div_pos zero_lt_one h40_pos)
          | succ r =>
            have hgeom := geom_sum_bound
              (u := fun j => (C / lam) * y (n + 6 * (j + 1))) (U := (C / lam) * uStar lam C) (m := r + 1)
              (fun j => le_of_lt (mul_pos (div_pos hC_pos hlam_pos) (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 _)))
              (fun j hj => by
                have hs := hstep_k (j + 1) hj
                have hm := mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt (div_pos hC_pos hlam_pos))
                rw [← mul_assoc, mul_comm (C / lam) (natCast 2), mul_assoc] at hm
                exact hm)
              (Nat.zero_lt_succ r)
              (mul_le_mul_of_nonneg_left (hall (r + 1) (Nat.lt_succ_self (r + 1))) (le_of_lt (div_pos hC_pos hlam_pos)))
            have h2U : natCast 2 * ((C / lam) * uStar lam C) ≤ 1 / natCast 40 := by
              have heq : (C / lam) * uStar lam C = lam / natCast 40 := by
                unfold uStar
                rw [div_mul_div (ne_of_gt hlam_pos) (ne_of_gt (mul_pos h40_pos hC_pos))]
                have hnum : C * (lam * lam) = lam * (lam * C) := by
                  rw [mul_comm C (lam * lam), mul_assoc]
                have hden : lam * (natCast 40 * C) = natCast 40 * (lam * C) := by
                  rw [mul_comm lam (natCast 40 * C), mul_assoc (natCast 40) C lam, mul_comm C lam]
                rw [hnum, hden, mul_div_mul_right (ne_of_gt h40_pos) (ne_of_gt (mul_pos hlam_pos hC_pos))]
              rw [heq, mul_div_assoc]
              have h2lam : natCast 2 * lam ≤ 1 := by
                have h1 := mul_le_mul_of_nonneg_left hlam_le (le_of_lt (natCast_pos (by decide : 0 < 2)))
                rw [mul_div_assoc, mul_one] at h1
                have h2 : (natCast 2 : K) / natCast 1000000 ≤ 1 := by
                  rw [div_le_iff (natCast_pos (by decide : 0 < 1000000)), one_mul]
                  exact natCast_le_natCast (by decide : 2 ≤ 1000000)
                exact le_trans h1 h2
              exact div_le_div_of_pos_right h2lam h40_pos
            exact le_trans hgeom h2U
        have hsum40 : (1 : K) / natCast 40 + 1 / natCast 40 = 1 / natCast 20 := by
          rw [← add_div]
          have h2 : (1 : K) + 1 = natCast 2 := rfl
          have h40eq : (natCast 40 : K) = natCast 20 * natCast 2 := by rw [← natCast_mul]
          rw [h2, h40eq]
          calc natCast 2 / (natCast 20 * natCast 2) = (1 * natCast 2) / (natCast 20 * natCast 2) := by rw [one_mul]
            _ = 1 / natCast 20 := mul_div_mul_right (ne_of_gt h20_pos) (ne_of_gt (natCast_pos (by decide : 0 < 2)))
        rw [← hsum40]
        exact add_le_add hprev hlast
      have hS_lt1 : finSum (fun j => (C / lam) * y (n + 6 * (j + 1))) (k + 1) < 1 := by
        have h20 : (1 : K) / natCast 20 < 1 := by
          rw [div_lt_iff h20_pos, one_mul]; exact natCast_lt_natCast (by decide : 1 < 20)
        exact lt_of_le_of_lt hS_bound h20
      have hprod := prod_le_div_sub_sum
        (a := fun j => (C / lam) * y (n + 6 * (j + 1)))
        (P := fun j => y (n + 6 * j + 1)) (d := y (n + 1))
        hyn1_pos
        (fun j => le_of_lt (mul_pos (div_pos hC_pos hlam_pos) (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 _)))
        (by rw [Nat.mul_zero, Nat.add_zero]; exact le_refl _)
        (fun j => by
          have hj1 : n + 6 * (j + 1) + 1 = (n + 6 * j + 1) + 6 := by omega
          have hj2 : n + 6 * (j + 1) = (n + 6 * j + 1) + 5 := by omega
          rw [hj1, hj2]
          exact le_of_lt (y_shift6_upper_linear hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n + 6 * j + 1)))
        (k + 1) hS_lt1
      have hden_le : 1 - 1 / natCast 20 ≤ 1 - finSum (fun j => (C / lam) * y (n + 6 * (j + 1))) (k + 1) := by
        have hneg_le : ∀ x z : K, x ≤ z → -z ≤ -x := by
          intro x z hxz
          have h1' := add_le_add_right hxz (-z); rw [add_right_neg] at h1'
          have h2' := add_le_add_left h1' (-x); rw [add_zero, ← add_assoc, add_left_neg, zero_add] at h2'
          exact h2'
        exact add_le_add_left (hneg_le _ _ hS_bound) 1
      have hden20_pos : (0 : K) < 1 - 1 / natCast 20 := by
        rw [sub_pos, div_lt_iff h20_pos, one_mul]; exact natCast_lt_natCast (by decide : 1 < 20)
      have hy1_next : y (n + 6 * (k + 1) + 1) ≤ (natCast 11 / natCast 10) * y (n + 1) := by
        have h1 := le_trans hprod (div_le_div_of_pos_left hyn1_pos hden20_pos hden_le)
        have h2 : y (n + 1) / (1 - 1 / natCast 20) = (1 / (1 - 1 / natCast 20)) * y (n + 1) := by
          rw [div_mul_eq_mul_div, one_mul]
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_of_lt hinv_19_20) (le_of_lt hyn1_pos))
      refine ⟨?_, hy1_next, ?_, hstep_all⟩
      · rw [npow_succ, mul_comm (npow (natCast 2) k) (natCast 2), mul_assoc, hidx6]
        exact le_trans (mul_le_mul_of_nonneg_left hpow_k (le_of_lt (natCast_pos (by decide : 0 < 2)))) (le_of_lt hd.1)
      · rw [hidx8]; exact le_trans (le_of_lt hd.2.2.1) hy2_k
  -- Now use Archimedean property to find M where y (n + 6 * M) > uStar:
  obtain ⟨M, hM⟩ := archimedean_two_pow (uStar lam C / y n)
  have hM_mul : uStar lam C < npow (natCast 2) M * y n := (div_lt_iff hyn_pos).1 hM
  rcases all_le_or_exists_least_gt (f := fun j => y (n + 6 * j)) (B := uStar lam C) M with hall | ⟨m, _, hm_gt, hm_min⟩
  · -- Contradiction: if all j ≤ M satisfy y (n + 6 * j) ≤ uStar, then npow 2 M * y n ≤ y (n + 6 * M) ≤ uStar!
    have hp := (hprefix M (fun j hj => hall j (Nat.le_of_lt hj))).1
    exact False.elim (not_lt_of_le (le_trans hp (hall M (Nat.le_refl M))) hM_mul)
  · have hm_pos : 0 < m := by
      cases m with
      | zero =>
        rw [Nat.mul_zero, Nat.add_zero] at hm_gt
        exact False.elim (not_lt_of_le hGood.1 hm_gt)
      | succ r => exact Nat.zero_lt_succ r
    have hp := hprefix m hm_min
    have hprev_le : y (n + 6 * (m - 1)) ≤ uStar lam C := hm_min (m - 1) (Nat.sub_lt hm_pos (by decide))
    have hidx : n + 6 * m = (n + 6 * (m - 1)) + 6 := by omega
    have hm_lt_div : y (n + 6 * m) < uStar lam C / lam := by
      rw [hidx]
      exact lt_of_lt_of_le (y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi _)
        (div_le_div_of_pos_right hprev_le hlam_pos)
    exact ⟨m, hm_pos, hm_gt, hm_lt_div, hp.2.1⟩

/-- Stage 2 single 6-step crossover lemma. -/
theorem crossover_step {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) {k : Nat}
    (hy1 : ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) (k + 1) ≤
      (α * C * C) * (α * C * C) / (natCast 1000 * C))
    (hy2 : ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) (k + 2) ≤
      (α * C * C) / (natCast 200 * C)) :
    let lam := α * C * C
    let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
    (natCast 9 / natCast 10) / lam * y k < y (k + 6) ∧
    y (k + 8) < (natCast 102 / natCast 100) * ((y k + C * lam) / (y k + C)) * y (k + 2) := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, hlamC2, hlamC, hlam_le, hlam_lt1⟩
  rcases init_facts hα hC hparam with ⟨hi0, hi1, hR0_lo, hR0_hi, _, _⟩
  let lam := α * C * C
  let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  let R := RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  have h10_pos : (0 : K) < natCast 10 := natCast_pos (by decide : 0 < 10)
  have h100_pos : (0 : K) < natCast 100 := natCast_pos (by decide : 0 < 100)
  have h200_pos : (0 : K) < natCast 200 := natCast_pos (by decide : 0 < 200)
  have h1000_pos : (0 : K) < natCast 1000 := natCast_pos (by decide : 0 < 1000)
  have h12_pos : (0 : K) < natCast 12 := natCast_pos (by decide : 0 < 12)
  have hyk_pos : 0 < y k := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 k
  have hyk2_pos : 0 < y (k + 2) := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (k + 2)
  -- C * y (k + 4) ≥ 100 and C * y (k + 5) ≥ 100:
  have hCy4 : natCast 100 ≤ C * y (k + 4) := by
    have hgt : lam / (lam * lam / (natCast 1000 * C)) < y (k + 4) :=
      y_shift3_gt_of_le hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi
        (div_pos (mul_pos hlam_pos hlam_pos) (mul_pos h1000_pos hC_pos)) hy1
    have heq : lam / (lam * lam / (natCast 1000 * C)) = natCast 1000 * C / lam := by
      rw [div_div_eq_mul_div (ne_of_gt (mul_pos hlam_pos hlam_pos)) (ne_of_gt (mul_pos h1000_pos hC_pos))]
      rw [mul_comm lam (natCast 1000 * C), mul_comm lam lam,
          mul_div_mul_right (ne_of_gt hlam_pos) (ne_of_gt hlam_pos)]
    rw [heq] at hgt
    have h1 : natCast 1000 * C < natCast 1000 * C / lam := by
      rw [lt_div_iff hlam_pos]
      have h := mul_lt_mul_of_pos_left hlam_lt1 (mul_pos h1000_pos hC_pos)
      rw [mul_one] at h; exact h
    have h2 : natCast 100 ≤ C * (natCast 1000 * C) := by
      have hm := mul_le_mul hC (mul_le_mul_of_nonneg_left hC (le_of_lt h1000_pos))
        (le_of_lt h12_pos) (le_of_lt (mul_pos h1000_pos h12_pos))
      have hn : (natCast 100 : K) ≤ natCast 12 * (natCast 1000 * natCast 12) := by
        rw [← natCast_mul, ← natCast_mul]
        exact natCast_le_natCast (by decide : 100 ≤ 12 * (1000 * 12))
      exact le_trans hn hm
    exact le_of_lt (lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left (lt_trans h1 hgt) hC_pos))
  have hCy5 : natCast 100 ≤ C * y (k + 5) := by
    have hgt : lam / (lam / (natCast 200 * C)) < y (k + 5) :=
      y_shift3_gt_of_le hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi
        (div_pos hlam_pos (mul_pos h200_pos hC_pos)) hy2
    have heq : lam / (lam / (natCast 200 * C)) = natCast 200 * C := by
      rw [div_div_eq_mul_div (ne_of_gt hlam_pos) (ne_of_gt (mul_pos h200_pos hC_pos))]
      rw [mul_comm lam (natCast 200 * C), mul_div_cancel (ne_of_gt hlam_pos)]
    rw [heq] at hgt
    have h2 : natCast 100 ≤ C * (natCast 200 * C) := by
      have hm := mul_le_mul hC (mul_le_mul_of_nonneg_left hC (le_of_lt h200_pos))
        (le_of_lt h12_pos) (le_of_lt (mul_pos h200_pos h12_pos))
      have hn : (natCast 100 : K) ≤ natCast 12 * (natCast 200 * natCast 12) := by
        rw [← natCast_mul, ← natCast_mul]
        exact natCast_le_natCast (by decide : 100 ≤ 12 * (200 * 12))
      exact le_trans hn hm
    exact le_of_lt (lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hgt hC_pos))
  have hR3 : natCast 99 / natCast 100 < R (k + 3) :=
    R_gt_99_100 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi hCy4
  have hR4 : natCast 99 / natCast 100 < R (k + 4) :=
    R_gt_99_100 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi hCy5
  have h99_pos : (0 : K) < natCast 99 / natCast 100 := div_pos (natCast_pos (by decide : 0 < 99)) h100_pos
  have hR34 : (natCast 99 / natCast 100) * (natCast 99 / natCast 100) < R (k + 3) * R (k + 4) :=
    mul_lt_mul hR3 hR4 h99_pos h99_pos
  constructor
  · -- (9 / 10) / lam * y k < y (k + 6)
    have hsh6 : y (k + 6) = (R (k + 3) * R (k + 4)) / (R k * R (k + 1)) * y k :=
      y_shift6 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k
    change (natCast 9 / natCast 10) / lam * y k < y (k + 6)
    rw [hsh6]
    have hRk01_lt : R k * R (k + 1) < (natCast 201 / natCast 200) * lam := by
      have h1 := (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k).2.2
      have hCy2 : C * y (k + 2) ≤ lam / natCast 200 := by
        have h := mul_le_mul_of_nonneg_left hy2 (le_of_lt hC_pos)
        have heq : C * (lam / (natCast 200 * C)) = lam / natCast 200 := by
          rw [mul_div_assoc, mul_comm C lam,
              mul_div_mul_right (ne_of_gt h200_pos) (ne_of_gt hC_pos)]
        rw [heq] at h; exact h
      have h2 := lt_of_lt_of_le h1 (add_le_add_left hCy2 lam)
      have hsum : lam + lam / natCast 200 = (natCast 201 / natCast 200) * lam := by
        have h201 : (natCast 201 : K) = natCast 200 + 1 := natCast_succ 200
        rw [h201, add_div, div_self (ne_of_gt h200_pos), right_distrib, one_mul, div_mul_eq_mul_div, one_mul]
      rw [hsum] at h2; exact h2
    have hRk01_pos : 0 < R k * R (k + 1) :=
      lt_trans hlam_pos (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k).1
    have hrat : (natCast 9 / natCast 10) / lam < (R (k + 3) * R (k + 4)) / (R k * R (k + 1)) := by
      rw [div_lt_div_iff hlam_pos hRk01_pos]
      have h1 : (natCast 9 / natCast 10) * (R k * R (k + 1)) <
          (natCast 9 / natCast 10) * ((natCast 201 / natCast 200) * lam) :=
        mul_lt_mul_of_pos_left hRk01_lt (div_pos (natCast_pos (by decide : 0 < 9)) h10_pos)
      have h2 : (natCast 9 / natCast 10 : K) * (natCast 201 / natCast 200) <
          (natCast 99 / natCast 100) * (natCast 99 / natCast 100) := by
        rw [div_mul_div (ne_of_gt h10_pos) (ne_of_gt h200_pos),
            div_mul_div (ne_of_gt h100_pos) (ne_of_gt h100_pos)]
        rw [div_lt_div_iff (mul_pos h10_pos h200_pos) (mul_pos h100_pos h100_pos)]
        rw [← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
        exact natCast_lt_natCast (by decide : 9 * 201 * (100 * 100) < 99 * 99 * (10 * 200))
      rw [← mul_assoc (natCast 9 / natCast 10) (natCast 201 / natCast 200) lam] at h1
      have h3 : (natCast 9 / natCast 10) * (natCast 201 / natCast 200) * lam <
          (R (k + 3) * R (k + 4)) * lam :=
        mul_lt_mul_of_pos_right (lt_trans h2 hR34) hlam_pos
      exact lt_trans h1 h3
    exact mul_lt_mul_of_pos_right hrat hyk_pos
  · -- y (k + 8) < (102 / 100) * ((y k + C * lam) / (y k + C)) * y (k + 2)
    have hsh8 : y (k + 8) = (R (k + 5) * R (k + 6)) / (R (k + 2) * R (k + 3)) * y (k + 2) :=
      y_shift6 hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 2)
    change y (k + 8) < (natCast 102 / natCast 100) * ((y k + C * lam) / (y k + C)) * y (k + 2)
    rw [hsh8]
    have hR56_lt : R (k + 5) * R (k + 6) < (natCast 1001 / natCast 1000) * lam := by
      have h1 := (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 5)).2.2
      have hy7_lt : y (k + 7) < y (k + 1) / lam :=
        y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (k + 1)
      have hCy7 : C * y (k + 7) ≤ lam / natCast 1000 := by
        have hle := le_trans (le_of_lt hy7_lt) (div_le_div_of_pos_right hy1 hlam_pos)
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hC_pos)
        have hsimp : C * ((lam * lam / (natCast 1000 * C)) / lam) = lam / natCast 1000 := by
          rw [div_div (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt hlam_pos)]
          rw [mul_div_mul_right (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt hlam_pos)]
          rw [mul_div_assoc, mul_comm C lam,
              mul_div_mul_right (ne_of_gt h1000_pos) (ne_of_gt hC_pos)]
        rw [hsimp] at hmul; exact hmul
      have h2 := lt_of_lt_of_le h1 (add_le_add_left hCy7 lam)
      have hsum : lam + lam / natCast 1000 = (natCast 1001 / natCast 1000) * lam := by
        have h1001 : (natCast 1001 : K) = natCast 1000 + 1 := natCast_succ 1000
        rw [h1001, add_div, div_self (ne_of_gt h1000_pos), right_distrib, one_mul, div_mul_eq_mul_div, one_mul]
      rw [hsum] at h2; exact h2
    have hR2_magic : lam * (y k + C) / (y k + C * lam) < R (k + 2) :=
      R_magic_lower hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi k
    have hnum_m_pos : 0 < lam * (y k + C) / (y k + C * lam) :=
      div_pos (mul_pos hlam_pos (add_pos hyk_pos hC_pos)) (add_pos hyk_pos (mul_pos hC_pos hlam_pos))
    have hR23_gt : (lam * (y k + C) / (y k + C * lam)) * (natCast 99 / natCast 100) < R (k + 2) * R (k + 3) :=
      mul_lt_mul hR2_magic hR3 hnum_m_pos h99_pos
    have hR23_pos : 0 < R (k + 2) * R (k + 3) := lt_trans (mul_pos hnum_m_pos h99_pos) hR23_gt
    have hrat : (R (k + 5) * R (k + 6)) / (R (k + 2) * R (k + 3)) <
        (natCast 102 / natCast 100) * ((y k + C * lam) / (y k + C)) := by
      have hden_pos1 : 0 < y k + C := add_pos hyk_pos hC_pos
      have hden_pos2 : 0 < y k + C * lam := add_pos hyk_pos (mul_pos hC_pos hlam_pos)
      rw [div_lt_iff hR23_pos]
      have h1001_lt : (natCast 1001 / natCast 1000 : K) < (natCast 102 / natCast 100) * (natCast 99 / natCast 100) := by
        rw [div_mul_div (ne_of_gt h100_pos) (ne_of_gt h100_pos)]
        rw [div_lt_div_iff h1000_pos (mul_pos h100_pos h100_pos)]
        rw [← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
        exact natCast_lt_natCast (by decide : 1001 * (100 * 100) < 102 * 99 * 1000)
      have hRHS_eq : ((natCast 102 / natCast 100) * ((y k + C * lam) / (y k + C))) *
          ((lam * (y k + C) / (y k + C * lam)) * (natCast 99 / natCast 100)) =
          ((natCast 102 / natCast 100) * (natCast 99 / natCast 100)) * lam := by
        have hcancel : ((y k + C * lam) / (y k + C)) * (lam * (y k + C) / (y k + C * lam)) = lam := by
          rw [div_mul_div (ne_of_gt hden_pos1) (ne_of_gt hden_pos2)]
          have htop : (y k + C * lam) * (lam * (y k + C)) = lam * ((y k + C) * (y k + C * lam)) := by
            rw [mul_comm (y k + C * lam), mul_assoc lam (y k + C)]
          rw [htop, mul_div_cancel (mul_ne_zero (ne_of_gt hden_pos1) (ne_of_gt hden_pos2))]
        rw [mul_assoc (natCast 102 / natCast 100), ← mul_assoc ((y k + C * lam) / (y k + C)),
            hcancel, mul_comm lam (natCast 99 / natCast 100), ← mul_assoc]
      have hlt1 := lt_trans hR56_lt (mul_lt_mul_of_pos_right h1001_lt hlam_pos)
      rw [← hRHS_eq] at hlt1
      have hposL : 0 < (natCast 102 / natCast 100) * ((y k + C * lam) / (y k + C)) :=
        mul_pos (div_pos (natCast_pos (by decide : 0 < 102)) h100_pos) (div_pos hden_pos2 hden_pos1)
      exact lt_trans hlt1 (mul_lt_mul_of_pos_left hR23_gt hposL)
    exact mul_lt_mul_of_pos_right hrat hyk2_pos

/-- Telescoping step helper for Stage 2:
    if `b ≤ A * (S / C + 1 / u)` and `b' < r * ((u + C * lam) / (u + C)) * b`
    and `u' < u / lam`, then
    `b' < (r * A) * ((S + 1) / C + 1 / u')`. -/
theorem telescope_step {C lam u u' b b' A S r : K}
    (hC : 0 < C) (hlam : 0 < lam) (hlam1 : lam < 1)
    (hu : 0 < u) (hu' : 0 < u') (hA : 0 < A) (hS : 0 ≤ S) (hr : 0 < r)
    (hb : b ≤ A * (S / C + 1 / u))
    (hstep_b : b' < r * ((u + C * lam) / (u + C)) * b)
    (hstep_u : u' < u / lam) :
    b' < (r * A) * ((S + 1) / C + 1 / u') := by
  have huC : 0 < u + C := add_pos hu hC
  have hfrac_lt1 : (u + C * lam) / (u + C) < 1 := by
    rw [div_lt_iff huC, one_mul]
    have h := mul_lt_mul_of_pos_left hlam1 hC
    rw [mul_one] at h
    exact add_lt_add_left h u
  have hterm1 : ((u + C * lam) / (u + C)) * (S / C) ≤ S / C := by
    have hSC_nn : 0 ≤ S / C := by
      have h0 := div_le_div_of_pos_right hS hC
      have hz : (0 : K) / C = 0 := by rw [div_def, zero_mul]
      rw [hz] at h0; exact h0
    have h := mul_le_mul_of_nonneg_right (le_of_lt hfrac_lt1) hSC_nn
    rw [one_mul] at h; exact h
  have hterm2 : ((u + C * lam) / (u + C)) * (1 / u) < 1 / C + 1 / u' := by
    have heq : ((u + C * lam) / (u + C)) * (1 / u) =
        1 / (u + C) + (C * lam) / (u * (u + C)) := by
      rw [div_mul_div (ne_of_gt huC) (ne_of_gt hu), mul_one, add_div]
      congr 1
      · rw [mul_comm (u + C) u]
        calc u / (u * (u + C)) = (1 * u) / ((u + C) * u) := by rw [one_mul, mul_comm u (u + C)]
          _ = 1 / (u + C) := mul_div_mul_right (ne_of_gt huC) (ne_of_gt hu)
      · rw [mul_comm (u + C) u]
    rw [heq]
    have hC_lt : C < u + C := by
      have h := add_lt_add_right hu C; rw [zero_add] at h; exact h
    have h1 : 1 / (u + C) < 1 / C := div_lt_div_of_pos_left zero_lt_one hC hC_lt
    have h2 : (C * lam) / (u * (u + C)) < lam / u := by
      have h1' : (C * lam) / (u * (u + C)) < (C * lam) / (u * C) :=
        div_lt_div_of_pos_left (mul_pos hC hlam) (mul_pos hu hC) (mul_lt_mul_of_pos_left hC_lt hu)
      have h2' : (C * lam) / (u * C) = lam / u := by
        rw [mul_comm C lam, mul_div_mul_right (ne_of_gt hu) (ne_of_gt hC)]
      rw [h2'] at h1'; exact h1'
    have h3 : lam / u < 1 / u' := by
      rw [div_lt_div_iff hu hu', one_mul, mul_comm lam u']
      exact (lt_div_iff hlam).1 hstep_u
    exact add_lt_add h1 (lt_trans h2 h3)
  have hcomb : ((u + C * lam) / (u + C)) * (S / C + 1 / u) < (S + 1) / C + 1 / u' := by
    rw [left_distrib, add_div S 1 C, add_assoc]
    exact lt_of_le_of_lt (add_le_add_right hterm1 _) (add_lt_add_left hterm2 (S / C))
  have h1 := lt_of_lt_of_le hstep_b
    (mul_le_mul_of_nonneg_left hb (le_of_lt (mul_pos hr (div_pos (add_pos hu (mul_pos hC hlam)) huC))))
  have h2 : r * ((u + C * lam) / (u + C)) * (A * (S / C + 1 / u)) =
      (r * A) * (((u + C * lam) / (u + C)) * (S / C + 1 / u)) := by
    have hp : ∀ w x y z : K, w * x * (y * z) = (w * y) * (x * z) := by
      intro w x y z
      rw [mul_assoc w x (y * z), ← mul_assoc x y z, mul_comm x y, mul_assoc y x z, ← mul_assoc w y (x * z)]
    exact hp _ _ _ _
  rw [h2] at h1
  exact lt_trans h1 (mul_lt_mul_of_pos_left hcomb (mul_pos hr hA))

/-- Stage 2 (4-block crossover): from the end of Stage 1 (`n1`), 4 blocks (24 steps)
    plus a shift by +1 bring us to `n1 + 25` satisfying `Good` with `y (n1 + 26) < (1/2) * delta`. -/
theorem stage2_crossover {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) {n1 : Nat} {delta : K}
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ delta0 (α * C * C) C)
    (hu0_gt : uStar (α * C * C) C < ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) n1)
    (ha0_le : ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) (n1 + 1) ≤ (natCast 11 / natCast 10) * delta) :
    let lam := α * C * C
    let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
    Good lam C (n1 + 25) ∧ y (n1 + 26) < (1 / natCast 2) * delta := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, hlamC2, hlamC, hlam_le, hlam_lt1⟩
  rcases init_facts hα hC hparam with ⟨hi0, hi1, hR0_lo, hR0_hi, _, h2d0⟩
  let lam := α * C * C
  let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  let R := RSeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
  have h10_pos : (0 : K) < natCast 10 := natCast_pos (by decide : 0 < 10)
  have h40_pos : (0 : K) < natCast 40 := natCast_pos (by decide : 0 < 40)
  have h100_pos : (0 : K) < natCast 100 := natCast_pos (by decide : 0 < 100)
  have h200_pos : (0 : K) < natCast 200 := natCast_pos (by decide : 0 < 200)
  have h1000_pos : (0 : K) < natCast 1000 := natCast_pos (by decide : 0 < 1000)
  have h102_pos : (0 : K) < natCast 102 / natCast 100 := div_pos (natCast_pos (by decide : 0 < 102)) h100_pos
  have h11_pos : (0 : K) < natCast 11 / natCast 10 := div_pos (natCast_pos (by decide : 0 < 11)) h10_pos
  have h11_le2 : (natCast 11 / natCast 10 : K) ≤ natCast 2 := by
    rw [div_le_iff h10_pos, ← natCast_mul]; exact natCast_le_natCast (by decide : 11 ≤ 2 * 10)
  -- Upper bounds on a_j = y (n1 + 6 * j + 1) for j = 0, 1, 2, 3, 4:
  have ha0_d : y (n1 + 1) ≤ npow lam 6 / (natCast 1000 * C) :=
    le_trans ha0_le (le_trans (mul_le_mul h11_le2 hdelta_le (le_of_lt h11_pos) (le_of_lt hdelta_pos)) h2d0)
  have hdiv_lam_pow : ∀ p : Nat, (npow lam (p + 1) / (natCast 1000 * C)) / lam = npow lam p / (natCast 1000 * C) := by
    intro p
    rw [npow_succ, div_div (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt hlam_pos)]
    exact mul_div_mul_right (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt hlam_pos)
  have ha1_d : y (n1 + 7) ≤ npow lam 5 / (natCast 1000 * C) := by
    have h := y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 1)
    have h1 := le_trans (le_of_lt h) (div_le_div_of_pos_right ha0_d hlam_pos)
    rw [hdiv_lam_pow 5] at h1; exact h1
  have ha2_d : y (n1 + 13) ≤ npow lam 4 / (natCast 1000 * C) := by
    have h := y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 7)
    have h1 := le_trans (le_of_lt h) (div_le_div_of_pos_right ha1_d hlam_pos)
    rw [hdiv_lam_pow 4] at h1; exact h1
  have ha3_d : y (n1 + 19) ≤ npow lam 3 / (natCast 1000 * C) := by
    have h := y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 13)
    have h1 := le_trans (le_of_lt h) (div_le_div_of_pos_right ha2_d hlam_pos)
    rw [hdiv_lam_pow 3] at h1; exact h1
  have ha4_d : y (n1 + 25) ≤ npow lam 2 / (natCast 1000 * C) := by
    have h := y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 19)
    have h1 := le_trans (le_of_lt h) (div_le_div_of_pos_right ha3_d hlam_pos)
    rw [hdiv_lam_pow 2] at h1; exact h1
  have hpow_le2 : ∀ p : Nat, 2 ≤ p → npow lam p / (natCast 1000 * C) ≤ lam * lam / (natCast 1000 * C) := by
    intro p hp
    have h2 : npow lam 2 = lam * lam := by change 1 * lam * lam = lam * lam; rw [one_mul]
    rw [← h2]
    exact div_le_div_of_pos_right (npow_le_of_le_one (le_of_lt hlam_pos) (le_of_lt hlam_lt1) hp) (mul_pos h1000_pos hC_pos)
  have ha0_c : y (n1 + 1) ≤ lam * lam / (natCast 1000 * C) := le_trans ha0_d (hpow_le2 6 (by decide))
  have ha1_c : y (n1 + 7) ≤ lam * lam / (natCast 1000 * C) := le_trans ha1_d (hpow_le2 5 (by decide))
  have ha2_c : y (n1 + 13) ≤ lam * lam / (natCast 1000 * C) := le_trans ha2_d (hpow_le2 4 (by decide))
  have ha3_c : y (n1 + 19) ≤ lam * lam / (natCast 1000 * C) := le_trans ha3_d (hpow_le2 3 (by decide))
  -- Initial bound on b_0 = y (n1 + 2):
  have hb0_rel : y (n1 + 2) ≤ ((natCast 11 / natCast 10) * delta) * (0 / C + 1 / y n1) := by
    have hy0_pos : 0 < y n1 := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 n1
    have hy1_pos : 0 < y (n1 + 1) := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 1)
    have hRn1_lt1 : R n1 < 1 := (R_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi n1).2
    have hmul_eq : y (n1 + 2) * y n1 = R n1 * y (n1 + 1) := by
      unfold R RSeq; exact (div_mul_cancel (ne_of_gt hy1_pos)).symm
    have hlt : y (n1 + 2) * y n1 < y (n1 + 1) := by
      rw [hmul_eq]
      have h := mul_lt_mul_of_pos_right hRn1_lt1 hy1_pos
      rw [one_mul] at h; exact h
    have hle1 : y (n1 + 2) ≤ y (n1 + 1) / y n1 := le_of_lt ((lt_div_iff hy0_pos).2 hlt)
    have hle2 : y (n1 + 1) / y n1 ≤ ((natCast 11 / natCast 10) * delta) / y n1 :=
      div_le_div_of_pos_right ha0_le hy0_pos
    have h0C : (0 : K) / C + 1 / y n1 = 1 / y n1 := by
      have hz : (0 : K) / C = 0 := by rw [div_def, zero_mul]
      rw [hz, zero_add]
    rw [h0C, mul_div_assoc, mul_one]
    exact le_trans hle1 hle2
  have hb0_tiny : y (n1 + 2) ≤ lam / (natCast 400 * C) := by
    have hy0_pos : 0 < y n1 := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 n1
    have hy1_pos : 0 < y (n1 + 1) := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 1)
    have hRn1_lt1 : R n1 < 1 := (R_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi n1).2
    have hmul_eq : y (n1 + 2) * y n1 = R n1 * y (n1 + 1) := by
      unfold R RSeq; exact (div_mul_cancel (ne_of_gt hy1_pos)).symm
    have hlt : y (n1 + 2) * y n1 < y (n1 + 1) := by
      rw [hmul_eq]; have h := mul_lt_mul_of_pos_right hRn1_lt1 hy1_pos; rw [one_mul] at h; exact h
    have hle1 : y (n1 + 2) ≤ (npow lam 6 / (natCast 1000 * C)) / uStar lam C := by
      have h1 : y (n1 + 2) < y (n1 + 1) / y n1 := (lt_div_iff hy0_pos).2 hlt
      have h2 : y (n1 + 1) / y n1 ≤ (npow lam 6 / (natCast 1000 * C)) / y n1 :=
        div_le_div_of_pos_right ha0_d hy0_pos
      have h3 : (npow lam 6 / (natCast 1000 * C)) / y n1 ≤ (npow lam 6 / (natCast 1000 * C)) / uStar lam C :=
        div_le_div_of_pos_left (div_pos (npow_pos hlam_pos 6) (mul_pos h1000_pos hC_pos))
          (div_pos (mul_pos hlam_pos hlam_pos) (mul_pos h40_pos hC_pos)) (le_of_lt hu0_gt)
      exact le_trans (le_of_lt h1) (le_trans h2 h3)
    have hsimp : (npow lam 6 / (natCast 1000 * C)) / uStar lam C = npow lam 4 / natCast 25 := by
      unfold uStar
      rw [div_div_eq_mul_div (ne_of_gt (mul_pos hlam_pos hlam_pos)) (ne_of_gt (mul_pos h40_pos hC_pos))]
      rw [div_mul_eq_mul_div, div_div (ne_of_gt (mul_pos h1000_pos hC_pos)) (ne_of_gt (mul_pos hlam_pos hlam_pos))]
      have h6 : npow lam 6 = npow lam 4 * (lam * lam) := by
        have h := npow_add lam 4 2
        have h2 : npow lam 2 = lam * lam := by change 1 * lam * lam = lam * lam; rw [one_mul]
        rw [h2] at h; exact h
      have h1000 : (natCast 1000 : K) * C = natCast 25 * (natCast 40 * C) := by
        rw [← mul_assoc, ← natCast_mul]
      rw [h6, h1000]
      have hnum : (npow lam 4 * (lam * lam)) * (natCast 40 * C) =
          npow lam 4 * ((natCast 40 * C) * (lam * lam)) := by
        rw [mul_assoc, mul_comm (lam * lam) (natCast 40 * C)]
      have hden : (natCast 25 * (natCast 40 * C)) * (lam * lam) =
          natCast 25 * ((natCast 40 * C) * (lam * lam)) := by rw [mul_assoc]
      rw [hnum, hden]
      exact mul_div_mul_right (ne_of_gt (natCast_pos (by decide : 0 < 25)))
        (ne_of_gt (mul_pos (mul_pos h40_pos hC_pos) (mul_pos hlam_pos hlam_pos)))
    rw [hsimp] at hle1
    have hle2 : npow lam 4 / natCast 25 ≤ lam / (natCast 400 * C) := by
      rw [div_le_div_iff (natCast_pos (by decide : 0 < 25)) (mul_pos (natCast_pos (by decide : 0 < 400)) hC_pos)]
      have h4 : npow lam 4 = lam * (npow lam 2 * lam) := by
        have h := npow_add lam 1 3
        have h3 : npow lam 3 = npow lam 2 * lam := rfl
        have h1' : npow lam 1 = lam := by change 1 * lam = lam; rw [one_mul]
        rw [h1', h3] at h; exact h
      rw [h4, mul_assoc lam (npow lam 2 * lam)]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hlam_pos)
      have h2le1 : npow lam 2 ≤ 1 := npow_le_of_le_one (le_of_lt hlam_pos) (le_of_lt hlam_lt1) (by decide : 0 ≤ 2)
      have h1 : (npow lam 2 * lam) * (natCast 400 * C) ≤ natCast 400 * (lam * C) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le1 (le_of_lt hlam_pos))
          (le_of_lt (mul_pos (natCast_pos (by decide : 0 < 400)) hC_pos))
        rw [one_mul, mul_comm lam (natCast 400 * C), mul_assoc (natCast 400) C lam, mul_comm C lam] at h
        exact h
      have h2 : natCast 400 * (lam * C) ≤ natCast 25 := by
        have h := mul_le_mul_of_nonneg_left hlamC (le_of_lt (natCast_pos (by decide : 0 < 400)))
        rw [mul_div_assoc, mul_one] at h
        have h3 : (natCast 400 : K) / natCast 120000 ≤ natCast 25 := by
          rw [div_le_iff (natCast_pos (by decide : 0 < 120000)), ← natCast_mul]
          exact natCast_le_natCast (by decide : 400 ≤ 25 * 120000)
        exact le_trans h h3
      exact le_trans h1 h2
    exact le_trans hle1 hle2
  have hfrac_lt1 : ∀ k : Nat, (y k + C * lam) / (y k + C) < 1 := by
    intro k
    have hyk := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 k
    rw [div_lt_iff (add_pos hyk hC_pos), one_mul]
    have h := mul_lt_mul_of_pos_left hlam_lt1 hC_pos; rw [mul_one] at h
    exact add_lt_add_left h (y k)
  have h400_le_200 : lam / (natCast 400 * C) ≤ lam / (natCast 200 * C) :=
    div_le_div_of_pos_left hlam_pos (mul_pos h200_pos hC_pos)
      (mul_le_mul_of_nonneg_right (natCast_le_natCast (by decide : 200 ≤ 400)) (le_of_lt hC_pos))
  have h2eq400 : natCast 2 * (lam / (natCast 400 * C)) = lam / (natCast 200 * C) := by
    have h400 : (natCast 400 : K) * C = (natCast 200 * C) * natCast 2 := by
      have h1 : (natCast 400 : K) = natCast 200 * natCast 2 := by rw [← natCast_mul]
      rw [h1, mul_assoc (natCast 200) (natCast 2) C, mul_comm (natCast 2) C, ← mul_assoc]
    rw [h400, mul_div_assoc, mul_comm (natCast 2) lam]
    exact mul_div_mul_right (ne_of_gt (mul_pos h200_pos hC_pos)) (ne_of_gt (natCast_pos (by decide : 0 < 2)))
  -- Apply crossover_step 4 times (j = 0, 1, 2, 3):
  have hb0_c : y (n1 + 2) ≤ lam / (natCast 200 * C) := le_trans hb0_tiny h400_le_200
  have hc0 := crossover_step hα hC hparam ha0_c hb0_c
  have hb1_tiny : y (n1 + 8) ≤ (natCast 102 / natCast 100) * (lam / (natCast 400 * C)) := by
    have ha := mul_le_mul_of_nonneg_left (le_of_lt (hfrac_lt1 n1)) (le_of_lt h102_pos)
    rw [mul_one] at ha
    have h1 := mul_le_mul ha hb0_tiny
      (le_of_lt (mul_pos h102_pos (div_pos (add_pos (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 n1) (mul_pos hC_pos hlam_pos)) (add_pos (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 n1) hC_pos))))
      (le_of_lt (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 2)))
    exact le_trans (le_of_lt hc0.2) h1
  have hb1_c : y (n1 + 8) ≤ lam / (natCast 200 * C) := by
    have h102_le2 : (natCast 102 / natCast 100 : K) ≤ natCast 2 := by
      rw [div_le_iff h100_pos, ← natCast_mul]; exact natCast_le_natCast (by decide : 102 ≤ 2 * 100)
    rw [← h2eq400]
    exact le_trans hb1_tiny (mul_le_mul_of_nonneg_right h102_le2 (le_of_lt (div_pos hlam_pos (mul_pos (natCast_pos (by decide : 0 < 400)) hC_pos))))
  have hc1 := crossover_step hα hC hparam (k := n1 + 6) ha1_c hb1_c
  have hb2_tiny : y (n1 + 14) ≤ (natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (lam / (natCast 400 * C))) := by
    have ha := mul_le_mul_of_nonneg_left (le_of_lt (hfrac_lt1 (n1 + 6))) (le_of_lt h102_pos)
    rw [mul_one] at ha
    have h1 := mul_le_mul ha hb1_tiny
      (le_of_lt (mul_pos h102_pos (div_pos (add_pos (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 6)) (mul_pos hC_pos hlam_pos)) (add_pos (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 6)) hC_pos))))
      (le_of_lt (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 8)))
    exact le_trans (le_of_lt hc1.2) h1
  have hb2_c : y (n1 + 14) ≤ lam / (natCast 200 * C) := by
    have h102_2 : (natCast 102 / natCast 100 : K) * (natCast 102 / natCast 100) ≤ natCast 2 := by
      rw [div_mul_div (ne_of_gt h100_pos) (ne_of_gt h100_pos), div_le_iff (mul_pos h100_pos h100_pos)]
      rw [← natCast_mul, ← natCast_mul, ← natCast_mul]
      exact natCast_le_natCast (by decide : 102 * 102 ≤ 2 * (100 * 100))
    rw [← h2eq400]
    rw [← mul_assoc] at hb2_tiny
    exact le_trans hb2_tiny (mul_le_mul_of_nonneg_right h102_2 (le_of_lt (div_pos hlam_pos (mul_pos (natCast_pos (by decide : 0 < 400)) hC_pos))))
  have hc2 := crossover_step hα hC hparam (k := n1 + 12) ha2_c hb2_c
  have hb3_tiny : y (n1 + 20) ≤ (natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (lam / (natCast 400 * C)))) := by
    have ha := mul_le_mul_of_nonneg_left (le_of_lt (hfrac_lt1 (n1 + 12))) (le_of_lt h102_pos)
    rw [mul_one] at ha
    have h1 := mul_le_mul ha hb2_tiny
      (le_of_lt (mul_pos h102_pos (div_pos (add_pos (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 12)) (mul_pos hC_pos hlam_pos)) (add_pos (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 12)) hC_pos))))
      (le_of_lt (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 14)))
    exact le_trans (le_of_lt hc2.2) h1
  have hb3_c : y (n1 + 20) ≤ lam / (natCast 200 * C) := by
    have h102_3 : (natCast 102 / natCast 100 : K) * ((natCast 102 / natCast 100) * (natCast 102 / natCast 100)) ≤ natCast 2 := by
      rw [div_mul_div (ne_of_gt h100_pos) (ne_of_gt h100_pos),
          div_mul_div (ne_of_gt h100_pos) (ne_of_gt (mul_pos h100_pos h100_pos)),
          div_le_iff (mul_pos h100_pos (mul_pos h100_pos h100_pos))]
      rw [← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
      exact natCast_le_natCast (by decide : 102 * (102 * 102) ≤ 2 * (100 * (100 * 100)))
    rw [← h2eq400]
    have hassoc : (natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (lam / (natCast 400 * C)))) =
        ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 102 / natCast 100))) * (lam / (natCast 400 * C)) := by
      have ha : ∀ a b : K, a * (a * (a * b)) = (a * (a * a)) * b := by
        intro a b; rw [mul_assoc a (a * a) b, mul_assoc a a b]
      exact ha _ _
    rw [hassoc] at hb3_tiny
    exact le_trans hb3_tiny (mul_le_mul_of_nonneg_right h102_3 (le_of_lt (div_pos hlam_pos (mul_pos (natCast_pos (by decide : 0 < 400)) hC_pos))))
  have hc3 := crossover_step hα hC hparam (k := n1 + 18) ha3_c hb3_c
  -- Lower bound on u_4 = y (n1 + 24):
  have hu4_gt : (1 / natCast 100) / (lam * lam * C) < y (n1 + 24) := by
    have hq_pos : (0 : K) < (natCast 9 / natCast 10) / lam :=
      div_pos (div_pos (natCast_pos (by decide : 0 < 9)) h10_pos) hlam_pos
    have h1 : ((natCast 9 / natCast 10) / lam) * uStar lam C < y (n1 + 6) :=
      lt_trans (mul_lt_mul_of_pos_left hu0_gt hq_pos) hc0.1
    have h2 : ((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * uStar lam C) < y (n1 + 12) :=
      lt_trans (mul_lt_mul_of_pos_left h1 hq_pos) hc1.1
    have h3 : ((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * uStar lam C)) < y (n1 + 18) :=
      lt_trans (mul_lt_mul_of_pos_left h2 hq_pos) hc2.1
    have h4 : ((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * uStar lam C))) < y (n1 + 24) :=
      lt_trans (mul_lt_mul_of_pos_left h3 hq_pos) hc3.1
    have h94 : (1 / natCast 100 : K) <
        ((natCast 9 / natCast 10) * ((natCast 9 / natCast 10) * ((natCast 9 / natCast 10) * (natCast 9 / natCast 10)))) / natCast 40 := by
      have h10ne := ne_of_gt h10_pos
      rw [div_mul_div h10ne h10ne, div_mul_div h10ne (mul_ne_zero h10ne h10ne),
          div_mul_div h10ne (mul_ne_zero h10ne (mul_ne_zero h10ne h10ne))]
      rw [div_div (mul_ne_zero h10ne (mul_ne_zero h10ne (mul_ne_zero h10ne h10ne))) (ne_of_gt h40_pos)]
      rw [div_lt_div_iff h100_pos (mul_pos (mul_pos h10_pos (mul_pos h10_pos (mul_pos h10_pos h10_pos))) h40_pos)]
      rw [one_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
      exact natCast_lt_natCast (by decide : 10 * (10 * (10 * 10)) * 40 < 9 * (9 * (9 * 9)) * 100)
    have hLHS_eq : ((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * (((natCast 9 / natCast 10) / lam) * uStar lam C))) =
        (((natCast 9 / natCast 10) * ((natCast 9 / natCast 10) * ((natCast 9 / natCast 10) * (natCast 9 / natCast 10)))) / natCast 40) / (lam * lam * C) := by
      unfold uStar
      have hlne := ne_of_gt hlam_pos
      have h40Cne := ne_of_gt (mul_pos h40_pos hC_pos)
      have h40ne := ne_of_gt h40_pos
      have hCne := ne_of_gt hC_pos
      let a : K := natCast 9 / natCast 10
      change (a / lam) * ((a / lam) * ((a / lam) * ((a / lam) * (lam * lam / (natCast 40 * C))))) =
        (a * (a * (a * a)) / natCast 40) / (lam * lam * C)
      rw [div_mul_div hlne h40Cne, div_mul_div hlne (mul_ne_zero hlne h40Cne),
          div_mul_div hlne (mul_ne_zero hlne (mul_ne_zero hlne h40Cne)),
          div_mul_div hlne (mul_ne_zero hlne (mul_ne_zero hlne (mul_ne_zero hlne h40Cne)))]
      rw [div_div h40ne (mul_ne_zero (mul_ne_zero hlne hlne) hCne)]
      have hnum : a * (a * (a * (a * (lam * lam)))) = (a * (a * (a * a))) * (lam * lam) := by
        have ha : ∀ x b : K, x * (x * (x * (x * b))) = (x * (x * (x * x))) * b := by
          intro x b; rw [mul_assoc x (x * (x * x)) b, mul_assoc x (x * x) b, mul_assoc x x b]
        exact ha a (lam * lam)
      have hden : lam * (lam * (lam * (lam * (natCast 40 * C)))) =
          (natCast 40 * (lam * lam * C)) * (lam * lam) := by
        have hperm : ∀ x y z : K, x * (x * (x * (x * (y * z)))) = (y * (x * x * z)) * (x * x) := by
          intro x y z
          rw [mul_assoc y (x * x * z) (x * x), mul_assoc (x * x) z (x * x),
              mul_comm z (x * x), ← mul_assoc (x * x) (x * x) z,
              mul_comm y ((x * x * (x * x)) * z), mul_assoc (x * x * (x * x)) z y,
              mul_comm z y, mul_assoc (x * x) (x * x) (y * z),
              mul_assoc x x (x * x * (y * z)), mul_assoc x x (y * z)]
        exact hperm lam (natCast 40) C
      rw [hnum, hden, mul_div_mul_right (ne_of_gt (mul_pos h40_pos (mul_pos (mul_pos hlam_pos hlam_pos) hC_pos))) (mul_ne_zero hlne hlne)]
    rw [hLHS_eq] at h4
    exact lt_trans (div_lt_div_of_pos_right h94 (mul_pos (mul_pos hlam_pos hlam_pos) hC_pos)) h4
  -- Apply telescope_step 4 times to bound b_4 = y (n1 + 26):
  have ht1 := telescope_step hC_pos hlam_pos hlam_lt1
    (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 n1) (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 6))
    (mul_pos h11_pos hdelta_pos) (le_refl 0) h102_pos hb0_rel hc0.2
    (y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi n1)
  rw [zero_add] at ht1
  have ht2 := telescope_step hC_pos hlam_pos hlam_lt1
    (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 6)) (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 12))
    (mul_pos h102_pos (mul_pos h11_pos hdelta_pos)) (le_of_lt zero_lt_one) h102_pos (le_of_lt ht1) hc1.2
    (y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 6))
  have ht3 := telescope_step hC_pos hlam_pos hlam_lt1
    (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 12)) (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 18))
    (mul_pos h102_pos (mul_pos h102_pos (mul_pos h11_pos hdelta_pos)))
    (le_of_lt (add_pos zero_lt_one zero_lt_one)) h102_pos (le_of_lt ht2) hc2.2
    (y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 12))
  have ht4 := telescope_step hC_pos hlam_pos hlam_lt1
    (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 18)) (ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 24))
    (mul_pos h102_pos (mul_pos h102_pos (mul_pos h102_pos (mul_pos h11_pos hdelta_pos))))
    (le_of_lt (add_pos (add_pos zero_lt_one zero_lt_one) zero_lt_one)) h102_pos (le_of_lt ht3) hc3.2
    (y_shift6_upper_div_lam hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 18))
  -- Bound 1 / y (n1 + 24) < 100 * (lam * lam * C) < 1 / 1000:
  have hinv_u4 : 1 / y (n1 + 24) < natCast 100 * (lam * lam * C) := by
    have h1 := div_lt_div_of_pos_left zero_lt_one
      (div_pos (div_pos zero_lt_one h100_pos) (mul_pos (mul_pos hlam_pos hlam_pos) hC_pos)) hu4_gt
    have heq : 1 / ((1 / natCast 100) / (lam * lam * C)) = natCast 100 * (lam * lam * C) := by
      rw [div_div_eq_mul_div (ne_of_gt (div_pos zero_lt_one h100_pos)) (ne_of_gt (mul_pos (mul_pos hlam_pos hlam_pos) hC_pos))]
      rw [one_mul, div_div_eq_mul_div (ne_of_gt zero_lt_one) (ne_of_gt h100_pos), div_one, mul_comm]
    rw [heq] at h1; exact h1
  have hinv_u4_le : 1 / y (n1 + 24) < 1 / natCast 1000 := by
    have h1 : natCast 100 * (lam * lam * C) ≤ natCast 100 * (lam * C) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hlam_lt1) (le_of_lt hlam_pos)) (le_of_lt hC_pos)
      rw [mul_one] at h
      exact mul_le_mul_of_nonneg_left h (le_of_lt h100_pos)
    have h2 : natCast 100 * (lam * C) ≤ natCast 100 / natCast 120000 := by
      have h := mul_le_mul_of_nonneg_left hlamC (le_of_lt h100_pos)
      rw [mul_div_assoc, mul_one] at h; exact h
    have h3 : (natCast 100 : K) / natCast 120000 < 1 / natCast 1000 := by
      rw [div_lt_div_iff (natCast_pos (by decide : 0 < 120000)) h1000_pos, one_mul, ← natCast_mul]
      exact natCast_lt_natCast (by decide : 100 * 1000 < 120000)
    exact lt_of_lt_of_le hinv_u4 (le_trans h1 (le_trans h2 (le_of_lt h3)))
  -- Combine ht4: y (n1 + 26) < (1/2) * delta!
  have hb4_lt_half : y (n1 + 26) < (1 / natCast 2) * delta := by
    have h4eq : ((1 : K) + 1 + 1 + 1) = natCast 4 := rfl
    rw [h4eq] at ht4
    have h4C : natCast 4 / C ≤ natCast 4 / natCast 12 :=
      div_le_div_of_pos_left (natCast_pos (by decide : 0 < 4)) (natCast_pos (by decide : 0 < 12)) hC
    have hsum_lt : natCast 4 / C + 1 / y (n1 + 24) < natCast 4 / natCast 12 + 1 / natCast 1000 :=
      lt_of_le_of_lt (add_le_add_right h4C _) (add_lt_add_left hinv_u4_le _)
    have hcoef_pos : 0 < (natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 11 / natCast 10) * delta)))) :=
      mul_pos h102_pos (mul_pos h102_pos (mul_pos h102_pos (mul_pos h102_pos (mul_pos h11_pos hdelta_pos))))
    have hstep1 := lt_trans ht4 (mul_lt_mul_of_pos_left hsum_lt hcoef_pos)
    have hpull : (natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 11 / natCast 10) * delta)))) *
        (natCast 4 / natCast 12 + 1 / natCast 1000) =
        ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 11 / natCast 10)))) *
        (natCast 4 / natCast 12 + 1 / natCast 1000)) * delta := by
      have hm : ∀ a b c d e f g : K, (a * (b * (c * (d * (e * f))))) * g = ((a * (b * (c * (d * e)))) * g) * f := by
        intro a b c d e f g
        rw [← mul_assoc d e f, ← mul_assoc c (d * e) f, ← mul_assoc b (c * (d * e)) f,
            ← mul_assoc a (b * (c * (d * e))) f, mul_assoc _ f g, mul_comm f g, ← mul_assoc]
      exact hm _ _ _ _ _ _ _
    rw [hpull] at hstep1
    have h102_4 : (natCast 102 / natCast 100 : K) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 102 / natCast 100))) < natCast 11 / natCast 10 := by
      have h100ne := ne_of_gt h100_pos
      rw [div_mul_div h100ne h100ne, div_mul_div h100ne (mul_ne_zero h100ne h100ne),
          div_mul_div h100ne (mul_ne_zero h100ne (mul_ne_zero h100ne h100ne))]
      rw [div_lt_div_iff (mul_pos h100_pos (mul_pos h100_pos (mul_pos h100_pos h100_pos))) h10_pos]
      rw [← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
      exact natCast_lt_natCast (by decide : 102 * (102 * (102 * 102)) * 10 < 11 * (100 * (100 * (100 * 100))))
    have hsum_le : (natCast 4 / natCast 12 : K) + 1 / natCast 1000 < natCast 35 / natCast 100 := by
      have h412 : (natCast 4 / natCast 12 : K) = 1 / natCast 3 := by
        have h12eq : (natCast 12 : K) = natCast 3 * natCast 4 := by rw [← natCast_mul]
        rw [h12eq]
        calc (natCast 4 : K) / (natCast 3 * natCast 4) = ((1 : K) * natCast 4) / (natCast 3 * natCast 4) := by rw [one_mul]
          _ = 1 / natCast 3 := mul_div_mul_right (ne_of_gt (natCast_pos (by decide : 0 < 3))) (ne_of_gt (natCast_pos (by decide : 0 < 4)))
      rw [h412]
      have hadd : (1 : K) / natCast 3 + 1 / natCast 1000 = natCast 1003 / natCast 3000 := by
        have h3_ne : (natCast 3 : K) ≠ 0 := ne_of_gt (natCast_pos (by decide : 0 < 3))
        have h1000_ne := ne_of_gt h1000_pos
        have h1 : (1 : K) / natCast 3 = natCast 1000 / (natCast 3 * natCast 1000) := by
          calc (1 : K) / natCast 3 = (1 * natCast 1000) / (natCast 3 * natCast 1000) := (mul_div_mul_right h3_ne h1000_ne).symm
            _ = natCast 1000 / (natCast 3 * natCast 1000) := by rw [one_mul]
        have h2 : (1 : K) / natCast 1000 = natCast 3 / (natCast 3 * natCast 1000) := by
          calc (1 : K) / natCast 1000 = (1 * natCast 3) / (natCast 1000 * natCast 3) := (mul_div_mul_right h1000_ne h3_ne).symm
            _ = natCast 3 / (natCast 3 * natCast 1000) := by rw [one_mul, mul_comm (natCast 1000)]
        rw [h1, h2, ← add_div, ← natCast_add, ← natCast_mul]
      rw [hadd, div_lt_div_iff (natCast_pos (by decide : 0 < 3000)) h100_pos, ← natCast_mul, ← natCast_mul]
      exact natCast_lt_natCast (by decide : 1003 * 100 < 35 * 3000)
    have hprod_lt : ((natCast 102 / natCast 100 : K) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 11 / natCast 10))))) *
        (natCast 4 / natCast 12 + 1 / natCast 1000) < 1 / natCast 2 := by
      have hassoc : (natCast 102 / natCast 100 : K) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 11 / natCast 10)))) =
          ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 102 / natCast 100)))) * (natCast 11 / natCast 10) := by
        have ha : ∀ a b : K, a * (a * (a * (a * b))) = (a * (a * (a * a))) * b := by
          intro a b; rw [mul_assoc a (a * (a * a)) b, mul_assoc a (a * a) b, mul_assoc a a b]
        exact ha _ _
      rw [hassoc]
      have hA : ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * ((natCast 102 / natCast 100) * (natCast 102 / natCast 100)))) * (natCast 11 / natCast 10) <
          (natCast 11 / natCast 10) * (natCast 11 / natCast 10) :=
        mul_lt_mul_of_pos_right h102_4 h11_pos
      have hB := mul_lt_mul hA hsum_le
        (mul_pos (mul_pos h102_pos (mul_pos h102_pos (mul_pos h102_pos h102_pos))) h11_pos)
        (add_pos (div_pos (natCast_pos (by decide : 0 < 4)) (natCast_pos (by decide : 0 < 12))) (div_pos zero_lt_one h1000_pos))
      have hC_num : ((natCast 11 / natCast 10 : K) * (natCast 11 / natCast 10)) * (natCast 35 / natCast 100) < 1 / natCast 2 := by
        rw [div_mul_div (ne_of_gt h10_pos) (ne_of_gt h10_pos),
            div_mul_div (mul_ne_zero (ne_of_gt h10_pos) (ne_of_gt h10_pos)) (ne_of_gt h100_pos)]
        rw [div_lt_div_iff (mul_pos (mul_pos h10_pos h10_pos) h100_pos) (natCast_pos (by decide : 0 < 2))]
        rw [one_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
        exact natCast_lt_natCast (by decide : 11 * 11 * 35 * 2 < 10 * 10 * 100)
      exact lt_trans hB hC_num
    exact lt_trans hstep1 (mul_lt_mul_of_pos_right hprod_lt hdelta_pos)
  -- Finally verify Good lam C (n1 + 25):
  have hG1 : y (n1 + 25) ≤ uStar lam C := by
    have h2 : npow lam 2 = lam * lam := by change 1 * lam * lam = lam * lam; rw [one_mul]
    rw [h2] at ha4_d
    unfold uStar
    exact le_trans ha4_d (div_le_div_of_pos_left (mul_pos hlam_pos hlam_pos) (mul_pos h40_pos hC_pos)
      (mul_le_mul_of_nonneg_right (natCast_le_natCast (by decide : 40 ≤ 1000)) (le_of_lt hC_pos)))
  have hG2 : y (n1 + 26) ≤ delta0 lam C := by
    have hhalf_le1 : (1 : K) / natCast 2 ≤ 1 := by
      rw [div_le_iff (natCast_pos (by decide : 0 < 2)), one_mul]
      exact natCast_le_natCast (by decide : 1 ≤ 2)
    have h1 := mul_le_mul hhalf_le1 hdelta_le (le_of_lt (div_pos zero_lt_one (natCast_pos (by decide : 0 < 2)))) (le_of_lt hdelta_pos)
    rw [one_mul] at h1
    exact le_trans (le_of_lt hb4_lt_half) h1
  have hG3 : y (n1 + 27) ≤ vStar lam C := by
    have hy24_pos : 0 < y (n1 + 24) := ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n1 + 24)
    have hprod_lt1 : y (n1 + 27) * y (n1 + 24) < 1 := by
      rw [y_mul_shift3 hlam_pos hC_pos hi0 hi1 hi0 (n1 + 24)]
      exact (R_prod_bounds hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi (n1 + 24)).2.1
    have hlt1 : y (n1 + 27) < 1 / y (n1 + 24) := (lt_div_iff hy24_pos).2 hprod_lt1
    have hle2 : natCast 100 * (lam * lam * C) ≤ vStar lam C := by
      unfold vStar
      rw [le_div_iff (mul_pos h40_pos hC_pos)]
      have hre : natCast 100 * (lam * lam * C) * (natCast 40 * C) =
          lam * (natCast 4000 * (lam * (C * C))) := by
        have h4000 : (natCast 4000 : K) = natCast 100 * natCast 40 := by rw [← natCast_mul]
        rw [h4000]
        have hL : natCast 100 * (lam * lam * C) * (natCast 40 * C) =
            (natCast 100 * natCast 40) * (lam * (lam * (C * C))) := by
          have hp : ∀ a b x y : K, a * (x * x * y) * (b * y) = (a * b) * (x * (x * (y * y))) := by
            intro a b x y
            rw [mul_assoc a (x * x * y) (b * y), ← mul_assoc (x * x * y) b y,
                mul_comm (x * x * y) b, mul_assoc b (x * x * y) y,
                ← mul_assoc a b ((x * x * y) * y)]
            congr 1
            rw [mul_assoc (x * x) y y, mul_assoc x x (y * y)]
          exact hp (natCast 100) (natCast 40) lam C
        rw [hL, mul_comm (natCast 100 * natCast 40) (lam * (lam * (C * C))),
            mul_assoc lam (lam * (C * C)) (natCast 100 * natCast 40),
            mul_comm (lam * (C * C)) (natCast 100 * natCast 40)]
      rw [hre]
      have h1 : natCast 4000 * (lam * (C * C)) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hlamC2 (le_of_lt (natCast_pos (by decide : 0 < 4000)))
        rw [mul_div_assoc, mul_one] at h
        have h2 : (natCast 4000 : K) / natCast 10000 ≤ 1 := by
          rw [div_le_iff (natCast_pos (by decide : 0 < 10000)), one_mul]
          exact natCast_le_natCast (by decide : 4000 ≤ 10000)
        exact le_trans h h2
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hlam_pos)
      rw [mul_one] at h2; exact h2
    exact le_of_lt (lt_of_lt_of_le (lt_trans hlt1 hinv_u4) hle2)
  exact ⟨⟨hG1, hG2, hG3⟩, hb4_lt_half⟩

/-- One complete cycle: from `Good lam C n`, there exists `n'` with `Good lam C n'`
    and `y (n' + 1) < (1 / 2) * y (n + 1)`. -/
theorem cycle_step {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) {n : Nat}
    (hGood : Good (α * C * C) C n) :
    let lam := α * C * C
    let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
    ∃ n' : Nat, Good lam C n' ∧ y (n' + 1) < (1 / natCast 2) * y (n + 1) := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, _, _, _, _⟩
  rcases init_facts hα hC hparam with ⟨hi0, hi1, _, _, _, _⟩
  obtain ⟨m, _, hu_gt, _, ha_le⟩ := stage1_drift hα hC hparam hGood
  have hdelta_pos : 0 < ySeq (α * C * C) C (initY0 (α * C * C) C) (initY1 (α * C * C) C) (initY0 (α * C * C) C) (n + 1) :=
    ySeq_pos hlam_pos hC_pos hi0 hi1 hi0 (n + 1)
  have h2 := stage2_crossover hα hC hparam hdelta_pos hGood.2.1 hu_gt ha_le
  exact ⟨n + 6 * m + 25, h2.1, h2.2⟩

/-- Iterated cycles: for every `t : Nat`, there exists `n` with `Good lam C n`
    and `y (n + 1) ≤ initY1 lam C / npow 2 t`. -/
theorem cycle_iter {α C : K} (hα : 0 < α) (hC : natCast 12 ≤ C)
    (hparam : α * npow C 4 ≤ 1 / natCast 10000) (t : Nat) :
    let lam := α * C * C
    let y := ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C)
    ∃ n : Nat, Good lam C n ∧ y (n + 1) ≤ initY1 lam C / npow (natCast 2) t := by
  rcases init_facts hα hC hparam with ⟨_, _, _, _, hGood0, _⟩
  induction t with
  | zero =>
    refine ⟨0, hGood0, ?_⟩
    rw [npow_zero, div_one]; exact le_refl _
  | succ k ih =>
    rcases ih with ⟨n, hGn, hle⟩
    rcases cycle_step hα hC hparam hGn with ⟨n', hGn', hlt⟩
    refine ⟨n', hGn', ?_⟩
    have h2_pos : (0 : K) < natCast 2 := natCast_pos (by decide : 0 < 2)
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt (div_pos zero_lt_one h2_pos))
    have heq : (1 / natCast 2) * (initY1 (α * C * C) C / npow (natCast 2) k) =
        initY1 (α * C * C) C / npow (natCast 2) (k + 1) := by
      rw [div_mul_div (ne_of_gt h2_pos) (ne_of_gt (npow_pos h2_pos k)), one_mul,
          mul_comm (natCast 2) (npow (natCast 2) k), ← npow_succ]
    rw [heq] at h1
    exact le_trans (le_of_lt hlt) h1

end UnboundedProof

/-! ## Section 6: Main Theorem — Resolution of Conjecture 7 (Ladas–Lugo–Palladino 2012) -/

/-- **Theorem (Resolution of Conjecture 7, Ladas–Lugo–Palladino 2012).**
    Over any Archimedean linearly ordered field `K` (including `R` and `Q`), for every
    pair of positive parameters `(α, C)` in the open two-dimensional region
    `C ≥ 12` and `0 < α * C^4 ≤ 1 / 10000`, there exist strictly positive initial
    conditions `z0, z1, z2 > 0` such that the solution `(z_n)` of Eq. (11),
        `z_{n+3} = (α + z_{n+2}) / (C * z_{n+1} + z_n)`,
    stays strictly positive (so all denominators are strictly positive) and is unbounded:
    for every `M : K`, there exists `n : Nat` such that `M < z_n`. -/
theorem conjecture7_resolved {K : Type} [AOF K] {α C : K}
    (hα : 0 < α) (hC : natCast 12 ≤ C) (hparam : α * npow C 4 ≤ 1 / natCast 10000) :
    ∃ z0 z1 z2 : K,
      0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧
      (∀ n : Nat, 0 < zSeq α C z0 z1 z2 n) ∧
      (∀ n : Nat, 0 < C * zSeq α C z0 z1 z2 (n + 1) + zSeq α C z0 z1 z2 n) ∧
      (∀ M : K, ∃ n : Nat, M < zSeq α C z0 z1 z2 n) := by
  rcases param_facts hα hC hparam with ⟨hC_pos, hlam_pos, _, _, _, hlam_lt1⟩
  rcases init_facts hα hC hparam with ⟨hi0, hi1, hR0_lo, hR0_hi, _, _⟩
  let lam := α * C * C
  let z0 := initY0 lam C / C
  let z1 := initY1 lam C / C
  let z2 := initY0 lam C / C
  have hz0 : 0 < z0 := div_pos hi0 hC_pos
  have hz1 : 0 < z1 := div_pos hi1 hC_pos
  have hz2 : 0 < z2 := div_pos hi0 hC_pos
  have hCz0 : C * z0 = initY0 lam C := by rw [mul_comm, div_mul_cancel (ne_of_gt hC_pos)]
  have hCz1 : C * z1 = initY1 lam C := by rw [mul_comm, div_mul_cancel (ne_of_gt hC_pos)]
  refine ⟨z0, z1, z2, hz0, hz1, hz2, ?_, ?_, ?_⟩
  · intro n; exact zSeq_pos hα hC_pos hz0 hz1 hz2 n
  · intro n
    exact add_pos (mul_pos hC_pos (zSeq_pos hα hC_pos hz0 hz1 hz2 (n + 1)))
                  (zSeq_pos hα hC_pos hz0 hz1 hz2 n)
  · intro M
    have h2_pos : (0 : K) < natCast 2 := natCast_pos (by decide : 0 < 2)
    obtain ⟨t, ht⟩ := archimedean_two_pow ((C * M) * initY1 lam C / lam)
    rcases cycle_iter hα hC hparam t with ⟨n, _, hy1_le⟩
    refine ⟨n + 4, ?_⟩
    have hscale : ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) (n + 4) =
        C * zSeq α C z0 z1 z2 (n + 4) := by
      rw [← hCz0, ← hCz1]
      exact ySeq_eq_mul_zSeq hα hC_pos hz0 hz1 hz2 (n + 4)
    have hgt : lam / (initY1 lam C / npow (natCast 2) t) <
        ySeq lam C (initY0 lam C) (initY1 lam C) (initY0 lam C) (n + 4) :=
      y_shift3_gt_of_le hlam_pos hlam_lt1 hC_pos hi0 hi1 hi0 hR0_lo hR0_hi
        (div_pos hi1 (npow_pos h2_pos t)) hy1_le
    rw [div_div_eq_mul_div (ne_of_gt hi1) (ne_of_gt (npow_pos h2_pos t))] at hgt
    have hCM_lt : C * M < (lam * npow (natCast 2) t) / initY1 lam C := by
      rw [lt_div_iff hi1, mul_comm lam (npow (natCast 2) t)]
      exact (div_lt_iff hlam_pos).1 ht
    have hfinal : C * M < C * zSeq α C z0 z1 z2 (n + 4) := by
      rw [← hscale]; exact lt_trans hCM_lt hgt
    have hdiv := div_lt_div_of_pos_right hfinal hC_pos
    rw [mul_comm C M, mul_comm C (zSeq α C z0 z1 z2 (n + 4)),
        mul_div_cancel (ne_of_gt hC_pos), mul_div_cancel (ne_of_gt hC_pos)] at hdiv
    exact hdiv

/-- Explicit witness showing that the parameter range of `conjecture7_resolved` is non-empty
    in every Archimedean linearly ordered field `K`: `C = 12`, `α = 1 / 300000000`. -/
theorem conjecture7_exists_params {K : Type} [AOF K] :
    ∃ α C z0 z1 z2 : K,
      0 < α ∧ 0 < C ∧ 0 < z0 ∧ 0 < z1 ∧ 0 < z2 ∧
      (∀ n : Nat, 0 < zSeq α C z0 z1 z2 n) ∧
      (∀ n : Nat, 0 < C * zSeq α C z0 z1 z2 (n + 1) + zSeq α C z0 z1 z2 n) ∧
      (∀ M : K, ∃ n : Nat, M < zSeq α C z0 z1 z2 n) := by
  let C : K := natCast 12
  let α : K := 1 / natCast 300000000
  have hC_pos : 0 < C := natCast_pos (by decide : 0 < 12)
  have hα_pos : 0 < α := div_pos zero_lt_one (natCast_pos (by decide : 0 < 300000000))
  have hparam : α * npow C 4 ≤ 1 / natCast 10000 := by
    change (1 / natCast 300000000) * npow (natCast 12) 4 ≤ 1 / natCast 10000
    have h12_4 : npow (natCast 12 : K) 4 = natCast 20736 := by
      change ((((1 : K) * natCast 12) * natCast 12) * natCast 12) * natCast 12 = natCast 20736
      rw [one_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
    rw [h12_4, div_mul_eq_mul_div, one_mul]
    rw [div_le_div_iff (natCast_pos (by decide : 0 < 300000000)) (natCast_pos (by decide : 0 < 10000))]
    rw [one_mul, ← natCast_mul]
    exact natCast_le_natCast (by decide : 20736 * 10000 ≤ 300000000)
  rcases conjecture7_resolved hα_pos (le_refl C) hparam with ⟨z0, z1, z2, hz0, hz1, hz2, hpos, hden, hunb⟩
  exact ⟨α, C, z0, z1, z2, hα_pos, hC_pos, hz0, hz1, hz2, hpos, hden, hunb⟩

end Conjecture7

#print axioms Conjecture7.conjecture7_resolved
#print axioms Conjecture7.conjecture7_exists_params

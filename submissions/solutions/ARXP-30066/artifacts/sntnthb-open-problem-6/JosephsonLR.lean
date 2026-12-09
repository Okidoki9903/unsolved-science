/-
  ARXP-30066: Complete First-Principles Resolution of Open Problem 6
  (M. De Angelis, "Mathematical Contributions to the Dynamics of the Josephson Junctions:
   State of the Art and Open Problems", arXiv:1509.03054v2, Section 4, p. 9)

  Standalone Pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace JosephsonLR

/-! ==========================================================================
    SECTION 1: EXACT RATIONAL NUMBERS `Q` FROM FIRST PRINCIPLES
    ========================================================================== -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRaw

theorem den_int_pos (a : QRaw) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

def eqv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : QRaw) : eqv a a := rfl
theorem eqv_symm {a b : QRaw} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : QRaw} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance setoid : Setoid QRaw where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def ofInt (z : Int) : QRaw := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QRaw := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def add (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRaw) : QRaw :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ofInt 0

def le (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem add_resp {a1 a2 b1 b2 : QRaw} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *; simp only [Int.natCast_mul]; grind

theorem neg_resp {a b : QRaw} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *; grind

theorem mul_resp {a1 a2 b1 b2 : QRaw} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv mul at *; simp only [Int.natCast_mul]; grind

theorem inv_resp {a b : QRaw} (h : eqv a b) : eqv (inv a) (inv b) := by
  unfold eqv inv at *
  have ha_den := a.den_int_pos
  have hb_den := b.den_int_pos
  by_cases ha1 : a.num > 0
  · have hb1 : b.num > 0 := by
      have hpos : 0 < b.num * (a.den : Int) := by rw [← h]; exact Int.mul_pos ha1 hb_den
      have hle : ¬(b.num ≤ 0) := by
        intro hle
        have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt ha_den)
        omega
      omega
    simp only [ha1, hb1, ↓reduceDIte]
    have hta : (a.num.toNat : Int) = a.num := by omega
    have htb : (b.num.toNat : Int) = b.num := by omega
    rw [hta, htb]; grind
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬(b.num > 0) := by
        intro hb1
        have hpos : 0 < b.num * (a.den : Int) := Int.mul_pos hb1 ha_den
        have hneg : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_den
        omega
      have hb2 : b.num < 0 := by
        have hneg : b.num * (a.den : Int) < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha2 hb_den
        have hge : ¬(0 ≤ b.num) := by
          intro hge
          have := Int.mul_nonneg hge (Int.le_of_lt ha_den)
          omega
        omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      have hta : ((-a.num).toNat : Int) = -a.num := by omega
      have htb : ((-b.num).toNat : Int) = -b.num := by omega
      rw [hta, htb]; grind
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with h1 | h2
        · exact h1
        · omega
      have hb1 : ¬(b.num > 0) := by omega
      have hb2 : ¬(b.num < 0) := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]

theorem le_resp {a1 a2 b1 b2 : QRaw} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    le a1 b1 ↔ le a2 b2 := by
  unfold eqv le at *
  have hp1 : (0 : Int) < ↑a2.den * ↑b2.den := Int.mul_pos a2.den_int_pos b2.den_int_pos
  have hp2 : (0 : Int) < ↑a1.den * ↑b1.den := Int.mul_pos a1.den_int_pos b1.den_int_pos
  constructor
  · intro h
    have hm : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) ≤ b1.num * ↑a1.den * (↑a2.den * ↑b2.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp1)
    have hl : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by grind
    have hr : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by grind
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm hp2
  · intro h
    have hm : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) ≤ b2.num * ↑a2.den * (↑a1.den * ↑b1.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp2)
    have hl : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = a1.num * ↑b1.den * (↑a2.den * ↑b2.den) := by grind
    have hr : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = b1.num * ↑a1.den * (↑a2.den * ↑b2.den) := by grind
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm hp1

end QRaw

def Q : Type := Quotient QRaw.setoid

namespace Q

def mk (z : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk' ⟨z, d, hd⟩
def ofInt (z : Int) : Q := Quotient.mk' (QRaw.ofInt z)
def ofNat (n : Nat) : Q := Quotient.mk' (QRaw.ofNat n)

instance : OfNat Q n where ofNat := ofNat n
instance : Zero Q where zero := ofNat 0
instance : One Q where one := ofNat 1

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (QRaw.neg a))
    (fun _ _ h => Quotient.sound (QRaw.neg_resp h))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_resp ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (QRaw.inv a))
    (fun _ _ h => Quotient.sound (QRaw.inv_resp h))

def div (a b : Q) : Q := mul a (inv b)

def le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => propext (QRaw.le_resp ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q where add := add
instance : Neg Q where neg := neg
instance : Sub Q where sub := sub
instance : Mul Q where mul := mul
instance : Div Q where div := div
instance : LE Q where le := le
instance : LT Q where lt := lt

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : Q) : a / b = a * inv b := rfl

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add; simp only [Int.natCast_mul]; grind

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp

theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = (0 : Q) := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.neg QRaw.ofNat; grind

theorem neg_add_cancel (a : Q) : (-a) + a = (0 : Q) := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.mul; simp only [Int.natCast_mul]; grind

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.mul QRaw.ofNat; simp

theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.mul QRaw.add; simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  have h : (0 : Q) * a + (0 : Q) * a = (0 : Q) * a := by
    rw [← right_distrib, add_zero]
  have h2 := congrArg (fun x => x + -((0 : Q) * a)) h
  simp only [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem neg_eq_neg_one_mul (a : Q) : -a = (-1 : Q) * a := by
  have h : a + (-1 : Q) * a = 0 := by
    calc a + (-1 : Q) * a = (1 : Q) * a + (-1 : Q) * a := by rw [one_mul]
      _ = ((1 : Q) + (-1 : Q)) * a := by rw [right_distrib]
      _ = 0 * a := by rw [add_neg_cancel]
      _ = 0 := zero_mul a
  have h2 := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_neg (a : Q) : -(-a) = a := by
  have h : (-a) + a = 0 := neg_add_cancel a
  have h2 := congrArg (fun x => (-(-a)) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  rw [neg_eq_neg_one_mul, left_distrib, ← neg_eq_neg_one_mul, ← neg_eq_neg_one_mul]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [neg_eq_neg_one_mul a, mul_assoc, ← neg_eq_neg_one_mul]

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with
  | _ x =>
    have hxn : x.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.ofNat; simp [h0]
    apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.mul QRaw.inv QRaw.ofNat
    by_cases h1 : x.num > 0
    · simp only [h1, ↓reduceDIte, Int.natCast_mul]
      have ht : (x.num.toNat : Int) = x.num := by omega
      rw [ht]; grind
    · have h2 : x.num < 0 := by omega
      simp only [h1, h2, ↓reduceDIte, Int.natCast_mul]
      have ht : ((-x.num).toNat : Int) = -x.num := by omega
      rw [ht]; grind

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem zero_ne_one : (0 : Q) ≠ (1 : Q) := by
  intro h
  have := Quotient.exact h
  change QRaw.eqv (QRaw.ofNat 0) (QRaw.ofNat 1) at this
  unfold QRaw.eqv QRaw.ofNat at this
  simp at this

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind; exact Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change QRaw.le a b at hab; change QRaw.le b c at hbc; change QRaw.le a c
  unfold QRaw.le at *
  have h1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_int_pos)
  have h2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_int_pos)
  have h3 : a.num * ↑c.den * ↑b.den ≤ c.num * ↑a.den * ↑b.den := by grind
  exact Int.le_of_mul_le_mul_right h3 b.den_int_pos

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) where trans := fun h1 h2 => le_trans h1 h2

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; exact Int.le_antisymm hab hba

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change QRaw.le a b at h; change QRaw.le (QRaw.add c a) (QRaw.add c b)
  unfold QRaw.le QRaw.add at *; simp only [Int.natCast_mul, Int.add_mul]
  have hc2 : (0 : Int) ≤ ↑c.den * ↑c.den := Int.le_of_lt (Int.mul_pos c.den_int_pos c.den_int_pos)
  have h1 : c.num * ↑a.den * (↑c.den * ↑b.den) = c.num * ↑b.den * (↑c.den * ↑a.den) := by grind
  have h2 : a.num * ↑c.den * (↑c.den * ↑b.den) = (a.num * ↑b.den) * (↑c.den * ↑c.den) := by grind
  have h3 : b.num * ↑c.den * (↑c.den * ↑a.den) = (b.num * ↑a.den) * (↑c.den * ↑c.den) := by grind
  rw [h1, h2, h3]
  exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right h hc2) _

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a + -b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem sub_nonneg {a b : Q} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_neg_cancel] at h1
    exact h1

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change QRaw.le (QRaw.ofNat 0) a at ha
  change QRaw.le (QRaw.ofNat 0) b at hb
  change QRaw.le (QRaw.ofNat 0) (QRaw.mul a b)
  unfold QRaw.le QRaw.ofNat QRaw.mul at *
  simp only [Int.ofNat_zero, Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  exact Int.mul_nonneg ha hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  rw [heq]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans hab hbc.1, ?_⟩
  intro heq; subst heq; exact hbc.2 (le_antisymm hbc.1 hab)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro heq; subst heq; exact hab.2 (le_antisymm hab.1 hbc)

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt hab.1 hbc

theorem not_le {a b : Q} : ¬(a ≤ b) ↔ b < a := by
  constructor
  · intro h
    rcases le_total a b with h1 | h2
    · exact absurd h1 h
    · exact ⟨h2, fun heq => h (heq ▸ le_refl a)⟩
  · intro ⟨hba, hne⟩ hab
    exact hne (le_antisymm hba hab)

theorem zero_lt_one : (0 : Q) < (1 : Q) := by
  refine ⟨?_, zero_ne_one⟩
  change QRaw.le (QRaw.ofNat 0) (QRaw.ofNat 1)
  unfold QRaw.le QRaw.ofNat; simp

theorem add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have hle : 0 ≤ a + b := by rw [← add_zero (0 : Q)]; exact add_le_add ha.1 hb.1
  refine ⟨hle, ?_⟩
  intro heq
  have ha0 : a ≤ 0 := by
    have := add_le_add_left hb.1 a
    rw [add_zero, ← heq] at this
    exact this
  exact ha.2 (le_antisymm ha.1 ha0)

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  have h1 : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel (Ne.symm ha.2)]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [← heq]
      _ = 0 := mul_zero _
  exact hb.2 h1.symm

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rcases le_total 0 (inv a) with h | h
  · refine ⟨h, ?_⟩
    intro heq
    have h1 : (1 : Q) = 0 := by
      calc (1 : Q) = a * inv a := (mul_inv_cancel (Ne.symm ha.2)).symm
        _ = a * 0 := by rw [← heq]
        _ = 0 := mul_zero a
    exact zero_ne_one h1.symm
  · exfalso
    have hm := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_zero, mul_inv_cancel (Ne.symm ha.2)] at hm
    exact zero_ne_one (le_antisymm zero_lt_one.1 hm)

theorem half_pos {a : Q} (ha : 0 < a) : 0 < a / (2 : Q) := by
  have h2 : (0 : Q) < (2 : Q) := by
    have : (2 : Q) = 1 + 1 := by
      apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
    rw [this]; exact add_pos zero_lt_one zero_lt_one
  exact mul_pos ha (inv_pos h2)

theorem half_add_half (a : Q) : a / (2 : Q) + a / (2 : Q) = a := by
  have h2 : (2 : Q) = 1 + 1 := by
    apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
  have h2ne : (2 : Q) ≠ 0 := by
    intro h; have hpos : (0 : Q) < 2 := by rw [h2]; exact add_pos zero_lt_one zero_lt_one
    exact hpos.2 h.symm
  calc a / 2 + a / 2 = a * inv 2 + a * inv 2 := rfl
    _ = a * (inv 2 + inv 2) := (left_distrib _ _ _).symm
    _ = a * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = a * (2 * inv 2) := by rw [← h2]
    _ = a * 1 := by rw [mul_inv_cancel h2ne]
    _ = a := mul_one a

noncomputable def abs (a : Q) : Q :=
  open Classical in if 0 ≤ a then a else -a

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  unfold abs
  split
  · assumption
  · rename_i h
    have hlt := not_le.mp h
    have := neg_le_neg hlt.1
    have hn0 : -(0 : Q) = 0 := by
      have := add_neg_cancel (0 : Q); rw [zero_add] at this; exact this
    rw [hn0] at this; exact this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    have hlt := not_le.mp h
    have hneg : 0 ≤ -a := by
      have := neg_le_neg hlt.1
      have hn0 : -(0 : Q) = 0 := by
        have := add_neg_cancel (0 : Q); rw [zero_add] at this; exact this
      rw [hn0] at this; exact this
    exact le_trans hlt.1 hneg

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  unfold abs
  split
  · rename_i h
    have hneg := neg_le_neg h
    have hn0 : -(0 : Q) = 0 := by
      have := add_neg_cancel (0 : Q); rw [zero_add] at this; exact this
    rw [hn0] at hneg
    exact le_trans hneg h
  · exact le_refl (-a)

theorem abs_le {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rw [neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · exact abs_le.mpr ⟨neg_le_neg (le_abs_self a), neg_le_abs_self a⟩
  · have h1 := neg_le_abs_self (-a); rw [neg_neg] at h1
    have h2 := neg_le_neg (le_abs_self (-a)); rw [neg_neg] at h2
    exact abs_le.mpr ⟨h2, h1⟩

theorem abs_add (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le.mpr
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  rw [neg_add]
  have ha := neg_le_neg (neg_le_abs_self a); rw [neg_neg] at ha
  have hb := neg_le_neg (neg_le_abs_self b); rw [neg_neg] at hb
  exact add_le_add ha hb

theorem neg_zero : -(0 : Q) = 0 := by
  have := add_neg_cancel (0 : Q); rw [zero_add] at this; exact this

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  unfold abs; simp [h]

theorem abs_of_nonpos {a : Q} (h : a ≤ 0) : abs a = -a := by
  unfold abs
  by_cases ha : 0 ≤ a
  · have h0 : a = 0 := le_antisymm h ha
    rw [h0]; simp [le_refl, neg_zero]
  · simp [ha]

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hbl := (not_le.mp hb).1
    have hbn : 0 ≤ -b := by rw [← neg_zero]; exact neg_le_neg hbl
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha hbn); rw [mul_neg, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonneg ha, abs_of_nonpos hbl, abs_of_nonpos hab, mul_neg]
  · have hal := (not_le.mp ha).1
    have han : 0 ≤ -a := by rw [← neg_zero]; exact neg_le_neg hal
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg han hb); rw [neg_mul, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonpos hal, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have hal := (not_le.mp ha).1
    have hbl := (not_le.mp hb).1
    have han : 0 ≤ -a := by rw [← neg_zero]; exact neg_le_neg hal
    have hbn : 0 ≤ -b := by rw [← neg_zero]; exact neg_le_neg hbl
    have hab : 0 ≤ a * b := by
      have := mul_nonneg han hbn; rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [abs_of_nonpos hal, abs_of_nonpos hbl, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]

theorem archimedean (a : Q) : ∃ n : Nat, a ≤ ofNat n := by
  induction a using Quotient.ind with
  | _ x =>
    refine ⟨x.num.toNat, ?_⟩
    change QRaw.le x (QRaw.ofNat x.num.toNat)
    unfold QRaw.le QRaw.ofNat; simp only [Int.ofNat_one, Int.mul_one]
    have hd := x.den_int_pos
    have h1 : x.num ≤ (x.num.toNat : Int) := by omega
    have h2 : (x.num.toNat : Int) * 1 ≤ (x.num.toNat : Int) * (x.den : Int) := by
      have hge : (0 : Int) ≤ (x.num.toNat : Int) := by omega
      have hd1 : (1 : Int) ≤ (x.den : Int) := by omega
      exact Int.mul_le_mul_of_nonneg_left hd1 hge
    omega

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, (0 : Q) < inv (ofNat (n + 1)) ∧ inv (ofNat (n + 1)) ≤ ε := by
  obtain ⟨n, hn⟩ := archimedean (inv ε)
  have hnpos : (0 : Q) < ofNat (n + 1) := by
    refine ⟨?_, ?_⟩
    · change QRaw.le (QRaw.ofNat 0) (QRaw.ofNat (n + 1)); unfold QRaw.le QRaw.ofNat; simp; omega
    · intro h; have := Quotient.exact h; change QRaw.eqv (QRaw.ofNat 0) (QRaw.ofNat (n + 1)) at this
      unfold QRaw.eqv QRaw.ofNat at this; simp at this; omega
  refine ⟨n, inv_pos hnpos, ?_⟩
  have hn1 : inv ε ≤ ofNat (n + 1) := by
    refine le_trans hn ?_
    change QRaw.le (QRaw.ofNat n) (QRaw.ofNat (n + 1)); unfold QRaw.le QRaw.ofNat; simp; omega
  have hm := mul_le_mul_of_nonneg_left hn1 hε.1
  rw [mul_inv_cancel (Ne.symm hε.2)] at hm
  have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos hnpos).1
  rw [one_mul, mul_assoc, mul_inv_cancel (Ne.symm hnpos.2), mul_one] at hm2
  exact hm2

theorem sub_abs_le (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : b - a = -(a - b) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [h]; exact abs_add _ _

theorem max_exists (a b : Q) : ∃ m : Q, a ≤ m ∧ b ≤ m := by
  rcases le_total a b with h | h
  · exact ⟨b, h, le_refl b⟩
  · exact ⟨a, le_refl a, h⟩

theorem fin_seq_bounded (f : Nat → Q) (N : Nat) : ∃ B : Q, 0 ≤ B ∧ ∀ n : Nat, n ≤ N → abs (f n) ≤ B := by
  induction N with
  | zero =>
    refine ⟨abs (f 0), abs_nonneg _, ?_⟩
    intro n hn; have : n = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    rcases le_total B (abs (f (k + 1))) with h | h
    · refine ⟨abs (f (k + 1)), abs_nonneg _, ?_⟩
      intro n hn
      by_cases hnk : n ≤ k
      · exact le_trans (hB n hnk) h
      · have : n = k + 1 := by omega
        subst this; exact le_refl _
    · refine ⟨B, hB0, ?_⟩
      intro n hn
      by_cases hnk : n ≤ k
      · exact hB n hnk
      · have : n = k + 1 := by omega
        subst this; exact h

end Q

/-! ==========================================================================
    SECTION 2: CONCRETE CAUCHY REAL NUMBERS `R` FROM FIRST PRINCIPLES
    ========================================================================== -/

structure RCauchy where
  seq : Nat → Q
  cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) ≤ ε

namespace RCauchy

def eqv (f g : RCauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (f.seq n - g.seq n) ≤ ε

theorem eqv_refl (f : RCauchy) : eqv f f := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem eqv_symm {f g : RCauchy} (h : eqv f g) : eqv g f := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.sub_abs_le]; exact hN n hn⟩

theorem eqv_trans {f g h : RCauchy} (hfg : eqv f g) (hgh : eqv g h) : eqv f h := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hfg (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hgh (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  calc Q.abs (f.seq n - h.seq n)
      ≤ Q.abs (f.seq n - g.seq n) + Q.abs (g.seq n - h.seq n) := Q.abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := Q.add_le_add h1 h2
    _ = ε := Q.half_add_half ε

instance setoid : Setoid RCauchy where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

theorem bounded (f : RCauchy) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (f.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := f.cauchy 1 Q.zero_lt_one
  obtain ⟨B0, hB0, hfin⟩ := Q.fin_seq_bounded f.seq N
  refine ⟨B0 + Q.abs (f.seq N) + 1, ?_, ?_⟩
  · have hge : (0 : Q) ≤ B0 + Q.abs (f.seq N) := by
      rw [← Q.add_zero (0 : Q)]; exact Q.add_le_add hB0 (Q.abs_nonneg _)
    have hlt1 : B0 + Q.abs (f.seq N) < B0 + Q.abs (f.seq N) + 1 := by
      refine ⟨?_, ?_⟩
      · have := Q.add_le_add_left Q.zero_lt_one.1 (B0 + Q.abs (f.seq N)); rwa [Q.add_zero] at this
      · intro heq
        have h0 : (0 : Q) = 1 := by
          have := congrArg (fun x => x + -(B0 + Q.abs (f.seq N))) heq
          rw [Q.add_neg_cancel, Q.add_comm (B0 + Q.abs (f.seq N)) 1, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
          exact this
        exact Q.zero_ne_one h0
    exact Q.lt_of_le_of_lt hge hlt1
  · intro n
    by_cases hn : n ≤ N
    · have h1 := hfin n hn
      have h2 : B0 ≤ B0 + Q.abs (f.seq N) := by
        have := Q.add_le_add_left (Q.abs_nonneg (f.seq N)) B0; rwa [Q.add_zero] at this
      have h3 : B0 + Q.abs (f.seq N) ≤ B0 + Q.abs (f.seq N) + 1 := by
        have := Q.add_le_add_left Q.zero_lt_one.1 (B0 + Q.abs (f.seq N)); rwa [Q.add_zero] at this
      exact Q.le_trans h1 (Q.le_trans h2 h3)
    · have hge : N ≤ n := by omega
      have hd := hN n N hge (Nat.le_refl N)
      have htri : Q.abs (f.seq n) ≤ Q.abs (f.seq n - f.seq N) + Q.abs (f.seq N) := by
        have heq : f.seq n = (f.seq n - f.seq N) + f.seq N := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        conv => lhs; rw [heq]
        exact Q.abs_add _ _
      have h1 : Q.abs (f.seq n) ≤ 1 + Q.abs (f.seq N) := Q.le_trans htri (Q.add_le_add_right hd _)
      have h2 : 1 + Q.abs (f.seq N) ≤ B0 + Q.abs (f.seq N) + 1 := by
        have h0 : Q.abs (f.seq N) ≤ B0 + Q.abs (f.seq N) := by
          have := Q.add_le_add_right hB0 (Q.abs (f.seq N)); rwa [Q.zero_add] at this
        have h1' := Q.add_le_add_left h0 1
        rwa [Q.add_comm 1 (B0 + Q.abs (f.seq N))] at h1'
      exact Q.le_trans h1 h2

def ofQ (q : Q) : RCauchy where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1⟩

def add (f g : RCauchy) : RCauchy where
  seq := fun n => f.seq n + g.seq n
  cauchy := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := f.cauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := g.cauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (f.seq m + g.seq m) - (f.seq n + g.seq n) = (f.seq m - f.seq n) + (g.seq m - g.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc]
      congr 1; rw [Q.add_comm (g.seq m), Q.add_assoc, Q.add_comm (g.seq m)]
    rw [heq]
    calc Q.abs ((f.seq m - f.seq n) + (g.seq m - g.seq n))
        ≤ Q.abs (f.seq m - f.seq n) + Q.abs (g.seq m - g.seq n) := Q.abs_add _ _
      _ ≤ ε / 2 + ε / 2 := Q.add_le_add h1 h2
      _ = ε := Q.half_add_half ε

def neg (f : RCauchy) : RCauchy where
  seq := fun n => -(f.seq n)
  cauchy := by
    intro ε hε
    obtain ⟨N, hN⟩ := f.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -(f.seq m) - -(f.seq n) = -(f.seq m - f.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def mul (f g : RCauchy) : RCauchy where
  seq := fun n => f.seq n * g.seq n
  cauchy := by
    intro ε hε
    obtain ⟨Bf, hBf, hbf⟩ := f.bounded
    obtain ⟨Bg, hBg, hbg⟩ := g.bounded
    have hε1 : 0 < (ε / 2) * Q.inv Bg := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBg)
    have hε2 : 0 < (ε / 2) * Q.inv Bf := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBf)
    obtain ⟨N1, hN1⟩ := f.cauchy ((ε / 2) * Q.inv Bg) hε1
    obtain ⟨N2, hN2⟩ := g.cauchy ((ε / 2) * Q.inv Bf) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : f.seq m * g.seq m - f.seq n * g.seq n =
        (f.seq m - f.seq n) * g.seq m + f.seq n * (g.seq m - g.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
      rw [Q.add_assoc, ← Q.add_assoc (-(f.seq n * g.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [heq]
    have t1 : Q.abs ((f.seq m - f.seq n) * g.seq m) ≤ ε / 2 := by
      rw [Q.abs_mul]
      calc Q.abs (f.seq m - f.seq n) * Q.abs (g.seq m)
          ≤ ((ε / 2) * Q.inv Bg) * Bg := by
            have ha := Q.mul_le_mul_of_nonneg_right h1 (Q.abs_nonneg (g.seq m))
            have hb := Q.mul_le_mul_of_nonneg_left (hbg m) hε1.1
            exact Q.le_trans ha hb
        _ = (ε / 2) * (Q.inv Bg * Bg) := Q.mul_assoc _ _ _
        _ = (ε / 2) * 1 := by rw [Q.inv_mul_cancel (Ne.symm hBg.2)]
        _ = ε / 2 := Q.mul_one _
    have t2 : Q.abs (f.seq n * (g.seq m - g.seq n)) ≤ ε / 2 := by
      rw [Q.abs_mul]
      calc Q.abs (f.seq n) * Q.abs (g.seq m - g.seq n)
          ≤ Bf * ((ε / 2) * Q.inv Bf) := by
            have ha := Q.mul_le_mul_of_nonneg_left h2 (Q.abs_nonneg (f.seq n))
            have hb := Q.mul_le_mul_of_nonneg_right (hbf n) hε2.1
            exact Q.le_trans ha hb
        _ = (ε / 2) * (Bf * Q.inv Bf) := by rw [Q.mul_comm Bf, Q.mul_assoc, Q.mul_comm (Q.inv Bf) Bf]
        _ = (ε / 2) * 1 := by rw [Q.mul_inv_cancel (Ne.symm hBf.2)]
        _ = ε / 2 := Q.mul_one _
    calc Q.abs ((f.seq m - f.seq n) * g.seq m + f.seq n * (g.seq m - g.seq n))
        ≤ Q.abs ((f.seq m - f.seq n) * g.seq m) + Q.abs (f.seq n * (g.seq m - g.seq n)) := Q.abs_add _ _
      _ ≤ ε / 2 + ε / 2 := Q.add_le_add t1 t2
      _ = ε := Q.half_add_half ε

theorem not_eqv_zero_imp_pos_lb {f : RCauchy} (hf : ¬eqv f (ofQ 0)) :
    ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ Q.abs (f.seq n) := by
  have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬(Q.abs (f.seq n - 0) ≤ ε) := by
    apply Classical.byContradiction; intro hall
    apply hf
    intro ε hε
    apply Classical.byContradiction; intro hno
    apply hall
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hno2
    apply hno
    refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction; intro hgt
    exact hno2 ⟨n, hn, hgt⟩
  obtain ⟨ε, hε, hinf⟩ := h1
  obtain ⟨N0, hN0⟩ := f.cauchy (ε / 2) (Q.half_pos hε)
  obtain ⟨n0, hn0_ge, hn0_gt⟩ := hinf N0
  have hsub0 : f.seq n0 - 0 = f.seq n0 := by
    rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  rw [hsub0] at hn0_gt
  have hlt : ε < Q.abs (f.seq n0) := Q.not_le.mp hn0_gt
  refine ⟨ε / 2, Q.half_pos hε, N0, fun n hn => ?_⟩
  have hd := hN0 n0 n hn0_ge hn
  have htri : Q.abs (f.seq n0) ≤ Q.abs (f.seq n0 - f.seq n) + Q.abs (f.seq n) := by
    have heq : f.seq n0 = (f.seq n0 - f.seq n) + f.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    conv => lhs; rw [heq]
    exact Q.abs_add _ _
  have h2 : ε ≤ ε / 2 + Q.abs (f.seq n) :=
    Q.le_trans hlt.1 (Q.le_trans htri (Q.add_le_add_right hd _))
  have h3 := Q.add_le_add_left h2 (-(ε / 2))
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h3
  have h4 : -(ε / 2) + ε = ε / 2 := by
    conv => lhs; arg 2; rw [← Q.half_add_half ε]
    rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
  rwa [h4] at h3

noncomputable def inv (f : RCauchy) : RCauchy :=
  open Classical in
  if hf : eqv f (ofQ 0) then
    ofQ 0
  else
    let hc := not_eqv_zero_imp_pos_lb hf
    let c := Classical.choose hc
    let hc_spec := Classical.choose_spec hc
    let N0 := Classical.choose hc_spec.2
    { seq := fun n => if n < N0 then 0 else Q.inv (f.seq n)
      cauchy := by
        intro ε hε
        have hc_pos : 0 < c := hc_spec.1
        have hN0 : ∀ n, N0 ≤ n → c ≤ Q.abs (f.seq n) := Classical.choose_spec hc_spec.2
        have hε' : 0 < ε * (c * c) := Q.mul_pos hε (Q.mul_pos hc_pos hc_pos)
        obtain ⟨N1, hN1⟩ := f.cauchy (ε * (c * c)) hε'
        refine ⟨max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
        have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        have hmn : ¬(m < N0) := by omega
        have hnn : ¬(n < N0) := by omega
        simp only [hmn, hnn, ↓reduceIte]
        have hfm_ne : f.seq m ≠ 0 := by
          intro h0; have := hN0 m hm0; rw [h0, Q.abs_of_nonneg (Q.le_refl 0)] at this
          exact hc_pos.2 (Q.le_antisymm hc_pos.1 this)
        have hfn_ne : f.seq n ≠ 0 := by
          intro h0; have := hN0 n hn0; rw [h0, Q.abs_of_nonneg (Q.le_refl 0)] at this
          exact hc_pos.2 (Q.le_antisymm hc_pos.1 this)
        have heq : Q.inv (f.seq m) - Q.inv (f.seq n) =
            (f.seq n - f.seq m) * Q.inv (f.seq m) * Q.inv (f.seq n) := by
          simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
          have h1 : f.seq n * Q.inv (f.seq m) * Q.inv (f.seq n) = Q.inv (f.seq m) := by
            rw [Q.mul_comm (f.seq n), Q.mul_assoc, Q.mul_inv_cancel hfn_ne, Q.mul_one]
          have h2 : f.seq m * Q.inv (f.seq m) * Q.inv (f.seq n) = Q.inv (f.seq n) := by
            rw [Q.mul_inv_cancel hfm_ne, Q.one_mul]
          rw [h1, h2]
        rw [heq, Q.abs_mul, Q.abs_mul]
        have hinv_le : ∀ x : Q, x ≠ 0 → c ≤ Q.abs x → Q.abs (Q.inv x) ≤ Q.inv c := by
          intro x hx hcx
          have hx_pos : 0 < Q.abs x := Q.lt_of_lt_of_le hc_pos hcx
          have hinv_abs : Q.abs (Q.inv x) * Q.abs x = 1 := by
            rw [← Q.abs_mul, Q.inv_mul_cancel hx, Q.abs_of_nonneg Q.zero_lt_one.1]
          have hm1' := Q.mul_le_mul_of_nonneg_left hcx (Q.abs_nonneg (Q.inv x))
          rw [hinv_abs] at hm1'
          have hm2' := Q.mul_le_mul_of_nonneg_right hm1' (Q.inv_pos hc_pos).1
          rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hc_pos.2), Q.mul_one, Q.one_mul] at hm2'
          exact hm2'
        have him := hinv_le (f.seq m) hfm_ne (hN0 m hm0)
        have hin := hinv_le (f.seq n) hfn_ne (hN0 n hn0)
        have hd := hN1 n m hn1 hm1
        have hprod1 : Q.abs (f.seq n - f.seq m) * Q.abs (Q.inv (f.seq m)) ≤ (ε * (c * c)) * Q.inv c :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hd (Q.abs_nonneg _))
            (Q.mul_le_mul_of_nonneg_left him hε'.1)
        have hprod2 : Q.abs (f.seq n - f.seq m) * Q.abs (Q.inv (f.seq m)) * Q.abs (Q.inv (f.seq n)) ≤
            ((ε * (c * c)) * Q.inv c) * Q.inv c :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hprod1 (Q.abs_nonneg _))
            (Q.mul_le_mul_of_nonneg_left hin (Q.mul_nonneg hε'.1 (Q.inv_pos hc_pos).1))
        have hsimp : ((ε * (c * c)) * Q.inv c) * Q.inv c = ε := by
          rw [Q.mul_assoc ε (c * c), Q.mul_assoc c c (Q.inv c), Q.mul_inv_cancel (Ne.symm hc_pos.2),
              Q.mul_one, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hc_pos.2), Q.mul_one]
        rwa [hsimp] at hprod2 }

def le (f g : RCauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → f.seq n ≤ g.seq n + ε

theorem add_resp {f1 f2 g1 g2 : RCauchy} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    eqv (add f1 g1) (add f2 g2) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f1.seq n + g1.seq n) - (f2.seq n + g2.seq n) =
      (f1.seq n - f2.seq n) + (g1.seq n - g2.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc]
    congr 1; rw [Q.add_comm (g1.seq n), Q.add_assoc, Q.add_comm (g1.seq n)]
  change Q.abs ((f1.seq n + g1.seq n) - (f2.seq n + g2.seq n)) ≤ ε
  rw [heq]
  exact Q.le_trans (Q.abs_add _ _) (by rw [← Q.half_add_half ε]; exact Q.add_le_add h1 h2)

theorem neg_resp {f g : RCauchy} (h : eqv f g) : eqv (neg f) (neg g) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-(f.seq n) - -(g.seq n)) ≤ ε
  have heq : -(f.seq n) - -(g.seq n) = -(f.seq n - g.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [heq, Q.abs_neg]; exact hN n hn

theorem mul_resp {f1 f2 g1 g2 : RCauchy} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    eqv (mul f1 g1) (mul f2 g2) := by
  intro ε hε
  obtain ⟨Bf, hBf, hbf⟩ := f2.bounded
  obtain ⟨Bg, hBg, hbg⟩ := g1.bounded
  have hε1 : 0 < (ε / 2) * Q.inv Bg := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBg)
  have hε2 : 0 < (ε / 2) * Q.inv Bf := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBf)
  obtain ⟨N1, hN1⟩ := hf ((ε / 2) * Q.inv Bg) hε1
  obtain ⟨N2, hN2⟩ := hg ((ε / 2) * Q.inv Bf) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change Q.abs (f1.seq n * g1.seq n - f2.seq n * g2.seq n) ≤ ε
  have heq : f1.seq n * g1.seq n - f2.seq n * g2.seq n =
      (f1.seq n - f2.seq n) * g1.seq n + f2.seq n * (g1.seq n - g2.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
    rw [Q.add_assoc, ← Q.add_assoc (-(f2.seq n * g1.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [heq]
  have t1 : Q.abs ((f1.seq n - f2.seq n) * g1.seq n) ≤ ε / 2 := by
    rw [Q.abs_mul]
    calc Q.abs (f1.seq n - f2.seq n) * Q.abs (g1.seq n)
        ≤ ((ε / 2) * Q.inv Bg) * Bg :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 (Q.abs_nonneg _))
            (Q.mul_le_mul_of_nonneg_left (hbg n) hε1.1)
      _ = ε / 2 := by rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBg.2), Q.mul_one]
  have t2 : Q.abs (f2.seq n * (g1.seq n - g2.seq n)) ≤ ε / 2 := by
    rw [Q.abs_mul]
    calc Q.abs (f2.seq n) * Q.abs (g1.seq n - g2.seq n)
        ≤ Bf * ((ε / 2) * Q.inv Bf) :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_left h2 (Q.abs_nonneg _))
            (Q.mul_le_mul_of_nonneg_right (hbf n) hε2.1)
      _ = ε / 2 := by rw [Q.mul_comm Bf, Q.mul_assoc, Q.mul_comm (Q.inv Bf), Q.mul_inv_cancel (Ne.symm hBf.2), Q.mul_one]
  exact Q.le_trans (Q.abs_add _ _) (by rw [← Q.half_add_half ε]; exact Q.add_le_add t1 t2)

theorem mul_inv_cancel {f : RCauchy} (hf : ¬eqv f (ofQ 0)) : eqv (mul f (inv f)) (ofQ 1) := by
  unfold inv
  simp only [hf, ↓reduceDIte]
  let hc := not_eqv_zero_imp_pos_lb hf
  let c := Classical.choose hc
  let hc_spec := Classical.choose_spec hc
  let N0 := Classical.choose hc_spec.2
  have hc_pos : 0 < c := hc_spec.1
  have hN0 : ∀ n, N0 ≤ n → c ≤ Q.abs (f.seq n) := Classical.choose_spec hc_spec.2
  intro ε hε
  refine ⟨N0, fun n hn => ?_⟩
  have hlt : ¬(n < N0) := by omega
  change Q.abs (f.seq n * (if n < N0 then 0 else Q.inv (f.seq n)) - 1) ≤ ε
  simp only [hlt, ↓reduceIte]
  have hfn_ne : f.seq n ≠ 0 := by
    intro h0; have := hN0 n hn; rw [h0, Q.abs_of_nonneg (Q.le_refl 0)] at this
    exact hc_pos.2 (Q.le_antisymm hc_pos.1 this)
  rw [Q.mul_inv_cancel hfn_ne, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]
  exact hε.1

theorem inv_resp {f g : RCauchy} (h : eqv f g) : eqv (inv f) (inv g) := by
  by_cases hf : eqv f (ofQ 0)
  · have hg : eqv g (ofQ 0) := eqv_trans (eqv_symm h) hf
    unfold inv; simp [hf, hg]; exact eqv_refl _
  · have hg : ¬eqv g (ofQ 0) := fun hg0 => hf (eqv_trans h hg0)
    have h1 : eqv (mul (inv f) (ofQ 1)) (inv f) := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change Q.abs ((inv f).seq n * 1 - (inv f).seq n) ≤ ε
      rw [Q.mul_one, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1
    have h2 : eqv (mul (ofQ 1) (inv g)) (inv g) := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change Q.abs (1 * (inv g).seq n - (inv g).seq n) ≤ ε
      rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1
    have h3 : eqv (mul (mul (inv f) g) (inv g)) (mul (inv f) (mul g (inv g))) := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change Q.abs ((inv f).seq n * g.seq n * (inv g).seq n - (inv f).seq n * (g.seq n * (inv g).seq n)) ≤ ε
      rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1
    have h4 : eqv (mul (inv f) g) (ofQ 1) := by
      have hm := mul_resp (eqv_refl (inv f)) (eqv_symm h)
      have hc : eqv (mul (inv f) f) (mul f (inv f)) := by
        intro ε hε; refine ⟨0, fun n _ => ?_⟩
        change Q.abs ((inv f).seq n * f.seq n - f.seq n * (inv f).seq n) ≤ ε
        rw [Q.mul_comm, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1
      exact eqv_trans hm (eqv_trans hc (mul_inv_cancel hf))
    have h5 : eqv (mul (inv f) (mul g (inv g))) (inv f) :=
      eqv_trans (mul_resp (eqv_refl (inv f)) (mul_inv_cancel hg)) h1
    have h6 : eqv (mul (mul (inv f) g) (inv g)) (inv g) :=
      eqv_trans (mul_resp h4 (eqv_refl (inv g))) h2
    exact eqv_trans (eqv_symm h5) (eqv_trans (eqv_symm h3) h6)

theorem le_resp {f1 f2 g1 g2 : RCauchy} (hf : eqv f1 f2) (hg : eqv g1 g2) :
    le f1 g1 ↔ le f2 g2 := by
  have dir : ∀ {a1 a2 b1 b2 : RCauchy}, eqv a1 a2 → eqv b1 b2 → le a1 b1 → le a2 b2 := by
    intro a1 a2 b1 b2 ha hb hle ε hε
    have hε3 : 0 < ε / 3 := by
      have h3 : (0 : Q) < 3 := by
        have : (3 : Q) = 2 + 1 := by apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
        have h2 : (0 : Q) < 2 := by
          have : (2 : Q) = 1 + 1 := by apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
          rw [this]; exact Q.add_pos Q.zero_lt_one Q.zero_lt_one
        rw [this]; exact Q.add_pos h2 Q.zero_lt_one
      exact Q.mul_pos hε (Q.inv_pos h3)
    obtain ⟨N1, hN1⟩ := ha (ε / 3) hε3
    obtain ⟨N2, hN2⟩ := hb (ε / 3) hε3
    obtain ⟨N3, hN3⟩ := hle (ε / 3) hε3
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hn2 := hN2 n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
    have hn3 := hN3 n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
    have h1 : a2.seq n ≤ a1.seq n + ε / 3 := by
      rw [Q.sub_abs_le] at hn1
      have hle' := (Q.abs_le.mp hn1).2
      have := Q.add_le_add_right hle' (a1.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (ε / 3)] at this
    have h2 : b1.seq n ≤ b2.seq n + ε / 3 := by
      have hle' := (Q.abs_le.mp hn2).2
      have := Q.add_le_add_right hle' (b2.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (ε / 3)] at this
    have hsum : ε / 3 + ε / 3 + ε / 3 = ε := by
      have h3ne : (3 : Q) ≠ 0 := by
        intro h0; have := Quotient.exact h0; change QRaw.eqv (QRaw.ofNat 3) (QRaw.ofNat 0) at this
        unfold QRaw.eqv QRaw.ofNat at this; simp at this
      have h3 : (3 : Q) = 1 + 1 + 1 := by
        apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
      calc ε / 3 + ε / 3 + ε / 3
          = ε * Q.inv 3 + ε * Q.inv 3 + ε * Q.inv 3 := rfl
        _ = ε * ((1 + 1 + 1) * Q.inv 3) := by
          simp only [Q.right_distrib, Q.left_distrib, Q.one_mul]
        _ = ε * (3 * Q.inv 3) := by rw [← h3]
        _ = ε * 1 := by rw [Q.mul_inv_cancel h3ne]
        _ = ε := Q.mul_one ε
    calc a2.seq n
        ≤ a1.seq n + ε / 3 := h1
      _ ≤ (b1.seq n + ε / 3) + ε / 3 := Q.add_le_add_right hn3 _
      _ ≤ ((b2.seq n + ε / 3) + ε / 3) + ε / 3 := Q.add_le_add_right (Q.add_le_add_right h2 _) _
      _ = b2.seq n + (ε / 3 + ε / 3 + ε / 3) := by simp only [Q.add_assoc]
      _ = b2.seq n + ε := by rw [hsum]
  exact ⟨dir hf hg, dir (eqv_symm hf) (eqv_symm hg)⟩

end RCauchy

def R : Type := Quotient RCauchy.setoid

namespace R

def ofQ (q : Q) : R := Quotient.mk' (RCauchy.ofQ q)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
def ofInt (z : Int) : R := ofQ (Q.ofInt z)

instance : OfNat R n where ofNat := ofNat n
instance : Zero R where zero := ofNat 0
instance : One R where one := ofNat 1

def add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk' (RCauchy.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.add_resp ha hb))

def neg : R → R :=
  Quotient.lift (fun a => Quotient.mk' (RCauchy.neg a))
    (fun _ _ h => Quotient.sound (RCauchy.neg_resp h))

def sub (a b : R) : R := add a (neg b)

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk' (RCauchy.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.mul_resp ha hb))

noncomputable def inv : R → R :=
  Quotient.lift (fun a => Quotient.mk' (RCauchy.inv a))
    (fun _ _ h => Quotient.sound (RCauchy.inv_resp h))

noncomputable def div (a b : R) : R := mul a (inv b)

def le : R → R → Prop :=
  Quotient.lift₂ RCauchy.le (fun _ _ _ _ ha hb => propext (RCauchy.le_resp ha hb))

def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : Add R where add := add
instance : Neg R where neg := neg
instance : Sub R where sub := sub
instance : Mul R where mul := mul
noncomputable instance : Div R where div := div
instance : LE R where le := le
instance : LT R where lt := lt

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : R) : a / b = a * inv b := rfl

theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) ≤ ε
  rw [Q.add_comm (a.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) ≤ ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem zero_add (a : R) : (0 : R) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + a.seq n) - a.seq n) ≤ ε
  rw [Q.zero_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = (0 : R) := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq n + -(a.seq n)) - 0) ≤ ε
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem neg_add_cancel (a : R) : (-a) + a = (0 : R) := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq n * b.seq n) - (b.seq n * a.seq n)) ≤ ε
  rw [Q.mul_comm, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((a.seq n * b.seq n) * c.seq n) - (a.seq n * (b.seq n * c.seq n))) ≤ ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem one_mul (a : R) : (1 : R) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((1 * a.seq n) - a.seq n) ≤ ε
  rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq n * (b.seq n + c.seq n)) - (a.seq n * b.seq n + a.seq n * c.seq n)) ≤ ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ f =>
  have hf : ¬RCauchy.eqv f (RCauchy.ofQ 0) := fun h => ha (Quotient.sound h)
  exact Quotient.sound (RCauchy.mul_inv_cancel hf)

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

theorem zero_ne_one : (0 : R) ≠ (1 : R) := by
  intro h
  have heqv := Quotient.exact h
  obtain ⟨N, hN⟩ := heqv (1 / 2) (Q.half_pos Q.zero_lt_one)
  have h1 := hN N (Nat.le_refl N)
  change Q.abs ((0 : Q) - 1) ≤ (1 : Q) / 2 at h1
  have h01 : Q.abs ((0 : Q) - 1) = 1 := by
    rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg, Q.abs_of_nonneg Q.zero_lt_one.1]
  rw [h01] at h1
  have hlt : (1 : Q) / 2 < 1 := by
    have hp := Q.half_pos Q.zero_lt_one
    have hadd := Q.add_le_add_left hp.1 ((1 : Q) / 2)
    rw [Q.add_zero, Q.half_add_half] at hadd
    refine ⟨hadd, fun heq => ?_⟩
    have h2 : (1 : Q) / 2 = 0 := by
      have hhalf := Q.half_add_half (1 : Q)
      have h3 : (1 : Q) / 2 + 1 = 0 + 1 := by
        rw [Q.zero_add]; conv => lhs; arg 2; rw [← heq]
        exact hhalf
      have h4 := congrArg (fun x => x + -(1 : Q)) h3
      rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h4
    exact hp.2 h2.symm
  exact hlt.2 (Q.le_antisymm hlt.1 h1)

theorem zero_mul (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + (0 : R) * a = (0 : R) * a := by rw [← right_distrib, add_zero]
  have h2 := congrArg (fun x => x + -((0 : R) * a)) h
  simp only [add_assoc, add_neg_cancel, add_zero] at h2; exact h2

theorem mul_zero (a : R) : a * (0 : R) = 0 := by rw [mul_comm, zero_mul]

theorem neg_zero : -(0 : R) = 0 := by
  have := add_neg_cancel (0 : R); rw [zero_add] at this; exact this

theorem neg_eq_neg_one_mul (a : R) : -a = (-1 : R) * a := by
  have h : a + (-1 : R) * a = 0 := by
    calc a + (-1 : R) * a = 1 * a + (-1 : R) * a := by rw [one_mul]
      _ = (1 + (-1 : R)) * a := by rw [right_distrib]
      _ = 0 * a := by rw [add_neg_cancel]
      _ = 0 := zero_mul a
  have h2 := congrArg (fun x => (-a) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

theorem neg_neg (a : R) : -(-a) = a := by
  have h2 := congrArg (fun x => (-(-a)) + x) (neg_add_cancel a)
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2.symm

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  rw [neg_eq_neg_one_mul, left_distrib, ← neg_eq_neg_one_mul, ← neg_eq_neg_one_mul]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [neg_eq_neg_one_mul a, mul_assoc, ← neg_eq_neg_one_mul]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ f =>
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  have := Q.add_le_add_left hε.1 (f.seq n); rwa [Q.add_zero] at this

theorem le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  calc f.seq n ≤ g.seq n + ε / 2 := h1
    _ ≤ (h.seq n + ε / 2) + ε / 2 := Q.add_le_add_right h2 _
    _ = h.seq n + (ε / 2 + ε / 2) := Q.add_assoc _ _ _
    _ = h.seq n + ε := by rw [Q.half_add_half]

theorem le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab ε hε
  obtain ⟨N2, hN2⟩ := hba ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  apply Q.abs_le.mpr
  constructor
  · have h3 := Q.add_le_add_right h2 (-(g.seq n) + -ε)
    have hl : g.seq n + (-(g.seq n) + -ε) = -ε := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hr : (f.seq n + ε) + (-(g.seq n) + -ε) = f.seq n - g.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm ε, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hl, hr] at h3; exact h3
  · have h3 := Q.add_le_add_right h1 (-(g.seq n))
    have hr : (g.seq n + ε) + -(g.seq n) = ε := by
      rw [Q.add_comm (g.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hr] at h3; exact h3

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  by_cases heq : RCauchy.eqv f g
  · left; exact (RCauchy.le_resp heq (RCauchy.eqv_refl g)).mpr (le_refl (Quotient.mk' g))
  · have hfg : ¬RCauchy.eqv (RCauchy.add f (RCauchy.neg g)) (RCauchy.ofQ 0) := by
      intro h0; apply heq; intro ε hε
      obtain ⟨N, hN⟩ := h0 ε hε
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      change Q.abs ((f.seq n + -(g.seq n)) - 0) ≤ ε at this
      rwa [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero] at this
    obtain ⟨c, hc, N1, hN1⟩ := RCauchy.not_eqv_zero_imp_pos_lb hfg
    obtain ⟨N2, hN2⟩ := (RCauchy.add f (RCauchy.neg g)).cauchy (c / 2) (Q.half_pos hc)
    let N := max N1 N2
    have hN_ge : c ≤ Q.abs (f.seq N - g.seq N) := hN1 N (Nat.le_max_left _ _)
    rcases Q.le_total 0 (f.seq N - g.seq N) with hpos | hneg
    · right
      rw [Q.abs_of_nonneg hpos] at hN_ge
      intro ε hε; refine ⟨N, fun n hn => ?_⟩
      have hd := hN2 N n (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hdiff : (f.seq N - g.seq N) - (f.seq n - g.seq n) ≤ c / 2 :=
        (Q.abs_le.mp hd).2
      have hge0 : 0 ≤ f.seq n - g.seq n := by
        have h1 : c - c / 2 ≤ f.seq n - g.seq n := by
          have ha := Q.add_le_add_right hdiff ((f.seq n - g.seq n) + -(c / 2))
          have hb := Q.add_le_add_right hN_ge (-(c / 2))
          have hsimp1 : (f.seq N - g.seq N) - (f.seq n - g.seq n) + ((f.seq n - g.seq n) + -(c / 2)) =
              (f.seq N - g.seq N) + -(c / 2) := by
            rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-(f.seq n - g.seq n)), Q.neg_add_cancel, Q.zero_add]
          have hsimp2 : c / 2 + ((f.seq n - g.seq n) + -(c / 2)) = f.seq n - g.seq n := by
            rw [Q.add_comm (f.seq n - g.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          rw [hsimp1, hsimp2] at ha
          exact Q.le_trans hb ha
        have hc2 : 0 ≤ c - c / 2 := by
          have : c - c / 2 = c / 2 := by
            conv => lhs; arg 1; rw [← Q.half_add_half c]
            rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          rw [this]; exact (Q.half_pos hc).1
        exact Q.le_trans hc2 h1
      have hle_gn := Q.sub_nonneg.mp hge0
      have := Q.add_le_add_left hε.1 (f.seq n); rw [Q.add_zero] at this
      exact Q.le_trans hle_gn this
    · left
      rw [Q.abs_of_nonpos hneg] at hN_ge
      intro ε hε; refine ⟨N, fun n hn => ?_⟩
      have hd := hN2 n N (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_max_right _ _)
      have hdiff : (f.seq n - g.seq n) - (f.seq N - g.seq N) ≤ c / 2 := (Q.abs_le.mp hd).2
      have hle0 : f.seq n - g.seq n ≤ 0 := by
        have h1 : f.seq N - g.seq N ≤ -c := by
          have := Q.neg_le_neg hN_ge; rwa [Q.neg_neg] at this
        have h2 : f.seq n - g.seq n ≤ (f.seq N - g.seq N) + c / 2 := by
          have := Q.add_le_add_right hdiff (f.seq N - g.seq N)
          rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (c / 2)] at this
        have h3 : -c + c / 2 ≤ 0 := by
          have heq : -c + c / 2 = -(c / 2) := by
            conv => lhs; arg 1; arg 1; rw [← Q.half_add_half c]
            rw [Q.neg_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
          rw [heq]; have := Q.neg_le_neg (Q.half_pos hc).1; rwa [Q.neg_zero] at this
        exact Q.le_trans h2 (Q.le_trans (Q.add_le_add_right h1 _) h3)
      have hle_fn : f.seq n ≤ g.seq n := by
        have := Q.add_le_add_right hle0 (g.seq n)
        rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.zero_add] at this
      have := Q.add_le_add_left hε.1 (g.seq n); rw [Q.add_zero] at this
      exact Q.le_trans hle_fn this

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h' =>
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  change h'.seq n + f.seq n ≤ (h'.seq n + g.seq n) + ε
  rw [Q.add_assoc]; exact Q.add_le_add_left (hN n hn) (h'.seq n)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by rw [add_comm (-a), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a + -b) + b = -a := by rw [add_assoc, neg_add_cancel, add_zero]
  rwa [hl, hr] at h1

theorem sub_nonneg {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h; have h1 := add_le_add_right h a
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h; have h1 := add_le_add_right h (-a); rwa [add_neg_cancel] at h1

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  obtain ⟨Bf, hBf, hbf⟩ := f.bounded
  obtain ⟨Bg, hBg, hbg⟩ := g.bounded
  intro ε hε
  have hε1 : 0 < (ε / 2) * Q.inv Bg := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBg)
  have hε2 : 0 < (ε / 2) * Q.inv Bf := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBf)
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) * Q.inv Bg) hε1
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) * Q.inv Bf) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : -((ε / 2) * Q.inv Bg) ≤ f.seq n := by
    have hn1 : (0 : Q) ≤ f.seq n + (ε / 2) * Q.inv Bg := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have := Q.add_le_add_right hn1 (-((ε / 2) * Q.inv Bg))
    rwa [Q.zero_add, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
  have h2 : -((ε / 2) * Q.inv Bf) ≤ g.seq n := by
    have hn2 : (0 : Q) ≤ g.seq n + (ε / 2) * Q.inv Bf := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have := Q.add_le_add_right hn2 (-((ε / 2) * Q.inv Bf))
    rwa [Q.zero_add, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
  change (0 : Q) ≤ f.seq n * g.seq n + ε
  rcases Q.le_total 0 (f.seq n) with hf0 | hf0
  · rcases Q.le_total 0 (g.seq n) with hg0 | hg0
    · exact Q.le_trans (Q.mul_nonneg hf0 hg0) (by have := Q.add_le_add_left hε.1 (f.seq n * g.seq n); rwa [Q.add_zero] at this)
    · have hfn : f.seq n ≤ Bf := Q.le_trans (Q.le_abs_self _) (hbf n)
      have hgm : -(ε / 2) ≤ f.seq n * g.seq n := by
        have hm1 := Q.mul_le_mul_of_nonneg_left h2 hf0
        have hm2 : -(Bf * ((ε / 2) * Q.inv Bf)) ≤ -(f.seq n * ((ε / 2) * Q.inv Bf)) :=
          Q.neg_le_neg (Q.mul_le_mul_of_nonneg_right hfn hε2.1)
        rw [Q.mul_neg] at hm1
        have hsimp : Bf * ((ε / 2) * Q.inv Bf) = ε / 2 := by
          rw [Q.mul_comm Bf, Q.mul_assoc, Q.mul_comm (Q.inv Bf), Q.mul_inv_cancel (Ne.symm hBf.2), Q.mul_one]
        rw [hsimp] at hm2
        exact Q.le_trans hm2 hm1
      have h3 := Q.add_le_add_right hgm ε
      have h4 : 0 ≤ -(ε / 2) + ε := by
        have : -(ε / 2) + ε = ε / 2 := by
          conv => lhs; arg 2; rw [← Q.half_add_half ε]
          rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
        rw [this]; exact (Q.half_pos hε).1
      exact Q.le_trans h4 h3
  · rcases Q.le_total 0 (g.seq n) with hg0 | hg0
    · have hgn : g.seq n ≤ Bg := Q.le_trans (Q.le_abs_self _) (hbg n)
      have hfm : -(ε / 2) ≤ f.seq n * g.seq n := by
        have hm1 := Q.mul_le_mul_of_nonneg_right h1 hg0
        have hm2 : -(((ε / 2) * Q.inv Bg) * Bg) ≤ -(((ε / 2) * Q.inv Bg) * g.seq n) :=
          Q.neg_le_neg (Q.mul_le_mul_of_nonneg_left hgn hε1.1)
        rw [Q.neg_mul] at hm1
        have hsimp : ((ε / 2) * Q.inv Bg) * Bg = ε / 2 := by
          rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBg.2), Q.mul_one]
        rw [hsimp] at hm2
        exact Q.le_trans hm2 hm1
      have h3 := Q.add_le_add_right hfm ε
      have h4 : 0 ≤ -(ε / 2) + ε := by
        have : -(ε / 2) + ε = ε / 2 := by
          conv => lhs; arg 2; rw [← Q.half_add_half ε]
          rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
        rw [this]; exact (Q.half_pos hε).1
      exact Q.le_trans h4 h3
    · have hfn : 0 ≤ -(f.seq n) := by rw [← Q.neg_zero]; exact Q.neg_le_neg hf0
      have hgn : 0 ≤ -(g.seq n) := by rw [← Q.neg_zero]; exact Q.neg_le_neg hg0
      have hprod : 0 ≤ f.seq n * g.seq n := by
        have := Q.mul_nonneg hfn hgn; rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
      exact Q.le_trans hprod (by have := Q.add_le_add_left hε.1 (f.seq n * g.seq n); rwa [Q.add_zero] at this)

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) where trans := fun h1 h2 => le_trans h1 h2

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  rw [heq]; exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem lt_of_le_of_lt {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans hab hbc.1, ?_⟩
  intro heq; subst heq; exact hbc.2 (le_antisymm hbc.1 hab)

theorem lt_of_lt_of_le {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro heq; subst heq; exact hab.2 (le_antisymm hab.1 hbc)

theorem lt_trans {a b c : R} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt hab.1 hbc

instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) where trans := fun h1 h2 => lt_trans h1 h2
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) where trans := fun h1 h2 => lt_of_le_of_lt h1 h2
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) where trans := fun h1 h2 => lt_of_lt_of_le h1 h2

theorem not_le {a b : R} : ¬(a ≤ b) ↔ b < a := by
  constructor
  · intro h
    rcases le_total a b with h1 | h2
    · exact absurd h1 h
    · exact ⟨h2, fun heq => h (heq ▸ le_refl a)⟩
  · intro ⟨hba, hne⟩ hab; exact hne (le_antisymm hba hab)

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) ≤ ε; rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem ofQ_neg (p : Q) : ofQ (-p) = -(ofQ p) := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((-p) - (-p)) ≤ ε; rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p * q) - (p * q)) ≤ ε; rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε.1

instance : NatCast R where natCast := ofNat
instance : IntCast R where intCast := ofInt

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  change ofQ (Q.ofNat (m + n)) = ofQ (Q.ofNat m) + ofQ (Q.ofNat n)
  rw [← ofQ_add]
  exact congrArg ofQ (Quotient.sound (by change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp))

theorem ofInt_neg (a : Int) : ofInt (-a) = -(ofInt a) := by
  change ofQ (Q.ofInt (-a)) = -(ofQ (Q.ofInt a))
  rw [← ofQ_neg]
  exact congrArg ofQ (Quotient.sound (by change QRaw.eqv _ _; unfold QRaw.eqv QRaw.neg QRaw.ofInt; simp))

theorem ofInt_ofNat (n : Nat) : ofInt (n : Int) = ofNat n := rfl

instance : HPow R Nat R where hPow x n := Nat.rec (1 : R) (fun _ acc => acc * x) n

theorem rpow_zero (x : R) : x ^ (0 : Nat) = 1 := rfl
theorem rpow_succ (x : R) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

instance : Lean.Grind.CommRing R where
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := rpow_zero
  pow_succ := rpow_succ
  ofNat_eq_natCast := fun _ => rfl
  ofNat_succ := fun n => ofNat_add n 1
  intCast_ofNat := ofInt_ofNat
  intCast_neg := ofInt_neg
  nsmul := ⟨fun n x => ofNat n * x⟩
  zsmul := ⟨fun z x => ofInt z * x⟩
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_zsmul := fun z x => by change ofInt (-z) * x = -(ofInt z * x); rw [ofInt_neg, neg_mul]

theorem ofQ_le {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hnot
    have hlt : q < p := Q.not_le.mp hnot
    have hdiff : 0 < p - q := by
      refine ⟨Q.sub_nonneg.mpr hlt.1, ?_⟩
      intro h0
      have : q = p := by
        have := congrArg (fun x => x + q) h0
        rwa [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
      exact hlt.2 this
    obtain ⟨N, hN⟩ := h ((p - q) / 2) (Q.half_pos hdiff)
    have h1 : p ≤ q + (p - q) / 2 := hN N (Nat.le_refl N)
    have h2 : p - q ≤ (p - q) / 2 := by
      have := Q.add_le_add_right h1 (-q)
      rwa [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    have h3 : (p - q) / 2 ≤ 0 := by
      have := Q.add_le_add_right h2 (-((p - q) / 2))
      rw [Q.add_neg_cancel] at this
      have hl : (p - q) + -((p - q) / 2) = (p - q) / 2 := by
        conv => lhs; arg 1; rw [← Q.half_add_half (p - q)]
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [hl] at this
    exact (Q.half_pos hdiff).2 (Q.le_antisymm (Q.half_pos hdiff).1 h3)
  · intro h ε hε; refine ⟨0, fun _ _ => ?_⟩
    exact Q.le_trans h (by have := Q.add_le_add_left hε.1 q; rwa [Q.add_zero] at this)

theorem ofQ_lt {p q : Q} : ofQ p < ofQ q ↔ p < q := by
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨ofQ_le.mp hle, fun heq => hne (congrArg ofQ heq)⟩
  · intro ⟨hle, hne⟩
    refine ⟨ofQ_le.mpr hle, fun heq => hne (Q.le_antisymm hle (ofQ_le.mp (heq ▸ le_refl _)))⟩

theorem zero_lt_one : (0 : R) < (1 : R) := ofQ_lt.mpr Q.zero_lt_one

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have hle : 0 ≤ a + b := by rw [← add_zero (0 : R)]; exact add_le_add ha.1 hb.1
  refine ⟨hle, ?_⟩
  intro heq
  have ha0 : a ≤ 0 := by
    have := add_le_add_left hb.1 a; rw [add_zero, ← heq] at this; exact this
  exact ha.2 (le_antisymm ha.1 ha0)

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have hle : 0 ≤ a + b := by rw [← add_zero (0 : R)]; exact add_le_add ha.1 hb
  refine ⟨hle, ?_⟩
  intro heq
  have ha0 : a ≤ 0 := by
    have := add_le_add_left hb a; rw [add_zero, ← heq] at this; exact this
  exact ha.2 (le_antisymm ha.1 ha0)

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem sub_pos {a b : R} : 0 < b - a ↔ a < b := by
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨sub_nonneg.mp hle, fun heq => hne ?_⟩
    rw [heq, sub_self]
  · intro ⟨hle, hne⟩
    refine ⟨sub_nonneg.mpr hle, fun heq => hne ?_⟩
    have := congrArg (fun x => x + a) heq
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact this

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  have h1 : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel (Ne.symm ha.2)]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [← heq]
      _ = 0 := mul_zero _
  exact hb.2 h1.symm

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  rcases le_total 0 (inv a) with h | h
  · refine ⟨h, fun heq => ?_⟩
    have h1 : (1 : R) = 0 := by
      calc (1 : R) = a * inv a := (mul_inv_cancel (Ne.symm ha.2)).symm
        _ = a * 0 := by rw [← heq]
        _ = 0 := mul_zero a
    exact zero_ne_one h1.symm
  · exfalso
    have hm := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_zero, mul_inv_cancel (Ne.symm ha.2)] at hm
    exact zero_ne_one (le_antisymm zero_lt_one.1 hm)

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  rw [heq]; exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := by rw [← neg_zero]; exact neg_le_neg h
    have := mul_nonneg hn hn; rwa [neg_mul, mul_neg, neg_neg] at this

theorem two_eq_one_add_one : (2 : R) = 1 + 1 := by
  change ofQ (Q.ofNat 2) = ofQ (Q.ofNat 1) + ofQ (Q.ofNat 1)
  rw [← ofQ_add]
  exact congrArg ofQ (Quotient.sound (by change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp))

theorem two_pos : (0 : R) < (2 : R) := by rw [two_eq_one_add_one]; exact add_pos zero_lt_one zero_lt_one

theorem half_pos {a : R} (ha : 0 < a) : 0 < a / 2 := div_pos ha two_pos

theorem half_add_half (a : R) : a / 2 + a / 2 = a := by
  have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
  calc a / 2 + a / 2 = a * inv 2 + a * inv 2 := rfl
    _ = a * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul, left_distrib]
    _ = a * (2 * inv 2) := by rw [← two_eq_one_add_one]
    _ = a * 1 := by rw [mul_inv_cancel h2ne]
    _ = a := mul_one a

noncomputable def abs (a : R) : R := open Classical in if 0 ≤ a then a else -a

theorem abs_of_nonneg {a : R} (h : 0 ≤ a) : abs a = a := by unfold abs; simp [h]

theorem abs_of_nonpos {a : R} (h : a ≤ 0) : abs a = -a := by
  unfold abs; by_cases ha : 0 ≤ a
  · have h0 := le_antisymm h ha; rw [h0]; simp [le_refl, neg_zero]
  · simp [ha]

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_nonpos (not_le.mp h).1]; rw [← neg_zero]; exact neg_le_neg (not_le.mp h).1

theorem le_abs_self (a : R) : a ≤ abs a := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]; exact le_refl a
  · have hlt := (not_le.mp h).1
    rw [abs_of_nonpos hlt]; exact le_trans hlt (by rw [← neg_zero]; exact neg_le_neg hlt)

theorem neg_le_abs_self (a : R) : -a ≤ abs a := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]; exact le_trans (by have := neg_le_neg h; rwa [neg_zero] at this) h
  · rw [abs_of_nonpos (not_le.mp h).1]; exact le_refl (-a)

theorem abs_le {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h; refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h); rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos (not_le.mp ha).1]; have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_neg (a : R) : abs (-a) = abs a := by
  apply le_antisymm
  · exact abs_le.mpr ⟨neg_le_neg (le_abs_self a), neg_le_abs_self a⟩
  · have h1 := neg_le_abs_self (-a); rw [neg_neg] at h1
    have h2 := neg_le_neg (le_abs_self (-a)); rw [neg_neg] at h2
    exact abs_le.mpr ⟨h2, h1⟩

theorem abs_add (a b : R) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le.mpr
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  rw [neg_add]
  have ha := neg_le_neg (neg_le_abs_self a); rw [neg_neg] at ha
  have hb := neg_le_neg (neg_le_abs_self b); rw [neg_neg] at hb
  exact add_le_add ha hb

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have h : b - a = -(a - b) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem abs_sub_le (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [h]; exact abs_add _ _

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hbl := (not_le.mp hb).1
    have hbn : 0 ≤ -b := by rw [← neg_zero]; exact neg_le_neg hbl
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha hbn); rwa [mul_neg, neg_neg, neg_zero] at this
    rw [abs_of_nonneg ha, abs_of_nonpos hbl, abs_of_nonpos hab, mul_neg]
  · have hal := (not_le.mp ha).1
    have han : 0 ≤ -a := by rw [← neg_zero]; exact neg_le_neg hal
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg han hb); rwa [neg_mul, neg_neg, neg_zero] at this
    rw [abs_of_nonpos hal, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have hal := (not_le.mp ha).1; have hbl := (not_le.mp hb).1
    have han : 0 ≤ -a := by rw [← neg_zero]; exact neg_le_neg hal
    have hbn : 0 ≤ -b := by rw [← neg_zero]; exact neg_le_neg hbl
    have hab : 0 ≤ a * b := by
      have := mul_nonneg han hbn; rwa [neg_mul, mul_neg, neg_neg] at this
    rw [abs_of_nonpos hal, abs_of_nonpos hbl, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]

noncomputable def rmin (a b : R) : R := open Classical in if a ≤ b then a else b
noncomputable def rmax (a b : R) : R := open Classical in if a ≤ b then b else a

theorem rmin_le_left (a b : R) : rmin a b ≤ a := by
  unfold rmin; split; exact le_refl a; exact (not_le.mp ‹_›).1

theorem rmin_le_right (a b : R) : rmin a b ≤ b := by
  unfold rmin; split; assumption; exact le_refl b

theorem le_rmin {a b c : R} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ rmin a b := by
  unfold rmin; split; exact h1; exact h2

theorem lt_rmin {a b c : R} (h1 : c < a) (h2 : c < b) : c < rmin a b := by
  unfold rmin; split; exact h1; exact h2

theorem le_rmax_left (a b : R) : a ≤ rmax a b := by
  unfold rmax; split; assumption; exact le_refl a

theorem le_rmax_right (a b : R) : b ≤ rmax a b := by
  unfold rmax; split; exact le_refl b; exact (not_le.mp ‹_›).1

theorem rmax_le {a b c : R} (h1 : a ≤ c) (h2 : b ≤ c) : rmax a b ≤ c := by
  unfold rmax; split; exact h2; exact h1

theorem approx_Q (x : R) {ε : Q} (hε : 0 < ε) : ∃ q : Q, abs (x - ofQ q) ≤ ofQ ε := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨N, hN⟩ := f.cauchy ε hε
  refine ⟨f.seq N, abs_le.mpr ⟨?_, ?_⟩⟩
  · intro δ hδ; refine ⟨N, fun n hn => ?_⟩
    change -ε ≤ (f.seq n + -(f.seq N)) + δ
    have h1 := (Q.abs_le.mp (hN n N hn (Nat.le_refl N))).1
    exact Q.le_trans h1 (by have := Q.add_le_add_left hδ.1 (f.seq n - f.seq N); rwa [Q.add_zero] at this)
  · intro δ hδ; refine ⟨N, fun n hn => ?_⟩
    change f.seq n + -(f.seq N) ≤ ε + δ
    have h1 := (Q.abs_le.mp (hN n N hn (Nat.le_refl N))).2
    exact Q.le_trans h1 (by have := Q.add_le_add_left hδ.1 ε; rwa [Q.add_zero] at this)

theorem exists_Q_pos_le {ε : R} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ ofQ q ≤ ε := by
  induction ε using Quotient.ind with | _ f =>
  have hne : ¬RCauchy.eqv f (RCauchy.ofQ 0) := fun h => hε.2 (Quotient.sound h).symm
  obtain ⟨c, hc, N1, hN1⟩ := RCauchy.not_eqv_zero_imp_pos_lb hne
  obtain ⟨N2, hN2⟩ := hε.1 (c / 2) (Q.half_pos hc)
  refine ⟨c / 2, Q.half_pos hc, ?_⟩
  intro δ hδ; refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 : (0 : Q) ≤ f.seq n + c / 2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hfpos : 0 ≤ f.seq n := by
    apply Classical.byContradiction; intro hneg
    have hlt := (Q.not_le.mp hneg).1
    rw [Q.abs_of_nonpos hlt] at h1
    have hf_le : f.seq n ≤ -c := by have := Q.neg_le_neg h1; rwa [Q.neg_neg] at this
    have hsum := Q.add_le_add_right hf_le (c / 2)
    have h3 : (0 : Q) ≤ -c + c / 2 := Q.le_trans h2 hsum
    have heq : -c + c / 2 = -(c / 2) := by
      conv => lhs; arg 1; arg 1; rw [← Q.half_add_half c]
      rw [Q.neg_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [heq] at h3
    have h4 := Q.neg_le_neg h3; rw [Q.neg_neg, Q.neg_zero] at h4
    exact (Q.half_pos hc).2 (Q.le_antisymm (Q.half_pos hc).1 h4)
  rw [Q.abs_of_nonneg hfpos] at h1
  have hc2 : c / 2 ≤ c := by
    have := Q.add_le_add_left (Q.half_pos hc).1 (c / 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  exact Q.le_trans hc2 (Q.le_trans h1 (by have := Q.add_le_add_left hδ.1 (f.seq n); rwa [Q.add_zero] at this))

theorem archimedean (x : R) : ∃ n : Nat, x ≤ ofNat n := by
  obtain ⟨q, hq⟩ := approx_Q x Q.zero_lt_one
  obtain ⟨n, hn⟩ := Q.archimedean q
  refine ⟨n + 1, ?_⟩
  have h1 : x ≤ ofQ q + 1 := by
    have := add_le_add_right (abs_le.mp hq).2 (ofQ q)
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this
    exact this
  have h2 : ofQ q + 1 ≤ ofNat (n + 1) := by
    change ofQ q + ofQ (Q.ofNat 1) ≤ ofQ (Q.ofNat (n + 1))
    rw [← ofQ_add]; apply ofQ_le.mpr
    have hsum : Q.ofNat n + Q.ofNat 1 = Q.ofNat (n + 1) := by
      apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
    rw [← hsum]; exact Q.add_le_add_right hn 1
  exact le_trans h1 h2

def pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pow x n := by
  induction n with
  | zero => exact zero_lt_one.1
  | succ k ih => exact mul_nonneg ih hx

theorem pow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < pow x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

theorem two_pow_ge (n : Nat) : ofNat (n + 1) ≤ pow 2 n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have hstep : ofNat (k + 2) ≤ ofNat (k + 1) + ofNat (k + 1) := by
      change ofQ (Q.ofNat (k + 2)) ≤ ofQ (Q.ofNat (k + 1)) + ofQ (Q.ofNat (k + 1))
      rw [← ofQ_add]; apply ofQ_le.mpr
      change QRaw.le (QRaw.ofNat (k + 2)) (QRaw.add (QRaw.ofNat (k + 1)) (QRaw.ofNat (k + 1)))
      unfold QRaw.le QRaw.add QRaw.ofNat; simp; omega
    have h2 : ofNat (k + 1) + ofNat (k + 1) = ofNat (k + 1) * 2 := by
      rw [two_eq_one_add_one, left_distrib, mul_one]
    calc ofNat (k + 2) ≤ ofNat (k + 1) * 2 := by rw [← h2]; exact hstep
      _ ≤ pow 2 k * 2 := mul_le_mul_of_nonneg_right ih two_pos.1

theorem exists_pow_half_le {ε : R} (hε : 0 < ε) (B : R) :
    ∃ n : Nat, B / pow 2 n ≤ ε := by
  obtain ⟨n, hn⟩ := archimedean (B / ε)
  refine ⟨n, ?_⟩
  have hle : B / ε ≤ pow 2 n := by
    have hn1 : ofNat n ≤ ofNat (n + 1) := by
      apply ofQ_le.mpr; change QRaw.le (QRaw.ofNat n) (QRaw.ofNat (n + 1))
      unfold QRaw.le QRaw.ofNat; simp; omega
    exact le_trans hn (le_trans hn1 (two_pow_ge n))
  have h2p := pow_pos two_pos n
  have hm := mul_le_mul_of_nonneg_right hle hε.1
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (Ne.symm hε.2), mul_one] at hm
  have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos h2p).1
  rw [mul_comm (pow 2 n) ε, mul_assoc, mul_inv_cancel (Ne.symm h2p.2), mul_one] at hm2
  exact hm2

theorem cauchy_complete (s : Nat → R)
    (hs : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (s m - s n) ≤ ε) :
    ∃ L : R, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (s n - L) ≤ ε := by
  have hq : ∀ n : Nat, ∃ q : Q, abs (s n - ofQ q) ≤ ofQ (Q.inv (Q.ofNat (n + 1))) := by
    intro n
    have hnpos : (0 : Q) < Q.ofNat (n + 1) := by
      refine ⟨?_, ?_⟩
      · change QRaw.le (QRaw.ofNat 0) (QRaw.ofNat (n + 1)); unfold QRaw.le QRaw.ofNat; simp; omega
      · intro h; have := Quotient.exact h; change QRaw.eqv (QRaw.ofNat 0) (QRaw.ofNat (n + 1)) at this
        unfold QRaw.eqv QRaw.ofNat at this; simp at this; omega
    exact approx_Q (s n) (Q.inv_pos hnpos)
  let qseq : Nat → Q := fun n => Classical.choose (hq n)
  have hqspec : ∀ n : Nat, abs (s n - ofQ (qseq n)) ≤ ofQ (Q.inv (Q.ofNat (n + 1))) :=
    fun n => Classical.choose_spec (hq n)
  have h3pos : (0 : Q) < 3 := by
    have h2 : (0 : Q) < 2 := by
      have : (2 : Q) = 1 + 1 := by apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
      rw [this]; exact Q.add_pos Q.zero_lt_one Q.zero_lt_one
    have : (3 : Q) = 2 + 1 := by apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
    rw [this]; exact Q.add_pos h2 Q.zero_lt_one
  have hinv_mono : ∀ a b : Nat, a ≤ b → Q.inv (Q.ofNat (b + 1)) ≤ Q.inv (Q.ofNat (a + 1)) := by
    intro a b hab
    have ha : (0 : Q) < Q.ofNat (a + 1) := by
      refine ⟨?_, ?_⟩
      · change QRaw.le (QRaw.ofNat 0) (QRaw.ofNat (a + 1)); unfold QRaw.le QRaw.ofNat; simp; omega
      · intro h; have := Quotient.exact h; change QRaw.eqv (QRaw.ofNat 0) (QRaw.ofNat (a + 1)) at this
        unfold QRaw.eqv QRaw.ofNat at this; simp at this; omega
    have hb : (0 : Q) < Q.ofNat (b + 1) := by
      refine ⟨?_, ?_⟩
      · change QRaw.le (QRaw.ofNat 0) (QRaw.ofNat (b + 1)); unfold QRaw.le QRaw.ofNat; simp; omega
      · intro h; have := Quotient.exact h; change QRaw.eqv (QRaw.ofNat 0) (QRaw.ofNat (b + 1)) at this
        unfold QRaw.eqv QRaw.ofNat at this; simp at this; omega
    have hle : Q.ofNat (a + 1) ≤ Q.ofNat (b + 1) := by
      change QRaw.le (QRaw.ofNat (a + 1)) (QRaw.ofNat (b + 1)); unfold QRaw.le QRaw.ofNat; simp; omega
    have hm1 := Q.mul_le_mul_of_nonneg_left hle (Q.inv_pos ha).1
    rw [Q.inv_mul_cancel (Ne.symm ha.2)] at hm1
    have hm2 := Q.mul_le_mul_of_nonneg_right hm1 (Q.inv_pos hb).1
    rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hb.2), Q.mul_one] at hm2
    exact hm2
  have hqcauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (qseq m - qseq n) ≤ ε := by
    intro ε hε
    have hε3 : 0 < ε / 3 := Q.mul_pos hε (Q.inv_pos h3pos)
    obtain ⟨N1, hN1⟩ := hs (ofQ (ε / 3)) (ofQ_lt.mpr hε3)
    obtain ⟨N2, _, hN2⟩ := Q.exists_inv_nat_lt hε3
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have h3sum : ε / 3 + ε / 3 + ε / 3 = ε := by
      have h3ne : (3 : Q) ≠ 0 := Ne.symm h3pos.2
      have h3 : (3 : Q) = 1 + 1 + 1 := by
        apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
      calc ε / 3 + ε / 3 + ε / 3 = ε * ((1 + 1 + 1) * Q.inv 3) := by
            simp only [Q.div_eq_mul_inv, Q.right_distrib, Q.left_distrib, Q.one_mul]
        _ = ε * (3 * Q.inv 3) := by rw [← h3]
        _ = ε := by rw [Q.mul_inv_cancel h3ne, Q.mul_one]
    have hRle : abs (ofQ (qseq m) - ofQ (qseq n)) ≤ ofQ ε := by
      have h1 := le_trans (hqspec m) (ofQ_le.mpr (Q.le_trans (hinv_mono N2 m hm2) hN2))
      have h2 := hN1 m n hm1 hn1
      have h3 := le_trans (hqspec n) (ofQ_le.mpr (Q.le_trans (hinv_mono N2 n hn2) hN2))
      rw [abs_sub_comm] at h1
      calc abs (ofQ (qseq m) - ofQ (qseq n))
          ≤ abs (ofQ (qseq m) - s m) + abs (s m - ofQ (qseq n)) := abs_sub_le _ _ _
        _ ≤ abs (ofQ (qseq m) - s m) + (abs (s m - s n) + abs (s n - ofQ (qseq n))) :=
            add_le_add_left (abs_sub_le _ _ _) _
        _ ≤ ofQ (ε / 3) + (ofQ (ε / 3) + ofQ (ε / 3)) := add_le_add h1 (add_le_add h2 h3)
        _ = ofQ ε := by rw [← add_assoc, ← ofQ_add, ← ofQ_add, h3sum]
    have h1 : qseq m - qseq n ≤ ε := by
      have h := (abs_le.mp hRle).2
      rw [sub_eq_add_neg, ← ofQ_neg, ← ofQ_add] at h
      exact ofQ_le.mp h
    have h2 : -ε ≤ qseq m - qseq n := by
      have h := (abs_le.mp hRle).1
      rw [sub_eq_add_neg, ← ofQ_neg, ← ofQ_neg, ← ofQ_add] at h
      exact ofQ_le.mp h
    exact Q.abs_le.mpr ⟨h2, h1⟩
  let Lc : RCauchy := ⟨qseq, hqcauchy⟩
  let L : R := Quotient.mk' Lc
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨qε, hqε_pos, hqε_le⟩ := exists_Q_pos_le hε
  have hε3 : 0 < qε / 3 := Q.mul_pos hqε_pos (Q.inv_pos h3pos)
  obtain ⟨N1, hN1⟩ := hqcauchy (qε / 3) hε3
  obtain ⟨N2, _, hN2⟩ := Q.exists_inv_nat_lt hε3
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : abs (s n - ofQ (qseq n)) ≤ ofQ (qε / 3) :=
    le_trans (hqspec n) (ofQ_le.mpr (Q.le_trans (hinv_mono N2 n hn2) hN2))
  have h2 : abs (ofQ (qseq n) - L) ≤ ofQ (qε / 3) := by
    apply abs_le.mpr
    constructor
    · intro δ hδ; refine ⟨N1, fun k hk => ?_⟩
      change -(qε / 3) ≤ (qseq n + -(qseq k)) + δ
      have hk' := (Q.abs_le.mp (hN1 n k hn1 hk)).1
      exact Q.le_trans hk' (by have := Q.add_le_add_left hδ.1 (qseq n - qseq k); rwa [Q.add_zero] at this)
    · intro δ hδ; refine ⟨N1, fun k hk => ?_⟩
      change qseq n + -(qseq k) ≤ qε / 3 + δ
      have hk' := (Q.abs_le.mp (hN1 n k hn1 hk)).2
      exact Q.le_trans hk' (by have := Q.add_le_add_left hδ.1 (qε / 3); rwa [Q.add_zero] at this)
  have h23 : qε / 3 + qε / 3 ≤ qε := by
    have h3ne : (3 : Q) ≠ 0 := Ne.symm h3pos.2
    have h3 : (3 : Q) = 1 + 1 + 1 := by
      apply Quotient.sound; change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp
    have hsum : qε / 3 + qε / 3 + qε / 3 = qε := by
      calc qε / 3 + qε / 3 + qε / 3 = qε * ((1 + 1 + 1) * Q.inv 3) := by
            simp only [Q.div_eq_mul_inv, Q.right_distrib, Q.left_distrib, Q.one_mul]
        _ = qε * (3 * Q.inv 3) := by rw [← h3]
        _ = qε := by rw [Q.mul_inv_cancel h3ne, Q.mul_one]
    calc qε / 3 + qε / 3
        = (qε / 3 + qε / 3) + 0 := (Q.add_zero _).symm
      _ ≤ (qε / 3 + qε / 3) + qε / 3 := Q.add_le_add_left hε3.1 _
      _ = qε := hsum
  calc abs (s n - L)
      ≤ abs (s n - ofQ (qseq n)) + abs (ofQ (qseq n) - L) := abs_sub_le _ _ _
    _ ≤ ofQ (qε / 3) + ofQ (qε / 3) := add_le_add h1 h2
    _ = ofQ (qε / 3 + qε / 3) := (ofQ_add _ _).symm
    _ ≤ ofQ qε := ofQ_le.mpr h23
    _ ≤ ε := hqε_le

theorem nested_intervals (a b : Nat → R)
    (ha_mono : ∀ n, a n ≤ a (n + 1))
    (hb_mono : ∀ n, b (n + 1) ≤ b n)
    (hab : ∀ n, a n ≤ b n)
    (hshrink : ∀ ε : R, 0 < ε → ∃ n : Nat, b n - a n ≤ ε) :
    ∃ c : R, ∀ n : Nat, a n ≤ c ∧ c ≤ b n := by
  have ha_le : ∀ m n, m ≤ n → a m ≤ a n := by
    intro m n hmn; induction n with
    | zero => have hm0 : m = 0 := by omega
              rw [hm0]; exact le_refl _
    | succ k ih =>
      by_cases hmk : m ≤ k
      · exact le_trans (ih hmk) (ha_mono k)
      · have hmk1 : m = k + 1 := by omega
        rw [hmk1]; exact le_refl _
  have hb_le : ∀ m n, m ≤ n → b n ≤ b m := by
    intro m n hmn; induction n with
    | zero => have hm0 : m = 0 := by omega
              rw [hm0]; exact le_refl _
    | succ k ih =>
      by_cases hmk : m ≤ k
      · exact le_trans (hb_mono k) (ih hmk)
      · have hmk1 : m = k + 1 := by omega
        rw [hmk1]; exact le_refl _
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (a m - a n) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hshrink ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hm_ge : a N ≤ a m := ha_le N m hm
    have hm_le : a m ≤ b N := le_trans (hab m) (hb_le N m hm)
    have hn_ge : a N ≤ a n := ha_le N n hn
    have hn_le : a n ≤ b N := le_trans (hab n) (hb_le N n hn)
    apply abs_le.mpr
    constructor
    · have h1 : a N - b N ≤ a m - a n := add_le_add hm_ge (neg_le_neg hn_le)
      have h2 : -(b N - a N) = a N - b N := by
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [← h2] at h1
      exact le_trans (neg_le_neg hN) h1
    · have h1 : a m - a n ≤ b N - a N := add_le_add hm_le (neg_le_neg hn_ge)
      exact le_trans h1 hN
  obtain ⟨c, hc⟩ := cauchy_complete a hcauchy
  refine ⟨c, fun n => ⟨?_, ?_⟩⟩
  · apply Classical.byContradiction; intro hnot
    have hlt := not_le.mp hnot
    have hdiff : 0 < a n - c := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := hc ((a n - c) / 2) (half_pos hdiff)
    let k := max n N
    have hk_ge : a n ≤ a k := ha_le n k (Nat.le_max_left _ _)
    have hck : a k - c ≤ (a n - c) / 2 := (abs_le.mp (hN k (Nat.le_max_right _ _))).2
    have h1 : a n - c ≤ (a n - c) / 2 := le_trans (add_le_add_right hk_ge (-c)) hck
    have h2 : (a n - c) / 2 ≤ 0 := by
      have := add_le_add_right h1 (-((a n - c) / 2))
      rw [add_neg_cancel] at this
      have hl : (a n - c) + -((a n - c) / 2) = (a n - c) / 2 := by
        conv => lhs; arg 1; rw [← half_add_half (a n - c)]
        rw [add_assoc, add_neg_cancel, add_zero]
      rwa [hl] at this
    exact (half_pos hdiff).2 (le_antisymm (half_pos hdiff).1 h2)
  · apply Classical.byContradiction; intro hnot
    have hlt := not_le.mp hnot
    have hdiff : 0 < c - b n := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := hc ((c - b n) / 2) (half_pos hdiff)
    let k := max n N
    have hk_le : a k ≤ b n := le_trans (hab k) (hb_le n k (Nat.le_max_left _ _))
    have hck : c - a k ≤ (c - b n) / 2 := by
      have h := hN k (Nat.le_max_right _ _)
      rw [abs_sub_comm] at h; exact (abs_le.mp h).2
    have h1 : c - b n ≤ (c - b n) / 2 := le_trans (add_le_add_left (neg_le_neg hk_le) c) hck
    have h2 : (c - b n) / 2 ≤ 0 := by
      have := add_le_add_right h1 (-((c - b n) / 2))
      rw [add_neg_cancel] at this
      have hl : (c - b n) + -((c - b n) / 2) = (c - b n) / 2 := by
        conv => lhs; arg 1; rw [← half_add_half (c - b n)]
        rw [add_assoc, add_neg_cancel, add_zero]
      rwa [hl] at this
    exact (half_pos hdiff).2 (le_antisymm (half_pos hdiff).1 h2)

theorem sqrt_exists {x : R} (hx : 0 ≤ x) : ∃ y : R, 0 ≤ y ∧ y * y = x := by
  let B := rmax 1 x
  have hB1 : 1 ≤ B := le_rmax_left 1 x
  have hBx : x ≤ B := le_rmax_right 1 x
  have hB0 : 0 ≤ B := le_trans zero_lt_one.1 hB1
  have hBsq : x ≤ B * B := by
    calc x ≤ B := hBx
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * B := mul_le_mul_of_nonneg_left hB1 hB0
  let step : R × R → R × R := fun p =>
    open Classical in
    let m := (p.1 + p.2) / 2
    if m * m ≤ x then (m, p.2) else (p.1, m)
  let seq : Nat → R × R := fun n => Nat.rec (0, B) (fun _ p => step p) n
  have hinv : ∀ n, 0 ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧
      (seq n).1 * (seq n).1 ≤ x ∧ x ≤ (seq n).2 * (seq n).2 ∧
      (seq n).2 - (seq n).1 = B / pow 2 n := by
    intro n; induction n with
    | zero =>
      refine ⟨le_refl 0, hB0, ?_, hBsq, ?_⟩
      · change (0 : R) * 0 ≤ x; rw [zero_mul]; exact hx
      · change B - 0 = B / 1
        rw [sub_eq_add_neg, neg_zero, add_zero, div_eq_mul_inv]
        have hinv1 : inv 1 = 1 := by
          have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
        rw [hinv1, mul_one]
    | succ k ih =>
      obtain ⟨h0, hle, hlo, hhi, hlen⟩ := ih
      change 0 ≤ (step (seq k)).1 ∧ (step (seq k)).1 ≤ (step (seq k)).2 ∧
        (step (seq k)).1 * (step (seq k)).1 ≤ x ∧ x ≤ (step (seq k)).2 * (step (seq k)).2 ∧
        (step (seq k)).2 - (step (seq k)).1 = B / pow 2 (k + 1)
      unfold step; dsimp only
      have ham : (seq k).1 ≤ ((seq k).1 + (seq k).2) / 2 := by
        have h1 : (seq k).1 + (seq k).1 ≤ (seq k).1 + (seq k).2 := add_le_add_left hle (seq k).1
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
        have hl : ((seq k).1 + (seq k).1) * inv 2 = (seq k).1 := by
          rw [right_distrib]; exact half_add_half _
        rwa [hl] at h2
      have hmb : ((seq k).1 + (seq k).2) / 2 ≤ (seq k).2 := by
        have h1 : (seq k).1 + (seq k).2 ≤ (seq k).2 + (seq k).2 := add_le_add_right hle (seq k).2
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
        have hr : ((seq k).2 + (seq k).2) * inv 2 = (seq k).2 := by
          rw [right_distrib]; exact half_add_half _
        rwa [hr] at h2
      have hhalf_len : ((seq k).2 - (seq k).1) / 2 = B / pow 2 (k + 1) := by
        rw [hlen, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        congr 1
        have hp := pow_pos two_pos k
        have hne1 : pow 2 k ≠ 0 := Ne.symm hp.2
        have hne2 : (2 : R) ≠ 0 := Ne.symm two_pos.2
        have hne12 : pow 2 k * 2 ≠ 0 := Ne.symm (mul_pos hp two_pos).2
        have hmul : (pow 2 k * 2) * (inv (pow 2 k) * inv 2) = 1 := by
          calc (pow 2 k * 2) * (inv (pow 2 k) * inv 2)
              = (pow 2 k * inv (pow 2 k)) * (2 * inv 2) := by
                rw [mul_assoc, ← mul_assoc 2, mul_comm 2 (inv (pow 2 k)), mul_assoc, ← mul_assoc (pow 2 k)]
            _ = 1 * 1 := by rw [mul_inv_cancel hne1, mul_inv_cancel hne2]
            _ = 1 := mul_one 1
        have := congrArg (fun z => inv (pow 2 k * 2) * z) hmul
        rwa [← mul_assoc, inv_mul_cancel hne12, one_mul, mul_one] at this
      by_cases hm : ((seq k).1 + (seq k).2) / 2 * (((seq k).1 + (seq k).2) / 2) ≤ x
      · simp only [hm, ↓reduceIte]
        refine ⟨le_trans h0 ham, hmb, ?_, hhi, ?_⟩
        · trivial
        have hdiff : (seq k).2 - ((seq k).1 + (seq k).2) / 2 = ((seq k).2 - (seq k).1) / 2 := by
          have : (seq k).2 - ((seq k).1 + (seq k).2) / 2 = ((seq k).2 / 2 + (seq k).2 / 2) - ((seq k).1 / 2 + (seq k).2 / 2) := by
            rw [half_add_half (seq k).2, div_eq_mul_inv, right_distrib]; rfl
          rw [this, sub_eq_add_neg, neg_add, add_assoc, add_comm ((seq k).2 / 2) (-((seq k).1 / 2) + -((seq k).2 / 2)),
              add_assoc, neg_add_cancel, add_zero]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, right_distrib, neg_mul]
        rw [hdiff, hhalf_len]
      · simp only [hm, ↓reduceIte]
        have hgt := (not_le.mp hm).1
        refine ⟨h0, ham, hlo, hgt, ?_⟩
        have hdiff : ((seq k).1 + (seq k).2) / 2 - (seq k).1 = ((seq k).2 - (seq k).1) / 2 := by
          have : ((seq k).1 + (seq k).2) / 2 - (seq k).1 = ((seq k).1 / 2 + (seq k).2 / 2) - ((seq k).1 / 2 + (seq k).1 / 2) := by
            rw [half_add_half (seq k).1, div_eq_mul_inv, right_distrib]; rfl
          rw [this, sub_eq_add_neg, neg_add, add_comm ((seq k).1 / 2) ((seq k).2 / 2), add_assoc,
              ← add_assoc ((seq k).1 / 2), add_neg_cancel, zero_add]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, right_distrib, neg_mul]
        rw [hdiff, hhalf_len]
  have ha_mono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 := by
    intro n; change (seq n).1 ≤ (step (seq n)).1; unfold step; dsimp only
    split
    · have hle := (hinv n).2.1
      have h1 := add_le_add_left hle (seq n).1
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
      have hl : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by rw [right_distrib]; exact half_add_half _
      rwa [hl] at h2
    · exact le_refl _
  have hb_mono : ∀ n, (seq (n + 1)).2 ≤ (seq n).2 := by
    intro n; change (step (seq n)).2 ≤ (seq n).2; unfold step; dsimp only
    split
    · exact le_refl _
    · have hle := (hinv n).2.1
      have h1 := add_le_add_right hle (seq n).2
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
      have hr : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by rw [right_distrib]; exact half_add_half _
      rwa [hr] at h2
  have hshrink : ∀ ε : R, 0 < ε → ∃ n : Nat, (seq n).2 - (seq n).1 ≤ ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_half_le hε B
    exact ⟨n, by rw [(hinv n).2.2.2.2]; exact hn⟩
  obtain ⟨y, hy⟩ := nested_intervals (fun n => (seq n).1) (fun n => (seq n).2) ha_mono hb_mono
    (fun n => (hinv n).2.1) hshrink
  have hy0 : 0 ≤ y := le_trans (hinv 0).1 (hy 0).1
  refine ⟨y, hy0, ?_⟩
  apply le_antisymm
  · apply Classical.byContradiction; intro hnot
    have hdiff : 0 < y * y - x := sub_pos.mpr (not_le.mp hnot)
    have h2B : 0 < 2 * B := mul_pos two_pos (lt_of_lt_of_le zero_lt_one hB1)
    obtain ⟨n, hn⟩ := hshrink ((y * y - x) / (2 * B + 1)) (div_pos hdiff (add_pos h2B zero_lt_one))
    have hyn : y ≤ (seq n).2 := (hy n).2
    have han : (seq n).1 ≤ y := (hy n).1
    have hdiff_sq : y * y - (seq n).1 * (seq n).1 ≤ (2 * B) * ((seq n).2 - (seq n).1) := by
      have heq : y * y - (seq n).1 * (seq n).1 = (y + (seq n).1) * (y - (seq n).1) := by
        simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg]
        rw [neg_add, add_assoc, ← add_assoc ((seq n).1 * y), mul_comm (seq n).1 y, add_neg_cancel, zero_add]
      rw [heq]
      have h1 : y + (seq n).1 ≤ 2 * B := by
        have hyB : y ≤ B := (hy 0).2
        have haB : (seq n).1 ≤ B := le_trans han hyB
        rw [two_eq_one_add_one, right_distrib, one_mul]; exact add_le_add hyB haB
      have h2 : y - (seq n).1 ≤ (seq n).2 - (seq n).1 := add_le_add_right hyn (-(seq n).1)
      have h0 : 0 ≤ y - (seq n).1 := sub_nonneg.mpr han
      exact le_trans (mul_le_mul_of_nonneg_right h1 h0) (mul_le_mul_of_nonneg_left h2 h2B.1)
    have hlt1 : (2 * B) * ((seq n).2 - (seq n).1) < y * y - x := by
      have hle1 := mul_le_mul_of_nonneg_left hn h2B.1
      have hlt2 : 2 * B < 2 * B + 1 :=
        ⟨by have := add_le_add_left zero_lt_one.1 (2 * B); rwa [add_zero] at this, fun heq => by
          have := congrArg (fun z => z + -(2 * B)) heq
          rw [add_neg_cancel, add_comm (2 * B), add_assoc, add_neg_cancel, add_zero] at this
          exact zero_ne_one this⟩
      have hlt3 := mul_lt_mul_of_pos_right hlt2 (div_pos hdiff (add_pos h2B zero_lt_one))
      have hr : (2 * B + 1) * ((y * y - x) / (2 * B + 1)) = y * y - x := by
        rw [div_eq_mul_inv, mul_comm (y * y - x), ← mul_assoc,
            mul_inv_cancel (Ne.symm (add_pos h2B zero_lt_one).2), one_mul]
      rw [hr] at hlt3
      exact lt_of_le_of_lt hle1 hlt3
    have hcontra : y * y - x < y * y - x := by
      have hge : y * y - x ≤ y * y - (seq n).1 * (seq n).1 :=
        add_le_add_left (neg_le_neg (hinv n).2.2.1) (y * y)
      exact lt_of_le_of_lt (le_trans hge hdiff_sq) hlt1
    exact hcontra.2 rfl
  · apply Classical.byContradiction; intro hnot
    have hdiff : 0 < x - y * y := sub_pos.mpr (not_le.mp hnot)
    have h2B : 0 < 2 * B := mul_pos two_pos (lt_of_lt_of_le zero_lt_one hB1)
    obtain ⟨n, hn⟩ := hshrink ((x - y * y) / (2 * B + 1)) (div_pos hdiff (add_pos h2B zero_lt_one))
    have hyn : y ≤ (seq n).2 := (hy n).2
    have han : (seq n).1 ≤ y := (hy n).1
    have hdiff_sq : (seq n).2 * (seq n).2 - y * y ≤ (2 * B) * ((seq n).2 - (seq n).1) := by
      have heq : (seq n).2 * (seq n).2 - y * y = ((seq n).2 + y) * ((seq n).2 - y) := by
        simp only [sub_eq_add_neg, left_distrib, right_distrib, mul_neg]
        rw [neg_add, add_assoc, ← add_assoc (y * (seq n).2), mul_comm y (seq n).2, add_neg_cancel, zero_add]
      rw [heq]
      have h1 : (seq n).2 + y ≤ 2 * B := by
        have hyB : y ≤ B := (hy 0).2
        have hbB : (seq n).2 ≤ B := by
          have hb_le : ∀ k, (seq k).2 ≤ B := by
            intro k; induction k with
            | zero => exact le_refl B
            | succ j ihj => exact le_trans (hb_mono j) ihj
          exact hb_le n
        rw [two_eq_one_add_one, right_distrib, one_mul]; exact add_le_add hbB hyB
      have h2 : (seq n).2 - y ≤ (seq n).2 - (seq n).1 := add_le_add_left (neg_le_neg han) (seq n).2
      have h0 : 0 ≤ (seq n).2 - y := sub_nonneg.mpr hyn
      exact le_trans (mul_le_mul_of_nonneg_right h1 h0) (mul_le_mul_of_nonneg_left h2 h2B.1)
    have hlt1 : (2 * B) * ((seq n).2 - (seq n).1) < x - y * y := by
      have hle1 := mul_le_mul_of_nonneg_left hn h2B.1
      have hlt2 : 2 * B < 2 * B + 1 :=
        ⟨by have := add_le_add_left zero_lt_one.1 (2 * B); rwa [add_zero] at this, fun heq => by
          have := congrArg (fun z => z + -(2 * B)) heq
          rw [add_neg_cancel, add_comm (2 * B), add_assoc, add_neg_cancel, add_zero] at this
          exact zero_ne_one this⟩
      have hlt3 := mul_lt_mul_of_pos_right hlt2 (div_pos hdiff (add_pos h2B zero_lt_one))
      have hr : (2 * B + 1) * ((x - y * y) / (2 * B + 1)) = x - y * y := by
        rw [div_eq_mul_inv, mul_comm (x - y * y), ← mul_assoc,
            mul_inv_cancel (Ne.symm (add_pos h2B zero_lt_one).2), one_mul]
      rw [hr] at hlt3
      exact lt_of_le_of_lt hle1 hlt3
    have hcontra : x - y * y < x - y * y := by
      have hge : x - y * y ≤ (seq n).2 * (seq n).2 - y * y :=
        add_le_add_right (hinv n).2.2.2.1 (-(y * y))
      exact lt_of_le_of_lt (le_trans hge hdiff_sq) hlt1
    exact hcontra.2 rfl

/-! ==========================================================================
    SECTION 3: FIRST-PRINCIPLES CALCULUS, MONOTONICITY, `exp`, AND GRONWALL
    ========================================================================== -/

def HasDerivAt (f : R → R) (f' : R) (x : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ h : R, abs h ≤ δ → abs (f (x + h) - f x - f' * h) ≤ ε * abs h

theorem hasDerivAt_const (c x : R) : HasDerivAt (fun _ => c) 0 x := by
  intro ε hε; refine ⟨1, zero_lt_one, fun h _ => ?_⟩
  rw [sub_self, zero_mul, sub_self, abs_of_nonneg (le_refl 0)]
  exact mul_nonneg hε.1 (abs_nonneg h)

theorem hasDerivAt_id (x : R) : HasDerivAt (fun t => t) 1 x := by
  intro ε hε; refine ⟨1, zero_lt_one, fun h _ => ?_⟩
  have heq : (x + h) - x - 1 * h = 0 := by grind
  rw [heq, abs_of_nonneg (le_refl 0)]
  exact mul_nonneg hε.1 (abs_nonneg h)

theorem hasDerivAt_add {f g : R → R} {f' g' x : R}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  intro ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, hg1⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨rmin δ1 δ2, lt_rmin hδ1 hδ2, fun h hh => ?_⟩
  have h1 := hf1 h (le_trans hh (rmin_le_left _ _))
  have h2 := hg1 h (le_trans hh (rmin_le_right _ _))
  have heq : (f (x + h) + g (x + h)) - (f x + g x) - (f' + g') * h =
      (f (x + h) - f x - f' * h) + (g (x + h) - g x - g' * h) := by grind
  rw [heq]
  calc abs ((f (x + h) - f x - f' * h) + (g (x + h) - g x - g' * h))
      ≤ abs (f (x + h) - f x - f' * h) + abs (g (x + h) - g x - g' * h) := abs_add _ _
    _ ≤ (ε / 2) * abs h + (ε / 2) * abs h := add_le_add h1 h2
    _ = (ε / 2 + ε / 2) * abs h := (right_distrib _ _ _).symm
    _ = ε * abs h := by rw [half_add_half]

theorem hasDerivAt_const_mul {f : R → R} {f' x : R} (c : R) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  intro ε hε
  have hcp : 0 < abs c + 1 := add_pos_of_nonneg_of_pos (abs_nonneg c) zero_lt_one
  obtain ⟨δ, hδ, hf1⟩ := hf (ε / (abs c + 1)) (div_pos hε hcp)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have heq : c * f (x + h) - c * f x - (c * f') * h = c * (f (x + h) - f x - f' * h) := by
    simp only [sub_eq_add_neg, left_distrib, mul_neg, mul_assoc]
  rw [heq, abs_mul]
  have h1 := hf1 h hh
  have hc_le : abs c ≤ abs c + 1 := by
    have := add_le_add_left zero_lt_one.1 (abs c); rwa [add_zero] at this
  calc abs c * abs (f (x + h) - f x - f' * h)
      ≤ abs c * ((ε / (abs c + 1)) * abs h) := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    _ ≤ (abs c + 1) * ((ε / (abs c + 1)) * abs h) :=
        mul_le_mul_of_nonneg_right hc_le (mul_nonneg (div_pos hε hcp).1 (abs_nonneg h))
    _ = ((abs c + 1) * (ε / (abs c + 1))) * abs h := (mul_assoc _ _ _).symm
    _ = ε * abs h := by
        rw [div_eq_mul_inv, mul_comm ε, ← mul_assoc, mul_inv_cancel (Ne.symm hcp.2), one_mul]

theorem hasDerivAt_neg {f : R → R} {f' x : R} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => -f t) (-f') x := by
  have h := hasDerivAt_const_mul (-1 : R) hf
  have hfn : (fun t => (-1 : R) * f t) = (fun t => -f t) := by
    funext t; exact (neg_eq_neg_one_mul (f t)).symm
  rw [hfn, ← neg_eq_neg_one_mul] at h; exact h

theorem hasDerivAt_sub {f g : R → R} {f' g' x : R}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x :=
  hasDerivAt_add hf (hasDerivAt_neg hg)

theorem hasDerivAt_mul {f g : R → R} {f' g' x : R}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  intro ε hε
  have h3 : (0 : R) < 3 := by
    have : (3 : R) = 2 + 1 := by
      change ofQ (Q.ofNat 3) = ofQ (Q.ofNat 2) + ofQ (Q.ofNat 1)
      rw [← ofQ_add]; exact congrArg ofQ (Quotient.sound (by change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp))
    rw [this]; exact add_pos two_pos zero_lt_one
  have hε3 : 0 < ε / 3 := div_pos hε h3
  have hcg : 0 < abs (g x) + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hcf : 0 < abs (f x) + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hcf' : 0 < abs f' + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hcg' : 0 < abs g' + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨δ1, hδ1, hf1⟩ := hf (ε / 3 / (abs (g x) + 1)) (div_pos hε3 hcg)
  obtain ⟨δ2, hδ2, hg1⟩ := hg (ε / 3 / (abs (f x) + 1)) (div_pos hε3 hcf)
  obtain ⟨δ3, hδ3, hf2⟩ := hf 1 zero_lt_one
  obtain ⟨δ4, hδ4, hg2⟩ := hg 1 zero_lt_one
  let δ5 := ε / 3 / ((abs f' + 1) * (abs g' + 1))
  have hδ5 : 0 < δ5 := div_pos hε3 (mul_pos hcf' hcg')
  let δ := rmin (rmin δ1 δ2) (rmin (rmin δ3 δ4) δ5)
  have hδ : 0 < δ := lt_rmin (lt_rmin hδ1 hδ2) (lt_rmin (lt_rmin hδ3 hδ4) hδ5)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hd1 := le_trans hh (le_trans (rmin_le_left _ _) (rmin_le_left _ _))
  have hd2 := le_trans hh (le_trans (rmin_le_left _ _) (rmin_le_right _ _))
  have hd3 := le_trans hh (le_trans (rmin_le_right _ _) (le_trans (rmin_le_left _ _) (rmin_le_left _ _)))
  have hd4 := le_trans hh (le_trans (rmin_le_right _ _) (le_trans (rmin_le_left _ _) (rmin_le_right _ _)))
  have hd5 := le_trans hh (le_trans (rmin_le_right _ _) (rmin_le_right _ _))
  have hident : f (x + h) * g (x + h) - f x * g x - (f' * g x + f x * g') * h =
      (f (x + h) - f x - f' * h) * g x +
      f x * (g (x + h) - g x - g' * h) +
      (f (x + h) - f x) * (g (x + h) - g x) := by grind
  rw [hident]
  have ht1 : abs ((f (x + h) - f x - f' * h) * g x) ≤ (ε / 3) * abs h := by
    rw [abs_mul]
    have hle1 := hf1 h hd1
    have hle2 : abs (g x) ≤ abs (g x) + 1 := by
      have := add_le_add_left zero_lt_one.1 (abs (g x)); rwa [add_zero] at this
    calc abs (f (x + h) - f x - f' * h) * abs (g x)
        ≤ (ε / 3 / (abs (g x) + 1) * abs h) * (abs (g x) + 1) :=
          le_trans (mul_le_mul_of_nonneg_right hle1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hle2 (mul_nonneg (div_pos hε3 hcg).1 (abs_nonneg h)))
      _ = (ε / 3) * abs h := by
          rw [mul_comm _ (abs (g x) + 1), ← mul_assoc, div_eq_mul_inv,
              mul_comm (ε / 3), ← mul_assoc, mul_inv_cancel (Ne.symm hcg.2), one_mul]
  have ht2 : abs (f x * (g (x + h) - g x - g' * h)) ≤ (ε / 3) * abs h := by
    rw [abs_mul]
    have hle1 := hg1 h hd2
    have hle2 : abs (f x) ≤ abs (f x) + 1 := by
      have := add_le_add_left zero_lt_one.1 (abs (f x)); rwa [add_zero] at this
    calc abs (f x) * abs (g (x + h) - g x - g' * h)
        ≤ (abs (f x) + 1) * (ε / 3 / (abs (f x) + 1) * abs h) :=
          le_trans (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hle2 (mul_nonneg (div_pos hε3 hcf).1 (abs_nonneg h)))
      _ = (ε / 3) * abs h := by
          rw [← mul_assoc, div_eq_mul_inv, mul_comm (ε / 3), ← mul_assoc,
              mul_inv_cancel (Ne.symm hcf.2), one_mul]
  have hdf : abs (f (x + h) - f x) ≤ (abs f' + 1) * abs h := by
    have heq : f (x + h) - f x = (f (x + h) - f x - f' * h) + f' * h := by grind
    rw [heq]
    calc abs ((f (x + h) - f x - f' * h) + f' * h)
        ≤ abs (f (x + h) - f x - f' * h) + abs (f' * h) := abs_add _ _
      _ ≤ 1 * abs h + abs f' * abs h := by rw [abs_mul]; exact add_le_add (hf2 h hd3) (le_refl _)
      _ = (abs f' + 1) * abs h := by grind
  have hdg : abs (g (x + h) - g x) ≤ (abs g' + 1) * abs h := by
    have heq : g (x + h) - g x = (g (x + h) - g x - g' * h) + g' * h := by grind
    rw [heq]
    calc abs ((g (x + h) - g x - g' * h) + g' * h)
        ≤ abs (g (x + h) - g x - g' * h) + abs (g' * h) := abs_add _ _
      _ ≤ 1 * abs h + abs g' * abs h := by rw [abs_mul]; exact add_le_add (hg2 h hd4) (le_refl _)
      _ = (abs g' + 1) * abs h := by grind
  have ht3 : abs ((f (x + h) - f x) * (g (x + h) - g x)) ≤ (ε / 3) * abs h := by
    rw [abs_mul]
    calc abs (f (x + h) - f x) * abs (g (x + h) - g x)
        ≤ ((abs f' + 1) * abs h) * ((abs g' + 1) * abs h) :=
          le_trans (mul_le_mul_of_nonneg_right hdf (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hdg (mul_nonneg hcf'.1 (abs_nonneg h)))
      _ = ((abs f' + 1) * (abs g' + 1)) * abs h * abs h := by grind
      _ ≤ ((abs f' + 1) * (abs g' + 1)) * δ5 * abs h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd5 (mul_pos hcf' hcg').1) (abs_nonneg h)
      _ = (ε / 3) * abs h := by
          unfold δ5; rw [div_eq_mul_inv, mul_comm (ε / 3), ← mul_assoc,
            mul_inv_cancel (Ne.symm (mul_pos hcf' hcg').2), one_mul]
  have h3sum : ε / 3 + ε / 3 + ε / 3 = ε := by
    have h3ne : (3 : R) ≠ 0 := Ne.symm h3.2
    have h3eq : (3 : R) = 1 + 1 + 1 := by
      change ofQ (Q.ofNat 3) = ofQ (Q.ofNat 1) + ofQ (Q.ofNat 1) + ofQ (Q.ofNat 1)
      rw [← ofQ_add, ← ofQ_add]
      exact congrArg ofQ (Quotient.sound (by change QRaw.eqv _ _; unfold QRaw.eqv QRaw.add QRaw.ofNat; simp))
    calc ε / 3 + ε / 3 + ε / 3 = ε * ((1 + 1 + 1) * inv 3) := by
          simp only [div_eq_mul_inv, right_distrib, left_distrib, one_mul]
      _ = ε * (3 * inv 3) := by rw [← h3eq]
      _ = ε := by rw [mul_inv_cancel h3ne, mul_one]
  calc abs ((f (x + h) - f x - f' * h) * g x + f x * (g (x + h) - g x - g' * h) + (f (x + h) - f x) * (g (x + h) - g x))
      ≤ abs ((f (x + h) - f x - f' * h) * g x + f x * (g (x + h) - g x - g' * h)) +
        abs ((f (x + h) - f x) * (g (x + h) - g x)) := abs_add _ _
    _ ≤ (abs ((f (x + h) - f x - f' * h) * g x) + abs (f x * (g (x + h) - g x - g' * h))) +
        abs ((f (x + h) - f x) * (g (x + h) - g x)) := add_le_add_right (abs_add _ _) _
    _ ≤ ((ε / 3) * abs h + (ε / 3) * abs h) + (ε / 3) * abs h :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = (ε / 3 + ε / 3 + ε / 3) * abs h := by simp only [right_distrib]
    _ = ε * abs h := by rw [h3sum]

theorem hasDerivAt_sq {f : R → R} {f' x : R} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t * f t) (2 * f x * f') x := by
  have h := hasDerivAt_mul hf hf
  have heq : f' * f x + f x * f' = 2 * f x * f' := by
    rw [mul_comm f' (f x), two_eq_one_add_one, right_distrib, one_mul, right_distrib]
  rwa [heq] at h

theorem hasDerivAt_comp_linear {f : R → R} {f' x : R} (c : R) (hf : HasDerivAt f f' (c * x)) :
    HasDerivAt (fun t => f (c * t)) (c * f') x := by
  intro ε hε
  have hcp : 0 < abs c + 1 := add_pos_of_nonneg_of_pos (abs_nonneg c) zero_lt_one
  obtain ⟨δ, hδ, hf1⟩ := hf (ε / (abs c + 1)) (div_pos hε hcp)
  refine ⟨δ / (abs c + 1), div_pos hδ hcp, fun h hh => ?_⟩
  have hch : abs (c * h) ≤ δ := by
    rw [abs_mul]
    have hc_le : abs c ≤ abs c + 1 := by
      have := add_le_add_left zero_lt_one.1 (abs c); rwa [add_zero] at this
    calc abs c * abs h ≤ (abs c + 1) * (δ / (abs c + 1)) :=
          le_trans (mul_le_mul_of_nonneg_right hc_le (abs_nonneg h))
            (mul_le_mul_of_nonneg_left hh hcp.1)
      _ = δ := by rw [div_eq_mul_inv, mul_comm δ, ← mul_assoc, mul_inv_cancel (Ne.symm hcp.2), one_mul]
  have h1 := hf1 (c * h) hch
  have heq : f (c * (x + h)) - f (c * x) - (c * f') * h = f (c * x + c * h) - f (c * x) - f' * (c * h) := by
    rw [left_distrib, mul_comm c f', mul_assoc]
  rw [heq]
  have hc_le : abs c ≤ abs c + 1 := by
    have := add_le_add_left zero_lt_one.1 (abs c); rwa [add_zero] at this
  calc abs (f (c * x + c * h) - f (c * x) - f' * (c * h))
      ≤ (ε / (abs c + 1)) * abs (c * h) := h1
    _ = ((ε / (abs c + 1)) * abs c) * abs h := by rw [abs_mul, mul_assoc]
    _ ≤ ((ε / (abs c + 1)) * (abs c + 1)) * abs h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (div_pos hε hcp).1) (abs_nonneg h)
    _ = ε * abs h := by
        rw [div_eq_mul_inv, mul_assoc ε (inv (abs c + 1)) (abs c + 1),
            inv_mul_cancel (Ne.symm hcp.2), mul_one]

/-- First-principles Bisection Monotonicity Theorem:
    If f' ≤ 0 everywhere on [0, T], then f T ≤ f 0. -/
theorem monotone_of_deriv_nonpos {f f' : R → R} {T : R} (hT : 0 ≤ T)
    (hderiv : ∀ t : R, 0 ≤ t → t ≤ T → HasDerivAt f (f' t) t)
    (hnonpos : ∀ t : R, 0 ≤ t → t ≤ T → f' t ≤ 0) :
    f T ≤ f 0 := by
  by_cases hT0 : T = 0
  · rw [hT0]; exact le_refl _
  · have hTpos : 0 < T := ⟨hT, fun h => hT0 h.symm⟩
    apply Classical.byContradiction; intro hnot
    have hinc : 0 < f T - f 0 := sub_pos.mpr (not_le.mp hnot)
    let s := (f T - f 0) / T
    have hs : 0 < s := div_pos hinc hTpos
    let step : R × R → R × R := fun p =>
      open Classical in
      let m := (p.1 + p.2) / 2
      if s * (m - p.1) ≤ f m - f p.1 then (p.1, m) else (m, p.2)
    let seq : Nat → R × R := fun n => Nat.rec (0, T) (fun _ p => step p) n
    have hinv : ∀ n, 0 ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ T ∧
        (seq n).2 - (seq n).1 = T / pow 2 n ∧
        s * ((seq n).2 - (seq n).1) ≤ f (seq n).2 - f (seq n).1 := by
      intro n; induction n with
      | zero =>
        refine ⟨le_refl 0, hT, le_refl T, ?_, ?_⟩
        · change T - 0 = T / 1
          rw [sub_eq_add_neg, neg_zero, add_zero, div_eq_mul_inv]
          have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
          rw [hinv1, mul_one]
        · change s * (T - 0) ≤ f T - f 0
          rw [sub_eq_add_neg, neg_zero, add_zero]
          unfold s; rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (Ne.symm hTpos.2), mul_one]
          exact le_refl _
      | succ k ih =>
        obtain ⟨h0, hle, hleT, hlen, hslope⟩ := ih
        change 0 ≤ (step (seq k)).1 ∧ (step (seq k)).1 ≤ (step (seq k)).2 ∧ (step (seq k)).2 ≤ T ∧
          (step (seq k)).2 - (step (seq k)).1 = T / pow 2 (k + 1) ∧
          s * ((step (seq k)).2 - (step (seq k)).1) ≤ f (step (seq k)).2 - f (step (seq k)).1
        unfold step; dsimp only
        have ham : (seq k).1 ≤ ((seq k).1 + (seq k).2) / 2 := by
          have h1 := add_le_add_left hle (seq k).1
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
          have hl : ((seq k).1 + (seq k).1) * inv 2 = (seq k).1 := by rw [right_distrib]; exact half_add_half _
          rwa [hl] at h2
        have hmb : ((seq k).1 + (seq k).2) / 2 ≤ (seq k).2 := by
          have h1 := add_le_add_right hle (seq k).2
          have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
          have hr : ((seq k).2 + (seq k).2) * inv 2 = (seq k).2 := by rw [right_distrib]; exact half_add_half _
          rwa [hr] at h2
        have hhalf_len : ((seq k).2 - (seq k).1) / 2 = T / pow 2 (k + 1) := by
          rw [hlen, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
          congr 1
          have hp := pow_pos two_pos k
          have hne1 : pow 2 k ≠ 0 := Ne.symm hp.2
          have hne2 : (2 : R) ≠ 0 := Ne.symm two_pos.2
          have hne12 : pow 2 k * 2 ≠ 0 := Ne.symm (mul_pos hp two_pos).2
          have hmul : (pow 2 k * 2) * (inv (pow 2 k) * inv 2) = 1 := by
            calc (pow 2 k * 2) * (inv (pow 2 k) * inv 2)
                = (pow 2 k * inv (pow 2 k)) * (2 * inv 2) := by
                  rw [mul_assoc, ← mul_assoc 2, mul_comm 2 (inv (pow 2 k)), mul_assoc, ← mul_assoc (pow 2 k)]
              _ = 1 * 1 := by rw [mul_inv_cancel hne1, mul_inv_cancel hne2]
              _ = 1 := mul_one 1
          have := congrArg (fun z => inv (pow 2 k * 2) * z) hmul
          rwa [← mul_assoc, inv_mul_cancel hne12, one_mul, mul_one] at this
        have hdiff_l : ((seq k).1 + (seq k).2) / 2 - (seq k).1 = ((seq k).2 - (seq k).1) / 2 := by
          have : ((seq k).1 + (seq k).2) / 2 - (seq k).1 = ((seq k).1 / 2 + (seq k).2 / 2) - ((seq k).1 / 2 + (seq k).1 / 2) := by
            rw [half_add_half (seq k).1, div_eq_mul_inv, right_distrib]; rfl
          rw [this, sub_eq_add_neg, neg_add, add_comm ((seq k).1 / 2) ((seq k).2 / 2), add_assoc,
              ← add_assoc ((seq k).1 / 2), add_neg_cancel, zero_add]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, right_distrib, neg_mul]
        have hdiff_r : (seq k).2 - ((seq k).1 + (seq k).2) / 2 = ((seq k).2 - (seq k).1) / 2 := by
          have : (seq k).2 - ((seq k).1 + (seq k).2) / 2 = ((seq k).2 / 2 + (seq k).2 / 2) - ((seq k).1 / 2 + (seq k).2 / 2) := by
            rw [half_add_half (seq k).2, div_eq_mul_inv, right_distrib]; rfl
          rw [this, sub_eq_add_neg, neg_add, add_assoc, add_comm ((seq k).2 / 2) (-((seq k).1 / 2) + -((seq k).2 / 2)),
              add_assoc, neg_add_cancel, add_zero]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg, right_distrib, neg_mul]
        by_cases hcond : s * (((seq k).1 + (seq k).2) / 2 - (seq k).1) ≤ f (((seq k).1 + (seq k).2) / 2) - f (seq k).1
        · simp only [hcond, ↓reduceIte]
          exact ⟨h0, ham, le_trans hmb hleT, by rw [hdiff_l, hhalf_len], trivial⟩
        · simp only [hcond, ↓reduceIte]
          refine ⟨le_trans h0 ham, hmb, hleT, by rw [hdiff_r, hhalf_len], ?_⟩
          have hlt_l := not_le.mp hcond
          apply Classical.byContradiction; intro hnot_r
          have hlt_r := not_le.mp hnot_r
          have hsum_f : (f (((seq k).1 + (seq k).2) / 2) - f (seq k).1) + (f (seq k).2 - f (((seq k).1 + (seq k).2) / 2)) =
              f (seq k).2 - f (seq k).1 := by grind
          have hsum_s : s * (((seq k).1 + (seq k).2) / 2 - (seq k).1) + s * ((seq k).2 - ((seq k).1 + (seq k).2) / 2) =
              s * ((seq k).2 - (seq k).1) := by
            rw [← left_distrib, hdiff_l, hdiff_r, half_add_half]
          have hcontra : f (seq k).2 - f (seq k).1 < s * ((seq k).2 - (seq k).1) := by
            rw [← hsum_f, ← hsum_s]
            have hpos_sum := add_pos (sub_pos.mpr hlt_l) (sub_pos.mpr hlt_r)
            apply sub_pos.mp
            have heq : (s * (((seq k).1 + (seq k).2) / 2 - (seq k).1) + s * ((seq k).2 - ((seq k).1 + (seq k).2) / 2)) -
                (f (((seq k).1 + (seq k).2) / 2) - f (seq k).1 + (f (seq k).2 - f (((seq k).1 + (seq k).2) / 2))) =
                (s * (((seq k).1 + (seq k).2) / 2 - (seq k).1) - (f (((seq k).1 + (seq k).2) / 2) - f (seq k).1)) +
                (s * ((seq k).2 - ((seq k).1 + (seq k).2) / 2) - (f (seq k).2 - f (((seq k).1 + (seq k).2) / 2))) := by grind
            rw [heq]; exact hpos_sum
          exact hcontra.2 (le_antisymm hcontra.1 hslope)
    have ha_mono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 := by
      intro n; change (seq n).1 ≤ (step (seq n)).1; unfold step; dsimp only
      split
      · exact le_refl _
      · have hle := (hinv n).2.1
        have h1 := add_le_add_left hle (seq n).1
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
        have hl : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by rw [right_distrib]; exact half_add_half _
        rwa [hl] at h2
    have hb_mono : ∀ n, (seq (n + 1)).2 ≤ (seq n).2 := by
      intro n; change (step (seq n)).2 ≤ (seq n).2; unfold step; dsimp only
      split
      · have hle := (hinv n).2.1
        have h1 := add_le_add_right hle (seq n).2
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos two_pos).1
        have hr : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by rw [right_distrib]; exact half_add_half _
        rwa [hr] at h2
      · exact le_refl _
    have hshrink : ∀ ε : R, 0 < ε → ∃ n : Nat, (seq n).2 - (seq n).1 ≤ ε := by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_half_le hε T
      exact ⟨n, by rw [(hinv n).2.2.2.1]; exact hn⟩
    obtain ⟨c, hc⟩ := nested_intervals (fun n => (seq n).1) (fun n => (seq n).2) ha_mono hb_mono
      (fun n => (hinv n).2.1) hshrink
    have hc0 : 0 ≤ c := le_trans (hinv 0).1 (hc 0).1
    have hcT : c ≤ T := le_trans (hc 0).2 (hinv 0).2.2.1
    obtain ⟨δ, hδ, hd⟩ := hderiv c hc0 hcT (s / 2) (half_pos hs)
    obtain ⟨n, hn⟩ := hshrink δ hδ
    have ha_le_c : (seq n).1 ≤ c := (hc n).1
    have hc_le_b : c ≤ (seq n).2 := (hc n).2
    have hbc_nn : 0 ≤ (seq n).2 - c := sub_nonneg.mpr hc_le_b
    have hca_nn : 0 ≤ c - (seq n).1 := sub_nonneg.mpr ha_le_c
    have hbc_le : abs ((seq n).2 - c) ≤ δ := by
      rw [abs_of_nonneg hbc_nn]
      exact le_trans (add_le_add_left (neg_le_neg ha_le_c) (seq n).2) hn
    have hac_le : abs ((seq n).1 - c) ≤ δ := by
      rw [abs_sub_comm, abs_of_nonneg hca_nn]
      exact le_trans (add_le_add_right hc_le_b (-(seq n).1)) hn
    have h1 := (abs_le.mp (hd ((seq n).2 - c) hbc_le)).2
    have hbc_add : c + ((seq n).2 - c) = (seq n).2 := by
      rw [sub_eq_add_neg, add_comm ((seq n).2), ← add_assoc, add_neg_cancel, zero_add]
    rw [hbc_add, abs_of_nonneg hbc_nn] at h1
    have h2 := (abs_le.mp (hd ((seq n).1 - c) hac_le)).1
    have hac_add : c + ((seq n).1 - c) = (seq n).1 := by
      rw [sub_eq_add_neg, add_comm ((seq n).1), ← add_assoc, add_neg_cancel, zero_add]
    rw [hac_add, abs_sub_comm, abs_of_nonneg hca_nn] at h2
    have hfc_nonpos : f' c ≤ 0 := hnonpos c hc0 hcT
    have hfb_le : f (seq n).2 - f c ≤ (s / 2) * ((seq n).2 - c) := by
      have ha' := add_le_add_right h1 (f' c * ((seq n).2 - c))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at ha'
      have hfn : f' c * ((seq n).2 - c) ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hfc_nonpos hbc_nn; rwa [zero_mul] at this
      exact le_trans ha' (by have := add_le_add_left hfn ((s / 2) * ((seq n).2 - c)); rwa [add_zero] at this)
    have hfa_le : f c - f (seq n).1 ≤ (s / 2) * (c - (seq n).1) := by
      have h2' := neg_le_neg h2
      rw [neg_neg] at h2'
      have hneg_sub : -(f (seq n).1 - f c - f' c * ((seq n).1 - c)) =
          (f c - f (seq n).1) - f' c * (c - (seq n).1) := by grind
      rw [hneg_sub] at h2'
      have ha' := add_le_add_right h2' (f' c * (c - (seq n).1))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at ha'
      have hfn : f' c * (c - (seq n).1) ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hfc_nonpos hca_nn; rwa [zero_mul] at this
      exact le_trans ha' (by have := add_le_add_left hfn ((s / 2) * (c - (seq n).1)); rwa [add_zero] at this)
    have htotal : f (seq n).2 - f (seq n).1 ≤ (s / 2) * ((seq n).2 - (seq n).1) := by
      have hsum_f : (f (seq n).2 - f c) + (f c - f (seq n).1) = f (seq n).2 - f (seq n).1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f c), neg_add_cancel, zero_add]
      have hsum_x : ((seq n).2 - c) + (c - (seq n).1) = (seq n).2 - (seq n).1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-c), neg_add_cancel, zero_add]
      rw [← hsum_f, ← hsum_x, left_distrib]
      exact add_le_add hfb_le hfa_le
    have hlen_pos : 0 < (seq n).2 - (seq n).1 := by
      rw [(hinv n).2.2.2.1]; exact div_pos hTpos (pow_pos two_pos n)
    have hhalf_lt : s / 2 < s := by
      have hp := half_pos hs
      refine ⟨by have := add_le_add_left hp.1 (s / 2); rwa [add_zero, half_add_half] at this, fun heq => ?_⟩
      have h2 : s / 2 = 0 := by
        have h3 : s / 2 + s = 0 + s := by
          rw [zero_add]; conv => lhs; arg 2; rw [← heq]
          exact half_add_half s
        have h4 := congrArg (fun z => z + -s) h3
        rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h4
      exact hp.2 h2.symm
    have hstrict := mul_lt_mul_of_pos_right hhalf_lt hlen_pos
    have hcontra := lt_of_le_of_lt (le_trans (hinv n).2.2.2.2 htotal) hstrict
    exact hcontra.2 rfl

/-! --- Concrete Exponential Function `exp : R → R` via Taylor Series --- -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  apply ofQ_lt.mpr
  refine ⟨?_, ?_⟩
  · change QRaw.le (QRaw.ofNat 0) (QRaw.ofNat n); unfold QRaw.le QRaw.ofNat; simp
  · intro h; have := Quotient.exact h; change QRaw.eqv (QRaw.ofNat 0) (QRaw.ofNat n) at this
    unfold QRaw.eqv QRaw.ofNat at this; simp at this; omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  change ofQ (Q.ofNat (m * n)) = ofQ (Q.ofNat m) * ofQ (Q.ofNat n)
  rw [← ofQ_mul]
  exact congrArg ofQ (Quotient.sound (by change QRaw.eqv _ _; unfold QRaw.eqv QRaw.mul QRaw.ofNat; simp))

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  apply ofQ_le.mpr; change QRaw.le (QRaw.ofNat m) (QRaw.ofNat n); unfold QRaw.le QRaw.ofNat; simp; omega

noncomputable def expTerm (x : R) (k : Nat) : R := pow x k / ofNat (fact k)

def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun k => f k + g k) n = finSum f n + finSum g n := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_const_mul (c : R) (f : Nat → R) (n : Nat) :
    finSum (fun k => c * f k) n = c * finSum f n := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_nonneg {f : Nat → R} (hf : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ finSum f n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSum]
    rw [← add_zero (0 : R)]; exact add_le_add ih (hf k)

theorem finSum_le {f g : Nat → R} (hfg : ∀ k, k < n → f k ≤ g k) :
    finSum f n ≤ finSum g n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact add_le_add (ih (fun j hj => hfg j (Nat.lt_succ_of_lt hj))) (hfg k (Nat.lt_succ_self k))

theorem inv_mul_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := by
    intro h0
    have : b = 0 := by
      calc b = 1 * b := (one_mul b).symm
        _ = (inv a * a) * b := by rw [inv_mul_cancel ha]
        _ = inv a * (a * b) := mul_assoc _ _ _
        _ = inv a * 0 := by rw [h0]
        _ = 0 := mul_zero _
    exact hb this
  have hmul : (a * b) * (inv a * inv b) = 1 := by
    calc (a * b) * (inv a * inv b) = (a * inv a) * (b * inv b) := by grind
      _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
      _ = 1 := mul_one 1
  have := congrArg (fun z => inv (a * b) * z) hmul
  rw [← mul_assoc, inv_mul_cancel hab, one_mul, mul_one] at this
  exact this.symm

theorem abs_finSum_le (f : Nat → R) (n : Nat) :
    abs (finSum f n) ≤ finSum (fun k => abs (f k)) n := by
  induction n with
  | zero => simp only [finSum, abs_of_nonneg (le_refl 0)]; exact le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact le_trans (abs_add _ _) (add_le_add ih (le_refl _))

theorem finSum_split (f : Nat → R) (m d : Nat) :
    finSum f (m + d) = finSum f m + finSum (fun k => f (m + k)) d := by
  induction d with
  | zero => simp [finSum, add_zero]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, finSum, ih, finSum, add_assoc]

theorem expTerm_succ (x : R) (k : Nat) :
    expTerm x (k + 1) = expTerm x k * (x / ofNat (k + 1)) := by
  unfold expTerm
  have hfact : ofNat (fact (k + 1)) = ofNat (k + 1) * ofNat (fact k) :=
    ofNat_mul (k + 1) (fact k)
  rw [pow, hfact]
  have hfne : ofNat (fact k) ≠ 0 := Ne.symm (ofNat_pos (fact_pos k)).2
  have hkne : ofNat (k + 1) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos k)).2
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hkne hfne]; grind

theorem abs_expTerm (x : R) (k : Nat) : abs (expTerm x k) = expTerm (abs x) k := by
  unfold expTerm
  rw [div_eq_mul_inv, div_eq_mul_inv, abs_mul]
  have hpow : abs (pow x k) = pow (abs x) k := by
    induction k with
    | zero => exact abs_of_nonneg zero_lt_one.1
    | succ j ih => rw [pow, pow, abs_mul, ih]
  have hinv : abs (inv (ofNat (fact k))) = inv (ofNat (fact k)) :=
    abs_of_nonneg (inv_pos (ofNat_pos (fact_pos k))).1
  rw [hpow, hinv]

theorem expTerm_nonneg {x : R} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k := by
  unfold expTerm; exact mul_nonneg (pow_nonneg hx k) (inv_pos (ofNat_pos (fact_pos k))).1

noncomputable def expSum (x : R) (n : Nat) : R := finSum (expTerm x) n

theorem geom_sum_bound (c : R) (hc : 0 ≤ c) (d : Nat) :
    finSum (fun k => c / pow 2 k) d ≤ 2 * c := by
  cases d with
  | zero =>
    simp only [finSum]
    exact mul_nonneg two_pos.1 hc
  | succ m =>
    have hexact : finSum (fun k => c / pow 2 k) (m + 1) + c / pow 2 m = 2 * c := by
      induction m with
      | zero =>
        simp only [finSum, zero_add]
        have h1 : c / pow 2 0 = c := by
          change c / 1 = c; rw [div_eq_mul_inv]
          have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
          rw [hinv1, mul_one]
        rw [h1, two_eq_one_add_one, right_distrib, one_mul]
      | succ j ihj =>
        have hhalf : c / pow 2 (j + 1) + c / pow 2 (j + 1) = c / pow 2 j := by
          have hne1 : pow 2 j ≠ 0 := Ne.symm (pow_pos two_pos j).2
          have hne2 : (2 : R) ≠ 0 := Ne.symm two_pos.2
          change c / (pow 2 j * 2) + c / (pow 2 j * 2) = c / pow 2 j
          rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hne1 hne2]
          have heq : c * (inv (pow 2 j) * inv 2) + c * (inv (pow 2 j) * inv 2) =
              (c * inv (pow 2 j)) / 2 + (c * inv (pow 2 j)) / 2 := by simp only [div_eq_mul_inv]; grind
          rw [heq, half_add_half]
        calc finSum (fun k => c / pow 2 k) (j + 2) + c / pow 2 (j + 1)
            = finSum (fun k => c / pow 2 k) (j + 1) + (c / pow 2 (j + 1) + c / pow 2 (j + 1)) := by
              simp only [finSum]; grind
          _ = finSum (fun k => c / pow 2 k) (j + 1) + c / pow 2 j := by rw [hhalf]
          _ = 2 * c := ihj
    have hnn : 0 ≤ c / pow 2 m := mul_nonneg hc (inv_pos (pow_pos two_pos m)).1
    have h1 := add_le_add_left hnn (finSum (fun k => c / pow 2 k) (m + 1))
    rwa [add_zero, hexact] at h1

theorem expSum_cauchy (x : R) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (expSum x m - expSum x n) ≤ ε := by
  obtain ⟨M, hM⟩ := archimedean (abs x)
  let K := 2 * M + 2
  have hstep : ∀ k : Nat, K ≤ k → expTerm (abs x) (k + 1) ≤ expTerm (abs x) k / 2 := by
    intro k hk
    rw [expTerm_succ]
    have hle1 : abs x ≤ ofNat M := hM
    have hle2 : 2 * ofNat M ≤ ofNat (k + 1) := by
      have : 2 * ofNat M = ofNat (2 * M) := by rw [ofNat_mul]; rfl
      rw [this]; apply ofNat_le_ofNat; omega
    have hdiv : abs x / ofNat (k + 1) ≤ inv 2 := by
      have hkpos := ofNat_pos (Nat.succ_pos k)
      have h1 : 2 * abs x ≤ ofNat (k + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hle1 two_pos.1) hle2
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (inv_pos two_pos) (inv_pos hkpos)).1
      have hl : (2 * abs x) * (inv 2 * inv (ofNat (k + 1))) = abs x / ofNat (k + 1) := by
        rw [div_eq_mul_inv]
        calc (2 * abs x) * (inv 2 * inv (ofNat (k + 1)))
            = (2 * inv 2) * (abs x * inv (ofNat (k + 1))) := by grind
          _ = 1 * (abs x * inv (ofNat (k + 1))) := by rw [mul_inv_cancel (Ne.symm two_pos.2)]
          _ = abs x * inv (ofNat (k + 1)) := one_mul _
      have hr : ofNat (k + 1) * (inv 2 * inv (ofNat (k + 1))) = inv 2 := by
        calc ofNat (k + 1) * (inv 2 * inv (ofNat (k + 1)))
            = (ofNat (k + 1) * inv (ofNat (k + 1))) * inv 2 := by grind
          _ = 1 * inv 2 := by rw [mul_inv_cancel (Ne.symm hkpos.2)]
          _ = inv 2 := one_mul _
      rwa [hl, hr] at h2
    exact mul_le_mul_of_nonneg_left hdiv (expTerm_nonneg (abs_nonneg x) k)
  have hdecay : ∀ j : Nat, expTerm (abs x) (K + j) ≤ expTerm (abs x) K / pow 2 j := by
    intro j; induction j with
    | zero =>
      have h1 : expTerm (abs x) K / pow 2 0 = expTerm (abs x) K := by
        change expTerm (abs x) K / 1 = expTerm (abs x) K; rw [div_eq_mul_inv]
        have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
        rw [hinv1, mul_one]
      rw [h1]; exact le_refl _
    | succ r ihr =>
      have h1 : K + (r + 1) = (K + r) + 1 := by omega
      rw [h1]
      have hs := hstep (K + r) (by omega)
      have h2 := mul_le_mul_of_nonneg_right ihr (inv_pos two_pos).1
      have h3 : (expTerm (abs x) K / pow 2 r) / 2 = expTerm (abs x) K / pow 2 (r + 1) := by
        have hne1 : pow 2 r ≠ 0 := Ne.symm (pow_pos two_pos r).2
        have hne2 : (2 : R) ≠ 0 := Ne.symm two_pos.2
        change (expTerm (abs x) K / pow 2 r) / 2 = expTerm (abs x) K / (pow 2 r * 2)
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hne1 hne2]; grind
      exact le_trans hs (by rw [← h3]; exact h2)
  have hpow_add_all : ∀ a b : Nat, pow 2 (a + b) = pow 2 a * pow 2 b := by
    intro a b; induction b with
    | zero => simp [pow, mul_one]
    | succ j ihj =>
      have h' : a + (j + 1) = (a + j) + 1 := by omega
      rw [h', pow, ihj, pow]; grind
  have htail : ∀ p d : Nat, abs (expSum x (K + p + d) - expSum x (K + p)) ≤ 2 * (expTerm (abs x) K / pow 2 p) := by
    intro p d
    unfold expSum
    rw [finSum_split (expTerm x) (K + p) d]
    have hdiff : finSum (expTerm x) (K + p) + finSum (fun k => expTerm x (K + p + k)) d - finSum (expTerm x) (K + p) =
        finSum (fun k => expTerm x (K + p + k)) d := by grind
    rw [hdiff]
    have h1 := abs_finSum_le (fun k => expTerm x (K + p + k)) d
    have h2 : finSum (fun k => abs (expTerm x (K + p + k))) d ≤
        finSum (fun k => (expTerm (abs x) K / pow 2 p) / pow 2 k) d := by
      apply finSum_le; intro k _
      rw [abs_expTerm]
      have hidx : K + p + k = K + (p + k) := by omega
      rw [hidx]
      have hd := hdecay (p + k)
      have hdiv_eq : expTerm (abs x) K / pow 2 (p + k) = (expTerm (abs x) K / pow 2 p) / pow 2 k := by
        rw [hpow_add_all p k]
        have hne1 : pow 2 p ≠ 0 := Ne.symm (pow_pos two_pos p).2
        have hne2 : pow 2 k ≠ 0 := Ne.symm (pow_pos two_pos k).2
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hne1 hne2]; grind
      rwa [← hdiv_eq]
    exact le_trans h1 (le_trans h2 (geom_sum_bound _ (mul_nonneg (expTerm_nonneg (abs_nonneg x) K) (inv_pos (pow_pos two_pos p)).1) d))
  intro ε hε
  obtain ⟨P, hP⟩ := exists_pow_half_le hε (2 * expTerm (abs x) K)
  refine ⟨K + P, fun m n hm hn => ?_⟩
  have hle_case : ∀ a b : Nat, K + P ≤ a → a ≤ b → abs (expSum x b - expSum x a) ≤ ε := by
    intro a b ha hab
    let p := a - K
    let d := b - a
    have ha_eq : a = K + p := by omega
    have hb_eq : b = K + p + d := by omega
    rw [ha_eq, hb_eq]
    have ht := htail p d
    have hp_ge : P ≤ p := by omega
    have hpow_le : pow 2 P ≤ pow 2 p := by
      have hdiff_p : p = P + (p - P) := by omega
      rw [hdiff_p]
      induction (p - P) with
      | zero => exact le_refl _
      | succ j ihj =>
        have h' : P + (j + 1) = (P + j) + 1 := by omega
        rw [h', pow]
        calc pow 2 P ≤ pow 2 (P + j) := ihj
          _ = pow 2 (P + j) * 1 := (mul_one _).symm
          _ ≤ pow 2 (P + j) * 2 := mul_le_mul_of_nonneg_left (by rw [two_eq_one_add_one]; have := add_le_add_left zero_lt_one.1 (1 : R); rwa [add_zero] at this) (pow_nonneg two_pos.1 _)
    have hinv_le : inv (pow 2 p) ≤ inv (pow 2 P) := by
      have hpP := pow_pos two_pos P
      have hpp := pow_pos two_pos p
      have h1 := mul_le_mul_of_nonneg_left hpow_le (inv_pos hpP).1
      rw [inv_mul_cancel (Ne.symm hpP.2)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos hpp).1
      rwa [one_mul, mul_assoc, mul_inv_cancel (Ne.symm hpp.2), mul_one] at h2
    have hbound : 2 * (expTerm (abs x) K / pow 2 p) ≤ (2 * expTerm (abs x) K) / pow 2 P := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hinv_le (mul_nonneg two_pos.1 (expTerm_nonneg (abs_nonneg x) K))
    exact le_trans ht (le_trans hbound hP)
  by_cases hmn : m ≤ n
  · rw [abs_sub_comm]; exact hle_case m n hm hmn
  · exact hle_case n m hn (by omega)

noncomputable def exp (x : R) : R :=
  Classical.choose (cauchy_complete (expSum x) (expSum_cauchy x))

theorem exp_tendsto (x : R) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (expSum x n - exp x) ≤ ε :=
  Classical.choose_spec (cauchy_complete (expSum x) (expSum_cauchy x))

theorem lim_unique {s : Nat → R} {L1 L2 : R}
    (h1 : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (s n - L1) ≤ ε)
    (h2 : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (s n - L2) ≤ ε) :
    L1 = L2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < abs (L1 - L2) := by
    refine ⟨abs_nonneg _, fun h0 => hne ?_⟩
    have hle := abs_le.mp (show abs (L1 - L2) ≤ 0 from h0.symm ▸ le_refl 0)
    rw [neg_zero] at hle
    have hdiff0 : L1 - L2 = 0 := le_antisymm hle.2 hle.1
    grind
  obtain ⟨N1, hN1⟩ := h1 (abs (L1 - L2) / 3) (div_pos hpos (by
    have : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
    rw [this]; exact add_pos two_pos zero_lt_one))
  obtain ⟨N2, hN2⟩ := h2 (abs (L1 - L2) / 3) (div_pos hpos (by
    have : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
    rw [this]; exact add_pos two_pos zero_lt_one))
  let N := max N1 N2
  have ha := hN1 N (Nat.le_max_left _ _)
  have hb := hN2 N (Nat.le_max_right _ _)
  rw [abs_sub_comm] at ha
  have htri : abs (L1 - L2) ≤ abs (L1 - L2) / 3 + abs (L1 - L2) / 3 :=
    le_trans (abs_sub_le L1 (s N) L2) (add_le_add ha hb)
  have h3 : (0 : R) < 3 := by
    have : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
    rw [this]; exact add_pos two_pos zero_lt_one
  have h3sum : abs (L1 - L2) / 3 + abs (L1 - L2) / 3 + abs (L1 - L2) / 3 = abs (L1 - L2) := by
    have h3eq : (3 : R) = 1 + 1 + 1 := by
      have h2 := two_eq_one_add_one
      have h3' : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
      rw [h3', h2]
    calc abs (L1 - L2) / 3 + abs (L1 - L2) / 3 + abs (L1 - L2) / 3
        = abs (L1 - L2) * ((1 + 1 + 1) * inv 3) := by simp only [div_eq_mul_inv]; grind
      _ = abs (L1 - L2) * (3 * inv 3) := by rw [← h3eq]
      _ = abs (L1 - L2) := by rw [mul_inv_cancel (Ne.symm h3.2), mul_one]
  have hlt : abs (L1 - L2) / 3 + abs (L1 - L2) / 3 < abs (L1 - L2) := by
    have hp := div_pos hpos h3
    refine ⟨?_, fun heq => ?_⟩
    · calc abs (L1 - L2) / 3 + abs (L1 - L2) / 3
          = (abs (L1 - L2) / 3 + abs (L1 - L2) / 3) + 0 := (add_zero _).symm
        _ ≤ (abs (L1 - L2) / 3 + abs (L1 - L2) / 3) + abs (L1 - L2) / 3 := add_le_add_left hp.1 _
        _ = abs (L1 - L2) := h3sum
    · have : abs (L1 - L2) / 3 = 0 := by grind
      exact hp.2 this.symm
  exact hlt.2 (le_antisymm hlt.1 htri)

theorem exp_zero : exp 0 = 1 := by
  have hconst : ∀ n : Nat, expSum 0 (n + 1) = 1 := by
    intro n; induction n with
    | zero =>
      unfold expSum; rw [finSum, finSum, zero_add]; unfold expTerm; rw [pow]
      change 1 / 1 = 1; rw [div_eq_mul_inv]
      have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
      rw [hinv1, mul_one]
    | succ k ih =>
      unfold expSum at *; simp only [finSum] at *
      rw [ih]; unfold expTerm; rw [pow, mul_zero, div_eq_mul_inv, zero_mul, add_zero]
  exact lim_unique (exp_tendsto 0) (fun ε hε => ⟨1, fun n hn => by
    have hn' : n = (n - 1) + 1 := by omega
    rw [hn', hconst, sub_self, abs_of_nonneg (le_refl 0)]; exact hε.1⟩)

theorem one_add_le_exp {x : R} (hx : 0 ≤ x) : 1 + x ≤ exp x := by
  have hge : ∀ n : Nat, 2 ≤ n → 1 + x ≤ expSum x n := by
    intro n hn
    have hsplit : n = 2 + (n - 2) := by omega
    rw [hsplit]; unfold expSum; rw [finSum_split (expTerm x) 2 (n - 2)]
    have h2 : finSum (expTerm x) 2 = 1 + x := by
      rw [finSum, finSum, finSum, zero_add]; unfold expTerm; rw [pow, pow, pow]
      have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
      change 1 * inv 1 + (1 * x) * inv 1 = 1 + x
      rw [hinv1]; grind
    rw [h2]
    have hnn := finSum_nonneg (fun k => expTerm_nonneg hx (2 + k)) (n - 2)
    have := add_le_add_left hnn (1 + x); rwa [add_zero] at this
  apply Classical.byContradiction; intro hnot
  have hdiff : 0 < (1 + x) - exp x := sub_pos.mpr (not_le.mp hnot)
  obtain ⟨N, hN⟩ := exp_tendsto x (((1 + x) - exp x) / 2) (half_pos hdiff)
  let k := max N 2
  have h1 := hge k (Nat.le_max_right _ _)
  have h2 := (abs_le.mp (hN k (Nat.le_max_left _ _))).2
  have h3 : (1 + x) - exp x ≤ ((1 + x) - exp x) / 2 :=
    le_trans (add_le_add_right h1 (-exp x)) h2
  have h4 : ((1 + x) - exp x) / 2 ≤ 0 := by
    have := add_le_add_right h3 (-(((1 + x) - exp x) / 2))
    rw [add_neg_cancel] at this
    have hl : ((1 + x) - exp x) + -(((1 + x) - exp x) / 2) = ((1 + x) - exp x) / 2 := by
      conv => lhs; arg 1; rw [← half_add_half ((1 + x) - exp x)]
      grind
    rwa [hl] at this
  exact (half_pos hdiff).2 (le_antisymm (half_pos hdiff).1 h4)

theorem fact_ge_two_pow (k : Nat) : pow 2 k ≤ ofNat (fact (k + 1)) := by
  induction k with
  | zero => exact le_refl 1
  | succ j ih =>
    have hfact : ofNat (fact (j + 2)) = ofNat (j + 2) * ofNat (fact (j + 1)) := by
      unfold fact; exact ofNat_mul (j + 2) (fact (j + 1))
    rw [pow, hfact]
    have h2 : (2 : R) ≤ ofNat (j + 2) := by
      change ofNat 2 ≤ ofNat (j + 2); apply ofNat_le_ofNat; omega
    calc pow 2 j * 2 ≤ ofNat (fact (j + 1)) * 2 := mul_le_mul_of_nonneg_right ih two_pos.1
      _ = 2 * ofNat (fact (j + 1)) := mul_comm _ _
      _ ≤ ofNat (j + 2) * ofNat (fact (j + 1)) := mul_le_mul_of_nonneg_right h2 (ofNat_pos (fact_pos (j + 1))).1

theorem exp_sub_one_sub_le {h : R} (hh : abs h ≤ 1) :
    abs (exp h - 1 - h) ≤ abs h * abs h := by
  have hsum_bound : ∀ n : Nat, abs (expSum h (n + 2) - 1 - h) ≤ abs h * abs h := by
    intro n
    have h2 : finSum (expTerm h) 2 = 1 + h := by
      rw [finSum, finSum, finSum, zero_add]; unfold expTerm; rw [pow, pow, pow]
      have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
      change 1 * inv 1 + (1 * h) * inv 1 = 1 + h
      rw [hinv1]; grind
    have hsplit : expSum h (n + 2) - 1 - h = finSum (fun k => expTerm h (2 + k)) n := by
      unfold expSum; have : n + 2 = 2 + n := by omega
      rw [this, finSum_split (expTerm h) 2 n, h2]; grind
    rw [hsplit]
    have h1 := abs_finSum_le (fun k => expTerm h (2 + k)) n
    have hpow_le_sq : ∀ k : Nat, pow (abs h) (2 + k) ≤ abs h * abs h := by
      intro k; induction k with
      | zero =>
        change ((1 : R) * abs h) * abs h ≤ abs h * abs h
        rw [one_mul]; exact le_refl _
      | succ j ihj =>
        have hidx : 2 + (j + 1) = (2 + j) + 1 := by omega
        rw [hidx, pow]
        calc pow (abs h) (2 + j) * abs h ≤ pow (abs h) (2 + j) * 1 :=
              mul_le_mul_of_nonneg_left hh (pow_nonneg (abs_nonneg h) _)
          _ = pow (abs h) (2 + j) := mul_one _
          _ ≤ abs h * abs h := ihj
    have h2' : finSum (fun k => abs (expTerm h (2 + k))) n ≤
        finSum (fun k => (abs h * abs h / 2) / pow 2 k) n := by
      apply finSum_le; intro k _
      rw [abs_expTerm]; unfold expTerm
      have hpow := hpow_le_sq k
      have hfk : pow 2 (k + 1) ≤ ofNat (fact (2 + k)) := by
        have hidx : 2 + k = (k + 1) + 1 := by omega
        rw [hidx]; exact fact_ge_two_pow (k + 1)
      have hinv_le : inv (ofNat (fact (2 + k))) ≤ inv (pow 2 (k + 1)) := by
        have hp1 := pow_pos two_pos (k + 1)
        have hp2 := ofNat_pos (fact_pos (2 + k))
        have hm1 := mul_le_mul_of_nonneg_left hfk (inv_pos hp1).1
        rw [inv_mul_cancel (Ne.symm hp1.2)] at hm1
        have hm2 := mul_le_mul_of_nonneg_right hm1 (inv_pos hp2).1
        rwa [one_mul, mul_assoc, mul_inv_cancel (Ne.symm hp2.2), mul_one] at hm2
      have hdiv_eq : (abs h * abs h) / pow 2 (k + 1) = (abs h * abs h / 2) / pow 2 k := by
        have hne1 : pow 2 k ≠ 0 := Ne.symm (pow_pos two_pos k).2
        have hne2 : (2 : R) ≠ 0 := Ne.symm two_pos.2
        change (abs h * abs h) / (pow 2 k * 2) = (abs h * abs h / 2) / pow 2 k
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq hne1 hne2]; grind
      calc pow (abs h) (2 + k) / ofNat (fact (2 + k))
          ≤ (abs h * abs h) / ofNat (fact (2 + k)) :=
            mul_le_mul_of_nonneg_right hpow (inv_pos (ofNat_pos (fact_pos (2 + k)))).1
        _ ≤ (abs h * abs h) / pow 2 (k + 1) :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (abs_nonneg h) (abs_nonneg h))
        _ = (abs h * abs h / 2) / pow 2 k := hdiv_eq
    have h3 := geom_sum_bound (abs h * abs h / 2) (mul_nonneg (mul_nonneg (abs_nonneg h) (abs_nonneg h)) (inv_pos two_pos).1) n
    have h4 : 2 * (abs h * abs h / 2) = abs h * abs h := by
      have h21 : (2 : R) = 1 + 1 := two_eq_one_add_one
      calc 2 * (abs h * abs h / 2) = (1 + 1) * (abs h * abs h / 2) := by rw [h21]
        _ = abs h * abs h / 2 + abs h * abs h / 2 := by grind
        _ = abs h * abs h := half_add_half _
    exact le_trans h1 (le_trans h2' (by rwa [h4] at h3))
  apply Classical.byContradiction; intro hnot
  have hdiff : 0 < abs (exp h - 1 - h) - abs h * abs h := sub_pos.mpr (not_le.mp hnot)
  obtain ⟨N, hN⟩ := exp_tendsto h ((abs (exp h - 1 - h) - abs h * abs h) / 2) (half_pos hdiff)
  let n := N
  have h1 := hsum_bound n
  have h2 := hN (n + 2) (by omega)
  have htri : abs (exp h - 1 - h) ≤ abs (expSum h (n + 2) - 1 - h) + abs (expSum h (n + 2) - exp h) := by
    have heq : exp h - 1 - h = (expSum h (n + 2) - 1 - h) + -(expSum h (n + 2) - exp h) := by grind
    rw [heq]; have := abs_add (expSum h (n + 2) - 1 - h) (-(expSum h (n + 2) - exp h))
    rwa [abs_neg] at this
  have h3 : abs (exp h - 1 - h) ≤ abs h * abs h + (abs (exp h - 1 - h) - abs h * abs h) / 2 :=
    le_trans htri (add_le_add h1 h2)
  have h4 : (abs (exp h - 1 - h) - abs h * abs h) / 2 ≤ 0 := by
    have ha := add_le_add_right h3 (-(abs h * abs h) + -((abs (exp h - 1 - h) - abs h * abs h) / 2))
    have hl : abs (exp h - 1 - h) + (-(abs h * abs h) + -((abs (exp h - 1 - h) - abs h * abs h) / 2)) =
        (abs (exp h - 1 - h) - abs h * abs h) / 2 := by
      have : abs (exp h - 1 - h) + -(abs h * abs h) = abs (exp h - 1 - h) - abs h * abs h := rfl
      rw [← add_assoc, this]
      conv => lhs; arg 1; rw [← half_add_half (abs (exp h - 1 - h) - abs h * abs h)]
      grind
    have hr : abs h * abs h + (abs (exp h - 1 - h) - abs h * abs h) / 2 +
        (-(abs h * abs h) + -((abs (exp h - 1 - h) - abs h * abs h) / 2)) = 0 := by grind
    rwa [hl, hr] at ha
  exact (half_pos hdiff).2 (le_antisymm (half_pos hdiff).1 h4)

/-- Binomial identity for Taylor terms: (x+y)^k / k! = ∑_{j=0}^k (x^j / j!) * (y^(k-j) / (k-j)!). -/
theorem expTerm_add (x y : R) (k : Nat) :
    expTerm (x + y) k = finSum (fun j => expTerm x j * expTerm y (k - j)) (k + 1) := by
  induction k with
  | zero =>
    rw [finSum, finSum, zero_add]; unfold expTerm; rw [pow, pow, pow]
    have hinv1 : inv 1 = 1 := by have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
    change 1 * inv 1 = (1 * inv 1) * (1 * inv 1)
    rw [hinv1]; grind
  | succ m ih =>
    have h1 : ofNat (m + 1) * expTerm (x + y) (m + 1) = (x + y) * expTerm (x + y) m := by
      rw [expTerm_succ, div_eq_mul_inv]
      have hne : ofNat (m + 1) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos m)).2
      calc ofNat (m + 1) * (expTerm (x + y) m * ((x + y) * inv (ofNat (m + 1))))
          = (ofNat (m + 1) * inv (ofNat (m + 1))) * ((x + y) * expTerm (x + y) m) := by grind
        _ = 1 * ((x + y) * expTerm (x + y) m) := by rw [mul_inv_cancel hne]
        _ = (x + y) * expTerm (x + y) m := one_mul _
    have h2 : ofNat (m + 1) * finSum (fun j => expTerm x j * expTerm y (m + 1 - j)) (m + 2) =
        (x + y) * finSum (fun j => expTerm x j * expTerm y (m - j)) (m + 1) := by
      rw [← finSum_const_mul]
      have hterm : ∀ j, j < m + 2 →
          ofNat (m + 1) * (expTerm x j * expTerm y (m + 1 - j)) =
          (ofNat j * expTerm x j) * expTerm y (m + 1 - j) +
          expTerm x j * (ofNat (m + 1 - j) * expTerm y (m + 1 - j)) := by
        intro j hj
        have hsum_nat : ofNat (m + 1) = ofNat j + ofNat (m + 1 - j) := by
          have : m + 1 = j + (m + 1 - j) := by omega
          conv => lhs; rw [this]
          exact ofNat_add j (m + 1 - j)
        rw [hsum_nat]; grind
      have hmul_x : ∀ j, ofNat (j + 1) * expTerm x (j + 1) = x * expTerm x j := by
        intro j; rw [expTerm_succ, div_eq_mul_inv]
        have hne : ofNat (j + 1) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos j)).2
        calc ofNat (j + 1) * (expTerm x j * (x * inv (ofNat (j + 1))))
            = (ofNat (j + 1) * inv (ofNat (j + 1))) * (x * expTerm x j) := by grind
          _ = x * expTerm x j := by rw [mul_inv_cancel hne, one_mul]
      have hmul_y : ∀ j, ofNat (j + 1) * expTerm y (j + 1) = y * expTerm y j := by
        intro j; rw [expTerm_succ, div_eq_mul_inv]
        have hne : ofNat (j + 1) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos j)).2
        calc ofNat (j + 1) * (expTerm y j * (y * inv (ofNat (j + 1))))
            = (ofNat (j + 1) * inv (ofNat (j + 1))) * (y * expTerm y j) := by grind
          _ = y * expTerm y j := by rw [mul_inv_cancel hne, one_mul]
      have hsum_eq : finSum (fun j => ofNat (m + 1) * (expTerm x j * expTerm y (m + 1 - j))) (m + 2) =
          finSum (fun j => (ofNat j * expTerm x j) * expTerm y (m + 1 - j)) (m + 2) +
          finSum (fun j => expTerm x j * (ofNat (m + 1 - j) * expTerm y (m + 1 - j))) (m + 2) := by
        rw [← finSum_add]
        have heq_f : ∀ n, n ≤ m + 2 →
            finSum (fun j => ofNat (m + 1) * (expTerm x j * expTerm y (m + 1 - j))) n =
            finSum (fun j => (ofNat j * expTerm x j) * expTerm y (m + 1 - j) +
              expTerm x j * (ofNat (m + 1 - j) * expTerm y (m + 1 - j))) n := by
          intro n hn; induction n with
          | zero => rfl
          | succ r ihr => simp only [finSum]; rw [ihr (by omega), hterm r (by omega)]
        exact heq_f (m + 2) (Nat.le_refl _)
      rw [hsum_eq]
      have hpart1 : finSum (fun j => (ofNat j * expTerm x j) * expTerm y (m + 1 - j)) (m + 2) =
          x * finSum (fun j => expTerm x j * expTerm y (m - j)) (m + 1) := by
        have hshift : ∀ n, finSum (fun j => (ofNat j * expTerm x j) * expTerm y (m + 1 - j)) (n + 1) =
            finSum (fun j => (x * expTerm x j) * expTerm y (m - j)) n := by
          intro n; induction n with
          | zero =>
            simp only [finSum, zero_add]; change (0 * expTerm x 0) * expTerm y (m + 1 - 0) = 0; grind
          | succ r ihr =>
            conv => lhs; rw [finSum]
            conv => rhs; rw [finSum]
            rw [ihr, hmul_x r]
            have hsub : m + 1 - (r + 1) = m - r := by omega
            rw [hsub]
        rw [hshift (m + 1), ← finSum_const_mul]
        have : ∀ n, finSum (fun j => (x * expTerm x j) * expTerm y (m - j)) n =
            finSum (fun j => x * (expTerm x j * expTerm y (m - j))) n := by
          intro n; induction n with | zero => rfl | succ r ihr => simp only [finSum, ihr]; grind
        exact this (m + 1)
      have hpart2 : finSum (fun j => expTerm x j * (ofNat (m + 1 - j) * expTerm y (m + 1 - j))) (m + 2) =
          y * finSum (fun j => expTerm x j * expTerm y (m - j)) (m + 1) := by
        rw [finSum]
        have hlast : m + 1 - (m + 1) = 0 := by omega
        rw [hlast]
        have hzero : expTerm x (m + 1) * (ofNat 0 * expTerm y 0) = 0 := by change expTerm x (m + 1) * (0 * expTerm y 0) = 0; grind
        rw [hzero, add_zero, ← finSum_const_mul]
        have heq2 : ∀ n, n ≤ m + 1 →
            finSum (fun j => expTerm x j * (ofNat (m + 1 - j) * expTerm y (m + 1 - j))) n =
            finSum (fun j => y * (expTerm x j * expTerm y (m - j))) n := by
          intro n hn; induction n with
          | zero => rfl
          | succ r ihr =>
            simp only [finSum]; rw [ihr (by omega)]
            have hsub : m + 1 - r = (m - r) + 1 := by omega
            rw [hsub, hmul_y (m - r)]; grind
        exact heq2 (m + 1) (Nat.le_refl _)
      rw [hpart1, hpart2]; grind
    rw [ih] at h1
    have heq := h1.trans h2.symm
    have hne : ofNat (m + 1) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos m)).2
    have := congrArg (fun z => inv (ofNat (m + 1)) * z) heq
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel hne, one_mul, one_mul] at this

theorem finSum_tri_eq (f : Nat → Nat → R) (n m : Nat) (hm : m ≤ n) :
    finSum (fun i => finSum (fun j => if i + j < m then f i j else 0) n) n =
    finSum (fun k => finSum (fun i => f i (k - i)) (k + 1)) m := by
  induction m with
  | zero =>
    simp only [finSum]
    have hz : ∀ p, finSum (fun i => finSum (fun j => if i + j < 0 then f i j else 0) n) p = 0 := by
      intro p; induction p with
      | zero => rfl
      | succ r ihr =>
        simp only [finSum, ihr, zero_add]
        have hz2 : ∀ q, finSum (fun j => if r + j < 0 then f r j else 0) q = 0 := by
          intro q; induction q with
          | zero => rfl
          | succ s ihs =>
            simp only [finSum, ihs, zero_add]
            split
            · omega
            · rfl
        exact hz2 n
    exact hz n
  | succ m' ihm =>
    conv => rhs; rw [finSum]
    rw [← ihm (by omega)]
    have hstep : ∀ i,
        finSum (fun j => if i + j < m' + 1 then f i j else 0) n =
        finSum (fun j => if i + j < m' then f i j else 0) n +
        (if i ≤ m' then f i (m' - i) else 0) := by
      intro i
      have hdiff_j : ∀ q, q ≤ n →
          finSum (fun j => if i + j < m' + 1 then f i j else 0) q =
          finSum (fun j => if i + j < m' then f i j else 0) q +
          (if i ≤ m' ∧ m' - i < q then f i (m' - i) else 0) := by
        intro q hq; induction q with
        | zero =>
          simp only [finSum]
          split
          · omega
          · rw [add_zero]
        | succ s ihs =>
          simp only [finSum, ihs (by omega)]
          by_cases h1 : i + s < m'
          · have h2 : i + s < m' + 1 := by omega
            have h3 : ¬(i ≤ m' ∧ m' - i < s) := by omega
            have h4 : ¬(i ≤ m' ∧ m' - i < s + 1) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
          · by_cases h2 : i + s = m'
            · have h3 : i + s < m' + 1 := by omega
              have h4 : ¬(i ≤ m' ∧ m' - i < s) := by omega
              have h5 : i ≤ m' ∧ m' - i < s + 1 := by omega
              have h6 : s = m' - i := by omega
              simp only [h1, h3, h5, ↓reduceIte]; rw [h6]; grind
            · have h3 : ¬(i + s < m' + 1) := by omega
              have h4 : (i ≤ m' ∧ m' - i < s) ↔ (i ≤ m' ∧ m' - i < s + 1) := by omega
              simp only [h1, h3, ↓reduceIte, add_zero]
              by_cases h5 : i ≤ m' ∧ m' - i < s
              · have h6 : i ≤ m' ∧ m' - i < s + 1 := h4.mp h5
                simp only [h5, h6]
              · have h6 : ¬(i ≤ m' ∧ m' - i < s + 1) := fun h => h5 (h4.mpr h)
                simp only [h5, h6, ↓reduceIte]
      have hq := hdiff_j n (Nat.le_refl n)
      by_cases hi : i ≤ m'
      · have hconj : i ≤ m' ∧ m' - i < n := ⟨hi, by omega⟩
        simp only [hi, ↓reduceIte]; simp only [hconj] at hq; exact hq
      · have hconj : ¬(i ≤ m' ∧ m' - i < n) := fun h => hi h.1
        simp only [hi, ↓reduceIte]; simp only [hconj, ↓reduceIte] at hq; exact hq
    have houter : ∀ p, p ≤ n →
        finSum (fun i => finSum (fun j => if i + j < m' + 1 then f i j else 0) n) p =
        finSum (fun i => finSum (fun j => if i + j < m' then f i j else 0) n) p +
        finSum (fun i => if i ≤ m' then f i (m' - i) else 0) p := by
      intro p hp; induction p with
      | zero => simp only [finSum, add_zero]
      | succ r ihr => simp only [finSum, ihr (by omega), hstep r]; grind
    rw [houter n (Nat.le_refl n)]
    congr 1
    have hsp : n = (m' + 1) + (n - (m' + 1)) := by omega
    rw [hsp, finSum_split]
    have hleft : ∀ p, p ≤ m' + 1 →
        finSum (fun i => if i ≤ m' then f i (m' - i) else 0) p =
        finSum (fun i => f i (m' - i)) p := by
      intro p hp; induction p with
      | zero => rfl
      | succ r ihr =>
        simp only [finSum, ihr (by omega)]
        split
        · rfl
        · omega
    have hright : ∀ q, finSum (fun k => if m' + 1 + k ≤ m' then f (m' + 1 + k) (m' - (m' + 1 + k)) else 0) q = 0 := by
      intro q; induction q with
      | zero => rfl
      | succ r ihr =>
        simp only [finSum, ihr, zero_add]
        split
        · omega
        · rfl
    rw [hleft (m' + 1) (Nat.le_refl _), hright, add_zero]

theorem exp_add (x y : R) : exp (x + y) = exp x * exp y := by
  have hprod_bound : ∀ n : Nat,
      abs (expSum x n * expSum y n - expSum (x + y) n) ≤
      expSum (abs x + abs y) (2 * n) - expSum (abs x + abs y) n := by
    intro n
    have hdiag : ∀ f : Nat → Nat → R,
        finSum (fun i => finSum (fun j => f i j) n) n -
        finSum (fun k => finSum (fun i => f i (k - i)) (k + 1)) n =
        finSum (fun i => finSum (fun j => if n ≤ i + j then f i j else 0) n) n := by
      intro f
      have hsplit_sq : finSum (fun i => finSum (fun j => f i j) n) n =
          finSum (fun i => finSum (fun j => if i + j < n then f i j else 0) n) n +
          finSum (fun i => finSum (fun j => if n ≤ i + j then f i j else 0) n) n := by
        rw [← finSum_add]
        have hrow : ∀ i, finSum (fun j => f i j) n =
            finSum (fun j => if i + j < n then f i j else 0) n +
            finSum (fun j => if n ≤ i + j then f i j else 0) n := by
          intro i; rw [← finSum_add]
          have hinner : ∀ m, finSum (fun j => f i j) m =
              finSum (fun j => (if i + j < n then f i j else 0) + (if n ≤ i + j then f i j else 0)) m := by
            intro m; induction m with
            | zero => rfl
            | succ r ihr =>
              simp only [finSum, ihr]
              by_cases hlt : i + r < n
              · have hge : ¬(n ≤ i + r) := by omega
                simp only [hlt, hge, ↓reduceIte, add_zero]
              · have hge : n ≤ i + r := by omega
                simp only [hlt, hge, ↓reduceIte, zero_add]
          exact hinner n
        have houter : ∀ m, finSum (fun i => finSum (fun j => f i j) n) m =
            finSum (fun i => finSum (fun j => if i + j < n then f i j else 0) n +
              finSum (fun j => if n ≤ i + j then f i j else 0) n) m := by
          intro m; induction m with
          | zero => rfl
          | succ r ihr => simp only [finSum, ihr, hrow r]
        exact houter n
      rw [hsplit_sq, finSum_tri_eq f n n (Nat.le_refl n)]; grind
    have hprod_eq : expSum x n * expSum y n =
        finSum (fun i => finSum (fun j => expTerm x i * expTerm y j) n) n := by
      unfold expSum
      have h1 : ∀ m, finSum (expTerm x) m * finSum (expTerm y) n =
          finSum (fun i => finSum (fun j => expTerm x i * expTerm y j) n) m := by
        intro m; induction m with
        | zero => simp [finSum, zero_mul]
        | succ r ihr => simp only [finSum, right_distrib, ihr, finSum_const_mul]
      exact h1 n
    have hxy_eq : expSum (x + y) n =
        finSum (fun k => finSum (fun i => expTerm x i * expTerm y (k - i)) (k + 1)) n := by
      unfold expSum
      have h1 : ∀ m, finSum (expTerm (x + y)) m =
          finSum (fun k => finSum (fun i => expTerm x i * expTerm y (k - i)) (k + 1)) m := by
        intro m; induction m with
        | zero => rfl
        | succ r ihr => simp only [finSum, ihr, expTerm_add]
      exact h1 n
    rw [hprod_eq, hxy_eq, hdiag (fun i j => expTerm x i * expTerm y j)]
    have h1 := abs_finSum_le (fun i => finSum (fun j => if n ≤ i + j then expTerm x i * expTerm y j else 0) n) n
    have h2 : finSum (fun i => abs (finSum (fun j => if n ≤ i + j then expTerm x i * expTerm y j else 0) n)) n ≤
        finSum (fun i => finSum (fun j => if n ≤ i + j then expTerm (abs x) i * expTerm (abs y) j else 0) n) n := by
      apply finSum_le; intro i _
      refine le_trans (abs_finSum_le _ n) (finSum_le fun j _ => ?_)
      by_cases hij : n ≤ i + j
      · simp only [hij, ↓reduceIte, abs_mul, abs_expTerm]; exact le_refl _
      · simp only [hij, ↓reduceIte, abs_of_nonneg (le_refl 0)]; exact le_refl _
    have h3 : finSum (fun i => finSum (fun j => if n ≤ i + j then expTerm (abs x) i * expTerm (abs y) j else 0) n) n ≤
        expSum (abs x + abs y) (2 * n) - expSum (abs x + abs y) n := by
      have hsq_le : expSum (abs x) n * expSum (abs y) n ≤ expSum (abs x + abs y) (2 * n) := by
        have htri2 : expSum (abs x + abs y) (2 * n) =
            finSum (fun i => finSum (fun j => if i + j < 2 * n then expTerm (abs x) i * expTerm (abs y) j else 0) (2 * n)) (2 * n) := by
          have hxy2 : expSum (abs x + abs y) (2 * n) =
              finSum (fun k => finSum (fun i => expTerm (abs x) i * expTerm (abs y) (k - i)) (k + 1)) (2 * n) := by
            unfold expSum
            have hm : ∀ m, finSum (expTerm (abs x + abs y)) m =
                finSum (fun k => finSum (fun i => expTerm (abs x) i * expTerm (abs y) (k - i)) (k + 1)) m := by
              intro m; induction m with | zero => rfl | succ r ihr => simp only [finSum, ihr, expTerm_add]
            exact hm (2 * n)
          rw [hxy2]
          exact (finSum_tri_eq (fun i j => expTerm (abs x) i * expTerm (abs y) j) (2 * n) (2 * n) (Nat.le_refl _)).symm
        rw [htri2]
        have hprod_abs : expSum (abs x) n * expSum (abs y) n =
            finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) n) n := by
          unfold expSum
          have h1' : ∀ m, finSum (expTerm (abs x)) m * finSum (expTerm (abs y)) n =
              finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) n) m := by
            intro m; induction m with | zero => simp [finSum, zero_mul] | succ r ihr => simp only [finSum, right_distrib, ihr, finSum_const_mul]
          exact h1' n
        rw [hprod_abs]
        have h2n : 2 * n = n + n := by omega
        rw [h2n, finSum_split]
        have hnn_outer : 0 ≤ finSum (fun k => finSum (fun j => if n + k + j < n + n then expTerm (abs x) (n + k) * expTerm (abs y) j else 0) (n + n)) n :=
          finSum_nonneg (fun k => finSum_nonneg (fun j => by
            by_cases hlt : n + k + j < n + n
            · simp only [hlt, ↓reduceIte]; exact mul_nonneg (expTerm_nonneg (abs_nonneg x) _) (expTerm_nonneg (abs_nonneg y) _)
            · simp only [hlt, ↓reduceIte]; exact le_refl 0) _) _
        have hle_left : finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) n) n ≤
            finSum (fun i => finSum (fun j => if i + j < n + n then expTerm (abs x) i * expTerm (abs y) j else 0) (n + n)) n := by
          apply finSum_le; intro i hi
          rw [finSum_split]
          have hnn_in : 0 ≤ finSum (fun k => if i + (n + k) < n + n then expTerm (abs x) i * expTerm (abs y) (n + k) else 0) n :=
            finSum_nonneg (fun k => by
              by_cases hlt : i + (n + k) < n + n
              · simp only [hlt, ↓reduceIte]; exact mul_nonneg (expTerm_nonneg (abs_nonneg x) _) (expTerm_nonneg (abs_nonneg y) _)
              · simp only [hlt, ↓reduceIte]; exact le_refl 0) _
          have hle_in : finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) n ≤
              finSum (fun j => if i + j < n + n then expTerm (abs x) i * expTerm (abs y) j else 0) n := by
            apply finSum_le; intro j hj
            have hlt : i + j < n + n := by omega
            simp only [hlt, ↓reduceIte]; exact le_refl _
          exact le_trans hle_in (by have := add_le_add_left hnn_in (finSum (fun j => if i + j < n + n then expTerm (abs x) i * expTerm (abs y) j else 0) n); rwa [add_zero] at this)
        exact le_trans hle_left (by
          have := add_le_add_left hnn_outer (finSum (fun i => finSum (fun j => if i + j < n + n then expTerm (abs x) i * expTerm (abs y) j else 0) (n + n)) n)
          rwa [add_zero] at this)
      have heq_abs : finSum (fun i => finSum (fun j => if n ≤ i + j then expTerm (abs x) i * expTerm (abs y) j else 0) n) n =
          expSum (abs x) n * expSum (abs y) n - expSum (abs x + abs y) n := by
        have hp : expSum (abs x) n * expSum (abs y) n =
            finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) n) n := by
          unfold expSum
          have h1' : ∀ m, finSum (expTerm (abs x)) m * finSum (expTerm (abs y)) n =
              finSum (fun i => finSum (fun j => expTerm (abs x) i * expTerm (abs y) j) n) m := by
            intro m; induction m with | zero => simp [finSum, zero_mul] | succ r ihr => simp only [finSum, right_distrib, ihr, finSum_const_mul]
          exact h1' n
        have hxy : expSum (abs x + abs y) n =
            finSum (fun k => finSum (fun i => expTerm (abs x) i * expTerm (abs y) (k - i)) (k + 1)) n := by
          unfold expSum
          have h1' : ∀ m, finSum (expTerm (abs x + abs y)) m =
              finSum (fun k => finSum (fun i => expTerm (abs x) i * expTerm (abs y) (k - i)) (k + 1)) m := by
            intro m; induction m with | zero => rfl | succ r ihr => simp only [finSum, ihr, expTerm_add]
          exact h1' n
        rw [hp, hxy]; exact (hdiag (fun i j => expTerm (abs x) i * expTerm (abs y) j)).symm
      rw [heq_abs]
      exact add_le_add_right hsq_le (-expSum (abs x + abs y) n)
    exact le_trans h1 (le_trans h2 h3)
  -- Now take n → ∞ using exp_tendsto and expSum_cauchy!
  have hlim_prod : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (expSum x n * expSum y n - exp x * exp y) ≤ ε := by
    intro ε hε
    have hcx : 0 < abs (exp x) + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    have hcy : 0 < abs (exp y) + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    obtain ⟨N1, hN1⟩ := exp_tendsto x (rmin 1 (ε / 2 / (abs (exp y) + 1))) (lt_rmin zero_lt_one (div_pos (half_pos hε) hcy))
    obtain ⟨N2, hN2⟩ := exp_tendsto y (ε / 2 / (abs (exp x) + 2)) (div_pos (half_pos hε) (add_pos_of_nonneg_of_pos (abs_nonneg _) two_pos))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hn2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hident : expSum x n * expSum y n - exp x * exp y =
        (expSum x n - exp x) * exp y + expSum x n * (expSum y n - exp y) := by grind
    rw [hident]
    have hbx : abs (expSum x n) ≤ abs (exp x) + 2 := by
      have h1 : abs (expSum x n) ≤ abs (expSum x n - exp x) + abs (exp x) := by
        have heq : expSum x n = (expSum x n - exp x) + exp x := by grind
        conv => lhs; rw [heq]
        exact abs_add _ _
      have h2 := le_trans hn1 (rmin_le_left _ _)
      calc abs (expSum x n) ≤ 1 + abs (exp x) := le_trans h1 (add_le_add_right h2 _)
        _ = abs (exp x) + 1 := add_comm _ _
        _ ≤ abs (exp x) + 2 := add_le_add_left (by rw [two_eq_one_add_one]; have := add_le_add_left zero_lt_one.1 (1 : R); rwa [add_zero] at this) _
    have ht1 : abs ((expSum x n - exp x) * exp y) ≤ ε / 2 := by
      rw [abs_mul]
      have hle1 := le_trans hn1 (rmin_le_right _ _)
      have hle2 : abs (exp y) ≤ abs (exp y) + 1 := by have := add_le_add_left zero_lt_one.1 (abs (exp y)); rwa [add_zero] at this
      calc abs (expSum x n - exp x) * abs (exp y)
          ≤ (ε / 2 / (abs (exp y) + 1)) * (abs (exp y) + 1) :=
            le_trans (mul_le_mul_of_nonneg_right hle1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hle2 (div_pos (half_pos hε) hcy).1)
        _ = ε / 2 := by rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (Ne.symm hcy.2), mul_one]
    have ht2 : abs (expSum x n * (expSum y n - exp y)) ≤ ε / 2 := by
      rw [abs_mul]
      have hc2 : 0 < abs (exp x) + 2 := add_pos_of_nonneg_of_pos (abs_nonneg _) two_pos
      calc abs (expSum x n) * abs (expSum y n - exp y)
          ≤ (abs (exp x) + 2) * (ε / 2 / (abs (exp x) + 2)) :=
            le_trans (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hbx (div_pos (half_pos hε) hc2).1)
        _ = ε / 2 := by rw [div_eq_mul_inv, mul_comm (ε / 2), ← mul_assoc, mul_inv_cancel (Ne.symm hc2.2), one_mul]
    exact le_trans (abs_add _ _) (by rw [← half_add_half ε]; exact add_le_add ht1 ht2)
  apply lim_unique (exp_tendsto (x + y))
  intro ε hε
  obtain ⟨N1, hN1⟩ := hlim_prod (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := expSum_cauchy (abs x + abs y) (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 (2 * n) n (by have := Nat.le_trans (Nat.le_max_right _ _) hn; omega) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := hprod_bound n
  have hnn : 0 ≤ expSum (abs x + abs y) (2 * n) - expSum (abs x + abs y) n := by
    have hsp : 2 * n = n + n := by omega
    unfold expSum; rw [hsp, finSum_split]
    have heq : finSum (expTerm (abs x + abs y)) n + finSum (fun k => expTerm (abs x + abs y) (n + k)) n - finSum (expTerm (abs x + abs y)) n =
        finSum (fun k => expTerm (abs x + abs y) (n + k)) n := by grind
    rw [heq]; exact finSum_nonneg (fun k => expTerm_nonneg (by rw [← add_zero (0 : R)]; exact add_le_add (abs_nonneg x) (abs_nonneg y)) _) _
  rw [abs_of_nonneg hnn] at h2
  have h3' := le_trans h3 h2
  rw [abs_sub_comm] at h3'
  calc abs (expSum (x + y) n - exp x * exp y)
      ≤ abs (expSum (x + y) n - expSum x n * expSum y n) + abs (expSum x n * expSum y n - exp x * exp y) := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h3' h1
    _ = ε := half_add_half ε

theorem exp_neg_mul (x : R) : exp (-x) * exp x = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]

theorem exp_mul_neg (x : R) : exp x * exp (-x) = 1 := by
  rw [mul_comm]; exact exp_neg_mul x

theorem exp_pos (x : R) : 0 < exp x := by
  have hsq : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add, half_add_half]
  refine ⟨by rw [hsq]; exact sq_nonneg _, fun h0 => ?_⟩
  have h1 : (1 : R) = 0 := by rw [← exp_mul_neg x, ← h0, zero_mul]
  exact zero_ne_one h1.symm

theorem hasDerivAt_exp (x : R) : HasDerivAt exp (exp x) x := by
  intro ε hε
  have hexp : 0 < exp x := exp_pos x
  refine ⟨rmin 1 (ε / exp x), lt_rmin zero_lt_one (div_pos hε hexp), fun h hh => ?_⟩
  have heq : exp (x + h) - exp x - exp x * h = exp x * (exp h - 1 - h) := by
    rw [exp_add]; grind
  rw [heq, abs_mul, abs_of_nonneg hexp.1]
  have h1 := exp_sub_one_sub_le (le_trans hh (rmin_le_left _ _))
  have h2 := le_trans hh (rmin_le_right _ _)
  calc exp x * abs (exp h - 1 - h)
      ≤ exp x * (abs h * abs h) := mul_le_mul_of_nonneg_left h1 hexp.1
    _ ≤ exp x * ((ε / exp x) * abs h) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg h)) hexp.1
    _ = (exp x * (ε / exp x)) * abs h := (mul_assoc _ _ _).symm
    _ = ε * abs h := by rw [div_eq_mul_inv, mul_comm ε, ← mul_assoc, mul_inv_cancel (Ne.symm hexp.2), one_mul]

/-- First-principles Gronwall Exponential Decay Lemma:
    If E'(t) ≤ -r * E(t) for all t ≥ 0, then E(t) ≤ E(0) * exp (-r * t) for all t ≥ 0. -/
theorem gronwall_decay {E E' : R → R} {r : R}
    (hderiv : ∀ t : R, 0 ≤ t → HasDerivAt E (E' t) t)
    (hineq : ∀ t : R, 0 ≤ t → E' t ≤ -(r * E t)) :
    ∀ t : R, 0 ≤ t → E t ≤ E 0 * exp (-(r * t)) := by
  intro t ht
  let g : R → R := fun s => exp (r * s) * E s
  let g' : R → R := fun s => exp (r * s) * (E' s + r * E s)
  have hg_deriv : ∀ s : R, 0 ≤ s → s ≤ t → HasDerivAt g (g' s) s := by
    intro s hs _
    have h1 : HasDerivAt (fun u => exp (r * u)) (r * exp (r * s)) s :=
      hasDerivAt_comp_linear r (hasDerivAt_exp (r * s))
    have h2 := hasDerivAt_mul h1 (hderiv s hs)
    have heq : (r * exp (r * s)) * E s + exp (r * s) * E' s = g' s := by unfold g'; grind
    rwa [heq] at h2
  have hg_nonpos : ∀ s : R, 0 ≤ s → s ≤ t → g' s ≤ 0 := by
    intro s hs _
    unfold g'
    have hsum : E' s + r * E s ≤ 0 := by
      have := add_le_add_right (hineq s hs) (r * E s)
      rwa [neg_add_cancel] at this
    have := mul_le_mul_of_nonneg_left hsum (exp_pos (r * s)).1
    rwa [mul_zero] at this
  have hmono := monotone_of_deriv_nonpos ht hg_deriv hg_nonpos
  have hg0 : g 0 = E 0 := by unfold g; rw [mul_zero, exp_zero, one_mul]
  rw [hg0] at hmono
  have hmul := mul_le_mul_of_nonneg_right hmono (exp_pos (-(r * t))).1
  have hl : g t * exp (-(r * t)) = E t := by
    unfold g
    calc (exp (r * t) * E t) * exp (-(r * t))
        = (exp (r * t) * exp (-(r * t))) * E t := by grind
      _ = 1 * E t := by rw [exp_mul_neg]
      _ = E t := one_mul _
  rwa [hl] at hmul

end R

/-! ==========================================================================
    SECTION 4: COMPLETE RESOLUTION OF OPEN PROBLEM 6 (ARXP-30066)
    Operator L_R u = u_t - ε u_xx + a u + b ∫_0^t e^{-β(t-τ)} u(x,τ) dτ
    for arbitrary real parameters (a, b, ε, β) ∈ ℝ⁴
    ========================================================================== -/

section OpenProblem6

open R

/-! --- 4.1: Exact Parameter Obstruction of the Positivity Hypothesis (a,b,ε,β > 0) --- -/

theorem four_pos : (0 : R) < 4 := by
  have h4 : (4 : R) = 2 + 2 := by change ofNat 4 = ofNat 2 + ofNat 2; exact ofNat_add 2 2
  rw [h4]; exact add_pos two_pos two_pos

theorem three_pos : (0 : R) < 3 := by
  have h3 : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
  rw [h3]; exact add_pos two_pos zero_lt_one

/-- Theorem 4.1a (PSGE Positivity Obstruction):
    For the perturbed sine-Gordon equation (1.2) mapped to L_R via (2.5):
      a = α - 1/ε, b = -a/ε, β = 1/ε (ε > 0),
    we ALWAYS have a * b ≤ 0, so a > 0 and b > 0 can NEVER hold simultaneously.
    Yet the true stability invariants are a + β = α, a*β + b = 0, and ε*β = 1. -/
theorem psge_positivity_impossible (α ε : R) (hε : 0 < ε) :
    let β := inv ε
    let a := α - inv ε
    let b := -(a * inv ε)
    a * b ≤ 0 ∧ ¬(0 < a ∧ 0 < b) ∧ a + β = α ∧ a * β + b = 0 ∧ ε * β = 1 := by
  intro β a b
  have hab : a * b ≤ 0 := by
    have heq : a * b = -(a * a * inv ε) := by unfold b; grind
    rw [heq]
    have hnn : 0 ≤ a * a * inv ε := mul_nonneg (sq_nonneg a) (inv_pos hε).1
    have := neg_le_neg hnn; rwa [neg_zero] at this
  have hnot : ¬(0 < a ∧ 0 < b) := by
    intro ⟨ha, hb⟩
    have hpos := mul_pos ha hb
    exact hpos.2 (le_antisymm hpos.1 hab)
  have hsum : a + β = α := by unfold a β; grind
  have hprod : a * β + b = 0 := by unfold a b β; grind
  have heps : ε * β = 1 := mul_inv_cancel (Ne.symm hε.2)
  exact ⟨hab, hnot, hsum, hprod, heps⟩

/-- Theorem 4.1b (ESJJ Positivity Strip & Exact Invariants):
    For the exponentially shaped Josephson junction (1.8) mapped to L_R via (2.7):
      β = 1/ε, b = β² (1 - α ε), a = (λ²/4 - b) / β (ε > 0),
    we have:
      (1) a + β = α + ε (λ²/4), a*β + b = λ²/4, ε*β = 1;
      (2) (0 < a ∧ 0 < b) ↔ (1 - ε² (λ²/4) < α*ε ∧ α*ε < 1).
    Thus positivity a,b > 0 fails BOTH in the physical regime α*ε + ε²λ²/4 < 1 (where a < 0, b > 0)
    AND in the low-shunt-resistance regime α*ε > 1 (where a > 0, b < 0). -/
theorem esjj_positivity_strip_iff (α ε lam : R) (hε : 0 < ε) :
    let β := inv ε
    let b := β * β * (1 - α * ε)
    let a := (lam * lam / 4 - b) * ε
    a + β = α + ε * (lam * lam / 4) ∧
    a * β + b = lam * lam / 4 ∧
    ε * β = 1 ∧
    ((0 < a ∧ 0 < b) ↔ (1 - ε * ε * (lam * lam / 4) < α * ε ∧ α * ε < 1)) := by
  intro β b a
  have hεβ : ε * β = 1 := mul_inv_cancel (Ne.symm hε.2)
  have hβε : β * ε = 1 := inv_mul_cancel (Ne.symm hε.2)
  have hab_eq : a * β + b = lam * lam / 4 := by
    unfold a
    calc (lam * lam / 4 - b) * ε * β + b
        = (lam * lam / 4 - b) * (ε * β) + b := by grind
      _ = (lam * lam / 4 - b) * 1 + b := by rw [hεβ]
      _ = lam * lam / 4 := by grind
  have hsum_eq : a + β = α + ε * (lam * lam / 4) := by
    unfold a b
    have h1 : β * β * (1 - α * ε) * ε = β - α := by
      calc β * β * (1 - α * ε) * ε
          = β * (β * ε) - α * (β * ε) * (β * ε) := by grind
        _ = β * 1 - α * 1 * 1 := by rw [hβε]
        _ = β - α := by grind
    calc (lam * lam / 4 - β * β * (1 - α * ε)) * ε + β
        = ε * (lam * lam / 4) - β * β * (1 - α * ε) * ε + β := by grind
      _ = ε * (lam * lam / 4) - (β - α) + β := by rw [h1]
      _ = α + ε * (lam * lam / 4) := by grind
  have hiff : (0 < a ∧ 0 < b) ↔ (1 - ε * ε * (lam * lam / 4) < α * ε ∧ α * ε < 1) := by
    have hβpos : 0 < β := inv_pos hε
    have hβ2pos : 0 < β * β := mul_pos hβpos hβpos
    have hb_iff : 0 < b ↔ α * ε < 1 := by
      constructor
      · intro hb
        apply sub_pos.mp
        have hm := mul_pos hb (mul_pos hε hε)
        have heq : b * (ε * ε) = 1 - α * ε := by
          unfold b
          calc β * β * (1 - α * ε) * (ε * ε)
              = (β * ε) * (β * ε) * (1 - α * ε) := by grind
            _ = 1 * 1 * (1 - α * ε) := by rw [hβε]
            _ = 1 - α * ε := by grind
        rwa [heq] at hm
      · intro hlt
        unfold b; exact mul_pos hβ2pos (sub_pos.mpr hlt)
    have ha_iff : 0 < a ↔ 1 - ε * ε * (lam * lam / 4) < α * ε := by
      have ha_mul : a * ε = ε * ε * (lam * lam / 4) + α * ε - 1 := by
        unfold a b
        calc (lam * lam / 4 - β * β * (1 - α * ε)) * ε * ε
            = ε * ε * (lam * lam / 4) - (β * ε) * (β * ε) * (1 - α * ε) := by grind
          _ = ε * ε * (lam * lam / 4) - 1 * 1 * (1 - α * ε) := by rw [hβε]
          _ = ε * ε * (lam * lam / 4) + α * ε - 1 := by grind
      constructor
      · intro ha
        have hpos := mul_pos ha hε
        rw [ha_mul] at hpos
        apply sub_pos.mp
        have heq : α * ε - (1 - ε * ε * (lam * lam / 4)) = ε * ε * (lam * lam / 4) + α * ε - 1 := by grind
        rwa [heq]
      · intro hlt
        have hpos : 0 < a * ε := by
          rw [ha_mul]
          have heq : ε * ε * (lam * lam / 4) + α * ε - 1 = α * ε - (1 - ε * ε * (lam * lam / 4)) := by grind
          rw [heq]; exact sub_pos.mpr hlt
        have hm := mul_pos hpos hβpos
        have hl : a * ε * β = a := by rw [mul_assoc, hεβ, mul_one]
        rwa [hl] at hm
    exact ⟨fun ⟨ha, hb⟩ => ⟨ha_iff.mp ha, hb_iff.mp hb⟩, fun ⟨h1, h2⟩ => ⟨ha_iff.mpr h1, hb_iff.mpr h2⟩⟩
  exact ⟨hsum_eq, hab_eq, hεβ, hiff⟩

/-! --- 4.2: Complete 4-Regime Modal Spectral & Explicit-Solution Classification --- -/

def charPoly (a b ε β k s : R) : R :=
  s * s + (ε * k + a + β) * s + (ε * β * k + a * β + b)

def IsModalSol (a b ε β k : R) (u w : R → R) : Prop :=
  w 0 = 0 ∧
  (∀ t : R, 0 ≤ t → HasDerivAt u (-(ε * k + a) * u t - b * w t) t) ∧
  (∀ t : R, 0 ≤ t → HasDerivAt w (u t - β * w t) t)

/-- Concrete two-exponential solution constructor:
    Given any two roots r1, r2 of charPoly a b ε β k with r1 + r2 = -(ε*k + a + β) and r1 * r2 = ε*β*k + a*β + b,
    the explicit functions
      w(t) = exp(r1*t) - exp(r2*t),
      u(t) = (r1 + β)*exp(r1*t) - (r2 + β)*exp(r2*t)
    satisfy the exact differentiable modal integro-differential system `IsModalSol a b ε β k u w`. -/
theorem two_exp_is_modal_sol (a b ε β k r1 r2 : R)
    (hsum : r1 + r2 = -(ε * k + a + β))
    (hprod : r1 * r2 = ε * β * k + a * β + b) :
    IsModalSol a b ε β k
      (fun t => (r1 + β) * exp (r1 * t) - (r2 + β) * exp (r2 * t))
      (fun t => exp (r1 * t) - exp (r2 * t)) := by
  refine ⟨by dsimp only; rw [mul_zero, mul_zero, exp_zero, sub_self], fun t _ => ?_, fun t _ => ?_⟩
  · have h1 := hasDerivAt_const_mul (r1 + β) (hasDerivAt_comp_linear r1 (hasDerivAt_exp (r1 * t)))
    have h2 := hasDerivAt_const_mul (r2 + β) (hasDerivAt_comp_linear r2 (hasDerivAt_exp (r2 * t)))
    have hd := hasDerivAt_sub h1 h2
    have hr1 : (r1 + β) * r1 = -(ε * k + a) * (r1 + β) - b := by
      have : r1 * r1 + (ε * k + a + β) * r1 + (ε * β * k + a * β + b) = 0 := by
        rw [← hprod]; have : -(ε * k + a + β) = r1 + r2 := hsum.symm
        grind
      grind
    have hr2 : (r2 + β) * r2 = -(ε * k + a) * (r2 + β) - b := by
      have : r2 * r2 + (ε * k + a + β) * r2 + (ε * β * k + a * β + b) = 0 := by
        rw [← hprod]; have : -(ε * k + a + β) = r1 + r2 := hsum.symm
        grind
      grind
    have heq : (r1 + β) * (r1 * exp (r1 * t)) - (r2 + β) * (r2 * exp (r2 * t)) =
        -(ε * k + a) * ((r1 + β) * exp (r1 * t) - (r2 + β) * exp (r2 * t)) -
        b * (exp (r1 * t) - exp (r2 * t)) := by
      calc (r1 + β) * (r1 * exp (r1 * t)) - (r2 + β) * (r2 * exp (r2 * t))
          = ((r1 + β) * r1) * exp (r1 * t) - ((r2 + β) * r2) * exp (r2 * t) := by grind
        _ = (-(ε * k + a) * (r1 + β) - b) * exp (r1 * t) - (-(ε * k + a) * (r2 + β) - b) * exp (r2 * t) := by rw [hr1, hr2]
        _ = -(ε * k + a) * ((r1 + β) * exp (r1 * t) - (r2 + β) * exp (r2 * t)) -
            b * (exp (r1 * t) - exp (r2 * t)) := by grind
    rwa [heq] at hd
  · have h1 := hasDerivAt_comp_linear r1 (hasDerivAt_exp (r1 * t))
    have h2 := hasDerivAt_comp_linear r2 (hasDerivAt_exp (r2 * t))
    have hd := hasDerivAt_sub h1 h2
    have heq : r1 * exp (r1 * t) - r2 * exp (r2 * t) =
        ((r1 + β) * exp (r1 * t) - (r2 + β) * exp (r2 * t)) - β * (exp (r1 * t) - exp (r2 * t)) := by grind
    rwa [heq] at hd

/-- Theorem 4.2a (Complete Hurwitz Stability Criterion for ε > 0):
    For ε > 0, every spatial mode k ≥ 0 is strictly Hurwitz (c1(k) > 0 and c0(k) > 0)
    IF AND ONLY IF a + β > 0 ∧ β ≥ 0 ∧ a*β + b > 0 (arbitrary signs of a and b!). -/
theorem modal_hurwitz_iff (a b ε β : R) (hε : 0 < ε) :
    (∀ k : R, 0 ≤ k → 0 < ε * k + a + β ∧ 0 < ε * β * k + a * β + b) ↔
    (0 < a + β ∧ 0 ≤ β ∧ 0 < a * β + b) := by
  constructor
  · intro hall
    have h0 := hall 0 (le_refl 0)
    rw [mul_zero, zero_add, mul_zero, zero_add] at h0
    refine ⟨h0.1, ?_, h0.2⟩
    apply Classical.byContradiction; intro hnot
    have hβneg : β < 0 := not_le.mp hnot
    have hneg : 0 < -(ε * β) := by
      have : 0 < -β := by have := sub_pos.mpr hβneg; rwa [sub_eq_add_neg, zero_add] at this
      have := mul_pos hε this; rwa [mul_neg] at this
    let k0 := (a * β + b + 1) / (-(ε * β))
    have hk0 : 0 ≤ k0 := (div_pos (add_pos h0.2 zero_lt_one) hneg).1
    have hpos := (hall k0 hk0).2
    have hval : ε * β * k0 + a * β + b = -1 := by
      unfold k0
      have hne : -(ε * β) ≠ 0 := Ne.symm hneg.2
      have hm : (-(ε * β)) * ((a * β + b + 1) / (-(ε * β))) = a * β + b + 1 := by
        rw [div_eq_mul_inv, mul_comm (a * β + b + 1), ← mul_assoc, mul_inv_cancel hne, one_mul]
      have : ε * β * ((a * β + b + 1) / (-(ε * β))) = -((-(ε * β)) * ((a * β + b + 1) / (-(ε * β)))) := by grind
      rw [this, hm]; grind
    rw [hval] at hpos
    have hneg1 : (-1 : R) ≤ 0 := by have := neg_le_neg zero_lt_one.1; rwa [neg_zero] at this
    exact hpos.2 (le_antisymm hpos.1 hneg1)
  · intro ⟨hS, hβ, hP⟩ k hk
    refine ⟨?_, ?_⟩
    · have : ε * k + a + β = ε * k + (a + β) := by grind
      rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg hε.1 hk) hS
    · have : ε * β * k + a * β + b = ε * β * k + (a * β + b) := by grind
      rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hε.1 hβ) hk) hP

/-- Theorem 4.2b (Hadamard Ill-Posedness for ε < 0):
    When ε < 0, for ANY target exponential growth rate M > 0, there exists a spatial mode k ≥ 0
    and an explicit concrete solution (u, w) of `IsModalSol a b ε β k u w` with u(0) > 0 such that
    for all t ≥ 1, w(t) ≥ exp(M * t) / 2 (arbitrarily fast high-frequency exponential blow-up). -/
theorem hadamard_ill_posed_eps_neg (a b ε β M : R) (hε : ε < 0) (hM : 0 < M) :
    ∃ k : R, 0 ≤ k ∧ ∃ u w : R → R, IsModalSol a b ε β k u w ∧ 0 < u 0 ∧
      ∀ t : R, 1 ≤ t → exp (M * t) / 2 ≤ w t := by
  have hnegeps : 0 < -ε := by have := sub_pos.mpr hε; rwa [sub_eq_add_neg, zero_add] at this
  -- Pick K0 large enough so that -c1(k) = (-ε)*k - (a+β) ≥ 2*M + 2 + 2*|β| + 2 and disc > 4
  let B0 := 2 * M + 2 * abs β + abs (a + β) + abs (a * β + b) + 5
  have h5_pos : (0 : R) < 5 := by
    have : (5 : R) = 4 + 1 := by change ofNat 5 = ofNat 4 + ofNat 1; exact ofNat_add 4 1
    rw [this]; exact add_pos four_pos zero_lt_one
  have hB0 : 0 < B0 := by
    have hnn : 0 ≤ 2 * M + 2 * abs β + abs (a + β) + abs (a * β + b) := by
      have h1 := mul_nonneg two_pos.1 hM.1
      have h2 := mul_nonneg two_pos.1 (abs_nonneg β)
      have h12 : 0 ≤ 2 * M + 2 * abs β := by rw [← add_zero (0 : R)]; exact add_le_add h1 h2
      have h123 : 0 ≤ 2 * M + 2 * abs β + abs (a + β) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
      rw [← add_zero (0 : R)]; exact add_le_add h123 (abs_nonneg _)
    exact add_pos_of_nonneg_of_pos hnn h5_pos
  let k := (B0 * B0) / (-ε)
  have hk : 0 ≤ k := (div_pos (mul_pos hB0 hB0) hnegeps).1
  have hkeps : (-ε) * k = B0 * B0 := by
    unfold k; rw [div_eq_mul_inv, mul_comm (B0 * B0), ← mul_assoc, mul_inv_cancel (Ne.symm hnegeps.2), one_mul]
  have hB0_ge5 : 5 ≤ B0 := by
    unfold B0
    have hnn : 0 ≤ 2 * M + 2 * abs β + abs (a + β) + abs (a * β + b) := by
      have h1 := mul_nonneg two_pos.1 hM.1; have h2 := mul_nonneg two_pos.1 (abs_nonneg β)
      have h12 : 0 ≤ 2 * M + 2 * abs β := by rw [← add_zero (0 : R)]; exact add_le_add h1 h2
      have h123 : 0 ≤ 2 * M + 2 * abs β + abs (a + β) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
      rw [← add_zero (0 : R)]; exact add_le_add h123 (abs_nonneg _)
    have := add_le_add_right hnn 5; rwa [zero_add] at this
  have hB0_ge4 : 4 ≤ B0 := by
    have h45 : (4 : R) ≤ 5 := by
      have : (5 : R) = 4 + 1 := by change ofNat 5 = ofNat 4 + ofNat 1; exact ofNat_add 4 1
      rw [this]; have := add_le_add_left zero_lt_one.1 (4 : R); rwa [add_zero] at this
    exact le_trans h45 hB0_ge5
  let c1 := ε * k + a + β
  let c0 := ε * β * k + a * β + b
  have hnegc1 : 2 * B0 ≤ -c1 := by
    have heq : -c1 = B0 * B0 - (a + β) := by unfold c1; rw [← hkeps]; grind
    rw [heq]
    have hle1 : a + β ≤ B0 := by
      have hnn : 0 ≤ 2 * M + 2 * abs β + abs (a * β + b) + 5 := by
        have h1 := mul_nonneg two_pos.1 hM.1; have h2 := mul_nonneg two_pos.1 (abs_nonneg β)
        have h12 : 0 ≤ 2 * M + 2 * abs β := by rw [← add_zero (0 : R)]; exact add_le_add h1 h2
        have h123 : 0 ≤ 2 * M + 2 * abs β + abs (a * β + b) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
        rw [← add_zero (0 : R)]; exact add_le_add h123 h5_pos.1
      have heqB : B0 = abs (a + β) + (2 * M + 2 * abs β + abs (a * β + b) + 5) := by unfold B0; grind
      exact le_trans (le_abs_self _) (by rw [heqB]; have := add_le_add_left hnn (abs (a + β)); rwa [add_zero] at this)
    have h4B : 4 * B0 ≤ B0 * B0 := mul_le_mul_of_nonneg_right hB0_ge4 hB0.1
    have h3B : 3 * B0 ≤ B0 * B0 := by
      have h34 : (3 : R) ≤ 4 := by
        have h4 : (4 : R) = 3 + 1 := by change ofNat 4 = ofNat 3 + ofNat 1; exact ofNat_add 3 1
        rw [h4]; have := add_le_add_left zero_lt_one.1 (3 : R); rwa [add_zero] at this
      exact le_trans (mul_le_mul_of_nonneg_right h34 hB0.1) h4B
    have hsub : 2 * B0 = 3 * B0 - B0 := by grind
    rw [hsub]; exact add_le_add h3B (neg_le_neg hle1)
  have hdisc_ge : 4 ≤ c1 * c1 - 4 * c0 := by
    have hnegc1_big : B0 * B0 - B0 ≤ -c1 := by
      have heq : -c1 = B0 * B0 - (a + β) := by unfold c1; rw [← hkeps]; grind
      rw [heq]
      have hle1 : a + β ≤ B0 := by
        have hnn : 0 ≤ 2 * M + 2 * abs β + abs (a * β + b) + 5 := by
          have h1 := mul_nonneg two_pos.1 hM.1; have h2 := mul_nonneg two_pos.1 (abs_nonneg β)
          have h12 : 0 ≤ 2 * M + 2 * abs β := by rw [← add_zero (0 : R)]; exact add_le_add h1 h2
          have h123 : 0 ≤ 2 * M + 2 * abs β + abs (a * β + b) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
          rw [← add_zero (0 : R)]; exact add_le_add h123 h5_pos.1
        have heqB : B0 = abs (a + β) + (2 * M + 2 * abs β + abs (a * β + b) + 5) := by unfold B0; grind
        exact le_trans (le_abs_self _) (by rw [heqB]; have := add_le_add_left hnn (abs (a + β)); rwa [add_zero] at this)
      exact add_le_add_left (neg_le_neg hle1) (B0 * B0)
    have hpos_sub : 0 ≤ B0 * B0 - B0 := by
      have h1 : B0 ≤ B0 * B0 := by
        have h14 : (1 : R) ≤ 4 := by
          have : (4 : R) = 1 + 3 := by change ofNat 4 = ofNat 1 + ofNat 3; exact ofNat_add 1 3
          rw [this]; have := add_le_add_left three_pos.1 (1 : R); rwa [add_zero] at this
        calc B0 = 1 * B0 := (one_mul B0).symm
          _ ≤ B0 * B0 := mul_le_mul_of_nonneg_right (le_trans h14 hB0_ge4) hB0.1
      exact sub_nonneg.mpr h1
    have hc1sq : (B0 * B0 - B0) * (B0 * B0 - B0) ≤ c1 * c1 := by
      have : c1 * c1 = (-c1) * (-c1) := by grind
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_right hnegc1_big hpos_sub)
        (mul_le_mul_of_nonneg_left hnegc1_big (le_trans hpos_sub hnegc1_big))
    have hc0_ub : 4 * c0 ≤ 2 * B0 * B0 * B0 + 4 * B0 := by
      have heq : c0 = -(B0 * B0) * β + (a * β + b) := by unfold c0; rw [← hkeps]; grind
      rw [heq]
      have hβ_le : 2 * abs β ≤ B0 := by
        have hnn : 0 ≤ 2 * M + abs (a + β) + abs (a * β + b) + 5 := by
          have h1 := mul_nonneg two_pos.1 hM.1
          have h12 : 0 ≤ 2 * M + abs (a + β) := by rw [← add_zero (0 : R)]; exact add_le_add h1 (abs_nonneg _)
          have h123 : 0 ≤ 2 * M + abs (a + β) + abs (a * β + b) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
          rw [← add_zero (0 : R)]; exact add_le_add h123 h5_pos.1
        have heqB : B0 = 2 * abs β + (2 * M + abs (a + β) + abs (a * β + b) + 5) := by unfold B0; grind
        rw [heqB]; have := add_le_add_left hnn (2 * abs β); rwa [add_zero] at this
      have h1 : -(B0 * B0) * β ≤ B0 * B0 * abs β := by
        have : -(B0 * B0) * β = B0 * B0 * (-β) := by grind
        rw [this]; exact mul_le_mul_of_nonneg_left (neg_le_abs_self β) (mul_pos hB0 hB0).1
      have h2 : a * β + b ≤ B0 := by
        have hnn : 0 ≤ 2 * M + 2 * abs β + abs (a + β) + 5 := by
          have h1 := mul_nonneg two_pos.1 hM.1; have h2 := mul_nonneg two_pos.1 (abs_nonneg β)
          have h12 : 0 ≤ 2 * M + 2 * abs β := by rw [← add_zero (0 : R)]; exact add_le_add h1 h2
          have h123 : 0 ≤ 2 * M + 2 * abs β + abs (a + β) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
          rw [← add_zero (0 : R)]; exact add_le_add h123 h5_pos.1
        have heqB : B0 = abs (a * β + b) + (2 * M + 2 * abs β + abs (a + β) + 5) := by unfold B0; grind
        exact le_trans (le_abs_self _) (by rw [heqB]; have := add_le_add_left hnn (abs (a * β + b)); rwa [add_zero] at this)
      have h3 : 4 * (-(B0 * B0) * β + (a * β + b)) ≤ 2 * B0 * B0 * (2 * abs β) + 4 * B0 := by
        have : 4 * (-(B0 * B0) * β + (a * β + b)) = 4 * (-(B0 * B0) * β) + 4 * (a * β + b) := by grind
        rw [this]
        have ha' := mul_le_mul_of_nonneg_left h1 four_pos.1
        have hb' := mul_le_mul_of_nonneg_left h2 four_pos.1
        have heq1 : 4 * (B0 * B0 * abs β) = 2 * B0 * B0 * (2 * abs β) := by grind
        rw [heq1] at ha'; exact add_le_add ha' hb'
      exact le_trans h3 (add_le_add_right (mul_le_mul_of_nonneg_left hβ_le (mul_pos (mul_pos two_pos hB0) hB0).1) _)
    -- Note: (B0^2 - B0)^2 - (2 B0^3 + 4 B0) = (B0 - 4) * (B0^3 + B0) ≥ 1 * B0 ≥ 5 ≥ 4!
    have hpoly : 4 ≤ (B0 * B0 - B0) * (B0 * B0 - B0) - (2 * B0 * B0 * B0 + 4 * B0) := by
      have hid : (B0 * B0 - B0) * (B0 * B0 - B0) - (2 * B0 * B0 * B0 + 4 * B0) =
          (B0 - 4) * (B0 * B0 * B0 + B0) := by grind
      rw [hid]
      have h1 : 1 ≤ B0 - 4 := by
        have h54 : (5 : R) - 4 = 1 := by
          have : (5 : R) = 4 + 1 := by change ofNat 5 = ofNat 4 + ofNat 1; exact ofNat_add 4 1
          rw [this]; grind
        rw [← h54]; exact add_le_add_right hB0_ge5 (-4)
      have h2 : 4 ≤ B0 * B0 * B0 + B0 := by
        have hnn : 0 ≤ B0 * B0 * B0 := mul_nonneg (mul_nonneg hB0.1 hB0.1) hB0.1
        exact le_trans hB0_ge4 (by have := add_le_add_right hnn B0; rwa [zero_add] at this)
      calc (4 : R) = 1 * 4 := (one_mul 4).symm
        _ ≤ (B0 - 4) * 4 := mul_le_mul_of_nonneg_right h1 four_pos.1
        _ ≤ (B0 - 4) * (B0 * B0 * B0 + B0) := mul_le_mul_of_nonneg_left h2 (le_trans zero_lt_one.1 h1)
    exact le_trans hpoly (add_le_add hc1sq (neg_le_neg hc0_ub))
  obtain ⟨d, hd0, hdsq⟩ := sqrt_exists (le_trans four_pos.1 hdisc_ge)
  have hd_ge2 : 2 ≤ d := by
    apply Classical.byContradiction; intro hnot
    have hlt := not_le.mp hnot
    have hsq : d * d < 4 := by
      have : (4 : R) = 2 * 2 := by grind
      rw [this]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlt.1 hd0) (mul_lt_mul_of_pos_right hlt two_pos)
    rw [hdsq] at hsq
    exact hsq.2 (le_antisymm hsq.1 hdisc_ge)
  let r1 := (-c1 + d) / 2
  let r2 := (-c1 - d) / 2
  have hsum : r1 + r2 = -(ε * k + a + β) := by
    unfold r1 r2 c1
    have heq : (- (ε * k + a + β) + d) / 2 + (- (ε * k + a + β) - d) / 2 =
        (- (ε * k + a + β)) / 2 + (- (ε * k + a + β)) / 2 := by
      simp only [div_eq_mul_inv]; grind
    rw [heq, half_add_half]
  have hprod : r1 * r2 = ε * β * k + a * β + b := by
    unfold r1 r2
    have h4 : (4 : R) = 2 * 2 := by grind
    have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
    have h4ne : (4 : R) ≠ 0 := Ne.symm four_pos.2
    have hinv4 : inv 2 * inv 2 = inv 4 := by rw [h4]; exact (inv_mul_eq h2ne h2ne).symm
    calc (-c1 + d) / 2 * ((-c1 - d) / 2)
        = (c1 * c1 - d * d) * (inv 2 * inv 2) := by simp only [div_eq_mul_inv]; grind
      _ = (c1 * c1 - (c1 * c1 - 4 * c0)) * inv 4 := by rw [hdsq, hinv4]
      _ = c0 * (4 * inv 4) := by grind
      _ = c0 := by rw [mul_inv_cancel h4ne, mul_one]
  have hsol := two_exp_is_modal_sol a b ε β k r1 r2 hsum hprod
  have hr1_sub_r2 : 2 ≤ r1 - r2 := by
    have heq : r1 - r2 = d := by
      unfold r1 r2
      have : (-c1 + d) / 2 - (-c1 - d) / 2 = d / 2 + d / 2 := by simp only [div_eq_mul_inv]; grind
      rw [this, half_add_half]
    rw [heq]; exact hd_ge2
  have hr1_ge_M : M ≤ r1 := by
    have h2M : 2 * M ≤ B0 := by
      have hnn : 0 ≤ 2 * abs β + abs (a + β) + abs (a * β + b) + 5 := by
        have h2 := mul_nonneg two_pos.1 (abs_nonneg β)
        have h12 : 0 ≤ 2 * abs β + abs (a + β) := by rw [← add_zero (0 : R)]; exact add_le_add h2 (abs_nonneg _)
        have h123 : 0 ≤ 2 * abs β + abs (a + β) + abs (a * β + b) := by rw [← add_zero (0 : R)]; exact add_le_add h12 (abs_nonneg _)
        rw [← add_zero (0 : R)]; exact add_le_add h123 h5_pos.1
      have heqB : B0 = 2 * M + (2 * abs β + abs (a + β) + abs (a * β + b) + 5) := by unfold B0; grind
      rw [heqB]; have := add_le_add_left hnn (2 * M); rwa [add_zero] at this
    have h2r1 : 2 * M ≤ -c1 + d :=
      le_trans h2M (le_trans (by
        have := add_le_add_left hB0.1 B0; rw [add_zero] at this
        have h2B : B0 + B0 = 2 * B0 := by grind
        rwa [h2B] at this) (le_trans hnegc1 (by have := add_le_add_left hd0 (-c1); rwa [add_zero] at this)))
    have hm := mul_le_mul_of_nonneg_right h2r1 (inv_pos two_pos).1
    have hl : (2 * M) * inv 2 = M := by
      rw [mul_comm 2 M, mul_assoc, mul_inv_cancel (Ne.symm two_pos.2), mul_one]
    rwa [hl] at hm
  refine ⟨k, hk, _, _, hsol, ?_, ?_⟩
  · change 0 < (r1 + β) * exp (r1 * 0) - (r2 + β) * exp (r2 * 0)
    rw [mul_zero, mul_zero, exp_zero, mul_one, mul_one]
    have heq : (r1 + β) - (r2 + β) = r1 - r2 := by grind
    rw [heq]; exact lt_of_lt_of_le two_pos hr1_sub_r2
  · intro t ht
    have ht0 : 0 ≤ t := le_trans zero_lt_one.1 ht
    have hexp_diff : 2 ≤ exp ((r1 - r2) * t) := by
      have hge1 : 1 ≤ (r1 - r2) * t := by
        have h12 : (1 : R) ≤ 2 := by rw [two_eq_one_add_one]; have := add_le_add_left zero_lt_one.1 (1 : R); rwa [add_zero] at this
        calc (1 : R) = 1 * 1 := (one_mul 1).symm
          _ ≤ (r1 - r2) * t := le_trans (mul_le_mul_of_nonneg_right (le_trans h12 hr1_sub_r2) zero_lt_one.1)
              (mul_le_mul_of_nonneg_left ht (le_trans zero_lt_one.1 (le_trans h12 hr1_sub_r2)))
      have h1 := one_add_le_exp (le_trans zero_lt_one.1 hge1)
      have h2 : (2 : R) ≤ 1 + (r1 - r2) * t := by rw [two_eq_one_add_one]; exact add_le_add_left hge1 1
      exact le_trans h2 h1
    have hexp_r2 : exp (r2 * t) ≤ exp (r1 * t) / 2 := by
      have hm := mul_le_mul_of_nonneg_right hexp_diff (exp_pos (r2 * t)).1
      have hr : exp ((r1 - r2) * t) * exp (r2 * t) = exp (r1 * t) := by
        rw [← exp_add]; congr 1; grind
      rw [hr] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos two_pos).1
      have hl : 2 * exp (r2 * t) * inv 2 = exp (r2 * t) := by
        calc 2 * exp (r2 * t) * inv 2 = (2 * inv 2) * exp (r2 * t) := by grind
          _ = exp (r2 * t) := by rw [mul_inv_cancel (Ne.symm two_pos.2), one_mul]
      rwa [hl] at hm2
    have hexp_M : exp (M * t) ≤ exp (r1 * t) := by
      have hdiff : 0 ≤ (r1 - M) * t := mul_nonneg (sub_nonneg.mpr hr1_ge_M) ht0
      have hge1 : 1 ≤ exp ((r1 - M) * t) :=
        le_trans (by have := add_le_add_left hdiff 1; rwa [add_zero] at this) (one_add_le_exp hdiff)
      have hm := mul_le_mul_of_nonneg_right hge1 (exp_pos (M * t)).1
      rw [one_mul, ← exp_add] at hm
      have heq : (r1 - M) * t + M * t = r1 * t := by grind
      rwa [heq] at hm
    have hw_ge : exp (r1 * t) / 2 ≤ exp (r1 * t) - exp (r2 * t) := by
      have h1 := add_le_add_left (neg_le_neg hexp_r2) (exp (r1 * t))
      have hl : exp (r1 * t) + -(exp (r1 * t) / 2) = exp (r1 * t) / 2 := by
        conv => lhs; arg 1; rw [← half_add_half (exp (r1 * t))]
        grind
      rwa [hl] at h1
    exact le_trans (mul_le_mul_of_nonneg_right hexp_M (inv_pos two_pos).1) hw_ge

/-- Theorem 4.2c (Sharp Uniform Spectral Gap in the Extended Stability Region):
    For ε > 0, β > 0, a + β > 0, a*β + b > 0 (arbitrary signs of a, b),
    let μ_spec = min((a+β)/2, min(β, (a*β+b)/(a+β))) > 0.
    Then for ALL k ≥ 0:
      (1) Every real root r of charPoly a b ε β k r = 0 satisfies r ≤ -μ_spec;
      (2) The real part of complex conjugate roots -(ε*k + a + β)/2 satisfies -(ε*k + a + β)/2 ≤ -μ_spec. -/
theorem uniform_spectral_gap_pos (a b ε β : R)
    (hε : 0 < ε) (hβ : 0 < β) (hS : 0 < a + β) (hP : 0 < a * β + b) :
    let μ := rmin ((a + β) / 2) (rmin β ((a * β + b) / (a + β)))
    0 < μ ∧ ∀ k : R, 0 ≤ k →
      (-(ε * k + a + β) / 2 ≤ -μ) ∧
      (∀ r : R, charPoly a b ε β k r = 0 → r ≤ -μ) := by
  intro μ
  have hμ : 0 < μ := lt_rmin (half_pos hS) (lt_rmin hβ (div_pos hP hS))
  refine ⟨hμ, fun k hk => ⟨?_, ?_⟩⟩
  · have h1 : μ ≤ (a + β) / 2 := rmin_le_left _ _
    have h2 : (a + β) / 2 ≤ (ε * k + a + β) / 2 := by
      have hadd : a + β ≤ ε * k + a + β := by
        have := add_le_add_right (mul_nonneg hε.1 hk) (a + β); rw [zero_add] at this
        have heq : ε * k + (a + β) = ε * k + a + β := by grind
        rwa [heq] at this
      exact mul_le_mul_of_nonneg_right hadd (inv_pos two_pos).1
    have := neg_le_neg (le_trans h1 h2)
    have heq : -((ε * k + a + β) / 2) = -(ε * k + a + β) / 2 := by simp only [div_eq_mul_inv]; grind
    rwa [heq] at this
  · intro r hr
    unfold charPoly at hr
    have hc1 : 0 < ε * k + a + β := by
      have : ε * k + a + β = ε * k + (a + β) := by grind
      rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg hε.1 hk) hS
    have hc0 : 0 < ε * β * k + a * β + b := by
      have : ε * β * k + a * β + b = ε * β * k + (a * β + b) := by grind
      rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hε.1 hβ.1) hk) hP
    -- First show r < 0 (if r ≥ 0 then r^2 + c1*r + c0 ≥ c0 > 0, contradicting hr = 0)
    have hr_neg : r ≤ 0 := by
      apply Classical.byContradiction; intro hnot
      have hrp := not_le.mp hnot
      have hpos : 0 < r * r + (ε * k + a + β) * r + (ε * β * k + a * β + b) :=
        add_pos_of_nonneg_of_pos (by rw [← add_zero (0 : R)]; exact add_le_add (sq_nonneg r) (mul_nonneg hc1.1 hrp.1)) hc0
      rw [hr] at hpos; exact hpos.2 rfl
    -- Since r^2 ≥ 0, we have (ε*k + a + β)*r + (ε*β*k + a*β + b) = -r^2 ≤ 0, so r ≤ -c0 / c1!
    have hcr : (ε * k + a + β) * r + (ε * β * k + a * β + b) ≤ 0 := by
      have : (ε * k + a + β) * r + (ε * β * k + a * β + b) = -(r * r) := by grind
      rw [this]; have := neg_le_neg (sq_nonneg r); rwa [neg_zero] at this
    -- And μ * c1 ≤ c0 because μ ≤ β and μ ≤ P / S!
    have hμc1 : μ * (ε * k + a + β) ≤ ε * β * k + a * β + b := by
      have hμ1 : μ ≤ β := le_trans (rmin_le_right _ _) (rmin_le_left _ _)
      have hμ2 : μ ≤ (a * β + b) / (a + β) := le_trans (rmin_le_right _ _) (rmin_le_right _ _)
      have ht1 : μ * (ε * k) ≤ β * (ε * k) := mul_le_mul_of_nonneg_right hμ1 (mul_nonneg hε.1 hk)
      have ht2 : μ * (a + β) ≤ a * β + b := by
        have hm := mul_le_mul_of_nonneg_right hμ2 hS.1
        have hr' : (a * β + b) / (a + β) * (a + β) = a * β + b := by
          rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (Ne.symm hS.2), mul_one]
        rwa [hr'] at hm
      calc μ * (ε * k + a + β) = μ * (ε * k) + μ * (a + β) := by grind
        _ ≤ β * (ε * k) + (a * β + b) := add_le_add ht1 ht2
        _ = ε * β * k + a * β + b := by grind
    -- Therefore c1 * (r + μ) = c1 * r + μ * c1 ≤ c1 * r + c0 ≤ 0!
    have hsum_le : (ε * k + a + β) * (r + μ) ≤ 0 := by
      have : (ε * k + a + β) * (r + μ) = (ε * k + a + β) * r + μ * (ε * k + a + β) := by grind
      rw [this]; exact le_trans (add_le_add_left hμc1 _) hcr
    have hrmu : r + μ ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_left hsum_le (inv_pos hc1).1
      rw [mul_zero, ← mul_assoc, inv_mul_cancel (Ne.symm hc1.2), one_mul] at hm
      exact hm
    have := add_le_add_right hrmu (-μ)
    have hl : (r + μ) + -μ = r := by grind
    rwa [hl, zero_add] at this

/-- Theorem 4.2d (Spectral Gap Degeneration at β = 0):
    When ε > 0, β = 0, a > 0, b > 0, every mode k ≥ 0 is individually Hurwitz,
    YET there is NO uniform spectral gap: for every η > 0 there exists k ≥ 0 and
    a real root r of charPoly a b ε 0 k r = 0 with -η < r ∧ r < 0. -/
theorem beta_zero_no_uniform_gap (a b ε : R) (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) :
    (∀ k : R, 0 ≤ k → 0 < ε * k + a + 0 ∧ 0 < ε * 0 * k + a * 0 + b) ∧
    (∀ η : R, 0 < η → ∃ k : R, 0 ≤ k ∧ ∃ r : R, charPoly a b ε 0 k r = 0 ∧ -η < r ∧ r < 0) := by
  constructor
  · intro k hk
    refine ⟨?_, ?_⟩
    · rw [add_zero]; exact add_pos_of_nonneg_of_pos (mul_nonneg hε.1 hk) ha
    · have : ε * 0 * k + a * 0 + b = b := by grind
      rw [this]; exact hb
  · intro η hη
    -- Pick k ≥ 0 so that c1 = ε*k + a ≥ max(2*b / η, 2*b + 2) + 2
    let C := rmax (2 * b / η) (2 * b + 2) + 2
    have hC_pos : 0 < C :=
      add_pos_of_nonneg_of_pos (le_trans (add_pos (mul_pos two_pos hb) two_pos).1 (le_rmax_right _ _)) two_pos
    let k := C / ε
    have hk : 0 ≤ k := (div_pos hC_pos hε).1
    have hεk : ε * k = C := by
      unfold k; rw [div_eq_mul_inv, mul_comm C, ← mul_assoc, mul_inv_cancel (Ne.symm hε.2), one_mul]
    let c1 := ε * k + a
    have hc1_ge : C ≤ c1 := by
      unfold c1; rw [hεk]; have := add_le_add_left ha.1 C; rwa [add_zero] at this
    have hC_ge2b : 2 * b + 2 < C := by
      have h1 : 2 * b + 2 ≤ rmax (2 * b / η) (2 * b + 2) := le_rmax_right _ _
      have h2 : rmax (2 * b / η) (2 * b + 2) < C := by
        unfold C
        refine ⟨by have := add_le_add_left two_pos.1 (rmax (2 * b / η) (2 * b + 2)); rwa [add_zero] at this, fun heq => ?_⟩
        have : (2 : R) = 0 := by grind
        exact two_pos.2 this.symm
      exact lt_of_le_of_lt h1 h2
    have hc1_pos : 0 < c1 := lt_of_lt_of_le hC_pos hc1_ge
    have hdisc_pos : 0 < c1 * c1 - 4 * b := by
      have h2b_le : 2 * b + 2 ≤ c1 := le_trans hC_ge2b.1 hc1_ge
      have hsq : (2 * b + 2) * (2 * b + 2) ≤ c1 * c1 :=
        le_trans (mul_le_mul_of_nonneg_right h2b_le (add_pos (mul_pos two_pos hb) two_pos).1)
          (mul_le_mul_of_nonneg_left h2b_le hc1_pos.1)
      have hge4 : 4 ≤ (2 * b + 2) * (2 * b + 2) - 4 * b := by
        have hid : (2 * b + 2) * (2 * b + 2) - 4 * b = 4 * b * b + 4 * b + 4 := by grind
        rw [hid]
        have hnn : 0 ≤ 4 * b * b + 4 * b := by
          rw [← add_zero (0 : R)]
          exact add_le_add (mul_nonneg (mul_nonneg four_pos.1 hb.1) hb.1) (mul_nonneg four_pos.1 hb.1)
        have := add_le_add_right hnn 4; rwa [zero_add] at this
      exact lt_of_lt_of_le four_pos (le_trans hge4 (add_le_add_right hsq (-(4 * b))))
    obtain ⟨d, hd0, hdsq⟩ := sqrt_exists hdisc_pos.1
    have hd_lt_c1 : d < c1 := by
      apply Classical.byContradiction; intro hnot
      have hcle : c1 ≤ d := by
        rcases le_total c1 d with h | h
        · exact h
        · by_cases heq : d = c1
          · rw [heq]; exact le_refl _
          · exact absurd ⟨h, heq⟩ hnot
      have hsq : c1 * c1 ≤ d * d :=
        le_trans (mul_le_mul_of_nonneg_right hcle hc1_pos.1) (mul_le_mul_of_nonneg_left hcle hd0)
      rw [hdsq] at hsq
      have h4b : 4 * b ≤ 0 := by
        have := add_le_add_left hsq (-(c1 * c1))
        have hl : -(c1 * c1) + c1 * c1 = 0 := neg_add_cancel _
        have hr : -(c1 * c1) + (c1 * c1 - 4 * b) = -(4 * b) := by grind
        rw [hl, hr] at this
        have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
      exact (mul_pos four_pos hb).2 (le_antisymm (mul_pos four_pos hb).1 h4b)
    let r := (-c1 + d) / 2
    refine ⟨k, hk, r, ?_, ?_, ?_⟩
    · unfold charPoly r
      have h4 : (4 : R) = 2 * 2 := by grind
      have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
      have h4ne : (4 : R) ≠ 0 := Ne.symm four_pos.2
      have hinv4 : inv 2 * inv 2 = inv 4 := by rw [h4]; exact (inv_mul_eq h2ne h2ne).symm
      have hc1_eq : ε * k + a + 0 = c1 := by unfold c1; grind
      have hc0_eq : ε * 0 * k + a * 0 + b = b := by grind
      rw [hc1_eq, hc0_eq]
      calc (-c1 + d) / 2 * ((-c1 + d) / 2) + c1 * ((-c1 + d) / 2) + b
          = (d * d - c1 * c1) * (inv 2 * inv 2) + b := by
              have h2inv : 2 * inv 2 = 1 := mul_inv_cancel h2ne
              have : c1 * ((-c1 + d) / 2) = (2 * c1 * (-c1 + d)) * (inv 2 * inv 2) := by
                rw [div_eq_mul_inv]
                calc c1 * ((-c1 + d) * inv 2) = (2 * inv 2) * (c1 * ((-c1 + d) * inv 2)) := by rw [h2inv, one_mul]
                  _ = (2 * c1 * (-c1 + d)) * (inv 2 * inv 2) := by grind
              rw [this, div_eq_mul_inv]; grind
        _ = (-(4 * b)) * inv 4 + b := by rw [hdsq, hinv4]; grind
        _ = -(b * (4 * inv 4)) + b := by grind
        _ = 0 := by rw [mul_inv_cancel h4ne, mul_one, neg_add_cancel]
    · -- Show -η < r = -2b / (c1 + d) since c1 + d > c1 ≥ C > 2b / η!
      have hprod_eq : (-r) * (c1 + d) = 2 * b := by
        unfold r
        have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
        calc (-((-c1 + d) / 2)) * (c1 + d)
            = (c1 * c1 - d * d) * inv 2 := by simp only [div_eq_mul_inv]; grind
          _ = (4 * b) * inv 2 := by rw [hdsq]; grind
          _ = (2 * b) * (2 * inv 2) := by grind
          _ = 2 * b := by rw [mul_inv_cancel h2ne, mul_one]
      have hcd_gt : 2 * b / η < c1 + d := by
        have h1 : 2 * b / η ≤ rmax (2 * b / η) (2 * b + 2) := le_rmax_left _ _
        have h2 : rmax (2 * b / η) (2 * b + 2) < C := by
          unfold C
          refine ⟨by have := add_le_add_left two_pos.1 (rmax (2 * b / η) (2 * b + 2)); rwa [add_zero] at this, fun heq => ?_⟩
          have : (2 : R) = 0 := by grind
          exact two_pos.2 this.symm
        have h3 : C ≤ c1 + d := le_trans hc1_ge (by have := add_le_add_left hd0 c1; rwa [add_zero] at this)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      have hmul_lt := mul_lt_mul_of_pos_left hcd_gt hη
      have hl : η * (2 * b / η) = 2 * b := by
        rw [div_eq_mul_inv, mul_comm (2 * b), ← mul_assoc, mul_inv_cancel (Ne.symm hη.2), one_mul]
      rw [hl, ← hprod_eq] at hmul_lt
      have hcd_pos : 0 < c1 + d := add_pos_of_pos_of_nonneg hc1_pos hd0
      have hneg_r_lt : -r < η := by
        have hm := mul_lt_mul_of_pos_right hmul_lt (inv_pos hcd_pos)
        have h1 : (-r) * (c1 + d) * inv (c1 + d) = -r := by rw [mul_assoc, mul_inv_cancel (Ne.symm hcd_pos.2), mul_one]
        have h2 : η * (c1 + d) * inv (c1 + d) = η := by rw [mul_assoc, mul_inv_cancel (Ne.symm hcd_pos.2), mul_one]
        rwa [h1, h2] at hm
      have hlt' := sub_pos.mpr hneg_r_lt
      apply sub_pos.mp
      have heq : r - (-η) = η - (-r) := by grind
      rwa [heq]
    · unfold r
      have hnum : -c1 + d < 0 := by
        have := sub_pos.mpr hd_lt_c1
        apply sub_pos.mp
        have heq : 0 - (-c1 + d) = c1 - d := by grind
        rwa [heq]
      have hm := mul_lt_mul_of_pos_right hnum (inv_pos two_pos)
      rwa [zero_mul] at hm

/-- Theorem 4.2e (Instability Outside the Extended Stability Region for ε > 0):
    (1) If a*β + b < 0, the k = 0 mode has a strictly positive real root r > 0 and an explicit
        exponentially growing solution of `IsModalSol a b ε β 0`.
    (2) If β < 0 (even when a + β > 0 and a*β + b > 0!), there exists k ≥ 0 with a strictly positive
        real root r > 0 and an explicit exponentially growing solution of `IsModalSol a b ε β k`. -/
theorem instability_when_det_neg (a b ε β k : R) (hc0 : ε * β * k + a * β + b < 0) :
    ∃ r : R, 0 < r ∧ charPoly a b ε β k r = 0 ∧
      ∃ u w : R → R, IsModalSol a b ε β k u w ∧ 0 < u 0 ∧
        ∀ t : R, 0 ≤ t → exp (r * t) - 1 ≤ w t := by
  let c1 := ε * k + a + β
  let c0 := ε * β * k + a * β + b
  have hneg4c0 : 0 < -(4 * c0) := by
    have : 0 < -c0 := by have := sub_pos.mpr hc0; rwa [sub_eq_add_neg, zero_add] at this
    have := mul_pos four_pos this; rwa [mul_neg] at this
  have hdisc : 0 < c1 * c1 - 4 * c0 := by
    have : c1 * c1 - 4 * c0 = c1 * c1 + -(4 * c0) := rfl
    rw [this]; exact add_pos_of_nonneg_of_pos (sq_nonneg c1) hneg4c0
  obtain ⟨d, hd0, hdsq⟩ := sqrt_exists hdisc.1
  have habs_lt : abs c1 < d := by
    apply Classical.byContradiction; intro hnot
    have hle : d ≤ abs c1 := by
      rcases le_total d (abs c1) with h | h
      · exact h
      · by_cases heq : abs c1 = d
        · rw [heq]; exact le_refl _
        · exact absurd ⟨h, heq⟩ hnot
    have hsq : d * d ≤ c1 * c1 := by
      have : abs c1 * abs c1 = c1 * c1 := by
        rw [← abs_mul, abs_of_nonneg (sq_nonneg c1)]
      rw [← this]
      exact le_trans (mul_le_mul_of_nonneg_right hle hd0) (mul_le_mul_of_nonneg_left hle (abs_nonneg c1))
    rw [hdsq] at hsq
    have h1 : -(4 * c0) ≤ 0 := by
      have := add_le_add_left hsq (-(c1 * c1))
      have hl : -(c1 * c1) + (c1 * c1 - 4 * c0) = -(4 * c0) := by grind
      have hr : -(c1 * c1) + c1 * c1 = 0 := neg_add_cancel _
      rwa [hl, hr] at this
    exact hneg4c0.2 (le_antisymm hneg4c0.1 h1)
  let r1 := (-c1 + d) / 2
  let r2 := (-c1 - d) / 2
  have hr1_pos : 0 < r1 := by
    unfold r1
    have hnum : 0 < -c1 + d := by
      have h1 : c1 ≤ abs c1 := le_abs_self c1
      have hlt : c1 < d := lt_of_le_of_lt h1 habs_lt
      have := sub_pos.mpr hlt
      have heq : d - c1 = -c1 + d := by grind
      rwa [heq] at this
    exact div_pos hnum two_pos
  have hr2_neg : r2 < 0 := by
    unfold r2
    have hnum : -c1 - d < 0 := by
      have h1 : -c1 ≤ abs c1 := neg_le_abs_self c1
      have hlt : -c1 < d := lt_of_le_of_lt h1 habs_lt
      have := sub_pos.mpr hlt
      apply sub_pos.mp
      have heq : 0 - (-c1 - d) = d - (-c1) := by grind
      rwa [heq]
    have hm := mul_lt_mul_of_pos_right hnum (inv_pos two_pos)
    rwa [zero_mul] at hm
  have hsum : r1 + r2 = -(ε * k + a + β) := by
    unfold r1 r2 c1
    have heq : (-(ε * k + a + β) + d) / 2 + (-(ε * k + a + β) - d) / 2 =
        (-(ε * k + a + β)) / 2 + (-(ε * k + a + β)) / 2 := by simp only [div_eq_mul_inv]; grind
    rw [heq, half_add_half]
  have hprod : r1 * r2 = ε * β * k + a * β + b := by
    unfold r1 r2
    have h4 : (4 : R) = 2 * 2 := by grind
    have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
    have h4ne : (4 : R) ≠ 0 := Ne.symm four_pos.2
    have hinv4 : inv 2 * inv 2 = inv 4 := by rw [h4]; exact (inv_mul_eq h2ne h2ne).symm
    calc (-c1 + d) / 2 * ((-c1 - d) / 2)
        = (c1 * c1 - d * d) * (inv 2 * inv 2) := by simp only [div_eq_mul_inv]; grind
      _ = (4 * c0) * inv 4 := by rw [hdsq, hinv4]; grind
      _ = c0 * (4 * inv 4) := by grind
      _ = c0 := by rw [mul_inv_cancel h4ne, mul_one]
  have hroot : charPoly a b ε β k r1 = 0 := by
    unfold charPoly; rw [← hprod]; have : -(ε * k + a + β) = r1 + r2 := hsum.symm; grind
  have hsol := two_exp_is_modal_sol a b ε β k r1 r2 hsum hprod
  refine ⟨r1, hr1_pos, hroot, _, _, hsol, ?_, ?_⟩
  · change 0 < (r1 + β) * exp (r1 * 0) - (r2 + β) * exp (r2 * 0)
    rw [mul_zero, mul_zero, exp_zero, mul_one, mul_one]
    have heq : (r1 + β) - (r2 + β) = r1 - r2 := by grind
    rw [heq]; exact sub_pos.mpr (lt_trans hr2_neg hr1_pos)
  · intro t ht
    have hle1 : exp (r2 * t) ≤ 1 := by
      have hneg_r2 : 0 < -r2 := by have := sub_pos.mpr hr2_neg; rwa [sub_eq_add_neg, zero_add] at this
      have hnn : 0 ≤ (-r2) * t := mul_nonneg hneg_r2.1 ht
      have hge1 : 1 ≤ exp ((-r2) * t) :=
        le_trans (by have := add_le_add_left hnn 1; rwa [add_zero] at this) (one_add_le_exp hnn)
      have hm := mul_le_mul_of_nonneg_right hge1 (exp_pos (r2 * t)).1
      rw [one_mul, ← exp_add] at hm
      have heq : (-r2) * t + r2 * t = 0 := by grind
      rwa [heq, exp_zero] at hm
    exact add_le_add_left (neg_le_neg hle1) (exp (r1 * t))

theorem beta_neg_high_freq_instability (a b ε β : R) (hε : 0 < ε) (hβ : β < 0) :
    ∃ k : R, 0 ≤ k ∧ ∃ r : R, 0 < r ∧ charPoly a b ε β k r = 0 ∧
      ∃ u w : R → R, IsModalSol a b ε β k u w ∧ 0 < u 0 ∧
        ∀ t : R, 0 ≤ t → exp (r * t) - 1 ≤ w t := by
  have hneg : 0 < -(ε * β) := by
    have : 0 < -β := by have := sub_pos.mpr hβ; rwa [sub_eq_add_neg, zero_add] at this
    have := mul_pos hε this; rwa [mul_neg] at this
  let k := (abs (a * β + b) + 1) / (-(ε * β))
  have hk : 0 ≤ k := (div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one) hneg).1
  have hc0 : ε * β * k + a * β + b < 0 := by
    have hmul : ε * β * k = -(abs (a * β + b) + 1) := by
      unfold k
      have hm : (-(ε * β)) * ((abs (a * β + b) + 1) / (-(ε * β))) = abs (a * β + b) + 1 := by
        rw [div_eq_mul_inv, mul_comm (abs (a * β + b) + 1), ← mul_assoc, mul_inv_cancel (Ne.symm hneg.2), one_mul]
      have : ε * β * ((abs (a * β + b) + 1) / (-(ε * β))) = -((-(ε * β)) * ((abs (a * β + b) + 1) / (-(ε * β)))) := by grind
      rw [this, hm]
    rw [hmul]
    have h1 : a * β + b ≤ abs (a * β + b) := le_abs_self _
    have h2 : -(abs (a * β + b) + 1) + (a * β + b) ≤ -1 := by
      have := add_le_add_left h1 (-(abs (a * β + b) + 1))
      have hr : -(abs (a * β + b) + 1) + abs (a * β + b) = -1 := by grind
      rwa [hr] at this
    have heq : -(abs (a * β + b) + 1) + a * β + b = -(abs (a * β + b) + 1) + (a * β + b) := by grind
    rw [heq]
    have hlt0 : (-1 : R) < 0 := by
      apply sub_pos.mp; have : (0 : R) - (-1) = 1 := by grind
      rw [this]; exact zero_lt_one
    exact lt_of_le_of_lt h2 hlt0
  exact ⟨k, hk, instability_when_det_neg a b ε β k hc0⟩

/-! --- 4.3: Unified First-Principles Lyapunov Exponential Decay Theorem --- -/

noncomputable def lyapEnergy (a b ε β k u w : R) : R :=
  ((u - β * w) * (u - β * w) +
   (a + β) * w * (u - β * w) +
   ((ε * β * k + a * β + b) + ((a + β) / 2) * (ε * k + a + β)) * w * w) / 2

noncomputable def lyapRate (S P β : R) : R :=
  rmin (S / 3) (rmin (S * P / (2 * (P + S * S))) (S * β / (2 * (β + S))))

theorem lyapRate_pos {S P β : R} (hS : 0 < S) (hP : 0 < P) (hβ : 0 < β) :
    0 < lyapRate S P β := by
  unfold lyapRate
  refine lt_rmin (div_pos hS three_pos) (lt_rmin ?_ ?_)
  · exact div_pos (mul_pos hS hP) (mul_pos two_pos (add_pos hP (mul_pos hS hS)))
  · exact div_pos (mul_pos hS hβ) (mul_pos two_pos (add_pos hβ hS))

theorem lyapEnergy_coercive (a b ε β k u w : R)
    (hε : 0 < ε) (hβ : 0 < β) (hS : 0 < a + β) (hk : 0 ≤ k) :
    ((u - β * w) * (u - β * w) / 2 + (a * β + b) * w * w) / 2 ≤ lyapEnergy a b ε β k u w := by
  unfold lyapEnergy
  let v := u - β * w
  let S := a + β
  let P := a * β + b
  have hsq : 0 ≤ (v + S * w) * (v + S * w) / 2 := mul_nonneg (sq_nonneg _) (inv_pos two_pos).1
  have hk_nn : 0 ≤ (ε * β * k + (S / 2) * (ε * k)) * w * w := by
    have h1 : 0 ≤ ε * β * k := mul_nonneg (mul_nonneg hε.1 hβ.1) hk
    have h2 : 0 ≤ (S / 2) * (ε * k) := mul_nonneg (half_pos hS).1 (mul_nonneg hε.1 hk)
    have h12 : 0 ≤ ε * β * k + (S / 2) * (ε * k) := by rw [← add_zero (0 : R)]; exact add_le_add h1 h2
    have heq : (ε * β * k + (S / 2) * (ε * k)) * w * w = (ε * β * k + (S / 2) * (ε * k)) * (w * w) := by grind
    rw [heq]; exact mul_nonneg h12 (sq_nonneg w)
  have h2_id : v * v + S * w * v + ((ε * β * k + P) + (S / 2) * (ε * k + S)) * w * w =
      (v * v / 2 + P * w * w) + (v + S * w) * (v + S * w) / 2 + (ε * β * k + (S / 2) * (ε * k)) * w * w := by
    have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
    have h2inv : 2 * inv 2 = 1 := mul_inv_cancel h2ne
    simp only [div_eq_mul_inv]
    have h1 : v * v * inv 2 + (v + S * w) * (v + S * w) * inv 2 =
        v * v * (2 * inv 2) + S * w * v * (2 * inv 2) + S * S * w * w * inv 2 := by grind
    rw [h2inv] at h1
    grind
  have hge : v * v / 2 + P * w * w ≤ v * v + S * w * v + ((ε * β * k + a * β + b) + (S / 2) * (ε * k + S)) * w * w := by
    have hassoc : (ε * β * k + a * β + b) = ε * β * k + P := by unfold P; grind
    rw [hassoc, h2_id]
    have hsum_nn : 0 ≤ (v + S * w) * (v + S * w) / 2 + (ε * β * k + (S / 2) * (ε * k)) * w * w := by
      rw [← add_zero (0 : R)]; exact add_le_add hsq hk_nn
    have := add_le_add_left hsum_nn (v * v / 2 + P * w * w)
    rw [add_zero] at this
    rwa [← add_assoc] at this
  have hge' : (u - β * w) * (u - β * w) / 2 + (a * β + b) * w * w ≤
      (u - β * w) * (u - β * w) + (a + β) * w * (u - β * w) +
      ((ε * β * k + a * β + b) + ((a + β) / 2) * (ε * k + a + β)) * w * w := by
    have h1 : ε * k + S = ε * k + a + β := by unfold S; grind
    rwa [h1] at hge
  exact mul_le_mul_of_nonneg_right hge' (inv_pos two_pos).1

theorem lyapEnergy_upper (a b ε β k u w : R)
    (hε : 0 < ε) (hS : 0 < a + β) (hk : 0 ≤ k) :
    lyapEnergy a b ε β k u w ≤
      (3 / 2 * ((u - β * w) * (u - β * w)) +
       (((a * β + b) + (a + β) * (a + β)) + ε * (β + (a + β)) * k) * w * w) / 2 := by
  unfold lyapEnergy
  let v := u - β * w
  let S := a + β
  let P := a * β + b
  have hsq : 0 ≤ (v - S * w) * (v - S * w) / 2 := mul_nonneg (sq_nonneg _) (inv_pos two_pos).1
  have hk_nn : 0 ≤ (S / 2) * (ε * k) * w * w := by
    have : (S / 2) * (ε * k) * w * w = ((S / 2) * (ε * k)) * (w * w) := by grind
    rw [this]; exact mul_nonneg (mul_nonneg (half_pos hS).1 (mul_nonneg hε.1 hk)) (sq_nonneg w)
  have hdiff : (3 / 2 * (v * v) + ((P + S * S) + ε * (β + S) * k) * w * w) -
      (v * v + S * w * v + ((ε * β * k + P) + (S / 2) * (ε * k + S)) * w * w) =
      (v - S * w) * (v - S * w) / 2 + (S / 2) * (ε * k) * w * w := by
    have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
    have h2inv : 2 * inv 2 = 1 := mul_inv_cancel h2ne
    simp only [div_eq_mul_inv]
    have h3 : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
    have h32 : 3 * inv 2 - 1 = inv 2 := by
      calc 3 * inv 2 - 1 = (2 + 1) * inv 2 - 1 := by rw [h3]
        _ = 2 * inv 2 + inv 2 - 1 := by grind
        _ = inv 2 := by rw [h2inv]; grind
    have hsub : 3 * inv 2 * (v * v) - v * v = v * v * inv 2 := by
      calc 3 * inv 2 * (v * v) - v * v = (3 * inv 2 - 1) * (v * v) := by grind
        _ = inv 2 * (v * v) := by rw [h32]
        _ = v * v * inv 2 := by grind
    have h1 : (v - S * w) * (v - S * w) * inv 2 = v * v * inv 2 - S * w * v * (2 * inv 2) + S * S * w * w * inv 2 := by grind
    rw [h2inv] at h1
    have hS2 : S * S - S * inv 2 * S = S * S * inv 2 := by
      calc S * S - S * inv 2 * S = S * S * (2 * inv 2) - S * S * inv 2 := by rw [h2inv]; grind
        _ = S * S * inv 2 := by grind
    have hSk : ε * S * k - S * inv 2 * (ε * k) = S * inv 2 * (ε * k) := by
      calc ε * S * k - S * inv 2 * (ε * k) = (ε * S * k) * (2 * inv 2) - S * inv 2 * (ε * k) := by rw [h2inv]; grind
        _ = S * inv 2 * (ε * k) := by grind
    grind
  have hle : (u - β * w) * (u - β * w) + (a + β) * w * (u - β * w) +
      ((ε * β * k + a * β + b) + ((a + β) / 2) * (ε * k + a + β)) * w * w ≤
      3 / 2 * ((u - β * w) * (u - β * w)) + (((a * β + b) + (a + β) * (a + β)) + ε * (β + (a + β)) * k) * w * w := by
    have h1 : ε * β * k + a * β + b = ε * β * k + P := by unfold P; grind
    have h2 : ε * k + a + β = ε * k + S := by unfold S; grind
    change v * v + S * w * v + ((ε * β * k + a * β + b) + (S / 2) * (ε * k + a + β)) * w * w ≤
      3 / 2 * (v * v) + ((P + S * S) + ε * (β + S) * k) * w * w
    rw [h1, h2]
    apply sub_nonneg.mp; rw [hdiff]
    rw [← add_zero (0 : R)]; exact add_le_add hsq hk_nn
  exact mul_le_mul_of_nonneg_right hle (inv_pos two_pos).1

/-- Theorem 4.3a (Unified First-Principles Modal Lyapunov Exponential Decay):
    For ALL (a, b, ε, β) in the extended stability region
      ε > 0, β > 0, a + β > 0, a*β + b > 0
    (with COMPLETELY ARBITRARY SIGNS of a and b!) and ANY spatial mode k ≥ 0,
    every differentiable solution (u, w) of `IsModalSol a b ε β k u w` decays exponentially:
      E_k(u(t), w(t)) ≤ E_k(u(0), w(0)) * exp(-2 * μ * t)   ∀ t ≥ 0,
    with uniform (k- and ε-independent) rate μ = lyapRate (a + β) (a*β + b) β > 0! -/
theorem lyapEnergy_exponential_decay (a b ε β k : R)
    (hε : 0 < ε) (hβ : 0 < β) (hS : 0 < a + β) (hP : 0 < a * β + b) (hk : 0 ≤ k)
    (u w : R → R) (hsol : IsModalSol a b ε β k u w) :
    let μ := lyapRate (a + β) (a * β + b) β
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      lyapEnergy a b ε β k (u t) (w t) ≤
        lyapEnergy a b ε β k (u 0) (w 0) * exp (-(2 * μ * t)) := by
  intro μ
  have hμ : 0 < μ := lyapRate_pos hS hP hβ
  refine ⟨hμ, ?_⟩
  let S := a + β
  let P := a * β + b
  let c1 := ε * k + S
  let c0 := ε * β * k + P
  let E : R → R := fun t => lyapEnergy a b ε β k (u t) (w t)
  let D : R → R := fun t => (c1 - S / 2) * ((u t - β * w t) * (u t - β * w t)) + (S / 2) * c0 * (w t * w t)
  have hderiv : ∀ t : R, 0 ≤ t → HasDerivAt E (-(D t)) t := by
    intro t ht
    have hu := hsol.2.1 t ht
    have hw := hsol.2.2 t ht
    have hv : HasDerivAt (fun s => u s - β * w s) (-(c1 * (u t - β * w t) + c0 * w t)) t := by
      have h1 := hasDerivAt_sub hu (hasDerivAt_const_mul β hw)
      have heq : (-(ε * k + a) * u t - b * w t) - β * (u t - β * w t) =
          -(c1 * (u t - β * w t) + c0 * w t) := by unfold c1 c0 S P; grind
      rwa [heq] at h1
    have hsq_v := hasDerivAt_sq hv
    have hprod_wv := hasDerivAt_const_mul S (hasDerivAt_mul hw hv)
    have hsq_w := hasDerivAt_const_mul (c0 + (S / 2) * c1) (hasDerivAt_sq hw)
    have htot := hasDerivAt_const_mul (inv 2) (hasDerivAt_add (hasDerivAt_add hsq_v hprod_wv) hsq_w)
    have hfn : (fun s => inv 2 * (((u s - β * w s) * (u s - β * w s) + S * (w s * (u s - β * w s))) +
        (c0 + (S / 2) * c1) * (w s * w s))) = E := by
      funext s; unfold E lyapEnergy c1 c0 S P; simp only [div_eq_mul_inv]; grind
    rw [hfn] at htot
    have hd_eq : inv 2 * ((2 * (u t - β * w t) * -(c1 * (u t - β * w t) + c0 * w t) +
        S * ((u t - β * w t) * (u t - β * w t) + w t * -(c1 * (u t - β * w t) + c0 * w t))) +
        (c0 + (S / 2) * c1) * (2 * w t * (u t - β * w t))) = -(D t) := by
      unfold D
      have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
      have h2inv : 2 * inv 2 = 1 := mul_inv_cancel h2ne
      simp only [div_eq_mul_inv]
      let vt := u t - β * w t
      let wt := w t
      calc inv 2 * ((2 * vt * -(c1 * vt + c0 * wt) + S * (vt * vt + wt * -(c1 * vt + c0 * wt))) +
              (c0 + S * inv 2 * c1) * (2 * wt * vt))
          = (2 * inv 2) * (-(c1 * vt * vt) - c0 * vt * wt + c0 * wt * vt) +
            S * inv 2 * vt * vt - S * inv 2 * c1 * wt * vt + (2 * inv 2) * (S * inv 2 * c1 * wt * vt) -
            S * inv 2 * c0 * wt * wt := by grind
        _ = 1 * (-(c1 * vt * vt) - c0 * vt * wt + c0 * wt * vt) +
            S * inv 2 * vt * vt - S * inv 2 * c1 * wt * vt + 1 * (S * inv 2 * c1 * wt * vt) -
            S * inv 2 * c0 * wt * wt := by rw [h2inv]
        _ = -((c1 - S * inv 2) * (vt * vt) + S * inv 2 * c0 * (wt * wt)) := by grind
    rwa [hd_eq] at htot
  have hineq : ∀ t : R, 0 ≤ t → -(D t) ≤ -(2 * μ * E t) := by
    intro t _
    apply neg_le_neg
    have hup := lyapEnergy_upper a b ε β k (u t) (w t) hε hS hk
    have h2E : 2 * E t ≤ 3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
        ((P + S * S) + ε * (β + S) * k) * (w t * w t) := by
      have hm := mul_le_mul_of_nonneg_left hup two_pos.1
      have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
      have hr : 2 * ((3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
          (((a * β + b) + (a + β) * (a + β)) + ε * (β + (a + β)) * k) * w t * w t) / 2) =
          3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
          ((P + S * S) + ε * (β + S) * k) * (w t * w t) := by
        unfold S P; rw [div_eq_mul_inv]
        calc 2 * ((3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
              (((a * β + b) + (a + β) * (a + β)) + ε * (β + (a + β)) * k) * w t * w t) * inv 2)
            = (2 * inv 2) * (3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
              (((a * β + b) + (a + β) * (a + β)) + ε * (β + (a + β)) * k) * (w t * w t)) := by grind
          _ = 3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
              (((a * β + b) + (a + β) * (a + β)) + ε * (β + (a + β)) * k) * (w t * w t) := by rw [mul_inv_cancel h2ne, one_mul]
      rwa [hr] at hm
    have hμ1 : μ * (3 / 2) ≤ c1 - S / 2 := by
      have hle : μ ≤ S / 3 := rmin_le_left _ _
      have hm := mul_le_mul_of_nonneg_right hle (div_pos three_pos two_pos).1
      have hr : (S / 3) * (3 / 2) = S / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc S * inv 3 * (3 * inv 2) = S * (inv 3 * 3) * inv 2 := by grind
          _ = S * 1 * inv 2 := by rw [inv_mul_cancel (Ne.symm three_pos.2)]
          _ = S * inv 2 := by grind
      rw [hr] at hm
      have hge : S / 2 ≤ c1 - S / 2 := by
        unfold c1
        have heq : (ε * k + S) - S / 2 = ε * k + S / 2 := by
          conv => lhs; arg 1; arg 2; rw [← half_add_half S]
          grind
        rw [heq]; have := add_le_add_right (mul_nonneg hε.1 hk) (S / 2); rwa [zero_add] at this
      exact le_trans hm hge
    have hμ2 : μ * (P + S * S) ≤ (S / 2) * P := by
      have hle : μ ≤ S * P / (2 * (P + S * S)) := le_trans (rmin_le_right _ _) (rmin_le_left _ _)
      have hden := add_pos hP (mul_pos hS hS)
      have hm := mul_le_mul_of_nonneg_right hle hden.1
      have hr : S * P / (2 * (P + S * S)) * (P + S * S) = (S / 2) * P := by
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq (Ne.symm two_pos.2) (Ne.symm hden.2)]
        calc S * P * (inv 2 * inv (P + S * S)) * (P + S * S)
            = S * inv 2 * P * (inv (P + S * S) * (P + S * S)) := by grind
          _ = S * inv 2 * P * 1 := by rw [inv_mul_cancel (Ne.symm hden.2)]
          _ = S * inv 2 * P := mul_one _
      rwa [hr] at hm
    have hμ3 : μ * (ε * (β + S) * k) ≤ (S / 2) * (ε * β * k) := by
      have hle : μ ≤ S * β / (2 * (β + S)) := le_trans (rmin_le_right _ _) (rmin_le_right _ _)
      have hden := add_pos hβ hS
      have hm := mul_le_mul_of_nonneg_right hle hden.1
      have hr : S * β / (2 * (β + S)) * (β + S) = (S / 2) * β := by
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq (Ne.symm two_pos.2) (Ne.symm hden.2)]
        calc S * β * (inv 2 * inv (β + S)) * (β + S)
            = S * inv 2 * β * (inv (β + S) * (β + S)) := by grind
          _ = S * inv 2 * β * 1 := by rw [inv_mul_cancel (Ne.symm hden.2)]
          _ = S * inv 2 * β := mul_one _
      rw [hr] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hε.1 hk)
      have hl : μ * (β + S) * (ε * k) = μ * (ε * (β + S) * k) := by grind
      have hr' : (S / 2) * β * (ε * k) = (S / 2) * (ε * β * k) := by grind
      rwa [hl, hr'] at hm2
    have hD_ge : μ * (2 * E t) ≤ D t := by
      have h1 := mul_le_mul_of_nonneg_left h2E hμ.1
      have h2 : μ * (3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
          ((P + S * S) + ε * (β + S) * k) * (w t * w t)) ≤ D t := by
        unfold D c0
        have heq1 : μ * (3 / 2 * ((u t - β * w t) * (u t - β * w t)) +
            ((P + S * S) + ε * (β + S) * k) * (w t * w t)) =
            (μ * (3 / 2)) * ((u t - β * w t) * (u t - β * w t)) +
            (μ * (P + S * S) + μ * (ε * (β + S) * k)) * (w t * w t) := by grind
        have heq2 : (c1 - S / 2) * ((u t - β * w t) * (u t - β * w t)) +
            (S / 2) * (ε * β * k + P) * (w t * w t) =
            (c1 - S / 2) * ((u t - β * w t) * (u t - β * w t)) +
            ((S / 2) * P + (S / 2) * (ε * β * k)) * (w t * w t) := by grind
        rw [heq1, heq2]
        exact add_le_add (mul_le_mul_of_nonneg_right hμ1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (add_le_add hμ2 hμ3) (sq_nonneg _))
      exact le_trans h1 h2
    have heq : 2 * μ * E t = μ * (2 * E t) := by grind
    rwa [heq]
  exact gronwall_decay hderiv hineq

/-- Theorem 4.3b (Explicit Exponential Decay of State Variables w(t)² and u(t)²):
    From coercivity of `lyapEnergy`, both w(t)² and u(t)² decay exponentially at rate 2*μ! -/
theorem modal_u_w_exponential_decay (a b ε β k : R)
    (hε : 0 < ε) (hβ : 0 < β) (hS : 0 < a + β) (hP : 0 < a * β + b) (hk : 0 ≤ k)
    (u w : R → R) (hsol : IsModalSol a b ε β k u w) :
    let μ := lyapRate (a + β) (a * β + b) β
    let E0 := lyapEnergy a b ε β k (u 0) (w 0)
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      (a * β + b) * (w t * w t) ≤ 2 * E0 * exp (-(2 * μ * t)) ∧
      u t * u t ≤ (8 + 4 * β * β / (a * β + b)) * E0 * exp (-(2 * μ * t)) := by
  intro μ E0
  obtain ⟨hμ, hdec⟩ := lyapEnergy_exponential_decay a b ε β k hε hβ hS hP hk u w hsol
  refine ⟨hμ, fun t ht => ?_⟩
  have hcoer := lyapEnergy_coercive a b ε β k (u t) (w t) hε hβ hS hk
  have hEt := hdec t ht
  have h2_le : (u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t ≤
      2 * E0 * exp (-(2 * μ * t)) := by
    have hm := mul_le_mul_of_nonneg_left (le_trans hcoer hEt) two_pos.1
    have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
    have hl : 2 * (((u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t) / 2) =
        (u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t := by
      rw [div_eq_mul_inv]
      calc 2 * (((u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t) * inv 2)
          = (2 * inv 2) * ((u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t) := by grind
        _ = (u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t := by rw [mul_inv_cancel h2ne, one_mul]
    have hr : 2 * (E0 * exp (-(2 * μ * t))) = 2 * E0 * exp (-(2 * μ * t)) := by grind
    rwa [hl, hr] at hm
  have hv_nn : 0 ≤ (u t - β * w t) * (u t - β * w t) / 2 := mul_nonneg (sq_nonneg _) (inv_pos two_pos).1
  have hw_nn : 0 ≤ (a * β + b) * w t * w t := by
    have : (a * β + b) * w t * w t = (a * β + b) * (w t * w t) := by grind
    rw [this]; exact mul_nonneg hP.1 (sq_nonneg _)
  have hw_bound : (a * β + b) * (w t * w t) ≤ 2 * E0 * exp (-(2 * μ * t)) := by
    have h1 : (a * β + b) * w t * w t ≤ (u t - β * w t) * (u t - β * w t) / 2 + (a * β + b) * w t * w t := by
      have := add_le_add_right hv_nn ((a * β + b) * w t * w t); rwa [zero_add] at this
    have heq : (a * β + b) * (w t * w t) = (a * β + b) * w t * w t := by grind
    rw [heq]; exact le_trans h1 h2_le
  have hv_bound : (u t - β * w t) * (u t - β * w t) ≤ 4 * E0 * exp (-(2 * μ * t)) := by
    have h1 : (u t - β * w t) * (u t - β * w t) / 2 ≤ 2 * E0 * exp (-(2 * μ * t)) :=
      le_trans (by have := add_le_add_left hw_nn ((u t - β * w t) * (u t - β * w t) / 2); rwa [add_zero] at this) h2_le
    have hm := mul_le_mul_of_nonneg_left h1 two_pos.1
    have hl : 2 * ((u t - β * w t) * (u t - β * w t) / 2) = (u t - β * w t) * (u t - β * w t) := by
      rw [div_eq_mul_inv]
      calc 2 * ((u t - β * w t) * (u t - β * w t) * inv 2)
          = (2 * inv 2) * ((u t - β * w t) * (u t - β * w t)) := by grind
        _ = (u t - β * w t) * (u t - β * w t) := by rw [mul_inv_cancel (Ne.symm two_pos.2), one_mul]
    have hr : 2 * (2 * E0 * exp (-(2 * μ * t))) = 4 * E0 * exp (-(2 * μ * t)) := by grind
    rwa [hl, hr] at hm
  have hu_sq_le : u t * u t ≤ 2 * ((u t - β * w t) * (u t - β * w t)) + 2 * (β * β * (w t * w t)) := by
    have hdiff : 2 * ((u t - β * w t) * (u t - β * w t)) + 2 * (β * β * (w t * w t)) - u t * u t =
        (u t - 2 * β * w t) * (u t - 2 * β * w t) := by grind
    apply sub_nonneg.mp; rw [hdiff]; exact sq_nonneg _
  have hw2_bound : β * β * (w t * w t) ≤ (2 * β * β / (a * β + b)) * E0 * exp (-(2 * μ * t)) := by
    have hm := mul_le_mul_of_nonneg_left hw_bound (mul_nonneg (sq_nonneg β) (inv_pos hP).1)
    have hl : (β * β * inv (a * β + b)) * ((a * β + b) * (w t * w t)) = β * β * (w t * w t) := by
      calc (β * β * inv (a * β + b)) * ((a * β + b) * (w t * w t))
          = (inv (a * β + b) * (a * β + b)) * (β * β * (w t * w t)) := by grind
        _ = β * β * (w t * w t) := by rw [inv_mul_cancel (Ne.symm hP.2), one_mul]
    have hr : (β * β * inv (a * β + b)) * (2 * E0 * exp (-(2 * μ * t))) =
        (2 * β * β / (a * β + b)) * E0 * exp (-(2 * μ * t)) := by
      rw [div_eq_mul_inv]; grind
    rwa [hl, hr] at hm
  have hu_bound : u t * u t ≤ (8 + 4 * β * β / (a * β + b)) * E0 * exp (-(2 * μ * t)) := by
    have h1 := mul_le_mul_of_nonneg_left hv_bound two_pos.1
    have h2 := mul_le_mul_of_nonneg_left hw2_bound two_pos.1
    have hsum := add_le_add h1 h2
    have hr : 2 * (4 * E0 * exp (-(2 * μ * t))) + 2 * ((2 * β * β / (a * β + b)) * E0 * exp (-(2 * μ * t))) =
        (8 + 4 * β * β / (a * β + b)) * E0 * exp (-(2 * μ * t)) := by
      simp only [div_eq_mul_inv]; grind
    rw [hr] at hsum
    exact le_trans hu_sq_le hsum
  exact ⟨hw_bound, hu_bound⟩

/-- Theorem 4.3c (Shifted Dirichlet Mode Exponential Decay — Covers a*β + b ≤ 0, e.g. PSGE!):
    If k ≥ k1 > 0 and 0 < a*β + b + ε*β*k1 (even when a*β + b = 0 or negative!),
    then shifting a_eff = a + ε*k1, k_eff = k - k1 ≥ 0 reduces identically to Theorem 4.3a! -/
theorem dirichlet_shifted_exponential_decay (a b ε β k1 k : R)
    (hε : 0 < ε) (hβ : 0 < β) (hS : 0 < a + β) (hk1 : 0 ≤ k1) (hk : k1 ≤ k)
    (hP_eff : 0 < a * β + b + ε * β * k1)
    (u w : R → R) (hsol : IsModalSol a b ε β k u w) :
    let a_eff := a + ε * k1
    let k_eff := k - k1
    let μ := lyapRate (a_eff + β) (a_eff * β + b) β
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      lyapEnergy a_eff b ε β k_eff (u t) (w t) ≤
        lyapEnergy a_eff b ε β k_eff (u 0) (w 0) * exp (-(2 * μ * t)) := by
  intro a_eff k_eff μ
  have hS_eff : 0 < a_eff + β := by
    have : a_eff + β = ε * k1 + (a + β) := by unfold a_eff; grind
    rw [this]; exact add_pos_of_nonneg_of_pos (mul_nonneg hε.1 hk1) hS
  have hP_eff' : 0 < a_eff * β + b := by
    have : a_eff * β + b = a * β + b + ε * β * k1 := by unfold a_eff; grind
    rwa [this]
  have hk_eff : 0 ≤ k_eff := sub_nonneg.mpr hk
  have hsol_eff : IsModalSol a_eff b ε β k_eff u w := by
    refine ⟨hsol.1, fun t ht => ?_, hsol.2.2⟩
    have h1 := hsol.2.1 t ht
    have heq : -(ε * k + a) * u t - b * w t = -(ε * k_eff + a_eff) * u t - b * w t := by
      unfold a_eff k_eff; grind
    rwa [heq] at h1
  exact lyapEnergy_exponential_decay a_eff b ε β k_eff hε hβ hS_eff hP_eff' hk_eff u w hsol_eff

/-! --- 4.4: Direct Corollaries for Physical Josephson Junctions Beyond a, b > 0 --- -/

/-- Corollary 4.4a (Physical ESJJ Regime with a < 0, b > 0):
    In the standard physical ESJJ regime α*ε + ε²λ²/4 < 1, we have a < 0 (outside De Angelis-Renno),
    yet every spatial mode k ≥ 0 decays exponentially at uniform rate μ > 0! -/
theorem esjj_physical_negative_a_decay (α ε lam k : R)
    (hα : 0 < α) (hε : 0 < ε) (hlam : lam ≠ 0) (hk : 0 ≤ k)
    (hphys : α * ε + ε * ε * (lam * lam / 4) < 1)
    (u w : R → R)
    (hsol : IsModalSol ((lam * lam / 4 - inv ε * inv ε * (1 - α * ε)) * ε)
              (inv ε * inv ε * (1 - α * ε)) ε (inv ε) k u w) :
    let β := inv ε
    let b := β * β * (1 - α * ε)
    let a := (lam * lam / 4 - b) * ε
    a < 0 ∧ 0 < b ∧
    let μ := lyapRate (a + β) (a * β + b) β
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      lyapEnergy a b ε β k (u t) (w t) ≤ lyapEnergy a b ε β k (u 0) (w 0) * exp (-(2 * μ * t)) := by
  intro β b a
  obtain ⟨hsum, hprod, hεβ, _⟩ := esjj_positivity_strip_iff α ε lam hε
  have hβpos : 0 < β := inv_pos hε
  have hlam2 : 0 < lam * lam := by
    refine ⟨sq_nonneg lam, fun h0 => hlam ?_⟩
    apply Classical.byContradiction; intro hne
    have h1 : lam = 0 := by
      calc lam = 1 * lam := (one_mul lam).symm
        _ = (inv lam * lam) * lam := by rw [inv_mul_cancel hne]
        _ = inv lam * (lam * lam) := mul_assoc _ _ _
        _ = inv lam * 0 := by rw [← h0]
        _ = 0 := mul_zero _
    exact hne h1
  have hPpos : 0 < a * β + b := by rw [hprod]; exact div_pos hlam2 four_pos
  have hSpos : 0 < a + β := by
    rw [hsum]; exact add_pos hα (mul_pos hε (div_pos hlam2 four_pos))
  have hb_pos : 0 < b := by
    unfold b
    have hlt1 : α * ε < 1 := by
      have hpos_term : 0 < ε * ε * (lam * lam / 4) := mul_pos (mul_pos hε hε) (div_pos hlam2 four_pos)
      have h1 : α * ε < α * ε + ε * ε * (lam * lam / 4) := by
        apply sub_pos.mp; have : (α * ε + ε * ε * (lam * lam / 4)) - α * ε = ε * ε * (lam * lam / 4) := by grind
        rwa [this]
      exact lt_trans h1 hphys
    exact mul_pos (mul_pos hβpos hβpos) (sub_pos.mpr hlt1)
  have ha_neg : a < 0 := by
    have hβε : β * ε = 1 := inv_mul_cancel (Ne.symm hε.2)
    have ha_mul : a * ε = α * ε + ε * ε * (lam * lam / 4) - 1 := by
      unfold a b
      calc (lam * lam / 4 - β * β * (1 - α * ε)) * ε * ε
          = ε * ε * (lam * lam / 4) - (β * ε) * (β * ε) * (1 - α * ε) := by grind
        _ = ε * ε * (lam * lam / 4) - 1 * 1 * (1 - α * ε) := by rw [hβε]
        _ = α * ε + ε * ε * (lam * lam / 4) - 1 := by grind
    have hneg_prod : a * ε < 0 := by
      rw [ha_mul]; apply sub_pos.mp
      have : 0 - (α * ε + ε * ε * (lam * lam / 4) - 1) = 1 - (α * ε + ε * ε * (lam * lam / 4)) := by grind
      rw [this]; exact sub_pos.mpr hphys
    have hm := mul_lt_mul_of_pos_right hneg_prod hβpos
    rw [zero_mul, mul_assoc, hεβ, mul_one] at hm
    exact hm
  exact ⟨ha_neg, hb_pos, lyapEnergy_exponential_decay a b ε β k hε hβpos hSpos hPpos hk u w hsol⟩

/-- Corollary 4.4b (Low-Shunt-Resistance ESJJ Regime with a > 0, b < 0):
    When α*ε > 1, we have b < 0 (where the J_1 Bessel formula (3.6) does not even apply!),
    yet every spatial mode k ≥ 0 decays exponentially at uniform rate μ > 0! -/
theorem esjj_low_shunt_negative_b_decay (α ε lam k : R)
    (hα : 0 < α) (hε : 0 < ε) (hlam : lam ≠ 0) (hk : 0 ≤ k)
    (hlow : 1 < α * ε)
    (u w : R → R)
    (hsol : IsModalSol ((lam * lam / 4 - inv ε * inv ε * (1 - α * ε)) * ε)
              (inv ε * inv ε * (1 - α * ε)) ε (inv ε) k u w) :
    let β := inv ε
    let b := β * β * (1 - α * ε)
    let a := (lam * lam / 4 - b) * ε
    0 < a ∧ b < 0 ∧
    let μ := lyapRate (a + β) (a * β + b) β
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      lyapEnergy a b ε β k (u t) (w t) ≤ lyapEnergy a b ε β k (u 0) (w 0) * exp (-(2 * μ * t)) := by
  intro β b a
  obtain ⟨hsum, hprod, hεβ, _⟩ := esjj_positivity_strip_iff α ε lam hε
  have hβpos : 0 < β := inv_pos hε
  have hlam2 : 0 < lam * lam := by
    refine ⟨sq_nonneg lam, fun h0 => hlam ?_⟩
    apply Classical.byContradiction; intro hne
    have h1 : lam = 0 := by
      calc lam = 1 * lam := (one_mul lam).symm
        _ = (inv lam * lam) * lam := by rw [inv_mul_cancel hne]
        _ = inv lam * (lam * lam) := mul_assoc _ _ _
        _ = inv lam * 0 := by rw [← h0]
        _ = 0 := mul_zero _
    exact hne h1
  have hPpos : 0 < a * β + b := by rw [hprod]; exact div_pos hlam2 four_pos
  have hSpos : 0 < a + β := by rw [hsum]; exact add_pos hα (mul_pos hε (div_pos hlam2 four_pos))
  have hb_neg : b < 0 := by
    unfold b
    have h1 : 1 - α * ε < 0 := by
      apply sub_pos.mp; have : 0 - (1 - α * ε) = α * ε - 1 := by grind
      rw [this]; exact sub_pos.mpr hlow
    have hm := mul_lt_mul_of_pos_left h1 (mul_pos hβpos hβpos)
    rwa [mul_zero] at hm
  have ha_pos : 0 < a := by
    unfold a
    have hnegb : 0 < -b := by have := sub_pos.mpr hb_neg; rwa [sub_eq_add_neg, zero_add] at this
    have hdiff : 0 < lam * lam / 4 - b := by
      rw [sub_eq_add_neg]; exact add_pos (div_pos hlam2 four_pos) hnegb
    exact mul_pos hdiff hε
  exact ⟨ha_pos, hb_neg, lyapEnergy_exponential_decay a b ε β k hε hβpos hSpos hPpos hk u w hsol⟩

/-- Corollary 4.4c (Perturbed Sine-Gordon Equation (1.2) under Dirichlet BCs):
    For ALL α > 0, ε > 0 (where a*b ≤ 0 ALWAYS and a*β + b = 0!),
    every Dirichlet mode k ≥ k1 > 0 decays exponentially! -/
theorem psge_dirichlet_decay (α ε k1 k : R)
    (hα : 0 < α) (hε : 0 < ε) (hk1 : 0 < k1) (hk : k1 ≤ k)
    (u w : R → R)
    (hsol : IsModalSol (α - inv ε) (-((α - inv ε) * inv ε)) ε (inv ε) k u w) :
    let β := inv ε
    let a := α - inv ε
    let b := -(a * inv ε)
    a * b ≤ 0 ∧
    let a_eff := a + ε * k1
    let k_eff := k - k1
    let μ := lyapRate (a_eff + β) (a_eff * β + b) β
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      lyapEnergy a_eff b ε β k_eff (u t) (w t) ≤
        lyapEnergy a_eff b ε β k_eff (u 0) (w 0) * exp (-(2 * μ * t)) := by
  intro β a b
  obtain ⟨hab, _, hsum, hprod, hεβ⟩ := psge_positivity_impossible α ε hε
  have hβpos : 0 < β := inv_pos hε
  have hS : 0 < a + β := by rwa [hsum]
  have hP_eff : 0 < a * β + b + ε * β * k1 := by
    rw [hprod, hεβ, zero_add, one_mul]; exact hk1
  exact ⟨hab, dirichlet_shifted_exponential_decay a b ε β k1 k hε hβpos hS hk1.1 hk hP_eff u w hsol⟩

/-! --- 4.5: Full Spatial Discrete-PDE Lyapunov Decay (Uniform in Grid Size N & Spacing h) --- -/

/-- Exact discrete integration by parts on an N-point spatial grid with Dirichlet BCs:
    If f 0 = f (N + 1) = 0 and g 0 = g (N + 1) = 0, then
      ∑_{j=0}^{N-1} f(j+1) * (g(j+2) - 2*g(j+1) + g(j)) =
      - ∑_{j=0}^{N} (f(j+1) - f(j)) * (g(j+1) - g(j)). -/
theorem discrete_ibp (N : Nat) (f g : Nat → R)
    (hf0 : f 0 = 0) (hfN : f (N + 1) = 0) :
    finSum (fun j => f (j + 1) * (g (j + 2) - 2 * g (j + 1) + g j)) N =
    -(finSum (fun j => (f (j + 1) - f j) * (g (j + 1) - g j)) (N + 1)) := by
  -- Prove the general telescoping identity for any m : Nat:
  -- ∑_{j=0}^{m-1} f(j+1)*(g(j+2)-2g(j+1)+g(j)) + ∑_{j=0}^{m} (f(j+1)-f(j))*(g(j+1)-g(j))
  --   = f(m+1)*(g(m+1)-g(m)) - f(0)*(g(1)-g(0))
  have htele : ∀ m : Nat,
      finSum (fun j => f (j + 1) * (g (j + 2) - 2 * g (j + 1) + g j)) m +
      finSum (fun j => (f (j + 1) - f j) * (g (j + 1) - g j)) (m + 1) =
      f (m + 1) * (g (m + 1) - g m) - f 0 * (g 1 - g 0) := by
    intro m; induction m with
    | zero =>
      simp only [finSum, zero_add]; grind
    | succ k ih =>
      conv => lhs; arg 1; rw [finSum]
      conv => lhs; arg 2; rw [finSum]
      have hrearr : (finSum (fun j => f (j + 1) * (g (j + 2) - 2 * g (j + 1) + g j)) k +
          f (k + 1) * (g (k + 2) - 2 * g (k + 1) + g k)) +
          (finSum (fun j => (f (j + 1) - f j) * (g (j + 1) - g j)) (k + 1) +
          (f (k + 2) - f (k + 1)) * (g (k + 2) - g (k + 1))) =
          (finSum (fun j => f (j + 1) * (g (j + 2) - 2 * g (j + 1) + g j)) k +
          finSum (fun j => (f (j + 1) - f j) * (g (j + 1) - g j)) (k + 1)) +
          (f (k + 1) * (g (k + 2) - 2 * g (k + 1) + g k) +
          (f (k + 2) - f (k + 1)) * (g (k + 2) - g (k + 1))) := by grind
      rw [hrearr, ih]; grind
  have hN := htele N
  rw [hf0, hfN, zero_mul, zero_mul, sub_self] at hN
  grind

theorem hasDerivAt_finSum (n : Nat) (F F' : Nat → R → R) (t : R)
    (hF : ∀ j, j < n → HasDerivAt (F j) (F' j t) t) :
    HasDerivAt (fun s => finSum (fun j => F j s) n) (finSum (fun j => F' j t) n) t := by
  induction n with
  | zero => exact hasDerivAt_const 0 t
  | succ k ih =>
    simp only [finSum]
    exact hasDerivAt_add (ih (fun j hj => hF j (Nat.lt_succ_of_lt hj))) (hF k (Nat.lt_succ_self k))

/-- Semi-discrete spatial PDE system for L_R u = 0 on an N-point grid with mesh spacing h > 0
    and homogeneous Dirichlet boundary conditions u_0 = u_{N+1} = w_0 = w_{N+1} = 0. -/
def IsSpatialPDESol (N : Nat) (h a b ε β : R) (u w : Nat → R → R) : Prop :=
  (∀ t : R, u 0 t = 0 ∧ u (N + 1) t = 0 ∧ w 0 t = 0 ∧ w (N + 1) t = 0) ∧
  (∀ j : Nat, j < N → ∀ t : R, 0 ≤ t →
    HasDerivAt (u (j + 1))
      (ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h) - a * u (j + 1) t - b * w (j + 1) t) t) ∧
  (∀ j : Nat, j < N → ∀ t : R, 0 ≤ t →
    HasDerivAt (w (j + 1)) (u (j + 1) t - β * w (j + 1) t) t)

noncomputable def spatialEnergy (N : Nat) (h a b ε β : R) (u w : Nat → R → R) (t : R) : R :=
  let S := a + β
  let P := a * β + b
  (finSum (fun j =>
      let vt := u (j + 1) t - β * w (j + 1) t
      let wt := w (j + 1) t
      vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt)) N +
   ε * (β + S / 2) * finSum (fun j =>
      let dw := (w (j + 1) t - w j t) / h
      dw * dw) (N + 1)) / 2

/-- Theorem 4.5 (Full Spatial Semi-Discrete PDE Lyapunov Exponential Decay):
    For ANY grid size N, ANY spacing h > 0, and ANY (a, b, ε, β) in the extended stability region
      ε > 0, β > 0, a + β > 0, a*β + b > 0 (arbitrary signs of a and b!),
    every differentiable solution of the full spatial PDE system `IsSpatialPDESol` satisfies
      E_N(t) ≤ E_N(0) * exp(-2 * μ * t)   ∀ t ≥ 0,
    with the EXACT SAME grid-independent rate μ = lyapRate (a + β) (a*β + b) β > 0! -/
theorem spatial_pde_lyapunov_decay (N : Nat) (h a b ε β : R)
    (hh : 0 < h) (hε : 0 < ε) (hβ : 0 < β) (hS : 0 < a + β) (hP : 0 < a * β + b)
    (u w : Nat → R → R) (hsol : IsSpatialPDESol N h a b ε β u w) :
    let μ := lyapRate (a + β) (a * β + b) β
    0 < μ ∧ ∀ t : R, 0 ≤ t →
      spatialEnergy N h a b ε β u w t ≤ spatialEnergy N h a b ε β u w 0 * exp (-(2 * μ * t)) := by
  intro μ
  have hμ : 0 < μ := lyapRate_pos hS hP hβ
  refine ⟨hμ, ?_⟩
  let S := a + β
  let P := a * β + b
  let E : R → R := fun t => spatialEnergy N h a b ε β u w t
  let D : R → R := fun t =>
    finSum (fun j =>
      let vt := u (j + 1) t - β * w (j + 1) t
      let wt := w (j + 1) t
      (S / 2) * (vt * vt) + (S / 2) * P * (wt * wt)) N +
    ε * finSum (fun j =>
      let dv := ((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h
      let dw := (w (j + 1) t - w j t) / h
      dv * dv + (S / 2) * β * (dw * dw)) (N + 1)
  have hhne : h ≠ 0 := Ne.symm hh.2
  have hh2ne : h * h ≠ 0 := Ne.symm (mul_pos hh hh).2
  have h2ne : (2 : R) ≠ 0 := Ne.symm two_pos.2
  have h2inv : 2 * inv 2 = 1 := mul_inv_cancel h2ne
  have hderiv : ∀ t : R, 0 ≤ t → HasDerivAt E (-(D t)) t := by
    intro t ht
    -- Boundary derivatives are 0
    have hw_all : ∀ j, j ≤ N + 1 → HasDerivAt (w j) (u j t - β * w j t) t := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have hfn : w 0 = (fun _ => 0) := by funext s; exact (hsol.1 s).2.2.1
        have hval : u 0 t - β * w 0 t = 0 := by rw [(hsol.1 t).1, (hsol.1 t).2.2.1]; grind
        rw [hval, hfn]; exact hasDerivAt_const 0 t
      · by_cases hjN : j = N + 1
        · subst hjN
          have hfn : w (N + 1) = (fun _ => 0) := by funext s; exact (hsol.1 s).2.2.2
          have hval : u (N + 1) t - β * w (N + 1) t = 0 := by rw [(hsol.1 t).2.1, (hsol.1 t).2.2.2]; grind
          rw [hval, hfn]; exact hasDerivAt_const 0 t
        · have hlt : j - 1 < N := by omega
          have hidx : (j - 1) + 1 = j := by omega
          rw [← hidx]; exact hsol.2.2 (j - 1) hlt t ht
    -- Local part derivative
    have hloc := hasDerivAt_finSum N
      (fun j s =>
        let vs := u (j + 1) s - β * w (j + 1) s
        let ws := w (j + 1) s
        vs * vs + S * ws * vs + (P + (S / 2) * S) * (ws * ws))
      (fun j s =>
        let vs := u (j + 1) s - β * w (j + 1) s
        let ws := w (j + 1) s
        let lap_u := ε * (u (j + 2) s - 2 * u (j + 1) s + u j s) / (h * h)
        let lap_v := lap_u - β * (ε * (w (j + 2) s - 2 * w (j + 1) s + w j s) / (h * h))
        let dv := lap_u - S * vs - P * ws
        2 * vs * dv + S * (vs * vs + ws * dv) + (P + (S / 2) * S) * (2 * ws * vs))
      t (fun j hj => by
        have hu := hsol.2.1 j hj t ht
        have hw := hsol.2.2 j hj t ht
        have hv : HasDerivAt (fun s => u (j + 1) s - β * w (j + 1) s)
            (ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h) -
              S * (u (j + 1) t - β * w (j + 1) t) - P * w (j + 1) t) t := by
          have h1 := hasDerivAt_sub hu (hasDerivAt_const_mul β hw)
          have heq : (ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h) - a * u (j + 1) t - b * w (j + 1) t) -
              β * (u (j + 1) t - β * w (j + 1) t) =
              ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h) -
              S * (u (j + 1) t - β * w (j + 1) t) - P * w (j + 1) t := by unfold S P; grind
          rwa [heq] at h1
        have h1 := hasDerivAt_sq hv
        have h2 := hasDerivAt_const_mul S (hasDerivAt_mul hw hv)
        have h3 := hasDerivAt_const_mul (P + (S / 2) * S) (hasDerivAt_sq hw)
        have htot := hasDerivAt_add (hasDerivAt_add h1 h2) h3
        have hfn : (fun s => ((u (j + 1) s - β * w (j + 1) s) * (u (j + 1) s - β * w (j + 1) s) +
            S * (w (j + 1) s * (u (j + 1) s - β * w (j + 1) s))) +
            (P + (S / 2) * S) * (w (j + 1) s * w (j + 1) s)) =
            (fun s => (u (j + 1) s - β * w (j + 1) s) * (u (j + 1) s - β * w (j + 1) s) +
            S * w (j + 1) s * (u (j + 1) s - β * w (j + 1) s) +
            (P + (S / 2) * S) * (w (j + 1) s * w (j + 1) s)) := by funext s; grind
        rwa [hfn] at htot)
    -- Gradient part derivative
    have hgrad := hasDerivAt_const_mul (ε * (β + S / 2))
      (hasDerivAt_finSum (N + 1)
        (fun j s => ((w (j + 1) s - w j s) / h) * ((w (j + 1) s - w j s) / h))
        (fun j s => 2 * ((w (j + 1) s - w j s) / h) * (((u (j + 1) s - β * w (j + 1) s) - (u j s - β * w j s)) / h))
        t (fun j hj => by
          have hw1 := hw_all (j + 1) (by omega)
          have hw0 := hw_all j (by omega)
          have hsub := hasDerivAt_sub hw1 hw0
          have hdiv := hasDerivAt_const_mul (inv h) hsub
          have hfn : (fun s => inv h * (w (j + 1) s - w j s)) = (fun s => (w (j + 1) s - w j s) / h) := by
            funext s; rw [div_eq_mul_inv, mul_comm]
          rw [hfn] at hdiv
          have hsq := hasDerivAt_sq hdiv
          have heq : 2 * ((w (j + 1) t - w j t) / h) * (inv h * ((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t))) =
              2 * ((w (j + 1) t - w j t) / h) * (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) := by
            simp only [div_eq_mul_inv]; grind
          rwa [heq] at hsq))
    have htot := hasDerivAt_const_mul (inv 2) (hasDerivAt_add hloc hgrad)
    have hfnE : (fun s => inv 2 * (finSum (fun j =>
        (u (j + 1) s - β * w (j + 1) s) * (u (j + 1) s - β * w (j + 1) s) +
        S * w (j + 1) s * (u (j + 1) s - β * w (j + 1) s) +
        (P + (S / 2) * S) * (w (j + 1) s * w (j + 1) s)) N +
        ε * (β + S / 2) * finSum (fun j => ((w (j + 1) s - w j s) / h) * ((w (j + 1) s - w j s) / h)) (N + 1))) = E := by
      funext s; unfold E spatialEnergy S P; dsimp only; rw [mul_comm]; rfl
    rw [hfnE] at htot
    -- Now use discrete_ibp on the Laplacian term!
    let v : Nat → R := fun j => u j t - β * w j t
    let wt : Nat → R := fun j => w j t
    have hv0 : v 0 = 0 := by unfold v; rw [(hsol.1 t).1, (hsol.1 t).2.2.1]; grind
    have hvN : v (N + 1) = 0 := by unfold v; rw [(hsol.1 t).2.1, (hsol.1 t).2.2.2]; grind
    have hw0 : wt 0 = 0 := (hsol.1 t).2.2.1
    have hwN : wt (N + 1) = 0 := (hsol.1 t).2.2.2
    have hibp_v := discrete_ibp N v (fun j => u j t) hv0 hvN
    have hibp_w := discrete_ibp N wt (fun j => u j t) hw0 hwN
    -- Split the local derivative sum into (non-Laplacian terms) + (Laplacian terms)
    have hloc_split :
        finSum (fun j =>
          let vj := v (j + 1); let wj := wt (j + 1)
          let lap_u := ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h)
          let dv := lap_u - S * vj - P * wj
          2 * vj * dv + S * (vj * vj + wj * dv) + (P + (S / 2) * S) * (2 * wj * vj)) N =
        -2 * finSum (fun j => (S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) N +
        (2 * ε / (h * h)) * finSum (fun j => v (j + 1) * (u (j + 2) t - 2 * u (j + 1) t + u j t)) N +
        (S * ε / (h * h)) * finSum (fun j => wt (j + 1) * (u (j + 2) t - 2 * u (j + 1) t + u j t)) N := by
      rw [← finSum_const_mul, ← finSum_const_mul, ← finSum_const_mul, ← finSum_add, ← finSum_add]
      have hterm : ∀ j,
          (let vj := v (j + 1); let wj := wt (j + 1)
           let lap_u := ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h)
           let dv := lap_u - S * vj - P * wj
           2 * vj * dv + S * (vj * vj + wj * dv) + (P + (S / 2) * S) * (2 * wj * vj)) =
          (-2 * ((S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) +
           (2 * ε / (h * h)) * (v (j + 1) * (u (j + 2) t - 2 * u (j + 1) t + u j t))) +
          (S * ε / (h * h)) * (wt (j + 1) * (u (j + 2) t - 2 * u (j + 1) t + u j t)) := by
        intro j; dsimp only; simp only [div_eq_mul_inv]
        have h1 : (2 * inv 2) * (S * (v (j + 1) * v (j + 1))) = S * (v (j + 1) * v (j + 1)) := by rw [h2inv, one_mul]
        have h2 : (2 * inv 2) * (S * S * wt (j + 1) * v (j + 1)) = S * S * wt (j + 1) * v (j + 1) := by rw [h2inv, one_mul]
        have h3 : (2 * inv 2) * (S * P * (wt (j + 1) * wt (j + 1))) = S * P * (wt (j + 1) * wt (j + 1)) := by rw [h2inv, one_mul]
        grind
      have hgen : ∀ m, finSum (fun j =>
          let vj := v (j + 1); let wj := wt (j + 1)
          let lap_u := ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h)
          let dv := lap_u - S * vj - P * wj
          2 * vj * dv + S * (vj * vj + wj * dv) + (P + (S / 2) * S) * (2 * wj * vj)) m =
          finSum (fun j =>
          (-2 * ((S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) +
           (2 * ε / (h * h)) * (v (j + 1) * (u (j + 2) t - 2 * u (j + 1) t + u j t))) +
          (S * ε / (h * h)) * (wt (j + 1) * (u (j + 2) t - 2 * u (j + 1) t + u j t))) m := by
        intro m; induction m with | zero => rfl | succ r ihr => simp only [finSum, ihr, hterm r]
      exact hgen N
    -- Combine Laplacian IBP terms + gradient derivative term!
    have hgrad_combine :
        (2 * ε / (h * h)) * (-(finSum (fun j => (v (j + 1) - v j) * (u (j + 1) t - u j t)) (N + 1))) +
        (S * ε / (h * h)) * (-(finSum (fun j => (wt (j + 1) - wt j) * (u (j + 1) t - u j t)) (N + 1))) +
        ε * (β + S / 2) * finSum (fun j => 2 * ((wt (j + 1) - wt j) / h) * ((v (j + 1) - v j) / h)) (N + 1) =
        -2 * (ε * finSum (fun j =>
          ((v (j + 1) - v j) / h) * ((v (j + 1) - v j) / h) +
          (S / 2) * β * (((wt (j + 1) - wt j) / h) * ((wt (j + 1) - wt j) / h))) (N + 1)) := by
      have hneg_mul : ∀ c : R, ∀ F : Nat → R, c * (-(finSum F (N + 1))) = finSum (fun j => (-c) * F j) (N + 1) := by
        intro c F; rw [mul_neg, ← neg_mul, ← finSum_const_mul]
      rw [hneg_mul, hneg_mul, ← finSum_const_mul, ← finSum_add, ← finSum_add,
          ← finSum_const_mul, ← finSum_const_mul]
      have hinv_hh : inv (h * h) = inv h * inv h := inv_mul_eq hhne hhne
      have hterm : ∀ j,
          ((-(2 * ε / (h * h)) * ((v (j + 1) - v j) * (u (j + 1) t - u j t)) +
            -(S * ε / (h * h)) * ((wt (j + 1) - wt j) * (u (j + 1) t - u j t))) +
            ε * (β + S / 2) * (2 * ((wt (j + 1) - wt j) / h) * ((v (j + 1) - v j) / h))) =
          -2 * (ε * (((v (j + 1) - v j) / h) * ((v (j + 1) - v j) / h) +
            (S / 2) * β * (((wt (j + 1) - wt j) / h) * ((wt (j + 1) - wt j) / h)))) := by
        intro j
        have hu_eq : u (j + 1) t - u j t = (v (j + 1) - v j) + β * (wt (j + 1) - wt j) := by
          unfold v wt; grind
        rw [hu_eq]; simp only [div_eq_mul_inv, hinv_hh]
        have h1 : (2 * inv 2) * (S * ε * (wt (j + 1) - wt j) * (v (j + 1) - v j) * (inv h * inv h)) =
            S * ε * (wt (j + 1) - wt j) * (v (j + 1) - v j) * (inv h * inv h) := by rw [h2inv, one_mul]
        have h2 : (2 * inv 2) * (S * ε * β * ((wt (j + 1) - wt j) * (wt (j + 1) - wt j)) * (inv h * inv h)) =
            S * ε * β * ((wt (j + 1) - wt j) * (wt (j + 1) - wt j)) * (inv h * inv h) := by rw [h2inv, one_mul]
        grind
      have hgen : ∀ m,
          finSum (fun j =>
            (-(2 * ε / (h * h)) * ((v (j + 1) - v j) * (u (j + 1) t - u j t)) +
              -(S * ε / (h * h)) * ((wt (j + 1) - wt j) * (u (j + 1) t - u j t))) +
              ε * (β + S / 2) * (2 * ((wt (j + 1) - wt j) / h) * ((v (j + 1) - v j) / h))) m =
          finSum (fun j =>
            -2 * (ε * (((v (j + 1) - v j) / h) * ((v (j + 1) - v j) / h) +
              (S / 2) * β * (((wt (j + 1) - wt j) / h) * ((wt (j + 1) - wt j) / h))))) m := by
        intro m; induction m with | zero => rfl | succ r ihr => simp only [finSum, ihr, hterm r]
      exact hgen (N + 1)
    have hd_eq : inv 2 * (finSum (fun j =>
        let vj := u (j + 1) t - β * w (j + 1) t; let wj := w (j + 1) t
        let lap_u := ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h)
        let dv := lap_u - S * vj - P * wj
        2 * vj * dv + S * (vj * vj + wj * dv) + (P + (S / 2) * S) * (2 * wj * vj)) N +
        ε * (β + S / 2) * finSum (fun j =>
          2 * ((w (j + 1) t - w j t) / h) * (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h)) (N + 1)) =
        -(D t) := by
      change inv 2 * (finSum (fun j =>
        let vj := v (j + 1); let wj := wt (j + 1)
        let lap_u := ε * (u (j + 2) t - 2 * u (j + 1) t + u j t) / (h * h)
        let dv := lap_u - S * vj - P * wj
        2 * vj * dv + S * (vj * vj + wj * dv) + (P + (S / 2) * S) * (2 * wj * vj)) N +
        ε * (β + S / 2) * finSum (fun j =>
          2 * ((wt (j + 1) - wt j) / h) * ((v (j + 1) - v j) / h)) (N + 1)) = -(D t)
      rw [hloc_split, hibp_v, hibp_w]
      have hrearr :
          (-2 * finSum (fun j => (S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) N +
           (2 * ε / (h * h)) * -finSum (fun j => (v (j + 1) - v j) * (u (j + 1) t - u j t)) (N + 1) +
           (S * ε / (h * h)) * -finSum (fun j => (wt (j + 1) - wt j) * (u (j + 1) t - u j t)) (N + 1)) +
          ε * (β + S / 2) * finSum (fun j => 2 * ((wt (j + 1) - wt j) / h) * ((v (j + 1) - v j) / h)) (N + 1) =
          -2 * finSum (fun j => (S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) N +
          ((2 * ε / (h * h)) * -finSum (fun j => (v (j + 1) - v j) * (u (j + 1) t - u j t)) (N + 1) +
           (S * ε / (h * h)) * -finSum (fun j => (wt (j + 1) - wt j) * (u (j + 1) t - u j t)) (N + 1) +
           ε * (β + S / 2) * finSum (fun j => 2 * ((wt (j + 1) - wt j) / h) * ((v (j + 1) - v j) / h)) (N + 1)) := by grind
      rw [hrearr, hgrad_combine]
      unfold D
      calc inv 2 * (-2 * finSum (fun j => (S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) N +
            -2 * (ε * finSum (fun j => ((v (j + 1) - v j) / h) * ((v (j + 1) - v j) / h) +
              (S / 2) * β * (((wt (j + 1) - wt j) / h) * ((wt (j + 1) - wt j) / h))) (N + 1)))
          = -(2 * inv 2) * (finSum (fun j => (S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) N +
            ε * finSum (fun j => ((v (j + 1) - v j) / h) * ((v (j + 1) - v j) / h) +
              (S / 2) * β * (((wt (j + 1) - wt j) / h) * ((wt (j + 1) - wt j) / h))) (N + 1)) := by grind
        _ = -(finSum (fun j => (S / 2) * (v (j + 1) * v (j + 1)) + (S / 2) * P * (wt (j + 1) * wt (j + 1))) N +
            ε * finSum (fun j => ((v (j + 1) - v j) / h) * ((v (j + 1) - v j) / h) +
              (S / 2) * β * (((wt (j + 1) - wt j) / h) * ((wt (j + 1) - wt j) / h))) (N + 1)) := by rw [h2inv]; grind
    rwa [hd_eq] at htot
  -- Now prove -(D t) ≤ -(2 * μ * E t) term-by-term!
  have hineq : ∀ t : R, 0 ≤ t → -(D t) ≤ -(2 * μ * E t) := by
    intro t _
    apply neg_le_neg
    have hμ1 : μ * (3 / 2) ≤ S / 2 := by
      have hle : μ ≤ S / 3 := rmin_le_left _ _
      have hm := mul_le_mul_of_nonneg_right hle (div_pos three_pos two_pos).1
      have hr : (S / 3) * (3 / 2) = S / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc S * inv 3 * (3 * inv 2) = S * (inv 3 * 3) * inv 2 := by grind
          _ = S * inv 2 := by rw [inv_mul_cancel (Ne.symm three_pos.2), mul_one]
      rwa [hr] at hm
    have hμ2 : μ * (P + S * S) ≤ (S / 2) * P := by
      have hle : μ ≤ S * P / (2 * (P + S * S)) := le_trans (rmin_le_right _ _) (rmin_le_left _ _)
      have hden := add_pos hP (mul_pos hS hS)
      have hm := mul_le_mul_of_nonneg_right hle hden.1
      have hr : S * P / (2 * (P + S * S)) * (P + S * S) = (S / 2) * P := by
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq h2ne (Ne.symm hden.2)]
        calc S * P * (inv 2 * inv (P + S * S)) * (P + S * S)
            = S * inv 2 * P * (inv (P + S * S) * (P + S * S)) := by grind
          _ = S * inv 2 * P := by rw [inv_mul_cancel (Ne.symm hden.2), mul_one]
      rwa [hr] at hm
    have hμ3 : μ * (β + S / 2) ≤ (S / 2) * β := by
      have hle : μ ≤ S * β / (2 * (β + S)) := le_trans (rmin_le_right _ _) (rmin_le_right _ _)
      have hden := add_pos hβ hS
      have hhalf_S : S / 2 ≤ S := by
        have := add_le_add_left (half_pos hS).1 (S / 2); rwa [add_zero, half_add_half] at this
      have hle_den : β + S / 2 ≤ β + S := add_le_add_left hhalf_S β
      have hm := mul_le_mul_of_nonneg_right hle hden.1
      have hr : S * β / (2 * (β + S)) * (β + S) = (S / 2) * β := by
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq h2ne (Ne.symm hden.2)]
        calc S * β * (inv 2 * inv (β + S)) * (β + S)
            = S * inv 2 * β * (inv (β + S) * (β + S)) := by grind
          _ = S * inv 2 * β := by rw [inv_mul_cancel (Ne.symm hden.2), mul_one]
      rw [hr] at hm
      exact le_trans (mul_le_mul_of_nonneg_left hle_den hμ.1) hm
    have h2E_eq : 2 * μ * E t =
        μ * finSum (fun j =>
          let vt := u (j + 1) t - β * w (j + 1) t; let wt := w (j + 1) t
          vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt)) N +
        μ * (ε * (β + S / 2)) * finSum (fun j => ((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h)) (N + 1) := by
      let A := finSum (fun j =>
          let vt := u (j + 1) t - β * w (j + 1) t; let wt := w (j + 1) t
          vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt)) N
      let B := finSum (fun j => ((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h)) (N + 1)
      change 2 * μ * ((A + ε * (β + S / 2) * B) / 2) = μ * A + μ * (ε * (β + S / 2)) * B
      rw [div_eq_mul_inv]
      calc 2 * μ * ((A + ε * (β + S / 2) * B) * inv 2)
          = (2 * inv 2) * (μ * A + μ * (ε * (β + S / 2)) * B) := by grind
        _ = μ * A + μ * (ε * (β + S / 2)) * B := by rw [h2inv, one_mul]
    rw [h2E_eq]
    have hpart1 : μ * finSum (fun j =>
        let vt := u (j + 1) t - β * w (j + 1) t; let wt := w (j + 1) t
        vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt)) N ≤
        finSum (fun j =>
          let vt := u (j + 1) t - β * w (j + 1) t; let wt := w (j + 1) t
          (S / 2) * (vt * vt) + (S / 2) * P * (wt * wt)) N := by
      rw [← finSum_const_mul]
      apply finSum_le; intro j _
      let vt := u (j + 1) t - β * w (j + 1) t
      let wt := w (j + 1) t
      have hup_j : vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt) ≤
          3 / 2 * (vt * vt) + (P + S * S) * (wt * wt) := by
        have hdiff : (3 / 2 * (vt * vt) + (P + S * S) * (wt * wt)) -
            (vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt)) =
            (vt - S * wt) * (vt - S * wt) / 2 := by
          simp only [div_eq_mul_inv]
          have h3 : (3 : R) = 2 + 1 := by change ofNat 3 = ofNat 2 + ofNat 1; exact ofNat_add 2 1
          have h32 : 3 * inv 2 - 1 = inv 2 := by
            calc 3 * inv 2 - 1 = (2 + 1) * inv 2 - 1 := by rw [h3]
              _ = 2 * inv 2 + inv 2 - 1 := by grind
              _ = inv 2 := by rw [h2inv]; grind
          have h1 : 3 * inv 2 * (vt * vt) - vt * vt = vt * vt * inv 2 := by
            calc 3 * inv 2 * (vt * vt) - vt * vt = (3 * inv 2 - 1) * (vt * vt) := by grind
              _ = vt * vt * inv 2 := by rw [h32]; grind
          have h2 : (vt - S * wt) * (vt - S * wt) * inv 2 =
              vt * vt * inv 2 - (2 * inv 2) * (S * wt * vt) + S * S * (wt * wt) * inv 2 := by grind
          rw [h2inv] at h2
          have hS2 : S * S - S * inv 2 * S = S * S * inv 2 := by
            calc S * S - S * inv 2 * S = S * S * (2 * inv 2) - S * S * inv 2 := by rw [h2inv]; grind
              _ = S * S * inv 2 := by grind
          grind
        apply sub_nonneg.mp; rw [hdiff]; exact mul_nonneg (sq_nonneg _) (inv_pos two_pos).1
      calc μ * (vt * vt + S * wt * vt + (P + (S / 2) * S) * (wt * wt))
          ≤ μ * (3 / 2 * (vt * vt) + (P + S * S) * (wt * wt)) := mul_le_mul_of_nonneg_left hup_j hμ.1
        _ = (μ * (3 / 2)) * (vt * vt) + (μ * (P + S * S)) * (wt * wt) := by grind
        _ ≤ (S / 2) * (vt * vt) + ((S / 2) * P) * (wt * wt) :=
            add_le_add (mul_le_mul_of_nonneg_right hμ1 (sq_nonneg _)) (mul_le_mul_of_nonneg_right hμ2 (sq_nonneg _))
    have hpart2 : μ * (ε * (β + S / 2)) * finSum (fun j => ((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h)) (N + 1) ≤
        ε * finSum (fun j =>
          (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) * (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) +
          (S / 2) * β * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h))) (N + 1) := by
      rw [← finSum_const_mul, ← finSum_const_mul]
      apply finSum_le; intro j _
      have hdv_nn : 0 ≤ (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) *
          (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) := sq_nonneg _
      have hcoeff : μ * (ε * (β + S / 2)) ≤ ε * ((S / 2) * β) := by
        have hm := mul_le_mul_of_nonneg_left hμ3 hε.1
        have hl : ε * (μ * (β + S / 2)) = μ * (ε * (β + S / 2)) := by grind
        rwa [hl] at hm
      have h1 : μ * (ε * (β + S / 2)) * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h)) ≤
          ε * ((S / 2) * β * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h))) := by
        have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ((w (j + 1) t - w j t) / h))
        have hr : ε * ((S / 2) * β) * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h)) =
            ε * ((S / 2) * β * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h))) := by grind
        rwa [hr] at this
      have h2 : ε * ((S / 2) * β * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h))) ≤
          ε * ((((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) * (((u (j + 1) t - β * w (j + 1) t) - (u j t - β * w j t)) / h) +
          (S / 2) * β * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h))) :=
        mul_le_mul_of_nonneg_left (by
          have := add_le_add_right hdv_nn ((S / 2) * β * (((w (j + 1) t - w j t) / h) * ((w (j + 1) t - w j t) / h)))
          rwa [zero_add] at this) hε.1
      exact le_trans h1 h2
    exact add_le_add hpart1 hpart2
  exact gronwall_decay hderiv hineq

/-! --- 4.6: Entire Bessel Series Φ₁(z) & Blow-Up of De Angelis-Renno Bound (3.8) for a < 0 --- -/

noncomputable def besselPhi1Coeff (m : Nat) : R :=
  pow (-1) m / (ofNat (fact m) * ofNat (fact (m + 1)))

/-- Theorem 4.6a (Exact Bessel ODE Recurrence for the Entire Unifying Function Φ₁(z)):
    The coefficients c_m = (-1)^m / (m! (m+1)!) of Φ₁(z) = ∑ c_m z^m (which equals
    J₁(2√z)/√z for z > 0, 1 for z = 0, and I₁(2√(-z))/√(-z) for z < 0, removing the
    artificial b > 0 restriction in eq. (3.6) of arXiv:1509.03054v2) satisfy the exact
    Bessel ODE recurrence (m + 1)(m + 2) c_{m+1} + c_m = 0 for all m ∈ ℕ. -/
theorem bessel_phi1_ode_coeff (m : Nat) :
    ofNat (m + 1) * ofNat (m + 2) * besselPhi1Coeff (m + 1) + besselPhi1Coeff m = 0 := by
  unfold besselPhi1Coeff
  have hf1 : ofNat (fact (m + 1)) = ofNat (m + 1) * ofNat (fact m) := ofNat_mul (m + 1) (fact m)
  have hf2 : ofNat (fact (m + 2)) = ofNat (m + 2) * ofNat (fact (m + 1)) := ofNat_mul (m + 2) (fact (m + 1))
  have hm1_ne : ofNat (m + 1) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos m)).2
  have hm2_ne : ofNat (m + 2) ≠ 0 := Ne.symm (ofNat_pos (Nat.succ_pos (m + 1))).2
  have hfm_ne : ofNat (fact m) ≠ 0 := Ne.symm (ofNat_pos (fact_pos m)).2
  have hfm1_ne : ofNat (fact (m + 1)) ≠ 0 := Ne.symm (ofNat_pos (fact_pos (m + 1))).2
  have hprod_ne : ofNat (fact m) * ofNat (fact (m + 1)) ≠ 0 :=
    Ne.symm (mul_pos (ofNat_pos (fact_pos m)) (ofNat_pos (fact_pos (m + 1)))).2
  have h12_ne : ofNat (m + 1) * ofNat (m + 2) ≠ 0 :=
    Ne.symm (mul_pos (ofNat_pos (Nat.succ_pos m)) (ofNat_pos (Nat.succ_pos (m + 1)))).2
  have hden : ofNat (fact (m + 1)) * ofNat (fact (m + 2)) =
      (ofNat (m + 1) * ofNat (m + 2)) * (ofNat (fact m) * ofNat (fact (m + 1))) := by
    rw [hf1, hf2]; grind
  rw [pow, hden, div_eq_mul_inv, div_eq_mul_inv, inv_mul_eq h12_ne hprod_ne]
  calc ofNat (m + 1) * ofNat (m + 2) * (pow (-1) m * -1 * (inv (ofNat (m + 1) * ofNat (m + 2)) * inv (ofNat (fact m) * ofNat (fact (m + 1))))) +
        pow (-1) m * inv (ofNat (fact m) * ofNat (fact (m + 1)))
      = -((ofNat (m + 1) * ofNat (m + 2)) * inv (ofNat (m + 1) * ofNat (m + 2))) *
        (pow (-1) m * inv (ofNat (fact m) * ofNat (fact (m + 1)))) +
        pow (-1) m * inv (ofNat (fact m) * ofNat (fact (m + 1))) := by grind
    _ = 0 := by rw [mul_inv_cancel h12_ne]; grind

/-- Theorem 4.6b (Strict Positivity of Φ₁(z) in the Modified Bessel Regime b ≤ 0, z ≤ 0):
    For all z ≤ 0 (corresponding to b ≤ 0 in K(x, t)), every partial sum of Φ₁(z) is ≥ 1 > 0. -/
theorem bessel_phi1_pos_for_neg_b (z : R) (hz : z ≤ 0) (N : Nat) :
    1 ≤ finSum (fun m => besselPhi1Coeff m * pow z m) (N + 1) := by
  have hterm_nn : ∀ m : Nat, 0 ≤ besselPhi1Coeff m * pow z m := by
    intro m; unfold besselPhi1Coeff
    have hnegz : 0 ≤ -z := by rw [← neg_zero]; exact neg_le_neg hz
    have hpow_eq : pow (-1) m * pow z m = pow (-z) m := by
      induction m with
      | zero => unfold pow; exact one_mul 1
      | succ k ih => unfold pow; calc (pow (-1) k * -1) * (pow z k * z) = (pow (-1) k * pow z k) * (-z) := by grind
          _ = pow (-z) k * (-z) := by rw [ih]
    have hden_pos := mul_pos (ofNat_pos (fact_pos m)) (ofNat_pos (fact_pos (m + 1)))
    rw [div_eq_mul_inv]
    have heq : pow (-1) m * inv (ofNat (fact m) * ofNat (fact (m + 1))) * pow z m =
        pow (-z) m * inv (ofNat (fact m) * ofNat (fact (m + 1))) := by rw [← hpow_eq]; grind
    rw [heq]; exact mul_nonneg (pow_nonneg hnegz m) (inv_pos hden_pos).1
  induction N with
  | zero =>
    rw [finSum, finSum, zero_add]; unfold besselPhi1Coeff; rw [pow, pow]
    have hinv1 : inv (1 * 1) = 1 := by
      rw [one_mul]; have := mul_inv_cancel (Ne.symm zero_lt_one.2); rwa [one_mul] at this
    change 1 ≤ (1 * inv (1 * 1)) * 1
    rw [hinv1, one_mul, mul_one]; exact le_refl 1
  | succ k ih =>
    rw [finSum]
    have := add_le_add_left (hterm_nn (k + 1)) (finSum (fun m => besselPhi1Coeff m * pow z m) (k + 1))
    rw [add_zero] at this
    exact le_trans ih this

/-- Theorem 4.6c (Exponential Blow-Up of De Angelis-Renno Bound (3.8) When a < 0):
    For a < 0, b > 0, β > 0 (e.g. the physical ESJJ regime where a < 0, a + β > 0, a*β + b > 0),
    the temporal factor F(t) = exp(-a*t) + b*t*(exp(-a*t) - exp(-β*t))/(β - a) in Theorem 3.1
    (eq. 3.8 of arXiv:1509.03054v2) satisfies F(t) ≥ exp((-a)*t) ≥ 1 + (-a)*t for all t ≥ 0,
    blowing up exponentially as t → ∞ even though the true solution decays exponentially! -/
theorem de_angelis_renno_bound_blowup_neg_a (a b β t : R)
    (ha : a < 0) (hb : 0 < b) (hβ : 0 < β) (ht : 0 ≤ t) :
    1 + (-a) * t ≤ exp ((-a) * t) ∧
    exp ((-a) * t) ≤ exp ((-a) * t) + b * t * ((exp ((-a) * t) - exp (-(β * t))) / (β - a)) := by
  have hnega : 0 < -a := by have := sub_pos.mpr ha; rwa [sub_eq_add_neg, zero_add] at this
  have h1 : 1 + (-a) * t ≤ exp ((-a) * t) := one_add_le_exp (mul_nonneg hnega.1 ht)
  have hβa : 0 < β - a := by rw [sub_eq_add_neg]; exact add_pos hβ hnega
  have hexp_diff : 0 ≤ exp ((-a) * t) - exp (-(β * t)) := by
    apply sub_nonneg.mpr
    have hnn : 0 ≤ (β - a) * t := mul_nonneg hβa.1 ht
    have hge1 : 1 ≤ exp ((β - a) * t) :=
      le_trans (by have := add_le_add_left hnn 1; rwa [add_zero] at this) (one_add_le_exp hnn)
    have hm := mul_le_mul_of_nonneg_right hge1 (exp_pos (-(β * t))).1
    rw [one_mul, ← exp_add] at hm
    have heq : (β - a) * t + -(β * t) = (-a) * t := by grind
    rwa [heq] at hm
  have hterm_nn : 0 ≤ b * t * ((exp ((-a) * t) - exp (-(β * t))) / (β - a)) :=
    mul_nonneg (mul_nonneg hb.1 ht) (mul_nonneg hexp_diff (inv_pos hβa).1)
  have h2 := add_le_add_left hterm_nn (exp ((-a) * t))
  rw [add_zero] at h2
  exact ⟨h1, h2⟩

end OpenProblem6

end JosephsonLR

/-! ==========================================================================
    AXIOM VERIFICATION FOR ALL MAIN THEOREMS
    ========================================================================== -/

#print axioms JosephsonLR.psge_positivity_impossible
#print axioms JosephsonLR.esjj_positivity_strip_iff
#print axioms JosephsonLR.modal_hurwitz_iff
#print axioms JosephsonLR.hadamard_ill_posed_eps_neg
#print axioms JosephsonLR.uniform_spectral_gap_pos
#print axioms JosephsonLR.beta_zero_no_uniform_gap
#print axioms JosephsonLR.beta_neg_high_freq_instability
#print axioms JosephsonLR.lyapEnergy_exponential_decay
#print axioms JosephsonLR.modal_u_w_exponential_decay
#print axioms JosephsonLR.dirichlet_shifted_exponential_decay
#print axioms JosephsonLR.esjj_physical_negative_a_decay
#print axioms JosephsonLR.esjj_low_shunt_negative_b_decay
#print axioms JosephsonLR.psge_dirichlet_decay
#print axioms JosephsonLR.spatial_pde_lyapunov_decay
#print axioms JosephsonLR.bessel_phi1_ode_coeff
#print axioms JosephsonLR.bessel_phi1_pos_for_neg_b
#print axioms JosephsonLR.de_angelis_renno_bound_blowup_neg_a


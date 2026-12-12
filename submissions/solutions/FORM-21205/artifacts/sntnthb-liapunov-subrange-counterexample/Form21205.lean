/-
  FORM-21205: Disproof of Problem 2.23 of M. A. Sofi,
  "On some open problems involving range of vector measures",
  Filomat 26:5 (2012), 1037-1044 (DOI: 10.2298/FIL1205037S).

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace Form21205

/-! ## Section 1: Exact Rationals (`Q`) -/

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QPair) : qEquiv a a := rfl
theorem qEquiv_symm {a b : QPair} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QPair} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl

def qSetoid : Setoid QPair where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 (by decide)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : OfNat Q n where
  ofNat := ofNat n

theorem eq_iff (a b : QPair) :
    (Quotient.mk qSetoid a : Q) = (Quotient.mk qSetoid b : Q) ↔ qEquiv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := qSetoid) h⟩

def addPair (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def negPair (a : QPair) : QPair :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def lePair (a b : QPair) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def ltPair (a b : QPair) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem int_mul_pos_cancel_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  cases Int.le_total x y with
  | inl hxy => exact hxy
  | inr hyx =>
    cases Int.lt_or_eq_of_le hyx with
    | inl hlt =>
      have := Int.mul_lt_mul_of_pos_right hlt hz
      omega
    | inr heq => omega

theorem add_wd {a1 a2 b1 b2 : QPair} (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (addPair a1 b1) (addPair a2 b2) := by
  unfold qEquiv addPair at *
  simp only [Int.natCast_mul]
  have h1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
    calc a1.num * ↑b1.den * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by ac_rfl
      _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
      _ = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by ac_rfl
  have h2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
    calc b1.num * ↑a1.den * (↑a2.den * ↑b2.den)
        = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by ac_rfl
      _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
      _ = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem neg_wd {a1 a2 : QPair} (ha : qEquiv a1 a2) : qEquiv (negPair a1) (negPair a2) := by
  unfold qEquiv negPair at *
  simp only [Int.neg_mul]
  rw [ha]

theorem mul_wd {a1 a2 b1 b2 : QPair} (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (mulPair a1 b1) (mulPair a2 b2) := by
  unfold qEquiv mulPair at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by ac_rfl
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (↑a1.den * ↑b1.den) := by ac_rfl

theorem le_wd {a1 a2 b1 b2 : QPair} (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    lePair a1 b1 = lePair a2 b2 := by
  apply propext
  unfold lePair qEquiv at *
  have ha1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have ha2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  have hb1 : (0 : Int) < b1.den := by have := b1.den_pos; omega
  have hb2 : (0 : Int) < b2.den := by have := b2.den_pos; omega
  constructor
  · intro h
    have hmul : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) ≤ b1.num * ↑a1.den * (↑a2.den * ↑b2.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha2 hb2))
    have hL : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
      calc a1.num * ↑b1.den * (↑a2.den * ↑b2.den)
          = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by ac_rfl
        _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
        _ = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by ac_rfl
    have hR : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
      calc b1.num * ↑a1.den * (↑a2.den * ↑b2.den)
          = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by ac_rfl
        _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
        _ = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by ac_rfl
    rw [hL, hR] at hmul
    exact int_mul_pos_cancel_right (Int.mul_pos ha1 hb1) hmul
  · intro h
    have hmul : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) ≤ b2.num * ↑a2.den * (↑a1.den * ↑b1.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha1 hb1))
    have hL : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = a1.num * ↑b1.den * (↑a2.den * ↑b2.den) := by
      calc a2.num * ↑b2.den * (↑a1.den * ↑b1.den)
          = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by ac_rfl
        _ = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by rw [← ha]
        _ = a1.num * ↑b1.den * (↑a2.den * ↑b2.den) := by ac_rfl
    have hR : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = b1.num * ↑a1.den * (↑a2.den * ↑b2.den) := by
      calc b2.num * ↑a2.den * (↑a1.den * ↑b1.den)
          = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by ac_rfl
        _ = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by rw [← hb]
        _ = b1.num * ↑a1.den * (↑a2.den * ↑b2.den) := by ac_rfl
    rw [hL, hR] at hmul
    exact int_mul_pos_cancel_right (Int.mul_pos ha2 hb2) hmul

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addPair a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (negPair a))
    (fun _ _ ha => Quotient.sound (neg_wd ha))

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulPair a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_wd ha hb))

def le : Q → Q → Prop :=
  Quotient.lift₂ lePair (fun _ _ _ _ ha hb => le_wd ha hb)

def lt (x y : Q) : Prop := le x y ∧ x ≠ y

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨fun x y => add x (neg y)⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

def invPair (a : QPair) : QPair :=
  if h : 0 < a.num then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by decide⟩

theorem inv_wd {a b : QPair} (h : qEquiv a b) : qEquiv (invPair a) (invPair b) := by
  unfold invPair qEquiv at *
  have ha : (0 : Int) < a.den := by have := a.den_pos; omega
  have hb : (0 : Int) < b.den := by have := b.den_pos; omega
  split
  · rename_i hap
    have hbp : 0 < b.num := by
      have hpos : 0 < a.num * ↑b.den := Int.mul_pos hap hb
      rw [h] at hpos
      cases Int.le_total b.num 0 with
      | inr hge =>
        cases Int.lt_or_eq_of_le hge with
        | inl hlt => exact hlt
        | inr heq => rw [← heq, Int.zero_mul] at hpos; omega
      | inl hle =>
        have : b.num * ↑a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt ha)
        omega
    simp only [hbp, ↓reduceDIte]
    have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hap)
    have h2 : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbp)
    rw [h1, h2]
    calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
      _ = a.num * (b.den : Int) := h.symm
      _ = (b.den : Int) * a.num := Int.mul_comm _ _
  · rename_i hanp
    split
    · rename_i han
      have hbn : b.num < 0 := by
        have hneg : a.num * ↑b.den < 0 := Int.mul_neg_of_neg_of_pos han hb
        rw [h] at hneg
        cases Int.le_total 0 b.num with
        | inl hge =>
          have : 0 ≤ b.num * ↑a.den := Int.mul_nonneg hge (Int.le_of_lt ha)
          omega
        | inr hle =>
          cases Int.lt_or_eq_of_le hle with
          | inl hlt => exact hlt
          | inr heq => rw [heq, Int.zero_mul] at hneg; omega
      have hbnp : ¬ (0 < b.num) := by omega
      simp only [hbnp, hbn, ↓reduceDIte]
      have h1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
      have h2 : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
      rw [h1, h2]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
        _ = a.num * (b.den : Int) := h.symm
        _ = (b.den : Int) * a.num := Int.mul_comm _ _
    · rename_i hann
      have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        have : b.num = 0 ∨ (a.den : Int) = 0 := Int.mul_eq_zero.mp h.symm
        cases this with
        | inl h0 => exact h0
        | inr h0 => omega
      have h1 : ¬ (0 < b.num) := by omega
      have h2 : ¬ (b.num < 0) := by omega
      simp only [h1, h2, ↓reduceDIte]

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (invPair a))
    (fun _ _ h => Quotient.sound (inv_wd h))

theorem add_comm (x y : Q) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; change qEquiv (addPair a b) (addPair b a)
  unfold qEquiv addPair
  simp only [Int.natCast_mul]
  rw [Int.add_comm, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (x y z : Q) : x + y + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv addPair
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
            a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
  have t2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
            b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
  have t3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) =
            c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
  rw [t1, t2, t3, Int.add_assoc]

theorem zero_add (x : Q) : (0 : Q) + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv addPair; simp

theorem add_zero (x : Q) : x + (0 : Q) = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + (-x) = (0 : Q) := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv addPair negPair; simp [Int.neg_mul]; omega

theorem mul_comm (x y : Q) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair; simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (x y z : Q) : x * y * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair; simp only [Int.natCast_mul]; ac_rfl

theorem one_mul (x : Q) : (1 : Q) * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair; simp

theorem mul_one (x : Q) : x * (1 : Q) = x := by
  rw [mul_comm, one_mul]

theorem mul_add (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair addPair
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
            a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
  have h2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
            a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
  rw [h1, h2]

theorem add_mul (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem zero_mul (x : Q) : (0 : Q) * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair; simp

theorem mul_zero (x : Q) : x * (0 : Q) = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair negPair; simp [Int.neg_mul]

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.ind with | _ a =>
  have ha0 : a.num ≠ 0 := by
    intro h0; apply hx; apply Quotient.sound; change qEquiv _ _
    unfold qEquiv; simp [h0]
  apply Quotient.sound; change qEquiv _ _
  unfold qEquiv mulPair invPair
  simp only [Int.natCast_mul]
  split
  · rename_i hap
    have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hap)
    rw [h1]; simp [Int.mul_comm]
  · rename_i hanp
    have han : a.num < 0 := by omega
    simp only [han, ↓reduceDIte]
    have h1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
    rw [h1]; simp [Int.mul_neg, Int.mul_comm]

theorem le_refl (x : Q) : x ≤ x := by
  induction x using Quotient.ind with | _ a => exact Int.le_refl _

theorem le_antisymm {x y : Q} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; exact Int.le_antisymm h1 h2

theorem le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change a.num * ↑c.den ≤ c.num * ↑a.den
  have hb : (0 : Int) < b.den := by have := b.den_pos; omega
  have ha : (0 : Int) < a.den := by have := a.den_pos; omega
  have hc : (0 : Int) < c.den := by have := c.den_pos; omega
  have m1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have eq1 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by ac_rfl
  have eq2 : a.num * ↑b.den * ↑c.den = a.num * ↑c.den * ↑b.den := by ac_rfl
  have eq3 : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by ac_rfl
  rw [eq1] at m1
  have m3 := Int.le_trans m1 m2
  rw [eq2, eq3] at m3
  exact int_mul_pos_cancel_right hb m3

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem lt_iff_ltPair (a b : QPair) :
    (lt (Quotient.mk qSetoid a) (Quotient.mk qSetoid b)) ↔ ltPair a b := by
  change (lePair a b ∧ (Quotient.mk qSetoid a : Q) ≠ (Quotient.mk qSetoid b : Q)) ↔ ltPair a b
  rw [ne_eq, eq_iff]
  unfold lePair ltPair qEquiv
  omega

theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  refine ⟨le_trans h1 h2.1, ?_⟩
  intro heq; rw [heq] at h1
  exact h2.2 (le_antisymm h2.1 h1)

theorem lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  refine ⟨le_trans h1.1 h2, ?_⟩
  intro heq; rw [← heq] at h2
  exact h1.2 (le_antisymm h1.1 h2)

theorem lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

theorem not_lt_self (x : Q) : ¬ (x < x) := fun h => h.2 rfl

theorem add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change (a.num * ↑c.den + c.num * ↑a.den) * ↑(b.den * c.den) ≤
         (b.num * ↑c.den + c.num * ↑b.den) * ↑(a.den * c.den)
  simp only [Int.natCast_mul, Int.add_mul]
  have hc : (0 : Int) < c.den := by have := c.den_pos; omega
  have h1 : a.num * ↑b.den * (↑c.den * ↑c.den) ≤ b.num * ↑a.den * (↑c.den * ↑c.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hc hc))
  have e1 : a.num * ↑c.den * (↑b.den * ↑c.den) = a.num * ↑b.den * (↑c.den * ↑c.den) := by ac_rfl
  have e2 : b.num * ↑c.den * (↑a.den * ↑c.den) = b.num * ↑a.den * (↑c.den * ↑c.den) := by ac_rfl
  have e3 : c.num * ↑a.den * (↑b.den * ↑c.den) = c.num * ↑b.den * (↑a.den * ↑c.den) := by ac_rfl
  rw [e1, e2, e3]
  omega

theorem add_lt_add_right {x y : Q} (h : x < y) (z : Q) : x + z < y + z := by
  refine ⟨add_le_add_right h.1 z, ?_⟩
  intro heq; apply h.2
  calc x = x + (0 : Q) := (add_zero x).symm
    _ = x + (z + (-z)) := by rw [add_neg_cancel]
    _ = x + z + (-z) := (add_assoc x z (-z)).symm
    _ = y + z + (-z) := by rw [heq]
    _ = y + (z + (-z)) := add_assoc y z (-z)
    _ = y + (0 : Q) := by rw [add_neg_cancel]
    _ = y := add_zero y

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change (0 : Int) * ↑(a.den * b.den) ≤ (a.num * b.num) * 1
  have ha : 0 ≤ a.num := by
    have : (0 : Int) * ↑a.den ≤ a.num * 1 := hx; omega
  have hb : 0 ≤ b.num := by
    have : (0 : Int) * ↑b.den ≤ b.num * 1 := hy; omega
  simp [Int.mul_nonneg ha hb]

theorem mul_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  intro heq
  have hx0 : x ≠ 0 := fun h => hx.2 h.symm
  have hy0 : y ≠ 0 := fun h => hy.2 h.symm
  have h1 : x * inv x * y = y := by rw [mul_inv_cancel hx0, one_mul]
  have h2 : x * inv x * y = (x * y) * inv x := by
    rw [mul_assoc, mul_comm (inv x) y, ← mul_assoc]
  rw [← heq, zero_mul] at h2
  exact hy0 (h1.symm.trans h2)

theorem half_pos : (0 : Q) < mk 1 2 (by decide) := by
  exact (lt_iff_ltPair ⟨0, 1, by decide⟩ ⟨1, 2, by decide⟩).mpr (by unfold ltPair; decide)

theorem dense {x y : Q} (h : x < y) : ∃ z : Q, x < z ∧ z < y := by
  let half : Q := mk 1 2 (by decide)
  have h2 : half + half = 1 := by
    apply Quotient.sound; change qEquiv _ _; unfold qEquiv addPair; decide
  refine ⟨(x + y) * half, ?_, ?_⟩
  · have hlt : x + x < x + y := by
      rw [add_comm x x, add_comm x y]; exact add_lt_add_right h x
    have hmul : (x + x) * half < (x + y) * half := by
      have hdiff : 0 < ((x + y) + -(x + x)) * half := by
        apply mul_pos _ half_pos
        have := add_lt_add_right hlt (-(x + x))
        rw [add_neg_cancel] at this; exact this
      rw [add_mul, neg_mul] at hdiff
      have := add_lt_add_right hdiff ((x + x) * half)
      rw [zero_add, add_assoc, add_comm (-((x + x) * half)), add_neg_cancel, add_zero] at this
      exact this
    have hx : (x + x) * half = x := by
      rw [add_mul, ← mul_add, h2, mul_one]
    rwa [hx] at hmul
  · have hlt : x + y < y + y := add_lt_add_right h y
    have hmul : (x + y) * half < (y + y) * half := by
      have hdiff : 0 < ((y + y) + -(x + y)) * half := by
        apply mul_pos _ half_pos
        have := add_lt_add_right hlt (-(x + y))
        rw [add_neg_cancel] at this; exact this
      rw [add_mul, neg_mul] at hdiff
      have := add_lt_add_right hdiff ((x + y) * half)
      rw [zero_add, add_assoc, add_comm (-((x + y) * half)), add_neg_cancel, add_zero] at this
      exact this
    have hy : (y + y) * half = y := by
      rw [add_mul, ← mul_add, h2, mul_one]
    rwa [hy] at hmul

theorem archimedean (x : Q) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ a =>
  refine ⟨a.num.toNat + 1, ?_⟩
  exact (lt_iff_ltPair a ⟨((a.num.toNat + 1 : Nat) : Int), 1, by decide⟩).mpr (by
    unfold ltPair; simp only
    have hd : (1 : Int) ≤ a.den := by have := a.den_pos; omega
    have h3 : ((a.num.toNat + 1 : Nat) : Int) * 1 ≤ ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hd (by omega)
    omega)

theorem neg_neg (x : Q) : -(-x) = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; change qEquiv _ _; unfold qEquiv negPair; simp

theorem neg_add (x y : Q) : -(x + y) = (-x) + (-y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; change qEquiv _ _; unfold qEquiv addPair negPair
  simp [Int.neg_add, Int.neg_mul]

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound; change qEquiv _ _; unfold qEquiv negPair; decide

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := h.1

theorem not_le_of_lt {x y : Q} (h : x < y) : ¬ (y ≤ x) := fun hle =>
  h.2 (le_antisymm h.1 hle)

theorem lt_or_ge (x y : Q) : x < y ∨ y ≤ x := by
  cases le_total x y with
  | inr hyx => exact Or.inr hyx
  | inl hxy =>
    cases Classical.em (x = y) with
    | inl heq => exact Or.inr (heq ▸ le_refl y)
    | inr hne => exact Or.inl ⟨hxy, hne⟩

theorem lt_of_not_ge {x y : Q} (h : ¬ (y ≤ x)) : x < y := by
  cases lt_or_ge x y with
  | inl hlt => exact hlt
  | inr hge => exact absurd hge h

theorem le_of_not_lt {x y : Q} (h : ¬ (y < x)) : x ≤ y := by
  cases lt_or_ge y x with
  | inl hlt => exact absurd hlt h
  | inr hge => exact hge

theorem neg_le_neg {x y : Q} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right h (-x + -y)
  have eL : x + (-x + -y) = -y := by rw [← add_assoc, add_neg_cancel, zero_add]
  have eR : y + (-x + -y) = -x := by rw [add_comm (-x) (-y), ← add_assoc, add_neg_cancel, zero_add]
  rwa [eL, eR] at h1

theorem neg_lt_neg {x y : Q} (h : x < y) : -y < -x := by
  refine ⟨neg_le_neg h.1, ?_⟩
  intro heq; apply h.2
  have := congrArg (fun z : Q => -z) heq
  rw [neg_neg, neg_neg] at this; exact this.symm

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : Q} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : Q} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem sub_pos {x y : Q} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have := add_lt_add_right h x
    change (0 : Q) + x < y + (-x) + x at this
    rw [zero_add, add_assoc, add_comm (-x) x, add_neg_cancel, add_zero] at this
    exact this
  · intro h
    have := add_lt_add_right h (-x)
    rw [add_neg_cancel] at this; exact this

theorem mul_le_mul_of_nonneg_right {x y z : Q} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  have hdiff : 0 ≤ (y - x) * z := by
    apply mul_nonneg _ hz
    have := add_le_add_right h (-x)
    rw [add_neg_cancel] at this; exact this
  change 0 ≤ (y + -x) * z at hdiff
  rw [add_mul, neg_mul] at hdiff
  have := add_le_add_right hdiff (x * z)
  rw [zero_add, add_assoc, add_comm (-(x * z)), add_neg_cancel, add_zero] at this
  exact this

theorem mul_lt_mul_of_pos_right {x y z : Q} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  have hdiff : 0 < (y - x) * z := mul_pos (sub_pos.mpr h) hz
  change 0 < (y + -x) * z at hdiff
  rw [add_mul, neg_mul] at hdiff
  have := add_lt_add_right hdiff (x * z)
  rw [zero_add, add_assoc, add_comm (-(x * z)), add_neg_cancel, add_zero] at this
  exact this

theorem mul_lt_mul_of_pos_left {x y z : Q} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [mul_comm z x, mul_comm z y]; exact mul_lt_mul_of_pos_right h hz

theorem inv_pos {x : Q} (hx : 0 < x) : 0 < inv x := by
  cases lt_or_ge 0 (inv x) with
  | inl h => exact h
  | inr hle =>
    have hmul : inv x * x ≤ 0 * x := mul_le_mul_of_nonneg_right hle hx.1
    rw [mul_comm, mul_inv_cancel (fun h => hx.2 h.symm), zero_mul] at hmul
    have h01 : (0 : Q) < 1 := (lt_iff_ltPair ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩).mpr (by unfold ltPair; decide)
    exact absurd hmul (not_le_of_lt h01)

theorem zero_lt_one : (0 : Q) < 1 :=
  (lt_iff_ltPair ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩).mpr (by unfold ltPair; decide)

end Q

/-! ## Section 2: Complete Ordered Field of Dedekind Reals (`R`) -/

structure R where
  L : Q → Prop
  nonempty : ∃ q, L q
  bounded : ∃ q, ¬ L q
  down : ∀ {p q}, p < q → L q → L p
  no_max : ∀ {p}, L p → ∃ q, p < q ∧ L q

namespace R

theorem ext {x y : R} (h : ∀ q, x.L q ↔ y.L q) : x = y := by
  cases x; cases y; congr; funext q; exact propext (h q)

def le (x y : R) : Prop := ∀ q, x.L q → y.L q
def lt (x y : R) : Prop := ∃ q, ¬ x.L q ∧ y.L q

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

def ofQ (r : Q) : R where
  L q := q < r
  nonempty := ⟨r + -(1 : Q), by
    have := Q.add_lt_add_right (Q.neg_lt_neg Q.zero_lt_one) r
    rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this⟩
  bounded := ⟨r, Q.not_lt_self r⟩
  down h1 h2 := Q.lt_trans h1 h2
  no_max h := Q.dense h

def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
instance : OfNat R n where
  ofNat := ofNat n

theorem ofQ_le_iff (a b : Q) : ofQ a ≤ ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Q.le_of_not_lt
    intro hba
    have : b < b := h b hba
    exact Q.not_lt_self b this
  · intro hab q hqa
    exact Q.lt_of_lt_of_le hqa hab

theorem ofQ_lt_iff (a b : Q) : ofQ a < ofQ b ↔ a < b := by
  constructor
  · rintro ⟨q, hna, hqb⟩
    have haq : a ≤ q := Q.le_of_not_lt hna
    exact Q.lt_of_le_of_lt haq hqb
  · intro hab
    exact ⟨a, Q.not_lt_self a, hab⟩

theorem le_refl (x : R) : x ≤ x := fun _ h => h
theorem le_trans {x y z : R} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := fun q h => h2 q (h1 q h)
theorem le_antisymm {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ext (fun q => ⟨h1 q, h2 q⟩)

theorem le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  cases Classical.em (x ≤ y) with
  | inl h => exact Or.inl h
  | inr hnot =>
    apply Or.inr
    intro q hq
    have hex : ∃ r, x.L r ∧ ¬ y.L r := by
      cases Classical.em (∃ r, x.L r ∧ ¬ y.L r) with
      | inl e => exact e
      | inr ne =>
        exfalso; apply hnot; intro r hr
        cases Classical.em (y.L r) with
        | inl hy => exact hy
        | inr hny => exact absurd ⟨r, hr, hny⟩ ne
    rcases hex with ⟨r, hxr, hnyr⟩
    cases Q.lt_or_ge q r with
    | inl hqr => exact x.down hqr hxr
    | inr hrq =>
      cases Q.lt_or_ge r q with
      | inl hrq' => exact absurd (y.down hrq' hq) hnyr
      | inr hqr' => rw [Q.le_antisymm hqr' hrq]; exact hxr

theorem le_of_lt {x y : R} (h : x < y) : x ≤ y := by
  rcases h with ⟨r, hnxr, hyr⟩
  intro q hxq
  cases Q.lt_or_ge q r with
  | inl hqr => exact y.down hqr hyr
  | inr hrq =>
    cases Q.lt_or_ge r q with
    | inl hrq' => exact absurd (x.down hrq' hxq) hnxr
    | inr hqr' => rw [Q.le_antisymm hrq hqr'] at hnxr; exact absurd hxq hnxr

theorem lt_iff_le_and_ne {x y : R} : x < y ↔ x ≤ y ∧ x ≠ y := by
  constructor
  · intro h
    refine ⟨le_of_lt h, ?_⟩
    intro heq; rw [heq] at h
    rcases h with ⟨q, h1, h2⟩; exact h1 h2
  · rintro ⟨hle, hne⟩
    cases Classical.em (∃ q, ¬ x.L q ∧ y.L q) with
    | inl hex => exact hex
    | inr hno =>
      exfalso; apply hne; apply ext; intro q
      refine ⟨hle q, fun hy => ?_⟩
      cases Classical.em (x.L q) with
      | inl hx => exact hx
      | inr hnx => exact absurd ⟨q, hnx, hy⟩ hno

theorem not_lt_of_ge {x y : R} (h : y ≤ x) : ¬ (x < y) := by
  rintro ⟨q, hnx, hy⟩; exact hnx (h q hy)

theorem lt_of_not_ge {x y : R} (h : ¬ (y ≤ x)) : x < y := by
  cases le_total x y with
  | inl hle =>
    exact lt_iff_le_and_ne.mpr ⟨hle, fun heq => h (heq ▸ le_refl x)⟩
  | inr hge => exact absurd hge h

theorem le_of_not_lt {x y : R} (h : ¬ (y < x)) : x ≤ y := by
  cases le_total x y with
  | inl hle => exact hle
  | inr hge =>
    cases Classical.em (y = x) with
    | inl heq => rw [heq]; exact le_refl x
    | inr hne => exact absurd (lt_iff_le_and_ne.mpr ⟨hge, hne⟩) h

theorem lt_of_le_of_lt {x y z : R} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rcases h2 with ⟨q, hny, hz⟩
  exact ⟨q, fun hx => hny (h1 q hx), hz⟩

theorem lt_of_lt_of_le {x y z : R} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rcases h1 with ⟨q, hnx, hy⟩
  exact ⟨q, hnx, h2 q hy⟩

theorem lt_trans {x y z : R} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_or_ge (x y : R) : x < y ∨ y ≤ x := by
  cases Classical.em (y ≤ x) with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl (lt_of_not_ge h)

/-- Supremum of a nonempty bounded-above set of reals. -/
def sSup (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : R where
  L q := ∃ x, S x ∧ x.L q
  nonempty := by
    rcases hne with ⟨x, hx⟩
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, x, hx, hq⟩
  bounded := by
    rcases hbdd with ⟨M, hM⟩
    rcases M.bounded with ⟨q, hnq⟩
    exact ⟨q, fun ⟨x, hx, hxq⟩ => hnq (hM x hx q hxq)⟩
  down hlt := by
    rintro ⟨x, hx, hxq⟩
    exact ⟨x, hx, x.down hlt hxq⟩
  no_max := by
    rintro p ⟨x, hx, hxp⟩
    rcases x.no_max hxp with ⟨q, hpq, hxq⟩
    exact ⟨q, hpq, x, hx, hxq⟩

theorem le_sSup {S : R → Prop} {hne hbdd} {x : R} (hx : S x) : x ≤ sSup S hne hbdd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem sSup_le {S : R → Prop} {hne hbdd} {M : R} (hM : ∀ x, S x → x ≤ M) : sSup S hne hbdd ≤ M :=
  fun q ⟨x, hx, hxq⟩ => hM x hx q hxq

/-- Addition on Dedekind reals. -/
def add (x y : R) : R where
  L q := ∃ a b, x.L a ∧ y.L b ∧ q = a + b
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  bounded := by
    rcases x.bounded with ⟨a0, hna⟩
    rcases y.bounded with ⟨b0, hnb⟩
    refine ⟨a0 + b0, ?_⟩
    rintro ⟨a, b, ha, hb, heq⟩
    have ha' : a < a0 := by
      cases Q.lt_or_ge a a0 with
      | inl h => exact h
      | inr h =>
        cases Q.lt_or_ge a0 a with
        | inl h' => exact absurd (x.down h' ha) hna
        | inr h' => rw [Q.le_antisymm h h'] at hna; exact absurd ha hna
    have hb' : b < b0 := by
      cases Q.lt_or_ge b b0 with
      | inl h => exact h
      | inr h =>
        cases Q.lt_or_ge b0 b with
        | inl h' => exact absurd (y.down h' hb) hnb
        | inr h' => rw [Q.le_antisymm h h'] at hnb; exact absurd hb hnb
    have hlt := Q.add_lt_add ha' hb'
    rw [← heq] at hlt
    exact Q.not_lt_self _ hlt
  down {p q} hpq := by
    rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨p + (-b), b, ?_, hb, ?_⟩
    · apply x.down _ ha
      have := Q.add_lt_add_right hpq (-b)
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    · rw [Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero]
  no_max {p} := by
    rintro ⟨a, b, ha, hb, rfl⟩
    rcases x.no_max ha with ⟨a', ha', ha'x⟩
    exact ⟨a' + b, Q.add_lt_add_right ha' b, a', b, ha'x, hb, rfl⟩

/-- Negation on Dedekind reals. -/
def neg (x : R) : R where
  L q := ∃ r, q < r ∧ ¬ x.L (-r)
  nonempty := by
    rcases x.bounded with ⟨b, hnb⟩
    refine ⟨-b + -(1 : Q), -b, ?_, ?_⟩
    · have := Q.add_lt_add_right (Q.neg_lt_neg Q.zero_lt_one) (-b)
      rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this
    · rwa [Q.neg_neg]
  bounded := by
    rcases x.nonempty with ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rintro ⟨r, hlt, hnr⟩
    have h1 : -r < a := by
      have := Q.neg_lt_neg hlt; rwa [Q.neg_neg] at this
    exact hnr (x.down h1 ha)
  down hpq := by
    rintro ⟨r, hqr, hnr⟩
    exact ⟨r, Q.lt_trans hpq hqr, hnr⟩
  no_max := by
    rintro p ⟨r, hpr, hnr⟩
    rcases Q.dense hpr with ⟨m, hpm, hmr⟩
    exact ⟨m, hpm, r, hmr, hnr⟩

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨fun x y => add x (neg y)⟩

/-- Infimum of a nonempty bounded-below set of reals. -/
def sInf (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ m, ∀ x, S x → m ≤ x) : R :=
  neg (sSup (fun y => ∃ x, S x ∧ y = neg x)
    (let ⟨x, hx⟩ := hne; ⟨neg x, x, hx, rfl⟩)
    (let ⟨m, hm⟩ := hbdd
     ⟨neg m, fun y ⟨x, hx, hy⟩ => by
       rw [hy]; intro q ⟨r, hqr, hnx⟩
       exact ⟨r, hqr, fun hm' => hnx (hm x hx (-r) hm')⟩⟩))

theorem neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  intro q ⟨r, hqr, hny⟩
  exact ⟨r, hqr, fun hx => hny (h (-r) hx)⟩

theorem neg_neg (x : R) : -(-x) = x := by
  apply ext; intro q
  constructor
  · rintro ⟨r, hqr, hnnx⟩
    cases Classical.em (x.L q) with
    | inl h => exact h
    | inr hnq =>
      exfalso; apply hnnx
      refine ⟨-q, Q.neg_lt_neg hqr, ?_⟩
      rwa [Q.neg_neg]
  · intro hxq
    rcases x.no_max hxq with ⟨r, hqr, hxr⟩
    refine ⟨r, hqr, ?_⟩
    rintro ⟨s, hrs, hns⟩
    have : -s < r := by
      have := Q.neg_lt_neg hrs; rwa [Q.neg_neg] at this
    exact hns (x.down this hxr)

theorem sInf_le {S : R → Prop} {hne hbdd} {x : R} (hx : S x) : sInf S hne hbdd ≤ x := by
  unfold sInf
  have h1 : neg x ≤ sSup (fun y => ∃ x, S x ∧ y = neg x)
      (let ⟨x, hx⟩ := hne; ⟨neg x, x, hx, rfl⟩)
      (let ⟨m, hm⟩ := hbdd
       ⟨neg m, fun y ⟨x, hx, hy⟩ => by
         rw [hy]; intro q ⟨r, hqr, hnx⟩
         exact ⟨r, hqr, fun hm' => hnx (hm x hx (-r) hm')⟩⟩) :=
    le_sSup ⟨x, hx, rfl⟩
  have h2 := neg_le_neg h1
  change -(sSup _ _ _) ≤ -(-x) at h2
  rwa [neg_neg] at h2

theorem le_sInf {S : R → Prop} {hne hbdd} {m : R} (hm : ∀ x, S x → m ≤ x) : m ≤ sInf S hne hbdd := by
  unfold sInf
  have h1 : sSup (fun y => ∃ x, S x ∧ y = neg x)
      (let ⟨x, hx⟩ := hne; ⟨neg x, x, hx, rfl⟩)
      (let ⟨m0, hm0⟩ := hbdd
       ⟨neg m0, fun y ⟨x, hx, hy⟩ => by
         rw [hy]; intro q ⟨r, hqr, hnx⟩
         exact ⟨r, hqr, fun hm' => hnx (hm0 x hx (-r) hm')⟩⟩) ≤ neg m := by
    apply sSup_le
    rintro y ⟨x, hx, rfl⟩
    exact neg_le_neg (hm x hx)
  have h2 := neg_le_neg h1
  change -(-m) ≤ -(sSup _ _ _) at h2
  rwa [neg_neg] at h2

theorem add_comm (x y : R) : x + y = y + x := by
  apply ext; intro q
  constructor <;> (rintro ⟨a, b, ha, hb, heq⟩; exact ⟨b, a, hb, ha, by rw [Q.add_comm]; exact heq⟩)

theorem add_assoc (x y z : R) : x + y + z = x + (y + z) := by
  apply ext; intro q
  constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, Q.add_assoc a b c⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, (Q.add_assoc a b c).symm⟩

theorem zero_add (x : R) : (0 : R) + x = x := by
  apply ext; intro q
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have hlt : a + b < (0 : Q) + b := Q.add_lt_add_right ha b
    rw [Q.zero_add] at hlt
    exact x.down hlt hb
  · intro hxq
    rcases x.no_max hxq with ⟨b, hqb, hxb⟩
    refine ⟨q + (-b), b, ?_, hxb, ?_⟩
    · change q + (-b) < (0 : Q)
      have := Q.add_lt_add_right hqb (-b)
      rwa [Q.add_neg_cancel] at this
    · rw [Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero]

theorem add_zero (x : R) : x + (0 : R) = x := by rw [add_comm, zero_add]

theorem add_le_add_right {x y : R} (h : x ≤ y) (z : R) : x + z ≤ y + z := by
  rintro q ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, h a ha, hb, rfl⟩

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

private theorem cut_gap (x : R) {ε : Q} (hε : 0 < ε) : ∃ a : Q, x.L a ∧ ¬ x.L (a + ε) := by
  rcases x.nonempty with ⟨a0, ha0⟩
  rcases x.bounded with ⟨b0, hnb0⟩
  rcases Q.archimedean ((b0 - a0) * Q.inv ε) with ⟨N, hN⟩
  have hbound : ¬ x.L (a0 + Q.ofNat N * ε) := by
    intro hL
    apply hnb0
    apply x.down _ hL
    have hmul : (b0 - a0) * Q.inv ε * ε < Q.ofNat N * ε :=
      Q.mul_lt_mul_of_pos_right hN hε
    have hinv : (b0 - a0) * Q.inv ε * ε = b0 - a0 := by
      rw [Q.mul_assoc, Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel (fun h => hε.2 h.symm), Q.mul_one]
    rw [hinv] at hmul
    have hadd := Q.add_lt_add_right hmul a0
    change (b0 + -a0) + a0 < Q.ofNat N * ε + a0 at hadd
    rw [Q.add_assoc, Q.add_comm (-a0) a0, Q.add_neg_cancel, Q.add_zero, Q.add_comm] at hadd
    exact hadd
  -- Find the first k < N where x.L (a0 + k*ε) and ¬ x.L (a0 + (k+1)*ε)
  suffices ∀ n : Nat, x.L a0 → ¬ x.L (a0 + Q.ofNat n * ε) → ∃ a, x.L a ∧ ¬ x.L (a + ε) from
    this N ha0 hbound
  intro n
  induction n with
  | zero =>
    intro h0 h1
    have heq : a0 + Q.ofNat 0 * ε = a0 := by
      change a0 + (0 : Q) * ε = a0
      rw [Q.zero_mul, Q.add_zero]
    rw [heq] at h1; exact absurd h0 h1
  | succ k ih =>
    intro h0 h1
    cases Classical.em (x.L (a0 + Q.ofNat k * ε)) with
    | inr hnk => exact ih h0 hnk
    | inl hk =>
      refine ⟨a0 + Q.ofNat k * ε, hk, ?_⟩
      have hsucc : Q.ofNat (k + 1) = Q.ofNat k + 1 := by
        apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; simp
      rw [hsucc, Q.add_mul, Q.one_mul, ← Q.add_assoc] at h1
      exact h1

theorem add_neg_cancel (x : R) : x + (-x) = (0 : R) := by
  apply ext; intro q
  constructor
  · rintro ⟨a, b, ha, ⟨r, hbr, hnr⟩, rfl⟩
    change a + b < (0 : Q)
    have har : a < -r := by
      cases Q.lt_or_ge a (-r) with
      | inl h => exact h
      | inr h =>
        cases Q.lt_or_ge (-r) a with
        | inl h' => exact absurd (x.down h' ha) hnr
        | inr h' => rw [Q.le_antisymm h h'] at hnr; exact absurd ha hnr
    have hlt := Q.add_lt_add har hbr
    rw [Q.add_comm (-r) r, Q.add_neg_cancel] at hlt
    exact hlt
  · intro hq0
    change q < (0 : Q) at hq0
    have hpos : 0 < -q := by
      have := Q.neg_lt_neg hq0; rwa [Q.neg_zero] at this
    rcases Q.dense hpos with ⟨ε, hε, hεq⟩
    rcases cut_gap x hε with ⟨a, ha, hna⟩
    refine ⟨a, q + (-a), ha, ?_, ?_⟩
    · refine ⟨-(a + ε), ?_, ?_⟩
      · have h1 : q + (-a) < (-ε) + (-a) := by
          apply Q.add_lt_add_right _ (-a)
          have := Q.neg_lt_neg hεq; rwa [Q.neg_neg] at this
        rwa [Q.neg_add, Q.add_comm (-a) (-ε)]
      · rwa [Q.neg_neg]
    · rw [Q.add_comm q (-a), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]

theorem ofQ_add (a b : Q) : ofQ (a + b) = ofQ a + ofQ b := by
  apply ext; intro q
  constructor
  · intro hq
    change q < a + b at hq
    have h1 : q + (-b) < a := by
      have := Q.add_lt_add_right hq (-b)
      rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    rcases Q.dense h1 with ⟨c, hqc, hca⟩
    refine ⟨c, q + (-c), hca, ?_, ?_⟩
    · change q + (-c) < b
      have h2 := Q.add_lt_add_right hqc (-c)
      rw [Q.add_neg_cancel] at h2
      have h3 := Q.add_lt_add_right h2 b
      rw [Q.zero_add] at h3
      have heq : q + (-b) + (-c) + b = q + (-c) := by
        calc q + (-b) + (-c) + b
            = q + (-c) + ((-b) + b) := by
                rw [Q.add_assoc, Q.add_assoc, Q.add_comm (-b) ((-c) + b),
                    Q.add_assoc, Q.add_comm b (-b), ← Q.add_assoc]
          _ = q + (-c) + (0 : Q) := by rw [Q.add_comm (-b) b, Q.add_neg_cancel]
          _ = q + (-c) := Q.add_zero _
      rwa [heq] at h3
    · rw [Q.add_comm q (-c), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  · rintro ⟨c, d, hc, hd, rfl⟩
    exact Q.add_lt_add hc hd

theorem ofQ_neg (a : Q) : ofQ (-a) = -ofQ a := by
  apply ext; intro q
  constructor
  · intro hq
    rcases Q.dense hq with ⟨r, hqr, hra⟩
    refine ⟨r, hqr, ?_⟩
    change ¬ (-r < a)
    have h1 : a < -r := by
      have := Q.neg_lt_neg hra; rwa [Q.neg_neg] at this
    exact fun h2 => Q.not_lt_self _ (Q.lt_trans h1 h2)
  · rintro ⟨r, hqr, hnr⟩
    change ¬ (-r < a) at hnr
    have har : a ≤ -r := Q.le_of_not_lt hnr
    have hra : r ≤ -a := by
      have := Q.neg_le_neg har; rwa [Q.neg_neg] at this
    exact Q.lt_of_lt_of_le hqr hra

theorem neg_add (x y : R) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0 := by
    calc (x + y) + ((-x) + (-y))
        = (x + (-x)) + (y + (-y)) := by
            rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x), add_assoc (-x) y (-y), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := zero_add 0
  calc -(x + y) = -(x + y) + 0 := (add_zero _).symm
    _ = -(x + y) + ((x + y) + ((-x) + (-y))) := by rw [h]
    _ = (-(x + y) + (x + y)) + ((-x) + (-y)) := (add_assoc _ _ _).symm
    _ = 0 + ((-x) + (-y)) := by rw [add_comm (-(x + y)), add_neg_cancel]
    _ = (-x) + (-y) := zero_add _

theorem add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  refine lt_iff_le_and_ne.mpr ⟨add_le_add_right (le_of_lt h) z, ?_⟩
  intro heq
  apply (lt_iff_le_and_ne.mp h).2
  calc x = x + 0 := (add_zero x).symm
    _ = x + (z + (-z)) := by rw [add_neg_cancel]
    _ = x + z + (-z) := (add_assoc _ _ _).symm
    _ = y + z + (-z) := by rw [heq]
    _ = y + (z + (-z)) := add_assoc _ _ _
    _ = y + 0 := by rw [add_neg_cancel]
    _ = y := add_zero y

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

/-- Multiplication of nonnegative Dedekind reals. -/
def mulNonneg (x y : R) : R where
  L q := q < (0 : Q) ∨ ∃ a b, (0 : Q) ≤ a ∧ (0 : Q) ≤ b ∧ x.L a ∧ y.L b ∧ q < a * b
  nonempty := ⟨-(1 : Q), Or.inl (by
    have := Q.neg_lt_neg Q.zero_lt_one; rwa [Q.neg_zero] at this)⟩
  bounded := by
    rcases x.bounded with ⟨a0, hna⟩
    rcases y.bounded with ⟨b0, hnb⟩
    rcases Q.archimedean a0 with ⟨na, hna'⟩
    rcases Q.archimedean b0 with ⟨nb, hnb'⟩
    have ha0 : ∀ a, x.L a → a < Q.ofNat na := fun a ha => by
      have h1 : a < a0 := by
        cases Q.lt_or_ge a a0 with
        | inl h => exact h
        | inr h =>
          cases Q.lt_or_ge a0 a with
          | inl h' => exact absurd (x.down h' ha) hna
          | inr h' => rw [Q.le_antisymm h h'] at hna; exact absurd ha hna
      exact Q.lt_trans h1 hna'
    have hb0 : ∀ b, y.L b → b < Q.ofNat nb := fun b hb => by
      have h1 : b < b0 := by
        cases Q.lt_or_ge b b0 with
        | inl h => exact h
        | inr h =>
          cases Q.lt_or_ge b0 b with
          | inl h' => exact absurd (y.down h' hb) hnb
          | inr h' => rw [Q.le_antisymm h h'] at hnb; exact absurd hb hnb
      exact Q.lt_trans h1 hnb'
    refine ⟨Q.ofNat na * Q.ofNat nb, ?_⟩
    rintro (hneg | ⟨a, b, ha0', hb0', ha, hb, hlt⟩)
    · have hnn : (0 : Q) ≤ Q.ofNat na * Q.ofNat nb :=
        Q.mul_nonneg (show (0 : Q) ≤ Q.ofNat na from by
          change (0 : Int) * 1 ≤ (na : Int) * 1; omega)
          (show (0 : Q) ≤ Q.ofNat nb from by
          change (0 : Int) * 1 ≤ (nb : Int) * 1; omega)
      exact Q.not_le_of_lt hneg hnn
    · have h1 : a * b ≤ Q.ofNat na * b := Q.mul_le_mul_of_nonneg_right (ha0 a ha).1 hb0'
      have hna_pos : (0 : Q) < Q.ofNat na := Q.lt_of_le_of_lt ha0' (ha0 a ha)
      have h2 : Q.ofNat na * b < Q.ofNat na * Q.ofNat nb := Q.mul_lt_mul_of_pos_left (hb0 b hb) hna_pos
      exact Q.not_lt_self _ (Q.lt_trans hlt (Q.lt_of_le_of_lt h1 h2))
  down hpq := by
    rintro (hq0 | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
    · exact Or.inl (Q.lt_trans hpq hq0)
    · exact Or.inr ⟨a, b, ha0, hb0, ha, hb, Q.lt_trans hpq hq⟩
  no_max := by
    rintro p (hp0 | ⟨a, b, ha0, hb0, ha, hb, hp⟩)
    · rcases Q.dense hp0 with ⟨m, hpm, hm0⟩
      exact ⟨m, hpm, Or.inl hm0⟩
    · rcases Q.dense hp with ⟨m, hpm, hm⟩
      exact ⟨m, hpm, Or.inr ⟨a, b, ha0, hb0, ha, hb, hm⟩⟩

noncomputable def mul (x y : R) : R :=
  if Classical.propDecidable (0 ≤ x) |>.decide then
    if Classical.propDecidable (0 ≤ y) |>.decide then mulNonneg x y
    else neg (mulNonneg x (neg y))
  else
    if Classical.propDecidable (0 ≤ y) |>.decide then neg (mulNonneg (neg x) y)
    else mulNonneg (neg x) (neg y)

noncomputable instance : Mul R := ⟨mul⟩

noncomputable def abs (x : R) : R :=
  if Classical.propDecidable (0 ≤ x) |>.decide then x else neg x

theorem neg_zero : -(0 : R) = 0 := by
  have := ofQ_neg (0 : Q); rw [Q.neg_zero] at this; exact this.symm

theorem neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  refine lt_iff_le_and_ne.mpr ⟨neg_le_neg (le_of_lt h), ?_⟩
  intro heq; apply (lt_iff_le_and_ne.mp h).2
  have := congrArg (fun z : R => -z) heq
  rw [neg_neg, neg_neg] at this; exact this.symm

theorem neg_nonneg_of_nonpos {x : R} (h : x ≤ 0) : 0 ≤ -x := by
  have := neg_le_neg h; rwa [neg_zero] at this

theorem neg_pos_of_neg {x : R} (h : x < 0) : 0 < -x := by
  have := neg_lt_neg h; rwa [neg_zero] at this

theorem sub_eq_add_neg (x y : R) : x - y = x + (-y) := rfl

theorem sub_self (x : R) : x - x = 0 := add_neg_cancel x

theorem sub_nonneg {x y : R} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have := add_le_add_right h x
    change (0 : R) + x ≤ y + (-x) + x at this
    rw [zero_add, add_assoc, add_comm (-x) x, add_neg_cancel, add_zero] at this
    exact this
  · intro h
    have := add_le_add_right h (-x)
    rwa [add_neg_cancel] at this

theorem sub_pos {x y : R} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have := add_lt_add_right h x
    change (0 : R) + x < y + (-x) + x at this
    rw [zero_add, add_assoc, add_comm (-x) x, add_neg_cancel, add_zero] at this
    exact this
  · intro h
    have := add_lt_add_right h (-x)
    rwa [add_neg_cancel] at this

theorem zero_lt_one : (0 : R) < 1 :=
  (ofQ_lt_iff 0 1).mpr Q.zero_lt_one

theorem mulNonneg_comm (x y : R) : mulNonneg x y = mulNonneg y x := by
  apply ext; intro q
  constructor
  · rintro (h | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb0, ha0, hb, ha, by rwa [Q.mul_comm]⟩
  · rintro (h | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb0, ha0, hb, ha, by rwa [Q.mul_comm]⟩

theorem mulNonneg_nonneg (x y : R) : 0 ≤ mulNonneg x y :=
  fun _ hq => Or.inl hq

theorem mulNonneg_zero_left (y : R) : mulNonneg 0 y = 0 := by
  apply ext; intro q
  constructor
  · rintro (h | ⟨a, b, ha0, _, ha, _, _⟩)
    · exact h
    · exact absurd ha0 (Q.not_le_of_lt ha)
  · intro hq; exact Or.inl hq

theorem mulNonneg_zero_right (x : R) : mulNonneg x 0 = 0 := by
  rw [mulNonneg_comm, mulNonneg_zero_left]

theorem mulNonneg_one_left {x : R} (hx : 0 ≤ x) : mulNonneg 1 x = x := by
  apply ext; intro q
  constructor
  · rintro (hq0 | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
    · exact hx q hq0
    · change a < (1 : Q) at ha
      have h1 : a * b ≤ (1 : Q) * b := Q.mul_le_mul_of_nonneg_right ha.1 hb0
      rw [Q.one_mul] at h1
      exact x.down (Q.lt_of_lt_of_le hq h1) hb
  · intro hxq
    cases Q.lt_or_ge q 0 with
    | inl hneg => exact Or.inl hneg
    | inr hnn =>
      rcases x.no_max hxq with ⟨b, hqb, hxb⟩
      have hbpos : (0 : Q) < b := Q.lt_of_le_of_lt hnn hqb
      have hratio : q * Q.inv b < (1 : Q) := by
        have := Q.mul_lt_mul_of_pos_right hqb (Q.inv_pos hbpos)
        rwa [Q.mul_inv_cancel (fun h => hbpos.2 h.symm)] at this
      rcases Q.dense hratio with ⟨a, hqa, ha1⟩
      have ha0 : (0 : Q) ≤ a := Q.le_trans (Q.mul_nonneg hnn (Q.inv_pos hbpos).1) hqa.1
      refine Or.inr ⟨a, b, ha0, hbpos.1, ha1, hxb, ?_⟩
      have := Q.mul_lt_mul_of_pos_right hqa hbpos
      rw [Q.mul_assoc, Q.mul_comm (Q.inv b) b, Q.mul_inv_cancel (fun h => hbpos.2 h.symm), Q.mul_one] at this
      exact this

theorem mulNonneg_assoc (x y z : R) :
    mulNonneg (mulNonneg x y) z = mulNonneg x (mulNonneg y z) := by
  apply ext; intro q
  constructor
  · rintro (h | ⟨ab, c, hab0, hc0, hab, hc, hq⟩)
    · exact Or.inl h
    · rcases hab with (habneg | ⟨a, b, ha0, hb0, ha, hb, hablt⟩)
      · exact absurd hab0 (Q.not_le_of_lt habneg)
      · refine Or.inr ⟨a, b * c, ha0, Q.mul_nonneg hb0 hc0, ha, ?_, ?_⟩
        · cases Q.lt_or_ge 0 (b * c) with
          | inl hbc =>
            rcases y.no_max hb with ⟨b', hbb', hyb'⟩
            rcases z.no_max hc with ⟨c', hcc', hzc'⟩
            have hb'p : (0 : Q) < b' := Q.lt_of_le_of_lt hb0 hbb'
            have hc'p : (0 : Q) < c' := Q.lt_of_le_of_lt hc0 hcc'
            refine Or.inr ⟨b', c', hb'p.1, hc'p.1, hyb', hzc', ?_⟩
            exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_right hbb'.1 hc0) (Q.mul_lt_mul_of_pos_left hcc' hb'p)
          | inr hbc0 =>
            have hbc_eq : b * c = 0 := Q.le_antisymm hbc0 (Q.mul_nonneg hb0 hc0)
            rcases y.no_max hb with ⟨b', hbb', hyb'⟩
            rcases z.no_max hc with ⟨c', hcc', hzc'⟩
            have hb'p : (0 : Q) < b' := Q.lt_of_le_of_lt hb0 hbb'
            have hc'p : (0 : Q) < c' := Q.lt_of_le_of_lt hc0 hcc'
            refine Or.inr ⟨b', c', hb'p.1, hc'p.1, hyb', hzc', ?_⟩
            rw [hbc_eq]; exact Q.mul_pos hb'p hc'p
        · have h1 : ab * c ≤ (a * b) * c := Q.mul_le_mul_of_nonneg_right hablt.1 hc0
          rw [Q.mul_assoc] at h1
          exact Q.lt_of_lt_of_le hq h1
  · rintro (h | ⟨a, bc, ha0, hbc0, ha, hbc, hq⟩)
    · exact Or.inl h
    · rcases hbc with (hbcneg | ⟨b, c, hb0, hc0, hb, hc, hbclt⟩)
      · exact absurd hbc0 (Q.not_le_of_lt hbcneg)
      · refine Or.inr ⟨a * b, c, Q.mul_nonneg ha0 hb0, hc0, ?_, hc, ?_⟩
        · rcases x.no_max ha with ⟨a', haa', hxa'⟩
          rcases y.no_max hb with ⟨b', hbb', hyb'⟩
          have ha'p : (0 : Q) < a' := Q.lt_of_le_of_lt ha0 haa'
          have hb'p : (0 : Q) < b' := Q.lt_of_le_of_lt hb0 hbb'
          refine Or.inr ⟨a', b', ha'p.1, hb'p.1, hxa', hyb', ?_⟩
          exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_right haa'.1 hb0) (Q.mul_lt_mul_of_pos_left hbb' ha'p)
        · have h1 : a * bc ≤ a * (b * c) := by
            rw [Q.mul_comm a bc, Q.mul_comm a (b * c)]
            exact Q.mul_le_mul_of_nonneg_right hbclt.1 ha0
          rw [← Q.mul_assoc] at h1
          exact Q.lt_of_lt_of_le hq h1

theorem mulNonneg_add {x y z : R} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg x (y + z) = mulNonneg x y + mulNonneg x z := by
  apply ext; intro q
  constructor
  · rintro (hq0 | ⟨a, bc, ha0, hbc0, ha, ⟨b, c, hb, hc, rfl⟩, hq⟩)
    · refine ⟨q * Q.mk 1 2 (by decide), q * Q.mk 1 2 (by decide), Or.inl ?_, Or.inl ?_, ?_⟩
      · have hneg : (0 : Q) < (-q) * Q.mk 1 2 (by decide) :=
          Q.mul_pos (by have := Q.neg_lt_neg hq0; rwa [Q.neg_zero] at this) Q.half_pos
        rw [Q.neg_mul] at hneg
        have := Q.neg_lt_neg hneg; rwa [Q.neg_neg, Q.neg_zero] at this
      · have hneg : (0 : Q) < (-q) * Q.mk 1 2 (by decide) :=
          Q.mul_pos (by have := Q.neg_lt_neg hq0; rwa [Q.neg_zero] at this) Q.half_pos
        rw [Q.neg_mul] at hneg
        have := Q.neg_lt_neg hneg; rwa [Q.neg_neg, Q.neg_zero] at this
      · have h2 : Q.mk 1 2 (by decide) + Q.mk 1 2 (by decide) = 1 := by
          apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; decide
        rw [← Q.mul_add, h2, Q.mul_one]
    · -- q < a * (b + c) = a*b + a*c
      have hpos_a : 0 ≤ a := ha0
      rcases x.no_max ha with ⟨a', haa', hxa'⟩
      have ha'p : (0 : Q) < a' := Q.lt_of_le_of_lt ha0 haa'
      rcases y.no_max hb with ⟨b', hbb', hyb'⟩
      rcases z.no_max hc with ⟨c', hcc', hzc'⟩
      have hq' : q < a' * (b' + c') := by
        have h1 : a * (b + c) ≤ a' * (b + c) := Q.mul_le_mul_of_nonneg_right haa'.1 hbc0
        have h2 : a' * (b + c) < a' * (b' + c') := Q.mul_lt_mul_of_pos_left (Q.add_lt_add hbb' hcc') ha'p
        exact Q.lt_trans hq (Q.lt_of_le_of_lt h1 h2)
      rw [Q.mul_add] at hq'
      let d := (a' * b' + a' * c') - q
      have hd : (0 : Q) < d := Q.sub_pos.mpr hq'
      let half := Q.mk 1 2 (by decide)
      have h2 : half + half = 1 := by
        apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; decide
      have hdh : (0 : Q) < d * half := Q.mul_pos hd Q.half_pos
      refine ⟨a' * b' - d * half, a' * c' - d * half, ?_, ?_, ?_⟩
      · cases Q.lt_or_ge (a' * b' - d * half) 0 with
        | inl hneg => exact Or.inl hneg
        | inr hnn =>
          have hb'0 : (0 : Q) ≤ b' := by
            cases Q.lt_or_ge b' 0 with
            | inr h => exact h
            | inl hbn =>
              have habn : a' * b' < 0 := by
                have := Q.mul_lt_mul_of_pos_left hbn ha'p; rwa [Q.mul_zero] at this
              have hlt0 : a' * b' - d * half < 0 := by
                have h1 := Q.add_lt_add habn (by have := Q.neg_lt_neg hdh; rwa [Q.neg_zero] at this)
                rwa [Q.add_zero] at h1
              exact absurd hnn (Q.not_le_of_lt hlt0)
          refine Or.inr ⟨a', b', ha'p.1, hb'0, hxa', hyb', ?_⟩
          have := Q.add_lt_add_right (by have := Q.neg_lt_neg hdh; rwa [Q.neg_zero] at this) (a' * b')
          rw [Q.zero_add, Q.add_comm] at this; exact this
      · cases Q.lt_or_ge (a' * c' - d * half) 0 with
        | inl hneg => exact Or.inl hneg
        | inr hnn =>
          have hc'0 : (0 : Q) ≤ c' := by
            cases Q.lt_or_ge c' 0 with
            | inr h => exact h
            | inl hcn =>
              have hacn : a' * c' < 0 := by
                have := Q.mul_lt_mul_of_pos_left hcn ha'p; rwa [Q.mul_zero] at this
              have hlt0 : a' * c' - d * half < 0 := by
                have h1 := Q.add_lt_add hacn (by have := Q.neg_lt_neg hdh; rwa [Q.neg_zero] at this)
                rwa [Q.add_zero] at h1
              exact absurd hnn (Q.not_le_of_lt hlt0)
          refine Or.inr ⟨a', c', ha'p.1, hc'0, hxa', hzc', ?_⟩
          have := Q.add_lt_add_right (by have := Q.neg_lt_neg hdh; rwa [Q.neg_zero] at this) (a' * c')
          rw [Q.zero_add, Q.add_comm] at this; exact this
      · change q = (a' * b' + -(d * half)) + (a' * c' + -(d * half))
        have hsum : (a' * b' + -(d * half)) + (a' * c' + -(d * half)) =
                    (a' * b' + a' * c') + -(d * half + d * half) := by
          rw [Q.neg_add]
          calc (a' * b' + -(d * half)) + (a' * c' + -(d * half))
              = a' * b' + (-(d * half) + (a' * c' + -(d * half))) := Q.add_assoc _ _ _
            _ = a' * b' + ((a' * c' + -(d * half)) + -(d * half)) := by rw [Q.add_comm (-(d * half))]
            _ = a' * b' + (a' * c' + (-(d * half) + -(d * half))) := by rw [Q.add_assoc]
            _ = (a' * b' + a' * c') + (-(d * half) + -(d * half)) := (Q.add_assoc _ _ _).symm
        rw [hsum, ← Q.mul_add d half half, h2, Q.mul_one]
        change q = (a' * b' + a' * c') + -((a' * b' + a' * c') + -q)
        rw [Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  · rintro ⟨q1, q2, hq1, hq2, rfl⟩
    cases Q.lt_or_ge (q1 + q2) 0 with
    | inl hneg => exact Or.inl hneg
    | inr hnn =>
      rcases hq1 with (hq1n | ⟨a1, b1, ha1, hb1, hxa1, hyb1, hlt1⟩)
      · rcases hq2 with (hq2n | ⟨a2, c2, ha2, hc2, hxa2, hzc2, hlt2⟩)
        · have hsum := Q.add_lt_add hq1n hq2n
          rw [Q.add_zero] at hsum
          exact absurd hnn (Q.not_le_of_lt hsum)
        · have hlt : q1 + q2 < a2 * c2 := by
            have h1 := Q.add_lt_add_right hq1n q2
            rw [Q.zero_add] at h1
            exact Q.lt_trans h1 hlt2
          have ha2p : (0 : Q) < a2 := by
            cases Q.lt_or_ge 0 a2 with
            | inl h => exact h
            | inr hle =>
              have h0 : a2 = 0 := Q.le_antisymm hle ha2
              rw [h0, Q.zero_mul] at hlt
              exact absurd hnn (Q.not_le_of_lt hlt)
          let d := a2 * c2 - (q1 + q2)
          have hd : (0 : Q) < d := Q.sub_pos.mpr hlt
          let eps := d * Q.inv a2 * Q.mk 1 2 (by decide)
          have heps : (0 : Q) < eps := Q.mul_pos (Q.mul_pos hd (Q.inv_pos ha2p)) Q.half_pos
          have hy_neg : y.L (-eps) := hy (-eps) (by have := Q.neg_lt_neg heps; rwa [Q.neg_zero] at this)
          have hlt' : q1 + q2 < a2 * (-eps + c2) := by
            rw [Q.mul_add, Q.mul_comm a2 (-eps), Q.neg_mul, Q.mul_comm eps a2]
            have hprod : a2 * eps = d * Q.mk 1 2 (by decide) := by
              change a2 * (d * Q.inv a2 * Q.mk 1 2 (by decide)) = d * Q.mk 1 2 (by decide)
              rw [← Q.mul_assoc, Q.mul_comm a2 (d * Q.inv a2), Q.mul_assoc d (Q.inv a2) a2,
                  Q.mul_comm (Q.inv a2) a2, Q.mul_inv_cancel (fun h => ha2p.2 h.symm), Q.mul_one]
            rw [hprod]
            have hhalf_lt : d * Q.mk 1 2 (by decide) < d := by
              have h2 : Q.mk 1 2 (by decide) + Q.mk 1 2 (by decide) = 1 := by
                apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; decide
              have hlt1 : Q.mk 1 2 (by decide) < (1 : Q) := by
                rw [← h2]; have := Q.add_lt_add_right Q.half_pos (Q.mk 1 2 (by decide))
                rwa [Q.zero_add] at this
              have := Q.mul_lt_mul_of_pos_left hlt1 hd
              rwa [Q.mul_one] at this
            have hsub := Q.add_lt_add_right (Q.neg_lt_neg hhalf_lt) (a2 * c2)
            have heqR : -d + a2 * c2 = q1 + q2 := by
              change -(a2 * c2 + -(q1 + q2)) + a2 * c2 = q1 + q2
              rw [Q.neg_add, Q.neg_neg, Q.add_comm (-(a2 * c2)) (q1 + q2), Q.add_assoc,
                  Q.add_comm (-(a2 * c2)) (a2 * c2), Q.add_neg_cancel, Q.add_zero]
            rwa [heqR] at hsub
          have hbc_nn : (0 : Q) ≤ -eps + c2 := by
            cases Q.lt_or_ge (-eps + c2) 0 with
            | inr h => exact h
            | inl hneg =>
              have := Q.mul_lt_mul_of_pos_left hneg ha2p
              rw [Q.mul_zero] at this
              exact absurd hnn (Q.not_le_of_lt (Q.lt_trans hlt' this))
          exact Or.inr ⟨a2, -eps + c2, ha2, hbc_nn, hxa2, ⟨-eps, c2, hy_neg, hzc2, rfl⟩, hlt'⟩
      · rcases hq2 with (hq2n | ⟨a2, c2, ha2, hc2, hxa2, hzc2, hlt2⟩)
        · have hlt : q1 + q2 < a1 * b1 := by
            have h1 := Q.add_lt_add_right hq2n q1
            rw [Q.zero_add, Q.add_comm] at h1
            exact Q.lt_trans h1 hlt1
          have ha1p : (0 : Q) < a1 := by
            cases Q.lt_or_ge 0 a1 with
            | inl h => exact h
            | inr hle =>
              have h0 : a1 = 0 := Q.le_antisymm hle ha1
              rw [h0, Q.zero_mul] at hlt
              exact absurd hnn (Q.not_le_of_lt hlt)
          let d := a1 * b1 - (q1 + q2)
          have hd : (0 : Q) < d := Q.sub_pos.mpr hlt
          let eps := d * Q.inv a1 * Q.mk 1 2 (by decide)
          have heps : (0 : Q) < eps := Q.mul_pos (Q.mul_pos hd (Q.inv_pos ha1p)) Q.half_pos
          have hz_neg : z.L (-eps) := hz (-eps) (by have := Q.neg_lt_neg heps; rwa [Q.neg_zero] at this)
          have hlt' : q1 + q2 < a1 * (b1 + -eps) := by
            rw [Q.mul_add, Q.mul_comm a1 (-eps), Q.neg_mul, Q.mul_comm eps a1]
            have hprod : a1 * eps = d * Q.mk 1 2 (by decide) := by
              change a1 * (d * Q.inv a1 * Q.mk 1 2 (by decide)) = d * Q.mk 1 2 (by decide)
              rw [← Q.mul_assoc, Q.mul_comm a1 (d * Q.inv a1), Q.mul_assoc d (Q.inv a1) a1,
                  Q.mul_comm (Q.inv a1) a1, Q.mul_inv_cancel (fun h => ha1p.2 h.symm), Q.mul_one]
            rw [hprod]
            have hhalf_lt : d * Q.mk 1 2 (by decide) < d := by
              have h2 : Q.mk 1 2 (by decide) + Q.mk 1 2 (by decide) = 1 := by
                apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; decide
              have hlt1 : Q.mk 1 2 (by decide) < (1 : Q) := by
                rw [← h2]; have := Q.add_lt_add_right Q.half_pos (Q.mk 1 2 (by decide))
                rwa [Q.zero_add] at this
              have := Q.mul_lt_mul_of_pos_left hlt1 hd
              rwa [Q.mul_one] at this
            have hsub := Q.add_lt_add_right (Q.neg_lt_neg hhalf_lt) (a1 * b1)
            have heqR : -d + a1 * b1 = q1 + q2 := by
              change -(a1 * b1 + -(q1 + q2)) + a1 * b1 = q1 + q2
              rw [Q.neg_add, Q.neg_neg, Q.add_comm (-(a1 * b1)) (q1 + q2), Q.add_assoc,
                  Q.add_comm (-(a1 * b1)) (a1 * b1), Q.add_neg_cancel, Q.add_zero]
            rw [Q.add_comm (a1 * b1)]
            rwa [heqR] at hsub
          have hbc_nn : (0 : Q) ≤ b1 + -eps := by
            cases Q.lt_or_ge (b1 + -eps) 0 with
            | inr h => exact h
            | inl hneg =>
              have := Q.mul_lt_mul_of_pos_left hneg ha1p
              rw [Q.mul_zero] at this
              exact absurd hnn (Q.not_le_of_lt (Q.lt_trans hlt' this))
          exact Or.inr ⟨a1, b1 + -eps, ha1, hbc_nn, hxa1, ⟨b1, -eps, hyb1, hz_neg, rfl⟩, hlt'⟩
        · -- Both nonnegative: take a = max a1 a2
          cases Q.le_total a1 a2 with
          | inl ha12 =>
            exact Or.inr ⟨a2, b1 + c2, ha2, by have := Q.add_le_add hb1 hc2; rwa [Q.add_zero] at this, hxa2, ⟨b1, c2, hyb1, hzc2, rfl⟩, by
              rw [Q.mul_add]
              have h1' : a1 * b1 ≤ a2 * b1 := Q.mul_le_mul_of_nonneg_right ha12 hb1
              exact Q.add_lt_add (Q.lt_of_lt_of_le hlt1 h1') hlt2⟩
          | inr ha21 =>
            exact Or.inr ⟨a1, b1 + c2, ha1, by have := Q.add_le_add hb1 hc2; rwa [Q.add_zero] at this, hxa1, ⟨b1, c2, hyb1, hzc2, rfl⟩, by
              rw [Q.mul_add]
              have h2' : a2 * c2 ≤ a1 * c2 := Q.mul_le_mul_of_nonneg_right ha21 hc2
              exact Q.add_lt_add hlt1 (Q.lt_of_lt_of_le hlt2 h2')⟩

private theorem dec_true {P : Prop} (h : P) : (Classical.propDecidable P).decide = true := by
  cases hd : (Classical.propDecidable P) with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

private theorem dec_false {P : Prop} (h : ¬ P) : (Classical.propDecidable P).decide = false := by
  cases hd : (Classical.propDecidable P) with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

-- General multiplication laws via sign splits
theorem mul_eq_mulNonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y = mulNonneg x y := by
  change mul x y = mulNonneg x y; unfold mul
  simp [dec_true hx, dec_true hy]

theorem mul_comm (x y : R) : x * y = y * x := by
  change mul x y = mul y x; unfold mul
  cases h1 : (Classical.propDecidable (0 ≤ x)).decide <;>
  cases h2 : (Classical.propDecidable (0 ≤ y)).decide <;>
  simp [mulNonneg_comm]

theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  change mul (-x) y = -(mul x y); unfold mul
  cases le_total 0 x with
  | inl hx0 =>
    cases Classical.em (x = 0) with
    | inl hx_eq =>
      rw [hx_eq, neg_zero]
      simp only [dec_true (le_refl (0 : R)), ↓reduceIte]
      cases le_total 0 y with
      | inl hy0 => simp [dec_true hy0, mulNonneg_zero_left, neg_zero]
      | inr hy0 =>
        cases Classical.em (0 ≤ y) with
        | inl hy' => simp [dec_true hy', mulNonneg_zero_left, neg_zero]
        | inr hny => simp [dec_false hny, mulNonneg_zero_left]; change -(0 : R) = -(-(0 : R)); rw [neg_zero, neg_zero]
    | inr hx_ne =>
      have hnx_n : ¬ (0 ≤ -x) := by
        intro h
        have h1 : x ≤ 0 := by have := neg_le_neg h; rwa [neg_neg, neg_zero] at this
        exact hx_ne (le_antisymm h1 hx0)
      simp only [dec_true hx0, dec_false hnx_n, ↓reduceIte]
      cases Classical.em (0 ≤ y) with
      | inl hy0 =>
        simp only [dec_true hy0, ↓reduceIte]
        change -(mulNonneg (-(-x)) y) = -(mulNonneg x y)
        rw [neg_neg]
      | inr hny =>
        simp only [dec_false hny, ↓reduceIte]
        change mulNonneg (-(-x)) (-y) = -(-(mulNonneg x (-y)))
        rw [neg_neg, neg_neg]
  | inr hx0 =>
    cases Classical.em (x = 0) with
    | inl hx_eq =>
      rw [hx_eq, neg_zero]
      simp only [dec_true (le_refl (0 : R)), ↓reduceIte]
      cases Classical.em (0 ≤ y) with
      | inl hy' => simp [dec_true hy', mulNonneg_zero_left, neg_zero]
      | inr hny => simp [dec_false hny, mulNonneg_zero_left]; change -(0 : R) = -(-(0 : R)); rw [neg_zero, neg_zero]
    | inr hx_ne =>
      have hnx0 : 0 ≤ -x := neg_nonneg_of_nonpos hx0
      have hx_n : ¬ (0 ≤ x) := fun h => hx_ne (le_antisymm hx0 h)
      simp only [dec_true hnx0, dec_false hx_n, ↓reduceIte]
      cases Classical.em (0 ≤ y) with
      | inl hy0 =>
        simp only [dec_true hy0, ↓reduceIte]
        change mulNonneg (-x) y = -(-(mulNonneg (-x) y))
        rw [neg_neg]
      | inr hny =>
        simp only [dec_false hny, ↓reduceIte]
        rfl

theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem zero_mul (x : R) : (0 : R) * x = 0 := by
  cases le_total 0 x with
  | inl hx => rw [mul_eq_mulNonneg (le_refl 0) hx, mulNonneg_zero_left]
  | inr hx =>
    have hnx : 0 ≤ -x := neg_nonneg_of_nonpos hx
    have := mul_eq_mulNonneg (le_refl 0) hnx
    rw [mul_neg, mulNonneg_zero_left] at this
    have := congrArg (fun z : R => -z) this
    rwa [neg_neg, neg_zero] at this

theorem mul_zero (x : R) : x * (0 : R) = 0 := by rw [mul_comm, zero_mul]

theorem one_mul (x : R) : (1 : R) * x = x := by
  cases le_total 0 x with
  | inl hx => rw [mul_eq_mulNonneg (le_of_lt zero_lt_one) hx, mulNonneg_one_left hx]
  | inr hx =>
    have hnx : 0 ≤ -x := neg_nonneg_of_nonpos hx
    have := mul_eq_mulNonneg (le_of_lt zero_lt_one) hnx
    rw [mul_neg, mulNonneg_one_left hnx] at this
    have := congrArg (fun z : R => -z) this
    rwa [neg_neg, neg_neg] at this

theorem mul_one (x : R) : x * (1 : R) = x := by rw [mul_comm, one_mul]

theorem mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [mul_eq_mulNonneg hx hy]; exact mulNonneg_nonneg x y

theorem mul_assoc (x y z : R) : x * y * z = x * (y * z) := by
  suffices ∀ a b c : R, 0 ≤ a → 0 ≤ b → 0 ≤ c → a * b * c = a * (b * c) by
    cases le_total 0 x with
    | inl hx =>
      cases le_total 0 y with
      | inl hy =>
        cases le_total 0 z with
        | inl hz => exact this x y z hx hy hz
        | inr hz =>
          have h := this x y (-z) hx hy (neg_nonneg_of_nonpos hz)
          simp only [mul_neg] at h
          have := congrArg (fun w : R => -w) h; rwa [neg_neg, neg_neg] at this
      | inr hy =>
        cases le_total 0 z with
        | inl hz =>
          have h := this x (-y) z hx (neg_nonneg_of_nonpos hy) hz
          simp only [mul_neg, neg_mul] at h
          have := congrArg (fun w : R => -w) h; rwa [neg_neg, neg_neg] at this
        | inr hz =>
          have h := this x (-y) (-z) hx (neg_nonneg_of_nonpos hy) (neg_nonneg_of_nonpos hz)
          simp only [mul_neg, neg_mul, neg_neg] at h; exact h
    | inr hx =>
      cases le_total 0 y with
      | inl hy =>
        cases le_total 0 z with
        | inl hz =>
          have h := this (-x) y z (neg_nonneg_of_nonpos hx) hy hz
          simp only [neg_mul] at h
          have := congrArg (fun w : R => -w) h; rwa [neg_neg, neg_neg] at this
        | inr hz =>
          have h := this (-x) y (-z) (neg_nonneg_of_nonpos hx) hy (neg_nonneg_of_nonpos hz)
          simp only [mul_neg, neg_mul, neg_neg] at h; exact h
      | inr hy =>
        cases le_total 0 z with
        | inl hz =>
          have h := this (-x) (-y) z (neg_nonneg_of_nonpos hx) (neg_nonneg_of_nonpos hy) hz
          simp only [mul_neg, neg_mul, neg_neg] at h; exact h
        | inr hz =>
          have h := this (-x) (-y) (-z) (neg_nonneg_of_nonpos hx) (neg_nonneg_of_nonpos hy) (neg_nonneg_of_nonpos hz)
          simp only [mul_neg, neg_mul, neg_neg] at h
          have := congrArg (fun w : R => -w) h; rwa [neg_neg, neg_neg] at this
  intro a b c ha hb hc
  rw [mul_eq_mulNonneg ha hb, mul_eq_mulNonneg hb hc,
      mul_eq_mulNonneg (mulNonneg_nonneg a b) hc,
      mul_eq_mulNonneg ha (mulNonneg_nonneg b c), mulNonneg_assoc]

private theorem mul_add_nonneg_left {x : R} (hx : 0 ≤ x) (y z : R) :
    x * (y + z) = x * y + x * z := by
  have hpos : ∀ a b : R, 0 ≤ a → 0 ≤ b → x * (a + b) = x * a + x * b := by
    intro a b ha hb
    have hab : 0 ≤ a + b := by have := add_le_add ha hb; rwa [add_zero] at this
    rw [mul_eq_mulNonneg hx hab, mul_eq_mulNonneg hx ha, mul_eq_mulNonneg hx hb,
        mulNonneg_add ha hb]
  cases le_total 0 y with
  | inl hy =>
    cases le_total 0 z with
    | inl hz => exact hpos y z hy hz
    | inr hz =>
      have hnz : 0 ≤ -z := neg_nonneg_of_nonpos hz
      cases le_total 0 (y + z) with
      | inl hyz =>
        have h := hpos (y + z) (-z) hyz hnz
        rw [add_assoc, add_neg_cancel, add_zero, mul_neg] at h
        have h2 := congrArg (fun w => w + x * z) h
        rw [add_assoc, add_comm (-(x * z)) (x * z), add_neg_cancel, add_zero] at h2
        exact h2.symm
      | inr hyz =>
        have hnyz : 0 ≤ -(y + z) := neg_nonneg_of_nonpos hyz
        have h := hpos (-(y + z)) y hnyz hy
        have hsum : -(y + z) + y = -z := by
          rw [neg_add, add_comm (-y) (-z), add_assoc, add_comm (-y) y, add_neg_cancel, add_zero]
        rw [hsum, mul_neg, mul_neg] at h
        have h2 := congrArg (fun w => -w + x * y) h
        rw [neg_neg, neg_add, neg_neg, add_assoc, add_comm (-(x * y)) (x * y), add_neg_cancel, add_zero, add_comm] at h2
        exact h2.symm
  | inr hy =>
    cases le_total 0 z with
    | inl hz =>
      have hny : 0 ≤ -y := neg_nonneg_of_nonpos hy
      cases le_total 0 (y + z) with
      | inl hyz =>
        have h := hpos (y + z) (-y) hyz hny
        rw [add_comm y z, add_assoc, add_neg_cancel, add_zero, mul_neg] at h
        have h2 := congrArg (fun w => w + x * y) h
        rw [add_assoc, add_comm (-(x * y)) (x * y), add_neg_cancel, add_zero, add_comm (x * z) (x * y), add_comm z y] at h2
        exact h2.symm
      | inr hyz =>
        have hnyz : 0 ≤ -(y + z) := neg_nonneg_of_nonpos hyz
        have h := hpos (-(y + z)) z hnyz hz
        have hsum : -(y + z) + z = -y := by
          rw [neg_add, add_assoc, add_comm (-z) z, add_neg_cancel, add_zero]
        rw [hsum, mul_neg, mul_neg] at h
        have h2 := congrArg (fun w => -w + x * z) h
        rw [neg_neg, neg_add, neg_neg, add_assoc, add_comm (-(x * z)) (x * z), add_neg_cancel, add_zero] at h2
        exact h2.symm
    | inr hz =>
      have h := hpos (-y) (-z) (neg_nonneg_of_nonpos hy) (neg_nonneg_of_nonpos hz)
      rw [← neg_add, mul_neg, mul_neg, mul_neg, ← neg_add] at h
      have := congrArg (fun w : R => -w) h; rwa [neg_neg, neg_neg] at this

theorem mul_add (x y z : R) : x * (y + z) = x * y + x * z := by
  cases le_total 0 x with
  | inl hx => exact mul_add_nonneg_left hx y z
  | inr hx =>
    have h := mul_add_nonneg_left (neg_nonneg_of_nonpos hx) y z
    simp only [neg_mul, ← neg_add] at h
    have := congrArg (fun w : R => -w) h; rwa [neg_neg, neg_neg] at this

theorem add_mul (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_sub (x y z : R) : x * (y - z) = x * y - x * z := by
  change x * (y + -z) = x * y + -(x * z); rw [mul_add, mul_neg]

theorem sub_mul (x y z : R) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem mul_le_mul_of_nonneg_left {x y z : R} (h : y ≤ z) (hx : 0 ≤ x) : x * y ≤ x * z := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hx (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {x y z : R} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

theorem mul_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  rw [mul_eq_mulNonneg (le_of_lt hx) (le_of_lt hy)]
  rcases hx with ⟨a, hna, hxa⟩
  rcases hy with ⟨b, hnb, hyb⟩
  have ha0 : (0 : Q) ≤ a := Q.le_of_not_lt hna
  have hb0 : (0 : Q) ≤ b := Q.le_of_not_lt hnb
  rcases x.no_max hxa with ⟨a', haa', hxa'⟩
  rcases y.no_max hyb with ⟨b', hbb', hyb'⟩
  have ha'p : (0 : Q) < a' := Q.lt_of_le_of_lt ha0 haa'
  have hb'p : (0 : Q) < b' := Q.lt_of_le_of_lt hb0 hbb'
  refine ⟨0, Q.not_lt_self 0, Or.inr ⟨a', b', ha'p.1, hb'p.1, hxa', hyb', Q.mul_pos ha'p hb'p⟩⟩

theorem mul_eq_zero {x y : R} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  cases Classical.em (x = 0) with
  | inl hx => exact Or.inl hx
  | inr hx =>
    cases Classical.em (y = 0) with
    | inl hy => exact Or.inr hy
    | inr hy =>
      exfalso
      have hpos : 0 < abs x * abs y := by
        have hx' : 0 < abs x := by
          cases le_total 0 x with
          | inl hge =>
            unfold abs; simp only [dec_true hge, ↓reduceIte]
            exact lt_iff_le_and_ne.mpr ⟨hge, fun e => hx e.symm⟩
          | inr hle =>
            have hlt : x < 0 := lt_iff_le_and_ne.mpr ⟨hle, hx⟩
            have hnge : ¬ (0 ≤ x) := not_lt_of_ge (le_refl 0) |> fun _ h0 => hx (le_antisymm hle h0)
            unfold abs; simp only [dec_false hnge, ↓reduceIte]
            exact neg_pos_of_neg hlt
        have hy' : 0 < abs y := by
          cases le_total 0 y with
          | inl hge =>
            unfold abs; simp only [dec_true hge, ↓reduceIte]
            exact lt_iff_le_and_ne.mpr ⟨hge, fun e => hy e.symm⟩
          | inr hle =>
            have hlt : y < 0 := lt_iff_le_and_ne.mpr ⟨hle, hy⟩
            have hnge : ¬ (0 ≤ y) := fun h0 => hy (le_antisymm hle h0)
            unfold abs; simp only [dec_false hnge, ↓reduceIte]
            exact neg_pos_of_neg hlt
        exact mul_pos hx' hy'
      have h0 : abs x * abs y = 0 := by
        cases Classical.em (0 ≤ x) with
        | inl hx0 =>
          cases Classical.em (0 ≤ y) with
          | inl hy0 => unfold abs; simp [dec_true hx0, dec_true hy0, h]
          | inr hy0 =>
            unfold abs; simp only [dec_true hx0, dec_false hy0, ↓reduceIte]
            change x * (-y) = 0; rw [mul_neg, h, neg_zero]
        | inr hx0 =>
          cases Classical.em (0 ≤ y) with
          | inl hy0 =>
            unfold abs; simp only [dec_false hx0, dec_true hy0, ↓reduceIte]
            change (-x) * y = 0; rw [neg_mul, h, neg_zero]
          | inr hy0 =>
            unfold abs; simp only [dec_false hx0, dec_false hy0, ↓reduceIte]
            change (-x) * (-y) = 0; rw [neg_mul, mul_neg, neg_neg, h]
      rw [h0] at hpos
      exact (lt_iff_le_and_ne.mp hpos).2 rfl

-- Absolute value laws
theorem abs_of_nonneg {x : R} (h : 0 ≤ x) : abs x = x := by
  unfold abs; simp [dec_true h]

theorem abs_of_nonpos {x : R} (h : x ≤ 0) : abs x = -x := by
  unfold abs
  cases Classical.em (0 ≤ x) with
  | inl ht =>
    simp only [dec_true ht, ↓reduceIte]
    have hx0 : x = 0 := le_antisymm h ht
    rw [hx0, neg_zero]
  | inr hf => simp [dec_false hf]; rfl

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  cases le_total 0 x with
  | inl h => rw [abs_of_nonneg h]; exact h
  | inr h => rw [abs_of_nonpos h]; exact neg_nonneg_of_nonpos h

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_neg (x : R) : abs (-x) = abs x := by
  cases le_total 0 x with
  | inl h =>
    have hnx : -x ≤ 0 := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [abs_of_nonneg h, abs_of_nonpos hnx, neg_neg]
  | inr h =>
    rw [abs_of_nonpos h, abs_of_nonneg (neg_nonneg_of_nonpos h)]

theorem le_abs_self (x : R) : x ≤ abs x := by
  cases le_total 0 x with
  | inl h => rw [abs_of_nonneg h]; exact le_refl x
  | inr h => rw [abs_of_nonpos h]; exact le_trans h (neg_nonneg_of_nonpos h)

theorem neg_le_abs_self (x : R) : -x ≤ abs x := by
  rw [← abs_neg]; exact le_abs_self (-x)

theorem abs_le {x y : R} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    cases le_total 0 x with
    | inl hx => rw [abs_of_nonneg hx]; exact h2
    | inr hx =>
      rw [abs_of_nonpos hx]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_lt {x y : R} : abs x < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs_self x) h⟩
    have := neg_lt_neg (lt_of_le_of_lt (neg_le_abs_self x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    cases le_total 0 x with
    | inl hx => rw [abs_of_nonneg hx]; exact h2
    | inr hx =>
      rw [abs_of_nonpos hx]
      have := neg_lt_neg h1; rwa [neg_neg] at this

theorem abs_eq_zero {x : R} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := le_abs_self x; rw [h] at h1
    have h2 := neg_le_abs_self x; rw [h] at h2
    have h3 := neg_le_neg h2; rw [neg_neg, neg_zero] at h3
    exact le_antisymm h1 h3
  · intro h; rw [h]; exact abs_zero

theorem abs_add_le (x y : R) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le.mpr
  refine ⟨?_, add_le_add (le_abs_self x) (le_abs_self y)⟩
  rw [neg_add]
  have hx : -abs x ≤ x := by have := neg_le_neg (neg_le_abs_self x); rwa [neg_neg] at this
  have hy : -abs y ≤ y := by have := neg_le_neg (neg_le_abs_self y); rwa [neg_neg] at this
  exact add_le_add hx hy

theorem abs_mul (x y : R) : abs (x * y) = abs x * abs y := by
  cases le_total 0 x with
  | inl hx =>
    cases le_total 0 y with
    | inl hy => rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
    | inr hy =>
      rw [abs_of_nonneg hx, abs_of_nonpos hy]
      have hxy : x * y ≤ 0 := by
        have := mul_nonneg hx (neg_nonneg_of_nonpos hy)
        rw [mul_neg] at this
        have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
      rw [abs_of_nonpos hxy, mul_neg]
  | inr hx =>
    cases le_total 0 y with
    | inl hy =>
      rw [abs_of_nonpos hx, abs_of_nonneg hy]
      have hxy : x * y ≤ 0 := by
        have := mul_nonneg (neg_nonneg_of_nonpos hx) hy
        rw [neg_mul] at this
        have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
      rw [abs_of_nonpos hxy, neg_mul]
    | inr hy =>
      rw [abs_of_nonpos hx, abs_of_nonpos hy]
      have hxy : 0 ≤ x * y := by
        have := mul_nonneg (neg_nonneg_of_nonpos hx) (neg_nonneg_of_nonpos hy)
        rwa [neg_mul, mul_neg, neg_neg] at this
      rw [abs_of_nonneg hxy, neg_mul, mul_neg, neg_neg]

-- Half and powers of 1/2
def half : R := ofQ (Q.mk 1 2 (by decide))

theorem half_pos : (0 : R) < half := (ofQ_lt_iff _ _).mpr Q.half_pos

theorem half_add_half : half + half = 1 := by
  unfold half
  rw [← ofQ_add]
  congr 1
  apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; decide

theorem half_mul_two : half * (2 : R) = 1 := by
  have h2 : (2 : R) = (1 : R) + 1 := by
    change ofQ (Q.ofNat 2) = ofQ (Q.ofNat 1) + ofQ (Q.ofNat 1)
    rw [← ofQ_add]; congr 1
  rw [h2, mul_add, mul_one, half_add_half]

noncomputable def halfPow : Nat → R
  | 0 => 1
  | n + 1 => half * halfPow n

theorem halfPow_pos (n : Nat) : 0 < halfPow n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos half_pos ih

theorem halfPow_nonneg (n : Nat) : 0 ≤ halfPow n := le_of_lt (halfPow_pos n)

theorem halfPow_add (m n : Nat) : halfPow (m + n) = halfPow m * halfPow n := by
  induction m with
  | zero => simp [halfPow, one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    change half * halfPow (k + n) = (half * halfPow k) * halfPow n
    rw [ih, mul_assoc]

theorem halfPow_succ_add_self (n : Nat) : halfPow (n + 1) + halfPow (n + 1) = halfPow n := by
  change half * halfPow n + half * halfPow n = halfPow n
  rw [← add_mul, half_add_half, one_mul]

theorem halfPow_le_of_le {m n : Nat} (h : m ≤ n) : halfPow n ≤ halfPow m := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
    refine le_trans ?_ ih
    have hsum := halfPow_succ_add_self k
    have hle : halfPow (k + 1) + 0 ≤ halfPow (k + 1) + halfPow (k + 1) :=
      add_le_add (le_refl _) (halfPow_nonneg _)
    rwa [add_zero, hsum] at hle

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat
  rw [← ofQ_add]
  congr 1
  apply Quotient.sound; change qEquiv _ _; unfold qEquiv Q.addPair; simp

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    change (0 : R) = (0 : R) * ofNat n
    rw [zero_mul]
  | succ k ih =>
    rw [Nat.succ_mul, ofNat_add, ofNat_add, ih, add_mul]
    change ofNat k * ofNat n + ofNat n = ofNat k * ofNat n + (1 : R) * ofNat n
    rw [one_mul]

theorem ofNat_le_of_le {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  apply (ofQ_le_iff _ _).mpr
  change (m : Int) * 1 ≤ (n : Int) * 1; omega

theorem ofNat_pow2_mul_halfPow (k : Nat) : ofNat (2 ^ k) * halfPow k = 1 := by
  induction k with
  | zero =>
    change (1 : R) * 1 = 1
    rw [one_mul]
  | succ m ih =>
    rw [Nat.pow_succ, ofNat_mul]
    change (ofNat (2 ^ m) * (2 : R)) * (half * halfPow m) = 1
    calc (ofNat (2 ^ m) * (2 : R)) * (half * halfPow m)
        = ofNat (2 ^ m) * ((half * (2 : R)) * halfPow m) := by
            rw [mul_assoc, ← mul_assoc (2 : R) half (halfPow m), mul_comm (2 : R) half]
      _ = ofNat (2 ^ m) * (1 * halfPow m) := by rw [half_mul_two]
      _ = ofNat (2 ^ m) * halfPow m := by rw [one_mul]
      _ = 1 := ih

theorem lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem exists_halfPow_lt {ε : R} (hε : 0 < ε) : ∃ n : Nat, halfPow n < ε := by
  rcases hε with ⟨q, hnq, hqε⟩
  have hq0 : (0 : Q) ≤ q := Q.le_of_not_lt hnq
  rcases ε.no_max hqε with ⟨r, hqr, hrε⟩
  have hrpos : (0 : Q) < r := Q.lt_of_le_of_lt hq0 hqr
  rcases Q.archimedean (Q.inv r) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hinv_lt : Q.inv r < Q.ofNat (2 ^ n) :=
    Q.lt_of_lt_of_le hn (by change (n : Int) * 1 ≤ ((2 ^ n : Nat) : Int) * 1; have := lt_pow2 n; omega)
  have h1 : (1 : Q) < Q.ofNat (2 ^ n) * r := by
    have := Q.mul_lt_mul_of_pos_right hinv_lt hrpos
    rwa [Q.mul_comm (Q.inv r) r, Q.mul_inv_cancel (fun h => hrpos.2 h.symm)] at this
  have h1R : (1 : R) < ofNat (2 ^ n) * ofQ r := by
    have h2p : (0 : Q) < Q.ofNat (2 ^ n) :=
      (Q.lt_iff_ltPair ⟨0, 1, by decide⟩ ⟨((2 ^ n : Nat) : Int), 1, by decide⟩).mpr (by
        unfold Q.ltPair; simp only; have := lt_pow2 n; omega)
    have hmulQ : ofNat (2 ^ n) * ofQ r = ofQ (Q.ofNat (2 ^ n) * r) := by
      rw [mul_eq_mulNonneg (ofNat_le_of_le (Nat.zero_le _)) (le_of_lt ((ofQ_lt_iff 0 r).mpr hrpos))]
      apply ext; intro s
      constructor
      · rintro (hs0 | ⟨a, b, ha0, hb0, ha, hb, hs⟩)
        · exact Q.lt_trans hs0 (Q.mul_pos h2p hrpos)
        · change a < Q.ofNat (2 ^ n) at ha
          change b < r at hb
          have h1' : a * b ≤ Q.ofNat (2 ^ n) * b := Q.mul_le_mul_of_nonneg_right ha.1 hb0
          have h2' : Q.ofNat (2 ^ n) * b < Q.ofNat (2 ^ n) * r := Q.mul_lt_mul_of_pos_left hb h2p
          exact Q.lt_trans hs (Q.lt_of_le_of_lt h1' h2')
      · intro hs
        cases Q.lt_or_ge s 0 with
        | inl hneg => exact Or.inl hneg
        | inr hnn =>
          rcases Q.dense hs with ⟨t, hst, ht⟩
          have htpos : (0 : Q) < t := Q.lt_of_le_of_lt hnn hst
          have hratio : t * Q.inv (Q.ofNat (2 ^ n)) < r := by
            have := Q.mul_lt_mul_of_pos_right ht (Q.inv_pos h2p)
            rwa [Q.mul_comm (Q.ofNat (2^n)) r, Q.mul_assoc, Q.mul_inv_cancel (fun h => h2p.2 h.symm), Q.mul_one] at this
          rcases Q.dense hratio with ⟨b, htb, hbr⟩
          have hbpos : (0 : Q) < b := Q.lt_of_lt_of_le (Q.mul_pos htpos (Q.inv_pos h2p)) htb.1
          have ha_lt : s * Q.inv b < Q.ofNat (2 ^ n) := by
            have hsb : s * Q.inv b < t * Q.inv b := Q.mul_lt_mul_of_pos_right hst (Q.inv_pos hbpos)
            have htb2 : t < b * Q.ofNat (2 ^ n) := by
              have := Q.mul_lt_mul_of_pos_right htb h2p
              rwa [Q.mul_assoc, Q.mul_comm (Q.inv _) _, Q.mul_inv_cancel (fun h => h2p.2 h.symm), Q.mul_one] at this
            have htb3 : t * Q.inv b < Q.ofNat (2 ^ n) := by
              have := Q.mul_lt_mul_of_pos_right htb2 (Q.inv_pos hbpos)
              rwa [Q.mul_comm b _, Q.mul_assoc, Q.mul_inv_cancel (fun h => hbpos.2 h.symm), Q.mul_one] at this
            exact Q.lt_trans hsb htb3
          rcases Q.dense ha_lt with ⟨a, hsa, ha2⟩
          have ha0 : (0 : Q) ≤ a := Q.le_trans (Q.mul_nonneg hnn (Q.inv_pos hbpos).1) hsa.1
          refine Or.inr ⟨a, b, ha0, hbpos.1, ha2, hbr, ?_⟩
          have := Q.mul_lt_mul_of_pos_right hsa hbpos
          rwa [Q.mul_assoc, Q.mul_comm (Q.inv b) b, Q.mul_inv_cancel (fun h => hbpos.2 h.symm), Q.mul_one] at this
    rw [hmulQ]
    exact (ofQ_lt_iff _ _).mpr h1
  have hr_le : ofQ r ≤ ε := fun q hq => ε.down hq hrε
  have h1R' : (1 : R) < ofNat (2 ^ n) * ε :=
    lt_of_lt_of_le h1R (mul_le_mul_of_nonneg_left hr_le (ofNat_le_of_le (Nat.zero_le _)))
  have hfinal : halfPow n * (1 : R) < halfPow n * (ofNat (2 ^ n) * ε) := by
    have hdiff : (0 : R) < halfPow n * (ofNat (2 ^ n) * ε - 1) :=
      mul_pos (halfPow_pos n) (sub_pos.mpr h1R')
    rw [mul_sub] at hdiff
    exact sub_pos.mp hdiff
  rw [mul_one, ← mul_assoc, mul_comm (halfPow n) (ofNat (2 ^ n)), ofNat_pow2_mul_halfPow, one_mul] at hfinal
  exact hfinal

/-- Every Cauchy sequence in `R` converges to a limit in `R`. -/
theorem cauchy_complete (s : Nat → R)
    (hc : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (s m - s n) < ε) :
    ∃ L : R, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (s n - L) < ε := by
  -- Step 1: Bound the sequence
  rcases hc 1 zero_lt_one with ⟨N0, hN0⟩
  have hfin_bdd : ∀ k : Nat, ∃ B : R, 0 ≤ B ∧ ∀ i : Nat, i ≤ k → abs (s i) ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨abs (s 0), abs_nonneg _, fun i hi => by
        have hi0 : i = 0 := Nat.le_zero.mp hi; rw [hi0]; exact le_refl _⟩
    | succ m ih =>
      rcases ih with ⟨B, hB0, hB⟩
      refine ⟨B + abs (s (m + 1)), by have := add_le_add hB0 (abs_nonneg (s (m + 1))); rwa [add_zero] at this, ?_⟩
      intro i hi
      cases Nat.eq_or_lt_of_le hi with
      | inl heq =>
        rw [heq]
        have := add_le_add hB0 (le_refl (abs (s (m + 1)))); rwa [zero_add] at this
      | inr hlt =>
        have := add_le_add (hB i (by omega)) (abs_nonneg (s (m + 1))); rwa [add_zero] at this
  rcases hfin_bdd N0 with ⟨B0, hB0_nn, hB0⟩
  let M : R := B0 + abs (s N0) + 1
  have hM_bound : ∀ n : Nat, -M ≤ s n ∧ s n ≤ M := by
    intro n
    apply abs_le.mp
    cases Nat.le_total n N0 with
    | inl hle =>
      have h1 := hB0 n hle
      have h2 : B0 ≤ B0 + abs (s N0) := by
        have := add_le_add (le_refl B0) (abs_nonneg (s N0)); rwa [add_zero] at this
      have h3 : B0 + abs (s N0) ≤ M := by
        have := add_le_add (le_refl (B0 + abs (s N0))) (le_of_lt zero_lt_one); rwa [add_zero] at this
      exact le_trans h1 (le_trans h2 h3)
    | inr hge =>
      have hdiff : abs (s n - s N0) < 1 := hN0 n N0 hge (Nat.le_refl N0)
      have htri : abs (s n) ≤ abs (s N0) + abs (s n - s N0) := by
        have heq : s n = s N0 + (s n - s N0) := by
          change s n = s N0 + (s n + -(s N0))
          rw [add_comm (s n) (-(s N0)), ← add_assoc, add_neg_cancel, zero_add]
        conv => lhs; rw [heq]
        exact abs_add_le _ _
      have h1 : abs (s n) ≤ abs (s N0) + 1 :=
        le_trans htri (add_le_add (le_refl _) (le_of_lt hdiff))
      have h2 : abs (s N0) + 1 ≤ B0 + abs (s N0) + 1 := by
        apply add_le_add _ (le_refl 1)
        have := add_le_add hB0_nn (le_refl (abs (s N0))); rwa [zero_add] at this
      exact le_trans h1 h2
  -- Step 2: limsup via sInf of tail suprema
  let u : Nat → R := fun N =>
    sSup (fun x => ∃ n, N ≤ n ∧ x = s n)
      ⟨s N, N, Nat.le_refl N, rfl⟩
      ⟨M, fun _ ⟨n, _, hx⟩ => hx ▸ (hM_bound n).2⟩
  have hu_ge : ∀ N : Nat, -M ≤ u N := fun N =>
    le_trans (hM_bound N).1 (le_sSup ⟨N, Nat.le_refl N, rfl⟩)
  let L : R := sInf (fun y => ∃ N, y = u N) ⟨u 0, 0, rfl⟩ ⟨-M, fun _ ⟨N, hy⟩ => hy ▸ hu_ge N⟩
  refine ⟨L, ?_⟩
  intro ε hε
  have hε2 : 0 < half * ε := mul_pos half_pos hε
  rcases hc (half * ε) hε2 with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m hm
  -- Show s m - half*ε ≤ L ≤ s m + half*ε
  have hL_le : L ≤ s m + half * ε := by
    have h1 : L ≤ u N := sInf_le ⟨N, rfl⟩
    have h2 : u N ≤ s m + half * ε := by
      apply sSup_le
      rintro x ⟨n, hn, rfl⟩
      have hdiff := hN n m hn hm
      have hle := (abs_lt.mp hdiff).2
      have := add_le_add_right (le_of_lt hle) (s m)
      change s n + -(s m) + s m ≤ half * ε + s m at this
      rw [add_assoc, add_comm (-(s m)) (s m), add_neg_cancel, add_zero, add_comm] at this
      exact this
    exact le_trans h1 h2
  have hL_ge : s m - half * ε ≤ L := by
    apply le_sInf
    rintro y ⟨K, rfl⟩
    let k := max K N
    have hkK : K ≤ k := Nat.le_max_left K N
    have hkN : N ≤ k := Nat.le_max_right K N
    have hsk_le : s k ≤ u K := le_sSup ⟨k, hkK, rfl⟩
    have hdiff := hN m k hm hkN
    have hle := (abs_lt.mp hdiff).2
    have h1 : s m - half * ε ≤ s k := by
      have h2 := add_le_add_right (le_of_lt hle) (s k)
      change s m + -(s k) + s k ≤ half * ε + s k at h2
      rw [add_assoc, add_comm (-(s k)) (s k), add_neg_cancel, add_zero] at h2
      have h3 := add_le_add_right h2 (-(half * ε))
      change s m + -(half * ε) ≤ half * ε + s k + -(half * ε) at h3
      rw [add_comm (half * ε) (s k), add_assoc, add_neg_cancel, add_zero] at h3
      exact h3
    exact le_trans h1 hsk_le
  have hhalf_lt : half * ε < ε := by
    have hsum : half * ε + half * ε = ε := by rw [← add_mul, half_add_half, one_mul]
    have h1 := add_lt_add_right hε2 (half * ε)
    rwa [zero_add, hsum] at h1
  apply abs_lt.mpr
  constructor
  · have h1 : -(half * ε) ≤ s m - L := by
      have := add_le_add_right hL_le (-L)
      rw [add_neg_cancel] at this
      have h2 := add_le_add_right this (-(half * ε))
      rw [zero_add] at h2
      have heq : s m + half * ε + -L + -(half * ε) = s m + -L := by
        rw [add_comm (s m + half * ε) (-L), add_assoc (-L) (s m + half * ε) (-(half * ε)),
            add_assoc (s m) (half * ε) (-(half * ε)), add_neg_cancel, add_zero, add_comm]
      rwa [heq] at h2
    exact lt_of_lt_of_le (neg_lt_neg hhalf_lt) h1
  · have h1 : s m - L ≤ half * ε := by
      have := add_le_add_right hL_ge (-L + half * ε)
      have eL : s m - half * ε + (-L + half * ε) = s m - L := by
        change s m + -(half * ε) + (-L + half * ε) = s m + -L
        rw [add_comm (-L) (half * ε), ← add_assoc, add_assoc (s m) (-(half * ε)) (half * ε),
            add_comm (-(half * ε)) (half * ε), add_neg_cancel, add_zero]
      have eR : L + (-L + half * ε) = half * ε := by
        rw [← add_assoc, add_neg_cancel, zero_add]
      rwa [eL, eR] at this
    exact lt_of_le_of_lt h1 hhalf_lt

end R

/-! ## Section 3: Banach Spaces, `c_0(ℕ)`, Vector Measures, and Problem 2.23 Definitions -/

/-- A real Banach space (complete normed vector space over `R`). -/
structure BanachSpace (X : Type) where
  zero : X
  add : X → X → X
  neg : X → X
  smul : R → X → X
  norm : X → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  norm_nonneg : ∀ x, (0 : R) ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ a x, norm (smul a x) = R.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  complete : ∀ s : Nat → X,
    (∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (add (s m) (neg (s n))) < ε) →
    ∃ L : X, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (add (s n) (neg L)) < ε

/-- The Banach space `c_0(ℕ)` of real sequences converging to `0`. -/
structure C0 where
  val : Nat → R
  tendsto_zero : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (val n) < ε

namespace C0

theorem ext {x y : C0} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; funext n; exact h n

def zero : C0 where
  val _ := 0
  tendsto_zero ε hε := ⟨0, fun _ _ => by rw [R.abs_zero]; exact hε⟩

def add (x y : C0) : C0 where
  val n := x.val n + y.val n
  tendsto_zero ε hε := by
    have hε2 : 0 < R.half * ε := R.mul_pos R.half_pos hε
    rcases x.tendsto_zero (R.half * ε) hε2 with ⟨Nx, hNx⟩
    rcases y.tendsto_zero (R.half * ε) hε2 with ⟨Ny, hNy⟩
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    have hx := hNx n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hy := hNy n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsum : R.half * ε + R.half * ε = ε := by rw [← R.add_mul, R.half_add_half, R.one_mul]
    rw [← hsum]
    exact R.lt_of_le_of_lt (R.abs_add_le _ _) (R.add_lt_add hx hy)

def neg (x : C0) : C0 where
  val n := -(x.val n)
  tendsto_zero ε hε := by
    rcases x.tendsto_zero ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => by rw [R.abs_neg]; exact hN n hn⟩

noncomputable def smul (a : R) (x : C0) : C0 where
  val n := a * x.val n
  tendsto_zero ε hε := by
    rcases R.exists_halfPow_lt hε with ⟨k, hk⟩
    -- Choose m so |a| < 2^m; actually pick M = R.abs a + 1 > 0
    -- Even simpler: find N0 such that 1 ≤ 2^N0 and R.abs a < 2^N0
    rcases (R.abs a).bounded with ⟨q0, hnq0⟩
    rcases Q.archimedean q0 with ⟨m, hm⟩
    have ha_lt : R.abs a ≤ R.ofNat (2 ^ m) := by
      intro q hq
      have hqq0 : q < q0 := by
        cases Q.lt_or_ge q q0 with
        | inl h => exact h
        | inr h =>
          cases Q.lt_or_ge q0 q with
          | inl h' => exact absurd ((R.abs a).down h' hq) hnq0
          | inr h' => rw [Q.le_antisymm h h'] at hnq0; exact absurd hq hnq0
      have hq_lt_m := Q.lt_trans hqq0 hm
      have hm_le : Q.ofNat m ≤ Q.ofNat (2 ^ m) := by
        change (m : Int) * 1 ≤ ((2 ^ m : Nat) : Int) * 1; have := R.lt_pow2 m; omega
      exact Q.lt_of_lt_of_le hq_lt_m hm_le
    rcases x.tendsto_zero (R.halfPow (k + m)) (R.halfPow_pos _) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [R.abs_mul]
    have h1 : R.abs a * R.abs (x.val n) ≤ R.ofNat (2 ^ m) * R.halfPow (k + m) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right ha_lt (R.abs_nonneg _))
        (R.mul_le_mul_of_nonneg_left (R.le_of_lt (hN n hn)) (R.ofNat_le_of_le (Nat.zero_le _)))
    have h2 : R.ofNat (2 ^ m) * R.halfPow (k + m) = R.halfPow k := by
      rw [Nat.add_comm, R.halfPow_add, ← R.mul_assoc, R.ofNat_pow2_mul_halfPow, R.one_mul]
    rw [h2] at h1
    exact R.lt_of_le_of_lt h1 hk

private theorem bounded_coords (x : C0) : ∃ M : R, ∀ n : Nat, R.abs (x.val n) ≤ M := by
  rcases x.tendsto_zero 1 R.zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ k : Nat, ∃ B : R, 0 ≤ B ∧ ∀ i : Nat, i ≤ k → R.abs (x.val i) ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨R.abs (x.val 0), R.abs_nonneg _, fun i hi => by
        have hi0 : i = 0 := Nat.le_zero.mp hi; rw [hi0]; exact R.le_refl _⟩
    | succ m ih =>
      rcases ih with ⟨B, hB0, hB⟩
      refine ⟨B + R.abs (x.val (m + 1)),
        by have := R.add_le_add hB0 (R.abs_nonneg (x.val (m + 1))); rwa [R.add_zero] at this, ?_⟩
      intro i hi
      cases Nat.eq_or_lt_of_le hi with
      | inl heq =>
        rw [heq]
        have := R.add_le_add hB0 (R.le_refl (R.abs (x.val (m + 1)))); rwa [R.zero_add] at this
      | inr hlt =>
        have := R.add_le_add (hB i (by omega)) (R.abs_nonneg (x.val (m + 1))); rwa [R.add_zero] at this
  rcases hfin N with ⟨B, hB0, hB⟩
  refine ⟨B + 1, fun n => ?_⟩
  cases Nat.le_total n N with
  | inl hle =>
    have := R.add_le_add (hB n hle) (R.le_of_lt R.zero_lt_one); rwa [R.add_zero] at this
  | inr hge =>
    have := R.add_le_add hB0 (R.le_of_lt (hN n hge)); rwa [R.zero_add] at this

/-- Sup norm on `c_0(ℕ)`. -/
def norm (x : C0) : R :=
  R.sInf (fun M => ∀ n, R.abs (x.val n) ≤ M) (bounded_coords x)
    ⟨0, fun M hM => R.le_trans (R.abs_nonneg (x.val 0)) (hM 0)⟩

theorem abs_coord_le_norm (x : C0) (n : Nat) : R.abs (x.val n) ≤ norm x :=
  R.le_sInf (fun _ hM => hM n)

theorem norm_le_of_forall {x : C0} {M : R} (h : ∀ n, R.abs (x.val n) ≤ M) : norm x ≤ M :=
  R.sInf_le h

theorem norm_nonneg (x : C0) : (0 : R) ≤ norm x :=
  R.le_trans (R.abs_nonneg (x.val 0)) (abs_coord_le_norm x 0)

theorem norm_eq_zero (x : C0) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h
    apply ext; intro n
    have h1 := abs_coord_le_norm x n; rw [h] at h1
    exact R.abs_eq_zero.mp (R.le_antisymm h1 (R.abs_nonneg _))
  · intro h; rw [h]
    apply R.le_antisymm _ (norm_nonneg zero)
    apply norm_le_of_forall; intro n; rw [show zero.val n = 0 from rfl, R.abs_zero]; exact R.le_refl 0

theorem norm_smul (a : R) (x : C0) : norm (smul a x) = R.abs a * norm x := by
  apply R.le_antisymm
  · apply norm_le_of_forall; intro n
    change R.abs (a * x.val n) ≤ R.abs a * norm x
    rw [R.abs_mul]
    exact R.mul_le_mul_of_nonneg_left (abs_coord_le_norm x n) (R.abs_nonneg a)
  · cases Classical.em (a = 0) with
    | inl ha0 => rw [ha0, R.abs_zero, R.zero_mul]; exact norm_nonneg _
    | inr hane =>
      -- Show for any ε > 0, R.abs a * norm x ≤ norm (smul a x) + ε (wait: even simpler!
      -- Show norm x ≤ M whenever ∀ n, |a| * |x n| ≤ |a| * M!
      -- Use R.le_of_not_lt: suppose norm (smul a x) < R.abs a * norm x!
      apply R.le_of_not_lt
      intro hlt
      have ha_pos : 0 < R.abs a :=
        R.lt_iff_le_and_ne.mpr ⟨R.abs_nonneg a, fun h => hane (R.abs_eq_zero.mp h.symm)⟩
      -- Pick a rational r > 0 with norm (smul a x) < r * R.abs a < R.abs a * norm x?
      -- Even simpler: pick M < norm x with |a| * M ≥ norm (smul a x)!
      -- Wait: since norm (smul a x) < |a| * norm x, by sInf of norm x, there exists n with
      -- Wait: if ∀ n, |x n| ≤ M then norm x ≤ M. So we just need:
      -- ∃ M, M < norm x ∧ R.abs a * M ≥ norm (smul a x)? Actually:
      -- Let d = R.abs a * norm x - norm (smul a x) > 0.
      -- Pick k with R.abs a * halfPow k < d.
      -- Since norm x - halfPow k < norm x, by norm_le_of_forall there exists n with
      -- norm x - halfPow k < R.abs (x.val n)!
      -- Then R.abs a * (norm x - halfPow k) ≤ R.abs a * R.abs (x.val n) = R.abs (a * x.val n) ≤ norm (smul a x)!
      -- Contradiction with R.abs a * halfPow k < d!!
      have hd : 0 < R.abs a * norm x - norm (smul a x) := R.sub_pos.mpr hlt
      rcases (R.abs a).bounded with ⟨q0, hnq0⟩
      rcases Q.archimedean q0 with ⟨m, hm⟩
      have ha_le : R.abs a ≤ R.ofNat (2 ^ m) := by
        intro q hq
        have hqq0 : q < q0 := by
          cases Q.lt_or_ge q q0 with
          | inl h => exact h
          | inr h =>
            cases Q.lt_or_ge q0 q with
            | inl h' => exact absurd ((R.abs a).down h' hq) hnq0
            | inr h' => rw [Q.le_antisymm h h'] at hnq0; exact absurd hq hnq0
        exact Q.lt_of_lt_of_le (Q.lt_trans hqq0 hm) (by
          change (m : Int) * 1 ≤ ((2 ^ m : Nat) : Int) * 1; have := R.lt_pow2 m; omega)
      rcases R.exists_halfPow_lt hd with ⟨k, hk⟩
      have hstep : R.abs a * R.halfPow (k + m) < R.abs a * norm x - norm (smul a x) := by
        have h1 : R.abs a * R.halfPow (k + m) ≤ R.ofNat (2 ^ m) * R.halfPow (k + m) :=
          R.mul_le_mul_of_nonneg_right ha_le (R.halfPow_nonneg _)
        have h2 : R.ofNat (2 ^ m) * R.halfPow (k + m) = R.halfPow k := by
          rw [Nat.add_comm, R.halfPow_add, ← R.mul_assoc, R.ofNat_pow2_mul_halfPow, R.one_mul]
        rw [h2] at h1
        exact R.lt_of_le_of_lt h1 hk
      -- There exists n with norm x - halfPow (k + m) < R.abs (x.val n)
      have hex : ∃ n, norm x - R.halfPow (k + m) < R.abs (x.val n) := by
        cases Classical.em (∃ n, norm x - R.halfPow (k + m) < R.abs (x.val n)) with
        | inl e => exact e
        | inr hno =>
          exfalso
          have hall : ∀ n, R.abs (x.val n) ≤ norm x - R.halfPow (k + m) := fun n =>
            R.le_of_not_lt (fun h => hno ⟨n, h⟩)
          have hle := norm_le_of_forall hall
          have hlt2 : norm x - R.halfPow (k + m) < norm x := by
            have := R.add_lt_add_right (R.neg_lt_neg (R.halfPow_pos (k + m))) (norm x)
            rw [R.neg_zero, R.zero_add, R.add_comm] at this; exact this
          exact R.not_lt_of_ge hle hlt2
      rcases hex with ⟨n, hn⟩
      have h1 : R.abs a * (norm x - R.halfPow (k + m)) ≤ R.abs a * R.abs (x.val n) :=
        R.mul_le_mul_of_nonneg_left (R.le_of_lt hn) (R.abs_nonneg a)
      have h2 : R.abs a * R.abs (x.val n) ≤ norm (smul a x) := by
        rw [← R.abs_mul]; exact abs_coord_le_norm (smul a x) n
      have h3 : R.abs a * norm x - R.abs a * R.halfPow (k + m) ≤ norm (smul a x) := by
        rw [← R.mul_sub]; exact R.le_trans h1 h2
      have h4 : R.abs a * norm x - norm (smul a x) ≤ R.abs a * R.halfPow (k + m) := by
        have := R.add_le_add_right h3 (R.abs a * R.halfPow (k + m) - norm (smul a x))
        have eL : R.abs a * norm x - R.abs a * R.halfPow (k + m) +
                  (R.abs a * R.halfPow (k + m) - norm (smul a x)) =
                  R.abs a * norm x - norm (smul a x) := by
          change R.abs a * norm x + -(R.abs a * R.halfPow (k + m)) +
                 (R.abs a * R.halfPow (k + m) + -(norm (smul a x))) =
                 R.abs a * norm x + -(norm (smul a x))
          rw [R.add_assoc, ← R.add_assoc (-(R.abs a * R.halfPow (k + m))),
              R.add_comm (-(R.abs a * R.halfPow (k + m))), R.add_neg_cancel, R.zero_add]
        have eR : norm (smul a x) + (R.abs a * R.halfPow (k + m) - norm (smul a x)) =
                  R.abs a * R.halfPow (k + m) := by
          change norm (smul a x) + (R.abs a * R.halfPow (k + m) + -(norm (smul a x))) = _
          rw [R.add_comm (R.abs a * R.halfPow (k + m)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [eL, eR] at this
      exact R.not_lt_of_ge h4 hstep

theorem norm_add_le (x y : C0) : norm (add x y) ≤ norm x + norm y := by
  apply norm_le_of_forall; intro n
  exact R.le_trans (R.abs_add_le (x.val n) (y.val n))
    (R.add_le_add (abs_coord_le_norm x n) (abs_coord_le_norm y n))

theorem complete (s : Nat → C0)
    (hc : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (add (s m) (neg (s n))) < ε) :
    ∃ L : C0, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (add (s n) (neg L)) < ε := by
  -- Each coordinate k is Cauchy in R
  have hcoord_lim : ∀ k : Nat, ∃ lk : R, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      R.abs ((s n).val k - lk) < ε := fun k => by
    apply R.cauchy_complete (fun n => (s n).val k)
    intro ε hε
    rcases hc ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    exact R.lt_of_le_of_lt (abs_coord_le_norm (add (s m) (neg (s n))) k) (hN m n hm hn)
  let Lval : Nat → R := fun k => Classical.choose (hcoord_lim k)
  have hLval : ∀ k ε, 0 < ε → ∃ N, ∀ n, N ≤ n → R.abs ((s n).val k - Lval k) < ε :=
    fun k => Classical.choose_spec (hcoord_lim k)
  -- Uniform convergence bound: if ∀ m n ≥ N, ‖s m - s n‖ < δ, then ∀ m ≥ N, ∀ k, |(s m) k - Lval k| ≤ δ
  have hunif : ∀ (δ : R) (N : Nat), (∀ m n, N ≤ m → N ≤ n → norm (add (s m) (neg (s n))) < δ) →
      ∀ m, N ≤ m → ∀ k, R.abs ((s m).val k - Lval k) ≤ δ := by
    intro δ N hN m hm k
    apply R.le_of_not_lt; intro hgt
    let η := R.abs ((s m).val k - Lval k) - δ
    have hη : 0 < η := R.sub_pos.mpr hgt
    rcases hLval k η hη with ⟨N1, hN1⟩
    let n := max N N1
    have h1 : R.abs ((s m).val k - (s n).val k) < δ :=
      R.lt_of_le_of_lt (abs_coord_le_norm (add (s m) (neg (s n))) k)
        (hN m n hm (Nat.le_max_left _ _))
    have h2 : R.abs ((s n).val k - Lval k) < η := hN1 n (Nat.le_max_right _ _)
    have htri : R.abs ((s m).val k - Lval k) ≤
        R.abs ((s m).val k - (s n).val k) + R.abs ((s n).val k - Lval k) := by
      have heq : (s m).val k - Lval k = ((s m).val k - (s n).val k) + ((s n).val k - Lval k) := by
        change (s m).val k + -(Lval k) = ((s m).val k + -((s n).val k)) + ((s n).val k + -(Lval k))
        rw [R.add_assoc, ← R.add_assoc (-((s n).val k)), R.add_comm (-((s n).val k)), R.add_neg_cancel, R.zero_add]
      conv => lhs; rw [heq]
      exact R.abs_add_le _ _
    have hsum : δ + η = R.abs ((s m).val k - Lval k) := by
      change δ + (R.abs ((s m).val k - Lval k) + -δ) = _
      rw [R.add_comm (R.abs _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hlt := R.add_lt_add h1 h2
    rw [hsum] at hlt
    exact R.not_lt_of_ge htri hlt
  -- Lval tends to 0
  let L : C0 := {
    val := Lval
    tendsto_zero := fun ε hε => by
      have hε2 : 0 < R.half * ε := R.mul_pos R.half_pos hε
      rcases hc (R.half * ε) hε2 with ⟨N, hN⟩
      rcases (s N).tendsto_zero (R.half * ε) hε2 with ⟨K, hK⟩
      refine ⟨K, fun k hk => ?_⟩
      have h1 : R.abs ((s N).val k - Lval k) ≤ R.half * ε := hunif _ N hN N (Nat.le_refl N) k
      have h2 : R.abs ((s N).val k) < R.half * ε := hK k hk
      have htri : R.abs (Lval k) ≤ R.abs ((s N).val k) + R.abs ((s N).val k - Lval k) := by
        have heq : Lval k = (s N).val k + -((s N).val k - Lval k) := by
          change Lval k = (s N).val k + -((s N).val k + -(Lval k))
          rw [R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        conv => lhs; rw [heq]
        have := R.abs_add_le ((s N).val k) (-((s N).val k - Lval k))
        rwa [R.abs_neg] at this
      have hsum : R.half * ε + R.half * ε = ε := by rw [← R.add_mul, R.half_add_half, R.one_mul]
      rw [← hsum]
      exact R.lt_of_le_of_lt htri (R.add_lt_add_of_lt_of_le h2 h1)
  }
  refine ⟨L, fun ε hε => ?_⟩
  have hε2 : 0 < R.half * ε := R.mul_pos R.half_pos hε
  rcases hc (R.half * ε) hε2 with ⟨N, hN⟩
  refine ⟨N, fun m hm => ?_⟩
  have hle : norm (add (s m) (neg L)) ≤ R.half * ε :=
    norm_le_of_forall (hunif (R.half * ε) N hN m hm)
  have hhalf_lt : R.half * ε < ε := by
    have hsum : R.half * ε + R.half * ε = ε := by rw [← R.add_mul, R.half_add_half, R.one_mul]
    have := R.add_lt_add_right hε2 (R.half * ε)
    rwa [R.zero_add, hsum] at this
  exact R.lt_of_le_of_lt hle hhalf_lt

/-- `c_0(ℕ)` is a real Banach space. -/
noncomputable def banachSpace : BanachSpace C0 where
  zero := zero
  add := add
  neg := neg
  smul := smul
  norm := norm
  add_comm x y := ext (fun n => R.add_comm _ _)
  add_assoc x y z := ext (fun n => R.add_assoc _ _ _)
  zero_add x := ext (fun n => R.zero_add _)
  add_neg_cancel x := ext (fun n => R.add_neg_cancel _)
  one_smul x := ext (fun n => R.one_mul _)
  mul_smul a b x := ext (fun n => R.mul_assoc _ _ _)
  smul_add a x y := ext (fun n => R.mul_add _ _ _)
  add_smul a b x := ext (fun n => R.add_mul _ _ _)
  norm_nonneg := norm_nonneg
  norm_eq_zero := norm_eq_zero
  norm_smul := norm_smul
  norm_add_le := norm_add_le
  complete := complete

end C0

/-! ### Exact Definitions of Problem 2.23 (Sofi, Filomat 26:5, 2012, p. 1043) -/

/-- A σ-algebra of subsets of a set `Ω`. -/
structure SigmaAlgebra (Ω : Type) where
  Meas : (Ω → Prop) → Prop
  meas_empty : Meas (fun _ => False)
  meas_compl : ∀ A, Meas A → Meas (fun ω => ¬ A ω)
  meas_iUnion : ∀ A : Nat → (Ω → Prop), (∀ n, Meas (A n)) → Meas (fun ω => ∃ n, A n ω)

/-- Finite sum of vectors in a Banach space. -/
def vecSum {X : Type} (B : BanachSpace X) (f : Nat → X) : Nat → X
  | 0 => B.zero
  | n + 1 => B.add (vecSum B f n) (f n)

/-- Pairwise disjointness of a sequence of subsets of `Ω`. -/
def PairwiseDisjoint {Ω : Type} (A : Nat → (Ω → Prop)) : Prop :=
  ∀ m n ω, m ≠ n → A m ω → ¬ A n ω

/-- A countably additive `X`-valued vector measure on `(Ω, S)`. -/
structure VectorMeasure {Ω X : Type} (S : SigmaAlgebra Ω) (B : BanachSpace X) where
  val : (Ω → Prop) → X
  val_empty : val (fun _ => False) = B.zero
  countably_additive : ∀ A : Nat → (Ω → Prop),
    (∀ n, S.Meas (A n)) → PairwiseDisjoint A →
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      B.norm (B.add (val (fun ω => ∃ k, A k ω)) (B.neg (vecSum B (fun k => val (A k)) n))) < ε

/-- Nonatomicity of a vector measure `μ`: every set of nonzero measure splits into two
    measurable subsets of nonzero measure. -/
def IsNonatomic {Ω X : Type} {S : SigmaAlgebra Ω} {B : BanachSpace X}
    (μ : VectorMeasure S B) : Prop :=
  ∀ A, S.Meas A → μ.val A ≠ B.zero →
    ∃ C, S.Meas C ∧ (∀ ω, C ω → A ω) ∧ μ.val C ≠ B.zero ∧ μ.val (fun ω => A ω ∧ ¬ C ω) ≠ B.zero

/-- Norm closure of a subset `A` of a Banach space `X`. -/
def InClosure {X : Type} (B : BanachSpace X) (A : X → Prop) (x : X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ y, A y ∧ B.norm (B.add x (B.neg y)) < ε

/-- Convexity of a subset `A` of a Banach space `X`. -/
def IsConvex {X : Type} (B : BanachSpace X) (A : X → Prop) : Prop :=
  ∀ x y, A x → A y → ∀ t : R, 0 ≤ t → t ≤ 1 →
    A (B.add (B.smul t x) (B.smul (1 - t) y))

/-- The range `rg(μ) = { μ(E) : E ∈ S }` of a vector measure `μ`. -/
def Range {Ω X : Type} {S : SigmaAlgebra Ω} {B : BanachSpace X}
    (μ : VectorMeasure S B) (x : X) : Prop :=
  ∃ E, S.Meas E ∧ μ.val E = x

/-- A Liapunov measure (Sofi 2012, Problem 2.23): a countably additive nonatomic vector
    measure whose range has convex norm closure. -/
def IsLiapunovMeasure {Ω X : Type} {S : SigmaAlgebra Ω} {B : BanachSpace X}
    (μ : VectorMeasure S B) : Prop :=
  IsNonatomic μ ∧ IsConvex B (InClosure B (Range μ))

/-- The subrange `R_μ^p = { x ∈ X : x ∈ rg_Y(μ), Y ∈ S, p = μ(Y) }` of `μ` relative to `p`
    (Sofi 2012, Problem 2.23), where `rg_Y(μ) = { μ(E) : E ⊂ Y, E ∈ S }`. -/
def Subrange {Ω X : Type} {S : SigmaAlgebra Ω} {B : BanachSpace X}
    (μ : VectorMeasure S B) (p : X) (x : X) : Prop :=
  ∃ Y, S.Meas Y ∧ μ.val Y = p ∧ ∃ E, S.Meas E ∧ (∀ ω, E ω → Y ω) ∧ μ.val E = x

/-! ## Section 4: Cantor Space `Ω = ℕ → Bool` and Carathéodory Product Measure `m` -/

abbrev Omega : Type := Nat → Bool

/-- Cylinder set determined by a finite prefix `w : List Bool`. -/
def Cyl (w : List Bool) (ω : Omega) : Prop :=
  ∀ (i : Nat) (h : i < w.length), ω i = w[i]

/-- Optional cylinder (with `none` representing the empty set of weight `0`). -/
def optCyl : Option (List Bool) → Omega → Prop
  | none => fun _ => False
  | some w => Cyl w

noncomputable def optWeight : Option (List Bool) → R
  | none => 0
  | some w => R.halfPow w.length

theorem optWeight_nonneg (o : Option (List Bool)) : (0 : R) ≤ optWeight o := by
  cases o with
  | none => exact R.le_refl 0
  | some w => exact R.halfPow_nonneg w.length

/-- Finite sum `∑_{i < n} f i` in `R`. -/
def realSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => realSum f n + f n

theorem realSum_nonneg {f : Nat → R} (hf : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ realSum f n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    have := R.add_le_add ih (hf k); rwa [R.add_zero] at this

theorem realSum_mono {f g : Nat → R} (h : ∀ i, f i ≤ g i) (n : Nat) : realSum f n ≤ realSum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih => exact R.add_le_add ih (h k)

theorem realSum_le_of_le {f : Nat → R} (hf : ∀ i, 0 ≤ f i) {m n : Nat} (h : m ≤ n) :
    realSum f m ≤ realSum f n := by
  induction h with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    refine R.le_trans ih ?_
    have := R.add_le_add (R.le_refl (realSum f k)) (hf k); rwa [R.add_zero] at this

theorem realSum_add (f g : Nat → R) (n : Nat) :
    realSum (fun i => f i + g i) n = realSum f n + realSum g n := by
  induction n with
  | zero => simp [realSum, R.add_zero]
  | succ k ih =>
    simp only [realSum, ih]
    calc realSum f k + realSum g k + (f k + g k)
        = realSum f k + (realSum g k + (f k + g k)) := R.add_assoc _ _ _
      _ = realSum f k + ((f k + realSum g k) + g k) := by
            rw [← R.add_assoc (realSum g k) (f k) (g k), R.add_comm (realSum g k) (f k)]
      _ = realSum f k + (f k + (realSum g k + g k)) := by rw [R.add_assoc (f k)]
      _ = (realSum f k + f k) + (realSum g k + g k) := (R.add_assoc _ _ _).symm

theorem realSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    realSum (fun i => c * f i) n = c * realSum f n := by
  induction n with
  | zero => simp [realSum, R.mul_zero]
  | succ k ih => simp only [realSum, ih, R.mul_add]

theorem realSum_const_zero (n : Nat) : realSum (fun _ => (0 : R)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [realSum, ih, R.add_zero]

theorem realSum_single (f : Nat → R) (k : Nat) (h0 : ∀ i, i ≠ k → f i = 0) (n : Nat) (hn : k < n) :
    realSum f n = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [realSum]
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with
    | inl hlt =>
      rw [ih hlt, h0 m (by omega), R.add_zero]
    | inr heq =>
      have hzero : realSum f m = 0 := by
        have : ∀ j, j ≤ m → realSum f j = 0 := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr
            simp only [realSum, ihr (by omega), h0 r (by omega), R.add_zero]
        exact this m (Nat.le_refl m)
      rw [hzero, R.zero_add, heq]

theorem realSum_halfPow_lt_one (n : Nat) : realSum (fun i => R.halfPow (i + 1)) n + R.halfPow n = 1 := by
  induction n with
  | zero => simp [realSum, R.halfPow, R.zero_add]
  | succ k ih =>
    simp only [realSum]
    rw [R.add_assoc, R.halfPow_succ_add_self, ih]

def IsCover (A : Omega → Prop) (cov : Nat → Option (List Bool)) : Prop :=
  ∀ ω, A ω → ∃ n, optCyl (cov n) ω

def CoverBound (A : Omega → Prop) (M : R) : Prop :=
  ∃ cov : Nat → Option (List Bool), IsCover A cov ∧ ∀ N, realSum (fun n => optWeight (cov n)) N ≤ M

theorem coverBound_one (A : Omega → Prop) : CoverBound A 1 := by
  refine ⟨fun n => match n with | 0 => some [] | _ + 1 => none, ?_, ?_⟩
  · intro ω _; exact ⟨0, fun i hi => by simp at hi⟩
  · intro N
    cases N with
    | zero => exact R.le_of_lt R.zero_lt_one
    | succ k =>
      have h1 : realSum (fun n => optWeight (match n with | 0 => some [] | _ + 1 => none)) (k + 1) = 1 := by
        rw [realSum_single _ 0 (fun i hi => by cases i with | zero => exact absurd rfl hi | succ _ => rfl) (k + 1) (Nat.zero_lt_succ k)]
        rfl
      rw [h1]; exact R.le_refl 1

/-- Carathéodory outer measure on Cantor space `Ω = ℕ → Bool`. -/
noncomputable def mStar (A : Omega → Prop) : R :=
  R.sInf (CoverBound A) ⟨1, coverBound_one A⟩
    ⟨0, fun _ ⟨cov, _, hM⟩ => R.le_trans (realSum_nonneg (fun n => optWeight_nonneg (cov n)) 0) (hM 0)⟩

theorem mStar_nonneg (A : Omega → Prop) : (0 : R) ≤ mStar A :=
  R.le_sInf (fun _ ⟨cov, _, hM⟩ => R.le_trans (realSum_nonneg (fun n => optWeight_nonneg (cov n)) 0) (hM 0))

theorem mStar_le_one (A : Omega → Prop) : mStar A ≤ 1 :=
  R.sInf_le (coverBound_one A)

theorem mStar_le_of_cover {A : Omega → Prop} {M : R} (h : CoverBound A M) : mStar A ≤ M :=
  R.sInf_le h

theorem exists_cover_lt (A : Omega → Prop) {ε : R} (hε : 0 < ε) :
    ∃ cov : Nat → Option (List Bool), IsCover A cov ∧
      ∀ N, realSum (fun n => optWeight (cov n)) N ≤ mStar A + ε := by
  cases Classical.em (∃ M, CoverBound A M ∧ M < mStar A + ε) with
  | inl hex =>
    rcases hex with ⟨M, ⟨cov, hcov, hM⟩, hlt⟩
    exact ⟨cov, hcov, fun N => R.le_trans (hM N) (R.le_of_lt hlt)⟩
  | inr hno =>
    exfalso
    have hall : ∀ M, CoverBound A M → mStar A + ε ≤ M := fun M hM =>
      R.le_of_not_lt (fun hlt => hno ⟨M, hM, hlt⟩)
    have hle : mStar A + ε ≤ mStar A := R.le_sInf hall
    have hlt : mStar A < mStar A + ε := by
      have := R.add_lt_add_right hε (mStar A); rwa [R.zero_add, R.add_comm] at this
    exact R.not_lt_of_ge hle hlt

theorem mStar_empty : mStar (fun _ => False) = 0 := by
  apply R.le_antisymm _ (mStar_nonneg _)
  apply mStar_le_of_cover
  refine ⟨fun _ => none, fun _ h => False.elim h, fun N => ?_⟩
  change realSum (fun _ => (0 : R)) N ≤ 0
  rw [realSum_const_zero]; exact R.le_refl 0

theorem mStar_mono {A B : Omega → Prop} (h : ∀ ω, A ω → B ω) : mStar A ≤ mStar B := by
  apply R.le_sInf
  rintro M ⟨cov, hcov, hM⟩
  exact mStar_le_of_cover ⟨cov, fun ω hA => hcov ω (h ω hA), hM⟩

theorem mStar_eq_of_iff {A B : Omega → Prop} (h : ∀ ω, A ω ↔ B ω) : mStar A = mStar B :=
  R.le_antisymm (mStar_mono (fun ω ha => (h ω).mp ha)) (mStar_mono (fun ω hb => (h ω).mpr hb))

-- Interleaving two covers for finite subadditivity
private def interleave {α : Type} (f g : Nat → α) (n : Nat) : α :=
  if n % 2 = 0 then f (n / 2) else g (n / 2)

private theorem realSum_interleave (f g : Nat → R) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (N : Nat) :
    realSum (interleave f g) N ≤ realSum f N + realSum g N := by
  have h2 : ∀ k : Nat, realSum (interleave f g) (2 * k) = realSum f k + realSum g k := by
    intro k
    induction k with
    | zero => simp [realSum, R.add_zero]
    | succ m ih =>
      have hsucc : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hsucc, realSum, realSum, ih]
      have e1 : interleave f g (2 * m) = f m := by
        unfold interleave; have hmod : (2 * m) % 2 = 0 := by omega
        have hdiv : (2 * m) / 2 = m := by omega
        simp [hmod, hdiv]
      have e2 : interleave f g (2 * m + 1) = g m := by
        unfold interleave; have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp [hmod, hdiv]
      rw [e1, e2, realSum, realSum]
      calc realSum f m + realSum g m + f m + g m
          = (realSum f m + f m) + realSum g m + g m := by
              rw [R.add_assoc (realSum f m) (realSum g m) (f m), R.add_comm (realSum g m) (f m), ← R.add_assoc]
        _ = (realSum f m + f m) + (realSum g m + g m) := R.add_assoc _ _ _
  have hnn : ∀ i, 0 ≤ interleave f g i := fun i => by
    unfold interleave; split
    · exact hf _
    · exact hg _
  exact R.le_trans (realSum_le_of_le hnn (show N ≤ 2 * N by omega)) (by rw [h2 N]; exact R.le_refl _)

theorem mStar_union_le (A B : Omega → Prop) :
    mStar (fun ω => A ω ∨ B ω) ≤ mStar A + mStar B := by
  apply R.le_of_not_lt; intro hlt
  have hd : 0 < mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B) := R.sub_pos.mpr hlt
  have hε : 0 < R.half * (mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B)) := R.mul_pos R.half_pos hd
  let ε := R.half * R.half * (mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B))
  have hε_pos : 0 < ε := by
    change 0 < R.half * R.half * _
    rw [R.mul_assoc]; exact R.mul_pos R.half_pos hε
  rcases exists_cover_lt A hε_pos with ⟨covA, hcovA, hMA⟩
  rcases exists_cover_lt B hε_pos with ⟨covB, hcovB, hMB⟩
  have hbound : CoverBound (fun ω => A ω ∨ B ω) ((mStar A + ε) + (mStar B + ε)) := by
    refine ⟨interleave covA covB, ?_, ?_⟩
    · rintro ω (hA | hB)
      · rcases hcovA ω hA with ⟨n, hn⟩
        refine ⟨2 * n, ?_⟩
        unfold interleave
        have hmod : (2 * n) % 2 = 0 := by omega
        have hdiv : (2 * n) / 2 = n := by omega
        simp [hmod, hdiv, hn]
      · rcases hcovB ω hB with ⟨n, hn⟩
        refine ⟨2 * n + 1, ?_⟩
        unfold interleave
        have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp [hmod, hdiv, hn]
    · intro N
      have hf : (fun n => optWeight (interleave covA covB n)) =
                interleave (fun n => optWeight (covA n)) (fun n => optWeight (covB n)) := by
        funext n; unfold interleave; split <;> rfl
      rw [hf]
      exact R.le_trans
        (realSum_interleave _ _ (fun i => optWeight_nonneg _) (fun i => optWeight_nonneg _) N)
        (R.add_le_add (hMA N) (hMB N))
  have hle := mStar_le_of_cover hbound
  have hsum : (mStar A + ε) + (mStar B + ε) = (mStar A + mStar B) + (ε + ε) := by
    calc (mStar A + ε) + (mStar B + ε)
        = mStar A + (ε + (mStar B + ε)) := R.add_assoc _ _ _
      _ = mStar A + ((mStar B + ε) + ε) := by rw [R.add_comm ε (mStar B + ε)]
      _ = mStar A + (mStar B + (ε + ε)) := by rw [R.add_assoc (mStar B)]
      _ = (mStar A + mStar B) + (ε + ε) := (R.add_assoc _ _ _).symm
  rw [hsum] at hle
  have h2ε : ε + ε < mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B) := by
    have heq : ε + ε = R.half * (mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B)) := by
      change R.half * R.half * _ + R.half * R.half * _ = _
      rw [← R.add_mul, ← R.mul_add, R.half_add_half, R.mul_one]
    rw [heq]
    have hsum2 : R.half * (mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B)) +
                 R.half * (mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B)) =
                 mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B) := by
      rw [← R.add_mul, R.half_add_half, R.one_mul]
    have := R.add_lt_add_right hε (R.half * (mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B)))
    rwa [R.zero_add, hsum2] at this
  have hlt2 := R.add_lt_add_right h2ε (mStar A + mStar B)
  have heqR : mStar (fun ω => A ω ∨ B ω) - (mStar A + mStar B) + (mStar A + mStar B) =
              mStar (fun ω => A ω ∨ B ω) := by
    change mStar (fun ω => A ω ∨ B ω) + -(mStar A + mStar B) + (mStar A + mStar B) = _
    rw [R.add_assoc, R.add_comm (-(mStar A + mStar B)), R.add_neg_cancel, R.add_zero]
  rw [heqR, R.add_comm (ε + ε)] at hlt2
  exact R.not_lt_of_ge hle hlt2

-- Cantor pairing for countable subadditivity
private def pairNat (i j : Nat) : Nat :=
  (i + j) * (i + j + 1) / 2 + j

private def unpairNat : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let (i, j) := unpairNat n
    match i with
    | 0 => (j + 1, 0)
    | i' + 1 => (i', j + 1)

private theorem tri_step (m : Nat) : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
  rw [Nat.mul_comm (m + 1) (m + 2), Nat.add_mul, Nat.mul_comm m (m + 1)]

private theorem pairNat_unpairNat (n : Nat) :
    let (i, j) := unpairNat n
    pairNat i j = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unpairNat]
    cases h : unpairNat k with
    | mk i j =>
      rw [h] at ih
      cases i with
      | zero =>
        simp only [pairNat] at ih ⊢
        have h1 : (j + 1 + 0) * (j + 1 + 0 + 1) = (0 + j) * (0 + j + 1) + 2 * (j + 1) := by
          simpa [Nat.zero_add, Nat.add_zero] using tri_step j
        omega
      | succ i' =>
        simp only [pairNat] at ih ⊢
        have heq : i' + (j + 1) = i' + 1 + j := by omega
        rw [heq]; omega

private theorem unpairNat_pairNat (i j : Nat) : unpairNat (pairNat i j) = (i, j) := by
  have hinj : ∀ a b c d : Nat, pairNat a b = pairNat c d → a = c ∧ b = d := by
    intro a b c d h
    unfold pairNat at h
    have hsum : a + b = c + d := by
      cases Nat.lt_trichotomy (a + b) (c + d) with
      | inl hlt =>
        have hstep : (a + b + 1) * (a + b + 2) / 2 ≤ (c + d) * (c + d + 1) / 2 := by
          apply Nat.div_le_div_right
          exact Nat.mul_le_mul (by omega) (by omega)
        have htri := tri_step (a + b)
        omega
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
          have hstep : (c + d + 1) * (c + d + 2) / 2 ≤ (a + b) * (a + b + 1) / 2 := by
            apply Nat.div_le_div_right
            exact Nat.mul_le_mul (by omega) (by omega)
          have htri := tri_step (c + d)
          omega
    rw [hsum] at h
    exact ⟨by omega, by omega⟩
  have h1 := pairNat_unpairNat (pairNat i j)
  cases hu : unpairNat (pairNat i j) with
  | mk a b =>
    rw [hu] at h1
    have ⟨ha, hb⟩ := hinj a b i j h1
    rw [ha, hb]

private theorem unpairNat_le (n : Nat) :
    (unpairNat n).1 ≤ n ∧ (unpairNat n).2 ≤ n := by
  induction n with
  | zero => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ k ih =>
    simp only [unpairNat]
    cases h : unpairNat k with
    | mk i j =>
      rw [h] at ih
      cases i with
      | zero => dsimp only; exact ⟨by omega, by omega⟩
      | succ i' => dsimp only; exact ⟨by omega, by omega⟩

theorem realSum_double_le (f : Nat → Nat → R) (hf : ∀ i j, 0 ≤ f i j) (N : Nat) :
    realSum (fun n => let p := unpairNat n; f p.1 p.2) N ≤
      realSum (fun i => realSum (fun j => f i j) N) N := by
  -- Prove by induction on m ≤ N: ∑_{n < m} f (unpair n) ≤ ∑_{i < N} ∑_{j < N} (if pair i j < m then f i j else 0)
  have haux : ∀ m : Nat, m ≤ N →
      realSum (fun n => let p := unpairNat n; f p.1 p.2) m =
      realSum (fun i => realSum (fun j => if pairNat i j < m then f i j else 0) N) N := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [realSum]
      have h0 : ∀ a : Nat, realSum (fun _ => (0 : R)) a = 0 := realSum_const_zero
      have hinner : (fun i => realSum (fun j => if pairNat i j < 0 then f i j else 0) N) = fun _ => 0 := by
        funext i
        have : (fun j => if pairNat i j < 0 then f i j else 0) = fun _ => 0 := by
          funext j; simp
        rw [this, h0]
      rw [hinner, h0]
    | succ k ih =>
      intro hkN
      rw [realSum, ih (by omega)]
      let i0 := (unpairNat k).1
      let j0 := (unpairNat k).2
      have hi0 : i0 < N := by have := (unpairNat_le k).1; omega
      have hj0 : j0 < N := by have := (unpairNat_le k).2; omega
      have hp0 : pairNat i0 j0 = k := by
        have := pairNat_unpairNat k
        cases h : unpairNat k with
        | mk a b =>
          rw [h] at this
          show pairNat (unpairNat k).1 (unpairNat k).2 = k
          rw [h]; exact this
      -- Each term changes by `if i = i0 ∧ j = j0 then f i0 j0 else 0`
      have hsplit : (fun i => realSum (fun j => if pairNat i j < k + 1 then f i j else 0) N) =
          (fun i => realSum (fun j => if pairNat i j < k then f i j else 0) N +
                    realSum (fun j => if pairNat i j = k then f i j else 0) N) := by
        funext i
        rw [← realSum_add]
        congr 1; funext j
        cases Nat.lt_trichotomy (pairNat i j) k with
        | inl hlt =>
          have h1 : pairNat i j < k + 1 := by omega
          have h2 : pairNat i j ≠ k := by omega
          simp [hlt, h1, h2, R.add_zero]
        | inr hge =>
          cases hge with
          | inl heq =>
            have h1 : pairNat i j < k + 1 := by omega
            have h2 : ¬ (pairNat i j < k) := by omega
            simp [heq, h1, h2, R.zero_add]
          | inr hgt =>
            have h1 : ¬ (pairNat i j < k + 1) := by omega
            have h2 : ¬ (pairNat i j < k) := by omega
            have h3 : pairNat i j ≠ k := by omega
            simp [h1, h2, h3, R.add_zero]
      rw [hsplit, realSum_add]
      congr 1
      have houter : realSum (fun i => realSum (fun j => if pairNat i j = k then f i j else 0) N) N =
          realSum (fun j => if pairNat i0 j = k then f i0 j else 0) N := by
        apply realSum_single _ i0 _ N hi0
        intro i hi
        have hinner0 : (fun j => if pairNat i j = k then f i j else 0) = fun _ => 0 := by
          funext j
          have hne : pairNat i j ≠ k := by
            intro heq
            have h1 := unpairNat_pairNat i j
            rw [heq] at h1
            have : i = i0 := by show i = (unpairNat k).1; rw [h1]
            exact hi this
          simp [hne]
        rw [hinner0, realSum_const_zero]
      have hinner : realSum (fun j => if pairNat i0 j = k then f i0 j else 0) N = f i0 j0 := by
        rw [realSum_single _ j0 _ N hj0]
        · simp [hp0]
        · intro j hj
          have hne : pairNat i0 j ≠ k := by
            intro heq
            have h1 := unpairNat_pairNat i0 j
            rw [heq] at h1
            have : j = j0 := by show j = (unpairNat k).2; rw [h1]
            exact hj this
          simp [hne]
      rw [houter, hinner]
  rw [haux N (Nat.le_refl N)]
  apply realSum_mono; intro i
  apply realSum_mono; intro j
  split
  · exact R.le_refl _
  · exact hf i j

theorem mStar_iUnion_le (A : Nat → (Omega → Prop)) (M : R)
    (hM : ∀ N, realSum (fun i => mStar (A i)) N ≤ M) :
    mStar (fun ω => ∃ i, A i ω) ≤ M := by
  apply R.le_of_not_lt; intro hlt
  let d := mStar (fun ω => ∃ i, A i ω) - M
  have hd : 0 < d := R.sub_pos.mpr hlt
  let ε := R.half * d
  have hε : 0 < ε := R.mul_pos R.half_pos hd
  have hcov_ex : ∀ i : Nat, ∃ cov : Nat → Option (List Bool),
      IsCover (A i) cov ∧ ∀ N, realSum (fun j => optWeight (cov j)) N ≤ mStar (A i) + ε * R.halfPow (i + 1) :=
    fun i => exists_cover_lt (A i) (R.mul_pos hε (R.halfPow_pos (i + 1)))
  let cov : Nat → Nat → Option (List Bool) := fun i => Classical.choose (hcov_ex i)
  have hcov_spec : ∀ i, IsCover (A i) (cov i) ∧
      ∀ N, realSum (fun j => optWeight (cov i j)) N ≤ mStar (A i) + ε * R.halfPow (i + 1) :=
    fun i => Classical.choose_spec (hcov_ex i)
  have hbound : CoverBound (fun ω => ∃ i, A i ω) (M + ε) := by
    refine ⟨fun n => let p := unpairNat n; cov p.1 p.2, ?_, ?_⟩
    · rintro ω ⟨i, hAi⟩
      rcases (hcov_spec i).1 ω hAi with ⟨j, hj⟩
      refine ⟨pairNat i j, ?_⟩
      simp [unpairNat_pairNat, hj]
    · intro N
      have h1 := realSum_double_le (fun i j => optWeight (cov i j)) (fun _ _ => optWeight_nonneg _) N
      have h2 : realSum (fun i => realSum (fun j => optWeight (cov i j)) N) N ≤
          realSum (fun i => mStar (A i) + ε * R.halfPow (i + 1)) N :=
        realSum_mono (fun i => (hcov_spec i).2 N) N
      rw [realSum_add, realSum_mul_left] at h2
      have h3 : realSum (fun i => R.halfPow (i + 1)) N ≤ 1 := by
        have hsum := realSum_halfPow_lt_one N
        have hle := R.add_le_add (R.le_refl (realSum (fun i => R.halfPow (i + 1)) N)) (R.halfPow_nonneg N)
        rwa [R.add_zero, hsum] at hle
      have h4 : ε * realSum (fun i => R.halfPow (i + 1)) N ≤ ε := by
        have := R.mul_le_mul_of_nonneg_left h3 (R.le_of_lt hε)
        rwa [R.mul_one] at this
      exact R.le_trans h1 (R.le_trans h2 (R.add_le_add (hM N) h4))
  have hle := mStar_le_of_cover hbound
  have hε_lt : ε < d := by
    have hsum : ε + ε = d := by
      change R.half * d + R.half * d = d
      rw [← R.add_mul, R.half_add_half, R.one_mul]
    have := R.add_lt_add_right hε ε
    rwa [R.zero_add, hsum] at this
  have hlt2 := R.add_lt_add_right hε_lt M
  have heqR : d + M = mStar (fun ω => ∃ i, A i ω) := by
    change mStar (fun ω => ∃ i, A i ω) + -M + M = _
    rw [R.add_assoc, R.add_comm (-M) M, R.add_neg_cancel, R.add_zero]
  rw [heqR, R.add_comm ε M] at hlt2
  exact R.not_lt_of_ge hle hlt2

/-! ### Carathéodory σ-Algebra on Cantor Space -/

def CaratheodoryMeas (A : Omega → Prop) : Prop :=
  ∀ T : Omega → Prop, mStar T = mStar (fun ω => T ω ∧ A ω) + mStar (fun ω => T ω ∧ ¬ A ω)

theorem caratheodory_iff (A : Omega → Prop) :
    CaratheodoryMeas A ↔
      ∀ T : Omega → Prop, mStar (fun ω => T ω ∧ A ω) + mStar (fun ω => T ω ∧ ¬ A ω) ≤ mStar T := by
  constructor
  · intro h T; rw [h T]; exact R.le_refl _
  · intro h T
    apply R.le_antisymm _ (h T)
    have hsub : ∀ ω, T ω → (T ω ∧ A ω) ∨ (T ω ∧ ¬ A ω) := fun ω hT => by
      cases Classical.em (A ω) with
      | inl ha => exact Or.inl ⟨hT, ha⟩
      | inr hna => exact Or.inr ⟨hT, hna⟩
    exact R.le_trans (mStar_mono hsub) (mStar_union_le _ _)

theorem meas_empty : CaratheodoryMeas (fun _ => False) := by
  intro T
  have h1 : mStar (fun ω => T ω ∧ False) = 0 := by
    rw [← mStar_empty]; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => False.elim h⟩)
  have h2 : mStar (fun ω => T ω ∧ ¬ False) = mStar T :=
    mStar_eq_of_iff (fun _ => ⟨fun h => h.1, fun h => ⟨h, fun f => f⟩⟩)
  rw [h1, h2, R.zero_add]

theorem meas_compl {A : Omega → Prop} (hA : CaratheodoryMeas A) :
    CaratheodoryMeas (fun ω => ¬ A ω) := by
  intro T
  have h1 : mStar (fun ω => T ω ∧ ¬ ¬ A ω) = mStar (fun ω => T ω ∧ A ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, hnn⟩ => ⟨hT, Classical.byContradiction hnn⟩,
      fun ⟨hT, ha⟩ => ⟨hT, fun hna => hna ha⟩⟩)
  rw [h1, R.add_comm]
  exact hA T

theorem meas_inter {A B : Omega → Prop} (hA : CaratheodoryMeas A) (hB : CaratheodoryMeas B) :
    CaratheodoryMeas (fun ω => A ω ∧ B ω) := by
  apply (caratheodory_iff _).mpr
  intro T
  have hT := hA T
  have hTA := hB (fun ω => T ω ∧ A ω)
  have h1 : mStar (fun ω => (T ω ∧ A ω) ∧ B ω) = mStar (fun ω => T ω ∧ (A ω ∧ B ω)) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩)
  have h2 : mStar (fun ω => T ω ∧ ¬ (A ω ∧ B ω)) ≤
      mStar (fun ω => (T ω ∧ A ω) ∧ ¬ B ω) + mStar (fun ω => T ω ∧ ¬ A ω) := by
    have hsub : ∀ ω, (T ω ∧ ¬ (A ω ∧ B ω)) → ((T ω ∧ A ω) ∧ ¬ B ω) ∨ (T ω ∧ ¬ A ω) := by
      rintro ω ⟨hT', hnab⟩
      cases Classical.em (A ω) with
      | inl ha => exact Or.inl ⟨⟨hT', ha⟩, fun hb => hnab ⟨ha, hb⟩⟩
      | inr hna => exact Or.inr ⟨hT', hna⟩
    exact R.le_trans (mStar_mono hsub) (mStar_union_le _ _)
  calc mStar (fun ω => T ω ∧ (A ω ∧ B ω)) + mStar (fun ω => T ω ∧ ¬ (A ω ∧ B ω))
      ≤ mStar (fun ω => (T ω ∧ A ω) ∧ B ω) +
        (mStar (fun ω => (T ω ∧ A ω) ∧ ¬ B ω) + mStar (fun ω => T ω ∧ ¬ A ω)) := by
          rw [h1]; exact R.add_le_add (R.le_refl _) h2
    _ = (mStar (fun ω => (T ω ∧ A ω) ∧ B ω) + mStar (fun ω => (T ω ∧ A ω) ∧ ¬ B ω)) +
        mStar (fun ω => T ω ∧ ¬ A ω) := (R.add_assoc _ _ _).symm
    _ = mStar (fun ω => T ω ∧ A ω) + mStar (fun ω => T ω ∧ ¬ A ω) := by rw [← hTA]
    _ = mStar T := hT.symm

theorem meas_union {A B : Omega → Prop} (hA : CaratheodoryMeas A) (hB : CaratheodoryMeas B) :
    CaratheodoryMeas (fun ω => A ω ∨ B ω) := by
  have h := meas_compl (meas_inter (meas_compl hA) (meas_compl hB))
  intro T
  have heq : ∀ ω, (¬ (¬ A ω ∧ ¬ B ω)) ↔ (A ω ∨ B ω) := fun ω => by
    constructor
    · intro hnn
      cases Classical.em (A ω) with
      | inl ha => exact Or.inl ha
      | inr hna =>
        cases Classical.em (B ω) with
        | inl hb => exact Or.inr hb
        | inr hnb => exact absurd ⟨hna, hnb⟩ hnn
    · rintro (ha | hb) ⟨hna, hnb⟩
      · exact hna ha
      · exact hnb hb
  have h1 : mStar (fun ω => T ω ∧ (A ω ∨ B ω)) = mStar (fun ω => T ω ∧ ¬ (¬ A ω ∧ ¬ B ω)) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h1⟩ => ⟨hT, (heq ω).mpr h1⟩, fun ⟨hT, h1⟩ => ⟨hT, (heq ω).mp h1⟩⟩)
  have h2 : mStar (fun ω => T ω ∧ ¬ (A ω ∨ B ω)) = mStar (fun ω => T ω ∧ ¬ ¬ (¬ A ω ∧ ¬ B ω)) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h1⟩ => ⟨hT, fun h2 => h1 ((heq ω).mp h2)⟩,
      fun ⟨hT, h1⟩ => ⟨hT, fun h2 => h1 ((heq ω).mpr h2)⟩⟩)
  rw [h1, h2]
  exact h T

theorem meas_diff {A B : Omega → Prop} (hA : CaratheodoryMeas A) (hB : CaratheodoryMeas B) :
    CaratheodoryMeas (fun ω => A ω ∧ ¬ B ω) :=
  meas_inter hA (meas_compl hB)

theorem meas_disjoint_add {A B : Omega → Prop} (hA : CaratheodoryMeas A)
    (hdisj : ∀ ω, A ω → ¬ B ω) (T : Omega → Prop) :
    mStar (fun ω => T ω ∧ (A ω ∨ B ω)) = mStar (fun ω => T ω ∧ A ω) + mStar (fun ω => T ω ∧ B ω) := by
  have h := hA (fun ω => T ω ∧ (A ω ∨ B ω))
  have h1 : mStar (fun ω => (T ω ∧ (A ω ∨ B ω)) ∧ A ω) = mStar (fun ω => T ω ∧ A ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨hT, _⟩, ha⟩ => ⟨hT, ha⟩, fun ⟨hT, ha⟩ => ⟨⟨hT, Or.inl ha⟩, ha⟩⟩)
  have h2 : mStar (fun ω => (T ω ∧ (A ω ∨ B ω)) ∧ ¬ A ω) = mStar (fun ω => T ω ∧ B ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨hT, hab⟩, hna⟩ => ⟨hT, hab.elim (fun ha => absurd ha hna) id⟩,
      fun ⟨hT, hb⟩ => ⟨⟨hT, Or.inr hb⟩, fun ha => hdisj ω ha hb⟩⟩)
  rwa [h1, h2] at h

theorem meas_disjoint_union_add {A B : Omega → Prop} (hA : CaratheodoryMeas A)
    (hdisj : ∀ ω, A ω → ¬ B ω) :
    mStar (fun ω => A ω ∨ B ω) = mStar A + mStar B := by
  have h := meas_disjoint_add hA hdisj (fun _ => True)
  have e0 : mStar (fun ω => True ∧ (A ω ∨ B ω)) = mStar (fun ω => A ω ∨ B ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
  have e1 : mStar (fun ω => True ∧ A ω) = mStar A :=
    mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
  have e2 : mStar (fun ω => True ∧ B ω) = mStar B :=
    mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
  rwa [e0, e1, e2] at h

-- Finite union of sequence A 0 .. A (n-1)
def finUnion (A : Nat → (Omega → Prop)) : Nat → (Omega → Prop)
  | 0 => fun _ => False
  | n + 1 => fun ω => finUnion A n ω ∨ A n ω

theorem finUnion_iff (A : Nat → (Omega → Prop)) (n : Nat) (ω : Omega) :
    finUnion A n ω ↔ ∃ k, k < n ∧ A k ω := by
  induction n with
  | zero => simp [finUnion]
  | succ m ih =>
    simp only [finUnion, ih]
    constructor
    · rintro (⟨k, hk, hAk⟩ | hAm)
      · exact ⟨k, by omega, hAk⟩
      · exact ⟨m, by omega, hAm⟩
    · rintro ⟨k, hk, hAk⟩
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with
      | inl hlt => exact Or.inl ⟨k, hlt, hAk⟩
      | inr heq => exact Or.inr (heq ▸ hAk)

theorem finUnion_meas (A : Nat → (Omega → Prop)) (hA : ∀ k, CaratheodoryMeas (A k)) (n : Nat) :
    CaratheodoryMeas (finUnion A n) := by
  induction n with
  | zero => exact meas_empty
  | succ m ih => exact meas_union ih (hA m)

theorem meas_disjoint_finUnion (A : Nat → (Omega → Prop)) (hA : ∀ k, CaratheodoryMeas (A k))
    (hdisj : PairwiseDisjoint A) (T : Omega → Prop) (n : Nat) :
    mStar (fun ω => T ω ∧ finUnion A n ω) = realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n := by
  induction n with
  | zero =>
    simp only [finUnion, realSum]
    rw [← mStar_empty]
    exact mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => False.elim h⟩)
  | succ m ih =>
    simp only [finUnion, realSum, ← ih]
    apply meas_disjoint_add (finUnion_meas A hA m)
    intro ω hfin hAm
    rcases (finUnion_iff A m ω).mp hfin with ⟨k, hkm, hAk⟩
    exact hdisj k m ω (by omega) hAk hAm

-- Disjointify a sequence of sets
def disjointify (A : Nat → (Omega → Prop)) (n : Nat) (ω : Omega) : Prop :=
  A n ω ∧ ¬ finUnion A n ω

theorem disjointify_meas (A : Nat → (Omega → Prop)) (hA : ∀ k, CaratheodoryMeas (A k)) (n : Nat) :
    CaratheodoryMeas (disjointify A n) :=
  meas_diff (hA n) (finUnion_meas A hA n)

theorem disjointify_pairwise (A : Nat → (Omega → Prop)) : PairwiseDisjoint (disjointify A) := by
  intro m n ω hne hm hn
  cases Nat.lt_or_gt_of_ne hne with
  | inl hlt => exact hn.2 ((finUnion_iff A n ω).mpr ⟨m, hlt, hm.1⟩)
  | inr hgt => exact hm.2 ((finUnion_iff A m ω).mpr ⟨n, hgt, hn.1⟩)

theorem disjointify_iUnion_iff (A : Nat → (Omega → Prop)) (ω : Omega) :
    (∃ n, disjointify A n ω) ↔ (∃ n, A n ω) := by
  constructor
  · rintro ⟨n, hAn, _⟩; exact ⟨n, hAn⟩
  · rintro ⟨n, hAn⟩
    -- Find least n with A n ω by strong induction
    suffices ∀ m, A m ω → ∃ k, disjointify A k ω from this n hAn
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hAm
      cases Classical.em (finUnion A m ω) with
      | inr hnot => exact ⟨m, hAm, hnot⟩
      | inl hfin =>
        rcases (finUnion_iff A m ω).mp hfin with ⟨k, hkm, hAk⟩
        exact ih k hkm hAk

theorem meas_iUnion_disjoint (A : Nat → (Omega → Prop)) (hA : ∀ k, CaratheodoryMeas (A k))
    (hdisj : PairwiseDisjoint A) :
    CaratheodoryMeas (fun ω => ∃ k, A k ω) ∧
      ∀ T : Omega → Prop, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        mStar (fun ω => T ω ∧ ∃ k, A k ω) - realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n < ε := by
  -- Step 1: For every T and n, realSum (T ∩ A k) n + mStar (T \ ⋃ A) ≤ mStar T
  have hle_T : ∀ T : Omega → Prop, ∀ n : Nat,
      realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n +
        mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) ≤ mStar T := by
    intro T n
    have hmeas := finUnion_meas A hA n T
    rw [meas_disjoint_finUnion A hA hdisj T n] at hmeas
    have hmono : mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) ≤ mStar (fun ω => T ω ∧ ¬ finUnion A n ω) := by
      apply mStar_mono
      rintro ω ⟨hT, hno⟩
      exact ⟨hT, fun hfin => let ⟨k, _, hAk⟩ := (finUnion_iff A n ω).mp hfin; hno ⟨k, hAk⟩⟩
    calc realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n + mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω)
        ≤ realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n + mStar (fun ω => T ω ∧ ¬ finUnion A n ω) :=
          R.add_le_add (R.le_refl _) hmono
      _ = mStar T := hmeas.symm
  -- Step 2: By countable subadditivity, mStar (T ∩ ⋃ A) ≤ sup_n realSum (T ∩ A k) n
  have hsub_sup : ∀ T : Omega → Prop,
      mStar (fun ω => T ω ∧ ∃ k, A k ω) + mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) ≤ mStar T := by
    intro T
    have hbound : ∀ n : Nat,
        realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n ≤
          mStar T - mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) := by
      intro n
      have h1 := R.add_le_add_right (hle_T T n) (-mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω))
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
    have hiU : mStar (fun ω => T ω ∧ ∃ k, A k ω) ≤ mStar T - mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) := by
      have heq : mStar (fun ω => T ω ∧ ∃ k, A k ω) = mStar (fun ω => ∃ k, T ω ∧ A k ω) :=
        mStar_eq_of_iff (fun _ => ⟨fun ⟨hT, k, hAk⟩ => ⟨k, hT, hAk⟩, fun ⟨k, hT, hAk⟩ => ⟨hT, k, hAk⟩⟩)
      rw [heq]
      exact mStar_iUnion_le (fun k ω => T ω ∧ A k ω) _ hbound
    have h2 := R.add_le_add_right hiU (mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω))
    change mStar (fun ω => T ω ∧ ∃ k, A k ω) + mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) ≤
           mStar T + -mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) + mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) at h2
    rwa [R.add_assoc, R.add_comm (-mStar _), R.add_neg_cancel, R.add_zero] at h2
  refine ⟨(caratheodory_iff _).mpr hsub_sup, ?_⟩
  -- Step 3: Convergence of partial sums to mStar (T ∩ ⋃ A)
  intro T ε hε
  let U : Omega → Prop := fun ω => T ω ∧ ∃ k, A k ω
  have hsum_le : ∀ n : Nat, realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n ≤ mStar U := by
    intro n
    rw [← meas_disjoint_finUnion A hA hdisj T n]
    apply mStar_mono
    rintro ω ⟨hT, hfin⟩
    rcases (finUnion_iff A n ω).mp hfin with ⟨k, _, hAk⟩
    exact ⟨hT, k, hAk⟩
  -- If ∀ n, realSum n ≤ mStar U - ε, then by mStar_iUnion_le, mStar U ≤ mStar U - ε, contradiction!
  have hex : ∃ N : Nat, mStar U - ε < realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) N := by
    cases Classical.em (∃ N, mStar U - ε < realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) N) with
    | inl e => exact e
    | inr hno =>
      exfalso
      have hall : ∀ n, realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n ≤ mStar U - ε :=
        fun n => R.le_of_not_lt (fun h => hno ⟨n, h⟩)
      have hle : mStar U ≤ mStar U - ε := by
        have heq : mStar U = mStar (fun ω => ∃ k, T ω ∧ A k ω) :=
          mStar_eq_of_iff (fun _ => ⟨fun ⟨hT, k, hAk⟩ => ⟨k, hT, hAk⟩, fun ⟨k, hT, hAk⟩ => ⟨hT, k, hAk⟩⟩)
        calc mStar U = mStar (fun ω => ∃ k, T ω ∧ A k ω) := heq
          _ ≤ mStar U - ε := mStar_iUnion_le (fun k ω => T ω ∧ A k ω) (mStar U - ε) hall
      have hlt : mStar U - ε < mStar U := by
        have := R.add_lt_add_right (R.neg_lt_neg hε) (mStar U)
        rw [R.neg_zero, R.zero_add, R.add_comm] at this; exact this
      exact R.not_lt_of_ge hle hlt
  rcases hex with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hmono := realSum_le_of_le (fun k => mStar_nonneg (fun ω => T ω ∧ A k ω)) hn
  have hlt := R.lt_of_lt_of_le hN hmono
  have h1 := R.add_lt_add_right hlt (ε - realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n)
  have eL : mStar U - ε + (ε - realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n) =
            mStar U - realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n := by
    change mStar U + -ε + (ε + -realSum _ n) = mStar U + -realSum _ n
    rw [R.add_assoc, ← R.add_assoc (-ε) ε, R.add_comm (-ε) ε, R.add_neg_cancel, R.zero_add]
  have eR : realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n +
            (ε - realSum (fun k => mStar (fun ω => T ω ∧ A k ω)) n) = ε := by
    change realSum _ n + (ε + -realSum _ n) = ε
    rw [R.add_comm ε (-realSum _ n), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [eL, eR] at h1

theorem meas_iUnion (A : Nat → (Omega → Prop)) (hA : ∀ k, CaratheodoryMeas (A k)) :
    CaratheodoryMeas (fun ω => ∃ k, A k ω) := by
  have hd := (meas_iUnion_disjoint (disjointify A) (disjointify_meas A hA) (disjointify_pairwise A)).1
  intro T
  have heq := disjointify_iUnion_iff A
  have h1 : mStar (fun ω => T ω ∧ ∃ k, A k ω) = mStar (fun ω => T ω ∧ ∃ k, disjointify A k ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h⟩ => ⟨hT, (heq ω).mpr h⟩, fun ⟨hT, h⟩ => ⟨hT, (heq ω).mp h⟩⟩)
  have h2 : mStar (fun ω => T ω ∧ ¬ ∃ k, A k ω) = mStar (fun ω => T ω ∧ ¬ ∃ k, disjointify A k ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h⟩ => ⟨hT, fun h2 => h ((heq ω).mp h2)⟩,
      fun ⟨hT, h⟩ => ⟨hT, fun h2 => h ((heq ω).mpr h2)⟩⟩)
  rw [h1, h2]
  exact hd T

/-- The Carathéodory σ-algebra on Cantor space `Ω = ℕ → Bool`. -/
def cantorSigma : SigmaAlgebra Omega where
  Meas := CaratheodoryMeas
  meas_empty := meas_empty
  meas_compl _ h := meas_compl h
  meas_iUnion := meas_iUnion

/-! ### Cylinders are Measurable and Have Exact Measure `(1/2)^|w|` -/

theorem cyl_nil (ω : Omega) : Cyl [] ω := fun _ h => by simp at h

theorem cyl_append_split (w : List Bool) (ω : Omega) :
    Cyl w ω ↔ Cyl (w ++ [false]) ω ∨ Cyl (w ++ [true]) ω := by
  constructor
  · intro hw
    cases hbit : ω w.length with
    | false =>
      apply Or.inl; intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with
      | inl hlt => rw [List.getElem_append_left hlt]; exact hw i hlt
      | inr heq => subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp [hbit]
    | true =>
      apply Or.inr; intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with
      | inl hlt => rw [List.getElem_append_left hlt]; exact hw i hlt
      | inr heq => subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp [hbit]
  · rintro (h | h) i hi
    · have hi' : i < (w ++ [false]).length := by simp; omega
      have := h i hi'; rwa [List.getElem_append_left hi] at this
    · have hi' : i < (w ++ [true]).length := by simp; omega
      have := h i hi'; rwa [List.getElem_append_left hi] at this

-- Splitting a cylinder `Cyl u` by bit `k` into two disjoint sub-covers of total weight `halfPow u.length`
private theorem cyl_bit_split (k : Nat) (b : Bool) (u : List Bool) :
    mStar (fun ω => Cyl u ω ∧ ω k = b) + mStar (fun ω => Cyl u ω ∧ ω k ≠ b) ≤ R.halfPow u.length := by
  -- Induction on d = k + 1 - u.length (0 means k < u.length)
  suffices ∀ d : Nat, ∀ u : List Bool, k + 1 - u.length ≤ d →
      mStar (fun ω => Cyl u ω ∧ ω k = b) + mStar (fun ω => Cyl u ω ∧ ω k ≠ b) ≤ R.halfPow u.length from
    this (k + 1) u (by omega)
  intro d
  induction d with
  | zero =>
    intro u hu
    have hk : k < u.length := by omega
    cases hbit : (u[k] == b) with
    | true =>
      have heq : u[k] = b := beq_iff_eq.mp hbit
      have h0 : mStar (fun ω => Cyl u ω ∧ ω k ≠ b) = 0 := by
        rw [← mStar_empty]
        exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2⟩ => h2 ((h1 k hk).trans heq), fun f => False.elim f⟩)
      rw [h0, R.add_zero]
      apply mStar_le_of_cover
      refine ⟨fun n => match n with | 0 => some u | _ + 1 => none,
        fun ω ⟨hu', _⟩ => ⟨0, hu'⟩, fun N => ?_⟩
      cases N with
      | zero => exact R.halfPow_nonneg u.length
      | succ m =>
        rw [realSum_single _ 0 (fun i hi => by cases i with | zero => exact absurd rfl hi | succ _ => rfl) (m + 1) (Nat.zero_lt_succ m)]
        exact R.le_refl _
    | false =>
      have hne : u[k] ≠ b := fun h => by rw [h, beq_self_eq_true] at hbit; exact Bool.noConfusion hbit
      have h0 : mStar (fun ω => Cyl u ω ∧ ω k = b) = 0 := by
        rw [← mStar_empty]
        exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2⟩ => hne ((h1 k hk).symm.trans h2), fun f => False.elim f⟩)
      rw [h0, R.zero_add]
      apply mStar_le_of_cover
      refine ⟨fun n => match n with | 0 => some u | _ + 1 => none,
        fun ω ⟨hu', _⟩ => ⟨0, hu'⟩, fun N => ?_⟩
      cases N with
      | zero => exact R.halfPow_nonneg u.length
      | succ m =>
        rw [realSum_single _ 0 (fun i hi => by cases i with | zero => exact absurd rfl hi | succ _ => rfl) (m + 1) (Nat.zero_lt_succ m)]
        exact R.le_refl _
  | succ d' ih =>
    intro u hu
    cases Nat.lt_or_ge k u.length with
    | inl hlt => exact ih u (by omega)
    | inr hge =>
      have hlenF : (u ++ [false]).length = u.length + 1 := by simp
      have hlenT : (u ++ [true]).length = u.length + 1 := by simp
      have hF := ih (u ++ [false]) (by omega)
      have hT := ih (u ++ [true]) (by omega)
      rw [hlenF] at hF; rw [hlenT] at hT
      have h1 : mStar (fun ω => Cyl u ω ∧ ω k = b) ≤
          mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) + mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b) := by
        refine R.le_trans (mStar_mono ?_) (mStar_union_le _ _)
        rintro ω ⟨hcu, hkb⟩
        cases (cyl_append_split u ω).mp hcu with
        | inl hf => exact Or.inl ⟨hf, hkb⟩
        | inr ht => exact Or.inr ⟨ht, hkb⟩
      have h2 : mStar (fun ω => Cyl u ω ∧ ω k ≠ b) ≤
          mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b) + mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b) := by
        refine R.le_trans (mStar_mono ?_) (mStar_union_le _ _)
        rintro ω ⟨hcu, hkb⟩
        cases (cyl_append_split u ω).mp hcu with
        | inl hf => exact Or.inl ⟨hf, hkb⟩
        | inr ht => exact Or.inr ⟨ht, hkb⟩
      have hsum := R.add_le_add h1 h2
      have hrearr : (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) +
                     mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b)) +
                    (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b) +
                     mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b)) =
                    (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) +
                     mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b)) +
                    (mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b) +
                     mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b)) := by
        calc (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) +
              mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b)) +
             (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b) +
              mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b))
            = mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) +
              (mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b) +
               (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b) +
                mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b))) := R.add_assoc _ _ _
          _ = mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) +
              ((mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b) +
                mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b)) +
               mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b)) := by
                rw [← R.add_assoc (mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b)),
                    R.add_comm (mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b))
                               (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b))]
          _ = mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k = b) +
              (mStar (fun ω => Cyl (u ++ [false]) ω ∧ ω k ≠ b) +
               (mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k = b) +
                mStar (fun ω => Cyl (u ++ [true]) ω ∧ ω k ≠ b))) := by rw [R.add_assoc]
          _ = _ := (R.add_assoc _ _ _).symm
      rw [hrearr] at hsum
      exact R.le_trans hsum (R.le_trans (R.add_le_add hF hT) (by rw [R.halfPow_succ_add_self]; exact R.le_refl _))

theorem bitSet_meas (k : Nat) (b : Bool) : CaratheodoryMeas (fun ω => ω k = b) := by
  apply (caratheodory_iff _).mpr
  intro T
  apply R.le_sInf
  rintro M ⟨cov, hcov, hM⟩
  let S1 : R :=
    R.sSup (fun x => ∃ N, x = realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k = b)) N)
      ⟨0, 0, rfl⟩
      ⟨M, fun _ ⟨N, hx⟩ => hx ▸ R.le_trans (realSum_mono (fun n => by
        cases h : cov n with
        | none =>
          have h0 : mStar (fun ω => optCyl none ω ∧ ω k = b) = 0 := by
            rw [← mStar_empty]; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.1, fun f => False.elim f⟩)
          rw [h0]; exact R.le_refl 0
        | some u =>
          have hsp := cyl_bit_split k b u
          exact R.le_trans (by have := R.add_le_add (R.le_refl (mStar (fun ω => Cyl u ω ∧ ω k = b))) (mStar_nonneg (fun ω => Cyl u ω ∧ ω k ≠ b)); rwa [R.add_zero] at this) hsp) N) (hM N)⟩
  let S2 : R :=
    R.sSup (fun x => ∃ N, x = realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N)
      ⟨0, 0, rfl⟩
      ⟨M, fun _ ⟨N, hx⟩ => hx ▸ R.le_trans (realSum_mono (fun n => by
        cases h : cov n with
        | none =>
          have h0 : mStar (fun ω => optCyl none ω ∧ ω k ≠ b) = 0 := by
            rw [← mStar_empty]; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.1, fun f => False.elim f⟩)
          rw [h0]; exact R.le_refl 0
        | some u =>
          have hsp := cyl_bit_split k b u
          exact R.le_trans (by have := R.add_le_add (mStar_nonneg (fun ω => Cyl u ω ∧ ω k = b)) (R.le_refl (mStar (fun ω => Cyl u ω ∧ ω k ≠ b))); rwa [R.zero_add] at this) hsp) N) (hM N)⟩
  have h1 : mStar (fun ω => T ω ∧ ω k = b) ≤ S1 := by
    have hsub : ∀ ω, (T ω ∧ ω k = b) → ∃ n, optCyl (cov n) ω ∧ ω k = b := fun ω ⟨hT, hkb⟩ =>
      let ⟨n, hn⟩ := hcov ω hT; ⟨n, hn, hkb⟩
    refine R.le_trans (mStar_mono hsub) (mStar_iUnion_le _ _ (fun N => R.le_sSup ⟨N, rfl⟩))
  have h2 : mStar (fun ω => T ω ∧ ω k ≠ b) ≤ S2 := by
    have hsub : ∀ ω, (T ω ∧ ω k ≠ b) → ∃ n, optCyl (cov n) ω ∧ ω k ≠ b := fun ω ⟨hT, hkb⟩ =>
      let ⟨n, hn⟩ := hcov ω hT; ⟨n, hn, hkb⟩
    refine R.le_trans (mStar_mono hsub) (mStar_iUnion_le _ _ (fun N => R.le_sSup ⟨N, rfl⟩))
  have hpair : ∀ N1 N2 : Nat,
      realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k = b)) N1 +
      realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 ≤ M := by
    intro N1 N2
    let N := max N1 N2
    have hle1 := realSum_le_of_le (fun n => mStar_nonneg (fun ω => optCyl (cov n) ω ∧ ω k = b)) (Nat.le_max_left N1 N2)
    have hle2 := realSum_le_of_le (fun n => mStar_nonneg (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) (Nat.le_max_right N1 N2)
    refine R.le_trans (R.add_le_add hle1 hle2) ?_
    rw [← realSum_add]
    refine R.le_trans (realSum_mono (fun n => ?_) N) (hM N)
    cases h : cov n with
    | none =>
      have e1 : mStar (fun ω => optCyl none ω ∧ ω k = b) = 0 := by
        rw [← mStar_empty]; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.1, fun f => False.elim f⟩)
      have e2 : mStar (fun ω => optCyl none ω ∧ ω k ≠ b) = 0 := by
        rw [← mStar_empty]; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.1, fun f => False.elim f⟩)
      rw [e1, e2, R.add_zero]; exact R.le_refl 0
    | some u => exact cyl_bit_split k b u
  have hS1_le : ∀ N2 : Nat, S1 ≤ M - realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 := by
    intro N2
    apply R.sSup_le
    rintro x ⟨N1, rfl⟩
    have := R.add_le_add_right (hpair N1 N2) (-realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2)
    rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
  have hS2_le : S2 ≤ M - S1 := by
    apply R.sSup_le
    rintro y ⟨N2, rfl⟩
    have hN2 := hS1_le N2
    have hstep := R.add_le_add_right hN2
      (realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 - S1)
    have eL : S1 + (realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 - S1) =
              realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 := by
      change S1 + (_ + -S1) = _
      rw [R.add_comm (realSum _ N2), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have eR : M - realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 +
              (realSum (fun n => mStar (fun ω => optCyl (cov n) ω ∧ ω k ≠ b)) N2 - S1) = M - S1 := by
      change (M + -realSum _ N2) + (realSum _ N2 + -S1) = M + -S1
      rw [R.add_assoc, ← R.add_assoc (-realSum _ N2), R.add_comm (-realSum _ N2), R.add_neg_cancel, R.zero_add]
    rwa [eL, eR] at hstep
  have hsum_le : S1 + S2 ≤ M := by
    have := R.add_le_add_right hS2_le S1
    change S2 + S1 ≤ M + -S1 + S1 at this
    rw [R.add_assoc, R.add_comm (-S1) S1, R.add_neg_cancel, R.add_zero, R.add_comm] at this
    exact this
  exact R.le_trans (R.add_le_add h1 h2) hsum_le

theorem cyl_meas (w : List Bool) : CaratheodoryMeas (Cyl w) := by
  suffices ∀ (k : Nat) (hk : k ≤ w.length), CaratheodoryMeas (fun ω => ∀ i (hi : i < k), ω i = w[i]'(Nat.lt_of_lt_of_le hi hk)) by
    have h := this w.length (Nat.le_refl _)
    intro T
    have e1 : mStar (fun ω => T ω ∧ Cyl w ω) = mStar (fun ω => T ω ∧ ∀ i (hi : i < w.length), ω i = w[i]) :=
      mStar_eq_of_iff (fun _ => Iff.rfl)
    have e2 : mStar (fun ω => T ω ∧ ¬ Cyl w ω) = mStar (fun ω => T ω ∧ ¬ ∀ i (hi : i < w.length), ω i = w[i]) :=
      mStar_eq_of_iff (fun _ => Iff.rfl)
    rw [e1, e2]; exact h T
  intro k
  induction k with
  | zero =>
    intro _
    have h := meas_compl meas_empty
    intro T
    have e1 : mStar (fun ω => T ω ∧ ∀ i (hi : i < 0), ω i = w[i]'(by omega)) = mStar (fun ω => T ω ∧ ¬ False) :=
      mStar_eq_of_iff (fun _ => ⟨fun ⟨hT, _⟩ => ⟨hT, id⟩, fun ⟨hT, _⟩ => ⟨hT, fun _ hi => by omega⟩⟩)
    have e2 : mStar (fun ω => T ω ∧ ¬ ∀ i (hi : i < 0), ω i = w[i]'(by omega)) = mStar (fun ω => T ω ∧ ¬ ¬ False) :=
      mStar_eq_of_iff (fun _ => ⟨fun ⟨_, hnc⟩ => False.elim (hnc (fun _ hi => by omega)), fun ⟨_, hnn⟩ => False.elim (hnn id)⟩)
    rw [e1, e2]; exact h T
  | succ m ih =>
    intro hm
    have hm' : m ≤ w.length := by omega
    have h := meas_inter (ih hm') (bitSet_meas m (w[m]'(by omega)))
    have heq : ∀ ω : Omega, (∀ i (hi : i < m + 1), ω i = w[i]'(Nat.lt_of_lt_of_le hi hm)) ↔
        ((∀ i (hi : i < m), ω i = w[i]'(Nat.lt_of_lt_of_le hi hm')) ∧ ω m = w[m]'(by omega)) := fun ω => by
      constructor
      · intro hall; exact ⟨fun i hi => hall i (by omega), hall m (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with
        | inl hlt => exact h1 i hlt
        | inr h_eq => subst h_eq; exact h2
    intro T
    have e1 : mStar (fun ω => T ω ∧ ∀ i (hi : i < m + 1), ω i = w[i]'(Nat.lt_of_lt_of_le hi hm)) =
        mStar (fun ω => T ω ∧ ((∀ i (hi : i < m), ω i = w[i]'(Nat.lt_of_lt_of_le hi hm')) ∧ ω m = w[m]'(by omega))) :=
      mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, hc⟩ => ⟨hT, (heq ω).mp hc⟩, fun ⟨hT, hc⟩ => ⟨hT, (heq ω).mpr hc⟩⟩)
    have e2 : mStar (fun ω => T ω ∧ ¬ ∀ i (hi : i < m + 1), ω i = w[i]'(Nat.lt_of_lt_of_le hi hm)) =
        mStar (fun ω => T ω ∧ ¬ ((∀ i (hi : i < m), ω i = w[i]'(Nat.lt_of_lt_of_le hi hm')) ∧ ω m = w[m]'(by omega))) :=
      mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, hc⟩ => ⟨hT, fun h2 => hc ((heq ω).mpr h2)⟩,
        fun ⟨hT, hc⟩ => ⟨hT, fun h2 => hc ((heq ω).mp h2)⟩⟩)
    rw [e1, e2]; exact h T

/-- König's Lemma / Compactness of Cantor space: every countable cylinder cover of `Cyl w`
    has a finite subcover. -/
theorem cyl_compact (w : List Bool) (cov : Nat → Option (List Bool))
    (hcov : IsCover (Cyl w) cov) :
    ∃ N : Nat, ∀ ω, Cyl w ω → ∃ n, n < N ∧ optCyl (cov n) ω := by
  cases Classical.em (∃ N : Nat, ∀ ω, Cyl w ω → ∃ n, n < N ∧ optCyl (cov n) ω) with
  | inl hex => exact hex
  | inr hno =>
    exfalso
    let Bad (u : List Bool) : Prop :=
      ∀ N : Nat, ¬ ∀ ω, Cyl u ω → ∃ n, n < N ∧ optCyl (cov n) ω
    have hBad_w : Bad w := fun N hN => hno ⟨N, hN⟩
    have hBad_step : ∀ u : List Bool, Bad u → Bad (u ++ [false]) ∨ Bad (u ++ [true]) := by
      intro u hBu
      cases Classical.em (Bad (u ++ [false])) with
      | inl hf => exact Or.inl hf
      | inr hnf =>
        cases Classical.em (Bad (u ++ [true])) with
        | inl ht => exact Or.inr ht
        | inr hnt =>
          exfalso
          have hF : ∃ NF, ∀ ω, Cyl (u ++ [false]) ω → ∃ n, n < NF ∧ optCyl (cov n) ω := by
            cases Classical.em (∃ NF, ∀ ω, Cyl (u ++ [false]) ω → ∃ n, n < NF ∧ optCyl (cov n) ω) with
            | inl e => exact e
            | inr ne => exact absurd (fun N hN => ne ⟨N, hN⟩) hnf
          have hT : ∃ NT, ∀ ω, Cyl (u ++ [true]) ω → ∃ n, n < NT ∧ optCyl (cov n) ω := by
            cases Classical.em (∃ NT, ∀ ω, Cyl (u ++ [true]) ω → ∃ n, n < NT ∧ optCyl (cov n) ω) with
            | inl e => exact e
            | inr ne => exact absurd (fun N hN => ne ⟨N, hN⟩) hnt
          rcases hF with ⟨NF, hNF⟩
          rcases hT with ⟨NT, hNT⟩
          apply hBu (max NF NT)
          intro ω hcu
          cases (cyl_append_split u ω).mp hcu with
          | inl hf =>
            rcases hNF ω hf with ⟨n, hn, hcn⟩
            exact ⟨n, Nat.lt_of_lt_of_le hn (Nat.le_max_left _ _), hcn⟩
          | inr ht =>
            rcases hNT ω ht with ⟨n, hn, hcn⟩
            exact ⟨n, Nat.lt_of_lt_of_le hn (Nat.le_max_right _ _), hcn⟩
    -- Build an infinite chain of Bad words extending w
    let nextWord : { u : List Bool // Bad u } → { u : List Bool // Bad u } := fun p =>
      if h : (Classical.propDecidable (Bad (p.val ++ [false]))).decide = true then
        ⟨p.val ++ [false], by
          cases hd : (Classical.propDecidable (Bad (p.val ++ [false]))) with
          | isTrue ht => exact ht
          | isFalse hf => rw [hd] at h; exact Bool.noConfusion h⟩
      else
        ⟨p.val ++ [true], (hBad_step p.val p.property).elim (fun hbf => by
          have : (Classical.propDecidable (Bad (p.val ++ [false]))).decide = true := by
            cases hd : (Classical.propDecidable (Bad (p.val ++ [false]))) with
            | isTrue _ => rfl
            | isFalse hf => exact absurd hbf hf
          exact absurd this h) id⟩
    let chain : Nat → { u : List Bool // Bad u } := fun k => Nat.rec ⟨w, hBad_w⟩ (fun _ cur => nextWord cur) k
    have hchain_len : ∀ k, (chain k).val.length = w.length + k := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        have hstep : (chain (m + 1)).val = (nextWord (chain m)).val := rfl
        rw [hstep]
        dsimp only [nextWord]
        split <;> simp [ih, Nat.add_assoc]
    have hchain_ext : ∀ k i (hi : i < (chain k).val.length),
        (chain (k + 1)).val[i]'(by rw [hchain_len (k + 1)]; rw [hchain_len k] at hi; omega) = (chain k).val[i] := by
      intro k i hi
      have hstep : (chain (k + 1)).val = (nextWord (chain k)).val := rfl
      have hsub : ∀ (v : List Bool) (hv : v = (nextWord (chain k)).val) (hv_len : i < v.length),
          v[i]'hv_len = (chain k).val[i]'hi := by
        intro v hv hv_len
        subst hv
        dsimp only [nextWord]
        split
        · exact List.getElem_append_left hi
        · exact List.getElem_append_left hi
      exact hsub (chain (k + 1)).val hstep _
    have hchain_mono : ∀ k1 k2 (hle : k1 ≤ k2), ∀ i (hi : i < (chain k1).val.length),
        (chain k2).val[i]'(by rw [hchain_len k2]; rw [hchain_len k1] at hi; omega) = (chain k1).val[i] := by
      intro k1 k2 hle
      induction hle with
      | refl => intro i hi; rfl
      | @step m hm ih =>
        intro i hi
        have hi_m : i < (chain m).val.length := by
          have h1 := hchain_len m; have h2 := hchain_len k1
          have hkm : k1 ≤ m := hm
          omega
        rw [hchain_ext m i hi_m, ih i hi]
    let ω0 : Omega := fun i => (chain (i + 1)).val[i]'(by rw [hchain_len (i + 1)]; omega)
    have hω0_in : ∀ k, Cyl (chain k).val ω0 := by
      intro k i hi
      change (chain (i + 1)).val[i]'_ = (chain k).val[i]
      cases Nat.le_total (i + 1) k with
      | inl hle => exact (hchain_mono (i + 1) k hle i (by rw [hchain_len (i + 1)]; omega)).symm
      | inr hge => exact hchain_mono k (i + 1) hge i hi
    have hω0_w : Cyl w ω0 := hω0_in 0
    rcases hcov ω0 hω0_w with ⟨n, hn⟩
    cases hcn : cov n with
    | none => rw [hcn] at hn; exact hn
    | some v =>
      rw [hcn] at hn
      -- Take k = v.length; then chain k has length w.length + v.length ≥ v.length, so Cyl (chain k) ⊆ Cyl v!
      apply (chain v.length).property (n + 1)
      intro ω hω
      refine ⟨n, by omega, ?_⟩
      rw [hcn]
      intro i hi
      have hi_c : i < (chain v.length).val.length := by rw [hchain_len]; omega
      have h1 : ω i = (chain v.length).val[i]'hi_c := hω i hi_c
      have h2 : ω0 i = (chain v.length).val[i]'hi_c := hω0_in v.length i hi_c
      have h3 : ω0 i = v[i]'hi := hn i hi
      rw [h1, ← h2, h3]

-- Counting extensions of length L for finite cylinder covers
private def wordOfNat (L : Nat) (idx : Nat) : List Bool :=
  match L with
  | 0 => []
  | L' + 1 => ((idx % 2) == 1) :: wordOfNat L' (idx / 2)

private theorem wordOfNat_length (L idx : Nat) : (wordOfNat L idx).length = L := by
  induction L generalizing idx with
  | zero => rfl
  | succ L' ih => simp [wordOfNat, ih]

private def padWord (u : List Bool) : Omega :=
  fun i => if h : i < u.length then u[i] else false

private theorem padWord_in_cyl (u : List Bool) : Cyl u (padWord u) := by
  intro i hi; unfold padWord; simp [hi]

-- Count how many words of length L (encoded as idx < 2^L) satisfy Cyl u (padWord (wordOfNat L idx))
private def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

private theorem natSum_add (f g : Nat → Nat) (n : Nat) :
    natSum (fun i => f i + g i) n = natSum f n + natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natSum, ih]; omega

private theorem natSum_mono {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [natSum]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem natSum_swap (f : Nat → Nat → Nat) (M N : Nat) :
    natSum (fun i => natSum (fun j => f i j) N) M =
    natSum (fun j => natSum (fun i => f i j) M) N := by
  induction M with
  | zero =>
    have h0 : ∀ k, natSum (fun _ => 0) k = 0 := by
      intro k; induction k with | zero => rfl | succ r ihr => simp [natSum, ihr]
    simp [natSum, h0]
  | succ m ih =>
    simp only [natSum, ih, natSum_add]

private theorem ofNat_natSum (f : Nat → Nat) (n : Nat) :
    R.ofNat (natSum f n) = realSum (fun i => R.ofNat (f i)) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natSum, realSum, R.ofNat_add, ih]

-- Check if prefix u matches wordOfNat L idx
private def matchesPrefix (u : List Bool) (v : List Bool) : Bool :=
  match u, v with
  | [], _ => true
  | _ :: _, [] => false
  | a :: u', b :: v' => (a == b) && matchesPrefix u' v'

private theorem matchesPrefix_iff (u v : List Bool) (h : u.length ≤ v.length) :
    matchesPrefix u v = true ↔ ∀ (i : Nat) (hi : i < u.length), v[i]'(Nat.lt_of_lt_of_le hi h) = u[i] := by
  induction u generalizing v with
  | nil => simp [matchesPrefix]
  | cons a u' ih =>
    cases v with
    | nil => simp at h
    | cons b v' =>
      simp only [matchesPrefix, Bool.and_eq_true, beq_iff_eq]
      have h' : u'.length ≤ v'.length := by simp at h; omega
      rw [ih v' h']
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => simp [hab]
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hrest j (by simp at hi; omega)
      · intro hall
        refine ⟨(hall 0 (by simp)).symm, fun j hj => ?_⟩
        exact hall (j + 1) (by simp; omega)

private theorem count_matchesPrefix (L : Nat) (u : List Bool) (h : u.length ≤ L) :
    natSum (fun idx => if matchesPrefix u (wordOfNat L idx) then 1 else 0) (2 ^ L) = 2 ^ (L - u.length) := by
  induction L generalizing u with
  | zero =>
    have hu : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst hu; decide
  | succ L' ih =>
    cases u with
    | nil =>
      have h1 : ∀ idx, (if matchesPrefix [] (wordOfNat (L' + 1) idx) then 1 else 0) = 1 := fun _ => rfl
      have hsum1 : ∀ m, natSum (fun _ => 1) m = m := by
        intro m; induction m with | zero => rfl | succ r ihr => simp [natSum, ihr]
      have heq : (fun idx => if matchesPrefix [] (wordOfNat (L' + 1) idx) then 1 else 0) = fun _ => 1 :=
        funext h1
      rw [heq, hsum1]; simp
    | cons a u' =>
      have hu' : u'.length ≤ L' := by simp at h; omega
      -- Split sum over 2^(L'+1) = 2 * 2^L' into even (2*j) and odd (2*j + 1)
      have hsplit : ∀ (g : Nat → Nat) (m : Nat),
          natSum g (2 * m) = natSum (fun j => g (2 * j)) m + natSum (fun j => g (2 * j + 1)) m := by
        intro g m
        induction m with
        | zero => rfl
        | succ k ihk =>
          have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
          rw [h2, natSum, natSum, ihk, natSum, natSum]; omega
      have hpow : 2 ^ (L' + 1) = 2 * 2 ^ L' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, hsplit]
      have hbit0 : ∀ j, ((2 * j) % 2 == 1) = false := fun j => by
        have : (2 * j) % 2 = 0 := by omega
        simp [this]
      have hbit1 : ∀ j, ((2 * j + 1) % 2 == 1) = true := fun j => by
        have : (2 * j + 1) % 2 = 1 := by omega
        simp [this]
      have hdiv0 : ∀ j, (2 * j) / 2 = j := fun j => by omega
      have hdiv1 : ∀ j, (2 * j + 1) / 2 = j := fun j => by omega
      have hsum0 : ∀ m, natSum (fun _ => 0) m = 0 := by
        intro m; induction m with | zero => rfl | succ r ihr => simp [natSum, ihr]
      cases a with
      | false =>
        have e0 : (fun j => if matchesPrefix (false :: u') (wordOfNat (L' + 1) (2 * j)) then 1 else 0) =
                  (fun j => if matchesPrefix u' (wordOfNat L' j) then 1 else 0) := by
          funext j; simp [wordOfNat, matchesPrefix, hbit0, hdiv0]
        have e1 : (fun j => if matchesPrefix (false :: u') (wordOfNat (L' + 1) (2 * j + 1)) then 1 else 0) =
                  fun _ => 0 := by
          funext j; simp [wordOfNat, matchesPrefix, hbit1]
        rw [e0, e1, hsum0, Nat.add_zero, ih u' hu']
        simp
      | true =>
        have e0 : (fun j => if matchesPrefix (true :: u') (wordOfNat (L' + 1) (2 * j)) then 1 else 0) =
                  fun _ => 0 := by
          funext j; simp [wordOfNat, matchesPrefix, hbit0]
        have e1 : (fun j => if matchesPrefix (true :: u') (wordOfNat (L' + 1) (2 * j + 1)) then 1 else 0) =
                  (fun j => if matchesPrefix u' (wordOfNat L' j) then 1 else 0) := by
          funext j; simp [wordOfNat, matchesPrefix, hbit1, hdiv1]
        rw [e0, e1, hsum0, Nat.zero_add, ih u' hu']
        simp

/-- Exact measure of a cylinder set: `m(Cyl w) = (1/2)^|w|`. -/
theorem mStar_cyl (w : List Bool) : mStar (Cyl w) = R.halfPow w.length := by
  apply R.le_antisymm
  · apply mStar_le_of_cover
    refine ⟨fun n => match n with | 0 => some w | _ + 1 => none,
      fun ω hw => ⟨0, hw⟩, fun N => ?_⟩
    cases N with
    | zero => exact R.halfPow_nonneg w.length
    | succ m =>
      rw [realSum_single _ 0 (fun i hi => by cases i with | zero => exact absurd rfl hi | succ _ => rfl) (m + 1) (Nat.zero_lt_succ m)]
      exact R.le_refl _
  · apply R.le_sInf
    rintro M ⟨cov, hcov, hM⟩
    rcases cyl_compact w cov hcov with ⟨N, hN⟩
    let optLen : Option (List Bool) → Nat | none => 0 | some u => u.length
    let maxLen : Nat → Nat := fun k => Nat.rec w.length (fun i cur => max cur (optLen (cov i))) k
    have hLw_all : ∀ k, w.length ≤ maxLen k := fun k => by
      induction k with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
    have hLw : w.length ≤ maxLen N := hLw_all N
    have hLn_all : ∀ k n, n < k → optLen (cov n) ≤ maxLen k := fun k => by
      induction k with
      | zero => intro n hn; omega
      | succ j ih =>
        intro n hn
        cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with
        | inl hlt => exact Nat.le_trans (ih n hlt) (Nat.le_max_left _ _)
        | inr heq => subst heq; exact Nat.le_max_right _ _
    have hLn : ∀ n, n < N → optLen (cov n) ≤ maxLen N := hLn_all N
    let L := maxLen N
    let ind : Nat → Nat → Nat := fun n idx =>
      match cov n with
      | none => 0
      | some u => if matchesPrefix u (wordOfNat L idx) then 1 else 0
    have hpoint : ∀ idx, idx < 2 ^ L →
        (if matchesPrefix w (wordOfNat L idx) then 1 else 0) ≤ natSum (fun n => ind n idx) N := by
      intro idx _
      split
      · rename_i hmw
        have hcylw : Cyl w (padWord (wordOfNat L idx)) := by
          intro i hi
          have hle : w.length ≤ (wordOfNat L idx).length := by rw [wordOfNat_length]; exact hLw
          have h1 := (matchesPrefix_iff w (wordOfNat L idx) hle).mp hmw i hi
          unfold padWord
          have hi2 : i < (wordOfNat L idx).length := Nat.lt_of_lt_of_le hi hle
          simp [hi2, h1]
        rcases hN (padWord (wordOfNat L idx)) hcylw with ⟨n0, hn0, hc0⟩
        cases hcn : cov n0 with
        | none => rw [hcn] at hc0; exact False.elim hc0
        | some u =>
          rw [hcn] at hc0
          have huL : u.length ≤ (wordOfNat L idx).length := by
            rw [wordOfNat_length]; have := hLn n0 hn0; simp [optLen, hcn] at this; exact this
          have hmu : matchesPrefix u (wordOfNat L idx) = true := by
            apply (matchesPrefix_iff u (wordOfNat L idx) huL).mpr
            intro i hi
            have h1 := hc0 i hi
            unfold padWord at h1
            have hi2 : i < (wordOfNat L idx).length := Nat.lt_of_lt_of_le hi huL
            simp [hi2] at h1; exact h1
          have hind1 : ind n0 idx = 1 := by simp [ind, hcn, hmu]
          have hle_sum : ∀ k, n0 < k → ind n0 idx ≤ natSum (fun n => ind n idx) k := by
            intro k hk
            induction k with
            | zero => omega
            | succ m ihm =>
              simp only [natSum]
              cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with
              | inl hlt => have := ihm hlt; omega
              | inr heq => subst heq; omega
          have := hle_sum N hn0; omega
      · exact Nat.zero_le _
    have hcount : 2 ^ (L - w.length) ≤ natSum (fun n => natSum (fun idx => ind n idx) (2 ^ L)) N := by
      rw [← count_matchesPrefix L w hLw, ← natSum_swap]
      exact natSum_mono hpoint
    have hreal : R.ofNat (2 ^ (L - w.length)) ≤
        realSum (fun n => R.ofNat (natSum (fun idx => ind n idx) (2 ^ L))) N := by
      rw [← ofNat_natSum]
      exact R.ofNat_le_of_le hcount
    have hmul := R.mul_le_mul_of_nonneg_left hreal (R.halfPow_nonneg L)
    rw [← realSum_mul_left] at hmul
    have hLHS : R.halfPow L * R.ofNat (2 ^ (L - w.length)) = R.halfPow w.length := by
      have hL_eq : L = w.length + (L - w.length) := by omega
      calc R.halfPow L * R.ofNat (2 ^ (L - w.length))
          = R.halfPow (w.length + (L - w.length)) * R.ofNat (2 ^ (L - w.length)) := by rw [← hL_eq]
        _ = R.halfPow w.length * R.halfPow (L - w.length) * R.ofNat (2 ^ (L - w.length)) := by rw [R.halfPow_add]
        _ = R.halfPow w.length * (R.ofNat (2 ^ (L - w.length)) * R.halfPow (L - w.length)) := by
              rw [R.mul_assoc, R.mul_comm (R.halfPow (L - w.length))]
        _ = R.halfPow w.length * 1 := by rw [R.ofNat_pow2_mul_halfPow]
        _ = R.halfPow w.length := R.mul_one _
    have hRHS : ∀ n, n < N →
        R.halfPow L * R.ofNat (natSum (fun idx => ind n idx) (2 ^ L)) = optWeight (cov n) := by
      intro n hn
      cases hcn : cov n with
      | none =>
        have hind0 : (fun idx => ind n idx) = fun _ => 0 := by funext idx; simp [ind, hcn]
        have h0 : ∀ m, natSum (fun _ => 0) m = 0 := by
          intro m; induction m with | zero => rfl | succ r ihr => simp [natSum, ihr]
        rw [hind0, h0]
        change R.halfPow L * 0 = 0
        exact R.mul_zero _
      | some u =>
        have huL : u.length ≤ L := by have := hLn n hn; simp [optLen, hcn] at this; exact this
        have hindU : (fun idx => ind n idx) = fun idx => if matchesPrefix u (wordOfNat L idx) then 1 else 0 := by
          funext idx; simp [ind, hcn]
        rw [hindU, count_matchesPrefix L u huL]
        have hL_eq : L = u.length + (L - u.length) := by omega
        change R.halfPow L * R.ofNat (2 ^ (L - u.length)) = R.halfPow u.length
        calc R.halfPow L * R.ofNat (2 ^ (L - u.length))
            = R.halfPow (u.length + (L - u.length)) * R.ofNat (2 ^ (L - u.length)) := by rw [← hL_eq]
          _ = R.halfPow u.length * R.halfPow (L - u.length) * R.ofNat (2 ^ (L - u.length)) := by rw [R.halfPow_add]
          _ = R.halfPow u.length * (R.ofNat (2 ^ (L - u.length)) * R.halfPow (L - u.length)) := by
                rw [R.mul_assoc, R.mul_comm (R.halfPow (L - u.length))]
          _ = R.halfPow u.length * 1 := by rw [R.ofNat_pow2_mul_halfPow]
          _ = R.halfPow u.length := R.mul_one _
    have hsum_eq : realSum (fun n => R.halfPow L * R.ofNat (natSum (fun idx => ind n idx) (2 ^ L))) N =
                   realSum (fun n => optWeight (cov n)) N := by
      have haux : ∀ k, k ≤ N →
          realSum (fun n => R.halfPow L * R.ofNat (natSum (fun idx => ind n idx) (2 ^ L))) k =
          realSum (fun n => optWeight (cov n)) k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [realSum, ihm (by omega), hRHS m (by omega)]
      exact haux N (Nat.le_refl N)
    rw [hLHS, hsum_eq] at hmul
    exact R.le_trans hmul (hM N)

/-! ## Section 5: Walsh Functions and the Counterexample Vector Measure `μ : cantorSigma → C0` -/

/-- `walshBit d n ω` computes the XOR of `ω (j + 1)` over all `j < d` with bit `j` of `n` equal to 1. -/
def walshBit : Nat → Nat → Omega → Bool
  | 0, _, _ => false
  | d + 1, n, ω =>
    let cur := if (n / (2 ^ d)) % 2 == 1 then ω (d + 1) else false
    xor cur (walshBit d n ω)

/-- Walsh sign `w_n(ω) ∈ {false (+1), true (-1)}` on bits `ω 1, ω 2, ...`. -/
def walshSign (n : Nat) (ω : Omega) : Bool := walshBit n n ω

theorem walshBit_eq_of_lt_pow2 {d1 d2 n : Nat} (h1 : n < 2 ^ d1) (h2 : d1 ≤ d2) (ω : Omega) :
    walshBit d2 n ω = walshBit d1 n ω := by
  induction h2 with
  | refl => rfl
  | @step m hm ih =>
    simp only [walshBit]
    have hlt : n < 2 ^ m := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hm)
    have hdiv : n / (2 ^ m) = 0 := Nat.div_eq_of_lt hlt
    simp [hdiv, ih]

theorem walshSign_eq_walshBit {d n : Nat} (h : n < 2 ^ d) (ω : Omega) :
    walshSign n ω = walshBit d n ω := by
  unfold walshSign
  cases Nat.le_total d n with
  | inl hdn => exact walshBit_eq_of_lt_pow2 h hdn ω
  | inr hnd =>
    have hn : n < 2 ^ n := R.lt_pow2 n
    exact (walshBit_eq_of_lt_pow2 hn hnd ω).symm

theorem walshBit_zero (d : Nat) (ω : Omega) : walshBit d 0 ω = false := by
  induction d with
  | zero => rfl
  | succ k ih => simp [walshBit, ih]

theorem walshSign_zero (ω : Omega) : walshSign 0 ω = false := rfl

theorem walshSign_one (ω : Omega) : walshSign 1 ω = ω 1 := by
  unfold walshSign walshBit
  cases ω 1 <;> rfl

theorem walshBit_congr {d n : Nat} {ω1 ω2 : Omega}
    (h : ∀ j, j < d → ω1 (j + 1) = ω2 (j + 1)) :
    walshBit d n ω1 = walshBit d n ω2 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [walshBit]
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem walshBit_meas (d n : Nat) : CaratheodoryMeas (fun ω => walshBit d n ω = false) := by
  induction d with
  | zero =>
    have h := meas_compl meas_empty
    intro T
    have e1 : mStar (fun ω => T ω ∧ walshBit 0 n ω = false) = mStar (fun ω => T ω ∧ ¬ False) :=
      mStar_eq_of_iff (fun _ => ⟨fun ⟨hT, _⟩ => ⟨hT, id⟩, fun ⟨hT, _⟩ => ⟨hT, rfl⟩⟩)
    have e2 : mStar (fun ω => T ω ∧ ¬ walshBit 0 n ω = false) = mStar (fun ω => T ω ∧ ¬ ¬ False) :=
      mStar_eq_of_iff (fun _ => ⟨fun ⟨_, hf⟩ => False.elim (hf rfl), fun ⟨_, hf⟩ => False.elim (hf id)⟩)
    rw [e1, e2]; exact h T
  | succ k ih =>
    cases hbit : ((n / (2 ^ k)) % 2 == 1) with
    | false =>
      have heq : ∀ ω : Omega, walshBit (k + 1) n ω = walshBit k n ω := fun ω => by
        simp [walshBit, hbit]
      intro T
      have e1 : mStar (fun ω => T ω ∧ walshBit (k + 1) n ω = false) =
                mStar (fun ω => T ω ∧ walshBit k n ω = false) :=
        mStar_eq_of_iff (fun ω => by rw [heq ω])
      have e2 : mStar (fun ω => T ω ∧ ¬ walshBit (k + 1) n ω = false) =
                mStar (fun ω => T ω ∧ ¬ walshBit k n ω = false) :=
        mStar_eq_of_iff (fun ω => by rw [heq ω])
      rw [e1, e2]; exact ih T
    | true =>
      have hxor : ∀ ω : Omega, (walshBit (k + 1) n ω = false) ↔
          ((ω (k + 1) = false ∧ walshBit k n ω = false) ∨
           (ω (k + 1) = true ∧ ¬ (walshBit k n ω = false))) := fun ω => by
        simp only [walshBit, hbit, ↓reduceIte]
        cases ω (k + 1) <;> cases walshBit k n ω <;> decide
      have hm := meas_union (meas_inter (bitSet_meas (k + 1) false) ih)
                            (meas_inter (bitSet_meas (k + 1) true) (meas_compl ih))
      intro T
      have e1 : mStar (fun ω => T ω ∧ walshBit (k + 1) n ω = false) =
                mStar (fun ω => T ω ∧ ((ω (k + 1) = false ∧ walshBit k n ω = false) ∨
                                       (ω (k + 1) = true ∧ ¬ (walshBit k n ω = false)))) :=
        mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h⟩ => ⟨hT, (hxor ω).mp h⟩, fun ⟨hT, h⟩ => ⟨hT, (hxor ω).mpr h⟩⟩)
      have e2 : mStar (fun ω => T ω ∧ ¬ walshBit (k + 1) n ω = false) =
                mStar (fun ω => T ω ∧ ¬ ((ω (k + 1) = false ∧ walshBit k n ω = false) ∨
                                         (ω (k + 1) = true ∧ ¬ (walshBit k n ω = false)))) :=
        mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h⟩ => ⟨hT, fun h2 => h ((hxor ω).mpr h2)⟩,
          fun ⟨hT, h⟩ => ⟨hT, fun h2 => h ((hxor ω).mp h2)⟩⟩)
      rw [e1, e2]; exact hm T

def WPos (n : Nat) (ω : Omega) : Prop := walshSign n ω = false
def WNeg (n : Nat) (ω : Omega) : Prop := walshSign n ω = true

theorem WPos_meas (n : Nat) : CaratheodoryMeas (WPos n) := walshBit_meas n n

theorem WNeg_meas (n : Nat) : CaratheodoryMeas (WNeg n) := by
  have h := meas_compl (WPos_meas n)
  have heq : ∀ ω : Omega, WNeg n ω ↔ ¬ WPos n ω := fun ω => by
    unfold WNeg WPos; cases walshSign n ω <;> decide
  intro T
  have e1 : mStar (fun ω => T ω ∧ WNeg n ω) = mStar (fun ω => T ω ∧ ¬ WPos n ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h⟩ => ⟨hT, (heq ω).mp h⟩, fun ⟨hT, h⟩ => ⟨hT, (heq ω).mpr h⟩⟩)
  have e2 : mStar (fun ω => T ω ∧ ¬ WNeg n ω) = mStar (fun ω => T ω ∧ ¬ ¬ WPos n ω) :=
    mStar_eq_of_iff (fun ω => ⟨fun ⟨hT, h⟩ => ⟨hT, fun h2 => h ((heq ω).mpr h2)⟩,
      fun ⟨hT, h⟩ => ⟨hT, fun h2 => h ((heq ω).mp h2)⟩⟩)
  rw [e1, e2]; exact h T

/-- Signed integral `∫_{E ∩ Ω_b} w_n dm = m(E ∩ Ω_b ∩ WPos n) - m(E ∩ Ω_b ∩ WNeg n)`. -/
noncomputable def walshInt (b : Bool) (n : Nat) (E : Omega → Prop) : R :=
  mStar (fun ω => E ω ∧ Cyl [b] ω ∧ WPos n ω) -
  mStar (fun ω => E ω ∧ Cyl [b] ω ∧ WNeg n ω)

theorem abs_walshInt_le (b : Bool) (n : Nat) (E : Omega → Prop) :
    R.abs (walshInt b n E) ≤ mStar (fun ω => E ω ∧ Cyl [b] ω) := by
  unfold walshInt
  have hp : (0 : R) ≤ mStar (fun ω => E ω ∧ Cyl [b] ω ∧ WPos n ω) := mStar_nonneg _
  have hn : (0 : R) ≤ mStar (fun ω => E ω ∧ Cyl [b] ω ∧ WNeg n ω) := mStar_nonneg _
  have hle_p : mStar (fun ω => E ω ∧ Cyl [b] ω ∧ WPos n ω) ≤ mStar (fun ω => E ω ∧ Cyl [b] ω) :=
    mStar_mono (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
  have hle_n : mStar (fun ω => E ω ∧ Cyl [b] ω ∧ WNeg n ω) ≤ mStar (fun ω => E ω ∧ Cyl [b] ω) :=
    mStar_mono (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
  apply R.abs_le.mpr
  constructor
  · have h1 := R.add_le_add hp (R.neg_le_neg hle_n)
    rwa [R.zero_add] at h1
  · have h1 := R.add_le_add hle_p (by have := R.neg_le_neg hn; rwa [R.neg_zero] at this)
    rwa [R.add_zero] at h1

theorem abs_walshInt_le_mStar (b : Bool) (n : Nat) (E : Omega → Prop) :
    R.abs (walshInt b n E) ≤ mStar E :=
  R.le_trans (abs_walshInt_le b n E) (mStar_mono (fun _ h => h.1))

theorem walshInt_disjoint_add (b : Bool) (n : Nat) {A B : Omega → Prop}
    (hA : CaratheodoryMeas A) (hdisj : ∀ ω, A ω → ¬ B ω) :
    walshInt b n (fun ω => A ω ∨ B ω) = walshInt b n A + walshInt b n B := by
  unfold walshInt
  have hp := meas_disjoint_add hA hdisj (fun ω => Cyl [b] ω ∧ WPos n ω)
  have hn := meas_disjoint_add hA hdisj (fun ω => Cyl [b] ω ∧ WNeg n ω)
  have ep0 : mStar (fun ω => (A ω ∨ B ω) ∧ Cyl [b] ω ∧ WPos n ω) =
             mStar (fun ω => (Cyl [b] ω ∧ WPos n ω) ∧ (A ω ∨ B ω)) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩)
  have ep1 : mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WPos n ω) =
             mStar (fun ω => (Cyl [b] ω ∧ WPos n ω) ∧ A ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩)
  have ep2 : mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω) =
             mStar (fun ω => (Cyl [b] ω ∧ WPos n ω) ∧ B ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩)
  have en0 : mStar (fun ω => (A ω ∨ B ω) ∧ Cyl [b] ω ∧ WNeg n ω) =
             mStar (fun ω => (Cyl [b] ω ∧ WNeg n ω) ∧ (A ω ∨ B ω)) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩)
  have en1 : mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WNeg n ω) =
             mStar (fun ω => (Cyl [b] ω ∧ WNeg n ω) ∧ A ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩)
  have en2 : mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WNeg n ω) =
             mStar (fun ω => (Cyl [b] ω ∧ WNeg n ω) ∧ B ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩)
  rw [ep0, hp, ← ep1, ← ep2, en0, hn, ← en1, ← en2]
  change (mStar _ + mStar _) + -(mStar _ + mStar _) = (mStar _ + -mStar _) + (mStar _ + -mStar _)
  rw [R.neg_add]
  calc (mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WPos n ω) + mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω)) +
       (-mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WNeg n ω) + -mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WNeg n ω))
      = mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WPos n ω) +
        (mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω) +
         (-mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WNeg n ω) + -mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WNeg n ω))) := R.add_assoc _ _ _
    _ = mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WPos n ω) +
        ((-mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WNeg n ω) + mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω)) +
         -mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WNeg n ω)) := by
          rw [← R.add_assoc (mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω)),
              R.add_comm (mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω))
                         (-mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WNeg n ω))]
    _ = mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WPos n ω) +
        (-mStar (fun ω => A ω ∧ Cyl [b] ω ∧ WNeg n ω) +
         (mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WPos n ω) + -mStar (fun ω => B ω ∧ Cyl [b] ω ∧ WNeg n ω))) := by
          rw [R.add_assoc]
    _ = _ := (R.add_assoc _ _ _).symm

/-- Raw coordinate function of the counterexample vector measure `μ : cantorSigma → c_0(ℕ)`. -/
noncomputable def counterMuCoord (E : Omega → Prop) : Nat → R
  | 0 => mStar E
  | j + 1 =>
    if j % 2 = 0 then R.halfPow (j / 2 + 1) * walshInt false (j / 2 + 1) E
    else R.halfPow (j / 2 + 1) * walshInt true (j / 2 + 1) E

theorem abs_counterMuCoord_le (E : Omega → Prop) (j : Nat) :
    R.abs (counterMuCoord E j) ≤ mStar E := by
  cases j with
  | zero =>
    change R.abs (mStar E) ≤ mStar E
    rw [R.abs_of_nonneg (mStar_nonneg E)]; exact R.le_refl _
  | succ j' =>
    simp only [counterMuCoord]
    split
    · rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg _)]
      have h1 : R.halfPow (j' / 2 + 1) ≤ 1 := R.halfPow_le_of_le (Nat.zero_le _)
      have h2 := R.mul_le_mul_of_nonneg_left (abs_walshInt_le_mStar false (j' / 2 + 1) E) (R.halfPow_nonneg (j' / 2 + 1))
      have h3 := R.mul_le_mul_of_nonneg_right h1 (mStar_nonneg E)
      rw [R.one_mul] at h3
      exact R.le_trans h2 h3
    · rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg _)]
      have h1 : R.halfPow (j' / 2 + 1) ≤ 1 := R.halfPow_le_of_le (Nat.zero_le _)
      have h2 := R.mul_le_mul_of_nonneg_left (abs_walshInt_le_mStar true (j' / 2 + 1) E) (R.halfPow_nonneg (j' / 2 + 1))
      have h3 := R.mul_le_mul_of_nonneg_right h1 (mStar_nonneg E)
      rw [R.one_mul] at h3
      exact R.le_trans h2 h3

/-- Value of the counterexample vector measure in `c_0(ℕ)`. -/
noncomputable def counterMuVal (E : Omega → Prop) : C0 where
  val := counterMuCoord E
  tendsto_zero ε hε := by
    rcases R.exists_halfPow_lt hε with ⟨K, hK⟩
    refine ⟨2 * K + 1, fun j hj => ?_⟩
    cases j with
    | zero => omega
    | succ j' =>
      have hk : K ≤ j' / 2 + 1 := by omega
      have hpow : R.halfPow (j' / 2 + 1) ≤ R.halfPow K := R.halfPow_le_of_le hk
      simp only [counterMuCoord]
      split
      · rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg _)]
        have h1 : R.abs (walshInt false (j' / 2 + 1) E) ≤ 1 :=
          R.le_trans (abs_walshInt_le_mStar _ _ _) (mStar_le_one E)
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.halfPow_nonneg (j' / 2 + 1))
        rw [R.mul_one] at h2
        exact R.lt_of_le_of_lt (R.le_trans h2 hpow) hK
      · rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg _)]
        have h1 : R.abs (walshInt true (j' / 2 + 1) E) ≤ 1 :=
          R.le_trans (abs_walshInt_le_mStar _ _ _) (mStar_le_one E)
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.halfPow_nonneg (j' / 2 + 1))
        rw [R.mul_one] at h2
        exact R.lt_of_le_of_lt (R.le_trans h2 hpow) hK

theorem norm_counterMuVal_le (E : Omega → Prop) : C0.norm (counterMuVal E) ≤ mStar E :=
  C0.norm_le_of_forall (abs_counterMuCoord_le E)

theorem counterMuVal_empty : counterMuVal (fun _ => False) = C0.zero := by
  apply (C0.norm_eq_zero _).mp
  apply R.le_antisymm _ (C0.norm_nonneg _)
  rw [← mStar_empty]
  exact norm_counterMuVal_le _

theorem counterMuVal_eq_of_iff {A B : Omega → Prop} (h : ∀ ω, A ω ↔ B ω) :
    counterMuVal A = counterMuVal B := by
  apply C0.ext; intro j
  cases j with
  | zero => exact mStar_eq_of_iff h
  | succ j' =>
    change counterMuCoord A (j' + 1) = counterMuCoord B (j' + 1)
    simp only [counterMuCoord]
    split
    · congr 1; unfold walshInt; congr 1
      · exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2⟩ => ⟨(h ω).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h ω).mpr h1, h2⟩⟩)
      · exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2⟩ => ⟨(h ω).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h ω).mpr h1, h2⟩⟩)
    · congr 1; unfold walshInt; congr 1
      · exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2⟩ => ⟨(h ω).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h ω).mpr h1, h2⟩⟩)
      · exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2⟩ => ⟨(h ω).mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h ω).mpr h1, h2⟩⟩)

theorem counterMuVal_disjoint_add {A B : Omega → Prop} (hA : CaratheodoryMeas A)
    (hdisj : ∀ ω, A ω → ¬ B ω) :
    counterMuVal (fun ω => A ω ∨ B ω) = C0.add (counterMuVal A) (counterMuVal B) := by
  apply C0.ext; intro j
  cases j with
  | zero =>
    change mStar (fun ω => A ω ∨ B ω) = mStar A + mStar B
    exact meas_disjoint_union_add hA hdisj
  | succ j' =>
    change counterMuCoord (fun ω => A ω ∨ B ω) (j' + 1) =
           counterMuCoord A (j' + 1) + counterMuCoord B (j' + 1)
    simp only [counterMuCoord]
    split
    · rw [walshInt_disjoint_add false (j' / 2 + 1) hA hdisj, R.mul_add]
    · rw [walshInt_disjoint_add true (j' / 2 + 1) hA hdisj, R.mul_add]

theorem counterMuVal_finUnion (A : Nat → (Omega → Prop)) (hA : ∀ k, CaratheodoryMeas (A k))
    (hdisj : PairwiseDisjoint A) (n : Nat) :
    vecSum C0.banachSpace (fun k => counterMuVal (A k)) n = counterMuVal (finUnion A n) := by
  induction n with
  | zero => exact counterMuVal_empty.symm
  | succ k ih =>
    change C0.add (vecSum C0.banachSpace (fun k => counterMuVal (A k)) k) (counterMuVal (A k)) =
           counterMuVal (fun ω => finUnion A k ω ∨ A k ω)
    rw [ih, ← counterMuVal_disjoint_add (finUnion_meas A hA k)]
    intro ω hfin hAk
    rcases (finUnion_iff A k ω).mp hfin with ⟨i, hik, hAi⟩
    exact hdisj i k ω (by omega) hAi hAk

/-- The counterexample vector measure `μ : cantorSigma → c_0(ℕ)`. -/
noncomputable def counterMu : VectorMeasure cantorSigma C0.banachSpace where
  val := counterMuVal
  val_empty := counterMuVal_empty
  countably_additive A hA hdisj ε hε := by
    have hconv := (meas_iUnion_disjoint A hA hdisj).2 (fun _ => True) ε hε
    rcases hconv with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [counterMuVal_finUnion A hA hdisj n]
    let U : Omega → Prop := fun ω => ∃ k, A k ω
    let F : Omega → Prop := finUnion A n
    let Rest : Omega → Prop := fun ω => U ω ∧ ¬ F ω
    have hF_meas : CaratheodoryMeas F := finUnion_meas A hA n
    have hsplit : counterMuVal U = C0.add (counterMuVal F) (counterMuVal Rest) := by
      have hU_eq : counterMuVal U = counterMuVal (fun ω => F ω ∨ Rest ω) := by
        apply counterMuVal_eq_of_iff
        intro ω
        constructor
        · intro hU
          cases Classical.em (F ω) with
          | inl hF => exact Or.inl hF
          | inr hnF => exact Or.inr ⟨hU, hnF⟩
        · rintro (hF | ⟨hU, _⟩)
          · rcases (finUnion_iff A n ω).mp hF with ⟨k, _, hAk⟩; exact ⟨k, hAk⟩
          · exact hU
      rw [hU_eq]
      exact counterMuVal_disjoint_add hF_meas (fun _ hF hR => hR.2 hF)
    have hdiff : C0.add (counterMuVal U) (C0.neg (counterMuVal F)) = counterMuVal Rest := by
      rw [hsplit]
      apply C0.ext; intro j
      change ((counterMuVal F).val j + (counterMuVal Rest).val j) + -((counterMuVal F).val j) = (counterMuVal Rest).val j
      rw [R.add_comm ((counterMuVal F).val j), R.add_assoc, R.add_neg_cancel, R.add_zero]
    change C0.norm (C0.add (counterMuVal U) (C0.neg (counterMuVal F))) < ε
    rw [hdiff]
    have hm_split : mStar U = mStar F + mStar Rest := by
      have h1 := hF_meas U
      have e1 : mStar (fun ω => U ω ∧ F ω) = mStar F :=
        mStar_eq_of_iff (fun ω => ⟨fun h => h.2, fun hF =>
          let ⟨k, _, hAk⟩ := (finUnion_iff A n ω).mp hF; ⟨⟨k, hAk⟩, hF⟩⟩)
      rwa [e1] at h1
    have hF_sum : mStar F = realSum (fun k => mStar (A k)) n := by
      have h1 := meas_disjoint_finUnion A hA hdisj (fun _ => True) n
      have e0 : mStar (fun ω => True ∧ finUnion A n ω) = mStar F :=
        mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
      have e1 : (fun k => mStar (fun ω => True ∧ A k ω)) = (fun k => mStar (A k)) := by
        funext k; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
      rwa [e0, e1] at h1
    have hRest_eq : mStar Rest = mStar U - realSum (fun k => mStar (A k)) n := by
      rw [← hF_sum, hm_split]
      change mStar Rest = (mStar F + mStar Rest) + -mStar F
      rw [R.add_comm (mStar F) (mStar Rest), R.add_assoc, R.add_neg_cancel, R.add_zero]
    have hlt := hN n hn
    have eU : mStar (fun ω => True ∧ ∃ k, A k ω) = mStar U :=
      mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
    have eA : (fun k => mStar (fun ω => True ∧ A k ω)) = (fun k => mStar (A k)) := by
      funext k; exact mStar_eq_of_iff (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)
    rw [eU, eA, ← hRest_eq] at hlt
    exact R.lt_of_le_of_lt (norm_counterMuVal_le Rest) hlt

/-- `counterMu` is nonatomic. -/
theorem counterMu_nonatomic : IsNonatomic counterMu := by
  intro A hA hAne
  have hm_pos : (0 : R) < mStar A := by
    apply R.lt_iff_le_and_ne.mpr
    refine ⟨mStar_nonneg A, fun h0 => hAne ?_⟩
    apply (C0.norm_eq_zero _).mp
    apply R.le_antisymm _ (C0.norm_nonneg _)
    rw [h0]
    exact norm_counterMuVal_le A
  -- Suppose for contradiction that for every cylinder `Cyl w`, either m(A ∩ Cyl w) = 0 or m(A ∩ Cyl w) = m(A)
  cases Classical.em (∃ w : List Bool, (0 : R) < mStar (fun ω => A ω ∧ Cyl w ω) ∧
      mStar (fun ω => A ω ∧ Cyl w ω) < mStar A) with
  | inl hex =>
    rcases hex with ⟨w, hpos, hlt⟩
    let C : Omega → Prop := fun ω => A ω ∧ Cyl w ω
    refine ⟨C, meas_inter hA (cyl_meas w), fun _ h => h.1, ?_, ?_⟩
    · intro h0
      have hcoord0 : (counterMuVal C).val 0 = (0 : R) := by
        have := congrArg (fun x : C0 => x.val 0) h0; exact this
      change mStar C = 0 at hcoord0
      exact (R.lt_iff_le_and_ne.mp hpos).2 hcoord0.symm
    · intro h0
      have hcoord0 : (counterMuVal (fun ω => A ω ∧ ¬ C ω)).val 0 = (0 : R) := by
        have := congrArg (fun x : C0 => x.val 0) h0; exact this
      change mStar (fun ω => A ω ∧ ¬ C ω) = 0 at hcoord0
      have hsplit := cyl_meas w A
      have e1 : mStar (fun ω => A ω ∧ ¬ C ω) = mStar (fun ω => A ω ∧ ¬ Cyl w ω) :=
        mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hc => h2 ⟨h1, hc⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, hc⟩ => h2 hc⟩⟩)
      rw [e1] at hcoord0
      rw [hcoord0, R.add_zero] at hsplit
      exact (R.lt_iff_le_and_ne.mp hlt).2 hsplit.symm
  | inr hno =>
    exfalso
    have hstep : ∀ k : Nat, ∃ w : List Bool, w.length = k ∧ mStar (fun ω => A ω ∧ Cyl w ω) = mStar A := by
      intro k
      induction k with
      | zero =>
        refine ⟨[], rfl, mStar_eq_of_iff (fun ω => ⟨fun h => h.1, fun h => ⟨h, cyl_nil ω⟩⟩)⟩
      | succ m ih =>
        rcases ih with ⟨w, hwlen, hwm⟩
        have hsplit : mStar (fun ω => A ω ∧ Cyl w ω) =
            mStar (fun ω => A ω ∧ Cyl (w ++ [false]) ω) + mStar (fun ω => A ω ∧ Cyl (w ++ [true]) ω) := by
          have hd := @meas_disjoint_add (Cyl (w ++ [false])) (Cyl (w ++ [true])) (cyl_meas (w ++ [false]))
            (fun ω hf ht => by
              have h1 := hf w.length (by simp)
              have h2 := ht w.length (by simp)
              have e1 : (w ++ [false])[w.length]'(by simp) = false := by
                rw [List.getElem_append_right (Nat.le_refl _)]; simp
              have e2 : (w ++ [true])[w.length]'(by simp) = true := by
                rw [List.getElem_append_right (Nat.le_refl _)]; simp
              rw [e1] at h1; rw [e2] at h2; rw [h1] at h2; exact Bool.noConfusion h2) A
          have e0 : mStar (fun ω => A ω ∧ Cyl w ω) =
                    mStar (fun ω => A ω ∧ (Cyl (w ++ [false]) ω ∨ Cyl (w ++ [true]) ω)) :=
            mStar_eq_of_iff (fun ω => ⟨fun ⟨ha, hc⟩ => ⟨ha, (cyl_append_split w ω).mp hc⟩,
              fun ⟨ha, hc⟩ => ⟨ha, (cyl_append_split w ω).mpr hc⟩⟩)
          rw [e0]; exact hd
        rw [hwm] at hsplit
        have h0orA : ∀ u : List Bool, mStar (fun ω => A ω ∧ Cyl u ω) = 0 ∨ mStar (fun ω => A ω ∧ Cyl u ω) = mStar A := by
          intro u
          have hle : mStar (fun ω => A ω ∧ Cyl u ω) ≤ mStar A := mStar_mono (fun _ h => h.1)
          have hge : 0 ≤ mStar (fun ω => A ω ∧ Cyl u ω) := mStar_nonneg _
          cases Classical.em (mStar (fun ω => A ω ∧ Cyl u ω) = 0) with
          | inl h0 => exact Or.inl h0
          | inr hne0 =>
            cases Classical.em (mStar (fun ω => A ω ∧ Cyl u ω) = mStar A) with
            | inl hA' => exact Or.inr hA'
            | inr hneA =>
              exfalso; apply hno
              exact ⟨u, R.lt_iff_le_and_ne.mpr ⟨hge, fun e => hne0 e.symm⟩,
                        R.lt_iff_le_and_ne.mpr ⟨hle, hneA⟩⟩
        cases h0orA (w ++ [false]) with
        | inr hF => exact ⟨w ++ [false], by simp [hwlen], hF⟩
        | inl hF0 =>
          rw [hF0, R.zero_add] at hsplit
          exact ⟨w ++ [true], by simp [hwlen], hsplit.symm⟩
    rcases R.exists_halfPow_lt hm_pos with ⟨k, hk⟩
    rcases hstep k with ⟨w, hwlen, hwm⟩
    have hle : mStar A ≤ R.halfPow k := by
      rw [← hwm, ← hwlen, ← mStar_cyl w]
      exact mStar_mono (fun _ h => h.2)
    exact R.not_lt_of_ge hle hk

/-! ### Section 5b: `counterMu` is a Liapunov Measure (`InClosure (Range counterMu)` is Convex) -/

private def natOfOmega : Nat → Omega → Nat
  | 0, _ => 0
  | L + 1, ω => (if ω 0 then 1 else 0) + 2 * natOfOmega L (fun i => ω (i + 1))

private theorem natOfOmega_lt (L : Nat) (ω : Omega) : natOfOmega L ω < 2 ^ L := by
  induction L generalizing ω with
  | zero => exact Nat.zero_lt_one
  | succ L' ih =>
    simp only [natOfOmega, Nat.pow_succ]
    have h := ih (fun i => ω (i + 1))
    cases ω 0 <;> simp <;> omega

private theorem wordOfNat_natOfOmega (L : Nat) (ω : Omega) :
    Cyl (wordOfNat L (natOfOmega L ω)) ω := by
  induction L generalizing ω with
  | zero => exact cyl_nil ω
  | succ L' ih =>
    intro i hi
    simp only [wordOfNat, natOfOmega]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      cases h0 : ω 0 <;> simp <;> omega
    | succ j =>
      simp only [List.getElem_cons_succ]
      have hdiv : ((if ω 0 then 1 else 0) + 2 * natOfOmega L' (fun i => ω (i + 1))) / 2 =
                  natOfOmega L' (fun i => ω (i + 1)) := by
        cases ω 0 <;> simp <;> omega
      have hj : j < (wordOfNat L' (natOfOmega L' (fun i => ω (i + 1)))).length := by
        rw [wordOfNat_length]; rw [wordOfNat_length] at hi; omega
      have hres := ih (fun i => ω (i + 1)) j hj
      simpa [hdiv] using hres

private theorem wordOfNat_inj {L i j : Nat} (hi : i < 2 ^ L) (hj : j < 2 ^ L)
    (heq : wordOfNat L i = wordOfNat L j) : i = j := by
  induction L generalizing i j with
  | zero => omega
  | succ L' ih =>
    simp only [wordOfNat, List.cons.injEq] at heq
    rw [Nat.pow_succ] at hi hj
    have hdiv := ih (i := i / 2) (j := j / 2) (by omega) (by omega) heq.2
    have hmod : i % 2 = j % 2 := by
      have hm := heq.1
      cases h1 : i % 2 with
      | zero =>
        cases h2 : j % 2 with
        | zero => rfl
        | succ m =>
          have : j % 2 = 1 := by omega
          rw [h1, this] at hm; exact Bool.noConfusion hm
      | succ m =>
        have hi1 : i % 2 = 1 := by omega
        cases h2 : j % 2 with
        | zero => rw [hi1, h2] at hm; exact Bool.noConfusion hm
        | succ _ => omega
    omega

private theorem cyl_wordOfNat_disjoint (L : Nat) {i j : Nat} (hi : i < 2 ^ L) (hj : j < 2 ^ L)
    (hne : i ≠ j) (ω : Omega) (h1 : Cyl (wordOfNat L i) ω) (h2 : Cyl (wordOfNat L j) ω) : False := by
  apply hne
  apply wordOfNat_inj hi hj
  apply List.ext_getElem
  · rw [wordOfNat_length, wordOfNat_length]
  · intro k hk1 hk2
    rw [← h1 k hk1, ← h2 k hk2]

private theorem finUnion_cyl_partition (L : Nat) (T : Omega → Prop) :
    mStar T = realSum (fun idx => mStar (fun ω => T ω ∧ Cyl (wordOfNat L idx) ω)) (2 ^ L) := by
  let A : Nat → Omega → Prop := fun idx => if idx < 2 ^ L then Cyl (wordOfNat L idx) else fun _ => False
  have hA : ∀ idx, CaratheodoryMeas (A idx) := fun idx => by
    dsimp only [A]; split
    · exact cyl_meas _
    · exact meas_empty
  have hdisj : PairwiseDisjoint A := by
    intro i j ω hne hi hj
    dsimp only [A] at hi hj
    split at hi
    · split at hj
      · exact cyl_wordOfNat_disjoint L (by assumption) (by assumption) hne ω hi hj
      · exact hj
    · exact hi
  have hpart := meas_disjoint_finUnion A hA hdisj T (2 ^ L)
  have eL : mStar (fun ω => T ω ∧ finUnion A (2 ^ L) ω) = mStar T := by
    apply mStar_eq_of_iff; intro ω
    constructor
    · exact fun h => h.1
    · intro hT
      refine ⟨hT, (finUnion_iff A (2 ^ L) ω).mpr ⟨natOfOmega L ω, natOfOmega_lt L ω, ?_⟩⟩
      dsimp only [A]
      simp [natOfOmega_lt L ω, wordOfNat_natOfOmega L ω]
  rw [eL] at hpart
  rw [hpart]
  have haux : ∀ k, k ≤ 2 ^ L →
      realSum (fun idx => mStar (fun ω => T ω ∧ A idx ω)) k =
      realSum (fun idx => mStar (fun ω => T ω ∧ Cyl (wordOfNat L idx) ω)) k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [realSum, ih (by omega)]
      congr 1
      apply mStar_eq_of_iff; intro ω
      dsimp only [A]
      have hm' : m < 2 ^ L := by omega
      simp [hm']
  exact haux (2 ^ L) (Nat.le_refl _)

private theorem walshInt_partition (b : Bool) (n M : Nat) (hn : n < 2 ^ M) (E : Omega → Prop) :
    walshInt b n E =
      realSum (fun idx =>
        if (idx % 2 == 1) = b then
          if walshSign n (padWord (wordOfNat (M + 1) idx)) then
            -(mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω))
          else
            mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
        else 0) (2 ^ (M + 1)) := by
  unfold walshInt
  rw [finUnion_cyl_partition (M + 1) (fun ω => E ω ∧ Cyl [b] ω ∧ WPos n ω),
      finUnion_cyl_partition (M + 1) (fun ω => E ω ∧ Cyl [b] ω ∧ WNeg n ω)]
  have hsub_sum : ∀ (f g : Nat → R) (k : Nat),
      realSum f k - realSum g k = realSum (fun i => f i - g i) k := by
    intro f g k
    induction k with
    | zero => change (0 : R) + -(0 : R) = 0; rw [R.neg_zero, R.add_zero]
    | succ m ih =>
      simp only [realSum]
      rw [← ih]
      change (realSum f m + f m) + -(realSum g m + g m) =
             (realSum f m + -(realSum g m)) + (f m + -(g m))
      rw [R.neg_add]
      calc (realSum f m + f m) + (-realSum g m + -g m)
          = realSum f m + (f m + (-realSum g m + -g m)) := R.add_assoc _ _ _
        _ = realSum f m + ((-realSum g m + f m) + -g m) := by
              rw [← R.add_assoc (f m), R.add_comm (f m) (-realSum g m)]
        _ = realSum f m + (-realSum g m + (f m + -g m)) := by rw [R.add_assoc (-realSum g m)]
        _ = _ := (R.add_assoc _ _ _).symm
  rw [hsub_sum]
  have hterm : ∀ idx : Nat,
      mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WPos n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) -
      mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WNeg n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) =
      if (idx % 2 == 1) = b then
        if walshSign n (padWord (wordOfNat (M + 1) idx)) then
          -(mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω))
        else
          mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
      else 0 := by
    intro idx
    have hbit0 : ∀ ω, Cyl (wordOfNat (M + 1) idx) ω → ω 0 = (idx % 2 == 1) := fun ω hc => by
      have := hc 0 (by rw [wordOfNat_length]; omega)
      simpa [wordOfNat] using this
    have hwalsh_const : ∀ ω, Cyl (wordOfNat (M + 1) idx) ω →
        walshSign n ω = walshSign n (padWord (wordOfNat (M + 1) idx)) := fun ω hc => by
      rw [walshSign_eq_walshBit hn ω, walshSign_eq_walshBit hn _]
      apply walshBit_congr; intro j hj
      have hj1 : j + 1 < (wordOfNat (M + 1) idx).length := by rw [wordOfNat_length]; omega
      rw [hc (j + 1) hj1]
      unfold padWord; simp [hj1]
    cases hb : ((idx % 2 == 1) == b) with
    | false =>
      have hne : (idx % 2 == 1) ≠ b := fun h => by rw [h, beq_self_eq_true] at hb; exact Bool.noConfusion hb
      simp only [hne, ↓reduceIte]
      have ep : mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WPos n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) = 0 := by
        rw [← mStar_empty]
        apply mStar_eq_of_iff; intro ω
        refine ⟨fun ⟨⟨_, hcb, _⟩, hc⟩ => ?_, fun f => False.elim f⟩
        have h1 : ω 0 = b := hcb 0 Nat.zero_lt_one
        have h2 : ω 0 = (idx % 2 == 1) := hbit0 ω hc
        exact hne (h2.symm.trans h1)
      have en : mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WNeg n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) = 0 := by
        rw [← mStar_empty]
        apply mStar_eq_of_iff; intro ω
        refine ⟨fun ⟨⟨_, hcb, _⟩, hc⟩ => ?_, fun f => False.elim f⟩
        have h1 : ω 0 = b := hcb 0 Nat.zero_lt_one
        have h2 : ω 0 = (idx % 2 == 1) := hbit0 ω hc
        exact hne (h2.symm.trans h1)
      rw [ep, en]; exact R.sub_self 0
    | true =>
      have heq : (idx % 2 == 1) = b := beq_iff_eq.mp hb
      simp only [heq, ↓reduceIte]
      cases hs : walshSign n (padWord (wordOfNat (M + 1) idx)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ep : mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WPos n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) =
                  mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) := by
          apply mStar_eq_of_iff; intro ω
          refine ⟨fun ⟨⟨hE, _, _⟩, hc⟩ => ⟨hE, hc⟩, fun ⟨hE, hc⟩ => ⟨⟨hE, ?_, ?_⟩, hc⟩⟩
          · intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simp [hbit0 ω hc, heq]
          · unfold WPos; rw [hwalsh_const ω hc, hs]
        have en : mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WNeg n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) = 0 := by
          rw [← mStar_empty]
          apply mStar_eq_of_iff; intro ω
          refine ⟨fun ⟨⟨_, _, hwn⟩, hc⟩ => ?_, fun f => False.elim f⟩
          unfold WNeg at hwn; rw [hwalsh_const ω hc, hs] at hwn; exact Bool.noConfusion hwn
        rw [ep, en]; change mStar _ + -(0 : R) = mStar _; rw [R.neg_zero, R.add_zero]
      | true =>
        simp only [↓reduceIte]
        have ep : mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WPos n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) = 0 := by
          rw [← mStar_empty]
          apply mStar_eq_of_iff; intro ω
          refine ⟨fun ⟨⟨_, _, hwp⟩, hc⟩ => ?_, fun f => False.elim f⟩
          unfold WPos at hwp; rw [hwalsh_const ω hc, hs] at hwp; exact Bool.noConfusion hwp
        have en : mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WNeg n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) =
                  mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) := by
          apply mStar_eq_of_iff; intro ω
          refine ⟨fun ⟨⟨hE, _, _⟩, hc⟩ => ⟨hE, hc⟩, fun ⟨hE, hc⟩ => ⟨⟨hE, ?_, ?_⟩, hc⟩⟩
          · intro i hi
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; simp [hbit0 ω hc, heq]
          · unfold WNeg; rw [hwalsh_const ω hc, hs]
        rw [ep, en]; change (0 : R) + -mStar _ = -mStar _; rw [R.zero_add]
  have hfun : (fun idx =>
      mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WPos n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω) -
      mStar (fun ω => (E ω ∧ Cyl [b] ω ∧ WNeg n ω) ∧ Cyl (wordOfNat (M + 1) idx) ω)) =
      (fun idx =>
        if (idx % 2 == 1) = b then
          if walshSign n (padWord (wordOfNat (M + 1) idx)) then
            -(mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω))
          else
            mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
        else 0) := funext hterm
  rw [hfun]

-- Existence of dyadic floor a ≤ 2^r approximating y ∈ [0, halfPow L] within halfPow (L + r)
private theorem exists_dyadic_approx (L r : Nat) (y : R) (hy0 : 0 ≤ y) (hy1 : y ≤ R.halfPow L) :
    ∃ a : Nat, a ≤ 2 ^ r ∧ R.abs (R.ofNat a * R.halfPow (L + r) - y) ≤ R.halfPow (L + r) := by
  -- Inductively find largest a ≤ 2^r with ofNat a * halfPow (L + r) ≤ y
  have hmax : ∀ k : Nat, k ≤ 2 ^ r →
      R.ofNat k * R.halfPow (L + r) ≤ y ∨
      ∃ a : Nat, a < k ∧ R.ofNat a * R.halfPow (L + r) ≤ y ∧ y < R.ofNat (a + 1) * R.halfPow (L + r) := by
    intro k
    induction k with
    | zero =>
      intro _
      left; change (0 : R) * R.halfPow (L + r) ≤ y; rw [R.zero_mul]; exact hy0
    | succ m ih =>
      intro hm
      cases ih (by omega) with
      | inr hex =>
        rcases hex with ⟨a, ham, h1, h2⟩
        exact Or.inr ⟨a, by omega, h1, h2⟩
      | inl hle =>
        cases R.lt_or_ge y (R.ofNat (m + 1) * R.halfPow (L + r)) with
        | inl hlt => exact Or.inr ⟨m, by omega, hle, hlt⟩
        | inr hge => exact Or.inl hge
  cases hmax (2 ^ r) (Nat.le_refl _) with
  | inl htop =>
    refine ⟨2 ^ r, Nat.le_refl _, ?_⟩
    have heq : R.ofNat (2 ^ r) * R.halfPow (L + r) = R.halfPow L := by
      rw [R.halfPow_add L r, ← R.mul_assoc, R.mul_comm (R.ofNat (2 ^ r)) (R.halfPow L),
          R.mul_assoc, R.ofNat_pow2_mul_halfPow, R.mul_one]
    rw [heq] at htop ⊢
    have hyeq : y = R.halfPow L := R.le_antisymm hy1 htop
    rw [hyeq, R.sub_self, R.abs_zero]
    exact R.halfPow_nonneg _
  | inr hex =>
    rcases hex with ⟨a, har, h1, h2⟩
    refine ⟨a, by omega, ?_⟩
    apply R.abs_le.mpr
    constructor
    · have hstep : R.ofNat (a + 1) * R.halfPow (L + r) =
                   R.ofNat a * R.halfPow (L + r) + R.halfPow (L + r) := by
        rw [R.ofNat_add a 1, R.add_mul]
        have h1R : R.ofNat 1 * R.halfPow (L + r) = R.halfPow (L + r) := R.one_mul _
        rw [h1R]
      rw [hstep] at h2
      have hle := R.add_le_add_right (R.le_of_lt h2) (-y - R.halfPow (L + r))
      have eL : y + (-y - R.halfPow (L + r)) = -(R.halfPow (L + r)) := by
        change y + (-y + -(R.halfPow (L + r))) = _
        rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have eR : R.ofNat a * R.halfPow (L + r) + R.halfPow (L + r) + (-y - R.halfPow (L + r)) =
                R.ofNat a * R.halfPow (L + r) - y := by
        change (R.ofNat a * R.halfPow (L + r) + R.halfPow (L + r)) + (-y + -(R.halfPow (L + r))) =
               R.ofNat a * R.halfPow (L + r) + -y
        rw [R.add_comm (-y) (-(R.halfPow (L + r))), ← R.add_assoc, R.add_assoc (R.ofNat a * R.halfPow (L + r)),
            R.add_neg_cancel, R.add_zero]
      rwa [eL, eR] at hle
    · have hle : R.ofNat a * R.halfPow (L + r) - y ≤ 0 := by
        have := R.add_le_add_right h1 (-y); rwa [R.add_neg_cancel] at this
      exact R.le_trans hle (R.halfPow_nonneg _)

private theorem realSum_abs_le (f : Nat → R) (n : Nat) :
    R.abs (realSum f n) ≤ realSum (fun i => R.abs (f i)) n := by
  induction n with
  | zero => simp [realSum, R.abs_zero]; exact R.le_refl 0
  | succ k ih =>
    simp only [realSum]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add ih (R.le_refl _))

private theorem realSum_const (c : R) (n : Nat) :
    realSum (fun _ => c) n = R.ofNat n * c := by
  induction n with
  | zero => simp [realSum]; change (0 : R) = (0 : R) * c; rw [R.zero_mul]
  | succ k ih =>
    simp only [realSum, ih, R.ofNat_add, R.add_mul]
    change R.ofNat k * c + c = R.ofNat k * c + (1 : R) * c
    rw [R.one_mul]

/-- Constructive Liapunov approximation: for any measurable `E1, E2`, `t ∈ [0, 1]`, and `ε > 0`,
    there exists a measurable `E` with `‖μ(E) - (t μ(E1) + (1 - t) μ(E2))‖ < ε`. -/
theorem counterMu_range_approx_convex (E1 E2 : Omega → Prop)
    (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ε : R) (hε : 0 < ε) :
    ∃ E : Omega → Prop, CaratheodoryMeas E ∧
      C0.norm (C0.add (counterMuVal E)
        (C0.neg (C0.add (C0.smul t (counterMuVal E1)) (C0.smul (1 - t) (counterMuVal E2))))) < ε := by
  rcases R.exists_halfPow_lt hε with ⟨K, hK⟩
  let M := K + 1
  let r := K + 1
  have h1t0 : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
  -- For each idx < 2^(M+1), pick a_idx ≤ 2^r approximating target_idx
  let target : Nat → R := fun idx =>
    t * mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) +
    (1 - t) * mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
  have htarget_bounds : ∀ idx, 0 ≤ target idx ∧ target idx ≤ R.halfPow (M + 1) := by
    intro idx
    have hm1_nn : 0 ≤ mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) := mStar_nonneg _
    have hm2_nn : 0 ≤ mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) := mStar_nonneg _
    have hm1_le : mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) ≤ R.halfPow (M + 1) := by
      have h1 : mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) ≤ mStar (Cyl (wordOfNat (M + 1) idx)) :=
        mStar_mono (fun _ h => h.2)
      rwa [mStar_cyl, wordOfNat_length] at h1
    have hm2_le : mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) ≤ R.halfPow (M + 1) := by
      have h1 : mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω) ≤ mStar (Cyl (wordOfNat (M + 1) idx)) :=
        mStar_mono (fun _ h => h.2)
      rwa [mStar_cyl, wordOfNat_length] at h1
    refine ⟨?_, ?_⟩
    · have := R.add_le_add (R.mul_nonneg ht0 hm1_nn) (R.mul_nonneg h1t0 hm2_nn)
      rwa [R.add_zero] at this
    · have hle := R.add_le_add (R.mul_le_mul_of_nonneg_left hm1_le ht0)
                               (R.mul_le_mul_of_nonneg_left hm2_le h1t0)
      rw [← R.add_mul] at hle
      have hsum1 : t + (1 - t) = 1 := by
        change t + (1 + -t) = 1
        rw [R.add_comm (1 : R) (-t), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [hsum1, R.one_mul] at hle
  have ha_ex : ∀ idx, ∃ a : Nat, a ≤ 2 ^ r ∧
      R.abs (R.ofNat a * R.halfPow (M + 1 + r) - target idx) ≤ R.halfPow (M + 1 + r) :=
    fun idx => exists_dyadic_approx (M + 1) r (target idx) (htarget_bounds idx).1 (htarget_bounds idx).2
  let a : Nat → Nat := fun idx => Classical.choose (ha_ex idx)
  have ha_spec : ∀ idx, a idx ≤ 2 ^ r ∧
      R.abs (R.ofNat (a idx) * R.halfPow (M + 1 + r) - target idx) ≤ R.halfPow (M + 1 + r) :=
    fun idx => Classical.choose_spec (ha_ex idx)
  -- Define F idx = union of first (a idx) sub-cylinders of wordOfNat (M + 1) idx of length M + 1 + r
  let subCyl : Nat → Nat → Omega → Prop := fun idx s =>
    Cyl (wordOfNat (M + 1) idx ++ wordOfNat r s)
  let F : Nat → Omega → Prop := fun idx => finUnion (subCyl idx) (a idx)
  let E : Omega → Prop := finUnion F (2 ^ (M + 1))
  have hsub_meas : ∀ idx s, CaratheodoryMeas (subCyl idx s) := fun _ _ => cyl_meas _
  have hF_meas : ∀ idx, CaratheodoryMeas (F idx) := fun idx => finUnion_meas (subCyl idx) (hsub_meas idx) (a idx)
  have hE_meas : CaratheodoryMeas E := finUnion_meas F hF_meas (2 ^ (M + 1))
  -- Compute mStar (E ∩ Cyl (wordOfNat (M + 1) idx)) = ofNat (a idx) * halfPow (M + 1 + r) for idx < 2^(M+1)
  have hF_sub : ∀ idx ω, F idx ω → Cyl (wordOfNat (M + 1) idx) ω := by
    intro idx ω hF
    rcases (finUnion_iff (subCyl idx) (a idx) ω).mp hF with ⟨s, _, hs⟩
    intro i hi
    have hi' : i < (wordOfNat (M + 1) idx ++ wordOfNat r s).length := by
      simp [wordOfNat_length]; rw [wordOfNat_length] at hi; omega
    have := hs i hi'
    rwa [List.getElem_append_left hi] at this
  have hE_inter : ∀ idx, idx < 2 ^ (M + 1) →
      mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) = R.ofNat (a idx) * R.halfPow (M + 1 + r) := by
    intro idx hidx
    have heq : mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) = mStar (F idx) := by
      apply mStar_eq_of_iff; intro ω
      constructor
      · rintro ⟨hE, hcyl⟩
        rcases (finUnion_iff F (2 ^ (M + 1)) ω).mp hE with ⟨idx', hidx', hF'⟩
        have hcyl' := hF_sub idx' ω hF'
        cases Classical.em (idx' = idx) with
        | inl e => rwa [← e]
        | inr hne => exact False.elim (cyl_wordOfNat_disjoint (M + 1) hidx' hidx hne ω hcyl' hcyl)
      · intro hF; exact ⟨(finUnion_iff F (2 ^ (M + 1)) ω).mpr ⟨idx, hidx, hF⟩, hF_sub idx ω hF⟩
    rw [heq]
    -- subCyl idx s are pairwise disjoint for s < a idx ≤ 2^r
    let S : Nat → Omega → Prop := fun s => if s < a idx then subCyl idx s else fun _ => False
    have hS_meas : ∀ s, CaratheodoryMeas (S s) := fun s => by
      dsimp only [S]; split
      · exact hsub_meas idx s
      · exact meas_empty
    have hS_disj : PairwiseDisjoint S := by
      intro s1 s2 ω hne hs1 hs2
      dsimp only [S] at hs1 hs2
      split at hs1
      · split at hs2
        · rename_i hlt1 hlt2
          have hs1' : s1 < 2 ^ r := Nat.lt_of_lt_of_le hlt1 (ha_spec idx).1
          have hs2' : s2 < 2 ^ r := Nat.lt_of_lt_of_le hlt2 (ha_spec idx).1
          apply hne
          apply wordOfNat_inj hs1' hs2'
          apply List.ext_getElem
          · rw [wordOfNat_length, wordOfNat_length]
          · intro i hi1 hi2
            have h1 := hs1 (M + 1 + i) (by simp [wordOfNat_length]; rw [wordOfNat_length] at hi1; omega)
            have h2 := hs2 (M + 1 + i) (by simp [wordOfNat_length]; rw [wordOfNat_length] at hi2; omega)
            have e1 : (wordOfNat (M + 1) idx ++ wordOfNat r s1)[M + 1 + i]'(by simp [wordOfNat_length]; rw [wordOfNat_length] at hi1; omega) =
                      (wordOfNat r s1)[i]'hi1 := by
              rw [List.getElem_append_right (by rw [wordOfNat_length]; omega)]
              congr 1; rw [wordOfNat_length]; omega
            have e2 : (wordOfNat (M + 1) idx ++ wordOfNat r s2)[M + 1 + i]'(by simp [wordOfNat_length]; rw [wordOfNat_length] at hi2; omega) =
                      (wordOfNat r s2)[i]'hi2 := by
              rw [List.getElem_append_right (by rw [wordOfNat_length]; omega)]
              congr 1; rw [wordOfNat_length]; omega
            rw [e1] at h1; rw [e2] at h2; rw [← h1, h2]
        · exact hs2
      · exact hs1
    have hF_sum := meas_disjoint_finUnion S hS_meas hS_disj (fun _ => True) (a idx)
    have eF : mStar (fun ω => True ∧ finUnion S (a idx) ω) = mStar (F idx) := by
      apply mStar_eq_of_iff; intro ω
      constructor
      · rintro ⟨_, hfin⟩
        rcases (finUnion_iff S (a idx) ω).mp hfin with ⟨s, hs, hSs⟩
        dsimp only [S] at hSs; simp [hs] at hSs
        exact (finUnion_iff (subCyl idx) (a idx) ω).mpr ⟨s, hs, hSs⟩
      · intro hF
        rcases (finUnion_iff (subCyl idx) (a idx) ω).mp hF with ⟨s, hs, hsub⟩
        refine ⟨trivial, (finUnion_iff S (a idx) ω).mpr ⟨s, hs, ?_⟩⟩
        dsimp only [S]; simp [hs, hsub]
    rw [eF] at hF_sum
    rw [hF_sum]
    have haux : ∀ k, k ≤ a idx →
        realSum (fun s => mStar (fun ω => True ∧ S s ω)) k = realSum (fun _ => R.halfPow (M + 1 + r)) k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        simp only [realSum, ihm (by omega)]
        congr 1
        have hm' : m < a idx := by omega
        have e1 : mStar (fun ω => True ∧ S m ω) = mStar (subCyl idx m) := by
          apply mStar_eq_of_iff; intro ω; dsimp only [S]; simp [hm']
        rw [e1, mStar_cyl]
        simp [wordOfNat_length]
    rw [haux (a idx) (Nat.le_refl _), realSum_const]
  -- Bound every coordinate j of the difference by halfPow (K + 1) < halfPow K < ε
  refine ⟨E, hE_meas, ?_⟩
  have hnorm_le : C0.norm (C0.add (counterMuVal E)
      (C0.neg (C0.add (C0.smul t (counterMuVal E1)) (C0.smul (1 - t) (counterMuVal E2))))) ≤ R.halfPow K := by
    apply C0.norm_le_of_forall; intro j
    -- Error bound on sum of |m(E ∩ I_idx) - target idx| over idx < 2^(M+1) is halfPow r = halfPow (K + 1) ≤ halfPow K
    have hsum_err : realSum (fun idx =>
        R.abs (mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) - target idx)) (2 ^ (M + 1)) ≤ R.halfPow r := by
      have hterm_le : ∀ k, k ≤ 2 ^ (M + 1) →
          realSum (fun idx => R.abs (mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) - target idx)) k ≤
          realSum (fun _ => R.halfPow (M + 1 + r)) k := by
        intro k
        induction k with
        | zero => intro _; exact R.le_refl 0
        | succ m ihm =>
          intro hm
          simp only [realSum]
          apply R.add_le_add (ihm (by omega))
          rw [hE_inter m (by omega)]
          exact (ha_spec m).2
      have h1 := hterm_le (2 ^ (M + 1)) (Nat.le_refl _)
      rw [realSum_const] at h1
      have h2 : R.ofNat (2 ^ (M + 1)) * R.halfPow (M + 1 + r) = R.halfPow r := by
        rw [R.halfPow_add, ← R.mul_assoc, R.ofNat_pow2_mul_halfPow, R.one_mul]
      rwa [h2] at h1
    have hsub_sum : ∀ (f g : Nat → R) (k : Nat),
        realSum f k - realSum g k = realSum (fun i => f i - g i) k := by
      intro f g k
      induction k with
      | zero => change (0 : R) + -(0 : R) = 0; rw [R.neg_zero, R.add_zero]
      | succ m ih =>
        simp only [realSum]; rw [← ih]
        change (realSum f m + f m) + -(realSum g m + g m) = (realSum f m + -realSum g m) + (f m + -g m)
        rw [R.neg_add]
        calc (realSum f m + f m) + (-realSum g m + -g m)
            = realSum f m + (f m + (-realSum g m + -g m)) := R.add_assoc _ _ _
          _ = realSum f m + ((-realSum g m + f m) + -g m) := by
                rw [← R.add_assoc (f m), R.add_comm (f m) (-realSum g m)]
          _ = realSum f m + (-realSum g m + (f m + -g m)) := by rw [R.add_assoc (-realSum g m)]
          _ = _ := (R.add_assoc _ _ _).symm
    cases j with
    | zero =>
      change R.abs (mStar E - (t * mStar E1 + (1 - t) * mStar E2)) ≤ R.halfPow K
      rw [finUnion_cyl_partition (M + 1) E, finUnion_cyl_partition (M + 1) E1,
          finUnion_cyl_partition (M + 1) E2, ← realSum_mul_left, ← realSum_mul_left,
          ← realSum_add, hsub_sum]
      exact R.le_trans (realSum_abs_le _ _) (R.le_trans hsum_err (R.halfPow_le_of_le (by omega)))
    | succ j' =>
      let n := j' / 2 + 1
      let b : Bool := if j' % 2 = 0 then false else true
      have hcoord_eq : ∀ S : Omega → Prop, counterMuCoord S (j' + 1) = R.halfPow n * walshInt b n S := by
        intro S; simp only [counterMuCoord, n, b]; split <;> simp_all
      change R.abs (counterMuCoord E (j' + 1) - (t * counterMuCoord E1 (j' + 1) + (1 - t) * counterMuCoord E2 (j' + 1))) ≤ R.halfPow K
      rw [hcoord_eq E, hcoord_eq E1, hcoord_eq E2]
      cases Nat.lt_or_ge n (2 ^ M) with
      | inl hn =>
        have hfactor : R.halfPow n * walshInt b n E -
            (t * (R.halfPow n * walshInt b n E1) + (1 - t) * (R.halfPow n * walshInt b n E2)) =
            R.halfPow n * (walshInt b n E - (t * walshInt b n E1 + (1 - t) * walshInt b n E2)) := by
          rw [R.mul_sub, R.mul_add, ← R.mul_assoc t, R.mul_comm t (R.halfPow n), R.mul_assoc,
              ← R.mul_assoc (1 - t), R.mul_comm (1 - t) (R.halfPow n), R.mul_assoc]
        rw [hfactor, R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg n)]
        rw [walshInt_partition b n M hn E, walshInt_partition b n M hn E1, walshInt_partition b n M hn E2,
            ← realSum_mul_left, ← realSum_mul_left, ← realSum_add, hsub_sum]
        have hdiff_le : R.abs (realSum (fun idx =>
            (if (idx % 2 == 1) = b then
              if walshSign n (padWord (wordOfNat (M + 1) idx)) then -(mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω))
              else mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
            else 0) -
            (t * (if (idx % 2 == 1) = b then
              if walshSign n (padWord (wordOfNat (M + 1) idx)) then -(mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω))
              else mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
            else 0) +
             (1 - t) * (if (idx % 2 == 1) = b then
              if walshSign n (padWord (wordOfNat (M + 1) idx)) then -(mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω))
              else mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω)
            else 0))) (2 ^ (M + 1))) ≤ R.halfPow r := by
          refine R.le_trans (realSum_abs_le _ _) (R.le_trans (realSum_mono (fun idx => ?_) _) hsum_err)
          split
          · split
            · have heq_neg : -(mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω)) -
                  (t * -(mStar (fun ω => E1 ω ∧ Cyl (wordOfNat (M + 1) idx) ω)) +
                   (1 - t) * -(mStar (fun ω => E2 ω ∧ Cyl (wordOfNat (M + 1) idx) ω))) =
                  -(mStar (fun ω => E ω ∧ Cyl (wordOfNat (M + 1) idx) ω) - target idx) := by
                dsimp only [target]
                rw [R.mul_neg, R.mul_neg, ← R.neg_add]
                change -mStar _ + -(-(t * mStar _ + (1 - t) * mStar _)) = -(mStar _ + -(t * mStar _ + (1 - t) * mStar _))
                rw [R.neg_add (mStar _)]
              rw [heq_neg, R.abs_neg]; exact R.le_refl _
            · exact R.le_refl _
          · simp [R.mul_zero, R.add_zero, R.sub_self, R.abs_zero]; exact R.abs_nonneg _
        have h1 : R.halfPow n ≤ 1 := R.halfPow_le_of_le (Nat.zero_le n)
        have h2 := R.mul_le_mul_of_nonneg_left hdiff_le (R.halfPow_nonneg n)
        have h3 := R.mul_le_mul_of_nonneg_right h1 (R.halfPow_nonneg r)
        rw [R.one_mul] at h3
        exact R.le_trans h2 (R.le_trans h3 (R.halfPow_le_of_le (show K ≤ r by omega)))
      | inr hnge =>
        -- n ≥ 2^M ≥ M = K + 1, so halfPow n ≤ halfPow (K + 1) and |diff| ≤ 2 * halfPow (K + 1) = halfPow K!
        have hn_ge : K + 1 ≤ n := by have := R.lt_pow2 M; omega
        have hpow_le : R.halfPow n ≤ R.halfPow (K + 1) := R.halfPow_le_of_le hn_ge
        have hE_le : R.abs (R.halfPow n * walshInt b n E) ≤ R.halfPow (K + 1) := by
          rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg n)]
          have h1 : R.abs (walshInt b n E) ≤ 1 := R.le_trans (abs_walshInt_le_mStar _ _ _) (mStar_le_one _)
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.halfPow_nonneg n)
          rw [R.mul_one] at h2; exact R.le_trans h2 hpow_le
        have hE1_le : R.abs (R.halfPow n * walshInt b n E1) ≤ R.halfPow (K + 1) := by
          rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg n)]
          have h1 : R.abs (walshInt b n E1) ≤ 1 := R.le_trans (abs_walshInt_le_mStar _ _ _) (mStar_le_one _)
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.halfPow_nonneg n)
          rw [R.mul_one] at h2; exact R.le_trans h2 hpow_le
        have hE2_le : R.abs (R.halfPow n * walshInt b n E2) ≤ R.halfPow (K + 1) := by
          rw [R.abs_mul, R.abs_of_nonneg (R.halfPow_nonneg n)]
          have h1 : R.abs (walshInt b n E2) ≤ 1 := R.le_trans (abs_walshInt_le_mStar _ _ _) (mStar_le_one _)
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.halfPow_nonneg n)
          rw [R.mul_one] at h2; exact R.le_trans h2 hpow_le
        have hcomb_le : R.abs (t * (R.halfPow n * walshInt b n E1) + (1 - t) * (R.halfPow n * walshInt b n E2)) ≤ R.halfPow (K + 1) := by
          refine R.le_trans (R.abs_add_le _ _) ?_
          rw [R.abs_mul t, R.abs_mul (1 - t), R.abs_of_nonneg ht0, R.abs_of_nonneg h1t0]
          have hle := R.add_le_add (R.mul_le_mul_of_nonneg_left hE1_le ht0)
                                   (R.mul_le_mul_of_nonneg_left hE2_le h1t0)
          rw [← R.add_mul] at hle
          have hsum1 : t + (1 - t) = 1 := by
            change t + (1 + -t) = 1
            rw [R.add_comm (1 : R) (-t), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rwa [hsum1, R.one_mul] at hle
        have htri : R.abs (R.halfPow n * walshInt b n E -
            (t * (R.halfPow n * walshInt b n E1) + (1 - t) * (R.halfPow n * walshInt b n E2))) ≤
            R.halfPow (K + 1) + R.halfPow (K + 1) := by
          change R.abs (_ + -_) ≤ _
          refine R.le_trans (R.abs_add_le _ _) ?_
          rw [R.abs_neg]
          exact R.add_le_add hE_le hcomb_le
        rwa [R.halfPow_succ_add_self] at htri
  exact R.lt_of_le_of_lt hnorm_le hK

/-- `counterMu` is a Liapunov measure: it is nonatomic and its range has convex norm closure. -/
theorem counterMu_liapunov : IsLiapunovMeasure counterMu := by
  refine ⟨counterMu_nonatomic, ?_⟩
  intro x y hx hy t ht0 ht1 ε hε
  have hε2 : 0 < R.half * ε := R.mul_pos R.half_pos hε
  rcases hx (R.half * ε) hε2 with ⟨x', ⟨E1, _, rfl⟩, hx'⟩
  rcases hy (R.half * ε) hε2 with ⟨y', ⟨E2, _, rfl⟩, hy'⟩
  rcases counterMu_range_approx_convex E1 E2 t ht0 ht1 (R.half * ε) hε2 with ⟨E, hE, hE_approx⟩
  refine ⟨counterMuVal E, ⟨E, hE, rfl⟩, ?_⟩
  -- Triangle inequality: ‖(t x + (1-t) y) - μ E‖ ≤ ‖(t x + (1-t) y) - (t μ E1 + (1-t) μ E2)‖ + ‖(t μ E1 + (1-t) μ E2) - μ E‖
  have h1t0 : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
  let B := C0.banachSpace
  let target := B.add (B.smul t x) (B.smul (1 - t) y)
  let approx := B.add (B.smul t (counterMuVal E1)) (B.smul (1 - t) (counterMuVal E2))
  have hdiff_split : B.add target (B.neg (counterMuVal E)) =
      B.add (B.add (B.smul t (B.add x (B.neg (counterMuVal E1))))
                   (B.smul (1 - t) (B.add y (B.neg (counterMuVal E2)))))
            (B.neg (B.add (counterMuVal E) (B.neg approx))) := by
    apply C0.ext; intro j
    change (t * x.val j + (1 - t) * y.val j) + -((counterMuVal E).val j) =
           (t * (x.val j + -((counterMuVal E1).val j)) + (1 - t) * (y.val j + -((counterMuVal E2).val j))) +
           -((counterMuVal E).val j + -(t * (counterMuVal E1).val j + (1 - t) * (counterMuVal E2).val j))
    rw [R.mul_add, R.mul_add, R.mul_neg, R.mul_neg, R.neg_add, R.neg_neg]
    -- Pure abelian group rearrangement
    have hrearr : (t * x.val j + -(t * (counterMuVal E1).val j)) +
                  ((1 - t) * y.val j + -((1 - t) * (counterMuVal E2).val j)) +
                  (-((counterMuVal E).val j) + (t * (counterMuVal E1).val j + (1 - t) * (counterMuVal E2).val j)) =
                  (t * x.val j + (1 - t) * y.val j) + -((counterMuVal E).val j) := by
      have cancel1 : (t * x.val j + -(t * (counterMuVal E1).val j)) +
                     ((1 - t) * y.val j + -((1 - t) * (counterMuVal E2).val j)) =
                     (t * x.val j + (1 - t) * y.val j) +
                     -(t * (counterMuVal E1).val j + (1 - t) * (counterMuVal E2).val j) := by
        rw [R.neg_add]
        calc (t * x.val j + -(t * (counterMuVal E1).val j)) +
             ((1 - t) * y.val j + -((1 - t) * (counterMuVal E2).val j))
            = t * x.val j + (-(t * (counterMuVal E1).val j) +
              ((1 - t) * y.val j + -((1 - t) * (counterMuVal E2).val j))) := R.add_assoc _ _ _
          _ = t * x.val j + (((1 - t) * y.val j + -(t * (counterMuVal E1).val j)) +
              -((1 - t) * (counterMuVal E2).val j)) := by
                rw [← R.add_assoc (-(t * (counterMuVal E1).val j)),
                    R.add_comm (-(t * (counterMuVal E1).val j))]
          _ = t * x.val j + ((1 - t) * y.val j +
              (-(t * (counterMuVal E1).val j) + -((1 - t) * (counterMuVal E2).val j))) := by
                rw [R.add_assoc ((1 - t) * y.val j)]
          _ = _ := (R.add_assoc _ _ _).symm
      rw [cancel1, R.add_comm (-((counterMuVal E).val j)), ← R.add_assoc,
          R.add_assoc (t * x.val j + (1 - t) * y.val j),
          R.add_comm (-(t * (counterMuVal E1).val j + (1 - t) * (counterMuVal E2).val j)),
          R.add_neg_cancel, R.add_zero]
    exact hrearr.symm
  have hnorm_neg : ∀ v : C0, B.norm (B.neg v) = B.norm v := fun v => by
    have h1 : B.neg v = B.smul (-(1 : R)) v := by
      apply C0.ext; intro j
      change -(v.val j) = (-(1 : R)) * v.val j
      rw [R.neg_mul, R.one_mul]
    rw [h1, B.norm_smul, R.abs_neg, R.abs_of_nonneg (R.le_of_lt R.zero_lt_one), R.one_mul]
  change B.norm (B.add target (B.neg (counterMuVal E))) < ε
  rw [hdiff_split]
  have htri1 := B.norm_add_le
    (B.add (B.smul t (B.add x (B.neg (counterMuVal E1)))) (B.smul (1 - t) (B.add y (B.neg (counterMuVal E2)))))
    (B.neg (B.add (counterMuVal E) (B.neg approx)))
  have htri2 := B.norm_add_le
    (B.smul t (B.add x (B.neg (counterMuVal E1))))
    (B.smul (1 - t) (B.add y (B.neg (counterMuVal E2))))
  rw [B.norm_smul, B.norm_smul, R.abs_of_nonneg ht0, R.abs_of_nonneg h1t0] at htri2
  have hcomb : t * B.norm (B.add x (B.neg (counterMuVal E1))) +
               (1 - t) * B.norm (B.add y (B.neg (counterMuVal E2))) ≤ R.half * ε := by
    have hle := R.add_le_add (R.mul_le_mul_of_nonneg_left (R.le_of_lt hx') ht0)
                             (R.mul_le_mul_of_nonneg_left (R.le_of_lt hy') h1t0)
    rw [← R.add_mul] at hle
    have hsum1 : t + (1 - t) = 1 := by
      change t + (1 + -t) = 1
      rw [R.add_comm (1 : R) (-t), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [hsum1, R.one_mul] at hle
  rw [hnorm_neg] at htri1
  have hsum_eps : R.half * ε + R.half * ε = ε := by rw [← R.add_mul, R.half_add_half, R.one_mul]
  rw [← hsum_eps]
  exact R.lt_of_le_of_lt htri1 (R.add_lt_add_of_le_of_lt (R.le_trans htri2 hcomb) hE_approx)

/-! ### Section 5c: Walsh Orthogonality, Uniqueness of `Y` with `μ(Y) = p`, and Disproof of Problem 2.23 -/

private def signR (b : Bool) : R := if b then -(1 : R) else 1

private theorem signR_xor (a b : Bool) : signR (xor a b) = signR a * signR b := by
  cases a <;> cases b <;> simp [signR, R.one_mul, R.neg_mul, R.mul_neg, R.neg_neg]

private theorem signR_mul_self (a : Bool) : signR a * signR a = 1 := by
  cases a <;> simp [signR, R.one_mul, R.neg_mul, R.mul_neg, R.neg_neg]

private theorem realSum_swap (f : Nat → Nat → R) (M N : Nat) :
    realSum (fun i => realSum (fun j => f i j) N) M =
    realSum (fun j => realSum (fun i => f i j) M) N := by
  induction M with
  | zero => simp [realSum, realSum_const_zero]
  | succ m ih => simp only [realSum, ih, realSum_add]

private theorem realSum_split_add (f : Nat → R) (m n : Nat) :
    realSum f (m + n) = realSum f m + realSum (fun k => f (m + k)) n := by
  induction n with
  | zero => simp [realSum, R.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, realSum, realSum, ih, R.add_assoc]

/-- Walsh orthogonality on `{0, 1}^L`:
    `∑_{n < 2^L} w_n(c) w_n(c') = 2^L` if `c = c'`, and `0` otherwise. -/
private theorem walsh_orthog (L : Nat) :
    ∀ c c' : Nat, c < 2 ^ L → c' < 2 ^ L →
      realSum (fun n => signR (walshBit L n (padWord (false :: wordOfNat L c))) *
                        signR (walshBit L n (padWord (false :: wordOfNat L c')))) (2 ^ L) =
      if c = c' then R.ofNat (2 ^ L) else 0 := by
  induction L with
  | zero =>
    intro c c' hc hc'
    have h0 : c = 0 := by omega
    have h0' : c' = 0 := by omega
    subst h0; subst h0'
    simp [realSum, walshBit, signR, R.zero_add, R.one_mul]; rfl
  | succ L' ih =>
    intro c c' hc hc'
    have hbit_eq : ∀ (x : Nat) (j : Nat) (hj : j < L' + 1),
        padWord (false :: wordOfNat (L' + 1) x) (j + 1) = ((x / (2 ^ j)) % 2 == 1) := by
      intro x j hj
      have hlen : j + 1 < (false :: wordOfNat (L' + 1) x).length := by simp [wordOfNat_length]; omega
      unfold padWord; simp only [hlen, ↓reduceDIte, List.getElem_cons_succ]
      have hget : ∀ (m : Nat) (k : Nat) (hk : k < m) (v : Nat),
          (wordOfNat m v)[k]'(by rw [wordOfNat_length]; exact hk) = ((v / (2 ^ k)) % 2 == 1) := by
        intro m
        induction m with
        | zero => intro k hk; omega
        | succ m' ihm =>
          intro k hk v
          cases k with
          | zero => simp [wordOfNat]
          | succ k' =>
            simp only [wordOfNat, List.getElem_cons_succ]
            rw [ihm k' (by omega) (v / 2), Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.pow_succ]
      exact hget (L' + 1) j hj x
    have hmod_congr : ∀ (x : Nat) (n : Nat),
        walshBit L' n (padWord (false :: wordOfNat (L' + 1) x)) =
        walshBit L' n (padWord (false :: wordOfNat L' (x % (2 ^ L')))) := by
      intro x n
      apply walshBit_congr; intro j hj
      rw [hbit_eq x j (by omega)]
      have hlen2 : j + 1 < (false :: wordOfNat L' (x % 2 ^ L')).length := by simp [wordOfNat_length]; omega
      unfold padWord; simp only [hlen2, ↓reduceDIte, List.getElem_cons_succ]
      have hget2 : ∀ (m : Nat) (k : Nat) (hk : k < m) (v : Nat),
          (wordOfNat m v)[k]'(by rw [wordOfNat_length]; exact hk) = ((v / (2 ^ k)) % 2 == 1) := by
        intro m
        induction m with
        | zero => intro k hk; omega
        | succ m' ihm =>
          intro k hk v
          cases k with
          | zero => simp [wordOfNat]
          | succ k' =>
            simp only [wordOfNat, List.getElem_cons_succ]
            rw [ihm k' (by omega) (v / 2), Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.pow_succ]
      rw [hget2 L' j hj (x % 2 ^ L')]
      -- (x % 2^L') / 2^j % 2 = (x / 2^j) % 2 since j < L'
      have hdiv_mod : ((x % 2 ^ L') / 2 ^ j) % 2 = (x / 2 ^ j) % 2 := by
        have hpow : 2 ^ L' = 2 ^ j * 2 ^ (L' - j) := by rw [← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 2 ^ (L' - j) := Nat.pow_pos (by decide)
        have hge2 : 2 ≤ 2 ^ (L' - j) := by
          have : 1 ≤ L' - j := by omega
          have := Nat.pow_le_pow_right (by decide : 0 < 2) this
          simpa using this
        have hdiv : x = 2 ^ L' * (x / 2 ^ L') + x % 2 ^ L' := (Nat.div_add_mod x (2 ^ L')).symm
        have hq : x / 2 ^ j = 2 ^ (L' - j) * (x / 2 ^ L') + (x % 2 ^ L') / 2 ^ j := by
          have hjpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
          have h1 : x = 2 ^ j * (2 ^ (L' - j) * (x / 2 ^ L')) + x % 2 ^ L' := by
            rw [← Nat.mul_assoc, ← hpow]; exact hdiv
          conv => lhs; rw [h1]
          exact Nat.mul_add_div hjpos (2 ^ (L' - j) * (x / 2 ^ L')) (x % 2 ^ L')
        rw [hq]
        have heven : 2 ∣ 2 ^ (L' - j) := by
          have : L' - j = (L' - j - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        rcases heven with ⟨q, hq2⟩
        rw [hq2, Nat.mul_assoc]; omega
      rw [hdiv_mod]
    have hpow2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by rw [Nat.pow_succ]; omega
    rw [hpow2, realSum_split_add]
    let b_c : Bool := ((c / (2 ^ L')) % 2 == 1)
    let b_c' : Bool := ((c' / (2 ^ L')) % 2 == 1)
    have hfirst : ∀ k, k < 2 ^ L' →
        signR (walshBit (L' + 1) k (padWord (false :: wordOfNat (L' + 1) c))) *
        signR (walshBit (L' + 1) k (padWord (false :: wordOfNat (L' + 1) c'))) =
        signR (walshBit L' k (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
        signR (walshBit L' k (padWord (false :: wordOfNat L' (c' % 2 ^ L')))) := by
      intro k hk
      have hdiv0 : k / 2 ^ L' = 0 := Nat.div_eq_of_lt hk
      simp only [walshBit, hdiv0]
      have h0mod : ((0 : Nat) % 2 == 1) = false := rfl
      simp only [h0mod, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      rw [hmod_congr c k, hmod_congr c' k]
    have hsecond : ∀ k, k < 2 ^ L' →
        signR (walshBit (L' + 1) (2 ^ L' + k) (padWord (false :: wordOfNat (L' + 1) c))) *
        signR (walshBit (L' + 1) (2 ^ L' + k) (padWord (false :: wordOfNat (L' + 1) c'))) =
        (signR b_c * signR b_c') *
        (signR (walshBit L' k (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
         signR (walshBit L' k (padWord (false :: wordOfNat L' (c' % 2 ^ L'))))) := by
      intro k hk
      have hdiv1 : (2 ^ L' + k) / 2 ^ L' = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hk]
      have hbit_low : ∀ x : Nat,
          walshBit L' (2 ^ L' + k) (padWord (false :: wordOfNat (L' + 1) x)) =
          walshBit L' k (padWord (false :: wordOfNat (L' + 1) x)) := by
        intro x
        suffices ∀ d, d ≤ L' → walshBit d (2 ^ L' + k) (padWord (false :: wordOfNat (L' + 1) x)) =
                               walshBit d k (padWord (false :: wordOfNat (L' + 1) x)) from
          this L' (Nat.le_refl _)
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d' ihd =>
          intro hd
          simp only [walshBit, ihd (by omega)]
          have hpow : 2 ^ L' = 2 ^ d' * 2 ^ (L' - d') := by rw [← Nat.pow_add]; congr 1; omega
          have hdiv_eq : ((2 ^ L' + k) / 2 ^ d') % 2 = (k / 2 ^ d') % 2 := by
            rw [hpow, Nat.mul_add_div (Nat.pow_pos (by decide))]
            have heven : 2 ∣ 2 ^ (L' - d') := by
              have : L' - d' = (L' - d' - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
            rcases heven with ⟨q, hq2⟩
            rw [hq2]; omega
          rw [hdiv_eq]
      simp only [walshBit, hdiv1]
      have h1mod : ((1 : Nat) % 2 == 1) = true := rfl
      simp only [h1mod, ↓reduceIte, hbit_low, hmod_congr, hbit_eq c L' (by omega), hbit_eq c' L' (by omega)]
      rw [signR_xor, signR_xor]
      change (signR b_c * signR _) * (signR b_c' * signR _) = (signR b_c * signR b_c') * (signR _ * signR _)
      calc (signR b_c * signR (walshBit L' k (padWord (false :: wordOfNat L' (c % 2 ^ L'))))) *
           (signR b_c' * signR (walshBit L' k (padWord (false :: wordOfNat L' (c' % 2 ^ L')))))
          = signR b_c * (signR (walshBit L' k (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
            (signR b_c' * signR (walshBit L' k (padWord (false :: wordOfNat L' (c' % 2 ^ L')))))) := R.mul_assoc _ _ _
        _ = signR b_c * ((signR b_c' * signR (walshBit L' k (padWord (false :: wordOfNat L' (c % 2 ^ L'))))) *
            signR (walshBit L' k (padWord (false :: wordOfNat L' (c' % 2 ^ L'))))) := by
              rw [← R.mul_assoc (signR (walshBit L' k _)) (signR b_c'),
                  R.mul_comm (signR (walshBit L' k _)) (signR b_c')]
        _ = signR b_c * (signR b_c' * (signR (walshBit L' k (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
            signR (walshBit L' k (padWord (false :: wordOfNat L' (c' % 2 ^ L')))))) := by rw [R.mul_assoc (signR b_c')]
        _ = _ := (R.mul_assoc _ _ _).symm
    have hsum1 : realSum (fun n => signR (walshBit (L' + 1) n (padWord (false :: wordOfNat (L' + 1) c))) *
                                   signR (walshBit (L' + 1) n (padWord (false :: wordOfNat (L' + 1) c')))) (2 ^ L') =
                 realSum (fun n => signR (walshBit L' n (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
                                   signR (walshBit L' n (padWord (false :: wordOfNat L' (c' % 2 ^ L'))))) (2 ^ L') := by
      have haux : ∀ k, k ≤ 2 ^ L' →
          realSum (fun n => signR (walshBit (L' + 1) n (padWord (false :: wordOfNat (L' + 1) c))) *
                            signR (walshBit (L' + 1) n (padWord (false :: wordOfNat (L' + 1) c')))) k =
          realSum (fun n => signR (walshBit L' n (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
                            signR (walshBit L' n (padWord (false :: wordOfNat L' (c' % 2 ^ L'))))) k := by
        intro k; induction k with | zero => intro _; rfl | succ m ihm =>
          intro hm; simp only [realSum, ihm (by omega), hfirst m (by omega)]
      exact haux (2 ^ L') (Nat.le_refl _)
    have hsum2 : realSum (fun k => signR (walshBit (L' + 1) (2 ^ L' + k) (padWord (false :: wordOfNat (L' + 1) c))) *
                                   signR (walshBit (L' + 1) (2 ^ L' + k) (padWord (false :: wordOfNat (L' + 1) c')))) (2 ^ L') =
                 (signR b_c * signR b_c') *
                 realSum (fun n => signR (walshBit L' n (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
                                   signR (walshBit L' n (padWord (false :: wordOfNat L' (c' % 2 ^ L'))))) (2 ^ L') := by
      rw [← realSum_mul_left]
      have haux : ∀ k, k ≤ 2 ^ L' →
          realSum (fun j => signR (walshBit (L' + 1) (2 ^ L' + j) (padWord (false :: wordOfNat (L' + 1) c))) *
                            signR (walshBit (L' + 1) (2 ^ L' + j) (padWord (false :: wordOfNat (L' + 1) c')))) k =
          realSum (fun j => (signR b_c * signR b_c') *
                            (signR (walshBit L' j (padWord (false :: wordOfNat L' (c % 2 ^ L')))) *
                             signR (walshBit L' j (padWord (false :: wordOfNat L' (c' % 2 ^ L')))))) k := by
        intro k; induction k with | zero => intro _; rfl | succ m ihm =>
          intro hm; simp only [realSum, ihm (by omega), hsecond m (by omega)]
      exact haux (2 ^ L') (Nat.le_refl _)
    rw [hsum1, hsum2, ih (c % 2 ^ L') (c' % 2 ^ L') (Nat.mod_lt c (Nat.pow_pos (by decide)))
                         (Nat.mod_lt c' (Nat.pow_pos (by decide)))]
    have hc_div : c / 2 ^ L' < 2 := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ])
    have hc'_div : c' / 2 ^ L' < 2 := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ])
    cases Classical.em (b_c = b_c') with
    | inl hbeq =>
      have hdiv_eq : c / 2 ^ L' = c' / 2 ^ L' := by
        dsimp only [b_c, b_c'] at hbeq
        cases h1 : c / 2 ^ L' <;> cases h2 : c' / 2 ^ L' <;> simp_all <;> omega
      rw [hbeq, signR_mul_self, R.one_mul]
      cases Classical.em (c % 2 ^ L' = c' % 2 ^ L') with
      | inl hmeq =>
        have hcc' : c = c' := by
          rw [← Nat.div_add_mod c (2 ^ L'), ← Nat.div_add_mod c' (2 ^ L'), hdiv_eq, hmeq]
        simp [hmeq, hcc', R.ofNat_add]
      | inr hmne =>
        have hcc' : c ≠ c' := fun h => hmne (by rw [h])
        simp [hmne, hcc', R.add_zero]
    | inr hbne =>
      have hcc' : c ≠ c' := fun h => hbne (by subst h; rfl)
      have hprod : signR b_c * signR b_c' = -(1 : R) := by
        cases h1 : b_c <;> cases h2 : b_c' <;> simp_all [signR, R.one_mul, R.mul_neg, R.neg_mul]
      rw [hprod, R.neg_mul, R.one_mul, R.add_neg_cancel]
      simp [hcc']

/-- Partition of `T ∩ Cyl [b]` into the `2^L` cylinders `Cyl (b :: wordOfNat L c)`. -/
private theorem finUnion_cyl_half_partition (b : Bool) (L : Nat) (T : Omega → Prop) :
    mStar (fun ω => T ω ∧ Cyl [b] ω) =
    realSum (fun c => mStar (fun ω => T ω ∧ Cyl (b :: wordOfNat L c) ω)) (2 ^ L) := by
  let A : Nat → Omega → Prop := fun c => if c < 2 ^ L then Cyl (b :: wordOfNat L c) else fun _ => False
  have hA : ∀ c, CaratheodoryMeas (A c) := fun c => by
    dsimp only [A]; split
    · exact cyl_meas _
    · exact meas_empty
  have hdisj : PairwiseDisjoint A := by
    intro c1 c2 ω hne h1 h2
    dsimp only [A] at h1 h2
    split at h1
    · split at h2
      · rename_i hc1 hc2
        apply hne
        apply wordOfNat_inj hc1 hc2
        apply List.ext_getElem
        · rw [wordOfNat_length, wordOfNat_length]
        · intro k hk1 hk2
          have e1 := h1 (k + 1) (by simp [wordOfNat_length]; rw [wordOfNat_length] at hk1; omega)
          have e2 := h2 (k + 1) (by simp [wordOfNat_length]; rw [wordOfNat_length] at hk2; omega)
          simp only [List.getElem_cons_succ] at e1 e2
          rw [← e1, e2]
      · exact h2
    · exact h1
  have hpart := meas_disjoint_finUnion A hA hdisj T (2 ^ L)
  have eL : mStar (fun ω => T ω ∧ finUnion A (2 ^ L) ω) = mStar (fun ω => T ω ∧ Cyl [b] ω) := by
    apply mStar_eq_of_iff; intro ω
    constructor
    · rintro ⟨hT, hfin⟩
      rcases (finUnion_iff A (2 ^ L) ω).mp hfin with ⟨c, hc, hAc⟩
      dsimp only [A] at hAc; simp [hc] at hAc
      refine ⟨hT, fun i hi => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hAc 0 (by simp)
    · rintro ⟨hT, hcb⟩
      let c := natOfOmega L (fun i => ω (i + 1))
      have hc_lt : c < 2 ^ L := natOfOmega_lt L _
      refine ⟨hT, (finUnion_iff A (2 ^ L) ω).mpr ⟨c, hc_lt, ?_⟩⟩
      dsimp only [A]; simp only [hc_lt, ↓reduceIte]
      intro i hi
      cases i with
      | zero => exact hcb 0 Nat.zero_lt_one
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < (wordOfNat L c).length := by simp at hi; omega
        exact wordOfNat_natOfOmega L (fun i => ω (i + 1)) j hj
  rw [← eL, hpart]
  have haux : ∀ k, k ≤ 2 ^ L →
      realSum (fun c => mStar (fun ω => T ω ∧ A c ω)) k =
      realSum (fun c => mStar (fun ω => T ω ∧ Cyl (b :: wordOfNat L c) ω)) k := by
    intro k; induction k with | zero => intro _; rfl | succ m ihm =>
      intro hm; simp only [realSum, ihm (by omega)]; congr 1
      apply mStar_eq_of_iff; intro ω; dsimp only [A]
      have hm' : m < 2 ^ L := by omega
      simp [hm']
  exact haux (2 ^ L) (Nat.le_refl _)

private theorem walshInt_half_partition (b : Bool) (n L : Nat) (hn : n < 2 ^ L) (Y : Omega → Prop) :
    walshInt b n Y =
    realSum (fun c => signR (walshBit L n (padWord (false :: wordOfNat L c))) *
                      mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c) ω)) (2 ^ L) := by
  unfold walshInt
  have hp := finUnion_cyl_half_partition b L (fun ω => Y ω ∧ WPos n ω)
  have hneg := finUnion_cyl_half_partition b L (fun ω => Y ω ∧ WNeg n ω)
  have ep : mStar (fun ω => Y ω ∧ Cyl [b] ω ∧ WPos n ω) = mStar (fun ω => (Y ω ∧ WPos n ω) ∧ Cyl [b] ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩)
  have en : mStar (fun ω => Y ω ∧ Cyl [b] ω ∧ WNeg n ω) = mStar (fun ω => (Y ω ∧ WNeg n ω) ∧ Cyl [b] ω) :=
    mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩)
  rw [ep, hp, en, hneg]
  have hsub_sum : ∀ (f g : Nat → R) (k : Nat), realSum f k - realSum g k = realSum (fun i => f i - g i) k := by
    intro f g k; induction k with
    | zero => change (0 : R) + -(0 : R) = 0; rw [R.neg_zero, R.add_zero]
    | succ m ih =>
      simp only [realSum]; rw [← ih]
      change (realSum f m + f m) + -(realSum g m + g m) = (realSum f m + -realSum g m) + (f m + -g m)
      rw [R.neg_add]
      calc (realSum f m + f m) + (-realSum g m + -g m)
          = realSum f m + (f m + (-realSum g m + -g m)) := R.add_assoc _ _ _
        _ = realSum f m + ((-realSum g m + f m) + -g m) := by
              rw [← R.add_assoc (f m), R.add_comm (f m) (-realSum g m)]
        _ = realSum f m + (-realSum g m + (f m + -g m)) := by rw [R.add_assoc (-realSum g m)]
        _ = _ := (R.add_assoc _ _ _).symm
  rw [hsub_sum]
  congr 1; funext c
  have hw_const : ∀ ω, Cyl (b :: wordOfNat L c) ω →
      walshSign n ω = walshBit L n (padWord (false :: wordOfNat L c)) := fun ω hc => by
    rw [walshSign_eq_walshBit hn ω]
    apply walshBit_congr; intro j hj
    have hj1 : j + 1 < (b :: wordOfNat L c).length := by simp [wordOfNat_length]; omega
    have hj1' : j + 1 < (false :: wordOfNat L c).length := by simp [wordOfNat_length]; omega
    rw [hc (j + 1) hj1]
    unfold padWord; simp only [hj1', ↓reduceDIte, List.getElem_cons_succ]
  cases hs : walshBit L n (padWord (false :: wordOfNat L c)) with
  | false =>
    simp only [signR, Bool.false_eq_true, ↓reduceIte, R.one_mul]
    have e1 : mStar (fun ω => (Y ω ∧ WPos n ω) ∧ Cyl (b :: wordOfNat L c) ω) =
              mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c) ω) :=
      mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨hY, _⟩, hc⟩ => ⟨hY, hc⟩,
        fun ⟨hY, hc⟩ => ⟨⟨hY, by unfold WPos; rw [hw_const ω hc, hs]⟩, hc⟩⟩)
    have e2 : mStar (fun ω => (Y ω ∧ WNeg n ω) ∧ Cyl (b :: wordOfNat L c) ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨_, hwn⟩, hc⟩ => by
        unfold WNeg at hwn; rw [hw_const ω hc, hs] at hwn; exact Bool.noConfusion hwn, False.elim⟩)
    rw [e1, e2]; change mStar _ + -(0 : R) = mStar _; rw [R.neg_zero, R.add_zero]
  | true =>
    simp only [signR, ↓reduceIte, R.neg_mul, R.one_mul]
    have e1 : mStar (fun ω => (Y ω ∧ WPos n ω) ∧ Cyl (b :: wordOfNat L c) ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨_, hwp⟩, hc⟩ => by
        unfold WPos at hwp; rw [hw_const ω hc, hs] at hwp; exact Bool.noConfusion hwp, False.elim⟩)
    have e2 : mStar (fun ω => (Y ω ∧ WNeg n ω) ∧ Cyl (b :: wordOfNat L c) ω) =
              mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c) ω) :=
      mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨hY, _⟩, hc⟩ => ⟨hY, hc⟩,
        fun ⟨hY, hc⟩ => ⟨⟨hY, by unfold WNeg; rw [hw_const ω hc, hs]⟩, hc⟩⟩)
    rw [e1, e2]; change (0 : R) + -mStar _ = -mStar _; rw [R.zero_add]

/-- If all positive Walsh integrals of `Y` on `Ω_b` vanish, then for every cylinder
    `Cyl (b :: wordOfNat L c)`, `m(Y ∩ Cyl (b :: wordOfNat L c)) = (1/2)^L * m(Y ∩ Ω_b)`. -/
private theorem walsh_zero_cyl_eq (b : Bool) (Y : Omega → Prop)
    (hzero : ∀ n, 1 ≤ n → walshInt b n Y = 0) (L c : Nat) (hc : c < 2 ^ L) :
    mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c) ω) =
    R.halfPow L * mStar (fun ω => Y ω ∧ Cyl [b] ω) := by
  -- Evaluate S = ∑_{n < 2^L} signR(w_n(c)) * walshInt b n Y in two ways
  have hLHS : realSum (fun n => signR (walshBit L n (padWord (false :: wordOfNat L c))) * walshInt b n Y) (2 ^ L) =
              mStar (fun ω => Y ω ∧ Cyl [b] ω) := by
    rw [realSum_single _ 0 (fun n hn => by rw [hzero n (by omega), R.mul_zero]) (2 ^ L) (Nat.pow_pos (by decide))]
    rw [walshBit_zero]
    simp only [signR, Bool.false_eq_true, ↓reduceIte, R.one_mul]
    unfold walshInt
    have e1 : mStar (fun ω => Y ω ∧ Cyl [b] ω ∧ WPos 0 ω) = mStar (fun ω => Y ω ∧ Cyl [b] ω) :=
      mStar_eq_of_iff (fun _ => ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩⟩)
    have e2 : mStar (fun ω => Y ω ∧ Cyl [b] ω ∧ WNeg 0 ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun _ => ⟨fun ⟨_, _, hwn⟩ => Bool.noConfusion hwn, False.elim⟩)
    rw [e1, e2]; change mStar _ + -(0 : R) = mStar _; rw [R.neg_zero, R.add_zero]
  have hRHS : realSum (fun n => signR (walshBit L n (padWord (false :: wordOfNat L c))) * walshInt b n Y) (2 ^ L) =
              R.ofNat (2 ^ L) * mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c) ω) := by
    have hsub : ∀ k, k ≤ 2 ^ L →
        realSum (fun n => signR (walshBit L n (padWord (false :: wordOfNat L c))) * walshInt b n Y) k =
        realSum (fun n => realSum (fun c' =>
          (signR (walshBit L n (padWord (false :: wordOfNat L c))) *
           signR (walshBit L n (padWord (false :: wordOfNat L c')))) *
          mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c') ω)) (2 ^ L)) k := by
      intro k; induction k with | zero => intro _; rfl | succ m ihm =>
        intro hm; simp only [realSum, ihm (by omega)]; congr 1
        rw [walshInt_half_partition b m L (by omega) Y, ← realSum_mul_left]
        congr 1; funext c'; rw [R.mul_assoc]
    rw [hsub (2 ^ L) (Nat.le_refl _), realSum_swap]
    have hinner : ∀ k, k ≤ 2 ^ L →
        realSum (fun c' => realSum (fun n =>
          (signR (walshBit L n (padWord (false :: wordOfNat L c))) *
           signR (walshBit L n (padWord (false :: wordOfNat L c')))) *
          mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c') ω)) (2 ^ L)) k =
        realSum (fun c' => (if c = c' then R.ofNat (2 ^ L) else 0) *
          mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c') ω)) k := by
      intro k; induction k with | zero => intro _; rfl | succ m ihm =>
        intro hm; simp only [realSum, ihm (by omega)]; congr 1
        have hfact : realSum (fun n =>
            (signR (walshBit L n (padWord (false :: wordOfNat L c))) *
             signR (walshBit L n (padWord (false :: wordOfNat L m)))) *
            mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L m) ω)) (2 ^ L) =
            mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L m) ω) *
            realSum (fun n =>
              signR (walshBit L n (padWord (false :: wordOfNat L c))) *
              signR (walshBit L n (padWord (false :: wordOfNat L m)))) (2 ^ L) := by
          rw [← realSum_mul_left]; congr 1; funext n; rw [R.mul_comm]
        rw [hfact, walsh_orthog L c m hc (by omega), R.mul_comm]
    rw [hinner (2 ^ L) (Nat.le_refl _)]
    rw [realSum_single _ c (fun c' hc' => by
      have hne : c ≠ c' := fun h => hc' h.symm
      simp [hne, R.zero_mul]) (2 ^ L) hc]
    simp
  have heq : R.ofNat (2 ^ L) * mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L c) ω) =
             mStar (fun ω => Y ω ∧ Cyl [b] ω) := hRHS.symm.trans hLHS
  have hmul := congrArg (fun x => R.halfPow L * x) heq
  rw [← R.mul_assoc, R.mul_comm (R.halfPow L) (R.ofNat (2 ^ L)), R.ofNat_pow2_mul_halfPow, R.one_mul] at hmul
  exact hmul

/-- Key uniqueness lemma: if `Y` is measurable and all positive Walsh integrals on `Ω_b` vanish,
    then `m(Y ∩ Ω_b) = 0 ∨ m(Y ∩ Ω_b) = 1/2`. -/
private theorem walsh_zero_measure_dichotomy (b : Bool) (Y : Omega → Prop)
    (hY : CaratheodoryMeas Y) (hzero : ∀ n, 1 ≤ n → walshInt b n Y = 0) :
    mStar (fun ω => Y ω ∧ Cyl [b] ω) = 0 ∨ mStar (fun ω => Y ω ∧ Cyl [b] ω) = R.half := by
  let Yb : Omega → Prop := fun ω => Y ω ∧ Cyl [b] ω
  have hYb_meas : CaratheodoryMeas Yb := meas_inter hY (cyl_meas [b])
  -- Show |m(Yb) - 2 * m(Yb) * m(Yb)| < ε for every ε > 0
  have hquad : mStar Yb = (2 : R) * mStar Yb * mStar Yb := by
    apply R.le_antisymm <;> apply R.le_of_not_lt <;> intro hlt
    · -- Case: 2 * m(Yb)^2 < m(Yb)
      let d := mStar Yb - (2 : R) * mStar Yb * mStar Yb
      have hd : 0 < d := R.sub_pos.mpr hlt
      let ε := R.halfPow 3 * d
      have hε : 0 < ε := R.mul_pos (R.halfPow_pos 3) hd
      -- Cover Yb within ε
      rcases exists_cover_lt Yb hε with ⟨cov, hcov, hM⟩
      -- Pick N so tail of cov has sum ≤ ε
      let S : R := R.sSup (fun x => ∃ n, x = realSum (fun k => optWeight (cov k)) n)
        ⟨0, 0, rfl⟩ ⟨mStar Yb + ε, fun _ ⟨n, hx⟩ => hx ▸ hM n⟩
      have hS_le : S ≤ mStar Yb + ε := R.sSup_le (fun _ ⟨n, hx⟩ => hx ▸ hM n)
      have hN_ex : ∃ N, S - ε < realSum (fun k => optWeight (cov k)) N := by
        cases Classical.em (∃ N, S - ε < realSum (fun k => optWeight (cov k)) N) with
        | inl e => exact e
        | inr hno =>
          exfalso
          have hle : S ≤ S - ε := R.sSup_le (fun _ ⟨n, hx⟩ => hx ▸ R.le_of_not_lt (fun h => hno ⟨n, h⟩))
          have hlt2 : S - ε < S := by
            have := R.add_lt_add_right (R.neg_lt_neg hε) S
            rw [R.neg_zero, R.zero_add, R.add_comm] at this; exact this
          exact R.not_lt_of_ge hle hlt2
      rcases hN_ex with ⟨N, hN⟩
      -- Let U = (finUnion (optCyl ∘ cov) N) ∩ Cyl [b]
      let U : Omega → Prop := fun ω => finUnion (fun k => optCyl (cov k)) N ω ∧ Cyl [b] ω
      have hcov_meas : ∀ k, CaratheodoryMeas (optCyl (cov k)) := fun k => by
        cases cov k with
        | none => exact meas_empty
        | some w => exact cyl_meas w
      have hU_meas : CaratheodoryMeas U := meas_inter (finUnion_meas _ hcov_meas N) (cyl_meas [b])
      -- Let L = max_{k < N} |cov k|
      let optLen : Option (List Bool) → Nat | none => 0 | some u => u.length
      let maxLen : Nat → Nat := fun k => Nat.rec 0 (fun i cur => max cur (optLen (cov i))) k
      have hLn : ∀ k n, n < k → optLen (cov n) ≤ maxLen k := fun k => by
        induction k with
        | zero => intro n hn; omega
        | succ j ih =>
          intro n hn
          cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with
          | inl hlt2 => exact Nat.le_trans (ih n hlt2) (Nat.le_max_left _ _)
          | inr heq => subst heq; exact Nat.le_max_right _ _
      let L := maxLen N
      -- On every cylinder Cyl (b :: wordOfNat L c), membership in U is constant!
      have hU_const : ∀ c (ω : Omega), Cyl (b :: wordOfNat L c) ω →
          (U ω ↔ U (padWord (b :: wordOfNat L c))) := by
        intro c ω hc
        have hcyl_const : ∀ k, k < N → (optCyl (cov k) ω ↔ optCyl (cov k) (padWord (b :: wordOfNat L c))) := by
          intro k hk
          cases hck : cov k with
          | none => exact Iff.rfl
          | some u =>
            have huL : u.length ≤ L := by have := hLn N k hk; simp [optLen, hck] at this; exact this
            constructor
            · intro h i hi
              have hiL : i < (b :: wordOfNat L c).length := by simp [wordOfNat_length]; omega
              have h1 : ω i = u[i] := h i hi
              have h2 : ω i = (b :: wordOfNat L c)[i]'hiL := hc i hiL
              change padWord (b :: wordOfNat L c) i = u[i]
              unfold padWord; simp only [hiL, ↓reduceDIte]; rw [← h2, h1]
            · intro h i hi
              have hiL : i < (b :: wordOfNat L c).length := by simp [wordOfNat_length]; omega
              have h1 : padWord (b :: wordOfNat L c) i = u[i] := h i hi
              have h2 : ω i = (b :: wordOfNat L c)[i]'hiL := hc i hiL
              unfold padWord at h1; simp only [hiL, ↓reduceDIte] at h1
              rw [h2, h1]
        have hb1 : Cyl [b] ω := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hc 0 (by simp)
        have hb2 : Cyl [b] (padWord (b :: wordOfNat L c)) := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; unfold padWord; simp
        constructor
        · rintro ⟨hfin, _⟩
          rcases (finUnion_iff _ N ω).mp hfin with ⟨k, hk, hck⟩
          exact ⟨(finUnion_iff _ N _).mpr ⟨k, hk, (hcyl_const k hk).mp hck⟩, hb2⟩
        · rintro ⟨hfin, _⟩
          rcases (finUnion_iff _ N _).mp hfin with ⟨k, hk, hck⟩
          exact ⟨(finUnion_iff _ N ω).mpr ⟨k, hk, (hcyl_const k hk).mpr hck⟩, hb1⟩
      -- Hence m(Yb ∩ U) = 2 * m(U) * m(Yb)!
      have hYU_eq : mStar (fun ω => Yb ω ∧ U ω) = (2 : R) * mStar U * mStar Yb := by
        have h1 := finUnion_cyl_half_partition b L (fun ω => Y ω ∧ U ω)
        have e1 : mStar (fun ω => Yb ω ∧ U ω) = mStar (fun ω => (Y ω ∧ U ω) ∧ Cyl [b] ω) :=
          mStar_eq_of_iff (fun _ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩)
        have h2 := finUnion_cyl_half_partition b L U
        have e2 : mStar U = mStar (fun ω => U ω ∧ Cyl [b] ω) :=
          mStar_eq_of_iff (fun _ => ⟨fun h => ⟨h, h.2⟩, fun h => h.1⟩)
        have hrearr : (2 : R) * mStar U * mStar Yb =
            ((2 : R) * mStar Yb) * realSum (fun c => mStar (fun ω => U ω ∧ Cyl (b :: wordOfNat L c) ω)) (2 ^ L) := by
          rw [e2, h2, R.mul_assoc (2 : R), R.mul_comm (realSum _ _) (mStar Yb), ← R.mul_assoc (2 : R)]
        rw [e1, h1, hrearr, ← realSum_mul_left]
        have haux : ∀ k, k ≤ 2 ^ L →
            realSum (fun c => mStar (fun ω => (Y ω ∧ U ω) ∧ Cyl (b :: wordOfNat L c) ω)) k =
            realSum (fun c => ((2 : R) * mStar Yb) * mStar (fun ω => U ω ∧ Cyl (b :: wordOfNat L c) ω)) k := by
          intro k; induction k with | zero => intro _; rfl | succ m ihm =>
            intro hm; simp only [realSum, ihm (by omega)]; congr 1
            cases Classical.em (U (padWord (b :: wordOfNat L m))) with
            | inl hUm =>
              have eL' : mStar (fun ω => (Y ω ∧ U ω) ∧ Cyl (b :: wordOfNat L m) ω) =
                         mStar (fun ω => Y ω ∧ Cyl (b :: wordOfNat L m) ω) :=
                mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨hY, _⟩, hc⟩ => ⟨hY, hc⟩,
                  fun ⟨hY, hc⟩ => ⟨⟨hY, (hU_const m ω hc).mpr hUm⟩, hc⟩⟩)
              have eR' : mStar (fun ω => U ω ∧ Cyl (b :: wordOfNat L m) ω) =
                         mStar (Cyl (b :: wordOfNat L m)) :=
                mStar_eq_of_iff (fun ω => ⟨fun h => h.2, fun hc => ⟨(hU_const m ω hc).mpr hUm, hc⟩⟩)
              rw [eL', eR', walsh_zero_cyl_eq b Y hzero L m (by omega), mStar_cyl]
              have hlen : (b :: wordOfNat L m).length = L + 1 := by simp [wordOfNat_length]
              rw [hlen]
              change R.halfPow L * mStar Yb = ((2 : R) * mStar Yb) * (R.half * R.halfPow L)
              calc R.halfPow L * mStar Yb
                  = 1 * (R.halfPow L * mStar Yb) := (R.one_mul _).symm
                _ = (R.half * (2 : R)) * (R.halfPow L * mStar Yb) := by rw [R.half_mul_two]
                _ = ((2 : R) * mStar Yb) * (R.half * R.halfPow L) := by
                      rw [R.mul_comm R.half (2 : R), R.mul_assoc (2 : R) R.half,
                          R.mul_comm R.half (R.halfPow L * mStar Yb), R.mul_assoc (R.halfPow L) (mStar Yb) R.half,
                          R.mul_comm (mStar Yb) R.half, ← R.mul_assoc (R.halfPow L) R.half (mStar Yb),
                          R.mul_comm (R.halfPow L) R.half, R.mul_comm (R.half * R.halfPow L) (mStar Yb),
                          ← R.mul_assoc (2 : R) (mStar Yb)]
            | inr hnUm =>
              have eL' : mStar (fun ω => (Y ω ∧ U ω) ∧ Cyl (b :: wordOfNat L m) ω) = 0 := by
                rw [← mStar_empty]
                exact mStar_eq_of_iff (fun ω => ⟨fun ⟨⟨_, hU⟩, hc⟩ => hnUm ((hU_const m ω hc).mp hU), False.elim⟩)
              have eR' : mStar (fun ω => U ω ∧ Cyl (b :: wordOfNat L m) ω) = 0 := by
                rw [← mStar_empty]
                exact mStar_eq_of_iff (fun ω => ⟨fun ⟨hU, hc⟩ => hnUm ((hU_const m ω hc).mp hU), False.elim⟩)
              rw [eL', eR', R.mul_zero]
        exact haux (2 ^ L) (Nat.le_refl _)
      -- Bounds: m(Yb \ U) ≤ ε and m(U) ≤ m(Yb) + ε
      have hYb_minus_U : mStar (fun ω => Yb ω ∧ ¬ U ω) ≤ ε := by
        apply mStar_le_of_cover
        refine ⟨fun k => cov (N + k), ?_, ?_⟩
        · rintro ω ⟨hYb, hnU⟩
          rcases hcov ω hYb with ⟨k, hk⟩
          cases Nat.lt_or_ge k N with
          | inl hlt2 => exact False.elim (hnU ⟨(finUnion_iff _ N ω).mpr ⟨k, hlt2, hk⟩, hYb.2⟩)
          | inr hge =>
            refine ⟨k - N, ?_⟩
            have hadd : N + (k - N) = k := by omega
            simpa [hadd] using hk
        · intro K
          have hsum := realSum_split_add (fun k => optWeight (cov k)) N K
          have hleS : realSum (fun k => optWeight (cov k)) (N + K) ≤ S := R.le_sSup ⟨N + K, rfl⟩
          rw [hsum] at hleS
          have h1 := R.add_le_add_right hleS (-realSum (fun k => optWeight (cov k)) N)
          rw [R.add_comm (realSum _ N), R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
          have h2 : S - realSum (fun k => optWeight (cov k)) N ≤ ε := by
            have := R.add_le_add_right (R.le_of_lt hN) (ε - realSum (fun k => optWeight (cov k)) N)
            have eL : S - ε + (ε - realSum (fun k => optWeight (cov k)) N) =
                      S - realSum (fun k => optWeight (cov k)) N := by
              change S + -ε + (ε + -realSum _ N) = S + -realSum _ N
              rw [R.add_assoc, ← R.add_assoc (-ε) ε, R.add_comm (-ε) ε, R.add_neg_cancel, R.zero_add]
            have eR : realSum (fun k => optWeight (cov k)) N + (ε - realSum (fun k => optWeight (cov k)) N) = ε := by
              change realSum _ N + (ε + -realSum _ N) = ε
              rw [R.add_comm ε (-realSum _ N), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
            rwa [eL, eR] at this
          exact R.le_trans h1 h2
      have hU_le : mStar U ≤ mStar Yb + ε := by
        have hle1 : mStar U ≤ mStar (finUnion (fun k => optCyl (cov k)) N) := mStar_mono (fun _ h => h.1)
        have hle2 : mStar (finUnion (fun k => optCyl (cov k)) N) ≤ realSum (fun k => optWeight (cov k)) N := by
          apply mStar_le_of_cover
          refine ⟨fun k => if k < N then cov k else none, ?_, ?_⟩
          · intro ω hfin
            rcases (finUnion_iff _ N ω).mp hfin with ⟨k, hk, hck⟩
            exact ⟨k, by simp [hk, hck]⟩
          · intro M
            have haux : ∀ k, realSum (fun j => optWeight (if j < N then cov j else none)) k ≤
                             realSum (fun j => optWeight (cov j)) N := by
              intro k
              cases Nat.le_total k N with
              | inl hkN =>
                have heq : realSum (fun j => optWeight (if j < N then cov j else none)) k =
                           realSum (fun j => optWeight (cov j)) k := by
                  have h' : ∀ r, r ≤ k → realSum (fun j => optWeight (if j < N then cov j else none)) r =
                                         realSum (fun j => optWeight (cov j)) r := by
                    intro r; induction r with | zero => intro _; rfl | succ m ihm =>
                      intro hm; simp only [realSum, ihm (by omega)]
                      have : m < N := by omega
                      simp [this]
                  exact h' k (Nat.le_refl k)
                rw [heq]; exact realSum_le_of_le (fun _ => optWeight_nonneg _) hkN
              | inr hNk =>
                have hsplit : k = N + (k - N) := by omega
                rw [hsplit, realSum_split_add]
                have hfirst : realSum (fun j => optWeight (if j < N then cov j else none)) N =
                              realSum (fun j => optWeight (cov j)) N := by
                  have h' : ∀ r, r ≤ N → realSum (fun j => optWeight (if j < N then cov j else none)) r =
                                         realSum (fun j => optWeight (cov j)) r := by
                    intro r; induction r with | zero => intro _; rfl | succ m ihm =>
                      intro hm; simp only [realSum, ihm (by omega)]
                      have : m < N := by omega
                      simp [this]
                  exact h' N (Nat.le_refl N)
                have htail : realSum (fun j => optWeight (if N + j < N then cov (N + j) else none)) (k - N) = 0 := by
                  have hfun0 : (fun j => optWeight (if N + j < N then cov (N + j) else none)) = fun _ => 0 := by
                    funext j
                    have hnot : ¬ (N + j < N) := by omega
                    simp only [hnot, ↓reduceIte]
                    rfl
                  rw [hfun0, realSum_const_zero]
                rw [hfirst, htail, R.add_zero]; exact R.le_refl _
            exact haux M
        exact R.le_trans hle1 (R.le_trans hle2 (hM N))
      -- Combine: m(Yb) = m(Yb ∩ U) + m(Yb \ U) ≤ 2 * (m(Yb) + ε) * m(Yb) + ε ≤ 2 * m(Yb)^2 + 2 * ε
      have hYb_split := hU_meas Yb
      have hYb_le_half : mStar Yb ≤ R.half := by
        have h1 : mStar Yb ≤ mStar (Cyl [b]) := mStar_mono (fun _ h => h.2)
        rw [mStar_cyl] at h1
        have h2 : R.halfPow 1 = R.half := R.mul_one R.half
        simpa [h2] using h1
      have hcomb : mStar Yb ≤ (2 : R) * mStar Yb * mStar Yb + (ε + ε) := by
        conv => lhs; rw [hYb_split, hYU_eq]
        have h2nn : (0 : R) ≤ (2 : R) := R.ofNat_le_of_le (Nat.zero_le 2)
        have h1 : (2 : R) * mStar U * mStar Yb ≤ (2 : R) * (mStar Yb + ε) * mStar Yb := by
          apply R.mul_le_mul_of_nonneg_right _ (mStar_nonneg Yb)
          exact R.mul_le_mul_of_nonneg_left hU_le h2nn
        have h2 : (2 : R) * (mStar Yb + ε) * mStar Yb = (2 : R) * mStar Yb * mStar Yb + ε * ((2 : R) * mStar Yb) := by
          rw [R.mul_add, R.add_mul, R.mul_comm (2 : R) ε, R.mul_assoc ε (2 : R) (mStar Yb)]
        have h3 : (2 : R) * mStar Yb ≤ 1 := by
          have := R.mul_le_mul_of_nonneg_left hYb_le_half h2nn
          rwa [R.mul_comm (2 : R) R.half, R.half_mul_two] at this
        have h4 : ε * ((2 : R) * mStar Yb) ≤ ε := by
          have := R.mul_le_mul_of_nonneg_left h3 (R.le_of_lt hε); rwa [R.mul_one] at this
        rw [h2] at h1
        have hstep1 := R.add_le_add h1 hYb_minus_U
        have hstep2 : ((2 : R) * mStar Yb * mStar Yb + ε * ((2 : R) * mStar Yb)) + ε ≤
                      ((2 : R) * mStar Yb * mStar Yb + ε) + ε :=
          R.add_le_add (R.add_le_add (R.le_refl ((2 : R) * mStar Yb * mStar Yb)) h4) (R.le_refl ε)
        have hstep3 := R.le_trans hstep1 hstep2
        rwa [R.add_assoc ((2 : R) * mStar Yb * mStar Yb) ε ε] at hstep3
      have h2ε_lt : ε + ε < d := by
        have h1 : ε + ε = R.halfPow 2 * d := by
          change R.halfPow 3 * d + R.halfPow 3 * d = R.halfPow 2 * d
          rw [← R.add_mul, R.halfPow_succ_add_self]
        rw [h1]
        have hlt1 : R.halfPow 2 < 1 := by
          have hsum := R.halfPow_succ_add_self 1
          have hsum0 := R.halfPow_succ_add_self 0
          have hlt_a : R.halfPow 2 < R.halfPow 1 := by
            have := R.add_lt_add_right (R.halfPow_pos 2) (R.halfPow 2); rwa [R.zero_add, hsum] at this
          have hlt_b : R.halfPow 1 < 1 := by
            have := R.add_lt_add_right (R.halfPow_pos 1) (R.halfPow 1); rwa [R.zero_add, hsum0] at this
          exact R.lt_trans hlt_a hlt_b
        have hdiff := R.mul_pos (R.sub_pos.mpr hlt1) hd
        rw [R.sub_mul, R.one_mul] at hdiff
        exact R.sub_pos.mp hdiff
      have hlt_final := R.add_lt_add_right h2ε_lt ((2 : R) * mStar Yb * mStar Yb)
      have heqR : d + (2 : R) * mStar Yb * mStar Yb = mStar Yb := by
        change mStar Yb + -((2 : R) * mStar Yb * mStar Yb) + (2 : R) * mStar Yb * mStar Yb = mStar Yb
        rw [R.add_assoc, R.add_comm (-((2 : R) * mStar Yb * mStar Yb)), R.add_neg_cancel, R.add_zero]
      rw [heqR, R.add_comm (ε + ε)] at hlt_final
      exact R.not_lt_of_ge hcomb hlt_final
    · -- Case: m(Yb) < 2 * m(Yb)^2 — impossible since m(Yb) ≤ 1/2!
      have hYb_le_half : mStar Yb ≤ R.half := by
        have h1 : mStar Yb ≤ mStar (Cyl [b]) := mStar_mono (fun _ h => h.2)
        rw [mStar_cyl] at h1
        have h2 : R.halfPow 1 = R.half := R.mul_one R.half
        simpa [h2] using h1
      have h3 : (2 : R) * mStar Yb ≤ 1 := by
        have h2nn : (0 : R) ≤ (2 : R) := R.ofNat_le_of_le (Nat.zero_le 2)
        have := R.mul_le_mul_of_nonneg_left hYb_le_half h2nn
        rwa [R.mul_comm (2 : R) R.half, R.half_mul_two] at this
      have h4 : (2 : R) * mStar Yb * mStar Yb ≤ mStar Yb := by
        have := R.mul_le_mul_of_nonneg_right h3 (mStar_nonneg Yb); rwa [R.one_mul] at this
      exact R.not_lt_of_ge h4 hlt
  -- Now mStar Yb * (1 - 2 * mStar Yb) = 0
  have hprod0 : mStar Yb * (1 - (2 : R) * mStar Yb) = 0 := by
    rw [R.mul_sub, R.mul_one, ← R.mul_assoc, R.mul_comm (mStar Yb) (2 : R), ← hquad, R.sub_self]
  cases R.mul_eq_zero hprod0 with
  | inl h0 => exact Or.inl h0
  | inr h1 =>
    right
    have heq1 : (2 : R) * mStar Yb = 1 := by
      have := congrArg (fun x => x + (2 : R) * mStar Yb) h1
      change 1 + -((2 : R) * mStar Yb) + (2 : R) * mStar Yb = 0 + (2 : R) * mStar Yb at this
      rw [R.add_assoc, R.add_comm (-((2 : R) * mStar Yb)), R.add_neg_cancel, R.add_zero, R.zero_add] at this
      exact this.symm
    have hmul := congrArg (fun x => R.half * x) heq1
    rw [← R.mul_assoc, R.half_mul_two, R.one_mul, R.mul_one] at hmul
    exact hmul

/-- The target point `p = (1/2, 0, 0, ...) ∈ c_0(ℕ)`. -/
noncomputable def targetP : C0 := counterMu.val (Cyl [false])

theorem walshInt_cyl_single (b1 b2 : Bool) (n : Nat) (hn : 1 ≤ n) :
    walshInt b1 n (Cyl [b2]) = 0 := by
  cases Classical.em (b1 = b2) with
  | inr hne =>
    unfold walshInt
    have e1 : mStar (fun ω => Cyl [b2] ω ∧ Cyl [b1] ω ∧ WPos n ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h2, h1, _⟩ =>
        hne ((h1 0 Nat.zero_lt_one).symm.trans (h2 0 Nat.zero_lt_one)), False.elim⟩)
    have e2 : mStar (fun ω => Cyl [b2] ω ∧ Cyl [b1] ω ∧ WNeg n ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h2, h1, _⟩ =>
        hne ((h1 0 Nat.zero_lt_one).symm.trans (h2 0 Nat.zero_lt_one)), False.elim⟩)
    rw [e1, e2, R.sub_self]
  | inl heq =>
    subst heq
    have hlt : n < 2 ^ n := R.lt_pow2 n
    rw [walshInt_half_partition b1 n n hlt (Cyl [b1])]
    have hconst : ∀ k, k ≤ 2 ^ n →
        realSum (fun c => signR (walshBit n n (padWord (false :: wordOfNat n c))) *
                          mStar (fun ω => Cyl [b1] ω ∧ Cyl (b1 :: wordOfNat n c) ω)) k =
        realSum (fun c => R.halfPow (n + 1) * signR (walshBit n n (padWord (false :: wordOfNat n c)))) k := by
      intro k; induction k with | zero => intro _; rfl | succ m ihm =>
        intro hm; simp only [realSum, ihm (by omega)]; congr 1
        have e1 : mStar (fun ω => Cyl [b1] ω ∧ Cyl (b1 :: wordOfNat n m) ω) = mStar (Cyl (b1 :: wordOfNat n m)) :=
          mStar_eq_of_iff (fun ω => ⟨fun h => h.2, fun hc => ⟨fun i hi => by
            have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact hc 0 (by simp), hc⟩⟩)
        rw [e1, mStar_cyl]
        have hlen : (b1 :: wordOfNat n m).length = n + 1 := by simp [wordOfNat_length]
        rw [hlen, R.mul_comm]
    rw [hconst (2 ^ n) (Nat.le_refl _), realSum_mul_left]
    -- Show ∑_{c < 2^n} signR (walshBit n n (padWord (false :: wordOfNat n c))) = 0 by flipping a bit of n!
    -- Even faster: use walsh_orthog? Wait: walsh_orthog sums over n, here we sum over c!
    -- Notice: walshBit n n (padWord (false :: wordOfNat n c)) = walshBit n c (padWord (false :: wordOfNat n n))!
    -- YES! By symmetry of inner product ⟨n, c⟩ mod 2!
    have hsymm : ∀ (d a b : Nat),
        walshBit d a (padWord (false :: wordOfNat d b)) =
        walshBit d b (padWord (false :: wordOfNat d a)) := by
      intro d a b
      have hget : ∀ (m : Nat) (k : Nat) (hk : k < m) (v : Nat),
          (wordOfNat m v)[k]'(by rw [wordOfNat_length]; exact hk) = ((v / (2 ^ k)) % 2 == 1) := by
        intro m; induction m with | zero => intro k hk; omega | succ m' ihm =>
          intro k hk v; cases k with | zero => simp [wordOfNat] | succ k' =>
            simp only [wordOfNat, List.getElem_cons_succ]
            rw [ihm k' (by omega) (v / 2), Nat.div_div_eq_div_mul, Nat.mul_comm 2, ← Nat.pow_succ]
      suffices ∀ k, k ≤ d →
          walshBit k a (padWord (false :: wordOfNat d b)) =
          walshBit k b (padWord (false :: wordOfNat d a)) from this d (Nat.le_refl d)
      intro k; induction k with | zero => intro _; rfl | succ r ihr =>
        intro hr; simp only [walshBit, ihr (by omega)]
        have hr1 : r + 1 < (false :: wordOfNat d b).length := by simp [wordOfNat_length]; omega
        have hr2 : r + 1 < (false :: wordOfNat d a).length := by simp [wordOfNat_length]; omega
        unfold padWord; simp only [hr1, hr2, ↓reduceDIte, List.getElem_cons_succ, hget d r (by omega)]
        cases ((a / 2 ^ r) % 2 == 1) <;> cases ((b / 2 ^ r) % 2 == 1) <;> rfl
    have hsum0 : realSum (fun c => signR (walshBit n n (padWord (false :: wordOfNat n c)))) (2 ^ n) = 0 := by
      have hrewrite : (fun c => signR (walshBit n n (padWord (false :: wordOfNat n c)))) =
                      (fun c => signR (walshBit n c (padWord (false :: wordOfNat n n))) *
                                signR (walshBit n c (padWord (false :: wordOfNat n 0)))) := by
        funext c
        rw [hsymm n n c, hsymm n c 0, walshBit_zero]
        simp [signR, R.mul_one]
      rw [hrewrite, walsh_orthog n n 0 hlt (Nat.pow_pos (by decide))]
      have hne0 : n ≠ 0 := by omega
      simp [hne0]
    rw [hsum0, R.mul_zero]

theorem counterMu_cyl_true_eq_targetP : counterMu.val (Cyl [true]) = targetP := by
  apply C0.ext; intro j
  cases j with
  | zero =>
    change mStar (Cyl [true]) = mStar (Cyl [false])
    rw [mStar_cyl, mStar_cyl]; rfl
  | succ j' =>
    change counterMuCoord (Cyl [true]) (j' + 1) = counterMuCoord (Cyl [false]) (j' + 1)
    simp only [counterMuCoord]
    split <;> rw [walshInt_cyl_single _ _ (j' / 2 + 1) (by omega),
                  walshInt_cyl_single _ _ (j' / 2 + 1) (by omega)]

/-- Every point `x ∈ R_μ^p` satisfies `x_1 = 0 ∨ x_2 = 0`. -/
theorem subrange_targetP_coord_zero {x : C0} (hx : Subrange counterMu targetP x) :
    x.val 1 = 0 ∨ x.val 2 = 0 := by
  rcases hx with ⟨Y, hY, hYp, E, _, hEY, rfl⟩
  have hY_meas : mStar Y = R.half := by
    have h0 := congrArg (fun v : C0 => v.val 0) hYp
    change mStar Y = mStar (Cyl [false]) at h0
    rw [mStar_cyl] at h0
    have h1 : R.halfPow 1 = R.half := R.mul_one R.half
    simpa [h1] using h0
  have hzeroF : ∀ n, 1 ≤ n → walshInt false n Y = 0 := by
    intro n hn
    have hcoord := congrArg (fun v : C0 => v.val (2 * (n - 1) + 1)) hYp
    change counterMuCoord Y (2 * (n - 1) + 1) = counterMuCoord (Cyl [false]) (2 * (n - 1) + 1) at hcoord
    simp only [counterMuCoord] at hcoord
    have hmod : (2 * (n - 1)) % 2 = 0 := by omega
    have hdiv : (2 * (n - 1)) / 2 + 1 = n := by omega
    simp only [hmod, ↓reduceIte, hdiv] at hcoord
    rw [walshInt_cyl_single false false n hn, R.mul_zero] at hcoord
    cases R.mul_eq_zero hcoord with
    | inl hp0 => exact absurd hp0 (R.lt_iff_le_and_ne.mp (R.halfPow_pos n)).2.symm
    | inr hw0 => exact hw0
  have hzeroT : ∀ n, 1 ≤ n → walshInt true n Y = 0 := by
    intro n hn
    have hcoord := congrArg (fun v : C0 => v.val (2 * (n - 1) + 2)) hYp
    change counterMuCoord Y (2 * (n - 1) + 2) = counterMuCoord (Cyl [false]) (2 * (n - 1) + 2) at hcoord
    simp only [counterMuCoord] at hcoord
    have hmod : (2 * (n - 1) + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * (n - 1) + 1) / 2 + 1 = n := by omega
    simp only [hmod, ↓reduceIte, hdiv] at hcoord
    rw [walshInt_cyl_single true false n hn, R.mul_zero] at hcoord
    cases R.mul_eq_zero hcoord with
    | inl hp0 => exact absurd hp0 (R.lt_iff_le_and_ne.mp (R.halfPow_pos n)).2.symm
    | inr hw0 => exact hw0
  have hdichF := walsh_zero_measure_dichotomy false Y hY hzeroF
  have hdichT := walsh_zero_measure_dichotomy true Y hY hzeroT
  have hY_split : mStar Y = mStar (fun ω => Y ω ∧ Cyl [false] ω) + mStar (fun ω => Y ω ∧ Cyl [true] ω) := by
    have h1 := cyl_meas [false] Y
    have e2 : mStar (fun ω => Y ω ∧ ¬ Cyl [false] ω) = mStar (fun ω => Y ω ∧ Cyl [true] ω) := by
      apply mStar_eq_of_iff; intro ω
      constructor
      · rintro ⟨hY', hnf⟩
        refine ⟨hY', fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        cases h0 : ω 0 with
        | true => rfl
        | false =>
          exfalso; apply hnf; intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; exact h0
      · rintro ⟨hY', ht⟩
        refine ⟨hY', fun hf => ?_⟩
        have h1 := hf 0 Nat.zero_lt_one; have h2 := ht 0 Nat.zero_lt_one
        rw [h1] at h2; exact Bool.noConfusion h2
    rwa [e2] at h1
  have h0_or_0 : mStar (fun ω => Y ω ∧ Cyl [false] ω) = 0 ∨ mStar (fun ω => Y ω ∧ Cyl [true] ω) = 0 := by
    cases hdichF with
    | inl hF0 => exact Or.inl hF0
    | inr hFh =>
      cases hdichT with
      | inl hT0 => exact Or.inr hT0
      | inr hTh =>
        exfalso
        rw [hY_meas, hFh, hTh, R.half_add_half] at hY_split
        have hlt : R.half < 1 := by
          have := R.add_lt_add_right R.half_pos R.half; rwa [R.zero_add, R.half_add_half] at this
        exact (R.lt_iff_le_and_ne.mp hlt).2 hY_split
  cases h0_or_0 with
  | inl hF0 =>
    left
    change R.halfPow 1 * walshInt false 1 E = 0
    have h1 : R.abs (walshInt false 1 E) ≤ 0 := by
      rw [← hF0]
      exact R.le_trans (abs_walshInt_le false 1 E) (mStar_mono (fun ω ⟨hE, hcf⟩ => ⟨hEY ω hE, hcf⟩))
    have hw0 : walshInt false 1 E = 0 := R.abs_eq_zero.mp (R.le_antisymm h1 (R.abs_nonneg _))
    rw [hw0, R.mul_zero]
  | inr hT0 =>
    right
    change R.halfPow 1 * walshInt true 1 E = 0
    have h1 : R.abs (walshInt true 1 E) ≤ 0 := by
      rw [← hT0]
      exact R.le_trans (abs_walshInt_le true 1 E) (mStar_mono (fun ω ⟨hE, hct⟩ => ⟨hEY ω hE, hct⟩))
    have hw0 : walshInt true 1 E = 0 := R.abs_eq_zero.mp (R.le_antisymm h1 (R.abs_nonneg _))
    rw [hw0, R.mul_zero]

/-- Explicit witness `x1 = μ(Cyl [false, false]) ∈ R_μ^p` with `x1_1 = 1/8, x1_2 = 0`. -/
private theorem witness1_props :
    Subrange counterMu targetP (counterMu.val (Cyl [false, false])) ∧
    (counterMu.val (Cyl [false, false])).val 1 = R.halfPow 3 ∧
    (counterMu.val (Cyl [false, false])).val 2 = 0 := by
  refine ⟨⟨Cyl [false], cyl_meas [false], rfl, Cyl [false, false], cyl_meas [false, false],
    fun ω h i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact h 0 (by decide), rfl⟩, ?_, ?_⟩
  · change R.halfPow 1 * walshInt false 1 (Cyl [false, false]) = R.halfPow 3
    unfold walshInt
    have e1 : mStar (fun ω => Cyl [false, false] ω ∧ Cyl [false] ω ∧ WPos 1 ω) = R.halfPow 2 := by
      have hcyl2 : mStar (Cyl [false, false]) = R.halfPow 2 := mStar_cyl [false, false]
      rw [← hcyl2]
      apply mStar_eq_of_iff; intro ω
      refine ⟨fun h => h.1, fun hc => ⟨hc, fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hc 0 (by decide), by
        unfold WPos; rw [walshSign_one]; exact hc 1 (by decide)⟩⟩
    have e2 : mStar (fun ω => Cyl [false, false] ω ∧ Cyl [false] ω ∧ WNeg 1 ω) = 0 := by
      rw [← mStar_empty]
      apply mStar_eq_of_iff; intro ω
      refine ⟨fun ⟨hc, _, hwn⟩ => ?_, False.elim⟩
      unfold WNeg at hwn; rw [walshSign_one] at hwn
      have h1 := hc 1 (by decide); rw [h1] at hwn; exact Bool.noConfusion hwn
    rw [e1, e2]
    change R.halfPow 1 * (R.halfPow 2 + -(0 : R)) = R.halfPow 3
    rw [R.neg_zero, R.add_zero, ← R.halfPow_add]
  · change R.halfPow 1 * walshInt true 1 (Cyl [false, false]) = 0
    unfold walshInt
    have e1 : mStar (fun ω => Cyl [false, false] ω ∧ Cyl [true] ω ∧ WPos 1 ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2, _⟩ => by
        have a := h1 0 (by decide); have b := h2 0 Nat.zero_lt_one; rw [a] at b; exact Bool.noConfusion b, False.elim⟩)
    have e2 : mStar (fun ω => Cyl [false, false] ω ∧ Cyl [true] ω ∧ WNeg 1 ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2, _⟩ => by
        have a := h1 0 (by decide); have b := h2 0 Nat.zero_lt_one; rw [a] at b; exact Bool.noConfusion b, False.elim⟩)
    rw [e1, e2, R.sub_self, R.mul_zero]

/-- Explicit witness `x2 = μ(Cyl [true, false]) ∈ R_μ^p` with `x2_1 = 0, x2_2 = 1/8`. -/
private theorem witness2_props :
    Subrange counterMu targetP (counterMu.val (Cyl [true, false])) ∧
    (counterMu.val (Cyl [true, false])).val 1 = 0 ∧
    (counterMu.val (Cyl [true, false])).val 2 = R.halfPow 3 := by
  refine ⟨⟨Cyl [true], cyl_meas [true], counterMu_cyl_true_eq_targetP,
    Cyl [true, false], cyl_meas [true, false],
    fun ω h i hi => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact h 0 (by decide), rfl⟩, ?_, ?_⟩
  · change R.halfPow 1 * walshInt false 1 (Cyl [true, false]) = 0
    unfold walshInt
    have e1 : mStar (fun ω => Cyl [true, false] ω ∧ Cyl [false] ω ∧ WPos 1 ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2, _⟩ => by
        have a := h1 0 (by decide); have b := h2 0 Nat.zero_lt_one; rw [a] at b; exact Bool.noConfusion b, False.elim⟩)
    have e2 : mStar (fun ω => Cyl [true, false] ω ∧ Cyl [false] ω ∧ WNeg 1 ω) = 0 := by
      rw [← mStar_empty]
      exact mStar_eq_of_iff (fun ω => ⟨fun ⟨h1, h2, _⟩ => by
        have a := h1 0 (by decide); have b := h2 0 Nat.zero_lt_one; rw [a] at b; exact Bool.noConfusion b, False.elim⟩)
    rw [e1, e2, R.sub_self, R.mul_zero]
  · change R.halfPow 1 * walshInt true 1 (Cyl [true, false]) = R.halfPow 3
    unfold walshInt
    have e1 : mStar (fun ω => Cyl [true, false] ω ∧ Cyl [true] ω ∧ WPos 1 ω) = R.halfPow 2 := by
      have hcyl2 : mStar (Cyl [true, false]) = R.halfPow 2 := mStar_cyl [true, false]
      rw [← hcyl2]
      apply mStar_eq_of_iff; intro ω
      refine ⟨fun h => h.1, fun hc => ⟨hc, fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hc 0 (by decide), by
        unfold WPos; rw [walshSign_one]; exact hc 1 (by decide)⟩⟩
    have e2 : mStar (fun ω => Cyl [true, false] ω ∧ Cyl [true] ω ∧ WNeg 1 ω) = 0 := by
      rw [← mStar_empty]
      apply mStar_eq_of_iff; intro ω
      refine ⟨fun ⟨hc, _, hwn⟩ => ?_, False.elim⟩
      unfold WNeg at hwn; rw [walshSign_one] at hwn
      have h1 := hc 1 (by decide); rw [h1] at hwn; exact Bool.noConfusion hwn
    rw [e1, e2]
    change R.halfPow 1 * (R.halfPow 2 + -(0 : R)) = R.halfPow 3
    rw [R.neg_zero, R.add_zero, ← R.halfPow_add]

/-- The norm closure of `R_{counterMu}^{targetP}` is NOT convex. -/
theorem counterMu_subrange_closure_not_convex :
    ¬ IsConvex C0.banachSpace (InClosure C0.banachSpace (Subrange counterMu targetP)) := by
  intro hconv
  let B := C0.banachSpace
  let x1 := counterMu.val (Cyl [false, false])
  let x2 := counterMu.val (Cyl [true, false])
  have hx1_cl : InClosure B (Subrange counterMu targetP) x1 := fun ε hε =>
    ⟨x1, witness1_props.1, by rw [B.add_neg_cancel, (B.norm_eq_zero B.zero).mpr rfl]; exact hε⟩
  have hx2_cl : InClosure B (Subrange counterMu targetP) x2 := fun ε hε =>
    ⟨x2, witness2_props.1, by rw [B.add_neg_cancel, (B.norm_eq_zero B.zero).mpr rfl]; exact hε⟩
  have hhalf_le1 : R.half ≤ 1 := by
    have := R.add_le_add (R.le_refl R.half) (R.le_of_lt R.half_pos)
    rwa [R.add_zero, R.half_add_half] at this
  let z := B.add (B.smul R.half x1) (B.smul (1 - R.half) x2)
  have hz_cl : InClosure B (Subrange counterMu targetP) z :=
    hconv x1 x2 hx1_cl hx2_cl R.half (R.le_of_lt R.half_pos) hhalf_le1
  have h1mhalf : (1 : R) - R.half = R.half := by
    have := congrArg (fun a => a + -R.half) R.half_add_half
    rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    exact this.symm
  have hz1 : z.val 1 = R.halfPow 4 := by
    change R.half * x1.val 1 + (1 - R.half) * x2.val 1 = R.halfPow 4
    rw [witness1_props.2.1, witness2_props.2.1, R.mul_zero, R.add_zero]
    rfl
  have hz2 : z.val 2 = R.halfPow 4 := by
    change R.half * x1.val 2 + (1 - R.half) * x2.val 2 = R.halfPow 4
    rw [witness1_props.2.2, witness2_props.2.2, R.mul_zero, R.zero_add, h1mhalf]
    rfl
  rcases hz_cl (R.halfPow 4) (R.halfPow_pos 4) with ⟨y, hy_sub, hy_lt⟩
  have hge : R.halfPow 4 ≤ B.norm (B.add z (B.neg y)) := by
    cases subrange_targetP_coord_zero hy_sub with
    | inl hy1 =>
      have h1 := C0.abs_coord_le_norm (C0.add z (C0.neg y)) 1
      change R.abs (z.val 1 + -(y.val 1)) ≤ B.norm (B.add z (B.neg y)) at h1
      rw [hz1, hy1, R.neg_zero, R.add_zero, R.abs_of_nonneg (R.halfPow_nonneg 4)] at h1
      exact h1
    | inr hy2 =>
      have h2 := C0.abs_coord_le_norm (C0.add z (C0.neg y)) 2
      change R.abs (z.val 2 + -(y.val 2)) ≤ B.norm (B.add z (B.neg y)) at h2
      rw [hz2, hy2, R.neg_zero, R.add_zero, R.abs_of_nonneg (R.halfPow_nonneg 4)] at h2
      exact h2
  exact R.not_lt_of_ge hge hy_lt

/-- **Main Theorem (Disproof of Problem 2.23 of M. A. Sofi, Filomat 26:5, 2012, p. 1043):**
    There exist a real Banach space `X`, a measurable space `(Ω, S)`, a Liapunov vector
    measure `μ : S → X` (countably additive, nonatomic, with convex norm closure of its range),
    and a vector `p ∈ X` (in fact `p ∈ rg(μ)`) such that the subrange `R_μ^p` does NOT have
    a convex norm closure. -/
theorem sofi_problem_2_23_disproof :
    ∃ (X : Type) (B : BanachSpace X) (Ω : Type) (S : SigmaAlgebra Ω)
      (μ : VectorMeasure S B) (p : X),
      IsLiapunovMeasure μ ∧
      Range μ p ∧
      ¬ IsConvex B (InClosure B (Subrange μ p)) :=
  ⟨C0, C0.banachSpace, Omega, cantorSigma, counterMu, targetP,
   counterMu_liapunov, ⟨Cyl [false], cyl_meas [false], rfl⟩,
   counterMu_subrange_closure_not_convex⟩

end Form21205

#print axioms Form21205.sofi_problem_2_23_disproof




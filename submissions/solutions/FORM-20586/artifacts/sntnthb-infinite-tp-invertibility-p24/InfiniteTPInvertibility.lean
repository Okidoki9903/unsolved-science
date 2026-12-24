/-
  Standalone Pure Lean 4 (v4.36.0, Init-only) Formalization for FORM-20586 Part 2:
  Karlheinz Grochenig, "Infinite totally positive matrices: some open problems"
  (Acta Scientiarum Mathematicarum, August 2026, doi:10.1007/s44146-026-00264-3)

  Target: Complete Resolution of Problem 2.4 (Invertibility of infinite totally positive matrices).
  Strictly disjoint from Question (9) and Problem 4.12.
-/

namespace InfiniteTPInvertibility

/-! ## Section 1: Exact Rational Field `Q` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl
theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (hab : QRaw.equiv a b) (hbc : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

instance QRaw.setoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

def Q : Type := Quotient QRaw.setoid
def Q.ofRaw (x : QRaw) : Q := Quotient.mk QRaw.setoid x
def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Q.ofRaw ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n where ofNat := Q.ofNat n
instance : Coe Int Q where coe := Q.ofInt
instance : Coe Nat Q where coe := Q.ofNat

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.neg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.le (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem int_mul_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  exact Classical.byContradiction fun hxy => by
    have hyx : y < x := Int.not_le.mp hxy
    have : y * d < x * d := Int.mul_lt_mul_of_pos_right hyx hd
    omega

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Q.ofRaw (QRaw.add a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    simp only [Int.natCast_mul]
    calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
          rw [ha', hb']
      _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl)

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Q.ofRaw (QRaw.neg a)) (by
    intro a b hab
    apply Quotient.sound
    change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    have h : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
    simp only [Int.neg_mul, h])

def Q.sub (x y : Q) : Q := Q.add x (Q.neg y)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Q.ofRaw (QRaw.mul a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    simp only [Int.natCast_mul]
    calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha', hb']
      _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl)

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply propext
    have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
    have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
    have hd1 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
      Int.mul_pos (Int.ofNat_lt.mpr a₁.den_pos) (Int.ofNat_lt.mpr b₁.den_pos)
    have hd2 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
      Int.mul_pos (Int.ofNat_lt.mpr a₂.den_pos) (Int.ofNat_lt.mpr b₂.den_pos)
    constructor
    · intro h
      have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
      have h2 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) := by
        have eq1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
          calc a₁.num * b₁.den * (a₂.den * b₂.den)
              = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
            _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
            _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
        have eq2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
          calc b₁.num * a₁.den * (a₂.den * b₂.den)
              = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
            _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
            _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
        rw [← eq1, ← eq2]; exact h1
      exact int_mul_cancel_pos hd1 h2
    · intro h
      have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
      have h2 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) := by
        have eq1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
          calc a₁.num * b₁.den * (a₂.den * b₂.den)
              = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
            _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
            _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
        have eq2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
          calc b₁.num * a₁.den * (a₂.den * b₂.den)
              = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
            _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
            _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
        rw [eq1, eq2]; exact h1
      exact int_mul_cancel_pos hd2 h2)

def Q.lt (x y : Q) : Prop := Q.le x y ∧ x ≠ y

instance : Add Q where add := Q.add
instance : Neg Q where neg := Q.neg
instance : Sub Q where sub := Q.sub
instance : Mul Q where mul := Q.mul
instance : LE Q where le := Q.le
instance : LT Q where lt := Q.lt

theorem Q.add_comm (x y : Q) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
  rw [Int.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem Q.add_assoc (x y z : Q) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
         (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul, Nat.mul_assoc]
  congr 1
  rw [Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem Q.zero_add (x : Q) : (0 : Q) + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((0 : Int) * a.den + a.num * (1 : Nat)) * (a.den : Int) =
         a.num * ((1 * a.den : Nat) : Int)
  simp

theorem Q.add_zero (x : Q) : x + 0 = x := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (x : Q) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (a.num * a.den + (-a.num) * a.den) * (1 : Nat) = (0 : Int) * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg]; simp

theorem Q.sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem Q.mul_comm (x y : Q) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem Q.mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Nat.mul_assoc]; ac_rfl

theorem Q.one_mul (x : Q) : (1 : Q) * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp

theorem Q.mul_one (x : Q) : x * 1 = x := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (x : Q) : (0 : Q) * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((0 : Int) * a.num) * (1 : Nat) = (0 : Int) * ((1 * a.den : Nat) : Int)
  simp

theorem Q.mul_zero (x : Q) : x * 0 = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  change (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem Q.right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm z x, Q.mul_comm z y]

theorem Q.neg_neg (x : Q) : -(-x) = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem Q.neg_add (x y : Q) : -(x + y) = -x + (-y) := by
  have h : (x + y) + (-x + (-y)) = 0 := by
    calc (x + y) + (-x + (-y))
        = (x + (-x)) + (y + (-y)) := by rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x) y, ← Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = 0 := Q.zero_add 0
  calc -(x + y) = -(x + y) + 0 := (Q.add_zero _).symm
    _ = -(x + y) + ((x + y) + (-x + (-y))) := by rw [h]
    _ = (-(x + y) + (x + y)) + (-x + (-y)) := (Q.add_assoc _ _ _).symm
    _ = 0 + (-x + (-y)) := by rw [Q.add_comm (-(x + y)), Q.add_neg_cancel]
    _ = -x + (-y) := Q.zero_add _

theorem Q.neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by
    rw [← Q.right_distrib, Q.add_neg_cancel, Q.zero_mul]
  calc (-x) * y = -(x * y) + (x * y + (-x) * y) := by
        rw [← Q.add_assoc, Q.add_comm (-(x * y)), Q.add_neg_cancel, Q.zero_add]
    _ = -(x * y) + 0 := by rw [h]
    _ = -(x * y) := Q.add_zero _

theorem Q.mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.le_refl (x : Q) : x ≤ x := by
  induction x using Quotient.ind with | _ a => exact Int.le_refl _

theorem Q.le_trans {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have h1 : a.num * b.den ≤ b.num * a.den := hxy
  have h2 : b.num * c.den ≤ c.num * b.den := hyz
  have hb : (0 : Int) < (b.den : Int) := Int.ofNat_lt.mpr b.den_pos
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg c.den
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right h1 hc
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right h2 ha
      _ = c.num * a.den * b.den := by ac_rfl
  exact int_mul_cancel_pos hb h3

theorem Q.le_antisymm {x y : Q} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  exact Int.le_antisymm hxy hyx

instance : Trans (α := Q) (· ≤ ·) (· ≤ ·) (· ≤ ·) where
  trans := Q.le_trans

theorem Q.le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Int.le_total (a.num * b.den) (b.num * a.den)

theorem Q.not_le {x y : Q} : ¬(x ≤ y) ↔ y < x := by
  constructor
  · intro h
    cases Q.le_total x y with
    | inl hxy => exact absurd hxy h
    | inr hyx => exact ⟨hyx, fun heq => h (heq ▸ Q.le_refl x)⟩
  · intro ⟨hyx, hne⟩ hxy
    exact hne (Q.le_antisymm hyx hxy)

theorem Q.add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change (a.num * c.den + c.num * a.den) * ((b.den * c.den : Nat) : Int) ≤
         (b.num * c.den + c.num * b.den) * ((a.den * c.den : Nat) : Int)
  have h' : a.num * b.den ≤ b.num * a.den := h
  have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * c.den * (b.den * c.den) ≤ b.num * c.den * (a.den * c.den) := by
    have eq1 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by ac_rfl
    have eq2 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by ac_rfl
    rw [eq1, eq2]; exact Int.mul_le_mul_of_nonneg_right h' hcc
  have h2 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by ac_rfl
  omega

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h3 := Q.add_le_add_right h1 c
  have h4 := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h4
  exact Q.le_trans h3 h4

theorem Q.mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  have ha : (0 : Int) ≤ a.num := by
    have : (0 : Int) * a.den ≤ a.num * (1 : Nat) := hx; simpa using this
  have hb : (0 : Int) ≤ b.num := by
    have : (0 : Int) * b.den ≤ b.num * (1 : Nat) := hy; simpa using this
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * ((1 : Nat) : Int)
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_nonneg ha hb

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by
    have := Q.add_le_add_right hab (-a)
    rw [Q.add_neg_cancel] at this; exact this
  have h2 : 0 ≤ c * (b - a) := Q.mul_nonneg hc h1
  have h3 : c * (b - a) = c * b - c * a := by
    rw [Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg, ← Q.sub_eq_add_neg]
  rw [h3] at h2
  have h4 := Q.add_le_add_right h2 (c * a)
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(c * a)), Q.add_neg_cancel, Q.add_zero] at h4
  exact h4

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left hc hab

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h (-a + (-b))
  have eq1 : a + (-a + (-b)) = -b := by rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have eq2 : b + (-a + (-b)) = -a := by rw [Q.add_comm (-a), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [eq1, eq2] at h1; exact h1

open Classical in
noncomputable def Q.abs (x : Q) : Q :=
  if 0 ≤ x then x else -x

theorem Q.abs_nonneg (x : Q) : 0 ≤ Q.abs x := by
  unfold Q.abs
  split
  · assumption
  · rename_i h
    have hlt : x < 0 := Q.not_le.mp h
    have h1 := Q.neg_le_neg hlt.1
    have h0 : -(0 : Q) = 0 := by
      have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
    rw [h0] at h1; exact h1

theorem Q.le_abs_self (x : Q) : x ≤ Q.abs x := by
  unfold Q.abs
  split
  · exact Q.le_refl x
  · rename_i h
    have hx : x ≤ 0 := (Q.not_le.mp h).1
    have h0 : -(0 : Q) = 0 := by
      have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
    have hnx : 0 ≤ -x := by rw [← h0]; exact Q.neg_le_neg hx
    exact Q.le_trans hx hnx

theorem Q.neg_le_abs_self (x : Q) : -x ≤ Q.abs x := by
  unfold Q.abs
  split
  · rename_i hx
    have h0 : -(0 : Q) = 0 := by
      have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
    have hnx : -x ≤ 0 := by rw [← h0]; exact Q.neg_le_neg hx
    exact Q.le_trans hnx hx
  · exact Q.le_refl (-x)

theorem Q.abs_le_iff {x b : Q} : Q.abs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs_self x) h⟩
    have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self x) h)
    rw [Q.neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    unfold Q.abs
    split
    · exact h2
    · have := Q.neg_le_neg h1; rw [Q.neg_neg] at this; exact this

theorem Q.abs_neg (x : Q) : Q.abs (-x) = Q.abs x := by
  apply Q.le_antisymm
  · rw [Q.abs_le_iff]; exact ⟨by have h := Q.neg_le_neg (Q.le_abs_self x); exact h, Q.neg_le_abs_self x⟩
  · rw [Q.abs_le_iff]
    refine ⟨?_, ?_⟩
    · have := Q.neg_le_abs_self (-x); rw [Q.neg_neg] at this
      have h2 := Q.neg_le_neg (Q.le_abs_self (-x)); rw [Q.neg_neg] at h2; exact h2
    · have := Q.neg_le_abs_self (-x); rw [Q.neg_neg] at this; exact this

theorem Q.abs_add_le (x y : Q) : Q.abs (x + y) ≤ Q.abs x + Q.abs y := by
  rw [Q.abs_le_iff]
  constructor
  · rw [Q.neg_add]
    have hx := (Q.abs_le_iff.mp (Q.le_refl (Q.abs x))).1
    have hy := (Q.abs_le_iff.mp (Q.le_refl (Q.abs y))).1
    exact Q.add_le_add hx hy
  · exact Q.add_le_add (Q.le_abs_self x) (Q.le_abs_self y)

theorem Q.abs_sub_comm (x y : Q) : Q.abs (x - y) = Q.abs (y - x) := by
  have h : x - y = -(y - x) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [h, Q.abs_neg]

theorem Q.abs_mul (x y : Q) : Q.abs (x * y) = Q.abs x * Q.abs y := by
  unfold Q.abs
  split <;> split <;> split
  · rfl
  · rename_i hxy hx hy
    have hy' : y ≤ 0 := (Q.not_le.mp hy).1
    have h0 : x * y ≤ 0 := by
      have := Q.mul_le_mul_of_nonneg_left hx hy'; rw [Q.mul_zero] at this; exact this
    have hz : x * y = 0 := Q.le_antisymm h0 hxy
    rw [Q.mul_neg, hz]; have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this.symm
  · rename_i hxy hx hy
    have hx' : x ≤ 0 := (Q.not_le.mp hx).1
    have h0 : x * y ≤ 0 := by
      have := Q.mul_le_mul_of_nonneg_right hy hx'; rw [Q.zero_mul] at this; exact this
    have hz : x * y = 0 := Q.le_antisymm h0 hxy
    rw [Q.neg_mul, hz]; have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this.symm
  · rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
  · rename_i hxy hx hy
    have h0 : 0 ≤ x * y := Q.mul_nonneg hx hy
    exact absurd h0 hxy
  · rw [Q.mul_neg]
  · rw [Q.neg_mul]
  · rename_i hxy hx hy
    have h0 : -(0 : Q) = 0 := by have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
    have hnx : 0 ≤ -x := by rw [← h0]; exact Q.neg_le_neg (Q.not_le.mp hx).1
    have hny : 0 ≤ -y := by rw [← h0]; exact Q.neg_le_neg (Q.not_le.mp hy).1
    have hpos : 0 ≤ (-x) * (-y) := Q.mul_nonneg hnx hny
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at hpos
    exact absurd hpos hxy

def Q.invPow2 (n : Nat) : Q := Q.mk 1 (2 ^ n) (Nat.pow_pos (by omega))

theorem Q.invPow2_pos (n : Nat) : (0 : Q) < Q.invPow2 n := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * ((2 ^ n : Nat) : Int) ≤ (1 : Int) * (1 : Nat); omega
  · intro h
    have heq : (0 : Int) * ((2 ^ n : Nat) : Int) = (1 : Int) * (1 : Nat) := Quotient.exact h
    omega

theorem Q.invPow2_succ_add (n : Nat) : Q.invPow2 (n + 1) + Q.invPow2 (n + 1) = Q.invPow2 n := by
  apply Quotient.sound
  change ((1 : Int) * ((2 ^ (n + 1) : Nat) : Int) + (1 : Int) * ((2 ^ (n + 1) : Nat) : Int)) *
         ((2 ^ n : Nat) : Int) =
         (1 : Int) * (((2 ^ (n + 1) * 2 ^ (n + 1) : Nat) : Int))
  simp only [Nat.pow_succ, Int.natCast_mul, Int.one_mul]
  have h1 : ((2 ^ n : Nat) : Int) * 2 + ((2 ^ n : Nat) : Int) * 2 = ((2 ^ n : Nat) : Int) * (2 * 2) := by
    have t := ((2 ^ n : Nat) : Int); omega
  calc (((2 ^ n : Nat) : Int) * 2 + ((2 ^ n : Nat) : Int) * 2) * ((2 ^ n : Nat) : Int)
      = (((2 ^ n : Nat) : Int) * (2 * 2)) * ((2 ^ n : Nat) : Int) := by rw [h1]
    _ = ((2 ^ n : Nat) : Int) * 2 * (((2 ^ n : Nat) : Int) * 2) := by ac_rfl

theorem Q.invPow2_antitone {m n : Nat} (h : m ≤ n) : Q.invPow2 n ≤ Q.invPow2 m := by
  change (1 : Int) * ((2 ^ m : Nat) : Int) ≤ (1 : Int) * ((2 ^ n : Nat) : Int)
  simp only [Int.one_mul]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) h)

theorem Q.exists_invPow2_le {x : Q} (hx : 0 < x) : ∃ n : Nat, Q.invPow2 n ≤ x := by
  induction x using Quotient.ind with | _ a =>
  have ha_pos : (0 : Int) < a.num := by
    have hle : (0 : Int) * a.den ≤ a.num * (1 : Nat) := hx.1
    have hne : (0 : Int) * a.den ≠ a.num * (1 : Nat) := fun heq => hx.2 (Quotient.sound heq)
    omega
  refine ⟨a.den, ?_⟩
  change (1 : Int) * (a.den : Int) ≤ a.num * ((2 ^ a.den : Nat) : Int)
  have h2 : a.den ≤ 2 ^ a.den := by
    clear ha_pos hx
    induction a.den with
    | zero => omega
    | succ k ih => rw [Nat.pow_succ]; have hpow : 1 ≤ 2 ^ k := Nat.pow_pos (by omega); omega
  have h2' : (a.den : Int) ≤ ((2 ^ a.den : Nat) : Int) := Int.ofNat_le.mpr h2
  have hmul : (1 : Int) * ((2 ^ a.den : Nat) : Int) ≤ a.num * ((2 ^ a.den : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

theorem Q.invPow2_mul (m n : Nat) : Q.invPow2 m * Q.invPow2 n = Q.invPow2 (m + n) := by
  apply Quotient.sound
  change ((1 : Int) * (1 : Int)) * ((2 ^ (m + n) : Nat) : Int) =
         (1 : Int) * (((2 ^ m * 2 ^ n : Nat) : Int))
  rw [Nat.pow_add]; simp

theorem Q.exists_pow2_gt (x : Q) : ∃ K : Nat, x ≤ Q.ofNat (2 ^ K) := by
  induction x using Quotient.ind with | _ a =>
  let m := a.num.natAbs
  refine ⟨m, ?_⟩
  change a.num * (1 : Nat) ≤ ((2 ^ m : Nat) : Int) * (a.den : Int)
  have h1 : a.num ≤ (m : Int) := by omega
  have h2 : m ≤ 2 ^ m := by
    clear h1
    induction m with
    | zero => omega
    | succ k ih => rw [Nat.pow_succ]; have hpow : 1 ≤ 2 ^ k := Nat.pow_pos (by omega); omega
  have h3 : ((2 ^ m : Nat) : Int) ≤ ((2 ^ m : Nat) : Int) * (a.den : Int) := by
    have hd : (1 : Int) ≤ (a.den : Int) := by have := a.den_pos; omega
    have := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ ((2 ^ m : Nat) : Int))
    simpa using this
  omega

def Q.invRaw (a : QRaw) : QRaw :=
  if h : 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h' : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by omega⟩

noncomputable def Q.inv : Q → Q :=
  Quotient.lift (fun a => Q.ofRaw (Q.invRaw a)) (by
    intro a b hab
    apply Quotient.sound
    have h : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
    have ha_pos : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
    have hb_pos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    unfold Q.invRaw
    by_cases ha1 : 0 < a.num
    · have hb1 : 0 < b.num := by
        exact Classical.byContradiction fun hnb => by
          have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha1 hb_pos
          have h2 : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [ha1, hb1, ↓reduceDIte]
      change (a.den : Int) * (b.num.natAbs : Int) = (b.den : Int) * (a.num.natAbs : Int)
      have ea : (a.num.natAbs : Int) = a.num := by omega
      have eb : (b.num.natAbs : Int) = b.num := by omega
      rw [ea, eb]; rw [Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int)]; exact h.symm
    · by_cases ha2 : a.num < 0
      · have hb1 : ¬(0 < b.num) := fun hb1 => by
          have h1 : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
          have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos hb1 ha_pos
          omega
        have hb2 : b.num < 0 := by
          exact Classical.byContradiction fun hnb => by
            have h1 : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
            have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg (by omega) (by omega)
            omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        change (-(a.den : Int)) * (b.num.natAbs : Int) = (-(b.den : Int)) * (a.num.natAbs : Int)
        have ea : (a.num.natAbs : Int) = -a.num := by omega
        have eb : (b.num.natAbs : Int) = -b.num := by omega
        rw [ea, eb, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int)]
        exact h.symm
      · have haz : a.num = 0 := by omega
        have hbz : b.num = 0 := by
          rw [haz, Int.zero_mul] at h
          exact Int.eq_of_mul_eq_mul_right (by omega : (a.den : Int) ≠ 0) (by simpa using h.symm)
        have hb1 : ¬(0 < b.num) := by omega
        have hb2 : ¬(b.num < 0) := by omega
        simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
        rfl)

theorem Q.mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * Q.inv x = 1 := by
  induction x using Quotient.ind with | _ a =>
  have hne : a.num ≠ 0 := fun h0 => hx (Quotient.sound (by change a.num * (1 : Nat) = 0 * (a.den : Int); omega))
  apply Quotient.sound
  unfold Q.invRaw
  by_cases ha1 : 0 < a.num
  · simp only [ha1, ↓reduceDIte]
    change (a.num * (a.den : Int)) * ((1 : Nat) : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have ea : (a.num.natAbs : Int) = a.num := by omega
    simp only [Int.natCast_mul, Int.natCast_one, ea, Int.mul_one, Int.mul_comm]
  · have ha2 : a.num < 0 := by omega
    simp only [ha1, ha2, ↓reduceDIte]
    change (a.num * (-(a.den : Int))) * ((1 : Nat) : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have ea : (a.num.natAbs : Int) = -a.num := by omega
    simp only [Int.natCast_mul, Int.natCast_one, ea, Int.mul_one, Int.one_mul, Int.mul_neg]
    rw [Int.mul_comm]

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n := by
  apply Quotient.sound
  change ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
         ((m : Int) * (1 : Nat) + (n : Int) * (1 : Nat)) * (1 : Nat)
  simp

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
  apply Quotient.sound
  change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
         ((m : Int) * (n : Int)) * (1 : Nat)
  simp

theorem Q.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  change (m : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega

theorem Q.ofNat_pow2_mul_invPow2 (n : Nat) : Q.ofNat (2 ^ n) * Q.invPow2 n = 1 := by
  apply Quotient.sound
  change (((2 ^ n : Nat) : Int) * (1 : Int)) * (1 : Nat) = (1 : Int) * ((1 * 2 ^ n : Nat) : Int)
  simp

theorem Q.le_of_forall_add_invPow2 {x y : Q} (h : ∀ n : Nat, x ≤ y + Q.invPow2 n) : x ≤ y := by
  exact Classical.byContradiction fun hxy => by
    have hyx : y < x := Q.not_le.mp hxy
    have hpos : (0 : Q) < x - y := by
      refine ⟨?_, ?_⟩
      · have := Q.add_le_add_right hyx.1 (-y); rw [Q.add_neg_cancel] at this; exact this
      · intro heq
        have h1 : x = y := by
          calc x = (x - y) + y := by rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y), Q.add_neg_cancel, Q.add_zero]
            _ = 0 + y := by rw [heq.symm]
            _ = y := Q.zero_add y
        exact hyx.2 h1.symm
    obtain ⟨n, hn⟩ := Q.exists_invPow2_le hpos
    have hn1 := h (n + 1)
    have hstep : Q.invPow2 n ≤ Q.invPow2 (n + 1) := by
      have hsub : x - y ≤ Q.invPow2 (n + 1) := by
        have := Q.add_le_add_right hn1 (-y)
        have eq1 : y + Q.invPow2 (n + 1) + (-y) = Q.invPow2 (n + 1) := by
          rw [Q.add_comm y, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rw [eq1] at this; exact this
      exact Q.le_trans hn hsub
    have hlt : Q.invPow2 (n + 1) < Q.invPow2 n := by
      rw [← Q.invPow2_succ_add n]
      refine ⟨?_, ?_⟩
      · have h0 := (Q.invPow2_pos (n + 1)).1
        have := Q.add_le_add_right h0 (Q.invPow2 (n + 1))
        rw [Q.zero_add] at this; rw [Q.add_comm]; exact this
      · intro heq
        have h0 : Q.invPow2 (n + 1) = 0 := by
          have := congrArg (fun t => t + (-Q.invPow2 (n + 1))) heq
          rw [Q.add_neg_cancel, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
          exact this.symm
        exact (Q.invPow2_pos (n + 1)).2 h0.symm
    exact (Q.not_le.mpr hlt) hstep

theorem Q.abs_sub_triangle (a b c : Q) : Q.abs (a - c) ≤ Q.abs (a - b) + Q.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b) b, Q.add_comm (-b) b, Q.add_neg_cancel, Q.zero_add]
  rw [h]; exact Q.abs_add_le (a - b) (b - c)

/-! ## Section 2: Complete Ordered Field `R` (Cauchy Reals) -/

structure RCauchy where
  seq : Nat → Q
  is_cauchy : ∀ n : Nat, ∃ N : Nat, ∀ i j : Nat, N ≤ i → N ≤ j → Q.abs (seq i - seq j) ≤ Q.invPow2 n

def RCauchy.equiv (a b : RCauchy) : Prop :=
  ∀ n : Nat, ∃ N : Nat, ∀ k : Nat, N ≤ k → Q.abs (a.seq k - b.seq k) ≤ Q.invPow2 n

theorem RCauchy.equiv_refl (a : RCauchy) : RCauchy.equiv a a := fun n =>
  ⟨0, fun k _ => by
    rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
    have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
    rw [h0]; exact (Q.invPow2_pos n).1⟩

theorem RCauchy.equiv_symm {a b : RCauchy} (h : RCauchy.equiv a b) : RCauchy.equiv b a := fun n => by
  obtain ⟨N, hN⟩ := h n
  exact ⟨N, fun k hk => by rw [Q.abs_sub_comm]; exact hN k hk⟩

theorem RCauchy.equiv_trans {a b c : RCauchy} (hab : RCauchy.equiv a b) (hbc : RCauchy.equiv b c) :
    RCauchy.equiv a c := fun n => by
  obtain ⟨N1, hN1⟩ := hab (n + 1)
  obtain ⟨N2, hN2⟩ := hbc (n + 1)
  refine ⟨max N1 N2, fun k hk => ?_⟩
  have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
  have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
  calc Q.abs (a.seq k - c.seq k)
      ≤ Q.abs (a.seq k - b.seq k) + Q.abs (b.seq k - c.seq k) := Q.abs_sub_triangle _ _ _
    _ ≤ Q.invPow2 (n + 1) + Q.invPow2 (n + 1) := Q.add_le_add h1 h2
    _ = Q.invPow2 n := Q.invPow2_succ_add n

instance RCauchy.setoid : Setoid RCauchy where
  r := RCauchy.equiv
  iseqv := ⟨RCauchy.equiv_refl, RCauchy.equiv_symm, RCauchy.equiv_trans⟩

def R : Type := Quotient RCauchy.setoid
def R.ofCauchy (a : RCauchy) : R := Quotient.mk RCauchy.setoid a

def R.ofQ (q : Q) : R := R.ofCauchy ⟨fun _ => q, fun n => ⟨0, fun _ _ _ _ => by
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1⟩⟩

def R.ofInt (z : Int) : R := R.ofQ (Q.ofInt z)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)

instance : OfNat R n where ofNat := R.ofNat n
instance : Coe Q R where coe := R.ofQ
instance : Coe Int R where coe := R.ofInt
instance : Coe Nat R where coe := R.ofNat

theorem RCauchy.bounded (a : RCauchy) : ∃ K : Nat, ∀ k : Nat, Q.abs (a.seq k) ≤ Q.ofNat (2 ^ K) := by
  obtain ⟨N, hN⟩ := a.is_cauchy 0
  have hfin : ∀ m : Nat, ∃ B : Q, ∀ k < m, Q.abs (a.seq k) ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨B, hB⟩ := ih
      cases Q.le_total B (Q.abs (a.seq m)) with
      | inl hle =>
        refine ⟨Q.abs (a.seq m), fun k hk => ?_⟩
        by_cases hkm : k < m
        · exact Q.le_trans (hB k hkm) hle
        · have : k = m := by omega
          rw [this]; exact Q.le_refl _
      | inr hle =>
        refine ⟨B, fun k hk => ?_⟩
        by_cases hkm : k < m
        · exact hB k hkm
        · have : k = m := by omega
          rw [this]; exact hle
  obtain ⟨B1, hB1⟩ := hfin N
  let B2 := Q.abs (a.seq N) + Q.invPow2 0
  cases Q.le_total B1 B2 with
  | inl hle =>
    obtain ⟨K, hK⟩ := Q.exists_pow2_gt B2
    refine ⟨K, fun k => ?_⟩
    by_cases hk : k < N
    · exact Q.le_trans (Q.le_trans (hB1 k hk) hle) hK
    · have hge : N ≤ k := Nat.le_of_not_lt hk
      have h1 : Q.abs (a.seq k) ≤ Q.abs (a.seq N) + Q.abs (a.seq k - a.seq N) := by
        have eq : a.seq N + (a.seq k - a.seq N) = a.seq k := by
          rw [Q.sub_eq_add_neg, Q.add_comm (a.seq k), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        have := Q.abs_add_le (a.seq N) (a.seq k - a.seq N)
        rw [eq] at this; exact this
      have h2 := hN k N hge (Nat.le_refl N)
      exact Q.le_trans (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) h2)) hK
  | inr hle =>
    obtain ⟨K, hK⟩ := Q.exists_pow2_gt B1
    refine ⟨K, fun k => ?_⟩
    by_cases hk : k < N
    · exact Q.le_trans (hB1 k hk) hK
    · have hge : N ≤ k := Nat.le_of_not_lt hk
      have h1 : Q.abs (a.seq k) ≤ Q.abs (a.seq N) + Q.abs (a.seq k - a.seq N) := by
        have eq : a.seq N + (a.seq k - a.seq N) = a.seq k := by
          rw [Q.sub_eq_add_neg, Q.add_comm (a.seq k), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        have := Q.abs_add_le (a.seq N) (a.seq k - a.seq N)
        rw [eq] at this; exact this
      have h2 := hN k N hge (Nat.le_refl N)
      exact Q.le_trans (Q.le_trans (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) h2)) hle) hK

def RCauchy.add (a b : RCauchy) : RCauchy where
  seq k := a.seq k + b.seq k
  is_cauchy n := by
    obtain ⟨N1, hN1⟩ := a.is_cauchy (n + 1)
    obtain ⟨N2, hN2⟩ := b.is_cauchy (n + 1)
    refine ⟨max N1 N2, fun i j hi hj => ?_⟩
    have h1 := hN1 i j (Nat.le_trans (Nat.le_max_left _ _) hi) (Nat.le_trans (Nat.le_max_left _ _) hj)
    have h2 := hN2 i j (Nat.le_trans (Nat.le_max_right _ _) hi) (Nat.le_trans (Nat.le_max_right _ _) hj)
    have eq : (a.seq i + b.seq i) - (a.seq j + b.seq j) = (a.seq i - a.seq j) + (b.seq i - b.seq j) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b.seq i), Q.add_comm (b.seq i) (-a.seq j), Q.add_assoc (-a.seq j), ← Q.add_assoc]
    rw [eq]
    calc Q.abs ((a.seq i - a.seq j) + (b.seq i - b.seq j))
        ≤ Q.abs (a.seq i - a.seq j) + Q.abs (b.seq i - b.seq j) := Q.abs_add_le _ _
      _ ≤ Q.invPow2 (n + 1) + Q.invPow2 (n + 1) := Q.add_le_add h1 h2
      _ = Q.invPow2 n := Q.invPow2_succ_add n

def RCauchy.neg (a : RCauchy) : RCauchy where
  seq k := -a.seq k
  is_cauchy n := by
    obtain ⟨N, hN⟩ := a.is_cauchy n
    refine ⟨N, fun i j hi hj => ?_⟩
    have eq : -a.seq i - (-a.seq j) = -(a.seq i - a.seq j) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [eq, Q.abs_neg]; exact hN i j hi hj

def RCauchy.mul (a b : RCauchy) : RCauchy where
  seq k := a.seq k * b.seq k
  is_cauchy n := by
    obtain ⟨Ka, hKa⟩ := a.bounded
    obtain ⟨Kb, hKb⟩ := b.bounded
    obtain ⟨N1, hN1⟩ := a.is_cauchy (n + 1 + Kb)
    obtain ⟨N2, hN2⟩ := b.is_cauchy (n + 1 + Ka)
    refine ⟨max N1 N2, fun i j hi hj => ?_⟩
    have h1 := hN1 i j (Nat.le_trans (Nat.le_max_left _ _) hi) (Nat.le_trans (Nat.le_max_left _ _) hj)
    have h2 := hN2 i j (Nat.le_trans (Nat.le_max_right _ _) hi) (Nat.le_trans (Nat.le_max_right _ _) hj)
    have eq : a.seq i * b.seq i - a.seq j * b.seq j =
              a.seq i * (b.seq i - b.seq j) + (a.seq i - a.seq j) * b.seq j := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.left_distrib, Q.right_distrib, Q.mul_neg, Q.neg_mul,
          Q.add_assoc, ← Q.add_assoc (-(a.seq i * b.seq j)), Q.add_comm (-(a.seq i * b.seq j)),
          Q.add_neg_cancel, Q.zero_add]
    rw [eq]
    have t1 : Q.abs (a.seq i * (b.seq i - b.seq j)) ≤ Q.invPow2 (n + 1) := by
      rw [Q.abs_mul]
      calc Q.abs (a.seq i) * Q.abs (b.seq i - b.seq j)
          ≤ Q.ofNat (2 ^ Ka) * Q.invPow2 (n + 1 + Ka) :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _) (hKa i))
                       (Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le _)) h2)
        _ = Q.ofNat (2 ^ Ka) * (Q.invPow2 (n + 1) * Q.invPow2 Ka) := by rw [Q.invPow2_mul]
        _ = (Q.ofNat (2 ^ Ka) * Q.invPow2 Ka) * Q.invPow2 (n + 1) := by rw [Q.mul_comm (Q.invPow2 (n+1)), ← Q.mul_assoc]
        _ = 1 * Q.invPow2 (n + 1) := by rw [Q.ofNat_pow2_mul_invPow2]
        _ = Q.invPow2 (n + 1) := Q.one_mul _
    have t2 : Q.abs ((a.seq i - a.seq j) * b.seq j) ≤ Q.invPow2 (n + 1) := by
      rw [Q.abs_mul]
      calc Q.abs (a.seq i - a.seq j) * Q.abs (b.seq j)
          ≤ Q.invPow2 (n + 1 + Kb) * Q.ofNat (2 ^ Kb) :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (hKb j))
                       (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat (Nat.zero_le _)) h1)
        _ = (Q.invPow2 (n + 1) * Q.invPow2 Kb) * Q.ofNat (2 ^ Kb) := by rw [Q.invPow2_mul]
        _ = Q.invPow2 (n + 1) * (Q.ofNat (2 ^ Kb) * Q.invPow2 Kb) := by rw [Q.mul_assoc, Q.mul_comm (Q.invPow2 Kb)]
        _ = Q.invPow2 (n + 1) * 1 := by rw [Q.ofNat_pow2_mul_invPow2]
        _ = Q.invPow2 (n + 1) := Q.mul_one _
    calc Q.abs (a.seq i * (b.seq i - b.seq j) + (a.seq i - a.seq j) * b.seq j)
        ≤ Q.abs (a.seq i * (b.seq i - b.seq j)) + Q.abs ((a.seq i - a.seq j) * b.seq j) := Q.abs_add_le _ _
      _ ≤ Q.invPow2 (n + 1) + Q.invPow2 (n + 1) := Q.add_le_add t1 t2
      _ = Q.invPow2 n := Q.invPow2_succ_add n

def RCauchy.le (a b : RCauchy) : Prop :=
  ∀ n : Nat, ∃ N : Nat, ∀ k : Nat, N ≤ k → a.seq k ≤ b.seq k + Q.invPow2 n

def R.add : R → R → R :=
  Quotient.lift₂ (fun a b => R.ofCauchy (RCauchy.add a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    intro n
    obtain ⟨N1, hN1⟩ := ha (n + 1)
    obtain ⟨N2, hN2⟩ := hb (n + 1)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
    have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
    change Q.abs ((a₁.seq k + b₁.seq k) - (a₂.seq k + b₂.seq k)) ≤ Q.invPow2 n
    have eq : (a₁.seq k + b₁.seq k) - (a₂.seq k + b₂.seq k) = (a₁.seq k - a₂.seq k) + (b₁.seq k - b₂.seq k) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b₁.seq k), Q.add_comm (b₁.seq k) (-a₂.seq k), Q.add_assoc (-a₂.seq k), ← Q.add_assoc]
    rw [eq]
    calc Q.abs ((a₁.seq k - a₂.seq k) + (b₁.seq k - b₂.seq k))
        ≤ Q.abs (a₁.seq k - a₂.seq k) + Q.abs (b₁.seq k - b₂.seq k) := Q.abs_add_le _ _
      _ ≤ Q.invPow2 (n + 1) + Q.invPow2 (n + 1) := Q.add_le_add h1 h2
      _ = Q.invPow2 n := Q.invPow2_succ_add n)

def R.neg : R → R :=
  Quotient.lift (fun a => R.ofCauchy (RCauchy.neg a)) (by
    intro a b hab
    apply Quotient.sound
    intro n
    obtain ⟨N, hN⟩ := hab n
    refine ⟨N, fun k hk => ?_⟩
    change Q.abs (-a.seq k - (-b.seq k)) ≤ Q.invPow2 n
    have eq : -a.seq k - (-b.seq k) = -(a.seq k - b.seq k) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [eq, Q.abs_neg]; exact hN k hk)

def R.sub (x y : R) : R := R.add x (R.neg y)

def R.mul : R → R → R :=
  Quotient.lift₂ (fun a b => R.ofCauchy (RCauchy.mul a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    intro n
    obtain ⟨Ka, hKa⟩ := a₁.bounded
    obtain ⟨Kb, hKb⟩ := b₂.bounded
    obtain ⟨N1, hN1⟩ := ha (n + 1 + Kb)
    obtain ⟨N2, hN2⟩ := hb (n + 1 + Ka)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
    have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
    change Q.abs (a₁.seq k * b₁.seq k - a₂.seq k * b₂.seq k) ≤ Q.invPow2 n
    have eq : a₁.seq k * b₁.seq k - a₂.seq k * b₂.seq k =
              a₁.seq k * (b₁.seq k - b₂.seq k) + (a₁.seq k - a₂.seq k) * b₂.seq k := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.left_distrib, Q.right_distrib, Q.mul_neg, Q.neg_mul,
          Q.add_assoc, ← Q.add_assoc (-(a₁.seq k * b₂.seq k)), Q.add_comm (-(a₁.seq k * b₂.seq k)),
          Q.add_neg_cancel, Q.zero_add]
    rw [eq]
    have t1 : Q.abs (a₁.seq k * (b₁.seq k - b₂.seq k)) ≤ Q.invPow2 (n + 1) := by
      rw [Q.abs_mul]
      calc Q.abs (a₁.seq k) * Q.abs (b₁.seq k - b₂.seq k)
          ≤ Q.ofNat (2 ^ Ka) * Q.invPow2 (n + 1 + Ka) :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _) (hKa k))
                       (Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le _)) h2)
        _ = Q.ofNat (2 ^ Ka) * (Q.invPow2 (n + 1) * Q.invPow2 Ka) := by rw [Q.invPow2_mul]
        _ = (Q.ofNat (2 ^ Ka) * Q.invPow2 Ka) * Q.invPow2 (n + 1) := by rw [Q.mul_comm (Q.invPow2 (n+1)), ← Q.mul_assoc]
        _ = 1 * Q.invPow2 (n + 1) := by rw [Q.ofNat_pow2_mul_invPow2]
        _ = Q.invPow2 (n + 1) := Q.one_mul _
    have t2 : Q.abs ((a₁.seq k - a₂.seq k) * b₂.seq k) ≤ Q.invPow2 (n + 1) := by
      rw [Q.abs_mul]
      calc Q.abs (a₁.seq k - a₂.seq k) * Q.abs (b₂.seq k)
          ≤ Q.invPow2 (n + 1 + Kb) * Q.ofNat (2 ^ Kb) :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (hKb k))
                       (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat (Nat.zero_le _)) h1)
        _ = (Q.invPow2 (n + 1) * Q.invPow2 Kb) * Q.ofNat (2 ^ Kb) := by rw [Q.invPow2_mul]
        _ = Q.invPow2 (n + 1) * (Q.ofNat (2 ^ Kb) * Q.invPow2 Kb) := by rw [Q.mul_assoc, Q.mul_comm (Q.invPow2 Kb)]
        _ = Q.invPow2 (n + 1) * 1 := by rw [Q.ofNat_pow2_mul_invPow2]
        _ = Q.invPow2 (n + 1) := Q.mul_one _
    calc Q.abs (a₁.seq k * (b₁.seq k - b₂.seq k) + (a₁.seq k - a₂.seq k) * b₂.seq k)
        ≤ Q.abs (a₁.seq k * (b₁.seq k - b₂.seq k)) + Q.abs ((a₁.seq k - a₂.seq k) * b₂.seq k) := Q.abs_add_le _ _
      _ ≤ Q.invPow2 (n + 1) + Q.invPow2 (n + 1) := Q.add_le_add t1 t2
      _ = Q.invPow2 n := Q.invPow2_succ_add n)

private theorem RCauchy.le_compat {a₁ b₁ a₂ b₂ : RCauchy} (ha : RCauchy.equiv a₁ a₂) (hb : RCauchy.equiv b₁ b₂)
    (h : RCauchy.le a₁ b₁) : RCauchy.le a₂ b₂ := fun n => by
  obtain ⟨N1, hN1⟩ := ha (n + 2)
  obtain ⟨N2, hN2⟩ := hb (n + 2)
  obtain ⟨N3, hN3⟩ := h (n + 1)
  refine ⟨max (max N1 N2) N3, fun k hk => ?_⟩
  have h1 := (Q.abs_le_iff.mp (hN1 k (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hk))).1
  have h2 := (Q.abs_le_iff.mp (hN2 k (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hk))).2
  have h3 := hN3 k (Nat.le_trans (Nat.le_max_right _ _) hk)
  -- a2 - a1 <= 2^-(n+2) from -2^-(n+2) <= a1 - a2
  have ha' : a₂.seq k ≤ a₁.seq k + Q.invPow2 (n + 2) := by
    have := Q.add_le_add_right h1 (a₂.seq k + Q.invPow2 (n + 2))
    have eq1 : -Q.invPow2 (n + 2) + (a₂.seq k + Q.invPow2 (n + 2)) = a₂.seq k := by
      rw [Q.add_comm (a₂.seq k), ← Q.add_assoc, Q.add_comm (-Q.invPow2 (n + 2)), Q.add_neg_cancel, Q.zero_add]
    have eq2 : (a₁.seq k - a₂.seq k) + (a₂.seq k + Q.invPow2 (n + 2)) = a₁.seq k + Q.invPow2 (n + 2) := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-a₂.seq k), Q.add_comm (-a₂.seq k), Q.add_neg_cancel, Q.zero_add]
    rw [eq1, eq2] at this; exact this
  have hb' : b₁.seq k ≤ b₂.seq k + Q.invPow2 (n + 2) := by
    have := Q.add_le_add_right h2 (b₂.seq k)
    have eq1 : (b₁.seq k - b₂.seq k) + b₂.seq k = b₁.seq k := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b₂.seq k), Q.add_neg_cancel, Q.add_zero]
    rw [eq1, Q.add_comm (Q.invPow2 (n + 2))] at this; exact this
  calc a₂.seq k
      ≤ a₁.seq k + Q.invPow2 (n + 2) := ha'
    _ ≤ (b₁.seq k + Q.invPow2 (n + 1)) + Q.invPow2 (n + 2) := Q.add_le_add_right h3 _
    _ ≤ ((b₂.seq k + Q.invPow2 (n + 2)) + Q.invPow2 (n + 1)) + Q.invPow2 (n + 2) :=
        Q.add_le_add_right (Q.add_le_add_right hb' _) _
    _ = b₂.seq k + ((Q.invPow2 (n + 2) + Q.invPow2 (n + 2)) + Q.invPow2 (n + 1)) := by
        rw [Q.add_assoc (b₂.seq k), Q.add_assoc (b₂.seq k)]
        congr 1
        rw [Q.add_assoc (Q.invPow2 (n + 2)), Q.add_comm (Q.invPow2 (n + 1)) (Q.invPow2 (n + 2)),
            ← Q.add_assoc (Q.invPow2 (n + 2))]
    _ = b₂.seq k + (Q.invPow2 (n + 1) + Q.invPow2 (n + 1)) := by rw [Q.invPow2_succ_add]
    _ = b₂.seq k + Q.invPow2 n := by rw [Q.invPow2_succ_add]

def R.le : R → R → Prop :=
  Quotient.lift₂ RCauchy.le (fun _ _ _ _ ha hb =>
    propext ⟨RCauchy.le_compat ha hb, RCauchy.le_compat (RCauchy.equiv_symm ha) (RCauchy.equiv_symm hb)⟩)

def R.lt (x y : R) : Prop := R.le x y ∧ x ≠ y

instance : Add R where add := R.add
instance : Neg R where neg := R.neg
instance : Sub R where sub := R.sub
instance : Mul R where mul := R.mul
instance : LE R where le := R.le
instance : LT R where lt := R.lt

theorem R.add_comm (x y : R) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs ((a.seq k + b.seq k) - (b.seq k + a.seq k)) ≤ Q.invPow2 n
  rw [Q.add_comm (a.seq k), Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.add_assoc (x y z : R) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs (((a.seq k + b.seq k) + c.seq k) - (a.seq k + (b.seq k + c.seq k))) ≤ Q.invPow2 n
  rw [Q.add_assoc, Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.zero_add (x : R) : (0 : R) + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs ((0 + a.seq k) - a.seq k) ≤ Q.invPow2 n
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.add_zero (x : R) : x + 0 = x := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (x : R) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs ((a.seq k + (-a.seq k)) - 0) ≤ Q.invPow2 n
  rw [Q.add_neg_cancel, Q.sub_eq_add_neg, Q.zero_add]
  have h0 : -(0 : Q) = 0 := by have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
  rw [h0]; have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [ha0]; exact (Q.invPow2_pos n).1

theorem R.sub_eq_add_neg (x y : R) : x - y = x + (-y) := rfl

theorem R.mul_comm (x y : R) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs (a.seq k * b.seq k - b.seq k * a.seq k) ≤ Q.invPow2 n
  rw [Q.mul_comm (a.seq k), Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.mul_assoc (x y z : R) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs ((a.seq k * b.seq k) * c.seq k - a.seq k * (b.seq k * c.seq k)) ≤ Q.invPow2 n
  rw [Q.mul_assoc, Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.one_mul (x : R) : (1 : R) * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs (1 * a.seq k - a.seq k) ≤ Q.invPow2 n
  rw [Q.one_mul, Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.mul_one (x : R) : x * 1 = x := by rw [R.mul_comm, R.one_mul]

theorem R.zero_mul (x : R) : (0 : R) * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs (0 * a.seq k - 0) ≤ Q.invPow2 n
  rw [Q.zero_mul, Q.sub_eq_add_neg, Q.zero_add]
  have h0 : -(0 : Q) = 0 := by have := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at this; exact this
  rw [h0]; have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [ha0]; exact (Q.invPow2_pos n).1

theorem R.mul_zero (x : R) : x * 0 = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.left_distrib (x y z : R) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound; intro n; refine ⟨0, fun k _ => ?_⟩
  change Q.abs (a.seq k * (b.seq k + c.seq k) - (a.seq k * b.seq k + a.seq k * c.seq k)) ≤ Q.invPow2 n
  rw [Q.left_distrib, Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.right_distrib (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

theorem R.neg_neg (x : R) : -(-x) = x := by
  have h : (-x) + (-(-x)) = (-x) + x := by rw [R.add_neg_cancel, R.add_comm, R.add_neg_cancel]
  calc -(-x) = (x + (-x)) + (-(-x)) := by rw [R.add_neg_cancel, R.zero_add]
    _ = x + ((-x) + (-(-x))) := R.add_assoc _ _ _
    _ = x + ((-x) + x) := by rw [h]
    _ = x + 0 := by rw [R.add_comm (-x), R.add_neg_cancel]
    _ = x := R.add_zero x

theorem R.neg_zero : -(0 : R) = 0 := by
  have := R.add_neg_cancel (0 : R); rw [R.zero_add] at this; exact this

theorem R.neg_add (x y : R) : -(x + y) = -x + (-y) := by
  have h : (x + y) + (-x + (-y)) = 0 := by
    calc (x + y) + (-x + (-y))
        = (x + (-x)) + (y + (-y)) := by rw [R.add_assoc, ← R.add_assoc y (-x), R.add_comm y (-x), R.add_assoc (-x) y, ← R.add_assoc]
      _ = 0 + 0 := by rw [R.add_neg_cancel, R.add_neg_cancel]
      _ = 0 := R.zero_add 0
  calc -(x + y) = -(x + y) + 0 := (R.add_zero _).symm
    _ = -(x + y) + ((x + y) + (-x + (-y))) := by rw [h]
    _ = (-(x + y) + (x + y)) + (-x + (-y)) := (R.add_assoc _ _ _).symm
    _ = 0 + (-x + (-y)) := by rw [R.add_comm (-(x + y)), R.add_neg_cancel]
    _ = -x + (-y) := R.zero_add _

theorem R.neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← R.right_distrib, R.add_neg_cancel, R.zero_mul]
  calc (-x) * y = -(x * y) + (x * y + (-x) * y) := by
        rw [← R.add_assoc, R.add_comm (-(x * y)), R.add_neg_cancel, R.zero_add]
    _ = -(x * y) + 0 := by rw [h]
    _ = -(x * y) := R.add_zero _

theorem R.mul_neg (x y : R) : x * (-y) = -(x * y) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.le_refl (x : R) : x ≤ x := by
  induction x using Quotient.ind with | _ a =>
  intro n; refine ⟨0, fun k _ => ?_⟩
  have h0 := (Q.invPow2_pos n).1
  have := Q.add_le_add_right h0 (a.seq k)
  rw [Q.zero_add, Q.add_comm] at this; exact this

theorem R.le_trans {x y z : R} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  intro n
  obtain ⟨N1, hN1⟩ := hxy (n + 1)
  obtain ⟨N2, hN2⟩ := hyz (n + 1)
  refine ⟨max N1 N2, fun k hk => ?_⟩
  have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
  have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
  calc a.seq k ≤ b.seq k + Q.invPow2 (n + 1) := h1
    _ ≤ (c.seq k + Q.invPow2 (n + 1)) + Q.invPow2 (n + 1) := Q.add_le_add_right h2 _
    _ = c.seq k + (Q.invPow2 (n + 1) + Q.invPow2 (n + 1)) := Q.add_assoc _ _ _
    _ = c.seq k + Q.invPow2 n := by rw [Q.invPow2_succ_add]

instance : Trans (α := R) (· ≤ ·) (· ≤ ·) (· ≤ ·) where
  trans := R.le_trans

theorem R.le_antisymm {x y : R} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro n
  obtain ⟨N1, hN1⟩ := hxy n
  obtain ⟨N2, hN2⟩ := hyx n
  refine ⟨max N1 N2, fun k hk => ?_⟩
  have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
  have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
  rw [Q.abs_le_iff]
  constructor
  · have h3 := Q.add_le_add_right h2 (-b.seq k + (-Q.invPow2 n))
    have eq1 : b.seq k + (-b.seq k + (-Q.invPow2 n)) = -Q.invPow2 n := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have eq2 : (a.seq k + Q.invPow2 n) + (-b.seq k + (-Q.invPow2 n)) = a.seq k - b.seq k := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (Q.invPow2 n), Q.add_assoc (-b.seq k),
          Q.add_comm (-Q.invPow2 n), Q.add_neg_cancel, Q.add_zero]
    rw [eq1, eq2] at h3; exact h3
  · have h3 := Q.add_le_add_right h1 (-b.seq k)
    have eq1 : (b.seq k + Q.invPow2 n) + (-b.seq k) = Q.invPow2 n := by
      rw [Q.add_comm (b.seq k), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [eq1] at h3; exact h3

theorem R.le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  by_cases h : RCauchy.le a b
  · exact Or.inl h
  · right
    have hnot : ∃ n0 : Nat, ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ b.seq k + Q.invPow2 n0 < a.seq k := by
      exact Classical.byContradiction fun hne => h (fun n =>
        Classical.byContradiction fun hN => hne ⟨n, fun N =>
          Classical.byContradiction fun hk => hN ⟨N, fun k hNk =>
            Classical.byContradiction fun hle => hk ⟨k, hNk, Q.not_le.mp hle⟩⟩⟩)
    obtain ⟨n0, hn0⟩ := hnot
    intro n
    obtain ⟨Na, hNa⟩ := a.is_cauchy (n0 + 2)
    obtain ⟨Nb, hNb⟩ := b.is_cauchy (n0 + 2)
    obtain ⟨k0, hk0, hlt0⟩ := hn0 (max Na Nb)
    refine ⟨max Na Nb, fun k hk => ?_⟩
    have ha := (Q.abs_le_iff.mp (hNa k0 k (Nat.le_trans (Nat.le_max_left _ _) hk0) (Nat.le_trans (Nat.le_max_left _ _) hk))).2
    have hb := (Q.abs_le_iff.mp (hNb k k0 (Nat.le_trans (Nat.le_max_right _ _) hk) (Nat.le_trans (Nat.le_max_right _ _) hk0))).2
    have hba : b.seq k ≤ a.seq k := by
      have ha' : a.seq k0 ≤ a.seq k + Q.invPow2 (n0 + 2) := by
        have := Q.add_le_add_right ha (a.seq k)
        have eq : (a.seq k0 - a.seq k) + a.seq k = a.seq k0 := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq k), Q.add_neg_cancel, Q.add_zero]
        rw [eq, Q.add_comm (Q.invPow2 (n0 + 2))] at this; exact this
      have hb' : b.seq k ≤ b.seq k0 + Q.invPow2 (n0 + 2) := by
        have := Q.add_le_add_right hb (b.seq k0)
        have eq : (b.seq k - b.seq k0) + b.seq k0 = b.seq k := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq k0), Q.add_neg_cancel, Q.add_zero]
        rw [eq, Q.add_comm (Q.invPow2 (n0 + 2))] at this; exact this
      have hsum : Q.invPow2 (n0 + 2) + Q.invPow2 (n0 + 2) ≤ Q.invPow2 n0 := by
        rw [Q.invPow2_succ_add]; exact Q.invPow2_antitone (by omega)
      have hchain : b.seq k + Q.invPow2 (n0 + 2) ≤ a.seq k + Q.invPow2 (n0 + 2) := by
        calc b.seq k + Q.invPow2 (n0 + 2)
            ≤ (b.seq k0 + Q.invPow2 (n0 + 2)) + Q.invPow2 (n0 + 2) := Q.add_le_add_right hb' _
          _ = b.seq k0 + (Q.invPow2 (n0 + 2) + Q.invPow2 (n0 + 2)) := Q.add_assoc _ _ _
          _ ≤ b.seq k0 + Q.invPow2 n0 := Q.add_le_add (Q.le_refl _) hsum
          _ ≤ a.seq k0 := hlt0.1
          _ ≤ a.seq k + Q.invPow2 (n0 + 2) := ha'
      have := Q.add_le_add_right hchain (-Q.invPow2 (n0 + 2))
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    calc b.seq k ≤ a.seq k := hba
      _ = a.seq k + 0 := (Q.add_zero _).symm
      _ ≤ a.seq k + Q.invPow2 n := Q.add_le_add (Q.le_refl _) (Q.invPow2_pos n).1

theorem R.not_le {x y : R} : ¬(x ≤ y) ↔ y < x := by
  constructor
  · intro h
    cases R.le_total x y with
    | inl hxy => exact absurd hxy h
    | inr hyx => exact ⟨hyx, fun heq => h (heq ▸ R.le_refl x)⟩
  · intro ⟨hyx, hne⟩ hxy
    exact hne (R.le_antisymm hyx hxy)

theorem R.add_le_add_right {x y : R} (h : x ≤ y) (z : R) : x + z ≤ y + z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  intro n
  obtain ⟨N, hN⟩ := h n
  refine ⟨N, fun k hk => ?_⟩
  change a.seq k + c.seq k ≤ (b.seq k + c.seq k) + Q.invPow2 n
  have := Q.add_le_add_right (hN k hk) (c.seq k)
  rw [Q.add_assoc (b.seq k), Q.add_comm (Q.invPow2 n) (c.seq k), ← Q.add_assoc (b.seq k)] at this
  exact this

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h3 := R.add_le_add_right h1 c
  have h4 := R.add_le_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at h4
  exact R.le_trans h3 h4

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_right h (-a + (-b))
  have eq1 : a + (-a + (-b)) = -b := by rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have eq2 : b + (-a + (-b)) = -a := by rw [R.add_comm (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [eq1, eq2] at h1; exact h1

theorem R.mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  obtain ⟨Ka, hKa⟩ := a.bounded
  obtain ⟨Kb, hKb⟩ := b.bounded
  intro n
  obtain ⟨Na, hNa⟩ := hx (n + 2 + Kb)
  obtain ⟨Nb, hNb⟩ := hy (n + 2 + Ka)
  refine ⟨max Na Nb, fun k hk => ?_⟩
  have ha : (0 : Q) ≤ a.seq k + Q.invPow2 (n + 2 + Kb) := hNa k (Nat.le_trans (Nat.le_max_left _ _) hk)
  have hb : (0 : Q) ≤ b.seq k + Q.invPow2 (n + 2 + Ka) := hNb k (Nat.le_trans (Nat.le_max_right _ _) hk)
  have hprod : (0 : Q) ≤ (a.seq k + Q.invPow2 (n + 2 + Kb)) * (b.seq k + Q.invPow2 (n + 2 + Ka)) :=
    Q.mul_nonneg ha hb
  -- Expand: a*b + a*2^-(n+2+Ka) + 2^-(n+2+Kb)*b + 2^-(2n+4+Ka+Kb) <= a*b + 2^-n
  have hexp : (a.seq k + Q.invPow2 (n + 2 + Kb)) * (b.seq k + Q.invPow2 (n + 2 + Ka)) =
      a.seq k * b.seq k + (a.seq k * Q.invPow2 (n + 2 + Ka) +
      (Q.invPow2 (n + 2 + Kb) * b.seq k + Q.invPow2 (n + 2 + Kb) * Q.invPow2 (n + 2 + Ka))) := by
    rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.add_assoc]
  have t1 : a.seq k * Q.invPow2 (n + 2 + Ka) ≤ Q.invPow2 (n + 2) := by
    calc a.seq k * Q.invPow2 (n + 2 + Ka)
        ≤ Q.ofNat (2 ^ Ka) * Q.invPow2 (n + 2 + Ka) :=
          Q.mul_le_mul_of_nonneg_right (Q.invPow2_pos _).1 (Q.le_trans (Q.le_abs_self _) (hKa k))
      _ = Q.ofNat (2 ^ Ka) * (Q.invPow2 (n + 2) * Q.invPow2 Ka) := by rw [Q.invPow2_mul]
      _ = (Q.ofNat (2 ^ Ka) * Q.invPow2 Ka) * Q.invPow2 (n + 2) := by rw [Q.mul_comm (Q.invPow2 (n+2)), ← Q.mul_assoc]
      _ = Q.invPow2 (n + 2) := by rw [Q.ofNat_pow2_mul_invPow2, Q.one_mul]
  have t2 : Q.invPow2 (n + 2 + Kb) * b.seq k ≤ Q.invPow2 (n + 2) := by
    calc Q.invPow2 (n + 2 + Kb) * b.seq k
        ≤ Q.invPow2 (n + 2 + Kb) * Q.ofNat (2 ^ Kb) :=
          Q.mul_le_mul_of_nonneg_left (Q.invPow2_pos _).1 (Q.le_trans (Q.le_abs_self _) (hKb k))
      _ = (Q.invPow2 (n + 2) * Q.invPow2 Kb) * Q.ofNat (2 ^ Kb) := by rw [Q.invPow2_mul]
      _ = Q.invPow2 (n + 2) * (Q.ofNat (2 ^ Kb) * Q.invPow2 Kb) := by rw [Q.mul_assoc, Q.mul_comm (Q.invPow2 Kb)]
      _ = Q.invPow2 (n + 2) := by rw [Q.ofNat_pow2_mul_invPow2, Q.mul_one]
  have t3 : Q.invPow2 (n + 2 + Kb) * Q.invPow2 (n + 2 + Ka) ≤ Q.invPow2 (n + 1) := by
    rw [Q.invPow2_mul]; exact Q.invPow2_antitone (by omega)
  have htail : a.seq k * Q.invPow2 (n + 2 + Ka) +
      (Q.invPow2 (n + 2 + Kb) * b.seq k + Q.invPow2 (n + 2 + Kb) * Q.invPow2 (n + 2 + Ka)) ≤ Q.invPow2 n := by
    calc a.seq k * Q.invPow2 (n + 2 + Ka) +
          (Q.invPow2 (n + 2 + Kb) * b.seq k + Q.invPow2 (n + 2 + Kb) * Q.invPow2 (n + 2 + Ka))
        ≤ Q.invPow2 (n + 2) + (Q.invPow2 (n + 2) + Q.invPow2 (n + 1)) :=
          Q.add_le_add t1 (Q.add_le_add t2 t3)
      _ = (Q.invPow2 (n + 2) + Q.invPow2 (n + 2)) + Q.invPow2 (n + 1) := (Q.add_assoc _ _ _).symm
      _ = Q.invPow2 (n + 1) + Q.invPow2 (n + 1) := by rw [Q.invPow2_succ_add]
      _ = Q.invPow2 n := Q.invPow2_succ_add n
  rw [hexp] at hprod
  exact Q.le_trans hprod (Q.add_le_add (Q.le_refl _) htail)

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by have := R.add_le_add_right hab (-a); rw [R.add_neg_cancel] at this; exact this
  have h2 : 0 ≤ c * (b - a) := R.mul_nonneg hc h1
  have h3 : c * (b - a) = c * b - c * a := by
    rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, ← R.sub_eq_add_neg]
  rw [h3] at h2
  have h4 := R.add_le_add_right h2 (c * a)
  rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(c * a)), R.add_neg_cancel, R.add_zero] at h4
  exact h4

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left hc hab

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q := by
  apply Quotient.sound; intro n; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) ≤ Q.invPow2 n
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q := by
  apply Quotient.sound; intro n; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (p * q - p * q) ≤ Q.invPow2 n
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
  have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [h0]; exact (Q.invPow2_pos n).1

theorem R.ofQ_le_iff {p q : Q} : R.ofQ p ≤ R.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Q.le_of_forall_add_invPow2
    intro n; obtain ⟨N, hN⟩ := h n; exact hN N (Nat.le_refl N)
  · intro h n; refine ⟨0, fun _ _ => ?_⟩
    exact Q.le_trans h (by have := Q.add_le_add_right (Q.invPow2_pos n).1 q; rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem R.ofQ_lt_iff {p q : Q} : R.ofQ p < R.ofQ q ↔ p < q := by
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨R.ofQ_le_iff.mp hle, fun heq => hne (congrArg R.ofQ heq)⟩
  · intro ⟨hle, hne⟩
    refine ⟨R.ofQ_le_iff.mpr hle, fun heq => hne (Q.le_antisymm hle (R.ofQ_le_iff.mp (heq ▸ R.le_refl _)))⟩

def R.invPow2 (n : Nat) : R := R.ofQ (Q.invPow2 n)

theorem R.invPow2_pos (n : Nat) : (0 : R) < R.invPow2 n :=
  R.ofQ_lt_iff.mpr (Q.invPow2_pos n)

theorem R.invPow2_succ_add (n : Nat) : R.invPow2 (n + 1) + R.invPow2 (n + 1) = R.invPow2 n := by
  unfold R.invPow2; rw [← R.ofQ_add, Q.invPow2_succ_add]

theorem R.invPow2_antitone {m n : Nat} (h : m ≤ n) : R.invPow2 n ≤ R.invPow2 m :=
  R.ofQ_le_iff.mpr (Q.invPow2_antitone h)

open Classical in
noncomputable def R.abs (x : R) : R := if 0 ≤ x then x else -x

theorem R.abs_nonneg (x : R) : 0 ≤ R.abs x := by
  unfold R.abs; split
  · assumption
  · rename_i h; rw [← R.neg_zero]; exact R.neg_le_neg (R.not_le.mp h).1

theorem R.le_abs_self (x : R) : x ≤ R.abs x := by
  unfold R.abs; split
  · exact R.le_refl x
  · rename_i h; have hx := (R.not_le.mp h).1
    exact R.le_trans hx (by rw [← R.neg_zero]; exact R.neg_le_neg hx)

theorem R.neg_le_abs_self (x : R) : -x ≤ R.abs x := by
  unfold R.abs; split
  · rename_i hx; exact R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg hx) hx
  · exact R.le_refl (-x)

theorem R.abs_le_iff {x b : R} : R.abs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs_self x) h⟩
    have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self x) h); rw [R.neg_neg] at this; exact this
  · intro ⟨h1, h2⟩; unfold R.abs; split
    · exact h2
    · have := R.neg_le_neg h1; rw [R.neg_neg] at this; exact this

theorem R.abs_zero : R.abs (0 : R) = 0 := by unfold R.abs; simp [R.le_refl]

theorem R.abs_neg (x : R) : R.abs (-x) = R.abs x := by
  apply R.le_antisymm
  · rw [R.abs_le_iff]; exact ⟨R.neg_le_neg (R.le_abs_self x), R.neg_le_abs_self x⟩
  · rw [R.abs_le_iff]
    have h1 := R.neg_le_neg (R.le_abs_self (-x)); rw [R.neg_neg] at h1
    have h2 := R.neg_le_abs_self (-x); rw [R.neg_neg] at h2
    exact ⟨h1, h2⟩

theorem R.abs_add_le (x y : R) : R.abs (x + y) ≤ R.abs x + R.abs y := by
  rw [R.abs_le_iff]; constructor
  · rw [R.neg_add]
    exact R.add_le_add (R.abs_le_iff.mp (R.le_refl (R.abs x))).1 (R.abs_le_iff.mp (R.le_refl (R.abs y))).1
  · exact R.add_le_add (R.le_abs_self x) (R.le_abs_self y)

theorem R.abs_sub_comm (x y : R) : R.abs (x - y) = R.abs (y - x) := by
  have h : x - y = -(y - x) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
  rw [h, R.abs_neg]

theorem R.abs_sub_triangle (a b c : R) : R.abs (a - c) ≤ R.abs (a - b) + R.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-b) b, R.add_comm (-b) b, R.add_neg_cancel, R.zero_add]
  rw [h]; exact R.abs_add_le _ _

theorem R.abs_mul (x y : R) : R.abs (x * y) = R.abs x * R.abs y := by
  unfold R.abs; split <;> split <;> split
  · rfl
  · rename_i hxy hx hy
    have h0 : x * y ≤ 0 := by have := R.mul_le_mul_of_nonneg_left hx (R.not_le.mp hy).1; rw [R.mul_zero] at this; exact this
    rw [R.mul_neg, R.le_antisymm h0 hxy, R.neg_zero]
  · rename_i hxy hx hy
    have h0 : x * y ≤ 0 := by have := R.mul_le_mul_of_nonneg_right hy (R.not_le.mp hx).1; rw [R.zero_mul] at this; exact this
    rw [R.neg_mul, R.le_antisymm h0 hxy, R.neg_zero]
  · rw [R.neg_mul, R.mul_neg, R.neg_neg]
  · rename_i hxy hx hy; exact absurd (R.mul_nonneg hx hy) hxy
  · rw [R.mul_neg]
  · rw [R.neg_mul]
  · rename_i hxy hx hy
    have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg (R.not_le.mp hx).1
    have hny : 0 ≤ -y := by rw [← R.neg_zero]; exact R.neg_le_neg (R.not_le.mp hy).1
    have hpos := R.mul_nonneg hnx hny
    rw [R.neg_mul, R.mul_neg, R.neg_neg] at hpos; exact absurd hpos hxy

theorem R.exists_invPow2_le {x : R} (hx : 0 < x) : ∃ n : Nat, R.invPow2 n ≤ x := by
  induction x using Quotient.ind with | _ a =>
  have hnot : ¬(RCauchy.le a ⟨fun _ => 0, fun n => ⟨0, fun _ _ _ _ => by
      rw [Q.sub_eq_add_neg, Q.add_neg_cancel]; have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
      rw [h0]; exact (Q.invPow2_pos n).1⟩⟩) := fun hle =>
    hx.2 (R.le_antisymm hx.1 hle)
  have hex : ∃ n0 : Nat, ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ Q.invPow2 n0 < a.seq k := by
    exact Classical.byContradiction fun hne => hnot (fun n =>
      Classical.byContradiction fun hN => hne ⟨n, fun N =>
        Classical.byContradiction fun hk => hN ⟨N, fun k hNk =>
          Classical.byContradiction fun hle => hk ⟨k, hNk, by
            have hlt := Q.not_le.mp hle; rw [Q.zero_add] at hlt; exact hlt⟩⟩⟩)
  obtain ⟨n0, hn0⟩ := hex
  obtain ⟨Na, hNa⟩ := a.is_cauchy (n0 + 1)
  obtain ⟨k0, hk0, hlt0⟩ := hn0 Na
  refine ⟨n0 + 1, fun m => ⟨Na, fun k hk => ?_⟩⟩
  have ha := (Q.abs_le_iff.mp (hNa k0 k hk0 hk)).2
  have ha' : a.seq k0 ≤ a.seq k + Q.invPow2 (n0 + 1) := by
    have := Q.add_le_add_right ha (a.seq k)
    have eq : (a.seq k0 - a.seq k) + a.seq k = a.seq k0 := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq k), Q.add_neg_cancel, Q.add_zero]
    rw [eq, Q.add_comm (Q.invPow2 (n0 + 1))] at this; exact this
  have hstep : Q.invPow2 (n0 + 1) ≤ a.seq k := by
    have h1 : Q.invPow2 (n0 + 1) + Q.invPow2 (n0 + 1) ≤ a.seq k + Q.invPow2 (n0 + 1) := by
      rw [Q.invPow2_succ_add]; exact Q.le_trans hlt0.1 ha'
    have := Q.add_le_add_right h1 (-Q.invPow2 (n0 + 1))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    exact this
  exact Q.le_trans hstep (by have := Q.add_le_add_right (Q.invPow2_pos m).1 (a.seq k); rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem R.le_of_forall_add_invPow2 {x y : R} (h : ∀ n : Nat, x ≤ y + R.invPow2 n) : x ≤ y := by
  exact Classical.byContradiction fun hxy => by
    have hyx : y < x := R.not_le.mp hxy
    have hpos : (0 : R) < x - y := by
      refine ⟨?_, ?_⟩
      · have := R.add_le_add_right hyx.1 (-y); rw [R.add_neg_cancel] at this; exact this
      · intro heq
        have : x = y := by
          calc x = (x - y) + y := by rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-y), R.add_neg_cancel, R.add_zero]
            _ = 0 + y := by rw [heq.symm]
            _ = y := R.zero_add y
        exact hyx.2 this.symm
    obtain ⟨n, hn⟩ := R.exists_invPow2_le hpos
    have hn1 := h (n + 1)
    have hsub : x - y ≤ R.invPow2 (n + 1) := by
      have := R.add_le_add_right hn1 (-y)
      have eq1 : y + R.invPow2 (n + 1) + (-y) = R.invPow2 (n + 1) := by
        rw [R.add_comm y, R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [eq1] at this; exact this
    have hstep := R.le_trans hn hsub
    have hlt : R.invPow2 (n + 1) < R.invPow2 n := R.ofQ_lt_iff.mpr (by
      rw [← Q.invPow2_succ_add n]
      refine ⟨by have := Q.add_le_add_right (Q.invPow2_pos (n+1)).1 (Q.invPow2 (n+1)); rw [Q.zero_add, Q.add_comm] at this; exact this,
              fun heq => by
                have h0 : Q.invPow2 (n + 1) = 0 := by
                  have := congrArg (fun t => t + (-Q.invPow2 (n + 1))) heq
                  rw [Q.add_neg_cancel, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this; exact this.symm
                exact (Q.invPow2_pos (n + 1)).2 h0.symm⟩)
    exact (R.not_le.mpr hlt) hstep

theorem R.exists_q_approx (x : R) (n : Nat) : ∃ q : Q, R.abs (x - R.ofQ q) ≤ R.invPow2 n := by
  induction x using Quotient.ind with | _ a =>
  obtain ⟨N, hN⟩ := a.is_cauchy n
  refine ⟨a.seq N, ?_⟩
  rw [R.abs_le_iff]; constructor
  · intro m; refine ⟨N, fun k hk => ?_⟩
    have h1 := (Q.abs_le_iff.mp (hN k N hk (Nat.le_refl N))).1
    change -Q.invPow2 n ≤ (a.seq k + (-a.seq N)) + Q.invPow2 m
    exact Q.le_trans h1 (by have := Q.add_le_add_right (Q.invPow2_pos m).1 (a.seq k - a.seq N); rw [Q.zero_add, Q.add_comm] at this; exact this)
  · intro m; refine ⟨N, fun k hk => ?_⟩
    have h2 := (Q.abs_le_iff.mp (hN k N hk (Nat.le_refl N))).2
    change a.seq k + (-a.seq N) ≤ Q.invPow2 n + Q.invPow2 m
    exact Q.le_trans h2 (by have := Q.add_le_add_right (Q.invPow2_pos m).1 (Q.invPow2 n); rw [Q.zero_add, Q.add_comm] at this; exact this)

/-! ### Multiplicative Inverse on `R` -/

theorem R.exists_inv {x : R} (hx : x ≠ 0) : ∃ y : R, x * y = 1 := by
  have habs_pos : (0 : R) < R.abs x := by
    refine ⟨R.abs_nonneg x, fun heq => hx ?_⟩
    have hle : R.abs x ≤ 0 := heq.symm ▸ R.le_refl 0
    have ⟨h1, h2⟩ := R.abs_le_iff.mp hle
    rw [R.neg_zero] at h1
    exact R.le_antisymm h2 h1
  obtain ⟨n0, hn0⟩ := R.exists_invPow2_le habs_pos
  have habs_cases : R.invPow2 n0 ≤ x ∨ R.invPow2 n0 ≤ -x := by
    by_cases hpos : (0 : R) ≤ x
    · left; unfold R.abs at hn0; simp only [hpos, ↓reduceIte] at hn0; exact hn0
    · right; unfold R.abs at hn0; simp only [hpos, ↓reduceIte] at hn0; exact hn0
  -- Build inverse directly from representative a of x
  induction x using Quotient.ind with | _ a =>
  -- For large k, |a.seq k| >= 2^-(n0+1)
  have hge : ∃ N0 : Nat, ∀ k : Nat, N0 ≤ k → Q.invPow2 (n0 + 1) ≤ Q.abs (a.seq k) := by
    obtain ⟨Na, hNa⟩ := a.is_cauchy (n0 + 2)
    have hlim : ∃ k0 : Nat, Na ≤ k0 ∧ Q.invPow2 (n0 + 1) + Q.invPow2 (n0 + 2) ≤ Q.abs (a.seq k0) := by
      cases habs_cases with
      | inl hn0' =>
        obtain ⟨Nb, hNb⟩ := hn0' (n0 + 2)
        let k0 := max Na Nb
        refine ⟨k0, Nat.le_max_left _ _, ?_⟩
        have h1 : Q.invPow2 n0 ≤ a.seq k0 + Q.invPow2 (n0 + 2) := hNb k0 (Nat.le_max_right _ _)
        have h2 : Q.invPow2 (n0 + 1) + Q.invPow2 (n0 + 2) + Q.invPow2 (n0 + 2) = Q.invPow2 n0 := by
          rw [Q.add_assoc, Q.invPow2_succ_add, Q.invPow2_succ_add]
        rw [← h2] at h1
        have h3 := Q.add_le_add_right h1 (-Q.invPow2 (n0 + 2))
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
        exact Q.le_trans h3 (Q.le_abs_self _)
      | inr hn0' =>
        obtain ⟨Nb, hNb⟩ := hn0' (n0 + 2)
        let k0 := max Na Nb
        refine ⟨k0, Nat.le_max_left _ _, ?_⟩
        have h1 : Q.invPow2 n0 ≤ -a.seq k0 + Q.invPow2 (n0 + 2) := hNb k0 (Nat.le_max_right _ _)
        have h2 : Q.invPow2 (n0 + 1) + Q.invPow2 (n0 + 2) + Q.invPow2 (n0 + 2) = Q.invPow2 n0 := by
          rw [Q.add_assoc, Q.invPow2_succ_add, Q.invPow2_succ_add]
        rw [← h2] at h1
        have h3 := Q.add_le_add_right h1 (-Q.invPow2 (n0 + 2))
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
        exact Q.le_trans h3 (Q.neg_le_abs_self _)
    obtain ⟨k0, hk0, hbig⟩ := hlim
    refine ⟨Na, fun k hk => ?_⟩
    have hdiff := hNa k0 k hk0 hk
    have htri : Q.abs (a.seq k0) ≤ Q.abs (a.seq k) + Q.abs (a.seq k0 - a.seq k) := by
      have eq : a.seq k + (a.seq k0 - a.seq k) = a.seq k0 := by
        rw [Q.sub_eq_add_neg, Q.add_comm (a.seq k0), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have := Q.abs_add_le (a.seq k) (a.seq k0 - a.seq k)
      rw [eq] at this; exact this
    have h1 := Q.le_trans hbig (Q.le_trans htri (Q.add_le_add (Q.le_refl _) hdiff))
    have := Q.add_le_add_right h1 (-Q.invPow2 (n0 + 2))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    exact this
  obtain ⟨N0, hN0⟩ := hge
  let b : RCauchy := {
    seq := fun k => if k < N0 then 0 else Q.inv (a.seq k)
    is_cauchy := fun n => by
      obtain ⟨N1, hN1⟩ := a.is_cauchy (n + 2 * (n0 + 1))
      refine ⟨max N0 N1, fun i j hi hj => ?_⟩
      have hi0 : ¬(i < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hi)
      have hj0 : ¬(j < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hj)
      simp only [hi0, hj0, ↓reduceIte]
      have hai_ge := hN0 i (Nat.le_trans (Nat.le_max_left _ _) hi)
      have haj_ge := hN0 j (Nat.le_trans (Nat.le_max_left _ _) hj)
      have hai_ne : a.seq i ≠ 0 := fun h0 => by
        rw [h0] at hai_ge
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0] at hai_ge
        exact (Q.not_le.mpr (Q.invPow2_pos (n0 + 1))) hai_ge
      have haj_ne : a.seq j ≠ 0 := fun h0 => by
        rw [h0] at haj_ge
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0] at haj_ge
        exact (Q.not_le.mpr (Q.invPow2_pos (n0 + 1))) haj_ge
      have eq : Q.inv (a.seq i) - Q.inv (a.seq j) = (a.seq j - a.seq i) * (Q.inv (a.seq i) * Q.inv (a.seq j)) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
        have t1 : a.seq j * (Q.inv (a.seq i) * Q.inv (a.seq j)) = Q.inv (a.seq i) := by
          rw [Q.mul_comm (Q.inv (a.seq i)), ← Q.mul_assoc, Q.mul_inv_cancel haj_ne, Q.one_mul]
        have t2 : a.seq i * (Q.inv (a.seq i) * Q.inv (a.seq j)) = Q.inv (a.seq j) := by
          rw [← Q.mul_assoc, Q.mul_inv_cancel hai_ne, Q.one_mul]
        rw [t1, t2]
      have hinv_le : ∀ q : Q, Q.invPow2 (n0 + 1) ≤ Q.abs q → q ≠ 0 → Q.abs (Q.inv q) ≤ Q.ofNat (2 ^ (n0 + 1)) := by
        intro q hq hqne
        have h1 : Q.abs q * Q.abs (Q.inv q) = 1 := by
          rw [← Q.abs_mul, Q.mul_inv_cancel hqne]; unfold Q.abs
          have h01 : (0 : Q) ≤ 1 := by change (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat); omega
          simp [h01]
        have h2 : Q.invPow2 (n0 + 1) * Q.abs (Q.inv q) ≤ 1 := by
          rw [← h1]; exact Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _) hq
        have h3 := Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le (2 ^ (n0 + 1)))) h2
        rw [← Q.mul_assoc, Q.ofNat_pow2_mul_invPow2, Q.one_mul, Q.mul_one] at h3
        exact h3
      rw [eq, Q.abs_mul, Q.abs_mul]
      have hbi := hinv_le (a.seq i) hai_ge hai_ne
      have hbj := hinv_le (a.seq j) haj_ge haj_ne
      have hdiff := hN1 j i (Nat.le_trans (Nat.le_max_right _ _) hj) (Nat.le_trans (Nat.le_max_right _ _) hi)
      have hprod_b : Q.abs (Q.inv (a.seq i)) * Q.abs (Q.inv (a.seq j)) ≤ Q.ofNat (2 ^ (2 * (n0 + 1))) := by
        calc Q.abs (Q.inv (a.seq i)) * Q.abs (Q.inv (a.seq j))
            ≤ Q.ofNat (2 ^ (n0 + 1)) * Q.ofNat (2 ^ (n0 + 1)) :=
              Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg _) hbi)
                         (Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le _)) hbj)
          _ = Q.ofNat (2 ^ (n0 + 1) * 2 ^ (n0 + 1)) := (Q.ofNat_mul _ _).symm
          _ = Q.ofNat (2 ^ (2 * (n0 + 1))) := by rw [← Nat.pow_add, Nat.two_mul]
      calc Q.abs (a.seq j - a.seq i) * (Q.abs (Q.inv (a.seq i)) * Q.abs (Q.inv (a.seq j)))
          ≤ Q.invPow2 (n + 2 * (n0 + 1)) * Q.ofNat (2 ^ (2 * (n0 + 1))) :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hprod_b)
                       (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat (Nat.zero_le _)) hdiff)
        _ = (Q.invPow2 n * Q.invPow2 (2 * (n0 + 1))) * Q.ofNat (2 ^ (2 * (n0 + 1))) := by rw [Q.invPow2_mul]
        _ = Q.invPow2 n * (Q.ofNat (2 ^ (2 * (n0 + 1))) * Q.invPow2 (2 * (n0 + 1))) := by
            rw [Q.mul_assoc, Q.mul_comm (Q.invPow2 (2 * (n0 + 1)))]
        _ = Q.invPow2 n := by rw [Q.ofNat_pow2_mul_invPow2, Q.mul_one]
  }
  refine ⟨R.ofCauchy b, ?_⟩
  apply Quotient.sound
  intro n
  refine ⟨N0, fun k hk => ?_⟩
  have hnk : ¬(k < N0) := Nat.not_lt.mpr hk
  change Q.abs (a.seq k * (if k < N0 then 0 else Q.inv (a.seq k)) - 1) ≤ Q.invPow2 n
  simp only [hnk, ↓reduceIte]
  have hak_ne : a.seq k ≠ 0 := fun h0 => by
    have hge_k := hN0 k hk; rw [h0] at hge_k
    have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
    rw [ha0] at hge_k; exact (Q.not_le.mpr (Q.invPow2_pos (n0 + 1))) hge_k
  rw [Q.mul_inv_cancel hak_ne, Q.sub_eq_add_neg, Q.add_neg_cancel]
  have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
  rw [ha0]; exact (Q.invPow2_pos n).1

open Classical in
noncomputable def R.inv (x : R) : R :=
  if h : x ≠ 0 then Classical.choose (R.exists_inv h) else 0

theorem R.mul_inv_cancel {x : R} (hx : x ≠ 0) : x * R.inv x = 1 := by
  unfold R.inv
  split
  · exact Classical.choose_spec (R.exists_inv hx)
  · contradiction

theorem R.inv_mul_cancel {x : R} (hx : x ≠ 0) : R.inv x * x = 1 := by
  rw [R.mul_comm, R.mul_inv_cancel hx]

theorem R.zero_lt_one : (0 : R) < 1 :=
  R.ofQ_lt_iff.mpr ⟨by change (0:Int)*(1:Nat) ≤ (1:Int)*(1:Nat); omega,
    fun h => by have heq : (0:Int)*(1:Nat) = (1:Int)*(1:Nat) := Quotient.exact h; omega⟩

theorem R.inv_pos {x : R} (hx : 0 < x) : 0 < R.inv x := by
  have hne : x ≠ 0 := hx.2.symm
  refine ⟨?_, fun heq => ?_⟩
  · exact Classical.byContradiction fun hlt => by
      have hneg : R.inv x ≤ 0 := (R.not_le.mp hlt).1
      have hprod : x * R.inv x ≤ 0 := by
        have := R.mul_le_mul_of_nonneg_left hx.1 hneg; rw [R.mul_zero] at this; exact this
      rw [R.mul_inv_cancel hne] at hprod
      exact (R.not_le.mpr R.zero_lt_one) hprod
  · have := R.mul_inv_cancel hne
    rw [← heq, R.mul_zero] at this
    exact R.zero_lt_one.2 this

/-! ### Convergence, Cauchy Completeness, Bolzano-Weierstrass, and Diagonal Extraction -/

def R.Tendsto (f : Nat → R) (L : R) : Prop :=
  ∀ n : Nat, ∃ N : Nat, ∀ k : Nat, N ≤ k → R.abs (f k - L) ≤ R.invPow2 n

def R.IsCauchySeq (f : Nat → R) : Prop :=
  ∀ n : Nat, ∃ N : Nat, ∀ i j : Nat, N ≤ i → N ≤ j → R.abs (f i - f j) ≤ R.invPow2 n

theorem R.cauchy_converges {f : Nat → R} (hf : R.IsCauchySeq f) : ∃ L : R, R.Tendsto f L := by
  let q : Nat → Q := fun k => Classical.choose (R.exists_q_approx (f k) k)
  have hq : ∀ k : Nat, R.abs (f k - R.ofQ (q k)) ≤ R.invPow2 k :=
    fun k => Classical.choose_spec (R.exists_q_approx (f k) k)
  let c : RCauchy := {
    seq := q
    is_cauchy := fun n => by
      obtain ⟨N, hN⟩ := hf (n + 1)
      refine ⟨max N (n + 2), fun i j hi hj => ?_⟩
      have hfi := hq i
      have hfj := hq j
      have hfij := hN i j (Nat.le_trans (Nat.le_max_left _ _) hi) (Nat.le_trans (Nat.le_max_left _ _) hj)
      have hle_R : R.abs (R.ofQ (q i) - R.ofQ (q j)) ≤ R.invPow2 n := by
        calc R.abs (R.ofQ (q i) - R.ofQ (q j))
            ≤ R.abs (R.ofQ (q i) - f i) + R.abs (f i - R.ofQ (q j)) := R.abs_sub_triangle _ _ _
          _ ≤ R.abs (f i - R.ofQ (q i)) + (R.abs (f i - f j) + R.abs (f j - R.ofQ (q j))) := by
              rw [R.abs_sub_comm (R.ofQ (q i)) (f i)]
              exact R.add_le_add (R.le_refl _) (R.abs_sub_triangle _ _ _)
          _ ≤ R.invPow2 i + (R.invPow2 (n + 1) + R.invPow2 j) :=
              R.add_le_add hfi (R.add_le_add hfij hfj)
          _ ≤ R.invPow2 (n + 2) + (R.invPow2 (n + 1) + R.invPow2 (n + 2)) :=
              R.add_le_add (R.invPow2_antitone (Nat.le_trans (Nat.le_max_right _ _) hi))
                (R.add_le_add (R.le_refl _) (R.invPow2_antitone (Nat.le_trans (Nat.le_max_right _ _) hj)))
          _ = (R.invPow2 (n + 2) + R.invPow2 (n + 2)) + R.invPow2 (n + 1) := by
              rw [R.add_comm (R.invPow2 (n + 1)) (R.invPow2 (n + 2)), ← R.add_assoc]
          _ = R.invPow2 (n + 1) + R.invPow2 (n + 1) := by rw [R.invPow2_succ_add]
          _ = R.invPow2 n := R.invPow2_succ_add n
      have ⟨h1, h2⟩ := R.abs_le_iff.mp hle_R
      have hq_sub : R.ofQ (q i - q j) = R.ofQ (q i) - R.ofQ (q j) := by
        rw [Q.sub_eq_add_neg, R.ofQ_add, R.sub_eq_add_neg]; congr 1
      rw [← hq_sub] at h1 h2
      rw [Q.abs_le_iff]
      refine ⟨R.ofQ_le_iff.mp ?_, R.ofQ_le_iff.mp h2⟩
      have hneg : R.ofQ (-Q.invPow2 n) = -R.invPow2 n := by
        apply Quotient.sound; intro m; refine ⟨0, fun _ _ => ?_⟩
        change Q.abs (-Q.invPow2 n - (-Q.invPow2 n)) ≤ Q.invPow2 m
        rw [Q.sub_eq_add_neg, Q.add_neg_cancel]
        have ha0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
        rw [ha0]; exact (Q.invPow2_pos m).1
      rw [hneg]; exact h1
  }
  refine ⟨R.ofCauchy c, fun n => ?_⟩
  obtain ⟨N, hN⟩ := c.is_cauchy (n + 1)
  refine ⟨max N (n + 1), fun k hk => ?_⟩
  have h1 : R.abs (f k - R.ofQ (q k)) ≤ R.invPow2 (n + 1) :=
    R.le_trans (hq k) (R.invPow2_antitone (Nat.le_trans (Nat.le_max_right _ _) hk))
  have h2 : R.abs (R.ofQ (q k) - R.ofCauchy c) ≤ R.invPow2 (n + 1) := by
    rw [R.abs_le_iff]; constructor
    · intro m; refine ⟨N, fun j hj => ?_⟩
      have hj' := (Q.abs_le_iff.mp (hN k j (Nat.le_trans (Nat.le_max_left _ _) hk) hj)).1
      change -Q.invPow2 (n + 1) ≤ (q k + (-q j)) + Q.invPow2 m
      exact Q.le_trans hj' (by have := Q.add_le_add_right (Q.invPow2_pos m).1 (q k - q j); rw [Q.zero_add, Q.add_comm] at this; exact this)
    · intro m; refine ⟨N, fun j hj => ?_⟩
      have hj' := (Q.abs_le_iff.mp (hN k j (Nat.le_trans (Nat.le_max_left _ _) hk) hj)).2
      change q k + (-q j) ≤ Q.invPow2 (n + 1) + Q.invPow2 m
      exact Q.le_trans hj' (by have := Q.add_le_add_right (Q.invPow2_pos m).1 (Q.invPow2 (n + 1)); rw [Q.zero_add, Q.add_comm] at this; exact this)
  calc R.abs (f k - R.ofCauchy c)
      ≤ R.abs (f k - R.ofQ (q k)) + R.abs (R.ofQ (q k) - R.ofCauchy c) := R.abs_sub_triangle _ _ _
    _ ≤ R.invPow2 (n + 1) + R.invPow2 (n + 1) := R.add_le_add h1 h2
    _ = R.invPow2 n := R.invPow2_succ_add n

theorem R.tendsto_unique {f : Nat → R} {L1 L2 : R} (h1 : R.Tendsto f L1) (h2 : R.Tendsto f L2) :
    L1 = L2 := by
  have h0 : R.abs (L1 - L2) ≤ 0 := by
    apply R.le_of_forall_add_invPow2; intro n
    rw [R.zero_add]
    obtain ⟨N1, hN1⟩ := h1 (n + 1)
    obtain ⟨N2, hN2⟩ := h2 (n + 1)
    let k := max N1 N2
    calc R.abs (L1 - L2)
        ≤ R.abs (L1 - f k) + R.abs (f k - L2) := R.abs_sub_triangle _ _ _
      _ = R.abs (f k - L1) + R.abs (f k - L2) := by rw [R.abs_sub_comm]
      _ ≤ R.invPow2 (n + 1) + R.invPow2 (n + 1) :=
          R.add_le_add (hN1 k (Nat.le_max_left _ _)) (hN2 k (Nat.le_max_right _ _))
      _ = R.invPow2 n := R.invPow2_succ_add n
  have ⟨ha, hb⟩ := R.abs_le_iff.mp h0
  rw [R.neg_zero] at ha
  have hz : L1 - L2 = 0 := R.le_antisymm hb ha
  calc L1 = (L1 - L2) + L2 := by rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-L2), R.add_neg_cancel, R.add_zero]
    _ = 0 + L2 := by rw [hz]
    _ = L2 := R.zero_add L2

theorem R.tendsto_le {f : Nat → R} {L B : R} (hf : R.Tendsto f L) (hB : ∀ k, f k ≤ B) : L ≤ B := by
  apply R.le_of_forall_add_invPow2; intro n
  obtain ⟨N, hN⟩ := hf n
  have h1 := (R.abs_le_iff.mp (hN N (Nat.le_refl N))).1
  -- -2^-n <= f N - L => L <= f N + 2^-n <= B + 2^-n
  have h2 := R.add_le_add_right h1 (L + R.invPow2 n)
  have eq1 : -R.invPow2 n + (L + R.invPow2 n) = L := by
    rw [R.add_comm L, ← R.add_assoc, R.add_comm (-R.invPow2 n), R.add_neg_cancel, R.zero_add]
  have eq2 : (f N - L) + (L + R.invPow2 n) = f N + R.invPow2 n := by
    rw [R.sub_eq_add_neg, R.add_assoc, ← R.add_assoc (-L), R.add_comm (-L), R.add_neg_cancel, R.zero_add]
  rw [eq1, eq2] at h2
  exact R.le_trans h2 (R.add_le_add_right (hB N) _)

theorem R.tendsto_ge {f : Nat → R} {L B : R} (hf : R.Tendsto f L) (hB : ∀ k, B ≤ f k) : B ≤ L := by
  apply R.le_of_forall_add_invPow2; intro n
  obtain ⟨N, hN⟩ := hf n
  have h1 := (R.abs_le_iff.mp (hN N (Nat.le_refl N))).2
  have h2 := R.add_le_add_right h1 L
  have eq1 : (f N - L) + L = f N := by
    rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-L), R.add_neg_cancel, R.add_zero]
  rw [eq1, R.add_comm (R.invPow2 n)] at h2
  exact R.le_trans (hB N) h2

theorem R.tendsto_abs_le {f : Nat → R} {L B : R} (hf : R.Tendsto f L) (hB : ∀ k, R.abs (f k) ≤ B) :
    R.abs L ≤ B := by
  rw [R.abs_le_iff]
  exact ⟨R.tendsto_ge hf (fun k => (R.abs_le_iff.mp (hB k)).1),
         R.tendsto_le hf (fun k => (R.abs_le_iff.mp (hB k)).2)⟩

theorem R.invPow2_zero : R.invPow2 0 = 1 := by
  unfold R.invPow2; apply congrArg R.ofQ; apply Quotient.sound
  change (1 : Int) * (1 : Nat) = (1 : Int) * ((2 ^ 0 : Nat) : Int); simp

theorem R.invPow2_mul (m n : Nat) : R.invPow2 m * R.invPow2 n = R.invPow2 (m + n) := by
  unfold R.invPow2; rw [← R.ofQ_mul, Q.invPow2_mul]

theorem R.exists_pow2_ge (x : R) : ∃ K : Nat, x ≤ R.ofNat (2 ^ K) := by
  obtain ⟨q, hq⟩ := R.exists_q_approx x 0
  have h1 := (R.abs_le_iff.mp hq).2
  have hxq : x ≤ R.ofQ q + R.invPow2 0 := by
    have := R.add_le_add_right h1 (R.ofQ q)
    have eq1 : (x - R.ofQ q) + R.ofQ q = x := by
      rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-R.ofQ q), R.add_neg_cancel, R.add_zero]
    rw [eq1, R.add_comm (R.invPow2 0)] at this; exact this
  obtain ⟨K, hK⟩ := Q.exists_pow2_gt (q + Q.invPow2 0)
  refine ⟨K, R.le_trans hxq ?_⟩
  unfold R.invPow2 R.ofNat
  rw [← R.ofQ_add]
  exact R.ofQ_le_iff.mpr hK

/-- Bolzano-Weierstrass: every bounded sequence in `[-B, B]` has a convergent subsequence. -/
theorem R.bolzano_weierstrass (f : Nat → R) (B : R) (hB : 0 ≤ B) (hf : ∀ k, R.abs (f k) ≤ B) :
    ∃ (φ : Nat → Nat) (L : R), (∀ n, φ n < φ (n + 1)) ∧ R.Tendsto (fun n => f (φ n)) L := by
  let InfIn (a b : R) : Prop := ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a ≤ f k ∧ f k ≤ b
  have h0 : InfIn (-B) B := fun N => ⟨N, Nat.le_refl N, (R.abs_le_iff.mp (hf N)).1, (R.abs_le_iff.mp (hf N)).2⟩
  have hhalf : R.invPow2 1 + R.invPow2 1 = 1 := by rw [R.invPow2_succ_add, R.invPow2_zero]
  have hstep : ∀ a b : R, a ≤ b → InfIn a b →
      ∃ a' b' : R, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ b' - a' = R.invPow2 1 * (b - a) ∧ InfIn a' b' := by
    intro a b hab hinf
    let mid := R.invPow2 1 * (a + b)
    have hleft_len : mid - a = R.invPow2 1 * (b - a) := by
      have h1 : a = R.invPow2 1 * a + R.invPow2 1 * a := by
        rw [← R.right_distrib, hhalf, R.one_mul]
      calc mid - a
          = (R.invPow2 1 * a + R.invPow2 1 * b) + (-(R.invPow2 1 * a) + (-(R.invPow2 1 * a))) := by
            dsimp only [mid]; rw [R.sub_eq_add_neg, R.left_distrib, ← R.neg_add, ← h1]
        _ = R.invPow2 1 * b + (-(R.invPow2 1 * a)) := by
            rw [R.add_comm (R.invPow2 1 * a) (R.invPow2 1 * b), R.add_assoc (R.invPow2 1 * b),
                ← R.add_assoc (R.invPow2 1 * a), R.add_neg_cancel, R.zero_add]
        _ = R.invPow2 1 * (b - a) := by rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    have hright_len : b - mid = R.invPow2 1 * (b - a) := by
      have h1 : b = R.invPow2 1 * b + R.invPow2 1 * b := by
        rw [← R.right_distrib, hhalf, R.one_mul]
      calc b - mid
          = (R.invPow2 1 * b + R.invPow2 1 * b) + (-(R.invPow2 1 * a) + (-(R.invPow2 1 * b))) := by
            dsimp only [mid]; rw [R.sub_eq_add_neg, R.left_distrib, ← R.neg_add, ← h1]
        _ = R.invPow2 1 * b + (-(R.invPow2 1 * a)) := by
            rw [R.add_comm (-(R.invPow2 1 * a)) (-(R.invPow2 1 * b)), R.add_assoc (R.invPow2 1 * b),
                ← R.add_assoc (R.invPow2 1 * b) (-(R.invPow2 1 * b)), R.add_neg_cancel, R.zero_add]
        _ = R.invPow2 1 * (b - a) := by rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    have hba0 : 0 ≤ b - a := by have := R.add_le_add_right hab (-a); rw [R.add_neg_cancel] at this; exact this
    have hhalf_nonneg : 0 ≤ R.invPow2 1 * (b - a) := R.mul_nonneg (R.invPow2_pos 1).1 hba0
    have ha_mid : a ≤ mid := by
      have h1 : 0 ≤ mid - a := by rw [hleft_len]; exact hhalf_nonneg
      have := R.add_le_add_right h1 a
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-a), R.add_neg_cancel, R.add_zero] at this
      exact this
    have hmid_b : mid ≤ b := by
      have h1 : 0 ≤ b - mid := by rw [hright_len]; exact hhalf_nonneg
      have := R.add_le_add_right h1 mid
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-mid), R.add_neg_cancel, R.add_zero] at this
      exact this
    by_cases hL : InfIn a mid
    · exact ⟨a, mid, R.le_refl a, ha_mid, hmid_b, hleft_len, hL⟩
    · refine ⟨mid, b, ha_mid, hmid_b, R.le_refl b, hright_len, fun N => ?_⟩
      have hN0 : ∃ N0 : Nat, ∀ k : Nat, N0 ≤ k → ¬(a ≤ f k ∧ f k ≤ mid) := by
        exact Classical.byContradiction fun hne => hL (fun M =>
          Classical.byContradiction fun hM => hne ⟨M, fun k hk hfk => hM ⟨k, hk, hfk⟩⟩)
      obtain ⟨N0, hN0⟩ := hN0
      obtain ⟨k, hk, hak, hkb⟩ := hinf (max N N0)
      have hnotmid : ¬(f k ≤ mid) := fun hfm => hN0 k (Nat.le_trans (Nat.le_max_right _ _) hk) ⟨hak, hfm⟩
      exact ⟨k, Nat.le_trans (Nat.le_max_left _ _) hk, (R.not_le.mp hnotmid).1, hkb⟩
  -- Build nested sequence of intervals by recursion
  let State := { p : R × R // p.1 ≤ p.2 ∧ InfIn p.1 p.2 }
  let hinit : State := ⟨(-B, B), R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg hB) hB, h0⟩
  let next : State → State := fun s =>
    let ex := hstep s.1.1 s.1.2 s.2.1 s.2.2
    let a' := Classical.choose ex
    let ex2 := Classical.choose_spec ex
    let b' := Classical.choose ex2
    let h := Classical.choose_spec ex2
    ⟨(a', b'), h.2.1, h.2.2.2.2⟩
  let seq : Nat → State := fun n => Nat.rec hinit (fun _ s => next s) n
  have hlen : ∀ n : Nat, (seq n).1.2 - (seq n).1.1 = R.invPow2 n * (B - (-B)) := by
    intro n
    induction n with
    | zero => dsimp only [seq, hinit]; rw [R.invPow2_zero, R.one_mul]; rfl
    | succ n ih =>
      have hspec : (seq (n + 1)).1.2 - (seq (n + 1)).1.1 = R.invPow2 1 * ((seq n).1.2 - (seq n).1.1) := by
        change (next (seq n)).1.2 - (next (seq n)).1.1 = R.invPow2 1 * ((seq n).1.2 - (seq n).1.1)
        dsimp only [next]
        exact (Classical.choose_spec (Classical.choose_spec (hstep (seq n).1.1 (seq n).1.2 (seq n).2.1 (seq n).2.2))).2.2.2.1
      rw [hspec, ih, ← R.mul_assoc, R.invPow2_mul, Nat.add_comm 1 n]
  have hmono_lo : ∀ m n : Nat, m ≤ n → (seq m).1.1 ≤ (seq n).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact R.le_refl _
    | @step k hmk ih =>
      have h1 : (seq k).1.1 ≤ (seq (k + 1)).1.1 := by
        change (seq k).1.1 ≤ (next (seq k)).1.1
        dsimp only [next]
        exact (Classical.choose_spec (Classical.choose_spec (hstep (seq k).1.1 (seq k).1.2 (seq k).2.1 (seq k).2.2))).1
      exact R.le_trans ih h1
  have hmono_hi : ∀ m n : Nat, m ≤ n → (seq n).1.2 ≤ (seq m).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact R.le_refl _
    | @step k hmk ih =>
      have h1 : (seq (k + 1)).1.2 ≤ (seq k).1.2 := by
        change (next (seq k)).1.2 ≤ (seq k).1.2
        dsimp only [next]
        exact (Classical.choose_spec (Classical.choose_spec (hstep (seq k).1.1 (seq k).1.2 (seq k).2.1 (seq k).2.2))).2.2.1
      exact R.le_trans h1 ih
  -- Pick strictly increasing subsequence φ(n) with f(φ(n)) ∈ [seq n.1, seq n.2]
  let pick : Nat → Nat → Nat := fun n bound =>
    Classical.choose ((seq n).2.2 bound)
  let φ : Nat → Nat := fun n => Nat.rec (pick 0 0) (fun k prev => pick (k + 1) (prev + 1)) n
  have hφ_inc : ∀ n : Nat, φ n < φ (n + 1) := fun n => by
    have hge : φ n + 1 ≤ pick (n + 1) (φ n + 1) := (Classical.choose_spec ((seq (n + 1)).2.2 (φ n + 1))).1
    exact Nat.lt_of_succ_le hge
  have hφ_in : ∀ n : Nat, (seq n).1.1 ≤ f (φ n) ∧ f (φ n) ≤ (seq n).1.2 := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec ((seq 0).2.2 0)).2
    | succ k => exact (Classical.choose_spec ((seq (k + 1)).2.2 (φ k + 1))).2
  -- Show fun n => f (φ n) is Cauchy
  have hcauchy : R.IsCauchySeq (fun n => f (φ n)) := by
    obtain ⟨K, hK⟩ := R.exists_pow2_ge (B - (-B))
    intro m
    refine ⟨m + K, fun i j hi hj => ?_⟩
    have hi_in := hφ_in i
    have hj_in := hφ_in j
    have hi_lo : (seq (m + K)).1.1 ≤ f (φ i) := R.le_trans (hmono_lo _ _ hi) hi_in.1
    have hi_hi : f (φ i) ≤ (seq (m + K)).1.2 := R.le_trans hi_in.2 (hmono_hi _ _ hi)
    have hj_lo : (seq (m + K)).1.1 ≤ f (φ j) := R.le_trans (hmono_lo _ _ hj) hj_in.1
    have hj_hi : f (φ j) ≤ (seq (m + K)).1.2 := R.le_trans hj_in.2 (hmono_hi _ _ hj)
    have hdiam : (seq (m + K)).1.2 - (seq (m + K)).1.1 ≤ R.invPow2 m := by
      rw [hlen (m + K)]
      calc R.invPow2 (m + K) * (B - (-B))
          ≤ R.invPow2 (m + K) * R.ofNat (2 ^ K) := R.mul_le_mul_of_nonneg_left (R.invPow2_pos _).1 hK
        _ = (R.invPow2 m * R.invPow2 K) * R.ofNat (2 ^ K) := by rw [R.invPow2_mul]
        _ = R.invPow2 m * (R.ofNat (2 ^ K) * R.invPow2 K) := by rw [R.mul_assoc, R.mul_comm (R.invPow2 K)]
        _ = R.invPow2 m * 1 := by
            congr 1; unfold R.ofNat R.invPow2; rw [← R.ofQ_mul, Q.ofNat_pow2_mul_invPow2]; rfl
        _ = R.invPow2 m := R.mul_one _
    rw [R.abs_le_iff]; constructor
    · have h1 : (seq (m + K)).1.1 - (seq (m + K)).1.2 ≤ f (φ i) - f (φ j) :=
        R.add_le_add hi_lo (R.neg_le_neg hj_hi)
      have h2 : -((seq (m + K)).1.2 - (seq (m + K)).1.1) = (seq (m + K)).1.1 - (seq (m + K)).1.2 := by
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, R.sub_eq_add_neg]
      rw [← h2] at h1
      exact R.le_trans (R.neg_le_neg hdiam) h1
    · exact R.le_trans (R.add_le_add hi_hi (R.neg_le_neg hj_lo)) hdiam
  obtain ⟨L, hL⟩ := R.cauchy_converges hcauchy
  exact ⟨φ, L, hφ_inc, hL⟩

theorem R.tendsto_subseq {f : Nat → R} {L : R} {φ : Nat → Nat}
    (hφ : ∀ n, φ n < φ (n + 1)) (hf : R.Tendsto f L) : R.Tendsto (fun n => f (φ n)) L := by
  have hge : ∀ n, n ≤ φ n := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hφ k))
  intro m; obtain ⟨N, hN⟩ := hf m
  exact ⟨N, fun k hk => hN (φ k) (Nat.le_trans hk (hge k))⟩

/-- Diagonal extraction for a countable family of bounded sequences `x : Nat → Nat → R`. -/
theorem R.diagonal_subseq (x : Nat → Nat → R) (B : R) (hB : 0 ≤ B)
    (hx : ∀ r k, R.abs (x k r) ≤ B) :
    ∃ (ψ : Nat → Nat) (L : Nat → R), (∀ n, ψ n < ψ (n + 1)) ∧
      ∀ r : Nat, R.Tendsto (fun n => x (ψ n) r) (L r) := by
  -- Recursively extract nested strictly increasing subsequences φ_r
  let SubSeq := { φ : Nat → Nat // ∀ n, φ n < φ (n + 1) }
  let step : Nat → SubSeq → SubSeq := fun r s =>
    let ex := R.bolzano_weierstrass (fun n => x (s.1 n) r) B hB (fun n => hx r (s.1 n))
    let τ := Classical.choose ex
    let hτ := (Classical.choose_spec (Classical.choose_spec ex)).1
    ⟨fun n => s.1 (τ n), fun n => by
      have hmono : ∀ a b, a < b → s.1 a < s.1 b := by
        intro a b hab
        induction hab with
        | refl => exact s.2 a
        | @step c _ ih => exact Nat.lt_trans ih (s.2 c)
      exact hmono _ _ (hτ n)⟩
  let idSub : SubSeq := ⟨id, fun n => Nat.lt_succ_self n⟩
  let chain : Nat → SubSeq := fun r => Nat.rec (step 0 idSub) (fun k prev => step (k + 1) prev) r
  -- For each r, chain r converges at coordinate r
  have hconv_r : ∀ r : Nat, ∃ Lr : R, R.Tendsto (fun n => x ((chain r).1 n) r) Lr := by
    intro r
    cases r with
    | zero =>
      let ex := R.bolzano_weierstrass (fun n => x (idSub.1 n) 0) B hB (fun n => hx 0 (idSub.1 n))
      let L0 := Classical.choose (Classical.choose_spec ex)
      exact ⟨L0, (Classical.choose_spec (Classical.choose_spec ex)).2⟩
    | succ k =>
      let prev := chain k
      let ex := R.bolzano_weierstrass (fun n => x (prev.1 n) (k + 1)) B hB (fun n => hx (k + 1) (prev.1 n))
      let Lr := Classical.choose (Classical.choose_spec ex)
      exact ⟨Lr, (Classical.choose_spec (Classical.choose_spec ex)).2⟩
  -- For s >= r, chain s is a subsequence of chain r
  have hsub_step : ∀ r : Nat, ∃ τ : Nat → Nat, (∀ n, τ n < τ (n + 1)) ∧
      ∀ n, (chain (r + 1)).1 n = (chain r).1 (τ n) := by
    intro r
    let prev := chain r
    let ex := R.bolzano_weierstrass (fun n => x (prev.1 n) (r + 1)) B hB (fun n => hx (r + 1) (prev.1 n))
    exact ⟨Classical.choose ex, (Classical.choose_spec (Classical.choose_spec ex)).1, fun _ => rfl⟩
  have hsub : ∀ r s : Nat, r ≤ s → ∃ τ : Nat → Nat, (∀ n, τ n < τ (n + 1)) ∧
      ∀ n, (chain s).1 n = (chain r).1 (τ n) := by
    intro r s hrs
    induction hrs with
    | refl => exact ⟨id, fun n => Nat.lt_succ_self n, fun _ => rfl⟩
    | @step k hrk ih =>
      obtain ⟨τ1, hτ1, eq1⟩ := ih
      obtain ⟨τ2, hτ2, eq2⟩ := hsub_step k
      refine ⟨fun n => τ1 (τ2 n), fun n => ?_, fun n => by rw [eq2, eq1]⟩
      have hmono : ∀ a b, a < b → τ1 a < τ1 b := by
        intro a b hab; induction hab with
        | refl => exact hτ1 a
        | @step c _ ih2 => exact Nat.lt_trans ih2 (hτ1 c)
      exact hmono _ _ (hτ2 n)
  let ψ : Nat → Nat := fun n => (chain n).1 n
  have hψ_inc : ∀ n : Nat, ψ n < ψ (n + 1) := fun n => by
    obtain ⟨τ, hτ, heq⟩ := hsub_step n
    have hge : ∀ k, k ≤ τ k := by
      intro k; induction k with
      | zero => exact Nat.zero_le _
      | succ j ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hτ j))
    have hlt : n < τ (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hge (n + 1))
    have hmono : ∀ a b, a < b → (chain n).1 a < (chain n).1 b := by
      intro a b hab; induction hab with
      | refl => exact (chain n).2 a
      | @step c _ ih => exact Nat.lt_trans ih ((chain n).2 c)
    change (chain n).1 n < (chain (n + 1)).1 (n + 1)
    rw [heq]
    exact hmono _ _ hlt
  let L : Nat → R := fun r => Classical.choose (hconv_r r)
  refine ⟨ψ, L, hψ_inc, fun r m => ?_⟩
  have hLr : R.Tendsto (fun n => x ((chain r).1 n) r) (L r) := Classical.choose_spec (hconv_r r)
  obtain ⟨N, hN⟩ := hLr m
  refine ⟨max N r, fun k hk => ?_⟩
  obtain ⟨τ, hτ, heq⟩ := hsub r k (Nat.le_trans (Nat.le_max_right _ _) hk)
  have hge : ∀ j, j ≤ τ j := by
    intro j; induction j with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hτ i))
  change R.abs (x ((chain k).1 k) r - L r) ≤ R.invPow2 m
  rw [heq]
  exact hN (τ k) (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hk) (hge k))

/-! ## Section 3: Finite/Infinite Sums on `Z`, Boundary Flux, and Injectivity Theorem (Theorem I1) -/

def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, R.add_zero]

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, R.add_zero]
  | succ k ih =>
    simp only [finSum, ih]
    rw [R.add_assoc, ← R.add_assoc (finSum k g) (f k), R.add_comm (finSum k g) (f k),
        R.add_assoc (f k), ← R.add_assoc]

theorem finSum_neg (n : Nat) (f : Nat → R) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp only [finSum, R.neg_zero]
  | succ k ih => simp only [finSum, ih, R.neg_add]

theorem finSum_sub (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  simp only [R.sub_eq_add_neg, finSum_add, finSum_neg]

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, R.mul_zero]
  | succ k ih => simp only [finSum, ih, R.left_distrib]

theorem finSum_mul_right (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, R.zero_mul]
  | succ k ih => simp only [finSum, ih, R.right_distrib]

theorem finSum_le {n : Nat} {f g : Nat → R} (h : ∀ i < n, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact R.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem finSum_nonneg {n : Nat} {f : Nat → R} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ finSum n f := by
  rw [← finSum_zero n]; exact finSum_le h

theorem finSum_abs_le (n : Nat) (f : Nat → R) :
    R.abs (finSum n f) ≤ finSum n (fun i => R.abs (f i)) := by
  induction n with
  | zero => simp only [finSum, R.abs_zero]; exact R.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add ih (R.le_refl _))

theorem finSum_swap (m n : Nat) (f : Nat → Nat → R) :
    finSum m (fun i => finSum n (fun j => f i j)) = finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ k ih => simp only [finSum, ih, finSum_add]

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i < n, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_mono_prefix {m n : Nat} (hmn : m ≤ n) {f : Nat → R} (hf : ∀ i, 0 ≤ f i) :
    finSum m f ≤ finSum n f := by
  induction hmn with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    simp only [finSum]
    exact R.le_trans ih (by have := R.add_le_add_right (hf k) (finSum k f); rw [R.zero_add, R.add_comm] at this; exact this)

/-- Symmetric partial sum `∑_{k = -N}^{N} f k`. -/
def symSum : Nat → (Int → R) → R
  | 0, f => f 0
  | N + 1, f => symSum N f + (f (-(N + 1 : Int)) + f (N + 1 : Int))

/-- Outer annulus sum `∑_{N < |k| ≤ M} f k`. -/
def outerSum (N M : Nat) (f : Int → R) : R :=
  symSum M f - symSum N f

theorem symSum_zero (N : Nat) : symSum N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [symSum, ih, R.add_zero]

theorem symSum_add (N : Nat) (f g : Int → R) :
    symSum N (fun k => f k + g k) = symSum N f + symSum N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [symSum, ih]
    have h4 : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
      rw [R.add_assoc, ← R.add_assoc b c, R.add_comm b c, R.add_assoc c b, ← R.add_assoc]
    rw [h4 (f (-(k + 1 : Int))), h4 (symSum k f)]

theorem symSum_neg (N : Nat) (f : Int → R) :
    symSum N (fun k => -f k) = -symSum N f := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [symSum, ih, R.neg_add]

theorem symSum_sub (N : Nat) (f g : Int → R) :
    symSum N (fun k => f k - g k) = symSum N f - symSum N g := by
  simp only [R.sub_eq_add_neg, symSum_add, symSum_neg]

theorem symSum_mul_left (N : Nat) (c : R) (f : Int → R) :
    symSum N (fun k => c * f k) = c * symSum N f := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [symSum, ih, R.left_distrib]

theorem symSum_mul_right (N : Nat) (c : R) (f : Int → R) :
    symSum N (fun k => f k * c) = symSum N f * c := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [symSum, ih, R.right_distrib]

theorem symSum_le {N : Nat} {f g : Int → R} (h : ∀ k : Int, k.natAbs ≤ N → f k ≤ g k) :
    symSum N f ≤ symSum N g := by
  induction N with
  | zero => exact h 0 (by omega)
  | succ k ih =>
    simp only [symSum]
    exact R.add_le_add (ih (fun j hj => h j (by omega)))
      (R.add_le_add (h (-(k + 1 : Int)) (by omega)) (h (k + 1 : Int) (by omega)))

theorem symSum_nonneg {N : Nat} {f : Int → R} (h : ∀ k : Int, k.natAbs ≤ N → 0 ≤ f k) :
    0 ≤ symSum N f := by
  rw [← symSum_zero N]; exact symSum_le h

theorem symSum_abs_le (N : Nat) (f : Int → R) :
    R.abs (symSum N f) ≤ symSum N (fun k => R.abs (f k)) := by
  induction N with
  | zero => exact R.le_refl _
  | succ k ih =>
    simp only [symSum]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add ih (R.abs_add_le _ _))

theorem symSum_swap (M N : Nat) (f : Int → Int → R) :
    symSum M (fun j => symSum N (fun k => f j k)) = symSum N (fun k => symSum M (fun j => f j k)) := by
  induction M with
  | zero => rfl
  | succ m ih => simp only [symSum, ih, symSum_add]

theorem symSum_mono {N M : Nat} (hNM : N ≤ M) {f : Int → R} (hf : ∀ k, 0 ≤ f k) :
    symSum N f ≤ symSum M f := by
  induction hNM with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    simp only [symSum]
    have hnonneg : 0 ≤ f (-(k + 1 : Int)) + f (k + 1 : Int) :=
      R.le_trans (by rw [R.add_zero]; exact R.le_refl 0) (R.add_le_add (hf _) (hf _))
    exact R.le_trans ih (by have := R.add_le_add_right hnonneg (symSum k f); rw [R.zero_add, R.add_comm] at this; exact this)

theorem symSum_sub_eq_outer (N M : Nat) (f : Int → R) :
    symSum M f - symSum N f = outerSum N M f := rfl

theorem outerSum_nonneg {N M : Nat} (hNM : N ≤ M) {f : Int → R} (hf : ∀ k, 0 ≤ f k) :
    0 ≤ outerSum N M f := by
  unfold outerSum
  have := R.add_le_add_right (symSum_mono hNM hf) (-symSum N f)
  rw [R.add_neg_cancel] at this; exact this

theorem outerSum_le {N M : Nat} (hNM : N ≤ M) {f g : Int → R}
    (h : ∀ k : Int, N < k.natAbs → k.natAbs ≤ M → f k ≤ g k) :
    outerSum N M f ≤ outerSum N M g := by
  unfold outerSum
  induction hNM with
  | refl => rw [R.sub_eq_add_neg, R.add_neg_cancel, R.sub_eq_add_neg, R.add_neg_cancel]; exact R.le_refl 0
  | @step k hNk ih =>
    have h1 := ih (fun j hj1 hj2 => h j hj1 (Nat.le_succ_of_le hj2))
    have hNk' : N ≤ k := hNk
    have h2 : f (-(k + 1 : Int)) + f (k + 1 : Int) ≤ g (-(k + 1 : Int)) + g (k + 1 : Int) :=
      R.add_le_add (h (-(k + 1 : Int)) (by have : (-(k + 1 : Int)).natAbs = k + 1 := by omega
                                           rw [this]; omega)
                                       (by have : (-(k + 1 : Int)).natAbs = k + 1 := by omega
                                           rw [this]; exact Nat.le_refl _))
                   (h (k + 1 : Int) (by have : ((k + 1 : Int)).natAbs = k + 1 := by omega
                                        rw [this]; omega)
                                    (by have : ((k + 1 : Int)).natAbs = k + 1 := by omega
                                        rw [this]; exact Nat.le_refl _))
    simp only [symSum]
    have eq1 : ∀ a b c : R, (a + b) - c = (a - c) + b := fun a b c => by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm b (-c), ← R.add_assoc]
    rw [eq1, eq1]
    exact R.add_le_add h1 h2

theorem outerSum_abs_le {N M : Nat} (hNM : N ≤ M) (f : Int → R) :
    R.abs (outerSum N M f) ≤ outerSum N M (fun k => R.abs (f k)) := by
  unfold outerSum
  induction hNM with
  | refl =>
    rw [R.sub_eq_add_neg, R.add_neg_cancel, R.sub_eq_add_neg, R.add_neg_cancel, R.abs_zero]
    exact R.le_refl 0
  | @step k hNk ih =>
    simp only [symSum]
    have eq1 : ∀ a b c : R, (a + b) - c = (a - c) + b := fun a b c => by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm b (-c), ← R.add_assoc]
    rw [eq1, eq1]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add ih (R.abs_add_le _ _))

theorem outerSum_mul_left (N M : Nat) (c : R) (f : Int → R) :
    outerSum N M (fun k => c * f k) = c * outerSum N M f := by
  unfold outerSum
  rw [symSum_mul_left, symSum_mul_left, R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]

theorem outerSum_add (N M : Nat) (f g : Int → R) :
    outerSum N M (fun k => f k + g k) = outerSum N M f + outerSum N M g := by
  unfold outerSum
  rw [symSum_add, symSum_add, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
  rw [R.add_assoc, ← R.add_assoc (symSum M g) (-symSum N f), R.add_comm (symSum M g) (-symSum N f),
      R.add_assoc (-symSum N f), ← R.add_assoc]

/-! ### Infinite Sums on `Z`, Absolute Summability, and Fubini's Theorem -/

def HasSumZ (f : Int → R) (S : R) : Prop :=
  R.Tendsto (fun N => symSum N f) S

def AbsSummableZ (f : Int → R) (B : R) : Prop :=
  ∀ N : Nat, symSum N (fun k => R.abs (f k)) ≤ B

theorem monotone_bounded_cauchy (s : Nat → R) (B : R)
    (hmono : ∀ m n, m ≤ n → s m ≤ s n) (hB : ∀ n, s n ≤ B) : R.IsCauchySeq s := by
  intro n
  exact Classical.byContradiction fun hnot => by
    -- If not Cauchy at tolerance 2^-n, we can inductively build k_0 < k_1 < ... with s(k_{r+1}) - s(k_r) > 2^-n
    have hstep : ∀ N : Nat, ∃ j : Nat, N < j ∧ R.invPow2 n < s j - s N := by
      intro N
      exact Classical.byContradiction fun hno => hnot ⟨N, fun i j hi hj => by
        have h1 : ∀ m, N ≤ m → s m - s N ≤ R.invPow2 n := fun m hm => by
          by_cases heq : m = N
          · rw [heq, R.sub_eq_add_neg, R.add_neg_cancel]; exact (R.invPow2_pos n).1
          · have hlt : N < m := Nat.lt_of_le_of_ne hm (Ne.symm heq)
            exact Classical.byContradiction fun hgt => hno ⟨m, hlt, R.not_le.mp hgt⟩
        have hsi := h1 i hi
        have hsj := h1 j hj
        have hsi0 : 0 ≤ s i - s N := by
          have := R.add_le_add_right (hmono N i hi) (-s N); rw [R.add_neg_cancel] at this; exact this
        have hsj0 : 0 ≤ s j - s N := by
          have := R.add_le_add_right (hmono N j hj) (-s N); rw [R.add_neg_cancel] at this; exact this
        have eq_ij : s i - s j = (s i - s N) - (s j - s N) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
              R.neg_add, R.neg_neg, R.add_assoc (s i), ← R.add_assoc (-s N) (-s j),
              R.add_comm (-s N) (-s j), R.add_assoc (-s j), R.add_comm (-s N), R.add_neg_cancel, R.add_zero]
        rw [eq_ij, R.abs_le_iff]; constructor
        · have hneg := R.neg_le_neg hsj
          have := R.add_le_add hsi0 hneg; rw [R.zero_add] at this; exact this
        · have hneg : -(s j - s N) ≤ 0 := by rw [← R.neg_zero]; exact R.neg_le_neg hsj0
          have := R.add_le_add hsi hneg; rw [R.add_zero] at this; exact this⟩
    let idx : Nat → Nat := fun r => Nat.rec 0 (fun _ prev => Classical.choose (hstep prev)) r
    have hgrow : ∀ r : Nat, s 0 + R.ofNat r * R.invPow2 n ≤ s (idx r) := by
      intro r
      induction r with
      | zero =>
        change s 0 + R.ofNat 0 * R.invPow2 n ≤ s 0
        rw [show R.ofNat 0 = 0 from rfl, R.zero_mul, R.add_zero]; exact R.le_refl _
      | succ k ih =>
        have hspec := (Classical.choose_spec (hstep (idx k))).2.1
        have hstep_le : s (idx k) + R.invPow2 n ≤ s (idx (k + 1)) := by
          have := R.add_le_add_right hspec (s (idx k))
          have eq1 : (s (idx (k + 1)) - s (idx k)) + s (idx k) = s (idx (k + 1)) := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-s (idx k)), R.add_neg_cancel, R.add_zero]
          rw [eq1, R.add_comm (R.invPow2 n)] at this; exact this
        have hsucc : R.ofNat (k + 1) = R.ofNat k + 1 := by
          unfold R.ofNat; rw [Q.ofNat_add, R.ofQ_add]; rfl
        rw [hsucc, R.right_distrib, R.one_mul, ← R.add_assoc]
        exact R.le_trans (R.add_le_add_right ih _) hstep_le
    -- Pick r large enough so s 0 + r * 2^-n > B
    obtain ⟨K, hK⟩ := R.exists_pow2_ge (B - s 0 + 1)
    let r := 2 ^ (K + n)
    have hbig := hgrow r
    have hr_val : R.ofNat r * R.invPow2 n = R.ofNat (2 ^ K) := by
      unfold R.ofNat R.invPow2; rw [← R.ofQ_mul]
      apply congrArg R.ofQ
      have h1 : Q.ofNat (2 ^ (K + n)) = Q.ofNat (2 ^ K) * Q.ofNat (2 ^ n) := by
        rw [Nat.pow_add, Q.ofNat_mul]
      rw [h1, Q.mul_assoc, Q.ofNat_pow2_mul_invPow2, Q.mul_one]
    rw [hr_val] at hbig
    have hleB : s (idx r) ≤ B := hB (idx r)
    have hcontra : B + 1 ≤ B := by
      have h1 : s 0 + (B - s 0 + 1) ≤ B := R.le_trans (R.add_le_add (R.le_refl _) hK) (R.le_trans hbig hleB)
      have eq1 : s 0 + (B - s 0 + 1) = B + 1 := by
        rw [R.sub_eq_add_neg, R.add_comm (B + (-s 0)) 1, ← R.add_assoc, R.add_comm (s 0) 1,
            R.add_assoc 1 (s 0), R.add_comm B (-s 0), ← R.add_assoc (s 0) (-s 0), R.add_neg_cancel,
            R.zero_add, R.add_comm]
      rw [eq1] at h1; exact h1
    have h10 : (1 : R) ≤ 0 := by
      have := R.add_le_add_right hcontra (-B)
      rw [R.add_comm B 1, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
      exact this
    exact (R.not_le.mpr R.zero_lt_one) h10

theorem absSummableZ_hasSum {f : Int → R} {B : R} (hf : AbsSummableZ f B) :
    ∃ S : R, HasSumZ f S := by
  have hc_abs : R.IsCauchySeq (fun N => symSum N (fun k => R.abs (f k))) :=
    monotone_bounded_cauchy _ B (fun m n hmn => symSum_mono hmn (fun k => R.abs_nonneg _)) hf
  have hc : R.IsCauchySeq (fun N => symSum N f) := fun n => by
    obtain ⟨N, hN⟩ := hc_abs n
    refine ⟨N, fun i j hi hj => ?_⟩
    cases Nat.le_total i j with
    | inl hij =>
      have h1 : R.abs (symSum i f - symSum j f) = R.abs (outerSum i j f) := by
        rw [R.abs_sub_comm]; rfl
      rw [h1]
      have h2 := outerSum_abs_le hij f
      have h3 : outerSum i j (fun k => R.abs (f k)) ≤ R.invPow2 n := by
        have := (R.abs_le_iff.mp (hN j i hj hi)).2
        exact this
      exact R.le_trans h2 h3
    | inr hji =>
      have h1 : R.abs (symSum i f - symSum j f) = R.abs (outerSum j i f) := rfl
      rw [h1]
      have h2 := outerSum_abs_le hji f
      have h3 : outerSum j i (fun k => R.abs (f k)) ≤ R.invPow2 n := by
        have := (R.abs_le_iff.mp (hN i j hi hj)).2
        exact this
      exact R.le_trans h2 h3
  exact R.cauchy_converges hc

theorem hasSumZ_add {f g : Int → R} {Sf Sg : R} (hf : HasSumZ f Sf) (hg : HasSumZ g Sg) :
    HasSumZ (fun k => f k + g k) (Sf + Sg) := fun n => by
  obtain ⟨N1, hN1⟩ := hf (n + 1)
  obtain ⟨N2, hN2⟩ := hg (n + 1)
  refine ⟨max N1 N2, fun k hk => ?_⟩
  dsimp only
  rw [symSum_add]
  have eq : (symSum k f + symSum k g) - (Sf + Sg) = (symSum k f - Sf) + (symSum k g - Sg) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
        R.add_assoc, ← R.add_assoc (symSum k g), R.add_comm (symSum k g) (-Sf), R.add_assoc (-Sf), ← R.add_assoc]
  rw [eq]
  calc R.abs ((symSum k f - Sf) + (symSum k g - Sg))
      ≤ R.abs (symSum k f - Sf) + R.abs (symSum k g - Sg) := R.abs_add_le _ _
    _ ≤ R.invPow2 (n + 1) + R.invPow2 (n + 1) :=
        R.add_le_add (hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)) (hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk))
    _ = R.invPow2 n := R.invPow2_succ_add n

theorem hasSumZ_mul_left {f : Int → R} {S : R} (c : R) (hf : HasSumZ f S) :
    HasSumZ (fun k => c * f k) (c * S) := fun n => by
  obtain ⟨K, hK⟩ := R.exists_pow2_ge (R.abs c)
  obtain ⟨N, hN⟩ := hf (n + K)
  refine ⟨N, fun k hk => ?_⟩
  dsimp only
  rw [symSum_mul_left]
  have eq : c * symSum k f - c * S = c * (symSum k f - S) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
  rw [eq, R.abs_mul]
  calc R.abs c * R.abs (symSum k f - S)
      ≤ R.ofNat (2 ^ K) * R.invPow2 (n + K) :=
        R.le_trans (R.mul_le_mul_of_nonneg_right (R.abs_nonneg _) hK)
                   (R.mul_le_mul_of_nonneg_left (R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat (Nat.zero_le _))) (hN k hk))
    _ = R.ofNat (2 ^ K) * (R.invPow2 n * R.invPow2 K) := by rw [R.invPow2_mul]
    _ = (R.ofNat (2 ^ K) * R.invPow2 K) * R.invPow2 n := by rw [R.mul_comm (R.invPow2 n), ← R.mul_assoc]
    _ = 1 * R.invPow2 n := by
        congr 1; unfold R.ofNat R.invPow2; rw [← R.ofQ_mul, Q.ofNat_pow2_mul_invPow2]; rfl
    _ = R.invPow2 n := R.one_mul _

theorem hasSumZ_symSum_interchange (N : Nat) (g : Int → Int → R) (S : Int → R)
    (h : ∀ k : Int, k.natAbs ≤ N → HasSumZ (fun j => g j k) (S k)) :
    HasSumZ (fun j => symSum N (fun k => g j k)) (symSum N S) := by
  induction N with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h (-(m + 1 : Int)) (by omega)
    have h3 := h (m + 1 : Int) (by omega)
    exact hasSumZ_add h1 (hasSumZ_add h2 h3)

/-! ### Bounded Sequences, Infinite Matrix Action, and Boundary Flux -/

def IsBoundedZ (x : Int → R) (M : R) : Prop :=
  ∀ k : Int, R.abs (x k) ≤ M

def MatApplyZ (A : Int → Int → R) (x : Int → R) (u : Int → R) : Prop :=
  ∀ j : Int, HasSumZ (fun k => A j k * x k) (u j)

def MatTranspose (A : Int → Int → R) : Int → Int → R :=
  fun k j => A j k

/-- Uniform boundary flux condition: for every `N ≤ M`, the finite cross-boundary sum is `≤ F`. -/
def HasFiniteBoundaryFlux (A : Int → Int → R) (F : R) : Prop :=
  ∀ N M : Nat, N ≤ M →
    symSum N (fun j => outerSum N M (fun k => R.abs (A j k))) +
    outerSum N M (fun j => symSum N (fun k => R.abs (A j k))) ≤ F

/-- Theorem I1 (Boundary-Flux Dual Surjectivity Injectivity Theorem):
    If `A` has bounded rows and columns, finite boundary flux `F`, and `A^T` is surjective
    onto `{-1, 0, 1}^Z` (in particular, onto `l^infty(Z)`), then `A` is injective on `l^infty(Z)`. -/
theorem boundary_flux_injective (A : Int → Int → R) (Cc F : R)
    (hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cc)
    (hFlux : HasFiniteBoundaryFlux A F)
    (hDualSurj : ∀ v : Int → R, IsBoundedZ v 1 →
      ∃ y : Int → R, ∃ My : R, 0 ≤ My ∧ IsBoundedZ y My ∧ MatApplyZ (MatTranspose A) y v) :
    ∀ z : Int → R, ∀ Mz : R, 0 ≤ Mz → IsBoundedZ z Mz →
      MatApplyZ A z (fun _ => 0) → ∀ k : Int, z k = 0 := by
  intro z Mz hMz hz hAz
  -- Define sign sequence v_k = sgn(z_k) in {-1, 0, 1}
  let v : Int → R := open Classical in fun k => if (0 : R) ≤ z k then 1 else -1
  have hv_bdd : IsBoundedZ v 1 := fun k => by
    dsimp only [v]; split
    · rw [R.abs_le_iff]; exact ⟨R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg R.zero_lt_one.1) R.zero_lt_one.1, R.le_refl 1⟩
    · rw [R.abs_neg, R.abs_le_iff]; exact ⟨R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg R.zero_lt_one.1) R.zero_lt_one.1, R.le_refl 1⟩
  have hv_mul : ∀ k : Int, z k * v k = R.abs (z k) := fun k => by
    dsimp only [v]; unfold R.abs; split
    · exact R.mul_one _
    · rw [R.mul_neg, R.mul_one]
  obtain ⟨y, My, hMy, hy, hATy⟩ := hDualSurj v hv_bdd
  -- Step 1: For every N, ∑_{|k| ≤ N} |z_k| ≤ F * My * Mz (so z ∈ l^1(Z))
  have hl1 : AbsSummableZ z (F * (My * Mz)) := by
    intro N
    -- ∑_{|k| ≤ N} |z_k| = ∑_{|k| ≤ N} z_k * (A^T y)_k = lim_{M → ∞} ∑_{|j| ≤ M} y_j * (∑_{|k| ≤ N} A j k * z k)
    have hsum_lim : HasSumZ (fun j => symSum N (fun k => z k * (A j k * y j)))
        (symSum N (fun k => z k * v k)) :=
      hasSumZ_symSum_interchange N (fun j k => z k * (A j k * y j)) (fun k => z k * v k)
        (fun k _ => hasSumZ_mul_left (z k) (hATy k))
    have hlhs_eq : symSum N (fun k => z k * v k) = symSum N (fun k => R.abs (z k)) := by
      have h0 : symSum N (fun k => z k * v k - R.abs (z k)) = 0 := by
        have : (fun k => z k * v k - R.abs (z k)) = (fun _ => 0) :=
          funext fun k => by rw [hv_mul k, R.sub_eq_add_neg, R.add_neg_cancel]
        rw [this, symSum_zero]
      rw [symSum_sub] at h0
      calc symSum N (fun k => z k * v k)
          = (symSum N (fun k => z k * v k) - symSum N (fun k => R.abs (z k))) + symSum N (fun k => R.abs (z k)) := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-symSum N _), R.add_neg_cancel, R.add_zero]
        _ = 0 + symSum N (fun k => R.abs (z k)) := by rw [h0]
        _ = symSum N (fun k => R.abs (z k)) := R.zero_add _
    rw [hlhs_eq] at hsum_lim
    -- For every M ≥ N, bound the partial sum S_M := symSum M (fun j => symSum N (fun k => z k * (A j k * y j)))
    -- Split M into |j| ≤ N and N < |j| ≤ M:
    -- For |j| ≤ N, ∑_{|k| ≤ N} A j k z k = -lim_{K→∞} outerSum N K (A j · * z)
    -- So for fixed N, let ε > 0: pick M ≥ N large enough so |S_M - symSum N |z|| ≤ ε AND
    -- for each |j| ≤ N, |symSum M (A j · * z)| ≤ ε / (2N + 1) ... wait:
    -- Even simpler! For each fixed M ≥ N, look at the double sum over |j| ≤ N and |k| ≤ M!
    -- Since lim_{M → ∞} symSum M (fun k => A j k * z k) = 0 for every |j| ≤ N,
    -- lim_{M → ∞} symSum N (fun j => y j * symSum M (fun k => A j k * z k)) = 0!
    have hinner_zero : HasSumZ (fun k => symSum N (fun j => y j * (A j k * z k))) 0 := by
      have h0 := hasSumZ_symSum_interchange N (fun k j => y j * (A j k * z k)) (fun _ => 0)
        (fun j _ => by
          have := hasSumZ_mul_left (y j) (hAz j)
          rw [R.mul_zero] at this; exact this)
      rw [symSum_zero] at h0; exact h0
    -- Now for EVERY M ≥ N, compute S_M - T_M where T_M := symSum N (fun j => y j * symSum M (fun k => A j k * z k))!
    -- S_M = ∑_{|j| ≤ M} ∑_{|k| ≤ N} y_j A_{j,k} z_k = ∑_{|j| ≤ N} ∑_{|k| ≤ N} + ∑_{N < |j| ≤ M} ∑_{|k| ≤ N}
    -- T_M = ∑_{|j| ≤ N} ∑_{|k| ≤ M} y_j A_{j,k} z_k = ∑_{|j| ≤ N} ∑_{|k| ≤ N} + ∑_{|j| ≤ N} ∑_{N < |k| ≤ M}
    -- THEREFORE: S_M - T_M = ∑_{N < |j| ≤ M} ∑_{|k| ≤ N} y_j A_{j,k} z_k - ∑_{|j| ≤ N} ∑_{N < |k| ≤ M} y_j A_{j,k} z_k!!
    -- AND |S_M - T_M| ≤ (My * Mz) * Φ(A; N, M) ≤ (My * Mz) * F = F * (My * Mz)!!
    -- Taking M → ∞: S_M → ∑_{|k| ≤ N} |z_k| and T_M → 0, so S_M - T_M → ∑_{|k| ≤ N} |z_k| ≤ F * (My * Mz)!!
    have hdiff_lim : R.Tendsto
        (fun M => symSum M (fun j => symSum N (fun k => z k * (A j k * y j))) -
                  symSum M (fun k => symSum N (fun j => y j * (A j k * z k))))
        (symSum N (fun k => R.abs (z k))) := by
      have hneg : HasSumZ (fun k => -symSum N (fun j => y j * (A j k * z k))) 0 := by
        intro m; obtain ⟨K, hK⟩ := hinner_zero m
        refine ⟨K, fun k hk => ?_⟩
        dsimp only
        rw [symSum_neg, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_neg]
        have := hK k hk; dsimp only at this; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero] at this; exact this
      have hadd := hasSumZ_add hsum_lim hneg
      rw [R.add_zero] at hadd
      intro m; obtain ⟨K, hK⟩ := hadd m
      refine ⟨K, fun M hM => ?_⟩
      have := hK M hM
      dsimp only at this ⊢
      rw [symSum_add, symSum_neg, ← R.sub_eq_add_neg] at this
      exact this
    apply R.tendsto_le (f := fun M =>
      symSum (M + N) (fun j => symSum N (fun k => z k * (A j k * y j))) -
      symSum (M + N) (fun k => symSum N (fun j => y j * (A j k * z k))))
    · intro m; obtain ⟨K, hK⟩ := hdiff_lim m
      exact ⟨K, fun M hM => hK (M + N) (Nat.le_trans hM (Nat.le_add_right M N))⟩
    · intro M
      let M' := M + N
      have hNM : N ≤ M' := Nat.le_add_left N M
      have hcomm_term : ∀ j k : Int, z k * (A j k * y j) = y j * (A j k * z k) := fun j k => by
        rw [R.mul_comm (A j k) (y j), ← R.mul_assoc, R.mul_comm (z k) (y j), R.mul_assoc, R.mul_comm (z k) (A j k)]
      have hSM_eq : symSum M' (fun j => symSum N (fun k => z k * (A j k * y j))) =
          symSum N (fun j => symSum N (fun k => y j * (A j k * z k))) +
          outerSum N M' (fun j => symSum N (fun k => y j * (A j k * z k))) := by
        have h1 : (fun j => symSum N (fun k => z k * (A j k * y j))) =
                  (fun j => symSum N (fun k => y j * (A j k * z k))) :=
          funext fun j => by congr 1; exact funext fun k => hcomm_term j k
        rw [h1]; unfold outerSum
        rw [R.sub_eq_add_neg, R.add_comm (symSum M' _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hTM_eq : symSum M' (fun k => symSum N (fun j => y j * (A j k * z k))) =
          symSum N (fun j => symSum N (fun k => y j * (A j k * z k))) +
          symSum N (fun j => outerSum N M' (fun k => y j * (A j k * z k))) := by
        rw [symSum_swap M' N]
        have h2 : (fun j => symSum M' (fun k => y j * (A j k * z k))) =
                  (fun j => symSum N (fun k => y j * (A j k * z k)) +
                            outerSum N M' (fun k => y j * (A j k * z k))) :=
          funext fun j => by
            unfold outerSum
            rw [R.sub_eq_add_neg, R.add_comm (symSum M' _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rw [h2, symSum_add]
      rw [hSM_eq, hTM_eq]
      have hcancel : ∀ a b c : R, (a + b) - (a + c) = b - c := fun a b c => by
        rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc, ← R.add_assoc b (-a), R.add_comm b (-a),
            R.add_assoc (-a) b, ← R.add_assoc a (-a), R.add_neg_cancel, R.zero_add, R.sub_eq_add_neg]
      rw [hcancel]
      have hterm_le : ∀ j k : Int, R.abs (y j * (A j k * z k)) ≤ (My * Mz) * R.abs (A j k) := fun j k => by
        rw [R.abs_mul, R.abs_mul]
        have h1 : R.abs (y j) * (R.abs (A j k) * R.abs (z k)) = (R.abs (y j) * R.abs (z k)) * R.abs (A j k) := by
          rw [R.mul_comm (R.abs (A j k)), ← R.mul_assoc]
        rw [h1]
        have h2 : R.abs (y j) * R.abs (z k) ≤ My * Mz :=
          R.le_trans (R.mul_le_mul_of_nonneg_right (R.abs_nonneg _) (hy j))
                     (R.mul_le_mul_of_nonneg_left hMy (hz k))
        exact R.mul_le_mul_of_nonneg_right (R.abs_nonneg _) h2
      have hb1 : R.abs (outerSum N M' (fun j => symSum N (fun k => y j * (A j k * z k)))) ≤
          (My * Mz) * outerSum N M' (fun j => symSum N (fun k => R.abs (A j k))) := by
        calc R.abs (outerSum N M' (fun j => symSum N (fun k => y j * (A j k * z k))))
            ≤ outerSum N M' (fun j => R.abs (symSum N (fun k => y j * (A j k * z k)))) :=
              outerSum_abs_le hNM _
          _ ≤ outerSum N M' (fun j => symSum N (fun k => (My * Mz) * R.abs (A j k))) :=
              outerSum_le hNM (fun j _ _ =>
                R.le_trans (symSum_abs_le N _) (symSum_le (fun k _ => hterm_le j k)))
          _ = (My * Mz) * outerSum N M' (fun j => symSum N (fun k => R.abs (A j k))) := by
              have : (fun j => symSum N (fun k => (My * Mz) * R.abs (A j k))) =
                     (fun j => (My * Mz) * symSum N (fun k => R.abs (A j k))) :=
                funext fun j => symSum_mul_left N _ _
              rw [this, outerSum_mul_left]
      have hb2 : R.abs (symSum N (fun j => outerSum N M' (fun k => y j * (A j k * z k)))) ≤
          (My * Mz) * symSum N (fun j => outerSum N M' (fun k => R.abs (A j k))) := by
        calc R.abs (symSum N (fun j => outerSum N M' (fun k => y j * (A j k * z k))))
            ≤ symSum N (fun j => R.abs (outerSum N M' (fun k => y j * (A j k * z k)))) :=
              symSum_abs_le N _
          _ ≤ symSum N (fun j => outerSum N M' (fun k => (My * Mz) * R.abs (A j k))) :=
              symSum_le (fun j _ =>
                R.le_trans (outerSum_abs_le hNM _) (outerSum_le hNM (fun k _ _ => hterm_le j k)))
          _ = (My * Mz) * symSum N (fun j => outerSum N M' (fun k => R.abs (A j k))) := by
              have : (fun j => outerSum N M' (fun k => (My * Mz) * R.abs (A j k))) =
                     (fun j => (My * Mz) * outerSum N M' (fun k => R.abs (A j k))) :=
                funext fun j => outerSum_mul_left N M' _ _
              rw [this, symSum_mul_left]
      calc outerSum N M' (fun j => symSum N (fun k => y j * (A j k * z k))) -
             symSum N (fun j => outerSum N M' (fun k => y j * (A j k * z k)))
          ≤ R.abs (outerSum N M' (fun j => symSum N (fun k => y j * (A j k * z k))) -
                   symSum N (fun j => outerSum N M' (fun k => y j * (A j k * z k)))) := R.le_abs_self _
        _ ≤ R.abs (outerSum N M' (fun j => symSum N (fun k => y j * (A j k * z k)))) +
            R.abs (symSum N (fun j => outerSum N M' (fun k => y j * (A j k * z k)))) := by
            rw [R.sub_eq_add_neg]; exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.le_refl _)
        _ ≤ (My * Mz) * outerSum N M' (fun j => symSum N (fun k => R.abs (A j k))) +
            (My * Mz) * symSum N (fun j => outerSum N M' (fun k => R.abs (A j k))) :=
            R.add_le_add hb1 hb2
        _ = (My * Mz) * (symSum N (fun j => outerSum N M' (fun k => R.abs (A j k))) +
                         outerSum N M' (fun j => symSum N (fun k => R.abs (A j k)))) := by
            rw [← R.left_distrib, R.add_comm]
        _ ≤ (My * Mz) * F := R.mul_le_mul_of_nonneg_left (R.mul_nonneg hMy hMz) (hFlux N M' hNM)
        _ = F * (My * Mz) := R.mul_comm _ _
  -- Step 2: Now z ∈ l^1(Z)! Use Fubini: ∑_k |z_k| = ∑_k z_k (A^T y)_k = ∑_j y_j (A z)_j = 0!
  -- Specifically, show ∑_{|k| ≤ N} |z_k| ≤ 0 for every N (by sending outer truncation L → ∞).
  have hzero_sum : ∀ N : Nat, symSum N (fun k => R.abs (z k)) ≤ 0 := by
    intro N
    apply R.le_of_forall_add_invPow2; intro m
    rw [R.zero_add]
    -- Since z ∈ l^1(Z), its tail outerSum P Q |z| → 0!
    have hc_z : R.IsCauchySeq (fun P => symSum P (fun k => R.abs (z k))) :=
      monotone_bounded_cauchy _ (F * (My * Mz)) (fun a b hab => symSum_mono hab (fun _ => R.abs_nonneg _)) hl1
    -- Pick P ≥ N so that ∀ Q ≥ P, outerSum P Q |z| ≤ 2^-(m+1) / (Cc * My + 1)
    have hCc0 : 0 ≤ Cc := R.le_trans (symSum_nonneg (fun _ _ => R.abs_nonneg _)) (hCol 0 0)
    obtain ⟨K, hK⟩ := R.exists_pow2_ge (Cc * My + 1)
    obtain ⟨P0, hP0⟩ := hc_z (m + 1 + K)
    let P := max N P0
    have htail_z : ∀ Qidx : Nat, P ≤ Qidx → outerSum P Qidx (fun k => R.abs (z k)) * (Cc * My) ≤ R.invPow2 (m + 1) := by
      intro Qidx hPQ
      have hdiff : outerSum P Qidx (fun k => R.abs (z k)) ≤ R.invPow2 (m + 1 + K) :=
        (R.abs_le_iff.mp (hP0 Qidx P (Nat.le_trans (Nat.le_max_right _ _) hPQ) (Nat.le_max_right _ _))).2
      have hCcMy_le : Cc * My ≤ R.ofNat (2 ^ K) :=
        R.le_trans (by have := R.add_le_add_right R.zero_lt_one.1 (Cc * My); rw [R.zero_add, R.add_comm] at this; exact this) hK
      calc outerSum P Qidx (fun k => R.abs (z k)) * (Cc * My)
          ≤ R.invPow2 (m + 1 + K) * R.ofNat (2 ^ K) :=
            R.le_trans (R.mul_le_mul_of_nonneg_left (outerSum_nonneg hPQ (fun _ => R.abs_nonneg _)) hCcMy_le)
                       (R.mul_le_mul_of_nonneg_right (R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat (Nat.zero_le _))) hdiff)
        _ = (R.invPow2 (m + 1) * R.invPow2 K) * R.ofNat (2 ^ K) := by rw [R.invPow2_mul]
        _ = R.invPow2 (m + 1) * (R.ofNat (2 ^ K) * R.invPow2 K) := by rw [R.mul_assoc, R.mul_comm (R.invPow2 K)]
        _ = R.invPow2 (m + 1) * 1 := by
            congr 1; unfold R.ofNat R.invPow2; rw [← R.ofQ_mul, Q.ofNat_pow2_mul_invPow2]; rfl
        _ = R.invPow2 (m + 1) := R.mul_one _
    -- For this fixed P, S_M(P) := ∑_{|j| ≤ M} ∑_{|k| ≤ P} y_j A_{j,k} z_k → ∑_{|k| ≤ P} |z_k| as M → ∞
    have hSP_lim : HasSumZ (fun j => symSum P (fun k => z k * (A j k * y j)))
        (symSum P (fun k => R.abs (z k))) := by
      have h1 := hasSumZ_symSum_interchange P (fun j k => z k * (A j k * y j)) (fun k => z k * v k)
        (fun k _ => hasSumZ_mul_left (z k) (hATy k))
      have heq : symSum P (fun k => z k * v k) = symSum P (fun k => R.abs (z k)) := by
        have h0 : symSum P (fun k => z k * v k - R.abs (z k)) = 0 := by
          have : (fun k => z k * v k - R.abs (z k)) = (fun _ => 0) :=
            funext fun k => by rw [hv_mul k, R.sub_eq_add_neg, R.add_neg_cancel]
          rw [this, symSum_zero]
        rw [symSum_sub] at h0
        calc symSum P (fun k => z k * v k)
            = (symSum P (fun k => z k * v k) - symSum P (fun k => R.abs (z k))) + symSum P (fun k => R.abs (z k)) := by
              rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-symSum P _), R.add_neg_cancel, R.add_zero]
          _ = symSum P (fun k => R.abs (z k)) := by rw [h0, R.zero_add]
      rw [heq] at h1; exact h1
    obtain ⟨M0, hM0⟩ := hSP_lim (m + 2)
    -- Fix M = M0; for this fixed M, ∑_{|j| ≤ M} y_j (∑_{|k| ≤ Q} A_{j,k} z_k) → 0 as Q → ∞!
    have hMQ_lim : HasSumZ (fun k => symSum M0 (fun j => y j * (A j k * z k))) 0 := by
      have h0 := hasSumZ_symSum_interchange M0 (fun k j => y j * (A j k * z k)) (fun _ => 0)
        (fun j _ => by have := hasSumZ_mul_left (y j) (hAz j); rw [R.mul_zero] at this; exact this)
      rw [symSum_zero] at h0; exact h0
    obtain ⟨Q0, hQ0⟩ := hMQ_lim (m + 2)
    let Q := max P Q0
    have hPQ : P ≤ Q := Nat.le_max_left _ _
    have hcomm_term : ∀ j k : Int, z k * (A j k * y j) = y j * (A j k * z k) := fun j k => by
      rw [R.mul_comm (A j k) (y j), ← R.mul_assoc, R.mul_comm (z k) (y j), R.mul_assoc, R.mul_comm (z k) (A j k)]
    -- Compare symSum P |z| with symSum M0 (symSum P) and symSum M0 (symSum Q):
    have h1 : symSum P (fun k => R.abs (z k)) ≤
        symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) + R.invPow2 (m + 2) := by
      have hbd := (R.abs_le_iff.mp (hM0 M0 (Nat.le_refl M0))).1
      dsimp only at hbd
      have hswap : symSum M0 (fun j => symSum P (fun k => z k * (A j k * y j))) =
                   symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) := by
        congr 1; exact funext fun j => by congr 1; exact funext fun k => hcomm_term j k
      rw [hswap] at hbd
      have := R.add_le_add_right hbd (symSum P (fun k => R.abs (z k)) + R.invPow2 (m + 2))
      have eq1 : -R.invPow2 (m + 2) + (symSum P (fun k => R.abs (z k)) + R.invPow2 (m + 2)) =
                 symSum P (fun k => R.abs (z k)) := by
        rw [R.add_comm (symSum P _), ← R.add_assoc, R.add_comm (-R.invPow2 (m + 2)), R.add_neg_cancel, R.zero_add]
      have eq2 : (symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) - symSum P (fun k => R.abs (z k))) +
                 (symSum P (fun k => R.abs (z k)) + R.invPow2 (m + 2)) =
                 symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) + R.invPow2 (m + 2) := by
        rw [R.sub_eq_add_neg, R.add_assoc, ← R.add_assoc (-symSum P _), R.add_comm (-symSum P _), R.add_neg_cancel, R.zero_add]
      rw [eq1, eq2] at this; exact this
    have h2 : symSum M0 (fun j => symSum Q (fun k => y j * (A j k * z k))) ≤ R.invPow2 (m + 2) := by
      have hbd := (R.abs_le_iff.mp (hQ0 Q (Nat.le_max_right _ _))).2
      dsimp only at hbd
      rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero, symSum_swap Q M0] at hbd
      exact hbd
    have h3 : symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) -
              symSum M0 (fun j => symSum Q (fun k => y j * (A j k * z k))) ≤
              R.invPow2 (m + 1) := by
      have heq_diff : symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) -
                      symSum M0 (fun j => symSum Q (fun k => y j * (A j k * z k))) =
                      -outerSum P Q (fun k => symSum M0 (fun j => y j * (A j k * z k))) := by
        rw [symSum_swap M0 P, symSum_swap M0 Q]
        unfold outerSum
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [heq_diff]
      calc -outerSum P Q (fun k => symSum M0 (fun j => y j * (A j k * z k)))
          ≤ R.abs (outerSum P Q (fun k => symSum M0 (fun j => y j * (A j k * z k)))) := R.neg_le_abs_self _
        _ ≤ outerSum P Q (fun k => R.abs (symSum M0 (fun j => y j * (A j k * z k)))) := outerSum_abs_le hPQ _
        _ ≤ outerSum P Q (fun k => R.abs (z k) * (Cc * My)) :=
            outerSum_le hPQ (fun k _ _ => by
              calc R.abs (symSum M0 (fun j => y j * (A j k * z k)))
                  ≤ symSum M0 (fun j => R.abs (y j * (A j k * z k))) := symSum_abs_le M0 _
                _ ≤ symSum M0 (fun j => (R.abs (z k) * My) * R.abs (A j k)) :=
                    symSum_le (fun j _ => by
                      rw [R.abs_mul, R.abs_mul]
                      have eq_t : R.abs (y j) * (R.abs (A j k) * R.abs (z k)) = (R.abs (z k) * R.abs (y j)) * R.abs (A j k) := by
                        rw [R.mul_comm (R.abs (A j k)), ← R.mul_assoc, R.mul_comm (R.abs (y j))]
                      rw [eq_t]
                      exact R.mul_le_mul_of_nonneg_right (R.abs_nonneg _)
                        (R.mul_le_mul_of_nonneg_left (R.abs_nonneg _) (hy j)))
                _ = (R.abs (z k) * My) * symSum M0 (fun j => R.abs (A j k)) := symSum_mul_left M0 _ _
                _ ≤ (R.abs (z k) * My) * Cc :=
                    R.mul_le_mul_of_nonneg_left (R.mul_nonneg (R.abs_nonneg _) hMy) (hCol k M0)
                _ = R.abs (z k) * (Cc * My) := by rw [R.mul_assoc, R.mul_comm My Cc])
        _ = outerSum P Q (fun k => R.abs (z k)) * (Cc * My) := by
            have : (fun k => R.abs (z k) * (Cc * My)) = (fun k => (Cc * My) * R.abs (z k)) :=
              funext fun k => R.mul_comm _ _
            rw [this, outerSum_mul_left, R.mul_comm]
        _ ≤ R.invPow2 (m + 1) := htail_z Q hPQ
    have hSP_le : symSum P (fun k => R.abs (z k)) ≤ R.invPow2 m := by
      have hcomb : symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) ≤
          R.invPow2 (m + 1) + R.invPow2 (m + 2) := by
        have := R.add_le_add h3 h2
        have eq1 : (symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) -
                    symSum M0 (fun j => symSum Q (fun k => y j * (A j k * z k)))) +
                    symSum M0 (fun j => symSum Q (fun k => y j * (A j k * z k))) =
                    symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-symSum M0 _), R.add_neg_cancel, R.add_zero]
        rw [eq1] at this; exact this
      calc symSum P (fun k => R.abs (z k))
          ≤ symSum M0 (fun j => symSum P (fun k => y j * (A j k * z k))) + R.invPow2 (m + 2) := h1
        _ ≤ (R.invPow2 (m + 1) + R.invPow2 (m + 2)) + R.invPow2 (m + 2) := R.add_le_add_right hcomb _
        _ = R.invPow2 (m + 1) + (R.invPow2 (m + 2) + R.invPow2 (m + 2)) := R.add_assoc _ _ _
        _ = R.invPow2 (m + 1) + R.invPow2 (m + 1) := by rw [R.invPow2_succ_add]
        _ = R.invPow2 m := R.invPow2_succ_add m
    exact R.le_trans (symSum_mono (Nat.le_max_left N P0) (fun _ => R.abs_nonneg _)) hSP_le
  -- Step 3: Conclude z k = 0 for every k ∈ Z!
  intro k
  have hle : R.abs (z k) ≤ symSum k.natAbs (fun j => R.abs (z j)) := by
    cases hk : k.natAbs with
    | zero =>
      have hk0 : k = 0 := by omega
      rw [hk0]; exact R.le_refl _
    | succ m =>
      simp only [symSum]
      have hprev : 0 ≤ symSum m (fun j => R.abs (z j)) := symSum_nonneg (fun _ _ => R.abs_nonneg _)
      have hpair : R.abs (z k) ≤ R.abs (z (-(m + 1 : Int))) + R.abs (z (m + 1 : Int)) := by
        have hcases : k = (m + 1 : Int) ∨ k = -(m + 1 : Int) := by omega
        cases hcases with
        | inl hp =>
          rw [hp]
          have := R.add_le_add_right (R.abs_nonneg (z (-(m + 1 : Int)))) (R.abs (z (m + 1 : Int)))
          rw [R.zero_add] at this; exact this
        | inr hn =>
          rw [hn]
          have := R.add_le_add_right (R.abs_nonneg (z (m + 1 : Int))) (R.abs (z (-(m + 1 : Int))))
          rw [R.zero_add, R.add_comm] at this; exact this
      have := R.add_le_add hprev hpair
      rw [R.zero_add] at this; exact this
  have habs0 : R.abs (z k) ≤ 0 := R.le_trans hle (hzero_sum k.natAbs)
  have ⟨h1, h2⟩ := R.abs_le_iff.mp habs0
  rw [R.neg_zero] at h1
  exact R.le_antisymm h2 h1

/-! ### Banded and First-Moment Off-Diagonal Decay Imply Finite Boundary Flux -/

theorem R.ofNat_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  unfold R.ofNat; rw [Q.ofNat_add, R.ofQ_add]

theorem R.ofNat_mul (m n : Nat) : R.ofNat (m * n) = R.ofNat m * R.ofNat n := by
  unfold R.ofNat; rw [Q.ofNat_mul, R.ofQ_mul]

theorem R.ofNat_nonneg (n : Nat) : (0 : R) ≤ R.ofNat n :=
  R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat (Nat.zero_le n))

theorem outerSum_le_symSum {N M : Nat} {f : Int → R} (hf : ∀ k, 0 ≤ f k) :
    outerSum N M f ≤ symSum M f := by
  unfold outerSum
  have h1 : 0 ≤ symSum N f := symSum_nonneg (fun k _ => hf k)
  have h2 : -symSum N f ≤ 0 := by rw [← R.neg_zero]; exact R.neg_le_neg h1
  have := R.add_le_add (R.le_refl (symSum M f)) h2
  rw [R.add_zero] at this; exact this

theorem symSum_indicator_bound (N w : Nat) (f : Int → R) (C : R) (hC : 0 ≤ C)
    (hf_nonneg : ∀ j : Int, 0 ≤ f j)
    (hf_le : ∀ j : Int, j.natAbs ≤ N → f j ≤ C)
    (hf_zero : ∀ j : Int, j.natAbs + w ≤ N → f j = 0) :
    symSum N f ≤ R.ofNat (2 * w) * C := by
  -- Show by induction on N that symSum N f ≤ R.ofNat (2 * min N w + if N < w then 1 else 0) * C?
  -- Even simpler: prove for every M ≤ N, symSum M f ≤ R.ofNat (count of j with |j| ≤ M and |j| + w > N) * C
  -- Here count is ≤ 2 * w (for w ≥ 1; for w = 0, every |j| ≤ N has |j| + 0 ≤ N so f j = 0!).
  cases w with
  | zero =>
    have h0 : symSum N f = 0 := by
      have hle0 : symSum N f ≤ 0 := by
        rw [← symSum_zero N]; exact symSum_le (fun j hj => by rw [hf_zero j (by omega)]; exact R.le_refl 0)
      exact R.le_antisymm hle0 (symSum_nonneg (fun j _ => hf_nonneg j))
    rw [h0, Nat.mul_zero]; change (0 : R) ≤ 0 * C; rw [R.zero_mul]; exact R.le_refl 0
  | succ w' =>
    have haux : ∀ M : Nat, M ≤ N →
        symSum M f ≤ R.ofNat (if M + (w' + 1) ≤ N then 0 else 2 * (M + (w' + 1) - N)) * C := by
      intro M hMN
      induction M with
      | zero =>
        simp only [symSum]
        split
        · rename_i hle
          rw [hf_zero 0 (by omega)]; change (0 : R) ≤ 0 * C; rw [R.zero_mul]; exact R.le_refl 0
        · rename_i hgt
          have hpos : 1 ≤ 2 * (0 + (w' + 1) - N) := by omega
          have h1le : (1 : R) ≤ R.ofNat (2 * (0 + (w' + 1) - N)) := R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat hpos)
          calc f 0 ≤ C := hf_le 0 (by omega)
            _ = 1 * C := (R.one_mul C).symm
            _ ≤ R.ofNat (2 * (0 + (w' + 1) - N)) * C := R.mul_le_mul_of_nonneg_right hC h1le
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hMN)
        simp only [symSum]
        split
        · rename_i hle
          have hle1 : k + (w' + 1) ≤ N := by omega
          simp only [hle1, ↓reduceIte] at ih'
          have hz1 : f (-(k + 1 : Int)) = 0 := hf_zero _ (by
            have hna : (-(k + 1 : Int)).natAbs = k + 1 := by omega
            rw [hna]; omega)
          have hz2 : f (k + 1 : Int) = 0 := hf_zero _ (by
            have hna : ((k + 1 : Int)).natAbs = k + 1 := by omega
            rw [hna]; omega)
          rw [hz1, hz2, R.add_zero, R.add_zero]; exact ih'
        · rename_i hgt
          have hpair : f (-(k + 1 : Int)) + f (k + 1 : Int) ≤ R.ofNat 2 * C := by
            have h2 : R.ofNat 2 = 1 + 1 := by rw [show (2 : Nat) = 1 + 1 from rfl, R.ofNat_add]; rfl
            rw [h2, R.right_distrib, R.one_mul]
            exact R.add_le_add
              (hf_le _ (by have hna : (-(k + 1 : Int)).natAbs = k + 1 := by omega
                           rw [hna]; omega))
              (hf_le _ (by have hna : ((k + 1 : Int)).natAbs = k + 1 := by omega
                           rw [hna]; omega))
          by_cases hk : k + (w' + 1) ≤ N
          · simp only [hk, ↓reduceIte] at ih'
            have heq : 2 * (k + 1 + (w' + 1) - N) = 2 := by omega
            rw [heq]
            have h0 : symSum k f ≤ 0 := by
              have : (0 : R) * C = 0 := R.zero_mul C
              rw [show R.ofNat 0 = 0 from rfl, this] at ih'; exact ih'
            calc symSum k f + (f (-(k + 1 : Int)) + f (k + 1 : Int))
                ≤ 0 + R.ofNat 2 * C := R.add_le_add h0 hpair
              _ = R.ofNat 2 * C := R.zero_add _
          · simp only [hk, ↓reduceIte] at ih'
            have heq : 2 * (k + 1 + (w' + 1) - N) = 2 * (k + (w' + 1) - N) + 2 := by omega
            rw [heq, R.ofNat_add, R.right_distrib]
            exact R.add_le_add ih' hpair
    have hN := haux N (Nat.le_refl N)
    have hnot : ¬(N + (w' + 1) ≤ N) := by omega
    simp only [hnot, ↓reduceIte] at hN
    have heq : N + (w' + 1) - N = w' + 1 := by omega
    rw [heq] at hN; exact hN

/-- Lemma B1: Every banded infinite matrix of width `w` with bounded rows (`Cr`) and columns (`Cc`)
    has finite boundary flux `2 * w * (Cr + Cc)`. -/
theorem banded_imp_finite_boundary_flux (A : Int → Int → R) (w : Nat) (Cr Cc : R)
    (hBand : ∀ j k : Int, w < (j - k).natAbs → A j k = 0)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cc) :
    HasFiniteBoundaryFlux A (R.ofNat (2 * w) * (Cr + Cc)) := by
  intro N M hNM
  have hCr0 : 0 ≤ Cr := R.le_trans (symSum_nonneg (fun _ _ => R.abs_nonneg _)) (hRow 0 0)
  have hCc0 : 0 ≤ Cc := R.le_trans (symSum_nonneg (fun _ _ => R.abs_nonneg _)) (hCol 0 0)
  have hpart1 : symSum N (fun j => outerSum N M (fun k => R.abs (A j k))) ≤ R.ofNat (2 * w) * Cr := by
    apply symSum_indicator_bound N w _ Cr hCr0
    · intro j; exact outerSum_nonneg hNM (fun _ => R.abs_nonneg _)
    · intro j _; exact R.le_trans (outerSum_le_symSum (fun _ => R.abs_nonneg _)) (hRow j M)
    · intro j hj
      have hle0 : outerSum N M (fun k => R.abs (A j k)) ≤ 0 := by
        have h0 : outerSum N M (fun _ => (0 : R)) = 0 := by
          unfold outerSum; rw [symSum_zero, symSum_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        rw [← h0]
        exact outerSum_le hNM (fun k hk _ => by
          have hfar : w < (j - k).natAbs := by omega
          rw [hBand j k hfar, R.abs_zero]; exact R.le_refl 0)
      exact R.le_antisymm hle0 (outerSum_nonneg hNM (fun _ => R.abs_nonneg _))
  have hpart2 : outerSum N M (fun j => symSum N (fun k => R.abs (A j k))) ≤ R.ofNat (2 * w) * Cc := by
    have hswap : outerSum N M (fun j => symSum N (fun k => R.abs (A j k))) =
                 symSum N (fun k => outerSum N M (fun j => R.abs (A j k))) := by
      unfold outerSum
      rw [symSum_swap M N, symSum_swap N N, ← symSum_sub]
    rw [hswap]
    apply symSum_indicator_bound N w _ Cc hCc0
    · intro k; exact outerSum_nonneg hNM (fun _ => R.abs_nonneg _)
    · intro k _; exact R.le_trans (outerSum_le_symSum (fun _ => R.abs_nonneg _)) (hCol k M)
    · intro k hk
      have hle0 : outerSum N M (fun j => R.abs (A j k)) ≤ 0 := by
        have h0 : outerSum N M (fun _ => (0 : R)) = 0 := by
          unfold outerSum; rw [symSum_zero, symSum_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        rw [← h0]
        exact outerSum_le hNM (fun j hj _ => by
          have hfar : w < (j - k).natAbs := by omega
          rw [hBand j k hfar, R.abs_zero]; exact R.le_refl 0)
      exact R.le_antisymm hle0 (outerSum_nonneg hNM (fun _ => R.abs_nonneg _))
  rw [R.left_distrib]
  exact R.add_le_add hpart1 hpart2

/-! ### Sharpness Obstructions (Why Primal Surjectivity + Bandedness + Positivity Alone Fail) -/

/-- Gröchenig Example 2.3 on `Z × Z`: `A_{j,k} = δ_{j,k}` (`j ≥ 0`), `δ_{j, k+1}` (`j < 0`). -/
def example23Mat (j k : Int) : R :=
  if 0 ≤ j then (if j = k then 1 else 0)
  else (if j = k + 1 then 1 else 0)

theorem example23_surjective_not_injective :
    (∀ j k : Int, 1 < (j - k).natAbs → example23Mat j k = 0) ∧
    (∀ u : Int → R, ∀ M : R, 0 ≤ M → IsBoundedZ u M →
      ∃ w : Int → R, IsBoundedZ w M ∧ MatApplyZ example23Mat w u) ∧
    (∃ z : Int → R, z (-1) = 1 ∧ IsBoundedZ z 1 ∧ MatApplyZ example23Mat z (fun _ => 0)) ∧
    (∀ y : Int → R, HasSumZ (fun j => MatTranspose example23Mat (-1) j * y j) 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k hfar; unfold example23Mat; split <;> split <;> (try omega) <;> rfl
  · intro u M hM hu
    let w : Int → R := fun k => if 0 ≤ k then u k else if k = -1 then 0 else u (k + 1)
    refine ⟨w, fun k => ?_, fun j n => ?_⟩
    · dsimp only [w]; split
      · exact hu k
      · split
        · rw [R.abs_zero]; exact hM
        · exact hu (k + 1)
    · refine ⟨j.natAbs + 1, fun N hN => ?_⟩
      -- Show symSum N (fun k => example23Mat j k * w k) = u j for N ≥ |j| + 1
      have hsingle : ∀ (t : Int) (val : R), t.natAbs ≤ N →
          symSum N (fun k => (if t = k then (1 : R) else 0) * w k) = w t := by
        intro t _ ht
        have haux : ∀ L : Nat, symSum L (fun k => (if t = k then (1 : R) else 0) * w k) =
            if t.natAbs ≤ L then w t else 0 := by
          intro L
          induction L with
          | zero =>
            simp only [symSum]
            by_cases ht0 : t = 0
            · rw [ht0]; simp [R.one_mul]
            · have hna : ¬(t.natAbs ≤ 0) := by omega
              simp [ht0, hna, R.zero_mul]
          | succ m ih =>
            simp only [symSum, ih]
            by_cases hle : t.natAbs ≤ m
            · have hle' : t.natAbs ≤ m + 1 := Nat.le_succ_of_le hle
              have hne1 : t ≠ -(m + 1 : Int) := by omega
              have hne2 : t ≠ (m + 1 : Int) := by omega
              simp [hle, hle', hne1, hne2, R.zero_mul, R.add_zero]
            · by_cases heq : t.natAbs = m + 1
              · have hle' : t.natAbs ≤ m + 1 := Nat.le_of_eq heq
                simp only [hle, hle', ↓reduceIte, R.zero_add]
                have hcases : t = -(m + 1 : Int) ∨ t = (m + 1 : Int) := by omega
                cases hcases with
                | inl hneg =>
                  have hne2 : t ≠ (m + 1 : Int) := by omega
                  simp only [hne2, ↓reduceIte, R.zero_mul, R.add_zero]
                  rw [hneg]; simp only [↓reduceIte, R.one_mul]
                | inr hpos =>
                  have hne1 : t ≠ -(m + 1 : Int) := by omega
                  simp only [hne1, ↓reduceIte, R.zero_mul, R.zero_add]
                  rw [hpos]; simp only [↓reduceIte, R.one_mul]
              · have hle' : ¬(t.natAbs ≤ m + 1) := by omega
                have hne1 : t ≠ -(m + 1 : Int) := by omega
                have hne2 : t ≠ (m + 1 : Int) := by omega
                simp [hle, hle', hne1, hne2, R.zero_mul, R.add_zero]
        rw [haux N]; simp only [ht, ↓reduceIte]
      dsimp only
      by_cases hj : 0 ≤ j
      · have hfn : (fun k => example23Mat j k * w k) = (fun k => (if j = k then (1 : R) else 0) * w k) :=
          funext fun k => by unfold example23Mat; simp [hj]
        rw [hfn, hsingle j (w j) (by omega)]
        have hwj : w j = u j := by dsimp only [w]; simp [hj]
        rw [hwj, R.sub_eq_add_neg, R.add_neg_cancel, R.abs_zero]; exact (R.invPow2_pos n).1
      · have hfn : (fun k => example23Mat j k * w k) = (fun k => (if j - 1 = k then (1 : R) else 0) * w k) :=
          funext fun k => by
            unfold example23Mat; simp only [hj, ↓reduceIte]
            split <;> split <;> (try omega) <;> rfl
        rw [hfn, hsingle (j - 1) (w (j - 1)) (by omega)]
        have hwj : w (j - 1) = u j := by
          dsimp only [w]
          have h1 : ¬(0 ≤ j - 1) := by omega
          have h2 : j - 1 ≠ -1 := by omega
          have h3 : (j - 1) + 1 = j := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        rw [hwj, R.sub_eq_add_neg, R.add_neg_cancel, R.abs_zero]; exact (R.invPow2_pos n).1
  · let z : Int → R := fun k => if k = -1 then 1 else 0
    refine ⟨z, by simp [z], fun k => ?_, fun j n => ⟨0, fun N _ => ?_⟩⟩
    · dsimp only [z]; split
      · rw [R.abs_le_iff]; exact ⟨R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg R.zero_lt_one.1) R.zero_lt_one.1, R.le_refl 1⟩
      · rw [R.abs_zero]; exact R.zero_lt_one.1
    · dsimp only
      have hz_all : (fun k => example23Mat j k * z k) = (fun _ => 0) := funext fun k => by
        unfold example23Mat; dsimp only [z]
        by_cases hk : k = -1
        · subst hk; split
          · rename_i hj
            have hne : j ≠ -1 := by omega
            simp only [hne, ↓reduceIte, R.zero_mul]
          · rename_i hj
            have hne : j ≠ -1 + 1 := by omega
            simp only [hne, ↓reduceIte, R.zero_mul]
        · simp [hk, R.mul_zero]
      rw [hz_all, symSum_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_zero]
      exact (R.invPow2_pos n).1
  · intro y n; refine ⟨0, fun N _ => ?_⟩
    dsimp only
    have h0 : (fun j => MatTranspose example23Mat (-1) j * y j) = (fun _ => 0) := funext fun j => by
      unfold MatTranspose example23Mat; split
      · rename_i hj
        have hne : j ≠ -1 := by omega
        simp only [hne, ↓reduceIte, R.zero_mul]
      · rename_i hj
        have hne : j ≠ -1 + 1 := by omega
        simp only [hne, ↓reduceIte, R.zero_mul]
    rw [h0, symSum_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_zero]
    exact (R.invPow2_pos n).1

/-- Piecewise bidiagonal matrix on `Z × Z` (Theorem O3):
    `(Bz)_j = z_j + 2 z_{j+1}` for `j ≥ 0`, and `2 z_{j-1} + z_j` for `j < 0`.
    Banded width 1, EVERY diagonal entry is `1 > 0` (no zero rows or columns!),
    surjective onto `l^infty(Z)`, nontrivial `l^1(Z)`-kernel, and `B^T` fails Theorem 2.2! -/
def bidiagZMat (j k : Int) : R :=
  if 0 ≤ j then (if k = j then 1 else if k = j + 1 then 2 else 0)
  else (if k = j - 1 then 2 else if k = j then 1 else 0)

def altSign (k : Nat) : R := if k % 2 = 0 then 1 else -1

theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, R.neg_neg]

theorem altSign_abs (k : Nat) : R.abs (altSign k) = 1 := by
  unfold altSign; split
  · unfold R.abs; split
    · rfl
    · rename_i h; exact absurd R.zero_lt_one.1 h
  · rw [R.abs_neg]; unfold R.abs; split
    · rfl
    · rename_i h; exact absurd R.zero_lt_one.1 h

theorem bidiagZ_obstruction :
    (∀ j k : Int, 1 < (j - k).natAbs → bidiagZMat j k = 0) ∧
    (∀ j : Int, bidiagZMat j j = 1) ∧
    (∃ z : Int → R, z 0 = 1 ∧ IsBoundedZ z 1 ∧ MatApplyZ bidiagZMat z (fun _ => 0)) ∧
    (∀ y : Int → R, ∀ My δ : R, 0 < δ → IsBoundedZ y My →
      ¬(∀ k : Nat, δ ≤ altSign k * (if k = 0 then y 0 else 2 * y (k - 1 : Int) + y (k : Int)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k hfar; unfold bidiagZMat; split <;> split <;> (try omega) <;> split <;> (try omega) <;> rfl
  · intro j; unfold bidiagZMat; split
    · simp
    · have hne : j ≠ j - 1 := by omega
      simp [hne]
  · -- Kernel vector: z_k = (-1/2)^k for k ≥ 0, 0 for k < 0
    let z : Int → R := fun k => if 0 ≤ k then altSign k.natAbs * R.invPow2 k.natAbs else 0
    refine ⟨z, by dsimp only [z]; simp [altSign, R.invPow2_zero, R.one_mul], fun k => ?_, fun j n => ?_⟩
    · dsimp only [z]; split
      · rw [R.abs_mul, altSign_abs, R.one_mul]
        unfold R.abs; split
        · rw [← R.invPow2_zero]; exact R.invPow2_antitone (Nat.zero_le _)
        · exact absurd (R.invPow2_pos _).1 (by assumption)
      · rw [R.abs_zero]; exact R.zero_lt_one.1
    · refine ⟨j.natAbs + 1, fun N hN => ?_⟩
      dsimp only
      -- For j < 0, every term bidiagZMat j k * z k is 0 (since k ≤ j < 0 => z k = 0)!
      by_cases hj : 0 ≤ j
      · -- For j ≥ 0, only k = j and k = j + 1 are nonzero, and z j + 2 * z (j + 1) = 0!
        have hsum_eq : symSum N (fun k => bidiagZMat j k * z k) = z j + 2 * z (j + 1) := by
          have haux : ∀ L : Nat, symSum L (fun k => bidiagZMat j k * z k) =
              (if j.natAbs ≤ L then z j else 0) + (if (j + 1).natAbs ≤ L then 2 * z (j + 1) else 0) := by
            intro L
            induction L with
            | zero =>
              simp only [symSum]
              unfold bidiagZMat; simp only [hj, ↓reduceIte]
              by_cases hj0 : j = 0
              · subst hj0; simp [R.one_mul, R.add_zero]
              · have h1 : (0 : Int) ≠ j := by omega
                have h2 : (0 : Int) ≠ j + 1 := by omega
                have h3 : ¬(j.natAbs ≤ 0) := by omega
                have h4 : ¬((j + 1).natAbs ≤ 0) := by omega
                simp [h1, h2, h3, h4, R.zero_mul, R.add_zero]
            | succ m ih =>
              simp only [symSum, ih]
              have hneg_zero : bidiagZMat j (-(m + 1 : Int)) * z (-(m + 1 : Int)) = 0 := by
                unfold bidiagZMat; simp only [hj, ↓reduceIte]
                have h1 : (-(m + 1 : Int)) ≠ j := by omega
                have h2 : (-(m + 1 : Int)) ≠ j + 1 := by omega
                simp [h1, h2, R.zero_mul]
              rw [hneg_zero, R.zero_add]
              by_cases hjm : (m + 1 : Int) = j
              · have h1 : ¬(j.natAbs ≤ m) := by omega
                have h2 : j.natAbs ≤ m + 1 := by omega
                have h3 : ¬((j + 1).natAbs ≤ m) := by omega
                have h4 : ¬((j + 1).natAbs ≤ m + 1) := by omega
                have hval : bidiagZMat j (m + 1 : Int) * z (m + 1 : Int) = z j := by
                  unfold bidiagZMat; simp [hj, hjm, R.one_mul]
                simp [h1, h2, h3, h4, hval, R.add_zero, R.zero_add]
              · by_cases hj1m : (m + 1 : Int) = j + 1
                · have h1 : j.natAbs ≤ m := by omega
                  have h2 : j.natAbs ≤ m + 1 := by omega
                  have h3 : ¬((j + 1).natAbs ≤ m) := by omega
                  have h4 : (j + 1).natAbs ≤ m + 1 := by omega
                  have hval : bidiagZMat j (m + 1 : Int) * z (m + 1 : Int) = 2 * z (j + 1) := by
                    unfold bidiagZMat; have hne : j + 1 ≠ j := by omega
                    rw [hj1m]; simp [hj, hne]
                  simp [h1, h2, h3, h4, hval, R.add_zero]
                · have hval : bidiagZMat j (m + 1 : Int) * z (m + 1 : Int) = 0 := by
                    unfold bidiagZMat; simp [hj, hjm, hj1m, R.zero_mul]
                  have hiff1 : (j.natAbs ≤ m + 1) ↔ (j.natAbs ≤ m) := by omega
                  have hiff2 : ((j + 1).natAbs ≤ m + 1) ↔ ((j + 1).natAbs ≤ m) := by omega
                  simp [hval, hiff1, hiff2, R.add_zero]
          have hjN : j.natAbs ≤ N := by omega
          have hj1N : (j + 1).natAbs ≤ N := by omega
          rw [haux N]; simp only [hjN, hj1N, ↓reduceIte]
        rw [hsum_eq]
        have hzero : z j + 2 * z (j + 1) = 0 := by
          dsimp only [z]
          have hj1 : 0 ≤ j + 1 := by omega
          have hna : (j + 1).natAbs = j.natAbs + 1 := by omega
          simp only [hj, hj1, hna, ↓reduceIte, altSign_succ]
          have h2 : (2 : R) * R.invPow2 (j.natAbs + 1) = R.invPow2 j.natAbs := by
            have h2eq : (2 : R) = 1 + 1 := by
              change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
            rw [h2eq, R.right_distrib, R.one_mul, R.invPow2_succ_add]
          rw [R.neg_mul, R.mul_neg, ← R.mul_assoc, R.mul_comm (2 : R), R.mul_assoc, h2, R.add_neg_cancel]
        rw [hzero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_zero]
        exact (R.invPow2_pos n).1
      · have hall0 : (fun k => bidiagZMat j k * z k) = (fun _ => 0) := funext fun k => by
          unfold bidiagZMat; simp only [hj, ↓reduceIte]
          by_cases hk1 : k = j - 1
          · have hneg : ¬(0 ≤ k) := by omega
            dsimp only [z]; simp only [hneg, ↓reduceIte, R.mul_zero]
          · by_cases hk2 : k = j
            · have hneg : ¬(0 ≤ k) := by omega
              dsimp only [z]; simp only [hneg, ↓reduceIte, R.mul_zero]
            · simp [hk1, hk2, R.zero_mul]
        rw [hall0, symSum_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_zero]
        exact (R.invPow2_pos n).1
  · -- B^T fails Theorem 2.2: if altSign k * (B^T y)_k ≥ δ > 0 for all k : Nat, then altSign k * y k ≥ (2^(k+1) - 1) * δ
    intro y My δ hδ hy halt
    have hgrow : ∀ k : Nat, R.ofNat (2 ^ (k + 1) - 1) * δ ≤ altSign k * y (k : Int) := by
      intro k
      induction k with
      | zero =>
        have h0 := halt 0
        simp only [↓reduceIte] at h0
        have heq : 2 ^ (0 + 1) - 1 = 1 := by omega
        rw [heq]; change (1 : R) * δ ≤ altSign 0 * y 0; rw [R.one_mul]; exact h0
      | succ m ih =>
        have hm := halt (m + 1)
        have hne : m + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hm
        have hcast : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
        rw [hcast, altSign_succ, R.neg_mul, R.left_distrib] at hm
        -- -(altSign m * (2 * y m) + altSign m * y (m+1)) >= δ
        -- => altSign (m+1) * y (m+1) >= δ + 2 * (altSign m * y m)
        have hstep : δ + 2 * (altSign m * y (m : Int)) ≤ altSign (m + 1) * y ((m + 1 : Nat) : Int) := by
          rw [altSign_succ, R.neg_mul]
          have h1 : -(altSign m * (2 * y (m : Int))) + (-(altSign m * y ((m + 1 : Nat) : Int))) =
                    -(altSign m * (2 * y (m : Int)) + altSign m * y ((m + 1 : Nat) : Int)) := (R.neg_add _ _).symm
          rw [← h1] at hm
          have h2 := R.add_le_add_right hm (altSign m * (2 * y (m : Int)))
          have eqL : -(altSign m * (2 * y (m : Int))) + -(altSign m * y ((m + 1 : Nat) : Int)) +
                     altSign m * (2 * y (m : Int)) = -(altSign m * y ((m + 1 : Nat) : Int)) := by
            rw [R.add_comm (-(altSign m * (2 * y (m : Int)))), R.add_assoc,
                R.add_comm (-(altSign m * (2 * y (m : Int)))), R.add_neg_cancel, R.add_zero]
          rw [eqL] at h2
          have eqR : altSign m * (2 * y (m : Int)) = 2 * (altSign m * y (m : Int)) := by
            rw [← R.mul_assoc, R.mul_comm (altSign m) 2, R.mul_assoc]
          rw [eqR] at h2; exact h2
        have h2pow : 2 ^ (m + 1 + 1) - 1 = 1 + 2 * (2 ^ (m + 1) - 1) := by
          have hp : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by omega)
          rw [Nat.pow_succ]; omega
        rw [h2pow, R.ofNat_add, R.ofNat_mul, R.right_distrib]
        change (1 : R) * δ + (2 : R) * R.ofNat (2 ^ (m + 1) - 1) * δ ≤ altSign (m + 1) * y ((m + 1 : Nat) : Int)
        rw [R.one_mul, R.mul_assoc]
        have h2pos : (0 : R) ≤ 2 := R.ofNat_nonneg 2
        exact R.le_trans (R.add_le_add (R.le_refl δ) (R.mul_le_mul_of_nonneg_left h2pos ih)) hstep
    -- Contradict |y k| ≤ My by choosing k large enough!
    have hδ_inv : 0 < R.inv δ := R.inv_pos hδ
    obtain ⟨K, hK⟩ := R.exists_pow2_ge (My * R.inv δ + 2)
    have hbig := hgrow (K + 1)
    have hleMy : altSign (K + 1) * y ((K + 1 : Nat) : Int) ≤ My := by
      calc altSign (K + 1) * y ((K + 1 : Nat) : Int)
          ≤ R.abs (altSign (K + 1) * y ((K + 1 : Nat) : Int)) := R.le_abs_self _
        _ = R.abs (y ((K + 1 : Nat) : Int)) := by rw [R.abs_mul, altSign_abs, R.one_mul]
        _ ≤ My := hy _
    have hchain := R.le_trans hbig hleMy
    have hmul := R.mul_le_mul_of_nonneg_right hδ_inv.1 hchain
    rw [R.mul_assoc, R.mul_inv_cancel hδ.2.symm, R.mul_one] at hmul
    have hgt : R.ofNat (2 ^ K) + 1 ≤ R.ofNat (2 ^ (K + 1 + 1) - 1) := by
      have hnat : 2 ^ K + 1 ≤ 2 ^ (K + 1 + 1) - 1 := by
        have hp : 1 ≤ 2 ^ K := Nat.pow_pos (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      rw [show (1 : R) = R.ofNat 1 from rfl, ← R.ofNat_add]
      exact R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat hnat)
    have hcontra : My * R.inv δ + 2 + 1 ≤ My * R.inv δ :=
      R.le_trans (R.add_le_add_right hK 1) (R.le_trans hgt hmul)
    have h30 : (2 : R) + 1 ≤ 0 := by
      have := R.add_le_add_right hcontra (-(My * R.inv δ))
      rw [R.add_assoc (My * R.inv δ) 2 1, R.add_comm (My * R.inv δ), R.add_assoc,
          R.add_neg_cancel, R.add_zero] at this
      exact this
    have h03 : (0 : R) < (2 : R) + 1 := by
      refine ⟨R.le_trans (by rw [R.add_zero]; exact R.le_refl 0) (R.add_le_add (R.ofNat_nonneg 2) R.zero_lt_one.1), fun h0 => ?_⟩
      have h10 : (1 : R) ≤ 0 := by
        have h2 : (0 : R) ≤ 2 := R.ofNat_nonneg 2
        have := R.add_le_add_right h2 1
        rw [R.zero_add, ← h0] at this; exact this
      exact (R.not_le.mpr R.zero_lt_one) h10
    exact (R.not_le.mpr h03) h30

/-- Lemma B2: First-moment off-diagonal decay `∑_{d ≥ 1} d * sup_{|j-k|=d} |A_{j,k}| ≤ M1`
    implies finite boundary flux `4 * M1` (covering all Polya frequency collocation matrices
    with bounded jitter, and all polynomial-decay matrices with `|A_{j,k}| ≤ C (1 + |j-k|)^{-s}`, `s > 2`). -/
theorem first_moment_imp_finite_boundary_flux (A : Int → Int → R) (m : Nat → R) (M1 : R)
    (hm_nonneg : ∀ d : Nat, 0 ≤ m d)
    (hDecay : ∀ j k : Int, j ≠ k → R.abs (A j k) ≤ m (j - k).natAbs)
    (hM1 : ∀ D : Nat, finSum D (fun d => R.ofNat (d + 1) * m (d + 1)) ≤ M1) :
    HasFiniteBoundaryFlux A (R.ofNat 4 * M1) := by
  intro N M hNM
  -- Bound the first double sum: ∑_{|j| ≤ N} ∑_{N < |k| ≤ M} |A j k| ≤ 2 * M1
  -- For fixed |j| ≤ N and N < |k| ≤ M, let d = |j - k| ≥ 1.
  -- Better: bound each term by m |j - k|, then swap the sum over j, k into a sum over d = 1..N+M!
  -- Specifically, for any fixed j with |j| ≤ N:
  --   ∑_{N < |k| ≤ M} m |j - k| ≤ ∑_{d = N + 1 - j}^{N + M} m d  (for k > N)
  --                              + ∑_{d = N + 1 + j}^{N + M} m d  (for k < -N).
  -- Summing over j ∈ [-N, N]: each d ∈ [1, N + M] appears at most d times for k > N (since j ∈ [N + 1 - d, N])
  -- and at most d times for k < -N (since j ∈ [-N, -N - 1 + d]), total ≤ 2 * d times!
  have hhalf_bound : ∀ (B : Int → Int → R),
      (∀ j k : Int, j ≠ k → 0 ≤ B j k ∧ B j k ≤ m (j - k).natAbs) →
      symSum N (fun j => outerSum N M (fun k => B j k)) ≤ R.ofNat 2 * M1 := by
    intro B hB
    let D := N + M
    -- For each k with N < |k| ≤ M and j with |j| ≤ N, 1 ≤ |j - k| ≤ N + M = D.
    -- Express the bound as a sum over d ∈ {0, ..., D - 1} of indicator_d(j, k) * m (d + 1).
    let ind (j k : Int) (d : Nat) : R := if (j - k).natAbs = d + 1 then m (d + 1) else 0
    have hle_ind : ∀ j k : Int, j.natAbs ≤ N → N < k.natAbs → k.natAbs ≤ M →
        B j k ≤ finSum D (fun d => ind j k d) := by
      intro j k hj hk1 hk2
      have hne : j ≠ k := by omega
      have hd_pos : 1 ≤ (j - k).natAbs := by omega
      have hd_le : (j - k).natAbs ≤ D := by omega
      have hsum_single : ∀ (L t : Nat), finSum L (fun d => if t = d then m (t + 1) else 0) =
          if t < L then m (t + 1) else 0 := by
        intro L t; induction L with
        | zero => simp [finSum]
        | succ l ih =>
          simp only [finSum, ih]
          by_cases htl : t < l
          · have hlt' : t < l + 1 := Nat.lt_succ_of_lt htl
            have hne' : t ≠ l := by omega
            simp [htl, hlt', hne', R.add_zero]
          · by_cases hteq : t = l
            · subst hteq; simp [R.zero_add]
            · have hlt' : ¬(t < l + 1) := by omega
              simp [htl, hlt', hteq, R.add_zero]
      let t := (j - k).natAbs - 1
      have ht_eq : t + 1 = (j - k).natAbs := by omega
      have hcongr : finSum D (fun d => ind j k d) = finSum D (fun d => if t = d then m (t + 1) else 0) := by
        apply finSum_congr; intro d _
        unfold ind
        by_cases htd : t = d
        · subst htd; rw [ht_eq]; simp
        · have hne' : (j - k).natAbs ≠ d + 1 := by omega
          simp [htd, hne']
      rw [hcongr, hsum_single D t]
      have htD : t < D := by omega
      simp only [htD, ↓reduceIte, ht_eq]
      exact (hB j k hne).2
    -- Swap finSum D outside symSum N and outerSum N M!
    have hswap1 : ∀ (g : Int → Nat → R),
        symSum N (fun j => finSum D (fun d => g j d)) = finSum D (fun d => symSum N (fun j => g j d)) := by
      intro g; induction D with
      | zero => simp only [finSum, symSum_zero]
      | succ d ih => simp only [finSum, ih, symSum_add]
    have hswap2 : ∀ (g : Int → Nat → R),
        outerSum N M (fun k => finSum D (fun d => g k d)) = finSum D (fun d => outerSum N M (fun k => g k d)) := by
      intro g; unfold outerSum
      have h1 : ∀ L, symSum L (fun k => finSum D (fun d => g k d)) = finSum D (fun d => symSum L (fun k => g k d)) := by
        intro L; induction D with
        | zero => simp only [finSum, symSum_zero]
        | succ d ih => simp only [finSum, ih, symSum_add]
      rw [h1 M, h1 N, ← finSum_sub]
    have hstep1 : symSum N (fun j => outerSum N M (fun k => B j k)) ≤
        finSum D (fun d => symSum N (fun j => outerSum N M (fun k => ind j k d))) := by
      calc symSum N (fun j => outerSum N M (fun k => B j k))
          ≤ symSum N (fun j => outerSum N M (fun k => finSum D (fun d => ind j k d))) :=
            symSum_le (fun j hj => outerSum_le hNM (fun k hk1 hk2 => hle_ind j k hj hk1 hk2))
        _ = symSum N (fun j => finSum D (fun d => outerSum N M (fun k => ind j k d))) := by
            congr 1; exact funext fun j => hswap2 (fun k d => ind j k d)
        _ = finSum D (fun d => symSum N (fun j => outerSum N M (fun k => ind j k d))) := hswap1 _
    -- For each fixed d, bound symSum N (fun j => outerSum N M (fun k => ind j k d)) ≤ 2 * (d + 1) * m (d + 1)!
    -- Wait: for fixed j and d, there are at most 2 values of k with |j - k| = d + 1 (namely k = j + d + 1 and k = j - d - 1),
    -- AND if |j| + (d + 1) ≤ N, then BOTH j + d + 1 and j - d - 1 have |k| ≤ N, so outerSum N M = 0!
    -- Therefore, by symSum_indicator_bound with w = d + 1 and C = 2 * m (d + 1)?
    -- Wait: for |j| ≤ N, can BOTH j + d + 1 > N AND j - d - 1 < -N?
    -- Wait: if j ≥ 0 and |j| ≤ N, then j - d - 1 < -N only if d + 1 > N + j ≥ N, while j + d + 1 > N only if d + 1 > N - j!
    -- Even better: split k > N and k < -N!
    -- For k > N: k = j + (d + 1) requires j > N - (d + 1), i.e., j ∈ [N - d, N], which has at most d + 1 values of j!
    -- For k < -N: k = j - (d + 1) requires j < -N + (d + 1), i.e., j ∈ [-N, -N + d], which has at most d + 1 values of j!
    -- Total across BOTH signs: at most 2 * (d + 1) pairs (j, k), each contributing m (d + 1)!
    have hfixed_d : ∀ d : Nat,
        symSum N (fun j => outerSum N M (fun k => ind j k d)) ≤ R.ofNat 2 * (R.ofNat (d + 1) * m (d + 1)) := by
      intro d
      -- Split ind j k d into positive-k part (k > N, so k = j + d + 1) and negative-k part (k < -N, so k = j - d - 1)
      have hrow_le : ∀ j : Int, j.natAbs ≤ N →
          outerSum N M (fun k => ind j k d) ≤
          (if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0) +
          (if j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) := by
        intro j hj
        have hpos_only : ∀ L : Nat, N ≤ L →
            outerSum N L (fun k => ind j k d) ≤
            (if (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ (L : Int) then m (d + 1) else 0) +
            (if -(L : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) := by
          intro L hNL
          induction hNL with
          | refl =>
            unfold outerSum; rw [R.sub_eq_add_neg, R.add_neg_cancel]
            have h01 : ¬((N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ (N : Int)) := by omega
            have h02 : ¬(-(N : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int)) := by omega
            simp only [h01, h02, ↓reduceIte, R.add_zero]; exact R.le_refl 0
          | @step l hNl ih =>
            have hNl' : N ≤ l := hNl
            have hsplit : outerSum N (l + 1) (fun k => ind j k d) =
                outerSum N l (fun k => ind j k d) + (ind j (-(l + 1 : Int)) d + ind j (l + 1 : Int) d) := by
              unfold outerSum; simp only [symSum]
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (ind j (-(l+1:Int)) d + ind j (l+1:Int) d), ← R.add_assoc]
            rw [hsplit]
            -- Positive side: ind j (l + 1) d is nonzero iff l + 1 = j + d + 1
            have hp : (if (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ (l : Int) then m (d + 1) else 0) +
                      ind j (l + 1 : Int) d ≤
                      if (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ ((l + 1 : Nat) : Int) then m (d + 1) else 0 := by
              unfold ind
              by_cases heq : (j - (l + 1 : Int)).natAbs = d + 1
              · have hjeq : j + (d + 1 : Int) = (l + 1 : Int) := by omega
                have h1 : ¬((N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ (l : Int)) := by omega
                have h2 : (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ ((l + 1 : Nat) : Int) := by omega
                simp only [heq, ↓reduceIte]
                split
                · rename_i hc; exact absurd hc h1
                · rw [R.zero_add]; exact R.le_refl _
              · simp only [heq, ↓reduceIte, R.add_zero]
                split
                · rename_i h1
                  have h2 : (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ ((l + 1 : Nat) : Int) := by omega
                  split
                  · exact R.le_refl _
                  · rename_i hc; exact absurd h2 hc
                · split
                  · exact hm_nonneg (d + 1)
                  · exact R.le_refl 0
            -- Negative side: ind j (-(l + 1)) d is nonzero iff -(l + 1) = j - d - 1
            have hn : (if -(l : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) +
                      ind j (-(l + 1 : Int)) d ≤
                      if -((l + 1 : Nat) : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0 := by
              unfold ind
              by_cases heq : (j - (-(l + 1 : Int))).natAbs = d + 1
              · have hjeq : j - (d + 1 : Int) = -(l + 1 : Int) := by omega
                have h1 : ¬(-(l : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int)) := by omega
                have h2 : -((l + 1 : Nat) : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) := by omega
                simp only [heq, ↓reduceIte]
                split
                · rename_i hc; exact absurd hc h1
                · rw [R.zero_add]; exact R.le_refl _
              · simp only [heq, ↓reduceIte, R.add_zero]
                split
                · rename_i h1
                  have h2 : -((l + 1 : Nat) : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) := by omega
                  split
                  · exact R.le_refl _
                  · rename_i hc; exact absurd h2 hc
                · split
                  · exact hm_nonneg (d + 1)
                  · exact R.le_refl 0
            have hrearr : ∀ a b c e : R, (a + b) + (c + e) = (a + e) + (b + c) := fun a b c e => by
              rw [R.add_comm c e, R.add_assoc a b (e + c), ← R.add_assoc b e c, R.add_comm b e,
                  R.add_assoc e b c, ← R.add_assoc a e (b + c)]
            calc outerSum N l (fun k => ind j k d) + (ind j (-(l + 1 : Int)) d + ind j (l + 1 : Int) d)
                ≤ ((if (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ (l : Int) then m (d + 1) else 0) +
                   (if -(l : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0)) +
                  (ind j (-(l + 1 : Int)) d + ind j (l + 1 : Int) d) := R.add_le_add_right ih _
              _ = ((if (N : Int) < j + (d + 1 : Int) ∧ j + (d + 1 : Int) ≤ (l : Int) then m (d + 1) else 0) +
                   ind j (l + 1 : Int) d) +
                  ((if -(l : Int) ≤ j - (d + 1 : Int) ∧ j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) +
                   ind j (-(l + 1 : Int)) d) := hrearr _ _ _ _
              _ ≤ _ := R.add_le_add hp hn
        refine R.le_trans (hpos_only M hNM) (R.add_le_add ?_ ?_)
        · split
          · rename_i h1; simp only [h1.1, ↓reduceIte]; exact R.le_refl _
          · split
            · exact hm_nonneg (d + 1)
            · exact R.le_refl 0
        · split
          · rename_i h1; simp only [h1.2, ↓reduceIte]; exact R.le_refl _
          · split
            · exact hm_nonneg (d + 1)
            · exact R.le_refl 0
      -- Now sum over j ∈ [-N, N]:
      -- #{j ∈ [-N, N] : N < j + d + 1} ≤ d + 1, and #{j ∈ [-N, N] : j - d - 1 < -N} ≤ d + 1!
      have hcount_pos : symSum N (fun j => if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0) ≤
          R.ofNat (d + 1) * m (d + 1) := by
        -- Prove by induction on L ≤ N: symSum L (fun j => if N < j + d + 1 then m else 0) ≤ count * m
        -- Actually, for j ∈ [-N, N], N < j + d + 1 iff N - d ≤ j ≤ N.
        -- Count of j ∈ [-L, L] with N - d ≤ j is at most (L + d + 1 - N) when L + d ≥ N (at most d + 1 when L = N)!
        -- Wait: when d ≥ N, j can also be negative! Total count in [-N, N] is min(2*N + 1, d + 1) ≤ d + 1!
        -- Prove cleanly by counting on [-L, L]:
        --   c(L) = #{j ∈ [-L, L] : (N : Int) < j + (d + 1 : Int)}
        --        = (if N < L + d + 1 then (min (L : Int) N - max (-(L : Int)) (N - d) + 1) else 0)
        -- Even simpler: prove for ANY a ≤ b : Int, sum over j ∈ [a, b] of (if t ≤ j then C else 0) ≤ (b + 1 - t).toNat * C!
        have hsum_range : ∀ (L : Nat), L ≤ N →
            symSum L (fun j => if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0) ≤
            R.ofNat (if (N : Int) < (L : Int) + (d + 1 : Int) then
              (if (N : Int) < -(L : Int) + (d + 1 : Int) then 2 * L + 1
               else ((L : Int) + (d + 1 : Int) - (N : Int)).toNat) else 0) * m (d + 1) := by
          intro L hLN
          have h1mul : R.ofNat 1 * m (d + 1) = m (d + 1) := R.one_mul _
          have h0mul : R.ofNat 0 * m (d + 1) = 0 := R.zero_mul _
          induction L with
          | zero =>
            simp only [symSum]
            have hz0 : ((0 : Nat) : Int) = 0 := rfl
            by_cases h0 : (N : Int) < (0 : Int) + (d + 1 : Int)
            · have h0' : (N : Int) < -(0 : Int) + (d + 1 : Int) := by omega
              simp only [hz0, h0, h0', ↓reduceIte, Nat.mul_zero, Nat.zero_add, h1mul]
              exact R.le_refl _
            · simp only [hz0, h0, ↓reduceIte, h0mul]
              exact R.le_refl 0
          | succ l ih =>
            have ih' := ih (Nat.le_of_succ_le hLN)
            simp only [symSum]
            have hm0 := hm_nonneg (d + 1)
            have hcast : ((l + 1 : Nat) : Int) = (l : Int) + 1 := by omega
            by_cases hpos_new : (N : Int) < ((l : Int) + 1) + (d + 1 : Int)
            · by_cases hneg_new : (N : Int) < -((l : Int) + 1) + (d + 1 : Int)
              · have hp_old : (N : Int) < (l : Int) + (d + 1 : Int) := by omega
                have hn_old : (N : Int) < -(l : Int) + (d + 1 : Int) := by omega
                simp only [hp_old, hn_old, ↓reduceIte] at ih'
                simp only [hcast, hpos_new, hneg_new, ↓reduceIte]
                have heq : 2 * (l + 1) + 1 = (2 * l + 1) + (1 + 1) := by omega
                rw [heq, R.ofNat_add (2 * l + 1), R.ofNat_add 1 1, R.right_distrib, R.right_distrib, h1mul]
                exact R.add_le_add ih' (R.le_refl _)
              · simp only [hcast, hpos_new, hneg_new, ↓reduceIte, R.zero_add]
                by_cases hp_old : (N : Int) < (l : Int) + (d + 1 : Int)
                · by_cases hn_old : (N : Int) < -(l : Int) + (d + 1 : Int)
                  · simp only [hp_old, hn_old, ↓reduceIte] at ih'
                    have hle_cnt : 2 * l + 1 + 1 ≤ ((l : Int) + 1 + (d + 1 : Int) - (N : Int)).toNat := by omega
                    have hstep : R.ofNat (2 * l + 1) * m (d + 1) + m (d + 1) ≤
                        R.ofNat ((l : Int) + 1 + (d + 1 : Int) - (N : Int)).toNat * m (d + 1) := by
                      calc R.ofNat (2 * l + 1) * m (d + 1) + m (d + 1)
                          = R.ofNat (2 * l + 1 + 1) * m (d + 1) := by
                            rw [R.ofNat_add (2 * l + 1) 1, R.right_distrib, h1mul]
                        _ ≤ _ := R.mul_le_mul_of_nonneg_right hm0 (R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat hle_cnt))
                    exact R.le_trans (R.add_le_add ih' (R.le_refl _)) hstep
                  · simp only [hp_old, hn_old, ↓reduceIte] at ih'
                    have heq : ((l : Int) + 1 + (d + 1 : Int) - (N : Int)).toNat =
                               ((l : Int) + (d + 1 : Int) - (N : Int)).toNat + 1 := by omega
                    rw [heq, R.ofNat_add _ 1, R.right_distrib, h1mul]
                    exact R.add_le_add ih' (R.le_refl _)
                · simp only [hp_old, ↓reduceIte, h0mul] at ih'
                  have heq : ((l : Int) + 1 + (d + 1 : Int) - (N : Int)).toNat = 1 := by omega
                  rw [heq, h1mul]
                  calc symSum l (fun j => if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0) + m (d + 1)
                      ≤ 0 + m (d + 1) := R.add_le_add_right ih' _
                    _ = m (d + 1) := R.zero_add _
            · have hneg_new : ¬((N : Int) < -((l : Int) + 1) + (d + 1 : Int)) := by omega
              have hp_old : ¬((N : Int) < (l : Int) + (d + 1 : Int)) := by omega
              simp only [hp_old, ↓reduceIte] at ih'
              simp only [hcast, hpos_new, hneg_new, ↓reduceIte, R.add_zero]
              exact ih'
        have hN := hsum_range N (Nat.le_refl N)
        have hle_d1 : (if (N : Int) < (N : Int) + (d + 1 : Int) then
            (if (N : Int) < -(N : Int) + (d + 1 : Int) then 2 * N + 1
             else ((N : Int) + (d + 1 : Int) - (N : Int)).toNat) else 0) ≤ d + 1 := by
          split
          · split <;> omega
          · omega
        exact R.le_trans hN (R.mul_le_mul_of_nonneg_right (hm_nonneg (d + 1)) (R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat hle_d1)))
      have hcount_neg : symSum N (fun j => if j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) ≤
          R.ofNat (d + 1) * m (d + 1) := by
        -- Symmetry j ↦ -j turns j - (d + 1) < -N into N < (-j) + (d + 1)!
        have hsym : ∀ L : Nat, ∀ g : Int → R, symSum L (fun j => g (-j)) = symSum L g := by
          intro L g; induction L with
          | zero => simp [symSum]
          | succ l ih =>
            simp only [symSum, ih, Int.neg_neg, R.add_comm (g (l + 1 : Int))]
        have heq_fn : (fun j : Int => if j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) =
                      (fun j : Int => if (N : Int) < (-j) + (d + 1 : Int) then m (d + 1) else 0) :=
          funext fun j => by
            by_cases h : j - (d + 1 : Int) < -(N : Int)
            · have h' : (N : Int) < (-j) + (d + 1 : Int) := by omega
              simp [h, h']
            · have h' : ¬((N : Int) < (-j) + (d + 1 : Int)) := by omega
              simp [h, h']
        rw [heq_fn, hsym N (fun j => if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0)]
        exact hcount_pos
      calc symSum N (fun j => outerSum N M (fun k => ind j k d))
          ≤ symSum N (fun j => (if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0) +
                               (if j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0)) :=
            symSum_le hrow_le
        _ = symSum N (fun j => if (N : Int) < j + (d + 1 : Int) then m (d + 1) else 0) +
            symSum N (fun j => if j - (d + 1 : Int) < -(N : Int) then m (d + 1) else 0) := symSum_add _ _ _
        _ ≤ R.ofNat (d + 1) * m (d + 1) + R.ofNat (d + 1) * m (d + 1) := R.add_le_add hcount_pos hcount_neg
        _ = R.ofNat 2 * (R.ofNat (d + 1) * m (d + 1)) := by
            have h2 : R.ofNat 2 = 1 + 1 := by rw [show (2 : Nat) = 1 + 1 from rfl, R.ofNat_add]; rfl
            rw [h2, R.right_distrib, R.one_mul]
    calc symSum N (fun j => outerSum N M (fun k => B j k))
        ≤ finSum D (fun d => symSum N (fun j => outerSum N M (fun k => ind j k d))) := hstep1
      _ ≤ finSum D (fun d => R.ofNat 2 * (R.ofNat (d + 1) * m (d + 1))) :=
          finSum_le (fun d _ => hfixed_d d)
      _ = R.ofNat 2 * finSum D (fun d => R.ofNat (d + 1) * m (d + 1)) := finSum_mul_left _ _ _
      _ ≤ R.ofNat 2 * M1 := R.mul_le_mul_of_nonneg_left (R.ofNat_nonneg 2) (hM1 D)
  have h1 : symSum N (fun j => outerSum N M (fun k => R.abs (A j k))) ≤ R.ofNat 2 * M1 :=
    hhalf_bound (fun j k => R.abs (A j k)) (fun j k hne => ⟨R.abs_nonneg _, hDecay j k hne⟩)
  have h2 : outerSum N M (fun j => symSum N (fun k => R.abs (A j k))) ≤ R.ofNat 2 * M1 := by
    have hswap : outerSum N M (fun j => symSum N (fun k => R.abs (A j k))) =
                 symSum N (fun k => outerSum N M (fun j => R.abs (A j k))) := by
      unfold outerSum; rw [symSum_swap M N, symSum_swap N N, ← symSum_sub]
    rw [hswap]
    exact hhalf_bound (fun k j => R.abs (A j k)) (fun k j hne => by
      have hne' : j ≠ k := Ne.symm hne
      have habs : (j - k).natAbs = (k - j).natAbs := by omega
      rw [← habs]; exact ⟨R.abs_nonneg _, hDecay j k hne'⟩)
  calc symSum N (fun j => outerSum N M (fun k => R.abs (A j k))) +
         outerSum N M (fun j => symSum N (fun k => R.abs (A j k)))
      ≤ R.ofNat 2 * M1 + R.ofNat 2 * M1 := R.add_le_add h1 h2
    _ = R.ofNat 4 * M1 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, R.ofNat_add, R.right_distrib]

/-! ## Section 4: Finite Determinants, Cofactor Expansion, Cramer's Rule, and Theorem 1.4 -/

def deleteIdx {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

def minor {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (r c : Fin (n + 1)) :
    Fin n → Fin n → R :=
  fun i j => A (deleteIdx r i) (deleteIdx c j)

def finSumFin : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSumFin (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumFin_zero (n : Nat) : finSumFin (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumFin, ih, R.add_zero]

theorem finSumFin_add {n : Nat} (f g : Fin n → R) :
    finSumFin (fun i => f i + g i) = finSumFin f + finSumFin g := by
  induction n with
  | zero => simp only [finSumFin, R.add_zero]
  | succ k ih =>
    simp only [finSumFin, ih]
    rw [R.add_assoc, ← R.add_assoc (finSumFin _) (f _), R.add_comm (finSumFin _) (f _),
        R.add_assoc (f _), ← R.add_assoc]

theorem finSumFin_neg {n : Nat} (f : Fin n → R) :
    finSumFin (fun i => -f i) = -finSumFin f := by
  induction n with
  | zero => simp only [finSumFin, R.neg_zero]
  | succ k ih => simp only [finSumFin, ih, R.neg_add]

theorem finSumFin_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSumFin (fun i => c * f i) = c * finSumFin f := by
  induction n with
  | zero => simp only [finSumFin, R.mul_zero]
  | succ k ih => simp only [finSumFin, ih, R.left_distrib]

theorem finSumFin_mul_right {n : Nat} (c : R) (f : Fin n → R) :
    finSumFin (fun i => f i * c) = finSumFin f * c := by
  induction n with
  | zero => simp only [finSumFin, R.zero_mul]
  | succ k ih => simp only [finSumFin, ih, R.right_distrib]

theorem finSumFin_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSumFin (fun i => finSumFin (fun j => f i j)) =
    finSumFin (fun j => finSumFin (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSumFin, finSumFin_zero]
  | succ k ih => simp only [finSumFin, ih, finSumFin_add]

theorem finSumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSumFin f = finSumFin g := by
  congr 1; exact funext h

theorem finSumFin_le {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    finSumFin f ≤ finSumFin g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [finSumFin]
    exact R.add_le_add (ih (fun i => h ⟨i.val, by omega⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSumFin_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumFin f := by
  rw [← finSumFin_zero n]; exact finSumFin_le h

theorem finSumFin_abs_le {n : Nat} (f : Fin n → R) :
    R.abs (finSumFin f) ≤ finSumFin (fun i => R.abs (f i)) := by
  induction n with
  | zero => simp only [finSumFin, R.abs_zero]; exact R.le_refl 0
  | succ k ih =>
    simp only [finSumFin]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add (ih _) (R.le_refl _))

theorem finSumFin_single {n : Nat} (k : Fin n) (v : R) :
    finSumFin (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact absurd k.isLt (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [finSumFin]
    by_cases hk : k.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hne, ↓reduceIte, R.add_zero]
      have hcongr : (fun i : Fin m => if (⟨i.val, by omega⟩ : Fin (m + 1)) = k then v else 0) =
                    (fun i : Fin m => if i = ⟨k.val, hk⟩ then v else 0) :=
        funext fun i => by
          by_cases h : i.val = k.val
          · have h2 : i = ⟨k.val, hk⟩ := Fin.ext h
            simp only [h2, ↓reduceIte]
          · have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ k := fun heq => h (congrArg Fin.val heq)
            have h2 : i ≠ ⟨k.val, hk⟩ := fun heq => h (congrArg Fin.val heq)
            simp only [h1, h2, ↓reduceIte]
      rw [hcongr]; exact ih ⟨k.val, hk⟩
    · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; have hlt := k.isLt; dsimp only; omega
      subst hkeq
      have hzero : (fun i : Fin m => if (⟨i.val, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then v else 0) =
                   (fun _ => 0) :=
        funext fun i => by
          have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne]
      rw [hzero, finSumFin_zero, R.zero_add]; simp

/-- Determinant via Laplace expansion along row 0. -/
def det : ∀ {n : Nat}, (Fin n → Fin n → R) → R
  | 0, _ => 1
  | n + 1, A => finSumFin (fun j : Fin (n + 1) =>
      altSign j.val * A ⟨0, Nat.zero_lt_succ n⟩ j * det (minor A ⟨0, Nat.zero_lt_succ n⟩ j))

theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  unfold altSign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, R.one_mul]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab, R.one_mul]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab, R.mul_one]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, R.neg_mul, R.mul_neg, R.one_mul, R.neg_neg]

theorem altSign_mul_self (a : Nat) : altSign a * altSign a = 1 := by
  rw [← altSign_add]; unfold altSign
  have h : (a + a) % 2 = 0 := by omega
  simp only [h, ↓reduceIte]

theorem deleteIdx_comm {n : Nat} (a b : Fin (n + 2)) (hab : a.val < b.val) (i : Fin n) :
    deleteIdx b (deleteIdx ⟨a.val, by omega⟩ i) = deleteIdx a (deleteIdx ⟨b.val - 1, by omega⟩ i) := by
  apply Fin.ext
  unfold deleteIdx
  by_cases h1 : i.val < a.val
  · have h2 : i.val < b.val := by omega
    have h3 : i.val < b.val - 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : i.val + 1 < b.val
    · have h3 : i.val < b.val - 1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(i.val < b.val - 1) := by omega
      have h4 : ¬(i.val + 1 < a.val) := by omega
      simp [h1, h2, h3, h4]

theorem finSumFin_split_delete {n : Nat} (r : Fin (n + 1)) (f : Fin (n + 1) → R) :
    finSumFin f = f r + finSumFin (fun i : Fin n => f (deleteIdx r i)) := by
  induction n with
  | zero =>
    have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hr0; simp only [finSumFin, R.zero_add, R.add_zero]
  | succ m ih =>
    by_cases hr : r.val = m + 1
    · have hreq : r = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hr
      subst hreq
      have hcongr : (fun i : Fin (m + 1) => f (deleteIdx ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i)) =
                    (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩) :=
        funext fun i => by
          congr 1; apply Fin.ext; unfold deleteIdx; simp [i.isLt]
      rw [hcongr]; simp only [finSumFin, R.add_comm]
    · have hrl : r.val < m + 1 := by omega
      let r' : Fin (m + 1) := ⟨r.val, hrl⟩
      have hih := ih r' (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩)
      have hlast : deleteIdx r ⟨m, Nat.lt_succ_self m⟩ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext; unfold deleteIdx; have : ¬(m < r.val) := by omega
        simp [this]
      have hinit : (fun i : Fin m => f (deleteIdx r ⟨i.val, by omega⟩)) =
                   (fun i : Fin m => f ⟨(deleteIdx r' i).val, by omega⟩) :=
        funext fun i => by
          congr 1; apply Fin.ext; unfold deleteIdx
          by_cases hi : i.val < r.val <;> simp [r', hi]
      have hlhs : finSumFin f = finSumFin (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      have hrhs : finSumFin (fun i : Fin (m + 1) => f (deleteIdx r i)) =
                  finSumFin (fun i : Fin m => f (deleteIdx r ⟨i.val, by omega⟩)) + f (deleteIdx r ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [hlhs, hrhs, hih, hlast, hinit, R.add_assoc]

/-- Swapping rows `0` and `1` negates `det` (base of alternating property). -/
def swapRow {n : Nat} (A : Fin n → Fin n → R) (r s : Fin n) : Fin n → Fin n → R :=
  fun i j => if i = r then A s j else if i = s then A r j else A i j

theorem det_swap_zero_one {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → R) :
    det (swapRow A ⟨0, by omega⟩ ⟨1, by omega⟩) = -det A := by
  -- Expand both sides along row 0, then along row 1 (which is row 0 of the minor)!
  -- det A = ∑_j ∑_{k ≠ j} (-1)^(j + pos(k)) A_{0,j} A_{1,k} det(M_{01, jk})
  -- Swapping row 0 and row 1 swaps j and k, flipping (-1) since pos(k) vs pos(j) differs by 1!
  have hexpand2 : ∀ (M : Fin (n + 2) → Fin (n + 2) → R),
      det M = finSumFin (fun j : Fin (n + 2) =>
        finSumFin (fun k : Fin (n + 1) =>
          altSign j.val * altSign k.val * M ⟨0, by omega⟩ j * M ⟨1, by omega⟩ (deleteIdx j k) *
          det (minor (minor M ⟨0, by omega⟩ j) ⟨0, by omega⟩ k))) := by
    intro M
    have hd1 : det M = finSumFin (fun j : Fin (n + 2) =>
        altSign j.val * M ⟨0, by omega⟩ j * det (minor M ⟨0, by omega⟩ j)) := rfl
    rw [hd1]
    apply finSumFin_congr; intro j
    have hd2 : det (minor M ⟨0, by omega⟩ j) = finSumFin (fun k : Fin (n + 1) =>
        altSign k.val * minor M ⟨0, by omega⟩ j ⟨0, by omega⟩ k *
        det (minor (minor M ⟨0, by omega⟩ j) ⟨0, by omega⟩ k)) := rfl
    rw [hd2, ← finSumFin_mul_left]
    apply finSumFin_congr; intro k
    have hm1 : minor M ⟨0, by omega⟩ j ⟨0, by omega⟩ k = M ⟨1, by omega⟩ (deleteIdx j k) := by
      unfold minor deleteIdx; simp
    rw [hm1]
    have h4 : ∀ a b c d e : R, (a * b) * (c * d * e) = a * c * b * d * e := fun a b c d e => by
      rw [← R.mul_assoc, ← R.mul_assoc, R.mul_assoc a b c, R.mul_comm b c, ← R.mul_assoc]
    exact h4 _ _ _ _ _
  rw [hexpand2 (swapRow A ⟨0, by omega⟩ ⟨1, by omega⟩), hexpand2 A]
  -- For any j : Fin (n+2) and k : Fin (n+1), let k' = deleteIdx j k : Fin (n+2) (so k' ≠ j).
  -- Re-index the double sum over all pairs (j, k') with j ≠ k'!
  have hreindex : ∀ (f : Fin (n + 2) → Fin (n + 2) → R), (∀ j, f j j = 0) →
      finSumFin (fun j : Fin (n + 2) => finSumFin (fun k : Fin (n + 1) => f j (deleteIdx j k))) =
      finSumFin (fun j : Fin (n + 2) => finSumFin (fun k' : Fin (n + 2) => f j k')) := by
    intro f hf0
    apply finSumFin_congr; intro j
    rw [finSumFin_split_delete j (f j), hf0 j, R.zero_add]
  let term (M : Fin (n + 2) → Fin (n + 2) → R) (j k' : Fin (n + 2)) : R :=
    if h : j = k' then 0
    else if hlt : j.val < k'.val then
      altSign j.val * altSign (k'.val - 1) * M ⟨0, by omega⟩ j * M ⟨1, by omega⟩ k' *
      det (minor (minor M ⟨0, by omega⟩ j) ⟨0, by omega⟩ ⟨k'.val - 1, by omega⟩)
    else
      altSign j.val * altSign k'.val * M ⟨0, by omega⟩ j * M ⟨1, by omega⟩ k' *
      det (minor (minor M ⟨0, by omega⟩ j) ⟨0, by omega⟩ ⟨k'.val, by omega⟩)
  have hterm_eq : ∀ (M : Fin (n + 2) → Fin (n + 2) → R) (j : Fin (n + 2)) (k : Fin (n + 1)),
      altSign j.val * altSign k.val * M ⟨0, by omega⟩ j * M ⟨1, by omega⟩ (deleteIdx j k) *
      det (minor (minor M ⟨0, by omega⟩ j) ⟨0, by omega⟩ k) = term M j (deleteIdx j k) := by
    intro M j k
    unfold term
    have hne : j ≠ deleteIdx j k := by
      intro heq; have hv := congrArg Fin.val heq; unfold deleteIdx at hv
      by_cases h : k.val < j.val <;> simp [h] at hv <;> omega
    simp only [hne, ↓reduceDIte]
    by_cases h : k.val < j.val
    · have hdk : (deleteIdx j k).val = k.val := by unfold deleteIdx; simp [h]
      have hnotlt : ¬(j.val < (deleteIdx j k).val) := by omega
      simp only [hnotlt, ↓reduceDIte]
      simp only [hdk]
    · have hdk : (deleteIdx j k).val = k.val + 1 := by unfold deleteIdx; simp [h]
      have hlt : j.val < (deleteIdx j k).val := by omega
      simp only [hlt, ↓reduceDIte]
      have hsub : (deleteIdx j k).val - 1 = k.val := by omega
      simp only [hsub]
  have hrewrite : ∀ (M : Fin (n + 2) → Fin (n + 2) → R),
      finSumFin (fun j : Fin (n + 2) => finSumFin (fun k : Fin (n + 1) =>
        altSign j.val * altSign k.val * M ⟨0, by omega⟩ j * M ⟨1, by omega⟩ (deleteIdx j k) *
        det (minor (minor M ⟨0, by omega⟩ j) ⟨0, by omega⟩ k))) =
      finSumFin (fun j : Fin (n + 2) => finSumFin (fun k' : Fin (n + 2) => term M j k')) := by
    intro M
    calc _ = finSumFin (fun j => finSumFin (fun k => term M j (deleteIdx j k))) :=
            finSumFin_congr fun j => finSumFin_congr fun k => hterm_eq M j k
      _ = _ := hreindex (term M) (fun j => by unfold term; simp)
  rw [hrewrite, hrewrite, finSumFin_swap (term A), ← finSumFin_neg]
  apply finSumFin_congr; intro j
  rw [← finSumFin_neg]
  apply finSumFin_congr; intro k'
  -- Show term (swapRow A 0 1) j k' = -term A k' j!
  unfold term
  by_cases hjk : j = k'
  · subst hjk; simp [R.neg_zero]
  · have hkj : k' ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceDIte]
    have hsw0 : swapRow A ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ j = A ⟨1, by omega⟩ j := by
      unfold swapRow; simp
    have hsw1 : swapRow A ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ k' = A ⟨0, by omega⟩ k' := by
      unfold swapRow; simp
    have hmin_eq : ∀ (r1 r2 : Fin (n + 2)) (c1 c2 : Fin (n + 1)),
        (∀ x : Fin n, deleteIdx r1 (deleteIdx c1 x) = deleteIdx r2 (deleteIdx c2 x)) →
        minor (minor (swapRow A ⟨0, by omega⟩ ⟨1, by omega⟩) ⟨0, by omega⟩ r1) ⟨0, by omega⟩ c1 =
        minor (minor A ⟨0, by omega⟩ r2) ⟨0, by omega⟩ c2 := by
      intro r1 r2 c1 c2 hcol
      funext i l
      unfold minor
      have hrow : deleteIdx (⟨0, by omega⟩ : Fin (n + 2)) (deleteIdx (⟨0, by omega⟩ : Fin (n + 1)) i) =
                  ⟨i.val + 2, by omega⟩ := by
        apply Fin.ext; unfold deleteIdx; simp
      rw [hrow, hcol l]
      unfold swapRow
      have hne0 : (⟨i.val + 2, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hne1 : (⟨i.val + 2, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hne0, hne1, ↓reduceIte]
    by_cases hlt : j.val < k'.val
    · have hnotlt : ¬(k'.val < j.val) := by omega
      simp only [hlt, hnotlt, ↓reduceDIte, hsw0, hsw1]
      have hm := hmin_eq j k' ⟨k'.val - 1, by omega⟩ ⟨j.val, by omega⟩
        (fun x => (deleteIdx_comm j k' hlt x).symm)
      rw [hm]
      have hsign : altSign j.val * altSign (k'.val - 1) = -(altSign k'.val * altSign j.val) := by
        have h1 : altSign k'.val = -altSign (k'.val - 1) := by
          have hk : (k'.val - 1) + 1 = k'.val := by omega
          calc altSign k'.val = altSign ((k'.val - 1) + 1) := by rw [hk]
            _ = -altSign (k'.val - 1) := altSign_succ _
        rw [h1, R.neg_mul, R.neg_neg, R.mul_comm]
      rw [hsign, R.neg_mul, R.neg_mul, R.neg_mul]
      congr 1; congr 1
      rw [R.mul_assoc (altSign k'.val * altSign j.val), R.mul_comm (A ⟨1, by omega⟩ j), ← R.mul_assoc]
    · have hlt' : k'.val < j.val := by omega
      simp only [hlt, hlt', ↓reduceDIte, hsw0, hsw1]
      have hm := hmin_eq j k' ⟨k'.val, by omega⟩ ⟨j.val - 1, by omega⟩
        (fun x => deleteIdx_comm k' j hlt' x)
      rw [hm]
      have hsign : altSign j.val * altSign k'.val = -(altSign k'.val * altSign (j.val - 1)) := by
        have h1 : altSign j.val = -altSign (j.val - 1) := by
          have hj : (j.val - 1) + 1 = j.val := by omega
          calc altSign j.val = altSign ((j.val - 1) + 1) := by rw [hj]
            _ = -altSign (j.val - 1) := altSign_succ _
        rw [h1, R.neg_mul, R.mul_comm]
      rw [hsign, R.neg_mul, R.neg_mul, R.neg_mul]
      congr 1; congr 1
      rw [R.mul_assoc (altSign k'.val * altSign (j.val - 1)), R.mul_comm (A ⟨1, by omega⟩ j), ← R.mul_assoc]

/-- Swapping adjacent rows `r` and `r + 1` negates `det`. -/
theorem det_swap_adj : ∀ {n : Nat} (r : Fin (n + 1)) (A : Fin (n + 2) → Fin (n + 2) → R),
    det (swapRow A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) = -det A
  | 0, r, A => by
    have hr0 : r.val = 0 := by have := r.isLt; omega
    have h1 : (⟨r.val, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have h2 : (⟨r.val + 1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h1, h2]; exact det_swap_zero_one A
  | n + 1, r, A => by
    by_cases hr0 : r.val = 0
    · have h1 : (⟨r.val, by omega⟩ : Fin (n + 3)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨r.val + 1, by omega⟩ : Fin (n + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2]; exact det_swap_zero_one A
    · have hd1 : det (swapRow A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) =
          finSumFin (fun j : Fin (n + 3) =>
            altSign j.val * swapRow A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩ j *
            det (minor (swapRow A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) ⟨0, by omega⟩ j)) := rfl
      have hd2 : det A = finSumFin (fun j : Fin (n + 3) =>
            altSign j.val * A ⟨0, by omega⟩ j * det (minor A ⟨0, by omega⟩ j)) := rfl
      rw [hd1, hd2, ← finSumFin_neg]
      apply finSumFin_congr; intro j
      have hrow0 : swapRow A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩ j = A ⟨0, by omega⟩ j := by
        unfold swapRow
        have hne1 : (⟨0, by omega⟩ : Fin (n + 3)) ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have hne2 : (⟨0, by omega⟩ : Fin (n + 3)) ≠ ⟨r.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp only [hne1, hne2, ↓reduceIte]
      have hmin : minor (swapRow A ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) ⟨0, by omega⟩ j =
                  swapRow (minor A ⟨0, by omega⟩ j) ⟨r.val - 1, by omega⟩ ⟨(r.val - 1) + 1, by omega⟩ := by
        funext i l; unfold minor swapRow deleteIdx
        have h0lt : ¬(i.val < 0) := by omega
        simp only [h0lt, ↓reduceIte]
        by_cases h1 : i.val = r.val - 1
        · have hb : i = ⟨r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hb]
          have ha : (⟨r.val - 1 + 1, by omega⟩ : Fin (n + 3)) = ⟨r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hc : (⟨(r.val - 1) + 1 + 1, by omega⟩ : Fin (n + 3)) = ⟨r.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h0r : ¬((r.val - 1) + 1 < 0) := by omega
          simp only [ha, ↓reduceIte, h0r, hc]
        · by_cases h2 : i.val = (r.val - 1) + 1
          · have hb2 : i = ⟨(r.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hb2]
            have ha1 : (⟨r.val + 1, by omega⟩ : Fin (n + 3)) ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have ha2 : (⟨(r.val - 1) + 1 + 1, by omega⟩ : Fin (n + 3)) = ⟨r.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hb1 : (⟨(r.val - 1) + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨r.val - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hc : (⟨(r.val - 1) + 1, by omega⟩ : Fin (n + 3)) = ⟨r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            have h0r : ¬(r.val - 1 < 0) := by omega
            simp only [ha2, ha1, hb1, ↓reduceIte, h0r, hc]
          · have ha1 : (⟨i.val + 1, by omega⟩ : Fin (n + 3)) ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have ha2 : (⟨i.val + 1, by omega⟩ : Fin (n + 3)) ≠ ⟨r.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hb1 : i ≠ ⟨r.val - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hb2 : i ≠ ⟨(r.val - 1) + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
            simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
      rw [hrow0, hmin, det_swap_adj ⟨r.val - 1, by omega⟩ (minor A ⟨0, by omega⟩ j), R.mul_neg]

/-- Move row `r` to row `0`, shifting rows `0..r-1` down by 1. -/
def moveRowToZero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (r : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → R :=
  fun i j => if h : i.val = 0 then A r j else A (deleteIdx r ⟨i.val - 1, by have := i.isLt; omega⟩) j

theorem det_moveRowToZero {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (r : Fin (n + 1)) :
    det (moveRowToZero A r) = altSign r.val * det A := by
  suffices h : ∀ (k : Nat) (hk : k < n + 1) (B : Fin (n + 1) → Fin (n + 1) → R),
      det (moveRowToZero B ⟨k, hk⟩) = altSign k * det B from h r.val r.isLt A
  intro k
  induction k with
  | zero =>
    intro hk B
    have heq : moveRowToZero B ⟨0, hk⟩ = B := by
      funext i j; unfold moveRowToZero deleteIdx
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
        simp only [↓reduceDIte, hi0]
      · have h1 : ¬(i.val - 1 < 0) := by omega
        have h2 : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp only; omega)
        simp only [hi, ↓reduceDIte, h1, ↓reduceIte, h2]
    rw [heq]; unfold altSign; simp [R.one_mul]
  | succ m ih =>
    intro hk B
    cases n with
    | zero => omega
    | succ n' =>
      let B' := swapRow B ⟨m, by omega⟩ ⟨m + 1, hk⟩
      have hmove : moveRowToZero B' ⟨m, by omega⟩ = moveRowToZero B ⟨m + 1, hk⟩ := by
        funext i j; unfold moveRowToZero B' swapRow deleteIdx
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, ↓reduceIte]
        · simp only [hi, ↓reduceDIte]
          by_cases hlt : i.val - 1 < m
          · have hlt2 : i.val - 1 < m + 1 := by omega
            have hne1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n' + 2)) ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hne2 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n' + 2)) ≠ ⟨m + 1, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp only [hlt, hlt2, hne1, hne2, ↓reduceIte]
          · by_cases heqm : i.val - 1 = m
            · have hlt2 : i.val - 1 < m + 1 := by omega
              have h2 : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (n' + 2)) = ⟨m + 1, hk⟩ := Fin.ext (by dsimp only; omega)
              have h3 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n' + 2)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hne : (⟨m + 1, hk⟩ : Fin (n' + 2)) ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              simp only [hlt, hlt2, h2, h3, hne, ↓reduceIte]
            · have hnot2 : ¬(i.val - 1 < m + 1) := by omega
              have hne1 : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (n' + 2)) ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              have hne2 : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (n' + 2)) ≠ ⟨m + 1, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
              simp only [hlt, hnot2, hne1, hne2, ↓reduceIte]
      rw [← hmove, ih (by omega) B', det_swap_adj ⟨m, by omega⟩ B, R.mul_neg, altSign_succ, R.neg_mul]

/-- Laplace cofactor expansion along ANY row `r`. -/
theorem det_cofactor_row {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (r : Fin (n + 1)) :
    det A = finSumFin (fun j : Fin (n + 1) => altSign (r.val + j.val) * A r j * det (minor A r j)) := by
  have h1 := det_moveRowToZero A r
  have h2 : altSign r.val * det (moveRowToZero A r) = det A := by
    rw [h1, ← R.mul_assoc, altSign_mul_self, R.one_mul]
  rw [← h2]
  have hd : det (moveRowToZero A r) = finSumFin (fun j : Fin (n + 1) =>
      altSign j.val * moveRowToZero A r ⟨0, Nat.zero_lt_succ n⟩ j *
      det (minor (moveRowToZero A r) ⟨0, Nat.zero_lt_succ n⟩ j)) := rfl
  rw [hd, ← finSumFin_mul_left]
  apply finSumFin_congr; intro j
  have hm0 : moveRowToZero A r ⟨0, Nat.zero_lt_succ n⟩ j = A r j := by
    unfold moveRowToZero; simp
  have hmin : minor (moveRowToZero A r) ⟨0, Nat.zero_lt_succ n⟩ j = minor A r j := by
    funext i l; unfold minor moveRowToZero deleteIdx; simp
  rw [hm0, hmin, altSign_add, ← R.mul_assoc, ← R.mul_assoc]

/-- If two distinct rows of `A` are equal, then `det A = 0`. -/
theorem det_eq_zero_of_eq_rows {n : Nat} (A : Fin n → Fin n → R) (r s : Fin n)
    (hrs : r ≠ s) (heq : ∀ j, A r j = A s j) : det A = 0 := by
  cases n with
  | zero => exact absurd r.isLt (Nat.not_lt_zero _)
  | succ m =>
    cases m with
    | zero => exact absurd (Fin.ext (by omega : r.val = s.val)) hrs
    | succ k =>
      -- Move r to row 0, then move s' (where s landed) to row 1; rows 0 and 1 are equal!
      let B := moveRowToZero A r
      -- Find index s' > 0 where row s landed in B
      have hs_ex : ∃ s' : Fin (k + 2), 0 < s'.val ∧ ∀ j, B s' j = B ⟨0, by omega⟩ j := by
        by_cases hlt : s.val < r.val
        · refine ⟨⟨s.val + 1, by have := r.isLt; omega⟩, by dsimp only; omega, fun j => ?_⟩
          unfold B moveRowToZero deleteIdx
          have h1 : s.val + 1 ≠ 0 := by omega
          simp only [h1, ↓reduceDIte, Nat.add_sub_cancel, hlt, ↓reduceIte]
          exact (heq j).symm
        · have hgt : r.val < s.val := by
            have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
            omega
          refine ⟨⟨s.val, s.isLt⟩, by dsimp only; omega, fun j => ?_⟩
          unfold B moveRowToZero deleteIdx
          have h1 : s.val ≠ 0 := by omega
          have h2 : ¬(s.val - 1 < r.val) := by omega
          have h3 : (⟨s.val - 1 + 1, by have := s.isLt; omega⟩ : Fin (k + 2)) = s := Fin.ext (by dsimp only; omega)
          simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
          exact (heq j).symm
      obtain ⟨s', hs'pos, hs'eq⟩ := hs_ex
      have hzeroB : ∀ (d : Nat) (M : Fin (k + 2) → Fin (k + 2) → R) (hd : d + 1 < k + 2),
          (∀ j, M ⟨d + 1, hd⟩ j = M ⟨0, by omega⟩ j) → det M = 0 := by
        intro d
        induction d with
        | zero =>
          intro M _ h01
          have hsw : swapRow M ⟨0, by omega⟩ ⟨1, by omega⟩ = M := by
            funext i j; unfold swapRow
            by_cases hi0 : i = ⟨0, by omega⟩
            · rw [hi0]; simp only [↓reduceIte]; exact h01 j
            · by_cases hi1 : i = ⟨1, by omega⟩
              · rw [hi1]
                have h10 : (⟨1, by omega⟩ : Fin (k + 2)) ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                simp only [h10, ↓reduceIte]; exact (h01 j).symm
              · simp only [hi0, hi1, ↓reduceIte]
          have hneg : det M = -det M := by
            have := det_swap_zero_one M; rw [hsw] at this; exact this
          have h2 : (2 : R) * det M = 0 := by
            have h2eq : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
            calc (2 : R) * det M = det M + det M := by rw [h2eq, R.right_distrib, R.one_mul]
              _ = det M + (-det M) := by rw [← hneg]
              _ = 0 := R.add_neg_cancel _
          have h2ne : (2 : R) ≠ 0 := fun h => by
            have h02 : (0 : R) < 2 := by
              refine ⟨R.ofNat_nonneg 2, fun h0 => ?_⟩
              have h10 : (1 : R) ≤ 0 := by
                have h21 : (1 : R) ≤ 2 := R.ofQ_le_iff.mpr (Q.ofNat_le_ofNat (m := 1) (n := 2) (by omega))
                rw [← h0] at h21; exact h21
              exact (R.not_le.mpr R.zero_lt_one) h10
            exact h02.2 h.symm
          calc det M = (R.inv 2 * 2) * det M := by rw [R.inv_mul_cancel h2ne, R.one_mul]
            _ = R.inv 2 * (2 * det M) := R.mul_assoc _ _ _
            _ = R.inv 2 * 0 := by rw [h2]
            _ = 0 := R.mul_zero _
        | succ d' ih =>
          intro M hd hdeq
          let M' := swapRow M ⟨d' + 1, by omega⟩ ⟨d' + 2, hd⟩
          have h0 : det M' = 0 := ih M' (by omega) (fun j => by
            unfold M' swapRow
            have h0ne1 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨d' + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have h0ne2 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨d' + 2, hd⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp only [h0ne1, h0ne2, ↓reduceIte]
            exact hdeq j)
          have hsw := det_swap_adj ⟨d' + 1, by omega⟩ M
          have hneg0 : -det M = 0 := hsw.symm.trans h0
          rw [← R.neg_neg (det M), hneg0, R.neg_zero]
      have hB0 : det B = 0 := hzeroB (s'.val - 1) B (by have := s'.isLt; omega) (fun j => by
        have heq_idx : (⟨s'.val - 1 + 1, by have := s'.isLt; omega⟩ : Fin (k + 2)) = s' := Fin.ext (by dsimp only; omega)
        rw [heq_idx]; exact hs'eq j)
      have hA := det_moveRowToZero A r
      calc det A = (altSign r.val * altSign r.val) * det A := by rw [altSign_mul_self, R.one_mul]
        _ = altSign r.val * (altSign r.val * det A) := R.mul_assoc _ _ _
        _ = altSign r.val * det B := by rw [hA]
        _ = altSign r.val * 0 := by rw [hB0]
        _ = 0 := R.mul_zero _

/-- Cramer row orthogonality: `∑_j A_{i,j} * (-1)^(r+j) * det(minor A r j) = δ_{i,r} * det A`. -/
theorem cramer_row_ortho {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (i r : Fin (n + 1)) :
    finSumFin (fun j : Fin (n + 1) => A i j * (altSign (r.val + j.val) * det (minor A r j))) =
    if i = r then det A else 0 := by
  by_cases hir : i = r
  · subst hir; simp only [↓reduceIte]
    rw [det_cofactor_row A i]
    apply finSumFin_congr; intro j
    rw [← R.mul_assoc, R.mul_comm (A i j) (altSign (i.val + j.val))]
  · simp only [hir, ↓reduceIte]
    -- Replace row r of A with row i of A: two equal rows => det = 0!
    let B : Fin (n + 1) → Fin (n + 1) → R := fun p q => if p = r then A i q else A p q
    have hdetB : det B = 0 := det_eq_zero_of_eq_rows B i r hir (fun j => by unfold B; simp [hir])
    rw [det_cofactor_row B r] at hdetB
    rw [← hdetB]
    apply finSumFin_congr; intro j
    have hBr : B r j = A i j := by unfold B; simp
    have hminB : minor B r j = minor A r j := by
      funext p q; unfold minor B
      have hne : deleteIdx r p ≠ r := fun heq => by
        have hv := congrArg Fin.val heq; unfold deleteIdx at hv
        by_cases h : p.val < r.val <;> simp [h] at hv <;> omega
      simp [hne]
    rw [hBr, hminB, ← R.mul_assoc, R.mul_comm (A i j) (altSign (r.val + j.val))]

/-- `det (A^T) = det A`. -/
theorem det_transpose : ∀ {n : Nat} (A : Fin n → Fin n → R), det (fun i j => A j i) = det A
  | 0, _ => rfl
  | n + 1, A => by
    -- Expand det(A^T) along row 0 (= column 0 of A), and expand det(A) along each row r using det_cofactor_row?
    -- Induction: expand det(A^T) along row 0, use IH on minors, then expand each minor along row 0 = col 0!
    -- Even simpler: prove det_cofactor_col directly by induction on n using det_cofactor_row on minors!
    -- Wait: let's prove det(A^T) = det A by induction on n:
    -- LHS = ∑_i (-1)^i A_{i,0} det((minor A i 0)^T) = ∑_i (-1)^i A_{i,0} det(minor A i 0).
    -- On RHS, det A = ∑_j (-1)^j A_{0,j} det(minor A 0 j).
    -- For n = 0 (1x1): both are A 0 0!
    -- For n = m + 1 (size m+2):
    --   LHS = A_{0,0} det(minor A 0 0) + ∑_{i ≥ 1} (-1)^i A_{i,0} det(minor A i 0).
    --   Expand det(minor A i 0) along row 0 (= row 0 of A without col 0), and expand det(minor A 0 j) along col 0!
    cases n with
    | zero => rfl
    | succ m =>
      have hlhs : det (fun i j => A j i) =
          A ⟨0, by omega⟩ ⟨0, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨0, by omega⟩) +
          finSumFin (fun i : Fin (m + 1) =>
            altSign (i.val + 1) * A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ * det (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)) := by
        have hd : det (fun i j => A j i) = finSumFin (fun i : Fin (m + 2) =>
            altSign i.val * A i ⟨0, by omega⟩ * det (minor (fun p q => A q p) ⟨0, by omega⟩ i)) := rfl
        rw [hd, finSumFin_split_delete ⟨0, by omega⟩]
        congr 1
        · have hmin0 : minor (fun p q => A q p) ⟨0, by omega⟩ ⟨0, by omega⟩ =
                       fun p q => minor A ⟨0, by omega⟩ ⟨0, by omega⟩ q p := rfl
          rw [hmin0, det_transpose (minor A ⟨0, by omega⟩ ⟨0, by omega⟩)]
          unfold altSign; simp [R.one_mul]
        · apply finSumFin_congr; intro i
          have hd0 : deleteIdx (⟨0, by omega⟩ : Fin (m + 2)) i = ⟨i.val + 1, by omega⟩ := by
            apply Fin.ext; unfold deleteIdx; simp
          rw [hd0]
          have hmin : minor (fun p q => A q p) ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ =
                      fun p q => minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ q p := rfl
          rw [hmin, det_transpose (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)]
      have hrhs : det A =
          A ⟨0, by omega⟩ ⟨0, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨0, by omega⟩) +
          finSumFin (fun j : Fin (m + 1) =>
            altSign (j.val + 1) * A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)) := by
        have hd : det A = finSumFin (fun j : Fin (m + 2) =>
            altSign j.val * A ⟨0, by omega⟩ j * det (minor A ⟨0, by omega⟩ j)) := rfl
        rw [hd, finSumFin_split_delete ⟨0, by omega⟩]
        have ht1 : altSign (⟨0, by omega⟩ : Fin (m + 2)).val * A ⟨0, by omega⟩ ⟨0, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨0, by omega⟩) =
                   A ⟨0, by omega⟩ ⟨0, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨0, by omega⟩) := by
          unfold altSign; simp [R.one_mul]
        have ht2 : finSumFin (fun j : Fin (m + 1) =>
            altSign (deleteIdx (⟨0, by omega⟩ : Fin (m + 2)) j).val * A ⟨0, by omega⟩ (deleteIdx ⟨0, by omega⟩ j) *
            det (minor A ⟨0, by omega⟩ (deleteIdx ⟨0, by omega⟩ j))) =
          finSumFin (fun j : Fin (m + 1) =>
            altSign (j.val + 1) * A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)) := by
          apply finSumFin_congr; intro j
          have hd0 : deleteIdx (⟨0, by omega⟩ : Fin (m + 2)) j = ⟨j.val + 1, by omega⟩ := by
            apply Fin.ext; unfold deleteIdx; simp
          rw [hd0]
        rw [ht1, ht2]
      rw [hlhs, hrhs]; congr 1
      have hexpL : finSumFin (fun i : Fin (m + 1) =>
            altSign (i.val + 1) * A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ * det (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)) =
          finSumFin (fun i : Fin (m + 1) => finSumFin (fun j : Fin (m + 1) =>
            altSign (i.val + 1) * altSign j.val * A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
            A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ *
            det (minor (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) ⟨0, by omega⟩ j))) := by
        apply finSumFin_congr; intro i
        have hd : det (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) =
            finSumFin (fun j : Fin (m + 1) =>
              altSign j.val * minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ j *
              det (minor (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) ⟨0, by omega⟩ j)) := rfl
        rw [hd, ← finSumFin_mul_left]
        apply finSumFin_congr; intro j
        have hm0 : minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ j =
                   A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ := by
          unfold minor deleteIdx; simp
        rw [hm0]
        have h4 : ∀ a b c d e : R, (a * b) * (c * d * e) = a * c * b * d * e := fun a b c d e => by
          rw [← R.mul_assoc, ← R.mul_assoc, R.mul_assoc a b c, R.mul_comm b c, ← R.mul_assoc]
        exact h4 _ _ _ _ _
      have hexpR : finSumFin (fun j : Fin (m + 1) =>
            altSign (j.val + 1) * A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ * det (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)) =
          finSumFin (fun j : Fin (m + 1) => finSumFin (fun i : Fin (m + 1) =>
            altSign (j.val + 1) * altSign i.val * A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ *
            A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
            det (minor (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) i ⟨0, by omega⟩))) := by
        apply finSumFin_congr; intro j
        rw [← det_transpose (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩)]
        have hd : det (fun p q => minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ q p) =
            finSumFin (fun i : Fin (m + 1) =>
              altSign i.val * minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ i ⟨0, by omega⟩ *
              det (minor (fun p q => minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ q p) ⟨0, by omega⟩ i)) := rfl
        rw [hd, ← finSumFin_mul_left]
        apply finSumFin_congr; intro i
        have hm0 : minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ i ⟨0, by omega⟩ =
                   A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ := by
          unfold minor deleteIdx; simp
        have hminT : minor (fun p q => minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ q p) ⟨0, by omega⟩ i =
                     fun p q => minor (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) i ⟨0, by omega⟩ q p := rfl
        rw [hm0, hminT, det_transpose (minor (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) i ⟨0, by omega⟩)]
        have h4 : ∀ a b c d e : R, (a * b) * (c * d * e) = a * c * b * d * e := fun a b c d e => by
          rw [← R.mul_assoc, ← R.mul_assoc, R.mul_assoc a b c, R.mul_comm b c, ← R.mul_assoc]
        exact h4 _ _ _ _ _
      rw [hexpL, hexpR, finSumFin_swap]
      apply finSumFin_congr; intro j
      apply finSumFin_congr; intro i
      have hmin_eq : minor (minor A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) ⟨0, by omega⟩ j =
                     minor (minor A ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩) i ⟨0, by omega⟩ := by
        funext p q; unfold minor
        have hr : deleteIdx (⟨i.val + 1, by omega⟩ : Fin (m + 2)) (deleteIdx (⟨0, by omega⟩ : Fin (m + 1)) p) =
                  deleteIdx (⟨0, by omega⟩ : Fin (m + 2)) (deleteIdx i p) := by
          apply Fin.ext; unfold deleteIdx; by_cases hp : p.val < i.val <;> simp [hp] <;> omega
        have hc : deleteIdx (⟨0, by omega⟩ : Fin (m + 2)) (deleteIdx j q) =
                  deleteIdx (⟨j.val + 1, by omega⟩ : Fin (m + 2)) (deleteIdx (⟨0, by omega⟩ : Fin (m + 1)) q) := by
          apply Fin.ext; unfold deleteIdx; by_cases hq : q.val < j.val <;> simp [hq] <;> omega
        rw [hr, hc]
      rw [hmin_eq]
      have hsign : altSign (i.val + 1) * altSign j.val = altSign (j.val + 1) * altSign i.val := by
        rw [← altSign_add, ← altSign_add]; congr 1; omega
      rw [hsign]
      congr 1
      rw [R.mul_assoc (altSign (j.val + 1) * altSign i.val), R.mul_comm (A ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩), ← R.mul_assoc]

/-- Cramer column orthogonality: `∑_i (-1)^(i+c) * det(minor A i c) * A_{i,j} = δ_{c,j} * det A`. -/
theorem cramer_col_ortho {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → R) (c j : Fin (n + 1)) :
    finSumFin (fun i : Fin (n + 1) => (altSign (i.val + c.val) * det (minor A i c)) * A i j) =
    if j = c then det A else 0 := by
  have h := cramer_row_ortho (fun p q => A q p) j c
  rw [det_transpose A] at h
  rw [← h]
  apply finSumFin_congr; intro i
  have hmin : minor (fun p q => A q p) c i = fun p q => minor A i c q p := rfl
  rw [hmin, det_transpose (minor A i c), R.mul_comm (A i j), Nat.add_comm i.val c.val]

/-! ### Total Positivity Definitions (Definitions 1.1 & 2.1 of Gröchenig 2026) and Theorem 1.4 -/

def StrictlyInc {k n : Nat} (f : Fin k → Fin n) : Prop :=
  ∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val

def StrictlyIncZ {k : Nat} (f : Fin k → Int) : Prop :=
  ∀ i j : Fin k, i.val < j.val → f i < f j

def IsFinTP {m n : Nat} (A : Fin m → Fin n → R) : Prop :=
  ∀ (k : Nat) (r : Fin k → Fin m) (c : Fin k → Fin n),
    StrictlyInc r → StrictlyInc c → 0 ≤ det (fun i j => A (r i) (c j))

def IsFinSTP {m n : Nat} (A : Fin m → Fin n → R) : Prop :=
  ∀ (k : Nat) (r : Fin k → Fin m) (c : Fin k → Fin n),
    StrictlyInc r → StrictlyInc c → 0 < det (fun i j => A (r i) (c j))

def IsInfTP (A : Int → Int → R) : Prop :=
  ∀ (k : Nat) (r c : Fin k → Int),
    StrictlyIncZ r → StrictlyIncZ c → 0 ≤ det (fun i j => A (r i) (c j))

theorem isFinTP_transpose {m n : Nat} {A : Fin m → Fin n → R} (hA : IsFinTP A) :
    IsFinTP (fun j i => A i j) := fun k r c hr hc => by
  have heq : det (fun i j => A (c j) (r i)) = det (fun i j => A (c i) (r j)) :=
    det_transpose (fun i j => A (c i) (r j))
  change 0 ≤ det (fun i j => A (c j) (r i))
  rw [heq]; exact hA k c r hc hr

theorem isInfTP_transpose {A : Int → Int → R} (hA : IsInfTP A) :
    IsInfTP (MatTranspose A) := fun k r c hr hc => by
  have heq : det (fun i j => A (c j) (r i)) = det (fun i j => A (c i) (r j)) :=
    det_transpose (fun i j => A (c i) (r j))
  change 0 ≤ det (fun i j => A (c j) (r i))
  rw [heq]; exact hA k c r hc hr

/-- Theorem 1.4 (Finite de Boor's Lemma, Quantitative Inverse Bound):
    If `B` is an `n × n` totally positive matrix with `det B > 0`, and `x` satisfies
    `(-1)^i (B x)_i ≥ δ > 0` with `|x_j| ≤ M`, then `B` has an explicit checkerboard inverse
    `B_inv` (`(-1)^(i+j) B_inv i j ≥ 0`) with `‖B_inv‖_{∞→∞} ≤ M / δ`. -/
theorem finite_de_boor_inverse_bound {n : Nat} (B : Fin (n + 1) → Fin (n + 1) → R)
    (hTP : IsFinTP B) (hdet : 0 < det B)
    (x : Fin (n + 1) → R) (M δ : R)
    (hx : ∀ j, R.abs (x j) ≤ M)
    (halt : ∀ i : Fin (n + 1), δ ≤ altSign i.val * finSumFin (fun j => B i j * x j)) :
    ∃ Binv : Fin (n + 1) → Fin (n + 1) → R,
      (∀ i j, 0 ≤ altSign (i.val + j.val) * Binv i j) ∧
      (∀ i k, finSumFin (fun j => B i j * Binv j k) = if i = k then 1 else 0) ∧
      (∀ i k, finSumFin (fun j => Binv i j * B j k) = if i = k then 1 else 0) ∧
      (∀ i, finSumFin (fun j => R.abs (Binv i j)) * δ ≤ M) := by
  let Binv : Fin (n + 1) → Fin (n + 1) → R :=
    fun i j => R.inv (det B) * (altSign (j.val + i.val) * det (minor B j i))
  have hdet_ne : det B ≠ 0 := hdet.2.symm
  have hinv_pos : 0 < R.inv (det B) := R.inv_pos hdet
  have hmin_nonneg : ∀ r c : Fin (n + 1), 0 ≤ det (minor B r c) := fun r c => by
    have hinc : ∀ (p : Fin (n + 1)), StrictlyInc (deleteIdx p) := fun p a b hab => by
      unfold deleteIdx; by_cases h1 : a.val < p.val <;> by_cases h2 : b.val < p.val <;> simp [h1, h2] <;> omega
    exact hTP n (deleteIdx r) (deleteIdx c) (hinc r) (hinc c)
  have hcheck : ∀ i j, 0 ≤ altSign (i.val + j.val) * Binv i j := fun i j => by
    dsimp only [Binv]
    rw [Nat.add_comm j.val i.val, ← R.mul_assoc, R.mul_comm (altSign (i.val + j.val)) (R.inv (det B)),
        R.mul_assoc (R.inv (det B)), ← R.mul_assoc (altSign _), altSign_mul_self, R.one_mul]
    exact R.mul_nonneg hinv_pos.1 (hmin_nonneg j i)
  have hright : ∀ i k, finSumFin (fun j => B i j * Binv j k) = if i = k then 1 else 0 := fun i k => by
    have heq : (fun j => B i j * Binv j k) =
               (fun j => R.inv (det B) * (B i j * (altSign (k.val + j.val) * det (minor B k j)))) :=
      funext fun j => by
        dsimp only [Binv]
        rw [← R.mul_assoc, R.mul_comm (B i j) (R.inv (det B)), R.mul_assoc]
    rw [heq, finSumFin_mul_left, cramer_row_ortho B i k]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte, R.inv_mul_cancel hdet_ne]
    · simp only [hik, ↓reduceIte, R.mul_zero]
  have hleft : ∀ i k, finSumFin (fun j => Binv i j * B j k) = if i = k then 1 else 0 := fun i k => by
    have heq : (fun j => Binv i j * B j k) =
               (fun j => R.inv (det B) * ((altSign (j.val + i.val) * det (minor B j i)) * B j k)) :=
      funext fun j => by dsimp only [Binv]; rw [R.mul_assoc]
    rw [heq, finSumFin_mul_left, cramer_col_ortho B i k]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]; exact R.inv_mul_cancel hdet_ne
    · have hki : k ≠ i := Ne.symm hik
      simp only [hik, hki, ↓reduceIte, R.mul_zero]
  refine ⟨Binv, hcheck, hright, hleft, fun i => ?_⟩
  -- For each row i:
  -- ∑_j |Binv i j| * δ = ∑_j (altSign (i+j) * Binv i j) * δ
  -- ≤ ∑_j (altSign (i+j) * Binv i j) * (altSign j * (Bx)_j)
  -- = altSign i * ∑_j Binv i j * (Bx)_j = altSign i * x_i ≤ |x_i| ≤ M!
  have habs_eq : ∀ j : Fin (n + 1), R.abs (Binv i j) = altSign (i.val + j.val) * Binv i j := fun j => by
    have h1 := hcheck i j
    have h2 : R.abs (altSign (i.val + j.val) * Binv i j) = R.abs (Binv i j) := by
      rw [R.abs_mul, altSign_abs, R.one_mul]
    rw [← h2]; unfold R.abs; simp only [h1, ↓reduceIte]
  calc finSumFin (fun j => R.abs (Binv i j)) * δ
      = finSumFin (fun j => (altSign (i.val + j.val) * Binv i j) * δ) := by
        rw [← finSumFin_mul_right]; apply finSumFin_congr; intro j; rw [habs_eq j]
    _ ≤ finSumFin (fun j => (altSign (i.val + j.val) * Binv i j) * (altSign j.val * finSumFin (fun k => B j k * x k))) :=
        finSumFin_le (fun j => R.mul_le_mul_of_nonneg_left (hcheck i j) (halt j))
    _ = altSign i.val * finSumFin (fun j => Binv i j * finSumFin (fun k => B j k * x k)) := by
        rw [← finSumFin_mul_left]
        apply finSumFin_congr; intro j
        rw [altSign_add]
        have hstep : ((altSign i.val * altSign j.val) * Binv i j) * (altSign j.val * finSumFin (fun k => B j k * x k)) =
                     altSign i.val * (Binv i j * finSumFin (fun k => B j k * x k)) := by
          calc ((altSign i.val * altSign j.val) * Binv i j) * (altSign j.val * finSumFin (fun k => B j k * x k))
              = altSign i.val * ((altSign j.val * altSign j.val) * (Binv i j * finSumFin (fun k => B j k * x k))) := by
                rw [R.mul_assoc (altSign i.val), R.mul_assoc (altSign i.val),
                    R.mul_assoc (altSign j.val) (Binv i j),
                    R.mul_comm (Binv i j) (altSign j.val * finSumFin (fun k => B j k * x k)),
                    R.mul_assoc (altSign j.val) (finSumFin (fun k => B j k * x k)) (Binv i j),
                    ← R.mul_assoc (altSign j.val) (altSign j.val),
                    R.mul_comm (finSumFin (fun k => B j k * x k)) (Binv i j)]
            _ = altSign i.val * (Binv i j * finSumFin (fun k => B j k * x k)) := by
                rw [altSign_mul_self, R.one_mul]
        exact hstep
    _ = altSign i.val * x i := by
        congr 1
        have hswap : finSumFin (fun j => Binv i j * finSumFin (fun k => B j k * x k)) =
                     finSumFin (fun k => finSumFin (fun j => Binv i j * B j k) * x k) := by
          calc finSumFin (fun j => Binv i j * finSumFin (fun k => B j k * x k))
              = finSumFin (fun j => finSumFin (fun k => Binv i j * (B j k * x k))) :=
                finSumFin_congr fun j => (finSumFin_mul_left _ _).symm
            _ = finSumFin (fun k => finSumFin (fun j => Binv i j * (B j k * x k))) := finSumFin_swap _
            _ = finSumFin (fun k => finSumFin (fun j => (Binv i j * B j k) * x k)) :=
                finSumFin_congr fun k => finSumFin_congr fun j => (R.mul_assoc _ _ _).symm
            _ = finSumFin (fun k => finSumFin (fun j => Binv i j * B j k) * x k) :=
                finSumFin_congr fun k => finSumFin_mul_right _ _
        rw [hswap]
        have hdelta : (fun k => finSumFin (fun j => Binv i j * B j k) * x k) =
                      (fun k => if k = i then x i else 0) :=
          funext fun k => by
            rw [hleft i k]
            by_cases hki : k = i
            · subst hki; simp [R.one_mul]
            · have hik : i ≠ k := Ne.symm hki
              simp [hki, hik, R.zero_mul]
        rw [hdelta, finSumFin_single i (x i)]
    _ ≤ R.abs (altSign i.val * x i) := R.le_abs_self _
    _ = R.abs (x i) := by rw [R.abs_mul, altSign_abs, R.one_mul]
    _ ≤ M := hx i

/-! ## Section 5: Total Positivity of Obstructions, Finite-Section Surjectivity, and Complete Resolution of Problem 2.4 -/

/-- Helper: If row 0 of a `(k+1) × (k+1)` matrix `M` is identically 0, then `det M = 0`. -/
theorem det_eq_zero_of_row0_zero {k : Nat} (M : Fin (k + 1) → Fin (k + 1) → R)
    (h0 : ∀ j : Fin (k + 1), M ⟨0, Nat.zero_lt_succ k⟩ j = 0) : det M = 0 := by
  have hd : det M = finSumFin (fun j : Fin (k + 1) =>
      altSign j.val * M ⟨0, Nat.zero_lt_succ k⟩ j * det (minor M ⟨0, Nat.zero_lt_succ k⟩ j)) := rfl
  rw [hd]
  have hz : (fun j : Fin (k + 1) => altSign j.val * M ⟨0, Nat.zero_lt_succ k⟩ j * det (minor M ⟨0, Nat.zero_lt_succ k⟩ j)) =
            (fun _ => 0) :=
    funext fun j => by rw [h0 j, R.mul_zero, R.zero_mul]
  rw [hz, finSumFin_zero]

/-- Helper: If column 0 of a `(k+1) × (k+1)` matrix `M` is identically 0, then `det M = 0`. -/
theorem det_eq_zero_of_col0_zero {k : Nat} (M : Fin (k + 1) → Fin (k + 1) → R)
    (h0 : ∀ i : Fin (k + 1), M i ⟨0, Nat.zero_lt_succ k⟩ = 0) : det M = 0 := by
  rw [← det_transpose M]
  exact det_eq_zero_of_row0_zero (fun i j => M j i) h0

/-- Helper: If row 0 has `M 0 j = 0` for all `j > 0`, then `det M = M 0 0 * det (minor M 0 0)`. -/
theorem det_eq_mul_minor00_of_row0 {k : Nat} (M : Fin (k + 1) → Fin (k + 1) → R)
    (h0 : ∀ j : Fin k, M ⟨0, Nat.zero_lt_succ k⟩ (deleteIdx ⟨0, Nat.zero_lt_succ k⟩ j) = 0) :
    det M = M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ * det (minor M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩) := by
  have hd : det M = finSumFin (fun j : Fin (k + 1) =>
      altSign j.val * M ⟨0, Nat.zero_lt_succ k⟩ j * det (minor M ⟨0, Nat.zero_lt_succ k⟩ j)) := rfl
  rw [hd, finSumFin_split_delete ⟨0, Nat.zero_lt_succ k⟩]
  have htail : (fun j : Fin k =>
      altSign (deleteIdx ⟨0, Nat.zero_lt_succ k⟩ j).val * M ⟨0, Nat.zero_lt_succ k⟩ (deleteIdx ⟨0, Nat.zero_lt_succ k⟩ j) *
      det (minor M ⟨0, Nat.zero_lt_succ k⟩ (deleteIdx ⟨0, Nat.zero_lt_succ k⟩ j))) = (fun _ => 0) :=
    funext fun j => by rw [h0 j, R.mul_zero, R.zero_mul]
  rw [htail, finSumFin_zero, R.add_zero]
  unfold altSign; simp [R.one_mul]

/-- Helper: If column 0 has `M i 0 = 0` for all `i > 0`, then `det M = M 0 0 * det (minor M 0 0)`. -/
theorem det_eq_mul_minor00_of_col0 {k : Nat} (M : Fin (k + 1) → Fin (k + 1) → R)
    (h0 : ∀ i : Fin k, M (deleteIdx ⟨0, Nat.zero_lt_succ k⟩ i) ⟨0, Nat.zero_lt_succ k⟩ = 0) :
    det M = M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ * det (minor M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩) := by
  rw [← det_transpose M, det_eq_mul_minor00_of_row0 (fun i j => M j i) h0]
  have hmin : minor (fun i j => M j i) ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ =
              fun i j => minor M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ j i := rfl
  rw [hmin, det_transpose (minor M ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩)]

theorem strictlyIncZ_delete0 {k : Nat} {f : Fin (k + 1) → Int} (hf : StrictlyIncZ f) :
    StrictlyIncZ (fun i : Fin k => f (deleteIdx ⟨0, Nat.zero_lt_succ k⟩ i)) := fun a b hab => by
  apply hf; unfold deleteIdx; simp only [Nat.not_lt_zero, ↓reduceIte]; omega

/-- Gröchenig's Example 2.3 matrix is genuinely infinite totally positive (`IsInfTP`). -/
theorem example23_isInfTP : IsInfTP example23Mat := by
  intro k
  induction k with
  | zero => intro _ _ _ _; change (0 : R) ≤ 1; exact R.zero_lt_one.1
  | succ m ih =>
    intro r c hr hc
    let M : Fin (m + 1) → Fin (m + 1) → R := fun i j => example23Mat (r i) (c j)
    let r0 := r ⟨0, Nat.zero_lt_succ m⟩
    let c0 := c ⟨0, Nat.zero_lt_succ m⟩
    let t0 : Int := if 0 ≤ r0 then r0 else r0 - 1
    have hrow_entry : ∀ (j : Fin (m + 1)), M ⟨0, Nat.zero_lt_succ m⟩ j = if c j = t0 then 1 else 0 := by
      intro j; dsimp only [M, t0, r0]; unfold example23Mat
      split
      · split <;> split <;> (try omega) <;> rfl
      · split <;> split <;> (try omega) <;> rfl
    by_cases hmatch : c0 = t0
    · have htail : ∀ j : Fin m, M ⟨0, Nat.zero_lt_succ m⟩ (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) = 0 := by
        intro j; rw [hrow_entry]
        have hgt : c0 < c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) := by
          apply hc; unfold deleteIdx; simp only [Nat.not_lt_zero, ↓reduceIte]; omega
        have hne : c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) ≠ t0 := by omega
        simp only [hne, ↓reduceIte]
      change 0 ≤ det M
      rw [det_eq_mul_minor00_of_row0 M htail, hrow_entry ⟨0, Nat.zero_lt_succ m⟩]
      have h00 : c ⟨0, Nat.zero_lt_succ m⟩ = t0 := hmatch
      simp only [h00, ↓reduceIte, R.one_mul]
      exact ih _ _ (strictlyIncZ_delete0 hr) (strictlyIncZ_delete0 hc)
    · by_cases hlt : c0 < t0
      · have hcol0 : ∀ i : Fin (m + 1), M i ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
          intro i; dsimp only [M]; unfold example23Mat
          have hri : r0 ≤ r i := by
            by_cases hi0 : i.val = 0
            · have : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
              rw [this]; exact Int.le_refl _
            · exact Int.le_of_lt (hr ⟨0, Nat.zero_lt_succ m⟩ i (by dsimp only; omega))
          split
          · rename_i hpos
            have hne : r i ≠ c ⟨0, Nat.zero_lt_succ m⟩ := by dsimp only [t0, c0] at hlt; split at hlt <;> omega
            simp only [hne, ↓reduceIte]
          · rename_i hneg
            have hne : r i ≠ c ⟨0, Nat.zero_lt_succ m⟩ + 1 := by dsimp only [t0, c0] at hlt; split at hlt <;> omega
            simp only [hne, ↓reduceIte]
        change 0 ≤ det M
        rw [det_eq_zero_of_col0_zero M hcol0]; exact R.le_refl 0
      · have hrow0 : ∀ j : Fin (m + 1), M ⟨0, Nat.zero_lt_succ m⟩ j = 0 := by
          intro j; rw [hrow_entry]
          have hcj : c0 ≤ c j := by
            by_cases hj0 : j.val = 0
            · have : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
              rw [this]; exact Int.le_refl _
            · exact Int.le_of_lt (hc ⟨0, Nat.zero_lt_succ m⟩ j (by dsimp only; omega))
          have hne : c j ≠ t0 := by omega
          simp only [hne, ↓reduceIte]
        change 0 ≤ det M
        rw [det_eq_zero_of_row0_zero M hrow0]; exact R.le_refl 0

/-- The piecewise bidiagonal matrix `bidiagZMat` (Theorem O3) is genuinely infinite totally positive (`IsInfTP`). -/
theorem bidiagZ_isInfTP : IsInfTP bidiagZMat := by
  intro k
  induction k with
  | zero => intro _ _ _ _; change (0 : R) ≤ 1; exact R.zero_lt_one.1
  | succ m ih =>
    intro r c hr hc
    let M : Fin (m + 1) → Fin (m + 1) → R := fun i j => bidiagZMat (r i) (c j)
    let r0 := r ⟨0, Nat.zero_lt_succ m⟩
    let c0 := c ⟨0, Nat.zero_lt_succ m⟩
    have hri_gt : ∀ i : Fin m, r0 < r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) := fun i => by
      apply hr; unfold deleteIdx; simp only [Nat.not_lt_zero, ↓reduceIte]; omega
    have hcj_gt : ∀ j : Fin m, c0 < c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) := fun j => by
      apply hc; unfold deleteIdx; simp only [Nat.not_lt_zero, ↓reduceIte]; omega
    have hri_ge : ∀ i : Fin (m + 1), r0 ≤ r i := fun i => by
      by_cases hi : i.val = 0
      · have : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi; rw [this]; exact Int.le_refl _
      · exact Int.le_of_lt (hr ⟨0, Nat.zero_lt_succ m⟩ i (by dsimp only; omega))
    have hcj_ge : ∀ j : Fin (m + 1), c0 ≤ c j := fun j => by
      by_cases hj : j.val = 0
      · have : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj; rw [this]; exact Int.le_refl _
      · exact Int.le_of_lt (hc ⟨0, Nat.zero_lt_succ m⟩ j (by dsimp only; omega))
    have hM00_nonneg : 0 ≤ M ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ := by
      dsimp only [M]; unfold bidiagZMat
      split
      · split
        · exact R.zero_lt_one.1
        · split
          · exact R.ofNat_nonneg 2
          · exact R.le_refl 0
      · split
        · exact R.ofNat_nonneg 2
        · split
          · exact R.zero_lt_one.1
          · exact R.le_refl 0
    change 0 ≤ det M
    by_cases hr0 : 0 ≤ r0
    · by_cases h1 : c0 < r0
      · have hcol0 : ∀ i : Fin (m + 1), M i ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
          intro i; dsimp only [M]; unfold bidiagZMat
          have hpos : 0 ≤ r i := Int.le_trans hr0 (hri_ge i)
          have hne1 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r i := by have := hri_ge i; dsimp only [c0] at h1; omega
          have hne2 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r i + 1 := by have := hri_ge i; dsimp only [c0] at h1; omega
          simp only [hpos, hne1, hne2, ↓reduceIte]
        rw [det_eq_zero_of_col0_zero M hcol0]; exact R.le_refl 0
      · by_cases h2 : c0 = r0
        · have hcol0 : ∀ i : Fin m, M (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
            intro i; dsimp only [M]; unfold bidiagZMat
            have hgt := hri_gt i
            have hpos : 0 ≤ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) := by omega
            have hne1 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) := by dsimp only [c0] at h2; omega
            have hne2 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) + 1 := by dsimp only [c0] at h2; omega
            simp only [hpos, hne1, hne2, ↓reduceIte]
          rw [det_eq_mul_minor00_of_col0 M hcol0]
          exact R.mul_nonneg hM00_nonneg (ih _ _ (strictlyIncZ_delete0 hr) (strictlyIncZ_delete0 hc))
        · have hrow0 : ∀ j : Fin m, M ⟨0, Nat.zero_lt_succ m⟩ (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) = 0 := by
            intro j; dsimp only [M]; unfold bidiagZMat
            have hgt := hcj_gt j
            have hr0' : 0 ≤ r ⟨0, Nat.zero_lt_succ m⟩ := hr0
            have hne1 : c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) ≠ r ⟨0, Nat.zero_lt_succ m⟩ := by dsimp only [r0, c0] at *; omega
            have hne2 : c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) ≠ r ⟨0, Nat.zero_lt_succ m⟩ + 1 := by dsimp only [r0, c0] at *; omega
            simp only [hr0', hne1, hne2, ↓reduceIte]
          rw [det_eq_mul_minor00_of_row0 M hrow0]
          exact R.mul_nonneg hM00_nonneg (ih _ _ (strictlyIncZ_delete0 hr) (strictlyIncZ_delete0 hc))
    · by_cases h1 : c0 < r0 - 1
      · have hcol0 : ∀ i : Fin (m + 1), M i ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
          intro i; dsimp only [M]; unfold bidiagZMat
          have hge := hri_ge i
          split
          · have hne1 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r i := by dsimp only [c0, r0] at *; omega
            have hne2 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r i + 1 := by dsimp only [c0, r0] at *; omega
            simp only [hne1, hne2, ↓reduceIte]
          · have hne1 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r i - 1 := by dsimp only [c0, r0] at *; omega
            have hne2 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r i := by dsimp only [c0, r0] at *; omega
            simp only [hne1, hne2, ↓reduceIte]
        rw [det_eq_zero_of_col0_zero M hcol0]; exact R.le_refl 0
      · by_cases h2 : c0 = r0 - 1
        · have hcol0 : ∀ i : Fin m, M (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
            intro i; dsimp only [M]; unfold bidiagZMat
            have hgt := hri_gt i
            split
            · have hne1 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) := by dsimp only [c0, r0] at *; omega
              have hne2 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) + 1 := by dsimp only [c0, r0] at *; omega
              simp only [hne1, hne2, ↓reduceIte]
            · have hne1 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) - 1 := by dsimp only [c0, r0] at *; omega
              have hne2 : c ⟨0, Nat.zero_lt_succ m⟩ ≠ r (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ i) := by dsimp only [c0, r0] at *; omega
              simp only [hne1, hne2, ↓reduceIte]
          rw [det_eq_mul_minor00_of_col0 M hcol0]
          exact R.mul_nonneg hM00_nonneg (ih _ _ (strictlyIncZ_delete0 hr) (strictlyIncZ_delete0 hc))
        · have hrow0 : ∀ j : Fin m, M ⟨0, Nat.zero_lt_succ m⟩ (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) = 0 := by
            intro j; dsimp only [M]; unfold bidiagZMat
            have hgt := hcj_gt j
            have hr0' : ¬(0 ≤ r ⟨0, Nat.zero_lt_succ m⟩) := hr0
            have hne1 : c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) ≠ r ⟨0, Nat.zero_lt_succ m⟩ - 1 := by dsimp only [r0, c0] at *; omega
            have hne2 : c (deleteIdx ⟨0, Nat.zero_lt_succ m⟩ j) ≠ r ⟨0, Nat.zero_lt_succ m⟩ := by dsimp only [r0, c0] at *; omega
            simp only [hr0', hne1, hne2, ↓reduceIte]
          rw [det_eq_mul_minor00_of_row0 M hrow0]
          exact R.mul_nonneg hM00_nonneg (ih _ _ (strictlyIncZ_delete0 hr) (strictlyIncZ_delete0 hc))

/-! ### Finite-Section Surjectivity Bridge via Theorem 1.4 & Diagonal Extraction -/

/-- Bijection between `Nat` and `Int` (`0 ↦ 0, 1 ↦ 1, 2 ↦ -1, 3 ↦ 2, 4 ↦ -2, ...`). -/
def natToInt (n : Nat) : Int :=
  if n = 0 then 0
  else if n % 2 = 1 then ((n + 1) / 2 : Int)
  else -((n / 2 : Nat) : Int)

def intToNat (z : Int) : Nat :=
  if z = 0 then 0
  else if 0 < z then 2 * z.natAbs - 1
  else 2 * z.natAbs

theorem natToInt_intToNat (z : Int) : natToInt (intToNat z) = z := by
  unfold natToInt intToNat
  by_cases hz : z = 0
  · simp [hz]
  · by_cases hpos : 0 < z
    · have hne : 2 * z.natAbs - 1 ≠ 0 := by omega
      have hodd : (2 * z.natAbs - 1) % 2 = 1 := by omega
      simp only [hz, hpos, hne, hodd, ↓reduceIte]
      omega
    · have hne : 2 * z.natAbs ≠ 0 := by omega
      have heven : (2 * z.natAbs) % 2 ≠ 1 := by omega
      simp only [hz, hpos, hne, heven, ↓reduceIte]
      omega

/-- Coordinate index in `[-N, N]` corresponding to `i : Fin (2 * N + 1)`. -/
def winIdx (N : Nat) (i : Fin (2 * N + 1)) : Int := (i.val : Int) - (N : Int)

theorem winIdx_strictlyIncZ (N : Nat) : StrictlyIncZ (winIdx N) := fun a b hab => by
  unfold winIdx; omega

/-- Symmetric finite section `A_{[-N, N], [-N, N]}` of an infinite matrix `A`. -/
def finiteSection (A : Int → Int → R) (N : Nat) : Fin (2 * N + 1) → Fin (2 * N + 1) → R :=
  fun i j => A (winIdx N i) (winIdx N j)

theorem finiteSection_isFinTP {A : Int → Int → R} (hTP : IsInfTP A) (N : Nat) :
    IsFinTP (finiteSection A N) := fun k r c hr hc => by
  have hcomp : ∀ (f : Fin k → Fin (2 * N + 1)), StrictlyInc f → StrictlyIncZ (fun i => winIdx N (f i)) :=
    fun f hf a b hab => winIdx_strictlyIncZ N (f a) (f b) (hf a b hab)
  exact hTP k (fun i => winIdx N (r i)) (fun j => winIdx N (c j)) (hcomp r hr) (hcomp c hc)

theorem finSumFin_eq_symSum (N : Nat) (f : Int → R) :
    finSumFin (fun j : Fin (2 * N + 1) => f (winIdx N j)) = symSum N f := by
  -- Prove by induction on N!
  induction N with
  | zero =>
    change (0 : R) + f (winIdx 0 ⟨0, by omega⟩) = f 0
    rw [R.zero_add]; unfold winIdx; simp
  | succ m ih =>
    -- Split off the first term j = 0 (winIdx = -(m+1)) and the last term j = 2m+2 (winIdx = m+1)!
    have hlast : finSumFin (fun j : Fin (2 * (m + 1) + 1) => f (winIdx (m + 1) j)) =
        finSumFin (fun j : Fin (2 * m + 2) => f (winIdx (m + 1) ⟨j.val, by omega⟩)) + f (m + 1 : Int) := by
      have h1 : finSumFin (fun j : Fin (2 * (m + 1) + 1) => f (winIdx (m + 1) j)) =
          finSumFin (fun j : Fin (2 * m + 2) => f (winIdx (m + 1) ⟨j.val, by omega⟩)) +
          f (winIdx (m + 1) ⟨2 * m + 2, by omega⟩) := rfl
      rw [h1]; congr 2; unfold winIdx; dsimp only; omega
    have hfirst : finSumFin (fun j : Fin (2 * m + 2) => f (winIdx (m + 1) ⟨j.val, by omega⟩)) =
        f (-(m + 1 : Int)) + finSumFin (fun j : Fin (2 * m + 1) => f (winIdx m j)) := by
      rw [finSumFin_split_delete ⟨0, by omega⟩]
      have h0 : winIdx (m + 1) ⟨(⟨0, by omega⟩ : Fin (2 * m + 2)).val, by omega⟩ = -(m + 1 : Int) := by
        unfold winIdx; dsimp only; omega
      have htail : finSumFin (fun j : Fin (2 * m + 1) => f (winIdx (m + 1) ⟨(deleteIdx (⟨0, by omega⟩ : Fin (2 * m + 2)) j).val, by omega⟩)) =
                   finSumFin (fun j : Fin (2 * m + 1) => f (winIdx m j)) := by
        apply finSumFin_congr; intro j
        have hidx : winIdx (m + 1) ⟨(deleteIdx (⟨0, by omega⟩ : Fin (2 * m + 2)) j).val, by omega⟩ = winIdx m j := by
          unfold winIdx deleteIdx; simp only [Nat.not_lt_zero, ↓reduceIte]; omega
        rw [hidx]
      rw [h0, htail]
    rw [hlast, hfirst, ih]
    simp only [symSum]
    rw [R.add_comm (f (-(m + 1 : Int))) (symSum m f), R.add_assoc]

/-- Theorem 5.1 (Finite-Section Surjectivity Bridge via Theorem 1.4 & Diagonal Extraction):
    If `A` is infinite totally positive (`IsInfTP A`) with bounded rows `AbsSummableZ (A j) Cr`,
    and its finite sections `A_{[-N,N], [-N,N]}` are nonsingular with a uniform alternating
    witness `(M, δ)` (`δ > 0`, `M ≥ 0`), then `A` is surjective onto `l^infty(Z)` with explicit
    right-inverse norm bound `‖w‖_∞ ≤ (M / δ) * ‖u‖_∞`! -/
theorem finite_section_tp_surjective (A : Int → Int → R) (Cr M δ : R)
    (hTP : IsInfTP A)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hSec : ∀ N : Nat, 0 < det (finiteSection A N) ∧
      ∃ x : Fin (2 * N + 1) → R, (∀ j, R.abs (x j) ≤ M) ∧
        ∀ i : Fin (2 * N + 1), δ ≤ altSign i.val * finSumFin (fun j => finiteSection A N i j * x j)) :
    ∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w : Int → R, IsBoundedZ w (M * R.inv δ * U) ∧ MatApplyZ A w u := by
  intro u U hU hu
  have hB : 0 ≤ M * R.inv δ * U := R.mul_nonneg (R.mul_nonneg hM (R.inv_pos hδ).1) hU
  -- For each N, construct w_N supported on [-N, N] solving (finiteSection A N) w_N = u|_{[-N, N]}
  have hexN : ∀ N : Nat, ∃ wN : Int → R, IsBoundedZ wN (M * R.inv δ * U) ∧
      (∀ k : Int, N < k.natAbs → wN k = 0) ∧
      (∀ j : Int, j.natAbs ≤ N → symSum N (fun k => A j k * wN k) = u j) := by
    intro N
    obtain ⟨hdet, x, hx, halt⟩ := hSec N
    obtain ⟨Binv, _, hright, _, hnorm⟩ :=
      finite_de_boor_inverse_bound (finiteSection A N) (finiteSection_isFinTP hTP N) hdet x M δ hx halt
    let wFin : Fin (2 * N + 1) → R := fun i => finSumFin (fun j => Binv i j * u (winIdx N j))
    have hwFin_bdd : ∀ i : Fin (2 * N + 1), R.abs (wFin i) ≤ M * R.inv δ * U := fun i => by
      have h1 : finSumFin (fun j => R.abs (Binv i j)) ≤ M * R.inv δ := by
        have := R.mul_le_mul_of_nonneg_right (R.inv_pos hδ).1 (hnorm i)
        rw [R.mul_assoc, R.mul_inv_cancel hδ.2.symm, R.mul_one] at this; exact this
      calc R.abs (wFin i)
          ≤ finSumFin (fun j => R.abs (Binv i j * u (winIdx N j))) := finSumFin_abs_le _
        _ ≤ finSumFin (fun j => R.abs (Binv i j) * U) :=
            finSumFin_le (fun j => by rw [R.abs_mul]; exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg _) (hu _))
        _ = finSumFin (fun j => R.abs (Binv i j)) * U := finSumFin_mul_right _ _
        _ ≤ (M * R.inv δ) * U := R.mul_le_mul_of_nonneg_right hU h1
    let wN : Int → R := fun k =>
      if hk : k.natAbs ≤ N then wFin ⟨(k + (N : Int)).toNat, by omega⟩ else 0
    refine ⟨wN, fun k => ?_, fun k hk => ?_, fun j hj => ?_⟩
    · dsimp only [wN]; split
      · exact hwFin_bdd _
      · rw [R.abs_zero]; exact hB
    · dsimp only [wN]; have hnot : ¬(k.natAbs ≤ N) := by omega
      simp only [hnot, ↓reduceDIte]
    · -- symSum N (fun k => A j k * wN k) = finSumFin (fun l => finiteSection A N i0 l * wFin l) = u j!
      rw [← finSumFin_eq_symSum N (fun k => A j k * wN k)]
      let i0 : Fin (2 * N + 1) := ⟨(j + (N : Int)).toNat, by omega⟩
      have hi0 : winIdx N i0 = j := by unfold winIdx i0; dsimp only; omega
      have hcongr : (fun l : Fin (2 * N + 1) => A j (winIdx N l) * wN (winIdx N l)) =
                    (fun l : Fin (2 * N + 1) => finiteSection A N i0 l * wFin l) :=
        funext fun l => by
          dsimp only [finiteSection, wN]
          have hl : (winIdx N l).natAbs ≤ N := by unfold winIdx; omega
          have hidx : (⟨(winIdx N l + (N : Int)).toNat, by omega⟩ : Fin (2 * N + 1)) = l := by
            apply Fin.ext; unfold winIdx; dsimp only; omega
          simp only [hl, ↓reduceDIte, hidx, hi0]
      rw [hcongr]
      calc finSumFin (fun l => finiteSection A N i0 l * finSumFin (fun p => Binv l p * u (winIdx N p)))
          = finSumFin (fun l => finSumFin (fun p => finiteSection A N i0 l * (Binv l p * u (winIdx N p)))) :=
            finSumFin_congr fun l => (finSumFin_mul_left _ _).symm
        _ = finSumFin (fun p => finSumFin (fun l => finiteSection A N i0 l * (Binv l p * u (winIdx N p)))) :=
            finSumFin_swap _
        _ = finSumFin (fun p => finSumFin (fun l => (finiteSection A N i0 l * Binv l p) * u (winIdx N p))) :=
            finSumFin_congr fun p => finSumFin_congr fun l => (R.mul_assoc _ _ _).symm
        _ = finSumFin (fun p => finSumFin (fun l => finiteSection A N i0 l * Binv l p) * u (winIdx N p)) :=
            finSumFin_congr fun p => finSumFin_mul_right _ _
        _ = finSumFin (fun p => if p = i0 then u (winIdx N i0) else 0) :=
            finSumFin_congr fun p => by
              rw [hright i0 p]
              by_cases hpi : p = i0
              · subst hpi; simp [R.one_mul]
              · have hip : i0 ≠ p := Ne.symm hpi
                simp [hpi, hip, R.zero_mul]
        _ = u (winIdx N i0) := finSumFin_single i0 _
        _ = u j := by rw [hi0]
  -- Extract coordinatewise convergent subsequence via R.diagonal_subseq!
  let wSeq : Nat → Int → R := fun N => Classical.choose (hexN N)
  have hwSeq_spec : ∀ N : Nat, IsBoundedZ (wSeq N) (M * R.inv δ * U) ∧
      (∀ k : Int, N < k.natAbs → wSeq N k = 0) ∧
      (∀ j : Int, j.natAbs ≤ N → symSum N (fun k => A j k * wSeq N k) = u j) :=
    fun N => Classical.choose_spec (hexN N)
  obtain ⟨ψ, Lnat, hψ_inc, hψ_lim⟩ :=
    R.diagonal_subseq (fun N r => wSeq N (natToInt r)) (M * R.inv δ * U) hB
      (fun r N => (hwSeq_spec N).1 (natToInt r))
  let w : Int → R := fun k => Lnat (intToNat k)
  have hw_lim : ∀ k : Int, R.Tendsto (fun n => wSeq (ψ n) k) (w k) := fun k => by
    have h := hψ_lim (intToNat k)
    rw [natToInt_intToNat k] at h; exact h
  have hw_bdd : IsBoundedZ w (M * R.inv δ * U) := fun k =>
    R.tendsto_abs_le (hw_lim k) (fun n => (hwSeq_spec (ψ n)).1 k)
  refine ⟨w, hw_bdd, fun j m => ?_⟩
  -- Dominated convergence for row j: symSum K (fun k => A j k * w k) → u j as K → ∞!
  -- Because ∑_k |A j k| ≤ Cr, for large K, outerSum K L |A j ·| is arbitrarily small!
  have hc_row : R.IsCauchySeq (fun K => symSum K (fun k => R.abs (A j k))) :=
    monotone_bounded_cauchy _ Cr (fun a b hab => symSum_mono hab (fun _ => R.abs_nonneg _)) (hRow j)
  obtain ⟨KB, hKB⟩ := R.exists_pow2_ge (2 * (M * R.inv δ * U) + 1)
  obtain ⟨K0, hK0⟩ := hc_row (m + 1 + KB)
  refine ⟨max K0 j.natAbs, fun K hK => ?_⟩
  dsimp only
  -- Show |symSum K (A j · * w) - u j| ≤ 2^-m!
  -- For any n with ψ n ≥ K (since ψ n ≥ n, take n ≥ K):
  --   u j = symSum (ψ n) (A j · * wSeq (ψ n))
  --       = symSum K (A j · * wSeq (ψ n)) + outerSum K (ψ n) (A j · * wSeq (ψ n))!
  -- Therefore:
  --   |symSum K (A j · * w) - u j|
  --   ≤ |symSum K (A j · * (w - wSeq (ψ n)))| + |outerSum K (ψ n) (A j · * wSeq (ψ n))|!
  -- As n → ∞, the first term → 0 (finite sum of 2K+1 terms!), and the second term ≤ outerSum K (ψ n) |A j ·| * B ≤ 2^-(m+1)!
  have hψ_ge : ∀ n : Nat, n ≤ ψ n := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ r ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hψ_inc r))
  -- First, finite sum convergence: lim_{n→∞} symSum K (fun k => A j k * wSeq (ψ n) k) = symSum K (fun k => A j k * w k)
  have hfin_lim : R.Tendsto (fun n => symSum K (fun k => A j k * wSeq (ψ n) k))
      (symSum K (fun k => A j k * w k)) := by
    -- Induction on K!
    have hterm_lim : ∀ k : Int, R.Tendsto (fun n => A j k * wSeq (ψ n) k) (A j k * w k) := fun k p => by
      obtain ⟨Ka, hKa⟩ := R.exists_pow2_ge (R.abs (A j k))
      obtain ⟨N1, hN1⟩ := hw_lim k (p + Ka)
      refine ⟨N1, fun n hn => ?_⟩
      dsimp only
      have eq : A j k * wSeq (ψ n) k - A j k * w k = A j k * (wSeq (ψ n) k - w k) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
      rw [eq, R.abs_mul]
      calc R.abs (A j k) * R.abs (wSeq (ψ n) k - w k)
          ≤ R.ofNat (2 ^ Ka) * R.invPow2 (p + Ka) :=
            R.le_trans (R.mul_le_mul_of_nonneg_right (R.abs_nonneg _) hKa)
                       (R.mul_le_mul_of_nonneg_left (R.ofNat_nonneg _) (hN1 n hn))
        _ = R.ofNat (2 ^ Ka) * (R.invPow2 p * R.invPow2 Ka) := by rw [R.invPow2_mul]
        _ = (R.ofNat (2 ^ Ka) * R.invPow2 Ka) * R.invPow2 p := by rw [R.mul_comm (R.invPow2 p), ← R.mul_assoc]
        _ = 1 * R.invPow2 p := by
            congr 1; unfold R.ofNat R.invPow2; rw [← R.ofQ_mul, Q.ofNat_pow2_mul_invPow2]; rfl
        _ = R.invPow2 p := R.one_mul _
    have hadd_lim : ∀ (f1 f2 : Nat → R) (L1 L2 : R), R.Tendsto f1 L1 → R.Tendsto f2 L2 →
        R.Tendsto (fun n => f1 n + f2 n) (L1 + L2) := fun f1 f2 L1 L2 hf1 hf2 p => by
      obtain ⟨N1, hN1⟩ := hf1 (p + 1)
      obtain ⟨N2, hN2⟩ := hf2 (p + 1)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      dsimp only
      have eq : (f1 n + f2 n) - (L1 + L2) = (f1 n - L1) + (f2 n - L2) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
            R.add_assoc, ← R.add_assoc (f2 n), R.add_comm (f2 n) (-L1), R.add_assoc (-L1), ← R.add_assoc]
      rw [eq]
      calc R.abs ((f1 n - L1) + (f2 n - L2))
          ≤ R.abs (f1 n - L1) + R.abs (f2 n - L2) := R.abs_add_le _ _
        _ ≤ R.invPow2 (p + 1) + R.invPow2 (p + 1) :=
            R.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
        _ = R.invPow2 p := R.invPow2_succ_add p
    clear hK hc_row hK0
    induction K with
    | zero => exact hterm_lim 0
    | succ l ih => exact hadd_lim _ _ _ _ ih (hadd_lim _ _ _ _ (hterm_lim _) (hterm_lim _))
  obtain ⟨Nlim, hNlim⟩ := hfin_lim (m + 1)
  let n0 := max Nlim K
  have hK_le_ψ : K ≤ ψ n0 := Nat.le_trans (Nat.le_max_right Nlim K) (hψ_ge n0)
  have hj_le_ψ : j.natAbs ≤ ψ n0 := Nat.le_trans (Nat.le_trans (Nat.le_max_right K0 j.natAbs) hK) hK_le_ψ
  have huj : symSum (ψ n0) (fun k => A j k * wSeq (ψ n0) k) = u j := (hwSeq_spec (ψ n0)).2.2 j hj_le_ψ
  have hpart1 : R.abs (symSum K (fun k => A j k * w k) - symSum K (fun k => A j k * wSeq (ψ n0) k)) ≤ R.invPow2 (m + 1) := by
    rw [R.abs_sub_comm]; exact hNlim n0 (Nat.le_max_left Nlim K)
  have hpart2 : R.abs (symSum K (fun k => A j k * wSeq (ψ n0) k) - u j) ≤ R.invPow2 (m + 1) := by
    rw [← huj, R.abs_sub_comm]
    have heq : symSum (ψ n0) (fun k => A j k * wSeq (ψ n0) k) - symSum K (fun k => A j k * wSeq (ψ n0) k) =
               outerSum K (ψ n0) (fun k => A j k * wSeq (ψ n0) k) := rfl
    rw [heq]
    have hdiff : outerSum K (ψ n0) (fun k => R.abs (A j k)) ≤ R.invPow2 (m + 1 + KB) :=
      (R.abs_le_iff.mp (hK0 (ψ n0) K (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hK) hK_le_ψ)
        (Nat.le_trans (Nat.le_max_left _ _) hK))).2
    have hB_le : M * R.inv δ * U ≤ R.ofNat (2 ^ KB) := by
      have h1 : M * R.inv δ * U ≤ 2 * (M * R.inv δ * U) + 1 := by
        have h2 : (2 : R) * (M * R.inv δ * U) = (M * R.inv δ * U) + (M * R.inv δ * U) := by
          have h2eq : (2 : R) = 1 + 1 := by change R.ofNat 2 = R.ofNat 1 + R.ofNat 1; rw [← R.ofNat_add]
          rw [h2eq, R.right_distrib, R.one_mul]
        rw [h2, R.add_assoc]
        have hnonneg : 0 ≤ (M * R.inv δ * U) + 1 :=
          R.le_trans (by rw [R.add_zero]; exact R.le_refl 0) (R.add_le_add hB R.zero_lt_one.1)
        have := R.add_le_add_right hnonneg (M * R.inv δ * U)
        rw [R.zero_add, R.add_comm] at this; exact this
      exact R.le_trans h1 hKB
    calc R.abs (outerSum K (ψ n0) (fun k => A j k * wSeq (ψ n0) k))
        ≤ outerSum K (ψ n0) (fun k => R.abs (A j k * wSeq (ψ n0) k)) := outerSum_abs_le hK_le_ψ _
      _ ≤ outerSum K (ψ n0) (fun k => R.abs (A j k) * (M * R.inv δ * U)) :=
          outerSum_le hK_le_ψ (fun k _ _ => by
            rw [R.abs_mul]; exact R.mul_le_mul_of_nonneg_left (R.abs_nonneg _) ((hwSeq_spec (ψ n0)).1 k))
      _ = (M * R.inv δ * U) * outerSum K (ψ n0) (fun k => R.abs (A j k)) := by
          have : (fun k => R.abs (A j k) * (M * R.inv δ * U)) = (fun k => (M * R.inv δ * U) * R.abs (A j k)) :=
            funext fun k => R.mul_comm _ _
          rw [this, outerSum_mul_left]
      _ ≤ R.ofNat (2 ^ KB) * R.invPow2 (m + 1 + KB) :=
          R.le_trans (R.mul_le_mul_of_nonneg_right (outerSum_nonneg hK_le_ψ (fun _ => R.abs_nonneg _)) hB_le)
                     (R.mul_le_mul_of_nonneg_left (R.ofNat_nonneg _) hdiff)
      _ = R.ofNat (2 ^ KB) * (R.invPow2 (m + 1) * R.invPow2 KB) := by rw [R.invPow2_mul]
      _ = (R.ofNat (2 ^ KB) * R.invPow2 KB) * R.invPow2 (m + 1) := by rw [R.mul_comm (R.invPow2 (m + 1)), ← R.mul_assoc]
      _ = 1 * R.invPow2 (m + 1) := by
          congr 1; unfold R.ofNat R.invPow2; rw [← R.ofQ_mul, Q.ofNat_pow2_mul_invPow2]; rfl
      _ = R.invPow2 (m + 1) := R.one_mul _
  calc R.abs (symSum K (fun k => A j k * w k) - u j)
      ≤ R.abs (symSum K (fun k => A j k * w k) - symSum K (fun k => A j k * wSeq (ψ n0) k)) +
        R.abs (symSum K (fun k => A j k * wSeq (ψ n0) k) - u j) := R.abs_sub_triangle _ _ _
    _ ≤ R.invPow2 (m + 1) + R.invPow2 (m + 1) := R.add_le_add hpart1 hpart2
    _ = R.invPow2 m := R.invPow2_succ_add m

/-! ### Main Theorems: Complete Resolution of Problem 2.4 -/

theorem hasFiniteBoundaryFlux_transpose {A : Int → Int → R} {F : R}
    (hFlux : HasFiniteBoundaryFlux A F) : HasFiniteBoundaryFlux (MatTranspose A) F := fun N M hNM => by
  have h1 : symSum N (fun j => outerSum N M (fun k => R.abs (MatTranspose A j k))) =
            outerSum N M (fun k => symSum N (fun j => R.abs (A k j))) := by
    unfold MatTranspose outerSum
    rw [symSum_sub, symSum_swap N M, symSum_swap N N]
  have h2 : outerSum N M (fun j => symSum N (fun k => R.abs (MatTranspose A j k))) =
            symSum N (fun k => outerSum N M (fun j => R.abs (A k j))) := by
    unfold MatTranspose outerSum
    rw [symSum_swap M N, symSum_swap N N, ← symSum_sub]
  rw [h1, h2, R.add_comm]
  exact hFlux N M hNM

/-- **Main Theorem 1 (`problem24_flux_invertibility`)**:
    For any infinite matrix `A` on `Z × Z` with bounded rows (`Cr`), bounded columns (`Cc`),
    and finite boundary flux (`F`), if BOTH `A` and `A^T` are surjective onto `l^infty(Z)`
    (with right-inverse bounds `K1, K2`), then BOTH `A` and `A^T` are **bijective (invertible)**
    on `l^infty(Z)` with unique solutions and explicit inverse norm bounds `K1, K2`! -/
theorem problem24_flux_invertibility (A : Int → Int → R) (Cr Cc F K1 K2 : R)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cc)
    (hFlux : HasFiniteBoundaryFlux A F)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hSurj : ∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w : Int → R, IsBoundedZ w (K1 * U) ∧ MatApplyZ A w u)
    (hDualSurj : ∀ v : Int → R, ∀ V : R, 0 ≤ V → IsBoundedZ v V →
      ∃ y : Int → R, IsBoundedZ y (K2 * V) ∧ MatApplyZ (MatTranspose A) y v) :
    -- 1. A is bijective (invertible) on l^infty(Z) with inverse norm ≤ K1
    (∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w : Int → R, IsBoundedZ w (K1 * U) ∧ MatApplyZ A w u ∧
        ∀ w' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ w' M' → MatApplyZ A w' u → ∀ k, w' k = w k) ∧
    -- 2. A^T is bijective (invertible) on l^infty(Z) with inverse norm ≤ K2
    (∀ v : Int → R, ∀ V : R, 0 ≤ V → IsBoundedZ v V →
      ∃ y : Int → R, IsBoundedZ y (K2 * V) ∧ MatApplyZ (MatTranspose A) y v ∧
        ∀ y' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ y' M' → MatApplyZ (MatTranspose A) y' v → ∀ j, y' j = y j) := by
  have hInjA := boundary_flux_injective A Cc F hCol hFlux
    (fun v hv => by
      obtain ⟨y, hy, hATy⟩ := hDualSurj v 1 R.zero_lt_one.1 hv
      exact ⟨y, K2 * 1, R.mul_nonneg hK2 R.zero_lt_one.1, hy, hATy⟩)
  have hInjAT := boundary_flux_injective (MatTranspose A) Cr F hRow (hasFiniteBoundaryFlux_transpose hFlux)
    (fun u hu => by
      obtain ⟨w, hw, hAw⟩ := hSurj u 1 R.zero_lt_one.1 hu
      exact ⟨w, K1 * 1, R.mul_nonneg hK1 R.zero_lt_one.1, hw, hAw⟩)
  have hsub_apply : ∀ (B : Int → Int → R) (x1 x2 u : Int → R),
      MatApplyZ B x1 u → MatApplyZ B x2 u → MatApplyZ B (fun k => x1 k - x2 k) (fun _ => 0) :=
    fun B x1 x2 u h1 h2 j => by
      have hneg : HasSumZ (fun k => -(B j k * x2 k)) (-u j) := fun m => by
        obtain ⟨N, hN⟩ := h2 j m
        refine ⟨N, fun k hk => ?_⟩
        dsimp only; rw [symSum_neg]
        have eq : -symSum k (fun l => B j l * x2 l) - (-u j) = -(symSum k (fun l => B j l * x2 l) - u j) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
        rw [eq, R.abs_neg]; exact hN k hk
      have hadd := hasSumZ_add (h1 j) hneg
      rw [R.add_neg_cancel] at hadd
      have hfn : (fun k => B j k * x1 k + -(B j k * x2 k)) = (fun k => B j k * (x1 k - x2 k)) :=
        funext fun k => by rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
      rw [hfn] at hadd; exact hadd
  constructor
  · intro u U hU hu
    obtain ⟨w, hw, hAw⟩ := hSurj u U hU hu
    refine ⟨w, hw, hAw, fun w' M' hM' hw' hAw' k => ?_⟩
    have hdiff_bdd : IsBoundedZ (fun l => w' l - w l) (M' + K1 * U) := fun l => by
      dsimp only; rw [R.sub_eq_add_neg]
      exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.add_le_add (hw' l) (hw l))
    have h0 := hInjA (fun l => w' l - w l) (M' + K1 * U)
      (R.le_trans (by rw [R.add_zero]; exact R.le_refl 0) (R.add_le_add hM' (R.mul_nonneg hK1 hU)))
      hdiff_bdd (hsub_apply A w' w u hAw' hAw) k
    calc w' k = (w' k - w k) + w k := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-w k), R.add_neg_cancel, R.add_zero]
      _ = 0 + w k := by rw [h0]
      _ = w k := R.zero_add _
  · intro v V hV hv
    obtain ⟨y, hy, hATy⟩ := hDualSurj v V hV hv
    refine ⟨y, hy, hATy, fun y' M' hM' hy' hATy' j => ?_⟩
    have hdiff_bdd : IsBoundedZ (fun l => y' l - y l) (M' + K2 * V) := fun l => by
      dsimp only; rw [R.sub_eq_add_neg]
      exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.add_le_add (hy' l) (hy l))
    have h0 := hInjAT (fun l => y' l - y l) (M' + K2 * V)
      (R.le_trans (by rw [R.add_zero]; exact R.le_refl 0) (R.add_le_add hM' (R.mul_nonneg hK2 hV)))
      hdiff_bdd (hsub_apply (MatTranspose A) y' y v hATy' hATy) j
    calc y' j = (y' j - y j) + y j := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-y j), R.add_neg_cancel, R.add_zero]
      _ = 0 + y j := by rw [h0]
      _ = y j := R.zero_add _

/-- **Main Theorem 2 (`problem24_dual_section_tp_invertibility`)**:
    Complete self-contained invertibility theorem for infinite totally positive matrices with
    finite boundary flux (covering both banded and first-moment decaying TP matrices):
    Dual alternating finite-section witnesses `(M1, δ1)` for `A` and `(M2, δ2)` for `A^T` imply
    that BOTH `A` and `A^T` are bijective (invertible) on `l^infty(Z)` with explicit quantitative
    inverse bounds `M1 / δ1` and `M2 / δ2`! -/
theorem problem24_dual_section_tp_invertibility (A : Int → Int → R) (Cr Cc F M1 δ1 M2 δ2 : R)
    (hTP : IsInfTP A)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cc)
    (hFlux : HasFiniteBoundaryFlux A F)
    (hM1 : 0 ≤ M1) (hδ1 : 0 < δ1) (hM2 : 0 ≤ M2) (hδ2 : 0 < δ2)
    (hSecA : ∀ N : Nat, 0 < det (finiteSection A N) ∧
      ∃ x : Fin (2 * N + 1) → R, (∀ j, R.abs (x j) ≤ M1) ∧
        ∀ i : Fin (2 * N + 1), δ1 ≤ altSign i.val * finSumFin (fun j => finiteSection A N i j * x j))
    (hSecAT : ∀ N : Nat, 0 < det (finiteSection (MatTranspose A) N) ∧
      ∃ y : Fin (2 * N + 1) → R, (∀ j, R.abs (y j) ≤ M2) ∧
        ∀ i : Fin (2 * N + 1), δ2 ≤ altSign i.val * finSumFin (fun j => finiteSection (MatTranspose A) N i j * y j)) :
    (∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w : Int → R, IsBoundedZ w (M1 * R.inv δ1 * U) ∧ MatApplyZ A w u ∧
        ∀ w' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ w' M' → MatApplyZ A w' u → ∀ k, w' k = w k) ∧
    (∀ v : Int → R, ∀ V : R, 0 ≤ V → IsBoundedZ v V →
      ∃ y : Int → R, IsBoundedZ y (M2 * R.inv δ2 * V) ∧ MatApplyZ (MatTranspose A) y v ∧
        ∀ y' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ y' M' → MatApplyZ (MatTranspose A) y' v → ∀ j, y' j = y j) :=
  problem24_flux_invertibility A Cr Cc F (M1 * R.inv δ1) (M2 * R.inv δ2) hRow hCol hFlux
    (R.mul_nonneg hM1 (R.inv_pos hδ1).1) (R.mul_nonneg hM2 (R.inv_pos hδ2).1)
    (finite_section_tp_surjective A Cr M1 δ1 hTP hRow hM1 hδ1 hSecA)
    (finite_section_tp_surjective (MatTranspose A) Cc M2 δ2 (isInfTP_transpose hTP) hCol hM2 hδ2 hSecAT)

/-- **Corollary 1 (`problem24_symmetric_tp_invertibility`)**:
    For a symmetric infinite totally positive matrix (`A = A^T`) with finite boundary flux,
    the PRIMAL condition alone implies bijectivity (invertibility) on `l^infty(Z)` with
    explicit inverse norm bound `M1 / δ1`! -/
theorem problem24_symmetric_tp_invertibility (A : Int → Int → R) (Cr F M1 δ1 : R)
    (hSym : ∀ j k : Int, A j k = A k j)
    (hTP : IsInfTP A)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hFlux : HasFiniteBoundaryFlux A F)
    (hM1 : 0 ≤ M1) (hδ1 : 0 < δ1)
    (hSecA : ∀ N : Nat, 0 < det (finiteSection A N) ∧
      ∃ x : Fin (2 * N + 1) → R, (∀ j, R.abs (x j) ≤ M1) ∧
        ∀ i : Fin (2 * N + 1), δ1 ≤ altSign i.val * finSumFin (fun j => finiteSection A N i j * x j)) :
    ∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w : Int → R, IsBoundedZ w (M1 * R.inv δ1 * U) ∧ MatApplyZ A w u ∧
        ∀ w' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ w' M' → MatApplyZ A w' u → ∀ k, w' k = w k := by
  have hEqT : MatTranspose A = A := funext fun k => funext fun j => hSym j k
  have hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cr := by rw [hEqT]; exact hRow
  have hSecAT : ∀ N : Nat, 0 < det (finiteSection (MatTranspose A) N) ∧
      ∃ y : Fin (2 * N + 1) → R, (∀ j, R.abs (y j) ≤ M1) ∧
        ∀ i : Fin (2 * N + 1), δ1 ≤ altSign i.val * finSumFin (fun j => finiteSection (MatTranspose A) N i j * y j) := by
    rw [hEqT]; exact hSecA
  exact (problem24_dual_section_tp_invertibility A Cr Cr F M1 δ1 M1 δ1 hTP hRow hCol hFlux
    hM1 hδ1 hM1 hδ1 hSecA hSecAT).1

/-- **Corollary 2 (`problem24_banded_invertibility`)**:
    Specialization to banded infinite totally positive matrices of width `w`. -/
theorem problem24_banded_invertibility (A : Int → Int → R) (w : Nat) (Cr Cc K1 K2 : R)
    (hBand : ∀ j k : Int, w < (j - k).natAbs → A j k = 0)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cc)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hSurj : ∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w' : Int → R, IsBoundedZ w' (K1 * U) ∧ MatApplyZ A w' u)
    (hDualSurj : ∀ v : Int → R, ∀ V : R, 0 ≤ V → IsBoundedZ v V →
      ∃ y : Int → R, IsBoundedZ y (K2 * V) ∧ MatApplyZ (MatTranspose A) y v) :
    (∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w' : Int → R, IsBoundedZ w' (K1 * U) ∧ MatApplyZ A w' u ∧
        ∀ w'' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ w'' M' → MatApplyZ A w'' u → ∀ k, w'' k = w' k) :=
  (problem24_flux_invertibility A Cr Cc (R.ofNat (2 * w) * (Cr + Cc)) K1 K2 hRow hCol
    (banded_imp_finite_boundary_flux A w Cr Cc hBand hRow hCol) hK1 hK2 hSurj hDualSurj).1

/-- **Corollary 3 (`problem24_first_moment_invertibility`)**:
    Specialization to infinite matrices with first-moment off-diagonal decay `‖A‖_{M_1} ≤ M1`
    (covering all Polya frequency collocation matrices with bounded jitter). -/
theorem problem24_first_moment_invertibility (A : Int → Int → R) (m : Nat → R) (Cr Cc M1 K1 K2 : R)
    (hm_nonneg : ∀ d : Nat, 0 ≤ m d)
    (hDecay : ∀ j k : Int, j ≠ k → R.abs (A j k) ≤ m (j - k).natAbs)
    (hM1 : ∀ D : Nat, finSum D (fun d => R.ofNat (d + 1) * m (d + 1)) ≤ M1)
    (hRow : ∀ j : Int, AbsSummableZ (A j) Cr)
    (hCol : ∀ k : Int, AbsSummableZ (MatTranspose A k) Cc)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hSurj : ∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w' : Int → R, IsBoundedZ w' (K1 * U) ∧ MatApplyZ A w' u)
    (hDualSurj : ∀ v : Int → R, ∀ V : R, 0 ≤ V → IsBoundedZ v V →
      ∃ y : Int → R, IsBoundedZ y (K2 * V) ∧ MatApplyZ (MatTranspose A) y v) :
    (∀ u : Int → R, ∀ U : R, 0 ≤ U → IsBoundedZ u U →
      ∃ w' : Int → R, IsBoundedZ w' (K1 * U) ∧ MatApplyZ A w' u ∧
        ∀ w'' : Int → R, ∀ M' : R, 0 ≤ M' → IsBoundedZ w'' M' → MatApplyZ A w'' u → ∀ k, w'' k = w' k) :=
  (problem24_flux_invertibility A Cr Cc (R.ofNat 4 * M1) K1 K2 hRow hCol
    (first_moment_imp_finite_boundary_flux A m M1 hm_nonneg hDecay hM1) hK1 hK2 hSurj hDualSurj).1

/-- **Converse / Necessity (`problem24_converse_alternating`)**:
    If `A` and `A^T` are surjective onto `l^infty(Z)`, then BOTH `A` and `A^T` possess
    uniformly alternating vectors in their `l^infty(Z)`-ranges (with `δ = δ' = 1`). -/
theorem problem24_converse_alternating (A : Int → Int → R)
    (hSurj : ∀ u : Int → R, IsBoundedZ u 1 → ∃ x : Int → R, ∃ M : R, 0 ≤ M ∧ IsBoundedZ x M ∧ MatApplyZ A x u)
    (hDualSurj : ∀ v : Int → R, IsBoundedZ v 1 → ∃ y : Int → R, ∃ M : R, 0 ≤ M ∧ IsBoundedZ y M ∧ MatApplyZ (MatTranspose A) y v) :
    let uAlt : Int → R := fun j => if j % 2 = 0 then 1 else -1
    (∃ x : Int → R, ∃ M : R, 0 ≤ M ∧ IsBoundedZ x M ∧ MatApplyZ A x uAlt) ∧
    (∃ y : Int → R, ∃ M : R, 0 ≤ M ∧ IsBoundedZ y M ∧ MatApplyZ (MatTranspose A) y uAlt) := by
  intro uAlt
  have hu_bdd : IsBoundedZ uAlt 1 := fun j => by
    dsimp only [uAlt]; split
    · rw [R.abs_le_iff]; exact ⟨R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg R.zero_lt_one.1) R.zero_lt_one.1, R.le_refl 1⟩
    · rw [R.abs_neg, R.abs_le_iff]; exact ⟨R.le_trans (by rw [← R.neg_zero]; exact R.neg_le_neg R.zero_lt_one.1) R.zero_lt_one.1, R.le_refl 1⟩
  exact ⟨hSurj uAlt hu_bdd, hDualSurj uAlt hu_bdd⟩

end InfiniteTPInvertibility

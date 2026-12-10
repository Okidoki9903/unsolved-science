/-
  Negative resolution of Problem 29 (Dijkstra 2010; Hrušák–van Mill 2018):
  "Is the Hilbert cube with its standard metric Lipschitz-CDH?"

  Self-contained pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace HilbertCubeLipschitzCDH

/-! ### Part 1: Rational Numbers `Q` -/

structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def eqv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : PreQ) : eqv a a := rfl
theorem eqv_symm {a b : PreQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : PreQ} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hbd : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) =
              (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hbd hmul

instance setoid : Setoid PreQ where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def zero : PreQ := ⟨0, 1, by omega⟩
def one : PreQ := ⟨1, 1, by omega⟩
def ofInt (z : Int) : PreQ := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : PreQ := ⟨(n : Int), 1, by omega⟩
def invNat (n : Nat) (hn : 0 < n) : PreQ := ⟨1, n, hn⟩

def add (a b : PreQ) : PreQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreQ) : PreQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : PreQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem add_wd {a a' b b' : PreQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  calc (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem neg_wd {a a' : PreQ} (ha : eqv a a') : eqv (neg a) (neg a') := by
  unfold eqv neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_wd {a a' b b' : PreQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := by ac_rfl

theorem le_wd {a a' b b' : PreQ} (ha : eqv a a') (hb : eqv b b') :
    le a b ↔ le a' b' := by
  unfold le eqv at *
  have ha' : (0 : Int) < (a'.den : Int) := by have := a'.den_pos; omega
  have hb' : (0 : Int) < (b'.den : Int) := by have := b'.den_pos; omega
  have ha0 : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb0 : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hpos : (0 : Int) < (a'.den : Int) * (b'.den : Int) := Int.mul_pos ha' hb'
  have hpos0 : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos ha0 hb0
  have heqL : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
              (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have heqR : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) =
              (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    calc (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos)
    rw [heqL, heqR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos0
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos0)
    rw [← heqL, ← heqR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos

end PreQ

def Q : Type := Quotient PreQ.setoid

namespace Q

def mk (a : PreQ) : Q := Quotient.mk PreQ.setoid a

theorem sound {a b : PreQ} (h : PreQ.eqv a b) : mk a = mk b := Quotient.sound h
theorem exact {a b : PreQ} (h : mk a = mk b) : PreQ.eqv a b := Quotient.exact h

def ofInt (z : Int) : Q := mk (PreQ.ofInt z)
def ofNat (n : Nat) : Q := mk (PreQ.ofNat n)
def invNat (n : Nat) (hn : 0 < n) : Q := mk (PreQ.invNat n hn)
def frac (num : Int) (den : Nat) (h : 0 < den) : Q := mk ⟨num, den, h⟩

instance : OfNat Q n where ofNat := ofNat n

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (PreQ.add a b))
    (fun _ _ _ _ ha hb => sound (PreQ.add_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => mk (PreQ.neg a)) (fun _ _ h => sound (PreQ.neg_wd h))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (PreQ.mul a b))
    (fun _ _ _ _ ha hb => sound (PreQ.mul_wd ha hb))

def le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => propext (PreQ.le_wd ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q where add := add
instance : Neg Q where neg := neg
instance : Sub Q where sub := sub
instance : Mul Q where mul := mul
instance : LE Q where le := le
instance : LT Q where lt := lt

open Classical in
noncomputable def abs (a : Q) : Q :=
  if (0 : Q) ≤ a then a else -a

open Classical in
noncomputable def max (a b : Q) : Q :=
  if a ≤ b then b else a

open Classical in
noncomputable def min (a b : Q) : Q :=
  if a ≤ b then a else b

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply sound; unfold PreQ.eqv PreQ.add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int)]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply sound; unfold PreQ.eqv PreQ.add
  simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply sound; unfold PreQ.eqv PreQ.add PreQ.ofNat
  simp

theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = (0 : Q) := by
  induction a using Quotient.ind with | _ a =>
  apply sound; unfold PreQ.eqv PreQ.add PreQ.neg PreQ.ofNat
  dsimp
  rw [Int.neg_mul]
  omega

theorem neg_add_cancel (a : Q) : (-a) + a = (0 : Q) := by rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply sound; unfold PreQ.eqv PreQ.mul
  simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply sound; unfold PreQ.eqv PreQ.mul
  simp only [Int.natCast_mul]; ac_rfl

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply sound; unfold PreQ.eqv PreQ.mul PreQ.ofNat
  simp

theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : (0 : Q) * a = (0 : Q) := by
  induction a using Quotient.ind with | _ a =>
  apply sound; unfold PreQ.eqv PreQ.mul PreQ.ofNat
  simp

theorem mul_zero (a : Q) : a * (0 : Q) = (0 : Q) := by rw [mul_comm, zero_mul]

theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply sound; unfold PreQ.eqv PreQ.add PreQ.mul
  simp only [Int.natCast_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  rw [mul_comm, add_mul, mul_comm c a, mul_comm b a]

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply sound; unfold PreQ.eqv PreQ.neg
  simp

theorem neg_zero : -(0 : Q) = (0 : Q) := by
  apply sound; unfold PreQ.eqv PreQ.neg PreQ.ofNat; simp

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
        = (a + (-a)) + (b + (-b)) := by
            rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := zero_add 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply sound; unfold PreQ.eqv PreQ.neg PreQ.mul
  simp only [Int.neg_mul]

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_self (a : Q) : a - a = (0 : Q) := add_neg_cancel a

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ a => exact Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change PreQ.le a b at h1; change PreQ.le b c at h2; change PreQ.le a c
  unfold PreQ.le at *
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have h1' : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have h12 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := h1'
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := h2'
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right h12 hb

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply sound
  exact Int.le_antisymm h1 h2

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change PreQ.le a b at h; change PreQ.le (PreQ.add a c) (PreQ.add b c)
  unfold PreQ.le PreQ.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have hc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have hmul : (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) ≤
              (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h hc
  have hL : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
  have hR : b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
  have hC : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
            c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [hL, hR, hC]
  exact Int.add_le_add_right hmul _

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := add_le_add_right h1 c
  have h2' := add_le_add_right h2 b
  rw [add_comm c b, add_comm d b] at h2'
  exact le_trans h1' h2'

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h ((-a) + (-b))
  have hL : a + ((-a) + (-b)) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hR : b + ((-a) + (-b)) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hL, hR] at h1
  exact h1

theorem mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change PreQ.le PreQ.zero a at ha
  change PreQ.le PreQ.zero b at hb
  change PreQ.le PreQ.zero (PreQ.mul a b)
  unfold PreQ.le PreQ.zero PreQ.mul at *
  dsimp at *
  have ha' : (0 : Int) ≤ a.num := by omega
  have hb' : (0 : Int) ≤ b.num := by omega
  have hab : (0 : Int) ≤ a.num * b.num := Int.mul_nonneg ha' hb'
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  have hba : (0 : Q) ≤ b - a := by
    have := add_le_add_right h (-a)
    rw [add_neg_cancel] at this
    exact this
  have hmul : (0 : Q) ≤ c * (b - a) := mul_nonneg hc hba
  have := add_le_add_right hmul (c * a)
  rw [zero_add] at this
  have heq : c * (b - a) + c * a = c * b := by
    rw [sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero]
  rw [heq] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem invNat_pos (n : Nat) (hn : 0 < n) : (0 : Q) < invNat n hn := by
  constructor
  · change PreQ.le PreQ.zero (PreQ.invNat n hn)
    unfold PreQ.le PreQ.zero PreQ.invNat; simp
  · intro heq
    have := exact heq
    unfold PreQ.eqv PreQ.ofNat PreQ.invNat at this
    simp at this

theorem invNat_nonneg (n : Nat) (hn : 0 < n) : (0 : Q) ≤ invNat n hn :=
  (invNat_pos n hn).1

theorem invNat_le_invNat {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : n ≤ m) :
    invNat m hm ≤ invNat n hn := by
  change PreQ.le (PreQ.invNat m hm) (PreQ.invNat n hn)
  unfold PreQ.le PreQ.invNat
  simp; omega

theorem invNat_half (n : Nat) (hn : 0 < n) :
    invNat (2 * n) (by omega) + invNat (2 * n) (by omega) = invNat n hn := by
  apply sound
  unfold PreQ.eqv PreQ.add PreQ.invNat
  dsimp
  simp only [Int.one_mul]
  have h1 : (2 : Int) * (n : Int) + (2 : Int) * (n : Int) = (2 : Int) * ((2 : Int) * (n : Int)) := by omega
  rw [h1]
  ac_rfl

theorem abs_nonneg (a : Q) : (0 : Q) ≤ abs a := by
  unfold abs
  split
  · assumption
  · rename_i h
    rcases le_total 0 a with h1 | h1
    · exact False.elim (h h1)
    · have := neg_le_neg h1
      rwa [neg_zero] at this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    rcases le_total 0 a with h1 | h1
    · exact False.elim (h h1)
    · have h2 := neg_le_neg h1
      rw [neg_zero] at h2
      exact le_trans h1 h2

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  unfold abs
  split
  · rename_i h
    have h2 := neg_le_neg h
    rw [neg_zero] at h2
    exact le_trans h2 h
  · exact le_refl (-a)

theorem abs_le_iff {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have := neg_le_neg (le_trans (neg_le_abs_self a) h)
      rwa [neg_neg] at this
    · exact le_trans (le_abs_self a) h
  · rintro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have := neg_le_neg h1
      rwa [neg_neg] at this

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le_iff]
    exact ⟨neg_le_neg (le_abs_self a), neg_le_abs_self a⟩
  · rw [abs_le_iff]
    constructor
    · have h1 := neg_le_neg (le_abs_self (-a)); rwa [neg_neg] at h1
    · have h2 := neg_le_abs_self (-a); rwa [neg_neg] at h2

theorem abs_add (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    have ha := neg_le_neg (neg_le_abs_self a); rw [neg_neg] at ha
    have hb := neg_le_neg (neg_le_abs_self b); rw [neg_neg] at hb
    exact add_le_add ha hb
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [← h, abs_neg]

theorem abs_of_nonneg {a : Q} (ha : (0 : Q) ≤ a) : abs a = a := by
  unfold abs; simp [ha]

theorem abs_of_nonpos {a : Q} (ha : a ≤ (0 : Q)) : abs a = -a := by
  unfold abs
  split
  · rename_i h; have := le_antisymm ha h; rw [this, neg_zero]
  · rfl

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hnb : (0 : Q) ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hnb; rw [mul_neg] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hab, mul_neg]
  · have hna : (0 : Q) ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg hna hb; rw [neg_mul] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have hna : (0 : Q) ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    have hnb : (0 : Q) ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
    have hmul : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
    have hab : (0 : Q) ≤ a * b := by rw [← hmul]; exact mul_nonneg hna hnb
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hab, hmul]

theorem abs_sub_abs_le (a b : Q) : abs (abs a - abs b) ≤ abs (a - b) := by
  rw [abs_le_iff]
  constructor
  · have h1 : abs b ≤ abs a + abs (b - a) := by
      have heq : b = a + (b - a) := by rw [sub_eq_add_neg, add_comm b, ← add_assoc, add_neg_cancel, zero_add]
      conv => lhs; rw [heq]
      exact abs_add a (b - a)
    rw [abs_sub_comm b a] at h1
    have h2 := add_le_add_right h1 ((-abs b) + (-abs (a - b)))
    have hL : abs b + ((-abs b) + (-abs (a - b))) = -abs (a - b) := by
      rw [← add_assoc, add_neg_cancel, zero_add]
    have hR : (abs a + abs (a - b)) + ((-abs b) + (-abs (a - b))) = abs a - abs b := by
      rw [add_assoc, add_comm (-abs b), ← add_assoc (abs (a - b)), add_neg_cancel, zero_add]
      rfl
    rw [hL, hR] at h2; exact h2
  · have h1 : abs a ≤ abs b + abs (a - b) := by
      have heq : a = b + (a - b) := by rw [sub_eq_add_neg, add_comm a, ← add_assoc, add_neg_cancel, zero_add]
      conv => lhs; rw [heq]
      exact abs_add b (a - b)
    have h2 := add_le_add_right h1 (-abs b)
    have hR : (abs b + abs (a - b)) + (-abs b) = abs (a - b) := by
      rw [add_comm (abs b), add_assoc, add_neg_cancel, add_zero]
    rw [hR] at h2; exact h2

theorem exists_nat_ge (a : Q) : ∃ N : Nat, a ≤ ofNat N := by
  induction a using Quotient.ind with | _ a =>
  refine ⟨a.num.natAbs, ?_⟩
  change PreQ.le a (PreQ.ofNat a.num.natAbs)
  unfold PreQ.le PreQ.ofNat
  dsimp
  have hd : (1 : Int) ≤ (a.den : Int) := by have := a.den_pos; omega
  have h1 : a.num ≤ (a.num.natAbs : Int) := by omega
  have h2 : (a.num.natAbs : Int) * 1 ≤ (a.num.natAbs : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem archimedean_inv {a : Q} (ha : (0 : Q) < a) : ∃ k : Nat, invNat (k + 1) (by omega) ≤ a := by
  induction a using Quotient.ind with | _ a =>
  have hpos : (0 : Int) < a.num := by
    have hle : PreQ.le PreQ.zero a := ha.1
    unfold PreQ.le PreQ.zero at hle
    dsimp at hle
    have hne : a.num ≠ 0 := by
      intro hz
      apply ha.2
      apply sound
      unfold PreQ.eqv PreQ.ofNat
      dsimp; simp [hz]
    omega
  refine ⟨a.den, ?_⟩
  change PreQ.le (PreQ.invNat (a.den + 1) (by omega)) a
  unfold PreQ.le PreQ.invNat
  dsimp
  have h2 : (1 : Int) ≤ a.num := by omega
  have h3 : (a.den : Int) ≤ ((a.den + 1 : Nat) : Int) := by omega
  have h4 : (1 : Int) * (a.den : Int) ≤ a.num * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have h5 : a.num * (a.den : Int) ≤ a.num * ((a.den + 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left h3 (by omega)
  exact Int.le_trans h4 h5

theorem le_of_forall_add_invNat {a b : Q}
    (h : ∀ k : Nat, a ≤ b + invNat (k + 1) (by omega)) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · have hpos : (0 : Q) < a - b := by
        constructor
        · have := add_le_add_right hba (-b); rwa [add_neg_cancel] at this
        · intro h0; apply heq
          have := congrArg (fun x => x + b) h0
          rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
          exact this.symm
      obtain ⟨k, hk⟩ := archimedean_inv hpos
      have hk2 : invNat (2 * (k + 1)) (by omega) < a - b := by
        constructor
        · exact le_trans (invNat_le_invNat (by omega) (by omega) (by omega)) hk
        · intro hEq
          have hsum := invNat_half (k + 1) (by omega)
          have hpos2 := invNat_pos (2 * (k + 1)) (by omega)
          have hle1 : invNat (2 * (k + 1)) (by omega) + invNat (2 * (k + 1)) (by omega) ≤ a - b := by
            rw [hsum]; exact hk
          rw [hEq] at hle1
          have hle2 := add_le_add_right hle1 (-(a - b))
          rw [add_assoc, add_neg_cancel, add_zero] at hle2
          rw [← hEq] at hle2
          exact hpos2.2 (le_antisymm hpos2.1 hle2)
      have hspec := h (2 * (k + 1) - 1)
      have hidx : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
      have hspec' : a ≤ b + invNat (2 * (k + 1)) (by omega) := by
        have heq_inv : invNat (2 * (k + 1) - 1 + 1) (by omega) = invNat (2 * (k + 1)) (by omega) := by
          apply sound; unfold PreQ.eqv PreQ.invNat; dsimp; omega
        rwa [heq_inv] at hspec
      have hsub := add_le_add_right hspec' (-b)
      rw [add_comm b, add_assoc, add_neg_cancel, add_zero] at hsub
      exact False.elim (hk2.2 (le_antisymm hk2.1 hsub))

theorem ofNat_mul_invNat (M n : Nat) (hM : 0 < M) (hn : 0 < n) :
    ofNat M * invNat (M * n) (Nat.mul_pos hM hn) = invNat n hn := by
  apply sound
  unfold PreQ.eqv PreQ.mul PreQ.ofNat PreQ.invNat
  dsimp
  simp only [Int.mul_one, Int.one_mul]

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := by
  change PreQ.le PreQ.zero (PreQ.ofNat n)
  unfold PreQ.le PreQ.zero PreQ.ofNat; dsimp; omega

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change PreQ.le (PreQ.ofNat m) (PreQ.ofNat n)
  unfold PreQ.le PreQ.ofNat; dsimp; omega

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem invNat_congr {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : m = n) :
    invNat m hm = invNat n hn := by subst h; rfl

theorem inv_pow2_add_self (n : Nat) :
    invNat (2 ^ (n + 1)) (pow2_pos _) + invNat (2 ^ (n + 1)) (pow2_pos _) =
    invNat (2 ^ n) (pow2_pos _) := by
  have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [invNat_congr (pow2_pos _) (by have := pow2_pos n; omega) h]
  exact invNat_half (2 ^ n) (pow2_pos n)

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) where
  trans := Q.le_trans

instance : Std.Associative (· + · : Q → Q → Q) where assoc := Q.add_assoc
instance : Std.Commutative (· + · : Q → Q → Q) where comm := Q.add_comm
instance : Std.Associative (· * · : Q → Q → Q) where assoc := Q.mul_assoc
instance : Std.Commutative (· * · : Q → Q → Q) where comm := Q.mul_comm

end Q

/-! ### Part 2: Real Numbers `R` (Cauchy Sequences of Rationals) -/

structure PreR where
  seq : Nat → Q
  cauchy : ∀ m n : Nat,
    Q.abs (seq m - seq n) ≤ Q.invNat (m + 1) (by omega) + Q.invNat (n + 1) (by omega)

namespace PreR

def eqv (f g : PreR) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - g.seq n) ≤ Q.invNat (k + 1) (by omega)

def le (f g : PreR) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → f.seq n ≤ g.seq n + Q.invNat (k + 1) (by omega)

theorem eqv_refl (f : PreR) : eqv f f := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]
  exact Q.invNat_nonneg _ _

theorem eqv_symm {f g : PreR} (h : eqv f g) : eqv g f := by
  intro k; obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  rw [Q.abs_sub_comm]; exact hN n hn

theorem eqv_trans {f g h : PreR} (h1 : eqv f g) (h2 : eqv g h) : eqv f h := by
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * (k + 1) - 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hsub : f.seq n - h.seq n = (f.seq n - g.seq n) + (g.seq n - h.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_assoc, ← Q.add_assoc (-g.seq n), Q.neg_add_cancel, Q.zero_add]
  rw [hsub]
  have heq_inv : Q.invNat (2 * (k + 1) - 1 + 1) (by omega) = Q.invNat (2 * (k + 1)) (by omega) := by
    apply Q.sound; unfold PreQ.eqv PreQ.invNat; dsimp; omega
  have ha := hN1 n hn1; rw [heq_inv] at ha
  have hb := hN2 n hn2; rw [heq_inv] at hb
  calc Q.abs ((f.seq n - g.seq n) + (g.seq n - h.seq n))
      ≤ Q.abs (f.seq n - g.seq n) + Q.abs (g.seq n - h.seq n) := Q.abs_add _ _
    _ ≤ Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add ha hb
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

instance setoid : Setoid PreR where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

theorem eqv_iff_le_and_le {f g : PreR} : eqv f g ↔ le f g ∧ le g f := by
  constructor
  · intro h
    constructor
    · intro k; obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn => ?_⟩
      have h1 := (Q.abs_le_iff.mp (hN n hn)).2
      have h2 := Q.add_le_add_right h1 (g.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at h2
      exact h2
    · intro k; obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn => ?_⟩
      have hNn := hN n hn
      rw [Q.abs_sub_comm] at hNn
      have h1 := (Q.abs_le_iff.mp hNn).2
      have h2 := Q.add_le_add_right h1 (f.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at h2
      exact h2
  · rintro ⟨h1, h2⟩ k
    obtain ⟨N1, hN1⟩ := h1 k
    obtain ⟨N2, hN2⟩ := h2 k
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    rw [Q.abs_le_iff]
    constructor
    · have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hb' := Q.add_le_add_right hb ((-g.seq n) + (-Q.invNat (k + 1) (by omega)))
      have hL : g.seq n + ((-g.seq n) + (-Q.invNat (k + 1) (by omega))) = -Q.invNat (k + 1) (by omega) := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hR : (f.seq n + Q.invNat (k + 1) (by omega)) + ((-g.seq n) + (-Q.invNat (k + 1) (by omega))) = f.seq n - g.seq n := by
        rw [Q.add_assoc, Q.add_comm (-g.seq n), ← Q.add_assoc (Q.invNat (k + 1) _), Q.add_neg_cancel, Q.zero_add]
        rfl
      rw [hL, hR] at hb'; exact hb'
    · have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have ha' := Q.add_le_add_right ha (-g.seq n)
      rw [Q.add_comm (g.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at ha'
      exact ha'

def ofQ (q : Q) : PreR where
  seq := fun _ => q
  cauchy := fun m n => by
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]
    exact Q.add_le_add (Q.invNat_nonneg _ _) (Q.invNat_nonneg _ _)

def add (f g : PreR) : PreR where
  seq := fun n => f.seq (2 * n + 1) + g.seq (2 * n + 1)
  cauchy := fun m n => by
    have heq : (f.seq (2 * m + 1) + g.seq (2 * m + 1)) - (f.seq (2 * n + 1) + g.seq (2 * n + 1)) =
               (f.seq (2 * m + 1) - f.seq (2 * n + 1)) + (g.seq (2 * m + 1) - g.seq (2 * n + 1)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, Q.add_assoc, ← Q.add_assoc (g.seq (2 * m + 1)),
          Q.add_comm (g.seq (2 * m + 1)) (-f.seq (2 * n + 1)), Q.add_assoc, ← Q.add_assoc]
    rw [heq]
    have h1 := f.cauchy (2 * m + 1) (2 * n + 1)
    have h2 := g.cauchy (2 * m + 1) (2 * n + 1)
    have hm : Q.invNat (2 * m + 1 + 1) (by omega) + Q.invNat (2 * m + 1 + 1) (by omega) =
              Q.invNat (m + 1) (by omega) := by
      have he : Q.invNat (2 * m + 1 + 1) (by omega) = Q.invNat (2 * (m + 1)) (by omega) := by
        apply Q.sound; unfold PreQ.eqv PreQ.invNat; dsimp; omega
      rw [he]; exact Q.invNat_half (m + 1) (by omega)
    have hn : Q.invNat (2 * n + 1 + 1) (by omega) + Q.invNat (2 * n + 1 + 1) (by omega) =
              Q.invNat (n + 1) (by omega) := by
      have he : Q.invNat (2 * n + 1 + 1) (by omega) = Q.invNat (2 * (n + 1)) (by omega) := by
        apply Q.sound; unfold PreQ.eqv PreQ.invNat; dsimp; omega
      rw [he]; exact Q.invNat_half (n + 1) (by omega)
    calc Q.abs ((f.seq (2 * m + 1) - f.seq (2 * n + 1)) + (g.seq (2 * m + 1) - g.seq (2 * n + 1)))
        ≤ Q.abs (f.seq (2 * m + 1) - f.seq (2 * n + 1)) + Q.abs (g.seq (2 * m + 1) - g.seq (2 * n + 1)) := Q.abs_add _ _
      _ ≤ (Q.invNat (2 * m + 1 + 1) (by omega) + Q.invNat (2 * n + 1 + 1) (by omega)) +
          (Q.invNat (2 * m + 1 + 1) (by omega) + Q.invNat (2 * n + 1 + 1) (by omega)) := Q.add_le_add h1 h2
      _ = (Q.invNat (2 * m + 1 + 1) (by omega) + Q.invNat (2 * m + 1 + 1) (by omega)) +
          (Q.invNat (2 * n + 1 + 1) (by omega) + Q.invNat (2 * n + 1 + 1) (by omega)) := by
            rw [Q.add_assoc, ← Q.add_assoc (Q.invNat (2*n+1+1) _), Q.add_comm (Q.invNat (2*n+1+1) _),
                Q.add_assoc, ← Q.add_assoc]
      _ = Q.invNat (m + 1) (by omega) + Q.invNat (n + 1) (by omega) := by rw [hm, hn]

def neg (f : PreR) : PreR where
  seq := fun n => -(f.seq n)
  cauchy := fun m n => by
    have heq : -(f.seq m) - -(f.seq n) = -(f.seq m - f.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact f.cauchy m n

theorem bounded (f : PreR) : ∃ M : Nat, 0 < M ∧ ∀ n : Nat, Q.abs (f.seq n) ≤ Q.ofNat M := by
  obtain ⟨K, hK⟩ := Q.exists_nat_ge (Q.abs (f.seq 0))
  refine ⟨K + 2, by omega, fun n => ?_⟩
  have h1 : f.seq n = f.seq 0 + (f.seq n - f.seq 0) := by
    rw [Q.sub_eq_add_neg, Q.add_comm (f.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have h2 := f.cauchy n 0
  have h3 : Q.invNat (n + 1) (by omega) + Q.invNat (0 + 1) (by omega) ≤ Q.ofNat 2 := by
    have ha : Q.invNat (n + 1) (by omega) ≤ Q.ofNat 1 := by
      change PreQ.le (PreQ.invNat (n + 1) _) (PreQ.ofNat 1); unfold PreQ.le PreQ.invNat PreQ.ofNat; dsimp; omega
    have hb : Q.invNat (0 + 1) (by omega) ≤ Q.ofNat 1 := by
      change PreQ.le (PreQ.invNat 1 _) (PreQ.ofNat 1); unfold PreQ.le PreQ.invNat PreQ.ofNat; dsimp; omega
    have h11 : Q.ofNat 1 + Q.ofNat 1 = Q.ofNat 2 := by
      apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.ofNat; rfl
    rw [← h11]; exact Q.add_le_add ha hb
  have hK2 : Q.ofNat K + Q.ofNat 2 = Q.ofNat (K + 2) := by
    apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.ofNat; dsimp; omega
  calc Q.abs (f.seq n) = Q.abs (f.seq 0 + (f.seq n - f.seq 0)) := by rw [← h1]
    _ ≤ Q.abs (f.seq 0) + Q.abs (f.seq n - f.seq 0) := Q.abs_add _ _
    _ ≤ Q.ofNat K + Q.ofNat 2 := Q.add_le_add hK (Q.le_trans h2 h3)
    _ = Q.ofNat (K + 2) := hK2

noncomputable def mul (f g : PreR) : PreR :=
  let Mf := Classical.choose (bounded f)
  let hMf := Classical.choose_spec (bounded f)
  let Mg := Classical.choose (bounded g)
  let hMg := Classical.choose_spec (bounded g)
  let M := Nat.max Mf Mg
  have hMpos : 0 < M := Nat.lt_of_lt_of_le hMf.1 (Nat.le_max_left _ _)
  have hfb : ∀ n, Q.abs (f.seq n) ≤ Q.ofNat M := fun n =>
    Q.le_trans (hMf.2 n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
  have hgb : ∀ n, Q.abs (g.seq n) ≤ Q.ofNat M := fun n =>
    Q.le_trans (hMg.2 n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
  { seq := fun n => f.seq (2 * M * (n + 1) - 1) * g.seq (2 * M * (n + 1) - 1)
    cauchy := fun m n => by
      let im := 2 * M * (m + 1) - 1
      let jn := 2 * M * (n + 1) - 1
      have hpos_m : 0 < 2 * M * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hMpos) (by omega)
      have hpos_n : 0 < 2 * M * (n + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hMpos) (by omega)
      have him : im + 1 = 2 * M * (m + 1) := Nat.sub_add_cancel hpos_m
      have hjn : jn + 1 = 2 * M * (n + 1) := Nat.sub_add_cancel hpos_n
      have hm_pos : 0 < M * (2 * (m + 1)) := Nat.mul_pos hMpos (by omega)
      have hn_pos : 0 < M * (2 * (n + 1)) := Nat.mul_pos hMpos (by omega)
      change Q.abs (f.seq im * g.seq im - f.seq jn * g.seq jn) ≤ _
      have hsplit : f.seq im * g.seq im - f.seq jn * g.seq jn =
                    (f.seq im - f.seq jn) * g.seq im + f.seq jn * (g.seq im - g.seq jn) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
            Q.add_assoc, ← Q.add_assoc (-(f.seq jn * g.seq im)),
            Q.neg_add_cancel, Q.zero_add]
      rw [hsplit]
      have hfc := f.cauchy im jn
      have hgc := g.cauchy im jn
      have hinv_m : Q.invNat (im + 1) (by omega) = Q.invNat (M * (2 * (m + 1))) hm_pos :=
        Q.invNat_congr _ hm_pos (by rw [him]; ac_rfl)
      have hinv_n : Q.invNat (jn + 1) (by omega) = Q.invNat (M * (2 * (n + 1))) hn_pos :=
        Q.invNat_congr _ hn_pos (by rw [hjn]; ac_rfl)
      rw [hinv_m, hinv_n] at hfc hgc
      have hM0 : (0 : Q) ≤ Q.ofNat M := Q.ofNat_nonneg M
      have hterm1 : Q.abs ((f.seq im - f.seq jn) * g.seq im) ≤
                    Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega) := by
        rw [Q.abs_mul, Q.mul_comm]
        calc Q.abs (g.seq im) * Q.abs (f.seq im - f.seq jn)
            ≤ Q.ofNat M * (Q.invNat (M * (2 * (m + 1))) hm_pos + Q.invNat (M * (2 * (n + 1))) hn_pos) := by
              have h1 := Q.mul_le_mul_of_nonneg_right (hgb im) (Q.abs_nonneg (f.seq im - f.seq jn))
              have h2 := Q.mul_le_mul_of_nonneg_left hfc hM0
              exact Q.le_trans h1 h2
          _ = Q.ofNat M * Q.invNat (M * (2 * (m + 1))) hm_pos + Q.ofNat M * Q.invNat (M * (2 * (n + 1))) hn_pos := Q.mul_add _ _ _
          _ = Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega) := by
              rw [Q.ofNat_mul_invNat M (2 * (m + 1)) hMpos (by omega),
                  Q.ofNat_mul_invNat M (2 * (n + 1)) hMpos (by omega)]
      have hterm2 : Q.abs (f.seq jn * (g.seq im - g.seq jn)) ≤
                    Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega) := by
        rw [Q.abs_mul]
        calc Q.abs (f.seq jn) * Q.abs (g.seq im - g.seq jn)
            ≤ Q.ofNat M * (Q.invNat (M * (2 * (m + 1))) hm_pos + Q.invNat (M * (2 * (n + 1))) hn_pos) := by
              have h1 := Q.mul_le_mul_of_nonneg_right (hfb jn) (Q.abs_nonneg (g.seq im - g.seq jn))
              have h2 := Q.mul_le_mul_of_nonneg_left hgc hM0
              exact Q.le_trans h1 h2
          _ = Q.ofNat M * Q.invNat (M * (2 * (m + 1))) hm_pos + Q.ofNat M * Q.invNat (M * (2 * (n + 1))) hn_pos := Q.mul_add _ _ _
          _ = Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega) := by
              rw [Q.ofNat_mul_invNat M (2 * (m + 1)) hMpos (by omega),
                  Q.ofNat_mul_invNat M (2 * (n + 1)) hMpos (by omega)]
      calc Q.abs ((f.seq im - f.seq jn) * g.seq im + f.seq jn * (g.seq im - g.seq jn))
          ≤ Q.abs ((f.seq im - f.seq jn) * g.seq im) + Q.abs (f.seq jn * (g.seq im - g.seq jn)) := Q.abs_add _ _
        _ ≤ (Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega)) +
            (Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega)) := Q.add_le_add hterm1 hterm2
        _ = (Q.invNat (2 * (m + 1)) (by omega) + Q.invNat (2 * (m + 1)) (by omega)) +
            (Q.invNat (2 * (n + 1)) (by omega) + Q.invNat (2 * (n + 1)) (by omega)) := by
              rw [Q.add_assoc, ← Q.add_assoc (Q.invNat (2*(n+1)) _), Q.add_comm (Q.invNat (2*(n+1)) _),
                  Q.add_assoc, ← Q.add_assoc]
        _ = Q.invNat (m + 1) (by omega) + Q.invNat (n + 1) (by omega) := by
              rw [Q.invNat_half (m + 1) (by omega), Q.invNat_half (n + 1) (by omega)] }

theorem shift_eqv (f : PreR) (c : Nat) (hc : 1 ≤ c) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq (c * (n + 1) - 1) - f.seq n) ≤ Q.invNat (k + 1) (by omega) := by
  intro k
  refine ⟨2 * (k + 1), fun n hn => ?_⟩
  have h := f.cauchy (c * (n + 1) - 1) n
  have h1 : Q.invNat (c * (n + 1) - 1 + 1) (by omega) ≤ Q.invNat (2 * (k + 1)) (by omega) := by
    apply Q.invNat_le_invNat
    have : n + 1 ≤ c * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (by omega)
    omega
  have h2 : Q.invNat (n + 1) (by omega) ≤ Q.invNat (2 * (k + 1)) (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (by omega)
  exact Q.le_trans h (Q.le_trans (Q.add_le_add h1 h2) (by rw [Q.invNat_half]; exact Q.le_refl _))

theorem eqv_shift_bound {f g : PreR} (h : eqv f g) (c : Nat) (hc : 1 ≤ c) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n →
      Q.abs (f.seq (c * (n + 1) - 1) - g.seq (c * (n + 1) - 1)) ≤ Q.invNat (k + 1) (by omega) := by
  intro k; obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => hN (c * (n + 1) - 1) ?_⟩
  have h1 : n + 1 ≤ c * (n + 1) := Nat.le_mul_of_pos_left (n + 1) (by omega)
  omega

theorem add_wd {f f' g g' : PreR} (hf : eqv f f') (hg : eqv g g') :
    eqv (add f g) (add f' g') := by
  intro k
  obtain ⟨N1, hN1⟩ := hf (2 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := hg (2 * (k + 1) - 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hidx : 2 * n + 1 ≥ N1 ∧ 2 * n + 1 ≥ N2 := by
    have h1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have h2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    omega
  have heq : (f.seq (2 * n + 1) + g.seq (2 * n + 1)) - (f'.seq (2 * n + 1) + g'.seq (2 * n + 1)) =
             (f.seq (2 * n + 1) - f'.seq (2 * n + 1)) + (g.seq (2 * n + 1) - g'.seq (2 * n + 1)) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, Q.add_assoc, ← Q.add_assoc (g.seq (2 * n + 1)),
        Q.add_comm (g.seq (2 * n + 1)) (-f'.seq (2 * n + 1)), Q.add_assoc, ← Q.add_assoc]
  change Q.abs ((f.seq (2 * n + 1) + g.seq (2 * n + 1)) - (f'.seq (2 * n + 1) + g'.seq (2 * n + 1))) ≤ _
  rw [heq]
  have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have ha := hN1 (2 * n + 1) hidx.1; rw [hinv] at ha
  have hb := hN2 (2 * n + 1) hidx.2; rw [hinv] at hb
  calc Q.abs ((f.seq (2 * n + 1) - f'.seq (2 * n + 1)) + (g.seq (2 * n + 1) - g'.seq (2 * n + 1)))
      ≤ Q.abs (f.seq (2 * n + 1) - f'.seq (2 * n + 1)) + Q.abs (g.seq (2 * n + 1) - g'.seq (2 * n + 1)) := Q.abs_add _ _
    _ ≤ Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add ha hb
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

theorem neg_wd {f f' : PreR} (hf : eqv f f') : eqv (neg f) (neg f') := by
  intro k; obtain ⟨N, hN⟩ := hf k
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-(f.seq n) - -(f'.seq n)) ≤ _
  have heq : -(f.seq n) - -(f'.seq n) = -(f.seq n - f'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  rw [heq, Q.abs_neg]
  exact hN n hn

theorem mul_seq_eqv (f g : PreR) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs ((mul f g).seq n - f.seq n * g.seq n) ≤ Q.invNat (k + 1) (by omega) := by
  intro k
  obtain ⟨Mf, hMf_pos, hMf⟩ := bounded f
  obtain ⟨Mg, hMg_pos, hMg⟩ := bounded g
  let B := Nat.max Mf Mg
  have hBpos : 0 < B := Nat.lt_of_lt_of_le hMf_pos (Nat.le_max_left _ _)
  let M := Nat.max (Classical.choose (bounded f)) (Classical.choose (bounded g))
  have hMpos : 0 < M := Nat.lt_of_lt_of_le (Classical.choose_spec (bounded f)).1 (Nat.le_max_left _ _)
  have h2M : 1 ≤ 2 * M := by omega
  obtain ⟨N1, hN1⟩ := shift_eqv f (2 * M) h2M (2 * B * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := shift_eqv g (2 * M) h2M (2 * B * (k + 1) - 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hpos_Bk : 0 < 2 * B * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hBpos) (by omega)
  have hBk_pos : 0 < B * (2 * (k + 1)) := Nat.mul_pos hBpos (by omega)
  have hinv := Q.invNat_congr (show 0 < 2 * B * (k + 1) - 1 + 1 by omega) hBk_pos (by
    have := Nat.sub_add_cancel hpos_Bk; rw [this]; ac_rfl)
  have ha := hN1 n hn1; rw [hinv] at ha
  have hb := hN2 n hn2; rw [hinv] at hb
  let i := 2 * M * (n + 1) - 1
  change Q.abs (f.seq i * g.seq i - f.seq n * g.seq n) ≤ _
  have hsplit : f.seq i * g.seq i - f.seq n * g.seq n =
                (f.seq i - f.seq n) * g.seq i + f.seq n * (g.seq i - g.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(f.seq n * g.seq i)),
        Q.neg_add_cancel, Q.zero_add]
  rw [hsplit]
  have hB0 : (0 : Q) ≤ Q.ofNat B := Q.ofNat_nonneg B
  have hgb : Q.abs (g.seq i) ≤ Q.ofNat B := Q.le_trans (hMg i) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
  have hfb : Q.abs (f.seq n) ≤ Q.ofNat B := Q.le_trans (hMf n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
  have ht1 : Q.abs ((f.seq i - f.seq n) * g.seq i) ≤ Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.abs_mul, Q.mul_comm]
    calc Q.abs (g.seq i) * Q.abs (f.seq i - f.seq n)
        ≤ Q.ofNat B * Q.invNat (B * (2 * (k + 1))) hBk_pos :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hgb (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left ha hB0)
      _ = Q.invNat (2 * (k + 1)) (by omega) := Q.ofNat_mul_invNat B (2 * (k + 1)) hBpos (by omega)
  have ht2 : Q.abs (f.seq n * (g.seq i - g.seq n)) ≤ Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.abs_mul]
    calc Q.abs (f.seq n) * Q.abs (g.seq i - g.seq n)
        ≤ Q.ofNat B * Q.invNat (B * (2 * (k + 1))) hBk_pos :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hfb (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left hb hB0)
      _ = Q.invNat (2 * (k + 1)) (by omega) := Q.ofNat_mul_invNat B (2 * (k + 1)) hBpos (by omega)
  calc Q.abs ((f.seq i - f.seq n) * g.seq i + f.seq n * (g.seq i - g.seq n))
      ≤ Q.abs ((f.seq i - f.seq n) * g.seq i) + Q.abs (f.seq n * (g.seq i - g.seq n)) := Q.abs_add _ _
    _ ≤ Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add ht1 ht2
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

theorem add_seq_eqv (f g : PreR) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs ((add f g).seq n - (f.seq n + g.seq n)) ≤ Q.invNat (k + 1) (by omega) := by
  intro k
  obtain ⟨N1, hN1⟩ := shift_eqv f 2 (by omega) (2 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := shift_eqv g 2 (by omega) (2 * (k + 1) - 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h2n : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [h2n, hinv] at ha
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); rw [h2n, hinv] at hb
  change Q.abs ((f.seq (2 * n + 1) + g.seq (2 * n + 1)) - (f.seq n + g.seq n)) ≤ _
  have heq : (f.seq (2 * n + 1) + g.seq (2 * n + 1)) - (f.seq n + g.seq n) =
             (f.seq (2 * n + 1) - f.seq n) + (g.seq (2 * n + 1) - g.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, Q.add_assoc, ← Q.add_assoc (g.seq (2 * n + 1)),
        Q.add_comm (g.seq (2 * n + 1)) (-f.seq n), Q.add_assoc, ← Q.add_assoc]
  rw [heq]
  calc Q.abs ((f.seq (2 * n + 1) - f.seq n) + (g.seq (2 * n + 1) - g.seq n))
      ≤ Q.abs (f.seq (2 * n + 1) - f.seq n) + Q.abs (g.seq (2 * n + 1) - g.seq n) := Q.abs_add _ _
    _ ≤ Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add ha hb
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

theorem mul_wd {f f' g g' : PreR} (hf : eqv f f') (hg : eqv g g') :
    eqv (mul f g) (mul f' g') := by
  intro k
  obtain ⟨Mf, hMf_pos, hMf⟩ := bounded f'
  obtain ⟨Mg, hMg_pos, hMg⟩ := bounded g
  let B := Nat.max Mf Mg
  have hBpos : 0 < B := Nat.lt_of_lt_of_le hMf_pos (Nat.le_max_left _ _)
  have h4Bk : 0 < 4 * B * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hBpos) (by omega)
  have hBk4 : 0 < B * (4 * (k + 1)) := Nat.mul_pos hBpos (by omega)
  obtain ⟨N1, hN1⟩ := mul_seq_eqv f g (4 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := mul_seq_eqv f' g' (4 * (k + 1) - 1)
  obtain ⟨N3, hN3⟩ := hf (4 * B * (k + 1) - 1)
  obtain ⟨N4, hN4⟩ := hg (4 * B * (k + 1) - 1)
  refine ⟨Nat.max (Nat.max N1 N2) (Nat.max N3 N4), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn4 : N4 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have hinv4 := Q.invNat_congr (show 0 < 4 * (k + 1) - 1 + 1 by omega) (show 0 < 4 * (k + 1) by omega) (by omega)
  have hinvB := Q.invNat_congr (show 0 < 4 * B * (k + 1) - 1 + 1 by omega) hBk4 (by
    have := Nat.sub_add_cancel h4Bk; rw [this]; ac_rfl)
  have h1 := hN1 n hn1; rw [hinv4] at h1
  have h2 := hN2 n hn2; rw [hinv4, Q.abs_sub_comm] at h2
  have h3 := hN3 n hn3; rw [hinvB] at h3
  have h4 := hN4 n hn4; rw [hinvB] at h4
  have hB0 : (0 : Q) ≤ Q.ofNat B := Q.ofNat_nonneg B
  have hgb : Q.abs (g.seq n) ≤ Q.ofNat B := Q.le_trans (hMg n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
  have hfb : Q.abs (f'.seq n) ≤ Q.ofNat B := Q.le_trans (hMf n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
  have hmid : Q.abs (f.seq n * g.seq n - f'.seq n * g'.seq n) ≤
              Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) := by
    have hsp : f.seq n * g.seq n - f'.seq n * g'.seq n =
               (f.seq n - f'.seq n) * g.seq n + f'.seq n * (g.seq n - g'.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(f'.seq n * g.seq n)),
          Q.neg_add_cancel, Q.zero_add]
    rw [hsp]
    have ha : Q.abs ((f.seq n - f'.seq n) * g.seq n) ≤ Q.invNat (4 * (k + 1)) (by omega) := by
      rw [Q.abs_mul, Q.mul_comm]
      calc Q.abs (g.seq n) * Q.abs (f.seq n - f'.seq n)
          ≤ Q.ofNat B * Q.invNat (B * (4 * (k + 1))) hBk4 :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_right hgb (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left h3 hB0)
        _ = Q.invNat (4 * (k + 1)) (by omega) := Q.ofNat_mul_invNat B (4 * (k + 1)) hBpos (by omega)
    have hb : Q.abs (f'.seq n * (g.seq n - g'.seq n)) ≤ Q.invNat (4 * (k + 1)) (by omega) := by
      rw [Q.abs_mul]
      calc Q.abs (f'.seq n) * Q.abs (g.seq n - g'.seq n)
          ≤ Q.ofNat B * Q.invNat (B * (4 * (k + 1))) hBk4 :=
            Q.le_trans (Q.mul_le_mul_of_nonneg_right hfb (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left h4 hB0)
        _ = Q.invNat (4 * (k + 1)) (by omega) := Q.ofNat_mul_invNat B (4 * (k + 1)) hBpos (by omega)
    exact Q.le_trans (Q.abs_add _ _) (Q.add_le_add ha hb)
  have htot : (mul f g).seq n - (mul f' g').seq n =
              ((mul f g).seq n - f.seq n * g.seq n) +
              ((f.seq n * g.seq n - f'.seq n * g'.seq n) +
               (f'.seq n * g'.seq n - (mul f' g').seq n)) := by
    have h4 : ∀ a b c d : Q, a - d = (a - b) + ((b - c) + (c - d)) := by
      intro a b c d
      simp only [Q.sub_eq_add_neg]
      calc a + -d = (a + -d) + (0 + 0) := by rw [Q.add_zero, Q.add_zero]
        _ = (a + -d) + ((b + -b) + (c + -c)) := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
        _ = (a + -b) + ((b + -c) + (c + -d)) := by ac_rfl
    exact h4 _ _ _ _
  rw [htot]
  have hhalf4 : Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) =
                Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.invNat_congr (show 0 < 4 * (k + 1) by omega) (show 0 < 2 * (2 * (k + 1)) by omega) (by omega)]
    exact Q.invNat_half (2 * (k + 1)) (by omega)
  calc Q.abs (((mul f g).seq n - f.seq n * g.seq n) +
              ((f.seq n * g.seq n - f'.seq n * g'.seq n) +
               (f'.seq n * g'.seq n - (mul f' g').seq n)))
      ≤ Q.abs ((mul f g).seq n - f.seq n * g.seq n) +
        Q.abs ((f.seq n * g.seq n - f'.seq n * g'.seq n) +
               (f'.seq n * g'.seq n - (mul f' g').seq n)) := Q.abs_add _ _
    _ ≤ Q.invNat (4 * (k + 1)) (by omega) +
        (Q.abs (f.seq n * g.seq n - f'.seq n * g'.seq n) +
         Q.abs (f'.seq n * g'.seq n - (mul f' g').seq n)) :=
        Q.add_le_add h1 (Q.abs_add _ _)
    _ ≤ Q.invNat (4 * (k + 1)) (by omega) +
        ((Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) +
         Q.invNat (4 * (k + 1)) (by omega)) :=
        Q.add_le_add (Q.le_refl _) (Q.add_le_add hmid h2)
    _ = (Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) +
        (Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) := by ac_rfl
    _ = Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := by rw [hhalf4]
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

theorem le_wd {f f' g g' : PreR} (hf : eqv f f') (hg : eqv g g') : le f g ↔ le f' g' := by
  have hdir : ∀ {a a' b b' : PreR}, eqv a a' → eqv b b' → le a b → le a' b' := by
    intro a a' b b' ha hb hab k
    have h3 : 0 < 3 * (k + 1) := by omega
    obtain ⟨N1, hN1⟩ := ha (3 * (k + 1) - 1)
    obtain ⟨N2, hN2⟩ := hb (3 * (k + 1) - 1)
    obtain ⟨N3, hN3⟩ := hab (3 * (k + 1) - 1)
    refine ⟨Nat.max (Nat.max N1 N2) N3, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv := Q.invNat_congr (show 0 < 3 * (k + 1) - 1 + 1 by omega) h3 (by omega)
    have h1 := hN1 n hn1; rw [hinv, Q.abs_sub_comm] at h1
    have h2 := hN2 n hn2; rw [hinv] at h2
    have h1' : a'.seq n ≤ a.seq n + Q.invNat (3 * (k + 1)) h3 := by
      have := Q.add_le_add_right (Q.abs_le_iff.mp h1).2 (a.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this; exact this
    have h2' : b.seq n ≤ b'.seq n + Q.invNat (3 * (k + 1)) h3 := by
      have := Q.add_le_add_right (Q.abs_le_iff.mp h2).2 (b'.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this; exact this
    have h3' := hN3 n hn3; rw [hinv] at h3'
    have h3sum : Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3 =
                 Q.invNat (k + 1) (by omega) := by
      apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.invNat; dsimp
      simp only [Int.one_mul]
      have hgen : ∀ s : Int, ((3 * s + 3 * s) * (3 * s) + 3 * s * (3 * s)) * s = 3 * s * (3 * s) * (3 * s) := by
        intro s
        have h1 : (3 * s + 3 * s) * (3 * s) + 3 * s * (3 * s) = 3 * (3 * s * (3 * s)) := by
          rw [Int.add_mul]
          have : ∀ x : Int, x + x + x = 3 * x := by intro x; omega
          exact this _
        rw [h1]; ac_rfl
      exact hgen ((k : Int) + 1)
    calc a'.seq n ≤ a.seq n + Q.invNat (3 * (k + 1)) h3 := h1'
      _ ≤ (b.seq n + Q.invNat (3 * (k + 1)) h3) + Q.invNat (3 * (k + 1)) h3 := Q.add_le_add_right h3' _
      _ ≤ ((b'.seq n + Q.invNat (3 * (k + 1)) h3) + Q.invNat (3 * (k + 1)) h3) + Q.invNat (3 * (k + 1)) h3 :=
          Q.add_le_add_right (Q.add_le_add_right h2' _) _
      _ = b'.seq n + (Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3) := by ac_rfl
      _ = b'.seq n + Q.invNat (k + 1) (by omega) := by rw [h3sum]
  exact ⟨hdir hf hg, hdir (eqv_symm hf) (eqv_symm hg)⟩

theorem le_total (f g : PreR) : le f g ∨ le g f := by
  apply Classical.byContradiction
  intro hnot
  have h1 : ¬ le f g := fun h => hnot (Or.inl h)
  have h2 : ¬ le g f := fun h => hnot (Or.inr h)
  -- From ¬ le f g, get k1 such that ∀ N, ∃ n ≥ N, g n + 1/(k1+1) < f n
  have h1' : ∃ k1 : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧ g.seq n + Q.invNat (k1 + 1) (by omega) ≤ f.seq n := by
    apply Classical.byContradiction; intro h
    apply h1; intro k
    apply Classical.byContradiction; intro hN
    apply h; refine ⟨k, fun N => ?_⟩
    apply Classical.byContradiction; intro hall
    apply hN; refine ⟨N, fun n hn => ?_⟩
    rcases Q.le_total (f.seq n) (g.seq n + Q.invNat (k + 1) (by omega)) with hle | hge
    · exact hle
    · exact False.elim (hall ⟨n, hn, hge⟩)
  have h2' : ∃ k2 : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧ f.seq n + Q.invNat (k2 + 1) (by omega) ≤ g.seq n := by
    apply Classical.byContradiction; intro h
    apply h2; intro k
    apply Classical.byContradiction; intro hN
    apply h; refine ⟨k, fun N => ?_⟩
    apply Classical.byContradiction; intro hall
    apply hN; refine ⟨N, fun n hn => ?_⟩
    rcases Q.le_total (g.seq n) (f.seq n + Q.invNat (k + 1) (by omega)) with hle | hge
    · exact hle
    · exact False.elim (hall ⟨n, hn, hge⟩)
  obtain ⟨k1, hk1⟩ := h1'
  obtain ⟨k2, hk2⟩ := h2'
  let K := Nat.max k1 k2
  let M := 4 * (K + 1)
  obtain ⟨m, hmM, hm⟩ := hk1 M
  obtain ⟨n, hnM, hn⟩ := hk2 M
  -- Now g m + 1/(K+1) ≤ f m and f n + 1/(K+1) ≤ g n
  -- Summing gives 2/(K+1) ≤ (f m - f n) + (g n - g m) ≤ 1/(m+1) + 1/(n+1) + 1/(n+1) + 1/(m+1) ≤ 4/M = 1/(K+1)
  have hK1 : Q.invNat (K + 1) (by omega) ≤ Q.invNat (k1 + 1) (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (Nat.add_le_add_right (Nat.le_max_left k1 k2) 1)
  have hK2 : Q.invNat (K + 1) (by omega) ≤ Q.invNat (k2 + 1) (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (Nat.add_le_add_right (Nat.le_max_right k1 k2) 1)
  have hm' : g.seq m + Q.invNat (K + 1) (by omega) ≤ f.seq m :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) hK1) hm
  have hn' : f.seq n + Q.invNat (K + 1) (by omega) ≤ g.seq n :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) hK2) hn
  have hfc := (Q.abs_le_iff.mp (f.cauchy m n)).2
  have hgc := (Q.abs_le_iff.mp (g.cauchy n m)).2
  have hm_inv : Q.invNat (m + 1) (by omega) ≤ Q.invNat M (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (by omega)
  have hn_inv : Q.invNat (n + 1) (by omega) ≤ Q.invNat M (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (by omega)
  have hhalfM : Q.invNat M (by omega) + Q.invNat M (by omega) = Q.invNat (2 * (K + 1)) (by omega) := by
    rw [Q.invNat_congr (show 0 < M by omega) (show 0 < 2 * (2 * (K + 1)) by omega) (by omega)]
    exact Q.invNat_half (2 * (K + 1)) (by omega)
  have hf_le : f.seq m - f.seq n ≤ Q.invNat (2 * (K + 1)) (by omega) :=
    Q.le_trans hfc (Q.le_trans (Q.add_le_add hm_inv hn_inv) (by rw [hhalfM]; exact Q.le_refl _))
  have hg_le : g.seq n - g.seq m ≤ Q.invNat (2 * (K + 1)) (by omega) :=
    Q.le_trans hgc (Q.le_trans (Q.add_le_add hn_inv hm_inv) (by rw [hhalfM]; exact Q.le_refl _))
  have hsum_le : (f.seq m - f.seq n) + (g.seq n - g.seq m) ≤ Q.invNat (K + 1) (by omega) :=
    Q.le_trans (Q.add_le_add hf_le hg_le) (by rw [Q.invNat_half]; exact Q.le_refl _)
  have hsum_ge : Q.invNat (K + 1) (by omega) + Q.invNat (K + 1) (by omega) ≤
                 (f.seq m - f.seq n) + (g.seq n - g.seq m) := by
    have h12 := Q.add_le_add hm' hn'
    have hsub := Q.add_le_add_right h12 ((-g.seq m) + (-f.seq n))
    have hL : (g.seq m + Q.invNat (K + 1) (by omega)) + (f.seq n + Q.invNat (K + 1) (by omega)) +
              ((-g.seq m) + (-f.seq n)) =
              Q.invNat (K + 1) (by omega) + Q.invNat (K + 1) (by omega) := by
      have : ∀ a b c d : Q, (a + b) + (c + d) + ((-a) + (-c)) = b + d := by
        intro a b c d
        calc (a + b) + (c + d) + ((-a) + (-c))
            = (a + (-a)) + (c + (-c)) + (b + d) := by ac_rfl
          _ = 0 + 0 + (b + d) := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
          _ = b + d := by rw [Q.zero_add, Q.zero_add]
      exact this _ _ _ _
    have hR : (f.seq m + g.seq n) + ((-g.seq m) + (-f.seq n)) =
              (f.seq m - f.seq n) + (g.seq n - g.seq m) := by
      simp only [Q.sub_eq_add_neg]; ac_rfl
    rw [hL, hR] at hsub
    exact hsub
  have hcontra := Q.le_trans hsum_ge hsum_le
  have hsub2 := Q.add_le_add_right hcontra (-Q.invNat (K + 1) (by omega))
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub2
  have hpos := Q.invNat_pos (K + 1) (by omega)
  exact hpos.2 (Q.le_antisymm hpos.1 hsub2)

end PreR

def R : Type := Quotient PreR.setoid

namespace R

def mk (f : PreR) : R := Quotient.mk PreR.setoid f
theorem sound {f g : PreR} (h : PreR.eqv f g) : mk f = mk g := Quotient.sound h
theorem exact {f g : PreR} (h : mk f = mk g) : PreR.eqv f g := Quotient.exact h

def ofQ (q : Q) : R := mk (PreR.ofQ q)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
instance : OfNat R n where ofNat := ofNat n

def add : R → R → R :=
  Quotient.lift₂ (fun f g => mk (PreR.add f g))
    (fun _ _ _ _ hf hg => sound (PreR.add_wd hf hg))

def neg : R → R :=
  Quotient.lift (fun f => mk (PreR.neg f))
    (fun _ _ hf => sound (PreR.neg_wd hf))

def sub (a b : R) : R := add a (neg b)

noncomputable def mul : R → R → R :=
  Quotient.lift₂ (fun f g => mk (PreR.mul f g))
    (fun _ _ _ _ hf hg => sound (PreR.mul_wd hf hg))

def le : R → R → Prop :=
  Quotient.lift₂ PreR.le
    (fun _ _ _ _ hf hg => propext (PreR.le_wd hf hg))

def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : Add R where add := add
instance : Neg R where neg := neg
instance : Sub R where sub := sub
noncomputable instance : Mul R where mul := mul
instance : LE R where le := le
instance : LT R where lt := lt

-- Helper: two sequences within 1/(k+1) of the same Q-sequence are equivalent
private theorem eqv_of_close {f g : PreR} {s : Nat → Q}
    (hf : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - s n) ≤ Q.invNat (k + 1) (by omega))
    (hg : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (g.seq n - s n) ≤ Q.invNat (k + 1) (by omega)) :
    PreR.eqv f g := by
  intro k
  obtain ⟨N1, hN1⟩ := hf (2 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := hg (2 * (k + 1) - 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv] at h1
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); rw [hinv, Q.abs_sub_comm] at h2
  have hsp : f.seq n - g.seq n = (f.seq n - s n) + (s n - g.seq n) := by
    simp only [Q.sub_eq_add_neg]
    calc f.seq n + -g.seq n = (f.seq n + -g.seq n) + 0 := (Q.add_zero _).symm
      _ = (f.seq n + -g.seq n) + (s n + -s n) := by rw [Q.add_neg_cancel]
      _ = (f.seq n + -s n) + (s n + -g.seq n) := by ac_rfl
  rw [hsp]
  exact Q.le_trans (Q.abs_add _ _) (Q.le_trans (Q.add_le_add h1 h2) (by rw [Q.invNat_half]; exact Q.le_refl _))

private theorem close_add {f g : PreR} {sf sg : Nat → Q}
    (hf : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - sf n) ≤ Q.invNat (k + 1) (by omega))
    (hg : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (g.seq n - sg n) ≤ Q.invNat (k + 1) (by omega)) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs ((PreR.add f g).seq n - (sf n + sg n)) ≤ Q.invNat (k + 1) (by omega) := by
  intro k
  obtain ⟨N0, hN0⟩ := PreR.add_seq_eqv f g (2 * (k + 1) - 1)
  obtain ⟨N1, hN1⟩ := hf (4 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := hg (4 * (k + 1) - 1)
  refine ⟨Nat.max N0 (Nat.max N1 N2), fun n hn => ?_⟩
  have hinv2 := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have hinv4 := Q.invNat_congr (show 0 < 4 * (k + 1) - 1 + 1 by omega) (show 0 < 4 * (k + 1) by omega) (by omega)
  have h0 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv2] at h0
  have h1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn); rw [hinv4] at h1
  have h2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn); rw [hinv4] at h2
  have hsp : (PreR.add f g).seq n - (sf n + sg n) =
             ((PreR.add f g).seq n - (f.seq n + g.seq n)) + ((f.seq n - sf n) + (g.seq n - sg n)) := by
    simp only [Q.sub_eq_add_neg, Q.neg_add]
    calc (PreR.add f g).seq n + (-sf n + -sg n)
        = (PreR.add f g).seq n + (-sf n + -sg n) + (0 + 0) := by rw [Q.add_zero, Q.add_zero]
      _ = (PreR.add f g).seq n + (-sf n + -sg n) + ((f.seq n + -f.seq n) + (g.seq n + -g.seq n)) := by
          rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = (PreR.add f g).seq n + (-f.seq n + -g.seq n) + (f.seq n + -sf n + (g.seq n + -sg n)) := by ac_rfl
  rw [hsp]
  have hhalf4 : Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) =
                Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.invNat_congr (show 0 < 4 * (k + 1) by omega) (show 0 < 2 * (2 * (k + 1)) by omega) (by omega)]
    exact Q.invNat_half (2 * (k + 1)) (by omega)
  calc Q.abs (((PreR.add f g).seq n - (f.seq n + g.seq n)) + ((f.seq n - sf n) + (g.seq n - sg n)))
      ≤ Q.abs ((PreR.add f g).seq n - (f.seq n + g.seq n)) +
        (Q.abs (f.seq n - sf n) + Q.abs (g.seq n - sg n)) := Q.le_trans (Q.abs_add _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add _ _))
    _ ≤ Q.invNat (2 * (k + 1)) (by omega) + (Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) :=
        Q.add_le_add h0 (Q.add_le_add h1 h2)
    _ = Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := by rw [hhalf4]
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

private theorem close_mul {f g : PreR} {sf sg : Nat → Q}
    (hf : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - sf n) ≤ Q.invNat (k + 1) (by omega))
    (hg : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (g.seq n - sg n) ≤ Q.invNat (k + 1) (by omega))
    (hsf : ∃ M : Nat, 0 < M ∧ ∀ n, Q.abs (sf n) ≤ Q.ofNat M) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs ((PreR.mul f g).seq n - (sf n * sg n)) ≤ Q.invNat (k + 1) (by omega) := by
  intro k
  obtain ⟨M1, hM1p, hM1⟩ := hsf
  obtain ⟨M2, hM2p, hM2⟩ := PreR.bounded g
  let B := Nat.max M1 M2
  have hBp : 0 < B := Nat.lt_of_lt_of_le hM1p (Nat.le_max_left _ _)
  have h4Bk : 0 < 4 * B * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hBp) (by omega)
  have hBk4 : 0 < B * (4 * (k + 1)) := Nat.mul_pos hBp (by omega)
  obtain ⟨N0, hN0⟩ := PreR.mul_seq_eqv f g (2 * (k + 1) - 1)
  obtain ⟨N1, hN1⟩ := hf (4 * B * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := hg (4 * B * (k + 1) - 1)
  refine ⟨Nat.max N0 (Nat.max N1 N2), fun n hn => ?_⟩
  have hinv2 := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have hinvB := Q.invNat_congr (show 0 < 4 * B * (k + 1) - 1 + 1 by omega) hBk4 (by
    have := Nat.sub_add_cancel h4Bk; rw [this]; ac_rfl)
  have h0 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv2] at h0
  have h1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn); rw [hinvB] at h1
  have h2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn); rw [hinvB] at h2
  have hB0 : (0 : Q) ≤ Q.ofNat B := Q.ofNat_nonneg B
  have hgb : Q.abs (g.seq n) ≤ Q.ofNat B := Q.le_trans (hM2 n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
  have hsfb : Q.abs (sf n) ≤ Q.ofNat B := Q.le_trans (hM1 n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
  have hsp : (PreR.mul f g).seq n - sf n * sg n =
             ((PreR.mul f g).seq n - f.seq n * g.seq n) +
             ((f.seq n - sf n) * g.seq n + sf n * (g.seq n - sg n)) := by
    simp only [Q.sub_eq_add_neg, Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg]
    calc (PreR.mul f g).seq n + -(sf n * sg n)
        = (PreR.mul f g).seq n + -(sf n * sg n) + (0 + 0) := by rw [Q.add_zero, Q.add_zero]
      _ = (PreR.mul f g).seq n + -(sf n * sg n) +
          ((f.seq n * g.seq n + -(f.seq n * g.seq n)) + (sf n * g.seq n + -(sf n * g.seq n))) := by
          rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = (PreR.mul f g).seq n + -(f.seq n * g.seq n) +
          (f.seq n * g.seq n + -(sf n * g.seq n) + (sf n * g.seq n + -(sf n * sg n))) := by ac_rfl
  rw [hsp]
  have ht1 : Q.abs ((f.seq n - sf n) * g.seq n) ≤ Q.invNat (4 * (k + 1)) (by omega) := by
    rw [Q.abs_mul, Q.mul_comm]
    calc Q.abs (g.seq n) * Q.abs (f.seq n - sf n)
        ≤ Q.ofNat B * Q.invNat (B * (4 * (k + 1))) hBk4 :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hgb (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left h1 hB0)
      _ = Q.invNat (4 * (k + 1)) (by omega) := Q.ofNat_mul_invNat B (4 * (k + 1)) hBp (by omega)
  have ht2 : Q.abs (sf n * (g.seq n - sg n)) ≤ Q.invNat (4 * (k + 1)) (by omega) := by
    rw [Q.abs_mul]
    calc Q.abs (sf n) * Q.abs (g.seq n - sg n)
        ≤ Q.ofNat B * Q.invNat (B * (4 * (k + 1))) hBk4 :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hsfb (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left h2 hB0)
      _ = Q.invNat (4 * (k + 1)) (by omega) := Q.ofNat_mul_invNat B (4 * (k + 1)) hBp (by omega)
  have hhalf4 : Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) =
                Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.invNat_congr (show 0 < 4 * (k + 1) by omega) (show 0 < 2 * (2 * (k + 1)) by omega) (by omega)]
    exact Q.invNat_half (2 * (k + 1)) (by omega)
  calc Q.abs (((PreR.mul f g).seq n - f.seq n * g.seq n) + ((f.seq n - sf n) * g.seq n + sf n * (g.seq n - sg n)))
      ≤ Q.abs ((PreR.mul f g).seq n - f.seq n * g.seq n) +
        (Q.abs ((f.seq n - sf n) * g.seq n) + Q.abs (sf n * (g.seq n - sg n))) :=
        Q.le_trans (Q.abs_add _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add _ _))
    _ ≤ Q.invNat (2 * (k + 1)) (by omega) + (Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) :=
        Q.add_le_add h0 (Q.add_le_add ht1 ht2)
    _ = Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) := by rw [hhalf4]
    _ = Q.invNat (k + 1) (by omega) := Q.invNat_half (k + 1) (by omega)

private theorem close_self (f : PreR) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - f.seq n) ≤ Q.invNat (k + 1) (by omega) := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _

-- Ring axioms for R
theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply sound
  apply eqv_of_close (s := fun n => f.seq n + g.seq n)
  · exact PreR.add_seq_eqv f g
  · intro k; obtain ⟨N, hN⟩ := PreR.add_seq_eqv g f k
    refine ⟨N, fun n hn => by rw [Q.add_comm (f.seq n)]; exact hN n hn⟩

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply sound
  apply eqv_of_close (s := fun n => f.seq n + g.seq n + h.seq n)
  · exact close_add (PreR.add_seq_eqv f g) (close_self h)
  · intro k
    obtain ⟨N, hN⟩ := close_add (close_self f) (PreR.add_seq_eqv g h) k
    refine ⟨N, fun n hn => by rw [Q.add_assoc]; exact hN n hn⟩

theorem zero_add (a : R) : (0 : R) + a = a := by
  induction a using Quotient.ind with | _ f =>
  apply sound
  apply eqv_of_close (s := fun n => f.seq n)
  · intro k; obtain ⟨N, hN⟩ := PreR.add_seq_eqv (PreR.ofQ 0) f k
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn; change Q.abs ((PreR.add (PreR.ofQ 0) f).seq n - (0 + f.seq n)) ≤ _ at this
    rwa [Q.zero_add] at this
  · exact close_self f

theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = (0 : R) := by
  induction a using Quotient.ind with | _ f =>
  apply sound
  apply eqv_of_close (s := fun _ => (0 : Q))
  · intro k; obtain ⟨N, hN⟩ := PreR.add_seq_eqv f (PreR.neg f) k
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn; change Q.abs ((PreR.add f (PreR.neg f)).seq n - (f.seq n + -(f.seq n))) ≤ _ at this
    rwa [Q.add_neg_cancel] at this
  · exact close_self (PreR.ofQ 0)

theorem neg_add_cancel (a : R) : (-a) + a = (0 : R) := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem sub_self (a : R) : a - a = (0 : R) := add_neg_cancel a

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply sound
  apply eqv_of_close (s := fun n => f.seq n * g.seq n)
  · exact PreR.mul_seq_eqv f g
  · intro k; obtain ⟨N, hN⟩ := PreR.mul_seq_eqv g f k
    refine ⟨N, fun n hn => by rw [Q.mul_comm (f.seq n)]; exact hN n hn⟩

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply sound
  obtain ⟨Mf, hMfp, hMf⟩ := PreR.bounded f
  obtain ⟨Mg, hMgp, hMg⟩ := PreR.bounded g
  have hfg_bd : ∃ M : Nat, 0 < M ∧ ∀ n, Q.abs (f.seq n * g.seq n) ≤ Q.ofNat M := by
    refine ⟨Mf * Mg, Nat.mul_pos hMfp hMgp, fun n => ?_⟩
    rw [Q.abs_mul]
    have hmul : Q.ofNat Mf * Q.ofNat Mg = Q.ofNat (Mf * Mg) := by
      apply Q.sound; unfold PreQ.eqv PreQ.mul PreQ.ofNat; simp [Int.natCast_mul]
    rw [← hmul]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hMf n) (Q.abs_nonneg _))
                     (Q.mul_le_mul_of_nonneg_left (hMg n) (Q.ofNat_nonneg Mf))
  apply eqv_of_close (s := fun n => f.seq n * g.seq n * h.seq n)
  · exact close_mul (PreR.mul_seq_eqv f g) (close_self h) hfg_bd
  · intro k
    obtain ⟨N, hN⟩ := close_mul (close_self f) (PreR.mul_seq_eqv g h) (PreR.bounded f) k
    refine ⟨N, fun n hn => by rw [Q.mul_assoc]; exact hN n hn⟩

theorem one_mul (a : R) : (1 : R) * a = a := by
  induction a using Quotient.ind with | _ f =>
  apply sound
  apply eqv_of_close (s := fun n => f.seq n)
  · intro k; obtain ⟨N, hN⟩ := PreR.mul_seq_eqv (PreR.ofQ 1) f k
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn; change Q.abs ((PreR.mul (PreR.ofQ 1) f).seq n - (1 * f.seq n)) ≤ _ at this
    rwa [Q.one_mul] at this
  · exact close_self f

theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : (0 : R) * a = (0 : R) := by
  induction a using Quotient.ind with | _ f =>
  apply sound
  apply eqv_of_close (s := fun _ => (0 : Q))
  · intro k; obtain ⟨N, hN⟩ := PreR.mul_seq_eqv (PreR.ofQ 0) f k
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn; change Q.abs ((PreR.mul (PreR.ofQ 0) f).seq n - (0 * f.seq n)) ≤ _ at this
    rwa [Q.zero_mul] at this
  · exact close_self (PreR.ofQ 0)

theorem mul_zero (a : R) : a * (0 : R) = (0 : R) := by rw [mul_comm, zero_mul]

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply sound
  obtain ⟨Mf, hMfp, hMf⟩ := PreR.bounded f
  obtain ⟨Mg, hMgp, hMg⟩ := PreR.bounded g
  have hfg_bd : ∃ M : Nat, 0 < M ∧ ∀ n, Q.abs (f.seq n + g.seq n) ≤ Q.ofNat M := by
    refine ⟨Mf + Mg, by omega, fun n => ?_⟩
    have hadd : Q.ofNat Mf + Q.ofNat Mg = Q.ofNat (Mf + Mg) := by
      apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.ofNat; dsimp; omega
    rw [← hadd]
    exact Q.le_trans (Q.abs_add _ _) (Q.add_le_add (hMf n) (hMg n))
  apply eqv_of_close (s := fun n => (f.seq n + g.seq n) * h.seq n)
  · exact close_mul (PreR.add_seq_eqv f g) (close_self h) hfg_bd
  · intro k
    obtain ⟨N, hN⟩ := close_add (PreR.mul_seq_eqv f h) (PreR.mul_seq_eqv g h) k
    refine ⟨N, fun n hn => by rw [Q.add_mul]; exact hN n hn⟩

theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  rw [mul_comm, add_mul, mul_comm c a, mul_comm b a]

instance : Std.Associative (· + · : R → R → R) where assoc := add_assoc
instance : Std.Commutative (· + · : R → R → R) where comm := add_comm
instance : Std.Associative (· * · : R → R → R) where assoc := mul_assoc
instance : Std.Commutative (· * · : R → R → R) where comm := mul_comm

theorem neg_neg (a : R) : -(-a) = a := by
  induction a using Quotient.ind with | _ f =>
  apply sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (-(-(f.seq n)) - f.seq n) ≤ _
  rw [Q.neg_neg, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _

theorem neg_zero : -(0 : R) = (0 : R) := by
  have h := add_neg_cancel (0 : R); rwa [zero_add] at h

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by ac_rfl
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := zero_add 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = (-a) + (-b) := by rw [neg_add_cancel, zero_add]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  calc (-a) * b = -(a * b) + (a * b + (-a) * b) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

-- Order axioms for R
theorem le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ f =>
  exact (PreR.eqv_iff_le_and_le.mp (PreR.eqv_refl f)).1

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * (k + 1) - 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv] at ha
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); rw [hinv] at hb
  calc f.seq n ≤ g.seq n + Q.invNat (2 * (k + 1)) (by omega) := ha
    _ ≤ (h.seq n + Q.invNat (2 * (k + 1)) (by omega)) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add_right hb _
    _ = h.seq n + (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega)) := by ac_rfl
    _ = h.seq n + Q.invNat (k + 1) (by omega) := by rw [Q.invNat_half]

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  exact sound (PreR.eqv_iff_le_and_le.mpr ⟨h1, h2⟩)

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  exact PreR.le_total f g

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) where trans := le_trans

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) where trans := lt_of_lt_of_le
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) where trans := lt_of_le_of_lt
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) where trans := lt_trans

theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => h.2 (le_antisymm h.1 hba)

theorem lt_of_not_le {a b : R} (h : ¬ (b ≤ a)) : a < b := by
  rcases le_total a b with hab | hba
  · exact ⟨hab, fun heq => h (heq ▸ le_refl a)⟩
  · exact False.elim (h hba)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ p =>
  intro k
  obtain ⟨N0, hN0⟩ := PreR.add_seq_eqv f p (3 * (k + 1) - 1)
  obtain ⟨N1, hN1⟩ := PreR.add_seq_eqv g p (3 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := h (3 * (k + 1) - 1)
  refine ⟨Nat.max (Nat.max N0 N1) N2, fun n hn => ?_⟩
  have h3 : 0 < 3 * (k + 1) := by omega
  have hinv := Q.invNat_congr (show 0 < 3 * (k + 1) - 1 + 1 by omega) h3 (by omega)
  have h0 := hN0 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn); rw [hinv] at h0
  have h1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn); rw [hinv, Q.abs_sub_comm] at h1
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); rw [hinv] at h2
  have h0' : (PreR.add f p).seq n ≤ (f.seq n + p.seq n) + Q.invNat (3 * (k + 1)) h3 := by
    have := Q.add_le_add_right (Q.abs_le_iff.mp h0).2 (f.seq n + p.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this; exact this
  have h1' : g.seq n + p.seq n ≤ (PreR.add g p).seq n + Q.invNat (3 * (k + 1)) h3 := by
    have := Q.add_le_add_right (Q.abs_le_iff.mp h1).2 ((PreR.add g p).seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
    rwa [Q.add_comm (Q.invNat _ _)] at this
  have h3sum : Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3 =
               Q.invNat (k + 1) (by omega) := by
    apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.invNat; dsimp; simp only [Int.one_mul]
    have hgen : ∀ s : Int, ((3 * s + 3 * s) * (3 * s) + 3 * s * (3 * s)) * s = 3 * s * (3 * s) * (3 * s) := by
      intro s
      have h1 : (3 * s + 3 * s) * (3 * s) + 3 * s * (3 * s) = 3 * (3 * s * (3 * s)) := by
        rw [Int.add_mul]
        have hx : ∀ x : Int, x + x + x = 3 * x := by intro x; omega
        exact hx _
      rw [h1]; ac_rfl
    exact hgen ((k : Int) + 1)
  calc (PreR.add f p).seq n ≤ (f.seq n + p.seq n) + Q.invNat (3 * (k + 1)) h3 := h0'
    _ ≤ ((g.seq n + Q.invNat (3 * (k + 1)) h3) + p.seq n) + Q.invNat (3 * (k + 1)) h3 :=
        Q.add_le_add_right (Q.add_le_add_right h2 _) _
    _ = (g.seq n + p.seq n) + (Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3) := by ac_rfl
    _ ≤ ((PreR.add g p).seq n + Q.invNat (3 * (k + 1)) h3) +
        (Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3) := Q.add_le_add_right h1' _
    _ = (PreR.add g p).seq n + (Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3 + Q.invNat (3 * (k + 1)) h3) := by ac_rfl
    _ = (PreR.add g p).seq n + Q.invNat (k + 1) (by omega) := by rw [h3sum]

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := add_le_add_right h1 c
  have h2' := add_le_add_right h2 b
  rw [add_comm c b, add_comm d b] at h2'
  exact le_trans h1' h2'

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h ((-a) + (-b))
  have hL : a + ((-a) + (-b)) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hR : b + ((-a) + (-b)) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hL, hR] at h1; exact h1

theorem mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  intro k
  obtain ⟨Mf, hMfp, hMf⟩ := PreR.bounded f
  obtain ⟨Mg, hMgp, hMg⟩ := PreR.bounded g
  let B := Nat.max Mf Mg
  have hBp : 0 < B := Nat.lt_of_lt_of_le hMfp (Nat.le_max_left _ _)
  have h4 : 0 < 4 * (k + 1) := by omega
  have h4B : 0 < 4 * B * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hBp) (by omega)
  have hB4 : 0 < B * (4 * (k + 1)) := Nat.mul_pos hBp h4
  obtain ⟨N0, hN0⟩ := PreR.mul_seq_eqv f g (4 * (k + 1) - 1)
  obtain ⟨N1, hN1⟩ := ha (4 * B * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := hb (4 * B * (k + 1) - 1)
  refine ⟨Nat.max N0 (Nat.max N1 N2), fun n hn => ?_⟩
  have hinv4 := Q.invNat_congr (show 0 < 4 * (k + 1) - 1 + 1 by omega) h4 (by omega)
  have hinvB := Q.invNat_congr (show 0 < 4 * B * (k + 1) - 1 + 1 by omega) hB4 (by
    have := Nat.sub_add_cancel h4B; rw [this]; ac_rfl)
  have h0 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv4, Q.abs_sub_comm] at h0
  have h1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn); rw [hinvB] at h1
  have h2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn); rw [hinvB] at h2
  let e := Q.invNat (B * (4 * (k + 1))) hB4
  have he0 : (0 : Q) ≤ e := Q.invNat_nonneg _ _
  have h1' : (0 : Q) ≤ f.seq n + e := h1
  have h2' : (0 : Q) ≤ g.seq n + e := h2
  have hprod : (0 : Q) ≤ (f.seq n + e) * (g.seq n + e) := Q.mul_nonneg h1' h2'
  have hf_le : f.seq n ≤ Q.ofNat B :=
    Q.le_trans (Q.le_abs_self _) (Q.le_trans (hMf n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _)))
  have hg_le : g.seq n ≤ Q.ofNat B :=
    Q.le_trans (Q.le_abs_self _) (Q.le_trans (hMg n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _)))
  have he_le : e ≤ Q.ofNat B := by
    have h1le : e ≤ Q.ofNat 1 := by
      change PreQ.le (PreQ.invNat _ _) (PreQ.ofNat 1); unfold PreQ.le PreQ.invNat PreQ.ofNat; dsimp
      have : (1 : Int) ≤ ((B * (4 * (k + 1)) : Nat) : Int) := by omega
      simp only [Int.one_mul, Int.natCast_mul] at *; exact this
    exact Q.le_trans h1le (Q.ofNat_le_ofNat hBp)
  have hBe : Q.ofNat B * e = Q.invNat (4 * (k + 1)) h4 := Q.ofNat_mul_invNat B (4 * (k + 1)) hBp h4
  have hfe : f.seq n * e ≤ Q.invNat (4 * (k + 1)) h4 := by
    rw [← hBe]; exact Q.mul_le_mul_of_nonneg_right hf_le he0
  have hge : g.seq n * e ≤ Q.invNat (4 * (k + 1)) h4 := by
    rw [← hBe]; exact Q.mul_le_mul_of_nonneg_right hg_le he0
  have hee : e * e ≤ Q.invNat (4 * (k + 1)) h4 := by
    rw [← hBe]; exact Q.mul_le_mul_of_nonneg_right he_le he0
  have h0' : f.seq n * g.seq n ≤ (PreR.mul f g).seq n + Q.invNat (4 * (k + 1)) h4 := by
    have := Q.add_le_add_right (Q.abs_le_iff.mp h0).2 ((PreR.mul f g).seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this; exact this
  have hexp : (f.seq n + e) * (g.seq n + e) = f.seq n * g.seq n + (f.seq n * e + g.seq n * e + e * e) := by
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm e (g.seq n)]; ac_rfl
  have hhalf4 : Q.invNat (4 * (k + 1)) h4 + Q.invNat (4 * (k + 1)) h4 = Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.invNat_congr h4 (show 0 < 2 * (2 * (k + 1)) by omega) (by omega)]
    exact Q.invNat_half (2 * (k + 1)) (by omega)
  change (0 : Q) ≤ (PreR.mul f g).seq n + Q.invNat (k + 1) (by omega)
  calc (0 : Q) ≤ (f.seq n + e) * (g.seq n + e) := hprod
    _ = f.seq n * g.seq n + (f.seq n * e + g.seq n * e + e * e) := hexp
    _ ≤ ((PreR.mul f g).seq n + Q.invNat (4 * (k + 1)) h4) +
        (Q.invNat (4 * (k + 1)) h4 + Q.invNat (4 * (k + 1)) h4 + Q.invNat (4 * (k + 1)) h4) :=
        Q.add_le_add h0' (Q.add_le_add (Q.add_le_add hfe hge) hee)
    _ = (PreR.mul f g).seq n +
        ((Q.invNat (4 * (k + 1)) h4 + Q.invNat (4 * (k + 1)) h4) +
         (Q.invNat (4 * (k + 1)) h4 + Q.invNat (4 * (k + 1)) h4)) := by ac_rfl
    _ = (PreR.mul f g).seq n + (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega)) := by
        rw [hhalf4]
    _ = (PreR.mul f g).seq n + Q.invNat (k + 1) (by omega) := by rw [Q.invNat_half]

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  have hba : (0 : R) ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have hmul : (0 : R) ≤ c * (b - a) := mul_nonneg hc hba
  have := add_le_add_right hmul (c * a)
  rw [zero_add] at this
  have heq : c * (b - a) + c * a = c * b := by
    rw [sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero]
  rwa [heq] at this

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem ofQ_add (a b : Q) : ofQ (a + b) = ofQ a + ofQ b := by
  apply sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a + b) - (a + b)) ≤ _
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _

theorem ofQ_neg (a : Q) : ofQ (-a) = -(ofQ a) := by
  apply sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((-a) - (-a)) ≤ _
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _

theorem ofQ_sub (a b : Q) : ofQ (a - b) = ofQ a - ofQ b := by
  rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg]; rfl

theorem ofQ_mul (a b : Q) : ofQ (a * b) = ofQ a * ofQ b := by
  apply sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a * b) - (a * b)) ≤ _
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _

theorem ofQ_le_iff {a b : Q} : ofQ a ≤ ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Q.le_of_forall_add_invNat; intro k
    obtain ⟨N, hN⟩ := h k
    exact hN N (Nat.le_refl N)
  · intro h k
    refine ⟨0, fun _ _ => ?_⟩
    exact Q.le_trans h (by
      have := Q.add_le_add_right (Q.invNat_nonneg (k + 1) (by omega)) b
      rwa [Q.zero_add, Q.add_comm] at this)

theorem ofQ_lt_iff {a b : Q} : ofQ a < ofQ b ↔ a < b := by
  constructor
  · intro h
    refine ⟨ofQ_le_iff.mp h.1, fun heq => h.2 (congrArg ofQ heq)⟩
  · intro h
    refine ⟨ofQ_le_iff.mpr h.1, fun heq => h.2 ?_⟩
    exact Q.le_antisymm (ofQ_le_iff.mp (heq ▸ le_refl _)) (ofQ_le_iff.mp (heq ▸ le_refl _))

theorem lt_pos_exists_inv {a : R} (ha : (0 : R) < a) :
    ∃ k : Nat, ofQ (Q.invNat (k + 1) (by omega)) ≤ a := by
  induction a using Quotient.ind with | _ f =>
  have hnot : ¬ PreR.le f (PreR.ofQ 0) := not_le_of_lt ha
  have hex : ∃ k : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧ Q.invNat (k + 1) (by omega) ≤ f.seq n := by
    apply Classical.byContradiction; intro h
    apply hnot; intro k
    apply Classical.byContradiction; intro hN
    apply h; refine ⟨k, fun N => ?_⟩
    apply Classical.byContradiction; intro hall
    apply hN; refine ⟨N, fun n hn => ?_⟩
    rcases Q.le_total (f.seq n) (0 + Q.invNat (k + 1) (by omega)) with hle | hge
    · exact hle
    · rw [Q.zero_add] at hge; exact False.elim (hall ⟨n, hn, hge⟩)
  obtain ⟨k, hk⟩ := hex
  refine ⟨2 * (k + 1) - 1, ?_⟩
  have hinv2 := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  change PreR.le (PreR.ofQ (Q.invNat (2 * (k + 1) - 1 + 1) (by omega))) f
  intro j
  let M := Nat.max (4 * (k + 1)) (2 * (j + 1))
  obtain ⟨m, hmM, hm⟩ := hk M
  refine ⟨M, fun n hn => ?_⟩
  change Q.invNat (2 * (k + 1) - 1 + 1) (by omega) ≤ f.seq n + Q.invNat (j + 1) (by omega)
  rw [hinv2]
  have hfc := (Q.abs_le_iff.mp (f.cauchy m n)).2
  have hm_inv : Q.invNat (m + 1) (by omega) ≤ Q.invNat (4 * (k + 1)) (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hmM) (Nat.le_succ m))
  have hn_inv : Q.invNat (n + 1) (by omega) ≤ Q.invNat (4 * (k + 1)) (by omega) :=
    Q.invNat_le_invNat (by omega) (by omega) (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_succ n))
  have hhalf4 : Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) =
                Q.invNat (2 * (k + 1)) (by omega) := by
    rw [Q.invNat_congr (show 0 < 4 * (k + 1) by omega) (show 0 < 2 * (2 * (k + 1)) by omega) (by omega)]
    exact Q.invNat_half (2 * (k + 1)) (by omega)
  have hdiff : f.seq m - f.seq n ≤ Q.invNat (2 * (k + 1)) (by omega) :=
    Q.le_trans hfc (Q.le_trans (Q.add_le_add hm_inv hn_inv) (by rw [hhalf4]; exact Q.le_refl _))
  have hfn : Q.invNat (2 * (k + 1)) (by omega) ≤ f.seq n := by
    have h1 := Q.add_le_add_right hdiff (f.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
    have h2 : Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega) ≤
              Q.invNat (2 * (k + 1)) (by omega) + f.seq n := by
      rw [Q.invNat_half (k + 1) (by omega)]; exact Q.le_trans hm h1
    have h3 := Q.add_le_add_right h2 (-Q.invNat (2 * (k + 1)) (by omega))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_comm (Q.invNat _ _), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
    exact h3
  have hadd0 := Q.add_le_add_right (Q.invNat_nonneg (j + 1) (by omega)) (f.seq n)
  rw [Q.zero_add, Q.add_comm] at hadd0
  exact Q.le_trans hfn hadd0

theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  obtain ⟨ka, hka⟩ := lt_pos_exists_inv ha
  obtain ⟨kb, hkb⟩ := lt_pos_exists_inv hb
  have hpos_q : (0 : Q) < Q.invNat (ka + 1) (by omega) * Q.invNat (kb + 1) (by omega) := by
    constructor
    · exact Q.mul_nonneg (Q.invNat_nonneg _ _) (Q.invNat_nonneg _ _)
    · intro h0
      have heq := Q.exact h0
      unfold PreQ.eqv PreQ.ofNat PreQ.mul PreQ.invNat at heq
      simp at heq
  have hpos_r : (0 : R) < ofQ (Q.invNat (ka + 1) (by omega)) * ofQ (Q.invNat (kb + 1) (by omega)) := by
    rw [← ofQ_mul]; exact ofQ_lt_iff.mpr hpos_q
  have hle : ofQ (Q.invNat (ka + 1) (by omega)) * ofQ (Q.invNat (kb + 1) (by omega)) ≤ a * b :=
    le_trans (mul_le_mul_of_nonneg_right hka (ofQ_le_iff.mpr (Q.invNat_nonneg _ _)))
             (mul_le_mul_of_nonneg_left hkb ha.1)
  exact lt_of_lt_of_le hpos_r hle

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  have hba : (0 : R) < b - a := by
    constructor
    · have := add_le_add_right h.1 (-a); rwa [add_neg_cancel] at this
    · intro h0; apply h.2
      have := congrArg (fun x => x + a) h0
      rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
      exact this
  have hp := mul_pos hc hba
  have hle := add_le_add_right hp.1 (c * a)
  rw [zero_add] at hle
  have heq : c * (b - a) + c * a = c * b := by
    rw [sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero]
  rw [heq] at hle
  refine ⟨hle, fun hEq => hp.2 ?_⟩
  have := congrArg (fun x => x + -(c * a)) hEq
  rw [add_neg_cancel, ← mul_neg, ← mul_add] at this
  exact this

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem le_of_mul_le_mul_right {a b c : R} (h : a * c ≤ b * c) (hc : (0 : R) < c) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · have hlt : b < a := ⟨hba, fun h' => heq h'.symm⟩
      exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_right hlt hc) h)

theorem lt_of_mul_lt_mul_right {a b c : R} (h : a * c < b * c) (hc : (0 : R) < c) : a < b := by
  apply lt_of_not_le; intro hba
  exact not_le_of_lt h (mul_le_mul_of_nonneg_right hba hc.1)

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have := congrArg (fun x => x + -c) heq
  rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h1' := add_lt_add_right h1 c
  have h2' := add_lt_add_right h2 b
  rw [add_comm c b, add_comm d b] at h2'
  exact lt_trans h1' h2'

open Classical in
noncomputable def abs (a : R) : R := if (0 : R) ≤ a then a else -a

open Classical in
noncomputable def max (a b : R) : R := if a ≤ b then b else a

open Classical in
noncomputable def min (a b : R) : R := if a ≤ b then a else b

theorem abs_of_nonneg {a : R} (ha : (0 : R) ≤ a) : abs a = a := by unfold abs; simp [ha]

theorem abs_of_nonpos {a : R} (ha : a ≤ (0 : R)) : abs a = -a := by
  unfold abs; split
  · rename_i h; have := le_antisymm ha h; rw [this, neg_zero]
  · rfl

theorem abs_nonneg (a : R) : (0 : R) ≤ abs a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]; exact ha
  · rw [abs_of_nonpos ha]; have := neg_le_neg ha; rwa [neg_zero] at this

theorem le_abs_self (a : R) : a ≤ abs a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]; exact le_refl a
  · rw [abs_of_nonpos ha]; exact le_trans ha (by have := neg_le_neg ha; rwa [neg_zero] at this)

theorem neg_le_abs_self (a : R) : -a ≤ abs a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]; exact le_trans (by have := neg_le_neg ha; rwa [neg_zero] at this) ha
  · rw [abs_of_nonpos ha]; exact le_refl (-a)

theorem abs_le_iff {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨by have := neg_le_neg (le_trans (neg_le_abs_self a) h); rwa [neg_neg] at this,
           le_trans (le_abs_self a) h⟩
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]; have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_neg (a : R) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le_iff]; exact ⟨neg_le_neg (le_abs_self a), neg_le_abs_self a⟩
  · rw [abs_le_iff]
    exact ⟨by have := neg_le_neg (le_abs_self (-a)); rwa [neg_neg] at this,
           by have := neg_le_abs_self (-a); rwa [neg_neg] at this⟩

theorem abs_add (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    exact add_le_add (by have := neg_le_neg (neg_le_abs_self a); rwa [neg_neg] at this)
                     (by have := neg_le_neg (neg_le_abs_self b); rwa [neg_neg] at this)
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [← h, abs_neg]

theorem abs_eq_zero_iff {a : R} : abs a = (0 : R) ↔ a = (0 : R) := by
  constructor
  · intro h
    have hle : abs a ≤ (0 : R) := h ▸ le_refl (0 : R)
    have hle' := abs_le_iff.mp hle
    rw [neg_zero] at hle'
    exact le_antisymm hle'.2 hle'.1
  · intro h; rw [h, abs_of_nonneg (le_refl 0)]

theorem le_max_left (a b : R) : a ≤ max a b := by
  unfold max; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : R) : b ≤ max a b := by
  unfold max; split
  · exact le_refl b
  · rename_i h; rcases le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem max_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  unfold max; split <;> assumption

theorem min_le_left (a b : R) : min a b ≤ a := by
  unfold min; split
  · exact le_refl a
  · rename_i h; rcases le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem min_le_right (a b : R) : min a b ≤ b := by
  unfold min; split
  · assumption
  · exact le_refl b

theorem le_min {a b c : R} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  unfold min; split <;> assumption

theorem two_mul_max (a b : R) : (2 : R) * max a b = a + b + abs (a - b) := by
  have h2 : ∀ x : R, (2 : R) * x = x + x := by
    intro x
    have h11 : (2 : R) = (1 : R) + (1 : R) := by
      change ofQ (Q.ofNat 2) = ofQ (Q.ofNat 1) + ofQ (Q.ofNat 1)
      rw [← ofQ_add]
      apply sound; intro k; refine ⟨0, fun _ _ => ?_⟩
      change Q.abs (Q.ofNat 2 - (Q.ofNat 1 + Q.ofNat 1)) ≤ _
      have h12 : Q.ofNat 1 + Q.ofNat 1 = Q.ofNat 2 := by apply Q.sound; rfl
      rw [h12, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _
    rw [h11, add_mul, one_mul]
  unfold max; split
  · rename_i hab
    have hsub : a - b ≤ 0 := by have := add_le_add_right hab (-b); rwa [add_neg_cancel] at this
    rw [abs_of_nonpos hsub, h2]
    have hneg : -(a - b) = b - a := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [hneg, sub_eq_add_neg]
    calc b + b = (a + -a) + (b + b) := by rw [add_neg_cancel, zero_add]
      _ = a + b + (b + -a) := by ac_rfl
  · rename_i hnot
    have hba : b ≤ a := (le_total a b).resolve_left hnot
    have hsub : (0 : R) ≤ a - b := by have := add_le_add_right hba (-b); rwa [add_neg_cancel] at this
    rw [abs_of_nonneg hsub, h2, sub_eq_add_neg]
    calc a + a = (b + -b) + (a + a) := by rw [add_neg_cancel, zero_add]
      _ = a + b + (a + -b) := by ac_rfl

theorem exists_nat_ge (a : R) : ∃ N : Nat, a ≤ ofNat N := by
  induction a using Quotient.ind with | _ f =>
  obtain ⟨M, _, hM⟩ := PreR.bounded f
  refine ⟨M, fun k => ⟨0, fun n _ => ?_⟩⟩
  have h1 : f.seq n ≤ Q.ofNat M := Q.le_trans (Q.le_abs_self _) (hM n)
  have h2 := Q.add_le_add_right (Q.invNat_nonneg (k + 1) (by omega)) (Q.ofNat M)
  rw [Q.zero_add, Q.add_comm] at h2
  exact Q.le_trans h1 h2

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

theorem archimedean_pow2 {δ : R} (hδ : (0 : R) < δ) :
    ∃ N : Nat, ofQ (Q.invNat (2 ^ N) (Q.pow2_pos N)) < δ := by
  obtain ⟨k, hk⟩ := lt_pos_exists_inv hδ
  refine ⟨k + 1, ?_⟩
  have hlt_q : Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _) < Q.invNat (k + 1) (by omega) := by
    have hgt : k + 1 < 2 ^ (k + 1) := by have := pow2_ge_succ (k + 1); omega
    constructor
    · exact Q.invNat_le_invNat _ _ (Nat.le_of_lt hgt)
    · intro heq
      have h1 := Q.exact heq
      unfold PreQ.eqv PreQ.invNat at h1; dsimp at h1
      have h2 : ((k + 1 : Nat) : Int) = ((2 ^ (k + 1) : Nat) : Int) := by
        simpa [Int.one_mul] using h1
      have h3 : k + 1 = 2 ^ (k + 1) := Int.ofNat.inj h2
      omega
  exact lt_of_lt_of_le (ofQ_lt_iff.mpr hlt_q) hk

/-! #### Limits of exponentially Cauchy sequences in `R` and Square Roots -/

theorem le_of_forall_add_inv_pow2 {a b : R}
    (h : ∀ k : Nat, a ≤ b + ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k))) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · have hpos : (0 : R) < a - b := by
        constructor
        · have := add_le_add_right hba (-b); rwa [add_neg_cancel] at this
        · intro h0; apply heq
          have := congrArg (fun x => x + b) h0
          rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
          exact this.symm
      obtain ⟨k, hk⟩ := archimedean_pow2 hpos
      have hk' := h k
      have hsub := add_le_add_right hk' (-b)
      rw [add_comm b, add_assoc, add_neg_cancel, add_zero] at hsub
      exact False.elim (not_le_of_lt hk hsub)

private theorem preR_abs_sub_le_of_R {f g : PreR} {c : Q}
    (h : abs (mk f - mk g) ≤ ofQ c) :
    ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - g.seq n) ≤ c + Q.invNat (k + 1) (by omega) := by
  have h1 : mk f ≤ mk g + ofQ c := by
    have ha := (abs_le_iff.mp h).2
    have := add_le_add_right ha (mk g)
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this; exact this
  have h2 : mk g ≤ mk f + ofQ c := by
    have hb := (abs_le_iff.mp h).1
    have := add_le_add_right hb (mk g + ofQ c)
    have hL : -(ofQ c) + (mk g + ofQ c) = mk g := by
      calc -(ofQ c) + (mk g + ofQ c) = mk g + (-(ofQ c) + ofQ c) := by ac_rfl
        _ = mk g := by rw [neg_add_cancel, add_zero]
    have hR : (mk f - mk g) + (mk g + ofQ c) = mk f + ofQ c := by
      rw [sub_eq_add_neg]
      calc mk f + -(mk g) + (mk g + ofQ c) = mk f + (-(mk g) + mk g) + ofQ c := by ac_rfl
        _ = mk f + ofQ c := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at this; exact this
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * (k + 1) - 1)
  obtain ⟨N3, hN3⟩ := PreR.add_seq_eqv g (PreR.ofQ c) (2 * (k + 1) - 1)
  obtain ⟨N4, hN4⟩ := PreR.add_seq_eqv f (PreR.ofQ c) (2 * (k + 1) - 1)
  refine ⟨Nat.max (Nat.max N1 N2) (Nat.max N3 N4), fun n hn => ?_⟩
  have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
  have ha := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn); rw [hinv] at ha
  have hb := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn); rw [hinv] at hb
  have hc1 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn); rw [hinv] at hc1
  have hc2 := hN4 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn); rw [hinv] at hc2
  have hc1' : (PreR.add g (PreR.ofQ c)).seq n ≤ (g.seq n + c) + Q.invNat (2 * (k + 1)) (by omega) := by
    change Q.abs ((PreR.add g (PreR.ofQ c)).seq n - (g.seq n + c)) ≤ _ at hc1
    have := Q.add_le_add_right (Q.abs_le_iff.mp hc1).2 (g.seq n + c)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
    rwa [Q.add_comm (Q.invNat _ _)] at this
  have hc2' : (PreR.add f (PreR.ofQ c)).seq n ≤ (f.seq n + c) + Q.invNat (2 * (k + 1)) (by omega) := by
    change Q.abs ((PreR.add f (PreR.ofQ c)).seq n - (f.seq n + c)) ≤ _ at hc2
    have := Q.add_le_add_right (Q.abs_le_iff.mp hc2).2 (f.seq n + c)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
    rwa [Q.add_comm (Q.invNat _ _)] at this
  have hfg : f.seq n ≤ g.seq n + (c + Q.invNat (k + 1) (by omega)) := by
    calc f.seq n ≤ (PreR.add g (PreR.ofQ c)).seq n + Q.invNat (2 * (k + 1)) (by omega) := ha
      _ ≤ ((g.seq n + c) + Q.invNat (2 * (k + 1)) (by omega)) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add_right hc1' _
      _ = g.seq n + (c + (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega))) := by ac_rfl
      _ = g.seq n + (c + Q.invNat (k + 1) (by omega)) := by rw [Q.invNat_half]
  have hgf : g.seq n ≤ f.seq n + (c + Q.invNat (k + 1) (by omega)) := by
    calc g.seq n ≤ (PreR.add f (PreR.ofQ c)).seq n + Q.invNat (2 * (k + 1)) (by omega) := hb
      _ ≤ ((f.seq n + c) + Q.invNat (2 * (k + 1)) (by omega)) + Q.invNat (2 * (k + 1)) (by omega) := Q.add_le_add_right hc2' _
      _ = f.seq n + (c + (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega))) := by ac_rfl
      _ = f.seq n + (c + Q.invNat (k + 1) (by omega)) := by rw [Q.invNat_half]
  rw [Q.abs_le_iff]
  constructor
  · have hsub := Q.add_le_add_right hgf ((-g.seq n) + (-(c + Q.invNat (k + 1) (by omega))))
    have hL : g.seq n + ((-g.seq n) + (-(c + Q.invNat (k + 1) (by omega)))) = -(c + Q.invNat (k + 1) (by omega)) := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hR : f.seq n + (c + Q.invNat (k + 1) (by omega)) + ((-g.seq n) + (-(c + Q.invNat (k + 1) (by omega)))) = f.seq n - g.seq n := by
      rw [Q.sub_eq_add_neg]
      calc f.seq n + (c + Q.invNat (k + 1) (by omega)) + (-g.seq n + -(c + Q.invNat (k + 1) (by omega)))
          = (f.seq n + -g.seq n) + ((c + Q.invNat (k + 1) (by omega)) + -(c + Q.invNat (k + 1) (by omega))) := by ac_rfl
        _ = f.seq n + -g.seq n := by rw [Q.add_neg_cancel, Q.add_zero]
    rw [hL, hR] at hsub; exact hsub
  · have hsub := Q.add_le_add_right hfg (-g.seq n)
    have hR : g.seq n + (c + Q.invNat (k + 1) (by omega)) + -g.seq n = c + Q.invNat (k + 1) (by omega) := by
      calc g.seq n + (c + Q.invNat (k + 1) (by omega)) + -g.seq n
          = (g.seq n + -g.seq n) + (c + Q.invNat (k + 1) (by omega)) := by ac_rfl
        _ = c + Q.invNat (k + 1) (by omega) := by rw [Q.add_neg_cancel, Q.zero_add]
    rw [hR] at hsub; exact hsub

private theorem pow2_add3_ge (n : Nat) : 4 * (n + 1) ≤ 2 ^ (n + 3) := by
  have h := pow2_ge_succ n
  have h2 : 2 ^ (n + 3) = 8 * 2 ^ n := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
  omega

/-- Limit of a sequence `s : Nat → R` satisfying `|s m - s n| ≤ 2^{-m}` for `m ≤ n`. -/
noncomputable def limPre (s : Nat → R)
    (hs : ∀ m n : Nat, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) : PreR :=
  let rep : Nat → PreR := fun n => Classical.choose (Quotient.exists_rep (s n))
  have hrep : ∀ n, mk (rep n) = s n := fun n => Classical.choose_spec (Quotient.exists_rep (s n))
  { seq := fun n => (rep (n + 3)).seq (4 * (n + 1))
    cauchy := fun m n => by
      have hsym : ∀ a b : Nat, a ≤ b →
          Q.abs ((rep (a + 3)).seq (4 * (a + 1)) - (rep (b + 3)).seq (4 * (b + 1))) ≤
          Q.invNat (a + 1) (by omega) + Q.invNat (b + 1) (by omega) := by
        intro a b hab
        apply Q.le_of_forall_add_invNat; intro k
        have hdiff_R : abs (mk (rep (a + 3)) - mk (rep (b + 3))) ≤ ofQ (Q.invNat (2 ^ (a + 3)) (Q.pow2_pos _)) := by
          rw [hrep, hrep]; exact hs (a + 3) (b + 3) (Nat.add_le_add_right hab 3)
        obtain ⟨N, hN⟩ := preR_abs_sub_le_of_R hdiff_R (4 * (k + 1) - 1)
        let j := Nat.max N (4 * (k + 1))
        have hjN : N ≤ j := Nat.le_max_left _ _
        have hjk : 4 * (k + 1) ≤ j := Nat.le_max_right _ _
        have hinv4 := Q.invNat_congr (show 0 < 4 * (k + 1) - 1 + 1 by omega) (show 0 < 4 * (k + 1) by omega) (by omega)
        have hmid := hN j hjN; rw [hinv4] at hmid
        have hc1 := (rep (a + 3)).cauchy (4 * (a + 1)) j
        have hc2 := (rep (b + 3)).cauchy j (4 * (b + 1))
        have hsp : (rep (a + 3)).seq (4 * (a + 1)) - (rep (b + 3)).seq (4 * (b + 1)) =
                   ((rep (a + 3)).seq (4 * (a + 1)) - (rep (a + 3)).seq j) +
                   (((rep (a + 3)).seq j - (rep (b + 3)).seq j) +
                    ((rep (b + 3)).seq j - (rep (b + 3)).seq (4 * (b + 1)))) := by
          simp only [Q.sub_eq_add_neg]
          calc (rep (a + 3)).seq (4 * (a + 1)) + -(rep (b + 3)).seq (4 * (b + 1))
              = (rep (a + 3)).seq (4 * (a + 1)) + -(rep (b + 3)).seq (4 * (b + 1)) + (0 + 0) := by rw [Q.add_zero, Q.add_zero]
            _ = (rep (a + 3)).seq (4 * (a + 1)) + -(rep (b + 3)).seq (4 * (b + 1)) +
                (((rep (a + 3)).seq j + -(rep (a + 3)).seq j) + ((rep (b + 3)).seq j + -(rep (b + 3)).seq j)) := by
                rw [Q.add_neg_cancel, Q.add_neg_cancel]
            _ = _ := by ac_rfl
        rw [hsp]
        have hj_inv : Q.invNat (j + 1) (by omega) ≤ Q.invNat (4 * (k + 1)) (by omega) :=
          Q.invNat_le_invNat (by omega) (by omega) (by omega)
        have ha_inv : Q.invNat (4 * (a + 1) + 1) (by omega) ≤ Q.invNat (2 * (a + 1)) (by omega) :=
          Q.invNat_le_invNat (by omega) (by omega) (by omega)
        have ha_pow : Q.invNat (2 ^ (a + 3)) (Q.pow2_pos _) ≤ Q.invNat (2 * (a + 1)) (by omega) :=
          Q.invNat_le_invNat (Q.pow2_pos _) (by omega) (Nat.le_trans (by omega) (pow2_add3_ge a))
        have hb_inv : Q.invNat (4 * (b + 1) + 1) (by omega) ≤ Q.invNat (b + 1) (by omega) :=
          Q.invNat_le_invNat (by omega) (by omega) (by omega)
        have h4k : Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) +
                   Q.invNat (4 * (k + 1)) (by omega) ≤ Q.invNat (k + 1) (by omega) := by
          have hhalf4 : Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) =
                        Q.invNat (2 * (k + 1)) (by omega) := by
            rw [Q.invNat_congr (show 0 < 4 * (k + 1) by omega) (show 0 < 2 * (2 * (k + 1)) by omega) (by omega)]
            exact Q.invNat_half (2 * (k + 1)) (by omega)
          have hle4 : Q.invNat (4 * (k + 1)) (by omega) ≤ Q.invNat (2 * (k + 1)) (by omega) :=
            Q.invNat_le_invNat (by omega) (by omega) (by omega)
          rw [hhalf4]
          exact Q.le_trans (Q.add_le_add (Q.le_refl _) hle4) (by rw [Q.invNat_half]; exact Q.le_refl _)
        calc Q.abs (((rep (a + 3)).seq (4 * (a + 1)) - (rep (a + 3)).seq j) +
                    (((rep (a + 3)).seq j - (rep (b + 3)).seq j) +
                     ((rep (b + 3)).seq j - (rep (b + 3)).seq (4 * (b + 1)))))
            ≤ Q.abs ((rep (a + 3)).seq (4 * (a + 1)) - (rep (a + 3)).seq j) +
              (Q.abs ((rep (a + 3)).seq j - (rep (b + 3)).seq j) +
               Q.abs ((rep (b + 3)).seq j - (rep (b + 3)).seq (4 * (b + 1)))) :=
              Q.le_trans (Q.abs_add _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add _ _))
          _ ≤ (Q.invNat (4 * (a + 1) + 1) (by omega) + Q.invNat (j + 1) (by omega)) +
              ((Q.invNat (2 ^ (a + 3)) (Q.pow2_pos _) + Q.invNat (4 * (k + 1)) (by omega)) +
               (Q.invNat (j + 1) (by omega) + Q.invNat (4 * (b + 1) + 1) (by omega))) :=
              Q.add_le_add hc1 (Q.add_le_add hmid hc2)
          _ = (Q.invNat (4 * (a + 1) + 1) (by omega) + Q.invNat (2 ^ (a + 3)) (Q.pow2_pos _)) +
              Q.invNat (4 * (b + 1) + 1) (by omega) +
              (Q.invNat (j + 1) (by omega) + Q.invNat (j + 1) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) := by ac_rfl
          _ ≤ (Q.invNat (2 * (a + 1)) (by omega) + Q.invNat (2 * (a + 1)) (by omega)) +
              Q.invNat (b + 1) (by omega) +
              (Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega) + Q.invNat (4 * (k + 1)) (by omega)) :=
              Q.add_le_add (Q.add_le_add (Q.add_le_add ha_inv ha_pow) hb_inv)
                (Q.add_le_add (Q.add_le_add hj_inv hj_inv) (Q.le_refl _))
          _ ≤ (Q.invNat (a + 1) (by omega) + Q.invNat (b + 1) (by omega)) + Q.invNat (k + 1) (by omega) := by
              rw [Q.invNat_half (a + 1) (by omega)]; exact Q.add_le_add (Q.le_refl _) h4k
      rcases Nat.le_total m n with hmn | hnm
      · exact hsym m n hmn
      · rw [Q.abs_sub_comm, Q.add_comm]; exact hsym n m hnm }

noncomputable def lim (s : Nat → R)
    (hs : ∀ m n : Nat, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) : R :=
  mk (limPre s hs)

theorem lim_approx (s : Nat → R)
    (hs : ∀ m n : Nat, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (m : Nat) :
    abs (lim s hs - s m) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
  let rep : Nat → PreR := fun n => Classical.choose (Quotient.exists_rep (s n))
  have hrep : ∀ n, mk (rep n) = s n := fun n => Classical.choose_spec (Quotient.exists_rep (s n))
  rw [abs_le_iff]
  have hbound : ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n →
      Q.abs ((limPre s hs).seq n - (rep m).seq n) ≤
      Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (k + 1) (by omega) := by
    intro k
    refine ⟨Nat.max m (4 * (k + 1)), fun n hn => ?_⟩
    have hmn : m ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hnk : 4 * (k + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    apply Q.le_of_forall_add_invNat; intro r
    have hdiff_R : abs (mk (rep (n + 3)) - mk (rep m)) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
      rw [hrep, hrep, abs_sub_comm]; exact hs m (n + 3) (by omega)
    obtain ⟨N0, hN0⟩ := preR_abs_sub_le_of_R hdiff_R (4 * (r + 1) - 1)
    let j := Nat.max N0 (4 * (r + 1))
    have hinv4r := Q.invNat_congr (show 0 < 4 * (r + 1) - 1 + 1 by omega) (show 0 < 4 * (r + 1) by omega) (by omega)
    have hmid := hN0 j (Nat.le_max_left _ _); rw [hinv4r] at hmid
    have hc1 := (rep (n + 3)).cauchy (4 * (n + 1)) j
    have hc2 := (rep m).cauchy j n
    change Q.abs ((rep (n + 3)).seq (4 * (n + 1)) - (rep m).seq n) ≤ _
    have hsp : (rep (n + 3)).seq (4 * (n + 1)) - (rep m).seq n =
               ((rep (n + 3)).seq (4 * (n + 1)) - (rep (n + 3)).seq j) +
               (((rep (n + 3)).seq j - (rep m).seq j) + ((rep m).seq j - (rep m).seq n)) := by
      simp only [Q.sub_eq_add_neg]
      calc (rep (n + 3)).seq (4 * (n + 1)) + -(rep m).seq n
          = (rep (n + 3)).seq (4 * (n + 1)) + -(rep m).seq n + (0 + 0) := by rw [Q.add_zero, Q.add_zero]
        _ = (rep (n + 3)).seq (4 * (n + 1)) + -(rep m).seq n +
            (((rep (n + 3)).seq j + -(rep (n + 3)).seq j) + ((rep m).seq j + -(rep m).seq j)) := by
            rw [Q.add_neg_cancel, Q.add_neg_cancel]
        _ = _ := by ac_rfl
    rw [hsp]
    have hj_inv : Q.invNat (j + 1) (by omega) ≤ Q.invNat (4 * (r + 1)) (by omega) :=
      Q.invNat_le_invNat (by omega) (by omega) (Nat.le_trans (Nat.le_max_right N0 _) (Nat.le_succ j))
    have hn_inv1 : Q.invNat (4 * (n + 1) + 1) (by omega) ≤ Q.invNat (2 * (k + 1)) (by omega) :=
      Q.invNat_le_invNat (by omega) (by omega) (by omega)
    have hn_inv2 : Q.invNat (n + 1) (by omega) ≤ Q.invNat (2 * (k + 1)) (by omega) :=
      Q.invNat_le_invNat (by omega) (by omega) (by omega)
    have h4r : Q.invNat (4 * (r + 1)) (by omega) + Q.invNat (4 * (r + 1)) (by omega) +
               Q.invNat (4 * (r + 1)) (by omega) ≤ Q.invNat (r + 1) (by omega) := by
      have hhalf4 : Q.invNat (4 * (r + 1)) (by omega) + Q.invNat (4 * (r + 1)) (by omega) =
                    Q.invNat (2 * (r + 1)) (by omega) := by
        rw [Q.invNat_congr (show 0 < 4 * (r + 1) by omega) (show 0 < 2 * (2 * (r + 1)) by omega) (by omega)]
        exact Q.invNat_half (2 * (r + 1)) (by omega)
      have hle4 : Q.invNat (4 * (r + 1)) (by omega) ≤ Q.invNat (2 * (r + 1)) (by omega) :=
        Q.invNat_le_invNat (by omega) (by omega) (by omega)
      rw [hhalf4]
      exact Q.le_trans (Q.add_le_add (Q.le_refl _) hle4) (by rw [Q.invNat_half]; exact Q.le_refl _)
    calc Q.abs (((rep (n + 3)).seq (4 * (n + 1)) - (rep (n + 3)).seq j) +
                (((rep (n + 3)).seq j - (rep m).seq j) + ((rep m).seq j - (rep m).seq n)))
        ≤ Q.abs ((rep (n + 3)).seq (4 * (n + 1)) - (rep (n + 3)).seq j) +
          (Q.abs ((rep (n + 3)).seq j - (rep m).seq j) + Q.abs ((rep m).seq j - (rep m).seq n)) :=
          Q.le_trans (Q.abs_add _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add _ _))
      _ ≤ (Q.invNat (4 * (n + 1) + 1) (by omega) + Q.invNat (j + 1) (by omega)) +
          ((Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (4 * (r + 1)) (by omega)) +
           (Q.invNat (j + 1) (by omega) + Q.invNat (n + 1) (by omega))) :=
          Q.add_le_add hc1 (Q.add_le_add hmid hc2)
      _ = Q.invNat (2 ^ m) (Q.pow2_pos m) +
          (Q.invNat (4 * (n + 1) + 1) (by omega) + Q.invNat (n + 1) (by omega)) +
          (Q.invNat (j + 1) (by omega) + Q.invNat (j + 1) (by omega) + Q.invNat (4 * (r + 1)) (by omega)) := by ac_rfl
      _ ≤ Q.invNat (2 ^ m) (Q.pow2_pos m) +
          (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega)) +
          (Q.invNat (4 * (r + 1)) (by omega) + Q.invNat (4 * (r + 1)) (by omega) + Q.invNat (4 * (r + 1)) (by omega)) :=
          Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.add_le_add hn_inv1 hn_inv2))
            (Q.add_le_add (Q.add_le_add hj_inv hj_inv) (Q.le_refl _))
      _ ≤ Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (k + 1) (by omega) + Q.invNat (r + 1) (by omega) := by
          rw [Q.invNat_half (k + 1) (by omega)]; exact Q.add_le_add (Q.le_refl _) h4r
  -- Convert hbound into the two inequalities for mk (limPre s hs) - mk (rep m)
  rw [← hrep m]
  constructor
  · -- -(ofQ 2^{-m}) ≤ lim - s m  <=>  s m ≤ lim + ofQ 2^{-m}
    have hle : mk (rep m) ≤ lim s hs + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
      intro k
      obtain ⟨N1, hN1⟩ := hbound (2 * (k + 1) - 1)
      obtain ⟨N2, hN2⟩ := PreR.add_seq_eqv (limPre s hs) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) (2 * (k + 1) - 1)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv, Q.abs_sub_comm] at h1
      have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); rw [hinv, Q.abs_sub_comm] at h2
      have h1' : (rep m).seq n ≤ (limPre s hs).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega) := by
        have := Q.add_le_add_right (Q.abs_le_iff.mp h1).2 ((limPre s hs).seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
        calc (rep m).seq n ≤ (Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega)) + (limPre s hs).seq n := this
          _ = (limPre s hs).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega) := by ac_rfl
      have h2' : (limPre s hs).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) ≤
                 (PreR.add (limPre s hs) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))).seq n + Q.invNat (2 * (k + 1)) (by omega) := by
        change Q.abs ((limPre s hs).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) -
          (PreR.add (limPre s hs) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))).seq n) ≤ _ at h2
        have := Q.add_le_add_right (Q.abs_le_iff.mp h2).2 ((PreR.add (limPre s hs) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))).seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
        rwa [Q.add_comm (Q.invNat _ _)] at this
      calc (rep m).seq n ≤ (limPre s hs).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega) := h1'
        _ ≤ ((PreR.add (limPre s hs) (PreR.ofQ _)).seq n + Q.invNat (2 * (k + 1)) (by omega)) + Q.invNat (2 * (k + 1)) (by omega) :=
            Q.add_le_add_right h2' _
        _ = (PreR.add (limPre s hs) (PreR.ofQ _)).seq n + (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega)) := by ac_rfl
        _ = (PreR.add (limPre s hs) (PreR.ofQ _)).seq n + Q.invNat (k + 1) (by omega) := by rw [Q.invNat_half]
    have hsub := add_le_add_right hle ((-mk (rep m)) + (-ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))))
    have hL : mk (rep m) + (-mk (rep m) + -ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) = -ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
      rw [← add_assoc, add_neg_cancel, zero_add]
    have hR : lim s hs + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + (-mk (rep m) + -ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) =
              lim s hs - mk (rep m) := by
      rw [sub_eq_add_neg]
      calc lim s hs + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + (-mk (rep m) + -ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
          = (lim s hs + -mk (rep m)) + (ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + -ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) := by ac_rfl
        _ = lim s hs + -mk (rep m) := by rw [add_neg_cancel, add_zero]
    rw [hL, hR] at hsub; exact hsub
  · -- lim - s m ≤ ofQ 2^{-m}  <=>  lim ≤ s m + ofQ 2^{-m}
    have hle : lim s hs ≤ mk (rep m) + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
      intro k
      obtain ⟨N1, hN1⟩ := hbound (2 * (k + 1) - 1)
      obtain ⟨N2, hN2⟩ := PreR.add_seq_eqv (rep m) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) (2 * (k + 1) - 1)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have hinv := Q.invNat_congr (show 0 < 2 * (k + 1) - 1 + 1 by omega) (show 0 < 2 * (k + 1) by omega) (by omega)
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn); rw [hinv] at h1
      have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); rw [hinv, Q.abs_sub_comm] at h2
      have h1' : (limPre s hs).seq n ≤ (rep m).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega) := by
        have := Q.add_le_add_right (Q.abs_le_iff.mp h1).2 ((rep m).seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
        calc (limPre s hs).seq n ≤ (Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega)) + (rep m).seq n := this
          _ = (rep m).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega) := by ac_rfl
      have h2' : (rep m).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) ≤
                 (PreR.add (rep m) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))).seq n + Q.invNat (2 * (k + 1)) (by omega) := by
        change Q.abs ((rep m).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) -
          (PreR.add (rep m) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))).seq n) ≤ _ at h2
        have := Q.add_le_add_right (Q.abs_le_iff.mp h2).2 ((PreR.add (rep m) (PreR.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))).seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
        rwa [Q.add_comm (Q.invNat _ _)] at this
      calc (limPre s hs).seq n ≤ (rep m).seq n + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 * (k + 1)) (by omega) := h1'
        _ ≤ ((PreR.add (rep m) (PreR.ofQ _)).seq n + Q.invNat (2 * (k + 1)) (by omega)) + Q.invNat (2 * (k + 1)) (by omega) :=
            Q.add_le_add_right h2' _
        _ = (PreR.add (rep m) (PreR.ofQ _)).seq n + (Q.invNat (2 * (k + 1)) (by omega) + Q.invNat (2 * (k + 1)) (by omega)) := by ac_rfl
        _ = (PreR.add (rep m) (PreR.ofQ _)).seq n + Q.invNat (k + 1) (by omega) := by rw [Q.invNat_half]
    have hsub := add_le_add_right hle (-mk (rep m))
    have hR : mk (rep m) + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + -mk (rep m) = ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
      calc mk (rep m) + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + -mk (rep m)
          = (mk (rep m) + -mk (rep m)) + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by ac_rfl
        _ = ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by rw [add_neg_cancel, zero_add]
    rw [hR] at hsub; exact hsub

theorem lim_le {s t : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (ht : ∀ m n, m ≤ n → abs (t m - t n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (hle : ∀ n, s n ≤ t n) :
    lim s hs ≤ lim t ht := by
  apply le_of_forall_add_inv_pow2; intro k
  have h1 := (abs_le_iff.mp (lim_approx s hs (k + 1))).2
  have h2 := (abs_le_iff.mp (lim_approx t ht (k + 1))).1
  have h1' : lim s hs ≤ s (k + 1) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := by
    have := add_le_add_right h1 (s (k + 1))
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this; exact this
  have h2' : t (k + 1) ≤ lim t ht + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := by
    have := add_le_add_right h2 (t (k + 1) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)))
    have hL : -ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) + (t (k + 1) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _))) = t (k + 1) := by
      calc _ = t (k + 1) + (-ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _))) := by ac_rfl
        _ = t (k + 1) := by rw [neg_add_cancel, add_zero]
    have hR : lim t ht - t (k + 1) + (t (k + 1) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _))) =
              lim t ht + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := by
      rw [sub_eq_add_neg]
      calc _ = lim t ht + (-t (k + 1) + t (k + 1)) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := by ac_rfl
        _ = lim t ht + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at this; exact this
  calc lim s hs ≤ s (k + 1) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := h1'
    _ ≤ t (k + 1) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := add_le_add_right (hle (k + 1)) _
    _ ≤ (lim t ht + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _))) + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := add_le_add_right h2' _
    _ = lim t ht + ofQ (Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _) + Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _)) := by
        rw [ofQ_add]; ac_rfl
    _ = lim t ht + ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := by rw [Q.inv_pow2_add_self]

theorem lim_congr {s t : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (ht : ∀ m n, m ≤ n → abs (t m - t n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (heq : ∀ n, s n = t n) :
    lim s hs = lim t ht :=
  le_antisymm (lim_le hs ht (fun n => (heq n) ▸ le_refl _)) (lim_le ht hs (fun n => (heq n) ▸ le_refl _))

theorem lim_const_eventually {s : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (c : R) (K : Nat) (hc : ∀ n, K ≤ n → s n = c) :
    lim s hs = c := by
  apply le_antisymm
  · apply le_of_forall_add_inv_pow2; intro k
    have h := (abs_le_iff.mp (lim_approx s hs (Nat.max K k))).2
    rw [hc (Nat.max K k) (Nat.le_max_left _ _)] at h
    have h1 := add_le_add_right h c
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at h1
    exact le_trans h1 (add_le_add (le_refl c) (ofQ_le_iff.mpr (Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right K k)))))
  · apply le_of_forall_add_inv_pow2; intro k
    have h := (abs_le_iff.mp (lim_approx s hs (Nat.max K k))).1
    rw [hc (Nat.max K k) (Nat.le_max_left _ _)] at h
    have h1 := add_le_add_right h (c + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _)))
    have hL : -ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _)) + (c + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _))) = c := by
      calc _ = c + (-ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _))) := by ac_rfl
        _ = c := by rw [neg_add_cancel, add_zero]
    have hR : lim s hs - c + (c + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _))) =
              lim s hs + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _)) := by
      rw [sub_eq_add_neg]
      calc _ = lim s hs + (-c + c) + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _)) := by ac_rfl
        _ = lim s hs + ofQ (Q.invNat (2 ^ (Nat.max K k)) (Q.pow2_pos _)) := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at h1
    exact le_trans h1 (add_le_add (le_refl _) (ofQ_le_iff.mpr (Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right K k)))))

theorem le_lim_of_mono {s : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (hmono : ∀ m n, m ≤ n → s m ≤ s n) (k : Nat) :
    s k ≤ lim s hs := by
  apply le_of_forall_add_inv_pow2; intro j
  let m := Nat.max k j
  have h1 := hmono k m (Nat.le_max_left _ _)
  have h2 := (abs_le_iff.mp (lim_approx s hs m)).1
  have h2' : s m ≤ lim s hs + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    have := add_le_add_right h2 (s m + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    have hL : -ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + (s m + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) = s m := by
      calc _ = s m + (-ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) := by ac_rfl
        _ = s m := by rw [neg_add_cancel, add_zero]
    have hR : lim s hs - s m + (s m + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) =
              lim s hs + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
      rw [sub_eq_add_neg]
      calc _ = lim s hs + (-s m + s m) + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by ac_rfl
        _ = lim s hs + ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at this; exact this
  exact le_trans (le_trans h1 h2')
    (add_le_add (le_refl _) (ofQ_le_iff.mpr (Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right k j)))))

theorem lim_le_of_forall {s : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (c : R) (hc : ∀ n, s n ≤ c) :
    lim s hs ≤ c := by
  apply le_of_forall_add_inv_pow2; intro k
  have h1 := (abs_le_iff.mp (lim_approx s hs k)).2
  have h1' : lim s hs ≤ s k + ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := by
    have := add_le_add_right h1 (s k)
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this; exact this
  exact le_trans h1' (add_le_add_right (hc k) _)

theorem lim_add_le {s t u : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (ht : ∀ m n, m ≤ n → abs (t m - t n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (hu : ∀ m n, m ≤ n → abs (u m - u n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (hle : ∀ n, u n ≤ s n + t n) :
    lim u hu ≤ lim s hs + lim t ht := by
  apply le_of_forall_add_inv_pow2; intro k
  have h1 := (abs_le_iff.mp (lim_approx u hu (k + 2))).2
  have h2 := (abs_le_iff.mp (lim_approx s hs (k + 2))).1
  have h3 := (abs_le_iff.mp (lim_approx t ht (k + 2))).1
  have h1' : lim u hu ≤ u (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
    have := add_le_add_right h1 (u (k + 2))
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this; exact this
  have h2' : s (k + 2) ≤ lim s hs + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
    have := add_le_add_right h2 (s (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)))
    have hL : -ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + (s (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) = s (k + 2) := by
      calc _ = s (k + 2) + (-ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) := by ac_rfl
        _ = s (k + 2) := by rw [neg_add_cancel, add_zero]
    have hR : lim s hs - s (k + 2) + (s (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) =
              lim s hs + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
      rw [sub_eq_add_neg]
      calc _ = lim s hs + (-s (k + 2) + s (k + 2)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by ac_rfl
        _ = lim s hs + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at this; exact this
  have h3' : t (k + 2) ≤ lim t ht + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
    have := add_le_add_right h3 (t (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)))
    have hL : -ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + (t (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) = t (k + 2) := by
      calc _ = t (k + 2) + (-ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) := by ac_rfl
        _ = t (k + 2) := by rw [neg_add_cancel, add_zero]
    have hR : lim t ht - t (k + 2) + (t (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) =
              lim t ht + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
      rw [sub_eq_add_neg]
      calc _ = lim t ht + (-t (k + 2) + t (k + 2)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by ac_rfl
        _ = lim t ht + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at this; exact this
  have h3q : Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) + Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) +
             Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ k) (Q.pow2_pos k) := by
    rw [Q.inv_pow2_add_self (k + 1)]
    have hle2 : Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _) :=
      Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (by omega))
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) hle2) (by rw [Q.inv_pow2_add_self]; exact Q.le_refl _)
  calc lim u hu ≤ u (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := h1'
    _ ≤ (s (k + 2) + t (k + 2)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := add_le_add_right (hle (k + 2)) _
    _ ≤ ((lim s hs + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) +
         (lim t ht + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)))) +
        ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := add_le_add_right (add_le_add h2' h3') _
    _ = (lim s hs + lim t ht) +
        ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) + Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) +
             Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by rw [ofQ_add, ofQ_add]; ac_rfl
    _ ≤ (lim s hs + lim t ht) + ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := add_le_add (le_refl _) (ofQ_le_iff.mpr h3q)

theorem lim_le_add {s t u : Nat → R}
    (hs : ∀ m n, m ≤ n → abs (s m - s n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (ht : ∀ m n, m ≤ n → abs (t m - t n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (hu : ∀ m n, m ≤ n → abs (u m - u n) ≤ ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)))
    (hle : ∀ n, s n + t n ≤ u n) :
    lim s hs + lim t ht ≤ lim u hu := by
  apply le_of_forall_add_inv_pow2; intro k
  have h1 := (abs_le_iff.mp (lim_approx s hs (k + 2))).2
  have h2 := (abs_le_iff.mp (lim_approx t ht (k + 2))).2
  have h3 := (abs_le_iff.mp (lim_approx u hu (k + 2))).1
  have h1' : lim s hs ≤ s (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
    have := add_le_add_right h1 (s (k + 2))
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this; exact this
  have h2' : lim t ht ≤ t (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
    have := add_le_add_right h2 (t (k + 2))
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this; exact this
  have h3' : u (k + 2) ≤ lim u hu + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
    have := add_le_add_right h3 (u (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)))
    have hL : -ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + (u (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) = u (k + 2) := by
      calc _ = u (k + 2) + (-ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) := by ac_rfl
        _ = u (k + 2) := by rw [neg_add_cancel, add_zero]
    have hR : lim u hu - u (k + 2) + (u (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) =
              lim u hu + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by
      rw [sub_eq_add_neg]
      calc _ = lim u hu + (-u (k + 2) + u (k + 2)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by ac_rfl
        _ = lim u hu + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by rw [neg_add_cancel, add_zero]
    rw [hL, hR] at this; exact this
  have h3q : Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) + Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) +
             Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ k) (Q.pow2_pos k) := by
    rw [Q.inv_pow2_add_self (k + 1)]
    have hle2 : Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _) :=
      Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (by omega))
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) hle2) (by rw [Q.inv_pow2_add_self]; exact Q.le_refl _)
  calc lim s hs + lim t ht
      ≤ (s (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) +
        (t (k + 2) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) := add_le_add h1' h2'
    _ = (s (k + 2) + t (k + 2)) +
        (ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) := by ac_rfl
    _ ≤ u (k + 2) + (ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) :=
        add_le_add_right (hle (k + 2)) _
    _ ≤ (lim u hu + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) +
        (ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _))) :=
        add_le_add_right h3' _
    _ = lim u hu + ofQ (Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) + Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) +
                        Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _)) := by rw [ofQ_add, ofQ_add]; ac_rfl
    _ ≤ lim u hu + ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := add_le_add (le_refl _) (ofQ_le_iff.mpr h3q)

/-! #### Square root via bisection + `R.lim` -/

open Classical in
private noncomputable def sqrtBisect (x : R) (K : Nat) : Nat → Q × Q
  | 0 => (0, Q.ofNat K)
  | n + 1 =>
    let (lo, hi) := sqrtBisect x K n
    let mid := Q.invNat 2 (by omega) * (lo + hi)
    if ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)

private theorem sqrtBisect_spec (x : R) (hx : (0 : R) ≤ x) (K : Nat) (hK1 : 1 ≤ K)
    (hxK : x ≤ ofNat K) :
    ∀ n : Nat,
      let (lo, hi) := sqrtBisect x K n
      (0 : Q) ≤ lo ∧ lo ≤ hi ∧
      hi - lo = Q.ofNat K * Q.invNat (2 ^ n) (Q.pow2_pos n) ∧
      ofQ (lo * lo) ≤ x ∧ x ≤ ofQ (hi * hi) := by
  intro n
  induction n with
  | zero =>
    dsimp [sqrtBisect]
    refine ⟨Q.le_refl 0, Q.ofNat_nonneg K, ?_, ?_, ?_⟩
    · rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      have h1 : Q.invNat (2 ^ 0) (Q.pow2_pos 0) = (1 : Q) := by apply Q.sound; rfl
      rw [h1, Q.mul_one]
    · have hz : (0 : Q) * (0 : Q) = 0 := Q.zero_mul 0
      rw [hz]; exact hx
    · have hKle : ofNat K ≤ ofQ (Q.ofNat K * Q.ofNat K) := by
        rw [ofQ_mul]
        have h1 : (1 : R) ≤ ofNat K := ofQ_le_iff.mpr (Q.ofNat_le_ofNat hK1)
        have := mul_le_mul_of_nonneg_left h1 (ofQ_le_iff.mpr (Q.ofNat_nonneg K))
        rwa [mul_one] at this
      exact le_trans hxK hKle
  | succ n ih =>
    dsimp [sqrtBisect]
    obtain ⟨h0lo, hlohi, hdiff, hlo2, hhi2⟩ := ih
    let lo := (sqrtBisect x K n).1
    let hi := (sqrtBisect x K n).2
    let half := Q.invNat 2 (by omega)
    let mid := half * (lo + hi)
    have hhalf2 : half + half = (1 : Q) := by
      have := Q.invNat_half 1 (by omega)
      have h1 : Q.invNat 1 (by omega) = (1 : Q) := by apply Q.sound; rfl
      rwa [h1] at this
    have hhalf0 : (0 : Q) ≤ half := Q.invNat_nonneg 2 (by omega)
    have hlo_mid : lo ≤ mid := by
      have h1 : lo + lo ≤ lo + hi := Q.add_le_add (Q.le_refl lo) hlohi
      have h2 := Q.mul_le_mul_of_nonneg_left h1 hhalf0
      have hL : half * (lo + lo) = lo := by
        rw [Q.mul_add, ← Q.add_mul, hhalf2, Q.one_mul]
      rwa [hL] at h2
    have hmid_hi : mid ≤ hi := by
      have h1 : lo + hi ≤ hi + hi := Q.add_le_add hlohi (Q.le_refl hi)
      have h2 := Q.mul_le_mul_of_nonneg_left h1 hhalf0
      have hR : half * (hi + hi) = hi := by
        rw [Q.mul_add, ← Q.add_mul, hhalf2, Q.one_mul]
      rwa [hR] at h2
    have hstep_half : half * (hi - lo) = Q.ofNat K * Q.invNat (2 ^ (n + 1)) (Q.pow2_pos _) := by
      rw [hdiff, Q.mul_comm half, Q.mul_assoc]
      congr 1
    have hhi_mid : hi - mid = half * (hi - lo) := by
      have h1 : hi = half * hi + half * hi := by rw [← Q.add_mul, hhalf2, Q.one_mul]
      dsimp only [mid]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.mul_add, Q.mul_add, Q.mul_neg, Q.neg_add]
      calc hi + (-(half * lo) + -(half * hi))
          = (half * hi + half * hi) + (-(half * lo) + -(half * hi)) := by rw [← h1]
        _ = (half * hi + -(half * hi)) + (half * hi + -(half * lo)) := by ac_rfl
        _ = half * hi + -(half * lo) := by rw [Q.add_neg_cancel, Q.zero_add]
    have hmid_lo : mid - lo = half * (hi - lo) := by
      have h1 : lo = half * lo + half * lo := by rw [← Q.add_mul, hhalf2, Q.one_mul]
      dsimp only [mid]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.mul_add, Q.mul_add, Q.mul_neg]
      calc half * lo + half * hi + -lo
          = half * lo + half * hi + -(half * lo + half * lo) := by rw [← h1]
        _ = (half * lo + -(half * lo)) + (half * hi + -(half * lo)) := by rw [Q.neg_add]; ac_rfl
        _ = half * hi + -(half * lo) := by rw [Q.add_neg_cancel, Q.zero_add]
    split
    · rename_i hcond
      refine ⟨Q.le_trans h0lo hlo_mid, hmid_hi, by rw [hhi_mid, hstep_half], hcond, hhi2⟩
    · rename_i hcond
      have hgt : x ≤ ofQ (mid * mid) := (le_total (ofQ (mid * mid)) x).resolve_left hcond
      refine ⟨h0lo, hlo_mid, by rw [hmid_lo, hstep_half], hlo2, hgt⟩

private theorem sqrtBisect_mono (x : R) (hx : (0 : R) ≤ x) (K : Nat) (hK1 : 1 ≤ K)
    (hxK : x ≤ ofNat K) :
    ∀ m n : Nat, m ≤ n →
      (sqrtBisect x K m).1 ≤ (sqrtBisect x K n).1 ∧ (sqrtBisect x K n).2 ≤ (sqrtBisect x K m).2 := by
  intro m n hmn
  induction hmn with
  | refl => exact ⟨Q.le_refl _, Q.le_refl _⟩
  | @step k _ ih =>
    have hspec := sqrtBisect_spec x hx K hK1 hxK k
    have hstep : ∀ a b : Q, a ≤ b →
        a ≤ Q.invNat 2 (by omega) * (a + b) ∧ Q.invNat 2 (by omega) * (a + b) ≤ b := by
      intro a b hab
      have hhalf2 : Q.invNat 2 (by omega) + Q.invNat 2 (by omega) = (1 : Q) := by
        have := Q.invNat_half 1 (by omega)
        have h1 : Q.invNat 1 (by omega) = (1 : Q) := by apply Q.sound; rfl
        rwa [h1] at this
      have hhalf0 : (0 : Q) ≤ Q.invNat 2 (by omega) := Q.invNat_nonneg 2 (by omega)
      constructor
      · have h1 := Q.mul_le_mul_of_nonneg_left (Q.add_le_add (Q.le_refl a) hab) hhalf0
        have hL : Q.invNat 2 (by omega) * (a + a) = a := by rw [Q.mul_add, ← Q.add_mul, hhalf2, Q.one_mul]
        rwa [hL] at h1
      · have h1 := Q.mul_le_mul_of_nonneg_left (Q.add_le_add hab (Q.le_refl b)) hhalf0
        have hR : Q.invNat 2 (by omega) * (b + b) = b := by rw [Q.mul_add, ← Q.add_mul, hhalf2, Q.one_mul]
        rwa [hR] at h1
    have hm := hstep _ _ hspec.2.1
    dsimp [sqrtBisect]
    split
    · exact ⟨Q.le_trans ih.1 hm.1, ih.2⟩
    · exact ⟨ih.1, Q.le_trans hm.2 ih.2⟩

private theorem sqrtBisect_cauchy (x : R) (hx : (0 : R) ≤ x) (K : Nat) (hK1 : 1 ≤ K)
    (hxK : x ≤ ofNat K) :
    ∀ m n : Nat, m ≤ n →
      abs (ofQ (sqrtBisect x K (m + K)).1 - ofQ (sqrtBisect x K (n + K)).1) ≤
      ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
  intro m n hmn
  have hmono := sqrtBisect_mono x hx K hK1 hxK (m + K) (n + K) (Nat.add_le_add_right hmn K)
  have hspec_m := sqrtBisect_spec x hx K hK1 hxK (m + K)
  have hspec_n := sqrtBisect_spec x hx K hK1 hxK (n + K)
  have hlo_le : (sqrtBisect x K (n + K)).1 ≤ (sqrtBisect x K (m + K)).2 :=
    Q.le_trans hspec_n.2.1 hmono.2
  rw [abs_sub_comm, ← ofQ_sub]
  have hdiff_nn : (0 : Q) ≤ (sqrtBisect x K (n + K)).1 - (sqrtBisect x K (m + K)).1 := by
    have := Q.add_le_add_right hmono.1 (-(sqrtBisect x K (m + K)).1)
    rwa [Q.add_neg_cancel] at this
  rw [abs_of_nonneg (ofQ_le_iff.mpr hdiff_nn)]
  apply ofQ_le_iff.mpr
  have h1 : (sqrtBisect x K (n + K)).1 - (sqrtBisect x K (m + K)).1 ≤
            (sqrtBisect x K (m + K)).2 - (sqrtBisect x K (m + K)).1 :=
    Q.add_le_add_right hlo_le _
  rw [hspec_m.2.2.1] at h1
  have hK_le : Q.ofNat K * Q.invNat (2 ^ (m + K)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ m) (Q.pow2_pos m) := by
    change PreQ.le (PreQ.mul (PreQ.ofNat K) (PreQ.invNat (2 ^ (m + K)) _)) (PreQ.invNat (2 ^ m) _)
    unfold PreQ.le PreQ.mul PreQ.ofNat PreQ.invNat; dsimp
    simp only [Int.mul_one, Int.one_mul]
    have hpow : 2 ^ (m + K) = 2 ^ m * 2 ^ K := Nat.pow_add 2 m K
    have hK2 : K ≤ 2 ^ K := Nat.le_trans (Nat.le_succ K) (pow2_ge_succ K)
    have hnat : K * 2 ^ m ≤ 2 ^ (m + K) := by
      rw [hpow, Nat.mul_comm (2 ^ m)]; exact Nat.mul_le_mul_right (2 ^ m) hK2
    have : (K : Int) * (2 ^ m : Nat) ≤ (2 ^ (m + K) : Nat) := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hnat
    exact this
  exact Q.le_trans h1 hK_le

/-- Nonnegative square root of a nonnegative real number. -/
noncomputable def sqrt (x : R) (hx : (0 : R) ≤ x) : R :=
  let K := Classical.choose (exists_nat_ge x) + 1
  have hK1 : 1 ≤ K := by omega
  have hxK : x ≤ ofNat K := by
    have h0 := Classical.choose_spec (exists_nat_ge x)
    exact le_trans h0 (ofQ_le_iff.mpr (Q.ofNat_le_ofNat (by omega)))
  lim (fun n => ofQ (sqrtBisect x K (n + K)).1) (sqrtBisect_cauchy x hx K hK1 hxK)

theorem sqrt_nonneg (x : R) (hx : (0 : R) ≤ x) : (0 : R) ≤ sqrt x hx := by
  unfold sqrt
  let K := Classical.choose (exists_nat_ge x) + 1
  have hK1 : 1 ≤ K := by omega
  have hxK : x ≤ ofNat K := le_trans (Classical.choose_spec (exists_nat_ge x)) (ofQ_le_iff.mpr (Q.ofNat_le_ofNat (by omega)))
  have h0 : (0 : R) ≤ ofQ (sqrtBisect x K (0 + K)).1 := ofQ_le_iff.mpr (sqrtBisect_spec x hx K hK1 hxK (0 + K)).1
  have hmono : ∀ m n, m ≤ n → ofQ (sqrtBisect x K (m + K)).1 ≤ ofQ (sqrtBisect x K (n + K)).1 :=
    fun m n hmn => ofQ_le_iff.mpr (sqrtBisect_mono x hx K hK1 hxK (m + K) (n + K) (Nat.add_le_add_right hmn K)).1
  exact le_trans h0 (le_lim_of_mono _ hmono 0)

theorem sqrt_mul_self (x : R) (hx : (0 : R) ≤ x) : sqrt x hx * sqrt x hx = x := by
  let K := Classical.choose (exists_nat_ge x) + 1
  have hK1 : 1 ≤ K := by omega
  have hxK : x ≤ ofNat K := le_trans (Classical.choose_spec (exists_nat_ge x)) (ofQ_le_iff.mpr (Q.ofNat_le_ofNat (by omega)))
  let y := sqrt x hx
  have hy_def : y = lim (fun n => ofQ (sqrtBisect x K (n + K)).1) (sqrtBisect_cauchy x hx K hK1 hxK) := rfl
  have hmono : ∀ m n, m ≤ n → ofQ (sqrtBisect x K (m + K)).1 ≤ ofQ (sqrtBisect x K (n + K)).1 :=
    fun m n hmn => ofQ_le_iff.mpr (sqrtBisect_mono x hx K hK1 hxK (m + K) (n + K) (Nat.add_le_add_right hmn K)).1
  -- For every n, lo (n+K) ≤ y ≤ hi (n+K)
  have hbounds : ∀ n : Nat,
      ofQ (sqrtBisect x K (n + K)).1 ≤ y ∧ y ≤ ofQ (sqrtBisect x K (n + K)).2 := by
    intro n
    constructor
    · rw [hy_def]; exact le_lim_of_mono _ hmono n
    · rw [hy_def]
      apply lim_le_of_forall; intro m
      rcases Nat.le_total m n with hmn | hnm
      · have h1 := (sqrtBisect_mono x hx K hK1 hxK (m + K) (n + K) (Nat.add_le_add_right hmn K)).1
        have h2 := (sqrtBisect_spec x hx K hK1 hxK (n + K)).2.1
        exact ofQ_le_iff.mpr (Q.le_trans h1 h2)
      · have h1 := (sqrtBisect_spec x hx K hK1 hxK (m + K)).2.1
        have h2 := (sqrtBisect_mono x hx K hK1 hxK (n + K) (m + K) (Nat.add_le_add_right hnm K)).2
        exact ofQ_le_iff.mpr (Q.le_trans h1 h2)
  -- For every n, lo_n^2 ≤ y^2 ≤ hi_n^2 and lo_n^2 ≤ x ≤ hi_n^2, while hi_n^2 - lo_n^2 ≤ 2*K*(hi_n - lo_n)
  have hdiff_sq : ∀ n : Nat,
      ofQ ((sqrtBisect x K (n + K)).2 * (sqrtBisect x K (n + K)).2) -
      ofQ ((sqrtBisect x K (n + K)).1 * (sqrtBisect x K (n + K)).1) ≤
      ofQ (Q.ofNat (2 * K * K) * Q.invNat (2 ^ (n + K)) (Q.pow2_pos _)) := by
    intro n
    let lo := (sqrtBisect x K (n + K)).1
    let hi := (sqrtBisect x K (n + K)).2
    have hsp := sqrtBisect_spec x hx K hK1 hxK (n + K)
    have hhi_le : hi ≤ Q.ofNat K := (sqrtBisect_mono x hx K hK1 hxK 0 (n + K) (Nat.zero_le _)).2
    have hlo_le : lo ≤ Q.ofNat K := Q.le_trans hsp.2.1 hhi_le
    have hsum_le : hi + lo ≤ Q.ofNat (2 * K) := by
      have h2K : Q.ofNat K + Q.ofNat K = Q.ofNat (2 * K) := by
        apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.ofNat; dsimp; omega
      rw [← h2K]; exact Q.add_le_add hhi_le hlo_le
    have hfac : hi * hi - lo * lo = (hi + lo) * (hi - lo) := by
      simp only [Q.sub_eq_add_neg, Q.add_mul, Q.mul_add, Q.mul_neg, Q.neg_add]
      calc hi * hi + -(lo * lo) = (hi * hi + -(lo * lo)) + 0 := (Q.add_zero _).symm
        _ = (hi * hi + -(lo * lo)) + (lo * hi + -(hi * lo)) := by rw [Q.mul_comm lo hi, Q.add_neg_cancel]
        _ = hi * hi + lo * hi + (-(hi * lo) + -(lo * lo)) := by ac_rfl
    rw [← ofQ_sub]
    apply ofQ_le_iff.mpr
    have hdiff_eq : hi - lo = Q.ofNat K * Q.invNat (2 ^ (n + K)) (Q.pow2_pos _) := hsp.2.2.1
    rw [hfac, hdiff_eq]
    have hnn : (0 : Q) ≤ Q.ofNat K * Q.invNat (2 ^ (n + K)) (Q.pow2_pos _) :=
      Q.mul_nonneg (Q.ofNat_nonneg K) (Q.invNat_nonneg _ _)
    have h1 := Q.mul_le_mul_of_nonneg_right hsum_le hnn
    have h2K2 : Q.ofNat (2 * K) * Q.ofNat K = Q.ofNat (2 * K * K) := by
      apply Q.sound; unfold PreQ.eqv PreQ.mul PreQ.ofNat; simp [Int.natCast_mul]
    rw [← h2K2, Q.mul_assoc]
    exact h1
  have hy2_bounds : ∀ n : Nat,
      ofQ ((sqrtBisect x K (n + K)).1 * (sqrtBisect x K (n + K)).1) ≤ y * y ∧
      y * y ≤ ofQ ((sqrtBisect x K (n + K)).2 * (sqrtBisect x K (n + K)).2) := by
    intro n
    have hb := hbounds n
    have hsp := sqrtBisect_spec x hx K hK1 hxK (n + K)
    have hlo0 : (0 : R) ≤ ofQ (sqrtBisect x K (n + K)).1 := ofQ_le_iff.mpr hsp.1
    have hy0 : (0 : R) ≤ y := le_trans hlo0 hb.1
    rw [ofQ_mul, ofQ_mul]
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hb.1 hlo0) (mul_le_mul_of_nonneg_left hb.1 hy0),
           le_trans (mul_le_mul_of_nonneg_right hb.2 hy0) (mul_le_mul_of_nonneg_left hb.2 (le_trans hy0 hb.2))⟩
  have hsmall : ∀ k : Nat, ∃ n : Nat,
      ofQ (Q.ofNat (2 * K * K) * Q.invNat (2 ^ (n + K)) (Q.pow2_pos _)) ≤
      ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := by
    intro k
    refine ⟨k + 2 * K * K, ?_⟩
    apply ofQ_le_iff.mpr
    change PreQ.le (PreQ.mul (PreQ.ofNat (2 * K * K)) (PreQ.invNat (2 ^ (k + 2 * K * K + K)) _)) (PreQ.invNat (2 ^ k) _)
    unfold PreQ.le PreQ.mul PreQ.ofNat PreQ.invNat; dsimp; simp only [Int.mul_one, Int.one_mul]
    have hle1 : 2 * K * K ≤ 2 ^ (2 * K * K + K) :=
      Nat.le_trans (by omega : 2 * K * K ≤ 2 * K * K + K + 1) (pow2_ge_succ _)
    have hpow : 2 ^ (k + 2 * K * K + K) = 2 ^ k * 2 ^ (2 * K * K + K) := by
      rw [Nat.add_assoc, Nat.pow_add]
    have hnat : 2 * K * K * 2 ^ k ≤ 2 ^ (k + 2 * K * K + K) := by
      rw [hpow, Nat.mul_comm (2 ^ k)]; exact Nat.mul_le_mul_right (2 ^ k) hle1
    have : ((2 * K * K : Nat) : Int) * (2 ^ k : Nat) ≤ (2 ^ (k + 2 * K * K + K) : Nat) := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hnat
    exact this
  apply le_antisymm
  · apply le_of_forall_add_inv_pow2; intro k
    obtain ⟨n, hn⟩ := hsmall k
    have hsp := sqrtBisect_spec x hx K hK1 hxK (n + K)
    have hhi_le : ofQ ((sqrtBisect x K (n + K)).2 * (sqrtBisect x K (n + K)).2) ≤
                  ofQ ((sqrtBisect x K (n + K)).1 * (sqrtBisect x K (n + K)).1) +
                  ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := by
      have h1 := le_trans (hdiff_sq n) hn
      have h2 := add_le_add_right h1 (ofQ ((sqrtBisect x K (n + K)).1 * (sqrtBisect x K (n + K)).1))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at h2; exact h2
    exact le_trans (hy2_bounds n).2 (le_trans hhi_le (add_le_add_right hsp.2.2.2.1 _))
  · apply le_of_forall_add_inv_pow2; intro k
    obtain ⟨n, hn⟩ := hsmall k
    have hsp := sqrtBisect_spec x hx K hK1 hxK (n + K)
    have hhi_le : ofQ ((sqrtBisect x K (n + K)).2 * (sqrtBisect x K (n + K)).2) ≤
                  ofQ ((sqrtBisect x K (n + K)).1 * (sqrtBisect x K (n + K)).1) +
                  ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) := by
      have h1 := le_trans (hdiff_sq n) hn
      have h2 := add_le_add_right h1 (ofQ ((sqrtBisect x K (n + K)).1 * (sqrtBisect x K (n + K)).1))
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at h2; exact h2
    exact le_trans hsp.2.2.2.2 (le_trans hhi_le (add_le_add_right (hy2_bounds n).1 _))

theorem sqrt_eq_of_mul_self {x y : R} (hx : (0 : R) ≤ x) (hy : (0 : R) ≤ y) (h : y * y = x) :
    sqrt x hx = y := by
  have h1 : sqrt x hx * sqrt x hx = y * y := by rw [sqrt_mul_self x hx, h]
  have h0 : (0 : R) ≤ sqrt x hx := sqrt_nonneg x hx
  rcases le_total (sqrt x hx) y with hle | hge
  · by_cases heq : sqrt x hx = y
    · exact heq
    · have hlt : sqrt x hx < y := ⟨hle, heq⟩
      have hypos : (0 : R) < y := lt_of_le_of_lt h0 hlt
      have hsq : sqrt x hx * sqrt x hx < y * y :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlt.1 h0) (mul_lt_mul_of_pos_left hlt hypos)
      exact False.elim (hsq.2 h1)
  · by_cases heq : y = sqrt x hx
    · exact heq.symm
    · have hlt : y < sqrt x hx := ⟨hge, heq⟩
      have hspos : (0 : R) < sqrt x hx := lt_of_le_of_lt hy hlt
      have hsq : y * y < sqrt x hx * sqrt x hx :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlt.1 hy) (mul_lt_mul_of_pos_left hlt hspos)
      exact False.elim (hsq.2 h1.symm)

theorem sqrt_le_sqrt {x y : R} (hx : (0 : R) ≤ x) (hy : (0 : R) ≤ y) (h : x ≤ y) :
    sqrt x hx ≤ sqrt y hy := by
  rcases le_total (sqrt x hx) (sqrt y hy) with hle | hge
  · exact hle
  · by_cases heq : sqrt y hy = sqrt x hx
    · rw [heq]; exact le_refl _
    · have hlt : sqrt y hy < sqrt x hx := ⟨hge, heq⟩
      have hpos : (0 : R) < sqrt x hx := lt_of_le_of_lt (sqrt_nonneg y hy) hlt
      have hsq : y < x := by
        rw [← sqrt_mul_self y hy, ← sqrt_mul_self x hx]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlt.1 (sqrt_nonneg y hy)) (mul_lt_mul_of_pos_left hlt hpos)
      exact False.elim (not_le_of_lt hsq h)

end R

/-! ### Part 3: The Hilbert Cube and Its Standard Metrics (`d1`, `d2`, `dInf`) -/

def weight (n : Nat) : Q := Q.invNat (2 ^ (n + 1)) (Q.pow2_pos (n + 1))

theorem weight_pos (n : Nat) : (0 : R) < R.ofQ (weight n) :=
  R.ofQ_lt_iff.mpr (Q.invNat_pos _ _)

theorem weight_nonneg (n : Nat) : (0 : R) ≤ R.ofQ (weight n) :=
  (weight_pos n).1

theorem weight_le_one (n : Nat) : R.ofQ (weight n) ≤ (1 : R) := by
  apply R.ofQ_le_iff.mpr
  change PreQ.le (PreQ.invNat (2 ^ (n + 1)) _) (PreQ.ofNat 1)
  unfold PreQ.le PreQ.invNat PreQ.ofNat; dsimp
  simp only [Int.one_mul]
  exact Int.ofNat_le.mpr (Q.pow2_pos (n + 1))

/-- The standard Hilbert cube `∏_{n ≥ 0} [0, 2^{-(n+1)}]`, isometric to `[0, 1]^ω`
    with standard weighted metrics `d1`, `d2`, `dInf`. -/
structure HilbertCube where
  coord : Nat → R
  nonneg : ∀ n, (0 : R) ≤ coord n
  le_bound : ∀ n, coord n ≤ R.ofQ (weight n)

namespace HilbertCube

theorem ext {x y : HilbertCube} (h : ∀ n, x.coord n = y.coord n) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

def IsCorner (p : HilbertCube) : Prop :=
  ∀ n : Nat, p.coord n = (0 : R) ∨ p.coord n = R.ofQ (weight n)

def origin : HilbertCube where
  coord := fun _ => (0 : R)
  nonneg := fun _ => R.le_refl 0
  le_bound := fun n => weight_nonneg n

theorem origin_isCorner : IsCorner origin := fun _ => Or.inl rfl

theorem coord_diff_le_weight (x y : HilbertCube) (n : Nat) :
    R.abs (x.coord n - y.coord n) ≤ R.ofQ (weight n) := by
  rw [R.abs_le_iff]
  constructor
  · have h1 := R.add_le_add (x.nonneg n) (R.neg_le_neg (y.le_bound n))
    rwa [R.zero_add] at h1
  · have h1 := R.add_le_add (x.le_bound n) (R.neg_le_neg (y.nonneg n))
    rwa [R.neg_zero, R.add_zero] at h1

theorem coord_sq_le_abs (x y : HilbertCube) (n : Nat) :
    (x.coord n - y.coord n) * (x.coord n - y.coord n) ≤ R.abs (x.coord n - y.coord n) := by
  have habs : (x.coord n - y.coord n) * (x.coord n - y.coord n) =
              R.abs (x.coord n - y.coord n) * R.abs (x.coord n - y.coord n) := by
    rcases R.le_total 0 (x.coord n - y.coord n) with h | h
    · rw [R.abs_of_nonneg h]
    · rw [R.abs_of_nonpos h, R.neg_mul, R.mul_neg, R.neg_neg]
  rw [habs]
  have hle1 : R.abs (x.coord n - y.coord n) ≤ (1 : R) :=
    R.le_trans (coord_diff_le_weight x y n) (weight_le_one n)
  have h := R.mul_le_mul_of_nonneg_left hle1 (R.abs_nonneg (x.coord n - y.coord n))
  rwa [R.mul_one] at h

-- Geometric tail sum: ∑_{k=m}^{n-1} 2^{-(k+1)} + 2^{-n} = 2^{-m}
def weightSum : Nat → Nat → Q
  | _, 0 => 0
  | m, k + 1 => weightSum m k + weight (m + k)

theorem weightSum_add_tail (m k : Nat) :
    weightSum m k + Q.invNat (2 ^ (m + k)) (Q.pow2_pos _) = Q.invNat (2 ^ m) (Q.pow2_pos m) := by
  induction k with
  | zero => simp [weightSum, Q.zero_add]
  | succ k ih =>
    dsimp [weightSum]
    rw [Q.add_assoc]
    have hstep : weight (m + k) + Q.invNat (2 ^ (m + (k + 1))) (Q.pow2_pos _) =
                 Q.invNat (2 ^ (m + k)) (Q.pow2_pos _) := by
      unfold weight
      exact Q.inv_pow2_add_self (m + k)
    rw [hstep, ih]

theorem weightSum_le_inv_pow2 (m k : Nat) :
    weightSum m k ≤ Q.invNat (2 ^ m) (Q.pow2_pos m) := by
  rw [← weightSum_add_tail m k]
  have := Q.add_le_add_right (Q.invNat_nonneg (2 ^ (m + k)) (Q.pow2_pos _)) (weightSum m k)
  rwa [Q.zero_add, Q.add_comm] at this

/-! #### 1. The ℓ₁ metric `d1` -/

noncomputable def d1Partial (x y : HilbertCube) : Nat → R
  | 0 => 0
  | n + 1 => d1Partial x y n + R.abs (x.coord n - y.coord n)

theorem d1Partial_mono (x y : HilbertCube) {m n : Nat} (h : m ≤ n) :
    d1Partial x y m ≤ d1Partial x y n := by
  induction h with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    dsimp [d1Partial]
    have := R.add_le_add ih (R.abs_nonneg (x.coord k - y.coord k))
    rwa [R.add_zero] at this

theorem d1Partial_diff_le (x y : HilbertCube) (m k : Nat) :
    d1Partial x y (m + k) - d1Partial x y m ≤ R.ofQ (weightSum m k) := by
  induction k with
  | zero =>
    simp [weightSum, R.sub_self]; exact R.le_refl 0
  | succ k ih =>
    have hidx : m + (k + 1) = (m + k) + 1 := by omega
    rw [hidx]; dsimp [d1Partial, weightSum]
    rw [R.ofQ_add]
    have hsp : (d1Partial x y (m + k) + R.abs (x.coord (m + k) - y.coord (m + k))) - d1Partial x y m =
               (d1Partial x y (m + k) - d1Partial x y m) + R.abs (x.coord (m + k) - y.coord (m + k)) := by
      simp only [R.sub_eq_add_neg]; ac_rfl
    rw [hsp]
    exact R.add_le_add ih (coord_diff_le_weight x y (m + k))

theorem d1Partial_cauchy (x y : HilbertCube) :
    ∀ m n : Nat, m ≤ n →
      R.abs (d1Partial x y m - d1Partial x y n) ≤ R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
  intro m n hmn
  rw [R.abs_sub_comm]
  have hnn : (0 : R) ≤ d1Partial x y n - d1Partial x y m := by
    have := R.add_le_add_right (d1Partial_mono x y hmn) (-d1Partial x y m)
    rwa [R.add_neg_cancel] at this
  rw [R.abs_of_nonneg hnn]
  have heq : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [heq]
  exact R.le_trans (d1Partial_diff_le x y m (n - m)) (R.ofQ_le_iff.mpr (weightSum_le_inv_pow2 m (n - m)))

noncomputable def d1 (x y : HilbertCube) : R :=
  R.lim (d1Partial x y) (d1Partial_cauchy x y)

theorem d1_nonneg (x y : HilbertCube) : (0 : R) ≤ d1 x y :=
  R.le_lim_of_mono _ (fun _ _ h => d1Partial_mono x y h) 0

theorem d1_self (x : HilbertCube) : d1 x x = (0 : R) := by
  apply R.lim_const_eventually _ 0 0
  intro n _
  induction n with
  | zero => rfl
  | succ k ih => dsimp [d1Partial]; rw [ih (Nat.zero_le k), R.zero_add, R.sub_self, R.abs_of_nonneg (R.le_refl 0)]

theorem d1_symm (x y : HilbertCube) : d1 x y = d1 y x := by
  apply R.lim_congr; intro n
  induction n with
  | zero => rfl
  | succ k ih => dsimp [d1Partial]; rw [ih, R.abs_sub_comm]

theorem d1_eq_zero_iff {x y : HilbertCube} : d1 x y = (0 : R) ↔ x = y := by
  constructor
  · intro h; apply ext; intro k
    have hle : d1Partial x y (k + 1) ≤ (0 : R) := h ▸ R.le_lim_of_mono _ (fun _ _ h => d1Partial_mono x y h) (k + 1)
    have h0 : (0 : R) ≤ d1Partial x y k := d1Partial_mono x y (Nat.zero_le k)
    have habs : R.abs (x.coord k - y.coord k) ≤ (0 : R) := by
      have h1 := R.add_le_add h0 (R.le_refl (R.abs (x.coord k - y.coord k)))
      rw [R.zero_add] at h1; exact R.le_trans h1 hle
    have hz : x.coord k - y.coord k = 0 := R.abs_eq_zero_iff.mp (R.le_antisymm habs (R.abs_nonneg _))
    have := congrArg (fun t => t + y.coord k) hz
    rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
  · intro h; rw [h, d1_self]

theorem d1_triangle (x y z : HilbertCube) : d1 x z ≤ d1 x y + d1 y z := by
  apply R.lim_add_le; intro n
  induction n with
  | zero => dsimp [d1Partial]; rw [R.add_zero]; exact R.le_refl 0
  | succ k ih =>
    dsimp [d1Partial]
    have htr : R.abs (x.coord k - z.coord k) ≤ R.abs (x.coord k - y.coord k) + R.abs (y.coord k - z.coord k) := by
      have hsp : x.coord k - z.coord k = (x.coord k - y.coord k) + (y.coord k - z.coord k) := by
        simp only [R.sub_eq_add_neg]
        calc x.coord k + -z.coord k = (x.coord k + -z.coord k) + 0 := (R.add_zero _).symm
          _ = (x.coord k + -z.coord k) + (y.coord k + -y.coord k) := by rw [R.add_neg_cancel]
          _ = _ := by ac_rfl
      rw [hsp]; exact R.abs_add _ _
    calc d1Partial x z k + R.abs (x.coord k - z.coord k)
        ≤ (d1Partial x y k + d1Partial y z k) + (R.abs (x.coord k - y.coord k) + R.abs (y.coord k - z.coord k)) :=
          R.add_le_add ih htr
      _ = (d1Partial x y k + R.abs (x.coord k - y.coord k)) + (d1Partial y z k + R.abs (y.coord k - z.coord k)) := by ac_rfl

/-! #### 2. The ℓ₂ metric `d2` -/

noncomputable def d2sqPartial (x y : HilbertCube) : Nat → R
  | 0 => 0
  | n + 1 => d2sqPartial x y n + (x.coord n - y.coord n) * (x.coord n - y.coord n)

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases R.le_total 0 a with h | h
  · exact R.mul_nonneg h h
  · have hna : (0 : R) ≤ -a := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
    have hmul : (-a) * (-a) = a * a := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
    rw [← hmul]; exact R.mul_nonneg hna hna

theorem d2sqPartial_mono (x y : HilbertCube) {m n : Nat} (h : m ≤ n) :
    d2sqPartial x y m ≤ d2sqPartial x y n := by
  induction h with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    dsimp [d2sqPartial]
    have := R.add_le_add ih (sq_nonneg (x.coord k - y.coord k))
    rwa [R.add_zero] at this

theorem d2sqPartial_diff_le (x y : HilbertCube) (m k : Nat) :
    d2sqPartial x y (m + k) - d2sqPartial x y m ≤ R.ofQ (weightSum m k) := by
  induction k with
  | zero => simp [weightSum, R.sub_self]; exact R.le_refl 0
  | succ k ih =>
    have hidx : m + (k + 1) = (m + k) + 1 := by omega
    rw [hidx]; dsimp [d2sqPartial, weightSum]
    rw [R.ofQ_add]
    have hsp : (d2sqPartial x y (m + k) + (x.coord (m + k) - y.coord (m + k)) * (x.coord (m + k) - y.coord (m + k))) - d2sqPartial x y m =
               (d2sqPartial x y (m + k) - d2sqPartial x y m) + (x.coord (m + k) - y.coord (m + k)) * (x.coord (m + k) - y.coord (m + k)) := by
      simp only [R.sub_eq_add_neg]; ac_rfl
    rw [hsp]
    exact R.add_le_add ih (R.le_trans (coord_sq_le_abs x y (m + k)) (coord_diff_le_weight x y (m + k)))

theorem d2sqPartial_cauchy (x y : HilbertCube) :
    ∀ m n : Nat, m ≤ n →
      R.abs (d2sqPartial x y m - d2sqPartial x y n) ≤ R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
  intro m n hmn
  rw [R.abs_sub_comm]
  have hnn : (0 : R) ≤ d2sqPartial x y n - d2sqPartial x y m := by
    have := R.add_le_add_right (d2sqPartial_mono x y hmn) (-d2sqPartial x y m)
    rwa [R.add_neg_cancel] at this
  rw [R.abs_of_nonneg hnn]
  have heq : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [heq]
  exact R.le_trans (d2sqPartial_diff_le x y m (n - m)) (R.ofQ_le_iff.mpr (weightSum_le_inv_pow2 m (n - m)))

noncomputable def d2sq (x y : HilbertCube) : R :=
  R.lim (d2sqPartial x y) (d2sqPartial_cauchy x y)

theorem d2sq_nonneg (x y : HilbertCube) : (0 : R) ≤ d2sq x y :=
  R.le_lim_of_mono _ (fun _ _ h => d2sqPartial_mono x y h) 0

noncomputable def d2 (x y : HilbertCube) : R :=
  R.sqrt (d2sq x y) (d2sq_nonneg x y)

theorem d2_nonneg (x y : HilbertCube) : (0 : R) ≤ d2 x y :=
  R.sqrt_nonneg _ _

theorem d2_mul_self (x y : HilbertCube) : d2 x y * d2 x y = d2sq x y :=
  R.sqrt_mul_self _ _

theorem d2_self (x : HilbertCube) : d2 x x = (0 : R) := by
  have hz : d2sq x x = 0 := by
    apply R.lim_const_eventually _ 0 0; intro n _
    induction n with
    | zero => rfl
    | succ k ih => dsimp [d2sqPartial]; rw [ih (Nat.zero_le k), R.zero_add, R.sub_self, R.zero_mul]
  exact R.sqrt_eq_of_mul_self _ (R.le_refl 0) (by rw [R.zero_mul, hz])

theorem d2_symm (x y : HilbertCube) : d2 x y = d2 y x := by
  have hsq : d2sq x y = d2sq y x := by
    apply R.lim_congr; intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      dsimp [d2sqPartial]; rw [ih]; congr 1
      have hneg : y.coord k - x.coord k = -(x.coord k - y.coord k) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [hneg, R.neg_mul, R.mul_neg, R.neg_neg]
  exact R.sqrt_eq_of_mul_self _ (d2_nonneg y x) (by rw [d2_mul_self, hsq])

theorem d2_eq_zero_iff {x y : HilbertCube} : d2 x y = (0 : R) ↔ x = y := by
  constructor
  · intro h; apply ext; intro k
    have hsq : d2sq x y = 0 := by rw [← d2_mul_self, h, R.zero_mul]
    have hle : d2sqPartial x y (k + 1) ≤ (0 : R) := hsq ▸ R.le_lim_of_mono _ (fun _ _ h => d2sqPartial_mono x y h) (k + 1)
    have h0 : (0 : R) ≤ d2sqPartial x y k := d2sqPartial_mono x y (Nat.zero_le k)
    have hterm : (x.coord k - y.coord k) * (x.coord k - y.coord k) ≤ (0 : R) := by
      have h1 := R.add_le_add h0 (R.le_refl ((x.coord k - y.coord k) * (x.coord k - y.coord k)))
      rw [R.zero_add] at h1; exact R.le_trans h1 hle
    have hz : (x.coord k - y.coord k) * (x.coord k - y.coord k) = 0 :=
      R.le_antisymm hterm (sq_nonneg _)
    have hdiff : x.coord k - y.coord k = 0 := by
      apply Classical.byContradiction; intro hne
      have habs_pos : (0 : R) < R.abs (x.coord k - y.coord k) :=
        ⟨R.abs_nonneg _, fun h0 => hne (R.abs_eq_zero_iff.mp h0.symm)⟩
      have hsq_pos : (0 : R) < R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k) :=
        R.mul_pos habs_pos habs_pos
      have habs_sq : R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k) =
                     (x.coord k - y.coord k) * (x.coord k - y.coord k) := by
        rcases R.le_total 0 (x.coord k - y.coord k) with h1 | h1
        · rw [R.abs_of_nonneg h1]
        · rw [R.abs_of_nonpos h1, R.neg_mul, R.mul_neg, R.neg_neg]
      rw [habs_sq, hz] at hsq_pos; exact hsq_pos.2 rfl
    have := congrArg (fun t => t + y.coord k) hdiff
    rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
  · intro h; rw [h, d2_self]

theorem d2_le_d1 (x y : HilbertCube) : d2 x y ≤ d1 x y := by
  have hsq : d2sq x y ≤ d1 x y * d1 x y := by
    apply R.lim_le_of_forall; intro n
    have hpartial : d2sqPartial x y n ≤ d1Partial x y n * d1Partial x y n := by
      induction n with
      | zero => dsimp [d2sqPartial, d1Partial]; rw [R.zero_mul]; exact R.le_refl 0
      | succ k ih =>
        dsimp [d2sqPartial, d1Partial]
        have hnn1 : (0 : R) ≤ d1Partial x y k := d1Partial_mono x y (Nat.zero_le k)
        have hnn2 : (0 : R) ≤ R.abs (x.coord k - y.coord k) := R.abs_nonneg _
        have h2ab : (0 : R) ≤ d1Partial x y k * R.abs (x.coord k - y.coord k) +
                              R.abs (x.coord k - y.coord k) * d1Partial x y k :=
          R.add_le_add (R.mul_nonneg hnn1 hnn2) (R.mul_nonneg hnn2 hnn1) |> fun h => by rwa [R.add_zero] at h
        have habs_sq : (x.coord k - y.coord k) * (x.coord k - y.coord k) =
                       R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k) := by
          rcases R.le_total 0 (x.coord k - y.coord k) with h1 | h1
          · rw [R.abs_of_nonneg h1]
          · rw [R.abs_of_nonpos h1, R.neg_mul, R.mul_neg, R.neg_neg]
        rw [habs_sq, R.add_mul, R.mul_add, R.mul_add]
        have h1 := R.add_le_add ih (R.le_refl (R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k)))
        have h2 := R.add_le_add h1 h2ab
        rw [R.add_zero] at h2
        calc d2sqPartial x y k + R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k)
            ≤ d1Partial x y k * d1Partial x y k + R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k) +
              (d1Partial x y k * R.abs (x.coord k - y.coord k) + R.abs (x.coord k - y.coord k) * d1Partial x y k) := h2
          _ = d1Partial x y k * d1Partial x y k + d1Partial x y k * R.abs (x.coord k - y.coord k) +
              (R.abs (x.coord k - y.coord k) * d1Partial x y k + R.abs (x.coord k - y.coord k) * R.abs (x.coord k - y.coord k)) := by ac_rfl
    have hle_lim : d1Partial x y n ≤ d1 x y := R.le_lim_of_mono _ (fun _ _ h => d1Partial_mono x y h) n
    have hnn_p : (0 : R) ≤ d1Partial x y n := d1Partial_mono x y (Nat.zero_le n)
    have hsq_lim : d1Partial x y n * d1Partial x y n ≤ d1 x y * d1 x y :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hle_lim hnn_p) (R.mul_le_mul_of_nonneg_left hle_lim (d1_nonneg x y))
    exact R.le_trans hpartial hsq_lim
  have hsqrt := R.sqrt_le_sqrt (d2sq_nonneg x y) (R.mul_nonneg (d1_nonneg x y) (d1_nonneg x y)) hsq
  rwa [R.sqrt_eq_of_mul_self _ (d1_nonneg x y) rfl] at hsqrt

/-! #### 3. The ℓ_∞ metric `dInf` -/

noncomputable def dInfPartial (x y : HilbertCube) : Nat → R
  | 0 => 0
  | n + 1 => R.max (dInfPartial x y n) (R.abs (x.coord n - y.coord n))

theorem dInfPartial_mono (x y : HilbertCube) {m n : Nat} (h : m ≤ n) :
    dInfPartial x y m ≤ dInfPartial x y n := by
  induction h with
  | refl => exact R.le_refl _
  | @step k _ ih => exact R.le_trans ih (R.le_max_left _ _)

theorem dInfPartial_le_max_tail (x y : HilbertCube) (m k : Nat) :
    dInfPartial x y (m + k) ≤ R.max (dInfPartial x y m) (R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) := by
  induction k with
  | zero => exact R.le_max_left _ _
  | succ k ih =>
    have hidx : m + (k + 1) = (m + k) + 1 := by omega
    rw [hidx]; dsimp [dInfPartial]
    apply R.max_le ih
    have hw : R.ofQ (weight (m + k)) ≤ R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) :=
      R.ofQ_le_iff.mpr (Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (by omega)))
    exact R.le_trans (coord_diff_le_weight x y (m + k)) (R.le_trans hw (R.le_max_right _ _))

theorem dInfPartial_cauchy (x y : HilbertCube) :
    ∀ m n : Nat, m ≤ n →
      R.abs (dInfPartial x y m - dInfPartial x y n) ≤ R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
  intro m n hmn
  rw [R.abs_sub_comm]
  have hnn : (0 : R) ≤ dInfPartial x y n - dInfPartial x y m := by
    have := R.add_le_add_right (dInfPartial_mono x y hmn) (-dInfPartial x y m)
    rwa [R.add_neg_cancel] at this
  rw [R.abs_of_nonneg hnn]
  have heq : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [heq]
  have hle1 := dInfPartial_le_max_tail x y m (n - m)
  have hle2 : R.max (dInfPartial x y m) (R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) ≤
              dInfPartial x y m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    apply R.max_le
    · have h0q : (0 : R) ≤ R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := R.ofQ_le_iff.mpr (Q.invNat_nonneg (2 ^ m) (Q.pow2_pos m))
      have := R.add_le_add (R.le_refl (dInfPartial x y m)) h0q
      rwa [R.add_zero] at this
    · have h0p : (0 : R) ≤ dInfPartial x y m := dInfPartial_mono x y (Nat.zero_le m)
      have := R.add_le_add h0p (R.le_refl (R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))))
      rwa [R.zero_add] at this
  have hle3 := R.add_le_add_right (R.le_trans hle1 hle2) (-dInfPartial x y m)
  have hR : dInfPartial x y m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) + -dInfPartial x y m =
            R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    calc _ = (dInfPartial x y m + -dInfPartial x y m) + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by ac_rfl
      _ = R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by rw [R.add_neg_cancel, R.zero_add]
  rwa [hR] at hle3

noncomputable def dInf (x y : HilbertCube) : R :=
  R.lim (dInfPartial x y) (dInfPartial_cauchy x y)

theorem dInf_nonneg (x y : HilbertCube) : (0 : R) ≤ dInf x y :=
  R.le_lim_of_mono _ (fun _ _ h => dInfPartial_mono x y h) 0

theorem dInf_self (x : HilbertCube) : dInf x x = (0 : R) := by
  apply R.lim_const_eventually _ 0 0; intro n _
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [dInfPartial]; rw [ih (Nat.zero_le k), R.sub_self, R.abs_of_nonneg (R.le_refl 0)]
    exact R.le_antisymm (R.max_le (R.le_refl 0) (R.le_refl 0)) (R.le_max_left 0 0)

theorem dInf_symm (x y : HilbertCube) : dInf x y = dInf y x := by
  apply R.lim_congr; intro n
  induction n with
  | zero => rfl
  | succ k ih => dsimp [dInfPartial]; rw [ih, R.abs_sub_comm]

theorem dInf_eq_zero_iff {x y : HilbertCube} : dInf x y = (0 : R) ↔ x = y := by
  constructor
  · intro h; apply ext; intro k
    have hle : dInfPartial x y (k + 1) ≤ (0 : R) := h ▸ R.le_lim_of_mono _ (fun _ _ h => dInfPartial_mono x y h) (k + 1)
    have habs : R.abs (x.coord k - y.coord k) ≤ (0 : R) := R.le_trans (R.le_max_right _ _) hle
    have hz : x.coord k - y.coord k = 0 := R.abs_eq_zero_iff.mp (R.le_antisymm habs (R.abs_nonneg _))
    have := congrArg (fun t => t + y.coord k) hz
    rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
  · intro h; rw [h, dInf_self]

theorem dInf_triangle (x y z : HilbertCube) : dInf x z ≤ dInf x y + dInf y z := by
  apply R.lim_add_le; intro n
  induction n with
  | zero => dsimp [dInfPartial]; rw [R.add_zero]; exact R.le_refl 0
  | succ k ih =>
    dsimp [dInfPartial]
    apply R.max_le
    · exact R.le_trans ih (R.add_le_add (R.le_max_left _ _) (R.le_max_left _ _))
    · have htr : R.abs (x.coord k - z.coord k) ≤ R.abs (x.coord k - y.coord k) + R.abs (y.coord k - z.coord k) := by
        have hsp : x.coord k - z.coord k = (x.coord k - y.coord k) + (y.coord k - z.coord k) := by
          simp only [R.sub_eq_add_neg]
          calc x.coord k + -z.coord k = (x.coord k + -z.coord k) + 0 := (R.add_zero _).symm
            _ = (x.coord k + -z.coord k) + (y.coord k + -y.coord k) := by rw [R.add_neg_cancel]
            _ = _ := by ac_rfl
        rw [hsp]; exact R.abs_add _ _
      exact R.le_trans htr (R.add_le_add (R.le_max_right _ _) (R.le_max_right _ _))

theorem dInf_le_d1 (x y : HilbertCube) : dInf x y ≤ d1 x y := by
  apply R.lim_le; intro n
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    dsimp [dInfPartial, d1Partial]
    apply R.max_le
    · have := R.add_le_add ih (R.abs_nonneg (x.coord k - y.coord k)); rwa [R.add_zero] at this
    · have h0p : (0 : R) ≤ d1Partial x y k := d1Partial_mono x y (Nat.zero_le k)
      have := R.add_le_add h0p (R.le_refl (R.abs (x.coord k - y.coord k)))
      rwa [R.zero_add] at this

end HilbertCube

/-! ### Part 4: Countable Dense Subsets, Corner Preservation, and Disproof of Problem 29 -/

/-- A subset `S` of `α` is countable if there exists a surjection `Nat → Option α` covering `S`. -/
def IsCountable {α : Type} (S : α → Prop) : Prop :=
  ∃ f : Nat → Option α, ∀ x, S x → ∃ n, f n = some x

/-- `S` is dense in `(HilbertCube, d)` if every positive-radius ball around every point meets `S`. -/
def IsDense (d : HilbertCube → HilbertCube → R) (S : HilbertCube → Prop) : Prop :=
  ∀ x : HilbertCube, ∀ δ : R, (0 : R) < δ → ∃ y : HilbertCube, S y ∧ d y x < δ

/-- `h` is a bijection on `HilbertCube`. -/
def IsBijection (h : HilbertCube → HilbertCube) : Prop :=
  (∀ x y, h x = h y → x = y) ∧ (∀ y, ∃ x, h x = y)

/-- `h` is an `ε`-almost isometry with respect to metric `d`
    (Dijkstra 2010; Hrušák–van Mill 2018, Section 3.7, p. 193). -/
def IsAlmostIsometry (d : HilbertCube → HilbertCube → R) (ε : R)
    (h : HilbertCube → HilbertCube) : Prop :=
  IsBijection h ∧
  ∀ x y : HilbertCube, x ≠ y →
    ((1 : R) - ε) * d x y < d (h x) (h y) ∧ d (h x) (h y) < ((1 : R) + ε) * d x y

/-- `(HilbertCube, d)` is Lipschitz countable dense homogeneous (Lipschitz-CDH):
    for every `ε > 0` and any two countable dense subsets `A, B`, there exists an
    `ε`-almost isometry `h` mapping `A` onto `B`. -/
def IsLipschitzCDH (d : HilbertCube → HilbertCube → R) : Prop :=
  ∀ ε : R, (0 : R) < ε →
    ∀ A B : HilbertCube → Prop,
      IsCountable A → IsDense d A →
      IsCountable B → IsDense d B →
      ∃ h : HilbertCube → HilbertCube,
        IsAlmostIsometry d ε h ∧ (∀ y, (∃ x, A x ∧ h x = y) ↔ B y)

/-! #### Explicit Countable Dense Subsets `pseudoIntSet` (no corners) and `withOriginSet` -/

def frac01 (p q : Nat) : Q := Q.frac ((p + 1 : Nat) : Int) (p + q + 2) (by omega)

theorem frac01_pos (p q : Nat) : (0 : R) < R.ofQ (frac01 p q) := by
  apply R.ofQ_lt_iff.mpr
  constructor
  · change PreQ.le PreQ.zero ⟨((p + 1 : Nat) : Int), p + q + 2, by omega⟩
    unfold PreQ.le PreQ.zero; dsimp; omega
  · intro heq
    have h := Q.exact heq
    unfold PreQ.eqv PreQ.ofNat at h; dsimp at h; omega

theorem frac01_lt_one (p q : Nat) : R.ofQ (frac01 p q) < (1 : R) := by
  apply R.ofQ_lt_iff.mpr
  constructor
  · change PreQ.le ⟨((p + 1 : Nat) : Int), p + q + 2, by omega⟩ (PreQ.ofNat 1)
    unfold PreQ.le PreQ.ofNat; dsimp; omega
  · intro heq
    have h := Q.exact heq
    unfold PreQ.eqv PreQ.ofNat at h; dsimp at h; omega

def halfQ : Q := Q.invNat 2 (by omega)

theorem halfQ_pos : (0 : R) < R.ofQ halfQ := R.ofQ_lt_iff.mpr (Q.invNat_pos 2 (by omega))

theorem halfQ_lt_one : R.ofQ halfQ < (1 : R) := by
  apply R.ofQ_lt_iff.mpr
  constructor
  · change PreQ.le (PreQ.invNat 2 (by omega)) (PreQ.ofNat 1); unfold PreQ.le PreQ.invNat PreQ.ofNat; dsimp; omega
  · intro heq; have h := Q.exact heq; unfold PreQ.eqv PreQ.invNat PreQ.ofNat at h; dsimp at h; omega

def pointOfList (L : List (Nat × Nat)) : HilbertCube where
  coord := fun n =>
    match L[n]? with
    | some (p, q) => R.ofQ (frac01 p q * weight n)
    | none => R.ofQ (halfQ * weight n)
  nonneg := fun n => by
    split
    · rename_i p q _; rw [R.ofQ_mul]; exact R.mul_nonneg (frac01_pos p q).1 (weight_nonneg n)
    · rw [R.ofQ_mul]; exact R.mul_nonneg halfQ_pos.1 (weight_nonneg n)
  le_bound := fun n => by
    split
    · rename_i p q _
      rw [R.ofQ_mul]
      have := R.mul_le_mul_of_nonneg_right (frac01_lt_one p q).1 (weight_nonneg n)
      rwa [R.one_mul] at this
    · rw [R.ofQ_mul]
      have := R.mul_le_mul_of_nonneg_right halfQ_lt_one.1 (weight_nonneg n)
      rwa [R.one_mul] at this

theorem pointOfList_not_corner (L : List (Nat × Nat)) : ¬ HilbertCube.IsCorner (pointOfList L) := by
  intro hc
  have h0 := hc 0
  dsimp [pointOfList] at h0
  split at h0
  · rename_i p q _
    rw [R.ofQ_mul] at h0
    rcases h0 with hz | hw
    · exact (R.mul_pos (frac01_pos p q) (weight_pos 0)).2 hz.symm
    · have hlt := R.mul_lt_mul_of_pos_right (frac01_lt_one p q) (weight_pos 0)
      rw [R.one_mul] at hlt
      exact hlt.2 hw
  · rw [R.ofQ_mul] at h0
    rcases h0 with hz | hw
    · exact (R.mul_pos halfQ_pos (weight_pos 0)).2 hz.symm
    · have hlt := R.mul_lt_mul_of_pos_right halfQ_lt_one (weight_pos 0)
      rw [R.one_mul] at hlt
      exact hlt.2 hw

/-- Countable dense subset `B` lying in the pseudo-interior (containing no corners). -/
def pseudoIntSet (x : HilbertCube) : Prop :=
  ∃ L : List (Nat × Nat), pointOfList L = x

/-- Countable dense subset `A = B ∪ {origin}` containing the corner `origin`. -/
def withOriginSet (x : HilbertCube) : Prop :=
  pseudoIntSet x ∨ x = HilbertCube.origin

-- Explicit enumeration of `Nat × Nat` and `List (Nat × Nat)` via binary pairing
def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

def unpairAux : Nat → Nat → Nat × Nat
  | 0, rem => (0, rem)
  | fuel + 1, rem =>
    if rem ≤ fuel then (fuel - rem, rem)
    else unpairAux fuel (rem - (fuel + 1))

-- Simpler provable bijective pairing: encode `(a, b)` as `2^a * (2*b + 1)`
def pairPow (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

def unpairPow : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 1 then (0, (n + 1) / 2)
    else
      let (a, b) := unpairPow ((n + 1) / 2)
      (a + 1, b)
termination_by n => n

theorem unpairPow_pairPow (a b : Nat) : unpairPow (pairPow a b) = (a, b) := by
  induction a with
  | zero =>
    unfold pairPow
    have h : 2 ^ 0 * (2 * b + 1) = (2 * b) + 1 := by simp
    rw [h]; unfold unpairPow
    have hmod : (2 * b + 1) % 2 = 1 := by omega
    have hdiv : (2 * b + 1) / 2 = b := by omega
    simp [hmod, hdiv]
  | succ a ih =>
    unfold pairPow
    have hpos : 0 < 2 ^ (a + 1) * (2 * b + 1) := Nat.mul_pos (Q.pow2_pos (a + 1)) (by omega)
    have hval : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ]; ac_rfl
    have heven : (2 ^ (a + 1) * (2 * b + 1)) % 2 = 0 := by rw [hval]; omega
    have hdiv : (2 ^ (a + 1) * (2 * b + 1)) / 2 = pairPow a b := by
      unfold pairPow; rw [hval]; omega
    conv => lhs; unfold unpairPow
    split
    · omega
    · rename_i m hm
      have hmod1 : ¬ (m + 1) % 2 = 1 := by omega
      simp only [hmod1, ↓reduceIte]
      have hdiv' : (m + 1) / 2 = pairPow a b := by omega
      rw [hdiv', ih]

def encodeList : List (Nat × Nat) → Nat
  | [] => 0
  | (p, q) :: rest => pairPow (pairPow p q) (encodeList rest)

def decodeList : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 =>
    let pair := unpairPow (n + 1)
    let pq := unpairPow pair.1
    pq :: decodeList pair.2
termination_by n => n
decreasing_by
  have hlt : ∀ k : Nat, 0 < k → (unpairPow k).2 < k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk
      cases k with
      | zero => omega
      | succ m =>
        unfold unpairPow
        by_cases hodd : (m + 1) % 2 = 1
        · simp only [hodd, ↓reduceIte]; omega
        · simp only [hodd, ↓reduceIte]
          have hpos2 : 0 < (m + 1) / 2 := by omega
          have hlt2 : (m + 1) / 2 < m + 1 := by omega
          have hsub := ih ((m + 1) / 2) hlt2 hpos2
          omega
  exact hlt (n + 1) (by omega)

theorem decodeList_encodeList (L : List (Nat × Nat)) : decodeList (encodeList L) = L := by
  induction L with
  | nil => simp [encodeList, decodeList]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    dsimp [encodeList]
    have hpos : 0 < pairPow (pairPow p q) (encodeList rest) :=
      Nat.mul_pos (Q.pow2_pos _) (by omega)
    conv => lhs; unfold decodeList
    split
    · omega
    · rename_i m hm
      have hpair : unpairPow (m + 1) = (pairPow p q, encodeList rest) := by
        have hm' : m + 1 = pairPow (pairPow p q) (encodeList rest) := hm.symm
        rw [hm']; exact unpairPow_pairPow _ _
      simp only [hpair, unpairPow_pairPow, ih]

theorem pseudoIntSet_countable : IsCountable pseudoIntSet := by
  refine ⟨fun n => some (pointOfList (decodeList n)), fun x hx => ?_⟩
  obtain ⟨L, rfl⟩ := hx
  exact ⟨encodeList L, by dsimp; rw [decodeList_encodeList]⟩

theorem withOriginSet_countable : IsCountable withOriginSet := by
  refine ⟨fun n => match n with | 0 => some HilbertCube.origin | k + 1 => some (pointOfList (decodeList k)), fun x hx => ?_⟩
  rcases hx with ⟨L, rfl⟩ | rfl
  · exact ⟨encodeList L + 1, by simp [decodeList_encodeList]⟩
  · exact ⟨0, rfl⟩

-- Density of `pseudoIntSet` in `d1` (hence also in `d2` and `dInf`)
private theorem approx_coord_rational (c w : R) (hw : (0 : R) < w) (hc0 : (0 : R) ≤ c) (hcw : c ≤ w)
    (M : Nat) (hM : 2 ≤ M) :
    ∃ p q : Nat, p + q + 2 = M ∧
      R.abs (R.ofQ (frac01 p q) * w - c) ≤ R.ofQ (Q.invNat M (by omega)) * w := by
  -- Find m ∈ {1, ..., M - 1} such that |(m / M) * w - c| ≤ (1 / M) * w
  have hex : ∃ m : Nat, 1 ≤ m ∧ m ≤ M - 1 ∧
      R.abs (R.ofQ (Q.frac (m : Int) M (by omega)) * w - c) ≤ R.ofQ (Q.invNat M (by omega)) * w := by
    -- Induction on k from 1 to M - 1: either c ≤ (k / M)*w or we step up
    have hstep : ∀ k : Nat, 1 ≤ k → k ≤ M - 1 →
        (c ≤ R.ofQ (Q.frac ((k + 1 : Nat) : Int) M (by omega)) * w →
         ∃ m : Nat, 1 ≤ m ∧ m ≤ k ∧
           R.abs (R.ofQ (Q.frac (m : Int) M (by omega)) * w - c) ≤ R.ofQ (Q.invNat M (by omega)) * w) := by
      intro k hk1 hkM
      induction k with
      | zero => omega
      | succ j ih =>
        intro hle
        by_cases hj : j = 0
        · subst hj
          refine ⟨1, by omega, by omega, ?_⟩
          rw [R.abs_le_iff]
          have h1M : Q.frac ((1 : Nat) : Int) M (by omega) = Q.invNat M (by omega) := by apply Q.sound; rfl
          have h2M : Q.frac ((2 : Nat) : Int) M (by omega) = Q.invNat M (by omega) + Q.invNat M (by omega) := by
            apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.invNat; dsimp; simp only [Int.one_mul]
            have h1 : (M : Int) + (M : Int) = 2 * (M : Int) := by omega
            rw [h1]; ac_rfl
          rw [h1M]
          constructor
          · -- -(1/M * w) ≤ (1/M * w) - c  <=>  c ≤ 2/M * w
            rw [h2M, R.ofQ_add, R.add_mul] at hle
            have h1 := R.add_le_add_right hle (-(R.ofQ (Q.invNat M (by omega)) * w) + -c)
            have hL : c + (-(R.ofQ (Q.invNat M (by omega)) * w) + -c) = -(R.ofQ (Q.invNat M (by omega)) * w) := by
              calc _ = (c + -c) + -(R.ofQ (Q.invNat M (by omega)) * w) := by ac_rfl
                _ = -(R.ofQ (Q.invNat M (by omega)) * w) := by rw [R.add_neg_cancel, R.zero_add]
            have hR : (R.ofQ (Q.invNat M (by omega)) * w + R.ofQ (Q.invNat M (by omega)) * w) +
                      (-(R.ofQ (Q.invNat M (by omega)) * w) + -c) = R.ofQ (Q.invNat M (by omega)) * w - c := by
              rw [R.sub_eq_add_neg]
              calc _ = (R.ofQ (Q.invNat M (by omega)) * w + -(R.ofQ (Q.invNat M (by omega)) * w)) +
                       (R.ofQ (Q.invNat M (by omega)) * w + -c) := by ac_rfl
                _ = R.ofQ (Q.invNat M (by omega)) * w + -c := by rw [R.add_neg_cancel, R.zero_add]
            rw [hL, hR] at h1; exact h1
          · -- (1/M * w) - c ≤ 1/M * w  <=>  0 ≤ c
            have h1 := R.add_le_add (R.le_refl (R.ofQ (Q.invNat M (by omega)) * w)) (R.neg_le_neg hc0)
            rwa [R.neg_zero, R.add_zero] at h1
        · rcases R.le_total c (R.ofQ (Q.frac ((j + 1 : Nat) : Int) M (by omega)) * w) with hle_j | hge_j
          · obtain ⟨m, hm1, hmj, hm⟩ := ih (by omega) (by omega) hle_j
            exact ⟨m, hm1, by omega, hm⟩
          · refine ⟨j + 1, by omega, by omega, ?_⟩
            rw [R.abs_le_iff]
            have hsucc : Q.frac ((j + 1 + 1 : Nat) : Int) M (by omega) =
                         Q.frac ((j + 1 : Nat) : Int) M (by omega) + Q.invNat M (by omega) := by
              apply Q.sound; unfold PreQ.eqv PreQ.add PreQ.invNat; dsimp
              simp only [Int.one_mul]
              rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul]
              congr 1; congr 1; ac_rfl
            constructor
            · rw [hsucc, R.ofQ_add, R.add_mul] at hle
              have h1 := R.add_le_add_right hle (-(R.ofQ (Q.invNat M (by omega)) * w) + -c)
              have hL : c + (-(R.ofQ (Q.invNat M (by omega)) * w) + -c) = -(R.ofQ (Q.invNat M (by omega)) * w) := by
                calc _ = (c + -c) + -(R.ofQ (Q.invNat M (by omega)) * w) := by ac_rfl
                  _ = -(R.ofQ (Q.invNat M (by omega)) * w) := by rw [R.add_neg_cancel, R.zero_add]
              have hR : (R.ofQ (Q.frac ((j + 1 : Nat) : Int) M (by omega)) * w + R.ofQ (Q.invNat M (by omega)) * w) +
                        (-(R.ofQ (Q.invNat M (by omega)) * w) + -c) =
                        R.ofQ (Q.frac ((j + 1 : Nat) : Int) M (by omega)) * w - c := by
                rw [R.sub_eq_add_neg]
                calc _ = (R.ofQ (Q.invNat M (by omega)) * w + -(R.ofQ (Q.invNat M (by omega)) * w)) +
                         (R.ofQ (Q.frac ((j + 1 : Nat) : Int) M (by omega)) * w + -c) := by ac_rfl
                  _ = R.ofQ (Q.frac ((j + 1 : Nat) : Int) M (by omega)) * w + -c := by rw [R.add_neg_cancel, R.zero_add]
              rw [hL, hR] at h1; exact h1
            · have hle0 : R.ofQ (Q.frac ((j + 1 : Nat) : Int) M (by omega)) * w - c ≤ (0 : R) := by
                have := R.add_le_add_right hge_j (-c); rwa [R.add_neg_cancel] at this
              exact R.le_trans hle0 (R.mul_nonneg (R.ofQ_le_iff.mpr (Q.invNat_nonneg M (by omega))) hw.1)
    have hMM : Q.frac ((M - 1 + 1 : Nat) : Int) M (by omega) = (1 : Q) := by
      apply Q.sound; unfold PreQ.eqv PreQ.ofNat; dsimp; omega
    have htop : c ≤ R.ofQ (Q.frac ((M - 1 + 1 : Nat) : Int) M (by omega)) * w := by
      rw [hMM]; change c ≤ (1 : R) * w; rwa [R.one_mul]
    exact hstep (M - 1) (by omega) (Nat.le_refl _) htop
  obtain ⟨m, hm1, hmM, hm⟩ := hex
  refine ⟨m - 1, M - 1 - m, by omega, ?_⟩
  have heq : frac01 (m - 1) (M - 1 - m) = Q.frac (m : Int) M (by omega) := by
    unfold frac01; apply Q.sound; unfold PreQ.eqv; dsimp
    have h1 : ((m - 1 : Nat) : Int) + 1 = (m : Int) := by omega
    have h2 : ((m - 1 : Nat) : Int) + ((M - 1 - m : Nat) : Int) + 2 = (M : Int) := by omega
    rw [h1, h2]
  rwa [heq]

theorem pseudoIntSet_dense_d1 : IsDense HilbertCube.d1 pseudoIntSet := by
  intro x δ hδ
  obtain ⟨K, hK⟩ := R.archimedean_pow2 hδ
  let N := K + 1
  let M := 2 ^ (K + 2)
  have hM2 : 2 ≤ M := by
    have := R.pow2_ge_succ (K + 2); omega
  -- Construct list L of length N approximating x.coord n for n < N
  have hbuild : ∀ k : Nat, ∃ L : List (Nat × Nat), L.length = k ∧
      ∀ n : Nat, n < k →
        R.abs ((pointOfList L).coord n - x.coord n) ≤ R.ofQ (Q.invNat M (by omega)) * R.ofQ (weight n) := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨L, hlen, hL⟩ := ih
      obtain ⟨p, q, _, hpq⟩ := approx_coord_rational (x.coord k) (R.ofQ (weight k)) (weight_pos k) (x.nonneg k) (x.le_bound k) M hM2
      refine ⟨L ++ [(p, q)], by simp [hlen], fun n hn => ?_⟩
      by_cases hnk : n < k
      · have hget : (L ++ [(p, q)])[n]? = L[n]? := List.getElem?_append_left (by omega)
        have hcoord : (pointOfList (L ++ [(p, q)])).coord n = (pointOfList L).coord n := by
          dsimp [pointOfList]; rw [hget]
        rw [hcoord]; exact hL n hnk
      · have heqk : n = k := by omega
        subst heqk
        have hget : (L ++ [(p, q)])[n]? = some (p, q) := by
          rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
        have hcoord : (pointOfList (L ++ [(p, q)])).coord n = R.ofQ (frac01 p q) * R.ofQ (weight n) := by
          dsimp [pointOfList]; rw [hget]; dsimp; rw [R.ofQ_mul]
        rw [hcoord]; exact hpq
  obtain ⟨L, hlen, hL⟩ := hbuild N
  refine ⟨pointOfList L, ⟨L, rfl⟩, ?_⟩
  -- Bound d1 (pointOfList L) x ≤ 2^{-(K+1)} < 2^{-K} < δ
  have hd1_le : HilbertCube.d1 (pointOfList L) x ≤ R.ofQ (Q.invNat (2 ^ (K + 1)) (Q.pow2_pos _)) := by
    apply R.lim_le_of_forall; intro m
    -- Split partial sum at N
    have hprefix : ∀ j : Nat, j ≤ N →
        HilbertCube.d1Partial (pointOfList L) x j ≤
        R.ofQ (Q.invNat M (by omega)) * R.ofQ (HilbertCube.weightSum 0 j) := by
      intro j hj
      induction j with
      | zero =>
        dsimp [HilbertCube.d1Partial, HilbertCube.weightSum]
        change (0 : R) ≤ R.ofQ (Q.invNat M (by omega)) * (0 : R)
        rw [R.mul_zero]; exact R.le_refl 0
      | succ j ih =>
        dsimp [HilbertCube.d1Partial, HilbertCube.weightSum]
        rw [R.ofQ_add, R.mul_add, Nat.zero_add]
        exact R.add_le_add (ih (by omega)) (hL j (by omega))
    have hpref_N : HilbertCube.d1Partial (pointOfList L) x N ≤ R.ofQ (Q.invNat (2 ^ (K + 2)) (Q.pow2_pos _)) := by
      have h1 := hprefix N (Nat.le_refl N)
      have hw1 : HilbertCube.weightSum 0 N ≤ (1 : Q) := by
        have := HilbertCube.weightSum_le_inv_pow2 0 N
        have h1q : Q.invNat (2 ^ 0) (Q.pow2_pos 0) = (1 : Q) := by apply Q.sound; rfl
        rwa [h1q] at this
      have h2 := R.mul_le_mul_of_nonneg_left (R.ofQ_le_iff.mpr hw1) (R.ofQ_le_iff.mpr (Q.invNat_nonneg M (by omega)))
      have h1r : R.ofQ (1 : Q) = (1 : R) := rfl
      rw [h1r, R.mul_one] at h2
      exact R.le_trans h1 h2
    -- Tail for n ≥ N: |(1/2) * weight n - x.coord n| ≤ (1/2) * weight n = weight (n + 1)
    have htail_step : ∀ n : Nat, N ≤ n →
        R.abs ((pointOfList L).coord n - x.coord n) ≤ R.ofQ (weight (n + 1)) := by
      intro n hn
      have hget : L[n]? = none := List.getElem?_eq_none (by omega)
      have hcoord : (pointOfList L).coord n = R.ofQ (halfQ * weight n) := by
        dsimp [pointOfList]; rw [hget]
      have hhalf_w : halfQ * weight n = weight (n + 1) := by
        unfold halfQ weight; apply Q.sound; unfold PreQ.eqv PreQ.mul PreQ.invNat
        show (1 : Int) * 1 * ((2 ^ (n + 1 + 1) : Nat) : Int) = 1 * ((2 * 2 ^ (n + 1) : Nat) : Int)
        have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]; omega
      rw [hcoord, hhalf_w, R.abs_le_iff]
      have h2w : R.ofQ (weight (n + 1)) + R.ofQ (weight (n + 1)) = R.ofQ (weight n) := by
        rw [← R.ofQ_add]; congr 1; exact Q.inv_pow2_add_self (n + 1)
      constructor
      · have h1 := R.add_le_add_right (x.le_bound n) (-(R.ofQ (weight (n + 1))) + -x.coord n)
        rw [← h2w] at h1
        have hL : x.coord n + (-(R.ofQ (weight (n + 1))) + -x.coord n) = -(R.ofQ (weight (n + 1))) := by
          calc _ = (x.coord n + -x.coord n) + -(R.ofQ (weight (n + 1))) := by ac_rfl
            _ = -(R.ofQ (weight (n + 1))) := by rw [R.add_neg_cancel, R.zero_add]
        have hR : (R.ofQ (weight (n + 1)) + R.ofQ (weight (n + 1))) + (-(R.ofQ (weight (n + 1))) + -x.coord n) =
                  R.ofQ (weight (n + 1)) - x.coord n := by
          rw [R.sub_eq_add_neg]
          calc _ = (R.ofQ (weight (n + 1)) + -(R.ofQ (weight (n + 1)))) + (R.ofQ (weight (n + 1)) + -x.coord n) := by ac_rfl
            _ = R.ofQ (weight (n + 1)) + -x.coord n := by rw [R.add_neg_cancel, R.zero_add]
        rw [hL, hR] at h1; exact h1
      · have h1 := R.add_le_add (R.le_refl (R.ofQ (weight (n + 1)))) (R.neg_le_neg (x.nonneg n))
        rwa [R.neg_zero, R.add_zero] at h1
    rcases Nat.le_total m N with hmN | hNm
    · have h1 := R.le_trans (HilbertCube.d1Partial_mono (pointOfList L) x hmN) hpref_N
      have h2 : Q.invNat (2 ^ (K + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ (K + 1)) (Q.pow2_pos _) :=
        Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (by omega))
      exact R.le_trans h1 (R.ofQ_le_iff.mpr h2)
    · have htail : ∀ k : Nat,
          HilbertCube.d1Partial (pointOfList L) x (N + k) ≤
          HilbertCube.d1Partial (pointOfList L) x N + R.ofQ (HilbertCube.weightSum (N + 1) k) := by
        intro k
        induction k with
        | zero => dsimp [HilbertCube.weightSum]; change _ ≤ _ + (0 : R); rw [R.add_zero]; exact R.le_refl _
        | succ k ih =>
          have hidx : N + (k + 1) = (N + k) + 1 := by omega
          rw [hidx]; dsimp [HilbertCube.d1Partial, HilbertCube.weightSum]
          rw [R.ofQ_add, ← R.add_assoc]
          have hw_idx : weight (N + 1 + k) = weight (N + k + 1) := by congr 1; omega
          rw [hw_idx]
          exact R.add_le_add ih (htail_step (N + k) (by omega))
      have heqm : m = N + (m - N) := (Nat.add_sub_of_le hNm).symm
      rw [heqm]
      have h1 := htail (m - N)
      have h2 := R.ofQ_le_iff.mpr (HilbertCube.weightSum_le_inv_pow2 (N + 1) (m - N))
      calc HilbertCube.d1Partial (pointOfList L) x (N + (m - N))
          ≤ HilbertCube.d1Partial (pointOfList L) x N + R.ofQ (HilbertCube.weightSum (N + 1) (m - N)) := h1
        _ ≤ R.ofQ (Q.invNat (2 ^ (K + 2)) (Q.pow2_pos _)) + R.ofQ (Q.invNat (2 ^ (K + 2)) (Q.pow2_pos _)) :=
            R.add_le_add hpref_N h2
        _ = R.ofQ (Q.invNat (2 ^ (K + 2)) (Q.pow2_pos _) + Q.invNat (2 ^ (K + 2)) (Q.pow2_pos _)) := (R.ofQ_add _ _).symm
        _ = R.ofQ (Q.invNat (2 ^ (K + 1)) (Q.pow2_pos _)) := by rw [Q.inv_pow2_add_self]
  have hlt_pow : Q.invNat (2 ^ (K + 1)) (Q.pow2_pos _) < Q.invNat (2 ^ K) (Q.pow2_pos K) := by
    have hgt : 2 ^ K < 2 ^ (K + 1) := by rw [Nat.pow_succ]; have := Q.pow2_pos K; omega
    constructor
    · exact Q.invNat_le_invNat _ _ (Nat.le_of_lt hgt)
    · intro heq
      have h1 := Q.exact heq
      unfold PreQ.eqv PreQ.invNat at h1; dsimp at h1
      have h2 : ((2 ^ K : Nat) : Int) = ((2 ^ (K + 1) : Nat) : Int) := by simpa [Int.one_mul] using h1
      have h3 : 2 ^ K = 2 ^ (K + 1) := Int.ofNat.inj h2
      omega
  exact R.lt_of_le_of_lt hd1_le (R.lt_trans (R.ofQ_lt_iff.mpr hlt_pow) hK)

theorem pseudoIntSet_dense_d2 : IsDense HilbertCube.d2 pseudoIntSet := by
  intro x δ hδ
  obtain ⟨y, hy, hlt⟩ := pseudoIntSet_dense_d1 x δ hδ
  exact ⟨y, hy, R.lt_of_le_of_lt (HilbertCube.d2_le_d1 y x) hlt⟩

theorem pseudoIntSet_dense_dInf : IsDense HilbertCube.dInf pseudoIntSet := by
  intro x δ hδ
  obtain ⟨y, hy, hlt⟩ := pseudoIntSet_dense_d1 x δ hδ
  exact ⟨y, hy, R.lt_of_le_of_lt (HilbertCube.dInf_le_d1 y x) hlt⟩

theorem withOriginSet_dense {d : HilbertCube → HilbertCube → R} (h : IsDense d pseudoIntSet) :
    IsDense d withOriginSet := by
  intro x δ hδ
  obtain ⟨y, hy, hlt⟩ := h x δ hδ
  exact ⟨y, Or.inl hy, hlt⟩

/-! #### Non-corner Antipodal Pair Construction -/

private theorem noncorner_exists_interior_coord {q : HilbertCube} (hq : ¬ HilbertCube.IsCorner q) :
    ∃ k : Nat, (0 : R) < q.coord k ∧ q.coord k < R.ofQ (weight k) := by
  apply Classical.byContradiction; intro h
  apply hq; intro k
  rcases Classical.em (q.coord k = 0) with h0 | h0
  · exact Or.inl h0
  · rcases Classical.em (q.coord k = R.ofQ (weight k)) with hw | hw
    · exact Or.inr hw
    · exact False.elim (h ⟨k, ⟨q.nonneg k, fun heq => h0 heq.symm⟩, ⟨q.le_bound k, hw⟩⟩)

private theorem two_eq_one_add_one : (2 : R) = (1 : R) + (1 : R) := by
  change R.ofQ (Q.ofNat 2) = R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1)
  rw [← R.ofQ_add]; apply R.sound; intro k; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (Q.ofNat 2 - (Q.ofNat 1 + Q.ofNat 1)) ≤ _
  have h12 : Q.ofNat 1 + Q.ofNat 1 = Q.ofNat 2 := by apply Q.sound; rfl
  rw [h12, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact Q.invNat_nonneg _ _

noncomputable def antipodalPlus (q : HilbertCube) (k : Nat) (r : R)
    (hr0 : (0 : R) ≤ r) (hrw : q.coord k + r ≤ R.ofQ (weight k)) : HilbertCube where
  coord := fun n => if n = k then q.coord k + r else q.coord n
  nonneg := fun n => by
    split
    · have := R.add_le_add (q.nonneg k) hr0; rwa [R.add_zero] at this
    · exact q.nonneg n
  le_bound := fun n => by
    split
    · rename_i heq; subst heq; exact hrw
    · exact q.le_bound n

noncomputable def antipodalMinus (q : HilbertCube) (k : Nat) (r : R)
    (hr0 : (0 : R) ≤ r) (hrq : r ≤ q.coord k) : HilbertCube where
  coord := fun n => if n = k then q.coord k - r else q.coord n
  nonneg := fun n => by
    split
    · have := R.add_le_add_right hrq (-r); rwa [R.add_neg_cancel] at this
    · exact q.nonneg n
  le_bound := fun n => by
    split
    · rename_i heq; subst heq
      have h1 := R.add_le_add (q.le_bound n) (R.neg_le_neg hr0)
      rwa [R.neg_zero, R.add_zero] at h1
    · exact q.le_bound n

private theorem d1_single_coord (a b : HilbertCube) (k : Nat) (c : R)
    (hdiff : ∀ n, R.abs (a.coord n - b.coord n) = if n = k then c else 0) :
    HilbertCube.d1 a b = c := by
  apply R.lim_const_eventually _ c (k + 1)
  have hbelow : ∀ m, m ≤ k → HilbertCube.d1Partial a b m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ j ih =>
      dsimp [HilbertCube.d1Partial]
      have hne : j ≠ k := by omega
      rw [ih (by omega), hdiff j]; simp only [hne, ↓reduceIte, R.add_zero]
  intro n hn
  induction n with
  | zero => omega
  | succ j ih =>
    dsimp [HilbertCube.d1Partial]
    by_cases hjk : j = k
    · subst hjk; rw [hbelow j (Nat.le_refl j), hdiff j]; simp only [↓reduceIte, R.zero_add]
    · rw [ih (by omega), hdiff j]; simp only [hjk, ↓reduceIte, R.add_zero]

private theorem d2sq_single_coord (a b : HilbertCube) (k : Nat) (c : R)
    (hdiff : ∀ n, (a.coord n - b.coord n) * (a.coord n - b.coord n) = if n = k then c * c else 0) :
    HilbertCube.d2sq a b = c * c := by
  apply R.lim_const_eventually _ (c * c) (k + 1)
  have hbelow : ∀ m, m ≤ k → HilbertCube.d2sqPartial a b m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ j ih =>
      dsimp [HilbertCube.d2sqPartial]
      have hne : j ≠ k := by omega
      rw [ih (by omega), hdiff j]; simp only [hne, ↓reduceIte, R.add_zero]
  intro n hn
  induction n with
  | zero => omega
  | succ j ih =>
    dsimp [HilbertCube.d2sqPartial]
    by_cases hjk : j = k
    · subst hjk; rw [hbelow j (Nat.le_refl j), hdiff j]; simp only [↓reduceIte, R.zero_add]
    · rw [ih (by omega), hdiff j]; simp only [hjk, ↓reduceIte, R.add_zero]

private theorem dInf_single_coord (a b : HilbertCube) (k : Nat) (c : R) (hc : (0 : R) ≤ c)
    (hdiff : ∀ n, R.abs (a.coord n - b.coord n) = if n = k then c else 0) :
    HilbertCube.dInf a b = c := by
  apply R.lim_const_eventually _ c (k + 1)
  have hbelow : ∀ m, m ≤ k → HilbertCube.dInfPartial a b m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ j ih =>
      dsimp [HilbertCube.dInfPartial]
      have hne : j ≠ k := by omega
      rw [ih (by omega), hdiff j]; simp only [hne, ↓reduceIte]
      exact R.le_antisymm (R.max_le (R.le_refl 0) (R.le_refl 0)) (R.le_max_left 0 0)
  intro n hn
  induction n with
  | zero => omega
  | succ j ih =>
    dsimp [HilbertCube.dInfPartial]
    by_cases hjk : j = k
    · subst hjk; rw [hbelow j (Nat.le_refl j), hdiff j]; simp only [↓reduceIte]
      exact R.le_antisymm (R.max_le hc (R.le_refl c)) (R.le_max_right 0 c)
    · rw [ih (by omega), hdiff j]; simp only [hjk, ↓reduceIte]
      exact R.le_antisymm (R.max_le (R.le_refl c) hc) (R.le_max_left c 0)

private theorem antipodal_distances (q : HilbertCube) (k : Nat) (r : R)
    (hrpos : (0 : R) < r) (hrw : q.coord k + r ≤ R.ofQ (weight k)) (hrq : r ≤ q.coord k) :
    let u := antipodalPlus q k r hrpos.1 hrw
    let v := antipodalMinus q k r hrpos.1 hrq
    u ≠ q ∧ v ≠ q ∧ u ≠ v ∧
    HilbertCube.d1 u q = r ∧ HilbertCube.d1 v q = r ∧ HilbertCube.d1 u v = (2 : R) * r ∧
    HilbertCube.d2 u q = r ∧ HilbertCube.d2 v q = r ∧ HilbertCube.d2 u v = (2 : R) * r ∧
    HilbertCube.dInf u q = r ∧ HilbertCube.dInf v q = r ∧ HilbertCube.dInf u v = (2 : R) * r := by
  let u := antipodalPlus q k r hrpos.1 hrw
  let v := antipodalMinus q k r hrpos.1 hrq
  have h2r : (2 : R) * r = r + r := by rw [two_eq_one_add_one, R.add_mul, R.one_mul]
  have h2r0 : (0 : R) ≤ (2 : R) * r := by rw [h2r]; have := R.add_le_add hrpos.1 hrpos.1; rwa [R.add_zero] at this
  have huq_c : ∀ n, u.coord n - q.coord n = if n = k then r else 0 := by
    intro n; dsimp [u, antipodalPlus]; split
    · rename_i heq; subst heq
      rw [R.sub_eq_add_neg]; calc q.coord n + r + -q.coord n = (q.coord n + -q.coord n) + r := by ac_rfl
        _ = r := by rw [R.add_neg_cancel, R.zero_add]
    · exact R.sub_self _
  have hvq_c : ∀ n, v.coord n - q.coord n = if n = k then -r else 0 := by
    intro n; dsimp [v, antipodalMinus]; split
    · rename_i heq; subst heq
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg]; calc q.coord n + -r + -q.coord n = (q.coord n + -q.coord n) + -r := by ac_rfl
        _ = -r := by rw [R.add_neg_cancel, R.zero_add]
    · exact R.sub_self _
  have huv_c : ∀ n, u.coord n - v.coord n = if n = k then (2 : R) * r else 0 := by
    intro n; dsimp [u, v, antipodalPlus, antipodalMinus]; split
    · rename_i heq; subst heq
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, h2r]
      calc q.coord n + r + (-q.coord n + r) = (q.coord n + -q.coord n) + (r + r) := by ac_rfl
        _ = r + r := by rw [R.add_neg_cancel, R.zero_add]
    · exact R.sub_self _
  have huq_abs : ∀ n, R.abs (u.coord n - q.coord n) = if n = k then r else 0 := by
    intro n; rw [huq_c n]; split
    · exact R.abs_of_nonneg hrpos.1
    · exact R.abs_of_nonneg (R.le_refl 0)
  have hvq_abs : ∀ n, R.abs (v.coord n - q.coord n) = if n = k then r else 0 := by
    intro n; rw [hvq_c n]; split
    · rw [R.abs_neg]; exact R.abs_of_nonneg hrpos.1
    · exact R.abs_of_nonneg (R.le_refl 0)
  have huv_abs : ∀ n, R.abs (u.coord n - v.coord n) = if n = k then (2 : R) * r else 0 := by
    intro n; rw [huv_c n]; split
    · exact R.abs_of_nonneg h2r0
    · exact R.abs_of_nonneg (R.le_refl 0)
  have huq_sq : ∀ n, (u.coord n - q.coord n) * (u.coord n - q.coord n) = if n = k then r * r else 0 := by
    intro n; rw [huq_c n]; split
    · rfl
    · exact R.zero_mul 0
  have hvq_sq : ∀ n, (v.coord n - q.coord n) * (v.coord n - q.coord n) = if n = k then r * r else 0 := by
    intro n; rw [hvq_c n]; split
    · rw [R.neg_mul, R.mul_neg, R.neg_neg]
    · exact R.zero_mul 0
  have huv_sq : ∀ n, (u.coord n - v.coord n) * (u.coord n - v.coord n) = if n = k then ((2 : R) * r) * ((2 : R) * r) else 0 := by
    intro n; rw [huv_c n]; split
    · rfl
    · exact R.zero_mul 0
  have hd1_uq : HilbertCube.d1 u q = r := d1_single_coord u q k r huq_abs
  have hd1_vq : HilbertCube.d1 v q = r := d1_single_coord v q k r hvq_abs
  have hd1_uv : HilbertCube.d1 u v = (2 : R) * r := d1_single_coord u v k ((2 : R) * r) huv_abs
  have hd2_uq : HilbertCube.d2 u q = r :=
    R.sqrt_eq_of_mul_self _ hrpos.1 (d2sq_single_coord u q k r huq_sq).symm
  have hd2_vq : HilbertCube.d2 v q = r :=
    R.sqrt_eq_of_mul_self _ hrpos.1 (d2sq_single_coord v q k r hvq_sq).symm
  have hd2_uv : HilbertCube.d2 u v = (2 : R) * r :=
    R.sqrt_eq_of_mul_self _ h2r0 (d2sq_single_coord u v k ((2 : R) * r) huv_sq).symm
  have hdInf_uq : HilbertCube.dInf u q = r := dInf_single_coord u q k r hrpos.1 huq_abs
  have hdInf_vq : HilbertCube.dInf v q = r := dInf_single_coord v q k r hrpos.1 hvq_abs
  have hdInf_uv : HilbertCube.dInf u v = (2 : R) * r := dInf_single_coord u v k ((2 : R) * r) h2r0 huv_abs
  have hne_uq : u ≠ q := fun h => hrpos.2 (by rw [← hd1_uq, h, HilbertCube.d1_self])
  have hne_vq : v ≠ q := fun h => hrpos.2 (by rw [← hd1_vq, h, HilbertCube.d1_self])
  have hne_uv : u ≠ v := fun h => by
    have h2pos : (0 : R) < (2 : R) * r := by rw [h2r]; exact R.add_lt_add hrpos hrpos
    exact h2pos.2 (by rw [← hd1_uv, h, HilbertCube.d1_self])
  exact ⟨hne_uq, hne_vq, hne_uv, hd1_uq, hd1_vq, hd1_uv, hd2_uq, hd2_vq, hd2_uv, hdInf_uq, hdInf_vq, hdInf_uv⟩

/-! #### Corner Preservation and Main Disproofs for `d1`, `d2`, `dInf` -/

-- 1. ℓ₂ Corner Diameter Inequality and Preservation
theorem corner_d2sq_le {p : HilbertCube} (hp : HilbertCube.IsCorner p) (x y : HilbertCube) :
    HilbertCube.d2sq x y ≤ HilbertCube.d2sq x p + HilbertCube.d2sq y p := by
  apply R.lim_add_le; intro n
  induction n with
  | zero => dsimp [HilbertCube.d2sqPartial]; rw [R.add_zero]; exact R.le_refl 0
  | succ k ih =>
    dsimp [HilbertCube.d2sqPartial]
    have hcoord : (x.coord k - y.coord k) * (x.coord k - y.coord k) ≤
                  (x.coord k - p.coord k) * (x.coord k - p.coord k) +
                  (y.coord k - p.coord k) * (y.coord k - p.coord k) := by
      let a := x.coord k - p.coord k
      let b := y.coord k - p.coord k
      have hab_eq : x.coord k - y.coord k = a - b := by
        dsimp [a, b]; simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
        calc x.coord k + -y.coord k = (x.coord k + -y.coord k) + 0 := (R.add_zero _).symm
          _ = (x.coord k + -y.coord k) + (p.coord k + -p.coord k) := by rw [R.add_neg_cancel]
          _ = x.coord k + -p.coord k + (-y.coord k + p.coord k) := by ac_rfl
      have hab_nn : (0 : R) ≤ a * b := by
        rcases hp k with hz | hw
        · have ha : (0 : R) ≤ a := by dsimp [a]; rw [hz, R.sub_eq_add_neg, R.neg_zero, R.add_zero]; exact x.nonneg k
          have hb : (0 : R) ≤ b := by dsimp [b]; rw [hz, R.sub_eq_add_neg, R.neg_zero, R.add_zero]; exact y.nonneg k
          exact R.mul_nonneg ha hb
        · have ha : (0 : R) ≤ -a := by
            dsimp [a]; rw [hw, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
            have h1 := R.add_le_add_right (x.le_bound k) (-x.coord k)
            rwa [R.add_neg_cancel] at h1
          have hb : (0 : R) ≤ -b := by
            dsimp [b]; rw [hw, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
            have h1 := R.add_le_add_right (y.le_bound k) (-y.coord k)
            rwa [R.add_neg_cancel] at h1
          have hmul : (-a) * (-b) = a * b := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
          rw [← hmul]; exact R.mul_nonneg ha hb
      have hexp : (a - b) * (a - b) + (a * b + a * b) = a * a + b * b := by
        simp only [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.neg_add, R.neg_neg]
        calc a * a + -(b * a) + (-(a * b) + b * b) + (a * b + a * b)
            = a * a + b * b + ((a * b + -(a * b)) + (a * b + -(a * b))) := by rw [R.mul_comm b a]; ac_rfl
          _ = a * a + b * b := by rw [R.add_neg_cancel, R.add_zero, R.add_zero]
      rw [hab_eq, ← hexp]
      have h2ab : (0 : R) ≤ a * b + a * b := by have := R.add_le_add hab_nn hab_nn; rwa [R.add_zero] at this
      have := R.add_le_add (R.le_refl ((a - b) * (a - b))) h2ab
      rwa [R.add_zero] at this
    calc HilbertCube.d2sqPartial x y k + (x.coord k - y.coord k) * (x.coord k - y.coord k)
        ≤ (HilbertCube.d2sqPartial x p k + HilbertCube.d2sqPartial y p k) +
          ((x.coord k - p.coord k) * (x.coord k - p.coord k) + (y.coord k - p.coord k) * (y.coord k - p.coord k)) :=
          R.add_le_add ih hcoord
      _ = (HilbertCube.d2sqPartial x p k + (x.coord k - p.coord k) * (x.coord k - p.coord k)) +
          (HilbertCube.d2sqPartial y p k + (y.coord k - p.coord k) * (y.coord k - p.coord k)) := by ac_rfl

theorem corner_preserved_l2 {ε : R} (hε1 : ε < (1 : R))
    (hε_crit : ((1 : R) + ε) * ((1 : R) + ε) < (2 : R) * (((1 : R) - ε) * ((1 : R) - ε)))
    {h : HilbertCube → HilbertCube} (hh : IsAlmostIsometry HilbertCube.d2 ε h)
    {p : HilbertCube} (hp : HilbertCube.IsCorner p) :
    HilbertCube.IsCorner (h p) := by
  apply Classical.byContradiction; intro hnot
  obtain ⟨k, hk0, hkw⟩ := noncorner_exists_interior_coord hnot
  let q := h p
  let r := R.min (q.coord k) (R.ofQ (weight k) - q.coord k)
  have hrem_pos : (0 : R) < R.ofQ (weight k) - q.coord k := by
    constructor
    · have := R.add_le_add_right hkw.1 (-q.coord k); rwa [R.add_neg_cancel] at this
    · intro h0; apply hkw.2
      have := congrArg (fun t => t + q.coord k) h0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      exact this
  have hrpos : (0 : R) < r := by
    unfold r R.min; split
    · exact hk0
    · exact hrem_pos
  have hrq : r ≤ q.coord k := R.min_le_left _ _
  have hrw : q.coord k + r ≤ R.ofQ (weight k) := by
    have h1 := R.add_le_add_right (R.min_le_right (q.coord k) (R.ofQ (weight k) - q.coord k)) (q.coord k)
    rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at h1
  obtain ⟨hne_uq, hne_vq, hne_uv, _, _, _, hd2_uq, hd2_vq, hd2_uv, _, _, _⟩ :=
    antipodal_distances q k r hrpos hrw hrq
  obtain ⟨x, hx⟩ := hh.1.2 (antipodalPlus q k r hrpos.1 hrw)
  obtain ⟨y, hy⟩ := hh.1.2 (antipodalMinus q k r hrpos.1 hrq)
  have hxp : x ≠ p := fun heq => hne_uq (by rw [← hx, heq])
  have hyp : y ≠ p := fun heq => hne_vq (by rw [← hy, heq])
  have hxy : x ≠ y := fun heq => hne_uv (by rw [← hx, ← hy, heq])
  have h1me_pos : (0 : R) < (1 : R) - ε := by
    constructor
    · have := R.add_le_add_right hε1.1 (-ε); rwa [R.add_neg_cancel] at this
    · intro h0; apply hε1.2
      have := congrArg (fun t => t + ε) h0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      exact this
  have h1pe_nn : (0 : R) ≤ (1 : R) + ε := by
    rcases R.le_total 0 ε with hε0 | hε0
    · have := R.add_le_add (R.le_refl (1 : R)) hε0; rw [R.add_zero] at this
      exact R.le_trans (R.ofQ_le_iff.mpr (Q.ofNat_nonneg 1)) this
    · -- Even without ε ≥ 0, (1+ε)^2 < 2(1-ε)^2 is given; wait: if 1+ε < 0 then d2(h x, h y) < (1+ε)*d2(x, y) ≤ 0 impossible!
      have hd_pos : (0 : R) < HilbertCube.d2 x y :=
        ⟨HilbertCube.d2_nonneg x y, fun h0 => hxy (HilbertCube.d2_eq_zero_iff.mp h0.symm)⟩
      have hlt := (hh.2 x y hxy).2
      rw [hx, hy, hd2_uv] at hlt
      have h2r_pos : (0 : R) < (2 : R) * r := R.mul_pos (R.ofQ_lt_iff.mpr ⟨Q.ofNat_nonneg 2, fun h0 => by
        have := Q.exact h0; unfold PreQ.eqv PreQ.ofNat at this; dsimp at this; omega⟩) hrpos
      have hprod_pos : (0 : R) < ((1 : R) + ε) * HilbertCube.d2 x y := R.lt_trans h2r_pos hlt
      have := R.lt_of_mul_lt_mul_right (by rwa [R.zero_mul] : (0 : R) * HilbertCube.d2 x y < ((1 : R) + ε) * HilbertCube.d2 x y) hd_pos
      exact this.1
  have hbx : ((1 : R) - ε) * HilbertCube.d2 x p ≤ r := by
    have hlt := (hh.2 x p hxp).1; rw [hx, hd2_uq] at hlt; exact hlt.1
  have hby : ((1 : R) - ε) * HilbertCube.d2 y p ≤ r := by
    have hlt := (hh.2 y p hyp).1; rw [hy, hd2_vq] at hlt; exact hlt.1
  have hbuv : (2 : R) * r ≤ ((1 : R) + ε) * HilbertCube.d2 x y := by
    have hlt := (hh.2 x y hxy).2; rw [hx, hy, hd2_uv] at hlt; exact hlt.1
  have hbx_sq : ((1 : R) - ε) * ((1 : R) - ε) * HilbertCube.d2sq x p ≤ r * r := by
    have h1 : (((1 : R) - ε) * HilbertCube.d2 x p) * (((1 : R) - ε) * HilbertCube.d2 x p) ≤ r * r :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hbx (R.mul_nonneg h1me_pos.1 (HilbertCube.d2_nonneg x p)))
                 (R.mul_le_mul_of_nonneg_left hbx hrpos.1)
    have heq : (((1 : R) - ε) * HilbertCube.d2 x p) * (((1 : R) - ε) * HilbertCube.d2 x p) =
               ((1 : R) - ε) * ((1 : R) - ε) * HilbertCube.d2sq x p := by
      rw [← HilbertCube.d2_mul_self x p]; ac_rfl
    rwa [heq] at h1
  have hby_sq : ((1 : R) - ε) * ((1 : R) - ε) * HilbertCube.d2sq y p ≤ r * r := by
    have h1 : (((1 : R) - ε) * HilbertCube.d2 y p) * (((1 : R) - ε) * HilbertCube.d2 y p) ≤ r * r :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hby (R.mul_nonneg h1me_pos.1 (HilbertCube.d2_nonneg y p)))
                 (R.mul_le_mul_of_nonneg_left hby hrpos.1)
    have heq : (((1 : R) - ε) * HilbertCube.d2 y p) * (((1 : R) - ε) * HilbertCube.d2 y p) =
               ((1 : R) - ε) * ((1 : R) - ε) * HilbertCube.d2sq y p := by
      rw [← HilbertCube.d2_mul_self y p]; ac_rfl
    rwa [heq] at h1
  have hbuv_sq : ((2 : R) * r) * ((2 : R) * r) ≤ ((1 : R) + ε) * ((1 : R) + ε) * HilbertCube.d2sq x y := by
    have h2r_nn : (0 : R) ≤ (2 : R) * r := R.mul_nonneg (R.ofQ_le_iff.mpr (Q.ofNat_nonneg 2)) hrpos.1
    have h1 : ((2 : R) * r) * ((2 : R) * r) ≤ (((1 : R) + ε) * HilbertCube.d2 x y) * (((1 : R) + ε) * HilbertCube.d2 x y) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hbuv h2r_nn)
                 (R.mul_le_mul_of_nonneg_left hbuv (R.mul_nonneg h1pe_nn (HilbertCube.d2_nonneg x y)))
    have heq : (((1 : R) + ε) * HilbertCube.d2 x y) * (((1 : R) + ε) * HilbertCube.d2 x y) =
               ((1 : R) + ε) * ((1 : R) + ε) * HilbertCube.d2sq x y := by
      rw [← HilbertCube.d2_mul_self x y]; ac_rfl
    rwa [heq] at h1
  have h1me_sq_pos : (0 : R) < ((1 : R) - ε) * ((1 : R) - ε) := R.mul_pos h1me_pos h1me_pos
  have h1pe_sq_nn : (0 : R) ≤ ((1 : R) + ε) * ((1 : R) + ε) := R.mul_nonneg h1pe_nn h1pe_nn
  have hchain : ((2 : R) * (((1 : R) - ε) * ((1 : R) - ε))) * ((2 : R) * (r * r)) ≤
                (((1 : R) + ε) * ((1 : R) + ε)) * ((2 : R) * (r * r)) := by
    have h2rr : (2 : R) * (r * r) = r * r + r * r := by rw [two_eq_one_add_one, R.add_mul, R.one_mul]
    have hLHS : ((2 : R) * (((1 : R) - ε) * ((1 : R) - ε))) * ((2 : R) * (r * r)) =
                (((1 : R) - ε) * ((1 : R) - ε)) * (((2 : R) * r) * ((2 : R) * r)) := by ac_rfl
    rw [hLHS]
    calc (((1 : R) - ε) * ((1 : R) - ε)) * (((2 : R) * r) * ((2 : R) * r))
        ≤ (((1 : R) - ε) * ((1 : R) - ε)) * ((((1 : R) + ε) * ((1 : R) + ε)) * HilbertCube.d2sq x y) :=
          R.mul_le_mul_of_nonneg_left hbuv_sq h1me_sq_pos.1
      _ ≤ (((1 : R) - ε) * ((1 : R) - ε)) * ((((1 : R) + ε) * ((1 : R) + ε)) * (HilbertCube.d2sq x p + HilbertCube.d2sq y p)) :=
          R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left (corner_d2sq_le hp x y) h1pe_sq_nn) h1me_sq_pos.1
      _ = (((1 : R) + ε) * ((1 : R) + ε)) *
          ((((1 : R) - ε) * ((1 : R) - ε) * HilbertCube.d2sq x p) +
           (((1 : R) - ε) * ((1 : R) - ε) * HilbertCube.d2sq y p)) := by
          have hdist : ∀ A B u v : R, A * (B * (u + v)) = B * (A * u + A * v) := by
            intro A B u v; rw [R.mul_add, R.mul_add, R.mul_add]; congr 1 <;> ac_rfl
          exact hdist _ _ _ _
      _ ≤ (((1 : R) + ε) * ((1 : R) + ε)) * (r * r + r * r) :=
          R.mul_le_mul_of_nonneg_left (R.add_le_add hbx_sq hby_sq) h1pe_sq_nn
      _ = (((1 : R) + ε) * ((1 : R) + ε)) * ((2 : R) * (r * r)) := by rw [← h2rr]
  have h2rr_pos : (0 : R) < (2 : R) * (r * r) :=
    R.mul_pos (R.ofQ_lt_iff.mpr ⟨Q.ofNat_nonneg 2, fun h0 => by
      have := Q.exact h0; unfold PreQ.eqv PreQ.ofNat at this; dsimp at this; omega⟩) (R.mul_pos hrpos hrpos)
  exact R.not_le_of_lt hε_crit (R.le_of_mul_le_mul_right hchain h2rr_pos)

-- 2. ℓ_∞ Corner Diameter Inequality and Preservation
theorem corner_dInf_le {p : HilbertCube} (hp : HilbertCube.IsCorner p) (x y : HilbertCube) :
    HilbertCube.dInf x y ≤ R.max (HilbertCube.dInf x p) (HilbertCube.dInf y p) := by
  apply R.lim_le_of_forall; intro n
  have hpart : HilbertCube.dInfPartial x y n ≤ R.max (HilbertCube.dInfPartial x p n) (HilbertCube.dInfPartial y p n) := by
    induction n with
    | zero => dsimp [HilbertCube.dInfPartial]; exact R.le_max_left 0 0
    | succ k ih =>
      dsimp [HilbertCube.dInfPartial]
      apply R.max_le
      · exact R.le_trans ih (R.max_le (R.le_trans (R.le_max_left _ _) (R.le_max_left _ _))
                                      (R.le_trans (R.le_max_left _ _) (R.le_max_right _ _)))
      · have hcoord : R.abs (x.coord k - y.coord k) ≤
                      R.max (R.abs (x.coord k - p.coord k)) (R.abs (y.coord k - p.coord k)) := by
          rw [R.abs_le_iff]
          rcases hp k with hz | hw
          · have hxp : R.abs (x.coord k - p.coord k) = x.coord k := by
              rw [hz, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_of_nonneg (x.nonneg k)]
            have hyp : R.abs (y.coord k - p.coord k) = y.coord k := by
              rw [hz, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.abs_of_nonneg (y.nonneg k)]
            rw [hxp, hyp]
            constructor
            · have h1 := R.add_le_add (x.nonneg k) (R.neg_le_neg (R.le_max_right (x.coord k) (y.coord k)))
              rwa [R.zero_add] at h1
            · have h1 := R.add_le_add (R.le_max_left (x.coord k) (y.coord k)) (R.neg_le_neg (y.nonneg k))
              rwa [R.neg_zero, R.add_zero] at h1
          · have hxp : R.abs (x.coord k - p.coord k) = R.ofQ (weight k) - x.coord k := by
              rw [hw, R.abs_sub_comm]
              have hnn : (0 : R) ≤ R.ofQ (weight k) - x.coord k := by
                have := R.add_le_add_right (x.le_bound k) (-x.coord k); rwa [R.add_neg_cancel] at this
              exact R.abs_of_nonneg hnn
            have hyp : R.abs (y.coord k - p.coord k) = R.ofQ (weight k) - y.coord k := by
              rw [hw, R.abs_sub_comm]
              have hnn : (0 : R) ≤ R.ofQ (weight k) - y.coord k := by
                have := R.add_le_add_right (y.le_bound k) (-y.coord k); rwa [R.add_neg_cancel] at this
              exact R.abs_of_nonneg hnn
            rw [hxp, hyp]
            have hxy_rw : x.coord k - y.coord k = (R.ofQ (weight k) - y.coord k) - (R.ofQ (weight k) - x.coord k) := by
              simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
              calc x.coord k + -y.coord k = (x.coord k + -y.coord k) + 0 := (R.add_zero _).symm
                _ = (x.coord k + -y.coord k) + (R.ofQ (weight k) + -R.ofQ (weight k)) := by rw [R.add_neg_cancel]
                _ = R.ofQ (weight k) + -y.coord k + (-R.ofQ (weight k) + x.coord k) := by ac_rfl
            have hnn_x : (0 : R) ≤ R.ofQ (weight k) - x.coord k := by
              have := R.add_le_add_right (x.le_bound k) (-x.coord k); rwa [R.add_neg_cancel] at this
            have hnn_y : (0 : R) ≤ R.ofQ (weight k) - y.coord k := by
              have := R.add_le_add_right (y.le_bound k) (-y.coord k); rwa [R.add_neg_cancel] at this
            rw [hxy_rw]
            constructor
            · have h1 := R.add_le_add hnn_y (R.neg_le_neg (R.le_max_left (R.ofQ (weight k) - x.coord k) (R.ofQ (weight k) - y.coord k)))
              rwa [R.zero_add] at h1
            · have h1 := R.add_le_add (R.le_max_right (R.ofQ (weight k) - x.coord k) (R.ofQ (weight k) - y.coord k)) (R.neg_le_neg hnn_x)
              rwa [R.neg_zero, R.add_zero] at h1
        exact R.le_trans hcoord (R.max_le (R.le_trans (R.le_max_right _ _) (R.le_max_left _ _))
                                          (R.le_trans (R.le_max_right _ _) (R.le_max_right _ _)))
  have hx_lim := R.le_lim_of_mono (HilbertCube.dInfPartial_cauchy x p) (fun _ _ h => HilbertCube.dInfPartial_mono x p h) n
  have hy_lim := R.le_lim_of_mono (HilbertCube.dInfPartial_cauchy y p) (fun _ _ h => HilbertCube.dInfPartial_mono y p h) n
  exact R.le_trans hpart (R.max_le (R.le_trans hx_lim (R.le_max_left _ _)) (R.le_trans hy_lim (R.le_max_right _ _)))

theorem corner_preserved_lInf {ε : R} (hε1 : ε < (1 : R))
    (hε_crit : (1 : R) + ε < (2 : R) * ((1 : R) - ε))
    {h : HilbertCube → HilbertCube} (hh : IsAlmostIsometry HilbertCube.dInf ε h)
    {p : HilbertCube} (hp : HilbertCube.IsCorner p) :
    HilbertCube.IsCorner (h p) := by
  apply Classical.byContradiction; intro hnot
  obtain ⟨k, hk0, hkw⟩ := noncorner_exists_interior_coord hnot
  let q := h p
  let r := R.min (q.coord k) (R.ofQ (weight k) - q.coord k)
  have hrem_pos : (0 : R) < R.ofQ (weight k) - q.coord k := by
    constructor
    · have := R.add_le_add_right hkw.1 (-q.coord k); rwa [R.add_neg_cancel] at this
    · intro h0; apply hkw.2
      have := congrArg (fun t => t + q.coord k) h0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      exact this
  have hrpos : (0 : R) < r := by unfold r R.min; split; exact hk0; exact hrem_pos
  have hrq : r ≤ q.coord k := R.min_le_left _ _
  have hrw : q.coord k + r ≤ R.ofQ (weight k) := by
    have h1 := R.add_le_add_right (R.min_le_right (q.coord k) (R.ofQ (weight k) - q.coord k)) (q.coord k)
    rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at h1
  obtain ⟨hne_uq, hne_vq, hne_uv, _, _, _, _, _, _, hd_uq, hd_vq, hd_uv⟩ :=
    antipodal_distances q k r hrpos hrw hrq
  obtain ⟨x, hx⟩ := hh.1.2 (antipodalPlus q k r hrpos.1 hrw)
  obtain ⟨y, hy⟩ := hh.1.2 (antipodalMinus q k r hrpos.1 hrq)
  have hxp : x ≠ p := fun heq => hne_uq (by rw [← hx, heq])
  have hyp : y ≠ p := fun heq => hne_vq (by rw [← hy, heq])
  have hxy : x ≠ y := fun heq => hne_uv (by rw [← hx, ← hy, heq])
  have h1me_pos : (0 : R) < (1 : R) - ε := by
    constructor
    · have := R.add_le_add_right hε1.1 (-ε); rwa [R.add_neg_cancel] at this
    · intro h0; apply hε1.2
      have := congrArg (fun t => t + ε) h0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      exact this
  have h1pe_nn : (0 : R) ≤ (1 : R) + ε := by
    have hd_pos : (0 : R) < HilbertCube.dInf x y :=
      ⟨HilbertCube.dInf_nonneg x y, fun h0 => hxy (HilbertCube.dInf_eq_zero_iff.mp h0.symm)⟩
    have hlt := (hh.2 x y hxy).2; rw [hx, hy, hd_uv] at hlt
    have h2r_pos : (0 : R) < (2 : R) * r := R.mul_pos (R.ofQ_lt_iff.mpr ⟨Q.ofNat_nonneg 2, fun h0 => by
      have := Q.exact h0; unfold PreQ.eqv PreQ.ofNat at this; dsimp at this; omega⟩) hrpos
    have hprod_pos : (0 : R) < ((1 : R) + ε) * HilbertCube.dInf x y := R.lt_trans h2r_pos hlt
    exact (R.lt_of_mul_lt_mul_right (by rwa [R.zero_mul] : (0 : R) * HilbertCube.dInf x y < _) hd_pos).1
  have hbx : ((1 : R) - ε) * HilbertCube.dInf x p ≤ r := by
    have hlt := (hh.2 x p hxp).1; rw [hx, hd_uq] at hlt; exact hlt.1
  have hby : ((1 : R) - ε) * HilbertCube.dInf y p ≤ r := by
    have hlt := (hh.2 y p hyp).1; rw [hy, hd_vq] at hlt; exact hlt.1
  have hbuv : (2 : R) * r ≤ ((1 : R) + ε) * HilbertCube.dInf x y := by
    have hlt := (hh.2 x y hxy).2; rw [hx, hy, hd_uv] at hlt; exact hlt.1
  have hmax_le : ((1 : R) - ε) * R.max (HilbertCube.dInf x p) (HilbertCube.dInf y p) ≤ r := by
    unfold R.max; split
    · exact hby
    · exact hbx
  have hchain : ((2 : R) * ((1 : R) - ε)) * r ≤ ((1 : R) + ε) * r := by
    have hLHS : ((2 : R) * ((1 : R) - ε)) * r = ((1 : R) - ε) * ((2 : R) * r) := by ac_rfl
    rw [hLHS]
    calc ((1 : R) - ε) * ((2 : R) * r)
        ≤ ((1 : R) - ε) * (((1 : R) + ε) * HilbertCube.dInf x y) := R.mul_le_mul_of_nonneg_left hbuv h1me_pos.1
      _ ≤ ((1 : R) - ε) * (((1 : R) + ε) * R.max (HilbertCube.dInf x p) (HilbertCube.dInf y p)) :=
          R.mul_le_mul_of_nonneg_left (R.mul_le_mul_of_nonneg_left (corner_dInf_le hp x y) h1pe_nn) h1me_pos.1
      _ = ((1 : R) + ε) * (((1 : R) - ε) * R.max (HilbertCube.dInf x p) (HilbertCube.dInf y p)) := by ac_rfl
      _ ≤ ((1 : R) + ε) * r := R.mul_le_mul_of_nonneg_left hmax_le h1pe_nn
  exact R.not_le_of_lt hε_crit (R.le_of_mul_le_mul_right hchain hrpos)

-- 3. ℓ₁ Fourth-Point Corner Join, Non-corner Betweenness, and Preservation
open Classical in
noncomputable def cornerJoin (p x y : HilbertCube) : HilbertCube where
  coord := fun n => if p.coord n = (0 : R) then R.max (x.coord n) (y.coord n) else R.min (x.coord n) (y.coord n)
  nonneg := fun n => by
    split
    · exact R.le_trans (x.nonneg n) (R.le_max_left _ _)
    · exact R.le_min (x.nonneg n) (y.nonneg n)
  le_bound := fun n => by
    split
    · exact R.max_le (x.le_bound n) (y.le_bound n)
    · exact R.le_trans (R.min_le_left _ _) (x.le_bound n)

theorem cornerJoin_between {p : HilbertCube} (x y : HilbertCube) :
    HilbertCube.d1 (cornerJoin p x y) x + HilbertCube.d1 (cornerJoin p x y) y ≤ HilbertCube.d1 x y := by
  apply R.lim_le_add; intro n
  induction n with
  | zero => dsimp [HilbertCube.d1Partial]; rw [R.add_zero]; exact R.le_refl 0
  | succ k ih =>
    dsimp [HilbertCube.d1Partial]
    have hcoord : R.abs ((cornerJoin p x y).coord k - x.coord k) +
                  R.abs ((cornerJoin p x y).coord k - y.coord k) ≤ R.abs (x.coord k - y.coord k) := by
      dsimp [cornerJoin]
      split
      · have h1 : (0 : R) ≤ R.max (x.coord k) (y.coord k) - x.coord k := by
          have := R.add_le_add_right (R.le_max_left (x.coord k) (y.coord k)) (-x.coord k); rwa [R.add_neg_cancel] at this
        have h2 : (0 : R) ≤ R.max (x.coord k) (y.coord k) - y.coord k := by
          have := R.add_le_add_right (R.le_max_right (x.coord k) (y.coord k)) (-y.coord k); rwa [R.add_neg_cancel] at this
        rw [R.abs_of_nonneg h1, R.abs_of_nonneg h2]
        have h2m := R.two_mul_max (x.coord k) (y.coord k)
        have h2eq : (2 : R) * R.max (x.coord k) (y.coord k) = R.max (x.coord k) (y.coord k) + R.max (x.coord k) (y.coord k) := by
          rw [two_eq_one_add_one, R.add_mul, R.one_mul]
        have heq : (R.max (x.coord k) (y.coord k) - x.coord k) + (R.max (x.coord k) (y.coord k) - y.coord k) =
                   R.abs (x.coord k - y.coord k) := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg]
          calc R.max (x.coord k) (y.coord k) + -x.coord k + (R.max (x.coord k) (y.coord k) + -y.coord k)
              = (R.max (x.coord k) (y.coord k) + R.max (x.coord k) (y.coord k)) + (-x.coord k + -y.coord k) := by ac_rfl
            _ = (x.coord k + y.coord k + R.abs (x.coord k - y.coord k)) + (-x.coord k + -y.coord k) := by rw [← h2eq, h2m]
            _ = (x.coord k + -x.coord k) + (y.coord k + -y.coord k) + R.abs (x.coord k - y.coord k) := by ac_rfl
            _ = R.abs (x.coord k - y.coord k) := by rw [R.add_neg_cancel, R.add_neg_cancel, R.zero_add, R.zero_add]
        rw [heq]; exact R.le_refl _
      · rw [R.abs_sub_comm _ (x.coord k), R.abs_sub_comm _ (y.coord k)]
        have h1 : (0 : R) ≤ x.coord k - R.min (x.coord k) (y.coord k) := by
          have := R.add_le_add_right (R.min_le_left (x.coord k) (y.coord k)) (-R.min (x.coord k) (y.coord k)); rwa [R.add_neg_cancel] at this
        have h2 : (0 : R) ≤ y.coord k - R.min (x.coord k) (y.coord k) := by
          have := R.add_le_add_right (R.min_le_right (x.coord k) (y.coord k)) (-R.min (x.coord k) (y.coord k)); rwa [R.add_neg_cancel] at this
        rw [R.abs_of_nonneg h1, R.abs_of_nonneg h2]
        have heq : (x.coord k - R.min (x.coord k) (y.coord k)) + (y.coord k - R.min (x.coord k) (y.coord k)) =
                   R.abs (x.coord k - y.coord k) := by
          unfold R.min; split
          · rename_i hxy
            have hle : x.coord k - y.coord k ≤ 0 := by have := R.add_le_add_right hxy (-y.coord k); rwa [R.add_neg_cancel] at this
            rw [R.abs_of_nonpos hle, R.sub_self, R.zero_add, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
          · rename_i hnot
            have hyx : y.coord k ≤ x.coord k := (R.le_total _ _).resolve_left hnot
            have hge : (0 : R) ≤ x.coord k - y.coord k := by have := R.add_le_add_right hyx (-y.coord k); rwa [R.add_neg_cancel] at this
            rw [R.abs_of_nonneg hge, R.sub_self, R.add_zero]
        rw [heq]; exact R.le_refl _
    calc (HilbertCube.d1Partial (cornerJoin p x y) x k + R.abs ((cornerJoin p x y).coord k - x.coord k)) +
         (HilbertCube.d1Partial (cornerJoin p x y) y k + R.abs ((cornerJoin p x y).coord k - y.coord k))
        = (HilbertCube.d1Partial (cornerJoin p x y) x k + HilbertCube.d1Partial (cornerJoin p x y) y k) +
          (R.abs ((cornerJoin p x y).coord k - x.coord k) + R.abs ((cornerJoin p x y).coord k - y.coord k)) := by ac_rfl
      _ ≤ HilbertCube.d1Partial x y k + R.abs (x.coord k - y.coord k) := R.add_le_add ih hcoord

theorem cornerJoin_dist_corner {p : HilbertCube} (hp : HilbertCube.IsCorner p) (x y : HilbertCube) :
    HilbertCube.d1 x p + HilbertCube.d1 y p + HilbertCube.d1 x y ≤
    (2 : R) * HilbertCube.d1 (cornerJoin p x y) p := by
  have h2eq : (2 : R) * HilbertCube.d1 (cornerJoin p x y) p =
              HilbertCube.d1 (cornerJoin p x y) p + HilbertCube.d1 (cornerJoin p x y) p := by
    rw [two_eq_one_add_one, R.add_mul, R.one_mul]
  rw [h2eq]
  -- Use lim_le_add twice via an intermediate sequence or directly via le_of_forall_add_inv_pow2
  apply R.le_of_forall_add_inv_pow2; intro k
  -- Coordinatewise exact identity: |x_n - p_n| + |y_n - p_n| + |x_n - y_n| = 2 |w_n - p_n|
  have hpart : ∀ m : Nat,
      HilbertCube.d1Partial x p m + HilbertCube.d1Partial y p m + HilbertCube.d1Partial x y m =
      HilbertCube.d1Partial (cornerJoin p x y) p m + HilbertCube.d1Partial (cornerJoin p x y) p m := by
    intro m
    induction m with
    | zero => dsimp [HilbertCube.d1Partial]; rw [R.add_zero, R.add_zero]
    | succ j ih =>
      dsimp [HilbertCube.d1Partial]
      have hcoord : R.abs (x.coord j - p.coord j) + R.abs (y.coord j - p.coord j) + R.abs (x.coord j - y.coord j) =
                    R.abs ((cornerJoin p x y).coord j - p.coord j) + R.abs ((cornerJoin p x y).coord j - p.coord j) := by
        dsimp [cornerJoin]
        have h2m := R.two_mul_max (x.coord j) (y.coord j)
        have h2t : ∀ t : R, (2 : R) * t = t + t := fun t => by rw [two_eq_one_add_one, R.add_mul, R.one_mul]
        rcases hp j with hz | hw
        · simp only [hz, ↓reduceIte]
          simp only [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
          rw [R.abs_of_nonneg (x.nonneg j), R.abs_of_nonneg (y.nonneg j),
              R.abs_of_nonneg (R.le_trans (x.nonneg j) (R.le_max_left _ _)), ← h2t, h2m]
          rfl
        · by_cases hz0 : p.coord j = 0
          · simp only [hz0, ↓reduceIte]
            simp only [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
            rw [R.abs_of_nonneg (x.nonneg j), R.abs_of_nonneg (y.nonneg j),
                R.abs_of_nonneg (R.le_trans (x.nonneg j) (R.le_max_left _ _)), ← h2t, h2m]
            rfl
          · rw [ite_eq_right (fun h => False.elim (hz0 h)), hw]
            rw [R.abs_sub_comm _ (R.ofQ (weight j)), R.abs_sub_comm (y.coord j) _, R.abs_sub_comm (R.min _ _) _]
            have hnx : (0 : R) ≤ R.ofQ (weight j) - x.coord j := by
              have := R.add_le_add_right (x.le_bound j) (-x.coord j); rwa [R.add_neg_cancel] at this
            have hny : (0 : R) ≤ R.ofQ (weight j) - y.coord j := by
              have := R.add_le_add_right (y.le_bound j) (-y.coord j); rwa [R.add_neg_cancel] at this
            have hnm : (0 : R) ≤ R.ofQ (weight j) - R.min (x.coord j) (y.coord j) := by
              have hml : R.min (x.coord j) (y.coord j) ≤ R.ofQ (weight j) :=
                R.le_trans (R.min_le_left (x.coord j) (y.coord j)) (x.le_bound j)
              have := R.add_le_add_right hml (-R.min (x.coord j) (y.coord j))
              rwa [R.add_neg_cancel] at this
            rw [R.abs_of_nonneg hnx, R.abs_of_nonneg hny, R.abs_of_nonneg hnm]
            unfold R.min; split
            · rename_i hxy
              have hle : x.coord j - y.coord j ≤ 0 := by have := R.add_le_add_right hxy (-y.coord j); rwa [R.add_neg_cancel] at this
              rw [R.abs_of_nonpos hle]
              simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
              calc R.ofQ (weight j) + -x.coord j + (R.ofQ (weight j) + -y.coord j) + (-x.coord j + y.coord j)
                  = R.ofQ (weight j) + -x.coord j + (R.ofQ (weight j) + -x.coord j) + (y.coord j + -y.coord j) := by ac_rfl
                _ = R.ofQ (weight j) + -x.coord j + (R.ofQ (weight j) + -x.coord j) := by rw [R.add_neg_cancel, R.add_zero]
            · rename_i hnot
              have hyx : y.coord j ≤ x.coord j := (R.le_total _ _).resolve_left hnot
              have hge : (0 : R) ≤ x.coord j - y.coord j := by have := R.add_le_add_right hyx (-y.coord j); rwa [R.add_neg_cancel] at this
              rw [R.abs_of_nonneg hge]
              simp only [R.sub_eq_add_neg]
              calc R.ofQ (weight j) + -x.coord j + (R.ofQ (weight j) + -y.coord j) + (x.coord j + -y.coord j)
                  = R.ofQ (weight j) + -y.coord j + (R.ofQ (weight j) + -y.coord j) + (x.coord j + -x.coord j) := by ac_rfl
                _ = R.ofQ (weight j) + -y.coord j + (R.ofQ (weight j) + -y.coord j) := by rw [R.add_neg_cancel, R.add_zero]
      calc (HilbertCube.d1Partial x p j + R.abs (x.coord j - p.coord j)) +
           (HilbertCube.d1Partial y p j + R.abs (y.coord j - p.coord j)) +
           (HilbertCube.d1Partial x y j + R.abs (x.coord j - y.coord j))
          = (HilbertCube.d1Partial x p j + HilbertCube.d1Partial y p j + HilbertCube.d1Partial x y j) +
            (R.abs (x.coord j - p.coord j) + R.abs (y.coord j - p.coord j) + R.abs (x.coord j - y.coord j)) := by ac_rfl
        _ = (HilbertCube.d1Partial (cornerJoin p x y) p j + HilbertCube.d1Partial (cornerJoin p x y) p j) +
            (R.abs ((cornerJoin p x y).coord j - p.coord j) + R.abs ((cornerJoin p x y).coord j - p.coord j)) := by rw [ih, hcoord]
        _ = (HilbertCube.d1Partial (cornerJoin p x y) p j + R.abs ((cornerJoin p x y).coord j - p.coord j)) +
            (HilbertCube.d1Partial (cornerJoin p x y) p j + R.abs ((cornerJoin p x y).coord j - p.coord j)) := by ac_rfl
  let m := k + 2
  have h1 : HilbertCube.d1 x p ≤ HilbertCube.d1Partial x p m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    have := R.add_le_add_right (R.abs_le_iff.mp (R.lim_approx _ (HilbertCube.d1Partial_cauchy x p) m)).2 (HilbertCube.d1Partial x p m)
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at this; exact this
  have h2 : HilbertCube.d1 y p ≤ HilbertCube.d1Partial y p m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    have := R.add_le_add_right (R.abs_le_iff.mp (R.lim_approx _ (HilbertCube.d1Partial_cauchy y p) m)).2 (HilbertCube.d1Partial y p m)
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at this; exact this
  have h3 : HilbertCube.d1 x y ≤ HilbertCube.d1Partial x y m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    have := R.add_le_add_right (R.abs_le_iff.mp (R.lim_approx _ (HilbertCube.d1Partial_cauchy x y) m)).2 (HilbertCube.d1Partial x y m)
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at this; exact this
  have hw_le : HilbertCube.d1Partial (cornerJoin p x y) p m ≤ HilbertCube.d1 (cornerJoin p x y) p :=
    R.le_lim_of_mono _ (fun _ _ h => HilbertCube.d1Partial_mono _ _ h) m
  have h3q : Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) + Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) +
             Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ k) (Q.pow2_pos k) := by
    rw [Q.inv_pow2_add_self (k + 1)]
    have hle2 : Q.invNat (2 ^ (k + 2)) (Q.pow2_pos _) ≤ Q.invNat (2 ^ (k + 1)) (Q.pow2_pos _) :=
      Q.invNat_le_invNat _ _ (Nat.pow_le_pow_right (by omega) (by omega))
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) hle2) (by rw [Q.inv_pow2_add_self]; exact Q.le_refl _)
  calc HilbertCube.d1 x p + HilbertCube.d1 y p + HilbertCube.d1 x y
      ≤ (HilbertCube.d1Partial x p m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) +
        (HilbertCube.d1Partial y p m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) +
        (HilbertCube.d1Partial x y m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) :=
        R.add_le_add (R.add_le_add h1 h2) h3
    _ = (HilbertCube.d1Partial x p m + HilbertCube.d1Partial y p m + HilbertCube.d1Partial x y m) +
        R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
        rw [R.ofQ_add, R.ofQ_add]; ac_rfl
    _ = (HilbertCube.d1Partial (cornerJoin p x y) p m + HilbertCube.d1Partial (cornerJoin p x y) p m) +
        R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
        rw [hpart m]
    _ ≤ (HilbertCube.d1 (cornerJoin p x y) p + HilbertCube.d1 (cornerJoin p x y) p) +
        R.ofQ (Q.invNat (2 ^ k) (Q.pow2_pos k)) :=
        R.add_le_add (R.add_le_add hw_le hw_le) (R.ofQ_le_iff.mpr h3q)

theorem antipodal_betweenness_l1 (q z : HilbertCube) (k : Nat) (r : R)
    (hr0 : (0 : R) ≤ r) (hrw : q.coord k + r ≤ R.ofQ (weight k)) (hrq : r ≤ q.coord k) :
    (2 : R) * HilbertCube.d1 z q ≤
    HilbertCube.d1 z (antipodalPlus q k r hr0 hrw) + HilbertCube.d1 z (antipodalMinus q k r hr0 hrq) := by
  have h2eq : (2 : R) * HilbertCube.d1 z q = HilbertCube.d1 z q + HilbertCube.d1 z q := by
    rw [two_eq_one_add_one, R.add_mul, R.one_mul]
  rw [h2eq]
  apply R.le_of_forall_add_inv_pow2; intro j
  let u := antipodalPlus q k r hr0 hrw
  let v := antipodalMinus q k r hr0 hrq
  have hpart : ∀ n : Nat,
      HilbertCube.d1Partial z q n + HilbertCube.d1Partial z q n ≤
      HilbertCube.d1Partial z u n + HilbertCube.d1Partial z v n := by
    intro n
    induction n with
    | zero => dsimp [HilbertCube.d1Partial]; rw [R.add_zero]; exact R.le_refl 0
    | succ m ih =>
      dsimp [HilbertCube.d1Partial]
      have hcoord : R.abs (z.coord m - q.coord m) + R.abs (z.coord m - q.coord m) ≤
                    R.abs (z.coord m - u.coord m) + R.abs (z.coord m - v.coord m) := by
        dsimp [u, v, antipodalPlus, antipodalMinus]
        split
        · rename_i heq; subst heq
          have hsum : (z.coord m - (q.coord m + r)) + (z.coord m - (q.coord m - r)) =
                      (z.coord m - q.coord m) + (z.coord m - q.coord m) := by
            simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
            calc z.coord m + (-q.coord m + -r) + (z.coord m + (-q.coord m + r))
                = (z.coord m + -q.coord m) + (z.coord m + -q.coord m) + (r + -r) := by ac_rfl
              _ = (z.coord m + -q.coord m) + (z.coord m + -q.coord m) := by rw [R.add_neg_cancel, R.add_zero]
          have habs_dbl : R.abs ((z.coord m - q.coord m) + (z.coord m - q.coord m)) =
                          R.abs (z.coord m - q.coord m) + R.abs (z.coord m - q.coord m) := by
            rcases R.le_total 0 (z.coord m - q.coord m) with h | h
            · have h2 : (0 : R) ≤ (z.coord m - q.coord m) + (z.coord m - q.coord m) := by
                have := R.add_le_add h h; rwa [R.add_zero] at this
              rw [R.abs_of_nonneg h, R.abs_of_nonneg h2]
            · have h2 : (z.coord m - q.coord m) + (z.coord m - q.coord m) ≤ 0 := by
                have := R.add_le_add h h; rwa [R.add_zero] at this
              rw [R.abs_of_nonpos h, R.abs_of_nonpos h2, R.neg_add]
          rw [← habs_dbl, ← hsum]
          exact R.abs_add _ _
        · exact R.le_refl _
      calc (HilbertCube.d1Partial z q m + R.abs (z.coord m - q.coord m)) +
           (HilbertCube.d1Partial z q m + R.abs (z.coord m - q.coord m))
          = (HilbertCube.d1Partial z q m + HilbertCube.d1Partial z q m) +
            (R.abs (z.coord m - q.coord m) + R.abs (z.coord m - q.coord m)) := by ac_rfl
        _ ≤ (HilbertCube.d1Partial z u m + HilbertCube.d1Partial z v m) +
            (R.abs (z.coord m - u.coord m) + R.abs (z.coord m - v.coord m)) := R.add_le_add ih hcoord
        _ = (HilbertCube.d1Partial z u m + R.abs (z.coord m - u.coord m)) +
            (HilbertCube.d1Partial z v m + R.abs (z.coord m - v.coord m)) := by ac_rfl
  let m := j + 1
  have h1 : HilbertCube.d1 z q ≤ HilbertCube.d1Partial z q m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m)) := by
    have := R.add_le_add_right (R.abs_le_iff.mp (R.lim_approx _ (HilbertCube.d1Partial_cauchy z q) m)).2 (HilbertCube.d1Partial z q m)
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at this; exact this
  have hu_le : HilbertCube.d1Partial z u m ≤ HilbertCube.d1 z u :=
    R.le_lim_of_mono _ (fun _ _ h => HilbertCube.d1Partial_mono _ _ h) m
  have hv_le : HilbertCube.d1Partial z v m ≤ HilbertCube.d1 z v :=
    R.le_lim_of_mono _ (fun _ _ h => HilbertCube.d1Partial_mono _ _ h) m
  calc HilbertCube.d1 z q + HilbertCube.d1 z q
      ≤ (HilbertCube.d1Partial z q m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) +
        (HilbertCube.d1Partial z q m + R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m))) := R.add_le_add h1 h1
    _ = (HilbertCube.d1Partial z q m + HilbertCube.d1Partial z q m) +
        R.ofQ (Q.invNat (2 ^ m) (Q.pow2_pos m) + Q.invNat (2 ^ m) (Q.pow2_pos m)) := by rw [R.ofQ_add]; ac_rfl
    _ ≤ (HilbertCube.d1Partial z u m + HilbertCube.d1Partial z v m) + R.ofQ (Q.invNat (2 ^ j) (Q.pow2_pos j)) := by
        rw [Q.inv_pow2_add_self]; exact R.add_le_add (hpart m) (R.le_refl _)
    _ ≤ (HilbertCube.d1 z u + HilbertCube.d1 z v) + R.ofQ (Q.invNat (2 ^ j) (Q.pow2_pos j)) :=
        R.add_le_add (R.add_le_add hu_le hv_le) (R.le_refl _)

theorem corner_preserved_l1 {ε : R} (hε1 : ε < (1 : R))
    (hε_crit : ((1 : R) + ε) * ((1 : R) + ε) < (2 : R) * (((1 : R) - ε) * ((1 : R) - ε)))
    {h : HilbertCube → HilbertCube} (hh : IsAlmostIsometry HilbertCube.d1 ε h)
    {p : HilbertCube} (hp : HilbertCube.IsCorner p) :
    HilbertCube.IsCorner (h p) := by
  apply Classical.byContradiction; intro hnot
  obtain ⟨k, hk0, hkw⟩ := noncorner_exists_interior_coord hnot
  let q := h p
  let r := R.min (q.coord k) (R.ofQ (weight k) - q.coord k)
  have hrem_pos : (0 : R) < R.ofQ (weight k) - q.coord k := by
    constructor
    · have := R.add_le_add_right hkw.1 (-q.coord k); rwa [R.add_neg_cancel] at this
    · intro h0; apply hkw.2
      have := congrArg (fun t => t + q.coord k) h0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      exact this
  have hrpos : (0 : R) < r := by unfold r R.min; split; exact hk0; exact hrem_pos
  have hrq : r ≤ q.coord k := R.min_le_left _ _
  have hrw : q.coord k + r ≤ R.ofQ (weight k) := by
    have h1 := R.add_le_add_right (R.min_le_right (q.coord k) (R.ofQ (weight k) - q.coord k)) (q.coord k)
    rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at h1
  obtain ⟨hne_uq, hne_vq, hne_uv, hd_uq, hd_vq, hd_uv, _, _, _, _, _, _⟩ :=
    antipodal_distances q k r hrpos hrw hrq
  obtain ⟨x, hx⟩ := hh.1.2 (antipodalPlus q k r hrpos.1 hrw)
  obtain ⟨y, hy⟩ := hh.1.2 (antipodalMinus q k r hrpos.1 hrq)
  have hxp : x ≠ p := fun heq => hne_uq (by rw [← hx, heq])
  have hyp : y ≠ p := fun heq => hne_vq (by rw [← hy, heq])
  have hxy : x ≠ y := fun heq => hne_uv (by rw [← hx, ← hy, heq])
  have h1me_pos : (0 : R) < (1 : R) - ε := by
    constructor
    · have := R.add_le_add_right hε1.1 (-ε); rwa [R.add_neg_cancel] at this
    · intro h0; apply hε1.2
      have := congrArg (fun t => t + ε) h0
      rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      exact this
  have h1pe_pos : (0 : R) < (1 : R) + ε := by
    have hd_pos : (0 : R) < HilbertCube.d1 x y :=
      ⟨HilbertCube.d1_nonneg x y, fun h0 => hxy (HilbertCube.d1_eq_zero_iff.mp h0.symm)⟩
    have hlt := (hh.2 x y hxy).2; rw [hx, hy, hd_uv] at hlt
    have h2r_pos : (0 : R) < (2 : R) * r := R.mul_pos (R.ofQ_lt_iff.mpr ⟨Q.ofNat_nonneg 2, fun h0 => by
      have := Q.exact h0; unfold PreQ.eqv PreQ.ofNat at this; dsimp at this; omega⟩) hrpos
    have hprod_pos : (0 : R) < ((1 : R) + ε) * HilbertCube.d1 x y := R.lt_trans h2r_pos hlt
    exact R.lt_of_mul_lt_mul_right (by rwa [R.zero_mul] : (0 : R) * HilbertCube.d1 x y < _) hd_pos
  -- Auxiliary non-strict bounds for all pairs (including equal points)
  have hlo : ∀ a b : HilbertCube, ((1 : R) - ε) * HilbertCube.d1 a b ≤ HilbertCube.d1 (h a) (h b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [HilbertCube.d1_self, HilbertCube.d1_self, R.mul_zero]; exact R.le_refl 0
    · exact (hh.2 a b hab).1.1
  have hhi : ∀ a b : HilbertCube, HilbertCube.d1 (h a) (h b) ≤ ((1 : R) + ε) * HilbertCube.d1 a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [HilbertCube.d1_self, HilbertCube.d1_self, R.mul_zero]; exact R.le_refl 0
    · exact (hh.2 a b hab).2.1
  let w := cornerJoin p x y
  -- Lower bound: 2 * (1 - ε) * (2 * r) ≤ 2 * (1 + ε) * d1 (h w) q
  have h4r : r + r + (2 : R) * r = (2 : R) * ((2 : R) * r) := by
    rw [two_eq_one_add_one, R.add_mul, R.one_mul, R.add_mul, R.one_mul]
  have hlow : (2 : R) * ((1 : R) - ε) * ((2 : R) * r) ≤
              (2 : R) * ((1 : R) + ε) * HilbertCube.d1 (h w) q := by
    have hsum : (2 : R) * ((2 : R) * r) ≤ ((1 : R) + ε) * (HilbertCube.d1 x p + HilbertCube.d1 y p + HilbertCube.d1 x y) := by
      rw [← h4r, R.mul_add, R.mul_add]
      have h1 := hhi x p; rw [hx, hd_uq] at h1
      have h2 := hhi y p; rw [hy, hd_vq] at h2
      have h3 := hhi x y; rw [hx, hy, hd_uv] at h3
      exact R.add_le_add (R.add_le_add h1 h2) h3
    have hwp : (2 : R) * ((2 : R) * r) ≤ (2 : R) * ((1 : R) + ε) * HilbertCube.d1 w p := by
      have := R.le_trans hsum (R.mul_le_mul_of_nonneg_left (cornerJoin_dist_corner hp x y) h1pe_pos.1)
      have hR : ((1 : R) + ε) * ((2 : R) * HilbertCube.d1 w p) = (2 : R) * ((1 : R) + ε) * HilbertCube.d1 w p := by ac_rfl
      rwa [hR] at this
    calc (2 : R) * ((1 : R) - ε) * ((2 : R) * r)
        = ((1 : R) - ε) * ((2 : R) * ((2 : R) * r)) := by ac_rfl
      _ ≤ ((1 : R) - ε) * ((2 : R) * ((1 : R) + ε) * HilbertCube.d1 w p) := R.mul_le_mul_of_nonneg_left hwp h1me_pos.1
      _ = (2 : R) * ((1 : R) + ε) * (((1 : R) - ε) * HilbertCube.d1 w p) := by ac_rfl
      _ ≤ (2 : R) * ((1 : R) + ε) * HilbertCube.d1 (h w) q :=
          R.mul_le_mul_of_nonneg_left (hlo w p) (R.mul_nonneg (R.ofQ_le_iff.mpr (Q.ofNat_nonneg 2)) h1pe_pos.1)
  -- Upper bound: 2 * (1 - ε) * d1 (h w) q ≤ (1 + ε) * (2 * r)
  have hup : (2 : R) * ((1 : R) - ε) * HilbertCube.d1 (h w) q ≤ ((1 : R) + ε) * ((2 : R) * r) := by
    have hbet := antipodal_betweenness_l1 q (h w) k r hrpos.1 hrw hrq
    have hstep1 : (2 : R) * HilbertCube.d1 (h w) q ≤ ((1 : R) + ε) * (HilbertCube.d1 w x + HilbertCube.d1 w y) := by
      rw [R.mul_add]
      have h1 := hhi w x; rw [hx] at h1
      have h2 := hhi w y; rw [hy] at h2
      exact R.le_trans hbet (R.add_le_add h1 h2)
    have hstep2 : (2 : R) * HilbertCube.d1 (h w) q ≤ ((1 : R) + ε) * HilbertCube.d1 x y :=
      R.le_trans hstep1 (R.mul_le_mul_of_nonneg_left (cornerJoin_between x y) h1pe_pos.1)
    have hlo_xy : ((1 : R) - ε) * HilbertCube.d1 x y ≤ (2 : R) * r := by
      have := hlo x y; rwa [hx, hy, hd_uv] at this
    calc (2 : R) * ((1 : R) - ε) * HilbertCube.d1 (h w) q
        = ((1 : R) - ε) * ((2 : R) * HilbertCube.d1 (h w) q) := by ac_rfl
      _ ≤ ((1 : R) - ε) * (((1 : R) + ε) * HilbertCube.d1 x y) := R.mul_le_mul_of_nonneg_left hstep2 h1me_pos.1
      _ = ((1 : R) + ε) * (((1 : R) - ε) * HilbertCube.d1 x y) := by ac_rfl
      _ ≤ ((1 : R) + ε) * ((2 : R) * r) := R.mul_le_mul_of_nonneg_left hlo_xy h1pe_pos.1
  -- Combine: 2*(1-ε)^2 * (2r) ≤ 2*(1-ε)*(1+ε)*d1(h w, q) ≤ (1+ε)^2 * (2r)
  have hchain : ((2 : R) * (((1 : R) - ε) * ((1 : R) - ε))) * ((2 : R) * r) ≤
                (((1 : R) + ε) * ((1 : R) + ε)) * ((2 : R) * r) := by
    calc ((2 : R) * (((1 : R) - ε) * ((1 : R) - ε))) * ((2 : R) * r)
        = ((1 : R) - ε) * ((2 : R) * ((1 : R) - ε) * ((2 : R) * r)) := by ac_rfl
      _ ≤ ((1 : R) - ε) * ((2 : R) * ((1 : R) + ε) * HilbertCube.d1 (h w) q) := R.mul_le_mul_of_nonneg_left hlow h1me_pos.1
      _ = ((1 : R) + ε) * ((2 : R) * ((1 : R) - ε) * HilbertCube.d1 (h w) q) := by ac_rfl
      _ ≤ ((1 : R) + ε) * (((1 : R) + ε) * ((2 : R) * r)) := R.mul_le_mul_of_nonneg_left hup h1pe_pos.1
      _ = (((1 : R) + ε) * ((1 : R) + ε)) * ((2 : R) * r) := by ac_rfl
  have h2r_pos : (0 : R) < (2 : R) * r := R.mul_pos (R.ofQ_lt_iff.mpr ⟨Q.ofNat_nonneg 2, fun h0 => by
    have := Q.exact h0; unfold PreQ.eqv PreQ.ofNat at this; dsimp at this; omega⟩) hrpos
  exact R.not_le_of_lt hε_crit (R.le_of_mul_le_mul_right hchain h2r_pos)

/-! #### Concrete Distortion Parameter `ε = 1/6` and Main Disproofs of Problem 29 -/

def epsSixth : R := R.ofQ (Q.invNat 6 (by omega))

theorem epsSixth_pos : (0 : R) < epsSixth := R.ofQ_lt_iff.mpr (Q.invNat_pos 6 (by omega))

theorem epsSixth_lt_one : epsSixth < (1 : R) := by
  apply R.ofQ_lt_iff.mpr
  constructor
  · change PreQ.le (PreQ.invNat 6 (by omega)) (PreQ.ofNat 1); unfold PreQ.le PreQ.invNat PreQ.ofNat; dsimp; omega
  · intro heq; have h := Q.exact heq; unfold PreQ.eqv PreQ.invNat PreQ.ofNat at h; dsimp at h; omega

theorem epsSixth_crit_sq :
    ((1 : R) + epsSixth) * ((1 : R) + epsSixth) < (2 : R) * (((1 : R) - epsSixth) * ((1 : R) - epsSixth)) := by
  unfold epsSixth
  change (R.ofQ (Q.ofNat 1) + R.ofQ (Q.invNat 6 (by omega))) * (R.ofQ (Q.ofNat 1) + R.ofQ (Q.invNat 6 (by omega))) <
         R.ofQ (Q.ofNat 2) * ((R.ofQ (Q.ofNat 1) - R.ofQ (Q.invNat 6 (by omega))) * (R.ofQ (Q.ofNat 1) - R.ofQ (Q.invNat 6 (by omega))))
  rw [← R.ofQ_add, ← R.ofQ_sub, ← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_mul]
  apply R.ofQ_lt_iff.mpr
  have h76 : Q.ofNat 1 + Q.invNat 6 (by omega) = Q.frac 7 6 (by omega) := by apply Q.sound; rfl
  have h56 : Q.ofNat 1 - Q.invNat 6 (by omega) = Q.frac 5 6 (by omega) := by apply Q.sound; rfl
  rw [h76, h56]
  constructor
  · change PreQ.le (PreQ.mul ⟨7, 6, by omega⟩ ⟨7, 6, by omega⟩)
                   (PreQ.mul (PreQ.ofNat 2) (PreQ.mul ⟨5, 6, by omega⟩ ⟨5, 6, by omega⟩))
    unfold PreQ.le PreQ.mul PreQ.ofNat; dsimp; omega
  · intro heq; have h := Q.exact heq; unfold PreQ.eqv PreQ.mul PreQ.ofNat at h; dsimp at h; omega

theorem epsSixth_crit_lin : (1 : R) + epsSixth < (2 : R) * ((1 : R) - epsSixth) := by
  unfold epsSixth
  change R.ofQ (Q.ofNat 1) + R.ofQ (Q.invNat 6 (by omega)) <
         R.ofQ (Q.ofNat 2) * (R.ofQ (Q.ofNat 1) - R.ofQ (Q.invNat 6 (by omega)))
  rw [← R.ofQ_add, ← R.ofQ_sub, ← R.ofQ_mul]
  apply R.ofQ_lt_iff.mpr
  have h76 : Q.ofNat 1 + Q.invNat 6 (by omega) = Q.frac 7 6 (by omega) := by apply Q.sound; rfl
  have h56 : Q.ofNat 1 - Q.invNat 6 (by omega) = Q.frac 5 6 (by omega) := by apply Q.sound; rfl
  rw [h76, h56]
  constructor
  · change PreQ.le ⟨7, 6, by omega⟩ (PreQ.mul (PreQ.ofNat 2) ⟨5, 6, by omega⟩)
    unfold PreQ.le PreQ.mul PreQ.ofNat; dsimp; omega
  · intro heq; have h := Q.exact heq; unfold PreQ.eqv PreQ.mul PreQ.ofNat at h; dsimp at h; omega

/-- **Main Theorem 1 (Disproof of Problem 29 for the ℓ₁ Hilbert cube):**
    `(HilbertCube, d1)` is NOT Lipschitz-CDH. -/
theorem hilbertCube_not_lipschitzCDH_l1 : ¬ IsLipschitzCDH HilbertCube.d1 := by
  intro hCDH
  obtain ⟨h, hh, himg⟩ := hCDH epsSixth epsSixth_pos withOriginSet pseudoIntSet
    withOriginSet_countable (withOriginSet_dense pseudoIntSet_dense_d1)
    pseudoIntSet_countable pseudoIntSet_dense_d1
  have hB : pseudoIntSet (h HilbertCube.origin) :=
    (himg (h HilbertCube.origin)).mp ⟨HilbertCube.origin, Or.inr rfl, rfl⟩
  obtain ⟨L, hL⟩ := hB
  have hcorner : HilbertCube.IsCorner (h HilbertCube.origin) :=
    corner_preserved_l1 epsSixth_lt_one epsSixth_crit_sq hh HilbertCube.origin_isCorner
  rw [← hL] at hcorner
  exact pointOfList_not_corner L hcorner

/-- **Main Theorem 2 (Disproof of Problem 29 for the ℓ₂ Hilbert cube):**
    `(HilbertCube, d2)` is NOT Lipschitz-CDH. -/
theorem hilbertCube_not_lipschitzCDH_l2 : ¬ IsLipschitzCDH HilbertCube.d2 := by
  intro hCDH
  obtain ⟨h, hh, himg⟩ := hCDH epsSixth epsSixth_pos withOriginSet pseudoIntSet
    withOriginSet_countable (withOriginSet_dense pseudoIntSet_dense_d2)
    pseudoIntSet_countable pseudoIntSet_dense_d2
  have hB : pseudoIntSet (h HilbertCube.origin) :=
    (himg (h HilbertCube.origin)).mp ⟨HilbertCube.origin, Or.inr rfl, rfl⟩
  obtain ⟨L, hL⟩ := hB
  have hcorner : HilbertCube.IsCorner (h HilbertCube.origin) :=
    corner_preserved_l2 epsSixth_lt_one epsSixth_crit_sq hh HilbertCube.origin_isCorner
  rw [← hL] at hcorner
  exact pointOfList_not_corner L hcorner

/-- **Main Theorem 3 (Disproof of Problem 29 for the ℓ_∞ Hilbert cube):**
    `(HilbertCube, dInf)` is NOT Lipschitz-CDH. -/
theorem hilbertCube_not_lipschitzCDH_lInf : ¬ IsLipschitzCDH HilbertCube.dInf := by
  intro hCDH
  obtain ⟨h, hh, himg⟩ := hCDH epsSixth epsSixth_pos withOriginSet pseudoIntSet
    withOriginSet_countable (withOriginSet_dense pseudoIntSet_dense_dInf)
    pseudoIntSet_countable pseudoIntSet_dense_dInf
  have hB : pseudoIntSet (h HilbertCube.origin) :=
    (himg (h HilbertCube.origin)).mp ⟨HilbertCube.origin, Or.inr rfl, rfl⟩
  obtain ⟨L, hL⟩ := hB
  have hcorner : HilbertCube.IsCorner (h HilbertCube.origin) :=
    corner_preserved_lInf epsSixth_lt_one epsSixth_crit_lin hh HilbertCube.origin_isCorner
  rw [← hL] at hcorner
  exact pointOfList_not_corner L hcorner

#print axioms hilbertCube_not_lipschitzCDH_l1
#print axioms hilbertCube_not_lipschitzCDH_l2
#print axioms hilbertCube_not_lipschitzCDH_lInf

end HilbertCubeLipschitzCDH









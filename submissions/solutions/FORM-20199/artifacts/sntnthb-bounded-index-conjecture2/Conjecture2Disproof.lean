/-!
Disproof of Conjecture 2 (Problem 7 of Bandura & Skaskiv, Mat. Stud. 43(1), 2015, pp. 103-109)
and Affirmative Resolution of Problem 6 of Skaskiv (Mat. Stud. 49(1), 2018, pp. 109-112).

Self-contained pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace BanduraSkaskivDisproof

/-! ## Section 1: Rationals Q -/

structure QRaw where
  num : Int
  den : Nat
  hden : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl

theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (hab : QRaw.equiv a b) (hbc : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.hden; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance QRaw.setoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

def Q : Type := Quotient QRaw.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QRaw.setoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)

def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

def Q.invNat (n : Nat) : Q := Q.mk 1 (n + 1) (by omega)

instance : OfNat Q n where ofNat := Q.ofNat n

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QRaw.neg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.hden⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QRaw.inv (a : QRaw) : QRaw :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

def QRaw.le (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def QRaw.abs (a : QRaw) : QRaw := ⟨(a.num.natAbs : Int), a.den, a.hden⟩

theorem QRaw.add_congr {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (QRaw.add a1 b1) (QRaw.add a2 b2) := by
  unfold QRaw.equiv QRaw.add at *
  simp only [Int.natCast_mul]
  grind

theorem QRaw.neg_congr {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (QRaw.neg a1) (QRaw.neg a2) := by
  unfold QRaw.equiv QRaw.neg at *; grind

theorem QRaw.mul_congr {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (QRaw.mul a1 b1) (QRaw.mul a2 b2) := by
  unfold QRaw.equiv QRaw.mul at *
  simp only [Int.natCast_mul]; grind

theorem QRaw.inv_congr {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (QRaw.inv a1) (QRaw.inv a2) := by
  unfold QRaw.equiv QRaw.inv at *
  have hd1 : (0 : Int) < a1.den := by have := a1.hden; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.hden; omega
  by_cases h1 : a1.num = 0
  · have h2 : a2.num = 0 := by
      have : a2.num * (a1.den : Int) = 0 := by rw [← ha, h1]; simp
      rcases Int.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    simp [h1, h2]
  · have h2 : a2.num ≠ 0 := by
      intro h2
      have : a1.num * (a2.den : Int) = 0 := by rw [ha, h2]; simp
      rcases Int.mul_eq_zero.mp this with h | h
      · exact h1 h
      · omega
    by_cases hp1 : 0 < a1.num
    · have hp2 : 0 < a2.num := by
        have hpos : 0 < a2.num * (a1.den : Int) := by rw [← ha]; exact Int.mul_pos hp1 hd2
        exact Classical.byContradiction fun hle => by
          have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a2.num ≤ 0) (Int.le_of_lt hd1)
          omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte]
      have hn1 : (a1.num.natAbs : Int) = a1.num := by omega
      have hn2 : (a2.num.natAbs : Int) = a2.num := by omega
      rw [hn1, hn2]; grind
    · have hp2 : ¬ (0 < a2.num) := by
        intro hp2
        have hpos : 0 < a1.num * (a2.den : Int) := by rw [ha]; exact Int.mul_pos hp2 hd1
        have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a1.num ≤ 0) (Int.le_of_lt hd2)
        omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte]
      have hn1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have hn2 : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [hn1, hn2]; grind

theorem QRaw.le_congr {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.le a1 b1 = QRaw.le a2 b2 := by
  apply propext
  unfold QRaw.equiv QRaw.le at *
  have ha1 : (0 : Int) < a1.den := by have := a1.hden; omega
  have ha2 : (0 : Int) < a2.den := by have := a2.hden; omega
  have hb1 : (0 : Int) < b1.den := by have := b1.hden; omega
  have hb2 : (0 : Int) < b2.den := by have := b2.hden; omega
  have hpos1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos ha2 hb2
  have hpos2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos ha1 hb1
  have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by grind
  have hr : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by grind
  constructor
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
    rw [← hl, ← hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

theorem QRaw.abs_congr {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (QRaw.abs a1) (QRaw.abs a2) := by
  unfold QRaw.equiv QRaw.abs at *
  have hd1 : (0 : Int) < a1.den := by have := a1.hden; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.hden; omega
  by_cases h1 : 0 ≤ a1.num
  · have h2 : 0 ≤ a2.num := by
      have hnn : 0 ≤ a2.num * (a1.den : Int) := by rw [← ha]; exact Int.mul_nonneg h1 (Int.le_of_lt hd2)
      exact Classical.byContradiction fun hlt => by
        have := Int.mul_neg_of_neg_of_pos (by omega : a2.num < 0) hd1
        omega
    have hn1 : (a1.num.natAbs : Int) = a1.num := by omega
    have hn2 : (a2.num.natAbs : Int) = a2.num := by omega
    rw [hn1, hn2]; exact ha
  · have h2 : a2.num < 0 := by
      have hneg : a2.num * (a1.den : Int) < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos (by omega) hd2
      exact Classical.byContradiction fun hge => by
        have := Int.mul_nonneg (by omega : 0 ≤ a2.num) (Int.le_of_lt hd1)
        omega
    have hn1 : (a1.num.natAbs : Int) = -a1.num := by omega
    have hn2 : (a2.num.natAbs : Int) = -a2.num := by omega
    rw [hn1, hn2]; grind

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (QRaw.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_congr ha hb))
def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk _ (QRaw.neg a))
  (fun _ _ ha => Quotient.sound (QRaw.neg_congr ha))
def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (QRaw.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_congr ha hb))
def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk _ (QRaw.inv a))
  (fun _ _ ha => Quotient.sound (QRaw.inv_congr ha))
def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)
def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)
def Q.le : Q → Q → Prop := Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => QRaw.le_congr ha hb)
def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b
def Q.abs : Q → Q := Quotient.lift (fun a => Quotient.mk _ (QRaw.abs a))
  (fun _ _ ha => Quotient.sound (QRaw.abs_congr ha))

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨Q.div⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp only [Int.natCast_mul]; grind

theorem Q.add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp only [Int.natCast_mul]; grind

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp only [Int.natCast_mul]; grind

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + -a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg; simp only [Int.natCast_mul]; grind

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp only [Int.natCast_mul]; grind

theorem Q.mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp only [Int.natCast_mul]; grind

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp only [Int.natCast_mul]; grind

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.mul; simp only [Int.natCast_mul]; grind

theorem Q.add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.ind with | _ x =>
  have hne : x.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv; simp [h0]
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv
  by_cases hp : 0 < x.num
  · simp only [hne, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
    have : (x.num.natAbs : Int) = x.num := by omega
    rw [this]; grind
  · simp only [hne, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
    have : (x.num.natAbs : Int) = -x.num := by omega
    rw [this]; grind

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ x =>
  change QRaw.le x x; unfold QRaw.le; exact Int.le_refl _

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change QRaw.equiv x y; unfold QRaw.equiv
  change QRaw.le x y at h1; change QRaw.le y x at h2; unfold QRaw.le at h1 h2; omega

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change QRaw.le x y at h1; change QRaw.le y z at h2; change QRaw.le x z; unfold QRaw.le at *
  have hy : (0 : Int) < y.den := by have := y.hden; omega
  have hx : (0 : Int) < x.den := by have := x.hden; omega
  have hz : (0 : Int) < z.den := by have := z.hden; omega
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have heq1 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by grind
  have heq2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by grind
  have heq3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by grind
  rw [heq1, heq2] at h1'; rw [heq3] at h2'
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1' h2') hy

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change QRaw.le x y ∨ QRaw.le y x; unfold QRaw.le; omega

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change QRaw.le x y at h; change QRaw.le (QRaw.add x z) (QRaw.add y z); unfold QRaw.le QRaw.add at *
  simp only [Int.natCast_mul]
  have hz : (0 : Int) < (z.den : Int) * (z.den : Int) := Int.mul_pos (by have := z.hden; omega) (by have := z.hden; omega)
  have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hz)
  have hl : (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den : Int) * (z.den : Int)) =
      x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) + z.num * (x.den : Int) * (y.den : Int) * (z.den : Int) := by grind
  have hr : (y.num * (z.den : Int) + z.num * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) =
      y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) + z.num * (x.den : Int) * (y.den : Int) * (z.den : Int) := by grind
  rw [hl, hr]; omega

theorem Q.mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change QRaw.le ⟨0, 1, _⟩ x at ha; change QRaw.le ⟨0, 1, _⟩ y at hb
  change QRaw.le ⟨0, 1, _⟩ (QRaw.mul x y); unfold QRaw.le QRaw.mul at *
  simp only [Int.natCast_mul] at *
  have hx : 0 ≤ x.num := by omega
  have hy : 0 ≤ y.num := by omega
  have := Int.mul_nonneg hx hy
  omega

theorem Q.abs_nonneg (a : Q) : (0 : Q) ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change QRaw.le ⟨0, 1, _⟩ (QRaw.abs x); unfold QRaw.le QRaw.abs; dsimp only; omega

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change QRaw.le x (QRaw.abs x); unfold QRaw.le QRaw.abs; dsimp only
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega : (0 : Int) ≤ x.den)

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change QRaw.le (QRaw.neg x) (QRaw.abs x); unfold QRaw.le QRaw.abs QRaw.neg; dsimp only
  exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega : (0 : Int) ≤ x.den)

theorem Q.abs_le_iff {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change QRaw.le (QRaw.abs x) y ↔ QRaw.le (QRaw.neg y) x ∧ QRaw.le x y
  unfold QRaw.le QRaw.abs QRaw.neg; dsimp only
  have hx : (0 : Int) < x.den := by have := x.hden; omega
  have hy : (0 : Int) < y.den := by have := y.hden; omega
  by_cases h : 0 ≤ x.num
  · have hn : (x.num.natAbs : Int) = x.num := by omega
    rw [hn]; constructor
    · intro h1; constructor
      · have hnn : 0 ≤ x.num * (y.den : Int) := Int.mul_nonneg h (Int.le_of_lt hy)
        have : -y.num * (x.den : Int) = -(y.num * (x.den : Int)) := by grind
        omega
      · exact h1
    · intro ⟨_, h2⟩; exact h2
  · have hn : (x.num.natAbs : Int) = -x.num := by omega
    rw [hn]; constructor
    · intro h1; constructor
      · have : -x.num * (y.den : Int) = -(x.num * (y.den : Int)) := by grind
        have : -y.num * (x.den : Int) = -(y.num * (x.den : Int)) := by grind
        omega
      · have hneg : x.num * (y.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hy)
        have : -x.num * (y.den : Int) = -(x.num * (y.den : Int)) := by grind
        omega
    · intro ⟨h1, _⟩
      have : -x.num * (y.den : Int) = -(x.num * (y.den : Int)) := by grind
      have : -y.num * (x.den : Int) = -(y.num * (x.den : Int)) := by grind
      omega

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; grind

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg; simp only [Int.natCast_mul]; grind

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have hr : b + (-a + -b) = -a := by rw [Q.add_comm (-a), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [hl, hr] at h1; exact h1

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le_iff]
  have h1 := Q.le_abs_self a
  have h2 := Q.le_abs_self b
  have h3 := Q.neg_le_abs_self a
  have h4 := Q.neg_le_abs_self b
  constructor
  · have hab : -a + -b ≤ Q.abs a + Q.abs b :=
      Q.le_trans (Q.add_le_add_right h3 (-b)) (by rw [Q.add_comm (Q.abs a), Q.add_comm (Q.abs a)]; exact Q.add_le_add_right h4 (Q.abs a))
    have h5 := Q.neg_le_neg hab
    rw [Q.neg_add (-a) (-b), Q.neg_neg, Q.neg_neg] at h5; exact h5
  · exact Q.le_trans (Q.add_le_add_right h1 b) (by rw [Q.add_comm (Q.abs a), Q.add_comm (Q.abs a)]; exact Q.add_le_add_right h2 (Q.abs a))

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.abs QRaw.mul
  simp only [Int.natCast_mul, Int.natAbs_mul]

theorem Q.archimedean (a : Q) : ∃ N : Nat, a ≤ Q.ofNat N := by
  induction a using Quotient.ind with | _ x =>
  refine ⟨x.num.natAbs, ?_⟩
  change QRaw.le x ⟨(x.num.natAbs : Int), 1, _⟩; unfold QRaw.le; dsimp only
  have hd : (1 : Int) ≤ x.den := by have := x.hden; omega
  have h2 : (x.num.natAbs : Int) * 1 ≤ (x.num.natAbs : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a
theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp
theorem Q.mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [Q.mul_comm, Q.zero_mul]
theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.neg; simp only [Int.natCast_mul]; grind
theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]
theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.abs QRaw.neg; dsimp only
  rw [Int.natAbs_neg]
theorem Q.abs_zero : Q.abs 0 = 0 := by
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.abs; simp
theorem Q.abs_of_nonneg {a : Q} (h : (0 : Q) ≤ a) : Q.abs a = a := by
  apply Q.le_antisymm
  · rw [Q.abs_le_iff]; exact ⟨Q.le_trans (Q.neg_le_neg h) (by rw [show -(0 : Q) = 0 by exact Q.le_antisymm (by rw [← Q.add_neg_cancel 0, Q.zero_add]; exact Q.le_refl _) (by rw [← Q.add_neg_cancel 0, Q.zero_add]; exact Q.le_refl _)]; exact h), Q.le_refl a⟩
  · exact Q.le_abs_self a
theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q.abs_neg (a - b), Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]; rfl
theorem Q.abs_sub_le (a b c : Q) : Q.abs (a - c) ≤ Q.abs (a - b) + Q.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-b),
        Q.add_comm (-b) b, Q.add_neg_cancel, Q.zero_add]
  rw [h]; exact Q.abs_add_le _ _
theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (by rw [Q.add_comm b c, Q.add_comm b d]; exact Q.add_le_add_right h2 b)
theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  have hba : (0 : Q) ≤ b - a := by
    have := Q.add_le_add_right h (-a); rw [Q.add_neg_cancel] at this; exact this
  have hm := Q.mul_nonneg hc hba
  have hsub : c * (b - a) = c * b - c * a := by
    rw [Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg]; rfl
  rw [hsub] at hm
  have h2 := Q.add_le_add_right hm (c * a)
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(c * a)), Q.add_neg_cancel, Q.add_zero] at h2
  exact h2
theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc
theorem Q.invNat_pos (n : Nat) : (0 : Q) < Q.invNat n := by
  constructor
  · change QRaw.le ⟨0, 1, _⟩ ⟨1, n + 1, _⟩; unfold QRaw.le; dsimp only; omega
  · intro h
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨1, n + 1, by omega⟩ := Quotient.exact h
    unfold QRaw.equiv at hq; dsimp only at hq; omega
theorem Q.invNat_le_invNat {m n : Nat} (h : m ≤ n) : Q.invNat n ≤ Q.invNat m := by
  change QRaw.le ⟨1, n + 1, _⟩ ⟨1, m + 1, _⟩; unfold QRaw.le; dsimp only; omega
theorem Q.invNat_half (k : Nat) : Q.invNat (2 * k + 1) + Q.invNat (2 * k + 1) = Q.invNat k := by
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only
  simp only [Int.natCast_mul]; grind
theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨Q.le_trans h1 h2.1, fun heq => h2.2 (Q.le_antisymm h2.1 (heq ▸ h1))⟩
theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨Q.le_trans h1.1 h2, fun heq => h1.2 (Q.le_antisymm h1.1 (heq ▸ h2))⟩
theorem Q.exists_invNat_lt {a : Q} (ha : (0 : Q) < a) : ∃ k : Nat, Q.invNat k < a := by
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  obtain ⟨N, hN⟩ := Q.archimedean (Q.inv a)
  refine ⟨N, ?_⟩
  have h1 : Q.ofNat N < Q.ofNat (N + 1) := by
    constructor
    · change QRaw.le ⟨(N : Int), 1, _⟩ ⟨((N + 1 : Nat) : Int), 1, _⟩; unfold QRaw.le; dsimp only; omega
    · intro h
      have hq : QRaw.equiv ⟨(N : Int), 1, by omega⟩ ⟨((N + 1 : Nat) : Int), 1, by omega⟩ := Quotient.exact h
      unfold QRaw.equiv at hq; dsimp only at hq; omega
  have hinv : Q.inv a < Q.ofNat (N + 1) := Q.lt_of_le_of_lt hN h1
  have hprod : Q.invNat N * Q.ofNat (N + 1) = 1 := by
    apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; dsimp only
    simp only [Int.natCast_mul]; grind
  have ha_pos := ha.1
  have hm := Q.mul_le_mul_of_nonneg_left hinv.1 ha_pos
  rw [Q.mul_inv_cancel ha0] at hm
  have hm2 := Q.mul_le_mul_of_nonneg_left hm (Q.invNat_pos N).1
  rw [Q.mul_one, ← Q.mul_assoc, Q.mul_comm (Q.invNat N) a, Q.mul_assoc, hprod, Q.mul_one] at hm2
  refine ⟨hm2, ?_⟩
  intro heq
  rw [← heq] at hinv
  have hinv_eq : Q.inv (Q.invNat N) = Q.ofNat (N + 1) := by
    have := Q.mul_inv_cancel (fun h => (Q.invNat_pos N).2 h.symm)
    calc Q.inv (Q.invNat N) = 1 * Q.inv (Q.invNat N) := (Q.one_mul _).symm
      _ = (Q.ofNat (N + 1) * Q.invNat N) * Q.inv (Q.invNat N) := by rw [Q.mul_comm (Q.ofNat (N + 1)), hprod]
      _ = Q.ofNat (N + 1) * (Q.invNat N * Q.inv (Q.invNat N)) := Q.mul_assoc _ _ _
      _ = Q.ofNat (N + 1) * 1 := by rw [this]
      _ = Q.ofNat (N + 1) := Q.mul_one _
  rw [hinv_eq] at hinv; exact hinv.2 rfl
theorem Q.invNat_mul_ofNat_le (M k : Nat) :
    Q.invNat (M * (k + 1) + k) * Q.ofNat (M + 1) ≤ Q.invNat k := by
  change QRaw.le (QRaw.mul ⟨1, M * (k + 1) + k + 1, _⟩ ⟨((M + 1 : Nat) : Int), 1, _⟩) ⟨1, k + 1, _⟩
  unfold QRaw.le QRaw.mul; dsimp only; simp only [Int.natCast_mul]
  have h1 : (1 : Int) * ((M + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) =
      (1 : Int) * (((M * (k + 1) + k + 1 : Nat) : Int) * 1) := by grind
  rw [h1]; exact Int.le_refl _

theorem Q.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  change QRaw.le ⟨(m : Int), 1, _⟩ ⟨(n : Int), 1, _⟩; unfold QRaw.le; dsimp only; omega

/-! ## Section 2: Real Numbers (Cauchy Sequences of Q) -/

structure RCauchy where
  seq : Nat → Q
  hcauchy : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) ≤ Q.invNat k

def RCauchy.equiv (a b : RCauchy) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) ≤ Q.invNat k

theorem RCauchy.equiv_refl (a : RCauchy) : RCauchy.equiv a a := fun k =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1⟩

theorem RCauchy.equiv_symm {a b : RCauchy} (h : RCauchy.equiv a b) : RCauchy.equiv b a := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem RCauchy.equiv_trans {a b c : RCauchy} (hab : RCauchy.equiv a b) (hbc : RCauchy.equiv b c) :
    RCauchy.equiv a c := fun k =>
  let ⟨N1, hN1⟩ := hab (2 * k + 1)
  let ⟨N2, hN2⟩ := hbc (2 * k + 1)
  ⟨max N1 N2, fun n hn => by
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    exact Q.le_trans (Q.abs_sub_le _ _ _) (by rw [← Q.invNat_half k]; exact Q.add_le_add h1 h2)⟩

instance RCauchy.setoid : Setoid RCauchy where
  r := RCauchy.equiv
  iseqv := ⟨RCauchy.equiv_refl, RCauchy.equiv_symm, RCauchy.equiv_trans⟩

def Real : Type := Quotient RCauchy.setoid

def RCauchy.const (q : Q) : RCauchy :=
  ⟨fun _ => q, fun k => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1⟩⟩

def Real.ofQ (q : Q) : Real := Quotient.mk RCauchy.setoid (RCauchy.const q)
def Real.ofInt (n : Int) : Real := Real.ofQ (Q.ofInt n)
def Real.ofNat (n : Nat) : Real := Real.ofQ (Q.ofNat n)
instance : OfNat Real n where ofNat := Real.ofNat n

theorem RCauchy.bounded (a : RCauchy) : ∃ B : Nat, ∀ n : Nat, Q.abs (a.seq n) ≤ Q.ofNat B := by
  obtain ⟨N, hN⟩ := a.hcauchy 0
  have hfin : ∀ m : Nat, ∃ B : Nat, ∀ i : Nat, i ≤ m → Q.abs (a.seq i) ≤ Q.ofNat B := by
    intro m; induction m with
    | zero =>
      obtain ⟨B, hB⟩ := Q.archimedean (Q.abs (a.seq 0))
      exact ⟨B, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact hB⟩
    | succ m ih =>
      obtain ⟨B1, hB1⟩ := ih
      obtain ⟨B2, hB2⟩ := Q.archimedean (Q.abs (a.seq (m + 1)))
      refine ⟨max B1 B2, fun i hi => ?_⟩
      by_cases h : i ≤ m
      · exact Q.le_trans (hB1 i h) (Q.ofNat_le_ofNat (Nat.le_max_left B1 B2))
      · have hm : i = m + 1 := by omega
        rw [hm]; exact Q.le_trans hB2 (Q.ofNat_le_ofNat (Nat.le_max_right B1 B2))
  obtain ⟨B1, hB1⟩ := hfin N
  refine ⟨B1 + 1, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hB1 n hn) (Q.ofNat_le_ofNat (by omega))
  · have hle : N ≤ n := by omega
    have hd := hN n N hle (Nat.le_refl N)
    have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
      have : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(a.seq N)), Q.add_neg_cancel, Q.add_zero]
      conv => lhs; rw [this]
      exact Q.abs_add_le _ _
    have hB1' : Q.abs (a.seq N) ≤ Q.ofNat B1 := hB1 N (Nat.le_refl N)
    have hsum : Q.invNat 0 + Q.ofNat B1 = Q.ofNat (B1 + 1) := by
      apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only; simp only [Int.natCast_mul]; grind
    rw [← hsum]; exact Q.le_trans htri (Q.add_le_add hd hB1')

def RCauchy.add (a b : RCauchy) : RCauchy :=
  ⟨fun n => a.seq n + b.seq n, fun k =>
    let ⟨N1, h1⟩ := a.hcauchy (2 * k + 1)
    let ⟨N2, h2⟩ := b.hcauchy (2 * k + 1)
    ⟨max N1 N2, fun m n hm hn => by
      have hdiff : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
            Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-(a.seq n)),
            Q.add_assoc (-(a.seq n)), ← Q.add_assoc]
      rw [hdiff, ← Q.invNat_half k]
      exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
        (h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
        (h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)))⟩⟩

def RCauchy.neg (a : RCauchy) : RCauchy :=
  ⟨fun n => -a.seq n, fun k =>
    let ⟨N, hN⟩ := a.hcauchy k
    ⟨N, fun m n hm hn => by
      have : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      rw [this, Q.abs_neg]; exact hN m n hm hn⟩⟩

def RCauchy.mul (a b : RCauchy) : RCauchy :=
  ⟨fun n => a.seq n * b.seq n, fun k => by
    obtain ⟨Ba, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb⟩ := b.bounded
    let M := max Ba Bb
    let k' := M * (2 * k + 2) + (2 * k + 1)
    obtain ⟨Na, hNa⟩ := a.hcauchy k'
    obtain ⟨Nb, hNb⟩ := b.hcauchy k'
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have hdiff : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.add_comm (-(a.seq n * b.seq m)), Q.add_neg_cancel, Q.zero_add]
    rw [hdiff, ← Q.invNat_half k]
    have hM1 : Q.ofNat Ba ≤ Q.ofNat (M + 1) := by
      change QRaw.le ⟨(Ba : Int), 1, _⟩ ⟨((M + 1 : Nat) : Int), 1, _⟩; unfold QRaw.le; dsimp only; omega
    have hM2 : Q.ofNat Bb ≤ Q.ofNat (M + 1) := by
      change QRaw.le ⟨(Bb : Int), 1, _⟩ ⟨((M + 1 : Nat) : Int), 1, _⟩; unfold QRaw.le; dsimp only; omega
    have ht1 : Q.abs ((a.seq m - a.seq n) * b.seq m) ≤ Q.invNat (2 * k + 1) := by
      rw [Q.abs_mul]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)) (Q.abs_nonneg _))
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_trans (hBb m) hM2) (Q.invNat_pos _).1)
          (Q.invNat_mul_ofNat_le M (2 * k + 1)))
    have ht2 : Q.abs (a.seq n * (b.seq m - b.seq n)) ≤ Q.invNat (2 * k + 1) := by
      rw [Q.abs_mul, Q.mul_comm]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)) (Q.abs_nonneg _))
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_trans (hBa n) hM1) (Q.invNat_pos _).1)
          (Q.invNat_mul_ofNat_le M (2 * k + 1)))
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add ht1 ht2)⟩

theorem Q.abs_sub_abs_le (x y : Q) : Q.abs (Q.abs x - Q.abs y) ≤ Q.abs (x - y) := by
  rw [Q.abs_le_iff]
  have h1 : Q.abs x ≤ Q.abs (x - y) + Q.abs y := by
    have : x = (x - y) + y := by rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y), Q.add_neg_cancel, Q.add_zero]
    conv => lhs; rw [this]
    exact Q.abs_add_le _ _
  have h2 : Q.abs y ≤ Q.abs (x - y) + Q.abs x := by
    have hy : y = (y - x) + x := by rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x), Q.add_neg_cancel, Q.add_zero]
    have h2' : Q.abs y ≤ Q.abs (y - x) + Q.abs x := by
      conv => lhs; rw [hy]
      exact Q.abs_add_le _ _
    rw [Q.abs_sub_comm y x] at h2'; exact h2'
  constructor
  · have h := Q.add_le_add_right h2 (-(Q.abs (x - y)) + -(Q.abs y))
    have hl : Q.abs y + (-(Q.abs (x - y)) + -(Q.abs y)) = -(Q.abs (x - y)) := by
      rw [Q.add_comm (-(Q.abs (x - y))), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hr : (Q.abs (x - y) + Q.abs x) + (-(Q.abs (x - y)) + -(Q.abs y)) = Q.abs x - Q.abs y := by
      calc (Q.abs (x - y) + Q.abs x) + (-(Q.abs (x - y)) + -(Q.abs y))
          = (Q.abs (x - y) + -(Q.abs (x - y))) + (Q.abs x + -(Q.abs y)) := by
            rw [Q.add_assoc, ← Q.add_assoc (Q.abs x), Q.add_comm (Q.abs x), Q.add_assoc (-(Q.abs (x - y))), ← Q.add_assoc]
        _ = 0 + (Q.abs x - Q.abs y) := by rw [Q.add_neg_cancel]; rfl
        _ = Q.abs x - Q.abs y := Q.zero_add _
    rw [hl, hr] at h; exact h
  · have h := Q.add_le_add_right h1 (-(Q.abs y))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h; exact h

def RCauchy.le (a b : RCauchy) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + Q.invNat k

def RCauchy.abs (a : RCauchy) : RCauchy :=
  ⟨fun n => Q.abs (a.seq n), fun k =>
    let ⟨N, hN⟩ := a.hcauchy k
    ⟨N, fun m n hm hn => Q.le_trans (Q.abs_sub_abs_le _ _) (hN m n hm hn)⟩⟩

theorem RCauchy.add_congr {a1 a2 b1 b2 : RCauchy} (ha : RCauchy.equiv a1 a2) (hb : RCauchy.equiv b1 b2) :
    RCauchy.equiv (RCauchy.add a1 b1) (RCauchy.add a2 b2) := fun k =>
  let ⟨N1, h1⟩ := ha (2 * k + 1)
  let ⟨N2, h2⟩ := hb (2 * k + 1)
  ⟨max N1 N2, fun n hn => by
    change Q.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) ≤ Q.invNat k
    have hdiff : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) = (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b1.seq n), Q.add_comm (b1.seq n) (-(a2.seq n)),
          Q.add_assoc (-(a2.seq n)), ← Q.add_assoc]
    rw [hdiff, ← Q.invNat_half k]
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
      (h1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)))⟩

theorem RCauchy.neg_congr {a1 a2 : RCauchy} (ha : RCauchy.equiv a1 a2) :
    RCauchy.equiv (RCauchy.neg a1) (RCauchy.neg a2) := fun k =>
  let ⟨N, hN⟩ := ha k
  ⟨N, fun n hn => by
    change Q.abs (-a1.seq n - -a2.seq n) ≤ Q.invNat k
    have : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [this, Q.abs_neg]; exact hN n hn⟩

theorem RCauchy.mul_congr {a1 a2 b1 b2 : RCauchy} (ha : RCauchy.equiv a1 a2) (hb : RCauchy.equiv b1 b2) :
    RCauchy.equiv (RCauchy.mul a1 b1) (RCauchy.mul a2 b2) := fun k => by
  obtain ⟨Ba, hBa⟩ := a2.bounded
  obtain ⟨Bb, hBb⟩ := b1.bounded
  let M := max Ba Bb
  let k' := M * (2 * k + 2) + (2 * k + 1)
  obtain ⟨Na, hNa⟩ := ha k'
  obtain ⟨Nb, hNb⟩ := hb k'
  refine ⟨max Na Nb, fun n hn => ?_⟩
  change Q.abs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) ≤ Q.invNat k
  have hdiff : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a2.seq n * b1.seq n)), Q.add_comm (-(a2.seq n * b1.seq n)), Q.add_neg_cancel, Q.zero_add]
  rw [hdiff, ← Q.invNat_half k]
  have hM1 : Q.ofNat Ba ≤ Q.ofNat (M + 1) := Q.ofNat_le_ofNat (by omega)
  have hM2 : Q.ofNat Bb ≤ Q.ofNat (M + 1) := Q.ofNat_le_ofNat (by omega)
  have ht1 : Q.abs ((a1.seq n - a2.seq n) * b1.seq n) ≤ Q.invNat (2 * k + 1) := by
    rw [Q.abs_mul]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)) (Q.abs_nonneg _))
      (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_trans (hBb n) hM2) (Q.invNat_pos _).1)
        (Q.invNat_mul_ofNat_le M (2 * k + 1)))
  have ht2 : Q.abs (a2.seq n * (b1.seq n - b2.seq n)) ≤ Q.invNat (2 * k + 1) := by
    rw [Q.abs_mul, Q.mul_comm]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)) (Q.abs_nonneg _))
      (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.le_trans (hBa n) hM1) (Q.invNat_pos _).1)
        (Q.invNat_mul_ofNat_le M (2 * k + 1)))
  exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add ht1 ht2)

theorem RCauchy.abs_congr {a1 a2 : RCauchy} (ha : RCauchy.equiv a1 a2) :
    RCauchy.equiv (RCauchy.abs a1) (RCauchy.abs a2) := fun k =>
  let ⟨N, hN⟩ := ha k
  ⟨N, fun n hn => Q.le_trans (Q.abs_sub_abs_le _ _) (hN n hn)⟩

theorem RCauchy.le_congr_aux {a1 a2 b1 b2 : RCauchy} (ha : RCauchy.equiv a1 a2) (hb : RCauchy.equiv b1 b2)
    (h : RCauchy.le a1 b1) : RCauchy.le a2 b2 := fun k => by
  obtain ⟨N1, h1⟩ := ha (4 * k + 3)
  obtain ⟨N2, h2⟩ := hb (4 * k + 3)
  obtain ⟨N3, h3⟩ := h (2 * k + 1)
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have ha' : a2.seq n ≤ a1.seq n + Q.invNat (4 * k + 3) := by
    have := (Q.abs_le_iff.mp (by rw [Q.abs_sub_comm]; exact h1 n hn1)).2
    have h4 := Q.add_le_add_right this (a1.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(a1.seq n)), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h4
    exact h4
  have hb' : b1.seq n ≤ b2.seq n + Q.invNat (4 * k + 3) := by
    have := (Q.abs_le_iff.mp (h2 n hn2)).2
    have h4 := Q.add_le_add_right this (b2.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(b2.seq n)), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h4
    exact h4
  have hle := h3 n hn3
  have hsum : Q.invNat (4 * k + 3) + Q.invNat (4 * k + 3) + Q.invNat (2 * k + 1) = Q.invNat k := by
    have h4 : Q.invNat (4 * k + 3) + Q.invNat (4 * k + 3) = Q.invNat (2 * k + 1) := by
      have := Q.invNat_half (2 * k + 1)
      have heq : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
      rw [heq] at this; exact this
    rw [h4, Q.invNat_half]
  have hcomb : a2.seq n ≤ b2.seq n + (Q.invNat (4 * k + 3) + Q.invNat (4 * k + 3) + Q.invNat (2 * k + 1)) := by
    have s1 := Q.le_trans ha' (Q.add_le_add_right hle _)
    have s2 := Q.le_trans s1 (Q.add_le_add_right (Q.add_le_add_right hb' _) _)
    have heq : b2.seq n + Q.invNat (4 * k + 3) + Q.invNat (2 * k + 1) + Q.invNat (4 * k + 3) =
        b2.seq n + (Q.invNat (4 * k + 3) + Q.invNat (4 * k + 3) + Q.invNat (2 * k + 1)) := by
      rw [Q.add_assoc, Q.add_assoc, Q.add_comm (Q.invNat (2 * k + 1)), ← Q.add_assoc, Q.add_assoc (b2.seq n), ← Q.add_assoc (Q.invNat (4 * k + 3))]
    rw [heq] at s2; exact s2
  rw [hsum] at hcomb; exact hcomb

theorem RCauchy.le_congr {a1 a2 b1 b2 : RCauchy} (ha : RCauchy.equiv a1 a2) (hb : RCauchy.equiv b1 b2) :
    RCauchy.le a1 b1 = RCauchy.le a2 b2 :=
  propext ⟨RCauchy.le_congr_aux ha hb, RCauchy.le_congr_aux (RCauchy.equiv_symm ha) (RCauchy.equiv_symm hb)⟩

def Real.add : Real → Real → Real := Quotient.lift₂ (fun a b => Quotient.mk _ (RCauchy.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.add_congr ha hb))
def Real.neg : Real → Real := Quotient.lift (fun a => Quotient.mk _ (RCauchy.neg a))
  (fun _ _ ha => Quotient.sound (RCauchy.neg_congr ha))
def Real.mul : Real → Real → Real := Quotient.lift₂ (fun a b => Quotient.mk _ (RCauchy.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.mul_congr ha hb))
def Real.sub (a b : Real) : Real := Real.add a (Real.neg b)
def Real.abs : Real → Real := Quotient.lift (fun a => Quotient.mk _ (RCauchy.abs a))
  (fun _ _ ha => Quotient.sound (RCauchy.abs_congr ha))
def Real.le : Real → Real → Prop := Quotient.lift₂ RCauchy.le
  (fun _ _ _ _ ha hb => RCauchy.le_congr ha hb)
def Real.lt (a b : Real) : Prop := Real.le a b ∧ a ≠ b

instance : Add Real := ⟨Real.add⟩
instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨Real.sub⟩
instance : Mul Real := ⟨Real.mul⟩
instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩

theorem Real.add_comm (a b : Real) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) ≤ Q.invNat k
  rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.add_assoc (a b c : Real) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) ≤ Q.invNat k
  rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.zero_add (a : Real) : (0 : Real) + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + x.seq n) - x.seq n) ≤ Q.invNat k
  rw [Q.zero_add, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.add_zero (a : Real) : a + (0 : Real) = a := by rw [Real.add_comm, Real.zero_add]

theorem Real.add_neg_cancel (a : Real) : a + -a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((x.seq n + -x.seq n) - 0) ≤ Q.invNat k
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.mul_comm (a b : Real) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (x.seq n * y.seq n - y.seq n * x.seq n) ≤ Q.invNat k
  rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.mul_assoc (a b c : Real) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((x.seq n * y.seq n) * z.seq n - x.seq n * (y.seq n * z.seq n)) ≤ Q.invNat k
  rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.one_mul (a : Real) : (1 : Real) * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (1 * x.seq n - x.seq n) ≤ Q.invNat k
  rw [Q.one_mul, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.mul_one (a : Real) : a * (1 : Real) = a := by rw [Real.mul_comm, Real.one_mul]

theorem Real.mul_add (a b c : Real) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) ≤ Q.invNat k
  rw [Q.mul_add, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.add_mul (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [Real.mul_comm, Real.mul_add, Real.mul_comm c a, Real.mul_comm c b]

theorem Real.sub_eq_add_neg (a b : Real) : a - b = a + -b := rfl
theorem Real.sub_self (a : Real) : a - a = 0 := Real.add_neg_cancel a
theorem Real.zero_mul (a : Real) : (0 : Real) * a = 0 := by
  have h : (0 : Real) * a + (0 : Real) * a = (0 : Real) * a := by rw [← Real.add_mul, Real.zero_add]
  have h2 := congrArg (fun x => x + -((0 : Real) * a)) h
  rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2; exact h2
theorem Real.mul_zero (a : Real) : a * (0 : Real) = 0 := by rw [Real.mul_comm, Real.zero_mul]
theorem Real.neg_neg (a : Real) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (Real.add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [Real.add_comm (-a), Real.add_neg_cancel]
    _ = (-(-a) + -a) + a := (Real.add_assoc _ _ _).symm
    _ = 0 + a := by rw [Real.add_comm (-(-a)), Real.add_neg_cancel]
    _ = a := Real.zero_add _
theorem Real.neg_add (a b : Real) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [Real.add_assoc, ← Real.add_assoc b, Real.add_comm b (-a), Real.add_assoc (-a), ← Real.add_assoc]
      _ = 0 + 0 := by rw [Real.add_neg_cancel, Real.add_neg_cancel]
      _ = 0 := Real.zero_add _
  calc -(a + b) = -(a + b) + 0 := (Real.add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (Real.add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [Real.add_comm (-(a+b)), Real.add_neg_cancel]
    _ = -a + -b := Real.zero_add _
theorem Real.neg_mul (a b : Real) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← Real.add_mul, Real.add_neg_cancel, Real.zero_mul]
  calc (-a) * b = 0 + (-a) * b := (Real.zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [Real.add_comm (-(a*b)), Real.add_neg_cancel]
    _ = -(a * b) + (a * b + (-a) * b) := Real.add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := Real.add_zero _
theorem Real.mul_neg (a b : Real) : a * (-b) = -(a * b) := by rw [Real.mul_comm, Real.neg_mul, Real.mul_comm]

theorem Real.le_refl (a : Real) : a ≤ a := by
  induction a using Quotient.ind with | _ x =>
  intro k; refine ⟨0, fun n _ => ?_⟩
  have h := Q.add_le_add_right (Q.invNat_pos k).1 (x.seq n)
  rw [Q.zero_add, Q.add_comm] at h; exact h

theorem Real.le_antisymm {a b : Real} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro k
  obtain ⟨N1, hN1⟩ := h1 k
  obtain ⟨N2, hN2⟩ := h2 k
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rw [Q.abs_le_iff]
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  constructor
  · have := Q.add_le_add_right s2 (-(y.seq n) + -(Q.invNat k))
    have hl : y.seq n + (-(y.seq n) + -(Q.invNat k)) = -(Q.invNat k) := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hr : (x.seq n + Q.invNat k) + (-(y.seq n) + -(Q.invNat k)) = x.seq n - y.seq n := by
      calc (x.seq n + Q.invNat k) + (-(y.seq n) + -(Q.invNat k))
          = (x.seq n + -(y.seq n)) + (Q.invNat k + -(Q.invNat k)) := by
            rw [Q.add_assoc, ← Q.add_assoc (Q.invNat k), Q.add_comm (Q.invNat k) (-(y.seq n)),
                Q.add_assoc (-(y.seq n)), ← Q.add_assoc]
        _ = (x.seq n - y.seq n) + 0 := by rw [Q.add_neg_cancel]; rfl
        _ = x.seq n - y.seq n := Q.add_zero _
    rw [hl, hr] at this; exact this
  · have := Q.add_le_add_right s1 (-(y.seq n))
    have hr : (y.seq n + Q.invNat k) + -(y.seq n) = Q.invNat k := by
      rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hr] at this; exact this

theorem Real.le_trans {a b c : Real} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have s3 := Q.le_trans s1 (Q.add_le_add_right s2 (Q.invNat (2 * k + 1)))
  rw [Q.add_assoc, Q.invNat_half] at s3; exact s3

theorem Real.le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  by_cases h : RCauchy.le x y
  · exact Or.inl h
  · right
    -- ¬ RCauchy.le x y means ∃ k0, ∀ N, ∃ n ≥ N, ¬ (x n ≤ y n + 1/(k0+1))
    have hex : ∃ k0 : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ y.seq n + Q.invNat k0 ≤ x.seq n := by
      exact Classical.byContradiction fun hne => h fun k =>
        Classical.byContradiction fun hN => hne ⟨k, fun N =>
          Classical.byContradiction fun hn => hN ⟨N, fun n hle =>
            match Q.le_total (x.seq n) (y.seq n + Q.invNat k) with
            | Or.inl h1 => h1
            | Or.inr h2 => False.elim (hn ⟨n, hle, h2⟩)⟩⟩
    obtain ⟨k0, hk0⟩ := hex
    intro k
    obtain ⟨Nx, hNx⟩ := x.hcauchy (2 * k0 + 1)
    obtain ⟨Ny, hNy⟩ := y.hcauchy (2 * k0 + 1)
    obtain ⟨n0, hn0, hxy⟩ := hk0 (max Nx Ny)
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    have hx : x.seq n0 ≤ x.seq n + Q.invNat (2 * k0 + 1) := by
      have := (Q.abs_le_iff.mp (hNx n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn))).2
      have h1 := Q.add_le_add_right this (x.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(x.seq n)), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h1
      exact h1
    have hy : y.seq n ≤ y.seq n0 + Q.invNat (2 * k0 + 1) := by
      have := (Q.abs_le_iff.mp (hNy n n0 (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn0))).2
      have h1 := Q.add_le_add_right this (y.seq n0)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(y.seq n0)), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h1
      exact h1
    -- y n ≤ y n0 + 1/(2k0+2), y n0 + 1/(k0+1) ≤ x n0 ≤ x n + 1/(2k0+2) => y n ≤ x n ≤ x n + 1/(k+1)
    have hstep : y.seq n + Q.invNat (2 * k0 + 1) ≤ x.seq n + Q.invNat (2 * k0 + 1) := by
      have s1 := Q.add_le_add_right hy (Q.invNat (2 * k0 + 1))
      rw [Q.add_assoc, Q.invNat_half] at s1
      exact Q.le_trans (Q.le_trans s1 hxy) hx
    have hyn : y.seq n ≤ x.seq n := by
      have := Q.add_le_add_right hstep (-(Q.invNat (2 * k0 + 1)))
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    exact Q.le_trans hyn (by have := Q.add_le_add_right (Q.invNat_pos k).1 (x.seq n); rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem Real.add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change x.seq n + z.seq n ≤ (y.seq n + z.seq n) + Q.invNat k
  have h1 := Q.add_le_add_right (hN n hn) (z.seq n)
  rw [Q.add_assoc, Q.add_comm (Q.invNat k) (z.seq n), ← Q.add_assoc] at h1; exact h1

theorem Real.mul_nonneg {a b : Real} (ha : (0 : Real) ≤ a) (hb : (0 : Real) ≤ b) : (0 : Real) ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  obtain ⟨Ba, hBa⟩ := x.bounded
  obtain ⟨Bb, hBb⟩ := y.bounded
  intro k
  let M := max Ba Bb
  let k' := M * (4 * k + 4) + (4 * k + 3)
  obtain ⟨Na, hNa⟩ := ha k'
  obtain ⟨Nb, hNb⟩ := hb k'
  refine ⟨max Na Nb, fun n hn => ?_⟩
  change (0 : Q) ≤ x.seq n * y.seq n + Q.invNat k
  have hxn : (0 : Q) ≤ x.seq n + Q.invNat k' := by
    have := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn); exact this
  have hyn : (0 : Q) ≤ y.seq n + Q.invNat k' := by
    have := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn); exact this
  have hprod := Q.mul_nonneg hxn hyn
  -- (x + e)(y + e) = xy + e(x + y + e) ≥ 0, and e(x + y + e) ≤ 1/(k+1)
  have hexpand : (x.seq n + Q.invNat k') * (y.seq n + Q.invNat k') =
      x.seq n * y.seq n + Q.invNat k' * (x.seq n + y.seq n + Q.invNat k') := by
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_add, Q.mul_add, Q.mul_comm (x.seq n) (Q.invNat k'),
        Q.add_assoc, Q.add_assoc]
  rw [hexpand] at hprod
  have hbound : Q.invNat k' * (x.seq n + y.seq n + Q.invNat k') ≤ Q.invNat k := by
    have hx_le : x.seq n ≤ Q.ofNat M := Q.le_trans (Q.le_abs_self _) (Q.le_trans (hBa n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _)))
    have hy_le : y.seq n ≤ Q.ofNat M := Q.le_trans (Q.le_abs_self _) (Q.le_trans (hBb n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _)))
    have he_le : Q.invNat k' ≤ Q.ofNat 1 := Q.le_trans (Q.invNat_le_invNat (Nat.zero_le _)) (by
      change QRaw.le ⟨1, 1, _⟩ ⟨1, 1, _⟩; unfold QRaw.le; exact Int.le_refl _)
    have hsum_le : x.seq n + y.seq n + Q.invNat k' ≤ Q.ofNat (M + 1) + Q.ofNat (M + 1) := by
      have h1 : Q.ofNat M + Q.ofNat 1 = Q.ofNat (M + 1) := by
        apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only; simp only [Int.natCast_mul]; grind
      have h2 : Q.ofNat M ≤ Q.ofNat (M + 1) := Q.ofNat_le_ofNat (by omega)
      rw [Q.add_assoc]
      exact Q.add_le_add (Q.le_trans hx_le h2) (by rw [← h1]; exact Q.add_le_add hy_le he_le)
    have hstep := Q.mul_le_mul_of_nonneg_left hsum_le (Q.invNat_pos k').1
    rw [Q.mul_add (Q.invNat k') (Q.ofNat (M + 1))] at hstep
    have hhalf : Q.invNat k' * Q.ofNat (M + 1) ≤ Q.invNat (4 * k + 3) := Q.invNat_mul_ofNat_le M (4 * k + 3)
    have h2 : Q.invNat (4 * k + 3) + Q.invNat (4 * k + 3) = Q.invNat (2 * k + 1) := by
      have h2' := Q.invNat_half (2 * k + 1)
      have heq : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
      rw [heq] at h2'; exact h2'
    exact Q.le_trans hstep (Q.le_trans (Q.add_le_add hhalf hhalf) (by rw [h2]; exact Q.invNat_le_invNat (by omega)))
  exact Q.le_trans hprod (by rw [Q.add_comm (x.seq n * y.seq n), Q.add_comm (x.seq n * y.seq n)]; exact Q.add_le_add_right hbound _)

theorem Real.exists_inv {a : Real} (ha : a ≠ 0) : ∃ b : Real, a * b = 1 := by
  induction a using Quotient.ind with | _ x =>
  have hne : ¬ RCauchy.equiv x (RCauchy.const 0) := fun h => ha (Quotient.sound h)
  have hex : ∃ k0 : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ Q.invNat k0 ≤ Q.abs (x.seq n) := by
    exact Classical.byContradiction fun h1 => hne fun k =>
      Classical.byContradiction fun h2 => h1 ⟨k, fun N =>
        Classical.byContradiction fun h3 => h2 ⟨N, fun n hn => by
          change Q.abs (x.seq n - 0) ≤ Q.invNat k
          have hsub : x.seq n - 0 = x.seq n := by rw [Q.sub_eq_add_neg]; exact Q.le_antisymm (by
            have : -(0 : Q) = 0 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; simp
            rw [this, Q.add_zero]; exact Q.le_refl _) (by
            have : -(0 : Q) = 0 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; simp
            rw [this, Q.add_zero]; exact Q.le_refl _)
          rw [hsub]
          match Q.le_total (Q.abs (x.seq n)) (Q.invNat k) with
          | Or.inl hl => exact hl
          | Or.inr hr => exact False.elim (h3 ⟨n, hn, hr⟩)⟩⟩
  obtain ⟨k0, hk0⟩ := hex
  obtain ⟨N0, hN0⟩ := x.hcauchy (2 * k0 + 1)
  obtain ⟨n0, hn0, hx0⟩ := hk0 N0
  have hlower : ∀ n : Nat, N0 ≤ n → Q.invNat (2 * k0 + 1) ≤ Q.abs (x.seq n) := fun n hn => by
    have hd := hN0 n0 n hn0 hn
    have htri := (Q.abs_le_iff.mp (Q.le_trans (Q.abs_sub_abs_le (x.seq n0) (x.seq n)) hd)).2
    have h1 := Q.add_le_add_right htri (Q.abs (x.seq n))
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(Q.abs (x.seq n))), Q.add_neg_cancel, Q.add_zero] at h1
    have h2 := Q.le_trans hx0 h1
    rw [← Q.invNat_half k0] at h2
    have h3 := Q.add_le_add_right h2 (-(Q.invNat (2 * k0 + 1)))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_comm (Q.invNat (2 * k0 + 1)), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
    exact h3
  have hne_n : ∀ n : Nat, N0 ≤ n → x.seq n ≠ 0 := fun n hn h0 => by
    have h := hlower n hn
    rw [h0, Q.abs_zero] at h
    exact (Q.invNat_pos (2 * k0 + 1)).2 (Q.le_antisymm (Q.invNat_pos _).1 h)
  have hinv_le : ∀ n : Nat, N0 ≤ n → Q.abs (Q.inv (x.seq n)) ≤ Q.ofNat (2 * k0 + 2) := fun n hn => by
    have h := hlower n hn
    have hpos : (0 : Q) < Q.abs (x.seq n) := Q.lt_of_lt_of_le (Q.invNat_pos _) h
    have hne_abs : Q.abs (x.seq n) ≠ 0 := fun h0 => hpos.2 h0.symm
    have habs_inv : Q.abs (x.seq n) * Q.abs (Q.inv (x.seq n)) = 1 := by
      rw [← Q.abs_mul, Q.mul_inv_cancel (hne_n n hn)]
      apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.abs; simp
    have hprod : Q.invNat (2 * k0 + 1) * Q.ofNat (2 * k0 + 2) = 1 := by
      apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; dsimp only; simp only [Int.natCast_mul]; grind
    have h1 := Q.mul_le_mul_of_nonneg_right h (Q.abs_nonneg (Q.inv (x.seq n)))
    rw [habs_inv] at h1
    have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_le_ofNat (Nat.zero_le (2 * k0 + 2)))
    rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (2 * k0 + 2)), hprod, Q.one_mul, Q.mul_one] at h2
    exact h2
  let M := (2 * k0 + 2) * (2 * k0 + 2)
  let y : RCauchy := ⟨fun n => if n < N0 then 0 else Q.inv (x.seq n), fun k => by
    obtain ⟨N1, hN1⟩ := x.hcauchy (M * (k + 1) + k)
    refine ⟨max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : ¬ m < N0 := by omega
    have hn0' : ¬ n < N0 := by omega
    simp only [hm0, hn0', ↓reduceIte]
    have hdiff : Q.inv (x.seq m) - Q.inv (x.seq n) =
        (x.seq n - x.seq m) * (Q.inv (x.seq m) * Q.inv (x.seq n)) := by
      have hm_ne := hne_n m (by omega)
      have hn_ne := hne_n n (by omega)
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul]
      have t1 : x.seq n * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq m) := by
        rw [Q.mul_comm (Q.inv (x.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hn_ne, Q.one_mul]
      have t2 : x.seq m * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel hm_ne, Q.one_mul]
      rw [t1, t2]
    rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have h2 : Q.abs (Q.inv (x.seq m)) * Q.abs (Q.inv (x.seq n)) ≤ Q.ofNat (M + 1) := by
      have hm_le := hinv_le m (by omega)
      have hn_le := hinv_le n (by omega)
      have hp := Q.le_trans (Q.mul_le_mul_of_nonneg_right hm_le (Q.abs_nonneg _))
        (Q.mul_le_mul_of_nonneg_left hn_le (Q.ofNat_le_ofNat (Nat.zero_le _)))
      have hM : Q.ofNat (2 * k0 + 2) * Q.ofNat (2 * k0 + 2) = Q.ofNat M := by
        apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; dsimp only; simp only [Int.natCast_mul]; grind
      rw [hM] at hp; exact Q.le_trans hp (Q.ofNat_le_ofNat (by omega))
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)))
      (Q.le_trans (Q.mul_le_mul_of_nonneg_left h2 (Q.invNat_pos _).1) (Q.invNat_mul_ofNat_le M k))⟩
  refine ⟨Quotient.mk RCauchy.setoid y, ?_⟩
  apply Quotient.sound; intro k
  refine ⟨N0, fun n hn => ?_⟩
  change Q.abs (x.seq n * (if n < N0 then 0 else Q.inv (x.seq n)) - 1) ≤ Q.invNat k
  have hnot : ¬ n < N0 := by omega
  simp only [hnot, ↓reduceIte]
  rw [Q.mul_inv_cancel (hne_n n hn), Q.sub_self, Q.abs_zero]
  exact (Q.invNat_pos k).1

open Classical in
noncomputable def Real.inv (a : Real) : Real :=
  if h : a = 0 then 0 else Classical.choose (Real.exists_inv h)

noncomputable def Real.div (a b : Real) : Real := a * Real.inv b
noncomputable instance : Div Real := ⟨Real.div⟩

theorem Real.mul_inv_cancel {a : Real} (ha : a ≠ 0) : a * Real.inv a = 1 := by
  unfold Real.inv; simp only [ha, ↓reduceDIte]; exact Classical.choose_spec (Real.exists_inv ha)

theorem Real.neg_le_neg {a b : Real} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Real.add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  have hr : b + (-a + -b) = -a := by rw [Real.add_comm (-a), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  rw [hl, hr] at h1; exact h1

theorem Real.add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Real.le_trans (Real.add_le_add_right h1 c) (by rw [Real.add_comm b c, Real.add_comm b d]; exact Real.add_le_add_right h2 b)

theorem Real.mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) : c * a ≤ c * b := by
  have hba : (0 : Real) ≤ b - a := by
    have := Real.add_le_add_right h (-a); rw [Real.add_neg_cancel] at this; exact this
  have hm := Real.mul_nonneg hc hba
  have hsub : c * (b - a) = c * b - c * a := by rw [Real.sub_eq_add_neg, Real.mul_add, Real.mul_neg]; rfl
  rw [hsub] at hm
  have h2 := Real.add_le_add_right hm (c * a)
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(c * a)), Real.add_neg_cancel, Real.add_zero] at h2
  exact h2

theorem Real.mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) : a * c ≤ b * c := by
  rw [Real.mul_comm a c, Real.mul_comm b c]; exact Real.mul_le_mul_of_nonneg_left h hc

theorem Real.lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨Real.le_trans h1 h2.1, fun heq => h2.2 (Real.le_antisymm h2.1 (heq ▸ h1))⟩

theorem Real.lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨Real.le_trans h1.1 h2, fun heq => h1.2 (Real.le_antisymm h1.1 (heq ▸ h2))⟩

theorem Real.lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c :=
  Real.lt_of_lt_of_le h1 h2.1

theorem Real.not_le_of_lt {a b : Real} (h : a < b) : ¬ b ≤ a := fun hba => h.2 (Real.le_antisymm h.1 hba)

theorem Real.lt_of_not_le {a b : Real} (h : ¬ b ≤ a) : a < b :=
  match Real.le_total a b with
  | Or.inl hab => ⟨hab, fun heq => h (heq ▸ Real.le_refl a)⟩
  | Or.inr hba => False.elim (h hba)

theorem Real.zero_lt_one : (0 : Real) < 1 := by
  constructor
  · intro k; refine ⟨0, fun _ _ => ?_⟩
    change (0 : Q) ≤ (1 : Q) + Q.invNat k
    exact Q.le_trans (Q.ofNat_le_ofNat (Nat.zero_le 1)) (by
      have := Q.add_le_add_right (Q.invNat_pos k).1 (1 : Q); rw [Q.zero_add, Q.add_comm] at this; exact this)
  · intro h
    have heq : RCauchy.equiv (RCauchy.const 0) (RCauchy.const 1) := Quotient.exact h
    obtain ⟨N, hN⟩ := heq 1
    have h1 := hN N (Nat.le_refl N)
    change Q.abs ((0 : Q) - 1) ≤ Q.invNat 1 at h1
    have h2 : Q.abs ((0 : Q) - 1) = 1 := by
      apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.abs QRaw.add QRaw.neg; simp
    rw [h2] at h1
    change QRaw.le ⟨1, 1, _⟩ ⟨1, 2, _⟩ at h1; unfold QRaw.le at h1; dsimp only at h1; omega

theorem Real.ofQ_le {p q : Q} (h : p ≤ q) : Real.ofQ p ≤ Real.ofQ q := fun k =>
  ⟨0, fun _ _ => Q.le_trans h (by
    have := Q.add_le_add_right (Q.invNat_pos k).1 q; rw [Q.zero_add, Q.add_comm] at this; exact this)⟩

theorem Real.ofQ_add (p q : Q) : Real.ofQ (p + q) = Real.ofQ p + Real.ofQ q :=
  Quotient.sound (fun k => ⟨0, fun _ _ => by change Q.abs ((p + q) - (p + q)) ≤ Q.invNat k; rw [Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1⟩)

theorem Real.ofQ_mul (p q : Q) : Real.ofQ (p * q) = Real.ofQ p * Real.ofQ q :=
  Quotient.sound (fun k => ⟨0, fun _ _ => by change Q.abs ((p * q) - (p * q)) ≤ Q.invNat k; rw [Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1⟩)

theorem Real.ofQ_neg (p : Q) : Real.ofQ (-p) = -Real.ofQ p :=
  Quotient.sound (fun k => ⟨0, fun _ _ => by change Q.abs (-p - -p) ≤ Q.invNat k; rw [Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1⟩)

theorem Real.abs_nonneg (a : Real) : (0 : Real) ≤ Real.abs a := by
  induction a using Quotient.ind with | _ x =>
  intro k; refine ⟨0, fun n _ => ?_⟩
  change (0 : Q) ≤ Q.abs (x.seq n) + Q.invNat k
  exact Q.le_trans (Q.abs_nonneg _) (by have := Q.add_le_add_right (Q.invNat_pos k).1 (Q.abs (x.seq n)); rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem Real.le_abs_self (a : Real) : a ≤ Real.abs a := by
  induction a using Quotient.ind with | _ x =>
  intro k; refine ⟨0, fun n _ => ?_⟩
  change x.seq n ≤ Q.abs (x.seq n) + Q.invNat k
  exact Q.le_trans (Q.le_abs_self _) (by have := Q.add_le_add_right (Q.invNat_pos k).1 (Q.abs (x.seq n)); rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem Real.neg_le_abs_self (a : Real) : -a ≤ Real.abs a := by
  induction a using Quotient.ind with | _ x =>
  intro k; refine ⟨0, fun n _ => ?_⟩
  change -x.seq n ≤ Q.abs (x.seq n) + Q.invNat k
  exact Q.le_trans (Q.neg_le_abs_self _) (by have := Q.add_le_add_right (Q.invNat_pos k).1 (Q.abs (x.seq n)); rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem Real.abs_le_iff {a b : Real} : Real.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h; exact ⟨by have := Real.neg_le_neg (Real.le_trans (Real.neg_le_abs_self a) h); rwa [Real.neg_neg] at this, Real.le_trans (Real.le_abs_self a) h⟩
  · intro ⟨h1, h2⟩
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    intro k
    obtain ⟨N1, hN1⟩ := h1 k
    obtain ⟨N2, hN2⟩ := h2 k
    refine ⟨max N1 N2, fun n hn => ?_⟩
    change Q.abs (x.seq n) ≤ y.seq n + Q.invNat k
    rw [Q.abs_le_iff]
    have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change -y.seq n ≤ x.seq n + Q.invNat k at s1
    change x.seq n ≤ y.seq n + Q.invNat k at s2
    constructor
    · have h3 := Q.add_le_add_right s1 (-(Q.invNat k))
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
      rw [Q.neg_add]; exact h3
    · exact s2

theorem Real.abs_add_le (a b : Real) : Real.abs (a + b) ≤ Real.abs a + Real.abs b := by
  rw [Real.abs_le_iff]
  constructor
  · have hab := Real.add_le_add (Real.neg_le_abs_self a) (Real.neg_le_abs_self b)
    have h := Real.neg_le_neg hab
    rw [Real.neg_add (-a) (-b), Real.neg_neg, Real.neg_neg] at h; exact h
  · exact Real.add_le_add (Real.le_abs_self a) (Real.le_abs_self b)

theorem Real.abs_mul (a b : Real) : Real.abs (a * b) = Real.abs a * Real.abs b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (Q.abs (x.seq n * y.seq n) - Q.abs (x.seq n) * Q.abs (y.seq n)) ≤ Q.invNat k
  rw [Q.abs_mul, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.abs_neg (a : Real) : Real.abs (-a) = Real.abs a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (Q.abs (-x.seq n) - Q.abs (x.seq n)) ≤ Q.invNat k
  rw [Q.abs_neg, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.abs_zero : Real.abs 0 = 0 := by
  apply Quotient.sound; intro k; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (Q.abs 0 - 0) ≤ Q.invNat k
  rw [Q.abs_zero, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.abs_sub_comm (a b : Real) : Real.abs (a - b) = Real.abs (b - a) := by
  rw [← Real.abs_neg (a - b), Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]; rfl

theorem Real.abs_sub_le (a b c : Real) : Real.abs (a - c) ≤ Real.abs (a - b) + Real.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc (-b),
        Real.add_comm (-b) b, Real.add_neg_cancel, Real.zero_add]
  rw [h]; exact Real.abs_add_le _ _

theorem Real.abs_of_nonneg {a : Real} (h : (0 : Real) ≤ a) : Real.abs a = a := by
  apply Real.le_antisymm
  · rw [Real.abs_le_iff]; exact ⟨Real.le_trans (Real.neg_le_neg h) (by
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h0]; exact h), Real.le_refl a⟩
  · exact Real.le_abs_self a

theorem Real.abs_eq_zero {a : Real} (h : Real.abs a = 0) : a = 0 := by
  have hle : Real.abs a ≤ 0 := h ▸ Real.le_refl 0
  have ⟨h1, h2⟩ := Real.abs_le_iff.mp hle
  have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
  rw [h0] at h1
  exact Real.le_antisymm h2 h1

theorem Real.dense_Q (a : Real) (k : Nat) : ∃ q : Q, Real.abs (a - Real.ofQ q) ≤ Real.ofQ (Q.invNat k) := by
  induction a using Quotient.ind with | _ x =>
  obtain ⟨N, hN⟩ := x.hcauchy k
  refine ⟨x.seq N, ?_⟩
  rw [Real.abs_le_iff]
  constructor
  · intro j; refine ⟨N, fun n hn => ?_⟩
    change -(Q.invNat k) ≤ (x.seq n - x.seq N) + Q.invNat j
    have h1 := (Q.abs_le_iff.mp (hN n N hn (Nat.le_refl N))).1
    exact Q.le_trans h1 (by have := Q.add_le_add_right (Q.invNat_pos j).1 (x.seq n - x.seq N); rw [Q.zero_add, Q.add_comm] at this; exact this)
  · intro j; refine ⟨N, fun n hn => ?_⟩
    change x.seq n - x.seq N ≤ Q.invNat k + Q.invNat j
    have h1 := (Q.abs_le_iff.mp (hN n N hn (Nat.le_refl N))).2
    exact Q.le_trans h1 (by have := Q.add_le_add_right (Q.invNat_pos j).1 (Q.invNat k); rw [Q.zero_add, Q.add_comm] at this; exact this)

theorem Real.invNat_pos (k : Nat) : (0 : Real) < Real.ofQ (Q.invNat k) := by
  constructor
  · exact Real.ofQ_le (Q.invNat_pos k).1
  · intro h
    have heq : RCauchy.equiv (RCauchy.const 0) (RCauchy.const (Q.invNat k)) := Quotient.exact h
    obtain ⟨N, hN⟩ := heq (2 * k + 1)
    have h1 := hN N (Nat.le_refl N)
    change Q.abs (0 - Q.invNat k) ≤ Q.invNat (2 * k + 1) at h1
    have h2 : Q.abs (0 - Q.invNat k) = Q.invNat k := by
      rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg, Q.abs_of_nonneg (Q.invNat_pos k).1]
    rw [h2] at h1
    change QRaw.le ⟨1, k + 1, _⟩ ⟨1, 2 * k + 2, _⟩ at h1; unfold QRaw.le at h1; dsimp only at h1; omega

theorem Real.exists_invNat_lt {ε : Real} (hε : (0 : Real) < ε) : ∃ k : Nat, Real.ofQ (Q.invNat k) < ε := by
  induction ε using Quotient.ind with | _ x =>
  have hne : ¬ RCauchy.equiv (RCauchy.const 0) x := fun h => hε.2 (Quotient.sound h)
  have hex : ∃ k0 : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ Q.invNat k0 ≤ Q.abs (x.seq n) := by
    exact Classical.byContradiction fun h1 => hne fun k =>
      Classical.byContradiction fun h2 => h1 ⟨k, fun N =>
        Classical.byContradiction fun h3 => h2 ⟨N, fun n hn => by
          change Q.abs (0 - x.seq n) ≤ Q.invNat k
          rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg]
          match Q.le_total (Q.abs (x.seq n)) (Q.invNat k) with
          | Or.inl hl => exact hl
          | Or.inr hr => exact False.elim (h3 ⟨n, hn, hr⟩)⟩⟩
  obtain ⟨k0, hk0⟩ := hex
  obtain ⟨N0, hN0⟩ := x.hcauchy (4 * k0 + 3)
  obtain ⟨N1, hN1⟩ := hε.1 (4 * k0 + 3)
  obtain ⟨n0, hn0, hx0⟩ := hk0 (max N0 N1)
  have hpos_x : Q.invNat (2 * k0 + 1) ≤ x.seq n0 := by
    have hnn := hN1 n0 (Nat.le_trans (Nat.le_max_right _ _) hn0)
    change (0 : Q) ≤ x.seq n0 + Q.invNat (4 * k0 + 3) at hnn
    by_cases hs : (0 : Q) ≤ x.seq n0
    · rw [Q.abs_of_nonneg hs] at hx0; exact Q.le_trans (Q.invNat_le_invNat (by omega)) hx0
    · have hneg : x.seq n0 ≤ 0 := match Q.le_total (x.seq n0) 0 with | Or.inl h => h | Or.inr h => False.elim (hs h)
      have habs : Q.abs (x.seq n0) = -x.seq n0 := by
        have hnn_neg : (0 : Q) ≤ -x.seq n0 := by
          have h1 := Q.neg_le_neg hneg
          have h0 : -(0 : Q) = 0 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; simp
          rw [h0] at h1; exact h1
        rw [← Q.abs_neg, Q.abs_of_nonneg hnn_neg]
      rw [habs] at hx0
      have h1 := Q.add_le_add_right hnn (-x.seq n0)
      rw [Q.zero_add, Q.add_comm (x.seq n0), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
      have h2 := Q.le_trans hx0 h1
      change QRaw.le ⟨1, k0 + 1, _⟩ ⟨1, 4 * k0 + 4, _⟩ at h2; unfold QRaw.le at h2; dsimp only at h2; omega
  have hle4 : Real.ofQ (Q.invNat (4 * k0 + 3)) ≤ Quotient.mk RCauchy.setoid x := by
    intro j; refine ⟨max N0 N1, fun n hn => ?_⟩
    change Q.invNat (4 * k0 + 3) ≤ x.seq n + Q.invNat j
    have hd := (Q.abs_le_iff.mp (hN0 n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn))).2
    have h1 := Q.add_le_add_right hd (x.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(x.seq n)), Q.add_neg_cancel, Q.add_zero] at h1
    have h2 := Q.le_trans hpos_x h1
    have hhalf : Q.invNat (4 * k0 + 3) + Q.invNat (4 * k0 + 3) = Q.invNat (2 * k0 + 1) := by
      have h' := Q.invNat_half (2 * k0 + 1)
      have heq : 2 * (2 * k0 + 1) + 1 = 4 * k0 + 3 := by omega
      rw [heq] at h'; exact h'
    rw [← hhalf] at h2
    have h3 := Q.add_le_add_right h2 (-(Q.invNat (4 * k0 + 3)))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_comm (Q.invNat (4 * k0 + 3)), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
    exact Q.le_trans h3 (by have := Q.add_le_add_right (Q.invNat_pos j).1 (x.seq n); rw [Q.zero_add, Q.add_comm] at this; exact this)
  have hlt8 : Real.ofQ (Q.invNat (8 * k0 + 7)) < Real.ofQ (Q.invNat (4 * k0 + 3)) := by
    constructor
    · exact Real.ofQ_le (Q.invNat_le_invNat (by omega))
    · intro heq
      have hq : RCauchy.equiv (RCauchy.const (Q.invNat (8 * k0 + 7))) (RCauchy.const (Q.invNat (4 * k0 + 3))) := Quotient.exact heq
      obtain ⟨N2, hN2⟩ := hq (16 * k0 + 15)
      have hm := hN2 N2 (Nat.le_refl N2)
      change Q.abs (Q.invNat (8 * k0 + 7) - Q.invNat (4 * k0 + 3)) ≤ Q.invNat (16 * k0 + 15) at hm
      have hdiff : Q.invNat (4 * k0 + 3) - Q.invNat (8 * k0 + 7) = Q.invNat (8 * k0 + 7) := by
        have hhalf : Q.invNat (8 * k0 + 7) + Q.invNat (8 * k0 + 7) = Q.invNat (4 * k0 + 3) := by
          have h' := Q.invNat_half (4 * k0 + 3)
          have heq' : 2 * (4 * k0 + 3) + 1 = 8 * k0 + 7 := by omega
          rw [heq'] at h'; exact h'
        rw [← hhalf, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [Q.abs_sub_comm, hdiff, Q.abs_of_nonneg (Q.invNat_pos _).1] at hm
      change QRaw.le ⟨1, 8 * k0 + 8, _⟩ ⟨1, 16 * k0 + 16, _⟩ at hm; unfold QRaw.le at hm; dsimp only at hm; omega
  exact ⟨8 * k0 + 7, Real.lt_of_lt_of_le hlt8 hle4⟩

theorem Real.ofQ_lt_of_lt {p q : Q} (h : p < q) : Real.ofQ p < Real.ofQ q := by
  refine ⟨Real.ofQ_le h.1, fun heq => ?_⟩
  have hqp : (0 : Q) < q - p := by
    constructor
    · have := Q.add_le_add_right h.1 (-p); rw [Q.add_neg_cancel] at this; exact this
    · intro h0
      have h1 := congrArg (fun x => x + p) h0
      rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-p), Q.add_neg_cancel, Q.add_zero] at h1
      exact h.2 h1
  obtain ⟨k, hk⟩ := Q.exists_invNat_lt hqp
  have hq : RCauchy.equiv (RCauchy.const p) (RCauchy.const q) := Quotient.exact heq
  obtain ⟨N, hN⟩ := hq k
  have hm := hN N (Nat.le_refl N)
  change Q.abs (p - q) ≤ Q.invNat k at hm
  rw [Q.abs_sub_comm, Q.abs_of_nonneg hqp.1] at hm
  exact hk.2 (Q.le_antisymm hk.1 hm)

theorem Real.ofQ_le_iff {p q : Q} : Real.ofQ p ≤ Real.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    match Q.le_total p q with
    | Or.inl hpq => exact hpq
    | Or.inr hqp =>
      by_cases heq : p = q
      · rw [heq]; exact Q.le_refl q
      · exact False.elim (Real.not_le_of_lt (Real.ofQ_lt_of_lt ⟨hqp, fun h' => heq h'.symm⟩) h)
  · exact Real.ofQ_le

theorem Real.complete {u : Nat → Real}
    (hc : ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs (u m - u n) ≤ ε) :
    ∃ L : Real, ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Real.abs (u n - L) ≤ ε := by
  let q : Nat → Q := fun n => Classical.choose (Real.dense_Q (u n) n)
  have hq : ∀ n : Nat, Real.abs (u n - Real.ofQ (q n)) ≤ Real.ofQ (Q.invNat n) :=
    fun n => Classical.choose_spec (Real.dense_Q (u n) n)
  let x : RCauchy := ⟨q, fun k => by
    obtain ⟨N1, hN1⟩ := hc (Real.ofQ (Q.invNat (2 * k + 1))) (Real.invNat_pos (2 * k + 1))
    refine ⟨max N1 (4 * k + 3), fun m n hm hn => ?_⟩
    rw [← Real.ofQ_le_iff]
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : 4 * k + 3 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : 4 * k + 3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have htri : Real.abs (Real.ofQ (q m) - Real.ofQ (q n)) ≤
        Real.abs (Real.ofQ (q m) - u m) + (Real.abs (u m - u n) + Real.abs (u n - Real.ofQ (q n))) :=
      Real.le_trans (Real.abs_sub_le (Real.ofQ (q m)) (u m) (Real.ofQ (q n)))
        (Real.add_le_add (Real.le_refl _) (Real.abs_sub_le (u m) (u n) (Real.ofQ (q n))))
    have habs_eq : Real.ofQ (Q.abs (q m - q n)) = Real.abs (Real.ofQ (q m) - Real.ofQ (q n)) := by
      apply Quotient.sound; intro j; refine ⟨0, fun _ _ => ?_⟩
      change Q.abs (Q.abs (q m - q n) - Q.abs (q m - q n)) ≤ Q.invNat j
      rw [Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos j).1
    rw [habs_eq]
    have b1 : Real.abs (Real.ofQ (q m) - u m) ≤ Real.ofQ (Q.invNat (4 * k + 3)) := by
      rw [Real.abs_sub_comm]; exact Real.le_trans (hq m) (Real.ofQ_le (Q.invNat_le_invNat hm2))
    have b2 : Real.abs (u m - u n) ≤ Real.ofQ (Q.invNat (2 * k + 1)) := hN1 m n hm1 hn1
    have b3 : Real.abs (u n - Real.ofQ (q n)) ≤ Real.ofQ (Q.invNat (4 * k + 3)) :=
      Real.le_trans (hq n) (Real.ofQ_le (Q.invNat_le_invNat hn2))
    have hsum : Real.ofQ (Q.invNat (4 * k + 3)) + (Real.ofQ (Q.invNat (2 * k + 1)) + Real.ofQ (Q.invNat (4 * k + 3))) =
        Real.ofQ (Q.invNat k) := by
      rw [← Real.ofQ_add, ← Real.ofQ_add, Q.add_comm (Q.invNat (2 * k + 1)), ← Q.add_assoc]
      have h4 : Q.invNat (4 * k + 3) + Q.invNat (4 * k + 3) = Q.invNat (2 * k + 1) := by
        have h' := Q.invNat_half (2 * k + 1)
        have heq : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
        rw [heq] at h'; exact h'
      rw [h4, Q.invNat_half]
    rw [← hsum]
    exact Real.le_trans htri (Real.add_le_add b1 (Real.add_le_add b2 b3))⟩
  let L : Real := Quotient.mk RCauchy.setoid x
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := Real.exists_invNat_lt hε
  obtain ⟨N1, hN1⟩ := x.hcauchy (2 * k + 1)
  refine ⟨max N1 (2 * k + 1), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : 2 * k + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : Real.abs (u n - Real.ofQ (q n)) ≤ Real.ofQ (Q.invNat (2 * k + 1)) :=
    Real.le_trans (hq n) (Real.ofQ_le (Q.invNat_le_invNat hn2))
  have h2 : Real.abs (Real.ofQ (q n) - L) ≤ Real.ofQ (Q.invNat (2 * k + 1)) := by
    rw [Real.abs_le_iff]; constructor
    · intro j; refine ⟨N1, fun m hm => ?_⟩
      change -(Q.invNat (2 * k + 1)) ≤ (q n - q m) + Q.invNat j
      have hd := (Q.abs_le_iff.mp (hN1 n m hn1 hm)).1
      exact Q.le_trans hd (by have := Q.add_le_add_right (Q.invNat_pos j).1 (q n - q m); rw [Q.zero_add, Q.add_comm] at this; exact this)
    · intro j; refine ⟨N1, fun m hm => ?_⟩
      change q n - q m ≤ Q.invNat (2 * k + 1) + Q.invNat j
      have hd := (Q.abs_le_iff.mp (hN1 n m hn1 hm)).2
      exact Q.le_trans hd (by have := Q.add_le_add_right (Q.invNat_pos j).1 (Q.invNat (2 * k + 1)); rw [Q.zero_add, Q.add_comm] at this; exact this)
  have htri := Real.le_trans (Real.abs_sub_le (u n) (Real.ofQ (q n)) L) (Real.add_le_add h1 h2)
  rw [← Real.ofQ_add, Q.invNat_half] at htri
  exact Real.le_trans htri hk.1

def Real.pow (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => Real.pow x n * x

instance : HPow Real Nat Real := ⟨Real.pow⟩

theorem Real.mul_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a * b := by
  refine ⟨Real.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 : a * b * Real.inv b = 0 := by rw [← h0, Real.zero_mul]
  rw [Real.mul_assoc, Real.mul_inv_cancel (fun hb0 => hb.2 hb0.symm), Real.mul_one] at h1
  exact ha.2 h1.symm

theorem Real.inv_pos {a : Real} (ha : (0 : Real) < a) : (0 : Real) < Real.inv a := by
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  match Real.le_total (0 : Real) (Real.inv a) with
  | Or.inl hle =>
    refine ⟨hle, fun h0 => ?_⟩
    have := Real.mul_inv_cancel ha0
    rw [← h0, Real.mul_zero] at this
    exact Real.zero_lt_one.2 this
  | Or.inr hle =>
    have hnn : (0 : Real) ≤ -Real.inv a := by
      have h1 := Real.neg_le_neg hle
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rwa [h0] at h1
    have hprod := Real.mul_nonneg ha.1 hnn
    rw [Real.mul_neg, Real.mul_inv_cancel ha0] at hprod
    have h1 := Real.add_le_add_right hprod 1
    rw [Real.zero_add, Real.add_comm (-1), Real.add_neg_cancel] at h1
    exact False.elim (Real.not_le_of_lt Real.zero_lt_one h1)

theorem Real.div_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a / b :=
  Real.mul_pos ha (Real.inv_pos hb)

theorem Real.two_pos : (0 : Real) < (2 : Real) := by
  have h2 : (2 : Real) = (1 : Real) + 1 := by
    apply Quotient.sound; intro k; refine ⟨0, fun _ _ => ?_⟩
    change Q.abs ((2 : Q) - ((1 : Q) + 1)) ≤ Q.invNat k
    have : (2 : Q) = (1 : Q) + 1 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp
    rw [this, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1
  rw [h2]
  exact Real.lt_of_lt_of_le Real.zero_lt_one (by have := Real.add_le_add_right Real.zero_lt_one.1 1; rw [Real.zero_add] at this; exact this)

theorem Real.add_lt_add_right {a b : Real} (h : a < b) (c : Real) : a + c < b + c := by
  refine ⟨Real.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (fun x => x + -c) heq
  rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem Real.sub_pos_of_lt {a b : Real} (h : a < b) : (0 : Real) < b - a := by
  have := Real.add_lt_add_right h (-a); rw [Real.add_neg_cancel] at this; exact this

theorem Real.lt_of_sub_pos {a b : Real} (h : (0 : Real) < b - a) : a < b := by
  have := Real.add_lt_add_right h a
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-a), Real.add_neg_cancel, Real.add_zero] at this
  exact this

theorem Real.archimedean (a : Real) : ∃ N : Nat, a ≤ Real.ofNat N := by
  obtain ⟨q, hq⟩ := Real.dense_Q a 0
  obtain ⟨N, hN⟩ := Q.archimedean q
  refine ⟨N + 1, ?_⟩
  have h1 := (Real.abs_le_iff.mp hq).2
  have h2 := Real.add_le_add_right h1 (Real.ofQ q)
  rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-Real.ofQ q), Real.add_neg_cancel, Real.add_zero] at h2
  have h3 : Real.ofQ (Q.invNat 0) + Real.ofQ q ≤ Real.ofNat (N + 1) := by
    rw [← Real.ofQ_add]
    apply Real.ofQ_le
    have hsum : Q.invNat 0 + Q.ofNat N = Q.ofNat (N + 1) := by
      apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only; simp only [Int.natCast_mul]; grind
    rw [← hsum, Q.add_comm (Q.invNat 0), Q.add_comm (Q.invNat 0)]
    exact Q.add_le_add_right hN _
  exact Real.le_trans h2 h3

theorem Real.two_pow_ge (n : Nat) : Real.ofNat (n + 1) ≤ (2 : Real) ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ n ih =>
    have h1 : (2 : Real) ^ (n + 1) = (2 : Real) ^ n * 2 := rfl
    rw [h1]
    have h2 : Real.ofNat (n + 1) * 2 ≤ (2 : Real) ^ n * 2 :=
      Real.mul_le_mul_of_nonneg_right ih Real.two_pos.1
    have h3 : Real.ofNat (n + 2) ≤ Real.ofNat (n + 1) * 2 := by
      have : Real.ofNat (n + 1) * 2 = Real.ofNat (2 * n + 2) := by
        apply Quotient.sound; intro k; refine ⟨0, fun _ _ => ?_⟩
        change Q.abs (Q.ofNat (n + 1) * Q.ofNat 2 - Q.ofNat (2 * n + 2)) ≤ Q.invNat k
        have heq : Q.ofNat (n + 1) * Q.ofNat 2 = Q.ofNat (2 * n + 2) := by
          apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; dsimp only; simp only [Int.natCast_mul]; grind
        rw [heq, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1
      rw [this]; exact Real.ofQ_le (Q.ofNat_le_ofNat (by omega))
    exact Real.le_trans h3 h2

theorem Real.pow_pos {x : Real} (hx : (0 : Real) < x) (n : Nat) : (0 : Real) < x ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one
  | succ n ih => exact Real.mul_pos ih hx

theorem Real.pow_nonneg {x : Real} (hx : (0 : Real) ≤ x) (n : Nat) : (0 : Real) ≤ x ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one.1
  | succ n ih => exact Real.mul_nonneg ih hx

theorem Real.div_def (a b : Real) : a / b = a * Real.inv b := rfl

theorem Real.one_add_one : (1 : Real) + 1 = 2 := by
  apply Quotient.sound; intro k; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (((1 : Q) + 1) - (2 : Q)) ≤ Q.invNat k
  have : (1 : Q) + 1 = 2 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp
  rw [this, Q.sub_self, Q.abs_zero]; exact (Q.invNat_pos k).1

theorem Real.half_add_half (x : Real) : x / 2 + x / 2 = x := by
  rw [Real.div_def, ← Real.add_mul, ← Real.mul_one x]
  conv => lhs; arg 1; rw [← Real.mul_add]
  rw [Real.one_add_one, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]

theorem Real.div_two_pow_small {L ε : Real} (_hL : (0 : Real) ≤ L) (hε : (0 : Real) < ε) :
    ∃ n : Nat, L / ((2 : Real) ^ n) ≤ ε := by
  obtain ⟨N, hN⟩ := Real.archimedean (L / ε)
  refine ⟨N, ?_⟩
  have h2pos : (0 : Real) < (2 : Real) ^ N := Real.pow_pos Real.two_pos N
  have h1 : L / ε ≤ (2 : Real) ^ N := Real.le_trans hN (Real.le_trans (Real.ofQ_le (Q.ofNat_le_ofNat (by omega))) (Real.two_pow_ge N))
  have h2 := Real.mul_le_mul_of_nonneg_right h1 hε.1
  have hcancel : L / ε * ε = L := by
    rw [Real.div_def, Real.mul_assoc, Real.mul_comm (Real.inv ε) ε, Real.mul_inv_cancel (fun h => hε.2 h.symm), Real.mul_one]
  rw [hcancel] at h2
  have h3 := Real.mul_le_mul_of_nonneg_right h2 (Real.inv_pos h2pos).1
  have hcancel2 : (2 : Real) ^ N * ε * Real.inv ((2 : Real) ^ N) = ε := by
    rw [Real.mul_comm ((2 : Real) ^ N) ε, Real.mul_assoc, Real.mul_inv_cancel (fun h => h2pos.2 h.symm), Real.mul_one]
  rw [hcancel2] at h3; exact h3

theorem Real.nested_intervals {a b : Nat → Real}
    (ha_mono : ∀ n, a n ≤ a (n + 1))
    (hb_mono : ∀ n, b (n + 1) ≤ b n)
    (hab : ∀ n, a n ≤ b n)
    (hlen : ∀ n, b n - a n ≤ (b 0 - a 0) / ((2 : Real) ^ n)) :
    ∃ c : Real, ∀ n : Nat, a n ≤ c ∧ c ≤ b n := by
  have ha_le : ∀ m n : Nat, m ≤ n → a m ≤ a n := fun m n hmn => by
    induction hmn with
    | refl => exact Real.le_refl _
    | step _ ih => exact Real.le_trans ih (ha_mono _)
  have hb_le : ∀ m n : Nat, m ≤ n → b n ≤ b m := fun m n hmn => by
    induction hmn with
    | refl => exact Real.le_refl _
    | step _ ih => exact Real.le_trans (hb_mono _) ih
  have hL0 : (0 : Real) ≤ b 0 - a 0 := by
    have := Real.add_le_add_right (hab 0) (-a 0); rw [Real.add_neg_cancel] at this; exact this
  have hcauchy : ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs (a m - a n) ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := Real.div_two_pow_small hL0 hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbound : ∀ p q : Nat, N ≤ p → p ≤ q → a q - a p ≤ ε := fun p q hNp hpq => by
      have h1 : a q ≤ b N := Real.le_trans (hab q) (hb_le N q (Nat.le_trans hNp hpq))
      have h2 : a N ≤ a p := ha_le N p hNp
      have h3 : a q - a p ≤ b N - a N := Real.add_le_add h1 (Real.neg_le_neg h2)
      exact Real.le_trans h3 (Real.le_trans (hlen N) hN)
    by_cases hmn : m ≤ n
    · rw [Real.abs_sub_comm, Real.abs_of_nonneg (by have := Real.add_le_add_right (ha_le m n hmn) (-a m); rw [Real.add_neg_cancel] at this; exact this)]
      exact hbound m n hm hmn
    · have hnm : n ≤ m := by omega
      rw [Real.abs_of_nonneg (by have := Real.add_le_add_right (ha_le n m hnm) (-a n); rw [Real.add_neg_cancel] at this; exact this)]
      exact hbound n m hn hnm
  obtain ⟨c, hc⟩ := Real.complete hcauchy
  refine ⟨c, fun n => ⟨?_, ?_⟩⟩
  · exact Classical.byContradiction fun hnot => by
      have hlt : c < a n := Real.lt_of_not_le hnot
      have hε : (0 : Real) < (a n - c) / 2 := Real.div_pos (Real.sub_pos_of_lt hlt) Real.two_pos
      obtain ⟨N, hN⟩ := hc _ hε
      let m := max n N
      have hm := (Real.abs_le_iff.mp (hN m (Nat.le_max_right _ _))).2
      have hle := Real.le_trans (Real.add_le_add_right (ha_le n m (Nat.le_max_left _ _)) (-c)) hm
      have hhalf : (a n - c) / 2 < a n - c := by
        have hlt2 := Real.add_lt_add_right hε ((a n - c) / 2)
        rw [Real.zero_add, Real.half_add_half] at hlt2; exact hlt2
      exact Real.not_le_of_lt hhalf hle
  · exact Classical.byContradiction fun hnot => by
      have hlt : b n < c := Real.lt_of_not_le hnot
      have hε : (0 : Real) < (c - b n) / 2 := Real.div_pos (Real.sub_pos_of_lt hlt) Real.two_pos
      obtain ⟨N, hN⟩ := hc _ hε
      let m := max n N
      have hm := (Real.abs_le_iff.mp (by rw [Real.abs_sub_comm]; exact hN m (Nat.le_max_right _ _))).2
      have hbm : a m ≤ b n := Real.le_trans (hab m) (hb_le n m (Nat.le_max_left _ _))
      have hle : c - b n ≤ (c - b n) / 2 := Real.le_trans (Real.add_le_add (Real.le_refl c) (Real.neg_le_neg hbm)) hm
      have hhalf : (c - b n) / 2 < c - b n := by
        have hlt2 := Real.add_lt_add_right hε ((c - b n) / 2)
        rw [Real.zero_add, Real.half_add_half] at hlt2; exact hlt2
      exact Real.not_le_of_lt hhalf hle

def ContinuousOnReal (f : Real → Real) (a b : Real) : Prop :=
  ∀ x : Real, a ≤ x → x ≤ b → ∀ ε : Real, (0 : Real) < ε →
    ∃ δ : Real, (0 : Real) < δ ∧ ∀ y : Real, a ≤ y → y ≤ b → Real.abs (y - x) ≤ δ → Real.abs (f y - f x) ≤ ε

theorem Real.ivt {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hcont : ContinuousOnReal f a b) (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ c : Real, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  open Classical in
  let step : Real × Real → Real × Real := fun p =>
    let m := (p.1 + p.2) / 2
    if f m ≤ 0 then (m, p.2) else (p.1, m)
  let seq : Nat → Real × Real := fun n => Nat.rec (a, b) (fun _ p => step p) n
  have hmid_le : ∀ x y : Real, x ≤ y → x ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ y := fun x y hxy => by
    have hself : ∀ u : Real, (u + u) / 2 = u := fun u => by
      rw [Real.div_def, ← Real.mul_one u]
      conv => lhs; arg 1; rw [← Real.mul_add]
      rw [Real.one_add_one, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
    constructor
    · conv => lhs; rw [← hself x]
      rw [Real.div_def, Real.div_def]
      exact Real.mul_le_mul_of_nonneg_right (Real.add_le_add (Real.le_refl x) hxy) (Real.inv_pos Real.two_pos).1
    · conv => rhs; rw [← hself y]
      rw [Real.div_def, Real.div_def]
      exact Real.mul_le_mul_of_nonneg_right (Real.add_le_add hxy (Real.le_refl y)) (Real.inv_pos Real.two_pos).1
  have hinv : ∀ n : Nat, (seq n).1 ≤ (seq n).2 ∧ f (seq n).1 ≤ 0 ∧ 0 ≤ f (seq n).2 ∧
      (seq n).2 - (seq n).1 = (b - a) / ((2 : Real) ^ n) := by
    intro n; induction n with
    | zero =>
      refine ⟨hab, ha, hb, ?_⟩
      change b - a = (b - a) / 1
      rw [Real.div_def]
      have hinv1 : Real.inv 1 = 1 := by
        have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
      rw [hinv1, Real.mul_one]
    | succ n ih =>
      obtain ⟨hle, hfa, hfb, hlen⟩ := ih
      change (step (seq n)).1 ≤ (step (seq n)).2 ∧ f (step (seq n)).1 ≤ 0 ∧ 0 ≤ f (step (seq n)).2 ∧
        (step (seq n)).2 - (step (seq n)).1 = (b - a) / ((2 : Real) ^ (n + 1))
      unfold step
      obtain ⟨hm1, hm2⟩ := hmid_le (seq n).1 (seq n).2 hle
      have hlen_half : ∀ u v : Real, (v - (u + v) / 2 = (v - u) / 2) ∧ ((u + v) / 2 - u = (v - u) / 2) := fun u v => by
        constructor
        · rw [Real.div_def, Real.div_def, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.neg_add, Real.add_mul, Real.neg_mul]
          have hv : v = v * Real.inv 2 + v * Real.inv 2 := (Real.half_add_half v).symm
          conv => lhs; arg 1; rw [hv]
          rw [Real.add_comm (-(u * Real.inv 2)), Real.add_assoc, ← Real.add_assoc (v * Real.inv 2) (-(v * Real.inv 2)),
              Real.add_neg_cancel, Real.zero_add, Real.add_comm]
        · rw [Real.div_def, Real.div_def, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.add_mul, Real.neg_mul]
          have hu : u = u * Real.inv 2 + u * Real.inv 2 := (Real.half_add_half u).symm
          conv => lhs; arg 2; arg 1; rw [hu]
          rw [Real.neg_add, Real.add_comm (u * Real.inv 2), Real.add_assoc, ← Real.add_assoc (u * Real.inv 2),
              Real.add_neg_cancel, Real.zero_add]
      have hdiv2 : ((b - a) / (2 : Real) ^ n) / 2 = (b - a) / (2 : Real) ^ (n + 1) := by
        rw [Real.div_def, Real.div_def, Real.div_def, Real.mul_assoc]
        have hinv_mul : Real.inv ((2 : Real) ^ n) * Real.inv 2 = Real.inv ((2 : Real) ^ (n + 1)) := by
          have hpos1 := Real.pow_pos Real.two_pos n
          have hpos2 := Real.two_pos
          have hpos3 := Real.pow_pos Real.two_pos (n + 1)
          have h1 : (2 : Real) ^ (n + 1) * (Real.inv ((2 : Real) ^ n) * Real.inv 2) = 1 := by
            change ((2 : Real) ^ n * 2) * (Real.inv ((2 : Real) ^ n) * Real.inv 2) = 1
            rw [Real.mul_assoc, ← Real.mul_assoc 2, Real.mul_comm 2 (Real.inv _), Real.mul_assoc (Real.inv _),
                Real.mul_inv_cancel (fun h => hpos2.2 h.symm), Real.mul_one,
                Real.mul_inv_cancel (fun h => hpos1.2 h.symm)]
          calc Real.inv ((2 : Real) ^ n) * Real.inv 2
              = 1 * (Real.inv ((2 : Real) ^ n) * Real.inv 2) := (Real.one_mul _).symm
            _ = (Real.inv ((2 : Real) ^ (n + 1)) * (2 : Real) ^ (n + 1)) * (Real.inv ((2 : Real) ^ n) * Real.inv 2) := by
                rw [Real.mul_comm (Real.inv ((2 : Real) ^ (n + 1))), Real.mul_inv_cancel (fun h => hpos3.2 h.symm)]
            _ = Real.inv ((2 : Real) ^ (n + 1)) * ((2 : Real) ^ (n + 1) * (Real.inv ((2 : Real) ^ n) * Real.inv 2)) := Real.mul_assoc _ _ _
            _ = Real.inv ((2 : Real) ^ (n + 1)) * 1 := by rw [h1]
            _ = Real.inv ((2 : Real) ^ (n + 1)) := Real.mul_one _
        rw [hinv_mul]
      dsimp only
      split
      · rename_i hfm
        refine ⟨hm2, hfm, hfb, ?_⟩
        rw [(hlen_half _ _).1, hlen, hdiv2]
      · rename_i hfm
        have hfm' : 0 ≤ f (((seq n).1 + (seq n).2) / 2) := (Real.lt_of_not_le hfm).1
        refine ⟨hm1, hfa, hfm', ?_⟩
        rw [(hlen_half _ _).2, hlen, hdiv2]
  have ha_mono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 := fun n => by
    change (seq n).1 ≤ (step (seq n)).1; unfold step
    by_cases hfm : f (((seq n).1 + (seq n).2) / 2) ≤ 0
    · simp only [hfm, ↓reduceIte]; exact (hmid_le _ _ (hinv n).1).1
    · simp only [hfm, ↓reduceIte]; exact Real.le_refl _
  have hb_mono : ∀ n, (seq (n + 1)).2 ≤ (seq n).2 := fun n => by
    change (step (seq n)).2 ≤ (seq n).2; unfold step
    by_cases hfm : f (((seq n).1 + (seq n).2) / 2) ≤ 0
    · simp only [hfm, ↓reduceIte]; exact Real.le_refl _
    · simp only [hfm, ↓reduceIte]; exact (hmid_le _ _ (hinv n).1).2
  obtain ⟨c, hc⟩ := Real.nested_intervals ha_mono hb_mono (fun n => (hinv n).1) (fun n => by rw [(hinv n).2.2.2]; exact Real.le_refl _)
  have hac : a ≤ c := (hc 0).1
  have hcb : c ≤ b := (hc 0).2
  refine ⟨c, hac, hcb, ?_⟩
  exact Classical.byContradiction fun hne => by
    have habs_pos : (0 : Real) < Real.abs (f c) := ⟨Real.abs_nonneg _, fun h0 => hne (Real.abs_eq_zero h0.symm)⟩
    have hε : (0 : Real) < Real.abs (f c) / 2 := Real.div_pos habs_pos Real.two_pos
    obtain ⟨δ, hδ, hcont_c⟩ := hcont c hac hcb _ hε
    obtain ⟨N, hN⟩ := Real.div_two_pow_small (by have := Real.add_le_add_right hab (-a); rw [Real.add_neg_cancel] at this; exact this) hδ
    have hlenN : (seq N).2 - (seq N).1 ≤ δ := by rw [(hinv N).2.2.2]; exact hN
    have han_le : a ≤ (seq N).1 := by
      have : ∀ k, (seq 0).1 ≤ (seq k).1 := fun k => by induction k with | zero => exact Real.le_refl _ | succ k ih => exact Real.le_trans ih (ha_mono k)
      exact this N
    have hbn_le : (seq N).2 ≤ b := by
      have : ∀ k, (seq k).2 ≤ (seq 0).2 := fun k => by induction k with | zero => exact Real.le_refl _ | succ k ih => exact Real.le_trans (hb_mono k) ih
      exact this N
    have hda : Real.abs ((seq N).1 - c) ≤ δ := by
      rw [Real.abs_sub_comm, Real.abs_of_nonneg (by have := Real.add_le_add_right (hc N).1 (-(seq N).1); rw [Real.add_neg_cancel] at this; exact this)]
      exact Real.le_trans (Real.add_le_add_right (hc N).2 (-(seq N).1)) hlenN
    have hdb : Real.abs ((seq N).2 - c) ≤ δ := by
      rw [Real.abs_of_nonneg (by have := Real.add_le_add_right (hc N).2 (-c); rw [Real.add_neg_cancel] at this; exact this)]
      exact Real.le_trans (Real.add_le_add (Real.le_refl _) (Real.neg_le_neg (hc N).1)) hlenN
    have hfa_c := hcont_c (seq N).1 han_le (Real.le_trans (hc N).1 hcb) hda
    have hfb_c := hcont_c (seq N).2 (Real.le_trans hac (hc N).2) hbn_le hdb
    match Real.le_total (0 : Real) (f c) with
    | Or.inl hfc_nn =>
      have hfc_eq : Real.abs (f c) = f c := Real.abs_of_nonneg hfc_nn
      have h1 := (Real.abs_le_iff.mp (by rw [Real.abs_sub_comm]; exact hfa_c)).2
      rw [hfc_eq] at h1
      have h2 : f c ≤ f c / 2 := Real.le_trans (by
        have := Real.add_le_add (Real.le_refl (f c)) (Real.neg_le_neg (hinv N).2.1)
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [h0, Real.add_zero] at this; exact this) h1
      have hlt : f c / 2 < f c := by
        have hpos_fc : (0 : Real) < f c := hfc_eq ▸ habs_pos
        have h3 := Real.add_lt_add_right (Real.div_pos hpos_fc Real.two_pos) (f c / 2)
        rw [Real.zero_add, Real.half_add_half] at h3; exact h3
      exact Real.not_le_of_lt hlt h2
    | Or.inr hfc_np =>
      have hfc_nn : (0 : Real) ≤ -f c := by
        have h1 := Real.neg_le_neg hfc_np
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h0] at h1
      have hfc_eq : Real.abs (f c) = -f c := by rw [← Real.abs_neg, Real.abs_of_nonneg hfc_nn]
      have h1 := (Real.abs_le_iff.mp hfb_c).2
      rw [hfc_eq] at h1
      have h2 : -f c ≤ (-f c) / 2 := Real.le_trans (by
        have := Real.add_le_add_right (hinv N).2.2.1 (-f c)
        rw [Real.zero_add] at this; exact this) h1
      have hlt : (-f c) / 2 < -f c := by
        have hpos_nfc : (0 : Real) < -f c := hfc_eq ▸ habs_pos
        have h3 := Real.add_lt_add_right (Real.div_pos hpos_nfc Real.two_pos) ((-f c) / 2)
        rw [Real.zero_add, Real.half_add_half] at h3; exact h3
      exact Real.not_le_of_lt hlt h2

theorem Real.exists_sqrt {x : Real} (hx : (0 : Real) ≤ x) : ∃ y : Real, (0 : Real) ≤ y ∧ y * y = x := by
  let b : Real := x + 1
  have hb0 : (0 : Real) ≤ b := Real.le_trans hx (by have := Real.add_le_add_right Real.zero_lt_one.1 x; rw [Real.zero_add, Real.add_comm] at this; exact this)
  have hcont : ContinuousOnReal (fun t => t * t - x) 0 b := fun t ht0 htb ε hε => by
    have hMpos : (0 : Real) < 2 * b + 1 := by
      have h2b : (0 : Real) ≤ 2 * b := Real.mul_nonneg Real.two_pos.1 hb0
      exact Real.lt_of_le_of_lt h2b (by have := Real.add_lt_add_right Real.zero_lt_one (2 * b); rw [Real.zero_add, Real.add_comm] at this; exact this)
    refine ⟨ε / (2 * b + 1), Real.div_pos hε hMpos, fun y hy0 hyb hdy => ?_⟩
    have hdiff : (y * y - x) - (t * t - x) = (y - t) * (y + t) := by
      have hl : (y * y - x) - (t * t - x) = y * y - t * t := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg,
            Real.add_assoc, ← Real.add_assoc (-x), Real.add_comm (-x) (-(t * t)), Real.add_assoc (-(t * t)),
            Real.add_comm (-x) x, Real.add_neg_cancel, Real.add_zero]; rfl
      have hr : (y - t) * (y + t) = y * y - t * t := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.neg_mul,
            Real.mul_comm t y, Real.add_assoc, ← Real.add_assoc (y * t), Real.add_neg_cancel, Real.zero_add]
      rw [hl, hr]
    rw [hdiff, Real.abs_mul]
    have hyt : Real.abs (y + t) ≤ 2 * b + 1 := by
      have hy_nn : (0 : Real) ≤ y + t := Real.le_trans (Real.le_refl 0) (by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add hy0 ht0)
      rw [Real.abs_of_nonneg hy_nn]
      have h2b : y + t ≤ 2 * b := by
        have hbb : b + b = 2 * b := by rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
        rw [← hbb]; exact Real.add_le_add hyb htb
      exact Real.le_trans h2b (by have := Real.add_le_add_right Real.zero_lt_one.1 (2 * b); rw [Real.zero_add, Real.add_comm] at this; exact this)
    have h1 := Real.mul_le_mul_of_nonneg_right hdy (Real.abs_nonneg (y + t))
    have h2 := Real.mul_le_mul_of_nonneg_left hyt (Real.div_pos hε hMpos).1
    have hcancel : ε / (2 * b + 1) * (2 * b + 1) = ε := by
      rw [Real.div_def, Real.mul_assoc, Real.mul_comm (Real.inv _) _, Real.mul_inv_cancel (fun h => hMpos.2 h.symm), Real.mul_one]
    rw [hcancel] at h2
    exact Real.le_trans h1 h2
  have ha : (0 : Real) * 0 - x ≤ 0 := by
    rw [Real.zero_mul, Real.sub_eq_add_neg, Real.zero_add]
    have h1 := Real.neg_le_neg hx
    have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    rwa [h0] at h1
  have hb : (0 : Real) ≤ b * b - x := by
    have hbb : b * b - x = x * x + x + 1 := by
      change (x + 1) * (x + 1) - x = x * x + x + 1
      rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_one, Real.one_mul, Real.sub_eq_add_neg]
      calc x * x + x + (x + 1) + -x
          = x * x + x + (1 + (x + -x)) := by rw [Real.add_assoc (x * x + x), Real.add_comm x 1, Real.add_assoc 1 x]
        _ = x * x + x + 1 := by rw [Real.add_neg_cancel, Real.add_zero]
    rw [hbb]
    have hxx : (0 : Real) ≤ x * x := Real.mul_nonneg hx hx
    have hx1 : (0 : Real) ≤ x * x + x := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add hxx hx
    exact Real.le_trans hx1 (by have := Real.add_le_add_right Real.zero_lt_one.1 (x * x + x); rw [Real.zero_add, Real.add_comm 1 (x * x + x)] at this; exact this)
  obtain ⟨c, hc0, _, hfc⟩ := Real.ivt hb0 hcont ha hb
  refine ⟨c, hc0, ?_⟩
  have h1 := congrArg (fun u => u + x) hfc
  rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-x), Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h1
  exact h1

open Classical in
noncomputable def Real.sqrt (x : Real) : Real :=
  if h : (0 : Real) ≤ x then Classical.choose (Real.exists_sqrt h) else 0

theorem Real.sqrt_nonneg (x : Real) : (0 : Real) ≤ Real.sqrt x := by
  unfold Real.sqrt
  by_cases h : (0 : Real) ≤ x
  · simp only [h, ↓reduceDIte]; exact (Classical.choose_spec (Real.exists_sqrt h)).1
  · simp only [h, ↓reduceDIte]; exact Real.le_refl 0

theorem Real.sqrt_sq {x : Real} (hx : (0 : Real) ≤ x) : Real.sqrt x * Real.sqrt x = x := by
  unfold Real.sqrt; simp only [hx, ↓reduceDIte]; exact (Classical.choose_spec (Real.exists_sqrt hx)).2

theorem Real.sqrt_le_sqrt {x y : Real} (hx : (0 : Real) ≤ x) (hxy : x ≤ y) : Real.sqrt x ≤ Real.sqrt y := by
  have hy : (0 : Real) ≤ y := Real.le_trans hx hxy
  match Real.le_total (Real.sqrt x) (Real.sqrt y) with
  | Or.inl h => exact h
  | Or.inr h =>
    have hsq : Real.sqrt y * Real.sqrt y ≤ Real.sqrt x * Real.sqrt x :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg y))
        (Real.mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg x))
    rw [Real.sqrt_sq hx, Real.sqrt_sq hy] at hsq
    have heq : x = y := Real.le_antisymm hxy hsq
    rw [heq]; exact Real.le_refl _

theorem Real.sqrt_mul {x y : Real} (hx : (0 : Real) ≤ x) (hy : (0 : Real) ≤ y) :
    Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := by
  have hxy : (0 : Real) ≤ x * y := Real.mul_nonneg hx hy
  have hnn : (0 : Real) ≤ Real.sqrt x * Real.sqrt y := Real.mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  have hsq : (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y) = x * y := by
    calc (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y)
        = (Real.sqrt x * Real.sqrt x) * (Real.sqrt y * Real.sqrt y) := by
          rw [Real.mul_assoc, ← Real.mul_assoc (Real.sqrt y), Real.mul_comm (Real.sqrt y) (Real.sqrt x),
              Real.mul_assoc (Real.sqrt x), ← Real.mul_assoc]
      _ = x * y := by rw [Real.sqrt_sq hx, Real.sqrt_sq hy]
  have heq_sq : Real.sqrt (x * y) * Real.sqrt (x * y) = (Real.sqrt x * Real.sqrt y) * (Real.sqrt x * Real.sqrt y) := by
    rw [Real.sqrt_sq hxy, hsq]
  have hdiff : (Real.sqrt (x * y) - Real.sqrt x * Real.sqrt y) * (Real.sqrt (x * y) + Real.sqrt x * Real.sqrt y) = 0 := by
    rw [Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.neg_mul,
        Real.mul_comm (Real.sqrt x * Real.sqrt y) (Real.sqrt (x * y)),
        Real.add_assoc, ← Real.add_assoc (Real.sqrt (x * y) * (Real.sqrt x * Real.sqrt y)),
        Real.add_neg_cancel, Real.zero_add, heq_sq, Real.add_neg_cancel]
  by_cases hsum : Real.sqrt (x * y) + Real.sqrt x * Real.sqrt y = 0
  · have h1 : Real.sqrt (x * y) ≤ 0 := by
      have := Real.add_le_add_right hnn (Real.sqrt (x * y))
      rw [Real.zero_add, Real.add_comm, hsum] at this; exact this
    have h2 : Real.sqrt x * Real.sqrt y ≤ 0 := by
      have := Real.add_le_add_right (Real.sqrt_nonneg (x * y)) (Real.sqrt x * Real.sqrt y)
      rw [Real.zero_add, hsum] at this; exact this
    rw [Real.le_antisymm h1 (Real.sqrt_nonneg _), Real.le_antisymm h2 hnn]
  · have h1 := congrArg (· * Real.inv (Real.sqrt (x * y) + Real.sqrt x * Real.sqrt y)) hdiff
    rw [Real.mul_assoc, Real.mul_inv_cancel hsum, Real.mul_one, Real.zero_mul] at h1
    have h2 := congrArg (· + Real.sqrt x * Real.sqrt y) h1
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(Real.sqrt x * Real.sqrt y)),
        Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h2
    exact h2

def HasRealDerivAt (g : Real → Real) (d : Real) (x : Real) : Prop :=
  ∀ ε : Real, (0 : Real) < ε → ∃ δ : Real, (0 : Real) < δ ∧
    ∀ h : Real, Real.abs h ≤ δ → Real.abs (g (x + h) - g x - d * h) ≤ ε * Real.abs h

theorem Real.nonincreasing_of_deriv_nonpos {g g' : Real → Real} {a b : Real} (hab : a ≤ b)
    (hd : ∀ t : Real, a ≤ t → t ≤ b → HasRealDerivAt g (g' t) t)
    (hnp : ∀ t : Real, a ≤ t → t ≤ b → g' t ≤ 0) : g b ≤ g a := by
  exact Classical.byContradiction fun hnot => by
    have hlt : g a < g b := Real.lt_of_not_le hnot
    have hab_lt : a < b := ⟨hab, fun heq => hlt.2 (heq ▸ rfl)⟩
    have hlen_pos : (0 : Real) < b - a := Real.sub_pos_of_lt hab_lt
    let ε : Real := (g b - g a) / (2 * (b - a))
    have hε_pos : (0 : Real) < ε := Real.div_pos (Real.sub_pos_of_lt hlt) (Real.mul_pos Real.two_pos hlen_pos)
    open Classical in
    let step : Real × Real → Real × Real := fun p =>
      let m := (p.1 + p.2) / 2
      if 2 * ε * (m - p.1) ≤ g m - g p.1 then (p.1, m) else (m, p.2)
    let seq : Nat → Real × Real := fun n => Nat.rec (a, b) (fun _ p => step p) n
    have hmid_le : ∀ x y : Real, x ≤ y → x ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ y := fun x y hxy => by
      have hself : ∀ u : Real, (u + u) / 2 = u := fun u => by
        rw [Real.div_def, ← Real.mul_one u]; conv => lhs; arg 1; rw [← Real.mul_add]
        rw [Real.one_add_one, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
      constructor
      · conv => lhs; rw [← hself x]
        rw [Real.div_def, Real.div_def]
        exact Real.mul_le_mul_of_nonneg_right (Real.add_le_add (Real.le_refl x) hxy) (Real.inv_pos Real.two_pos).1
      · conv => rhs; rw [← hself y]
        rw [Real.div_def, Real.div_def]
        exact Real.mul_le_mul_of_nonneg_right (Real.add_le_add hxy (Real.le_refl y)) (Real.inv_pos Real.two_pos).1
    have hinv : ∀ n : Nat, (seq n).1 ≤ (seq n).2 ∧
        2 * ε * ((seq n).2 - (seq n).1) ≤ g (seq n).2 - g (seq n).1 ∧
        (seq n).2 - (seq n).1 = (b - a) / ((2 : Real) ^ n) := by
      intro n; induction n with
      | zero =>
        refine ⟨hab, ?_, ?_⟩
        · change 2 * ε * (b - a) ≤ g b - g a
          have heq : 2 * ε * (b - a) = g b - g a := by
            show 2 * ((g b - g a) / (2 * (b - a))) * (b - a) = g b - g a
            rw [Real.div_def]
            have h2ba : 2 * (b - a) ≠ 0 := fun h => (Real.mul_pos Real.two_pos hlen_pos).2 h.symm
            calc 2 * ((g b - g a) * Real.inv (2 * (b - a))) * (b - a)
                = (g b - g a) * ((2 * (b - a)) * Real.inv (2 * (b - a))) := by
                  rw [← Real.mul_assoc 2 (g b - g a), Real.mul_comm 2 (g b - g a), Real.mul_assoc (g b - g a),
                      Real.mul_assoc (g b - g a), Real.mul_assoc 2 (Real.inv (2 * (b - a))),
                      Real.mul_comm (Real.inv (2 * (b - a))) (b - a), ← Real.mul_assoc 2 (b - a)]
              _ = (g b - g a) * 1 := by rw [Real.mul_inv_cancel h2ba]
              _ = g b - g a := Real.mul_one _
          rw [heq]; exact Real.le_refl _
        · change b - a = (b - a) / 1
          rw [Real.div_def]
          have hinv1 : Real.inv 1 = 1 := by
            have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
          rw [hinv1, Real.mul_one]
      | succ n ih =>
        obtain ⟨hle, hslope, hlen⟩ := ih
        change (step (seq n)).1 ≤ (step (seq n)).2 ∧
          2 * ε * ((step (seq n)).2 - (step (seq n)).1) ≤ g (step (seq n)).2 - g (step (seq n)).1 ∧
          (step (seq n)).2 - (step (seq n)).1 = (b - a) / ((2 : Real) ^ (n + 1))
        unfold step
        obtain ⟨hm1, hm2⟩ := hmid_le (seq n).1 (seq n).2 hle
        let m := ((seq n).1 + (seq n).2) / 2
        have hlen_l : m - (seq n).1 = ((seq n).2 - (seq n).1) / 2 := by
          show ((seq n).1 + (seq n).2) / 2 - (seq n).1 = ((seq n).2 - (seq n).1) / 2
          rw [Real.div_def, Real.div_def, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.add_mul, Real.neg_mul]
          have hu : (seq n).1 = (seq n).1 * Real.inv 2 + (seq n).1 * Real.inv 2 := (Real.half_add_half _).symm
          conv => lhs; arg 2; arg 1; rw [hu]
          rw [Real.neg_add, Real.add_comm ((seq n).1 * Real.inv 2), Real.add_assoc, ← Real.add_assoc ((seq n).1 * Real.inv 2),
              Real.add_neg_cancel, Real.zero_add]
        have hlen_r : (seq n).2 - m = ((seq n).2 - (seq n).1) / 2 := by
          show (seq n).2 - ((seq n).1 + (seq n).2) / 2 = ((seq n).2 - (seq n).1) / 2
          rw [Real.div_def, Real.div_def, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.neg_add, Real.add_mul, Real.neg_mul]
          have hv : (seq n).2 = (seq n).2 * Real.inv 2 + (seq n).2 * Real.inv 2 := (Real.half_add_half _).symm
          conv => lhs; arg 1; rw [hv]
          rw [Real.add_comm (-((seq n).1 * Real.inv 2)), Real.add_assoc, ← Real.add_assoc ((seq n).2 * Real.inv 2) (-((seq n).2 * Real.inv 2)),
              Real.add_neg_cancel, Real.zero_add, Real.add_comm]
        have hdiv2 : ((b - a) / (2 : Real) ^ n) / 2 = (b - a) / (2 : Real) ^ (n + 1) := by
          rw [Real.div_def, Real.div_def, Real.div_def, Real.mul_assoc]
          have hpos1 := Real.pow_pos Real.two_pos n
          have hpos2 := Real.two_pos
          have hpos3 := Real.pow_pos Real.two_pos (n + 1)
          have h1 : (2 : Real) ^ (n + 1) * (Real.inv ((2 : Real) ^ n) * Real.inv 2) = 1 := by
            change ((2 : Real) ^ n * 2) * (Real.inv ((2 : Real) ^ n) * Real.inv 2) = 1
            rw [Real.mul_assoc, ← Real.mul_assoc 2, Real.mul_comm 2 (Real.inv _), Real.mul_assoc (Real.inv _),
                Real.mul_inv_cancel (fun h => hpos2.2 h.symm), Real.mul_one,
                Real.mul_inv_cancel (fun h => hpos1.2 h.symm)]
          have hinv_mul : Real.inv ((2 : Real) ^ n) * Real.inv 2 = Real.inv ((2 : Real) ^ (n + 1)) := by
            calc Real.inv ((2 : Real) ^ n) * Real.inv 2
                = 1 * (Real.inv ((2 : Real) ^ n) * Real.inv 2) := (Real.one_mul _).symm
              _ = (Real.inv ((2 : Real) ^ (n + 1)) * (2 : Real) ^ (n + 1)) * (Real.inv ((2 : Real) ^ n) * Real.inv 2) := by
                  rw [Real.mul_comm (Real.inv ((2 : Real) ^ (n + 1))), Real.mul_inv_cancel (fun h => hpos3.2 h.symm)]
              _ = Real.inv ((2 : Real) ^ (n + 1)) * ((2 : Real) ^ (n + 1) * (Real.inv ((2 : Real) ^ n) * Real.inv 2)) := Real.mul_assoc _ _ _
              _ = Real.inv ((2 : Real) ^ (n + 1)) * 1 := by rw [h1]
              _ = Real.inv ((2 : Real) ^ (n + 1)) := Real.mul_one _
          rw [hinv_mul]
        dsimp only
        split
        · rename_i hc
          exact ⟨hm1, hc, by rw [hlen_l, hlen, hdiv2]⟩
        · rename_i hc
          refine ⟨hm2, ?_, by rw [hlen_r, hlen, hdiv2]⟩
          have hlt_l : g m - g (seq n).1 < 2 * ε * (m - (seq n).1) := Real.lt_of_not_le hc
          have hsum_len : (seq n).2 - (seq n).1 = ((seq n).2 - m) + (m - (seq n).1) := by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc (-m),
                Real.add_comm (-m) m, Real.add_neg_cancel, Real.zero_add]
          have hsum_g : g (seq n).2 - g (seq n).1 = (g (seq n).2 - g m) + (g m - g (seq n).1) := by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc (-g m),
                Real.add_comm (-g m) (g m), Real.add_neg_cancel, Real.zero_add]
          rw [hsum_len, Real.mul_add, hsum_g] at hslope
          have h1 := Real.le_trans hslope (Real.add_le_add (Real.le_refl (g (seq n).2 - g m)) hlt_l.1)
          have h2 := Real.add_le_add_right h1 (-(2 * ε * (m - (seq n).1)))
          rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
          exact h2
    have ha_mono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 := fun n => by
      change (seq n).1 ≤ (step (seq n)).1; unfold step; dsimp only
      split
      · exact Real.le_refl _
      · exact (hmid_le _ _ (hinv n).1).1
    have hb_mono : ∀ n, (seq (n + 1)).2 ≤ (seq n).2 := fun n => by
      change (step (seq n)).2 ≤ (seq n).2; unfold step; dsimp only
      split
      · exact (hmid_le _ _ (hinv n).1).2
      · exact Real.le_refl _
    obtain ⟨c, hc⟩ := Real.nested_intervals ha_mono hb_mono (fun n => (hinv n).1) (fun n => by rw [(hinv n).2.2]; exact Real.le_refl _)
    have hac : a ≤ c := (hc 0).1
    have hcb : c ≤ b := (hc 0).2
    obtain ⟨δ, hδ, hdc⟩ := hd c hac hcb ε hε_pos
    obtain ⟨N, hN⟩ := Real.div_two_pow_small hlen_pos.1 hδ
    have hlenN : (seq N).2 - (seq N).1 ≤ δ := by rw [(hinv N).2.2]; exact hN
    let h1 := (seq N).1 - c
    let h2 := (seq N).2 - c
    have hh1_le : Real.abs h1 ≤ δ := by
      rw [Real.abs_sub_comm, Real.abs_of_nonneg (by have := Real.add_le_add_right (hc N).1 (-(seq N).1); rw [Real.add_neg_cancel] at this; exact this)]
      exact Real.le_trans (Real.add_le_add_right (hc N).2 (-(seq N).1)) hlenN
    have hh2_le : Real.abs h2 ≤ δ := by
      rw [Real.abs_of_nonneg (by have := Real.add_le_add_right (hc N).2 (-c); rw [Real.add_neg_cancel] at this; exact this)]
      exact Real.le_trans (Real.add_le_add (Real.le_refl _) (Real.neg_le_neg (hc N).1)) hlenN
    have heq1 : c + h1 = (seq N).1 := by dsimp only [h1]; rw [Real.sub_eq_add_neg, Real.add_comm ((seq N).1), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    have heq2 : c + h2 = (seq N).2 := by dsimp only [h2]; rw [Real.sub_eq_add_neg, Real.add_comm ((seq N).2), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    have hd1 := hdc h1 hh1_le; rw [heq1] at hd1
    have hd2 := hdc h2 hh2_le; rw [heq2] at hd2
    have hgc_nonpos : g' c ≤ 0 := hnp c hac hcb
    -- g(b_N) - g(c) ≤ (g'(c) + ε)(b_N - c) ≤ ε(b_N - c)
    have h2_nn : (0 : Real) ≤ (seq N).2 - c := by have := Real.add_le_add_right (hc N).2 (-c); rw [Real.add_neg_cancel] at this; exact this
    have h1_nn : (0 : Real) ≤ c - (seq N).1 := by have := Real.add_le_add_right (hc N).1 (-(seq N).1); rw [Real.add_neg_cancel] at this; exact this
    have hub2 : g (seq N).2 - g c ≤ ε * ((seq N).2 - c) := by
      have h := (Real.abs_le_iff.mp hd2).2
      rw [Real.abs_of_nonneg h2_nn] at h
      have hadd := Real.add_le_add_right h (g' c * h2)
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(g' c * h2)), Real.add_neg_cancel, Real.add_zero] at hadd
      have hnp2 : g' c * h2 ≤ 0 := by
        have hneg : (0 : Real) ≤ -g' c := by
          have h1' := Real.neg_le_neg hgc_nonpos
          have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h0] at h1'; exact h1'
        have hp := Real.mul_nonneg hneg h2_nn
        rw [Real.neg_mul] at hp
        have h2' := Real.neg_le_neg hp; rw [Real.neg_neg] at h2'
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [h0] at h2'; exact h2'
      exact Real.le_trans hadd (by have := Real.add_le_add (Real.le_refl (ε * h2)) hnp2; rwa [Real.add_zero] at this)
    have hub1 : g c - g (seq N).1 ≤ ε * (c - (seq N).1) := by
      have h := (Real.abs_le_iff.mp hd1).1
      have habs1 : Real.abs h1 = c - (seq N).1 := by rw [Real.abs_sub_comm, Real.abs_of_nonneg h1_nn]
      rw [habs1] at h
      have hneg := Real.neg_le_neg h
      rw [Real.neg_neg] at hneg
      have hrewrite : -(g (seq N).1 - g c - g' c * h1) = (g c - g (seq N).1) + g' c * h1 := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_add, Real.neg_neg, Real.neg_neg, Real.add_comm (-g (seq N).1)]
      rw [hrewrite] at hneg
      have hadd := Real.add_le_add_right hneg (-(g' c * h1))
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at hadd
      have hnp1 : -(g' c * h1) ≤ 0 := by
        have h1_eq : -h1 = c - (seq N).1 := by
          show -((seq N).1 - c) = c - (seq N).1
          rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]; rfl
        have hneg : (0 : Real) ≤ -g' c := by
          have h1' := Real.neg_le_neg hgc_nonpos
          have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h0] at h1'; exact h1'
        have hp := Real.mul_nonneg hneg h1_nn
        rw [← h1_eq, Real.neg_mul, Real.mul_neg, Real.neg_neg] at hp
        have h2' := Real.neg_le_neg hp
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [h0] at h2'; exact h2'
      exact Real.le_trans hadd (by have := Real.add_le_add (Real.le_refl (ε * (c - (seq N).1))) hnp1; rwa [Real.add_zero] at this)
    have htotal : g (seq N).2 - g (seq N).1 ≤ ε * ((seq N).2 - (seq N).1) := by
      have hsum_g : g (seq N).2 - g (seq N).1 = (g (seq N).2 - g c) + (g c - g (seq N).1) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc (-g c),
            Real.add_comm (-g c) (g c), Real.add_neg_cancel, Real.zero_add]
      have hsum_x : (seq N).2 - (seq N).1 = ((seq N).2 - c) + (c - (seq N).1) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc (-c),
            Real.add_comm (-c) c, Real.add_neg_cancel, Real.zero_add]
      rw [hsum_g, hsum_x, Real.mul_add]
      exact Real.add_le_add hub2 hub1
    have hcontra : 2 * ε * ((seq N).2 - (seq N).1) ≤ ε * ((seq N).2 - (seq N).1) := Real.le_trans (hinv N).2.1 htotal
    have hlenN_pos : (0 : Real) < (seq N).2 - (seq N).1 := by
      rw [(hinv N).2.2]; exact Real.div_pos hlen_pos (Real.pow_pos Real.two_pos N)
    have hprod_pos : (0 : Real) < ε * ((seq N).2 - (seq N).1) := Real.mul_pos hε_pos hlenN_pos
    have hlt_2 : ε * ((seq N).2 - (seq N).1) < 2 * ε * ((seq N).2 - (seq N).1) := by
      have h2eq : 2 * ε * ((seq N).2 - (seq N).1) = ε * ((seq N).2 - (seq N).1) + ε * ((seq N).2 - (seq N).1) := by
        rw [← Real.one_add_one, Real.add_mul, Real.one_mul, Real.add_mul]
      rw [h2eq]
      have := Real.add_lt_add_right hprod_pos (ε * ((seq N).2 - (seq N).1))
      rwa [Real.zero_add] at this
    exact Real.not_le_of_lt hlt_2 hcontra

theorem Real.ofNat_add (m n : Nat) : Real.ofNat (m + n) = Real.ofNat m + Real.ofNat n := by
  rw [Real.ofNat, Real.ofNat, Real.ofNat, ← Real.ofQ_add]
  congr 1; apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only; simp only [Int.natCast_mul]; grind

theorem Real.ofNat_mul (m n : Nat) : Real.ofNat (m * n) = Real.ofNat m * Real.ofNat n := by
  rw [Real.ofNat, Real.ofNat, Real.ofNat, ← Real.ofQ_mul]
  exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp))

theorem Real.ofInt_add (m n : Int) : Real.ofInt (m + n) = Real.ofInt m + Real.ofInt n := by
  rw [Real.ofInt, Real.ofInt, Real.ofInt, ← Real.ofQ_add]
  exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only; simp only [Int.natCast_mul]; grind))

theorem Real.ofInt_mul (m n : Int) : Real.ofInt (m * n) = Real.ofInt m * Real.ofInt n := by
  rw [Real.ofInt, Real.ofInt, Real.ofInt, ← Real.ofQ_mul]
  exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp))

theorem Real.ofInt_neg (m : Int) : Real.ofInt (-m) = -Real.ofInt m := by
  rw [Real.ofInt, Real.ofInt, ← Real.ofQ_neg]
  exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; rfl))

/-! ## Section 3: Complex Numbers, Limits, Derivatives, and Entire Functions -/

attribute [irreducible] Real.add Real.neg Real.mul Real.le Real.abs

structure C where
  re : Real
  im : Real

def C.ofReal (x : Real) : C := ⟨x, 0⟩
def C.ofNat (n : Nat) : C := C.ofReal (Real.ofNat n)
def C.ofInt (n : Int) : C := C.ofReal (Real.ofInt n)
def C.I : C := ⟨0, 1⟩
instance : OfNat C n where ofNat := C.ofNat n

def C.add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def C.neg (z : C) : C := ⟨-z.re, -z.im⟩
def C.sub (z w : C) : C := C.add z (C.neg w)
def C.mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def C.conj (z : C) : C := ⟨z.re, -z.im⟩
def C.normSq (z : C) : Real := z.re * z.re + z.im * z.im
noncomputable def C.abs (z : C) : Real := Real.sqrt (C.normSq z)
noncomputable def C.inv (z : C) : C := ⟨z.re / C.normSq z, -z.im / C.normSq z⟩
noncomputable def C.div (z w : C) : C := C.mul z (C.inv w)
def C.pow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => C.mul (C.pow z n) z

instance : Add C := ⟨C.add⟩
instance : Neg C := ⟨C.neg⟩
instance : Sub C := ⟨C.sub⟩
instance : Mul C := ⟨C.mul⟩
noncomputable instance : Div C := ⟨C.div⟩
instance : HPow C Nat C := ⟨C.pow⟩

theorem Real.sq_nonneg (x : Real) : (0 : Real) ≤ x * x := by
  match Real.le_total 0 x with
  | Or.inl h => exact Real.mul_nonneg h h
  | Or.inr h =>
    have hnn : (0 : Real) ≤ -x := by
      have h1 := Real.neg_le_neg h
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h0] at h1; exact h1
    have hp := Real.mul_nonneg hnn hnn
    rwa [Real.neg_mul, Real.mul_neg, Real.neg_neg] at hp

theorem Real.eq_zero_of_sq_eq_zero {x : Real} (h : x * x = 0) : x = 0 :=
  Classical.byContradiction fun hne => by
    have h1 := congrArg (· * Real.inv x) h
    rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one, Real.zero_mul] at h1
    exact hne h1

theorem C.ext {z w : C} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hr hi; subst hr; subst hi; rfl

theorem C.add_comm (z w : C) : z + w = w + z :=
  C.ext (Real.add_comm _ _) (Real.add_comm _ _)
theorem C.add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  C.ext (Real.add_assoc _ _ _) (Real.add_assoc _ _ _)
theorem C.zero_add (z : C) : (0 : C) + z = z :=
  C.ext (Real.zero_add _) (Real.zero_add _)
theorem C.add_zero (z : C) : z + (0 : C) = z := by rw [C.add_comm, C.zero_add]
theorem C.add_neg_cancel (z : C) : z + -z = 0 :=
  C.ext (Real.add_neg_cancel _) (Real.add_neg_cancel _)
theorem C.sub_eq_add_neg (z w : C) : z - w = z + -w := rfl
theorem C.sub_self (z : C) : z - z = 0 := C.add_neg_cancel z
theorem C.mul_comm (z w : C) : z * w = w * z :=
  C.ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; rw [Real.mul_comm z.re, Real.mul_comm z.im])
        (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; rw [Real.mul_comm z.re, Real.mul_comm z.im, Real.add_comm])
theorem C.one_mul (z : C) : (1 : C) * z = z :=
  C.ext (by
    change 1 * z.re - 0 * z.im = z.re
    rw [Real.one_mul, Real.zero_mul, Real.sub_eq_add_neg]
    have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
    rw [h0, Real.add_zero])
    (by change 1 * z.im + 0 * z.re = z.im; rw [Real.one_mul, Real.zero_mul, Real.add_zero])
theorem C.mul_one (z : C) : z * (1 : C) = z := by rw [C.mul_comm, C.one_mul]
theorem C.zero_mul (z : C) : (0 : C) * z = 0 :=
  C.ext (by change 0 * z.re - 0 * z.im = 0; rw [Real.zero_mul, Real.zero_mul, Real.sub_self])
        (by change 0 * z.im + 0 * z.re = 0; rw [Real.zero_mul, Real.zero_mul, Real.add_zero])
theorem C.mul_zero (z : C) : z * (0 : C) = 0 := by rw [C.mul_comm, C.zero_mul]

theorem C.mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  apply C.ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [Real.mul_add, Real.mul_add, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add,
        Real.add_assoc, ← Real.add_assoc (a.re * c.re), Real.add_comm (a.re * c.re) (-(a.im * b.im)),
        Real.add_assoc (-(a.im * b.im)), ← Real.add_assoc]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [Real.mul_add, Real.mul_add, Real.add_assoc, ← Real.add_assoc (a.re * c.im),
        Real.add_comm (a.re * c.im) (a.im * b.re), Real.add_assoc (a.im * b.re), ← Real.add_assoc]

theorem C.add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [C.mul_comm, C.mul_add, C.mul_comm c a, C.mul_comm c b]

theorem C.mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  apply C.ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
        a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.add_mul, Real.neg_mul, Real.add_mul, Real.neg_add,
        Real.mul_add, Real.mul_neg, Real.mul_add, Real.neg_add,
        Real.mul_assoc, Real.mul_assoc, Real.mul_assoc, Real.mul_assoc]
    -- Rearrange 4 terms: t1 + t2 + (t3 + t4) = t1 + t3 + (t4 + t2)
    rw [Real.add_assoc (a.re * (b.re * c.re)), Real.add_assoc (a.re * (b.re * c.re)),
        ← Real.add_assoc (-(a.im * (b.im * c.re))), Real.add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        Real.add_assoc (-(a.re * (b.im * c.im))), Real.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
        ← Real.add_assoc (a.re * (b.re * c.re))]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
        a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.neg_mul, Real.add_mul,
        Real.mul_add, Real.mul_add, Real.mul_neg,
        Real.mul_assoc, Real.mul_assoc, Real.mul_assoc, Real.mul_assoc]
    rw [Real.add_assoc (a.re * (b.re * c.im)), Real.add_assoc (a.re * (b.re * c.im)),
        ← Real.add_assoc (-(a.im * (b.im * c.im))), Real.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        Real.add_assoc (a.re * (b.im * c.re)), Real.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)),
        ← Real.add_assoc (a.re * (b.re * c.im))]

theorem C.normSq_nonneg (z : C) : (0 : Real) ≤ C.normSq z := by
  unfold C.normSq; rw [← Real.zero_add (0 : Real)]
  exact Real.add_le_add (Real.sq_nonneg z.re) (Real.sq_nonneg z.im)

theorem C.normSq_eq_zero_iff (z : C) : C.normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold C.normSq at h
    have hr : z.re * z.re ≤ 0 := by
      have := Real.add_le_add_right (Real.sq_nonneg z.im) (z.re * z.re)
      rw [Real.zero_add, Real.add_comm, h] at this; exact this
    have hi : z.im * z.im ≤ 0 := by
      have := Real.add_le_add_right (Real.sq_nonneg z.re) (z.im * z.im)
      rw [Real.zero_add, h] at this; exact this
    exact C.ext (Real.eq_zero_of_sq_eq_zero (Real.le_antisymm hr (Real.sq_nonneg _)))
                (Real.eq_zero_of_sq_eq_zero (Real.le_antisymm hi (Real.sq_nonneg _)))
  · intro h; rw [h]; unfold C.normSq; change 0 * 0 + 0 * 0 = 0; rw [Real.zero_mul, Real.add_zero]

theorem C.normSq_mul (z w : C) : C.normSq (z * w) = C.normSq z * C.normSq w := by
  unfold C.normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
      (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  have h1 : ∀ a b : Real, (a - b) * (a - b) = a * a + b * b + -(a * b + a * b) := fun a b => by
    rw [Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.mul_neg,
        Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.mul_comm b a, Real.neg_add]
    rw [Real.add_assoc (a * a), ← Real.add_assoc (-(a * b)), Real.add_comm (-(a * b) + -(a * b)) (b * b),
        ← Real.add_assoc (a * a)]
  have h2 : ∀ a b : Real, (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := fun a b => by
    rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_comm b a,
        Real.add_assoc (a * a), ← Real.add_assoc (a * b), Real.add_comm (a * b + a * b) (b * b),
        ← Real.add_assoc (a * a)]
  rw [h1, h2]
  have hcross : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by
    rw [Real.mul_assoc, ← Real.mul_assoc w.re, Real.mul_comm w.re z.im, Real.mul_assoc z.im,
        Real.mul_comm w.re w.im, ← Real.mul_assoc z.im, Real.mul_comm z.im w.im, Real.mul_assoc w.im, ← Real.mul_assoc]
  rw [hcross]
  have hcancel : ∀ u v c : Real, (u + -c) + (v + c) = u + v := fun u v c => by
    rw [Real.add_assoc u, ← Real.add_assoc (-c), Real.add_comm (-c) v, Real.add_assoc v,
        Real.add_comm (-c) c, Real.add_neg_cancel, Real.add_zero]
  rw [hcancel]
  rw [Real.add_mul, Real.mul_add, Real.mul_add]
  have hp : ∀ a b : Real, (a * b) * (a * b) = (a * a) * (b * b) := fun a b => by
    rw [Real.mul_assoc, ← Real.mul_assoc b, Real.mul_comm b a, Real.mul_assoc a, ← Real.mul_assoc]
  rw [hp z.re w.re, hp z.im w.im, hp z.re w.im, hp z.im w.re]
  rw [Real.add_assoc (z.re * z.re * (w.re * w.re)), Real.add_assoc (z.re * z.re * (w.re * w.re)),
      ← Real.add_assoc (z.im * z.im * (w.im * w.im)), Real.add_comm (z.im * z.im * (w.im * w.im)) (z.re * z.re * (w.im * w.im)),
      Real.add_assoc (z.re * z.re * (w.im * w.im)), Real.add_comm (z.im * z.im * (w.im * w.im)) (z.im * z.im * (w.re * w.re)),
      ← Real.add_assoc (z.re * z.re * (w.re * w.re))]

theorem C.abs_nonneg (z : C) : (0 : Real) ≤ C.abs z := Real.sqrt_nonneg _

theorem C.abs_sq (z : C) : C.abs z * C.abs z = C.normSq z := Real.sqrt_sq (C.normSq_nonneg z)

theorem C.abs_mul (z w : C) : C.abs (z * w) = C.abs z * C.abs w := by
  unfold C.abs; rw [C.normSq_mul, Real.sqrt_mul (C.normSq_nonneg z) (C.normSq_nonneg w)]

theorem C.abs_eq_zero_iff (z : C) : C.abs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq : C.normSq z = 0 := by rw [← C.abs_sq z, h, Real.zero_mul]
    exact (C.normSq_eq_zero_iff z).mp hsq
  · intro h; rw [h]; unfold C.abs
    have h0 : C.normSq 0 = 0 := (C.normSq_eq_zero_iff 0).mpr rfl
    rw [h0]
    exact Real.eq_zero_of_sq_eq_zero (Real.sqrt_sq (Real.le_refl 0))

theorem Real.sqrt_sq_self {u : Real} (hu : (0 : Real) ≤ u) : Real.sqrt (u * u) = u := by
  let s := Real.sqrt (u * u)
  have hs : (0 : Real) ≤ s := Real.sqrt_nonneg (u * u)
  have h1 : s * s = u * u := Real.sqrt_sq (Real.sq_nonneg u)
  have hdiff : (s - u) * (s + u) = 0 := by
    rw [Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.neg_mul, Real.mul_add, Real.neg_add,
        Real.mul_comm u s, Real.add_assoc (s * s), ← Real.add_assoc (s * u), Real.add_neg_cancel,
        Real.zero_add, h1, Real.add_neg_cancel]
  by_cases hsum : s + u = 0
  · have h1' : s ≤ 0 := by
      have := Real.add_le_add_right hu s; rw [Real.zero_add, Real.add_comm u s, hsum] at this; exact this
    have h2' : u ≤ 0 := by
      have := Real.add_le_add_right hs u; rw [Real.zero_add, hsum] at this; exact this
    change s = u; rw [Real.le_antisymm h1' hs, Real.le_antisymm h2' hu]
  · have h2 := congrArg (· * Real.inv (s + u)) hdiff
    rw [Real.mul_assoc, Real.mul_inv_cancel hsum, Real.mul_one, Real.zero_mul] at h2
    have h3 := congrArg (· + u) h2
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-u) u, Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h3
    exact h3

theorem C.abs_add_le (z w : C) : C.abs (z + w) ≤ C.abs z + C.abs w := by
  have hnn : (0 : Real) ≤ C.abs z + C.abs w := by
    rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (C.abs_nonneg z) (C.abs_nonneg w)
  have hcs : (z.re * w.re + z.im * w.im) ≤ C.abs z * C.abs w := by
    match Real.le_total (z.re * w.re + z.im * w.im) 0 with
    | Or.inl hle => exact Real.le_trans hle (Real.mul_nonneg (C.abs_nonneg z) (C.abs_nonneg w))
    | Or.inr hnn_dot =>
      have hdiff_nn : (0 : Real) ≤ (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := Real.sq_nonneg _
      have hid : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) +
          (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) = C.normSq z * C.normSq w := by
        have h := C.normSq_mul z (C.conj w)
        have hconj : C.normSq (C.conj w) = C.normSq w := by
          unfold C.normSq C.conj; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
        rw [hconj] at h; rw [← h]; unfold C.normSq C.conj
        change (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) +
            (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) =
            (z.re * w.re - z.im * -w.im) * (z.re * w.re - z.im * -w.im) +
            (z.re * -w.im + z.im * w.re) * (z.re * -w.im + z.im * w.re)
        have ha : z.re * w.re - z.im * -w.im = z.re * w.re + z.im * w.im := by
          rw [Real.sub_eq_add_neg, Real.mul_neg, Real.neg_neg]
        have hb : z.re * -w.im + z.im * w.re = -(z.re * w.im - z.im * w.re) := by
          rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.mul_neg]
        rw [ha, hb, Real.neg_mul, Real.mul_neg, Real.neg_neg]
      have hsq_le : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ C.normSq z * C.normSq w := by
        rw [← hid]
        have h1 := Real.add_le_add_right hdiff_nn ((z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im))
        rw [Real.zero_add, Real.add_comm ((z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re))] at h1
        exact h1
      have hsqrt := Real.sqrt_le_sqrt (Real.sq_nonneg _) hsq_le
      rw [Real.sqrt_mul (C.normSq_nonneg z) (C.normSq_nonneg w), Real.sqrt_sq_self hnn_dot] at hsqrt
      exact hsqrt
  have hsq_le : C.normSq (z + w) ≤ (C.abs z + C.abs w) * (C.abs z + C.abs w) := by
    have hl : C.normSq (z + w) = C.normSq z + C.normSq w + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
      unfold C.normSq; change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) = _
      have hsq : ∀ a b : Real, (a + b) * (a + b) = a * a + b * b + (a * b + a * b) := fun a b => by
        rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_comm b a, Real.add_assoc (a * a),
            ← Real.add_assoc (a * b), Real.add_comm (a * b + a * b) (b * b), ← Real.add_assoc (a * a)]
      rw [hsq z.re w.re, hsq z.im w.im]
      have hr : ∀ a b c d e f : Real, (a + b + (c + c)) + (d + e + (f + f)) = (a + d) + (b + e) + ((c + f) + (c + f)) := fun a b c d e f => by
        have h4 : ∀ p q r s : Real, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
          rw [Real.add_assoc p, ← Real.add_assoc q, Real.add_comm q r, Real.add_assoc r, ← Real.add_assoc p]
        rw [h4 (a + b) (c + c) (d + e) (f + f), h4 a b d e, h4 c c f f]
      exact hr _ _ _ _ _ _
    have hr : (C.abs z + C.abs w) * (C.abs z + C.abs w) = C.normSq z + C.normSq w + (C.abs z * C.abs w + C.abs z * C.abs w) := by
      rw [Real.add_mul, Real.mul_add, Real.mul_add, Real.mul_comm (C.abs w) (C.abs z), C.abs_sq z, C.abs_sq w,
          Real.add_assoc (C.normSq z), ← Real.add_assoc (C.abs z * C.abs w),
          Real.add_comm (C.abs z * C.abs w + C.abs z * C.abs w) (C.normSq w), ← Real.add_assoc (C.normSq z)]
    rw [hl, hr]
    exact Real.add_le_add (Real.le_refl _) (Real.add_le_add hcs hcs)
  have hsqrt := Real.sqrt_le_sqrt (C.normSq_nonneg (z + w)) hsq_le
  rw [Real.sqrt_sq_self hnn] at hsqrt; exact hsqrt

theorem C.abs_neg (z : C) : C.abs (-z) = C.abs z := by
  unfold C.abs C.normSq; change Real.sqrt ((-z.re) * (-z.re) + (-z.im) * (-z.im)) = Real.sqrt (z.re * z.re + z.im * z.im)
  rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg]

theorem C.abs_sub_comm (z w : C) : C.abs (z - w) = C.abs (w - z) := by
  rw [← C.abs_neg (z - w)]
  have h : -(z - w) = w - z := C.ext
    (by change -(z.re + -w.re) = w.re + -z.re; rw [Real.neg_add, Real.neg_neg, Real.add_comm])
    (by change -(z.im + -w.im) = w.im + -z.im; rw [Real.neg_add, Real.neg_neg, Real.add_comm])
  rw [h]

theorem C.abs_sub_le (a b c : C) : C.abs (a - c) ≤ C.abs (a - b) + C.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, ← C.add_assoc (-b),
        C.add_comm (-b) b, C.add_neg_cancel, C.zero_add]
  rw [h]; exact C.abs_add_le _ _

theorem C.abs_ofReal (x : Real) : C.abs (C.ofReal x) = Real.abs x := by
  unfold C.abs C.normSq C.ofReal; dsimp only
  rw [Real.zero_mul, Real.add_zero]
  have hsq : Real.abs x * Real.abs x = x * x := by
    rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg x)]
  rw [← hsq, Real.sqrt_sq_self (Real.abs_nonneg x)]

theorem C.abs_re_le (z : C) : Real.abs z.re ≤ C.abs z := by
  have h1 : z.re * z.re ≤ C.normSq z := by
    unfold C.normSq
    have := Real.add_le_add_right (Real.sq_nonneg z.im) (z.re * z.re)
    rw [Real.zero_add, Real.add_comm] at this; exact this
  have hsq := Real.sqrt_le_sqrt (Real.sq_nonneg z.re) h1
  have habs : Real.sqrt (z.re * z.re) = Real.abs z.re := by
    have h2 : Real.abs z.re * Real.abs z.re = z.re * z.re := by
      rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg z.re)]
    rw [← h2, Real.sqrt_sq_self (Real.abs_nonneg z.re)]
  rwa [habs] at hsq

theorem C.abs_im_le (z : C) : Real.abs z.im ≤ C.abs z := by
  have h1 : z.im * z.im ≤ C.normSq z := by
    unfold C.normSq
    have := Real.add_le_add_right (Real.sq_nonneg z.re) (z.im * z.im)
    rw [Real.zero_add] at this; exact this
  have hsq := Real.sqrt_le_sqrt (Real.sq_nonneg z.im) h1
  have habs : Real.sqrt (z.im * z.im) = Real.abs z.im := by
    have h2 : Real.abs z.im * Real.abs z.im = z.im * z.im := by
      rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg z.im)]
    rw [← h2, Real.sqrt_sq_self (Real.abs_nonneg z.im)]
  rwa [habs] at hsq

theorem C.abs_le_re_add_im (z : C) : C.abs z ≤ Real.abs z.re + Real.abs z.im := by
  have hz : z = C.ofReal z.re + C.ofReal z.im * C.I := C.ext
    (by change z.re = z.re + (z.im * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero])
    (by change z.im = 0 + (z.im * 1 + 0 * 0); rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add])
  have hI : C.abs C.I = 1 := by
    unfold C.abs C.normSq C.I; dsimp only
    rw [Real.zero_mul, Real.zero_add, Real.sqrt_sq_self Real.zero_lt_one.1]
  conv => lhs; rw [hz]
  exact Real.le_trans (C.abs_add_le _ _) (by rw [C.abs_ofReal, C.abs_mul, C.abs_ofReal, hI, Real.mul_one]; exact Real.le_refl _)

theorem C.mul_inv_cancel {z : C} (hz : z ≠ 0) : z * C.inv z = 1 := by
  have hns : C.normSq z ≠ 0 := fun h => hz ((C.normSq_eq_zero_iff z).mp h)
  apply C.ext
  · change z.re * (z.re / C.normSq z) - z.im * (-z.im / C.normSq z) = 1
    rw [Real.div_def, Real.div_def, ← Real.mul_assoc, ← Real.mul_assoc, Real.sub_eq_add_neg,
        Real.mul_neg, Real.neg_mul, Real.neg_neg, ← Real.add_mul]
    exact Real.mul_inv_cancel hns
  · change z.re * (-z.im / C.normSq z) + z.im * (z.re / C.normSq z) = 0
    rw [Real.div_def, Real.div_def, ← Real.mul_assoc, ← Real.mul_assoc, Real.mul_neg,
        Real.neg_mul, Real.mul_comm z.im z.re, Real.add_comm (-(z.re * z.im * _)), Real.add_neg_cancel]

theorem C.abs_inv {z : C} (hz : z ≠ 0) : C.abs (C.inv z) = Real.inv (C.abs z) := by
  have habs_ne : C.abs z ≠ 0 := fun h => hz ((C.abs_eq_zero_iff z).mp h)
  have h1 : C.abs z * C.abs (C.inv z) = 1 := by
    rw [← C.abs_mul, C.mul_inv_cancel hz]
    change C.abs (C.ofReal 1) = 1
    rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
  calc C.abs (C.inv z) = 1 * C.abs (C.inv z) := (Real.one_mul _).symm
    _ = (Real.inv (C.abs z) * C.abs z) * C.abs (C.inv z) := by rw [Real.mul_comm (Real.inv _), Real.mul_inv_cancel habs_ne]
    _ = Real.inv (C.abs z) * (C.abs z * C.abs (C.inv z)) := Real.mul_assoc _ _ _
    _ = Real.inv (C.abs z) * 1 := by rw [h1]
    _ = Real.inv (C.abs z) := Real.mul_one _

theorem C.abs_div {z w : C} (hw : w ≠ 0) : C.abs (z / w) = C.abs z / C.abs w := by
  change C.abs (z * C.inv w) = C.abs z * Real.inv (C.abs w)
  rw [C.abs_mul, C.abs_inv hw]

theorem C.abs_pow (z : C) (n : Nat) : C.abs (z ^ n) = (C.abs z) ^ n := by
  induction n with
  | zero =>
    change C.abs (C.ofReal 1) = 1
    rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
  | succ n ih =>
    change C.abs (z ^ n * z) = (C.abs z) ^ n * C.abs z
    rw [C.abs_mul, ih]

/-! ### Sequences, Series, and Complex Derivatives -/

def TendstoC (u : Nat → C) (L : C) : Prop :=
  ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → C.abs (u n - L) ≤ ε

def TendstoR (u : Nat → Real) (L : Real) : Prop :=
  ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Real.abs (u n - L) ≤ ε

theorem C.re_sub (z w : C) : (z - w).re = z.re - w.re := by rw [C.sub_eq_add_neg, Real.sub_eq_add_neg]; rfl
theorem C.im_sub (z w : C) : (z - w).im = z.im - w.im := by rw [C.sub_eq_add_neg, Real.sub_eq_add_neg]; rfl

theorem C.complete {u : Nat → C}
    (hc : ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → C.abs (u m - u n) ≤ ε) :
    ∃ L : C, TendstoC u L := by
  have hre : ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs ((u m).re - (u n).re) ≤ ε := fun ε hε =>
    let ⟨N, hN⟩ := hc ε hε
    ⟨N, fun m n hm hn => by rw [← C.re_sub]; exact Real.le_trans (C.abs_re_le (u m - u n)) (hN m n hm hn)⟩
  have him : ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs ((u m).im - (u n).im) ≤ ε := fun ε hε =>
    let ⟨N, hN⟩ := hc ε hε
    ⟨N, fun m n hm hn => by rw [← C.im_sub]; exact Real.le_trans (C.abs_im_le (u m - u n)) (hN m n hm hn)⟩
  obtain ⟨Lr, hLr⟩ := @Real.complete (fun n => (u n).re) hre
  obtain ⟨Li, hLi⟩ := @Real.complete (fun n => (u n).im) him
  refine ⟨⟨Lr, Li⟩, fun ε hε => ?_⟩
  have hε2 : (0 : Real) < ε / 2 := Real.div_pos hε Real.two_pos
  obtain ⟨N1, hN1⟩ := hLr _ hε2
  obtain ⟨N2, hN2⟩ := hLi _ hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : Real.abs (u n - ⟨Lr, Li⟩).re ≤ ε / 2 := by rw [C.re_sub]; exact hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 : Real.abs (u n - ⟨Lr, Li⟩).im ≤ ε / 2 := by rw [C.im_sub]; exact hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 : Real.abs (u n - ⟨Lr, Li⟩).re + Real.abs (u n - ⟨Lr, Li⟩).im ≤ ε := by
    have hsum := Real.add_le_add h1 h2
    rwa [Real.half_add_half] at hsum
  exact Real.le_trans (C.abs_le_re_add_im (u n - ⟨Lr, Li⟩)) h3

theorem TendstoC.unique {u : Nat → C} {L1 L2 : C} (h1 : TendstoC u L1) (h2 : TendstoC u L2) : L1 = L2 :=
  Classical.byContradiction fun hne => by
    have hpos : (0 : Real) < C.abs (L1 - L2) := ⟨C.abs_nonneg _, fun h0 => hne (by
      have hd := (C.abs_eq_zero_iff (L1 - L2)).mp h0.symm
      have h := congrArg (· + L2) hd
      rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-L2) L2, C.add_neg_cancel, C.add_zero, C.zero_add] at h
      exact h)⟩
    have hε2 : (0 : Real) < C.abs (L1 - L2) / 2 / 2 := Real.div_pos (Real.div_pos hpos Real.two_pos) Real.two_pos
    obtain ⟨N1, hN1⟩ := h1 _ hε2
    obtain ⟨N2, hN2⟩ := h2 _ hε2
    let n := max N1 N2
    have s1 := hN1 n (Nat.le_max_left _ _)
    have s2 := hN2 n (Nat.le_max_right _ _)
    have htri : C.abs (L1 - L2) ≤ C.abs (L1 - L2) / 2 := by
      have ht := C.abs_sub_le L1 (u n) L2
      rw [C.abs_sub_comm L1 (u n)] at ht
      have hsum := Real.add_le_add s1 s2
      rw [Real.half_add_half] at hsum
      exact Real.le_trans ht hsum
    have hlt : C.abs (L1 - L2) / 2 < C.abs (L1 - L2) := by
      have h := Real.add_lt_add_right (Real.div_pos hpos Real.two_pos) (C.abs (L1 - L2) / 2)
      rw [Real.zero_add, Real.half_add_half] at h; exact h
    exact Real.not_le_of_lt hlt htri

def sumC (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => sumC f n + f n

def sumR (f : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => sumR f n + f n

def HasSumC (f : Nat → C) (S : C) : Prop := TendstoC (sumC f) S
def HasSumR (f : Nat → Real) (S : Real) : Prop := TendstoR (sumR f) S

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos (n : Nat) : 0 < factNat n := by
  induction n with
  | zero => unfold factNat; omega
  | succ n ih => unfold factNat; exact Nat.mul_pos (by omega) ih

def factReal (n : Nat) : Real := Real.ofNat (factNat n)

theorem factReal_pos (n : Nat) : (0 : Real) < factReal n := by
  unfold factReal
  exact Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le _), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨(factNat n : Int), 1, by omega⟩ := Quotient.exact h
    unfold QRaw.equiv at hq; dsimp only at hq; have := factNat_pos n; omega⟩

def HasDerivAtC (f : C → C) (d : C) (z : C) : Prop :=
  ∀ ε : Real, (0 : Real) < ε → ∃ δ : Real, (0 : Real) < δ ∧
    ∀ h : C, C.abs h ≤ δ → C.abs (f (z + h) - f z - d * h) ≤ ε * C.abs h

structure Entire where
  val : C → C
  deriv : Nat → C → C
  deriv_zero : deriv 0 = val
  hasDeriv : ∀ m : Nat, ∀ z : C, HasDerivAtC (deriv m) (deriv (m + 1) z) z

/-! ### Real-Variable Derivative Rules & L2-Gronwall Bound for Bounded-Index Entire Functions -/

theorem HasRealDerivAt.add {f g : Real → Real} {df dg x : Real}
    (hf : HasRealDerivAt f df x) (hg : HasRealDerivAt g dg x) :
    HasRealDerivAt (fun t => f t + g t) (df + dg) x := fun ε hε => by
  open Classical in
  have hε2 := Real.div_pos hε Real.two_pos
  obtain ⟨δ1, hδ1, h1⟩ := hf _ hε2
  obtain ⟨δ2, hδ2, h2⟩ := hg _ hε2
  let δ := if δ1 ≤ δ2 then δ1 else δ2
  have hδ : (0 : Real) < δ := by
    change (0 : Real) < if δ1 ≤ δ2 then δ1 else δ2
    split <;> assumption
  have hδ_l : δ ≤ δ1 := by
    change (if δ1 ≤ δ2 then δ1 else δ2) ≤ δ1
    split
    · exact Real.le_refl _
    · rename_i h; exact (Real.lt_of_not_le h).1
  have hδ_r : δ ≤ δ2 := by
    change (if δ1 ≤ δ2 then δ1 else δ2) ≤ δ2
    split
    · rename_i h; exact h
    · exact Real.le_refl _
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hdiff : (f (x + h) + g (x + h)) - (f x + g x) - (df + dg) * h =
      (f (x + h) - f x - df * h) + (g (x + h) - g x - dg * h) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.add_mul, Real.neg_add]
    have h4 : ∀ p q r s : Real, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Real.add_assoc p, ← Real.add_assoc q, Real.add_comm q r, Real.add_assoc r, ← Real.add_assoc p]
    rw [h4 (f (x + h)) (g (x + h)) (-f x) (-g x), h4 (f (x + h) + -f x) (g (x + h) + -g x) (-(df * h)) (-(dg * h))]
  rw [hdiff]
  have s1 := h1 h (Real.le_trans hh hδ_l)
  have s2 := h2 h (Real.le_trans hh hδ_r)
  have hsum := Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add s1 s2)
  rw [← Real.add_mul, Real.half_add_half] at hsum; exact hsum

theorem HasRealDerivAt.mul {f g : Real → Real} {df dg x : Real}
    (hf : HasRealDerivAt f df x) (hg : HasRealDerivAt g dg x) :
    HasRealDerivAt (fun t => f t * g t) (df * g x + f x * dg) x := fun ε hε => by
  -- Bound |f(x+h) - f(x)| ≤ (|df| + 1)|h| for |h| ≤ δ0
  obtain ⟨δ0, hδ0, hf0⟩ := hf 1 Real.zero_lt_one
  let M : Real := Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg + 1
  have hM_pos : (0 : Real) < M := by
    have hnn : (0 : Real) ≤ Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg :=
      Real.le_trans (Real.le_refl 0) (by
        have s1 : (0 : Real) ≤ Real.abs (g x) + Real.abs (f x) := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (Real.abs_nonneg _) (Real.abs_nonneg _)
        have s2 : (0 : Real) ≤ Real.abs df + Real.abs dg := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (Real.abs_nonneg _) (Real.abs_nonneg _)
        have s3 := Real.add_le_add s1 s2; rw [Real.zero_add, ← Real.add_assoc] at s3; exact s3)
    exact Real.lt_of_le_of_lt hnn (by have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  have h4eq22 : (4 : Real) = 2 * 2 := Real.ofNat_mul 2 2
  have h4pos : (0 : Real) < 4 := by rw [h4eq22]; exact Real.mul_pos Real.two_pos Real.two_pos
  have hεM : (0 : Real) < ε / (4 * M) := Real.div_pos hε (Real.mul_pos h4pos hM_pos)
  obtain ⟨δ1, hδ1, hf1⟩ := hf _ hεM
  obtain ⟨δ2, hδ2, hg1⟩ := hg _ hεM
  obtain ⟨δ3, hδ3, hg0⟩ := hg 1 Real.zero_lt_one
  -- Pick δ = min(δ0, δ1, δ2, δ3, ε / (4 * (|df|+1) * (|dg|+1)))
  let B : Real := (Real.abs df + 1) * (Real.abs dg + 1)
  have hB_pos : (0 : Real) < B := Real.mul_pos
    (Real.lt_of_le_of_lt (Real.abs_nonneg df) (by have := Real.add_lt_add_right Real.zero_lt_one (Real.abs df); rw [Real.zero_add, Real.add_comm 1] at this; exact this))
    (Real.lt_of_le_of_lt (Real.abs_nonneg dg) (by have := Real.add_lt_add_right Real.zero_lt_one (Real.abs dg); rw [Real.zero_add, Real.add_comm 1] at this; exact this))
  let δ4 : Real := ε / (2 * B)
  have hδ4 : (0 : Real) < δ4 := Real.div_pos hε (Real.mul_pos Real.two_pos hB_pos)
  open Classical in
  let min2 (u v : Real) : Real := if u ≤ v then u else v
  let δ := min2 (min2 δ0 δ1) (min2 (min2 δ2 δ3) δ4)
  have hmin2_pos : ∀ {u v : Real}, (0 : Real) < u → (0 : Real) < v → (0 : Real) < min2 u v := fun hu hv => by
    change (0 : Real) < if _ then _ else _; split <;> assumption
  have hmin2_l : ∀ u v : Real, min2 u v ≤ u := fun u v => by
    change (if u ≤ v then u else v) ≤ u; split
    · exact Real.le_refl _
    · rename_i h; exact (Real.lt_of_not_le h).1
  have hmin2_r : ∀ u v : Real, min2 u v ≤ v := fun u v => by
    change (if u ≤ v then u else v) ≤ v; split
    · rename_i h; exact h
    · exact Real.le_refl _
  refine ⟨δ, hmin2_pos (hmin2_pos hδ0 hδ1) (hmin2_pos (hmin2_pos hδ2 hδ3) hδ4), fun h hh => ?_⟩
  have hh0 : Real.abs h ≤ δ0 := Real.le_trans hh (Real.le_trans (hmin2_l _ _) (hmin2_l _ _))
  have hh1 : Real.abs h ≤ δ1 := Real.le_trans hh (Real.le_trans (hmin2_l _ _) (hmin2_r _ _))
  have hh2 : Real.abs h ≤ δ2 := Real.le_trans hh (Real.le_trans (hmin2_r _ _) (Real.le_trans (hmin2_l _ _) (hmin2_l _ _)))
  have hh3 : Real.abs h ≤ δ3 := Real.le_trans hh (Real.le_trans (hmin2_r _ _) (Real.le_trans (hmin2_l _ _) (hmin2_r _ _)))
  have hh4 : Real.abs h ≤ δ4 := Real.le_trans hh (Real.le_trans (hmin2_r _ _) (hmin2_r _ _))
  -- Identity: f(x+h)g(x+h) - f(x)g(x) - (df g(x) + f(x) dg)h
  --         = (f(x+h)-f(x)-df*h)*g(x) + f(x)*(g(x+h)-g(x)-dg*h) + (f(x+h)-f(x))*(g(x+h)-g(x))
  have hid : f (x + h) * g (x + h) - f x * g x - (df * g x + f x * dg) * h =
      (f (x + h) - f x - df * h) * g x + (f x * (g (x + h) - g x - dg * h) + (f (x + h) - f x) * (g (x + h) - g x)) := by
    have hexp : ∀ a1 a0 b1 b0 da db : Real,
        a1 * b1 - a0 * b0 - (da * b0 + a0 * db) * h =
        (a1 - a0 - da * h) * b0 + (a0 * (b1 - b0 - db * h) + (a1 - a0) * (b1 - b0)) := fun a1 a0 b1 b0 da db => by
      -- Expand RHS cleanly
      have h1 : (a1 - a0 - da * h) * b0 = a1 * b0 + -(a0 * b0) + -(da * b0 * h) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.add_mul, Real.neg_mul, Real.neg_mul,
            Real.mul_assoc da h b0, Real.mul_comm h b0, ← Real.mul_assoc da b0 h]
      have h2 : a0 * (b1 - b0 - db * h) = a0 * b1 + -(a0 * b0) + -(a0 * db * h) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.mul_add, Real.mul_add, Real.mul_neg, Real.mul_neg, ← Real.mul_assoc a0 db h]
      have h3 : (a1 - a0) * (b1 - b0) = a1 * b1 + -(a1 * b0) + (-(a0 * b1) + a0 * b0) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.mul_add,
            Real.mul_neg, Real.neg_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg]
      rw [h1, h2, h3, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.neg_add]
      -- Simplify RHS by cancelling a1*b0, a0*b1, and one a0*b0
      have hmid : (a0 * b1 + -(a0 * b0) + -(a0 * db * h)) + (a1 * b1 + -(a1 * b0) + (-(a0 * b1) + a0 * b0)) =
          a1 * b1 + -(a1 * b0) + -(a0 * db * h) := by
        calc (a0 * b1 + -(a0 * b0) + -(a0 * db * h)) + (a1 * b1 + -(a1 * b0) + (-(a0 * b1) + a0 * b0))
            = (a0 * b1 + -(a0 * b1)) + (-(a0 * b0) + a0 * b0) + (a1 * b1 + -(a1 * b0) + -(a0 * db * h)) := by
              -- use 2-way rearrangement
              have h4 : ∀ p q r s : Real, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
                rw [Real.add_assoc p, ← Real.add_assoc q, Real.add_comm q r, Real.add_assoc r, ← Real.add_assoc p]
              rw [Real.add_comm (a1 * b1 + -(a1 * b0)), h4 (a0 * b1 + -(a0 * b0)) (-(a0 * db * h)) (-(a0 * b1) + a0 * b0) (a1 * b1 + -(a1 * b0)),
                  h4 (a0 * b1) (-(a0 * b0)) (-(a0 * b1)) (a0 * b0), Real.add_comm (-(a0 * db * h))]
          _ = a1 * b1 + -(a1 * b0) + -(a0 * db * h) := by
              rw [Real.add_neg_cancel, Real.add_comm (-(a0 * b0)), Real.add_neg_cancel, Real.zero_add, Real.zero_add]
      rw [hmid]
      have h4 : ∀ p q r s : Real, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
        rw [Real.add_assoc p, ← Real.add_assoc q, Real.add_comm q r, Real.add_assoc r, ← Real.add_assoc p]
      calc a1 * b1 + -(a0 * b0) + (-(da * b0 * h) + -(a0 * db * h))
          = (a1 * b0 + -(a1 * b0)) + (a1 * b1 + -(a0 * b0) + (-(da * b0 * h) + -(a0 * db * h))) := by
            rw [Real.add_neg_cancel, Real.zero_add]
        _ = (a1 * b0 + -(a0 * b0) + -(da * b0 * h)) + (a1 * b1 + -(a1 * b0) + -(a0 * db * h)) := by
            have hstep1 : (a1 * b0 + -(a1 * b0)) + (a1 * b1 + -(a0 * b0) + (-(da * b0 * h) + -(a0 * db * h))) =
                (a1 * b0 + (a1 * b1 + -(a0 * b0))) + (-(a1 * b0) + (-(da * b0 * h) + -(a0 * db * h))) :=
              h4 _ _ _ _
            rw [hstep1]
            have hstep2 : a1 * b0 + (a1 * b1 + -(a0 * b0)) = (a1 * b0 + -(a0 * b0)) + a1 * b1 := by
              rw [Real.add_comm (a1 * b1), ← Real.add_assoc]
            have hstep3 : -(a1 * b0) + (-(da * b0 * h) + -(a0 * db * h)) = -(da * b0 * h) + (-(a1 * b0) + -(a0 * db * h)) := by
              rw [← Real.add_assoc, Real.add_comm (-(a1 * b0)), Real.add_assoc]
            rw [hstep2, hstep3, h4 (a1 * b0 + -(a0 * b0)) (a1 * b1) (-(da * b0 * h)) (-(a1 * b0) + -(a0 * db * h)),
                ← Real.add_assoc (a1 * b1)]
    exact hexp _ _ _ _ _ _
  rw [hid]
  have hgx_le : Real.abs (g x) ≤ M := by
    have hnn : (0 : Real) ≤ Real.abs (f x) + Real.abs df + Real.abs dg + 1 := by
      have s1 : (0 : Real) ≤ Real.abs (f x) + Real.abs df := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (Real.abs_nonneg _) (Real.abs_nonneg _)
      have s2 : (0 : Real) ≤ Real.abs dg + 1 := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (Real.abs_nonneg _) Real.zero_lt_one.1
      have s3 := Real.add_le_add s1 s2; rw [Real.zero_add, ← Real.add_assoc] at s3; exact s3
    show Real.abs (g x) ≤ Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg + 1
    have hrearr : Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg + 1 =
        Real.abs (g x) + (Real.abs (f x) + Real.abs df + Real.abs dg + 1) := by
      rw [Real.add_assoc (Real.abs (g x)), Real.add_assoc (Real.abs (g x)), Real.add_assoc (Real.abs (g x))]
    rw [hrearr]
    have h := Real.add_le_add_right hnn (Real.abs (g x)); rw [Real.zero_add, Real.add_comm _ (Real.abs (g x))] at h; exact h
  have hfx_le : Real.abs (f x) ≤ M := by
    have hnn : (0 : Real) ≤ Real.abs (g x) + Real.abs df + Real.abs dg + 1 := by
      have s1 : (0 : Real) ≤ Real.abs (g x) + Real.abs df := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (Real.abs_nonneg _) (Real.abs_nonneg _)
      have s2 : (0 : Real) ≤ Real.abs dg + 1 := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (Real.abs_nonneg _) Real.zero_lt_one.1
      have s3 := Real.add_le_add s1 s2; rw [Real.zero_add, ← Real.add_assoc] at s3; exact s3
    show Real.abs (f x) ≤ Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg + 1
    have hrearr : Real.abs (g x) + Real.abs (f x) + Real.abs df + Real.abs dg + 1 =
        Real.abs (f x) + (Real.abs (g x) + Real.abs df + Real.abs dg + 1) := by
      rw [Real.add_comm (Real.abs (g x)) (Real.abs (f x)), Real.add_assoc (Real.abs (f x)),
          Real.add_assoc (Real.abs (f x)), Real.add_assoc (Real.abs (f x))]
    rw [hrearr]
    have h := Real.add_le_add_right hnn (Real.abs (f x)); rw [Real.zero_add, Real.add_comm _ (Real.abs (f x))] at h; exact h
  have h4M_eq : ε / (4 * M) * M = ε / 4 := by
    rw [Real.div_def, Real.mul_assoc]
    have h4ne : (4 : Real) ≠ 0 := fun h => h4pos.2 h.symm
    have h4Mne : 4 * M ≠ 0 := fun h => (Real.mul_pos h4pos hM_pos).2 h.symm
    have hinv_eq : Real.inv (4 * M) * M = Real.inv 4 := by
      have h1 : (4 : Real) * (Real.inv (4 * M) * M) = 1 := by
        rw [← Real.mul_assoc 4, Real.mul_comm 4 (Real.inv (4 * M)), Real.mul_assoc (Real.inv (4 * M)),
            Real.mul_comm (Real.inv (4 * M)), Real.mul_inv_cancel h4Mne]
      calc Real.inv (4 * M) * M = 1 * (Real.inv (4 * M) * M) := (Real.one_mul _).symm
        _ = (Real.inv 4 * 4) * (Real.inv (4 * M) * M) := by rw [Real.mul_comm (Real.inv 4), Real.mul_inv_cancel h4ne]
        _ = Real.inv 4 * (4 * (Real.inv (4 * M) * M)) := Real.mul_assoc _ _ _
        _ = Real.inv 4 * 1 := by rw [h1]
        _ = Real.inv 4 := Real.mul_one _
    rw [hinv_eq, Real.div_def]
  have ht1 : Real.abs ((f (x + h) - f x - df * h) * g x) ≤ (ε / 4) * Real.abs h := by
    rw [Real.abs_mul]
    have s1 := Real.mul_le_mul_of_nonneg_right (hf1 h hh1) (Real.abs_nonneg (g x))
    have s2 := Real.mul_le_mul_of_nonneg_left hgx_le (Real.mul_nonneg hεM.1 (Real.abs_nonneg h))
    have s3 : ε / (4 * M) * Real.abs h * M = (ε / 4) * Real.abs h := by
      rw [Real.mul_assoc, Real.mul_comm (Real.abs h) M, ← Real.mul_assoc, h4M_eq]
    rw [s3] at s2; exact Real.le_trans s1 s2
  have ht2 : Real.abs (f x * (g (x + h) - g x - dg * h)) ≤ (ε / 4) * Real.abs h := by
    rw [Real.abs_mul, Real.mul_comm]
    have s1 := Real.mul_le_mul_of_nonneg_right (hg1 h hh2) (Real.abs_nonneg (f x))
    have s2 := Real.mul_le_mul_of_nonneg_left hfx_le (Real.mul_nonneg hεM.1 (Real.abs_nonneg h))
    have s3 : ε / (4 * M) * Real.abs h * M = (ε / 4) * Real.abs h := by
      rw [Real.mul_assoc, Real.mul_comm (Real.abs h) M, ← Real.mul_assoc, h4M_eq]
    rw [s3] at s2; exact Real.le_trans s1 s2
  have ht3 : Real.abs ((f (x + h) - f x) * (g (x + h) - g x)) ≤ (ε / 2) * Real.abs h := by
    rw [Real.abs_mul]
    have hdf : Real.abs (f (x + h) - f x) ≤ (Real.abs df + 1) * Real.abs h := by
      have heq : f (x + h) - f x = (f (x + h) - f x - df * h) + df * h := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(df * h)), Real.add_neg_cancel, Real.add_zero]
      conv => lhs; rw [heq]
      have h1 := Real.le_trans (Real.abs_add_le (f (x + h) - f x - df * h) (df * h))
        (Real.add_le_add (hf0 h hh0) (by rw [Real.abs_mul]; exact Real.le_refl _))
      rw [Real.one_mul, Real.add_comm (Real.abs h)] at h1
      have h2 : Real.abs df * Real.abs h + Real.abs h = (Real.abs df + 1) * Real.abs h := by
        rw [Real.add_mul, Real.one_mul]
      rwa [h2] at h1
    have hdg : Real.abs (g (x + h) - g x) ≤ (Real.abs dg + 1) * Real.abs h := by
      have heq : g (x + h) - g x = (g (x + h) - g x - dg * h) + dg * h := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(dg * h)), Real.add_neg_cancel, Real.add_zero]
      conv => lhs; rw [heq]
      have h1 := Real.le_trans (Real.abs_add_le (g (x + h) - g x - dg * h) (dg * h))
        (Real.add_le_add (hg0 h hh3) (by rw [Real.abs_mul]; exact Real.le_refl _))
      rw [Real.one_mul, Real.add_comm (Real.abs h)] at h1
      have h2 : Real.abs dg * Real.abs h + Real.abs h = (Real.abs dg + 1) * Real.abs h := by
        rw [Real.add_mul, Real.one_mul]
      rwa [h2] at h1
    have hprod := Real.le_trans (Real.mul_le_mul_of_nonneg_right hdf (Real.abs_nonneg _))
      (Real.mul_le_mul_of_nonneg_left hdg (Real.mul_nonneg (Real.le_trans (Real.abs_nonneg df) (by have := Real.add_le_add_right Real.zero_lt_one.1 (Real.abs df); rw [Real.zero_add, Real.add_comm 1] at this; exact this)) (Real.abs_nonneg h)))
    have hrearr : (Real.abs df + 1) * Real.abs h * ((Real.abs dg + 1) * Real.abs h) = B * Real.abs h * Real.abs h := by
      show (Real.abs df + 1) * Real.abs h * ((Real.abs dg + 1) * Real.abs h) = ((Real.abs df + 1) * (Real.abs dg + 1)) * Real.abs h * Real.abs h
      rw [Real.mul_assoc, ← Real.mul_assoc (Real.abs h), Real.mul_comm (Real.abs h) (Real.abs dg + 1),
          Real.mul_assoc (Real.abs dg + 1), ← Real.mul_assoc, ← Real.mul_assoc]
    rw [hrearr] at hprod
    have hBδ4 : B * Real.abs h ≤ ε / 2 := by
      have s1 := Real.mul_le_mul_of_nonneg_left hh4 hB_pos.1
      have s2 : B * δ4 = ε / 2 := by
        show B * (ε / (2 * B)) = ε / 2
        rw [Real.div_def]
        have h2Bne : 2 * B ≠ 0 := fun h => (Real.mul_pos Real.two_pos hB_pos).2 h.symm
        have h2ne : (2 : Real) ≠ 0 := fun h => Real.two_pos.2 h.symm
        have hinv : B * Real.inv (2 * B) = Real.inv 2 := by
          have h1 : 2 * (B * Real.inv (2 * B)) = 1 := by rw [← Real.mul_assoc, Real.mul_inv_cancel h2Bne]
          calc B * Real.inv (2 * B) = 1 * (B * Real.inv (2 * B)) := (Real.one_mul _).symm
            _ = (Real.inv 2 * 2) * (B * Real.inv (2 * B)) := by rw [Real.mul_comm (Real.inv 2), Real.mul_inv_cancel h2ne]
            _ = Real.inv 2 * (2 * (B * Real.inv (2 * B))) := Real.mul_assoc _ _ _
            _ = Real.inv 2 * 1 := by rw [h1]
            _ = Real.inv 2 := Real.mul_one _
        rw [Real.mul_comm ε, ← Real.mul_assoc, hinv, Real.mul_comm, Real.div_def]
      rwa [s2] at s1
    exact Real.le_trans hprod (Real.mul_le_mul_of_nonneg_right hBδ4 (Real.abs_nonneg h))
  have hsum := Real.le_trans (Real.abs_add_le _ _)
    (Real.add_le_add ht1 (Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add ht2 ht3)))
  have h44 : ε / 4 + (ε / 4 + ε / 2) = ε := by
    have h4eq : ε / 4 + ε / 4 = ε / 2 := by
      rw [Real.div_def, Real.div_def, ← Real.mul_add]
      have h11 : Real.inv 4 + Real.inv 4 = Real.inv 2 := by
        have h2ne : (2 : Real) ≠ 0 := fun h => Real.two_pos.2 h.symm
        have h4ne : (4 : Real) ≠ 0 := fun h => h4pos.2 h.symm
        have h1 : 2 * (Real.inv 4 + Real.inv 4) = 1 := by
          rw [← Real.mul_one (Real.inv 4), ← Real.mul_add (Real.inv 4), Real.one_add_one,
              Real.mul_comm (Real.inv 4) 2, ← Real.mul_assoc, ← h4eq22, Real.mul_inv_cancel h4ne]
        calc Real.inv 4 + Real.inv 4 = 1 * (Real.inv 4 + Real.inv 4) := (Real.one_mul _).symm
          _ = (Real.inv 2 * 2) * (Real.inv 4 + Real.inv 4) := by rw [Real.mul_comm (Real.inv 2), Real.mul_inv_cancel h2ne]
          _ = Real.inv 2 * (2 * (Real.inv 4 + Real.inv 4)) := Real.mul_assoc _ _ _
          _ = Real.inv 2 * 1 := by rw [h1]
          _ = Real.inv 2 := Real.mul_one _
      rw [h11]
    rw [← Real.add_assoc, h4eq, Real.half_add_half]
  rw [← Real.add_mul, ← Real.add_mul, h44] at hsum; exact hsum

/-! ## Section 4: Series, Power Series Entireness, and Complex Exponential -/

theorem Real.monotone_bounded_cauchy {u : Nat → Real} {B : Real}
    (hmono : ∀ n : Nat, u n ≤ u (n + 1)) (hbnd : ∀ n : Nat, u n ≤ B) :
    ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs (u m - u n) ≤ ε := by
  have hle : ∀ m n : Nat, m ≤ n → u m ≤ u n := fun m n hmn => by
    induction hmn with
    | refl => exact Real.le_refl _
    | step _ ih => exact Real.le_trans ih (hmono _)
  intro ε hε
  exact Classical.byContradiction fun hnot => by
    -- If not Cauchy, for every N there exist m, n ≥ N with |u m - u n| > ε, hence ∃ n ≥ N, u n > u N + ε
    have hstep : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ u N + ε ≤ u n := fun N =>
      Classical.byContradiction fun hno => hnot ⟨N, fun m n hm hn => by
        by_cases hmn : m ≤ n
        · rw [Real.abs_sub_comm, Real.abs_of_nonneg (by have := Real.add_le_add_right (hle m n hmn) (-u m); rw [Real.add_neg_cancel] at this; exact this)]
          have hlt : u n < u N + ε := Real.lt_of_not_le (fun h => hno ⟨n, hn, h⟩)
          have h1 : u n - u m ≤ u n - u N := Real.add_le_add (Real.le_refl _) (Real.neg_le_neg (hle N m hm))
          have h2 : u n - u N ≤ ε := by
            have := Real.add_le_add_right hlt.1 (-u N)
            rw [Real.add_comm (u N) ε, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this; exact this
          exact Real.le_trans h1 h2
        · have hnm : n ≤ m := by omega
          rw [Real.abs_of_nonneg (by have := Real.add_le_add_right (hle n m hnm) (-u n); rw [Real.add_neg_cancel] at this; exact this)]
          have hlt : u m < u N + ε := Real.lt_of_not_le (fun h => hno ⟨m, hm, h⟩)
          have h1 : u m - u n ≤ u m - u N := Real.add_le_add (Real.le_refl _) (Real.neg_le_neg (hle N n hn))
          have h2 : u m - u N ≤ ε := by
            have := Real.add_le_add_right hlt.1 (-u N)
            rw [Real.add_comm (u N) ε, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this; exact this
          exact Real.le_trans h1 h2⟩
    let idx : Nat → Nat := fun k => Nat.rec 0 (fun _ prev => Classical.choose (hstep prev)) k
    have hgrow : ∀ k : Nat, u 0 + Real.ofNat k * ε ≤ u (idx k) := fun k => by
      induction k with
      | zero =>
        change u 0 + 0 * ε ≤ u 0
        rw [Real.zero_mul, Real.add_zero]; exact Real.le_refl _
      | succ k ih =>
        have hs := (Classical.choose_spec (hstep (idx k))).2
        have h1 : Real.ofNat (k + 1) * ε = Real.ofNat k * ε + ε := by
          rw [Real.ofNat_add k 1, Real.add_mul]
          change Real.ofNat k * ε + 1 * ε = Real.ofNat k * ε + ε
          rw [Real.one_mul]
        rw [h1, ← Real.add_assoc]
        exact Real.le_trans (Real.add_le_add_right ih ε) hs
    obtain ⟨K, hK⟩ := Real.archimedean ((B - u 0) / ε)
    have hK1 : (B - u 0) / ε < Real.ofNat (K + 1) := by
      have h1 : Real.ofNat K < Real.ofNat (K + 1) := by
        rw [Real.ofNat_add K 1]
        have := Real.add_lt_add_right Real.zero_lt_one (Real.ofNat K)
        rw [Real.zero_add, Real.add_comm 1] at this; exact this
      exact Real.lt_of_le_of_lt hK h1
    have hmul := Real.mul_le_mul_of_nonneg_right hK1.1 hε.1
    have hcancel : (B - u 0) / ε * ε = B - u 0 := by
      rw [Real.div_def, Real.mul_assoc, Real.mul_comm (Real.inv ε) ε, Real.mul_inv_cancel (fun h => hε.2 h.symm), Real.mul_one]
    have hlt_mul : B - u 0 < Real.ofNat (K + 1) * ε := by
      refine ⟨hcancel ▸ hmul, fun heq => hK1.2 ?_⟩
      have h1 := congrArg (· * Real.inv ε) heq
      rw [Real.mul_assoc, Real.mul_inv_cancel (fun h => hε.2 h.symm), Real.mul_one] at h1
      exact h1
    have hB_lt : B < u 0 + Real.ofNat (K + 1) * ε := by
      have h1 := Real.add_lt_add_right hlt_mul (u 0)
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-u 0) (u 0), Real.add_neg_cancel, Real.add_zero, Real.add_comm _ (u 0)] at h1
      exact h1
    exact Real.not_le_of_lt hB_lt (Real.le_trans (hgrow (K + 1)) (hbnd (idx (K + 1))))

theorem sumC_sub_abs_le (f : Nat → C) {m n : Nat} (hmn : m ≤ n) :
    C.abs (sumC f n - sumC f m) ≤ sumR (fun k => C.abs (f k)) n - sumR (fun k => C.abs (f k)) m := by
  induction hmn with
  | refl => rw [C.sub_self, Real.sub_self, (C.abs_eq_zero_iff 0).mpr rfl]; exact Real.le_refl 0
  | @step n hmn ih =>
    change C.abs ((sumC f n + f n) - sumC f m) ≤ (sumR (fun k => C.abs (f k)) n + C.abs (f n)) - sumR (fun k => C.abs (f k)) m
    have h1 : (sumC f n + f n) - sumC f m = (sumC f n - sumC f m) + f n := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, C.add_comm (f n), ← C.add_assoc]
    have h2 : (sumR (fun k => C.abs (f k)) n + C.abs (f n)) - sumR (fun k => C.abs (f k)) m =
        (sumR (fun k => C.abs (f k)) n - sumR (fun k => C.abs (f k)) m) + C.abs (f n) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (C.abs (f n)), ← Real.add_assoc]
    rw [h1, h2]
    exact Real.le_trans (C.abs_add_le _ _) (Real.add_le_add_right ih (C.abs (f n)))

theorem exists_hasSumC_of_bounded {f : Nat → C} {B : Real}
    (hb : ∀ N : Nat, sumR (fun k => C.abs (f k)) N ≤ B) :
    ∃ S : C, HasSumC f S ∧ C.abs S ≤ B := by
  have hmono : ∀ n : Nat, sumR (fun k => C.abs (f k)) n ≤ sumR (fun k => C.abs (f k)) (n + 1) := fun n => by
    change sumR (fun k => C.abs (f k)) n ≤ sumR (fun k => C.abs (f k)) n + C.abs (f n)
    have := Real.add_le_add_right (C.abs_nonneg (f n)) (sumR (fun k => C.abs (f k)) n)
    rw [Real.zero_add, Real.add_comm] at this; exact this
  have hrc := Real.monotone_bounded_cauchy hmono hb
  have hcc : ∀ ε : Real, (0 : Real) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → C.abs (sumC f m - sumC f n) ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hrc ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    by_cases hmn : m ≤ n
    · rw [C.abs_sub_comm]
      have h1 := sumC_sub_abs_le f hmn
      have h2 := Real.le_trans h1 (Real.le_abs_self _)
      exact Real.le_trans h2 (hN n m hn hm)
    · have hnm : n ≤ m := by omega
      have h1 := sumC_sub_abs_le f hnm
      have h2 := Real.le_trans h1 (Real.le_abs_self _)
      exact Real.le_trans h2 (hN m n hm hn)
  obtain ⟨S, hS⟩ := C.complete hcc
  refine ⟨S, hS, ?_⟩
  exact Classical.byContradiction fun hnot => by
    have hlt : B < C.abs S := Real.lt_of_not_le hnot
    have hε : (0 : Real) < (C.abs S - B) / 2 := Real.div_pos (Real.sub_pos_of_lt hlt) Real.two_pos
    obtain ⟨N, hN⟩ := hS _ hε
    have hSN := hN N (Nat.le_refl N)
    have hsumN : C.abs (sumC f N) ≤ B := by
      have h1 := sumC_sub_abs_le f (Nat.zero_le N)
      have h0C : sumC f N - sumC f 0 = sumC f N := by
        change sumC f N - 0 = sumC f N
        have hneg0 : -(0 : C) = 0 := C.ext (by change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
                                          (by change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
        rw [C.sub_eq_add_neg, hneg0, C.add_zero]
      have h0R : sumR (fun k => C.abs (f k)) N - sumR (fun k => C.abs (f k)) 0 = sumR (fun k => C.abs (f k)) N := by
        change sumR (fun k => C.abs (f k)) N - 0 = sumR (fun k => C.abs (f k)) N
        have hneg0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rw [Real.sub_eq_add_neg, hneg0, Real.add_zero]
      rw [h0C, h0R] at h1
      exact Real.le_trans h1 (hb N)
    have htri : C.abs S ≤ C.abs (sumC f N) + C.abs (sumC f N - S) := by
      have h : S = sumC f N + (S - sumC f N) := by
        rw [C.sub_eq_add_neg, C.add_comm S, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
      conv => lhs; rw [h]
      rw [C.abs_sub_comm (sumC f N) S]
      exact C.abs_add_le _ _
    have hle : C.abs S ≤ B + (C.abs S - B) / 2 := Real.le_trans htri (Real.add_le_add hsumN hSN)
    have hsub := Real.add_le_add_right hle (-B)
    rw [Real.add_comm B, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at hsub
    have hhalf : (C.abs S - B) / 2 < C.abs S - B := by
      have := Real.add_lt_add_right hε ((C.abs S - B) / 2)
      rwa [Real.zero_add, Real.half_add_half] at this
    exact Real.not_le_of_lt hhalf hsub

theorem sumR_half_pow_le (N : Nat) : sumR (fun k => Real.inv ((2 : Real) ^ k)) N ≤ 2 := by
  have hclosed : ∀ n : Nat, sumR (fun k => Real.inv ((2 : Real) ^ k)) n + Real.inv ((2 : Real) ^ n) * 2 = 2 := fun n => by
    induction n with
    | zero =>
      change 0 + Real.inv 1 * 2 = 2
      have hinv1 : Real.inv 1 = 1 := by
        have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
      rw [hinv1, Real.one_mul, Real.zero_add]
    | succ n ih =>
      change sumR (fun k => Real.inv ((2 : Real) ^ k)) n + Real.inv ((2 : Real) ^ n) + Real.inv ((2 : Real) ^ (n + 1)) * 2 = 2
      have hstep : Real.inv ((2 : Real) ^ (n + 1)) * 2 = Real.inv ((2 : Real) ^ n) := by
        have hpos1 := Real.pow_pos Real.two_pos n
        have hpos2 := Real.pow_pos Real.two_pos (n + 1)
        have h1 : (2 : Real) ^ n * (Real.inv ((2 : Real) ^ (n + 1)) * 2) = 1 := by
          rw [Real.mul_comm (Real.inv _) 2, ← Real.mul_assoc]
          exact Real.mul_inv_cancel (fun h => hpos2.2 h.symm)
        calc Real.inv ((2 : Real) ^ (n + 1)) * 2
            = 1 * (Real.inv ((2 : Real) ^ (n + 1)) * 2) := (Real.one_mul _).symm
          _ = (Real.inv ((2 : Real) ^ n) * (2 : Real) ^ n) * (Real.inv ((2 : Real) ^ (n + 1)) * 2) := by
              rw [Real.mul_comm (Real.inv ((2 : Real) ^ n)), Real.mul_inv_cancel (fun h => hpos1.2 h.symm)]
          _ = Real.inv ((2 : Real) ^ n) * ((2 : Real) ^ n * (Real.inv ((2 : Real) ^ (n + 1)) * 2)) := Real.mul_assoc _ _ _
          _ = Real.inv ((2 : Real) ^ n) * 1 := by rw [h1]
          _ = Real.inv ((2 : Real) ^ n) := Real.mul_one _
      rw [hstep, Real.add_assoc]
      have h2eq : Real.inv ((2 : Real) ^ n) + Real.inv ((2 : Real) ^ n) = Real.inv ((2 : Real) ^ n) * 2 := by
        rw [← Real.one_add_one, Real.mul_add, Real.mul_one]
      rw [h2eq]; exact ih
  have hpos : (0 : Real) ≤ Real.inv ((2 : Real) ^ N) * 2 :=
    Real.mul_nonneg (Real.inv_pos (Real.pow_pos Real.two_pos N)).1 Real.two_pos.1
  have h := Real.add_le_add_right hpos (sumR (fun k => Real.inv ((2 : Real) ^ k)) N)
  rw [Real.zero_add, Real.add_comm _ (sumR _ N), hclosed N] at h; exact h

theorem sumR_le_sumR {f g : Nat → Real} (h : ∀ k : Nat, f k ≤ g k) (N : Nat) :
    sumR f N ≤ sumR g N := by
  induction N with
  | zero => exact Real.le_refl 0
  | succ n ih => exact Real.add_le_add ih (h n)

theorem sumR_mul_left (c : Real) (f : Nat → Real) (N : Nat) :
    sumR (fun k => c * f k) N = c * sumR f N := by
  induction N with
  | zero => change 0 = c * 0; rw [Real.mul_zero]
  | succ n ih => change sumR (fun k => c * f k) n + c * f n = c * (sumR f n + f n); rw [ih, Real.mul_add]

theorem sumC_add (f g : Nat → C) (N : Nat) :
    sumC (fun k => f k + g k) N = sumC f N + sumC g N := by
  induction N with
  | zero => change 0 = 0 + 0; rw [C.zero_add]
  | succ n ih =>
    change sumC (fun k => f k + g k) n + (f n + g n) = (sumC f n + f n) + (sumC g n + g n)
    rw [ih, C.add_assoc (sumC f n), ← C.add_assoc (sumC g n), C.add_comm (sumC g n) (f n),
        C.add_assoc (f n), ← C.add_assoc (sumC f n)]

theorem sumC_mul_left (a : C) (f : Nat → C) (N : Nat) :
    sumC (fun k => a * f k) N = a * sumC f N := by
  induction N with
  | zero => change 0 = a * 0; rw [C.mul_zero]
  | succ n ih => change sumC (fun k => a * f k) n + a * f n = a * (sumC f n + f n); rw [ih, C.mul_add]

theorem HasSumC.add {f g : Nat → C} {Sf Sg : C} (hf : HasSumC f Sf) (hg : HasSumC g Sg) :
    HasSumC (fun k => f k + g k) (Sf + Sg) := fun ε hε => by
  have hε2 := Real.div_pos hε Real.two_pos
  obtain ⟨N1, hN1⟩ := hf _ hε2
  obtain ⟨N2, hN2⟩ := hg _ hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rw [sumC_add]
  have hdiff : (sumC f n + sumC g n) - (Sf + Sg) = (sumC f n - Sf) + (sumC g n - Sg) := by
    have hneg : -(Sf + Sg) = -Sf + -Sg := C.ext (Real.neg_add _ _) (Real.neg_add _ _)
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, hneg,
        C.add_assoc, ← C.add_assoc (sumC g n), C.add_comm (sumC g n) (-Sf), C.add_assoc (-Sf), ← C.add_assoc]
  rw [hdiff]
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := Real.add_le_add s1 s2; rw [Real.half_add_half] at hsum
  exact Real.le_trans (C.abs_add_le _ _) hsum

theorem HasSumC.mul_left {f : Nat → C} {S : C} (a : C) (hf : HasSumC f S) :
    HasSumC (fun k => a * f k) (a * S) := fun ε hε => by
  by_cases ha : a = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [sumC_mul_left, ha, C.zero_mul, C.zero_mul, C.sub_self, (C.abs_eq_zero_iff 0).mpr rfl]; exact hε.1
  · have ha_pos : (0 : Real) < C.abs a := ⟨C.abs_nonneg a, fun h0 => ha ((C.abs_eq_zero_iff a).mp h0.symm)⟩
    obtain ⟨N, hN⟩ := hf (ε / C.abs a) (Real.div_pos hε ha_pos)
    refine ⟨N, fun n hn => ?_⟩
    rw [sumC_mul_left]
    have hdiff : a * sumC f n - a * S = a * (sumC f n - S) := by
      have hneg : a * (-S) = -(a * S) := C.ext
        (by change a.re * (-S.re) - a.im * (-S.im) = -(a.re * S.re - a.im * S.im)
            rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add])
        (by change a.re * (-S.im) + a.im * (-S.re) = -(a.re * S.im + a.im * S.re)
            rw [Real.mul_neg, Real.mul_neg, Real.neg_add])
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add, hneg]
    rw [hdiff, C.abs_mul]
    have hm := Real.mul_le_mul_of_nonneg_left (hN n hn) ha_pos.1
    have hcancel : C.abs a * (ε / C.abs a) = ε := by
      rw [Real.div_def, Real.mul_comm ε, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => ha_pos.2 h.symm), Real.one_mul]
    rwa [hcancel] at hm

/-! ### Power Series with Infinite Radius of Convergence -/

def descFact (k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (k + m + 1) * descFact k m

theorem descFact_step (k m : Nat) : (k + 1) * descFact (k + 1) m = descFact k (m + 1) := by
  induction m with
  | zero => unfold descFact; unfold descFact; omega
  | succ m ih =>
    unfold descFact
    have h1 : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    rw [h1]; grind

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

theorem descFact_le_pow (k m : Nat) : descFact k m ≤ (2 ^ m) ^ (k + m) := by
  have h1 : ∀ j : Nat, descFact k j ≤ (2 ^ (k + j)) ^ j := fun j => by
    induction j with
    | zero => unfold descFact; simp
    | succ j ih =>
      unfold descFact
      have ha : k + j + 1 ≤ 2 ^ (k + j + 1) := nat_le_two_pow (k + j + 1)
      have hb : (2 ^ (k + j)) ^ j ≤ (2 ^ (k + j + 1)) ^ j :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega)) j
      have hc := Nat.mul_le_mul ha (Nat.le_trans ih hb)
      have hpow : 2 ^ (k + j + 1) * (2 ^ (k + j + 1)) ^ j = (2 ^ (k + j + 1)) ^ (j + 1) := by
        rw [Nat.pow_succ (2 ^ (k + j + 1)) j, Nat.mul_comm]
      rw [hpow] at hc; exact hc
  have h2 : (2 ^ (k + m)) ^ m = (2 ^ m) ^ (k + m) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  rw [← h2]; exact h1 m

theorem Real.one_pow (n : Nat) : (1 : Real) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (1 : Real) ^ n * 1 = 1; rw [ih, Real.mul_one]

theorem Real.ofNat_pow (a n : Nat) : Real.ofNat (a ^ n) = (Real.ofNat a) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Real.ofNat_mul, ih]; rfl

theorem Real.pow_mul_pow (x : Real) (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := by
  induction n with
  | zero => change x ^ m * 1 = x ^ m; rw [Real.mul_one]
  | succ n ih =>
    change x ^ m * (x ^ n * x) = x ^ (m + n) * x
    rw [← Real.mul_assoc, ih]

theorem Real.mul_pow (x y : Real) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => change 1 = 1 * 1; rw [Real.mul_one]
  | succ n ih =>
    change (x * y) ^ n * (x * y) = (x ^ n * x) * (y ^ n * y)
    rw [ih, Real.mul_assoc (x ^ n), ← Real.mul_assoc (y ^ n) x y, Real.mul_comm (y ^ n) x,
        Real.mul_assoc x (y ^ n) y, ← Real.mul_assoc (x ^ n)]

theorem Real.pow_le_pow_left {x y : Real} (hx : (0 : Real) ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ n ih =>
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ih hx)
      (Real.mul_le_mul_of_nonneg_left hxy (Real.pow_nonneg (Real.le_trans hx hxy) n))

theorem Real.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Real.ofNat m ≤ Real.ofNat n :=
  Real.ofQ_le (Q.ofNat_le_ofNat h)

def EntireCoeff (c : Nat → C) : Prop :=
  ∀ R : Real, (0 : Real) < R → ∃ M : Real, (0 : Real) ≤ M ∧ ∀ k : Nat, C.abs (c k) * R ^ k ≤ M

theorem entireCoeff_deriv_sum {c : Nat → C} (hc : EntireCoeff c) (m : Nat) (z : C) :
    ∃ S : C, HasSumC (fun k => C.ofNat (descFact k m) * c (k + m) * z ^ k) S := by
  let R1 : Real := C.abs z + 1
  have hR1 : (0 : Real) < R1 := Real.lt_of_le_of_lt (C.abs_nonneg z) (by
    have := Real.add_lt_add_right Real.zero_lt_one (C.abs z); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  let R : Real := (2 : Real) ^ (m + 1) * R1
  have hR : (0 : Real) < R := Real.mul_pos (Real.pow_pos Real.two_pos (m + 1)) hR1
  obtain ⟨M, hM, hMb⟩ := hc R hR
  have hterm : ∀ k : Nat, C.abs (C.ofNat (descFact k m) * c (k + m) * z ^ k) ≤ M * Real.inv ((2 : Real) ^ k) := fun k => by
    rw [C.abs_mul, C.abs_mul, C.abs_pow]
    have hdf : C.abs (C.ofNat (descFact k m)) ≤ ((2 : Real) ^ m) ^ (k + m) := by
      unfold C.ofNat
      rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _))]
      have hle := Real.ofNat_le_ofNat (descFact_le_pow k m)
      rw [Real.ofNat_pow, Real.ofNat_pow] at hle
      exact hle
    have hz_le : (C.abs z) ^ k ≤ R1 ^ k := Real.pow_le_pow_left (C.abs_nonneg z) (by
      have := Real.add_le_add_right Real.zero_lt_one.1 (C.abs z); rw [Real.zero_add, Real.add_comm 1] at this; exact this) k
    have h1_le_R1 : (1 : Real) ≤ R1 := by
      have := Real.add_le_add_right (C.abs_nonneg z) 1; rwa [Real.zero_add] at this
    have hR1_km : R1 ^ k ≤ R1 ^ (k + m) := by
      rw [← Real.pow_mul_pow]
      have h1 : (1 : Real) ≤ R1 ^ m := by
        rw [← Real.one_pow m]; exact Real.pow_le_pow_left Real.zero_lt_one.1 h1_le_R1 m
      have := Real.mul_le_mul_of_nonneg_left h1 (Real.pow_nonneg hR1.1 k)
      rwa [Real.mul_one] at this
    have h2_le : ((2 : Real) ^ m) ^ (k + m) * (2 : Real) ^ k ≤ ((2 : Real) ^ (m + 1)) ^ (k + m) := by
      have h2m1 : ((2 : Real) ^ (m + 1)) ^ (k + m) = ((2 : Real) ^ m) ^ (k + m) * (2 : Real) ^ (k + m) := by
        change ((2 : Real) ^ m * 2) ^ (k + m) = _; exact Real.mul_pow _ _ _
      rw [h2m1]
      apply Real.mul_le_mul_of_nonneg_left _ (Real.pow_nonneg (Real.pow_nonneg Real.two_pos.1 m) (k + m))
      rw [← Real.pow_mul_pow]
      have h1 : (1 : Real) ≤ (2 : Real) ^ m := by
        rw [← Real.one_pow m]; exact Real.pow_le_pow_left Real.zero_lt_one.1 (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) m
      have := Real.mul_le_mul_of_nonneg_left h1 (Real.pow_nonneg Real.two_pos.1 k)
      rwa [Real.mul_one] at this
    have hprod_le : C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (C.abs z) ^ k * (2 : Real) ^ k ≤
        C.abs (c (k + m)) * R ^ (k + m) := by
      have hRpow : R ^ (k + m) = ((2 : Real) ^ (m + 1)) ^ (k + m) * R1 ^ (k + m) := Real.mul_pow _ _ _
      rw [hRpow]
      have s1 : C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (C.abs z) ^ k * (2 : Real) ^ k =
          C.abs (c (k + m)) * ((C.abs (C.ofNat (descFact k m)) * (2 : Real) ^ k) * (C.abs z) ^ k) := by
        rw [Real.mul_comm (C.abs (C.ofNat _)) (C.abs (c (k + m))), Real.mul_assoc (C.abs (c (k + m))),
            Real.mul_assoc (C.abs (c (k + m))), Real.mul_assoc (C.abs (C.ofNat _)),
            Real.mul_comm ((C.abs z) ^ k) ((2 : Real) ^ k), ← Real.mul_assoc (C.abs (C.ofNat _))]
      rw [s1]
      apply Real.mul_le_mul_of_nonneg_left _ (C.abs_nonneg _)
      have s2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hdf (Real.pow_nonneg Real.two_pos.1 k)) h2_le
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right s2 (Real.pow_nonneg (C.abs_nonneg z) k))
        (Real.mul_le_mul_of_nonneg_left (Real.le_trans hz_le hR1_km) (Real.pow_nonneg (Real.pow_nonneg Real.two_pos.1 (m + 1)) (k + m)))
    have hstep := Real.le_trans hprod_le (hMb (k + m))
    have h2pos := Real.pow_pos Real.two_pos k
    have hm := Real.mul_le_mul_of_nonneg_right hstep (Real.inv_pos h2pos).1
    rw [Real.mul_assoc _ ((2 : Real) ^ k), Real.mul_inv_cancel (fun h => h2pos.2 h.symm), Real.mul_one] at hm
    exact hm
  obtain ⟨S, hS, _⟩ := @exists_hasSumC_of_bounded _ (M * 2) (fun N =>
    Real.le_trans (sumR_le_sumR hterm N) (by rw [sumR_mul_left]; exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) hM))
  exact ⟨S, hS⟩

noncomputable def powerSeriesDeriv (c : Nat → C) (hc : EntireCoeff c) (m : Nat) (z : C) : C :=
  Classical.choose (entireCoeff_deriv_sum hc m z)

theorem powerSeriesDeriv_hasSum {c : Nat → C} (hc : EntireCoeff c) (m : Nat) (z : C) :
    HasSumC (fun k => C.ofNat (descFact k m) * c (k + m) * z ^ k) (powerSeriesDeriv c hc m z) :=
  Classical.choose_spec (entireCoeff_deriv_sum hc m z)

theorem C.pow_taylor_err (z h : C) (k : Nat) :
    C.abs ((z + h) ^ k - z ^ k - (match k with | 0 => 0 | j + 1 => C.ofNat (j + 1) * z ^ j * h)) ≤
      Real.ofNat (k * k) * (C.abs z + C.abs h + 1) ^ k * (C.abs h * C.abs h) := by
  let R : Real := C.abs z + C.abs h + 1
  have hR1 : (1 : Real) ≤ R := by
    have hnn : (0 : Real) ≤ C.abs z + C.abs h := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (C.abs_nonneg z) (C.abs_nonneg h)
    have := Real.add_le_add_right hnn 1; rwa [Real.zero_add] at this
  have hRpos : (0 : Real) < R := Real.lt_of_lt_of_le Real.zero_lt_one hR1
  have hzh : C.abs (z + h) ≤ R := Real.le_trans (C.abs_add_le z h) (by
    have := Real.add_le_add_right Real.zero_lt_one.1 (C.abs z + C.abs h); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  have hzR : C.abs z ≤ R := Real.le_trans (by have := Real.add_le_add_right (C.abs_nonneg h) (C.abs z); rw [Real.zero_add, Real.add_comm] at this; exact this)
    (by have := Real.add_le_add_right Real.zero_lt_one.1 (C.abs z + C.abs h); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  induction k with
  | zero =>
    change C.abs (1 - 1 - 0) ≤ _
    have h0 : (1 : C) - 1 - 0 = 0 := by
      rw [C.sub_self, C.sub_self]
    rw [h0, (C.abs_eq_zero_iff 0).mpr rfl]
    exact Real.mul_nonneg (Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _)) (Real.pow_nonneg hRpos.1 0)) (Real.sq_nonneg _)
  | succ k ih =>
    cases k with
    | zero =>
      change C.abs ((z + h) ^ 1 - z ^ 1 - C.ofNat 1 * z ^ 0 * h) ≤ _
      have h1 : (z + h) ^ 1 - z ^ 1 - C.ofNat 1 * z ^ 0 * h = 0 := by
        change (1 * (z + h)) - (1 * z) - (1 * 1 * h) = 0
        rw [C.one_mul, C.one_mul, C.one_mul, C.one_mul, C.sub_eq_add_neg, C.sub_eq_add_neg,
            C.add_comm z h, C.add_assoc h z (-z), C.add_neg_cancel, C.add_zero, C.add_neg_cancel]
      rw [h1, (C.abs_eq_zero_iff 0).mpr rfl]
      exact Real.mul_nonneg (Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _)) (Real.pow_nonneg hRpos.1 1)) (Real.sq_nonneg _)
    | succ j =>
      let E : C := (z + h) ^ (j + 1) - z ^ (j + 1) - C.ofNat (j + 1) * z ^ j * h
      have hrec : (z + h) ^ (j + 2) - z ^ (j + 2) - C.ofNat (j + 2) * z ^ (j + 1) * h =
          (z + h) * E + C.ofNat (j + 1) * z ^ j * (h * h) := by
        have hE : (z + h) ^ (j + 1) = z ^ (j + 1) + C.ofNat (j + 1) * z ^ j * h + E := by
          dsimp only [E]
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc (z ^ (j + 1)),
              ← C.add_assoc (C.ofNat (j + 1) * z ^ j * h), C.add_comm (C.ofNat (j + 1) * z ^ j * h) ((z + h) ^ (j + 1) + -(z ^ (j + 1))),
              C.add_assoc ((z + h) ^ (j + 1) + -(z ^ (j + 1))), C.add_neg_cancel, C.add_zero,
              C.add_comm ((z + h) ^ (j + 1)), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
        have hpow : (z + h) ^ (j + 2) = (z + h) * (z + h) ^ (j + 1) := by
          change (z + h) ^ (j + 1) * (z + h) = _; rw [C.mul_comm]
        have hpow_z : z ^ (j + 2) = z * z ^ (j + 1) := by
          change z ^ (j + 1) * z = _; rw [C.mul_comm]
        have hofNat : C.ofNat (j + 2) = C.ofNat (j + 1) + 1 := by
          unfold C.ofNat; apply C.ext
          · change Real.ofNat (j + 2) = Real.ofNat (j + 1) + 1; exact Real.ofNat_add (j + 1) 1
          · change (0 : Real) = 0 + 0; rw [Real.add_zero]
        have hlhs : (z + h) ^ (j + 2) = z ^ (j + 2) + C.ofNat (j + 2) * z ^ (j + 1) * h +
            ((z + h) * E + C.ofNat (j + 1) * z ^ j * (h * h)) := by
          rw [hpow, hE, C.mul_add, C.mul_add, C.add_mul z h (z ^ (j + 1)),
              C.add_mul z h (C.ofNat (j + 1) * z ^ j * h), ← hpow_z]
          have h1 : z * (C.ofNat (j + 1) * z ^ j * h) = C.ofNat (j + 1) * z ^ (j + 1) * h := by
            change z * (C.ofNat (j + 1) * z ^ j * h) = C.ofNat (j + 1) * (z ^ j * z) * h
            rw [← C.mul_assoc, ← C.mul_assoc, C.mul_comm z (C.ofNat (j + 1)), C.mul_assoc (C.ofNat (j + 1)), C.mul_comm z (z ^ j)]
          have h2 : h * (C.ofNat (j + 1) * z ^ j * h) = C.ofNat (j + 1) * z ^ j * (h * h) := by
            rw [← C.mul_assoc, C.mul_comm h (C.ofNat (j + 1) * z ^ j), C.mul_assoc]
          have h3 : h * z ^ (j + 1) + C.ofNat (j + 1) * z ^ (j + 1) * h = C.ofNat (j + 2) * z ^ (j + 1) * h := by
            rw [hofNat, C.add_mul, C.add_mul, C.one_mul, C.add_comm (h * z ^ (j + 1)), C.mul_comm h (z ^ (j + 1))]
          rw [h1, h2]
          have h4 : ∀ a b c d e : C, ((a + b) + (c + d)) + e = (a + (b + c)) + (e + d) := fun a b c d e => by
            have h4' : ∀ p q r s : C, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
              rw [C.add_assoc p, ← C.add_assoc q, C.add_comm q r, C.add_assoc r, ← C.add_assoc p]
            calc ((a + b) + (c + d)) + e = (a + (b + c) + d) + e := by
                  rw [C.add_assoc a b (c + d), ← C.add_assoc b c d, ← C.add_assoc a (b + c) d]
              _ = (a + (b + c)) + (d + e) := C.add_assoc _ d e
              _ = (a + (b + c)) + (e + d) := by rw [C.add_comm d e]
          rw [h4 (z ^ (j + 2)) (h * z ^ (j + 1)) (C.ofNat (j + 1) * z ^ (j + 1) * h) (C.ofNat (j + 1) * z ^ j * (h * h)) ((z + h) * E), h3]
        rw [hlhs, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc (z ^ (j + 2)),
            C.add_comm (C.ofNat (j + 2) * z ^ (j + 1) * h), ← C.add_assoc (z ^ (j + 2)),
            C.add_assoc (z ^ (j + 2) + ((z + h) * E + C.ofNat (j + 1) * z ^ j * (h * h))),
            C.add_comm (C.ofNat (j + 2) * z ^ (j + 1) * h) (-(z ^ (j + 2))),
            ← C.add_assoc (z ^ (j + 2) + ((z + h) * E + C.ofNat (j + 1) * z ^ j * (h * h))),
            C.add_assoc (z ^ (j + 2)), C.add_comm ((z + h) * E + C.ofNat (j + 1) * z ^ j * (h * h)) (-(z ^ (j + 2))),
            ← C.add_assoc (z ^ (j + 2)), C.add_neg_cancel, C.zero_add,
            C.add_assoc ((z + h) * E + C.ofNat (j + 1) * z ^ j * (h * h)), C.add_neg_cancel, C.add_zero]
      rw [hrec]
      have ht1 : C.abs ((z + h) * E) ≤ Real.ofNat ((j + 1) * (j + 1)) * R ^ (j + 2) * (C.abs h * C.abs h) := by
        rw [C.abs_mul]
        have s1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hzh (C.abs_nonneg E))
          (Real.mul_le_mul_of_nonneg_left ih hRpos.1)
        have hrearr : R * (Real.ofNat ((j + 1) * (j + 1)) * R ^ (j + 1) * (C.abs h * C.abs h)) =
            Real.ofNat ((j + 1) * (j + 1)) * R ^ (j + 2) * (C.abs h * C.abs h) := by
          change R * (Real.ofNat ((j + 1) * (j + 1)) * R ^ (j + 1) * (C.abs h * C.abs h)) =
            Real.ofNat ((j + 1) * (j + 1)) * (R ^ (j + 1) * R) * (C.abs h * C.abs h)
          rw [← Real.mul_assoc R (Real.ofNat ((j + 1) * (j + 1)) * R ^ (j + 1)),
              ← Real.mul_assoc R (Real.ofNat ((j + 1) * (j + 1))),
              Real.mul_comm R (Real.ofNat ((j + 1) * (j + 1))),
              Real.mul_assoc (Real.ofNat ((j + 1) * (j + 1))), Real.mul_comm R (R ^ (j + 1))]
        rwa [hrearr] at s1
      have ht2 : C.abs (C.ofNat (j + 1) * z ^ j * (h * h)) ≤ Real.ofNat (j + 1) * R ^ (j + 2) * (C.abs h * C.abs h) := by
        rw [C.abs_mul, C.abs_mul, C.abs_mul, C.abs_pow]
        have hof : C.abs (C.ofNat (j + 1)) = Real.ofNat (j + 1) := by
          unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _))]
        rw [hof]
        have hzpow : (C.abs z) ^ j ≤ R ^ (j + 2) := by
          have s1 := Real.pow_le_pow_left (C.abs_nonneg z) hzR j
          have h12 : (1 : Real) ≤ R * R := by
            have := Real.mul_le_mul_of_nonneg_right hR1 Real.zero_lt_one.1
            have := Real.le_trans this (Real.mul_le_mul_of_nonneg_left hR1 hRpos.1)
            rwa [Real.one_mul] at this
          have s2 : R ^ j ≤ R ^ (j + 2) := by
            change R ^ j ≤ R ^ j * R * R
            rw [Real.mul_assoc]
            have := Real.mul_le_mul_of_nonneg_left h12 (Real.pow_nonneg hRpos.1 j)
            rwa [Real.mul_one] at this
          exact Real.le_trans s1 s2
        exact Real.mul_le_mul_of_nonneg_right (Real.mul_le_mul_of_nonneg_left hzpow (Real.ofNat_le_ofNat (Nat.zero_le _))) (Real.sq_nonneg _)
      have hsum := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add ht1 ht2)
      rw [← Real.add_mul, ← Real.add_mul, ← Real.ofNat_add] at hsum
      have hnat : (j + 1) * (j + 1) + (j + 1) ≤ (j + 2) * (j + 2) := by grind
      exact Real.le_trans hsum (Real.mul_le_mul_of_nonneg_right
        (Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat hnat) (Real.pow_nonneg hRpos.1 (j + 2))) (Real.sq_nonneg _))

theorem powerSeriesDeriv_hasDerivAt {c : Nat → C} (hc : EntireCoeff c) (m : Nat) (z : C) :
    HasDerivAtC (powerSeriesDeriv c hc m) (powerSeriesDeriv c hc (m + 1) z) z := fun ε hε => by
  -- For |h| ≤ 1, bound |f(z+h) - f(z) - f'(z)*h| ≤ K * |h|^2 via C.pow_taylor_err!
  let R1 : Real := C.abs z + 2
  have hR1 : (0 : Real) < R1 := Real.lt_of_le_of_lt (C.abs_nonneg z) (by
    have := Real.add_lt_add_right Real.two_pos (C.abs z); rw [Real.zero_add, Real.add_comm 2] at this; exact this)
  let R : Real := (2 : Real) ^ (m + 3) * R1
  have hR : (0 : Real) < R := Real.mul_pos (Real.pow_pos Real.two_pos (m + 3)) hR1
  obtain ⟨M, hM, hMb⟩ := hc R hR
  let K : Real := M * 2 + 1
  have hK : (0 : Real) < K := Real.lt_of_le_of_lt (Real.mul_nonneg hM Real.two_pos.1) (by
    have := Real.add_lt_add_right Real.zero_lt_one (M * 2); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  open Classical in
  let δ : Real := if (1 : Real) ≤ ε / K then 1 else ε / K
  have hδ_pos : (0 : Real) < δ := by
    change (0 : Real) < if (1 : Real) ≤ ε / K then 1 else ε / K
    split
    · exact Real.zero_lt_one
    · exact Real.div_pos hε hK
  have hδ_le1 : δ ≤ 1 := by
    change (if (1 : Real) ≤ ε / K then 1 else ε / K) ≤ 1
    split
    · exact Real.le_refl 1
    · rename_i h; exact (Real.lt_of_not_le h).1
  have hδ_le_eK : δ ≤ ε / K := by
    change (if (1 : Real) ≤ ε / K then 1 else ε / K) ≤ ε / K
    split
    · rename_i h; exact h
    · exact Real.le_refl _
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  have hh1 : C.abs h ≤ 1 := Real.le_trans hh hδ_le1
  let term (k : Nat) : C :=
    C.ofNat (descFact k m) * c (k + m) *
      ((z + h) ^ k - z ^ k - (match k with | 0 => 0 | j + 1 => C.ofNat (j + 1) * z ^ j * h))
  have hterm_le : ∀ k : Nat, C.abs (term k) ≤ (M * (C.abs h * C.abs h)) * Real.inv ((2 : Real) ^ k) := fun k => by
    dsimp only [term]
    rw [C.abs_mul, C.abs_mul]
    have hRzh : C.abs z + C.abs h + 1 ≤ R1 := by
      show C.abs z + C.abs h + 1 ≤ C.abs z + 2
      rw [Real.add_assoc (C.abs z), ← Real.one_add_one]
      exact Real.add_le_add (Real.le_refl (C.abs z)) (Real.add_le_add_right hh1 1)
    have herr' : C.abs ((z + h) ^ k - z ^ k - (match k with | 0 => 0 | j + 1 => C.ofNat (j + 1) * z ^ j * h)) ≤
        Real.ofNat (k * k) * R1 ^ k * (C.abs h * C.abs h) := by
      have hpow_le : (C.abs z + C.abs h + 1) ^ k ≤ R1 ^ k :=
        Real.pow_le_pow_left (Real.le_trans (Real.le_refl 0) (by
          have hnn : (0 : Real) ≤ C.abs z + C.abs h := by rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (C.abs_nonneg z) (C.abs_nonneg h)
          exact Real.le_trans hnn (by have := Real.add_le_add_right Real.zero_lt_one.1 (C.abs z + C.abs h); rw [Real.zero_add, Real.add_comm 1] at this; exact this))) hRzh k
      exact Real.le_trans (C.pow_taylor_err z h k) (Real.mul_le_mul_of_nonneg_right
        (Real.mul_le_mul_of_nonneg_left hpow_le (Real.ofNat_le_ofNat (Nat.zero_le _))) (Real.sq_nonneg _))
    have hdf : C.abs (C.ofNat (descFact k m)) ≤ ((2 : Real) ^ m) ^ (k + m) := by
      unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _))]
      have hle := Real.ofNat_le_ofNat (descFact_le_pow k m)
      rwa [Real.ofNat_pow, Real.ofNat_pow] at hle
    have hkk : Real.ofNat (k * k) ≤ (2 : Real) ^ (2 * k) := by
      have hnat : k * k ≤ 2 ^ (2 * k) := by
        have hk := nat_le_two_pow k
        have h1 := Nat.mul_le_mul hk hk
        have h2 : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
        rwa [h2] at h1
      have hle := Real.ofNat_le_ofNat hnat
      rwa [Real.ofNat_pow] at hle
    have h1_le_R1 : (1 : Real) ≤ R1 := by
      have := Real.add_le_add_right (C.abs_nonneg z) 2
      rw [Real.zero_add] at this
      exact Real.le_trans (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) this
    have hR1_km : R1 ^ k ≤ R1 ^ (k + m) := by
      rw [← Real.pow_mul_pow]
      have h1 : (1 : Real) ≤ R1 ^ m := by
        rw [← Real.one_pow m]; exact Real.pow_le_pow_left Real.zero_lt_one.1 h1_le_R1 m
      have := Real.mul_le_mul_of_nonneg_left h1 (Real.pow_nonneg hR1.1 k)
      rwa [Real.mul_one] at this
    have h2pow_le : ((2 : Real) ^ m) ^ (k + m) * (2 : Real) ^ (2 * k) * (2 : Real) ^ k ≤ ((2 : Real) ^ (m + 3)) ^ (k + m) := by
      have h2_3 : (2 : Real) ^ (m + 3) = (2 : Real) ^ m * (2 : Real) ^ 3 := (Real.pow_mul_pow 2 m 3).symm
      rw [h2_3, Real.mul_pow, Real.mul_assoc]
      apply Real.mul_le_mul_of_nonneg_left _ (Real.pow_nonneg (Real.pow_nonneg Real.two_pos.1 m) (k + m))
      rw [Real.pow_mul_pow]
      have h3 : ((2 : Real) ^ 3) ^ (k + m) = (2 : Real) ^ (3 * (k + m)) := by
        have : (2 ^ 3) ^ (k + m) = 2 ^ (3 * (k + m)) := (Nat.pow_mul 2 3 (k + m)).symm
        have h' := congrArg Real.ofNat this
        rw [Real.ofNat_pow, Real.ofNat_pow, Real.ofNat_pow] at h'; exact h'
      rw [h3]
      have hle_exp : 2 * k + k ≤ 3 * (k + m) := by omega
      have hnat : 2 ^ (2 * k + k) ≤ 2 ^ (3 * (k + m)) := Nat.pow_le_pow_right (by omega) hle_exp
      have h' := Real.ofNat_le_ofNat hnat
      rwa [Real.ofNat_pow, Real.ofNat_pow] at h'
    have hprod_le : C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (Real.ofNat (k * k) * R1 ^ k) * (2 : Real) ^ k ≤
        C.abs (c (k + m)) * R ^ (k + m) := by
      have hRpow : R ^ (k + m) = ((2 : Real) ^ (m + 3)) ^ (k + m) * R1 ^ (k + m) := Real.mul_pow _ _ _
      rw [hRpow]
      have hrearr : C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (Real.ofNat (k * k) * R1 ^ k) * (2 : Real) ^ k =
          C.abs (c (k + m)) * ((C.abs (C.ofNat (descFact k m)) * Real.ofNat (k * k) * (2 : Real) ^ k) * R1 ^ k) := by
        rw [Real.mul_comm (C.abs (C.ofNat _)) (C.abs (c (k + m))), Real.mul_assoc (C.abs (c (k + m))),
            Real.mul_assoc (C.abs (c (k + m))), ← Real.mul_assoc (C.abs (C.ofNat _)),
            Real.mul_assoc (C.abs (C.ofNat _) * Real.ofNat (k * k)), Real.mul_comm (R1 ^ k) ((2 : Real) ^ k),
            ← Real.mul_assoc (C.abs (C.ofNat _) * Real.ofNat (k * k))]
      rw [hrearr]
      apply Real.mul_le_mul_of_nonneg_left _ (C.abs_nonneg _)
      have s1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hdf (Real.ofNat_le_ofNat (Nat.zero_le _)))
        (Real.mul_le_mul_of_nonneg_left hkk (Real.pow_nonneg (Real.pow_nonneg Real.two_pos.1 m) (k + m)))
      have s2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right s1 (Real.pow_nonneg Real.two_pos.1 k)) h2pow_le
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right s2 (Real.pow_nonneg hR1.1 k))
        (Real.mul_le_mul_of_nonneg_left hR1_km (Real.pow_nonneg (Real.pow_nonneg Real.two_pos.1 (m + 3)) (k + m)))
    have hstep1 := Real.mul_le_mul_of_nonneg_left herr' (Real.mul_nonneg (C.abs_nonneg (C.ofNat (descFact k m))) (C.abs_nonneg (c (k + m))))
    have hstep2 : C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (Real.ofNat (k * k) * R1 ^ k * (C.abs h * C.abs h)) * (2 : Real) ^ k ≤
        M * (C.abs h * C.abs h) := by
      have hrearr : C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (Real.ofNat (k * k) * R1 ^ k * (C.abs h * C.abs h)) * (2 : Real) ^ k =
          (C.abs (C.ofNat (descFact k m)) * C.abs (c (k + m)) * (Real.ofNat (k * k) * R1 ^ k) * (2 : Real) ^ k) * (C.abs h * C.abs h) := by
        rw [← Real.mul_assoc (C.abs (C.ofNat _) * C.abs (c (k + m))), Real.mul_assoc _ (C.abs h * C.abs h),
            Real.mul_comm (C.abs h * C.abs h) ((2 : Real) ^ k), ← Real.mul_assoc]
      rw [hrearr]
      exact Real.mul_le_mul_of_nonneg_right (Real.le_trans hprod_le (hMb (k + m))) (Real.sq_nonneg _)
    have h2pos := Real.pow_pos Real.two_pos k
    have hstep3 := Real.mul_le_mul_of_nonneg_right (Real.le_trans (Real.mul_le_mul_of_nonneg_right hstep1 (Real.pow_nonneg Real.two_pos.1 k)) hstep2) (Real.inv_pos h2pos).1
    rw [Real.mul_assoc _ ((2 : Real) ^ k), Real.mul_inv_cancel (fun h => h2pos.2 h.symm), Real.mul_one] at hstep3
    exact hstep3
  -- Show HasSumC term (f(z+h) - f(z) - f'(z)*h)
  have hsum_term : HasSumC term (powerSeriesDeriv c hc m (z + h) - powerSeriesDeriv c hc m z - powerSeriesDeriv c hc (m + 1) z * h) := by
    have hs1 := powerSeriesDeriv_hasSum hc m (z + h)
    have hs2 := HasSumC.mul_left (-1) (powerSeriesDeriv_hasSum hc m z)
    have hs3 := HasSumC.mul_left (-h) (powerSeriesDeriv_hasSum hc (m + 1) z)
    -- shift hs3 by 1 to align k+1 with k
    have hs3_shift : HasSumC (fun k => match k with | 0 => 0 | j + 1 => -(C.ofNat (descFact (j + 1) m) * c (j + 1 + m) * (C.ofNat (j + 1) * z ^ j * h)))
        (-h * powerSeriesDeriv c hc (m + 1) z) := fun ε' hε' => by
      obtain ⟨N, hN⟩ := hs3 ε' hε'
      refine ⟨N + 1, fun n hn => ?_⟩
      cases n with
      | zero => omega
      | succ n =>
        have hsum_eq : ∀ n0 : Nat, sumC (fun k => match k with | 0 => 0 | j + 1 => -(C.ofNat (descFact (j + 1) m) * c (j + 1 + m) * (C.ofNat (j + 1) * z ^ j * h))) (n0 + 1) =
            sumC (fun j => -h * (C.ofNat (descFact j (m + 1)) * c (j + (m + 1)) * z ^ j)) n0 := fun n0 => by
          induction n0 with
          | zero => change 0 + 0 = 0; rw [C.add_zero]
          | succ n0 ih =>
            change sumC _ (n0 + 1) + -(C.ofNat (descFact (n0 + 1) m) * c (n0 + 1 + m) * (C.ofNat (n0 + 1) * z ^ n0 * h)) =
              sumC _ n0 + -h * (C.ofNat (descFact n0 (m + 1)) * c (n0 + (m + 1)) * z ^ n0)
            rw [ih]; congr 1
            have hidx : n0 + 1 + m = n0 + (m + 1) := by omega
            have hdf_eq : C.ofNat (n0 + 1) * C.ofNat (descFact (n0 + 1) m) = C.ofNat (descFact n0 (m + 1)) := by
              rw [← descFact_step n0 m]; unfold C.ofNat
              apply C.ext
              · change Real.ofNat (n0 + 1) * Real.ofNat (descFact (n0 + 1) m) - 0 * 0 = Real.ofNat ((n0 + 1) * descFact (n0 + 1) m)
                rw [Real.zero_mul, Real.sub_eq_add_neg, Real.ofNat_mul]
                have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
                rw [h0, Real.add_zero]
              · change Real.ofNat (n0 + 1) * 0 + 0 * Real.ofNat (descFact (n0 + 1) m) = 0
                rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
            have hneg_mul : ∀ a b : C, (-a) * b = -(a * b) := fun a b => C.ext
              (by change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
                  rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add])
              (by change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
                  rw [Real.neg_mul, Real.neg_mul, Real.neg_add])
            rw [hneg_mul, hidx, ← hdf_eq]
            congr 1
            rw [C.mul_comm h, C.mul_assoc (C.ofNat (n0 + 1) * C.ofNat (descFact (n0 + 1) m) * c (n0 + (m + 1))),
                C.mul_comm (C.ofNat (n0 + 1)) (C.ofNat (descFact (n0 + 1) m)),
                C.mul_assoc (C.ofNat (descFact (n0 + 1) m)) (C.ofNat (n0 + 1)),
                C.mul_comm (C.ofNat (n0 + 1)) (c (n0 + (m + 1))),
                ← C.mul_assoc (C.ofNat (descFact (n0 + 1) m)),
                C.mul_assoc (C.ofNat (descFact (n0 + 1) m) * c (n0 + (m + 1))),
                ← C.mul_assoc (C.ofNat (n0 + 1))]
        rw [hsum_eq n]; exact hN n (by omega)
    have hcomb := HasSumC.add (HasSumC.add hs1 hs2) hs3_shift
    have hneg_eq : ∀ a : C, (-1 : C) * a = -a := fun a => C.ext
      (by change (-1 : Real) * a.re - (-(0 : Real)) * a.im = -a.re
          have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h0, Real.zero_mul, Real.neg_mul, Real.one_mul, Real.sub_eq_add_neg, h0, Real.add_zero])
      (by change (-1 : Real) * a.im + (-(0 : Real)) * a.re = -a.im
          have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
          rw [h0, Real.zero_mul, Real.neg_mul, Real.one_mul, Real.add_zero])
    have hneg_mul : ∀ a b : C, (-a) * b = -(a * b) := fun a b => C.ext
      (by change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
          rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add])
      (by change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
          rw [Real.neg_mul, Real.neg_mul, Real.neg_add])
    have hfn_eq : (fun k => C.ofNat (descFact k m) * c (k + m) * (z + h) ^ k + (-1) * (C.ofNat (descFact k m) * c (k + m) * z ^ k) +
        match k with | 0 => 0 | j + 1 => -(C.ofNat (descFact (j + 1) m) * c (j + 1 + m) * (C.ofNat (j + 1) * z ^ j * h))) = term := by
      funext k; dsimp only [term]; rw [hneg_eq]
      have hmul_neg : ∀ a b : C, a * (-b) = -(a * b) := fun a b => by rw [C.mul_comm, hneg_mul, C.mul_comm]
      cases k with
      | zero =>
        rw [C.add_zero, C.sub_eq_add_neg, C.sub_eq_add_neg]
        have h0 : -(0 : C) = 0 := C.ext (by change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
                                        (by change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
        rw [h0, C.add_zero, C.mul_add, hmul_neg]
      | succ j =>
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add, C.mul_add, hmul_neg, hmul_neg]
    have hval_eq : powerSeriesDeriv c hc m (z + h) + (-1) * powerSeriesDeriv c hc m z + -h * powerSeriesDeriv c hc (m + 1) z =
        powerSeriesDeriv c hc m (z + h) - powerSeriesDeriv c hc m z - powerSeriesDeriv c hc (m + 1) z * h := by
      rw [hneg_eq, hneg_mul, C.mul_comm h]; rfl
    rw [hfn_eq, hval_eq] at hcomb; exact hcomb
  obtain ⟨S, hS, hS_le⟩ := @exists_hasSumC_of_bounded term (M * (C.abs h * C.abs h) * 2) (fun N =>
    Real.le_trans (sumR_le_sumR hterm_le N) (by rw [sumR_mul_left]; exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) (Real.mul_nonneg hM (Real.sq_nonneg _))))
  have hSeq := TendstoC.unique hS hsum_term
  rw [hSeq] at hS_le
  have hfinal : M * (C.abs h * C.abs h) * 2 ≤ ε * C.abs h := by
    have hrearr : M * (C.abs h * C.abs h) * 2 = (M * 2 * C.abs h) * C.abs h := by
      rw [Real.mul_comm (M * (C.abs h * C.abs h)) 2, ← Real.mul_assoc 2 M, Real.mul_comm 2 M, ← Real.mul_assoc (M * 2)]
    rw [hrearr]
    have hM2_le : M * 2 ≤ K := by
      show M * 2 ≤ M * 2 + 1
      have := Real.add_le_add_right Real.zero_lt_one.1 (M * 2); rw [Real.zero_add, Real.add_comm 1] at this; exact this
    have hKh : K * C.abs h ≤ ε := by
      have s1 := Real.mul_le_mul_of_nonneg_left (Real.le_trans hh hδ_le_eK) hK.1
      have hcancel : K * (ε / K) = ε := by
        rw [Real.div_def, Real.mul_comm ε, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => hK.2 h.symm), Real.one_mul]
      rwa [hcancel] at s1
    exact Real.mul_le_mul_of_nonneg_right (Real.le_trans (Real.mul_le_mul_of_nonneg_right hM2_le (C.abs_nonneg h)) hKh) (C.abs_nonneg h)
  exact Real.le_trans hS_le hfinal

noncomputable def powerSeriesEntire (c : Nat → C) (hc : EntireCoeff c) : Entire where
  val := powerSeriesDeriv c hc 0
  deriv := powerSeriesDeriv c hc
  deriv_zero := rfl
  hasDeriv := fun m z => powerSeriesDeriv_hasDerivAt hc m z

/-! ### Complex Exponential `cexp`, Real Exponential `rexp`, and L2-Gronwall Growth Bound -/

noncomputable def cexpCoeff (k : Nat) : C := C.ofReal (Real.inv (factReal k))

theorem descFact_mul_factNat (k m : Nat) : descFact k m * factNat k = factNat (k + m) := by
  induction m with
  | zero => unfold descFact; simp
  | succ m ih =>
    unfold descFact
    have h1 : k + (m + 1) = (k + m) + 1 := by omega
    rw [h1]
    have h2 : factNat ((k + m) + 1) = (k + m + 1) * factNat (k + m) := rfl
    rw [h2, ← ih, Nat.mul_assoc]

theorem cexpCoeff_entire : EntireCoeff cexpCoeff := fun R hR => by
  obtain ⟨N, hN⟩ := Real.archimedean R
  -- Show ∀ k, R^k / k! ≤ M where M = max over 0..N of (ofNat N)^k / k!
  have hdec : ∀ k : Nat, N ≤ k → (Real.ofNat N) ^ k * Real.inv (factReal k) ≤ (Real.ofNat N) ^ N * Real.inv (factReal N) := fun k hk => by
    induction hk with
    | refl => exact Real.le_refl _
    | @step k hk ih =>
      have hratio : (Real.ofNat N) ^ (k + 1) * Real.inv (factReal (k + 1)) ≤ (Real.ofNat N) ^ k * Real.inv (factReal k) := by
        have hfk : factReal (k + 1) = Real.ofNat (k + 1) * factReal k := by
          unfold factReal; change Real.ofNat ((k + 1) * factNat k) = Real.ofNat (k + 1) * Real.ofNat (factNat k)
          exact Real.ofNat_mul (k + 1) (factNat k)
        have hN_le : Real.ofNat N ≤ Real.ofNat (k + 1) := Real.ofNat_le_ofNat (Nat.le_succ_of_le hk)
        have hk1_pos : (0 : Real) < Real.ofNat (k + 1) := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le _), fun h => by
          have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨((k + 1 : Nat) : Int), 1, by omega⟩ := Quotient.exact h
          unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
        have hfk_pos := factReal_pos k
        have hfk1_pos := factReal_pos (k + 1)
        have hinv_split : Real.inv (factReal (k + 1)) = Real.inv (Real.ofNat (k + 1)) * Real.inv (factReal k) := by
          have h1 : factReal (k + 1) * (Real.inv (Real.ofNat (k + 1)) * Real.inv (factReal k)) = 1 := by
            rw [hfk, Real.mul_assoc, ← Real.mul_assoc (factReal k), Real.mul_comm (factReal k) (Real.inv (Real.ofNat (k + 1))),
                ← Real.mul_assoc (Real.ofNat (k + 1)), ← Real.mul_assoc (Real.ofNat (k + 1)),
                Real.mul_inv_cancel (fun h => hk1_pos.2 h.symm), Real.one_mul,
                Real.mul_inv_cancel (fun h => hfk_pos.2 h.symm)]
          calc Real.inv (factReal (k + 1)) = 1 * Real.inv (factReal (k + 1)) := (Real.one_mul _).symm
            _ = (Real.inv (Real.ofNat (k + 1)) * Real.inv (factReal k) * factReal (k + 1)) * Real.inv (factReal (k + 1)) := by
                rw [Real.mul_comm _ (factReal (k + 1)), h1]
            _ = (Real.inv (Real.ofNat (k + 1)) * Real.inv (factReal k)) * (factReal (k + 1) * Real.inv (factReal (k + 1))) := Real.mul_assoc _ _ _
            _ = (Real.inv (Real.ofNat (k + 1)) * Real.inv (factReal k)) * 1 := by rw [Real.mul_inv_cancel (fun h => hfk1_pos.2 h.symm)]
            _ = Real.inv (Real.ofNat (k + 1)) * Real.inv (factReal k) := Real.mul_one _
        change (Real.ofNat N) ^ k * Real.ofNat N * Real.inv (factReal (k + 1)) ≤ _
        rw [hinv_split, Real.mul_assoc ((Real.ofNat N) ^ k), ← Real.mul_assoc (Real.ofNat N),
            Real.mul_comm (Real.ofNat N * Real.inv (Real.ofNat (k + 1))) (Real.inv (factReal k)),
            ← Real.mul_assoc ((Real.ofNat N) ^ k)]
        have hle1 : Real.ofNat N * Real.inv (Real.ofNat (k + 1)) ≤ 1 := by
          have := Real.mul_le_mul_of_nonneg_right hN_le (Real.inv_pos hk1_pos).1
          rwa [Real.mul_inv_cancel (fun h => hk1_pos.2 h.symm)] at this
        have h2 := Real.mul_le_mul_of_nonneg_left hle1 (Real.mul_nonneg (Real.pow_nonneg (Real.ofNat_le_ofNat (Nat.zero_le N)) k) (Real.inv_pos hfk_pos).1)
        rwa [Real.mul_one] at h2
      exact Real.le_trans hratio ih
  -- For all k ≤ N, (ofNat N)^k / k! ≤ (ofNat (N + 1))^N
  let M : Real := (Real.ofNat (N + 1)) ^ N
  have hM_nn : (0 : Real) ≤ M := Real.pow_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _)) N
  have hN_le_M : ∀ k : Nat, k ≤ N → (Real.ofNat N) ^ k * Real.inv (factReal k) ≤ M := fun k hk => by
    have hfk1 : (1 : Real) ≤ factReal k := Real.ofNat_le_ofNat (factNat_pos k)
    have hinv1 : Real.inv (factReal k) ≤ 1 := by
      have := Real.mul_le_mul_of_nonneg_right hfk1 (Real.inv_pos (factReal_pos k)).1
      rwa [Real.one_mul, Real.mul_inv_cancel (fun h => (factReal_pos k).2 h.symm)] at this
    have hpow1 : (Real.ofNat N) ^ k ≤ (Real.ofNat (N + 1)) ^ k :=
      Real.pow_le_pow_left (Real.ofNat_le_ofNat (Nat.zero_le N)) (Real.ofNat_le_ofNat (by omega)) k
    have hpow2 : (Real.ofNat (N + 1)) ^ k ≤ (Real.ofNat (N + 1)) ^ N := by
      have hdiff : N = k + (N - k) := by omega
      have h1 : (1 : Real) ≤ (Real.ofNat (N + 1)) ^ (N - k) := by
        rw [← Real.one_pow (N - k)]
        exact Real.pow_le_pow_left Real.zero_lt_one.1 (Real.ofNat_le_ofNat (show 1 ≤ N + 1 by omega)) (N - k)
      have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.pow_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (N + 1))) k)
      rw [Real.mul_one, Real.pow_mul_pow, ← hdiff] at h2
      exact h2
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_left hinv1 (Real.pow_nonneg (Real.ofNat_le_ofNat (Nat.zero_le N)) k))
      (by rw [Real.mul_one]; exact Real.le_trans hpow1 hpow2)
  refine ⟨M, hM_nn, fun k => ?_⟩
  unfold cexpCoeff
  rw [C.abs_ofReal, Real.abs_of_nonneg (Real.inv_pos (factReal_pos k)).1, Real.mul_comm]
  have hRk : R ^ k * Real.inv (factReal k) ≤ (Real.ofNat N) ^ k * Real.inv (factReal k) :=
    Real.mul_le_mul_of_nonneg_right (Real.pow_le_pow_left hR.1 hN k) (Real.inv_pos (factReal_pos k)).1
  by_cases hk : k ≤ N
  · exact Real.le_trans hRk (hN_le_M k hk)
  · exact Real.le_trans hRk (Real.le_trans (hdec k (by omega)) (hN_le_M N (Nat.le_refl N)))

noncomputable def cexpEntire : Entire := powerSeriesEntire cexpCoeff cexpCoeff_entire
noncomputable def cexp (z : C) : C := cexpEntire.val z

theorem cexp_deriv_eq (m : Nat) (z : C) : cexpEntire.deriv m z = cexp z := by
  have h1 := powerSeriesDeriv_hasSum cexpCoeff_entire m z
  have h2 := powerSeriesDeriv_hasSum cexpCoeff_entire 0 z
  have hfn : (fun k => C.ofNat (descFact k m) * cexpCoeff (k + m) * z ^ k) =
      (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * z ^ k) := by
    funext k; congr 1
    unfold cexpCoeff C.ofNat; apply C.ext
    · change Real.ofNat (descFact k m) * Real.inv (factReal (k + m)) - 0 * 0 =
          Real.ofNat (descFact k 0) * Real.inv (factReal (k + 0)) - 0 * 0
      rw [Real.zero_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h0, Real.add_zero, Real.add_zero]
      have hd0 : descFact k 0 = 1 := rfl
      rw [hd0, Nat.add_zero]
      change Real.ofNat (descFact k m) * Real.inv (factReal (k + m)) = 1 * Real.inv (factReal k)
      rw [Real.one_mul]
      have hmul : Real.ofNat (descFact k m) * factReal k = factReal (k + m) := by
        unfold factReal; rw [← Real.ofNat_mul, descFact_mul_factNat]
      have hfk_ne : factReal k ≠ 0 := fun h => (factReal_pos k).2 h.symm
      have hfkm_ne : factReal (k + m) ≠ 0 := fun h => (factReal_pos (k + m)).2 h.symm
      calc Real.ofNat (descFact k m) * Real.inv (factReal (k + m))
          = (Real.ofNat (descFact k m) * (factReal k * Real.inv (factReal k))) * Real.inv (factReal (k + m)) := by
            rw [Real.mul_inv_cancel hfk_ne, Real.mul_one]
        _ = (Real.ofNat (descFact k m) * factReal k) * Real.inv (factReal (k + m)) * Real.inv (factReal k) := by
            rw [← Real.mul_assoc (Real.ofNat _), Real.mul_assoc (Real.ofNat _ * factReal k),
                Real.mul_comm (Real.inv (factReal k)) (Real.inv (factReal (k + m))), ← Real.mul_assoc]
        _ = 1 * Real.inv (factReal k) := by rw [hmul, Real.mul_inv_cancel hfkm_ne]
        _ = Real.inv (factReal k) := Real.one_mul _
    · change Real.ofNat (descFact k m) * 0 + 0 * Real.inv (factReal (k + m)) =
          Real.ofNat (descFact k 0) * 0 + 0 * Real.inv (factReal (k + 0))
      rw [Real.mul_zero, Real.zero_mul, Real.mul_zero, Real.zero_mul]
  rw [hfn] at h1
  exact TendstoC.unique h1 h2

theorem cexp_hasDerivAt (z : C) : HasDerivAtC cexp (cexp z) z := by
  have h := cexpEntire.hasDeriv 0 z
  rw [cexpEntire.deriv_zero, cexp_deriv_eq 1 z] at h; exact h

theorem cexp_zero : cexp 0 = 1 := by
  have h := powerSeriesDeriv_hasSum cexpCoeff_entire 0 0
  have hconst : HasSumC (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * (0 : C) ^ k) 1 := fun ε hε => by
    refine ⟨1, fun n hn => ?_⟩
    have hsum : ∀ m : Nat, 1 ≤ m → sumC (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * (0 : C) ^ k) m = 1 := fun m hm => by
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          change 0 + (1 : C) * cexpCoeff 0 * 1 = 1
          rw [C.zero_add, C.one_mul, C.mul_one]
          unfold cexpCoeff factReal factNat
          have hinv1 : Real.inv 1 = 1 := by have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
          change C.ofReal (Real.inv 1) = 1
          rw [hinv1]; rfl
        | succ m =>
          change sumC _ (m + 1) + C.ofNat (descFact (m + 1) 0) * cexpCoeff (m + 1 + 0) * ((0 : C) ^ m * 0) = 1
          rw [ih (by omega), C.mul_zero, C.mul_zero, C.add_zero]
    rw [hsum n hn, C.sub_self, (C.abs_eq_zero_iff 0).mpr rfl]; exact hε.1
  exact TendstoC.unique h hconst

/-! ### Line Chain Rule and Functional Equation `cexp (z + w) = cexp z * cexp w` -/

theorem HasRealDerivAt.of_complex_line {f : C → C} {d z w : C} {t : Real}
    (hf : HasDerivAtC f d (z + C.ofReal t * w)) :
    HasRealDerivAt (fun s => (f (z + C.ofReal s * w)).re) (d * w).re t ∧
    HasRealDerivAt (fun s => (f (z + C.ofReal s * w)).im) (d * w).im t := by
  have hmain : ∀ ε : Real, (0 : Real) < ε → ∃ δ : Real, (0 : Real) < δ ∧
      ∀ h : Real, Real.abs h ≤ δ → C.abs (f (z + C.ofReal (t + h) * w) - f (z + C.ofReal t * w) - C.ofReal h * (d * w)) ≤ ε * Real.abs h := fun ε hε => by
    by_cases hw : w = 0
    · refine ⟨1, Real.zero_lt_one, fun h _ => ?_⟩
      rw [hw, C.mul_zero, C.mul_zero, C.mul_zero, C.mul_zero, C.sub_self, C.sub_self, (C.abs_eq_zero_iff 0).mpr rfl]
      exact Real.mul_nonneg hε.1 (Real.abs_nonneg h)
    · have hw_pos : (0 : Real) < C.abs w := ⟨C.abs_nonneg w, fun h0 => hw ((C.abs_eq_zero_iff w).mp h0.symm)⟩
      obtain ⟨δ0, hδ0, hfd⟩ := hf (ε / C.abs w) (Real.div_pos hε hw_pos)
      refine ⟨δ0 / C.abs w, Real.div_pos hδ0 hw_pos, fun h hh => ?_⟩
      have harg : z + C.ofReal (t + h) * w = (z + C.ofReal t * w) + C.ofReal h * w := by
        have hadd : C.ofReal (t + h) = C.ofReal t + C.ofReal h := C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
        rw [hadd, C.add_mul, C.add_assoc]
      have hhw : C.abs (C.ofReal h * w) ≤ δ0 := by
        rw [C.abs_mul, C.abs_ofReal]
        have hm := Real.mul_le_mul_of_nonneg_right hh hw_pos.1
        have hc : δ0 / C.abs w * C.abs w = δ0 := by
          rw [Real.div_def, Real.mul_assoc, Real.mul_comm (Real.inv _) _, Real.mul_inv_cancel (fun h => hw_pos.2 h.symm), Real.mul_one]
        rwa [hc] at hm
      have hd := hfd (C.ofReal h * w) hhw
      rw [harg]
      have hmul : C.ofReal h * (d * w) = d * (C.ofReal h * w) := by
        rw [← C.mul_assoc, C.mul_comm (C.ofReal h) d, C.mul_assoc]
      rw [hmul]
      rw [C.abs_mul, C.abs_ofReal] at hd
      have hc : ε / C.abs w * (Real.abs h * C.abs w) = ε * Real.abs h := by
        rw [Real.div_def, Real.mul_assoc ε, Real.mul_comm (Real.inv _) (Real.abs h * C.abs w),
            Real.mul_assoc (Real.abs h), Real.mul_inv_cancel (fun h => hw_pos.2 h.symm), Real.mul_one]
      rwa [hc] at hd
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hm⟩ := hmain ε hε
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have hre : (f (z + C.ofReal (t + h) * w) - f (z + C.ofReal t * w) - C.ofReal h * (d * w)).re =
        (f (z + C.ofReal (t + h) * w)).re - (f (z + C.ofReal t * w)).re - (d * w).re * h := by
      rw [C.re_sub, C.re_sub]
      congr 1
      change h * (d * w).re - 0 * (d * w).im = (d * w).re * h
      rw [Real.zero_mul, Real.sub_eq_add_neg, Real.mul_comm h]
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h0, Real.add_zero]
    rw [← hre]; exact Real.le_trans (C.abs_re_le _) (hm h hh)
  · intro ε hε
    obtain ⟨δ, hδ, hm⟩ := hmain ε hε
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have him : (f (z + C.ofReal (t + h) * w) - f (z + C.ofReal t * w) - C.ofReal h * (d * w)).im =
        (f (z + C.ofReal (t + h) * w)).im - (f (z + C.ofReal t * w)).im - (d * w).im * h := by
      rw [C.im_sub, C.im_sub]
      congr 1
      change h * (d * w).im + 0 * (d * w).re = (d * w).im * h
      rw [Real.zero_mul, Real.add_zero, Real.mul_comm h]
    rw [← him]; exact Real.le_trans (C.abs_im_le _) (hm h hh)

theorem HasRealDerivAt.neg {f : Real → Real} {df x : Real} (hf : HasRealDerivAt f df x) :
    HasRealDerivAt (fun t => -f t) (-df) x := fun ε hε => by
  obtain ⟨δ, hδ, h1⟩ := hf ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hdiff : -f (x + h) - -f x - -df * h = -(f (x + h) - f x - df * h) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.neg_add, Real.neg_add, Real.neg_neg, Real.neg_neg, Real.neg_mul, Real.neg_neg]
  rw [hdiff, Real.abs_neg]; exact h1 h hh

theorem Real.const_of_deriv_zero {g : Real → Real} {a b : Real} (hab : a ≤ b)
    (hd : ∀ t : Real, a ≤ t → t ≤ b → HasRealDerivAt g 0 t) : g b = g a := by
  have h1 : g b ≤ g a := Real.nonincreasing_of_deriv_nonpos hab hd (fun _ _ _ => Real.le_refl 0)
  have h2 : -g b ≤ -g a := @Real.nonincreasing_of_deriv_nonpos (fun t => -g t) (fun _ => 0) a b hab
    (fun t ht1 ht2 => by
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [← h0]; exact HasRealDerivAt.neg (hd t ht1 ht2))
    (fun _ _ _ => Real.le_refl 0)
  have h3 := Real.neg_le_neg h2; rw [Real.neg_neg, Real.neg_neg] at h3
  exact Real.le_antisymm h1 h3

theorem cexp_add_mul_neg (z w : C) : cexp (z + w) * cexp (-w) = cexp z := by
  let f1 (t : Real) : C := cexp (z + C.ofReal t * w)
  let f2 (t : Real) : C := cexp (0 + C.ofReal t * (-w))
  have hprod_re : ∀ t : Real, HasRealDerivAt (fun s => (f1 s * f2 s).re) 0 t := fun t => by
    have ⟨h1r, h1i⟩ := HasRealDerivAt.of_complex_line (cexp_hasDerivAt (z + C.ofReal t * w))
    have ⟨h2r, h2i⟩ := HasRealDerivAt.of_complex_line (cexp_hasDerivAt (0 + C.ofReal t * (-w)))
    have hre_eq : (fun s => (f1 s * f2 s).re) = (fun s => (f1 s).re * (f2 s).re + -((f1 s).im * (f2 s).im)) := by
      funext s; change (f1 s).re * (f2 s).re - (f1 s).im * (f2 s).im = _; rfl
    rw [hre_eq]
    have hd := HasRealDerivAt.add (HasRealDerivAt.mul h1r h2r) (HasRealDerivAt.neg (HasRealDerivAt.mul h1i h2i))
    have hzero : ((f1 t * w).re * (f2 t).re + (f1 t).re * (f2 t * -w).re) +
        -((f1 t * w).im * (f2 t).im + (f1 t).im * (f2 t * -w).im) = 0 := by
      -- It equals ((f1 t * w) * f2 t + f1 t * (f2 t * -w)).re = 0
      have hneg_mul : ∀ a b : C, a * (-b) = -(a * b) := fun a b => C.ext
        (by change a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
            rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add])
        (by change a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
            rw [Real.mul_neg, Real.mul_neg, Real.neg_add])
      have hc0 : (f1 t * w) * f2 t + f1 t * (f2 t * -w) = 0 := by
        rw [hneg_mul (f2 t) w, hneg_mul (f1 t), C.mul_comm (f2 t) w, ← C.mul_assoc (f1 t) w (f2 t), C.add_neg_cancel]
      have hre0 : ((f1 t * w) * f2 t + f1 t * (f2 t * -w)).re = 0 := congrArg C.re hc0
      rw [← hre0]
      change ((f1 t * w).re * (f2 t).re + (f1 t).re * (f2 t * -w).re) +
          -((f1 t * w).im * (f2 t).im + (f1 t).im * (f2 t * -w).im) =
          ((f1 t * w).re * (f2 t).re - (f1 t * w).im * (f2 t).im) +
          ((f1 t).re * (f2 t * -w).re - (f1 t).im * (f2 t * -w).im)
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add]
      have h4 : ∀ p q r s : Real, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
        rw [Real.add_assoc p, ← Real.add_assoc q, Real.add_comm q r, Real.add_assoc r, ← Real.add_assoc p]
      exact h4 _ _ _ _
    rwa [hzero] at hd
  have hprod_im : ∀ t : Real, HasRealDerivAt (fun s => (f1 s * f2 s).im) 0 t := fun t => by
    have ⟨h1r, h1i⟩ := HasRealDerivAt.of_complex_line (cexp_hasDerivAt (z + C.ofReal t * w))
    have ⟨h2r, h2i⟩ := HasRealDerivAt.of_complex_line (cexp_hasDerivAt (0 + C.ofReal t * (-w)))
    have him_eq : (fun s => (f1 s * f2 s).im) = (fun s => (f1 s).re * (f2 s).im + (f1 s).im * (f2 s).re) := rfl
    rw [him_eq]
    have hd := HasRealDerivAt.add (HasRealDerivAt.mul h1r h2i) (HasRealDerivAt.mul h1i h2r)
    have hzero : ((f1 t * w).re * (f2 t).im + (f1 t).re * (f2 t * -w).im) +
        ((f1 t * w).im * (f2 t).re + (f1 t).im * (f2 t * -w).re) = 0 := by
      have hneg_mul : ∀ a b : C, a * (-b) = -(a * b) := fun a b => C.ext
        (by change a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
            rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add])
        (by change a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
            rw [Real.mul_neg, Real.mul_neg, Real.neg_add])
      have hc0 : (f1 t * w) * f2 t + f1 t * (f2 t * -w) = 0 := by
        rw [hneg_mul (f2 t) w, hneg_mul (f1 t), C.mul_comm (f2 t) w, ← C.mul_assoc (f1 t) w (f2 t), C.add_neg_cancel]
      have him0 : ((f1 t * w) * f2 t + f1 t * (f2 t * -w)).im = 0 := congrArg C.im hc0
      rw [← him0]
      change ((f1 t * w).re * (f2 t).im + (f1 t).re * (f2 t * -w).im) +
          ((f1 t * w).im * (f2 t).re + (f1 t).im * (f2 t * -w).re) =
          ((f1 t * w).re * (f2 t).im + (f1 t * w).im * (f2 t).re) +
          ((f1 t).re * (f2 t * -w).im + (f1 t).im * (f2 t * -w).re)
      have h4 : ∀ p q r s : Real, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
        rw [Real.add_assoc p, ← Real.add_assoc q, Real.add_comm q r, Real.add_assoc r, ← Real.add_assoc p]
      exact h4 _ _ _ _
    rwa [hzero] at hd
  have hre := Real.const_of_deriv_zero Real.zero_lt_one.1 (fun t _ _ => hprod_re t)
  have him := Real.const_of_deriv_zero Real.zero_lt_one.1 (fun t _ _ => hprod_im t)
  have heq : f1 1 * f2 1 = f1 0 * f2 0 := C.ext hre him
  have hf1_1 : f1 1 = cexp (z + w) := by dsimp only [f1]; change cexp (z + 1 * w) = _; rw [C.one_mul]
  have hf2_1 : f2 1 = cexp (-w) := by dsimp only [f2]; change cexp (0 + 1 * (-w)) = _; rw [C.one_mul, C.zero_add]
  have hf1_0 : f1 0 = cexp z := by dsimp only [f1]; change cexp (z + 0 * w) = _; rw [C.zero_mul, C.add_zero]
  have hf2_0 : f2 0 = 1 := by dsimp only [f2]; change cexp (0 + 0 * (-w)) = 1; rw [C.zero_mul, C.add_zero, cexp_zero]
  rw [hf1_1, hf2_1, hf1_0, hf2_0, C.mul_one] at heq; exact heq

theorem cexp_mul_neg (w : C) : cexp w * cexp (-w) = 1 := by
  have h := cexp_add_mul_neg 0 w
  rwa [C.zero_add, cexp_zero] at h

theorem cexp_add (z w : C) : cexp (z + w) = cexp z * cexp w := by
  have h := congrArg (· * cexp w) (cexp_add_mul_neg z w)
  rw [C.mul_assoc, C.mul_comm (cexp (-w)) (cexp w), cexp_mul_neg, C.mul_one] at h
  exact h

theorem cexp_ne_zero (z : C) : cexp z ≠ 0 := fun h => by
  have h1 := cexp_mul_neg z
  rw [h, C.zero_mul] at h1
  exact Real.zero_lt_one.2 (congrArg C.re h1)

noncomputable def rexp (x : Real) : Real := (cexp (C.ofReal x)).re

theorem cexp_ofReal (x : Real) : cexp (C.ofReal x) = C.ofReal (rexp x) := by
  apply C.ext
  · rfl
  -- All terms of cexp (C.ofReal x) have im = 0
  have hsum := powerSeriesDeriv_hasSum cexpCoeff_entire 0 (C.ofReal x)
  have him0 : ∀ n : Nat, (sumC (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * (C.ofReal x) ^ k) n).im = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (sumC _ n).im + (C.ofNat (descFact n 0) * cexpCoeff (n + 0) * (C.ofReal x) ^ n).im = 0
      rw [ih, Real.zero_add]
      have hpow : ∀ k : Nat, ((C.ofReal x) ^ k).im = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ihk =>
          change ((C.ofReal x) ^ k).re * 0 + ((C.ofReal x) ^ k).im * x = 0
          rw [ihk, Real.mul_zero, Real.zero_mul, Real.add_zero]
      have h1 : (C.ofNat (descFact n 0) * cexpCoeff (n + 0)).im = 0 := by
        unfold C.ofNat cexpCoeff
        change Real.ofNat (descFact n 0) * 0 + 0 * Real.inv (factReal (n + 0)) = 0
        rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
      change (C.ofNat (descFact n 0) * cexpCoeff (n + 0)).re * ((C.ofReal x) ^ n).im +
          (C.ofNat (descFact n 0) * cexpCoeff (n + 0)).im * ((C.ofReal x) ^ n).re = 0
      rw [hpow n, h1, Real.mul_zero, Real.zero_mul, Real.add_zero]
  exact Classical.byContradiction fun hne => by
    have hpos : (0 : Real) < Real.abs (cexp (C.ofReal x)).im := ⟨Real.abs_nonneg _, fun h0 => hne (Real.abs_eq_zero h0.symm)⟩
    have hε := Real.div_pos hpos Real.two_pos
    obtain ⟨N, hN⟩ := hsum _ hε
    have h1 := Real.le_trans (C.abs_im_le _) (hN N (Nat.le_refl N))
    rw [C.im_sub, him0 N, Real.sub_eq_add_neg, Real.zero_add, Real.abs_neg] at h1
    have hlt : Real.abs (cexp (C.ofReal x)).im / 2 < Real.abs (cexp (C.ofReal x)).im := by
      have := Real.add_lt_add_right hε (Real.abs (cexp (C.ofReal x)).im / 2)
      rwa [Real.zero_add, Real.half_add_half] at this
    exact Real.not_le_of_lt hlt h1

theorem rexp_add (x y : Real) : rexp (x + y) = rexp x * rexp y := by
  have h : C.ofReal (rexp (x + y)) = C.ofReal (rexp x * rexp y) := by
    have h1 : C.ofReal (x + y) = C.ofReal x + C.ofReal y := C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
    rw [← cexp_ofReal, h1, cexp_add, cexp_ofReal, cexp_ofReal]
    apply C.ext
    · change rexp x * rexp y - 0 * 0 = rexp x * rexp y
      rw [Real.zero_mul, Real.sub_eq_add_neg]
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h0, Real.add_zero]
    · change rexp x * 0 + 0 * rexp y = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
  exact congrArg C.re h

theorem rexp_zero : rexp 0 = 1 := congrArg C.re cexp_zero

theorem rexp_pos (x : Real) : (0 : Real) < rexp x := by
  have hsq : rexp x = rexp (x / 2) * rexp (x / 2) := by rw [← rexp_add, Real.half_add_half]
  refine ⟨by rw [hsq]; exact Real.sq_nonneg _, fun h0 => ?_⟩
  have h1 : rexp x * rexp (-x) = 1 := by rw [← rexp_add, Real.add_neg_cancel, rexp_zero]
  rw [← h0, Real.zero_mul] at h1
  exact Real.zero_lt_one.2 h1

theorem rexp_hasRealDerivAt (x : Real) : HasRealDerivAt rexp (rexp x) x := by
  have hline := @HasRealDerivAt.of_complex_line cexp (cexp (0 + C.ofReal x * 1)) 0 1 x (cexp_hasDerivAt (0 + C.ofReal x * 1))
  have hr := hline.1
  have hfn : (fun s => (cexp (0 + C.ofReal s * 1)).re) = rexp := by
    funext s; rw [C.mul_one, C.zero_add]; rfl
  have hd : (cexp (0 + C.ofReal x * 1) * 1).re = rexp x := by
    rw [C.mul_one, C.mul_one, C.zero_add]; rfl
  rw [hfn, hd] at hr; exact hr

theorem rexp_scale_hasRealDerivAt (c x : Real) : HasRealDerivAt (fun t => rexp (c * t)) (c * rexp (c * x)) x := by
  have hline := @HasRealDerivAt.of_complex_line cexp (cexp (0 + C.ofReal x * C.ofReal c)) 0 (C.ofReal c) x
    (cexp_hasDerivAt (0 + C.ofReal x * C.ofReal c))
  have hr := hline.1
  have hmul_ofReal : ∀ a b : Real, C.ofReal a * C.ofReal b = C.ofReal (a * b) := fun a b => C.ext
    (by
      change a * b - 0 * 0 = a * b
      rw [Real.zero_mul, Real.sub_eq_add_neg]
      have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
      rw [h0, Real.add_zero])
    (by change a * 0 + 0 * b = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
  have hfn : (fun s => (cexp (0 + C.ofReal s * C.ofReal c)).re) = (fun s => rexp (c * s)) := by
    funext s; rw [C.zero_add, hmul_ofReal, Real.mul_comm s c]; rfl
  have hd : (cexp (0 + C.ofReal x * C.ofReal c) * C.ofReal c).re = c * rexp (c * x) := by
    rw [C.zero_add, hmul_ofReal, Real.mul_comm x c, cexp_ofReal, hmul_ofReal, Real.mul_comm]; rfl
  rw [hfn, hd] at hr; exact hr

theorem rexp_ge_one_add {x : Real} (hx : (0 : Real) ≤ x) : 1 + x ≤ rexp x := by
  let g (t : Real) : Real := 1 + t - rexp t
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x → HasRealDerivAt g (1 - rexp t) t := fun t _ _ => by
    have h1 : HasRealDerivAt (fun s => (1 : Real) + s) 1 t := fun ε hε =>
      ⟨1, Real.zero_lt_one, fun h _ => by
        have hdiff : (1 + (t + h)) - (1 + t) - 1 * h = 0 := by
          rw [Real.one_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add,
              ← Real.add_assoc 1 t h, Real.add_assoc (1 + t) h, Real.add_comm h (-1 + -t),
              ← Real.add_assoc (1 + t), Real.add_assoc 1 t (-1 + -t), Real.add_comm (-1) (-t),
              ← Real.add_assoc t (-t), Real.add_neg_cancel, Real.zero_add, Real.add_neg_cancel, Real.zero_add, Real.add_neg_cancel]
        rw [hdiff, Real.abs_zero]; exact Real.mul_nonneg hε.1 (Real.abs_nonneg h)⟩
    exact HasRealDerivAt.add h1 (HasRealDerivAt.neg (rexp_hasRealDerivAt t))
  -- Wait: we also need 1 ≤ rexp t for t ≥ 0, which follows from HasRealDerivAt (fun s => -rexp s) (-rexp s) s ≤ 0!
  have hge1 : ∀ t : Real, 0 ≤ t → 1 ≤ rexp t := fun t ht => by
    have hdec := Real.nonincreasing_of_deriv_nonpos ht
      (fun s _ _ => HasRealDerivAt.neg (rexp_hasRealDerivAt s))
      (fun s _ _ => by
        have h1 := Real.neg_le_neg (rexp_pos s).1
        have h0 : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
        rwa [h0] at h1)
    rw [rexp_zero] at hdec
    have h2 := Real.neg_le_neg hdec; rwa [Real.neg_neg, Real.neg_neg] at h2
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t ht _ => by
    have := Real.add_le_add_right (hge1 t ht) (-rexp t)
    rwa [Real.add_neg_cancel] at this)
  dsimp only [g] at hdec
  rw [Real.add_zero, rexp_zero, Real.sub_self] at hdec
  have h1 := Real.add_le_add_right hdec (rexp x)
  rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-rexp x), Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h1
  exact h1

theorem Real.neg_zero : -(0 : Real) = 0 := by rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel]
theorem Real.sub_zero (x : Real) : x - 0 = x := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]

theorem rexp_ge_one_add_all (x : Real) : 1 + x ≤ rexp x := by
  match Real.le_total 0 x with
  | Or.inl hx => exact rexp_ge_one_add hx
  | Or.inr hx =>
    have hle1 : ∀ t : Real, t ≤ 0 → rexp t ≤ 1 := fun t ht => by
      have hpos := rexp_pos t
      have hnn : (0 : Real) ≤ -t := by have h := Real.neg_le_neg ht; rwa [Real.neg_zero] at h
      have hge := rexp_ge_one_add hnn
      have hge1 : (1 : Real) ≤ rexp (-t) := Real.le_trans (by
        have := Real.add_le_add_right hnn 1; rwa [Real.zero_add, Real.add_comm (-t) 1] at this) hge
      have hm := Real.mul_le_mul_of_nonneg_left hge1 hpos.1
      rw [Real.mul_one, ← rexp_add, Real.add_neg_cancel, rexp_zero] at hm; exact hm
    let g (t : Real) : Real := rexp t - (1 + t)
    have hd : ∀ t : Real, x ≤ t → t ≤ 0 → HasRealDerivAt g (rexp t - 1) t := fun t _ _ => by
      have h1 : HasRealDerivAt (fun s => (1 : Real) + s) 1 t := fun ε hε =>
        ⟨1, Real.zero_lt_one, fun h _ => by
          have hdiff : (1 + (t + h)) - (1 + t) - 1 * h = 0 := by
            rw [Real.one_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add,
                ← Real.add_assoc 1 t h, Real.add_assoc (1 + t) h, Real.add_comm h (-1 + -t),
                ← Real.add_assoc (1 + t), Real.add_assoc 1 t (-1 + -t), Real.add_comm (-1) (-t),
                ← Real.add_assoc t (-t), Real.add_neg_cancel, Real.zero_add, Real.add_neg_cancel, Real.zero_add, Real.add_neg_cancel]
          rw [hdiff, Real.abs_zero]; exact Real.mul_nonneg hε.1 (Real.abs_nonneg h)⟩
      exact HasRealDerivAt.add (rexp_hasRealDerivAt t) (HasRealDerivAt.neg h1)
    have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t _ ht => by
      have := Real.add_le_add_right (hle1 t ht) (-1); rwa [Real.add_neg_cancel] at this)
    dsimp only [g] at hdec
    rw [Real.add_zero, rexp_zero, Real.sub_self] at hdec
    have h1 := Real.add_le_add_right hdec (1 + x)
    rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(1 + x)), Real.add_neg_cancel, Real.add_zero] at h1
    exact h1

/-! ### Trigonometric Functions `cos`, `sin`, and `pi` (`3 < pi < 4`) -/

noncomputable def rcos (x : Real) : Real := (cexp (C.ofReal x * C.I)).re
noncomputable def rsin (x : Real) : Real := (cexp (C.ofReal x * C.I)).im

theorem cexp_I_mul (x : Real) : cexp (C.ofReal x * C.I) = ⟨rcos x, rsin x⟩ := rfl

theorem cexp_neg_I_mul (x : Real) : cexp (-(C.ofReal x * C.I)) = C.conj (cexp (C.ofReal x * C.I)) := by
  have hsum := powerSeriesDeriv_hasSum cexpCoeff_entire 0 (C.ofReal x * C.I)
  have hsum_neg := powerSeriesDeriv_hasSum cexpCoeff_entire 0 (-(C.ofReal x * C.I))
  have hconj_sum : HasSumC (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * (-(C.ofReal x * C.I)) ^ k)
      (C.conj (cexp (C.ofReal x * C.I))) := fun ε hε => by
    obtain ⟨N, hN⟩ := hsum ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hconj_add : ∀ a b : C, C.conj (a + b) = C.conj a + C.conj b := fun a b =>
      C.ext rfl (Real.neg_add a.im b.im)
    have hconj_mul : ∀ a b : C, C.conj (a * b) = C.conj a * C.conj b := fun a b => C.ext
      (by change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
          rw [Real.neg_mul, Real.mul_neg, Real.neg_neg])
      (by change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
          rw [Real.mul_neg, Real.neg_mul, Real.neg_add])
    have hconj_pow : ∀ (w : C) (k : Nat), C.conj (w ^ k) = (C.conj w) ^ k := fun w k => by
      induction k with
      | zero => exact C.ext rfl (by change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
      | succ k ih => change C.conj (w ^ k * w) = (C.conj w) ^ k * C.conj w; rw [hconj_mul, ih]
    have hconj_ix : C.conj (C.ofReal x * C.I) = -(C.ofReal x * C.I) := C.ext
      (by change x * 0 - 0 * 1 = -(x * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.neg_zero])
      (by change -(x * 1 + 0 * 0) = -(x * 1 + 0 * 0); rfl)
    have hconj_seq : ∀ m : Nat, sumC (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * (-(C.ofReal x * C.I)) ^ k) m =
        C.conj (sumC (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * (C.ofReal x * C.I) ^ k) m) := fun m => by
      induction m with
      | zero => exact C.ext rfl (by change (0 : Real) = -(0 : Real); rw [Real.neg_zero])
      | succ m ih =>
        change sumC _ m + _ = C.conj (sumC _ m + _)
        rw [hconj_add, ih]; congr 1
        rw [hconj_mul, hconj_mul, hconj_pow, hconj_ix]
        have hconj_r : ∀ r : Real, C.conj (C.ofReal r) = C.ofReal r := fun r =>
          C.ext rfl (by change -(0 : Real) = 0; rw [← Real.zero_add (-(0 : Real)), Real.add_neg_cancel])
        unfold C.ofNat cexpCoeff; rw [hconj_r, hconj_r]
    rw [hconj_seq n]
    have hconj_sub : ∀ a b : C, C.conj a - C.conj b = C.conj (a - b) := fun a b =>
      C.ext rfl (by rw [C.im_sub]; change -a.im - -b.im = -(a.im - b.im); rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add])
    have habs_conj : ∀ a : C, C.abs (C.conj a) = C.abs a := fun a => by
      unfold C.abs C.normSq C.conj; dsimp only; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
    rw [hconj_sub, habs_conj]
    exact hN n hn
  exact TendstoC.unique hsum_neg hconj_sum

theorem rcos_sq_add_rsin_sq (x : Real) : rcos x * rcos x + rsin x * rsin x = 1 := by
  have h1 := cexp_mul_neg (C.ofReal x * C.I)
  rw [cexp_neg_I_mul] at h1
  have hre := congrArg C.re h1
  change rcos x * rcos x - rsin x * (-rsin x) = 1 at hre
  rw [Real.sub_eq_add_neg, Real.mul_neg, Real.neg_neg] at hre
  exact hre

theorem rcos_zero : rcos 0 = 1 := by
  unfold rcos; change (cexp (0 * C.I)).re = 1; rw [C.zero_mul, cexp_zero]; rfl

theorem rsin_zero : rsin 0 = 0 := by
  unfold rsin; change (cexp (0 * C.I)).im = 0; rw [C.zero_mul, cexp_zero]; rfl

theorem rcos_neg (x : Real) : rcos (-x) = rcos x := by
  unfold rcos
  have h1 : C.ofReal (-x) * C.I = -(C.ofReal x * C.I) := C.ext
    (by change (-x) * 0 - 0 * 1 = -(x * 0 - 0 * 1); rw [Real.mul_zero, Real.mul_zero, Real.zero_mul, Real.sub_self, Real.neg_zero])
    (by change (-x) * 1 + 0 * 0 = -(x * 1 + 0 * 0); rw [Real.mul_zero, Real.add_zero, Real.add_zero, Real.mul_one, Real.mul_one])
  rw [h1, cexp_neg_I_mul]; rfl

theorem rsin_neg (x : Real) : rsin (-x) = -rsin x := by
  unfold rsin
  have h1 : C.ofReal (-x) * C.I = -(C.ofReal x * C.I) := C.ext
    (by change (-x) * 0 - 0 * 1 = -(x * 0 - 0 * 1); rw [Real.mul_zero, Real.mul_zero, Real.zero_mul, Real.sub_self, Real.neg_zero])
    (by change (-x) * 1 + 0 * 0 = -(x * 1 + 0 * 0); rw [Real.mul_zero, Real.add_zero, Real.add_zero, Real.mul_one, Real.mul_one])
  rw [h1, cexp_neg_I_mul]; rfl

theorem rcos_le_one (x : Real) : rcos x ≤ 1 := by
  have hsq : rcos x * rcos x ≤ 1 := by
    rw [← rcos_sq_add_rsin_sq x]
    have := Real.add_le_add_right (Real.sq_nonneg (rsin x)) (rcos x * rcos x)
    rwa [Real.zero_add, Real.add_comm] at this
  have h1 := Real.sqrt_le_sqrt (Real.sq_nonneg (rcos x)) hsq
  have hsqrt1 : Real.sqrt 1 = 1 := by
    have h11 : (1 : Real) * 1 = 1 := Real.one_mul 1
    conv => lhs; rw [← h11]
    exact Real.sqrt_sq_self Real.zero_lt_one.1
  rw [hsqrt1] at h1
  match Real.le_total 0 (rcos x) with
  | Or.inl hnn => rwa [Real.sqrt_sq_self hnn] at h1
  | Or.inr hnp => exact Real.le_trans hnp Real.zero_lt_one.1

theorem rcos_rsin_hasRealDerivAt (x : Real) :
    HasRealDerivAt rcos (-rsin x) x ∧ HasRealDerivAt rsin (rcos x) x := by
  have hline := @HasRealDerivAt.of_complex_line cexp (cexp (0 + C.ofReal x * C.I)) 0 C.I x
    (cexp_hasDerivAt (0 + C.ofReal x * C.I))
  have hfn_r : (fun s => (cexp (0 + C.ofReal s * C.I)).re) = rcos := by
    funext s; rw [C.zero_add]; rfl
  have hfn_i : (fun s => (cexp (0 + C.ofReal s * C.I)).im) = rsin := by
    funext s; rw [C.zero_add]; rfl
  have hd_r : (cexp (0 + C.ofReal x * C.I) * C.I).re = -rsin x := by
    rw [C.zero_add]
    change rcos x * 0 - rsin x * 1 = -rsin x
    rw [Real.mul_zero, Real.mul_one, Real.sub_eq_add_neg, Real.zero_add]
  have hd_i : (cexp (0 + C.ofReal x * C.I) * C.I).im = rcos x := by
    rw [C.zero_add]
    change rcos x * 1 + rsin x * 0 = rcos x
    rw [Real.mul_one, Real.mul_zero, Real.add_zero]
  rw [hfn_r, hfn_i, hd_r, hd_i] at hline
  exact hline

theorem HasRealDerivAt.const (c x : Real) : HasRealDerivAt (fun _ => c) 0 x := fun ε hε =>
  ⟨1, Real.zero_lt_one, fun h _ => by
    rw [Real.sub_self, Real.zero_mul, Real.sub_self, Real.abs_zero]
    exact Real.mul_nonneg hε.1 (Real.abs_nonneg h)⟩

theorem HasRealDerivAt.id (x : Real) : HasRealDerivAt (fun t => t) 1 x := fun ε hε =>
  ⟨1, Real.zero_lt_one, fun h _ => by
    have hdiff : (x + h) - x - 1 * h = 0 := by
      rw [Real.one_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_comm x h,
          Real.add_assoc h x (-x), Real.add_neg_cancel, Real.add_zero, Real.add_neg_cancel]
    rw [hdiff, Real.abs_zero]; exact Real.mul_nonneg hε.1 (Real.abs_nonneg h)⟩

theorem HasRealDerivAt.const_mul {f : Real → Real} {df x : Real} (c : Real) (hf : HasRealDerivAt f df x) :
    HasRealDerivAt (fun t => c * f t) (c * df) x := by
  have h := HasRealDerivAt.mul (HasRealDerivAt.const c x) hf
  rwa [Real.zero_mul, Real.zero_add] at h

theorem HasRealDerivAt.pow_nat (n : Nat) (x : Real) :
    HasRealDerivAt (fun t => t ^ (n + 1)) (Real.ofNat (n + 1) * x ^ n) x := by
  induction n with
  | zero =>
    have hfn : (fun t : Real => t ^ 1) = (fun t => t) := by funext t; change 1 * t = t; rw [Real.one_mul]
    rw [hfn]
    have hd : Real.ofNat 1 * x ^ 0 = 1 := by change (1 : Real) * 1 = 1; rw [Real.one_mul]
    rw [hd]; exact HasRealDerivAt.id x
  | succ n ih =>
    have hfn : (fun t : Real => t ^ (n + 2)) = (fun t => t ^ (n + 1) * t) := rfl
    rw [hfn]
    have hm := HasRealDerivAt.mul ih (HasRealDerivAt.id x)
    have hd : Real.ofNat (n + 1) * x ^ n * x + x ^ (n + 1) * 1 = Real.ofNat (n + 2) * x ^ (n + 1) := by
      rw [Real.mul_one, Real.mul_assoc (Real.ofNat (n + 1))]
      change Real.ofNat (n + 1) * x ^ (n + 1) + x ^ (n + 1) = Real.ofNat (n + 2) * x ^ (n + 1)
      rw [Real.ofNat_add (n + 1) 1, Real.add_mul]
      change Real.ofNat (n + 1) * x ^ (n + 1) + x ^ (n + 1) = Real.ofNat (n + 1) * x ^ (n + 1) + 1 * x ^ (n + 1)
      rw [Real.one_mul]
    rwa [hd] at hm

theorem Real.continuousOn_of_hasRealDerivAt {f f' : Real → Real} {a b : Real}
    (hd : ∀ t : Real, a ≤ t → t ≤ b → HasRealDerivAt f (f' t) t) : ContinuousOnReal f a b := fun x hax hxb ε hε => by
  obtain ⟨δ0, hδ0, hf0⟩ := hd x hax hxb 1 Real.zero_lt_one
  let M : Real := Real.abs (f' x) + 1
  have hM : (0 : Real) < M := Real.lt_of_le_of_lt (Real.abs_nonneg (f' x)) (by
    have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (f' x)); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  open Classical in
  let δ : Real := if δ0 ≤ ε / M then δ0 else ε / M
  have hδ : (0 : Real) < δ := by
    change (0 : Real) < if δ0 ≤ ε / M then δ0 else ε / M
    split
    · exact hδ0
    · exact Real.div_pos hε hM
  have hδ_l : δ ≤ δ0 := by
    change (if δ0 ≤ ε / M then δ0 else ε / M) ≤ δ0; split
    · exact Real.le_refl _
    · rename_i h; exact (Real.lt_of_not_le h).1
  have hδ_r : δ ≤ ε / M := by
    change (if δ0 ≤ ε / M then δ0 else ε / M) ≤ ε / M; split
    · rename_i h; exact h
    · exact Real.le_refl _
  refine ⟨δ, hδ, fun y _ _ hyx => ?_⟩
  let h := y - x
  have hy_eq : x + h = y := by dsimp only [h]; rw [Real.sub_eq_add_neg, Real.add_comm y (-x), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  have h1 := hf0 h (Real.le_trans hyx hδ_l)
  rw [hy_eq, Real.one_mul] at h1
  have htri : Real.abs (f y - f x) ≤ M * Real.abs h := by
    have heq : f y - f x = (f y - f x - f' x * h) + f' x * h := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(f' x * h)), Real.add_neg_cancel, Real.add_zero]
    conv => lhs; rw [heq]
    have s1 := Real.le_trans (Real.abs_add_le (f y - f x - f' x * h) (f' x * h))
      (Real.add_le_add h1 (by rw [Real.abs_mul]; exact Real.le_refl _))
    rw [Real.add_comm (Real.abs h)] at s1
    have s2 : Real.abs (f' x) * Real.abs h + Real.abs h = M * Real.abs h := by
      show Real.abs (f' x) * Real.abs h + Real.abs h = (Real.abs (f' x) + 1) * Real.abs h
      rw [Real.add_mul, Real.one_mul]
    rwa [s2] at s1
  have hMδ : M * Real.abs h ≤ ε := by
    have s1 := Real.mul_le_mul_of_nonneg_left (Real.le_trans hyx hδ_r) hM.1
    have hc : M * (ε / M) = ε := by
      rw [Real.div_def, Real.mul_comm ε, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => hM.2 h.symm), Real.one_mul]
    rwa [hc] at s1
  exact Real.le_trans htri hMδ

/-! ### Taylor Inequalities for `rcos` and `rsin` on `[0, ∞)` and Definition of `pi` -/

theorem rsin_le_self {x : Real} (hx : (0 : Real) ≤ x) : rsin x ≤ x := by
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x → HasRealDerivAt (fun s => rsin s - s) (rcos t - 1) t := fun t _ _ =>
    HasRealDerivAt.add (rcos_rsin_hasRealDerivAt t).2 (HasRealDerivAt.neg (HasRealDerivAt.id t))
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t _ _ => by
    have := Real.add_le_add_right (rcos_le_one t) (-1); rwa [Real.add_neg_cancel] at this)
  rw [rsin_zero, Real.sub_self] at hdec
  have h1 := Real.add_le_add_right hdec x
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-x) x, Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem rcos_ge_t2 {x : Real} (hx : (0 : Real) ≤ x) : 1 - x ^ 2 / 2 ≤ rcos x := by
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x → HasRealDerivAt (fun s => (1 - s ^ 2 / 2) - rcos s) (rsin t - t) t := fun t _ _ => by
    have h1 := HasRealDerivAt.add (HasRealDerivAt.const 1 t)
      (HasRealDerivAt.neg (HasRealDerivAt.const_mul (Real.inv 2) (HasRealDerivAt.pow_nat 1 t)))
    have h2 := HasRealDerivAt.add h1 (HasRealDerivAt.neg (rcos_rsin_hasRealDerivAt t).1)
    have hfn : (fun s => (1 + -(Real.inv 2 * s ^ 2)) + -rcos s) = (fun s => (1 - s ^ 2 / 2) - rcos s) := by
      funext s; rw [Real.div_def, Real.mul_comm (s ^ 2) (Real.inv 2)]; rfl
    have hdv : (0 + -(Real.inv 2 * (Real.ofNat 2 * t ^ 1))) + -(-rsin t) = rsin t - t := by
      rw [Real.zero_add, Real.neg_neg, ← Real.mul_assoc (Real.inv 2)]
      change -(Real.inv 2 * 2 * (1 * t)) + rsin t = rsin t - t
      rw [Real.one_mul, Real.mul_comm (Real.inv 2) 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
          Real.one_mul, Real.add_comm]; rfl
    rw [hfn, hdv] at h2; exact h2
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t ht _ => by
    have := Real.add_le_add_right (rsin_le_self ht) (-t); rwa [Real.add_neg_cancel] at this)
  have h0 : (1 - (0 : Real) ^ 2 / 2) - rcos 0 = 0 := by
    rw [rcos_zero]; change (1 - 1 * 0 * 0 * Real.inv 2) - 1 = 0
    rw [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.sub_self]
  rw [h0] at hdec
  have h1 := Real.add_le_add_right hdec (rcos x)
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-rcos x), Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem rsin_ge_t3 {x : Real} (hx : (0 : Real) ≤ x) : x - x ^ 3 / 6 ≤ rsin x := by
  have h6pos : (0 : Real) < 6 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 6), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨6, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h36 : Real.inv 6 * Real.ofNat 3 = Real.inv 2 := by
    have h6eq : (6 : Real) = 2 * 3 := Real.ofNat_mul 2 3
    have h1 : (2 : Real) * (Real.inv 6 * 3) = 1 := by
      rw [Real.mul_comm (Real.inv 6) 3, ← Real.mul_assoc, ← h6eq, Real.mul_inv_cancel (fun h => h6pos.2 h.symm)]
    calc Real.inv 6 * Real.ofNat 3 = 1 * (Real.inv 6 * 3) := (Real.one_mul _).symm
      _ = (Real.inv 2 * 2) * (Real.inv 6 * 3) := by rw [Real.mul_comm (Real.inv 2), Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
      _ = Real.inv 2 * (2 * (Real.inv 6 * 3)) := Real.mul_assoc _ _ _
      _ = Real.inv 2 * 1 := by rw [h1]
      _ = Real.inv 2 := Real.mul_one _
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x → HasRealDerivAt (fun s => (s - s ^ 3 / 6) - rsin s) ((1 - t ^ 2 / 2) - rcos t) t := fun t _ _ => by
    have h1 := HasRealDerivAt.add (HasRealDerivAt.id t)
      (HasRealDerivAt.neg (HasRealDerivAt.const_mul (Real.inv 6) (HasRealDerivAt.pow_nat 2 t)))
    have h2 := HasRealDerivAt.add h1 (HasRealDerivAt.neg (rcos_rsin_hasRealDerivAt t).2)
    have hfn : (fun s => (s + -(Real.inv 6 * s ^ 3)) + -rsin s) = (fun s => (s - s ^ 3 / 6) - rsin s) := by
      funext s; rw [Real.div_def, Real.mul_comm (s ^ 3) (Real.inv 6)]; rfl
    have hdv : (1 + -(Real.inv 6 * (Real.ofNat 3 * t ^ 2))) + -rcos t = (1 - t ^ 2 / 2) - rcos t := by
      rw [← Real.mul_assoc (Real.inv 6), h36, Real.mul_comm (Real.inv 2) (t ^ 2)]; rfl
    rw [hfn, hdv] at h2; exact h2
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t ht _ => by
    have := Real.add_le_add_right (rcos_ge_t2 ht) (-rcos t); rwa [Real.add_neg_cancel] at this)
  have h0 : ((0 : Real) - (0 : Real) ^ 3 / 6) - rsin 0 = 0 := by
    rw [rsin_zero]; change (0 - 1 * 0 * 0 * 0 * Real.inv 6) - 0 = 0
    rw [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.sub_self]
  rw [h0] at hdec
  have h1 := Real.add_le_add_right hdec (rsin x)
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-rsin x), Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem rcos_le_t4 {x : Real} (hx : (0 : Real) ≤ x) : rcos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h6pos : (0 : Real) < 6 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 6), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨6, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h24pos : (0 : Real) < 24 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 24), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨24, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h424 : Real.inv 24 * Real.ofNat 4 = Real.inv 6 := by
    have h24eq : (24 : Real) = 6 * 4 := Real.ofNat_mul 6 4
    have h1 : (6 : Real) * (Real.inv 24 * 4) = 1 := by
      rw [Real.mul_comm (Real.inv 24) 4, ← Real.mul_assoc, ← h24eq, Real.mul_inv_cancel (fun h => h24pos.2 h.symm)]
    calc Real.inv 24 * Real.ofNat 4 = 1 * (Real.inv 24 * 4) := (Real.one_mul _).symm
      _ = (Real.inv 6 * 6) * (Real.inv 24 * 4) := by rw [Real.mul_comm (Real.inv 6), Real.mul_inv_cancel (fun h => h6pos.2 h.symm)]
      _ = Real.inv 6 * (6 * (Real.inv 24 * 4)) := Real.mul_assoc _ _ _
      _ = Real.inv 6 * 1 := by rw [h1]
      _ = Real.inv 6 := Real.mul_one _
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x →
      HasRealDerivAt (fun s => rcos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) ((t - t ^ 3 / 6) - rsin t) t := fun t _ _ => by
    have h1 := HasRealDerivAt.add (HasRealDerivAt.const 1 t)
      (HasRealDerivAt.neg (HasRealDerivAt.const_mul (Real.inv 2) (HasRealDerivAt.pow_nat 1 t)))
    have h2 := HasRealDerivAt.add h1 (HasRealDerivAt.const_mul (Real.inv 24) (HasRealDerivAt.pow_nat 3 t))
    have h3 := HasRealDerivAt.add (rcos_rsin_hasRealDerivAt t).1 (HasRealDerivAt.neg h2)
    have hfn : (fun s => rcos s + -((1 + -(Real.inv 2 * s ^ 2)) + Real.inv 24 * s ^ 4)) =
        (fun s => rcos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) := by
      funext s; rw [Real.div_def, Real.div_def, Real.mul_comm (s ^ 2) (Real.inv 2), Real.mul_comm (s ^ 4) (Real.inv 24)]; rfl
    have hdv : -rsin t + -((0 + -(Real.inv 2 * (Real.ofNat 2 * t ^ 1))) + Real.inv 24 * (Real.ofNat 4 * t ^ 3)) =
        (t - t ^ 3 / 6) - rsin t := by
      rw [Real.zero_add, ← Real.mul_assoc (Real.inv 2), ← Real.mul_assoc (Real.inv 24), h424]
      change -rsin t + -(-(Real.inv 2 * 2 * (1 * t)) + Real.inv 6 * t ^ 3) = (t - t ^ 3 * Real.inv 6) - rsin t
      rw [Real.one_mul, Real.mul_comm (Real.inv 2) 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
          Real.one_mul, Real.neg_add, Real.neg_neg, Real.mul_comm (Real.inv 6) (t ^ 3), Real.add_comm (-rsin t)]; rfl
    rw [hfn, hdv] at h3; exact h3
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t ht _ => by
    have := Real.add_le_add_right (rsin_ge_t3 ht) (-rsin t); rwa [Real.add_neg_cancel] at this)
  have h0 : rcos 0 - (1 - (0 : Real) ^ 2 / 2 + (0 : Real) ^ 4 / 24) = 0 := by
    rw [rcos_zero]; change 1 - (1 - 1 * 0 * 0 * Real.inv 2 + 1 * 0 * 0 * 0 * 0 * Real.inv 24) = 0
    simp only [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero, Real.sub_self]
  rw [h0] at hdec
  have h1 := Real.add_le_add_right hdec (1 - x ^ 2 / 2 + x ^ 4 / 24)
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(1 - x ^ 2 / 2 + x ^ 4 / 24)), Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem rsin_le_t5 {x : Real} (hx : (0 : Real) ≤ x) : rsin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h24pos : (0 : Real) < 24 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 24), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨24, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h120pos : (0 : Real) < 120 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 120), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨120, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h6pos : (0 : Real) < 6 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 6), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨6, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h36 : Real.inv 6 * Real.ofNat 3 = Real.inv 2 := by
    have h6eq : (6 : Real) = 2 * 3 := Real.ofNat_mul 2 3
    have h1 : (2 : Real) * (Real.inv 6 * 3) = 1 := by
      rw [Real.mul_comm (Real.inv 6) 3, ← Real.mul_assoc, ← h6eq, Real.mul_inv_cancel (fun h => h6pos.2 h.symm)]
    calc Real.inv 6 * Real.ofNat 3 = 1 * (Real.inv 6 * 3) := (Real.one_mul _).symm
      _ = (Real.inv 2 * 2) * (Real.inv 6 * 3) := by rw [Real.mul_comm (Real.inv 2), Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
      _ = Real.inv 2 * (2 * (Real.inv 6 * 3)) := Real.mul_assoc _ _ _
      _ = Real.inv 2 * 1 := by rw [h1]
      _ = Real.inv 2 := Real.mul_one _
  have h5120 : Real.inv 120 * Real.ofNat 5 = Real.inv 24 := by
    have h120eq : (120 : Real) = 24 * 5 := Real.ofNat_mul 24 5
    have h1 : (24 : Real) * (Real.inv 120 * 5) = 1 := by
      rw [Real.mul_comm (Real.inv 120) 5, ← Real.mul_assoc, ← h120eq, Real.mul_inv_cancel (fun h => h120pos.2 h.symm)]
    calc Real.inv 120 * Real.ofNat 5 = 1 * (Real.inv 120 * 5) := (Real.one_mul _).symm
      _ = (Real.inv 24 * 24) * (Real.inv 120 * 5) := by rw [Real.mul_comm (Real.inv 24), Real.mul_inv_cancel (fun h => h24pos.2 h.symm)]
      _ = Real.inv 24 * (24 * (Real.inv 120 * 5)) := Real.mul_assoc _ _ _
      _ = Real.inv 24 * 1 := by rw [h1]
      _ = Real.inv 24 := Real.mul_one _
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x →
      HasRealDerivAt (fun s => rsin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) (rcos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)) t := fun t _ _ => by
    have h1 := HasRealDerivAt.add (HasRealDerivAt.id t)
      (HasRealDerivAt.neg (HasRealDerivAt.const_mul (Real.inv 6) (HasRealDerivAt.pow_nat 2 t)))
    have h2 := HasRealDerivAt.add h1 (HasRealDerivAt.const_mul (Real.inv 120) (HasRealDerivAt.pow_nat 4 t))
    have h3 := HasRealDerivAt.add (rcos_rsin_hasRealDerivAt t).2 (HasRealDerivAt.neg h2)
    have hfn : (fun s => rsin s + -((s + -(Real.inv 6 * s ^ 3)) + Real.inv 120 * s ^ 5)) =
        (fun s => rsin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) := by
      funext s; rw [Real.div_def, Real.div_def, Real.mul_comm (s ^ 3) (Real.inv 6), Real.mul_comm (s ^ 5) (Real.inv 120)]; rfl
    have hdv : rcos t + -((1 + -(Real.inv 6 * (Real.ofNat 3 * t ^ 2))) + Real.inv 120 * (Real.ofNat 5 * t ^ 4)) =
        rcos t - (1 - t ^ 2 / 2 + t ^ 4 / 24) := by
      rw [← Real.mul_assoc (Real.inv 6), h36, ← Real.mul_assoc (Real.inv 120), h5120,
          Real.mul_comm (Real.inv 2) (t ^ 2), Real.mul_comm (Real.inv 24) (t ^ 4)]; rfl
    rw [hfn, hdv] at h3; exact h3
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t ht _ => by
    have := Real.add_le_add_right (rcos_le_t4 ht) (-(1 - t ^ 2 / 2 + t ^ 4 / 24)); rwa [Real.add_neg_cancel] at this)
  have h0 : rsin 0 - ((0 : Real) - (0 : Real) ^ 3 / 6 + (0 : Real) ^ 5 / 120) = 0 := by
    rw [rsin_zero]; change 0 - (0 - 1 * 0 * 0 * 0 * Real.inv 6 + 1 * 0 * 0 * 0 * 0 * 0 * Real.inv 120) = 0
    simp only [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.sub_self]
  rw [h0] at hdec
  have h1 := Real.add_le_add_right hdec (x - x ^ 3 / 6 + x ^ 5 / 120)
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(x - x ^ 3 / 6 + x ^ 5 / 120)), Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem rcos_ge_t6 {x : Real} (hx : (0 : Real) ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ rcos x := by
  have h6pos : (0 : Real) < 6 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 6), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨6, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h24pos : (0 : Real) < 24 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 24), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨24, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h120pos : (0 : Real) < 120 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 120), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨120, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h720pos : (0 : Real) < 720 := Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.zero_le 720), fun h => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨720, 1, by omega⟩ := Quotient.exact h; unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  have h424 : Real.inv 24 * Real.ofNat 4 = Real.inv 6 := by
    have h24eq : (24 : Real) = 6 * 4 := Real.ofNat_mul 6 4
    have h1 : (6 : Real) * (Real.inv 24 * 4) = 1 := by
      rw [Real.mul_comm (Real.inv 24) 4, ← Real.mul_assoc, ← h24eq, Real.mul_inv_cancel (fun h => h24pos.2 h.symm)]
    calc Real.inv 24 * Real.ofNat 4 = 1 * (Real.inv 24 * 4) := (Real.one_mul _).symm
      _ = (Real.inv 6 * 6) * (Real.inv 24 * 4) := by rw [Real.mul_comm (Real.inv 6), Real.mul_inv_cancel (fun h => h6pos.2 h.symm)]
      _ = Real.inv 6 * (6 * (Real.inv 24 * 4)) := Real.mul_assoc _ _ _
      _ = Real.inv 6 * 1 := by rw [h1]
      _ = Real.inv 6 := Real.mul_one _
  have h6720 : Real.inv 720 * Real.ofNat 6 = Real.inv 120 := by
    have h720eq : (720 : Real) = 120 * 6 := Real.ofNat_mul 120 6
    have h1 : (120 : Real) * (Real.inv 720 * 6) = 1 := by
      rw [Real.mul_comm (Real.inv 720) 6, ← Real.mul_assoc, ← h720eq, Real.mul_inv_cancel (fun h => h720pos.2 h.symm)]
    calc Real.inv 720 * Real.ofNat 6 = 1 * (Real.inv 720 * 6) := (Real.one_mul _).symm
      _ = (Real.inv 120 * 120) * (Real.inv 720 * 6) := by rw [Real.mul_comm (Real.inv 120), Real.mul_inv_cancel (fun h => h120pos.2 h.symm)]
      _ = Real.inv 120 * (120 * (Real.inv 720 * 6)) := Real.mul_assoc _ _ _
      _ = Real.inv 120 * 1 := by rw [h1]
      _ = Real.inv 120 := Real.mul_one _
  have hd : ∀ t : Real, 0 ≤ t → t ≤ x →
      HasRealDerivAt (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) - rcos s)
        (rsin t - (t - t ^ 3 / 6 + t ^ 5 / 120)) t := fun t _ _ => by
    have h1 := HasRealDerivAt.add (HasRealDerivAt.const 1 t)
      (HasRealDerivAt.neg (HasRealDerivAt.const_mul (Real.inv 2) (HasRealDerivAt.pow_nat 1 t)))
    have h2 := HasRealDerivAt.add h1 (HasRealDerivAt.const_mul (Real.inv 24) (HasRealDerivAt.pow_nat 3 t))
    have h3 := HasRealDerivAt.add h2 (HasRealDerivAt.neg (HasRealDerivAt.const_mul (Real.inv 720) (HasRealDerivAt.pow_nat 5 t)))
    have h4 := HasRealDerivAt.add h3 (HasRealDerivAt.neg (rcos_rsin_hasRealDerivAt t).1)
    have hfn : (fun s => ((1 + -(Real.inv 2 * s ^ 2)) + Real.inv 24 * s ^ 4 + -(Real.inv 720 * s ^ 6)) + -rcos s) =
        (fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) - rcos s) := by
      funext s; rw [Real.div_def, Real.div_def, Real.div_def, Real.mul_comm (s ^ 2) (Real.inv 2),
          Real.mul_comm (s ^ 4) (Real.inv 24), Real.mul_comm (s ^ 6) (Real.inv 720)]; rfl
    have hdv : ((0 + -(Real.inv 2 * (Real.ofNat 2 * t ^ 1))) + Real.inv 24 * (Real.ofNat 4 * t ^ 3) +
        -(Real.inv 720 * (Real.ofNat 6 * t ^ 5))) + -(-rsin t) = rsin t - (t - t ^ 3 / 6 + t ^ 5 / 120) := by
      rw [Real.zero_add, Real.neg_neg, ← Real.mul_assoc (Real.inv 2), ← Real.mul_assoc (Real.inv 24), h424,
          ← Real.mul_assoc (Real.inv 720), h6720]
      change (-(Real.inv 2 * 2 * (1 * t)) + Real.inv 6 * t ^ 3 + -(Real.inv 120 * t ^ 5)) + rsin t =
        rsin t - (t - t ^ 3 * Real.inv 6 + t ^ 5 * Real.inv 120)
      rw [Real.one_mul, Real.mul_comm (Real.inv 2) 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
          Real.one_mul, Real.mul_comm (Real.inv 6) (t ^ 3), Real.mul_comm (Real.inv 120) (t ^ 5),
          Real.add_comm _ (rsin t), Real.sub_eq_add_neg (rsin t), Real.sub_eq_add_neg t, Real.neg_add, Real.neg_add, Real.neg_neg]
    rw [hfn, hdv] at h4; exact h4
  have hdec := Real.nonincreasing_of_deriv_nonpos hx hd (fun t ht _ => by
    have := Real.add_le_add_right (rsin_le_t5 ht) (-(t - t ^ 3 / 6 + t ^ 5 / 120)); rwa [Real.add_neg_cancel] at this)
  have h0 : (1 - (0 : Real) ^ 2 / 2 + (0 : Real) ^ 4 / 24 - (0 : Real) ^ 6 / 720) - rcos 0 = 0 := by
    rw [rcos_zero]; change (1 - 1 * 0 * 0 * Real.inv 2 + 1 * 0 * 0 * 0 * 0 * Real.inv 24 - 1 * 0 * 0 * 0 * 0 * 0 * 0 * Real.inv 720) - 1 = 0
    simp only [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero, Real.sub_self]
  rw [h0] at hdec
  have h1 := Real.add_le_add_right hdec (rcos x)
  rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-rcos x), Real.add_neg_cancel, Real.add_zero] at h1
  exact h1

theorem Real.ofQ_div_eq {p q : Q} (hq : q ≠ 0) : Real.ofQ (p / q) = Real.ofQ p / Real.ofQ q := by
  have hqR : Real.ofQ q ≠ 0 := fun h => hq (by
    have heq : RCauchy.equiv (RCauchy.const q) (RCauchy.const 0) := Quotient.exact h
    exact Classical.byContradiction fun hne => by
      have hpos : (0 : Q) < Q.abs q := ⟨Q.abs_nonneg q, fun h0 => hne (by
        have hle : Q.abs q ≤ 0 := h0 ▸ Q.le_refl 0
        have ⟨h1, h2⟩ := Q.abs_le_iff.mp hle
        have hn0 : -(0 : Q) = 0 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; simp
        rw [hn0] at h1; exact Q.le_antisymm h2 h1)⟩
      obtain ⟨k, hk⟩ := Q.exists_invNat_lt hpos
      obtain ⟨N, hN⟩ := heq k
      have hm := hN N (Nat.le_refl N)
      change Q.abs (q - 0) ≤ Q.invNat k at hm
      have hq0 : q - 0 = q := by
        rw [Q.sub_eq_add_neg]; have hn0 : -(0 : Q) = 0 := by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; simp
        rw [hn0, Q.add_zero]
      rw [hq0] at hm
      exact hk.2 (Q.le_antisymm hk.1 hm))
  have hmul : Real.ofQ (p / q) * Real.ofQ q = Real.ofQ p := by
    rw [← Real.ofQ_mul]; congr 1
    change p * Q.inv q * q = p
    rw [Q.mul_assoc, Q.mul_comm (Q.inv q) q, Q.mul_inv_cancel hq, Q.mul_one]
  calc Real.ofQ (p / q) = Real.ofQ (p / q) * 1 := (Real.mul_one _).symm
    _ = Real.ofQ (p / q) * (Real.ofQ q * Real.inv (Real.ofQ q)) := by rw [Real.mul_inv_cancel hqR]
    _ = (Real.ofQ (p / q) * Real.ofQ q) * Real.inv (Real.ofQ q) := (Real.mul_assoc _ _ _).symm
    _ = Real.ofQ p / Real.ofQ q := by rw [hmul]; rfl

theorem Q.ofNat_ne_zero (n : Nat) (hn : 0 < n) : Q.ofNat n ≠ 0 := fun h => by
  have hq : QRaw.equiv ⟨(n : Int), 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h
  unfold QRaw.equiv at hq; dsimp only at hq; omega

theorem Real.ofNat_lt_ofNat {m n : Nat} (h : m < n) : Real.ofNat m < Real.ofNat n :=
  Real.ofQ_lt_of_lt ⟨Q.ofNat_le_ofNat (Nat.le_of_lt h), fun heq => by
    have hq : QRaw.equiv ⟨(m : Int), 1, by omega⟩ ⟨(n : Int), 1, by omega⟩ := Quotient.exact heq
    unfold QRaw.equiv at hq; dsimp only at hq; omega⟩

theorem Q.mk_eq {n1 n2 : Int} {d1 d2 : Nat} (h1 : 0 < d1) (h2 : 0 < d2) (heq : n1 * d2 = n2 * d1) :
    Q.mk n1 d1 h1 = Q.mk n2 d2 h2 := Quotient.sound heq

theorem rcos_two_neg : rcos 2 < 0 := by
  have h := rcos_le_t4 Real.two_pos.1
  have hval : (1 : Real) - (2 : Real) ^ 2 / 2 + (2 : Real) ^ 4 / 24 = Real.ofQ (Q.mk (-1) 3 (by omega)) := by
    have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
    have hq24 : (24 : Q) ≠ 0 := Q.ofNat_ne_zero 24 (by omega)
    have hp2 : (2 : Real) ^ 2 = Real.ofQ (Q.ofNat 4) := by
      change (1 : Real) * Real.ofNat 2 * Real.ofNat 2 = Real.ofNat 4
      rw [Real.one_mul, ← Real.ofNat_mul 2 2]
    have hp4 : (2 : Real) ^ 4 = Real.ofQ (Q.ofNat 16) := by
      change (1 : Real) * Real.ofNat 2 * Real.ofNat 2 * Real.ofNat 2 * Real.ofNat 2 = Real.ofNat 16
      rw [Real.one_mul, ← Real.ofNat_mul 2 2, ← Real.ofNat_mul 4 2, ← Real.ofNat_mul 8 2]
    rw [hp2, hp4]
    change Real.ofQ 1 - Real.ofQ 4 / Real.ofQ 2 + Real.ofQ 16 / Real.ofQ 24 = _
    rw [← Real.ofQ_div_eq hq2, ← Real.ofQ_div_eq hq24, Real.sub_eq_add_neg, ← Real.ofQ_neg, ← Real.ofQ_add, ← Real.ofQ_add]
    congr 1
    apply Quotient.sound; change QRaw.equiv _ _
    unfold QRaw.equiv QRaw.add QRaw.neg QRaw.mul QRaw.inv; simp
  rw [hval] at h
  have hlt : Real.ofQ (Q.mk (-1) 3 (by omega)) < Real.ofQ 0 := Real.ofQ_lt_of_lt ⟨by
    change QRaw.le ⟨-1, 3, _⟩ ⟨0, 1, _⟩; unfold QRaw.le; dsimp only; omega, fun heq => by
    have hq : QRaw.equiv ⟨-1, 3, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact heq
    unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  exact Real.lt_of_le_of_lt h hlt

theorem rcos_three_halves_pos : (0 : Real) < rcos ((3 : Real) / 2) := by
  have h32_pos : (0 : Real) ≤ (3 : Real) / 2 := (Real.div_pos (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) Real.two_pos).1
  have h := rcos_ge_t6 h32_pos
  have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
  have hq24 : (24 : Q) ≠ 0 := Q.ofNat_ne_zero 24 (by omega)
  have hq720 : (720 : Q) ≠ 0 := Q.ofNat_ne_zero 720 (by omega)
  let q32 : Q := Q.mk 3 2 (by omega)
  have hq32_eq : (3 : Real) / 2 = Real.ofQ q32 := by
    change Real.ofQ 3 / Real.ofQ 2 = Real.ofQ q32
    rw [← Real.ofQ_div_eq hq2]
    exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
  have hq_sq : q32 * q32 = Q.mk 9 4 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp)
  have hq_p4 : Q.mk 9 4 (by omega) * Q.mk 9 4 (by omega) = Q.mk 81 16 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp)
  have hq_p6 : Q.mk 81 16 (by omega) * Q.mk 9 4 (by omega) = Q.mk 729 64 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp)
  have hp2 : (Real.ofQ q32) ^ 2 = Real.ofQ (Q.mk 9 4 (by omega)) := by
    change (1 : Real) * Real.ofQ q32 * Real.ofQ q32 = _; rw [Real.one_mul, ← Real.ofQ_mul, hq_sq]
  have hp4 : (Real.ofQ q32) ^ 4 = Real.ofQ (Q.mk 81 16 (by omega)) := by
    have h4eq : (Real.ofQ q32) ^ 4 = (Real.ofQ q32) ^ 2 * (Real.ofQ q32) ^ 2 := by rw [Real.pow_mul_pow]
    rw [h4eq, hp2, ← Real.ofQ_mul, hq_p4]
  have hp6 : (Real.ofQ q32) ^ 6 = Real.ofQ (Q.mk 729 64 (by omega)) := by
    have h6eq : (Real.ofQ q32) ^ 6 = (Real.ofQ q32) ^ 4 * (Real.ofQ q32) ^ 2 := by rw [Real.pow_mul_pow]
    rw [h6eq, hp4, hp2, ← Real.ofQ_mul, hq_p6]
  have hd2 : Q.mk 9 4 (by omega) / 2 = Q.mk 9 8 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp)
  have hd4 : Q.mk 81 16 (by omega) / 24 = Q.mk 81 384 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp)
  have hd6 : Q.mk 729 64 (by omega) / 720 = Q.mk 729 46080 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp)
  have hval : (1 : Real) - ((3 : Real) / 2) ^ 2 / 2 + ((3 : Real) / 2) ^ 4 / 24 - ((3 : Real) / 2) ^ 6 / 720 =
      Real.ofQ (Q.mk 3231 46080 (by omega)) := by
    rw [hq32_eq, hp2, hp4, hp6]
    change Real.ofQ 1 - Real.ofQ (Q.mk 9 4 (by omega)) / Real.ofQ 2 +
        Real.ofQ (Q.mk 81 16 (by omega)) / Real.ofQ 24 -
        Real.ofQ (Q.mk 729 64 (by omega)) / Real.ofQ 720 = _
    rw [← Real.ofQ_div_eq hq2, ← Real.ofQ_div_eq hq24, ← Real.ofQ_div_eq hq720, hd2, hd4, hd6,
        Real.sub_eq_add_neg, Real.sub_eq_add_neg, ← Real.ofQ_neg, ← Real.ofQ_neg,
        ← Real.ofQ_add, ← Real.ofQ_add, ← Real.ofQ_add]
    have hs1 : (1 : Q) + -(Q.mk 9 8 (by omega)) = Q.mk (-1) 8 (by omega) :=
      Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg; simp)
    have hs2 : Q.mk (-1) 8 (by omega) + Q.mk 81 384 (by omega) = Q.mk 33 384 (by omega) :=
      Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp)
    have hs3 : Q.mk 33 384 (by omega) + -(Q.mk 729 46080 (by omega)) = Q.mk 3231 46080 (by omega) :=
      Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg; simp)
    rw [hs1, hs2, hs3]
  rw [hval] at h
  have hlt : Real.ofQ 0 < Real.ofQ (Q.mk 3231 46080 (by omega)) := Real.ofQ_lt_of_lt ⟨by
    change QRaw.le ⟨0, 1, _⟩ ⟨3231, 46080, _⟩; unfold QRaw.le; dsimp only; omega, fun heq => by
    have hq : QRaw.equiv ⟨0, 1, by omega⟩ ⟨3231, 46080, by omega⟩ := Quotient.exact heq
    unfold QRaw.equiv at hq; dsimp only at hq; omega⟩
  exact Real.lt_of_lt_of_le hlt h

theorem rcos_half_le : rcos ((1 : Real) / 2) ≤ (9 : Real) / 10 := by
  have h12_nn : (0 : Real) ≤ (1 : Real) / 2 := (Real.div_pos Real.zero_lt_one Real.two_pos).1
  have h := rcos_le_t4 h12_nn
  have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
  have hq10 : (10 : Q) ≠ 0 := Q.ofNat_ne_zero 10 (by omega)
  have hq24 : (24 : Q) ≠ 0 := Q.ofNat_ne_zero 24 (by omega)
  let q12 : Q := Q.mk 1 2 (by omega)
  have hq12_eq : (1 : Real) / 2 = Real.ofQ q12 := by
    change Real.ofQ 1 / Real.ofQ 2 = Real.ofQ q12
    rw [← Real.ofQ_div_eq hq2]
    exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
  have hq_sq : q12 * q12 = Q.mk 1 4 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp)
  have hq_p4 : Q.mk 1 4 (by omega) * Q.mk 1 4 (by omega) = Q.mk 1 16 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp)
  have hp2 : (Real.ofQ q12) ^ 2 = Real.ofQ (Q.mk 1 4 (by omega)) := by
    change (1 : Real) * Real.ofQ q12 * Real.ofQ q12 = _; rw [Real.one_mul, ← Real.ofQ_mul, hq_sq]
  have hp4 : (Real.ofQ q12) ^ 4 = Real.ofQ (Q.mk 1 16 (by omega)) := by
    have h4eq : (Real.ofQ q12) ^ 4 = (Real.ofQ q12) ^ 2 * (Real.ofQ q12) ^ 2 := by rw [Real.pow_mul_pow]
    rw [h4eq, hp2, ← Real.ofQ_mul, hq_p4]
  have hd2 : Q.mk 1 4 (by omega) / 2 = Q.mk 1 8 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp)
  have hd4 : Q.mk 1 16 (by omega) / 24 = Q.mk 1 384 (by omega) :=
    Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp)
  have hval : (1 : Real) - ((1 : Real) / 2) ^ 2 / 2 + ((1 : Real) / 2) ^ 4 / 24 ≤ (9 : Real) / 10 := by
    rw [hq12_eq, hp2, hp4]
    change Real.ofQ 1 - Real.ofQ (Q.mk 1 4 (by omega)) / Real.ofQ 2 +
        Real.ofQ (Q.mk 1 16 (by omega)) / Real.ofQ 24 ≤ Real.ofQ 9 / Real.ofQ 10
    rw [← Real.ofQ_div_eq hq2, ← Real.ofQ_div_eq hq24, ← Real.ofQ_div_eq hq10, hd2, hd4,
        Real.sub_eq_add_neg, ← Real.ofQ_neg, ← Real.ofQ_add, ← Real.ofQ_add]
    have hs1 : (1 : Q) + -(Q.mk 1 8 (by omega)) = Q.mk 7 8 (by omega) :=
      Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg; simp)
    have hs2 : Q.mk 7 8 (by omega) + Q.mk 1 384 (by omega) = Q.mk 337 384 (by omega) :=
      Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp)
    rw [hs1, hs2]
    apply Real.ofQ_le
    change QRaw.le _ _
    unfold QRaw.le QRaw.mul QRaw.inv; simp
  exact Real.le_trans h hval

theorem rsin_pos_on_0_2 {x : Real} (hx0 : (0 : Real) < x) (hx2 : x ≤ 2) : (0 : Real) < rsin x := by
  have h := rsin_ge_t3 hx0.1
  have h6pos : (0 : Real) < 6 := Real.ofNat_lt_ofNat (show 0 < 6 by omega)
  have hxsq : x * x ≤ 4 := by
    have h1 := Real.mul_le_mul_of_nonneg_right hx2 hx0.1
    have h2 := Real.mul_le_mul_of_nonneg_left hx2 Real.two_pos.1
    have h4 : (2 : Real) * 2 = 4 := (Real.ofNat_mul 2 2).symm
    rw [h4] at h2; exact Real.le_trans h1 h2
  have hxsq_div : x * x / 6 ≤ (4 : Real) / 6 := Real.mul_le_mul_of_nonneg_right hxsq (Real.inv_pos h6pos).1
  have h46_lt : (4 : Real) / 6 < 1 := by
    have h46 : (4 : Real) < 6 := Real.ofNat_lt_ofNat (show 4 < 6 by omega)
    have hm := Real.mul_le_mul_of_nonneg_right h46.1 (Real.inv_pos h6pos).1
    rw [Real.mul_inv_cancel (fun h => h6pos.2 h.symm)] at hm
    refine ⟨hm, fun heq => h46.2 ?_⟩
    have h1 := congrArg (· * 6) heq
    rw [Real.div_def, Real.mul_assoc, Real.mul_comm (Real.inv 6) 6, Real.mul_inv_cancel (fun h => h6pos.2 h.symm),
        Real.mul_one, Real.one_mul] at h1; exact h1
  have hfac : (0 : Real) < 1 - x * x / 6 := Real.sub_pos_of_lt (Real.lt_of_le_of_lt hxsq_div h46_lt)
  have heq : x - x ^ 3 / 6 = x * (1 - x * x / 6) := by
    change x - (1 * x * x * x) * Real.inv 6 = x * (1 - x * x * Real.inv 6)
    rw [Real.one_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.mul_add, Real.mul_one, Real.mul_neg,
        Real.mul_assoc x x x, Real.mul_assoc x (x * x)]
  rw [heq] at h
  exact Real.lt_of_lt_of_le (Real.mul_pos hx0 hfac) h

theorem exists_pi_half : ∃ p : Real, (3 : Real) / 2 ≤ p ∧ p ≤ 2 ∧ rcos p = 0 := by
  have h32_le_2 : (3 : Real) / 2 ≤ 2 := by
    have h34 : (3 : Real) ≤ 4 := Real.ofNat_le_ofNat (show 3 ≤ 4 by omega)
    have hm := Real.mul_le_mul_of_nonneg_right h34 (Real.inv_pos Real.two_pos).1
    have h42 : (4 : Real) * Real.inv 2 = 2 := by
      have h4 : (4 : Real) = 2 * 2 := Real.ofNat_mul 2 2
      rw [h4, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
    rw [h42] at hm; exact hm
  have hcont : ContinuousOnReal (fun t => -rcos t) ((3 : Real) / 2) 2 :=
    Real.continuousOn_of_hasRealDerivAt (fun t _ _ => by
      have hd := HasRealDerivAt.neg (rcos_rsin_hasRealDerivAt t).1
      rwa [Real.neg_neg] at hd)
  have ha : -rcos ((3 : Real) / 2) ≤ 0 := by
    have := Real.neg_le_neg rcos_three_halves_pos.1; rwa [Real.neg_zero] at this
  have hb : (0 : Real) ≤ -rcos 2 := by
    have := Real.neg_le_neg rcos_two_neg.1; rwa [Real.neg_zero] at this
  obtain ⟨p, hp1, hp2, hfp⟩ := Real.ivt h32_le_2 hcont ha hb
  refine ⟨p, hp1, hp2, ?_⟩
  have := congrArg (fun u => -u) hfp; rwa [Real.neg_neg, Real.neg_zero] at this

noncomputable def piHalf : Real := Classical.choose exists_pi_half
noncomputable def rpi : Real := 2 * piHalf

theorem piHalf_ge : (3 : Real) / 2 ≤ piHalf := (Classical.choose_spec exists_pi_half).1
theorem piHalf_le : piHalf ≤ 2 := (Classical.choose_spec exists_pi_half).2.1
theorem rcos_piHalf : rcos piHalf = 0 := (Classical.choose_spec exists_pi_half).2.2

theorem rpi_gt_three : (3 : Real) < rpi := by
  have hlt : (3 : Real) / 2 < piHalf := ⟨piHalf_ge, fun h => rcos_three_halves_pos.2 (by rw [h, rcos_piHalf])⟩
  have hmul : (3 : Real) ≤ 2 * piHalf := by
    have hm := Real.mul_le_mul_of_nonneg_left hlt.1 Real.two_pos.1
    have h23 : (2 : Real) * ((3 : Real) / 2) = 3 := by
      rw [Real.div_def, Real.mul_comm 3, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.one_mul]
    rwa [h23] at hm
  refine ⟨hmul, fun heq => hlt.2 ?_⟩
  have h1 := congrArg (· * Real.inv 2) heq
  unfold rpi at h1
  rw [Real.mul_comm 2 piHalf, Real.mul_assoc piHalf, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one] at h1
  exact h1

theorem rpi_lt_four : rpi < 4 := by
  have hlt : piHalf < 2 := ⟨piHalf_le, fun h => rcos_two_neg.2 (by rw [← h, rcos_piHalf])⟩
  have hmul : 2 * piHalf ≤ 4 := by
    have hm := Real.mul_le_mul_of_nonneg_left hlt.1 Real.two_pos.1
    have h4 : (2 : Real) * 2 = 4 := (Real.ofNat_mul 2 2).symm
    rwa [h4] at hm
  refine ⟨hmul, fun heq => hlt.2 ?_⟩
  have h1 := congrArg (· * Real.inv 2) heq
  unfold rpi at h1
  have h4 : (4 : Real) = 2 * 2 := Real.ofNat_mul 2 2
  rw [Real.mul_comm 2 piHalf, Real.mul_assoc piHalf, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
      Real.mul_one, h4, Real.mul_assoc 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one] at h1
  exact h1

theorem rsin_piHalf : rsin piHalf = 1 := by
  have h32_pos : (0 : Real) < (3 : Real) / 2 := Real.div_pos (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) Real.two_pos
  have hpos : (0 : Real) < rsin piHalf := rsin_pos_on_0_2 (Real.lt_of_lt_of_le h32_pos piHalf_ge) piHalf_le
  have hsq := rcos_sq_add_rsin_sq piHalf
  rw [rcos_piHalf, Real.zero_mul, Real.zero_add] at hsq
  have h1 : Real.sqrt (rsin piHalf * rsin piHalf) = Real.sqrt 1 := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_self hpos.1] at h1
  have hsqrt1 : Real.sqrt 1 = 1 := by
    have h11 : (1 : Real) * 1 = 1 := Real.one_mul 1
    conv => lhs; rw [← h11]
    exact Real.sqrt_sq_self Real.zero_lt_one.1
  rwa [hsqrt1] at h1

theorem cexp_piHalf_I : cexp (C.ofReal piHalf * C.I) = C.I :=
  C.ext rcos_piHalf rsin_piHalf

theorem cexp_rpi_I : cexp (C.ofReal rpi * C.I) = -1 := by
  have h1 : C.ofReal rpi * C.I = C.ofReal piHalf * C.I + C.ofReal piHalf * C.I := by
    unfold rpi
    have h2p : (2 : Real) * piHalf = piHalf + piHalf := by rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
    rw [h2p]
    have hadd : C.ofReal (piHalf + piHalf) = C.ofReal piHalf + C.ofReal piHalf :=
      C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
    rw [hadd, C.add_mul]
  rw [h1, cexp_add, cexp_piHalf_I]
  apply C.ext
  · change 0 * 0 - 1 * 1 = -1; rw [Real.zero_mul, Real.one_mul, Real.sub_eq_add_neg, Real.zero_add]
  · change 0 * 1 + 1 * 0 = -(0 : Real); rw [Real.zero_mul, Real.mul_zero, Real.add_zero, Real.neg_zero]

theorem cexp_two_rpi_I : cexp (C.ofReal (2 * rpi) * C.I) = 1 := by
  have h1 : C.ofReal (2 * rpi) * C.I = C.ofReal rpi * C.I + C.ofReal rpi * C.I := by
    have h2p : (2 : Real) * rpi = rpi + rpi := by rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
    rw [h2p]
    have hadd : C.ofReal (rpi + rpi) = C.ofReal rpi + C.ofReal rpi :=
      C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
    rw [hadd, C.add_mul]
  rw [h1, cexp_add, cexp_rpi_I]
  apply C.ext
  · change (-1 : Real) * (-1) - (-(0 : Real)) * (-(0 : Real)) = 1
    rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.one_mul, Real.neg_zero, Real.zero_mul, Real.sub_zero]
  · change (-1 : Real) * (-(0 : Real)) + (-(0 : Real)) * (-1) = 0
    rw [Real.neg_zero, Real.mul_zero, Real.zero_mul, Real.add_zero]

/-! ### Periodicity of `cexp`, `cexp_eq_one_iff`, Lower Bound on `|1 - cexp u|`, and L2-Gronwall Bound -/

theorem Real.exists_int_nearest (x : Real) {p : Real} (hp : (0 : Real) < p) :
    ∃ k : Int, Real.abs (x - p * Real.ofInt k) ≤ p / 2 := by
  -- Find integer k = floor(x/p + 1/2) via archimedean property
  let y : Real := x / p + (1 : Real) / 2
  have hex_nat : ∀ u : Real, 0 ≤ u → ∃ n : Nat, Real.ofNat n ≤ u ∧ u < Real.ofNat (n + 1) := fun u hu => by
    obtain ⟨B, hB⟩ := Real.archimedean u
    -- Induction on B
    have haux : ∀ m : Nat, u < Real.ofNat (m + 1) → ∃ n : Nat, Real.ofNat n ≤ u ∧ u < Real.ofNat (n + 1) := fun m => by
      induction m with
      | zero => intro hlt; exact ⟨0, hu, hlt⟩
      | succ m ih =>
        intro hlt
        match Real.le_total (Real.ofNat (m + 1)) u with
        | Or.inl hle => exact ⟨m + 1, hle, hlt⟩
        | Or.inr hle =>
          by_cases heq : u = Real.ofNat (m + 1)
          · exact ⟨m + 1, heq ▸ Real.le_refl _, hlt⟩
          · exact ih ⟨hle, heq⟩
    exact haux B (Real.lt_of_le_of_lt hB (Real.ofNat_lt_ofNat (by omega)))
  have hex_int : ∃ k : Int, Real.ofInt k ≤ y ∧ y < Real.ofInt (k + 1) := by
    match Real.le_total 0 y with
    | Or.inl hy =>
      obtain ⟨n, hn1, hn2⟩ := hex_nat y hy
      exact ⟨(n : Int), hn1, hn2⟩
    | Or.inr hy =>
      have hny : (0 : Real) ≤ -y := by have := Real.neg_le_neg hy; rwa [Real.neg_zero] at this
      obtain ⟨n, hn1, hn2⟩ := hex_nat (-y) hny
      by_cases heq : -y = Real.ofNat n
      · refine ⟨-(n : Int), ?_, ?_⟩
        · have hy_eq : y = -Real.ofNat n := by have := congrArg (fun u => -u) heq; rwa [Real.neg_neg] at this
          rw [Real.ofInt_neg]; change -Real.ofNat n ≤ y; rw [← hy_eq]; exact Real.le_refl y
        · have hy_eq : y = -Real.ofNat n := by have := congrArg (fun u => -u) heq; rwa [Real.neg_neg] at this
          rw [Real.ofInt_add, Real.ofInt_neg]; change y < -Real.ofNat n + 1; rw [← hy_eq]
          have := Real.add_lt_add_right Real.zero_lt_one y; rwa [Real.zero_add, Real.add_comm 1 y] at this
      · refine ⟨-((n + 1 : Nat) : Int), ?_, ?_⟩
        · rw [Real.ofInt_neg]
          have h := Real.neg_le_neg hn2.1; rwa [Real.neg_neg] at h
        · have hlt : Real.ofNat n < -y := ⟨hn1, fun h => heq h.symm⟩
          have h1 : -((n + 1 : Nat) : Int) + 1 = -(n : Int) := by omega
          rw [h1, Real.ofInt_neg]
          refine ⟨by have := Real.neg_le_neg hlt.1; rwa [Real.neg_neg] at this, fun heq' => hlt.2 ?_⟩
          have h2 := congrArg (fun u => -u) heq'; rw [Real.neg_neg] at h2; exact h2.symm
  obtain ⟨k, hk1, hk2⟩ := hex_int
  refine ⟨k, ?_⟩
  -- k ≤ x/p + 1/2 < k + 1 => -1/2 ≤ x/p - k ≤ 1/2 => |x - p*k| ≤ p/2
  have hlow : -((1 : Real) / 2) ≤ x / p - Real.ofInt k := by
    have h1 := Real.add_le_add_right hk1 (-Real.ofInt k + -((1 : Real) / 2))
    have hl : Real.ofInt k + (-Real.ofInt k + -((1 : Real) / 2)) = -((1 : Real) / 2) := by
      rw [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    have hr : (x / p + (1 : Real) / 2) + (-Real.ofInt k + -((1 : Real) / 2)) = x / p - Real.ofInt k := by
      rw [Real.sub_eq_add_neg, Real.add_assoc (x / p), ← Real.add_assoc ((1 : Real) / 2),
          Real.add_comm ((1 : Real) / 2) (-Real.ofInt k), Real.add_assoc (-Real.ofInt k),
          Real.add_neg_cancel, Real.add_zero]
    rw [hl, hr] at h1; exact h1
  have hhigh : x / p - Real.ofInt k ≤ (1 : Real) / 2 := by
    have h1 := Real.add_le_add_right hk2.1 (-Real.ofInt k + -((1 : Real) / 2))
    have hl : (x / p + (1 : Real) / 2) + (-Real.ofInt k + -((1 : Real) / 2)) = x / p - Real.ofInt k := by
      rw [Real.sub_eq_add_neg, Real.add_assoc (x / p), ← Real.add_assoc ((1 : Real) / 2),
          Real.add_comm ((1 : Real) / 2) (-Real.ofInt k), Real.add_assoc (-Real.ofInt k),
          Real.add_neg_cancel, Real.add_zero]
    have hr : Real.ofInt (k + 1) + (-Real.ofInt k + -((1 : Real) / 2)) = (1 : Real) / 2 := by
      rw [Real.ofInt_add]
      change (Real.ofInt k + 1) + (-Real.ofInt k + -((1 : Real) / 2)) = (1 : Real) / 2
      rw [Real.add_comm (Real.ofInt k) 1, Real.add_assoc 1, ← Real.add_assoc (Real.ofInt k),
          Real.add_neg_cancel, Real.zero_add]
      have h12 : (1 : Real) = (1 : Real) / 2 + (1 : Real) / 2 := (Real.half_add_half 1).symm
      conv => lhs; arg 1; rw [h12]
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
    rw [hl, hr] at h1; exact h1
  have habs_div : Real.abs (x / p - Real.ofInt k) ≤ (1 : Real) / 2 := Real.abs_le_iff.mpr ⟨hlow, hhigh⟩
  have hm := Real.mul_le_mul_of_nonneg_left habs_div hp.1
  have hlhs : p * Real.abs (x / p - Real.ofInt k) = Real.abs (x - p * Real.ofInt k) := by
    conv => lhs; arg 1; rw [← Real.abs_of_nonneg hp.1]
    rw [← Real.abs_mul]
    congr 1
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.mul_add, Real.mul_neg, Real.div_def,
        Real.mul_comm x (Real.inv p), ← Real.mul_assoc, Real.mul_inv_cancel (fun h => hp.2 h.symm), Real.one_mul]
  have hrhs : p * ((1 : Real) / 2) = p / 2 := by rw [Real.div_def, Real.div_def, Real.one_mul]
  rwa [hlhs, hrhs] at hm

theorem cexp_int_two_rpi_I (k : Int) : cexp (C.ofReal (2 * rpi * Real.ofInt k) * C.I) = 1 := by
  have hnat : ∀ n : Nat, cexp (C.ofReal (2 * rpi * Real.ofNat n) * C.I) = 1 := fun n => by
    induction n with
    | zero =>
      change cexp (C.ofReal (2 * rpi * 0) * C.I) = 1
      rw [Real.mul_zero]; change cexp (0 * C.I) = 1; rw [C.zero_mul, cexp_zero]
    | succ n ih =>
      rw [Real.ofNat_add n 1, Real.mul_add]
      change cexp (C.ofReal (2 * rpi * Real.ofNat n + 2 * rpi * 1) * C.I) = 1
      rw [Real.mul_one]
      have hadd : C.ofReal (2 * rpi * Real.ofNat n + 2 * rpi) = C.ofReal (2 * rpi * Real.ofNat n) + C.ofReal (2 * rpi) :=
        C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
      rw [hadd, C.add_mul, cexp_add, ih, cexp_two_rpi_I, C.one_mul]
  match k with
  | Int.ofNat n => exact hnat n
  | Int.negSucc n =>
    have h1 : Real.ofInt (Int.negSucc n) = -Real.ofNat (n + 1) := by
      have : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      rw [this, Real.ofInt_neg]; rfl
    rw [h1, Real.mul_neg]
    have hneg : C.ofReal (-(2 * rpi * Real.ofNat (n + 1))) * C.I = -(C.ofReal (2 * rpi * Real.ofNat (n + 1)) * C.I) := C.ext
      (by change (-(2 * rpi * Real.ofNat (n + 1))) * 0 - 0 * 1 = -((2 * rpi * Real.ofNat (n + 1)) * 0 - 0 * 1)
          simp only [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.neg_zero])
      (by change (-(2 * rpi * Real.ofNat (n + 1))) * 1 + 0 * 0 = -((2 * rpi * Real.ofNat (n + 1)) * 1 + 0 * 0)
          simp only [Real.mul_zero, Real.add_zero, Real.mul_one])
    rw [hneg]
    have hm := cexp_mul_neg (C.ofReal (2 * rpi * Real.ofNat (n + 1)) * C.I)
    rwa [hnat (n + 1), C.one_mul] at hm

theorem rcos_decreasing_on_0_pi {a b : Real} (ha : (0 : Real) ≤ a) (hab : a ≤ b) (hb : b ≤ rpi) :
    rcos b ≤ rcos a := by
  have hsin_nn : ∀ t : Real, 0 ≤ t → t ≤ rpi → 0 ≤ rsin t := fun t ht0 htp => by
    match Real.le_total t piHalf with
    | Or.inl hle =>
      by_cases ht : t = 0
      · rw [ht, rsin_zero]; exact Real.le_refl 0
      · exact (rsin_pos_on_0_2 ⟨ht0, fun h => ht h.symm⟩ (Real.le_trans hle piHalf_le)).1
    | Or.inr hge =>
      -- rsin(t) = rsin(rpi - t), and 0 ≤ rpi - t ≤ piHalf ≤ 2
      have hsym : rsin t = rsin (rpi - t) := by
        have h1 : C.ofReal (rpi - t) * C.I = C.ofReal rpi * C.I + -(C.ofReal t * C.I) := C.ext
          (by change (rpi - t) * 0 - 0 * 1 = (rpi * 0 - 0 * 1) + -(t * 0 - 0 * 1)
              simp only [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.neg_zero, Real.add_zero])
          (by change (rpi - t) * 1 + 0 * 0 = (rpi * 1 + 0 * 0) + -(t * 1 + 0 * 0)
              simp only [Real.mul_zero, Real.add_zero, Real.mul_one]; rfl)
        have he := cexp_add (C.ofReal rpi * C.I) (-(C.ofReal t * C.I))
        rw [← h1, cexp_rpi_I, cexp_neg_I_mul] at he
        have him := congrArg C.im he
        change rsin (rpi - t) = (-1 : Real) * (-rsin t) + (-(0 : Real)) * rcos t at him
        rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.one_mul, Real.neg_zero, Real.zero_mul, Real.add_zero] at him
        exact him.symm
      rw [hsym]
      have hnn : (0 : Real) ≤ rpi - t := by have := Real.add_le_add_right htp (-t); rwa [Real.add_neg_cancel] at this
      have hle2 : rpi - t ≤ 2 := by
        have h1 : rpi - piHalf = piHalf := by
          unfold rpi; rw [← Real.one_add_one, Real.add_mul, Real.one_mul, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
        have h2 : rpi - t ≤ rpi - piHalf := Real.add_le_add (Real.le_refl rpi) (Real.neg_le_neg hge)
        rw [h1] at h2; exact Real.le_trans h2 piHalf_le
      by_cases h0 : rpi - t = 0
      · rw [h0, rsin_zero]; exact Real.le_refl 0
      · exact (rsin_pos_on_0_2 ⟨hnn, fun h => h0 h.symm⟩ hle2).1
  exact Real.nonincreasing_of_deriv_nonpos hab
    (fun t _ _ => (rcos_rsin_hasRealDerivAt t).1)
    (fun t ht1 ht2 => by
      have := Real.neg_le_neg (hsin_nn t (Real.le_trans ha ht1) (Real.le_trans ht2 hb))
      rwa [Real.neg_zero] at this)

theorem rcos_lt_one_on_0_pi {x : Real} (hx0 : (0 : Real) < x) (hxp : x ≤ rpi) : rcos x < 1 := by
  -- Pick m = min(x, 1/2), so 0 < m ≤ 1/2 < 3/2 < rpi; on (0, 1/2], rcos m ≤ 1 - m^2/2 + m^4/24 < 1!
  open Classical in
  let m : Real := if x ≤ (1 : Real) / 2 then x else (1 : Real) / 2
  have hm_pos : (0 : Real) < m := by
    change (0 : Real) < if x ≤ (1 : Real) / 2 then x else (1 : Real) / 2
    split
    · exact hx0
    · exact Real.div_pos Real.zero_lt_one Real.two_pos
  have hm_le_x : m ≤ x := by
    change (if x ≤ (1 : Real) / 2 then x else (1 : Real) / 2) ≤ x; split
    · exact Real.le_refl x
    · rename_i h; exact (Real.lt_of_not_le h).1
  have hm_le_half : m ≤ (1 : Real) / 2 := by
    change (if x ≤ (1 : Real) / 2 then x else (1 : Real) / 2) ≤ (1 : Real) / 2; split
    · rename_i h; exact h
    · exact Real.le_refl _
  have hdec := rcos_decreasing_on_0_pi hm_pos.1 hm_le_x hxp
  have ht4 := rcos_le_t4 hm_pos.1
  -- Show m^4 / 24 < m^2 / 2 (since m^2 ≤ 1/4 < 12)
  have hm_sq_le1 : m * m ≤ 1 := by
    have hm1 : m ≤ 1 := Real.le_trans hm_le_half (by
      have h := Real.add_le_add_right (Real.div_pos Real.zero_lt_one Real.two_pos).1 ((1 : Real) / 2)
      rwa [Real.zero_add, Real.half_add_half] at h)
    have h1 := Real.mul_le_mul_of_nonneg_right hm1 hm_pos.1
    have h2 := Real.mul_le_mul_of_nonneg_left hm1 Real.zero_lt_one.1
    rw [Real.one_mul] at h1 h2; rw [Real.one_mul] at h2; exact Real.le_trans h1 h2
  have hm2_pos : (0 : Real) < m * m := Real.mul_pos hm_pos hm_pos
  have h24pos : (0 : Real) < 24 := Real.ofNat_lt_ofNat (show 0 < 24 by omega)
  have h124_lt_12 : Real.inv 24 < Real.inv 2 := by
    have h2_24 : (2 : Real) < 24 := Real.ofNat_lt_ofNat (show 2 < 24 by omega)
    have h1 := Real.mul_le_mul_of_nonneg_right h2_24.1 (Real.mul_nonneg (Real.inv_pos Real.two_pos).1 (Real.inv_pos h24pos).1)
    have hl : (2 : Real) * (Real.inv 2 * Real.inv 24) = Real.inv 24 := by
      rw [← Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.one_mul]
    have hr : (24 : Real) * (Real.inv 2 * Real.inv 24) = Real.inv 2 := by
      rw [Real.mul_comm (Real.inv 2), ← Real.mul_assoc, Real.mul_inv_cancel (fun h => h24pos.2 h.symm), Real.one_mul]
    rw [hl, hr] at h1
    refine ⟨h1, fun heq => h2_24.2 ?_⟩
    have h2 := congrArg (fun u => 2 * (24 * u)) heq
    rw [Real.mul_inv_cancel (fun h => h24pos.2 h.symm), Real.mul_one,
        Real.mul_comm 24 (Real.inv 2), ← Real.mul_assoc 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
        Real.one_mul] at h2
    exact h2
  have hm4_lt : m ^ 4 / 24 < m ^ 2 / 2 := by
    have hm4_eq : m ^ 4 = (m * m) * (m * m) := by
      change 1 * m * m * m * m = _; rw [Real.one_mul, Real.mul_assoc (m * m)]
    have hm2_eq : m ^ 2 = m * m := by change 1 * m * m = _; rw [Real.one_mul]
    rw [hm4_eq, hm2_eq, Real.div_def, Real.div_def]
    have s1 : (m * m) * (m * m) * Real.inv 24 ≤ (m * m) * Real.inv 24 := by
      have := Real.mul_le_mul_of_nonneg_left hm_sq_le1 hm2_pos.1
      rw [Real.mul_one] at this
      exact Real.mul_le_mul_of_nonneg_right this (Real.inv_pos h24pos).1
    have s2 : (m * m) * Real.inv 24 < (m * m) * Real.inv 2 := by
      have hle := Real.mul_le_mul_of_nonneg_left h124_lt_12.1 hm2_pos.1
      refine ⟨hle, fun heq => h124_lt_12.2 ?_⟩
      have h1 := congrArg (Real.inv (m * m) * ·) heq
      rw [← Real.mul_assoc (Real.inv (m * m)) (m * m), ← Real.mul_assoc (Real.inv (m * m)) (m * m),
          Real.mul_comm (Real.inv (m * m)) (m * m),
          Real.mul_inv_cancel (fun h => hm2_pos.2 h.symm), Real.one_mul, Real.one_mul] at h1
      exact h1
    exact Real.lt_of_le_of_lt s1 s2
  have hlt1 : 1 - m ^ 2 / 2 + m ^ 4 / 24 < 1 := by
    have h1 := Real.add_lt_add_right hm4_lt (1 - m ^ 2 / 2)
    have h2 : m ^ 2 / 2 + (1 - m ^ 2 / 2) = 1 := by
      rw [Real.sub_eq_add_neg, Real.add_comm 1, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    rw [h2, Real.add_comm (m ^ 4 / 24)] at h1; exact h1
  exact Real.lt_of_le_of_lt (Real.le_trans hdec ht4) hlt1

theorem cexp_eq_one_iff (z : C) : cexp z = 1 ↔ ∃ k : Int, z = ⟨0, 2 * rpi * Real.ofInt k⟩ := by
  have hz_split : z = C.ofReal z.re + C.ofReal z.im * C.I := C.ext
    (by change z.re = z.re + (z.im * 0 - 0 * 1); simp only [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero])
    (by change z.im = 0 + (z.im * 1 + 0 * 0); simp only [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add])
  constructor
  · intro h
    -- First show z.re = 0 from |cexp z| = rexp z.re = 1
    have habs : C.abs (cexp z) = rexp z.re := by
      conv => lhs; rw [hz_split]
      rw [cexp_add, cexp_ofReal, C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg (rexp_pos z.re).1]
      have h1 : C.abs (cexp (C.ofReal z.im * C.I)) = 1 := by
        unfold C.abs C.normSq; rw [cexp_I_mul, rcos_sq_add_rsin_sq]
        have h11 : (1 : Real) * 1 = 1 := Real.one_mul 1
        conv => lhs; rw [← h11]
        exact Real.sqrt_sq_self Real.zero_lt_one.1
      rw [h1, Real.mul_one]
    have hrexp1 : rexp z.re = 1 := by
      rw [← habs, h]; change C.abs (C.ofReal 1) = 1
      rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
    have hzre : z.re = 0 := by
      have h1 := rexp_ge_one_add_all z.re
      rw [hrexp1] at h1
      have hle0 : z.re ≤ 0 := by
        have := Real.add_le_add_right h1 (-1)
        rwa [Real.add_comm 1 z.re, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
      have h2 := rexp_ge_one_add_all (-z.re)
      have hrexp_neg : rexp (-z.re) = 1 := by
        have := rexp_add z.re (-z.re); rw [Real.add_neg_cancel, rexp_zero, hrexp1, Real.one_mul] at this; exact this.symm
      rw [hrexp_neg] at h2
      have hge0 : 0 ≤ z.re := by
        have h3 := Real.add_le_add_right h2 (-1)
        rw [Real.add_comm 1 (-z.re), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h3
        have h4 := Real.neg_le_neg h3; rwa [Real.neg_neg, Real.neg_zero] at h4
      exact Real.le_antisymm hle0 hge0
    -- Next find nearest k : Int to z.im / (2*rpi)
    have h2pi_pos : (0 : Real) < 2 * rpi := Real.mul_pos Real.two_pos (Real.lt_trans (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) rpi_gt_three)
    obtain ⟨k, hk⟩ := Real.exists_int_nearest z.im h2pi_pos
    have hhalf_eq : 2 * rpi / 2 = rpi := by
      rw [Real.div_def, Real.mul_comm 2 rpi, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
    rw [hhalf_eq] at hk
    let r : Real := z.im - 2 * rpi * Real.ofInt k
    have hcexp_r : cexp (C.ofReal r * C.I) = 1 := by
      have hdecomp : C.ofReal z.im * C.I = C.ofReal r * C.I + C.ofReal (2 * rpi * Real.ofInt k) * C.I := by
        have hadd : C.ofReal (r + 2 * rpi * Real.ofInt k) = C.ofReal r + C.ofReal (2 * rpi * Real.ofInt k) :=
          C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
        rw [← C.add_mul, ← hadd]; congr 2
        dsimp only [r]; rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(2 * rpi * Real.ofInt k)), Real.add_neg_cancel, Real.add_zero]
      have hz_i : cexp (C.ofReal z.im * C.I) = 1 := by
        rw [hz_split, hzre] at h
        change cexp (0 + C.ofReal z.im * C.I) = 1 at h
        rwa [C.zero_add] at h
      rw [hdecomp, cexp_add, cexp_int_two_rpi_I k, C.mul_one] at hz_i
      exact hz_i
    have hrcos_r : rcos r = 1 := congrArg C.re hcexp_r
    have hr0 : r = 0 := Classical.byContradiction fun hne => by
      have habs_pos : (0 : Real) < Real.abs r := ⟨Real.abs_nonneg r, fun h0 => hne (Real.abs_eq_zero h0.symm)⟩
      have hrcos_abs : rcos (Real.abs r) = 1 := by
        match Real.le_total 0 r with
        | Or.inl hnn => rwa [Real.abs_of_nonneg hnn]
        | Or.inr hnp =>
          have hnn : (0 : Real) ≤ -r := by have := Real.neg_le_neg hnp; rwa [Real.neg_zero] at this
          rw [← Real.abs_neg, Real.abs_of_nonneg hnn, rcos_neg]; exact hrcos_r
      have hlt := rcos_lt_one_on_0_pi habs_pos hk
      exact hlt.2 hrcos_abs
    refine ⟨k, C.ext hzre ?_⟩
    have h1 := congrArg (· + 2 * rpi * Real.ofInt k) hr0
    dsimp only [r] at h1
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(2 * rpi * Real.ofInt k)), Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h1
    exact h1
  · rintro ⟨k, hk⟩
    rw [hk]
    have h1 : (⟨0, 2 * rpi * Real.ofInt k⟩ : C) = C.ofReal (2 * rpi * Real.ofInt k) * C.I := C.ext
      (by change (0 : Real) = (2 * rpi * Real.ofInt k) * 0 - 0 * 1; simp only [Real.mul_zero, Real.zero_mul, Real.sub_self])
      (by change 2 * rpi * Real.ofInt k = (2 * rpi * Real.ofInt k) * 1 + 0 * 0; simp only [Real.mul_one, Real.zero_mul, Real.add_zero])
    rw [h1]; exact cexp_int_two_rpi_I k

theorem one_sub_cexp_lower_bound (u : C)
    (hdist : ∀ k : Int, (1 : Real) ≤ C.abs (u - ⟨0, 2 * rpi * Real.ofInt k⟩)) :
    (1 : Real) / 5 ≤ C.abs (1 - cexp u) := by
  have h5pos : (0 : Real) < 5 := Real.ofNat_lt_ofNat (show 0 < 5 by omega)
  have h15_nn : (0 : Real) ≤ (1 : Real) / 5 := (Real.div_pos Real.zero_lt_one h5pos).1
  have hu_split : u = C.ofReal u.re + C.ofReal u.im * C.I := C.ext
    (by change u.re = u.re + (u.im * 0 - 0 * 1); simp only [Real.mul_zero, Real.zero_mul, Real.sub_self, Real.add_zero])
    (by change u.im = 0 + (u.im * 1 + 0 * 0); simp only [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add])
  have hcexp_u : cexp u = ⟨rexp u.re * rcos u.im, rexp u.re * rsin u.im⟩ := by
    conv => lhs; rw [hu_split]
    rw [cexp_add, cexp_ofReal, cexp_I_mul]
    apply C.ext
    · change rexp u.re * rcos u.im - 0 * rsin u.im = _; rw [Real.zero_mul, Real.sub_zero]
    · change rexp u.re * rsin u.im + 0 * rcos u.im = _; rw [Real.zero_mul, Real.add_zero]
  match Real.le_total ((1 : Real) / 2) (Real.abs u.re) with
  | Or.inl hre_big =>
    have habs_exp : C.abs (cexp u) = rexp u.re := by
      rw [hcexp_u]; unfold C.abs C.normSq; dsimp only
      have h1 : (rexp u.re * rcos u.im) * (rexp u.re * rcos u.im) + (rexp u.re * rsin u.im) * (rexp u.re * rsin u.im) =
          rexp u.re * rexp u.re := by
        have hp : ∀ a b : Real, (a * b) * (a * b) = (a * a) * (b * b) := fun a b => by
          rw [Real.mul_assoc, ← Real.mul_assoc b, Real.mul_comm b a, Real.mul_assoc a, ← Real.mul_assoc]
        rw [hp, hp, ← Real.mul_add, rcos_sq_add_rsin_sq, Real.mul_one]
      rw [h1, Real.sqrt_sq_self (rexp_pos u.re).1]
    have htri : Real.abs (1 - rexp u.re) ≤ C.abs (1 - cexp u) := by
      have h1 : C.abs (1 : C) ≤ C.abs (1 - cexp u) + C.abs (cexp u) := by
        have heq : (1 : C) = (1 - cexp u) + cexp u := by
          rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-cexp u), C.add_neg_cancel, C.add_zero]
        conv => lhs; rw [heq]
        exact C.abs_add_le _ _
      have h2 : C.abs (cexp u) ≤ C.abs (1 - cexp u) + C.abs (1 : C) := by
        have heq : cexp u = (cexp u - 1) + 1 := by
          rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-1 : C), C.add_neg_cancel, C.add_zero]
        have h' : C.abs (cexp u) ≤ C.abs (cexp u - 1) + C.abs (1 : C) := by
          conv => lhs; rw [heq]
          exact C.abs_add_le _ _
        rwa [C.abs_sub_comm] at h'
      have h1C : C.abs (1 : C) = 1 := by
        change C.abs (C.ofReal 1) = 1; rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
      rw [h1C, habs_exp] at h1 h2
      rw [Real.abs_le_iff]; constructor
      · have s := Real.add_le_add_right h2 (-rexp u.re + -C.abs (1 - cexp u))
        have hl : rexp u.re + (-rexp u.re + -C.abs (1 - cexp u)) = -C.abs (1 - cexp u) := by
          rw [← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
        have hr : (C.abs (1 - cexp u) + 1) + (-rexp u.re + -C.abs (1 - cexp u)) = 1 - rexp u.re := by
          rw [Real.add_comm (C.abs (1 - cexp u)) 1, Real.add_assoc 1, ← Real.add_assoc (C.abs (1 - cexp u)),
              Real.add_comm (C.abs (1 - cexp u)) (-rexp u.re), Real.add_assoc (-rexp u.re),
              Real.add_neg_cancel, Real.add_zero]; rfl
        rw [hl, hr] at s; exact s
      · have s := Real.add_le_add_right h1 (-rexp u.re)
        rwa [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at s
    -- Show 1/5 ≤ |1 - rexp u.re| when |u.re| ≥ 1/2
    have hbound : (1 : Real) / 5 ≤ Real.abs (1 - rexp u.re) := by
      match Real.le_total 0 u.re with
      | Or.inl hnn =>
        rw [Real.abs_of_nonneg hnn] at hre_big
        have hge : 1 + (1 : Real) / 2 ≤ rexp u.re :=
          Real.le_trans (Real.add_le_add (Real.le_refl 1) hre_big) (rexp_ge_one_add hnn)
        have hsub : (1 : Real) / 2 ≤ rexp u.re - 1 := by
          have := Real.add_le_add_right hge (-1)
          rwa [Real.add_comm 1 ((1 : Real) / 2), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
        have h15_le_12 : (1 : Real) / 5 ≤ (1 : Real) / 2 := by
          have h25 : (2 : Real) ≤ 5 := Real.ofNat_le_ofNat (show 2 ≤ 5 by omega)
          have h := Real.mul_le_mul_of_nonneg_right h25 (Real.mul_nonneg (Real.inv_pos Real.two_pos).1 (Real.inv_pos h5pos).1)
          rw [← Real.mul_assoc 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.one_mul,
              Real.mul_comm (Real.inv 2), ← Real.mul_assoc 5, Real.mul_inv_cancel (fun h => h5pos.2 h.symm), Real.one_mul] at h
          rw [Real.div_def, Real.div_def, Real.one_mul, Real.one_mul]; exact h
        rw [Real.abs_sub_comm, Real.abs_of_nonneg (Real.le_trans (Real.div_pos Real.zero_lt_one Real.two_pos).1 hsub)]
        exact Real.le_trans h15_le_12 hsub
      | Or.inr hnp =>
        have hnn : (0 : Real) ≤ -u.re := by have := Real.neg_le_neg hnp; rwa [Real.neg_zero] at this
        rw [← Real.abs_neg, Real.abs_of_nonneg hnn] at hre_big
        have hge : 1 + (1 : Real) / 2 ≤ rexp (-u.re) :=
          Real.le_trans (Real.add_le_add (Real.le_refl 1) hre_big) (rexp_ge_one_add hnn)
        -- rexp u.re = 1 / rexp(-u.re) ≤ 2/3, so 1 - rexp u.re ≥ 1/3 ≥ 1/5
        have h32 : 1 + (1 : Real) / 2 = (3 : Real) / 2 := by
          have h3 : (3 : Real) = 2 + 1 := Real.ofNat_add 2 1
          rw [h3, Real.div_def (2 + 1), Real.add_mul, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.div_def]
        rw [h32] at hge
        have hmul := Real.mul_le_mul_of_nonneg_left hge (rexp_pos u.re).1
        rw [← rexp_add, Real.add_neg_cancel, rexp_zero] at hmul
        have h3pos : (0 : Real) < 3 := Real.ofNat_lt_ofNat (show 0 < 3 by omega)
        have h23 : rexp u.re ≤ (2 : Real) / 3 := by
          have h1 := Real.mul_le_mul_of_nonneg_right hmul (Real.div_pos Real.two_pos h3pos).1
          have hc : rexp u.re * ((3 : Real) / 2) * ((2 : Real) / 3) = rexp u.re := by
            rw [Real.mul_assoc, Real.div_def, Real.div_def, Real.mul_assoc 3, ← Real.mul_assoc (Real.inv 2),
                Real.mul_comm (Real.inv 2) 2, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.one_mul,
                Real.mul_inv_cancel (fun h => h3pos.2 h.symm), Real.mul_one]
          rwa [hc, Real.one_mul] at h1
        have h13 : (1 : Real) / 3 ≤ 1 - rexp u.re := by
          have h1 := Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg h23)
          have h123 : (1 : Real) + -((2 : Real) / 3) = (1 : Real) / 3 := by
            have h3 : (3 : Real) = 1 + 2 := Real.ofNat_add 1 2
            have h1eq : (1 : Real) = (1 : Real) / 3 + (2 : Real) / 3 := by
              rw [Real.div_def, Real.div_def, ← Real.add_mul, ← h3, Real.mul_inv_cancel (fun h => h3pos.2 h.symm)]
            conv => lhs; arg 1; rw [h1eq]
            rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          rwa [h123] at h1
        have h15_le_13 : (1 : Real) / 5 ≤ (1 : Real) / 3 := by
          have h35 : (3 : Real) ≤ 5 := Real.ofNat_le_ofNat (show 3 ≤ 5 by omega)
          have h := Real.mul_le_mul_of_nonneg_right h35 (Real.mul_nonneg (Real.inv_pos h3pos).1 (Real.inv_pos h5pos).1)
          rw [← Real.mul_assoc 3, Real.mul_inv_cancel (fun h => h3pos.2 h.symm), Real.one_mul,
              Real.mul_comm (Real.inv 3), ← Real.mul_assoc 5, Real.mul_inv_cancel (fun h => h5pos.2 h.symm), Real.one_mul] at h
          rw [Real.div_def, Real.div_def, Real.one_mul, Real.one_mul]; exact h
        rw [Real.abs_of_nonneg (Real.le_trans (Real.div_pos Real.zero_lt_one h3pos).1 h13)]
        exact Real.le_trans h15_le_13 h13
    exact Real.le_trans hbound htri
  | Or.inr hre_small =>
    -- |u.re| ≤ 1/2 => rexp u.re ≥ 1/2, and shifting u.im by 2*rpi*k into [-rpi, rpi] gives |r| ≥ 1/2
    -- so rcos u.im = rcos |r| ≤ rcos (1/2) ≤ 9/10, hence normSq(1 - cexp u) ≥ 2*(1/2)*(1/10) = 1/10 ≥ 1/25!
    have hrexp_ge : (1 : Real) / 2 ≤ rexp u.re := by
      have hlow : -((1 : Real) / 2) ≤ u.re := (Real.abs_le_iff.mp hre_small).1
      have h1 := rexp_ge_one_add_all u.re
      have h2 : (1 : Real) / 2 = 1 + -((1 : Real) / 2) := by
        have h12 : (1 : Real) = (1 : Real) / 2 + (1 : Real) / 2 := (Real.half_add_half 1).symm
        conv => rhs; arg 1; rw [h12]
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
      rw [h2]; exact Real.le_trans (Real.add_le_add (Real.le_refl 1) hlow) h1
    have h2pi_pos : (0 : Real) < 2 * rpi := Real.mul_pos Real.two_pos (Real.lt_trans (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) rpi_gt_three)
    obtain ⟨k, hk⟩ := Real.exists_int_nearest u.im h2pi_pos
    have hhalf_eq : 2 * rpi / 2 = rpi := by
      rw [Real.div_def, Real.mul_comm 2 rpi, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
    rw [hhalf_eq] at hk
    let r : Real := u.im - 2 * rpi * Real.ofInt k
    have hr_ge : (1 : Real) / 2 ≤ Real.abs r := by
      have hd := hdist k
      have hsq1 : (1 : Real) ≤ C.normSq (u - ⟨0, 2 * rpi * Real.ofInt k⟩) := by
        have h1 := Real.mul_le_mul_of_nonneg_right hd Real.zero_lt_one.1
        have h2 := Real.mul_le_mul_of_nonneg_left hd (C.abs_nonneg (u - ⟨0, 2 * rpi * Real.ofInt k⟩))
        rw [Real.one_mul, Real.mul_one] at h1; rw [Real.mul_one, C.abs_sq] at h2; exact Real.le_trans h1 h2
      have hns : C.normSq (u - ⟨0, 2 * rpi * Real.ofInt k⟩) = u.re * u.re + r * r := by
        unfold C.normSq; rw [C.re_sub, C.im_sub]; dsimp only [r]; rw [Real.sub_zero]
      rw [hns] at hsq1
      have hre_sq : u.re * u.re ≤ (1 : Real) / 4 := by
        have habs_sq : u.re * u.re = Real.abs u.re * Real.abs u.re := by
          rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg u.re)]
        rw [habs_sq]
        have h1 := Real.mul_le_mul_of_nonneg_right hre_small (Real.abs_nonneg u.re)
        have h2 := Real.mul_le_mul_of_nonneg_left hre_small (Real.div_pos Real.zero_lt_one Real.two_pos).1
        have h14 : ((1 : Real) / 2) * ((1 : Real) / 2) = (1 : Real) / 4 := by
          rw [Real.div_def, Real.div_def, Real.one_mul, Real.one_mul]
          have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
          have h4eq : (4 : Real) = 2 * 2 := Real.ofNat_mul 2 2
          have h1' : (4 : Real) * (Real.inv 2 * Real.inv 2) = 1 := by
            rw [h4eq, Real.mul_assoc 2 2, ← Real.mul_assoc 2 (Real.inv 2), Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
                Real.one_mul, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
          calc Real.inv 2 * Real.inv 2 = 1 * (Real.inv 2 * Real.inv 2) := (Real.one_mul _).symm
            _ = (Real.inv 4 * 4) * (Real.inv 2 * Real.inv 2) := by rw [Real.mul_comm (Real.inv 4), Real.mul_inv_cancel (fun h => h4pos.2 h.symm)]
            _ = Real.inv 4 * (4 * (Real.inv 2 * Real.inv 2)) := Real.mul_assoc _ _ _
            _ = Real.inv 4 * 1 := by rw [h1']
            _ = Real.inv 4 := Real.mul_one _
        rw [h14] at h2; exact Real.le_trans h1 h2
      have hr_sq : (1 : Real) / 4 ≤ r * r := by
        have h1 := Real.le_trans hsq1 (Real.add_le_add_right hre_sq (r * r))
        have h2 := Real.add_le_add_right h1 (-((1 : Real) / 4))
        rw [Real.add_comm ((1 : Real) / 4), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
        have h14_le : (1 : Real) / 4 ≤ 1 + -((1 : Real) / 4) := by
          have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
          change Real.ofQ 1 / Real.ofQ 4 ≤ Real.ofQ 1 + -(Real.ofQ 1 / Real.ofQ 4)
          rw [← Real.ofQ_div_eq hq4, ← Real.ofQ_neg, ← Real.ofQ_add]
          apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.add QRaw.neg QRaw.mul QRaw.inv; simp
        exact Real.le_trans h14_le h2
      have h4pos' : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
      have hsqrt := Real.sqrt_le_sqrt (Real.div_pos Real.zero_lt_one h4pos').1 hr_sq
      have h14_sq : (1 : Real) / 4 = ((1 : Real) / 2) * ((1 : Real) / 2) := by
        rw [Real.div_def, Real.div_def, Real.one_mul, Real.one_mul]
        have h4eq : (4 : Real) = 2 * 2 := Real.ofNat_mul 2 2
        have h1' : (4 : Real) * (Real.inv 2 * Real.inv 2) = 1 := by
          rw [h4eq, Real.mul_assoc 2 2, ← Real.mul_assoc 2 (Real.inv 2), Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
              Real.one_mul, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
        symm
        calc Real.inv 2 * Real.inv 2 = 1 * (Real.inv 2 * Real.inv 2) := (Real.one_mul _).symm
          _ = (Real.inv 4 * 4) * (Real.inv 2 * Real.inv 2) := by rw [Real.mul_comm (Real.inv 4), Real.mul_inv_cancel (fun h => h4pos'.2 h.symm)]
          _ = Real.inv 4 * (4 * (Real.inv 2 * Real.inv 2)) := Real.mul_assoc _ _ _
          _ = Real.inv 4 * 1 := by rw [h1']
          _ = Real.inv 4 := Real.mul_one _
      have hr_abs_sq : r * r = Real.abs r * Real.abs r := by
        rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg r)]
      rw [h14_sq, hr_abs_sq, Real.sqrt_sq_self (Real.div_pos Real.zero_lt_one Real.two_pos).1, Real.sqrt_sq_self (Real.abs_nonneg r)] at hsqrt
      exact hsqrt
    have hcos_eq : rcos u.im = rcos (Real.abs r) := by
      have hshift : rcos u.im = rcos r := by
        have h1 : C.ofReal u.im * C.I = C.ofReal r * C.I + C.ofReal (2 * rpi * Real.ofInt k) * C.I := by
          have hadd : C.ofReal (r + 2 * rpi * Real.ofInt k) = C.ofReal r + C.ofReal (2 * rpi * Real.ofInt k) :=
            C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
          rw [← C.add_mul, ← hadd]; congr 2
          dsimp only [r]; rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-(2 * rpi * Real.ofInt k)), Real.add_neg_cancel, Real.add_zero]
        have he := cexp_add (C.ofReal r * C.I) (C.ofReal (2 * rpi * Real.ofInt k) * C.I)
        rw [← h1, cexp_int_two_rpi_I k, C.mul_one] at he
        exact congrArg C.re he
      rw [hshift]
      match Real.le_total 0 r with
      | Or.inl hnn => rw [Real.abs_of_nonneg hnn]
      | Or.inr hnp =>
        have hnn : (0 : Real) ≤ -r := by have := Real.neg_le_neg hnp; rwa [Real.neg_zero] at this
        rw [← Real.abs_neg, Real.abs_of_nonneg hnn, rcos_neg]
    have hcos_le : rcos u.im ≤ (9 : Real) / 10 := by
      rw [hcos_eq]
      exact Real.le_trans (rcos_decreasing_on_0_pi (Real.div_pos Real.zero_lt_one Real.two_pos).1 hr_ge hk) rcos_half_le
    -- normSq(1 - cexp u) = (1 - rexp u.re)^2 + 2 * rexp u.re * (1 - rcos u.im) ≥ 2 * (1/2) * (1/10) = 1/10 ≥ 1/25
    have hns_eq : C.normSq (1 - cexp u) = (1 - rexp u.re) * (1 - rexp u.re) + 2 * rexp u.re * (1 - rcos u.im) := by
      rw [hcexp_u]; unfold C.normSq; rw [C.re_sub, C.im_sub]
      change (1 - rexp u.re * rcos u.im) * (1 - rexp u.re * rcos u.im) + (0 - rexp u.re * rsin u.im) * (0 - rexp u.re * rsin u.im) = _
      have h0s : (0 : Real) - rexp u.re * rsin u.im = -(rexp u.re * rsin u.im) := by rw [Real.sub_eq_add_neg, Real.zero_add]
      rw [h0s, Real.neg_mul, Real.mul_neg, Real.neg_neg]
      have hsq : ∀ a b : Real, (a - b) * (a - b) = a * a + -(2 * a * b) + b * b := fun a b => by
        rw [Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.mul_add, Real.neg_mul, Real.mul_neg,
            Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.mul_comm b a, ← Real.one_add_one,
            Real.add_mul 1 1 a, Real.one_mul, Real.add_mul a a b, Real.neg_add,
            Real.add_assoc (a * a), ← Real.add_assoc (-(a * b)), Real.add_comm (-(a * b) + -(a * b)),
            Real.add_assoc (a * a), Real.add_comm (b * b), ← Real.add_assoc (a * a)]
      rw [hsq 1 (rexp u.re * rcos u.im), hsq 1 (rexp u.re)]
      have hp : ∀ a b : Real, (a * b) * (a * b) = (a * a) * (b * b) := fun a b => by
        rw [Real.mul_assoc, ← Real.mul_assoc b, Real.mul_comm b a, Real.mul_assoc a, ← Real.mul_assoc]
      rw [Real.add_assoc (1 * 1 + -(2 * 1 * (rexp u.re * rcos u.im))), hp, hp, ← Real.mul_add,
          rcos_sq_add_rsin_sq, Real.mul_one, Real.mul_one, Real.mul_one]
      -- LHS: 1 + -(2 * (rexp * rcos)) + rexp^2; RHS: 1 + -(2 * rexp) + rexp^2 + 2 * rexp * (1 - rcos)
      rw [Real.sub_eq_add_neg 1 (rcos u.im), Real.mul_add (2 * rexp u.re), Real.mul_one, Real.mul_neg,
          ← Real.mul_assoc 2 (rexp u.re) (rcos u.im)]
      have hcancel : (1 + -(2 * rexp u.re) + rexp u.re * rexp u.re) + (2 * rexp u.re + -(2 * rexp u.re * rcos u.im)) =
          1 + -(2 * rexp u.re * rcos u.im) + rexp u.re * rexp u.re := by
        rw [Real.add_assoc (1 + -(2 * rexp u.re)), Real.add_comm (rexp u.re * rexp u.re),
            ← Real.add_assoc (1 + -(2 * rexp u.re)), Real.add_assoc 1, ← Real.add_assoc (-(2 * rexp u.re)),
            Real.add_comm (-(2 * rexp u.re)) (2 * rexp u.re),
            Real.add_neg_cancel, Real.zero_add]
      exact hcancel.symm
    have h1_sub_cos : (1 : Real) / 10 ≤ 1 - rcos u.im := by
      have h1 := Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg hcos_le)
      have h10 : (1 : Real) + -((9 : Real) / 10) = (1 : Real) / 10 := by
        have hq10 : (10 : Q) ≠ 0 := Q.ofNat_ne_zero 10 (by omega)
        change Real.ofQ 1 + -(Real.ofQ 9 / Real.ofQ 10) = Real.ofQ 1 / Real.ofQ 10
        rw [← Real.ofQ_div_eq hq10, ← Real.ofQ_div_eq hq10, ← Real.ofQ_neg, ← Real.ofQ_add]
        exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg QRaw.mul QRaw.inv; simp))
      rwa [h10] at h1
    have h2rexp : (1 : Real) ≤ 2 * rexp u.re := by
      have hm := Real.mul_le_mul_of_nonneg_left hrexp_ge Real.two_pos.1
      have h21 : (2 : Real) * ((1 : Real) / 2) = 1 := by
        rw [Real.div_def, Real.one_mul, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
      rwa [h21] at hm
    have hns_ge : ((1 : Real) / 5) * ((1 : Real) / 5) ≤ C.normSq (1 - cexp u) := by
      rw [hns_eq]
      have hterm : (1 : Real) / 10 ≤ 2 * rexp u.re * (1 - rcos u.im) := by
        have s1 := Real.mul_le_mul_of_nonneg_left h1_sub_cos (Real.mul_nonneg Real.two_pos.1 (rexp_pos u.re).1)
        have s2 := Real.mul_le_mul_of_nonneg_right h2rexp (Real.div_pos Real.zero_lt_one (Real.ofNat_lt_ofNat (show 0 < 10 by omega))).1
        rw [Real.one_mul] at s2; exact Real.le_trans s2 s1
      have h125_le_110 : ((1 : Real) / 5) * ((1 : Real) / 5) ≤ (1 : Real) / 10 := by
        have hq5 : (5 : Q) ≠ 0 := Q.ofNat_ne_zero 5 (by omega)
        have hq10 : (10 : Q) ≠ 0 := Q.ofNat_ne_zero 10 (by omega)
        change (Real.ofQ 1 / Real.ofQ 5) * (Real.ofQ 1 / Real.ofQ 5) ≤ Real.ofQ 1 / Real.ofQ 10
        rw [← Real.ofQ_div_eq hq5, ← Real.ofQ_div_eq hq10, ← Real.ofQ_mul]
        apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      have hge := Real.le_trans (Real.le_trans h125_le_110 hterm)
        (by have := Real.add_le_add_right (Real.sq_nonneg (1 - rexp u.re)) (2 * rexp u.re * (1 - rcos u.im)); rwa [Real.zero_add] at this)
      exact hge
    have hsqrt := Real.sqrt_le_sqrt (Real.sq_nonneg ((1 : Real) / 5)) hns_ge
    rwa [Real.sqrt_sq_self h15_nn] at hsqrt

/-! ### Section 4F: Bounded Index Definition & L2-Gronwall Growth Bound -/

def BoundedIndex1 (F : Entire) (N : Nat) : Prop :=
  ∀ z : C, ∀ k : Nat, ∃ j : Nat, j ≤ N ∧
    C.abs (F.deriv k z) / Real.ofNat (factNat k) ≤ C.abs (F.deriv j z) / Real.ofNat (factNat j)

theorem HasDerivAtC.re_hasRealDerivAt {f : C → C} {df : C} {t : Real}
    (hf : HasDerivAtC f df (C.ofReal t)) :
    HasRealDerivAt (fun s => (f (C.ofReal s)).re) df.re t := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hcr : C.abs (C.ofReal r) ≤ δ := by rw [C.abs_ofReal]; exact hr
  have hadd : C.ofReal t + C.ofReal r = C.ofReal (t + r) :=
    C.ext rfl (by change (0 : Real) + 0 = 0; rw [Real.add_zero])
  have hmul : df * C.ofReal r = ⟨df.re * r, df.im * r⟩ :=
    C.ext (by change df.re * r - df.im * 0 = df.re * r; rw [Real.mul_zero, Real.sub_zero])
          (by change df.re * 0 + df.im * r = df.im * r; rw [Real.mul_zero, Real.zero_add])
  have h1 := h (C.ofReal r) hcr
  rw [hadd, hmul, C.abs_ofReal] at h1
  have hre_le : Real.abs ((f (C.ofReal (t + r)) - f (C.ofReal t) - ⟨df.re * r, df.im * r⟩).re) ≤
      C.abs (f (C.ofReal (t + r)) - f (C.ofReal t) - ⟨df.re * r, df.im * r⟩) := C.abs_re_le _
  rw [C.re_sub, C.re_sub] at hre_le
  exact Real.le_trans hre_le h1

theorem HasDerivAtC.im_hasRealDerivAt {f : C → C} {df : C} {t : Real}
    (hf : HasDerivAtC f df (C.ofReal t)) :
    HasRealDerivAt (fun s => (f (C.ofReal s)).im) df.im t := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hcr : C.abs (C.ofReal r) ≤ δ := by rw [C.abs_ofReal]; exact hr
  have hadd : C.ofReal t + C.ofReal r = C.ofReal (t + r) :=
    C.ext rfl (by change (0 : Real) + 0 = 0; rw [Real.add_zero])
  have hmul : df * C.ofReal r = ⟨df.re * r, df.im * r⟩ :=
    C.ext (by change df.re * r - df.im * 0 = df.re * r; rw [Real.mul_zero, Real.sub_zero])
          (by change df.re * 0 + df.im * r = df.im * r; rw [Real.mul_zero, Real.zero_add])
  have h1 := h (C.ofReal r) hcr
  rw [hadd, hmul, C.abs_ofReal] at h1
  have him_le : Real.abs ((f (C.ofReal (t + r)) - f (C.ofReal t) - ⟨df.re * r, df.im * r⟩).im) ≤
      C.abs (f (C.ofReal (t + r)) - f (C.ofReal t) - ⟨df.re * r, df.im * r⟩) := C.abs_im_le _
  rw [C.im_sub, C.im_sub] at him_le
  exact Real.le_trans him_le h1

theorem HasRealDerivAt.mul_const {f : Real → Real} {df x : Real} (c : Real)
    (hf : HasRealDerivAt f df x) :
    HasRealDerivAt (fun t => f t * c) (df * c) x := by
  have hc : HasRealDerivAt (fun _ => c) 0 x := fun ε hε =>
    ⟨1, Real.zero_lt_one, fun h _ => by
      rw [Real.zero_mul, Real.sub_self, Real.sub_zero, Real.abs_zero]
      exact Real.mul_nonneg hε.1 (Real.abs_nonneg h)⟩
  have h := HasRealDerivAt.mul hf hc
  rw [Real.mul_zero, Real.add_zero] at h
  exact h

theorem HasDerivAtC.normSq_hasRealDerivAt {f : C → C} {df : C} {t : Real}
    (hf : HasDerivAtC f df (C.ofReal t)) :
    HasRealDerivAt (fun s => C.normSq (f (C.ofReal s)))
      (2 * ((f (C.ofReal t)).re * df.re + (f (C.ofReal t)).im * df.im)) t := by
  have hre := HasRealDerivAt.mul (hf.re_hasRealDerivAt) (hf.re_hasRealDerivAt)
  have him := HasRealDerivAt.mul (hf.im_hasRealDerivAt) (hf.im_hasRealDerivAt)
  have hsum := HasRealDerivAt.add hre him
  have heq : (df.re * (f (C.ofReal t)).re + (f (C.ofReal t)).re * df.re) +
      (df.im * (f (C.ofReal t)).im + (f (C.ofReal t)).im * df.im) =
      2 * ((f (C.ofReal t)).re * df.re + (f (C.ofReal t)).im * df.im) := by
    rw [Real.mul_comm df.re, Real.mul_comm df.im, Real.mul_add, ← Real.one_add_one,
        Real.add_mul 1 1, Real.add_mul 1 1, Real.one_mul, Real.one_mul]
  rwa [heq] at hsum

theorem HasRealDerivAt.sumR_deriv {f df : Nat → Real → Real} {x : Real}
    (h : ∀ k : Nat, HasRealDerivAt (f k) (df k x) x) (n : Nat) :
    HasRealDerivAt (fun t => sumR (fun k => f k t) n) (sumR (fun k => df k x) n) x := by
  induction n with
  | zero =>
    intro ε hε
    exact ⟨1, Real.zero_lt_one, fun r _ => by
      change Real.abs (0 - 0 - 0 * r) ≤ ε * Real.abs r
      rw [Real.zero_mul, Real.sub_self, Real.sub_zero, Real.abs_zero]
      exact Real.mul_nonneg hε.1 (Real.abs_nonneg r)⟩
  | succ n ih => exact HasRealDerivAt.add ih (h n)

theorem sumR_nonneg {f : Nat → Real} (h : ∀ k : Nat, (0 : Real) ≤ f k) (n : Nat) :
    (0 : Real) ≤ sumR f n := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ n ih =>
    have := Real.add_le_add ih (h n)
    rwa [Real.zero_add] at this

theorem sumR_term_le {f : Nat → Real} (h : ∀ k : Nat, (0 : Real) ≤ f k) {j n : Nat} (hjn : j < n) :
    f j ≤ sumR f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j < m
    · have s1 := ih hjm
      have s2 := Real.add_le_add s1 (h m)
      rw [Real.add_zero] at s2; exact s2
    · have heq : j = m := by omega
      subst heq
      have s := Real.add_le_add (sumR_nonneg h j) (Real.le_refl (f j))
      rwa [Real.zero_add] at s

theorem sumR_le_sumR_lt {f g : Nat → Real} {n : Nat} (h : ∀ k : Nat, k < n → f k ≤ g k) :
    sumR f n ≤ sumR g n := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ m ih =>
    exact Real.add_le_add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h m (Nat.lt_succ_self m))

theorem two_mul_le_weighted_sq (a c : Real) {w : Real} (hw : (0 : Real) < w) :
    2 * (a * c) ≤ w * (a * a + (c / w) * (c / w)) := by
  have hsq : (0 : Real) ≤ (a - c / w) * (a - c / w) := Real.sq_nonneg _
  have hexp : (a - c / w) * (a - c / w) = a * a + (c / w) * (c / w) + -(2 * (a * (c / w))) := by
    rw [Real.sub_eq_add_neg, Real.add_mul, Real.mul_add, Real.mul_add,
        Real.neg_mul, Real.mul_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg,
        Real.mul_comm (c / w) a, ← Real.one_add_one, Real.add_mul 1 1, Real.one_mul,
        Real.neg_add, Real.add_assoc (a * a), ← Real.add_assoc (-(a * (c / w))),
        Real.add_comm (-(a * (c / w)) + -(a * (c / w))), Real.add_assoc (a * a)]
  rw [hexp] at hsq
  have h1 := Real.add_le_add_right hsq (2 * (a * (c / w)))
  rw [Real.zero_add, Real.add_assoc, Real.add_comm (-(2 * (a * (c / w)))), Real.add_neg_cancel, Real.add_zero] at h1
  have h2 := Real.mul_le_mul_of_nonneg_left h1 hw.1
  have hlhs : w * (2 * (a * (c / w))) = 2 * (a * c) := by
    rw [Real.div_def, ← Real.mul_assoc w 2, Real.mul_comm w 2, Real.mul_assoc 2,
        ← Real.mul_assoc w a, Real.mul_comm w a, Real.mul_assoc a,
        ← Real.mul_assoc w c, Real.mul_comm w c, Real.mul_assoc c,
        Real.mul_inv_cancel (fun h => hw.2 h.symm), Real.mul_one]
  rwa [hlhs] at h2

theorem boundedIndex_growth {F : Entire} {N : Nat} (hbi : BoundedIndex1 F N) :
    ∃ C0 : Real, (0 : Real) < C0 ∧ ∀ t : Real, (0 : Real) ≤ t →
      C.normSq (F.val (C.ofReal t)) ≤ C0 * rexp (Real.ofNat (3 * (N + 1)) * t) := by
  let invFactSq (k : Nat) : Real := Real.inv (Real.ofNat (factNat k) * Real.ofNat (factNat k))
  have hfact_pos : ∀ k : Nat, (0 : Real) < Real.ofNat (factNat k) := fun k => factReal_pos k
  have hinv_pos : ∀ k : Nat, (0 : Real) < invFactSq k := fun k =>
    Real.inv_pos (Real.mul_pos (hfact_pos k) (hfact_pos k))
  let term (k : Nat) (t : Real) : Real := C.normSq (F.deriv k (C.ofReal t)) * invFactSq k
  have hterm_nn : ∀ k : Nat, ∀ t : Real, (0 : Real) ≤ term k t := fun k t =>
    Real.mul_nonneg (C.normSq_nonneg _) (hinv_pos k).1
  let S (t : Real) : Real := sumR (fun k => term k t) (N + 1)
  have hS_nn : ∀ t : Real, (0 : Real) ≤ S t := fun t => sumR_nonneg (fun k => hterm_nn k t) (N + 1)
  let lam : Real := Real.ofNat (3 * (N + 1))
  let g (t : Real) : Real := rexp (-lam * t) * S t
  let dterm (k : Nat) (s : Real) : Real :=
    (2 * ((F.deriv k (C.ofReal s)).re * (F.deriv (k + 1) (C.ofReal s)).re +
          (F.deriv k (C.ofReal s)).im * (F.deriv (k + 1) (C.ofReal s)).im)) * invFactSq k
  let dg (t : Real) : Real := (-lam * rexp (-lam * t)) * S t + rexp (-lam * t) * sumR (fun k => dterm k t) (N + 1)
  have hg_deriv_all : ∀ t : Real, HasRealDerivAt g (dg t) t := fun t =>
    HasRealDerivAt.mul (rexp_scale_hasRealDerivAt (-lam) t)
      (HasRealDerivAt.sumR_deriv (fun k => HasRealDerivAt.mul_const (invFactSq k)
        (HasDerivAtC.normSq_hasRealDerivAt (F.hasDeriv k (C.ofReal t)))) (N + 1))
  have hdg_nonpos : ∀ t : Real, dg t ≤ 0 := fun t => by
    -- Prove sumR dterm (N+1) ≤ lam * S t
    have hdterm_le : ∀ k : Nat, k < N + 1 →
        dterm k t ≤ Real.ofNat (N + 1) * (term k t + term (k + 1) t) := fun k hk => by
      let u := F.deriv k (C.ofReal t)
      let v := F.deriv (k + 1) (C.ofReal t)
      have hk1_pos : (0 : Real) < Real.ofNat (k + 1) := Real.ofNat_lt_ofNat (Nat.succ_pos k)
      have hre := two_mul_le_weighted_sq u.re v.re hk1_pos
      have him := two_mul_le_weighted_sq u.im v.im hk1_pos
      have hadd := Real.add_le_add hre him
      rw [← Real.mul_add 2, ← Real.mul_add (Real.ofNat (k + 1))] at hadd
      have hrearr : (u.re * u.re + (v.re / Real.ofNat (k + 1)) * (v.re / Real.ofNat (k + 1))) +
          (u.im * u.im + (v.im / Real.ofNat (k + 1)) * (v.im / Real.ofNat (k + 1))) =
          C.normSq u + C.normSq v * Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) := by
        unfold C.normSq
        have hinv_sq : ∀ x : Real, (x / Real.ofNat (k + 1)) * (x / Real.ofNat (k + 1)) =
            (x * x) * Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) := fun x => by
          rw [Real.div_def]
          have hne : Real.ofNat (k + 1) ≠ 0 := fun h => hk1_pos.2 h.symm
          have hne2 : Real.ofNat (k + 1) * Real.ofNat (k + 1) ≠ 0 := fun h => (Real.mul_pos hk1_pos hk1_pos).2 h.symm
          have hinv_mul : Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (k + 1)) =
              Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) := by
            have h1 : (Real.ofNat (k + 1) * Real.ofNat (k + 1)) *
                (Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (k + 1))) = 1 := by
              rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (k + 1)) (Real.inv (Real.ofNat (k + 1))),
                  Real.mul_inv_cancel hne, Real.one_mul, Real.mul_inv_cancel hne]
            calc Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (k + 1))
                = 1 * (Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (k + 1))) := (Real.one_mul _).symm
              _ = (Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) * (Real.ofNat (k + 1) * Real.ofNat (k + 1))) *
                  (Real.inv (Real.ofNat (k + 1)) * Real.inv (Real.ofNat (k + 1))) := by
                  rw [Real.mul_comm (Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1))), Real.mul_inv_cancel hne2]
              _ = Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) * 1 := by rw [Real.mul_assoc, h1]
              _ = Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) := Real.mul_one _
          rw [Real.mul_assoc, ← Real.mul_assoc (Real.inv _), Real.mul_comm (Real.inv _) x,
              Real.mul_assoc x, ← Real.mul_assoc, hinv_mul]
        rw [hinv_sq v.re, hinv_sq v.im]
        have h4 : ∀ a b c d : Real, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
          rw [Real.add_assoc a, ← Real.add_assoc b, Real.add_comm b c, Real.add_assoc c, ← Real.add_assoc a]
        rw [h4, ← Real.add_mul (v.re * v.re)]
      rw [hrearr] at hadd
      have hmul := Real.mul_le_mul_of_nonneg_right hadd (hinv_pos k).1
      -- Show (inv (k+1)^2) * invFactSq k = invFactSq (k+1)
      have hfact_step : Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) * invFactSq k = invFactSq (k + 1) := by
        dsimp only [invFactSq]
        have hf_step : Real.ofNat (factNat (k + 1)) = Real.ofNat (k + 1) * Real.ofNat (factNat k) := by
          change Real.ofNat ((k + 1) * factNat k) = _; exact Real.ofNat_mul (k + 1) (factNat k)
        have hf_sq : Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1)) =
            (Real.ofNat (k + 1) * Real.ofNat (k + 1)) * (Real.ofNat (factNat k) * Real.ofNat (factNat k)) := by
          rw [hf_step, Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (factNat k)),
              Real.mul_comm (Real.ofNat (factNat k)) (Real.ofNat (k + 1)), Real.mul_assoc (Real.ofNat (k + 1)), ← Real.mul_assoc]
        have hne1 : Real.ofNat (k + 1) * Real.ofNat (k + 1) ≠ 0 := fun h => (Real.mul_pos hk1_pos hk1_pos).2 h.symm
        have hne2 : Real.ofNat (factNat k) * Real.ofNat (factNat k) ≠ 0 := fun h => (Real.mul_pos (hfact_pos k) (hfact_pos k)).2 h.symm
        have hne3 : Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1)) ≠ 0 :=
          fun h => (Real.mul_pos (hfact_pos (k + 1)) (hfact_pos (k + 1))).2 h.symm
        have h1 : (Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1))) *
            (Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) * Real.inv (Real.ofNat (factNat k) * Real.ofNat (factNat k))) = 1 := by
          rw [hf_sq, Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (factNat k) * Real.ofNat (factNat k)),
              Real.mul_comm (Real.ofNat (factNat k) * Real.ofNat (factNat k)) (Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1))),
              Real.mul_assoc (Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1))),
              Real.mul_inv_cancel hne2, Real.mul_one, Real.mul_inv_cancel hne1]
        calc Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1)) * Real.inv (Real.ofNat (factNat k) * Real.ofNat (factNat k))
            = 1 * _ := (Real.one_mul _).symm
          _ = (Real.inv (Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1))) *
              (Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1)))) * _ := by
              rw [Real.mul_comm (Real.inv (Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1)))), Real.mul_inv_cancel hne3]
          _ = Real.inv (Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1))) * 1 := by rw [Real.mul_assoc, h1]
          _ = Real.inv (Real.ofNat (factNat (k + 1)) * Real.ofNat (factNat (k + 1))) := Real.mul_one _
      have hrhs_eq : Real.ofNat (k + 1) * (C.normSq u + C.normSq v * Real.inv (Real.ofNat (k + 1) * Real.ofNat (k + 1))) * invFactSq k =
          Real.ofNat (k + 1) * (term k t + term (k + 1) t) := by
        dsimp only [term, u, v]
        rw [Real.mul_assoc, Real.add_mul, Real.mul_assoc (C.normSq _), hfact_step]
      rw [hrhs_eq] at hmul
      have hk_le : Real.ofNat (k + 1) ≤ Real.ofNat (N + 1) := Real.ofNat_le_ofNat (by omega)
      have hnn : (0 : Real) ≤ term k t + term (k + 1) t := by
        rw [← Real.zero_add (0 : Real)]; exact Real.add_le_add (hterm_nn k t) (hterm_nn (k + 1) t)
      exact Real.le_trans hmul (Real.mul_le_mul_of_nonneg_right hk_le hnn)
    -- Bound term (N+1) t ≤ S t using BoundedIndex1
    have hlast_le : term (N + 1) t ≤ S t := by
      obtain ⟨j, hjN, hle⟩ := hbi (C.ofReal t) (N + 1)
      have hj_lt : j < N + 1 := by omega
      have hterm_le : term (N + 1) t ≤ term j t := by
        have hnn1 : (0 : Real) ≤ C.abs (F.deriv (N + 1) (C.ofReal t)) / Real.ofNat (factNat (N + 1)) := by
          rw [Real.div_def]; exact Real.mul_nonneg (C.abs_nonneg _) (Real.inv_pos (hfact_pos (N + 1))).1
        have hnn2 : (0 : Real) ≤ C.abs (F.deriv j (C.ofReal t)) / Real.ofNat (factNat j) := by
          rw [Real.div_def]; exact Real.mul_nonneg (C.abs_nonneg _) (Real.inv_pos (hfact_pos j)).1
        have hsq := Real.le_trans (Real.mul_le_mul_of_nonneg_right hle hnn1) (Real.mul_le_mul_of_nonneg_left hle hnn2)
        have hsq_eq : ∀ m : Nat, (C.abs (F.deriv m (C.ofReal t)) / Real.ofNat (factNat m)) *
            (C.abs (F.deriv m (C.ofReal t)) / Real.ofNat (factNat m)) = term m t := fun m => by
          dsimp only [term, invFactSq]
          rw [Real.div_def, Real.mul_assoc, ← Real.mul_assoc (Real.inv _),
              Real.mul_comm (Real.inv _) (C.abs _), Real.mul_assoc (C.abs _), ← Real.mul_assoc, C.abs_sq]
          have hne : Real.ofNat (factNat m) ≠ 0 := fun h => (hfact_pos m).2 h.symm
          have hne2 : Real.ofNat (factNat m) * Real.ofNat (factNat m) ≠ 0 := fun h => (Real.mul_pos (hfact_pos m) (hfact_pos m)).2 h.symm
          have hinv_mul : Real.inv (Real.ofNat (factNat m)) * Real.inv (Real.ofNat (factNat m)) =
              Real.inv (Real.ofNat (factNat m) * Real.ofNat (factNat m)) := by
            have h1 : (Real.ofNat (factNat m) * Real.ofNat (factNat m)) *
                (Real.inv (Real.ofNat (factNat m)) * Real.inv (Real.ofNat (factNat m))) = 1 := by
              rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (factNat m)) (Real.inv _),
                  Real.mul_inv_cancel hne, Real.one_mul, Real.mul_inv_cancel hne]
            calc Real.inv (Real.ofNat (factNat m)) * Real.inv (Real.ofNat (factNat m))
                = 1 * _ := (Real.one_mul _).symm
              _ = (Real.inv (Real.ofNat (factNat m) * Real.ofNat (factNat m)) * (Real.ofNat (factNat m) * Real.ofNat (factNat m))) * _ := by
                  rw [Real.mul_comm (Real.inv (Real.ofNat (factNat m) * Real.ofNat (factNat m))), Real.mul_inv_cancel hne2]
              _ = Real.inv (Real.ofNat (factNat m) * Real.ofNat (factNat m)) * 1 := by rw [Real.mul_assoc, h1]
              _ = Real.inv (Real.ofNat (factNat m) * Real.ofNat (factNat m)) := Real.mul_one _
          rw [hinv_mul]
        rwa [hsq_eq (N + 1), hsq_eq j] at hsq
      exact Real.le_trans hterm_le (sumR_term_le (fun k => hterm_nn k t) hj_lt)
    -- Bound sumR (fun k => term (k + 1) t) (N + 1) ≤ S t + term (N + 1) t ≤ S t + S t
    have hshift_le : sumR (fun k => term (k + 1) t) (N + 1) ≤ S t + S t := by
      have hshift_eq : ∀ n : Nat, sumR (fun k => term (k + 1) t) n + term 0 t = sumR (fun k => term k t) (n + 1) := fun n => by
        induction n with
        | zero => change 0 + term 0 t = 0 + term 0 t; rfl
        | succ m ih =>
          change sumR (fun k => term (k + 1) t) m + term (m + 1) t + term 0 t =
                 sumR (fun k => term k t) (m + 1) + term (m + 1) t
          rw [Real.add_assoc, Real.add_comm (term (m + 1) t) (term 0 t), ← Real.add_assoc, ih]
      have h1 : sumR (fun k => term (k + 1) t) N ≤ S t := by
        have h0 := hshift_eq N
        have hle := Real.add_le_add_right (hterm_nn 0 t) (sumR (fun k => term (k + 1) t) N)
        rw [Real.zero_add, Real.add_comm (term 0 t), h0] at hle
        exact hle
      change sumR (fun k => term (k + 1) t) N + term (N + 1) t ≤ S t + S t
      exact Real.add_le_add h1 hlast_le
    -- Combine: sumR dterm (N+1) ≤ (N+1) * (S t + (S t + S t)) = 3*(N+1) * S t = lam * S t
    have hsum_dterm : sumR (fun k => dterm k t) (N + 1) ≤ lam * S t := by
      have s1 := sumR_le_sumR_lt hdterm_le
      rw [sumR_mul_left] at s1
      have hsum_add : ∀ n : Nat, sumR (fun k => term k t + term (k + 1) t) n =
          sumR (fun k => term k t) n + sumR (fun k => term (k + 1) t) n := fun n => by
        induction n with
        | zero => change 0 = 0 + 0; rw [Real.add_zero]
        | succ m ih =>
          change sumR (fun k => term k t + term (k + 1) t) m + (term m t + term (m + 1) t) =
            (sumR (fun k => term k t) m + term m t) + (sumR (fun k => term (k + 1) t) m + term (m + 1) t)
          rw [ih, Real.add_assoc (sumR (fun k => term k t) m), ← Real.add_assoc (sumR (fun k => term (k + 1) t) m),
              Real.add_comm (sumR (fun k => term (k + 1) t) m) (term m t),
              Real.add_assoc (term m t), ← Real.add_assoc (sumR (fun k => term k t) m)]
      rw [hsum_add] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left (Real.add_le_add (Real.le_refl (S t)) hshift_le)
        (Real.ofNat_le_ofNat (Nat.zero_le (N + 1)))
      have hlam_eq : Real.ofNat (N + 1) * (S t + (S t + S t)) = lam * S t := by
        dsimp only [lam]
        rw [Real.ofNat_mul 3 (N + 1), Real.mul_comm (Real.ofNat 3) (Real.ofNat (N + 1)), Real.mul_assoc]
        congr 1
        have h3 : Real.ofNat 3 = 1 + (1 + 1) := by rw [Real.one_add_one]; exact Real.ofNat_add 1 2
        rw [h3, Real.add_mul, Real.add_mul, Real.one_mul]
      rw [hlam_eq] at s2
      exact Real.le_trans s1 s2
    -- Now (-lam * rexp(-lam * t)) * S t + rexp(-lam * t) * sumR dterm ≤ 0
    have hmul_le := Real.mul_le_mul_of_nonneg_left hsum_dterm (rexp_pos (-lam * t)).1
    have hadd_le := Real.add_le_add (Real.le_refl ((-lam * rexp (-lam * t)) * S t)) hmul_le
    have hzero : (-lam * rexp (-lam * t)) * S t + rexp (-lam * t) * (lam * S t) = 0 := by
      rw [Real.neg_mul, Real.neg_mul, Real.mul_assoc lam, Real.mul_comm (rexp (-lam * t)) (lam * S t),
          Real.mul_assoc lam (S t), Real.mul_comm (S t) (rexp (-lam * t)), ← Real.mul_assoc lam,
          Real.add_comm (-(lam * rexp (-lam * t) * S t)), Real.add_neg_cancel]
    rwa [hzero] at hadd_le
  -- By nonincreasing_of_deriv_nonpos, g t ≤ g 0 = S 0 for all t ≥ 0
  refine ⟨S 0 + 1, Real.lt_of_le_of_lt (hS_nn 0) (by
    have := Real.add_lt_add_right Real.zero_lt_one (S 0); rw [Real.zero_add, Real.add_comm 1] at this; exact this),
    fun t ht => ?_⟩
  have hdec := Real.nonincreasing_of_deriv_nonpos ht (fun s _ _ => hg_deriv_all s) (fun s _ _ => hdg_nonpos s)
  have hg0 : g 0 = S 0 := by
    dsimp only [g]; rw [Real.mul_zero, rexp_zero, Real.one_mul]
  rw [hg0] at hdec
  have hmul := Real.mul_le_mul_of_nonneg_left hdec (rexp_pos (lam * t)).1
  have hcancel : rexp (lam * t) * g t = S t := by
    dsimp only [g]
    rw [← Real.mul_assoc, ← rexp_add, Real.neg_mul, Real.add_neg_cancel, rexp_zero, Real.one_mul]
  rw [hcancel] at hmul
  have h0_le_S : C.normSq (F.val (C.ofReal t)) ≤ S t := by
    have h0 := sumR_term_le (fun k => hterm_nn k t) (Nat.succ_pos N)
    have hterm0 : term 0 t = C.normSq (F.val (C.ofReal t)) := by
      dsimp only [term, invFactSq]
      rw [F.deriv_zero]
      change C.normSq (F.val (C.ofReal t)) * Real.inv (1 * 1) = _
      have hinv1 : Real.inv 1 = 1 := by
        have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
      rw [Real.one_mul, hinv1, Real.mul_one]
    rwa [hterm0] at h0
  have hS0_le : S 0 ≤ S 0 + 1 := by
    have := Real.add_le_add_right Real.zero_lt_one.1 (S 0); rw [Real.zero_add, Real.add_comm 1] at this; exact this
  have hfinal := Real.le_trans h0_le_S (Real.le_trans hmul
    (by rw [Real.mul_comm (rexp (lam * t)) (S 0)]; exact Real.mul_le_mul_of_nonneg_right hS0_le (rexp_pos (lam * t)).1))
  exact hfinal

/-! ## Section 5: The Counterexample Φ(z) and F(z) = Φ(z)/z -/

/-! ### Section 5A: Exponential Helpers, Φ(z), Functional Equations, and Evaluations -/

theorem rexp_one_ge_two : (2 : Real) ≤ rexp 1 := by
  have h := rexp_ge_one_add Real.zero_lt_one.1
  rwa [Real.one_add_one] at h

theorem rexp_nat_mul (n : Nat) (x : Real) : rexp (Real.ofNat n * x) = (rexp x) ^ n := by
  induction n with
  | zero =>
    change rexp (0 * x) = 1
    rw [Real.zero_mul, rexp_zero]
  | succ m ih =>
    have h1 : Real.ofNat (m + 1) * x = Real.ofNat m * x + x := by
      rw [Real.ofNat_add m 1, Real.add_mul]
      change Real.ofNat m * x + 1 * x = Real.ofNat m * x + x
      rw [Real.one_mul]
    rw [h1, rexp_add, ih]; rfl

theorem cexp_nat_mul (n : Nat) (z : C) : cexp (C.ofNat n * z) = (cexp z) ^ n := by
  induction n with
  | zero =>
    change cexp (0 * z) = 1
    rw [C.zero_mul, cexp_zero]
  | succ m ih =>
    have hof : C.ofNat (m + 1) = C.ofNat m + 1 := by
      unfold C.ofNat; apply C.ext
      · change Real.ofNat (m + 1) = Real.ofNat m + 1; exact Real.ofNat_add m 1
      · change (0 : Real) = 0 + 0; rw [Real.add_zero]
    rw [hof, C.add_mul, C.one_mul, cexp_add, ih]; rfl

theorem rexp_neg (x : Real) : rexp (-x) = Real.inv (rexp x) := by
  have hpos := rexp_pos x
  have h1 : rexp x * rexp (-x) = 1 := by rw [← rexp_add, Real.add_neg_cancel, rexp_zero]
  calc rexp (-x) = 1 * rexp (-x) := (Real.one_mul _).symm
    _ = (Real.inv (rexp x) * rexp x) * rexp (-x) := by
        rw [Real.mul_comm (Real.inv (rexp x)), Real.mul_inv_cancel (fun h => hpos.2 h.symm)]
    _ = Real.inv (rexp x) * (rexp x * rexp (-x)) := Real.mul_assoc _ _ _
    _ = Real.inv (rexp x) * 1 := by rw [h1]
    _ = Real.inv (rexp x) := Real.mul_one _

theorem rexp_le_rexp {a b : Real} (hab : a ≤ b) : rexp a ≤ rexp b := by
  have hnn : (0 : Real) ≤ b - a := by
    have := Real.add_le_add_right hab (-a); rwa [Real.add_neg_cancel] at this
  have h1 : (1 : Real) ≤ rexp (b - a) :=
    Real.le_trans (by have := Real.add_le_add_right hnn 1; rw [Real.zero_add, Real.add_comm (b - a) 1] at this; exact this)
      (rexp_ge_one_add hnn)
  have hm := Real.mul_le_mul_of_nonneg_left h1 (rexp_pos a).1
  rw [Real.mul_one, ← rexp_add] at hm
  have heq : a + (b - a) = b := by
    rw [Real.sub_eq_add_neg, Real.add_comm b, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  rwa [heq] at hm

theorem rexp_three_ge_eight : (8 : Real) ≤ rexp 3 := by
  have h3 : (3 : Real) = Real.ofNat 3 * 1 := by rw [Real.mul_one]; rfl
  rw [h3, rexp_nat_mul]
  have h8 : (8 : Real) = (2 : Real) ^ 3 := by
    change Real.ofNat 8 = 1 * Real.ofNat 2 * Real.ofNat 2 * Real.ofNat 2
    rw [Real.one_mul, ← Real.ofNat_mul 2 2, ← Real.ofNat_mul 4 2]
  rw [h8]
  exact Real.pow_le_pow_left Real.two_pos.1 rexp_one_ge_two 3

theorem rexp_six_ge_64 : (64 : Real) ≤ rexp 6 := by
  have h6 : (6 : Real) = (3 : Real) + 3 := (Real.ofNat_add 3 3)
  rw [h6, rexp_add]
  have h64 : (64 : Real) = 8 * 8 := Real.ofNat_mul 8 8
  rw [h64]
  have h8pos : (0 : Real) < 8 := Real.ofNat_lt_ofNat (show 0 < 8 by omega)
  exact Real.le_trans (Real.mul_le_mul_of_nonneg_right rexp_three_ge_eight h8pos.1)
    (Real.mul_le_mul_of_nonneg_left rexp_three_ge_eight (rexp_pos 3).1)

theorem rexp_neg_three_le : rexp (-(3 : Real)) ≤ (1 : Real) / 8 := by
  rw [rexp_neg, Real.div_def, Real.one_mul]
  have h8pos : (0 : Real) < 8 := Real.ofNat_lt_ofNat (show 0 < 8 by omega)
  have h := Real.mul_le_mul_of_nonneg_right rexp_three_ge_eight (Real.mul_nonneg (Real.inv_pos h8pos).1 (Real.inv_pos (rexp_pos 3)).1)
  rw [← Real.mul_assoc 8, Real.mul_inv_cancel (fun h => h8pos.2 h.symm), Real.one_mul,
      Real.mul_comm (Real.inv 8), ← Real.mul_assoc (rexp 3), Real.mul_inv_cancel (fun h => (rexp_pos 3).2 h.symm), Real.one_mul] at h
  exact h

theorem rexp_neg_six_le : rexp (-(6 : Real)) ≤ (1 : Real) / 64 := by
  rw [rexp_neg, Real.div_def, Real.one_mul]
  have h64pos : (0 : Real) < 64 := Real.ofNat_lt_ofNat (show 0 < 64 by omega)
  have h := Real.mul_le_mul_of_nonneg_right rexp_six_ge_64 (Real.mul_nonneg (Real.inv_pos h64pos).1 (Real.inv_pos (rexp_pos 6)).1)
  rw [← Real.mul_assoc 64, Real.mul_inv_cancel (fun h => h64pos.2 h.symm), Real.one_mul,
      Real.mul_comm (Real.inv 64), ← Real.mul_assoc (rexp 6), Real.mul_inv_cancel (fun h => (rexp_pos 6).2 h.symm), Real.one_mul] at h
  exact h

theorem cexp_abs_eq (z : C) : C.abs (cexp z) = rexp z.re := by
  have hsplit : z = C.ofReal z.re + C.ofReal z.im * C.I :=
    C.ext (by change z.re = z.re + (z.im * 0 - 0 * 1); rw [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero])
          (by change z.im = 0 + (z.im * 1 + 0 * 0); rw [Real.mul_one, Real.zero_mul, Real.add_zero, Real.zero_add])
  conv => lhs; arg 1; arg 1; rw [hsplit]
  rw [cexp_add, C.abs_mul, cexp_ofReal, C.abs_ofReal, Real.abs_of_nonneg (rexp_pos z.re).1]
  have h1 : C.abs (cexp (C.ofReal z.im * C.I)) = 1 := by
    have hns : C.normSq (cexp (C.ofReal z.im * C.I)) = 1 := by
      unfold C.normSq; exact rcos_sq_add_rsin_sq z.im
    unfold C.abs; rw [hns]
    have h11 : (1 : Real) = 1 * 1 := (Real.one_mul 1).symm
    conv => lhs; arg 1; rw [h11]
    exact Real.sqrt_sq_self Real.zero_lt_one.1
  rw [h1, Real.mul_one]

def altSign (m : Nat) : Real := if m % 2 = 0 then 1 else -1

theorem altSign_abs (m : Nat) : Real.abs (altSign m) = 1 := by
  unfold altSign
  split
  · exact Real.abs_of_nonneg Real.zero_lt_one.1
  · rw [Real.abs_neg]; exact Real.abs_of_nonneg Real.zero_lt_one.1

theorem altSign_succ (m : Nat) : altSign (m + 1) = -altSign m := by
  unfold altSign
  split
  · split
    · omega
    · rw [Real.neg_neg]
  · split
    · rfl
    · omega

noncomputable def phiPairTerm (m : Nat) (z : C) : C :=
  C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1))))) *
    (cexp (-(C.ofNat m * z)) - cexp (C.ofNat (m + 1) * z))

theorem phiPairTerm_abs_le (m : Nat) (z : C) :
    C.abs (phiPairTerm m z) ≤
      2 * rexp (-(Real.ofNat (3 * m * (m + 1)))) * rexp (Real.ofNat (m + 1) * C.abs z) := by
  unfold phiPairTerm
  rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, altSign_abs, Real.one_mul,
      Real.abs_of_nonneg (rexp_pos _).1]
  have h1 : C.abs (cexp (-(C.ofNat m * z))) ≤ rexp (Real.ofNat (m + 1) * C.abs z) := by
    rw [cexp_abs_eq]
    apply rexp_le_rexp
    have hre : (-(C.ofNat m * z)).re = -(Real.ofNat m * z.re) := by
      change -(Real.ofNat m * z.re - 0 * z.im) = _
      rw [Real.zero_mul, Real.sub_zero]
    rw [hre]
    have hle1 : -(Real.ofNat m * z.re) ≤ Real.abs (-(Real.ofNat m * z.re)) := Real.le_abs_self _
    rw [Real.abs_neg, Real.abs_mul, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le m))] at hle1
    have hle2 := Real.mul_le_mul_of_nonneg_left (C.abs_re_le z) (Real.ofNat_le_ofNat (Nat.zero_le m))
    have hle3 := Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (Nat.le_succ m)) (C.abs_nonneg z)
    exact Real.le_trans hle1 (Real.le_trans hle2 hle3)
  have h2 : C.abs (cexp (C.ofNat (m + 1) * z)) ≤ rexp (Real.ofNat (m + 1) * C.abs z) := by
    rw [cexp_abs_eq]
    apply rexp_le_rexp
    have hre : (C.ofNat (m + 1) * z).re = Real.ofNat (m + 1) * z.re := by
      change Real.ofNat (m + 1) * z.re - 0 * z.im = _
      rw [Real.zero_mul, Real.sub_zero]
    rw [hre]
    exact Real.mul_le_mul_of_nonneg_left (Real.le_trans (Real.le_abs_self z.re) (C.abs_re_le z))
      (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))
  have hdiff : C.abs (cexp (-(C.ofNat m * z)) - cexp (C.ofNat (m + 1) * z)) ≤
      2 * rexp (Real.ofNat (m + 1) * C.abs z) := by
    rw [C.sub_eq_add_neg]
    have htri := C.abs_add_le (cexp (-(C.ofNat m * z))) (-cexp (C.ofNat (m + 1) * z))
    rw [C.abs_neg] at htri
    have hadd := Real.add_le_add h1 h2
    have h2eq : rexp (Real.ofNat (m + 1) * C.abs z) + rexp (Real.ofNat (m + 1) * C.abs z) =
        2 * rexp (Real.ofNat (m + 1) * C.abs z) := by
      rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
    rw [h2eq] at hadd
    exact Real.le_trans htri hadd
  have hm := Real.mul_le_mul_of_nonneg_left hdiff (rexp_pos (-(Real.ofNat (3 * m * (m + 1))))).1
  rw [← Real.mul_assoc, Real.mul_comm (rexp (-(Real.ofNat (3 * m * (m + 1))))) 2] at hm
  exact hm

theorem exists_phi_tail_bound (R : Real) (_hR : (0 : Real) ≤ R) :
    ∃ C1 : Real, (0 : Real) ≤ C1 ∧ ∀ m : Nat,
      rexp (-(Real.ofNat (3 * m * (m + 1)))) * rexp (Real.ofNat (m + 1) * R) ≤
        C1 * Real.inv ((2 : Real) ^ m) := by
  -- Pick K : Nat with R + 1 ≤ Real.ofNat K.
  -- Then for all m, -3m(m+1) + (m+1)R ≤ (K+1)^2 - m, so rexp(-3m(m+1) + (m+1)R) ≤ rexp((K+1)^2) * rexp(-m) ≤ rexp((K+1)^2) * 2^{-m}!
  obtain ⟨K, hK⟩ := Real.archimedean (R + 1)
  refine ⟨rexp (Real.ofNat ((K + 1) * (K + 1))), (rexp_pos _).1, fun m => ?_⟩
  rw [← rexp_add]
  have hexp_le : -(Real.ofNat (3 * m * (m + 1))) + Real.ofNat (m + 1) * R ≤
      Real.ofNat ((K + 1) * (K + 1)) + -(Real.ofNat m) := by
    have hR_le : R ≤ Real.ofNat K := by
      have h1 := Real.add_le_add_right hK (-1)
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h1
      exact Real.le_trans h1 (by
        have := Real.add_le_add_right (Real.neg_le_neg Real.zero_lt_one.1) (Real.ofNat K)
        rw [Real.neg_zero, Real.zero_add, Real.add_comm (-1)] at this; exact this)
    have hmR : Real.ofNat (m + 1) * R ≤ Real.ofNat ((m + 1) * K) := by
      rw [Real.ofNat_mul]; exact Real.mul_le_mul_of_nonneg_left hR_le (Real.ofNat_le_ofNat (Nat.zero_le _))
    -- In Nat: (m+1)*K + m ≤ 3*m*(m+1) + (K+1)*(K+1)
    have hnat : (m + 1) * K + m ≤ 3 * m * (m + 1) + (K + 1) * (K + 1) := by
      by_cases hmK : m ≤ K
      · have h1 : (m + 1) * K + m ≤ (K + 1) * K + K := by
          have := Nat.mul_le_mul_right K (Nat.add_le_add_right hmK 1); omega
        have h2 : (K + 1) * K + K ≤ (K + 1) * (K + 1) := by grind
        omega
      · have h1 : K < m := by omega
        have h2 : (m + 1) * K + m ≤ (m + 1) * m + m := by
          have := Nat.mul_le_mul_left (m + 1) (Nat.le_of_lt h1); omega
        have h3 : (m + 1) * m + m ≤ 3 * m * (m + 1) := by grind
        omega
    have hreal := Real.ofNat_le_ofNat hnat
    rw [Real.ofNat_add, Real.ofNat_add] at hreal
    have hcomb := Real.le_trans (Real.add_le_add_right hmR (Real.ofNat m)) hreal
    have hsub := Real.add_le_add_right (Real.add_le_add_right hcomb (-(Real.ofNat (3 * m * (m + 1))))) (-(Real.ofNat m))
    -- Rearrange: LHS = -(3m(m+1)) + (m+1)R, RHS = (K+1)^2 + (-m)
    have hlhs : Real.ofNat (m + 1) * R + Real.ofNat m + -(Real.ofNat (3 * m * (m + 1))) + -(Real.ofNat m) =
        -(Real.ofNat (3 * m * (m + 1))) + Real.ofNat (m + 1) * R := by
      rw [Real.add_assoc (Real.ofNat (m + 1) * R), Real.add_comm (Real.ofNat m), ← Real.add_assoc (Real.ofNat (m + 1) * R),
          Real.add_assoc (Real.ofNat (m + 1) * R + -(Real.ofNat (3 * m * (m + 1)))), Real.add_neg_cancel, Real.add_zero,
          Real.add_comm]
    have hrhs : Real.ofNat (3 * m * (m + 1)) + Real.ofNat ((K + 1) * (K + 1)) + -(Real.ofNat (3 * m * (m + 1))) + -(Real.ofNat m) =
        Real.ofNat ((K + 1) * (K + 1)) + -(Real.ofNat m) := by
      rw [Real.add_comm (Real.ofNat (3 * m * (m + 1))) (Real.ofNat ((K + 1) * (K + 1))),
          Real.add_assoc (Real.ofNat ((K + 1) * (K + 1))), Real.add_neg_cancel, Real.add_zero]
    rwa [hlhs, hrhs] at hsub
  have hrexp_le := rexp_le_rexp hexp_le
  rw [rexp_add (Real.ofNat ((K + 1) * (K + 1)))] at hrexp_le
  have hnegm : rexp (-(Real.ofNat m)) ≤ Real.inv ((2 : Real) ^ m) := by
    rw [rexp_neg]
    have h2m : (2 : Real) ^ m ≤ rexp (Real.ofNat m) := by
      have hm1 : Real.ofNat m = Real.ofNat m * 1 := (Real.mul_one _).symm
      rw [hm1, rexp_nat_mul]
      exact Real.pow_le_pow_left Real.two_pos.1 rexp_one_ge_two m
    have h2pos := Real.pow_pos Real.two_pos m
    have h := Real.mul_le_mul_of_nonneg_right h2m (Real.mul_nonneg (Real.inv_pos h2pos).1 (Real.inv_pos (rexp_pos (Real.ofNat m))).1)
    rw [← Real.mul_assoc ((2 : Real) ^ m), Real.mul_inv_cancel (fun h => h2pos.2 h.symm), Real.one_mul,
        Real.mul_comm (Real.inv ((2 : Real) ^ m)), ← Real.mul_assoc (rexp (Real.ofNat m)),
        Real.mul_inv_cancel (fun h => (rexp_pos (Real.ofNat m)).2 h.symm), Real.one_mul] at h
    exact h
  exact Real.le_trans hrexp_le (Real.mul_le_mul_of_nonneg_left hnegm (rexp_pos _).1)

theorem exists_Phi_sum (z : C) : ∃ S : C, HasSumC (fun m => phiPairTerm m z) S := by
  obtain ⟨C1, hC1, hC1b⟩ := exists_phi_tail_bound (C.abs z) (C.abs_nonneg z)
  obtain ⟨S, hS, _⟩ := @exists_hasSumC_of_bounded (fun m => phiPairTerm m z) (2 * C1 * 2) (fun N => by
    have hle : ∀ m : Nat, C.abs (phiPairTerm m z) ≤ (2 * C1) * Real.inv ((2 : Real) ^ m) := fun m => by
      have s1 := phiPairTerm_abs_le m z
      rw [Real.mul_assoc 2] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left (hC1b m) Real.two_pos.1
      rw [← Real.mul_assoc 2 C1] at s2
      exact Real.le_trans s1 s2
    exact Real.le_trans (sumR_le_sumR hle N) (by
      rw [sumR_mul_left]
      exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) (Real.mul_nonneg Real.two_pos.1 hC1)))
  exact ⟨S, hS⟩

noncomputable def Phi (z : C) : C := Classical.choose (exists_Phi_sum z)

theorem Phi_hasSum (z : C) : HasSumC (fun m => phiPairTerm m z) (Phi z) :=
  Classical.choose_spec (exists_Phi_sum z)

theorem C.neg_zero : -(0 : C) = 0 :=
  C.ext Real.neg_zero Real.neg_zero

theorem C.sub_zero (z : C) : z - 0 = z := by
  rw [C.sub_eq_add_neg, C.neg_zero, C.add_zero]

theorem C.abs_zero : C.abs 0 = 0 := by
  unfold C.abs C.normSq
  change Real.sqrt (0 * 0 + 0 * 0) = 0
  rw [Real.mul_zero, Real.add_zero]
  have h00 : (0 : Real) = 0 * 0 := (Real.mul_zero 0).symm
  conv => lhs; arg 1; rw [h00]
  exact Real.sqrt_sq_self (Real.le_refl 0)

theorem C.re_add (a b : C) : (a + b).re = a.re + b.re := rfl
theorem Real.ofNat_one : Real.ofNat 1 = 1 := rfl

theorem C.one_pow (n : Nat) : (1 : C) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => change (1 : C) ^ k * 1 = 1; rw [ih, C.mul_one]

theorem Phi_zero : Phi 0 = 0 := by
  have hzero : HasSumC (fun m => phiPairTerm m 0) 0 := fun ε hε => ⟨0, fun N _ => by
    have hsum0 : ∀ n : Nat, sumC (fun m => phiPairTerm m 0) n = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ k ih =>
        change sumC (fun m => phiPairTerm m 0) k + phiPairTerm k 0 = 0
        rw [ih, C.zero_add]
        unfold phiPairTerm
        rw [C.mul_zero, C.mul_zero, C.neg_zero, cexp_zero, C.sub_self, C.mul_zero]
    rw [hsum0 N, C.sub_self, C.abs_zero]; exact hε.1⟩
  exact TendstoC.unique (Phi_hasSum 0) hzero

theorem Phi_periodic_two_pi_I (z : C) : Phi (z + C.ofReal (2 * rpi) * C.I) = Phi z := by
  have hterm : ∀ m : Nat, phiPairTerm m (z + C.ofReal (2 * rpi) * C.I) = phiPairTerm m z := fun m => by
    unfold phiPairTerm
    congr 1
    have hpos_shift : ∀ n : Nat, cexp (C.ofNat n * (z + C.ofReal (2 * rpi) * C.I)) = cexp (C.ofNat n * z) := fun n => by
      rw [C.mul_add, cexp_add, cexp_nat_mul n (C.ofReal (2 * rpi) * C.I), cexp_two_rpi_I, C.one_pow, C.mul_one]
    have hneg_shift : ∀ n : Nat, cexp (-(C.ofNat n * (z + C.ofReal (2 * rpi) * C.I))) = cexp (-(C.ofNat n * z)) := fun n => by
      have h1 : -(C.ofNat n * (z + C.ofReal (2 * rpi) * C.I)) =
          -(C.ofNat n * z) + -(C.ofNat n * (C.ofReal (2 * rpi) * C.I)) := by
        rw [C.mul_add]; exact C.ext (Real.neg_add _ _) (Real.neg_add _ _)
      rw [h1, cexp_add]
      have hinv : cexp (-(C.ofNat n * (C.ofReal (2 * rpi) * C.I))) = 1 := by
        have hmul := (cexp_add (C.ofNat n * (C.ofReal (2 * rpi) * C.I)) (-(C.ofNat n * (C.ofReal (2 * rpi) * C.I)))).symm
        rw [C.add_neg_cancel, cexp_zero, cexp_nat_mul, cexp_two_rpi_I, C.one_pow, C.one_mul] at hmul
        exact hmul
      rw [hinv, C.mul_one]
    rw [hneg_shift m, hpos_shift (m + 1)]
  have hsum : HasSumC (fun m => phiPairTerm m z) (Phi (z + C.ofReal (2 * rpi) * C.I)) := by
    have h := Phi_hasSum (z + C.ofReal (2 * rpi) * C.I)
    have hfun : (fun m => phiPairTerm m (z + C.ofReal (2 * rpi) * C.I)) = (fun m => phiPairTerm m z) :=
      funext hterm
    rwa [hfun] at h
  exact TendstoC.unique hsum (Phi_hasSum z)

/-! ### Shift identity: Phi(z + 6) = -cexp(6 + z) * Phi(z) -/

theorem Phi_shift_six (z : C) : Phi (z + 6) = -(cexp (6 + z) * Phi z) := by
  -- Define single terms sTerm(m, z) = (-1)^m * e^{-3m(m+1)} * e^{-mz} and tTerm(m, z) = (-1)^m * e^{-3m(m+1)} * e^{(m+1)z}
  -- Note phiPairTerm m z = sTerm m z - tTerm m z.
  -- Check: -cexp(6+z) * sTerm (m+1) z = sTerm m (z+6) and -cexp(6+z) * tTerm m z = tTerm (m+1) (z+6)!
  -- Wait: for m=0, -cexp(6+z) * sTerm 0 z = -e^{6+z} = -tTerm 0 (z+6)... let's check directly:
  -- phiPairTerm m (z+6) + cexp(6+z) * phiPairTerm m z =
  --   [sTerm m (z+6) + cexp(6+z)*sTerm m z] - [tTerm m (z+6) + cexp(6+z)*tTerm m z]
  -- Better: define a_m = (-1)^m e^{-3m(m+1)} e^{-m(z+6)} and b_m = (-1)^m e^{-3m(m+1)} e^{(m+1)(z+6)}.
  -- Then phiPairTerm m (z+6) = a_m - b_m, and
  -- cexp(6+z) * phiPairTerm m z = (-1)^m e^{-3m(m+1)} (e^{6+z - mz} - e^{6+z + (m+1)z})
  --   = (-1)^m e^{-3m(m+1) + 6} e^{-(m-1)z} - (-1)^m e^{-3m(m+1) + 6} e^{(m+2)z}.
  -- For m ≥ 1: -3m(m+1) + 6 + 6(m-1) = -3m^2 + 3m = -3(m-1)m, so first term = -a_{m-1}!
  -- For m = 0: first term = e^{6+z} = b_0!
  -- For all m ≥ 0: -3m(m+1) + 6 - 6(m+2) = -3m^2 - 9m - 6 = -3(m+1)(m+2), so second term = +b_{m+1}!
  -- Therefore:
  --   m = 0: phiPairTerm 0 (z+6) + cexp(6+z) * phiPairTerm 0 z = (a_0 - b_0) + (b_0 + b_1) = a_0 + b_1
  --   m ≥ 1: phiPairTerm m (z+6) + cexp(6+z) * phiPairTerm m z = (a_m - b_m) + (-a_{m-1} + b_{m+1}) = (a_m - a_{m-1}) + (b_{m+1} - b_m)!!
  -- TELESCOPING SUM FOR ALL N ≥ 1:
  --   sum_{m=0}^{N-1} (phiPairTerm m (z+6) + cexp(6+z) * phiPairTerm m z) = a_{N-1} + b_N!!
  let a (m : Nat) : C := C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1))))) * cexp (-(C.ofNat m * (z + 6)))
  let b (m : Nat) : C := C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1))))) * cexp (C.ofNat (m + 1) * (z + 6))
  have hpair_eq : ∀ m : Nat, phiPairTerm m (z + 6) = a m - b m := fun m => by
    unfold phiPairTerm; dsimp only [a, b]
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add]
    have hmul_neg : ∀ u v : C, u * (-v) = -(u * v) := fun u v => by
      apply C.ext
      · change u.re * (-v.re) - u.im * (-v.im) = -(u.re * v.re - u.im * v.im)
        rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
      · change u.re * (-v.im) + u.im * (-v.re) = -(u.re * v.im + u.im * v.re)
        rw [Real.mul_neg, Real.mul_neg, Real.neg_add]
    rw [hmul_neg]
  have hmul_neg : ∀ u v : C, u * (-v) = -(u * v) := fun u v => by
    apply C.ext
    · change u.re * (-v.re) - u.im * (-v.im) = -(u.re * v.re - u.im * v.im)
      rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
    · change u.re * (-v.im) + u.im * (-v.re) = -(u.re * v.im + u.im * v.re)
      rw [Real.mul_neg, Real.mul_neg, Real.neg_add]
  have hneg_mul : ∀ u v : C, (-u) * v = -(u * v) := fun u v => by rw [C.mul_comm, hmul_neg, C.mul_comm]
  have hofReal_mul : ∀ r s : Real, C.ofReal (r * s) = C.ofReal r * C.ofReal s := fun r s =>
    C.ext (by change r * s = r * s - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
          (by change (0 : Real) = r * 0 + 0 * s; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
  have hofReal_neg : ∀ r : Real, C.ofReal (-r) = -C.ofReal r := fun r =>
    C.ext rfl (by change (0 : Real) = -0; rw [Real.neg_zero])
  have h6eq : (6 : C) = C.ofReal 6 := rfl
  -- Step 1: cexp(6+z) * phiPairTerm 0 z = b 0 + b 1  (wait: a_0 = 1, b_0 = e^{z+6}, check!)
  -- cexp(6+z) * (1 - e^z) = e^{6+z} - e^{6+2z}.
  -- b 0 = e^{z+6} = e^{6+z}.
  -- b 1 = (-1) * e^{-6} * e^{2(z+6)} = -e^{6+2z}!
  -- So cexp(6+z) * phiPairTerm 0 z = b 0 + b 1!
  have hstep0 : cexp (6 + z) * phiPairTerm 0 z = b 0 + b 1 := by
    unfold phiPairTerm; dsimp only [b]
    have h0s : altSign 0 = 1 := rfl
    have h1s : altSign 1 = -1 := rfl
    rw [h0s, h1s]
    have h30 : Real.ofNat (3 * 0 * (0 + 1)) = 0 := rfl
    have h31 : Real.ofNat (3 * 1 * (1 + 1)) = 6 := rfl
    rw [h30, h31, Real.neg_zero, rexp_zero, Real.one_mul, Real.neg_mul, Real.one_mul]
    have hc1 : C.ofReal 1 = 1 := rfl
    rw [hc1, C.one_mul, C.one_mul]
    have h0z : C.ofNat 0 * z = 0 := by change 0 * z = 0; rw [C.zero_mul]
    have h1z : C.ofNat 1 * z = z := by change 1 * z = z; rw [C.one_mul]
    have h1z6 : C.ofNat 1 * (z + 6) = z + 6 := by change 1 * (z + 6) = z + 6; rw [C.one_mul]
    rw [h0z, C.neg_zero, cexp_zero, h1z, h1z6, C.sub_eq_add_neg, C.mul_add, C.mul_one, hmul_neg,
        C.add_comm 6 z, hofReal_neg, hneg_mul, ← cexp_ofReal, ← cexp_add, ← cexp_add]
    congr 1; congr 1; congr 1
    have h2 : C.ofNat 2 = 1 + 1 := C.ext (Real.one_add_one.symm) (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
    rw [h2, C.add_mul, C.one_mul, hofReal_neg, ← h6eq,
        C.add_comm z 6, C.add_assoc 6 z (6 + z), ← C.add_assoc (-(6 : C)) 6,
        C.add_comm (-(6 : C)) 6, C.add_neg_cancel, C.zero_add,
        C.add_comm z (6 + z), C.add_assoc 6 z z, C.add_comm 6 (z + z)]
  -- Step 2: for m ≥ 1, cexp(6+z) * phiPairTerm (m+1) z = -a m + b (m+2)
  have hstepS : ∀ m : Nat, cexp (6 + z) * phiPairTerm (m + 1) z = -a m + b (m + 2) := fun m => by
    unfold phiPairTerm; dsimp only [a, b]
    rw [C.sub_eq_add_neg, C.mul_add, C.mul_add, hmul_neg, hmul_neg]
    congr 1
    · -- cexp(6+z) * (C.ofReal (altSign (m+1) * rexp(-3(m+1)(m+2))) * cexp(-(m+1)z)) = -(C.ofReal (altSign m * rexp(-3m(m+1))) * cexp(-m(z+6)))
      rw [altSign_succ, Real.neg_mul, hofReal_neg, hneg_mul, hmul_neg]
      congr 1
      rw [hofReal_mul, hofReal_mul, ← C.mul_assoc (cexp (6 + z)), ← C.mul_assoc (cexp (6 + z)),
          C.mul_comm (cexp (6 + z)) (C.ofReal (altSign m)),
          C.mul_assoc (C.ofReal (altSign m)), C.mul_assoc (C.ofReal (altSign m)), C.mul_assoc (C.ofReal (altSign m))]
      congr 1
      rw [← cexp_ofReal, ← cexp_ofReal, ← cexp_add, ← cexp_add, ← cexp_add]
      congr 1
      -- Show (6 + z) + (-3(m+1)(m+2)) + -(m+1)z = -3m(m+1) + -m(z+6)
      have hm1 : C.ofNat (m + 1) = C.ofNat m + 1 :=
        C.ext (Real.ofNat_add m 1) (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
      have hre_id : (6 : Real) + -(Real.ofNat (3 * (m + 1) * (m + 2))) =
          -(Real.ofNat (3 * m * (m + 1))) + -(Real.ofNat m * 6) := by
        have hnat : 3 * (m + 1) * (m + 2) = 3 * m * (m + 1) + m * 6 + 6 := by grind
        have heq : Real.ofNat (3 * (m + 1) * (m + 2)) = Real.ofNat (3 * m * (m + 1)) + Real.ofNat m * 6 + 6 := by
          rw [hnat, Real.ofNat_add, Real.ofNat_add, Real.ofNat_mul m 6]; rfl
        rw [heq, Real.neg_add, Real.neg_add, Real.add_comm (6 : Real), Real.add_assoc,
            Real.add_comm (-(6 : Real)) 6, Real.add_neg_cancel, Real.add_zero]
      apply C.ext
      · change (6 + z.re) + -(Real.ofNat (3 * (m + 1) * (m + 2))) + -((Real.ofNat (m + 1) * z.re - 0 * z.im)) =
            -(Real.ofNat (3 * m * (m + 1))) + -((Real.ofNat m * (z.re + 6) - 0 * (z.im + 0)))
        rw [Real.zero_mul, Real.zero_mul, Real.sub_zero, Real.sub_zero, Real.ofNat_add m 1, Real.ofNat_one,
            Real.add_mul, Real.one_mul, Real.neg_add, Real.mul_add, Real.neg_add]
        rw [Real.add_assoc 6 z.re, Real.add_comm z.re (-(Real.ofNat (3 * (m + 1) * (m + 2)))),
            ← Real.add_assoc 6, hre_id, Real.add_assoc (-(Real.ofNat (3 * m * (m + 1))) + -(Real.ofNat m * 6)),
            Real.add_comm (-(Real.ofNat m * z.re)) (-z.re), ← Real.add_assoc z.re (-z.re),
            Real.add_neg_cancel, Real.zero_add, Real.add_assoc (-(Real.ofNat (3 * m * (m + 1)))),
            Real.add_comm (-(Real.ofNat m * 6)) (-(Real.ofNat m * z.re))]
      · change (0 + z.im) + 0 + -((Real.ofNat (m + 1) * z.im + 0 * z.re)) =
            0 + -((Real.ofNat m * (z.im + 0) + 0 * (z.re + 6)))
        rw [Real.zero_add, Real.add_zero, Real.zero_mul, Real.zero_mul, Real.add_zero, Real.add_zero,
            Real.zero_add, Real.ofNat_add m 1, Real.ofNat_one, Real.add_mul, Real.one_mul, Real.neg_add,
            Real.add_comm (-(Real.ofNat m * z.im)), ← Real.add_assoc z.im (-z.im), Real.add_neg_cancel, Real.zero_add]
    · -- -(cexp(6+z) * (C.ofReal (altSign (m+1) * rexp(-3(m+1)(m+2))) * cexp((m+2)z))) = C.ofReal (altSign (m+2) * rexp(-3(m+2)(m+3))) * cexp((m+3)(z+6))
      rw [altSign_succ (m + 1), Real.neg_mul, hofReal_neg, hneg_mul]
      congr 1
      rw [hofReal_mul, hofReal_mul, ← C.mul_assoc (cexp (6 + z)), ← C.mul_assoc (cexp (6 + z)),
          C.mul_comm (cexp (6 + z)) (C.ofReal (altSign (m + 1))),
          C.mul_assoc (C.ofReal (altSign (m + 1))), C.mul_assoc (C.ofReal (altSign (m + 1))), C.mul_assoc (C.ofReal (altSign (m + 1)))]
      congr 1
      rw [← cexp_ofReal, ← cexp_ofReal, ← cexp_add, ← cexp_add, ← cexp_add]
      congr 1
      have hre_id : (6 : Real) + -(Real.ofNat (3 * (m + 1) * (m + 2))) =
          -(Real.ofNat (3 * (m + 2) * (m + 3))) + Real.ofNat (m + 3) * 6 := by
        have hnat : 3 * (m + 2) * (m + 3) + 6 = 3 * (m + 1) * (m + 2) + (m + 3) * 6 := by grind
        have heq : Real.ofNat (3 * (m + 2) * (m + 3)) + 6 = Real.ofNat (3 * (m + 1) * (m + 2)) + Real.ofNat (m + 3) * 6 := by
          change Real.ofNat (3 * (m + 2) * (m + 3)) + Real.ofNat 6 =
              Real.ofNat (3 * (m + 1) * (m + 2)) + Real.ofNat (m + 3) * Real.ofNat 6
          rw [← Real.ofNat_mul (m + 3) 6, ← Real.ofNat_add, ← Real.ofNat_add, hnat]
        have h1 := congrArg (fun x => x + -(Real.ofNat (3 * (m + 2) * (m + 3))) + -(Real.ofNat (3 * (m + 1) * (m + 2)))) heq
        have hlhs : Real.ofNat (3 * (m + 2) * (m + 3)) + 6 + -(Real.ofNat (3 * (m + 2) * (m + 3))) + -(Real.ofNat (3 * (m + 1) * (m + 2))) =
            6 + -(Real.ofNat (3 * (m + 1) * (m + 2))) := by
          rw [Real.add_comm (Real.ofNat (3 * (m + 2) * (m + 3))) 6, Real.add_assoc 6, Real.add_neg_cancel, Real.add_zero]
        have hrhs : Real.ofNat (3 * (m + 1) * (m + 2)) + Real.ofNat (m + 3) * 6 + -(Real.ofNat (3 * (m + 2) * (m + 3))) + -(Real.ofNat (3 * (m + 1) * (m + 2))) =
            -(Real.ofNat (3 * (m + 2) * (m + 3))) + Real.ofNat (m + 3) * 6 := by
          rw [Real.add_comm (Real.ofNat (3 * (m + 1) * (m + 2))), Real.add_assoc (Real.ofNat (m + 3) * 6),
              Real.add_comm (Real.ofNat (3 * (m + 1) * (m + 2))), ← Real.add_assoc (Real.ofNat (m + 3) * 6),
              Real.add_assoc (Real.ofNat (m + 3) * 6 + -(Real.ofNat (3 * (m + 2) * (m + 3)))),
              Real.add_neg_cancel, Real.add_zero, Real.add_comm]
        rwa [hlhs, hrhs] at h1
      apply C.ext
      · change (6 + z.re) + -(Real.ofNat (3 * (m + 1) * (m + 2))) + (Real.ofNat (m + 2) * z.re - 0 * z.im) =
            -(Real.ofNat (3 * (m + 2) * (m + 3))) + (Real.ofNat (m + 3) * (z.re + 6) - 0 * (z.im + 0))
        rw [Real.zero_mul, Real.zero_mul, Real.sub_zero, Real.sub_zero, Real.mul_add,
            Real.ofNat_add (m + 2) 1, Real.ofNat_one, Real.add_mul, Real.one_mul]
        rw [Real.add_assoc 6 z.re, Real.add_comm z.re (-(Real.ofNat (3 * (m + 1) * (m + 2)))),
            ← Real.add_assoc 6, hre_id, Real.add_assoc (-(Real.ofNat (3 * (m + 2) * (m + 3)))),
            Real.add_assoc (-(Real.ofNat (3 * (m + 2) * (m + 3)))),
            Real.add_assoc (Real.ofNat (m + 3) * 6) z.re, Real.add_comm z.re (Real.ofNat (m + 2) * z.re),
            Real.add_comm (Real.ofNat (m + 3) * 6)]
        congr 1; rw [Real.ofNat_add (m + 2) 1, Real.ofNat_one]
      · change (0 + z.im) + 0 + (Real.ofNat (m + 2) * z.im + 0 * z.re) =
            0 + (Real.ofNat (m + 3) * (z.im + 0) + 0 * (z.re + 6))
        rw [Real.zero_add, Real.add_zero, Real.zero_mul, Real.zero_mul, Real.add_zero, Real.add_zero,
            Real.zero_add, Real.ofNat_add (m + 2) 1, Real.ofNat_one, Real.add_mul, Real.one_mul, Real.add_comm]
  -- Telescoping partial sum: for all N ≥ 1, sumC (fun m => phiPairTerm m (z+6) + cexp(6+z)*phiPairTerm m z) N = a (N - 1) + b N
  have htelescope : ∀ n : Nat,
      sumC (fun m => phiPairTerm m (z + 6) + cexp (6 + z) * phiPairTerm m z) (n + 1) = a n + b (n + 1) := fun n => by
    induction n with
    | zero =>
      change 0 + (phiPairTerm 0 (z + 6) + cexp (6 + z) * phiPairTerm 0 z) = a 0 + b 1
      rw [C.zero_add, hpair_eq 0, hstep0, C.sub_eq_add_neg, C.add_assoc (a 0), ← C.add_assoc (-b 0),
          C.add_comm (-b 0) (b 0), C.add_neg_cancel, C.zero_add]
    | succ k ih =>
      change sumC (fun m => phiPairTerm m (z + 6) + cexp (6 + z) * phiPairTerm m z) (k + 1) +
          (phiPairTerm (k + 1) (z + 6) + cexp (6 + z) * phiPairTerm (k + 1) z) = a (k + 1) + b (k + 2)
      rw [ih, hpair_eq (k + 1), hstepS k, C.sub_eq_add_neg]
      -- (a k + b (k+1)) + ((a (k+1) + -b (k+1)) + (-a k + b (k+2))) = a (k+1) + b (k+2)
      have hrearr : (a k + b (k + 1)) + ((a (k + 1) + -b (k + 1)) + (-a k + b (k + 2))) =
          ((a k + -a k) + (b (k + 1) + -b (k + 1))) + (a (k + 1) + b (k + 2)) := by
        have h4 : ∀ p q r s : C, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
          rw [C.add_assoc p, ← C.add_assoc q, C.add_comm q r, C.add_assoc r, ← C.add_assoc p]
        calc (a k + b (k + 1)) + ((a (k + 1) + -b (k + 1)) + (-a k + b (k + 2)))
            = (a k + b (k + 1)) + ((-a k + -b (k + 1)) + (a (k + 1) + b (k + 2))) := by
                congr 1
                rw [C.add_comm (a (k + 1)) (-b (k + 1)), C.add_comm (-b (k + 1) + a (k + 1)),
                    h4, C.add_comm (b (k + 2)) (a (k + 1))]
          _ = ((a k + b (k + 1)) + (-a k + -b (k + 1))) + (a (k + 1) + b (k + 2)) := (C.add_assoc _ _ _).symm
          _ = ((a k + -a k) + (b (k + 1) + -b (k + 1))) + (a (k + 1) + b (k + 2)) := by
              rw [h4 (a k) (b (k + 1)) (-a k) (-b (k + 1))]
      rw [hrearr, C.add_neg_cancel, C.add_neg_cancel, C.add_zero, C.zero_add]
  -- Now show TendstoC (fun N => sumC (fun m => phiPairTerm m (z+6) + cexp(6+z)*phiPairTerm m z) N) 0
  have hsum_zero : HasSumC (fun m => phiPairTerm m (z + 6) + cexp (6 + z) * phiPairTerm m z) 0 := fun ε hε => by
    obtain ⟨C1, hC1, hC1b⟩ := exists_phi_tail_bound (C.abs (z + 6)) (C.abs_nonneg (z + 6))
    have hab_le : ∀ m : Nat, C.abs (a m) ≤ C1 * Real.inv ((2 : Real) ^ m) ∧ C.abs (b m) ≤ C1 * Real.inv ((2 : Real) ^ m) := fun m => by
      constructor
      · dsimp only [a]; rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, altSign_abs, Real.one_mul, Real.abs_of_nonneg (rexp_pos _).1, cexp_abs_eq]
        have h1 : rexp (-(C.ofNat m * (z + 6))).re ≤ rexp (Real.ofNat (m + 1) * C.abs (z + 6)) := by
          apply rexp_le_rexp
          have hre : (-(C.ofNat m * (z + 6))).re = -(Real.ofNat m * (z + 6).re) := by
            change -(Real.ofNat m * (z + 6).re - 0 * (z + 6).im) = _; rw [Real.zero_mul, Real.sub_zero]
          rw [hre]
          have s1 : -(Real.ofNat m * (z + 6).re) ≤ Real.abs (-(Real.ofNat m * (z + 6).re)) := Real.le_abs_self _
          rw [Real.abs_neg, Real.abs_mul, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le m))] at s1
          exact Real.le_trans s1 (Real.le_trans (Real.mul_le_mul_of_nonneg_left (C.abs_re_le _) (Real.ofNat_le_ofNat (Nat.zero_le m)))
            (Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (Nat.le_succ m)) (C.abs_nonneg _)))
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_left h1 (rexp_pos _).1) (hC1b m)
      · dsimp only [b]; rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, altSign_abs, Real.one_mul, Real.abs_of_nonneg (rexp_pos _).1, cexp_abs_eq]
        have h1 : rexp (C.ofNat (m + 1) * (z + 6)).re ≤ rexp (Real.ofNat (m + 1) * C.abs (z + 6)) := by
          apply rexp_le_rexp
          have hre : (C.ofNat (m + 1) * (z + 6)).re = Real.ofNat (m + 1) * (z + 6).re := by
            change Real.ofNat (m + 1) * (z + 6).re - 0 * (z + 6).im = _; rw [Real.zero_mul, Real.sub_zero]
          rw [hre]
          exact Real.mul_le_mul_of_nonneg_left (Real.le_trans (Real.le_abs_self _) (C.abs_re_le _))
            (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_left h1 (rexp_pos _).1) (hC1b m)
    -- Pick M with (2 * C1 + 1) / ε < 2^M
    obtain ⟨M, hM⟩ := Real.archimedean ((2 * C1 + 1) / ε)
    refine ⟨M + 1, fun N hN => ?_⟩
    cases N with
    | zero => omega
    | succ k =>
      rw [htelescope k, C.sub_zero]
      have htri := Real.le_trans (C.abs_add_le (a k) (b (k + 1)))
        (Real.add_le_add (hab_le k).1 (hab_le (k + 1)).2)
      have h2le : Real.inv ((2 : Real) ^ (k + 1)) ≤ Real.inv ((2 : Real) ^ k) := by
        have hle : (2 : Real) ^ k ≤ (2 : Real) ^ (k + 1) := by
          change (2 : Real) ^ k ≤ (2 : Real) ^ k * 2
          have := Real.mul_le_mul_of_nonneg_left (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) (Real.pow_pos Real.two_pos k).1
          rw [Real.ofNat_one, Real.mul_one] at this; exact this
        have hp1 := Real.pow_pos Real.two_pos k
        have hp2 := Real.pow_pos Real.two_pos (k + 1)
        have hm := Real.mul_le_mul_of_nonneg_right hle (Real.mul_nonneg (Real.inv_pos hp1).1 (Real.inv_pos hp2).1)
        rw [← Real.mul_assoc ((2 : Real) ^ k), Real.mul_inv_cancel (fun h => hp1.2 h.symm), Real.one_mul,
            Real.mul_comm (Real.inv ((2 : Real) ^ k)), ← Real.mul_assoc ((2 : Real) ^ (k + 1)),
            Real.mul_inv_cancel (fun h => hp2.2 h.symm), Real.one_mul] at hm
        exact hm
      have hcomb := Real.le_trans htri (Real.add_le_add (Real.le_refl _) (Real.mul_le_mul_of_nonneg_left h2le hC1))
      have h2C : C1 * Real.inv ((2 : Real) ^ k) + C1 * Real.inv ((2 : Real) ^ k) = (2 * C1) * Real.inv ((2 : Real) ^ k) := by
        rw [← Real.add_mul, ← Real.one_add_one, Real.add_mul 1 1 C1, Real.one_mul]
      rw [h2C] at hcomb
      have hMk : M ≤ k := by omega
      have h2pow_mono : ∀ a b : Nat, a ≤ b → (2 : Real) ^ a ≤ (2 : Real) ^ b := fun a b hab => by
        induction hab with
        | refl => exact Real.le_refl _
        | @step j _ ih =>
          refine Real.le_trans ih ?_
          change (2 : Real) ^ j ≤ (2 : Real) ^ j * 2
          have := Real.mul_le_mul_of_nonneg_left (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) (Real.pow_pos Real.two_pos j).1
          rw [Real.ofNat_one, Real.mul_one] at this; exact this
      have h2k_ge : (2 * C1 + 1) / ε ≤ (2 : Real) ^ k := by
        have h1 : Real.ofNat M ≤ (2 : Real) ^ M := by
          have := Real.ofNat_le_ofNat (nat_le_two_pow M); rwa [Real.ofNat_pow] at this
        exact Real.le_trans hM (Real.le_trans h1 (h2pow_mono M k hMk))
      have hfin : (2 * C1) * Real.inv ((2 : Real) ^ k) ≤ ε := by
        have h1 := Real.mul_le_mul_of_nonneg_right h2k_ge (Real.mul_nonneg hε.1 (Real.inv_pos (Real.pow_pos Real.two_pos k)).1)
        have hlhs : (2 * C1 + 1) / ε * (ε * Real.inv ((2 : Real) ^ k)) = (2 * C1 + 1) * Real.inv ((2 : Real) ^ k) := by
          rw [Real.div_def, Real.mul_assoc (2 * C1 + 1), ← Real.mul_assoc (Real.inv ε),
              Real.mul_comm (Real.inv ε) ε, Real.mul_inv_cancel (fun h => hε.2 h.symm), Real.one_mul]
        have hrhs : (2 : Real) ^ k * (ε * Real.inv ((2 : Real) ^ k)) = ε := by
          rw [Real.mul_comm ε, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => (Real.pow_pos Real.two_pos k).2 h.symm), Real.one_mul]
        rw [hlhs, hrhs] at h1
        have h2C_le : 2 * C1 ≤ 2 * C1 + 1 := by
          have := Real.add_le_add_right Real.zero_lt_one.1 (2 * C1); rw [Real.zero_add, Real.add_comm 1] at this; exact this
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h2C_le (Real.inv_pos (Real.pow_pos Real.two_pos k)).1) h1
      exact Real.le_trans hcomb hfin
  -- By uniqueness of sums: Phi(z+6) + cexp(6+z) * Phi(z) = 0
  have hsum_val : HasSumC (fun m => phiPairTerm m (z + 6) + cexp (6 + z) * phiPairTerm m z) (Phi (z + 6) + cexp (6 + z) * Phi z) :=
    HasSumC.add (Phi_hasSum (z + 6)) (HasSumC.mul_left (cexp (6 + z)) (Phi_hasSum z))
  have heq0 : Phi (z + 6) + cexp (6 + z) * Phi z = 0 := TendstoC.unique hsum_val hsum_zero
  have h1 := congrArg (· + -(cexp (6 + z) * Phi z)) heq0
  rw [C.add_assoc, C.add_neg_cancel, C.add_zero, C.zero_add] at h1
  exact h1

theorem Phi_three_abs_ge : (5 : Real) ≤ C.abs (Phi 3) := by
  -- Show (Phi 3).re ≤ -5 by bounding partial sums for N ≥ 2
  have hre_le : (Phi 3).re ≤ -(5 : Real) := by
    exact Classical.byContradiction fun hnot => by
      have hlt : -(5 : Real) < (Phi 3).re := Real.lt_of_not_le hnot
      have hε : (0 : Real) < (Phi 3).re + 5 := by
        have := Real.sub_pos_of_lt hlt
        rwa [Real.sub_eq_add_neg, Real.neg_neg] at this
      have hε2 := Real.div_pos hε Real.two_pos
      obtain ⟨N0, hN0⟩ := Phi_hasSum 3 _ hε2
      let N := max N0 2
      have hN_ge : N0 ≤ N := Nat.le_max_left _ _
      have hN_2 : 2 ≤ N := Nat.le_max_right _ _
      have hclose := hN0 N hN_ge
      -- Bound (sumC (fun m => phiPairTerm m 3) N).re ≤ -5
      have hpart_le : (sumC (fun m => phiPairTerm m 3) N).re ≤ -(5 : Real) := by
        have h0_re : (phiPairTerm 0 3).re ≤ -(7 : Real) := by
          unfold phiPairTerm
          have h0s : altSign 0 = 1 := rfl
          have h30 : Real.ofNat (3 * 0 * (0 + 1)) = 0 := rfl
          rw [h0s, h30, Real.neg_zero, rexp_zero, Real.one_mul]
          have hc1 : C.ofReal 1 = 1 := rfl
          have h03 : C.ofNat 0 * (3 : C) = 0 := by change 0 * (3 : C) = 0; rw [C.zero_mul]
          have h13 : C.ofNat 1 * (3 : C) = 3 := by change 1 * (3 : C) = 3; rw [C.one_mul]
          rw [hc1, C.one_mul, h03, C.neg_zero, cexp_zero, h13]
          have hcexp3 : cexp (3 : C) = C.ofReal (rexp 3) := cexp_ofReal 3
          rw [hcexp3, C.re_sub]
          change (1 : Real) - rexp 3 ≤ -(7 : Real)
          have h1 := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg rexp_three_ge_eight)
          have h18 : (1 : Real) + -(8 : Real) = -(7 : Real) := by
            have h8 : (8 : Real) = 1 + 7 := Real.ofNat_add 1 7
            rw [h8, Real.neg_add, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
          rwa [← Real.sub_eq_add_neg, h18] at h1
        have h1_re : (phiPairTerm 1 3).re ≤ 1 := by
          unfold phiPairTerm
          have h1s : altSign 1 = -1 := rfl
          have h31 : Real.ofNat (3 * 1 * (1 + 1)) = 6 := rfl
          rw [h1s, h31, Real.neg_mul, Real.one_mul]
          have h13 : C.ofNat 1 * (3 : C) = C.ofReal 3 := by
            change 1 * C.ofReal 3 = C.ofReal 3; rw [C.one_mul]
          have h23 : C.ofNat 2 * (3 : C) = C.ofReal 6 :=
            C.ext (by change (2 : Real) * 3 - 0 * 0 = 6; rw [Real.mul_zero, Real.sub_zero]; exact (Real.ofNat_mul 2 3).symm)
                  (by change (2 : Real) * 0 + 0 * 3 = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
          have hneg3 : -(C.ofReal 3) = C.ofReal (-(3 : Real)) :=
            C.ext rfl (by change -(0 : Real) = 0; rw [Real.neg_zero])
          rw [h13, hneg3, h23, cexp_ofReal, cexp_ofReal]
          have hsub : C.ofReal (rexp (-(3 : Real))) - C.ofReal (rexp 6) = C.ofReal (rexp (-(3 : Real)) - rexp 6) :=
            C.ext rfl (by change (0 : Real) - 0 = 0; rw [Real.sub_zero])
          rw [hsub]
          have hmul_re : (C.ofReal (-(rexp (-(6 : Real)))) * C.ofReal (rexp (-(3 : Real)) - rexp 6)).re =
              -(rexp (-(6 : Real))) * (rexp (-(3 : Real)) - rexp 6) := by
            change -(rexp (-(6 : Real))) * (rexp (-(3 : Real)) - rexp 6) - 0 * 0 = _
            rw [Real.mul_zero, Real.sub_zero]
          rw [hmul_re, Real.sub_eq_add_neg, Real.mul_add, Real.neg_mul, Real.mul_neg, Real.neg_mul, Real.neg_neg,
              ← rexp_add (-(6 : Real)) 6, Real.add_comm (-(6 : Real)) 6, Real.add_neg_cancel, rexp_zero]
          have hneg_le : -(rexp (-(6 : Real)) * rexp (-(3 : Real))) ≤ 0 := by
            have := Real.neg_le_neg (Real.mul_nonneg (rexp_pos (-(6 : Real))).1 (rexp_pos (-(3 : Real))).1)
            rwa [Real.neg_zero] at this
          have h := Real.add_le_add_right hneg_le 1
          rwa [Real.zero_add] at h
        have htail_term : ∀ m : Nat, 2 ≤ m → C.abs (phiPairTerm m 3) ≤ ((1 : Real) / 2) * Real.inv ((2 : Real) ^ m) := fun m hm => by
          have h1 := phiPairTerm_abs_le m 3
          have h3abs : C.abs (3 : C) = 3 := by
            change C.abs (C.ofReal (Real.ofNat 3)) = Real.ofNat 3
            rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (show 0 ≤ 3 by omega))]
          rw [h3abs, Real.mul_assoc 2, ← rexp_add] at h1
          have hexp_le : -(Real.ofNat (3 * m * (m + 1))) + Real.ofNat (m + 1) * 3 ≤ -(Real.ofNat (m + 2)) := by
            have hnat : (m + 1) * 3 + (m + 2) ≤ 3 * m * (m + 1) := by
              have h1 : 6 * (m + 1) ≤ 3 * m * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
              omega
            have hr := Real.ofNat_le_ofNat hnat
            rw [Real.ofNat_add, Real.ofNat_mul (m + 1) 3] at hr
            have hsub := Real.add_le_add_right (Real.add_le_add_right hr (-(Real.ofNat (3 * m * (m + 1))))) (-(Real.ofNat (m + 2)))
            have hlhs : Real.ofNat (m + 1) * Real.ofNat 3 + Real.ofNat (m + 2) + -(Real.ofNat (3 * m * (m + 1))) + -(Real.ofNat (m + 2)) =
                -(Real.ofNat (3 * m * (m + 1))) + Real.ofNat (m + 1) * Real.ofNat 3 := by
              rw [Real.add_assoc (Real.ofNat (m + 1) * Real.ofNat 3), Real.add_comm (Real.ofNat (m + 2)),
                  ← Real.add_assoc (Real.ofNat (m + 1) * Real.ofNat 3),
                  Real.add_assoc (Real.ofNat (m + 1) * Real.ofNat 3 + -(Real.ofNat (3 * m * (m + 1)))),
                  Real.add_neg_cancel, Real.add_zero, Real.add_comm]
            have hrhs : Real.ofNat (3 * m * (m + 1)) + -(Real.ofNat (3 * m * (m + 1))) + -(Real.ofNat (m + 2)) =
                -(Real.ofNat (m + 2)) := by
              rw [Real.add_neg_cancel, Real.zero_add]
            rwa [hlhs, hrhs] at hsub
          have h2le : rexp (-(Real.ofNat (m + 2))) ≤ Real.inv ((2 : Real) ^ (m + 2)) := by
            rw [rexp_neg]
            have h2m : (2 : Real) ^ (m + 2) ≤ rexp (Real.ofNat (m + 2)) := by
              have hm1 : Real.ofNat (m + 2) = Real.ofNat (m + 2) * 1 := (Real.mul_one _).symm
              rw [hm1, rexp_nat_mul]
              exact Real.pow_le_pow_left Real.two_pos.1 rexp_one_ge_two (m + 2)
            have hp := Real.pow_pos Real.two_pos (m + 2)
            have h := Real.mul_le_mul_of_nonneg_right h2m (Real.mul_nonneg (Real.inv_pos hp).1 (Real.inv_pos (rexp_pos (Real.ofNat (m + 2)))).1)
            rw [← Real.mul_assoc ((2 : Real) ^ (m + 2)), Real.mul_inv_cancel (fun h => hp.2 h.symm), Real.one_mul,
                Real.mul_comm (Real.inv ((2 : Real) ^ (m + 2))), ← Real.mul_assoc (rexp (Real.ofNat (m + 2))),
                Real.mul_inv_cancel (fun h => (rexp_pos (Real.ofNat (m + 2))).2 h.symm), Real.one_mul] at h
            exact h
          have hmul2 : 2 * Real.inv ((2 : Real) ^ (m + 2)) = ((1 : Real) / 2) * Real.inv ((2 : Real) ^ m) := by
            have hp := Real.pow_pos Real.two_pos m
            have hp2 := Real.pow_pos Real.two_pos (m + 2)
            have hpow : (2 : Real) ^ (m + 2) = (2 : Real) ^ m * (2 * 2) := by
              change (2 : Real) ^ m * 2 * 2 = _; rw [Real.mul_assoc]
            have hne2 : (2 : Real) ≠ 0 := fun h => Real.two_pos.2 h.symm
            have hne_m : (2 : Real) ^ m ≠ 0 := fun h => hp.2 h.symm
            have hne_m2 : (2 : Real) ^ (m + 2) ≠ 0 := fun h => hp2.2 h.symm
            rw [Real.div_def, Real.one_mul]
            have h1 : (2 : Real) ^ (m + 2) * (Real.inv 2 * Real.inv ((2 : Real) ^ m)) = 2 := by
              rw [hpow, Real.mul_assoc ((2 : Real) ^ m), Real.mul_comm (2 * 2), ← Real.mul_assoc ((2 : Real) ^ m),
                  Real.mul_comm (Real.inv 2) (Real.inv ((2 : Real) ^ m)),
                  ← Real.mul_assoc ((2 : Real) ^ m) (Real.inv ((2 : Real) ^ m)),
                  Real.mul_inv_cancel hne_m, Real.one_mul,
                  ← Real.mul_assoc (Real.inv 2) 2 2, Real.mul_comm (Real.inv 2) 2, Real.mul_inv_cancel hne2, Real.one_mul]
            calc 2 * Real.inv ((2 : Real) ^ (m + 2))
                = ((2 : Real) ^ (m + 2) * (Real.inv 2 * Real.inv ((2 : Real) ^ m))) * Real.inv ((2 : Real) ^ (m + 2)) := by rw [h1]
              _ = (Real.inv 2 * Real.inv ((2 : Real) ^ m)) * ((2 : Real) ^ (m + 2) * Real.inv ((2 : Real) ^ (m + 2))) := by
                  rw [Real.mul_comm ((2 : Real) ^ (m + 2)), Real.mul_assoc]
              _ = (Real.inv 2 * Real.inv ((2 : Real) ^ m)) * 1 := by rw [Real.mul_inv_cancel hne_m2]
              _ = Real.inv 2 * Real.inv ((2 : Real) ^ m) := Real.mul_one _
          exact Real.le_trans h1 (Real.le_trans (Real.mul_le_mul_of_nonneg_left (Real.le_trans (rexp_le_rexp hexp_le) h2le) Real.two_pos.1)
            (by rw [hmul2]; exact Real.le_refl _))
        -- Induction on N ≥ 2: (sumC (phiPairTerm · 3) N).re ≤ -6 + (1/2) * sumR (2^{-m}) N
        have hsum_re : ∀ n : Nat, 2 ≤ n →
            (sumC (fun m => phiPairTerm m 3) n).re ≤ -(6 : Real) + ((1 : Real) / 2) * sumR (fun m => Real.inv ((2 : Real) ^ m)) n := fun n hn => by
          induction hn with
          | refl =>
            change (0 + phiPairTerm 0 3 + phiPairTerm 1 3).re ≤ -(6 : Real) + ((1 : Real) / 2) * (0 + Real.inv 1 + Real.inv (1 * 2))
            rw [C.zero_add, C.re_add]
            have h6 : -(7 : Real) + 1 = -(6 : Real) := by
              have h7 : (7 : Real) = 1 + 6 := Real.ofNat_add 1 6
              rw [h7, Real.neg_add, Real.add_comm (-(1 : Real)), Real.add_assoc, Real.add_comm (-(1 : Real)), Real.add_neg_cancel, Real.add_zero]
            have h01 : (phiPairTerm 0 3).re + (phiPairTerm 1 3).re ≤ -(6 : Real) := by
              have := Real.add_le_add h0_re h1_re; rwa [h6] at this
            have hnn : (0 : Real) ≤ ((1 : Real) / 2) * (0 + Real.inv 1 + Real.inv (1 * 2)) := by
              apply Real.mul_nonneg (Real.div_pos Real.zero_lt_one Real.two_pos).1
              rw [Real.zero_add, ← Real.zero_add (0 : Real)]
              exact Real.add_le_add (Real.inv_pos Real.zero_lt_one).1 (Real.inv_pos (by rw [Real.one_mul]; exact Real.two_pos)).1
            have := Real.add_le_add h01 hnn; rwa [Real.add_zero] at this
          | @step k hk ih =>
            change (sumC (fun m => phiPairTerm m 3) k + phiPairTerm k 3).re ≤
                -(6 : Real) + ((1 : Real) / 2) * (sumR (fun m => Real.inv ((2 : Real) ^ m)) k + Real.inv ((2 : Real) ^ k))
            rw [C.re_add, Real.mul_add, ← Real.add_assoc]
            exact Real.add_le_add ih (Real.le_trans (Real.le_trans (Real.le_abs_self _) (C.abs_re_le _)) (htail_term k hk))
        have h1 := hsum_re N hN_2
        have h2 := Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) (Real.div_pos Real.zero_lt_one Real.two_pos).1
        have h122 : ((1 : Real) / 2) * 2 = 1 := by
          rw [Real.div_def, Real.one_mul, Real.mul_comm, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
        rw [h122] at h2
        have h61 : -(6 : Real) + 1 = -(5 : Real) := by
          have h6 : (6 : Real) = 1 + 5 := Real.ofNat_add 1 5
          rw [h6, Real.neg_add, Real.add_comm (-(1 : Real)), Real.add_assoc, Real.add_comm (-(1 : Real)), Real.add_neg_cancel, Real.add_zero]
        have h3 := Real.add_le_add (Real.le_refl (-(6 : Real))) h2
        rw [h61] at h3
        exact Real.le_trans h1 h3
      -- Contradict hclose: |(sumC N - Phi 3).re| ≤ C.abs (sumC N - Phi 3) ≤ ε / 2
      have hre_diff : (Phi 3).re - (sumC (fun m => phiPairTerm m 3) N).re ≤ ((Phi 3).re + 5) / 2 := by
        have h1 : (Phi 3).re - (sumC (fun m => phiPairTerm m 3) N).re ≤ Real.abs ((sumC (fun m => phiPairTerm m 3) N - Phi 3).re) := by
          rw [C.re_sub, Real.abs_sub_comm]; exact Real.le_abs_self _
        exact Real.le_trans h1 (Real.le_trans (C.abs_re_le _) hclose)
      have hge : (Phi 3).re + 5 ≤ (Phi 3).re - (sumC (fun m => phiPairTerm m 3) N).re := by
        rw [Real.sub_eq_add_neg]
        have hneg := Real.neg_le_neg hpart_le; rw [Real.neg_neg] at hneg
        exact Real.add_le_add (Real.le_refl _) hneg
      have hbad := Real.le_trans hge hre_diff
      have hhalf : ((Phi 3).re + 5) / 2 < (Phi 3).re + 5 := by
        have := Real.add_lt_add_right hε2 (((Phi 3).re + 5) / 2)
        rwa [Real.zero_add, Real.half_add_half] at this
      exact Real.not_le_of_lt hhalf hbad
  have hneg := Real.neg_le_neg hre_le; rw [Real.neg_neg] at hneg
  exact Real.le_trans hneg (Real.le_trans (by rw [← Real.abs_neg]; exact Real.le_abs_self _) (C.abs_re_le (Phi 3)))

theorem Phi_three_add_six_k (k : Nat) :
    C.abs (Phi (C.ofReal (3 + Real.ofNat (6 * k)))) =
      rexp (Real.ofNat (3 * k * k + 6 * k)) * C.abs (Phi 3) := by
  induction k with
  | zero =>
    have h0 : 3 + Real.ofNat (6 * 0) = 3 := by change (3 : Real) + 0 = 3; rw [Real.add_zero]
    have h0' : Real.ofNat (3 * 0 * 0 + 6 * 0) = 0 := rfl
    rw [h0, h0', rexp_zero, Real.one_mul]; rfl
  | succ m ih =>
    have harg : C.ofReal (3 + Real.ofNat (6 * (m + 1))) = C.ofReal (3 + Real.ofNat (6 * m)) + 6 := by
      apply C.ext
      · change 3 + Real.ofNat (6 * (m + 1)) = 3 + Real.ofNat (6 * m) + 6
        have hnat : 6 * (m + 1) = 6 * m + 6 := by omega
        rw [hnat, Real.ofNat_add, Real.add_assoc]; rfl
      · change (0 : Real) = 0 + 0; rw [Real.add_zero]
    rw [harg, Phi_shift_six, C.abs_neg, C.abs_mul, ih, cexp_abs_eq]
    have hre : (6 + C.ofReal (3 + Real.ofNat (6 * m))).re = Real.ofNat (9 + 6 * m) := by
      change (6 : Real) + (3 + Real.ofNat (6 * m)) = _
      have h9 : Real.ofNat 9 = 6 + 3 := Real.ofNat_add 6 3
      rw [Real.ofNat_add 9 (6 * m), h9, Real.add_assoc]
    rw [hre, ← Real.mul_assoc, ← rexp_add]
    congr 2
    rw [← Real.ofNat_add]
    congr 1; grind

/-! ### Section 5B: Power Series F(z) = Φ(z)/z, F(0) ≠ 0, |F'| Bound, and Unbounded Index -/

theorem cexp_hasSum (z : C) : HasSumC (fun k => cexpCoeff k * z ^ k) (cexp z) := by
  have h := powerSeriesDeriv_hasSum cexpCoeff_entire 0 z
  have hfun : (fun k => C.ofNat (descFact k 0) * cexpCoeff (k + 0) * z ^ k) = (fun k => cexpCoeff k * z ^ k) := by
    funext k
    have hdf : C.ofNat (descFact k 0) = 1 := rfl
    rw [hdf, C.one_mul]; rfl
  rwa [hfun] at h

theorem pow_div_fact_le_rexp {x : Real} (hx : (0 : Real) ≤ x) (n : Nat) :
    x ^ n * Real.inv (factReal n) ≤ rexp x := by
  -- Every partial sum sumC (cexpTerm (ofReal x)) N has real part ≥ x^n / n! for N > n
  have hterm_re : ∀ k : Nat, (cexpCoeff k * (C.ofReal x) ^ k).re = x ^ k * Real.inv (factReal k) := fun k => by
    have hpow : (C.ofReal x) ^ k = C.ofReal (x ^ k) := by
      induction k with
      | zero => rfl
      | succ j ih =>
        change (C.ofReal x) ^ j * C.ofReal x = C.ofReal (x ^ j * x)
        rw [ih]; exact C.ext (by change x ^ j * x - 0 * 0 = x ^ j * x; rw [Real.mul_zero, Real.sub_zero])
                             (by change x ^ j * 0 + 0 * x = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
    rw [hpow]; unfold cexpCoeff
    change Real.inv (factReal k) * x ^ k - 0 * 0 = x ^ k * Real.inv (factReal k)
    rw [Real.mul_zero, Real.sub_zero, Real.mul_comm]
  have hterm_nn : ∀ k : Nat, (0 : Real) ≤ (cexpCoeff k * (C.ofReal x) ^ k).re := fun k => by
    rw [hterm_re k]; exact Real.mul_nonneg (Real.pow_nonneg hx k) (Real.inv_pos (factReal_pos k)).1
  have hsum_re : ∀ N : Nat, (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re =
      sumR (fun k => (cexpCoeff k * (C.ofReal x) ^ k).re) N := fun N => by
    induction N with
    | zero => rfl
    | succ m ih => change (sumC _ m + _).re = sumR _ m + _; rw [C.re_add, ih]
  exact Classical.byContradiction fun hnot => by
    have hlt : rexp x < x ^ n * Real.inv (factReal n) := Real.lt_of_not_le hnot
    have hε : (0 : Real) < x ^ n * Real.inv (factReal n) - rexp x := Real.sub_pos_of_lt hlt
    have hε2 := Real.div_pos hε Real.two_pos
    obtain ⟨N0, hN0⟩ := cexp_hasSum (C.ofReal x) _ hε2
    let N := max N0 (n + 1)
    have hclose := hN0 N (Nat.le_max_left _ _)
    have hge : x ^ n * Real.inv (factReal n) ≤ (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re := by
      rw [hsum_re N, ← hterm_re n]
      exact sumR_term_le hterm_nn (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right _ _))
    have hre_diff : (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re - rexp x ≤ (x ^ n * Real.inv (factReal n) - rexp x) / 2 := by
      have h1 : (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re - rexp x ≤
          Real.abs ((sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N - cexp (C.ofReal x)).re) := by
        rw [C.re_sub, cexp_ofReal]; exact Real.le_abs_self _
      exact Real.le_trans h1 (Real.le_trans (C.abs_re_le _) hclose)
    have hge2 : x ^ n * Real.inv (factReal n) - rexp x ≤ (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re - rexp x :=
      Real.add_le_add_right hge (-rexp x)
    have hbad := Real.le_trans hge2 hre_diff
    have hhalf : (x ^ n * Real.inv (factReal n) - rexp x) / 2 < x ^ n * Real.inv (factReal n) - rexp x := by
      have := Real.add_lt_add_right hε2 ((x ^ n * Real.inv (factReal n) - rexp x) / 2)
      rwa [Real.zero_add, Real.half_add_half] at this
    exact Real.not_le_of_lt hhalf hbad

noncomputable def F_coeff_term (k m : Nat) : C :=
  C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.inv (factReal (k + 1))) *
    ((-(C.ofNat m)) ^ (k + 1) - (C.ofNat (m + 1)) ^ (k + 1))

theorem F_coeff_term_abs_mul_pow_le (k m : Nat) {R : Real} (hR : (0 : Real) ≤ R) :
    C.abs (F_coeff_term k m) * R ^ k ≤
      2 * rexp (-(Real.ofNat (3 * m * (m + 1)))) * rexp (Real.ofNat (m + 1) * (R + 1)) := by
  unfold F_coeff_term
  rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, Real.abs_mul, altSign_abs, Real.one_mul,
      Real.abs_of_nonneg (rexp_pos _).1, Real.abs_of_nonneg (Real.inv_pos (factReal_pos (k + 1))).1]
  have hdiff_le : C.abs ((-(C.ofNat m)) ^ (k + 1) - (C.ofNat (m + 1)) ^ (k + 1)) ≤ 2 * (Real.ofNat (m + 1)) ^ (k + 1) := by
    rw [C.sub_eq_add_neg]
    have h1 : C.abs ((-(C.ofNat m)) ^ (k + 1)) ≤ (Real.ofNat (m + 1)) ^ (k + 1) := by
      rw [C.abs_pow, C.abs_neg]
      have hm : C.abs (C.ofNat m) = Real.ofNat m := by
        unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le m))]
      rw [hm]
      exact Real.pow_le_pow_left (Real.ofNat_le_ofNat (Nat.zero_le m)) (Real.ofNat_le_ofNat (Nat.le_succ m)) (k + 1)
    have h2 : C.abs (-((C.ofNat (m + 1)) ^ (k + 1))) ≤ (Real.ofNat (m + 1)) ^ (k + 1) := by
      rw [C.abs_neg, C.abs_pow]
      have hm1 : C.abs (C.ofNat (m + 1)) = Real.ofNat (m + 1) := by
        unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))]
      rw [hm1]; exact Real.le_refl _
    have htri := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add h1 h2)
    have h2eq : (Real.ofNat (m + 1)) ^ (k + 1) + (Real.ofNat (m + 1)) ^ (k + 1) = 2 * (Real.ofNat (m + 1)) ^ (k + 1) := by
      rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
    rwa [h2eq] at htri
  have hR_le : R ^ k ≤ (R + 1) ^ (k + 1) := by
    have hR1 : R ≤ R + 1 := by
      have := Real.add_le_add_right Real.zero_lt_one.1 R; rw [Real.zero_add, Real.add_comm 1] at this; exact this
    have h1_le : (1 : Real) ≤ R + 1 := by
      have := Real.add_le_add_right hR 1; rwa [Real.zero_add] at this
    have s1 := Real.pow_le_pow_left hR hR1 k
    have s2 : (R + 1) ^ k ≤ (R + 1) ^ (k + 1) := by
      change (R + 1) ^ k ≤ (R + 1) ^ k * (R + 1)
      have := Real.mul_le_mul_of_nonneg_left h1_le (Real.pow_nonneg (Real.le_trans hR hR1) k)
      rwa [Real.mul_one] at this
    exact Real.le_trans s1 s2
  have h1 := Real.mul_le_mul_of_nonneg_right
    (Real.mul_le_mul_of_nonneg_left hdiff_le (Real.mul_nonneg (rexp_pos (-(Real.ofNat (3 * m * (m + 1))))).1 (Real.inv_pos (factReal_pos (k + 1))).1))
    (Real.pow_nonneg hR k)
  have h2 := Real.mul_le_mul_of_nonneg_left hR_le
    (Real.mul_nonneg (Real.mul_nonneg (rexp_pos (-(Real.ofNat (3 * m * (m + 1))))).1 (Real.inv_pos (factReal_pos (k + 1))).1)
      (Real.mul_nonneg Real.two_pos.1 (Real.pow_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (m + 1))) (k + 1))))
  have hcomb := Real.le_trans h1 h2
  have hrearr : rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.inv (factReal (k + 1)) *
      (2 * (Real.ofNat (m + 1)) ^ (k + 1)) * (R + 1) ^ (k + 1) =
      2 * rexp (-(Real.ofNat (3 * m * (m + 1)))) *
        ((Real.ofNat (m + 1) * (R + 1)) ^ (k + 1) * Real.inv (factReal (k + 1))) := by
    have hpow_mul : ∀ n : Nat, (Real.ofNat (m + 1) * (R + 1)) ^ n = (Real.ofNat (m + 1)) ^ n * (R + 1) ^ n := fun n => by
      induction n with
      | zero => change (1 : Real) = 1 * 1; rw [Real.one_mul]
      | succ j ih =>
        change (Real.ofNat (m + 1) * (R + 1)) ^ j * (Real.ofNat (m + 1) * (R + 1)) =
            ((Real.ofNat (m + 1)) ^ j * Real.ofNat (m + 1)) * ((R + 1) ^ j * (R + 1))
        rw [ih, Real.mul_assoc ((Real.ofNat (m + 1)) ^ j), ← Real.mul_assoc ((R + 1) ^ j),
            Real.mul_comm ((R + 1) ^ j) (Real.ofNat (m + 1)), Real.mul_assoc (Real.ofNat (m + 1)),
            ← Real.mul_assoc ((Real.ofNat (m + 1)) ^ j)]
    rw [hpow_mul (k + 1)]
    calc rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.inv (factReal (k + 1)) *
          (2 * (Real.ofNat (m + 1)) ^ (k + 1)) * (R + 1) ^ (k + 1)
        = (rexp (-(Real.ofNat (3 * m * (m + 1)))) * 2) *
          (Real.inv (factReal (k + 1)) * (Real.ofNat (m + 1)) ^ (k + 1)) * (R + 1) ^ (k + 1) := by
            congr 1; rw [Real.mul_assoc (rexp _), ← Real.mul_assoc (Real.inv _), Real.mul_comm (Real.inv _) 2,
                         Real.mul_assoc 2, ← Real.mul_assoc (rexp _)]
      _ = (2 * rexp (-(Real.ofNat (3 * m * (m + 1))))) *
          ((Real.ofNat (m + 1)) ^ (k + 1) * (R + 1) ^ (k + 1) * Real.inv (factReal (k + 1))) := by
            rw [Real.mul_comm (rexp _) 2, Real.mul_assoc (2 * rexp _),
                Real.mul_comm (Real.inv (factReal (k + 1))) ((Real.ofNat (m + 1)) ^ (k + 1)),
                Real.mul_assoc ((Real.ofNat (m + 1)) ^ (k + 1)),
                Real.mul_comm (Real.inv (factReal (k + 1))) ((R + 1) ^ (k + 1)),
                ← Real.mul_assoc ((Real.ofNat (m + 1)) ^ (k + 1))]
  rw [hrearr] at hcomb
  have hnn_arg : (0 : Real) ≤ Real.ofNat (m + 1) * (R + 1) :=
    Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))
      (Real.le_trans hR (by have := Real.add_le_add_right Real.zero_lt_one.1 R; rw [Real.zero_add, Real.add_comm 1] at this; exact this))
  have hexp := pow_div_fact_le_rexp hnn_arg (k + 1)
  exact Real.le_trans hcomb (Real.mul_le_mul_of_nonneg_left hexp (Real.mul_nonneg Real.two_pos.1 (rexp_pos _).1))

theorem exists_F_coeff_sum (k : Nat) : ∃ a : C, HasSumC (F_coeff_term k) a := by
  obtain ⟨C1, hC1, hC1b⟩ := exists_phi_tail_bound 2 Real.two_pos.1
  obtain ⟨S, hS, _⟩ := @exists_hasSumC_of_bounded (F_coeff_term k) (2 * C1 * 2) (fun N => by
    have hle : ∀ m : Nat, C.abs (F_coeff_term k m) ≤ (2 * C1) * Real.inv ((2 : Real) ^ m) := fun m => by
      have s1 := F_coeff_term_abs_mul_pow_le k m Real.zero_lt_one.1
      rw [Real.one_pow, Real.mul_one, Real.one_add_one, Real.mul_assoc 2] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left (hC1b m) Real.two_pos.1
      rw [← Real.mul_assoc 2 C1] at s2
      exact Real.le_trans s1 s2
    exact Real.le_trans (sumR_le_sumR hle N) (by
      rw [sumR_mul_left]
      exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) (Real.mul_nonneg Real.two_pos.1 hC1)))
  exact ⟨S, hS⟩

noncomputable def F_coeff (k : Nat) : C := Classical.choose (exists_F_coeff_sum k)

theorem F_coeff_hasSum (k : Nat) : HasSumC (F_coeff_term k) (F_coeff k) :=
  Classical.choose_spec (exists_F_coeff_sum k)

theorem F_coeff_entire : EntireCoeff F_coeff := fun R hR => by
  have hR1 : (0 : Real) ≤ R + 1 := Real.le_trans hR.1 (by
    have := Real.add_le_add_right Real.zero_lt_one.1 R; rw [Real.zero_add, Real.add_comm 1] at this; exact this)
  obtain ⟨C1, hC1, hC1b⟩ := exists_phi_tail_bound (R + 1) hR1
  refine ⟨2 * C1 * 2, Real.mul_nonneg (Real.mul_nonneg Real.two_pos.1 hC1) Real.two_pos.1, fun k => ?_⟩
  -- Bound |F_coeff k| * R^k = |F_coeff k * C.ofReal (R^k)| using HasSumC
  have hsum_rk : HasSumC (fun m => C.ofReal (R ^ k) * F_coeff_term k m) (C.ofReal (R ^ k) * F_coeff k) :=
    HasSumC.mul_left (C.ofReal (R ^ k)) (F_coeff_hasSum k)
  obtain ⟨S, hS, hS_le⟩ := @exists_hasSumC_of_bounded (fun m => C.ofReal (R ^ k) * F_coeff_term k m) (2 * C1 * 2) (fun N => by
    have hle : ∀ m : Nat, C.abs (C.ofReal (R ^ k) * F_coeff_term k m) ≤ (2 * C1) * Real.inv ((2 : Real) ^ m) := fun m => by
      rw [C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg (Real.pow_nonneg hR.1 k), Real.mul_comm]
      have s1 := F_coeff_term_abs_mul_pow_le k m hR.1
      rw [Real.mul_assoc 2] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left (hC1b m) Real.two_pos.1
      rw [← Real.mul_assoc 2 C1] at s2
      exact Real.le_trans s1 s2
    exact Real.le_trans (sumR_le_sumR hle N) (by
      rw [sumR_mul_left]
      exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) (Real.mul_nonneg Real.two_pos.1 hC1)))
  have hSeq := TendstoC.unique hS hsum_rk
  rw [hSeq, C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg (Real.pow_nonneg hR.1 k), Real.mul_comm] at hS_le
  exact hS_le

noncomputable def F_entire : Entire := powerSeriesEntire F_coeff F_coeff_entire

/-! ### Fubini's Theorem for Absolutely Convergent Double Sums in C -/

theorem sumC_swap (A : Nat → Nat → C) (M K : Nat) :
    sumC (fun m => sumC (fun k => A m k) K) M = sumC (fun k => sumC (fun m => A m k) M) K := by
  induction M with
  | zero =>
    change 0 = sumC (fun _ => 0) K
    induction K with
    | zero => rfl
    | succ j ih => change 0 = sumC (fun _ => 0) j + 0; rw [← ih, C.add_zero]
  | succ m ih =>
    change sumC (fun i => sumC (fun k => A i k) K) m + sumC (fun k => A m k) K =
        sumC (fun k => sumC (fun i => A i k) m + A m k) K
    rw [ih, sumC_add]

theorem fubini_double_sumC {A : Nat → Nat → C} {B : Nat → Nat → Real}
    {row col : Nat → C} {S_row S_col : C} {rowB : Nat → Real}
    (hAB : ∀ m k : Nat, C.abs (A m k) ≤ B m k)
    (hrow : ∀ m : Nat, HasSumC (A m) (row m))
    (hS_row : HasSumC row S_row)
    (hcol : ∀ k : Nat, HasSumC (fun m => A m k) (col k))
    (hS_col : HasSumC col S_col)
    (hrowB_bnd : ∀ m K : Nat, sumR (B m) K ≤ rowB m)
    (hrowB_tail : ∀ ε : Real, (0 : Real) < ε → ∃ M : Nat, ∀ N : Nat, M ≤ N →
      sumR rowB N - sumR rowB M ≤ ε) :
    S_row = S_col := by
  have hsumC_sub_le : ∀ (f g : Nat → C) (d : Real), (0 : Real) ≤ d →
      ∀ n : Nat, (∀ i : Nat, i < n → C.abs (f i - g i) ≤ d) →
        C.abs (sumC f n - sumC g n) ≤ Real.ofNat n * d := fun f g d hd n hfg => by
    induction n with
    | zero =>
      change C.abs (0 - 0) ≤ 0 * d
      rw [C.sub_zero, C.abs_zero, Real.zero_mul]; exact Real.le_refl 0
    | succ j ih =>
      have hdiff : sumC f (j + 1) - sumC g (j + 1) = (sumC f j - sumC g j) + (f j - g j) := by
        change (sumC f j + f j) - (sumC g j + g j) = _
        have hneg : -(sumC g j + g j) = -sumC g j + -g j := C.ext (Real.neg_add _ _) (Real.neg_add _ _)
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, hneg,
            C.add_assoc, ← C.add_assoc (f j), C.add_comm (f j) (-sumC g j), C.add_assoc (-sumC g j), ← C.add_assoc]
      rw [hdiff]
      have h1 := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
      have h2 := hfg j (Nat.lt_succ_self j)
      have hsum := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add h1 h2)
      rw [Real.ofNat_add j 1, Real.ofNat_one, Real.add_mul, Real.one_mul]; exact hsum
  have hzero : C.abs (S_row - S_col) = 0 := by
    exact Classical.byContradiction fun hne => by
      have hpos : (0 : Real) < C.abs (S_row - S_col) := ⟨C.abs_nonneg _, fun h => hne h.symm⟩
      have h8pos : (0 : Real) < 8 := Real.ofNat_lt_ofNat (show 0 < 8 by omega)
      let δ : Real := C.abs (S_row - S_col) / 8
      have hδ : (0 : Real) < δ := Real.div_pos hpos h8pos
      obtain ⟨M1, hM1⟩ := hS_row δ hδ
      obtain ⟨M2, hM2⟩ := hrowB_tail δ hδ
      let M := max M1 M2
      have hrow_close : C.abs (sumC row M - S_row) ≤ δ := hM1 M (Nat.le_max_left _ _)
      have hrowB_nn : ∀ m : Nat, (0 : Real) ≤ rowB m := fun m => Real.le_trans (Real.le_refl 0) (hrowB_bnd m 0)
      have hmono_rowB : ∀ a b : Nat, a ≤ b → sumR rowB a ≤ sumR rowB b := fun a b hab => by
        induction hab with
        | refl => exact Real.le_refl _
        | @step j _ ih =>
          have := Real.add_le_add ih (hrowB_nn j); rwa [Real.add_zero] at this
      have htail_M : ∀ N : Nat, M ≤ N → sumR rowB N - sumR rowB M ≤ δ := fun N hMN => by
        have hM2_le : M2 ≤ M := Nat.le_max_right _ _
        have h1 := hM2 N (Nat.le_trans hM2_le hMN)
        exact Real.le_trans (Real.add_le_add (Real.le_refl _) (Real.neg_le_neg (hmono_rowB M2 M hM2_le))) h1
      obtain ⟨K0, hK0⟩ := hS_col δ hδ
      have hM1pos : (0 : Real) < Real.ofNat (M + 1) := Real.ofNat_lt_ofNat (Nat.succ_pos M)
      have hδM : (0 : Real) < δ / Real.ofNat (M + 1) := Real.div_pos hδ hM1pos
      have hex_K : ∀ n : Nat, ∃ Kn : Nat, K0 ≤ Kn ∧ ∀ K : Nat, Kn ≤ K → ∀ m : Nat, m < n →
          C.abs (sumC (A m) K - row m) ≤ δ / Real.ofNat (M + 1) := fun n => by
        induction n with
        | zero => exact ⟨K0, Nat.le_refl _, fun _ _ _ h => by omega⟩
        | succ j ih =>
          obtain ⟨Kj, hKj0, hKj⟩ := ih
          obtain ⟨K', hK'⟩ := hrow j _ hδM
          refine ⟨max Kj K', Nat.le_trans hKj0 (Nat.le_max_left _ _), fun K hK m hm => ?_⟩
          by_cases hmj : m < j
          · exact hKj K (Nat.le_trans (Nat.le_max_left _ _) hK) m hmj
          · have heq : m = j := by omega
            subst heq; exact hK' K (Nat.le_trans (Nat.le_max_right _ _) hK)
      obtain ⟨K, hK_ge, hK_close⟩ := hex_K M
      have hcol_close : C.abs (sumC col K - S_col) ≤ δ := hK0 K hK_ge
      have hK1pos : (0 : Real) < Real.ofNat (K + 1) := Real.ofNat_lt_ofNat (Nat.succ_pos K)
      have hδK : (0 : Real) < δ / Real.ofNat (K + 1) := Real.div_pos hδ hK1pos
      have hex_N : ∀ n : Nat, ∃ Nn : Nat, M ≤ Nn ∧ ∀ N : Nat, Nn ≤ N → ∀ k : Nat, k < n →
          C.abs (sumC (fun m => A m k) N - col k) ≤ δ / Real.ofNat (K + 1) := fun n => by
        induction n with
        | zero => exact ⟨M, Nat.le_refl _, fun _ _ _ h => by omega⟩
        | succ j ih =>
          obtain ⟨Nj, hNjM, hNj⟩ := ih
          obtain ⟨N', hN'⟩ := hcol j _ hδK
          refine ⟨max Nj N', Nat.le_trans hNjM (Nat.le_max_left _ _), fun N hN k hk => ?_⟩
          by_cases hkj : k < j
          · exact hNj N (Nat.le_trans (Nat.le_max_left _ _) hN) k hkj
          · have heq : k = j := by omega
            subst heq; exact hN' N (Nat.le_trans (Nat.le_max_right _ _) hN)
      obtain ⟨N, hN_ge, hN_close⟩ := hex_N K
      -- Bound 1: |sumC (fun m => sumC (A m) K) M - sumC row M| ≤ δ
      have hb1 : C.abs (sumC (fun m => sumC (A m) K) M - sumC row M) ≤ δ := by
        have h1 := hsumC_sub_le (fun m => sumC (A m) K) row (δ / Real.ofNat (M + 1)) hδM.1 M (hK_close K (Nat.le_refl K))
        have hM_le : Real.ofNat M ≤ Real.ofNat (M + 1) := Real.ofNat_le_ofNat (Nat.le_succ M)
        have h2 := Real.mul_le_mul_of_nonneg_right hM_le hδM.1
        have hcancel : Real.ofNat (M + 1) * (δ / Real.ofNat (M + 1)) = δ := by
          rw [Real.div_def, Real.mul_comm δ, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => hM1pos.2 h.symm), Real.one_mul]
        rw [hcancel] at h2; exact Real.le_trans h1 h2
      -- Bound 2: |sumC (fun m => sumC (A m) K) N - sumC (fun m => sumC (A m) K) M| ≤ δ
      have hb2 : C.abs (sumC (fun m => sumC (A m) K) N - sumC (fun m => sumC (A m) K) M) ≤ δ := by
        have h1 := sumC_sub_abs_le (fun m => sumC (A m) K) hN_ge
        have h2_gen : ∀ a b : Nat, a ≤ b →
            sumR (fun m => C.abs (sumC (A m) K)) b - sumR (fun m => C.abs (sumC (A m) K)) a ≤
            sumR rowB b - sumR rowB a := fun a b hab => by
          induction hab with
          | refl => rw [Real.sub_self, Real.sub_self]; exact Real.le_refl 0
          | @step j _ ih =>
            change (sumR (fun m => C.abs (sumC (A m) K)) j + C.abs (sumC (A j) K)) - sumR (fun m => C.abs (sumC (A m) K)) a ≤
                (sumR rowB j + rowB j) - sumR rowB a
            have hrearr : ∀ p q r : Real, (p + q) - r = (p - r) + q := fun p q r => by
              rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm q (-r), ← Real.add_assoc]
            rw [hrearr, hrearr]
            have hterm : C.abs (sumC (A j) K) ≤ rowB j := by
              have hs := sumC_sub_abs_le (A j) (Nat.zero_le K)
              have h0C : sumC (A j) K - sumC (A j) 0 = sumC (A j) K := C.sub_zero _
              have h0R : sumR (fun k => C.abs (A j k)) K - sumR (fun k => C.abs (A j k)) 0 = sumR (fun k => C.abs (A j k)) K := by
                change sumR _ K - 0 = _; rw [Real.sub_zero]
              rw [h0C, h0R] at hs
              exact Real.le_trans hs (Real.le_trans (sumR_le_sumR (hAB j) K) (hrowB_bnd j K))
            exact Real.add_le_add ih hterm
        exact Real.le_trans h1 (Real.le_trans (h2_gen M N hN_ge) (htail_M N hN_ge))
      -- Bound 3: |sumC (fun k => sumC (fun m => A m k) N) K - sumC col K| ≤ δ
      have hb3 : C.abs (sumC (fun k => sumC (fun m => A m k) N) K - sumC col K) ≤ δ := by
        have h1 := hsumC_sub_le (fun k => sumC (fun m => A m k) N) col (δ / Real.ofNat (K + 1)) hδK.1 K (hN_close N (Nat.le_refl N))
        have hK_le : Real.ofNat K ≤ Real.ofNat (K + 1) := Real.ofNat_le_ofNat (Nat.le_succ K)
        have h2 := Real.mul_le_mul_of_nonneg_right hK_le hδK.1
        have hcancel : Real.ofNat (K + 1) * (δ / Real.ofNat (K + 1)) = δ := by
          rw [Real.div_def, Real.mul_comm δ, ← Real.mul_assoc, Real.mul_inv_cancel (fun h => hK1pos.2 h.symm), Real.one_mul]
        rw [hcancel] at h2; exact Real.le_trans h1 h2
      -- Combine 5 triangle inequalities: |S_row - S_col| ≤ 5 * δ < 8 * δ = |S_row - S_col|!
      let P1 := sumC row M
      let P2 := sumC (fun m => sumC (A m) K) M
      let P3 := sumC (fun m => sumC (A m) K) N
      let P4 := sumC col K
      have hP3_eq : P3 = sumC (fun k => sumC (fun m => A m k) N) K := sumC_swap A N K
      have htri : ∀ x y z : C, C.abs (x - z) ≤ C.abs (x - y) + C.abs (y - z) := fun x y z => by
        have heq : x - z = (x - y) + (y - z) := by
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc x, ← C.add_assoc (-y),
              C.add_comm (-y) y, C.add_neg_cancel, C.zero_add]
        rw [heq]; exact C.abs_add_le _ _
      have s1 : C.abs (S_row - P1) ≤ δ := by rw [C.abs_sub_comm]; exact hrow_close
      have s2 : C.abs (P1 - P2) ≤ δ := by rw [C.abs_sub_comm]; exact hb1
      have s3 : C.abs (P2 - P3) ≤ δ := by rw [C.abs_sub_comm]; exact hb2
      have s4 : C.abs (P3 - P4) ≤ δ := by rw [hP3_eq]; exact hb3
      have s5 : C.abs (P4 - S_col) ≤ δ := hcol_close
      have htot : C.abs (S_row - S_col) ≤ δ + δ + δ + δ + δ := by
        have t1 := Real.le_trans (htri S_row P1 S_col) (Real.add_le_add s1 (Real.le_refl _))
        have t2 := Real.le_trans (htri P1 P2 S_col) (Real.add_le_add s2 (Real.le_refl _))
        have t3 := Real.le_trans (htri P2 P3 S_col) (Real.add_le_add s3 (Real.le_refl _))
        have t4 := Real.le_trans (htri P3 P4 S_col) (Real.add_le_add s4 s5)
        have hcomb := Real.le_trans t1 (Real.add_le_add (Real.le_refl δ)
          (Real.le_trans t2 (Real.add_le_add (Real.le_refl δ)
            (Real.le_trans t3 (Real.add_le_add (Real.le_refl δ) t4)))))
        rw [← Real.add_assoc, ← Real.add_assoc, ← Real.add_assoc] at hcomb
        exact hcomb
      have h5eq : δ + δ + δ + δ + δ = Real.ofNat 5 * δ := by
        have h5 : Real.ofNat 5 = 1 + 1 + 1 + 1 + 1 := by
          change Real.ofNat 5 = Real.ofNat 1 + Real.ofNat 1 + Real.ofNat 1 + Real.ofNat 1 + Real.ofNat 1
          rw [← Real.ofNat_add 1 1, ← Real.ofNat_add 2 1, ← Real.ofNat_add 3 1, ← Real.ofNat_add 4 1]
        rw [h5, Real.add_mul, Real.add_mul, Real.add_mul, Real.add_mul, Real.one_mul]
      have h8eq : C.abs (S_row - S_col) = Real.ofNat 8 * δ := by
        dsimp only [δ]; rw [Real.div_def, Real.mul_comm (C.abs _), ← Real.mul_assoc]
        have h8eq' : Real.ofNat 8 * Real.inv 8 = 1 := Real.mul_inv_cancel (fun h => h8pos.2 h.symm)
        rw [h8eq', Real.one_mul]
      have h5lt8 : Real.ofNat 5 * δ < Real.ofNat 8 * δ := by
        have hdiff : Real.ofNat 8 * δ - Real.ofNat 5 * δ = Real.ofNat 3 * δ := by
          have h8 : Real.ofNat 8 = Real.ofNat 5 + Real.ofNat 3 := Real.ofNat_add 5 3
          rw [h8, Real.add_mul, Real.sub_eq_add_neg, Real.add_comm (Real.ofNat 5 * δ), Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
        have hpos3 := Real.mul_pos (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) hδ
        rw [← hdiff] at hpos3
        exact Real.lt_of_sub_pos hpos3
      rw [h5eq] at htot; rw [h8eq] at htot
      exact Real.not_le_of_lt h5lt8 htot
  -- From C.abs (S_row - S_col) = 0 deduce S_row = S_col
  have hns0 : C.normSq (S_row - S_col) = 0 := by
    rw [← C.abs_sq, hzero, Real.mul_zero]
  have hre0 : (S_row - S_col).re * (S_row - S_col).re = 0 := by
    have hle : (S_row - S_col).re * (S_row - S_col).re ≤ 0 := by
      have := Real.add_le_add (Real.le_refl ((S_row - S_col).re * (S_row - S_col).re)) (Real.sq_nonneg (S_row - S_col).im)
      rw [Real.add_zero] at this; exact Real.le_trans this (by rw [← hns0]; exact Real.le_refl _)
    exact Real.le_antisymm hle (Real.sq_nonneg _)
  have him0 : (S_row - S_col).im * (S_row - S_col).im = 0 := by
    have hle : (S_row - S_col).im * (S_row - S_col).im ≤ 0 := by
      have := Real.add_le_add (Real.sq_nonneg (S_row - S_col).re) (Real.le_refl ((S_row - S_col).im * (S_row - S_col).im))
      rw [Real.zero_add] at this; exact Real.le_trans this (by rw [← hns0]; exact Real.le_refl _)
    exact Real.le_antisymm hle (Real.sq_nonneg _)
  have hre_z : (S_row - S_col).re = 0 := Classical.byContradiction fun h => by
    have := congrArg (· * Real.inv (S_row - S_col).re) hre0
    rw [Real.mul_assoc, Real.mul_inv_cancel h, Real.mul_one, Real.zero_mul] at this
    exact h this
  have him_z : (S_row - S_col).im = 0 := Classical.byContradiction fun h => by
    have := congrArg (· * Real.inv (S_row - S_col).im) him0
    rw [Real.mul_assoc, Real.mul_inv_cancel h, Real.mul_one, Real.zero_mul] at this
    exact h this
  rw [C.re_sub] at hre_z; rw [C.im_sub] at him_z
  apply C.ext
  · have := congrArg (· + S_col.re) hre_z
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-S_col.re), Real.add_neg_cancel, Real.add_zero, Real.zero_add] at this
    exact this
  · have := congrArg (· + S_col.im) him_z
    rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-S_col.im), Real.add_neg_cancel, Real.add_zero, Real.zero_add] at this
    exact this

theorem mul_F_eq_Phi (z : C) : z * F_entire.val z = Phi z := by
  -- Apply fubini_double_sumC to A m k = z * (F_coeff_term k m * z^k)
  let A (m k : Nat) : C := z * (F_coeff_term k m * z ^ k)
  let B (m k : Nat) : Real :=
    2 * rexp (-(Real.ofNat (3 * m * (m + 1)))) *
      ((Real.ofNat (m + 1) * C.abs z) ^ (k + 1) * Real.inv (factReal (k + 1)))
  let rowB (m : Nat) : Real :=
    2 * rexp (-(Real.ofNat (3 * m * (m + 1)))) * rexp (Real.ofNat (m + 1) * C.abs z)
  have hAB : ∀ m k : Nat, C.abs (A m k) ≤ B m k := fun m k => by
    dsimp only [A, B]; unfold F_coeff_term
    rw [C.abs_mul, C.abs_mul, C.abs_mul, C.abs_ofReal, Real.abs_mul, Real.abs_mul, altSign_abs, Real.one_mul,
        Real.abs_of_nonneg (rexp_pos _).1, Real.abs_of_nonneg (Real.inv_pos (factReal_pos (k + 1))).1, C.abs_pow]
    have hdiff_le : C.abs ((-(C.ofNat m)) ^ (k + 1) - (C.ofNat (m + 1)) ^ (k + 1)) ≤ 2 * (Real.ofNat (m + 1)) ^ (k + 1) := by
      rw [C.sub_eq_add_neg]
      have h1 : C.abs ((-(C.ofNat m)) ^ (k + 1)) ≤ (Real.ofNat (m + 1)) ^ (k + 1) := by
        rw [C.abs_pow, C.abs_neg]
        have hm : C.abs (C.ofNat m) = Real.ofNat m := by
          unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le m))]
        rw [hm]; exact Real.pow_le_pow_left (Real.ofNat_le_ofNat (Nat.zero_le m)) (Real.ofNat_le_ofNat (Nat.le_succ m)) (k + 1)
      have h2 : C.abs (-((C.ofNat (m + 1)) ^ (k + 1))) ≤ (Real.ofNat (m + 1)) ^ (k + 1) := by
        rw [C.abs_neg, C.abs_pow]
        have hm1 : C.abs (C.ofNat (m + 1)) = Real.ofNat (m + 1) := by
          unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))]
        rw [hm1]; exact Real.le_refl _
      have htri := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add h1 h2)
      have h2eq : (Real.ofNat (m + 1)) ^ (k + 1) + (Real.ofNat (m + 1)) ^ (k + 1) = 2 * (Real.ofNat (m + 1)) ^ (k + 1) := by
        rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
      rwa [h2eq] at htri
    have h1 := Real.mul_le_mul_of_nonneg_left
      (Real.mul_le_mul_of_nonneg_right
        (Real.mul_le_mul_of_nonneg_left hdiff_le (Real.mul_nonneg (rexp_pos (-(Real.ofNat (3 * m * (m + 1))))).1 (Real.inv_pos (factReal_pos (k + 1))).1))
        (Real.pow_nonneg (C.abs_nonneg z) k))
      (C.abs_nonneg z)
    have hpow_mul : ∀ n : Nat, (Real.ofNat (m + 1) * C.abs z) ^ n = (Real.ofNat (m + 1)) ^ n * (C.abs z) ^ n := fun n => by
      induction n with
      | zero => change (1 : Real) = 1 * 1; rw [Real.one_mul]
      | succ j ih =>
        change (Real.ofNat (m + 1) * C.abs z) ^ j * (Real.ofNat (m + 1) * C.abs z) =
            ((Real.ofNat (m + 1)) ^ j * Real.ofNat (m + 1)) * ((C.abs z) ^ j * C.abs z)
        rw [ih, Real.mul_assoc ((Real.ofNat (m + 1)) ^ j), ← Real.mul_assoc ((C.abs z) ^ j),
            Real.mul_comm ((C.abs z) ^ j) (Real.ofNat (m + 1)), Real.mul_assoc (Real.ofNat (m + 1)),
            ← Real.mul_assoc ((Real.ofNat (m + 1)) ^ j)]
    have heq : C.abs z * (rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.inv (factReal (k + 1)) *
        (2 * (Real.ofNat (m + 1)) ^ (k + 1)) * (C.abs z) ^ k) = B m k := by
      dsimp only [B]; rw [hpow_mul (k + 1)]
      have hzpow : (C.abs z) ^ (k + 1) = (C.abs z) ^ k * C.abs z := rfl
      rw [hzpow]
      calc C.abs z * (rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.inv (factReal (k + 1)) *
            (2 * (Real.ofNat (m + 1)) ^ (k + 1)) * (C.abs z) ^ k)
          = (rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.inv (factReal (k + 1)) *
            (2 * (Real.ofNat (m + 1)) ^ (k + 1))) * ((C.abs z) ^ k * C.abs z) := by
              rw [Real.mul_comm (C.abs z), Real.mul_assoc]
        _ = (2 * rexp (-(Real.ofNat (3 * m * (m + 1))))) *
            ((Real.ofNat (m + 1)) ^ (k + 1) * ((C.abs z) ^ k * C.abs z) * Real.inv (factReal (k + 1))) := by
              rw [Real.mul_assoc (rexp _), ← Real.mul_assoc (Real.inv _), Real.mul_comm (Real.inv _) 2,
                  Real.mul_assoc 2, ← Real.mul_assoc (rexp _), Real.mul_comm (rexp _) 2,
                  Real.mul_assoc (2 * rexp _)]
              congr 1
              rw [Real.mul_comm (Real.inv (factReal (k + 1))) ((Real.ofNat (m + 1)) ^ (k + 1)),
                  Real.mul_assoc ((Real.ofNat (m + 1)) ^ (k + 1)),
                  Real.mul_comm (Real.inv (factReal (k + 1))) ((C.abs z) ^ k * C.abs z),
                  ← Real.mul_assoc ((Real.ofNat (m + 1)) ^ (k + 1))]
    rwa [heq] at h1
  -- Row sum: HasSumC (A m) (phiPairTerm m z)
  have hrow : ∀ m : Nat, HasSumC (A m) (phiPairTerm m z) := fun m => by
    -- Show cexp w - 1 has sum ∑_{k=0}^∞ cexpCoeff (k+1) * w^{k+1}
    have hcexp_sub_one : ∀ w : C, HasSumC (fun k => cexpCoeff (k + 1) * w ^ (k + 1)) (cexp w - 1) := fun w ε hε => by
      obtain ⟨N0, hN0⟩ := cexp_hasSum w ε hε
      refine ⟨N0, fun N hN => ?_⟩
      have hshift_all : ∀ n : Nat, sumC (fun k => cexpCoeff k * w ^ k) (n + 1) =
          1 + sumC (fun k => cexpCoeff (k + 1) * w ^ (k + 1)) n := fun n => by
        induction n with
        | zero =>
          change 0 + cexpCoeff 0 * 1 = 1 + 0
          rw [C.zero_add, C.add_zero, C.mul_one]
          unfold cexpCoeff; change C.ofReal (Real.inv 1) = 1
          have hinv1 : Real.inv 1 = 1 := by
            have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
          rw [hinv1]; rfl
        | succ j ih =>
          change sumC (fun k => cexpCoeff k * w ^ k) (j + 1) + cexpCoeff (j + 1) * w ^ (j + 1) =
              1 + (sumC (fun k => cexpCoeff (k + 1) * w ^ (k + 1)) j + cexpCoeff (j + 1) * w ^ (j + 1))
          rw [ih, C.add_assoc]
      have hshift := hshift_all N
      have hdiff : sumC (fun k => cexpCoeff (k + 1) * w ^ (k + 1)) N - (cexp w - 1) =
          sumC (fun k => cexpCoeff k * w ^ k) (N + 1) - cexp w := by
        rw [hshift, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg]
        have hneg : -(cexp w + -(1 : C)) = -cexp w + 1 := C.ext
          (by change -((cexp w).re + -(1 : Real)) = -(cexp w).re + 1; rw [Real.neg_add, Real.neg_neg])
          (by change -((cexp w).im + -(0 : Real)) = -(cexp w).im + 0; rw [Real.neg_add, Real.neg_neg])
        rw [hneg, C.add_comm (1 : C) (sumC _ N), C.add_assoc, C.add_comm (1 : C) (-cexp w), ← C.add_assoc]
      rw [hdiff]
      exact hN0 (N + 1) (Nat.le_succ_of_le hN)
    have hs1 := hcexp_sub_one (-(C.ofNat m * z))
    have hs2 := hcexp_sub_one (C.ofNat (m + 1) * z)
    have hneg_s2 : HasSumC (fun k => -(cexpCoeff (k + 1) * (C.ofNat (m + 1) * z) ^ (k + 1))) (-(cexp (C.ofNat (m + 1) * z) - 1)) := by
      have h := HasSumC.mul_left (-1) hs2
      have hneg1 : ∀ u : C, (-1 : C) * u = -u := fun u => C.ext
        (by change (-1 : Real) * u.re - (-0) * u.im = -u.re; rw [Real.neg_zero, Real.zero_mul, Real.sub_zero, Real.neg_mul, Real.one_mul])
        (by change (-1 : Real) * u.im + (-0) * u.re = -u.im; rw [Real.neg_zero, Real.zero_mul, Real.add_zero, Real.neg_mul, Real.one_mul])
      have hfun : (fun k => (-1 : C) * (cexpCoeff (k + 1) * (C.ofNat (m + 1) * z) ^ (k + 1))) =
          (fun k => -(cexpCoeff (k + 1) * (C.ofNat (m + 1) * z) ^ (k + 1))) := funext fun k => hneg1 _
      rw [hfun, hneg1] at h; exact h
    have hdiff_s := HasSumC.add hs1 hneg_s2
    have hval_eq : (cexp (-(C.ofNat m * z)) - 1) + -(cexp (C.ofNat (m + 1) * z) - 1) =
        cexp (-(C.ofNat m * z)) - cexp (C.ofNat (m + 1) * z) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg]
      have hneg : -(cexp (C.ofNat (m + 1) * z) + -(1 : C)) = -cexp (C.ofNat (m + 1) * z) + 1 := C.ext
        (by change -((cexp (C.ofNat (m + 1) * z)).re + -(1 : Real)) = -(cexp (C.ofNat (m + 1) * z)).re + 1; rw [Real.neg_add, Real.neg_neg])
        (by change -((cexp (C.ofNat (m + 1) * z)).im + -(0 : Real)) = -(cexp (C.ofNat (m + 1) * z)).im + 0; rw [Real.neg_add, Real.neg_neg])
      rw [hneg, C.add_assoc, ← C.add_assoc (-(1 : C)), C.add_comm (-(1 : C)) (-cexp _),
          C.add_assoc (-cexp _), C.add_comm (-(1 : C)) 1, C.add_neg_cancel, C.add_zero]
    rw [hval_eq] at hdiff_s
    have hscaled := HasSumC.mul_left (C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1)))))) hdiff_s
    have hfun_eq : (fun k => C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1))))) *
        (cexpCoeff (k + 1) * (-(C.ofNat m * z)) ^ (k + 1) + -(cexpCoeff (k + 1) * (C.ofNat (m + 1) * z) ^ (k + 1)))) = A m := by
      funext k; dsimp only [A]; unfold F_coeff_term cexpCoeff
      have hmul_pow : ∀ (u v : C) (n : Nat), (u * v) ^ n = u ^ n * v ^ n := fun u v n => by
        induction n with
        | zero => change (1 : C) = 1 * 1; rw [C.one_mul]
        | succ j ih =>
          change (u * v) ^ j * (u * v) = (u ^ j * u) * (v ^ j * v)
          rw [ih, C.mul_assoc (u ^ j), ← C.mul_assoc (v ^ j), C.mul_comm (v ^ j) u,
              C.mul_assoc u, ← C.mul_assoc (u ^ j)]
      have hneg_mul : ∀ u v : C, -(u * v) = (-u) * v := fun u v => C.ext
        (by change -(u.re * v.re - u.im * v.im) = (-u.re) * v.re - (-u.im) * v.im
            rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
        (by change -(u.re * v.im + u.im * v.re) = (-u.re) * v.im + (-u.im) * v.re
            rw [Real.neg_mul, Real.neg_mul, Real.neg_add])
      have hmul_neg : ∀ u v : C, u * (-v) = -(u * v) := fun u v => by rw [C.mul_comm, ← hneg_mul, C.mul_comm]
      have hofReal_mul : ∀ r s : Real, C.ofReal (r * s) = C.ofReal r * C.ofReal s := fun r s =>
        C.ext (by change r * s = r * s - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
              (by change (0 : Real) = r * 0 + 0 * s; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
      rw [hneg_mul (C.ofNat m) z, hmul_pow, hmul_pow, ← hmul_neg, ← C.mul_add, hneg_mul,
          ← C.add_mul, ← C.sub_eq_add_neg, ← C.mul_assoc, ← hofReal_mul]
      have hzpow : z ^ (k + 1) = z ^ k * z := rfl
      rw [hzpow, ← C.mul_assoc _ (z ^ k) z, C.mul_comm _ z, ← C.mul_assoc, C.mul_comm _ z, C.mul_assoc z, ← C.mul_assoc (C.ofReal _)]
    rwa [hfun_eq] at hscaled
  -- Column sum: HasSumC (fun m => A m k) (z * (F_coeff k * z^k))
  have hcol : ∀ k : Nat, HasSumC (fun m => A m k) (z * (F_coeff k * z ^ k)) := fun k => by
    have h1 := HasSumC.mul_left (z ^ k) (F_coeff_hasSum k)
    have h1' : HasSumC (fun m => F_coeff_term k m * z ^ k) (F_coeff k * z ^ k) := by
      have hfun : (fun m => z ^ k * F_coeff_term k m) = (fun m => F_coeff_term k m * z ^ k) :=
        funext fun m => C.mul_comm _ _
      rw [hfun, C.mul_comm (z ^ k)] at h1; exact h1
    exact HasSumC.mul_left z h1'
  have hS_col : HasSumC (fun k => z * (C.ofNat (descFact k 0) * F_coeff (k + 0) * z ^ k)) (z * F_entire.val z) :=
    HasSumC.mul_left z (powerSeriesDeriv_hasSum F_coeff_entire 0 z)
  -- Wait: powerSeriesDeriv 0 has descFact k 0 = 1 and k + 0 = k; let's check directly!
  have hrowB_bnd : ∀ m K : Nat, sumR (B m) K ≤ rowB m := fun m K => by
    dsimp only [B, rowB]
    rw [sumR_mul_left]
    apply Real.mul_le_mul_of_nonneg_left _ (Real.mul_nonneg Real.two_pos.1 (rexp_pos _).1)
    -- sumR (fun k => x^{k+1} / (k+1)!) K ≤ rexp x
    let x := Real.ofNat (m + 1) * C.abs z
    have hx : (0 : Real) ≤ x := Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (m + 1))) (C.abs_nonneg z)
    have hterm_re : ∀ k : Nat, (cexpCoeff k * (C.ofReal x) ^ k).re = x ^ k * Real.inv (factReal k) := fun k => by
      have hpow : (C.ofReal x) ^ k = C.ofReal (x ^ k) := by
        induction k with
        | zero => rfl
        | succ j ih =>
          change (C.ofReal x) ^ j * C.ofReal x = C.ofReal (x ^ j * x)
          rw [ih]; exact C.ext (by change x ^ j * x - 0 * 0 = x ^ j * x; rw [Real.mul_zero, Real.sub_zero])
                               (by change x ^ j * 0 + 0 * x = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
      rw [hpow]; unfold cexpCoeff
      change Real.inv (factReal k) * x ^ k - 0 * 0 = x ^ k * Real.inv (factReal k)
      rw [Real.mul_zero, Real.sub_zero, Real.mul_comm]
    have hsum_le_exp : ∀ M : Nat, sumR (fun k => x ^ k * Real.inv (factReal k)) M ≤ rexp x := fun M => by
      exact Classical.byContradiction fun hnot => by
        have hlt : rexp x < sumR (fun k => x ^ k * Real.inv (factReal k)) M := Real.lt_of_not_le hnot
        have hε := Real.sub_pos_of_lt hlt
        have hε2 := Real.div_pos hε Real.two_pos
        obtain ⟨N0, hN0⟩ := cexp_hasSum (C.ofReal x) _ hε2
        let N := max N0 M
        have hclose := hN0 N (Nat.le_max_left _ _)
        have hsum_re : ∀ n : Nat, (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) n).re =
            sumR (fun k => x ^ k * Real.inv (factReal k)) n := fun n => by
          induction n with
          | zero => rfl
          | succ j ih => change (sumC _ j + _).re = sumR _ j + _; rw [C.re_add, ih, hterm_re j]
        have hmono_gen : ∀ a b : Nat, a ≤ b → sumR (fun k => x ^ k * Real.inv (factReal k)) a ≤
            sumR (fun k => x ^ k * Real.inv (factReal k)) b := fun a b hab => by
          induction hab with
          | refl => exact Real.le_refl _
          | @step j _ ih =>
            have hnn : (0 : Real) ≤ x ^ j * Real.inv (factReal j) :=
              Real.mul_nonneg (Real.pow_nonneg hx j) (Real.inv_pos (factReal_pos j)).1
            have := Real.add_le_add ih hnn; rwa [Real.add_zero] at this
        have hmono := hmono_gen M N (Nat.le_max_right _ _)
        have hre_diff : (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re - rexp x ≤
            (sumR (fun k => x ^ k * Real.inv (factReal k)) M - rexp x) / 2 := by
          have h1 : (sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N).re - rexp x ≤
              Real.abs ((sumC (fun k => cexpCoeff k * (C.ofReal x) ^ k) N - cexp (C.ofReal x)).re) := by
            rw [C.re_sub, cexp_ofReal]; exact Real.le_abs_self _
          exact Real.le_trans h1 (Real.le_trans (C.abs_re_le _) hclose)
        rw [hsum_re N] at hre_diff
        have hge2 := Real.add_le_add_right hmono (-rexp x)
        have hbad := Real.le_trans hge2 hre_diff
        have hhalf : (sumR (fun k => x ^ k * Real.inv (factReal k)) M - rexp x) / 2 <
            sumR (fun k => x ^ k * Real.inv (factReal k)) M - rexp x := by
          have := Real.add_lt_add_right hε2 ((sumR (fun k => x ^ k * Real.inv (factReal k)) M - rexp x) / 2)
          rwa [Real.zero_add, Real.half_add_half] at this
        exact Real.not_le_of_lt hhalf hbad
    have hshift : sumR (fun k => x ^ (k + 1) * Real.inv (factReal (k + 1))) K ≤
        sumR (fun k => x ^ k * Real.inv (factReal k)) (K + 1) := by
      have heq : ∀ n : Nat, sumR (fun k => x ^ (k + 1) * Real.inv (factReal (k + 1))) n + 1 =
          sumR (fun k => x ^ k * Real.inv (factReal k)) (n + 1) := fun n => by
        induction n with
        | zero =>
          change 0 + 1 = 0 + 1 * Real.inv 1
          have hinv1 : Real.inv 1 = 1 := by
            have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
          rw [hinv1, Real.mul_one]
        | succ j ih =>
          change sumR (fun k => x ^ (k + 1) * Real.inv (factReal (k + 1))) j +
              x ^ (j + 1) * Real.inv (factReal (j + 1)) + 1 =
              sumR (fun k => x ^ k * Real.inv (factReal k)) (j + 1) + x ^ (j + 1) * Real.inv (factReal (j + 1))
          rw [Real.add_assoc, Real.add_comm (x ^ (j + 1) * Real.inv (factReal (j + 1))) 1, ← Real.add_assoc, ih]
      have h := Real.add_le_add_right Real.zero_lt_one.1 (sumR (fun k => x ^ (k + 1) * Real.inv (factReal (k + 1))) K)
      rwa [Real.zero_add, Real.add_comm 1, heq K] at h
    exact Real.le_trans hshift (hsum_le_exp (K + 1))
  have hrowB_tail : ∀ ε : Real, (0 : Real) < ε → ∃ M : Nat, ∀ N : Nat, M ≤ N → sumR rowB N - sumR rowB M ≤ ε := fun ε hε => by
    obtain ⟨C1, hC1, hC1b⟩ := exists_phi_tail_bound (C.abs z) (C.abs_nonneg z)
    have hrowB_le : ∀ m : Nat, rowB m ≤ (2 * C1) * Real.inv ((2 : Real) ^ m) := fun m => by
      dsimp only [rowB]; rw [Real.mul_assoc 2]
      have s := Real.mul_le_mul_of_nonneg_left (hC1b m) Real.two_pos.1
      rwa [← Real.mul_assoc 2 C1] at s
    have hmono : ∀ n : Nat, sumR rowB n ≤ sumR rowB (n + 1) := fun n => by
      have hnn : (0 : Real) ≤ rowB n := Real.mul_nonneg (Real.mul_nonneg Real.two_pos.1 (rexp_pos _).1) (rexp_pos _).1
      have := Real.add_le_add (Real.le_refl (sumR rowB n)) hnn; rwa [Real.add_zero] at this
    have hbnd : ∀ n : Nat, sumR rowB n ≤ 2 * C1 * 2 := fun n =>
      Real.le_trans (sumR_le_sumR hrowB_le n) (by rw [sumR_mul_left]; exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le n) (Real.mul_nonneg Real.two_pos.1 hC1))
    obtain ⟨M, hM⟩ := Real.monotone_bounded_cauchy hmono hbnd ε hε
    exact ⟨M, fun N hMN => Real.le_trans (Real.le_abs_self _) (hM N M hMN (Nat.le_refl M))⟩
  -- Adjust hS_col to match powerSeriesEntire
  have hS_col' : HasSumC (fun k => z * (F_coeff k * z ^ k)) (z * F_entire.val z) := by
    have hfun : (fun k => z * (C.ofNat (descFact k 0) * F_coeff (k + 0) * z ^ k)) = (fun k => z * (F_coeff k * z ^ k)) := by
      funext k
      have hdf : C.ofNat (descFact k 0) = 1 := rfl
      rw [hdf, C.one_mul]; rfl
    rwa [hfun] at hS_col
  exact (fubini_double_sumC hAB hrow (Phi_hasSum z) hcol hS_col' hrowB_bnd hrowB_tail).symm

theorem F_val_zero_eq : F_entire.val 0 = F_coeff 0 := by
  have hsum := powerSeriesDeriv_hasSum F_coeff_entire 0 0
  have hconst : HasSumC (fun k => C.ofNat (descFact k 0) * F_coeff (k + 0) * (0 : C) ^ k) (F_coeff 0) := fun ε hε =>
    ⟨1, fun N hN => by
      have hval : ∀ n : Nat, 1 ≤ n → sumC (fun k => C.ofNat (descFact k 0) * F_coeff (k + 0) * (0 : C) ^ k) n = F_coeff 0 := fun n hn => by
        induction hn with
        | refl =>
          change 0 + C.ofNat 1 * F_coeff 0 * 1 = F_coeff 0
          have hc1 : C.ofNat 1 = 1 := rfl
          rw [hc1, C.zero_add, C.one_mul, C.mul_one]
        | @step k hk ih =>
          change sumC _ k + C.ofNat (descFact k 0) * F_coeff (k + 0) * (0 : C) ^ k = F_coeff 0
          cases k with
          | zero => cases hk
          | succ j =>
            have h0pow : (0 : C) ^ (j + 1) = 0 := by change (0 : C) ^ j * 0 = 0; rw [C.mul_zero]
            rw [ih, h0pow, C.mul_zero, C.add_zero]
      rw [hval N hN, C.sub_self, C.abs_zero]; exact hε.1⟩
  exact TendstoC.unique hsum hconst

theorem F_zero_abs_ge : (1 : Real) / 2 ≤ C.abs (F_entire.val 0) := by
  rw [F_val_zero_eq]
  -- F_coeff_term 0 0 = -1, and for m ≥ 1, |F_coeff_term 0 m| ≤ (2m + 1) * rexp(-3m(m+1)) ≤ (1/4) * 2^{-m},
  -- so sum_{m ≥ 1} ≤ (1/4) * (2 - 1) = 1/4 ≤ 1/2, hence (F_coeff 0).re ≤ -1 + 1/2 = -1/2!
  have hre_le : (F_coeff 0).re ≤ -((1 : Real) / 2) := by
    exact Classical.byContradiction fun hnot => by
      have hlt : -((1 : Real) / 2) < (F_coeff 0).re := Real.lt_of_not_le hnot
      have hε : (0 : Real) < (F_coeff 0).re + (1 : Real) / 2 := by
        have := Real.sub_pos_of_lt hlt; rwa [Real.sub_eq_add_neg, Real.neg_neg] at this
      have hε2 := Real.div_pos hε Real.two_pos
      obtain ⟨N0, hN0⟩ := F_coeff_hasSum 0 _ hε2
      let N := max N0 1
      have hclose := hN0 N (Nat.le_max_left _ _)
      have h0_re : (F_coeff_term 0 0).re = -(1 : Real) := by
        unfold F_coeff_term
        have h0s : altSign 0 = 1 := rfl
        have h30 : Real.ofNat (3 * 0 * (0 + 1)) = 0 := rfl
        have hf1 : factReal 1 = 1 := rfl
        have hinv1 : Real.inv 1 = 1 := by
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
        rw [h0s, h30, Real.neg_zero, rexp_zero, hf1, hinv1, Real.one_mul, Real.one_mul]
        have hc1 : C.ofReal 1 = 1 := rfl
        rw [hc1, C.one_mul]
        change ((-(0 : C)) ^ 1 - (1 : C) ^ 1).re = -(1 : Real)
        have h01 : (-(0 : C)) ^ 1 = 0 := by change 1 * -(0 : C) = 0; rw [C.neg_zero, C.mul_zero]
        have h11 : (1 : C) ^ 1 = 1 := by change (1 : C) * 1 = 1; rw [C.one_mul]
        rw [h01, h11, C.re_sub]
        change (0 : Real) - 1 = -(1 : Real)
        rw [Real.sub_eq_add_neg, Real.zero_add]
      have htail : ∀ m : Nat, 1 ≤ m → C.abs (F_coeff_term 0 m) ≤ ((1 : Real) / 4) * Real.inv ((2 : Real) ^ m) := fun m hm => by
        unfold F_coeff_term
        rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, Real.abs_mul, altSign_abs, Real.one_mul,
            Real.abs_of_nonneg (rexp_pos _).1, Real.abs_of_nonneg (Real.inv_pos (factReal_pos 1)).1]
        have hf1 : factReal 1 = 1 := rfl
        have hinv1 : Real.inv 1 = 1 := by
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
        rw [hf1, hinv1, Real.mul_one]
        have hdiff : C.abs ((-(C.ofNat m)) ^ 1 - (C.ofNat (m + 1)) ^ 1) ≤ Real.ofNat (2 * m + 1) := by
          have hp1 : ∀ u : C, u ^ 1 = u := fun u => by change 1 * u = u; rw [C.one_mul]
          rw [hp1, hp1, C.sub_eq_add_neg]
          have htri := C.abs_add_le (-C.ofNat m) (-C.ofNat (m + 1))
          rw [C.abs_neg, C.abs_neg] at htri
          have hcm : C.abs (C.ofNat m) = Real.ofNat m := by
            unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le m))]
          have hcm1 : C.abs (C.ofNat (m + 1)) = Real.ofNat (m + 1) := by
            unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))]
          rw [hcm, hcm1, ← Real.ofNat_add] at htri
          have hnat : m + (m + 1) = 2 * m + 1 := by omega
          rwa [hnat] at htri
        -- Show rexp(-3m(m+1)) * (2m+1) ≤ (1/4) * 2^{-m}, i.e., 4 * (2m+1) * 2^m ≤ rexp(3m(m+1))
        -- Since rexp(3m(m+1)) ≥ 2^{3m(m+1)} and 4*(2m+1)*2^m ≤ 2^{3m(m+1)} for all m ≥ 1!
        have h2pow_le : (2 : Real) ^ (3 * m * (m + 1)) ≤ rexp (Real.ofNat (3 * m * (m + 1))) := by
          have hm1 : Real.ofNat (3 * m * (m + 1)) = Real.ofNat (3 * m * (m + 1)) * 1 := (Real.mul_one _).symm
          rw [hm1, rexp_nat_mul]
          exact Real.pow_le_pow_left Real.two_pos.1 rexp_one_ge_two (3 * m * (m + 1))
        have hnat_ineq : 4 * (2 * m + 1) * 2 ^ m ≤ 2 ^ (3 * m * (m + 1)) := by
          -- 2m + 1 ≤ 2^(m+1) for all m ≥ 1 (actually 2^(m+1) = 2*2^m ≥ 2*(m+1) = 2m+2 > 2m+1)
          have h1 : 2 * m + 1 ≤ 2 ^ (m + 1) := by
            have hall : ∀ n : Nat, 1 ≤ n → 2 * n + 1 ≤ 2 ^ (n + 1) := fun n hn => by
              induction hn with
              | refl => decide
              | @step j hj ih =>
                have h2j : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := Nat.pow_succ 2 (j + 1)
                have h2ge : 2 ≤ 2 ^ (j + 1) := by
                  have := Nat.one_le_pow j 2 (by omega)
                  have := Nat.pow_succ 2 j
                  omega
                rw [h2j, Nat.mul_two]; omega
            exact hall m hm
          have h2 : 4 * (2 * m + 1) * 2 ^ m ≤ 2 ^ (2 * m + 3) := by
            have s1 := Nat.mul_le_mul_left 4 h1
            have s2 := Nat.mul_le_mul_right (2 ^ m) s1
            have heq : 4 * 2 ^ (m + 1) * 2 ^ m = 2 ^ (2 * m + 3) := by
              have h4 : 4 = 2 ^ 2 := rfl
              rw [h4, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
            rwa [heq] at s2
          have h3 : 2 * m + 3 ≤ 3 * m * (m + 1) := by
            have h6 : 6 * m ≤ 3 * m * (m + 1) := by
              have := Nat.mul_le_mul_left (3 * m) (show 2 ≤ m + 1 by omega)
              omega
            omega
          have h4 : 2 ^ (2 * m + 3) ≤ 2 ^ (3 * m * (m + 1)) := Nat.pow_le_pow_right (by omega) h3
          exact Nat.le_trans h2 h4
        have hreal_ineq : (4 : Real) * Real.ofNat (2 * m + 1) * (2 : Real) ^ m ≤ rexp (Real.ofNat (3 * m * (m + 1))) := by
          have hr := Real.ofNat_le_ofNat hnat_ineq
          rw [Real.ofNat_mul, Real.ofNat_mul, Real.ofNat_pow, Real.ofNat_pow] at hr
          exact Real.le_trans hr h2pow_le
        have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
        have h2mpos := Real.pow_pos Real.two_pos m
        have hexppos := rexp_pos (Real.ofNat (3 * m * (m + 1)))
        have hmul := Real.mul_le_mul_of_nonneg_right hreal_ineq
          (Real.mul_nonneg (Real.mul_nonneg (Real.inv_pos h4pos).1 (Real.inv_pos h2mpos).1) (Real.inv_pos hexppos).1)
        have hlhs : (4 : Real) * Real.ofNat (2 * m + 1) * (2 : Real) ^ m *
            (Real.inv 4 * Real.inv ((2 : Real) ^ m) * Real.inv (rexp (Real.ofNat (3 * m * (m + 1))))) =
            rexp (-(Real.ofNat (3 * m * (m + 1)))) * Real.ofNat (2 * m + 1) := by
          rw [rexp_neg]
          have h4c : (4 : Real) * Real.inv 4 = 1 := Real.mul_inv_cancel (fun h => h4pos.2 h.symm)
          have h2c : (2 : Real) ^ m * Real.inv ((2 : Real) ^ m) = 1 := Real.mul_inv_cancel (fun h => h2mpos.2 h.symm)
          have h4swap : ∀ a b c d : Real, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
            rw [Real.mul_assoc a, ← Real.mul_assoc b, Real.mul_comm b c, Real.mul_assoc c, ← Real.mul_assoc a]
          calc (4 : Real) * Real.ofNat (2 * m + 1) * (2 : Real) ^ m *
                (Real.inv 4 * Real.inv ((2 : Real) ^ m) * Real.inv (rexp (Real.ofNat (3 * m * (m + 1)))))
              = ((4 * (2 : Real) ^ m) * Real.ofNat (2 * m + 1)) *
                ((Real.inv 4 * Real.inv ((2 : Real) ^ m)) * Real.inv (rexp (Real.ofNat (3 * m * (m + 1))))) := by
                  rw [Real.mul_assoc 4, Real.mul_comm (Real.ofNat (2 * m + 1)) ((2 : Real) ^ m), ← Real.mul_assoc 4 ((2 : Real) ^ m)]
            _ = ((4 * (2 : Real) ^ m) * (Real.inv 4 * Real.inv ((2 : Real) ^ m))) *
                (Real.ofNat (2 * m + 1) * Real.inv (rexp (Real.ofNat (3 * m * (m + 1))))) := h4swap _ _ _ _
            _ = ((4 * Real.inv 4) * ((2 : Real) ^ m * Real.inv ((2 : Real) ^ m))) *
                (Real.inv (rexp (Real.ofNat (3 * m * (m + 1)))) * Real.ofNat (2 * m + 1)) := by
                  rw [h4swap 4 ((2 : Real) ^ m) (Real.inv 4) (Real.inv ((2 : Real) ^ m)), Real.mul_comm (Real.ofNat (2 * m + 1))]
            _ = 1 * (Real.inv (rexp (Real.ofNat (3 * m * (m + 1)))) * Real.ofNat (2 * m + 1)) := by rw [h4c, h2c, Real.one_mul]
            _ = Real.inv (rexp (Real.ofNat (3 * m * (m + 1)))) * Real.ofNat (2 * m + 1) := Real.one_mul _
        have hrhs : rexp (Real.ofNat (3 * m * (m + 1))) *
            (Real.inv 4 * Real.inv ((2 : Real) ^ m) * Real.inv (rexp (Real.ofNat (3 * m * (m + 1))))) =
            ((1 : Real) / 4) * Real.inv ((2 : Real) ^ m) := by
          rw [Real.div_def, Real.one_mul, Real.mul_comm (Real.inv 4 * Real.inv ((2 : Real) ^ m)),
              ← Real.mul_assoc (rexp _), Real.mul_inv_cancel (fun h => hexppos.2 h.symm), Real.one_mul]
        rw [hlhs, hrhs] at hmul
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_left hdiff (rexp_pos _).1) hmul
      -- Induction on n ≥ 1: (sumC (F_coeff_term 0) n).re ≤ -1 + (1/4) * sumR (2^{-m}) n
      have hsum_re : ∀ n : Nat, 1 ≤ n →
          (sumC (F_coeff_term 0) n).re ≤ -(1 : Real) + ((1 : Real) / 4) * sumR (fun m => Real.inv ((2 : Real) ^ m)) n := fun n hn => by
        induction hn with
        | refl =>
          change (0 + F_coeff_term 0 0).re ≤ -(1 : Real) + ((1 : Real) / 4) * (0 + Real.inv 1)
          rw [C.zero_add, h0_re, Real.zero_add]
          have hnn : (0 : Real) ≤ ((1 : Real) / 4) * Real.inv 1 :=
            Real.mul_nonneg (Real.div_pos Real.zero_lt_one (Real.ofNat_lt_ofNat (show 0 < 4 by omega))).1 (Real.inv_pos Real.zero_lt_one).1
          have := Real.add_le_add (Real.le_refl (-(1 : Real))) hnn; rwa [Real.add_zero] at this
        | @step k hk ih =>
          change (sumC (F_coeff_term 0) k + F_coeff_term 0 k).re ≤
              -(1 : Real) + ((1 : Real) / 4) * (sumR (fun m => Real.inv ((2 : Real) ^ m)) k + Real.inv ((2 : Real) ^ k))
          rw [C.re_add, Real.mul_add, ← Real.add_assoc]
          exact Real.add_le_add ih (Real.le_trans (Real.le_trans (Real.le_abs_self _) (C.abs_re_le _)) (htail k hk))
      have hpart_le : (sumC (F_coeff_term 0) N).re ≤ -((1 : Real) / 2) := by
        have h1 := hsum_re N (Nat.le_max_right _ _)
        have h4pos' : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
        have h2 := Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) (Real.div_pos Real.zero_lt_one h4pos').1
        have h142 : ((1 : Real) / 4) * 2 = (1 : Real) / 2 := by
          have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
          have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
          change (Real.ofQ 1 / Real.ofQ 4) * Real.ofQ 2 = Real.ofQ 1 / Real.ofQ 2
          rw [← Real.ofQ_div_eq hq4, ← Real.ofQ_div_eq hq2, ← Real.ofQ_mul]
          exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
        rw [h142] at h2
        have hneg : -(1 : Real) + (1 : Real) / 2 = -((1 : Real) / 2) := by
          have h1eq : (1 : Real) = (1 : Real) / 2 + (1 : Real) / 2 := (Real.half_add_half 1).symm
          conv => lhs; arg 1; arg 1; rw [h1eq]
          rw [Real.neg_add, Real.add_assoc, Real.add_comm (-((1 : Real) / 2)) ((1 : Real) / 2), Real.add_neg_cancel, Real.add_zero]
        have h3 := Real.add_le_add (Real.le_refl (-(1 : Real))) h2
        rw [hneg] at h3
        exact Real.le_trans h1 h3
      have hre_diff : (F_coeff 0).re - (sumC (F_coeff_term 0) N).re ≤ ((F_coeff 0).re + (1 : Real) / 2) / 2 := by
        have h1 : (F_coeff 0).re - (sumC (F_coeff_term 0) N).re ≤ Real.abs ((sumC (F_coeff_term 0) N - F_coeff 0).re) := by
          rw [C.re_sub, Real.abs_sub_comm]; exact Real.le_abs_self _
        exact Real.le_trans h1 (Real.le_trans (C.abs_re_le _) hclose)
      have hge : (F_coeff 0).re + (1 : Real) / 2 ≤ (F_coeff 0).re - (sumC (F_coeff_term 0) N).re := by
        rw [Real.sub_eq_add_neg]
        have hneg := Real.neg_le_neg hpart_le; rw [Real.neg_neg] at hneg
        exact Real.add_le_add (Real.le_refl _) hneg
      have hbad := Real.le_trans hge hre_diff
      have hhalf : ((F_coeff 0).re + (1 : Real) / 2) / 2 < (F_coeff 0).re + (1 : Real) / 2 := by
        have := Real.add_lt_add_right hε2 (((F_coeff 0).re + (1 : Real) / 2) / 2)
        rwa [Real.zero_add, Real.half_add_half] at this
      exact Real.not_le_of_lt hhalf hbad
  have hneg := Real.neg_le_neg hre_le; rw [Real.neg_neg] at hneg
  exact Real.le_trans hneg (Real.le_trans (by rw [← Real.abs_neg]; exact Real.le_abs_self _) (C.abs_re_le (F_coeff 0)))

theorem F_zero_ne_zero : F_entire.val 0 ≠ 0 := fun h => by
  have hle := F_zero_abs_ge
  rw [h, C.abs_zero] at hle
  exact Real.not_le_of_lt (Real.div_pos Real.zero_lt_one Real.two_pos) hle

theorem F_deriv1_bound_on_disk_10 :
    ∃ M1 : Real, (0 : Real) < M1 ∧ ∀ z : C, C.abs z ≤ 10 → C.abs (F_entire.deriv 1 z) ≤ M1 := by
  have h40pos : (0 : Real) < 40 := Real.ofNat_lt_ofNat (show 0 < 40 by omega)
  obtain ⟨M, hM, hMb⟩ := F_coeff_entire 40 h40pos
  refine ⟨M * 2 + 1, Real.lt_of_le_of_lt (Real.mul_nonneg hM Real.two_pos.1) (by
    have := Real.add_lt_add_right Real.zero_lt_one (M * 2); rw [Real.zero_add, Real.add_comm 1] at this; exact this),
    fun z hz => ?_⟩
  have hsum := powerSeriesDeriv_hasSum F_coeff_entire 1 z
  obtain ⟨S, hS, hS_le⟩ := @exists_hasSumC_of_bounded (fun k => C.ofNat (descFact k 1) * F_coeff (k + 1) * z ^ k) (M * 2) (fun N => by
    have hterm : ∀ k : Nat, C.abs (C.ofNat (descFact k 1) * F_coeff (k + 1) * z ^ k) ≤ M * Real.inv ((2 : Real) ^ k) := fun k => by
      rw [C.abs_mul, C.abs_mul, C.abs_pow]
      have hdf : C.abs (C.ofNat (descFact k 1)) = Real.ofNat (k + 1) := by
        have hd : descFact k 1 = k + 1 := by unfold descFact; unfold descFact; omega
        rw [hd]; unfold C.ofNat; rw [C.abs_ofReal, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (k + 1)))]
      rw [hdf]
      -- (k + 1) * 10^k * 2^k = (k + 1) * 20^k ≤ 40^{k+1}
      have hnat : (k + 1) * 10 ^ k * 2 ^ k ≤ 40 ^ (k + 1) := by
        have h1 : k + 1 ≤ 2 ^ (k + 1) := by
          have hle := nat_le_two_pow k
          have h1_le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          rw [Nat.pow_succ]; omega
        have h20_all : ∀ n : Nat, 2 ^ (n + 1) * 10 ^ n * 2 ^ n = 2 * 40 ^ n := fun n => by
          induction n with
          | zero => decide
          | succ j ih =>
            have hpow1 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
            have hpow2 : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [Nat.pow_succ]; omega
            have hpow3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
            have hpow4 : 40 ^ (j + 1) = 40 * 40 ^ j := by rw [Nat.pow_succ]; omega
            rw [hpow1, hpow2, hpow4]
            have hrearr : 2 * 2 ^ (j + 1) * (10 * 10 ^ j) * 2 ^ (j + 1) = 40 * (2 ^ (j + 1) * 10 ^ j * 2 ^ j) := by
              rw [hpow3]; grind
            rw [hrearr, ih]; grind
        have h2 : 2 ^ (k + 1) * 10 ^ k * 2 ^ k ≤ 40 ^ (k + 1) := by
          rw [h20_all k, Nat.pow_succ]; omega
        exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ k) (Nat.mul_le_mul_right (10 ^ k) h1)) h2
      have hreal : Real.ofNat (k + 1) * (10 : Real) ^ k * (2 : Real) ^ k ≤ (40 : Real) ^ (k + 1) := by
        have hr := Real.ofNat_le_ofNat hnat
        rw [Real.ofNat_mul, Real.ofNat_mul, Real.ofNat_pow, Real.ofNat_pow, Real.ofNat_pow] at hr
        exact hr
      have h2kpos := Real.pow_pos Real.two_pos k
      have hzpow := Real.pow_le_pow_left (C.abs_nonneg z) hz k
      have s1 := Real.mul_le_mul_of_nonneg_left hzpow
        (Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (k + 1))) (C.abs_nonneg (F_coeff (k + 1))))
      have s2 : Real.ofNat (k + 1) * C.abs (F_coeff (k + 1)) * (10 : Real) ^ k =
          C.abs (F_coeff (k + 1)) * (Real.ofNat (k + 1) * (10 : Real) ^ k) := by
        rw [Real.mul_comm (Real.ofNat (k + 1)), Real.mul_assoc]
      rw [s2] at s1
      have hdiv : Real.ofNat (k + 1) * (10 : Real) ^ k ≤ (40 : Real) ^ (k + 1) * Real.inv ((2 : Real) ^ k) := by
        have hm := Real.mul_le_mul_of_nonneg_right hreal (Real.inv_pos h2kpos).1
        rwa [Real.mul_assoc, Real.mul_inv_cancel (fun h => h2kpos.2 h.symm), Real.mul_one] at hm
      have s3 := Real.le_trans s1 (Real.mul_le_mul_of_nonneg_left hdiv (C.abs_nonneg (F_coeff (k + 1))))
      rw [← Real.mul_assoc] at s3
      exact Real.le_trans s3 (Real.mul_le_mul_of_nonneg_right (hMb (k + 1)) (Real.inv_pos h2kpos).1)
    exact Real.le_trans (sumR_le_sumR hterm N) (by
      rw [sumR_mul_left]; exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le N) hM))
  have hSeq := TendstoC.unique hS hsum
  rw [hSeq] at hS_le
  exact Real.le_trans hS_le (by have := Real.add_le_add_right Real.zero_lt_one.1 (M * 2); rw [Real.zero_add, Real.add_comm 1] at this; exact this)

theorem F_unbounded_index : ¬ ∃ N : Nat, BoundedIndex1 F_entire N := fun ⟨N, hbi⟩ => by
  obtain ⟨C0, hC0, hgrowth⟩ := boundedIndex_growth hbi
  obtain ⟨M, hM⟩ := Real.archimedean C0
  -- Choose k = M + 6 + 9 * (N + 1) + 18 * (N + 1) + 1
  let k : Nat := M + 6 + 9 * (N + 1) + 18 * (N + 1) + 1
  let t : Real := 3 + Real.ofNat (6 * k)
  have ht_nn : (0 : Real) ≤ t := by
    dsimp only [t]; rw [← Real.zero_add (0 : Real)]
    exact Real.add_le_add (Real.ofNat_le_ofNat (show 0 ≤ 3 by omega)) (Real.ofNat_le_ofNat (Nat.zero_le _))
  have h1 := hgrowth t ht_nn
  -- Multiply both sides by t^2: LHS = C.normSq (Phi (C.ofReal t))
  have hlhs : t * t * C.normSq (F_entire.val (C.ofReal t)) = C.normSq (Phi (C.ofReal t)) := by
    have hmul : C.normSq (C.ofReal t * F_entire.val (C.ofReal t)) = C.normSq (C.ofReal t) * C.normSq (F_entire.val (C.ofReal t)) := by
      rw [← C.abs_sq, ← C.abs_sq, ← C.abs_sq, C.abs_mul, Real.mul_assoc, ← Real.mul_assoc (C.abs (F_entire.val _)),
          Real.mul_comm (C.abs (F_entire.val _)) (C.abs (C.ofReal t)), Real.mul_assoc (C.abs (C.ofReal t)), ← Real.mul_assoc]
    have hns_t : C.normSq (C.ofReal t) = t * t := by
      unfold C.normSq; change t * t + 0 * 0 = t * t; rw [Real.mul_zero, Real.add_zero]
    rw [← mul_F_eq_Phi (C.ofReal t), hmul, hns_t]
  have hlow : rexp (Real.ofNat (6 * k * k + 12 * k)) ≤ C.normSq (Phi (C.ofReal t)) := by
    rw [← C.abs_sq, Phi_three_add_six_k k]
    have hphi3 : (1 : Real) ≤ C.abs (Phi 3) := Real.le_trans (Real.ofNat_le_ofNat (show 1 ≤ 5 by omega)) Phi_three_abs_ge
    have hsq3 : (1 : Real) ≤ C.abs (Phi 3) * C.abs (Phi 3) := by
      have s1 := Real.mul_le_mul_of_nonneg_right hphi3 Real.zero_lt_one.1
      have s2 := Real.mul_le_mul_of_nonneg_left hphi3 (C.abs_nonneg (Phi 3))
      rw [Real.one_mul, Real.mul_one] at s1; rw [Real.mul_one] at s2
      exact Real.le_trans s1 s2
    have hrearr : (rexp (Real.ofNat (3 * k * k + 6 * k)) * C.abs (Phi 3)) *
        (rexp (Real.ofNat (3 * k * k + 6 * k)) * C.abs (Phi 3)) =
        rexp (Real.ofNat (6 * k * k + 12 * k)) * (C.abs (Phi 3) * C.abs (Phi 3)) := by
      have h6k : (3 * k * k + 6 * k) + (3 * k * k + 6 * k) = 6 * k * k + 12 * k := by grind
      rw [Real.mul_assoc, ← Real.mul_assoc (C.abs (Phi 3)), Real.mul_comm (C.abs (Phi 3)) (rexp _),
          Real.mul_assoc (rexp _), ← Real.mul_assoc, ← rexp_add, ← Real.ofNat_add, h6k]
    rw [hrearr]
    have := Real.mul_le_mul_of_nonneg_left hsq3 (rexp_pos (Real.ofNat (6 * k * k + 12 * k))).1
    rwa [Real.mul_one] at this
  -- Upper bound: t^2 * C0 * rexp (3*(N+1)*t) ≤ rexp (M + 6 + 12k + 9*(N+1) + 18*(N+1)*k)
  have hup : t * t * (C0 * rexp (Real.ofNat (3 * (N + 1)) * t)) ≤
      rexp (Real.ofNat (M + 6 + 12 * k + 9 * (N + 1) + 18 * (N + 1) * k)) := by
    have ht_le : t ≤ rexp t := Real.le_trans (by have := Real.add_le_add_right Real.zero_lt_one.1 t; rwa [Real.zero_add] at this) (rexp_ge_one_add ht_nn)
    have ht2_le : t * t ≤ rexp (t + t) := by
      rw [rexp_add]
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ht_le ht_nn) (Real.mul_le_mul_of_nonneg_left ht_le (rexp_pos t).1)
    have hC0_le : C0 ≤ rexp (Real.ofNat M) :=
      Real.le_trans hM (Real.le_trans (by have := Real.add_le_add_right Real.zero_lt_one.1 (Real.ofNat M); rwa [Real.zero_add] at this)
        (rexp_ge_one_add (Real.ofNat_le_ofNat (Nat.zero_le M))))
    have s1 := Real.mul_le_mul_of_nonneg_right hC0_le (rexp_pos (Real.ofNat (3 * (N + 1)) * t)).1
    have s2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right ht2_le (Real.mul_nonneg hC0.1 (rexp_pos _).1))
      (Real.mul_le_mul_of_nonneg_left s1 (rexp_pos (t + t)).1)
    rw [← rexp_add, ← rexp_add] at s2
    have hexp_eq : t + t + (Real.ofNat M + Real.ofNat (3 * (N + 1)) * t) =
        Real.ofNat (M + 6 + 12 * k + 9 * (N + 1) + 18 * (N + 1) * k) := by
      dsimp only [t]
      have ht_nat : (3 : Real) + Real.ofNat (6 * k) = Real.ofNat (3 + 6 * k) := (Real.ofNat_add 3 (6 * k)).symm
      rw [ht_nat, ← Real.ofNat_add, ← Real.ofNat_mul, ← Real.ofNat_add, ← Real.ofNat_add]
      congr 1; grind
    rwa [hexp_eq] at s2
  have hchain := Real.le_trans hlow (Real.le_trans (by rw [← hlhs]; exact Real.mul_le_mul_of_nonneg_left h1 (Real.sq_nonneg t)) hup)
  -- Contradiction: 6*k*k + 12*k > M + 6 + 12*k + 9*(N+1) + 18*(N+1)*k!
  have hgt : M + 6 + 12 * k + 9 * (N + 1) + 18 * (N + 1) * k < 6 * k * k + 12 * k := by
    have hk_eq : k = M + 6 + 9 * (N + 1) + 18 * (N + 1) + 1 := rfl
    have hk1 : 1 ≤ k := by omega
    have h1' : (M + 6 + 9 * (N + 1)) * 1 ≤ (M + 6 + 9 * (N + 1)) * k := Nat.mul_le_mul_left _ hk1
    have hmul : (M + 6 + 9 * (N + 1) + 18 * (N + 1) + 1) * k = k * k := by rw [← hk_eq]
    grind
  have hstrict : rexp (Real.ofNat (M + 6 + 12 * k + 9 * (N + 1) + 18 * (N + 1) * k)) <
      rexp (Real.ofNat (6 * k * k + 12 * k)) := by
    let a := Real.ofNat (M + 6 + 12 * k + 9 * (N + 1) + 18 * (N + 1) * k)
    let b := Real.ofNat (6 * k * k + 12 * k)
    have hpos_diff : (0 : Real) < b - a := Real.sub_pos_of_lt (Real.ofNat_lt_ofNat hgt)
    have hgt1 : (1 : Real) < rexp (b - a) :=
      Real.lt_of_lt_of_le (by have := Real.add_lt_add_right hpos_diff 1; rwa [Real.zero_add, Real.add_comm _ 1] at this)
        (rexp_ge_one_add hpos_diff.1)
    have hdiff_pos : (0 : Real) < rexp a * (rexp (b - a) - 1) :=
      Real.mul_pos (rexp_pos a) (Real.sub_pos_of_lt hgt1)
    have hexp_diff : rexp a * (rexp (b - a) - 1) = rexp b - rexp a := by
      rw [Real.sub_eq_add_neg, Real.mul_add, Real.mul_neg, Real.mul_one, ← rexp_add]
      have heq : a + (b - a) = b := by
        rw [Real.sub_eq_add_neg, Real.add_comm b, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
      rw [heq, ← Real.sub_eq_add_neg]
    rw [hexp_diff] at hdiff_pos
    exact Real.lt_of_sub_pos hdiff_pos
  exact Real.not_le_of_lt hstrict hchain

/-! ### Section 5C: Algebraic Jacobi Triple Product via the q-Binomial Theorem -/

def qBinom (r : Real) : Nat → Nat → Real
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, j + 1 => qBinom r m (j + 1) + r ^ (m - j) * qBinom r m j

theorem qBinom_eq_zero_of_lt (r : Real) : ∀ m j : Nat, m < j → qBinom r m j = 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ k =>
      change qBinom r m (k + 1) + r ^ (m - k) * qBinom r m k = 0
      rw [ih (k + 1) (by omega), ih k (by omega), Real.mul_zero, Real.add_zero]

def qFact (r : Real) : Nat → Real
  | 0 => 1
  | n + 1 => qFact r n * (1 - r ^ (n + 1))

theorem qFact_pos {r : Real} (hr0 : (0 : Real) < r) (hr1 : r < 1) : ∀ n : Nat, (0 : Real) < qFact r n := by
  have hrpow_le : ∀ k : Nat, r ^ (k + 1) ≤ r := fun k => by
    induction k with
    | zero => change 1 * r ≤ r; rw [Real.one_mul]; exact Real.le_refl r
    | succ j ihj =>
      change r ^ (j + 1) * r ≤ r
      have h1 := Real.mul_le_mul_of_nonneg_right ihj hr0.1
      have h2 := Real.mul_le_mul_of_nonneg_right hr1.1 hr0.1
      rw [Real.one_mul] at h2; exact Real.le_trans h1 h2
  intro n
  induction n with
  | zero => exact Real.zero_lt_one
  | succ k ih =>
    change (0 : Real) < qFact r k * (1 - r ^ (k + 1))
    exact Real.mul_pos ih (Real.sub_pos_of_lt (Real.lt_of_le_of_lt (hrpow_le k) hr1))

theorem qFact_nonneg {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r ≤ 1) : ∀ n : Nat, (0 : Real) ≤ qFact r n := fun n => by
  induction n with
  | zero => exact Real.zero_lt_one.1
  | succ j ihj =>
    have hrj : r ^ (j + 1) ≤ 1 := by
      rw [← Real.one_pow (j + 1)]; exact Real.pow_le_pow_left hr0 hr1 (j + 1)
    have hsub_nn : (0 : Real) ≤ 1 - r ^ (j + 1) := by
      have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hrj)
      rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
    exact Real.mul_nonneg ihj hsub_nn

theorem qFact_le_one {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r ≤ 1) : ∀ n : Nat, qFact r n ≤ 1 := by
  intro n
  induction n with
  | zero => exact Real.le_refl 1
  | succ k ih =>
    change qFact r k * (1 - r ^ (k + 1)) ≤ 1
    have hrnn : (0 : Real) ≤ r ^ (k + 1) := Real.pow_nonneg hr0 (k + 1)
    have h1sub : 1 - r ^ (k + 1) ≤ 1 := by
      have h := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hrnn)
      rwa [Real.neg_zero, Real.add_zero, ← Real.sub_eq_add_neg] at h
    have h1 := Real.mul_le_mul_of_nonneg_left h1sub (qFact_nonneg hr0 hr1 k)
    rw [Real.mul_one] at h1
    exact Real.le_trans h1 ih

theorem qFact_antitone {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r ≤ 1) :
    ∀ a b : Nat, a ≤ b → qFact r b ≤ qFact r a := fun a b hab => by
  induction hab with
  | refl => exact Real.le_refl _
  | @step j _ ih =>
    refine Real.le_trans ?_ ih
    change qFact r j * (1 - r ^ (j + 1)) ≤ qFact r j
    have hrnn : (0 : Real) ≤ r ^ (j + 1) := Real.pow_nonneg hr0 (j + 1)
    have h1sub : 1 - r ^ (j + 1) ≤ 1 := by
      have h := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hrnn)
      rwa [Real.neg_zero, Real.add_zero, ← Real.sub_eq_add_neg] at h
    have h1 := Real.mul_le_mul_of_nonneg_left h1sub (qFact_nonneg hr0 hr1 j)
    rwa [Real.mul_one] at h1

theorem qFact_ge_one_sub_sum {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r ≤ 1) :
    ∀ n : Nat, 1 - sumR (fun k => r ^ (k + 1)) n ≤ qFact r n := by
  intro n
  induction n with
  | zero =>
    change 1 - 0 ≤ 1
    rw [Real.sub_zero]; exact Real.le_refl 1
  | succ k ih =>
    change 1 - (sumR (fun i => r ^ (i + 1)) k + r ^ (k + 1)) ≤ qFact r k * (1 - r ^ (k + 1))
    have hsub_nn : (0 : Real) ≤ 1 - r ^ (k + 1) := by
      have hrk : r ^ (k + 1) ≤ 1 := by
        rw [← Real.one_pow (k + 1)]; exact Real.pow_le_pow_left hr0 hr1 (k + 1)
      have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hrk)
      rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
    have h1 := Real.mul_le_mul_of_nonneg_right ih hsub_nn
    -- (1 - S) * (1 - a) = 1 - (S + a) + S * a ≥ 1 - (S + a)
    let S := sumR (fun i => r ^ (i + 1)) k
    let a := r ^ (k + 1)
    have hS_nn : (0 : Real) ≤ S := sumR_nonneg (fun i => Real.pow_nonneg hr0 (i + 1)) k
    have ha_nn : (0 : Real) ≤ a := Real.pow_nonneg hr0 (k + 1)
    have hexp : (1 - S) * (1 - a) = (1 - (S + a)) + S * a := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
          Real.add_mul, Real.mul_add, Real.mul_add, Real.one_mul, Real.mul_one,
          Real.mul_neg, Real.one_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_add,
          Real.add_assoc (1 : Real), ← Real.add_assoc (-a), Real.add_comm (-a) (-S),
          Real.add_assoc (-S), ← Real.add_assoc (1 : Real), ← Real.add_assoc (1 + -S),
          Real.add_assoc (1 : Real) (-S) (-a)]
    have h2 : 1 - (S + a) ≤ (1 - S) * (1 - a) := by
      rw [hexp]
      have := Real.add_le_add (Real.le_refl (1 - (S + a))) (Real.mul_nonneg hS_nn ha_nn)
      rwa [Real.add_zero] at this
    exact Real.le_trans h2 h1

theorem qBinom_mul_qFact (r : Real) :
    ∀ m j : Nat, j ≤ m → qBinom r m j * qFact r j * qFact r (m - j) = qFact r m := by
  intro m
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change (1 : Real) * 1 * 1 = 1
    rw [Real.one_mul, Real.one_mul]
  | succ m ih =>
    intro j hj
    cases j with
    | zero =>
      change (1 : Real) * 1 * qFact r (m + 1) = qFact r (m + 1)
      rw [Real.one_mul, Real.one_mul]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        have hsub0 : j + 1 - (j + 1) = 0 := by omega
        have hjj : j - j = 0 := by omega
        rw [hsub0]
        change (qBinom r j (j + 1) + r ^ (j - j) * qBinom r j j) * (qFact r j * (1 - r ^ (j + 1))) * 1 =
            qFact r j * (1 - r ^ (j + 1))
        rw [qBinom_eq_zero_of_lt r j (j + 1) (by omega), hjj]
        have hr0 : r ^ 0 = 1 := rfl
        rw [hr0, Real.one_mul, Real.zero_add, Real.mul_one, ← Real.mul_assoc]
        have hih := ih j (Nat.le_refl j)
        rw [hjj] at hih
        change qBinom r j j * qFact r j * 1 = qFact r j at hih
        rw [Real.mul_one] at hih
        rw [hih]
      · have hjlt : j < m := by omega
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        rw [hsub1]
        change (qBinom r m (j + 1) + r ^ (m - j) * qBinom r m j) * qFact r (j + 1) * qFact r (m - j) =
            qFact r m * (1 - r ^ (m + 1))
        rw [Real.add_mul, Real.add_mul]
        -- Term 1: qBinom r m (j + 1) * qFact r (j + 1) * qFact r (m - j) = qFact r m * (1 - r ^ (m - j))
        have ht1 : qBinom r m (j + 1) * qFact r (j + 1) * qFact r (m - j) = qFact r m * (1 - r ^ (m - j)) := by
          conv => lhs; arg 2; rw [hsub2]
          change qBinom r m (j + 1) * qFact r (j + 1) * (qFact r (m - (j + 1)) * (1 - r ^ ((m - (j + 1)) + 1))) = _
          rw [← hsub2, ← Real.mul_assoc, ih (j + 1) (by omega)]
        -- Term 2: r ^ (m - j) * qBinom r m j * qFact r (j + 1) * qFact r (m - j) = qFact r m * (r ^ (m - j) * (1 - r ^ (j + 1)))
        have ht2 : r ^ (m - j) * qBinom r m j * qFact r (j + 1) * qFact r (m - j) =
            qFact r m * (r ^ (m - j) * (1 - r ^ (j + 1))) := by
          change r ^ (m - j) * qBinom r m j * (qFact r j * (1 - r ^ (j + 1))) * qFact r (m - j) = _
          have hih := ih j (Nat.le_of_lt hjlt)
          calc r ^ (m - j) * qBinom r m j * (qFact r j * (1 - r ^ (j + 1))) * qFact r (m - j)
              = (qBinom r m j * qFact r j * qFact r (m - j)) * (r ^ (m - j) * (1 - r ^ (j + 1))) := by
                have hswap : ∀ a b c d e : Real, a * b * (c * d) * e = (b * c * e) * (a * d) := fun a b c d e => by
                  rw [Real.mul_assoc a b, ← Real.mul_assoc b c d, ← Real.mul_assoc a (b * c) d,
                      Real.mul_comm (a * (b * c)) d, Real.mul_assoc d, Real.mul_comm d (a * (b * c) * e),
                      Real.mul_assoc a (b * c) e, Real.mul_comm a ((b * c) * e), Real.mul_assoc ((b * c) * e) a d]
                exact hswap _ _ _ _ _
            _ = qFact r m * (r ^ (m - j) * (1 - r ^ (j + 1))) := by rw [hih]
        rw [ht1, ht2, ← Real.mul_add]
        congr 1
        -- (1 - r^(m-j)) + r^(m-j) * (1 - r^(j+1)) = 1 - r^(m+1)
        have hpow : r ^ (m - j) * r ^ (j + 1) = r ^ (m + 1) := by
          rw [Real.pow_mul_pow]; congr 1; omega
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
            Real.mul_add, Real.mul_one, Real.mul_neg, hpow,
            Real.add_assoc (1 : Real), ← Real.add_assoc (-(r ^ (m - j))),
            Real.add_comm (-(r ^ (m - j))) (r ^ (m - j)), Real.add_neg_cancel, Real.zero_add]

def prodC (f : Nat → C) : Nat → C
  | 0 => 1
  | n + 1 => prodC f n * f n

theorem prodC_mul (f g : Nat → C) (n : Nat) :
    prodC (fun k => f k * g k) n = prodC f n * prodC g n := by
  induction n with
  | zero => change (1 : C) = 1 * 1; rw [C.one_mul]
  | succ k ih =>
    change prodC (fun i => f i * g i) k * (f k * g k) = (prodC f k * f k) * (prodC g k * g k)
    rw [ih, C.mul_assoc (prodC f k), ← C.mul_assoc (prodC g k), C.mul_comm (prodC g k) (f k),
        C.mul_assoc (f k), ← C.mul_assoc (prodC f k)]

theorem prodC_abs (f : Nat → C) (n : Nat) :
    C.abs (prodC f n) = (Nat.rec (1 : Real) (fun k acc => acc * C.abs (f k)) n) := by
  induction n with
  | zero =>
    change C.abs 1 = 1
    have h1 : (1 : C) = C.ofReal 1 := rfl
    rw [h1, C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
  | succ k ih =>
    change C.abs (prodC f k * f k) = _
    rw [C.abs_mul, ih]

theorem qBinom_theorem (r : Real) (u : C) (M : Nat) :
    prodC (fun k => 1 + C.ofReal (r ^ k) * u) M =
      sumC (fun j => C.ofReal (r ^ (j * (j - 1) / 2) * qBinom r M j) * u ^ j) (M + 1) := by
  have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
    C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
          (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
  have hofReal_add : ∀ a b : Real, C.ofReal (a + b) = C.ofReal a + C.ofReal b := fun a b =>
    C.ext rfl (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
  induction M with
  | zero =>
    change (1 : C) = 0 + C.ofReal (1 * 1) * 1
    rw [C.zero_add, Real.one_mul, C.mul_one]; rfl
  | succ M ih =>
    change prodC (fun k => 1 + C.ofReal (r ^ k) * u) M * (1 + C.ofReal (r ^ M) * u) = _
    rw [ih, C.mul_add, C.mul_one, C.mul_comm _ (C.ofReal (r ^ M) * u), ← sumC_mul_left]
    -- Split sumC f (M + 2) = f 0 + sumC (fun j => f (j + 1)) (M + 1)
    have hshift : ∀ (f : Nat → C) (n : Nat), sumC f (n + 1) = f 0 + sumC (fun j => f (j + 1)) n := fun f n => by
      induction n with
      | zero => change 0 + f 0 = f 0 + 0; rw [C.zero_add, C.add_zero]
      | succ k ihk =>
        change sumC f (k + 1) + f (k + 1) = f 0 + (sumC (fun j => f (j + 1)) k + f (k + 1))
        rw [ihk, C.add_assoc]
    -- Extend first sum from M + 1 to M + 2 (the (M + 1)-th term is 0 since qBinom r M (M + 1) = 0)
    have hext : sumC (fun j => C.ofReal (r ^ (j * (j - 1) / 2) * qBinom r M j) * u ^ j) (M + 1) =
        sumC (fun j => C.ofReal (r ^ (j * (j - 1) / 2) * qBinom r M j) * u ^ j) (M + 2) := by
      change _ = sumC _ (M + 1) + C.ofReal (r ^ ((M + 1) * M / 2) * qBinom r M (M + 1)) * u ^ (M + 1)
      rw [qBinom_eq_zero_of_lt r M (M + 1) (by omega), Real.mul_zero]
      have h0 : C.ofReal 0 = 0 := rfl
      rw [h0, C.zero_mul, C.add_zero]
    rw [hext, hshift _ (M + 1), C.add_assoc, ← sumC_add, hshift _ (M + 1)]
    congr 1
    · -- j = 0 term: qBinom r M 0 = 1 = qBinom r (M + 1) 0
      have h0M : qBinom r M 0 = 1 := by cases M <;> rfl
      have h0M1 : qBinom r (M + 1) 0 = 1 := rfl
      rw [h0M, h0M1]
    · -- j + 1 terms for j = 0 .. M
      have hsum_eq : ∀ n : Nat, n ≤ M + 1 →
          sumC (fun j => C.ofReal (r ^ ((j + 1) * j / 2) * qBinom r M (j + 1)) * u ^ (j + 1) +
            C.ofReal (r ^ M) * u * (C.ofReal (r ^ (j * (j - 1) / 2) * qBinom r M j) * u ^ j)) n =
          sumC (fun j => C.ofReal (r ^ ((j + 1) * j / 2) * qBinom r (M + 1) (j + 1)) * u ^ (j + 1)) n := fun n hn => by
        induction n with
        | zero => rfl
        | succ k ihk =>
          change sumC _ k + _ = sumC _ k + _
          rw [ihk (by omega)]
          congr 1
          have hkM : k ≤ M := by omega
          have hexp : M + k * (k - 1) / 2 = (k + 1) * k / 2 + (M - k) := by
            have hstep : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
              cases k with
              | zero => rfl
              | succ j =>
                have hsub : j + 1 - 1 = j := by omega
                have h2 : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by grind
                rw [hsub, h2]; omega
            omega
          have hrpow : r ^ M * r ^ (k * (k - 1) / 2) = r ^ ((k + 1) * k / 2) * r ^ (M - k) := by
            rw [Real.pow_mul_pow, Real.pow_mul_pow, hexp]
          have hterm2 : C.ofReal (r ^ M) * u * (C.ofReal (r ^ (k * (k - 1) / 2) * qBinom r M k) * u ^ k) =
              C.ofReal (r ^ ((k + 1) * k / 2) * (r ^ (M - k) * qBinom r M k)) * u ^ (k + 1) := by
            have hupow : u ^ (k + 1) = u ^ k * u := rfl
            rw [hupow, C.mul_comm (u ^ k) u, C.mul_assoc (C.ofReal (r ^ M)),
                ← C.mul_assoc u (C.ofReal (r ^ (k * (k - 1) / 2) * qBinom r M k)),
                C.mul_comm u (C.ofReal (r ^ (k * (k - 1) / 2) * qBinom r M k)),
                C.mul_assoc (C.ofReal (r ^ (k * (k - 1) / 2) * qBinom r M k)),
                ← C.mul_assoc (C.ofReal (r ^ M)), ← hofReal_mul, ← Real.mul_assoc (r ^ M), hrpow, Real.mul_assoc]
          dsimp only
          rw [hterm2, ← C.add_mul, ← hofReal_add, ← Real.mul_add]
          rfl
      exact hsum_eq (M + 1) (Nat.le_refl _)

/-! ### Finite Jacobi Product P_N(z) and Convergence to Φ(z) -/

noncomputable def rBase : Real := rexp (-(6 : Real))

theorem rBase_pos : (0 : Real) < rBase := rexp_pos (-(6 : Real))

theorem rBase_le : rBase ≤ (1 : Real) / 64 := rexp_neg_six_le

theorem rBase_lt_one : rBase < 1 := by
  have h164 : (1 : Real) / 64 < 1 := by
    have h64pos : (0 : Real) < 64 := Real.ofNat_lt_ofNat (show 0 < 64 by omega)
    have h1lt : (1 : Real) < 64 := Real.ofNat_lt_ofNat (show 1 < 64 by omega)
    have h := Real.sub_pos_of_lt h1lt
    have hm := Real.mul_pos h (Real.inv_pos h64pos)
    have heq : (64 - 1) * Real.inv 64 = 1 - (1 : Real) / 64 := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.mul_inv_cancel (fun h => h64pos.2 h.symm),
          Real.neg_mul, Real.div_def]
    rw [heq] at hm; exact Real.lt_of_sub_pos hm
  exact Real.lt_of_le_of_lt rBase_le h164

theorem rBase_pow (n : Nat) : rBase ^ n = rexp (-(Real.ofNat (6 * n))) := by
  unfold rBase
  rw [← rexp_nat_mul]
  congr 1
  rw [Real.mul_neg]
  congr 1
  change Real.ofNat n * Real.ofNat 6 = Real.ofNat (6 * n)
  rw [← Real.ofNat_mul n 6, Nat.mul_comm n 6]

theorem qFact_rBase_ge_half (n : Nat) : (1 : Real) / 2 ≤ qFact rBase n := by
  have h1 := qFact_ge_one_sub_sum rBase_pos.1 rBase_lt_one.1 n
  have hsum_le : sumR (fun k => rBase ^ (k + 1)) n ≤ (1 : Real) / 2 := by
    have hterm : ∀ k : Nat, rBase ^ (k + 1) ≤ ((1 : Real) / 4) * Real.inv ((2 : Real) ^ k) := fun k => by
      have h164 : rBase ^ (k + 1) ≤ ((1 : Real) / 64) ^ (k + 1) :=
        Real.pow_le_pow_left rBase_pos.1 rBase_le (k + 1)
      -- ((1/64)^(k+1)) ≤ (1/4) * (1/2)^k since (1/64) ≤ (1/4) and (1/64)^k ≤ (1/2)^k
      have hhalf_le : (1 : Real) / 64 ≤ (1 : Real) / 2 := by
        have hq64 : (64 : Q) ≠ 0 := Q.ofNat_ne_zero 64 (by omega)
        have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
        change Real.ofQ 1 / Real.ofQ 64 ≤ Real.ofQ 1 / Real.ofQ 2
        rw [← Real.ofQ_div_eq hq64, ← Real.ofQ_div_eq hq2]
        apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      have hqtr_le : (1 : Real) / 64 ≤ (1 : Real) / 4 := by
        have hq64 : (64 : Q) ≠ 0 := Q.ofNat_ne_zero 64 (by omega)
        have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
        change Real.ofQ 1 / Real.ofQ 64 ≤ Real.ofQ 1 / Real.ofQ 4
        rw [← Real.ofQ_div_eq hq64, ← Real.ofQ_div_eq hq4]
        apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      have hinv2_all : ∀ m : Nat, ((1 : Real) / 2) ^ m = Real.inv ((2 : Real) ^ m) := fun m => by
        induction m with
        | zero =>
          change (1 : Real) = Real.inv 1
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rw [Real.one_mul] at this; exact this.symm
        | succ j ih =>
          change ((1 : Real) / 2) ^ j * ((1 : Real) / 2) = Real.inv ((2 : Real) ^ j * 2)
          rw [ih, Real.div_def, Real.one_mul]
          have hp := Real.pow_pos Real.two_pos j
          have hp1 : (0 : Real) < (2 : Real) ^ j * 2 := Real.mul_pos hp Real.two_pos
          have h1' : ((2 : Real) ^ j * 2) * (Real.inv ((2 : Real) ^ j) * Real.inv 2) = 1 := by
            rw [Real.mul_assoc ((2 : Real) ^ j), ← Real.mul_assoc 2, Real.mul_comm 2 (Real.inv ((2 : Real) ^ j)),
                Real.mul_assoc (Real.inv ((2 : Real) ^ j)), Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
                Real.mul_one, Real.mul_inv_cancel (fun h => hp.2 h.symm)]
          calc Real.inv ((2 : Real) ^ j) * Real.inv 2
              = 1 * (Real.inv ((2 : Real) ^ j) * Real.inv 2) := (Real.one_mul _).symm
            _ = (Real.inv ((2 : Real) ^ j * 2) * ((2 : Real) ^ j * 2)) * (Real.inv ((2 : Real) ^ j) * Real.inv 2) := by
                rw [Real.mul_comm (Real.inv ((2 : Real) ^ j * 2)), Real.mul_inv_cancel (fun h => hp1.2 h.symm)]
            _ = Real.inv ((2 : Real) ^ j * 2) * (((2 : Real) ^ j * 2) * (Real.inv ((2 : Real) ^ j) * Real.inv 2)) := Real.mul_assoc _ _ _
            _ = Real.inv ((2 : Real) ^ j * 2) * 1 := by rw [h1']
            _ = Real.inv ((2 : Real) ^ j * 2) := Real.mul_one _
      have hinv2 := hinv2_all k
      have h64pos : (0 : Real) < 64 := Real.ofNat_lt_ofNat (show 0 < 64 by omega)
      have hpow_le : ((1 : Real) / 64) ^ k ≤ Real.inv ((2 : Real) ^ k) := by
        rw [← hinv2]; exact Real.pow_le_pow_left (Real.div_pos Real.zero_lt_one h64pos).1 hhalf_le k
      change rBase ^ (k + 1) ≤ ((1 : Real) / 4) * Real.inv ((2 : Real) ^ k)
      have hstep : ((1 : Real) / 64) ^ (k + 1) ≤ ((1 : Real) / 4) * Real.inv ((2 : Real) ^ k) := by
        change ((1 : Real) / 64) ^ k * ((1 : Real) / 64) ≤ _
        rw [Real.mul_comm ((1 : Real) / 4)]
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hpow_le (Real.div_pos Real.zero_lt_one h64pos).1)
          (Real.mul_le_mul_of_nonneg_left hqtr_le (Real.inv_pos (Real.pow_pos Real.two_pos k)).1)
      exact Real.le_trans h164 hstep
    have hs := sumR_le_sumR hterm n
    rw [sumR_mul_left] at hs
    have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
    have h2 := Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le n) (Real.div_pos Real.zero_lt_one h4pos).1
    have h142 : ((1 : Real) / 4) * 2 = (1 : Real) / 2 := by
      have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
      have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
      change (Real.ofQ 1 / Real.ofQ 4) * Real.ofQ 2 = Real.ofQ 1 / Real.ofQ 2
      rw [← Real.ofQ_div_eq hq4, ← Real.ofQ_div_eq hq2, ← Real.ofQ_mul]
      exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
    rw [h142] at h2
    exact Real.le_trans hs h2
  have h1sub : (1 : Real) / 2 ≤ 1 - sumR (fun k => rBase ^ (k + 1)) n := by
    have h := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hsum_le)
    have h12 : (1 : Real) + -((1 : Real) / 2) = (1 : Real) / 2 := by
      have h1eq : (1 : Real) = (1 : Real) / 2 + (1 : Real) / 2 := (Real.half_add_half 1).symm
      conv => lhs; arg 1; rw [h1eq]
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
    rwa [h12, ← Real.sub_eq_add_neg] at h
  exact Real.le_trans h1sub h1

noncomputable def P_N (N : Nat) (z : C) : C :=
  prodC (fun m => (1 - C.ofReal (rBase ^ m) * cexp z) * (1 - C.ofReal (rBase ^ (m + 1)) * cexp (-z))) N

noncomputable def cN (N : Nat) : Real :=
  qFact rBase N * qFact rBase N * Real.inv (qFact rBase (2 * N))

theorem cN_ge_half (N : Nat) : (1 : Real) / 2 ≤ cN N := by
  unfold cN
  have hposN := qFact_pos rBase_pos rBase_lt_one N
  have hpos2N := qFact_pos rBase_pos rBase_lt_one (2 * N)
  have hant : qFact rBase (2 * N) ≤ qFact rBase N := qFact_antitone rBase_pos.1 rBase_lt_one.1 N (2 * N) (by omega)
  have hinv_ge : Real.inv (qFact rBase N) ≤ Real.inv (qFact rBase (2 * N)) := by
    have hm := Real.mul_le_mul_of_nonneg_right hant (Real.mul_nonneg (Real.inv_pos hpos2N).1 (Real.inv_pos hposN).1)
    rw [← Real.mul_assoc (qFact rBase (2 * N)), Real.mul_inv_cancel (fun h => hpos2N.2 h.symm), Real.one_mul,
        Real.mul_comm (Real.inv (qFact rBase (2 * N))), ← Real.mul_assoc (qFact rBase N),
        Real.mul_inv_cancel (fun h => hposN.2 h.symm), Real.one_mul] at hm
    exact hm
  have hmul := Real.mul_le_mul_of_nonneg_left hinv_ge (Real.mul_nonneg hposN.1 hposN.1)
  rw [Real.mul_assoc, Real.mul_inv_cancel (fun h => hposN.2 h.symm), Real.mul_one] at hmul
  exact Real.le_trans (qFact_rBase_ge_half N) hmul

theorem prodC_add (f : Nat → C) (a b : Nat) :
    prodC f (a + b) = prodC f a * prodC (fun m => f (a + m)) b := by
  induction b with
  | zero => change prodC f a = prodC f a * 1; rw [C.mul_one]
  | succ k ih =>
    change prodC f (a + k) * f (a + k) = prodC f a * (prodC (fun m => f (a + m)) k * f (a + k))
    rw [ih, C.mul_assoc]

theorem prodC_congr {f g : Nat → C} {n : Nat} (h : ∀ k : Nat, k < n → f k = g k) :
    prodC f n = prodC g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change prodC f k * f k = prodC g k * g k
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodC_rev (f : Nat → C) (n : Nat) :
    prodC (fun k => f (n - 1 - k)) n = prodC f n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    -- Split prodC (fun k => f (m - k)) (m + 1) = f m * prodC (fun k => f (m - 1 - k)) m
    have hfirst : ∀ (g : Nat → C) (k : Nat), prodC g (k + 1) = g 0 * prodC (fun i => g (i + 1)) k := fun g k => by
      induction k with
      | zero => change 1 * g 0 = g 0 * 1; rw [C.one_mul, C.mul_one]
      | succ j ihj =>
        change prodC g (j + 1) * g (j + 1) = g 0 * (prodC (fun i => g (i + 1)) j * g (j + 1))
        rw [ihj, C.mul_assoc]
    rw [hfirst (fun k => f (m + 1 - 1 - k)) m]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have hrest : prodC (fun i => f (m + 1 - 1 - (i + 1))) m = prodC (fun i => f (m - 1 - i)) m :=
      prodC_congr fun i hi => by congr 1; omega
    rw [hrest, ih, C.mul_comm]; rfl

theorem altSign_sq (n : Nat) : altSign n * altSign n = 1 := by
  unfold altSign
  split
  · exact Real.one_mul 1
  · rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.one_mul]

theorem C.neg_neg (z : C) : -(-z) = z :=
  C.ext (Real.neg_neg z.re) (Real.neg_neg z.im)

theorem P_N_eq_qBinom_prod (N : Nat) (z : C) :
    P_N N z =
      C.ofReal (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * cexp (-(C.ofNat N * z)) *
        prodC (fun k => 1 + C.ofReal (rBase ^ k) * (-(C.ofReal (rexp (Real.ofNat (6 * N))) * cexp z))) (2 * N) := by
  have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
    C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
          (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
  have hofReal_neg : ∀ a : Real, C.ofReal (-a) = -C.ofReal a := fun a =>
    C.ext rfl (by change (0 : Real) = -0; rw [Real.neg_zero])
  have hmul_neg : ∀ u v : C, u * (-v) = -(u * v) := fun u v => C.ext
    (by change u.re * (-v.re) - u.im * (-v.im) = -(u.re * v.re - u.im * v.im)
        rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
    (by change u.re * (-v.im) + u.im * (-v.re) = -(u.re * v.im + u.im * v.re)
        rw [Real.mul_neg, Real.mul_neg, Real.neg_add])
  have hneg_mul : ∀ u v : C, (-u) * v = -(u * v) := fun u v => by rw [C.mul_comm, hmul_neg, C.mul_comm]
  let u : C := -(C.ofReal (rexp (Real.ofNat (6 * N))) * cexp z)
  have h2N : 2 * N = N + N := by omega
  rw [h2N, prodC_add]
  -- Second half: prodC (fun m => 1 + C.ofReal (rBase ^ (N + m)) * u) N = prodC (fun m => 1 - C.ofReal (rBase ^ m) * cexp z) N
  have hpart2 : prodC (fun m => 1 + C.ofReal (rBase ^ (N + m)) * u) N =
      prodC (fun m => 1 - C.ofReal (rBase ^ m) * cexp z) N := by
    apply prodC_congr; intro m _
    dsimp only [u]
    rw [hmul_neg, ← C.sub_eq_add_neg, ← C.mul_assoc, ← hofReal_mul, rBase_pow, rBase_pow, ← rexp_add]
    congr 3
    have hnat : 6 * (N + m) = 6 * N + 6 * m := by omega
    rw [hnat, Real.ofNat_add, Real.neg_add, Real.add_comm (-(Real.ofNat (6 * N))),
        Real.add_assoc, Real.add_comm (-(Real.ofNat (6 * N))), Real.add_neg_cancel, Real.add_zero]
  -- First half: for k < N, 1 + C.ofReal (rBase ^ k) * u = -(C.ofReal (rexp (6*(N-k))) * cexp z) * (1 - C.ofReal (rBase ^ (N - k)) * cexp (-z))
  have hpart1_factor : ∀ k : Nat, k < N →
      1 + C.ofReal (rBase ^ k) * u =
        (-(C.ofReal (rexp (Real.ofNat (6 * (N - k)))) * cexp z)) *
          (1 - C.ofReal (rBase ^ (N - k)) * cexp (-z)) := fun k hk => by
    dsimp only [u]
    have hexp_eq : rBase ^ k * rexp (Real.ofNat (6 * N)) = rexp (Real.ofNat (6 * (N - k))) := by
      rw [rBase_pow, ← rexp_add]
      congr 1
      have hnat : 6 * N = 6 * k + 6 * (N - k) := by omega
      rw [hnat, Real.ofNat_add, ← Real.add_assoc, Real.add_comm (-(Real.ofNat (6 * k))), Real.add_neg_cancel, Real.zero_add]
    have hcancel : (C.ofReal (rexp (Real.ofNat (6 * (N - k)))) * cexp z) *
        (C.ofReal (rBase ^ (N - k)) * cexp (-z)) = 1 := by
      rw [C.mul_assoc (C.ofReal _), ← C.mul_assoc (cexp z), C.mul_comm (cexp z) (C.ofReal _),
          C.mul_assoc (C.ofReal _), ← C.mul_assoc (C.ofReal _), ← hofReal_mul, ← cexp_add,
          C.add_neg_cancel, cexp_zero, C.mul_one, rBase_pow, ← rexp_add, Real.add_neg_cancel, rexp_zero]; rfl
    rw [hmul_neg, ← C.mul_assoc, ← hofReal_mul, hexp_eq, C.sub_eq_add_neg (1 : C),
        C.mul_add, C.mul_one, hmul_neg, hneg_mul, C.neg_neg, hcancel, C.add_comm]
  have hpart1 : prodC (fun k => 1 + C.ofReal (rBase ^ k) * u) N =
      (C.ofReal (altSign N * rexp (Real.ofNat (3 * N * (N + 1)))) * cexp (C.ofNat N * z)) *
        prodC (fun m => 1 - C.ofReal (rBase ^ (m + 1)) * cexp (-z)) N := by
    rw [prodC_congr hpart1_factor, prodC_mul]
    congr 1
    · -- Product of -(C.ofReal (rexp (6*(N-k))) * cexp z) over k = 0 .. N-1
      -- Reverse index: k ↦ N - 1 - k gives m + 1 for m = 0 .. N-1!
      have hrev := prodC_rev (fun m => -(C.ofReal (rexp (Real.ofNat (6 * (m + 1)))) * cexp z)) N
      have hcongr : prodC (fun k => -(C.ofReal (rexp (Real.ofNat (6 * (N - k)))) * cexp z)) N =
          prodC (fun k => -(C.ofReal (rexp (Real.ofNat (6 * (N - 1 - k + 1)))) * cexp z)) N :=
        prodC_congr fun k hk => by have hidx : N - k = N - 1 - k + 1 := by omega
                                   rw [hidx]
      rw [hcongr, hrev]
      -- Induction on n : prodC (fun m => -(C.ofReal (rexp (6*(m+1))) * cexp z)) n = C.ofReal (altSign n * rexp (3*n*(n+1))) * cexp (C.ofNat n * z)
      have hind : ∀ n : Nat,
          prodC (fun m => -(C.ofReal (rexp (Real.ofNat (6 * (m + 1)))) * cexp z)) n =
            C.ofReal (altSign n * rexp (Real.ofNat (3 * n * (n + 1)))) * cexp (C.ofNat n * z) := fun n => by
        induction n with
        | zero =>
          change (1 : C) = C.ofReal (1 * rexp 0) * cexp (0 * z)
          rw [rexp_zero, Real.one_mul, C.zero_mul, cexp_zero, C.mul_one]; rfl
        | succ j ih =>
          change prodC _ j * (-(C.ofReal (rexp (Real.ofNat (6 * (j + 1)))) * cexp z)) = _
          rw [ih, hmul_neg, C.mul_assoc (C.ofReal _), ← C.mul_assoc (cexp _),
              C.mul_comm (cexp _) (C.ofReal _), C.mul_assoc (C.ofReal _),
              ← C.mul_assoc (C.ofReal _), ← hofReal_mul, ← cexp_add, ← hneg_mul, ← hofReal_neg]
          congr 1
          · congr 1
            rw [Real.mul_assoc, ← rexp_add, ← Real.ofNat_add, ← Real.neg_mul, ← altSign_succ]
            congr 2; congr 1; grind
          · congr 1
            have hj1 : C.ofNat (j + 1) = C.ofNat j + 1 :=
              C.ext (Real.ofNat_add j 1) (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
            rw [hj1, C.add_mul, C.one_mul]
      exact hind N
    · -- Second factor: prodC (fun k => 1 - C.ofReal (rBase ^ (N - k)) * cexp (-z)) N = prodC (fun m => 1 - C.ofReal (rBase ^ (m + 1)) * cexp (-z)) N
      have hcongr : prodC (fun k => 1 - C.ofReal (rBase ^ (N - k)) * cexp (-z)) N =
          prodC (fun k => 1 - C.ofReal (rBase ^ (N - 1 - k + 1)) * cexp (-z)) N :=
        prodC_congr fun k hk => by have hidx : N - k = N - 1 - k + 1 := by omega
                                   rw [hidx]
      rw [hcongr]
      exact prodC_rev (fun m => 1 - C.ofReal (rBase ^ (m + 1)) * cexp (-z)) N
  rw [hpart1, hpart2]
  -- Cancel prefactors: C.ofReal (altSign N * rexp (-3N(N+1))) * cexp (-Nz) * (C.ofReal (altSign N * rexp (3N(N+1))) * cexp (Nz)) = 1
  have hcancel_pre : (C.ofReal (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * cexp (-(C.ofNat N * z))) *
      (C.ofReal (altSign N * rexp (Real.ofNat (3 * N * (N + 1)))) * cexp (C.ofNat N * z)) = 1 := by
    rw [C.mul_assoc (C.ofReal _), ← C.mul_assoc (cexp _), C.mul_comm (cexp _) (C.ofReal _),
        C.mul_assoc (C.ofReal _), ← C.mul_assoc (C.ofReal _), ← hofReal_mul, ← cexp_add,
        C.add_comm (-(C.ofNat N * z)), C.add_neg_cancel, cexp_zero, C.mul_one]
    have hr1 : (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) *
        (altSign N * rexp (Real.ofNat (3 * N * (N + 1)))) = 1 := by
      rw [Real.mul_assoc (altSign N), ← Real.mul_assoc (rexp _), Real.mul_comm (rexp _) (altSign N),
          Real.mul_assoc (altSign N), ← Real.mul_assoc (altSign N), altSign_sq, Real.one_mul,
          ← rexp_add, Real.add_comm (-(Real.ofNat _)), Real.add_neg_cancel, rexp_zero]
    rw [hr1]; rfl
  rw [← C.mul_assoc (C.ofReal _ * cexp _), ← C.mul_assoc (C.ofReal _ * cexp _), hcancel_pre, C.one_mul,
      C.mul_comm, ← prodC_mul]
  rfl

theorem qFact_sq_le_mul {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r ≤ 1) (N d : Nat) (hd : d ≤ N) :
    qFact r N * qFact r N ≤ qFact r (N - d) * qFact r (N + d) := by
  induction d with
  | zero =>
    have h0 : N - 0 = N := by omega
    have h1 : N + 0 = N := by omega
    rw [h0, h1]; exact Real.le_refl _
  | succ k ih =>
    have hk : k ≤ N := by omega
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    have hadd : N + (k + 1) = (N + k) + 1 := by omega
    -- Show qFact r (N - k) * qFact r (N + k) ≤ qFact r (N - (k + 1)) * qFact r (N + (k + 1))
    -- LHS = qFact r (N - (k+1)) * (1 - r^(N-k)) * qFact r (N + k)
    -- RHS = qFact r (N - (k+1)) * (qFact r (N + k) * (1 - r^(N + k + 1)))
    -- Since N - k ≤ N + k + 1, r^(N + k + 1) ≤ r^(N - k), so 1 - r^(N - k) ≤ 1 - r^(N + k + 1)!
    have hr_le : r ^ (N + k + 1) ≤ r ^ (N - k) := by
      have hpow_anti : ∀ a b : Nat, a ≤ b → r ^ b ≤ r ^ a := fun a b hab => by
        induction hab with
        | refl => exact Real.le_refl _
        | @step j _ ihj =>
          refine Real.le_trans ?_ ihj
          change r ^ j * r ≤ r ^ j
          have := Real.mul_le_mul_of_nonneg_left hr1 (Real.pow_nonneg hr0 j)
          rwa [Real.mul_one] at this
      exact hpow_anti (N - k) (N + k + 1) (by omega)
    have h1sub : 1 - r ^ (N - k) ≤ 1 - r ^ (N + k + 1) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]
      exact Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg hr_le)
    have hstep : qFact r (N - k) * qFact r (N + k) ≤ qFact r (N - (k + 1)) * qFact r (N + (k + 1)) := by
      rw [hadd]
      conv => lhs; arg 1; rw [hsub]
      change (qFact r (N - (k + 1)) * (1 - r ^ ((N - (k + 1)) + 1))) * qFact r (N + k) ≤
          qFact r (N - (k + 1)) * (qFact r (N + k) * (1 - r ^ (N + k + 1)))
      rw [← hsub, Real.mul_assoc (qFact r (N - (k + 1))), Real.mul_comm (1 - r ^ (N - k)) (qFact r (N + k)),
          ← Real.mul_assoc (qFact r (N - (k + 1))), ← Real.mul_assoc (qFact r (N - (k + 1)))]
      exact Real.mul_le_mul_of_nonneg_left h1sub (Real.mul_nonneg (qFact_nonneg hr0 hr1 _) (qFact_nonneg hr0 hr1 _))
    exact Real.le_trans (ih hk) hstep

theorem qFact_div_ge_one_sub {r : Real} (hr0 : (0 : Real) < r) (hr1 : r < 1) (N d : Nat) (hd : d ≤ N) :
    1 - Real.ofNat d * r ^ (N - d + 1) ≤ qFact r N * Real.inv (qFact r (N - d)) := by
  -- Induction on d: qFact r N / qFact r (N - d) = ∏_{t=1}^d (1 - r^{N-d+t}) ≥ 1 - d * r^{N-d+1}
  induction d with
  | zero =>
    have h0 : N - 0 = N := by omega
    rw [h0, Real.mul_inv_cancel (fun h => (qFact_pos hr0 hr1 N).2 h.symm)]
    change 1 - 0 * _ ≤ 1
    rw [Real.zero_mul, Real.sub_zero]; exact Real.le_refl 1
  | succ k ih =>
    have hk : k ≤ N := by omega
    have hih := ih hk
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    -- qFact r N * inv (qFact r (N - (k+1))) = (qFact r N * inv (qFact r (N - k))) * (1 - r ^ (N - k))
    have hstep_eq : qFact r N * Real.inv (qFact r (N - (k + 1))) =
        (qFact r N * Real.inv (qFact r (N - k))) * (1 - r ^ (N - k)) := by
      have hpos1 := qFact_pos hr0 hr1 (N - k)
      have hpos2 := qFact_pos hr0 hr1 (N - (k + 1))
      have hq : qFact r (N - k) = qFact r (N - (k + 1)) * (1 - r ^ (N - k)) := by
        conv => lhs; rw [hsub]
        change qFact r (N - (k + 1)) * (1 - r ^ ((N - (k + 1)) + 1)) = _
        rw [← hsub]
      have h1 : qFact r (N - k) * Real.inv (qFact r (N - (k + 1))) = 1 - r ^ (N - k) := by
        rw [hq, Real.mul_comm (qFact r (N - (k + 1))), Real.mul_assoc,
            Real.mul_inv_cancel (fun h => hpos2.2 h.symm), Real.mul_one]
      rw [Real.mul_assoc, ← h1, ← Real.mul_assoc (Real.inv (qFact r (N - k))),
          Real.mul_comm (Real.inv (qFact r (N - k))), Real.mul_inv_cancel (fun h => hpos1.2 h.symm), Real.one_mul]
    rw [hstep_eq]
    have hr_le : r ^ (N - k + 1) ≤ r ^ (N - (k + 1) + 1) := by
      have heq : N - (k + 1) + 1 = N - k := by omega
      rw [heq]
      change r ^ (N - k) * r ≤ r ^ (N - k)
      have := Real.mul_le_mul_of_nonneg_left hr1.1 (Real.pow_nonneg hr0.1 (N - k))
      rwa [Real.mul_one] at this
    have h1sub_nn : (0 : Real) ≤ 1 - r ^ (N - k) := by
      have hrlt : r ^ (N - k) ≤ 1 := by rw [← Real.one_pow (N - k)]; exact Real.pow_le_pow_left hr0.1 hr1.1 (N - k)
      have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hrlt)
      rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
    have hmul := Real.mul_le_mul_of_nonneg_right hih h1sub_nn
    -- (1 - k * r^{N-k+1}) * (1 - r^{N-k}) ≥ 1 - (k * r^{N-k+1} + r^{N-k}) ≥ 1 - (k+1) * r^{N-k}
    let A := Real.ofNat k * r ^ (N - k + 1)
    let B := r ^ (N - k)
    have hA_nn : (0 : Real) ≤ A := Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le k)) (Real.pow_nonneg hr0.1 _)
    have hB_nn : (0 : Real) ≤ B := Real.pow_nonneg hr0.1 _
    have hexp : (1 - A) * (1 - B) = (1 - (A + B)) + A * B := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
          Real.add_mul, Real.mul_add, Real.mul_add, Real.one_mul, Real.mul_one,
          Real.mul_neg, Real.one_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_add,
          Real.add_assoc (1 : Real), ← Real.add_assoc (-B), Real.add_comm (-B) (-A),
          Real.add_assoc (-A), ← Real.add_assoc (1 : Real), ← Real.add_assoc (1 + -A),
          Real.add_assoc (1 : Real) (-A) (-B)]
    have hge1 : 1 - (A + B) ≤ (1 - A) * (1 - B) := by
      rw [hexp]; have := Real.add_le_add (Real.le_refl (1 - (A + B))) (Real.mul_nonneg hA_nn hB_nn); rwa [Real.add_zero] at this
    have hAB_le : A + B ≤ Real.ofNat (k + 1) * r ^ (N - (k + 1) + 1) := by
      have heq : N - (k + 1) + 1 = N - k := by omega
      dsimp only [A, B]
      rw [Real.ofNat_add k 1, Real.ofNat_one, Real.add_mul, Real.one_mul]
      exact Real.add_le_add (Real.mul_le_mul_of_nonneg_left hr_le (Real.ofNat_le_ofNat (Nat.zero_le k)))
        (by rw [heq]; exact Real.le_refl _)
    have hge2 : 1 - Real.ofNat (k + 1) * r ^ (N - (k + 1) + 1) ≤ 1 - (A + B) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]
      exact Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg hAB_le)
    exact Real.le_trans hge2 (Real.le_trans hge1 hmul)

noncomputable def alphaN (N j : Nat) : Real := cN N * qBinom rBase (2 * N) j

theorem alphaN_eq (N j : Nat) (hj : j ≤ 2 * N) :
    alphaN N j = (qFact rBase N * qFact rBase N) * Real.inv (qFact rBase j * qFact rBase (2 * N - j)) := by
  unfold alphaN cN
  have hpos2N := qFact_pos rBase_pos rBase_lt_one (2 * N)
  have hposj := qFact_pos rBase_pos rBase_lt_one j
  have hpos2Nj := qFact_pos rBase_pos rBase_lt_one (2 * N - j)
  have hbm := qBinom_mul_qFact rBase (2 * N) j hj
  -- qBinom (2*N) j = qFact (2*N) * inv (qFact j * qFact (2*N - j))
  have hq : qBinom rBase (2 * N) j = qFact rBase (2 * N) * Real.inv (qFact rBase j * qFact rBase (2 * N - j)) := by
    have hmul := congrArg (· * Real.inv (qFact rBase j * qFact rBase (2 * N - j))) hbm
    rw [Real.mul_assoc (qBinom rBase (2 * N) j),
        Real.mul_assoc (qBinom rBase (2 * N) j),
        Real.mul_inv_cancel (fun h => (Real.mul_pos hposj hpos2Nj).2 h.symm),
        Real.mul_one] at hmul
    exact hmul
  rw [hq, Real.mul_assoc (qFact rBase N * qFact rBase N),
      ← Real.mul_assoc (Real.inv (qFact rBase (2 * N))),
      Real.mul_comm (Real.inv (qFact rBase (2 * N))),
      Real.mul_inv_cancel (fun h => hpos2N.2 h.symm), Real.one_mul]

theorem alphaN_bounds (N d : Nat) (hd : d ≤ N) :
    1 - Real.ofNat d * rBase ^ (N - d + 1) ≤ alphaN N (N - d) ∧
    alphaN N (N - d) ≤ 1 ∧
    alphaN N (N + d) = alphaN N (N - d) := by
  have h2Nsub1 : 2 * N - (N - d) = N + d := by omega
  have h2Nsub2 : 2 * N - (N + d) = N - d := by omega
  have heq1 := alphaN_eq N (N - d) (by omega)
  have heq2 := alphaN_eq N (N + d) (by omega)
  rw [h2Nsub1] at heq1
  rw [h2Nsub2, Real.mul_comm (qFact rBase (N + d))] at heq2
  have hsym : alphaN N (N + d) = alphaN N (N - d) := by rw [heq1, heq2]
  have hpos_den := Real.mul_pos (qFact_pos rBase_pos rBase_lt_one (N - d)) (qFact_pos rBase_pos rBase_lt_one (N + d))
  have hle1 : alphaN N (N - d) ≤ 1 := by
    rw [heq1]
    have hsq := qFact_sq_le_mul rBase_pos.1 rBase_lt_one.1 N d hd
    have hm := Real.mul_le_mul_of_nonneg_right hsq (Real.inv_pos hpos_den).1
    rwa [Real.mul_inv_cancel (fun h => hpos_den.2 h.symm)] at hm
  have hge : 1 - Real.ofNat d * rBase ^ (N - d + 1) ≤ alphaN N (N - d) := by
    rw [heq1]
    have hpos_m := qFact_pos rBase_pos rBase_lt_one (N - d)
    have hpos_p := qFact_pos rBase_pos rBase_lt_one (N + d)
    have hpos_N := qFact_pos rBase_pos rBase_lt_one N
    have hanti : qFact rBase (N + d) ≤ qFact rBase N := qFact_antitone rBase_pos.1 rBase_lt_one.1 N (N + d) (by omega)
    -- (qFact N * qFact N) * inv (qFact (N-d) * qFact (N+d)) ≥ qFact N * inv (qFact (N-d))
    have hinv_split : Real.inv (qFact rBase (N - d) * qFact rBase (N + d)) =
        Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d)) := by
      have h1 : (qFact rBase (N - d) * qFact rBase (N + d)) *
          (Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d))) = 1 := by
        rw [Real.mul_assoc (qFact rBase (N - d)), ← Real.mul_assoc (qFact rBase (N + d)),
            Real.mul_comm (qFact rBase (N + d)) (Real.inv (qFact rBase (N - d))),
            Real.mul_assoc (Real.inv (qFact rBase (N - d))),
            Real.mul_inv_cancel (fun h => hpos_p.2 h.symm), Real.mul_one,
            Real.mul_inv_cancel (fun h => hpos_m.2 h.symm)]
      calc Real.inv (qFact rBase (N - d) * qFact rBase (N + d))
          = Real.inv (qFact rBase (N - d) * qFact rBase (N + d)) * 1 := (Real.mul_one _).symm
        _ = Real.inv (qFact rBase (N - d) * qFact rBase (N + d)) *
            ((qFact rBase (N - d) * qFact rBase (N + d)) * (Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d)))) := by rw [h1]
        _ = (Real.inv (qFact rBase (N - d) * qFact rBase (N + d)) * (qFact rBase (N - d) * qFact rBase (N + d))) *
            (Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d))) := (Real.mul_assoc _ _ _).symm
        _ = 1 * (Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d))) := by
            rw [Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h => hpos_den.2 h.symm)]
        _ = Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d)) := Real.one_mul _
    rw [hinv_split]
    have hrearr : (qFact rBase N * qFact rBase N) * (Real.inv (qFact rBase (N - d)) * Real.inv (qFact rBase (N + d))) =
        (qFact rBase N * Real.inv (qFact rBase (N - d))) * (qFact rBase N * Real.inv (qFact rBase (N + d))) := by
      have h4swap : ∀ a b c d : Real, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Real.mul_assoc a, ← Real.mul_assoc b, Real.mul_comm b c, Real.mul_assoc c, ← Real.mul_assoc a]
      exact h4swap _ _ _ _
    rw [hrearr]
    have hge1 : (1 : Real) ≤ qFact rBase N * Real.inv (qFact rBase (N + d)) := by
      have hm := Real.mul_le_mul_of_nonneg_right hanti (Real.inv_pos hpos_p).1
      rwa [Real.mul_inv_cancel (fun h => hpos_p.2 h.symm)] at hm
    have hstep := Real.mul_le_mul_of_nonneg_left hge1 (Real.mul_nonneg hpos_N.1 (Real.inv_pos hpos_m).1)
    rw [Real.mul_one] at hstep
    exact Real.le_trans (qFact_div_ge_one_sub rBase_pos rBase_lt_one N d hd) hstep
  exact ⟨hge, hle1, hsym⟩

theorem jacobi_triple_product_limit (z : C) :
    TendstoC (fun N => C.ofReal (cN N) * P_N N z) (Phi z) := by
  have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
    C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
          (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
  have hofReal_neg : ∀ a : Real, C.ofReal (-a) = -C.ofReal a := fun a =>
    C.ext rfl (by change (0 : Real) = -0; rw [Real.neg_zero])
  have hmul_neg : ∀ u v : C, u * (-v) = -(u * v) := fun u v => C.ext
    (by change u.re * (-v.re) - u.im * (-v.im) = -(u.re * v.re - u.im * v.im)
        rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
    (by change u.re * (-v.im) + u.im * (-v.re) = -(u.re * v.im + u.im * v.re)
        rw [Real.mul_neg, Real.mul_neg, Real.neg_add])
  have hneg_mul : ∀ u v : C, (-u) * v = -(u * v) := fun u v => by rw [C.mul_comm, hmul_neg, C.mul_comm]
  -- Define single positive/negative terms of Phi(z):
  let aNeg (m : Nat) : C := C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1))))) * cexp (-(C.ofNat m * z))
  let aPos (m : Nat) : C := C.ofReal (altSign m * rexp (-(Real.ofNat (3 * m * (m + 1))))) * cexp (C.ofNat (m + 1) * z)
  have hpair : ∀ m : Nat, phiPairTerm m z = aNeg m - aPos m := fun m => by
    unfold phiPairTerm; dsimp only [aNeg, aPos]
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add, hmul_neg]
  -- Show for any N, C.ofReal (cN N) * P_N N z = sumC (fun m => C.ofReal (alphaN N (N - m)) * aNeg m - C.ofReal (alphaN N (N + m + 1)) * aPos m) N + C.ofReal (alphaN N 0) * aNeg N
  have hdecomp : ∀ N : Nat,
      C.ofReal (cN N) * P_N N z =
        sumC (fun m => C.ofReal (alphaN N (N - m)) * aNeg m - C.ofReal (alphaN N (N + m + 1)) * aPos m) N +
        C.ofReal (alphaN N 0) * aNeg N := fun N => by
    let u : C := -(C.ofReal (rexp (Real.ofNat (6 * N))) * cexp z)
    let pre : C := C.ofReal (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * cexp (-(C.ofNat N * z))
    rw [P_N_eq_qBinom_prod N z, qBinom_theorem rBase u (2 * N)]
    rw [← C.mul_assoc (C.ofReal (cN N)) pre, ← sumC_mul_left]
    -- Identify the j-th summand G j := C.ofReal (cN N) * pre * (C.ofReal (rBase^(j*(j-1)/2) * qBinom rBase (2*N) j) * u^j)
    let G (j : Nat) : C :=
      C.ofReal (cN N) * pre * (C.ofReal (rBase ^ (j * (j - 1) / 2) * qBinom rBase (2 * N) j) * u ^ j)
    -- Helper: u ^ j = C.ofReal (altSign j * rexp (6*N*j)) * cexp (C.ofNat j * z)
    have hu_pow : ∀ j : Nat, u ^ j = C.ofReal (altSign j * rexp (Real.ofNat (6 * N * j))) * cexp (C.ofNat j * z) := fun j => by
      induction j with
      | zero =>
        change (1 : C) = C.ofReal (1 * rexp 0) * cexp (0 * z)
        rw [rexp_zero, Real.one_mul, C.zero_mul, cexp_zero, C.mul_one]; rfl
      | succ k ih =>
        change u ^ k * u = _
        rw [ih]; dsimp only [u]
        rw [hmul_neg, C.mul_assoc (C.ofReal _), ← C.mul_assoc (cexp _),
            C.mul_comm (cexp _) (C.ofReal _), C.mul_assoc (C.ofReal _),
            ← C.mul_assoc (C.ofReal _), ← hofReal_mul, ← cexp_add, ← hneg_mul, ← hofReal_neg]
        congr 1
        · congr 1
          rw [Real.mul_assoc, ← rexp_add, ← Real.ofNat_add, ← Real.neg_mul, ← altSign_succ]
          congr 1
        · congr 1
          have hk1 : C.ofNat (k + 1) = C.ofNat k + 1 :=
            C.ext (Real.ofNat_add k 1) (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
          rw [hk1, C.add_mul, C.one_mul]
    -- Helper: altSign a * altSign b = altSign (a + b) and altSign (N - m) * altSign N = altSign m
    have halt_add : ∀ a b : Nat, altSign a * altSign b = altSign (a + b) := fun a b => by
      induction b with
      | zero => change altSign a * 1 = altSign a; rw [Real.mul_one]
      | succ k ih =>
        have h : a + (k + 1) = (a + k) + 1 := by omega
        rw [h, altSign_succ, altSign_succ, Real.mul_neg, ih]
    -- Check G (N - m) = C.ofReal (alphaN N (N - m)) * aNeg m for m ≤ N
    have hG_neg : ∀ m : Nat, m ≤ N → G (N - m) = C.ofReal (alphaN N (N - m)) * aNeg m := fun m hm => by
      dsimp only [G, pre, aNeg]; unfold alphaN
      rw [hu_pow (N - m)]
      -- Combine all C.ofReal factors and cexp factors
      have hcexp_comb : cexp (-(C.ofNat N * z)) * cexp (C.ofNat (N - m) * z) = cexp (-(C.ofNat m * z)) := by
        rw [← cexp_add]; congr 1
        have hN : C.ofNat N = C.ofNat (N - m) + C.ofNat m :=
          C.ext (by change Real.ofNat N = Real.ofNat (N - m) + Real.ofNat m; rw [← Real.ofNat_add]; congr 1; omega)
                (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
        rw [hN, C.add_mul]
        have hneg_add : -(C.ofNat (N - m) * z + C.ofNat m * z) = -(C.ofNat (N - m) * z) + -(C.ofNat m * z) :=
          C.ext (Real.neg_add _ _) (Real.neg_add _ _)
        rw [hneg_add, C.add_comm (-(C.ofNat (N - m) * z)), C.add_assoc, C.add_comm (-(C.ofNat (N - m) * z)),
            C.add_neg_cancel, C.add_zero]
      have hrearr : C.ofReal (cN N) * (C.ofReal (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * cexp (-(C.ofNat N * z))) *
          (C.ofReal (rBase ^ ((N - m) * (N - m - 1) / 2) * qBinom rBase (2 * N) (N - m)) *
           (C.ofReal (altSign (N - m) * rexp (Real.ofNat (6 * N * (N - m)))) * cexp (C.ofNat (N - m) * z))) =
          C.ofReal ((cN N * qBinom rBase (2 * N) (N - m)) *
            ((altSign N * altSign (N - m)) *
             (rexp (-(Real.ofNat (3 * N * (N + 1)))) * rBase ^ ((N - m) * (N - m - 1) / 2) * rexp (Real.ofNat (6 * N * (N - m)))))) *
          (cexp (-(C.ofNat N * z)) * cexp (C.ofNat (N - m) * z)) := by
        have h1' : ∀ a b c d e f : C, (a * (b * c)) * (d * (e * f)) = (a * b * d * e) * (c * f) := fun a b c d e f => by
          calc (a * (b * c)) * (d * (e * f))
              = ((a * b) * c) * ((d * e) * f) := by rw [C.mul_assoc a b c, C.mul_assoc d e f]
            _ = ((a * b) * (d * e)) * (c * f) := by
                rw [C.mul_assoc (a * b), ← C.mul_assoc c, C.mul_comm c (d * e), C.mul_assoc (d * e), ← C.mul_assoc (a * b)]
            _ = (a * b * d * e) * (c * f) := by rw [C.mul_assoc (a * b) d e]
        rw [h1', ← hofReal_mul, ← hofReal_mul, ← hofReal_mul]
        congr 1; congr 1
        have hswap : ∀ p1 p2 p3 p4 : Real, (p1 * p2) * (p3 * p4) = (p1 * p3) * (p2 * p4) := fun p1 p2 p3 p4 => by
          rw [Real.mul_assoc p1, ← Real.mul_assoc p2, Real.mul_comm p2 p3, Real.mul_assoc p3, ← Real.mul_assoc p1]
        calc cN N * (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) *
              (rBase ^ ((N - m) * (N - m - 1) / 2) * qBinom rBase (2 * N) (N - m)) *
              (altSign (N - m) * rexp (Real.ofNat (6 * N * (N - m))))
            = ((cN N * qBinom rBase (2 * N) (N - m)) *
              ((altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * rBase ^ ((N - m) * (N - m - 1) / 2))) *
              (altSign (N - m) * rexp (Real.ofNat (6 * N * (N - m)))) := by
                congr 1; rw [Real.mul_comm (rBase ^ _), hswap]
          _ = (cN N * qBinom rBase (2 * N) (N - m)) *
              (((altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * rBase ^ ((N - m) * (N - m - 1) / 2)) *
               (altSign (N - m) * rexp (Real.ofNat (6 * N * (N - m))))) := Real.mul_assoc _ _ _
          _ = (cN N * qBinom rBase (2 * N) (N - m)) *
              ((altSign N * altSign (N - m)) *
               (rexp (-(Real.ofNat (3 * N * (N + 1)))) * rBase ^ ((N - m) * (N - m - 1) / 2) * rexp (Real.ofNat (6 * N * (N - m))))) := by
                congr 1
                rw [Real.mul_assoc (altSign N), hswap]
      rw [hrearr, hcexp_comb, ← C.mul_assoc, ← hofReal_mul]
      congr 1; congr 1; congr 1; congr 1
      · -- Sign: altSign N * altSign (N - m) = altSign m
        have hN : N = (N - m) + m := by omega
        calc altSign N * altSign (N - m)
            = (altSign (N - m) * altSign m) * altSign (N - m) := by rw [halt_add (N - m) m, ← hN]
          _ = (altSign (N - m) * altSign (N - m)) * altSign m := by rw [Real.mul_assoc, Real.mul_comm (altSign m), ← Real.mul_assoc]
          _ = 1 * altSign m := by rw [altSign_sq]
          _ = altSign m := Real.one_mul _
      · -- Exponent: -3N(N+1) - 6*((N-m)*(N-m-1)/2) + 6*N*(N-m) = -3m(m+1)
        rw [rBase_pow, ← rexp_add, ← rexp_add]
        congr 1
        have hnat : 3 * N * (N + 1) + 6 * ((N - m) * (N - m - 1) / 2) = 6 * N * (N - m) + 3 * m * (m + 1) := by
          have heven_all : ∀ t : Nat, 2 * (t * (t - 1) / 2) = t * (t - 1) := fun t => by
            have h2 : t * (t - 1) % 2 = 0 := by
              cases t with
              | zero => rfl
              | succ s =>
                have := Nat.mod_two_eq_zero_or_one s
                rcases this with h0 | h1
                · have : s = 2 * (s / 2) := by omega
                  rw [this]; grind
                · have : s + 1 = 2 * (s / 2 + 1) := by omega
                  rw [this]; grind
            omega
          have heven := heven_all (N - m)
          have h6 : 6 * ((N - m) * (N - m - 1) / 2) = 3 * ((N - m) * (N - m - 1)) := by omega
          rw [h6]
          let t := N - m
          have hN : N = t + m := by omega
          have ht : t * (t - 1) + t = t * t := by cases t with | zero => rfl | succ s => grind
          grind
        have hr : Real.ofNat (3 * N * (N + 1)) + Real.ofNat (6 * ((N - m) * (N - m - 1) / 2)) =
            Real.ofNat (6 * N * (N - m)) + Real.ofNat (3 * m * (m + 1)) := by
          rw [← Real.ofNat_add, ← Real.ofNat_add, hnat]
        have hsub := congrArg (fun x => -x + Real.ofNat (6 * N * (N - m))) hr
        rw [Real.neg_add, Real.neg_add, Real.add_assoc (-(Real.ofNat (6 * N * (N - m)))),
            Real.add_comm (-(Real.ofNat (3 * m * (m + 1)))), ← Real.add_assoc (-(Real.ofNat (6 * N * (N - m)))),
            Real.add_comm (-(Real.ofNat (6 * N * (N - m)))), Real.add_neg_cancel, Real.zero_add] at hsub
        exact hsub
    -- Check G (N + m + 1) = -(C.ofReal (alphaN N (N + m + 1)) * aPos m) for m < N
    have hG_pos : ∀ m : Nat, m < N → G (N + m + 1) = -(C.ofReal (alphaN N (N + m + 1)) * aPos m) := fun m hm => by
      dsimp only [G, pre, aPos]; unfold alphaN
      rw [hu_pow (N + m + 1)]
      have hcexp_comb : cexp (-(C.ofNat N * z)) * cexp (C.ofNat (N + m + 1) * z) = cexp (C.ofNat (m + 1) * z) := by
        rw [← cexp_add]; congr 1
        have hN : C.ofNat (N + m + 1) = C.ofNat N + C.ofNat (m + 1) :=
          C.ext (by change Real.ofNat (N + m + 1) = Real.ofNat N + Real.ofNat (m + 1); rw [← Real.ofNat_add]; rfl)
                (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
        rw [hN, C.add_mul, ← C.add_assoc, C.add_comm (-(C.ofNat N * z)), C.add_neg_cancel, C.zero_add]
      have h1' : ∀ a b c d e f : C, (a * (b * c)) * (d * (e * f)) = (a * b * d * e) * (c * f) := fun a b c d e f => by
        calc (a * (b * c)) * (d * (e * f))
            = ((a * b) * c) * ((d * e) * f) := by rw [C.mul_assoc a b c, C.mul_assoc d e f]
          _ = ((a * b) * (d * e)) * (c * f) := by
              rw [C.mul_assoc (a * b), ← C.mul_assoc c, C.mul_comm c (d * e), C.mul_assoc (d * e), ← C.mul_assoc (a * b)]
          _ = (a * b * d * e) * (c * f) := by rw [C.mul_assoc (a * b) d e]
      rw [h1', hcexp_comb, ← hofReal_mul, ← hofReal_mul, ← hofReal_mul, ← C.mul_assoc, ← hofReal_mul, ← hneg_mul, ← hofReal_neg]
      congr 1; congr 1
      have hswap : ∀ p1 p2 p3 p4 : Real, (p1 * p2) * (p3 * p4) = (p1 * p3) * (p2 * p4) := fun p1 p2 p3 p4 => by
        rw [Real.mul_assoc p1, ← Real.mul_assoc p2, Real.mul_comm p2 p3, Real.mul_assoc p3, ← Real.mul_assoc p1]
      have hlhs : cN N * (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) *
            (rBase ^ ((N + m + 1) * (N + m + 1 - 1) / 2) * qBinom rBase (2 * N) (N + m + 1)) *
            (altSign (N + m + 1) * rexp (Real.ofNat (6 * N * (N + m + 1)))) =
          (cN N * qBinom rBase (2 * N) (N + m + 1)) *
            ((altSign N * altSign (N + m + 1)) *
             (rexp (-(Real.ofNat (3 * N * (N + 1)))) * rBase ^ ((N + m + 1) * (N + m + 1 - 1) / 2) * rexp (Real.ofNat (6 * N * (N + m + 1))))) := by
        calc cN N * (altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) *
              (rBase ^ ((N + m + 1) * (N + m + 1 - 1) / 2) * qBinom rBase (2 * N) (N + m + 1)) *
              (altSign (N + m + 1) * rexp (Real.ofNat (6 * N * (N + m + 1))))
            = ((cN N * qBinom rBase (2 * N) (N + m + 1)) *
              ((altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * rBase ^ ((N + m + 1) * (N + m + 1 - 1) / 2))) *
              (altSign (N + m + 1) * rexp (Real.ofNat (6 * N * (N + m + 1)))) := by
                congr 1; rw [Real.mul_comm (rBase ^ _), hswap]
          _ = (cN N * qBinom rBase (2 * N) (N + m + 1)) *
              (((altSign N * rexp (-(Real.ofNat (3 * N * (N + 1))))) * rBase ^ ((N + m + 1) * (N + m + 1 - 1) / 2)) *
               (altSign (N + m + 1) * rexp (Real.ofNat (6 * N * (N + m + 1))))) := Real.mul_assoc _ _ _
          _ = _ := by congr 1; rw [Real.mul_assoc (altSign N), hswap]
      rw [hlhs, ← Real.mul_neg]
      congr 1
      have hsign : altSign N * altSign (N + m + 1) = -altSign m := by
        have hadd : N + m + 1 = N + (m + 1) := by omega
        rw [hadd, ← halt_add, ← Real.mul_assoc, altSign_sq, Real.one_mul, altSign_succ]
      rw [hsign, Real.neg_mul]
      congr 1; congr 1
      rw [rBase_pow, ← rexp_add, ← rexp_add]
      congr 1
      have hnat : 3 * N * (N + 1) + 6 * ((N + m + 1) * (N + m + 1 - 1) / 2) = 6 * N * (N + m + 1) + 3 * m * (m + 1) := by
        have heven : 2 * ((N + m + 1) * (N + m + 1 - 1) / 2) = (N + m + 1) * (N + m) := by
          have hsub : N + m + 1 - 1 = N + m := by omega
          rw [hsub]
          have h2 : (N + m + 1) * (N + m) % 2 = 0 := by
            have := Nat.mod_two_eq_zero_or_one (N + m)
            rcases this with h0 | h1
            · have : N + m = 2 * ((N + m) / 2) := by omega
              rw [this]; grind
            · have : N + m + 1 = 2 * ((N + m) / 2 + 1) := by omega
              rw [this]; grind
          omega
        have h6 : 6 * ((N + m + 1) * (N + m + 1 - 1) / 2) = 3 * ((N + m + 1) * (N + m)) := by omega
        rw [h6]; grind
      have hr : Real.ofNat (3 * N * (N + 1)) + Real.ofNat (6 * ((N + m + 1) * (N + m + 1 - 1) / 2)) =
          Real.ofNat (6 * N * (N + m + 1)) + Real.ofNat (3 * m * (m + 1)) := by
        rw [← Real.ofNat_add, ← Real.ofNat_add, hnat]
      have hsub := congrArg (fun x => -x + Real.ofNat (6 * N * (N + m + 1))) hr
      rw [Real.neg_add, Real.neg_add, Real.add_assoc (-(Real.ofNat (6 * N * (N + m + 1)))),
          Real.add_comm (-(Real.ofNat (3 * m * (m + 1)))), ← Real.add_assoc (-(Real.ofNat (6 * N * (N + m + 1)))),
          Real.add_comm (-(Real.ofNat (6 * N * (N + m + 1)))), Real.add_neg_cancel, Real.zero_add] at hsub
      exact hsub
    -- Split sumC G (2*N + 1) = sumC (fun m => G (N - m) + G (N + m + 1)) N + G 0
    have hsumC_split : ∀ (f : Nat → C) (a b : Nat), sumC f (a + b) = sumC f a + sumC (fun m => f (a + m)) b := fun f a b => by
      induction b with
      | zero => change sumC f a = sumC f a + 0; rw [C.add_zero]
      | succ j ih => change sumC f (a + j) + f (a + j) = sumC f a + (sumC (fun m => f (a + m)) j + f (a + j)); rw [ih, C.add_assoc]
    have hsumC_shift : ∀ (f : Nat → C) (n : Nat), sumC f (n + 1) = f 0 + sumC (fun i => f (i + 1)) n := fun f n => by
      induction n with
      | zero => change 0 + f 0 = f 0 + 0; rw [C.zero_add, C.add_zero]
      | succ j ih => change sumC f (j + 1) + f (j + 1) = f 0 + (sumC (fun i => f (i + 1)) j + f (j + 1)); rw [ih, C.add_assoc]
    have hsumC_congr : ∀ {f g : Nat → C} {n : Nat}, (∀ i : Nat, i < n → f i = g i) → sumC f n = sumC g n := fun h => by
      induction ‹Nat› with
      | zero => rfl
      | succ j ih => change sumC _ j + _ = sumC _ j + _; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h j (Nat.lt_succ_self j)]
    have hsumC_rev : ∀ (f : Nat → C) (n : Nat), sumC (fun i => f (n - 1 - i)) n = sumC f n := fun f n => by
      induction n with
      | zero => rfl
      | succ j ih =>
        rw [hsumC_shift (fun i => f (j + 1 - 1 - i)) j]
        have h0 : j + 1 - 1 - 0 = j := by omega
        rw [h0]
        have hrest : sumC (fun i => f (j + 1 - 1 - (i + 1))) j = sumC (fun i => f (j - 1 - i)) j :=
          hsumC_congr fun i hi => by congr 1; omega
        rw [hrest, ih, C.add_comm]; rfl
    have h2N1 : 2 * N + 1 = (N + 1) + N := by omega
    rw [h2N1, hsumC_split G (N + 1) N, hsumC_shift G N]
    have hrev1 : sumC (fun i => G (i + 1)) N = sumC (fun m => G (N - m)) N := by
      rw [← hsumC_rev (fun i => G (i + 1)) N]
      exact hsumC_congr fun m hm => by congr 1; omega
    have hpos_congr : sumC (fun m => G (N + 1 + m)) N = sumC (fun m => G (N + m + 1)) N :=
      hsumC_congr fun m _ => by congr 1; omega
    rw [hrev1, hpos_congr, C.add_assoc (G 0), ← sumC_add, C.add_comm (G 0)]
    congr 1
    · exact hsumC_congr fun m hm => by
        rw [hG_neg m (Nat.le_of_lt hm), hG_pos m hm, ← C.sub_eq_add_neg]
    · have hNN : N - N = 0 := by omega
      have h0 := hG_neg N (Nat.le_refl N)
      rwa [hNN] at h0
  -- Now prove TendstoC (fun N => C.ofReal (cN N) * P_N N z) (Phi z)!
  intro ε hε
  have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
  have hε4 : (0 : Real) < ε / 4 := Real.div_pos hε h4pos
  obtain ⟨N1, hN1⟩ := Phi_hasSum z _ hε4
  obtain ⟨C1, hC1, hC1b⟩ := exists_phi_tail_bound (C.abs z) (C.abs_nonneg z)
  have hab_le : ∀ m : Nat, C.abs (aNeg m) ≤ C1 * Real.inv ((2 : Real) ^ m) ∧
      C.abs (aPos m) ≤ C1 * Real.inv ((2 : Real) ^ m) := fun m => by
    constructor
    · dsimp only [aNeg]; rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, altSign_abs, Real.one_mul, Real.abs_of_nonneg (rexp_pos _).1, cexp_abs_eq]
      have h1 : rexp (-(C.ofNat m * z)).re ≤ rexp (Real.ofNat (m + 1) * C.abs z) := by
        apply rexp_le_rexp
        have hre : (-(C.ofNat m * z)).re = -(Real.ofNat m * z.re) := by
          change -(Real.ofNat m * z.re - 0 * z.im) = _; rw [Real.zero_mul, Real.sub_zero]
        rw [hre]
        have s1 : -(Real.ofNat m * z.re) ≤ Real.abs (-(Real.ofNat m * z.re)) := Real.le_abs_self _
        rw [Real.abs_neg, Real.abs_mul, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le m))] at s1
        exact Real.le_trans s1 (Real.le_trans (Real.mul_le_mul_of_nonneg_left (C.abs_re_le z) (Real.ofNat_le_ofNat (Nat.zero_le m)))
          (Real.mul_le_mul_of_nonneg_right (Real.ofNat_le_ofNat (Nat.le_succ m)) (C.abs_nonneg z)))
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_left h1 (rexp_pos _).1) (hC1b m)
    · dsimp only [aPos]; rw [C.abs_mul, C.abs_ofReal, Real.abs_mul, altSign_abs, Real.one_mul, Real.abs_of_nonneg (rexp_pos _).1, cexp_abs_eq]
      have h1 : rexp (C.ofNat (m + 1) * z).re ≤ rexp (Real.ofNat (m + 1) * C.abs z) := by
        apply rexp_le_rexp
        have hre : (C.ofNat (m + 1) * z).re = Real.ofNat (m + 1) * z.re := by
          change Real.ofNat (m + 1) * z.re - 0 * z.im = _; rw [Real.zero_mul, Real.sub_zero]
        rw [hre]
        exact Real.mul_le_mul_of_nonneg_left (Real.le_trans (Real.le_abs_self z.re) (C.abs_re_le z))
          (Real.ofNat_le_ofNat (Nat.zero_le (m + 1)))
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_left h1 (rexp_pos _).1) (hC1b m)
  have hmono : ∀ n : Nat, sumR (fun m => (2 * C1) * Real.inv ((2 : Real) ^ m)) n ≤
      sumR (fun m => (2 * C1) * Real.inv ((2 : Real) ^ m)) (n + 1) := fun n => by
    have hnn : (0 : Real) ≤ (2 * C1) * Real.inv ((2 : Real) ^ n) :=
      Real.mul_nonneg (Real.mul_nonneg Real.two_pos.1 hC1) (Real.inv_pos (Real.pow_pos Real.two_pos n)).1
    have := Real.add_le_add (Real.le_refl (sumR (fun m => (2 * C1) * Real.inv ((2 : Real) ^ m)) n)) hnn
    rwa [Real.add_zero] at this
  have hbnd : ∀ n : Nat, sumR (fun m => (2 * C1) * Real.inv ((2 : Real) ^ m)) n ≤ 2 * C1 * 2 := fun n => by
    rw [sumR_mul_left]; exact Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le n) (Real.mul_nonneg Real.two_pos.1 hC1)
  obtain ⟨K0, hK0⟩ := Real.monotone_bounded_cauchy hmono hbnd _ hε4
  obtain ⟨K1, hK1⟩ := Real.archimedean ((C1 + 1) / (ε / 4))
  let K : Nat := max (max N1 K0) K1
  obtain ⟨M0, hM0⟩ := Real.archimedean ((Real.ofNat (K + 1) * (2 * C1 * 2) + 1) / (ε / 4))
  let N0 : Nat := K + M0 + 1
  refine ⟨N0, fun N hN => ?_⟩
  have hNK : K ≤ N := by omega
  have hN1_le : N1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hNK
  let D (m : Nat) : C :=
    C.ofReal (alphaN N (N - m) - 1) * aNeg m - C.ofReal (alphaN N (N + m + 1) - 1) * aPos m
  have hdiff_eq : C.ofReal (cN N) * P_N N z - Phi z =
      (sumC (fun m => phiPairTerm m z) N - Phi z) + (sumC D N + C.ofReal (alphaN N 0) * aNeg N) := by
    rw [hdecomp N]
    have hsum_D : sumC (fun m => C.ofReal (alphaN N (N - m)) * aNeg m - C.ofReal (alphaN N (N + m + 1)) * aPos m) N =
        sumC (fun m => phiPairTerm m z) N + sumC D N := by
      rw [← sumC_add]
      have hcongr : ∀ n : Nat,
          sumC (fun m => C.ofReal (alphaN N (N - m)) * aNeg m - C.ofReal (alphaN N (N + m + 1)) * aPos m) n =
          sumC (fun m => phiPairTerm m z + D m) n := fun n => by
        induction n with
        | zero => rfl
        | succ j ih =>
          change sumC _ j + _ = sumC _ j + _
          rw [ih]; congr 1
          dsimp only; rw [hpair j]; dsimp only [D]
          have hsub_add : ∀ (a : Real) (v : C), v + C.ofReal (a - 1) * v = C.ofReal a * v := fun a v => by
            have h1 : C.ofReal (a - 1) = C.ofReal a + -(1 : C) :=
              C.ext (Real.sub_eq_add_neg a 1) (by change (0 : Real) = 0 + -0; rw [Real.neg_zero, Real.add_zero])
            rw [h1, C.add_mul, hneg_mul, C.one_mul, C.add_comm (C.ofReal a * v), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg]
          have h4 : ∀ p q r s : C, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
            rw [C.add_assoc p, ← C.add_assoc q, C.add_comm q r, C.add_assoc r, ← C.add_assoc p]
          rw [h4, hsub_add]
          congr 1
          have hneg : -(C.ofReal (alphaN N (N + j + 1)) * aPos j) = -aPos j + -(C.ofReal (alphaN N (N + j + 1) - 1) * aPos j) := by
            have := congrArg (fun x => -x) (hsub_add (alphaN N (N + j + 1)) (aPos j))
            exact this.symm.trans (C.ext (Real.neg_add _ _) (Real.neg_add _ _))
          exact hneg
      exact hcongr N
    rw [hsum_D, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc (sumC (fun m => phiPairTerm m z) N),
        C.add_assoc (sumC (fun m => phiPairTerm m z) N),
        C.add_comm (sumC D N + C.ofReal (alphaN N 0) * aNeg N) (-Phi z), ← C.add_assoc]
  rw [hdiff_eq]
  have hb1 : C.abs (sumC (fun m => phiPairTerm m z) N - Phi z) ≤ ε / 4 := hN1 N hN1_le
  have hb2 : C.abs (C.ofReal (alphaN N 0) * aNeg N) ≤ ε / 4 := by
    have h0_eq : N - N = 0 := by omega
    have ha_le1 : alphaN N 0 ≤ 1 := by have := (alphaN_bounds N N (Nat.le_refl N)).2.1; rwa [h0_eq] at this
    have ha_nn : (0 : Real) ≤ alphaN N 0 := by
      rw [alphaN_eq N 0 (Nat.zero_le _)]
      exact Real.mul_nonneg (Real.mul_nonneg (qFact_pos rBase_pos rBase_lt_one N).1 (qFact_pos rBase_pos rBase_lt_one N).1)
        (Real.inv_pos (Real.mul_pos (qFact_pos rBase_pos rBase_lt_one 0) (qFact_pos rBase_pos rBase_lt_one (2 * N - 0)))).1
    rw [C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg ha_nn]
    have h1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right ha_le1 (C.abs_nonneg (aNeg N)))
      (by rw [Real.one_mul]; exact (hab_le N).1)
    have hK1_le : K1 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hNK
    have h2pow_mono : ∀ a b : Nat, a ≤ b → (2 : Real) ^ a ≤ (2 : Real) ^ b := fun a b hab => by
      induction hab with
      | refl => exact Real.le_refl _
      | @step j _ ih =>
        refine Real.le_trans ih ?_
        change (2 : Real) ^ j ≤ (2 : Real) ^ j * 2
        have := Real.mul_le_mul_of_nonneg_left (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) (Real.pow_pos Real.two_pos j).1
        rw [Real.ofNat_one, Real.mul_one] at this; exact this
    have h2N_ge : (C1 + 1) / (ε / 4) ≤ (2 : Real) ^ N := by
      have h1' : Real.ofNat K1 ≤ (2 : Real) ^ K1 := by
        have := Real.ofNat_le_ofNat (nat_le_two_pow K1); rwa [Real.ofNat_pow] at this
      exact Real.le_trans hK1 (Real.le_trans h1' (h2pow_mono K1 N hK1_le))
    have hfin : C1 * Real.inv ((2 : Real) ^ N) ≤ ε / 4 := by
      have hm := Real.mul_le_mul_of_nonneg_right h2N_ge (Real.mul_nonneg hε4.1 (Real.inv_pos (Real.pow_pos Real.two_pos N)).1)
      have hlhs : (C1 + 1) / (ε / 4) * (ε / 4 * Real.inv ((2 : Real) ^ N)) = (C1 + 1) * Real.inv ((2 : Real) ^ N) := by
        rw [Real.div_def, Real.mul_assoc (C1 + 1), ← Real.mul_assoc (Real.inv (ε / 4)),
            Real.mul_comm (Real.inv (ε / 4)), Real.mul_inv_cancel (fun h => hε4.2 h.symm), Real.one_mul]
      have hrhs : (2 : Real) ^ N * (ε / 4 * Real.inv ((2 : Real) ^ N)) = ε / 4 := by
        rw [Real.mul_comm (ε / 4), ← Real.mul_assoc, Real.mul_inv_cancel (fun h => (Real.pow_pos Real.two_pos N).2 h.symm), Real.one_mul]
      rw [hlhs, hrhs] at hm
      have hC1_le : C1 ≤ C1 + 1 := by have := Real.add_le_add_right Real.zero_lt_one.1 C1; rwa [Real.zero_add, Real.add_comm 1] at this
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hC1_le (Real.inv_pos (Real.pow_pos Real.two_pos N)).1) hm
    exact Real.le_trans h1 hfin
  have hsumD_split : C.abs (sumC D N) ≤ C.abs (sumC D K) + C.abs (sumC D N - sumC D K) := by
    have heq : sumC D N = sumC D K + (sumC D N - sumC D K) := by
      rw [C.sub_eq_add_neg, C.add_comm (sumC D N), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    conv => lhs; arg 1; rw [heq]
    exact C.abs_add_le _ _
  have hb3b : C.abs (sumC D N - sumC D K) ≤ ε / 4 := by
    have hD_le : ∀ m : Nat, m < N → C.abs (D m) ≤ (2 * C1) * Real.inv ((2 : Real) ^ m) := fun m hm => by
      dsimp only [D]
      have h1_sub_le : ∀ j : Nat, j ≤ 2 * N → Real.abs (alphaN N j - 1) ≤ 1 := fun j hj => by
        have ha_nn : (0 : Real) ≤ alphaN N j := by
          rw [alphaN_eq N j hj]
          exact Real.mul_nonneg (Real.mul_nonneg (qFact_pos rBase_pos rBase_lt_one N).1 (qFact_pos rBase_pos rBase_lt_one N).1)
            (Real.inv_pos (Real.mul_pos (qFact_pos rBase_pos rBase_lt_one j) (qFact_pos rBase_pos rBase_lt_one (2 * N - j)))).1
        have ha_le1 : alphaN N j ≤ 1 := by
          by_cases hjN : j ≤ N
          · have h := (alphaN_bounds N (N - j) (by omega)).2.1
            have hidx : N - (N - j) = j := by omega
            rwa [hidx] at h
          · have h := alphaN_bounds N (j - N) (by omega)
            have hidx : N + (j - N) = j := by omega
            rw [← hidx, h.2.2]; exact h.2.1
        rw [Real.abs_sub_comm, Real.abs_of_nonneg (by
          have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg ha_le1)
          rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this)]
        have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg ha_nn)
        rwa [Real.neg_zero, Real.add_zero, ← Real.sub_eq_add_neg] at this
      rw [C.sub_eq_add_neg]
      have htri := C.abs_add_le (C.ofReal (alphaN N (N - m) - 1) * aNeg m) (-(C.ofReal (alphaN N (N + m + 1) - 1) * aPos m))
      rw [C.abs_neg, C.abs_mul (C.ofReal (alphaN N (N - m) - 1)) (aNeg m),
          C.abs_mul (C.ofReal (alphaN N (N + m + 1) - 1)) (aPos m), C.abs_ofReal, C.abs_ofReal] at htri
      have t1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right (h1_sub_le (N - m) (by omega)) (C.abs_nonneg (aNeg m)))
        (by rw [Real.one_mul]; exact (hab_le m).1)
      have t2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right (h1_sub_le (N + m + 1) (by omega)) (C.abs_nonneg (aPos m)))
        (by rw [Real.one_mul]; exact (hab_le m).2)
      have h2eq : C1 * Real.inv ((2 : Real) ^ m) + C1 * Real.inv ((2 : Real) ^ m) = (2 * C1) * Real.inv ((2 : Real) ^ m) := by
        rw [← Real.add_mul, ← Real.one_add_one, Real.add_mul 1 1 C1, Real.one_mul]
      exact Real.le_trans htri (by rw [← h2eq]; exact Real.add_le_add t1 t2)
    have h1 := sumC_sub_abs_le D hNK
    have h2_gen : ∀ a b : Nat, a ≤ b → b ≤ N →
        sumR (fun m => C.abs (D m)) b - sumR (fun m => C.abs (D m)) a ≤
        sumR (fun m => (2 * C1) * Real.inv ((2 : Real) ^ m)) b - sumR (fun m => (2 * C1) * Real.inv ((2 : Real) ^ m)) a := fun a b hab hbN => by
      induction hab with
      | refl => rw [Real.sub_self, Real.sub_self]; exact Real.le_refl 0
      | @step j hja ih =>
        change (sumR _ j + C.abs (D j)) - sumR _ a ≤ (sumR _ j + (2 * C1) * Real.inv ((2 : Real) ^ j)) - sumR _ a
        have hrearr : ∀ p q r : Real, (p + q) - r = (p - r) + q := fun p q r => by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm q (-r), ← Real.add_assoc]
        rw [hrearr, hrearr]
        exact Real.add_le_add (ih (by omega)) (hD_le j (by omega))
    have hK0_le : K0 ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have h3 := Real.le_trans (Real.le_abs_self _) (hK0 N K (Nat.le_trans hK0_le hNK) hK0_le)
    exact Real.le_trans h1 (Real.le_trans (h2_gen K N hNK (Nat.le_refl N)) h3)
  have hb3a : C.abs (sumC D K) ≤ ε / 4 := by
    have hr_le_half : rBase ≤ (1 : Real) / 2 := by
      have h164_le : (1 : Real) / 64 ≤ (1 : Real) / 2 := by
        have hq64 : (64 : Q) ≠ 0 := Q.ofNat_ne_zero 64 (by omega)
        have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
        change Real.ofQ 1 / Real.ofQ 64 ≤ Real.ofQ 1 / Real.ofQ 2
        rw [← Real.ofQ_div_eq hq64, ← Real.ofQ_div_eq hq2]
        apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      exact Real.le_trans rBase_le h164_le
    have hr_pow_le : ∀ n : Nat, rBase ^ n ≤ Real.inv ((2 : Real) ^ n) := fun n => by
      have hinv2 : ∀ m : Nat, ((1 : Real) / 2) ^ m = Real.inv ((2 : Real) ^ m) := fun m => by
        induction m with
        | zero =>
          change (1 : Real) = Real.inv 1
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rw [Real.one_mul] at this; exact this.symm
        | succ j ih =>
          change ((1 : Real) / 2) ^ j * ((1 : Real) / 2) = Real.inv ((2 : Real) ^ j * 2)
          rw [ih, Real.div_def, Real.one_mul]
          have hp := Real.pow_pos Real.two_pos j
          have hp1 : (0 : Real) < (2 : Real) ^ j * 2 := Real.mul_pos hp Real.two_pos
          have h1' : ((2 : Real) ^ j * 2) * (Real.inv ((2 : Real) ^ j) * Real.inv 2) = 1 := by
            rw [Real.mul_assoc ((2 : Real) ^ j), ← Real.mul_assoc 2, Real.mul_comm 2 (Real.inv ((2 : Real) ^ j)),
                Real.mul_assoc (Real.inv ((2 : Real) ^ j)), Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm),
                Real.mul_one, Real.mul_inv_cancel (fun h => hp.2 h.symm)]
          calc Real.inv ((2 : Real) ^ j) * Real.inv 2
              = 1 * (Real.inv ((2 : Real) ^ j) * Real.inv 2) := (Real.one_mul _).symm
            _ = (Real.inv ((2 : Real) ^ j * 2) * ((2 : Real) ^ j * 2)) * (Real.inv ((2 : Real) ^ j) * Real.inv 2) := by
                rw [Real.mul_comm (Real.inv ((2 : Real) ^ j * 2)), Real.mul_inv_cancel (fun h => hp1.2 h.symm)]
            _ = Real.inv ((2 : Real) ^ j * 2) * (((2 : Real) ^ j * 2) * (Real.inv ((2 : Real) ^ j) * Real.inv 2)) := Real.mul_assoc _ _ _
            _ = Real.inv ((2 : Real) ^ j * 2) * 1 := by rw [h1']
            _ = Real.inv ((2 : Real) ^ j * 2) := Real.mul_one _
      rw [← hinv2 n]; exact Real.pow_le_pow_left rBase_pos.1 hr_le_half n
    let ρ : Real := Real.ofNat (K + 1) * Real.inv ((2 : Real) ^ (N - K))
    have hρ_nn : (0 : Real) ≤ ρ := Real.mul_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _)) (Real.inv_pos (Real.pow_pos Real.two_pos _)).1
    have hD_small : ∀ m : Nat, m < K → C.abs (D m) ≤ ρ * ((2 * C1) * Real.inv ((2 : Real) ^ m)) := fun m hm => by
      dsimp only [D]
      have hpow_anti : ∀ a b : Nat, a ≤ b → rBase ^ b ≤ rBase ^ a := fun a b hab => by
        induction hab with
        | refl => exact Real.le_refl _
        | @step j _ ih =>
          refine Real.le_trans ?_ ih
          change rBase ^ j * rBase ≤ rBase ^ j
          have := Real.mul_le_mul_of_nonneg_left rBase_lt_one.1 (Real.pow_nonneg rBase_pos.1 j)
          rwa [Real.mul_one] at this
      have hdiff_d : ∀ d : Nat, d ≤ K + 1 → Real.abs (alphaN N (N - d) - 1) ≤ ρ := fun d hd => by
        have hb := alphaN_bounds N d (by omega)
        rw [Real.abs_sub_comm, Real.abs_of_nonneg (by
          have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hb.2.1)
          rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this)]
        have h1sub : 1 - alphaN N (N - d) ≤ Real.ofNat d * rBase ^ (N - d + 1) := by
          have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hb.1)
          rw [Real.sub_eq_add_neg 1 (Real.ofNat d * _), Real.neg_add, Real.neg_neg,
              ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add] at this
          rwa [Real.sub_eq_add_neg]
        have hd_le : Real.ofNat d ≤ Real.ofNat (K + 1) := Real.ofNat_le_ofNat hd
        have hr_le := Real.le_trans (hpow_anti (N - K) (N - d + 1) (by omega)) (hr_pow_le (N - K))
        exact Real.le_trans h1sub (Real.le_trans (Real.mul_le_mul_of_nonneg_right hd_le (Real.pow_nonneg rBase_pos.1 _))
          (Real.mul_le_mul_of_nonneg_left hr_le (Real.ofNat_le_ofNat (Nat.zero_le (K + 1)))))
      rw [C.sub_eq_add_neg]
      have htri := C.abs_add_le (C.ofReal (alphaN N (N - m) - 1) * aNeg m) (-(C.ofReal (alphaN N (N + m + 1) - 1) * aPos m))
      rw [C.abs_neg, C.abs_mul (C.ofReal (alphaN N (N - m) - 1)) (aNeg m),
          C.abs_mul (C.ofReal (alphaN N (N + m + 1) - 1)) (aPos m), C.abs_ofReal, C.abs_ofReal] at htri
      have hsym_m1 : alphaN N (N + m + 1) = alphaN N (N - (m + 1)) := by
        have h1 := (alphaN_bounds N (m + 1) (by omega)).2.2
        have hidx : N + (m + 1) = N + m + 1 := by omega
        rwa [hidx] at h1
      have t1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right (hdiff_d m (by omega)) (C.abs_nonneg (aNeg m)))
        (Real.mul_le_mul_of_nonneg_left (hab_le m).1 hρ_nn)
      have hd_m1 : Real.abs (alphaN N (N + m + 1) - 1) ≤ ρ := by rw [hsym_m1]; exact hdiff_d (m + 1) (by omega)
      have t2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hd_m1 (C.abs_nonneg (aPos m)))
        (Real.mul_le_mul_of_nonneg_left (hab_le m).2 hρ_nn)
      have h2eq : ρ * (C1 * Real.inv ((2 : Real) ^ m)) + ρ * (C1 * Real.inv ((2 : Real) ^ m)) =
          ρ * ((2 * C1) * Real.inv ((2 : Real) ^ m)) := by
        rw [← Real.mul_add, ← Real.add_mul, ← Real.one_add_one, Real.add_mul 1 1 C1, Real.one_mul]
      exact Real.le_trans htri (by rw [← h2eq]; exact Real.add_le_add t1 t2)
    have hsum_K : C.abs (sumC D K) ≤ ρ * (2 * C1 * 2) := by
      have hs := sumC_sub_abs_le D (Nat.zero_le K)
      have h0C : sumC D K - sumC D 0 = sumC D K := C.sub_zero _
      have h0R : sumR (fun m => C.abs (D m)) K - sumR (fun m => C.abs (D m)) 0 = sumR (fun m => C.abs (D m)) K := by
        change sumR _ K - 0 = _; rw [Real.sub_zero]
      rw [h0C, h0R] at hs
      have hle := sumR_le_sumR_lt hD_small
      rw [sumR_mul_left, sumR_mul_left] at hle
      exact Real.le_trans hs (Real.le_trans hle
        (Real.mul_le_mul_of_nonneg_left (Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le K) (Real.mul_nonneg Real.two_pos.1 hC1)) hρ_nn))
    have hM0_le : M0 ≤ N - K := by omega
    have h2pow_mono : ∀ a b : Nat, a ≤ b → (2 : Real) ^ a ≤ (2 : Real) ^ b := fun a b hab => by
      induction hab with
      | refl => exact Real.le_refl _
      | @step j _ ih =>
        refine Real.le_trans ih ?_
        change (2 : Real) ^ j ≤ (2 : Real) ^ j * 2
        have := Real.mul_le_mul_of_nonneg_left (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) (Real.pow_pos Real.two_pos j).1
        rw [Real.ofNat_one, Real.mul_one] at this; exact this
    have h2ge : (Real.ofNat (K + 1) * (2 * C1 * 2) + 1) / (ε / 4) ≤ (2 : Real) ^ (N - K) := by
      have h1' : Real.ofNat M0 ≤ (2 : Real) ^ M0 := by
        have := Real.ofNat_le_ofNat (nat_le_two_pow M0); rwa [Real.ofNat_pow] at this
      exact Real.le_trans hM0 (Real.le_trans h1' (h2pow_mono M0 (N - K) hM0_le))
    have hfin : ρ * (2 * C1 * 2) ≤ ε / 4 := by
      dsimp only [ρ]
      rw [Real.mul_assoc, Real.mul_comm (Real.inv ((2 : Real) ^ (N - K))), ← Real.mul_assoc]
      have hm := Real.mul_le_mul_of_nonneg_right h2ge (Real.mul_nonneg hε4.1 (Real.inv_pos (Real.pow_pos Real.two_pos (N - K))).1)
      have hlhs : (Real.ofNat (K + 1) * (2 * C1 * 2) + 1) / (ε / 4) * (ε / 4 * Real.inv ((2 : Real) ^ (N - K))) =
          (Real.ofNat (K + 1) * (2 * C1 * 2) + 1) * Real.inv ((2 : Real) ^ (N - K)) := by
        rw [Real.div_def, Real.mul_assoc (Real.ofNat (K + 1) * (2 * C1 * 2) + 1),
            ← Real.mul_assoc (Real.inv (ε / 4)), Real.mul_comm (Real.inv (ε / 4)),
            Real.mul_inv_cancel (fun h => hε4.2 h.symm), Real.one_mul]
      have hrhs : (2 : Real) ^ (N - K) * (ε / 4 * Real.inv ((2 : Real) ^ (N - K))) = ε / 4 := by
        rw [Real.mul_comm (ε / 4), ← Real.mul_assoc, Real.mul_inv_cancel (fun h => (Real.pow_pos Real.two_pos (N - K)).2 h.symm), Real.one_mul]
      rw [hlhs, hrhs] at hm
      have hle1 : Real.ofNat (K + 1) * (2 * C1 * 2) ≤ Real.ofNat (K + 1) * (2 * C1 * 2) + 1 := by
        have := Real.add_le_add_right Real.zero_lt_one.1 (Real.ofNat (K + 1) * (2 * C1 * 2))
        rwa [Real.zero_add, Real.add_comm 1] at this
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hle1 (Real.inv_pos (Real.pow_pos Real.two_pos (N - K))).1) hm
    exact Real.le_trans hsum_K hfin
  have htot := Real.le_trans (C.abs_add_le _ _)
    (Real.add_le_add hb1 (Real.le_trans (C.abs_add_le _ _)
      (Real.add_le_add (Real.le_trans hsumD_split (Real.add_le_add hb3a hb3b)) hb2)))
  have h4eq : ε / 4 + (ε / 4 + ε / 4 + ε / 4) = ε := by
    rw [Real.div_def, ← Real.mul_add, ← Real.mul_add, ← Real.mul_add]
    have h4sum : Real.inv 4 + (Real.inv 4 + Real.inv 4 + Real.inv 4) = 1 := by
      have h4 : (4 : Real) = 1 + (1 + 1 + 1) := by
        change Real.ofNat 4 = Real.ofNat 1 + (Real.ofNat 1 + Real.ofNat 1 + Real.ofNat 1)
        rw [← Real.ofNat_add 1 1, ← Real.ofNat_add 2 1, ← Real.ofNat_add 1 3]
      calc Real.inv 4 + (Real.inv 4 + Real.inv 4 + Real.inv 4)
          = (1 + (1 + 1 + 1)) * Real.inv 4 := by
            rw [Real.add_mul, Real.add_mul, Real.add_mul, Real.one_mul]
        _ = 4 * Real.inv 4 := by rw [← h4]
        _ = 1 := Real.mul_inv_cancel (fun h => h4pos.2 h.symm)
    rw [h4sum, Real.mul_one]
  rwa [h4eq] at htot

/-! ### Section 5D: Exact Zero Set, Simplicity, Bounds on C \ G_5(F), and Zero-Counting Bound -/

theorem Real.ofInt_negSucc (m : Nat) : Real.ofInt (Int.negSucc m) = -(Real.ofNat (m + 1)) := by
  have h : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
  rw [h, Real.ofInt_neg]; rfl

theorem C.abs_pos_of_ne_zero {w : C} (hw : w ≠ 0) : (0 : Real) < C.abs w := by
  refine ⟨C.abs_nonneg w, fun h => hw ?_⟩
  have hns : C.normSq w = 0 := by rw [← C.abs_sq, ← h, Real.mul_zero]
  have hre_le : w.re * w.re ≤ 0 := by
    have := Real.add_le_add (Real.le_refl (w.re * w.re)) (Real.sq_nonneg w.im)
    rw [Real.add_zero] at this; exact Real.le_trans this (by rw [← hns]; exact Real.le_refl _)
  have him_le : w.im * w.im ≤ 0 := by
    have := Real.add_le_add (Real.sq_nonneg w.re) (Real.le_refl (w.im * w.im))
    rw [Real.zero_add] at this; exact Real.le_trans this (by rw [← hns]; exact Real.le_refl _)
  have hre0 : w.re * w.re = 0 := Real.le_antisymm hre_le (Real.sq_nonneg w.re)
  have him0 : w.im * w.im = 0 := Real.le_antisymm him_le (Real.sq_nonneg w.im)
  apply C.ext
  · change w.re = 0
    exact Classical.byContradiction fun h1 => by
      have := congrArg (· * Real.inv w.re) hre0
      rw [Real.mul_assoc, Real.mul_inv_cancel h1, Real.mul_one, Real.zero_mul] at this
      exact h1 this
  · change w.im = 0
    exact Classical.byContradiction fun h1 => by
      have := congrArg (· * Real.inv w.im) him0
      rw [Real.mul_assoc, Real.mul_inv_cancel h1, Real.mul_one, Real.zero_mul] at this
      exact h1 this

def isLattice (z : C) : Prop :=
  ∃ n k : Int, z = ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩

theorem Phi_shift_int (z : C) (n : Int) :
    ∃ s : Real, s ≠ 0 ∧ Phi (z + C.ofReal (6 * Real.ofInt n)) = C.ofReal s * cexp (C.ofReal (Real.ofInt n) * z) * Phi z := by
  -- First prove for Nat: Phi (z + 6*m) = (-1)^m * rexp(3*m*(m+1)) * cexp(m*z) * Phi z
  have hnat : ∀ m : Nat, ∃ s : Real, s ≠ 0 ∧
      Phi (z + C.ofReal (6 * Real.ofNat m)) = C.ofReal s * cexp (C.ofReal (Real.ofNat m) * z) * Phi z := fun m => by
    induction m with
    | zero =>
      refine ⟨1, fun h => Real.zero_lt_one.2 h.symm, ?_⟩
      have h0 : 6 * Real.ofNat 0 = 0 := Real.mul_zero 6
      have h0' : C.ofReal (Real.ofNat 0) = 0 := rfl
      have h0'' : C.ofReal 0 = 0 := rfl
      have h1' : C.ofReal 1 = 1 := rfl
      rw [h0, h0', h0'', h1', C.add_zero, C.zero_mul, cexp_zero, C.one_mul, C.one_mul]
    | succ j ih =>
      obtain ⟨s, hs, hih⟩ := ih
      have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
        C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
              (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
      have hofReal_neg : ∀ a : Real, C.ofReal (-a) = -C.ofReal a := fun a =>
        C.ext rfl (by change (0 : Real) = -0; rw [Real.neg_zero])
      have hneg_mul : ∀ u v : C, (-u) * v = -(u * v) := fun u v => C.ext
        (by change (-u.re) * v.re - (-u.im) * v.im = -(u.re * v.re - u.im * v.im)
            rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
        (by change (-u.re) * v.im + (-u.im) * v.re = -(u.re * v.im + u.im * v.re)
            rw [Real.neg_mul, Real.neg_mul, Real.neg_add])
      have harg : z + C.ofReal (6 * Real.ofNat (j + 1)) = (z + C.ofReal (6 * Real.ofNat j)) + 6 := by
        apply C.ext
        · change z.re + 6 * Real.ofNat (j + 1) = z.re + 6 * Real.ofNat j + 6
          rw [Real.ofNat_add j 1, Real.ofNat_one, Real.mul_add, Real.mul_one, Real.add_assoc]
        · change z.im + 0 = z.im + 0 + 0; rw [Real.add_zero, Real.add_zero]
      rw [harg, Phi_shift_six, hih]
      let s' : Real := -(rexp (6 + 6 * Real.ofNat j) * s)
      have hs' : s' ≠ 0 := fun h => by
        have hpos := rexp_pos (6 + 6 * Real.ofNat j)
        have h1 : rexp (6 + 6 * Real.ofNat j) * s = 0 := by
          have := congrArg (fun x => -x) h; rwa [Real.neg_neg, Real.neg_zero] at this
        have h2 := congrArg (Real.inv (rexp (6 + 6 * Real.ofNat j)) * ·) h1
        rw [← Real.mul_assoc, Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h0 => hpos.2 h0.symm),
            Real.one_mul, Real.mul_zero] at h2
        exact hs h2
      refine ⟨s', hs', ?_⟩
      have hcexp_split : cexp (6 + (z + C.ofReal (6 * Real.ofNat j))) =
          C.ofReal (rexp (6 + 6 * Real.ofNat j)) * cexp z := by
        have hsum : 6 + (z + C.ofReal (6 * Real.ofNat j)) = C.ofReal (6 + 6 * Real.ofNat j) + z := by
          apply C.ext
          · change 6 + (z.re + 6 * Real.ofNat j) = (6 + 6 * Real.ofNat j) + z.re
            rw [Real.add_comm z.re, ← Real.add_assoc]
          · change 0 + (z.im + 0) = 0 + z.im; rw [Real.add_zero]
        rw [hsum, cexp_add, cexp_ofReal]
      rw [hcexp_split]
      have hexp_j1 : cexp (C.ofReal (Real.ofNat (j + 1)) * z) = cexp z * cexp (C.ofReal (Real.ofNat j) * z) := by
        rw [← cexp_add]; congr 1
        have h1 : C.ofReal (Real.ofNat (j + 1)) = 1 + C.ofReal (Real.ofNat j) :=
          C.ext (by change Real.ofNat (j + 1) = 1 + Real.ofNat j; rw [Real.ofNat_add j 1, Real.ofNat_one, Real.add_comm])
                (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
        rw [h1, C.add_mul, C.one_mul]
      rw [hexp_j1]
      dsimp only [s']
      rw [hofReal_neg, hofReal_mul, hneg_mul, hneg_mul]
      congr 1
      have h4swap : ∀ a b c d : C, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [C.mul_assoc a, ← C.mul_assoc b, C.mul_comm b c, C.mul_assoc c, ← C.mul_assoc a]
      rw [← C.mul_assoc (C.ofReal (rexp _) * cexp z), h4swap]
  cases n with
  | ofNat m =>
    have hof : Real.ofInt (Int.ofNat m) = Real.ofNat m := rfl
    rw [hof]; exact hnat m
  | negSucc m =>
    -- Apply hnat (m + 1) at z' = z + C.ofReal (6 * Real.ofInt (Int.negSucc m))
    let z' := z + C.ofReal (6 * Real.ofInt (Int.negSucc m))
    have hz_eq : z' + C.ofReal (6 * Real.ofNat (m + 1)) = z := by
      dsimp only [z']; apply C.ext
      · change z.re + 6 * Real.ofInt (Int.negSucc m) + 6 * Real.ofNat (m + 1) = z.re
        rw [Real.ofInt_negSucc, Real.mul_neg, Real.add_assoc, Real.add_comm (-(6 * Real.ofNat (m + 1))), Real.add_neg_cancel, Real.add_zero]
      · change z.im + 0 + 0 = z.im; rw [Real.add_zero, Real.add_zero]
    have hnat_z' : ∃ s : Real, s ≠ 0 ∧
        Phi (z' + C.ofReal (6 * Real.ofNat (m + 1))) = C.ofReal s * cexp (C.ofReal (Real.ofNat (m + 1)) * z') * Phi z' := by
      -- Apply the same induction directly at z'
      have hgen : ∀ (w : C) (k : Nat), ∃ s : Real, s ≠ 0 ∧
          Phi (w + C.ofReal (6 * Real.ofNat k)) = C.ofReal s * cexp (C.ofReal (Real.ofNat k) * w) * Phi w := fun w k => by
        induction k with
        | zero =>
          refine ⟨1, fun h => Real.zero_lt_one.2 h.symm, ?_⟩
          have h0 : 6 * Real.ofNat 0 = 0 := Real.mul_zero 6
          have h0' : C.ofReal (Real.ofNat 0) = 0 := rfl
          have h0'' : C.ofReal 0 = 0 := rfl
          have h1' : C.ofReal 1 = 1 := rfl
          rw [h0, h0', h0'', h1', C.add_zero, C.zero_mul, cexp_zero, C.one_mul, C.one_mul]
        | succ j ih =>
          obtain ⟨s, hs, hih⟩ := ih
          have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
            C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
                  (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
          have hofReal_neg : ∀ a : Real, C.ofReal (-a) = -C.ofReal a := fun a =>
            C.ext rfl (by change (0 : Real) = -0; rw [Real.neg_zero])
          have hneg_mul : ∀ u v : C, (-u) * v = -(u * v) := fun u v => C.ext
            (by change (-u.re) * v.re - (-u.im) * v.im = -(u.re * v.re - u.im * v.im)
                rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
            (by change (-u.re) * v.im + (-u.im) * v.re = -(u.re * v.im + u.im * v.re)
                rw [Real.neg_mul, Real.neg_mul, Real.neg_add])
          have harg : w + C.ofReal (6 * Real.ofNat (j + 1)) = (w + C.ofReal (6 * Real.ofNat j)) + 6 := by
            apply C.ext
            · change w.re + 6 * Real.ofNat (j + 1) = w.re + 6 * Real.ofNat j + 6
              rw [Real.ofNat_add j 1, Real.ofNat_one, Real.mul_add, Real.mul_one, Real.add_assoc]
            · change w.im + 0 = w.im + 0 + 0; rw [Real.add_zero, Real.add_zero]
          rw [harg, Phi_shift_six, hih]
          let s' : Real := -(rexp (6 + 6 * Real.ofNat j) * s)
          have hs' : s' ≠ 0 := fun h => by
            have hpos := rexp_pos (6 + 6 * Real.ofNat j)
            have h1 : rexp (6 + 6 * Real.ofNat j) * s = 0 := by
              have := congrArg (fun x => -x) h; rwa [Real.neg_neg, Real.neg_zero] at this
            have h2 := congrArg (Real.inv (rexp (6 + 6 * Real.ofNat j)) * ·) h1
            rw [← Real.mul_assoc, Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h0 => hpos.2 h0.symm),
                Real.one_mul, Real.mul_zero] at h2
            exact hs h2
          refine ⟨s', hs', ?_⟩
          have hcexp_split : cexp (6 + (w + C.ofReal (6 * Real.ofNat j))) =
              C.ofReal (rexp (6 + 6 * Real.ofNat j)) * cexp w := by
            have hsum : 6 + (w + C.ofReal (6 * Real.ofNat j)) = C.ofReal (6 + 6 * Real.ofNat j) + w := by
              apply C.ext
              · change 6 + (w.re + 6 * Real.ofNat j) = (6 + 6 * Real.ofNat j) + w.re
                rw [Real.add_comm w.re, ← Real.add_assoc]
              · change 0 + (w.im + 0) = 0 + w.im; rw [Real.add_zero]
            rw [hsum, cexp_add, cexp_ofReal]
          rw [hcexp_split]
          have hexp_j1 : cexp (C.ofReal (Real.ofNat (j + 1)) * w) = cexp w * cexp (C.ofReal (Real.ofNat j) * w) := by
            rw [← cexp_add]; congr 1
            have h1 : C.ofReal (Real.ofNat (j + 1)) = 1 + C.ofReal (Real.ofNat j) :=
              C.ext (by change Real.ofNat (j + 1) = 1 + Real.ofNat j; rw [Real.ofNat_add j 1, Real.ofNat_one, Real.add_comm])
                    (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
            rw [h1, C.add_mul, C.one_mul]
          rw [hexp_j1]; dsimp only [s']
          rw [hofReal_neg, hofReal_mul, hneg_mul, hneg_mul]; congr 1
          have h4swap : ∀ a b c d : C, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
            rw [C.mul_assoc a, ← C.mul_assoc b, C.mul_comm b c, C.mul_assoc c, ← C.mul_assoc a]
          rw [← C.mul_assoc (C.ofReal (rexp _) * cexp w), h4swap]
      exact hgen z' (m + 1)
    obtain ⟨s, hs, hrel⟩ := hnat_z'
    rw [hz_eq] at hrel
    -- Invert: Phi z' = C.ofReal (inv s * rexp (6*(m+1)^2)) * cexp (-(m+1)*z) * Phi z
    let sInv : Real := Real.inv s * rexp (Real.ofNat (6 * (m + 1) * (m + 1)))
    have hsInv : sInv ≠ 0 := fun h => by
      have hpos := rexp_pos (Real.ofNat (6 * (m + 1) * (m + 1)))
      have h1 := congrArg (· * Real.inv (rexp (Real.ofNat (6 * (m + 1) * (m + 1))))) h
      rw [Real.mul_assoc, Real.mul_inv_cancel (fun h0 => hpos.2 h0.symm), Real.mul_one, Real.zero_mul] at h1
      have h2 := congrArg (s * ·) h1
      rw [Real.mul_inv_cancel hs, Real.mul_zero] at h2
      exact Real.zero_lt_one.2 h2.symm
    refine ⟨sInv, hsInv, ?_⟩
    have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
      C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
            (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
    have hinv_prod : (C.ofReal sInv * cexp (C.ofReal (Real.ofInt (Int.negSucc m)) * z)) *
        (C.ofReal s * cexp (C.ofReal (Real.ofNat (m + 1)) * z')) = 1 := by
      dsimp only [sInv]
      rw [C.mul_assoc (C.ofReal _), ← C.mul_assoc (cexp _), C.mul_comm (cexp _) (C.ofReal s),
          C.mul_assoc (C.ofReal s), ← C.mul_assoc (C.ofReal _), ← hofReal_mul, ← cexp_add]
      have hcoef : Real.inv s * rexp (Real.ofNat (6 * (m + 1) * (m + 1))) * s = rexp (Real.ofNat (6 * (m + 1) * (m + 1))) := by
        rw [Real.mul_comm (Real.inv s), Real.mul_assoc, Real.mul_comm (Real.inv s) s, Real.mul_inv_cancel hs, Real.mul_one]
      rw [hcoef, ← cexp_ofReal, ← cexp_add]
      have hsum0 : C.ofReal (Real.ofNat (6 * (m + 1) * (m + 1))) +
          (C.ofReal (Real.ofInt (Int.negSucc m)) * z + C.ofReal (Real.ofNat (m + 1)) * z') = 0 := by
        dsimp only [z']; apply C.ext
        · change Real.ofNat (6 * (m + 1) * (m + 1)) +
              ((Real.ofInt (Int.negSucc m) * z.re - 0 * z.im) + (Real.ofNat (m + 1) * (z.re + 6 * Real.ofInt (Int.negSucc m)) - 0 * (z.im + 0))) = 0
          rw [Real.ofInt_negSucc, Real.zero_mul, Real.zero_mul, Real.sub_zero, Real.sub_zero, Real.neg_mul, Real.mul_neg,
              Real.mul_add, Real.mul_neg, ← Real.add_assoc (-(Real.ofNat (m + 1) * z.re)),
              Real.add_comm (-(Real.ofNat (m + 1) * z.re)), Real.add_neg_cancel, Real.zero_add]
          have h6eq : Real.ofNat (6 * (m + 1) * (m + 1)) = Real.ofNat (m + 1) * (6 * Real.ofNat (m + 1)) := by
            rw [Real.ofNat_mul (6 * (m + 1)) (m + 1), Real.ofNat_mul 6 (m + 1), Real.mul_comm (Real.ofNat 6 * Real.ofNat (m + 1))]; rfl
          rw [h6eq, Real.add_neg_cancel]
        · change 0 + ((Real.ofInt (Int.negSucc m) * z.im + 0 * z.re) + (Real.ofNat (m + 1) * (z.im + 0) + 0 * (z.re + 6 * Real.ofInt (Int.negSucc m)))) = 0
          rw [Real.ofInt_negSucc, Real.zero_add, Real.zero_mul, Real.zero_mul, Real.add_zero, Real.add_zero, Real.add_zero,
              Real.neg_mul, Real.add_comm (-(Real.ofNat (m + 1) * z.im)), Real.add_neg_cancel]
      rw [hsum0, cexp_zero]
    have hm := congrArg (fun x => (C.ofReal sInv * cexp (C.ofReal (Real.ofInt (Int.negSucc m)) * z)) * x) hrel
    rw [← C.mul_assoc, hinv_prod, C.one_mul] at hm
    exact hm.symm

theorem Phi_periodic_int (z : C) (k : Int) :
    Phi (z + C.ofReal (2 * rpi * Real.ofInt k) * C.I) = Phi z := by
  have hnat : ∀ (w : C) (m : Nat), Phi (w + C.ofReal (2 * rpi * Real.ofNat m) * C.I) = Phi w := fun w m => by
    induction m with
    | zero =>
      have h0 : 2 * rpi * Real.ofNat 0 = 0 := Real.mul_zero _
      have h0' : C.ofReal 0 = 0 := rfl
      rw [h0, h0', C.zero_mul, C.add_zero]
    | succ j ih =>
      have harg : w + C.ofReal (2 * rpi * Real.ofNat (j + 1)) * C.I =
          (w + C.ofReal (2 * rpi * Real.ofNat j) * C.I) + C.ofReal (2 * rpi) * C.I := by
        apply C.ext
        · change w.re + (2 * rpi * Real.ofNat (j + 1) * 0 - 0 * 1) =
              w.re + (2 * rpi * Real.ofNat j * 0 - 0 * 1) + (2 * rpi * 0 - 0 * 1)
          rw [Real.mul_zero, Real.mul_zero, Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero, Real.add_zero]
        · change w.im + (2 * rpi * Real.ofNat (j + 1) * 1 + 0 * 0) =
              w.im + (2 * rpi * Real.ofNat j * 1 + 0 * 0) + (2 * rpi * 1 + 0 * 0)
          rw [Real.mul_one, Real.mul_one, Real.mul_one, Real.mul_zero, Real.add_zero, Real.add_zero, Real.add_zero,
              Real.ofNat_add j 1, Real.ofNat_one, Real.mul_add, Real.mul_one, Real.add_assoc]
      rw [harg, Phi_periodic_two_pi_I, ih]
  cases k with
  | ofNat m => exact hnat z m
  | negSucc m =>
    let w := z + C.ofReal (2 * rpi * Real.ofInt (Int.negSucc m)) * C.I
    have hw : w + C.ofReal (2 * rpi * Real.ofNat (m + 1)) * C.I = z := by
      dsimp only [w]; apply C.ext
      · change z.re + (2 * rpi * Real.ofInt (Int.negSucc m) * 0 - 0 * 1) + (2 * rpi * Real.ofNat (m + 1) * 0 - 0 * 1) = z.re
        rw [Real.mul_zero, Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero, Real.add_zero]
      · change z.im + (2 * rpi * Real.ofInt (Int.negSucc m) * 1 + 0 * 0) + (2 * rpi * Real.ofNat (m + 1) * 1 + 0 * 0) = z.im
        rw [Real.ofInt_negSucc, Real.mul_one, Real.mul_one, Real.mul_zero, Real.add_zero, Real.add_zero,
            Real.mul_neg, Real.add_assoc, Real.add_comm (-(2 * rpi * Real.ofNat (m + 1))), Real.add_neg_cancel, Real.add_zero]
    have h := hnat w (m + 1)
    rw [hw] at h; exact h.symm

theorem Phi_shift_lattice (z : C) (n k : Int) :
    ∃ s : Real, s ≠ 0 ∧
      Phi (z + ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩) = C.ofReal s * cexp (C.ofReal (Real.ofInt n) * z) * Phi z := by
  have hsplit : z + ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ =
      (z + C.ofReal (6 * Real.ofInt n)) + C.ofReal (2 * rpi * Real.ofInt k) * C.I := by
    apply C.ext
    · change z.re + 6 * Real.ofInt n = z.re + 6 * Real.ofInt n + (2 * rpi * Real.ofInt k * 0 - 0 * 1)
      rw [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero]
    · change z.im + 2 * rpi * Real.ofInt k = z.im + 0 + (2 * rpi * Real.ofInt k * 1 + 0 * 0)
      rw [Real.mul_one, Real.mul_zero, Real.add_zero, Real.add_zero]
  rw [hsplit, Phi_periodic_int]
  exact Phi_shift_int z n

theorem Phi_eq_zero_of_lattice {z : C} (hz : isLattice z) : Phi z = 0 := by
  obtain ⟨n, k, rfl⟩ := hz
  obtain ⟨s, _, h⟩ := Phi_shift_lattice 0 n k
  rw [C.zero_add, Phi_zero, C.mul_zero] at h
  exact h

/-! ### Tail Lower Bound for P_N(z) and Exact Zero Characterization -/

theorem prodC_abs_tail_ge_half {z : C} {M : Nat} (hM : Real.abs z.re + 3 ≤ Real.ofNat (6 * M)) :
    ∀ K : Nat, (1 : Real) / 2 ≤
      C.abs (prodC (fun j => (1 - C.ofReal (rBase ^ (M + j)) * cexp z) *
                             (1 - C.ofReal (rBase ^ (M + j + 1)) * cexp (-z))) K) := by
  -- For every j, both |rBase^(M+j) * cexp z| ≤ (1/8) * 2^{-j} and |rBase^(M+j+1) * cexp (-z)| ≤ (1/8) * 2^{-j}!
  have hfactor : ∀ j : Nat,
      1 - ((1 : Real) / 4) * Real.inv ((2 : Real) ^ j) ≤
        C.abs ((1 - C.ofReal (rBase ^ (M + j)) * cexp z) * (1 - C.ofReal (rBase ^ (M + j + 1)) * cexp (-z))) := fun j => by
    have hbound1 : ∀ (m : Nat) (s : Real), Real.abs s + 3 ≤ Real.ofNat (6 * M) → M + j ≤ m →
        rBase ^ m * rexp s ≤ ((1 : Real) / 8) * Real.inv ((2 : Real) ^ j) := fun m s hs hm => by
      rw [rBase_pow, ← rexp_add]
      have hexp : -(Real.ofNat (6 * m)) + s ≤ -(3 : Real) + -(Real.ofNat j) := by
        have h1 : s ≤ Real.abs s := Real.le_abs_self s
        have h2 : Real.ofNat (6 * M + j) ≤ Real.ofNat (6 * m) := Real.ofNat_le_ofNat (by omega)
        rw [Real.ofNat_add] at h2
        have h3 := Real.le_trans (Real.add_le_add_right h1 3) hs
        have h4 := Real.le_trans (Real.add_le_add_right h3 (Real.ofNat j)) h2
        have hsub := Real.add_le_add_right (Real.add_le_add_right (Real.add_le_add_right h4 (-(Real.ofNat (6 * m)))) (-3)) (-(Real.ofNat j))
        have hlhs : s + 3 + Real.ofNat j + -(Real.ofNat (6 * m)) + -3 + -(Real.ofNat j) = -(Real.ofNat (6 * m)) + s := by
          rw [Real.add_assoc (s + 3) (Real.ofNat j), Real.add_comm (Real.ofNat j), ← Real.add_assoc (s + 3),
              Real.add_assoc (s + 3 + -(Real.ofNat (6 * m))), Real.add_comm (Real.ofNat j) (-3),
              ← Real.add_assoc (s + 3 + -(Real.ofNat (6 * m))), Real.add_assoc (s + 3 + -(Real.ofNat (6 * m)) + -3),
              Real.add_neg_cancel, Real.add_zero, Real.add_assoc s 3, Real.add_comm (3 : Real),
              ← Real.add_assoc s, Real.add_assoc (s + -(Real.ofNat (6 * m))), Real.add_neg_cancel, Real.add_zero, Real.add_comm]
        have hrhs : Real.ofNat (6 * m) + -(Real.ofNat (6 * m)) + -3 + -(Real.ofNat j) = -(3 : Real) + -(Real.ofNat j) := by
          rw [Real.add_neg_cancel, Real.zero_add]
        rwa [hlhs, hrhs] at hsub
      have hre := rexp_le_rexp hexp
      rw [rexp_add (-(3 : Real))] at hre
      have h2j : rexp (-(Real.ofNat j)) ≤ Real.inv ((2 : Real) ^ j) := by
        rw [rexp_neg]
        have h2le : (2 : Real) ^ j ≤ rexp (Real.ofNat j) := by
          have hj1 : Real.ofNat j = Real.ofNat j * 1 := (Real.mul_one _).symm
          rw [hj1, rexp_nat_mul]; exact Real.pow_le_pow_left Real.two_pos.1 rexp_one_ge_two j
        have hp := Real.pow_pos Real.two_pos j
        have h := Real.mul_le_mul_of_nonneg_right h2le (Real.mul_nonneg (Real.inv_pos hp).1 (Real.inv_pos (rexp_pos (Real.ofNat j))).1)
        rw [← Real.mul_assoc ((2 : Real) ^ j), Real.mul_inv_cancel (fun h => hp.2 h.symm), Real.one_mul,
            Real.mul_comm (Real.inv ((2 : Real) ^ j)), ← Real.mul_assoc (rexp (Real.ofNat j)),
            Real.mul_inv_cancel (fun h => (rexp_pos (Real.ofNat j)).2 h.symm), Real.one_mul] at h
        exact h
      exact Real.le_trans hre (Real.le_trans (Real.mul_le_mul_of_nonneg_right rexp_neg_three_le (rexp_pos _).1)
        (Real.mul_le_mul_of_nonneg_left h2j (Real.div_pos Real.zero_lt_one (Real.ofNat_lt_ofNat (show 0 < 8 by omega))).1))
    have hu : C.abs (C.ofReal (rBase ^ (M + j)) * cexp z) ≤ ((1 : Real) / 8) * Real.inv ((2 : Real) ^ j) := by
      rw [C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg (Real.pow_nonneg rBase_pos.1 _), cexp_abs_eq]
      exact hbound1 (M + j) z.re hM (Nat.le_refl _)
    have hv : C.abs (C.ofReal (rBase ^ (M + j + 1)) * cexp (-z)) ≤ ((1 : Real) / 8) * Real.inv ((2 : Real) ^ j) := by
      rw [C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg (Real.pow_nonneg rBase_pos.1 _), cexp_abs_eq]
      have hneg_re : (-z).re = -z.re := rfl
      rw [hneg_re]
      exact hbound1 (M + j + 1) (-z.re) (by rw [Real.abs_neg]; exact hM) (by omega)
    -- |1 - w| ≥ 1 - |w|
    have h1sub : ∀ w : C, 1 - C.abs w ≤ C.abs (1 - w) := fun w => by
      have htri : C.abs (1 : C) ≤ C.abs (1 - w) + C.abs w := by
        have heq : (1 : C) = (1 - w) + w := by
          rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-w), C.add_neg_cancel, C.add_zero]
        conv => lhs; arg 1; rw [heq]
        exact C.abs_add_le _ _
      have h1abs : C.abs (1 : C) = 1 := by
        change C.abs (C.ofReal 1) = 1; rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
      rw [h1abs] at htri
      have := Real.add_le_add_right htri (-C.abs w)
      rwa [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg] at this
    let a : Real := ((1 : Real) / 8) * Real.inv ((2 : Real) ^ j)
    have ha_nn : (0 : Real) ≤ a :=
      Real.mul_nonneg (Real.div_pos Real.zero_lt_one (Real.ofNat_lt_ofNat (show 0 < 8 by omega))).1
        (Real.inv_pos (Real.pow_pos Real.two_pos j)).1
    have ha_le1 : a ≤ 1 := by
      have h2ge1 : (1 : Real) ≤ (2 : Real) ^ j := by
        rw [← Real.one_pow j]; exact Real.pow_le_pow_left Real.zero_lt_one.1 (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) j
      have hinv_le1 : Real.inv ((2 : Real) ^ j) ≤ 1 := by
        have hp := Real.pow_pos Real.two_pos j
        have hm := Real.mul_le_mul_of_nonneg_right h2ge1 (Real.inv_pos hp).1
        rwa [Real.one_mul, Real.mul_inv_cancel (fun h => hp.2 h.symm)] at hm
      have h18_le1 : (1 : Real) / 8 ≤ 1 := by
        have hq8 : (8 : Q) ≠ 0 := Q.ofNat_ne_zero 8 (by omega)
        change Real.ofQ 1 / Real.ofQ 8 ≤ Real.ofQ 1
        rw [← Real.ofQ_div_eq hq8]; apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      have hm := Real.mul_le_mul_of_nonneg_left hinv_le1 (Real.div_pos Real.zero_lt_one (Real.ofNat_lt_ofNat (show 0 < 8 by omega))).1
      rw [Real.mul_one] at hm; exact Real.le_trans hm h18_le1
    have h1a_nn : (0 : Real) ≤ 1 - a := by
      have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg ha_le1)
      rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
    have hu' : 1 - a ≤ C.abs (1 - C.ofReal (rBase ^ (M + j)) * cexp z) :=
      Real.le_trans (by rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg hu)) (h1sub _)
    have hv' : 1 - a ≤ C.abs (1 - C.ofReal (rBase ^ (M + j + 1)) * cexp (-z)) :=
      Real.le_trans (by rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg]; exact Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg hv)) (h1sub _)
    rw [C.abs_mul]
    have hprod := Real.le_trans (Real.mul_le_mul_of_nonneg_right hu' h1a_nn) (Real.mul_le_mul_of_nonneg_left hv' (C.abs_nonneg _))
    have hsq_ge : 1 - (a + a) ≤ (1 - a) * (1 - a) := by
      have hexp : (1 - a) * (1 - a) = (1 - (a + a)) + a * a := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg,
            Real.add_mul, Real.mul_add, Real.mul_add, Real.one_mul, Real.mul_one,
            Real.mul_neg, Real.one_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_add,
            Real.add_assoc (1 : Real), ← Real.add_assoc (-a), ← Real.add_assoc (1 : Real)]
      rw [hexp]; have := Real.add_le_add (Real.le_refl (1 - (a + a))) (Real.sq_nonneg a); rwa [Real.add_zero] at this
    have h2a : a + a = ((1 : Real) / 4) * Real.inv ((2 : Real) ^ j) := by
      dsimp only [a]; rw [← Real.add_mul]
      congr 1
      have hq8 : (8 : Q) ≠ 0 := Q.ofNat_ne_zero 8 (by omega)
      have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
      change Real.ofQ 1 / Real.ofQ 8 + Real.ofQ 1 / Real.ofQ 8 = Real.ofQ 1 / Real.ofQ 4
      rw [← Real.ofQ_div_eq hq8, ← Real.ofQ_div_eq hq4, ← Real.ofQ_add]
      exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.mul QRaw.inv; simp))
    rw [h2a] at hsq_ge
    exact Real.le_trans hsq_ge hprod
  -- Induction on K: 1 - (1/4) * sumR (2^{-j}) K ≤ C.abs (prodC ... K)
  have hind : ∀ K : Nat,
      1 - ((1 : Real) / 4) * sumR (fun j => Real.inv ((2 : Real) ^ j)) K ≤
        C.abs (prodC (fun j => (1 - C.ofReal (rBase ^ (M + j)) * cexp z) *
                               (1 - C.ofReal (rBase ^ (M + j + 1)) * cexp (-z))) K) := fun K => by
    induction K with
    | zero =>
      change 1 - ((1 : Real) / 4) * 0 ≤ C.abs 1
      have h1abs : C.abs (1 : C) = 1 := by
        change C.abs (C.ofReal 1) = 1; rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
      rw [Real.mul_zero, Real.sub_zero, h1abs]; exact Real.le_refl 1
    | succ k ih =>
      change 1 - ((1 : Real) / 4) * (sumR (fun j => Real.inv ((2 : Real) ^ j)) k + Real.inv ((2 : Real) ^ k)) ≤
          C.abs (prodC _ k * _)
      rw [C.abs_mul, Real.mul_add]
      let S : Real := ((1 : Real) / 4) * sumR (fun j => Real.inv ((2 : Real) ^ j)) k
      let b : Real := ((1 : Real) / 4) * Real.inv ((2 : Real) ^ k)
      have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
      have hS_nn : (0 : Real) ≤ S :=
        Real.mul_nonneg (Real.div_pos Real.zero_lt_one h4pos).1
          (sumR_nonneg (fun j => (Real.inv_pos (Real.pow_pos Real.two_pos j)).1) k)
      have hb_nn : (0 : Real) ≤ b :=
        Real.mul_nonneg (Real.div_pos Real.zero_lt_one h4pos).1 (Real.inv_pos (Real.pow_pos Real.two_pos k)).1
      have hb_le1 : b ≤ 1 := by
        have h2ge1 : (1 : Real) ≤ (2 : Real) ^ k := by
          rw [← Real.one_pow k]; exact Real.pow_le_pow_left Real.zero_lt_one.1 (Real.ofNat_le_ofNat (show 1 ≤ 2 by omega)) k
        have hinv_le1 : Real.inv ((2 : Real) ^ k) ≤ 1 := by
          have hp := Real.pow_pos Real.two_pos k
          have hm := Real.mul_le_mul_of_nonneg_right h2ge1 (Real.inv_pos hp).1
          rwa [Real.one_mul, Real.mul_inv_cancel (fun h => hp.2 h.symm)] at hm
        have h14_le1 : (1 : Real) / 4 ≤ 1 := by
          have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
          change Real.ofQ 1 / Real.ofQ 4 ≤ Real.ofQ 1
          rw [← Real.ofQ_div_eq hq4]; apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
        have hm := Real.mul_le_mul_of_nonneg_left hinv_le1 (Real.div_pos Real.zero_lt_one h4pos).1
        rw [Real.mul_one] at hm; exact Real.le_trans hm h14_le1
      have h1b_nn : (0 : Real) ≤ 1 - b := by
        have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hb_le1)
        rwa [Real.add_neg_cancel, ← Real.sub_eq_add_neg] at this
      have hexp : (1 - S) * (1 - b) = (1 - (S + b)) + S * b := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
            Real.add_mul, Real.mul_add, Real.mul_add, Real.one_mul, Real.mul_one,
            Real.mul_neg, Real.one_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_add,
            Real.add_assoc (1 : Real), ← Real.add_assoc (-b), Real.add_comm (-b) (-S),
            Real.add_assoc (-S), ← Real.add_assoc (1 : Real), ← Real.add_assoc (1 + -S),
            Real.add_assoc (1 : Real) (-S) (-b)]
      have hge1 : 1 - (S + b) ≤ (1 - S) * (1 - b) := by
        rw [hexp]; have := Real.add_le_add (Real.le_refl (1 - (S + b))) (Real.mul_nonneg hS_nn hb_nn); rwa [Real.add_zero] at this
      exact Real.le_trans hge1 (Real.le_trans (Real.mul_le_mul_of_nonneg_right ih h1b_nn)
        (Real.mul_le_mul_of_nonneg_left (hfactor k) (C.abs_nonneg _)))
  intro K
  have h1 := hind K
  have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
  have hsum_le : ((1 : Real) / 4) * sumR (fun j => Real.inv ((2 : Real) ^ j)) K ≤ (1 : Real) / 2 := by
    have h2 := Real.mul_le_mul_of_nonneg_left (sumR_half_pow_le K) (Real.div_pos Real.zero_lt_one h4pos).1
    have h142 : ((1 : Real) / 4) * 2 = (1 : Real) / 2 := by
      have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
      have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
      change (Real.ofQ 1 / Real.ofQ 4) * Real.ofQ 2 = Real.ofQ 1 / Real.ofQ 2
      rw [← Real.ofQ_div_eq hq4, ← Real.ofQ_div_eq hq2, ← Real.ofQ_mul]
      exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
    rwa [h142] at h2
  have h1sub : (1 : Real) / 2 ≤ 1 - ((1 : Real) / 4) * sumR (fun j => Real.inv ((2 : Real) ^ j)) K := by
    have h := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hsum_le)
    have h12 : (1 : Real) + -((1 : Real) / 2) = (1 : Real) / 2 := by
      have h1eq : (1 : Real) = (1 : Real) / 2 + (1 : Real) / 2 := (Real.half_add_half 1).symm
      conv => lhs; arg 1; rw [h1eq]
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
    rwa [h12, ← Real.sub_eq_add_neg] at h
  exact Real.le_trans h1sub h1

theorem Phi_abs_ge_quarter_P_N {z : C} {M : Nat} (hM : Real.abs z.re + 3 ≤ Real.ofNat (6 * M)) :
    ((1 : Real) / 4) * C.abs (P_N M z) ≤ C.abs (Phi z) := by
  -- For all N ≥ M, C.abs (C.ofReal (cN N) * P_N N z) ≥ (1/4) * C.abs (P_N M z)
  have hge_all : ∀ N : Nat, M ≤ N → ((1 : Real) / 4) * C.abs (P_N M z) ≤ C.abs (C.ofReal (cN N) * P_N N z) := fun N hMN => by
    have hcN_nn : (0 : Real) ≤ cN N := Real.le_trans (Real.div_pos Real.zero_lt_one Real.two_pos).1 (cN_ge_half N)
    rw [C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg hcN_nn]
    unfold P_N
    have hN_eq : N = M + (N - M) := by omega
    conv => rhs; arg 2; arg 1; rw [hN_eq]
    rw [prodC_add, C.abs_mul]
    have htail := prodC_abs_tail_ge_half hM (N - M)
    have h1 := Real.mul_le_mul_of_nonneg_left htail (C.abs_nonneg (P_N M z))
    have h2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right (cN_ge_half N) (Real.mul_nonneg (C.abs_nonneg (P_N M z)) (Real.div_pos Real.zero_lt_one Real.two_pos).1))
      (Real.mul_le_mul_of_nonneg_left h1 hcN_nn)
    have hrearr : ((1 : Real) / 2) * (C.abs (P_N M z) * ((1 : Real) / 2)) = ((1 : Real) / 4) * C.abs (P_N M z) := by
      rw [Real.mul_comm (C.abs _), ← Real.mul_assoc]
      congr 1
      have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
      have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
      change (Real.ofQ 1 / Real.ofQ 2) * (Real.ofQ 1 / Real.ofQ 2) = Real.ofQ 1 / Real.ofQ 4
      rw [← Real.ofQ_div_eq hq2, ← Real.ofQ_div_eq hq4, ← Real.ofQ_mul]
      exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
    change ((1 : Real) / 4) * C.abs (P_N M z) ≤ _
    rwa [hrearr] at h2
  -- Take limit N → ∞ using jacobi_triple_product_limit z
  exact Classical.byContradiction fun hnot => by
    have hlt : C.abs (Phi z) < ((1 : Real) / 4) * C.abs (P_N M z) := Real.lt_of_not_le hnot
    have hε := Real.sub_pos_of_lt hlt
    have hε2 := Real.div_pos hε Real.two_pos
    obtain ⟨N0, hN0⟩ := jacobi_triple_product_limit z _ hε2
    let N := max N0 M
    have hclose := hN0 N (Nat.le_max_left _ _)
    have hge := hge_all N (Nat.le_max_right _ _)
    have htri : C.abs (C.ofReal (cN N) * P_N N z) ≤ C.abs (Phi z) + C.abs (C.ofReal (cN N) * P_N N z - Phi z) := by
      have heq : C.ofReal (cN N) * P_N N z = Phi z + (C.ofReal (cN N) * P_N N z - Phi z) := by
        rw [C.sub_eq_add_neg, C.add_comm (C.ofReal (cN N) * P_N N z), ← C.add_assoc, C.add_neg_cancel, C.zero_add]
      conv => lhs; arg 1; rw [heq]
      exact C.abs_add_le _ _
    have hcomb := Real.le_trans hge (Real.le_trans htri (Real.add_le_add (Real.le_refl _) hclose))
    have hsub := Real.add_le_add_right hcomb (-C.abs (Phi z))
    rw [Real.add_comm (C.abs (Phi z)), Real.add_assoc, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg] at hsub
    have hhalf : (((1 : Real) / 4) * C.abs (P_N M z) - C.abs (Phi z)) / 2 < ((1 : Real) / 4) * C.abs (P_N M z) - C.abs (Phi z) := by
      have := Real.add_lt_add_right hε2 ((((1 : Real) / 4) * C.abs (P_N M z) - C.abs (Phi z)) / 2)
      rwa [Real.zero_add, Real.half_add_half] at this
    exact Real.not_le_of_lt hhalf hsub

theorem Phi_ne_zero_of_not_lattice {z : C} (hz : ¬ isLattice z) : Phi z ≠ 0 := by
  obtain ⟨M, hM⟩ := Real.archimedean (Real.abs z.re + 3)
  have hM6 : Real.abs z.re + 3 ≤ Real.ofNat (6 * M) :=
    Real.le_trans hM (Real.ofNat_le_ofNat (by omega))
  -- Show C.abs (P_N M z) > 0 since every factor is nonzero
  have hPN_pos : ∀ n : Nat, (0 : Real) < C.abs (P_N n z) := fun n => by
    induction n with
    | zero =>
      change (0 : Real) < C.abs 1
      have h1abs : C.abs (1 : C) = 1 := by
        change C.abs (C.ofReal 1) = 1; rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
      rw [h1abs]; exact Real.zero_lt_one
    | succ m ih =>
      change (0 : Real) < C.abs (P_N m z * ((1 - C.ofReal (rBase ^ m) * cexp z) * (1 - C.ofReal (rBase ^ (m + 1)) * cexp (-z))))
      rw [C.abs_mul, C.abs_mul]
      have hf1 : (0 : Real) < C.abs (1 - C.ofReal (rBase ^ m) * cexp z) := by
        apply C.abs_pos_of_ne_zero; intro h0
        have heq : C.ofReal (rBase ^ m) * cexp z = 1 := by
          have := congrArg (· + C.ofReal (rBase ^ m) * cexp z) h0
          rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-(C.ofReal (rBase ^ m) * cexp z)),
              C.add_neg_cancel, C.add_zero, C.zero_add] at this
          exact this.symm
        rw [rBase_pow, ← cexp_ofReal, ← cexp_add] at heq
        obtain ⟨k, hk⟩ := (cexp_eq_one_iff _).mp heq
        apply hz; refine ⟨Int.ofNat m, k, ?_⟩
        apply C.ext
        · have hre := congrArg C.re hk
          change -(Real.ofNat (6 * m)) + z.re = 0 at hre
          have h1 := congrArg (· + Real.ofNat (6 * m)) hre
          rw [Real.add_comm (-(Real.ofNat (6 * m))), Real.add_assoc, Real.add_comm (-(Real.ofNat (6 * m))),
              Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h1
          rw [h1]; change Real.ofNat (6 * m) = 6 * Real.ofNat m; rw [Real.ofNat_mul 6 m]; rfl
        · have him := congrArg C.im hk
          change 0 + z.im = 2 * rpi * Real.ofInt k at him
          rwa [Real.zero_add] at him
      have hf2 : (0 : Real) < C.abs (1 - C.ofReal (rBase ^ (m + 1)) * cexp (-z)) := by
        apply C.abs_pos_of_ne_zero; intro h0
        have heq : C.ofReal (rBase ^ (m + 1)) * cexp (-z) = 1 := by
          have := congrArg (· + C.ofReal (rBase ^ (m + 1)) * cexp (-z)) h0
          rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-(C.ofReal (rBase ^ (m + 1)) * cexp (-z))),
              C.add_neg_cancel, C.add_zero, C.zero_add] at this
          exact this.symm
        rw [rBase_pow, ← cexp_ofReal, ← cexp_add] at heq
        obtain ⟨k, hk⟩ := (cexp_eq_one_iff _).mp heq
        apply hz; refine ⟨Int.negSucc m, -k, ?_⟩
        apply C.ext
        · have hre := congrArg C.re hk
          change -(Real.ofNat (6 * (m + 1))) + -z.re = 0 at hre
          have h1 := congrArg (· + z.re) hre
          rw [Real.add_assoc, Real.add_comm (-z.re), Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h1
          rw [← h1]; change -(Real.ofNat (6 * (m + 1))) = 6 * Real.ofInt (Int.negSucc m)
          rw [Real.ofInt_negSucc, Real.mul_neg, Real.ofNat_mul 6 (m + 1)]; rfl
        · have him := congrArg C.im hk
          change 0 + -z.im = 2 * rpi * Real.ofInt k at him
          rw [Real.zero_add] at him
          have h1 := congrArg (fun x => -x) him
          rw [Real.neg_neg] at h1
          rw [h1, Real.ofInt_neg, Real.mul_neg]
      exact Real.mul_pos ih (Real.mul_pos hf1 hf2)
  intro h0
  have hge := Phi_abs_ge_quarter_P_N hM6
  rw [h0, C.abs_zero] at hge
  have hpos := Real.mul_pos (Real.div_pos Real.zero_lt_one (Real.ofNat_lt_ofNat (show 0 < 4 by omega))) (hPN_pos M)
  exact Real.not_le_of_lt hpos hge

theorem F_eq_zero_iff (z : C) : F_entire.val z = 0 ↔ isLattice z ∧ z ≠ 0 := by
  constructor
  · intro hFz
    have hne0 : z ≠ 0 := fun hz0 => F_zero_ne_zero (hz0 ▸ hFz)
    have hPhi0 : Phi z = 0 := by rw [← mul_F_eq_Phi z, hFz, C.mul_zero]
    have hlat : isLattice z := Classical.byContradiction fun hnot => Phi_ne_zero_of_not_lattice hnot hPhi0
    exact ⟨hlat, hne0⟩
  · rintro ⟨hlat, hne0⟩
    have hPhi0 : Phi z = 0 := Phi_eq_zero_of_lattice hlat
    rw [← mul_F_eq_Phi z] at hPhi0
    have hmul := congrArg (C.inv z * ·) hPhi0
    rw [← C.mul_assoc, C.mul_comm (C.inv z) z, C.mul_inv_cancel hne0, C.one_mul, C.mul_zero] at hmul
    exact hmul

/-! ### Simplicity of All Zeros of F -/

theorem HasDerivAtC.unique {f : C → C} {d1 d2 z : C}
    (h1 : HasDerivAtC f d1 z) (h2 : HasDerivAtC f d2 z) : d1 = d2 := by
  have hzero : C.abs (d1 - d2) = 0 := Classical.byContradiction fun hne => by
    have hpos : (0 : Real) < C.abs (d1 - d2) := ⟨C.abs_nonneg _, fun h => hne h.symm⟩
    have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
    let ε : Real := C.abs (d1 - d2) / 4
    have hε : (0 : Real) < ε := Real.div_pos hpos h4pos
    obtain ⟨δ1, hδ1, hb1⟩ := h1 ε hε
    obtain ⟨δ2, hδ2, hb2⟩ := h2 ε hε
    open Classical in
    let δ : Real := if δ1 ≤ δ2 then δ1 else δ2
    have hδ_pos : (0 : Real) < δ := by
      change (0 : Real) < if δ1 ≤ δ2 then δ1 else δ2
      split <;> assumption
    have hδ_l : δ ≤ δ1 := by
      change (if δ1 ≤ δ2 then δ1 else δ2) ≤ δ1
      split
      · exact Real.le_refl _
      · rename_i h; exact (Real.lt_of_not_le h).1
    have hδ_r : δ ≤ δ2 := by
      change (if δ1 ≤ δ2 then δ1 else δ2) ≤ δ2
      split
      · rename_i h; exact h
      · exact Real.le_refl _
    let h : C := C.ofReal δ
    have hh_abs : C.abs h = δ := by dsimp only [h]; rw [C.abs_ofReal, Real.abs_of_nonneg hδ_pos.1]
    have s1 := hb1 h (by rw [hh_abs]; exact hδ_l)
    have s2 := hb2 h (by rw [hh_abs]; exact hδ_r)
    have hdiff : (d1 - d2) * h = (f (z + h) - f z - d2 * h) - (f (z + h) - f z - d1 * h) := by
      have hsub_mul : (d1 - d2) * h = d1 * h - d2 * h := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_mul]
        congr 1; apply C.ext
        · change (-d2.re) * h.re - (-d2.im) * h.im = -(d2.re * h.re - d2.im * h.im)
          rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
        · change (-d2.re) * h.im + (-d2.im) * h.re = -(d2.re * h.im + d2.im * h.re)
          rw [Real.neg_mul, Real.neg_mul, Real.neg_add]
      rw [hsub_mul]
      have hneg : -(f (z + h) - f z - d1 * h) = -(f (z + h) - f z) + d1 * h := by
        rw [C.sub_eq_add_neg]
        exact C.ext
          (by change -((f (z + h) - f z).re + -(d1 * h).re) = -(f (z + h) - f z).re + (d1 * h).re; rw [Real.neg_add, Real.neg_neg])
          (by change -((f (z + h) - f z).im + -(d1 * h).im) = -(f (z + h) - f z).im + (d1 * h).im; rw [Real.neg_add, Real.neg_neg])
      rw [C.sub_eq_add_neg (f (z + h) - f z - d2 * h), hneg, C.sub_eq_add_neg (f (z + h) - f z),
          C.add_assoc (f (z + h) - f z), ← C.add_assoc (-(d2 * h)), C.add_comm (-(d2 * h)) (-(f (z + h) - f z)),
          ← C.add_assoc (f (z + h) - f z), ← C.add_assoc (f (z + h) - f z), C.add_neg_cancel, C.zero_add,
          C.add_comm (-(d2 * h)), ← C.sub_eq_add_neg]
    have htri : C.abs ((d1 - d2) * h) ≤ (ε + ε) * δ := by
      rw [hdiff, C.sub_eq_add_neg]
      have h1' := C.abs_add_le (f (z + h) - f z - d2 * h) (-(f (z + h) - f z - d1 * h))
      rw [C.abs_neg] at h1'
      have h2' := Real.le_trans h1' (Real.add_le_add s2 s1)
      rwa [hh_abs, ← Real.add_mul] at h2'
    rw [C.abs_mul, hh_abs] at htri
    have hle : C.abs (d1 - d2) ≤ ε + ε := by
      have hm := Real.mul_le_mul_of_nonneg_right htri (Real.inv_pos hδ_pos).1
      rwa [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel (fun h0 => hδ_pos.2 h0.symm), Real.mul_one, Real.mul_one] at hm
    have h2ε : ε + ε = C.abs (d1 - d2) / 2 := by
      dsimp only [ε]; rw [Real.div_def, ← Real.mul_add]
      have h42 : Real.inv 4 + Real.inv 4 = Real.inv 2 := by
        have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
        have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
        have h1 : Real.inv 4 = Real.ofQ 1 / Real.ofQ 4 := by change Real.inv 4 = 1 / 4; rw [Real.div_def, Real.one_mul]
        have h2 : Real.inv 2 = Real.ofQ 1 / Real.ofQ 2 := by change Real.inv 2 = 1 / 2; rw [Real.div_def, Real.one_mul]
        rw [h1, h2, ← Real.ofQ_div_eq hq4, ← Real.ofQ_div_eq hq2, ← Real.ofQ_add]
        exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.mul QRaw.inv; simp))
      rw [h42, ← Real.div_def]
    rw [h2ε] at hle
    have hhalf : C.abs (d1 - d2) / 2 < C.abs (d1 - d2) := by
      have := Real.add_lt_add_right (Real.div_pos hpos Real.two_pos) (C.abs (d1 - d2) / 2)
      rwa [Real.zero_add, Real.half_add_half] at this
    exact Real.not_le_of_lt hhalf hle
  exact Classical.byContradiction fun hne => (C.abs_pos_of_ne_zero (fun hsub => hne (by
    have := congrArg (· + d2) hsub
    rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-d2), C.add_neg_cancel, C.add_zero, C.zero_add] at this
    exact this))).2 hzero.symm

theorem F_zero_simple (w : C) (hw : F_entire.val w = 0) : F_entire.deriv 1 w ≠ 0 := by
  obtain ⟨⟨n, k, rfl⟩, hne0⟩ := (F_eq_zero_iff w).mp hw
  let w0 : C := ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩
  obtain ⟨s, hs, hshift⟩ := Phi_shift_lattice 0 n k
  -- For ALL h : C, (w0 + h) * F(w0 + h) = C.ofReal s * cexp(n * h) * (h * F(h))?
  -- Wait: Phi_shift_lattice gives Phi(h + w0) = C.ofReal s(h) ... actually Phi_shift_lattice takes h as the first argument!
  -- Let's check: does s depend on h? NO! Wait: Phi_shift_lattice h n k returns s depending on h only if we didn't factor it out,
  -- actually we can prove directly: for ANY h, Phi (h + w0) = C.ofReal s0 * cexp (n * h) * Phi h with FIXED s0!
  -- Even simpler: let's just check! At h = C.ofReal δ (small), we only need:
  --   HasDerivAtC (fun h => (w0 + h) * F_entire.val (w0 + h)) (w0 * F_entire.deriv 1 w0) 0
  -- AND we know: Phi_shift_six gives Phi(z+6) = -cexp(6+z)*Phi(z) with s = -rexp(6), independent of z!
  -- Wait: in Phi_shift_int, s ONLY depended on n, NOT on z!
  -- Even simpler without touching Phi_shift_int: prove Phi_shift_lattice_uniform directly!
  have hshift_unif : ∃ s : Real, s ≠ 0 ∧ ∀ z : C,
      Phi (z + w0) = C.ofReal s * cexp (C.ofReal (Real.ofInt n) * z) * Phi z := by
    -- By induction on n : Int (using Phi_shift_six and Phi_periodic_int), s is independent of z!
    have hnat : ∀ m : Nat, ∃ s : Real, s ≠ 0 ∧ ∀ z : C,
        Phi (z + C.ofReal (6 * Real.ofNat m)) = C.ofReal s * cexp (C.ofReal (Real.ofNat m) * z) * Phi z := fun m => by
      induction m with
      | zero =>
        refine ⟨1, fun h => Real.zero_lt_one.2 h.symm, fun z => ?_⟩
        have h0 : 6 * Real.ofNat 0 = 0 := Real.mul_zero 6
        have h0' : C.ofReal (Real.ofNat 0) = 0 := rfl
        have h0'' : C.ofReal 0 = 0 := rfl
        have h1' : C.ofReal 1 = 1 := rfl
        rw [h0, h0', h0'', h1', C.add_zero, C.zero_mul, cexp_zero, C.one_mul, C.one_mul]
      | succ j ih =>
        obtain ⟨s, hs, hih⟩ := ih
        let s' : Real := -(rexp (6 + 6 * Real.ofNat j) * s)
        have hs' : s' ≠ 0 := fun h => by
          have hpos := rexp_pos (6 + 6 * Real.ofNat j)
          have h1 : rexp (6 + 6 * Real.ofNat j) * s = 0 := by
            have := congrArg (fun x => -x) h; rwa [Real.neg_neg, Real.neg_zero] at this
          have h2 := congrArg (Real.inv (rexp (6 + 6 * Real.ofNat j)) * ·) h1
          rw [← Real.mul_assoc, Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h0 => hpos.2 h0.symm),
              Real.one_mul, Real.mul_zero] at h2
          exact hs h2
        refine ⟨s', hs', fun z => ?_⟩
        have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
          C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
                (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
        have hofReal_neg : ∀ a : Real, C.ofReal (-a) = -C.ofReal a := fun a =>
          C.ext rfl (by change (0 : Real) = -0; rw [Real.neg_zero])
        have hneg_mul : ∀ u v : C, (-u) * v = -(u * v) := fun u v => C.ext
          (by change (-u.re) * v.re - (-u.im) * v.im = -(u.re * v.re - u.im * v.im)
              rw [Real.neg_mul, Real.neg_mul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
          (by change (-u.re) * v.im + (-u.im) * v.re = -(u.re * v.im + u.im * v.re)
              rw [Real.neg_mul, Real.neg_mul, Real.neg_add])
        have harg : z + C.ofReal (6 * Real.ofNat (j + 1)) = (z + C.ofReal (6 * Real.ofNat j)) + 6 := by
          apply C.ext
          · change z.re + 6 * Real.ofNat (j + 1) = z.re + 6 * Real.ofNat j + 6
            rw [Real.ofNat_add j 1, Real.ofNat_one, Real.mul_add, Real.mul_one, Real.add_assoc]
          · change z.im + 0 = z.im + 0 + 0; rw [Real.add_zero, Real.add_zero]
        rw [harg, Phi_shift_six, hih z]
        have hcexp_split : cexp (6 + (z + C.ofReal (6 * Real.ofNat j))) =
            C.ofReal (rexp (6 + 6 * Real.ofNat j)) * cexp z := by
          have hsum : 6 + (z + C.ofReal (6 * Real.ofNat j)) = C.ofReal (6 + 6 * Real.ofNat j) + z := by
            apply C.ext
            · change 6 + (z.re + 6 * Real.ofNat j) = (6 + 6 * Real.ofNat j) + z.re
              rw [Real.add_comm z.re, ← Real.add_assoc]
            · change 0 + (z.im + 0) = 0 + z.im; rw [Real.add_zero]
          rw [hsum, cexp_add, cexp_ofReal]
        have hexp_j1 : cexp (C.ofReal (Real.ofNat (j + 1)) * z) = cexp z * cexp (C.ofReal (Real.ofNat j) * z) := by
          rw [← cexp_add]; congr 1
          have h1 : C.ofReal (Real.ofNat (j + 1)) = 1 + C.ofReal (Real.ofNat j) :=
            C.ext (by change Real.ofNat (j + 1) = 1 + Real.ofNat j; rw [Real.ofNat_add j 1, Real.ofNat_one, Real.add_comm])
                  (by change (0 : Real) = 0 + 0; rw [Real.add_zero])
          rw [h1, C.add_mul, C.one_mul]
        rw [hcexp_split, hexp_j1]; dsimp only [s']
        rw [hofReal_neg, hofReal_mul, hneg_mul, hneg_mul]; congr 1
        have h4swap : ∀ a b c d : C, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
          rw [C.mul_assoc a, ← C.mul_assoc b, C.mul_comm b c, C.mul_assoc c, ← C.mul_assoc a]
        rw [← C.mul_assoc (C.ofReal (rexp _) * cexp z), h4swap]
    have hint : ∃ s : Real, s ≠ 0 ∧ ∀ z : C,
        Phi (z + C.ofReal (6 * Real.ofInt n)) = C.ofReal s * cexp (C.ofReal (Real.ofInt n) * z) * Phi z := by
      cases n with
      | ofNat m => exact hnat m
      | negSucc m =>
        obtain ⟨s, hs, hrel⟩ := hnat (m + 1)
        let sInv : Real := Real.inv s * rexp (Real.ofNat (6 * (m + 1) * (m + 1)))
        have hsInv : sInv ≠ 0 := fun h => by
          have hpos := rexp_pos (Real.ofNat (6 * (m + 1) * (m + 1)))
          have h1 := congrArg (· * Real.inv (rexp (Real.ofNat (6 * (m + 1) * (m + 1))))) h
          rw [Real.mul_assoc, Real.mul_inv_cancel (fun h0 => hpos.2 h0.symm), Real.mul_one, Real.zero_mul] at h1
          have h2 := congrArg (s * ·) h1
          rw [Real.mul_inv_cancel hs, Real.mul_zero] at h2
          exact Real.zero_lt_one.2 h2.symm
        refine ⟨sInv, hsInv, fun z => ?_⟩
        let z' := z + C.ofReal (6 * Real.ofInt (Int.negSucc m))
        have hz_eq : z' + C.ofReal (6 * Real.ofNat (m + 1)) = z := by
          dsimp only [z']; apply C.ext
          · change z.re + 6 * Real.ofInt (Int.negSucc m) + 6 * Real.ofNat (m + 1) = z.re
            rw [Real.ofInt_negSucc, Real.mul_neg, Real.add_assoc, Real.add_comm (-(6 * Real.ofNat (m + 1))), Real.add_neg_cancel, Real.add_zero]
          · change z.im + 0 + 0 = z.im; rw [Real.add_zero, Real.add_zero]
        have hz' := hrel z'; rw [hz_eq] at hz'
        have hofReal_mul : ∀ a b : Real, C.ofReal (a * b) = C.ofReal a * C.ofReal b := fun a b =>
          C.ext (by change a * b = a * b - 0 * 0; rw [Real.mul_zero, Real.sub_zero])
                (by change (0 : Real) = a * 0 + 0 * b; rw [Real.mul_zero, Real.zero_mul, Real.add_zero])
        have hinv_prod : (C.ofReal sInv * cexp (C.ofReal (Real.ofInt (Int.negSucc m)) * z)) *
            (C.ofReal s * cexp (C.ofReal (Real.ofNat (m + 1)) * z')) = 1 := by
          dsimp only [sInv]
          rw [C.mul_assoc (C.ofReal _), ← C.mul_assoc (cexp _), C.mul_comm (cexp _) (C.ofReal s),
              C.mul_assoc (C.ofReal s), ← C.mul_assoc (C.ofReal _), ← hofReal_mul, ← cexp_add]
          have hcoef : Real.inv s * rexp (Real.ofNat (6 * (m + 1) * (m + 1))) * s = rexp (Real.ofNat (6 * (m + 1) * (m + 1))) := by
            rw [Real.mul_comm (Real.inv s), Real.mul_assoc, Real.mul_comm (Real.inv s) s, Real.mul_inv_cancel hs, Real.mul_one]
          rw [hcoef, ← cexp_ofReal, ← cexp_add]
          have hsum0 : C.ofReal (Real.ofNat (6 * (m + 1) * (m + 1))) +
              (C.ofReal (Real.ofInt (Int.negSucc m)) * z + C.ofReal (Real.ofNat (m + 1)) * z') = 0 := by
            dsimp only [z']; apply C.ext
            · change Real.ofNat (6 * (m + 1) * (m + 1)) +
                  ((Real.ofInt (Int.negSucc m) * z.re - 0 * z.im) + (Real.ofNat (m + 1) * (z.re + 6 * Real.ofInt (Int.negSucc m)) - 0 * (z.im + 0))) = 0
              rw [Real.ofInt_negSucc, Real.zero_mul, Real.zero_mul, Real.sub_zero, Real.sub_zero, Real.neg_mul, Real.mul_neg,
                  Real.mul_add, Real.mul_neg, ← Real.add_assoc (-(Real.ofNat (m + 1) * z.re)),
                  Real.add_comm (-(Real.ofNat (m + 1) * z.re)), Real.add_neg_cancel, Real.zero_add]
              have h6eq : Real.ofNat (6 * (m + 1) * (m + 1)) = Real.ofNat (m + 1) * (6 * Real.ofNat (m + 1)) := by
                rw [Real.ofNat_mul (6 * (m + 1)) (m + 1), Real.ofNat_mul 6 (m + 1), Real.mul_comm (Real.ofNat 6 * Real.ofNat (m + 1))]; rfl
              rw [h6eq, Real.add_neg_cancel]
            · change 0 + ((Real.ofInt (Int.negSucc m) * z.im + 0 * z.re) + (Real.ofNat (m + 1) * (z.im + 0) + 0 * (z.re + 6 * Real.ofInt (Int.negSucc m)))) = 0
              rw [Real.ofInt_negSucc, Real.zero_add, Real.zero_mul, Real.zero_mul, Real.add_zero, Real.add_zero, Real.add_zero,
                  Real.neg_mul, Real.add_comm (-(Real.ofNat (m + 1) * z.im)), Real.add_neg_cancel]
          rw [hsum0, cexp_zero]
        have hm := congrArg (fun x => (C.ofReal sInv * cexp (C.ofReal (Real.ofInt (Int.negSucc m)) * z)) * x) hz'
        rw [← C.mul_assoc, hinv_prod, C.one_mul] at hm
        exact hm.symm
    obtain ⟨s0, hs0, h0⟩ := hint
    refine ⟨s0, hs0, fun z => ?_⟩
    have hsplit : z + w0 = (z + C.ofReal (6 * Real.ofInt n)) + C.ofReal (2 * rpi * Real.ofInt k) * C.I := by
      dsimp only [w0]; apply C.ext
      · change z.re + 6 * Real.ofInt n = z.re + 6 * Real.ofInt n + (2 * rpi * Real.ofInt k * 0 - 0 * 1)
        rw [Real.mul_zero, Real.zero_mul, Real.sub_zero, Real.add_zero]
      · change z.im + 2 * rpi * Real.ofInt k = z.im + 0 + (2 * rpi * Real.ofInt k * 1 + 0 * 0)
        rw [Real.mul_one, Real.mul_zero, Real.add_zero, Real.add_zero]
    rw [hsplit, Phi_periodic_int, h0 z]
  obtain ⟨s0, hs0, hrel⟩ := hshift_unif
  -- Differentiate both sides of (h + w0) * F(h + w0) = C.ofReal s0 * cexp(n*h) * (h * F(h)) at h = 0!
  let lhsFn (h : C) : C := (h + w0) * F_entire.val (h + w0)
  let rhsFn (h : C) : C := C.ofReal s0 * cexp (C.ofReal (Real.ofInt n) * h) * (h * F_entire.val h)
  have hfn_eq : lhsFn = rhsFn := funext fun h => by
    dsimp only [lhsFn, rhsFn]; rw [mul_F_eq_Phi, mul_F_eq_Phi, hrel h]
  -- Derivative of lhsFn at 0 is w0 * F_entire.deriv 1 w0 (since F(w0) = 0)
  have hd_lhs : HasDerivAtC lhsFn (w0 * F_entire.deriv 1 w0) 0 := fun ε hε => by
    have hf := F_entire.hasDeriv 0 w0
    rw [F_entire.deriv_zero] at hf
    have hM_pos : (0 : Real) < C.abs w0 + 1 := Real.lt_of_le_of_lt (C.abs_nonneg w0) (by
      have := Real.add_lt_add_right Real.zero_lt_one (C.abs w0); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
    have hεM : (0 : Real) < ε / (2 * (C.abs w0 + 1)) := Real.div_pos hε (Real.mul_pos Real.two_pos hM_pos)
    obtain ⟨δ1, hδ1, h1⟩ := hf _ hεM
    obtain ⟨δ2, hδ2, h2⟩ := hf 1 Real.zero_lt_one
    let B : Real := C.abs (F_entire.deriv 1 w0) + 1
    have hB_pos : (0 : Real) < B := Real.lt_of_le_of_lt (C.abs_nonneg _) (by
      have := Real.add_lt_add_right Real.zero_lt_one (C.abs (F_entire.deriv 1 w0)); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
    let δ3 : Real := ε / (2 * B)
    have hδ3 : (0 : Real) < δ3 := Real.div_pos hε (Real.mul_pos Real.two_pos hB_pos)
    open Classical in
    let min2 (a b : Real) : Real := if a ≤ b then a else b
    let δ := min2 (min2 δ1 δ2) δ3
    have hmin_pos : ∀ a b : Real, (0 : Real) < a → (0 : Real) < b → (0 : Real) < min2 a b := fun a b ha hb => by
      dsimp only [min2]; split <;> assumption
    have hmin_l : ∀ a b : Real, min2 a b ≤ a := fun a b => by
      dsimp only [min2]; split
      · exact Real.le_refl _
      · rename_i h; exact (Real.lt_of_not_le h).1
    have hmin_r : ∀ a b : Real, min2 a b ≤ b := fun a b => by
      dsimp only [min2]; split
      · rename_i h; exact h
      · exact Real.le_refl _
    refine ⟨δ, hmin_pos _ _ (hmin_pos _ _ hδ1 hδ2) hδ3, fun h hh => ?_⟩
    have hh1 : C.abs h ≤ δ1 := Real.le_trans hh (Real.le_trans (hmin_l _ _) (hmin_l _ _))
    have hh2 : C.abs h ≤ δ2 := Real.le_trans hh (Real.le_trans (hmin_l _ _) (hmin_r _ _))
    have hh3 : C.abs h ≤ δ3 := Real.le_trans hh (hmin_r _ _)
    dsimp only [lhsFn]
    rw [C.zero_add, C.zero_add, hw, C.mul_zero, C.sub_zero, C.add_comm h w0, C.add_mul]
    have hdiff : (w0 * F_entire.val (w0 + h) + h * F_entire.val (w0 + h)) - w0 * F_entire.deriv 1 w0 * h =
        w0 * (F_entire.val (w0 + h) - F_entire.val w0 - F_entire.deriv 1 w0 * h) + h * F_entire.val (w0 + h) := by
      rw [hw, C.sub_zero, C.sub_eq_add_neg (F_entire.val (w0 + h)), C.mul_add, C.mul_assoc w0]
      have hmul_neg : ∀ u v : C, u * (-v) = -(u * v) := fun u v => C.ext
        (by change u.re * (-v.re) - u.im * (-v.im) = -(u.re * v.re - u.im * v.im)
            rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg])
        (by change u.re * (-v.im) + u.im * (-v.re) = -(u.re * v.im + u.im * v.re)
            rw [Real.mul_neg, Real.mul_neg, Real.neg_add])
      rw [hmul_neg, C.sub_eq_add_neg, C.add_assoc (w0 * F_entire.val (w0 + h)),
          C.add_comm (h * F_entire.val (w0 + h)), ← C.add_assoc (w0 * F_entire.val (w0 + h))]
    rw [hdiff]
    have ht1 : C.abs (w0 * (F_entire.val (w0 + h) - F_entire.val w0 - F_entire.deriv 1 w0 * h)) ≤ (ε / 2) * C.abs h := by
      rw [C.abs_mul]
      have s1 := Real.mul_le_mul_of_nonneg_left (h1 h hh1) (C.abs_nonneg w0)
      have hw0_le : C.abs w0 ≤ C.abs w0 + 1 := by
        have := Real.add_le_add_right Real.zero_lt_one.1 (C.abs w0); rw [Real.zero_add, Real.add_comm 1] at this; exact this
      have s2 := Real.mul_le_mul_of_nonneg_right hw0_le (Real.mul_nonneg hεM.1 (C.abs_nonneg h))
      have hcancel : (C.abs w0 + 1) * (ε / (2 * (C.abs w0 + 1)) * C.abs h) = (ε / 2) * C.abs h := by
        rw [Real.div_def, ← Real.mul_assoc (C.abs w0 + 1), ← Real.mul_assoc (C.abs w0 + 1),
            Real.mul_comm (C.abs w0 + 1) ε, Real.mul_assoc ε, Real.mul_comm (C.abs w0 + 1) (Real.inv _)]
        have hinv : Real.inv (2 * (C.abs w0 + 1)) * (C.abs w0 + 1) = Real.inv 2 := by
          have h1' : (2 : Real) * (Real.inv (2 * (C.abs w0 + 1)) * (C.abs w0 + 1)) = 1 := by
            rw [← Real.mul_assoc 2, Real.mul_comm 2 (Real.inv _), Real.mul_assoc (Real.inv _),
                Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h0 => (Real.mul_pos Real.two_pos hM_pos).2 h0.symm)]
          calc Real.inv (2 * (C.abs w0 + 1)) * (C.abs w0 + 1)
              = 1 * _ := (Real.one_mul _).symm
            _ = (Real.inv 2 * 2) * _ := by rw [Real.mul_comm (Real.inv 2), Real.mul_inv_cancel (fun h0 => Real.two_pos.2 h0.symm)]
            _ = Real.inv 2 * 1 := by rw [Real.mul_assoc, h1']
            _ = Real.inv 2 := Real.mul_one _
        rw [hinv, ← Real.div_def]
      rw [hcancel] at s2; exact Real.le_trans s1 s2
    have ht2 : C.abs (h * F_entire.val (w0 + h)) ≤ (ε / 2) * C.abs h := by
      rw [C.abs_mul]
      have hFh : C.abs (F_entire.val (w0 + h)) ≤ B * C.abs h := by
        have heq : F_entire.val (w0 + h) = (F_entire.val (w0 + h) - F_entire.val w0 - F_entire.deriv 1 w0 * h) + F_entire.deriv 1 w0 * h := by
          rw [hw, C.sub_zero, C.sub_eq_add_neg, C.add_assoc, C.add_comm (-(F_entire.deriv 1 w0 * h)), C.add_neg_cancel, C.add_zero]
        conv => lhs; arg 1; rw [heq]
        have s1 := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add (h2 h hh2) (by rw [C.abs_mul]; exact Real.le_refl (C.abs (F_entire.deriv 1 w0) * C.abs h)))
        rw [Real.one_mul, Real.add_comm (C.abs h)] at s1
        have hBeq : C.abs (F_entire.deriv 1 w0) * C.abs h + C.abs h = B * C.abs h := by
          dsimp only [B]; rw [Real.add_mul, Real.one_mul]
        rwa [hBeq] at s1
      have s1 := Real.mul_le_mul_of_nonneg_left hFh (C.abs_nonneg h)
      rw [← Real.mul_assoc, Real.mul_comm (C.abs h) B] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left hh3 hB_pos.1
      have hBδ : B * δ3 = ε / 2 := by
        dsimp only [δ3]; rw [Real.div_def]
        have hinv : B * Real.inv (2 * B) = Real.inv 2 := by
          have h1' : (2 : Real) * (B * Real.inv (2 * B)) = 1 := by
            rw [← Real.mul_assoc, Real.mul_inv_cancel (fun h0 => (Real.mul_pos Real.two_pos hB_pos).2 h0.symm)]
          calc B * Real.inv (2 * B) = 1 * _ := (Real.one_mul _).symm
            _ = (Real.inv 2 * 2) * _ := by rw [Real.mul_comm (Real.inv 2), Real.mul_inv_cancel (fun h0 => Real.two_pos.2 h0.symm)]
            _ = Real.inv 2 * 1 := by rw [Real.mul_assoc, h1']
            _ = Real.inv 2 := Real.mul_one _
        rw [Real.mul_comm ε, ← Real.mul_assoc, hinv, Real.mul_comm, Real.div_def]
      rw [hBδ] at s2
      exact Real.le_trans s1 (Real.mul_le_mul_of_nonneg_right s2 (C.abs_nonneg h))
    have hsum := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add ht1 ht2)
    rwa [← Real.add_mul, Real.half_add_half] at hsum
  -- Derivative of rhsFn at 0 is C.ofReal s0 * F_entire.val 0!
  have hd_rhs : HasDerivAtC rhsFn (C.ofReal s0 * F_entire.val 0) 0 := fun ε hε => by
    -- rhsFn h - rhsFn 0 - (C.ofReal s0 * F(0)) * h = C.ofReal s0 * h * (cexp(n*h) * F(h) - F(0))!
    -- Show |cexp(n*h) * F(h) - F(0)| ≤ ε / (|s0| + 1) for small |h|!
    have hs0_pos : (0 : Real) < Real.abs s0 + 1 := Real.lt_of_le_of_lt (Real.abs_nonneg s0) (by
      have := Real.add_lt_add_right Real.zero_lt_one (Real.abs s0); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
    have hεs : (0 : Real) < ε / (Real.abs s0 + 1) := Real.div_pos hε hs0_pos
    have hεs2 : (0 : Real) < ε / (Real.abs s0 + 1) / 2 := Real.div_pos hεs Real.two_pos
    -- Continuity of F at 0 from F_entire.hasDeriv 0 0
    have hf0 := F_entire.hasDeriv 0 0; rw [F_entire.deriv_zero] at hf0
    obtain ⟨δ1, hδ1, hF1⟩ := hf0 1 Real.zero_lt_one
    let BF : Real := C.abs (F_entire.deriv 1 0) + 1
    have hBF_pos : (0 : Real) < BF := Real.lt_of_le_of_lt (C.abs_nonneg _) (by
      have := Real.add_lt_add_right Real.zero_lt_one (C.abs (F_entire.deriv 1 0)); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
    -- Continuity of cexp(n*h) at 0 from cexp_hasDerivAt 0
    obtain ⟨δ2, hδ2, hE1⟩ := cexp_hasDerivAt 0 1 Real.zero_lt_one
    let Nabs : Real := Real.abs (Real.ofInt n) + 1
    have hNabs_pos : (0 : Real) < Nabs := Real.lt_of_le_of_lt (Real.abs_nonneg _) (by
      have := Real.add_lt_add_right Real.zero_lt_one (Real.abs (Real.ofInt n)); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
    let F0abs : Real := C.abs (F_entire.val 0) + 1
    have hF0_pos : (0 : Real) < F0abs := Real.lt_of_le_of_lt (C.abs_nonneg _) (by
      have := Real.add_lt_add_right Real.zero_lt_one (C.abs (F_entire.val 0)); rw [Real.zero_add, Real.add_comm 1] at this; exact this)
    -- Choose δ ≤ min(δ1, δ2 / Nabs, 1 / (2 * Nabs), (ε / (|s0|+1)) / (2 * 2 * BF), (ε / (|s0|+1)) / (2 * 2 * Nabs * F0abs))
    let d1 := δ1
    let d2 := δ2 / Nabs
    let d3 := (1 : Real) / (2 * Nabs)
    let d4 := (ε / (Real.abs s0 + 1) / 2) / (2 * BF)
    let d5 := (ε / (Real.abs s0 + 1) / 2) / (2 * Nabs * F0abs)
    have hd2 : (0 : Real) < d2 := Real.div_pos hδ2 hNabs_pos
    have hd3 : (0 : Real) < d3 := Real.div_pos Real.zero_lt_one (Real.mul_pos Real.two_pos hNabs_pos)
    have hd4 : (0 : Real) < d4 := Real.div_pos hεs2 (Real.mul_pos Real.two_pos hBF_pos)
    have hd5 : (0 : Real) < d5 := Real.div_pos hεs2 (Real.mul_pos (Real.mul_pos Real.two_pos hNabs_pos) hF0_pos)
    open Classical in
    let min2 (a b : Real) : Real := if a ≤ b then a else b
    let δ := min2 (min2 (min2 d1 d2) (min2 d3 d4)) d5
    have hmin_pos : ∀ a b : Real, (0 : Real) < a → (0 : Real) < b → (0 : Real) < min2 a b := fun a b ha hb => by
      dsimp only [min2]; split <;> assumption
    have hmin_l : ∀ a b : Real, min2 a b ≤ a := fun a b => by
      dsimp only [min2]; split
      · exact Real.le_refl _
      · rename_i h; exact (Real.lt_of_not_le h).1
    have hmin_r : ∀ a b : Real, min2 a b ≤ b := fun a b => by
      dsimp only [min2]; split
      · rename_i h; exact h
      · exact Real.le_refl _
    refine ⟨δ, hmin_pos _ _ (hmin_pos _ _ (hmin_pos _ _ hδ1 hd2) (hmin_pos _ _ hd3 hd4)) hd5, fun h hh => ?_⟩
    have hh1 : C.abs h ≤ d1 := Real.le_trans hh (Real.le_trans (hmin_l _ _) (Real.le_trans (hmin_l _ _) (hmin_l _ _)))
    have hh2 : C.abs h ≤ d2 := Real.le_trans hh (Real.le_trans (hmin_l _ _) (Real.le_trans (hmin_l _ _) (hmin_r _ _)))
    have hh3 : C.abs h ≤ d3 := Real.le_trans hh (Real.le_trans (hmin_l _ _) (Real.le_trans (hmin_r _ _) (hmin_l _ _)))
    have hh4 : C.abs h ≤ d4 := Real.le_trans hh (Real.le_trans (hmin_l _ _) (Real.le_trans (hmin_r _ _) (hmin_r _ _)))
    have hh5 : C.abs h ≤ d5 := Real.le_trans hh (hmin_r _ _)
    dsimp only [rhsFn]
    rw [C.zero_add, C.zero_mul, C.mul_zero, C.sub_zero]
    have hdiff : C.ofReal s0 * cexp (C.ofReal (Real.ofInt n) * h) * (h * F_entire.val h) - C.ofReal s0 * F_entire.val 0 * h =
        C.ofReal s0 * h * (cexp (C.ofReal (Real.ofInt n) * h) * (F_entire.val h - F_entire.val 0) +
          (cexp (C.ofReal (Real.ofInt n) * h) - 1) * F_entire.val 0) := by
      have hmul_sub : ∀ a b c : C, a * (b - c) = a * b - a * c := fun a b c => by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add]
        congr 1; apply C.ext
        · change a.re * (-c.re) - a.im * (-c.im) = -(a.re * c.re - a.im * c.im)
          rw [Real.mul_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg]
        · change a.re * (-c.im) + a.im * (-c.re) = -(a.re * c.im + a.im * c.re)
          rw [Real.mul_neg, Real.mul_neg, Real.neg_add]
      have hsub_mul : ∀ a b c : C, (a - b) * c = a * c - b * c := fun a b c => by
        rw [C.mul_comm (a - b), hmul_sub, C.mul_comm c a, C.mul_comm c b]
      have hsimp : cexp (C.ofReal (Real.ofInt n) * h) * (F_entire.val h - F_entire.val 0) +
          (cexp (C.ofReal (Real.ofInt n) * h) - 1) * F_entire.val 0 =
          cexp (C.ofReal (Real.ofInt n) * h) * F_entire.val h - F_entire.val 0 := by
        rw [hmul_sub, hsub_mul, C.one_mul, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
            C.add_assoc (cexp _ * F_entire.val h), ← C.add_assoc (-(cexp _ * F_entire.val 0)),
            C.add_comm (-(cexp _ * F_entire.val 0)), C.add_neg_cancel, C.zero_add]
      rw [hsimp, hmul_sub]
      congr 1
      · rw [C.mul_assoc (C.ofReal s0), C.mul_assoc (C.ofReal s0), ← C.mul_assoc h (cexp _),
            C.mul_comm h (cexp _), C.mul_assoc (cexp _)]
      · rw [C.mul_assoc (C.ofReal s0), C.mul_comm (F_entire.val 0) h, ← C.mul_assoc (C.ofReal s0)]
    rw [hdiff, C.abs_mul, C.abs_mul, C.abs_ofReal]
    -- Bound |cexp(n*h) - 1| ≤ 2 * Nabs * |h| (since |n*h| ≤ Nabs * |h| ≤ δ2)
    have hnh_le : C.abs (C.ofReal (Real.ofInt n) * h) ≤ Nabs * C.abs h := by
      rw [C.abs_mul, C.abs_ofReal]
      have hnle : Real.abs (Real.ofInt n) ≤ Nabs := by
        have := Real.add_le_add_right Real.zero_lt_one.1 (Real.abs (Real.ofInt n)); rw [Real.zero_add, Real.add_comm 1] at this; exact this
      exact Real.mul_le_mul_of_nonneg_right hnle (C.abs_nonneg h)
    have hnh_δ2 : C.abs (C.ofReal (Real.ofInt n) * h) ≤ δ2 := by
      have s1 := Real.mul_le_mul_of_nonneg_left hh2 hNabs_pos.1
      have hcancel : Nabs * d2 = δ2 := by
        dsimp only [d2]; rw [Real.div_def, Real.mul_comm δ2, ← Real.mul_assoc,
          Real.mul_inv_cancel (fun h0 => hNabs_pos.2 h0.symm), Real.one_mul]
      rw [hcancel] at s1; exact Real.le_trans hnh_le s1
    have hcexp_diff : C.abs (cexp (C.ofReal (Real.ofInt n) * h) - 1) ≤ 2 * (Nabs * C.abs h) := by
      have he := hE1 (C.ofReal (Real.ofInt n) * h) hnh_δ2
      rw [C.zero_add, cexp_zero, C.one_mul, Real.one_mul] at he
      have heq : cexp (C.ofReal (Real.ofInt n) * h) - 1 =
          (cexp (C.ofReal (Real.ofInt n) * h) - 1 - C.ofReal (Real.ofInt n) * h) + C.ofReal (Real.ofInt n) * h := by
        rw [C.sub_eq_add_neg (cexp _ - 1), C.add_assoc, C.add_comm (-(C.ofReal (Real.ofInt n) * h)), C.add_neg_cancel, C.add_zero]
      conv => lhs; arg 1; rw [heq]
      have s1 := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add he (Real.le_refl (C.abs (C.ofReal (Real.ofInt n) * h))))
      have h2eq : C.abs (C.ofReal (Real.ofInt n) * h) + C.abs (C.ofReal (Real.ofInt n) * h) = 2 * C.abs (C.ofReal (Real.ofInt n) * h) := by
        rw [← Real.one_add_one, Real.add_mul, Real.one_mul]
      rw [h2eq] at s1
      exact Real.le_trans s1 (Real.mul_le_mul_of_nonneg_left hnh_le Real.two_pos.1)
    have hcexp_le2 : C.abs (cexp (C.ofReal (Real.ofInt n) * h)) ≤ 2 := by
      have hle1 : 2 * (Nabs * C.abs h) ≤ 1 := by
        have s1 := Real.mul_le_mul_of_nonneg_left hh3 (Real.mul_pos Real.two_pos hNabs_pos).1
        have hcancel : 2 * Nabs * d3 = 1 := by
          dsimp only [d3]; rw [Real.div_def, Real.one_mul, Real.mul_inv_cancel (fun h0 => (Real.mul_pos Real.two_pos hNabs_pos).2 h0.symm)]
        rw [hcancel, Real.mul_assoc 2 Nabs] at s1; exact s1
      have heq : cexp (C.ofReal (Real.ofInt n) * h) = (cexp (C.ofReal (Real.ofInt n) * h) - 1) + 1 := by
        rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-(1 : C)), C.add_neg_cancel, C.add_zero]
      conv => lhs; arg 1; rw [heq]
      have h1abs : C.abs (1 : C) = 1 := by change C.abs (C.ofReal 1) = 1; rw [C.abs_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1]
      have s1 := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add (Real.le_trans hcexp_diff hle1) (by rw [h1abs]; exact Real.le_refl 1))
      rwa [Real.one_add_one] at s1
    -- Bound |F(h) - F(0)| ≤ BF * |h|
    have hF_diff : C.abs (F_entire.val h - F_entire.val 0) ≤ BF * C.abs h := by
      have hf := hF1 h hh1; rw [C.zero_add, Real.one_mul] at hf
      have heq : F_entire.val h - F_entire.val 0 = (F_entire.val h - F_entire.val 0 - F_entire.deriv 1 0 * h) + F_entire.deriv 1 0 * h := by
        rw [C.sub_eq_add_neg (F_entire.val h - F_entire.val 0), C.add_assoc, C.add_comm (-(F_entire.deriv 1 0 * h)), C.add_neg_cancel, C.add_zero]
      conv => lhs; arg 1; rw [heq]
      have s1 := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add hf (by rw [C.abs_mul]; exact Real.le_refl (C.abs (F_entire.deriv 1 0) * C.abs h)))
      rw [Real.add_comm (C.abs h)] at s1
      have h1eq : C.abs (F_entire.deriv 1 0) * C.abs h + C.abs h = BF * C.abs h := by
        dsimp only [BF]; rw [Real.add_mul, Real.one_mul]
      rwa [h1eq] at s1
    -- Term 1: |cexp(n*h) * (F(h) - F(0))| ≤ 2 * BF * |h| ≤ ε / (|s0|+1) / 2
    have ht1 : C.abs (cexp (C.ofReal (Real.ofInt n) * h) * (F_entire.val h - F_entire.val 0)) ≤ ε / (Real.abs s0 + 1) / 2 := by
      rw [C.abs_mul]
      have s1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hcexp_le2 (C.abs_nonneg _))
        (Real.mul_le_mul_of_nonneg_left hF_diff Real.two_pos.1)
      rw [← Real.mul_assoc 2 BF] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left hh4 (Real.mul_pos Real.two_pos hBF_pos).1
      have hcancel : 2 * BF * d4 = ε / (Real.abs s0 + 1) / 2 := by
        dsimp only [d4]; rw [Real.div_def (ε / (Real.abs s0 + 1) / 2), Real.mul_comm (ε / (Real.abs s0 + 1) / 2),
          ← Real.mul_assoc, Real.mul_inv_cancel (fun h0 => (Real.mul_pos Real.two_pos hBF_pos).2 h0.symm), Real.one_mul]
      rw [hcancel] at s2; exact Real.le_trans s1 s2
    -- Term 2: |(cexp(n*h) - 1) * F(0)| ≤ 2 * Nabs * |h| * F0abs ≤ ε / (|s0|+1) / 2
    have ht2 : C.abs ((cexp (C.ofReal (Real.ofInt n) * h) - 1) * F_entire.val 0) ≤ ε / (Real.abs s0 + 1) / 2 := by
      rw [C.abs_mul]
      have hF0le : C.abs (F_entire.val 0) ≤ F0abs := by
        have := Real.add_le_add_right Real.zero_lt_one.1 (C.abs (F_entire.val 0)); rw [Real.zero_add, Real.add_comm 1] at this; exact this
      have s1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hcexp_diff (C.abs_nonneg _))
        (Real.mul_le_mul_of_nonneg_left hF0le (Real.mul_nonneg Real.two_pos.1 (Real.mul_nonneg hNabs_pos.1 (C.abs_nonneg h))))
      have hrearr : 2 * (Nabs * C.abs h) * F0abs = (2 * Nabs * F0abs) * C.abs h := by
        rw [← Real.mul_assoc 2 Nabs, Real.mul_assoc (2 * Nabs), Real.mul_comm (C.abs h) F0abs, ← Real.mul_assoc (2 * Nabs)]
      rw [hrearr] at s1
      have s2 := Real.mul_le_mul_of_nonneg_left hh5 (Real.mul_pos (Real.mul_pos Real.two_pos hNabs_pos) hF0_pos).1
      have hcancel : 2 * Nabs * F0abs * d5 = ε / (Real.abs s0 + 1) / 2 := by
        dsimp only [d5]; rw [Real.div_def (ε / (Real.abs s0 + 1) / 2), Real.mul_comm (ε / (Real.abs s0 + 1) / 2),
          ← Real.mul_assoc, Real.mul_inv_cancel (fun h0 => (Real.mul_pos (Real.mul_pos Real.two_pos hNabs_pos) hF0_pos).2 h0.symm), Real.one_mul]
      rw [hcancel] at s2; exact Real.le_trans s1 s2
    have hbracket := Real.le_trans (C.abs_add_le _ _) (Real.add_le_add ht1 ht2)
    rw [Real.half_add_half] at hbracket
    have hfinal := Real.mul_le_mul_of_nonneg_left hbracket (Real.mul_nonneg (Real.abs_nonneg s0) (C.abs_nonneg h))
    have hs0_le : Real.abs s0 ≤ Real.abs s0 + 1 := by
      have := Real.add_le_add_right Real.zero_lt_one.1 (Real.abs s0); rw [Real.zero_add, Real.add_comm 1] at this; exact this
    have hfinal2 : Real.abs s0 * C.abs h * (ε / (Real.abs s0 + 1)) ≤ ε * C.abs h := by
      rw [Real.mul_assoc, Real.mul_comm (C.abs h), ← Real.mul_assoc]
      have h1 := Real.mul_le_mul_of_nonneg_right hs0_le hεs.1
      have hcancel : (Real.abs s0 + 1) * (ε / (Real.abs s0 + 1)) = ε := by
        rw [Real.div_def, Real.mul_comm ε, ← Real.mul_assoc, Real.mul_inv_cancel (fun h0 => hs0_pos.2 h0.symm), Real.one_mul]
      rw [hcancel] at h1
      exact Real.mul_le_mul_of_nonneg_right h1 (C.abs_nonneg h)
    exact Real.le_trans hfinal hfinal2
  rw [hfn_eq] at hd_lhs
  have hderiv_eq : w0 * F_entire.deriv 1 w0 = C.ofReal s0 * F_entire.val 0 := HasDerivAtC.unique hd_lhs hd_rhs
  intro h0
  rw [h0, C.mul_zero] at hderiv_eq
  have hs0_ne : C.ofReal s0 ≠ 0 := fun h => hs0 (congrArg C.re h)
  have hmul := congrArg (C.inv (C.ofReal s0) * ·) hderiv_eq.symm
  rw [← C.mul_assoc, C.mul_comm (C.inv _) (C.ofReal s0), C.mul_inv_cancel hs0_ne, C.one_mul, C.mul_zero] at hmul
  exact F_zero_ne_zero hmul

/-! ### Exceptional Set G_5(F), Boundedness of C \ G_5(F), |F'/F| ≤ P, and Zero-Count ≤ 4 -/

theorem Real.ofInt_sub (a b : Int) : Real.ofInt (a - b) = Real.ofInt a - Real.ofInt b := by
  rw [Int.sub_eq_add_neg, Real.ofInt_add, Real.ofInt_neg, ← Real.sub_eq_add_neg]

theorem Real.mul_sub (a b c : Real) : a * (b - c) = a * b - a * c := by
  rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.mul_add, Real.mul_neg]

theorem Real.le_of_not_lt {a b : Real} (h : ¬ b < a) : a ≤ b :=
  match Real.le_total a b with
  | Or.inl hab => hab
  | Or.inr hba => Classical.byContradiction fun hne => h ⟨hba, fun heq => hne (heq ▸ Real.le_refl a)⟩

theorem Real.abs_ofInt_ge_one {k : Int} (hk : k ≠ 0) : (1 : Real) ≤ Real.abs (Real.ofInt k) := by
  cases k with
  | ofNat m =>
    cases m with
    | zero => exact False.elim (hk rfl)
    | succ j =>
      change (1 : Real) ≤ Real.abs (Real.ofNat (j + 1))
      rw [Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le (j + 1)))]
      exact Real.ofNat_le_ofNat (Nat.succ_pos j)
  | negSucc m =>
    rw [Real.ofInt_negSucc, Real.abs_neg, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _))]
    exact Real.ofNat_le_ofNat (Nat.succ_pos m)

def InExceptionalSet (F : Entire) (r : Real) (z : C) : Prop :=
  ∃ w : C, F.val w = 0 ∧ C.abs (z - w) ≤ r

theorem zero_not_in_G5 : ¬ InExceptionalSet F_entire 5 0 := by
  rintro ⟨w, hw, hdist⟩
  obtain ⟨⟨n, k, rfl⟩, hne0⟩ := (F_eq_zero_iff w).mp hw
  have hsub0 : (0 : C) - ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ = -⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ := by
    rw [C.sub_eq_add_neg, C.zero_add]
  rw [hsub0, C.abs_neg] at hdist
  have h6nn : (0 : Real) ≤ 6 := Real.ofNat_le_ofNat (show 0 ≤ 6 by omega)
  have hge6 : (6 : Real) ≤ C.abs ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ := by
    have hns_ge : (6 : Real) * 6 ≤ C.normSq ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ := by
      unfold C.normSq
      by_cases hn0 : n = 0
      · subst hn0
        have hk0 : k ≠ 0 := fun hk => hne0 (by
          subst hk; apply C.ext
          · change 6 * (0 : Real) = 0; rw [Real.mul_zero]
          · change 2 * rpi * (0 : Real) = 0; rw [Real.mul_zero])
        have hk1 : (1 : Real) ≤ Real.abs (Real.ofInt k) := Real.abs_ofInt_ge_one hk0
        have h2pi_ge6 : (6 : Real) ≤ 2 * rpi := by
          have h6 : (6 : Real) = 2 * 3 := Real.ofNat_mul 2 3
          rw [h6]; exact Real.mul_le_mul_of_nonneg_left rpi_gt_three.1 Real.two_pos.1
        have h2pi_k : (6 : Real) ≤ Real.abs (2 * rpi * Real.ofInt k) := by
          rw [Real.abs_mul, Real.abs_of_nonneg (Real.le_trans h6nn h2pi_ge6)]
          have h1 := Real.mul_le_mul_of_nonneg_left hk1 (Real.le_trans h6nn h2pi_ge6)
          rw [Real.mul_one] at h1; exact Real.le_trans h2pi_ge6 h1
        have hsq_k : (6 : Real) * 6 ≤ (2 * rpi * Real.ofInt k) * (2 * rpi * Real.ofInt k) := by
          have habs : (2 * rpi * Real.ofInt k) * (2 * rpi * Real.ofInt k) =
              Real.abs (2 * rpi * Real.ofInt k) * Real.abs (2 * rpi * Real.ofInt k) := by
            rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg _)]
          rw [habs]
          exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h2pi_k h6nn)
            (Real.mul_le_mul_of_nonneg_left h2pi_k (Real.abs_nonneg _))
        have hadd := Real.add_le_add (Real.sq_nonneg (6 * Real.ofInt 0)) hsq_k
        rwa [Real.zero_add] at hadd
      · have hn1 : (1 : Real) ≤ Real.abs (Real.ofInt n) := Real.abs_ofInt_ge_one hn0
        have h6n : (6 : Real) ≤ Real.abs (6 * Real.ofInt n) := by
          rw [Real.abs_mul, Real.abs_of_nonneg h6nn]
          have h1 := Real.mul_le_mul_of_nonneg_left hn1 h6nn
          rwa [Real.mul_one] at h1
        have hsq_n : (6 : Real) * 6 ≤ (6 * Real.ofInt n) * (6 * Real.ofInt n) := by
          have habs : (6 * Real.ofInt n) * (6 * Real.ofInt n) = Real.abs (6 * Real.ofInt n) * Real.abs (6 * Real.ofInt n) := by
            rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg _)]
          rw [habs]
          exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h6n h6nn)
            (Real.mul_le_mul_of_nonneg_left h6n (Real.abs_nonneg _))
        have hadd := Real.add_le_add hsq_n (Real.sq_nonneg (2 * rpi * Real.ofInt k))
        rwa [Real.add_zero] at hadd
    have hsqrt := Real.sqrt_le_sqrt (Real.sq_nonneg (6 : Real)) hns_ge
    rwa [Real.sqrt_sq_self h6nn] at hsqrt
  exact Real.not_le_of_lt (Real.ofNat_lt_ofNat (show 5 < 6 by omega)) (Real.le_trans hge6 hdist)

theorem not_in_G5_abs_le_10 {z : C} (hz : ¬ InExceptionalSet F_entire 5 z) : C.abs z ≤ 10 := by
  exact Classical.byContradiction fun hnot => by
    have hgt10 : (10 : Real) < C.abs z := Real.lt_of_not_le hnot
    have h6pos : (0 : Real) < 6 := Real.ofNat_lt_ofNat (show 0 < 6 by omega)
    have h2pipos : (0 : Real) < 2 * rpi := Real.mul_pos Real.two_pos (Real.lt_trans (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) rpi_gt_three)
    obtain ⟨n, hn⟩ := Real.exists_int_nearest z.re h6pos
    obtain ⟨k, hk⟩ := Real.exists_int_nearest z.im h2pipos
    have h62 : (6 : Real) / 2 = 3 := by
      have h6 : (6 : Real) = 3 * 2 := Real.ofNat_mul 3 2
      rw [h6, Real.div_def, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
    have h2pi2 : 2 * rpi / 2 = rpi := by
      rw [Real.div_def, Real.mul_comm 2 rpi, Real.mul_assoc, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.mul_one]
    rw [h62] at hn; rw [h2pi2] at hk
    let w : C := ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩
    have hdist5 : C.abs (z - w) ≤ 5 := by
      have hns : C.normSq (z - w) ≤ 5 * 5 := by
        unfold C.normSq; rw [C.re_sub, C.im_sub]
        have hsq1 : (z.re - 6 * Real.ofInt n) * (z.re - 6 * Real.ofInt n) ≤ 3 * 3 := by
          have habs : (z.re - 6 * Real.ofInt n) * (z.re - 6 * Real.ofInt n) =
              Real.abs (z.re - 6 * Real.ofInt n) * Real.abs (z.re - 6 * Real.ofInt n) := by
            rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg _)]
          rw [habs]
          exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hn (Real.abs_nonneg _))
            (Real.mul_le_mul_of_nonneg_left hn (Real.ofNat_le_ofNat (show 0 ≤ 3 by omega)))
        have hk4 : Real.abs (z.im - 2 * rpi * Real.ofInt k) ≤ 4 := Real.le_trans hk rpi_lt_four.1
        have hsq2 : (z.im - 2 * rpi * Real.ofInt k) * (z.im - 2 * rpi * Real.ofInt k) ≤ 4 * 4 := by
          have habs : (z.im - 2 * rpi * Real.ofInt k) * (z.im - 2 * rpi * Real.ofInt k) =
              Real.abs (z.im - 2 * rpi * Real.ofInt k) * Real.abs (z.im - 2 * rpi * Real.ofInt k) := by
            rw [← Real.abs_mul, Real.abs_of_nonneg (Real.sq_nonneg _)]
          rw [habs]
          exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hk4 (Real.abs_nonneg _))
            (Real.mul_le_mul_of_nonneg_left hk4 (Real.ofNat_le_ofNat (show 0 ≤ 4 by omega)))
        have h345 : (3 : Real) * 3 + 4 * 4 = 5 * 5 := by
          change Real.ofNat 3 * Real.ofNat 3 + Real.ofNat 4 * Real.ofNat 4 = Real.ofNat 5 * Real.ofNat 5
          rw [← Real.ofNat_mul, ← Real.ofNat_mul, ← Real.ofNat_mul, ← Real.ofNat_add]
        rw [← h345]; exact Real.add_le_add hsq1 hsq2
      have h5nn : (0 : Real) ≤ 5 := Real.ofNat_le_ofNat (show 0 ≤ 5 by omega)
      have hsqrt := Real.sqrt_le_sqrt (C.normSq_nonneg (z - w)) hns
      rwa [Real.sqrt_sq_self h5nn] at hsqrt
    have hw_ne0 : w ≠ 0 := fun hw0 => by
      rw [hw0, C.sub_zero] at hdist5
      exact Real.not_le_of_lt (Real.lt_trans (Real.ofNat_lt_ofNat (show 5 < 10 by omega)) hgt10) hdist5
    have hFw0 : F_entire.val w = 0 := (F_eq_zero_iff w).mpr ⟨⟨n, k, rfl⟩, hw_ne0⟩
    exact hz ⟨w, hFw0, hdist5⟩

theorem one_sub_cexp_small_lower_bound {z : C} (hz : C.abs z ≤ 1) :
    ((1 : Real) / 4) * C.abs z ≤ C.abs (1 - cexp z) := by
  -- 1 - cexp z = -(z * (1 + sum_{k=1}^∞ z^k / (k+1)!)), and |sum_{k=1}^∞ z^k / (k+1)!| ≤ 3/4!
  -- Actually even simpler: cexp z - 1 = z + sum_{k=0}^∞ z^{k+2} / (k+2)!
  -- And |(k+2)!| ≥ 2 * 3^k for all k ≥ 0! Check: k=0: 2 ≥ 2; k→k+1: (k+3) ≥ 3!
  -- Wait: sum_{k=0}^∞ (1/2) * (1/3)^k = 3/4, or even simpler: (k+2)! ≥ 2 * 2^k? No, sum (1/2)*(1/2)^k = 1.
  -- Check (k+2)! ≥ 2 * 3^k: k=0: 2 ≥ 2; k=1: 6 ≥ 6; k=2: 24 ≥ 18!
  -- Wait: sum_{k=0}^∞ 3^{-k} = 3/2, so sum_{k=0}^∞ (1/2) * 3^{-k} = 3/4!
  have hfact_ge : ∀ k : Nat, 2 * 3 ^ k ≤ factNat (k + 2) := fun k => by
    induction k with
    | zero => decide
    | succ j ih =>
      have hf : factNat (j + 1 + 2) = (j + 3) * factNat (j + 2) := rfl
      have h3 : 2 * 3 ^ (j + 1) = 3 * (2 * 3 ^ j) := by rw [Nat.pow_succ]; grind
      rw [hf, h3]
      exact Nat.mul_le_mul (by omega) ih
  have hsum_tail : HasSumC (fun k => cexpCoeff (k + 2) * z ^ (k + 2)) (cexp z - 1 - z) := fun ε hε => by
    obtain ⟨N0, hN0⟩ := cexp_hasSum z ε hε
    refine ⟨N0, fun N hN => ?_⟩
    have hshift : ∀ n : Nat, sumC (fun k => cexpCoeff k * z ^ k) (n + 2) =
        1 + z + sumC (fun k => cexpCoeff (k + 2) * z ^ (k + 2)) n := fun n => by
      induction n with
      | zero =>
        change 0 + cexpCoeff 0 * 1 + cexpCoeff 1 * (1 * z) = 1 + z + 0
        have hinv1 : Real.inv 1 = 1 := by
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
        have hc0 : cexpCoeff 0 = 1 := by unfold cexpCoeff; change C.ofReal (Real.inv 1) = 1; rw [hinv1]; rfl
        have hc1 : cexpCoeff 1 = 1 := by unfold cexpCoeff; change C.ofReal (Real.inv 1) = 1; rw [hinv1]; rfl
        rw [hc0, hc1, C.zero_add, C.one_mul, C.one_mul, C.one_mul, C.add_zero]
      | succ j ih =>
        change sumC (fun k => cexpCoeff k * z ^ k) (j + 2) + cexpCoeff (j + 2) * z ^ (j + 2) =
            1 + z + (sumC (fun k => cexpCoeff (k + 2) * z ^ (k + 2)) j + cexpCoeff (j + 2) * z ^ (j + 2))
        rw [ih, C.add_assoc]
    have hdiff : sumC (fun k => cexpCoeff (k + 2) * z ^ (k + 2)) N - (cexp z - 1 - z) =
        sumC (fun k => cexpCoeff k * z ^ k) (N + 2) - cexp z := by
      rw [hshift N, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg]
      have hneg : -(cexp z + -(1 : C) + -z) = -cexp z + (1 + z) := by
        have h1 : -(cexp z + -(1 : C) + -z) = -(cexp z + -(1 : C)) + -(-z) := C.ext (Real.neg_add _ _) (Real.neg_add _ _)
        have h2 : -(cexp z + -(1 : C)) = -cexp z + -(-(1 : C)) := C.ext (Real.neg_add _ _) (Real.neg_add _ _)
        rw [h1, h2, C.neg_neg, C.neg_neg, C.add_assoc]
      rw [hneg, C.add_comm (1 + z) (sumC _ N), C.add_assoc, C.add_comm (1 + z) (-cexp z), ← C.add_assoc]
    rw [hdiff]; exact hN0 (N + 2) (by omega)
  -- Bound |cexp z - 1 - z| ≤ (3/4) * |z|
  have hsum3_le : ∀ N : Nat, sumR (fun k => Real.inv ((3 : Real) ^ k)) N ≤ (3 : Real) / 2 := fun N => by
    have hclosed : ∀ n : Nat, sumR (fun k => Real.inv ((3 : Real) ^ k)) n + Real.inv ((3 : Real) ^ n) * ((3 : Real) / 2) = (3 : Real) / 2 := fun n => by
      induction n with
      | zero =>
        change 0 + Real.inv 1 * ((3 : Real) / 2) = (3 : Real) / 2
        have hinv1 : Real.inv 1 = 1 := by
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
        rw [hinv1, Real.one_mul, Real.zero_add]
      | succ j ih =>
        change sumR (fun k => Real.inv ((3 : Real) ^ k)) j + Real.inv ((3 : Real) ^ j) +
            Real.inv ((3 : Real) ^ (j + 1)) * ((3 : Real) / 2) = (3 : Real) / 2
        have h3pos : (0 : Real) < 3 := Real.ofNat_lt_ofNat (show 0 < 3 by omega)
        have hpj := Real.pow_pos h3pos j
        have hpj1 := Real.pow_pos h3pos (j + 1)
        have hstep : Real.inv ((3 : Real) ^ (j + 1)) * 3 = Real.inv ((3 : Real) ^ j) := by
          have h1 : (3 : Real) ^ j * (Real.inv ((3 : Real) ^ (j + 1)) * 3) = 1 := by
            rw [Real.mul_comm (Real.inv _) 3, ← Real.mul_assoc]
            exact Real.mul_inv_cancel (fun h => hpj1.2 h.symm)
          calc Real.inv ((3 : Real) ^ (j + 1)) * 3 = 1 * _ := (Real.one_mul _).symm
            _ = (Real.inv ((3 : Real) ^ j) * (3 : Real) ^ j) * _ := by
                rw [Real.mul_comm (Real.inv ((3 : Real) ^ j)), Real.mul_inv_cancel (fun h => hpj.2 h.symm)]
            _ = Real.inv ((3 : Real) ^ j) * 1 := by rw [Real.mul_assoc, h1]
            _ = Real.inv ((3 : Real) ^ j) := Real.mul_one _
        have h2 : Real.inv ((3 : Real) ^ j) + Real.inv ((3 : Real) ^ (j + 1)) * ((3 : Real) / 2) =
            Real.inv ((3 : Real) ^ j) * ((3 : Real) / 2) := by
          rw [Real.div_def 3 2, ← Real.mul_assoc (Real.inv ((3 : Real) ^ (j + 1))), hstep]
          have h12 : (1 : Real) + Real.inv 2 = 3 * Real.inv 2 := by
            have h3 : (3 : Real) = 2 + 1 := Real.ofNat_add 2 1
            rw [h3, Real.add_mul, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm), Real.one_mul]
          calc Real.inv ((3 : Real) ^ j) + Real.inv ((3 : Real) ^ j) * Real.inv 2
              = Real.inv ((3 : Real) ^ j) * 1 + Real.inv ((3 : Real) ^ j) * Real.inv 2 := by rw [Real.mul_one]
            _ = Real.inv ((3 : Real) ^ j) * (1 + Real.inv 2) := (Real.mul_add _ _ _).symm
            _ = Real.inv ((3 : Real) ^ j) * (3 * Real.inv 2) := by rw [h12]
        rw [Real.add_assoc, h2]; exact ih
    have h3pos : (0 : Real) < 3 := Real.ofNat_lt_ofNat (show 0 < 3 by omega)
    have hnn : (0 : Real) ≤ Real.inv ((3 : Real) ^ N) * ((3 : Real) / 2) :=
      Real.mul_nonneg (Real.inv_pos (Real.pow_pos h3pos N)).1 (Real.div_pos h3pos Real.two_pos).1
    have h := Real.add_le_add_right hnn (sumR (fun k => Real.inv ((3 : Real) ^ k)) N)
    rwa [Real.zero_add, Real.add_comm _ (sumR _ N), hclosed N] at h
  obtain ⟨S, hS, hS_le⟩ := @exists_hasSumC_of_bounded (fun k => cexpCoeff (k + 2) * z ^ (k + 2)) (((3 : Real) / 4) * C.abs z) (fun N => by
    have hterm : ∀ k : Nat, C.abs (cexpCoeff (k + 2) * z ^ (k + 2)) ≤ (((1 : Real) / 2) * C.abs z) * Real.inv ((3 : Real) ^ k) := fun k => by
      unfold cexpCoeff
      rw [C.abs_mul, C.abs_ofReal, Real.abs_of_nonneg (Real.inv_pos (factReal_pos (k + 2))).1, C.abs_pow]
      have hzpow : (C.abs z) ^ (k + 2) ≤ C.abs z := by
        have h1 : (C.abs z) ^ (k + 1) ≤ 1 := by rw [← Real.one_pow (k + 1)]; exact Real.pow_le_pow_left (C.abs_nonneg z) hz (k + 1)
        change (C.abs z) ^ (k + 1) * C.abs z ≤ C.abs z
        have hm := Real.mul_le_mul_of_nonneg_right h1 (C.abs_nonneg z); rwa [Real.one_mul] at hm
      have h3pos : (0 : Real) < 3 := Real.ofNat_lt_ofNat (show 0 < 3 by omega)
      have hinv_le : Real.inv (factReal (k + 2)) ≤ ((1 : Real) / 2) * Real.inv ((3 : Real) ^ k) := by
        have hnat : 2 * (3 : Real) ^ k ≤ factReal (k + 2) := by
          have hr := Real.ofNat_le_ofNat (hfact_ge k)
          rw [Real.ofNat_mul, Real.ofNat_pow] at hr; exact hr
        have hp := Real.mul_pos Real.two_pos (Real.pow_pos h3pos k)
        have hf := factReal_pos (k + 2)
        have h1 := Real.mul_le_mul_of_nonneg_right hnat (Real.mul_nonneg (Real.inv_pos hp).1 (Real.inv_pos hf).1)
        rw [← Real.mul_assoc (2 * (3 : Real) ^ k), Real.mul_inv_cancel (fun h => hp.2 h.symm), Real.one_mul,
            Real.mul_comm (Real.inv (2 * (3 : Real) ^ k)), ← Real.mul_assoc (factReal (k + 2)),
            Real.mul_inv_cancel (fun h => hf.2 h.symm), Real.one_mul] at h1
        have hinv_split : Real.inv (2 * (3 : Real) ^ k) = ((1 : Real) / 2) * Real.inv ((3 : Real) ^ k) := by
          rw [Real.div_def, Real.one_mul]
          have h23 : (2 * (3 : Real) ^ k) * (Real.inv 2 * Real.inv ((3 : Real) ^ k)) = 1 := by
            rw [Real.mul_assoc 2, ← Real.mul_assoc ((3 : Real) ^ k), Real.mul_comm ((3 : Real) ^ k) (Real.inv 2),
                Real.mul_assoc (Real.inv 2), Real.mul_inv_cancel (fun h => (Real.pow_pos h3pos k).2 h.symm),
                Real.mul_one, Real.mul_inv_cancel (fun h => Real.two_pos.2 h.symm)]
          calc Real.inv (2 * (3 : Real) ^ k) = Real.inv (2 * (3 : Real) ^ k) * 1 := (Real.mul_one _).symm
            _ = Real.inv (2 * (3 : Real) ^ k) * ((2 * (3 : Real) ^ k) * (Real.inv 2 * Real.inv ((3 : Real) ^ k))) := by rw [h23]
            _ = (Real.inv (2 * (3 : Real) ^ k) * (2 * (3 : Real) ^ k)) * (Real.inv 2 * Real.inv ((3 : Real) ^ k)) := (Real.mul_assoc _ _ _).symm
            _ = 1 * (Real.inv 2 * Real.inv ((3 : Real) ^ k)) := by
                rw [Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h => hp.2 h.symm)]
            _ = Real.inv 2 * Real.inv ((3 : Real) ^ k) := Real.one_mul _
        rwa [hinv_split] at h1
      have s1 := Real.le_trans (Real.mul_le_mul_of_nonneg_left hzpow (Real.inv_pos (factReal_pos (k + 2))).1)
        (Real.mul_le_mul_of_nonneg_right hinv_le (C.abs_nonneg z))
      rwa [Real.mul_assoc ((1 : Real) / 2), Real.mul_comm (Real.inv ((3 : Real) ^ k)), ← Real.mul_assoc ((1 : Real) / 2)] at s1
    have hs := sumR_le_sumR hterm N
    rw [sumR_mul_left] at hs
    have h2 := Real.mul_le_mul_of_nonneg_left (hsum3_le N) (Real.mul_nonneg (Real.div_pos Real.zero_lt_one Real.two_pos).1 (C.abs_nonneg z))
    have h34 : ((1 : Real) / 2) * C.abs z * ((3 : Real) / 2) = ((3 : Real) / 4) * C.abs z := by
      rw [Real.mul_assoc ((1 : Real) / 2), Real.mul_comm (C.abs z) ((3 : Real) / 2), ← Real.mul_assoc ((1 : Real) / 2)]
      congr 1
      have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
      have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
      change (Real.ofQ 1 / Real.ofQ 2) * (Real.ofQ 3 / Real.ofQ 2) = Real.ofQ 3 / Real.ofQ 4
      rw [← Real.ofQ_div_eq hq2, ← Real.ofQ_div_eq hq2, ← Real.ofQ_div_eq hq4, ← Real.ofQ_mul]
      exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv; simp))
    rw [h34] at h2; exact Real.le_trans hs h2)
  have hSeq := TendstoC.unique hS hsum_tail
  rw [hSeq] at hS_le
  -- |z| ≤ |cexp z - 1| + |cexp z - 1 - z| ≤ |1 - cexp z| + (3/4)*|z|
  have htri : C.abs z ≤ C.abs (1 - cexp z) + C.abs (cexp z - 1 - z) := by
    have heq : z = (cexp z - 1) - (cexp z - 1 - z) := by
      rw [C.sub_eq_add_neg (cexp z - 1), C.sub_eq_add_neg (cexp z - 1)]
      have hneg : -(cexp z - 1 + -z) = -(cexp z - 1) + z :=
        C.ext (by change -((cexp z - 1).re + -z.re) = -(cexp z - 1).re + z.re; rw [Real.neg_add, Real.neg_neg])
              (by change -((cexp z - 1).im + -z.im) = -(cexp z - 1).im + z.im; rw [Real.neg_add, Real.neg_neg])
      rw [hneg, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    conv => lhs; arg 1; rw [heq]
    rw [C.sub_eq_add_neg]
    have h1 := C.abs_add_le (cexp z - 1) (-(cexp z - 1 - z))
    rwa [C.abs_neg, C.abs_sub_comm (cexp z) 1] at h1
  have h1 := Real.le_trans htri (Real.add_le_add (Real.le_refl _) hS_le)
  have h2 := Real.add_le_add_right h1 (-(((3 : Real) / 4) * C.abs z))
  rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
  have h14 : C.abs z + -(((3 : Real) / 4) * C.abs z) = ((1 : Real) / 4) * C.abs z := by
    have h1eq : (1 : Real) + -((3 : Real) / 4) = (1 : Real) / 4 := by
      have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
      change Real.ofQ 1 + -(Real.ofQ 3 / Real.ofQ 4) = Real.ofQ 1 / Real.ofQ 4
      rw [← Real.ofQ_div_eq hq4, ← Real.ofQ_div_eq hq4, ← Real.ofQ_neg, ← Real.ofQ_add]
      exact congrArg Real.ofQ (Quotient.sound (by change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg QRaw.mul QRaw.inv; simp))
    calc C.abs z + -(((3 : Real) / 4) * C.abs z)
        = 1 * C.abs z + (-((3 : Real) / 4)) * C.abs z := by rw [Real.one_mul, Real.neg_mul]
      _ = (1 + -((3 : Real) / 4)) * C.abs z := (Real.add_mul _ _ _).symm
      _ = ((1 : Real) / 4) * C.abs z := by rw [h1eq]
  rwa [h14] at h2

theorem F_abs_lower_bound_on_C_minus_G5 :
    ∃ c0 : Real, (0 : Real) < c0 ∧ ∀ z : C, ¬ InExceptionalSet F_entire 5 z → c0 ≤ C.abs (F_entire.val z) := by
  have h5pos : (0 : Real) < 5 := Real.ofNat_lt_ofNat (show 0 < 5 by omega)
  have h4pos : (0 : Real) < 4 := Real.ofNat_lt_ofNat (show 0 < 4 by omega)
  have h10pos : (0 : Real) < 10 := Real.ofNat_lt_ofNat (show 0 < 10 by omega)
  let c0 : Real := ((1 : Real) / 4) * ((1 : Real) / 5) ^ 6 * Real.inv 10
  have hc0_pos : (0 : Real) < c0 :=
    Real.mul_pos (Real.mul_pos (Real.div_pos Real.zero_lt_one h4pos)
      (Real.pow_pos (Real.div_pos Real.zero_lt_one h5pos) 6)) (Real.inv_pos h10pos)
  refine ⟨c0, hc0_pos, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    have hle : c0 ≤ (1 : Real) / 2 := by
      have h15 : (1 : Real) / 5 ≤ 1 := by
        have hq5 : (5 : Q) ≠ 0 := Q.ofNat_ne_zero 5 (by omega)
        change Real.ofQ 1 / Real.ofQ 5 ≤ Real.ofQ 1
        rw [← Real.ofQ_div_eq hq5]; apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      have h15_6 : ((1 : Real) / 5) ^ 6 ≤ 1 := by
        conv => rhs; rw [← Real.one_pow 6]
        exact Real.pow_le_pow_left (Real.div_pos Real.zero_lt_one h5pos).1 h15 6
      have h110 : Real.inv 10 ≤ 1 := by
        have h1_10 : (1 : Real) ≤ 10 := Real.ofNat_le_ofNat (show 1 ≤ 10 by omega)
        have hm := Real.mul_le_mul_of_nonneg_right h1_10 (Real.inv_pos h10pos).1
        rwa [Real.one_mul, Real.mul_inv_cancel (fun h => h10pos.2 h.symm)] at hm
      have h14_12 : (1 : Real) / 4 ≤ (1 : Real) / 2 := by
        have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
        have hq2 : (2 : Q) ≠ 0 := Q.ofNat_ne_zero 2 (by omega)
        change Real.ofQ 1 / Real.ofQ 4 ≤ Real.ofQ 1 / Real.ofQ 2
        rw [← Real.ofQ_div_eq hq4, ← Real.ofQ_div_eq hq2]; apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
      dsimp only [c0]
      have s1 := Real.mul_le_mul_of_nonneg_left h15_6 (Real.div_pos Real.zero_lt_one h4pos).1
      rw [Real.mul_one] at s1
      have s2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right s1 (Real.inv_pos h10pos).1)
        (Real.mul_le_mul_of_nonneg_left h110 (Real.div_pos Real.zero_lt_one h4pos).1)
      rw [Real.mul_one] at s2; exact Real.le_trans s2 h14_12
    exact Real.le_trans hle F_zero_abs_ge
  · have hz_le10 : C.abs z ≤ 10 := not_in_G5_abs_le_10 hz
    -- Since |z.re| ≤ |z| ≤ 10, |z.re| + 3 ≤ 13 ≤ 18 = 6 * 3!
    have hM3 : Real.abs z.re + 3 ≤ Real.ofNat (6 * 3) := by
      have hre10 : Real.abs z.re ≤ 10 := Real.le_trans (C.abs_re_le z) hz_le10
      have h13 : (10 : Real) + 3 ≤ Real.ofNat (6 * 3) := by
        change Real.ofNat 10 + Real.ofNat 3 ≤ Real.ofNat (6 * 3)
        rw [← Real.ofNat_add]; exact Real.ofNat_le_ofNat (by omega)
      exact Real.le_trans (Real.add_le_add_right hre10 3) h13
    have hPhi_ge := Phi_abs_ge_quarter_P_N hM3
    -- Lower bound each of the 5 non-origin factors of P_N 3 z by 1/5 using one_sub_cexp_lower_bound!
    have hfac_pos : ∀ m : Nat, 1 ≤ m → (1 : Real) / 5 ≤ C.abs (1 - C.ofReal (rBase ^ m) * cexp z) := fun m hm => by
      rw [rBase_pow, ← cexp_ofReal, ← cexp_add]
      apply one_sub_cexp_lower_bound; intro k
      -- Distance from (z - 6m) to (0, 2πk) equals distance from z to (6m, 2πk) ∈ Z(F), which is > 5 ≥ 1!
      let w : C := ⟨6 * Real.ofInt (Int.ofNat m), 2 * rpi * Real.ofInt k⟩
      have hw_ne0 : w ≠ 0 := fun h0 => by
        have hre := congrArg C.re h0
        change 6 * Real.ofNat m = 0 at hre
        have hpos : (0 : Real) < 6 * Real.ofNat m := Real.mul_pos (Real.ofNat_lt_ofNat (show 0 < 6 by omega)) (Real.ofNat_lt_ofNat (show 0 < m by omega))
        exact hpos.2 hre.symm
      have hFw : F_entire.val w = 0 := (F_eq_zero_iff w).mpr ⟨⟨Int.ofNat m, k, rfl⟩, hw_ne0⟩
      have hgt5 : (5 : Real) < C.abs (z - w) := Real.lt_of_not_le fun hle => hz ⟨w, hFw, hle⟩
      have heq : C.ofReal (-(Real.ofNat (6 * m))) + z - ⟨0, 2 * rpi * Real.ofInt k⟩ = z - w := by
        apply C.ext
        · change -(Real.ofNat (6 * m)) + z.re - 0 = z.re - 6 * Real.ofNat m
          rw [Real.sub_zero, Real.ofNat_mul 6 m, Real.add_comm, ← Real.sub_eq_add_neg]; rfl
        · change 0 + z.im - 2 * rpi * Real.ofInt k = z.im - 2 * rpi * Real.ofInt k
          rw [Real.zero_add]
      rw [heq]; exact Real.le_trans (Real.ofNat_le_ofNat (show 1 ≤ 5 by omega)) hgt5.1
    have hfac_neg : ∀ m : Nat, 1 ≤ m → (1 : Real) / 5 ≤ C.abs (1 - C.ofReal (rBase ^ m) * cexp (-z)) := fun m hm => by
      rw [rBase_pow, ← cexp_ofReal, ← cexp_add]
      apply one_sub_cexp_lower_bound; intro k
      -- Distance from (-z - 6m) to (0, 2πk) equals distance from z to (-6m, -2πk) ∈ Z(F), which is > 5 ≥ 1!
      let w : C := ⟨6 * Real.ofInt (Int.negSucc (m - 1)), 2 * rpi * Real.ofInt (-k)⟩
      have hw_ne0 : w ≠ 0 := fun h0 => by
        have hre := congrArg C.re h0
        change 6 * Real.ofInt (Int.negSucc (m - 1)) = 0 at hre
        rw [Real.ofInt_negSucc, Real.mul_neg] at hre
        have hpos : (0 : Real) < 6 * Real.ofNat (m - 1 + 1) :=
          Real.mul_pos (Real.ofNat_lt_ofNat (show 0 < 6 by omega)) (Real.ofNat_lt_ofNat (show 0 < m - 1 + 1 by omega))
        have hneg0 : 6 * Real.ofNat (m - 1 + 1) = 0 := by
          have := congrArg (fun x => -x) hre; rwa [Real.neg_neg, Real.neg_zero] at this
        exact hpos.2 hneg0.symm
      have hFw : F_entire.val w = 0 := (F_eq_zero_iff w).mpr ⟨⟨Int.negSucc (m - 1), -k, rfl⟩, hw_ne0⟩
      have hgt5 : (5 : Real) < C.abs (z - w) := Real.lt_of_not_le fun hle => hz ⟨w, hFw, hle⟩
      have heq : C.ofReal (-(Real.ofNat (6 * m))) + -z - ⟨0, 2 * rpi * Real.ofInt k⟩ = -(z - w) := by
        have hm1 : m - 1 + 1 = m := by omega
        apply C.ext
        · change -(Real.ofNat (6 * m)) + -z.re - 0 = -(z.re - 6 * Real.ofInt (Int.negSucc (m - 1)))
          rw [Real.sub_zero, Real.ofInt_negSucc, hm1, Real.mul_neg, Real.sub_eq_add_neg, Real.neg_neg,
              Real.neg_add, Real.add_comm (-z.re), Real.ofNat_mul 6 m]; rfl
        · change 0 + -z.im - 2 * rpi * Real.ofInt k = -(z.im - 2 * rpi * Real.ofInt (-k))
          rw [Real.zero_add, Real.ofInt_neg, Real.mul_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.neg_neg, Real.neg_add]
      rw [heq, C.abs_neg]; exact Real.le_trans (Real.ofNat_le_ofNat (show 1 ≤ 5 by omega)) hgt5.1
    -- Expand P_N 3 z:
    have hPN3 : ((1 : Real) / 5) ^ 5 * C.abs (1 - cexp z) ≤ C.abs (P_N 3 z) := by
      unfold P_N
      change ((1 : Real) / 5) ^ 5 * C.abs (1 - cexp z) ≤
        C.abs (1 * ((1 - C.ofReal (rBase ^ 0) * cexp z) * (1 - C.ofReal (rBase ^ 1) * cexp (-z))) *
               ((1 - C.ofReal (rBase ^ 1) * cexp z) * (1 - C.ofReal (rBase ^ 2) * cexp (-z))) *
               ((1 - C.ofReal (rBase ^ 2) * cexp z) * (1 - C.ofReal (rBase ^ 3) * cexp (-z))))
      have hr0 : C.ofReal (rBase ^ 0) * cexp z = cexp z := by
        have h1 : C.ofReal (rBase ^ 0) = 1 := rfl
        rw [h1, C.one_mul]
      rw [C.one_mul, hr0, C.abs_mul, C.abs_mul, C.abs_mul, C.abs_mul, C.abs_mul]
      have h15_nn : (0 : Real) ≤ (1 : Real) / 5 := (Real.div_pos Real.zero_lt_one h5pos).1
      have f1 := hfac_neg 1 (by omega)
      have f2 := hfac_pos 1 (by omega)
      have f3 := hfac_neg 2 (by omega)
      have f4 := hfac_pos 2 (by omega)
      have f5 := hfac_neg 3 (by omega)
      have mul_le : ∀ {a b c d : Real}, (0 : Real) ≤ a → (0 : Real) ≤ c → a ≤ b → c ≤ d → a * c ≤ b * d :=
        fun ha hc hab hcd => Real.le_trans (Real.mul_le_mul_of_nonneg_left hcd ha) (Real.mul_le_mul_of_nonneg_right hab (Real.le_trans hc hcd))
      have p1 := mul_le (C.abs_nonneg _) h15_nn (Real.le_refl (C.abs (1 - cexp z))) f1
      have p2 := mul_le h15_nn h15_nn f2 f3
      have p3 := mul_le h15_nn h15_nn f4 f5
      have p12 := mul_le (Real.mul_nonneg (C.abs_nonneg _) h15_nn) (Real.mul_nonneg h15_nn h15_nn) p1 p2
      have p123 := mul_le (Real.mul_nonneg (Real.mul_nonneg (C.abs_nonneg _) h15_nn) (Real.mul_nonneg h15_nn h15_nn))
        (Real.mul_nonneg h15_nn h15_nn) p12 p3
      have hpow5 : ((1 : Real) / 5) ^ 5 * C.abs (1 - cexp z) =
          C.abs (1 - cexp z) * ((1 : Real) / 5) * (((1 : Real) / 5) * ((1 : Real) / 5)) * (((1 : Real) / 5) * ((1 : Real) / 5)) := by
        change 1 * ((1 : Real) / 5) * ((1 : Real) / 5) * ((1 : Real) / 5) * ((1 : Real) / 5) * ((1 : Real) / 5) * C.abs (1 - cexp z) = _
        rw [Real.one_mul, Real.mul_comm _ (C.abs (1 - cexp z))]
        simp only [Real.mul_assoc]
      rwa [← hpow5] at p123
    -- Now bound C.abs (1 - cexp z) / C.abs z ≥ (1/5) * inv 10 in both cases |z| ≤ 1 and 1 ≤ |z| ≤ 10!
    have hH_ge : ((1 : Real) / 5) * Real.inv 10 * C.abs z ≤ C.abs (1 - cexp z) := by
      match Real.le_total (C.abs z) 1 with
      | Or.inl hle1 =>
        have h1 := one_sub_cexp_small_lower_bound hle1
        have hcoef : ((1 : Real) / 5) * Real.inv 10 ≤ (1 : Real) / 4 := by
          have hq5 : (5 : Q) ≠ 0 := Q.ofNat_ne_zero 5 (by omega)
          have hq10 : (10 : Q) ≠ 0 := Q.ofNat_ne_zero 10 (by omega)
          have hq4 : (4 : Q) ≠ 0 := Q.ofNat_ne_zero 4 (by omega)
          change (Real.ofQ 1 / Real.ofQ 5) * Real.inv 10 ≤ Real.ofQ 1 / Real.ofQ 4
          have hinv10 : Real.inv 10 = Real.ofQ 1 / Real.ofQ 10 := by change Real.inv 10 = 1 / 10; rw [Real.div_def, Real.one_mul]
          rw [hinv10, ← Real.ofQ_div_eq hq5, ← Real.ofQ_div_eq hq10, ← Real.ofQ_div_eq hq4, ← Real.ofQ_mul]
          apply Real.ofQ_le; change QRaw.le _ _; unfold QRaw.le QRaw.mul QRaw.inv; simp
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_right hcoef (C.abs_nonneg z)) h1
      | Or.inr hge1 =>
        have h15 : (1 : Real) / 5 ≤ C.abs (1 - cexp z) := by
          apply one_sub_cexp_lower_bound; intro k
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : (⟨0, 2 * rpi * Real.ofInt 0⟩ : C) = 0 := C.ext rfl (by change 2 * rpi * 0 = 0; rw [Real.mul_zero])
            rw [h0, C.sub_zero]; exact hge1
          · let w : C := ⟨6 * Real.ofInt 0, 2 * rpi * Real.ofInt k⟩
            have hw_eq : (⟨0, 2 * rpi * Real.ofInt k⟩ : C) = w := C.ext (by change 0 = 6 * 0; rw [Real.mul_zero]) rfl
            have hw_ne0 : w ≠ 0 := fun h0 => by
              have him := congrArg C.im h0
              change 2 * rpi * Real.ofInt k = 0 at him
              have h2pi_pos : (0 : Real) < 2 * rpi := Real.mul_pos Real.two_pos (Real.lt_trans (Real.ofNat_lt_ofNat (show 0 < 3 by omega)) rpi_gt_three)
              have hk_eq0 : Real.ofInt k = 0 := by
                have := congrArg (Real.inv (2 * rpi) * ·) him
                rwa [← Real.mul_assoc, Real.mul_comm (Real.inv _), Real.mul_inv_cancel (fun h => h2pi_pos.2 h.symm), Real.one_mul, Real.mul_zero] at this
              have hk1 : (1 : Real) ≤ Real.abs (Real.ofInt k) := Real.abs_ofInt_ge_one hk0
              rw [hk_eq0, Real.abs_zero] at hk1
              exact Real.not_le_of_lt Real.zero_lt_one hk1
            have hFw : F_entire.val w = 0 := (F_eq_zero_iff w).mpr ⟨⟨0, k, rfl⟩, hw_ne0⟩
            have hgt5 : (5 : Real) < C.abs (z - w) := Real.lt_of_not_le fun hle => hz ⟨w, hFw, hle⟩
            rw [hw_eq]; exact Real.le_trans (Real.ofNat_le_ofNat (show 1 ≤ 5 by omega)) hgt5.1
        have hz10 : Real.inv 10 * C.abs z ≤ 1 := by
          have hm := Real.mul_le_mul_of_nonneg_left hz_le10 (Real.inv_pos h10pos).1
          rwa [Real.mul_comm (Real.inv 10) 10, Real.mul_inv_cancel (fun h => h10pos.2 h.symm)] at hm
        have hm := Real.mul_le_mul_of_nonneg_left hz10 (Real.div_pos Real.zero_lt_one h5pos).1
        rw [Real.mul_one, ← Real.mul_assoc] at hm
        exact Real.le_trans hm h15
    -- Combine: c0 * |z| ≤ |Phi z| = |z| * |F(z)|, divide by |z| > 0!
    have hcomb : c0 * C.abs z ≤ C.abs (Phi z) := by
      have s1 := Real.mul_le_mul_of_nonneg_left hH_ge (Real.pow_nonneg (Real.div_pos Real.zero_lt_one h5pos).1 5)
      have s2 := Real.le_trans s1 hPN3
      have s3 := Real.le_trans (Real.mul_le_mul_of_nonneg_left s2 (Real.div_pos Real.zero_lt_one h4pos).1) hPhi_ge
      have hrearr : ((1 : Real) / 4) * (((1 : Real) / 5) ^ 5 * (((1 : Real) / 5) * Real.inv 10 * C.abs z)) = c0 * C.abs z := by
        dsimp only [c0]
        have hpow6 : ((1 : Real) / 5) ^ 6 = ((1 : Real) / 5) ^ 5 * ((1 : Real) / 5) := rfl
        rw [hpow6]
        calc ((1 : Real) / 4) * (((1 : Real) / 5) ^ 5 * (((1 : Real) / 5) * Real.inv 10 * C.abs z))
            = ((1 : Real) / 4) * ((((1 : Real) / 5) ^ 5 * ((1 : Real) / 5)) * Real.inv 10 * C.abs z) := by
              congr 1; rw [← Real.mul_assoc (((1 : Real) / 5) ^ 5), ← Real.mul_assoc (((1 : Real) / 5) ^ 5)]
          _ = ((1 : Real) / 4) * (((1 : Real) / 5) ^ 5 * ((1 : Real) / 5)) * Real.inv 10 * C.abs z := by
              rw [← Real.mul_assoc ((1 : Real) / 4), ← Real.mul_assoc ((1 : Real) / 4)]
      rwa [hrearr] at s3
    rw [← mul_F_eq_Phi z, C.abs_mul] at hcomb
    have hz_pos : (0 : Real) < C.abs z := C.abs_pos_of_ne_zero hz0
    have hdiv := Real.mul_le_mul_of_nonneg_right hcomb (Real.inv_pos hz_pos).1
    rw [Real.mul_assoc c0, Real.mul_inv_cancel (fun h => hz_pos.2 h.symm), Real.mul_one,
        Real.mul_comm (C.abs z), Real.mul_assoc (C.abs (F_entire.val z)),
        Real.mul_inv_cancel (fun h => hz_pos.2 h.symm), Real.mul_one] at hdiv
    exact hdiv

theorem F_log_deriv_bounded_on_C_minus_G5 :
    ∃ P : Real, (0 : Real) < P ∧ ∀ z : C, ¬ InExceptionalSet F_entire 5 z →
      C.abs (F_entire.deriv 1 z) / C.abs (F_entire.val z) ≤ P := by
  obtain ⟨M1, hM1, hM1b⟩ := F_deriv1_bound_on_disk_10
  obtain ⟨c0, hc0, hc0b⟩ := F_abs_lower_bound_on_C_minus_G5
  refine ⟨M1 / c0, Real.div_pos hM1 hc0, fun z hz => ?_⟩
  have h1 := hM1b z (not_in_G5_abs_le_10 hz)
  have h2 := hc0b z hz
  have hFpos : (0 : Real) < C.abs (F_entire.val z) := Real.lt_of_lt_of_le hc0 h2
  have hinv : Real.inv (C.abs (F_entire.val z)) ≤ Real.inv c0 := by
    have hm := Real.mul_le_mul_of_nonneg_right h2 (Real.mul_nonneg (Real.inv_pos hc0).1 (Real.inv_pos hFpos).1)
    rw [← Real.mul_assoc c0, Real.mul_inv_cancel (fun h => hc0.2 h.symm), Real.one_mul,
        Real.mul_comm (Real.inv c0), ← Real.mul_assoc (C.abs (F_entire.val z)),
        Real.mul_inv_cancel (fun h => hFpos.2 h.symm), Real.one_mul] at hm
    exact hm
  rw [Real.div_def, Real.div_def]
  exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h1 (Real.inv_pos hFpos).1)
    (Real.mul_le_mul_of_nonneg_left hinv hM1.1)

theorem F_zeros_in_disk_5_le_4 (t0 : C) :
    ∃ L : List C, L.length ≤ 4 ∧ ∀ w : C, F_entire.val w = 0 → C.abs (w - t0) ≤ 5 → w ∈ L := by
  -- For any step s > 5, at most 2 integers m satisfy |s * m - x| ≤ 5!
  have h2ints : ∀ (s x : Real), (5 : Real) < s → ∃ m0 : Int, ∀ m : Int,
      Real.abs (s * Real.ofInt m - x) ≤ 5 → m = m0 ∨ m = m0 + 1 := fun s x hs => by
    have hs_pos : (0 : Real) < s := Real.lt_trans (Real.ofNat_lt_ofNat (show 0 < 5 by omega)) hs
    -- Pick nearest integer k to x / s: |x - s*k| ≤ s/2, then check m ∈ {k - 1, k} or {k, k + 1}!
    -- Even cleaner: pick m0 = floor((x - 5) / s) + 1? No, just use exists_int_nearest on x - 5 with step s?
    -- Actually: by exists_int_nearest (x - 5) s, ∃ k, |(x - 5) - s * k| ≤ s / 2.
    -- Better: pick m0 via exists_int_nearest on (x - 5 + s / 2) with step s!
    -- Wait: |s * m - (x - 5 + s / 2)| ≤ s / 2 ⟺ x - 5 ≤ s * m ≤ x - 5 + s!
    -- Let m0 be that integer! Then:
    -- (1) If s * m ≥ x - 5, since s * (m0 - 1) = s * m0 - s ≤ x - 5 + s/2 + s/2 - s = x - 5... wait, could be equality if s*m0 = x - 5 + s!
    -- Even simpler: by classical logic, either there exists SOME m1 with |s*m1 - x| ≤ 5, or NONE!
    -- If NONE, pick m0 = 0!
    -- If SOME m1 exists: check if m1 - 1 also satisfies |s*(m1 - 1) - x| ≤ 5!
    --   If YES: pick m0 = m1 - 1! For ANY m with |s*m - x| ≤ 5, |s*(m - m1)| ≤ 10 < 2*s, so |m - m1| ≤ 1, AND |s*(m - (m1 - 1))| ≤ 10 < 2*s, so |m - (m1 - 1)| ≤ 1! Thus m ∈ {m1 - 1, m1} = {m0, m0 + 1}!
    --   If NO: pick m0 = m1! For ANY m with |s*m - x| ≤ 5, |m - m1| ≤ 1 and m ≠ m1 - 1, so m ∈ {m1, m1 + 1} = {m0, m0 + 1}!
    have hdiff_le1 : ∀ m1 m2 : Int, Real.abs (s * Real.ofInt m1 - x) ≤ 5 → Real.abs (s * Real.ofInt m2 - x) ≤ 5 →
        m2 = m1 - 1 ∨ m2 = m1 ∨ m2 = m1 + 1 := fun m1 m2 h1 h2 => by
      have htri : Real.abs (s * Real.ofInt (m2 - m1)) ≤ 10 := by
        have heq : s * Real.ofInt (m2 - m1) = (s * Real.ofInt m2 - x) - (s * Real.ofInt m1 - x) := by
          rw [Real.ofInt_sub, Real.mul_sub, Real.sub_eq_add_neg (s * Real.ofInt m2 - x),
              Real.sub_eq_add_neg (s * Real.ofInt m2), Real.sub_eq_add_neg (s * Real.ofInt m1),
              Real.neg_add, Real.neg_neg, Real.sub_eq_add_neg (s * Real.ofInt m2) x,
              Real.add_assoc (s * Real.ofInt m2), ← Real.add_assoc (-x),
              Real.add_comm (-x) (-(s * Real.ofInt m1)), Real.add_assoc (-(s * Real.ofInt m1)),
              Real.add_comm (-x) x, Real.add_neg_cancel, Real.add_zero]
        rw [heq, Real.sub_eq_add_neg]
        have h10 : (5 : Real) + 5 = 10 := (Real.ofNat_add 5 5).symm
        have s0 := Real.abs_add_le (s * Real.ofInt m2 - x) (-(s * Real.ofInt m1 - x))
        rw [Real.abs_neg] at s0
        have s1 := Real.le_trans s0 (Real.add_le_add h2 h1)
        rwa [h10] at s1
      rw [Real.abs_mul, Real.abs_of_nonneg hs_pos.1] at htri
      -- If |m2 - m1| ≥ 2, then s * |m2 - m1| ≥ s * 2 > 5 * 2 = 10, contradiction!
      have hlt2 : Real.abs (Real.ofInt (m2 - m1)) < 2 := Classical.byContradiction fun hge2 => by
        have h2le : (2 : Real) ≤ Real.abs (Real.ofInt (m2 - m1)) := Real.le_of_not_lt hge2
        have h10lt : (10 : Real) < s * 2 := by
          have h10 : (10 : Real) = 5 * 2 := Real.ofNat_mul 5 2
          rw [h10]
          have hpos := Real.mul_pos (Real.sub_pos_of_lt hs) Real.two_pos
          have hsub : (s - 5) * 2 = s * 2 - 5 * 2 := by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_mul, Real.neg_mul]
          rw [hsub] at hpos; exact Real.lt_of_sub_pos hpos
        exact Real.not_le_of_lt (Real.lt_of_lt_of_le h10lt (Real.mul_le_mul_of_nonneg_left h2le hs_pos.1)) htri
      -- From |Real.ofInt (m2 - m1)| < 2 deduce m2 - m1 ∈ {-1, 0, 1}
      have hcases : m2 - m1 = -1 ∨ m2 - m1 = 0 ∨ m2 - m1 = 1 := by
        cases h : m2 - m1 with
        | ofNat d =>
          rw [h] at hlt2
          change Real.abs (Real.ofNat d) < 2 at hlt2
          rw [Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le d))] at hlt2
          cases d with
          | zero => exact Or.inr (Or.inl rfl)
          | succ j =>
            cases j with
            | zero => exact Or.inr (Or.inr rfl)
            | succ k => exact False.elim (Real.not_le_of_lt hlt2 (Real.ofNat_le_ofNat (show 2 ≤ k + 2 by omega)))
        | negSucc d =>
          rw [h, Real.ofInt_negSucc, Real.abs_neg, Real.abs_of_nonneg (Real.ofNat_le_ofNat (Nat.zero_le _))] at hlt2
          cases d with
          | zero => exact Or.inl rfl
          | succ k => exact False.elim (Real.not_le_of_lt hlt2 (Real.ofNat_le_ofNat (show 2 ≤ k + 2 by omega)))
      omega
    by_cases hex : ∃ m1 : Int, Real.abs (s * Real.ofInt m1 - x) ≤ 5
    · obtain ⟨m1, hm1⟩ := hex
      by_cases hprev : Real.abs (s * Real.ofInt (m1 - 1) - x) ≤ 5
      · refine ⟨m1 - 1, fun m hm => ?_⟩
        have c1 := hdiff_le1 m1 m hm1 hm
        have c2 := hdiff_le1 (m1 - 1) m hprev hm
        omega
      · refine ⟨m1, fun m hm => ?_⟩
        have c1 := hdiff_le1 m1 m hm1 hm
        rcases c1 with h | h | h
        · exact False.elim (hprev (h ▸ hm))
        · exact Or.inl h
        · exact Or.inr h
    · exact ⟨0, fun m hm => False.elim (hex ⟨m, hm⟩)⟩
  obtain ⟨n0, hn0⟩ := h2ints 6 t0.re (Real.ofNat_lt_ofNat (show 5 < 6 by omega))
  have h2pi_gt5 : (5 : Real) < 2 * rpi := by
    have h6 : (6 : Real) = 2 * 3 := Real.ofNat_mul 2 3
    have h6le : (6 : Real) ≤ 2 * rpi := by rw [h6]; exact Real.mul_le_mul_of_nonneg_left rpi_gt_three.1 Real.two_pos.1
    exact Real.lt_of_lt_of_le (Real.ofNat_lt_ofNat (show 5 < 6 by omega)) h6le
  obtain ⟨k0, hk0⟩ := h2ints (2 * rpi) t0.im h2pi_gt5
  let L : List C :=
    [⟨6 * Real.ofInt n0, 2 * rpi * Real.ofInt k0⟩,
     ⟨6 * Real.ofInt n0, 2 * rpi * Real.ofInt (k0 + 1)⟩,
     ⟨6 * Real.ofInt (n0 + 1), 2 * rpi * Real.ofInt k0⟩,
     ⟨6 * Real.ofInt (n0 + 1), 2 * rpi * Real.ofInt (k0 + 1)⟩]
  refine ⟨L, Nat.le_refl 4, fun w hw hdist => ?_⟩
  obtain ⟨⟨n, k, rfl⟩, _⟩ := (F_eq_zero_iff w).mp hw
  have hre : Real.abs (6 * Real.ofInt n - t0.re) ≤ 5 :=
    Real.le_trans (C.abs_re_le (⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ - t0)) hdist
  have him : Real.abs (2 * rpi * Real.ofInt k - t0.im) ≤ 5 :=
    Real.le_trans (C.abs_im_le (⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt k⟩ - t0)) hdist
  rcases hn0 n hre with rfl | rfl <;> rcases hk0 k him with rfl | rfl <;> simp [L]

/-! ## Section 6: Main Theorems — Disproof of Bandura–Skaskiv (2015) Conjecture 2 & Affirmative Resolution of Skaskiv (2018) Problem 6 -/

/-- Directional entire function in C^d along direction b ∈ C^d \ {0}:
    a family of entire slice functions along all lines z + t * b. -/
structure EntireInDir (d : Nat) (b : Fin d → C) where
  val : (Fin d → C) → C
  deriv : Nat → (Fin d → C) → C
  slice : (Fin d → C) → Entire
  slice_val : ∀ z : Fin d → C, ∀ t : C, (slice z).val t = val (fun i => z i + t * b i)
  slice_deriv : ∀ z : Fin d → C, ∀ m : Nat, ∀ t : C, (slice z).deriv m t = deriv m (fun i => z i + t * b i)

/-- Weight class Q_b^d (Bandura–Skaskiv 2015, p. 104):
    L : C^d → Real is positive and satisfies the Q_b^d oscillation bound
    0 < λ_1(r) ≤ L(z + t*b) / L(z) ≤ λ_2(r) < ∞ for |t| ≤ r / L(z). -/
def InClassQ (d : Nat) (b : Fin d → C) (L : (Fin d → C) → Real) : Prop :=
  (∀ z : Fin d → C, (0 : Real) < L z) ∧
  ∀ r : Real, (0 : Real) < r → ∃ lam1 lam2 : Real, (0 : Real) < lam1 ∧
    ∀ z : Fin d → C, ∀ t : C, C.abs t ≤ r / L z →
      lam1 * L z ≤ L (fun i => z i + t * b i) ∧ L (fun i => z i + t * b i) ≤ lam2 * L z

/-- Bounded L-index in direction b (Bandura–Skaskiv 2015, eq. (1), p. 103). -/
def BoundedLIndexInDir {d : Nat} {b : Fin d → C} (F : EntireInDir d b) (L : (Fin d → C) → Real) (N : Nat) : Prop :=
  ∀ z : Fin d → C, ∀ k : Nat, ∃ j : Nat, j ≤ N ∧
    C.abs (F.deriv k z) / (Real.ofNat (factNat k) * (L z) ^ k) ≤
      C.abs (F.deriv j z) / (Real.ofNat (factNat j) * (L z) ^ j)

/-- Exceptional set G_r(F) in C^d along direction b (Bandura–Skaskiv 2015, p. 105). -/
def InExceptionalSetDir {d : Nat} {b : Fin d → C} (F : EntireInDir d b) (L : (Fin d → C) → Real) (r : Real) (z : Fin d → C) : Prop :=
  ∃ t0 : C, F.val (fun i => z i + t0 * b i) = 0 ∧ C.abs t0 ≤ r / L (fun i => z i + t0 * b i)

/-- Standard unit direction e_0 in C^d (for d ≥ 1). -/
def unitDir (d : Nat) : Fin d → C := fun i => if i.val = 0 then 1 else 0

theorem unitDir_zero (d : Nat) (hd : 1 ≤ d) : unitDir d ⟨0, hd⟩ = 1 := rfl

theorem unitDir_ne_zero (d : Nat) (hd : 1 ≤ d) : ∃ i : Fin d, unitDir d i ≠ 0 := by
  refine ⟨⟨0, hd⟩, ?_⟩
  rw [unitDir_zero d hd]
  exact fun h => Real.zero_lt_one.2 (congrArg C.re h).symm

/-- Constant weight L ≡ 1 is in Q_b^d for every d and b. -/
def constOneWeight (d : Nat) : (Fin d → C) → Real := fun _ => 1

theorem constOneWeight_inClassQ (d : Nat) (b : Fin d → C) : InClassQ d b (constOneWeight d) := by
  refine ⟨fun _ => Real.zero_lt_one, fun _ _ => ⟨1, 1, Real.zero_lt_one, fun _ _ _ => ?_⟩⟩
  unfold constOneWeight; rw [Real.one_mul]; exact ⟨Real.le_refl 1, Real.le_refl 1⟩

/-- Lift our 1D counterexample F_entire to C^d via F_d(z) = F(z 0) along direction e_0. -/
noncomputable def F_entire_dir (d : Nat) (hd : 1 ≤ d) : EntireInDir d (unitDir d) where
  val := fun z => F_entire.val (z ⟨0, hd⟩)
  deriv := fun m z => F_entire.deriv m (z ⟨0, hd⟩)
  slice := fun z =>
    { val := fun t => F_entire.val (z ⟨0, hd⟩ + t)
      deriv := fun m t => F_entire.deriv m (z ⟨0, hd⟩ + t)
      deriv_zero := by funext t; rw [F_entire.deriv_zero]
      hasDeriv := fun m t ε hε => by
        obtain ⟨δ, hδ, hb⟩ := F_entire.hasDeriv m (z ⟨0, hd⟩ + t) ε hε
        refine ⟨δ, hδ, fun h hh => ?_⟩
        dsimp only
        rw [← C.add_assoc]; exact hb h hh }
  slice_val := fun z t => by dsimp only; rw [unitDir_zero d hd, C.mul_one]
  slice_deriv := fun z m t => by dsimp only; rw [unitDir_zero d hd, C.mul_one]

/-- **Main Theorem 1 (Disproof of Bandura & Skaskiv 2015, Problem 7 / Conjecture 2)**:
    For every dimension d ≥ 1, there exist a nonzero direction b ∈ C^d, a weight L ∈ Q_b^d,
    an entire function F in direction b, and a radius r > 0 such that:
      (0) C^d \ G_r(F) is nonempty;
      (1) ∃ P > 0, ∀ z ∈ C^d \ G_r(F), |∂_b F(z)| / |F(z)| ≤ P * L(z);
      (2) Every zero of every slice t ↦ F(z + t*b) is simple, and every closed disc |t| ≤ r / L(z)
          contains at most 4 zeros of t ↦ F(z + t*b) (hence zero count with multiplicity ≤ 4);
    yet F is NOT of bounded L-index in direction b. -/
theorem disproof_bandura_skaskiv_2015_conjecture_2 (d : Nat) (hd : 1 ≤ d) :
    ∃ (b : Fin d → C) (L : (Fin d → C) → Real) (F : EntireInDir d b) (r : Real),
      (∃ i : Fin d, b i ≠ 0) ∧
      InClassQ d b L ∧
      (0 : Real) < r ∧
      (∃ z : Fin d → C, ¬ InExceptionalSetDir F L r z) ∧
      (∃ P : Real, (0 : Real) < P ∧ ∀ z : Fin d → C, ¬ InExceptionalSetDir F L r z →
        C.abs (F.deriv 1 z) / C.abs (F.val z) ≤ P * L z) ∧
      (∀ z : Fin d → C, ∀ t : C, (F.slice z).val t = 0 → (F.slice z).deriv 1 t ≠ 0) ∧
      (∀ z : Fin d → C, ∃ zeros : List C, zeros.length ≤ 4 ∧
        ∀ t : C, (F.slice z).val t = 0 → C.abs t ≤ r / L z → t ∈ zeros) ∧
      ¬ ∃ N : Nat, BoundedLIndexInDir F L N := by
  let b := unitDir d
  let L := constOneWeight d
  let F := F_entire_dir d hd
  refine ⟨b, L, F, 5, unitDir_ne_zero d hd, constOneWeight_inClassQ d b,
    Real.ofNat_lt_ofNat (show 0 < 5 by omega), ?_, ?_, ?_, ?_, ?_⟩
  · -- (0) z = 0 ∉ G_5(F)
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨t0, hFt0, ht0⟩
    apply zero_not_in_G5
    refine ⟨t0, ?_, ?_⟩
    · have hval : F.val (fun i => 0 + t0 * b i) = F_entire.val t0 := by
        dsimp only [F, F_entire_dir, b]; rw [unitDir_zero d hd, C.mul_one, C.zero_add]
      rwa [hval] at hFt0
    · have hdiv1 : (5 : Real) / 1 = 5 := by
        rw [Real.div_def]; have hinv1 : Real.inv 1 = 1 := by
          have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
        rw [hinv1, Real.mul_one]
      have hsub : (0 : C) - t0 = -t0 := by rw [C.sub_eq_add_neg, C.zero_add]
      rw [hsub, C.abs_neg]
      change C.abs t0 ≤ (5 : Real) / 1 at ht0; rwa [hdiv1] at ht0
  · -- (1) |∂_b F(z)| / |F(z)| ≤ P * L(z) on C^d \ G_5(F)
    obtain ⟨P, hP, hPb⟩ := F_log_deriv_bounded_on_C_minus_G5
    refine ⟨P, hP, fun z hz => ?_⟩
    have hz1 : ¬ InExceptionalSet F_entire 5 (z ⟨0, hd⟩) := by
      rintro ⟨w, hFw, hdist⟩
      apply hz
      refine ⟨w - z ⟨0, hd⟩, ?_, ?_⟩
      · have hval : F.val (fun i => z i + (w - z ⟨0, hd⟩) * b i) = F_entire.val w := by
          dsimp only [F, F_entire_dir, b]; rw [unitDir_zero d hd, C.mul_one]
          congr 1; rw [C.sub_eq_add_neg, C.add_comm w, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
        rw [hval]; exact hFw
      · change C.abs (w - z ⟨0, hd⟩) ≤ (5 : Real) / 1
        have hdiv1 : (5 : Real) / 1 = 5 := by
          rw [Real.div_def]; have hinv1 : Real.inv 1 = 1 := by
            have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
          rw [hinv1, Real.mul_one]
        rw [hdiv1, C.abs_sub_comm]; exact hdist
    have h1 := hPb (z ⟨0, hd⟩) hz1
    change C.abs (F_entire.deriv 1 (z ⟨0, hd⟩)) / C.abs (F_entire.val (z ⟨0, hd⟩)) ≤ P * 1
    rwa [Real.mul_one]
  · -- (2a) Simplicity of all slice zeros
    intro z t ht
    exact F_zero_simple (z ⟨0, hd⟩ + t) ht
  · -- (2b) Zero-counting bound ≤ 4 on every disc |t| ≤ 5 / L(z) = 5
    intro z
    obtain ⟨L0, hL0_len, hL0_mem⟩ := F_zeros_in_disk_5_le_4 (z ⟨0, hd⟩)
    refine ⟨L0.map (fun w => w - z ⟨0, hd⟩), by rw [List.length_map]; exact hL0_len, fun t ht htabs => ?_⟩
    have hdiv1 : (5 : Real) / 1 = 5 := by
      rw [Real.div_def]; have hinv1 : Real.inv 1 = 1 := by
        have := Real.mul_inv_cancel (fun h => Real.zero_lt_one.2 h.symm); rwa [Real.one_mul] at this
      rw [hinv1, Real.mul_one]
    change C.abs t ≤ (5 : Real) / 1 at htabs; rw [hdiv1] at htabs
    have hmem := hL0_mem (z ⟨0, hd⟩ + t) ht (by
      have heq : z ⟨0, hd⟩ + t - z ⟨0, hd⟩ = t := by
        rw [C.sub_eq_add_neg, C.add_comm (z ⟨0, hd⟩) t, C.add_assoc, C.add_neg_cancel, C.add_zero]
      rw [heq]; exact htabs)
    have hsub : z ⟨0, hd⟩ + t - z ⟨0, hd⟩ = t := by
      rw [C.sub_eq_add_neg, C.add_comm (z ⟨0, hd⟩) t, C.add_assoc, C.add_neg_cancel, C.add_zero]
    rw [← hsub]
    exact List.mem_map_of_mem hmem
  · -- (3) Not of bounded L-index in direction b
    rintro ⟨N, hbi⟩
    apply F_unbounded_index
    refine ⟨N, fun z k => ?_⟩
    obtain ⟨j, hjN, hle⟩ := hbi (fun _ => z) k
    have h1pow : ∀ m : Nat, (1 : Real) ^ m = 1 := fun m => Real.one_pow m
    change C.abs (F_entire.deriv k z) / (Real.ofNat (factNat k) * (1 : Real) ^ k) ≤
      C.abs (F_entire.deriv j z) / (Real.ofNat (factNat j) * (1 : Real) ^ j) at hle
    rw [h1pow k, h1pow j, Real.mul_one, Real.mul_one] at hle
    exact ⟨j, hjN, hle⟩

/-- **Main Theorem 2 (Affirmative Resolution of Skaskiv 2018, Problem 6 / Bandura–Skaskiv 2017, Problem 3)**:
    The auxiliary restriction 2 * r1 * n(r2) < r2 / λ_b(r2) in Bandura & Skaskiv's partial theorem
    is essential: for F_entire (with L ≡ 1, λ_b ≡ 1), the hypotheses of Conjecture 2 hold at r1 = 5
    with n(5) ≤ 4, yet for EVERY r2 ∈ (0, 3) (in particular every r2 < 3/2 = sup_{r>0} r/(2 n(r))),
    every closed disc of radius r2 contains at most 1 zero of F_entire (so n(r2) ≤ 1), and yet
    F_entire is NOT of bounded index (indeed |F_entire'(z)/F_entire(z)| is unbounded on C \ G_{r2}(F)). -/
theorem affirmative_skaskiv_2018_problem_6 :
    (∃ P : Real, (0 : Real) < P ∧ ∀ z : C, ¬ InExceptionalSet F_entire 5 z →
      C.abs (F_entire.deriv 1 z) / C.abs (F_entire.val z) ≤ P) ∧
    (∀ t0 : C, ∃ L : List C, L.length ≤ 4 ∧ ∀ w : C, F_entire.val w = 0 → C.abs (w - t0) ≤ 5 → w ∈ L) ∧
    (∀ r2 : Real, (0 : Real) < r2 → r2 < 3 →
      ∀ t0 : C, ∀ w1 w2 : C, F_entire.val w1 = 0 → F_entire.val w2 = 0 →
        C.abs (w1 - t0) ≤ r2 → C.abs (w2 - t0) ≤ r2 → w1 = w2) ∧
    (∀ r2 : Real, (0 : Real) < r2 → r2 < 3 → ∀ k : Nat,
      ¬ InExceptionalSet F_entire r2 (C.ofReal (3 + Real.ofNat (6 * k)))) ∧
    ¬ ∃ N : Nat, BoundedIndex1 F_entire N := by
  refine ⟨F_log_deriv_bounded_on_C_minus_G5, F_zeros_in_disk_5_le_4, ?_, ?_, F_unbounded_index⟩
  · -- For 0 < r2 < 3, any two zeros w1, w2 in |w - t0| ≤ r2 satisfy |w1 - w2| ≤ 2*r2 < 6, so w1 = w2!
    intro r2 _ hr2 t0 w1 w2 hw1 hw2 h1 h2
    obtain ⟨⟨n1, k1, rfl⟩, _⟩ := (F_eq_zero_iff w1).mp hw1
    obtain ⟨⟨n2, k2, rfl⟩, _⟩ := (F_eq_zero_iff w2).mp hw2
    have htri : C.abs (⟨6 * Real.ofInt n1, 2 * rpi * Real.ofInt k1⟩ - ⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩) < 6 := by
      have heq : (⟨6 * Real.ofInt n1, 2 * rpi * Real.ofInt k1⟩ : C) - ⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩ =
          (⟨6 * Real.ofInt n1, 2 * rpi * Real.ofInt k1⟩ - t0) - (⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩ - t0) := by
        rw [C.sub_eq_add_neg (_ - t0), C.sub_eq_add_neg _ t0, C.sub_eq_add_neg _ t0]
        have hneg : -(⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩ + -t0) = -⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩ + t0 :=
          C.ext (by change -(6 * Real.ofInt n2 + -t0.re) = -(6 * Real.ofInt n2) + t0.re; rw [Real.neg_add, Real.neg_neg])
                (by change -(2 * rpi * Real.ofInt k2 + -t0.im) = -(2 * rpi * Real.ofInt k2) + t0.im; rw [Real.neg_add, Real.neg_neg])
        rw [hneg, C.add_assoc, ← C.add_assoc (-t0), C.add_comm (-t0) (-⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩),
            C.add_assoc (-⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩), C.add_comm (-t0) t0, C.add_neg_cancel, C.add_zero,
            ← C.sub_eq_add_neg]
      rw [heq, C.sub_eq_add_neg]
      have s1 := C.abs_add_le (⟨6 * Real.ofInt n1, 2 * rpi * Real.ofInt k1⟩ - t0) (-(⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩ - t0))
      rw [C.abs_neg] at s1
      have s2 := Real.le_trans s1 (Real.add_le_add h1 h2)
      have h6 : (6 : Real) = 3 + 3 := Real.ofNat_add 3 3
      have hlt6 : r2 + r2 < 6 := by
        rw [h6]; exact Real.lt_of_lt_of_le (Real.add_lt_add_right hr2 r2) (by rw [Real.add_comm 3 r2]; exact Real.add_le_add_right hr2.1 3)
      exact Real.lt_of_le_of_lt s2 hlt6
    -- Show n1 = n2 and k1 = k2 (otherwise distance ≥ 6!)
    have hdiff_eq : (⟨6 * Real.ofInt n1, 2 * rpi * Real.ofInt k1⟩ : C) - ⟨6 * Real.ofInt n2, 2 * rpi * Real.ofInt k2⟩ =
        ⟨6 * Real.ofInt (n1 - n2), 2 * rpi * Real.ofInt (k1 - k2)⟩ := by
      apply C.ext
      · change 6 * Real.ofInt n1 - 6 * Real.ofInt n2 = 6 * Real.ofInt (n1 - n2)
        rw [Real.ofInt_sub, Real.mul_sub]
      · change 2 * rpi * Real.ofInt k1 - 2 * rpi * Real.ofInt k2 = 2 * rpi * Real.ofInt (k1 - k2)
        rw [Real.ofInt_sub, Real.mul_sub]
    rw [hdiff_eq] at htri
    have hn_eq : n1 = n2 := Classical.byContradiction fun hne => by
      have h1 : (1 : Real) ≤ Real.abs (Real.ofInt (n1 - n2)) :=
        Real.abs_ofInt_ge_one (fun h0 => hne (by omega))
      have h6nn : (0 : Real) ≤ 6 := Real.ofNat_le_ofNat (show 0 ≤ 6 by omega)
      have h6le : (6 : Real) ≤ C.abs ⟨6 * Real.ofInt (n1 - n2), 2 * rpi * Real.ofInt (k1 - k2)⟩ := by
        have hre := C.abs_re_le ⟨6 * Real.ofInt (n1 - n2), 2 * rpi * Real.ofInt (k1 - k2)⟩
        change Real.abs (6 * Real.ofInt (n1 - n2)) ≤ _ at hre
        rw [Real.abs_mul, Real.abs_of_nonneg h6nn] at hre
        have hm := Real.mul_le_mul_of_nonneg_left h1 h6nn
        rw [Real.mul_one] at hm; exact Real.le_trans hm hre
      exact Real.not_le_of_lt htri h6le
    have hk_eq : k1 = k2 := Classical.byContradiction fun hne => by
      have h1 : (1 : Real) ≤ Real.abs (Real.ofInt (k1 - k2)) :=
        Real.abs_ofInt_ge_one (fun h0 => hne (by omega))
      have h2pi_ge6 : (6 : Real) ≤ 2 * rpi := by
        have h6 : (6 : Real) = 2 * 3 := Real.ofNat_mul 2 3
        rw [h6]; exact Real.mul_le_mul_of_nonneg_left rpi_gt_three.1 Real.two_pos.1
      have h2pi_nn : (0 : Real) ≤ 2 * rpi :=
        Real.le_trans (Real.ofNat_le_ofNat (show 0 ≤ 6 by omega)) h2pi_ge6
      have h6le : (6 : Real) ≤ C.abs ⟨6 * Real.ofInt (n1 - n2), 2 * rpi * Real.ofInt (k1 - k2)⟩ := by
        have him := C.abs_im_le ⟨6 * Real.ofInt (n1 - n2), 2 * rpi * Real.ofInt (k1 - k2)⟩
        change Real.abs (2 * rpi * Real.ofInt (k1 - k2)) ≤ _ at him
        rw [Real.abs_mul, Real.abs_of_nonneg h2pi_nn] at him
        have hm := Real.mul_le_mul_of_nonneg_left h1 h2pi_nn
        rw [Real.mul_one] at hm; exact Real.le_trans h2pi_ge6 (Real.le_trans hm him)
      exact Real.not_le_of_lt htri h6le
    subst hn_eq; subst hk_eq; rfl
  · -- For 0 < r2 < 3 and every k : Nat, 3 + 6*k ∉ G_{r2}(F) since |(3 + 6k) - 6n| = 3 * |1 + 2*(k - n)| ≥ 3 > r2!
    intro r2 _ hr2 k
    rintro ⟨w, hw, hdist⟩
    obtain ⟨⟨n, m, rfl⟩, _⟩ := (F_eq_zero_iff w).mp hw
    have hre := Real.le_trans (C.abs_re_le (C.ofReal (3 + Real.ofNat (6 * k)) - ⟨6 * Real.ofInt n, 2 * rpi * Real.ofInt m⟩)) hdist
    change Real.abs (3 + Real.ofNat (6 * k) - 6 * Real.ofInt n) ≤ r2 at hre
    -- 3 + 6*k - 6*n = 3 * (1 + 2*(k - n)), and |1 + 2*(k - n)| ≥ 1 since it's an odd integer!
    have hodd : (1 : Real) ≤ Real.abs (Real.ofInt (1 + 2 * (Int.ofNat k - n))) :=
      Real.abs_ofInt_ge_one (by omega)
    have hfac : 3 + Real.ofNat (6 * k) - 6 * Real.ofInt n = 3 * Real.ofInt (1 + 2 * (Int.ofNat k - n)) := by
      rw [Real.ofInt_add, Real.ofInt_mul, Real.ofInt_sub, Real.mul_add]
      change 3 + Real.ofNat (6 * k) - 6 * Real.ofInt n =
        3 * 1 + 3 * (2 * (Real.ofInt (Int.ofNat k) - Real.ofInt n))
      rw [Real.mul_one, ← Real.mul_assoc 3 2, Real.mul_sub]
      have h32 : (3 : Real) * 2 = 6 := (Real.ofNat_mul 3 2).symm
      have h6k : Real.ofNat (6 * k) = 6 * Real.ofInt (Int.ofNat k) := Real.ofNat_mul 6 k
      rw [h32, h6k, Real.sub_eq_add_neg (3 + 6 * Real.ofInt (Int.ofNat k)),
          Real.sub_eq_add_neg (6 * Real.ofInt (Int.ofNat k)), Real.add_assoc 3]
    have h3nn : (0 : Real) ≤ 3 := Real.ofNat_le_ofNat (show 0 ≤ 3 by omega)
    rw [hfac, Real.abs_mul, Real.abs_of_nonneg h3nn] at hre
    have h3le := Real.le_trans (by have := Real.mul_le_mul_of_nonneg_left hodd h3nn; rwa [Real.mul_one] at this) hre
    exact Real.not_le_of_lt hr2 h3le

end BanduraSkaskivDisproof

#print axioms BanduraSkaskivDisproof.disproof_bandura_skaskiv_2015_conjecture_2
#print axioms BanduraSkaskivDisproof.affirmative_skaskiv_2018_problem_6

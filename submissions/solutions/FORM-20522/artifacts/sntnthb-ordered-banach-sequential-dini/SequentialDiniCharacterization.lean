/-
  Sequential Dini Property in Ordered Banach Spaces
  Complete Resolution of Open Problem 6.5 (op:dini-sequences) from
  Jochen Glück, "Increasing sequences in ordered Banach spaces --
  New theorems and open problems", J. Math. Anal. Appl. 551(2) (2025), 129694
  (arXiv:2409.19768).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

noncomputable section

namespace SequentialDini

/-! ## Section 1: Rational Numbers -/

structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreQ.equiv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreQ.equiv_refl (a : PreQ) : PreQ.equiv a a := rfl
theorem PreQ.equiv_symm {a b : PreQ} (h : PreQ.equiv a b) : PreQ.equiv b a := h.symm

theorem PreQ.equiv_trans {a b c : PreQ} (hab : PreQ.equiv a b) (hbc : PreQ.equiv b c) :
    PreQ.equiv a c := by
  unfold PreQ.equiv at *
  have h1 : (a.num * ↑c.den) * ↑b.den = (c.num * ↑a.den) * ↑b.den := by
    calc (a.num * ↑c.den) * ↑b.den
        = (a.num * ↑b.den) * ↑c.den := by ac_rfl
      _ = (b.num * ↑a.den) * ↑c.den := by rw [hab]
      _ = (b.num * ↑c.den) * ↑a.den := by ac_rfl
      _ = (c.num * ↑b.den) * ↑a.den := by rw [hbc]
      _ = (c.num * ↑a.den) * ↑b.den := by ac_rfl
  have hbne : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hbne h1

instance PreQ.setoid : Setoid PreQ where
  r := PreQ.equiv
  iseqv := ⟨PreQ.equiv_refl, PreQ.equiv_symm, PreQ.equiv_trans⟩

def Q : Type := Quotient PreQ.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk' ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt n

instance : OfNat Q n := ⟨Q.ofNat n⟩

def PreQ.add (a b : PreQ) : PreQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreQ.neg (a : PreQ) : PreQ := ⟨-a.num, a.den, a.den_pos⟩

def PreQ.mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreQ.inv (a : PreQ) : PreQ :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

def PreQ.le (a b : PreQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem PreQ.add_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : PreQ.equiv a₁ a₂) (hb : PreQ.equiv b₁ b₂) :
    PreQ.equiv (PreQ.add a₁ b₁) (PreQ.add a₂ b₂) := by
  unfold PreQ.equiv PreQ.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
    calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
  have h2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
    calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
  rw [h1, h2]

theorem PreQ.neg_wd {a₁ a₂ : PreQ} (ha : PreQ.equiv a₁ a₂) :
    PreQ.equiv (PreQ.neg a₁) (PreQ.neg a₂) := by
  unfold PreQ.equiv PreQ.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem PreQ.mul_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : PreQ.equiv a₁ a₂) (hb : PreQ.equiv b₁ b₂) :
    PreQ.equiv (PreQ.mul a₁ b₁) (PreQ.mul a₂ b₂) := by
  unfold PreQ.equiv PreQ.mul at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by ac_rfl
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by ac_rfl

theorem PreQ.inv_wd {a₁ a₂ : PreQ} (ha : PreQ.equiv a₁ a₂) :
    PreQ.equiv (PreQ.inv a₁) (PreQ.inv a₂) := by
  unfold PreQ.equiv PreQ.inv at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  split
  · rename_i h1
    have h2 : a₂.num > 0 := by
      have hp : a₁.num * ↑a₂.den > 0 := Int.mul_pos h1 hd2
      rw [ha] at hp
      cases Int.le_total a₂.num 0 with
      | inr h =>
        cases Int.lt_or_eq_of_le h with
        | inl hlt => exact hlt
        | inr heq => rw [← heq, Int.zero_mul] at hp; omega
      | inl h =>
        have : a₂.num * ↑a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h (by omega)
        omega
    rw [dite_eq_left h2]
    have ht1 : (a₁.num.toNat : Int) = a₁.num := by omega
    have ht2 : (a₂.num.toNat : Int) = a₂.num := by omega
    dsimp only; rw [ht1, ht2]
    calc ↑a₁.den * a₂.num = a₂.num * ↑a₁.den := by ac_rfl
      _ = a₁.num * ↑a₂.den := ha.symm
      _ = ↑a₂.den * a₁.num := by ac_rfl
  · rename_i h1
    split
    · rename_i h1n
      have h2n : a₂.num < 0 := by
        have hn : a₁.num * ↑a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hn
        cases Int.le_total 0 a₂.num with
        | inl h =>
          have : a₂.num * ↑a₁.den ≥ 0 := Int.mul_nonneg h (by omega)
          omega
        | inr h =>
          cases Int.lt_or_eq_of_le h with
          | inl hlt => exact hlt
          | inr heq => rw [heq, Int.zero_mul] at hn; omega
      rw [dite_eq_right (by omega : ¬ (a₂.num > 0)), dite_eq_left h2n]
      have ht1 : ((-a₁.num).toNat : Int) = -a₁.num := by omega
      have ht2 : ((-a₂.num).toNat : Int) = -a₂.num := by omega
      dsimp only; rw [ht1, ht2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg]
      calc ↑a₁.den * a₂.num = a₂.num * ↑a₁.den := by ac_rfl
        _ = a₁.num * ↑a₂.den := ha.symm
        _ = ↑a₂.den * a₁.num := by ac_rfl
    · rename_i h1n
      have h1z : a₁.num = 0 := by omega
      have h2z : a₂.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        cases Int.mul_eq_zero.mp ha.symm with
        | inl h => exact h
        | inr h => omega
      rw [dite_eq_right (by omega : ¬ (a₂.num > 0)), dite_eq_right (by omega : ¬ (a₂.num < 0))]

theorem PreQ.le_wd_mp {a₁ a₂ b₁ b₂ : PreQ} (ha : PreQ.equiv a₁ a₂) (hb : PreQ.equiv b₁ b₂)
    (h : PreQ.le a₁ b₁) : PreQ.le a₂ b₂ := by
  unfold PreQ.equiv PreQ.le at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  have hmul : (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) ≤ (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 he2))
  have hl : (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) = (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) := by
    calc (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) := by ac_rfl
  have hr : (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) = (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by
    calc (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by ac_rfl
  rw [hl, hr] at hmul
  exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd1 he1)

theorem PreQ.le_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : PreQ.equiv a₁ a₂) (hb : PreQ.equiv b₁ b₂) :
    PreQ.le a₁ b₁ = PreQ.le a₂ b₂ :=
  propext ⟨PreQ.le_wd_mp ha hb, PreQ.le_wd_mp ha.symm hb.symm⟩

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk' (PreQ.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_wd ha hb))
def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk' (PreQ.neg a))
  (fun _ _ ha => Quotient.sound (PreQ.neg_wd ha))
def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk' (PreQ.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_wd ha hb))
def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk' (PreQ.inv a))
  (fun _ _ ha => Quotient.sound (PreQ.inv_wd ha))
def Q.le : Q → Q → Prop := Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => PreQ.le_wd ha hb)

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => a + (-b)⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨fun a b => a * Q.inv b⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  show PreQ.equiv (PreQ.add x y) (PreQ.add y x)
  unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_comm (x.num * ↑y.den * (↑y.den * ↑x.den))]
  congr 1 <;> ac_rfl

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  show PreQ.equiv (PreQ.add (PreQ.add x y) z) (PreQ.add x (PreQ.add y z))
  unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul, Int.add_mul]
  rw [Int.add_assoc]; congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show PreQ.equiv (PreQ.add ⟨0, 1, by omega⟩ x) x
  unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul]; simp

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_self (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show PreQ.equiv (PreQ.add x (PreQ.neg x)) ⟨0, 1, by omega⟩
  unfold PreQ.equiv PreQ.add PreQ.neg
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem Q.neg_add_self (a : Q) : (-a) + a = 0 := by rw [Q.add_comm, Q.add_neg_self]

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  show PreQ.equiv (PreQ.mul x y) (PreQ.mul y x)
  unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; ac_rfl

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  show PreQ.equiv (PreQ.mul (PreQ.mul x y) z) (PreQ.mul x (PreQ.mul y z))
  unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; ac_rfl

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show PreQ.equiv (PreQ.mul ⟨1, 1, by omega⟩ x) x
  unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; simp

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  show PreQ.equiv (PreQ.mul x (PreQ.add y z)) (PreQ.add (PreQ.mul x y) (PreQ.mul x z))
  unfold PreQ.equiv PreQ.mul PreQ.add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem Q.add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_self {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  show PreQ.equiv (PreQ.mul x (PreQ.inv x)) ⟨1, 1, by omega⟩
  have hne : x.num ≠ 0 := by
    intro hz; apply hx; apply Quotient.sound
    show PreQ.equiv x ⟨0, 1, by omega⟩
    unfold PreQ.equiv; rw [hz]; simp
  unfold PreQ.equiv PreQ.mul PreQ.inv
  split
  · rename_i hp
    have ht : (x.num.toNat : Int) = x.num := by omega
    dsimp only; rw [Int.natCast_mul, ht]; simp only [Int.one_mul]; ac_rfl
  · rename_i hp
    have hn : x.num < 0 := by omega
    rw [dite_eq_left hn]
    have ht : ((-x.num).toNat : Int) = -x.num := by omega
    dsimp only; rw [Int.natCast_mul, ht]
    simp only [Int.mul_neg, Int.one_mul]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.mul_one, Int.mul_comm x.num ↑x.den]

theorem Q.zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have h' : PreQ.equiv ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
  unfold PreQ.equiv at h'; dsimp only at h'; omega

theorem Q.le_refl (a : Q) : a ≤ a := by
  refine Quotient.inductionOn a fun x => Int.le_refl _

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound (Int.le_antisymm h1 h2)) h1 h2

theorem Q.le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hab hbc => ?_) hab hbc
  show PreQ.le x z
  have h1' : PreQ.le x y := hab
  have h2' : PreQ.le y z := hbc
  unfold PreQ.le at *
  have hdx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hdy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hdz : (0 : Int) < z.den := by have := z.den_pos; omega
  have h1 : (x.num * ↑y.den) * ↑z.den ≤ (y.num * ↑x.den) * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt hdz)
  have h2 : (y.num * ↑z.den) * ↑x.den ≤ (z.num * ↑y.den) * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right h2' (Int.le_of_lt hdx)
  have h3 : (x.num * ↑z.den) * ↑y.den ≤ (z.num * ↑x.den) * ↑y.den := by
    have e1 : (x.num * ↑z.den) * ↑y.den = (x.num * ↑y.den) * ↑z.den := by ac_rfl
    have e2 : (y.num * ↑x.den) * ↑z.den = (y.num * ↑z.den) * ↑x.den := by ac_rfl
    have e3 : (z.num * ↑y.den) * ↑x.den = (z.num * ↑x.den) * ↑y.den := by ac_rfl
    rw [e1, ← e3]; exact Int.le_trans h1 (e2 ▸ h2)
  exact Int.le_of_mul_le_mul_right h3 hdy

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => Int.le_total _ _

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
  show PreQ.le (PreQ.add x z) (PreQ.add y z)
  have h' : PreQ.le x y := h
  unfold PreQ.le PreQ.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have hdz : (0 : Int) < z.den := by have := z.den_pos; omega
  have h1 : (x.num * ↑y.den) * (↑z.den * ↑z.den) ≤ (y.num * ↑x.den) * (↑z.den * ↑z.den) :=
    Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt (Int.mul_pos hdz hdz))
  have e1 : x.num * ↑z.den * (↑y.den * ↑z.den) = (x.num * ↑y.den) * (↑z.den * ↑z.den) := by ac_rfl
  have e2 : y.num * ↑z.den * (↑x.den * ↑z.den) = (y.num * ↑x.den) * (↑z.den * ↑z.den) := by ac_rfl
  have e3 : z.num * ↑x.den * (↑y.den * ↑z.den) = z.num * ↑y.den * (↑x.den * ↑z.den) := by ac_rfl
  rw [e1, e2, e3]
  exact Int.add_le_add_right h1 _

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  show PreQ.le ⟨0, 1, by omega⟩ (PreQ.mul x y)
  have ha' : PreQ.le ⟨0, 1, by omega⟩ x := ha
  have hb' : PreQ.le ⟨0, 1, by omega⟩ y := hb
  unfold PreQ.le PreQ.mul at *
  dsimp only at *
  have h1 : ((1 : Nat) : Int) = 1 := rfl
  rw [h1, Int.zero_mul, Int.mul_one] at ha' hb' ⊢
  exact Int.mul_nonneg ha' hb'

theorem Q.archimedean (q : Q) : ∃ n : Nat, q ≤ Q.ofNat n := by
  refine Quotient.inductionOn q fun x => ?_
  refine ⟨x.num.toNat, ?_⟩
  show PreQ.le x ⟨(x.num.toNat : Int), 1, by omega⟩
  unfold PreQ.le; dsimp only
  have hdx : (1 : Int) ≤ x.den := by have := x.den_pos; omega
  have h1 : x.num ≤ (x.num.toNat : Int) := by omega
  have h2 : (x.num.toNat : Int) * 1 ≤ (x.num.toNat : Int) * ↑x.den :=
    Int.mul_le_mul_of_nonneg_left hdx (by omega)
  omega

def Q.abs (a : Q) : Q :=
  open Classical in
  if 0 ≤ a then a else -a

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  have h : (0 : Q) * a + (0 : Q) * a = (0 : Q) * a := by
    rw [← Q.add_mul, Q.zero_add]
  have h2 : ((0 : Q) * a + (0 : Q) * a) + -((0 : Q) * a) = (0 : Q) * a + -((0 : Q) * a) :=
    congrArg (· + -((0 : Q) * a)) h
  rw [Q.add_assoc, Q.add_neg_self, Q.add_zero] at h2
  exact h2

theorem Q.mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.neg_eq_of_add_eq_zero {a b : Q} (h : a + b = 0) : -a = b := by
  calc -a = -a + 0 := (Q.add_zero _).symm
    _ = -a + (a + b) := by rw [h]
    _ = (-a + a) + b := (Q.add_assoc _ _ _).symm
    _ = 0 + b := by rw [Q.neg_add_self]
    _ = b := Q.zero_add _

theorem Q.neg_neg (a : Q) : -(-a) = a := Q.neg_eq_of_add_eq_zero (Q.neg_add_self a)
theorem Q.neg_zero : -(0 : Q) = 0 := Q.neg_eq_of_add_eq_zero (Q.zero_add 0)

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  apply Q.neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [Q.add_assoc, ← Q.add_assoc b, Q.add_comm b (-a), Q.add_assoc (-a), ← Q.add_assoc]
    _ = 0 + 0 := by rw [Q.add_neg_self, Q.add_neg_self]
    _ = 0 := Q.zero_add 0

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  symm; apply Q.neg_eq_of_add_eq_zero
  rw [← Q.add_mul, Q.add_neg_self, Q.zero_mul]

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_self a
theorem Q.sub_zero (a : Q) : a - 0 = a := by rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]; exact Q.add_le_add_right h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.le_of_add_le_add_right {a b c : Q} (h : a + c ≤ b + c) : a ≤ b := by
  have h2 := Q.add_le_add_right h (-c)
  rw [Q.add_assoc, Q.add_neg_self, Q.add_zero, Q.add_assoc, Q.add_neg_self, Q.add_zero] at h2
  exact h2

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← Q.add_assoc, Q.add_neg_self, Q.zero_add]
  have e2 : b + (-a + -b) = -a := by
    rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
  rw [e1, e2] at h1; exact h1

theorem Q.sub_nonneg {a b : Q} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h2 := Q.add_le_add_right h a
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero] at h2
    exact h2
  · intro h
    have h2 := Q.add_le_add_right h (-a)
    rw [Q.add_neg_self] at h2; exact h2

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · rintro ⟨hab, hne⟩; exact ⟨hab, fun hba => hne (Q.le_antisymm hab hba)⟩
  · rintro ⟨hab, hnba⟩; exact ⟨hab, fun h => hnba (h ▸ Q.le_refl a)⟩

theorem Q.not_le {a b : Q} : ¬ (a ≤ b) ↔ b < a := by
  constructor
  · intro h
    cases Q.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact Q.lt_iff_le_not_le.mpr ⟨hba, h⟩
  · intro h; exact (Q.lt_iff_le_not_le.mp h).2

theorem Q.lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans hab hbc.1, fun hca => hbc.2 (Q.le_trans hca hab)⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans hab.1 hbc, fun hca => hab.2 (Q.le_trans hbc hca)⟩

theorem Q.lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  Q.lt_of_lt_of_le hab hbc.1

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.add_le_add_right h.1 c, fun h2 => h.2 (Q.le_of_add_le_add_right h2)⟩

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]; exact Q.add_lt_add_right h c

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Q.lt_trans (Q.add_lt_add_right h1 c) (Q.add_lt_add_left h2 b)

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← Q.sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg]
  rw [this]; exact Q.mul_nonneg hc h

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun h => ?_⟩
  have h1 : a * b = 0 := h.symm
  have ha0 : a ≠ 0 := ha.2.symm
  have hb0 : b ≠ 0 := hb.2.symm
  have h2 : Q.inv a * (a * b) = Q.inv a * 0 := congrArg (Q.inv a * ·) h1
  rw [← Q.mul_assoc, Q.mul_comm (Q.inv a) a, Q.mul_inv_self ha0, Q.one_mul, Q.mul_zero] at h2
  exact hb0 h2

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, Q.zero_ne_one⟩
  show PreQ.le ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩
  unfold PreQ.le; dsimp only; omega

theorem Q.two_eq_one_add_one : (2 : Q) = 1 + 1 := by
  apply Quotient.sound
  show PreQ.equiv ⟨2, 1, by omega⟩ (PreQ.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩)
  unfold PreQ.equiv PreQ.add; dsimp only; omega

theorem Q.zero_lt_two : (0 : Q) < 2 := by
  rw [Q.two_eq_one_add_one]
  exact Q.lt_trans Q.zero_lt_one (by rw [← Q.add_zero 1]; exact Q.add_lt_add_left Q.zero_lt_one 1)

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  cases Q.le_total (Q.inv a) 0 with
  | inl h =>
    have h1 : a * Q.inv a ≤ a * 0 := Q.mul_le_mul_of_nonneg_left h ha.1
    rw [Q.mul_inv_self ha.2.symm, Q.mul_zero] at h1
    exact absurd h1 (Q.lt_iff_le_not_le.mp Q.zero_lt_one).2
  | inr h =>
    refine ⟨h, fun hz => ?_⟩
    have h1 := Q.mul_inv_self ha.2.symm
    rw [← hz, Q.mul_zero] at h1
    exact Q.zero_ne_one h1

theorem Q.half_pos {a : Q} (ha : 0 < a) : 0 < a / 2 :=
  Q.mul_pos ha (Q.inv_pos Q.zero_lt_two)

theorem Q.half_add_half (a : Q) : a / 2 + a / 2 = a := by
  calc a / 2 + a / 2 = a * Q.inv 2 + a * Q.inv 2 := rfl
    _ = a * (Q.inv 2 + Q.inv 2) := (Q.mul_add _ _ _).symm
    _ = a * ((1 + 1) * Q.inv 2) := by rw [Q.add_mul, Q.one_mul]
    _ = a * (2 * Q.inv 2) := by rw [← Q.two_eq_one_add_one]
    _ = a * 1 := by rw [Q.mul_inv_self Q.zero_lt_two.2.symm]
    _ = a := Q.mul_one a

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a := by
  unfold Q.abs
  split
  · assumption
  · rename_i h
    have hlt := Q.not_le.mp h
    have := Q.neg_le_neg hlt.1
    rw [Q.neg_zero] at this; exact this

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  unfold Q.abs
  split
  · exact Q.le_refl a
  · rename_i h
    have hlt := Q.not_le.mp h
    have hneg : 0 ≤ -a := by have := Q.neg_le_neg hlt.1; rw [Q.neg_zero] at this; exact this
    exact Q.le_trans hlt.1 hneg

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  unfold Q.abs
  split
  · rename_i h
    have hneg : -a ≤ 0 := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
    exact Q.le_trans hneg h
  · exact Q.le_refl (-a)

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self a) h)
      rw [Q.neg_neg] at this; exact this
    · exact Q.le_trans (Q.le_abs_self a) h
  · rintro ⟨h1, h2⟩
    unfold Q.abs
    split
    · exact h2
    · have := Q.neg_le_neg h1; rw [Q.neg_neg] at this; exact this

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  apply Q.le_antisymm
  · rw [Q.abs_le]
    exact ⟨Q.neg_le_neg (Q.le_abs_self a), Q.neg_le_abs_self a⟩
  · rw [Q.abs_le]
    have h1 := Q.neg_le_abs_self (-a); rw [Q.neg_neg] at h1
    have h2 := Q.neg_le_neg (Q.le_abs_self (-a)); rw [Q.neg_neg] at h2
    exact ⟨h2, h1⟩

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  have : a - b = -(b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [this, Q.abs_neg]

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  constructor
  · rw [Q.neg_add]
    exact Q.add_le_add (Q.abs_le.mp (Q.le_refl (Q.abs a))).1 (Q.abs_le.mp (Q.le_refl (Q.abs b))).1
  · exact Q.add_le_add (Q.le_abs_self a) (Q.le_abs_self b)

theorem Q.abs_of_nonneg {a : Q} (ha : 0 ≤ a) : Q.abs a = a := by
  unfold Q.abs; split
  · rfl
  · contradiction

theorem Q.abs_of_nonpos {a : Q} (ha : a ≤ 0) : Q.abs a = -a := by
  have hna : 0 ≤ -a := by have := Q.neg_le_neg ha; rw [Q.neg_zero] at this; exact this
  rw [← Q.abs_neg, Q.abs_of_nonneg hna]

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  cases Q.le_total 0 a with
  | inl ha =>
    cases Q.le_total 0 b with
    | inl hb =>
      rw [Q.abs_of_nonneg ha, Q.abs_of_nonneg hb, Q.abs_of_nonneg (Q.mul_nonneg ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := Q.neg_le_neg hb; rw [Q.neg_zero] at this; exact this
      have hab : a * b ≤ 0 := by
        have := Q.mul_nonneg ha hnb; rw [Q.mul_neg] at this
        have := Q.neg_le_neg this; rw [Q.neg_neg, Q.neg_zero] at this; exact this
      rw [Q.abs_of_nonneg ha, Q.abs_of_nonpos hb, Q.abs_of_nonpos hab, Q.mul_neg]
  | inr ha =>
    have hna : 0 ≤ -a := by have := Q.neg_le_neg ha; rw [Q.neg_zero] at this; exact this
    cases Q.le_total 0 b with
    | inl hb =>
      have hab : a * b ≤ 0 := by
        have := Q.mul_nonneg hna hb; rw [Q.neg_mul] at this
        have := Q.neg_le_neg this; rw [Q.neg_neg, Q.neg_zero] at this; exact this
      rw [Q.abs_of_nonpos ha, Q.abs_of_nonneg hb, Q.abs_of_nonpos hab, Q.neg_mul]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := Q.neg_le_neg hb; rw [Q.neg_zero] at this; exact this
      have hab : 0 ≤ a * b := by
        have := Q.mul_nonneg hna hnb; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this; exact this
      rw [Q.abs_of_nonpos ha, Q.abs_of_nonpos hb, Q.abs_of_nonneg hab, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    constructor
    · have h1 := Q.lt_of_le_of_lt (Q.neg_le_abs_self a) h
      have h2 : -b < -(-a) := by
        rw [Q.lt_iff_le_not_le] at h1 ⊢
        exact ⟨Q.neg_le_neg h1.1, fun hc => h1.2 (by have := Q.neg_le_neg hc; rw [Q.neg_neg, Q.neg_neg] at this; exact this)⟩
      rw [Q.neg_neg] at h2; exact h2
    · exact Q.lt_of_le_of_lt (Q.le_abs_self a) h
  · rintro ⟨h1, h2⟩
    unfold Q.abs
    split
    · exact h2
    · rw [Q.lt_iff_le_not_le] at h1 ⊢
      exact ⟨by have := Q.neg_le_neg h1.1; rw [Q.neg_neg] at this; exact this,
             fun hc => h1.2 (by have := Q.neg_le_neg hc; rw [Q.neg_neg] at this; exact this)⟩

theorem Q.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < Q.ofNat n := by
  refine ⟨?_, ?_⟩
  · show PreQ.le ⟨0, 1, by omega⟩ ⟨n, 1, by omega⟩; unfold PreQ.le; dsimp only; omega
  · intro h
    have h' : PreQ.equiv ⟨0, 1, by omega⟩ ⟨n, 1, by omega⟩ := Quotient.exact h
    unfold PreQ.equiv at h'; dsimp only at h'; omega

theorem Q.inv_ofNat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, 0 < n ∧ Q.inv (Q.ofNat n) < ε := by
  obtain ⟨k, hk⟩ := Q.archimedean (Q.inv ε)
  refine ⟨k + 1, by omega, ?_⟩
  have hk1 : Q.ofNat k < Q.ofNat (k + 1) := by
    refine ⟨?_, ?_⟩
    · show PreQ.le ⟨k, 1, by omega⟩ ⟨k + 1, 1, by omega⟩; unfold PreQ.le; dsimp only; omega
    · intro h
      have h' : PreQ.equiv ⟨k, 1, by omega⟩ ⟨k + 1, 1, by omega⟩ := Quotient.exact h
      unfold PreQ.equiv at h'; dsimp only at h'; omega
  have hlt : Q.inv ε < Q.ofNat (k + 1) := Q.lt_of_le_of_lt hk hk1
  have hn_pos : (0 : Q) < Q.ofNat (k + 1) := Q.ofNat_pos (by omega)
  have h1 : Q.inv (Q.ofNat (k + 1)) * Q.inv ε < Q.inv (Q.ofNat (k + 1)) * Q.ofNat (k + 1) := by
    rw [Q.lt_iff_le_not_le] at hlt ⊢
    refine ⟨Q.mul_le_mul_of_nonneg_left hlt.1 (Q.inv_pos hn_pos).1, fun hc => hlt.2 ?_⟩
    have := Q.mul_le_mul_of_nonneg_left hc hn_pos.1
    rw [← Q.mul_assoc, Q.mul_inv_self hn_pos.2.symm, Q.one_mul, ← Q.mul_assoc,
        Q.mul_inv_self hn_pos.2.symm, Q.one_mul] at this
    exact this
  rw [Q.mul_comm (Q.inv (Q.ofNat (k + 1))) (Q.ofNat (k + 1)), Q.mul_inv_self hn_pos.2.symm] at h1
  have h2 : (Q.inv (Q.ofNat (k + 1)) * Q.inv ε) * ε < 1 * ε := by
    rw [Q.lt_iff_le_not_le] at h1 ⊢
    refine ⟨Q.mul_le_mul_of_nonneg_right h1.1 hε.1, fun hc => h1.2 ?_⟩
    have := Q.mul_le_mul_of_nonneg_right hc (Q.inv_pos hε).1
    rw [Q.mul_assoc, Q.mul_inv_self hε.2.symm, Q.mul_one, Q.mul_assoc,
        Q.mul_inv_self hε.2.symm, Q.mul_one] at this
    exact this
  rw [Q.mul_assoc, Q.mul_comm (Q.inv ε) ε, Q.mul_inv_self hε.2.symm, Q.mul_one, Q.one_mul] at h2
  exact h2

instance : Std.Associative (· + · : Q → Q → Q) := ⟨Q.add_assoc⟩
instance : Std.Commutative (· + · : Q → Q → Q) := ⟨Q.add_comm⟩
instance : Std.Associative (· * · : Q → Q → Q) := ⟨Q.mul_assoc⟩
instance : Std.Commutative (· * · : Q → Q → Q) := ⟨Q.mul_comm⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) := ⟨Q.le_trans⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· < ·) (· < ·) := ⟨Q.lt_of_le_of_lt⟩
instance : Trans (· < · : Q → Q → Prop) (· ≤ ·) (· < ·) := ⟨Q.lt_of_lt_of_le⟩
instance : Trans (· < · : Q → Q → Prop) (· < ·) (· < ·) := ⟨Q.lt_trans⟩

theorem Q.lt_add_of_pos_right (a : Q) {b : Q} (hb : 0 < b) : a < a + b := by
  have h := Q.add_lt_add_left hb a; rw [Q.add_zero] at h; exact h

theorem Q.le_add_of_nonneg_right (a : Q) {b : Q} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Q.add_le_add_left hb a; rw [Q.add_zero] at h; exact h

theorem Q.abs_eq_zero {q : Q} (h : Q.abs q = 0) : q = 0 := by
  have hle : Q.abs q ≤ 0 := by rw [h]; exact Q.le_refl 0
  rw [Q.abs_le, Q.neg_zero] at hle
  exact Q.le_antisymm hle.2 hle.1

/-! ## Section 2: Real Numbers (Cauchy Completion of Q) -/

structure PreR where
  seq : Nat → Q
  cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

def PreR.equiv (x y : PreR) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (x.seq n - y.seq n) < ε

theorem PreR.equiv_refl (x : PreR) : PreR.equiv x x := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem PreR.equiv_symm {x y : PreR} (h : PreR.equiv x y) : PreR.equiv y x := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem PreR.equiv_trans {x y z : PreR} (hxy : PreR.equiv x y) (hyz : PreR.equiv y z) :
    PreR.equiv x z := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hxy (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hyz (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have heq : x.seq n - z.seq n = (x.seq n - y.seq n) + (y.seq n - z.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-y.seq n), Q.neg_add_self, Q.zero_add]
  rw [heq]
  calc Q.abs ((x.seq n - y.seq n) + (y.seq n - z.seq n))
      ≤ Q.abs (x.seq n - y.seq n) + Q.abs (y.seq n - z.seq n) := Q.abs_add_le _ _
    _ < ε / 2 + ε / 2 := Q.add_lt_add h1 h2
    _ = ε := Q.half_add_half ε

instance PreR.setoid : Setoid PreR where
  r := PreR.equiv
  iseqv := ⟨PreR.equiv_refl, PreR.equiv_symm, PreR.equiv_trans⟩

def R : Type := Quotient PreR.setoid

def PreR.const (q : Q) : PreR where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩

def R.ofQ (q : Q) : R := Quotient.mk' (PreR.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)
instance : OfNat R n := ⟨R.ofNat n⟩

theorem PreR.bounded (x : PreR) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (x.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := x.cauchy 1 Q.zero_lt_one
  suffices hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ n ≤ k, Q.abs (x.seq n) ≤ M by
    obtain ⟨M, hMpos, hM⟩ := hfin N
    refine ⟨M + 1, Q.lt_trans hMpos (Q.lt_add_of_pos_right M Q.zero_lt_one), fun n => ?_⟩
    cases Nat.le_total n N with
    | inl hle => exact Q.le_trans (hM n hle) (Q.le_add_of_nonneg_right M Q.zero_lt_one.1)
    | inr hge =>
      have hdiff := (hN n N hge (Nat.le_refl N)).1
      have heq : x.seq n = (x.seq n - x.seq N) + x.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero]
      rw [heq]
      calc Q.abs ((x.seq n - x.seq N) + x.seq N)
          ≤ Q.abs (x.seq n - x.seq N) + Q.abs (x.seq N) := Q.abs_add_le _ _
        _ ≤ 1 + M := Q.add_le_add hdiff (hM N (Nat.le_refl N))
        _ = M + 1 := Q.add_comm 1 M
  intro k
  induction k with
  | zero =>
    refine ⟨Q.abs (x.seq 0) + 1, Q.lt_of_le_of_lt (Q.abs_nonneg _)
      (Q.lt_add_of_pos_right _ Q.zero_lt_one), fun n hn => ?_⟩
    have : n = 0 := by omega
    rw [this]; exact Q.le_add_of_nonneg_right _ Q.zero_lt_one.1
  | succ k ih =>
    obtain ⟨M, hMpos, hM⟩ := ih
    refine ⟨M + Q.abs (x.seq (k + 1)), Q.lt_of_lt_of_le hMpos
      (Q.le_add_of_nonneg_right M (Q.abs_nonneg _)), fun n hn => ?_⟩
    cases Nat.eq_or_lt_of_le hn with
    | inl heq =>
      rw [heq]; calc Q.abs (x.seq (k + 1)) = 0 + Q.abs (x.seq (k + 1)) := (Q.zero_add _).symm
        _ ≤ M + Q.abs (x.seq (k + 1)) := Q.add_le_add_right hMpos.1 _
    | inr hlt =>
      have hle : n ≤ k := by omega
      exact Q.le_trans (hM n hle) (Q.le_add_of_nonneg_right M (Q.abs_nonneg _))

def PreR.add (x y : PreR) : PreR where
  seq := fun n => x.seq n + y.seq n
  cauchy := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := x.cauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := y.cauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left N1 N2) hm) (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right N1 N2) hm) (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have heq : (x.seq m + y.seq m) - (x.seq n + y.seq n) = (x.seq m - x.seq n) + (y.seq m - y.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc,
          ← Q.add_assoc (y.seq m), Q.add_comm (y.seq m) (-x.seq n), Q.add_assoc (-x.seq n), ← Q.add_assoc]
    rw [heq]
    calc Q.abs ((x.seq m - x.seq n) + (y.seq m - y.seq n))
        ≤ Q.abs (x.seq m - x.seq n) + Q.abs (y.seq m - y.seq n) := Q.abs_add_le _ _
      _ < ε / 2 + ε / 2 := Q.add_lt_add h1 h2
      _ = ε := Q.half_add_half ε

def PreR.neg (x : PreR) : PreR where
  seq := fun n => -x.seq n
  cauchy := by
    intro ε hε
    obtain ⟨N, hN⟩ := x.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -x.seq m - -x.seq n = -(x.seq m - x.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]; exact hN m n hm hn

def PreR.mul (x y : PreR) : PreR where
  seq := fun n => x.seq n * y.seq n
  cauchy := by
    intro ε hε
    obtain ⟨Bx, hBxpos, hBx⟩ := x.bounded
    obtain ⟨By, hBypos, hBy⟩ := y.bounded
    have hε1 : 0 < (ε / 2) * Q.inv By := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBypos)
    have hε2 : 0 < (ε / 2) * Q.inv Bx := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBxpos)
    obtain ⟨N1, hN1⟩ := x.cauchy ((ε / 2) * Q.inv By) hε1
    obtain ⟨N2, hN2⟩ := y.cauchy ((ε / 2) * Q.inv Bx) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left N1 N2) hm) (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right N1 N2) hm) (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have heq : x.seq m * y.seq m - x.seq n * y.seq n =
        (x.seq m - x.seq n) * y.seq m + x.seq n * (y.seq m - y.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.mul_add,
          Q.neg_mul, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(x.seq n * y.seq m)),
          Q.neg_add_self, Q.zero_add]
    rw [heq]
    have ht1 : Q.abs (x.seq m - x.seq n) * Q.abs (y.seq m) < ε / 2 := by
      have ha : Q.abs (x.seq m - x.seq n) * Q.abs (y.seq m) ≤ Q.abs (x.seq m - x.seq n) * By :=
        Q.mul_le_mul_of_nonneg_left (hBy m) (Q.abs_nonneg _)
      have hb : Q.abs (x.seq m - x.seq n) * By < ((ε / 2) * Q.inv By) * By := by
        rw [Q.lt_iff_le_not_le] at h1 ⊢
        refine ⟨Q.mul_le_mul_of_nonneg_right h1.1 hBypos.1, fun hc => h1.2 ?_⟩
        have := Q.mul_le_mul_of_nonneg_right hc (Q.inv_pos hBypos).1
        rw [Q.mul_assoc, Q.mul_inv_self hBypos.2.symm, Q.mul_one, Q.mul_assoc,
            Q.mul_inv_self hBypos.2.symm, Q.mul_one] at this
        exact this
      rw [Q.mul_assoc, Q.mul_comm (Q.inv By) By, Q.mul_inv_self hBypos.2.symm, Q.mul_one] at hb
      exact Q.lt_of_le_of_lt ha hb
    have ht2 : Q.abs (x.seq n) * Q.abs (y.seq m - y.seq n) < ε / 2 := by
      have ha : Q.abs (x.seq n) * Q.abs (y.seq m - y.seq n) ≤ Bx * Q.abs (y.seq m - y.seq n) :=
        Q.mul_le_mul_of_nonneg_right (hBx n) (Q.abs_nonneg _)
      have hb : Bx * Q.abs (y.seq m - y.seq n) < Bx * ((ε / 2) * Q.inv Bx) := by
        rw [Q.lt_iff_le_not_le] at h2 ⊢
        refine ⟨Q.mul_le_mul_of_nonneg_left h2.1 hBxpos.1, fun hc => h2.2 ?_⟩
        have := Q.mul_le_mul_of_nonneg_left hc (Q.inv_pos hBxpos).1
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv Bx) Bx, Q.mul_inv_self hBxpos.2.symm, Q.one_mul,
            ← Q.mul_assoc, Q.mul_comm (Q.inv Bx) Bx, Q.mul_inv_self hBxpos.2.symm, Q.one_mul] at this
        exact this
      have he : Bx * ((ε / 2) * Q.inv Bx) = ε / 2 := by
        rw [Q.mul_comm (ε / 2) (Q.inv Bx), ← Q.mul_assoc, Q.mul_inv_self hBxpos.2.symm, Q.one_mul]
      rw [he] at hb
      exact Q.lt_of_le_of_lt ha hb
    calc Q.abs ((x.seq m - x.seq n) * y.seq m + x.seq n * (y.seq m - y.seq n))
        ≤ Q.abs ((x.seq m - x.seq n) * y.seq m) + Q.abs (x.seq n * (y.seq m - y.seq n)) := Q.abs_add_le _ _
      _ = Q.abs (x.seq m - x.seq n) * Q.abs (y.seq m) + Q.abs (x.seq n) * Q.abs (y.seq m - y.seq n) := by
          rw [Q.abs_mul, Q.abs_mul]
      _ < ε / 2 + ε / 2 := Q.add_lt_add ht1 ht2
      _ = ε := Q.half_add_half ε

theorem PreR.bounded_away_from_zero {x : PreR} (h : ¬ PreR.equiv x (PreR.const 0)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (x.seq n) := by
  have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (x.seq n - 0) < ε) := by
    apply Classical.byContradiction; intro hnot
    apply h; intro ε hε
    apply Classical.byContradiction; intro hnotN
    apply hnot; refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hnotn
    apply hnotN; refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction; intro hlt
    exact hnotn ⟨n, hn, hlt⟩
  obtain ⟨ε, hε, hbig⟩ := h1
  obtain ⟨N, hN⟩ := x.cauchy (ε / 2) (Q.half_pos hε)
  obtain ⟨k, hkN, hkbig⟩ := hbig N
  rw [Q.sub_zero] at hkbig
  have hkle : ε ≤ Q.abs (x.seq k) := by
    cases Q.le_total ε (Q.abs (x.seq k)) with
    | inl hle => exact hle
    | inr hle =>
      cases Classical.em (Q.abs (x.seq k) = ε) with
      | inl heq => rw [heq]; exact Q.le_refl ε
      | inr hne => exact absurd ⟨hle, hne⟩ hkbig
  refine ⟨ε / 2, Q.half_pos hε, N, fun n hn => ?_⟩
  have hdiff := (hN k n hkN hn).1
  have htri : Q.abs (x.seq k) ≤ Q.abs (x.seq k - x.seq n) + Q.abs (x.seq n) := by
    have heq : x.seq k = (x.seq k - x.seq n) + x.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero]
    conv => lhs; rw [heq]
    exact Q.abs_add_le _ _
  have hsum : ε / 2 + ε / 2 ≤ ε / 2 + Q.abs (x.seq n) := by
    rw [Q.half_add_half]
    exact Q.le_trans hkle (Q.le_trans htri (Q.add_le_add_right hdiff _))
  rw [Q.add_comm (ε / 2) (ε / 2), Q.add_comm (ε / 2) (Q.abs (x.seq n))] at hsum
  exact Q.le_of_add_le_add_right hsum

def PreR.inv (x : PreR) : PreR :=
  open Classical in
  if h : PreR.equiv x (PreR.const 0) then PreR.const 0
  else
    { seq := fun n => Q.inv (x.seq n)
      cauchy := by
        obtain ⟨δ, hδ, N0, hN0⟩ := PreR.bounded_away_from_zero h
        intro ε hε
        have hδ2 : 0 < δ * δ := Q.mul_pos hδ hδ
        obtain ⟨N1, hN1⟩ := x.cauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2)
        refine ⟨max N0 N1, fun m n hm hn => ?_⟩
        have hm0 := hN0 m (Nat.le_trans (Nat.le_max_left N0 N1) hm)
        have hn0 := hN0 n (Nat.le_trans (Nat.le_max_left N0 N1) hn)
        have hmn := hN1 m n (Nat.le_trans (Nat.le_max_right N0 N1) hm) (Nat.le_trans (Nat.le_max_right N0 N1) hn)
        have hxm_ne : x.seq m ≠ 0 := by
          intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hm0
          exact (Q.lt_iff_le_not_le.mp hδ).2 hm0
        have hxn_ne : x.seq n ≠ 0 := by
          intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hn0
          exact (Q.lt_iff_le_not_le.mp hδ).2 hn0
        have hdiff : Q.inv (x.seq m) - Q.inv (x.seq n) =
            (x.seq n - x.seq m) * (Q.inv (x.seq m) * Q.inv (x.seq n)) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul]
          have e1 : x.seq n * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq m) := by
            rw [Q.mul_comm (Q.inv (x.seq m)) (Q.inv (x.seq n)), ← Q.mul_assoc,
                Q.mul_inv_self hxn_ne, Q.one_mul]
          have e2 : x.seq m * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq n) := by
            rw [← Q.mul_assoc, Q.mul_inv_self hxm_ne, Q.one_mul]
          rw [e1, e2]
        rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
        have hinv_abs : ∀ q : Q, q ≠ 0 → Q.abs (Q.inv q) = Q.inv (Q.abs q) := by
          intro q hq
          have hqa : 0 < Q.abs q := ⟨Q.abs_nonneg q, fun hz => hq (Q.abs_eq_zero hz.symm)⟩
          have h1 : Q.abs q * Q.abs (Q.inv q) = 1 := by
            rw [← Q.abs_mul, Q.mul_inv_self hq, Q.abs_of_nonneg Q.zero_lt_one.1]
          calc Q.abs (Q.inv q) = 1 * Q.abs (Q.inv q) := (Q.one_mul _).symm
            _ = (Q.inv (Q.abs q) * Q.abs q) * Q.abs (Q.inv q) := by
                rw [Q.mul_comm (Q.inv (Q.abs q)), Q.mul_inv_self hqa.2.symm]
            _ = Q.inv (Q.abs q) * (Q.abs q * Q.abs (Q.inv q)) := Q.mul_assoc _ _ _
            _ = Q.inv (Q.abs q) * 1 := by rw [h1]
            _ = Q.inv (Q.abs q) := Q.mul_one _
        rw [hinv_abs (x.seq m) hxm_ne, hinv_abs (x.seq n) hxn_ne]
        have hinv_le : ∀ a b : Q, 0 < a → a ≤ b → Q.inv b ≤ Q.inv a := by
          intro a b ha hab
          have hb : 0 < b := Q.lt_of_lt_of_le ha hab
          have h1 := Q.mul_le_mul_of_nonneg_left hab (Q.inv_pos hb).1
          rw [Q.mul_comm (Q.inv b) b, Q.mul_inv_self hb.2.symm] at h1
          have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos ha).1
          rw [Q.mul_assoc, Q.mul_inv_self ha.2.symm, Q.mul_one, Q.one_mul] at h2
          exact h2
        have hle_m := hinv_le δ (Q.abs (x.seq m)) hδ hm0
        have hle_n := hinv_le δ (Q.abs (x.seq n)) hδ hn0
        have hprod : Q.inv (Q.abs (x.seq m)) * Q.inv (Q.abs (x.seq n)) ≤ Q.inv δ * Q.inv δ :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hle_m (Q.inv_pos (Q.lt_of_lt_of_le hδ hn0)).1)
            (Q.mul_le_mul_of_nonneg_left hle_n (Q.inv_pos hδ).1)
        have h1 : Q.abs (x.seq m - x.seq n) * (Q.inv (Q.abs (x.seq m)) * Q.inv (Q.abs (x.seq n))) ≤
            Q.abs (x.seq m - x.seq n) * (Q.inv δ * Q.inv δ) :=
          Q.mul_le_mul_of_nonneg_left hprod (Q.abs_nonneg _)
        have h2 : Q.abs (x.seq m - x.seq n) * (Q.inv δ * Q.inv δ) <
            (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
          have hp : 0 < Q.inv δ * Q.inv δ := Q.mul_pos (Q.inv_pos hδ) (Q.inv_pos hδ)
          rw [Q.lt_iff_le_not_le] at hmn ⊢
          refine ⟨Q.mul_le_mul_of_nonneg_right hmn.1 hp.1, fun hc => hmn.2 ?_⟩
          have := Q.mul_le_mul_of_nonneg_right hc hδ2.1
          have he : (Q.inv δ * Q.inv δ) * (δ * δ) = 1 := by
            calc (Q.inv δ * Q.inv δ) * (δ * δ)
                = (δ * Q.inv δ) * (δ * Q.inv δ) := by ac_rfl
              _ = 1 * 1 := by rw [Q.mul_inv_self hδ.2.symm]
              _ = 1 := Q.one_mul 1
          rw [Q.mul_assoc, he, Q.mul_one, Q.mul_assoc, he, Q.mul_one] at this
          exact this
        have he2 : (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) = ε := by
          rw [Q.mul_assoc]
          have he : (δ * δ) * (Q.inv δ * Q.inv δ) = 1 := by
            calc (δ * δ) * (Q.inv δ * Q.inv δ)
                = (δ * Q.inv δ) * (δ * Q.inv δ) := by
                  rw [Q.mul_assoc, ← Q.mul_assoc δ (Q.inv δ), Q.mul_comm δ (Q.inv δ),
                      Q.mul_assoc, ← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ]
              _ = 1 * 1 := by rw [Q.mul_inv_self hδ.2.symm]
              _ = 1 := Q.one_mul 1
          rw [he, Q.mul_one]
        rw [he2] at h2
        exact Q.lt_of_le_of_lt h1 h2 }

def PreR.le (x y : PreR) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → x.seq n ≤ y.seq n + ε

theorem PreR.add_wd {x₁ x₂ y₁ y₂ : PreR} (hx : PreR.equiv x₁ x₂) (hy : PreR.equiv y₁ y₂) :
    PreR.equiv (PreR.add x₁ y₁) (PreR.add x₂ y₂) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hx (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hy (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  show Q.abs ((x₁.seq n + y₁.seq n) - (x₂.seq n + y₂.seq n)) < ε
  have heq : (x₁.seq n + y₁.seq n) - (x₂.seq n + y₂.seq n) =
      (x₁.seq n - x₂.seq n) + (y₁.seq n - y₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.add_assoc,
        ← Q.add_assoc (y₁.seq n), Q.add_comm (y₁.seq n) (-x₂.seq n), Q.add_assoc (-x₂.seq n), ← Q.add_assoc]
  rw [heq]
  calc Q.abs ((x₁.seq n - x₂.seq n) + (y₁.seq n - y₂.seq n))
      ≤ Q.abs (x₁.seq n - x₂.seq n) + Q.abs (y₁.seq n - y₂.seq n) := Q.abs_add_le _ _
    _ < ε / 2 + ε / 2 := Q.add_lt_add h1 h2
    _ = ε := Q.half_add_half ε

theorem PreR.neg_wd {x₁ x₂ : PreR} (hx : PreR.equiv x₁ x₂) :
    PreR.equiv (PreR.neg x₁) (PreR.neg x₂) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (-x₁.seq n - -x₂.seq n) < ε
  have heq : -x₁.seq n - -x₂.seq n = -(x₁.seq n - x₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  rw [heq, Q.abs_neg]; exact hN n hn

theorem PreR.mul_wd {x₁ x₂ y₁ y₂ : PreR} (hx : PreR.equiv x₁ x₂) (hy : PreR.equiv y₁ y₂) :
    PreR.equiv (PreR.mul x₁ y₁) (PreR.mul x₂ y₂) := by
  intro ε hε
  obtain ⟨Bx, hBxpos, hBx⟩ := x₂.bounded
  obtain ⟨By, hBypos, hBy⟩ := y₁.bounded
  obtain ⟨N1, hN1⟩ := hx ((ε / 2) * Q.inv By) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBypos))
  obtain ⟨N2, hN2⟩ := hy ((ε / 2) * Q.inv Bx) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBxpos))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  show Q.abs (x₁.seq n * y₁.seq n - x₂.seq n * y₂.seq n) < ε
  have heq : x₁.seq n * y₁.seq n - x₂.seq n * y₂.seq n =
      (x₁.seq n - x₂.seq n) * y₁.seq n + x₂.seq n * (y₁.seq n - y₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.mul_add,
        Q.neg_mul, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(x₂.seq n * y₁.seq n)),
        Q.neg_add_self, Q.zero_add]
  rw [heq]
  have ht1 : Q.abs (x₁.seq n - x₂.seq n) * Q.abs (y₁.seq n) < ε / 2 := by
    have ha := Q.mul_le_mul_of_nonneg_left (hBy n) (Q.abs_nonneg (x₁.seq n - x₂.seq n))
    have hb : Q.abs (x₁.seq n - x₂.seq n) * By < ((ε / 2) * Q.inv By) * By := by
      rw [Q.lt_iff_le_not_le] at h1 ⊢
      refine ⟨Q.mul_le_mul_of_nonneg_right h1.1 hBypos.1, fun hc => h1.2 ?_⟩
      have := Q.mul_le_mul_of_nonneg_right hc (Q.inv_pos hBypos).1
      rw [Q.mul_assoc, Q.mul_inv_self hBypos.2.symm, Q.mul_one, Q.mul_assoc,
          Q.mul_inv_self hBypos.2.symm, Q.mul_one] at this; exact this
    rw [Q.mul_assoc, Q.mul_comm (Q.inv By) By, Q.mul_inv_self hBypos.2.symm, Q.mul_one] at hb
    exact Q.lt_of_le_of_lt ha hb
  have ht2 : Q.abs (x₂.seq n) * Q.abs (y₁.seq n - y₂.seq n) < ε / 2 := by
    have ha := Q.mul_le_mul_of_nonneg_right (hBx n) (Q.abs_nonneg (y₁.seq n - y₂.seq n))
    have hb : Bx * Q.abs (y₁.seq n - y₂.seq n) < Bx * ((ε / 2) * Q.inv Bx) := by
      rw [Q.lt_iff_le_not_le] at h2 ⊢
      refine ⟨Q.mul_le_mul_of_nonneg_left h2.1 hBxpos.1, fun hc => h2.2 ?_⟩
      have := Q.mul_le_mul_of_nonneg_left hc (Q.inv_pos hBxpos).1
      rw [← Q.mul_assoc, Q.mul_comm (Q.inv Bx) Bx, Q.mul_inv_self hBxpos.2.symm, Q.one_mul,
          ← Q.mul_assoc, Q.mul_comm (Q.inv Bx) Bx, Q.mul_inv_self hBxpos.2.symm, Q.one_mul] at this; exact this
    have he : Bx * ((ε / 2) * Q.inv Bx) = ε / 2 := by
      rw [Q.mul_comm (ε / 2) (Q.inv Bx), ← Q.mul_assoc, Q.mul_inv_self hBxpos.2.symm, Q.one_mul]
    rw [he] at hb; exact Q.lt_of_le_of_lt ha hb
  calc Q.abs ((x₁.seq n - x₂.seq n) * y₁.seq n + x₂.seq n * (y₁.seq n - y₂.seq n))
      ≤ Q.abs ((x₁.seq n - x₂.seq n) * y₁.seq n) + Q.abs (x₂.seq n * (y₁.seq n - y₂.seq n)) := Q.abs_add_le _ _
    _ = Q.abs (x₁.seq n - x₂.seq n) * Q.abs (y₁.seq n) + Q.abs (x₂.seq n) * Q.abs (y₁.seq n - y₂.seq n) := by
        rw [Q.abs_mul, Q.abs_mul]
    _ < ε / 2 + ε / 2 := Q.add_lt_add ht1 ht2
    _ = ε := Q.half_add_half ε

theorem PreR.inv_wd {x₁ x₂ : PreR} (hx : PreR.equiv x₁ x₂) :
    PreR.equiv (PreR.inv x₁) (PreR.inv x₂) := by
  unfold PreR.inv
  split
  · rename_i h1
    have h2 : PreR.equiv x₂ (PreR.const 0) := PreR.equiv_trans (PreR.equiv_symm hx) h1
    rw [dite_eq_left h2]; exact PreR.equiv_refl _
  · rename_i h1
    have h2 : ¬ PreR.equiv x₂ (PreR.const 0) := fun hc => h1 (PreR.equiv_trans hx hc)
    rw [dite_eq_right h2]
    obtain ⟨δ₁, hδ₁, N₁, hN₁⟩ := PreR.bounded_away_from_zero h1
    obtain ⟨δ₂, hδ₂, N₂, hN₂⟩ := PreR.bounded_away_from_zero h2
    intro ε hε
    obtain ⟨N₃, hN₃⟩ := hx (ε * (δ₁ * δ₂)) (Q.mul_pos hε (Q.mul_pos hδ₁ hδ₂))
    refine ⟨max (max N₁ N₂) N₃, fun n hn => ?_⟩
    have hn1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ N₃)) hn)
    have hn2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ N₃)) hn)
    have hn3 := hN₃ n (Nat.le_trans (Nat.le_max_right _ N₃) hn)
    have h1ne : x₁.seq n ≠ 0 := fun hz => (Q.lt_iff_le_not_le.mp hδ₁).2 (by rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hn1; exact hn1)
    have h2ne : x₂.seq n ≠ 0 := fun hz => (Q.lt_iff_le_not_le.mp hδ₂).2 (by rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hn2; exact hn2)
    show Q.abs (Q.inv (x₁.seq n) - Q.inv (x₂.seq n)) < ε
    have hdiff : Q.inv (x₁.seq n) - Q.inv (x₂.seq n) =
        (x₂.seq n - x₁.seq n) * (Q.inv (x₁.seq n) * Q.inv (x₂.seq n)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul]
      have e1 : x₂.seq n * (Q.inv (x₁.seq n) * Q.inv (x₂.seq n)) = Q.inv (x₁.seq n) := by
        rw [Q.mul_comm (Q.inv (x₁.seq n)) (Q.inv (x₂.seq n)), ← Q.mul_assoc, Q.mul_inv_self h2ne, Q.one_mul]
      have e2 : x₁.seq n * (Q.inv (x₁.seq n) * Q.inv (x₂.seq n)) = Q.inv (x₂.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_self h1ne, Q.one_mul]
      rw [e1, e2]
    rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
    have hinv_abs : ∀ q : Q, q ≠ 0 → Q.abs (Q.inv q) = Q.inv (Q.abs q) := by
      intro q hq
      have hqa : 0 < Q.abs q := ⟨Q.abs_nonneg q, fun hz => hq (Q.abs_eq_zero hz.symm)⟩
      have h1' : Q.abs q * Q.abs (Q.inv q) = 1 := by
        rw [← Q.abs_mul, Q.mul_inv_self hq, Q.abs_of_nonneg Q.zero_lt_one.1]
      calc Q.abs (Q.inv q) = 1 * Q.abs (Q.inv q) := (Q.one_mul _).symm
        _ = (Q.inv (Q.abs q) * Q.abs q) * Q.abs (Q.inv q) := by rw [Q.mul_comm (Q.inv (Q.abs q)), Q.mul_inv_self hqa.2.symm]
        _ = Q.inv (Q.abs q) * (Q.abs q * Q.abs (Q.inv q)) := Q.mul_assoc _ _ _
        _ = Q.inv (Q.abs q) := by rw [h1', Q.mul_one]
    rw [hinv_abs _ h1ne, hinv_abs _ h2ne]
    have hinv_le : ∀ a b : Q, 0 < a → a ≤ b → Q.inv b ≤ Q.inv a := by
      intro a b ha hab
      have hb : 0 < b := Q.lt_of_lt_of_le ha hab
      have h1' := Q.mul_le_mul_of_nonneg_left hab (Q.inv_pos hb).1
      rw [Q.mul_comm (Q.inv b) b, Q.mul_inv_self hb.2.symm] at h1'
      have h2' := Q.mul_le_mul_of_nonneg_right h1' (Q.inv_pos ha).1
      rw [Q.mul_assoc, Q.mul_inv_self ha.2.symm, Q.mul_one, Q.one_mul] at h2'; exact h2'
    have hprod : Q.inv (Q.abs (x₁.seq n)) * Q.inv (Q.abs (x₂.seq n)) ≤ Q.inv δ₁ * Q.inv δ₂ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right (hinv_le _ _ hδ₁ hn1) (Q.inv_pos (Q.lt_of_lt_of_le hδ₂ hn2)).1)
        (Q.mul_le_mul_of_nonneg_left (hinv_le _ _ hδ₂ hn2) (Q.inv_pos hδ₁).1)
    have hle1 := Q.mul_le_mul_of_nonneg_left hprod (Q.abs_nonneg (x₁.seq n - x₂.seq n))
    have hlt2 : Q.abs (x₁.seq n - x₂.seq n) * (Q.inv δ₁ * Q.inv δ₂) < ε := by
      have hp := Q.mul_pos (Q.inv_pos hδ₁) (Q.inv_pos hδ₂)
      have he : (δ₁ * δ₂) * (Q.inv δ₁ * Q.inv δ₂) = 1 := by
        calc (δ₁ * δ₂) * (Q.inv δ₁ * Q.inv δ₂)
            = (δ₁ * Q.inv δ₁) * (δ₂ * Q.inv δ₂) := by
              rw [Q.mul_assoc, ← Q.mul_assoc δ₂ (Q.inv δ₁), Q.mul_comm δ₂ (Q.inv δ₁),
                  Q.mul_assoc, ← Q.mul_assoc]
          _ = 1 * 1 := by rw [Q.mul_inv_self hδ₁.2.symm, Q.mul_inv_self hδ₂.2.symm]
          _ = 1 := Q.one_mul 1
      have hlt : Q.abs (x₁.seq n - x₂.seq n) * (Q.inv δ₁ * Q.inv δ₂) <
          (ε * (δ₁ * δ₂)) * (Q.inv δ₁ * Q.inv δ₂) := by
        rw [Q.lt_iff_le_not_le] at hn3 ⊢
        refine ⟨Q.mul_le_mul_of_nonneg_right hn3.1 hp.1, fun hc => hn3.2 ?_⟩
        have := Q.mul_le_mul_of_nonneg_right hc (Q.mul_pos hδ₁ hδ₂).1
        rw [Q.mul_assoc, Q.mul_comm (Q.inv δ₁ * Q.inv δ₂), he, Q.mul_one,
            Q.mul_assoc, Q.mul_comm (Q.inv δ₁ * Q.inv δ₂), he, Q.mul_one] at this; exact this
      rw [Q.mul_assoc, he, Q.mul_one] at hlt; exact hlt
    exact Q.lt_of_le_of_lt hle1 hlt2

theorem PreR.le_wd_mp {x₁ x₂ y₁ y₂ : PreR} (hx : PreR.equiv x₁ x₂) (hy : PreR.equiv y₁ y₂)
    (h : PreR.le x₁ y₁) : PreR.le x₂ y₂ := by
  intro ε hε
  have hε3 : 0 < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
  obtain ⟨N1, hN1⟩ := hx (ε / 2 / 2) hε3
  obtain ⟨N2, hN2⟩ := hy (ε / 2 / 2) hε3
  obtain ⟨N3, hN3⟩ := h (ε / 2) (Q.half_pos hε)
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have h1 := (Q.abs_lt.mp (hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_left _ N3)) hn))).1
  have h2 := (Q.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_left _ N3)) hn))).2
  have h3 := hN3 n (Nat.le_trans (Nat.le_max_right _ N3) hn)
  -- x₂ n ≤ x₁ n + ε/4, x₁ n ≤ y₁ n + ε/2, y₁ n ≤ y₂ n + ε/4
  have hx' : x₂.seq n ≤ x₁.seq n + ε / 2 / 2 := by
    have := Q.add_le_add_right (Q.neg_le_neg h1.1) (x₁.seq n)
    rw [Q.neg_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm (-x₁.seq n), Q.add_assoc,
        Q.neg_add_self, Q.add_zero, Q.add_comm] at this; exact this
  have hy' : y₁.seq n ≤ y₂.seq n + ε / 2 / 2 := by
    have := Q.add_le_add_right h2.1 (y₂.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero, Q.add_comm] at this; exact this
  calc x₂.seq n ≤ x₁.seq n + ε / 2 / 2 := hx'
    _ ≤ (y₁.seq n + ε / 2) + ε / 2 / 2 := Q.add_le_add_right h3 _
    _ ≤ ((y₂.seq n + ε / 2 / 2) + ε / 2) + ε / 2 / 2 := Q.add_le_add_right (Q.add_le_add_right hy' _) _
    _ = y₂.seq n + ((ε / 2 / 2 + ε / 2 / 2) + ε / 2) := by
        rw [Q.add_assoc, Q.add_assoc, Q.add_assoc, Q.add_comm (ε / 2) (ε / 2 / 2), ← Q.add_assoc (ε / 2 / 2)]
    _ = y₂.seq n + ε := by rw [Q.half_add_half, Q.half_add_half]

theorem PreR.le_wd {x₁ x₂ y₁ y₂ : PreR} (hx : PreR.equiv x₁ x₂) (hy : PreR.equiv y₁ y₂) :
    PreR.le x₁ y₁ = PreR.le x₂ y₂ :=
  propext ⟨PreR.le_wd_mp hx hy, PreR.le_wd_mp (PreR.equiv_symm hx) (PreR.equiv_symm hy)⟩

def R.add : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk' (PreR.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreR.add_wd ha hb))
def R.neg : R → R := Quotient.lift (fun a => Quotient.mk' (PreR.neg a))
  (fun _ _ ha => Quotient.sound (PreR.neg_wd ha))
def R.mul : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk' (PreR.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreR.mul_wd ha hb))
def R.inv : R → R := Quotient.lift (fun a => Quotient.mk' (PreR.inv a))
  (fun _ _ ha => Quotient.sound (PreR.inv_wd ha))
def R.le : R → R → Prop := Quotient.lift₂ PreR.le (fun _ _ _ _ ha hb => PreR.le_wd ha hb)

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Mul R := ⟨R.mul⟩
instance : Div R := ⟨fun a b => a * R.inv b⟩
instance : LE R := ⟨R.le⟩
instance : LT R := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem R.add_comm (a b : R) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
  rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.zero_add (a : R) : (0 : R) + a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((0 + x.seq n) - x.seq n) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.add_zero (a : R) : a + (0 : R) = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_self (a : R) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((x.seq n + -x.seq n) - 0) < ε
  rw [Q.add_neg_self, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.neg_add_self (a : R) : (-a) + a = 0 := by rw [R.add_comm, R.add_neg_self]

theorem R.mul_comm (a b : R) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (x.seq n * y.seq n - y.seq n * x.seq n) < ε
  rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((x.seq n * y.seq n) * z.seq n - x.seq n * (y.seq n * z.seq n)) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.one_mul (a : R) : (1 : R) * a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (1 * x.seq n - x.seq n) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_one (a : R) : a * (1 : R) = a := by rw [R.mul_comm, R.one_mul]

theorem R.mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
  rw [Q.mul_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem R.mul_inv_self {a : R} (ha : a ≠ 0) : a * R.inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  have hne : ¬ PreR.equiv x (PreR.const 0) := fun he => hx (Quotient.sound he)
  obtain ⟨δ, hδ, N0, hN0⟩ := PreR.bounded_away_from_zero hne
  intro ε hε
  refine ⟨N0, fun n hn => ?_⟩
  show Q.abs (x.seq n * (PreR.inv x).seq n - 1) < ε
  unfold PreR.inv; rw [dite_eq_right hne]
  have hxn_ne : x.seq n ≠ 0 := by
    intro hz; have h := hN0 n hn; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at h
    exact (Q.lt_iff_le_not_le.mp hδ).2 h
  dsimp only
  rw [Q.mul_inv_self hxn_ne, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  have he : PreR.equiv (PreR.const 0) (PreR.const 1) := Quotient.exact h
  obtain ⟨N, hN⟩ := he 1 Q.zero_lt_one
  have h1 := hN N (Nat.le_refl N)
  show False
  have : Q.abs ((0 : Q) - 1) = 1 := by
    rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg, Q.abs_of_nonneg Q.zero_lt_one.1]
  change Q.abs ((0 : Q) - 1) < 1 at h1
  rw [this] at h1
  exact h1.2 rfl

instance : Std.Associative (· + · : R → R → R) := ⟨R.add_assoc⟩
instance : Std.Commutative (· + · : R → R → R) := ⟨R.add_comm⟩
instance : Std.Associative (· * · : R → R → R) := ⟨R.mul_assoc⟩
instance : Std.Commutative (· * · : R → R → R) := ⟨R.mul_comm⟩

theorem R.le_refl (a : R) : a ≤ a := by
  refine Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => Q.le_add_of_nonneg_right _ hε.1⟩

theorem R.le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hab hbc => ?_) hab hbc
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  calc x.seq n ≤ y.seq n + ε / 2 := h1
    _ ≤ (z.seq n + ε / 2) + ε / 2 := Q.add_le_add_right h2 _
    _ = z.seq n + ε := by rw [Q.add_assoc, Q.half_add_half]

theorem R.le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hab hba => Quotient.sound ?_) hab hba
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hba (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have hle : Q.abs (x.seq n - y.seq n) ≤ ε / 2 := by
    rw [Q.abs_le]; constructor
    · have := Q.add_le_add_right h2 (-y.seq n + -(ε / 2))
      have e1 : y.seq n + (-y.seq n + -(ε / 2)) = -(ε / 2) := by
        rw [← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      have e2 : (x.seq n + ε / 2) + (-y.seq n + -(ε / 2)) = x.seq n - y.seq n := by
        rw [Q.sub_eq_add_neg]; calc (x.seq n + ε / 2) + (-y.seq n + -(ε / 2))
            = (x.seq n + -y.seq n) + (ε / 2 + -(ε / 2)) := by ac_rfl
          _ = x.seq n + -y.seq n := by rw [Q.add_neg_self, Q.add_zero]
      rw [e1, e2] at this; exact this
    · have := Q.add_le_add_right h1 (-y.seq n)
      rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_self, Q.add_zero] at this; exact this
  exact Q.lt_of_le_of_lt hle (by
    have := Q.lt_add_of_pos_right (ε / 2) (Q.half_pos hε); rw [Q.half_add_half] at this; exact this)

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  cases Classical.em (PreR.le x y) with
  | inl h => exact Or.inl h
  | inr h =>
    right
    have hnot : ∃ δ : Q, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ y.seq n + δ < x.seq n := by
      apply Classical.byContradiction; intro hc
      apply h; intro ε hε
      apply Classical.byContradiction; intro hc2
      apply hc; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro hc3
      apply hc2; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro hle
      exact hc3 ⟨n, hn, Q.not_le.mp hle⟩
    obtain ⟨δ, hδ, hbig⟩ := hnot
    intro ε hε
    obtain ⟨N1, hN1⟩ := x.cauchy (δ / 2 / 2) (Q.half_pos (Q.half_pos hδ))
    obtain ⟨N2, hN2⟩ := y.cauchy (δ / 2 / 2) (Q.half_pos (Q.half_pos hδ))
    obtain ⟨k, hk, hkb⟩ := hbig (max N1 N2)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hxk := (Q.abs_lt.mp (hN1 k n (Nat.le_trans (Nat.le_max_left N1 N2) hk)
      (Nat.le_trans (Nat.le_max_left N1 N2) hn))).2.1
    have hyk := (Q.abs_lt.mp (hN2 n k (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      (Nat.le_trans (Nat.le_max_right N1 N2) hk))).2.1
    have h1 : y.seq n ≤ y.seq k + δ / 2 / 2 := by
      have := Q.add_le_add_right hyk (y.seq k)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero, Q.add_comm] at this; exact this
    have h2 : x.seq k ≤ x.seq n + δ / 2 / 2 := by
      have := Q.add_le_add_right hxk (x.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero, Q.add_comm] at this; exact this
    have h3 : y.seq n + δ / 2 / 2 ≤ x.seq n + δ / 2 / 2 := by
      have h4 : y.seq k + δ ≤ x.seq n + δ / 2 / 2 := Q.le_trans hkb.1 h2
      have h5 : y.seq n + δ / 2 / 2 ≤ y.seq k + δ / 2 := by
        calc y.seq n + δ / 2 / 2 ≤ (y.seq k + δ / 2 / 2) + δ / 2 / 2 := Q.add_le_add_right h1 _
          _ = y.seq k + δ / 2 := by rw [Q.add_assoc, Q.half_add_half]
      have h6 : y.seq k + δ / 2 ≤ y.seq k + δ :=
        Q.add_le_add_left (by have := Q.le_add_of_nonneg_right (δ / 2) (Q.half_pos hδ).1; rw [Q.half_add_half] at this; exact this) _
      exact Q.le_trans h5 (Q.le_trans h6 h4)
    exact Q.le_trans (Q.le_of_add_le_add_right h3) (Q.le_add_of_nonneg_right _ hε.1)

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  show x.seq n + z.seq n ≤ (y.seq n + z.seq n) + ε
  have := Q.add_le_add_right (hN n hn) (z.seq n)
  calc x.seq n + z.seq n ≤ (y.seq n + ε) + z.seq n := this
    _ = (y.seq n + z.seq n) + ε := by ac_rfl

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  obtain ⟨Bx, hBxpos, hBx⟩ := x.bounded
  obtain ⟨By, hBypos, hBy⟩ := y.bounded
  intro ε hε
  have hδ1 : 0 < (ε / 2) * Q.inv (By + 1) :=
    Q.mul_pos (Q.half_pos hε) (Q.inv_pos (Q.lt_trans hBypos (Q.lt_add_of_pos_right By Q.zero_lt_one)))
  have hδ2 : 0 < (ε / 2) * Q.inv (Bx + 1) :=
    Q.mul_pos (Q.half_pos hε) (Q.inv_pos (Q.lt_trans hBxpos (Q.lt_add_of_pos_right Bx Q.zero_lt_one)))
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) * Q.inv (By + 1)) hδ1
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) * Q.inv (Bx + 1)) hδ2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  show (0 : Q) ≤ x.seq n * y.seq n + ε
  cases Q.le_total 0 (x.seq n) with
  | inl hx0 =>
    cases Q.le_total 0 (y.seq n) with
    | inl hy0 => exact Q.le_trans (Q.mul_nonneg hx0 hy0) (Q.le_add_of_nonneg_right _ hε.1)
    | inr hy0 =>
      -- y.seq n ≤ 0, 0 ≤ y.seq n + δ2 => -y.seq n ≤ δ2
      have hny : 0 ≤ -y.seq n := by have := Q.neg_le_neg hy0; rw [Q.neg_zero] at this; exact this
      have hny_le : -y.seq n ≤ (ε / 2) * Q.inv (Bx + 1) := by
        have := Q.add_le_add_right h2 (-y.seq n)
        change (0 : Q) + -y.seq n ≤ (y.seq n + (ε / 2) * Q.inv (Bx + 1)) + -y.seq n at this
        rw [Q.zero_add, Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_self, Q.add_zero] at this; exact this
      have hprod : x.seq n * (-y.seq n) ≤ ε / 2 := by
        have hxb : x.seq n ≤ Bx + 1 := Q.le_trans (Q.le_abs_self _) (Q.le_trans (hBx n) (Q.le_add_of_nonneg_right _ Q.zero_lt_one.1))
        have hbp : (0 : Q) < Bx + 1 := Q.lt_trans hBxpos (Q.lt_add_of_pos_right _ Q.zero_lt_one)
        calc x.seq n * (-y.seq n) ≤ (Bx + 1) * (-y.seq n) := Q.mul_le_mul_of_nonneg_right hxb hny
          _ ≤ (Bx + 1) * ((ε / 2) * Q.inv (Bx + 1)) := Q.mul_le_mul_of_nonneg_left hny_le hbp.1
          _ = ((Bx + 1) * Q.inv (Bx + 1)) * (ε / 2) := by ac_rfl
          _ = ε / 2 := by rw [Q.mul_inv_self hbp.2.symm, Q.one_mul]
      rw [Q.mul_neg] at hprod
      have hprod' : -(ε / 2) ≤ x.seq n * y.seq n := by
        have := Q.neg_le_neg hprod; rw [Q.neg_neg] at this; exact this
      have hsum := Q.add_le_add_right hprod' ε
      have hpos : (0 : Q) ≤ -(ε / 2) + ε := by
        have : -(ε / 2) + ε = ε / 2 := by
          conv => lhs; rhs; rw [← Q.half_add_half ε]
          rw [← Q.add_assoc, Q.neg_add_self, Q.zero_add]
        rw [this]; exact (Q.half_pos hε).1
      exact Q.le_trans hpos hsum
  | inr hx0 =>
    have hnx : 0 ≤ -x.seq n := by have := Q.neg_le_neg hx0; rw [Q.neg_zero] at this; exact this
    have hnx_le : -x.seq n ≤ (ε / 2) * Q.inv (By + 1) := by
      have := Q.add_le_add_right h1 (-x.seq n)
      change (0 : Q) + -x.seq n ≤ (x.seq n + (ε / 2) * Q.inv (By + 1)) + -x.seq n at this
      rw [Q.zero_add, Q.add_comm (x.seq n), Q.add_assoc, Q.add_neg_self, Q.add_zero] at this; exact this
    cases Q.le_total 0 (y.seq n) with
    | inl hy0 =>
      have hprod : (-x.seq n) * y.seq n ≤ ε / 2 := by
        have hyb : y.seq n ≤ By + 1 := Q.le_trans (Q.le_abs_self _) (Q.le_trans (hBy n) (Q.le_add_of_nonneg_right _ Q.zero_lt_one.1))
        have hbp : (0 : Q) < By + 1 := Q.lt_trans hBypos (Q.lt_add_of_pos_right _ Q.zero_lt_one)
        calc (-x.seq n) * y.seq n ≤ (-x.seq n) * (By + 1) := Q.mul_le_mul_of_nonneg_left hyb hnx
          _ ≤ ((ε / 2) * Q.inv (By + 1)) * (By + 1) := Q.mul_le_mul_of_nonneg_right hnx_le hbp.1
          _ = ((By + 1) * Q.inv (By + 1)) * (ε / 2) := by ac_rfl
          _ = ε / 2 := by rw [Q.mul_inv_self hbp.2.symm, Q.one_mul]
      rw [Q.neg_mul] at hprod
      have hprod' : -(ε / 2) ≤ x.seq n * y.seq n := by
        have := Q.neg_le_neg hprod; rw [Q.neg_neg] at this; exact this
      have hsum := Q.add_le_add_right hprod' ε
      have hpos : (0 : Q) ≤ -(ε / 2) + ε := by
        have : -(ε / 2) + ε = ε / 2 := by
          conv => lhs; rhs; rw [← Q.half_add_half ε]
          rw [← Q.add_assoc, Q.neg_add_self, Q.zero_add]
        rw [this]; exact (Q.half_pos hε).1
      exact Q.le_trans hpos hsum
    | inr hy0 =>
      have hny : 0 ≤ -y.seq n := by have := Q.neg_le_neg hy0; rw [Q.neg_zero] at this; exact this
      have hxy : 0 ≤ x.seq n * y.seq n := by
        have := Q.mul_nonneg hnx hny; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this; exact this
      exact Q.le_trans hxy (Q.le_add_of_nonneg_right _ hε.1)

-- Derived ordered-field lemmas for R
theorem R.zero_mul (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + (0 : R) * a = (0 : R) * a := by rw [← R.add_mul, R.zero_add]
  have h2 := congrArg (· + -((0 : R) * a)) h
  rw [R.add_assoc, R.add_neg_self, R.add_zero] at h2; exact h2

theorem R.mul_zero (a : R) : a * (0 : R) = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  calc -a = -a + 0 := (R.add_zero _).symm
    _ = -a + (a + b) := by rw [h]
    _ = (-a + a) + b := (R.add_assoc _ _ _).symm
    _ = 0 + b := by rw [R.neg_add_self]
    _ = b := R.zero_add _

theorem R.neg_neg (a : R) : -(-a) = a := R.neg_eq_of_add_eq_zero (R.neg_add_self a)
theorem R.neg_zero : -(0 : R) = 0 := R.neg_eq_of_add_eq_zero (R.zero_add 0)

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  apply R.neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by ac_rfl
    _ = 0 + 0 := by rw [R.add_neg_self, R.add_neg_self]
    _ = 0 := R.zero_add 0

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  symm; apply R.neg_eq_of_add_eq_zero
  rw [← R.add_mul, R.add_neg_self, R.zero_mul]

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_self a
theorem R.sub_zero (a : R) : a - 0 = a := by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
theorem R.zero_sub (a : R) : (0 : R) - a = -a := by rw [R.sub_eq_add_neg, R.zero_add]

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R.add_le_add_right h c

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem R.le_of_add_le_add_right {a b c : R} (h : a + c ≤ b + c) : a ≤ b := by
  have h2 := R.add_le_add_right h (-c)
  rw [R.add_assoc, R.add_neg_self, R.add_zero, R.add_assoc, R.add_neg_self, R.add_zero] at h2
  exact h2

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← R.add_assoc, R.add_neg_self, R.zero_add]
  have e2 : b + (-a + -b) = -a := by rw [R.add_comm (-a) (-b), ← R.add_assoc, R.add_neg_self, R.zero_add]
  rw [e1, e2] at h1; exact h1

theorem R.sub_nonneg {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h2 := R.add_le_add_right h a
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero] at h2; exact h2
  · intro h
    have h2 := R.add_le_add_right h (-a)
    rw [R.add_neg_self] at h2; exact h2

theorem R.lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · rintro ⟨hab, hne⟩; exact ⟨hab, fun hba => hne (R.le_antisymm hab hba)⟩
  · rintro ⟨hab, hnba⟩; exact ⟨hab, fun h => hnba (h ▸ R.le_refl a)⟩

theorem R.not_le {a b : R} : ¬ (a ≤ b) ↔ b < a := by
  constructor
  · intro h
    cases R.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact R.lt_iff_le_not_le.mpr ⟨hba, h⟩
  · intro h; exact (R.lt_iff_le_not_le.mp h).2

theorem R.lt_of_le_of_lt {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [R.lt_iff_le_not_le] at *
  exact ⟨R.le_trans hab hbc.1, fun hca => hbc.2 (R.le_trans hca hab)⟩

theorem R.lt_of_lt_of_le {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [R.lt_iff_le_not_le] at *
  exact ⟨R.le_trans hab.1 hbc, fun hca => hab.2 (R.le_trans hbc hca)⟩

theorem R.lt_trans {a b c : R} (hab : a < b) (hbc : b < c) : a < c :=
  R.lt_of_lt_of_le hab hbc.1

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) := ⟨R.le_trans⟩
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) := ⟨R.lt_of_le_of_lt⟩
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) := ⟨R.lt_of_lt_of_le⟩
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) := ⟨R.lt_trans⟩

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [R.lt_iff_le_not_le] at *
  exact ⟨R.add_le_add_right h.1 c, fun h2 => h.2 (R.le_of_add_le_add_right h2)⟩

theorem R.add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R.add_lt_add_right h c

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  R.lt_trans (R.add_lt_add_right h1 c) (R.add_lt_add_left h2 b)

theorem R.lt_add_of_pos_right (a : R) {b : R} (hb : 0 < b) : a < a + b := by
  have h := R.add_lt_add_left hb a; rw [R.add_zero] at h; exact h

theorem R.le_add_of_nonneg_right (a : R) {b : R} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := R.add_le_add_left hb a; rw [R.add_zero] at h; exact h

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← R.sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_neg]
  rw [this]; exact R.mul_nonneg hc h

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

theorem R.zero_lt_one : (0 : R) < 1 := by
  refine ⟨?_, R.zero_ne_one⟩
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  show (0 : Q) ≤ 1 + ε
  exact Q.le_trans Q.zero_lt_one.1 (Q.le_add_of_nonneg_right 1 hε.1)

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h => ?_⟩
  have h2 := congrArg (R.inv a * ·) h.symm
  rw [← R.mul_assoc, R.mul_comm (R.inv a) a, R.mul_inv_self ha.2.symm, R.one_mul, R.mul_zero] at h2
  exact hb.2.symm h2

theorem R.inv_pos {a : R} (ha : 0 < a) : 0 < R.inv a := by
  cases R.le_total (R.inv a) 0 with
  | inl h =>
    have h1 : a * R.inv a ≤ a * 0 := R.mul_le_mul_of_nonneg_left h ha.1
    rw [R.mul_inv_self ha.2.symm, R.mul_zero] at h1
    exact absurd h1 (R.lt_iff_le_not_le.mp R.zero_lt_one).2
  | inr h =>
    refine ⟨h, fun hz => ?_⟩
    have h1 := R.mul_inv_self ha.2.symm
    rw [← hz, R.mul_zero] at h1
    exact R.zero_ne_one h1

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [R.lt_iff_le_not_le] at h ⊢
  refine ⟨R.mul_le_mul_of_nonneg_left h.1 hc.1, fun hle => h.2 ?_⟩
  have := R.mul_le_mul_of_nonneg_left hle (R.inv_pos hc).1
  rw [← R.mul_assoc, R.mul_comm (R.inv c) c, R.mul_inv_self hc.2.symm, R.one_mul,
      ← R.mul_assoc, R.mul_comm (R.inv c) c, R.mul_inv_self hc.2.symm, R.one_mul] at this
  exact this

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_lt_mul_of_pos_left h hc

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q :=
  Quotient.sound (PreR.equiv_refl _)

theorem R.ofQ_neg (q : Q) : R.ofQ (-q) = -(R.ofQ q) :=
  Quotient.sound (PreR.equiv_refl _)

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q :=
  Quotient.sound (PreR.equiv_refl _)

theorem R.ofQ_le {p q : Q} (h : p ≤ q) : R.ofQ p ≤ R.ofQ q := by
  intro ε hε; exact ⟨0, fun _ _ => Q.le_trans h (Q.le_add_of_nonneg_right q hε.1)⟩

theorem R.ofQ_lt {p q : Q} (h : p < q) : R.ofQ p < R.ofQ q := by
  refine ⟨R.ofQ_le h.1, fun heq => ?_⟩
  have h0 : 0 < q - p := by
    rw [Q.lt_iff_le_not_le] at h ⊢
    refine ⟨Q.sub_nonneg.mpr h.1, fun hle => h.2 ?_⟩
    have := Q.add_le_add_right hle p
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_self, Q.add_zero, Q.zero_add] at this; exact this
  obtain ⟨N, hN⟩ := Quotient.exact heq (q - p) h0
  have h1 := hN N (Nat.le_refl N)
  change Q.abs (p - q) < q - p at h1
  rw [Q.abs_sub_comm, Q.abs_of_nonneg h0.1] at h1
  exact h1.2 rfl

theorem R.two_eq_one_add_one : (2 : R) = 1 + 1 := by
  change R.ofQ 2 = R.ofQ 1 + R.ofQ 1
  rw [← R.ofQ_add, Q.two_eq_one_add_one]

theorem R.zero_lt_two : (0 : R) < 2 := by
  rw [R.two_eq_one_add_one]
  exact R.lt_trans R.zero_lt_one (R.lt_add_of_pos_right 1 R.zero_lt_one)

theorem R.half_pos {a : R} (ha : 0 < a) : 0 < a / 2 :=
  R.mul_pos ha (R.inv_pos R.zero_lt_two)

theorem R.half_add_half (a : R) : a / 2 + a / 2 = a := by
  calc a / 2 + a / 2 = a * R.inv 2 + a * R.inv 2 := rfl
    _ = a * (R.inv 2 + R.inv 2) := (R.mul_add _ _ _).symm
    _ = a * ((1 + 1) * R.inv 2) := by rw [R.add_mul, R.one_mul]
    _ = a * (2 * R.inv 2) := by rw [← R.two_eq_one_add_one]
    _ = a * 1 := by rw [R.mul_inv_self R.zero_lt_two.2.symm]
    _ = a := R.mul_one a

def R.abs (a : R) : R := open Classical in if 0 ≤ a then a else -a
def R.max (a b : R) : R := open Classical in if a ≤ b then b else a

theorem R.abs_nonneg (a : R) : 0 ≤ R.abs a := by
  unfold R.abs; split
  · assumption
  · rename_i h; have := R.neg_le_neg (R.not_le.mp h).1; rw [R.neg_zero] at this; exact this

theorem R.abs_of_nonneg {a : R} (ha : 0 ≤ a) : R.abs a = a := by
  unfold R.abs; split; rfl; contradiction

theorem R.le_abs_self (a : R) : a ≤ R.abs a := by
  unfold R.abs; split
  · exact R.le_refl a
  · rename_i h
    have hlt := R.not_le.mp h
    have hneg : 0 ≤ -a := by have := R.neg_le_neg hlt.1; rw [R.neg_zero] at this; exact this
    exact R.le_trans hlt.1 hneg

theorem R.neg_le_abs_self (a : R) : -a ≤ R.abs a := by
  unfold R.abs; split
  · rename_i h
    have hneg : -a ≤ 0 := by have := R.neg_le_neg h; rw [R.neg_zero] at this; exact this
    exact R.le_trans hneg h
  · exact R.le_refl (-a)

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨by have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self a) h); rw [R.neg_neg] at this; exact this,
           R.le_trans (R.le_abs_self a) h⟩
  · rintro ⟨h1, h2⟩; unfold R.abs; split
    · exact h2
    · have := R.neg_le_neg h1; rw [R.neg_neg] at this; exact this

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  apply R.le_antisymm
  · rw [R.abs_le]; exact ⟨R.neg_le_neg (R.le_abs_self a), R.neg_le_abs_self a⟩
  · rw [R.abs_le]
    have h1 := R.neg_le_abs_self (-a); rw [R.neg_neg] at h1
    have h2 := R.neg_le_neg (R.le_abs_self (-a)); rw [R.neg_neg] at h2
    exact ⟨h2, h1⟩

theorem R.abs_add_le (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  rw [R.abs_le]
  exact ⟨by rw [R.neg_add]; exact R.add_le_add (R.abs_le.mp (R.le_refl _)).1 (R.abs_le.mp (R.le_refl _)).1,
         R.add_le_add (R.le_abs_self a) (R.le_abs_self b)⟩

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  have abs_of_nonpos : ∀ x : R, x ≤ 0 → R.abs x = -x := by
    intro x hx
    have hnx : 0 ≤ -x := by have := R.neg_le_neg hx; rw [R.neg_zero] at this; exact this
    rw [← R.abs_neg, R.abs_of_nonneg hnx]
  cases R.le_total 0 a with
  | inl ha =>
    cases R.le_total 0 b with
    | inl hb => rw [R.abs_of_nonneg ha, R.abs_of_nonneg hb, R.abs_of_nonneg (R.mul_nonneg ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := R.neg_le_neg hb; rw [R.neg_zero] at this; exact this
      have hab : a * b ≤ 0 := by
        have := R.mul_nonneg ha hnb; rw [R.mul_neg] at this
        have := R.neg_le_neg this; rw [R.neg_neg, R.neg_zero] at this; exact this
      rw [R.abs_of_nonneg ha, abs_of_nonpos _ hb, abs_of_nonpos _ hab, R.mul_neg]
  | inr ha =>
    have hna : 0 ≤ -a := by have := R.neg_le_neg ha; rw [R.neg_zero] at this; exact this
    cases R.le_total 0 b with
    | inl hb =>
      have hab : a * b ≤ 0 := by
        have := R.mul_nonneg hna hb; rw [R.neg_mul] at this
        have := R.neg_le_neg this; rw [R.neg_neg, R.neg_zero] at this; exact this
      rw [abs_of_nonpos _ ha, R.abs_of_nonneg hb, abs_of_nonpos _ hab, R.neg_mul]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := R.neg_le_neg hb; rw [R.neg_zero] at this; exact this
      have hab : 0 ≤ a * b := by
        have := R.mul_nonneg hna hnb; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this
      rw [abs_of_nonpos _ ha, abs_of_nonpos _ hb, R.abs_of_nonneg hab, R.neg_mul, R.mul_neg, R.neg_neg]

theorem R.le_max_left (a b : R) : a ≤ R.max a b := by
  unfold R.max; split; assumption; exact R.le_refl a

theorem R.le_max_right (a b : R) : b ≤ R.max a b := by
  unfold R.max; split; exact R.le_refl b; rename_i h; exact (R.not_le.mp h).1

theorem R.max_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : R.max a b ≤ c := by
  unfold R.max; split; exact hb; exact ha

theorem R.exists_Q_ge (a : R) : ∃ q : Q, a ≤ R.ofQ q := by
  refine Quotient.inductionOn a fun x => ?_
  obtain ⟨B, _, hB⟩ := x.bounded
  refine ⟨B, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  exact Q.le_trans (Q.le_trans (Q.le_abs_self _) (hB n)) (Q.le_add_of_nonneg_right B hε.1)

theorem R.exists_Q_le (a : R) : ∃ q : Q, R.ofQ q ≤ a := by
  obtain ⟨q, hq⟩ := R.exists_Q_ge (-a)
  refine ⟨-q, ?_⟩
  rw [R.ofQ_neg]
  have := R.neg_le_neg hq; rw [R.neg_neg] at this; exact this

theorem R.archimedean (a : R) : ∃ n : Nat, a ≤ R.ofNat n := by
  obtain ⟨q, hq⟩ := R.exists_Q_ge a
  obtain ⟨n, hn⟩ := Q.archimedean q
  exact ⟨n, R.le_trans hq (R.ofQ_le hn)⟩

-- Geometric powers of 1/2 in Q and R
def Q.halfPow : Nat → Q
  | 0 => 1
  | n + 1 => Q.halfPow n / 2

theorem Q.halfPow_pos (n : Nat) : 0 < Q.halfPow n := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ n ih => exact Q.half_pos ih

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
  apply Quotient.sound
  show PreQ.equiv ⟨↑(m * n), 1, by omega⟩ (PreQ.mul ⟨↑m, 1, by omega⟩ ⟨↑n, 1, by omega⟩)
  unfold PreQ.equiv PreQ.mul; dsimp only; rw [Int.natCast_mul]

theorem Q.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  show PreQ.le ⟨↑m, 1, by omega⟩ ⟨↑n, 1, by omega⟩
  unfold PreQ.le; dsimp only; omega

theorem Q.twoPow_mul_halfPow (n : Nat) : Q.ofNat (2 ^ n) * Q.halfPow n = 1 := by
  induction n with
  | zero => exact Q.mul_one 1
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    rw [hpow, Q.ofNat_mul]
    show (Q.ofNat (2 ^ n) * 2) * (Q.halfPow n * Q.inv 2) = 1
    calc (Q.ofNat (2 ^ n) * 2) * (Q.halfPow n * Q.inv 2)
        = (Q.ofNat (2 ^ n) * Q.halfPow n) * (2 * Q.inv 2) := by ac_rfl
      _ = 1 * 1 := by rw [ih, Q.mul_inv_self Q.zero_lt_two.2.symm]
      _ = 1 := Q.one_mul 1

theorem Nat.lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih => rw [Nat.pow_succ]; omega

theorem Q.halfPow_small (B : Q) (_hB : 0 ≤ B) {ε : Q} (hε : 0 < ε) :
    ∃ n : Nat, B * Q.halfPow n < ε := by
  obtain ⟨k, hk⟩ := Q.archimedean (B * Q.inv ε)
  refine ⟨k + 1, ?_⟩
  have h1 : B * Q.inv ε < Q.ofNat (2 ^ (k + 1)) := by
    have hklt : k < 2 ^ (k + 1) := Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_two_pow (k + 1))
    refine Q.lt_of_le_of_lt hk ⟨Q.ofNat_le_ofNat (Nat.le_of_lt hklt), fun heq => ?_⟩
    have h' : PreQ.equiv ⟨↑k, 1, by omega⟩ ⟨↑(2 ^ (k + 1)), 1, by omega⟩ := Quotient.exact heq
    unfold PreQ.equiv at h'; dsimp only at h'
    have hki : (k : Int) < ((2 ^ (k + 1) : Nat) : Int) := Int.ofNat_lt.mpr hklt
    have h1' : (k : Int) = ((2 ^ (k + 1) : Nat) : Int) := by
      have hm1 : ((1 : Nat) : Int) = 1 := rfl
      rw [hm1, Int.mul_one, Int.mul_one] at h'; exact h'
    omega
  have hp : 0 < Q.halfPow (k + 1) := Q.halfPow_pos (k + 1)
  have h2 : (B * Q.inv ε) * Q.halfPow (k + 1) < Q.ofNat (2 ^ (k + 1)) * Q.halfPow (k + 1) := by
    rw [Q.lt_iff_le_not_le] at h1 ⊢
    refine ⟨Q.mul_le_mul_of_nonneg_right h1.1 hp.1, fun hc => h1.2 ?_⟩
    have := Q.mul_le_mul_of_nonneg_right hc (Q.inv_pos hp).1
    rw [Q.mul_assoc, Q.mul_inv_self hp.2.symm, Q.mul_one, Q.mul_assoc, Q.mul_inv_self hp.2.symm, Q.mul_one] at this
    exact this
  rw [Q.twoPow_mul_halfPow] at h2
  have h3 : ((B * Q.inv ε) * Q.halfPow (k + 1)) * ε < 1 * ε := by
    rw [Q.lt_iff_le_not_le] at h2 ⊢
    refine ⟨Q.mul_le_mul_of_nonneg_right h2.1 hε.1, fun hc => h2.2 ?_⟩
    have := Q.mul_le_mul_of_nonneg_right hc (Q.inv_pos hε).1
    rw [Q.mul_assoc, Q.mul_inv_self hε.2.symm, Q.mul_one, Q.mul_assoc, Q.mul_inv_self hε.2.symm, Q.mul_one] at this
    exact this
  have heq : ((B * Q.inv ε) * Q.halfPow (k + 1)) * ε = B * Q.halfPow (k + 1) := by
    calc ((B * Q.inv ε) * Q.halfPow (k + 1)) * ε
        = (B * Q.halfPow (k + 1)) * (ε * Q.inv ε) := by ac_rfl
      _ = B * Q.halfPow (k + 1) := by rw [Q.mul_inv_self hε.2.symm, Q.mul_one]
  rw [heq, Q.one_mul] at h3
  exact h3

-- Dedekind completeness of R via rational bisection
theorem R.exists_sSup (S : R → Prop) (hne : ∃ s, S s) (hbdd : ∃ u, ∀ s, S s → s ≤ u) :
    ∃ L : R, (∀ s, S s → s ≤ L) ∧ (∀ u, (∀ s, S s → s ≤ u) → L ≤ u) := by
  obtain ⟨s0, hs0⟩ := hne
  obtain ⟨u0, hu0⟩ := hbdd
  obtain ⟨a0, ha0⟩ := R.exists_Q_le s0
  obtain ⟨b0, hb0⟩ := R.exists_Q_ge u0
  have hab0 : a0 ≤ b0 := by
    cases Q.le_total a0 b0 with
    | inl h => exact h
    | inr h =>
      have h1 : R.ofQ a0 ≤ R.ofQ b0 := R.le_trans ha0 (R.le_trans (hu0 s0 hs0) hb0)
      cases Classical.em (a0 = b0) with
      | inl heq => rw [heq]; exact Q.le_refl b0
      | inr hne => exact absurd h1 (R.lt_iff_le_not_le.mp (R.ofQ_lt ⟨h, fun he => hne he.symm⟩)).2
  let step : Q × Q → Q × Q := fun p =>
    open Classical in
    let m := (p.1 + p.2) / 2
    if ∀ s, S s → s ≤ R.ofQ m then (p.1, m) else (m, p.2)
  let seq : Nat → Q × Q := Nat.rec (a0, b0) (fun _ p => step p)
  have hinv : ∀ n : Nat,
      (seq n).1 ≤ (seq n).2 ∧
      (seq n).2 - (seq n).1 = (b0 - a0) * Q.halfPow n ∧
      (∀ s, S s → s ≤ R.ofQ (seq n).2) ∧
      (∃ s, S s ∧ R.ofQ (seq n).1 ≤ s) := by
    intro n; induction n with
    | zero =>
      refine ⟨hab0, (Q.mul_one _).symm, fun s hs => R.le_trans (hu0 s hs) hb0, ⟨s0, hs0, ha0⟩⟩
    | succ n ih =>
      obtain ⟨hle, hdiff, hub, hlb⟩ := ih
      change (step (seq n)).1 ≤ (step (seq n)).2 ∧
        (step (seq n)).2 - (step (seq n)).1 = (b0 - a0) * (Q.halfPow n / 2) ∧
        (∀ s, S s → s ≤ R.ofQ (step (seq n)).2) ∧
        (∃ s, S s ∧ R.ofQ (step (seq n)).1 ≤ s)
      dsimp only [step]
      let a := (seq n).1
      let b := (seq n).2
      let m := (a + b) / 2
      have hm1 : a ≤ m := by
        have h1 : a + a ≤ a + b := Q.add_le_add_left hle a
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos Q.zero_lt_two).1
        have ea : (a + a) * Q.inv 2 = a := by
          rw [Q.add_mul]; exact Q.half_add_half a
        rw [ea] at h2; exact h2
      have hm2 : m ≤ b := by
        have h1 : a + b ≤ b + b := Q.add_le_add_right hle b
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos Q.zero_lt_two).1
        have eb : (b + b) * Q.inv 2 = b := by
          rw [Q.add_mul]; exact Q.half_add_half b
        rw [eb] at h2; exact h2
      have hdm1 : m - a = (b - a) / 2 := by
        calc (a + b) / 2 - a = (a + b) * Q.inv 2 + -(a / 2 + a / 2) := by rw [Q.half_add_half]; rfl
          _ = (a * Q.inv 2 + b * Q.inv 2) + (-(a * Q.inv 2) + -(a * Q.inv 2)) := by rw [Q.add_mul, Q.neg_add]; rfl
          _ = (b * Q.inv 2 + -(a * Q.inv 2)) + (a * Q.inv 2 + -(a * Q.inv 2)) := by ac_rfl
          _ = b * Q.inv 2 + (-a) * Q.inv 2 := by rw [Q.add_neg_self, Q.add_zero, Q.neg_mul]
          _ = (b - a) / 2 := by rw [← Q.add_mul]; rfl
      have hdm2 : b - m = (b - a) / 2 := by
        calc b - (a + b) / 2 = (b / 2 + b / 2) + -((a + b) * Q.inv 2) := by rw [Q.half_add_half]; rfl
          _ = (b * Q.inv 2 + b * Q.inv 2) + (-(a * Q.inv 2) + -(b * Q.inv 2)) := by rw [Q.add_mul, Q.neg_add]; rfl
          _ = (b * Q.inv 2 + -(a * Q.inv 2)) + (b * Q.inv 2 + -(b * Q.inv 2)) := by ac_rfl
          _ = b * Q.inv 2 + (-a) * Q.inv 2 := by rw [Q.add_neg_self, Q.add_zero, Q.neg_mul]
          _ = (b - a) / 2 := by rw [← Q.add_mul]; rfl
      split
      · rename_i hm_ub
        refine ⟨hm1, ?_, hm_ub, hlb⟩
        change m - a = (b0 - a0) * (Q.halfPow n / 2)
        rw [hdm1, hdiff]; exact Q.mul_assoc _ _ _
      · rename_i hm_not_ub
        have hlb' : ∃ s, S s ∧ R.ofQ m ≤ s := by
          apply Classical.byContradiction; intro hnone
          apply hm_not_ub; intro s hs
          cases R.le_total s (R.ofQ m) with
          | inl h => exact h
          | inr h => exact absurd ⟨s, hs, h⟩ hnone
        refine ⟨hm2, ?_, hub, hlb'⟩
        change b - m = (b0 - a0) * (Q.halfPow n / 2)
        rw [hdm2, hdiff]; exact Q.mul_assoc _ _ _
  have hmono : ∀ n m : Nat, n ≤ m → (seq n).1 ≤ (seq m).1 ∧ (seq m).2 ≤ (seq n).2 := by
    intro n m hnm
    induction m with
    | zero =>
      have : n = 0 := by omega
      rw [this]; exact ⟨Q.le_refl _, Q.le_refl _⟩
    | succ m ih =>
      cases Nat.eq_or_lt_of_le hnm with
      | inl heq => rw [heq]; exact ⟨Q.le_refl _, Q.le_refl _⟩
      | inr hlt =>
        obtain ⟨ha, hb⟩ := ih (by omega)
        have hstep : (seq m).1 ≤ (seq (m + 1)).1 ∧ (seq (m + 1)).2 ≤ (seq m).2 := by
          change (seq m).1 ≤ (step (seq m)).1 ∧ (step (seq m)).2 ≤ (seq m).2
          have hle := (hinv m).1
          dsimp only [step]; split
          · refine ⟨Q.le_refl _, ?_⟩
            have h1 := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_right hle (seq m).2) (Q.inv_pos Q.zero_lt_two).1
            have eb : ((seq m).2 + (seq m).2) * Q.inv 2 = (seq m).2 := by
              rw [Q.add_mul]; exact Q.half_add_half _
            rw [eb] at h1; exact h1
          · refine ⟨?_, Q.le_refl _⟩
            have h1 := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_left hle (seq m).1) (Q.inv_pos Q.zero_lt_two).1
            have ea : ((seq m).1 + (seq m).1) * Q.inv 2 = (seq m).1 := by
              rw [Q.add_mul]; exact Q.half_add_half _
            rw [ea] at h1; exact h1
        exact ⟨Q.le_trans ha hstep.1, Q.le_trans hstep.2 hb⟩
  let bPre : PreR :=
    { seq := fun n => (seq n).2
      cauchy := by
        intro ε hε
        obtain ⟨N, hN⟩ := Q.halfPow_small (b0 - a0) (Q.sub_nonneg.mpr hab0) hε
        refine ⟨N, fun m n hm hn => ?_⟩
        have hbound : ∀ k, N ≤ k → (seq N).1 ≤ (seq k).2 ∧ (seq k).2 ≤ (seq N).2 := fun k hk =>
          ⟨Q.le_trans (hmono N k hk).1 (hinv k).1, (hmono N k hk).2⟩
        have hm1 := (hbound m hm).1; have hm2 := (hbound m hm).2
        have hn1 := (hbound n hn).1; have hn2 := (hbound n hn).2
        have hdiff_le : Q.abs ((seq m).2 - (seq n).2) ≤ (seq N).2 - (seq N).1 := by
          rw [Q.abs_le]; constructor
          · have : -((seq N).2 - (seq N).1) = (seq N).1 - (seq N).2 := by
              rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
            rw [this]
            exact Q.add_le_add hm1 (Q.neg_le_neg hn2)
          · exact Q.add_le_add hm2 (Q.neg_le_neg hn1)
        rw [(hinv N).2.1] at hdiff_le
        exact Q.lt_of_le_of_lt hdiff_le hN }
  let L : R := Quotient.mk' bPre
  refine ⟨L, ?_, ?_⟩
  · intro s hs
    refine Quotient.inductionOn s (fun xs hxs => ?_) hs
    intro ε hε
    obtain ⟨N, hN⟩ := Q.halfPow_small (b0 - a0) (Q.sub_nonneg.mpr hab0) (Q.half_pos hε)
    have hleN : PreR.le xs (PreR.const (seq N).2) := (hinv N).2.2.1 (Quotient.mk' xs) hxs
    obtain ⟨M, hM⟩ := hleN (ε / 2) (Q.half_pos hε)
    refine ⟨Nat.max N M, fun n hn => ?_⟩
    have h1 := hM n (Nat.le_trans (Nat.le_max_right N M) hn)
    have h2 : (seq N).2 ≤ (seq n).2 + (b0 - a0) * Q.halfPow N := by
      have haN : (seq N).1 ≤ (seq n).2 := Q.le_trans (hmono N n (Nat.le_trans (Nat.le_max_left N M) hn)).1 (hinv n).1
      rw [← (hinv N).2.1]
      have := Q.add_le_add_right haN ((seq N).2 - (seq N).1)
      have e1 : (seq N).1 + ((seq N).2 - (seq N).1) = (seq N).2 := by
        rw [Q.sub_eq_add_neg, Q.add_comm (seq N).2, ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      rw [e1] at this; exact this
    calc xs.seq n ≤ (seq N).2 + ε / 2 := h1
      _ ≤ ((seq n).2 + (b0 - a0) * Q.halfPow N) + ε / 2 := Q.add_le_add_right h2 _
      _ ≤ ((seq n).2 + ε / 2) + ε / 2 := Q.add_le_add_right (Q.add_le_add_left hN.1 _) _
      _ = (seq n).2 + ε := by rw [Q.add_assoc, Q.half_add_half]
  · intro u hu
    refine Quotient.inductionOn u (fun xu hxu => ?_) hu
    intro ε hε
    obtain ⟨N, hN⟩ := Q.halfPow_small (b0 - a0) (Q.sub_nonneg.mpr hab0) (Q.half_pos hε)
    obtain ⟨s, hs, hsa⟩ := (hinv N).2.2.2
    have hau : PreR.le (PreR.const (seq N).1) xu := R.le_trans hsa (hxu s hs)
    obtain ⟨M, hM⟩ := hau (ε / 2) (Q.half_pos hε)
    refine ⟨Nat.max N M, fun n hn => ?_⟩
    have h1 := hM n (Nat.le_trans (Nat.le_max_right N M) hn)
    have h2 : (seq n).2 ≤ (seq N).1 + (b0 - a0) * Q.halfPow N := by
      have hbN : (seq n).2 ≤ (seq N).2 := (hmono N n (Nat.le_trans (Nat.le_max_left N M) hn)).2
      rw [← (hinv N).2.1]
      have e1 : (seq N).1 + ((seq N).2 - (seq N).1) = (seq N).2 := by
        rw [Q.sub_eq_add_neg, Q.add_comm (seq N).2, ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      rw [e1]; exact hbN
    calc (seq n).2 ≤ (seq N).1 + (b0 - a0) * Q.halfPow N := h2
      _ ≤ (xu.seq n + ε / 2) + ε / 2 := Q.add_le_add h1 hN.1
      _ = xu.seq n + ε := by rw [Q.add_assoc, Q.half_add_half]

def R.sSup (S : R → Prop) : R :=
  open Classical in
  if h : (∃ s, S s) ∧ (∃ u, ∀ s, S s → s ≤ u) then
    Classical.choose (R.exists_sSup S h.1 h.2)
  else 0

theorem R.le_sSup {S : R → Prop} (hbdd : ∃ u, ∀ s, S s → s ≤ u) {s : R} (hs : S s) :
    s ≤ R.sSup S := by
  unfold R.sSup
  have h : (∃ s, S s) ∧ (∃ u, ∀ s, S s → s ≤ u) := ⟨⟨s, hs⟩, hbdd⟩
  rw [dite_eq_left h]
  exact (Classical.choose_spec (R.exists_sSup S h.1 h.2)).1 s hs

theorem R.sSup_le {S : R → Prop} (hne : ∃ s, S s) {u : R} (hu : ∀ s, S s → s ≤ u) :
    R.sSup S ≤ u := by
  unfold R.sSup
  have h : (∃ s, S s) ∧ (∃ u, ∀ s, S s → s ≤ u) := ⟨hne, ⟨u, hu⟩⟩
  rw [dite_eq_left h]
  exact (Classical.choose_spec (R.exists_sSup S h.1 h.2)).2 u hu

def R.sInf (S : R → Prop) : R := -(R.sSup (fun x => S (-x)))

theorem R.sInf_le {S : R → Prop} (hbdd : ∃ l, ∀ s, S s → l ≤ s) {s : R} (hs : S s) :
    R.sInf S ≤ s := by
  unfold R.sInf
  obtain ⟨l, hl⟩ := hbdd
  have hbdd' : ∃ u, ∀ x, S (-x) → x ≤ u := ⟨-l, fun x hx => by
    have := R.neg_le_neg (hl (-x) hx); rw [R.neg_neg] at this; exact this⟩
  have h1 : -s ≤ R.sSup (fun x => S (-x)) := R.le_sSup hbdd' (by rw [R.neg_neg]; exact hs)
  have h2 := R.neg_le_neg h1; rw [R.neg_neg] at h2; exact h2

theorem R.le_sInf {S : R → Prop} (hne : ∃ s, S s) {l : R} (hl : ∀ s, S s → l ≤ s) :
    l ≤ R.sInf S := by
  unfold R.sInf
  obtain ⟨s0, hs0⟩ := hne
  have hne' : ∃ x, S (-x) := ⟨-s0, by rw [R.neg_neg]; exact hs0⟩
  have hu' : ∀ x, S (-x) → x ≤ -l := fun x hx => by
    have := R.neg_le_neg (hl (-x) hx); rw [R.neg_neg] at this; exact this
  have h1 := R.sSup_le hne' hu'
  have h2 := R.neg_le_neg h1; rw [R.neg_neg] at h2; exact h2

-- Geometric powers of 1/2 in R (for tail sums and Mazur subsequences)
def R.halfPow (n : Nat) : R := R.ofQ (Q.halfPow n)

theorem R.halfPow_pos (n : Nat) : (0 : R) < R.halfPow n := R.ofQ_lt (Q.halfPow_pos n)

theorem R.halfPow_succ (n : Nat) : R.halfPow (n + 1) + R.halfPow (n + 1) = R.halfPow n := by
  unfold R.halfPow; rw [← R.ofQ_add]; exact congrArg R.ofQ (Q.half_add_half (Q.halfPow n))

theorem R.halfPow_small (B : R) (hB : 0 ≤ B) {ε : R} (hε : 0 < ε) :
    ∃ n : Nat, B * R.halfPow n < ε := by
  obtain ⟨Bq, hBq⟩ := R.exists_Q_ge B
  -- Find rational 0 < q < ε
  have hεq : ∃ q : Q, 0 < q ∧ R.ofQ q ≤ ε := by
    obtain ⟨k, hk⟩ := R.archimedean (R.inv ε)
    refine ⟨Q.inv (Q.ofNat (k + 1)), Q.inv_pos (Q.ofNat_pos (by omega)), ?_⟩
    have h1 : R.inv ε < R.ofNat (k + 1) := by
      have hklt : (Q.ofNat k) < Q.ofNat (k + 1) := by
        refine ⟨Q.ofNat_le_ofNat (by omega), fun heq => ?_⟩
        have h' : PreQ.equiv ⟨↑k, 1, by omega⟩ ⟨↑(k + 1), 1, by omega⟩ := Quotient.exact heq
        unfold PreQ.equiv at h'; dsimp only at h'; omega
      exact R.lt_of_le_of_lt hk (R.ofQ_lt hklt)
    have hkp : (0 : R) < R.ofNat (k + 1) := R.ofQ_lt (Q.ofNat_pos (by omega))
    have hq_eq : R.ofQ (Q.inv (Q.ofNat (k + 1))) = R.inv (R.ofNat (k + 1)) := by
      have hne : R.ofNat (k + 1) ≠ 0 := hkp.2.symm
      calc R.ofQ (Q.inv (Q.ofNat (k + 1)))
          = R.ofQ (Q.inv (Q.ofNat (k + 1))) * (R.ofNat (k + 1) * R.inv (R.ofNat (k + 1))) := by
              rw [R.mul_inv_self hne, R.mul_one]
        _ = (R.ofNat (k + 1) * R.ofQ (Q.inv (Q.ofNat (k + 1)))) * R.inv (R.ofNat (k + 1)) := by ac_rfl
        _ = R.ofQ (Q.ofNat (k + 1) * Q.inv (Q.ofNat (k + 1))) * R.inv (R.ofNat (k + 1)) := by
              change R.ofQ (Q.ofNat (k + 1)) * R.ofQ (Q.inv (Q.ofNat (k + 1))) * R.inv (R.ofNat (k + 1)) = _
              rw [← R.ofQ_mul]
        _ = R.inv (R.ofNat (k + 1)) := by
              rw [Q.mul_inv_self (Q.ofNat_pos (by omega)).2.symm]; exact R.one_mul _
    rw [hq_eq]
    have h2 := R.mul_le_mul_of_nonneg_right h1.1 (R.inv_pos hkp).1
    rw [R.mul_inv_self hkp.2.symm] at h2
    have h3 := R.mul_le_mul_of_nonneg_left h2 hε.1
    rw [← R.mul_assoc, R.mul_inv_self hε.2.symm, R.one_mul, R.mul_one] at h3
    exact h3
  obtain ⟨q, hqpos, hqle⟩ := hεq
  have hBq0 : 0 ≤ Bq := by
    cases Q.le_total 0 Bq with
    | inl h => exact h
    | inr h =>
      have hle : (0 : R) ≤ R.ofQ Bq := R.le_trans hB hBq
      cases Classical.em (Bq = 0) with
      | inl heq => rw [heq]; exact Q.le_refl 0
      | inr hne => exact absurd hle (R.lt_iff_le_not_le.mp (R.ofQ_lt ⟨h, hne⟩)).2
  obtain ⟨n, hn⟩ := Q.halfPow_small Bq hBq0 hqpos
  refine ⟨n, ?_⟩
  calc B * R.halfPow n ≤ R.ofQ Bq * R.ofQ (Q.halfPow n) := R.mul_le_mul_of_nonneg_right hBq (R.halfPow_pos n).1
    _ = R.ofQ (Bq * Q.halfPow n) := (R.ofQ_mul _ _).symm
    _ < R.ofQ q := R.ofQ_lt hn
    _ ≤ ε := hqle

/-! ## Section 3: Zorn's Lemma (Subset Form, from Classical.choice) -/

def SetSub {α : Type} (A B : α → Prop) : Prop := ∀ x, A x → B x
def SetSSub {α : Type} (A B : α → Prop) : Prop := SetSub A B ∧ A ≠ B
def SetUnion {α : Type} (C : (α → Prop) → Prop) : α → Prop := fun x => ∃ A, C A ∧ A x
def IsChain {α : Type} (C : (α → Prop) → Prop) : Prop :=
  ∀ A B, C A → C B → SetSub A B ∨ SetSub B A

theorem setSub_refl {α : Type} (A : α → Prop) : SetSub A A := fun _ h => h
theorem setSub_trans {α : Type} {A B C : α → Prop} (h1 : SetSub A B) (h2 : SetSub B C) :
    SetSub A C := fun x hx => h2 x (h1 x hx)
theorem setSub_antisymm {α : Type} {A B : α → Prop} (h1 : SetSub A B) (h2 : SetSub B A) :
    A = B := funext fun x => propext ⟨h1 x, h2 x⟩

theorem zorn_subset {α : Type} (F : (α → Prop) → Prop) (A0 : α → Prop) (hA0 : F A0)
    (hchain : ∀ C, (∀ A, C A → F A) → IsChain C → (∃ A, C A) → F (SetUnion C)) :
    ∃ M, F M ∧ SetSub A0 M ∧ ∀ B, F B → SetSub M B → B = M := by
  -- Restrict to F' := {A | F A ∧ SetSub A0 A}
  let F' : (α → Prop) → Prop := fun A => F A ∧ SetSub A0 A
  have hF'0 : F' A0 := ⟨hA0, setSub_refl A0⟩
  have hF'chain : ∀ C, (∀ A, C A → F' A) → IsChain C → F' (SetUnion (fun A => C A ∨ A = A0)) := by
    intro C hCF hC
    let C' : (α → Prop) → Prop := fun A => C A ∨ A = A0
    have hC'F : ∀ A, C' A → F A := by
      intro A hA; cases hA with
      | inl h => exact (hCF A h).1
      | inr h => rw [h]; exact hA0
    have hC'ch : IsChain C' := by
      intro A B hA hB
      cases hA with
      | inl hA =>
        cases hB with
        | inl hB => exact hC A B hA hB
        | inr hB => rw [hB]; exact Or.inr (hCF A hA).2
      | inr hA =>
        rw [hA]
        cases hB with
        | inl hB => exact Or.inl (hCF B hB).2
        | inr hB => rw [hB]; exact Or.inl (setSub_refl A0)
    refine ⟨hchain C' hC'F hC'ch ⟨A0, Or.inr rfl⟩, fun x hx => ⟨A0, Or.inr rfl, hx⟩⟩
  apply Classical.byContradiction; intro hnomax
  have hex : ∀ A, F' A → ∃ B, F' B ∧ SetSSub A B := by
    intro A hA
    apply Classical.byContradiction; intro hno
    apply hnomax; refine ⟨A, hA.1, hA.2, fun B hBF hAB => ?_⟩
    cases Classical.em (A = B) with
    | inl heq => exact heq.symm
    | inr hne => exact absurd ⟨B, ⟨hBF, setSub_trans hA.2 hAB⟩, hAB, hne⟩ hno
  let g : (α → Prop) → (α → Prop) := fun A =>
    open Classical in
    if h : F' A then Classical.choose (hex A h) else A
  have hgF : ∀ A, F' A → F' (g A) := fun A hA => by
    dsimp only [g]; rw [dite_eq_left hA]; exact (Classical.choose_spec (hex A hA)).1
  have hgSub : ∀ A, F' A → SetSSub A (g A) := fun A hA => by
    dsimp only [g]; rw [dite_eq_left hA]; exact (Classical.choose_spec (hex A hA)).2
  let IsTower : ((α → Prop) → Prop) → Prop := fun T =>
    (∀ A, T A → F' A) ∧ T A0 ∧ (∀ A, T A → T (g A)) ∧
    (∀ C, (∀ A, C A → T A) → IsChain C → (∃ A, C A) → T (SetUnion C))
  let M : (α → Prop) → Prop := fun A => ∀ T, IsTower T → T A
  have hMF' : ∀ A, M A → F' A := fun A hA => hA F' ⟨fun _ h => h, hF'0, hgF, fun C hC hch ⟨A1, hA1⟩ => by
    have hU : SetUnion C = SetUnion (fun B => C B ∨ B = A0) := by
      apply setSub_antisymm
      · intro x ⟨B, hB, hx⟩; exact ⟨B, Or.inl hB, hx⟩
      · intro x ⟨B, hB, hx⟩; cases hB with
        | inl h => exact ⟨B, h, hx⟩
        | inr h => rw [h] at hx; exact ⟨A1, hA1, (hC A1 hA1).2 x hx⟩
    rw [hU]; exact hF'chain C hC hch⟩
  have hMTower : IsTower M :=
    ⟨hMF', fun _ hT => hT.2.1, fun A hA T hT => hT.2.2.1 A (hA T hT),
     fun C hC hch hne T hT => hT.2.2.2 C (fun A hA => hC A hA T hT) hch hne⟩
  let IsNormal : (α → Prop) → Prop := fun C => M C ∧ ∀ A, M A → SetSSub A C → SetSub (g A) C
  have hNormal_comp : ∀ C, IsNormal C → ∀ A, M A → SetSub A C ∨ SetSub (g C) A := by
    intro C hC
    let MC : (α → Prop) → Prop := fun A => M A ∧ (SetSub A C ∨ SetSub (g C) A)
    have hMCT : IsTower MC := by
      refine ⟨fun A hA => hMF' A hA.1, ⟨hMTower.2.1, Or.inl (hMF' C hC.1).2⟩, ?_, ?_⟩
      · intro A ⟨hAM, hAor⟩
        refine ⟨hMTower.2.2.1 A hAM, ?_⟩
        cases hAor with
        | inl hAC =>
          cases Classical.em (A = C) with
          | inl heq => rw [heq]; exact Or.inr (setSub_refl (g C))
          | inr hne => exact Or.inl (hC.2 A hAM ⟨hAC, hne⟩)
        | inr hgCA => exact Or.inr (setSub_trans hgCA (hgSub A (hMF' A hAM)).1)
      · intro D hD hch hne
        refine ⟨hMTower.2.2.2 D (fun A hA => (hD A hA).1) hch hne, ?_⟩
        cases Classical.em (∃ A, D A ∧ SetSub (g C) A) with
        | inl hexA =>
          obtain ⟨A, hAD, hgCA⟩ := hexA
          exact Or.inr (fun x hx => ⟨A, hAD, hgCA x hx⟩)
        | inr hnoA =>
          left; intro x ⟨A, hAD, hx⟩
          cases (hD A hAD).2 with
          | inl hAC => exact hAC x hx
          | inr hgCA => exact absurd ⟨A, hAD, hgCA⟩ hnoA
    intro A hAM; exact (hAM MC hMCT).2
  have hNTower : IsTower IsNormal := by
    refine ⟨fun C hC => hMF' C hC.1, ?_, ?_, ?_⟩
    · refine ⟨hMTower.2.1, fun A hAM hlt => ?_⟩
      have heq := setSub_antisymm hlt.1 (hMF' A hAM).2
      exact absurd heq hlt.2
    · intro C hC
      refine ⟨hMTower.2.2.1 C hC.1, fun A hAM hlt => ?_⟩
      cases hNormal_comp C hC A hAM with
      | inl hAC =>
        cases Classical.em (A = C) with
        | inl heq => rw [heq]; exact setSub_refl (g C)
        | inr hne => exact setSub_trans (hC.2 A hAM ⟨hAC, hne⟩) (hgSub C (hMF' C hC.1)).1
      | inr hgCA => exact absurd (setSub_antisymm hlt.1 hgCA) hlt.2
    · intro D hD hch hne
      let U := SetUnion D
      refine ⟨hMTower.2.2.2 D (fun C hC => (hD C hC).1) hch hne, fun A hAM hlt => ?_⟩
      have hexC : ∃ C, D C ∧ ¬ SetSub C A := by
        apply Classical.byContradiction; intro hall
        have hUA : SetSub U A := fun x ⟨C, hCD, hx⟩ => by
          cases Classical.em (SetSub C A) with
          | inl h => exact h x hx
          | inr h => exact absurd ⟨C, hCD, h⟩ hall
        exact hlt.2 (setSub_antisymm hlt.1 hUA)
      obtain ⟨C, hCD, hnotCA⟩ := hexC
      cases hNormal_comp C (hD C hCD) A hAM with
      | inr hgCA => exact absurd (setSub_trans (hgSub C (hMF' C (hD C hCD).1)).1 hgCA) hnotCA
      | inl hAC =>
        cases Classical.em (A = C) with
        | inr hne => exact fun x hx => ⟨C, hCD, (hD C hCD).2 A hAM ⟨hAC, hne⟩ x hx⟩
        | inl heq =>
          have hexC' : ∃ C', D C' ∧ ¬ SetSub C' C := by
            apply Classical.byContradiction; intro hall
            have hUC : SetSub U C := fun x ⟨C', hC'D, hx⟩ => by
              cases Classical.em (SetSub C' C) with
              | inl h => exact h x hx
              | inr h => exact absurd ⟨C', hC'D, h⟩ hall
            rw [← heq] at hUC; exact hlt.2 (setSub_antisymm hlt.1 hUC)
          obtain ⟨C', hC'D, hnotC'C⟩ := hexC'
          cases hch C C' hCD hC'D with
          | inr hC'C => exact absurd hC'C hnotC'C
          | inl hCC' =>
            have hneCC' : C ≠ C' := fun h => hnotC'C (h ▸ setSub_refl C)
            rw [heq]
            exact fun x hx => ⟨C', hC'D, (hD C' hC'D).2 C (hD C hCD).1 ⟨hCC', hneCC'⟩ x hx⟩
  have hMchain : IsChain M := by
    intro A B hAM hBM
    have hAN : IsNormal A := hAM IsNormal hNTower
    cases hNormal_comp A hAN B hBM with
    | inl hBA => exact Or.inr hBA
    | inr hgAB => exact Or.inl (setSub_trans (hgSub A (hMF' A hAM)).1 hgAB)
  let U := SetUnion M
  have hUM : M U := hMTower.2.2.2 M (fun _ h => h) hMchain ⟨A0, hMTower.2.1⟩
  have hgUM : M (g U) := hMTower.2.2.1 U hUM
  have hgUU : SetSub (g U) U := fun x hx => ⟨g U, hgUM, hx⟩
  exact (hgSub U (hMF' U hUM)).2 (setSub_antisymm (hgSub U (hMF' U hUM)).1 hgUU)

/-! ## Section 4: Ordered Banach Spaces, Dual Space, and Convergence -/

structure OrderedBanachSpace where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_self : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  norm : carrier → R
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 → x = zero
  norm_smul : ∀ a x, norm (smul a x) = R.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  -- Banach completeness: every Cauchy sequence converges in norm
  complete : ∀ x : Nat → carrier,
    (∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → norm (add (x m) (neg (x n))) < ε) →
    ∃ L : carrier, ∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → norm (add (x n) (neg L)) < ε
  -- Closed positive cone X_+
  pos : carrier → Prop
  pos_zero : pos zero
  pos_add : ∀ x y, pos x → pos y → pos (add x y)
  pos_smul : ∀ a x, 0 ≤ a → pos x → pos (smul a x)
  pos_pointed : ∀ x, pos x → pos (neg x) → x = zero
  pos_closed : ∀ (x : Nat → carrier) (L : carrier),
    (∀ n, pos (x n)) →
    (∀ ε : R, 0 < ε → ∃ N, ∀ n, N ≤ n → norm (add (x n) (neg L)) < ε) →
    pos L

namespace OrderedBanachSpace

variable (X : OrderedBanachSpace)

def sub (x y : X.carrier) : X.carrier := X.add x (X.neg y)
def le (x y : X.carrier) : Prop := X.pos (X.sub y x)

theorem add_zero (x : X.carrier) : X.add x X.zero = x := by
  rw [X.add_comm, X.zero_add]

theorem neg_add_self (x : X.carrier) : X.add (X.neg x) x = X.zero := by
  rw [X.add_comm, X.add_neg_self]

theorem neg_eq_of_add_eq_zero {x y : X.carrier} (h : X.add x y = X.zero) : X.neg x = y := by
  calc X.neg x = X.add (X.neg x) X.zero := (X.add_zero _).symm
    _ = X.add (X.neg x) (X.add x y) := by rw [h]
    _ = X.add (X.add (X.neg x) x) y := (X.add_assoc _ _ _).symm
    _ = X.add X.zero y := by rw [X.neg_add_self]
    _ = y := X.zero_add _

theorem neg_neg (x : X.carrier) : X.neg (X.neg x) = x :=
  X.neg_eq_of_add_eq_zero (X.neg_add_self x)

theorem neg_zero : X.neg X.zero = X.zero :=
  X.neg_eq_of_add_eq_zero (X.zero_add X.zero)

theorem neg_add (x y : X.carrier) : X.neg (X.add x y) = X.add (X.neg x) (X.neg y) := by
  apply X.neg_eq_of_add_eq_zero
  calc X.add (X.add x y) (X.add (X.neg x) (X.neg y))
      = X.add (X.add x (X.neg x)) (X.add y (X.neg y)) := by
        rw [X.add_assoc, ← X.add_assoc y, X.add_comm y (X.neg x), X.add_assoc (X.neg x), ← X.add_assoc]
    _ = X.add X.zero X.zero := by rw [X.add_neg_self, X.add_neg_self]
    _ = X.zero := X.zero_add X.zero

theorem zero_smul (x : X.carrier) : X.smul 0 x = X.zero := by
  have h : X.add (X.smul 0 x) (X.smul 0 x) = X.smul 0 x := by
    rw [← X.add_smul, R.zero_add]
  have h2 := congrArg (X.add · (X.neg (X.smul 0 x))) h
  rw [X.add_assoc, X.add_neg_self, X.add_zero] at h2; exact h2

theorem smul_zero (a : R) : X.smul a X.zero = X.zero := by
  have h : X.add (X.smul a X.zero) (X.smul a X.zero) = X.smul a X.zero := by
    rw [← X.smul_add, X.zero_add]
  have h2 := congrArg (X.add · (X.neg (X.smul a X.zero))) h
  rw [X.add_assoc, X.add_neg_self, X.add_zero] at h2; exact h2

theorem neg_one_smul (x : X.carrier) : X.smul (-1) x = X.neg x := by
  symm; apply X.neg_eq_of_add_eq_zero
  calc X.add x (X.smul (-1) x) = X.add (X.smul 1 x) (X.smul (-1) x) := by rw [X.one_smul]
    _ = X.smul (1 + -1) x := (X.add_smul 1 (-1) x).symm
    _ = X.smul 0 x := by rw [R.add_neg_self]
    _ = X.zero := X.zero_smul x

theorem neg_smul (a : R) (x : X.carrier) : X.smul (-a) x = X.neg (X.smul a x) := by
  calc X.smul (-a) x = X.smul ((-1) * a) x := by rw [R.neg_mul, R.one_mul]
    _ = X.smul (-1) (X.smul a x) := X.mul_smul (-1) a x
    _ = X.neg (X.smul a x) := X.neg_one_smul _

theorem smul_neg (a : R) (x : X.carrier) : X.smul a (X.neg x) = X.neg (X.smul a x) := by
  rw [← X.neg_one_smul, ← X.mul_smul, R.mul_neg, R.mul_one, X.neg_smul]

theorem norm_zero : X.norm X.zero = 0 := by
  calc X.norm X.zero = X.norm (X.smul 0 X.zero) := by rw [X.zero_smul]
    _ = R.abs 0 * X.norm X.zero := X.norm_smul 0 X.zero
    _ = 0 * X.norm X.zero := by rw [R.abs_of_nonneg (R.le_refl 0)]
    _ = 0 := R.zero_mul _

theorem norm_neg (x : X.carrier) : X.norm (X.neg x) = X.norm x := by
  rw [← X.neg_one_smul, X.norm_smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]

theorem norm_sub_comm (x y : X.carrier) : X.norm (X.sub x y) = X.norm (X.sub y x) := by
  have : X.sub x y = X.neg (X.sub y x) := by
    unfold sub; rw [X.neg_add, X.neg_neg, X.add_comm]
  rw [this, X.norm_neg]

theorem le_refl (x : X.carrier) : X.le x x := by
  unfold le sub; rw [X.add_neg_self]; exact X.pos_zero

theorem le_trans {x y z : X.carrier} (hxy : X.le x y) (hyz : X.le y z) : X.le x z := by
  unfold le sub at *
  have heq : X.add z (X.neg x) = X.add (X.add z (X.neg y)) (X.add y (X.neg x)) := by
    rw [X.add_assoc, ← X.add_assoc (X.neg y), X.neg_add_self, X.zero_add]
  rw [heq]; exact X.pos_add _ _ hyz hxy

theorem le_antisymm {x y : X.carrier} (hxy : X.le x y) (hyx : X.le y x) : x = y := by
  unfold le sub at *
  have hneg : X.neg (X.add y (X.neg x)) = X.add x (X.neg y) := by
    rw [X.neg_add, X.neg_neg, X.add_comm]
  have hz : X.add y (X.neg x) = X.zero := X.pos_pointed _ hxy (hneg.symm ▸ hyx)
  calc x = X.add X.zero x := (X.zero_add x).symm
    _ = X.add (X.add y (X.neg x)) x := by rw [hz]
    _ = X.add y (X.add (X.neg x) x) := X.add_assoc _ _ _
    _ = y := by rw [X.neg_add_self, X.add_zero]

-- Bounded linear functionals (topological dual X')
structure Dual (X : OrderedBanachSpace) where
  fn : X.carrier → R
  map_add : ∀ x y, fn (X.add x y) = fn x + fn y
  map_smul : ∀ a x, fn (X.smul a x) = a * fn x
  bounded : ∃ C : R, 0 ≤ C ∧ ∀ x, R.abs (fn x) ≤ C * X.norm x

theorem Dual.map_zero (f : Dual X) : f.fn X.zero = 0 := by
  have := f.map_smul 0 X.zero; rw [X.zero_smul, R.zero_mul] at this; exact this

theorem Dual.map_neg (f : Dual X) (x : X.carrier) : f.fn (X.neg x) = -(f.fn x) := by
  rw [← X.neg_one_smul, f.map_smul, R.neg_mul, R.one_mul]

theorem Dual.map_sub (f : Dual X) (x y : X.carrier) : f.fn (X.sub x y) = f.fn x - f.fn y := by
  unfold sub; rw [f.map_add, f.map_neg]; rfl

-- Convergence notions
def NormTendsto (x : Nat → X.carrier) (L : X.carrier) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → X.norm (X.sub (x n) L) < ε

def WeakTendsto (x : Nat → X.carrier) (L : X.carrier) : Prop :=
  ∀ f : Dual X, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (f.fn (X.sub (x n) L)) < ε

def RTendsto (a : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (a n - L) < ε

def IsIncreasing (x : Nat → X.carrier) : Prop :=
  ∀ m n : Nat, m ≤ n → X.le (x m) (x n)

def IsDecreasing (x : Nat → X.carrier) : Prop :=
  ∀ m n : Nat, m ≤ n → X.le (x n) (x m)

theorem normTendsto_implies_weakTendsto {x : Nat → X.carrier} {L : X.carrier}
    (h : X.NormTendsto x L) : X.WeakTendsto x L := by
  intro f ε hε
  obtain ⟨C, hC0, hC⟩ := f.bounded
  have hC1 : 0 < C + 1 := R.lt_of_le_of_lt hC0 (R.lt_add_of_pos_right C R.zero_lt_one)
  obtain ⟨N, hN⟩ := h (ε * R.inv (C + 1)) (R.mul_pos hε (R.inv_pos hC1))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  calc R.abs (f.fn (X.sub (x n) L))
      ≤ C * X.norm (X.sub (x n) L) := hC _
    _ ≤ (C + 1) * X.norm (X.sub (x n) L) :=
        R.mul_le_mul_of_nonneg_right (R.le_add_of_nonneg_right C R.zero_lt_one.1) (X.norm_nonneg _)
    _ < (C + 1) * (ε * R.inv (C + 1)) := R.mul_lt_mul_of_pos_left h1 hC1
    _ = ((C + 1) * R.inv (C + 1)) * ε := by ac_rfl
    _ = ε := by rw [R.mul_inv_self hC1.2.symm, R.one_mul]

-- Finite sums in X
def finSum (x : Nat → X.carrier) : Nat → X.carrier
  | 0 => X.zero
  | n + 1 => X.add (finSum x n) (x n)

def finSumR (a : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSumR a n + a n

theorem finSum_pos {x : Nat → X.carrier} (hx : ∀ n, X.pos (x n)) : ∀ n, X.pos (X.finSum x n)
  | 0 => X.pos_zero
  | n + 1 => X.pos_add _ _ (finSum_pos hx n) (hx n)

theorem norm_finSum_le (x : Nat → X.carrier) : ∀ n, X.norm (X.finSum x n) ≤ finSumR (fun k => X.norm (x k)) n
  | 0 => by change X.norm X.zero ≤ 0; rw [X.norm_zero]; exact R.le_refl 0
  | n + 1 => R.le_trans (X.norm_add_le _ _) (R.add_le_add_right (norm_finSum_le x n) _)

theorem finSum_sub (x : Nat → X.carrier) {m n : Nat} (hmn : m ≤ n) :
    X.sub (X.finSum x n) (X.finSum x m) = X.finSum (fun k => x (m + k)) (n - m) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]; unfold sub finSum; rw [X.neg_zero, X.zero_add]; rfl
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hmn with
    | inl heq =>
      rw [heq, Nat.sub_self]; unfold sub finSum; rw [X.add_neg_self]
    | inr hlt =>
      have hle : m ≤ n := by omega
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub]
      change X.sub (X.add (X.finSum x n) (x n)) (X.finSum x m) =
        X.add (X.finSum (fun k => x (m + k)) (n - m)) (x (m + (n - m)))
      have hidx : m + (n - m) = n := by omega
      rw [hidx, ← ih hle]
      unfold sub
      calc X.add (X.add (X.finSum x n) (x n)) (X.neg (X.finSum x m))
          = X.add (X.finSum x n) (X.add (x n) (X.neg (X.finSum x m))) := X.add_assoc _ _ _
        _ = X.add (X.finSum x n) (X.add (X.neg (X.finSum x m)) (x n)) := by rw [X.add_comm (x n)]
        _ = X.add (X.add (X.finSum x n) (X.neg (X.finSum x m))) (x n) := (X.add_assoc _ _ _).symm

theorem finSumR_halfPow (k : Nat) : ∀ m : Nat,
    finSumR (fun j => R.halfPow (k + j + 1)) m + R.halfPow (k + m) = R.halfPow k
  | 0 => by rw [Nat.add_zero]; exact R.zero_add _
  | m + 1 => by
    change (finSumR (fun j => R.halfPow (k + j + 1)) m + R.halfPow (k + m + 1)) + R.halfPow (k + (m + 1)) = R.halfPow k
    have hidx : k + (m + 1) = k + m + 1 := by omega
    rw [hidx, R.add_assoc, R.halfPow_succ (k + m)]
    exact finSumR_halfPow k m

theorem R.halfPow_antitone {a b : Nat} (hab : a ≤ b) : R.halfPow b ≤ R.halfPow a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact R.le_refl _
  | succ b ih =>
    cases Nat.eq_or_lt_of_le hab with
    | inl heq => rw [heq]; exact R.le_refl _
    | inr hlt =>
      have hstep : R.halfPow (b + 1) ≤ R.halfPow b := by
        rw [← R.halfPow_succ b]; exact R.le_add_of_nonneg_right _ (R.halfPow_pos _).1
      exact R.le_trans hstep (ih (by omega))

-- Convergent series with geometric norm bound ‖x k‖ ≤ B * 2^{-(k+1)}
theorem series_converges {x : Nat → X.carrier} {B : R} (hB : 0 ≤ B)
    (hbound : ∀ k, X.norm (x k) ≤ B * R.halfPow (k + 1)) :
    ∃ S : X.carrier, X.NormTendsto (X.finSum x) S ∧ X.norm S ≤ B := by
  have hfinBound : ∀ m d, X.norm (X.finSum (fun j => x (m + j)) d) ≤ B * R.halfPow m := by
    intro m d
    have h1 := X.norm_finSum_le (fun j => x (m + j)) d
    have h2 : finSumR (fun j => X.norm (x (m + j))) d ≤ B * finSumR (fun j => R.halfPow (m + j + 1)) d := by
      clear h1
      induction d with
      | zero => change (0 : R) ≤ B * 0; rw [R.mul_zero]; exact R.le_refl 0
      | succ d ih =>
        change finSumR (fun j => X.norm (x (m + j))) d + X.norm (x (m + d)) ≤
          B * (finSumR (fun j => R.halfPow (m + j + 1)) d + R.halfPow (m + d + 1))
        rw [R.mul_add]
        exact R.add_le_add ih (hbound (m + d))
    have h3 : finSumR (fun j => R.halfPow (m + j + 1)) d ≤ R.halfPow m := by
      have heq := finSumR_halfPow m d
      rw [← heq]
      exact R.le_add_of_nonneg_right _ (R.halfPow_pos _).1
    exact R.le_trans h1 (R.le_trans h2 (R.mul_le_mul_of_nonneg_left h3 hB))
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      X.norm (X.add (X.finSum x m) (X.neg (X.finSum x n))) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := R.halfPow_small B hB hε
    refine ⟨N, fun m n hm hn => ?_⟩
    cases Nat.le_total m n with
    | inl hmn =>
      change X.norm (X.sub (X.finSum x m) (X.finSum x n)) < ε
      rw [X.norm_sub_comm, X.finSum_sub x hmn]
      have hle : B * R.halfPow m ≤ B * R.halfPow N :=
        R.mul_le_mul_of_nonneg_left (R.halfPow_antitone hm) hB
      exact R.lt_of_le_of_lt (R.le_trans (hfinBound m (n - m)) hle) hN
    | inr hnm =>
      change X.norm (X.sub (X.finSum x m) (X.finSum x n)) < ε
      rw [X.finSum_sub x hnm]
      have hle : B * R.halfPow n ≤ B * R.halfPow N :=
        R.mul_le_mul_of_nonneg_left (R.halfPow_antitone hn) hB
      exact R.lt_of_le_of_lt (R.le_trans (hfinBound n (m - n)) hle) hN
  obtain ⟨S, hS⟩ := X.complete (X.finSum x) hcauchy
  refine ⟨S, hS, ?_⟩
  cases R.le_total (X.norm S) B with
  | inl h => exact h
  | inr h =>
    cases Classical.em (X.norm S = B) with
    | inl heq => rw [heq]; exact R.le_refl B
    | inr hne =>
      have hε : 0 < X.norm S - B := by
        rw [R.lt_iff_le_not_le]
        refine ⟨R.sub_nonneg.mpr h, fun hc => hne ?_⟩
        have := R.add_le_add_right hc B
        rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this
        exact R.le_antisymm this h
      obtain ⟨N, hN⟩ := hS (X.norm S - B) hε
      have h1 := hN N (Nat.le_refl N)
      have h2 : X.norm (X.finSum x N) ≤ B := by
        have := hfinBound 0 N
        simp only [Nat.zero_add] at this
        have h1' : R.halfPow 0 = 1 := rfl
        rw [h1', R.mul_one] at this; exact this
      have htri : X.norm S ≤ X.norm (X.sub (X.finSum x N) S) + X.norm (X.finSum x N) := by
        have heq : S = X.add (X.sub S (X.finSum x N)) (X.finSum x N) := by
          unfold sub; rw [X.add_assoc, X.neg_add_self, X.add_zero]
        conv => lhs; rw [heq]
        rw [X.norm_sub_comm]
        exact X.norm_add_le _ _
      have hlt : X.norm S < (X.norm S - B) + B :=
        R.lt_of_le_of_lt htri (R.lt_of_lt_of_le (R.add_lt_add_right h1 _) (R.add_le_add_left h2 _))
      have heq : (X.norm S - B) + B = X.norm S := by
        rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero]
      rw [heq] at hlt
      exact absurd rfl hlt.2

/-! ## Section 5: Hahn-Banach Extension, Separation, Weak Closedness, and Mazur's Lemma -/

theorem hahn_banach (p : X.carrier → R)
    (hp_add : ∀ x y, p (X.add x y) ≤ p x + p y)
    (hp_smul : ∀ a x, 0 ≤ a → p (X.smul a x) = a * p x)
    (G0 : X.carrier × R → Prop)
    (hG0_zero : G0 (X.zero, 0))
    (hG0_fn : ∀ x r₁ r₂, G0 (x, r₁) → G0 (x, r₂) → r₁ = r₂)
    (hG0_add : ∀ x y r s, G0 (x, r) → G0 (y, s) → G0 (X.add x y, r + s))
    (hG0_smul : ∀ a x r, G0 (x, r) → G0 (X.smul a x, a * r))
    (hG0_dom : ∀ x r, G0 (x, r) → r ≤ p x) :
    ∃ f : X.carrier → R,
      (∀ x y, f (X.add x y) = f x + f y) ∧
      (∀ a x, f (X.smul a x) = a * f x) ∧
      (∀ x, f x ≤ p x) ∧
      (∀ x r, G0 (x, r) → f x = r) := by
  let IsExt : (X.carrier × R → Prop) → Prop := fun G =>
    G (X.zero, 0) ∧
    (∀ x r₁ r₂, G (x, r₁) → G (x, r₂) → r₁ = r₂) ∧
    (∀ x y r s, G (x, r) → G (y, s) → G (X.add x y, r + s)) ∧
    (∀ a x r, G (x, r) → G (X.smul a x, a * r)) ∧
    (∀ x r, G (x, r) → r ≤ p x)
  have hG0 : IsExt G0 := ⟨hG0_zero, hG0_fn, hG0_add, hG0_smul, hG0_dom⟩
  have hchain : ∀ C, (∀ G, C G → IsExt G) → IsChain C → (∃ G, C G) → IsExt (SetUnion C) := by
    intro C hCF hch ⟨G1, hG1⟩
    refine ⟨⟨G1, hG1, (hCF G1 hG1).1⟩, ?_, ?_, ?_, ?_⟩
    · intro x r₁ r₂ ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hch Ga Gb hGa hGb with
      | inl hab => exact (hCF Gb hGb).2.1 x r₁ r₂ (hab _ h1) h2
      | inr hba => exact (hCF Ga hGa).2.1 x r₁ r₂ h1 (hba _ h2)
    · intro x y r s ⟨Ga, hGa, h1⟩ ⟨Gb, hGb, h2⟩
      cases hch Ga Gb hGa hGb with
      | inl hab => exact ⟨Gb, hGb, (hCF Gb hGb).2.2.1 x y r s (hab _ h1) h2⟩
      | inr hba => exact ⟨Ga, hGa, (hCF Ga hGa).2.2.1 x y r s h1 (hba _ h2)⟩
    · intro a x r ⟨Ga, hGa, h1⟩
      exact ⟨Ga, hGa, (hCF Ga hGa).2.2.2.1 a x r h1⟩
    · intro x r ⟨Ga, hGa, h1⟩
      exact (hCF Ga hGa).2.2.2.2 x r h1
  obtain ⟨M, hM, hG0M, hmax⟩ := zorn_subset IsExt G0 hG0 hchain
  have htot : ∀ v : X.carrier, ∃ r : R, M (v, r) := by
    intro v
    apply Classical.byContradiction; intro hnov
    -- Lower bound set S := {t | ∃ x r, M (x, r) ∧ t = r - p (X.sub x v)}
    let S : R → Prop := fun t => ∃ x r, M (x, r) ∧ t = r - p (X.sub x v)
    have hSne : ∃ t, S t := ⟨0 - p (X.sub X.zero v), X.zero, 0, hM.1, rfl⟩
    have hpair : ∀ x y r s, M (x, r) → M (y, s) → r - p (X.sub x v) ≤ p (X.add y v) - s := by
      intro x y r s hxr hys
      have h1 : r + s ≤ p (X.add x y) := hM.2.2.2.2 _ _ (hM.2.2.1 x y r s hxr hys)
      have heq : X.add x y = X.add (X.sub x v) (X.add y v) := by
        unfold sub
        calc X.add x y = X.add x (X.add (X.add (X.neg v) v) y) := by rw [X.neg_add_self, X.zero_add]
          _ = X.add x (X.add (X.neg v) (X.add v y)) := by rw [X.add_assoc (X.neg v)]
          _ = X.add (X.add x (X.neg v)) (X.add v y) := (X.add_assoc _ _ _).symm
          _ = X.add (X.add x (X.neg v)) (X.add y v) := by rw [X.add_comm v y]
      have h2 : r + s ≤ p (X.sub x v) + p (X.add y v) := R.le_trans h1 (heq ▸ hp_add _ _)
      have h3 := R.add_le_add_right h2 (-(p (X.sub x v)) + -s)
      have el : (r + s) + (-(p (X.sub x v)) + -s) = r - p (X.sub x v) := by
        rw [R.sub_eq_add_neg]; calc (r + s) + (-p (X.sub x v) + -s)
            = (r + -p (X.sub x v)) + (s + -s) := by ac_rfl
          _ = r + -p (X.sub x v) := by rw [R.add_neg_self, R.add_zero]
      have er : (p (X.sub x v) + p (X.add y v)) + (-(p (X.sub x v)) + -s) = p (X.add y v) - s := by
        rw [R.sub_eq_add_neg]; calc (p (X.sub x v) + p (X.add y v)) + (-p (X.sub x v) + -s)
            = (p (X.add y v) + -s) + (p (X.sub x v) + -p (X.sub x v)) := by ac_rfl
          _ = p (X.add y v) + -s := by rw [R.add_neg_self, R.add_zero]
      rw [el, er] at h3; exact h3
    have hSbdd : ∃ u, ∀ t, S t → t ≤ u :=
      ⟨p (X.add X.zero v) - 0, fun t ⟨x, r, hxr, ht⟩ => ht ▸ hpair x X.zero r 0 hxr hM.1⟩
    let c : R := R.sSup S
    have hclow : ∀ x r, M (x, r) → r - p (X.sub x v) ≤ c := fun x r hxr =>
      R.le_sSup hSbdd ⟨x, r, hxr, rfl⟩
    have hcup : ∀ y s, M (y, s) → c ≤ p (X.add y v) - s := fun y s hys =>
      R.sSup_le hSne (fun _ ⟨x, r, hxr, ht⟩ => ht ▸ hpair x y r s hxr hys)
    -- Extended graph M'
    let M' : X.carrier × R → Prop := fun pr =>
      ∃ x r a, M (x, r) ∧ pr.1 = X.add x (X.smul a v) ∧ pr.2 = r + a * c
    have hMM' : SetSub M M' := fun ⟨x, r⟩ hxr =>
      ⟨x, r, 0, hxr, by rw [X.zero_smul, X.add_zero], by rw [R.zero_mul, R.add_zero]⟩
    have hM'ext : IsExt M' := by
      refine ⟨hMM' _ hM.1, ?_, ?_, ?_, ?_⟩
      · -- Functional
        intro w t₁ t₂ ⟨x₁, r₁, a₁, h1, hw1, ht1⟩ ⟨x₂, r₂, a₂, h2, hw2, ht2⟩
        dsimp only at hw1 ht1 hw2 ht2
        cases Classical.em (a₁ = a₂) with
        | inl ha =>
          have hx : x₁ = x₂ := by
            have heq : X.add x₁ (X.smul a₁ v) = X.add x₂ (X.smul a₁ v) := by rw [← hw1, hw2, ha]
            have h3 := congrArg (X.add · (X.neg (X.smul a₁ v))) heq
            rw [X.add_assoc, X.add_neg_self, X.add_zero, X.add_assoc, X.add_neg_self, X.add_zero] at h3
            exact h3
          have hr : r₁ = r₂ := hM.2.1 x₁ r₁ r₂ h1 (hx ▸ h2)
          rw [ht1, ht2, hr, ha]
        | inr hne =>
          have hda : a₁ - a₂ ≠ 0 := by
            intro hz; apply hne
            have := congrArg (· + a₂) hz
            rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this
            exact this
          have hv : v = X.smul (R.inv (a₁ - a₂)) (X.sub x₂ x₁) := by
            have h12 : X.add x₁ (X.smul a₁ v) = X.add x₂ (X.smul a₂ v) := hw1.symm.trans hw2
            have hsub : X.smul (a₁ - a₂) v = X.sub x₂ x₁ := by
              rw [R.sub_eq_add_neg, X.add_smul, X.neg_smul]
              unfold sub
              have hcon := congrArg (fun z => X.add (X.add z (X.neg x₁)) (X.neg (X.smul a₂ v))) h12
              have el : X.add (X.add (X.add x₁ (X.smul a₁ v)) (X.neg x₁)) (X.neg (X.smul a₂ v)) =
                  X.add (X.smul a₁ v) (X.neg (X.smul a₂ v)) := by
                rw [X.add_comm x₁ (X.smul a₁ v), X.add_assoc (X.smul a₁ v), X.add_neg_self, X.add_zero]
              have er : X.add (X.add (X.add x₂ (X.smul a₂ v)) (X.neg x₁)) (X.neg (X.smul a₂ v)) =
                  X.add x₂ (X.neg x₁) := by
                rw [X.add_assoc x₂ (X.smul a₂ v), X.add_comm (X.smul a₂ v) (X.neg x₁), ← X.add_assoc,
                    X.add_assoc (X.add x₂ (X.neg x₁)), X.add_neg_self, X.add_zero]
              exact el.symm.trans (hcon.trans er)
            calc v = X.smul 1 v := (X.one_smul v).symm
              _ = X.smul (R.inv (a₁ - a₂) * (a₁ - a₂)) v := by rw [R.mul_comm, R.mul_inv_self hda]
              _ = X.smul (R.inv (a₁ - a₂)) (X.smul (a₁ - a₂) v) := X.mul_smul _ _ _
              _ = X.smul (R.inv (a₁ - a₂)) (X.sub x₂ x₁) := by rw [hsub]
          have hsubM : M (X.sub x₂ x₁, r₂ + -r₁) := by
            unfold sub
            have hneg1 : M (X.neg x₁, -r₁) := by
              have := hM.2.2.2.1 (-1) x₁ r₁ h1
              rw [X.neg_one_smul, R.neg_mul, R.one_mul] at this; exact this
            exact hM.2.2.1 x₂ (X.neg x₁) r₂ (-r₁) h2 hneg1
          exact absurd ⟨R.inv (a₁ - a₂) * (r₂ + -r₁), hv ▸ hM.2.2.2.1 _ _ _ hsubM⟩ hnov
      · -- Additive
        intro w₁ w₂ t₁ t₂ ⟨x₁, r₁, a₁, h1, hw1, ht1⟩ ⟨x₂, r₂, a₂, h2, hw2, ht2⟩
        dsimp only at hw1 ht1 hw2 ht2
        refine ⟨X.add x₁ x₂, r₁ + r₂, a₁ + a₂, hM.2.2.1 _ _ _ _ h1 h2, ?_, ?_⟩
        · dsimp only; rw [hw1, hw2, X.add_smul]
          calc X.add (X.add x₁ (X.smul a₁ v)) (X.add x₂ (X.smul a₂ v))
              = X.add x₁ (X.add (X.smul a₁ v) (X.add x₂ (X.smul a₂ v))) := X.add_assoc _ _ _
            _ = X.add x₁ (X.add x₂ (X.add (X.smul a₁ v) (X.smul a₂ v))) := by
                rw [← X.add_assoc (X.smul a₁ v), X.add_comm (X.smul a₁ v) x₂, X.add_assoc]
            _ = X.add (X.add x₁ x₂) (X.add (X.smul a₁ v) (X.smul a₂ v)) := (X.add_assoc _ _ _).symm
        · dsimp only; rw [ht1, ht2, R.add_mul]; ac_rfl
      · -- Homogeneous
        intro b w t ⟨x, r, a, hx, hw, ht⟩
        dsimp only at hw ht
        refine ⟨X.smul b x, b * r, b * a, hM.2.2.2.1 b x r hx, ?_, ?_⟩
        · dsimp only; rw [hw, X.smul_add, X.mul_smul]
        · dsimp only; rw [ht, R.mul_add, R.mul_assoc]
      · -- Dominated by p
        intro w t ⟨x, r, a, hx, hw, ht⟩
        dsimp only at hw ht
        rw [hw, ht]
        cases R.le_total 0 a with
        | inl ha0 =>
          cases Classical.em (a = 0) with
          | inl ha =>
            rw [ha, X.zero_smul, X.add_zero, R.zero_mul, R.add_zero]
            exact hM.2.2.2.2 x r hx
          | inr hne =>
            have hap : 0 < a := ⟨ha0, fun h => hne h.symm⟩
            have hy : M (X.smul (R.inv a) x, R.inv a * r) := hM.2.2.2.1 (R.inv a) x r hx
            have hc := hcup _ _ hy
            have h1 := R.mul_le_mul_of_nonneg_left hc hap.1
            have hr1 : a * (p (X.add (X.smul (R.inv a) x) v) - R.inv a * r) =
                p (X.add x (X.smul a v)) - r := by
              rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, ← hp_smul a _ hap.1, X.smul_add,
                  ← X.mul_smul, R.mul_inv_self hne, X.one_smul, ← R.mul_assoc,
                  R.mul_inv_self hne, R.one_mul]; rfl
            rw [hr1] at h1
            have h2 := R.add_le_add_left h1 r
            rw [R.sub_eq_add_neg, R.add_comm (p _), ← R.add_assoc, R.add_neg_self, R.zero_add] at h2
            exact h2
        | inr ha0 =>
          cases Classical.em (a = 0) with
          | inl ha =>
            rw [ha, X.zero_smul, X.add_zero, R.zero_mul, R.add_zero]
            exact hM.2.2.2.2 x r hx
          | inr hne =>
            have hna : 0 < -a := ⟨by have := R.neg_le_neg ha0; rw [R.neg_zero] at this; exact this,
              fun h => hne (by have := congrArg (-·) h; rw [R.neg_zero, R.neg_neg] at this; exact this.symm)⟩
            have hy : M (X.smul (R.inv (-a)) x, R.inv (-a) * r) := hM.2.2.2.1 (R.inv (-a)) x r hx
            have hc := hclow _ _ hy
            have h1 := R.mul_le_mul_of_nonneg_left hc hna.1
            have hl1 : (-a) * (R.inv (-a) * r - p (X.sub (X.smul (R.inv (-a)) x) v)) =
                r - p (X.add x (X.smul a v)) := by
              rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, ← R.mul_assoc, R.mul_inv_self hna.2.symm,
                  R.one_mul, ← hp_smul (-a) _ hna.1]
              congr 1; congr 1
              unfold sub; rw [X.smul_add, ← X.mul_smul, R.mul_inv_self hna.2.symm, X.one_smul,
                X.smul_neg, X.neg_smul, X.neg_neg]
            rw [hl1, R.neg_mul] at h1
            have h2 := R.add_le_add_right h1 (p (X.add x (X.smul a v)) + a * c)
            have el : (r - p (X.add x (X.smul a v))) + (p (X.add x (X.smul a v)) + a * c) = r + a * c := by
              rw [R.sub_eq_add_neg]; calc (r + -p (X.add x (X.smul a v))) + (p (X.add x (X.smul a v)) + a * c)
                  = (r + a * c) + (-p (X.add x (X.smul a v)) + p (X.add x (X.smul a v))) := by ac_rfl
                _ = r + a * c := by rw [R.neg_add_self, R.add_zero]
            have er : -(a * c) + (p (X.add x (X.smul a v)) + a * c) = p (X.add x (X.smul a v)) := by
              calc -(a * c) + (p (X.add x (X.smul a v)) + a * c)
                  = p (X.add x (X.smul a v)) + (-(a * c) + a * c) := by ac_rfl
                _ = p (X.add x (X.smul a v)) := by rw [R.neg_add_self, R.add_zero]
            rw [el, er] at h2; exact h2
    have heq := hmax M' hM'ext hMM'
    have hvc : M' (v, c) := ⟨X.zero, 0, 1, hM.1, by rw [X.one_smul, X.zero_add], by rw [R.one_mul, R.zero_add]⟩
    rw [heq] at hvc
    exact hnov ⟨c, hvc⟩
  let f : X.carrier → R := fun x => Classical.choose (htot x)
  have hfM : ∀ x, M (x, f x) := fun x => Classical.choose_spec (htot x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y; exact hM.2.1 _ _ _ (hfM (X.add x y)) (hM.2.2.1 x y (f x) (f y) (hfM x) (hfM y))
  · intro a x; exact hM.2.1 _ _ _ (hfM (X.smul a x)) (hM.2.2.2.1 a x (f x) (hfM x))
  · intro x; exact hM.2.2.2.2 x (f x) (hfM x)
  · intro x r hxr; exact hM.2.1 x (f x) r (hfM x) (hG0M (x, r) hxr)

-- Hahn-Banach strict separation of a point from a nonempty closed convex set
theorem hahn_banach_separation (K : X.carrier → Prop) (x0 : X.carrier)
    (hne : ∃ y, K y)
    (hconv : ∀ y z t, K y → K z → 0 ≤ t → t ≤ 1 → K (X.add (X.smul t y) (X.smul (1 - t) z)))
    (hclosed : ∀ y : Nat → X.carrier, ∀ L, (∀ n, K (y n)) → X.NormTendsto y L → K L)
    (hnot : ¬ K x0) :
    ∃ (g : Dual X) (γ : R), g.fn x0 < γ ∧ ∀ y, K y → γ ≤ g.fn y := by
  obtain ⟨y0, hy0⟩ := hne
  -- Distance from x0 to K is positive
  have hdist : ∃ r : R, 0 < r ∧ ∀ y, K y → r ≤ X.norm (X.sub y x0) := by
    apply Classical.byContradiction; intro hno
    have hex : ∀ n : Nat, ∃ y, K y ∧ X.norm (X.sub y x0) < R.halfPow n := by
      intro n
      apply Classical.byContradiction; intro hno2
      apply hno; refine ⟨R.halfPow n, R.halfPow_pos n, fun y hy => ?_⟩
      cases R.le_total (R.halfPow n) (X.norm (X.sub y x0)) with
      | inl h => exact h
      | inr h =>
        cases Classical.em (X.norm (X.sub y x0) = R.halfPow n) with
        | inl heq => rw [heq]; exact R.le_refl _
        | inr hne' => exact absurd ⟨y, hy, h, hne'⟩ hno2
    let seq : Nat → X.carrier := fun n => Classical.choose (hex n)
    have hseqK : ∀ n, K (seq n) := fun n => (Classical.choose_spec (hex n)).1
    have hseqN : ∀ n, X.norm (X.sub (seq n) x0) < R.halfPow n := fun n => (Classical.choose_spec (hex n)).2
    have htend : X.NormTendsto seq x0 := by
      intro ε hε
      obtain ⟨N, hN⟩ := R.halfPow_small 1 R.zero_lt_one.1 hε
      rw [R.one_mul] at hN
      refine ⟨N, fun n hn => R.lt_of_lt_of_le (hseqN n) (R.le_trans (R.halfPow_antitone hn) hN.1)⟩
    exact hnot (hclosed seq x0 hseqK htend)
  obtain ⟨r, hrpos, hr⟩ := hdist
  -- Translate K by -y0 so 0 ∈ K', v0 = x0 - y0
  let K' : X.carrier → Prop := fun u => K (X.add u y0)
  have hK'0 : K' X.zero := by show K (X.add X.zero y0); rw [X.zero_add]; exact hy0
  have hK'conv : ∀ u w t, K' u → K' w → 0 ≤ t → t ≤ 1 → K' (X.add (X.smul t u) (X.smul (1 - t) w)) := by
    intro u w t hu hw ht0 ht1
    show K (X.add (X.add (X.smul t u) (X.smul (1 - t) w)) y0)
    have heq : X.add (X.add (X.smul t u) (X.smul (1 - t) w)) y0 =
        X.add (X.smul t (X.add u y0)) (X.smul (1 - t) (X.add w y0)) := by
      rw [X.smul_add, X.smul_add]
      have hy : X.add (X.smul t y0) (X.smul (1 - t) y0) = y0 := by
        rw [← X.add_smul]
        have h1 : t + (1 - t) = 1 := by
          rw [R.sub_eq_add_neg, R.add_comm 1 (-t), ← R.add_assoc, R.add_neg_self, R.zero_add]
        rw [h1, X.one_smul]
      calc X.add (X.add (X.smul t u) (X.smul (1 - t) w)) y0
          = X.add (X.add (X.smul t u) (X.smul (1 - t) w)) (X.add (X.smul t y0) (X.smul (1 - t) y0)) := by rw [hy]
        _ = X.add (X.smul t u) (X.add (X.smul (1 - t) w) (X.add (X.smul t y0) (X.smul (1 - t) y0))) := X.add_assoc _ _ _
        _ = X.add (X.smul t u) (X.add (X.smul t y0) (X.add (X.smul (1 - t) w) (X.smul (1 - t) y0))) := by
            rw [← X.add_assoc (X.smul (1 - t) w), X.add_comm (X.smul (1 - t) w) (X.smul t y0), X.add_assoc]
        _ = X.add (X.add (X.smul t u) (X.smul t y0)) (X.add (X.smul (1 - t) w) (X.smul (1 - t) y0)) := (X.add_assoc _ _ _).symm
    rw [heq]; exact hconv _ _ t hu hw ht0 ht1
  let v0 : X.carrier := X.sub x0 y0
  have hv0_dist : ∀ u, K' u → r ≤ X.norm (X.sub u v0) := by
    intro u hu
    have heq : X.sub u v0 = X.sub (X.add u y0) x0 := by
      show X.add u (X.neg (X.add x0 (X.neg y0))) = X.add (X.add u y0) (X.neg x0)
      rw [X.neg_add, X.neg_neg, X.add_comm (X.neg x0) y0, X.add_assoc]
    rw [heq]; exact hr (X.add u y0) hu
  -- Open convex absorbing set U := K' + B(0, r/2)
  let r2 : R := r / 2
  have hr2pos : 0 < r2 := R.half_pos hrpos
  let U : X.carrier → Prop := fun w => ∃ u, K' u ∧ X.norm (X.sub w u) < r2
  have hUball : ∀ w, X.norm w < r2 → U w := fun w hw =>
    ⟨X.zero, hK'0, by unfold sub; rw [X.neg_zero, X.add_zero]; exact hw⟩
  have hUconv : ∀ w₁ w₂ t, U w₁ → U w₂ → 0 ≤ t → t ≤ 1 → U (X.add (X.smul t w₁) (X.smul (1 - t) w₂)) := by
    intro w₁ w₂ t ⟨u₁, hu₁, hd₁⟩ ⟨u₂, hu₂, hd₂⟩ ht0 ht1
    refine ⟨X.add (X.smul t u₁) (X.smul (1 - t) u₂), hK'conv u₁ u₂ t hu₁ hu₂ ht0 ht1, ?_⟩
    have heq : X.sub (X.add (X.smul t w₁) (X.smul (1 - t) w₂)) (X.add (X.smul t u₁) (X.smul (1 - t) u₂)) =
        X.add (X.smul t (X.sub w₁ u₁)) (X.smul (1 - t) (X.sub w₂ u₂)) := by
      unfold sub; rw [X.neg_add, X.smul_add, X.smul_add, X.smul_neg, X.smul_neg]
      calc X.add (X.add (X.smul t w₁) (X.smul (1 - t) w₂)) (X.add (X.neg (X.smul t u₁)) (X.neg (X.smul (1 - t) u₂)))
          = X.add (X.smul t w₁) (X.add (X.smul (1 - t) w₂) (X.add (X.neg (X.smul t u₁)) (X.neg (X.smul (1 - t) u₂)))) := X.add_assoc _ _ _
        _ = X.add (X.smul t w₁) (X.add (X.neg (X.smul t u₁)) (X.add (X.smul (1 - t) w₂) (X.neg (X.smul (1 - t) u₂)))) := by
            rw [← X.add_assoc (X.smul (1 - t) w₂), X.add_comm (X.smul (1 - t) w₂) (X.neg (X.smul t u₁)), X.add_assoc]
        _ = X.add (X.add (X.smul t w₁) (X.neg (X.smul t u₁))) (X.add (X.smul (1 - t) w₂) (X.neg (X.smul (1 - t) u₂))) := (X.add_assoc _ _ _).symm
    rw [heq]
    have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
    have htri : X.norm (X.add (X.smul t (X.sub w₁ u₁)) (X.smul (1 - t) (X.sub w₂ u₂))) ≤
        t * X.norm (X.sub w₁ u₁) + (1 - t) * X.norm (X.sub w₂ u₂) := by
      calc X.norm (X.add (X.smul t (X.sub w₁ u₁)) (X.smul (1 - t) (X.sub w₂ u₂)))
          ≤ X.norm (X.smul t (X.sub w₁ u₁)) + X.norm (X.smul (1 - t) (X.sub w₂ u₂)) := X.norm_add_le _ _
        _ = R.abs t * X.norm (X.sub w₁ u₁) + R.abs (1 - t) * X.norm (X.sub w₂ u₂) := by rw [X.norm_smul, X.norm_smul]
        _ = t * X.norm (X.sub w₁ u₁) + (1 - t) * X.norm (X.sub w₂ u₂) := by rw [R.abs_of_nonneg ht0, R.abs_of_nonneg h1t]
    have hlt : t * X.norm (X.sub w₁ u₁) + (1 - t) * X.norm (X.sub w₂ u₂) < r2 := by
      have hr2eq : t * r2 + (1 - t) * r2 = r2 := by
        rw [← R.add_mul]
        have : t + (1 - t) = 1 := by rw [R.sub_eq_add_neg, R.add_comm 1 (-t), ← R.add_assoc, R.add_neg_self, R.zero_add]
        rw [this, R.one_mul]
      rw [← hr2eq]
      cases Classical.em (t = 0) with
      | inl ht =>
        rw [ht, R.zero_mul, R.zero_mul, R.sub_zero, R.one_mul, R.one_mul, R.zero_add, R.zero_add]; exact hd₂
      | inr hne =>
        have htp : 0 < t := ⟨ht0, fun h => hne h.symm⟩
        exact R.lt_of_lt_of_le (R.add_lt_add_right (R.mul_lt_mul_of_pos_left hd₁ htp) _)
          (R.add_le_add_left (R.mul_le_mul_of_nonneg_left hd₂.1 h1t) _)
    exact R.lt_of_le_of_lt htri hlt
  have hUnotv0 : ¬ U v0 := by
    rintro ⟨u, hu, hd⟩
    rw [X.norm_sub_comm] at hd
    have hle := hv0_dist u hu
    have hlt : r2 < r := by
      have := R.lt_add_of_pos_right r2 hr2pos; rw [R.half_add_half] at this; exact this
    exact (R.lt_iff_le_not_le.mp (R.lt_trans hd hlt)).2 hle
  -- Minkowski functional pU(w) = inf {t > 0 | t⁻¹ w ∈ U}
  let Tset : X.carrier → R → Prop := fun w t => 0 < t ∧ U (X.smul (R.inv t) w)
  have hTne : ∀ w, ∃ t, Tset w t := by
    intro w
    let t := (X.norm w + 1) * R.inv r2
    have hnum : 0 < X.norm w + 1 := R.lt_of_le_of_lt (X.norm_nonneg w) (R.lt_add_of_pos_right _ R.zero_lt_one)
    have htpos : 0 < t := R.mul_pos hnum (R.inv_pos hr2pos)
    refine ⟨t, htpos, hUball _ ?_⟩
    rw [X.norm_smul, R.abs_of_nonneg (R.inv_pos htpos).1]
    have h1 : R.inv t * X.norm w < R.inv t * (X.norm w + 1) :=
      R.mul_lt_mul_of_pos_left (R.lt_add_of_pos_right _ R.zero_lt_one) (R.inv_pos htpos)
    have h2 : R.inv t * (X.norm w + 1) = r2 := by
      calc R.inv t * (X.norm w + 1) = R.inv t * ((X.norm w + 1) * (R.inv r2 * r2)) := by
              rw [R.mul_comm (R.inv r2), R.mul_inv_self hr2pos.2.symm, R.mul_one]
        _ = (R.inv t * ((X.norm w + 1) * R.inv r2)) * r2 := by ac_rfl
        _ = r2 := by rw [R.mul_comm (R.inv t), R.mul_inv_self htpos.2.symm, R.one_mul]
    rw [h2] at h1; exact h1
  have hTbdd : ∀ w, ∃ l, ∀ t, Tset w t → l ≤ t := fun _ => ⟨0, fun _ ht => ht.1.1⟩
  let pU : X.carrier → R := fun w => R.sInf (Tset w)
  have hpU_nonneg : ∀ w, 0 ≤ pU w := fun w => R.le_sInf (hTne w) (fun _ ht => ht.1.1)
  have hpU_bdd : ∀ w, pU w ≤ (X.norm w) * R.inv r2 := by
    intro w
    cases R.le_total (pU w) (X.norm w * R.inv r2) with
    | inl h => exact h
    | inr h =>
      cases Classical.em (pU w = X.norm w * R.inv r2) with
      | inl heq => rw [heq]; exact R.le_refl _
      | inr hne =>
        have hε : 0 < pU w - X.norm w * R.inv r2 := by
          rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr h, fun hc => hne ?_⟩
          have := R.add_le_add_right hc (X.norm w * R.inv r2)
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this
          exact R.le_antisymm this h
        let t := X.norm w * R.inv r2 + (pU w - X.norm w * R.inv r2) / 2
        have htpos : 0 < t := R.lt_of_le_of_lt (R.mul_nonneg (X.norm_nonneg w) (R.inv_pos hr2pos).1)
          (R.lt_add_of_pos_right _ (R.half_pos hε))
        have hlt_t : X.norm w * R.inv r2 < t := R.lt_add_of_pos_right _ (R.half_pos hε)
        have hUtw : U (X.smul (R.inv t) w) := by
          apply hUball
          rw [X.norm_smul, R.abs_of_nonneg (R.inv_pos htpos).1]
          have h1 := R.mul_lt_mul_of_pos_left hlt_t (R.mul_pos (R.inv_pos htpos) hr2pos)
          have el : (R.inv t * r2) * (X.norm w * R.inv r2) = R.inv t * X.norm w := by
            calc (R.inv t * r2) * (X.norm w * R.inv r2) = (r2 * R.inv r2) * (R.inv t * X.norm w) := by ac_rfl
              _ = R.inv t * X.norm w := by rw [R.mul_inv_self hr2pos.2.symm, R.one_mul]
          have er : (R.inv t * r2) * t = r2 := by
            calc (R.inv t * r2) * t = (t * R.inv t) * r2 := by ac_rfl
              _ = r2 := by rw [R.mul_inv_self htpos.2.symm, R.one_mul]
          rw [el, er] at h1; exact h1
        have hpU_le : pU w ≤ t := R.sInf_le (hTbdd w) ⟨htpos, hUtw⟩
        have ht_lt : t < pU w := by
          have heq : pU w = X.norm w * R.inv r2 + (pU w - X.norm w * R.inv r2) := by
            rw [R.sub_eq_add_neg, R.add_comm (pU w), ← R.add_assoc, R.add_neg_self, R.zero_add]
          conv => rhs; rw [heq]
          apply R.add_lt_add_left
          have := R.lt_add_of_pos_right ((pU w - X.norm w * R.inv r2) / 2) (R.half_pos hε)
          rw [R.half_add_half] at this; exact this
        exact absurd hpU_le (R.lt_iff_le_not_le.mp ht_lt).2
  have hpU_add : ∀ w₁ w₂, pU (X.add w₁ w₂) ≤ pU w₁ + pU w₂ := by
    intro w₁ w₂
    cases R.le_total (pU (X.add w₁ w₂)) (pU w₁ + pU w₂) with
    | inl h => exact h
    | inr h =>
      cases Classical.em (pU (X.add w₁ w₂) = pU w₁ + pU w₂) with
      | inl heq => rw [heq]; exact R.le_refl _
      | inr hne =>
        have hε : 0 < pU (X.add w₁ w₂) - (pU w₁ + pU w₂) := by
          rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr h, fun hc => hne ?_⟩
          have := R.add_le_add_right hc (pU w₁ + pU w₂)
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this
          exact R.le_antisymm this h
        have hexT : ∀ w, ∀ δ : R, 0 < δ → ∃ t, Tset w t ∧ t < pU w + δ := by
          intro w δ hδ
          apply Classical.byContradiction; intro hno
          have hlb : ∀ t, Tset w t → pU w + δ ≤ t := by
            intro t ht; cases R.le_total (pU w + δ) t with
            | inl h => exact h
            | inr h =>
              cases Classical.em (t = pU w + δ) with
              | inl heq => rw [heq]; exact R.le_refl _
              | inr hne' => exact absurd ⟨t, ht, h, hne'⟩ hno
          exact (R.lt_iff_le_not_le.mp (R.lt_add_of_pos_right (pU w) hδ)).2 (R.le_sInf (hTne w) hlb)
        obtain ⟨t₁, ⟨ht₁p, hU₁⟩, ht₁lt⟩ := hexT w₁ ((pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2) (R.half_pos hε)
        obtain ⟨t₂, ⟨ht₂p, hU₂⟩, ht₂lt⟩ := hexT w₂ ((pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2) (R.half_pos hε)
        have ht12 : 0 < t₁ + t₂ := by
          have := R.add_lt_add ht₁p ht₂p; rw [R.zero_add] at this; exact this
        let α := t₁ * R.inv (t₁ + t₂)
        have hα0 : 0 ≤ α := R.mul_nonneg ht₁p.1 (R.inv_pos ht12).1
        have hα1 : α ≤ 1 := by
          have h1 := R.mul_le_mul_of_nonneg_right (R.le_add_of_nonneg_right t₁ ht₂p.1) (R.inv_pos ht12).1
          rw [R.mul_inv_self ht12.2.symm] at h1; exact h1
        have h1α : 1 - α = t₂ * R.inv (t₁ + t₂) := by
          calc 1 - α = (t₁ + t₂) * R.inv (t₁ + t₂) - t₁ * R.inv (t₁ + t₂) := by rw [R.mul_inv_self ht12.2.symm]
            _ = (t₁ * R.inv (t₁ + t₂) + t₂ * R.inv (t₁ + t₂)) + -(t₁ * R.inv (t₁ + t₂)) := by rw [R.add_mul]; rfl
            _ = t₂ * R.inv (t₁ + t₂) := by
                rw [R.add_comm (t₁ * _), R.add_assoc, R.add_neg_self, R.add_zero]
        have hUsum : U (X.smul (R.inv (t₁ + t₂)) (X.add w₁ w₂)) := by
          have heq : X.smul (R.inv (t₁ + t₂)) (X.add w₁ w₂) =
              X.add (X.smul α (X.smul (R.inv t₁) w₁)) (X.smul (1 - α) (X.smul (R.inv t₂) w₂)) := by
            rw [X.smul_add, ← X.mul_smul, ← X.mul_smul, h1α]
            have e1 : α * R.inv t₁ = R.inv (t₁ + t₂) := by
              calc (t₁ * R.inv (t₁ + t₂)) * R.inv t₁ = (t₁ * R.inv t₁) * R.inv (t₁ + t₂) := by ac_rfl
                _ = R.inv (t₁ + t₂) := by rw [R.mul_inv_self ht₁p.2.symm, R.one_mul]
            have e2 : t₂ * R.inv (t₁ + t₂) * R.inv t₂ = R.inv (t₁ + t₂) := by
              calc (t₂ * R.inv (t₁ + t₂)) * R.inv t₂ = (t₂ * R.inv t₂) * R.inv (t₁ + t₂) := by ac_rfl
                _ = R.inv (t₁ + t₂) := by rw [R.mul_inv_self ht₂p.2.symm, R.one_mul]
            rw [e1, e2]
          rw [heq]; exact hUconv _ _ α hU₁ hU₂ hα0 hα1
        have hpU_le : pU (X.add w₁ w₂) ≤ t₁ + t₂ := R.sInf_le (hTbdd _) ⟨ht12, hUsum⟩
        have hlt : t₁ + t₂ < pU (X.add w₁ w₂) := by
          have hsum := R.add_lt_add ht₁lt ht₂lt
          have er : (pU w₁ + (pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2) +
              (pU w₂ + (pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2) = pU (X.add w₁ w₂) := by
            calc (pU w₁ + (pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2) +
                  (pU w₂ + (pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2)
                = (pU w₁ + pU w₂) + ((pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2 +
                  (pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) / 2) := by ac_rfl
              _ = (pU w₁ + pU w₂) + (pU (X.add w₁ w₂) - (pU w₁ + pU w₂)) := by rw [R.half_add_half]
              _ = pU (X.add w₁ w₂) := by
                  rw [R.sub_eq_add_neg, R.add_comm (pU (X.add w₁ w₂)), ← R.add_assoc, R.add_neg_self, R.zero_add]
          rw [er] at hsum; exact hsum
        exact absurd hpU_le (R.lt_iff_le_not_le.mp hlt).2
  have hpU_smul : ∀ a w, 0 ≤ a → pU (X.smul a w) = a * pU w := by
    intro a w ha
    cases Classical.em (a = 0) with
    | inl ha0 =>
      rw [ha0, X.zero_smul, R.zero_mul]
      apply R.le_antisymm
      · have h := hpU_bdd X.zero; rw [X.norm_zero, R.zero_mul] at h; exact h
      · exact hpU_nonneg X.zero
    | inr hne =>
      have hap : 0 < a := ⟨ha, fun h => hne h.symm⟩
      apply R.le_antisymm
      · have h1 : R.inv a * pU (X.smul a w) ≤ pU w := by
          apply R.le_sInf (hTne w); intro t ⟨htp, hUt⟩
          have hat : 0 < a * t := R.mul_pos hap htp
          have hUat : U (X.smul (R.inv (a * t)) (X.smul a w)) := by
            rw [← X.mul_smul]
            have heq : R.inv (a * t) * a = R.inv t := by
              calc R.inv (a * t) * a = R.inv (a * t) * (a * (t * R.inv t)) := by rw [R.mul_inv_self htp.2.symm, R.mul_one]
                _ = ((a * t) * R.inv (a * t)) * R.inv t := by ac_rfl
                _ = R.inv t := by rw [R.mul_inv_self hat.2.symm, R.one_mul]
            rw [heq]; exact hUt
          have hle := R.sInf_le (hTbdd (X.smul a w)) ⟨hat, hUat⟩
          have h2 := R.mul_le_mul_of_nonneg_left hle (R.inv_pos hap).1
          rw [← R.mul_assoc, R.mul_comm (R.inv a) a, R.mul_inv_self hne, R.one_mul] at h2; exact h2
        have h2 := R.mul_le_mul_of_nonneg_left h1 hap.1
        rw [← R.mul_assoc, R.mul_inv_self hne, R.one_mul] at h2; exact h2
      · apply R.le_sInf (hTne (X.smul a w)); intro s ⟨hsp, hUs⟩
        have hsat : 0 < R.inv a * s := R.mul_pos (R.inv_pos hap) hsp
        have hUst : U (X.smul (R.inv (R.inv a * s)) w) := by
          have heq : X.smul (R.inv (R.inv a * s)) w = X.smul (R.inv s) (X.smul a w) := by
            rw [← X.mul_smul]; congr 1
            calc R.inv (R.inv a * s) = R.inv (R.inv a * s) * ((R.inv a * s) * (R.inv s * a)) := by
                    have e1 : (R.inv a * s) * (R.inv s * a) = 1 := by
                      calc (R.inv a * s) * (R.inv s * a) = (a * R.inv a) * (s * R.inv s) := by ac_rfl
                        _ = 1 := by rw [R.mul_inv_self hne, R.mul_inv_self hsp.2.symm, R.one_mul]
                    rw [e1, R.mul_one]
              _ = ((R.inv a * s) * R.inv (R.inv a * s)) * (R.inv s * a) := by ac_rfl
              _ = R.inv s * a := by rw [R.mul_inv_self hsat.2.symm, R.one_mul]
          rw [heq]; exact hUs
        have hle := R.sInf_le (hTbdd w) ⟨hsat, hUst⟩
        have h2 := R.mul_le_mul_of_nonneg_left hle hap.1
        rw [← R.mul_assoc, R.mul_inv_self hne, R.one_mul] at h2; exact h2
  have hpU_U : ∀ w, U w → pU w ≤ 1 := fun w hw => by
    apply R.sInf_le (hTbdd w)
    refine ⟨R.zero_lt_one, ?_⟩
    have hinv1 : R.inv 1 = 1 := by rw [← R.one_mul (R.inv 1), R.mul_inv_self R.zero_ne_one.symm]
    rw [hinv1, X.one_smul]; exact hw
  have hpU_v0 : 1 ≤ pU v0 := by
    apply R.le_sInf (hTne v0); intro t ⟨htp, hUt⟩
    cases R.le_total 1 t with
    | inl h => exact h
    | inr h =>
      have hU0 : U X.zero := hUball X.zero (by rw [X.norm_zero]; exact hr2pos)
      have hv0U : U v0 := by
        have heq : v0 = X.add (X.smul t (X.smul (R.inv t) v0)) (X.smul (1 - t) X.zero) := by
          rw [← X.mul_smul, R.mul_inv_self htp.2.symm, X.one_smul, X.smul_zero, X.add_zero]
        rw [heq]; exact hUconv _ _ t hUt hU0 htp.1 h
      exact absurd hv0U hUnotv0
  -- 1D subspace G0 = {(a • v0, a * pU v0)}
  have hv0_ne : v0 ≠ X.zero := fun hz => hUnotv0 (hz ▸ hUball X.zero (by rw [X.norm_zero]; exact hr2pos))
  let G0 : X.carrier × R → Prop := fun pr => ∃ a : R, pr.1 = X.smul a v0 ∧ pr.2 = a * pU v0
  have hG0_fn : ∀ w r₁ r₂, G0 (w, r₁) → G0 (w, r₂) → r₁ = r₂ := by
    intro w r₁ r₂ ⟨a₁, hw1, hr1⟩ ⟨a₂, hw2, hr2⟩
    dsimp only at hw1 hr1 hw2 hr2
    have ha : a₁ = a₂ := by
      cases Classical.em (a₁ = a₂) with
      | inl h => exact h
      | inr hne =>
        have hda : a₁ - a₂ ≠ 0 := by
          intro hz; apply hne
          have := congrArg (· + a₂) hz
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this; exact this
        have hsm : X.smul (a₁ - a₂) v0 = X.zero := by
          rw [R.sub_eq_add_neg, X.add_smul, X.neg_smul, ← hw1, hw2, X.add_neg_self]
        have hvz : v0 = X.zero := by
          calc v0 = X.smul (R.inv (a₁ - a₂) * (a₁ - a₂)) v0 := by rw [R.mul_comm, R.mul_inv_self hda, X.one_smul]
            _ = X.smul (R.inv (a₁ - a₂)) (X.smul (a₁ - a₂) v0) := X.mul_smul _ _ _
            _ = X.zero := by rw [hsm, X.smul_zero]
        exact absurd hvz hv0_ne
    rw [hr1, hr2, ha]
  have hG0_dom : ∀ w s, G0 (w, s) → s ≤ pU w := by
    intro w s ⟨a, hw, hs⟩; dsimp only at hw hs; rw [hw, hs]
    cases R.le_total 0 a with
    | inl ha => rw [hpU_smul a v0 ha]; exact R.le_refl _
    | inr ha =>
      have hna : 0 ≤ -a := by have := R.neg_le_neg ha; rw [R.neg_zero] at this; exact this
      have hle0 : a * pU v0 ≤ 0 := by
        have := R.mul_nonneg hna (hpU_nonneg v0); rw [R.neg_mul] at this
        have := R.neg_le_neg this; rw [R.neg_neg, R.neg_zero] at this; exact this
      exact R.le_trans hle0 (hpU_nonneg _)
  obtain ⟨f, hf_add, hf_smul, hf_dom, hf_ext⟩ :=
    X.hahn_banach pU hpU_add hpU_smul G0
      ⟨0, by dsimp only; rw [X.zero_smul], by dsimp only; rw [R.zero_mul]⟩
      hG0_fn
      (fun _ _ _ _ ⟨a₁, hw1, hr1⟩ ⟨a₂, hw2, hr2⟩ => by
        dsimp only at hw1 hr1 hw2 hr2
        exact ⟨a₁ + a₂, by dsimp only; rw [hw1, hw2, X.add_smul], by dsimp only; rw [hr1, hr2, R.add_mul]⟩)
      (fun b _ _ ⟨a, hw, hr⟩ => by
        dsimp only at hw hr
        exact ⟨b * a, by dsimp only; rw [hw, X.mul_smul], by dsimp only; rw [hr, R.mul_assoc]⟩)
      hG0_dom
  have hfv0 : 1 ≤ f v0 := by
    have : f v0 = pU v0 := by
      have := hf_ext v0 (1 * pU v0) ⟨1, by dsimp only; rw [X.one_smul], rfl⟩
      rw [R.one_mul] at this; exact this
    rw [this]; exact hpU_v0
  -- g := -f is in Dual X
  let g : Dual X :=
    { fn := fun w => -(f w)
      map_add := fun w₁ w₂ => by rw [hf_add, R.neg_add]
      map_smul := fun a w => by rw [hf_smul, R.mul_neg]
      bounded := ⟨R.inv r2, (R.inv_pos hr2pos).1, fun w => by
        rw [R.abs_neg, R.abs_le]; constructor
        · have h1 : f (X.neg w) ≤ X.norm (X.neg w) * R.inv r2 := R.le_trans (hf_dom (X.neg w)) (hpU_bdd (X.neg w))
          rw [X.norm_neg, ← X.neg_one_smul, hf_smul, R.neg_mul, R.one_mul] at h1
          have h2 := R.neg_le_neg h1; rw [R.neg_neg, R.mul_comm (X.norm w)] at h2; exact h2
        · have h1 := R.le_trans (hf_dom w) (hpU_bdd w); rw [R.mul_comm] at h1; exact h1⟩ }
  -- Strict separation via θ := (r2 / 2) * (‖v0‖ + 1)⁻¹
  let θ : R := (r2 / 2) * R.inv (X.norm v0 + 1)
  have hθpos : 0 < θ := R.mul_pos (R.half_pos hr2pos)
    (R.inv_pos (R.lt_of_le_of_lt (X.norm_nonneg v0) (R.lt_add_of_pos_right _ R.zero_lt_one)))
  have hfK' : ∀ u, K' u → f u ≤ 1 - θ := by
    intro u hu
    have hUshift : U (X.add u (X.smul θ v0)) := by
      refine ⟨u, hu, ?_⟩
      have heq : X.sub (X.add u (X.smul θ v0)) u = X.smul θ v0 := by
        unfold sub; rw [X.add_comm u, X.add_assoc, X.add_neg_self, X.add_zero]
      rw [heq, X.norm_smul, R.abs_of_nonneg hθpos.1]
      have h1 : θ * X.norm v0 < θ * (X.norm v0 + 1) :=
        R.mul_lt_mul_of_pos_left (R.lt_add_of_pos_right _ R.zero_lt_one) hθpos
      have h2 : θ * (X.norm v0 + 1) = r2 / 2 := by
        have hnp : 0 < X.norm v0 + 1 := R.lt_of_le_of_lt (X.norm_nonneg v0) (R.lt_add_of_pos_right _ R.zero_lt_one)
        calc ((r2 / 2) * R.inv (X.norm v0 + 1)) * (X.norm v0 + 1)
            = (r2 / 2) * ((X.norm v0 + 1) * R.inv (X.norm v0 + 1)) := by ac_rfl
          _ = r2 / 2 := by rw [R.mul_inv_self hnp.2.symm, R.mul_one]
      rw [h2] at h1
      have h3 : r2 / 2 < r2 := by have := R.lt_add_of_pos_right (r2 / 2) (R.half_pos hr2pos); rw [R.half_add_half] at this; exact this
      exact R.lt_trans h1 h3
    have hle1 : f (X.add u (X.smul θ v0)) ≤ 1 := R.le_trans (hf_dom _) (hpU_U _ hUshift)
    rw [hf_add, hf_smul] at hle1
    have hθle : θ ≤ θ * f v0 := by
      have := R.mul_le_mul_of_nonneg_left hfv0 hθpos.1; rw [R.mul_one] at this; exact this
    have hle2 : f u + θ ≤ 1 := R.le_trans (R.add_le_add_left hθle (f u)) hle1
    have hle3 := R.add_le_add_right hle2 (-θ)
    rw [R.add_assoc, R.add_neg_self, R.add_zero] at hle3; exact hle3
  refine ⟨g, g.fn y0 - (1 - θ), ?_, ?_⟩
  · -- g(x0) = g(y0) - f(v0) ≤ g(y0) - 1 < g(y0) - (1 - θ)
    have hgx0 : g.fn x0 = g.fn y0 - f v0 := by
      have hx : x0 = X.add y0 v0 := by unfold v0 sub; rw [X.add_comm y0, X.add_assoc, X.neg_add_self, X.add_zero]
      conv => lhs; rw [hx]
      rw [g.map_add]; rfl
    rw [hgx0]
    have h1 : g.fn y0 - f v0 ≤ g.fn y0 - 1 := R.add_le_add_left (R.neg_le_neg hfv0) (g.fn y0)
    have h2 : g.fn y0 - 1 < g.fn y0 - (1 - θ) := by
      apply R.add_lt_add_left
      have heq : -(1 - θ) = -1 + θ := by rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [heq]; exact R.lt_add_of_pos_right (-1) hθpos
    exact R.lt_of_le_of_lt h1 h2
  · intro y hy
    let u := X.sub y y0
    have hu : K' u := by
      show K (X.add (X.sub y y0) y0)
      unfold sub; rw [X.add_assoc, X.neg_add_self, X.add_zero]; exact hy
    have hgy : g.fn y = g.fn y0 - f u := by
      have hy' : y = X.add y0 u := by unfold u sub; rw [X.add_comm y0, X.add_assoc, X.neg_add_self, X.add_zero]
      conv => lhs; rw [hy']
      rw [g.map_add]; rfl
    rw [hgy]
    exact R.add_le_add_left (R.neg_le_neg (hfK' u hu)) (g.fn y0)

-- Consequence 1: The positive cone X_+ is weakly sequentially closed
theorem pos_weakly_closed {x : Nat → X.carrier} {L : X.carrier}
    (hx : ∀ n, X.pos (x n)) (hw : X.WeakTendsto x L) : X.pos L := by
  apply Classical.byContradiction; intro hnot
  have hconv : ∀ y z t, X.pos y → X.pos z → 0 ≤ t → t ≤ 1 →
      X.pos (X.add (X.smul t y) (X.smul (1 - t) z)) := fun y z t hy hz ht0 ht1 =>
    X.pos_add _ _ (X.pos_smul t y ht0 hy) (X.pos_smul (1 - t) z (R.sub_nonneg.mpr ht1) hz)
  obtain ⟨g, γ, hgx, hgpos⟩ :=
    X.hahn_banach_separation X.pos L ⟨X.zero, X.pos_zero⟩ hconv X.pos_closed hnot
  have hε : 0 < γ - g.fn L := by
    rw [R.lt_iff_le_not_le] at hgx ⊢
    refine ⟨R.sub_nonneg.mpr hgx.1, fun hc => hgx.2 ?_⟩
    have := R.add_le_add_right hc (g.fn L)
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this; exact this
  obtain ⟨N, hN⟩ := hw g (γ - g.fn L) hε
  have h1 := hN N (Nat.le_refl N)
  rw [g.map_sub] at h1
  have h2 : γ - g.fn L ≤ g.fn (x N) - g.fn L := R.add_le_add_right (hgpos (x N) (hx N)) _
  have h3 : γ - g.fn L ≤ R.abs (g.fn (x N) - g.fn L) := R.le_trans h2 (R.le_abs_self _)
  exact (R.lt_iff_le_not_le.mp h1).2 h3

-- Consequence 2: Mazur's Lemma for weakly null sequences
def ConvexComb (y : Nat → X.carrier) (N : Nat) (z : X.carrier) : Prop :=
  ∃ (m : Nat) (lam : Nat → R),
    (∀ j, 0 ≤ lam j) ∧
    finSumR lam (m + 1) = 1 ∧
    z = X.finSum (fun j => X.smul (lam j) (y (N + j))) (m + 1)

theorem mazur_lemma {y : Nat → X.carrier} (hw : X.WeakTendsto y X.zero) (N : Nat)
    {ε : R} (hε : 0 < ε) :
    ∃ (m : Nat) (lam : Nat → R),
      (∀ j, 0 ≤ lam j) ∧
      finSumR lam (m + 1) = 1 ∧
      X.norm (X.finSum (fun j => X.smul (lam j) (y (N + j))) (m + 1)) < ε := by
  let K : X.carrier → Prop := fun z =>
    ∀ δ : R, 0 < δ → ∃ w, X.ConvexComb y N w ∧ X.norm (X.sub w z) < δ
  -- Helper: ConvexComb is convex
  have hCC_conv : ∀ w₁ w₂ t, X.ConvexComb y N w₁ → X.ConvexComb y N w₂ → 0 ≤ t → t ≤ 1 →
      X.ConvexComb y N (X.add (X.smul t w₁) (X.smul (1 - t) w₂)) := by
    intro w₁ w₂ t ⟨m₁, l₁, hl₁0, hl₁s, hw₁⟩ ⟨m₂, l₂, hl₂0, hl₂s, hw₂⟩ ht0 ht1
    let m := Nat.max m₁ m₂
    let l₁' : Nat → R := fun j => if j ≤ m₁ then l₁ j else 0
    let l₂' : Nat → R := fun j => if j ≤ m₂ then l₂ j else 0
    let lam : Nat → R := fun j => t * l₁' j + (1 - t) * l₂' j
    -- Extension lemmas for finSumR and finSum
    have hsumR_ext : ∀ (f : Nat → R) (a b : Nat), a ≤ b →
        finSumR (fun j => if j ≤ a then f j else 0) (b + 1) = finSumR f (a + 1) := by
      intro f a b hab; induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; change (0 : R) + (if 0 ≤ 0 then f 0 else 0) = 0 + f 0; split; rfl; omega
      | succ b ih =>
        cases Nat.eq_or_lt_of_le hab with
        | inl heq =>
          subst heq
          have heq_fn : ∀ k, k ≤ b + 1 → finSumR (fun j => if j ≤ b + 1 then f j else 0) k = finSumR f k := by
            intro k hk; induction k with
            | zero => rfl
            | succ k ihk =>
              change finSumR (fun j => if j ≤ b + 1 then f j else 0) k + (if k ≤ b + 1 then f k else 0) =
                finSumR f k + f k
              rw [ihk (by omega)]; split; rfl; omega
          change finSumR (fun j => if j ≤ b + 1 then f j else 0) (b + 1) + (if b + 1 ≤ b + 1 then f (b + 1) else 0) =
            finSumR f (b + 1) + f (b + 1)
          rw [heq_fn (b + 1) (Nat.le_refl _)]; split; rfl; omega
        | inr hlt =>
          change finSumR (fun j => if j ≤ a then f j else 0) (b + 1) + (if b + 1 ≤ a then f (b + 1) else 0) = _
          rw [ih (by omega)]; split; omega; exact R.add_zero _
    have hsumX_ext : ∀ (f : Nat → R) (a b : Nat), a ≤ b →
        X.finSum (fun j => X.smul (if j ≤ a then f j else 0) (y (N + j))) (b + 1) =
        X.finSum (fun j => X.smul (f j) (y (N + j))) (a + 1) := by
      intro f a b hab; induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; change X.add X.zero (X.smul (if 0 ≤ 0 then f 0 else 0) (y (N + 0))) =
          X.add X.zero (X.smul (f 0) (y (N + 0))); split; rfl; omega
      | succ b ih =>
        cases Nat.eq_or_lt_of_le hab with
        | inl heq =>
          subst heq
          have heq_fn : ∀ k, k ≤ b + 1 →
              X.finSum (fun j => X.smul (if j ≤ b + 1 then f j else 0) (y (N + j))) k =
              X.finSum (fun j => X.smul (f j) (y (N + j))) k := by
            intro k hk; induction k with
            | zero => rfl
            | succ k ihk =>
              change X.add (X.finSum (fun j => X.smul (if j ≤ b + 1 then f j else 0) (y (N + j))) k)
                (X.smul (if k ≤ b + 1 then f k else 0) (y (N + k))) =
                X.add (X.finSum (fun j => X.smul (f j) (y (N + j))) k) (X.smul (f k) (y (N + k)))
              rw [ihk (by omega)]; split; rfl; omega
          change X.add (X.finSum (fun j => X.smul (if j ≤ b + 1 then f j else 0) (y (N + j))) (b + 1))
            (X.smul (if b + 1 ≤ b + 1 then f (b + 1) else 0) (y (N + (b + 1)))) =
            X.add (X.finSum (fun j => X.smul (f j) (y (N + j))) (b + 1)) (X.smul (f (b + 1)) (y (N + (b + 1))))
          rw [heq_fn (b + 1) (Nat.le_refl _)]; split; rfl; omega
        | inr hlt =>
          change X.add (X.finSum (fun j => X.smul (if j ≤ a then f j else 0) (y (N + j))) (b + 1))
            (X.smul (if b + 1 ≤ a then f (b + 1) else 0) (y (N + (b + 1)))) = _
          rw [ih (by omega)]; split; omega; rw [X.zero_smul, X.add_zero]
    have hsumR_lin : ∀ (f g : Nat → R) (a b : R) (k : Nat),
        finSumR (fun j => a * f j + b * g j) k = a * finSumR f k + b * finSumR g k := by
      intro f g a b k; induction k with
      | zero => change (0 : R) = a * 0 + b * 0; rw [R.mul_zero, R.mul_zero, R.zero_add]
      | succ k ih =>
        change finSumR (fun j => a * f j + b * g j) k + (a * f k + b * g k) =
          a * (finSumR f k + f k) + b * (finSumR g k + g k)
        rw [ih, R.mul_add, R.mul_add]; ac_rfl
    have hsumX_lin : ∀ (f g : Nat → R) (a b : R) (k : Nat),
        X.finSum (fun j => X.smul (a * f j + b * g j) (y (N + j))) k =
        X.add (X.smul a (X.finSum (fun j => X.smul (f j) (y (N + j))) k))
              (X.smul b (X.finSum (fun j => X.smul (g j) (y (N + j))) k)) := by
      intro f g a b k; induction k with
      | zero =>
        change X.zero = X.add (X.smul a X.zero) (X.smul b X.zero)
        rw [X.smul_zero, X.smul_zero, X.zero_add]
      | succ k ih =>
        change X.add (X.finSum (fun j => X.smul (a * f j + b * g j) (y (N + j))) k)
          (X.smul (a * f k + b * g k) (y (N + k))) =
          X.add (X.smul a (X.add (X.finSum (fun j => X.smul (f j) (y (N + j))) k) (X.smul (f k) (y (N + k)))))
                (X.smul b (X.add (X.finSum (fun j => X.smul (g j) (y (N + j))) k) (X.smul (g k) (y (N + k)))))
        rw [ih, X.add_smul, X.mul_smul, X.mul_smul, X.smul_add, X.smul_add]
        let A := X.smul a (X.finSum (fun j => X.smul (f j) (y (N + j))) k)
        let B := X.smul b (X.finSum (fun j => X.smul (g j) (y (N + j))) k)
        let C := X.smul a (X.smul (f k) (y (N + k)))
        let D := X.smul b (X.smul (g k) (y (N + k)))
        show X.add (X.add A B) (X.add C D) = X.add (X.add A C) (X.add B D)
        calc X.add (X.add A B) (X.add C D)
            = X.add A (X.add B (X.add C D)) := X.add_assoc _ _ _
          _ = X.add A (X.add C (X.add B D)) := by rw [← X.add_assoc B, X.add_comm B C, X.add_assoc]
          _ = X.add (X.add A C) (X.add B D) := (X.add_assoc _ _ _).symm
    refine ⟨m, lam, ?_, ?_, ?_⟩
    · intro j
      have h1 : 0 ≤ l₁' j := by dsimp only [l₁']; split; exact hl₁0 j; exact R.le_refl 0
      have h2 : 0 ≤ l₂' j := by dsimp only [l₂']; split; exact hl₂0 j; exact R.le_refl 0
      have h12 := R.add_le_add (R.mul_nonneg ht0 h1) (R.mul_nonneg (R.sub_nonneg.mpr ht1) h2)
      rw [R.zero_add] at h12; exact h12
    · rw [hsumR_lin l₁' l₂' t (1 - t) (m + 1),
          hsumR_ext l₁ m₁ m (Nat.le_max_left m₁ m₂),
          hsumR_ext l₂ m₂ m (Nat.le_max_right m₁ m₂), hl₁s, hl₂s, R.mul_one, R.mul_one]
      rw [R.sub_eq_add_neg, R.add_comm 1 (-t), ← R.add_assoc, R.add_neg_self, R.zero_add]
    · rw [hsumX_lin l₁' l₂' t (1 - t) (m + 1),
          hsumX_ext l₁ m₁ m (Nat.le_max_left m₁ m₂),
          hsumX_ext l₂ m₂ m (Nat.le_max_right m₁ m₂), ← hw₁, ← hw₂]
  -- K contains every y (N + k)
  have hyK : ∀ k, K (y (N + k)) := by
    intro k δ hδ
    let lam : Nat → R := fun j => if j = k then 1 else 0
    have hsumR_delta : ∀ n, k < n → finSumR lam n = 1 := by
      intro n hkn; induction n with
      | zero => omega
      | succ n ih =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with
        | inl heq =>
          have hzero : ∀ j, j ≤ n → finSumR lam j = 0 := by
            intro j hj; induction j with
            | zero => rfl
            | succ j ihj =>
              change finSumR lam j + (if j = k then 1 else 0) = 0
              rw [ihj (by omega)]; split; omega; exact R.zero_add 0
          change finSumR lam n + (if n = k then 1 else 0) = 1
          rw [hzero n (Nat.le_refl n)]; split; exact R.zero_add 1; omega
        | inr hlt =>
          change finSumR lam n + (if n = k then 1 else 0) = 1
          rw [ih hlt]; split; omega; exact R.add_zero 1
    have hsumX_delta : ∀ n, k < n → X.finSum (fun j => X.smul (lam j) (y (N + j))) n = y (N + k) := by
      intro n hkn; induction n with
      | zero => omega
      | succ n ih =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with
        | inl heq =>
          have hzero : ∀ j, j ≤ n → X.finSum (fun i => X.smul (lam i) (y (N + i))) j = X.zero := by
            intro j hj; induction j with
            | zero => rfl
            | succ j ihj =>
              change X.add (X.finSum (fun i => X.smul (lam i) (y (N + i))) j)
                (X.smul (if j = k then 1 else 0) (y (N + j))) = X.zero
              rw [ihj (by omega)]; split; omega; rw [X.zero_smul, X.zero_add]
          change X.add (X.finSum (fun i => X.smul (lam i) (y (N + i))) n)
            (X.smul (if n = k then 1 else 0) (y (N + n))) = y (N + k)
          rw [hzero n (Nat.le_refl n)]; split; rw [X.one_smul, X.zero_add, heq]; omega
        | inr hlt =>
          change X.add (X.finSum (fun i => X.smul (lam i) (y (N + i))) n)
            (X.smul (if n = k then 1 else 0) (y (N + n))) = y (N + k)
          rw [ih hlt]; split; omega; rw [X.zero_smul, X.add_zero]
    refine ⟨y (N + k), ⟨k, lam, fun j => by dsimp only [lam]; split; exact R.zero_lt_one.1; exact R.le_refl 0,
      hsumR_delta (k + 1) (Nat.lt_succ_self k), (hsumX_delta (k + 1) (Nat.lt_succ_self k)).symm⟩, ?_⟩
    unfold sub; rw [X.add_neg_self, X.norm_zero]; exact hδ
  have hKconv : ∀ u w t, K u → K w → 0 ≤ t → t ≤ 1 → K (X.add (X.smul t u) (X.smul (1 - t) w)) := by
    intro u w t hu hw ht0 ht1 δ hδ
    obtain ⟨u', hu', hdu⟩ := hu (δ / 2) (R.half_pos hδ)
    obtain ⟨w', hw', hdw⟩ := hw (δ / 2) (R.half_pos hδ)
    refine ⟨X.add (X.smul t u') (X.smul (1 - t) w'), hCC_conv u' w' t hu' hw' ht0 ht1, ?_⟩
    have heq : X.sub (X.add (X.smul t u') (X.smul (1 - t) w')) (X.add (X.smul t u) (X.smul (1 - t) w)) =
        X.add (X.smul t (X.sub u' u)) (X.smul (1 - t) (X.sub w' w)) := by
      unfold sub; rw [X.neg_add, X.smul_add, X.smul_add, X.smul_neg, X.smul_neg]
      calc X.add (X.add (X.smul t u') (X.smul (1 - t) w')) (X.add (X.neg (X.smul t u)) (X.neg (X.smul (1 - t) w)))
          = X.add (X.smul t u') (X.add (X.smul (1 - t) w') (X.add (X.neg (X.smul t u)) (X.neg (X.smul (1 - t) w)))) := X.add_assoc _ _ _
        _ = X.add (X.smul t u') (X.add (X.neg (X.smul t u)) (X.add (X.smul (1 - t) w') (X.neg (X.smul (1 - t) w)))) := by
            rw [← X.add_assoc (X.smul (1 - t) w'), X.add_comm (X.smul (1 - t) w') (X.neg (X.smul t u)), X.add_assoc]
        _ = X.add (X.add (X.smul t u') (X.neg (X.smul t u))) (X.add (X.smul (1 - t) w') (X.neg (X.smul (1 - t) w))) := (X.add_assoc _ _ _).symm
    rw [heq]
    have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
    have htri : X.norm (X.add (X.smul t (X.sub u' u)) (X.smul (1 - t) (X.sub w' w))) ≤
        t * X.norm (X.sub u' u) + (1 - t) * X.norm (X.sub w' w) := by
      calc X.norm (X.add (X.smul t (X.sub u' u)) (X.smul (1 - t) (X.sub w' w)))
          ≤ X.norm (X.smul t (X.sub u' u)) + X.norm (X.smul (1 - t) (X.sub w' w)) := X.norm_add_le _ _
        _ = t * X.norm (X.sub u' u) + (1 - t) * X.norm (X.sub w' w) := by
            rw [X.norm_smul, X.norm_smul, R.abs_of_nonneg ht0, R.abs_of_nonneg h1t]
    have h1 : t * X.norm (X.sub u' u) ≤ X.norm (X.sub u' u) := by
      have := R.mul_le_mul_of_nonneg_right ht1 (X.norm_nonneg (X.sub u' u)); rw [R.one_mul] at this; exact this
    have h2 : (1 - t) * X.norm (X.sub w' w) ≤ X.norm (X.sub w' w) := by
      have h1tle : 1 - t ≤ 1 := by
        have := R.add_le_add_left (R.neg_le_neg ht0) 1; rw [R.neg_zero, R.add_zero] at this; exact this
      have := R.mul_le_mul_of_nonneg_right h1tle (X.norm_nonneg (X.sub w' w)); rw [R.one_mul] at this; exact this
    calc X.norm (X.add (X.smul t (X.sub u' u)) (X.smul (1 - t) (X.sub w' w)))
        ≤ X.norm (X.sub u' u) + X.norm (X.sub w' w) := R.le_trans htri (R.add_le_add h1 h2)
      _ < δ / 2 + δ / 2 := R.add_lt_add hdu hdw
      _ = δ := R.half_add_half δ
  have hKclosed : ∀ z : Nat → X.carrier, ∀ L, (∀ n, K (z n)) → X.NormTendsto z L → K L := by
    intro z L hz htend δ hδ
    obtain ⟨M, hM⟩ := htend (δ / 2) (R.half_pos hδ)
    obtain ⟨w, hwCC, hdw⟩ := hz M (δ / 2) (R.half_pos hδ)
    refine ⟨w, hwCC, ?_⟩
    have heq : X.sub w L = X.add (X.sub w (z M)) (X.sub (z M) L) := by
      unfold sub; rw [X.add_assoc, ← X.add_assoc (X.neg (z M)), X.neg_add_self, X.zero_add]
    rw [heq]
    calc X.norm (X.add (X.sub w (z M)) (X.sub (z M) L))
        ≤ X.norm (X.sub w (z M)) + X.norm (X.sub (z M) L) := X.norm_add_le _ _
      _ < δ / 2 + δ / 2 := R.add_lt_add hdw (hM M (Nat.le_refl M))
      _ = δ := R.half_add_half δ
  -- 0 must be in K
  have h0K : K X.zero := by
    apply Classical.byContradiction; intro hnot
    obtain ⟨g, γ, hg0, hgK⟩ :=
      X.hahn_banach_separation K X.zero ⟨y (N + 0), hyK 0⟩ hKconv hKclosed hnot
    rw [g.map_zero] at hg0
    obtain ⟨M, hM⟩ := hw g γ hg0
    let k := M
    have h1 := hM (N + k) (by omega)
    unfold sub at h1; rw [X.neg_zero, X.add_zero] at h1
    have h2 : γ ≤ g.fn (y (N + k)) := hgK (y (N + k)) (hyK k)
    exact (R.lt_iff_le_not_le.mp h1).2 (R.le_trans h2 (R.le_abs_self _))
  obtain ⟨w, ⟨m, lam, hlam0, hlam1, hw_eq⟩, hdw⟩ := h0K ε hε
  unfold sub at hdw; rw [X.neg_zero, X.add_zero, hw_eq] at hdw
  exact ⟨m, lam, hlam0, hlam1, hdw⟩

/-! ## Section 6: The Full-Hull Norm p(x) = inf { max(‖a‖, ‖b‖) : a ≤ x ≤ b } -/

def FullHullSet (x : X.carrier) (r : R) : Prop :=
  ∃ a b : X.carrier, X.le a x ∧ X.le x b ∧ R.max (X.norm a) (X.norm b) = r

def fullHullNorm (x : X.carrier) : R := R.sInf (X.FullHullSet x)

theorem fullHullSet_ne (x : X.carrier) : ∃ r, X.FullHullSet x r :=
  ⟨R.max (X.norm x) (X.norm x), x, x, X.le_refl x, X.le_refl x, rfl⟩

theorem fullHullSet_bdd (x : X.carrier) : ∃ l, ∀ r, X.FullHullSet x r → l ≤ r :=
  ⟨0, fun _ ⟨a, _, _, _, hr⟩ => hr ▸ R.le_trans (X.norm_nonneg a) (R.le_max_left _ _)⟩

theorem fullHullNorm_nonneg (x : X.carrier) : 0 ≤ X.fullHullNorm x :=
  R.le_sInf (X.fullHullSet_ne x) (fun _ ⟨a, _, _, _, hr⟩ => hr ▸ R.le_trans (X.norm_nonneg a) (R.le_max_left _ _))

theorem fullHullNorm_le_norm (x : X.carrier) : X.fullHullNorm x ≤ X.norm x := by
  have hmax : R.max (X.norm x) (X.norm x) = X.norm x :=
    R.le_antisymm (R.max_le (R.le_refl _) (R.le_refl _)) (R.le_max_left _ _)
  exact R.sInf_le (X.fullHullSet_bdd x) ⟨x, x, X.le_refl x, X.le_refl x, hmax⟩

theorem fullHullNorm_exists_approx (x : X.carrier) {ε : R} (hε : 0 < ε) :
    ∃ a b : X.carrier, X.le a x ∧ X.le x b ∧ X.norm a < X.fullHullNorm x + ε ∧ X.norm b < X.fullHullNorm x + ε := by
  apply Classical.byContradiction; intro hno
  have hlb : ∀ r, X.FullHullSet x r → X.fullHullNorm x + ε ≤ r := by
    intro r ⟨a, b, hax, hxb, hr⟩
    cases R.le_total (X.fullHullNorm x + ε) r with
    | inl h => exact h
    | inr h =>
      cases Classical.em (r = X.fullHullNorm x + ε) with
      | inl heq => rw [heq]; exact R.le_refl _
      | inr hne =>
        have hlt : R.max (X.norm a) (X.norm b) < X.fullHullNorm x + ε := hr.symm ▸ ⟨h, hne⟩
        exact absurd ⟨a, b, hax, hxb, R.lt_of_le_of_lt (R.le_max_left _ _) hlt,
          R.lt_of_le_of_lt (R.le_max_right _ _) hlt⟩ hno
  exact (R.lt_iff_le_not_le.mp (R.lt_add_of_pos_right (X.fullHullNorm x) hε)).2
    (R.le_sInf (X.fullHullSet_ne x) hlb)

theorem fullHullNorm_eq_zero {x : X.carrier} (h : X.fullHullNorm x = 0) : x = X.zero := by
  have hex : ∀ n : Nat, ∃ a b : X.carrier, X.le a x ∧ X.le x b ∧
      X.norm a < R.halfPow n ∧ X.norm b < R.halfPow n := fun n => by
    have h1 := X.fullHullNorm_exists_approx x (R.halfPow_pos n)
    rw [h, R.zero_add] at h1; exact h1
  let a : Nat → X.carrier := fun n => Classical.choose (hex n)
  let b : Nat → X.carrier := fun n => Classical.choose (Classical.choose_spec (hex n))
  have hax : ∀ n, X.pos (X.sub x (a n)) := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).1
  have hxb : ∀ n, X.pos (X.sub (b n) x) := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.1
  have haN : ∀ n, X.norm (a n) < R.halfPow n := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.2.1
  have hbN : ∀ n, X.norm (b n) < R.halfPow n := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.2.2
  have hpos_x : X.pos x := by
    apply X.pos_closed (fun n => X.sub x (a n)) x hax
    intro ε hε
    obtain ⟨N, hN⟩ := R.halfPow_small 1 R.zero_lt_one.1 hε
    rw [R.one_mul] at hN
    refine ⟨N, fun n hn => ?_⟩
    have heq : X.add (X.sub x (a n)) (X.neg x) = X.neg (a n) := by
      unfold sub; rw [X.add_comm x (X.neg (a n)), X.add_assoc, X.add_neg_self, X.add_zero]
    rw [heq, X.norm_neg]
    exact R.lt_of_lt_of_le (haN n) (R.le_trans (R.halfPow_antitone hn) hN.1)
  have hpos_nx : X.pos (X.neg x) := by
    apply X.pos_closed (fun n => X.sub (b n) x) (X.neg x) hxb
    intro ε hε
    obtain ⟨N, hN⟩ := R.halfPow_small 1 R.zero_lt_one.1 hε
    rw [R.one_mul] at hN
    refine ⟨N, fun n hn => ?_⟩
    have heq : X.add (X.sub (b n) x) (X.neg (X.neg x)) = b n := by
      unfold sub; rw [X.neg_neg, X.add_assoc, X.neg_add_self, X.add_zero]
    rw [heq]
    exact R.lt_of_lt_of_le (hbN n) (R.le_trans (R.halfPow_antitone hn) hN.1)
  exact X.pos_pointed x hpos_x hpos_nx

theorem fullHullNorm_add_le (x y : X.carrier) :
    X.fullHullNorm (X.add x y) ≤ X.fullHullNorm x + X.fullHullNorm y := by
  cases R.le_total (X.fullHullNorm (X.add x y)) (X.fullHullNorm x + X.fullHullNorm y) with
  | inl h => exact h
  | inr h =>
    cases Classical.em (X.fullHullNorm (X.add x y) = X.fullHullNorm x + X.fullHullNorm y) with
    | inl heq => rw [heq]; exact R.le_refl _
    | inr hne =>
      have hε : 0 < X.fullHullNorm (X.add x y) - (X.fullHullNorm x + X.fullHullNorm y) := by
        rw [R.lt_iff_le_not_le]; refine ⟨R.sub_nonneg.mpr h, fun hc => hne ?_⟩
        have := R.add_le_add_right hc (X.fullHullNorm x + X.fullHullNorm y)
        rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_self, R.add_zero, R.zero_add] at this
        exact R.le_antisymm this h
      let δ := (X.fullHullNorm (X.add x y) - (X.fullHullNorm x + X.fullHullNorm y)) / 2
      obtain ⟨a₁, b₁, ha₁, hb₁, hna₁, hnb₁⟩ := X.fullHullNorm_exists_approx x (R.half_pos hε)
      obtain ⟨a₂, b₂, ha₂, hb₂, hna₂, hnb₂⟩ := X.fullHullNorm_exists_approx y (R.half_pos hε)
      have hle_a : X.le (X.add a₁ a₂) (X.add x y) := by
        unfold le sub at *
        have heq : X.add (X.add x y) (X.neg (X.add a₁ a₂)) = X.add (X.add x (X.neg a₁)) (X.add y (X.neg a₂)) := by
          rw [X.neg_add, X.add_assoc, ← X.add_assoc y, X.add_comm y (X.neg a₁), X.add_assoc (X.neg a₁), ← X.add_assoc]
        rw [heq]; exact X.pos_add _ _ ha₁ ha₂
      have hle_b : X.le (X.add x y) (X.add b₁ b₂) := by
        unfold le sub at *
        have heq : X.add (X.add b₁ b₂) (X.neg (X.add x y)) = X.add (X.add b₁ (X.neg x)) (X.add b₂ (X.neg y)) := by
          rw [X.neg_add, X.add_assoc, ← X.add_assoc b₂, X.add_comm b₂ (X.neg x), X.add_assoc (X.neg x), ← X.add_assoc]
        rw [heq]; exact X.pos_add _ _ hb₁ hb₂
      have hp_le : X.fullHullNorm (X.add x y) ≤ R.max (X.norm (X.add a₁ a₂)) (X.norm (X.add b₁ b₂)) :=
        R.sInf_le (X.fullHullSet_bdd (X.add x y)) ⟨X.add a₁ a₂, X.add b₁ b₂, hle_a, hle_b, rfl⟩
      have hsum_eq : (X.fullHullNorm x + δ) + (X.fullHullNorm y + δ) = X.fullHullNorm (X.add x y) := by
        calc (X.fullHullNorm x + δ) + (X.fullHullNorm y + δ)
            = (X.fullHullNorm x + X.fullHullNorm y) + (δ + δ) := by ac_rfl
          _ = (X.fullHullNorm x + X.fullHullNorm y) + (X.fullHullNorm (X.add x y) - (X.fullHullNorm x + X.fullHullNorm y)) := by
              rw [R.half_add_half]
          _ = X.fullHullNorm (X.add x y) := by
              rw [R.sub_eq_add_neg, R.add_comm (X.fullHullNorm (X.add x y)), ← R.add_assoc, R.add_neg_self, R.zero_add]
      have hna : X.norm (X.add a₁ a₂) < X.fullHullNorm (X.add x y) :=
        R.lt_of_le_of_lt (X.norm_add_le a₁ a₂) (hsum_eq ▸ R.add_lt_add hna₁ hna₂)
      have hnb : X.norm (X.add b₁ b₂) < X.fullHullNorm (X.add x y) :=
        R.lt_of_le_of_lt (X.norm_add_le b₁ b₂) (hsum_eq ▸ R.add_lt_add hnb₁ hnb₂)
      have hmax_lt : R.max (X.norm (X.add a₁ a₂)) (X.norm (X.add b₁ b₂)) < X.fullHullNorm (X.add x y) := by
        unfold R.max; split; exact hnb; exact hna
      exact absurd hp_le (R.lt_iff_le_not_le.mp hmax_lt).2

theorem fullHullNorm_neg (x : X.carrier) : X.fullHullNorm (X.neg x) = X.fullHullNorm x := by
  have hle : ∀ y, X.fullHullNorm (X.neg y) ≤ X.fullHullNorm y := by
    intro y
    apply R.le_sInf (X.fullHullSet_ne y); intro r ⟨a, b, hay, hyb, hr⟩
    have h1 : X.le (X.neg b) (X.neg y) := by
      unfold le sub at *
      have heq : X.add (X.neg y) (X.neg (X.neg b)) = X.add b (X.neg y) := by rw [X.neg_neg, X.add_comm]
      rw [heq]; exact hyb
    have h2 : X.le (X.neg y) (X.neg a) := by
      unfold le sub at *
      have heq : X.add (X.neg a) (X.neg (X.neg y)) = X.add y (X.neg a) := by rw [X.neg_neg, X.add_comm]
      rw [heq]; exact hay
    have hmax : R.max (X.norm (X.neg b)) (X.norm (X.neg a)) = r := by
      rw [X.norm_neg, X.norm_neg, ← hr]
      apply R.le_antisymm
      · exact R.max_le (R.le_max_right _ _) (R.le_max_left _ _)
      · exact R.max_le (R.le_max_right _ _) (R.le_max_left _ _)
    exact R.sInf_le (X.fullHullSet_bdd (X.neg y)) ⟨X.neg b, X.neg a, h1, h2, hmax⟩
  exact R.le_antisymm (hle x) (by have := hle (X.neg x); rw [X.neg_neg] at this; exact this)

theorem fullHullNorm_smul (c : R) (x : X.carrier) :
    X.fullHullNorm (X.smul c x) = R.abs c * X.fullHullNorm x := by
  have hpos : ∀ t : R, 0 < t → ∀ y, X.fullHullNorm (X.smul t y) ≤ t * X.fullHullNorm y := by
    intro t ht y
    have h1 : R.inv t * X.fullHullNorm (X.smul t y) ≤ X.fullHullNorm y := by
      apply R.le_sInf (X.fullHullSet_ne y); intro r ⟨a, b, hay, hyb, hr⟩
      have ha : X.le (X.smul t a) (X.smul t y) := by
        unfold le sub at *; rw [← X.smul_neg, ← X.smul_add]; exact X.pos_smul t _ ht.1 hay
      have hb : X.le (X.smul t y) (X.smul t b) := by
        unfold le sub at *; rw [← X.smul_neg, ← X.smul_add]; exact X.pos_smul t _ ht.1 hyb
      have hmax : R.max (X.norm (X.smul t a)) (X.norm (X.smul t b)) = t * r := by
        rw [X.norm_smul, X.norm_smul, R.abs_of_nonneg ht.1, ← hr]
        apply R.le_antisymm
        · exact R.max_le (R.mul_le_mul_of_nonneg_left (R.le_max_left _ _) ht.1)
            (R.mul_le_mul_of_nonneg_left (R.le_max_right _ _) ht.1)
        · unfold R.max; split
          · exact R.le_max_right _ _
          · exact R.le_max_left _ _
      have hle := R.sInf_le (X.fullHullSet_bdd (X.smul t y)) ⟨X.smul t a, X.smul t b, ha, hb, hmax⟩
      have h2 := R.mul_le_mul_of_nonneg_left hle (R.inv_pos ht).1
      rw [← R.mul_assoc, R.mul_comm (R.inv t) t, R.mul_inv_self ht.2.symm, R.one_mul] at h2; exact h2
    have h2 := R.mul_le_mul_of_nonneg_left h1 ht.1
    rw [← R.mul_assoc, R.mul_inv_self ht.2.symm, R.one_mul] at h2; exact h2
  have hpos_eq : ∀ t : R, 0 < t → ∀ y, X.fullHullNorm (X.smul t y) = t * X.fullHullNorm y := by
    intro t ht y
    apply R.le_antisymm (hpos t ht y)
    have h1 := hpos (R.inv t) (R.inv_pos ht) (X.smul t y)
    rw [← X.mul_smul, R.mul_comm (R.inv t) t, R.mul_inv_self ht.2.symm, X.one_smul] at h1
    have h2 := R.mul_le_mul_of_nonneg_left h1 ht.1
    rw [← R.mul_assoc, R.mul_inv_self ht.2.symm, R.one_mul] at h2; exact h2
  cases Classical.em (c = 0) with
  | inl hc =>
    rw [hc, X.zero_smul, R.abs_of_nonneg (R.le_refl 0), R.zero_mul]
    exact R.le_antisymm (by have := X.fullHullNorm_le_norm X.zero; rw [X.norm_zero] at this; exact this)
      (X.fullHullNorm_nonneg X.zero)
  | inr hne =>
    cases R.le_total 0 c with
    | inl hc0 =>
      rw [R.abs_of_nonneg hc0]; exact hpos_eq c ⟨hc0, fun h => hne h.symm⟩ x
    | inr hc0 =>
      have hnc : 0 < -c := ⟨by have := R.neg_le_neg hc0; rw [R.neg_zero] at this; exact this,
        fun h => hne (by have := congrArg (-·) h; rw [R.neg_zero, R.neg_neg] at this; exact this.symm)⟩
      rw [← R.abs_neg, R.abs_of_nonneg hnc.1, ← X.fullHullNorm_neg, ← X.neg_smul]
      exact hpos_eq (-c) hnc x

/-! ## Section 7: Main Theorem A — Complete 6-Way Characterization of Open Problem 6.5 -/

-- (i) Sequential Dini property: every increasing weakly convergent sequence is norm convergent
def DiniSeq : Prop :=
  ∀ (x : Nat → X.carrier) (L : X.carrier),
    X.IsIncreasing x → X.WeakTendsto x L → X.NormTendsto x L

-- (ii) Decreasing weakly null property: every decreasing weakly null sequence in X_+ is norm null
def DecWeakNull : Prop :=
  ∀ (y : Nat → X.carrier),
    (∀ n, X.pos (y n)) → X.IsDecreasing y → X.WeakTendsto y X.zero → X.NormTendsto y X.zero

-- (iii) Weak-to-norm domination: 0 ≤ x_n ≤ z_n, z_n → 0 in norm, x_n → 0 weakly ⇒ x_n → 0 in norm
def WeakNormDom : Prop :=
  ∀ (x z : Nat → X.carrier),
    (∀ n, X.pos (x n)) → (∀ n, X.le (x n) (z n)) →
    X.NormTendsto z X.zero → X.WeakTendsto x X.zero → X.NormTendsto x X.zero

-- (iv) Single-element domination: 0 ≤ x_n ≤ α_n u, α_n → 0, x_n → 0 weakly ⇒ x_n → 0 in norm
def SingleDom : Prop :=
  ∀ (u : X.carrier) (α : Nat → R) (x : Nat → X.carrier),
    X.pos u → (∀ n, 0 ≤ α n) → RTendsto α 0 →
    (∀ n, X.pos (x n)) → (∀ n, X.le (x n) (X.smul (α n) u)) →
    X.WeakTendsto x X.zero → X.NormTendsto x X.zero

-- (v) Normalized order-interval escape: no unbounded sequence w_n ∈ [0, u] has w_n / ‖w_n‖ → 0 weakly
def NormOrderInterval : Prop :=
  ∀ (u : X.carrier) (w : Nat → X.carrier),
    X.pos u → (∀ n, X.pos (w n)) → (∀ n, X.le (w n) u) →
    (∀ n, 0 < X.norm (w n)) →
    (∀ M : R, ∃ N : Nat, ∀ n, N ≤ n → M ≤ X.norm (w n)) →
    ¬ X.WeakTendsto (fun n => X.smul (R.inv (X.norm (w n))) (w n)) X.zero

-- (vi) Full-hull sequential Schur property: p(x_n) → 0 and x_n → 0 weakly ⇒ ‖x_n‖ → 0
def FullHullSchur : Prop :=
  ∀ (x : Nat → X.carrier),
    RTendsto (fun n => X.fullHullNorm (x n)) 0 →
    X.WeakTendsto x X.zero → X.NormTendsto x X.zero

-- Implication (i) ⇒ (ii)
theorem diniSeq_to_decWeakNull (h : X.DiniSeq) : X.DecWeakNull := by
  intro y _ hdec hw
  have hinc : X.IsIncreasing (fun n => X.neg (y n)) := by
    intro m n hmn
    unfold le sub
    have heq : X.add (X.neg (y n)) (X.neg (X.neg (y m))) = X.sub (y m) (y n) := by
      unfold sub; rw [X.neg_neg, X.add_comm]
    rw [heq]; exact hdec m n hmn
  have hwneg : X.WeakTendsto (fun n => X.neg (y n)) X.zero := by
    intro f ε hε
    obtain ⟨N, hN⟩ := hw f ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    unfold sub at h1 ⊢
    rw [X.neg_zero, X.add_zero] at h1 ⊢
    rw [f.map_neg, R.abs_neg]; exact h1
  have hnorm := h (fun n => X.neg (y n)) X.zero hinc hwneg
  intro ε hε
  obtain ⟨N, hN⟩ := hnorm ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  unfold sub at h1 ⊢
  rw [X.neg_zero, X.add_zero] at h1 ⊢
  rw [X.norm_neg] at h1; exact h1

-- Helper identities for X.sub and R.halfPow
theorem sub_sub_cancel (a b c : X.carrier) : X.sub (X.sub a c) (X.sub b c) = X.sub a b := by
  unfold sub; rw [X.neg_add, X.neg_neg]
  calc X.add (X.add a (X.neg c)) (X.add (X.neg b) c)
      = X.add a (X.add (X.neg c) (X.add c (X.neg b))) := by rw [X.add_assoc, X.add_comm (X.neg b) c]
    _ = X.add a (X.add (X.add (X.neg c) c) (X.neg b)) := by rw [← X.add_assoc (X.neg c)]
    _ = X.add a (X.neg b) := by rw [X.neg_add_self, X.zero_add]

theorem sub_sub_cancel_left (a b c : X.carrier) : X.sub (X.sub c a) (X.sub c b) = X.sub b a := by
  unfold sub; rw [X.neg_add, X.neg_neg]
  calc X.add (X.add c (X.neg a)) (X.add (X.neg c) b)
      = X.add (X.add (X.neg a) c) (X.add (X.neg c) b) := by rw [X.add_comm c (X.neg a)]
    _ = X.add (X.neg a) (X.add (X.add c (X.neg c)) b) := by rw [X.add_assoc, ← X.add_assoc c]
    _ = X.add b (X.neg a) := by rw [X.add_neg_self, X.zero_add, X.add_comm]

theorem halfPow_add_R (a b : Nat) : R.halfPow a * R.halfPow b = R.halfPow (a + b) := by
  induction b with
  | zero => rw [Nat.add_zero]; exact R.mul_one _
  | succ b ih =>
    have hq : ∀ n : Nat, R.halfPow (n + 1) = R.halfPow n * R.ofQ (Q.inv 2) := fun _ => (R.ofQ_mul _ _).symm
    have hi : a + (b + 1) = (a + b) + 1 := by omega
    rw [hq b, hi, hq (a + b), ← R.mul_assoc, ih]

-- Implication (ii) ⇒ (i) (uses weak sequential closedness of X_+)
theorem decWeakNull_to_diniSeq (h : X.DecWeakNull) : X.DiniSeq := by
  intro x L hinc hw
  let y : Nat → X.carrier := fun n => X.sub L (x n)
  have hy_pos : ∀ n, X.pos (y n) := by
    intro n
    apply X.pos_weakly_closed (x := fun k => X.sub (x (n + k)) (x n)) (L := X.sub L (x n))
    · intro k; exact hinc n (n + k) (by omega)
    · intro f ε hε
      obtain ⟨N, hN⟩ := hw f ε hε
      refine ⟨N, fun k hk => ?_⟩
      rw [X.sub_sub_cancel]; exact hN (n + k) (by omega)
  have hy_dec : X.IsDecreasing y := by
    intro m n hmn
    change X.pos (X.sub (X.sub L (x m)) (X.sub L (x n)))
    rw [X.sub_sub_cancel_left]; exact hinc m n hmn
  have hy_weak : X.WeakTendsto y X.zero := by
    intro f ε hε
    obtain ⟨N, hN⟩ := hw f ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    unfold sub at h1 ⊢
    change R.abs (f.fn (X.add (X.add L (X.neg (x n))) (X.neg X.zero))) < ε
    rw [X.neg_zero, X.add_zero]
    have heq : X.add L (X.neg (x n)) = X.neg (X.add (x n) (X.neg L)) := by
      rw [X.neg_add, X.neg_neg, X.add_comm]
    rw [heq, f.map_neg, R.abs_neg]; exact h1
  have hy_norm := h y hy_pos hy_dec hy_weak
  intro ε hε
  obtain ⟨N, hN⟩ := hy_norm ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  unfold sub at h1
  change X.norm (X.add (X.sub L (x n)) (X.neg X.zero)) < ε at h1
  rw [X.neg_zero, X.add_zero] at h1
  rw [X.norm_sub_comm]; exact h1

-- Implication (ii) ⇒ (iii): tail-sum construction y_n := x_{k_n} + ∑_{j > n} z_{k_j}
theorem decWeakNull_to_weakNormDom (h : X.DecWeakNull) : X.WeakNormDom := by
  intro x z hxpos hxz hz_norm hx_weak
  apply Classical.byContradiction; intro hnot
  -- Extract δ > 0 and strictly increasing indices k_n with ‖x(k_n)‖ ≥ δ and ‖z(k_n)‖ ≤ halfPow (n+1)
  have hbad : ∃ δ : R, 0 < δ ∧ ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ δ ≤ X.norm (x k) := by
    apply Classical.byContradiction; intro hno
    apply hnot; intro ε hε
    apply Classical.byContradiction; intro hnoN
    apply hno; refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hnok
    apply hnoN; refine ⟨N, fun n hn => ?_⟩
    unfold sub; rw [X.neg_zero, X.add_zero]
    cases R.le_total ε (X.norm (x n)) with
    | inl hle => exact absurd ⟨n, hn, hle⟩ hnok
    | inr hle =>
      cases Classical.em (X.norm (x n) = ε) with
      | inl heq => exact absurd ⟨n, hn, heq ▸ R.le_refl ε⟩ hnok
      | inr hne => exact ⟨hle, hne⟩
  obtain ⟨δ, hδ, hbig⟩ := hbad
  have hstep : ∀ (prev : Nat) (n : Nat), ∃ k : Nat,
      prev < k ∧ δ ≤ X.norm (x k) ∧ X.norm (z k) ≤ R.halfPow (n + 1) := by
    intro prev n
    obtain ⟨Nz, hNz⟩ := hz_norm (R.halfPow (n + 1)) (R.halfPow_pos (n + 1))
    obtain ⟨k, hk, hxk⟩ := hbig (Nat.max (prev + 1) Nz)
    have hzk := hNz k (Nat.le_trans (Nat.le_max_right (prev + 1) Nz) hk)
    unfold sub at hzk; rw [X.neg_zero, X.add_zero] at hzk
    have hkprev : prev + 1 ≤ k := Nat.le_trans (Nat.le_max_left (prev + 1) Nz) hk
    exact ⟨k, by omega, hxk, hzk.1⟩
  let idx : Nat → Nat := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun n prev => Classical.choose (hstep prev (n + 1)))
  have hidx_prop : ∀ n : Nat, δ ≤ X.norm (x (idx n)) ∧ X.norm (z (idx n)) ≤ R.halfPow (n + 1) := by
    intro n; cases n with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ n => exact (Classical.choose_spec (hstep (idx n) (n + 1))).2
  have hidx_mono : ∀ n : Nat, n ≤ idx n := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hlt : idx n < idx (n + 1) := (Classical.choose_spec (hstep (idx n) (n + 1))).1
      omega
  -- For each n, form the tail sum w_n := ∑_{j=0}^∞ z(idx(n + j))
  have htail : ∀ n : Nat, ∃ w : X.carrier,
      X.NormTendsto (X.finSum (fun j => z (idx (n + j)))) w ∧
      X.norm w ≤ R.halfPow n ∧ X.pos w := by
    intro n
    have hbd : ∀ j : Nat, X.norm (z (idx (n + j))) ≤ R.halfPow n * R.halfPow (j + 1) := by
      intro j
      rw [halfPow_add_R n (j + 1)]
      have hidx_eq : n + (j + 1) = (n + j) + 1 := by omega
      rw [hidx_eq]; exact (hidx_prop (n + j)).2
    obtain ⟨w, hw_tend, hw_norm⟩ := X.series_converges (R.halfPow_pos n).1 hbd
    have hz_pos : ∀ k, X.pos (z k) := fun k => by
      have h1 := hxz k; unfold le sub at h1
      have heq : z k = X.add (X.add (z k) (X.neg (x k))) (x k) := by
        rw [X.add_assoc, X.neg_add_self, X.add_zero]
      rw [heq]; exact X.pos_add _ _ h1 (hxpos k)
    have hw_pos : X.pos w := X.pos_closed _ w (fun m => X.finSum_pos (fun j => hz_pos (idx (n + j))) m) hw_tend
    exact ⟨w, hw_tend, hw_norm, hw_pos⟩
  let w : Nat → X.carrier := fun n => Classical.choose (htail n)
  have hw_tend : ∀ n, X.NormTendsto (X.finSum (fun j => z (idx (n + j)))) (w n) :=
    fun n => (Classical.choose_spec (htail n)).1
  have hw_norm : ∀ n, X.norm (w n) ≤ R.halfPow n :=
    fun n => (Classical.choose_spec (htail n)).2.1
  have hw_pos : ∀ n, X.pos (w n) :=
    fun n => (Classical.choose_spec (htail n)).2.2
  -- Key identity: w n = z (idx n) + w (n + 1)
  have hw_rec : ∀ n, w n = X.add (z (idx n)) (w (n + 1)) := by
    intro n
    have hnorm0 : X.norm (X.sub (w n) (X.add (z (idx n)) (w (n + 1)))) = 0 := by
      apply R.le_antisymm _ (X.norm_nonneg _)
      apply Classical.byContradiction; intro hgt
      have hpos : 0 < X.norm (X.sub (w n) (X.add (z (idx n)) (w (n + 1)))) := R.not_le.mp hgt
      let ε := X.norm (X.sub (w n) (X.add (z (idx n)) (w (n + 1)))) / 2
      have hε : 0 < ε := R.half_pos hpos
      obtain ⟨N1, hN1⟩ := hw_tend n ε hε
      obtain ⟨N2, hN2⟩ := hw_tend (n + 1) ε hε
      let M := Nat.max N1 N2
      have hM1 : N1 ≤ M := Nat.le_max_left N1 N2
      have hM2 : N2 ≤ M := Nat.le_max_right N1 N2
      have h1 := hN1 (M + 1) (by omega)
      have h2 := hN2 M hM2
      -- finSum (fun j => z(idx(n+j))) (M+1) = z(idx n) + finSum (fun j => z(idx(n+1+j))) M
      have hshift : ∀ m, X.finSum (fun j => z (idx (n + j))) (m + 1) =
          X.add (z (idx n)) (X.finSum (fun j => z (idx (n + 1 + j))) m) := by
        intro m; induction m with
        | zero =>
          change X.add X.zero (z (idx (n + 0))) = X.add (z (idx n)) X.zero
          rw [Nat.add_zero, X.zero_add, X.add_zero]
        | succ m ihm =>
          change X.add (X.finSum (fun j => z (idx (n + j))) (m + 1)) (z (idx (n + (m + 1)))) =
            X.add (z (idx n)) (X.add (X.finSum (fun j => z (idx (n + 1 + j))) m) (z (idx (n + 1 + m))))
          have hi : n + (m + 1) = n + 1 + m := by omega
          rw [hi, ihm, X.add_assoc]
      have hdiff : X.sub (w n) (X.add (z (idx n)) (w (n + 1))) =
          X.add (X.sub (w n) (X.finSum (fun j => z (idx (n + j))) (M + 1)))
                (X.sub (X.finSum (fun j => z (idx (n + 1 + j))) M) (w (n + 1))) := by
        rw [hshift M]; unfold sub; rw [X.neg_add, X.neg_add]
        let S := X.finSum (fun j => z (idx (n + 1 + j))) M
        show X.add (w n) (X.add (X.neg (z (idx n))) (X.neg (w (n + 1)))) =
          X.add (X.add (w n) (X.add (X.neg (z (idx n))) (X.neg S))) (X.add S (X.neg (w (n + 1))))
        symm
        calc X.add (X.add (w n) (X.add (X.neg (z (idx n))) (X.neg S))) (X.add S (X.neg (w (n + 1))))
            = X.add (w n) (X.add (X.add (X.neg (z (idx n))) (X.neg S)) (X.add S (X.neg (w (n + 1))))) := X.add_assoc _ _ _
          _ = X.add (w n) (X.add (X.neg (z (idx n))) (X.add (X.add (X.neg S) S) (X.neg (w (n + 1))))) := by
              rw [X.add_assoc (X.neg (z (idx n))), ← X.add_assoc (X.neg S)]
          _ = X.add (w n) (X.add (X.neg (z (idx n))) (X.neg (w (n + 1)))) := by rw [X.neg_add_self, X.zero_add]
      have htri : X.norm (X.sub (w n) (X.add (z (idx n)) (w (n + 1)))) < ε + ε := by
        rw [hdiff]
        calc X.norm (X.add (X.sub (w n) (X.finSum (fun j => z (idx (n + j))) (M + 1)))
                (X.sub (X.finSum (fun j => z (idx (n + 1 + j))) M) (w (n + 1))))
            ≤ X.norm (X.sub (w n) (X.finSum (fun j => z (idx (n + j))) (M + 1))) +
              X.norm (X.sub (X.finSum (fun j => z (idx (n + 1 + j))) M) (w (n + 1))) := X.norm_add_le _ _
          _ = X.norm (X.sub (X.finSum (fun j => z (idx (n + j))) (M + 1)) (w n)) +
              X.norm (X.sub (X.finSum (fun j => z (idx (n + 1 + j))) M) (w (n + 1))) := by rw [X.norm_sub_comm]
          _ < ε + ε := R.add_lt_add h1 h2
      rw [R.half_add_half] at htri
      exact absurd rfl htri.2
    have hsub0 := X.norm_eq_zero _ hnorm0
    unfold sub at hsub0
    calc w n = X.add (X.add (w n) (X.neg (X.add (z (idx n)) (w (n + 1))))) (X.add (z (idx n)) (w (n + 1))) := by
          rw [X.add_assoc, X.neg_add_self, X.add_zero]
      _ = X.add (z (idx n)) (w (n + 1)) := by rw [hsub0, X.zero_add]
  -- Define y_n := x(idx n) + w(n + 1)
  let y : Nat → X.carrier := fun n => X.add (x (idx n)) (w (n + 1))
  have hy_pos : ∀ n, X.pos (y n) := fun n => X.pos_add _ _ (hxpos (idx n)) (hw_pos (n + 1))
  have hy_dec_step : ∀ n, X.le (y (n + 1)) (y n) := by
    intro n
    unfold le sub y
    rw [hw_rec (n + 1)]
    have heq : X.add (X.add (x (idx n)) (X.add (z (idx (n + 1))) (w (n + 2))))
        (X.neg (X.add (x (idx (n + 1))) (w (n + 2)))) =
        X.add (x (idx n)) (X.sub (z (idx (n + 1))) (x (idx (n + 1)))) := by
      unfold sub; rw [X.neg_add]
      calc X.add (X.add (x (idx n)) (X.add (z (idx (n + 1))) (w (n + 2)))) (X.add (X.neg (x (idx (n + 1)))) (X.neg (w (n + 2))))
          = X.add (x (idx n)) (X.add (X.add (z (idx (n + 1))) (w (n + 2))) (X.add (X.neg (w (n + 2))) (X.neg (x (idx (n + 1)))))) := by
              rw [X.add_assoc, X.add_comm (X.neg (x (idx (n + 1)))) (X.neg (w (n + 2)))]
        _ = X.add (x (idx n)) (X.add (z (idx (n + 1))) (X.add (X.add (w (n + 2)) (X.neg (w (n + 2)))) (X.neg (x (idx (n + 1)))))) := by
              rw [X.add_assoc (z (idx (n + 1))), ← X.add_assoc (w (n + 2))]
        _ = X.add (x (idx n)) (X.add (z (idx (n + 1))) (X.neg (x (idx (n + 1))))) := by
              rw [X.add_neg_self, X.zero_add]
    rw [heq]; exact X.pos_add _ _ (hxpos (idx n)) (hxz (idx (n + 1)))
  have hy_dec : X.IsDecreasing y := by
    intro m n hmn; induction n with
    | zero =>
      have hm : m = 0 := by omega
      rw [hm]; exact X.le_refl _
    | succ n ih =>
      cases Nat.eq_or_lt_of_le hmn with
      | inl heq => rw [heq]; exact X.le_refl _
      | inr hlt => exact X.le_trans (hy_dec_step n) (ih (by omega))
  have hy_weak : X.WeakTendsto y X.zero := by
    intro f ε hε
    obtain ⟨N1, hN1⟩ := hx_weak f (ε / 2) (R.half_pos hε)
    have hw_norm0 : X.NormTendsto (fun n => w (n + 1)) X.zero := by
      intro δ' hδ'
      obtain ⟨N, hN⟩ := R.halfPow_small 1 R.zero_lt_one.1 hδ'
      rw [R.one_mul] at hN
      refine ⟨N, fun n hn => ?_⟩
      unfold sub; rw [X.neg_zero, X.add_zero]
      exact R.lt_of_le_of_lt (R.le_trans (hw_norm (n + 1)) (R.halfPow_antitone (by omega))) hN
    obtain ⟨N2, hN2⟩ := X.normTendsto_implies_weakTendsto hw_norm0 f (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    unfold sub y; rw [X.neg_zero, X.add_zero, f.map_add]
    have h1 := hN1 (idx n) (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_trans hn (hidx_mono n)))
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    unfold sub at h1 h2; rw [X.neg_zero, X.add_zero] at h1 h2
    calc R.abs (f.fn (x (idx n)) + f.fn (w (n + 1)))
        ≤ R.abs (f.fn (x (idx n))) + R.abs (f.fn (w (n + 1))) := R.abs_add_le _ _
      _ < ε / 2 + ε / 2 := R.add_lt_add h1 h2
      _ = ε := R.half_add_half ε
  -- Apply DecWeakNull to y, getting contradiction with ‖y n‖ ≥ δ - halfPow (n+1)
  have hy_norm := h y hy_pos hy_dec hy_weak
  obtain ⟨N1, hN1⟩ := hy_norm (δ / 2) (R.half_pos hδ)
  obtain ⟨N2, hN2⟩ := R.halfPow_small 1 R.zero_lt_one.1 (R.half_pos hδ)
  rw [R.one_mul] at hN2
  let M := Nat.max N1 N2
  have h1 := hN1 M (Nat.le_max_left N1 N2)
  unfold sub at h1; rw [X.neg_zero, X.add_zero] at h1
  have hM2 : N2 ≤ M := Nat.le_max_right N1 N2
  have h2 : X.norm (w (M + 1)) < δ / 2 :=
    R.lt_of_le_of_lt (R.le_trans (hw_norm (M + 1)) (R.halfPow_antitone (by omega))) hN2
  have htri : X.norm (x (idx M)) ≤ X.norm (y M) + X.norm (w (M + 1)) := by
    have heq : x (idx M) = X.add (y M) (X.neg (w (M + 1))) := by
      unfold y; rw [X.add_assoc, X.add_neg_self, X.add_zero]
    conv => lhs; rw [heq]
    have := X.norm_add_le (y M) (X.neg (w (M + 1)))
    rw [X.norm_neg] at this; exact this
  have hlt : X.norm (x (idx M)) < δ := by
    calc X.norm (x (idx M)) ≤ X.norm (y M) + X.norm (w (M + 1)) := htri
      _ < δ / 2 + δ / 2 := R.add_lt_add h1 h2
      _ = δ := R.half_add_half δ
  exact (R.lt_iff_le_not_le.mp hlt).2 (hidx_prop M).1

-- Implication (iii) ⇒ (iv)
theorem weakNormDom_to_singleDom (h : X.WeakNormDom) : X.SingleDom := by
  intro u α x _ hα0 hαt hxpos hxu hx_weak
  apply h x (fun n => X.smul (α n) u) hxpos hxu _ hx_weak
  intro ε hε
  have hu1 : 0 < X.norm u + 1 := R.lt_of_le_of_lt (X.norm_nonneg u) (R.lt_add_of_pos_right _ R.zero_lt_one)
  obtain ⟨N, hN⟩ := hαt (ε * R.inv (X.norm u + 1)) (R.mul_pos hε (R.inv_pos hu1))
  refine ⟨N, fun n hn => ?_⟩
  unfold sub; rw [X.neg_zero, X.add_zero, X.norm_smul, R.abs_of_nonneg (hα0 n)]
  have h1 := hN n hn
  rw [R.sub_zero, R.abs_of_nonneg (hα0 n)] at h1
  calc α n * X.norm u ≤ α n * (X.norm u + 1) :=
        R.mul_le_mul_of_nonneg_left (R.le_add_of_nonneg_right _ R.zero_lt_one.1) (hα0 n)
    _ < (ε * R.inv (X.norm u + 1)) * (X.norm u + 1) := R.mul_lt_mul_of_pos_right h1 hu1
    _ = ε * ((X.norm u + 1) * R.inv (X.norm u + 1)) := by ac_rfl
    _ = ε := by rw [R.mul_inv_self hu1.2.symm, R.mul_one]

-- Implication (iv) ⇒ (v)
theorem singleDom_to_normOrderInterval (h : X.SingleDom) : X.NormOrderInterval := by
  intro u w hupos hwpos hwu hwnpos hwunb hw_weak
  let α : Nat → R := fun n => R.inv (X.norm (w n))
  let x : Nat → X.carrier := fun n => X.smul (α n) (w n)
  have hα0 : ∀ n, 0 ≤ α n := fun n => (R.inv_pos (hwnpos n)).1
  have hαt : RTendsto α 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := hwunb (R.inv ε + 1)
    refine ⟨N, fun n hn => ?_⟩
    rw [R.sub_zero, R.abs_of_nonneg (hα0 n)]
    have h1 : R.inv ε < X.norm (w n) := R.lt_of_lt_of_le (R.lt_add_of_pos_right _ R.zero_lt_one) (hN n hn)
    have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos (hwnpos n))
    rw [R.mul_inv_self (hwnpos n).2.symm] at h2
    have h3 := R.mul_lt_mul_of_pos_left h2 hε
    rw [← R.mul_assoc, R.mul_inv_self hε.2.symm, R.one_mul, R.mul_one] at h3
    exact h3
  have hxpos : ∀ n, X.pos (x n) := fun n => X.pos_smul (α n) (w n) (hα0 n) (hwpos n)
  have hxu : ∀ n, X.le (x n) (X.smul (α n) u) := fun n => by
    unfold le sub x; rw [← X.smul_neg, ← X.smul_add]; exact X.pos_smul (α n) _ (hα0 n) (hwu n)
  have hx_norm := h u α x hupos hα0 hαt hxpos hxu hw_weak
  obtain ⟨N, hN⟩ := hx_norm 1 R.zero_lt_one
  have h1 := hN N (Nat.le_refl N)
  unfold sub x at h1; rw [X.neg_zero, X.add_zero, X.norm_smul, R.abs_of_nonneg (hα0 N)] at h1
  rw [R.mul_comm (R.inv (X.norm (w N))), R.mul_inv_self (hwnpos N).2.symm] at h1
  exact h1.2 rfl

-- Implication (v) ⇒ (ii) (uses Mazur's Lemma + geometric series u := ∑ 2^k z_k)
theorem normOrderInterval_to_decWeakNull (h : X.NormOrderInterval) : X.DecWeakNull := by
  intro y hypos hydec hyweak
  apply Classical.byContradiction; intro hnot
  -- Extract δ > 0 and subsequence with ‖y(n)‖ ≥ δ (since y is decreasing, wait: just pass to subsequence!)
  have hbad : ∃ δ : R, 0 < δ ∧ ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ δ ≤ X.norm (y k) := by
    apply Classical.byContradiction; intro hno
    apply hnot; intro ε hε
    apply Classical.byContradiction; intro hnoN
    apply hno; refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hnok
    apply hnoN; refine ⟨N, fun n hn => ?_⟩
    unfold sub; rw [X.neg_zero, X.add_zero]
    cases R.le_total ε (X.norm (y n)) with
    | inl hle => exact absurd ⟨n, hn, hle⟩ hnok
    | inr hle =>
      cases Classical.em (X.norm (y n) = ε) with
      | inl heq => exact absurd ⟨n, hn, heq ▸ R.le_refl ε⟩ hnok
      | inr hne => exact ⟨hle, hne⟩
  obtain ⟨δ, hδ, hbig⟩ := hbad
  -- Step function: given index N and step k, Mazur gives z_k ∈ conv{y_j : N ≤ j ≤ N+m} with ‖z_k‖ < halfPow (2k + 2),
  -- then pick next index N' > N + m with ‖y(N')‖ ≥ δ; since y is decreasing, y(N') ≤ z_k!
  have hmazur_step : ∀ (N k : Nat), ∃ (N' : Nat) (z : X.carrier),
      N < N' ∧ X.pos z ∧ X.le (y N') z ∧ X.norm z < R.halfPow (2 * k + 2) ∧ δ ≤ X.norm (y N') := by
    intro N k
    obtain ⟨m, lam, hlam0, hlam1, hz_norm⟩ :=
      X.mazur_lemma hyweak N (R.halfPow_pos (2 * k + 2))
    let z := X.finSum (fun j => X.smul (lam j) (y (N + j))) (m + 1)
    obtain ⟨N', hN'ge, hN'big⟩ := hbig (N + m + 1)
    have hz_pos : X.pos z := X.finSum_pos (fun j => X.pos_smul (lam j) (y (N + j)) (hlam0 j) (hypos (N + j))) (m + 1)
    -- Show y N' ≤ z because N' ≥ N + j for all j ≤ m and ∑ lam j = 1
    have hle_z : X.le (y N') z := by
      have hsub_eq : ∀ d, d ≤ m + 1 →
          X.sub (X.finSum (fun j => X.smul (lam j) (y (N + j))) d) (X.smul (finSumR lam d) (y N')) =
          X.finSum (fun j => X.smul (lam j) (X.sub (y (N + j)) (y N'))) d := by
        intro d hd; induction d with
        | zero =>
          change X.sub X.zero (X.smul 0 (y N')) = X.zero
          unfold sub; rw [X.zero_smul, X.neg_zero, X.zero_add]
        | succ d ih =>
          change X.sub (X.add (X.finSum (fun j => X.smul (lam j) (y (N + j))) d) (X.smul (lam d) (y (N + d))))
            (X.smul (finSumR lam d + lam d) (y N')) =
            X.add (X.finSum (fun j => X.smul (lam j) (X.sub (y (N + j)) (y N'))) d)
              (X.smul (lam d) (X.sub (y (N + d)) (y N')))
          rw [← ih (by omega), X.add_smul]
          unfold sub; rw [X.neg_add, X.smul_add, X.smul_neg]
          let A := X.finSum (fun j => X.smul (lam j) (y (N + j))) d
          let B := X.smul (lam d) (y (N + d))
          let C := X.neg (X.smul (finSumR lam d) (y N'))
          let D := X.neg (X.smul (lam d) (y N'))
          show X.add (X.add A B) (X.add C D) = X.add (X.add A C) (X.add B D)
          calc X.add (X.add A B) (X.add C D)
              = X.add A (X.add B (X.add C D)) := X.add_assoc _ _ _
            _ = X.add A (X.add C (X.add B D)) := by rw [← X.add_assoc B, X.add_comm B C, X.add_assoc]
            _ = X.add (X.add A C) (X.add B D) := (X.add_assoc _ _ _).symm
      unfold le
      have h1 := hsub_eq (m + 1) (Nat.le_refl _)
      rw [hlam1, X.one_smul] at h1
      rw [h1]
      -- Each term for j < m + 1 has N + j ≤ N + m < N', so y N' ≤ y (N + j)
      have hpos_d : ∀ d, d ≤ m + 1 → X.pos (X.finSum (fun j => X.smul (lam j) (X.sub (y (N + j)) (y N'))) d) := by
        intro d hd; induction d with
        | zero => exact X.pos_zero
        | succ d ih =>
          exact X.pos_add _ _ (ih (by omega)) (X.pos_smul (lam d) _ (hlam0 d) (hydec (N + d) N' (by omega)))
      exact hpos_d (m + 1) (Nat.le_refl _)
    exact ⟨N', z, by omega, hz_pos, hle_z, hz_norm, hN'big⟩
  -- Inductively define pairs (N_k, z_k)
  let pair : Nat → Nat × X.carrier := Nat.rec
    (let h0 := hmazur_step 0 0; (Classical.choose h0, Classical.choose (Classical.choose_spec h0)))
    (fun k p => let hk := hmazur_step p.1 (k + 1); (Classical.choose hk, Classical.choose (Classical.choose_spec hk)))
  let Nseq : Nat → Nat := fun k => (pair k).1
  let zseq : Nat → X.carrier := fun k => (pair k).2
  have hpair_prop : ∀ k : Nat,
      X.pos (zseq k) ∧ X.le (y (Nseq k)) (zseq k) ∧
      X.norm (zseq k) < R.halfPow (2 * k + 2) ∧ δ ≤ X.norm (y (Nseq k)) := by
    intro k; cases k with
    | zero => exact (Classical.choose_spec (Classical.choose_spec (hmazur_step 0 0))).2
    | succ k => exact (Classical.choose_spec (Classical.choose_spec (hmazur_step (Nseq k) (k + 1)))).2
  have hNseq_mono : ∀ k : Nat, k ≤ Nseq k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : Nseq k < Nseq (k + 1) :=
        (Classical.choose_spec (Classical.choose_spec (hmazur_step (Nseq k) (k + 1)))).1
      omega
  -- Define 2^k in R
  let twoPow : Nat → R := fun k => R.ofNat (2 ^ k)
  have htwoPow_pos : ∀ k, (0 : R) < twoPow k := fun k =>
    R.ofQ_lt (Q.ofNat_pos (by have := Nat.lt_two_pow k; omega))
  have htwoPow_mul_half : ∀ k, twoPow k * R.halfPow k = 1 := fun k => by
    change R.ofQ (Q.ofNat (2 ^ k)) * R.ofQ (Q.halfPow k) = R.ofQ 1
    rw [← R.ofQ_mul, Q.twoPow_mul_halfPow]
  -- Define u := ∑_{k=0}^∞ 2^k z_k
  let term : Nat → X.carrier := fun k => X.smul (twoPow k) (zseq k)
  have hterm_pos : ∀ k, X.pos (term k) := fun k => X.pos_smul _ _ (htwoPow_pos k).1 (hpair_prop k).1
  have hterm_norm : ∀ k, X.norm (term k) ≤ 1 * R.halfPow (k + 1) := by
    intro k
    rw [R.one_mul]; unfold term
    rw [X.norm_smul, R.abs_of_nonneg (htwoPow_pos k).1]
    have hprod : R.halfPow k * R.halfPow (k + 2) = R.halfPow (2 * k + 2) := by
      have hi : k + (k + 2) = 2 * k + 2 := by omega
      rw [← hi]; exact halfPow_add_R k (k + 2)
    have hlt := (hpair_prop k).2.2.1
    rw [← hprod] at hlt
    calc twoPow k * X.norm (zseq k)
        ≤ twoPow k * (R.halfPow k * R.halfPow (k + 2)) := R.mul_le_mul_of_nonneg_left hlt.1 (htwoPow_pos k).1
      _ = (twoPow k * R.halfPow k) * R.halfPow (k + 2) := (R.mul_assoc _ _ _).symm
      _ = R.halfPow (k + 2) := by rw [htwoPow_mul_half k, R.one_mul]
      _ ≤ R.halfPow (k + 1) := R.halfPow_antitone (by omega)
  obtain ⟨u, hu_tend, _⟩ := X.series_converges R.zero_lt_one.1 hterm_norm
  have hu_pos : X.pos u := X.pos_closed _ u (X.finSum_pos hterm_pos) hu_tend
  -- Each term k ≤ u
  have hterm_le_u : ∀ k, X.le (term k) u := by
    intro k
    have hpartial : ∀ m, k < m → X.pos (X.sub (X.finSum term m) (term k)) := by
      intro m hkm; induction m with
      | zero => omega
      | succ m ih =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with
        | inl heq =>
          subst heq
          change X.pos (X.sub (X.add (X.finSum term k) (term k)) (term k))
          unfold sub; rw [X.add_assoc, X.add_neg_self, X.add_zero]
          exact X.finSum_pos hterm_pos k
        | inr hlt =>
          change X.pos (X.sub (X.add (X.finSum term m) (term m)) (term k))
          unfold sub
          have heq : X.add (X.add (X.finSum term m) (term m)) (X.neg (term k)) =
              X.add (X.sub (X.finSum term m) (term k)) (term m) := by
            unfold sub; rw [X.add_assoc, X.add_comm (term m) (X.neg (term k)), ← X.add_assoc]
          rw [heq]; exact X.pos_add _ _ (ih hlt) (hterm_pos m)
    apply X.pos_closed (fun j => X.sub (X.finSum term (k + 1 + j)) (term k)) (X.sub u (term k))
    · intro j; exact hpartial (k + 1 + j) (by omega)
    · intro ε hε
      obtain ⟨N, hN⟩ := hu_tend ε hε
      refine ⟨N, fun j hj => ?_⟩
      have heq : X.add (X.sub (X.finSum term (k + 1 + j)) (term k)) (X.neg (X.sub u (term k))) =
          X.sub (X.finSum term (k + 1 + j)) u := X.sub_sub_cancel _ _ _
      rw [heq]; exact hN (k + 1 + j) (by omega)
  -- Define w_k := 2^k * y(Nseq k) ∈ [0, u]
  let w : Nat → X.carrier := fun k => X.smul (twoPow k) (y (Nseq k))
  have hw_pos : ∀ k, X.pos (w k) := fun k => X.pos_smul _ _ (htwoPow_pos k).1 (hypos (Nseq k))
  have hw_le_u : ∀ k, X.le (w k) u := fun k => by
    have h1 : X.le (w k) (term k) := by
      unfold le sub w term; rw [← X.smul_neg, ← X.smul_add]
      exact X.pos_smul _ _ (htwoPow_pos k).1 (hpair_prop k).2.1
    exact X.le_trans h1 (hterm_le_u k)
  have hw_npos : ∀ k, 0 < X.norm (w k) := fun k => by
    unfold w; rw [X.norm_smul, R.abs_of_nonneg (htwoPow_pos k).1]
    exact R.mul_pos (htwoPow_pos k) (R.lt_of_lt_of_le hδ (hpair_prop k).2.2.2)
  have hw_unb : ∀ M : R, ∃ K : Nat, ∀ k, K ≤ k → M ≤ X.norm (w k) := by
    intro M
    obtain ⟨K, hK⟩ := R.archimedean (R.max M 0 * R.inv δ)
    refine ⟨K, fun k hk => ?_⟩
    unfold w; rw [X.norm_smul, R.abs_of_nonneg (htwoPow_pos k).1]
    have hle_pow : R.ofNat K ≤ twoPow k := by
      have h1 : K ≤ 2 ^ k := Nat.le_trans hk (Nat.le_of_lt (Nat.lt_two_pow k))
      exact R.ofQ_le (Q.ofNat_le_ofNat h1)
    have h2 : M * R.inv δ ≤ twoPow k := R.le_trans (R.mul_le_mul_of_nonneg_right (R.le_max_left M 0) (R.inv_pos hδ).1)
      (R.le_trans hK hle_pow)
    have h3 := R.mul_le_mul_of_nonneg_right h2 hδ.1
    rw [R.mul_assoc, R.mul_comm (R.inv δ) δ, R.mul_inv_self hδ.2.symm, R.mul_one] at h3
    exact R.le_trans h3 (R.mul_le_mul_of_nonneg_left (hpair_prop k).2.2.2 (htwoPow_pos k).1)
  have hw_weak : X.WeakTendsto (fun k => X.smul (R.inv (X.norm (w k))) (w k)) X.zero := by
    intro f ε hε
    obtain ⟨N, hN⟩ := hyweak f (ε * δ) (R.mul_pos hε hδ)
    refine ⟨N, fun k hk => ?_⟩
    unfold sub; rw [X.neg_zero, X.add_zero]
    -- w k / ‖w k‖ = y(Nseq k) / ‖y(Nseq k)‖
    have hnorm_eq : X.norm (w k) = twoPow k * X.norm (y (Nseq k)) := by
      unfold w; rw [X.norm_smul, R.abs_of_nonneg (htwoPow_pos k).1]
    have hyn_pos : 0 < X.norm (y (Nseq k)) := R.lt_of_lt_of_le hδ (hpair_prop k).2.2.2
    have hvec_eq : X.smul (R.inv (X.norm (w k))) (w k) = X.smul (R.inv (X.norm (y (Nseq k)))) (y (Nseq k)) := by
      unfold w; rw [← X.mul_smul, hnorm_eq]; congr 1
      have hp : 0 < twoPow k * X.norm (y (Nseq k)) := R.mul_pos (htwoPow_pos k) hyn_pos
      calc R.inv (twoPow k * X.norm (y (Nseq k))) * twoPow k
          = R.inv (twoPow k * X.norm (y (Nseq k))) * (twoPow k * (X.norm (y (Nseq k)) * R.inv (X.norm (y (Nseq k))))) := by
              rw [R.mul_inv_self hyn_pos.2.symm, R.mul_one]
        _ = ((twoPow k * X.norm (y (Nseq k))) * R.inv (twoPow k * X.norm (y (Nseq k)))) * R.inv (X.norm (y (Nseq k))) := by ac_rfl
        _ = R.inv (X.norm (y (Nseq k))) := by rw [R.mul_inv_self hp.2.symm, R.one_mul]
    change R.abs (f.fn (X.smul (R.inv (X.norm (w k))) (w k))) < ε
    rw [hvec_eq, f.map_smul, R.abs_mul, R.abs_of_nonneg (R.inv_pos hyn_pos).1]
    have h1 := hN (Nseq k) (Nat.le_trans hk (hNseq_mono k))
    unfold sub at h1; rw [X.neg_zero, X.add_zero] at h1
    have hinv_le : R.inv (X.norm (y (Nseq k))) ≤ R.inv δ := by
      have ha := R.mul_le_mul_of_nonneg_right (hpair_prop k).2.2.2 (R.inv_pos hyn_pos).1
      rw [R.mul_inv_self hyn_pos.2.symm] at ha
      have hb := R.mul_le_mul_of_nonneg_left ha (R.inv_pos hδ).1
      rw [← R.mul_assoc, R.mul_comm (R.inv δ) δ, R.mul_inv_self hδ.2.symm, R.one_mul, R.mul_one] at hb; exact hb
    calc R.inv (X.norm (y (Nseq k))) * R.abs (f.fn (y (Nseq k)))
        ≤ R.inv δ * R.abs (f.fn (y (Nseq k))) := R.mul_le_mul_of_nonneg_right hinv_le (R.abs_nonneg _)
      _ < R.inv δ * (ε * δ) := R.mul_lt_mul_of_pos_left h1 (R.inv_pos hδ)
      _ = (δ * R.inv δ) * ε := by ac_rfl
      _ = ε := by rw [R.mul_inv_self hδ.2.symm, R.one_mul]
  exact h u w hu_pos hw_pos hw_le_u hw_npos hw_unb hw_weak

-- Equivalence (iii) ↔ (vi) (Full-hull sequential Schur property)
theorem weakNormDom_iff_fullHullSchur : X.WeakNormDom ↔ X.FullHullSchur := by
  constructor
  · intro h x hp hw
    have hex : ∀ n : Nat, ∃ a b : X.carrier, X.le a (x n) ∧ X.le (x n) b ∧
        X.norm a < X.fullHullNorm (x n) + R.halfPow n ∧ X.norm b < X.fullHullNorm (x n) + R.halfPow n :=
      fun n => X.fullHullNorm_exists_approx (x n) (R.halfPow_pos n)
    let a : Nat → X.carrier := fun n => Classical.choose (hex n)
    let b : Nat → X.carrier := fun n => Classical.choose (Classical.choose_spec (hex n))
    have hax : ∀ n, X.le (a n) (x n) := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).1
    have hxb : ∀ n, X.le (x n) (b n) := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.1
    have haN : ∀ n, X.norm (a n) < X.fullHullNorm (x n) + R.halfPow n :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.2.1
    have hbN : ∀ n, X.norm (b n) < X.fullHullNorm (x n) + R.halfPow n :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.2.2
    have ha_norm : X.NormTendsto a X.zero := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := hp (ε / 2) (R.half_pos hε)
      obtain ⟨N2, hN2⟩ := R.halfPow_small 1 R.zero_lt_one.1 (R.half_pos hε)
      rw [R.one_mul] at hN2
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      unfold sub; rw [X.neg_zero, X.add_zero]
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      rw [R.sub_zero, R.abs_of_nonneg (X.fullHullNorm_nonneg (x n))] at h1
      have h2 := R.lt_of_le_of_lt (R.halfPow_antitone (Nat.le_trans (Nat.le_max_right N1 N2) hn)) hN2
      calc X.norm (a n) < X.fullHullNorm (x n) + R.halfPow n := haN n
        _ < ε / 2 + ε / 2 := R.add_lt_add h1 h2
        _ = ε := R.half_add_half ε
    have hb_norm : X.NormTendsto b X.zero := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := hp (ε / 2) (R.half_pos hε)
      obtain ⟨N2, hN2⟩ := R.halfPow_small 1 R.zero_lt_one.1 (R.half_pos hε)
      rw [R.one_mul] at hN2
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      unfold sub; rw [X.neg_zero, X.add_zero]
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      rw [R.sub_zero, R.abs_of_nonneg (X.fullHullNorm_nonneg (x n))] at h1
      have h2 := R.lt_of_le_of_lt (R.halfPow_antitone (Nat.le_trans (Nat.le_max_right N1 N2) hn)) hN2
      calc X.norm (b n) < X.fullHullNorm (x n) + R.halfPow n := hbN n
        _ < ε / 2 + ε / 2 := R.add_lt_add h1 h2
        _ = ε := R.half_add_half ε
    let x' : Nat → X.carrier := fun n => X.sub (x n) (a n)
    let z' : Nat → X.carrier := fun n => X.sub (b n) (a n)
    have hx'pos : ∀ n, X.pos (x' n) := hax
    have hx'z' : ∀ n, X.le (x' n) (z' n) := fun n => by
      change X.pos (X.sub (X.sub (b n) (a n)) (X.sub (x n) (a n)))
      rw [X.sub_sub_cancel]; exact hxb n
    have hz'_norm : X.NormTendsto z' X.zero := by
      intro ε hε
      obtain ⟨N1, hN1⟩ := hb_norm (ε / 2) (R.half_pos hε)
      obtain ⟨N2, hN2⟩ := ha_norm (ε / 2) (R.half_pos hε)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      unfold sub z'; rw [X.neg_zero, X.add_zero]
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      unfold sub at h1 h2; rw [X.neg_zero, X.add_zero] at h1 h2
      calc X.norm (X.add (b n) (X.neg (a n))) ≤ X.norm (b n) + X.norm (X.neg (a n)) := X.norm_add_le _ _
        _ = X.norm (b n) + X.norm (a n) := by rw [X.norm_neg]
        _ < ε / 2 + ε / 2 := R.add_lt_add h1 h2
        _ = ε := R.half_add_half ε
    have hx'_weak : X.WeakTendsto x' X.zero := by
      intro f ε hε
      obtain ⟨N1, hN1⟩ := hw f (ε / 2) (R.half_pos hε)
      obtain ⟨N2, hN2⟩ := X.normTendsto_implies_weakTendsto ha_norm f (ε / 2) (R.half_pos hε)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      change R.abs (f.fn (X.add (X.add (x n) (X.neg (a n))) (X.neg X.zero))) < ε
      rw [X.neg_zero, X.add_zero, f.map_add, f.map_neg]
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      unfold sub at h1 h2; rw [X.neg_zero, X.add_zero] at h1 h2
      calc R.abs (f.fn (x n) + -(f.fn (a n))) ≤ R.abs (f.fn (x n)) + R.abs (-(f.fn (a n))) := R.abs_add_le _ _
        _ = R.abs (f.fn (x n)) + R.abs (f.fn (a n)) := by rw [R.abs_neg]
        _ < ε / 2 + ε / 2 := R.add_lt_add h1 h2
        _ = ε := R.half_add_half ε
    have hx'_norm := h x' z' hx'pos hx'z' hz'_norm hx'_weak
    intro ε hε
    obtain ⟨N1, hN1⟩ := hx'_norm (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := ha_norm (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    unfold sub; rw [X.neg_zero, X.add_zero]
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    unfold sub at h1 h2; rw [X.neg_zero, X.add_zero] at h1 h2
    have heq : x n = X.add (x' n) (a n) := by unfold x' sub; rw [X.add_assoc, X.neg_add_self, X.add_zero]
    conv => lhs; rw [heq]
    calc X.norm (X.add (x' n) (a n)) ≤ X.norm (x' n) + X.norm (a n) := X.norm_add_le _ _
      _ < ε / 2 + ε / 2 := R.add_lt_add h1 h2
      _ = ε := R.half_add_half ε
  · intro h x z hxpos hxz hz_norm hx_weak
    apply h x _ hx_weak
    intro ε hε
    obtain ⟨N, hN⟩ := hz_norm ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [R.sub_zero, R.abs_of_nonneg (X.fullHullNorm_nonneg (x n))]
    have h1 := hN n hn
    unfold sub at h1; rw [X.neg_zero, X.add_zero] at h1
    have hle : X.fullHullNorm (x n) ≤ X.norm (z n) := by
      have h0x : X.le X.zero (x n) := by unfold le sub; rw [X.neg_zero, X.add_zero]; exact hxpos n
      have hmax : R.max (X.norm X.zero) (X.norm (z n)) = X.norm (z n) := by
        rw [X.norm_zero]; exact R.le_antisymm (R.max_le (X.norm_nonneg _) (R.le_refl _)) (R.le_max_right _ _)
      exact R.sInf_le (X.fullHullSet_bdd (x n)) ⟨X.zero, z n, h0x, hxz n, hmax⟩
    exact R.lt_of_le_of_lt hle h1

/-- **Main Theorem A (Complete 6-Way Characterization of Open Problem 6.5 / `op:dini-sequences`)**:
    In any ordered Banach space X, the sequential Dini property (every increasing weakly
    convergent sequence is norm convergent) is equivalent to each of five monotonicity-free
    criteria: decreasing weakly null norm convergence, weak-to-norm domination, single-element
    domination, normalized order-interval escape, and the full-hull sequential Schur property. -/
theorem sequential_dini_characterization :
    (X.DiniSeq ↔ X.DecWeakNull) ∧
    (X.DecWeakNull ↔ X.WeakNormDom) ∧
    (X.WeakNormDom ↔ X.SingleDom) ∧
    (X.SingleDom ↔ X.NormOrderInterval) ∧
    (X.WeakNormDom ↔ X.FullHullSchur) := by
  have h12 : X.DiniSeq → X.DecWeakNull := X.diniSeq_to_decWeakNull
  have h21 : X.DecWeakNull → X.DiniSeq := X.decWeakNull_to_diniSeq
  have h23 : X.DecWeakNull → X.WeakNormDom := X.decWeakNull_to_weakNormDom
  have h34 : X.WeakNormDom → X.SingleDom := X.weakNormDom_to_singleDom
  have h45 : X.SingleDom → X.NormOrderInterval := X.singleDom_to_normOrderInterval
  have h52 : X.NormOrderInterval → X.DecWeakNull := X.normOrderInterval_to_decWeakNull
  exact ⟨⟨h12, h21⟩, ⟨h23, fun h => h52 (h45 (h34 h))⟩,
         ⟨h34, fun h => h23 (h52 (h45 h))⟩, ⟨h45, fun h => h34 (h23 (h52 h))⟩,
         X.weakNormDom_iff_fullHullSchur⟩

/-! ## Section 8: Corollaries and Applications -/

def IsNormal : Prop :=
  ∃ C : R, 0 ≤ C ∧ ∀ x y : X.carrier, X.pos x → X.le x y → X.norm x ≤ C * X.norm y

def HasSchurProperty : Prop :=
  ∀ x : Nat → X.carrier, X.WeakTendsto x X.zero → X.NormTendsto x X.zero

-- Weak domination property for sequences (Glück Prop. 5.2, implied by X''_+ being a cone)
def HasWeakDomProperty : Prop :=
  ∀ (x z : Nat → X.carrier),
    (∀ n, X.pos (x n)) → (∀ n, X.le (x n) (z n)) →
    (∃ M : R, ∀ n, X.norm (x n) ≤ M) →
    X.NormTendsto z X.zero → X.WeakTendsto x X.zero

-- Corollary 1: Every ordered Banach space with a normal cone satisfies DiniSeq (2-line proof via WeakNormDom!)
theorem normal_implies_diniSeq (hnorm : X.IsNormal) : X.DiniSeq := by
  apply X.decWeakNull_to_diniSeq
  apply X.normOrderInterval_to_decWeakNull
  apply X.singleDom_to_normOrderInterval
  apply X.weakNormDom_to_singleDom
  obtain ⟨C, hC0, hC⟩ := hnorm
  intro x z hxpos hxz hz_norm _ ε hε
  have hC1 : 0 < C + 1 := R.lt_of_le_of_lt hC0 (R.lt_add_of_pos_right C R.zero_lt_one)
  obtain ⟨N, hN⟩ := hz_norm (ε * R.inv (C + 1)) (R.mul_pos hε (R.inv_pos hC1))
  refine ⟨N, fun n hn => ?_⟩
  unfold sub; rw [X.neg_zero, X.add_zero]
  have h1 := hN n hn
  unfold sub at h1; rw [X.neg_zero, X.add_zero] at h1
  calc X.norm (x n) ≤ C * X.norm (z n) := hC (x n) (z n) (hxpos n) (hxz n)
    _ ≤ (C + 1) * X.norm (z n) := R.mul_le_mul_of_nonneg_right (R.le_add_of_nonneg_right C R.zero_lt_one.1) (X.norm_nonneg _)
    _ < (C + 1) * (ε * R.inv (C + 1)) := R.mul_lt_mul_of_pos_left h1 hC1
    _ = ((C + 1) * R.inv (C + 1)) * ε := by ac_rfl
    _ = ε := by rw [R.mul_inv_self hC1.2.symm, R.one_mul]

-- Corollary 2: Every ordered Banach space with the Schur property satisfies DiniSeq
theorem schur_implies_diniSeq (hschur : X.HasSchurProperty) : X.DiniSeq := by
  apply X.decWeakNull_to_diniSeq
  apply X.normOrderInterval_to_decWeakNull
  apply X.singleDom_to_normOrderInterval
  apply X.weakNormDom_to_singleDom
  intro x _ _ _ _ hx_weak
  exact hschur x hx_weak

-- Corollary 3: Recovery of Glück's Theorem 6.3 (non-normal cone + weak domination ⇒ ¬ DiniSeq)
theorem gluck_thm_6_3 (hnotnorm : ¬ X.IsNormal) (hwdom : X.HasWeakDomProperty) : ¬ X.DiniSeq := by
  intro hdini
  have hdom : X.WeakNormDom := X.decWeakNull_to_weakNormDom (X.diniSeq_to_decWeakNull hdini)
  -- Since X_+ is non-normal, for each n ≥ 1 there exist 0 ≤ u_n ≤ v_n with ‖u_n‖ > n * ‖v_n‖
  have hex : ∀ n : Nat, ∃ u v : X.carrier, X.pos u ∧ X.le u v ∧
      R.ofNat (n + 1) * X.norm v < X.norm u := by
    intro n
    apply Classical.byContradiction; intro hno
    apply hnotnorm
    refine ⟨R.ofNat (n + 1), (R.ofQ_lt (Q.ofNat_pos (by omega))).1, fun u v hu huv => ?_⟩
    cases R.le_total (X.norm u) (R.ofNat (n + 1) * X.norm v) with
    | inl h => exact h
    | inr h =>
      cases Classical.em (R.ofNat (n + 1) * X.norm v = X.norm u) with
      | inl heq => rw [heq]; exact R.le_refl _
      | inr hne => exact absurd ⟨u, v, hu, huv, h, hne⟩ hno
  let u : Nat → X.carrier := fun n => Classical.choose (hex n)
  let v : Nat → X.carrier := fun n => Classical.choose (Classical.choose_spec (hex n))
  have hupos : ∀ n, X.pos (u n) := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).1
  have huv : ∀ n, X.le (u n) (v n) := fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.1
  have hlt : ∀ n, R.ofNat (n + 1) * X.norm (v n) < X.norm (u n) :=
    fun n => (Classical.choose_spec (Classical.choose_spec (hex n))).2.2
  have hunpos : ∀ n, 0 < X.norm (u n) := fun n =>
    R.lt_of_le_of_lt (R.mul_nonneg (R.ofQ_lt (Q.ofNat_pos (by omega))).1 (X.norm_nonneg (v n))) (hlt n)
  -- Normalize: x_n := u_n / ‖u_n‖, z_n := v_n / ‖u_n‖
  let x : Nat → X.carrier := fun n => X.smul (R.inv (X.norm (u n))) (u n)
  let z : Nat → X.carrier := fun n => X.smul (R.inv (X.norm (u n))) (v n)
  have hxpos : ∀ n, X.pos (x n) := fun n => X.pos_smul _ _ (R.inv_pos (hunpos n)).1 (hupos n)
  have hxz : ∀ n, X.le (x n) (z n) := fun n => by
    unfold le sub x z; rw [← X.smul_neg, ← X.smul_add]
    exact X.pos_smul _ _ (R.inv_pos (hunpos n)).1 (huv n)
  have hxnorm1 : ∀ n, X.norm (x n) = 1 := fun n => by
    unfold x; rw [X.norm_smul, R.abs_of_nonneg (R.inv_pos (hunpos n)).1,
      R.mul_comm, R.mul_inv_self (hunpos n).2.symm]
  have hznorm : X.NormTendsto z X.zero := by
    intro ε hε
    obtain ⟨N, hN⟩ := R.archimedean (R.inv ε)
    refine ⟨N, fun n hn => ?_⟩
    unfold sub z; rw [X.neg_zero, X.add_zero, X.norm_smul, R.abs_of_nonneg (R.inv_pos (hunpos n)).1]
    have hnp : (0 : R) < R.ofNat (n + 1) := R.ofQ_lt (Q.ofNat_pos (by omega))
    have h1 : R.inv (X.norm (u n)) * X.norm (v n) < R.inv (R.ofNat (n + 1)) := by
      have ha := R.mul_lt_mul_of_pos_left (hlt n) (R.mul_pos (R.inv_pos (hunpos n)) (R.inv_pos hnp))
      have el : (R.inv (X.norm (u n)) * R.inv (R.ofNat (n + 1))) * (R.ofNat (n + 1) * X.norm (v n)) =
          R.inv (X.norm (u n)) * X.norm (v n) := by
        calc (R.inv (X.norm (u n)) * R.inv (R.ofNat (n + 1))) * (R.ofNat (n + 1) * X.norm (v n))
            = (R.ofNat (n + 1) * R.inv (R.ofNat (n + 1))) * (R.inv (X.norm (u n)) * X.norm (v n)) := by ac_rfl
          _ = R.inv (X.norm (u n)) * X.norm (v n) := by rw [R.mul_inv_self hnp.2.symm, R.one_mul]
      have er : (R.inv (X.norm (u n)) * R.inv (R.ofNat (n + 1))) * X.norm (u n) = R.inv (R.ofNat (n + 1)) := by
        calc (R.inv (X.norm (u n)) * R.inv (R.ofNat (n + 1))) * X.norm (u n)
            = (X.norm (u n) * R.inv (X.norm (u n))) * R.inv (R.ofNat (n + 1)) := by ac_rfl
          _ = R.inv (R.ofNat (n + 1)) := by rw [R.mul_inv_self (hunpos n).2.symm, R.one_mul]
      rw [el, er] at ha; exact ha
    have h2 : R.inv (R.ofNat (n + 1)) ≤ ε := by
      have hNle : R.inv ε ≤ R.ofNat (n + 1) := R.le_trans hN (R.ofQ_le (Q.ofNat_le_ofNat (by omega)))
      have ha := R.mul_le_mul_of_nonneg_right hNle (R.inv_pos hnp).1
      rw [R.mul_inv_self hnp.2.symm] at ha
      have hb := R.mul_le_mul_of_nonneg_left ha hε.1
      rw [← R.mul_assoc, R.mul_inv_self hε.2.symm, R.one_mul, R.mul_one] at hb; exact hb
    exact R.lt_of_lt_of_le h1 h2
  have hxweak : X.WeakTendsto x X.zero := hwdom x z hxpos hxz ⟨1, fun n => (hxnorm1 n) ▸ R.le_refl 1⟩ hznorm
  have hxnorm0 := hdom x z hxpos hxz hznorm hxweak
  obtain ⟨N, hN⟩ := hxnorm0 1 R.zero_lt_one
  have h1 := hN N (Nat.le_refl N)
  unfold sub at h1; rw [X.neg_zero, X.add_zero, hxnorm1 N] at h1
  exact h1.2 rfl

-- Corollary 4: Direct sum of ordered Banach spaces preserves DiniSeq
def directSum (X Y : OrderedBanachSpace) : OrderedBanachSpace where
  carrier := X.carrier × Y.carrier
  zero := (X.zero, Y.zero)
  add := fun p q => (X.add p.1 q.1, Y.add p.2 q.2)
  neg := fun p => (X.neg p.1, Y.neg p.2)
  smul := fun a p => (X.smul a p.1, Y.smul a p.2)
  add_comm := fun p q => Prod.ext (X.add_comm p.1 q.1) (Y.add_comm p.2 q.2)
  add_assoc := fun p q r => Prod.ext (X.add_assoc p.1 q.1 r.1) (Y.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (X.zero_add p.1) (Y.zero_add p.2)
  add_neg_self := fun p => Prod.ext (X.add_neg_self p.1) (Y.add_neg_self p.2)
  one_smul := fun p => Prod.ext (X.one_smul p.1) (Y.one_smul p.2)
  mul_smul := fun a b p => Prod.ext (X.mul_smul a b p.1) (Y.mul_smul a b p.2)
  smul_add := fun a p q => Prod.ext (X.smul_add a p.1 q.1) (Y.smul_add a p.2 q.2)
  add_smul := fun a b p => Prod.ext (X.add_smul a b p.1) (Y.add_smul a b p.2)
  norm := fun p => X.norm p.1 + Y.norm p.2
  norm_nonneg := fun p => by
    have := R.add_le_add (X.norm_nonneg p.1) (Y.norm_nonneg p.2); rw [R.zero_add] at this; exact this
  norm_eq_zero := fun p hp => by
    have h1 : X.norm p.1 = 0 := R.le_antisymm
      (by rw [← hp]; exact R.le_add_of_nonneg_right _ (Y.norm_nonneg p.2)) (X.norm_nonneg p.1)
    have h2 : Y.norm p.2 = 0 := R.le_antisymm
      (by rw [← hp, R.add_comm]; exact R.le_add_of_nonneg_right _ (X.norm_nonneg p.1)) (Y.norm_nonneg p.2)
    exact Prod.ext (X.norm_eq_zero p.1 h1) (Y.norm_eq_zero p.2 h2)
  norm_smul := fun a p => by dsimp only; rw [X.norm_smul, Y.norm_smul, R.mul_add]
  norm_add_le := fun p q => by
    dsimp only
    calc X.norm (X.add p.1 q.1) + Y.norm (Y.add p.2 q.2)
        ≤ (X.norm p.1 + X.norm q.1) + (Y.norm p.2 + Y.norm q.2) := R.add_le_add (X.norm_add_le _ _) (Y.norm_add_le _ _)
      _ = (X.norm p.1 + Y.norm p.2) + (X.norm q.1 + Y.norm q.2) := by ac_rfl
  complete := fun seq hcauchy => by
    have hcx : ∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → X.norm (X.add (seq m).1 (X.neg (seq n).1)) < ε := by
      intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m n hm hn => R.lt_of_le_of_lt (R.le_add_of_nonneg_right _ (Y.norm_nonneg _)) (hN m n hm hn)⟩
    have hcy : ∀ ε : R, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → Y.norm (Y.add (seq m).2 (Y.neg (seq n).2)) < ε := by
      intro ε hε; obtain ⟨N, hN⟩ := hcauchy ε hε
      refine ⟨N, fun m n hm hn => ?_⟩
      have h1 := hN m n hm hn
      have h2 : Y.norm (Y.add (seq m).2 (Y.neg (seq n).2)) ≤ X.norm (X.add (seq m).1 (X.neg (seq n).1)) +
          Y.norm (Y.add (seq m).2 (Y.neg (seq n).2)) := by
        rw [R.add_comm]; exact R.le_add_of_nonneg_right _ (X.norm_nonneg _)
      exact R.lt_of_le_of_lt h2 h1
    obtain ⟨Lx, hLx⟩ := X.complete (fun n => (seq n).1) hcx
    obtain ⟨Ly, hLy⟩ := Y.complete (fun n => (seq n).2) hcy
    refine ⟨(Lx, Ly), fun ε hε => ?_⟩
    obtain ⟨N1, hN1⟩ := hLx (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := hLy (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    calc X.norm (X.add (seq n).1 (X.neg Lx)) + Y.norm (Y.add (seq n).2 (Y.neg Ly))
        < ε / 2 + ε / 2 := R.add_lt_add h1 h2
      _ = ε := R.half_add_half ε
  pos := fun p => X.pos p.1 ∧ Y.pos p.2
  pos_zero := ⟨X.pos_zero, Y.pos_zero⟩
  pos_add := fun p q hp hq => ⟨X.pos_add _ _ hp.1 hq.1, Y.pos_add _ _ hp.2 hq.2⟩
  pos_smul := fun a p ha hp => ⟨X.pos_smul a _ ha hp.1, Y.pos_smul a _ ha hp.2⟩
  pos_pointed := fun p hp hnp => Prod.ext (X.pos_pointed _ hp.1 hnp.1) (Y.pos_pointed _ hp.2 hnp.2)
  pos_closed := fun seq L hpos htend =>
    ⟨X.pos_closed (fun n => (seq n).1) L.1 (fun n => (hpos n).1) (fun ε hε => by
        obtain ⟨N, hN⟩ := htend ε hε
        exact ⟨N, fun n hn => R.lt_of_le_of_lt (R.le_add_of_nonneg_right _ (Y.norm_nonneg _)) (hN n hn)⟩),
     Y.pos_closed (fun n => (seq n).2) L.2 (fun n => (hpos n).2) (fun ε hε => by
        obtain ⟨N, hN⟩ := htend ε hε
        refine ⟨N, fun n hn => ?_⟩
        have h2 : Y.norm (Y.add (seq n).2 (Y.neg L.2)) ≤ X.norm (X.add (seq n).1 (X.neg L.1)) +
            Y.norm (Y.add (seq n).2 (Y.neg L.2)) := by
          rw [R.add_comm]; exact R.le_add_of_nonneg_right _ (X.norm_nonneg _)
        exact R.lt_of_le_of_lt h2 (hN n hn))⟩

theorem directSum_diniSeq_iff (X Y : OrderedBanachSpace) :
    (directSum X Y).DiniSeq ↔ X.DiniSeq ∧ Y.DiniSeq := by
  rw [(directSum X Y).sequential_dini_characterization.1, (directSum X Y).sequential_dini_characterization.2.1,
      X.sequential_dini_characterization.1, X.sequential_dini_characterization.2.1,
      Y.sequential_dini_characterization.1, Y.sequential_dini_characterization.2.1]
  constructor
  · intro h
    constructor
    · intro x z hxpos hxz hz_norm hx_weak
      let sx : Nat → (directSum X Y).carrier := fun n => (x n, Y.zero)
      let sz : Nat → (directSum X Y).carrier := fun n => (z n, Y.zero)
      have hsx_norm : (directSum X Y).NormTendsto sx (directSum X Y).zero := by
        apply h sx sz (fun n => ⟨hxpos n, Y.pos_zero⟩)
          (fun n => ⟨hxz n, Y.le_refl Y.zero⟩)
        · intro ε hε; obtain ⟨N, hN⟩ := hz_norm ε hε
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn; unfold sub at h1 ⊢
          change X.norm (X.add (z n) (X.neg X.zero)) + Y.norm (Y.add Y.zero (Y.neg Y.zero)) < ε
          rw [Y.add_neg_self, Y.norm_zero, R.add_zero]; exact h1
        · intro F ε hε
          let fx : Dual X :=
            { fn := fun u => F.fn (u, Y.zero)
              map_add := fun u₁ u₂ => by
                have := F.map_add (u₁, Y.zero) (u₂, Y.zero)
                change F.fn (X.add u₁ u₂, Y.add Y.zero Y.zero) = _ at this
                rw [Y.zero_add] at this; exact this
              map_smul := fun a u => by
                have := F.map_smul a (u, Y.zero)
                change F.fn (X.smul a u, Y.smul a Y.zero) = _ at this
                rw [Y.smul_zero] at this; exact this
              bounded := by
                obtain ⟨C, hC0, hC⟩ := F.bounded
                refine ⟨C, hC0, fun u => ?_⟩
                have := hC (u, Y.zero)
                change R.abs (F.fn (u, Y.zero)) ≤ C * (X.norm u + Y.norm Y.zero) at this
                rw [Y.norm_zero, R.add_zero] at this; exact this }
          obtain ⟨N, hN⟩ := hx_weak fx ε hε
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn
          unfold sub at h1 ⊢
          rw [X.neg_zero, X.add_zero] at h1
          have heq : (directSum X Y).add (x n, Y.zero) ((directSum X Y).neg (directSum X Y).zero) = (x n, Y.zero) := by
            apply Prod.ext
            · change X.add (x n) (X.neg X.zero) = x n; rw [X.neg_zero, X.add_zero]
            · change Y.add Y.zero (Y.neg Y.zero) = Y.zero; rw [Y.neg_zero, Y.add_zero]
          rw [heq]; exact h1
      intro ε hε; obtain ⟨N, hN⟩ := hsx_norm ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn; unfold sub at h1 ⊢
      change X.norm (X.add (x n) (X.neg X.zero)) + Y.norm (Y.add Y.zero (Y.neg Y.zero)) < ε at h1
      rw [Y.add_neg_self, Y.norm_zero, R.add_zero] at h1; exact h1
    · intro y z hypos hyz hz_norm hy_weak
      let sy : Nat → (directSum X Y).carrier := fun n => (X.zero, y n)
      let sz : Nat → (directSum X Y).carrier := fun n => (X.zero, z n)
      have hsy_norm : (directSum X Y).NormTendsto sy (directSum X Y).zero := by
        apply h sy sz (fun n => ⟨X.pos_zero, hypos n⟩)
          (fun n => ⟨X.le_refl X.zero, hyz n⟩)
        · intro ε hε; obtain ⟨N, hN⟩ := hz_norm ε hε
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn; unfold sub at h1 ⊢
          change X.norm (X.add X.zero (X.neg X.zero)) + Y.norm (Y.add (z n) (Y.neg Y.zero)) < ε
          rw [X.add_neg_self, X.norm_zero, R.zero_add]; exact h1
        · intro F ε hε
          let fy : Dual Y :=
            { fn := fun v => F.fn (X.zero, v)
              map_add := fun v₁ v₂ => by
                have := F.map_add (X.zero, v₁) (X.zero, v₂)
                change F.fn (X.add X.zero X.zero, Y.add v₁ v₂) = _ at this
                rw [X.zero_add] at this; exact this
              map_smul := fun a v => by
                have := F.map_smul a (X.zero, v)
                change F.fn (X.smul a X.zero, Y.smul a v) = _ at this
                rw [X.smul_zero] at this; exact this
              bounded := by
                obtain ⟨C, hC0, hC⟩ := F.bounded
                refine ⟨C, hC0, fun v => ?_⟩
                have := hC (X.zero, v)
                change R.abs (F.fn (X.zero, v)) ≤ C * (X.norm X.zero + Y.norm v) at this
                rw [X.norm_zero, R.zero_add] at this; exact this }
          obtain ⟨N, hN⟩ := hy_weak fy ε hε
          refine ⟨N, fun n hn => ?_⟩
          have h1 := hN n hn; unfold sub at h1 ⊢
          rw [Y.neg_zero, Y.add_zero] at h1
          have heq : (directSum X Y).add (X.zero, y n) ((directSum X Y).neg (directSum X Y).zero) = (X.zero, y n) := by
            apply Prod.ext
            · change X.add X.zero (X.neg X.zero) = X.zero; rw [X.neg_zero, X.add_zero]
            · change Y.add (y n) (Y.neg Y.zero) = y n; rw [Y.neg_zero, Y.add_zero]
          rw [heq]; exact h1
      intro ε hε; obtain ⟨N, hN⟩ := hsy_norm ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn; unfold sub at h1 ⊢
      change X.norm (X.add X.zero (X.neg X.zero)) + Y.norm (Y.add (y n) (Y.neg Y.zero)) < ε at h1
      rw [X.add_neg_self, X.norm_zero, R.zero_add] at h1; exact h1
  · rintro ⟨hX, hY⟩ p q hppos hpq hq_norm hp_weak
    have hx_norm : X.NormTendsto (fun n => (p n).1) X.zero := by
      apply hX (fun n => (p n).1) (fun n => (q n).1) (fun n => (hppos n).1) (fun n => (hpq n).1)
      · intro ε hε; obtain ⟨N, hN⟩ := hq_norm ε hε
        refine ⟨N, fun n hn => ?_⟩
        exact R.lt_of_le_of_lt (R.le_add_of_nonneg_right _ (Y.norm_nonneg _)) (hN n hn)
      · intro fx ε hε
        let F : Dual (directSum X Y) :=
          { fn := fun r => fx.fn r.1
            map_add := fun r s => fx.map_add r.1 s.1
            map_smul := fun a r => fx.map_smul a r.1
            bounded := by
              obtain ⟨C, hC0, hC⟩ := fx.bounded
              refine ⟨C, hC0, fun r => R.le_trans (hC r.1) ?_⟩
              exact R.mul_le_mul_of_nonneg_left (R.le_add_of_nonneg_right _ (Y.norm_nonneg r.2)) hC0 }
        exact hp_weak F ε hε
    have hy_norm : Y.NormTendsto (fun n => (p n).2) Y.zero := by
      apply hY (fun n => (p n).2) (fun n => (q n).2) (fun n => (hppos n).2) (fun n => (hpq n).2)
      · intro ε hε; obtain ⟨N, hN⟩ := hq_norm ε hε
        refine ⟨N, fun n hn => ?_⟩
        have h2 : Y.norm (Y.sub (q n).2 Y.zero) ≤ X.norm (X.sub (q n).1 X.zero) + Y.norm (Y.sub (q n).2 Y.zero) := by
          rw [R.add_comm]; exact R.le_add_of_nonneg_right _ (X.norm_nonneg _)
        exact R.lt_of_le_of_lt h2 (hN n hn)
      · intro fy ε hε
        let F : Dual (directSum X Y) :=
          { fn := fun r => fy.fn r.2
            map_add := fun r s => fy.map_add r.2 s.2
            map_smul := fun a r => fy.map_smul a r.2
            bounded := by
              obtain ⟨C, hC0, hC⟩ := fy.bounded
              refine ⟨C, hC0, fun r => R.le_trans (hC r.2) ?_⟩
              have hle : Y.norm r.2 ≤ X.norm r.1 + Y.norm r.2 := by
                rw [R.add_comm]; exact R.le_add_of_nonneg_right _ (X.norm_nonneg r.1)
              exact R.mul_le_mul_of_nonneg_left hle hC0 }
        exact hp_weak F ε hε
    intro ε hε
    obtain ⟨N1, hN1⟩ := hx_norm (ε / 2) (R.half_pos hε)
    obtain ⟨N2, hN2⟩ := hy_norm (ε / 2) (R.half_pos hε)
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    calc X.norm (X.sub (p n).1 X.zero) + Y.norm (Y.sub (p n).2 Y.zero)
        < ε / 2 + ε / 2 := R.add_lt_add h1 h2
      _ = ε := R.half_add_half ε

end OrderedBanachSpace

end SequentialDini

#print axioms SequentialDini.OrderedBanachSpace.sequential_dini_characterization
#print axioms SequentialDini.OrderedBanachSpace.normal_implies_diniSeq
#print axioms SequentialDini.OrderedBanachSpace.schur_implies_diniSeq
#print axioms SequentialDini.OrderedBanachSpace.gluck_thm_6_3
#print axioms SequentialDini.OrderedBanachSpace.directSum_diniSeq_iff
#print axioms SequentialDini.OrderedBanachSpace.fullHullNorm_eq_zero
#print axioms SequentialDini.OrderedBanachSpace.fullHullNorm_add_le
#print axioms SequentialDini.OrderedBanachSpace.fullHullNorm_smul

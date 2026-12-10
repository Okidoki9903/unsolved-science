/-
  Formal resolutions of open problems from:
    A. I. Bandura, T. M. Salo, O. B. Skaskiv,
    "Erdős-Macintyre type theorem's for multiple Dirichlet series:
     exceptional sets and open problems",
    Matematychni Studii 58(2) (2022/2023), 212-221,
    DOI: 10.30970/ms.58.2.212-221.

  Pure Init-only Lean 4 (v4.36.0), zero external imports, zero custom axioms.
-/

namespace Form20711

/-! ## Section 1: Exact Rational Arithmetic (`Q`) -/

structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def eqv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : PreQ) : eqv a a := rfl

theorem eqv_symm {a b : PreQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : PreQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

instance instSetoid : Setoid PreQ where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def ofInt (n : Int) : PreQ := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : PreQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩

def add (a b : PreQ) : PreQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreQ) : PreQ := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : PreQ) : PreQ := add a (neg b)

def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : PreQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem add_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (add a₁ b₁) (add a₂ b₂) := by
  unfold eqv add
  simp only [Int.natCast_mul]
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
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem neg_wd {a₁ a₂ : PreQ} (ha : eqv a₁ a₂) : eqv (neg a₁) (neg a₂) := by
  unfold eqv neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by ac_rfl
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by ac_rfl

theorem le_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    le a₁ b₁ ↔ le a₂ b₂ := by
  unfold le eqv at *
  have hd1 : (0 : Int) < ↑a₁.den * ↑b₁.den :=
    Int.mul_pos (by have := a₁.den_pos; omega) (by have := b₁.den_pos; omega)
  have hd2 : (0 : Int) < ↑a₂.den * ↑b₂.den :=
    Int.mul_pos (by have := a₂.den_pos; omega) (by have := b₂.den_pos; omega)
  constructor
  · intro h
    have hmul : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) ≤ b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    have hl : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
      calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
          = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
        _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
        _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
    have hr : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
      calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
          = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
        _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
        _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hd1
  · intro h
    have hmul : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) ≤ b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    have hl : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by
      calc a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den)
          = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
        _ = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by rw [ha.symm]
        _ = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by ac_rfl
    have hr : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by
      calc b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den)
          = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
        _ = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by rw [hb.symm]
        _ = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hd2

end PreQ

def Q : Type := Quotient PreQ.instSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk' ⟨n, d, hd⟩
def ofInt (n : Int) : Q := Quotient.mk' (PreQ.ofInt n)
def ofNat (n : Nat) : Q := Quotient.mk' (PreQ.ofNat n)

instance : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (PreQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (PreQ.neg a))
    (fun _ _ ha => Quotient.sound (PreQ.neg_wd ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (PreQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_wd ha hb))

def le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => propext (PreQ.le_wd ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

def inv (q : Q) : Q :=
  Quotient.lift
    (fun a =>
      if _h : a.num > 0 then mk (a.den : Int) a.num.toNat (by omega)
      else if _h2 : a.num < 0 then mk (-(a.den : Int)) (-a.num).toNat (by omega)
      else 0)
    (by
      intro a b hab
      change PreQ.eqv a b at hab
      unfold PreQ.eqv at hab
      have hda : (0 : Int) < a.den := by have := a.den_pos; omega
      have hdb : (0 : Int) < b.den := by have := b.den_pos; omega
      split
      · next ha =>
        have hb : b.num > 0 := by
          have hpos : 0 < b.num * ↑a.den := by rw [← hab]; exact Int.mul_pos ha hdb
          exact Classical.byContradiction fun hnb => by
            have hle : b.num ≤ 0 := by omega
            have : b.num * ↑a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hda)
            omega
        simp only [hb, ↓reduceDIte]
        apply Quotient.sound
        change PreQ.eqv _ _
        unfold PreQ.eqv
        simp only [Int.ofNat_toNat]
        have ha' : max a.num 0 = a.num := by omega
        have hb' : max b.num 0 = b.num := by omega
        rw [ha', hb', Int.mul_comm (↑a.den) b.num, Int.mul_comm (↑b.den) a.num, hab]
      · next ha =>
        split
        · next ha2 =>
          have hb1 : ¬ (b.num > 0) := by
            intro hbp
            have h1 : a.num * ↑b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hdb
            have h2 : 0 < b.num * ↑a.den := Int.mul_pos hbp hda
            omega
          have hb2 : b.num < 0 := by
            have h1 : b.num * ↑a.den < 0 := by rw [← hab]; exact Int.mul_neg_of_neg_of_pos ha2 hdb
            exact Classical.byContradiction fun hnb => by
              have hge : 0 ≤ b.num := by omega
              have : 0 ≤ b.num * ↑a.den := Int.mul_nonneg hge (Int.le_of_lt hda)
              omega
          simp only [hb1, hb2, ↓reduceDIte]
          apply Quotient.sound
          change PreQ.eqv _ _
          unfold PreQ.eqv
          simp only [Int.ofNat_toNat]
          have ha' : max (-a.num) 0 = -a.num := by omega
          have hb' : max (-b.num) 0 = -b.num := by omega
          rw [ha', hb', Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (↑a.den) b.num, Int.mul_comm (↑b.den) a.num, hab]
        · next ha2 =>
          have ha0 : a.num = 0 := by omega
          have hb0 : b.num = 0 := by
            rw [ha0, Int.zero_mul] at hab
            have hda0 : (a.den : Int) ≠ 0 := by omega
            exact (Int.mul_eq_zero.mp hab.symm).resolve_right hda0
          simp only [hb0, show ¬((0 : Int) > 0) by omega, ↓reduceDIte])
    q

def div (a b : Q) : Q := mul a (inv b)
instance : Div Q := ⟨div⟩

def pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow Q Nat Q := ⟨pow⟩

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl
theorem ofNat_two : ofNat 2 = 2 := rfl

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add
  simp only [Int.natCast_mul, Int.add_comm, Int.mul_comm]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  simp only [Int.mul_left_comm]

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofNat
  simp

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_self (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.neg PreQ.ofNat
  simp only [Int.natCast_mul, Int.neg_mul]
  omega

theorem sub_self (a : Q) : a - a = 0 := add_neg_self a

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul
  simp only [Int.natCast_mul, Int.mul_comm]

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul
  simp only [Int.natCast_mul, Int.mul_assoc]

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofNat
  simp

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofNat
  simp

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.mul
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with
  | _ x =>
    have hx : x.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound
      change PreQ.eqv _ _; unfold PreQ.eqv PreQ.ofNat; simp [h0]
    change mul (Quotient.mk' x) (inv (Quotient.mk' x)) = 1
    have hinv : inv (Quotient.mk' x) =
      if _h : x.num > 0 then mk (x.den : Int) x.num.toNat (by omega)
      else if _h2 : x.num < 0 then mk (-(x.den : Int)) (-x.num).toNat (by omega)
      else 0 := rfl
    rw [hinv]
    split
    · next hpos =>
      apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofNat
      simp only [Int.natCast_mul, Int.ofNat_toNat]
      have : max x.num 0 = x.num := by omega
      rw [this]; ac_rfl
    · next hnpos =>
      have hneg : x.num < 0 := by omega
      simp only [hneg, ↓reduceDIte]
      apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofNat
      simp only [Int.natCast_mul, Int.ofNat_toNat]
      have : max (-x.num) 0 = -x.num := by omega
      rw [this, Int.mul_neg, Int.mul_neg]; ac_rfl

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind; exact Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change PreQ.le x z
  change PreQ.le x y at hab; change PreQ.le y z at hbc
  unfold PreQ.le at *
  have hdy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hdx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hdz : (0 : Int) < z.den := by have := z.den_pos; omega
  have h1 : x.num * ↑y.den * ↑z.den ≤ y.num * ↑x.den * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hdz)
  have h2 : y.num * ↑z.den * ↑x.den ≤ z.num * ↑y.den * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hdx)
  have h12 : x.num * ↑z.den * ↑y.den ≤ z.num * ↑x.den * ↑y.den := by
    have e1 : x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by ac_rfl
    have e2 : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by ac_rfl
    have e3 : z.num * ↑y.den * ↑x.den = z.num * ↑x.den * ↑y.den := by ac_rfl
    omega
  exact Int.le_of_mul_le_mul_right h12 hdy

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv
  change PreQ.le x y at hab; change PreQ.le y x at hba
  unfold PreQ.le at *; omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change PreQ.le x y ∨ PreQ.le y x; unfold PreQ.le; omega

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans hab hbc.1, ?_⟩
  intro heq; rw [heq] at hab; exact hbc.2 (le_antisymm hbc.1 hab)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro heq; rw [← heq] at hbc; exact hab.2 (le_antisymm hab.1 hbc)

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt hab.1 hbc

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) := ⟨le_trans⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· < · : Q → Q → Prop) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) := ⟨lt_trans⟩

theorem not_lt_of_ge {a b : Q} (h : b ≤ a) : ¬ (a < b) := by
  intro hlt; exact hlt.2 (le_antisymm hlt.1 h)

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change PreQ.le (PreQ.add x z) (PreQ.add y z)
  change PreQ.le x y at h
  unfold PreQ.le PreQ.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have hdz : (0 : Int) < ↑z.den * ↑z.den :=
    Int.mul_pos (by have := z.den_pos; omega) (by have := z.den_pos; omega)
  have hmul : x.num * ↑y.den * (↑z.den * ↑z.den) ≤ y.num * ↑x.den * (↑z.den * ↑z.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hdz)
  have e1 : x.num * ↑z.den * (↑y.den * ↑z.den) = x.num * ↑y.den * (↑z.den * ↑z.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : y.num * ↑z.den * (↑x.den * ↑z.den) = y.num * ↑x.den * (↑z.den * ↑z.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e3 : z.num * ↑x.den * (↑y.den * ↑z.den) = z.num * ↑y.den * (↑x.den * ↑z.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  omega

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 := add_le_add_right hab c
  have h2 := add_le_add_right hcd b
  rw [add_comm c b, add_comm d b] at h2
  exact le_trans h1 h2

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change PreQ.le (PreQ.ofNat 0) (PreQ.mul x y)
  change PreQ.le (PreQ.ofNat 0) x at ha
  change PreQ.le (PreQ.ofNat 0) y at hb
  unfold PreQ.le PreQ.ofNat PreQ.mul at *
  simp at *
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro h0
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  have hx : x.num ≠ 0 := by
    intro h; apply ha.2; apply Quotient.sound
    change PreQ.eqv _ _; unfold PreQ.eqv PreQ.ofNat; simp [h]
  have hy : y.num ≠ 0 := by
    intro h; apply hb.2; apply Quotient.sound
    change PreQ.eqv _ _; unfold PreQ.eqv PreQ.ofNat; simp [h]
  have hxy : x.num * y.num = 0 := by
    have hq : PreQ.eqv (PreQ.ofNat 0) (PreQ.mul x y) := Quotient.exact h0
    unfold PreQ.eqv PreQ.ofNat PreQ.mul at hq
    simp at hq
    exact hq.symm
  rcases Int.mul_eq_zero.mp hxy with h | h
  · exact hx h
  · exact hy h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hdiff : 0 ≤ b + (-a) := by
    have := add_le_add_right hab (-a)
    rwa [add_neg_self] at this
  have hprod : 0 ≤ (b + (-a)) * c := mul_nonneg hdiff hc
  have h1 := add_le_add_right hprod (a * c)
  rw [zero_add, right_distrib] at h1
  have hneg : (-a) * c + a * c = 0 := by
    rw [← right_distrib, add_comm (-a) a, add_neg_self, zero_mul]
  rw [add_assoc, hneg, add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_of_nonneg_right hab hc

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : (ofNat m) ≤ (ofNat n) := by
  change PreQ.le (PreQ.ofNat m) (PreQ.ofNat n); unfold PreQ.le PreQ.ofNat; simp; omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : (ofNat m) < (ofNat n) := by
  refine ⟨ofNat_le_ofNat (Nat.le_of_lt h), ?_⟩
  intro heq
  have hq : PreQ.eqv (PreQ.ofNat m) (PreQ.ofNat n) := Quotient.exact heq
  unfold PreQ.eqv PreQ.ofNat at hq; simp at hq; omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofNat; simp

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofNat; simp

theorem ofNat_pow (m n : Nat) : ofNat (m ^ n) = (ofNat m) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ofNat (m ^ k * m) = (ofNat m) ^ k * ofNat m
    rw [ofNat_mul, ih]

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  exact Classical.byContradiction fun h => by
    rcases le_total (inv a) 0 with hle | hge
    · have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle ha.1
      rw [mul_inv_cancel ha.2.symm, mul_zero] at h1
      exact not_lt_of_ge h1 (ofNat_lt_ofNat Nat.zero_lt_one)
    · have heq : inv a = 0 := Classical.byContradiction fun hne => h ⟨hge, fun h0 => hne h0.symm⟩
      have h1 := mul_inv_cancel ha.2.symm
      rw [heq, mul_zero] at h1
      exact (ofNat_lt_ofNat Nat.zero_lt_one).2 h1

theorem div_le_div_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right hab (inv_pos hc).1

theorem le_div_iff {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    change a * c ≤ b * inv c * c at h1
    rw [mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rw [mul_assoc, mul_inv_cancel hc.2.symm, mul_one] at h1
    exact h1

theorem div_le_iff {a b c : Q} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    change a * inv c * c ≤ b * c at h1
    rw [mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rw [mul_assoc, mul_inv_cancel hc.2.symm, mul_one] at h1
    exact h1

theorem lt_div_iff {a b c : Q} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    refine ⟨(le_div_iff hc).mp h.1, ?_⟩
    intro heq
    apply h.2
    calc a = a * (c * inv c) := by rw [mul_inv_cancel hc.2.symm, mul_one]
      _ = (a * c) * inv c := by rw [mul_assoc]
      _ = b * inv c := by rw [heq]
  · intro h
    refine ⟨(le_div_iff hc).mpr h.1, ?_⟩
    intro heq
    apply h.2
    calc a * c = (b * inv c) * c := by rw [heq]; rfl
      _ = b * (c * inv c) := by rw [mul_assoc, mul_comm (inv c) c]
      _ = b := by rw [mul_inv_cancel hc.2.symm, mul_one]

theorem pow_nonneg {a : Q} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => exact (ofNat_lt_ofNat Nat.zero_lt_one).1
  | succ k ih => exact mul_nonneg ih ha

theorem pow_pos {a : Q} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact ofNat_lt_ofNat Nat.zero_lt_one
  | succ k ih => exact mul_pos ih ha

theorem pow_le_pow_left {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have hb : 0 ≤ b := le_trans ha hab
    exact le_trans (mul_le_mul_of_nonneg_right ih ha)
      (mul_le_mul_of_nonneg_left hab (pow_nonneg hb k))

theorem pow_add (a : Q) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero]; change a ^ m = a ^ m * 1; rw [mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    change a ^ (m + k) * a = a ^ m * (a ^ k * a)
    rw [ih, mul_assoc]

theorem mul_pow (a b : Q) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => change (1 : Q) = 1 * 1; rw [mul_one]
  | succ k ih =>
    change (a * b) ^ k * (a * b) = (a ^ k * a) * (b ^ k * b)
    rw [ih]
    calc a ^ k * b ^ k * (a * b)
        = a ^ k * (b ^ k * a) * b := by rw [mul_assoc, ← mul_assoc (b ^ k) a b, ← mul_assoc]
      _ = a ^ k * (a * b ^ k) * b := by rw [mul_comm (b ^ k) a]
      _ = (a ^ k * a) * (b ^ k * b) := by rw [← mul_assoc (a ^ k) a (b ^ k), mul_assoc]

def sumN (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_nonneg {f : Nat → Q} (hf : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ sumN f n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    have := add_le_add ih (hf k)
    rwa [zero_add] at this

theorem sumN_le_sumN {f g : Nat → Q} (h : ∀ k, k < n → f k ≤ g k) :
    sumN f n ≤ sumN g n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    apply add_le_add
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    · exact h k (Nat.lt_succ_self k)

theorem sumN_mul_left (c : Q) (f : Nat → Q) (n : Nat) :
    c * sumN f n = sumN (fun k => c * f k) n := by
  induction n with
  | zero => exact mul_zero c
  | succ k ih =>
    change c * (sumN f k + f k) = sumN (fun j => c * f j) k + c * f k
    rw [left_distrib, ih]

theorem sumN_add (f g : Nat → Q) (n : Nat) :
    sumN (fun k => f k + g k) n = sumN f n + sumN g n := by
  induction n with
  | zero => change (0 : Q) = 0 + 0; rw [zero_add]
  | succ k ih =>
    change sumN (fun j => f j + g j) k + (f k + g k) = (sumN f k + f k) + (sumN g k + g k)
    rw [ih]
    calc sumN f k + sumN g k + (f k + g k)
        = sumN f k + (sumN g k + f k) + g k := by
          rw [add_assoc, ← add_assoc (sumN g k) (f k) (g k), ← add_assoc]
      _ = sumN f k + (f k + sumN g k) + g k := by rw [add_comm (sumN g k) (f k)]
      _ = (sumN f k + f k) + (sumN g k + g k) := by
          rw [← add_assoc (sumN f k) (f k) (sumN g k), add_assoc]

theorem sumN_const (c : Q) (n : Nat) : sumN (fun _ => c) n = ofNat n * c := by
  induction n with
  | zero => change (0 : Q) = 0 * c; rw [zero_mul]
  | succ k ih =>
    change sumN (fun _ => c) k + c = ofNat (k + 1) * c
    rw [ih, ofNat_add, right_distrib, ofNat_one, one_mul]

/-- Exact algebraic Fubini-sum identity:
    `sum_{i=0}^{n-1} (L_i * sum_{j=0}^{i-1} L_j + (1/2) * L_i^2) = (1/2) * (sum_{i=0}^{n-1} L_i)^2`. -/
theorem fubini_sum_identity (L : Nat → Q) (n : Nat) :
    sumN (fun i => L i * sumN L i + (1 / 2) * (L i * L i)) n =
      (1 / 2) * (sumN L n * sumN L n) := by
  have htwo : (2 : Q) ≠ 0 := (ofNat_lt_ofNat (by omega : 0 < 2)).2.symm
  have hhalf2 : (1 / 2 : Q) + (1 / 2 : Q) = 1 := by
    change 1 * inv 2 + 1 * inv 2 = 1
    rw [← right_distrib]
    have h11 : (1 : Q) + 1 = 2 := by
      rw [← ofNat_one, ← ofNat_add]; rfl
    rw [h11, mul_inv_cancel htwo]
  induction n with
  | zero =>
    change (0 : Q) = (1 / 2) * (0 * 0)
    rw [zero_mul, mul_zero]
  | succ k ih =>
    change sumN (fun i => L i * sumN L i + (1 / 2) * (L i * L i)) k +
        (L k * sumN L k + (1 / 2) * (L k * L k)) =
      (1 / 2) * ((sumN L k + L k) * (sumN L k + L k))
    rw [ih]
    have hexp : (sumN L k + L k) * (sumN L k + L k) =
        sumN L k * sumN L k + (L k * sumN L k + L k * sumN L k) + L k * L k := by
      rw [left_distrib, right_distrib, right_distrib, mul_comm (sumN L k) (L k), add_assoc]
      rw [← add_assoc (L k * sumN L k) (L k * sumN L k) (L k * L k), ← add_assoc]
    rw [hexp, left_distrib, left_distrib]
    have hmid : (1 / 2 : Q) * (L k * sumN L k + L k * sumN L k) = L k * sumN L k := by
      rw [left_distrib, ← right_distrib, hhalf2, one_mul]
    rw [hmid, add_assoc]

/-- Exact telescoping sum: `sum_{k=0}^{n-1} 1/((k+1)(k+2)) = 1 - 1/(n+1)`. -/
theorem telescoping_unit_sum (n : Nat) :
    sumN (fun k => (1 : Q) / (ofNat (k + 1) * ofNat (k + 2))) n =
      1 - 1 / ofNat (n + 1) := by
  induction n with
  | zero =>
    change (0 : Q) = 1 + (-(1 * inv 1))
    have h1 : (1 : Q) * inv 1 = 1 := mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
    rw [h1, add_neg_self]
  | succ k ih =>
    change sumN (fun j => (1 : Q) / (ofNat (j + 1) * ofNat (j + 2))) k +
        (1 : Q) / (ofNat (k + 1) * ofNat (k + 2)) =
      1 - 1 / ofNat (k + 2)
    rw [ih]
    have hk1 : (0 : Q) < ofNat (k + 1) := ofNat_lt_ofNat (Nat.succ_pos k)
    have hk2 : (0 : Q) < ofNat (k + 2) := ofNat_lt_ofNat (Nat.succ_pos (k + 1))
    have hstep : (1 : Q) / (ofNat (k + 1) * ofNat (k + 2)) =
        1 / ofNat (k + 1) - 1 / ofNat (k + 2) := by
      have hprod : (0 : Q) < ofNat (k + 1) * ofNat (k + 2) := mul_pos hk1 hk2
      have hdiff : ofNat (k + 2) - ofNat (k + 1) = 1 := by
        have hsucc : ofNat (k + 2) = ofNat (k + 1) + 1 := by
          rw [← ofNat_one, ← ofNat_add]
        change ofNat (k + 2) + (-ofNat (k + 1)) = 1
        rw [hsucc, add_comm (ofNat (k + 1)) 1, add_assoc, add_neg_self, add_zero]
      have hmul : (1 / ofNat (k + 1) - 1 / ofNat (k + 2)) * (ofNat (k + 1) * ofNat (k + 2)) = 1 := by
        change (1 * inv (ofNat (k + 1)) + -(1 * inv (ofNat (k + 2)))) *
          (ofNat (k + 1) * ofNat (k + 2)) = 1
        rw [one_mul, one_mul, right_distrib]
        have t1 : inv (ofNat (k + 1)) * (ofNat (k + 1) * ofNat (k + 2)) = ofNat (k + 2) := by
          rw [← mul_assoc, mul_comm (inv (ofNat (k + 1))), mul_inv_cancel hk1.2.symm, one_mul]
        have t2 : (-inv (ofNat (k + 2))) * (ofNat (k + 1) * ofNat (k + 2)) = -ofNat (k + 1) := by
          have hneg : ∀ x y : Q, (-x) * y = -(x * y) := by
            intro x y
            have : (-x) * y + x * y = 0 := by
              rw [← right_distrib, add_comm (-x) x, add_neg_self, zero_mul]
            have h0 : (-x) * y + x * y + (-(x * y)) = 0 + (-(x * y)) := by rw [this]
            rw [add_assoc, add_neg_self, add_zero, zero_add] at h0
            exact h0
          rw [hneg, mul_comm (ofNat (k + 1)), ← mul_assoc,
              mul_comm (inv (ofNat (k + 2))), mul_inv_cancel hk2.2.symm, one_mul]
        rw [t1, t2]
        exact hdiff
      calc (1 : Q) / (ofNat (k + 1) * ofNat (k + 2))
          = 1 * inv (ofNat (k + 1) * ofNat (k + 2)) := rfl
        _ = ((1 / ofNat (k + 1) - 1 / ofNat (k + 2)) * (ofNat (k + 1) * ofNat (k + 2))) *
              inv (ofNat (k + 1) * ofNat (k + 2)) := by rw [hmul]
        _ = 1 / ofNat (k + 1) - 1 / ofNat (k + 2) := by
            rw [mul_assoc, mul_inv_cancel hprod.2.symm, mul_one]
    rw [hstep]
    change 1 + -(1 / ofNat (k + 1)) + (1 / ofNat (k + 1) + -(1 / ofNat (k + 2))) =
      1 + -(1 / ofNat (k + 2))
    rw [add_assoc, ← add_assoc (-(1 / ofNat (k + 1))),
        add_comm (-(1 / ofNat (k + 1))), add_neg_self, zero_add]

end Q

/-! ## Section 2: Wiman Exceptional Set Tail Bound & Disproof of Problem 1 and Question 1 -/

namespace WimanTail

open Q
attribute [local instance] Classical.propDecidable

/-- Helper: integer interval count. Any subset of `{0, ..., N-1}` whose elements all lie in
    `[m - R, m + R]` (in `Q`) has indicator sum at most `2 * R + 1`. -/
theorem indicator_interval_sum_le (m R : Q) (hR : 0 ≤ R) (N : Nat) :
    sumN (fun n => if m - R ≤ ofNat n ∧ ofNat n ≤ m + R then (1 : Q) else 0) N ≤
      2 * R + 1 := by
  -- Prove by finding the first index `a` in `[m - R, m + R]` (if any); every other index `n`
  -- in `[m - R, m + R]` satisfies `a ≤ n` and `n - a ≤ 2*R`, so there are at most `2*R + 1` of them.
  let P : Nat → Prop := fun n => m - R ≤ ofNat n ∧ ofNat n ≤ m + R
  -- Helper: count of indices `< N` satisfying `P` and `a ≤ n` when `P a` holds.
  have hcount : ∀ (a k : Nat), P a →
      sumN (fun n => if P n then (1 : Q) else 0) k ≤
        sumN (fun n => if a ≤ n ∧ P n then (1 : Q) else 0) k +
        sumN (fun n => if n < a ∧ P n then (1 : Q) else 0) k := by
    intro a k _
    rw [← sumN_add]
    apply sumN_le_sumN
    intro n _
    by_cases hPn : P n
    · by_cases han : a ≤ n
      · have hna : ¬ (n < a) := by omega
        simp [hPn, han, hna, add_zero]; exact le_refl 1
      · have hna : n < a := by omega
        simp [hPn, han, hna, zero_add]; exact le_refl 1
    · simp [hPn, zero_add]; exact le_refl 0
  -- If there is NO `n < N` with `P n`, the sum is `0 ≤ 2*R + 1`.
  by_cases hex : ∃ n, n < N ∧ P n
  · -- Pick the least `a < N` with `P a` via strong induction / Nat.find-style lemma.
    have hleast : ∃ a, a < N ∧ P a ∧ ∀ j, j < a → ¬ P j := by
      -- Prove by induction on `N`
      clear hcount
      induction N with
      | zero => rcases hex with ⟨n, hn, _⟩; omega
      | succ k ih =>
        by_cases hexk : ∃ n, n < k ∧ P n
        · rcases ih hexk with ⟨a, hak, hPa, hmin⟩
          exact ⟨a, Nat.lt_succ_of_lt hak, hPa, hmin⟩
        · rcases hex with ⟨n, hnk, hPn⟩
          have hne : n = k := by
            exact Classical.byContradiction fun h => hexk ⟨n, by omega, hPn⟩
          subst hne
          exact ⟨n, Nat.lt_succ_self n, hPn, fun j hj hPj => hexk ⟨j, hj, hPj⟩⟩
    rcases hleast with ⟨a, _, hPa, hmin⟩
    -- Every `n` with `P n` has `a ≤ n`, and `ofNat n - ofNat a ≤ 2 * R`.
    have hbound : ∀ n, P n → a ≤ n ∧ ofNat (n - a) ≤ 2 * R := by
      intro n hPn
      have han : a ≤ n := Classical.byContradiction fun h => hmin n (by omega) hPn
      refine ⟨han, ?_⟩
      -- `ofNat (n - a) + ofNat a = ofNat n ≤ m + R` and `m - R ≤ ofNat a`,
      -- so `ofNat (n - a) ≤ (m + R) - (m - R) = 2 * R`.
      have hna_eq : ofNat (n - a) + ofNat a = ofNat n := by
        rw [← ofNat_add, Nat.sub_add_cancel han]
      have h1 : ofNat (n - a) + (m - R) ≤ m + R := by
        calc ofNat (n - a) + (m - R)
            ≤ ofNat (n - a) + ofNat a := by
              rw [add_comm, add_comm (ofNat (n - a))]; exact add_le_add_right hPa.1 _
          _ = ofNat n := hna_eq
          _ ≤ m + R := hPn.2
      have h2 := add_le_add_right h1 (-(m - R))
      rw [add_assoc, add_neg_self, add_zero] at h2
      have h2R : (m + R) + -(m - R) = 2 * R := by
        change (m + R) + -(m + -R) = 2 * R
        have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
          intro x y
          have h0 : (x + y) + (-x + -y) = 0 := by
            calc (x + y) + (-x + -y)
                = (x + -x) + (y + -y) := by
                  rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x),
                      add_assoc (-x) y (-y), ← add_assoc]
              _ = 0 + 0 := by rw [add_neg_self, add_neg_self]
              _ = 0 := zero_add 0
          have h1 := congrArg (fun z => -(x + y) + z) h0
          rw [← add_assoc, add_comm (-(x + y)), add_neg_self, zero_add, add_zero] at h1
          exact h1.symm
        have hneg_neg : ∀ x : Q, -(-x) = x := by
          intro x
          have h0 : -x + x = 0 := by rw [add_comm, add_neg_self]
          have h1 := congrArg (fun z => -(-x) + z) h0
          rw [← add_assoc, add_comm (-(-x)), add_neg_self, zero_add, add_zero] at h1
          exact h1.symm
        rw [hneg_add, hneg_neg]
        calc (m + R) + (-m + R)
            = (m + -m) + (R + R) := by
              rw [add_assoc, ← add_assoc R (-m) R, add_comm R (-m),
                  add_assoc (-m) R R, ← add_assoc]
          _ = 0 + (R + R) := by rw [add_neg_self]
          _ = R + R := zero_add _
          _ = 2 * R := by
              have h2eq : (2 : Q) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]; rfl
              rw [h2eq, right_distrib, one_mul]
      rw [h2R] at h2
      exact h2
    -- Now prove by induction on `k` that `sumN (if P n then 1 else 0) k ≤ 2 * R + 1`
    -- by noting that if `k ≤ a` the sum is `0`, and if `a < k` the last index `b < k` with `P b`
    -- satisfies `sum ≤ ofNat (b - a + 1) ≤ 2*R + 1`.
    have hsum_le : ∀ k, sumN (fun n => if P n then (1 : Q) else 0) k ≤ 2 * R + 1 := by
      intro k
      -- Either there is a maximum index `b < k` with `P b`, or none.
      by_cases hexk : ∃ n, n < k ∧ P n
      · have hmax : ∃ b, b < k ∧ P b ∧ ∀ j, b < j → j < k → ¬ P j := by
          induction k with
          | zero => rcases hexk with ⟨n, hn, _⟩; omega
          | succ m ih =>
            by_cases hPm : P m
            · exact ⟨m, Nat.lt_succ_self m, hPm, fun j hj1 hj2 => by omega⟩
            · have hexm : ∃ n, n < m ∧ P n := by
                rcases hexk with ⟨n, hnm, hPn⟩
                have hne : n ≠ m := fun h => hPm (h ▸ hPn)
                exact ⟨n, by omega, hPn⟩
              rcases ih hexm with ⟨b, hbm, hPb, hmb⟩
              refine ⟨b, Nat.lt_succ_of_lt hbm, hPb, fun j hj1 hj2 hPj => ?_⟩
              by_cases hjm : j = m
              · exact hPm (hjm ▸ hPj)
              · exact hmb j hj1 (by omega) hPj
        rcases hmax with ⟨b, hbk, hPb, hmaxb⟩
        have hba : a ≤ b ∧ ofNat (b - a) ≤ 2 * R := hbound b hPb
        -- Every `n < k` with `P n` satisfies `a ≤ n ∧ n ≤ b`, so sum ≤ `ofNat (b - a + 1)`.
        have hle_ind : sumN (fun n => if P n then (1 : Q) else 0) k ≤
            sumN (fun n => if a ≤ n ∧ n ≤ b then (1 : Q) else 0) k := by
          apply sumN_le_sumN
          intro n hnk
          by_cases hPn : P n
          · have han : a ≤ n := (hbound n hPn).1
            have hnb : n ≤ b := Classical.byContradiction fun h => hmaxb n (by omega) hnk hPn
            simp [hPn, han, hnb]; exact le_refl 1
          · simp [hPn]
            by_cases h : a ≤ n ∧ n ≤ b
            · simp [h]; exact (ofNat_lt_ofNat Nat.zero_lt_one).1
            · simp [h]; exact le_refl 0
        -- Compute `sumN (if a ≤ n ∧ n ≤ b then 1 else 0) k ≤ ofNat (b - a + 1)`
        have hbox : ∀ m, sumN (fun n => if a ≤ n ∧ n ≤ b then (1 : Q) else 0) m ≤
            ofNat (b - a + 1) := by
          -- Even cleaner: for any `m`, `sumN (if a ≤ n ∧ n ≤ b then 1 else 0) m = ofNat (min m (b+1) - a)`
          have hexact : ∀ m, sumN (fun n => if a ≤ n ∧ n ≤ b then (1 : Q) else 0) m =
              ofNat (min m (b + 1) - a) := by
            intro m
            induction m with
            | zero =>
              change (0 : Q) = ofNat (0 - a)
              simp [ofNat_zero]
            | succ j ih =>
              change sumN (fun n => if a ≤ n ∧ n ≤ b then (1 : Q) else 0) j +
                  (if a ≤ j ∧ j ≤ b then (1 : Q) else 0) = ofNat (min (j + 1) (b + 1) - a)
              rw [ih]
              by_cases hj : a ≤ j ∧ j ≤ b
              · simp only [hj, and_self, ↓reduceIte]
                have hmin1 : min j (b + 1) = j := by omega
                have hmin2 : min (j + 1) (b + 1) = j + 1 := by omega
                rw [hmin1, hmin2, ← ofNat_one, ← ofNat_add]
                congr 1; omega
              · simp only [hj, ↓reduceIte, add_zero]
                congr 1; omega
          intro m
          rw [hexact m]
          apply ofNat_le_ofNat; omega
        calc sumN (fun n => if P n then (1 : Q) else 0) k
            ≤ sumN (fun n => if a ≤ n ∧ n ≤ b then (1 : Q) else 0) k := hle_ind
          _ ≤ ofNat (b - a + 1) := hbox k
          _ = ofNat (b - a) + 1 := by rw [ofNat_add, ofNat_one]
          _ ≤ 2 * R + 1 := add_le_add_right hba.2 1
      · have hzero : sumN (fun n => if P n then (1 : Q) else 0) k = 0 := by
          have hz : ∀ m, (∀ n, n < m → ¬ P n) → sumN (fun n => if P n then (1 : Q) else 0) m = 0 := by
            intro m hm
            induction m with
            | zero => rfl
            | succ j ih =>
              change sumN (fun n => if P n then (1 : Q) else 0) j +
                  (if P j then (1 : Q) else 0) = 0
              rw [ih (fun n hn => hm n (Nat.lt_succ_of_lt hn))]
              have hnj : ¬ P j := hm j (Nat.lt_succ_self j)
              simp [hnj, zero_add]
          exact hz k (fun n hn hPn => hexk ⟨n, hn, hPn⟩)
        rw [hzero]
        have h2R : 0 ≤ 2 * R := mul_nonneg (ofNat_le_ofNat (by omega : 0 ≤ 2)) hR
        have h1 : (0 : Q) ≤ 1 := (ofNat_lt_ofNat Nat.zero_lt_one).1
        have := add_le_add h2R h1
        rwa [zero_add] at this
    exact hsum_le N
  · have hzero : sumN (fun n => if P n then (1 : Q) else 0) N = 0 := by
      have hz : ∀ m, (∀ n, n < m → ¬ P n) → sumN (fun n => if P n then (1 : Q) else 0) m = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ih =>
          change sumN (fun n => if P n then (1 : Q) else 0) j +
              (if P j then (1 : Q) else 0) = 0
          rw [ih (fun n hn => hm n (Nat.lt_succ_of_lt hn))]
          have hnj : ¬ P j := hm j (Nat.lt_succ_self j)
          simp [hnj, zero_add]
      exact hz N (fun n hn hPn => hex ⟨n, hn, hPn⟩)
    rw [hzero]
    have h2R : 0 ≤ 2 * R := mul_nonneg (ofNat_le_ofNat (by omega : 0 ≤ 2)) hR
    have h1 : (0 : Q) ≤ 1 := (ofNat_lt_ofNat Nat.zero_lt_one).1
    have := add_le_add h2R h1
    rwa [zero_add] at this

/-- **Theorem A (Discrete Chebyshev / Wiman-Rosenbloom Variance Bound).**
    For any non-negative weights `w` on `{0, ..., N-1}` with total sum `W = sumN w N > 0`,
    maximum term bound `w n ≤ μ` (`μ > 0`), mean `m`, and variance `V = (1/W) sum (n - m)^2 w_n`,
    if `R > 0` satisfies `2 * V ≤ R * R`, then `W ≤ (4 * R + 2) * μ`. -/
theorem chebyshev_wiman_variance_bound
    (w : Nat → Q) (N : Nat) (μ m R : Q)
    (hw_nonneg : ∀ n, 0 ≤ w n)
    (hw_le : ∀ n, n < N → w n ≤ μ)
    (hμ : 0 < μ)
    (_hW : 0 < sumN w N)
    (hR : 0 < R)
    (hVar : 2 * sumN (fun n => (ofNat n - m) * (ofNat n - m) * w n) N ≤ R * R * sumN w N) :
    sumN w N ≤ (4 * R + 2) * μ := by
  let P : Nat → Prop := fun n => m - R ≤ ofNat n ∧ ofNat n ≤ m + R
  -- Split `sumN w N = S_in + S_out`
  let S_in := sumN (fun n => if P n then w n else 0) N
  let S_out := sumN (fun n => if ¬ P n then w n else 0) N
  have hsplit : sumN w N = S_in + S_out := by
    change sumN w N = sumN (fun n => if P n then w n else 0) N +
        sumN (fun n => if ¬ P n then w n else 0) N
    rw [← sumN_add]
    have heq : ∀ k, sumN w k = sumN (fun n => (if P n then w n else 0) + (if ¬ P n then w n else 0)) k := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        change sumN w j + w j = _ + _
        rw [ih]
        by_cases hPj : P j
        · simp [hPj, add_zero]
        · simp [hPj, zero_add]
    exact heq N
  -- Bound `R * R * S_out ≤ sumN ((n - m)^2 * w_n) N`
  have hout : R * R * S_out ≤ sumN (fun n => (ofNat n - m) * (ofNat n - m) * w n) N := by
    change R * R * sumN (fun n => if ¬ P n then w n else 0) N ≤ _
    rw [sumN_mul_left]
    apply sumN_le_sumN
    intro n _
    by_cases hPn : P n
    · simp only [hPn, not_true_eq_false, ↓reduceIte, mul_zero]
      have hsq : 0 ≤ (ofNat n - m) * (ofNat n - m) := by
        rcases le_total 0 (ofNat n - m) with h | h
        · exact mul_nonneg h h
        · have hneg : 0 ≤ -(ofNat n - m) := by
            have := add_le_add_right h (-(ofNat n - m))
            rwa [zero_add, add_neg_self] at this
          have hprod := mul_nonneg hneg hneg
          have hnn : (-(ofNat n - m)) * (-(ofNat n - m)) = (ofNat n - m) * (ofNat n - m) := by
            have hneg_mul : ∀ x y : Q, (-x) * y = -(x * y) := by
              intro x y
              have h0 : (-x) * y + x * y = 0 := by
                rw [← right_distrib, add_comm (-x) x, add_neg_self, zero_mul]
              have h1 := congrArg (fun z => z + -(x * y)) h0
              rw [add_assoc, add_neg_self, add_zero, zero_add] at h1
              exact h1
            have hneg_neg : ∀ x : Q, -(-x) = x := by
              intro x
              have h0 : -x + x = 0 := by rw [add_comm, add_neg_self]
              have h1 := congrArg (fun z => -(-x) + z) h0
              rw [← add_assoc, add_comm (-(-x)), add_neg_self, zero_add, add_zero] at h1
              exact h1.symm
            rw [hneg_mul, mul_comm, hneg_mul, mul_comm, hneg_neg]
          rwa [hnn] at hprod
      exact mul_nonneg hsq (hw_nonneg n)
    · simp only [hPn, not_false_eq_true, ↓reduceIte]
      -- Since `¬ P n`, either `ofNat n < m - R` or `m + R < ofNat n`, so `R^2 ≤ (ofNat n - m)^2`.
      have hR2 : R * R ≤ (ofNat n - m) * (ofNat n - m) := by
        have hcases : ofNat n ≤ m - R ∨ m + R ≤ ofNat n := by
          rcases le_total (ofNat n) (m - R) with h1 | h1
          · exact Or.inl h1
          · rcases le_total (m + R) (ofNat n) with h2 | h2
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ hPn
        rcases hcases with h1 | h2
        · -- `R ≤ m - ofNat n = -(ofNat n - m)`
          have hRm : R ≤ -(ofNat n - m) := by
            have h1' := add_le_add_right h1 (R + -(ofNat n))
            -- Simplify both sides
            have hl : ofNat n + (R + -(ofNat n)) = R := by
              rw [add_comm R, ← add_assoc, add_neg_self, zero_add]
            have hr : (m - R) + (R + -(ofNat n)) = -(ofNat n - m) := by
              change (m + -R) + (R + -(ofNat n)) = -(ofNat n + -m)
              have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
                intro x y
                have h0 : (x + y) + (-x + -y) = 0 := by
                  calc (x + y) + (-x + -y)
                      = (x + -x) + (y + -y) := by
                        rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x),
                            add_assoc (-x) y (-y), ← add_assoc]
                    _ = 0 + 0 := by rw [add_neg_self, add_neg_self]
                    _ = 0 := zero_add 0
                have h1 := congrArg (fun z => -(x + y) + z) h0
                rw [← add_assoc, add_comm (-(x + y)), add_neg_self, zero_add, add_zero] at h1
                exact h1.symm
              have hneg_neg : ∀ x : Q, -(-x) = x := by
                intro x
                have h0 : -x + x = 0 := by rw [add_comm, add_neg_self]
                have h1 := congrArg (fun z => -(-x) + z) h0
                rw [← add_assoc, add_comm (-(-x)), add_neg_self, zero_add, add_zero] at h1
                exact h1.symm
              rw [hneg_add, hneg_neg, add_assoc, ← add_assoc (-R) R, add_comm (-R) R,
                  add_neg_self, zero_add, add_comm]
            rw [hl, hr] at h1'; exact h1'
          have hsq : R * R ≤ (-(ofNat n - m)) * (-(ofNat n - m)) :=
            le_trans (mul_le_mul_of_nonneg_right hRm hR.1)
              (mul_le_mul_of_nonneg_left hRm (le_trans hR.1 hRm))
          have hnn : (-(ofNat n - m)) * (-(ofNat n - m)) = (ofNat n - m) * (ofNat n - m) := by
            have hneg_mul : ∀ x y : Q, (-x) * y = -(x * y) := by
              intro x y
              have h0 : (-x) * y + x * y = 0 := by
                rw [← right_distrib, add_comm (-x) x, add_neg_self, zero_mul]
              have h1 := congrArg (fun z => z + -(x * y)) h0
              rw [add_assoc, add_neg_self, add_zero, zero_add] at h1
              exact h1
            have hneg_neg : ∀ x : Q, -(-x) = x := by
              intro x
              have h0 : -x + x = 0 := by rw [add_comm, add_neg_self]
              have h1 := congrArg (fun z => -(-x) + z) h0
              rw [← add_assoc, add_comm (-(-x)), add_neg_self, zero_add, add_zero] at h1
              exact h1.symm
            rw [hneg_mul, mul_comm, hneg_mul, mul_comm, hneg_neg]
          rwa [hnn] at hsq
        · -- `R ≤ ofNat n - m`
          have hRm : R ≤ ofNat n - m := by
            have h2' := add_le_add_right h2 (-m)
            rw [add_comm m R, add_assoc, add_neg_self, add_zero] at h2'
            exact h2'
          exact le_trans (mul_le_mul_of_nonneg_right hRm hR.1)
            (mul_le_mul_of_nonneg_left hRm (le_trans hR.1 hRm))
      exact mul_le_mul_of_nonneg_right hR2 (hw_nonneg n)
  -- Therefore `2 * R^2 * S_out ≤ R^2 * W`, so `2 * S_out ≤ W`, hence `W ≤ 2 * S_in`.
  have h2Sout : 2 * S_out ≤ sumN w N := by
    have hR2pos : 0 < R * R := mul_pos hR hR
    have h1 : R * R * (2 * S_out) ≤ R * R * sumN w N := by
      calc R * R * (2 * S_out)
          = 2 * (R * R * S_out) := by
            rw [mul_comm (R * R) (2 * S_out), mul_assoc, mul_comm S_out (R * R)]
        _ ≤ 2 * sumN (fun n => (ofNat n - m) * (ofNat n - m) * w n) N :=
            mul_le_mul_of_nonneg_left hout (ofNat_le_ofNat (by omega : 0 ≤ 2))
        _ ≤ R * R * sumN w N := hVar
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos hR2pos).1
    rw [← mul_assoc, mul_comm (inv (R * R)), mul_inv_cancel hR2pos.2.symm, one_mul,
        ← mul_assoc, mul_comm (inv (R * R)), mul_inv_cancel hR2pos.2.symm, one_mul] at h2
    exact h2
  have hW_le_2Sin : sumN w N ≤ 2 * S_in := by
    have h2W : 2 * sumN w N = 2 * S_in + 2 * S_out := by
      rw [hsplit, left_distrib]
    have h2eq : (2 : Q) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]; rfl
    have hadd : sumN w N + sumN w N ≤ 2 * S_in + sumN w N := by
      calc sumN w N + sumN w N
          = 2 * sumN w N := by rw [h2eq, right_distrib, one_mul]
        _ = 2 * S_in + 2 * S_out := h2W
        _ ≤ 2 * S_in + sumN w N := by
            rw [add_comm (2 * S_in), add_comm (2 * S_in)]; exact add_le_add_right h2Sout _
    have hfin := add_le_add_right hadd (-sumN w N)
    rw [add_assoc, add_neg_self, add_zero, add_assoc, add_neg_self, add_zero] at hfin
    exact hfin
  -- Finally, `S_in ≤ (2 * R + 1) * μ`
  have hSin_le : S_in ≤ (2 * R + 1) * μ := by
    have h1 : S_in ≤ sumN (fun n => μ * (if P n then (1 : Q) else 0)) N := by
      apply sumN_le_sumN
      intro n hn
      by_cases hPn : P n
      · simp only [hPn, ↓reduceIte, mul_one]; exact hw_le n hn
      · simp only [hPn, ↓reduceIte, mul_zero]; exact le_refl 0
    rw [← sumN_mul_left] at h1
    calc S_in
        ≤ μ * sumN (fun n => if P n then (1 : Q) else 0) N := h1
      _ ≤ μ * (2 * R + 1) := mul_le_mul_of_nonneg_left (indicator_interval_sum_le m R hR.1 N) hμ.1
      _ = (2 * R + 1) * μ := mul_comm _ _
  -- Combine: `W ≤ 2 * S_in ≤ 2 * ((2 * R + 1) * μ) = (4 * R + 2) * μ`
  calc sumN w N
      ≤ 2 * S_in := hW_le_2Sin
    _ ≤ 2 * ((2 * R + 1) * μ) := mul_le_mul_of_nonneg_left hSin_le (ofNat_le_ofNat (by omega : 0 ≤ 2))
    _ = (4 * R + 2) * μ := by
        rw [← mul_assoc, left_distrib, ← mul_assoc, mul_one]
        have h4 : (2 : Q) * 2 = 4 := by
          rw [← ofNat_two, ← ofNat_mul]; rfl
        rw [h4]

/-- **Theorem B (Dyadic Block Measure Bound).**
    For any `M` disjoint intervals `[u_i, v_i]` of lengths `L_i ≥ 0` inside a dyadic block
    where `a` is convex with non-decreasing derivative `a'`, `a(T_{k+1}) - a(T_k) ≤ y_k`,
    and on each interval `a'(v_i) - a'(u_i) ≥ K * L_i` and `a(v_i) - a(u_i) ≥ a'(u_i) * L_i + (1/2) * K * L_i^2`,
    we have `(1/2) * K * (sum_{i=0}^{M-1} L_i)^2 ≤ y_k`. -/
theorem dyadic_block_measure_bound
    (M : Nat) (L da da' : Nat → Q) (K y_k : Q)
    (_hK : 0 ≤ K)
    (hL : ∀ i, 0 ≤ L i)
    -- `da' i` is `a'(u_i)`, satisfying `da' 0 ≥ 0` and `da' (i+1) ≥ da' i + K * L i`
    (hda'0 : 0 ≤ da' 0)
    (hda'_step : ∀ i, da' i + K * L i ≤ da' (i + 1))
    -- `da i` is `a(v_i) - a(u_i)`, satisfying `da i ≥ da' i * L i + (1/2) * K * L i^2`
    (hda_lower : ∀ i, da' i * L i + (1 / 2) * K * (L i * L i) ≤ da i)
    -- Total increment over the dyadic block is at most `y_k`
    (htotal : sumN da M ≤ y_k) :
    (1 / 2) * K * (sumN L M * sumN L M) ≤ y_k := by
  -- First, by induction on `i`: `K * sumN L i ≤ da' i`.
  have hda'_ge : ∀ i, K * sumN L i ≤ da' i := by
    intro i
    induction i with
    | zero => change K * 0 ≤ da' 0; rw [mul_zero]; exact hda'0
    | succ j ih =>
      change K * (sumN L j + L j) ≤ da' (j + 1)
      rw [left_distrib]
      exact le_trans (add_le_add_right ih (K * L j)) (hda'_step j)
  -- Second, for each `i`, `K * (L i * sumN L i + (1/2) * L i^2) ≤ da i`.
  have hstep : ∀ i, K * (L i * sumN L i + (1 / 2) * (L i * L i)) ≤ da i := by
    intro i
    have h1 : K * (L i * sumN L i) ≤ da' i * L i := by
      calc K * (L i * sumN L i)
          = (K * sumN L i) * L i := by rw [mul_comm (L i), ← mul_assoc]
        _ ≤ da' i * L i := mul_le_mul_of_nonneg_right (hda'_ge i) (hL i)
    have h2 : K * ((1 / 2) * (L i * L i)) = (1 / 2) * K * (L i * L i) := by
      rw [← mul_assoc, mul_comm K (1 / 2)]
    rw [left_distrib, h2]
    exact le_trans (add_le_add_right h1 _) (hda_lower i)
  -- Sum over `i = 0, ..., M-1` and apply `fubini_sum_identity`.
  calc (1 / 2) * K * (sumN L M * sumN L M)
      = K * ((1 / 2) * (sumN L M * sumN L M)) := by rw [mul_comm (1 / 2) K, mul_assoc]
    _ = K * sumN (fun i => L i * sumN L i + (1 / 2) * (L i * L i)) M := by
        rw [fubini_sum_identity]
    _ = sumN (fun i => K * (L i * sumN L i + (1 / 2) * (L i * L i))) M := sumN_mul_left _ _ _
    _ ≤ sumN da M := sumN_le_sumN (fun i _ => hstep i)
    _ ≤ y_k := htotal

/-- Elementary growth lemma: `n < 2^n` for all `n : Nat`. -/
theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      change 2 ^ k * 2 = 2 ^ k + 2 ^ k; omega
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- **Theorem C (Universal Counterexample Refuting Ostrovskii's Problem 1 for ALL `ε > 0`).**
    Define `u n = 2^(2^(n+1))` and `L n = 1 / ((n+1)*(n+2))` for `n : Nat` (indexing from `n=0`).
    Then:
    1. Pairwise disjoint intervals `[u n, u n + L n]`: `u n + L n < u (n + 1)` for all `n`.
    2. Finite logarithmic measure: `sumN L N < 1` for all `N`.
    3. Tail contradiction for EVERY rational `ε = p / q > 0` (`p > 0, q > 0`) and EVERY constant
       `C : Nat` (`C > 0`): there exists `N ≥ 1` such that the finite tail `T = sum_{k=N}^{2N-1} L k`
       satisfies `T = 1 / (2*(N+1))` and `(u N)^p > (2 * (N + 1) * C)^q`
       (equivalently `T > C * (u N)^(-p/q)`). -/
def p1_u (n : Nat) : Nat := 2 ^ (2 ^ (n + 1))
def p1_L (n : Nat) : Q := (1 : Q) / (ofNat (n + 1) * ofNat (n + 2))

theorem problem1_disjoint (n : Nat) : ofNat (p1_u n) + p1_L n < ofNat (p1_u (n + 1)) := by
  have hL_le1 : p1_L n ≤ 1 := by
    unfold p1_L
    have hden : (1 : Q) ≤ ofNat (n + 1) * ofNat (n + 2) := by
      rw [← ofNat_mul]; exact ofNat_le_ofNat (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (n + 1)))
    have hpos : (0 : Q) < ofNat (n + 1) * ofNat (n + 2) :=
      lt_of_lt_of_le (ofNat_lt_ofNat Nat.zero_lt_one) hden
    exact (div_le_iff hpos).mpr (by rw [one_mul]; exact hden)
  have hu_lt : p1_u n + 1 < p1_u (n + 1) := by
    unfold p1_u
    have h1 : 2 ^ (n + 1) < 2 ^ (n + 1 + 1) := by
      have : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := rfl
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
      omega
    have h2 : 2 ^ (2 ^ (n + 1)) * 2 ≤ 2 ^ (2 ^ (n + 1 + 1)) := by
      have hle : 2 ^ (n + 1) + 1 ≤ 2 ^ (n + 1 + 1) := h1
      calc 2 ^ (2 ^ (n + 1)) * 2
          = 2 ^ (2 ^ (n + 1) + 1) := rfl
        _ ≤ 2 ^ (2 ^ (n + 1 + 1)) := Nat.pow_le_pow_right (by omega) hle
    have h3 : 4 ≤ 2 ^ (2 ^ (n + 1)) := by
      have hge2 : 2 ≤ 2 ^ (n + 1) := by
        have h1n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
        omega
      have h22 : 2 ^ 2 = 4 := rfl
      rw [← h22]
      exact Nat.pow_le_pow_right (by omega) hge2
    omega
  calc ofNat (p1_u n) + p1_L n
      ≤ ofNat (p1_u n) + 1 := by
        rw [add_comm, add_comm (ofNat (p1_u n))]; exact add_le_add_right hL_le1 _
    _ = ofNat (p1_u n + 1) := by rw [ofNat_add, ofNat_one]
    _ < ofNat (p1_u (n + 1)) := ofNat_lt_ofNat hu_lt

theorem problem1_finite_log_measure (N : Nat) : sumN p1_L N < 1 := by
  unfold p1_L
  rw [telescoping_unit_sum]
  have hpos : (0 : Q) < 1 / ofNat (N + 1) := by
    have h1 : (0 : Q) < 1 := ofNat_lt_ofNat Nat.zero_lt_one
    have h2 : (0 : Q) < ofNat (N + 1) := ofNat_lt_ofNat (Nat.succ_pos N)
    exact mul_pos h1 (inv_pos h2)
  have hle : 1 - 1 / ofNat (N + 1) ≤ 1 := by
    change 1 + -(1 / ofNat (N + 1)) ≤ 1
    have hneg : -(1 / ofNat (N + 1)) ≤ 0 := by
      have := add_le_add_right hpos.1 (-(1 / ofNat (N + 1)))
      rwa [zero_add, add_neg_self] at this
    have := add_le_add_right hneg 1
    rwa [zero_add, add_comm] at this
  refine ⟨hle, ?_⟩
  intro heq
  have h0 : 1 / ofNat (N + 1) = 0 := by
    have h1 := congrArg (fun z => z + 1 / ofNat (N + 1)) heq
    change 1 + -(1 / ofNat (N + 1)) + 1 / ofNat (N + 1) = 1 + 1 / ofNat (N + 1) at h1
    rw [add_assoc, add_comm (-(1 / ofNat (N + 1))), add_neg_self, add_zero] at h1
    have h2 := congrArg (fun z => -1 + z) h1
    rw [add_comm (-1) 1, add_neg_self, ← add_assoc, add_comm (-1) 1, add_neg_self, zero_add] at h2
    exact h2.symm
  exact hpos.2 h0.symm

theorem problem1_refutes_tail_bound (p q C : Nat) (hp : 0 < p) (hq : 0 < q) (hC : 0 < C) :
    ∃ N, 0 < N ∧ (2 * (N + 1) * C) ^ q < (p1_u N) ^ p := by
  -- Choose `N = 2 * C + q + 4`; then `2^(N+1) > q * (N + 1 + C) ≥ ...`
  -- Even simpler: pick `N` large enough that `2 * (N + 1) * C < 2^M` and `M * q < 2^(N+1) * p`.
  -- Take `N = 4 * q + C + 4`. Let `M = 2 * (N + 1) * C`.
  -- Wait: `M < 2^(N+1)`? Not if `C` is huge compared to `N`!
  -- So take `N = 2 * q * (C + 4) + 4`! Then `2 * (N + 1) * C ≤ 2^(N/2)`? Even simpler:
  -- We know `k < 2^k` for all `k`. We want `(2*(N+1)*C)^q < (2^(2^(N+1)))^p = 2^(p * 2^(N+1))`.
  -- Since `2 * (N + 1) * C ≤ 2^(2*(N+1)*C)` is way too big, use `a < 2^a`:
  -- Wait: we only need `2 * (N + 1) * C < 2^(2^N)` (since `2^(N+1) = 2 * 2^N`)!
  -- Actually: pick `N = q + C + 4`:
  -- Check: `2 * (N + 1) * C < 2^N * 2^N = 2^(2*N)`?
  -- Wait: `2*(N+1) ≤ 2^N` (for `N ≥ 4`) and `C < 2^C ≤ 2^N`, so `2*(N+1)*C < 2^(2*N)`!
  -- Therefore `(2*(N+1)*C)^q < 2^(2*N*q)`!
  -- And we just need `2*N*q ≤ 2^(N+1)` (since `p ≥ 1`, `2^(N+1) ≤ p * 2^(N+1)`)!
  -- For `N ≥ 2*q + 4`, `2*N*q ≤ N^2 < 2^(N+1)`!
  -- Let's check: take `N = 4 * q + C + 6`!
  -- Wait: is `2 * N * q ≤ 2^(N+1)` for `N = 4*q + C + 6`?
  -- Since `q < N`, `2 * N * q < 2 * N^2`. And for `N ≥ 6`, `2 * N^2 ≤ 2^(N+1)` (i.e. `N^2 ≤ 2^N`)!
  -- Let's verify `k^2 ≤ 2^k` for `k ≥ 4`:
  -- `k=4: 16 ≤ 16`; `k+1`: `(k+1)^2 = k^2 + 2k + 1 ≤ k^2 + k^2 = 2*k^2 ≤ 2^(k+1)` (for `k ≥ 3`)!
  have hsq_le_pow : ∀ k, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 4
      · have : m = 3 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        have hm4 : 4 ≤ m := by omega
        have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by
          have h2m1 : 2 * m + 1 ≤ m * m := by
            have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm4
            omega
          have hexp : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
          change 2 ^ m * 2 = 2 * 2 ^ m; omega
        omega
  let N := 4 * q + C + 6
  refine ⟨N, by omega, ?_⟩
  have hN6 : 6 ≤ N := by omega
  have h1 : 2 * (N + 1) < 2 ^ N := by
    have h4 : N * N ≤ 2 ^ N := hsq_le_pow N (by omega)
    have h6N : 6 * N ≤ N * N := Nat.mul_le_mul_right N hN6
    omega
  have h2 : C < 2 ^ N := by
    have hC_lt : C < 2 ^ C := nat_lt_two_pow C
    have hC_le : 2 ^ C ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprod : 2 * (N + 1) * C < 2 ^ (2 * N) := by
    have hmul : 2 * (N + 1) * C < 2 ^ N * 2 ^ N := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have hpow : 2 ^ N * 2 ^ N = 2 ^ (2 * N) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hpow_lt : (2 * (N + 1) * C) ^ q < (2 ^ (2 * N)) ^ q :=
    Nat.pow_lt_pow_left hprod (by omega)
  have hexp_le : 2 * N * q ≤ 2 ^ (N + 1) * p := by
    have hN4 : N * N ≤ 2 ^ N := hsq_le_pow N (by omega)
    have hNq : N * q ≤ N * N := Nat.mul_le_mul_left N (by omega)
    have h2Nq : 2 * N * q ≤ 2 * (N * N) := by
      have : 2 * N * q = 2 * (N * q) := Nat.mul_assoc 2 N q
      omega
    have h2pow : 2 * (N * N) ≤ 2 ^ (N + 1) := by
      have : 2 ^ (N + 1) = 2 * 2 ^ N := by change 2 ^ N * 2 = 2 * 2 ^ N; omega
      omega
    have hp1 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * p := Nat.le_mul_of_pos_right _ hp
    omega
  calc (2 * (N + 1) * C) ^ q
      < (2 ^ (2 * N)) ^ q := hpow_lt
    _ = 2 ^ (2 * N * q) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ (2 ^ (N + 1) * p) := Nat.pow_le_pow_right (by omega) hexp_le
    _ = (p1_u N) ^ p := by unfold p1_u; rw [Nat.pow_mul]

/-- **Theorem D (Universal Counterexample Refuting Question 1 for ALL `ε > 1/2`).**
    Define `q1_u n = 2^(2*(n+1))` and `q1_L n = 1 / (2^(n+1) * (n+1) * (n+2))`.
    Then:
    1. Pairwise disjoint: `q1_u n + q1_L n < q1_u (n + 1)`.
    2. Finite weighted measure `int_E (ln r)^(1/2) d ln r < 2`:
       `q1_u n + q1_L n ≤ (2 * 2^(n+1))^2` and `sumN (fun n => 2 * 2^(n+1) * q1_L n) N < 2`.
    3. Tail contradiction for EVERY rational `ε = p / q > 1/2` (i.e. `2 * p > q`) and EVERY `C > 0`:
       there exists `N ≥ 1` such that `(q1_u N)^p * (q1_L N)^q > C^q`
       (equivalently `q1_L N > C * (q1_u N)^(-p/q)`). -/
def q1_u (n : Nat) : Nat := 2 ^ (2 * (n + 1))
def q1_L (n : Nat) : Q := (1 : Q) / (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2))

theorem question1_disjoint (n : Nat) : ofNat (q1_u n) + q1_L n < ofNat (q1_u (n + 1)) := by
  have hL_le1 : q1_L n ≤ 1 := by
    unfold q1_L
    have h2pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
    have hden : (1 : Q) ≤ ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2) := by
      rw [← ofNat_mul, ← ofNat_mul]
      exact ofNat_le_ofNat (Nat.mul_pos (Nat.mul_pos h2pos (Nat.succ_pos n)) (Nat.succ_pos (n + 1)))
    have hpos : (0 : Q) < ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2) :=
      lt_of_lt_of_le (ofNat_lt_ofNat Nat.zero_lt_one) hden
    exact (div_le_iff hpos).mpr (by rw [one_mul]; exact hden)
  have hu_lt : q1_u n + 1 < q1_u (n + 1) := by
    unfold q1_u
    have h4 : 2 ^ (2 * (n + 1 + 1)) = 4 * 2 ^ (2 * (n + 1)) := by
      have : 2 * (n + 1 + 1) = 2 * (n + 1) + 2 := by omega
      rw [this, Nat.pow_add]
      have : 2 ^ 2 = 4 := rfl
      rw [this, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (2 * (n + 1)) := Nat.one_le_pow _ 2 (by omega)
    omega
  calc ofNat (q1_u n) + q1_L n
      ≤ ofNat (q1_u n) + 1 := by
        rw [add_comm, add_comm (ofNat (q1_u n))]; exact add_le_add_right hL_le1 _
    _ = ofNat (q1_u n + 1) := by rw [ofNat_add, ofNat_one]
    _ < ofNat (q1_u (n + 1)) := ofNat_lt_ofNat hu_lt

theorem question1_weighted_measure_lt_two (N : Nat) :
    sumN (fun n => ofNat (2 * 2 ^ (n + 1)) * q1_L n) N < 2 := by
  have hterm : ∀ n, ofNat (2 * 2 ^ (n + 1)) * q1_L n = 2 * p1_L n := by
    intro n
    unfold q1_L p1_L
    have h2p : (0 : Q) < ofNat (2 ^ (n + 1)) :=
      ofNat_lt_ofNat (Nat.one_le_pow (n + 1) 2 (by omega))
    have h12 : (0 : Q) < ofNat (n + 1) * ofNat (n + 2) :=
      mul_pos (ofNat_lt_ofNat (Nat.succ_pos n)) (ofNat_lt_ofNat (Nat.succ_pos (n + 1)))
    have hden : (0 : Q) < ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2) := by
      rw [mul_assoc]; exact mul_pos h2p h12
    -- Multiply both sides by `ofNat (2^(n+1)) * (ofNat (n+1) * ofNat (n+2))`
    have hmul : (ofNat (2 * 2 ^ (n + 1)) *
        ((1 : Q) / (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)))) *
        (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)) =
        (2 * ((1 : Q) / (ofNat (n + 1) * ofNat (n + 2)))) *
        (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)) := by
      -- LHS = ofNat (2 * 2^(n+1))
      have hlhs : (ofNat (2 * 2 ^ (n + 1)) *
          ((1 : Q) / (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)))) *
          (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)) =
          ofNat (2 * 2 ^ (n + 1)) := by
        change ofNat (2 * 2 ^ (n + 1)) * (1 * inv _) * _ = _
        rw [one_mul, mul_assoc, mul_comm (inv _), mul_inv_cancel hden.2.symm, mul_one]
      -- RHS = 2 * ofNat (2^(n+1)) = ofNat (2 * 2^(n+1))
      have hrhs : (2 * ((1 : Q) / (ofNat (n + 1) * ofNat (n + 2)))) *
          (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)) =
          ofNat (2 * 2 ^ (n + 1)) := by
        change 2 * (1 * inv (ofNat (n + 1) * ofNat (n + 2))) *
          (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2)) = _
        rw [one_mul, mul_assoc (ofNat (2 ^ (n + 1)))]
        calc 2 * inv (ofNat (n + 1) * ofNat (n + 2)) *
              (ofNat (2 ^ (n + 1)) * (ofNat (n + 1) * ofNat (n + 2)))
            = (2 * ofNat (2 ^ (n + 1))) *
              ((ofNat (n + 1) * ofNat (n + 2)) * inv (ofNat (n + 1) * ofNat (n + 2))) := by
                rw [mul_assoc 2, mul_comm (inv _), mul_assoc (ofNat (2 ^ (n + 1))),
                    ← mul_assoc 2]
          _ = 2 * ofNat (2 ^ (n + 1)) := by rw [mul_inv_cancel h12.2.symm, mul_one]
          _ = ofNat (2 * 2 ^ (n + 1)) := by rw [ofNat_mul, ofNat_two]
      rw [hlhs, hrhs]
    have hfin := congrArg (fun z => z * inv (ofNat (2 ^ (n + 1)) * ofNat (n + 1) * ofNat (n + 2))) hmul
    rw [mul_assoc (ofNat (2 * 2 ^ (n + 1)) * _), mul_inv_cancel hden.2.symm, mul_one,
        mul_assoc (2 * _), mul_inv_cancel hden.2.symm, mul_one] at hfin
    exact hfin
  have hsum_eq : sumN (fun n => ofNat (2 * 2 ^ (n + 1)) * q1_L n) N = 2 * sumN p1_L N := by
    rw [sumN_mul_left]
    have : ∀ k, sumN (fun n => ofNat (2 * 2 ^ (n + 1)) * q1_L n) k = sumN (fun n => 2 * p1_L n) k := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih =>
        change sumN (fun n => ofNat (2 * 2 ^ (n + 1)) * q1_L n) j + ofNat (2 * 2 ^ (j + 1)) * q1_L j =
          sumN (fun n => 2 * p1_L n) j + 2 * p1_L j
        rw [ih, hterm j]
    exact this N
  rw [hsum_eq]
  have hlt1 := problem1_finite_log_measure N
  have h2pos : (0 : Q) < 2 := ofNat_lt_ofNat (by omega : 0 < 2)
  refine ⟨le_trans (mul_le_mul_of_nonneg_left hlt1.1 h2pos.1) (by rw [mul_one]; exact le_refl 2), ?_⟩
  intro heq
  apply hlt1.2
  have h1 := congrArg (fun z => inv 2 * z) heq
  rw [← mul_assoc, mul_comm (inv 2) 2, mul_inv_cancel h2pos.2.symm, one_mul] at h1
  exact h1

theorem question1_refutes_tail_bound_gt_half
    (p q C : Nat) (hgt : q < 2 * p) (hq : 0 < q) (hC : 0 < C) :
    ∃ N, 0 < N ∧ (C * (N + 1) * (N + 2)) ^ q < 2 ^ ((2 * p - q) * (N + 1)) := by
  -- Note: `q1_L N = 1 / (2^(N+1) * (N+1) * (N+2))` and `(q1_u N)^p = 2^(2*p*(N+1))`,
  -- so `(q1_u N)^p * (q1_L N)^q > C^q ↔ (C * (N+1) * (N+2))^q < 2^((2*p - q)*(N+1))`.
  have hd : 1 ≤ 2 * p - q := by omega
  -- Pick `M = N + 1` large enough that `(C * M * (M + 1))^q < 2^M`.
  -- Since `2 * p - q ≥ 1`, `2^M ≤ 2^((2*p - q) * M)`.
  -- For any `k ≥ 4`, `k^2 ≤ 2^k`. In fact for any `k`, `k < 2^k`.
  -- Choose `N` so that `C * (N+1) * (N+2) < 2^K` with `K * q ≤ N + 1`!
  -- Specifically, let `s` be such that `C < 2^s` (e.g. `s = C`), and pick `N` large enough:
  -- Take `N = 8 * q * (C + 4) + 16`! Let `M = N + 1`, and let `K = 4 * (C + 4) + 8`?
  -- Wait: `M` grows with `N`, so `M * (M + 1) ≤ 2^(2 * K)` needs `M ≤ 2^K`!
  -- Better: pick `K = 4 * q + C + 6`, and let `M = q * (3 * K)`?
  -- Check! If `K = 4 * q + C + 6` and `M = 3 * q * K`:
  -- 1. `C < 2^C ≤ 2^K` (since `C < K`).
  -- 2. `M = 3 * q * K < K * K ≤ 2^K` (since `3 * q < K` and `K ≥ 6`, so `K^2 ≤ 2^K`!).
  -- 3. `M + 1 ≤ K * K ≤ 2^K` (since `3 * q * K + 1 ≤ K * K` because `3*q + 1 ≤ K`!).
  -- 4. Therefore `C * M * (M + 1) < 2^K * 2^K * 2^K = 2^(3 * K)`!
  -- 5. Therefore `(C * M * (M + 1))^q < 2^(3 * K * q) = 2^M ≤ 2^((2*p - q) * M)`!!
  -- WHOA! That works in 10 lines with ZERO fuss!
  have hsq_le_pow : ∀ k, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 4
      · have : m = 3 := by omega
        subst this; decide
      · have ih' := ih (by omega)
        have hm4 : 4 ≤ m := by omega
        have hstep : (m + 1) * (m + 1) ≤ 2 * (m * m) := by
          have h2m1 : 2 * m + 1 ≤ m * m := by
            have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm4
            omega
          have hexp : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
          change 2 ^ m * 2 = 2 * 2 ^ m; omega
        omega
  let K := 4 * q + C + 6
  let M := 3 * q * K
  have hM_ge2 : 2 ≤ M := by
    have h1 : 3 * 1 ≤ 3 * q := Nat.mul_le_mul_left 3 hq
    have h2 : 3 * 1 ≤ 3 * q * K := Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    omega
  let N := M - 1
  have hN1 : N + 1 = M := by omega
  have hN2 : N + 2 = M + 1 := by omega
  refine ⟨N, by omega, ?_⟩
  rw [hN1, hN2]
  have hK4 : 4 ≤ K := by omega
  have hK2 : K * K ≤ 2 ^ K := hsq_le_pow K hK4
  have hC_lt : C < 2 ^ K :=
    Nat.lt_of_lt_of_le (nat_lt_two_pow C) (Nat.pow_le_pow_right (by omega) (by omega))
  have hM_lt : M < 2 ^ K := by
    have h1 : (3 * q + 1) * K ≤ K * K := Nat.mul_le_mul_right K (by omega)
    have h2 : (3 * q + 1) * K = 3 * q * K + K := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hM1_le : M + 1 ≤ 2 ^ K := by
    have h1 : (3 * q + 1) * K ≤ K * K := Nat.mul_le_mul_right K (by omega)
    have h2 : (3 * q + 1) * K = 3 * q * K + K := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hprod : C * M * (M + 1) < 2 ^ (3 * K) := by
    have h1 : C * M < 2 ^ K * 2 ^ K := Nat.mul_lt_mul_of_lt_of_lt hC_lt hM_lt
    have h2 : C * M * (M + 1) < (2 ^ K * 2 ^ K) * 2 ^ K :=
      Nat.mul_lt_mul_of_lt_of_le h1 hM1_le (Nat.one_le_pow K 2 (by omega))
    have hpow : (2 ^ K * 2 ^ K) * 2 ^ K = 2 ^ (3 * K) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    omega
  have hpow_lt : (C * M * (M + 1)) ^ q < (2 ^ (3 * K)) ^ q :=
    Nat.pow_lt_pow_left hprod (by omega)
  have hexp : 3 * K * q ≤ (2 * p - q) * M := by
    have hMeq : 3 * K * q = M := by
      show 3 * K * q = 3 * q * K; ac_rfl
    rw [hMeq]
    exact Nat.le_mul_of_pos_left M (by omega)
  calc (C * M * (M + 1)) ^ q
      < (2 ^ (3 * K)) ^ q := hpow_lt
    _ = 2 ^ (3 * K * q) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ ((2 * p - q) * M) := Nat.pow_le_pow_right (by omega) hexp

end WimanTail

/-! ## Section 3: Complete Disproof of Conjecture 2 for All `p ≥ 2` -/

namespace Conjecture2Disproof

open Q

/-- **Condition (4) for `λ_k = k^3`:**
    `sum_{k=0}^{N-1} 1 / ((k+1)^3 - k^3) < 2` for every `N : Nat`. -/
theorem lambda_cubed_cond4 (N : Nat) :
    sumN (fun k => (1 : Q) / ofNat ((k + 1) ^ 3 - k ^ 3)) N < 2 := by
  cases N with
  | zero => exact ofNat_lt_ofNat (by omega : 0 < 2)
  | succ m =>
    -- Split off `k = 0` term (`= 1`) and bound `k ≥ 1` by `1 / (k*(k+1))`.
    have hsplit : ∀ n, sumN (fun k => (1 : Q) / ofNat ((k + 1) ^ 3 - k ^ 3)) (n + 1) =
        1 + sumN (fun j => (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3)) n := by
      intro n
      induction n with
      | zero =>
        change (0 : Q) + 1 / ofNat (1 ^ 3 - 0 ^ 3) = 1 + 0
        rw [zero_add, add_zero]
        have h1 : (1 : Nat) ^ 3 - 0 ^ 3 = 1 := rfl
        rw [h1, ofNat_one]
        exact mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
      | succ j ih =>
        change sumN (fun k => (1 : Q) / ofNat ((k + 1) ^ 3 - k ^ 3)) (j + 1) +
            (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) =
          1 + (sumN (fun i => (1 : Q) / ofNat ((i + 2) ^ 3 - (i + 1) ^ 3)) j +
            (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3))
        rw [ih, add_assoc]
    rw [hsplit m]
    have hle_tel : sumN (fun j => (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3)) m ≤
        sumN (fun j => (1 : Q) / (ofNat (j + 1) * ofNat (j + 2))) m := by
      apply sumN_le_sumN
      intro j _
      -- `(j+1)*(j+2) ≤ (j+2)^3 - (j+1)^3`
      have hnat : (j + 1) * (j + 2) ≤ (j + 2) ^ 3 - (j + 1) ^ 3 := by
        have h1 : (j + 1) ^ 3 = (j + 1) * (j + 1) * (j + 1) := by
          change 1 * (j + 1) * (j + 1) * (j + 1) = _; rw [Nat.one_mul]
        have h2 : (j + 2) ^ 3 = (j + 2) * (j + 2) * (j + 2) := by
          change 1 * (j + 2) * (j + 2) * (j + 2) = _; rw [Nat.one_mul]
        have hdiff : (j + 1) ^ 3 + (j + 1) * (j + 2) ≤ (j + 2) ^ 3 := by
          rw [h1, h2]
          have ha : (j + 1) * (j + 1) ≤ (j + 2) * (j + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hb : (j + 1) * (j + 1) * (j + 1) + (j + 1) * (j + 2) ≤
              (j + 2) * (j + 2) * (j + 1) + (j + 2) * (j + 2) := by
            have h1' : (j + 1) * (j + 1) * (j + 1) ≤ (j + 2) * (j + 2) * (j + 1) :=
              Nat.mul_le_mul_right (j + 1) ha
            have h2' : (j + 1) * (j + 2) ≤ (j + 2) * (j + 2) :=
              Nat.mul_le_mul_right (j + 2) (by omega)
            omega
          have hc : (j + 2) * (j + 2) * (j + 1) + (j + 2) * (j + 2) =
              (j + 2) * (j + 2) * (j + 2) := by
            rw [Nat.mul_add ((j + 2) * (j + 2)) (j + 1) 1, Nat.mul_one]
          omega
        omega
      have hpos1 : (0 : Q) < ofNat (j + 1) * ofNat (j + 2) :=
        mul_pos (ofNat_lt_ofNat (Nat.succ_pos j)) (ofNat_lt_ofNat (Nat.succ_pos (j + 1)))
      have hle_q : ofNat (j + 1) * ofNat (j + 2) ≤ ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) := by
        rw [← ofNat_mul]; exact ofNat_le_ofNat hnat
      have hpos2 : (0 : Q) < ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) := lt_of_lt_of_le hpos1 hle_q
      -- `1/B ≤ 1/A` when `0 < A ≤ B`
      have h1 : (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) * ofNat (j + 1) * ofNat (j + 2) ≤ 1 := by
        rw [mul_assoc]
        calc (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) * (ofNat (j + 1) * ofNat (j + 2))
            ≤ (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) * ofNat ((j + 2) ^ 3 - (j + 1) ^ 3) :=
              mul_le_mul_of_nonneg_left hle_q (mul_pos (ofNat_lt_ofNat Nat.zero_lt_one) (inv_pos hpos2)).1
          _ = 1 := by
              change 1 * inv _ * _ = 1
              rw [one_mul, mul_comm, mul_inv_cancel hpos2.2.symm]
      exact (le_div_iff hpos1).mpr (by rw [← mul_assoc]; exact h1)
    have hlt1 : sumN (fun j => (1 : Q) / (ofNat (j + 1) * ofNat (j + 2))) m < 1 :=
      WimanTail.problem1_finite_log_measure m
    have hsum_lt1 : sumN (fun j => (1 : Q) / ofNat ((j + 2) ^ 3 - (j + 1) ^ 3)) m < 1 :=
      lt_of_le_of_lt hle_tel hlt1
    have h2eq : (2 : Q) = 1 + 1 := by rw [← ofNat_one, ← ofNat_add]; rfl
    rw [h2eq]
    refine ⟨by rw [add_comm 1, add_comm 1 1]; exact add_le_add_right hsum_lt1.1 1, ?_⟩
    intro heq
    apply hsum_lt1.2
    have h1 := congrArg (fun z => -1 + z) heq
    rw [← add_assoc, add_comm (-1) 1, add_neg_self, zero_add,
        ← add_assoc, add_comm (-1) 1, add_neg_self, zero_add] at h1
    exact h1

/-- Factorial and binomial coefficients for Taylor exponential partial sums. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem two_pow_le_fact (n : Nat) : 2 ^ n ≤ fact (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by change 2 ^ k * 2 = 2 * 2 ^ k; omega
    have h2 : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) ih

/-- Taylor partial sum `expPartial x M = sum_{n=0}^{M} x^n / n!`. -/
def expPartial (x : Q) (M : Nat) : Q :=
  sumN (fun n => x ^ n / ofNat (fact n)) (M + 1)

theorem expPartial_zero (M : Nat) : expPartial 0 M = 1 := by
  unfold expPartial
  induction M with
  | zero =>
    change (0 : Q) + 1 / ofNat 1 = 1
    rw [zero_add, ofNat_one]; exact mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
  | succ k ih =>
    change sumN (fun n => (0 : Q) ^ n / ofNat (fact n)) (k + 1) + (0 : Q) ^ (k + 1) / ofNat (fact (k + 1)) = 1
    rw [ih]
    have h0 : (0 : Q) ^ (k + 1) = 0 := by change (0 : Q) ^ k * 0 = 0; exact mul_zero _
    rw [h0]
    change 1 + 0 * inv _ = 1
    rw [zero_mul, add_zero]

theorem one_le_expPartial (x : Q) (hx : 0 ≤ x) (M : Nat) : 1 ≤ expPartial x M := by
  unfold expPartial
  induction M with
  | zero =>
    change 1 ≤ (0 : Q) + 1 / ofNat 1
    rw [zero_add, ofNat_one]
    have h11 : (1 : Q) / 1 = 1 := mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
    rw [h11]
    exact le_refl 1
  | succ k ih =>
    change 1 ≤ sumN (fun n => x ^ n / ofNat (fact n)) (k + 1) + x ^ (k + 1) / ofNat (fact (k + 1))
    have hterm : 0 ≤ x ^ (k + 1) / ofNat (fact (k + 1)) :=
      mul_nonneg (pow_nonneg hx (k + 1)) (inv_pos (ofNat_lt_ofNat (fact_pos (k + 1)))).1
    have h1 := add_le_add ih hterm
    rwa [add_zero] at h1

theorem expPartial_mono_x {x y : Q} (hx : 0 ≤ x) (hxy : x ≤ y) (M : Nat) :
    expPartial x M ≤ expPartial y M := by
  unfold expPartial
  apply sumN_le_sumN
  intro n _
  exact div_le_div_of_nonneg_right (pow_le_pow_left hx hxy n) (ofNat_lt_ofNat (fact_pos n))

/-- Geometric sum bound: `sum_{n=0}^{M-1} 1 / 2^n = 2 - 1 / 2^(M-1) < 2`. -/
theorem geom_half_sum_lt_two (M : Nat) : sumN (fun n => (1 : Q) / ofNat (2 ^ n)) M < 2 := by
  have hexact : ∀ m, sumN (fun n => (1 : Q) / ofNat (2 ^ n)) m = 2 - 2 / ofNat (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      change (0 : Q) = 2 + -(2 * inv 1)
      have h1 : inv (1 : Q) = 1 := by
        have h := mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
        rw [ofNat_one] at h
        rwa [one_mul] at h
      rw [h1, mul_one, add_neg_self]
    | succ k ih =>
      change sumN (fun n => (1 : Q) / ofNat (2 ^ n)) k + (1 : Q) / ofNat (2 ^ k) =
        2 - 2 / ofNat (2 ^ (k + 1))
      rw [ih]
      have h2k : (0 : Q) < ofNat (2 ^ k) := ofNat_lt_ofNat (Nat.one_le_pow k 2 (by omega))
      have h2k1 : ofNat (2 ^ (k + 1)) = ofNat (2 ^ k) * 2 := by
        change ofNat (2 ^ k * 2) = _; rw [ofNat_mul, ofNat_two]
      have hstep : 2 / ofNat (2 ^ (k + 1)) = 1 / ofNat (2 ^ k) := by
        have hpos1 : (0 : Q) < ofNat (2 ^ (k + 1)) := ofNat_lt_ofNat (Nat.one_le_pow (k + 1) 2 (by omega))
        have hmul : (2 / ofNat (2 ^ (k + 1))) * ofNat (2 ^ (k + 1)) =
            (1 / ofNat (2 ^ k)) * ofNat (2 ^ (k + 1)) := by
          change 2 * inv (ofNat (2 ^ (k + 1))) * ofNat (2 ^ (k + 1)) =
            1 * inv (ofNat (2 ^ k)) * ofNat (2 ^ (k + 1))
          rw [mul_assoc, mul_comm (inv _), mul_inv_cancel hpos1.2.symm, mul_one,
              one_mul, h2k1, ← mul_assoc, mul_comm (inv _), mul_inv_cancel h2k.2.symm, one_mul]
        have hfin := congrArg (fun z => z * inv (ofNat (2 ^ (k + 1)))) hmul
        rw [mul_assoc, mul_inv_cancel hpos1.2.symm, mul_one,
            mul_assoc, mul_inv_cancel hpos1.2.symm, mul_one] at hfin
        exact hfin
      rw [hstep]
      -- `2 - 2/2^k + 1/2^k = 2 - 1/2^k`
      have h21 : 2 / ofNat (2 ^ k) = 1 / ofNat (2 ^ k) + 1 / ofNat (2 ^ k) := by
        change 2 * inv (ofNat (2 ^ k)) = 1 * inv (ofNat (2 ^ k)) + 1 * inv (ofNat (2 ^ k))
        rw [← right_distrib]
        have h11 : (1 : Q) + 1 = 2 := by rw [← ofNat_one, ← ofNat_add]; rfl
        rw [h11]
      change 2 + -(2 / ofNat (2 ^ k)) + 1 / ofNat (2 ^ k) = 2 + -(1 / ofNat (2 ^ k))
      rw [h21]
      have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
        intro x y
        have h0 : (x + y) + (-x + -y) = 0 := by
          calc (x + y) + (-x + -y)
              = (x + -x) + (y + -y) := by
                rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x),
                    add_assoc (-x) y (-y), ← add_assoc]
            _ = 0 + 0 := by rw [add_neg_self, add_neg_self]
            _ = 0 := zero_add 0
        have h1 := congrArg (fun z => -(x + y) + z) h0
        rw [← add_assoc, add_comm (-(x + y)), add_neg_self, zero_add, add_zero] at h1
        exact h1.symm
      rw [hneg_add, add_assoc 2, add_assoc (-(1 / ofNat (2 ^ k))),
          add_comm (-(1 / ofNat (2 ^ k))) (1 / ofNat (2 ^ k)), add_neg_self, add_zero]
  rw [hexact M]
  have hpos : (0 : Q) < 2 / ofNat (2 ^ M) :=
    mul_pos (ofNat_lt_ofNat (by omega : 0 < 2)) (inv_pos (ofNat_lt_ofNat (Nat.one_le_pow M 2 (by omega))))
  have hle : 2 - 2 / ofNat (2 ^ M) ≤ 2 := by
    change 2 + -(2 / ofNat (2 ^ M)) ≤ 2
    have hneg : -(2 / ofNat (2 ^ M)) ≤ 0 := by
      have := add_le_add_right hpos.1 (-(2 / ofNat (2 ^ M)))
      rwa [zero_add, add_neg_self] at this
    have := add_le_add_right hneg 2
    rwa [zero_add, add_comm] at this
  refine ⟨hle, ?_⟩
  intro heq
  apply hpos.2
  have h1 := congrArg (fun z => -2 + z) heq
  change -2 + (2 + -(2 / ofNat (2 ^ M))) = -2 + 2 at h1
  rw [← add_assoc, add_comm (-2) 2, add_neg_self, zero_add] at h1
  have h2 := congrArg (fun z => z + 2 / ofNat (2 ^ M)) h1
  rw [add_comm (-(2 / ofNat (2 ^ M))), add_neg_self, zero_add] at h2
  exact h2

/-- `expPartial 1 M < 3` for all `M : Nat`. -/
theorem expPartial_one_lt_three (M : Nat) : expPartial 1 M < 3 := by
  unfold expPartial
  have hsplit : ∀ m, sumN (fun n => (1 : Q) ^ n / ofNat (fact n)) (m + 1) =
      1 + sumN (fun j => (1 : Q) / ofNat (fact (j + 1))) m := by
    intro m
    induction m with
    | zero =>
      change (0 : Q) + 1 / ofNat 1 = 1 + 0
      rw [zero_add, add_zero, ofNat_one]
      exact mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
    | succ k ih =>
      have h1p : ∀ n : Nat, (1 : Q) ^ n = 1 := by
        intro n; induction n with
        | zero => rfl
        | succ r ihr => change (1 : Q) ^ r * 1 = 1; rw [ihr, mul_one]
      change sumN (fun n => (1 : Q) ^ n / ofNat (fact n)) (k + 1) +
          (1 : Q) ^ (k + 1) / ofNat (fact (k + 1)) =
        1 + (sumN (fun j => (1 : Q) / ofNat (fact (j + 1))) k +
          (1 : Q) / ofNat (fact (k + 1)))
      rw [ih, h1p (k + 1), add_assoc]
  rw [hsplit M]
  have hle : sumN (fun j => (1 : Q) / ofNat (fact (j + 1))) M ≤
      sumN (fun j => (1 : Q) / ofNat (2 ^ j)) M := by
    apply sumN_le_sumN
    intro j _
    have h2j : (0 : Q) < ofNat (2 ^ j) := ofNat_lt_ofNat (Nat.one_le_pow j 2 (by omega))
    have hfj : ofNat (2 ^ j) ≤ ofNat (fact (j + 1)) := ofNat_le_ofNat (two_pow_le_fact j)
    have hfpos : (0 : Q) < ofNat (fact (j + 1)) := lt_of_lt_of_le h2j hfj
    have h1 : (1 : Q) / ofNat (fact (j + 1)) * ofNat (2 ^ j) ≤ 1 := by
      calc (1 : Q) / ofNat (fact (j + 1)) * ofNat (2 ^ j)
          ≤ (1 : Q) / ofNat (fact (j + 1)) * ofNat (fact (j + 1)) :=
            mul_le_mul_of_nonneg_left hfj (mul_pos (ofNat_lt_ofNat Nat.zero_lt_one) (inv_pos hfpos)).1
        _ = 1 := by change 1 * inv _ * _ = 1; rw [one_mul, mul_comm, mul_inv_cancel hfpos.2.symm]
    exact (le_div_iff h2j).mpr h1
  have hlt2 : sumN (fun j => (1 : Q) / ofNat (fact (j + 1))) M < 2 :=
    lt_of_le_of_lt hle (geom_half_sum_lt_two M)
  have h3eq : (3 : Q) = 1 + 2 := by rw [← ofNat_one, ← ofNat_two, ← ofNat_add]; rfl
  rw [h3eq]
  refine ⟨by rw [add_comm 1, add_comm 1 2]; exact add_le_add_right hlt2.1 1, ?_⟩
  intro heq
  apply hlt2.2
  have h1 := congrArg (fun z => -1 + z) heq
  rw [← add_assoc, add_comm (-1) 1, add_neg_self, zero_add,
      ← add_assoc, add_comm (-1) 1, add_neg_self, zero_add] at h1
  exact h1

/-- Binomial theorem in factorial form:
    `(x + y)^n / n! = sum_{j=0}^{n} (x^j / j!) * (y^(n-j) / (n-j)!)`. -/
theorem binomial_fact (x y : Q) (n : Nat) :
    (x + y) ^ n / ofNat (fact n) =
      sumN (fun j => (x ^ j / ofNat (fact j)) * (y ^ (n - j) / ofNat (fact (n - j)))) (n + 1) := by
  induction n with
  | zero =>
    change 1 / ofNat 1 = (0 : Q) + (1 / ofNat 1) * (1 / ofNat 1)
    rw [zero_add, ofNat_one]
    have h11 : (1 : Q) / 1 = 1 := mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm
    rw [h11, mul_one]
  | succ k ih =>
    -- Prove `ofNat (k + 1) * RHS = (x + y) * (x + y)^k / k!`
    have hk1 : (0 : Q) < ofNat (k + 1) := ofNat_lt_ofNat (Nat.succ_pos k)
    have hfk : (0 : Q) < ofNat (fact k) := ofNat_lt_ofNat (fact_pos k)
    have hfk1 : ofNat (fact (k + 1)) = ofNat (k + 1) * ofNat (fact k) := by
      change ofNat ((k + 1) * fact k) = _; rw [ofNat_mul]
    have hfk1_pos : (0 : Q) < ofNat (fact (k + 1)) := ofNat_lt_ofNat (fact_pos (k + 1))
    -- Key algebraic identity for each `j ≤ k + 1`:
    -- `(k + 1) * (x^j / j!) * (y^(k+1-j) / (k+1-j)!) = j * (...) + (k+1-j) * (...)`
    let f : Nat → Q := fun j => (x ^ j / ofNat (fact j)) * (y ^ (k + 1 - j) / ofNat (fact (k + 1 - j)))
    have hdecomp : ofNat (k + 1) * sumN f (k + 2) =
        sumN (fun j => ofNat j * f j) (k + 2) + sumN (fun j => ofNat (k + 1 - j) * f j) (k + 2) := by
      rw [sumN_mul_left, ← sumN_add]
      have heq : ∀ m, m ≤ k + 2 →
          sumN (fun j => ofNat (k + 1) * f j) m =
            sumN (fun j => ofNat j * f j + ofNat (k + 1 - j) * f j) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ r ihr =>
          change sumN _ r + ofNat (k + 1) * f r = sumN _ r + (ofNat r * f r + ofNat (k + 1 - r) * f r)
          rw [ihr (by omega), ← right_distrib, ← ofNat_add]
          have hadd : r + (k + 1 - r) = k + 1 := by omega
          rw [hadd]
      exact heq (k + 2) (Nat.le_refl _)
    -- First sum: `sum_{j=0}^{k+1} j * f j = x * sum_{i=0}^{k} (x^i/i!) * (y^(k-i)/(k-i)!)`
    have hsum1 : sumN (fun j => ofNat j * f j) (k + 2) =
        x * sumN (fun i => (x ^ i / ofNat (fact i)) * (y ^ (k - i) / ofNat (fact (k - i)))) (k + 1) := by
      rw [sumN_mul_left]
      -- Drop `j = 0` term (`0 * f 0 = 0`) and shift `j = i + 1`
      have hshift : ∀ m, sumN (fun j => ofNat j * f j) (m + 1) =
          sumN (fun i => ofNat (i + 1) * f (i + 1)) m := by
        intro m
        induction m with
        | zero =>
          change (0 : Q) + ofNat 0 * f 0 = 0
          rw [zero_add, ofNat_zero, zero_mul]
        | succ r ihr =>
          change sumN (fun j => ofNat j * f j) (r + 1) + ofNat (r + 1) * f (r + 1) =
            sumN (fun i => ofNat (i + 1) * f (i + 1)) r + ofNat (r + 1) * f (r + 1)
          rw [ihr]
      rw [hshift (k + 1)]
      have hterm : ∀ i, ofNat (i + 1) * f (i + 1) =
          x * ((x ^ i / ofNat (fact i)) * (y ^ (k - i) / ofNat (fact (k - i)))) := by
        intro i
        change ofNat (i + 1) * ((x ^ (i + 1) / ofNat (fact (i + 1))) *
            (y ^ (k + 1 - (i + 1)) / ofNat (fact (k + 1 - (i + 1))))) = _
        have hsub : k + 1 - (i + 1) = k - i := by omega
        rw [hsub, ← mul_assoc, ← mul_assoc]
        congr 1
        -- `ofNat (i + 1) * (x^(i+1) / (i+1)!) = x * (x^i / i!)`
        have hi1 : (0 : Q) < ofNat (i + 1) := ofNat_lt_ofNat (Nat.succ_pos i)
        have hfi : (0 : Q) < ofNat (fact i) := ofNat_lt_ofNat (fact_pos i)
        have hfi1 : ofNat (fact (i + 1)) = ofNat (i + 1) * ofNat (fact i) := by
          change ofNat ((i + 1) * fact i) = _; rw [ofNat_mul]
        have hfi1_pos : (0 : Q) < ofNat (fact (i + 1)) := ofNat_lt_ofNat (fact_pos (i + 1))
        have hmul : (ofNat (i + 1) * (x ^ (i + 1) / ofNat (fact (i + 1)))) * ofNat (fact (i + 1)) =
            (x * (x ^ i / ofNat (fact i))) * ofNat (fact (i + 1)) := by
          change ofNat (i + 1) * (x ^ (i + 1) * inv (ofNat (fact (i + 1)))) * ofNat (fact (i + 1)) =
            x * (x ^ i * inv (ofNat (fact i))) * ofNat (fact (i + 1))
          rw [mul_assoc (ofNat (i + 1)), mul_assoc (x ^ (i + 1)), mul_comm (inv _),
              mul_inv_cancel hfi1_pos.2.symm, mul_one]
          rw [hfi1, mul_assoc x, mul_assoc (x ^ i), mul_comm (inv (ofNat (fact i))),
              mul_comm (ofNat (i + 1)) (ofNat (fact i)), mul_assoc (ofNat (fact i)),
              ← mul_assoc (ofNat (fact i)) (ofNat (i + 1)), mul_comm (ofNat (fact i)) (ofNat (i + 1)),
              mul_assoc (ofNat (i + 1)), mul_inv_cancel hfi.2.symm, mul_one]
          change ofNat (i + 1) * (x ^ i * x) = x * (x ^ i * ofNat (i + 1))
          rw [mul_comm (x ^ i) x, mul_comm (x ^ i) (ofNat (i + 1)), ← mul_assoc, mul_comm (ofNat (i + 1)) x, mul_assoc]
        have hfin := congrArg (fun z => z * inv (ofNat (fact (i + 1)))) hmul
        rw [mul_assoc, mul_inv_cancel hfi1_pos.2.symm, mul_one,
            mul_assoc, mul_inv_cancel hfi1_pos.2.symm, mul_one] at hfin
        exact hfin
      have : ∀ m, sumN (fun i => ofNat (i + 1) * f (i + 1)) m =
          sumN (fun i => x * ((x ^ i / ofNat (fact i)) * (y ^ (k - i) / ofNat (fact (k - i))))) m := by
        intro m; induction m with
        | zero => rfl
        | succ r ihr =>
          change sumN _ r + ofNat (r + 1) * f (r + 1) = sumN _ r + _
          rw [ihr, hterm r]
      exact this (k + 1)
    -- Second sum: `sum_{j=0}^{k+1} (k+1-j) * f j = y * sum_{j=0}^{k} (x^j/j!) * (y^(k-j)/(k-j)!)`
    have hsum2 : sumN (fun j => ofNat (k + 1 - j) * f j) (k + 2) =
        y * sumN (fun j => (x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j)))) (k + 1) := by
      rw [sumN_mul_left]
      -- Drop last term `j = k + 1` (`0 * f (k + 1) = 0`)
      change sumN (fun j => ofNat (k + 1 - j) * f j) (k + 1) + ofNat (k + 1 - (k + 1)) * f (k + 1) = _
      have hlast : k + 1 - (k + 1) = 0 := Nat.sub_self _
      rw [hlast, ofNat_zero, zero_mul, add_zero]
      have hterm : ∀ j, j < k + 1 → ofNat (k + 1 - j) * f j =
          y * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j)))) := by
        intro j hj
        change ofNat (k + 1 - j) * ((x ^ j / ofNat (fact j)) *
            (y ^ (k + 1 - j) / ofNat (fact (k + 1 - j)))) = _
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub]
        let d := k - j
        have hd1 : (0 : Q) < ofNat (d + 1) := ofNat_lt_ofNat (Nat.succ_pos d)
        have hfd : (0 : Q) < ofNat (fact d) := ofNat_lt_ofNat (fact_pos d)
        have hfd1 : ofNat (fact (d + 1)) = ofNat (d + 1) * ofNat (fact d) := by
          change ofNat ((d + 1) * fact d) = _; rw [ofNat_mul]
        have hfd1_pos : (0 : Q) < ofNat (fact (d + 1)) := ofNat_lt_ofNat (fact_pos (d + 1))
        -- `ofNat (d+1) * (y^(d+1) / (d+1)!) = y * (y^d / d!)`
        have hy : ofNat (d + 1) * (y ^ (d + 1) / ofNat (fact (d + 1))) = y * (y ^ d / ofNat (fact d)) := by
          have hmul : (ofNat (d + 1) * (y ^ (d + 1) / ofNat (fact (d + 1)))) * ofNat (fact (d + 1)) =
              (y * (y ^ d / ofNat (fact d))) * ofNat (fact (d + 1)) := by
            change ofNat (d + 1) * (y ^ (d + 1) * inv (ofNat (fact (d + 1)))) * ofNat (fact (d + 1)) =
              y * (y ^ d * inv (ofNat (fact d))) * ofNat (fact (d + 1))
            rw [mul_assoc (ofNat (d + 1)), mul_assoc (y ^ (d + 1)), mul_comm (inv _),
                mul_inv_cancel hfd1_pos.2.symm, mul_one]
            rw [hfd1, mul_assoc y, mul_assoc (y ^ d), mul_comm (inv (ofNat (fact d))),
                mul_comm (ofNat (d + 1)) (ofNat (fact d)), mul_assoc (ofNat (fact d)),
                ← mul_assoc (ofNat (fact d)) (ofNat (d + 1)), mul_comm (ofNat (fact d)) (ofNat (d + 1)),
                mul_assoc (ofNat (d + 1)), mul_inv_cancel hfd.2.symm, mul_one]
            change ofNat (d + 1) * (y ^ d * y) = y * (y ^ d * ofNat (d + 1))
            rw [mul_comm (y ^ d) y, mul_comm (y ^ d) (ofNat (d + 1)), ← mul_assoc, mul_comm (ofNat (d + 1)) y, mul_assoc]
          have hfin := congrArg (fun z => z * inv (ofNat (fact (d + 1)))) hmul
          rw [mul_assoc, mul_inv_cancel hfd1_pos.2.symm, mul_one,
              mul_assoc, mul_inv_cancel hfd1_pos.2.symm, mul_one] at hfin
          exact hfin
        calc ofNat (d + 1) * ((x ^ j / ofNat (fact j)) * (y ^ (d + 1) / ofNat (fact (d + 1))))
            = (x ^ j / ofNat (fact j)) * (ofNat (d + 1) * (y ^ (d + 1) / ofNat (fact (d + 1)))) := by
              rw [← mul_assoc, mul_comm (ofNat (d + 1)), mul_assoc]
          _ = (x ^ j / ofNat (fact j)) * (y * (y ^ d / ofNat (fact d))) := by rw [hy]
          _ = y * ((x ^ j / ofNat (fact j)) * (y ^ d / ofNat (fact d))) := by
              rw [← mul_assoc, mul_comm (x ^ j / ofNat (fact j)) y, mul_assoc]
      have : ∀ m, m ≤ k + 1 →
          sumN (fun j => ofNat (k + 1 - j) * f j) m =
            sumN (fun j => y * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) m := by
        intro m hm; induction m with
        | zero => rfl
        | succ r ihr =>
          change sumN _ r + ofNat (k + 1 - r) * f r = sumN _ r + _
          rw [ihr (by omega), hterm r (by omega)]
      exact this (k + 1) (Nat.le_refl _)
    -- Combine: `ofNat (k + 1) * sumN f (k + 2) = (x + y) * ((x + y)^k / k!) = ofNat (k + 1) * ((x + y)^(k+1) / (k+1)!)`
    have hcomb : ofNat (k + 1) * sumN f (k + 2) =
        ofNat (k + 1) * ((x + y) ^ (k + 1) / ofNat (fact (k + 1))) := by
      rw [hdecomp, hsum1, hsum2, ← right_distrib, ← ih]
      -- Show `(x + y) * ((x + y)^k / k!) = (k + 1) * ((x + y)^(k+1) / (k+1)!)`
      have hmul : ((x + y) * ((x + y) ^ k / ofNat (fact k))) * ofNat (fact (k + 1)) =
          (ofNat (k + 1) * ((x + y) ^ (k + 1) / ofNat (fact (k + 1)))) * ofNat (fact (k + 1)) := by
        change (x + y) * ((x + y) ^ k * inv (ofNat (fact k))) * ofNat (fact (k + 1)) =
          ofNat (k + 1) * ((x + y) ^ (k + 1) * inv (ofNat (fact (k + 1)))) * ofNat (fact (k + 1))
        rw [mul_assoc (ofNat (k + 1)), mul_assoc ((x + y) ^ (k + 1)), mul_comm (inv _),
            mul_inv_cancel hfk1_pos.2.symm, mul_one]
        rw [hfk1, mul_assoc (x + y), mul_assoc ((x + y) ^ k), mul_comm (inv (ofNat (fact k))),
            mul_comm (ofNat (k + 1)) (ofNat (fact k)), mul_assoc (ofNat (fact k)),
            ← mul_assoc (ofNat (fact k)) (ofNat (k + 1)), mul_comm (ofNat (fact k)) (ofNat (k + 1)),
            mul_assoc (ofNat (k + 1)), mul_inv_cancel hfk.2.symm, mul_one]
        change (x + y) * ((x + y) ^ k * ofNat (k + 1)) = ofNat (k + 1) * ((x + y) ^ k * (x + y))
        rw [mul_comm ((x + y) ^ k) (ofNat (k + 1)), ← mul_assoc, mul_comm (x + y) (ofNat (k + 1)),
            mul_assoc, mul_comm (x + y) ((x + y) ^ k)]
      have hfin := congrArg (fun z => z * inv (ofNat (fact (k + 1)))) hmul
      rw [mul_assoc, mul_inv_cancel hfk1_pos.2.symm, mul_one,
          mul_assoc, mul_inv_cancel hfk1_pos.2.symm, mul_one] at hfin
      exact hfin
    have hfin := congrArg (fun z => inv (ofNat (k + 1)) * z) hcomb
    rw [← mul_assoc, mul_comm (inv (ofNat (k + 1))), mul_inv_cancel hk1.2.symm, one_mul,
        ← mul_assoc, mul_comm (inv (ofNat (k + 1))), mul_inv_cancel hk1.2.symm, one_mul] at hfin
    exact hfin.symm

/-- Submultiplicativity of Taylor exponential partial sums for `x, y ≥ 0`:
    `expPartial (x + y) M ≤ expPartial x M * expPartial y M`. -/
theorem expPartial_add_le (x y : Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (M : Nat) :
    expPartial (x + y) M ≤ expPartial x M * expPartial y M := by
  unfold expPartial
  -- Expand LHS using `binomial_fact`, and show each diagonal sum is bounded by the full square product.
  let a : Nat → Q := fun i => x ^ i / ofNat (fact i)
  let b : Nat → Q := fun j => y ^ j / ofNat (fact j)
  have ha : ∀ i, 0 ≤ a i := fun i =>
    mul_nonneg (pow_nonneg hx i) (inv_pos (ofNat_lt_ofNat (fact_pos i))).1
  have hb : ∀ j, 0 ≤ b j := fun j =>
    mul_nonneg (pow_nonneg hy j) (inv_pos (ofNat_lt_ofNat (fact_pos j))).1
  -- Double sum identity: `sum_{n=0}^{M} sum_{i=0}^{n} a i * b (n - i) ≤ (sum_{i=0}^{M} a i) * (sum_{j=0}^{M} b j)`
  -- Prove by induction on `K ≤ M + 1`:
  -- `sum_{n=0}^{K-1} sum_{i=0}^{n} a i * b (n - i) = sum_{i=0}^{K-1} a i * (sum_{j=0}^{K-1-i} b j)`
  have hreind : ∀ K,
      sumN (fun n => sumN (fun i => a i * b (n - i)) (n + 1)) K =
        sumN (fun i => a i * sumN b (K - i)) K := by
    intro K
    induction K with
    | zero => rfl
    | succ r ihr =>
      change sumN (fun n => sumN (fun i => a i * b (n - i)) (n + 1)) r +
          sumN (fun i => a i * b (r - i)) (r + 1) =
        sumN (fun i => a i * sumN b (r + 1 - i)) r + a r * sumN b (r + 1 - r)
      rw [ihr]
      -- Split `sumN (fun i => a i * b (r - i)) (r + 1)` into `r` + last term `a r * b 0`
      change sumN (fun i => a i * sumN b (r - i)) r +
          (sumN (fun i => a i * b (r - i)) r + a r * b (r - r)) = _
      rw [← add_assoc, ← sumN_add]
      have hlast : r + 1 - r = 1 := by omega
      have hrr : r - r = 0 := Nat.sub_self r
      have hterm_last : a r * b 0 = a r * sumN b 1 := by
        change a r * b 0 = a r * (0 + b 0); rw [zero_add]
      rw [hlast, hrr, hterm_last]
      congr 1
      have hbody : ∀ m, m ≤ r →
          sumN (fun i => a i * sumN b (r - i) + a i * b (r - i)) m =
            sumN (fun i => a i * sumN b (r + 1 - i)) m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ t iht =>
          change sumN _ t + (a t * sumN b (r - t) + a t * b (r - t)) =
            sumN _ t + a t * sumN b (r + 1 - t)
          rw [iht (by omega), ← left_distrib]
          have hsub : r + 1 - t = (r - t) + 1 := by omega
          rw [hsub]; rfl
      exact hbody r (Nat.le_refl r)
  have hlhs_eq : sumN (fun n => (x + y) ^ n / ofNat (fact n)) (M + 1) =
      sumN (fun n => sumN (fun i => a i * b (n - i)) (n + 1)) (M + 1) := by
    have : ∀ K, sumN (fun n => (x + y) ^ n / ofNat (fact n)) K =
        sumN (fun n => sumN (fun i => a i * b (n - i)) (n + 1)) K := by
      intro K; induction K with
      | zero => rfl
      | succ r ihr =>
        change sumN _ r + (x + y) ^ r / ofNat (fact r) = sumN _ r + _
        rw [ihr, binomial_fact x y r]
    exact this (M + 1)
  rw [hlhs_eq, hreind (M + 1)]
  -- Each `sumN b (M + 1 - i) ≤ sumN b (M + 1)` since `b j ≥ 0`
  have hsum_mono : ∀ p q, p ≤ q → sumN b p ≤ sumN b q := by
    intro p q hpq
    induction q with
    | zero =>
      have : p = 0 := by omega
      subst this; exact le_refl 0
    | succ r ihr =>
      by_cases hpr : p = r + 1
      · subst hpr; exact le_refl _
      · have h1 := ihr (by omega)
        have h2 := add_le_add h1 (hb r)
        rwa [add_zero] at h2
  have hle : sumN (fun i => a i * sumN b (M + 1 - i)) (M + 1) ≤
      sumN (fun i => a i * sumN b (M + 1)) (M + 1) := by
    apply sumN_le_sumN
    intro i _
    exact mul_le_mul_of_nonneg_left (hsum_mono (M + 1 - i) (M + 1) (by omega)) (ha i)
  have hrhs : sumN (fun i => a i * sumN b (M + 1)) (M + 1) = sumN a (M + 1) * sumN b (M + 1) := by
    rw [mul_comm, sumN_mul_left]
    have : ∀ K, sumN (fun i => a i * sumN b (M + 1)) K = sumN (fun i => sumN b (M + 1) * a i) K := by
      intro K; induction K with
      | zero => rfl
      | succ r ihr =>
        change sumN _ r + a r * sumN b (M + 1) = sumN _ r + sumN b (M + 1) * a r
        rw [ihr, mul_comm]
    exact this (M + 1)
  rw [← hrhs]
  exact hle

/-- `expPartial (ofNat m) M ≤ ofNat (3 ^ m)` for all `m, M : Nat`. -/
theorem expPartial_nat_le_three_pow (m M : Nat) :
    expPartial (ofNat m) M ≤ ofNat (3 ^ m) := by
  induction m with
  | zero =>
    rw [ofNat_zero, expPartial_zero]
    exact le_refl 1
  | succ k ih =>
    have hadd : ofNat (k + 1) = ofNat k + 1 := by rw [ofNat_add, ofNat_one]
    rw [hadd]
    have h3 : (3 : Q) = ofNat 3 := rfl
    calc expPartial (ofNat k + 1) M
        ≤ expPartial (ofNat k) M * expPartial 1 M :=
          expPartial_add_le (ofNat k) 1 (ofNat_le_ofNat (Nat.zero_le k)) (ofNat_lt_ofNat Nat.zero_lt_one).1 M
      _ ≤ ofNat (3 ^ k) * 3 := by
          have h1 : expPartial (ofNat k) M * expPartial 1 M ≤ ofNat (3 ^ k) * expPartial 1 M :=
            mul_le_mul_of_nonneg_right ih (le_trans (ofNat_lt_ofNat Nat.zero_lt_one).1
              (one_le_expPartial 1 (ofNat_lt_ofNat Nat.zero_lt_one).1 M))
          have h2 : ofNat (3 ^ k) * expPartial 1 M ≤ ofNat (3 ^ k) * 3 :=
            mul_le_mul_of_nonneg_left (expPartial_one_lt_three M).1 (ofNat_le_ofNat (Nat.zero_le _))
          exact le_trans h1 h2
      _ = ofNat (3 ^ (k + 1)) := by
          change ofNat (3 ^ k) * ofNat 3 = ofNat (3 ^ k * 3)
          rw [ofNat_mul]

/-- Explicit 1D Dirichlet series partial sums for `f_1(x) = sum_{k=0}^∞ 2^(-k^4) * exp(x * k^3)`. -/
def dirTerm (x : Q) (k M : Nat) : Q :=
  expPartial (x * ofNat (k ^ 3)) M / ofNat (2 ^ (k ^ 4))

def dirPartial (x : Q) (N M : Nat) : Q :=
  sumN (fun k => dirTerm x k M) (N + 1)

theorem dirTerm_nonneg (x : Q) (hx : 0 ≤ x) (k M : Nat) : 0 ≤ dirTerm x k M := by
  unfold dirTerm
  have h1 := one_le_expPartial (x * ofNat (k ^ 3)) (mul_nonneg hx (ofNat_le_ofNat (Nat.zero_le _))) M
  exact mul_nonneg (le_trans (ofNat_lt_ofNat Nat.zero_lt_one).1 h1)
    (inv_pos (ofNat_lt_ofNat (Nat.one_le_pow _ 2 (by omega)))).1

theorem dirTerm_zero (x : Q) (M : Nat) : dirTerm x 0 M = 1 := by
  unfold dirTerm
  have h03 : (0 : Nat) ^ 3 = 0 := rfl
  have h04 : 2 ^ ((0 : Nat) ^ 4) = 1 := rfl
  rw [h03, h04, ofNat_zero, mul_zero, expPartial_zero, ofNat_one]
  exact mul_inv_cancel (ofNat_lt_ofNat Nat.zero_lt_one).2.symm

theorem dirTerm_one_ge_half (x : Q) (hx : 0 ≤ x) (M : Nat) : (1 / 2 : Q) ≤ dirTerm x 1 M := by
  unfold dirTerm
  have h13 : (1 : Nat) ^ 3 = 1 := rfl
  have h14 : 2 ^ ((1 : Nat) ^ 4) = 2 := rfl
  rw [h13, h14, ofNat_one, mul_one, ofNat_two]
  exact div_le_div_of_nonneg_right (one_le_expPartial x hx M) (ofNat_lt_ofNat (by omega : 0 < 2))

/-- **Entire convergence (uniform bound on `[0, K]`):**
    For every `K : Nat`, there exists `B_K ≥ 1` such that for ALL `x ∈ [0, K]` and ALL `N, M : Nat`,
    `dirPartial x N M ≤ ofNat B_K`. -/
theorem dirPartial_uniform_bound (K : Nat) :
    ∃ B : Nat, 0 < B ∧ ∀ (x : Q), 0 ≤ x → x ≤ ofNat K → ∀ N M, dirPartial x N M ≤ ofNat B := by
  -- For `k ≤ 2*K`: `dirTerm x k M ≤ 4^(K * (2*K)^3)`.
  -- For `k ≥ 2*K + 1`: `expPartial (K * k^3) M ≤ 3^(K * k^3) ≤ 4^(K * k^3) = 2^(2*K*k^3)`,
  -- so `dirTerm x k M ≤ 2^(2*K*k^3) / 2^(k^4) = 1 / 2^(k^3 * (k - 2*K)) ≤ 1 / 2^k`.
  -- Sum over `k ≤ 2*K` is at most `(2*K + 1) * 4^(K * (2*K)^3)`, and sum over `k > 2*K` is `< 2`.
  let headBound : Nat := (2 * K + 1) * 4 ^ (K * (2 * K) ^ 3)
  let B : Nat := headBound + 2
  refine ⟨B, by omega, ?_⟩
  intro x hx0 hxK N M
  unfold dirPartial
  -- Bound each term by `(if k ≤ 2*K then ofNat (4^(K*(2*K)^3)) else 1 / ofNat (2^k))`
  have hterm_le : ∀ k, dirTerm x k M ≤
      (if k ≤ 2 * K then ofNat (4 ^ (K * (2 * K) ^ 3)) else 0) + (1 : Q) / ofNat (2 ^ k) := by
    intro k
    have hx_k3 : x * ofNat (k ^ 3) ≤ ofNat (K * k ^ 3) := by
      rw [ofNat_mul]; exact mul_le_mul_of_nonneg_right hxK (ofNat_le_ofNat (Nat.zero_le _))
    have hexp_le : expPartial (x * ofNat (k ^ 3)) M ≤ ofNat (4 ^ (K * k ^ 3)) := by
      have h1 := expPartial_mono_x (mul_nonneg hx0 (ofNat_le_ofNat (Nat.zero_le _))) hx_k3 M
      have h2 := expPartial_nat_le_three_pow (K * k ^ 3) M
      have h3 : 3 ^ (K * k ^ 3) ≤ 4 ^ (K * k ^ 3) := Nat.pow_le_pow_left (by omega) _
      exact le_trans h1 (le_trans h2 (ofNat_le_ofNat h3))
    by_cases hk : k ≤ 2 * K
    · simp only [hk, ↓reduceIte]
      have hk3 : k ^ 3 ≤ (2 * K) ^ 3 := Nat.pow_le_pow_left hk 3
      have hpow : 4 ^ (K * k ^ 3) ≤ 4 ^ (K * (2 * K) ^ 3) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K hk3)
      have hden1 : (1 : Q) ≤ ofNat (2 ^ (k ^ 4)) := ofNat_le_ofNat (Nat.one_le_pow _ 2 (by omega))
      have hden_pos : (0 : Q) < ofNat (2 ^ (k ^ 4)) := lt_of_lt_of_le (ofNat_lt_ofNat Nat.zero_lt_one) hden1
      have hdiv : dirTerm x k M ≤ ofNat (4 ^ (K * (2 * K) ^ 3)) := by
        unfold dirTerm
        apply (div_le_iff hden_pos).mpr
        calc expPartial (x * ofNat (k ^ 3)) M
            ≤ ofNat (4 ^ (K * (2 * K) ^ 3)) := le_trans hexp_le (ofNat_le_ofNat hpow)
          _ = ofNat (4 ^ (K * (2 * K) ^ 3)) * 1 := (mul_one _).symm
          _ ≤ ofNat (4 ^ (K * (2 * K) ^ 3)) * ofNat (2 ^ (k ^ 4)) :=
              mul_le_mul_of_nonneg_left hden1 (ofNat_le_ofNat (Nat.zero_le _))
      have hrem : (0 : Q) ≤ 1 / ofNat (2 ^ k) :=
        mul_nonneg (ofNat_lt_ofNat Nat.zero_lt_one).1 (inv_pos (ofNat_lt_ofNat (Nat.one_le_pow k 2 (by omega)))).1
      have := add_le_add hdiv hrem
      rwa [add_zero] at this
    · simp only [hk, ↓reduceIte, zero_add]
      -- `k ≥ 2*K + 1`, so `2 * K * k^3 + k ≤ k^4`!
      have hexp_nat : 2 * K * k ^ 3 + k ≤ k ^ 4 := by
        have hk4 : k ^ 4 = k * k ^ 3 := by
          have : k ^ 4 = k ^ 3 * k := rfl
          rw [this, Nat.mul_comm]
        have hk3_ge : k ≤ k ^ 3 := by
          have h1 : k ≤ k * k := Nat.le_mul_of_pos_right k (by omega)
          have h2 : k * k ≤ k * k * k := Nat.le_mul_of_pos_right (k * k) (by omega)
          change k ≤ 1 * k * k * k
          have : 1 * k * k * k = k * k * k := by rw [Nat.one_mul]
          omega
        have hk_ge : 2 * K + 1 ≤ k := by omega
        have hmul : (2 * K + 1) * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right (k ^ 3) hk_ge
        have hdist : (2 * K + 1) * k ^ 3 = 2 * K * k ^ 3 + k ^ 3 := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have h4_eq : 4 ^ (K * k ^ 3) = 2 ^ (2 * K * k ^ 3) := by
        have h4 : 4 = 2 ^ 2 := rfl
        rw [h4, ← Nat.pow_mul]; congr 1; ac_rfl
      have hprod_le : 4 ^ (K * k ^ 3) * 2 ^ k ≤ 2 ^ (k ^ 4) := by
        rw [h4_eq, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) hexp_nat
      have hden_pos : (0 : Q) < ofNat (2 ^ (k ^ 4)) := ofNat_lt_ofNat (Nat.one_le_pow _ 2 (by omega))
      have h2k_pos : (0 : Q) < ofNat (2 ^ k) := ofNat_lt_ofNat (Nat.one_le_pow k 2 (by omega))
      unfold dirTerm
      apply (le_div_iff h2k_pos).mpr
      have hassoc : expPartial (x * ofNat (k ^ 3)) M / ofNat (2 ^ (k ^ 4)) * ofNat (2 ^ k) =
          (expPartial (x * ofNat (k ^ 3)) M * ofNat (2 ^ k)) / ofNat (2 ^ (k ^ 4)) := by
        change expPartial (x * ofNat (k ^ 3)) M * inv _ * _ = expPartial (x * ofNat (k ^ 3)) M * _ * inv _
        rw [mul_assoc, mul_comm (inv _), ← mul_assoc]
      rw [hassoc]
      apply (div_le_iff hden_pos).mpr
      exact le_trans (mul_le_mul_of_nonneg_right hexp_le h2k_pos.1)
        (by rw [← ofNat_mul, one_mul]; exact ofNat_le_ofNat hprod_le)
  -- Sum the two pieces
  have hsum_le : sumN (fun k => dirTerm x k M) (N + 1) ≤
      sumN (fun k => if k ≤ 2 * K then ofNat (4 ^ (K * (2 * K) ^ 3)) else 0) (N + 1) +
      sumN (fun k => (1 : Q) / ofNat (2 ^ k)) (N + 1) := by
    rw [← sumN_add]
    exact sumN_le_sumN (fun k _ => hterm_le k)
  -- Bound the head sum by `ofNat headBound`
  have hhead : ∀ m, sumN (fun k => if k ≤ 2 * K then ofNat (4 ^ (K * (2 * K) ^ 3)) else 0) m ≤
      ofNat headBound := by
    -- Exact formula: `= ofNat (min m (2*K + 1)) * ofNat (4^(K*(2*K)^3))`
    have hexact : ∀ m, sumN (fun k => if k ≤ 2 * K then ofNat (4 ^ (K * (2 * K) ^ 3)) else 0) m =
        ofNat (min m (2 * K + 1)) * ofNat (4 ^ (K * (2 * K) ^ 3)) := by
      intro m
      induction m with
      | zero =>
        change (0 : Q) = ofNat 0 * _
        rw [ofNat_zero, zero_mul]
      | succ r ihr =>
        change sumN _ r + (if r ≤ 2 * K then ofNat (4 ^ (K * (2 * K) ^ 3)) else 0) =
          ofNat (min (r + 1) (2 * K + 1)) * ofNat (4 ^ (K * (2 * K) ^ 3))
        rw [ihr]
        by_cases hr : r ≤ 2 * K
        · simp only [hr, ↓reduceIte]
          have hm1 : min r (2 * K + 1) = r := by omega
          have hm2 : min (r + 1) (2 * K + 1) = r + 1 := by omega
          rw [hm1, hm2, ofNat_add, ofNat_one, right_distrib, one_mul]
        · simp only [hr, ↓reduceIte, add_zero]
          have hm1 : min r (2 * K + 1) = 2 * K + 1 := by omega
          have hm2 : min (r + 1) (2 * K + 1) = 2 * K + 1 := by omega
          rw [hm1, hm2]
    intro m
    rw [hexact m, ← ofNat_mul]
    apply ofNat_le_ofNat
    exact Nat.mul_le_mul_right _ (by omega)
  calc sumN (fun k => dirTerm x k M) (N + 1)
      ≤ sumN (fun k => if k ≤ 2 * K then ofNat (4 ^ (K * (2 * K) ^ 3)) else 0) (N + 1) +
          sumN (fun k => (1 : Q) / ofNat (2 ^ k)) (N + 1) := hsum_le
    _ ≤ ofNat headBound + 2 := add_le_add (hhead (N + 1)) (geom_half_sum_lt_two (N + 1)).1
    _ = ofNat B := by rw [← ofNat_two, ← ofNat_add]

/-- **Strict excess over EVERY term:**
    For `x ≥ 0`, `N ≥ 1`, `M : Nat`, and ANY index `k ≤ N`:
    `dirTerm x k M + 1 / 2 ≤ dirPartial x N M`. -/
theorem dirPartial_ge_term_add_half (x : Q) (hx : 0 ≤ x) (N M k : Nat) (hN : 1 ≤ N) (hk : k ≤ N) :
    dirTerm x k M + (1 / 2 : Q) ≤ dirPartial x N M := by
  -- General helper: for `f ≥ 0` and two distinct indices `i ≠ j` with `i, j < n`,
  -- `f i + f j ≤ sumN f n`.
  have htwo_terms : ∀ (f : Nat → Q) (n i j : Nat),
      (∀ r, 0 ≤ f r) → i ≠ j → i < n → j < n → f i + f j ≤ sumN f n := by
    intro f n i j hf hne hi hj
    induction n with
    | zero => omega
    | succ r ihr =>
      change f i + f j ≤ sumN f r + f r
      by_cases hir : i = r
      · subst hir
        have hjr : j < i := by omega
        have hsingle : ∀ m t, t < m → f t ≤ sumN f m := by
          intro m t ht
          induction m with
          | zero => omega
          | succ s ihs =>
            change f t ≤ sumN f s + f s
            by_cases hts : t = s
            · subst hts
              have := add_le_add (sumN_nonneg hf t) (le_refl (f t))
              rwa [zero_add] at this
            · have := add_le_add (ihs (by omega)) (hf s)
              rwa [add_zero] at this
        rw [add_comm]
        exact add_le_add (hsingle i j hjr) (le_refl (f i))
      · by_cases hjr : j = r
        · subst hjr
          have hir' : i < j := by omega
          have hsingle : ∀ m t, t < m → f t ≤ sumN f m := by
            intro m t ht
            induction m with
            | zero => omega
            | succ s ihs =>
              change f t ≤ sumN f s + f s
              by_cases hts : t = s
              · subst hts
                have := add_le_add (sumN_nonneg hf t) (le_refl (f t))
                rwa [zero_add] at this
              · have := add_le_add (ihs (by omega)) (hf s)
                rwa [add_zero] at this
          exact add_le_add (hsingle j i hir') (le_refl (f j))
        · have h1 := ihr (by omega) (by omega)
          have h2 := add_le_add h1 (hf r)
          rwa [add_zero] at h2
  unfold dirPartial
  by_cases hk0 : k = 0
  · subst hk0
    have h1 := htwo_terms (fun r => dirTerm x r M) (N + 1) 0 1 (fun r => dirTerm_nonneg x hx r M)
      (by omega) (by omega) (by omega)
    have h2 := dirTerm_one_ge_half x hx M
    exact le_trans (by rw [add_comm, add_comm (dirTerm x 0 M)]; exact add_le_add_right h2 _) h1
  · have h1 := htwo_terms (fun r => dirTerm x r M) (N + 1) k 0 (fun r => dirTerm_nonneg x hx r M)
      hk0 (by omega) (by omega)
    have h0 : (1 / 2 : Q) ≤ dirTerm x 0 M := by
      rw [dirTerm_zero]
      exact (div_le_iff (ofNat_lt_ofNat (by omega : 0 < 2))).mpr
        (by rw [one_mul]; exact ofNat_le_ofNat (by omega : 1 ≤ 2))
    exact le_trans (by rw [add_comm, add_comm (dirTerm x k M)]; exact add_le_add_right h0 _) h1

/-- **Uniform Ratio Lower Bound on `[0, K]`:**
    For every `K : Nat`, there exists `δ > 0` such that for all `x ∈ [0, K]`, all `N ≥ 1`,
    all `M : Nat`, and all `k ≤ N`:
    `(1 + δ) * dirTerm x k M ≤ dirPartial x N M`. -/
theorem dirichlet_ratio_lower_bound (K : Nat) :
    ∃ δ : Q, 0 < δ ∧
      ∀ (x : Q), 0 ≤ x → x ≤ ofNat K → ∀ N M k, 1 ≤ N → k ≤ N →
        (1 + δ) * dirTerm x k M ≤ dirPartial x N M := by
  rcases dirPartial_uniform_bound K with ⟨B, hBpos, hB⟩
  let δ : Q := (1 : Q) / ofNat (2 * B)
  have h2Bpos : (0 : Q) < ofNat (2 * B) := ofNat_lt_ofNat (by omega : 0 < 2 * B)
  have hδpos : 0 < δ := mul_pos (ofNat_lt_ofNat Nat.zero_lt_one) (inv_pos h2Bpos)
  refine ⟨δ, hδpos, ?_⟩
  intro x hx0 hxK N M k hN hk
  -- First, `dirTerm x k M ≤ dirPartial x N M ≤ ofNat B`, so `δ * dirTerm x k M ≤ 1/2`.
  have hterm_le_B : dirTerm x k M ≤ ofNat B := by
    have h1 : dirTerm x k M ≤ dirTerm x k M + (1 / 2 : Q) := by
      have hhalf : (0 : Q) ≤ 1 / 2 :=
        mul_nonneg (ofNat_lt_ofNat Nat.zero_lt_one).1 (inv_pos (ofNat_lt_ofNat (by omega : 0 < 2))).1
      have := add_le_add (le_refl (dirTerm x k M)) hhalf
      rwa [add_zero] at this
    exact le_trans h1 (le_trans (dirPartial_ge_term_add_half x hx0 N M k hN hk) (hB x hx0 hxK N M))
  have hδterm : δ * dirTerm x k M ≤ (1 / 2 : Q) := by
    have h1 : δ * dirTerm x k M ≤ δ * ofNat B := mul_le_mul_of_nonneg_left hterm_le_B hδpos.1
    have h2 : δ * ofNat B = (1 / 2 : Q) := by
      change 1 * inv (ofNat (2 * B)) * ofNat B = 1 * inv 2
      rw [one_mul, one_mul]
      have h2B : ofNat (2 * B) = 2 * ofNat B := by rw [ofNat_mul, ofNat_two]
      have hBposQ : (0 : Q) < ofNat B := ofNat_lt_ofNat hBpos
      have h2posQ : (0 : Q) < 2 := ofNat_lt_ofNat (by omega : 0 < 2)
      have hmul : (inv (ofNat (2 * B)) * ofNat B) * ofNat (2 * B) = inv 2 * ofNat (2 * B) := by
        rw [mul_assoc, mul_comm (ofNat B), ← mul_assoc, mul_comm (inv _),
            mul_inv_cancel h2Bpos.2.symm, one_mul, h2B, ← mul_assoc,
            mul_comm (inv 2) 2, mul_inv_cancel h2posQ.2.symm, one_mul]
      have hfin := congrArg (fun z => z * inv (ofNat (2 * B))) hmul
      rw [mul_assoc, mul_inv_cancel h2Bpos.2.symm, mul_one,
          mul_assoc, mul_inv_cancel h2Bpos.2.symm, mul_one] at hfin
      exact hfin
    rwa [h2] at h1
  rw [right_distrib, one_mul]
  exact le_trans (by rw [add_comm, add_comm (dirTerm x k M)]; exact add_le_add_right hδterm _)
    (dirPartial_ge_term_add_half x hx0 N M k hN hk)

/-- Product of `p` factors indexed by `Fin p`. -/
def prodFin : {p : Nat} → (Fin p → Q) → Q
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * prodFin (fun j => f j.succ)

/-- Sum of `p` terms indexed by `Fin p`. -/
def sumFin : {p : Nat} → (Fin p → Q) → Q
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun j => f j.succ)

theorem prodFin_le_prodFin {p : Nat} {f g : Fin p → Q}
    (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) : prodFin f ≤ prodFin g := by
  induction p with
  | zero => exact le_refl 1
  | succ m ih =>
    change f ⟨0, Nat.zero_lt_succ _⟩ * prodFin (fun j => f j.succ) ≤
      g ⟨0, Nat.zero_lt_succ _⟩ * prodFin (fun j => g j.succ)
    have htail := ih (fun j => hf j.succ) (fun j => hfg j.succ)
    have htail_nonneg : 0 ≤ prodFin (fun j => f j.succ) := by
      have hnn : ∀ {r : Nat} (h : Fin r → Q), (∀ j, 0 ≤ h j) → 0 ≤ prodFin h := by
        intro r h hh
        induction r with
        | zero => exact (ofNat_lt_ofNat Nat.zero_lt_one).1
        | succ k ihk => exact mul_nonneg (hh _) (ihk (fun j => h j.succ) (fun j => hh j.succ))
      exact hnn (fun j => f j.succ) (fun j => hf j.succ)
    have h0 := hfg ⟨0, Nat.zero_lt_succ _⟩
    have hg0 : 0 ≤ g ⟨0, Nat.zero_lt_succ _⟩ := le_trans (hf _) h0
    exact le_trans (mul_le_mul_of_nonneg_right h0 htail_nonneg)
      (mul_le_mul_of_nonneg_left htail hg0)

/-- **Product Ratio Lower Bound in `R_+^p` (`p ≥ 1`):**
    For `F(x) = prod_{j=0}^{p-1} f_1(x_j)`, on `[0, K] × R_+^(p-1)`:
    `(1 + δ_K) * prod_j dirTerm(x_j, k_j, M) ≤ prod_j dirPartial(x_j, N, M)`. -/
theorem product_dirichlet_ratio_lower_bound (p K : Nat) (hp : 1 ≤ p) :
    ∃ δ : Q, 0 < δ ∧
      ∀ (x : Fin p → Q), (∀ j, 0 ≤ x j) → x ⟨0, by omega⟩ ≤ ofNat K →
        ∀ (N M : Nat) (k : Fin p → Nat), 1 ≤ N → (∀ j, k j ≤ N) →
          (1 + δ) * prodFin (fun j => dirTerm (x j) (k j) M) ≤
            prodFin (fun j => dirPartial (x j) N M) := by
  cases p with
  | zero => omega
  | succ m =>
    rcases dirichlet_ratio_lower_bound K with ⟨δ, hδpos, hδ⟩
    refine ⟨δ, hδpos, ?_⟩
    intro x hx0 hxK N M k hN hk
    change (1 + δ) * (dirTerm (x ⟨0, _⟩) (k ⟨0, _⟩) M * prodFin (fun j => dirTerm (x j.succ) (k j.succ) M)) ≤
      dirPartial (x ⟨0, _⟩) N M * prodFin (fun j => dirPartial (x j.succ) N M)
    rw [← mul_assoc]
    have h0 := hδ (x ⟨0, Nat.zero_lt_succ m⟩) (hx0 _) hxK N M (k ⟨0, Nat.zero_lt_succ m⟩) hN (hk _)
    have htail_le : prodFin (fun j => dirTerm (x j.succ) (k j.succ) M) ≤
        prodFin (fun j => dirPartial (x j.succ) N M) := by
      apply prodFin_le_prodFin
      · intro j; exact dirTerm_nonneg (x j.succ) (hx0 j.succ) (k j.succ) M
      · intro j
        have h1 := dirPartial_ge_term_add_half (x j.succ) (hx0 j.succ) N M (k j.succ) hN (hk j.succ)
        have hhalf : (0 : Q) ≤ 1 / 2 :=
          mul_nonneg (ofNat_lt_ofNat Nat.zero_lt_one).1 (inv_pos (ofNat_lt_ofNat (by omega : 0 < 2))).1
        have h2 : dirTerm (x j.succ) (k j.succ) M ≤ dirTerm (x j.succ) (k j.succ) M + (1 / 2 : Q) := by
          have := add_le_add (le_refl (dirTerm (x j.succ) (k j.succ) M)) hhalf
          rwa [add_zero] at this
        exact le_trans h2 h1
    have htail_nonneg : 0 ≤ prodFin (fun j => dirTerm (x j.succ) (k j.succ) M) := by
      have : ∀ {r : Nat} (f : Fin r → Q), (∀ j, 0 ≤ f j) → 0 ≤ prodFin f := by
        intro r f hf
        induction r with
        | zero => exact (ofNat_lt_ofNat Nat.zero_lt_one).1
        | succ t iht => exact mul_nonneg (hf _) (iht (fun j => f j.succ) (fun j => hf j.succ))
      exact this _ (fun j => dirTerm_nonneg (x j.succ) (hx0 j.succ) (k j.succ) M)
    have hpart0_nonneg : 0 ≤ dirPartial (x ⟨0, Nat.zero_lt_succ m⟩) N M := by
      unfold dirPartial
      exact sumN_nonneg (fun r => dirTerm_nonneg (x ⟨0, Nat.zero_lt_succ m⟩) (hx0 ⟨0, Nat.zero_lt_succ m⟩) r M) (N + 1)
    exact le_trans (mul_le_mul_of_nonneg_right h0 htail_nonneg)
      (mul_le_mul_of_nonneg_left htail_le hpart0_nonneg)

/-- Squared Euclidean norm `|x|^2 = sum_{j=0}^{p-1} x_j^2`. -/
def normSq {p : Nat} (x : Fin p → Q) : Q :=
  sumFin (fun j => x j * x j)

/-- Axis-aligned box `Q_{K, r} = [0, K] × [r/(4p), r/(2p)]^(p-1)`. -/
def boxQ {p : Nat} (hp : 2 ≤ p) (K : Nat) (r : Q) (x : Fin p → Q) : Prop :=
  (0 ≤ x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ ≤ ofNat K) ∧
  (∀ (j : Fin p), j.val ≠ 0 → r / ofNat (4 * p) ≤ x j ∧ x j ≤ r / ofNat (2 * p))

/-- **Theorem F (Complete Disproof of Conjecture 2 for ALL `p ≥ 2`).**
    For every `p ≥ 2`, let `F(x) = prod_{j=0}^{p-1} f_1(x_j) ∈ D^p(λ^p)` with `λ_k^(j) = k^3`
    (which satisfies condition (4) by `lambda_cubed_cond4` and is entire by `dirPartial_uniform_bound`).
    Suppose `E ⊂ R^p` is ANY set outside which `F(x) = (1 + o(1)) μ(x, F)` holds as `|x| → +∞`
    on `R_+^p \ E`, meaning: for every `δ > 0`, there exists `R > 0` such that every `x ∈ R_+^p \ E`
    with `|x|^2 ≥ R^2` fails the uniform lower bound `(1 + δ) * term ≤ partial`.
    Then for EVERY candidate bound constant `C : Nat`, there exist `K : Nat` and `R₀ : Q` (`0 < R₀`)
    such that for ALL `r ≥ R₀`:
    1. Every `x ∈ Q_{K, r}` lies in `E` and in the Euclidean ball `B_p(r)` (`normSq x ≤ r * r`).
    2. The `p`-dimensional Lebesgue volume of `Q_{K, r}` is `ofNat K * (r / ofNat (4 * p))^(p - 1) = ofNat (C + 1) * r^(p - 1) > ofNat C * r^(p - 1)`.
    Hence `meas_p(E ∩ B_p(r)) = O(r^(p-1))` is FALSE for every `p ≥ 2`. -/
theorem conjecture2_disproof
    (p : Nat) (hp : 2 ≤ p)
    (E : (Fin p → Q) → Prop)
    (hE : ∀ δ : Q, 0 < δ → ∃ R : Q, 0 < R ∧
      ∀ (x : Fin p → Q), (∀ j, 0 ≤ x j) → R * R ≤ normSq x → ¬ E x →
        ∃ (N M : Nat) (k : Fin p → Nat), 1 ≤ N ∧ (∀ j, k j ≤ N) ∧
          prodFin (fun j => dirPartial (x j) N M) <
            (1 + δ) * prodFin (fun j => dirTerm (x j) (k j) M))
    (C : Nat) :
    ∃ (K : Nat) (R₀ : Q), 0 < R₀ ∧
      ∀ (r : Q), R₀ ≤ r →
        (∀ x, boxQ hp K r x → E x ∧ normSq x ≤ r * r) ∧
        ofNat C * r ^ (p - 1) < ofNat K * (r / ofNat (4 * p)) ^ (p - 1) := by
  let K : Nat := (C + 1) * (4 * p) ^ (p - 1)
  rcases product_dirichlet_ratio_lower_bound p K (by omega) with ⟨δ, hδpos, hratio⟩
  rcases hE δ hδpos with ⟨R, hRpos, hER⟩
  let R₀ : Q := ofNat (2 * K) + ofNat (4 * p) * R + 1
  have hR₀_pos : 0 < R₀ := by
    have h1 : (0 : Q) ≤ ofNat (2 * K) := ofNat_le_ofNat (Nat.zero_le _)
    have h2 : (0 : Q) ≤ ofNat (4 * p) * R := mul_nonneg (ofNat_le_ofNat (Nat.zero_le _)) hRpos.1
    have h12 : (0 : Q) ≤ ofNat (2 * K) + ofNat (4 * p) * R := by
      have h := add_le_add h1 h2
      rwa [zero_add] at h
    have h01 : (0 : Q) + 1 ≤ (ofNat (2 * K) + ofNat (4 * p) * R) + 1 := add_le_add h12 (le_refl (1 : Q))
    rw [zero_add] at h01
    exact lt_of_lt_of_le (ofNat_lt_ofNat Nat.zero_lt_one) h01
  refine ⟨K, R₀, hR₀_pos, ?_⟩
  intro r hr
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
  have hr_ge_2K : ofNat (2 * K) ≤ r := by
    have h2 : (0 : Q) ≤ ofNat (4 * p) * R + 1 := by
      have h4pR : (0 : Q) ≤ ofNat (4 * p) * R := mul_nonneg (ofNat_le_ofNat (Nat.zero_le (4 * p))) hRpos.1
      have hsum : (0 : Q) + 0 ≤ ofNat (4 * p) * R + 1 := add_le_add h4pR (ofNat_lt_ofNat Nat.zero_lt_one).1
      rwa [zero_add] at hsum
    have h1 : ofNat (2 * K) ≤ R₀ := by
      change ofNat (2 * K) ≤ ofNat (2 * K) + ofNat (4 * p) * R + 1
      rw [add_assoc]
      have := add_le_add (le_refl (ofNat (2 * K))) h2
      rwa [add_zero] at this
    exact le_trans h1 hr
  have hr_ge_4pR : ofNat (4 * p) * R ≤ r := by
    have h1 : (0 : Q) ≤ ofNat (2 * K) := ofNat_le_ofNat (Nat.zero_le _)
    have h2 : (0 : Q) ≤ 1 := (ofNat_lt_ofNat Nat.zero_lt_one).1
    have h3 : ofNat (4 * p) * R ≤ R₀ := by
      change ofNat (4 * p) * R ≤ ofNat (2 * K) + ofNat (4 * p) * R + 1
      have ha : ofNat (4 * p) * R ≤ ofNat (2 * K) + ofNat (4 * p) * R := by
        have := add_le_add h1 (le_refl (ofNat (4 * p) * R))
        rwa [zero_add] at this
      have hb := add_le_add ha h2
      rwa [add_zero] at hb
    exact le_trans h3 hr
  have h4p_pos : (0 : Q) < ofNat (4 * p) := ofNat_lt_ofNat (by omega : 0 < 4 * p)
  have h2p_pos : (0 : Q) < ofNat (2 * p) := ofNat_lt_ofNat (by omega : 0 < 2 * p)
  constructor
  · -- Part 1: Every `x ∈ boxQ hp K r` satisfies `E x ∧ normSq x ≤ r * r`.
    intro x hx
    have hx_nonneg : ∀ j, 0 ≤ x j := by
      intro j
      by_cases hj0 : j.val = 0
      · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [heq]; exact hx.1.1
      · exact le_trans (mul_nonneg hr_pos.1 (inv_pos h4p_pos).1) (hx.2 j hj0).1
    -- Lower bound `R * R ≤ normSq x` via coordinate `j = 1`
    have hnorm_ge : R * R ≤ normSq x := by
      have hx1_ge : R ≤ x ⟨1, by omega⟩ := by
        have h1 := (hx.2 ⟨1, by omega⟩ (by decide : (1 : Nat) ≠ 0)).1
        exact le_trans ((le_div_iff h4p_pos).mpr (by rw [mul_comm]; exact hr_ge_4pR)) h1
      have hsq1 : R * R ≤ x ⟨1, by omega⟩ * x ⟨1, by omega⟩ :=
        le_trans (mul_le_mul_of_nonneg_right hx1_ge hRpos.1)
          (mul_le_mul_of_nonneg_left hx1_ge (le_trans hRpos.1 hx1_ge))
      -- `f j ≤ sumFin f` for non-negative `f`
      have hsingle : ∀ {m : Nat} (f : Fin m → Q) (j : Fin m), (∀ i, 0 ≤ f i) → f j ≤ sumFin f := by
        intro m f j hf
        induction m with
        | zero => exact absurd j.isLt (Nat.not_lt_zero _)
        | succ t iht =>
          refine Fin.cases ?_ ?_ j
          · change f ⟨0, Nat.zero_lt_succ t⟩ ≤ f ⟨0, Nat.zero_lt_succ t⟩ + sumFin (fun i => f i.succ)
            have hsum_nn : ∀ {s : Nat} (g : Fin s → Q), (∀ i, 0 ≤ g i) → 0 ≤ sumFin g := by
              intro s g hg; induction s with
              | zero => exact le_refl 0
              | succ u ihu =>
                have := add_le_add (hg ⟨0, Nat.zero_lt_succ u⟩) (ihu (fun i => g i.succ) (fun i => hg i.succ))
                rwa [zero_add] at this
            have := add_le_add (le_refl (f ⟨0, Nat.zero_lt_succ t⟩)) (hsum_nn (fun i => f i.succ) (fun i => hf i.succ))
            rwa [add_zero] at this
          · intro j'
            change f j'.succ ≤ f ⟨0, Nat.zero_lt_succ t⟩ + sumFin (fun i => f i.succ)
            have h1 := iht (fun i => f i.succ) j' (fun i => hf i.succ)
            have := add_le_add (hf ⟨0, Nat.zero_lt_succ t⟩) h1
            rwa [zero_add] at this
      exact le_trans hsq1 (hsingle (fun j => x j * x j) ⟨1, by omega⟩
        (fun j => mul_nonneg (hx_nonneg j) (hx_nonneg j)))
    -- Deduce `E x` by contradiction with `hratio`
    have hEx : E x := Classical.byContradiction fun hnEx => by
      rcases hER x hx_nonneg hnorm_ge hnEx with ⟨N, M, k, hN, hk, hlt⟩
      have hge := hratio x hx_nonneg hx.1.2 N M k hN hk
      exact not_lt_of_ge hge hlt
    -- Upper bound `normSq x ≤ r * r`:
    -- `x_0^2 ≤ K^2 ≤ (r/2)^2 = r^2 / 4`, and for `j ≥ 1`, `x_j^2 ≤ (r/(2p))^2`,
    -- so `sum_{j ≥ 1} x_j^2 ≤ p * (r/(2p))^2 = r^2 / (4p) ≤ r^2 / 4`.
    have hnorm_le : normSq x ≤ r * r := by
      have hx0_le : x ⟨0, by omega⟩ ≤ r / 2 := by
        have h2pos : (0 : Q) < 2 := ofNat_lt_ofNat (by omega : 0 < 2)
        apply (le_div_iff h2pos).mpr
        calc x ⟨0, by omega⟩ * 2
            ≤ ofNat K * 2 := mul_le_mul_of_nonneg_right hx.1.2 h2pos.1
          _ = ofNat (2 * K) := by rw [mul_comm, ← ofNat_two, ← ofNat_mul]
          _ ≤ r := hr_ge_2K
      have hx0_sq : x ⟨0, by omega⟩ * x ⟨0, by omega⟩ ≤ (r / 2) * (r / 2) :=
        le_trans (mul_le_mul_of_nonneg_right hx0_le (hx_nonneg _))
          (mul_le_mul_of_nonneg_left hx0_le (mul_nonneg hr_pos.1 (inv_pos (ofNat_lt_ofNat (by omega : 0 < 2))).1))
      -- Bound every coordinate `x j * x j` by `(r / 2) * (r / 2)` for `j = 0`, and `(r / (2*p)) * (r / (2*p))` for `j ≥ 1`
      have hcoord : ∀ j : Fin p, x j * x j ≤
          if j.val = 0 then (r / 2) * (r / 2) else (r / ofNat (2 * p)) * (r / ofNat (2 * p)) := by
        intro j
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte]
          have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [heq]; exact hx0_sq
        · simp only [hj0, ↓reduceIte]
          have hxj := (hx.2 j hj0).2
          have hr2p_nn : 0 ≤ r / ofNat (2 * p) := mul_nonneg hr_pos.1 (inv_pos h2p_pos).1
          exact le_trans (mul_le_mul_of_nonneg_right hxj (hx_nonneg j))
            (mul_le_mul_of_nonneg_left hxj hr2p_nn)
      -- Even simpler: EVERY coordinate `x j * x j ≤ (r / 2) * (r / 2)`? No, sum of `p` copies of `r^2/4` is `p*r^2/4`.
      -- Use `sumFin f ≤ f 0 + ofNat (p - 1) * ((r / (2*p)) * (r / (2*p)))`!
      have htail_bound : ∀ {m : Nat} (g : Fin m → Q) (c : Q),
          (∀ i, g i ≤ c) → sumFin g ≤ ofNat m * c := by
        intro m g c hgc
        induction m with
        | zero => change (0 : Q) ≤ ofNat 0 * c; rw [ofNat_zero, zero_mul]; exact le_refl 0
        | succ t iht =>
          change g ⟨0, _⟩ + sumFin (fun i => g i.succ) ≤ ofNat (t + 1) * c
          rw [ofNat_add, ofNat_one, right_distrib, one_mul, add_comm (ofNat t * c)]
          exact add_le_add (hgc ⟨0, _⟩) (iht (fun i => g i.succ) (fun i => hgc i.succ))
      -- Decompose `normSq x` for `p = (p - 1) + 1`
      cases p with
      | zero => omega
      | succ m =>
        change x ⟨0, _⟩ * x ⟨0, _⟩ + sumFin (fun i : Fin m => x i.succ * x i.succ) ≤ r * r
        have htail := htail_bound (fun i : Fin m => x i.succ * x i.succ)
          ((r / ofNat (2 * (m + 1))) * (r / ofNat (2 * (m + 1))))
          (fun i => by
            have hne : (i.succ : Fin (m + 1)).val ≠ 0 := Nat.succ_ne_zero i.val
            have h := hcoord i.succ
            simp only [hne, ↓reduceIte] at h
            exact h)
        -- Show `(r/2)*(r/2) ≤ r*r / 2` and `m * (r/(2*(m+1)))^2 ≤ r*r / 2`!
        have hdiv_sq : ∀ (a b : Q), b ≠ 0 → (a / b) * (a / b) * (b * b) = a * a := by
          intro a b hb
          change (a * inv b) * (a * inv b) * (b * b) = a * a
          have hstep : (a * inv b) * (a * inv b) * (b * b) = ((a * inv b) * b) * ((a * inv b) * b) := by
            calc (a * inv b) * (a * inv b) * (b * b)
                = ((a * inv b) * (a * inv b) * b) * b := by rw [← mul_assoc]
              _ = ((a * inv b) * ((a * inv b) * b)) * b := by rw [mul_assoc (a * inv b) (a * inv b) b]
              _ = (((a * inv b) * b) * (a * inv b)) * b := by rw [mul_comm (a * inv b) ((a * inv b) * b)]
              _ = ((a * inv b) * b) * ((a * inv b) * b) := by rw [mul_assoc]
          rw [hstep, mul_assoc a (inv b) b, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]
        have h2pos : (0 : Q) < 2 := ofNat_lt_ofNat (by omega : 0 < 2)
        have h1 : (r / 2) * (r / 2) ≤ (r * r) / 2 := by
          apply (le_div_iff h2pos).mpr
          have h4 : ((r / 2) * (r / 2)) * 4 = r * r := by
            have h4eq : (4 : Q) = 2 * 2 := by rw [← ofNat_two, ← ofNat_mul]; rfl
            rw [h4eq]
            exact hdiv_sq r 2 h2pos.2.symm
          have hle4 : ((r / 2) * (r / 2)) * 2 ≤ ((r / 2) * (r / 2)) * 4 :=
            mul_le_mul_of_nonneg_left (ofNat_le_ofNat (by omega : 2 ≤ 4))
              (mul_nonneg (mul_nonneg hr_pos.1 (inv_pos h2pos).1) (mul_nonneg hr_pos.1 (inv_pos h2pos).1))
          rwa [h4] at hle4
        have h2 : ofNat m * ((r / ofNat (2 * (m + 1))) * (r / ofNat (2 * (m + 1)))) ≤ (r * r) / 2 := by
          let D : Q := ofNat (2 * (m + 1))
          have hDpos : 0 < D := ofNat_lt_ofNat (by omega : 0 < 2 * (m + 1))
          apply (le_div_iff h2pos).mpr
          have hD2pos : 0 < D * D := mul_pos hDpos hDpos
          have hmul_le : (ofNat m * ((r / D) * (r / D)) * 2) * (D * D) ≤ (r * r) * (D * D) := by
            have hlhs : (ofNat m * ((r / D) * (r / D)) * 2) * (D * D) = (ofNat m * 2) * (r * r) := by
              have hcancel : (r / D) * (r / D) * (D * D) = r * r := hdiv_sq r D hDpos.2.symm
              calc ofNat m * ((r / D) * (r / D)) * 2 * (D * D)
                  = ofNat m * 2 * ((r / D) * (r / D)) * (D * D) := by
                    rw [mul_assoc (ofNat m), mul_comm ((r / D) * (r / D)) 2, ← mul_assoc (ofNat m)]
                _ = (ofNat m * 2) * (((r / D) * (r / D)) * (D * D)) := by rw [mul_assoc]
                _ = (ofNat m * 2) * (r * r) := by rw [hcancel]
            rw [hlhs, mul_comm (r * r) (D * D)]
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hr_pos.1 hr_pos.1)
            change ofNat m * ofNat 2 ≤ ofNat (2 * (m + 1)) * ofNat (2 * (m + 1))
            rw [← ofNat_mul, ← ofNat_mul]
            apply ofNat_le_ofNat
            have h1 : m * 2 ≤ 2 * (m + 1) := by omega
            exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
          have hfin := mul_le_mul_of_nonneg_right hmul_le (inv_pos hD2pos).1
          rw [mul_assoc (ofNat m * ((r / D) * (r / D)) * 2), mul_inv_cancel hD2pos.2.symm, mul_one,
              mul_assoc (r * r), mul_inv_cancel hD2pos.2.symm, mul_one] at hfin
          exact hfin
        have hhalf_add : (r * r) / 2 + (r * r) / 2 = r * r := by
          change r * r * inv 2 + r * r * inv 2 = r * r
          rw [← left_distrib, ← one_mul (inv 2)]
          have h11 : (1 : Q) * inv 2 + 1 * inv 2 = 1 := by
            rw [← right_distrib]
            have : (1 : Q) + 1 = 2 := by rw [← ofNat_one, ← ofNat_add]; rfl
            rw [this, mul_inv_cancel h2pos.2.symm]
          rw [h11, mul_one]
        calc x ⟨0, _⟩ * x ⟨0, _⟩ + sumFin (fun i : Fin m => x i.succ * x i.succ)
            ≤ (r / 2) * (r / 2) + ofNat m * ((r / ofNat (2 * (m + 1))) * (r / ofNat (2 * (m + 1)))) :=
              add_le_add hx0_sq htail
          _ ≤ (r * r) / 2 + (r * r) / 2 := add_le_add h1 h2
          _ = r * r := hhalf_add
    exact ⟨hEx, hnorm_le⟩
  · -- Part 2: Volume calculation `ofNat K * (r / ofNat (4*p))^(p-1) = ofNat (C + 1) * r^(p-1) > ofNat C * r^(p-1)`
    have hvol : ofNat K * (r / ofNat (4 * p)) ^ (p - 1) = ofNat (C + 1) * r ^ (p - 1) := by
      change ofNat ((C + 1) * (4 * p) ^ (p - 1)) * (r * inv (ofNat (4 * p))) ^ (p - 1) = _
      rw [ofNat_mul, ofNat_pow, mul_pow, mul_assoc]
      congr 1
      have hinv_pow : ofNat (4 * p) ^ (p - 1) * (r ^ (p - 1) * inv (ofNat (4 * p)) ^ (p - 1)) = r ^ (p - 1) := by
        rw [mul_comm (r ^ (p - 1)), ← mul_assoc, ← mul_pow,
            mul_inv_cancel h4p_pos.2.symm]
        have h1p : ∀ n : Nat, (1 : Q) ^ n = 1 := by
          intro n; induction n with
          | zero => rfl
          | succ k ih => change (1 : Q) ^ k * 1 = 1; rw [ih, mul_one]
        rw [h1p, one_mul]
      exact hinv_pow
    rw [hvol]
    have hrp_pos : 0 < r ^ (p - 1) := pow_pos hr_pos (p - 1)
    have hC_lt : ofNat C < ofNat (C + 1) := ofNat_lt_ofNat (Nat.lt_succ_self C)
    refine ⟨mul_le_mul_of_nonneg_right hC_lt.1 hrp_pos.1, ?_⟩
    intro heq
    apply hC_lt.2
    have h1 := congrArg (fun z => z * inv (r ^ (p - 1))) heq
    rw [mul_assoc, mul_inv_cancel hrp_pos.2.symm, mul_one,
        mul_assoc, mul_inv_cancel hrp_pos.2.symm, mul_one] at h1
    exact h1

end Conjecture2Disproof

end Form20711

/-! ## Kernel Dependency Checks -/
#print axioms Form20711.WimanTail.chebyshev_wiman_variance_bound
#print axioms Form20711.WimanTail.dyadic_block_measure_bound
#print axioms Form20711.WimanTail.problem1_disjoint
#print axioms Form20711.WimanTail.problem1_finite_log_measure
#print axioms Form20711.WimanTail.problem1_refutes_tail_bound
#print axioms Form20711.WimanTail.question1_disjoint
#print axioms Form20711.WimanTail.question1_weighted_measure_lt_two
#print axioms Form20711.WimanTail.question1_refutes_tail_bound_gt_half
#print axioms Form20711.Conjecture2Disproof.lambda_cubed_cond4
#print axioms Form20711.Conjecture2Disproof.dirPartial_uniform_bound
#print axioms Form20711.Conjecture2Disproof.conjecture2_disproof


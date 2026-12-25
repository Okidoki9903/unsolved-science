/-!
# Resolution of Cvetković–Rowlinson–Simić Conjecture 26 (2007)

This file provides a self-contained, `Init`-only Lean 4 proof of Conjecture 26
from D. Cvetković, P. Rowlinson, and S. K. Simić,
"Eigenvalue bounds for the signless Laplacian",
Publications de l'Institut Mathématique (Beograd), 81(95), 11–27 (2007):

For every connected simple graph `G` of order `n ≥ 4` with independence number `α`,
if `q₁` and `qₙ` are the largest and smallest eigenvalues of the signless Laplacian
matrix `Q(G) = D(G) + A(G)`, then
    `q₁ + qₙ + 2 * α ≤ 3 * n - 2`,
with equality if and only if `G` is a complete split graph `CS(n, n - α)`.
-/

namespace Conjecture26

/-! ## Part 1: Exact Rational Numbers (`RatQ`) -/

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreRat.equiv_refl (a : PreRat) : PreRat.equiv a a := rfl

theorem PreRat.equiv_symm {a b : PreRat} (h : PreRat.equiv a b) : PreRat.equiv b a := h.symm

theorem PreRat.equiv_trans {a b c : PreRat}
    (hab : PreRat.equiv a b) (hbc : PreRat.equiv b c) : PreRat.equiv a c := by
  unfold PreRat.equiv at *
  have hb0 := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance PreRat.setoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨PreRat.equiv_refl, PreRat.equiv_symm, PreRat.equiv_trans⟩

def RatQ : Type := Quotient PreRat.setoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  Quotient.mk PreRat.setoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by omega)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

instance : OfNat RatQ n := ⟨ofNat n⟩

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
      have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
      have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
      simp only [Int.natCast_mul]
      grind)

def neg : RatQ → RatQ :=
  Quotient.lift
    (fun a => mk (-a.num) a.den a.den_pos)
    (by
      intro a b h
      apply Quotient.sound
      change (-a.num) * b.den = (-b.num) * a.den
      have h' : a.num * b.den = b.num * a.den := h
      grind)

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
             (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
      have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
      have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
      simp only [Int.natCast_mul]
      grind)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨fun a b => add a (neg b)⟩
instance : Mul RatQ := ⟨mul⟩

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂
    (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply propext
      have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
      have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
      have hpos1 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := by
        have := a₁.den_pos; have := b₁.den_pos; exact Int.mul_pos (by omega) (by omega)
      have hpos2 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) := by
        have := a₂.den_pos; have := b₂.den_pos; exact Int.mul_pos (by omega) (by omega)
      constructor
      · intro h
        have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
        have lhs : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by grind
        have rhs : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by grind
        rw [lhs, rhs] at hm
        exact Int.le_of_mul_le_mul_right hm hpos1
      · intro h
        have hm := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
        have lhs : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by grind
        have rhs : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by grind
        rw [lhs, rhs] at hm
        exact Int.le_of_mul_le_mul_right hm hpos2)

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

def abs : RatQ → RatQ :=
  Quotient.lift
    (fun a => mk (if a.num < 0 then -a.num else a.num) a.den a.den_pos)
    (by
      intro a b h
      apply Quotient.sound
      change (if a.num < 0 then -a.num else a.num) * b.den =
             (if b.num < 0 then -b.num else b.num) * a.den
      have h' : a.num * b.den = b.num * a.den := h
      have ha0 := a.den_pos; have hb0 := b.den_pos
      have ha : (0 : Int) < a.den := by omega
      have hb : (0 : Int) < b.den := by omega
      split <;> split
      · grind
      · rename_i h1 h2
        have := Int.mul_neg_of_neg_of_pos h1 hb
        have := Int.mul_nonneg (show 0 ≤ b.num by omega) (Int.le_of_lt ha)
        omega
      · rename_i h1 h2
        have := Int.mul_nonneg (show 0 ≤ a.num by omega) (Int.le_of_lt hb)
        have := Int.mul_neg_of_neg_of_pos h2 ha
        omega
      · exact h')

def inv : RatQ → RatQ :=
  Quotient.lift
    (fun a =>
      if h : a.num > 0 then mk a.den a.num.natAbs (by omega)
      else if h2 : a.num < 0 then mk (-(a.den : Int)) a.num.natAbs (by omega)
      else 0)
    (by
      intro a b h
      have h' : a.num * b.den = b.num * a.den := h
      have ha0 := a.den_pos; have hb0 := b.den_pos
      have ha : (0 : Int) < a.den := by omega
      have hb : (0 : Int) < b.den := by omega
      by_cases ha1 : a.num > 0 <;> by_cases hb1 : b.num > 0
      · simp only [dite_eq_left, ha1, hb1]
        apply Quotient.sound
        change (a.den : Int) * (b.num.natAbs : Int) = (b.den : Int) * (a.num.natAbs : Int)
        have ha2 : (a.num.natAbs : Int) = a.num := by omega
        have hb2 : (b.num.natAbs : Int) = b.num := by omega
        grind
      · have := Int.mul_pos ha1 hb
        have := Int.mul_nonpos_of_nonpos_of_nonneg (show b.num ≤ 0 by omega) (Int.le_of_lt ha)
        omega
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (show a.num ≤ 0 by omega) (Int.le_of_lt hb)
        have := Int.mul_pos hb1 ha
        omega
      · simp only [ha1, hb1, dite_false]
        by_cases ha2 : a.num < 0 <;> by_cases hb2 : b.num < 0
        · simp only [ha2, hb2, dite_true]
          apply Quotient.sound
          change (-(a.den : Int)) * (b.num.natAbs : Int) = (-(b.den : Int)) * (a.num.natAbs : Int)
          have ha3 : (a.num.natAbs : Int) = -a.num := by omega
          have hb3 : (b.num.natAbs : Int) = -b.num := by omega
          grind
        · have := Int.mul_neg_of_neg_of_pos ha2 hb
          have := Int.mul_nonneg (show 0 ≤ b.num by omega) (Int.le_of_lt ha)
          omega
        · have := Int.mul_nonneg (show 0 ≤ a.num by omega) (Int.le_of_lt hb)
          have := Int.mul_neg_of_neg_of_pos hb2 ha
          omega
        · simp only [ha2, hb2, dite_false])

theorem add_comm (a b : RatQ) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : RatQ) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
         (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem zero_add (a : RatQ) : (0 : RatQ) + a = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change ((0 : Int) * a.den + a.num * (1 : Nat)) * a.den = a.num * ((1 * a.den : Nat) : Int)
  simp

theorem add_zero (a : RatQ) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : RatQ) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change (a.num * a.den + (-a.num) * a.den) * (1 : Nat) = (0 : Int) * ((a.den * a.den : Nat) : Int)
  grind

theorem sub_eq_add_neg (a b : RatQ) : a - b = a + (-b) := rfl

theorem mul_comm (a b : RatQ) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : RatQ) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem one_mul (a : RatQ) : (1 : RatQ) * a = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change ((1 : Int) * a.num) * a.den = a.num * ((1 * a.den : Nat) : Int)
  simp

theorem mul_one (a : RatQ) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : (0 : RatQ) * a = 0 := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change ((0 : Int) * a.num) * (1 : Nat) = (0 : Int) * ((1 * a.den : Nat) : Int)
  simp

theorem mul_zero (a : RatQ) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm, mul_comm c b]

theorem mul_inv_cancel {a : RatQ} (ha : a ≠ 0) : a * inv a = 1 := by
  refine Quotient.inductionOn a (fun a ha => ?_) ha
  have hne : a.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound
    change a.num * (1 : Nat) = (0 : Int) * a.den
    rw [h0]; simp
  by_cases h1 : a.num > 0
  · have hinv : inv (Quotient.mk PreRat.setoid a) = mk a.den a.num.natAbs (by omega) := by
      change (if h : a.num > 0 then mk a.den a.num.natAbs (by omega)
              else if h2 : a.num < 0 then mk (-(a.den : Int)) a.num.natAbs (by omega)
              else 0) = _
      simp [h1]
    rw [hinv]
    apply Quotient.sound
    change (a.num * a.den) * (1 : Nat) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have h2 : (a.num.natAbs : Int) = a.num := by omega
    simp only [Int.natCast_mul, h2]; grind
  · have h2 : a.num < 0 := by omega
    have hinv : inv (Quotient.mk PreRat.setoid a) = mk (-(a.den : Int)) a.num.natAbs (by omega) := by
      change (if h : a.num > 0 then mk a.den a.num.natAbs (by omega)
              else if h2 : a.num < 0 then mk (-(a.den : Int)) a.num.natAbs (by omega)
              else 0) = _
      simp [h1, h2]
    rw [hinv]
    apply Quotient.sound
    change (a.num * (-(a.den : Int))) * (1 : Nat) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have h3 : (a.num.natAbs : Int) = -a.num := by omega
    simp only [Int.natCast_mul, h3]; grind

theorem le_refl (a : RatQ) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun a b c hab hbc => ?_) hab hbc
  have hb0 := b.den_pos; have hc0 := c.den_pos; have ha0 := a.den_pos
  have hb : (0 : Int) < b.den := by omega
  have hc : (0 : Int) < c.den := by omega
  have ha : (0 : Int) < a.den := by omega
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem le_antisymm {a b : RatQ} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun a b hab hba => Quotient.sound ?_) hab hba
  change a.num * b.den = b.num * a.den
  have h1 : a.num * b.den ≤ b.num * a.den := hab
  have h2 : b.num * a.den ≤ a.num * b.den := hba
  omega

theorem le_total (a b : RatQ) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun a b => Int.le_total (a.num * b.den) (b.num * a.den)

theorem add_le_add_left {a b : RatQ} (h : a ≤ b) (c : RatQ) : c + a ≤ c + b := by
  refine Quotient.inductionOn₃ a b c (fun a b c h => ?_) h
  change (c.num * a.den + a.num * c.den) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.den + b.num * c.den) * ((c.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hc0 := c.den_pos
  have hc2 : (0 : Int) ≤ c.den * c.den := Int.mul_nonneg (by omega) (by omega)
  have h' : a.num * b.den ≤ b.num * a.den := h
  have hm := Int.mul_le_mul_of_nonneg_right h' hc2
  grind

theorem mul_nonneg {a b : RatQ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * (1 : Nat)
  have ha' : (0 : Int) * a.den ≤ a.num * (1 : Nat) := ha
  have hb' : (0 : Int) * b.den ≤ b.num * (1 : Nat) := hb
  simp at ha' hb' ⊢
  exact Int.mul_nonneg ha' hb'

theorem zero_lt_one : (0 : RatQ) < 1 := by
  constructor
  · change (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat); omega
  · intro h
    have h' := Quotient.exact h
    change (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) at h'
    omega

theorem neg_add_cancel (a : RatQ) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_self (a : RatQ) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : RatQ) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := neg_add_cancel (-a)
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [h1]
    _ = a := zero_add a

theorem neg_add (a b : RatQ) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + (-a) * b) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : RatQ) = 0 := by
  calc -(0 : RatQ) = 0 + -(0 : RatQ) := (zero_add _).symm
    _ = 0 := add_neg_cancel 0

theorem add_le_add_right {a b : RatQ} (h : a ≤ b) (c : RatQ) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : RatQ} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right hab c) (add_le_add_left hcd b)

theorem neg_le_neg {a b : RatQ} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have e2 : (-a + -b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [e1, e2] at h1; exact h1

theorem sub_nonneg {a b : RatQ} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_neg_cancel] at h1
    exact h1

theorem lt_of_le_of_lt {a b c : RatQ} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans hab hbc.1, ?_⟩
  intro h; subst h; exact hbc.2 (le_antisymm hbc.1 hab)

theorem lt_of_lt_of_le {a b c : RatQ} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro h; subst h; exact hab.2 (le_antisymm hab.1 hbc)

theorem lt_trans {a b c : RatQ} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt hab.1 hbc

theorem not_lt_of_le {a b : RatQ} (h : a ≤ b) : ¬(b < a) :=
  fun hlt => hlt.2 (le_antisymm hlt.1 h)

theorem lt_or_ge (a b : RatQ) : a < b ∨ b ≤ a := by
  rcases le_total a b with h | h
  · by_cases heq : a = b
    · right; rw [heq]; exact le_refl _
    · left; exact ⟨h, heq⟩
  · right; exact h

theorem add_lt_add_left {a b : RatQ} (h : a < b) (c : RatQ) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, ?_⟩
  intro heq
  apply h.2
  calc a = (-c + c) + a := by rw [neg_add_cancel, zero_add]
    _ = -c + (c + a) := add_assoc _ _ _
    _ = -c + (c + b) := by rw [heq]
    _ = (-c + c) + b := (add_assoc _ _ _).symm
    _ = b := by rw [neg_add_cancel, zero_add]

theorem add_lt_add_right {a b : RatQ} (h : a < b) (c : RatQ) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : RatQ} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right hab c) (add_lt_add_left hcd b)

theorem add_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add ha hb; rw [add_zero] at this; exact this

theorem mul_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro h
  have h1 : a * b * inv b = 0 := by rw [← h, zero_mul]
  rw [mul_assoc, mul_inv_cancel hb.2.symm, mul_one] at h1
  exact ha.2 h1.symm

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left h.1 hc.1, ?_⟩
  intro heq
  apply h.2
  have h1 : inv c * (c * a) = inv c * (c * b) := by rw [heq]
  rw [← mul_assoc, ← mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, one_mul, one_mul] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem abs_nonneg (a : RatQ) : 0 ≤ abs a := by
  refine Quotient.inductionOn a fun a => ?_
  change (0 : Int) * a.den ≤ (if a.num < 0 then -a.num else a.num) * (1 : Nat)
  split <;> omega

theorem abs_of_nonneg {a : RatQ} (h : 0 ≤ a) : abs a = a := by
  refine Quotient.inductionOn a (fun a h => Quotient.sound ?_) h
  have h' : (0 : Int) * a.den ≤ a.num * (1 : Nat) := h
  change (if a.num < 0 then -a.num else a.num) * a.den = a.num * a.den
  have : ¬(a.num < 0) := by omega
  simp [this]

theorem abs_of_nonpos {a : RatQ} (h : a ≤ 0) : abs a = -a := by
  refine Quotient.inductionOn a (fun a h => Quotient.sound ?_) h
  have h' : a.num * (1 : Nat) ≤ (0 : Int) * a.den := h
  change (if a.num < 0 then -a.num else a.num) * a.den = (-a.num) * a.den
  split
  · rfl
  · have : a.num = 0 := by omega
    rw [this]; simp

theorem abs_neg (a : RatQ) : abs (-a) = abs a := by
  rcases le_total 0 a with h | h
  · have h' : -a ≤ 0 := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    rw [abs_of_nonneg h, abs_of_nonpos h', neg_neg]
  · have h' : 0 ≤ -a := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    rw [abs_of_nonpos h, abs_of_nonneg h']

theorem abs_sub_comm (a b : RatQ) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [← abs_neg, h]

theorem le_abs_self (a : RatQ) : a ≤ abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact le_refl a
  · exact le_trans h (abs_nonneg a)

theorem neg_le_abs_self (a : RatQ) : -a ≤ abs a := by
  rw [← abs_neg]; exact le_abs_self (-a)

theorem abs_le {a b : RatQ} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rw [neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]; exact h2
    · rw [abs_of_nonpos h]
      have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_lt {a b : RatQ} : abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    have hle := abs_le.mp h.1
    refine ⟨⟨hle.1, ?_⟩, ⟨hle.2, ?_⟩⟩
    · intro heq; subst heq
      rw [abs_neg] at h
      have hnn : (0 : RatQ) ≤ b := le_trans (abs_nonneg b) h.1
      rw [abs_of_nonneg hnn] at h; exact h.2 rfl
    · intro heq; subst heq; rw [abs_of_nonneg (le_trans (abs_nonneg a) h.1)] at h
      exact h.2 rfl
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]; exact h2
    · rw [abs_of_nonpos h]
      refine ⟨(abs_le.mpr ⟨h1.1, h2.1⟩ |> fun x => by rw [abs_of_nonpos h] at x; exact x), ?_⟩
      intro heq; apply h1.2
      calc -b = -(-a) := by rw [heq]
        _ = a := neg_neg a

theorem abs_add (a b : RatQ) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le.mpr
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  rw [neg_add]
  have h1 := neg_le_neg (neg_le_abs_self a); rw [neg_neg] at h1
  have h2 := neg_le_neg (neg_le_abs_self b); rw [neg_neg] at h2
  exact add_le_add h1 h2

theorem abs_mul (a b : RatQ) : abs (a * b) = abs a * abs b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hb' : 0 ≤ -b := by have := neg_le_neg hb; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha hb')
      rw [mul_neg, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hab, mul_neg]
  · have ha' : 0 ≤ -a := by have := neg_le_neg ha; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha' hb)
      rw [neg_mul, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have ha' : 0 ≤ -a := by have := neg_le_neg ha; rw [neg_zero] at this; exact this
    have hb' : 0 ≤ -b := by have := neg_le_neg hb; rw [neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by
      have := mul_nonneg ha' hb'
      rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]

theorem abs_zero : abs (0 : RatQ) = 0 := abs_of_nonneg (le_refl 0)

def half : RatQ := mk 1 2 (by omega)

theorem half_pos : (0 : RatQ) < half := by
  constructor
  · change (0 : Int) * (2 : Nat) ≤ (1 : Int) * (1 : Nat); omega
  · intro h; have h' := Quotient.exact h; change (0 : Int) * (2 : Nat) = (1 : Int) * (1 : Nat) at h'; omega

theorem half_add_half (a : RatQ) : a * half + a * half = a := by
  rw [← left_distrib]
  have h2 : half + half = 1 := by
    apply Quotient.sound
    change ((1 : Int) * (2 : Nat) + (1 : Int) * (2 : Nat)) * (1 : Nat) = (1 : Int) * ((2 * 2 : Nat) : Int)
    omega
  rw [h2, mul_one]

theorem two_mul_half : (2 : RatQ) * half = 1 := by
  apply Quotient.sound
  change ((2 : Int) * (1 : Int)) * (1 : Nat) = (1 : Int) * ((1 * 2 : Nat) : Int)
  omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  change ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
         ((m : Int) * (1 : Nat) + (n : Int) * (1 : Nat)) * (1 : Nat)
  omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * (1 : Nat)
  simp

theorem ofNat_le {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : RatQ) < ofNat n := by
  constructor
  · exact ofNat_le (Nat.zero_le n)
  · intro heq; have h' := Quotient.exact heq
    change (0 : Int) * (1 : Nat) = (n : Int) * (1 : Nat) at h'; omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  constructor
  · exact ofNat_le (Nat.le_of_lt h)
  · intro heq; have h' := Quotient.exact heq
    change (m : Int) * (1 : Nat) = (n : Int) * (1 : Nat) at h'; omega

theorem exists_nat_gt (q : RatQ) : ∃ N : Nat, q < ofNat N := by
  refine Quotient.inductionOn q fun a => ?_
  refine ⟨a.num.natAbs + 1, ?_⟩
  have hd := a.den_pos
  constructor
  · change a.num * (1 : Nat) ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int)
    have h1 : a.num ≤ (a.num.natAbs : Int) := by omega
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) * (1 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · intro heq; have h' := Quotient.exact heq
    change a.num * (1 : Nat) = ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) at h'
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) * (1 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem inv_pos {a : RatQ} (ha : 0 < a) : 0 < inv a := by
  rcases lt_or_ge 0 (inv a) with h | h
  · exact h
  · have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel ha.2.symm, mul_zero] at h1
    exact False.elim (not_lt_of_le h1 zero_lt_one)

theorem exists_pow_two_gt (q : RatQ) : ∃ k : Nat, q < ofNat (2 ^ k) := by
  rcases exists_nat_gt q with ⟨N, hN⟩
  refine ⟨N, lt_of_lt_of_le hN (ofNat_le ?_)⟩
  clear hN q
  induction N with
  | zero => omega
  | succ m ih =>
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

end RatQ

/-! ## Part 2: Concrete Cauchy Real Numbers (`Real`) and Square Roots -/

def IsCauchy (f : Nat → RatQ) : Prop :=
  ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → RatQ.abs (f m - f n) < ε

structure CauchySeq where
  seq : Nat → RatQ
  cauchy : IsCauchy seq

namespace CauchySeq

def equiv (a b : CauchySeq) : Prop :=
  ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → RatQ.abs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CauchySeq) : equiv a a := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [RatQ.sub_self, RatQ.abs_zero]; exact hε

theorem equiv_symm {a b : CauchySeq} (h : equiv a b) : equiv b a := by
  intro ε hε; rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [RatQ.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CauchySeq} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  intro ε hε
  have hε2 : (0 : RatQ) < ε * RatQ.half := RatQ.mul_pos hε RatQ.half_pos
  rcases hab _ hε2 with ⟨N1, hN1⟩
  rcases hbc _ hε2 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.add_assoc, ← RatQ.add_assoc (-b.seq n), RatQ.neg_add_cancel, RatQ.zero_add]
  rw [hsplit]
  have hle := RatQ.abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hlt := RatQ.add_lt_add h1 h2
  rw [RatQ.half_add_half] at hlt
  exact RatQ.lt_of_le_of_lt hle hlt

instance setoid : Setoid CauchySeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem bounded (a : CauchySeq) : ∃ B : RatQ, 0 < B ∧ ∀ n : Nat, RatQ.abs (a.seq n) < B := by
  rcases a.cauchy 1 RatQ.zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ k : Nat, ∃ M : RatQ, 0 < M ∧ ∀ i < k, RatQ.abs (a.seq i) < M := by
    intro k; induction k with
    | zero => exact ⟨1, RatQ.zero_lt_one, fun i hi => by omega⟩
    | succ m ih =>
      rcases ih with ⟨M, hMpos, hM⟩
      refine ⟨M + RatQ.abs (a.seq m) + 1, ?_, ?_⟩
      · exact RatQ.add_pos (RatQ.lt_of_lt_of_le hMpos (by
          have := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq m)) M
          rw [RatQ.add_zero] at this; exact this)) RatQ.zero_lt_one
      · intro i hi
        by_cases him : i < m
        · have h1 := hM i him
          have h2 : M < M + RatQ.abs (a.seq m) + 1 := by
            have ha := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq m)) M
            rw [RatQ.add_zero] at ha
            have hb := RatQ.add_lt_add_left RatQ.zero_lt_one (M + RatQ.abs (a.seq m))
            rw [RatQ.add_zero] at hb
            exact RatQ.lt_of_le_of_lt ha hb
          exact RatQ.lt_trans h1 h2
        · have heq : i = m := by omega
          subst heq
          have h1 : RatQ.abs (a.seq i) < M + RatQ.abs (a.seq i) := by
            have := RatQ.add_lt_add_right hMpos (RatQ.abs (a.seq i))
            rw [RatQ.zero_add] at this; exact this
          have h2 : M + RatQ.abs (a.seq i) < M + RatQ.abs (a.seq i) + 1 := by
            have := RatQ.add_lt_add_left RatQ.zero_lt_one (M + RatQ.abs (a.seq i))
            rw [RatQ.add_zero] at this; exact this
          exact RatQ.lt_trans h1 h2
  rcases hfin N with ⟨M, hMpos, hM⟩
  refine ⟨M + RatQ.abs (a.seq N) + 1, ?_, ?_⟩
  · have ha := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq N)) M
    rw [RatQ.add_zero] at ha
    exact RatQ.add_pos (RatQ.lt_of_lt_of_le hMpos ha) RatQ.zero_lt_one
  · intro n
    by_cases hn : n < N
    · have h1 := hM n hn
      have ha := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq N)) M
      rw [RatQ.add_zero] at ha
      have hb := RatQ.add_lt_add_left RatQ.zero_lt_one (M + RatQ.abs (a.seq N))
      rw [RatQ.add_zero] at hb
      exact RatQ.lt_trans h1 (RatQ.lt_of_le_of_lt ha hb)
    · have hge : N ≤ n := by omega
      have h1 := hN n N hge (Nat.le_refl N)
      have hsplit : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
      rw [hsplit]
      have hle := RatQ.abs_add (a.seq n - a.seq N) (a.seq N)
      have hlt : RatQ.abs (a.seq n - a.seq N) + RatQ.abs (a.seq N) <
                 1 + RatQ.abs (a.seq N) := RatQ.add_lt_add_right h1 _
      have hlt2 : 1 + RatQ.abs (a.seq N) < M + RatQ.abs (a.seq N) + 1 := by
        have := RatQ.add_lt_add_right hMpos (RatQ.abs (a.seq N) + 1)
        rw [RatQ.zero_add, ← RatQ.add_assoc] at this
        rw [RatQ.add_comm 1 (RatQ.abs (a.seq N))]; exact this
      exact RatQ.lt_trans (RatQ.lt_of_le_of_lt hle hlt) hlt2

def const (q : RatQ) : CauchySeq where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [RatQ.sub_self, RatQ.abs_zero]; exact hε⟩

def add (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := by
    intro ε hε
    have hε2 := RatQ.mul_pos hε RatQ.half_pos
    rcases a.cauchy _ hε2 with ⟨Na, hNa⟩
    rcases b.cauchy _ hε2 with ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have h1 := hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsplit : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
                  (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
      rw [RatQ.add_assoc, ← RatQ.add_assoc (b.seq m), RatQ.add_comm (b.seq m) (-a.seq n),
          RatQ.add_assoc (-a.seq n), ← RatQ.add_assoc]
    rw [hsplit]
    have hlt := RatQ.add_lt_add h1 h2
    rw [RatQ.half_add_half] at hlt
    exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hlt

def neg (a : CauchySeq) : CauchySeq where
  seq := fun n => -(a.seq n)
  cauchy := by
    intro ε hε
    rcases a.cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have h : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    rw [h, RatQ.abs_neg]
    exact hN m n hm hn

def mul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := by
    intro ε hε
    rcases a.bounded with ⟨Ba, hBa_pos, hBa⟩
    rcases b.bounded with ⟨Bb, hBb_pos, hBb⟩
    have hεa : (0 : RatQ) < (ε * RatQ.half) * RatQ.inv Bb :=
      RatQ.mul_pos (RatQ.mul_pos hε RatQ.half_pos) (RatQ.inv_pos hBb_pos)
    have hεb : (0 : RatQ) < (ε * RatQ.half) * RatQ.inv Ba :=
      RatQ.mul_pos (RatQ.mul_pos hε RatQ.half_pos) (RatQ.inv_pos hBa_pos)
    rcases a.cauchy _ hεa with ⟨Na, hNa⟩
    rcases b.cauchy _ hεb with ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have h1 := hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsplit : a.seq m * b.seq m - a.seq n * b.seq n =
                  (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.right_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.mul_neg]
      rw [RatQ.add_assoc, ← RatQ.add_assoc (-(a.seq n * b.seq m)), RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit]
    have ht1 : RatQ.abs ((a.seq m - a.seq n) * b.seq m) < ε * RatQ.half := by
      rw [RatQ.abs_mul]
      have p1 : RatQ.abs (a.seq m - a.seq n) * RatQ.abs (b.seq m) ≤
                RatQ.abs (a.seq m - a.seq n) * Bb :=
        RatQ.mul_le_mul_of_nonneg_left (hBb m).1 (RatQ.abs_nonneg _)
      have p2 : RatQ.abs (a.seq m - a.seq n) * Bb < ((ε * RatQ.half) * RatQ.inv Bb) * Bb :=
        RatQ.mul_lt_mul_of_pos_right h1 hBb_pos
      rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv Bb) Bb, RatQ.mul_inv_cancel hBb_pos.2.symm, RatQ.mul_one] at p2
      exact RatQ.lt_of_le_of_lt p1 p2
    have ht2 : RatQ.abs (a.seq n * (b.seq m - b.seq n)) < ε * RatQ.half := by
      rw [RatQ.abs_mul]
      have p1 : RatQ.abs (a.seq n) * RatQ.abs (b.seq m - b.seq n) ≤
                Ba * RatQ.abs (b.seq m - b.seq n) :=
        RatQ.mul_le_mul_of_nonneg_right (hBa n).1 (RatQ.abs_nonneg _)
      have p2 : Ba * RatQ.abs (b.seq m - b.seq n) < Ba * ((ε * RatQ.half) * RatQ.inv Ba) :=
        RatQ.mul_lt_mul_of_pos_left h2 hBa_pos
      have e2 : Ba * ((ε * RatQ.half) * RatQ.inv Ba) = ε * RatQ.half := by
        rw [RatQ.mul_comm Ba, RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv Ba) Ba,
            RatQ.mul_inv_cancel hBa_pos.2.symm, RatQ.mul_one]
      rw [e2] at p2
      exact RatQ.lt_of_le_of_lt p1 p2
    have hlt := RatQ.add_lt_add ht1 ht2
    rw [RatQ.half_add_half] at hlt
    exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hlt

def nonneg (a : CauchySeq) : Prop :=
  ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε < a.seq n

def pos (a : CauchySeq) : Prop :=
  ∃ δ : RatQ, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ a.seq n

end CauchySeq

def Real : Type := Quotient CauchySeq.setoid

namespace Real

def mk (a : CauchySeq) : Real := Quotient.mk CauchySeq.setoid a
def ofRat (q : RatQ) : Real := mk (CauchySeq.const q)
def ofNat (n : Nat) : Real := ofRat (RatQ.ofNat n)

instance : OfNat Real n := ⟨ofNat n⟩

def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk CauchySeq.setoid (CauchySeq.add a b))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      intro ε hε
      have hε2 := RatQ.mul_pos hε RatQ.half_pos
      rcases ha _ hε2 with ⟨Na, hNa⟩
      rcases hb _ hε2 with ⟨Nb, hNb⟩
      refine ⟨max Na Nb, fun n hn => ?_⟩
      change RatQ.abs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < ε
      have hsplit : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
                    (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
            RatQ.add_assoc, ← RatQ.add_assoc (b₁.seq n), RatQ.add_comm (b₁.seq n) (-a₂.seq n),
            RatQ.add_assoc (-a₂.seq n), ← RatQ.add_assoc]
      rw [hsplit]
      have hlt := RatQ.add_lt_add (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn))
                                  (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn))
      rw [RatQ.half_add_half] at hlt
      exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hlt)

def neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk CauchySeq.setoid (CauchySeq.neg a))
    (by
      intro a b h
      apply Quotient.sound
      intro ε hε
      rcases h ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change RatQ.abs (-a.seq n - -b.seq n) < ε
      have h1 : -a.seq n - -b.seq n = -(a.seq n - b.seq n) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      rw [h1, RatQ.abs_neg]
      exact hN n hn)

def mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk CauchySeq.setoid (CauchySeq.mul a b))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      intro ε hε
      rcases a₂.bounded with ⟨Ba, hBa_pos, hBa⟩
      rcases b₁.bounded with ⟨Bb, hBb_pos, hBb⟩
      have hεa := RatQ.mul_pos (RatQ.mul_pos hε RatQ.half_pos) (RatQ.inv_pos hBb_pos)
      have hεb := RatQ.mul_pos (RatQ.mul_pos hε RatQ.half_pos) (RatQ.inv_pos hBa_pos)
      rcases ha _ hεa with ⟨Na, hNa⟩
      rcases hb _ hεb with ⟨Nb, hNb⟩
      refine ⟨max Na Nb, fun n hn => ?_⟩
      change RatQ.abs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < ε
      have hsplit : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
                    (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.right_distrib, RatQ.left_distrib, RatQ.neg_mul, RatQ.mul_neg,
            RatQ.add_assoc, ← RatQ.add_assoc (-(a₂.seq n * b₁.seq n)), RatQ.neg_add_cancel, RatQ.zero_add]
      rw [hsplit]
      have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have ht1 : RatQ.abs ((a₁.seq n - a₂.seq n) * b₁.seq n) < ε * RatQ.half := by
        rw [RatQ.abs_mul]
        have p1 := RatQ.mul_le_mul_of_nonneg_left (hBb n).1 (RatQ.abs_nonneg (a₁.seq n - a₂.seq n))
        have p2 := RatQ.mul_lt_mul_of_pos_right h1 hBb_pos
        rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv Bb) Bb, RatQ.mul_inv_cancel hBb_pos.2.symm, RatQ.mul_one] at p2
        exact RatQ.lt_of_le_of_lt p1 p2
      have ht2 : RatQ.abs (a₂.seq n * (b₁.seq n - b₂.seq n)) < ε * RatQ.half := by
        rw [RatQ.abs_mul]
        have p1 := RatQ.mul_le_mul_of_nonneg_right (hBa n).1 (RatQ.abs_nonneg (b₁.seq n - b₂.seq n))
        have p2 := RatQ.mul_lt_mul_of_pos_left h2 hBa_pos
        have e2 : Ba * ((ε * RatQ.half) * RatQ.inv Ba) = ε * RatQ.half := by
          rw [RatQ.mul_comm Ba, RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv Ba) Ba,
              RatQ.mul_inv_cancel hBa_pos.2.symm, RatQ.mul_one]
        rw [e2] at p2
        exact RatQ.lt_of_le_of_lt p1 p2
      have hlt := RatQ.add_lt_add ht1 ht2
      rw [RatQ.half_add_half] at hlt
      exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hlt)

instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨fun a b => add a (neg b)⟩
instance : Mul Real := ⟨mul⟩

def nonneg : Real → Prop :=
  Quotient.lift CauchySeq.nonneg
    (by
      intro a b hab
      apply propext
      have imp : ∀ x y : CauchySeq, CauchySeq.equiv x y → CauchySeq.nonneg x → CauchySeq.nonneg y := by
        intro x y hxy hx ε hε
        have hε2 := RatQ.mul_pos hε RatQ.half_pos
        rcases hx _ hε2 with ⟨N1, hN1⟩
        rcases hxy _ hε2 with ⟨N2, hN2⟩
        refine ⟨max N1 N2, fun n hn => ?_⟩
        have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have h2 := (RatQ.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).2
        have h3 := RatQ.add_lt_add h1 (show -(ε * RatQ.half) < y.seq n - x.seq n by
          have := (RatQ.abs_lt.mp (by rw [RatQ.abs_sub_comm]; exact hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).1
          exact this)
        have e1 : -(ε * RatQ.half) + -(ε * RatQ.half) = -ε := by
          rw [← RatQ.neg_add, RatQ.half_add_half]
        have e2 : x.seq n + (y.seq n - x.seq n) = y.seq n := by
          rw [RatQ.sub_eq_add_neg, RatQ.add_comm (y.seq n), ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
        rw [e1, e2] at h3; exact h3
      exact ⟨imp a b hab, imp b a (CauchySeq.equiv_symm hab)⟩)

instance : LE Real := ⟨fun a b => nonneg (b - a)⟩
instance : LT Real := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

-- Ring axioms for Real
private theorem lift_eq_of_pointwise {a b : CauchySeq} (h : ∀ n, a.seq n = b.seq n) :
    Quotient.mk CauchySeq.setoid a = Quotient.mk CauchySeq.setoid b :=
  Quotient.sound fun ε hε => ⟨0, fun n _ => by rw [h n, RatQ.sub_self, RatQ.abs_zero]; exact hε⟩

theorem add_comm (a b : Real) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun a b => lift_eq_of_pointwise fun n => RatQ.add_comm (a.seq n) (b.seq n)

theorem add_assoc (a b c : Real) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun a b c => lift_eq_of_pointwise fun n => RatQ.add_assoc (a.seq n) (b.seq n) (c.seq n)

theorem zero_add (a : Real) : (0 : Real) + a = a :=
  Quotient.inductionOn a fun a => lift_eq_of_pointwise fun n => RatQ.zero_add (a.seq n)

theorem add_zero (a : Real) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Real) : a + (-a) = 0 :=
  Quotient.inductionOn a fun a => lift_eq_of_pointwise fun n => RatQ.add_neg_cancel (a.seq n)

theorem neg_add_cancel (a : Real) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Real) : a - b = a + (-b) := rfl

theorem sub_self (a : Real) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Real) : -(-a) = a :=
  Quotient.inductionOn a fun a => lift_eq_of_pointwise fun n => RatQ.neg_neg (a.seq n)

theorem neg_add (a b : Real) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b fun a b => lift_eq_of_pointwise fun n => RatQ.neg_add (a.seq n) (b.seq n)

theorem neg_zero : -(0 : Real) = 0 := by
  calc -(0 : Real) = 0 + -(0 : Real) := (zero_add _).symm
    _ = 0 := add_neg_cancel 0

theorem mul_comm (a b : Real) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun a b => lift_eq_of_pointwise fun n => RatQ.mul_comm (a.seq n) (b.seq n)

theorem mul_assoc (a b c : Real) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun a b c => lift_eq_of_pointwise fun n => RatQ.mul_assoc (a.seq n) (b.seq n) (c.seq n)

theorem one_mul (a : Real) : (1 : Real) * a = a :=
  Quotient.inductionOn a fun a => lift_eq_of_pointwise fun n => RatQ.one_mul (a.seq n)

theorem mul_one (a : Real) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Real) : (0 : Real) * a = 0 :=
  Quotient.inductionOn a fun a => lift_eq_of_pointwise fun n => RatQ.zero_mul (a.seq n)

theorem mul_zero (a : Real) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Real) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun a b c => lift_eq_of_pointwise fun n => RatQ.left_distrib (a.seq n) (b.seq n) (c.seq n)

theorem right_distrib (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm, mul_comm c b]

theorem neg_mul (a b : Real) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b fun a b => lift_eq_of_pointwise fun n => RatQ.neg_mul (a.seq n) (b.seq n)

theorem mul_neg (a b : Real) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_mul (a b c : Real) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_sub (a b c : Real) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem ofRat_add (p q : RatQ) : ofRat (p + q) = ofRat p + ofRat q :=
  lift_eq_of_pointwise fun _ => rfl

theorem ofRat_neg (p : RatQ) : ofRat (-p) = -ofRat p :=
  lift_eq_of_pointwise fun _ => rfl

theorem ofRat_sub (p q : RatQ) : ofRat (p - q) = ofRat p - ofRat q :=
  lift_eq_of_pointwise fun _ => rfl

theorem ofRat_mul (p q : RatQ) : ofRat (p * q) = ofRat p * ofRat q :=
  lift_eq_of_pointwise fun _ => rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [RatQ.ofNat_add, ofRat_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [RatQ.ofNat_mul, ofRat_mul]

-- Order axioms for Real
private theorem nonneg_zero : nonneg 0 := by
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change -ε < (0 : RatQ)
  have h1 := RatQ.neg_le_neg hε.1
  rw [RatQ.neg_zero] at h1
  refine ⟨h1, ?_⟩
  intro heq; apply hε.2
  have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm

private theorem nonneg_add {a b : Real} (ha : nonneg a) (hb : nonneg b) : nonneg (a + b) := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  intro ε hε
  have hε2 := RatQ.mul_pos hε RatQ.half_pos
  rcases ha _ hε2 with ⟨Na, hNa⟩
  rcases hb _ hε2 with ⟨Nb, hNb⟩
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := RatQ.add_lt_add h1 h2
  rw [← RatQ.neg_add, RatQ.half_add_half] at h3
  exact h3

private theorem nonneg_antisymm {a : Real} (h1 : nonneg a) (h2 : nonneg (-a)) : a = 0 := by
  refine Quotient.inductionOn a (fun a h1 h2 => Quotient.sound ?_) h1 h2
  intro ε hε
  rcases h1 ε hε with ⟨N1, hN1⟩
  rcases h2 ε hε with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have ha2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change -ε < -a.seq n at ha2
  have ha2' : a.seq n < ε := by
    have hle := RatQ.neg_le_neg ha2.1; rw [RatQ.neg_neg, RatQ.neg_neg] at hle
    refine ⟨hle, ?_⟩
    intro heq; apply ha2.2; rw [heq]
  change RatQ.abs (a.seq n - 0) < ε
  rw [RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
  exact RatQ.abs_lt.mpr ⟨ha1, ha2'⟩

private theorem nonneg_or_neg_nonneg (a : Real) : nonneg a ∨ nonneg (-a) := by
  refine Quotient.inductionOn a fun a => ?_
  by_cases h : CauchySeq.nonneg a
  · left; exact h
  · right
    intro ε hε
    -- Since ¬CauchySeq.nonneg a, there exists δ > 0 such that ∀ N, ∃ n ≥ N, a.seq n ≤ -δ
    have hnot : ∃ δ : RatQ, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ a.seq n ≤ -δ := by
      -- Use Classical.byContradiction
      apply Classical.byContradiction
      intro hall; apply h
      intro δ hδ
      apply Classical.byContradiction
      intro hno; apply hall
      refine ⟨δ, hδ, fun N => ?_⟩
      apply Classical.byContradiction
      intro hno2; apply hno
      refine ⟨N, fun n hn => ?_⟩
      rcases RatQ.lt_or_ge (-δ) (a.seq n) with hlt | hle
      · exact hlt
      · exact False.elim (hno2 ⟨n, hn, hle⟩)
    rcases hnot with ⟨δ, hδ, hfreq⟩
    rcases a.cauchy ε hε with ⟨Nc, hNc⟩
    rcases hfreq Nc with ⟨m, hm, hms⟩
    refine ⟨Nc, fun n hn => ?_⟩
    have hdiff := (RatQ.abs_lt.mp (hNc n m hn hm)).2
    -- a.seq n - a.seq m < ε and a.seq m ≤ -δ < 0, so a.seq n < ε - δ < ε, hence -ε < -a.seq n
    have hnegδ : -δ < 0 := by
      have h1 := RatQ.neg_le_neg hδ.1; rw [RatQ.neg_zero] at h1
      refine ⟨h1, ?_⟩
      intro heq; apply hδ.2
      have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
    have hm0 : a.seq m < 0 := RatQ.lt_of_le_of_lt hms hnegδ
    have han : a.seq n < ε := by
      have h1 := RatQ.add_lt_add hdiff hm0
      rw [RatQ.add_zero, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at h1
      exact h1
    change -ε < -a.seq n
    refine ⟨RatQ.neg_le_neg han.1, ?_⟩
    intro heq; apply han.2
    have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_neg] at this; exact this.symm

private theorem nonneg_mul {a b : Real} (ha : nonneg a) (hb : nonneg b) : nonneg (a * b) := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  intro ε hε
  rcases a.bounded with ⟨Ba, hBa_pos, hBa⟩
  rcases b.bounded with ⟨Bb, hBb_pos, hBb⟩
  -- Pick δ > 0 with δ * (Ba + Bb) < ε
  have hBpos : (0 : RatQ) < Ba + Bb := RatQ.add_pos hBa_pos hBb_pos
  have hδ : (0 : RatQ) < ε * RatQ.half * RatQ.inv (Ba + Bb) :=
    RatQ.mul_pos (RatQ.mul_pos hε RatQ.half_pos) (RatQ.inv_pos hBpos)
  -- Also ensure δ ≤ Ba so if a.seq n < 0 we have |a.seq n| < δ
  rcases ha _ hδ with ⟨Na, hNa⟩
  rcases hb _ hδ with ⟨Nb, hNb⟩
  refine ⟨max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change -ε < a.seq n * b.seq n
  let δ := ε * RatQ.half * RatQ.inv (Ba + Bb)
  have hδB : δ * (Ba + Bb) < ε := by
    have e1 : δ * (Ba + Bb) = ε * RatQ.half := by
      dsimp [δ]; rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv (Ba + Bb)),
        RatQ.mul_inv_cancel hBpos.2.symm, RatQ.mul_one]
    rw [e1]
    have hlt := RatQ.add_lt_add_left (RatQ.mul_pos hε RatQ.half_pos) (ε * RatQ.half)
    rw [RatQ.add_zero, RatQ.half_add_half] at hlt; exact hlt
  rcases RatQ.le_total 0 (a.seq n) with han | han <;> rcases RatQ.le_total 0 (b.seq n) with hbn | hbn
  · have hmul : 0 ≤ a.seq n * b.seq n := RatQ.mul_nonneg han hbn
    have hnegε : -ε < 0 := by
      have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
      refine ⟨this, fun heq => hε.2 ?_⟩
      have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
    exact RatQ.lt_of_lt_of_le hnegε hmul
  · -- a.seq n ≥ 0, -δ < b.seq n ≤ 0
    have h1' : -b.seq n < δ := by
      have := RatQ.neg_le_neg h2.1; rw [RatQ.neg_neg] at this
      refine ⟨this, fun heq => h2.2 ?_⟩
      have := congrArg Neg.neg heq; rw [RatQ.neg_neg] at this; exact this.symm
    have h2' : a.seq n < Ba + Bb := by
      have haB : a.seq n < Ba := RatQ.lt_of_le_of_lt (RatQ.le_abs_self _) (hBa n)
      have hBa2 : Ba < Ba + Bb := by
        have := RatQ.add_lt_add_left hBb_pos Ba; rw [RatQ.add_zero] at this; exact this
      exact RatQ.lt_trans haB hBa2
    have hprod : a.seq n * (-b.seq n) < δ * (Ba + Bb) := by
      have p1 := RatQ.mul_le_mul_of_nonneg_left h1'.1 han
      have p2 := RatQ.mul_lt_mul_of_pos_right h2' hδ
      rw [RatQ.mul_comm (Ba + Bb) δ] at p2
      exact RatQ.lt_of_le_of_lt p1 p2
    have hlt := RatQ.lt_trans hprod hδB
    rw [RatQ.mul_neg] at hlt
    have hle := RatQ.neg_le_neg hlt.1; rw [RatQ.neg_neg] at hle
    refine ⟨hle, fun heq => hlt.2 ?_⟩
    have := congrArg Neg.neg heq; rw [RatQ.neg_neg] at this; exact this.symm
  · -- -δ < a.seq n ≤ 0, b.seq n ≥ 0
    have h1' : -a.seq n < δ := by
      have := RatQ.neg_le_neg h1.1; rw [RatQ.neg_neg] at this
      refine ⟨this, fun heq => h1.2 ?_⟩
      have := congrArg Neg.neg heq; rw [RatQ.neg_neg] at this; exact this.symm
    have h2' : b.seq n < Ba + Bb := by
      have hbB : b.seq n < Bb := RatQ.lt_of_le_of_lt (RatQ.le_abs_self _) (hBb n)
      have hBb2 : Bb < Ba + Bb := by
        have := RatQ.add_lt_add_right hBa_pos Bb; rw [RatQ.zero_add] at this; exact this
      exact RatQ.lt_trans hbB hBb2
    have hprod : (-a.seq n) * b.seq n < δ * (Ba + Bb) := by
      have p1 := RatQ.mul_le_mul_of_nonneg_right h1'.1 hbn
      have p2 := RatQ.mul_lt_mul_of_pos_left h2' hδ
      exact RatQ.lt_of_le_of_lt p1 p2
    have hlt := RatQ.lt_trans hprod hδB
    rw [RatQ.neg_mul] at hlt
    have hle := RatQ.neg_le_neg hlt.1; rw [RatQ.neg_neg] at hle
    refine ⟨hle, fun heq => hlt.2 ?_⟩
    have := congrArg Neg.neg heq; rw [RatQ.neg_neg] at this; exact this.symm
  · -- both ≤ 0, so product ≥ 0 > -ε
    have han' : 0 ≤ -a.seq n := by have := RatQ.neg_le_neg han; rw [RatQ.neg_zero] at this; exact this
    have hbn' : 0 ≤ -b.seq n := by have := RatQ.neg_le_neg hbn; rw [RatQ.neg_zero] at this; exact this
    have hmul : 0 ≤ a.seq n * b.seq n := by
      have := RatQ.mul_nonneg han' hbn'
      rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg] at this; exact this
    have hnegε : -ε < 0 := by
      have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
      refine ⟨this, fun heq => hε.2 ?_⟩
      have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
    exact RatQ.lt_of_lt_of_le hnegε hmul

theorem le_refl (a : Real) : a ≤ a := by
  change nonneg (a - a); rw [sub_self]; exact nonneg_zero

theorem le_trans {a b c : Real} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change nonneg (c - a)
  have h : c - a = (c - b) + (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [h]; exact nonneg_add hbc hab

theorem le_antisymm {a b : Real} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  have h1 : nonneg (b - a) := hab
  have h2 : nonneg (-(b - a)) := by
    have e : -(b - a) = a - b := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [e]; exact hba
  have h0 := nonneg_antisymm h1 h2
  calc a = a + 0 := (add_zero a).symm
    _ = a + (b - a) := by rw [h0]
    _ = b := by rw [sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]

theorem le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  rcases nonneg_or_neg_nonneg (b - a) with h | h
  · left; exact h
  · right
    have e : -(b - a) = a - b := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [e] at h; exact h

theorem add_le_add_left {a b : Real} (h : a ≤ b) (c : Real) : c + a ≤ c + b := by
  change nonneg ((c + b) - (c + a))
  have e : (c + b) - (c + a) = b - a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_comm c b, add_assoc,
        ← add_assoc c (-c), add_neg_cancel, zero_add]
  rw [e]; exact h

theorem add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right hab c) (add_le_add_left hcd b)

theorem neg_le_neg {a b : Real} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have e2 : (-a + -b) + b = -a := by rw [add_assoc, neg_add_cancel, add_zero]
  rw [e1, e2] at h1; exact h1

theorem sub_nonneg {a b : Real} : (0 : Real) ≤ b - a ↔ a ≤ b := by
  change nonneg ((b - a) - 0) ↔ nonneg (b - a)
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem mul_nonneg {a b : Real} (ha : (0 : Real) ≤ a) (hb : (0 : Real) ≤ b) : (0 : Real) ≤ a * b := by
  have ha' : nonneg a := by
    change nonneg (a - 0) at ha; rw [sub_eq_add_neg, neg_zero, add_zero] at ha; exact ha
  have hb' : nonneg b := by
    change nonneg (b - 0) at hb; rw [sub_eq_add_neg, neg_zero, add_zero] at hb; exact hb
  change nonneg (a * b - 0); rw [sub_eq_add_neg, neg_zero, add_zero]
  exact nonneg_mul ha' hb'

theorem sq_nonneg (a : Real) : (0 : Real) ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have h' : (0 : Real) ≤ -a := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    have := mul_nonneg h' h'
    rw [neg_mul, mul_neg, neg_neg] at this; exact this

theorem mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) : c * a ≤ c * b := by
  have h1 := mul_nonneg hc (sub_nonneg.mpr h)
  rw [mul_sub] at h1; exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem lt_of_le_of_lt {a b c : Real} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans hab hbc.1, ?_⟩
  intro h; subst h; exact hbc.2 (le_antisymm hbc.1 hab)

theorem lt_of_lt_of_le {a b c : Real} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro h; subst h; exact hab.2 (le_antisymm hab.1 hbc)

theorem lt_trans {a b c : Real} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt hab.1 hbc

theorem not_lt_of_le {a b : Real} (h : a ≤ b) : ¬(b < a) :=
  fun hlt => hlt.2 (le_antisymm hlt.1 h)

theorem lt_or_ge (a b : Real) : a < b ∨ b ≤ a := by
  rcases le_total a b with h | h
  · by_cases heq : a = b
    · right; rw [heq]; exact le_refl _
    · left; exact ⟨h, heq⟩
  · right; exact h

theorem add_lt_add_left {a b : Real} (h : a < b) (c : Real) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, ?_⟩
  intro heq; apply h.2
  calc a = (-c + c) + a := by rw [neg_add_cancel, zero_add]
    _ = -c + (c + a) := add_assoc _ _ _
    _ = -c + (c + b) := by rw [heq]
    _ = (-c + c) + b := (add_assoc _ _ _).symm
    _ = b := by rw [neg_add_cancel, zero_add]

theorem add_lt_add_right {a b : Real} (h : a < b) (c : Real) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : Real} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right hab c) (add_lt_add_left hcd b)

theorem add_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a + b := by
  have := add_lt_add ha hb; rw [add_zero] at this; exact this

theorem ofRat_le {p q : RatQ} (h : p ≤ q) : ofRat p ≤ ofRat q := by
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change -ε < q - p
  have hnn : (0 : RatQ) ≤ q - p := RatQ.sub_nonneg.mpr h
  have hneg : -ε < 0 := by
    have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
    refine ⟨this, fun heq => hε.2 ?_⟩
    have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
  exact RatQ.lt_of_lt_of_le hneg hnn

theorem ofRat_lt {p q : RatQ} (h : p < q) : ofRat p < ofRat q := by
  refine ⟨ofRat_le h.1, ?_⟩
  intro heq
  have hq := Quotient.exact heq
  have hdiff : (0 : RatQ) < q - p := by
    refine ⟨RatQ.sub_nonneg.mpr h.1, fun h0 => h.2 ?_⟩
    calc p = p + 0 := (RatQ.add_zero p).symm
      _ = p + (q - p) := by rw [h0]
      _ = q := by rw [RatQ.sub_eq_add_neg, RatQ.add_comm q (-p), ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
  rcases hq (q - p) hdiff with ⟨N, hN⟩
  have hlt := hN N (Nat.le_refl N)
  change RatQ.abs (p - q) < q - p at hlt
  rw [RatQ.abs_sub_comm, RatQ.abs_of_nonneg hdiff.1] at hlt
  exact hlt.2 rfl

theorem ofNat_le {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofRat_le (RatQ.ofNat_le h)

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Real) < ofNat n :=
  ofRat_lt (RatQ.ofNat_pos h)

theorem zero_lt_one : (0 : Real) < 1 := ofRat_lt RatQ.zero_lt_one

theorem pos_iff_cauchy_pos {a : CauchySeq} :
    (0 : Real) < mk a ↔ CauchySeq.pos a := by
  constructor
  · intro ⟨hle, hne⟩
    have hnot : ∃ ε : RatQ, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ RatQ.abs (a.seq n) := by
      apply Classical.byContradiction
      intro hall; apply hne
      apply Quotient.sound
      intro ε hε
      apply Classical.byContradiction
      intro hno; apply hall
      refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction
      intro hno2; apply hno
      refine ⟨N, fun n hn => ?_⟩
      change RatQ.abs (0 - a.seq n) < ε
      have e : (0 : RatQ) - a.seq n = -(a.seq n) := by rw [RatQ.sub_eq_add_neg, RatQ.zero_add]
      rw [e, RatQ.abs_neg]
      rcases RatQ.lt_or_ge (RatQ.abs (a.seq n)) ε with hlt | hge
      · exact hlt
      · exact False.elim (hno2 ⟨n, hn, hge⟩)
    rcases hnot with ⟨ε, hε, hfreq⟩
    have hε2 := RatQ.mul_pos hε RatQ.half_pos
    have hε4 := RatQ.mul_pos hε2 RatQ.half_pos
    rcases a.cauchy _ hε4 with ⟨Nc, hNc⟩
    have hnn : CauchySeq.nonneg a := by
      change nonneg (mk a - 0) at hle
      rw [sub_eq_add_neg, neg_zero, add_zero] at hle; exact hle
    rcases hnn _ hε4 with ⟨Npos, hNpos⟩
    rcases hfreq (max Nc Npos) with ⟨m, hm, hmabs⟩
    have h1 := hNpos m (Nat.le_trans (Nat.le_max_right _ _) hm)
    have ham_ge : ε ≤ a.seq m := by
      rcases RatQ.le_total 0 (a.seq m) with hge0 | hle0
      · rw [RatQ.abs_of_nonneg hge0] at hmabs; exact hmabs
      · rw [RatQ.abs_of_nonpos hle0] at hmabs
        have hlt : -a.seq m < ε * RatQ.half * RatQ.half := by
          have := RatQ.neg_le_neg h1.1; rw [RatQ.neg_neg] at this
          refine ⟨this, fun heq => h1.2 ?_⟩
          have := congrArg Neg.neg heq; rw [RatQ.neg_neg] at this; exact this.symm
        have hε4lt : ε * RatQ.half * RatQ.half < ε := by
          have h1 : ε * RatQ.half * RatQ.half < ε * RatQ.half := by
            have := RatQ.add_lt_add_left hε4 (ε * RatQ.half * RatQ.half)
            rw [RatQ.add_zero, RatQ.half_add_half] at this; exact this
          have h2 : ε * RatQ.half < ε := by
            have := RatQ.add_lt_add_left hε2 (ε * RatQ.half)
            rw [RatQ.add_zero, RatQ.half_add_half] at this; exact this
          exact RatQ.lt_trans h1 h2
        exact False.elim (RatQ.not_lt_of_le hmabs (RatQ.lt_trans hlt hε4lt))
    refine ⟨ε * RatQ.half, hε2, max Nc Npos, fun n hn => ?_⟩
    have hdiff := (RatQ.abs_lt.mp (hNc m n (Nat.le_trans (Nat.le_max_left _ _) hm)
                                         (Nat.le_trans (Nat.le_max_left _ _) hn))).2
    have h4lt2 : ε * RatQ.half * RatQ.half < ε * RatQ.half := by
      have := RatQ.add_lt_add_left hε4 (ε * RatQ.half * RatQ.half)
      rw [RatQ.add_zero, RatQ.half_add_half] at this; exact this
    have hdiff2 := RatQ.lt_trans hdiff h4lt2
    have hsum := RatQ.add_le_add_right (RatQ.neg_le_neg hdiff2.1) (a.seq m)
    have el : -(ε * RatQ.half) + a.seq m = a.seq m - ε * RatQ.half := by
      rw [RatQ.add_comm, ← RatQ.sub_eq_add_neg]
    have er : -(a.seq m - a.seq n) + a.seq m = a.seq n := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm (-a.seq m),
          RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
    rw [el, er] at hsum
    have hlow : ε * RatQ.half ≤ a.seq m - ε * RatQ.half := by
      have htmp := RatQ.add_le_add_right ham_ge (-(ε * RatQ.half))
      have e : ε + -(ε * RatQ.half) = ε * RatQ.half := by
        calc ε + -(ε * RatQ.half)
            = (ε * RatQ.half + ε * RatQ.half) + -(ε * RatQ.half) := by rw [RatQ.half_add_half]
          _ = ε * RatQ.half + (ε * RatQ.half + -(ε * RatQ.half)) := RatQ.add_assoc _ _ _
          _ = ε * RatQ.half := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
      rw [e] at htmp; exact htmp
    exact RatQ.le_trans hlow hsum
  · intro ⟨δ, hδ, N, hN⟩
    constructor
    · change nonneg (mk a - 0)
      rw [sub_eq_add_neg, neg_zero, add_zero]
      intro ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hneg : -ε < 0 := by
        have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
        refine ⟨this, fun heq => hε.2 ?_⟩
        have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
      exact RatQ.lt_of_lt_of_le (RatQ.lt_trans hneg hδ) (hN n hn)
    · intro heq
      have hq := Quotient.exact heq
      rcases hq δ hδ with ⟨M, hM⟩
      have h1 := hN (max N M) (Nat.le_max_left _ _)
      have h2 := hM (max N M) (Nat.le_max_right _ _)
      change RatQ.abs (0 - a.seq (max N M)) < δ at h2
      have e : (0 : RatQ) - a.seq (max N M) = -(a.seq (max N M)) := by
        rw [RatQ.sub_eq_add_neg, RatQ.zero_add]
      rw [e, RatQ.abs_neg, RatQ.abs_of_nonneg (RatQ.le_trans hδ.1 h1)] at h2
      exact RatQ.not_lt_of_le h1 h2

theorem mul_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a * b := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  have ha' := pos_iff_cauchy_pos.mp ha
  have hb' := pos_iff_cauchy_pos.mp hb
  change (0 : Real) < mk (CauchySeq.mul a b)
  rw [pos_iff_cauchy_pos]
  rcases ha' with ⟨δa, hδa, Na, hNa⟩
  rcases hb' with ⟨δb, hδb, Nb, hNb⟩
  refine ⟨δa * δb, RatQ.mul_pos hδa hδb, max Na Nb, fun n hn => ?_⟩
  have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
  exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right h1 hδb.1)
                      (RatQ.mul_le_mul_of_nonneg_left h2 (RatQ.le_trans hδa.1 h1))

theorem mul_lt_mul_of_pos_left {a b c : Real} (h : a < b) (hc : (0 : Real) < c) : c * a < c * b := by
  have hba : (0 : Real) < b - a := by
    refine ⟨sub_nonneg.mpr h.1, fun h0 => h.2 ?_⟩
    calc a = a + 0 := (add_zero a).symm
      _ = a + (b - a) := by rw [h0]
      _ = b := by rw [sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
  have hm := mul_pos hc hba
  rw [mul_sub] at hm
  refine ⟨sub_nonneg.mp hm.1, fun heq => hm.2 ?_⟩
  rw [heq, sub_self]

theorem mul_lt_mul_of_pos_right {a b c : Real} (h : a < b) (hc : (0 : Real) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem le_of_mul_le_mul_right {a b c : Real} (h : a * c ≤ b * c) (hc : (0 : Real) < c) : a ≤ b := by
  rcases lt_or_ge b a with hlt | hle
  · exact False.elim (not_lt_of_le h (mul_lt_mul_of_pos_right hlt hc))
  · exact hle

theorem le_of_mul_le_mul_left {a b c : Real} (h : c * a ≤ c * b) (hc : (0 : Real) < c) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h; exact le_of_mul_le_mul_right h hc

theorem lt_of_mul_lt_mul_right {a b c : Real} (h : a * c < b * c) (hc : (0 : Real) ≤ c) : a < b := by
  rcases lt_or_ge a b with hlt | hge
  · exact hlt
  · exact False.elim (not_lt_of_le (mul_le_mul_of_nonneg_right hge hc) h)

theorem eq_zero_of_sq_eq_zero {a : Real} (h : a * a = 0) : a = 0 := by
  rcases lt_or_ge 0 a with hpos | hle
  · exact False.elim ((mul_pos hpos hpos).2 h.symm)
  · rcases lt_or_ge a 0 with hneg | hge
    · have hpos : (0 : Real) < -a := by
        refine ⟨by have := neg_le_neg hneg.1; rw [neg_zero] at this; exact this, fun heq => hneg.2 ?_⟩
        have := congrArg Neg.neg heq; rw [neg_neg, neg_zero] at this; exact this.symm
      have hmul := mul_pos hpos hpos
      rw [neg_mul, mul_neg, neg_neg] at hmul
      exact False.elim (hmul.2 h.symm)
    · exact le_antisymm hle hge

theorem exists_nat_gt (a : Real) : ∃ N : Nat, a < ofNat N := by
  refine Quotient.inductionOn a fun a => ?_
  rcases a.bounded with ⟨B, _, hB⟩
  rcases RatQ.exists_nat_gt (B + 1) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have hdiff : (0 : Real) < ofNat N - mk a := by
    change (0 : Real) < mk (CauchySeq.add (CauchySeq.const (RatQ.ofNat N)) (CauchySeq.neg a))
    rw [pos_iff_cauchy_pos]
    refine ⟨1, RatQ.zero_lt_one, 0, fun n _ => ?_⟩
    change (1 : RatQ) ≤ RatQ.ofNat N + -(a.seq n)
    have haB : a.seq n < B := RatQ.lt_of_le_of_lt (RatQ.le_abs_self _) (hB n)
    have h1 : B + 1 ≤ RatQ.ofNat N := hN.1
    have h2 : a.seq n + 1 ≤ RatQ.ofNat N :=
      RatQ.le_trans (RatQ.add_le_add_right haB.1 1) h1
    have h3 := RatQ.add_le_add_right h2 (-a.seq n)
    rw [RatQ.add_comm (a.seq n) 1, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h3
    exact h3
  refine ⟨sub_nonneg.mp hdiff.1, fun heq => hdiff.2 ?_⟩
  have heq' : mk a = ofNat N := heq
  rw [← heq', sub_self]

noncomputable def abs (x : Real) : Real :=
  if @Decidable.decide ((0 : Real) ≤ x) (Classical.propDecidable _) then x else -x

theorem abs_of_nonneg {x : Real} (h : (0 : Real) ≤ x) : abs x = x := by
  unfold abs; simp [h]

theorem abs_of_nonpos {x : Real} (h : x ≤ 0) : abs x = -x := by
  unfold abs
  by_cases h0 : (0 : Real) ≤ x
  · have hx : x = 0 := le_antisymm h h0
    subst hx; simp [le_refl, neg_zero]
  · simp [h0]

theorem abs_nonneg (x : Real) : (0 : Real) ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_nonpos h]; have := neg_le_neg h; rw [neg_zero] at this; exact this

theorem abs_sq (x : Real) : abs x * abs x = x * x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_mul, mul_neg, neg_neg]

theorem le_abs_self (x : Real) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · exact le_trans h (abs_nonneg x)

theorem neg_le_abs_self (x : Real) : -x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have := neg_le_neg h; rw [neg_zero] at this; exact le_trans this h
  · rw [abs_of_nonpos h]; exact le_refl (-x)

theorem mul_le_abs_mul_abs (x y : Real) : x * y ≤ abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact le_refl _
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, mul_neg]
    have h1 : x * y ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hy hx; rw [mul_zero] at this; exact this
    have h2 : 0 ≤ -(x * y) := by have := neg_le_neg h1; rw [neg_zero] at this; exact this
    exact le_trans h1 h2
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, neg_mul]
    have h1 : x * y ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hx hy; rw [zero_mul] at this; exact this
    have h2 : 0 ≤ -(x * y) := by have := neg_le_neg h1; rw [neg_zero] at this; exact this
    exact le_trans h1 h2
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, neg_mul, mul_neg, neg_neg]; exact le_refl _

theorem add_sq_le_abs (x y : Real) : (x + y) * (x + y) ≤ (abs x + abs y) * (abs x + abs y) := by
  have e1 : (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := by
    rw [left_distrib, right_distrib, right_distrib, mul_comm y x, add_assoc, ← add_assoc (x * y), ← add_assoc]
  have e2 : (abs x + abs y) * (abs x + abs y) =
            abs x * abs x + (abs x * abs y + abs x * abs y) + abs y * abs y := by
    rw [left_distrib, right_distrib, right_distrib, mul_comm (abs y) (abs x), add_assoc, ← add_assoc (abs x * abs y), ← add_assoc]
  rw [e1, e2, abs_sq, abs_sq]
  have hxy := mul_le_abs_mul_abs x y
  exact add_le_add_right (add_le_add_left (add_le_add hxy hxy) (x * x)) (y * y)

theorem two_mul_half : (2 : Real) * ofRat RatQ.half = 1 := by
  have h : (2 : Real) = ofRat 2 := rfl
  rw [h, ← ofRat_mul, RatQ.two_mul_half]; rfl

theorem half_pos : (0 : Real) < ofRat RatQ.half := ofRat_lt RatQ.half_pos

-- Concrete square root via bisection on Cauchy sequences
private noncomputable def bisectPair (a : Real) (N : Nat) : Nat → RatQ × RatQ
  | 0 => (0, RatQ.ofNat N)
  | k + 1 =>
    let l := (bisectPair a N k).1
    let r := (bisectPair a N k).2
    let m := (l + r) * RatQ.half
    if @Decidable.decide (ofRat m * ofRat m ≤ a) (Classical.propDecidable _) then (m, r)
    else (l, m)

private theorem bisect_gap (a : Real) (N : Nat) (k : Nat) :
    (bisectPair a N k).2 - (bisectPair a N k).1 =
    RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k)) := by
  induction k with
  | zero =>
    change RatQ.ofNat N - 0 = RatQ.ofNat N * RatQ.inv (RatQ.ofNat 1)
    have h1 : RatQ.inv (1 : RatQ) = 1 := by
      have := RatQ.mul_inv_cancel (RatQ.zero_lt_one.2.symm)
      rw [RatQ.one_mul] at this; exact this
    rw [RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
    change RatQ.ofNat N = RatQ.ofNat N * RatQ.inv 1
    rw [h1, RatQ.mul_one]
  | succ k ih =>
    let l := (bisectPair a N k).1
    let r := (bisectPair a N k).2
    let m := (l + r) * RatQ.half
    have hinv_step : RatQ.inv (RatQ.ofNat (2 ^ (k + 1))) = RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half := by
      have hpos : (0 : RatQ) < RatQ.ofNat (2 ^ (k + 1)) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
      have hposk : (0 : RatQ) < RatQ.ofNat (2 ^ k) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
      have h2k : RatQ.ofNat (2 ^ (k + 1)) = RatQ.ofNat (2 ^ k) * 2 := by
        rw [Nat.pow_succ, RatQ.ofNat_mul]; rfl
      have hmul : RatQ.ofNat (2 ^ (k + 1)) * (RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half) = 1 := by
        calc RatQ.ofNat (2 ^ (k + 1)) * (RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half)
            = (RatQ.ofNat (2 ^ k) * 2) * (RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half) := by rw [h2k]
          _ = (RatQ.ofNat (2 ^ k) * RatQ.inv (RatQ.ofNat (2 ^ k))) * (2 * RatQ.half) := by
                rw [RatQ.mul_assoc, RatQ.mul_assoc, RatQ.mul_comm (2 : RatQ), RatQ.mul_assoc,
                    RatQ.mul_comm RatQ.half (2 : RatQ), ← RatQ.mul_assoc]
          _ = 1 * 1 := by rw [RatQ.mul_inv_cancel hposk.2.symm, RatQ.two_mul_half]
          _ = 1 := RatQ.one_mul 1
      calc RatQ.inv (RatQ.ofNat (2 ^ (k + 1)))
          = RatQ.inv (RatQ.ofNat (2 ^ (k + 1))) * 1 := (RatQ.mul_one _).symm
        _ = RatQ.inv (RatQ.ofNat (2 ^ (k + 1))) * (RatQ.ofNat (2 ^ (k + 1)) * (RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half)) := by rw [hmul]
        _ = (RatQ.ofNat (2 ^ (k + 1)) * RatQ.inv (RatQ.ofNat (2 ^ (k + 1)))) * (RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half) := by
              rw [← RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv _)]
        _ = RatQ.inv (RatQ.ofNat (2 ^ k)) * RatQ.half := by rw [RatQ.mul_inv_cancel hpos.2.symm, RatQ.one_mul]
    have hdiff_r : r - m = (r - l) * RatQ.half := by
      dsimp [m]
      calc r - (l + r) * RatQ.half
          = (r * RatQ.half + r * RatQ.half) + (-(r * RatQ.half) + -(l * RatQ.half)) := by
              rw [RatQ.half_add_half, RatQ.sub_eq_add_neg, RatQ.right_distrib, RatQ.neg_add,
                  RatQ.add_comm (-(l * RatQ.half))]
        _ = r * RatQ.half + ((r * RatQ.half + -(r * RatQ.half)) + -(l * RatQ.half)) := by
              rw [RatQ.add_assoc, RatQ.add_assoc]
        _ = r * RatQ.half + -(l * RatQ.half) := by
              rw [RatQ.add_neg_cancel, RatQ.zero_add]
        _ = (r - l) * RatQ.half := by
              rw [RatQ.sub_eq_add_neg, RatQ.right_distrib, RatQ.neg_mul]
    have hdiff_l : m - l = (r - l) * RatQ.half := by
      dsimp [m]
      calc (l + r) * RatQ.half - l
          = (r * RatQ.half + l * RatQ.half) + (-(l * RatQ.half) + -(l * RatQ.half)) := by
              rw [RatQ.add_comm l r, RatQ.right_distrib, RatQ.sub_eq_add_neg, ← RatQ.neg_add, RatQ.half_add_half]
        _ = r * RatQ.half + ((l * RatQ.half + -(l * RatQ.half)) + -(l * RatQ.half)) := by
              rw [RatQ.add_assoc, RatQ.add_assoc]
        _ = r * RatQ.half + -(l * RatQ.half) := by
              rw [RatQ.add_neg_cancel, RatQ.zero_add]
        _ = (r - l) * RatQ.half := by
              rw [RatQ.sub_eq_add_neg, RatQ.right_distrib, RatQ.neg_mul]
    have hstep : bisectPair a N (k + 1) =
        if @Decidable.decide (ofRat m * ofRat m ≤ a) (Classical.propDecidable _) then (m, r) else (l, m) := rfl
    rw [hstep]
    split
    · change r - m = _
      rw [hdiff_r, ih, RatQ.mul_assoc, ← hinv_step]
    · change m - l = _
      rw [hdiff_l, ih, RatQ.mul_assoc, ← hinv_step]

private theorem bisect_bounds (a : Real) (N : Nat) (ha0 : (0 : Real) ≤ a)
    (haN : a ≤ ofNat N * ofNat N) (k : Nat) :
    (0 : RatQ) ≤ (bisectPair a N k).1 ∧
    (bisectPair a N k).1 ≤ (bisectPair a N k).2 ∧
    (bisectPair a N k).2 ≤ RatQ.ofNat N ∧
    ofRat (bisectPair a N k).1 * ofRat (bisectPair a N k).1 ≤ a ∧
    a ≤ ofRat (bisectPair a N k).2 * ofRat (bisectPair a N k).2 := by
  induction k with
  | zero =>
    refine ⟨RatQ.le_refl 0, RatQ.ofNat_le (Nat.zero_le N), RatQ.le_refl _, ?_, haN⟩
    change (0 : Real) * 0 ≤ a; rw [zero_mul]; exact ha0
  | succ k ih =>
    rcases ih with ⟨h0, hlr, hrN, hl2, hr2⟩
    let l := (bisectPair a N k).1
    let r := (bisectPair a N k).2
    let m := (l + r) * RatQ.half
    have hlm : l ≤ m := by
      have h1 := RatQ.add_le_add_left hlr l
      have h2 := RatQ.mul_le_mul_of_nonneg_right h1 RatQ.half_pos.1
      rw [RatQ.right_distrib l l, RatQ.half_add_half] at h2; exact h2
    have hmr : m ≤ r := by
      have h1 := RatQ.add_le_add_right hlr r
      have h2 := RatQ.mul_le_mul_of_nonneg_right h1 RatQ.half_pos.1
      rw [RatQ.right_distrib r r, RatQ.half_add_half] at h2; exact h2
    have hstep : bisectPair a N (k + 1) =
        if @Decidable.decide (ofRat m * ofRat m ≤ a) (Classical.propDecidable _) then (m, r) else (l, m) := rfl
    rw [hstep]
    by_cases hc : ofRat m * ofRat m ≤ a
    · have hdec : @Decidable.decide (ofRat m * ofRat m ≤ a) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hc
      rw [hdec]; simp only [↓reduceIte]
      exact ⟨RatQ.le_trans h0 hlm, hmr, hrN, hc, hr2⟩
    · have hdec : @Decidable.decide (ofRat m * ofRat m ≤ a) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hc
      rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : a ≤ ofRat m * ofRat m := by
        rcases le_total a (ofRat m * ofRat m) with h | h
        · exact h
        · exact False.elim (hc h)
      exact ⟨h0, hlm, RatQ.le_trans hmr hrN, hl2, hge⟩

private theorem bisect_mono (a : Real) (N : Nat) (ha0 : (0 : Real) ≤ a)
    (haN : a ≤ ofNat N * ofNat N) :
    ∀ k j, k ≤ j →
      (bisectPair a N k).1 ≤ (bisectPair a N j).1 ∧
      (bisectPair a N j).2 ≤ (bisectPair a N k).2 := by
  intro k j hkj
  induction hkj with
  | refl => exact ⟨RatQ.le_refl _, RatQ.le_refl _⟩
  | @step m _ ih =>
    rcases bisect_bounds a N ha0 haN m with ⟨_, hlr, _, _, _⟩
    let l := (bisectPair a N m).1
    let r := (bisectPair a N m).2
    let mid := (l + r) * RatQ.half
    have hlm : l ≤ mid := by
      have h2 := RatQ.mul_le_mul_of_nonneg_right (RatQ.add_le_add_left hlr l) RatQ.half_pos.1
      rw [RatQ.right_distrib l l, RatQ.half_add_half] at h2; exact h2
    have hmr : mid ≤ r := by
      have h2 := RatQ.mul_le_mul_of_nonneg_right (RatQ.add_le_add_right hlr r) RatQ.half_pos.1
      rw [RatQ.right_distrib r r, RatQ.half_add_half] at h2; exact h2
    have hstep : (bisectPair a N (m + 1)).1 ≥ l ∧ (bisectPair a N (m + 1)).2 ≤ r := by
      have hdef : bisectPair a N (m + 1) =
          if @Decidable.decide (ofRat mid * ofRat mid ≤ a) (Classical.propDecidable _) then (mid, r) else (l, mid) := rfl
      rw [hdef]
      split
      · exact ⟨hlm, RatQ.le_refl _⟩
      · exact ⟨RatQ.le_refl _, hmr⟩
    exact ⟨RatQ.le_trans ih.1 hstep.1, RatQ.le_trans hstep.2 ih.2⟩

theorem exists_sqrt {a : Real} (ha : (0 : Real) ≤ a) : ∃ s : Real, (0 : Real) ≤ s ∧ s * s = a := by
  rcases exists_nat_gt a with ⟨N0, hN0⟩
  let N := N0 + 1
  have hNpos : 0 < N := by omega
  have haN : a ≤ ofNat N * ofNat N := by
    have h1 : a ≤ ofNat N := le_trans hN0.1 (ofNat_le (show N0 ≤ N by omega))
    have h2 : (1 : Real) ≤ ofNat N := ofNat_le (show 1 ≤ N by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 (ofNat_le (Nat.zero_le N))
    rw [mul_one] at h3
    exact le_trans h1 h3
  have hcauchy : IsCauchy (fun k => (bisectPair a N k).1) := by
    intro ε hε
    rcases RatQ.exists_pow_two_gt (RatQ.ofNat N * RatQ.inv ε) with ⟨K, hK⟩
    refine ⟨K, fun m n hm hn => ?_⟩
    have hbound : ∀ i j, K ≤ i → i ≤ j →
        RatQ.abs ((bisectPair a N j).1 - (bisectPair a N i).1) < ε := by
      intro i j hi hij
      have hmono := bisect_mono a N ha haN i j hij
      have hbj := bisect_bounds a N ha haN j
      have hle1 : (bisectPair a N j).1 ≤ (bisectPair a N i).2 := RatQ.le_trans hbj.2.1 hmono.2
      have hsub_nn : (0 : RatQ) ≤ (bisectPair a N j).1 - (bisectPair a N i).1 :=
        RatQ.sub_nonneg.mpr hmono.1
      rw [RatQ.abs_of_nonneg hsub_nn]
      have hsub_le : (bisectPair a N j).1 - (bisectPair a N i).1 ≤
                     (bisectPair a N i).2 - (bisectPair a N i).1 :=
        RatQ.add_le_add_right hle1 _
      have hK_le_i : (bisectPair a N i).2 - (bisectPair a N i).1 ≤
                     (bisectPair a N K).2 - (bisectPair a N K).1 := by
        have hKi := bisect_mono a N ha haN K i hi
        exact RatQ.add_le_add hKi.2 (RatQ.neg_le_neg hKi.1)
      have hgap := bisect_gap a N K
      have hlt : RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ K)) < ε := by
        have h2pos : (0 : RatQ) < RatQ.ofNat (2 ^ K) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
        have h1 := RatQ.mul_lt_mul_of_pos_right hK hε
        rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv ε) ε, RatQ.mul_inv_cancel hε.2.symm, RatQ.mul_one] at h1
        have h2 := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos h2pos)
        rw [RatQ.mul_comm (RatQ.ofNat (2 ^ K)) ε, RatQ.mul_assoc,
            RatQ.mul_inv_cancel h2pos.2.symm, RatQ.mul_one] at h2
        exact h2
      rw [← hgap] at hlt
      exact RatQ.lt_of_le_of_lt (RatQ.le_trans hsub_le hK_le_i) hlt
    by_cases hmn : m ≤ n
    · rw [RatQ.abs_sub_comm]; exact hbound m n hm hmn
    · exact hbound n m hn (by omega)
  let seqS : CauchySeq := ⟨fun k => (bisectPair a N k).1, hcauchy⟩
  let s : Real := Quotient.mk CauchySeq.setoid seqS
  refine ⟨s, ?_, ?_⟩
  · -- 0 ≤ s
    change nonneg (s - 0); rw [sub_eq_add_neg, neg_zero, add_zero]
    intro ε hε; refine ⟨0, fun k _ => ?_⟩
    have h0 := (bisect_bounds a N ha haN k).1
    have hneg : -ε < 0 := by
      have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
      refine ⟨this, fun heq => hε.2 ?_⟩
      have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
    exact RatQ.lt_of_lt_of_le hneg h0
  · -- s * s = a: show s * s ≤ a and a ≤ s * s
    have hs_le_r : ∀ k, s ≤ ofRat (bisectPair a N k).2 := by
      intro k
      change nonneg (ofRat (bisectPair a N k).2 - s)
      intro ε hε; refine ⟨k, fun j hj => ?_⟩
      have hmono := bisect_mono a N ha haN k j hj
      have hbj := bisect_bounds a N ha haN j
      have hle : (bisectPair a N j).1 ≤ (bisectPair a N k).2 := RatQ.le_trans hbj.2.1 hmono.2
      change -ε < (bisectPair a N k).2 - (bisectPair a N j).1
      have hneg : -ε < 0 := by
        have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
        refine ⟨this, fun heq => hε.2 ?_⟩
        have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
      exact RatQ.lt_of_lt_of_le hneg (RatQ.sub_nonneg.mpr hle)
    have hl_le_s : ∀ k, ofRat (bisectPair a N k).1 ≤ s := by
      intro k
      change nonneg (s - ofRat (bisectPair a N k).1)
      intro ε hε; refine ⟨k, fun j hj => ?_⟩
      have hmono := bisect_mono a N ha haN k j hj
      change -ε < (bisectPair a N j).1 - (bisectPair a N k).1
      have hneg : -ε < 0 := by
        have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
        refine ⟨this, fun heq => hε.2 ?_⟩
        have := congrArg Neg.neg heq; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
      exact RatQ.lt_of_lt_of_le hneg (RatQ.sub_nonneg.mpr hmono.1)
    have hgap_sq : ∀ k, ofRat (bisectPair a N k).2 * ofRat (bisectPair a N k).2 -
                        ofRat (bisectPair a N k).1 * ofRat (bisectPair a N k).1 ≤
                        ofRat (2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k))) := by
      intro k
      have hb := bisect_bounds a N ha haN k
      let l := (bisectPair a N k).1
      let r := (bisectPair a N k).2
      have hsum : l + r ≤ 2 * RatQ.ofNat N := by
        have h1 : l ≤ RatQ.ofNat N := RatQ.le_trans hb.2.1 hb.2.2.1
        have h2 : l + r ≤ RatQ.ofNat N + RatQ.ofNat N := RatQ.add_le_add h1 hb.2.2.1
        have e : (2 : RatQ) * RatQ.ofNat N = RatQ.ofNat N + RatQ.ofNat N := by
          have : (2 : RatQ) = 1 + 1 := by
            apply Quotient.sound
            change (2 : Int) * ((1 * 1 : Nat) : Int) = ((1 : Int) * (1 : Nat) + (1 : Int) * (1 : Nat)) * (1 : Nat)
            omega
          rw [this, RatQ.right_distrib, RatQ.one_mul]
        rw [e]; exact h2
      have hprod : (r - l) * (l + r) ≤ (RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k))) * (2 * RatQ.ofNat N) := by
        have hrl_nn : (0 : RatQ) ≤ r - l := RatQ.sub_nonneg.mpr hb.2.1
        rw [← bisect_gap a N k]
        exact RatQ.mul_le_mul_of_nonneg_left hsum hrl_nn
      have e1 : (r - l) * (l + r) = r * r - l * l := by
        calc (r - l) * (l + r)
            = r * l + r * r + (-(l * l) + -(r * l)) := by
                rw [RatQ.sub_eq_add_neg, RatQ.right_distrib, RatQ.left_distrib, RatQ.left_distrib,
                    RatQ.neg_mul, RatQ.neg_mul, RatQ.mul_comm l r]
          _ = (r * l + -(r * l)) + (r * r + -(l * l)) := by
                rw [RatQ.add_assoc, RatQ.add_comm (-(l * l)), ← RatQ.add_assoc (r * r),
                    RatQ.add_comm (r * r) (-(r * l)), RatQ.add_assoc (-(r * l)), ← RatQ.add_assoc]
          _ = r * r - l * l := by rw [RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
      have e2 : (RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k))) * (2 * RatQ.ofNat N) =
                2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k)) := by
        calc (RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k))) * (2 * RatQ.ofNat N)
            = (2 * RatQ.ofNat N) * (RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k))) := RatQ.mul_comm _ _
          _ = 2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ k)) := (RatQ.mul_assoc _ _ _).symm
      rw [e1, e2] at hprod
      rw [← ofRat_mul, ← ofRat_mul, ← ofRat_sub]
      exact ofRat_le hprod
    have hle1 : s * s ≤ a := by
      rcases le_total (s * s) a with h | h
      · exact h
      · by_cases heq : s * s = a
        · rw [heq]; exact le_refl a
        · have hpos : (0 : Real) < s * s - a := by
            refine ⟨sub_nonneg.mpr h, fun h0 => heq ?_⟩
            calc s * s = a + (s * s - a) := by
                  rw [sub_eq_add_neg, add_comm (s * s) (-a), ← add_assoc, add_neg_cancel, zero_add]
              _ = a := by rw [← h0, add_zero]
          have hex : ∃ δ : RatQ, 0 < δ ∧ ofRat δ ≤ s * s - a := by
            rcases Quotient.exists_rep (s * s - a) with ⟨c, hc⟩
            have hc' : mk c = s * s - a := hc
            rw [← hc'] at hpos ⊢
            rcases pos_iff_cauchy_pos.mp hpos with ⟨δ, hδ, M, hM⟩
            refine ⟨δ, hδ, ?_⟩
            change nonneg (mk c - ofRat δ)
            intro ε hε; refine ⟨M, fun n hn => ?_⟩
            change -ε < c.seq n - δ
            have hneg : -ε < 0 := by
              have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
              refine ⟨this, fun h0 => hε.2 ?_⟩
              have := congrArg Neg.neg h0; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
            exact RatQ.lt_of_lt_of_le hneg (RatQ.sub_nonneg.mpr (hM n hn))
          rcases hex with ⟨δ, hδ, hδle⟩
          rcases RatQ.exists_pow_two_gt (2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv δ) with ⟨K, hK⟩
          have h2pos : (0 : RatQ) < RatQ.ofNat (2 ^ K) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
          have hltq : 2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ K)) < δ := by
            have h1 := RatQ.mul_lt_mul_of_pos_right hK hδ
            rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv δ) δ, RatQ.mul_inv_cancel hδ.2.symm, RatQ.mul_one] at h1
            have h2 := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos h2pos)
            rw [RatQ.mul_comm (RatQ.ofNat (2 ^ K)) δ, RatQ.mul_assoc δ,
                RatQ.mul_inv_cancel h2pos.2.symm, RatQ.mul_one] at h2
            exact h2
          have hb := bisect_bounds a N ha haN K
          have hs0 : (0 : Real) ≤ s := by
            exact le_trans (ofRat_le hb.1) (hl_le_s K)
          have hss : s * s ≤ ofRat (bisectPair a N K).2 * ofRat (bisectPair a N K).2 :=
            le_trans (mul_le_mul_of_nonneg_left (hs_le_r K) hs0)
                     (mul_le_mul_of_nonneg_right (hs_le_r K) (ofRat_le (RatQ.le_trans hb.1 hb.2.1)))
          have hdiff : s * s - a ≤ ofRat (bisectPair a N K).2 * ofRat (bisectPair a N K).2 -
                                   ofRat (bisectPair a N K).1 * ofRat (bisectPair a N K).1 :=
            add_le_add hss (neg_le_neg hb.2.2.2.1)
          have hcontra := lt_of_le_of_lt (le_trans hδle (le_trans hdiff (hgap_sq K))) (ofRat_lt hltq)
          exact False.elim (hcontra.2 rfl)
    have hle2 : a ≤ s * s := by
      rcases le_total a (s * s) with h | h
      · exact h
      · by_cases heq : a = s * s
        · rw [heq]; exact le_refl _
        · have hpos : (0 : Real) < a - s * s := by
            refine ⟨sub_nonneg.mpr h, fun h0 => heq ?_⟩
            calc a = s * s + (a - s * s) := by
                  rw [sub_eq_add_neg, add_comm a (-(s * s)), ← add_assoc, add_neg_cancel, zero_add]
              _ = s * s := by rw [← h0, add_zero]
          have hex : ∃ δ : RatQ, 0 < δ ∧ ofRat δ ≤ a - s * s := by
            rcases Quotient.exists_rep (a - s * s) with ⟨c, hc⟩
            have hc' : mk c = a - s * s := hc
            rw [← hc'] at hpos ⊢
            rcases pos_iff_cauchy_pos.mp hpos with ⟨δ, hδ, M, hM⟩
            refine ⟨δ, hδ, ?_⟩
            change nonneg (mk c - ofRat δ)
            intro ε hε; refine ⟨M, fun n hn => ?_⟩
            change -ε < c.seq n - δ
            have hneg : -ε < 0 := by
              have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
              refine ⟨this, fun h0 => hε.2 ?_⟩
              have := congrArg Neg.neg h0; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
            exact RatQ.lt_of_lt_of_le hneg (RatQ.sub_nonneg.mpr (hM n hn))
          rcases hex with ⟨δ, hδ, hδle⟩
          rcases RatQ.exists_pow_two_gt (2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv δ) with ⟨K, hK⟩
          have h2pos : (0 : RatQ) < RatQ.ofNat (2 ^ K) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
          have hltq : 2 * RatQ.ofNat N * RatQ.ofNat N * RatQ.inv (RatQ.ofNat (2 ^ K)) < δ := by
            have h1 := RatQ.mul_lt_mul_of_pos_right hK hδ
            rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv δ) δ, RatQ.mul_inv_cancel hδ.2.symm, RatQ.mul_one] at h1
            have h2 := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos h2pos)
            rw [RatQ.mul_comm (RatQ.ofNat (2 ^ K)) δ, RatQ.mul_assoc δ,
                RatQ.mul_inv_cancel h2pos.2.symm, RatQ.mul_one] at h2
            exact h2
          have hb := bisect_bounds a N ha haN K
          have hs0 : (0 : Real) ≤ s := le_trans (ofRat_le hb.1) (hl_le_s K)
          have hll : ofRat (bisectPair a N K).1 * ofRat (bisectPair a N K).1 ≤ s * s :=
            le_trans (mul_le_mul_of_nonneg_left (hl_le_s K) (ofRat_le hb.1))
                     (mul_le_mul_of_nonneg_right (hl_le_s K) hs0)
          have hdiff : a - s * s ≤ ofRat (bisectPair a N K).2 * ofRat (bisectPair a N K).2 -
                                   ofRat (bisectPair a N K).1 * ofRat (bisectPair a N K).1 :=
            add_le_add hb.2.2.2.2 (neg_le_neg hll)
          have hcontra := lt_of_le_of_lt (le_trans hδle (le_trans hdiff (hgap_sq K))) (ofRat_lt hltq)
          exact False.elim (hcontra.2 rfl)
    exact le_antisymm hle1 hle2

theorem exists_pos_rat_le {a : Real} (ha : (0 : Real) < a) :
    ∃ δ : RatQ, 0 < δ ∧ ofRat δ ≤ a := by
  rcases Quotient.exists_rep a with ⟨c, hc⟩
  have hc' : mk c = a := hc
  rw [← hc'] at ha ⊢
  rcases pos_iff_cauchy_pos.mp ha with ⟨δ, hδ, M, hM⟩
  refine ⟨δ, hδ, ?_⟩
  change nonneg (mk c - ofRat δ)
  intro ε hε; refine ⟨M, fun n hn => ?_⟩
  change -ε < c.seq n - δ
  have hneg : -ε < 0 := by
    have := RatQ.neg_le_neg hε.1; rw [RatQ.neg_zero] at this
    refine ⟨this, fun h0 => hε.2 ?_⟩
    have := congrArg Neg.neg h0; rw [RatQ.neg_neg, RatQ.neg_zero] at this; exact this.symm
  exact RatQ.lt_of_lt_of_le hneg (RatQ.sub_nonneg.mpr (hM n hn))

theorem two_mul_eq_add (x : Real) : (2 : Real) * x = x + x := by
  have h2 : (2 : Real) = 1 + 1 := by
    change ofNat 2 = ofNat 1 + ofNat 1
    rw [← ofNat_add]
  rw [h2, right_distrib, one_mul]

theorem mul_two_eq_add (x : Real) : x * (2 : Real) = x + x := by
  rw [mul_comm, two_mul_eq_add]

theorem cancel_two {a b : Real} (h : (2 : Real) * a = 2 * b) : a = b := by
  have h1 := congrArg (fun x => ofRat RatQ.half * x) h
  rw [← mul_assoc, ← mul_assoc, mul_comm (ofRat RatQ.half) 2, two_mul_half, one_mul, one_mul] at h1
  exact h1

theorem le_of_two_mul_le {a b : Real} (h : (2 : Real) * a ≤ 2 * b) : a ≤ b :=
  le_of_mul_le_mul_left h (ofNat_pos (show 0 < 2 by omega))

theorem lt_of_two_mul_lt {a b : Real} (h : (2 : Real) * a < 2 * b) : a < b := by
  rcases lt_or_ge a b with hlt | hge
  · exact hlt
  · exact False.elim (not_lt_of_le (mul_le_mul_of_nonneg_left hge (ofNat_le (show 0 ≤ 2 by omega))) h)

theorem add_four (a b c d : Real) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

end Real

/-! ## Part 3: Finite Sums, Cardinalities, and Simple Graphs -/

def finSum : (n : Nat) → (Fin n → Real) → Real
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

def finCard : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => finCard n (fun i => P i.castSucc) + if P (Fin.last n) then 1 else 0

theorem finSum_congr {n : Nat} {f g : Fin n → Real} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => unfold finSum; rw [ih, Real.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → Real) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => unfold finSum; exact (Real.add_zero 0).symm
  | succ m ih =>
    unfold finSum; dsimp only
    rw [ih, Real.add_four]

theorem finSum_sub {n : Nat} (f g : Fin n → Real) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => unfold finSum; rw [Real.sub_self]
  | succ m ih =>
    unfold finSum; dsimp only
    rw [ih, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.add_four]

theorem finSum_mul_left {n : Nat} (c : Real) (f : Fin n → Real) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => unfold finSum; exact (Real.mul_zero c).symm
  | succ m ih =>
    unfold finSum
    rw [ih, ← Real.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → Real) (c : Real) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => unfold finSum; exact (Real.zero_mul c).symm
  | succ m ih =>
    unfold finSum
    rw [ih, ← Real.right_distrib]

theorem finSum_nonneg {n : Nat} {f : Fin n → Real} (h : ∀ i, (0 : Real) ≤ f i) :
    (0 : Real) ≤ finSum n f := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ m ih =>
    unfold finSum
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    have h3 := Real.add_le_add h1 h2
    rw [Real.add_zero] at h3; exact h3

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Real} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ m ih =>
    unfold finSum
    exact Real.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last m))

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → Real}
    (hnn : ∀ i, (0 : Real) ≤ f i) (hsum : finSum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    unfold finSum at hsum
    have h1 : (0 : Real) ≤ finSum m (fun i => f i.castSucc) := finSum_nonneg (fun i => hnn i.castSucc)
    have h2 : (0 : Real) ≤ f (Fin.last m) := hnn (Fin.last m)
    have hlast_le : f (Fin.last m) ≤ 0 := by
      have := Real.add_le_add_right h1 (f (Fin.last m))
      rw [Real.zero_add, hsum] at this; exact this
    have hlast : f (Fin.last m) = 0 := Real.le_antisymm hlast_le h2
    have hrest : finSum m (fun i => f i.castSucc) = 0 := by
      rw [hlast, Real.add_zero] at hsum; exact hsum
    have ih' := ih (fun i => hnn i.castSucc) hrest
    intro i
    by_cases hi : i.val < m
    · exact ih' ⟨i.val, hi⟩
    · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [heq]; exact hlast

theorem finSum_pos_of_nonneg_exists_pos {n : Nat} {f : Fin n → Real}
    (hnn : ∀ i, (0 : Real) ≤ f i) {k : Fin n} (hk : (0 : Real) < f k) :
    (0 : Real) < finSum n f := by
  refine ⟨finSum_nonneg hnn, fun h0 => hk.2 ?_⟩
  exact (finSum_eq_zero_of_nonneg hnn h0.symm k).symm

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → Real) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    change (0 : Real) = finSum m (fun _ => 0)
    exact (finSum_zero m).symm
  | succ k ih =>
    change finSum k (fun i => finSum m (fun j => f i.castSucc j)) + finSum m (fun j => f (Fin.last k) j) =
           finSum m (fun j => finSum k (fun i => f i.castSucc j) + f (Fin.last k) j)
    rw [ih, ← finSum_add]

theorem finSum_indicator_const {n : Nat} (P : Fin n → Bool) (c : Real) :
    finSum n (fun i => if P i then c else 0) = Real.ofNat (finCard n P) * c := by
  induction n with
  | zero => unfold finSum finCard; exact (Real.zero_mul c).symm
  | succ m ih =>
    unfold finSum finCard; dsimp only
    rw [ih, Real.ofNat_add, Real.right_distrib]
    cases P (Fin.last m)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : Real.ofNat 0 = (0 : Real) := rfl
      rw [h0, Real.zero_mul]
    · simp only [↓reduceIte]
      have h1 : Real.ofNat 1 = (1 : Real) := rfl
      rw [h1, Real.one_mul]

theorem finSum_split_bool {n : Nat} (P : Fin n → Bool) (f : Fin n → Real) :
    finSum n f =
    finSum n (fun i => if P i then f i else 0) +
    finSum n (fun i => if !P i then f i else 0) := by
  rw [← finSum_add]
  apply finSum_congr; intro i
  cases P i <;> simp [Real.add_zero, Real.zero_add]

theorem finSum_single {n : Nat} (i : Fin n) (f : Fin n → Real) :
    finSum n (fun j => if j == i then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold finSum; dsimp only
    by_cases hi : i.val < m
    · have hne : (Fin.last m == i) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Real.add_zero]
      have hcast : ∀ j : Fin m, (j.castSucc == i) = (j == ⟨i.val, hi⟩) := by
        intro j
        by_cases h : j.val = i.val
        · have h1 : j.castSucc = i := Fin.ext h
          have h2 : j = ⟨i.val, hi⟩ := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : j.castSucc ≠ i := fun heq => h (congrArg Fin.val heq)
          have h2 : j ≠ ⟨i.val, hi⟩ := fun heq => h (congrArg Fin.val heq)
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [finSum_congr (fun j => by rw [hcast j])]
      exact ih ⟨i.val, hi⟩ (fun j => f j.castSucc)
    · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      subst heq
      have h0 : finSum m (fun j => if j.castSucc == Fin.last m then f j.castSucc else 0) = 0 := by
        have hpt : ∀ j : Fin m, (if j.castSucc == Fin.last m then f j.castSucc else 0) = 0 := by
          intro j
          have hne : j.castSucc ≠ Fin.last m := by
            intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
          rw [beq_false_of_ne hne]; rfl
        rw [finSum_congr hpt]
        exact finSum_zero m
      rw [h0, Real.zero_add]; simp

theorem finCard_complement {n : Nat} (P : Fin n → Bool) :
    finCard n P + finCard n (fun i => !P i) = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finCard; dsimp only
    have h := ih (fun i => P i.castSucc)
    by_cases hp : P (Fin.last m) = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    · have hpf : P (Fin.last m) = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem finCard_le {n : Nat} (P : Fin n → Bool) : finCard n P ≤ n := by
  have := finCard_complement P; omega

theorem exists_of_finCard_pos {n : Nat} {P : Fin n → Bool} (h : 0 < finCard n P) :
    ∃ i : Fin n, P i = true := by
  induction n with
  | zero => unfold finCard at h; omega
  | succ m ih =>
    unfold finCard at h
    cases hp : P (Fin.last m)
    · rw [hp] at h; simp at h
      rcases ih h with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last m, hp⟩

theorem finCard_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) :
    finCard n P = finCard n Q := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finCard
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finCard_const_true (n : Nat) : finCard n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ m ih => unfold finCard; rw [ih]; simp

theorem finCard_single {n : Nat} (u : Fin n) : finCard n (fun i => i == u) = 1 := by
  induction n with
  | zero => exact Fin.elim0 u
  | succ m ih =>
    unfold finCard; dsimp only
    by_cases hu : u.val < m
    · have hne : (Fin.last m == u) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hcong : ∀ j : Fin m, (j.castSucc == u) = (j == ⟨u.val, hu⟩) := by
        intro j
        by_cases h : j.val = u.val
        · have h1 : j.castSucc = u := Fin.ext h
          have h2 : j = ⟨u.val, hu⟩ := Fin.ext h
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h1 : j.castSucc ≠ u := fun heq => h (congrArg Fin.val heq)
          have h2 : j ≠ ⟨u.val, hu⟩ := fun heq => h (congrArg Fin.val heq)
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [finCard_congr hcong]
      exact ih ⟨u.val, hu⟩
    · have heq : u = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      subst heq
      have h0 : finCard m (fun j => j.castSucc == Fin.last m) = 0 := by
        have hzero : ∀ k (f : Fin k → Bool), (∀ j, f j = false) → finCard k f = 0 := by
          intro k f hf; induction k with
          | zero => rfl
          | succ r ihr => unfold finCard; rw [ihr _ (fun j => hf j.castSucc), hf (Fin.last r)]; simp
        exact hzero m _ (fun j => by
          simp only [beq_eq_false_iff_ne]
          intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
      rw [h0]; simp

/-! ### Simple Graphs -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace SimpleGraph

inductive Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

def IsIndependentSet {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, S u = true → S v = true → G.adj u v = false

def IsIndependenceNumber {n : Nat} (G : SimpleGraph n) (α : Nat) : Prop :=
  (∃ S : Fin n → Bool, IsIndependentSet G S ∧ finCard n S = α) ∧
  (∀ S : Fin n → Bool, IsIndependentSet G S → finCard n S ≤ α)

def completeSplit (n : Nat) (I : Fin n → Bool) : SimpleGraph n where
  adj u v := if u == v then false else !(I u && I v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_comm]
  loopless u := by simp

def IsCompleteSplit {n : Nat} (G : SimpleGraph n) (α : Nat) : Prop :=
  ∃ I : Fin n → Bool, finCard n I = α ∧ ∀ u v : Fin n, G.adj u v = (completeSplit n I).adj u v

def Subgraph {n : Nat} (G H : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → H.adj u v = true

theorem subgraph_completeSplit {n : Nat} (G : SimpleGraph n) (I : Fin n → Bool)
    (hI : IsIndependentSet G I) : Subgraph G (completeSplit n I) := by
  intro u v huv
  unfold completeSplit; dsimp
  by_cases heq : u = v
  · subst heq; rw [G.loopless] at huv; cases huv
  · have hne : (u == v) = false := beq_false_of_ne heq
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hu : I u <;> cases hv : I v
    · rfl
    · rfl
    · rfl
    · have := hI u v hu hv; rw [this] at huv; cases huv

theorem alpha_pos {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) {α : Nat}
    (hα : IsIndependenceNumber G α) : 1 ≤ α := by
  let u0 : Fin n := ⟨0, by omega⟩
  have hind : IsIndependentSet G (fun i => i == u0) := by
    intro u v hu hv
    have hu' : u = u0 := eq_of_beq hu
    have hv' : v = u0 := eq_of_beq hv
    rw [hu', hv', G.loopless]
  have hle := hα.2 (fun i => i == u0) hind
  rw [finCard_single] at hle; exact hle

theorem alpha_lt_n {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) (hconn : Connected G)
    {α : Nat} (hα : IsIndependenceNumber G α) : α < n := by
  rcases hα.1 with ⟨I, hI, hcard⟩
  have hle : α ≤ n := by rw [← hcard]; exact finCard_le I
  by_cases heq : α = n
  · -- If α = n, then all vertices are in I, so G has no edges, contradicting connectivity
    have hall : ∀ u : Fin n, I u = true := by
      have hcomp := finCard_complement I
      rw [hcard, heq] at hcomp
      have h0 : finCard n (fun i => !I i) = 0 := by omega
      intro u
      cases hu : I u
      · exfalso
        have hpos_lemma : ∀ (k : Nat) (P : Fin k → Bool) (v : Fin k), P v = true → 0 < finCard k P := by
          intro k P v hv
          induction k with
          | zero => exact Fin.elim0 v
          | succ m ih =>
            unfold finCard
            by_cases hlt : v.val < m
            · have := ih (fun j => P j.castSucc) ⟨v.val, hlt⟩ hv; omega
            · have hlast : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
              rw [hlast] at hv; simp only [hv, ↓reduceIte]; omega
        have hpos : 0 < finCard n (fun i => !I i) :=
          hpos_lemma n (fun i => !I i) u (by simp [hu])
        omega
      · rfl
    let u0 : Fin n := ⟨0, by omega⟩
    let u1 : Fin n := ⟨1, by omega⟩
    have hreach := hconn u0 u1
    generalize htarget : u1 = v at hreach
    cases hreach with
    | refl =>
      have : u1.val = u0.val := congrArg Fin.val htarget
      simp [u0, u1] at this
    | @step _ w _ hadj _ =>
      have := hI u0 w (hall u0) (hall w)
      rw [this] at hadj; cases hadj
  · omega

end SimpleGraph

/-! ## Part 4: Signless Laplacian Matrix, Quadratic Form, and Eigenvalues -/

def deg {n : Nat} (G : SimpleGraph n) (i : Fin n) : Nat :=
  finCard n (fun j => G.adj i j)

def qMul {n : Nat} (G : SimpleGraph n) (x : Fin n → Real) (i : Fin n) : Real :=
  Real.ofNat (deg G i) * x i + finSum n (fun j => if G.adj i j then x j else 0)

def innerProd {n : Nat} (x y : Fin n → Real) : Real :=
  finSum n (fun i => x i * y i)

def normSq {n : Nat} (x : Fin n → Real) : Real :=
  innerProd x x

def quadForm {n : Nat} (G : SimpleGraph n) (x : Fin n → Real) : Real :=
  innerProd x (qMul G x)

def IsQEigenvalue {n : Nat} (G : SimpleGraph n) (q : Real) : Prop :=
  ∃ v : Fin n → Real, normSq v ≠ 0 ∧ ∀ i : Fin n, qMul G v i = q * v i

def IsLargestQEigenvalue {n : Nat} (G : SimpleGraph n) (q : Real) : Prop :=
  IsQEigenvalue G q ∧ ∀ x : Fin n → Real, quadForm G x ≤ q * normSq x

def IsSmallestQEigenvalue {n : Nat} (G : SimpleGraph n) (q : Real) : Prop :=
  IsQEigenvalue G q ∧ ∀ x : Fin n → Real, q * normSq x ≤ quadForm G x

theorem normSq_nonneg {n : Nat} (x : Fin n → Real) : (0 : Real) ≤ normSq x :=
  finSum_nonneg (fun i => Real.sq_nonneg (x i))

theorem normSq_pos_of_ne_zero {n : Nat} {x : Fin n → Real} (h : normSq x ≠ 0) :
    (0 : Real) < normSq x :=
  ⟨normSq_nonneg x, h.symm⟩

theorem innerProd_comm {n : Nat} (x y : Fin n → Real) : innerProd x y = innerProd y x :=
  finSum_congr (fun i => Real.mul_comm (x i) (y i))

theorem innerProd_qMul_symm {n : Nat} (G : SimpleGraph n) (x y : Fin n → Real) :
    innerProd x (qMul G y) = innerProd y (qMul G x) := by
  unfold innerProd qMul
  have hexp : ∀ a b : Fin n → Real,
      finSum n (fun i => a i * (Real.ofNat (deg G i) * b i + finSum n (fun j => if G.adj i j then b j else 0))) =
      finSum n (fun i => Real.ofNat (deg G i) * (a i * b i)) +
      finSum n (fun i => finSum n (fun j => if G.adj i j then a i * b j else 0)) := by
    intro a b
    rw [finSum_congr (fun i => by rw [Real.left_distrib, ← Real.mul_assoc, Real.mul_comm (a i), Real.mul_assoc])]
    rw [finSum_add]
    congr 1
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    cases G.adj i j <;> simp [Real.mul_zero]
  rw [hexp x y, hexp y x]
  congr 1
  · apply finSum_congr; intro i; rw [Real.mul_comm (x i) (y i)]
  · rw [finSum_swap]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    rw [G.symm j i]
    cases G.adj i j <;> simp [Real.mul_comm]

theorem two_mul_quadForm {n : Nat} (G : SimpleGraph n) (x : Fin n → Real) :
    (2 : Real) * quadForm G x =
    finSum n (fun i => finSum n (fun j => if G.adj i j then (x i + x j) * (x i + x j) else 0)) := by
  have hexp : ∀ i j : Fin n,
      (if G.adj i j then (x i + x j) * (x i + x j) else 0) =
      (if G.adj i j then x i * x i else 0) +
      ((if G.adj i j then (2 : Real) * (x i * x j) else 0) +
       (if G.adj i j then x j * x j else 0)) := by
    intro i j
    cases G.adj i j
    · simp [Real.add_zero]
    · simp only [↓reduceIte]
      calc (x i + x j) * (x i + x j)
          = x i * x i + x j * x i + (x i * x j + x j * x j) := by
              rw [Real.left_distrib, Real.right_distrib, Real.right_distrib]
        _ = x i * x i + ((x i * x j + x i * x j) + x j * x j) := by
              rw [Real.mul_comm (x j) (x i), Real.add_assoc, ← Real.add_assoc (x i * x j)]
        _ = x i * x i + ((2 : Real) * (x i * x j) + x j * x j) := by rw [Real.two_mul_eq_add]
  rw [finSum_congr (fun i => finSum_congr (fun j => hexp i j))]
  rw [finSum_congr (fun i => by rw [finSum_add, finSum_add])]
  rw [finSum_add, finSum_add]
  have h1 : finSum n (fun i => finSum n (fun j => if G.adj i j then x i * x i else 0)) =
            finSum n (fun i => Real.ofNat (deg G i) * (x i * x i)) := by
    apply finSum_congr; intro i
    exact finSum_indicator_const (fun j => G.adj i j) (x i * x i)
  have h3 : finSum n (fun i => finSum n (fun j => if G.adj i j then x j * x j else 0)) =
            finSum n (fun i => Real.ofNat (deg G i) * (x i * x i)) := by
    rw [finSum_swap]
    apply finSum_congr; intro j
    rw [finSum_congr (fun i => by rw [G.symm i j])]
    exact finSum_indicator_const (fun i => G.adj j i) (x j * x j)
  have h2 : finSum n (fun i => finSum n (fun j => if G.adj i j then (2 : Real) * (x i * x j) else 0)) =
            (2 : Real) * finSum n (fun i => x i * finSum n (fun j => if G.adj i j then x j else 0)) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr; intro j
    cases G.adj i j <;> simp [Real.mul_zero]
  rw [h1, h2, h3]
  unfold quadForm innerProd qMul
  rw [finSum_congr (fun i => by rw [Real.left_distrib, ← Real.mul_assoc, Real.mul_comm (x i), Real.mul_assoc])]
  rw [finSum_add, Real.left_distrib, Real.two_mul_eq_add (finSum n (fun i => Real.ofNat (deg G i) * (x i * x i)))]
  rw [Real.add_assoc, Real.add_comm ((2 : Real) * _), ← Real.add_assoc]

theorem quadForm_mono {n : Nat} {G H : SimpleGraph n} (hsub : SimpleGraph.Subgraph G H)
    (x : Fin n → Real) : quadForm G x ≤ quadForm H x := by
  apply Real.le_of_two_mul_le
  rw [two_mul_quadForm, two_mul_quadForm]
  apply finSum_le_finSum; intro i
  apply finSum_le_finSum; intro j
  cases hg : G.adj i j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases H.adj i j
    · exact Real.le_refl 0
    · exact Real.sq_nonneg _
  · rw [hsub i j hg]; exact Real.le_refl _

theorem quadForm_le_abs {n : Nat} (G : SimpleGraph n) (x : Fin n → Real) :
    quadForm G x ≤ quadForm G (fun i => Real.abs (x i)) := by
  apply Real.le_of_two_mul_le
  rw [two_mul_quadForm, two_mul_quadForm]
  apply finSum_le_finSum; intro i
  apply finSum_le_finSum; intro j
  cases G.adj i j
  · exact Real.le_refl 0
  · exact Real.add_sq_le_abs (x i) (x j)

theorem quadForm_strict_mono_pos {n : Nat} {G H : SimpleGraph n} (hsub : SimpleGraph.Subgraph G H)
    {u v : Fin n} (hH : H.adj u v = true) (hG : G.adj u v = false)
    {x : Fin n → Real} (hx : ∀ i, (0 : Real) < x i) :
    quadForm G x < quadForm H x := by
  apply Real.lt_of_two_mul_lt
  rw [two_mul_quadForm, two_mul_quadForm]
  have hdiff : (0 : Real) <
      finSum n (fun i => finSum n (fun j =>
        (if H.adj i j then (x i + x j) * (x i + x j) else 0) -
        (if G.adj i j then (x i + x j) * (x i + x j) else 0))) := by
    apply finSum_pos_of_nonneg_exists_pos (k := u)
    · intro i; apply finSum_nonneg; intro j
      cases hg : G.adj i j
      · simp only [Bool.false_eq_true, ↓reduceIte, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
        cases H.adj i j
        · exact Real.le_refl 0
        · exact Real.sq_nonneg _
      · rw [hsub i j hg]; simp only [↓reduceIte, Real.sub_self]; exact Real.le_refl 0
    · apply finSum_pos_of_nonneg_exists_pos (k := v)
      · intro j
        cases hg : G.adj u j
        · simp only [Bool.false_eq_true, ↓reduceIte, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
          cases H.adj u j
          · exact Real.le_refl 0
          · exact Real.sq_nonneg _
        · rw [hsub u j hg]; simp only [↓reduceIte, Real.sub_self]; exact Real.le_refl 0
      · rw [hH, hG]; simp only [↓reduceIte, Bool.false_eq_true, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
        have hpos := Real.add_pos (hx u) (hx v)
        exact Real.mul_pos hpos hpos
  rw [finSum_congr (fun i => finSum_sub _ _), finSum_sub] at hdiff
  refine ⟨Real.sub_nonneg.mp hdiff.1, fun heq => hdiff.2 ?_⟩
  rw [heq, Real.sub_self]

theorem quadForm_of_eigenvector {n : Nat} (G : SimpleGraph n) {q : Real} {v : Fin n → Real}
    (hv : ∀ i, qMul G v i = q * v i) : quadForm G v = q * normSq v := by
  unfold quadForm normSq innerProd
  rw [finSum_congr (fun i => by rw [hv i, ← Real.mul_assoc, Real.mul_comm (v i) q, Real.mul_assoc])]
  exact finSum_mul_left q (fun i => v i * v i)

theorem psd_kernel {n : Nat} (G : SimpleGraph n) {q : Real}
    (hmax : ∀ y : Fin n → Real, quadForm G y ≤ q * normSq y)
    {u : Fin n → Real} (hu : quadForm G u = q * normSq u) :
    ∀ i : Fin n, qMul G u i = q * u i := by
  -- For any y, show b := q * innerProd u y - innerProd y (qMul G u) = 0
  have hzero : ∀ y : Fin n → Real, q * innerProd u y - innerProd y (qMul G u) = 0 := by
    intro y
    let a := q * normSq y - quadForm G y
    let b := q * innerProd u y - innerProd y (qMul G u)
    have ha : (0 : Real) ≤ a := Real.sub_nonneg.mpr (hmax y)
    have hquad : ∀ t : Real, (0 : Real) ≤ (2 : Real) * t * b + t * t * a := by
      intro t
      let z : Fin n → Real := fun i => u i + t * y i
      have hz := Real.sub_nonneg.mpr (hmax z)
      have hnorm : normSq z = normSq u + (2 : Real) * t * innerProd u y + t * t * normSq y := by
        unfold normSq innerProd
        have hpt : ∀ i, z i * z i = u i * u i + ((2 : Real) * t * (u i * y i) + t * t * (y i * y i)) := by
          intro i; dsimp [z]
          calc (u i + t * y i) * (u i + t * y i)
              = u i * u i + t * y i * u i + (u i * (t * y i) + t * y i * (t * y i)) := by
                  rw [Real.left_distrib, Real.right_distrib, Real.right_distrib]
            _ = u i * u i + (t * (u i * y i) + t * (u i * y i) + t * t * (y i * y i)) := by
                  have e1 : u i * (t * y i) = t * (u i * y i) := by
                    rw [← Real.mul_assoc, Real.mul_comm (u i) t, Real.mul_assoc]
                  have e2 : t * y i * u i = t * (u i * y i) := by
                    rw [Real.mul_assoc, Real.mul_comm (y i) (u i)]
                  have e3 : t * y i * (t * y i) = t * t * (y i * y i) := by
                    rw [Real.mul_assoc, ← Real.mul_assoc (y i) t, Real.mul_comm (y i) t,
                        Real.mul_assoc t (y i), ← Real.mul_assoc]
                  rw [e1, e2, e3, Real.add_assoc, ← Real.add_assoc (t * (u i * y i))]
            _ = u i * u i + ((2 : Real) * t * (u i * y i) + t * t * (y i * y i)) := by
                  rw [Real.mul_assoc (2 : Real), Real.two_mul_eq_add]
        rw [finSum_congr hpt, finSum_add, finSum_add, finSum_mul_left, finSum_mul_left, ← Real.add_assoc]
      have hqf : quadForm G z = quadForm G u + (2 : Real) * t * innerProd y (qMul G u) + t * t * quadForm G y := by
        have hqmul_z : ∀ i, qMul G z i = qMul G u i + t * qMul G y i := by
          intro i; unfold qMul; dsimp [z]
          rw [Real.left_distrib, ← Real.mul_assoc, Real.mul_comm (Real.ofNat (deg G i)) t, Real.mul_assoc]
          have hsum : finSum n (fun j => if G.adj i j then u j + t * y j else 0) =
                      finSum n (fun j => if G.adj i j then u j else 0) +
                      t * finSum n (fun j => if G.adj i j then y j else 0) := by
            rw [← finSum_mul_left, ← finSum_add]
            apply finSum_congr; intro j
            cases G.adj i j <;> simp [Real.add_zero, Real.mul_zero]
          rw [hsum, Real.left_distrib, Real.add_four]
        unfold quadForm innerProd
        have hpt2 : ∀ i, z i * qMul G z i =
            (u i * qMul G u i + t * y i * qMul G u i) + (u i * (t * qMul G y i) + t * y i * (t * qMul G y i)) := by
          intro i; rw [hqmul_z i]; dsimp [z]
          rw [Real.left_distrib, Real.right_distrib, Real.right_distrib]
        rw [finSum_congr hpt2, finSum_add, finSum_add, finSum_add]
        have ht1 : finSum n (fun i => u i * (t * qMul G y i)) = t * innerProd y (qMul G u) := by
          rw [← innerProd_qMul_symm G u y]
          unfold innerProd; rw [← finSum_mul_left]
          apply finSum_congr; intro i
          rw [← Real.mul_assoc, Real.mul_comm (u i) t, Real.mul_assoc]
        have ht2 : finSum n (fun i => t * y i * qMul G u i) = t * innerProd y (qMul G u) := by
          unfold innerProd; rw [← finSum_mul_left]
          apply finSum_congr; intro i; rw [Real.mul_assoc]
        have ht3 : finSum n (fun i => t * y i * (t * qMul G y i)) = t * t * quadForm G y := by
          unfold quadForm innerProd; rw [← finSum_mul_left]
          apply finSum_congr; intro i
          rw [Real.mul_assoc, ← Real.mul_assoc (y i) t, Real.mul_comm (y i) t,
              Real.mul_assoc t (y i), ← Real.mul_assoc]
        rw [ht1, ht2, ht3]
        have e2 : t * innerProd y (qMul G u) + t * innerProd y (qMul G u) =
                  (2 : Real) * t * innerProd y (qMul G u) := by
          rw [Real.mul_assoc (2 : Real), Real.two_mul_eq_add]
        rw [Real.add_assoc, ← Real.add_assoc (t * innerProd y (qMul G u)), e2, ← Real.add_assoc]
        rfl
      have hcomb : q * normSq z - quadForm G z = (2 : Real) * t * b + t * t * a := by
        rw [hnorm, hqf, hu]
        rw [Real.left_distrib, Real.left_distrib]
        have h1 : q * ((2 : Real) * t * innerProd u y) - (2 : Real) * t * innerProd y (qMul G u) =
                  (2 : Real) * t * b := by
          dsimp [b]; rw [Real.mul_sub, ← Real.mul_assoc, Real.mul_comm q ((2 : Real) * t), Real.mul_assoc]
        have h2 : q * (t * t * normSq y) - t * t * quadForm G y = t * t * a := by
          dsimp [a]; rw [Real.mul_sub, ← Real.mul_assoc, Real.mul_comm q (t * t), Real.mul_assoc]
        let X := q * normSq u
        let A1 := q * ((2 : Real) * t * innerProd u y)
        let A2 := (2 : Real) * t * innerProd y (qMul G u)
        let B1 := q * (t * t * normSq y)
        let B2 := t * t * quadForm G y
        calc X + A1 + B1 - (X + A2 + B2)
            = (X - X) + ((A1 - A2) + (B1 - B2)) := by
                rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
                    Real.neg_add, Real.neg_add]
                calc (X + A1 + B1) + (-X + -A2 + -B2)
                    = ((X + A1) + (-X + -A2)) + (B1 + -B2) := Real.add_four (X + A1) B1 (-X + -A2) (-B2)
                  _ = ((X + -X) + (A1 + -A2)) + (B1 + -B2) := by rw [Real.add_four X A1 (-X) (-A2)]
                  _ = (X + -X) + ((A1 + -A2) + (B1 + -B2)) := Real.add_assoc _ _ _
          _ = (2 : Real) * t * b + t * t * a := by rw [Real.sub_self, Real.zero_add, h1, h2]
      rw [hcomb] at hz; exact hz
    by_cases hb0 : b = 0
    · exact hb0
    · exfalso
      have habs_pos : (0 : Real) < Real.abs b := by
        refine ⟨Real.abs_nonneg b, fun h0 => hb0 ?_⟩
        apply Real.eq_zero_of_sq_eq_zero
        rw [← Real.abs_sq, ← h0, Real.zero_mul]
      rcases Real.exists_pos_rat_le habs_pos with ⟨δ, hδ, hδle⟩
      rcases Real.exists_nat_gt a with ⟨N0, hN0⟩
      let N := N0 + 1
      have hNpos : 0 < N := by omega
      have haN : a ≤ Real.ofNat N := Real.le_trans hN0.1 (Real.ofNat_le (show N0 ≤ N by omega))
      let r : RatQ := δ * RatQ.inv (RatQ.ofNat N)
      have hrpos : (0 : RatQ) < r := RatQ.mul_pos hδ (RatQ.inv_pos (RatQ.ofNat_pos hNpos))
      have hrN : r * RatQ.ofNat N = δ := by
        dsimp [r]; rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv _),
          RatQ.mul_inv_cancel (RatQ.ofNat_pos hNpos).2.symm, RatQ.mul_one]
      let t : Real := if @Decidable.decide ((0 : Real) ≤ b) (Classical.propDecidable _) then -Real.ofRat r else Real.ofRat r
      have htb : t * b = -(Real.ofRat r * Real.abs b) := by
        dsimp [t]
        by_cases hbp : (0 : Real) ≤ b
        · have hdec : @Decidable.decide ((0 : Real) ≤ b) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hbp
          rw [hdec]; simp only [↓reduceIte, Real.neg_mul, Real.abs_of_nonneg hbp]
        · have hdec : @Decidable.decide ((0 : Real) ≤ b) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hbp
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hbn : b ≤ 0 := by rcases Real.le_total 0 b with h | h; exact False.elim (hbp h); exact h
          rw [Real.abs_of_nonpos hbn, Real.mul_neg, Real.neg_neg]
      have htt : t * t = Real.ofRat r * Real.ofRat r := by
        dsimp [t]; split
        · rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
        · rfl
      have h1 : (2 : Real) * t * b ≤ -(2 : Real) * (Real.ofRat r * Real.ofRat δ) := by
        rw [Real.mul_assoc (2 : Real), htb, Real.mul_neg, Real.neg_mul]
        apply Real.neg_le_neg
        exact Real.mul_le_mul_of_nonneg_left
          (Real.mul_le_mul_of_nonneg_left hδle (Real.ofRat_le hrpos.1)) (Real.ofNat_le (show 0 ≤ 2 by omega))
      have h2 : t * t * a ≤ Real.ofRat r * Real.ofRat δ := by
        rw [htt]
        have hle := Real.mul_le_mul_of_nonneg_left haN (Real.sq_nonneg (Real.ofRat r))
        have e : Real.ofRat r * Real.ofRat r * Real.ofNat N = Real.ofRat r * Real.ofRat δ := by
          rw [Real.mul_assoc]; congr 1
          change Real.ofRat r * Real.ofRat (RatQ.ofNat N) = Real.ofRat δ
          rw [← Real.ofRat_mul, hrN]
        rw [e] at hle; exact hle
      have hsum := Real.add_le_add h1 h2
      have esum : -(2 : Real) * (Real.ofRat r * Real.ofRat δ) + Real.ofRat r * Real.ofRat δ =
                  -(Real.ofRat r * Real.ofRat δ) := by
        rw [Real.neg_mul, Real.two_mul_eq_add, Real.neg_add, Real.add_assoc,
            Real.neg_add_cancel, Real.add_zero]
      rw [esum] at hsum
      have hpos_rδ : (0 : Real) < Real.ofRat r * Real.ofRat δ :=
        Real.mul_pos (Real.ofRat_lt hrpos) (Real.ofRat_lt hδ)
      have hle0 := Real.le_trans (hquad t) hsum
      have h0le : Real.ofRat r * Real.ofRat δ ≤ 0 := by
        have := Real.neg_le_neg hle0; rw [Real.neg_neg, Real.neg_zero] at this; exact this
      exact Real.not_lt_of_le h0le hpos_rδ
  intro i
  let ei : Fin n → Real := fun j => if j == i then 1 else 0
  have h := hzero ei
  have he1 : innerProd u ei = u i := by
    unfold innerProd
    have hpt : ∀ j, u j * ei j = if j == i then u j else 0 := by
      intro j; dsimp [ei]; cases (j == i) <;> simp [Real.mul_zero, Real.mul_one]
    rw [finSum_congr hpt]
    exact finSum_single i u
  have he2 : innerProd ei (qMul G u) = qMul G u i := by
    unfold innerProd
    have hpt : ∀ j, ei j * qMul G u j = if j == i then qMul G u j else 0 := by
      intro j; dsimp [ei]; cases (j == i) <;> simp [Real.zero_mul, Real.one_mul]
    rw [finSum_congr hpt]
    exact finSum_single i (qMul G u)
  rw [he1, he2] at h
  calc qMul G u i = qMul G u i + 0 := (Real.add_zero _).symm
    _ = qMul G u i + (q * u i - qMul G u i) := by rw [h]
    _ = q * u i := by
          rw [Real.sub_eq_add_neg, Real.add_comm (q * u i), ← Real.add_assoc,
              Real.add_neg_cancel, Real.zero_add]

theorem connected_eigenvector_pos {n : Nat} {G : SimpleGraph n} (hconn : SimpleGraph.Connected G)
    {q : Real} {u : Fin n → Real} (hnn : ∀ i, (0 : Real) ≤ u i)
    (hne : normSq u ≠ 0) (heig : ∀ i, qMul G u i = q * u i) :
    ∀ i : Fin n, (0 : Real) < u i := by
  have hprop : ∀ i j : Fin n, SimpleGraph.Reachable G i j → u i = 0 → u j = 0 := by
    intro i j hr
    induction hr with
    | refl _ => intro h; exact h
    | @step a b c hab _ ih =>
      intro ha0
      apply ih
      have hq := heig a
      rw [ha0, Real.mul_zero] at hq
      unfold qMul at hq
      rw [ha0, Real.mul_zero, Real.zero_add] at hq
      have hall := finSum_eq_zero_of_nonneg
        (fun k => by cases G.adj a k; exact Real.le_refl 0; exact hnn k) hq b
      rw [hab] at hall; exact hall
  intro i
  refine ⟨hnn i, fun h0 => hne ?_⟩
  have hall : ∀ j : Fin n, u j = 0 := fun j => hprop i j (hconn i j) h0.symm
  unfold normSq innerProd
  rw [finSum_congr (fun j => by rw [hall j, Real.zero_mul])]
  exact finSum_zero n

/-! ## Part 5: Exact Extremal Signless Laplacian Spectrum of Complete Split Graphs -/

-- Helper: Cauchy-Schwarz variance identity on a Boolean subset P:
-- 2 * (|P| * ∑_{P} x^2 - (∑_{P} x)^2) = ∑_{P} ∑_{P} (x i - x j)^2 ≥ 0
theorem subset_cauchy_schwarz {n : Nat} (P : Fin n → Bool) (x : Fin n → Real) :
    (0 : Real) ≤ Real.ofNat (finCard n P) * finSum n (fun i => if P i then x i * x i else 0) -
                 finSum n (fun i => if P i then x i else 0) * finSum n (fun i => if P i then x i else 0) := by
  let S := finSum n (fun i => if P i then x i else 0)
  let N := finSum n (fun i => if P i then x i * x i else 0)
  let c := Real.ofNat (finCard n P)
  have hnn : (0 : Real) ≤
      finSum n (fun i => finSum n (fun j => if P i && P j then (x i - x j) * (x i - x j) else 0)) := by
    apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    cases (P i && P j)
    · exact Real.le_refl 0
    · exact Real.sq_nonneg _
  have hid : finSum n (fun i => finSum n (fun j => if P i && P j then (x i - x j) * (x i - x j) else 0)) =
      (2 : Real) * (c * N - S * S) := by
    have hpt : ∀ i j : Fin n,
        (if P i && P j then (x i - x j) * (x i - x j) else 0) =
        (if P i && P j then x i * x i else 0) +
        ((if P i && P j then x j * x j else 0) - (if P i && P j then (2 : Real) * (x i * x j) else 0)) := by
      intro i j
      cases (P i && P j)
      · simp [Real.sub_self, Real.add_zero]
      · simp only [↓reduceIte]
        calc (x i - x j) * (x i - x j)
            = x i * x i + -(x j * x i) + (-(x i * x j) + x j * x j) := by
                rw [Real.sub_eq_add_neg, Real.left_distrib, Real.right_distrib, Real.right_distrib,
                    Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_mul, Real.neg_neg]
          _ = x i * x i + (x j * x j - (2 : Real) * (x i * x j)) := by
                rw [Real.mul_comm (x j) (x i), Real.sub_eq_add_neg, Real.two_mul_eq_add, Real.neg_add,
                    Real.add_assoc (x i * x i), Real.add_comm (-(x i * x j)) (x j * x j),
                    ← Real.add_assoc (-(x i * x j)) (x j * x j), Real.add_comm (-(x i * x j)) (x j * x j),
                    Real.add_assoc (x j * x j)]
    rw [finSum_congr (fun i => finSum_congr (fun j => hpt i j))]
    rw [finSum_congr (fun i => by rw [finSum_add, finSum_sub])]
    rw [finSum_add, finSum_sub]
    have h1 : finSum n (fun i => finSum n (fun j => if P i && P j then x i * x i else 0)) = c * N := by
      have hrow : ∀ i, finSum n (fun j => if P i && P j then x i * x i else 0) =
                       c * (if P i then x i * x i else 0) := by
        intro i
        cases hp : P i
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Real.mul_zero]
          exact finSum_zero n
        · simp only [Bool.true_and, ↓reduceIte]
          exact finSum_indicator_const P (x i * x i)
      rw [finSum_congr hrow, finSum_mul_left]
    have h2 : finSum n (fun i => finSum n (fun j => if P i && P j then x j * x j else 0)) = c * N := by
      rw [finSum_swap]
      rw [finSum_congr (fun j => finSum_congr (fun i => by rw [Bool.and_comm (P i) (P j)]))]
      exact h1
    have h3 : finSum n (fun i => finSum n (fun j => if P i && P j then (2 : Real) * (x i * x j) else 0)) =
              (2 : Real) * (S * S) := by
      have hrow : ∀ i, finSum n (fun j => if P i && P j then (2 : Real) * (x i * x j) else 0) =
                       (2 : Real) * ((if P i then x i else 0) * S) := by
        intro i
        cases hp : P i
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Real.zero_mul, Real.mul_zero]
          exact finSum_zero n
        · simp only [Bool.true_and, ↓reduceIte]
          dsimp [S]; rw [← finSum_mul_left, ← finSum_mul_left]
          apply finSum_congr; intro j
          cases P j <;> simp [Real.mul_zero]
      rw [finSum_congr hrow, finSum_mul_left, finSum_mul_right]
    rw [h1, h2, h3, Real.mul_sub, Real.two_mul_eq_add (c * N), Real.sub_eq_add_neg,
        Real.sub_eq_add_neg, Real.add_assoc]
  rw [hid] at hnn
  have h20 : (2 : Real) * 0 ≤ (2 : Real) * (c * N - S * S) := by rw [Real.mul_zero]; exact hnn
  exact Real.le_of_two_mul_le h20

-- Degree of vertices in completeSplit n I
theorem deg_completeSplit {n : Nat} (I : Fin n → Bool) (u : Fin n) :
    deg (SimpleGraph.completeSplit n I) u =
    if I u then finCard n (fun j => !I j) else n - 1 := by
  unfold deg SimpleGraph.completeSplit; dsimp only
  cases hu : I u
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false]
    have hcomp := finCard_complement (fun j => j == u)
    rw [finCard_single u] at hcomp
    have hcong : finCard n (fun j => if (u == j) = true then false else true) =
                 finCard n (fun j => !(j == u)) := by
      apply finCard_congr; intro j
      by_cases h : j = u
      · subst h; simp
      · have h1 : (u == j) = false := beq_false_of_ne (Ne.symm h)
        have h2 : (j == u) = false := beq_false_of_ne h
        simp [h1, h2]
    rw [hcong]; omega
  · simp only [↓reduceIte, Bool.true_and]
    apply finCard_congr; intro j
    by_cases h : u = j
    · subst h; simp [hu]
    · have h1 : (u == j) = false := beq_false_of_ne h
      simp [h1]

-- Exact quadratic form formula for complete split graph H = completeSplit n I
theorem quadForm_completeSplit {n : Nat} (hn : 2 ≤ n) (I : Fin n → Bool)
    {α : Nat} (hcard : finCard n I = α) (x : Fin n → Real) :
    let k := n - α
    let S_C := finSum n (fun i => if !I i then x i else 0)
    let N_C := finSum n (fun i => if !I i then x i * x i else 0)
    let S_I := finSum n (fun i => if I i then x i else 0)
    let N_I := finSum n (fun i => if I i then x i * x i else 0)
    quadForm (SimpleGraph.completeSplit n I) x =
    Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I + S_C * S_C + (2 : Real) * S_C * S_I := by
  intro k S_C N_C S_I N_I
  have hk_card : finCard n (fun i => !I i) = k := by
    have hcomp := finCard_complement I; omega
  have hα_le : α ≤ n := by rw [← hcard]; exact finCard_le I
  have hn_eq : k + α = n := by omega
  apply Real.cancel_two
  rw [two_mul_quadForm]
  -- Rewrite indicator of H.adj i j as:
  -- (!I i && !I j) + (!I i && I j) + (I i && !I j) - (i == j && !I i)
  have hpt : ∀ i j : Fin n,
      (if (SimpleGraph.completeSplit n I).adj i j then (x i + x j) * (x i + x j) else 0) =
      ((if !I i && !I j then (x i + x j) * (x i + x j) else 0) -
       (if (i == j) && !I i then (x i + x j) * (x i + x j) else 0)) +
      ((if !I i && I j then (x i + x j) * (x i + x j) else 0) +
       (if I i && !I j then (x i + x j) * (x i + x j) else 0)) := by
    intro i j
    by_cases heq : i = j
    · subst heq
      have hself : (SimpleGraph.completeSplit n I).adj i i = false := (SimpleGraph.completeSplit n I).loopless i
      rw [hself]
      by_cases hi : I i = true
      · simp only [hi, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Real.sub_self, Real.add_zero]
      · have hif : I i = false := Bool.eq_false_iff.mpr hi
        simp only [hif, beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Real.sub_self, Real.add_zero]
    · have hne : (i == j) = false := beq_false_of_ne heq
      have hadj : (SimpleGraph.completeSplit n I).adj i j = !(I i && I j) := by
        unfold SimpleGraph.completeSplit; dsimp only; simp [hne]
      rw [hadj]
      by_cases hi : I i = true <;> by_cases hj : I j = true
      · simp only [hi, hj, hne, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Real.sub_self, Real.add_zero]
      · have hjf : I j = false := Bool.eq_false_iff.mpr hj
        simp only [hi, hjf, hne, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Real.sub_self, Real.zero_add]
      · have hif : I i = false := Bool.eq_false_iff.mpr hi
        simp only [hif, hj, hne, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Real.sub_self, Real.add_zero, Real.zero_add]
      · have hif : I i = false := Bool.eq_false_iff.mpr hi
        have hjf : I j = false := Bool.eq_false_iff.mpr hj
        simp only [hif, hjf, hne, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
  rw [finSum_congr (fun i => finSum_congr (fun j => hpt i j))]
  rw [finSum_congr (fun i => by rw [finSum_add, finSum_sub, finSum_add])]
  rw [finSum_add, finSum_sub, finSum_add]
  -- Term 1: ∑_{C} ∑_{C} (x i + x j)^2 = 2 * k * N_C + 2 * S_C^2
  have hCC : finSum n (fun i => finSum n (fun j => if !I i && !I j then (x i + x j) * (x i + x j) else 0)) =
      (2 : Real) * (Real.ofNat k * N_C) + (2 : Real) * (S_C * S_C) := by
    have hexp : ∀ i j : Fin n,
        (if !I i && !I j then (x i + x j) * (x i + x j) else 0) =
        (if !I i && !I j then x i * x i else 0) +
        ((if !I i && !I j then x j * x j else 0) + (if !I i && !I j then (2 : Real) * (x i * x j) else 0)) := by
      intro i j; cases (!I i && !I j)
      · simp [Real.add_zero]
      · simp only [↓reduceIte]
        calc (x i + x j) * (x i + x j)
            = x i * x i + x j * x i + (x i * x j + x j * x j) := by
                rw [Real.left_distrib, Real.right_distrib, Real.right_distrib]
          _ = x i * x i + (x j * x j + (2 : Real) * (x i * x j)) := by
                rw [Real.mul_comm (x j) (x i), Real.two_mul_eq_add, Real.add_assoc,
                    Real.add_comm (x j * x j), Real.add_assoc]
    rw [finSum_congr (fun i => finSum_congr (fun j => hexp i j))]
    rw [finSum_congr (fun i => by rw [finSum_add, finSum_add])]
    rw [finSum_add, finSum_add]
    have t1 : finSum n (fun i => finSum n (fun j => if !I i && !I j then x i * x i else 0)) = Real.ofNat k * N_C := by
      have hr : ∀ i, finSum n (fun j => if !I i && !I j then x i * x i else 0) =
                     Real.ofNat k * (if !I i then x i * x i else 0) := by
        intro i; cases hi : I i
        · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          rw [← hk_card]; exact finSum_indicator_const (fun j => !I j) (x i * x i)
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Real.mul_zero]
          exact finSum_zero n
      rw [finSum_congr hr, finSum_mul_left]
    have t2 : finSum n (fun i => finSum n (fun j => if !I i && !I j then x j * x j else 0)) = Real.ofNat k * N_C := by
      rw [finSum_swap]
      rw [finSum_congr (fun j => finSum_congr (fun i => by rw [Bool.and_comm (!I i) (!I j)]))]
      exact t1
    have t3 : finSum n (fun i => finSum n (fun j => if !I i && !I j then (2 : Real) * (x i * x j) else 0)) =
              (2 : Real) * (S_C * S_C) := by
      have hr : ∀ i, finSum n (fun j => if !I i && !I j then (2 : Real) * (x i * x j) else 0) =
                     (2 : Real) * ((if !I i then x i else 0) * S_C) := by
        intro i; cases hi : I i
        · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          dsimp [S_C]; rw [← finSum_mul_left, ← finSum_mul_left]
          apply finSum_congr; intro j; cases I j <;> simp [Real.mul_zero]
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Real.zero_mul, Real.mul_zero]
          exact finSum_zero n
      rw [finSum_congr hr, finSum_mul_left, finSum_mul_right]
    rw [t1, t2, t3, ← Real.add_assoc, ← Real.two_mul_eq_add]
  -- Term 2 (diagonal): ∑_{i ∉ I} (x i + x i)^2 = 4 * N_C
  have hdiag : finSum n (fun i => finSum n (fun j => if (i == j) && !I i then (x i + x j) * (x i + x j) else 0)) =
      (2 : Real) * ((2 : Real) * N_C) := by
    have hr : ∀ i, finSum n (fun j => if (i == j) && !I i then (x i + x j) * (x i + x j) else 0) =
                   (2 : Real) * ((2 : Real) * (if !I i then x i * x i else 0)) := by
      intro i
      have h1 : ∀ j, (if (i == j) && !I i then (x i + x j) * (x i + x j) else 0) =
                     (if j == i then (if !I i then (x i + x j) * (x i + x j) else 0) else 0) := by
        intro j
        by_cases h : j = i
        · subst h; simp
        · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]; simp
      rw [finSum_congr h1, finSum_single i]
      cases I i
      · simp only [Bool.not_false, ↓reduceIte]
        rw [← Real.two_mul_eq_add (x i), Real.mul_assoc, ← Real.mul_assoc (x i) (2 : Real),
            Real.mul_comm (x i) (2 : Real), Real.mul_assoc (2 : Real)]
      · simp [Real.mul_zero]
    rw [finSum_congr hr, finSum_mul_left, finSum_mul_left]
  -- Term 3: ∑_{C} ∑_{I} (x i + x j)^2 = α * N_C + 2 * S_C * S_I + k * N_I
  have hCI : finSum n (fun i => finSum n (fun j => if !I i && I j then (x i + x j) * (x i + x j) else 0)) =
      Real.ofNat α * N_C + (2 : Real) * S_C * S_I + Real.ofNat k * N_I := by
    have hexp : ∀ i j : Fin n,
        (if !I i && I j then (x i + x j) * (x i + x j) else 0) =
        (if !I i && I j then x i * x i else 0) +
        ((if !I i && I j then (2 : Real) * (x i * x j) else 0) + (if !I i && I j then x j * x j else 0)) := by
      intro i j; cases (!I i && I j)
      · simp [Real.add_zero]
      · simp only [↓reduceIte]
        calc (x i + x j) * (x i + x j)
            = x i * x i + x j * x i + (x i * x j + x j * x j) := by
                rw [Real.left_distrib, Real.right_distrib, Real.right_distrib]
          _ = x i * x i + ((2 : Real) * (x i * x j) + x j * x j) := by
                rw [Real.mul_comm (x j) (x i), Real.two_mul_eq_add, Real.add_assoc, ← Real.add_assoc (x i * x j)]
    rw [finSum_congr (fun i => finSum_congr (fun j => hexp i j))]
    rw [finSum_congr (fun i => by rw [finSum_add, finSum_add])]
    rw [finSum_add, finSum_add]
    have t1 : finSum n (fun i => finSum n (fun j => if !I i && I j then x i * x i else 0)) = Real.ofNat α * N_C := by
      have hr : ∀ i, finSum n (fun j => if !I i && I j then x i * x i else 0) =
                     Real.ofNat α * (if !I i then x i * x i else 0) := by
        intro i; cases hi : I i
        · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          rw [← hcard]; exact finSum_indicator_const I (x i * x i)
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Real.mul_zero]
          exact finSum_zero n
      rw [finSum_congr hr, finSum_mul_left]
    have t2 : finSum n (fun i => finSum n (fun j => if !I i && I j then (2 : Real) * (x i * x j) else 0)) =
              (2 : Real) * S_C * S_I := by
      have hr : ∀ i, finSum n (fun j => if !I i && I j then (2 : Real) * (x i * x j) else 0) =
                     (2 : Real) * ((if !I i then x i else 0) * S_I) := by
        intro i; cases hi : I i
        · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          dsimp [S_I]; rw [← finSum_mul_left, ← finSum_mul_left]
          apply finSum_congr; intro j; cases I j <;> simp [Real.mul_zero]
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Real.zero_mul, Real.mul_zero]
          exact finSum_zero n
      rw [finSum_congr hr, finSum_mul_left, finSum_mul_right, Real.mul_assoc]
    have t3 : finSum n (fun i => finSum n (fun j => if !I i && I j then x j * x j else 0)) = Real.ofNat k * N_I := by
      rw [finSum_swap]
      have hr : ∀ j, finSum n (fun i => if !I i && I j then x j * x j else 0) =
                     Real.ofNat k * (if I j then x j * x j else 0) := by
        intro j; cases hj : I j
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Real.mul_zero]
          exact finSum_zero n
        · simp only [Bool.and_true, ↓reduceIte]
          rw [← hk_card]; exact finSum_indicator_const (fun i => !I i) (x j * x j)
      rw [finSum_congr hr, finSum_mul_left]
    rw [t1, t2, t3, ← Real.add_assoc]
  -- Term 4: symmetric to Term 3
  have hIC : finSum n (fun i => finSum n (fun j => if I i && !I j then (x i + x j) * (x i + x j) else 0)) =
      Real.ofNat α * N_C + (2 : Real) * S_C * S_I + Real.ofNat k * N_I := by
    rw [finSum_swap]
    rw [finSum_congr (fun j => finSum_congr (fun i => by rw [Bool.and_comm (I i) (!I j), Real.add_comm (x i) (x j)]))]
    exact hCI
  rw [hCC, hdiag, hCI, hIC]
  -- Now combine:
  -- (2*(k*N_C) + 2*(S_C*S_C) - 2*(2*N_C)) + ((α*N_C + 2*S_C*S_I + k*N_I) + (α*N_C + 2*S_C*S_I + k*N_I))
  -- = 2 * ((n - 2)*N_C + k*N_I + S_C*S_C + 2*S_C*S_I)
  have hnc : Real.ofNat k * N_C - (2 : Real) * N_C + Real.ofNat α * N_C = Real.ofNat (n - 2) * N_C := by
    have hnat : Real.ofNat (n - 2) + (2 : Real) = Real.ofNat k + Real.ofNat α := by
      have : (n - 2) + 2 = k + α := by omega
      change Real.ofNat (n - 2) + Real.ofNat 2 = Real.ofNat k + Real.ofNat α
      rw [← Real.ofNat_add, ← Real.ofNat_add, this]
    have hmul := congrArg (fun z => z * N_C) hnat
    rw [Real.right_distrib, Real.right_distrib] at hmul
    calc Real.ofNat k * N_C - (2 : Real) * N_C + Real.ofNat α * N_C
        = (Real.ofNat k * N_C + Real.ofNat α * N_C) + -((2 : Real) * N_C) := by
            rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-((2 : Real) * N_C)), ← Real.add_assoc]
      _ = (Real.ofNat (n - 2) * N_C + (2 : Real) * N_C) + -((2 : Real) * N_C) := by rw [← hmul]
      _ = Real.ofNat (n - 2) * N_C := by rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
  have h2CI : (Real.ofNat α * N_C + (2 : Real) * S_C * S_I + Real.ofNat k * N_I) +
              (Real.ofNat α * N_C + (2 : Real) * S_C * S_I + Real.ofNat k * N_I) =
              (2 : Real) * (Real.ofNat α * N_C + (2 : Real) * S_C * S_I + Real.ofNat k * N_I) :=
    (Real.two_mul_eq_add _).symm
  rw [h2CI]
  have hlhs : (2 : Real) * (Real.ofNat k * N_C) + (2 : Real) * (S_C * S_C) - (2 : Real) * ((2 : Real) * N_C) =
              (2 : Real) * ((Real.ofNat k * N_C - (2 : Real) * N_C) + S_C * S_C) := by
    rw [Real.left_distrib, Real.mul_sub, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.add_assoc, Real.add_comm ((2 : Real) * (S_C * S_C)), ← Real.add_assoc]
  rw [hlhs, ← Real.left_distrib]
  congr 1
  -- Rearrange ((k*N_C - 2*N_C) + S_C*S_C) + (α*N_C + 2*S_C*S_I + k*N_I) = (n-2)*N_C + k*N_I + S_C*S_C + 2*S_C*S_I
  calc (Real.ofNat k * N_C - (2 : Real) * N_C + S_C * S_C) +
       (Real.ofNat α * N_C + (2 : Real) * S_C * S_I + Real.ofNat k * N_I)
      = ((Real.ofNat k * N_C - (2 : Real) * N_C + Real.ofNat α * N_C) + Real.ofNat k * N_I) +
        (S_C * S_C + (2 : Real) * S_C * S_I) := by
          let A := Real.ofNat k * N_C - (2 : Real) * N_C
          let B := S_C * S_C
          let C1 := Real.ofNat α * N_C
          let D := (2 : Real) * S_C * S_I
          let E := Real.ofNat k * N_I
          calc (A + B) + (C1 + D + E)
              = (A + B) + (C1 + (D + E)) := by rw [Real.add_assoc C1 D E]
            _ = (A + C1) + (B + (D + E)) := Real.add_four A B C1 (D + E)
            _ = (A + C1) + (E + (B + D)) := by
                  congr 1; rw [Real.add_comm D E, ← Real.add_assoc B E D, Real.add_comm B E, Real.add_assoc E B D]
            _ = ((A + C1) + E) + (B + D) := (Real.add_assoc (A + C1) E (B + D)).symm
    _ = Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I + S_C * S_C + (2 : Real) * S_C * S_I := by
          rw [hnc, ← Real.add_assoc]

-- Exact extremal eigenvalues of complete split graph CS(n, n - α)
theorem completeSplit_spectrum_bounds {n α : Nat} (hn : 2 ≤ n) (hα1 : 1 ≤ α) (hαn : α < n)
    (I : Fin n → Bool) (hcard : finCard n I = α) :
    ∃ (lamP lamM : Real),
      lamP + lamM + Real.ofNat (2 * α) = Real.ofNat (3 * n - 2) ∧
      IsLargestQEigenvalue (SimpleGraph.completeSplit n I) lamP ∧
      IsSmallestQEigenvalue (SimpleGraph.completeSplit n I) lamM := by
  let k := n - α
  have hk1 : 1 ≤ k := by omega
  have hα_pos : (0 : Real) < Real.ofNat α := Real.ofNat_pos (by omega)
  have hk_pos : (0 : Real) < Real.ofNat k := Real.ofNat_pos (by omega)
  let disc : Real := Real.ofNat ((n - 2) * (n - 2) + 4 * k * α)
  have h4kα_pos : 0 < 4 * k * α := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hdisc_pos : (0 : Real) < disc := Real.ofNat_pos (by omega)
  rcases Real.exists_sqrt hdisc_pos.1 with ⟨s, hs_nn, hs_sq⟩
  have hs_pos : (0 : Real) < s := by
    refine ⟨hs_nn, fun h0 => hdisc_pos.2 ?_⟩
    rw [← hs_sq, ← h0, Real.zero_mul]
  let T : Real := Real.ofNat (3 * n - 2 * α - 2)
  let half : Real := Real.ofRat RatQ.half
  let lamP : Real := (T + s) * half
  let lamM : Real := (T - s) * half
  have h2half : (2 : Real) * half = 1 := Real.two_mul_half
  have hsum_pm : lamP + lamM = T := by
    dsimp [lamP, lamM]
    rw [← Real.right_distrib, Real.sub_eq_add_neg, Real.add_four, Real.add_neg_cancel,
        Real.add_zero, ← Real.two_mul_eq_add, Real.mul_comm ((2 : Real) * T) half,
        ← Real.mul_assoc, Real.mul_comm half (2 : Real), h2half, Real.one_mul]
  have hsum_target : lamP + lamM + Real.ofNat (2 * α) = Real.ofNat (3 * n - 2) := by
    rw [hsum_pm]; dsimp [T]; rw [← Real.ofNat_add]
    congr 1; omega
  -- Key identities for 2*(lamP - k), 2*(k - lamM), and characteristic equation
  have hT_eq : T = Real.ofNat (n - 2) + (2 : Real) * Real.ofNat k := by
    dsimp [T]
    have : 3 * n - 2 * α - 2 = (n - 2) + 2 * k := by omega
    rw [this, Real.ofNat_add, Real.ofNat_mul]; rfl
  have h2lamP : (2 : Real) * lamP = T + s := by
    dsimp [lamP]; rw [Real.mul_comm (2 : Real), Real.mul_assoc, Real.mul_comm half, h2half, Real.mul_one]
  have h2lamM : (2 : Real) * lamM = T - s := by
    dsimp [lamM]; rw [Real.mul_comm (2 : Real), Real.mul_assoc, Real.mul_comm half, h2half, Real.mul_one]
  have h2p_sub_k : (2 : Real) * (lamP - Real.ofNat k) = Real.ofNat (n - 2) + s := by
    rw [Real.mul_sub, h2lamP, hT_eq, Real.add_assoc, Real.add_comm ((2 : Real) * Real.ofNat k),
        ← Real.add_assoc, Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
  have h2k_sub_m : (2 : Real) * (Real.ofNat k - lamM) = s - Real.ofNat (n - 2) := by
    rw [Real.mul_sub, h2lamM, hT_eq, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.neg_add, Real.neg_add, Real.neg_neg, ← Real.add_assoc ((2 : Real) * Real.ofNat k),
        Real.add_comm (-(Real.ofNat (n - 2))) (-((2 : Real) * Real.ofNat k)),
        ← Real.add_assoc ((2 : Real) * Real.ofNat k), Real.add_neg_cancel, Real.zero_add,
        Real.add_comm (-(Real.ofNat (n - 2))) s]
  -- Positivity of (lamP - k) and (k - lamM)
  have hlamP_gt_k : (0 : Real) < lamP - Real.ofNat k := by
    apply Real.lt_of_two_mul_lt; rw [Real.mul_zero, h2p_sub_k]
    exact Real.lt_of_le_of_lt (Real.ofNat_le (Nat.zero_le _))
      (by have := Real.add_lt_add_left hs_pos (Real.ofNat (n - 2)); rw [Real.add_zero] at this; exact this)
  have hs_gt_n2 : Real.ofNat (n - 2) < s := by
    rcases Real.lt_or_ge (Real.ofNat (n - 2)) s with hlt | hge
    · exact hlt
    · exfalso
      have hsq_le : s * s ≤ Real.ofNat (n - 2) * Real.ofNat (n - 2) :=
        Real.le_trans (Real.mul_le_mul_of_nonneg_left hge hs_nn)
                      (Real.mul_le_mul_of_nonneg_right hge (Real.ofNat_le (Nat.zero_le _)))
      rw [hs_sq] at hsq_le
      have hlt_disc : Real.ofNat (n - 2) * Real.ofNat (n - 2) < disc := by
        dsimp [disc]; rw [← Real.ofNat_mul]
        exact Real.ofRat_lt (RatQ.ofNat_lt_ofNat (by omega))
      exact Real.not_lt_of_le hsq_le hlt_disc
  have hk_gt_lamM : (0 : Real) < Real.ofNat k - lamM := by
    apply Real.lt_of_two_mul_lt; rw [Real.mul_zero, h2k_sub_m]
    refine ⟨Real.sub_nonneg.mpr hs_gt_n2.1, fun h0 => hs_gt_n2.2 ?_⟩
    calc Real.ofNat (n - 2) = Real.ofNat (n - 2) + 0 := (Real.add_zero _).symm
      _ = Real.ofNat (n - 2) + (s - Real.ofNat (n - 2)) := by rw [h0]
      _ = s := by rw [Real.sub_eq_add_neg, Real.add_comm s, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
  -- Nonnegativity of (lamP - (n - 2)) and ((n - 2) - lamM)
  have hlamP_ge_n2 : (0 : Real) ≤ lamP - Real.ofNat (n - 2) := by
    -- 2*(lamP - (n - 2)) = s + 2*k - (n - 2) ≥ 0 since s ≥ n - 2 and 2*k ≥ 0
    apply Real.le_of_two_mul_le; rw [Real.mul_zero, Real.mul_sub, h2lamP, hT_eq]
    have heq : Real.ofNat (n - 2) + (2 : Real) * Real.ofNat k + s - (2 : Real) * Real.ofNat (n - 2) =
               (2 : Real) * Real.ofNat k + (s - Real.ofNat (n - 2)) := by
      rw [Real.two_mul_eq_add (Real.ofNat (n - 2)), Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add]
      rw [Real.add_assoc (Real.ofNat (n - 2)), Real.add_assoc (Real.ofNat (n - 2)),
          Real.add_comm ((2 : Real) * Real.ofNat k + s), ← Real.add_assoc (Real.ofNat (n - 2)),
          ← Real.add_assoc (Real.ofNat (n - 2)), Real.add_neg_cancel, Real.zero_add,
          Real.add_comm (-(Real.ofNat (n - 2))), Real.add_assoc]
    rw [heq]
    have h1 := Real.add_le_add (Real.mul_nonneg (Real.ofNat_le (show 0 ≤ 2 by omega)) hk_pos.1)
                               (Real.sub_nonneg.mpr hs_gt_n2.1)
    rw [Real.add_zero] at h1; exact h1
  have hn2_ge_lamM : (0 : Real) ≤ Real.ofNat (n - 2) - lamM := by
    -- (n - 2) - lamM: check 2*((n - 2) - lamM) = s + (n - 2) - 2*k
    -- Since s^2 = (n - 2)^2 + 4*k*α and (2*k - (n - 2))^2 = (n - 2)^2 + 4*k^2 - 4*k*(n - 2)
    -- s^2 - (2*k - (n - 2))^2 = 4*k*(α + n - 2 - k) = 8*k*(α - 1) ≥ 0!
    apply Real.le_of_two_mul_le; rw [Real.mul_zero, Real.mul_sub, h2lamM, hT_eq]
    have heq : (2 : Real) * Real.ofNat (n - 2) - (Real.ofNat (n - 2) + (2 : Real) * Real.ofNat k - s) =
               s - ((2 : Real) * Real.ofNat k - Real.ofNat (n - 2)) := by
      let N2 := Real.ofNat (n - 2)
      let K2 := (2 : Real) * Real.ofNat k
      change (2 : Real) * N2 - (N2 + K2 - s) = s - (K2 - N2)
      calc (2 : Real) * N2 - (N2 + K2 - s)
          = (N2 + N2) + ((-N2 + -K2) + s) := by
              rw [Real.two_mul_eq_add, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
                  Real.neg_add, Real.neg_add, Real.neg_neg]
        _ = ((N2 + -N2) + (N2 + -K2)) + s := by
              rw [← Real.add_assoc, Real.add_four N2 N2 (-N2) (-K2)]
        _ = s - (K2 - N2) := by
              rw [Real.add_neg_cancel, Real.zero_add, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
                  Real.neg_add, Real.neg_neg, Real.add_comm (N2 + -K2) s, Real.add_comm N2 (-K2)]
    rw [heq]; apply Real.sub_nonneg.mpr
    let d := (2 : Real) * Real.ofNat k - Real.ofNat (n - 2)
    rcases Real.lt_or_ge s d with hlt | hge
    · exfalso
      have hd_pos : (0 : Real) < d := Real.lt_trans hs_pos hlt
      have hsq_lt : s * s < d * d :=
        Real.lt_trans (Real.mul_lt_mul_of_pos_left hlt hs_pos)
                      (Real.mul_lt_mul_of_pos_right hlt hd_pos)
      rw [hs_sq] at hsq_lt
      have hd_sq : d * d + Real.ofNat (8 * k * (α - 1)) = disc := by
        dsimp [d, disc]
        have hnat : (2 * k) * (2 * k) + (n - 2) * (n - 2) + 8 * k * (α - 1) =
                    (n - 2) * (n - 2) + 4 * k * α + 2 * (2 * k * (n - 2)) := by
          have h1 : ((k : Int) + (α : Int)) = (n : Int) := by omega
          have h2 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
          have h3 : ((α - 1 : Nat) : Int) = (α : Int) - 1 := by omega
          have hint : (((2 * k) * (2 * k) + (n - 2) * (n - 2) + 8 * k * (α - 1) : Nat) : Int) =
                      (((n - 2) * (n - 2) + 4 * k * α + 2 * (2 * k * (n - 2)) : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul, h2, h3]
            grind
          exact Int.ofNat.inj hint
        have hreal : Real.ofNat ((2 * k) * (2 * k)) + Real.ofNat ((n - 2) * (n - 2)) + Real.ofNat (8 * k * (α - 1)) =
                     Real.ofNat ((n - 2) * (n - 2) + 4 * k * α) + Real.ofNat (2 * (2 * k * (n - 2))) := by
          rw [← Real.ofNat_add, ← Real.ofNat_add, ← Real.ofNat_add, hnat]
        have hexp : ((2 : Real) * Real.ofNat k - Real.ofNat (n - 2)) *
                    ((2 : Real) * Real.ofNat k - Real.ofNat (n - 2)) +
                    Real.ofNat (2 * (2 * k * (n - 2))) =
                    Real.ofNat ((2 * k) * (2 * k)) + Real.ofNat ((n - 2) * (n - 2)) := by
          let A := (2 : Real) * Real.ofNat k
          let B := Real.ofNat (n - 2)
          have hA2 : A * A = Real.ofNat ((2 * k) * (2 * k)) := by
            dsimp [A]; rw [Real.ofNat_mul]; rw [Real.ofNat_mul]; rfl
          have hB2 : B * B = Real.ofNat ((n - 2) * (n - 2)) := (Real.ofNat_mul _ _).symm
          have h2AB : (2 : Real) * (A * B) = Real.ofNat (2 * (2 * k * (n - 2))) := by
            dsimp [A, B]; rw [Real.ofNat_mul, Real.ofNat_mul, Real.ofNat_mul]; rfl
          rw [← hA2, ← hB2, ← h2AB]
          calc (A - B) * (A - B) + (2 : Real) * (A * B)
              = (A * A + -(B * A) + (-(A * B) + B * B)) + (A * B + A * B) := by
                  rw [Real.sub_eq_add_neg, Real.left_distrib, Real.right_distrib, Real.right_distrib,
                      Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_mul, Real.neg_neg, Real.two_mul_eq_add]
            _ = (A * A + B * B) + (-(A * B) + -(A * B) + (A * B + A * B)) := by
                  rw [Real.mul_comm B A, Real.add_comm (-(A * B)) (B * B)]
                  rw [Real.add_four (A * A) (-(A * B)) (B * B) (-(A * B)), Real.add_assoc]
            _ = A * A + B * B := by
                  rw [Real.add_four (-(A * B)) (-(A * B)) (A * B) (A * B),
                      Real.neg_add_cancel, Real.add_zero, Real.add_zero]
        have htot : ((2 : Real) * Real.ofNat k - Real.ofNat (n - 2)) *
                    ((2 : Real) * Real.ofNat k - Real.ofNat (n - 2)) +
                    Real.ofNat (8 * k * (α - 1)) + Real.ofNat (2 * (2 * k * (n - 2))) =
                    Real.ofNat ((n - 2) * (n - 2) + 4 * k * α) + Real.ofNat (2 * (2 * k * (n - 2))) := by
          rw [Real.add_assoc, Real.add_comm (Real.ofNat (8 * k * (α - 1))), ← Real.add_assoc, hexp, hreal]
        have hsub := congrArg (fun z => z + -(Real.ofNat (2 * (2 * k * (n - 2))))) htot
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero,
            Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at hsub
        exact hsub
      have hle_disc : d * d ≤ disc := by
        rw [← hd_sq]
        have h0 : (0 : Real) ≤ Real.ofNat (8 * k * (α - 1)) := Real.ofNat_le (Nat.zero_le _)
        have := Real.add_le_add_left h0 (d * d)
        rw [Real.add_zero] at this; exact this
      exact Real.not_lt_of_le hle_disc hsq_lt
    · exact hge
  -- Characteristic equations:
  -- (lamP - (n + k - 2)) * (lamP - k) = k * α
  -- ((n + k - 2) - lamM) * (k - lamM) = k * α
  have hcharP : (lamP - Real.ofNat (n + k - 2)) * (lamP - Real.ofNat k) = Real.ofNat k * Real.ofNat α := by
    have h4 : (2 : Real) * (lamP - Real.ofNat (n + k - 2)) * ((2 : Real) * (lamP - Real.ofNat k)) =
              (2 : Real) * ((2 : Real) * (Real.ofNat k * Real.ofNat α)) := by
      have h1 : (2 : Real) * (lamP - Real.ofNat (n + k - 2)) = s - Real.ofNat (n - 2) := by
        rw [Real.mul_sub, h2lamP, hT_eq]
        have hnat : 2 * (n + k - 2) = 2 * (n - 2) + 2 * k := by omega
        have hreal : (2 : Real) * Real.ofNat (n + k - 2) =
                     (2 : Real) * Real.ofNat (n - 2) + (2 : Real) * Real.ofNat k := by
          change Real.ofNat 2 * Real.ofNat (n + k - 2) = Real.ofNat 2 * Real.ofNat (n - 2) + Real.ofNat 2 * Real.ofNat k
          rw [← Real.ofNat_mul, ← Real.ofNat_mul, ← Real.ofNat_mul, ← Real.ofNat_add, hnat]
        rw [hreal, Real.two_mul_eq_add (Real.ofNat (n - 2)), Real.sub_eq_add_neg, Real.sub_eq_add_neg,
            Real.neg_add, Real.neg_add]
        -- (n-2) + 2k + s + (-(n-2) + -(n-2) + -2k) = s + -(n-2)
        calc Real.ofNat (n - 2) + (2 : Real) * Real.ofNat k + s +
             (-(Real.ofNat (n - 2)) + -(Real.ofNat (n - 2)) + -((2 : Real) * Real.ofNat k))
            = (Real.ofNat (n - 2) + -(Real.ofNat (n - 2))) +
              (((2 : Real) * Real.ofNat k + -((2 : Real) * Real.ofNat k)) + (s + -(Real.ofNat (n - 2)))) := by
                rw [Real.add_assoc (Real.ofNat (n - 2)), Real.add_assoc (-(Real.ofNat (n - 2)))]
                rw [Real.add_four (Real.ofNat (n - 2)) _ (-(Real.ofNat (n - 2))) _]
                congr 1
                rw [Real.add_comm (-(Real.ofNat (n - 2))) (-((2 : Real) * Real.ofNat k)),
                    Real.add_four ((2 : Real) * Real.ofNat k) s (-((2 : Real) * Real.ofNat k)) (-(Real.ofNat (n - 2)))]
          _ = s + -(Real.ofNat (n - 2)) := by
                rw [Real.add_neg_cancel, Real.add_neg_cancel, Real.zero_add, Real.zero_add]
      rw [h1, h2p_sub_k]
      have hdiffsq : (s - Real.ofNat (n - 2)) * (Real.ofNat (n - 2) + s) =
                     s * s - Real.ofNat (n - 2) * Real.ofNat (n - 2) := by
        rw [Real.add_comm (Real.ofNat (n - 2)) s, Real.sub_eq_add_neg, Real.left_distrib,
            Real.right_distrib, Real.right_distrib, Real.neg_mul, Real.neg_mul,
            Real.mul_comm (Real.ofNat (n - 2)) s, Real.add_assoc, ← Real.add_assoc (-(s * Real.ofNat (n - 2))),
            Real.neg_add_cancel, Real.zero_add, ← Real.sub_eq_add_neg]
      rw [hdiffsq, hs_sq]; dsimp [disc]
      rw [Real.ofNat_add, Real.ofNat_mul, Real.ofNat_mul, Real.ofNat_mul]
      rw [Real.sub_eq_add_neg, Real.add_comm (Real.ofNat (n - 2) * Real.ofNat (n - 2)),
          Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
      have h4eq : Real.ofNat 4 = (2 : Real) * (2 : Real) := by
        change Real.ofNat 4 = Real.ofNat 2 * Real.ofNat 2; rw [← Real.ofNat_mul]
      rw [h4eq, Real.mul_assoc, Real.mul_assoc]
    have h4' : (2 : Real) * ((2 : Real) * ((lamP - Real.ofNat (n + k - 2)) * (lamP - Real.ofNat k))) =
               (2 : Real) * ((2 : Real) * (Real.ofNat k * Real.ofNat α)) := by
      calc (2 : Real) * ((2 : Real) * ((lamP - Real.ofNat (n + k - 2)) * (lamP - Real.ofNat k)))
          = (2 : Real) * (lamP - Real.ofNat (n + k - 2)) * ((2 : Real) * (lamP - Real.ofNat k)) := by
              rw [Real.mul_assoc (2 : Real) (lamP - Real.ofNat (n + k - 2)),
                  ← Real.mul_assoc (lamP - Real.ofNat (n + k - 2)) (2 : Real),
                  Real.mul_comm (lamP - Real.ofNat (n + k - 2)) (2 : Real),
                  Real.mul_assoc (2 : Real) (lamP - Real.ofNat (n + k - 2)),
                  ← Real.mul_assoc (2 : Real)]
        _ = (2 : Real) * ((2 : Real) * (Real.ofNat k * Real.ofNat α)) := h4
    exact Real.cancel_two (Real.cancel_two h4')
  have hcharM : (Real.ofNat (n + k - 2) - lamM) * (Real.ofNat k - lamM) = Real.ofNat k * Real.ofNat α := by
    have hsum1 : Real.ofNat (n + k - 2) - lamM = lamP - Real.ofNat k := by
      have hnat : (n + k - 2) + k = 3 * n - 2 * α - 2 := by omega
      have hreal : Real.ofNat (n + k - 2) + Real.ofNat k = lamP + lamM := by
        rw [hsum_pm]; dsimp [T]; rw [← Real.ofNat_add, hnat]
      calc Real.ofNat (n + k - 2) - lamM
          = (Real.ofNat (n + k - 2) + Real.ofNat k) + (-Real.ofNat k + -lamM) := by
              rw [Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc (Real.ofNat k),
                  Real.add_neg_cancel, Real.zero_add]
        _ = (lamP + lamM) + (-Real.ofNat k + -lamM) := by rw [hreal]
        _ = lamP - Real.ofNat k := by
              rw [Real.add_four, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg]
    have hsum2 : Real.ofNat k - lamM = lamP - Real.ofNat (n + k - 2) := by
      have hnat : (n + k - 2) + k = 3 * n - 2 * α - 2 := by omega
      have hreal : Real.ofNat (n + k - 2) + Real.ofNat k = lamP + lamM := by
        rw [hsum_pm]; dsimp [T]; rw [← Real.ofNat_add, hnat]
      calc Real.ofNat k - lamM
          = (Real.ofNat (n + k - 2) + Real.ofNat k) + (-Real.ofNat (n + k - 2) + -lamM) := by
              rw [Real.sub_eq_add_neg, Real.add_comm (Real.ofNat (n + k - 2)), Real.add_assoc,
                  ← Real.add_assoc (Real.ofNat (n + k - 2)), Real.add_neg_cancel, Real.zero_add]
        _ = (lamP + lamM) + (-Real.ofNat (n + k - 2) + -lamM) := by rw [hreal]
        _ = lamP - Real.ofNat (n + k - 2) := by
              rw [Real.add_four, Real.add_neg_cancel, Real.add_zero, ← Real.sub_eq_add_neg]
    rw [hsum1, hsum2, Real.mul_comm]; exact hcharP
  -- Explicit eigenvectors wP and wM of H = completeSplit n I
  let H := SimpleGraph.completeSplit n I
  have hk_card : finCard n (fun j => !I j) = k := by
    have hcomp := finCard_complement I; omega
  have heig_gen : ∀ (lam : Real),
      (lam - Real.ofNat (n + k - 2)) * (lam - Real.ofNat k) = Real.ofNat k * Real.ofNat α →
      IsQEigenvalue H lam := by
    intro lam hchar
    let w : Fin n → Real := fun i => if I i then Real.ofNat k else lam - Real.ofNat k
    refine ⟨w, ?_, ?_⟩
    · -- normSq w ≠ 0 because ∃ i ∈ I (as α ≥ 1) and w i = k ≥ 1
      rcases exists_of_finCard_pos (show 0 < finCard n I by omega) with ⟨i0, hi0⟩
      have hpos : (0 : Real) < normSq w := by
        apply finSum_pos_of_nonneg_exists_pos (k := i0)
        · intro i; exact Real.sq_nonneg (w i)
        · dsimp [w]; rw [hi0]; simp only [↓reduceIte]; exact Real.mul_pos hk_pos hk_pos
      exact hpos.2.symm
    · intro i
      unfold qMul; rw [deg_completeSplit]
      cases hi : I i
      · -- i ∈ C: deg = n - 1, neighbors = (C \ {i}) ∪ I
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hwi : w i = lam - Real.ofNat k := by dsimp [w]; rw [hi]; rfl
        rw [hwi]
        have hsum_adj : finSum n (fun j => if H.adj i j then w j else 0) =
            Real.ofNat (k - 1) * (lam - Real.ofNat k) + Real.ofNat α * Real.ofNat k := by
          rw [finSum_split_bool I]
          have hI_part : finSum n (fun j => if I j then (if H.adj i j then w j else 0) else 0) =
                         Real.ofNat α * Real.ofNat k := by
            have hpt : ∀ j, (if I j then (if H.adj i j then w j else 0) else 0) =
                            (if I j then Real.ofNat k else 0) := by
              intro j; cases hj : I j
              · simp
              · have hne : i ≠ j := by intro heq; subst heq; rw [hi] at hj; cases hj
                have hadj : H.adj i j = true := by
                  dsimp [H, SimpleGraph.completeSplit]; rw [beq_false_of_ne hne, hi]; simp
                simp [hadj, w, hj]
            rw [finSum_congr hpt, finSum_indicator_const, hcard]
          have hC_part : finSum n (fun j => if !I j then (if H.adj i j then w j else 0) else 0) =
                         Real.ofNat (k - 1) * (lam - Real.ofNat k) := by
            have hpt : ∀ j, (if !I j then (if H.adj i j then w j else 0) else 0) =
                            (if !I j then lam - Real.ofNat k else 0) -
                            (if j == i then lam - Real.ofNat k else 0) := by
              intro j
              by_cases heq : j = i
              · subst heq; simp [hi, H.loopless, Real.sub_self]
              · have hne : (j == i) = false := beq_false_of_ne heq
                cases hj : I j
                · have hadj : H.adj i j = true := by
                    dsimp [H, SimpleGraph.completeSplit]; rw [beq_false_of_ne (Ne.symm heq), hi]; simp
                  simp [hadj, hne, w, hj, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
                · simp [hne, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
            rw [finSum_congr hpt, finSum_sub, finSum_indicator_const, finSum_single i, hk_card]
            have hnat : Real.ofNat k = Real.ofNat (k - 1) + (1 : Real) := by
              have : k = (k - 1) + 1 := by omega
              change Real.ofNat k = Real.ofNat (k - 1) + Real.ofNat 1
              rw [← Real.ofNat_add, ← this]
            rw [hnat, Real.right_distrib, Real.one_mul, Real.sub_eq_add_neg,
                Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          rw [hI_part, hC_part, Real.add_comm]
        rw [hsum_adj, ← Real.add_assoc, ← Real.right_distrib]
        have hnk : Real.ofNat (n - 1) + Real.ofNat (k - 1) = Real.ofNat (n + k - 2) := by
          rw [← Real.ofNat_add]; congr 1; omega
        rw [hnk, Real.mul_comm (Real.ofNat α) (Real.ofNat k), ← hchar]
        rw [Real.sub_mul]
        let y := lam - Real.ofNat k
        change Real.ofNat (n + k - 2) * y + (lam * y - Real.ofNat (n + k - 2) * y) = lam * y
        rw [Real.sub_eq_add_neg, Real.add_comm (lam * y), ← Real.add_assoc,
            Real.add_neg_cancel, Real.zero_add]
      · -- i ∈ I: deg = k, neighbors = C (all k vertices)
        simp only [↓reduceIte, hk_card]
        have hwi : w i = Real.ofNat k := by dsimp [w]; rw [hi]; rfl
        rw [hwi]
        have hsum_adj : finSum n (fun j => if H.adj i j then w j else 0) =
                        Real.ofNat k * (lam - Real.ofNat k) := by
          have hpt : ∀ j, (if H.adj i j then w j else 0) = (if !I j then lam - Real.ofNat k else 0) := by
            intro j; cases hj : I j
            · have hne : i ≠ j := by intro heq; subst heq; rw [hi] at hj; cases hj
              have hadj : H.adj i j = true := by
                dsimp [H, SimpleGraph.completeSplit]; rw [beq_false_of_ne hne, hi, hj]; simp
              simp [hadj, w, hj]
            · have hadj : H.adj i j = false := by
                dsimp [H, SimpleGraph.completeSplit]; by_cases h : i = j
                · subst h; simp
                · rw [beq_false_of_ne h, hi, hj]; simp
              simp [hadj]
          rw [finSum_congr hpt, finSum_indicator_const, hk_card]
        rw [hsum_adj, ← Real.left_distrib, Real.sub_eq_add_neg, Real.add_comm lam,
            ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add, Real.mul_comm]
  -- Quadratic form upper bound: quadForm H x ≤ lamP * normSq x
  have hupper : ∀ x : Fin n → Real, quadForm H x ≤ lamP * normSq x := by
    intro x
    let S_C := finSum n (fun i => if !I i then x i else 0)
    let N_C := finSum n (fun i => if !I i then x i * x i else 0)
    let S_I := finSum n (fun i => if I i then x i else 0)
    let N_I := finSum n (fun i => if I i then x i * x i else 0)
    have hnorm : normSq x = N_C + N_I := by
      unfold normSq innerProd
      rw [finSum_split_bool I, Real.add_comm]
    have hqf : quadForm H x =
        Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I + S_C * S_C + (2 : Real) * S_C * S_I :=
      quadForm_completeSplit hn I hcard x
    let V_C := Real.ofNat k * N_C - S_C * S_C
    let V_I := Real.ofNat α * N_I - S_I * S_I
    have hVC : (0 : Real) ≤ V_C := by
      have := subset_cauchy_schwarz (fun i => !I i) x; rw [hk_card] at this; exact this
    have hVI : (0 : Real) ≤ V_I := by
      have := subset_cauchy_schwarz I x; rw [hcard] at this; exact this
    -- Show 0 ≤ k * α * (lamP - k) * (lamP * normSq x - quadForm H x)
    let C := Real.ofNat k * Real.ofNat α * (lamP - Real.ofNat k)
    have hC_pos : (0 : Real) < C := Real.mul_pos (Real.mul_pos hk_pos hα_pos) hlamP_gt_k
    have hmain_id : C * (lamP * normSq x - quadForm H x) =
        Real.ofNat α * (lamP - Real.ofNat k) * (lamP - Real.ofNat (n - 2)) * V_C +
        Real.ofNat k * ((lamP - Real.ofNat k) * (lamP - Real.ofNat k)) * V_I +
        Real.ofNat k * ((Real.ofNat α * S_C - (lamP - Real.ofNat k) * S_I) *
                        (Real.ofNat α * S_C - (lamP - Real.ofNat k) * S_I)) := by
      -- Substitute normSq x = N_C + N_I, quadForm H x = ..., and use V_C = k*N_C - S_C^2, V_I = α*N_I - S_I^2
      -- First express k * α * (lamP * (N_C + N_I) - quadForm H x):
      have hstep1 : Real.ofNat k * Real.ofNat α * (lamP * normSq x - quadForm H x) =
          Real.ofNat α * (lamP - Real.ofNat (n - 2)) * V_C +
          Real.ofNat k * (lamP - Real.ofNat k) * V_I +
          (Real.ofNat α * (lamP - Real.ofNat (n + k - 2)) * (S_C * S_C) -
           (2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I +
           Real.ofNat k * (lamP - Real.ofNat k) * (S_I * S_I)) := by
        rw [hnorm, hqf]
        have hnk : Real.ofNat (n + k - 2) = Real.ofNat (n - 2) + Real.ofNat k := by
          rw [← Real.ofNat_add]; congr 1; omega
        have hkNC : Real.ofNat k * N_C = V_C + S_C * S_C := by
          dsimp [V_C]; rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
        have hαNI : Real.ofNat α * N_I = V_I + S_I * S_I := by
          dsimp [V_I]; rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
        -- Expand LHS: k * α * ((lamP - (n-2))*N_C + (lamP - k)*N_I - S_C^2 - 2*S_C*S_I)
        have hlhs_re : lamP * (N_C + N_I) - (Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I + S_C * S_C + (2 : Real) * S_C * S_I) =
            (lamP - Real.ofNat (n - 2)) * N_C + (lamP - Real.ofNat k) * N_I - S_C * S_C - (2 : Real) * S_C * S_I := by
          rw [Real.left_distrib, Real.sub_mul, Real.sub_mul]
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.sub_eq_add_neg, Real.neg_add, Real.neg_add, Real.neg_add]
          calc (lamP * N_C + lamP * N_I) +
               ((-(Real.ofNat (n - 2) * N_C) + -(Real.ofNat k * N_I) + -(S_C * S_C)) + -((2 : Real) * S_C * S_I))
              = ((lamP * N_C + lamP * N_I) + (-(Real.ofNat (n - 2) * N_C) + -(Real.ofNat k * N_I))) +
                -(S_C * S_C) + -((2 : Real) * S_C * S_I) := by
                  rw [← Real.add_assoc (lamP * N_C + lamP * N_I), ← Real.add_assoc (lamP * N_C + lamP * N_I)]
            _ = ((lamP * N_C + -(Real.ofNat (n - 2) * N_C)) + (lamP * N_I + -(Real.ofNat k * N_I))) +
                -(S_C * S_C) + -((2 : Real) * S_C * S_I) := by
                  rw [Real.add_four (lamP * N_C) (lamP * N_I)]
        rw [hlhs_re, Real.mul_sub, Real.mul_sub, Real.left_distrib]
        have h1 : Real.ofNat k * Real.ofNat α * ((lamP - Real.ofNat (n - 2)) * N_C) =
                  Real.ofNat α * (lamP - Real.ofNat (n - 2)) * (V_C + S_C * S_C) := by
          rw [← hkNC]
          calc Real.ofNat k * Real.ofNat α * ((lamP - Real.ofNat (n - 2)) * N_C)
              = Real.ofNat α * ((lamP - Real.ofNat (n - 2)) * (Real.ofNat k * N_C)) := by
                  rw [Real.mul_comm (Real.ofNat k) (Real.ofNat α), Real.mul_assoc,
                      Real.mul_comm (Real.ofNat k) ((lamP - Real.ofNat (n - 2)) * N_C),
                      Real.mul_assoc, Real.mul_comm N_C (Real.ofNat k)]
            _ = Real.ofNat α * (lamP - Real.ofNat (n - 2)) * (Real.ofNat k * N_C) := (Real.mul_assoc _ _ _).symm
        have h2 : Real.ofNat k * Real.ofNat α * ((lamP - Real.ofNat k) * N_I) =
                  Real.ofNat k * (lamP - Real.ofNat k) * (V_I + S_I * S_I) := by
          rw [← hαNI]
          calc Real.ofNat k * Real.ofNat α * ((lamP - Real.ofNat k) * N_I)
              = Real.ofNat k * ((lamP - Real.ofNat k) * (Real.ofNat α * N_I)) := by
                  rw [Real.mul_assoc, Real.mul_comm (Real.ofNat α) ((lamP - Real.ofNat k) * N_I),
                      Real.mul_assoc, Real.mul_comm N_I (Real.ofNat α)]
            _ = Real.ofNat k * (lamP - Real.ofNat k) * (Real.ofNat α * N_I) := (Real.mul_assoc _ _ _).symm
        have h3 : Real.ofNat α * (lamP - Real.ofNat (n - 2)) * (S_C * S_C) -
                  Real.ofNat k * Real.ofNat α * (S_C * S_C) =
                  Real.ofNat α * (lamP - Real.ofNat (n + k - 2)) * (S_C * S_C) := by
          rw [hnk, Real.mul_comm (Real.ofNat k) (Real.ofNat α), ← Real.sub_mul, ← Real.mul_sub]
          congr 2
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.add_assoc]
        have h4 : Real.ofNat k * Real.ofNat α * ((2 : Real) * S_C * S_I) =
                  (2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I := by
          rw [← Real.mul_assoc, ← Real.mul_assoc]
          congr 1; congr 1
          rw [Real.mul_comm (Real.ofNat k * Real.ofNat α) (2 : Real), ← Real.mul_assoc]
        rw [h1, h2, h4, Real.left_distrib, Real.left_distrib]
        let P1 := Real.ofNat α * (lamP - Real.ofNat (n - 2)) * V_C
        let P2 := Real.ofNat α * (lamP - Real.ofNat (n - 2)) * (S_C * S_C)
        let Q1 := Real.ofNat k * (lamP - Real.ofNat k) * V_I
        let Q2 := Real.ofNat k * (lamP - Real.ofNat k) * (S_I * S_I)
        let R1 := Real.ofNat k * Real.ofNat α * (S_C * S_C)
        let R2 := (2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I
        calc (P1 + P2) + (Q1 + Q2) - R1 - R2
            = (P1 + Q1) + ((P2 - R1) - R2 + Q2) := by
                rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
                rw [Real.add_four P1 P2 Q1 Q2]
                rw [Real.add_assoc (P1 + Q1), Real.add_assoc (P1 + Q1)]
                congr 1
                rw [Real.add_assoc P2 Q2 (-R1), Real.add_comm Q2 (-R1), ← Real.add_assoc P2 (-R1) Q2,
                    Real.add_assoc (P2 + -R1) Q2 (-R2), Real.add_comm Q2 (-R2), ← Real.add_assoc]
          _ = P1 + Q1 + (Real.ofNat α * (lamP - Real.ofNat (n + k - 2)) * (S_C * S_C) - R2 + Q2) := by
                rw [h3]
      dsimp [C]
      rw [Real.mul_comm (Real.ofNat k * Real.ofNat α) (lamP - Real.ofNat k), Real.mul_assoc,
          hstep1, Real.left_distrib, Real.left_distrib]
      congr 1
      · congr 1
        · rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (lamP - Real.ofNat k) (Real.ofNat α)]
        · rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (lamP - Real.ofNat k) (Real.ofNat k),
              Real.mul_assoc (Real.ofNat k)]
      · rw [Real.left_distrib, Real.mul_sub]
        have hs1 : (lamP - Real.ofNat k) * (Real.ofNat α * (lamP - Real.ofNat (n + k - 2)) * (S_C * S_C)) =
                   Real.ofNat k * ((Real.ofNat α * S_C) * (Real.ofNat α * S_C)) := by
          calc (lamP - Real.ofNat k) * (Real.ofNat α * (lamP - Real.ofNat (n + k - 2)) * (S_C * S_C))
              = Real.ofNat α * ((lamP - Real.ofNat (n + k - 2)) * (lamP - Real.ofNat k)) * (S_C * S_C) := by
                  rw [← Real.mul_assoc, Real.mul_comm (lamP - Real.ofNat k), Real.mul_assoc (Real.ofNat α)]
            _ = Real.ofNat α * (Real.ofNat k * Real.ofNat α) * (S_C * S_C) := by rw [hcharP]
            _ = Real.ofNat k * ((Real.ofNat α * S_C) * (Real.ofNat α * S_C)) := by
                  rw [Real.mul_comm (Real.ofNat k) (Real.ofNat α), ← Real.mul_assoc (Real.ofNat α) (Real.ofNat α),
                      Real.mul_comm (Real.ofNat α * Real.ofNat α) (Real.ofNat k), Real.mul_assoc (Real.ofNat k)]
                  congr 1
                  rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofNat α) S_C, Real.mul_comm (Real.ofNat α) S_C,
                      Real.mul_assoc S_C (Real.ofNat α), ← Real.mul_assoc, Real.mul_comm S_C (Real.ofNat α)]
        have hs2 : (lamP - Real.ofNat k) * ((2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I) =
                   Real.ofNat k * ((2 : Real) * ((Real.ofNat α * S_C) * ((lamP - Real.ofNat k) * S_I))) := by
          let L := lamP - Real.ofNat k
          let K := Real.ofNat k
          let A0 := Real.ofNat α
          change L * ((2 : Real) * K * A0 * S_C * S_I) = K * ((2 : Real) * ((A0 * S_C) * (L * S_I)))
          calc L * ((2 : Real) * K * A0 * S_C * S_I)
              = K * ((2 : Real) * (A0 * S_C * (L * S_I))) := by
                  rw [Real.mul_comm (2 : Real) K, Real.mul_assoc K (2 : Real), Real.mul_assoc K,
                      Real.mul_assoc K, ← Real.mul_assoc L K, Real.mul_comm L K, Real.mul_assoc K]
                  congr 1
                  rw [Real.mul_assoc (2 : Real), Real.mul_assoc (2 : Real),
                      ← Real.mul_assoc L (2 : Real), Real.mul_comm L (2 : Real), Real.mul_assoc (2 : Real)]
                  congr 1
                  rw [Real.mul_assoc A0 S_C S_I, ← Real.mul_assoc L A0, Real.mul_comm L A0,
                      Real.mul_assoc A0, ← Real.mul_assoc L S_C, Real.mul_comm L S_C,
                      Real.mul_assoc S_C, ← Real.mul_assoc A0]
            _ = _ := rfl
        have hs3 : (lamP - Real.ofNat k) * (Real.ofNat k * (lamP - Real.ofNat k) * (S_I * S_I)) =
                   Real.ofNat k * (((lamP - Real.ofNat k) * S_I) * ((lamP - Real.ofNat k) * S_I)) := by
          let L := lamP - Real.ofNat k
          let K := Real.ofNat k
          change L * (K * L * (S_I * S_I)) = K * ((L * S_I) * (L * S_I))
          rw [← Real.mul_assoc L (K * L), ← Real.mul_assoc L K L, Real.mul_comm L K,
              Real.mul_assoc K L L, Real.mul_assoc K (L * L)]
          congr 1
          rw [Real.mul_assoc, ← Real.mul_assoc L S_I, Real.mul_comm L S_I,
              Real.mul_assoc S_I L, ← Real.mul_assoc, Real.mul_comm S_I L]
        rw [hs1, hs2, hs3, ← Real.mul_sub, ← Real.left_distrib]
        congr 1
        let A := Real.ofNat α * S_C
        let B := (lamP - Real.ofNat k) * S_I
        have hsq_ab : A * A - (2 : Real) * (A * B) + B * B = (A - B) * (A - B) := by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.left_distrib, Real.right_distrib, Real.right_distrib,
              Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_mul, Real.neg_neg, Real.mul_comm B A,
              Real.two_mul_eq_add, Real.neg_add, Real.add_assoc (A * A), Real.add_assoc (A * A),
              Real.add_assoc (-(A * B))]
        exact hsq_ab
    have hnn_rhs : (0 : Real) ≤ C * (lamP * normSq x - quadForm H x) := by
      rw [hmain_id]
      have t1 : (0 : Real) ≤ Real.ofNat α * (lamP - Real.ofNat k) * (lamP - Real.ofNat (n - 2)) * V_C :=
        Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg hα_pos.1 hlamP_gt_k.1) hlamP_ge_n2) hVC
      have t2 : (0 : Real) ≤ Real.ofNat k * ((lamP - Real.ofNat k) * (lamP - Real.ofNat k)) * V_I :=
        Real.mul_nonneg (Real.mul_nonneg hk_pos.1 (Real.sq_nonneg _)) hVI
      have t3 : (0 : Real) ≤ Real.ofNat k * ((Real.ofNat α * S_C - (lamP - Real.ofNat k) * S_I) *
                                              (Real.ofNat α * S_C - (lamP - Real.ofNat k) * S_I)) :=
        Real.mul_nonneg hk_pos.1 (Real.sq_nonneg _)
      have h12 := Real.add_le_add t1 t2; rw [Real.add_zero] at h12
      have h123 := Real.add_le_add h12 t3; rw [Real.add_zero] at h123; exact h123
    have hmul0 : C * 0 ≤ C * (lamP * normSq x - quadForm H x) := by rw [Real.mul_zero]; exact hnn_rhs
    exact Real.sub_nonneg.mp (Real.le_of_mul_le_mul_left hmul0 hC_pos)
  -- Quadratic form lower bound: lamM * normSq x ≤ quadForm H x
  have hlower : ∀ x : Fin n → Real, lamM * normSq x ≤ quadForm H x := by
    intro x
    let S_C := finSum n (fun i => if !I i then x i else 0)
    let N_C := finSum n (fun i => if !I i then x i * x i else 0)
    let S_I := finSum n (fun i => if I i then x i else 0)
    let N_I := finSum n (fun i => if I i then x i * x i else 0)
    have hnorm : normSq x = N_C + N_I := by
      unfold normSq innerProd
      rw [finSum_split_bool I, Real.add_comm]
    have hqf : quadForm H x =
        Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I + S_C * S_C + (2 : Real) * S_C * S_I :=
      quadForm_completeSplit hn I hcard x
    let V_C := Real.ofNat k * N_C - S_C * S_C
    let V_I := Real.ofNat α * N_I - S_I * S_I
    have hVC : (0 : Real) ≤ V_C := by
      have := subset_cauchy_schwarz (fun i => !I i) x; rw [hk_card] at this; exact this
    have hVI : (0 : Real) ≤ V_I := by
      have := subset_cauchy_schwarz I x; rw [hcard] at this; exact this
    let C := Real.ofNat k * Real.ofNat α * (Real.ofNat k - lamM)
    have hC_pos : (0 : Real) < C := Real.mul_pos (Real.mul_pos hk_pos hα_pos) hk_gt_lamM
    have hmain_id : C * (quadForm H x - lamM * normSq x) =
        Real.ofNat α * (Real.ofNat k - lamM) * (Real.ofNat (n - 2) - lamM) * V_C +
        Real.ofNat k * ((Real.ofNat k - lamM) * (Real.ofNat k - lamM)) * V_I +
        Real.ofNat k * ((Real.ofNat α * S_C + (Real.ofNat k - lamM) * S_I) *
                        (Real.ofNat α * S_C + (Real.ofNat k - lamM) * S_I)) := by
      have hstep1 : Real.ofNat k * Real.ofNat α * (quadForm H x - lamM * normSq x) =
          Real.ofNat α * (Real.ofNat (n - 2) - lamM) * V_C +
          Real.ofNat k * (Real.ofNat k - lamM) * V_I +
          (Real.ofNat α * (Real.ofNat (n + k - 2) - lamM) * (S_C * S_C) +
           (2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I +
           Real.ofNat k * (Real.ofNat k - lamM) * (S_I * S_I)) := by
        rw [hnorm, hqf]
        have hnk : Real.ofNat (n + k - 2) = Real.ofNat (n - 2) + Real.ofNat k := by
          rw [← Real.ofNat_add]; congr 1; omega
        have hkNC : Real.ofNat k * N_C = V_C + S_C * S_C := by
          dsimp [V_C]; rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
        have hαNI : Real.ofNat α * N_I = V_I + S_I * S_I := by
          dsimp [V_I]; rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
        have hlhs_re : (Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I + S_C * S_C + (2 : Real) * S_C * S_I) -
                       lamM * (N_C + N_I) =
            (Real.ofNat (n - 2) - lamM) * N_C + (Real.ofNat k - lamM) * N_I + S_C * S_C + (2 : Real) * S_C * S_I := by
          rw [Real.left_distrib, Real.sub_mul, Real.sub_mul]
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add]
          calc ((Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I) + S_C * S_C + (2 : Real) * S_C * S_I) +
               (-(lamM * N_C) + -(lamM * N_I))
              = ((Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I) + (-(lamM * N_C) + -(lamM * N_I))) +
                S_C * S_C + (2 : Real) * S_C * S_I := by
                  let U := Real.ofNat (n - 2) * N_C + Real.ofNat k * N_I
                  let V := -(lamM * N_C) + -(lamM * N_I)
                  change ((U + S_C * S_C) + (2 : Real) * S_C * S_I) + V = ((U + V) + S_C * S_C) + (2 : Real) * S_C * S_I
                  rw [Real.add_assoc (U + S_C * S_C), Real.add_comm ((2 : Real) * S_C * S_I) V,
                      ← Real.add_assoc (U + S_C * S_C), Real.add_assoc U (S_C * S_C) V,
                      Real.add_comm (S_C * S_C) V, ← Real.add_assoc U V (S_C * S_C)]
            _ = (Real.ofNat (n - 2) * N_C + -(lamM * N_C) + (Real.ofNat k * N_I + -(lamM * N_I))) +
                S_C * S_C + (2 : Real) * S_C * S_I := by
                  rw [Real.add_four (Real.ofNat (n - 2) * N_C) (Real.ofNat k * N_I)]
        rw [hlhs_re, Real.left_distrib, Real.left_distrib, Real.left_distrib]
        have h1 : Real.ofNat k * Real.ofNat α * ((Real.ofNat (n - 2) - lamM) * N_C) =
                  Real.ofNat α * (Real.ofNat (n - 2) - lamM) * (V_C + S_C * S_C) := by
          rw [← hkNC]
          calc Real.ofNat k * Real.ofNat α * ((Real.ofNat (n - 2) - lamM) * N_C)
              = Real.ofNat α * ((Real.ofNat (n - 2) - lamM) * (Real.ofNat k * N_C)) := by
                  rw [Real.mul_comm (Real.ofNat k) (Real.ofNat α), Real.mul_assoc,
                      Real.mul_comm (Real.ofNat k) ((Real.ofNat (n - 2) - lamM) * N_C),
                      Real.mul_assoc, Real.mul_comm N_C (Real.ofNat k)]
            _ = Real.ofNat α * (Real.ofNat (n - 2) - lamM) * (Real.ofNat k * N_C) := (Real.mul_assoc _ _ _).symm
        have h2 : Real.ofNat k * Real.ofNat α * ((Real.ofNat k - lamM) * N_I) =
                  Real.ofNat k * (Real.ofNat k - lamM) * (V_I + S_I * S_I) := by
          rw [← hαNI]
          calc Real.ofNat k * Real.ofNat α * ((Real.ofNat k - lamM) * N_I)
              = Real.ofNat k * ((Real.ofNat k - lamM) * (Real.ofNat α * N_I)) := by
                  rw [Real.mul_assoc, Real.mul_comm (Real.ofNat α) ((Real.ofNat k - lamM) * N_I),
                      Real.mul_assoc, Real.mul_comm N_I (Real.ofNat α)]
            _ = Real.ofNat k * (Real.ofNat k - lamM) * (Real.ofNat α * N_I) := (Real.mul_assoc _ _ _).symm
        have h3 : Real.ofNat α * (Real.ofNat (n - 2) - lamM) * (S_C * S_C) +
                  Real.ofNat k * Real.ofNat α * (S_C * S_C) =
                  Real.ofNat α * (Real.ofNat (n + k - 2) - lamM) * (S_C * S_C) := by
          rw [hnk, Real.mul_comm (Real.ofNat k) (Real.ofNat α), ← Real.right_distrib, ← Real.left_distrib]
          congr 2
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-lamM), ← Real.add_assoc]
        have h4 : Real.ofNat k * Real.ofNat α * ((2 : Real) * S_C * S_I) =
                  (2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I := by
          rw [← Real.mul_assoc, ← Real.mul_assoc]
          congr 1; congr 1
          rw [Real.mul_comm (Real.ofNat k * Real.ofNat α) (2 : Real), ← Real.mul_assoc]
        rw [h1, h2, h4, Real.left_distrib, Real.left_distrib]
        let P1 := Real.ofNat α * (Real.ofNat (n - 2) - lamM) * V_C
        let P2 := Real.ofNat α * (Real.ofNat (n - 2) - lamM) * (S_C * S_C)
        let Q1 := Real.ofNat k * (Real.ofNat k - lamM) * V_I
        let Q2 := Real.ofNat k * (Real.ofNat k - lamM) * (S_I * S_I)
        let R1 := Real.ofNat k * Real.ofNat α * (S_C * S_C)
        let R2 := (2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I
        calc ((P1 + P2) + (Q1 + Q2)) + R1 + R2
            = (P1 + Q1) + ((P2 + R1) + R2 + Q2) := by
                rw [Real.add_four P1 P2 Q1 Q2, Real.add_assoc (P1 + Q1), Real.add_assoc (P1 + Q1)]
                congr 1
                rw [Real.add_assoc P2 Q2 R1, Real.add_comm Q2 R1, ← Real.add_assoc P2 R1 Q2,
                    Real.add_assoc (P2 + R1) Q2 R2, Real.add_comm Q2 R2, ← Real.add_assoc]
          _ = P1 + Q1 + (Real.ofNat α * (Real.ofNat (n + k - 2) - lamM) * (S_C * S_C) + R2 + Q2) := by
                rw [h3]
      dsimp [C]
      rw [Real.mul_comm (Real.ofNat k * Real.ofNat α) (Real.ofNat k - lamM), Real.mul_assoc,
          hstep1, Real.left_distrib, Real.left_distrib]
      congr 1
      · congr 1
        · rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (Real.ofNat k - lamM) (Real.ofNat α)]
        · rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_comm (Real.ofNat k - lamM) (Real.ofNat k),
              Real.mul_assoc (Real.ofNat k)]
      · rw [Real.left_distrib, Real.left_distrib]
        have hs1 : (Real.ofNat k - lamM) * (Real.ofNat α * (Real.ofNat (n + k - 2) - lamM) * (S_C * S_C)) =
                   Real.ofNat k * ((Real.ofNat α * S_C) * (Real.ofNat α * S_C)) := by
          calc (Real.ofNat k - lamM) * (Real.ofNat α * (Real.ofNat (n + k - 2) - lamM) * (S_C * S_C))
              = Real.ofNat α * ((Real.ofNat (n + k - 2) - lamM) * (Real.ofNat k - lamM)) * (S_C * S_C) := by
                  rw [← Real.mul_assoc, Real.mul_comm (Real.ofNat k - lamM), Real.mul_assoc (Real.ofNat α)]
            _ = Real.ofNat α * (Real.ofNat k * Real.ofNat α) * (S_C * S_C) := by rw [hcharM]
            _ = Real.ofNat k * ((Real.ofNat α * S_C) * (Real.ofNat α * S_C)) := by
                  rw [Real.mul_comm (Real.ofNat k) (Real.ofNat α), ← Real.mul_assoc (Real.ofNat α) (Real.ofNat α),
                      Real.mul_comm (Real.ofNat α * Real.ofNat α) (Real.ofNat k), Real.mul_assoc (Real.ofNat k)]
                  congr 1
                  rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofNat α) S_C, Real.mul_comm (Real.ofNat α) S_C,
                      Real.mul_assoc S_C (Real.ofNat α), ← Real.mul_assoc, Real.mul_comm S_C (Real.ofNat α)]
        have hs2 : (Real.ofNat k - lamM) * ((2 : Real) * Real.ofNat k * Real.ofNat α * S_C * S_I) =
                   Real.ofNat k * ((2 : Real) * ((Real.ofNat α * S_C) * ((Real.ofNat k - lamM) * S_I))) := by
          let L := Real.ofNat k - lamM
          let K := Real.ofNat k
          let A0 := Real.ofNat α
          change L * ((2 : Real) * K * A0 * S_C * S_I) = K * ((2 : Real) * ((A0 * S_C) * (L * S_I)))
          rw [Real.mul_comm (2 : Real) K, Real.mul_assoc K (2 : Real), Real.mul_assoc K,
              Real.mul_assoc K, ← Real.mul_assoc L K, Real.mul_comm L K, Real.mul_assoc K]
          congr 1
          rw [Real.mul_assoc (2 : Real), Real.mul_assoc (2 : Real),
              ← Real.mul_assoc L (2 : Real), Real.mul_comm L (2 : Real), Real.mul_assoc (2 : Real)]
          congr 1
          rw [Real.mul_assoc A0 S_C S_I, ← Real.mul_assoc L A0, Real.mul_comm L A0,
              Real.mul_assoc A0, ← Real.mul_assoc L S_C, Real.mul_comm L S_C,
              Real.mul_assoc S_C, ← Real.mul_assoc A0]
        have hs3 : (Real.ofNat k - lamM) * (Real.ofNat k * (Real.ofNat k - lamM) * (S_I * S_I)) =
                   Real.ofNat k * (((Real.ofNat k - lamM) * S_I) * ((Real.ofNat k - lamM) * S_I)) := by
          let L := Real.ofNat k - lamM
          let K := Real.ofNat k
          change L * (K * L * (S_I * S_I)) = K * ((L * S_I) * (L * S_I))
          rw [← Real.mul_assoc L (K * L), ← Real.mul_assoc L K L, Real.mul_comm L K,
              Real.mul_assoc K L L, Real.mul_assoc K (L * L)]
          congr 1
          rw [Real.mul_assoc, ← Real.mul_assoc L S_I, Real.mul_comm L S_I,
              Real.mul_assoc S_I L, ← Real.mul_assoc, Real.mul_comm S_I L]
        rw [hs1, hs2, hs3, ← Real.left_distrib, ← Real.left_distrib]
        congr 1
        let A := Real.ofNat α * S_C
        let B := (Real.ofNat k - lamM) * S_I
        have hsq_ab : A * A + (2 : Real) * (A * B) + B * B = (A + B) * (A + B) := by
          rw [Real.left_distrib, Real.right_distrib, Real.right_distrib, Real.mul_comm B A,
              Real.two_mul_eq_add, Real.add_assoc (A * A), Real.add_assoc (A * A), Real.add_assoc (A * B)]
        exact hsq_ab
    have hnn_rhs : (0 : Real) ≤ C * (quadForm H x - lamM * normSq x) := by
      rw [hmain_id]
      have t1 : (0 : Real) ≤ Real.ofNat α * (Real.ofNat k - lamM) * (Real.ofNat (n - 2) - lamM) * V_C :=
        Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg hα_pos.1 hk_gt_lamM.1) hn2_ge_lamM) hVC
      have t2 : (0 : Real) ≤ Real.ofNat k * ((Real.ofNat k - lamM) * (Real.ofNat k - lamM)) * V_I :=
        Real.mul_nonneg (Real.mul_nonneg hk_pos.1 (Real.sq_nonneg _)) hVI
      have t3 : (0 : Real) ≤ Real.ofNat k * ((Real.ofNat α * S_C + (Real.ofNat k - lamM) * S_I) *
                                              (Real.ofNat α * S_C + (Real.ofNat k - lamM) * S_I)) :=
        Real.mul_nonneg hk_pos.1 (Real.sq_nonneg _)
      have h12 := Real.add_le_add t1 t2; rw [Real.add_zero] at h12
      have h123 := Real.add_le_add h12 t3; rw [Real.add_zero] at h123; exact h123
    have hmul0 : C * 0 ≤ C * (quadForm H x - lamM * normSq x) := by rw [Real.mul_zero]; exact hnn_rhs
    exact Real.sub_nonneg.mp (Real.le_of_mul_le_mul_left hmul0 hC_pos)
  have hcharM' : (lamM - Real.ofNat (n + k - 2)) * (lamM - Real.ofNat k) = Real.ofNat k * Real.ofNat α := by
    have e1 : lamM - Real.ofNat (n + k - 2) = -(Real.ofNat (n + k - 2) - lamM) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
    have e2 : lamM - Real.ofNat k = -(Real.ofNat k - lamM) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
    rw [e1, e2, Real.neg_mul, Real.mul_neg, Real.neg_neg]; exact hcharM
  exact ⟨lamP, lamM, hsum_target, ⟨heig_gen lamP hcharP, hupper⟩, ⟨heig_gen lamM hcharM', hlower⟩⟩

/-! ## Part 6: Resolution of Cvetković–Rowlinson–Simić Conjecture 26 (2007) -/

/-- **Main Theorem 1 (Conjecture 26 Inequality).**
For every connected simple graph `G` of order `n ≥ 4` with independence number `α`,
the largest and smallest signless Laplacian eigenvalues `q₁, qₙ` satisfy
`q₁ + qₙ + 2 * α ≤ 3 * n - 2`. -/
theorem conjecture26_ineq
    {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hconn : SimpleGraph.Connected G)
    {α : Nat} (hα : SimpleGraph.IsIndependenceNumber G α)
    {q₁ qₙ : Real}
    (hq₁ : IsLargestQEigenvalue G q₁)
    (hqₙ : IsSmallestQEigenvalue G qₙ) :
    q₁ + qₙ + Real.ofNat (2 * α) ≤ Real.ofNat (3 * n - 2) := by
  have hα1 : 1 ≤ α := SimpleGraph.alpha_pos (by omega) G hα
  have hαn : α < n := SimpleGraph.alpha_lt_n (by omega) G hconn hα
  rcases hα.1 with ⟨I, hI_ind, hI_card⟩
  have hsub : SimpleGraph.Subgraph G (SimpleGraph.completeSplit n I) :=
    SimpleGraph.subgraph_completeSplit G I hI_ind
  rcases completeSplit_spectrum_bounds (by omega) hα1 hαn I hI_card with
    ⟨lamP, lamM, hsum, hlamP, hlamM⟩
  -- Step 1: q₁ ≤ lamP
  have hq1_le : q₁ ≤ lamP := by
    rcases hq₁.1 with ⟨v₁, hv₁_ne, hv₁_eig⟩
    have hqf1 : quadForm G v₁ = q₁ * normSq v₁ := quadForm_of_eigenvector G hv₁_eig
    have hmono : quadForm G v₁ ≤ quadForm (SimpleGraph.completeSplit n I) v₁ := quadForm_mono hsub v₁
    have htop : quadForm (SimpleGraph.completeSplit n I) v₁ ≤ lamP * normSq v₁ := hlamP.2 v₁
    rw [hqf1] at hmono
    exact Real.le_of_mul_le_mul_right (Real.le_trans hmono htop) (normSq_pos_of_ne_zero hv₁_ne)
  -- Step 2: qₙ ≤ lamM
  have hqn_le : qₙ ≤ lamM := by
    rcases hlamM.1 with ⟨wM, hwM_ne, hwM_eig⟩
    have hbot : qₙ * normSq wM ≤ quadForm G wM := hqₙ.2 wM
    have hmono : quadForm G wM ≤ quadForm (SimpleGraph.completeSplit n I) wM := quadForm_mono hsub wM
    have hqfM : quadForm (SimpleGraph.completeSplit n I) wM = lamM * normSq wM :=
      quadForm_of_eigenvector (SimpleGraph.completeSplit n I) hwM_eig
    rw [hqfM] at hmono
    exact Real.le_of_mul_le_mul_right (Real.le_trans hbot hmono) (normSq_pos_of_ne_zero hwM_ne)
  -- Step 3: Add the two bounds
  have hadd := Real.add_le_add_right (Real.add_le_add hq1_le hqn_le) (Real.ofNat (2 * α))
  rw [hsum] at hadd; exact hadd

/-- **Main Theorem 2 (Conjecture 26 Equality Characterization).**
Under the hypotheses of Conjecture 26, equality `q₁ + qₙ + 2 * α = 3 * n - 2` holds
if and only if `G` is a complete split graph `CS(n, n - α)`. -/
theorem conjecture26_equality_iff
    {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hconn : SimpleGraph.Connected G)
    {α : Nat} (hα : SimpleGraph.IsIndependenceNumber G α)
    {q₁ qₙ : Real}
    (hq₁ : IsLargestQEigenvalue G q₁)
    (hqₙ : IsSmallestQEigenvalue G qₙ) :
    q₁ + qₙ + Real.ofNat (2 * α) = Real.ofNat (3 * n - 2) ↔ SimpleGraph.IsCompleteSplit G α := by
  have hα1 : 1 ≤ α := SimpleGraph.alpha_pos (by omega) G hα
  have hαn : α < n := SimpleGraph.alpha_lt_n (by omega) G hconn hα
  constructor
  · -- (→) Equality forces G = completeSplit n I
    intro heq
    rcases hα.1 with ⟨I, hI_ind, hI_card⟩
    let H := SimpleGraph.completeSplit n I
    have hsub : SimpleGraph.Subgraph G H := SimpleGraph.subgraph_completeSplit G I hI_ind
    rcases completeSplit_spectrum_bounds (by omega) hα1 hαn I hI_card with
      ⟨lamP, lamM, hsum, hlamP, hlamM⟩
    have hq1_le : q₁ ≤ lamP := by
      rcases hq₁.1 with ⟨v₁, hv₁_ne, hv₁_eig⟩
      have h1 := quadForm_of_eigenvector G hv₁_eig
      have h2 := Real.le_trans (quadForm_mono hsub v₁) (hlamP.2 v₁)
      rw [h1] at h2
      exact Real.le_of_mul_le_mul_right h2 (normSq_pos_of_ne_zero hv₁_ne)
    have hqn_le : qₙ ≤ lamM := by
      rcases hlamM.1 with ⟨wM, hwM_ne, hwM_eig⟩
      have h1 := Real.le_trans (hqₙ.2 wM) (quadForm_mono hsub wM)
      rw [quadForm_of_eigenvector H hwM_eig] at h1
      exact Real.le_of_mul_le_mul_right h1 (normSq_pos_of_ne_zero hwM_ne)
    -- Since q₁ ≤ lamP, qₙ ≤ lamM, and q₁ + qₙ + 2α = lamP + lamM + 2α, we must have q₁ = lamP
    have hq1_eq : q₁ = lamP := by
      apply Real.le_antisymm hq1_le
      have hsum_eq : q₁ + qₙ = lamP + lamM := by
        have h := congrArg (fun z => z + -Real.ofNat (2 * α)) (heq.trans hsum.symm)
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero,
            Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h
        exact h
      have h1 := Real.add_le_add_left hqn_le lamP
      rw [← hsum_eq] at h1
      have h2 := Real.add_le_add_right h1 (-qₙ)
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero,
          Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
      exact h2
    -- Take unit eigenvector v₁ of G for q₁, pass to nonnegative u = |v₁|
    rcases hq₁.1 with ⟨v₁, hv₁_ne, hv₁_eig⟩
    let u : Fin n → Real := fun i => Real.abs (v₁ i)
    have hu_norm : normSq u = normSq v₁ := by
      unfold normSq innerProd
      exact finSum_congr (fun i => Real.abs_sq (v₁ i))
    have hu_ne : normSq u ≠ 0 := by rw [hu_norm]; exact hv₁_ne
    have hu_qf : quadForm G u = q₁ * normSq u := by
      apply Real.le_antisymm (hq₁.2 u)
      calc q₁ * normSq u = q₁ * normSq v₁ := by rw [hu_norm]
        _ = quadForm G v₁ := (quadForm_of_eigenvector G hv₁_eig).symm
        _ ≤ quadForm G u := quadForm_le_abs G v₁
    have hu_eig : ∀ i, qMul G u i = q₁ * u i := psd_kernel G hq₁.2 hu_qf
    have hu_pos : ∀ i, (0 : Real) < u i :=
      connected_eigenvector_pos hconn (fun i => Real.abs_nonneg (v₁ i)) hu_ne hu_eig
    -- Now G.adj u v must equal H.adj u v for all u, v
    refine ⟨I, hI_card, fun a b => ?_⟩
    cases hg : G.adj a b
    · cases hh : H.adj a b
      · rfl
      · exfalso
        have hstrict : quadForm G u < quadForm H u := quadForm_strict_mono_pos hsub hh hg hu_pos
        have hle_top : quadForm H u ≤ q₁ * normSq u := by rw [hq1_eq]; exact hlamP.2 u
        rw [← hu_qf] at hle_top
        exact Real.not_lt_of_le hle_top hstrict
    · rw [hsub a b hg]
  · -- (←) If G is completeSplit n I with |I| = α, then q₁ = lamP and qₙ = lamM
    rintro ⟨I, hI_card, hadj⟩
    let H := SimpleGraph.completeSplit n I
    have hqf_eq : ∀ x : Fin n → Real, quadForm G x = quadForm H x := by
      intro x
      apply Real.cancel_two
      rw [two_mul_quadForm, two_mul_quadForm]
      exact finSum_congr (fun i => finSum_congr (fun j => by rw [hadj i j]))
    rcases completeSplit_spectrum_bounds (by omega) hα1 hαn I hI_card with
      ⟨lamP, lamM, hsum, hlamP, hlamM⟩
    have hq1_eq : q₁ = lamP := by
      apply Real.le_antisymm
      · rcases hq₁.1 with ⟨v₁, hv₁_ne, hv₁_eig⟩
        have h1 : q₁ * normSq v₁ ≤ lamP * normSq v₁ := by
          rw [← quadForm_of_eigenvector G hv₁_eig, hqf_eq]; exact hlamP.2 v₁
        exact Real.le_of_mul_le_mul_right h1 (normSq_pos_of_ne_zero hv₁_ne)
      · rcases hlamP.1 with ⟨wP, hwP_ne, hwP_eig⟩
        have h1 : lamP * normSq wP ≤ q₁ * normSq wP := by
          rw [← quadForm_of_eigenvector H hwP_eig, ← hqf_eq]; exact hq₁.2 wP
        exact Real.le_of_mul_le_mul_right h1 (normSq_pos_of_ne_zero hwP_ne)
    have hqn_eq : qₙ = lamM := by
      apply Real.le_antisymm
      · rcases hlamM.1 with ⟨wM, hwM_ne, hwM_eig⟩
        have h1 : qₙ * normSq wM ≤ lamM * normSq wM := by
          rw [← quadForm_of_eigenvector H hwM_eig, ← hqf_eq]; exact hqₙ.2 wM
        exact Real.le_of_mul_le_mul_right h1 (normSq_pos_of_ne_zero hwM_ne)
      · rcases hqₙ.1 with ⟨vₙ, hvₙ_ne, hvₙ_eig⟩
        have h1 : lamM * normSq vₙ ≤ qₙ * normSq vₙ := by
          rw [← quadForm_of_eigenvector G hvₙ_eig, hqf_eq]; exact hlamM.2 vₙ
        exact Real.le_of_mul_le_mul_right h1 (normSq_pos_of_ne_zero hvₙ_ne)
    rw [hq1_eq, hqn_eq]; exact hsum

/-- **Main Theorem 3 (Existence of Extremal Eigenvalues for Complete Split Graphs).**
Every complete split graph `CS(n, n - α)` with `4 ≤ n` and `1 ≤ α < n` possesses explicit
largest and smallest signless Laplacian eigenvalues `q₁, qₙ` satisfying equality
`q₁ + qₙ + 2 * α = 3 * n - 2`. -/
theorem completeSplit_has_extreme_eigenvalues
    {n α : Nat} (hn : 4 ≤ n) (hα1 : 1 ≤ α) (hαn : α < n)
    (I : Fin n → Bool) (hcard : finCard n I = α) :
    ∃ (q₁ qₙ : Real),
      IsLargestQEigenvalue (SimpleGraph.completeSplit n I) q₁ ∧
      IsSmallestQEigenvalue (SimpleGraph.completeSplit n I) qₙ ∧
      q₁ + qₙ + Real.ofNat (2 * α) = Real.ofNat (3 * n - 2) := by
  rcases completeSplit_spectrum_bounds (by omega) hα1 hαn I hcard with
    ⟨lamP, lamM, hsum, hP, hM⟩
  exact ⟨lamP, lamM, hP, hM, hsum⟩

end Conjecture26

#print axioms Conjecture26.conjecture26_ineq
#print axioms Conjecture26.conjecture26_equality_iff
#print axioms Conjecture26.completeSplit_has_extreme_eigenvalues



/-
  Pure Lean 4.36.0 Core Formalization for ARXC-30147
  ("Combinatorial properties of continuous graphs: A survey of challenges,
    solutions and open problems", arXiv:2501.14554v2, Section 3.3 "Approximability and bounds").

  Author: sntntHb (anonymous contributor)
  Requirements:
  - ZERO external imports (pure Lean 4 core only)
  - ZERO sorry / admit / axiom / native_decide / unsafe
  - Audited strictly under standard Lean axioms (propext, Classical.choice, Quot.sound)
-/

namespace ContinuousChromaticBounds

/-! ## Section 1: Exact Rational Arithmetic (`RatQ`) -/

structure RatQ where
  num : Int
  den : Nat
  hden : 0 < den
  deriving DecidableEq

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩
def mkQ (num : Int) (den : Nat) (h : 0 < den := by omega) : RatQ := ⟨num, den, h⟩

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def half : RatQ := mkQ 1 2
def quarter : RatQ := mkQ 1 4
def threeQuarters : RatQ := mkQ 3 4

def lt (a b : RatQ) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def le (a b : RatQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance : LT RatQ := ⟨RatQ.lt⟩
instance : LE RatQ := ⟨RatQ.le⟩

instance (a b : RatQ) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

instance (a b : RatQ) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.hden⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mid (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), 2 * (a.den * b.den),
    Nat.mul_pos (by omega) (Nat.mul_pos a.hden b.hden)⟩

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) := by
  have := a.hden; omega

theorem lt_irrefl (a : RatQ) : ¬ (a < a) := by
  intro h; exact Int.lt_irrefl _ h

theorem le_refl (a : RatQ) : a ≤ a := Int.le_refl _

theorem le_of_lt {a b : RatQ} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem le_total (a b : RatQ) : a ≤ b ∨ b ≤ a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨ b.num * (a.den : Int) ≤ a.num * (b.den : Int)
  omega

theorem le_or_lt (a b : RatQ) : a ≤ b ∨ b < a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∨ b.num * (a.den : Int) < a.num * (b.den : Int)
  omega

theorem lt_of_lt_of_le {a b c : RatQ} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e1 : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  rw [e1, e2] at m1; rw [e3] at m2
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le m1 m2) (Int.le_of_lt hb)

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have e1 : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  rw [e1, e2] at m1; rw [e3] at m2
  exact Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt m1 m2) (Int.le_of_lt hb)

theorem lt_trans {a b c : RatQ} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_trans {a b c : RatQ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e1 : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  rw [e1, e2] at m1; rw [e3] at m2
  exact Int.le_of_mul_le_mul_right (Int.le_trans m1 m2) hb

theorem not_le_of_lt {a b : RatQ} (h : a < b) : ¬ (b ≤ a) := by
  intro h2; exact lt_irrefl a (lt_of_lt_of_le h h2)

theorem not_lt_of_le {a b : RatQ} (h : a ≤ b) : ¬ (b < a) := by
  intro h2; exact lt_irrefl b (lt_of_lt_of_le h2 h)

theorem lt_mid_left {a b : RatQ} (h : a < b) : a < mid a b := by
  change a.num * ((2 * (a.den * b.den) : Nat) : Int) <
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.den : Int)
  have ha := den_int_pos a
  have h2 : a.num * (b.den : Int) * (a.den : Int) < b.num * (a.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h ha
  have eL : a.num * ((2 * (a.den * b.den) : Nat) : Int) =
      2 * (a.num * (b.den : Int) * (a.den : Int)) := by push_cast; ac_rfl
  have eR : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (a.den : Int) =
      a.num * (b.den : Int) * (a.den : Int) + b.num * (a.den : Int) * (a.den : Int) := Int.add_mul _ _ _
  rw [eL, eR]; omega

theorem mid_lt_right {a b : RatQ} (h : a < b) : mid a b < b := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * (b.den : Int) <
    b.num * ((2 * (a.den * b.den) : Nat) : Int)
  have hb := den_int_pos b
  have h2 : a.num * (b.den : Int) * (b.den : Int) < b.num * (a.den : Int) * (b.den : Int) :=
    Int.mul_lt_mul_of_pos_right h hb
  have eR : b.num * ((2 * (a.den * b.den) : Nat) : Int) =
      2 * (b.num * (a.den : Int) * (b.den : Int)) := by push_cast; ac_rfl
  have eL : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (b.den : Int) =
      a.num * (b.den : Int) * (b.den : Int) + b.num * (a.den : Int) * (b.den : Int) := Int.add_mul _ _ _
  rw [eL, eR]; omega

theorem add_comm_le (a b : RatQ) : add a b ≤ add b a := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) ≤
    (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  push_cast
  have : (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den : Int) * (a.den : Int)) =
      (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [this]; exact Int.le_refl _

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : add a c ≤ add b d := by
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
    (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c; have hd := den_int_pos d
  have m1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hc hd))
  have m2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos ha hb))
  push_cast; simp only [Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; exact Int.add_le_add m1 m2

theorem add_lt_add_of_le_of_lt {a b c d : RatQ} (h1 : a ≤ b) (h2 : c < d) : add a c < add b d := by
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) <
    (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha := den_int_pos a; have hb := den_int_pos b; have hc := den_int_pos c; have hd := den_int_pos d
  have m1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hc hd))
  have m2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) <
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos ha hb)
  push_cast; simp only [Int.add_mul]
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e3 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem add_gt_one_symm {a b : RatQ} (h : one < add a b) : one < add b a :=
  lt_of_lt_of_le h (add_comm_le a b)

theorem add_gt_one_sub_left {a b : RatQ} (h : one < add (sub one a) b) : a < b := by
  change (1 : Int) * ((1 * a.den * b.den : Nat) : Int) <
    ((1 * (a.den : Int) + (-a.num) * 1) * (b.den : Int) + b.num * ((1 * a.den : Nat) : Int)) * 1 at h
  change a.num * (b.den : Int) < b.num * (a.den : Int)
  push_cast at h
  simp only [Int.add_mul, Int.neg_mul, Int.one_mul, Int.mul_one] at h
  omega

theorem sub_one_gt_of_add_gt_one {a b : RatQ} (h : one < add a b) : sub one a < b := by
  change (1 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * (b.den : Int) + b.num * (a.den : Int)) * 1 at h
  change (1 * (a.den : Int) + (-a.num) * 1) * (b.den : Int) < b.num * ((1 * a.den : Nat) : Int)
  push_cast at h ⊢
  simp only [Int.add_mul, Int.neg_mul, Int.one_mul, Int.mul_one] at h ⊢
  omega

theorem one_sub_add_one_sub_gt_one {a b : RatQ} (h : one < add (sub one a) (sub one b)) :
    add a b < one := by
  change (1 : Int) * ((1 * a.den * (1 * b.den) : Nat) : Int) <
    ((1 * (a.den : Int) + (-a.num) * 1) * ((1 * b.den : Nat) : Int) +
     (1 * (b.den : Int) + (-b.num) * 1) * ((1 * a.den : Nat) : Int)) * 1 at h
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * 1 < 1 * ((a.den * b.den : Nat) : Int)
  push_cast at h ⊢
  simp only [Int.add_mul, Int.neg_mul, Int.one_mul, Int.mul_one] at h ⊢
  rw [Int.mul_comm (b.den : Int) (a.den : Int)] at h
  omega

theorem half_lt_add_of_pos_of_lt {t eps : RatQ} (heps : eps < t) :
    RatQ.half < RatQ.add t (RatQ.sub RatQ.half eps) := by
  change 1 * ((t.den * (2 * eps.den) : Nat) : Int) <
    (t.num * ((2 * eps.den : Nat) : Int) + (1 * (eps.den : Int) + (-eps.num) * 2) * (t.den : Int)) * 2
  have hlt : eps.num * (t.den : Int) < t.num * (eps.den : Int) := heps
  push_cast
  simp only [Int.add_mul, Int.neg_mul, Int.one_mul]
  have e1 : t.num * (2 * (eps.den : Int)) * 2 = 4 * (t.num * (eps.den : Int)) := by ac_rfl
  have e2 : (eps.den : Int) * (t.den : Int) * 2 = 2 * ((t.den : Int) * (eps.den : Int)) := by ac_rfl
  have e3 : eps.num * 2 * (t.den : Int) * 2 = 4 * (eps.num * (t.den : Int)) := by ac_rfl
  have e4 : (t.den : Int) * (2 * (eps.den : Int)) = 2 * ((t.den : Int) * (eps.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem half_lt_add_of_pos_of_half_lt {r y : RatQ} (hr : RatQ.zero < r) (hy : RatQ.half < y) :
    RatQ.half < RatQ.add r y := by
  have h1 : RatQ.add zero half < RatQ.add r y := add_lt_add_of_le_of_lt (le_of_lt hr) hy
  have heq : RatQ.half ≤ RatQ.add zero half := by decide
  exact lt_of_le_of_lt heq h1

theorem zero_le_sub_half_of_lt_quarter {eps : RatQ} (h : eps < RatQ.quarter) :
    RatQ.zero ≤ RatQ.sub RatQ.half eps := by
  change (0 : Int) * ((2 * eps.den : Nat) : Int) ≤ (1 * (eps.den : Int) + (-eps.num) * 2) * 1
  have h' : eps.num * 4 < 1 * (eps.den : Int) := h
  have he := den_int_pos eps
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.neg_mul] at h' ⊢; omega

theorem sub_half_le_one_of_pos {eps : RatQ} (h : RatQ.zero < eps) :
    RatQ.sub RatQ.half eps ≤ RatQ.one := by
  change (1 * (eps.den : Int) + (-eps.num) * 2) * 1 ≤ 1 * ((2 * eps.den : Nat) : Int)
  have h' : (0 : Int) * (eps.den : Int) < eps.num * 1 := h
  have he := den_int_pos eps
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.neg_mul] at h' ⊢; omega

theorem sub_half_lt_half_of_pos {eps : RatQ} (h : RatQ.zero < eps) :
    RatQ.sub RatQ.half eps < RatQ.half := by
  change (1 * (eps.den : Int) + (-eps.num) * 2) * 2 < 1 * ((2 * eps.den : Nat) : Int)
  have h' : (0 : Int) * (eps.den : Int) < eps.num * 1 := h
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.neg_mul] at h' ⊢; omega

theorem add_half_le_one_of_lt_quarter {eps : RatQ} (h : eps < RatQ.quarter) :
    RatQ.add RatQ.half eps ≤ RatQ.one := by
  change (1 * (eps.den : Int) + eps.num * 2) * 1 ≤ 1 * ((2 * eps.den : Nat) : Int)
  have h' : eps.num * 4 < 1 * (eps.den : Int) := h
  push_cast; simp only [Int.one_mul, Int.mul_one] at h' ⊢; omega

theorem zero_le_add_half_of_pos {eps : RatQ} (h : RatQ.zero < eps) :
    RatQ.zero ≤ RatQ.add RatQ.half eps := by
  change (0 : Int) * ((2 * eps.den : Nat) : Int) ≤ (1 * (eps.den : Int) + eps.num * 2) * 1
  have h' : (0 : Int) * (eps.den : Int) < eps.num * 1 := h
  have he := den_int_pos eps
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one] at h' ⊢; omega

theorem half_lt_add_half_of_pos {eps : RatQ} (h : RatQ.zero < eps) :
    RatQ.half < RatQ.add RatQ.half eps := by
  change 1 * ((2 * eps.den : Nat) : Int) < (1 * (eps.den : Int) + eps.num * 2) * 2
  have h' : (0 : Int) * (eps.den : Int) < eps.num * 1 := h
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one] at h' ⊢; omega

theorem half_lt_one_sub_sub_half {eps : RatQ} (h : RatQ.zero < eps) :
    RatQ.half < RatQ.sub RatQ.one (RatQ.sub RatQ.half eps) := by
  change 1 * ((1 * (2 * eps.den) : Nat) : Int) <
    (1 * ((2 * eps.den : Nat) : Int) + (-(1 * (eps.den : Int) + (-eps.num) * 2)) * 1) * 2
  have h' : (0 : Int) * (eps.den : Int) < eps.num * 1 := h
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.neg_mul] at h' ⊢; omega

theorem one_sub_add_half_add_gt_half {t eps : RatQ} (heps : eps < t) :
    RatQ.half < RatQ.add t (RatQ.sub RatQ.one (RatQ.add RatQ.half eps)) := by
  change 1 * ((t.den * (1 * (2 * eps.den)) : Nat) : Int) <
    (t.num * ((1 * (2 * eps.den) : Nat) : Int) +
     (1 * ((2 * eps.den : Nat) : Int) + (-(1 * (eps.den : Int) + eps.num * 2)) * 1) * (t.den : Int)) * 2
  have hlt : eps.num * (t.den : Int) < t.num * (eps.den : Int) := heps
  push_cast
  simp only [Int.add_mul, Int.neg_mul, Int.one_mul, Int.mul_one, Int.neg_add]
  have e1 : t.num * (2 * (eps.den : Int)) * 2 = 4 * (t.num * (eps.den : Int)) := by ac_rfl
  have e2 : 2 * (eps.den : Int) * (t.den : Int) * 2 = 4 * ((t.den : Int) * (eps.den : Int)) := by ac_rfl
  have e3 : (eps.den : Int) * (t.den : Int) * 2 = 2 * ((t.den : Int) * (eps.den : Int)) := by ac_rfl
  have e4 : eps.num * 2 * (t.den : Int) * 2 = 4 * (eps.num * (t.den : Int)) := by ac_rfl
  have e5 : (t.den : Int) * (2 * (eps.den : Int)) = 2 * ((t.den : Int) * (eps.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4, e5]; omega

theorem half_le_x_of_add_half_pos {s x : RatQ} (hs : RatQ.zero < s) (hx : RatQ.add s RatQ.half < x) :
    RatQ.half < x := by
  have h1 : RatQ.half < RatQ.add s RatQ.half := by
    change 1 * ((s.den * 2 : Nat) : Int) < (s.num * 2 + 1 * (s.den : Int)) * 2
    have hs' : (0 : Int) * (s.den : Int) < s.num * 1 := hs
    push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one] at hs' ⊢; omega
  exact lt_trans h1 hx

theorem half_lt_add_of_sub_one_gt {tw t x : RatQ}
    (htw : t ≤ tw) (hx : x < RatQ.add RatQ.half t) :
    RatQ.half < RatQ.add tw (RatQ.sub RatQ.one x) := by
  change 1 * ((tw.den * (1 * x.den) : Nat) : Int) <
    (tw.num * ((1 * x.den : Nat) : Int) + (1 * (x.den : Int) + (-x.num) * 1) * (tw.den : Int)) * 2
  have hx' : x.num * ((2 * t.den : Nat) : Int) < (1 * (t.den : Int) + t.num * 2) * (x.den : Int) := hx
  have htw' : t.num * (tw.den : Int) ≤ tw.num * (t.den : Int) := htw
  have hxden := den_int_pos x
  have htwden := den_int_pos tw
  have htden := den_int_pos t
  have m1 : x.num * (2 * (t.den : Int)) * (tw.den : Int) <
      ((t.den : Int) + t.num * 2) * (x.den : Int) * (tw.den : Int) := by
    push_cast at hx'; simp only [Int.one_mul] at hx'
    exact Int.mul_lt_mul_of_pos_right hx' htwden
  have m2 : t.num * (tw.den : Int) * (2 * (x.den : Int)) ≤
      tw.num * (t.den : Int) * (2 * (x.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right htw' (by omega)
  have s1 : x.num * (2 * (t.den : Int)) * (tw.den : Int) = 2 * (x.num * (tw.den : Int)) * (t.den : Int) := by ac_rfl
  have s2 : ((t.den : Int) + t.num * 2) * (x.den : Int) * (tw.den : Int) =
      (x.den : Int) * (tw.den : Int) * (t.den : Int) + t.num * (tw.den : Int) * (2 * (x.den : Int)) := by
    simp only [Int.add_mul]; congr 1 <;> ac_rfl
  have s3 : tw.num * (t.den : Int) * (2 * (x.den : Int)) = 2 * (tw.num * (x.den : Int)) * (t.den : Int) := by ac_rfl
  have combined : 2 * (x.num * (tw.den : Int)) * (t.den : Int) <
      2 * (tw.num * (x.den : Int)) * (t.den : Int) + (x.den : Int) * (tw.den : Int) * (t.den : Int) := by
    rw [s1, s2] at m1; rw [s3] at m2; omega
  have c1 : (2 * (x.num * (tw.den : Int))) * (t.den : Int) <
      (2 * (tw.num * (x.den : Int)) + (x.den : Int) * (tw.den : Int)) * (t.den : Int) := by
    rw [Int.add_mul]; exact combined
  have step : 2 * (x.num * (tw.den : Int)) <
      2 * (tw.num * (x.den : Int)) + (x.den : Int) * (tw.den : Int) :=
    Int.lt_of_mul_lt_mul_right c1 (Int.le_of_lt htden)
  push_cast
  simp only [Int.add_mul, Int.neg_mul, Int.one_mul, Int.mul_one]
  have f1 : tw.num * (x.den : Int) * 2 = 2 * (tw.num * (x.den : Int)) := by ac_rfl
  have f2 : (x.den : Int) * (tw.den : Int) * 2 = 2 * ((x.den : Int) * (tw.den : Int)) := by ac_rfl
  have f3 : x.num * (tw.den : Int) * 2 = 2 * (x.num * (tw.den : Int)) := by ac_rfl
  have f4 : (tw.den : Int) * (x.den : Int) = (x.den : Int) * (tw.den : Int) := by ac_rfl
  rw [f1, f2, f3, f4]; omega

theorem add_half_lt_add_half {s t : RatQ} (h : s < t) : add half s < add half t := by
  change (1 * (s.den : Int) + s.num * 2) * ((2 * t.den : Nat) : Int) <
    (1 * (t.den : Int) + t.num * 2) * ((2 * s.den : Nat) : Int)
  have h' : s.num * (t.den : Int) < t.num * (s.den : Int) := h
  push_cast; simp only [Int.add_mul, Int.one_mul]
  have e1 : (s.den : Int) * (2 * (t.den : Int)) = (t.den : Int) * (2 * (s.den : Int)) := by ac_rfl
  have e2 : s.num * 2 * (2 * (t.den : Int)) = 4 * (s.num * (t.den : Int)) := by ac_rfl
  have e3 : t.num * 2 * (2 * (s.den : Int)) = 4 * (t.num * (s.den : Int)) := by ac_rfl
  rw [e1, e2, e3]; omega

theorem add_comm_half_le (s : RatQ) : add s half ≤ add half s := add_comm_le s half

theorem add_half_le_one_of_le_half {t : RatQ} (h : t ≤ half) : add half t ≤ one := by
  change (1 * (t.den : Int) + t.num * 2) * 1 ≤ 1 * ((2 * t.den : Nat) : Int)
  have h' : t.num * 2 ≤ 1 * (t.den : Int) := h
  push_cast; simp only [Int.one_mul, Int.mul_one] at h' ⊢; omega

end RatQ

/-! ## Section 2: Simple Graphs, Proper Colourings, and Counting Helpers -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

def ProperColoring {n : Nat} (G : SimpleGraph n) (k : Nat) : Type :=
  { f : Fin n → Fin k // ∀ u v, G.adj u v = true → f u ≠ f v }

def ChromaticLe {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  Nonempty (ProperColoring G k)

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

def subsetCard {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

def degOn {n : Nat} (E : Fin n → Fin n → Bool) (S : Fin n → Bool) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => S u && E v u)

def edgeCountOn {n : Nat} (E : Fin n → Fin n → Bool) (S : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun u =>
    if S u then (List.finRange n).countP (fun v => S v && decide (u.val < v.val) && E u v) else 0)).sum

def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  edgeCountOn G.adj (fun _ => true)

/-! ### List Counting & Summation Lemmas -/

theorem countP_le_length {α : Type} (p : α → Bool) (l : List α) : l.countP p ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases hp : p x = true <;> simp [hp] <;> omega

theorem countP_pos_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = true) : 0 < l.countP p := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hp, ↓reduceIte]; omega
    · have ih' := ih hmem
      by_cases hy : p y = true
      · simp only [hy, ↓reduceIte]; omega
      · have hyf := Bool.eq_false_iff.mpr hy
        simp only [hyf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih'

theorem exists_mem_of_countP_pos {α : Type} {p : α → Bool} {l : List α}
    (h : 0 < l.countP p) : ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.countP_cons] at h
    by_cases hy : p y = true
    · exact ⟨y, List.mem_cons_self, hy⟩
    · have hyf : p y = false := Bool.eq_false_iff.mpr hy
      rw [hyf] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rcases ih h with ⟨x, hx, hpx⟩
      exact ⟨x, List.mem_cons_of_mem y hx, hpx⟩

theorem countP_mono {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) (l : List α) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    by_cases hp : p x = true
    · have hq := h x hp; simp [hp, hq]; exact ih
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      rw [hpf]; by_cases hq : q x = true <;> simp [hq] <;> omega

theorem countP_or_le {α : Type} (p q : α → Bool) (l : List α) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp [hp, hq] <;> omega

theorem countP_congr_mem {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem countP_erase_mem {n : Nat} (S : Fin n → Bool) (v : Fin n) (hv : S v = true) :
    subsetCard (fun x => if x == v then false else S x) + 1 = subsetCard S := by
  dsimp [subsetCard]
  suffices hgen : ∀ (l : List (Fin n)), l.Nodup → v ∈ l →
      l.countP (fun x => if x == v then false else S x) + 1 = l.countP S from
    hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
  intro l hnd hvl
  induction l with
  | nil => simp at hvl
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hynot, hynd⟩
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hvl with heq | hys
    · have hc : ys.countP (fun x => if x == v then false else S x) = ys.countP S := by
        apply countP_congr_mem
        intro x hx
        have hne : (x == v) = false := beq_false_of_ne (fun h => hynot (heq ▸ (h ▸ hx)))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hyveq : (y == v) = true := beq_iff_eq.mpr heq.symm
      rw [hyveq]
      simp only [↓reduceIte, Bool.false_eq_true, hc, ← heq, hv, Nat.add_zero]
    · have hne : (y == v) = false := beq_false_of_ne (fun heq => hynot (heq ▸ hys))
      have ih' := ih hynd hys
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hsy : S y = true
      · simp only [hsy, ↓reduceIte]; omega
      · have hsyf := Bool.eq_false_iff.mpr hsy
        simp only [hsyf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih'

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sum_map_lt_of_le_of_lt {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) {x₀ : α} (hx₀ : x₀ ∈ l) (hlt : f x₀ < g x₀) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hx₀
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hy
    · have hxs := sum_map_le_sum_map ys f g (fun z hz => h z (List.mem_cons_of_mem x₀ hz))
      omega
    · have hy_le := h y List.mem_cons_self
      have hys_lt := ih (fun z hz => h z (List.mem_cons_of_mem y hz)) hy
      omega

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul]; simp [Nat.add_comm]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {α : Type} (l : List α) : (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

theorem sum_map_unique {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (w : α) (hw : w ∈ l) (C : Nat) :
    (l.map (fun u => if u == w then C else 0)).sum = C := by
  induction l with
  | nil => simp at hw
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hynot, hynd⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with heq | hys
    · have hz : (ys.map (fun u => if u == w then C else 0)).sum = 0 := by
        have hzero : List.map (fun u => if u == w then C else 0) ys = List.map (fun _ => 0) ys := by
          apply List.map_congr_left
          intro z hz'
          have hne : (z == w) = false := beq_false_of_ne (fun h => hynot (heq ▸ (h ▸ hz')))
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hzero]; exact sum_map_zero ys
      have hyweq : (y == w) = true := beq_iff_eq.mpr heq.symm
      rw [hyweq]
      simp only [↓reduceIte, hz, Nat.add_zero]
    · have hne : (y == w) = false := beq_false_of_ne (fun heq => hynot (heq ▸ hys))
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih hynd hys

theorem sum_map_ite_one {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    by_cases hp : p x = true <;> simp [hp] <;> omega

theorem sum_map_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (sum_map_zero lb).symm
  | cons a as iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    clear iha
    induction lb with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons] at ihb ⊢
      omega

theorem sum_countP_in_eq_out {n : Nat} (R : Fin n → Fin n → Bool) (S : Fin n → Bool) :
    ((List.finRange n).map (fun v => if S v then (List.finRange n).countP (fun u => S u && R u v) else 0)).sum =
    ((List.finRange n).map (fun u => if S u then (List.finRange n).countP (fun v => S v && R u v) else 0)).sum := by
  have hL : ((List.finRange n).map (fun v => if S v then (List.finRange n).countP (fun u => S u && R u v) else 0)).sum =
      ((List.finRange n).map (fun v => ((List.finRange n).map (fun u => if S v && (S u && R u v) then 1 else 0)).sum)).sum := by
    congr 2; funext v
    by_cases hv : S v = true
    · simp only [hv, Bool.true_and, ↓reduceIte]
      exact (sum_map_ite_one (List.finRange n) (fun u => S u && R u v)).symm
    · have hvf : S v = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (sum_map_zero (List.finRange n)).symm
  have hR : ((List.finRange n).map (fun u => if S u then (List.finRange n).countP (fun v => S v && R u v) else 0)).sum =
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => if S u && (S v && R u v) then 1 else 0)).sum)).sum := by
    congr 2; funext u
    by_cases hu : S u = true
    · simp only [hu, Bool.true_and, ↓reduceIte]
      exact (sum_map_ite_one (List.finRange n) (fun v => S v && R u v)).symm
    · have huf : S u = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (sum_map_zero (List.finRange n)).symm
  rw [hL, hR, sum_map_swap]
  congr 2; funext u; congr 2; funext v
  simp only [Bool.and_left_comm]

theorem edgeCountOn_erase {n : Nat} (E : Fin n → Fin n → Bool)
    (hsym : ∀ u v, E u v = E v u) (hirr : ∀ v, E v v = false)
    (S : Fin n → Bool) (w : Fin n) (hw : S w = true) :
    edgeCountOn E S = edgeCountOn E (fun x => if x == w then false else S x) + degOn E S w := by
  let S' : Fin n → Bool := fun x => if x == w then false else S x
  have h_double : ∀ T : Fin n → Bool,
      edgeCountOn E T =
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        if T u && T v && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum := by
    intro T; dsimp [edgeCountOn]
    congr 2; funext u
    by_cases hu : T u = true
    · simp only [hu, Bool.true_and, ↓reduceIte]
      exact (sum_map_ite_one (List.finRange n) (fun v => T v && decide (u.val < v.val) && E u v)).symm
    · have huf : T u = false := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (sum_map_zero (List.finRange n)).symm
  rw [h_double S, h_double S']
  have hdeg : degOn E S w =
      ((List.finRange n).map (fun u =>
        ((List.finRange n).map (fun v =>
          if ((u == w && S v && decide (u.val < v.val) && E u v) ||
              (v == w && S u && decide (u.val < v.val) && E u v)) then 1 else 0)).sum)).sum := by
    have hsplit : ∀ u v : Fin n,
        (if ((u == w && S v && decide (u.val < v.val) && E u v) ||
             (v == w && S u && decide (u.val < v.val) && E u v)) then 1 else 0) =
        (if u == w && S v && decide (u.val < v.val) && E u v then 1 else 0) +
        (if v == w && S u && decide (u.val < v.val) && E u v then 1 else 0) := by
      intro u v
      by_cases hu : u = w
      · subst hu
        by_cases hv : v = u
        · subst hv; simp [hirr]
        · have hvf : (v == u) = false := beq_false_of_ne hv
          simp only [beq_self_eq_true, Bool.true_and, hvf, Bool.false_and, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have huf : (u == w) = false := beq_false_of_ne hu
        simp only [huf, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hadd2 : ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        if ((u == w && S v && decide (u.val < v.val) && E u v) ||
            (v == w && S u && decide (u.val < v.val) && E u v)) then 1 else 0)).sum)).sum =
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          if u == w && S v && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum +
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          if v == w && S u && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum := by
      rw [← sum_map_add]
      congr 2; funext u
      rw [← sum_map_add]
      congr 2; funext v
      exact hsplit u v
    rw [hadd2]
    have hp1 : ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        if u == w && S v && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum =
        (List.finRange n).countP (fun v => S v && decide (w.val < v.val) && E w v) := by
      have hpoint : ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          if u == w && S v && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum =
          ((List.finRange n).map (fun u =>
            if u == w then (List.finRange n).countP (fun v => S v && decide (w.val < v.val) && E w v) else 0)).sum := by
        congr 2; funext u
        by_cases hu : u = w
        · subst hu; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
          exact sum_map_ite_one (List.finRange n) (fun v => S v && decide (u.val < v.val) && E u v)
        · have huf : (u == w) = false := beq_false_of_ne hu
          simp only [huf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact sum_map_zero (List.finRange n)
      rw [hpoint]
      exact sum_map_unique (List.finRange n) (List.nodup_finRange n) w (List.mem_finRange w) _
    have hp2 : ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        if v == w && S u && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum =
        (List.finRange n).countP (fun u => S u && decide (u.val < w.val) && E w u) := by
      rw [sum_map_swap]
      have hpoint : ((List.finRange n).map (fun v => ((List.finRange n).map (fun u =>
          if v == w && S u && decide (u.val < v.val) && E u v then 1 else 0)).sum)).sum =
          ((List.finRange n).map (fun v =>
            if v == w then (List.finRange n).countP (fun u => S u && decide (u.val < w.val) && E w u) else 0)).sum := by
        congr 2; funext v
        by_cases hv : v = w
        · subst hv; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
          rw [← sum_map_ite_one (List.finRange n) (fun u => S u && decide (u.val < v.val) && E v u)]
          congr 2; funext u; rw [hsym u v]
        · have hvf : (v == w) = false := beq_false_of_ne hv
          simp only [hvf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact sum_map_zero (List.finRange n)
      rw [hpoint]
      exact sum_map_unique (List.finRange n) (List.nodup_finRange n) w (List.mem_finRange w) _
    rw [hp1, hp2]
    dsimp [degOn]
    clear hp1 hp2 hadd2 hsplit h_double S' hw
    induction (List.finRange n) with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases hx : x = w
      · subst hx; simp [hirr]; omega
      · by_cases hlt : w.val < x.val
        · have hgt : ¬ (x.val < w.val) := by omega
          by_cases hcond : (S x && E w x) = true <;> simp [hlt, hgt, hcond] <;> omega
        · have hgt : x.val < w.val := by
            have hne : x.val ≠ w.val := fun h => hx (Fin.ext h)
            omega
          by_cases hcond : (S x && E w x) = true <;> simp [hlt, hgt, hcond] <;> omega
  rw [hdeg, ← sum_map_add]
  congr 2; funext u
  rw [← sum_map_add]
  congr 2; funext v
  dsimp [S']
  by_cases hu : u = w
  · subst hu
    by_cases hv : v = u
    · subst hv; simp [hirr]
    · have hvf : (v == u) = false := beq_false_of_ne hv
      simp only [beq_self_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, hvf, Bool.or_false]
      by_cases hcond : (S v && decide (u.val < v.val) && E u v) = true
      · simp [hw, hcond]
      · have hf : (S v && decide (u.val < v.val) && E u v) = false := Bool.eq_false_iff.mpr hcond
        simp [hw, hf]
  · by_cases hv : v = w
    · subst hv
      have huf : (u == v) = false := beq_false_of_ne hu
      simp only [beq_self_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, huf, Bool.false_or, Bool.true_and]
      by_cases hcond : (S u && decide (u.val < v.val) && E u v) = true
      · simp [hw, hcond]
      · have hf : (S u && decide (u.val < v.val) && E u v) = false := Bool.eq_false_iff.mpr hcond
        simp [hw, hf]
    · have huf : (u == w) = false := beq_false_of_ne hu
      have hvf : (v == w) = false := beq_false_of_ne hv
      simp [huf, hvf]

/-! ## Section 3: Continuous Graph `Γ(G)` and `(1/2, c)`-Colourings -/

inductive BallPos {n : Nat} (G : SimpleGraph n) where
  | vertex (v : Fin n) : BallPos G
  | edge (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val)
      (t : RatQ) (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) : BallPos G

def BallOnEdge {n : Nat} {G : SimpleGraph n} (b : BallPos G) (u v : Fin n) : Bool :=
  match b with
  | .vertex _ => false
  | .edge a b' _ _ _ _ _ => (a == u && b' == v) || (a == v && b' == u)

/-- Exact geodesic distance strictly greater than `1` on `Γ(G)` for same-colour ball centres. -/
def BallSep {n : Nat} (G : SimpleGraph n) (b₁ b₂ : BallPos G) : Prop :=
  match b₁, b₂ with
  | .vertex u, .vertex v => u ≠ v ∧ G.adj u v = false
  | .vertex w, .edge u v _ _ _ _ _ => w ≠ u ∧ w ≠ v
  | .edge u v _ _ _ _ _, .vertex w => w ≠ u ∧ w ≠ v
  | .edge u₁ v₁ _ _ t₁ _ _, .edge u₂ v₂ _ _ t₂ _ _ =>
      ¬ (u₁ = u₂ ∧ v₁ = v₂) ∧
      (u₁ = u₂ → RatQ.one < RatQ.add t₁ t₂) ∧
      (u₁ = v₂ → RatQ.one < RatQ.add t₁ (RatQ.sub RatQ.one t₂)) ∧
      (v₁ = u₂ → RatQ.one < RatQ.add (RatQ.sub RatQ.one t₁) t₂) ∧
      (v₁ = v₂ → RatQ.one < RatQ.add (RatQ.sub RatQ.one t₁) (RatQ.sub RatQ.one t₂))

/-- Exact closed `1/2`-ball coverage condition at point `(u, v, x)` (`0 ≤ x ≤ 1`, `u < v`). -/
def BallCoversPoint {n : Nat} {G : SimpleGraph n} (b : BallPos G) (u v : Fin n) (x : RatQ) : Prop :=
  match b with
  | .vertex w =>
      (w = u ∧ x ≤ RatQ.half) ∨
      (w = v ∧ RatQ.sub RatQ.one x ≤ RatQ.half)
  | .edge a b' _ _ t _ _ =>
      (a = u ∧ b' = v ∧ x ≤ RatQ.add t RatQ.half ∧ t ≤ RatQ.add x RatQ.half) ∨
      (a = u ∧ b' ≠ v ∧ RatQ.add t x ≤ RatQ.half) ∨
      (b' = u ∧ a ≠ v ∧ RatQ.add (RatQ.sub RatQ.one t) x ≤ RatQ.half) ∨
      (a = v ∧ b' ≠ u ∧ RatQ.add t (RatQ.sub RatQ.one x) ≤ RatQ.half) ∨
      (b' = v ∧ a ≠ u ∧ RatQ.add (RatQ.sub RatQ.one t) (RatQ.sub RatQ.one x) ≤ RatQ.half)

/-- A valid `(1/2, c)`-colouring of the continuous graph `Γ(G)`. -/
structure HalfMetricColoring {n : Nat} (G : SimpleGraph n) (c : Nat) where
  balls : Fin c → List (BallPos G)
  sep : ∀ i : Fin c, (balls i).Pairwise (BallSep G)
  cover : ∀ u v : Fin n, G.adj u v = true → u.val < v.val →
    ∀ x : RatQ, RatQ.zero ≤ x → x ≤ RatQ.one →
      ∃ i : Fin c, ∃ b ∈ balls i, BallCoversPoint b u v x

/-! ## Section 4: Separation Properties and Distance-to-Vertex Helpers -/

theorem mem_of_pairwise_iff {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (hsym : ∀ x y, R x y → R y x)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    (a = b) ∨ R a b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    cases hp with
    | cons h1 h2 =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact Or.inr (h1 _ hb')
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inr (hsym _ _ (h1 _ ha'))
        · exact ih h2 ha' hb'

theorem ballSep_symm {n : Nat} (G : SimpleGraph n) (b₁ b₂ : BallPos G)
    (h : BallSep G b₁ b₂) : BallSep G b₂ b₁ := by
  cases b₁ <;> cases b₂
  case vertex.vertex u v => exact ⟨h.1.symm, by rw [G.symm, h.2]⟩
  case vertex.edge w u v _ _ _ _ _ => exact h
  case edge.vertex u v _ _ _ _ _ w => exact h
  case edge.edge u₁ v₁ _ _ t₁ _ _ u₂ v₂ _ _ t₂ _ _ =>
    rcases h with ⟨hne, h1, h2, h3, h4⟩
    exact ⟨fun ⟨eu, ev⟩ => hne ⟨eu.symm, ev.symm⟩,
           fun eu => RatQ.add_gt_one_symm (h1 eu.symm),
           fun eu => RatQ.add_gt_one_symm (h3 eu.symm),
           fun ev => RatQ.add_gt_one_symm (h2 ev.symm),
           fun ev => RatQ.add_gt_one_symm (h4 ev.symm)⟩

theorem two_balls_same_color_dist {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) {b₁ b₂ : BallPos G} (h1 : b₁ ∈ hc.balls i) (h2 : b₂ ∈ hc.balls i) :
    b₁ = b₂ ∨ BallSep G b₁ b₂ :=
  mem_of_pairwise_iff (hc.sep i) (ballSep_symm G) h1 h2

/-! ## Section 5: Minimum Offsets & Lemma 1 (Midpoint and Forest Theorem) -/

def allInteriorOffsets {n c : Nat} {G : SimpleGraph n} (balls : Fin c → List (BallPos G)) : List RatQ :=
  (List.finRange c).flatMap fun i =>
    (balls i).flatMap fun b =>
      match b with
      | .vertex _ => []
      | .edge _ _ _ _ t _ _ => [t, RatQ.sub RatQ.one t]

theorem allInteriorOffsets_pos {n c : Nat} {G : SimpleGraph n} (balls : Fin c → List (BallPos G))
    {r : RatQ} (hr : r ∈ allInteriorOffsets balls) : RatQ.zero < r := by
  dsimp [allInteriorOffsets] at hr
  rcases List.mem_flatMap.mp hr with ⟨i, _, hr1⟩
  rcases List.mem_flatMap.mp hr1 with ⟨b, _, hr2⟩
  cases b with
  | vertex _ => simp at hr2
  | edge _ _ _ _ t ht0 ht1 =>
    simp at hr2
    rcases hr2 with rfl | rfl
    · exact ht0
    · change (0 : Int) * ((1 * t.den : Nat) : Int) < (1 * (t.den : Int) + (-t.num) * 1) * 1
      have h : t.num * 1 < 1 * (t.den : Int) := ht1
      push_cast; simp only [Int.one_mul, Int.mul_one, Int.zero_mul] at h ⊢; omega

def minPosList (l : List RatQ) : RatQ :=
  match l with
  | [] => RatQ.quarter
  | x :: xs =>
    let m := minPosList xs
    if x ≤ m then x else m

theorem minPosList_pos (l : List RatQ) (h : ∀ r ∈ l, RatQ.zero < r) : RatQ.zero < minPosList l := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    dsimp [minPosList]
    have hx := h x (List.mem_cons_self)
    have hm := ih (fun r hr => h r (List.mem_cons_of_mem x hr))
    split
    · exact hx
    · exact hm

theorem minPosList_le (l : List RatQ) {r : RatQ} (hr : r ∈ l) : minPosList l ≤ r := by
  induction l with
  | nil => simp at hr
  | cons x xs ih =>
    dsimp [minPosList]
    rcases List.mem_cons.mp hr with rfl | hr'
    · split
      · exact RatQ.le_refl r
      · rename_i hnot
        rcases RatQ.le_total r (minPosList xs) with hle | hge
        · exact absurd hle hnot
        · exact hge
    · have ih' := ih hr'
      split
      · rename_i hle
        exact RatQ.le_trans hle ih'
      · exact ih'

/-- Computable vertex-ball indicator for colour `i`. -/
def Vbool {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) (i : Fin c) (v : Fin n) : Bool :=
  (hc.balls i).any (fun b => match b with | .vertex w => w == v | _ => false)

/-- Computable interior-edge-ball indicator for colour `i` on `{u, v}`. -/
def Ebool {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) (i : Fin c) (u v : Fin n) : Bool :=
  (hc.balls i).any (fun b => BallOnEdge b u v)

/-- Vertex-ball membership in `Vbool` implies adjacency is false inside the same colour. -/
theorem Vbool_indep {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) {u v : Fin n} (hu : Vbool hc i u = true) (hv : Vbool hc i v = true) :
    G.adj u v = false := by
  rcases List.any_eq_true.mp hu with ⟨bu, hbu, hbu_eq⟩
  rcases List.any_eq_true.mp hv with ⟨bv, hbv, hbv_eq⟩
  cases bu with
  | edge _ _ _ _ _ _ _ => simp at hbu_eq
  | vertex wu =>
    rw [beq_iff_eq] at hbu_eq; subst hbu_eq
    cases bv with
    | edge _ _ _ _ _ _ _ => simp at hbv_eq
    | vertex wv =>
      rw [beq_iff_eq] at hbv_eq; subst hbv_eq
      rcases two_balls_same_color_dist hc i hbu hbv with heq | hsep
      · cases heq; exact G.irrefl wu
      · exact hsep.2

theorem Ebool_symm {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) (u v : Fin n) : Ebool hc i u v = Ebool hc i v u := by
  dsimp [Ebool]
  congr 1; funext b
  cases b with
  | vertex _ => rfl
  | edge a b' _ _ _ _ _ => dsimp [BallOnEdge]; rw [Bool.or_comm]

theorem Ebool_irrefl {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) (v : Fin n) : Ebool hc i v v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases List.any_eq_true.mp h with ⟨b, _, hon⟩
  cases b with
  | vertex _ => simp [BallOnEdge] at hon
  | edge a b' _ hlt _ _ _ =>
    dsimp [BallOnEdge] at hon
    rcases Bool.or_eq_true_iff.mp hon with h1 | h2
    · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
      rw [beq_iff_eq] at ha hb; subst ha; subst hb; exact Nat.lt_irrefl _ hlt
    · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
      rw [beq_iff_eq] at ha hb; subst ha; subst hb; exact Nat.lt_irrefl _ hlt

theorem Ebool_sub_G {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) {u v : Fin n} (h : Ebool hc i u v = true) : G.adj u v = true := by
  rcases List.any_eq_true.mp h with ⟨b, _, hon⟩
  cases b with
  | vertex _ => simp [BallOnEdge] at hon
  | edge a b' hadj _ _ _ _ =>
    dsimp [BallOnEdge] at hon
    rcases Bool.or_eq_true_iff.mp hon with h1 | h2
    · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
      rw [beq_iff_eq] at ha hb; subst ha; subst hb; exact hadj
    · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
      rw [beq_iff_eq] at ha hb; subst ha; subst hb; rw [G.symm]; exact hadj

theorem Vbool_disjoint_Ebool {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) {u v : Fin n} (hu : Vbool hc i u = true) (he : Ebool hc i u v = true) : False := by
  rcases List.any_eq_true.mp hu with ⟨bu, hbu, hbu_eq⟩
  rcases List.any_eq_true.mp he with ⟨be, hbe, hbe_on⟩
  cases bu with
  | edge _ _ _ _ _ _ _ => simp at hbu_eq
  | vertex wu =>
    rw [beq_iff_eq] at hbu_eq; subst hbu_eq
    cases be with
    | vertex _ => simp [BallOnEdge] at hbe_on
    | edge a b' _ _ _ _ _ =>
      rcases two_balls_same_color_dist hc i hbu hbe with heq | hsep
      · cases heq
      · rcases hsep with ⟨hne1, hne2⟩
        dsimp [BallOnEdge] at hbe_on
        rcases Bool.or_eq_true_iff.mp hbe_on with h1 | h2
        · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, _⟩; exact hne1 (beq_iff_eq.mp ha).symm
        · rcases Bool.and_eq_true_iff.mp h2 with ⟨_, hb⟩; exact hne2 (beq_iff_eq.mp hb).symm

/-- Lemma 1 (part 3): Coverage Edge Decomposition. -/
theorem edge_coverage_decomp {n c : Nat} {G : SimpleGraph n}
    (hc : HalfMetricColoring G c) {u v : Fin n} (hadj : G.adj u v = true) :
    (∃ i : Fin c, Ebool hc i u v = true) ∨
    ((∃ i : Fin c, Vbool hc i u = true) ∧ (∃ j : Fin c, Vbool hc j v = true)) := by
  by_cases hcov : ∃ i : Fin c, Ebool hc i u v = true
  · exact Or.inl hcov
  · right
    have hdir : ∀ a b : Fin n, G.adj a b = true → a.val < b.val →
        (¬ ∃ i : Fin c, Ebool hc i a b = true) →
        (∃ i : Fin c, Vbool hc i a = true) ∧ (∃ j : Fin c, Vbool hc j b = true) := by
      intro a b hab hlt hno
      let L := RatQ.quarter :: allInteriorOffsets hc.balls
      have hLpos : ∀ r ∈ L, RatQ.zero < r := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · decide
        · exact allInteriorOffsets_pos hc.balls hr'
      let m := minPosList L
      have hmpos : RatQ.zero < m := minPosList_pos L hLpos
      have hmq : m ≤ RatQ.quarter := minPosList_le L List.mem_cons_self
      let eps := RatQ.mid RatQ.zero m
      have heps0 : RatQ.zero < eps := RatQ.lt_mid_left hmpos
      have heps_m : eps < m := RatQ.mid_lt_right hmpos
      have heps_q : eps < RatQ.quarter := RatQ.lt_of_lt_of_le heps_m hmq
      have heps_mem : ∀ r ∈ allInteriorOffsets hc.balls, eps < r := fun r hr =>
        RatQ.lt_of_lt_of_le heps_m (minPosList_le L (List.mem_cons_of_mem _ hr))
      constructor
      · -- Evaluate cover at x₁ = 1/2 - eps ∈ [0, 1]
        let x1 := RatQ.sub RatQ.half eps
        have hx0 : RatQ.zero ≤ x1 := RatQ.zero_le_sub_half_of_lt_quarter heps_q
        have hx1 : x1 ≤ RatQ.one := RatQ.sub_half_le_one_of_pos heps0
        rcases hc.cover a b hab hlt x1 hx0 hx1 with ⟨i, bi, hbi_mem, hbi_cov⟩
        cases bi with
        | vertex w =>
          refine ⟨i, List.any_eq_true.mpr ⟨.vertex w, hbi_mem, ?_⟩⟩
          rcases hbi_cov with ⟨rfl, _⟩ | ⟨rfl, hsub⟩
          · exact beq_self_eq_true w
          · exact absurd hsub (RatQ.not_le_of_lt (RatQ.half_lt_one_sub_sub_half heps0))
        | edge u1 v1 hadj1 hlt1 t1 ht10 ht11 =>
          exfalso
          have hu1_mem : t1 ∈ allInteriorOffsets hc.balls := by
            dsimp [allInteriorOffsets]
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨_, hbi_mem, ?_⟩⟩
            simp
          have hu1_sub_mem : RatQ.sub RatQ.one t1 ∈ allInteriorOffsets hc.balls := by
            dsimp [allInteriorOffsets]
            refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨_, hbi_mem, ?_⟩⟩
            simp
          have ht1_gt : eps < t1 := heps_mem t1 hu1_mem
          have hs1_gt : eps < RatQ.sub RatQ.one t1 := heps_mem _ hu1_sub_mem
          have hs1_pos : RatQ.zero < RatQ.sub RatQ.one t1 := RatQ.lt_trans heps0 hs1_gt
          have h1x_gt : RatQ.half < RatQ.sub RatQ.one x1 := RatQ.half_lt_one_sub_sub_half heps0
          rcases hbi_cov with ⟨rfl, rfl, _⟩ | ⟨rfl, _, hc2⟩ | ⟨rfl, _, hc3⟩ | ⟨rfl, _, hc4⟩ | ⟨rfl, _, hc5⟩
          · exact hno ⟨i, List.any_eq_true.mpr ⟨_, hbi_mem, by simp [BallOnEdge]⟩⟩
          · exact RatQ.not_le_of_lt (RatQ.half_lt_add_of_pos_of_lt ht1_gt) hc2
          · exact RatQ.not_le_of_lt (RatQ.half_lt_add_of_pos_of_lt hs1_gt) hc3
          · exact RatQ.not_le_of_lt (RatQ.half_lt_add_of_pos_of_half_lt ht10 h1x_gt) hc4
          · exact RatQ.not_le_of_lt (RatQ.half_lt_add_of_pos_of_half_lt hs1_pos h1x_gt) hc5
      · -- Evaluate cover at x₂ = 1/2 + eps ∈ [0, 1]
        let x2 := RatQ.add RatQ.half eps
        have hx0 : RatQ.zero ≤ x2 := RatQ.zero_le_add_half_of_pos heps0
        have hx1 : x2 ≤ RatQ.one := RatQ.add_half_le_one_of_lt_quarter heps_q
        rcases hc.cover a b hab hlt x2 hx0 hx1 with ⟨j, bj, hbj_mem, hbj_cov⟩
        cases bj with
        | vertex w =>
          refine ⟨j, List.any_eq_true.mpr ⟨.vertex w, hbj_mem, ?_⟩⟩
          rcases hbj_cov with ⟨rfl, hle⟩ | ⟨rfl, _⟩
          · exact absurd hle (RatQ.not_le_of_lt (RatQ.half_lt_add_half_of_pos heps0))
          · exact beq_self_eq_true w
        | edge u2 v2 hadj2 hlt2 t2 ht20 ht21 =>
          exfalso
          have hu2_mem : t2 ∈ allInteriorOffsets hc.balls := by
            dsimp [allInteriorOffsets]
            refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_flatMap.mpr ⟨_, hbj_mem, ?_⟩⟩
            simp
          have hu2_sub_mem : RatQ.sub RatQ.one t2 ∈ allInteriorOffsets hc.balls := by
            dsimp [allInteriorOffsets]
            refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_flatMap.mpr ⟨_, hbj_mem, ?_⟩⟩
            simp
          have ht2_gt : eps < t2 := heps_mem t2 hu2_mem
          have hs2_gt : eps < RatQ.sub RatQ.one t2 := heps_mem _ hu2_sub_mem
          have hs2_pos : RatQ.zero < RatQ.sub RatQ.one t2 := RatQ.lt_trans heps0 hs2_gt
          have hx2_gt : RatQ.half < x2 := RatQ.half_lt_add_half_of_pos heps0
          rcases hbj_cov with ⟨rfl, rfl, _⟩ | ⟨rfl, _, hc2⟩ | ⟨rfl, _, hc3⟩ | ⟨rfl, _, hc4⟩ | ⟨rfl, _, hc5⟩
          · exact hno ⟨j, List.any_eq_true.mpr ⟨_, hbj_mem, by simp [BallOnEdge]⟩⟩
          · exact RatQ.not_le_of_lt (RatQ.half_lt_add_of_pos_of_half_lt ht20 hx2_gt) hc2
          · exact RatQ.not_le_of_lt (RatQ.half_lt_add_of_pos_of_half_lt hs2_pos hx2_gt) hc3
          · exact RatQ.not_le_of_lt (RatQ.one_sub_add_half_add_gt_half ht2_gt) hc4
          · exact RatQ.not_le_of_lt (RatQ.one_sub_add_half_add_gt_half hs2_gt) hc5
    by_cases hlt : u.val < v.val
    · exact hdir u v hadj hlt hcov
    · have hne : u ≠ v := by intro heq; subst heq; simp [G.irrefl] at hadj
      have hgt : v.val < u.val := by
        have : u.val ≠ v.val := fun h => hne (Fin.ext h)
        omega
      have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      have hno' : ¬ ∃ i : Fin c, Ebool hc i v u = true := by
        intro ⟨i, hi⟩; exact hcov ⟨i, by rw [Ebool_symm]; exact hi⟩
      have res := hdir v u hadj' hgt hno'
      exact ⟨res.2, res.1⟩

/-! ## Section 6: Ball-to-Vertex Potentials, Forest Degeneracy, Edge Bounds, and 2-Colourability -/

namespace RatQ

theorem lt_iff {a b : RatQ} : a < b ↔ a.num * (b.den : Int) < b.num * (a.den : Int) := Iff.rfl
theorem le_iff {a b : RatQ} : a ≤ b ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int) := Iff.rfl
theorem zero_lt_half : zero < half := by rw [lt_iff]; dsimp [zero, half, ofInt, mkQ]; omega
theorem half_lt_one : half < one := by rw [lt_iff]; dsimp [half, one, ofInt, mkQ]; omega
theorem zero_lt_one : zero < one := by rw [lt_iff]; dsimp [zero, one, ofInt]; omega
theorem zero_le_one : zero ≤ one := by rw [le_iff]; dsimp [zero, one, ofInt]; omega

def ltb (a b : RatQ) : Bool := if a.num * Int.ofNat b.den < b.num * Int.ofNat a.den then true else false
def leb (a b : RatQ) : Bool := if a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den then true else false
def eqHalfb (a : RatQ) : Bool := if a.num * 2 = Int.ofNat a.den then true else false

theorem ltb_iff {a b : RatQ} : ltb a b = true ↔ a < b := by
  rw [lt_iff]; dsimp [ltb]; split <;> simp_all

theorem leb_iff {a b : RatQ} : leb a b = true ↔ a ≤ b := by
  rw [le_iff]; dsimp [leb]; split <;> simp_all

theorem eqHalfb_iff {a : RatQ} : eqHalfb a = true ↔ (half ≤ a ∧ a ≤ half) := by
  rw [RatQ.le_iff, RatQ.le_iff]; dsimp [eqHalfb, half, mkQ]; simp only [Int.one_mul]
  split
  · rename_i h
    have he : a.num * 2 = (a.den : Int) := h
    constructor
    · intro _; exact ⟨by omega, by omega⟩
    · intro _; rfl
  · rename_i h
    have hf : a.num * 2 ≠ (a.den : Int) := h
    constructor
    · intro ht; cases ht
    · intro ⟨h1, h2⟩; exact absurd (by omega) hf

def eq (a b : RatQ) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eq_symm {a b : RatQ} (h : eq a b) : eq b a := h.symm

theorem lt_congr_left {a b c : RatQ} (he : eq a b) (h : a < c) : b < c :=
  lt_of_le_of_lt (Int.le_of_eq he.symm) h

theorem lt_congr_right {a b c : RatQ} (he : eq b c) (h : a < b) : a < c :=
  lt_of_lt_of_le h (Int.le_of_eq he)

theorem le_congr_left {a b c : RatQ} (he : eq a b) (h : a ≤ c) : b ≤ c :=
  le_trans (Int.le_of_eq he.symm) h

theorem le_congr_right {a b c : RatQ} (he : eq b c) (h : a ≤ b) : a ≤ c :=
  le_trans h (Int.le_of_eq he)

theorem add_comm_eq (a b : RatQ) : eq (add a b) (add b a) := by
  dsimp [eq, add]; push_cast; rw [Int.add_mul, Int.add_mul]
  have e1 : a.num * (b.den : Int) * ((b.den : Int) * (a.den : Int)) = a.num * (b.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((b.den : Int) * (a.den : Int)) = b.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [e1, e2, Int.add_comm]

theorem add_lt_add_right {a b c : RatQ} (h : a < b) : add a c < add b c :=
  lt_congr_left (add_comm_eq c a) (lt_congr_right (add_comm_eq c b) (add_lt_add_of_le_of_lt (le_refl c) h))

theorem add_lt_add_left {a b c : RatQ} (h : b < c) : add a b < add a c :=
  add_lt_add_of_le_of_lt (le_refl a) h

theorem add_zero_eq (a : RatQ) : eq (add a zero) a := by
  dsimp [eq, add, zero, ofInt]; push_cast; simp only [Int.mul_one, Int.zero_mul, Int.add_zero]

theorem zero_add_eq (a : RatQ) : eq (add zero a) a := by
  dsimp [eq, add, zero, ofInt]; push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.zero_add]

theorem sub_lt_iff_lt_add {a b c : RatQ} : sub a b < c ↔ a < add c b := by
  rw [RatQ.lt_iff, RatQ.lt_iff]; dsimp [sub, add, neg]; push_cast
  simp only [Int.add_mul, Int.neg_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  rw [e1, e2, e3]
  constructor <;> intro h <;> omega

theorem lt_sub_iff_add_lt {a b c : RatQ} : a < sub b c ↔ add a c < b := by
  rw [RatQ.lt_iff, RatQ.lt_iff]; dsimp [sub, add, neg]; push_cast
  simp only [Int.add_mul, Int.neg_mul]
  have e1 : a.num * ((b.den : Int) * (c.den : Int)) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (c.den : Int) * (a.den : Int) = b.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1, e2, e3]
  constructor <;> intro h <;> omega

theorem sub_le_iff_le_add {a b c : RatQ} : sub a b ≤ c ↔ a ≤ add c b := by
  rw [RatQ.le_iff, RatQ.le_iff]; dsimp [sub, add, neg]; push_cast
  simp only [Int.add_mul, Int.neg_mul]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
  rw [e1, e2, e3]
  constructor <;> intro h <;> omega

theorem le_sub_iff_add_le {a b c : RatQ} : a ≤ sub b c ↔ add a c ≤ b := by
  rw [RatQ.le_iff, RatQ.le_iff]; dsimp [sub, add, neg]; push_cast
  simp only [Int.add_mul, Int.neg_mul]
  have e1 : a.num * ((b.den : Int) * (c.den : Int)) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (c.den : Int) * (a.den : Int) = b.num * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [e1, e2, e3]
  constructor <;> intro h <;> omega

theorem add_half_half_eq : eq (add half half) one := by
  rfl

theorem sub_one_sub_one_eq (x : RatQ) : eq (sub one (sub one x)) x := by
  dsimp [eq, sub, add, neg, one, ofInt]; push_cast
  simp only [Int.one_mul, Int.mul_one, Int.neg_add, Int.neg_neg, Int.add_mul, Int.neg_mul]
  omega

theorem add_half_half_le_one : add half half ≤ one :=
  Int.le_of_eq add_half_half_eq

theorem sub_one_le_half_of_half_lt {x : RatQ} (h : half < x) : sub one x ≤ half :=
  sub_le_iff_le_add.mpr (le_congr_left add_half_half_eq (le_of_lt (add_lt_add_left h)))

theorem zero_le_sub_of_le {a b : RatQ} (h : a ≤ b) : zero ≤ sub b a :=
  le_sub_iff_add_le.mpr (le_congr_left (eq_symm (zero_add_eq a)) h)

theorem sub_half_sub_lt_sub_half {a b : RatQ} (h : one < add a b) :
    sub half a < sub b half := by
  apply lt_sub_iff_add_lt.mpr
  have e_sub : eq (add (sub half a) half) (sub one a) := by
    dsimp [eq, add, sub, neg, half, one, ofInt, mkQ]; push_cast
    simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
    have e0 : (a.den : Int) * (2 * (a.den : Int) * 2) = 4 * ((a.den : Int) * (a.den : Int)) := by ac_rfl
    have e1 : (a.den : Int) * 2 * (a.den : Int) = 2 * ((a.den : Int) * (a.den : Int)) := by ac_rfl
    have e2 : 2 * (a.den : Int) * (a.den : Int) = 2 * ((a.den : Int) * (a.den : Int)) := by ac_rfl
    have e3 : a.num * 2 * 2 * (a.den : Int) = 4 * (a.num * (a.den : Int)) := by ac_rfl
    have e4 : a.num * (2 * (a.den : Int) * 2) = 4 * (a.num * (a.den : Int)) := by ac_rfl
    rw [e0, e1, e2, e3, e4]; omega
  exact lt_congr_left (eq_symm e_sub) (sub_one_gt_of_add_gt_one h)

theorem sub_half_lt_one_of_lt_one {b : RatQ} (hb : b < one) : sub b half < one := by
  apply sub_lt_iff_lt_add.mpr
  have h0h : zero < half := zero_lt_half
  have h1 : one < add one half := lt_congr_left (eq_symm (add_zero_eq one)) (add_lt_add_left (a := one) h0h)
  exact lt_trans hb h1

theorem add_pos_nonneg_gt_half {d x : RatQ} (hd : half < d) (hx : zero ≤ x) :
    half < add d x := by
  have h1 := lt_congr_left (eq_symm (add_zero_eq half)) (add_lt_add_right (c := zero) hd)
  exact lt_of_lt_of_le h1 (add_le_add (le_refl d) hx)

theorem one_sub_sub_self_lt_half {t : RatQ} (h : half < RatQ.sub RatQ.one t) : t < half := by
  rw [RatQ.lt_iff] at h ⊢
  dsimp [sub, add, neg, half, one, ofInt, mkQ] at h ⊢
  push_cast at h ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at h ⊢; omega

theorem one_sub_lt_half_of_half_lt {t : RatQ} (h : half < t) : RatQ.sub RatQ.one t < half :=
  sub_lt_iff_lt_add.mpr (lt_congr_left add_half_half_eq (add_lt_add_left h))

theorem add_pos_sub_half_gt_half {d₀ x : RatQ} (hx : RatQ.sub RatQ.half d₀ < x) :
    RatQ.half < RatQ.add d₀ x :=
  lt_congr_right (add_comm_eq x d₀) (sub_lt_iff_lt_add.mp hx)

theorem sub_add_half_gt_half {d₂ x : RatQ} (hx : x < RatQ.sub d₂ RatQ.half) :
    RatQ.half < RatQ.sub d₂ x :=
  lt_sub_iff_add_lt.mpr (lt_congr_left (add_comm_eq x half) (lt_sub_iff_add_lt.mp hx))

theorem lt_of_add_lt_add_left {a b c : RatQ} (h : add a b < add a c) : b < c := by
  rw [RatQ.lt_iff] at h ⊢; dsimp [add] at h
  have ha := den_int_pos a
  push_cast at h; simp only [Int.add_mul] at h
  have t1 : a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
      a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
  have t2 : a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
      a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
  have t3 : b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int)) =
      (b.num * (c.den : Int)) * ((a.den : Int) * (a.den : Int)) := by ac_rfl
  have t4 : c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) =
      (c.num * (b.den : Int)) * ((a.den : Int) * (a.den : Int)) := by ac_rfl
  rw [t1, t2, t3, t4] at h
  have hdiff : (b.num * (c.den : Int)) * ((a.den : Int) * (a.den : Int)) <
      (c.num * (b.den : Int)) * ((a.den : Int) * (a.den : Int)) := by omega
  exact Int.lt_of_mul_lt_mul_right hdiff (Int.le_of_lt (Int.mul_pos ha ha))

theorem add_gt_half_of_one_sub_le {d₀ d' x : RatQ}
    (h1 : RatQ.one < RatQ.add d₀ d') (h2 : RatQ.sub RatQ.half d₀ < x)
    (hd0 : d₀ ≤ RatQ.half) : RatQ.half < RatQ.add d' x := by
  have ha : half < add d₀ x := add_pos_sub_half_gt_half h2
  have hsum : add one half < add (add d₀ d') (add d₀ x) :=
    lt_trans (add_lt_add_left ha) (add_lt_add_right h1)
  have e_rhs : eq (add (add d₀ d') (add d₀ x)) (add (add d₀ d₀) (add d' x)) := by
    dsimp [eq, add]; push_cast; simp only [Int.add_mul]
    have t1 : d₀.num * (d'.den : Int) * ((d₀.den : Int) * (x.den : Int)) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        d₀.num * (d'.den : Int) * ((d₀.den : Int) * (x.den : Int)) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) := rfl
    clear t1
    have s1 : ((d₀.den : Int) * (d'.den : Int)) * ((d₀.den : Int) * (x.den : Int)) =
        ((d₀.den : Int) * (d₀.den : Int)) * ((d'.den : Int) * (x.den : Int)) := by ac_rfl
    rw [s1]
    have u1 : (d₀.num * (d'.den : Int) * ((d₀.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (d₀.num * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) * ((d'.den : Int) * (x.den : Int) * ((d'.den : Int) * (x.den : Int))) := by ac_rfl
    have u2 : (d'.num * (d₀.den : Int) * ((d₀.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (d'.num * (x.den : Int) * ((d'.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) := by ac_rfl
    have u3 : (d₀.num * (x.den : Int) * ((d₀.den : Int) * (d'.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (d₀.num * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) * ((d'.den : Int) * (x.den : Int) * ((d'.den : Int) * (x.den : Int))) := by ac_rfl
    have u4 : (x.num * (d₀.den : Int) * ((d₀.den : Int) * (d'.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (x.num * (d'.den : Int) * ((d'.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) := by ac_rfl
    have v1 : (d₀.num * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (d₀.num * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) * ((d'.den : Int) * (x.den : Int) * ((d'.den : Int) * (x.den : Int))) := by ac_rfl
    have v2 : (d₀.num * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (d₀.num * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) * ((d'.den : Int) * (x.den : Int) * ((d'.den : Int) * (x.den : Int))) := by ac_rfl
    have v3 : (d'.num * (x.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (d'.num * (x.den : Int) * ((d'.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) := by ac_rfl
    have v4 : (x.num * (d'.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d'.den : Int) * (x.den : Int))) =
        (x.num * (d'.den : Int) * ((d'.den : Int) * (x.den : Int))) * ((d₀.den : Int) * (d₀.den : Int) * ((d₀.den : Int) * (d₀.den : Int))) := by ac_rfl
    rw [u1, u2, u3, u4, v1, v3, v4]; omega
  have hsum2 := lt_congr_right e_rhs hsum
  have hdd : add d₀ d₀ ≤ one := le_congr_right add_half_half_eq (add_le_add hd0 hd0)
  have hbound : add (add d₀ d₀) (add d' x) ≤ add one (add d' x) := add_le_add hdd (le_refl _)
  exact lt_of_add_lt_add_left (lt_of_lt_of_le hsum2 hbound)

theorem one_sub_add_gt_half_of_sep {d₂ d' x : RatQ}
    (h1 : RatQ.one < RatQ.add (RatQ.sub RatQ.one d₂) d')
    (h2 : x < RatQ.sub d₂ RatQ.half) :
    RatQ.half < RatQ.add d' (RatQ.sub RatQ.one x) := by
  have hd2_lt_d' : d₂ < d' := add_gt_one_sub_left h1
  have hxh_lt_d' : add x half < d' := lt_trans (lt_sub_iff_add_lt.mp h2) hd2_lt_d'
  have eR : eq (add d' (sub one x)) (sub (add d' one) x) := by
    dsimp [eq, add, sub, neg, one, ofInt]; push_cast
    simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
    have e0 : (x.den : Int) * (d'.den : Int) = (d'.den : Int) * (x.den : Int) := Int.mul_comm _ _
    rw [e0]; omega
  have h0_one : zero < one := zero_lt_one
  have hd'_one : d' < add d' one := lt_congr_left (add_zero_eq d') (add_lt_add_left h0_one)
  have hax : add half x < add d' one := lt_congr_left (add_comm_eq x half) (lt_trans hxh_lt_d' hd'_one)
  exact lt_congr_right (eq_symm eR) (lt_sub_iff_add_lt.mpr hax)

theorem sub_one_le_one_of_zero_le {x : RatQ} (hx : zero ≤ x) : sub one x ≤ one :=
  sub_le_iff_le_add.mpr (le_congr_right (add_comm_eq x one) (le_congr_left (eq_symm (zero_add_eq one)) (add_le_add hx (le_refl one))))

theorem not_le_add_half_of_lt_sub_half {dw x : RatQ} (h : x < sub dw half) : ¬ (dw ≤ add x half) := by
  intro hle
  exact not_le_of_lt (lt_sub_iff_add_lt.mp h) hle

theorem not_le_add_half_of_one_sub_eq {t dw x : RatQ} (hx : x < sub dw half)
    (ht : dw = sub one t) : ¬ (sub one x ≤ add t half) := by
  intro hle
  subst ht
  have h1 := lt_sub_iff_add_lt.mp hx
  have ha := add_lt_add_of_le_of_lt hle h1
  have e1 : eq (add (sub one x) (add x half)) (add one half) := by
    dsimp [eq, add, sub, neg, one, half, ofInt, mkQ]; push_cast
    simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
    have b1 : (x.den : Int) * ((x.den : Int) * 2) * 2 = 4 * ((x.den : Int) * (x.den : Int)) := by ac_rfl
    have b2 : x.num * ((x.den : Int) * 2) * 2 = 4 * (x.num * (x.den : Int)) := by ac_rfl
    have b3 : x.num * 2 * (x.den : Int) * 2 = 4 * (x.num * (x.den : Int)) := by ac_rfl
    have b4 : (x.den : Int) * (x.den : Int) * 2 = 2 * ((x.den : Int) * (x.den : Int)) := by ac_rfl
    have b5 : 3 * ((x.den : Int) * ((x.den : Int) * 2)) = 6 * ((x.den : Int) * (x.den : Int)) := by ac_rfl
    rw [b1, b2, b3, b4, b5]; omega
  have e2 : eq (add (add t half) (sub one t)) (add one half) := by
    dsimp [eq, add, sub, neg, one, half, ofInt, mkQ]; push_cast
    simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
    have b1 : t.num * 2 * (t.den : Int) * 2 = 4 * (t.num * (t.den : Int)) := by ac_rfl
    have b2 : (t.den : Int) * (t.den : Int) * 2 = 2 * ((t.den : Int) * (t.den : Int)) := by ac_rfl
    have b3 : (t.den : Int) * ((t.den : Int) * 2) * 2 = 4 * ((t.den : Int) * (t.den : Int)) := by ac_rfl
    have b4 : t.num * ((t.den : Int) * 2) * 2 = 4 * (t.num * (t.den : Int)) := by ac_rfl
    have b5 : 3 * (((t.den : Int) * 2) * (t.den : Int)) = 6 * ((t.den : Int) * (t.den : Int)) := by ac_rfl
    rw [b1, b2, b3, b4, b5]; omega
  exact lt_irrefl (add one half) (lt_congr_left e1 (lt_congr_right e2 ha))

theorem one_sub_lt_one {t : RatQ} (ht0 : zero < t) : sub one t < one :=
  sub_lt_iff_lt_add.mpr (lt_congr_left (add_zero_eq one) (add_lt_add_left ht0))

end RatQ

theorem bool_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

/-- Distance from interior edge ball `b` to endpoint `v`, or `none` if not incident / vertex ball. -/
def distToBall {n : Nat} {G : SimpleGraph n} (b : BallPos G) (v : Fin n) : Option RatQ :=
  match b with
  | .vertex _ => none
  | .edge a b' _ _ t _ _ =>
    if a == v then some t
    else if b' == v then some (RatQ.sub RatQ.one t)
    else none

theorem distToBall_eq_some_endpoints {n : Nat} {G : SimpleGraph n} {b : BallPos G}
    {u v : Fin n} {d : RatQ} (hon : BallOnEdge b u v = true) (hd : distToBall b u = some d) :
    ∃ dv : RatQ, distToBall b v = some dv ∧
      ((∃ t, RatQ.zero < t ∧ t < RatQ.one ∧ d = t ∧ dv = RatQ.sub RatQ.one t) ∨
       (∃ t, RatQ.zero < t ∧ t < RatQ.one ∧ d = RatQ.sub RatQ.one t ∧ dv = t)) := by
  cases b with
  | vertex _ => simp [BallOnEdge] at hon
  | edge a b' _ hlt t ht0 ht1 =>
    dsimp [BallOnEdge] at hon
    dsimp [distToBall] at hd ⊢
    rcases Bool.or_eq_true_iff.mp hon with h1 | h2
    · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
      have eau : a = u := beq_iff_eq.mp ha
      have ebv : b' = v := beq_iff_eq.mp hb
      subst eau; subst ebv
      have hne : (a == b') = false := beq_false_of_ne (fun heq => Nat.lt_irrefl _ (heq ▸ hlt))
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hd
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      exact ⟨RatQ.sub RatQ.one t, rfl, Or.inl ⟨t, ht0, ht1, hd.symm, rfl⟩⟩
    · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
      have eav : a = v := beq_iff_eq.mp ha
      have ebu : b' = u := beq_iff_eq.mp hb
      subst eav; subst ebu
      have hne : (a == b') = false := beq_false_of_ne (fun heq => Nat.lt_irrefl _ (heq ▸ hlt))
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq] at hd
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨t, rfl, Or.inr ⟨t, ht0, ht1, hd.symm, rfl⟩⟩

theorem ballOnEdge_of_distToBall {n : Nat} {G : SimpleGraph n} {b : BallPos G} {v : Fin n} {d : RatQ}
    (hd : distToBall b v = some d) : ∃ w : Fin n, BallOnEdge b v w = true := by
  cases b with
  | vertex _ => simp [distToBall] at hd
  | edge a b' _ hlt _ _ _ =>
    dsimp [distToBall] at hd
    by_cases ha : a = v
    · subst ha; exact ⟨b', by simp [BallOnEdge]⟩
    · have haf : (a == v) = false := beq_false_of_ne ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at hd
      by_cases hb : b' = v
      · subst hb; exact ⟨a, by simp [BallOnEdge]⟩
      · have hbf : (b' == v) = false := beq_false_of_ne hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hd
        cases hd

theorem ballOnEdge_other_unique {n : Nat} {G : SimpleGraph n} {b : BallPos G}
    {v w₁ w₂ : Fin n} (h1 : BallOnEdge b v w₁ = true) (h2 : BallOnEdge b v w₂ = true) :
    w₁ = w₂ := by
  cases b with
  | vertex _ => simp [BallOnEdge] at h1
  | edge a b' _ hlt _ _ _ =>
    dsimp [BallOnEdge] at h1 h2
    rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b <;>
    rcases Bool.or_eq_true_iff.mp h2 with h2a | h2b
    · have hv1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1a).1
      have hw1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1a).2
      have hw2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2a).2
      exact hw1.symm.trans hw2
    · have ha1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1a).1
      have hb2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2b).2
      exact absurd (ha1.trans hb2.symm) (fun h => Nat.lt_irrefl _ (h ▸ hlt))
    · have hb1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1b).2
      have ha2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2a).1
      exact absurd (ha2.trans hb1.symm) (fun h => Nat.lt_irrefl _ (h ▸ hlt))
    · have hw1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1b).1
      have hw2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2b).1
      exact hw1.symm.trans hw2

theorem sep_distToBall_gt_one {n : Nat} {G : SimpleGraph n} {b₁ b₂ : BallPos G}
    {v : Fin n} {d₁ d₂ : RatQ} (hsep : BallSep G b₁ b₂)
    (h1 : distToBall b₁ v = some d₁) (h2 : distToBall b₂ v = some d₂) :
    RatQ.one < RatQ.add d₁ d₂ := by
  cases b₁ with
  | vertex _ => simp [distToBall] at h1
  | edge a₁ b₁' _ hlt₁ t₁ _ _ =>
    cases b₂ with
    | vertex _ => simp [distToBall] at h2
    | edge a₂ b₂' _ hlt₂ t₂ _ _ =>
      rcases hsep with ⟨_, h11, h12, h21, h22⟩
      dsimp [distToBall] at h1 h2
      by_cases ha1 : a₁ = v
      · subst ha1
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
        rw [← h1]
        by_cases ha2 : a₂ = a₁
        · simp only [ha2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
          rw [← h2]; exact h11 ha2.symm
        · have ha2f : (a₂ == a₁) = false := beq_false_of_ne ha2
          simp only [ha2f, Bool.false_eq_true, ↓reduceIte] at h2
          by_cases hb2 : b₂' = a₁
          · simp only [hb2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
            rw [← h2]; exact h12 hb2.symm
          · have hb2f : (b₂' == a₁) = false := beq_false_of_ne hb2
            simp only [hb2f, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
      · have ha1f : (a₁ == v) = false := beq_false_of_ne ha1
        simp only [ha1f, Bool.false_eq_true, ↓reduceIte] at h1
        by_cases hb1 : b₁' = v
        · subst hb1
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
          rw [← h1]
          by_cases ha2 : a₂ = b₁'
          · simp only [ha2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
            rw [← h2]; exact h21 ha2.symm
          · have ha2f : (a₂ == b₁') = false := beq_false_of_ne ha2
            simp only [ha2f, Bool.false_eq_true, ↓reduceIte] at h2
            by_cases hb2 : b₂' = b₁'
            · simp only [hb2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
              rw [← h2]; exact h22 hb2.symm
            · have hb2f : (b₂' == b₁') = false := beq_false_of_ne hb2
              simp only [hb2f, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
        · have hb1f : (b₁' == v) = false := beq_false_of_ne hb1
          simp only [hb1f, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

theorem unique_half_ball_at_vertex {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) (v : Fin n) {b₁ b₂ : BallPos G} (hb1 : b₁ ∈ hc.balls i) (hb2 : b₂ ∈ hc.balls i)
    {d₁ d₂ : RatQ} (h1 : distToBall b₁ v = some d₁) (h2 : distToBall b₂ v = some d₂)
    (hle1 : d₁ ≤ RatQ.half) (hle2 : d₂ ≤ RatQ.half) : b₁ = b₂ := by
  rcases two_balls_same_color_dist hc i hb1 hb2 with rfl | hsep
  · rfl
  · exfalso
    have hgt := sep_distToBall_gt_one hsep h1 h2
    have hle := RatQ.le_trans (RatQ.add_le_add hle1 hle2) RatQ.add_half_half_le_one
    exact RatQ.not_le_of_lt hgt hle

/-- Midpoint-edge indicator `M_i` (`dist = 1/2` at both endpoints). -/
def Mbool {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) (i : Fin c) (u v : Fin n) : Bool :=
  (hc.balls i).any fun b =>
    BallOnEdge b u v &&
    match distToBall b u with
    | some du => RatQ.eqHalfb du
    | none => false

/-- Directed forest edge `F_i` (`u -> v` iff ball distance to `u` is strictly `< 1/2`). -/
def Fdir {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) (i : Fin c) (u v : Fin n) : Bool :=
  (hc.balls i).any fun b =>
    BallOnEdge b u v &&
    match distToBall b u with
    | some du => RatQ.ltb du RatQ.half
    | none => false

theorem ebool_decomp_M_Fdir {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) {u v : Fin n} (he : Ebool hc i u v = true) :
    (Mbool hc i u v || Fdir hc i u v) = true ∨ Fdir hc i v u = true := by
  rcases List.any_eq_true.mp he with ⟨b, hb_mem, hon⟩
  have ⟨du, hdu⟩ : ∃ du, distToBall b u = some du := by
    cases b with
    | vertex _ => simp [BallOnEdge] at hon
    | edge a b' _ hlt t _ _ =>
      dsimp [BallOnEdge] at hon
      rcases Bool.or_eq_true_iff.mp hon with h1 | h2
      · have hau : a = u := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
        subst hau; exact ⟨t, by simp [distToBall]⟩
      · have hbu : b' = u := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).2
        subst hbu
        have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt))
        exact ⟨RatQ.sub RatQ.one t, by simp [distToBall, hne]⟩
  rcases distToBall_eq_some_endpoints hon hdu with ⟨dv, hdv, hd⟩
  rcases RatQ.le_or_lt RatQ.half du with hhalf_le | hlt_half
  · rcases RatQ.le_or_lt du RatQ.half with hle_half | hgt_half
    · left; apply Bool.or_eq_true_iff.mpr; left
      apply List.any_eq_true.mpr
      refine ⟨b, hb_mem, ?_⟩
      simp only [hon, hdu, RatQ.eqHalfb_iff.mpr ⟨hhalf_le, hle_half⟩, Bool.and_self]
    · right
      have hdv_lt : dv < RatQ.half := by
        rcases hd with ⟨t, _, _, rfl, rfl⟩ | ⟨t, _, _, rfl, rfl⟩
        · exact RatQ.one_sub_lt_half_of_half_lt hgt_half
        · exact RatQ.one_sub_sub_self_lt_half hgt_half
      apply List.any_eq_true.mpr
      refine ⟨b, hb_mem, ?_⟩
      have hon_vu : BallOnEdge b v u = true := by
        cases b with
        | vertex _ => simp [BallOnEdge] at hon
        | edge a b' _ _ _ _ _ => dsimp [BallOnEdge] at hon ⊢; rw [Bool.or_comm]; exact hon
      simp only [hon_vu, hdv, RatQ.ltb_iff.mpr hdv_lt, Bool.and_self]
  · left; apply Bool.or_eq_true_iff.mpr; right
    apply List.any_eq_true.mpr
    refine ⟨b, hb_mem, ?_⟩
    simp only [hon, hdu, RatQ.ltb_iff.mpr hlt_half, Bool.and_self]

theorem countP_unique_le_one {α : Type} (p : α → Bool) (l : List α) (hnd : l.Nodup)
    (huniq : ∀ x y, x ∈ l → y ∈ l → p x = true → p y = true → x = y) :
    l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.countP_cons]
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
    have iha := ih hnd_as (fun x y hx hy => huniq x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))
    by_cases ha : p a = true
    · have hzero : as.countP p = 0 := by
        apply Classical.byContradiction
        intro hnz
        have hpos : 0 < as.countP p := Nat.pos_of_ne_zero hnz
        rcases exists_mem_of_countP_pos hpos with ⟨y, hy, hpy⟩
        have heq := huniq a y List.mem_cons_self (List.mem_cons_of_mem a hy) ha hpy
        exact hnot (heq ▸ hy)
      simp only [ha, ↓reduceIte, hzero]; omega
    · have haf := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact iha

theorem m_or_fdir_unique {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) (u w₁ w₂ : Fin n)
    (h1 : (Mbool hc i u w₁ || Fdir hc i u w₁) = true)
    (h2 : (Mbool hc i u w₂ || Fdir hc i u w₂) = true) : w₁ = w₂ := by
  have extract : ∀ {w}, (Mbool hc i u w || Fdir hc i u w) = true →
      ∃ b ∈ hc.balls i, BallOnEdge b u w = true ∧ ∃ d, distToBall b u = some d ∧ d ≤ RatQ.half := by
    intro w hw
    rcases Bool.or_eq_true_iff.mp hw with hm | hf
    · rcases List.any_eq_true.mp hm with ⟨b, hb_mem, hcond⟩
      rcases Bool.and_eq_true_iff.mp hcond with ⟨hon, hm2⟩
      cases hdu : distToBall b u with
      | none => simp [hdu] at hm2
      | some d =>
        rw [hdu] at hm2
        exact ⟨b, hb_mem, hon, d, hdu, (RatQ.eqHalfb_iff.mp hm2).2⟩
    · rcases List.any_eq_true.mp hf with ⟨b, hb_mem, hcond⟩
      rcases Bool.and_eq_true_iff.mp hcond with ⟨hon, hf2⟩
      cases hdu : distToBall b u with
      | none => simp [hdu] at hf2
      | some d =>
        rw [hdu] at hf2
        exact ⟨b, hb_mem, hon, d, hdu, RatQ.le_of_lt (RatQ.ltb_iff.mp hf2)⟩
  rcases extract h1 with ⟨b₁, hb1, hon1, d₁, hd1, hle1⟩
  rcases extract h2 with ⟨b₂, hb2, hon2, d₂, hd2, hle2⟩
  have heqb : b₁ = b₂ := unique_half_ball_at_vertex hc i u hb1 hb2 hd1 hd2 hle1 hle2
  subst heqb
  exact ballOnEdge_other_unique hon1 hon2

/-- Potential function `pot hc i v`: unique `≤ 1/2` ball distance at `v`, else `1/2`. -/
def potList {n : Nat} {G : SimpleGraph n} (l : List (BallPos G)) (v : Fin n) : RatQ :=
  match l with
  | [] => RatQ.half
  | b :: bs =>
    match distToBall b v with
    | some d => if RatQ.leb d RatQ.half then d else potList bs v
    | none => potList bs v

def pot {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) (i : Fin c) (v : Fin n) : RatQ :=
  potList (hc.balls i) v

theorem potList_le_half {n : Nat} {G : SimpleGraph n} (l : List (BallPos G)) (v : Fin n) :
    potList l v ≤ RatQ.half := by
  induction l with
  | nil => exact RatQ.le_refl RatQ.half
  | cons b bs ih =>
    dsimp [potList]
    cases h : distToBall b v with
    | none => exact ih
    | some d =>
      by_cases hleb : RatQ.leb d RatQ.half = true
      · simp only [hleb, ↓reduceIte]; exact RatQ.leb_iff.mp hleb
      · have hlebf := Bool.eq_false_iff.mpr hleb
        simp only [hlebf, Bool.false_eq_true, ↓reduceIte]; exact ih

theorem potList_eq_of_le_half {n : Nat} {G : SimpleGraph n}
    (l : List (BallPos G)) (hp : l.Pairwise (BallSep G)) (v : Fin n)
    {b : BallPos G} (hb : b ∈ l) {d : RatQ} (hd : distToBall b v = some d) (hle : d ≤ RatQ.half) :
    potList l v = d := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    cases hp with
    | cons hx_sep hxs_pw =>
      dsimp [potList]
      rcases List.mem_cons.mp hb with rfl | hb_xs
      · simp only [hd, RatQ.leb_iff.mpr hle, ↓reduceIte]
      · cases hx : distToBall x v with
        | none => exact ih hxs_pw hb_xs
        | some dx =>
          by_cases hle_x : RatQ.leb dx RatQ.half = true
          · exfalso
            have hsep := hx_sep b hb_xs
            have hgt := sep_distToBall_gt_one hsep hx hd
            have hsum := RatQ.le_trans (RatQ.add_le_add (RatQ.leb_iff.mp hle_x) hle) RatQ.add_half_half_le_one
            exact RatQ.not_le_of_lt hgt hsum
          · have hxf := Bool.eq_false_iff.mpr hle_x
            simp only [hxf, Bool.false_eq_true, ↓reduceIte]
            exact ih hxs_pw hb_xs

theorem potList_no_le_half_eq {n : Nat} {G : SimpleGraph n}
    (l : List (BallPos G)) (v : Fin n)
    (hnone : ∀ b ∈ l, ∀ d, distToBall b v = some d → RatQ.half < d) :
    potList l v = RatQ.half := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp [potList]
    have ih' := ih (fun b hb => hnone b (List.mem_cons_of_mem x hb))
    cases hx : distToBall x v with
    | none => exact ih'
    | some dx =>
      have hgt := hnone x List.mem_cons_self dx hx
      have hfalse : RatQ.leb dx RatQ.half = false :=
        Bool.eq_false_iff.mpr (fun h => RatQ.not_le_of_lt hgt (RatQ.leb_iff.mp h))
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ih'

theorem pot_lt_of_fdir {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) {u v : Fin n} (hf : Fdir hc i u v = true) :
    pot hc i u < pot hc i v := by
  rcases List.any_eq_true.mp hf with ⟨b, hb_mem, hcond⟩
  rcases Bool.and_eq_true_iff.mp hcond with ⟨hon, hf2⟩
  cases hdu : distToBall b u with
  | none => simp [hdu] at hf2
  | some du =>
    rw [hdu] at hf2
    have hdu_lt : du < RatQ.half := RatQ.ltb_iff.mp hf2
    have hpot_u : pot hc i u = du :=
      potList_eq_of_le_half (hc.balls i) (hc.sep i) u hb_mem hdu (RatQ.le_of_lt hdu_lt)
    rw [hpot_u]
    rcases distToBall_eq_some_endpoints hon hdu with ⟨dv, hdv, hrel⟩
    by_cases hex : ∃ b' ∈ hc.balls i, ∃ d', distToBall b' v = some d' ∧ d' ≤ RatQ.half
    · rcases hex with ⟨b', hb'_mem, d', hd', hle'⟩
      have hpot_v : pot hc i v = d' :=
        potList_eq_of_le_half (hc.balls i) (hc.sep i) v hb'_mem hd' hle'
      rw [hpot_v]
      have hdv_gt_half : RatQ.half < dv := by
        rcases hrel with ⟨t, _, _, hdt, rfl⟩ | ⟨t, _, _, hdt, rfl⟩
        · rw [hdt] at hdu_lt; rw [RatQ.lt_iff] at hdu_lt ⊢
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.half, RatQ.one, RatQ.ofInt, RatQ.mkQ] at hdu_lt ⊢
          push_cast at hdu_lt ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at hdu_lt ⊢; omega
        · rw [hdt] at hdu_lt; rw [RatQ.lt_iff] at hdu_lt ⊢
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.half, RatQ.one, RatQ.ofInt, RatQ.mkQ] at hdu_lt ⊢
          push_cast at hdu_lt ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at hdu_lt ⊢; omega
      have hne_b : b ≠ b' := by
        intro heq; subst heq; rw [hdv] at hd'; cases hd'
        exact RatQ.not_le_of_lt hdv_gt_half hle'
      have hsep : BallSep G b b' := by
        rcases two_balls_same_color_dist hc i hb_mem hb'_mem with heq | hs
        · exact absurd heq hne_b
        · exact hs
      have hgt1 := sep_distToBall_gt_one hsep hdv hd'
      rcases hrel with ⟨t, _, _, rfl, rfl⟩ | ⟨t, _, _, rfl, rfl⟩
      · exact RatQ.add_gt_one_sub_left hgt1
      · exact RatQ.sub_one_gt_of_add_gt_one hgt1
    · have hnone : ∀ b' ∈ hc.balls i, ∀ d', distToBall b' v = some d' → RatQ.half < d' := by
        intro b' hb' d' hd'
        rcases RatQ.le_or_lt d' RatQ.half with hle' | hgt'
        · exact absurd ⟨b', hb', d', hd', hle'⟩ hex
        · exact hgt'
      have hpot_v : pot hc i v = RatQ.half := potList_no_le_half_eq (hc.balls i) v hnone
      rw [hpot_v]
      exact hdu_lt

def maxByPot {n : Nat} (p : Fin n → RatQ) : List (Fin n) → Option (Fin n)
  | [] => none
  | [x] => some x
  | x :: xs =>
    match maxByPot p xs with
    | none => some x
    | some y => if RatQ.leb (p x) (p y) then some y else some x

theorem maxByPot_mem {n : Nat} (p : Fin n → RatQ) (l : List (Fin n)) {m : Fin n}
    (hm : maxByPot p l = some m) : m ∈ l := by
  induction l generalizing m with
  | nil => simp [maxByPot] at hm
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [maxByPot, Option.some.injEq] at hm
      exact hm ▸ List.mem_cons_self
    | cons z zs =>
      dsimp [maxByPot] at hm
      cases hrec : maxByPot p (z :: zs) with
      | none =>
        rw [hrec] at hm; simp only [Option.some.injEq] at hm
        exact hm ▸ List.mem_cons_self
      | some y =>
        rw [hrec] at hm
        by_cases hleb : RatQ.leb (p x) (p y) = true
        · simp only [hleb, ↓reduceIte, Option.some.injEq] at hm
          exact hm ▸ List.mem_cons_of_mem x (ih hrec)
        · have hf := Bool.eq_false_iff.mpr hleb
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
          exact hm ▸ List.mem_cons_self

theorem length_filter_eq_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons, List.countP_cons]
    by_cases h : p a = true
    · simp only [h, ↓reduceIte, List.length_cons, ih]
    · have hf := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]

theorem maxByPot_ne_none {n : Nat} (p : Fin n → RatQ) (l : List (Fin n)) (hne : l ≠ []) :
    maxByPot p l ≠ none := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    cases xs with
    | nil => simp [maxByPot]
    | cons z zs =>
      dsimp [maxByPot]
      cases h : maxByPot p (z :: zs) with
      | none => simp
      | some y => by_cases hleb : RatQ.leb (p x) (p y) = true <;> simp [hleb]

theorem maxByPot_le {n : Nat} (p : Fin n → RatQ) (l : List (Fin n)) {m : Fin n}
    (hm : maxByPot p l = some m) : ∀ x ∈ l, p x ≤ p m := by
  induction l generalizing m with
  | nil => simp [maxByPot] at hm
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [maxByPot, Option.some.injEq] at hm
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · rw [hm]; exact RatQ.le_refl _
      · simp at hnil
    | cons z zs =>
      dsimp [maxByPot] at hm
      cases hrec : maxByPot p (z :: zs) with
      | none => exact absurd hrec (maxByPot_ne_none p (z :: zs) (by simp))
      | some y =>
        rw [hrec] at hm
        have ihy := ih hrec
        by_cases hleb : RatQ.leb (p x) (p y) = true
        · simp only [hleb, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact RatQ.leb_iff.mp hleb
          · exact ihy u hu'
        · have hf := Bool.eq_false_iff.mpr hleb
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          intro u hu
          have hxy : p y < p x := by
            rcases RatQ.le_or_lt (p x) (p y) with hle | hlt
            · exact absurd (RatQ.leb_iff.mpr hle) hleb
            · exact hlt
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact RatQ.le_refl _
          · exact RatQ.le_trans (ihy u hu') (RatQ.le_of_lt hxy)

theorem maxByPot_some_of_ne_nil {n : Nat} (p : Fin n → RatQ) (l : List (Fin n))
    (hne : l ≠ []) : ∃ m, maxByPot p l = some m := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons z zs =>
      dsimp [maxByPot]
      cases h : maxByPot p (z :: zs) with
      | none => exact ⟨x, rfl⟩
      | some y => by_cases hleb : RatQ.leb (p x) (p y) = true <;> simp [hleb]

/-- Every induced subgraph on nonempty `S` has a vertex of degree `≤ 1` in `Ebool hc i`. -/
def ForestDeg1 {n : Nat} (E : Fin n → Fin n → Bool) : Prop :=
  ∀ S : Fin n → Bool, 0 < subsetCard S → ∃ u : Fin n, S u = true ∧ degOn E S u ≤ 1

theorem Ebool_forest_deg1 {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) : ForestDeg1 (Ebool hc i) := by
  intro S hS
  let L := (List.finRange n).filter S
  have hL_len : L.length = subsetCard S := length_filter_eq_countP S (List.finRange n)
  have hL_ne : L ≠ [] := by
    intro heq
    rw [heq] at hL_len
    simp at hL_len
    omega
  rcases maxByPot_some_of_ne_nil (pot hc i) L hL_ne with ⟨vmax, hvmax_eq⟩
  have hvmax_mem : vmax ∈ L := maxByPot_mem (pot hc i) L hvmax_eq
  have hvmax_S : S vmax = true := (List.mem_filter.mp hvmax_mem).2
  have hvmax_max : ∀ w : Fin n, S w = true → pot hc i w ≤ pot hc i vmax := by
    intro w hw
    exact maxByPot_le (pot hc i) L hvmax_eq w (List.mem_filter.mpr ⟨List.mem_finRange w, hw⟩)
  let outDeg := fun u : Fin n => (List.finRange n).countP (fun w => S w && Fdir hc i u w)
  let inDeg := fun u : Fin n => (List.finRange n).countP (fun w => S w && Fdir hc i w u)
  have hout_le_one : ∀ u : Fin n, outDeg u ≤ 1 := by
    intro u
    apply countP_unique_le_one _ _ (List.nodup_finRange n)
    intro w₁ w₂ _ _ h1 h2
    have hf1 := (Bool.and_eq_true_iff.mp h1).2
    have hf2 := (Bool.and_eq_true_iff.mp h2).2
    exact m_or_fdir_unique hc i u w₁ w₂ (by simp [hf1]) (by simp [hf2])
  have hvmax_out_zero : outDeg vmax = 0 := by
    apply Classical.byContradiction
    intro hnz
    have hpos : 0 < outDeg vmax := Nat.pos_of_ne_zero hnz
    rcases exists_mem_of_countP_pos hpos with ⟨w, _, hw⟩
    rcases Bool.and_eq_true_iff.mp hw with ⟨hwS, hfw⟩
    have hlt := pot_lt_of_fdir hc i hfw
    have hle := hvmax_max w hwS
    exact RatQ.not_le_of_lt hlt hle
  have hsum_eq :
      ((List.finRange n).map (fun u => if S u then inDeg u else 0)).sum =
      ((List.finRange n).map (fun u => if S u then outDeg u else 0)).sum :=
    sum_countP_in_eq_out (Fdir hc i) S
  have hsum_out_lt :
      ((List.finRange n).map (fun u => if S u then outDeg u else 0)).sum <
      ((List.finRange n).map (fun u => if S u then (1 : Nat) else 0)).sum := by
    refine sum_map_lt_of_le_of_lt (List.finRange n) _ _ ?_ (List.mem_finRange vmax) ?_
    · intro u _
      by_cases hu : S u = true
      · simp only [hu, ↓reduceIte]; exact hout_le_one u
      · have huf := Bool.eq_false_iff.mpr hu
        simp only [huf, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [hvmax_S, ↓reduceIte, hvmax_out_zero]; decide
  have hsum_in_lt :
      ((List.finRange n).map (fun u => if S u then inDeg u else 0)).sum <
      ((List.finRange n).map (fun u => if S u then (1 : Nat) else 0)).sum := by
    rw [hsum_eq]; exact hsum_out_lt
  have hex_in_zero : ∃ u ∈ List.finRange n, S u = true ∧ inDeg u = 0 := by
    apply Classical.byContradiction
    intro hnone
    have hge : ((List.finRange n).map (fun u => if S u then (1 : Nat) else 0)).sum ≤
               ((List.finRange n).map (fun u => if S u then inDeg u else 0)).sum := by
      apply sum_map_le_sum_map
      intro u hu
      by_cases huS : S u = true
      · simp only [huS, ↓reduceIte]
        apply Classical.byContradiction
        intro hlt1
        have hiz : inDeg u = 0 := by omega
        exact hnone ⟨u, hu, huS, hiz⟩
      · have huf := Bool.eq_false_iff.mpr huS
        simp only [huf, Bool.false_eq_true, ↓reduceIte]; omega
    omega
  rcases hex_in_zero with ⟨u, _, huS, hu_in_zero⟩
  refine ⟨u, huS, ?_⟩
  have hdeg_le : degOn (Ebool hc i) S u ≤
      (List.finRange n).countP (fun w => S w && (Mbool hc i u w || Fdir hc i u w)) + inDeg u := by
    have hsplit : degOn (Ebool hc i) S u ≤
        (List.finRange n).countP (fun w => (S w && (Mbool hc i u w || Fdir hc i u w)) || (S w && Fdir hc i w u)) := by
      apply countP_mono
      intro w hw
      rcases Bool.and_eq_true_iff.mp hw with ⟨hwS, he⟩
      rcases ebool_decomp_M_Fdir hc i he with hmf | hfi
      · apply Bool.or_eq_true_iff.mpr; left; simp [hwS, hmf]
      · apply Bool.or_eq_true_iff.mpr; right; simp [hwS, hfi]
    exact Nat.le_trans hsplit (countP_or_le _ _ (List.finRange n))
  have hmf_le_one : (List.finRange n).countP (fun w => S w && (Mbool hc i u w || Fdir hc i u w)) ≤ 1 := by
    apply countP_unique_le_one _ _ (List.nodup_finRange n)
    intro w₁ w₂ _ _ h1 h2
    exact m_or_fdir_unique hc i u w₁ w₂ (Bool.and_eq_true_iff.mp h1).2 (Bool.and_eq_true_iff.mp h2).2
  omega

/-- Forest edge bound: any `ForestDeg1` graph on `S` has at most `|S| - 1` edges. -/
theorem forest_edge_bound {n : Nat} {E : Fin n → Fin n → Bool}
    (hE_symm : ∀ u v, E u v = E v u) (hE_irrefl : ∀ v, E v v = false) (hf : ForestDeg1 E) :
    ∀ k : Nat, ∀ S : Fin n → Bool, subsetCard S = k → 0 < k → edgeCountOn E S ≤ k - 1 := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro S hS_card _
    have hpos : 0 < subsetCard S := by rw [hS_card]; omega
    rcases hf S hpos with ⟨u, huS, hudeg⟩
    let S' : Fin n → Bool := fun x => if x == u then false else S x
    have hcard' : subsetCard S' = m := by
      have hc := countP_erase_mem S u huS
      dsimp [subsetCard, S'] at hS_card hc ⊢
      omega
    have he_eq := edgeCountOn_erase E hE_symm hE_irrefl S u huS
    cases m with
    | zero =>
      have h0 : edgeCountOn E S' = 0 := by
        dsimp [edgeCountOn]
        have hnone : ∀ x : Fin n, S' x = false := by
          intro x
          apply Classical.byContradiction
          intro hxt
          have hxt' : S' x = true := bool_true_of_ne_false hxt
          have hp := countP_pos_of_mem (List.mem_finRange x) hxt'
          dsimp [subsetCard] at hcard'; omega
        have hz : ((List.finRange n).map (fun x =>
            if S' x = true then (List.finRange n).countP (fun v => S' v && decide (x.val < v.val) && E x v) else 0)).sum =
            ((List.finRange n).map (fun _ => (0 : Nat))).sum :=
          congrArg List.sum (List.map_congr_left (fun x _ => by simp [hnone x]))
        rw [hz, sum_map_zero]
      have hdeg0 : degOn E S u = 0 := by
        dsimp [degOn]
        have hS'_false : ∀ x, S' x = false := by
          intro x
          apply Classical.byContradiction
          intro hxt
          have hxt' : S' x = true := bool_true_of_ne_false hxt
          have hp := countP_pos_of_mem (List.mem_finRange x) hxt'
          dsimp [subsetCard] at hcard'; omega
        apply Classical.byContradiction
        intro hnz
        rcases exists_mem_of_countP_pos (Nat.pos_of_ne_zero hnz) with ⟨v, _, hv⟩
        rcases Bool.and_eq_true_iff.mp hv with ⟨hvS, huv⟩
        have hne : v ≠ u := by intro heq; subst heq; rw [hE_irrefl] at huv; simp at huv
        have hvf : (v == u) = false := beq_false_of_ne hne
        have hsv' : S' v = true := by dsimp [S']; simp [hvf, hvS]
        rw [hS'_false v] at hsv'; simp at hsv'
      change edgeCountOn E S = edgeCountOn E S' + degOn E S u at he_eq
      omega
    | succ m' =>
      have ih' := ih S' hcard' (by omega)
      change edgeCountOn E S = edgeCountOn E S' + degOn E S u at he_eq
      omega

/-- Every `ForestDeg1` graph is properly 2-colourable on any vertex subset `S`. -/
theorem exists_mem_not_mem_of_lt_length {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd : l₁.Nodup) (hlt : l₂.length < l₁.length) :
    ∃ x ∈ l₁, x ∉ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp at hlt
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_as⟩
    by_cases ha : a ∈ l₂
    · have hlen_erase : (l₂.erase a).length < as.length := by
        have h1 : (l₂.erase a).length + 1 = l₂.length := by
          have := List.length_erase_of_mem ha
          have hpos : 0 < l₂.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons] at hlt
        omega
      rcases ih (l₂.erase a) hnd_as hlen_erase with ⟨x, hx_as, hx_not⟩
      refine ⟨x, List.mem_cons_of_mem a hx_as, fun hxin => ?_⟩
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx_as)
      exact hx_not ((List.mem_erase_of_ne hne).mpr hxin)
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- Degeneracy upper bound `d` on induced subgraphs. -/
def DegenLe {n : Nat} (E : Fin n → Fin n → Bool) (d : Nat) : Prop :=
  ∀ S : Fin n → Bool, 0 < subsetCard S → ∃ u : Fin n, S u = true ∧ degOn E S u ≤ d

theorem degeneracy_coloring_on {n : Nat} {E : Fin n → Fin n → Bool}
    (hE_symm : ∀ u v, E u v = E v u) (hE_irrefl : ∀ v, E v v = false)
    (d : Nat) (hd : DegenLe E d) :
    ∀ k : Nat, ∀ S : Fin n → Bool, subsetCard S = k →
      ∃ f : Fin n → Fin (d + 1), ∀ u v, S u = true → S v = true → E u v = true → f u ≠ f v := by
  intro k
  induction k with
  | zero =>
    intro S hcard
    refine ⟨fun _ => ⟨0, Nat.succ_pos d⟩, fun u _ huS _ _ => ?_⟩
    have := countP_pos_of_mem (List.mem_finRange u) huS
    dsimp [subsetCard] at hcard; omega
  | succ m ih =>
    intro S hcard
    rcases hd S (by rw [hcard]; omega) with ⟨u, huS, hudeg⟩
    let S' : Fin n → Bool := fun x => if x == u then false else S x
    have hcard' : subsetCard S' = m := by
      have hc := countP_erase_mem S u huS
      dsimp [subsetCard, S'] at hcard hc ⊢; omega
    rcases ih S' hcard' with ⟨f', hf'⟩
    let nbrs := (List.finRange n).filter (fun w => S w && E u w)
    let usedCols := nbrs.map f'
    have hused_len : usedCols.length ≤ d := by
      have hlen1 : usedCols.length = nbrs.length := List.length_map _
      have hlen2 : nbrs.length = degOn E S u := length_filter_eq_countP _ _
      omega
    have hlt_len : usedCols.length < (List.finRange (d + 1)).length := by
      rw [List.length_finRange]; omega
    rcases exists_mem_not_mem_of_lt_length (List.finRange (d + 1)) usedCols
        (List.nodup_finRange (d + 1)) hlt_len with ⟨cu, _, hcu_not⟩
    let f : Fin n → Fin (d + 1) := fun x => if x == u then cu else f' x
    refine ⟨f, fun x y hx hy he => ?_⟩
    by_cases hxu : x = u
    · subst hxu
      have hyne : y ≠ x := by intro heq; subst heq; rw [hE_irrefl] at he; simp at he
      have hxf : f x = cu := by dsimp [f]; simp
      have hyf : f y = f' y := by dsimp [f]; simp [beq_false_of_ne hyne]
      rw [hxf, hyf]
      intro heq
      apply hcu_not
      apply List.mem_map.mpr
      refine ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hy, he]⟩, heq.symm⟩
    · by_cases hyu : y = u
      · subst hyu
        have hxf : f x = f' x := by dsimp [f]; simp [beq_false_of_ne hxu]
        have hyf : f y = cu := by dsimp [f]; simp
        rw [hxf, hyf]
        intro heq
        apply hcu_not
        apply List.mem_map.mpr
        have he' : E y x = true := by rw [hE_symm]; exact he
        refine ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hx, he']⟩, heq⟩
      · have hxf : f x = f' x := by dsimp [f]; simp [beq_false_of_ne hxu]
        have hyf : f y = f' y := by dsimp [f]; simp [beq_false_of_ne hyu]
        have hxS' : S' x = true := by dsimp [S']; simp [beq_false_of_ne hxu, hx]
        have hyS' : S' y = true := by dsimp [S']; simp [beq_false_of_ne hyu, hy]
        rw [hxf, hyf]
        exact hf' x y hxS' hyS' he

/-- Every `ForestDeg1` graph is properly 2-colourable on `Fin n`. -/
theorem forest_two_colorable {n : Nat} {E : Fin n → Fin n → Bool}
    (hE_symm : ∀ u v, E u v = E v u) (hE_irrefl : ∀ v, E v v = false) (hf : ForestDeg1 E) :
    ∃ f : Fin n → Bool, ∀ u v, E u v = true → f u ≠ f v := by
  rcases degeneracy_coloring_on hE_symm hE_irrefl 1 hf n (fun _ => true)
      (by simp [subsetCard]) with ⟨f, hf_prop⟩
  refine ⟨fun v => decide ((f v).val = 1), fun u v he hbeq => ?_⟩
  have hne := hf_prop u v rfl rfl he
  apply hne
  apply Fin.ext
  have hu := (f u).isLt
  have hv := (f v).isLt
  have hbu : decide ((f u).val = 1) = decide ((f v).val = 1) := hbeq
  by_cases h1 : (f u).val = 1
  · have h2 : (f v).val = 1 := of_decide_eq_true (hbu ▸ decide_eq_true h1)
    omega
  · have h2 : (f v).val ≠ 1 := fun h => h1 (of_decide_eq_true (hbu.symm ▸ decide_eq_true h))
    omega

theorem sum_degOn_eq_two_mul_edgeCountOn {n : Nat} (E : Fin n → Fin n → Bool)
    (hE_symm : ∀ u v, E u v = E v u) (hE_irrefl : ∀ v, E v v = false)
    (S : Fin n → Bool) :
    ((List.finRange n).map (fun u => if S u then degOn E S u else 0)).sum = 2 * edgeCountOn E S := by
  let g : Fin n → Fin n → Nat := fun u v =>
    if S u && S v && decide (u.val < v.val) && E u v then 1 else 0
  have hlt_eq : edgeCountOn E S =
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => g u v)).sum)).sum := by
    dsimp [edgeCountOn]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    by_cases hu : S u = true
    · simp only [hu, ↓reduceIte]
      rw [← sum_map_ite_one (List.finRange n)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _; dsimp [g]; simp [hu, Bool.and_assoc]
    · have huf := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte]
      rw [← sum_map_zero (List.finRange n)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _; dsimp [g]; simp [huf]
  have hgt_eq : edgeCountOn E S =
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => g v u)).sum)).sum := by
    rw [hlt_eq, sum_map_swap]
  have hdeg_split : ∀ u : Fin n,
      (if S u then degOn E S u else 0) =
      ((List.finRange n).map (fun v => g u v + g v u)).sum := by
    intro u
    by_cases hu : S u = true
    · simp only [hu, ↓reduceIte, degOn]
      rw [← sum_map_ite_one (List.finRange n)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      dsimp [g]
      by_cases hv : S v = true
      · by_cases he : E u v = true
        · have he' : E v u = true := by rw [hE_symm]; exact he
          have hne : u.val ≠ v.val := by
            intro hval
            have : u = v := Fin.ext hval
            subst this; rw [hE_irrefl] at he; simp at he
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hf : decide (v.val < u.val) = false := decide_eq_false (by omega)
            simp [hu, hv, he, he', hlt, hf]
          · have hf : decide (u.val < v.val) = false := decide_eq_false (by omega)
            simp [hu, hv, he, he', hgt, hf]
        · have hef := Bool.eq_false_iff.mpr he
          have hef' : E v u = false := by rw [hE_symm]; exact hef
          simp [hu, hv, hef, hef']
      · have hvf := Bool.eq_false_iff.mpr hv
        simp [hu, hvf]
    · have huf := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte]
      rw [← sum_map_zero (List.finRange n)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _; dsimp [g]; simp [huf]
  calc ((List.finRange n).map (fun u => if S u then degOn E S u else 0)).sum
      = ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => g u v + g v u)).sum)).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro u _; exact hdeg_split u
    _ = ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => g u v)).sum +
                                          ((List.finRange n).map (fun v => g v u)).sum)).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro u _
          exact sum_map_add (List.finRange n) (fun v => g u v) (fun v => g v u)
    _ = ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => g u v)).sum)).sum +
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => g v u)).sum)).sum := by
          exact sum_map_add (List.finRange n) _ _
    _ = edgeCountOn E S + edgeCountOn E S := by rw [← hlt_eq, ← hgt_eq]
    _ = 2 * edgeCountOn E S := by omega

theorem union_forests_degen {n c : Nat} (hc : 1 ≤ c) (F : Fin c → Fin n → Fin n → Bool)
    (hSymm : ∀ i u v, F i u v = F i v u) (hIrrefl : ∀ i v, F i v v = false)
    (hForest : ∀ i, ForestDeg1 (F i))
    (E : Fin n → Fin n → Bool) (_hE_symm : ∀ u v, E u v = E v u)
    (hE_sub : ∀ u v, E u v = true → ∃ i : Fin c, F i u v = true) :
    DegenLe E (2 * c - 1) := by
  intro S hS
  have hsum_deg_le :
      ((List.finRange n).map (fun u => if S u then degOn E S u else 0)).sum ≤
      ((List.finRange c).map (fun i =>
        ((List.finRange n).map (fun u => if S u then degOn (F i) S u else 0)).sum)).sum := by
    rw [sum_map_swap (List.finRange c) (List.finRange n)]
    apply sum_map_le_sum_map
    intro u _
    by_cases hu : S u = true
    · simp only [hu, ↓reduceIte, degOn]
      have hsub_u : (List.finRange n).countP (fun v => S v && E u v) ≤
          ((List.finRange c).map (fun i => (List.finRange n).countP (fun v => S v && F i u v))).sum := by
        clear hS
        induction List.finRange n with
        | nil => simp
        | cons v vs ihv =>
          rw [List.countP_cons]
          have ihv' := ihv
          by_cases hve : (S v && E u v) = true
          · rcases Bool.and_eq_true_iff.mp hve with ⟨hvS, heuv⟩
            rcases hE_sub u v heuv with ⟨i0, hi0⟩
            have h1 : 1 ≤ ((List.finRange c).map (fun i =>
                if (S v && F i u v) = true then 1 else 0)).sum := by
              have hcpos := sum_map_unique (List.finRange c) (List.nodup_finRange c) i0 (List.mem_finRange i0) 1
              have hle := sum_map_le_sum_map (List.finRange c)
                (fun i => if (i == i0) = true then 1 else 0)
                (fun i => if (S v && F i u v) = true then 1 else 0)
                (fun i _ => by
                  by_cases heq : i = i0
                  · subst heq; simp [hvS, hi0]
                  · simp [beq_false_of_ne heq])
              rw [hcpos] at hle; exact hle
            have hstep : ((List.finRange c).map (fun i =>
                (v :: vs).countP (fun x => S x && F i u x))).sum =
                ((List.finRange c).map (fun i =>
                  vs.countP (fun x => S x && F i u x))).sum +
                ((List.finRange c).map (fun i =>
                  if (S v && F i u v) = true then 1 else 0)).sum := by
              rw [← sum_map_add]
              apply congrArg List.sum; apply List.map_congr_left
              intro i _; exact List.countP_cons
            simp only [hve, ↓reduceIte]; omega
          · have hvef := Bool.eq_false_iff.mpr hve
            have hstep : ((List.finRange c).map (fun i =>
                (v :: vs).countP (fun x => S x && F i u x))).sum ≥
                ((List.finRange c).map (fun i =>
                  vs.countP (fun x => S x && F i u x))).sum := by
              apply sum_map_le_sum_map
              intro i _; rw [List.countP_cons]; omega
            simp only [hvef, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      exact hsub_u
    · have huf := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte]
      omega
  have hforest_sum_bound :
      ((List.finRange c).map (fun i =>
        ((List.finRange n).map (fun u => if S u then degOn (F i) S u else 0)).sum)).sum ≤
      c * (2 * (subsetCard S - 1)) := by
    have hle_const : ∀ i ∈ List.finRange c,
        ((List.finRange n).map (fun u => if S u then degOn (F i) S u else 0)).sum ≤ 2 * (subsetCard S - 1) := by
      intro i _
      rw [sum_degOn_eq_two_mul_edgeCountOn (F i) (hSymm i) (hIrrefl i) S]
      have hfe := forest_edge_bound (hSymm i) (hIrrefl i) (hForest i) (subsetCard S) S rfl hS
      omega
    have h1 := sum_map_le_sum_map (List.finRange c) _ (fun _ => 2 * (subsetCard S - 1)) hle_const
    rw [sum_map_const, List.length_finRange] at h1
    exact h1
  have hcard_pos : 1 ≤ subsetCard S := hS
  have hstrict :
      ((List.finRange n).map (fun u => if S u then degOn E S u else 0)).sum <
      ((List.finRange n).map (fun u => if S u then (2 * c) else 0)).sum := by
    have hsum_2c : ((List.finRange n).map (fun u => if S u then (2 * c) else 0)).sum =
        (2 * c) * subsetCard S := by
      clear hsum_deg_le hforest_sum_bound hS hcard_pos
      dsimp [subsetCard]
      induction (List.finRange n) with
      | nil => simp
      | cons u us ihu =>
        rw [List.map_cons, List.sum_cons, List.countP_cons]
        by_cases hu : S u = true
        · simp only [hu, ↓reduceIte]; rw [ihu, Nat.mul_succ]; omega
        · have huf := Bool.eq_false_iff.mpr hu
          simp only [huf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [ihu, Nat.zero_add]
    have hmul_lt : c * (2 * (subsetCard S - 1)) < (2 * c) * subsetCard S := by
      have : c * (2 * (subsetCard S - 1)) + 2 * c = (2 * c) * subsetCard S := by
        cases hsub : subsetCard S with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_sub_one, Nat.mul_succ]
          have e1 : c * (2 * m) = (2 * c) * m := by ac_rfl
          rw [e1]
      omega
    omega
  apply Classical.byContradiction
  intro hnone
  have hge : ((List.finRange n).map (fun u => if S u then (2 * c) else 0)).sum ≤
             ((List.finRange n).map (fun u => if S u then degOn E S u else 0)).sum := by
    apply sum_map_le_sum_map
    intro u _
    by_cases hu : S u = true
    · simp only [hu, ↓reduceIte]
      apply Classical.byContradiction
      intro hlt2c
      have hle2c : degOn E S u ≤ 2 * c - 1 := by omega
      exact hnone ⟨u, hu, hle2c⟩
    · have huf := Bool.eq_false_iff.mpr hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte]; omega
  omega

theorem union_forests_2c_colorable {n c : Nat} (hc : 1 ≤ c) (F : Fin c → Fin n → Fin n → Bool)
    (hSymm : ∀ i u v, F i u v = F i v u) (hIrrefl : ∀ i v, F i v v = false)
    (hForest : ∀ i, ForestDeg1 (F i))
    (E : Fin n → Fin n → Bool) (hE_symm : ∀ u v, E u v = E v u) (hE_irrefl : ∀ v, E v v = false)
    (hE_sub : ∀ u v, E u v = true → ∃ i : Fin c, F i u v = true) :
    ∃ f : Fin n → Fin (2 * c), ∀ u v, E u v = true → f u ≠ f v := by
  have hdegen := union_forests_degen hc F hSymm hIrrefl hForest E hE_symm hE_sub
  rcases degeneracy_coloring_on hE_symm hE_irrefl (2 * c - 1) hdegen n (fun _ => true)
      (by simp [subsetCard]) with ⟨f, hf⟩
  have heq : 2 * c - 1 + 1 = 2 * c := by omega
  refine ⟨fun v => Fin.cast heq (f v), fun u v he hcast => ?_⟩
  have hval : (Fin.cast heq (f u)).val = (Fin.cast heq (f v)).val := congrArg Fin.val hcast
  simp only [Fin.val_cast] at hval
  exact hf u v rfl rfl he (Fin.ext hval)

theorem nodup_filterMap {α β : Type} (f : α → Option β) (l : List α)
    (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) (hnd : l.Nodup) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
    have ih' := ih hnd_as
    dsimp [List.filterMap]
    cases ha : f a with
    | none => exact ih'
    | some b =>
      apply List.nodup_cons.mpr
      refine ⟨fun hb => ?_, ih'⟩
      rcases List.mem_filterMap.mp hb with ⟨a', ha', hfa'⟩
      exact hnot ((hinj a a' b ha hfa') ▸ ha')

theorem nodup_flatMap {α β : Type} (f : α → List β) (l : List α)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂)
    (hnd_l : l.Nodup) (hnd_f : ∀ a ∈ l, (f a).Nodup) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd_l with ⟨hnot, hnd_as⟩
    have ih' := ih
      (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      hnd_as (fun x hx => hnd_f x (List.mem_cons_of_mem a hx))
    change (f a ++ List.flatMap f as).Nodup
    rw [List.nodup_append]
    refine ⟨hnd_f a List.mem_cons_self, ih', fun b hb1 b' hb2 heq => ?_⟩
    subst heq
    rcases List.mem_flatMap.mp hb2 with ⟨a', ha', hb2'⟩
    have haeq := hdisj a List.mem_cons_self a' (List.mem_cons_of_mem a ha') b hb1 hb2'
    exact hnot (haeq ▸ ha')

theorem find?_some_prop {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : l.find? p = some x) : p x = true ∧ x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    dsimp [List.find?] at h
    by_cases ha : p a = true
    · simp only [ha, Option.some.injEq] at h
      subst h; exact ⟨ha, List.mem_cons_self⟩
    · have haf := Bool.eq_false_iff.mpr ha
      simp only [haf] at h
      rcases ih h with ⟨hpx, hx⟩
      exact ⟨hpx, List.mem_cons_of_mem a hx⟩

/-! ## Section 7: Theorem 1A (Exact `c = 1` Characterization) -/

theorem one_color_deg_le_one {n : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G 1) :
    ∀ v : Fin n, deg G v ≤ 1 := by
  intro v
  apply countP_unique_le_one (fun u => G.adj v u) (List.finRange n) (List.nodup_finRange n)
  intro u₁ u₂ _ _ hadj1 hadj2
  apply Classical.byContradiction
  intro hne12
  have hv_not_vbool : Vbool hc 0 v = false := by
    apply Classical.byContradiction
    intro hvt
    have hvt' : Vbool hc 0 v = true := bool_true_of_ne_false hvt
    rcases edge_coverage_decomp hc hadj1 with ⟨i, hi⟩ | ⟨⟨_, _⟩, ⟨j, hj⟩⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact Vbool_disjoint_Ebool hc 0 hvt' hi
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      have hadj_false := Vbool_indep hc 0 hvt' hj
      rw [hadj_false] at hadj1; simp at hadj1
  have hu2_not_vbool : Vbool hc 0 u₂ = false := by
    apply Classical.byContradiction
    intro hut
    have hut' : Vbool hc 0 u₂ = true := bool_true_of_ne_false hut
    rcases edge_coverage_decomp hc hadj2 with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨_, _⟩⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rw [Ebool_symm] at hi
      exact Vbool_disjoint_Ebool hc 0 hut' hi
    · have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rw [hi] at hv_not_vbool; simp at hv_not_vbool
  have he2 : Ebool hc 0 v u₂ = true := by
    rcases edge_coverage_decomp hc hadj2 with ⟨i, hi⟩ | ⟨⟨i, hi⟩, _⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      exact hi0 ▸ hi
    · have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi; rw [hi] at hv_not_vbool; simp at hv_not_vbool
  have hex_b0 : ∃ b₀ ∈ hc.balls 0, ∃ d₀, distToBall b₀ v = some d₀ ∧ d₀ ≤ RatQ.half := by
    have hlt_or_gt : v.val < u₁.val ∨ u₁.val < v.val := by
      have hnev : v ≠ u₁ := fun heq => by subst heq; rw [G.irrefl] at hadj1; simp at hadj1
      have : v.val ≠ u₁.val := fun h => hnev (Fin.ext h)
      omega
    rcases hlt_or_gt with hlt | hgt
    · rcases hc.cover v u₁ hadj1 hlt RatQ.zero (RatQ.le_refl _) RatQ.zero_le_one with ⟨i, b₀, hb₀_mem, hb₀_cov⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      cases b₀ with
      | vertex w =>
        rcases hb₀_cov with ⟨rfl, _⟩ | ⟨rfl, hsub⟩
        · have hv0 : Vbool hc 0 w = true := List.any_eq_true.mpr ⟨_, hb₀_mem, by simp⟩
          rw [hv0] at hv_not_vbool; simp at hv_not_vbool
        · exfalso
          rw [RatQ.le_iff] at hsub
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at hsub
          omega
      | edge a b' hadj_ab hlt_ab t ht0 ht1 =>
        refine ⟨_, hb₀_mem, ?_⟩
        dsimp [BallCoversPoint] at hb₀_cov
        rcases hb₀_cov with ⟨rfl, rfl, _, h4⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h3⟩ | ⟨rfl, _, h4⟩ | ⟨rfl, _, h5⟩
        · refine ⟨t, by simp [distToBall], ?_⟩
          rw [RatQ.le_iff] at h4 ⊢
          dsimp [RatQ.add, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at h4 ⊢
          push_cast at h4 ⊢; simp only [Int.one_mul] at h4 ⊢; omega
        · refine ⟨t, by simp [distToBall], ?_⟩
          rw [RatQ.le_iff] at h2 ⊢
          dsimp [RatQ.add, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at h2 ⊢
          push_cast at h2 ⊢; simp only [Int.one_mul, Int.mul_one, Int.zero_mul, Int.add_zero] at h2 ⊢; omega
        · have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          refine ⟨RatQ.sub RatQ.one t, by simp [distToBall, hne], ?_⟩
          rw [RatQ.le_iff] at h3 ⊢
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at h3 ⊢
          push_cast at h3 ⊢; simp only [Int.one_mul, Int.mul_one, Int.zero_mul, Int.add_mul, Int.neg_mul, Int.add_zero] at h3 ⊢; omega
        · exfalso
          rw [RatQ.lt_iff] at ht0; rw [RatQ.le_iff] at h4
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at ht0 h4
          push_cast at ht0 h4; simp only [Int.one_mul, Int.mul_one, Int.zero_mul, Int.add_mul] at ht0 h4; omega
        · exfalso
          rw [RatQ.lt_iff] at ht1; rw [RatQ.le_iff] at h5
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at ht1 h5
          push_cast at ht1 h5; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at ht1 h5; omega
    · have hadj1' : G.adj u₁ v = true := by rw [G.symm]; exact hadj1
      rcases hc.cover u₁ v hadj1' hgt RatQ.one RatQ.zero_le_one (RatQ.le_refl _) with ⟨i, b₀, hb₀_mem, hb₀_cov⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      cases b₀ with
      | vertex w =>
        rcases hb₀_cov with ⟨rfl, hsub⟩ | ⟨rfl, _⟩
        · exfalso
          rw [RatQ.le_iff] at hsub
          dsimp [RatQ.one, RatQ.half, RatQ.ofInt, RatQ.mkQ] at hsub; omega
        · have hv0 : Vbool hc 0 w = true := List.any_eq_true.mpr ⟨_, hb₀_mem, by simp⟩
          rw [hv0] at hv_not_vbool; simp at hv_not_vbool
      | edge a b' hadj_ab hlt_ab t ht0 ht1 =>
        refine ⟨_, hb₀_mem, ?_⟩
        dsimp [BallCoversPoint] at hb₀_cov
        rcases hb₀_cov with ⟨rfl, rfl, h3, _⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h3⟩ | ⟨rfl, _, h4⟩ | ⟨rfl, _, h5⟩
        · have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          refine ⟨RatQ.sub RatQ.one t, by simp [distToBall, hne], ?_⟩
          rw [RatQ.le_iff] at h3 ⊢
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.half, RatQ.ofInt, RatQ.mkQ] at h3 ⊢
          push_cast at h3 ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at h3 ⊢; omega
        · exfalso
          rw [RatQ.lt_iff] at ht0; rw [RatQ.le_iff] at h2
          dsimp [RatQ.add, RatQ.one, RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ] at ht0 h2
          push_cast at ht0 h2; simp only [Int.one_mul, Int.mul_one, Int.add_mul] at ht0 h2; omega
        · exfalso
          rw [RatQ.lt_iff] at ht1; rw [RatQ.le_iff] at h3
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.half, RatQ.ofInt, RatQ.mkQ] at ht1 h3
          push_cast at ht1 h3; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at ht1 h3; omega
        · refine ⟨t, by simp [distToBall], ?_⟩
          rw [RatQ.le_iff] at h4 ⊢
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.half, RatQ.ofInt, RatQ.mkQ] at h4 ⊢
          push_cast at h4 ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul] at h4 ⊢; omega
        · have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          refine ⟨RatQ.sub RatQ.one t, by simp [distToBall, hne], ?_⟩
          rw [RatQ.le_iff] at h5 ⊢
          dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.half, RatQ.ofInt, RatQ.mkQ] at h5 ⊢
          push_cast at h5 ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at h5 ⊢; omega
  rcases hex_b0 with ⟨b₀, hb₀_mem, d₀, hd₀, hd₀_le⟩
  have he1 : Ebool hc 0 v u₁ = true := by
    rcases edge_coverage_decomp hc hadj1 with ⟨i, hi⟩ | ⟨⟨i, hi⟩, _⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      exact hi0 ▸ hi
    · have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0] at hi; rw [hi] at hv_not_vbool; simp at hv_not_vbool
  rcases List.any_eq_true.mp he1 with ⟨b₁, hb₁_mem, hon1⟩
  rcases List.any_eq_true.mp he2 with ⟨b₂, hb₂_mem, hon2⟩
  have hne_b12 : b₁ ≠ b₂ := by
    intro heq; subst heq
    exact hne12 (ballOnEdge_other_unique hon1 hon2)
  have gap_contradiction : ∀ {w : Fin n} (hadjw : G.adj v w = true) (hw_nb : Vbool hc 0 w = false)
      (bw : BallPos G) (hbw_mem : bw ∈ hc.balls 0) (honw : BallOnEdge bw v w = true) (hne_b : b₀ ≠ bw), False := by
    intro w hadjw hw_nb bw hbw_mem honw hne_b
    have ⟨dw, hdw, dw_lt1⟩ : ∃ dw, distToBall bw v = some dw ∧ dw < RatQ.one := by
      cases bw with
      | vertex _ => simp [BallOnEdge] at honw
      | edge a b' _ hltw t ht0 ht1 =>
        dsimp [BallOnEdge] at honw
        rcases Bool.or_eq_true_iff.mp honw with h1 | h2
        · have hav := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
          subst hav; exact ⟨t, by simp [distToBall], ht1⟩
        · have hbv := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).2
          subst hbv
          have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hltw))
          exact ⟨RatQ.sub RatQ.one t, by simp [distToBall, hne], RatQ.one_sub_lt_one ht0⟩
    have hsep0w : BallSep G b₀ bw := by
      rcases two_balls_same_color_dist hc 0 hb₀_mem hbw_mem with heq | hs
      · exact absurd heq hne_b
      · exact hs
    have hgt1 := sep_distToBall_gt_one hsep0w hd₀ hdw
    let p_lo := RatQ.sub RatQ.half d₀
    let p_hi := RatQ.sub dw RatQ.half
    have hplo_nn : RatQ.zero ≤ p_lo := RatQ.zero_le_sub_of_le hd₀_le
    have hplo_lt_phi : p_lo < p_hi := RatQ.sub_half_sub_lt_sub_half hgt1
    have hphi_lt1 : p_hi < RatQ.one := RatQ.sub_half_lt_one_of_lt_one dw_lt1
    let xp := RatQ.mid p_lo p_hi
    have hlo_xp : p_lo < xp := RatQ.lt_mid_left hplo_lt_phi
    have hxp_hi : xp < p_hi := RatQ.mid_lt_right hplo_lt_phi
    have hxp_ge0 : RatQ.zero ≤ xp := RatQ.le_of_lt (RatQ.lt_of_le_of_lt hplo_nn hlo_xp)
    have hxp_le1 : xp ≤ RatQ.one := RatQ.le_of_lt (RatQ.lt_trans hxp_hi hphi_lt1)
    rcases distToBall_eq_some_endpoints honw hdw with ⟨dw_w, hdw_w, hdw_rel⟩
    have hsep_v_check : ∀ (bx : BallPos G) (hbx_mem : bx ∈ hc.balls 0) {d : RatQ},
        distToBall bx v = some d → RatQ.half < RatQ.add d xp := by
      intro bx hbx_mem d hdx
      by_cases hbx0 : bx = b₀
      · subst hbx0; rw [hd₀] at hdx; cases hdx
        exact RatQ.add_pos_sub_half_gt_half hlo_xp
      · have hsep0x : BallSep G b₀ bx := by
          rcases two_balls_same_color_dist hc 0 hb₀_mem hbx_mem with heq | hs
          · exact absurd heq (Ne.symm hbx0)
          · exact hs
        exact RatQ.add_gt_half_of_one_sub_le (sep_distToBall_gt_one hsep0x hd₀ hdx) hlo_xp hd₀_le
    have hsep_w_check : ∀ (bx : BallPos G) (hbx_mem : bx ∈ hc.balls 0) {d : RatQ},
        distToBall bx w = some d → bx ≠ bw → RatQ.half < RatQ.add d (RatQ.sub RatQ.one xp) := by
      intro bx hbx_mem d hdx hne_bw
      have hsepwx : BallSep G bw bx := by
        rcases two_balls_same_color_dist hc 0 hbw_mem hbx_mem with heq | hs
        · exact absurd heq hne_bw.symm
        · exact hs
      have h1 := sep_distToBall_gt_one hsepwx hdw_w hdx
      rcases hdw_rel with ⟨t, _, _, hdw_eq, hdw_w_eq⟩ | ⟨t, _, _, hdw_eq, hdw_w_eq⟩
      · subst hdw_eq; subst hdw_w_eq
        exact RatQ.one_sub_add_gt_half_of_sep h1 hxp_hi
      · have h1' : RatQ.one < RatQ.add (RatQ.sub RatQ.one dw) d := by
          rw [hdw_eq]
          rw [hdw_w_eq] at h1
          have e_sub := RatQ.sub_one_sub_one_eq t
          exact RatQ.lt_congr_right (by
            dsimp [RatQ.eq, RatQ.add]; push_cast
            simp only [Int.add_mul]
            have t1 : (RatQ.sub RatQ.one (RatQ.sub RatQ.one t)).num * (d.den : Int) * (t.den : Int) =
                (RatQ.sub RatQ.one (RatQ.sub RatQ.one t)).num * (t.den : Int) * (d.den : Int) := by ac_rfl
            have t2 : d.num * ((RatQ.sub RatQ.one (RatQ.sub RatQ.one t)).den : Int) * (t.den : Int) =
                d.num * (t.den : Int) * ((RatQ.sub RatQ.one (RatQ.sub RatQ.one t)).den : Int) := by ac_rfl
            have t3 : t.num * (d.den : Int) * ((RatQ.sub RatQ.one (RatQ.sub RatQ.one t)).den : Int) * (d.den : Int) = 0 ∨ True := Or.inr trivial
            -- wait direct Int arithmetic:
            dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt]; push_cast
            simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]; omega) h1
        exact RatQ.one_sub_add_gt_half_of_sep h1' hxp_hi
    have hvw_ne : v ≠ w := fun heq => by subst heq; rw [G.irrefl] at hadjw; simp at hadjw
    rcases Nat.lt_or_gt_of_ne (fun h => hvw_ne (Fin.ext h)) with hlt | hgt
    · rcases hc.cover v w hadjw hlt xp hxp_ge0 hxp_le1 with ⟨i, bx, hbx_mem, hcov⟩
      have hi0 : i = 0 := Fin.ext (by omega); subst hi0
      cases bx with
      | vertex z =>
        rcases hcov with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hv0 : Vbool hc 0 z = true := List.any_eq_true.mpr ⟨_, hbx_mem, by simp⟩
          rw [hv0] at hv_not_vbool; simp at hv_not_vbool
        · have hw0 : Vbool hc 0 z = true := List.any_eq_true.mpr ⟨_, hbx_mem, by simp⟩
          rw [hw0] at hw_nb; simp at hw_nb
      | edge a b' hadj_ab hlt_ab t ht0 ht1 =>
        dsimp [BallCoversPoint] at hcov
        rcases hcov with ⟨rfl, rfl, _, h4⟩ | ⟨rfl, hbne, h2⟩ | ⟨rfl, hane, h3⟩ | ⟨rfl, hane, h4⟩ | ⟨rfl, hbne, h5⟩
        · have hbw_eq : bw = BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1 := by
            rcases two_balls_same_color_dist hc 0 hbw_mem hbx_mem with heq | hsep
            · exact heq
            · exfalso
              cases bw with
              | vertex _ => simp [BallOnEdge] at honw
              | edge aw bw' _ hlt_w _ _ _ =>
                dsimp [BallOnEdge] at honw
                rcases Bool.or_eq_true_iff.mp honw with h1 | h2
                · have ha := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
                  have hb := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2
                  exact hsep.1 ⟨ha, hb⟩
                · have ha := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).1
                  have hb := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).2
                  subst ha; subst hb; omega
          have hdw_eq : dw = t := by
            subst hbw_eq
            have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
            dsimp [distToBall] at hdw; simp at hdw; exact hdw.symm
          rw [← hdw_eq] at h4
          exact RatQ.not_le_add_half_of_lt_sub_half hxp_hi h4
        · have hne_ab : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hlt_strict := hsep_v_check _ hbx_mem (by simp [distToBall] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) a = some t)
          exact RatQ.not_le_of_lt hlt_strict h2
        · have hne_ab : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hlt_strict := hsep_v_check _ hbx_mem (by simp [distToBall, hne_ab] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) b' = some (RatQ.sub RatQ.one t))
          exact RatQ.not_le_of_lt hlt_strict h3
        · have hne_bw : BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1 ≠ bw := by
            intro heq; subst heq; dsimp [BallOnEdge] at honw
            rcases Bool.or_eq_true_iff.mp honw with h1 | h2
            · exact absurd (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2) (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
            · exact hane (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).2)
          have hlt_strict := hsep_w_check _ hbx_mem (by simp [distToBall] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) a = some t) hne_bw
          exact RatQ.not_le_of_lt hlt_strict h4
        · have hne_ab : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hne_bw : BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1 ≠ bw := by
            intro heq; subst heq; dsimp [BallOnEdge] at honw
            rcases Bool.or_eq_true_iff.mp honw with h1 | h2
            · exact hbne (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1)
            · exact absurd (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).1) (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hlt_strict := hsep_w_check _ hbx_mem (by simp [distToBall, hne_ab] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) b' = some (RatQ.sub RatQ.one t)) hne_bw
          exact RatQ.not_le_of_lt hlt_strict h5
    · have hadjw' : G.adj w v = true := by rw [G.symm]; exact hadjw
      rcases hc.cover w v hadjw' hgt (RatQ.sub RatQ.one xp) (RatQ.zero_le_sub_of_le hxp_le1) (RatQ.sub_one_le_one_of_zero_le hxp_ge0) with ⟨i, bx, hbx_mem, hcov⟩
      have hi0 : i = 0 := Fin.ext (by omega); subst hi0
      cases bx with
      | vertex z =>
        rcases hcov with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hw0 : Vbool hc 0 z = true := List.any_eq_true.mpr ⟨_, hbx_mem, by simp⟩
          rw [hw0] at hw_nb; simp at hw_nb
        · have hv0 : Vbool hc 0 z = true := List.any_eq_true.mpr ⟨_, hbx_mem, by simp⟩
          rw [hv0] at hv_not_vbool; simp at hv_not_vbool
      | edge a b' hadj_ab hlt_ab t ht0 ht1 =>
        dsimp [BallCoversPoint] at hcov
        rcases hcov with ⟨rfl, rfl, h3, _⟩ | ⟨rfl, hbne, h2⟩ | ⟨rfl, hane, h3⟩ | ⟨rfl, hane, h4⟩ | ⟨rfl, hbne, h5⟩
        · have hbw_eq : bw = BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1 := by
            rcases two_balls_same_color_dist hc 0 hbw_mem hbx_mem with heq | hsep
            · exact heq
            · exfalso
              cases bw with
              | vertex _ => simp [BallOnEdge] at honw
              | edge aw bw' _ hlt_w _ _ _ =>
                dsimp [BallOnEdge] at honw
                rcases Bool.or_eq_true_iff.mp honw with h1 | h2
                · have ha := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1
                  have hb := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2
                  subst ha; subst hb; omega
                · have ha := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).1
                  have hb := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).2
                  exact hsep.1 ⟨ha, hb⟩
          have hdw_eq : dw = RatQ.sub RatQ.one t := by
            subst hbw_eq
            have hne : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
            dsimp [distToBall] at hdw; simp [hne] at hdw; exact hdw.symm
          exact RatQ.not_le_add_half_of_one_sub_eq hxp_hi hdw_eq h3
        · have hne_bw : BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1 ≠ bw := by
            intro heq; subst heq; dsimp [BallOnEdge] at honw
            rcases Bool.or_eq_true_iff.mp honw with h1 | h2
            · exact absurd (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2) (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
            · exact hbne (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).2)
          have hlt_strict := hsep_w_check _ hbx_mem (by simp [distToBall] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) a = some t) hne_bw
          exact RatQ.not_le_of_lt hlt_strict h2
        · have hne_ab : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hne_bw : BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1 ≠ bw := by
            intro heq; subst heq; dsimp [BallOnEdge] at honw
            rcases Bool.or_eq_true_iff.mp honw with h1 | h2
            · exact hane (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).1)
            · exact absurd (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h2).1) (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hlt_strict := hsep_w_check _ hbx_mem (by simp [distToBall, hne_ab] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) b' = some (RatQ.sub RatQ.one t)) hne_bw
          exact RatQ.not_le_of_lt hlt_strict h3
        · have hgt_half := hsep_v_check _ hbx_mem (by simp [distToBall] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) a = some t)
          have hnot : ¬ RatQ.add t (RatQ.sub RatQ.one (RatQ.sub RatQ.one xp)) ≤ RatQ.half := by
            intro hle
            have hx_ge : xp ≤ RatQ.sub RatQ.one (RatQ.sub RatQ.one xp) :=
              Int.le_of_eq (RatQ.sub_one_sub_one_eq xp).symm
            have hle2 := RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) hx_ge) hle
            exact RatQ.not_le_of_lt hgt_half hle2
          exact hnot h4
        · have hne_ab : (a == b') = false := beq_false_of_ne (fun h => Nat.lt_irrefl _ (h ▸ hlt_ab))
          have hgt_half := hsep_v_check _ hbx_mem (by simp [distToBall, hne_ab] : distToBall (BallPos.edge a b' hadj_ab hlt_ab t ht0 ht1) b' = some (RatQ.sub RatQ.one t))
          have hnot : ¬ RatQ.add (RatQ.sub RatQ.one t) (RatQ.sub RatQ.one (RatQ.sub RatQ.one xp)) ≤ RatQ.half := by
            intro hle
            have hx_ge : xp ≤ RatQ.sub RatQ.one (RatQ.sub RatQ.one xp) :=
              Int.le_of_eq (RatQ.sub_one_sub_one_eq xp).symm
            have hle2 := RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) hx_ge) hle
            exact RatQ.not_le_of_lt hgt_half hle2
          exact hnot h5
  by_cases h02 : b₀ = b₂
  · have h01 : b₀ ≠ b₁ := fun h => hne_b12 (h.symm.trans h02)
    have hu1_nb : Vbool hc 0 u₁ = false := by
      apply Classical.byContradiction
      intro hut
      have hut' : Vbool hc 0 u₁ = true := bool_true_of_ne_false hut
      rw [Ebool_symm] at he1
      exact Vbool_disjoint_Ebool hc 0 hut' he1
    exact gap_contradiction hadj1 hu1_nb b₁ hb₁_mem hon1 h01
  · exact gap_contradiction hadj2 hu2_not_vbool b₂ hb₂_mem hon2 h02

theorem pairwise_of_nodup_rel {α : Type} {R : α → α → Prop} {l : List α}
    (hnd : l.Nodup) (hrel : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b) : l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hxs⟩
    exact List.Pairwise.cons
      (fun y hy => hrel x List.mem_cons_self y (List.mem_cons_of_mem x hy) (fun heq => hnot (heq ▸ hy)))
      (ih hxs (fun a ha b hb => hrel a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)))

def BallPos.edgeLeft {n : Nat} {G : SimpleGraph n} : BallPos G → Option (Fin n)
  | .edge u _ _ _ _ _ _ => some u
  | .vertex _ => none

def BallPos.edgeRight {n : Nat} {G : SimpleGraph n} : BallPos G → Option (Fin n)
  | .edge _ v _ _ _ _ _ => some v
  | .vertex _ => none

/-- Converse of Theorem 1A: if `Δ(G) ≤ 1`, placing a midpoint ball `t = 1/2` on every edge gives a valid `(1/2, 1)`-colouring. -/
theorem max_deg_le_one_implies_half_one {n : Nat} {G : SimpleGraph n}
    (hdeg : ∀ v : Fin n, deg G v ≤ 1) : Nonempty (HalfMetricColoring G 1) := by
  let pairs := (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if h : G.adj u v = true ∧ u.val < v.val then
        some (BallPos.edge u v h.1 h.2 RatQ.half RatQ.zero_lt_half RatQ.half_lt_one)
      else none
  have hpairs_pw : pairs.Pairwise (BallSep G) := by
    have hmem_edge : ∀ b ∈ pairs, ∃ u v hadj hlt,
        b = BallPos.edge u v hadj hlt RatQ.half RatQ.zero_lt_half RatQ.half_lt_one := by
      intro b hb
      rcases List.mem_flatMap.mp hb with ⟨u, _, hu⟩
      rcases List.mem_filterMap.mp hu with ⟨v, _, hv⟩
      by_cases h : G.adj u v = true ∧ u.val < v.val
      · simp [h] at hv; exact ⟨u, v, h.1, h.2, hv.symm⟩
      · simp [h] at hv
    have hdisj : ∀ {u₁ v₁ u₂ v₂ : Fin n},
        G.adj u₁ v₁ = true → u₁.val < v₁.val → G.adj u₂ v₂ = true → u₂.val < v₂.val →
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂) := by
      intro u₁ v₁ u₂ v₂ ha1 hlt1 ha2 hlt2
      have deg_uniq : ∀ w x y, deg G w ≤ 1 → G.adj w x = true → G.adj w y = true → x = y := by
        intro w x y hdw hx hy
        apply Classical.byContradiction
        intro hne
        have hsum : 2 ≤ (List.finRange n).countP (fun z => G.adj w z) := by
          have hsub : (List.finRange n).countP (fun z => decide (z = x || z = y)) ≤ deg G w := by
            apply countP_mono
            intro z hz
            rcases Bool.or_eq_true_iff.mp (of_decide_eq_true hz) with hzx | hzy
            · rw [of_decide_eq_true hzx]; exact hx
            · rw [of_decide_eq_true hzy]; exact hy
          have hc2 : (List.finRange n).countP (fun z => decide (z = x || z = y)) = 2 := by
            have h1 := countP_erase_mem (fun z => decide (z = x || z = y)) x (by simp)
            have h2 : (List.finRange n).countP (fun z => if z == x then false else decide (z = x || z = y)) = 1 := by
              have hcongr : (fun z : Fin n => if z == x then false else decide (z = x || z = y)) =
                  (fun z : Fin n => z == y) := by
                funext z
                by_cases hzx : z = x
                · subst hzx; simp [beq_false_of_ne hne]
                · have hne_zx : (z == x) = false := beq_false_of_ne hzx
                  by_cases hzy : z = y
                  · subst hzy; simp [hne_zx]
                  · have hne_zy : (z == y) = false := beq_false_of_ne hzy
                    simp [hne_zx, hzx, hzy, hne_zy]
              rw [hcongr]
              have hc1 := countP_erase_mem (fun z : Fin n => z == y) y (by simp)
              have hz0 : (List.finRange n).countP (fun z : Fin n => if z == y then false else (z == y)) = 0 := by
                have hzero : (fun z : Fin n => if z == y then false else (z == y)) = fun _ => false := by
                  funext z; by_cases hzy : z = y <;> simp [hzy]
                rw [hzero]; simp
              dsimp [subsetCard] at hc1 hz0
              omega
            dsimp [subsetCard] at h1
            omega
          exact Nat.le_trans (Nat.le_of_eq hc2.symm) hsub
        have := hdeg w; dsimp [deg] at this; omega
      by_cases hu12 : u₁ = u₂
      · left; refine ⟨hu12, deg_uniq u₁ v₁ v₂ (hdeg u₁) ha1 (hu12 ▸ ha2)⟩
      · right; refine ⟨hu12, ?_, ?_, ?_⟩
        · intro heq; subst heq
          have ha2' : G.adj u₁ u₂ = true := by rw [G.symm]; exact ha2
          have hv := congrArg Fin.val (deg_uniq u₁ v₁ u₂ (hdeg u₁) ha1 ha2')
          omega
        · intro heq; subst heq
          have ha1' : G.adj v₁ u₁ = true := by rw [G.symm]; exact ha1
          have hv := congrArg Fin.val (deg_uniq v₁ u₁ v₂ (hdeg v₁) ha1' ha2)
          omega
        · intro heq; subst heq
          have ha1' : G.adj v₁ u₁ = true := by rw [G.symm]; exact ha1
          have ha2' : G.adj v₁ u₂ = true := by rw [G.symm]; exact ha2
          exact hu12 (deg_uniq v₁ u₁ u₂ (hdeg v₁) ha1' ha2')
    have hpairs_nodup : pairs.Nodup := by
      apply nodup_flatMap
      · intro u₁ _ u₂ _ b hb1 hb2
        rcases List.mem_filterMap.mp hb1 with ⟨v₁, _, hv1⟩
        rcases List.mem_filterMap.mp hb2 with ⟨v₂, _, hv2⟩
        by_cases h1 : G.adj u₁ v₁ = true ∧ u₁.val < v₁.val <;>
        by_cases h2 : G.adj u₂ v₂ = true ∧ u₂.val < v₂.val <;>
        simp [h1, h2] at hv1 hv2
        have hL := congrArg BallPos.edgeLeft (hv1.trans hv2.symm)
        injection hL
      · exact List.nodup_finRange n
      · intro u _
        apply nodup_filterMap _ (List.finRange n) (fun v₁ v₂ b hv1 hv2 => by
          by_cases h1 : G.adj u v₁ = true ∧ u.val < v₁.val <;>
          by_cases h2 : G.adj u v₂ = true ∧ u.val < v₂.val <;>
          simp [h1, h2] at hv1 hv2
          have hR := congrArg BallPos.edgeRight (hv1.trans hv2.symm)
          injection hR) (List.nodup_finRange n)
    apply pairwise_of_nodup_rel hpairs_nodup
    intro a ha b hb hne
    rcases hmem_edge a ha with ⟨u₁, v₁, ha1, hlt1, rfl⟩
    rcases hmem_edge b hb with ⟨u₂, v₂, ha2, hlt2, rfl⟩
    rcases hdisj ha1 hlt1 ha2 hlt2 with ⟨rfl, rfl⟩ | ⟨hne1, hne2, hne3, hne4⟩
    · exact absurd rfl hne
    · refine ⟨fun ⟨e1, _⟩ => hne1 e1, fun e1 => absurd e1 hne1,
              fun e2 => absurd e2 hne2, fun e3 => absurd e3 hne3, fun e4 => absurd e4 hne4⟩
  refine ⟨⟨fun _ => pairs, ?_, ?_⟩⟩
  · intro i; exact hpairs_pw
  · intro u v hadj hlt x hx0 hx1
    refine ⟨0, BallPos.edge u v hadj hlt RatQ.half RatQ.zero_lt_half RatQ.half_lt_one, ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨u, List.mem_finRange u, List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩⟩
      simp [hadj, hlt]
    · left; refine ⟨rfl, rfl, ?_, ?_⟩
      · exact RatQ.le_congr_right (RatQ.eq_symm RatQ.add_half_half_eq) hx1
      · exact RatQ.le_congr_left (RatQ.eq_symm (RatQ.zero_add_eq RatQ.half)) (RatQ.add_le_add hx0 (RatQ.le_refl RatQ.half))

/-- **Theorem 1A (`c = 1` Characterization)**: `χ_{1/2}(Γ(G)) ≤ 1 ↔ Δ(G) ≤ 1`. -/
theorem half_one_iff_max_deg_le_one {n : Nat} (G : SimpleGraph n) :
    Nonempty (HalfMetricColoring G 1) ↔ (∀ v : Fin n, deg G v ≤ 1) :=
  ⟨fun ⟨hc⟩ => one_color_deg_le_one hc, max_deg_le_one_implies_half_one⟩

/-! ## Section 8: Theorem 1B (`c = 2` Quadrant Bijection & 5-Chromatic Separation) -/

/-- **Theorem 1B (`c = 2` Sharp Bound via Quadrant Bijection)**:
Every `(1/2, 2)`-colourable graph `G` satisfies `χ(G) ≤ 4`. -/
theorem half_two_implies_four_colorable {n : Nat} {G : SimpleGraph n}
    (hc : HalfMetricColoring G 2) : ChromaticLe G 4 := by
  rcases forest_two_colorable (Ebool_symm hc 0) (Ebool_irrefl hc 0) (Ebool_forest_deg1 hc 0) with ⟨β₀, hβ0⟩
  rcases forest_two_colorable (Ebool_symm hc 1) (Ebool_irrefl hc 1) (Ebool_forest_deg1 hc 1) with ⟨β₁, hβ1⟩
  let col : Fin n → Fin 4 := fun v =>
    if Vbool hc 0 v then (if β₁ v then 1 else 0)
    else if Vbool hc 1 v then (if β₀ v then 3 else 2)
    else match β₀ v, β₁ v with
      | false, false => 0
      | false, true  => 2
      | true, false  => 3
      | true, true   => 1
  refine ⟨⟨col, fun u v hadj => ?_⟩⟩
  rcases edge_coverage_decomp hc hadj with ⟨i, hi⟩ | ⟨⟨iu, hiu⟩, ⟨jv, hjv⟩⟩
  · have hi_cases : i = 0 ∨ i = 1 := by
      rcases i with ⟨iv, ilt⟩
      have : iv = 0 ∨ iv = 1 := by omega
      rcases this with rfl | rfl
      · left; rfl
      · right; rfl
    rcases hi_cases with rfl | rfl
    · have hu0 : Vbool hc 0 u = false := by
        apply Classical.byContradiction
        intro hut
        exact Vbool_disjoint_Ebool hc 0 (bool_true_of_ne_false hut) hi
      have hv0 : Vbool hc 0 v = false := by
        apply Classical.byContradiction
        intro hvt
        rw [Ebool_symm] at hi
        exact Vbool_disjoint_Ebool hc 0 (bool_true_of_ne_false hvt) hi
      have hne0 := hβ0 u v hi
      dsimp [col]
      simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte]
      cases hu1 : Vbool hc 1 u <;> cases hv1 : Vbool hc 1 v <;>
      cases b0u : β₀ u <;> cases b0v : β₀ v <;> cases b1u : β₁ u <;> cases b1v : β₁ v <;>
      simp_all
    · have hu1 : Vbool hc 1 u = false := by
        apply Classical.byContradiction
        intro hut
        exact Vbool_disjoint_Ebool hc 1 (bool_true_of_ne_false hut) hi
      have hv1 : Vbool hc 1 v = false := by
        apply Classical.byContradiction
        intro hvt
        rw [Ebool_symm] at hi
        exact Vbool_disjoint_Ebool hc 1 (bool_true_of_ne_false hvt) hi
      have hne1 := hβ1 u v hi
      dsimp [col]
      simp only [hu1, hv1, Bool.false_eq_true, ↓reduceIte]
      cases hu0 : Vbool hc 0 u <;> cases hv0 : Vbool hc 0 v <;>
      cases b0u : β₀ u <;> cases b0v : β₀ v <;> cases b1u : β₁ u <;> cases b1v : β₁ v <;>
      simp_all
  · have iu_cases : iu = 0 ∨ iu = 1 := by
      rcases iu with ⟨val, hlt⟩
      have : val = 0 ∨ val = 1 := by omega
      rcases this with rfl | rfl
      · left; exact Fin.ext rfl
      · right; exact Fin.ext rfl
    have jv_cases : jv = 0 ∨ jv = 1 := by
      rcases jv with ⟨val, hlt⟩
      have : val = 0 ∨ val = 1 := by omega
      rcases this with rfl | rfl
      · left; exact Fin.ext rfl
      · right; exact Fin.ext rfl
    rcases iu_cases with rfl | rfl <;> rcases jv_cases with rfl | rfl
    · have hadjf := Vbool_indep hc 0 hiu hjv; rw [hadjf] at hadj; simp at hadj
    · have hv0 : Vbool hc 0 v = false := by
        apply Classical.byContradiction
        intro hvt
        have hadjf := Vbool_indep hc 0 hiu (bool_true_of_ne_false hvt)
        rw [hadjf] at hadj; simp at hadj
      dsimp [col]
      simp only [hiu, hv0, hjv, Bool.false_eq_true, ↓reduceIte]
      cases β₁ u <;> cases β₀ v <;> simp
    · have hu0 : Vbool hc 0 u = false := by
        apply Classical.byContradiction
        intro hut
        have hadjf := Vbool_indep hc 0 (bool_true_of_ne_false hut) hjv
        rw [hadjf] at hadj; simp at hadj
      dsimp [col]
      simp only [hu0, hjv, hiu, Bool.false_eq_true, ↓reduceIte]
      cases β₀ u <;> cases β₁ v <;> simp
    · have hadjf := Vbool_indep hc 1 hiu hjv; rw [hadjf] at hadj; simp at hadj

/-- **5-Chromatic Separation**: Every graph with `χ(G) > 4` satisfies `χ_{1/2}(Γ(G)) ≥ 3`. -/
theorem five_chromatic_needs_three {n : Nat} {G : SimpleGraph n}
    (hnot4 : ¬ ChromaticLe G 4) : ¬ Nonempty (HalfMetricColoring G 2) :=
  fun ⟨hc⟩ => hnot4 (half_two_implies_four_colorable hc)

/-! ## Section 9: Theorems 1C, 1D, and Theorem 2 (Factor-3 Equivalence) -/

/-- **Theorem 1C (Universal Lower Bound)**: `χ_{1/2}(Γ(G)) ≤ c → χ(G) ≤ 3c - 1` for all `c ≥ 1`. -/
theorem half_c_implies_chromatic_le_3c_sub_1 {n c : Nat} (hc_pos : 1 ≤ c) {G : SimpleGraph n}
    (hc : HalfMetricColoring G c) : ChromaticLe G (3 * c - 1) := by
  let E_all : Fin n → Fin n → Bool := fun u v =>
    (List.finRange c).any (fun i => Ebool hc i u v)
  have hE_symm : ∀ u v, E_all u v = E_all v u := by
    intro u v; dsimp [E_all]; congr 1; funext i; exact Ebool_symm hc i u v
  have hE_irrefl : ∀ v, E_all v v = false := by
    intro v; apply Bool.eq_false_iff.mpr; intro h
    rcases List.any_eq_true.mp h with ⟨i, _, hi⟩
    rw [Ebool_irrefl hc i v] at hi; simp at hi
  have hE_sub : ∀ u v, E_all u v = true → ∃ i : Fin c, Ebool hc i u v = true := by
    intro u v h
    rcases List.any_eq_true.mp h with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  rcases union_forests_2c_colorable hc_pos (Ebool hc) (Ebool_symm hc) (Ebool_irrefl hc)
      (Ebool_forest_deg1 hc) E_all hE_symm hE_irrefl hE_sub with ⟨fE, hfE⟩
  -- For vertices in `V_1 ∪ ... ∪ V_{c-1}`, assign colour `2*c + (first_i - 1)`; otherwise `fE v`.
  let topCol : Fin n → Option Nat := fun v =>
    match (List.finRange c).find? (fun i => decide (0 < i.val) && Vbool hc i v) with
    | some i => some (2 * c + (i.val - 1))
    | none => none
  have hlt_bound : ∀ v : Fin n, match topCol v with
      | some k => k < 3 * c - 1
      | none => (fE v).val < 3 * c - 1 := by
    intro v
    dsimp [topCol]
    cases hfind : (List.finRange c).find? (fun i => decide (0 < i.val) && Vbool hc i v) with
    | none => have := (fE v).isLt; omega
    | some i =>
      have hi_pred := (find?_some_prop hfind).1
      have hi_pos : 0 < i.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hi_pred).1
      have hi_lt : i.val < c := i.isLt
      omega
  let colVal : Fin n → Nat := fun v =>
    match topCol v with
    | some k => k
    | none => (fE v).val
  have hcol_lt : ∀ v : Fin n, colVal v < 3 * c - 1 := by
    intro v; dsimp [colVal]
    cases h : topCol v with
    | none => simp; have := (fE v).isLt; omega
    | some k => simp; have hb := hlt_bound v; rw [h] at hb; exact hb
  let col : Fin n → Fin (3 * c - 1) := fun v => ⟨colVal v, hcol_lt v⟩
  have htop_disjoint : ∀ u v ku kv, G.adj u v = true → topCol u = some ku → topCol v = some kv → ku = kv → False := by
    intro u v ku kv hadj hu hv heq
    dsimp [topCol] at hu hv
    cases hfu : (List.finRange c).find? (fun i => decide (0 < i.val) && Vbool hc i u) with
    | none => rw [hfu] at hu; simp at hu
    | some iu =>
      cases hfv : (List.finRange c).find? (fun i => decide (0 < i.val) && Vbool hc i v) with
      | none => rw [hfv] at hv; simp at hv
      | some iv =>
        rw [hfu] at hu; rw [hfv] at hv; simp at hu hv
        rcases find?_some_prop hfu with ⟨hpu, _⟩
        rcases find?_some_prop hfv with ⟨hpv, _⟩
        have hpos_u : 0 < iu.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hpu).1
        have hpos_v : 0 < iv.val := of_decide_eq_true (Bool.and_eq_true_iff.mp hpv).1
        have hvu := (Bool.and_eq_true_iff.mp hpu).2
        have hvv := (Bool.and_eq_true_iff.mp hpv).2
        have hiu_eq_iv : iu = iv := Fin.ext (by omega)
        subst hiu_eq_iv
        have hadjf := Vbool_indep hc iu hvu hvv
        rw [hadjf] at hadj; simp at hadj
  have htop_ge_2c : ∀ w k, topCol w = some k → 2 * c ≤ k := by
    intro w k hk; dsimp [topCol] at hk
    cases hfind : (List.finRange c).find? (fun i => decide (0 < i.val) && Vbool hc i w) with
    | none => rw [hfind] at hk; simp at hk
    | some i => rw [hfind] at hk; simp at hk; omega
  refine ⟨⟨col, fun u v hadj => ?_⟩⟩
  cases hu : topCol u with
  | none =>
    cases hv : topCol v with
    | none =>
      have hE_uv : E_all u v = true := by
        rcases edge_coverage_decomp hc hadj with ⟨i, hi⟩ | ⟨⟨iu, hiu⟩, ⟨jv, hjv⟩⟩
        · exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, hi⟩
        · exfalso
          have htop_none : ∀ w, topCol w = none → ∀ i : Fin c, 0 < i.val → Vbool hc i w = false := by
            intro w hw i hi
            dsimp [topCol] at hw
            cases hfind : (List.finRange c).find? (fun i => decide (0 < i.val) && Vbool hc i w) with
            | some j => rw [hfind] at hw; simp at hw
            | none =>
              have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
              apply Classical.byContradiction
              intro hvt
              have hvt' : Vbool hc i w = true := bool_true_of_ne_false hvt
              have htrue : (decide (0 < i.val) && Vbool hc i w) = true := by simp [hi, hvt']
              exact hnone htrue
          have hiu0 : iu.val = 0 := by
            apply Classical.byContradiction
            intro hnz
            have := htop_none u hu iu (Nat.pos_of_ne_zero hnz)
            rw [this] at hiu; simp at hiu
          have hjv0 : jv.val = 0 := by
            apply Classical.byContradiction
            intro hnz
            have := htop_none v hv jv (Nat.pos_of_ne_zero hnz)
            rw [this] at hjv; simp at hjv
          have hiu_eq : iu = ⟨0, hc_pos⟩ := Fin.ext hiu0
          have hjv_eq : jv = ⟨0, hc_pos⟩ := Fin.ext hjv0
          subst hiu_eq; subst hjv_eq
          have hadjf := Vbool_indep hc ⟨0, hc_pos⟩ hiu hjv
          rw [hadjf] at hadj; simp at hadj
      have hcne := hfE u v hE_uv
      intro heq; apply hcne; apply Fin.ext
      have hval : (col u).val = (col v).val := congrArg Fin.val heq
      dsimp [col, colVal] at hval; simp only [hu, hv] at hval; exact hval
    | some kv =>
      intro heq
      have hval : (col u).val = (col v).val := congrArg Fin.val heq
      dsimp [col, colVal] at hval; simp only [hu, hv] at hval
      have h1 := (fE u).isLt; have h2 := htop_ge_2c v kv hv; omega
  | some ku =>
    cases hv : topCol v with
    | none =>
      intro heq
      have hval : (col u).val = (col v).val := congrArg Fin.val heq
      dsimp [col, colVal] at hval; simp only [hu, hv] at hval
      have h1 := (fE v).isLt; have h2 := htop_ge_2c u ku hu; omega
    | some kv =>
      intro heq
      have hval : (col u).val = (col v).val := congrArg Fin.val heq
      dsimp [col, colVal] at hval; simp only [hu, hv] at hval
      exact htop_disjoint u v ku kv hadj hu hv hval

/-- **Theorem 1D (Universal Upper Bound)**: `χ_{1/2}(Γ(G)) ≤ χ(G)`. -/
theorem chromatic_implies_half {n k : Nat} {G : SimpleGraph n}
    (col : ProperColoring G k) : Nonempty (HalfMetricColoring G k) := by
  let f := col.1
  have hf := col.2
  let balls : Fin k → List (BallPos G) := fun c =>
    (List.finRange n).filterMap (fun v => if f v == c then some (BallPos.vertex v) else none)
  have hsep : ∀ c : Fin k, (balls c).Pairwise (BallSep G) := by
    intro c
    have hnd : (balls c).Nodup := by
      apply nodup_filterMap _ (List.finRange n) (fun v₁ v₂ b h1 h2 => by
        by_cases e1 : f v₁ = c <;> by_cases e2 : f v₂ = c <;> simp [e1, e2] at h1 h2
        have eqb := h1.trans h2.symm; cases eqb; rfl) (List.nodup_finRange n)
    apply pairwise_of_nodup_rel hnd
    intro a ha b hb hne
    rcases List.mem_filterMap.mp ha with ⟨u, _, hu⟩
    rcases List.mem_filterMap.mp hb with ⟨v, _, hv⟩
    by_cases eu : f u = c <;> by_cases ev : f v = c <;> simp [eu, ev] at hu hv
    subst hu; subst hv
    have huv : u ≠ v := fun heq => hne (heq ▸ rfl)
    refine ⟨huv, ?_⟩
    apply Classical.byContradiction
    intro hadjt
    have hadj : G.adj u v = true := bool_true_of_ne_false hadjt
    exact hf u v hadj (eu.trans ev.symm)
  refine ⟨⟨balls, hsep, fun u v hadj _ x _ _ => ?_⟩⟩
  by_cases hx : x ≤ RatQ.half
  · refine ⟨f u, BallPos.vertex u, ?_, Or.inl ⟨rfl, hx⟩⟩
    apply List.mem_filterMap.mpr ⟨u, List.mem_finRange u, by simp⟩
  · have hgt : RatQ.half < x := by
      rcases RatQ.le_or_lt x RatQ.half with hle | hg
      · exact absurd hle hx
      · exact hg
    refine ⟨f v, BallPos.vertex v, ?_, Or.inr ⟨rfl, RatQ.sub_one_le_half_of_half_lt hgt⟩⟩
    apply List.mem_filterMap.mpr ⟨v, List.mem_finRange v, by simp⟩

/-- **Theorem 2 (Factor-3 Equivalence for Inapproximability)**:
`χ_{1/2}(Γ(G)) ≤ c → χ(G) ≤ 3c - 1` and `χ(G) ≤ c → χ_{1/2}(Γ(G)) ≤ c`. -/
theorem approximation_equivalence {n : Nat} (G : SimpleGraph n) (c : Nat) (hc : 1 ≤ c) :
    (Nonempty (HalfMetricColoring G c) → ChromaticLe G (3 * c - 1)) ∧
    (ChromaticLe G c → Nonempty (HalfMetricColoring G c)) :=
  ⟨fun ⟨h⟩ => half_c_implies_chromatic_le_3c_sub_1 hc h, fun ⟨h⟩ => chromatic_implies_half h⟩

/-! ## Shared Helpers for Sections 10 & 11: Disjoint Vertex-Ball Partition and Directed Edge Sum -/

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  apply Classical.byContradiction
  intro hlt
  have hlt' : l₂.length < l₁.length := by omega
  rcases exists_mem_not_mem_of_lt_length l₁ l₂ hnd hlt' with ⟨x, hx1, hx2⟩
  exact hx2 (hsub x hx1)

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
    apply List.nodup_cons.mpr
    refine ⟨fun hmem => ?_, ih hnd_as⟩
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact hnot ((hinj a' a heq) ▸ ha')

theorem countP_complement {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases hp : p x = true
    · simp only [hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]; omega
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte, Nat.add_zero]; omega

def V' {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) (i : Fin c) (v : Fin n) : Bool :=
  match (List.finRange c).find? (fun j => Vbool hc j v) with
  | some j => j == i
  | none => false

theorem V'_sub_Vbool {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    {i : Fin c} {v : Fin n} (h : V' hc i v = true) : Vbool hc i v = true := by
  dsimp [V'] at h
  cases hfind : (List.finRange c).find? (fun j => Vbool hc j v) with
  | none => rw [hfind] at h; simp at h
  | some j =>
    rw [hfind] at h
    have hij : j = i := beq_iff_eq.mp h
    subst hij
    exact (find?_some_prop hfind).1

theorem V'_disj {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    {i j : Fin c} {v : Fin n} (hi : V' hc i v = true) (hj : V' hc j v = true) : i = j := by
  dsimp [V'] at hi hj
  cases hfind : (List.finRange c).find? (fun k => Vbool hc k v) with
  | none => rw [hfind] at hi; simp at hi
  | some k =>
    rw [hfind] at hi hj
    exact (beq_iff_eq.mp hi).symm.trans (beq_iff_eq.mp hj)

theorem V'_cover_of_ex {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    {v : Fin n} (hex : ∃ k : Fin c, Vbool hc k v = true) : ∃ i : Fin c, V' hc i v = true := by
  rcases hex with ⟨k, hk⟩
  cases hfind : (List.finRange c).find? (fun j => Vbool hc j v) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    simp [hk] at hnone
  | some j =>
    refine ⟨j, ?_⟩
    dsimp [V']; rw [hfind]; simp

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_as⟩
    dsimp [List.filter]
    by_cases ha : p a = true
    · simp only [ha]
      apply List.nodup_cons.mpr
      exact ⟨fun h => hnot (List.mem_filter.mp h).1, ih hnd_as⟩
    · have haf := Bool.eq_false_iff.mpr ha
      simp only [haf]
      exact ih hnd_as

theorem sum_map_mul_sum {α : Type} (l₁ l₂ : List α) (f g : α → Nat) :
    (l₁.map (fun x => (l₂.map (fun y => f x * g y)).sum)).sum =
    (l₁.map f).sum * (l₂.map g).sum := by
  have hstep : ∀ c : Nat, (l₂.map (fun y => c * g y)).sum = c * (l₂.map g).sum := by
    intro c
    induction l₂ with
    | nil => simp
    | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; rw [ihy, Nat.mul_add]
  have hcongr : (l₁.map (fun x => (l₂.map (fun y => f x * g y)).sum)).sum =
      (l₁.map (fun x => f x * (l₂.map g).sum)).sum :=
    congrArg List.sum (List.map_congr_left (fun x _ => hstep (f x)))
  have hsum_mul : ∀ l : List α, (l.map (fun x => f x * (l₂.map g).sum)).sum = (l.map f).sum * (l₂.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Nat.add_mul]
  rw [hcongr, hsum_mul]

theorem edge_decomp_V' {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    {u v : Fin n} (hadj : G.adj u v = true) :
    (∃ i : Fin c, Ebool hc i u v = true) ∨
    (∃ i j : Fin c, i ≠ j ∧ V' hc i u = true ∧ V' hc j v = true) := by
  rcases edge_coverage_decomp hc hadj with hE | ⟨hu, hv⟩
  · exact Or.inl hE
  · rcases V'_cover_of_ex hc hu with ⟨i, hi⟩
    rcases V'_cover_of_ex hc hv with ⟨j, hj⟩
    refine Or.inr ⟨i, j, fun hij => ?_, hi, hj⟩
    subst hij
    have hf := Vbool_indep hc i (V'_sub_Vbool hc hi) (V'_sub_Vbool hc hj)
    rw [hadj] at hf; simp at hf

theorem sum_V'_le_n {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) :
    ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum ≤ n := by
  have h1 : ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum =
      ((List.finRange c).map (fun i =>
        ((List.finRange n).map (fun v => if V' hc i v = true then (1 : Nat) else 0)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp [subsetCard]
    exact (sum_map_ite_one (List.finRange n) (V' hc i)).symm
  rw [h1, sum_map_swap]
  have hle : ((List.finRange n).map (fun v =>
      ((List.finRange c).map (fun i => if V' hc i v = true then (1 : Nat) else 0)).sum)).sum ≤
      ((List.finRange n).map (fun _ => (1 : Nat))).sum := by
    apply sum_map_le_sum_map
    intro v _
    rw [sum_map_ite_one (List.finRange c) (fun i => V' hc i v)]
    apply countP_unique_le_one _ _ (List.nodup_finRange c)
    intro i j _ _ hi hj
    exact V'_disj hc hi hj
  rw [sum_map_const, List.length_finRange] at hle
  omega

theorem edgeCountOn_V' {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (i : Fin c) :
    edgeCountOn (Ebool hc i) (fun _ => true) =
    edgeCountOn (Ebool hc i) (fun v => !V' hc i v) := by
  dsimp [edgeCountOn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  by_cases hu : V' hc i u = true
  · have huV := V'_sub_Vbool hc hu
    simp only [hu, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Bool.true_and]
    rw [← sum_map_ite_one (List.finRange n)]
    have hz : ((List.finRange n).map (fun v => if (decide (u.val < v.val) && Ebool hc i u v) = true then (1 : Nat) else 0)).sum =
        ((List.finRange n).map (fun _ => (0 : Nat))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro v _
      by_cases hcond : (decide (u.val < v.val) && Ebool hc i u v) = true
      · rcases Bool.and_eq_true_iff.mp hcond with ⟨_, hE⟩
        exfalso; exact Vbool_disjoint_Ebool hc i huV hE
      · have hf : (decide (u.val < v.val) && Ebool hc i u v) = false := Bool.eq_false_iff.mpr hcond
        simp [hf]
    rw [hz, sum_map_zero]
  · have huf : V' hc i u = false := Bool.eq_false_iff.mpr hu
    simp only [huf, Bool.not_false, ↓reduceIte]
    apply countP_congr_mem
    intro v _
    by_cases hv : V' hc i v = true
    · have hvV := V'_sub_Vbool hc hv
      have hEf : Ebool hc i u v = false := by
        apply Classical.byContradiction; intro hne
        have he1 := bool_true_of_ne_false hne
        rw [Ebool_symm hc i u v] at he1
        exact Vbool_disjoint_Ebool hc i hvV he1
      simp [hv, hEf]
    · have hvf : V' hc i v = false := Bool.eq_false_iff.mpr hv
      simp [hvf]

def diffVPair {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c)
    (u v : Fin n) (i j : Fin c) : Bool :=
  decide (i ≠ j) && (V' hc i u && V' hc j v)

theorem two_mul_edgeCount_le_decomp {n c : Nat} {G : SimpleGraph n} (hc : HalfMetricColoring G c) :
    2 * edgeCount G + ((List.finRange c).map (fun i => subsetCard (V' hc i) * subsetCard (V' hc i))).sum ≤
    ((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum +
    ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum *
    ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum := by
  let s := fun i : Fin c => subsetCard (V' hc i)
  have h2m : 2 * edgeCount G =
      ((List.finRange n).map (fun u =>
        ((List.finRange n).map (fun v => if G.adj u v = true then (1 : Nat) else 0)).sum)).sum := by
    have hs := (sum_degOn_eq_two_mul_edgeCountOn G.adj G.symm G.irrefl (fun _ => true)).symm
    dsimp [edgeCount]
    rw [hs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    simp only [↓reduceIte, degOn]
    rw [sum_map_ite_one (List.finRange n) (fun v => G.adj u v)]
    apply countP_congr_mem
    intro v _; simp
  have hpair_le : ∀ u v : Fin n,
      (if G.adj u v = true then (1 : Nat) else 0) ≤
      ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum +
      ((List.finRange c).map (fun i =>
        ((List.finRange c).map (fun j =>
          if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum := by
    intro u v
    by_cases hadj : G.adj u v = true
    · simp only [hadj, ↓reduceIte]
      rcases edge_decomp_V' hc hadj with ⟨i, hi⟩ | ⟨i, j, hij, hi, hj⟩
      · have h1 : 1 ≤ ((List.finRange c).map (fun k => if Ebool hc k u v = true then (1 : Nat) else 0)).sum := by
          rw [sum_map_ite_one (List.finRange c) (fun k => Ebool hc k u v)]
          exact countP_pos_of_mem (List.mem_finRange i) hi
        omega
      · let rowSum : Fin c → Nat := fun i' =>
          ((List.finRange c).map (fun j' => if diffVPair hc u v i' j' = true then (1 : Nat) else 0)).sum
        have hj1 : 1 ≤ rowSum i := by
          dsimp [rowSum]
          rw [sum_map_ite_one (List.finRange c) (diffVPair hc u v i)]
          exact countP_pos_of_mem (List.mem_finRange j) (by dsimp [diffVPair]; simp [hij, hi, hj])
        have hle_i : rowSum i ≤ ((List.finRange c).map (fun i' => if i' == i then rowSum i else 0)).sum := by
          rw [sum_map_unique (List.finRange c) (List.nodup_finRange c) i (List.mem_finRange i) (rowSum i)]
          exact Nat.le_refl _
        have hle_all : ((List.finRange c).map (fun i' => if i' == i then rowSum i else 0)).sum ≤
            ((List.finRange c).map rowSum).sum := by
          apply sum_map_le_sum_map
          intro i' _
          by_cases h : i' = i
          · subst h; simp [rowSum]
          · have hf : (i' == i) = false := beq_false_of_ne h
            simp [hf]
        change 1 ≤ _ + ((List.finRange c).map rowSum).sum
        omega
    · have hf : G.adj u v = false := Bool.eq_false_iff.mpr hadj
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; omega
  have hsum_le : 2 * edgeCount G ≤
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum)).sum +
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
          if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum := by
    rw [h2m]
    have hstep1 :
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v => if G.adj u v = true then (1 : Nat) else 0)).sum)).sum ≤
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum +
          ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum := by
      apply sum_map_le_sum_map
      intro u _
      apply sum_map_le_sum_map
      intro v _
      exact hpair_le u v
    have hsplit1 :
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum +
          ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum =
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum)).sum +
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum := by
      rw [← sum_map_add]
      apply congrArg List.sum; apply List.map_congr_left; intro u _
      rw [← sum_map_add]
    omega
  have hE_sum :
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum)).sum =
      ((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum := by
    have hswap1 : ∀ u : Fin n,
        ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum =
        ((List.finRange c).map (fun i =>
          ((List.finRange n).map (fun v => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum := by
      intro u; rw [sum_map_swap]
    have hcongr1 :
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum)).sum =
        ((List.finRange n).map (fun u => ((List.finRange c).map (fun i =>
          ((List.finRange n).map (fun v => if Ebool hc i u v = true then (1 : Nat) else 0)).sum)).sum)).sum :=
      congrArg List.sum (List.map_congr_left (fun u _ => hswap1 u))
    rw [hcongr1, sum_map_swap]
    apply congrArg List.sum; apply List.map_congr_left; intro i _
    have hs := sum_degOn_eq_two_mul_edgeCountOn (Ebool hc i) (Ebool_symm hc i) (Ebool_irrefl hc i) (fun _ => true)
    rw [← hs]
    apply congrArg List.sum; apply List.map_congr_left; intro u _
    simp only [↓reduceIte, degOn]
    rw [sum_map_ite_one (List.finRange n) (fun v => Ebool hc i u v)]
    apply countP_congr_mem; intro v _; simp
  have hV_sum :
      ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
        ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
          if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum +
      ((List.finRange c).map (fun i => s i * s i)).sum =
      ((List.finRange c).map s).sum * ((List.finRange c).map s).sum := by
    have swap_v : ∀ u : Fin n,
        ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum =
        ((List.finRange c).map (fun i =>
          ((List.finRange c).map (fun j => ((List.finRange n).map (fun v =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum := by
      intro u
      rw [sum_map_swap]
      apply congrArg List.sum; apply List.map_congr_left; intro i _
      rw [sum_map_swap]
    have h1 :
        ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
          ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum =
        ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
          if decide (i ≠ j) = true then s i * s j else 0)).sum)).sum := by
      have h1a :
          ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
            ((List.finRange c).map (fun i => ((List.finRange c).map (fun j =>
              if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum =
          ((List.finRange n).map (fun u => ((List.finRange c).map (fun i =>
            ((List.finRange c).map (fun j => ((List.finRange n).map (fun v =>
              if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum)).sum)).sum :=
        congrArg List.sum (List.map_congr_left (fun u _ => swap_v u))
      rw [h1a, sum_map_swap]
      apply congrArg List.sum; apply List.map_congr_left; intro i _
      rw [sum_map_swap]
      apply congrArg List.sum; apply List.map_congr_left; intro j _
      by_cases hij : i = j
      · subst hij
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hz1 : ∀ u : Fin n, ((List.finRange n).map (fun v =>
            if diffVPair hc u v i i = true then (1 : Nat) else 0)).sum = 0 := by
          intro u
          have hz2 : ((List.finRange n).map (fun v => if diffVPair hc u v i i = true then (1 : Nat) else 0)).sum =
              ((List.finRange n).map (fun _ => (0 : Nat))).sum := by
            apply congrArg List.sum; apply List.map_congr_left; intro v _; dsimp [diffVPair]; simp
          rw [hz2, sum_map_zero]
        have hz3 : ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
            if diffVPair hc u v i i = true then (1 : Nat) else 0)).sum)).sum =
            ((List.finRange n).map (fun _ => (0 : Nat))).sum :=
          congrArg List.sum (List.map_congr_left (fun u _ => hz1 u))
        rw [hz3, sum_map_zero]
      · simp only [decide_eq_true hij, ↓reduceIte]
        have hu_congr : ((List.finRange n).map (fun u => ((List.finRange n).map (fun v =>
            if diffVPair hc u v i j = true then (1 : Nat) else 0)).sum)).sum =
            ((List.finRange n).map (fun u => if V' hc i u = true then s j else 0)).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro u _
          dsimp [diffVPair]
          simp only [decide_eq_true hij, Bool.true_and]
          by_cases hu : V' hc i u = true
          · simp only [hu, Bool.true_and, ↓reduceIte]
            dsimp [s, subsetCard]
            exact sum_map_ite_one (List.finRange n) (V' hc j)
          · have huf : V' hc i u = false := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact sum_map_zero _
        rw [hu_congr]
        clear hu_congr hij
        let sj := s j
        change ((List.finRange n).map (fun u => if V' hc i u = true then sj else 0)).sum = s i * sj
        dsimp [s, subsetCard]
        induction (List.finRange n) with
        | nil => simp
        | cons u us ihu =>
          rw [List.map_cons, List.sum_cons, List.countP_cons]
          by_cases hu : V' hc i u = true
          · simp only [hu, ↓reduceIte]; rw [ihu, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          · have huf := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]; rw [ihu]
    rw [h1, ← sum_map_add]
    have hcomb :
        ((List.finRange c).map (fun i =>
          ((List.finRange c).map (fun j => if decide (i ≠ j) = true then s i * s j else 0)).sum + s i * s i)).sum =
        ((List.finRange c).map (fun i =>
          ((List.finRange c).map (fun j => s i * s j)).sum)).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro i _
      have huniq := sum_map_unique (List.finRange c) (List.nodup_finRange c) i (List.mem_finRange i) (s i * s i)
      rw [← huniq, ← sum_map_add]
      apply congrArg List.sum; apply List.map_congr_left; intro j _
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    rw [hcomb]
    exact sum_map_mul_sum (List.finRange c) (List.finRange c) s s
  rw [hE_sum] at hsum_le
  dsimp [s] at hV_sum
  omega

/-! ## Section 10: Theorem 1E (`CompleteKPartite` Tightness Family) -/

def CompleteKPartite (k m : Nat) : SimpleGraph (k * m) where
  adj u v := decide (u.val / m ≠ v.val / m)
  symm u v := by simp [ne_comm]
  irrefl v := by simp

theorem completeKPartite_chromatic (k m : Nat) (_hk : 1 ≤ k) (hm : 1 ≤ m) :
    ChromaticLe (CompleteKPartite k m) k := by
  refine ⟨⟨fun u => ⟨u.val / m, (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr u.isLt⟩, fun u v hadj heq => ?_⟩⟩
  have hval : u.val / m = v.val / m := congrArg Fin.val heq
  dsimp [CompleteKPartite] at hadj
  exact (of_decide_eq_true hadj) hval

theorem completeKPartite_half_le (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nonempty (HalfMetricColoring (CompleteKPartite k m) k) := by
  rcases completeKPartite_chromatic k m hk hm with ⟨col⟩
  exact chromatic_implies_half col

theorem div_add_lt_eq (p m j : Nat) (hj : j < m) : (p * m + j) / m = p := by
  have hm : 0 < m := by omega
  let q := (p * m + j) / m
  let r := (p * m + j) % m
  have hdm : m * q + r = p * m + j := Nat.div_add_mod (p * m + j) m
  have hr : r < m := Nat.mod_lt (p * m + j) hm
  change q = p
  by_cases hlt : q < p
  · have hqp : q + 1 ≤ p := hlt
    have hm1 : m * (q + 1) ≤ m * p := Nat.mul_le_mul_left m hqp
    have : m * q + r < m * q + m := by omega
    rw [Nat.mul_succ] at hm1
    rw [Nat.mul_comm p m] at hdm
    omega
  · by_cases hgt : p < q
    · have hpq : p + 1 ≤ q := hgt
      have hm1 : m * (p + 1) ≤ m * q := Nat.mul_le_mul_left m hpq
      rw [Nat.mul_succ, Nat.mul_comm m p] at hm1
      omega
    · omega

theorem part_card_eq (k m p : Nat) (hm : 1 ≤ m) (hp : p < k) :
    subsetCard (fun v : Fin (k * m) => decide (v.val / m = p)) = m := by
  let S : Fin (k * m) → Bool := fun v => decide (v.val / m = p)
  let f : Fin m → Fin (k * m) := fun j => ⟨p * m + j.val, by
    have : p + 1 ≤ k := hp
    have hmul : (p + 1) * m ≤ k * m := Nat.mul_le_mul_right m this
    rw [Nat.succ_mul] at hmul
    have := j.isLt; omega⟩
  have hf_inj : ∀ j₁ j₂ : Fin m, f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ j₂ heq
    have hv := congrArg Fin.val heq
    dsimp [f] at hv; exact Fin.ext (by omega)
  let l1 := (List.finRange m).map f
  let l2 := (List.finRange (k * m)).filter S
  have hl1_nd : l1.Nodup := nodup_map_of_inj hf_inj (List.nodup_finRange m)
  have hl2_nd : l2.Nodup := nodup_filter S (List.nodup_finRange (k * m))
  have hl1_sub : ∀ v ∈ l1, v ∈ l2 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    dsimp [S, f]
    rw [div_add_lt_eq p m j.val j.isLt]
    simp
  have hl2_sub : ∀ v ∈ l2, v ∈ l1 := by
    intro v hv
    have hvS : S v = true := (List.mem_filter.mp hv).2
    have hdiv : v.val / m = p := of_decide_eq_true hvS
    have hm_pos : 0 < m := by omega
    apply List.mem_map.mpr
    refine ⟨⟨v.val % m, Nat.mod_lt v.val hm_pos⟩, List.mem_finRange _, ?_⟩
    apply Fin.ext
    dsimp [f]
    have hdm := Nat.div_add_mod v.val m
    rw [hdiv, Nat.mul_comm m p] at hdm
    exact hdm
  have hle1 := length_le_of_subset_nodup hl1_nd hl1_sub
  have hle2 := length_le_of_subset_nodup hl2_nd hl2_sub
  have hlen1 : l1.length = m := by dsimp [l1]; rw [List.length_map, List.length_finRange]
  have hlen2 : l2.length = subsetCard S := length_filter_eq_countP S (List.finRange (k * m))
  rw [← hlen2]; rw [hlen1] at hle1 hle2; omega

theorem part_indep_card_le (k m : Nat) (hm : 1 ≤ m) (S : Fin (k * m) → Bool)
    (hind : ∀ u v : Fin (k * m), (CompleteKPartite k m).adj u v = true → S u = true → S v = false) :
    subsetCard S ≤ m := by
  by_cases hex : ∃ v₀ : Fin (k * m), S v₀ = true
  · rcases hex with ⟨v₀, hv₀⟩
    let P : Fin (k * m) → Bool := fun v => decide (v.val / m = v₀.val / m)
    have hsub : ∀ v : Fin (k * m), S v = true → P v = true := by
      intro v hv
      apply Classical.byContradiction
      intro hne
      have hneq : v.val / m ≠ v₀.val / m := fun h => hne (decide_eq_true h)
      have hadj : (CompleteKPartite k m).adj v₀ v = true := decide_eq_true (fun h => hneq h.symm)
      have hvf := hind v₀ v hadj hv₀
      rw [hv] at hvf; simp at hvf
    have hm1 : subsetCard S ≤ subsetCard P := countP_mono hsub (List.finRange (k * m))
    have hp_lt : v₀.val / m < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr v₀.isLt
    have hpc := part_card_eq k m (v₀.val / m) hm hp_lt
    exact Nat.le_trans hm1 (Nat.le_of_eq hpc)
  · have hzero : subsetCard S = 0 := by
      apply Classical.byContradiction
      intro hnz
      rcases exists_mem_of_countP_pos (Nat.pos_of_ne_zero hnz) with ⟨v, _, hv⟩
      exact hex ⟨v, hv⟩
    omega

theorem two_mul_edgeCount_completeKPartite (k m : Nat) (_hk : 1 ≤ k) (hm : 1 ≤ m) :
    2 * edgeCount (CompleteKPartite k m) = k * (k - 1) * m * m := by
  have hs := (sum_degOn_eq_two_mul_edgeCountOn (CompleteKPartite k m).adj
    (CompleteKPartite k m).symm (CompleteKPartite k m).irrefl (fun _ => true)).symm
  dsimp [edgeCount]
  rw [hs]
  have hdeg_all : ∀ u : Fin (k * m),
      (if true = true then degOn (CompleteKPartite k m).adj (fun _ => true) u else 0) = (k - 1) * m := by
    intro u
    simp only [↓reduceIte, degOn]
    let p : Fin (k * m) → Bool := fun v => decide (v.val / m = u.val / m)
    have hcongr : (List.finRange (k * m)).countP (fun v => true && (CompleteKPartite k m).adj u v) =
        (List.finRange (k * m)).countP (fun v => !p v) := by
      apply countP_congr_mem
      intro v _
      dsimp [CompleteKPartite, p]
      by_cases h : u.val / m = v.val / m <;> simp [h, eq_comm]
    rw [hcongr]
    have hcomp := countP_complement p (List.finRange (k * m))
    rw [List.length_finRange] at hcomp
    have hpc : (List.finRange (k * m)).countP p = m :=
      part_card_eq k m (u.val / m) hm ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr u.isLt)
    have hkm : k * m - m = (k - 1) * m := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.succ_mul]
    omega
  have hmap : ((List.finRange (k * m)).map (fun u =>
      if true = true then degOn (CompleteKPartite k m).adj (fun _ => true) u else 0)).sum =
      ((List.finRange (k * m)).map (fun _ => (k - 1) * m)).sum :=
    congrArg List.sum (List.map_congr_left (fun u _ => hdeg_all u))
  rw [hmap, sum_map_const, List.length_finRange]
  ac_rfl

theorem obj_step_eq (S Q x : Int) :
    ((S + x) * (S + x) - (Q + x * x) - 2 * (S + x)) =
    (S * S - Q - 2 * S) + x * (2 * S - 2) := by
  have h1 : (S + x) * (S + x) = S * S + 2 * (S * x) + x * x := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have : x * S = S * x := Int.mul_comm x S
    omega
  have h2 : 2 * (S + x) = 2 * S + 2 * x := Int.mul_add 2 S x
  have h3 : x * (2 * S - 2) = 2 * (S * x) - 2 * x := by
    rw [Int.mul_sub]; have : x * (2 * S) = 2 * (S * x) := by ac_rfl
    rw [this, Int.mul_comm x 2]
  rw [h1, h2, h3]; omega

def listObj (l : List Int) : Int :=
  l.sum * l.sum - (l.map (fun x => x * x)).sum - 2 * l.sum

theorem listObj_perm_append_cons (a : List Int) (x : Int) (b : List Int) :
    listObj (a ++ x :: b) = listObj (x :: (a ++ b)) := by
  have hs : (a ++ x :: b).sum = (x :: (a ++ b)).sum := by
    simp only [List.sum_append, List.sum_cons]; omega
  have hq : ((a ++ x :: b).map (fun y => y * y)).sum = ((x :: (a ++ b)).map (fun y => y * y)).sum := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
  change (a ++ x :: b).sum * (a ++ x :: b).sum - ((a ++ x :: b).map (fun y => y * y)).sum - 2 * (a ++ x :: b).sum =
      (x :: (a ++ b)).sum * (x :: (a ++ b)).sum - ((x :: (a ++ b)).map (fun y => y * y)).sum - 2 * (x :: (a ++ b)).sum
  rw [hs, hq]

theorem listObj_cons_eq (x : Int) (r : List Int) :
    listObj (x :: r) = listObj r + x * (2 * r.sum - 2) := by
  change (x :: r).sum * (x :: r).sum - ((x :: r).map (fun y => y * y)).sum - 2 * (x :: r).sum =
      r.sum * r.sum - (r.map (fun y => y * y)).sum - 2 * r.sum + x * (2 * r.sum - 2)
  rw [List.sum_cons, List.map_cons, List.sum_cons, Int.add_comm x r.sum, Int.add_comm (x * x)]
  exact obj_step_eq r.sum (r.map (fun y => y * y)).sum x

theorem listObj_corner_bound (m : Int) (hm : 0 ≤ m) (a b : List Int)
    (ha : ∀ x ∈ a, x = 0 ∨ x = m) (hb : ∀ x ∈ b, 0 ≤ x ∧ x ≤ m) :
    ∃ l : List Int, l.length = a.length + b.length ∧ (∀ x ∈ l, x = 0 ∨ x = m) ∧ listObj (a ++ b) ≤ listObj l := by
  induction b generalizing a with
  | nil => exact ⟨a, by simp, ha, by simp⟩
  | cons x bs ih =>
    have hx := hb x List.mem_cons_self
    have hbs : ∀ y ∈ bs, 0 ≤ y ∧ y ≤ m := fun y hy => hb y (List.mem_cons_of_mem x hy)
    have hperm := listObj_perm_append_cons a x bs
    have hcons := listObj_cons_eq x (a ++ bs)
    by_cases hsum : 2 * (a ++ bs).sum ≤ 2
    · have hle_step : listObj (x :: (a ++ bs)) ≤ listObj (0 :: (a ++ bs)) := by
        rw [hcons, listObj_cons_eq]
        have hnonpos : x * (2 * (a ++ bs).sum - 2) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos hx.1 (by omega)
        simp only [Int.zero_mul, Int.add_zero]
        omega
      have ha' : ∀ y ∈ (0 :: a), y = 0 ∨ y = m := by
        intro y hy; rcases List.mem_cons.mp hy with rfl | hmem
        · exact Or.inl rfl
        · exact ha y hmem
      rcases ih (0 :: a) ha' hbs with ⟨l, hlen, hmem, hle⟩
      refine ⟨l, by simp [hlen]; omega, hmem, ?_⟩
      have hEq : (0 :: (a ++ bs)) = ((0 :: a) ++ bs) := rfl
      rw [hperm]; exact Int.le_trans hle_step (hEq ▸ hle)
    · have hle_step : listObj (x :: (a ++ bs)) ≤ listObj (m :: (a ++ bs)) := by
        rw [hcons, listObj_cons_eq]
        have hdiff : 0 ≤ (m - x) * (2 * (a ++ bs).sum - 2) :=
          Int.mul_nonneg (by omega) (by omega)
        have hm_sub : (m - x) * (2 * (a ++ bs).sum - 2) =
            m * (2 * (a ++ bs).sum - 2) - x * (2 * (a ++ bs).sum - 2) := Int.sub_mul _ _ _
        omega
      have ha' : ∀ y ∈ (m :: a), y = 0 ∨ y = m := by
        intro y hy; rcases List.mem_cons.mp hy with rfl | hmem
        · exact Or.inr rfl
        · exact ha y hmem
      rcases ih (m :: a) ha' hbs with ⟨l, hlen, hmem, hle⟩
      refine ⟨l, by simp [hlen]; omega, hmem, ?_⟩
      have hEq : (m :: (a ++ bs)) = ((m :: a) ++ bs) := rfl
      rw [hperm]; exact Int.le_trans hle_step (hEq ▸ hle)

theorem corner_list_eval (m : Int) (_hm : 0 ≤ m) (l : List Int) (hl : ∀ x ∈ l, x = 0 ∨ x = m) :
    ∃ p : Nat, p ≤ l.length ∧
      listObj l = (p : Int) * (((p : Int) - 1) * m - 2) * m := by
  have hcount_eval : ∀ (u : List Int), (∀ y ∈ u, y = 0 ∨ y = m) →
      ∃ q : Nat, q ≤ u.length ∧ u.sum = (q : Int) * m ∧ (u.map (fun y => y * y)).sum = (q : Int) * (m * m) := by
    intro u hu
    induction u with
    | nil => exact ⟨0, by simp, by simp, by simp⟩
    | cons z zs ihz =>
      rcases ihz (fun y hy => hu y (List.mem_cons_of_mem z hy)) with ⟨q, hq_le, hzs, hzq⟩
      rcases hu z List.mem_cons_self with rfl | rfl
      · exact ⟨q, by simp; omega, by simp [hzs], by simp [hzq]⟩
      · refine ⟨q + 1, by simp; omega, ?_, ?_⟩
        · simp only [List.sum_cons, hzs]; push_cast; rw [Int.add_mul, Int.one_mul]; omega
        · simp only [List.map_cons, List.sum_cons, hzq]; push_cast; rw [Int.add_mul, Int.one_mul]; omega
  rcases hcount_eval l hl with ⟨q, hq_le, hs, hsq⟩
  refine ⟨q, hq_le, ?_⟩
  change l.sum * l.sum - (l.map (fun y => y * y)).sum - 2 * l.sum =
      (q : Int) * (((q : Int) - 1) * m - 2) * m
  rw [hs, hsq]
  have e1 : ((q : Int) * m) * ((q : Int) * m) = (q : Int) * (q : Int) * m * m := by ac_rfl
  have e2 : (q : Int) * (m * m) = (q : Int) * m * m := by ac_rfl
  have e3 : 2 * ((q : Int) * m) = 2 * ((q : Int) * m) := rfl
  have e4 : (q : Int) * (((q : Int) - 1) * m - 2) * m =
      (q : Int) * (q : Int) * m * m - (q : Int) * m * m - 2 * ((q : Int) * m) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]
    have a1 : (q : Int) * ((q : Int) * m) * m = (q : Int) * (q : Int) * m * m := by ac_rfl
    have a3 : (q : Int) * 2 * m = 2 * ((q : Int) * m) := by ac_rfl
    rw [a1, a3]
  rw [e1, e2, e4]

theorem natCast_le_natCast {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) := Int.ofNat_le.mpr h

theorem kpartite_poly_p0 (k m : Int) :
    k * (k - 1) * m * m - 2 * (k - 1) * (k * m - 1) =
    (k - 1) * (k * m * (m - 2) + 2) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]
  have a1 : k * (k * m * m) = k * k * m * m := by ac_rfl
  have a2 : 2 * k * (k * m) = 2 * (k * k * m) := by ac_rfl
  have a3 : k * (k * m * 2) = 2 * (k * k * m) := by ac_rfl
  have a4 : k * m * 2 = 2 * (k * m) := by ac_rfl
  have a5 : k * 2 = 2 * k := Int.mul_comm k 2
  rw [a1, a2, a3, a4, a5]; omega

theorem kpartite_poly_pc (k m : Int) :
    k * (k - 1) * m * m - (2 * (k - 1) * (k * m - 1) + (k - 1) * (((k - 1 - 1) * m - 2)) * m) =
    2 * (k - 1) * (m * (m - (k - 1)) + 1) := by
  have hc2 : k - 1 - 1 = k - 2 := by omega
  rw [hc2]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]
  have b0 : 2 * m * m = 2 * (m * m) := by ac_rfl
  have a1 : k * m * m = k * (m * m) := by ac_rfl
  have a2 : k * (k * m) * m = k * k * m * m := by ac_rfl
  have a3 : k * (2 * m) * m = 2 * (k * (m * m)) := by ac_rfl
  have a4 : 2 * k * (m * m) = 2 * (k * (m * m)) := by ac_rfl
  have a5 : 2 * k * (k * m) = 2 * (k * k * m) := by ac_rfl
  have a6 : 2 * k * (m * k) = 2 * (k * k * m) := by ac_rfl
  have a7 : 2 * (m * k) = 2 * (k * m) := by ac_rfl
  have a8 : k * 2 * m = 2 * (k * m) := by ac_rfl
  have a9 : 2 * k * m = 2 * (k * m) := by ac_rfl
  rw [b0, a1, a2, a3, a4, a5, a6, a7, a8, a9]; omega

theorem completeKPartite_tight (k m : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) (hkm : k - 1 ≤ m) :
    Nonempty (HalfMetricColoring (CompleteKPartite k m) k) ∧
    ¬ Nonempty (HalfMetricColoring (CompleteKPartite k m) (k - 1)) := by
  refine ⟨completeKPartite_half_le k m (by omega) (by omega), fun ⟨hc⟩ => ?_⟩
  let c := k - 1
  let n := k * m
  have hc_pos : 1 ≤ c := by omega
  have hdec := two_mul_edgeCount_le_decomp hc
  have hind_V' : ∀ (i : Fin c) (u v : Fin (k * m)),
      (CompleteKPartite k m).adj u v = true → V' hc i u = true → V' hc i v = false := by
    intro i u v hadj hu
    apply Classical.byContradiction
    intro hvne
    have hvf := Vbool_indep hc i (V'_sub_Vbool hc hu) (V'_sub_Vbool hc (bool_true_of_ne_false hvne))
    rw [hadj] at hvf; simp at hvf
  have hforest_bound : ∀ i : Fin c, edgeCountOn (Ebool hc i) (fun _ => true) ≤ n - subsetCard (V' hc i) - 1 := by
    intro i
    rw [edgeCountOn_V' hc i]
    have hcomp := countP_complement (V' hc i) (List.finRange (k * m))
    rw [List.length_finRange] at hcomp
    have hs_le : subsetCard (V' hc i) ≤ m := part_indep_card_le k m (by omega) (V' hc i) (hind_V' i)
    have hcardU : subsetCard (fun v => !V' hc i v) = n - subsetCard (V' hc i) := by
      dsimp [subsetCard, n] at hcomp ⊢; omega
    have hgt0 : 0 < n - subsetCard (V' hc i) := by
      have hm2 : m + m ≤ k * m := Nat.le_trans (Nat.le_of_eq (by omega : m + m = 2 * m)) (Nat.mul_le_mul_right m hk)
      dsimp [n] at hcardU ⊢; omega
    have hfb := forest_edge_bound (Ebool_symm hc i) (Ebool_irrefl hc i) (Ebool_forest_deg1 hc i)
      (n - subsetCard (V' hc i)) (fun v => !V' hc i v) hcardU hgt0
    omega
  have hsum_forest :
      ((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum +
      2 * ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum ≤
      2 * c * (n - 1) := by
    have hs_le_n : ∀ i : Fin c, 2 * edgeCountOn (Ebool hc i) (fun _ => true) + 2 * subsetCard (V' hc i) ≤ 2 * (n - 1) := by
      intro i
      have hi1 := hforest_bound i
      have hi2 : subsetCard (V' hc i) ≤ m := part_indep_card_le k m (by omega) (V' hc i) (hind_V' i)
      have hm2 : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
      omega
    have hsum1 :
        ((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true) + 2 * subsetCard (V' hc i))).sum ≤
        ((List.finRange c).map (fun _ => 2 * (n - 1))).sum :=
      sum_map_le_sum_map (List.finRange c) _ _ (fun i _ => hs_le_n i)
    rw [sum_map_add] at hsum1
    rw [sum_map_const, List.length_finRange] at hsum1
    have h2S : ((List.finRange c).map (fun i => 2 * subsetCard (V' hc i))).sum =
        2 * ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum := by
      clear hsum1 hs_le_n hforest_bound hdec
      induction (List.finRange c) with
      | nil => simp
      | cons i is ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have hmul : c * (2 * (n - 1)) = 2 * c * (n - 1) := by ac_rfl
    omega
  let lint : List Int := (List.finRange c).map (fun i => (subsetCard (V' hc i) : Int))
  have hlint_len : lint.length = c := by dsimp [lint]; rw [List.length_map, List.length_finRange]
  have hlint_sum : lint.sum = (((List.finRange c).map (fun i => subsetCard (V' hc i))).sum : Int) := by
    dsimp [lint]; clear hsum_forest hforest_bound hdec
    induction (List.finRange c) with
    | nil => simp
    | cons i is ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl
  have hlint_sq : (lint.map (fun x => x * x)).sum =
      (((List.finRange c).map (fun i => subsetCard (V' hc i) * subsetCard (V' hc i))).sum : Int) := by
    dsimp [lint]; clear hsum_forest hforest_bound hdec hlint_sum
    induction (List.finRange c) with
    | nil => simp
    | cons i is ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl
  have hb_lint : ∀ x ∈ lint, (0 : Int) ≤ x ∧ x ≤ (m : Int) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    have hs_le : subsetCard (V' hc i) ≤ m := part_indep_card_le k m (by omega) (V' hc i) (hind_V' i)
    omega
  have hnil : ([] ++ lint) = lint := rfl
  rcases listObj_corner_bound (m : Int) (by omega) [] lint (fun _ h => by simp at h) hb_lint with
    ⟨lc, hlc_len, hlc_mem, hlc_le⟩
  rw [hnil] at hlc_le
  rcases corner_list_eval (m : Int) (by omega) lc hlc_mem with ⟨p, hp_le, hlc_eq⟩
  have hp_le_c : p ≤ c := by simp at hlc_len; omega
  have hbound_int : (2 * edgeCount (CompleteKPartite k m) : Int) ≤
      2 * (c : Int) * ((n : Int) - 1) + (p : Int) * (((p : Int) - 1) * (m : Int) - 2) * (m : Int) := by
    have hdec_int : (2 * edgeCount (CompleteKPartite k m) : Int) + (lint.map (fun x => x * x)).sum ≤
        (((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum : Int) +
        lint.sum * lint.sum := by
      have hof : (((2 * edgeCount (CompleteKPartite k m) +
          ((List.finRange c).map (fun i => subsetCard (V' hc i) * subsetCard (V' hc i))).sum : Nat) : Int)) ≤
          ((((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum +
            ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum *
            ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum : Nat) : Int) :=
        natCast_le_natCast hdec
      push_cast at hof; rw [← hlint_sum, ← hlint_sq] at hof; exact hof
    have hn_ge1 : 1 ≤ n := by
      have : 2 * 2 ≤ k * m := Nat.mul_le_mul hk hm
      omega
    have hfor_int : (((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum : Int) +
        2 * lint.sum ≤ 2 * (c : Int) * ((n : Int) - 1) := by
      have h1 := natCast_le_natCast hsum_forest
      have hncast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
      push_cast at h1; rw [hncast] at h1; rw [hlint_sum]; exact h1
    have hobj_le : listObj lint ≤ (p : Int) * (((p : Int) - 1) * (m : Int) - 2) * (m : Int) := by
      rw [← hlc_eq]; exact hlc_le
    dsimp [listObj] at hobj_le
    omega
  have hedges_int : (2 * edgeCount (CompleteKPartite k m) : Int) =
      (k : Int) * ((k : Int) - 1) * (m : Int) * (m : Int) := by
    have hnat := two_mul_edgeCount_completeKPartite k m (by omega) (by omega)
    have h1 : ((2 * edgeCount (CompleteKPartite k m) : Nat) : Int) = ((k * (k - 1) * m * m : Nat) : Int) :=
      congrArg Nat.cast hnat
    have hkcast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    push_cast at h1; rw [hkcast] at h1; exact h1
  rw [hedges_int] at hbound_int
  have hccast : (c : Int) = (k : Int) - 1 := Int.ofNat_sub (by omega : 1 ≤ k)
  have hncast : (n : Int) = (k : Int) * (m : Int) := rfl
  by_cases hneg : ((p : Int) - 1) * (m : Int) - 2 ≤ 0
  · have hnonpos : ((p : Int) * (((p : Int) - 1) * (m : Int) - 2)) * (m : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg) (by omega)
    have hstrict : 0 < (k : Int) * ((k : Int) - 1) * (m : Int) * (m : Int) - 2 * (c : Int) * ((n : Int) - 1) := by
      rw [hccast, hncast, kpartite_poly_p0]
      have hkm0 : (0 : Int) ≤ (k : Int) * (m : Int) * ((m : Int) - 2) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      exact Int.mul_pos (by omega) (by omega)
    omega
  · have hpos : 0 ≤ ((p : Int) - 1) * (m : Int) - 2 := by omega
    have hmon1 : ((p : Int) - 1) * (m : Int) - 2 ≤ ((c : Int) - 1) * (m : Int) - 2 := by
      have : ((p : Int) - 1) * (m : Int) ≤ ((c : Int) - 1) * (m : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hmon2 : (p : Int) * (((p : Int) - 1) * (m : Int) - 2) ≤ (c : Int) * (((c : Int) - 1) * (m : Int) - 2) := by
      have h1 : (p : Int) * (((p : Int) - 1) * (m : Int) - 2) ≤ (p : Int) * (((c : Int) - 1) * (m : Int) - 2) :=
        Int.mul_le_mul_of_nonneg_left hmon1 (by omega)
      have h2 : (p : Int) * (((c : Int) - 1) * (m : Int) - 2) ≤ (c : Int) * (((c : Int) - 1) * (m : Int) - 2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have hmon3 : (p : Int) * (((p : Int) - 1) * (m : Int) - 2) * (m : Int) ≤
        (c : Int) * (((c : Int) - 1) * (m : Int) - 2) * (m : Int) :=
      Int.mul_le_mul_of_nonneg_right hmon2 (by omega)
    have hstrict : 0 < (k : Int) * ((k : Int) - 1) * (m : Int) * (m : Int) -
        (2 * (c : Int) * ((n : Int) - 1) + (c : Int) * (((c : Int) - 1) * (m : Int) - 2) * (m : Int)) := by
      rw [hccast, hncast, kpartite_poly_pc]
      have hmc : (0 : Int) ≤ (m : Int) * ((m : Int) - ((k : Int) - 1)) :=
        Int.mul_nonneg (by omega) (by have : ((k - 1 : Nat) : Int) = (k : Int) - 1 := Int.ofNat_sub (by omega); omega)
      exact Int.mul_pos (by omega) (by omega)
    omega

/-! ## Section 11: Theorem 3A (Turán–Forest Edge Bound) -/

theorem mul_self_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hnx hnx
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
    exact hmul

theorem sq_diff_sum_eq (x : Int) (xs : List Int) :
    (xs.map (fun y => (x - y) * (x - y))).sum =
    (xs.length : Int) * (x * x) - 2 * (x * xs.sum) + (xs.map (fun y => y * y)).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    have hsq : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : y * x = x * y := Int.mul_comm y x
      omega
    have hmul1 : ((ys.length + 1 : Nat) : Int) * (x * x) = (ys.length : Int) * (x * x) + x * x := by
      push_cast; rw [Int.add_mul, Int.one_mul]
    have hmul2 : 2 * (x * (y + ys.sum)) = 2 * (x * y) + 2 * (x * ys.sum) := by
      rw [Int.mul_add, Int.mul_add]
    rw [hsq, hmul1, hmul2]; omega

theorem cauchy_schwarz_int (l : List Int) :
    l.sum * l.sum ≤ (l.length : Int) * (l.map (fun x => x * x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    have hnn : 0 ≤ (xs.map (fun y => (x - y) * (x - y))).sum := by
      clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        have := mul_self_nonneg_int (x - y)
        omega
    rw [sq_diff_sum_eq x xs] at hnn
    have eL : (x + xs.sum) * (x + xs.sum) = x * x + 2 * (x * xs.sum) + xs.sum * xs.sum := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : xs.sum * x = x * xs.sum := Int.mul_comm xs.sum x
      omega
    have eR : ((xs.length + 1 : Nat) : Int) * (x * x + (xs.map (fun y => y * y)).sum) =
        (xs.length : Int) * (x * x) + (xs.length : Int) * (xs.map (fun y => y * y)).sum + x * x +
        (xs.map (fun y => y * y)).sum := by
      push_cast; rw [Int.add_mul, Int.mul_add, Int.one_mul]; omega
    rw [eL, eR]; omega

/-- **Theorem 3A (Turán–Forest Edge Bound)**:
`2 c m ≤ (c - 1) n² + 2 c² (n - 1)` for every graph with `χ_{1/2}(Γ(G)) ≤ c`. -/
theorem turan_forest_edge_bound {n c : Nat} (hc_pos : 1 ≤ c) {G : SimpleGraph n}
    (hc : HalfMetricColoring G c) :
    2 * c * edgeCount G ≤ (c - 1) * (n * n) + 2 * (c * c) * (n - 1) := by
  cases n with
  | zero =>
    have hm0 : edgeCount G = 0 := by simp [edgeCount, edgeCountOn]
    rw [hm0]; simp
  | succ m' =>
    let n := m' + 1
    have hn : 1 ≤ n := by omega
    have hdec := two_mul_edgeCount_le_decomp hc
    have hforest : ((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum ≤
        2 * c * (n - 1) := by
      have hle : ((List.finRange c).map (fun i => 2 * edgeCountOn (Ebool hc i) (fun _ => true))).sum ≤
          ((List.finRange c).map (fun _ => 2 * (n - 1))).sum := by
        apply sum_map_le_sum_map
        intro i _
        have hfb := forest_edge_bound (Ebool_symm hc i) (Ebool_irrefl hc i) (Ebool_forest_deg1 hc i)
          n (fun _ => true) (by simp [subsetCard, n]) (by omega)
        omega
      rw [sum_map_const, List.length_finRange] at hle
      have : c * (2 * (n - 1)) = 2 * c * (n - 1) := by ac_rfl
      omega
    let lint : List Int := (List.finRange c).map (fun i => (subsetCard (V' hc i) : Int))
    have hlint_len : lint.length = c := by dsimp [lint]; rw [List.length_map, List.length_finRange]
    have hlint_sum : lint.sum = (((List.finRange c).map (fun i => subsetCard (V' hc i))).sum : Int) := by
      dsimp [lint]; clear hdec hforest
      induction (List.finRange c) with
      | nil => simp
      | cons i is ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl
    have hlint_sq : (lint.map (fun x => x * x)).sum =
        (((List.finRange c).map (fun i => subsetCard (V' hc i) * subsetCard (V' hc i))).sum : Int) := by
      dsimp [lint]; clear hdec hforest hlint_sum
      induction (List.finRange c) with
      | nil => simp
      | cons i is ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; rfl
    have hcs := cauchy_schwarz_int lint
    rw [hlint_len] at hcs
    have hS_le_n : lint.sum ≤ (n : Int) := by
      rw [hlint_sum]; exact Int.ofNat_le.mpr (sum_V'_le_n hc)
    have hSS_le_nn : lint.sum * lint.sum ≤ (n : Int) * (n : Int) := by
      have hS0 : 0 ≤ lint.sum := by
        rw [hlint_sum]; exact Int.natCast_nonneg _
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hS_le_n hS0)
        (Int.mul_le_mul_of_nonneg_right hS_le_n (by omega))
    have hdec_int : (2 * edgeCount G : Int) + (lint.map (fun x => x * x)).sum ≤
        2 * (c : Int) * ((n : Int) - 1) + lint.sum * lint.sum := by
      have hnat : 2 * edgeCount G + ((List.finRange c).map (fun i => subsetCard (V' hc i) * subsetCard (V' hc i))).sum ≤
          2 * c * (n - 1) + ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum *
          ((List.finRange c).map (fun i => subsetCard (V' hc i))).sum := by omega
      have hint := Int.ofNat_le.mpr hnat
      have hncast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := Int.ofNat_sub hn
      push_cast at hint; rw [hncast, ← hlint_sum, ← hlint_sq] at hint; exact hint
    have hmul_c : (c : Int) * ((2 * edgeCount G : Int) + (lint.map (fun x => x * x)).sum) ≤
        (c : Int) * (2 * (c : Int) * ((n : Int) - 1) + lint.sum * lint.sum) :=
      Int.mul_le_mul_of_nonneg_left hdec_int (by omega)
    rw [Int.mul_add, Int.mul_add] at hmul_c
    have hcm : (c : Int) * (2 * (edgeCount G : Int)) = (2 * c * edgeCount G : Int) := by
      push_cast; ac_rfl
    have hcs_mul : ((c : Int) - 1) * (lint.sum * lint.sum) ≤ ((c : Int) - 1) * ((n : Int) * (n : Int)) :=
      Int.mul_le_mul_of_nonneg_left hSS_le_nn (by omega)
    have hsplit : (c : Int) * (lint.sum * lint.sum) = lint.sum * lint.sum + ((c : Int) - 1) * (lint.sum * lint.sum) := by
      rw [Int.sub_mul, Int.one_mul]; omega
    have hcc : (c : Int) * (2 * (c : Int) * ((n : Int) - 1)) = 2 * ((c : Int) * (c : Int)) * ((n : Int) - 1) := by ac_rfl
    have hmain_int : ((2 * c * edgeCount G : Nat) : Int) ≤
        (((c - 1) * (n * n) + 2 * (c * c) * (n - 1) : Nat) : Int) := by
      have hccast : ((c - 1 : Nat) : Int) = (c : Int) - 1 := Int.ofNat_sub hc_pos
      have hncast : ((n - 1 : Nat) : Int) = (n : Int) - 1 := Int.ofNat_sub hn
      push_cast; rw [hccast, hncast]; rw [hsplit, hcc] at hmul_c
      have hc2 : (c : Int) * (2 * (edgeCount G : Int)) = 2 * (c : Int) * (edgeCount G : Int) := by ac_rfl
      omega
    exact Int.ofNat_le.mp hmain_int

/-! ## Section 12: Theorem 3B (Exception-Free Continuous Brooks Theorem & `K_5` Witness) -/

namespace RatQ

theorem zero_lt_quarter : zero < quarter := by rw [lt_iff]; dsimp [zero, quarter, ofInt, mkQ]; omega
theorem quarter_lt_one : quarter < one := by rw [lt_iff]; dsimp [quarter, one, ofInt, mkQ]; omega
theorem zero_lt_threeQuarters : zero < threeQuarters := by rw [lt_iff]; dsimp [zero, threeQuarters, ofInt, mkQ]; omega
theorem threeQuarters_lt_one : threeQuarters < one := by rw [lt_iff]; dsimp [threeQuarters, one, ofInt, mkQ]; omega

theorem cov_threeQuarters_of_gt_half {x : RatQ} (h1 : half < x) (h2 : x ≤ one) :
    x ≤ add threeQuarters half ∧ threeQuarters ≤ add x half := by
  rw [lt_iff] at h1; rw [le_iff] at h2 ⊢; rw [le_iff]
  dsimp [add, threeQuarters, half, one, ofInt, mkQ] at h1 h2 ⊢
  push_cast at h1 h2 ⊢; simp only [Int.one_mul, Int.mul_one] at h1 h2 ⊢
  constructor
  · omega
  · have e1 : (x.num * 2 + (x.den : Int)) * 4 = 8 * x.num + 4 * (x.den : Int) := by
      rw [Int.add_mul]; ac_rfl
    have e2 : 3 * ((x.den : Int) * 2) = 6 * (x.den : Int) := by ac_rfl
    rw [e1, e2]; omega

theorem cov_threeQuarters_of_ge_quarter {x : RatQ} (h1 : quarter < x) (h2 : x ≤ one) :
    x ≤ add threeQuarters half ∧ threeQuarters ≤ add x half := by
  rw [lt_iff] at h1; rw [le_iff] at h2 ⊢; rw [le_iff]
  dsimp [add, threeQuarters, quarter, half, one, ofInt, mkQ] at h1 h2 ⊢
  push_cast at h1 h2 ⊢; simp only [Int.one_mul, Int.mul_one] at h1 h2 ⊢
  constructor
  · omega
  · have e1 : (x.num * 2 + (x.den : Int)) * 4 = 8 * x.num + 4 * (x.den : Int) := by
      rw [Int.add_mul]; ac_rfl
    have e2 : 3 * ((x.den : Int) * 2) = 6 * (x.den : Int) := by ac_rfl
    rw [e1, e2]; omega

theorem cov_quarter_of_le_threeQuarters {x : RatQ} (h1 : zero ≤ x) (h2 : x ≤ threeQuarters) :
    x ≤ add quarter half ∧ quarter ≤ add x half := by
  rw [le_iff] at h1 h2 ⊢; rw [le_iff]
  dsimp [add, quarter, threeQuarters, half, zero, ofInt, mkQ] at h1 h2 ⊢
  push_cast at h1 h2 ⊢; simp only [Int.one_mul, Int.mul_one, Int.zero_mul] at h1 h2 ⊢
  constructor
  · omega
  · have e1 : (x.num * 2 + (x.den : Int)) * 4 = 8 * x.num + 4 * (x.den : Int) := by
      rw [Int.add_mul]; ac_rfl
    have e2 : ((x.den : Int) * 2) = 2 * (x.den : Int) := by ac_rfl
    rw [e1, e2]; omega

theorem add_quarter_le_half_of_le {x : RatQ} (h : x ≤ quarter) : add quarter x ≤ half := by
  rw [le_iff] at h ⊢
  dsimp [add, quarter, half, mkQ] at h ⊢
  push_cast at h ⊢; simp only [Int.one_mul, Int.add_mul] at h ⊢
  have e1 : (x.den : Int) * 2 = 2 * (x.den : Int) := by ac_rfl
  have e2 : x.num * 4 * 2 = 8 * x.num := by ac_rfl
  have e3 : 4 * (x.den : Int) = 4 * (x.den : Int) := rfl
  rw [e1, e2]; omega

theorem add_one_sub_threeQuarters_le_half {x : RatQ} (h : threeQuarters < x) :
    add (sub one threeQuarters) (sub one x) ≤ half := by
  rw [lt_iff] at h; rw [le_iff]
  dsimp [add, sub, neg, threeQuarters, one, half, ofInt, mkQ] at h ⊢
  push_cast at h ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at h ⊢
  have a1 : (x.den : Int) * 4 * 2 = 8 * (x.den : Int) := by ac_rfl
  have a2 : x.num * 4 * 2 = 8 * x.num := by ac_rfl
  rw [a1, a2]; omega

theorem cov_half_unit {x : RatQ} (h1 : zero ≤ x) (h2 : x ≤ one) :
    x ≤ add half half ∧ half ≤ add x half := by
  rw [le_iff] at h1 h2 ⊢; rw [le_iff]
  dsimp [add, half, zero, one, ofInt, mkQ] at h1 h2 ⊢
  push_cast at h1 h2 ⊢; simp only [Int.one_mul, Int.mul_one, Int.zero_mul] at h1 h2 ⊢
  constructor
  · omega
  · have e1 : (x.num * 2 + (x.den : Int)) * 2 = 4 * x.num + 2 * (x.den : Int) := by
      rw [Int.add_mul]; ac_rfl
    have e2 : (x.den : Int) * 2 = 2 * (x.den : Int) := by ac_rfl
    rw [e1, e2]; omega

end RatQ

def OddCycle (k : Nat) : SimpleGraph (2 * k + 1) where
  adj u v :=
    let d := if u.val ≤ v.val then v.val - u.val else u.val - v.val
    decide (u ≠ v ∧ (d = 1 ∨ d = 2 * k))
  symm u v := by
    dsimp
    by_cases h : u.val ≤ v.val <;> by_cases h2 : v.val ≤ u.val
    · have : u = v := Fin.ext (by omega)
      subst this; simp
    · have hu : ¬ (v.val ≤ u.val) := h2
      have eqv : u ≠ v ↔ v ≠ u := ne_comm
      simp [h, hu, eqv]
    · have eqv : u ≠ v ↔ v ≠ u := ne_comm
      simp [h, h2, eqv]
    · omega
  irrefl v := by simp

theorem oddCycle_half_two (k : Nat) (hk : 1 ≤ k) :
    Nonempty (HalfMetricColoring (OddCycle k) 2) := by
  let v0 : Fin (2 * k + 1) := ⟨0, by omega⟩
  let vLast : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  let vPrev : Fin (2 * k + 1) := ⟨2 * k - 1, by omega⟩
  have hadj0 : (OddCycle k).adj v0 vLast = true := by
    dsimp [OddCycle, v0, vLast]; simp [Fin.ext_iff]; omega
  have hlt0 : v0.val < vLast.val := by dsimp [v0, vLast]; omega
  have hadj1 : (OddCycle k).adj vPrev vLast = true := by
    dsimp [OddCycle, vPrev, vLast]; simp [Fin.ext_iff]; omega
  have hlt1 : vPrev.val < vLast.val := by dsimp [vPrev, vLast]; omega
  let e0 : BallPos (OddCycle k) :=
    BallPos.edge vPrev vLast hadj1 hlt1 RatQ.threeQuarters RatQ.zero_lt_threeQuarters RatQ.threeQuarters_lt_one
  let e1 : BallPos (OddCycle k) :=
    BallPos.edge v0 vLast hadj0 hlt0 RatQ.threeQuarters RatQ.zero_lt_threeQuarters RatQ.threeQuarters_lt_one
  let evenVs : List (BallPos (OddCycle k)) :=
    (List.finRange k).map (fun j => BallPos.vertex ⟨2 * j.val, by have := j.isLt; omega⟩)
  let oddVs : List (BallPos (OddCycle k)) :=
    (List.finRange k).map (fun j => BallPos.vertex ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
  let balls : Fin 2 → List (BallPos (OddCycle k)) := fun i =>
    if i.val = 0 then e0 :: evenVs else e1 :: oddVs
  have heven_nd : evenVs.Nodup := by
    apply nodup_map_of_inj _ (List.nodup_finRange k)
    intro j₁ j₂ h
    have hv := congrArg (fun | BallPos.vertex w => w.val | _ => 0) h
    dsimp at hv; exact Fin.ext (by omega)
  have hodd_nd : oddVs.Nodup := by
    apply nodup_map_of_inj _ (List.nodup_finRange k)
    intro j₁ j₂ h
    have hv := congrArg (fun | BallPos.vertex w => w.val | _ => 0) h
    dsimp at hv; exact Fin.ext (by omega)
  have heven_not : e0 ∉ evenVs := by
    intro h; rcases List.mem_map.mp h with ⟨j, _, hj⟩; injection hj
  have hodd_not : e1 ∉ oddVs := by
    intro h; rcases List.mem_map.mp h with ⟨j, _, hj⟩; injection hj
  have hsep0 : (e0 :: evenVs).Pairwise (BallSep (OddCycle k)) := by
    apply pairwise_of_nodup_rel (List.nodup_cons.mpr ⟨heven_not, heven_nd⟩)
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · rcases List.mem_map.mp hb' with ⟨j, _, rfl⟩
      dsimp [BallSep, e0]
      have hj := j.isLt
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := congrArg Fin.val h; dsimp [vPrev] at h1; omega
      · have h1 := congrArg Fin.val h; dsimp [vLast] at h1; omega
    · rcases List.mem_map.mp ha' with ⟨j, _, rfl⟩
      dsimp [BallSep, e0]
      have hj := j.isLt
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := congrArg Fin.val h; dsimp [vPrev] at h1; omega
      · have h1 := congrArg Fin.val h; dsimp [vLast] at h1; omega
    · rcases List.mem_map.mp ha' with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hb' with ⟨j₂, _, rfl⟩
      dsimp [BallSep, OddCycle]
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hne_j : j₁.val ≠ j₂.val := fun h => hne (by rw [Fin.ext h])
      refine ⟨fun h => hne_j (by have h1 := congrArg Fin.val h; dsimp at h1; omega), ?_⟩
      apply Bool.eq_false_iff.mpr
      intro hdec
      have h1 := (of_decide_eq_true hdec).2
      change (let d := if (2 * j₁.val) ≤ (2 * j₂.val) then (2 * j₂.val) - (2 * j₁.val) else (2 * j₁.val) - (2 * j₂.val); d = 1 ∨ d = 2 * k) at h1
      by_cases hle : 2 * j₁.val ≤ 2 * j₂.val <;> simp [hle] at h1 <;> omega
  have hsep1 : (e1 :: oddVs).Pairwise (BallSep (OddCycle k)) := by
    apply pairwise_of_nodup_rel (List.nodup_cons.mpr ⟨hodd_not, hodd_nd⟩)
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · rcases List.mem_map.mp hb' with ⟨j, _, rfl⟩
      dsimp [BallSep, e1]
      have hj := j.isLt
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := congrArg Fin.val h; dsimp [v0] at h1; omega
      · have h1 := congrArg Fin.val h; dsimp [vLast] at h1; omega
    · rcases List.mem_map.mp ha' with ⟨j, _, rfl⟩
      dsimp [BallSep, e1]
      have hj := j.isLt
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := congrArg Fin.val h; dsimp [v0] at h1; omega
      · have h1 := congrArg Fin.val h; dsimp [vLast] at h1; omega
    · rcases List.mem_map.mp ha' with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hb' with ⟨j₂, _, rfl⟩
      dsimp [BallSep, OddCycle]
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hne_j : j₁.val ≠ j₂.val := fun h => hne (by rw [Fin.ext h])
      refine ⟨fun h => hne_j (by have h1 := congrArg Fin.val h; dsimp at h1; omega), ?_⟩
      apply Bool.eq_false_iff.mpr
      intro hdec
      have h1 := (of_decide_eq_true hdec).2
      change (let d := if (2 * j₁.val + 1) ≤ (2 * j₂.val + 1) then (2 * j₂.val + 1) - (2 * j₁.val + 1) else (2 * j₁.val + 1) - (2 * j₂.val + 1); d = 1 ∨ d = 2 * k) at h1
      by_cases hle : 2 * j₁.val + 1 ≤ 2 * j₂.val + 1 <;> simp [hle] at h1 <;> omega
  have hmem_v : ∀ w : Fin (2 * k + 1), w.val < 2 * k →
      (∃ i : Fin 2, BallPos.vertex w ∈ balls i) := by
    intro w hw
    by_cases hev : w.val % 2 = 0
    · refine ⟨0, ?_⟩
      dsimp [balls]; apply List.mem_cons_of_mem; apply List.mem_map.mpr
      refine ⟨⟨w.val / 2, by omega⟩, List.mem_finRange _, ?_⟩
      congr 1; apply Fin.ext; dsimp; omega
    · refine ⟨1, ?_⟩
      dsimp [balls]; apply List.mem_cons_of_mem; apply List.mem_map.mpr
      refine ⟨⟨w.val / 2, by omega⟩, List.mem_finRange _, ?_⟩
      congr 1; apply Fin.ext; dsimp; omega
  refine ⟨⟨balls, ?_, ?_⟩⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact hsep0
    | ⟨1, _⟩ => exact hsep1
    | ⟨m + 2, hm⟩ => omega
  · intro u v hadj hlt x hx0 hx1
    by_cases hv : v.val < 2 * k
    · by_cases hx : x ≤ RatQ.half
      · rcases hmem_v u (by omega) with ⟨i, hi⟩
        exact ⟨i, BallPos.vertex u, hi, Or.inl ⟨rfl, hx⟩⟩
      · have hgt : RatQ.half < x := by
          rcases RatQ.le_or_lt x RatQ.half with hle | hgt
          · exact absurd hle hx
          · exact hgt
        rcases hmem_v v hv with ⟨i, hi⟩
        exact ⟨i, BallPos.vertex v, hi, Or.inr ⟨rfl, RatQ.sub_one_le_half_of_half_lt hgt⟩⟩
    · have hv_eq : v.val = 2 * k := by have := v.isLt; omega
      have hu_eq : u.val = 0 ∨ u.val = 2 * k - 1 := by
        dsimp [OddCycle] at hadj
        have hlt_u : u.val < 2 * k := by omega
        have := (of_decide_eq_true hadj).2
        have hle_uv : u.val ≤ v.val := by omega
        simp [hle_uv] at this
        omega
      by_cases hx : x ≤ RatQ.half
      · rcases hmem_v u (by omega) with ⟨i, hi⟩
        exact ⟨i, BallPos.vertex u, hi, Or.inl ⟨rfl, hx⟩⟩
      · have hgt : RatQ.half < x := by
          rcases RatQ.le_or_lt x RatQ.half with hle | hgt
          · exact absurd hle hx
          · exact hgt
        rcases RatQ.cov_threeQuarters_of_gt_half hgt hx1 with ⟨hc1, hc2⟩
        rcases hu_eq with hu0 | huP
        · have hu' : u = v0 := Fin.ext hu0
          have hv' : v = vLast := Fin.ext hv_eq
          refine ⟨1, e1, by dsimp [balls]; simp, Or.inl ⟨hu'.symm, hv'.symm, hc1, hc2⟩⟩
        · have hu' : u = vPrev := Fin.ext huP
          have hv' : v = vLast := Fin.ext hv_eq
          refine ⟨0, e0, by dsimp [balls]; simp, Or.inl ⟨hu'.symm, hv'.symm, hc1, hc2⟩⟩

def CompleteGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  irrefl v := by simp

theorem completeGraph_brooks (d : Nat) (hd : 2 ≤ d) :
    Nonempty (HalfMetricColoring (CompleteGraph (d + 1)) d) := by
  let vTop : Fin (d + 1) := ⟨d, by omega⟩
  let vOf : Fin d → Fin (d + 1) := fun i => ⟨i.val, by have := i.isLt; omega⟩
  let pOf : Fin d → Fin d := fun i => ⟨(i.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have hp_ne : ∀ i : Fin d, (pOf i).val ≠ i.val := by
    intro i
    dsimp [pOf]
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : i.val + d - 1 = (i.val - 1) + 1 * d := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  let eOf : Fin d → BallPos (CompleteGraph (d + 1)) := fun i =>
    BallPos.edge (vOf (pOf i)) vTop
      (decide_eq_true (by intro h; have h1 := congrArg Fin.val h; dsimp [vOf, vTop] at h1; have := (pOf i).isLt; omega))
      (by dsimp [vOf, vTop]; exact (pOf i).isLt)
      RatQ.threeQuarters RatQ.zero_lt_threeQuarters RatQ.threeQuarters_lt_one
  let balls : Fin d → List (BallPos (CompleteGraph (d + 1))) := fun i =>
    [BallPos.vertex (vOf i), eOf i]
  refine ⟨⟨balls, ?_, ?_⟩⟩
  · intro i
    apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩
    simp at hb; subst hb
    dsimp [BallSep, eOf]
    refine ⟨fun h => hp_ne i (by have h1 := congrArg Fin.val h; dsimp [vOf] at h1; exact h1.symm),
      fun h => by have h1 := congrArg Fin.val h; dsimp [vOf, vTop] at h1; have := i.isLt; omega⟩
  · intro u v _ hlt x _ hx1
    by_cases hv : v.val < d
    · by_cases hx : x ≤ RatQ.half
      · refine ⟨⟨u.val, by omega⟩, BallPos.vertex u, by dsimp [balls, vOf]; simp, Or.inl ⟨rfl, hx⟩⟩
      · have hgt : RatQ.half < x := by
          rcases RatQ.le_or_lt x RatQ.half with hle | hgt
          · exact absurd hle hx
          · exact hgt
        refine ⟨⟨v.val, hv⟩, BallPos.vertex v, by dsimp [balls, vOf]; simp, Or.inr ⟨rfl, RatQ.sub_one_le_half_of_half_lt hgt⟩⟩
    · have hv_eq : v = vTop := Fin.ext (by have := v.isLt; dsimp [vTop]; omega)
      have hu_lt : u.val < d := by have h1 : v.val = d := congrArg Fin.val hv_eq; omega
      by_cases hx : x ≤ RatQ.half
      · refine ⟨⟨u.val, hu_lt⟩, BallPos.vertex u, by dsimp [balls, vOf]; simp, Or.inl ⟨rfl, hx⟩⟩
      · have hgt : RatQ.half < x := by
          rcases RatQ.le_or_lt x RatQ.half with hle | hgt
          · exact absurd hle hx
          · exact hgt
        let i : Fin d := ⟨(u.val + 1) % d, Nat.mod_lt _ (by omega)⟩
        have hpi : pOf i = ⟨u.val, hu_lt⟩ := by
          apply Fin.ext; dsimp [pOf, i]
          by_cases hu1 : u.val + 1 < d
          · rw [Nat.mod_eq_of_lt hu1]
            have : u.val + 1 + d - 1 = u.val + 1 * d := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
          · have hud : u.val + 1 = d := by omega
            rw [hud, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hvu : vOf (pOf i) = u := Fin.ext (by rw [hpi])
        rcases RatQ.cov_threeQuarters_of_gt_half hgt hx1 with ⟨hc1, hc2⟩
        exact ⟨i, eOf i, by dsimp [balls]; simp, Or.inl ⟨hvu, hv_eq.symm, hc1, hc2⟩⟩

theorem completeGraph_even_half (r : Nat) (_hr : 1 ≤ r) :
    Nonempty (HalfMetricColoring (CompleteGraph (2 * r)) r) := by
  let ev (a : Nat) (ha : a < r) : Fin (2 * r) := ⟨2 * a, by omega⟩
  let od (a : Nat) (ha : a < r) : Fin (2 * r) := ⟨2 * a + 1, by omega⟩
  let mkMid (i : Fin r) : BallPos (CompleteGraph (2 * r)) :=
    BallPos.edge (ev i.val i.isLt) (od i.val i.isLt)
      (decide_eq_true (by intro h; have h1 := congrArg Fin.val h; dsimp [ev, od] at h1; omega))
      (by dsimp [ev, od]; omega) RatQ.half RatQ.zero_lt_half RatQ.half_lt_one
  let mkTop (i j : Fin r) (hij : i.val < j.val) : BallPos (CompleteGraph (2 * r)) :=
    BallPos.edge (ev i.val i.isLt) (ev j.val j.isLt)
      (decide_eq_true (by intro h; have h1 := congrArg Fin.val h; dsimp [ev] at h1; omega))
      (by dsimp [ev]; omega) RatQ.threeQuarters RatQ.zero_lt_threeQuarters RatQ.threeQuarters_lt_one
  let mkBot (i j : Fin r) (hij : i.val < j.val) : BallPos (CompleteGraph (2 * r)) :=
    BallPos.edge (od i.val i.isLt) (od j.val j.isLt)
      (decide_eq_true (by intro h; have h1 := congrArg Fin.val h; dsimp [od] at h1; omega))
      (by dsimp [od]; omega) RatQ.threeQuarters RatQ.zero_lt_threeQuarters RatQ.threeQuarters_lt_one
  let mkC1 (i j : Fin r) (hji : j.val < i.val) : BallPos (CompleteGraph (2 * r)) :=
    BallPos.edge (ev j.val j.isLt) (od i.val i.isLt)
      (decide_eq_true (by intro h; have h1 := congrArg Fin.val h; dsimp [ev, od] at h1; omega))
      (by dsimp [ev, od]; omega) RatQ.quarter RatQ.zero_lt_quarter RatQ.quarter_lt_one
  let mkC2 (i j : Fin r) (hji : j.val < i.val) : BallPos (CompleteGraph (2 * r)) :=
    BallPos.edge (od j.val j.isLt) (ev i.val i.isLt)
      (decide_eq_true (by intro h; have h1 := congrArg Fin.val h; dsimp [ev, od] at h1; omega))
      (by dsimp [ev, od]; omega) RatQ.quarter RatQ.zero_lt_quarter RatQ.quarter_lt_one
  let lTop (i : Fin r) := (List.finRange r).filterMap fun j => if h : i.val < j.val then some (mkTop i j h) else none
  let lBot (i : Fin r) := (List.finRange r).filterMap fun j => if h : i.val < j.val then some (mkBot i j h) else none
  let lC1 (i : Fin r) := (List.finRange r).filterMap fun j => if h : j.val < i.val then some (mkC1 i j h) else none
  let lC2 (i : Fin r) := (List.finRange r).filterMap fun j => if h : j.val < i.val then some (mkC2 i j h) else none
  let balls (i : Fin r) : List (BallPos (CompleteGraph (2 * r))) :=
    mkMid i :: (lTop i ++ lBot i ++ lC1 i ++ lC2 i)
  have hmem_char : ∀ (i : Fin r) (b : BallPos (CompleteGraph (2 * r))), b ∈ balls i →
      b = mkMid i ∨
      (∃ j : Fin r, ∃ h : i.val < j.val, b = mkTop i j h) ∨
      (∃ j : Fin r, ∃ h : i.val < j.val, b = mkBot i j h) ∨
      (∃ j : Fin r, ∃ h : j.val < i.val, b = mkC1 i j h) ∨
      (∃ j : Fin r, ∃ h : j.val < i.val, b = mkC2 i j h) := by
    intro i b hb
    rcases List.mem_cons.mp hb with rfl | hb1
    · exact Or.inl rfl
    · simp only [List.mem_append] at hb1
      rcases hb1 with (((hb1 | hb2) | hb3) | hb4)
      · rcases List.mem_filterMap.mp hb1 with ⟨j, _, hj⟩
        by_cases h : i.val < j.val <;> simp [h] at hj
        exact Or.inr (Or.inl ⟨j, h, hj.symm⟩)
      · rcases List.mem_filterMap.mp hb2 with ⟨j, _, hj⟩
        by_cases h : i.val < j.val <;> simp [h] at hj
        exact Or.inr (Or.inr (Or.inl ⟨j, h, hj.symm⟩))
      · rcases List.mem_filterMap.mp hb3 with ⟨j, _, hj⟩
        by_cases h : j.val < i.val <;> simp [h] at hj
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h, hj.symm⟩)))
      · rcases List.mem_filterMap.mp hb4 with ⟨j, _, hj⟩
        by_cases h : j.val < i.val <;> simp [h] at hj
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h, hj.symm⟩)))
  have hnodup : ∀ i : Fin r, (balls i).Nodup := by
    intro i
    have hnd_top : (lTop i).Nodup := by
      apply nodup_filterMap _ (List.finRange r) (fun j₁ j₂ b h1 h2 => by
        by_cases e1 : i.val < j₁.val <;> by_cases e2 : i.val < j₂.val <;> simp [e1, e2] at h1 h2
        have hR := congrArg BallPos.edgeRight (h1.trans h2.symm)
        dsimp [BallPos.edgeRight, mkTop, ev] at hR; injection hR with heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)) (List.nodup_finRange r)
    have hnd_bot : (lBot i).Nodup := by
      apply nodup_filterMap _ (List.finRange r) (fun j₁ j₂ b h1 h2 => by
        by_cases e1 : i.val < j₁.val <;> by_cases e2 : i.val < j₂.val <;> simp [e1, e2] at h1 h2
        have hR := congrArg BallPos.edgeRight (h1.trans h2.symm)
        dsimp [BallPos.edgeRight, mkBot, od] at hR; injection hR with heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)) (List.nodup_finRange r)
    have hnd_c1 : (lC1 i).Nodup := by
      apply nodup_filterMap _ (List.finRange r) (fun j₁ j₂ b h1 h2 => by
        by_cases e1 : j₁.val < i.val <;> by_cases e2 : j₂.val < i.val <;> simp [e1, e2] at h1 h2
        have hL := congrArg BallPos.edgeLeft (h1.trans h2.symm)
        dsimp [BallPos.edgeLeft, mkC1, ev] at hL; injection hL with heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)) (List.nodup_finRange r)
    have hnd_c2 : (lC2 i).Nodup := by
      apply nodup_filterMap _ (List.finRange r) (fun j₁ j₂ b h1 h2 => by
        by_cases e1 : j₁.val < i.val <;> by_cases e2 : j₂.val < i.val <;> simp [e1, e2] at h1 h2
        have hL := congrArg BallPos.edgeLeft (h1.trans h2.symm)
        dsimp [BallPos.edgeLeft, mkC2, od] at hL; injection hL with heq
        have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)) (List.nodup_finRange r)
    have hnot_mid : mkMid i ∉ lTop i ++ lBot i ++ lC1 i ++ lC2 i := by
      intro hmem; simp only [List.mem_append] at hmem
      rcases hmem with (((h1 | h2) | h3) | h4)
      · rcases List.mem_filterMap.mp h1 with ⟨j, _, hj⟩
        by_cases e : i.val < j.val <;> simp [e] at hj
        have hR := congrArg BallPos.edgeRight hj
        dsimp [BallPos.edgeRight, mkTop, mkMid, ev, od] at hR; injection hR with heq
        have hval := congrArg Fin.val heq; dsimp at hval; omega
      · rcases List.mem_filterMap.mp h2 with ⟨j, _, hj⟩
        by_cases e : i.val < j.val <;> simp [e] at hj
        have hL := congrArg BallPos.edgeLeft hj
        dsimp [BallPos.edgeLeft, mkBot, mkMid, ev, od] at hL; injection hL with heq
        have hval := congrArg Fin.val heq; dsimp at hval; omega
      · rcases List.mem_filterMap.mp h3 with ⟨j, _, hj⟩
        by_cases e : j.val < i.val <;> simp [e] at hj
        have hL := congrArg BallPos.edgeLeft hj
        dsimp [BallPos.edgeLeft, mkC1, mkMid, ev] at hL; injection hL with heq
        have hval := congrArg Fin.val heq; dsimp at hval; omega
      · rcases List.mem_filterMap.mp h4 with ⟨j, _, hj⟩
        by_cases e : j.val < i.val <;> simp [e] at hj
        have hR := congrArg BallPos.edgeRight hj
        dsimp [BallPos.edgeRight, mkC2, mkMid, ev, od] at hR; injection hR with heq
        have hval := congrArg Fin.val heq; dsimp at hval; omega
    apply List.nodup_cons.mpr; refine ⟨hnot_mid, ?_⟩
    rw [List.nodup_append]; refine ⟨?_, hnd_c2, fun b hb1 b' hb2 heq => ?_⟩
    · rw [List.nodup_append]; refine ⟨?_, hnd_c1, fun b hb1 b' hb2 heq => ?_⟩
      · rw [List.nodup_append]; refine ⟨hnd_top, hnd_bot, fun b hb1 b' hb2 heq => ?_⟩
        · subst heq
          rcases List.mem_filterMap.mp hb1 with ⟨j₁, _, h1⟩
          rcases List.mem_filterMap.mp hb2 with ⟨j₂, _, h2⟩
          by_cases e1 : i.val < j₁.val <;> by_cases e2 : i.val < j₂.val <;> simp [e1, e2] at h1 h2
          have hL := congrArg BallPos.edgeLeft (h1.trans h2.symm)
          dsimp [BallPos.edgeLeft, mkTop, mkBot, ev, od] at hL; injection hL with heq2
          have hval := congrArg Fin.val heq2; dsimp at hval; omega
      · subst heq
        rcases List.mem_filterMap.mp hb2 with ⟨j₂, _, h2⟩
        by_cases e2 : j₂.val < i.val <;> simp [e2] at h2
        rcases List.mem_append.mp hb1 with h1 | h1
        · rcases List.mem_filterMap.mp h1 with ⟨j₁, _, h1'⟩
          by_cases e1 : i.val < j₁.val <;> simp [e1] at h1'
          have hL := congrArg BallPos.edgeLeft (h1'.trans h2.symm)
          dsimp [BallPos.edgeLeft, mkTop, mkC1, ev] at hL; injection hL with heq2
          have hval := congrArg Fin.val heq2; dsimp at hval; omega
        · rcases List.mem_filterMap.mp h1 with ⟨j₁, _, h1'⟩
          by_cases e1 : i.val < j₁.val <;> simp [e1] at h1'
          have hL := congrArg BallPos.edgeLeft (h1'.trans h2.symm)
          dsimp [BallPos.edgeLeft, mkBot, mkC1, ev, od] at hL; injection hL with heq2
          have hval := congrArg Fin.val heq2; dsimp at hval; omega
    · subst heq
      rcases List.mem_filterMap.mp hb2 with ⟨j₂, _, h2⟩
      by_cases e2 : j₂.val < i.val <;> simp [e2] at h2
      simp only [List.mem_append] at hb1
      rcases hb1 with (h1 | h1) | h1
      · rcases List.mem_filterMap.mp h1 with ⟨j₁, _, h1'⟩
        by_cases e1 : i.val < j₁.val <;> simp [e1] at h1'
        have hR := congrArg BallPos.edgeRight (h1'.trans h2.symm)
        dsimp [BallPos.edgeRight, mkTop, mkC2, ev] at hR; injection hR with heq2
        have hval := congrArg Fin.val heq2; dsimp at hval; omega
      · rcases List.mem_filterMap.mp h1 with ⟨j₁, _, h1'⟩
        by_cases e1 : i.val < j₁.val <;> simp [e1] at h1'
        have hR := congrArg BallPos.edgeRight (h1'.trans h2.symm)
        dsimp [BallPos.edgeRight, mkBot, mkC2, ev, od] at hR; injection hR with heq2
        have hval := congrArg Fin.val heq2; dsimp at hval; omega
      · rcases List.mem_filterMap.mp h1 with ⟨j₁, _, h1'⟩
        by_cases e1 : j₁.val < i.val <;> simp [e1] at h1'
        have hR := congrArg BallPos.edgeRight (h1'.trans h2.symm)
        dsimp [BallPos.edgeRight, mkC1, mkC2, ev, od] at hR; injection hR with heq2
        have hval := congrArg Fin.val heq2; dsimp at hval; omega
  have hlt1_h3 : RatQ.one < RatQ.add RatQ.half RatQ.threeQuarters := by decide
  have hlt1_33 : RatQ.one < RatQ.add RatQ.threeQuarters RatQ.threeQuarters := by decide
  have hlt1_h1q : RatQ.one < RatQ.add RatQ.half (RatQ.sub RatQ.one RatQ.quarter) := by decide
  have hlt1_1qh : RatQ.one < RatQ.add (RatQ.sub RatQ.one RatQ.quarter) RatQ.half := by decide
  have hlt1_3q1q : RatQ.one < RatQ.add RatQ.threeQuarters (RatQ.sub RatQ.one RatQ.quarter) := by decide
  have hlt1_1q3q : RatQ.one < RatQ.add (RatQ.sub RatQ.one RatQ.quarter) RatQ.threeQuarters := by decide
  have hlt1_1q1q : RatQ.one < RatQ.add (RatQ.sub RatQ.one RatQ.quarter) (RatQ.sub RatQ.one RatQ.quarter) := by decide
  have hsep : ∀ i : Fin r, (balls i).Pairwise (BallSep (CompleteGraph (2 * r))) := by
    intro i
    apply pairwise_of_nodup_rel (hnodup i)
    intro b₁ hb1 b₂ hb2 hne
    rcases hmem_char i b₁ hb1 with rfl | ⟨j₁, h1, rfl⟩ | ⟨j₁, h1, rfl⟩ | ⟨j₁, h1, rfl⟩ | ⟨j₁, h1, rfl⟩ <;>
    rcases hmem_char i b₂ hb2 with rfl | ⟨j₂, h2, rfl⟩ | ⟨j₂, h2, rfl⟩ | ⟨j₂, h2, rfl⟩ | ⟨j₂, h2, rfl⟩ <;>
    dsimp [BallSep, mkMid, mkTop, mkBot, mkC1, mkC2, ev, od] <;>
    refine ⟨fun ⟨ha, hb⟩ => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_⟩ <;>
    (first | exact absurd rfl hne |
      exact hlt1_h3 | exact hlt1_33 | exact hlt1_h1q | exact hlt1_1qh |
      exact hlt1_3q1q | exact hlt1_1q3q | exact hlt1_1q1q |
      (have h1 := congrArg Fin.val ha; dsimp at h1; omega) |
      (have h1 := congrArg Fin.val hb; dsimp at h1; omega) |
      (have h1 := congrArg Fin.val ha; dsimp at h1
       have : j₁ = j₂ := Fin.ext (by omega); subst this; exact absurd rfl hne) |
      (have h1 := congrArg Fin.val hb; dsimp at h1
       have : j₁ = j₂ := Fin.ext (by omega); subst this; exact absurd rfl hne))
  refine ⟨⟨balls, hsep, fun u v _ hlt x hx0 hx1 => ?_⟩⟩
  let a : Fin r := ⟨u.val / 2, by have := u.isLt; omega⟩
  let b : Fin r := ⟨v.val / 2, by have := v.isLt; omega⟩
  have hua : u.val = 2 * a.val ∨ u.val = 2 * a.val + 1 := by dsimp [a]; omega
  have hvb : v.val = 2 * b.val ∨ v.val = 2 * b.val + 1 := by dsimp [b]; omega
  have hab : a.val ≤ b.val := by dsimp [a, b]; omega
  by_cases haeqb : a = b
  · have h_ab : a.val = b.val := congrArg Fin.val haeqb
    have hu_ev : u = ev a.val a.isLt := Fin.ext (by dsimp [ev]; omega)
    have hv_od : v = od a.val a.isLt := Fin.ext (by dsimp [od]; omega)
    rcases RatQ.cov_half_unit hx0 hx1 with ⟨hc1, hc2⟩
    exact ⟨a, mkMid a, List.mem_cons_self, Or.inl ⟨hu_ev.symm, hv_od.symm, hc1, hc2⟩⟩
  · have haltb : a.val < b.val := Nat.lt_of_le_of_ne hab (fun h => haeqb (Fin.ext h))
    have hmem_top : mkTop a b haltb ∈ balls a := by
      dsimp [balls, lTop]; apply List.mem_cons_of_mem; simp only [List.mem_append]
      left; left; left; apply List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp [haltb]⟩
    have hmem_bot : mkBot a b haltb ∈ balls a := by
      dsimp [balls, lBot]; apply List.mem_cons_of_mem; simp only [List.mem_append]
      left; left; right; apply List.mem_filterMap.mpr ⟨b, List.mem_finRange b, by simp [haltb]⟩
    have hmem_c1 : mkC1 b a haltb ∈ balls b := by
      dsimp [balls, lC1]; apply List.mem_cons_of_mem; simp only [List.mem_append]
      left; right; apply List.mem_filterMap.mpr ⟨a, List.mem_finRange a, by simp [haltb]⟩
    have hmem_c2 : mkC2 b a haltb ∈ balls b := by
      dsimp [balls, lC2]; apply List.mem_cons_of_mem; simp only [List.mem_append]
      right; apply List.mem_filterMap.mpr ⟨a, List.mem_finRange a, by simp [haltb]⟩
    rcases hua with hu0 | hu1 <;> rcases hvb with hv0 | hv1
    · have hu_e : ev a.val a.isLt = u := Fin.ext hu0.symm
      have hv_e : ev b.val b.isLt = v := Fin.ext hv0.symm
      by_cases hx : x ≤ RatQ.quarter
      · refine ⟨b, mkC1 b a haltb, hmem_c1, Or.inr (Or.inl ⟨hu_e, ?_, RatQ.add_quarter_le_half_of_le hx⟩)⟩
        dsimp [mkC1, ev, od]; intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      · have hgt : RatQ.quarter < x := by
          rcases RatQ.le_or_lt x RatQ.quarter with hle | hgt
          · exact absurd hle hx
          · exact hgt
        rcases RatQ.cov_threeQuarters_of_ge_quarter hgt hx1 with ⟨hc1, hc2⟩
        exact ⟨a, mkTop a b haltb, hmem_top, Or.inl ⟨hu_e, hv_e, hc1, hc2⟩⟩
    · have hu_e : ev a.val a.isLt = u := Fin.ext hu0.symm
      have hv_o : od b.val b.isLt = v := Fin.ext hv1.symm
      by_cases hx : x ≤ RatQ.threeQuarters
      · rcases RatQ.cov_quarter_of_le_threeQuarters hx0 hx with ⟨hc1, hc2⟩
        exact ⟨b, mkC1 b a haltb, hmem_c1, Or.inl ⟨hu_e, hv_o, hc1, hc2⟩⟩
      · have hgt : RatQ.threeQuarters < x := by
          rcases RatQ.le_or_lt x RatQ.threeQuarters with hle | hgt
          · exact absurd hle hx
          · exact hgt
        refine ⟨a, mkBot a b haltb, hmem_bot, Or.inr (Or.inr (Or.inr (Or.inr ⟨hv_o, ?_,
            RatQ.add_one_sub_threeQuarters_le_half hgt⟩)))⟩
        dsimp [mkBot, ev, od]; intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
    · have hu_o : od a.val a.isLt = u := Fin.ext hu1.symm
      have hv_e : ev b.val b.isLt = v := Fin.ext hv0.symm
      by_cases hx : x ≤ RatQ.threeQuarters
      · rcases RatQ.cov_quarter_of_le_threeQuarters hx0 hx with ⟨hc1, hc2⟩
        exact ⟨b, mkC2 b a haltb, hmem_c2, Or.inl ⟨hu_o, hv_e, hc1, hc2⟩⟩
      · have hgt : RatQ.threeQuarters < x := by
          rcases RatQ.le_or_lt x RatQ.threeQuarters with hle | hgt
          · exact absurd hle hx
          · exact hgt
        refine ⟨a, mkTop a b haltb, hmem_top, Or.inr (Or.inr (Or.inr (Or.inr ⟨hv_e, ?_,
            RatQ.add_one_sub_threeQuarters_le_half hgt⟩)))⟩
        dsimp [mkTop, ev, od]; intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
    · have hu_o : od a.val a.isLt = u := Fin.ext hu1.symm
      have hv_o : od b.val b.isLt = v := Fin.ext hv1.symm
      by_cases hx : x ≤ RatQ.quarter
      · refine ⟨b, mkC2 b a haltb, hmem_c2, Or.inr (Or.inl ⟨hu_o, ?_, RatQ.add_quarter_le_half_of_le hx⟩)⟩
        dsimp [mkC2, ev, od]; intro h; have h1 := congrArg Fin.val h; dsimp at h1; omega
      · have hgt : RatQ.quarter < x := by
          rcases RatQ.le_or_lt x RatQ.quarter with hle | hgt
          · exact absurd hle hx
          · exact hgt
        rcases RatQ.cov_threeQuarters_of_ge_quarter hgt hx1 with ⟨hc1, hc2⟩
        exact ⟨a, mkBot a b haltb, hmem_bot, Or.inl ⟨hu_o, hv_o, hc1, hc2⟩⟩

theorem not_chromaticLe_complete_succ (k : Nat) : ¬ ChromaticLe (CompleteGraph (k + 1)) k := by
  intro ⟨col⟩
  have hinj : ∀ u v : Fin (k + 1), col.1 u = col.1 v → u = v := by
    intro u v heq
    apply Classical.byContradiction
    intro hne
    exact col.2 u v (decide_eq_true hne) heq
  have hnd : ((List.finRange (k + 1)).map col.1).Nodup := nodup_map_of_inj hinj (List.nodup_finRange (k + 1))
  have hle := length_le_of_subset_nodup hnd (l₂ := List.finRange k) (fun x _ => List.mem_finRange x)
  rw [List.length_map, List.length_finRange, List.length_finRange] at hle
  omega

theorem not_half_two_complete5 : ¬ Nonempty (HalfMetricColoring (CompleteGraph 5) 2) :=
  five_chromatic_needs_three (not_chromaticLe_complete_succ 4)

/-! ## Section 13: Theorem 3C (Arboricity and Degeneracy Upper Bounds) -/

def IsForestSubgraph {n : Nat} (G : SimpleGraph n) (F : Fin n → Fin n → Bool) : Prop :=
  (∀ u v, F u v = F v u) ∧ (∀ v, F v v = false) ∧ (∀ u v, F u v = true → G.adj u v = true) ∧ ForestDeg1 F

def ArboricityDecomp {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ F : Fin k → Fin n → Fin n → Bool,
    (∀ i, IsForestSubgraph G (F i)) ∧
    (∀ u v, G.adj u v = true → ∃ i : Fin k, F i u v = true)

theorem arboricity_upper_bound {n k : Nat} {G : SimpleGraph n} (hk : 1 ≤ k)
    (h : ArboricityDecomp G k) : Nonempty (HalfMetricColoring G (2 * k)) := by
  rcases h with ⟨F, hF, hcov⟩
  rcases union_forests_2c_colorable hk F (fun i => (hF i).1) (fun i => (hF i).2.1) (fun i => (hF i).2.2.2)
      G.adj G.symm G.irrefl hcov with ⟨f, hf⟩
  exact chromatic_implies_half ⟨f, hf⟩

theorem degeneracy_upper_bound {n d : Nat} {G : SimpleGraph n} (h : DegenLe G.adj d) :
    Nonempty (HalfMetricColoring G (d + 1)) := by
  cases n with
  | zero =>
    refine ⟨⟨fun _ => [], fun _ => List.Pairwise.nil, fun u => by exact Fin.elim0 u⟩⟩
  | succ m =>
    rcases degeneracy_coloring_on G.symm G.irrefl d h (m + 1) (fun _ => true)
        (by simp [subsetCard]) with ⟨f, hf⟩
    exact chromatic_implies_half ⟨f, fun u v hadj => hf u v rfl rfl hadj⟩

/-! ## Section 14: Standard Axiom Audit (`#print axioms`) -/

#print axioms half_one_iff_max_deg_le_one
#print axioms half_two_implies_four_colorable
#print axioms five_chromatic_needs_three
#print axioms half_c_implies_chromatic_le_3c_sub_1
#print axioms chromatic_implies_half
#print axioms approximation_equivalence
#print axioms completeKPartite_tight
#print axioms turan_forest_edge_bound
#print axioms oddCycle_half_two
#print axioms completeGraph_brooks
#print axioms completeGraph_even_half
#print axioms arboricity_upper_bound
#print axioms degeneracy_upper_bound

end ContinuousChromaticBounds


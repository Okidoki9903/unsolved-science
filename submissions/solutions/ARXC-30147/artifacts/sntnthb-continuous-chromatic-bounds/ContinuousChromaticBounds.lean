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

/-! ## Section 15: General Metric Geodesic Distances, `r`-Independent Sets, and `r`-Covers -/

namespace RatQ

def absSub (a b : RatQ) : RatQ := if a ≤ b then sub b a else sub a b

theorem absSub_symm_le (a b : RatQ) : absSub a b ≤ absSub b a := by
  dsimp [absSub]
  by_cases hab : a ≤ b
  · by_cases hba2 : b ≤ a
    · simp only [hab, hba2, ↓reduceIte]
      rw [le_iff] at hab hba2 ⊢
      dsimp [sub, add, neg]
      have ha := den_int_pos a; have hb := den_int_pos b
      push_cast; simp only [Int.add_mul, Int.neg_mul]
      have h1 : b.num * (a.den : Int) = a.num * (b.den : Int) := by omega
      have e1 : b.num * (a.den : Int) * ((b.den : Int) * (a.den : Int)) =
          a.num * (b.den : Int) * ((b.den : Int) * (a.den : Int)) := by rw [h1]
      have e2 : a.num * (b.den : Int) * ((b.den : Int) * (a.den : Int)) =
          b.num * (a.den : Int) * ((b.den : Int) * (a.den : Int)) := by rw [h1]
      have e3 : a.num * (b.den : Int) * ((a.den : Int) * (b.den : Int)) =
          a.num * (b.den : Int) * ((b.den : Int) * (a.den : Int)) := by ac_rfl
      have e4 : b.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) =
          b.num * (a.den : Int) * ((b.den : Int) * (a.den : Int)) := by ac_rfl
      rw [e3, e4, e1, e2]; exact Int.le_refl _
    · simp only [hab, hba2, ↓reduceIte]; exact le_refl _
  · have hba : b ≤ a := by
      rcases le_total a b with h | h
      · exact absurd h hab
      · exact h
    simp only [hab, hba, ↓reduceIte]; exact le_refl _

theorem absSub_nonneg (a b : RatQ) : zero ≤ absSub a b := by
  dsimp [absSub]
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte]
    rw [le_iff] at hab ⊢; dsimp [zero, ofInt, sub, add, neg]
    have ha := den_int_pos a; have hb := den_int_pos b
    push_cast; simp only [Int.zero_mul, Int.mul_one, Int.neg_mul]; omega
  · have hba : b ≤ a := by
      rcases le_total a b with h | h
      · exact absurd h hab
      · exact h
    simp only [hab, ↓reduceIte]
    rw [le_iff] at hba ⊢; dsimp [zero, ofInt, sub, add, neg]
    have ha := den_int_pos a; have hb := den_int_pos b
    push_cast; simp only [Int.zero_mul, Int.mul_one, Int.neg_mul]; omega

theorem absSub_le_iff (a b d : RatQ) : absSub a b ≤ d ↔ (sub b a ≤ d ∧ sub a b ≤ d) := by
  have ha := den_int_pos a; have hb := den_int_pos b; have hd := den_int_pos d
  dsimp [absSub]
  by_cases hab : a ≤ b
  · simp only [hab, ↓reduceIte]
    constructor
    · intro h; refine ⟨h, ?_⟩
      rw [le_iff] at hab h ⊢; dsimp [sub, add, neg] at h ⊢
      push_cast at h ⊢; simp only [Int.add_mul, Int.neg_mul] at h ⊢
      have hm : 0 ≤ d.num * ((b.den : Int) * (a.den : Int)) := by
        have h0 : 0 ≤ (b.num * (a.den : Int) - a.num * (b.den : Int)) * (d.den : Int) :=
          Int.mul_nonneg (by omega) (Int.le_of_lt hd)
        have hexp : (b.num * (a.den : Int) - a.num * (b.den : Int)) * (d.den : Int) =
            b.num * (a.den : Int) * (d.den : Int) - a.num * (b.den : Int) * (d.den : Int) :=
          Int.sub_mul _ _ _
        omega
      have e1 : d.num * ((a.den : Int) * (b.den : Int)) = d.num * ((b.den : Int) * (a.den : Int)) := by ac_rfl
      have hnonpos : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (d.den : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd)
      have hexp2 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (d.den : Int) =
          a.num * (b.den : Int) * (d.den : Int) - b.num * (a.den : Int) * (d.den : Int) :=
        Int.sub_mul _ _ _
      rw [e1]; omega
    · intro ⟨h1, _⟩; exact h1
  · have hba : b ≤ a := by
      rcases le_total a b with h | h
      · exact absurd h hab
      · exact h
    simp only [hab, ↓reduceIte]
    constructor
    · intro h; refine ⟨?_, h⟩
      rw [le_iff] at hba h ⊢; dsimp [sub, add, neg] at h ⊢
      push_cast at h ⊢; simp only [Int.add_mul, Int.neg_mul] at h ⊢
      have hm : 0 ≤ d.num * ((a.den : Int) * (b.den : Int)) := by
        have h0 : 0 ≤ (a.num * (b.den : Int) - b.num * (a.den : Int)) * (d.den : Int) :=
          Int.mul_nonneg (by omega) (Int.le_of_lt hd)
        have hexp : (a.num * (b.den : Int) - b.num * (a.den : Int)) * (d.den : Int) =
            a.num * (b.den : Int) * (d.den : Int) - b.num * (a.den : Int) * (d.den : Int) :=
          Int.sub_mul _ _ _
        omega
      have e1 : d.num * ((b.den : Int) * (a.den : Int)) = d.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      have hnonpos : (b.num * (a.den : Int) - a.num * (b.den : Int)) * (d.den : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd)
      have hexp2 : (b.num * (a.den : Int) - a.num * (b.den : Int)) * (d.den : Int) =
          b.num * (a.den : Int) * (d.den : Int) - a.num * (b.den : Int) * (d.den : Int) :=
        Int.sub_mul _ _ _
      rw [e1]; omega
    · intro ⟨_, h2⟩; exact h2

theorem add_assoc_swap_le (da dk db : RatQ) :
    add da (add dk db) ≤ add db (add dk da) := by
  rw [le_iff]; dsimp [add]
  have ha := den_int_pos da; have hk := den_int_pos dk; have hb := den_int_pos db
  push_cast
  simp only [Int.add_mul]
  have e1 : da.num * ((dk.den : Int) * (db.den : Int)) * ((db.den : Int) * ((dk.den : Int) * (da.den : Int))) =
      da.num * (db.den : Int) * (dk.den : Int) * (dk.den : Int) * (db.den : Int) * (da.den : Int) := by ac_rfl
  have e2 : dk.num * (db.den : Int) * (da.den : Int) * ((db.den : Int) * ((dk.den : Int) * (da.den : Int))) =
      dk.num * (db.den : Int) * (db.den : Int) * (da.den : Int) * (da.den : Int) * (dk.den : Int) := by ac_rfl
  have e3 : db.num * (dk.den : Int) * (da.den : Int) * ((db.den : Int) * ((dk.den : Int) * (da.den : Int))) =
      db.num * (da.den : Int) * (dk.den : Int) * (dk.den : Int) * (da.den : Int) * (db.den : Int) := by ac_rfl
  have f1 : db.num * ((dk.den : Int) * (da.den : Int)) * ((da.den : Int) * ((dk.den : Int) * (db.den : Int))) =
      db.num * (da.den : Int) * (dk.den : Int) * (dk.den : Int) * (da.den : Int) * (db.den : Int) := by ac_rfl
  have f2 : dk.num * (da.den : Int) * (db.den : Int) * ((da.den : Int) * ((dk.den : Int) * (db.den : Int))) =
      dk.num * (db.den : Int) * (db.den : Int) * (da.den : Int) * (da.den : Int) * (dk.den : Int) := by ac_rfl
  have f3 : da.num * (dk.den : Int) * (db.den : Int) * ((da.den : Int) * ((dk.den : Int) * (db.den : Int))) =
      da.num * (db.den : Int) * (dk.den : Int) * (dk.den : Int) * (db.den : Int) * (da.den : Int) := by ac_rfl
  rw [e1, e2, e3, f1, f2, f3]; omega

end RatQ

inductive HasDistLe {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Nat → Prop where
  | refl (u : Fin n) (k : Nat) : HasDistLe G u u k
  | step {u w v : Fin n} {k : Nat} : G.adj u w = true → HasDistLe G w v k → HasDistLe G u v (k + 1)

theorem hasDistLe_mono {n : Nat} {G : SimpleGraph n} {u v : Fin n} {k₁ k₂ : Nat}
    (h : HasDistLe G u v k₁) (hle : k₁ ≤ k₂) : HasDistLe G u v k₂ := by
  induction h generalizing k₂ with
  | refl u _ => exact HasDistLe.refl u k₂
  | @step u w v k hadj _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact HasDistLe.step hadj (ih (by omega))

theorem hasDistLe_step_right {n : Nat} {G : SimpleGraph n} {u w v : Fin n} {k : Nat}
    (h : HasDistLe G u w k) (hadj : G.adj w v = true) : HasDistLe G u v (k + 1) := by
  induction h with
  | refl u k' => exact HasDistLe.step hadj (HasDistLe.refl v k')
  | step hadj1 _ ih => exact HasDistLe.step hadj1 (ih hadj)

theorem hasDistLe_symm {n : Nat} {G : SimpleGraph n} {u v : Fin n} {k : Nat}
    (h : HasDistLe G u v k) : HasDistLe G v u k := by
  induction h with
  | refl u k' => exact HasDistLe.refl u k'
  | step hadj _ ih => exact hasDistLe_step_right ih (by rw [G.symm]; exact hadj)

theorem hasDistLe_trans {n : Nat} {G : SimpleGraph n} {u w v : Fin n} {k₁ k₂ : Nat}
    (h1 : HasDistLe G u w k₁) (h2 : HasDistLe G w v k₂) : HasDistLe G u v (k₁ + k₂) := by
  induction h1 with
  | refl u k' => exact hasDistLe_mono h2 (by omega)
  | @step u x w k' hadj _ ih =>
    have : k' + 1 + k₂ = (k' + k₂) + 1 := by omega
    rw [this]; exact HasDistLe.step hadj (ih h2)

theorem hasDistLe_zero_iff {n : Nat} {G : SimpleGraph n} {u v : Fin n} :
    HasDistLe G u v 0 ↔ u = v := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact HasDistLe.refl u 0

theorem hasDistLe_one_iff {n : Nat} {G : SimpleGraph n} {u v : Fin n} :
    HasDistLe G u v 1 ↔ u = v ∨ G.adj u v = true := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hadj hw =>
      rw [hasDistLe_zero_iff] at hw; subst hw; exact Or.inr hadj
  · intro h
    rcases h with rfl | hadj
    · exact HasDistLe.refl u 1
    · exact HasDistLe.step hadj (HasDistLe.refl v 0)

theorem hasDistLe_two_of_nonadj_ne {n : Nat} {G : SimpleGraph n} {u v : Fin n} {k : Nat}
    (hne : u ≠ v) (hnon : G.adj u v = false) (h : HasDistLe G u v k) : 2 ≤ k := by
  cases k with
  | zero => rw [hasDistLe_zero_iff] at h; exact absurd h hne
  | succ k' =>
    cases k' with
    | zero =>
      rcases hasDistLe_one_iff.mp h with heq | hadj
      · exact absurd heq hne
      · rw [hnon] at hadj; cases hadj
    | succ k'' => omega

def EndDist {n : Nat} {G : SimpleGraph n} (p : BallPos G) (a : Fin n) (d : RatQ) : Prop :=
  match p with
  | .vertex w => w = a ∧ d = RatQ.zero
  | .edge u v _ _ t _ _ => (u = a ∧ d = t) ∨ (v = a ∧ d = RatQ.sub RatQ.one t)

def PtDistLe {n : Nat} (G : SimpleGraph n) (p q : BallPos G) (d : RatQ) : Prop :=
  (match p, q with
   | .edge u₁ v₁ _ _ t₁ _ _, .edge u₂ v₂ _ _ t₂ _ _ =>
       u₁ = u₂ ∧ v₁ = v₂ ∧ RatQ.absSub t₁ t₂ ≤ d
   | _, _ => False) ∨
  (∃ (a b : Fin n) (k : Nat) (da db : RatQ),
    HasDistLe G a b k ∧ EndDist p a da ∧ EndDist q b db ∧
    RatQ.add da (RatQ.add (RatQ.ofInt k) db) ≤ d)

def PtDistGe {n : Nat} (G : SimpleGraph n) (p q : BallPos G) (d : RatQ) : Prop :=
  (match p, q with
   | .edge u₁ v₁ _ _ t₁ _ _, .edge u₂ v₂ _ _ t₂ _ _ =>
       (u₁ = u₂ ∧ v₁ = v₂) → d ≤ RatQ.absSub t₁ t₂
   | _, _ => True) ∧
  (∀ (a b : Fin n) (k : Nat) (da db : RatQ),
    HasDistLe G a b k → EndDist p a da → EndDist q b db →
    d ≤ RatQ.add da (RatQ.add (RatQ.ofInt k) db))

theorem ptDistGe_symm {n : Nat} (G : SimpleGraph n) {d : RatQ} (p q : BallPos G)
    (h : PtDistGe G p q d) : PtDistGe G q p d := by
  constructor
  · cases p <;> cases q
    case edge.edge u₁ v₁ _ _ t₁ _ _ u₂ v₂ _ _ t₂ _ _ =>
      intro ⟨eu, ev⟩
      exact RatQ.le_trans (h.1 ⟨eu.symm, ev.symm⟩) (RatQ.absSub_symm_le t₁ t₂)
    all_goals exact trivial
  · intro a b k da db hab hqa hpb
    exact RatQ.le_trans (h.2 b a k db da (hasDistLe_symm hab) hpb hqa)
      (RatQ.add_assoc_swap_le db (RatQ.ofInt k) da)

theorem ptDistGe_mono {n : Nat} {G : SimpleGraph n} {p q : BallPos G} {d₁ d₂ : RatQ}
    (h : PtDistGe G p q d₂) (hle : d₁ ≤ d₂) : PtDistGe G p q d₁ := by
  constructor
  · cases p <;> cases q
    case edge.edge => intro eq; exact RatQ.le_trans hle (h.1 eq)
    all_goals exact trivial
  · intro a b k da db hab hpa hqb
    exact RatQ.le_trans hle (h.2 a b k da db hab hpa hqb)

def PtEdgeDistLe {n : Nat} (G : SimpleGraph n) (b : BallPos G) (u v : Fin n) (x d : RatQ) : Prop :=
  (match b with
   | .edge a b' _ _ t _ _ => a = u ∧ b' = v ∧ RatQ.absSub t x ≤ d
   | _ => False) ∨
  (∃ (a : Fin n) (da : RatQ) (k : Nat),
    EndDist b a da ∧
    ((HasDistLe G a u k ∧ RatQ.add da (RatQ.add (RatQ.ofInt k) x) ≤ d) ∨
     (HasDistLe G a v k ∧ RatQ.add da (RatQ.add (RatQ.ofInt k) (RatQ.sub RatQ.one x)) ≤ d)))

def IsRIndepSet {n : Nat} (G : SimpleGraph n) (r : RatQ) (S : List (BallPos G)) : Prop :=
  S.Nodup ∧ S.Pairwise (fun p q => PtDistGe G p q (RatQ.add r r))

def IsRCover {n : Nat} (G : SimpleGraph n) (r : RatQ) (C : List (BallPos G)) : Prop :=
  (∀ v : Fin n, ∃ b ∈ C, PtDistLe G (BallPos.vertex v) b r) ∧
  (∀ u v : Fin n, G.adj u v = true → u.val < v.val →
    ∀ x : RatQ, RatQ.zero ≤ x → x ≤ RatQ.one →
      ∃ b ∈ C, PtEdgeDistLe G b u v x r)

def IsIndepSet {n : Nat} (G : SimpleGraph n) (I : List (Fin n)) : Prop :=
  I.Nodup ∧ ∀ u ∈ I, ∀ v ∈ I, G.adj u v = false

def IsDomSet {n : Nat} (G : SimpleGraph n) (D : List (Fin n)) : Prop :=
  D.Nodup ∧ ∀ v : Fin n, ∃ u ∈ D, u = v ∨ G.adj u v = true

/-! ## Section 16: Continuous Independence Approximability Dichotomy (§3.1.3) -/

theorem nodup_map_of_injOn {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hna, hnd_as⟩
    apply List.nodup_cons.mpr
    refine ⟨?_, ih (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) hnd_as⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfeq⟩
    have heq := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfeq
    exact hna (heq ▸ hb)

theorem countP_list_mem_eq_length {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (hnd₂ : l₂.Nodup) :
    l₂.countP (fun x => decide (x ∈ l₁)) = l₁.length := by
  induction l₁ generalizing l₂ with
  | nil =>
    have hz : ∀ l : List α, l.countP (fun x => decide (x ∈ ([] : List α))) = 0 := by
      intro l; induction l with
      | nil => simp
      | cons y ys ih2 => simp only [List.countP_cons, List.not_mem_nil, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih2
    exact hz l₂
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd₁ with ⟨hna, hnd_as⟩
    have ha2 : a ∈ l₂ := hsub a List.mem_cons_self
    have hsplit : l₂.countP (fun x => decide (x ∈ a :: as)) =
        l₂.countP (fun x => decide (x ∈ as)) + l₂.countP (fun x => x == a) := by
      clear ih hsub hnd₂ ha2 hnd_as
      induction l₂ with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.countP_cons]
        by_cases hya : y = a
        · subst hya
          have hmem : decide (y ∈ y :: as) = true := decide_eq_true List.mem_cons_self
          have hnot_dec : decide (y ∈ as) = false := decide_eq_false hna
          simp only [hmem, ↓reduceIte, hnot_dec, Bool.false_eq_true, Nat.add_zero, beq_self_eq_true]
          omega
        · have hyb : (y == a) = false := beq_false_of_ne hya
          by_cases hys : y ∈ as
          · have hmem : decide (y ∈ a :: as) = true := decide_eq_true (List.mem_cons_of_mem a hys)
            have hys_dec : decide (y ∈ as) = true := decide_eq_true hys
            simp only [hmem, ↓reduceIte, hys_dec, hyb, Bool.false_eq_true, Nat.add_zero]
            omega
          · have hnot1 : y ∉ a :: as := by
              intro hm; rcases List.mem_cons.mp hm with rfl | h' <;> contradiction
            have hm1 : decide (y ∈ a :: as) = false := decide_eq_false hnot1
            have hm2 : decide (y ∈ as) = false := decide_eq_false hys
            simp only [hm1, Bool.false_eq_true, ↓reduceIte, hm2, hyb, Nat.add_zero]
            exact ihy
    have hca : l₂.countP (fun x => x == a) = 1 := by
      clear ih hsplit hna hnd_as hsub
      induction l₂ with
      | nil => simp at ha2
      | cons y ys ihy =>
        rcases List.nodup_cons.mp hnd₂ with ⟨hy_ys, hnd_ys⟩
        rcases List.mem_cons.mp ha2 with rfl | hays
        · have hz : ∀ (l : List α), (a ∉ l) → l.countP (fun x => x == a) = 0 := by
            intro l hl
            induction l with
            | nil => simp
            | cons z zs ihz =>
              rw [List.countP_cons]
              have hne : z ≠ a := fun h => hl (h ▸ List.mem_cons_self)
              have hzf : (z == a) = false := beq_false_of_ne hne
              rw [hzf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ihz (fun hm => hl (List.mem_cons_of_mem z hm))
          rw [List.countP_cons, beq_self_eq_true]
          simp only [↓reduceIte, hz ys hy_ys]
        · have hne : y ≠ a := fun h => hy_ys (h ▸ hays)
          have hyf : (y == a) = false := beq_false_of_ne hne
          rw [List.countP_cons, hyf]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ihy hnd_ys hays
    rw [hsplit, hca, ih hnd_as (fun x hx => hsub x (List.mem_cons_of_mem a hx)) hnd₂, List.length_cons]

namespace RatQ

theorem add_self_lt_of_lt {a b : RatQ} (h : a < b) : add a a < add b b :=
  lt_of_lt_of_le (add_lt_add_of_le_of_lt (le_refl a) h)
    (by
      have h1 : add a b ≤ add b a := add_comm_le a b
      have h2 : add b a ≤ add b b := add_le_add (le_refl b) (le_of_lt h)
      exact le_trans h1 h2)

theorem add_zero_add_eq_add_le (a b : RatQ) : add a (add zero b) ≤ add a b := by
  rw [le_iff]; dsimp [add, zero, ofInt]
  push_cast; simp only [Int.zero_mul, Int.one_mul, Int.mul_one, Int.zero_add]
  exact Int.le_refl _

theorem add_assoc_le (a b c : RatQ) : add (add a b) c ≤ add a (add b c) := by
  rw [le_iff]; dsimp [add]
  push_cast; simp only [Int.add_mul]
  have e :
      a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) +
      b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) +
      c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) +
      (b.num * (c.den : Int) * (a.den : Int) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) +
       c.num * (b.den : Int) * (a.den : Int) * (((a.den : Int) * (b.den : Int)) * (c.den : Int))) := by
    rw [Int.add_assoc]; congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  rw [e]; exact Int.le_refl _

theorem add_assoc_symm_le (a b c : RatQ) : add a (add b c) ≤ add (add a b) c := by
  rw [le_iff]; dsimp [add]
  push_cast; simp only [Int.add_mul]
  have e :
      a.num * ((b.den : Int) * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) +
      (b.num * (c.den : Int) * (a.den : Int) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) +
       c.num * (b.den : Int) * (a.den : Int) * (((a.den : Int) * (b.den : Int)) * (c.den : Int))) =
      a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) +
      b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) +
      c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.add_assoc]; congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  rw [e]; exact Int.le_refl _

theorem ofInt_add_le (x y : Nat) : ofInt (x + y : Nat) ≤ add (ofInt x) (ofInt y) := by
  rw [le_iff]; dsimp [ofInt, add]; push_cast; omega

theorem ofInt_le_of_nat_le {x y : Nat} (h : x ≤ y) : ofInt x ≤ ofInt y := by
  rw [le_iff]; dsimp [ofInt]; push_cast; omega

theorem one_lt_add_of_half_lt {r : RatQ} (hr : half < r) : one < add r r := by
  have h1 : add half half < add r r := add_self_lt_of_lt hr
  have h2 : one ≤ add half half := by decide
  exact lt_of_le_of_lt h2 h1

theorem sub_one_lt_half_of_not_le_half {t : RatQ} (h : ¬ t ≤ half) : sub one t ≤ half := by
  rcases le_or_lt t half with hle | hgt
  · exact absurd hle h
  · rw [lt_iff] at hgt; rw [le_iff]; dsimp [sub, add, neg, one, half, ofInt, mkQ] at hgt ⊢
    push_cast at hgt ⊢; simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul] at hgt ⊢; omega

theorem ofInt_two_le_add_self {r : RatQ} (hr1 : r ≤ one) : add r r ≤ ofInt 2 := by
  have h1 : add r r ≤ add one one := add_le_add hr1 hr1
  have h2 : add one one ≤ ofInt 2 := by decide
  exact le_trans h1 h2

end RatQ

def nearestV {n : Nat} {G : SimpleGraph n} (p : BallPos G) : Fin n :=
  match p with
  | .vertex v => v
  | .edge u v _ _ t _ _ => if t ≤ RatQ.half then u else v

theorem endDist_nearestV_le_half {n : Nat} {G : SimpleGraph n} (p : BallPos G) :
    ∃ d : RatQ, EndDist p (nearestV p) d ∧ d ≤ RatQ.half := by
  cases p with
  | vertex w => exact ⟨RatQ.zero, ⟨rfl, rfl⟩, by decide⟩
  | edge u v _ _ t _ _ =>
    dsimp [nearestV]
    by_cases ht : t ≤ RatQ.half
    · simp only [ht, ↓reduceIte]
      exact ⟨t, Or.inl ⟨rfl, rfl⟩, ht⟩
    · simp only [ht, ↓reduceIte]
      exact ⟨RatQ.sub RatQ.one t, Or.inr ⟨rfl, rfl⟩, RatQ.sub_one_lt_half_of_not_le_half ht⟩

/-- **Theorem (§3.1.3 Upper Bound for `r > 1/2`)**: Any `r`-independent set for `r > 1/2` has size at most `n`. -/
theorem alpha_r_le_n_of_gt_half {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (hr : RatQ.half < r) {S : List (BallPos G)} (hS : IsRIndepSet G r S) :
    S.length ≤ n := by
  have hinj : ∀ p ∈ S, ∀ q ∈ S, nearestV p = nearestV q → p = q := by
    intro p hp q hq heq
    rcases mem_of_pairwise_iff hS.2 (ptDistGe_symm G) hp hq with rfl | hsep
    · rfl
    · rcases endDist_nearestV_le_half p with ⟨dp, hdp, hdp_half⟩
      rcases endDist_nearestV_le_half q with ⟨dq, hdq, hdq_half⟩
      have hge := hsep.2 (nearestV p) (nearestV q) 0 dp dq (by rw [heq]; exact HasDistLe.refl _ 0) hdp hdq
      have hle1 : RatQ.add dp (RatQ.add (RatQ.ofInt 0) dq) ≤ RatQ.one := by
        have h0 : RatQ.add (RatQ.ofInt 0) dq ≤ RatQ.half :=
          RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) hdq_half) (by decide)
        exact RatQ.le_trans (RatQ.add_le_add hdp_half h0) RatQ.add_half_half_le_one
      have hgt1 : RatQ.one < RatQ.add r r := RatQ.one_lt_add_of_half_lt hr
      exact absurd (RatQ.le_trans hge hle1) (RatQ.not_le_of_lt hgt1)
  have hnd : (S.map nearestV).Nodup := nodup_map_of_injOn hinj hS.1
  have hlen := length_le_of_subset_nodup hnd (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  rw [List.length_map, List.length_finRange] at hlen
  exact hlen

def matchingMidBalls {n : Nat} (G : SimpleGraph n) :
    (l : List (Fin n × Fin n)) → (∀ e ∈ l, G.adj e.1 e.2 = true ∧ e.1.val < e.2.val) → List (BallPos G)
  | [], _ => []
  | e :: es, hl =>
      BallPos.edge e.1 e.2 (hl e List.mem_cons_self).1 (hl e List.mem_cons_self).2
        RatQ.half RatQ.zero_lt_half RatQ.half_lt_one ::
      matchingMidBalls G es (fun x hx => hl x (List.mem_cons_of_mem e hx))

theorem matchingMidBalls_length {n : Nat} (G : SimpleGraph n)
    (l : List (Fin n × Fin n)) (hl : ∀ e ∈ l, G.adj e.1 e.2 = true ∧ e.1.val < e.2.val) :
    (matchingMidBalls G l hl).length = l.length := by
  induction l with
  | nil => simp [matchingMidBalls]
  | cons e es ih => simp [matchingMidBalls, ih]

theorem mem_matchingMidBalls_iff {n : Nat} (G : SimpleGraph n)
    (l : List (Fin n × Fin n)) (hl : ∀ e ∈ l, G.adj e.1 e.2 = true ∧ e.1.val < e.2.val)
    (p : BallPos G) :
    p ∈ matchingMidBalls G l hl ↔
      ∃ e : Fin n × Fin n, ∃ he : e ∈ l,
        p = BallPos.edge e.1 e.2 (hl e he).1 (hl e he).2 RatQ.half RatQ.zero_lt_half RatQ.half_lt_one := by
  induction l with
  | nil => simp [matchingMidBalls]
  | cons e es ih =>
    simp only [matchingMidBalls, List.mem_cons]
    constructor
    · intro hp
      rcases hp with rfl | hrest
      · exact ⟨e, Or.inl rfl, rfl⟩
      · rcases (ih (fun x hx => hl x (List.mem_cons_of_mem e hx))).mp hrest with ⟨e', he', rfl⟩
        exact ⟨e', Or.inr he', rfl⟩
    · intro ⟨e', he', hp⟩
      rcases he' with rfl | he'
      · exact Or.inl hp
      · right; exact (ih (fun x hx => hl x (List.mem_cons_of_mem e hx))).mpr ⟨e', he', hp⟩

theorem nodup_matchingMidBalls {n : Nat} (G : SimpleGraph n)
    (l : List (Fin n × Fin n)) (hl : ∀ e ∈ l, G.adj e.1 e.2 = true ∧ e.1.val < e.2.val)
    (hnd : l.Nodup) : (matchingMidBalls G l hl).Nodup := by
  induction l with
  | nil => simp [matchingMidBalls]
  | cons e es ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_es⟩
    apply List.nodup_cons.mpr
    refine ⟨fun hmem => ?_, ih (fun x hx => hl x (List.mem_cons_of_mem e hx)) hnd_es⟩
    rcases (mem_matchingMidBalls_iff G es _ _).mp hmem with ⟨e', he', heq⟩
    have hL : e.1 = e'.1 := by
      have := congrArg BallPos.edgeLeft heq
      dsimp [BallPos.edgeLeft] at this; exact Option.some.inj this
    have hR : e.2 = e'.2 := by
      have := congrArg BallPos.edgeRight heq
      dsimp [BallPos.edgeRight] at this; exact Option.some.inj this
    exact hnot ((Prod.ext hL hR).symm ▸ he')

/-- **Theorem (§3.1.3 Factor-`1/3` PTIME Approximation for `1/2 < r ≤ 1`)**:
From any maximal matching `M`, picking the larger of edge midpoints of `M` or unmatched vertices gives an
`r`-independent set `S` of size `≥ ⌈n/3⌉ ≥ (1/3) α_r(Γ(G))`. -/
theorem alpha_r_third_approx_half_to_one {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (hr1 : RatQ.half < r) (hr2 : r ≤ RatQ.one) (M : List (Fin n × Fin n))
    (hM_adj : ∀ e ∈ M, G.adj e.1 e.2 = true ∧ e.1.val < e.2.val)
    (hM_disj : (M.flatMap (fun e => [e.1, e.2])).Nodup)
    (hM_max : ∀ u v : Fin n,
      u ∉ M.flatMap (fun e => [e.1, e.2]) → v ∉ M.flatMap (fun e => [e.1, e.2]) → G.adj u v = false) :
    ∃ S : List (BallPos G), IsRIndepSet G r S ∧ n ≤ 3 * S.length ∧
      ∀ S' : List (BallPos G), IsRIndepSet G r S' → S'.length ≤ 3 * S.length := by
  let vm := M.flatMap (fun e => [e.1, e.2])
  have hvm_len : vm.length = 2 * M.length := by
    dsimp [vm]; clear hM_disj hM_max hM_adj
    induction M with
    | nil => simp
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]; omega
  let S₁ : List (BallPos G) := matchingMidBalls G M hM_adj
  let U : List (Fin n) := (List.finRange n).filter (fun v => !decide (v ∈ vm))
  let S₂ : List (BallPos G) := U.map BallPos.vertex
  have hS₁_len : S₁.length = M.length := matchingMidBalls_length G M hM_adj
  have hS₂_len : S₂.length = U.length := List.length_map _
  have hsum : 2 * M.length + U.length = n := by
    have hc1 := countP_list_mem_eq_length hM_disj (fun x _ => List.mem_finRange x) (List.nodup_finRange n)
    have hc1' : (List.finRange n).countP (fun x => decide (x ∈ vm)) = 2 * M.length := by
      dsimp [vm]; rw [hc1, ← hvm_len]
    have hU : U.length = (List.finRange n).countP (fun x => !decide (x ∈ vm)) :=
      length_filter_eq_countP _ _
    have htot := countP_complement (fun x => decide (x ∈ vm)) (List.finRange n)
    rw [List.length_finRange] at htot
    omega
  have h2r : RatQ.add r r ≤ RatQ.ofInt 2 := RatQ.ofInt_two_le_add_self hr2
  have hM_nd : M.Nodup := by
    clear hS₁_len hsum hM_max S₁ S₂ U hS₂_len hvm_len hM_adj
    induction M with
    | nil => simp
    | cons e es ih =>
      apply List.nodup_cons.mpr
      simp only [List.flatMap_cons, List.cons_append, List.nodup_cons, List.mem_cons,
        List.mem_append, List.mem_flatMap, List.mem_nil_iff, or_false] at hM_disj
      refine ⟨fun hm => hM_disj.1 (Or.inr (Or.inr ⟨e, hm, Or.inl rfl⟩)), ih hM_disj.2.2⟩
  have hS₁_nd : S₁.Nodup := nodup_matchingMidBalls G M hM_adj hM_nd
  have hS₁_ind : IsRIndepSet G r S₁ := by
    refine ⟨hS₁_nd, pairwise_of_nodup_rel hS₁_nd ?_⟩
    intro p hp q hq hne
    rcases (mem_matchingMidBalls_iff G M hM_adj p).mp hp with ⟨e₁, he₁, rfl⟩
    rcases (mem_matchingMidBalls_iff G M hM_adj q).mp hq with ⟨e₂, he₂, rfl⟩
    have hee : e₁ ≠ e₂ := fun h => hne (by subst h; rfl)
    have hdisj_ends : ∀ a ∈ [e₁.1, e₁.2], ∀ b ∈ [e₂.1, e₂.2], a ≠ b := by
      clear hne hp hq hM_max S₁ S₂ U hsum hS₁_len hS₂_len hS₁_nd hM_nd hM_adj hvm_len
      induction M with
      | nil => simp at he₁
      | cons e es ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nodup_cons, List.mem_cons,
          List.mem_append, List.mem_flatMap, List.mem_nil_iff, or_false] at hM_disj
        rcases hM_disj with ⟨hnot1, hnot2, hnd_es⟩
        rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
        · exact absurd rfl hee
        · intro a ha b hb heq; subst heq
          have ha' : a = e₂.1 ∨ a = e₂.2 := by
            rcases List.mem_cons.mp hb with rfl | h'
            · exact Or.inl rfl
            · rcases List.mem_singleton.mp h' with rfl; exact Or.inr rfl
          rcases List.mem_cons.mp ha with rfl | ha2
          · exact hnot1 (Or.inr (Or.inr ⟨e₂, he₂', ha'⟩))
          · rcases List.mem_singleton.mp ha2 with rfl; exact hnot2 (Or.inr ⟨e₂, he₂', ha'⟩)
        · intro a ha b hb heq; subst heq
          have hb' : a = e₁.1 ∨ a = e₁.2 := by
            rcases List.mem_cons.mp ha with rfl | h'
            · exact Or.inl rfl
            · rcases List.mem_singleton.mp h' with rfl; exact Or.inr rfl
          rcases List.mem_cons.mp hb with rfl | hb2
          · exact hnot1 (Or.inr (Or.inr ⟨e₁, he₁', hb'⟩))
          · rcases List.mem_singleton.mp hb2 with rfl; exact hnot2 (Or.inr ⟨e₁, he₁', hb'⟩)
        · exact ih hnd_es he₁' he₂'
    constructor
    · intro ⟨eu, ev⟩
      exact absurd (Prod.ext eu ev) hee
    · intro a b k da db hab hpa hqb
      have ha_e : a ∈ [e₁.1, e₁.2] ∧ da = RatQ.half := by
        dsimp [EndDist] at hpa
        rcases hpa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, rfl⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
      have hb_e : b ∈ [e₂.1, e₂.2] ∧ db = RatQ.half := by
        dsimp [EndDist] at hqb
        rcases hqb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, rfl⟩
        · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩
      have hne_ab : a ≠ b := hdisj_ends a ha_e.1 b hb_e.1
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => rw [hasDistLe_zero_iff] at hab; exact absurd hab hne_ab
        | succ _ => omega
      have hof : RatQ.ofInt 1 ≤ RatQ.ofInt k := by
        rw [RatQ.le_iff]; dsimp [RatQ.ofInt]; omega
      have hsum2 : RatQ.ofInt 2 ≤ RatQ.add da (RatQ.add (RatQ.ofInt k) db) := by
        rw [ha_e.2, hb_e.2]
        have hstep1 : RatQ.add (RatQ.ofInt 1) RatQ.half ≤ RatQ.add (RatQ.ofInt k) RatQ.half :=
          RatQ.add_le_add hof (RatQ.le_refl _)
        have hstep2 : RatQ.add RatQ.half (RatQ.add (RatQ.ofInt 1) RatQ.half) ≤
            RatQ.add RatQ.half (RatQ.add (RatQ.ofInt k) RatQ.half) :=
          RatQ.add_le_add (RatQ.le_refl _) hstep1
        exact RatQ.le_trans (by decide) hstep2
      exact RatQ.le_trans h2r hsum2
  have hS₂_nd : S₂.Nodup := by
    apply nodup_map_of_inj (fun a b h => by injection h)
    exact nodup_filter _ (List.nodup_finRange n)
  have hS₂_ind : IsRIndepSet G r S₂ := by
    refine ⟨hS₂_nd, pairwise_of_nodup_rel hS₂_nd ?_⟩
    intro p hp q hq hne
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (h ▸ rfl)
    have hum : u ∉ vm := by
      have hmem := (List.mem_filter.mp hu).2
      simpa using hmem
    have hvm' : v ∉ vm := by
      have hmem := (List.mem_filter.mp hv).2
      simpa using hmem
    have hnon : G.adj u v = false := hM_max u v hum hvm'
    refine ⟨trivial, fun a b k da db hab hpa hqb => ?_⟩
    dsimp [EndDist] at hpa hqb
    rcases hpa with ⟨rfl, rfl⟩; rcases hqb with ⟨rfl, rfl⟩
    have hk2 : 2 ≤ k := hasDistLe_two_of_nonadj_ne huv hnon hab
    have hof2 : RatQ.ofInt 2 ≤ RatQ.ofInt k := by
      rw [RatQ.le_iff]; dsimp [RatQ.ofInt]; omega
    have hadd0 : RatQ.ofInt 2 ≤ RatQ.add RatQ.zero (RatQ.add (RatQ.ofInt k) RatQ.zero) := by
      have h1 : RatQ.add (RatQ.ofInt 2) RatQ.zero ≤ RatQ.add (RatQ.ofInt k) RatQ.zero :=
        RatQ.add_le_add hof2 (RatQ.le_refl _)
      have h2 : RatQ.add RatQ.zero (RatQ.add (RatQ.ofInt 2) RatQ.zero) ≤
          RatQ.add RatQ.zero (RatQ.add (RatQ.ofInt k) RatQ.zero) :=
        RatQ.add_le_add (RatQ.le_refl _) h1
      exact RatQ.le_trans (by decide) h2
    exact RatQ.le_trans h2r hadd0
  by_cases hcmp : M.length ≤ U.length
  · refine ⟨S₂, hS₂_ind, by rw [hS₂_len]; omega, fun S' hS' => ?_⟩
    have hle := alpha_r_le_n_of_gt_half hr1 hS'
    rw [hS₂_len]; omega
  · refine ⟨S₁, hS₁_ind, by rw [hS₁_len]; omega, fun S' hS' => ?_⟩
    have hle := alpha_r_le_n_of_gt_half hr1 hS'
    rw [hS₁_len]; omega

/-! ### Pendant Construction `PendantGraph G k` (`r ∈ (k + 1/2, k + 1]`, including `r = 2`) -/

def pendantAdj {n : Nat} (G : SimpleGraph n) (k : Nat) (_hk : 1 ≤ k)
    (x y : Fin ((k + 1) * n)) : Bool :=
  if hx : x.val < n then
    if hy : y.val < n then
      G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else
      decide ((y.val - n) % k = 0 ∧ (y.val - n) / k = x.val)
  else
    if _hy : y.val < n then
      decide ((x.val - n) % k = 0 ∧ (x.val - n) / k = y.val)
    else
      decide ((x.val - n) / k = (y.val - n) / k ∧
        ((x.val - n) % k + 1 = (y.val - n) % k ∨ (y.val - n) % k + 1 = (x.val - n) % k))

def PendantGraph {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) : SimpleGraph ((k + 1) * n) where
  adj := pendantAdj G k hk
  symm := fun x y => by
    dsimp [pendantAdj]
    by_cases hx : x.val < n <;> by_cases hy : y.val < n <;> simp only [hx, hy, ↓reduceDIte, ↓reduceIte]
    · exact G.symm _ _
    · rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      constructor
      · intro ⟨h1, h3⟩; refine ⟨h1.symm, h3.elim Or.inr Or.inl⟩
      · intro ⟨h1, h3⟩; refine ⟨h1.symm, h3.elim Or.inr Or.inl⟩
  irrefl := fun x => by
    dsimp [pendantAdj]
    by_cases hx : x.val < n <;> simp only [hx, ↓reduceDIte, ↓reduceIte]
    · exact G.irrefl _
    · rw [decide_eq_false_iff_not]; intro ⟨_, h⟩; omega

def pendBase {n k : Nat} (v : Fin n) : Fin ((k + 1) * n) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_mul_of_pos_left n (by omega))⟩

def pendV {n k : Nat} (v : Fin n) (j : Fin k) : Fin ((k + 1) * n) :=
  ⟨n + v.val * k + j.val, by
    have hv := v.isLt; have hj := j.isLt
    have hmul : v.val * k + k ≤ n * k := by
      have : (v.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k hv
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have : (k + 1) * n = n + n * k := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
    omega⟩

def pendOwner {n k : Nat} (_hk : 1 ≤ k) (x : Fin ((k + 1) * n)) : Fin n :=
  if h : x.val < n then ⟨x.val, h⟩
  else ⟨(x.val - n) / k, Nat.div_lt_of_lt_mul (show x.val - n < k * n by
    have hx := x.isLt
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega)⟩

def pendDepth {n k : Nat} (x : Fin ((k + 1) * n)) : Nat :=
  if x.val < n then 0 else (x.val - n) % k + 1

theorem pendDepth_le {n k : Nat} (hk : 1 ≤ k) (x : Fin ((k + 1) * n)) : pendDepth x ≤ k := by
  dsimp [pendDepth]
  by_cases h : x.val < n
  · simp [h]
  · simp [h]; have := Nat.mod_lt (x.val - n) hk; omega

theorem pendOwner_base {n k : Nat} (hk : 1 ≤ k) (v : Fin n) : pendOwner hk (pendBase v) = v := by
  apply Fin.ext; dsimp [pendOwner, pendBase]; simp only [v.isLt, ↓reduceDIte]

theorem pendDepth_base {n k : Nat} (v : Fin n) : pendDepth (pendBase v : Fin ((k + 1) * n)) = 0 := by
  dsimp [pendDepth, pendBase]; simp only [v.isLt, ↓reduceIte]

theorem pendOwner_pendV {n k : Nat} (hk : 1 ≤ k) (v : Fin n) (j : Fin k) :
    pendOwner hk (pendV v j) = v := by
  apply Fin.ext; dsimp [pendOwner, pendV]
  have hge : ¬ (n + v.val * k + j.val < n) := by omega
  simp only [hge, ↓reduceDIte]
  have heq : n + v.val * k + j.val - n = v.val * k + j.val := by omega
  rw [heq, div_add_lt_eq v.val k j.val j.isLt]

theorem pendDepth_pendV {n k : Nat} (v : Fin n) (j : Fin k) :
    pendDepth (pendV v j) = j.val + 1 := by
  dsimp [pendDepth, pendV]
  have hge : ¬ (n + v.val * k + j.val < n) := by omega
  simp only [hge, ↓reduceIte]
  have heq : n + v.val * k + j.val - n = v.val * k + j.val := by omega
  rw [heq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]

theorem pendV_hasDist_base {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k) (o : Fin n) :
    ∀ m (hm : m < k), HasDistLe (PendantGraph G k hk) (pendV o ⟨m, hm⟩) (pendBase o) (m + 1) := by
  intro m hm
  induction m with
  | zero =>
    have hadj : (PendantGraph G k hk).adj (pendV o ⟨0, hm⟩) (pendBase o) = true := by
      dsimp [PendantGraph, pendantAdj, pendV, pendBase]
      split
      · omega
      · split
        · rw [decide_eq_true_eq]
          have heq : n + o.val * k - n = o.val * k + 0 := by omega
          rw [heq, div_add_lt_eq o.val k 0 hm]
          simp [Nat.mul_mod_left]
        · exfalso; exact ‹¬ o.val < n› o.isLt
    exact HasDistLe.step hadj (HasDistLe.refl _ 0)
  | succ j ih =>
    have hj_lt : j < k := by omega
    have hadj : (PendantGraph G k hk).adj (pendV o ⟨j + 1, hm⟩) (pendV o ⟨j, hj_lt⟩) = true := by
      dsimp [PendantGraph, pendantAdj, pendV]
      split
      · omega
      · split
        · omega
        · rw [decide_eq_true_eq]
          have e1 : n + o.val * k + (j + 1) - n = o.val * k + (j + 1) := by omega
          have e2 : n + o.val * k + j - n = o.val * k + j := by omega
          rw [e1, e2, div_add_lt_eq o.val k (j + 1) hm, div_add_lt_eq o.val k j hj_lt]
          have m1 : (o.val * k + (j + 1)) % k = j + 1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm]
          have m2 : (o.val * k + j) % k = j := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj_lt]
          rw [m1, m2]; exact ⟨rfl, Or.inr rfl⟩
    exact HasDistLe.step hadj (ih hj_lt)

theorem pendBase_hasDist_to_self {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (x : Fin ((k + 1) * n)) :
    HasDistLe (PendantGraph G k hk) x (pendBase (pendOwner hk x)) (pendDepth x) := by
  dsimp [pendDepth]
  by_cases hx : x.val < n
  · simp only [hx, ↓reduceIte]
    have heq : x = pendBase (pendOwner hk x) := by
      apply Fin.ext; dsimp [pendBase, pendOwner]; simp only [hx, ↓reduceDIte]
    rw [← heq]; exact HasDistLe.refl x 0
  · simp only [hx, ↓reduceIte]
    let m := (x.val - n) % k
    have hm_lt : m < k := Nat.mod_lt _ hk
    let o := pendOwner hk x
    have ho_eq : (pendOwner hk x).val = (x.val - n) / k := by
      simp only [pendOwner, hx, ↓reduceDIte]
    have hx_eq : x = pendV o ⟨m, hm_lt⟩ := by
      apply Fin.ext; dsimp [pendV, m]; rw [show o.val = (x.val - n) / k from ho_eq]
      have hdiv := Nat.div_add_mod (x.val - n) k
      rw [Nat.mul_comm] at hdiv; omega
    have hstep := pendV_hasDist_base G hk o m hm_lt
    rw [← hx_eq] at hstep; exact hstep

theorem pendant_hasDistLe_proj {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    {x y : Fin ((k + 1) * n)} {d : Nat} (h : HasDistLe (PendantGraph G k hk) x y d) :
    (pendOwner hk x = pendOwner hk y ∧
      (pendDepth x : Int) - (pendDepth y : Int) ≤ d ∧ (pendDepth y : Int) - (pendDepth x : Int) ≤ d) ∨
    (∃ kG : Nat, 1 ≤ kG ∧ HasDistLe G (pendOwner hk x) (pendOwner hk y) kG ∧
      pendDepth x + kG + pendDepth y ≤ d) := by
  induction h with
  | refl u d' =>
    left; exact ⟨rfl, by omega, by omega⟩
  | @step x z y d' hadj _ ih =>
    have hstep :
        (pendOwner hk x = pendOwner hk z ∧
          (pendDepth x : Int) - (pendDepth z : Int) ≤ 1 ∧ (pendDepth z : Int) - (pendDepth x : Int) ≤ 1) ∨
        (pendDepth x = 0 ∧ pendDepth z = 0 ∧ G.adj (pendOwner hk x) (pendOwner hk z) = true) := by
      dsimp [PendantGraph, pendantAdj] at hadj
      by_cases hx : x.val < n <;> by_cases hz : z.val < n
      · simp only [hx, hz, ↓reduceDIte] at hadj
        exact Or.inr ⟨by dsimp [pendDepth]; simp only [hx, ↓reduceIte],
          by dsimp [pendDepth]; simp only [hz, ↓reduceIte],
          by dsimp [pendOwner]; simp only [hx, hz, ↓reduceDIte]; exact hadj⟩
      · simp only [hx, hz, ↓reduceDIte, decide_eq_true_eq] at hadj
        left; refine ⟨Fin.ext (by dsimp [pendOwner]; simp only [hx, hz, ↓reduceDIte]; exact hadj.2.symm), ?_, ?_⟩
        · dsimp [pendDepth]; simp only [hx, hz, ↓reduceIte, hadj.1]; omega
        · dsimp [pendDepth]; simp only [hx, hz, ↓reduceIte, hadj.1]; omega
      · simp only [hx, hz, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at hadj
        left; refine ⟨Fin.ext (by dsimp [pendOwner]; simp only [hx, hz, ↓reduceDIte]; exact hadj.2), ?_, ?_⟩
        · dsimp [pendDepth]; simp only [hx, hz, ↓reduceIte, hadj.1]; omega
        · dsimp [pendDepth]; simp only [hx, hz, ↓reduceIte, hadj.1]; omega
      · simp only [hx, hz, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at hadj
        left; refine ⟨Fin.ext (by dsimp [pendOwner]; simp only [hx, hz, ↓reduceDIte]; exact hadj.1), ?_, ?_⟩
        · dsimp [pendDepth]; simp only [hx, hz, ↓reduceIte]; omega
        · dsimp [pendDepth]; simp only [hx, hz, ↓reduceIte]; omega
    rcases hstep with ⟨hoxz, hdx1, hdx2⟩ | ⟨hdx0, hdz0, hadjG⟩ <;>
    rcases ih with ⟨hozy, hdy1, hdy2⟩ | ⟨kG, hkG1, hzyG, hsum⟩
    · left; refine ⟨hoxz.trans hozy, by omega, by omega⟩
    · right; refine ⟨kG, hkG1, hoxz ▸ hzyG, by omega⟩
    · right
      refine ⟨1, Nat.le_refl 1, HasDistLe.step (hozy ▸ hadjG) (HasDistLe.refl _ 0), by omega⟩
    · right
      refine ⟨kG + 1, by omega, HasDistLe.step hadjG hzyG, by omega⟩

theorem pendant_hasDistLe_tips {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    {u v : Fin n} (hne : u ≠ v) (hnon : G.adj u v = false) {d : Nat}
    (h : HasDistLe (PendantGraph G k hk) (pendV u ⟨k - 1, by omega⟩) (pendV v ⟨k - 1, by omega⟩) d) :
    2 * k + 2 ≤ d := by
  have hkm : k - 1 < k := by omega
  have hou := pendOwner_pendV hk u ⟨k - 1, hkm⟩
  have hov := pendOwner_pendV hk v ⟨k - 1, hkm⟩
  have hdu : pendDepth (pendV u ⟨k - 1, hkm⟩) = k := by
    rw [pendDepth_pendV]; dsimp; omega
  have hdv : pendDepth (pendV v ⟨k - 1, hkm⟩) = k := by
    rw [pendDepth_pendV]; dsimp; omega
  rcases pendant_hasDistLe_proj G hk h with ⟨heq, _⟩ | ⟨kG, _, hG, hsum⟩
  · rw [hou, hov] at heq; exact absurd heq hne
  · rw [hou, hov] at hG; rw [hdu, hdv] at hsum
    have hkG2 : 2 ≤ kG := hasDistLe_two_of_nonadj_ne hne hnon hG
    omega

theorem pendant_point_near_owner {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (p : BallPos (PendantGraph G k hk)) :
    ∃ (owner : Fin n) (a : Fin ((k + 1) * n)) (da : RatQ) (ka : Nat),
      EndDist p a da ∧ HasDistLe (PendantGraph G k hk) a (pendBase owner) ka ∧
      RatQ.add da (RatQ.ofInt ka) ≤ RatQ.ofInt k := by
  cases p with
  | vertex x =>
    refine ⟨pendOwner hk x, x, RatQ.zero, pendDepth x, ⟨rfl, rfl⟩, pendBase_hasDist_to_self G hk x, ?_⟩
    have hdk := pendDepth_le hk x
    rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.zero, RatQ.ofInt]; push_cast; omega
  | edge x y hadj _ t ht0 ht1 =>
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · let a := if t ≤ RatQ.half then x else y
      have ha_lt : a.val < n := by
        dsimp [a]; by_cases ht : t ≤ RatQ.half <;> simp only [ht, ↓reduceIte] <;> assumption
      let oa : Fin n := ⟨a.val, ha_lt⟩
      have hba : pendBase oa = a := Fin.ext rfl
      by_cases ht : t ≤ RatQ.half
      · refine ⟨oa, x, t, 0, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
        · have hx_a : a = x := by simp only [a, ht, ↓reduceIte]
          rw [hba, hx_a]; exact HasDistLe.refl x 0
        · have ht1' : t ≤ RatQ.ofInt k := by
            have hh1 : RatQ.half ≤ RatQ.ofInt 1 := by decide
            have h1k : RatQ.ofInt 1 ≤ RatQ.ofInt k := RatQ.ofInt_le_of_nat_le hk
            exact RatQ.le_trans ht (RatQ.le_trans hh1 h1k)
          rw [RatQ.le_iff] at ht1' ⊢; dsimp [RatQ.add, RatQ.ofInt] at ht1' ⊢
          push_cast at ht1' ⊢; simp only [Int.mul_one, Int.zero_mul, Int.add_zero] at ht1' ⊢; exact ht1'
      · refine ⟨oa, y, RatQ.sub RatQ.one t, 0, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
        · have hy_a : a = y := by dsimp [a]; simp [ht]
          rw [hba, hy_a]; exact HasDistLe.refl y 0
        · have hsub : RatQ.sub RatQ.one t ≤ RatQ.half := RatQ.sub_one_lt_half_of_not_le_half ht
          have ht1' : RatQ.sub RatQ.one t ≤ RatQ.ofInt k := by
            have hh1 : RatQ.half ≤ RatQ.ofInt 1 := by decide
            have h1k : RatQ.ofInt 1 ≤ RatQ.ofInt k := RatQ.ofInt_le_of_nat_le hk
            exact RatQ.le_trans hsub (RatQ.le_trans hh1 h1k)
          rw [RatQ.le_iff] at ht1' ⊢; dsimp [RatQ.add, RatQ.ofInt] at ht1' ⊢
          push_cast at ht1' ⊢; simp only [Int.mul_one, Int.zero_mul, Int.add_zero] at ht1' ⊢; exact ht1'
    · have hdx0 : pendDepth x = 0 := by dsimp [pendDepth]; simp [hx]
      refine ⟨pendOwner hk x, x, t, 0, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
      · have hds := pendBase_hasDist_to_self G hk x; rw [hdx0] at hds; exact hds
      · have hle : t ≤ RatQ.ofInt k := RatQ.le_trans (RatQ.le_of_lt ht1) (RatQ.ofInt_le_of_nat_le hk)
        rw [RatQ.le_iff] at hle ⊢; dsimp [RatQ.add, RatQ.ofInt] at hle ⊢
        push_cast at hle ⊢; simp only [Int.mul_one, Int.zero_mul, Int.add_zero] at hle ⊢; exact hle
    · have hdy0 : pendDepth y = 0 := by dsimp [pendDepth]; simp [hy]
      refine ⟨pendOwner hk y, y, RatQ.sub RatQ.one t, 0, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
      · have hds := pendBase_hasDist_to_self G hk y; rw [hdy0] at hds; exact hds
      · have h1t0 : RatQ.sub RatQ.one t ≤ RatQ.one := by
          rw [RatQ.lt_iff] at ht0; rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt] at ht0 ⊢
          push_cast at ht0 ⊢; simp only [Int.zero_mul, Int.mul_one, Int.one_mul] at ht0 ⊢; omega
        have hle : RatQ.sub RatQ.one t ≤ RatQ.ofInt k := RatQ.le_trans h1t0 (RatQ.ofInt_le_of_nat_le hk)
        rw [RatQ.le_iff] at hle ⊢; dsimp [RatQ.add, RatQ.ofInt] at hle ⊢
        push_cast at hle ⊢; simp only [Int.mul_one, Int.zero_mul, Int.add_zero] at hle ⊢; exact hle
    · dsimp [PendantGraph, pendantAdj] at hadj
      simp only [hx, hy, ↓reduceDIte, ↓reduceIte, decide_eq_true_eq] at hadj
      rcases hadj with ⟨_, hstep⟩
      rcases hstep with hxy | hyx
      · refine ⟨pendOwner hk x, x, t, pendDepth x, Or.inl ⟨rfl, rfl⟩, pendBase_hasDist_to_self G hk x, ?_⟩
        have hdy_le : pendDepth y ≤ k := pendDepth_le hk y
        have hdx_lt : pendDepth x + 1 ≤ k := by
          dsimp [pendDepth] at hdy_le ⊢; simp only [hx, hy, ↓reduceIte] at hdy_le ⊢; omega
        exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_of_lt ht1) (RatQ.le_refl _))
          (by rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.one, RatQ.ofInt]; push_cast; omega)
      · refine ⟨pendOwner hk y, y, RatQ.sub RatQ.one t, pendDepth y, Or.inr ⟨rfl, rfl⟩, pendBase_hasDist_to_self G hk y, ?_⟩
        have hdx_le : pendDepth x ≤ k := pendDepth_le hk x
        have hdy_lt : pendDepth y + 1 ≤ k := by
          dsimp [pendDepth] at hdx_le ⊢; simp only [hx, hy, ↓reduceIte] at hdx_le ⊢; omega
        have h1t_le1 : RatQ.sub RatQ.one t ≤ RatQ.one := by
          rw [RatQ.lt_iff] at ht0; rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt] at ht0 ⊢
          push_cast at ht0 ⊢; simp only [Int.zero_mul, Int.mul_one, Int.one_mul] at ht0 ⊢; omega
        exact RatQ.le_trans (RatQ.add_le_add h1t_le1 (RatQ.le_refl _))
          (by rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.one, RatQ.ofInt]; push_cast; omega)

/-- **Theorem (§3.1.3 Exact `α_r` Equivalence for `r ∈ (k + 1/2, k + 1]`, including `r = 2`)**:
Exposes `main.tex` line 140's off-by-one phrasing at `r = 2 = 2/1` and gives an exact `α`-preserving reduction. -/
theorem pendant_alpha_r_exact {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k) {r : RatQ}
    (hr1 : RatQ.add (RatQ.ofInt k) RatQ.half < r) (hr2 : r ≤ RatQ.ofInt (k + 1)) :
    (∀ I : List (Fin n), IsIndepSet G I →
      ∃ S : List (BallPos (PendantGraph G k hk)), IsRIndepSet (PendantGraph G k hk) r S ∧ S.length = I.length) ∧
    (∀ S : List (BallPos (PendantGraph G k hk)), IsRIndepSet (PendantGraph G k hk) r S →
      ∃ I : List (Fin n), IsIndepSet G I ∧ I.length = S.length) := by
  have h2r_gt : RatQ.add (RatQ.ofInt (2 * k)) RatQ.one < RatQ.add r r := by
    have hlt := RatQ.add_self_lt_of_lt hr1
    have hle : RatQ.add (RatQ.ofInt (2 * k)) RatQ.one ≤ RatQ.add (RatQ.add (RatQ.ofInt k) RatQ.half) (RatQ.add (RatQ.ofInt k) RatQ.half) := by
      rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt, RatQ.one, RatQ.half, RatQ.mkQ]
      push_cast; omega
    exact RatQ.lt_of_le_of_lt hle hlt
  have h2r_le : RatQ.add r r ≤ RatQ.ofInt (2 * k + 2) := by
    have hle := RatQ.add_le_add hr2 hr2
    have hle2 : RatQ.add (RatQ.ofInt (k + 1)) (RatQ.ofInt (k + 1)) ≤ RatQ.ofInt (2 * k + 2) := by
      rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega
    exact RatQ.le_trans hle hle2
  constructor
  · intro I hI
    let mkTip : Fin n → BallPos (PendantGraph G k hk) := fun v =>
      BallPos.vertex (pendV v ⟨k - 1, by omega⟩)
    let S := I.map mkTip
    have hnd : S.Nodup := nodup_map_of_inj (fun u v heq => by
      injection heq with hv
      have h1 := congrArg Fin.val hv
      dsimp [pendV] at h1
      have : u.val * k = v.val * k := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk this)) hI.1
    refine ⟨S, ⟨hnd, pairwise_of_nodup_rel hnd ?_⟩, List.length_map _⟩
    intro p hp q hq hne
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hne (h ▸ rfl)
    have hnon : G.adj u v = false := hI.2 u hu v hv
    refine ⟨trivial, fun a b d da db hab hpa hqb => ?_⟩
    dsimp [EndDist] at hpa hqb; rcases hpa with ⟨rfl, rfl⟩; rcases hqb with ⟨rfl, rfl⟩
    have hd := pendant_hasDistLe_tips G hk huv hnon hab
    have hof : RatQ.ofInt (2 * k + 2) ≤ RatQ.ofInt d := RatQ.ofInt_le_of_nat_le hd
    have hadd0 : RatQ.ofInt (2 * k + 2) ≤ RatQ.add RatQ.zero (RatQ.add (RatQ.ofInt d) RatQ.zero) := by
      have : RatQ.ofInt d ≤ RatQ.add RatQ.zero (RatQ.add (RatQ.ofInt d) RatQ.zero) := by
        rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.zero, RatQ.ofInt]; push_cast; simp only [Int.mul_one, Int.add_zero, Int.zero_add]; omega
      exact RatQ.le_trans hof this
    exact RatQ.le_trans h2r_le hadd0
  · intro S hS
    let ownerOf : BallPos (PendantGraph G k hk) → Fin n := fun p =>
      Classical.choose (pendant_point_near_owner G hk p)
    have hown_spec : ∀ p, ∃ a da ka,
        EndDist p a da ∧ HasDistLe (PendantGraph G k hk) a (pendBase (ownerOf p)) ka ∧
        RatQ.add da (RatQ.ofInt ka) ≤ RatQ.ofInt k :=
      fun p => Classical.choose_spec (pendant_point_near_owner G hk p)
    have h_pair_dist : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        ownerOf p ≠ ownerOf q ∧ G.adj (ownerOf p) (ownerOf q) = false := by
      intro p hp q hq hpq
      rcases mem_of_pairwise_iff hS.2 (ptDistGe_symm (PendantGraph G k hk)) hp hq with heq | hsep
      · exact absurd heq hpq
      · rcases hown_spec p with ⟨a, da, ka, hpa, hka, hda_le⟩
        rcases hown_spec q with ⟨b, db, kb, hqb, hkb, hdb_le⟩
        have hka_kb : RatQ.add (RatQ.ofInt (ka + kb)) db ≤ RatQ.add (RatQ.ofInt ka) (RatQ.add (RatQ.ofInt kb) db) :=
          RatQ.le_trans (RatQ.add_le_add (RatQ.ofInt_add_le ka kb) (RatQ.le_refl _)) (RatQ.add_assoc_le _ _ _)
        have hsum_mid : RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb)) db) ≤
            RatQ.add (RatQ.add da (RatQ.ofInt ka)) (RatQ.add db (RatQ.ofInt kb)) := by
          have s1 := RatQ.add_le_add (RatQ.le_refl da) hka_kb
          have s2 := RatQ.add_assoc_symm_le da (RatQ.ofInt ka) (RatQ.add (RatQ.ofInt kb) db)
          have s3 := RatQ.add_le_add (RatQ.le_refl (RatQ.add da (RatQ.ofInt ka))) (RatQ.add_comm_le (RatQ.ofInt kb) db)
          exact RatQ.le_trans s1 (RatQ.le_trans s2 s3)
        constructor
        · intro heqo
          have hab : HasDistLe (PendantGraph G k hk) a b (ka + kb) :=
            hasDistLe_trans hka (heqo ▸ hasDistLe_symm hkb)
          have hge := hsep.2 a b (ka + kb) da db hab hpa hqb
          have h2k : RatQ.add (RatQ.add da (RatQ.ofInt ka)) (RatQ.add db (RatQ.ofInt kb)) ≤ RatQ.ofInt (2 * k) :=
            RatQ.le_trans (RatQ.add_le_add hda_le hdb_le) (by
              rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega)
          have hle2k := RatQ.le_trans hsum_mid h2k
          have h2k_lt : RatQ.ofInt (2 * k) < RatQ.add r r :=
            RatQ.lt_of_le_of_lt (by rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt, RatQ.one]; push_cast; omega) h2r_gt
          exact absurd (RatQ.le_trans hge hle2k) (RatQ.not_le_of_lt h2k_lt)
        · apply Classical.byContradiction
          intro hadjt
          have hadjG : G.adj (ownerOf p) (ownerOf q) = true := bool_true_of_ne_false hadjt
          have hbase_adj : (PendantGraph G k hk).adj (pendBase (ownerOf p)) (pendBase (ownerOf q)) = true := by
            dsimp [PendantGraph, pendantAdj, pendBase]
            have h1 := (ownerOf p).isLt; have h2 := (ownerOf q).isLt
            simp [h1, h2, hadjG]
          have hab : HasDistLe (PendantGraph G k hk) a b (ka + kb + 1) :=
            hasDistLe_mono (hasDistLe_trans (hasDistLe_step_right hka hbase_adj) (hasDistLe_symm hkb)) (by omega)
          have hge := hsep.2 a b (ka + kb + 1) da db hab hpa hqb
          have hle2k1 : RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb + 1)) db) ≤ RatQ.add (RatQ.ofInt (2 * k)) RatQ.one := by
            have s0 : RatQ.add (RatQ.ofInt (ka + kb + 1)) db ≤ RatQ.add (RatQ.ofInt (ka + kb)) (RatQ.add RatQ.one db) :=
              RatQ.le_trans (RatQ.add_le_add (RatQ.ofInt_add_le (ka + kb) 1) (RatQ.le_refl _)) (RatQ.add_assoc_le _ _ _)
            have s1 : RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb + 1)) db) ≤
                RatQ.add (RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb)) db)) RatQ.one := by
              have t1 := RatQ.add_le_add (RatQ.le_refl da) s0
              have t2 : RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb)) (RatQ.add RatQ.one db)) ≤
                  RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb)) (RatQ.add db RatQ.one)) :=
                RatQ.add_le_add (RatQ.le_refl da) (RatQ.add_le_add (RatQ.le_refl (RatQ.ofInt (ka + kb))) (RatQ.add_comm_le RatQ.one db))
              have t3 := RatQ.add_le_add (RatQ.le_refl da) (RatQ.add_assoc_symm_le (RatQ.ofInt (ka + kb)) db RatQ.one)
              have t4 := RatQ.add_assoc_symm_le da (RatQ.add (RatQ.ofInt (ka + kb)) db) RatQ.one
              exact RatQ.le_trans t1 (RatQ.le_trans t2 (RatQ.le_trans t3 t4))
            have s2 : RatQ.add (RatQ.add da (RatQ.add (RatQ.ofInt (ka + kb)) db)) RatQ.one ≤ RatQ.add (RatQ.ofInt (2 * k)) RatQ.one :=
              RatQ.add_le_add (RatQ.le_trans hsum_mid (RatQ.le_trans (RatQ.add_le_add hda_le hdb_le) (by
                rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega))) (RatQ.le_refl _)
            exact RatQ.le_trans s1 s2
          exact absurd (RatQ.le_trans hge hle2k1) (RatQ.not_le_of_lt h2r_gt)
    refine ⟨S.map ownerOf, ⟨nodup_map_of_injOn (fun p hp q hq heq => ?_) hS.1, ?_⟩, List.length_map _⟩
    · apply Classical.byContradiction
      intro hne
      exact (h_pair_dist p hp q hq hne).1 heq
    · intro u hu v hv
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
      by_cases hpq : p = q
      · subst hpq; exact G.irrefl _
      · exact (h_pair_dist p hp q hq hpq).2

/-! ## Section 16.2: Exact s-Subdivision Reduction for All r > 1/2 (§3.1.3) -/

/-- Canonical list of all `Fin n` elements in order `0, 1, ..., n-1`. -/
def finAll : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finAll n).map Fin.succ

theorem mem_finAll : {n : Nat} → (x : Fin n) → x ∈ finAll n
  | 0, x => Fin.elim0 x
  | _ + 1, ⟨0, _⟩ => List.Mem.head _
  | _ + 1, ⟨k + 1, hk⟩ =>
      List.Mem.tail _ (List.mem_map.mpr
        ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finAll ⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl⟩)

theorem nodup_finAll : (n : Nat) → (finAll n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj (fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (nodup_finAll n)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
      have h0 : a.val + 1 = 0 := congrArg Fin.val ha
      omega

/-- Decode a flat index `k < n * n` into an ordered pair `(u, v) : Fin n × Fin n`. -/
def finPairFromNat (n : Nat) (hn : 0 < n) (k : Fin (n * n)) : Fin n × Fin n :=
  (⟨k.val / n, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % n, Nat.mod_lt k.val hn⟩)

theorem finPairFromNat_inj (n : Nat) (hn : 0 < n) {k₁ k₂ : Fin (n * n)}
    (h : finPairFromNat n hn k₁ = finPairFromNat n hn k₂) : k₁ = k₂ := by
  have h1 : k₁.val / n = k₂.val / n := congrArg (fun p => p.1.val) h
  have h2 : k₁.val % n = k₂.val % n := congrArg (fun p => p.2.val) h
  apply Fin.ext
  have hd1 := Nat.div_add_mod k₁.val n
  have hd2 := Nat.div_add_mod k₂.val n
  rw [h1, h2] at hd1
  exact hd1.symm.trans hd2

/-- Canonical duplicate-free list of unordered edges `(u, v)` (`u < v`) of `G`. -/
def edgeList {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  if hn : 0 < n then
    ((finAll (n * n)).map (finPairFromNat n hn)).filter
      (fun p => decide (p.1.val < p.2.val) && G.adj p.1 p.2)
  else []

theorem nodup_edgeList {n : Nat} (G : SimpleGraph n) : (edgeList G).Nodup := by
  unfold edgeList
  split
  · next hn =>
    exact nodup_filter _ (nodup_map_of_inj (fun _ _ h => finPairFromNat_inj n hn h) (nodup_finAll (n * n)))
  · exact List.nodup_nil

theorem mem_edgeList_iff {n : Nat} (G : SimpleGraph n) (p : Fin n × Fin n) :
    p ∈ edgeList G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  unfold edgeList
  split
  · next hn =>
    rw [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨_, hcond⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond
    · rintro ⟨hlt, hadj⟩
      refine ⟨?_, ?_⟩
      · have hk_lt : p.1.val * n + p.2.val < n * n := by
          have hp1 : p.1.val + 1 ≤ n := p.1.isLt
          have hp2 : p.2.val < n := p.2.isLt
          have hmul : (p.1.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hp1
          have hexp : (p.1.val + 1) * n = p.1.val * n + n := Nat.succ_mul p.1.val n
          omega
        refine ⟨⟨p.1.val * n + p.2.val, hk_lt⟩, mem_finAll _, ?_⟩
        apply Prod.ext <;> apply Fin.ext
        · exact div_add_lt_eq p.1.val n p.2.val p.2.isLt
        · change (p.1.val * n + p.2.val) % n = p.2.val
          rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt p.2.isLt
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlt, hadj⟩
  · next hn =>
    have hp1 : p.1.val < n := p.1.isLt
    omega

theorem list_get_mem {α : Type} : (l : List α) → (i : Nat) → (hi : i < l.length) → l[i]'hi ∈ l
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: xs, i + 1, hi => List.Mem.tail _ (list_get_mem xs i (Nat.lt_of_succ_lt_succ hi))

theorem nodup_get_inj {α : Type} : {l : List α} → l.Nodup →
    {i j : Nat} → (hi : i < l.length) → (hj : j < l.length) → l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
      change x = xs[j]'(Nat.lt_of_succ_lt_succ hj) at heq
      have hx : x ∈ xs := heq ▸ list_get_mem xs j (Nat.lt_of_succ_lt_succ hj)
      exact absurd hx (List.nodup_cons.mp hnd).1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
      change xs[i]'(Nat.lt_of_succ_lt_succ hi) = x at heq
      have hx : x ∈ xs := heq.symm ▸ list_get_mem xs i (Nat.lt_of_succ_lt_succ hi)
      exact absurd hx (List.nodup_cons.mp hnd).1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq =>
      congrArg Nat.succ (nodup_get_inj (List.nodup_cons.mp hnd).2 _ _ heq)

/-- First index of `x` in `l`. -/
def listIdx {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else listIdx x ys + 1

theorem listIdx_lt {α : Type} [DecidableEq α] {x : α} :
    {l : List α} → x ∈ l → listIdx x l < l.length
  | [], hx => absurd hx List.not_mem_nil
  | y :: ys, hx => by
      unfold listIdx
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact Nat.succ_lt_succ (listIdx_lt hmem)

theorem listIdx_get {α : Type} [DecidableEq α] {x : α} :
    {l : List α} → (hx : x ∈ l) → l[listIdx x l]'(listIdx_lt hx) = x
  | [], hx => absurd hx List.not_mem_nil
  | y :: ys, hx => by
      unfold listIdx
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte]
        have hmem : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
        exact listIdx_get hmem

theorem pairwise_map {α β : Type} {f : α → β} {R : β → β → Prop} {l : List α}
    (hnd : l.Nodup) (hR : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R (f a) (f b)) :
    (l.map f).Pairwise R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_xs, hnd_xs⟩
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hnd_xs (fun a ha b hb hab => hR a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hne : x ≠ b := fun h => hx_xs (h ▸ hb)
    exact hR x List.mem_cons_self b (List.mem_cons_of_mem x hb) hne

theorem RatQ.zero_add_le (a : RatQ) : RatQ.zero.add a ≤ a := by
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.add]; push_cast; simp

theorem RatQ.le_zero_add (a : RatQ) : a ≤ RatQ.zero.add a := by
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.add]; push_cast; simp

theorem RatQ.add_zero_le (a : RatQ) : a.add RatQ.zero ≤ a := by
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.add]; push_cast; simp

theorem RatQ.le_add_zero (a : RatQ) : a ≤ a.add RatQ.zero := by
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.add]; push_cast; simp

theorem RatQ.add_self_one_sub_le (t : RatQ) : t.add (RatQ.one.sub t) ≤ RatQ.one := by
  rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.sub, RatQ.neg, RatQ.one, RatQ.ofInt]; push_cast
  simp only [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
  omega

theorem RatQ.one_sub_le_one_of_zero_lt {t : RatQ} (ht0 : RatQ.zero < t) :
    RatQ.one.sub t ≤ RatQ.one := by
  rw [RatQ.lt_iff] at ht0
  rw [RatQ.le_iff]
  dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.zero, RatQ.ofInt] at ht0 ⊢
  push_cast at ht0 ⊢
  omega

theorem RatQ.ptDistLe_of_via {n : Nat} {G : SimpleGraph n} {p q : BallPos G} {d d' : RatQ}
    {a b : Fin n} {k : Nat} {da db : RatQ}
    (hab : HasDistLe G a b k) (ha : EndDist p a da) (hb : EndDist q b db)
    (hle : da.add ((RatQ.ofInt ↑k).add db) ≤ d') (hd : d' ≤ d) :
    PtDistLe G p q d :=
  Or.inr ⟨a, b, k, da, db, hab, ha, hb, RatQ.le_trans hle hd⟩

private theorem RatQ.two_three_half_le_three :
    (RatQ.mkQ 3 2).add (RatQ.mkQ 3 2) ≤ RatQ.ofInt 3 := by decide

private theorem RatQ.half_add_two_le_five_half :
    RatQ.half.add ((RatQ.ofInt 1).add RatQ.one) ≤ RatQ.mkQ 5 2 := by decide

private theorem RatQ.one_lt_five_half : RatQ.one < RatQ.mkQ 5 2 := by decide

private theorem RatQ.half_add_half_le_one_local : RatQ.half.add RatQ.half ≤ RatQ.one := by decide

private theorem RatQ.zero_le_half : RatQ.zero ≤ RatQ.half := by decide

private theorem RatQ.zero_add_half_le_half : (RatQ.ofInt 0).add RatQ.half ≤ RatQ.half := by decide

private theorem RatQ.add_swap4_le (a b c d : RatQ) :
    (a.add b).add (c.add d) ≤ (a.add c).add (b.add d) := by
  have h1 : (a.add b).add (c.add d) ≤ ((a.add b).add c).add d :=
    RatQ.add_assoc_symm_le (a.add b) c d
  have h2 : (a.add b).add c ≤ (a.add c).add b := by
    have s1 := RatQ.add_assoc_le a b c
    have s2 := RatQ.add_le_add (RatQ.le_refl a) (RatQ.add_comm_le b c)
    have s3 := RatQ.add_assoc_symm_le a c b
    exact RatQ.le_trans s1 (RatQ.le_trans s2 s3)
  have h3 : ((a.add c).add b).add d ≤ (a.add c).add (b.add d) :=
    RatQ.add_assoc_le (a.add c) b d
  exact RatQ.le_trans h1 (RatQ.le_trans (RatQ.add_le_add h2 (RatQ.le_refl d)) h3)

private theorem RatQ.add_pull_front_le (x a b : RatQ) :
    a.add (x.add b) ≤ x.add (a.add b) :=
  RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl a) (RatQ.add_comm_le x b))
    (RatQ.le_trans (RatQ.add_assoc_symm_le a b x) (RatQ.add_comm_le (a.add b) x))

private theorem RatQ.add_three_five_le (dp dq ep eq : RatQ)
    (hp : dp.add ep ≤ RatQ.one) (hq : dq.add eq ≤ RatQ.one) :
    (dp.add ((RatQ.ofInt 2).add dq)).add (ep.add ((RatQ.ofInt 1).add eq)) ≤ RatQ.ofInt 5 := by
  have h1 := RatQ.add_pull_front_le (RatQ.ofInt 2) dp dq
  have h2 := RatQ.add_pull_front_le (RatQ.ofInt 1) ep eq
  have h3 := RatQ.add_swap4_le (RatQ.ofInt 2) (dp.add dq) (RatQ.ofInt 1) (ep.add eq)
  have h4 := RatQ.add_swap4_le dp dq ep eq
  have h5 : ((RatQ.ofInt 2).add (RatQ.ofInt 1)).add ((dp.add ep).add (dq.add eq)) ≤ RatQ.ofInt 5 :=
    RatQ.le_trans
      (RatQ.add_le_add (by decide : (RatQ.ofInt 2).add (RatQ.ofInt 1) ≤ RatQ.ofInt 3)
        (RatQ.add_le_add hp hq))
      (by decide)
  exact RatQ.le_trans (RatQ.add_le_add h1 h2)
    (RatQ.le_trans h3 (RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) h4) h5))

private theorem RatQ.dep_add_one_add_k_le (dep deq : RatQ) (kep keq : Nat) :
    dep.add ((RatQ.ofInt ↑(kep + (1 + keq))).add deq) ≤
      (dep.add (RatQ.ofInt ↑kep)).add ((RatQ.ofInt 1).add (deq.add (RatQ.ofInt ↑keq))) := by
  have hk1 : RatQ.ofInt ↑(kep + (1 + keq)) ≤ (RatQ.ofInt ↑kep).add (RatQ.ofInt ↑(1 + keq)) :=
    RatQ.ofInt_add_le kep (1 + keq)
  have hk2 : RatQ.ofInt ↑(1 + keq) ≤ (RatQ.ofInt 1).add (RatQ.ofInt ↑keq) :=
    RatQ.ofInt_add_le 1 keq
  have ha : (RatQ.ofInt ↑(kep + (1 + keq))).add deq ≤
      ((RatQ.ofInt ↑kep).add ((RatQ.ofInt 1).add (RatQ.ofInt ↑keq))).add deq :=
    RatQ.add_le_add (RatQ.le_trans hk1 (RatQ.add_le_add (RatQ.le_refl _) hk2)) (RatQ.le_refl deq)
  have hb : ((RatQ.ofInt ↑kep).add ((RatQ.ofInt 1).add (RatQ.ofInt ↑keq))).add deq ≤
      (RatQ.ofInt ↑kep).add (((RatQ.ofInt 1).add (RatQ.ofInt ↑keq)).add deq) :=
    RatQ.add_assoc_le (RatQ.ofInt ↑kep) ((RatQ.ofInt 1).add (RatQ.ofInt ↑keq)) deq
  have hc : ((RatQ.ofInt 1).add (RatQ.ofInt ↑keq)).add deq ≤
      (RatQ.ofInt 1).add (deq.add (RatQ.ofInt ↑keq)) :=
    RatQ.le_trans (RatQ.add_assoc_le (RatQ.ofInt 1) (RatQ.ofInt ↑keq) deq)
      (RatQ.add_le_add (RatQ.le_refl _) (RatQ.add_comm_le _ _))
  have hd : dep.add ((RatQ.ofInt ↑kep).add ((RatQ.ofInt 1).add (deq.add (RatQ.ofInt ↑keq)))) ≤
      (dep.add (RatQ.ofInt ↑kep)).add ((RatQ.ofInt 1).add (deq.add (RatQ.ofInt ↑keq))) :=
    RatQ.add_assoc_symm_le dep (RatQ.ofInt ↑kep) ((RatQ.ofInt 1).add (deq.add (RatQ.ofInt ↑keq)))
  exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl dep)
    (RatQ.le_trans ha (RatQ.le_trans hb (RatQ.add_le_add (RatQ.le_refl _) hc)))) hd

private theorem RatQ.add_nat_add_nat_le (dp dq : RatQ) (kp kq L : Nat)
    (hp : dp.add (RatQ.ofInt ↑kp) ≤ RatQ.ofInt ↑L)
    (hq : dq.add (RatQ.ofInt ↑kq) ≤ RatQ.ofInt ↑L) :
    dp.add ((RatQ.ofInt ↑(kp + kq)).add dq) ≤ RatQ.ofInt ↑(2 * L + 2) := by
  have hk := RatQ.ofInt_add_le kp kq
  have h1 : dp.add ((RatQ.ofInt ↑(kp + kq)).add dq) ≤
      (dp.add (RatQ.ofInt ↑kp)).add ((RatQ.ofInt ↑kq).add dq) :=
    RatQ.le_trans
      (RatQ.add_le_add (RatQ.le_refl dp)
        (RatQ.le_trans (RatQ.add_le_add hk (RatQ.le_refl dq))
          (RatQ.add_assoc_le (RatQ.ofInt ↑kp) (RatQ.ofInt ↑kq) dq)))
      (RatQ.add_assoc_symm_le dp (RatQ.ofInt ↑kp) ((RatQ.ofInt ↑kq).add dq))
  have h2 : (dp.add (RatQ.ofInt ↑kp)).add ((RatQ.ofInt ↑kq).add dq) ≤
      (RatQ.ofInt ↑L).add (RatQ.ofInt ↑L) :=
    RatQ.add_le_add hp (RatQ.le_trans (RatQ.add_comm_le _ _) hq)
  have h3 : (RatQ.ofInt ↑L).add (RatQ.ofInt ↑L) ≤ RatQ.ofInt ↑(2 * L + 2) := by
    rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

private theorem RatQ.add_nat_two_add_nat_le (dp dq : RatQ) (kp kq L : Nat)
    (hp : dp.add (RatQ.ofInt ↑kp) ≤ RatQ.ofInt ↑L)
    (hq : dq.add (RatQ.ofInt ↑kq) ≤ RatQ.ofInt ↑L) :
    dp.add ((RatQ.ofInt ↑(kp + (2 + kq))).add dq) ≤ RatQ.ofInt ↑(2 * L + 2) := by
  have hk1 := RatQ.ofInt_add_le kp (2 + kq)
  have hk2 := RatQ.ofInt_add_le 2 kq
  have ha : (RatQ.ofInt ↑(kp + (2 + kq))).add dq ≤
      ((RatQ.ofInt ↑kp).add ((RatQ.ofInt 2).add (RatQ.ofInt ↑kq))).add dq :=
    RatQ.add_le_add (RatQ.le_trans hk1 (RatQ.add_le_add (RatQ.le_refl _) hk2)) (RatQ.le_refl dq)
  have hb : ((RatQ.ofInt ↑kp).add ((RatQ.ofInt 2).add (RatQ.ofInt ↑kq))).add dq ≤
      (RatQ.ofInt ↑kp).add (((RatQ.ofInt 2).add (RatQ.ofInt ↑kq)).add dq) :=
    RatQ.add_assoc_le (RatQ.ofInt ↑kp) ((RatQ.ofInt 2).add (RatQ.ofInt ↑kq)) dq
  have hc : ((RatQ.ofInt 2).add (RatQ.ofInt ↑kq)).add dq ≤
      (RatQ.ofInt 2).add (dq.add (RatQ.ofInt ↑kq)) :=
    RatQ.le_trans (RatQ.add_assoc_le (RatQ.ofInt 2) (RatQ.ofInt ↑kq) dq)
      (RatQ.add_le_add (RatQ.le_refl _) (RatQ.add_comm_le _ _))
  have hd : dp.add ((RatQ.ofInt ↑kp).add ((RatQ.ofInt 2).add (dq.add (RatQ.ofInt ↑kq)))) ≤
      (dp.add (RatQ.ofInt ↑kp)).add ((RatQ.ofInt 2).add (dq.add (RatQ.ofInt ↑kq))) :=
    RatQ.add_assoc_symm_le dp (RatQ.ofInt ↑kp) ((RatQ.ofInt 2).add (dq.add (RatQ.ofInt ↑kq)))
  have h1 := RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl dp)
    (RatQ.le_trans ha (RatQ.le_trans hb (RatQ.add_le_add (RatQ.le_refl _) hc)))) hd
  have h2 : (dp.add (RatQ.ofInt ↑kp)).add ((RatQ.ofInt 2).add (dq.add (RatQ.ofInt ↑kq))) ≤
      (RatQ.ofInt ↑L).add ((RatQ.ofInt 2).add (RatQ.ofInt ↑L)) :=
    RatQ.add_le_add hp (RatQ.add_le_add (RatQ.le_refl _) hq)
  have h3 : (RatQ.ofInt ↑L).add ((RatQ.ofInt 2).add (RatQ.ofInt ↑L)) ≤ RatQ.ofInt ↑(2 * L + 2) := by
    rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

/-- Helper adjacency predicate for `IncidenceCliqueGraph`. -/
def incCliqueAdj {n : Nat} (G : SimpleGraph n)
    (x y : Fin (n + (edgeList G).length)) : Bool :=
  if _ : x.val < n then
    if _ : y.val < n then false
    else
      let e := (edgeList G)[y.val - n]'(by omega)
      decide (x.val = e.1.val ∨ x.val = e.2.val)
  else
    if _ : y.val < n then
      let e := (edgeList G)[x.val - n]'(by omega)
      decide (y.val = e.1.val ∨ y.val = e.2.val)
    else
      decide (x.val ≠ y.val)

/-- Incidence-clique graph `H(G)` on `V(G) ⊔ E(G)` where `E(G)` forms a clique
    and `v ∈ V(G)` connects to every incident edge `e ∈ E(G)`. -/
def IncidenceCliqueGraph {n : Nat} (G : SimpleGraph n) :
    SimpleGraph (n + (edgeList G).length) where
  adj := incCliqueAdj G
  symm u v := by
    unfold incCliqueAdj
    by_cases hu : u.val < n <;> by_cases hv : v.val < n
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte, ne_comm]
  irrefl v := by
    unfold incCliqueAdj
    by_cases hv : v.val < n
    · simp only [hv, ↓reduceDIte]
    · simp only [hv, ↓reduceDIte, decide_eq_false_iff_not]
      exact fun h => h rfl

def incV {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    Fin (n + (edgeList G).length) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩

def incE {n : Nat} (G : SimpleGraph n) (ei : Fin (edgeList G).length) :
    Fin (n + (edgeList G).length) :=
  ⟨n + ei.val, by omega⟩

theorem incV_inj {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (h : incV G u = incV G v) : u = v :=
  Fin.ext (congrArg (fun z : Fin (n + (edgeList G).length) => z.val) h)

theorem incV_adj_incE {n : Nat} (G : SimpleGraph n) (v : Fin n)
    (ei : Fin (edgeList G).length) :
    (IncidenceCliqueGraph G).adj (incV G v) (incE G ei) = true ↔
      v = ((edgeList G)[ei.val]'ei.isLt).1 ∨ v = ((edgeList G)[ei.val]'ei.isLt).2 := by
  change incCliqueAdj G (incV G v) (incE G ei) = true ↔ _
  have hlt : (incV G v).val < n := v.isLt
  have hge : ¬ ((incE G ei).val < n) := by simp [incE]
  simp only [incCliqueAdj, hlt, hge, ↓reduceDIte, decide_eq_true_eq]
  have hsub : (incE G ei).val - n = ei.val := by simp [incE]
  simp only [hsub, incV]
  exact ⟨fun h => h.elim (fun h1 => Or.inl (Fin.ext h1)) (fun h2 => Or.inr (Fin.ext h2)),
         fun h => h.elim (fun h1 => Or.inl (congrArg Fin.val h1)) (fun h2 => Or.inr (congrArg Fin.val h2))⟩

theorem incE_adj_incE {n : Nat} (G : SimpleGraph n) {e₁ e₂ : Fin (edgeList G).length}
    (hne : e₁ ≠ e₂) :
    (IncidenceCliqueGraph G).adj (incE G e₁) (incE G e₂) = true := by
  change incCliqueAdj G (incE G e₁) (incE G e₂) = true
  have hg1 : ¬ ((incE G e₁).val < n) := by simp [incE]
  have hg2 : ¬ ((incE G e₂).val < n) := by simp [incE]
  simp only [incCliqueAdj, hg1, hg2, ↓reduceDIte, decide_eq_true_eq]
  intro heq
  apply hne
  apply Fin.ext
  have : n + e₁.val = n + e₂.val := heq
  omega

theorem inc_dist2_contra {n : Nat} (G : SimpleGraph n)
    {u v : Fin n} (hne : u ≠ v) (hnonadj : G.adj u v = false)
    {x y : Fin (n + (edgeList G).length)} (hx : x = incV G u) (hy : y = incV G v)
    (h : HasDistLe (IncidenceCliqueGraph G) x y 2) : False := by
  cases h with
  | refl _ _ => exact hne (incV_inj G (hx.symm.trans hy))
  | @step _ z _ _ h1 h2 =>
    rw [hx] at h1
    rcases (hasDistLe_one_iff).mp h2 with rfl | hadj2
    · rw [hy] at h1
      change incCliqueAdj G (incV G u) (incV G v) = true at h1
      simp [incCliqueAdj, incV, u.isLt, v.isLt] at h1
    · rw [hy] at hadj2
      by_cases hz : z.val < n
      · change incCliqueAdj G (incV G u) z = true at h1
        simp [incCliqueAdj, incV, u.isLt, hz] at h1
      · let ei : Fin (edgeList G).length := ⟨z.val - n, by omega⟩
        have hz_eq : z = incE G ei := Fin.ext (by simp [incE, ei]; omega)
        rw [hz_eq] at h1 hadj2
        rw [(IncidenceCliqueGraph G).symm] at hadj2
        have hu := (incV_adj_incE G u ei).mp h1
        have hv := (incV_adj_incE G v ei).mp hadj2
        have hei_mem := list_get_mem (edgeList G) ei.val ei.isLt
        have hadj_e := ((mem_edgeList_iff G _).mp hei_mem).2
        rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
        · exact hne (hu1.trans hv1.symm)
        · rw [hu1, hv2, hadj_e] at hnonadj; exact Bool.false_ne_true hnonadj.symm
        · rw [G.symm] at hadj_e; rw [hu2, hv1, hadj_e] at hnonadj; exact Bool.false_ne_true hnonadj.symm
        · exact hne (hu2.trans hv2.symm)

theorem inc_dist_ge_three_of_nonadj {n : Nat} (G : SimpleGraph n)
    {u v : Fin n} (hne : u ≠ v) (hnonadj : G.adj u v = false)
    (d : Nat) (h : HasDistLe (IncidenceCliqueGraph G) (incV G u) (incV G v) d) : 3 ≤ d := by
  cases d with
  | zero => exact absurd (incV_inj G ((hasDistLe_zero_iff).mp h)) hne
  | succ d1 =>
    cases d1 with
    | zero =>
      exfalso
      rcases (hasDistLe_one_iff).mp h with heq | hadj
      · exact hne (incV_inj G heq)
      · change incCliqueAdj G (incV G u) (incV G v) = true at hadj
        simp [incCliqueAdj, incV, u.isLt, v.isLt] at hadj
    | succ d2 =>
      cases d2 with
      | zero => exact False.elim (inc_dist2_contra G hne hnonadj rfl rfl h)
      | succ _ => omega

theorem RatQ.five_lt_four_mul_of_five_fourths_lt {r : RatQ}
    (hr : RatQ.mkQ 5 4 < r) :
    RatQ.ofInt 5 < (r.add r).add (r.add r) := by
  rw [RatQ.lt_iff] at hr
  rw [RatQ.lt_iff]
  dsimp [RatQ.mkQ, RatQ.add, RatQ.ofInt] at hr ⊢
  push_cast at hr ⊢
  have h54 : (5 : Int) * (r.den : Int) < r.num * 4 := by omega
  have hden : (0 : Int) < (r.den : Int) := RatQ.den_int_pos r
  have hd3 : (0 : Int) < (r.den : Int) * (r.den : Int) * (r.den : Int) :=
    Int.mul_pos (Int.mul_pos hden hden) hden
  have hmul : ((5 : Int) * (r.den : Int)) * ((r.den : Int) * (r.den : Int) * (r.den : Int)) <
      (r.num * 4) * ((r.den : Int) * (r.den : Int) * (r.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h54 hd3
  have hl : (5 : Int) * ((r.den : Int) * (r.den : Int) * ((r.den : Int) * (r.den : Int))) =
      ((5 : Int) * (r.den : Int)) * ((r.den : Int) * (r.den : Int) * (r.den : Int)) := by ac_rfl
  have hr2 : ((r.num * (r.den : Int) + r.num * (r.den : Int)) * ((r.den : Int) * (r.den : Int)) +
      (r.num * (r.den : Int) + r.num * (r.den : Int)) * ((r.den : Int) * (r.den : Int))) * 1 =
      (r.num * 4) * ((r.den : Int) * (r.den : Int) * (r.den : Int)) := by
    have ha : ∀ x : Int, x + x = x * 2 := fun x => by omega
    rw [Int.mul_one, ha, ha]
    have hm : r.num * (r.den : Int) * 2 * ((r.den : Int) * (r.den : Int)) * 2 =
        (r.num * (2 * 2)) * ((r.den : Int) * (r.den : Int) * (r.den : Int)) := by ac_rfl
    rw [hm]; rfl
  rw [hl, hr2]
  exact hmul

theorem RatQ.five_half_lt_double_of_five_fourths_lt {r : RatQ}
    (hr : RatQ.mkQ 5 4 < r) :
    RatQ.mkQ 5 2 < r.add r := by
  rw [RatQ.lt_iff] at hr
  rw [RatQ.lt_iff]
  dsimp [RatQ.mkQ, RatQ.add] at hr ⊢
  push_cast at hr ⊢
  have h54 : (5 : Int) * (r.den : Int) < r.num * 4 := by omega
  have hden : (0 : Int) < (r.den : Int) := RatQ.den_int_pos r
  have hmul : ((5 : Int) * (r.den : Int)) * (r.den : Int) < (r.num * 4) * (r.den : Int) :=
    Int.mul_lt_mul_of_pos_right h54 hden
  have hl : (5 : Int) * ((r.den : Int) * (r.den : Int)) = ((5 : Int) * (r.den : Int)) * (r.den : Int) := by ac_rfl
  have hr2 : (r.num * (r.den : Int) + r.num * (r.den : Int)) * 2 = (r.num * 4) * (r.den : Int) := by
    have ha : r.num * (r.den : Int) + r.num * (r.den : Int) = r.num * (r.den : Int) * 2 := by omega
    rw [ha]
    have hm : r.num * (r.den : Int) * 2 * 2 = (r.num * (2 * 2)) * (r.den : Int) := by ac_rfl
    rw [hm]; rfl
  rw [hl, hr2]
  exact hmul

/-- Exact reduction from discrete Independent Set to continuous `r`-Independent Set
    for all `5/4 < r ≤ 3/2` via `IncidenceCliqueGraph G` (assuming `0 < n` and no isolated vertices). -/
theorem incidence_clique_alpha_r_exact {n : Nat} (G : SimpleGraph n)
    (hn : 0 < n) (hnoiso : ∀ v : Fin n, ∃ w : Fin n, G.adj v w = true)
    {r : RatQ} (hrlo : RatQ.mkQ 5 4 < r) (hrhi : r ≤ RatQ.mkQ 3 2) :
    (∀ I : List (Fin n), IsIndepSet G I →
      ∃ S : List (BallPos (IncidenceCliqueGraph G)),
        IsRIndepSet (IncidenceCliqueGraph G) r S ∧ S.length = I.length) ∧
    (∀ S : List (BallPos (IncidenceCliqueGraph G)),
      IsRIndepSet (IncidenceCliqueGraph G) r S →
      ∃ I : List (Fin n), IsIndepSet G I ∧ I.length = S.length) := by
  let H := IncidenceCliqueGraph G
  have hr2_le_3 : r.add r ≤ RatQ.ofInt 3 :=
    RatQ.le_trans (RatQ.add_le_add hrhi hrhi) RatQ.two_three_half_le_three
  have h52_lt : RatQ.mkQ 5 2 < r.add r := RatQ.five_half_lt_double_of_five_fourths_lt hrlo
  have h5_lt_4r : RatQ.ofInt 5 < (r.add r).add (r.add r) := RatQ.five_lt_four_mul_of_five_fourths_lt hrlo
  constructor
  · intro I hI
    refine ⟨I.map (fun v => BallPos.vertex (incV G v)), ⟨?_, ?_⟩, List.length_map _⟩
    · exact nodup_map_of_inj (fun _ _ h => by injection h with hv; exact incV_inj G hv) hI.1
    · refine pairwise_map hI.1 ?_
      intro u hu v hv huv
      have hnonadj : G.adj u v = false := hI.2 u hu v hv
      refine ⟨trivial, ?_⟩
      intro a b k da db hab ha hb
      dsimp [EndDist] at ha hb
      rcases ha with ⟨rfl, rfl⟩
      rcases hb with ⟨rfl, rfl⟩
      have hk3 : 3 ≤ k := inc_dist_ge_three_of_nonadj G huv hnonadj k hab
      have h3_le : RatQ.ofInt 3 ≤ RatQ.zero.add ((RatQ.ofInt ↑k).add RatQ.zero) := by
        have hk3' : RatQ.ofInt 3 ≤ RatQ.ofInt ↑k := RatQ.ofInt_le_of_nat_le hk3
        exact RatQ.le_trans hk3'
          (RatQ.le_trans (RatQ.le_add_zero _) (RatQ.le_zero_add _))
      exact RatQ.le_trans hr2_le_3 h3_le
  · intro S hS
    have hex_e : ∀ p : BallPos H, ∃ (ap : Fin (n + (edgeList G).length)) (ep : Fin (edgeList G).length)
        (da : RatQ) (ka : Nat),
        EndDist p ap da ∧ HasDistLe H ap (incE G ep) ka ∧ da.add (RatQ.ofInt ↑ka) ≤ RatQ.one := by
      intro p
      cases p with
      | vertex x =>
        by_cases hx : x.val < n
        · let u : Fin n := ⟨x.val, hx⟩
          obtain ⟨w, hadj⟩ := hnoiso u
          by_cases hlt : u.val < w.val
          · have hmem : (u, w) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩
            let ep : Fin (edgeList G).length := ⟨listIdx (u, w) (edgeList G), listIdx_lt hmem⟩
            have hget : (edgeList G)[ep.val]'ep.isLt = (u, w) := listIdx_get hmem
            have hx_eq : x = incV G u := Fin.ext rfl
            have hadj_h : H.adj x (incE G ep) = true := by
              rw [hx_eq]
              exact (incV_adj_incE G u ep).mpr (Or.inl (congrArg Prod.fst hget).symm)
            refine ⟨x, ep, RatQ.zero, 1, ⟨rfl, rfl⟩, HasDistLe.step hadj_h (HasDistLe.refl _ 0), ?_⟩
            exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_refl _)
          · have hne : u.val ≠ w.val := fun heq => by
              have : u = w := Fin.ext heq
              rw [this, G.irrefl] at hadj; exact Bool.false_ne_true hadj
            have hlt' : w.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
            have hadj' : G.adj w u = true := by rw [G.symm]; exact hadj
            have hmem : (w, u) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt', hadj'⟩
            let ep : Fin (edgeList G).length := ⟨listIdx (w, u) (edgeList G), listIdx_lt hmem⟩
            have hget : (edgeList G)[ep.val]'ep.isLt = (w, u) := listIdx_get hmem
            have hx_eq : x = incV G u := Fin.ext rfl
            have hadj_h : H.adj x (incE G ep) = true := by
              rw [hx_eq]
              exact (incV_adj_incE G u ep).mpr (Or.inr (congrArg Prod.snd hget).symm)
            refine ⟨x, ep, RatQ.zero, 1, ⟨rfl, rfl⟩, HasDistLe.step hadj_h (HasDistLe.refl _ 0), ?_⟩
            exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_refl _)
        · let ep : Fin (edgeList G).length := ⟨x.val - n, by omega⟩
          have hx_eq : x = incE G ep := Fin.ext (by simp [incE, ep]; omega)
          refine ⟨x, ep, RatQ.zero, 0, ⟨rfl, rfl⟩, hx_eq ▸ HasDistLe.refl _ 0, ?_⟩
          exact RatQ.le_trans (RatQ.zero_add_le _) RatQ.zero_le_one
      | edge u v hadj hlt t ht0 ht1 =>
        have hv_ge : ¬ (v.val < n) := by
          intro hvn
          change incCliqueAdj G u v = true at hadj
          by_cases hun : u.val < n
          · simp [incCliqueAdj, hun, hvn] at hadj
          · omega
        let ep : Fin (edgeList G).length := ⟨v.val - n, by omega⟩
        have hv_eq : v = incE G ep := Fin.ext (by simp [incE, ep]; omega)
        refine ⟨v, ep, RatQ.one.sub t, 0, Or.inr ⟨rfl, rfl⟩, hv_eq ▸ HasDistLe.refl _ 0, ?_⟩
        exact RatQ.le_trans (RatQ.add_zero_le _) (RatQ.one_sub_le_one_of_zero_lt ht0)
    let isEZone (p : BallPos H) : Prop :=
      ∃ (ep : Fin (edgeList G).length) (de : RatQ),
        EndDist p (incE G ep) de ∧ de ≤ RatQ.half
    have h_ezone_contra : ∀ p ∈ S, isEZone p → ∀ q ∈ S, q = p := by
      intro p hp ⟨ep, dep, hep, hdep⟩ q hq
      apply Classical.byContradiction
      intro hne
      obtain ⟨aq, eq, daq, kq, haq, hqwalk, hqle⟩ := hex_e q
      have h_dist_e : HasDistLe H (incE G ep) (incE G eq) 1 := by
        by_cases heq : ep = eq
        · subst heq; exact HasDistLe.refl _ 1
        · exact HasDistLe.step (incE_adj_incE G heq) (HasDistLe.refl _ 0)
      have hwalk : HasDistLe H (incE G ep) aq (1 + kq) :=
        hasDistLe_trans h_dist_e (hasDistLe_symm hqwalk)
      have hsum : dep.add ((RatQ.ofInt ↑(1 + kq)).add daq) ≤ RatQ.mkQ 5 2 := by
        have h1k : RatQ.ofInt ↑(1 + kq) ≤ (RatQ.ofInt 1).add (RatQ.ofInt ↑kq) :=
          RatQ.ofInt_add_le 1 kq
        have h_mid : (RatQ.ofInt ↑(1 + kq)).add daq ≤ (RatQ.ofInt 1).add ((RatQ.ofInt ↑kq).add daq) :=
          RatQ.le_trans (RatQ.add_le_add h1k (RatQ.le_refl _)) (RatQ.add_assoc_le _ _ _)
        have h_kq : (RatQ.ofInt ↑kq).add daq ≤ RatQ.one :=
          RatQ.le_trans (RatQ.add_comm_le _ _) hqle
        have h_right : (RatQ.ofInt ↑(1 + kq)).add daq ≤ (RatQ.ofInt 1).add RatQ.one :=
          RatQ.le_trans h_mid (RatQ.add_le_add (RatQ.le_refl _) h_kq)
        have h_all : dep.add ((RatQ.ofInt ↑(1 + kq)).add daq) ≤ RatQ.half.add ((RatQ.ofInt 1).add RatQ.one) :=
          RatQ.add_le_add hdep h_right
        exact RatQ.le_trans h_all RatQ.half_add_two_le_five_half
      rcases mem_of_pairwise_iff hS.2 (ptDistGe_symm _) hp hq with heq_pq | hge
      · exact hne heq_pq.symm
      · exact absurd (RatQ.le_trans (hge.2 (incE G ep) aq (1 + kq) dep daq hwalk hep haq) hsum)
          (RatQ.not_le_of_lt h52_lt)
    by_cases he : ∃ p ∈ S, isEZone p
    · rcases he with ⟨p, hp, hpe⟩
      have hlen : S.length = 1 := by
        cases S with
        | nil => exact absurd hp List.not_mem_nil
        | cons x xs =>
          cases xs with
          | nil => rfl
          | cons y ys =>
            exfalso
            have hx : x = p := h_ezone_contra p hp hpe x List.mem_cons_self
            have hy : y = p := h_ezone_contra p hp hpe y (List.mem_cons_of_mem x List.mem_cons_self)
            have hxy : x = y := hx.trans hy.symm
            rw [hxy] at hS
            exact (List.nodup_cons.mp hS.1).1 List.mem_cons_self
      refine ⟨[⟨0, hn⟩], ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun u hu v hv => ?_⟩, by simp [hlen]⟩
      simp only [List.mem_singleton] at hu hv
      subst hu; subst hv
      exact G.irrefl _
    · have hvzone : ∀ p ∈ S, ∃ (u : Fin n) (dp : RatQ) (ep : Fin (edgeList G).length)
          (ap : Fin (n + (edgeList G).length)) (de : RatQ) (ke : Nat),
          EndDist p (incV G u) dp ∧ dp ≤ RatQ.half ∧
          EndDist p ap de ∧ HasDistLe H ap (incE G ep) ke ∧
          dp.add (de.add (RatQ.ofInt ↑ke)) ≤ RatQ.one := by
        intro p hp
        cases p with
        | vertex x =>
          have hlt_x : x.val < n := by
            apply Classical.byContradiction
            intro hge
            apply he
            let ep : Fin (edgeList G).length := ⟨x.val - n, by omega⟩
            refine ⟨.vertex x, hp, ep, RatQ.zero, ⟨Fin.ext (by simp [incE, ep]; omega), rfl⟩, RatQ.zero_le_half⟩
          let u : Fin n := ⟨x.val, hlt_x⟩
          obtain ⟨w, hadj⟩ := hnoiso u
          by_cases hlt : u.val < w.val
          · have hmem : (u, w) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩
            let ep : Fin (edgeList G).length := ⟨listIdx (u, w) (edgeList G), listIdx_lt hmem⟩
            have hget : (edgeList G)[ep.val]'ep.isLt = (u, w) := listIdx_get hmem
            have hx_eq : x = incV G u := Fin.ext rfl
            have hadj_h : H.adj x (incE G ep) = true := by
              rw [hx_eq]; exact (incV_adj_incE G u ep).mpr (Or.inl (congrArg Prod.fst hget).symm)
            refine ⟨u, RatQ.zero, ep, x, RatQ.zero, 1, ⟨hx_eq, rfl⟩, RatQ.zero_le_half, ⟨rfl, rfl⟩,
              HasDistLe.step hadj_h (HasDistLe.refl _ 0), ?_⟩
            exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_refl _))
          · have hne : u.val ≠ w.val := fun heq => by
              have : u = w := Fin.ext heq
              rw [this, G.irrefl] at hadj; exact Bool.false_ne_true hadj
            have hlt' : w.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
            have hadj' : G.adj w u = true := by rw [G.symm]; exact hadj
            have hmem : (w, u) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt', hadj'⟩
            let ep : Fin (edgeList G).length := ⟨listIdx (w, u) (edgeList G), listIdx_lt hmem⟩
            have hget : (edgeList G)[ep.val]'ep.isLt = (w, u) := listIdx_get hmem
            have hx_eq : x = incV G u := Fin.ext rfl
            have hadj_h : H.adj x (incE G ep) = true := by
              rw [hx_eq]; exact (incV_adj_incE G u ep).mpr (Or.inr (congrArg Prod.snd hget).symm)
            refine ⟨u, RatQ.zero, ep, x, RatQ.zero, 1, ⟨hx_eq, rfl⟩, RatQ.zero_le_half, ⟨rfl, rfl⟩,
              HasDistLe.step hadj_h (HasDistLe.refl _ 0), ?_⟩
            exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_refl _))
        | edge u v hadj hlt t ht0 ht1 =>
          have hv_ge : ¬ (v.val < n) := by
            intro hvn
            change incCliqueAdj G u v = true at hadj
            by_cases hun : u.val < n
            · simp [incCliqueAdj, hun, hvn] at hadj
            · omega
          let ep : Fin (edgeList G).length := ⟨v.val - n, by omega⟩
          have hv_eq : v = incE G ep := Fin.ext (by simp [incE, ep]; omega)
          have hu_lt : u.val < n := by
            apply Classical.byContradiction
            intro huge
            apply he
            by_cases hth : t ≤ RatQ.half
            · let eu : Fin (edgeList G).length := ⟨u.val - n, by omega⟩
              exact ⟨.edge u v hadj hlt t ht0 ht1, hp, eu, t,
                Or.inl ⟨Fin.ext (by simp [incE, eu]; omega), rfl⟩, hth⟩
            · exact ⟨.edge u v hadj hlt t ht0 ht1, hp, ep, RatQ.one.sub t,
                Or.inr ⟨hv_eq, rfl⟩, RatQ.sub_one_lt_half_of_not_le_half hth⟩
          have hth : t ≤ RatQ.half := by
            apply Classical.byContradiction
            intro hnot
            exact he ⟨.edge u v hadj hlt t ht0 ht1, hp, ep, RatQ.one.sub t,
              Or.inr ⟨hv_eq, rfl⟩, RatQ.sub_one_lt_half_of_not_le_half hnot⟩
          refine ⟨⟨u.val, hu_lt⟩, t, ep, v, RatQ.one.sub t, 0,
            Or.inl ⟨Fin.ext rfl, rfl⟩, hth, Or.inr ⟨rfl, rfl⟩,
            hv_eq ▸ HasDistLe.refl _ 0, ?_⟩
          have h0 := RatQ.add_zero_le (RatQ.one.sub t)
          exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl t) h0) (RatQ.add_self_one_sub_le t)
      letI := Classical.propDecidable
      let ownerOf (p : BallPos H) : Fin n :=
        if hp : p ∈ S then Classical.choose (hvzone p hp) else ⟨0, hn⟩
      have h_pair_ok : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          ownerOf p ≠ ownerOf q ∧ G.adj (ownerOf p) (ownerOf q) = false := by
        intro p hp q hq hpq
        have hspec_p := Classical.choose_spec (hvzone p hp)
        have hspec_q := Classical.choose_spec (hvzone q hq)
        obtain ⟨dpp, epp, app, dep, kep, hp_end, hdp_half, hp_ap, hp_walk, hp_sum⟩ := hspec_p
        obtain ⟨dpq, epq, apq, deq, keq, hq_end, hdq_half, hq_ap, hq_walk, hq_sum⟩ := hspec_q
        have hop : ownerOf p = Classical.choose (hvzone p hp) := by simp [ownerOf, hp]
        have hoq : ownerOf q = Classical.choose (hvzone q hq) := by simp [ownerOf, hq]
        rcases mem_of_pairwise_iff hS.2 (ptDistGe_symm _) hp hq with heq_pq | hge
        · exact absurd heq_pq hpq
        · constructor
          · intro heq
            rw [hop, hoq] at heq
            have hr_le : r.add r ≤ RatQ.one := by
              have hle := hge.2 (incV G (Classical.choose (hvzone p hp)))
                (incV G (Classical.choose (hvzone p hp))) 0 dpp dpq
                (HasDistLe.refl _ 0) hp_end (heq ▸ hq_end)
              have h0 : dpp.add ((RatQ.ofInt 0).add dpq) ≤ RatQ.one := by
                have h_inner : (RatQ.ofInt 0).add dpq ≤ RatQ.half :=
                  RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) hdq_half) RatQ.zero_add_half_le_half
                exact RatQ.le_trans (RatQ.add_le_add hdp_half h_inner) RatQ.half_add_half_le_one_local
              exact RatQ.le_trans hle h0
            exact absurd (RatQ.lt_of_lt_of_le (RatQ.lt_of_lt_of_le RatQ.one_lt_five_half (RatQ.le_of_lt h52_lt)) hr_le)
              (RatQ.lt_irrefl _)
          · apply Classical.byContradiction
            intro hadj_neg
            have hadj_true : G.adj (ownerOf p) (ownerOf q) = true := by
              cases hval : G.adj (ownerOf p) (ownerOf q)
              · contradiction
              · rfl
            let u := Classical.choose (hvzone p hp)
            let v := Classical.choose (hvzone q hq)
            have hadj_uv : G.adj u v = true := by simpa [u, v, hop, hoq] using hadj_true
            have h2walk : HasDistLe H (incV G u) (incV G v) 2 := by
              by_cases hlt : u.val < v.val
              · have hmem : (u, v) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj_uv⟩
                let em : Fin (edgeList G).length := ⟨listIdx (u, v) (edgeList G), listIdx_lt hmem⟩
                have hget := listIdx_get hmem
                have h1 : H.adj (incV G u) (incE G em) = true :=
                  (incV_adj_incE G u em).mpr (Or.inl (congrArg Prod.fst hget).symm)
                have h2 : H.adj (incE G em) (incV G v) = true := by
                  rw [H.symm]; exact (incV_adj_incE G v em).mpr (Or.inr (congrArg Prod.snd hget).symm)
                exact HasDistLe.step h1 (HasDistLe.step h2 (HasDistLe.refl _ 0))
              · have hne_uv : u.val ≠ v.val := fun heq => by
                  have : u = v := Fin.ext heq
                  rw [this, G.irrefl] at hadj_uv; exact Bool.false_ne_true hadj_uv
                have hlt' : v.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne_uv.symm
                have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj_uv
                have hmem : (v, u) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt', hadj'⟩
                let em : Fin (edgeList G).length := ⟨listIdx (v, u) (edgeList G), listIdx_lt hmem⟩
                have hget := listIdx_get hmem
                have h1 : H.adj (incV G u) (incE G em) = true :=
                  (incV_adj_incE G u em).mpr (Or.inr (congrArg Prod.snd hget).symm)
                have h2 : H.adj (incE G em) (incV G v) = true := by
                  rw [H.symm]; exact (incV_adj_incE G v em).mpr (Or.inl (congrArg Prod.fst hget).symm)
                exact HasDistLe.step h1 (HasDistLe.step h2 (HasDistLe.refl _ 0))
            have h_bd1 : r.add r ≤ dpp.add ((RatQ.ofInt 2).add dpq) :=
              hge.2 (incV G u) (incV G v) 2 dpp dpq h2walk hp_end hq_end
            have h_ewalk : HasDistLe H app apq (kep + (1 + keq)) := by
              have he1 : HasDistLe H (incE G epp) (incE G epq) 1 := by
                by_cases heq : epp = epq
                · subst heq; exact HasDistLe.refl _ 1
                · exact HasDistLe.step (incE_adj_incE G heq) (HasDistLe.refl _ 0)
              exact hasDistLe_trans hp_walk (hasDistLe_trans he1 (hasDistLe_symm hq_walk))
            have h_bd2 : r.add r ≤ dep.add ((RatQ.ofInt ↑(kep + (1 + keq))).add deq) :=
              hge.2 app apq (kep + (1 + keq)) dep deq h_ewalk hp_ap hq_ap
            have h_total_le5 := RatQ.le_trans
              (RatQ.add_le_add (RatQ.le_refl _) (RatQ.dep_add_one_add_k_le dep deq kep keq))
              (RatQ.add_three_five_le dpp dpq (dep.add (RatQ.ofInt ↑kep)) (deq.add (RatQ.ofInt ↑keq)) hp_sum hq_sum)
            exact absurd (RatQ.le_trans (RatQ.add_le_add h_bd1 h_bd2) h_total_le5) (RatQ.not_le_of_lt h5_lt_4r)
      refine ⟨S.map ownerOf, ⟨nodup_map_of_injOn (fun p hp q hq heq => ?_) hS.1, ?_⟩, List.length_map _⟩
      · apply Classical.byContradiction
        intro hne
        exact (h_pair_ok p hp q hq hne).1 heq
      · intro u hu v hv
        rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
        by_cases hpq : p = q
        · subst hpq; exact G.irrefl _
        · exact (h_pair_ok p hp q hq hpq).2

/-- Helper adjacency predicate for `SubdivPendantGraph`. -/
def subdivPendAdj {n : Nat} (G : SimpleGraph n) (L : Nat)
    (x y : Fin (n + n * L + (edgeList G).length)) : Bool :=
  let np := n + n * L
  if _ : x.val < n then
    if _ : y.val < n then false
    else if _ : y.val < np then
      decide (0 < L ∧ (y.val - n) % L = 0 ∧ x.val = (y.val - n) / L)
    else
      let e := (edgeList G)[y.val - np]'(by omega)
      decide (x.val = e.1.val ∨ x.val = e.2.val)
  else if _ : x.val < np then
    if _ : y.val < n then
      decide (0 < L ∧ (x.val - n) % L = 0 ∧ y.val = (x.val - n) / L)
    else if _ : y.val < np then
      decide (0 < L ∧ (x.val - n) / L = (y.val - n) / L ∧
        ((x.val - n) % L + 1 = (y.val - n) % L ∨ (y.val - n) % L + 1 = (x.val - n) % L))
    else false
  else
    if _ : y.val < n then
      let e := (edgeList G)[x.val - np]'(by omega)
      decide (y.val = e.1.val ∨ y.val = e.2.val)
    else false

/-- `SubdivPendantGraph G L` (`1 ≤ L`): subdivides each edge of `G` once (adding `m` midpoints)
    and attaches a pendant path of length `L` to every vertex of `G`. -/
def SubdivPendantGraph {n : Nat} (G : SimpleGraph n) (L : Nat) (_ : 1 ≤ L) :
    SimpleGraph (n + n * L + (edgeList G).length) where
  adj := subdivPendAdj G L
  symm u v := by
    unfold subdivPendAdj
    by_cases hu1 : u.val < n <;> by_cases hv1 : v.val < n
    · simp only [hu1, hv1, ↓reduceDIte]
    · by_cases hv2 : v.val < n + n * L
      · simp only [hu1, hv1, hv2, ↓reduceDIte]
      · simp only [hu1, hv1, hv2, ↓reduceDIte]
    · by_cases hu2 : u.val < n + n * L
      · simp only [hu1, hu2, hv1, ↓reduceDIte]
      · simp only [hu1, hu2, hv1, ↓reduceDIte]
    · by_cases hu2 : u.val < n + n * L <;> by_cases hv2 : v.val < n + n * L
      · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte, decide_eq_decide]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2.symm, h3.symm⟩
      · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
      · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
      · simp only [hu1, hu2, hv1, hv2, ↓reduceDIte]
  irrefl v := by
    unfold subdivPendAdj
    by_cases hv1 : v.val < n
    · simp only [hv1, ↓reduceDIte]
    · by_cases hv2 : v.val < n + n * L
      · simp only [hv1, hv2, ↓reduceDIte, decide_eq_false_iff_not]
        omega
      · simp only [hv1, hv2, ↓reduceDIte]

def spNode {n : Nat} (G : SimpleGraph n) (L : Nat) (v : Fin n) (d : Nat) (hd : d ≤ L) :
    Fin (n + n * L + (edgeList G).length) :=
  if _ : d = 0 then
    ⟨v.val, by omega⟩
  else
    ⟨n + v.val * L + (d - 1), by
      have h1 : v.val + 1 ≤ n := v.isLt
      have h2 : (v.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L h1
      have h3 : (v.val + 1) * L = v.val * L + L := Nat.succ_mul v.val L
      omega⟩

def spBase {n : Nat} (G : SimpleGraph n) (L : Nat) (v : Fin n) :
    Fin (n + n * L + (edgeList G).length) :=
  ⟨v.val, by omega⟩

def spTip {n : Nat} (G : SimpleGraph n) (L : Nat) (v : Fin n) :
    Fin (n + n * L + (edgeList G).length) :=
  spNode G L v L (Nat.le_refl L)

def spMid {n : Nat} (G : SimpleGraph n) (L : Nat) (ei : Fin (edgeList G).length) :
    Fin (n + n * L + (edgeList G).length) :=
  ⟨n + n * L + ei.val, by omega⟩

theorem spNode_zero {n : Nat} (G : SimpleGraph n) (L : Nat) (v : Fin n) :
    spNode G L v 0 (Nat.zero_le L) = spBase G L v := by
  simp [spNode, spBase]

theorem spNode_inj {n : Nat} (G : SimpleGraph n) (L : Nat)
    {u v : Fin n} {du dv : Nat} (hdu : du ≤ L) (hdv : dv ≤ L)
    (h : spNode G L u du hdu = spNode G L v dv hdv) : u = v ∧ du = dv := by
  by_cases h0u : du = 0 <;> by_cases h0v : dv = 0
  · subst h0u; subst h0v
    simp only [spNode, ↓reduceDIte] at h
    exact ⟨Fin.ext (congrArg (fun z : Fin (n + n * L + (edgeList G).length) => z.val) h), rfl⟩
  · exfalso
    subst h0u
    have hc := congrArg Fin.val h
    simp only [spNode, h0v, ↓reduceDIte] at hc
    omega
  · exfalso
    subst h0v
    have hc := congrArg Fin.val h
    simp only [spNode, h0u, ↓reduceDIte] at hc
    omega
  · have hc := congrArg Fin.val h
    simp only [spNode, h0u, h0v, ↓reduceDIte] at hc
    have hL : 0 < L := by omega
    have hu_eq : u.val = v.val := by
      have hd1 := div_add_lt_eq u.val L (du - 1) (by omega)
      have hd2 := div_add_lt_eq v.val L (dv - 1) (by omega)
      rw [show u.val * L + (du - 1) = v.val * L + (dv - 1) by omega] at hd1
      exact hd1.symm.trans hd2
    have hdu_eq : du - 1 = dv - 1 := by
      have := congrArg (fun z => z % L) (show u.val * L + (du - 1) = v.val * L + (dv - 1) by omega)
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at this
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    exact ⟨Fin.ext hu_eq, by omega⟩

theorem spNode_adj_step {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    (v : Fin n) {d : Nat} (hd : d + 1 ≤ L) :
    (SubdivPendantGraph G L hL).adj (spNode G L v d (by omega)) (spNode G L v (d + 1) hd) = true := by
  change subdivPendAdj G L _ _ = true
  by_cases hd0 : d = 0
  · subst hd0
    simp only [spNode, ↓reduceDIte, Nat.succ_ne_zero]
    have hv1 : v.val < n := v.isLt
    have h1 : ¬ (n + v.val * L + (1 - 1) < n) := by omega
    have h2 : n + v.val * L + (1 - 1) < n + n * L := by
      have hv_lt : v.val + 1 ≤ n := v.isLt
      have hmul : (v.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L hv_lt
      have hexp : (v.val + 1) * L = v.val * L + L := Nat.succ_mul v.val L
      omega
    simp only [subdivPendAdj, hv1, h1, h2, ↓reduceDIte, decide_eq_true_eq]
    have hd_eq : (n + v.val * L + 0 - n) / L = v.val := by
      rw [show n + v.val * L + 0 - n = v.val * L + 0 by omega]
      exact div_add_lt_eq v.val L 0 hL
    have hm_eq : (n + v.val * L + 0 - n) % L = 0 := by
      rw [show n + v.val * L + 0 - n = v.val * L by omega]
      exact Nat.mul_mod_left v.val L
    exact ⟨hL, by simp, by simpa using hd_eq.symm⟩
  · simp only [spNode, hd0, Nat.succ_ne_zero, ↓reduceDIte]
    have ha1 : ¬ (n + v.val * L + (d - 1) < n) := by omega
    have ha2 : n + v.val * L + (d - 1) < n + n * L := by
      have hv_lt : v.val + 1 ≤ n := v.isLt
      have hmul : (v.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L hv_lt
      have hexp : (v.val + 1) * L = v.val * L + L := Nat.succ_mul v.val L
      omega
    have hb1 : ¬ (n + v.val * L + d < n) := by omega
    have hb2 : n + v.val * L + d < n + n * L := by
      have hv_lt : v.val + 1 ≤ n := v.isLt
      have hmul : (v.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L hv_lt
      have hexp : (v.val + 1) * L = v.val * L + L := Nat.succ_mul v.val L
      omega
    simp only [subdivPendAdj, ha1, ha2, hb1, hb2, ↓reduceDIte, Nat.add_sub_cancel, decide_eq_true_eq]
    have hda : (n + v.val * L + (d - 1) - n) / L = v.val := by
      rw [show n + v.val * L + (d - 1) - n = v.val * L + (d - 1) by omega]
      exact div_add_lt_eq v.val L (d - 1) (by omega)
    have hdb : (n + v.val * L + d - n) / L = v.val := by
      rw [show n + v.val * L + d - n = v.val * L + d by omega]
      exact div_add_lt_eq v.val L d (by omega)
    have hma : (n + v.val * L + (d - 1) - n) % L = d - 1 := by
      rw [show n + v.val * L + (d - 1) - n = v.val * L + (d - 1) by omega,
          Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hmb : (n + v.val * L + d - n) % L = d := by
      rw [show n + v.val * L + d - n = v.val * L + d by omega,
          Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hda, hdb, hma, hmb]
    exact ⟨hL, rfl, Or.inl (by omega)⟩

theorem spNode_dist_le_base {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    (v : Fin n) : ∀ (d : Nat) (hd : d ≤ L),
    HasDistLe (SubdivPendantGraph G L hL) (spNode G L v d hd) (spBase G L v) d
  | 0, _ => by rw [spNode_zero]; exact HasDistLe.refl _ 0
  | d + 1, hd => by
      have h1 : (SubdivPendantGraph G L hL).adj
          (spNode G L v (d + 1) hd) (spNode G L v d (by omega)) = true := by
        rw [(SubdivPendantGraph G L hL).symm]
        exact spNode_adj_step G L hL v hd
      exact HasDistLe.step h1 (spNode_dist_le_base G L hL v d (by omega))

theorem spBase_adj_spMid {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    (u : Fin n) (ei : Fin (edgeList G).length) :
    (SubdivPendantGraph G L hL).adj (spBase G L u) (spMid G L ei) = true ↔
      u = ((edgeList G)[ei.val]'ei.isLt).1 ∨ u = ((edgeList G)[ei.val]'ei.isLt).2 := by
  change subdivPendAdj G L (spBase G L u) (spMid G L ei) = true ↔ _
  have hu : (spBase G L u).val < n := u.isLt
  have hm1 : ¬ ((spMid G L ei).val < n) := by simp [spMid]; omega
  have hm2 : ¬ ((spMid G L ei).val < n + n * L) := by simp [spMid]
  simp only [subdivPendAdj, hu, hm1, hm2, ↓reduceDIte, decide_eq_true_eq]
  have hsub : (spMid G L ei).val - (n + n * L) = ei.val := by simp [spMid]
  simp only [hsub, spBase]
  exact ⟨fun h => h.elim (fun h1 => Or.inl (Fin.ext h1)) (fun h2 => Or.inr (Fin.ext h2)),
         fun h => h.elim (fun h1 => Or.inl (congrArg Fin.val h1)) (fun h2 => Or.inr (congrArg Fin.val h2))⟩

theorem sp_adj_char {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    {x y : Fin (n + n * L + (edgeList G).length)}
    (hxy : (SubdivPendantGraph G L hL).adj x y = true) :
    (∃ (v : Fin n) (d : Nat) (hd : d + 1 ≤ L),
      (x = spNode G L v d (by omega) ∧ y = spNode G L v (d + 1) hd) ∨
      (y = spNode G L v d (by omega) ∧ x = spNode G L v (d + 1) hd)) ∨
    (∃ (u : Fin n) (ei : Fin (edgeList G).length),
      (x = spBase G L u ∧ y = spMid G L ei ∨ y = spBase G L u ∧ x = spMid G L ei) ∧
      (u = ((edgeList G)[ei.val]'ei.isLt).1 ∨ u = ((edgeList G)[ei.val]'ei.isLt).2)) := by
  change subdivPendAdj G L x y = true at hxy
  unfold subdivPendAdj at hxy
  by_cases hx1 : x.val < n <;> by_cases hy1 : y.val < n
  · simp [hx1, hy1] at hxy
  · by_cases hy2 : y.val < n + n * L
    · simp only [hx1, hy1, hy2, ↓reduceDIte, decide_eq_true_eq] at hxy
      rcases hxy with ⟨_, hm0, hdiv⟩
      let v : Fin n := ⟨x.val, hx1⟩
      have hdm := Nat.div_add_mod (y.val - n) L
      rw [Nat.mul_comm L _] at hdm
      left
      refine ⟨v, 0, hL, Or.inl ⟨?_, ?_⟩⟩
      · apply Fin.ext; simp [spNode, v]
      · apply Fin.ext
        simp only [spNode, Nat.succ_ne_zero, ↓reduceDIte]
        change y.val = n + x.val * L + (1 - 1)
        rw [hdiv]; omega
    · simp only [hx1, hy1, hy2, ↓reduceDIte, decide_eq_true_eq] at hxy
      let u : Fin n := ⟨x.val, hx1⟩
      let ei : Fin (edgeList G).length := ⟨y.val - (n + n * L), by omega⟩
      right
      refine ⟨u, ei, Or.inl ⟨Fin.ext rfl, Fin.ext (by simp [spMid, ei]; omega)⟩, ?_⟩
      exact hxy.elim (fun h1 => Or.inl (Fin.ext h1)) (fun h2 => Or.inr (Fin.ext h2))
  · by_cases hx2 : x.val < n + n * L
    · simp only [hx1, hx2, hy1, ↓reduceDIte, decide_eq_true_eq] at hxy
      rcases hxy with ⟨_, hm0, hdiv⟩
      let v : Fin n := ⟨y.val, hy1⟩
      have hdm := Nat.div_add_mod (x.val - n) L
      rw [Nat.mul_comm L _] at hdm
      left
      refine ⟨v, 0, hL, Or.inr ⟨?_, ?_⟩⟩
      · apply Fin.ext; simp [spNode, v]
      · apply Fin.ext
        simp only [spNode, Nat.succ_ne_zero, ↓reduceDIte]
        change x.val = n + y.val * L + (1 - 1)
        rw [hdiv]; omega
    · simp only [hx1, hx2, hy1, ↓reduceDIte, decide_eq_true_eq] at hxy
      let u : Fin n := ⟨y.val, hy1⟩
      let ei : Fin (edgeList G).length := ⟨x.val - (n + n * L), by omega⟩
      right
      refine ⟨u, ei, Or.inr ⟨Fin.ext rfl, Fin.ext (by simp [spMid, ei]; omega)⟩, ?_⟩
      exact hxy.elim (fun h1 => Or.inl (Fin.ext h1)) (fun h2 => Or.inr (Fin.ext h2))
  · by_cases hx2 : x.val < n + n * L <;> by_cases hy2 : y.val < n + n * L
    · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte, decide_eq_true_eq] at hxy
      rcases hxy with ⟨_, hdiv, hmod⟩
      have hv_lt : (x.val - n) / L < n := Nat.div_lt_of_lt_mul (by
        have hc : n * L = L * n := Nat.mul_comm n L
        omega)
      let v : Fin n := ⟨(x.val - n) / L, hv_lt⟩
      have hjx_lt : (x.val - n) % L < L := Nat.mod_lt (x.val - n) hL
      have hjy_lt : (y.val - n) % L < L := Nat.mod_lt (y.val - n) hL
      have hdmx := Nat.div_add_mod (x.val - n) L
      have hdmy := Nat.div_add_mod (y.val - n) L
      rw [Nat.mul_comm L _] at hdmx hdmy
      left
      rcases hmod with hxy1 | hyx1
      · refine ⟨v, (x.val - n) % L + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
        · apply Fin.ext
          have hne0 : ¬ ((x.val - n) % L + 1 = 0) := by omega
          simp only [spNode, hne0, ↓reduceDIte]
          change x.val = n + ((x.val - n) / L) * L + ((x.val - n) % L + 1 - 1)
          omega
        · apply Fin.ext
          simp only [spNode, Nat.succ_ne_zero, ↓reduceDIte]
          change y.val = n + ((x.val - n) / L) * L + ((x.val - n) % L + 1 + 1 - 1)
          rw [hdiv]
          omega
      · refine ⟨v, (y.val - n) % L + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
        · apply Fin.ext
          have hne0 : ¬ ((y.val - n) % L + 1 = 0) := by omega
          simp only [spNode, hne0, ↓reduceDIte]
          change y.val = n + ((x.val - n) / L) * L + ((y.val - n) % L + 1 - 1)
          rw [hdiv]
          omega
        · apply Fin.ext
          simp only [spNode, Nat.succ_ne_zero, ↓reduceDIte]
          change x.val = n + ((x.val - n) / L) * L + ((y.val - n) % L + 1 + 1 - 1)
          omega
    · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
      exact absurd hxy Bool.false_ne_true
    · simp [hx1, hx2, hy1] at hxy
    · simp [hx1, hx2, hy1] at hxy

def spOwner {n : Nat} (G : SimpleGraph n) (L : Nat) (_ : 1 ≤ L)
    (x : Fin (n + n * L + (edgeList G).length)) (hx : x.val < n + n * L) : Fin n :=
  if hx1 : x.val < n then ⟨x.val, hx1⟩
  else ⟨(x.val - n) / L, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (by omega) (Nat.le_of_eq (Nat.mul_comm n L)))⟩

def spDepth {n : Nat} (G : SimpleGraph n) (L : Nat)
    (x : Fin (n + n * L + (edgeList G).length)) : Nat :=
  if _ : x.val < n then 0
  else if _ : x.val < n + n * L then (x.val - n) % L + 1
  else 0

theorem spNode_lt_np {n : Nat} (G : SimpleGraph n) (L : Nat) (v : Fin n) (d : Nat) (hd : d ≤ L) :
    (spNode G L v d hd).val < n + n * L := by
  by_cases hd0 : d = 0
  · simp [spNode, hd0]; omega
  · simp only [spNode, hd0, ↓reduceDIte]
    have hv : v.val + 1 ≤ n := v.isLt
    have hmul : (v.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L hv
    have hexp : (v.val + 1) * L = v.val * L + L := Nat.succ_mul v.val L
    omega

theorem spOwner_spNode {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    (v : Fin n) (d : Nat) (hd : d ≤ L) :
    spOwner G L hL (spNode G L v d hd) (spNode_lt_np G L v d hd) = v := by
  by_cases hd0 : d = 0
  · subst hd0; apply Fin.ext; simp [spOwner, spNode, v.isLt]
  · have hge : ¬ (n + v.val * L + (d - 1) < n) := by omega
    apply Fin.ext
    simp only [spOwner, spNode, hd0, ↓reduceDIte, hge]
    rw [show n + v.val * L + (d - 1) - n = v.val * L + (d - 1) by omega]
    exact div_add_lt_eq v.val L (d - 1) (by omega)

theorem spDepth_spNode {n : Nat} (G : SimpleGraph n) (L : Nat) (_ : 1 ≤ L)
    (v : Fin n) (d : Nat) (hd : d ≤ L) :
    spDepth G L (spNode G L v d hd) = d := by
  by_cases hd0 : d = 0
  · subst hd0; simp [spDepth, spNode, v.isLt]
  · have hge : ¬ (n + v.val * L + (d - 1) < n) := by omega
    have hlt : n + v.val * L + (d - 1) < n + n * L := by
      have hv : v.val + 1 ≤ n := v.isLt
      have hmul : (v.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L hv
      have hexp : (v.val + 1) * L = v.val * L + L := Nat.succ_mul v.val L
      omega
    simp only [spDepth, spNode, hd0, ↓reduceDIte, hge, hlt]
    rw [show n + v.val * L + (d - 1) - n = v.val * L + (d - 1) by omega,
        Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    omega

def SpNodeRel {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    (x : Fin (n + n * L + (edgeList G).length)) (u : Fin n) (dx : Nat) : Prop :=
  if hx : x.val < n + n * L then
    u = spOwner G L hL x hx ∧ dx = spDepth G L x
  else
    let e := (edgeList G)[x.val - (n + n * L)]'(by omega)
    (u = e.1 ∨ u = e.2) ∧ dx = 1

theorem spNodeRel_step {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    {x w : Fin (n + n * L + (edgeList G).length)} {a : Fin n} {da : Nat}
    (hxw : (SubdivPendantGraph G L hL).adj x w = true) (hw : SpNodeRel G L hL w a da) :
    ∃ a' da' k_step, SpNodeRel G L hL x a' da' ∧ HasDistLe G a' a k_step ∧
      da' + 2 * k_step ≤ da + 1 := by
  rcases sp_adj_char G L hL hxw with ⟨v, d, hd, hdir⟩ | ⟨u, ei, hdir, hinc⟩
  · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hwp := spNode_lt_np G L v (d + 1) hd
      have hxp := spNode_lt_np G L v d (by omega)
      simp only [SpNodeRel, hwp, ↓reduceDIte, spOwner_spNode] at hw
      rw [spDepth_spNode G L hL v (d + 1) hd] at hw
      rcases hw with ⟨ha_eq, hda_eq⟩
      refine ⟨v, d, 0, ?_, ?_, by omega⟩
      · simp [SpNodeRel, hxp, spOwner_spNode, spDepth_spNode G L hL v d (by omega)]
      · rw [ha_eq]; exact HasDistLe.refl _ 0
    · have hwp := spNode_lt_np G L v d (by omega)
      have hxp := spNode_lt_np G L v (d + 1) hd
      simp only [SpNodeRel, hwp, ↓reduceDIte, spOwner_spNode] at hw
      rw [spDepth_spNode G L hL v d (by omega)] at hw
      rcases hw with ⟨ha_eq, hda_eq⟩
      refine ⟨v, d + 1, 0, ?_, ?_, by omega⟩
      · simp [SpNodeRel, hxp, spOwner_spNode, spDepth_spNode G L hL v (d + 1) hd]
      · rw [ha_eq]; exact HasDistLe.refl _ 0
  · have hei_mem := list_get_mem (edgeList G) ei.val ei.isLt
    have hadj_e := ((mem_edgeList_iff G _).mp hei_mem).2
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hw_ge : ¬ ((spMid G L ei).val < n + n * L) := by simp [spMid]
      simp only [SpNodeRel, hw_ge, ↓reduceDIte] at hw
      have hidx : (spMid G L ei).val - (n + n * L) = ei.val := by simp [spMid]
      simp only [hidx] at hw
      rcases hw with ⟨ha_inc, hda_eq⟩
      have hx_lt : (spBase G L u).val < n + n * L := by simp [spBase]; omega
      have hrel_x : SpNodeRel G L hL (spBase G L u) u 0 := by
        simp [SpNodeRel, spOwner, spDepth, spBase, u.isLt]; omega
      by_cases hua : u = a
      · subst hua
        exact ⟨u, 0, 0, hrel_x, HasDistLe.refl u 0, by omega⟩
      · have hadj_ua : G.adj u a = true := by
          rcases hinc with rfl | rfl <;> rcases ha_inc with rfl | rfl
          · exact absurd rfl hua
          · exact hadj_e
          · rw [G.symm]; exact hadj_e
          · exact absurd rfl hua
        exact ⟨u, 0, 1, hrel_x, HasDistLe.step hadj_ua (HasDistLe.refl a 0), by omega⟩
    · have hw_lt : (spBase G L u).val < n + n * L := by simp [spBase]; omega
      simp only [SpNodeRel, hw_lt, ↓reduceDIte] at hw
      have hown : spOwner G L hL (spBase G L u) hw_lt = u := by
        apply Fin.ext; simp [spOwner, spBase, u.isLt]
      have hdep : spDepth G L (spBase G L u) = 0 := by
        simp [spDepth, spBase, u.isLt]
      rw [hown, hdep] at hw
      rcases hw with ⟨ha_eq, hda_eq⟩
      have hx_ge : ¬ ((spMid G L ei).val < n + n * L) := by simp [spMid]
      have hidx : (spMid G L ei).val - (n + n * L) = ei.val := by simp [spMid]
      refine ⟨u, 1, 0, ?_, ?_, by omega⟩
      · simp only [SpNodeRel, hx_ge, ↓reduceDIte, hidx]
        exact ⟨hinc, trivial⟩
      · rw [ha_eq]; exact HasDistLe.refl _ 0

theorem sp_walk_inv {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    {x y : Fin (n + n * L + (edgeList G).length)} {d : Nat}
    (h : HasDistLe (SubdivPendantGraph G L hL) x y d) :
    x = y ∨
    (∃ (hx : x.val < n + n * L) (hy : y.val < n + n * L),
      spOwner G L hL x hx = spOwner G L hL y hy ∧
      ((spDepth G L x ≤ spDepth G L y ∧ spDepth G L y - spDepth G L x ≤ d) ∨
       (spDepth G L y ≤ spDepth G L x ∧ spDepth G L x - spDepth G L y ≤ d))) ∨
    (∃ (a b : Fin n) (kG da db : Nat),
      SpNodeRel G L hL x a da ∧ SpNodeRel G L hL y b db ∧
      HasDistLe G a b kG ∧ da + 2 * kG + db ≤ d) := by
  induction h with
  | refl _ _ => exact Or.inl rfl
  | @step x w y d0 hxw _ ih =>
      rcases ih with rfl | ⟨hw, hy, hown, hdep⟩ | ⟨a, b, kG, da, db, hwrel, hyrel, hab, hsum⟩
      · rcases sp_adj_char G L hL hxw with ⟨v, d, hd, hdir⟩ | ⟨u, ei, hdir, hinc⟩
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hxp := spNode_lt_np G L v d (by omega)
            have hwp := spNode_lt_np G L v (d + 1) hd
            refine Or.inr (Or.inl ⟨hxp, hwp, ?_, ?_⟩)
            · rw [spOwner_spNode, spOwner_spNode]
            · rw [spDepth_spNode G L hL, spDepth_spNode G L hL]; left; omega
          · have hxp := spNode_lt_np G L v (d + 1) hd
            have hwp := spNode_lt_np G L v d (by omega)
            refine Or.inr (Or.inl ⟨hxp, hwp, ?_, ?_⟩)
            · rw [spOwner_spNode, spOwner_spNode]
            · rw [spDepth_spNode G L hL, spDepth_spNode G L hL]; right; omega
        · have hw_lt : (spBase G L u).val < n + n * L := by simp [spBase]; omega
          have hm_ge : ¬ ((spMid G L ei).val < n + n * L) := by simp [spMid]
          have hidx : (spMid G L ei).val - (n + n * L) = ei.val := by simp [spMid]
          have hown_b : spOwner G L hL (spBase G L u) hw_lt = u := by
            apply Fin.ext; simp [spOwner, spBase, u.isLt]
          have hdep_b : spDepth G L (spBase G L u) = 0 := by simp [spDepth, spBase, u.isLt]
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine Or.inr (Or.inr ⟨u, u, 0, 0, 1, ?_, ?_, HasDistLe.refl u 0, by omega⟩)
            · simp [SpNodeRel, hw_lt, hown_b, hdep_b]
            · simp [SpNodeRel, hm_ge, hidx, hinc]
          · refine Or.inr (Or.inr ⟨u, u, 0, 1, 0, ?_, ?_, HasDistLe.refl u 0, by omega⟩)
            · simp [SpNodeRel, hm_ge, hidx, hinc]
            · simp [SpNodeRel, hw_lt, hown_b, hdep_b]
      · rcases sp_adj_char G L hL hxw with ⟨v, d, hd, hdir⟩ | ⟨u, ei, hdir, hinc⟩
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hxp := spNode_lt_np G L v d (by omega)
            refine Or.inr (Or.inl ⟨hxp, hy, ?_, ?_⟩)
            · rw [spOwner_spNode]; rw [spOwner_spNode] at hown; exact hown
            · rw [spDepth_spNode G L hL]; rw [spDepth_spNode G L hL] at hdep
              rcases hdep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          · have hxp := spNode_lt_np G L v (d + 1) hd
            refine Or.inr (Or.inl ⟨hxp, hy, ?_, ?_⟩)
            · rw [spOwner_spNode]; rw [spOwner_spNode] at hown; exact hown
            · rw [spDepth_spNode G L hL]; rw [spDepth_spNode G L hL] at hdep
              rcases hdep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rcases hdir with ⟨rfl, hweq⟩ | ⟨rfl, rfl⟩
          · exfalso; have hge : ¬ ((spMid G L ei).val < n + n * L) := by simp [spMid]
            rw [hweq] at hw; exact hge hw
          · have hown_b : spOwner G L hL (spBase G L u) hw = u := by
              apply Fin.ext; simp [spOwner, spBase, u.isLt]
            have hdep_b : spDepth G L (spBase G L u) = 0 := by simp [spDepth, spBase, u.isLt]
            rw [hown_b] at hown
            rw [hdep_b] at hdep
            have hm_ge : ¬ ((spMid G L ei).val < n + n * L) := by simp [spMid]
            have hidx : (spMid G L ei).val - (n + n * L) = ei.val := by simp [spMid]
            refine Or.inr (Or.inr ⟨u, spOwner G L hL y hy, 0, 1, spDepth G L y, ?_, ?_, ?_, ?_⟩)
            · simp [SpNodeRel, hm_ge, hidx, hinc]
            · simp [SpNodeRel, hy]
            · rw [← hown]; exact HasDistLe.refl u 0
            · rcases hdep with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      · right; right
        rcases spNodeRel_step G L hL hxw hwrel with ⟨a', da', k_step, hxrel, hstep, hle⟩
        exact ⟨a', b, k_step + kG, da', db, hxrel, hyrel, hasDistLe_trans hstep hab, by rw [Nat.mul_add]; omega⟩

theorem sp_tip_dist_ge {n : Nat} (G : SimpleGraph n) (L : Nat) (hL : 1 ≤ L)
    {u v : Fin n} (hne : u ≠ v) (hnonadj : G.adj u v = false) :
    ∀ d, HasDistLe (SubdivPendantGraph G L hL) (spTip G L u) (spTip G L v) d → 2 * L + 4 ≤ d := by
  intro d hd
  rcases sp_walk_inv G L hL hd with heq | ⟨_, _, hown, _⟩ | ⟨a, b, kG, da, db, harel, hbrel, hab, hsum⟩
  · exfalso
    have ⟨huv, _⟩ := spNode_inj G L (Nat.le_refl L) (Nat.le_refl L) heq
    exact hne huv
  · exfalso
    have heq : u = v := by
      have hu' := spOwner_spNode G L hL u L (Nat.le_refl L)
      have hv' := spOwner_spNode G L hL v L (Nat.le_refl L)
      exact hu'.symm.trans (hown.trans hv')
    exact hne heq
  · have hup := spNode_lt_np G L u L (Nat.le_refl L)
    have hvp := spNode_lt_np G L v L (Nat.le_refl L)
    simp only [SpNodeRel, hup, hvp, ↓reduceDIte, spTip, spOwner_spNode] at harel hbrel
    have hdu := spDepth_spNode G L hL u L (Nat.le_refl L)
    have hdv := spDepth_spNode G L hL v L (Nat.le_refl L)
    rw [hdu] at harel
    rw [hdv] at hbrel
    rcases harel with ⟨rfl, rfl⟩
    rcases hbrel with ⟨rfl, rfl⟩
    have hk2 : 2 ≤ kG := by
      cases kG with
      | zero => exact absurd ((hasDistLe_zero_iff).mp hab) hne
      | succ k' =>
        cases k' with
        | zero =>
          rcases (hasDistLe_one_iff).mp hab with heq | hadj
          · exact absurd heq hne
          · rw [hadj] at hnonadj
            exact absurd hnonadj (by decide)
        | succ _ => omega
    omega

theorem RatQ.ofInt_lt_double_of_succ_lt {L : Nat} {r : RatQ}
    (hr : RatQ.ofInt (↑L + 1) < r) :
    RatQ.ofInt (2 * ↑L + 2) < r.add r := by
  rw [RatQ.lt_iff] at hr
  rw [RatQ.lt_iff]
  dsimp [RatQ.ofInt, RatQ.add] at hr ⊢
  push_cast at hr ⊢
  have h1 : ((L : Int) + 1) * (r.den : Int) < r.num := by omega
  have hden : (0 : Int) < (r.den : Int) := RatQ.den_int_pos r
  have h2 : (2 * (L : Int) + 2) * (r.den : Int) < r.num * 2 := by
    have hmul := Int.mul_lt_mul_of_pos_right h1 (by omega : (0 : Int) < 2)
    have h_assoc : (L : Int) * (r.den : Int) * 2 = 2 * (L : Int) * (r.den : Int) := by ac_rfl
    have hl : ((L : Int) + 1) * (r.den : Int) * 2 = (2 * (L : Int) + 2) * (r.den : Int) := by
      simp only [Int.add_mul, Int.one_mul, h_assoc]; omega
    rw [hl] at hmul; exact hmul
  have hmul2 := Int.mul_lt_mul_of_pos_right h2 hden
  have hl2 : (2 * (L : Int) + 2) * ((r.den : Int) * (r.den : Int)) =
      ((2 * (L : Int) + 2) * (r.den : Int)) * (r.den : Int) := by ac_rfl
  have hr2 : (r.num * (r.den : Int) + r.num * (r.den : Int)) * 1 = (r.num * 2) * (r.den : Int) := by
    have ha : r.num * (r.den : Int) + r.num * (r.den : Int) = r.num * (r.den : Int) * 2 := by omega
    rw [Int.mul_one, ha]; ac_rfl
  rw [hl2, hr2]
  exact hmul2

theorem RatQ.double_le_of_le_succ2 {L : Nat} {r : RatQ}
    (hr : r ≤ RatQ.ofInt (↑L + 2)) :
    r.add r ≤ RatQ.ofInt (2 * ↑L + 4) := by
  have hsum := RatQ.add_le_add hr hr
  have h4 : (RatQ.ofInt (↑L + 2)).add (RatQ.ofInt (↑L + 2)) ≤ RatQ.ofInt (2 * ↑L + 4) := by
    rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega
  exact RatQ.le_trans hsum h4

private theorem RatQ.ofInt_nat_two_mul_add_le (a b : Nat) :
    RatQ.ofInt ↑(2 * a + b) ≤ RatQ.ofInt (2 * (a : Int) + ↑b) := by
  rw [RatQ.le_iff]; dsimp [RatQ.ofInt]; omega

private theorem RatQ.ofInt_two_mul_add_le_nat (a b : Nat) :
    RatQ.ofInt (2 * (a : Int) + ↑b) ≤ RatQ.ofInt ↑(2 * a + b) := by
  rw [RatQ.le_iff]; dsimp [RatQ.ofInt]; omega

/-- Exact reduction from discrete Independent Set to continuous `r`-Independent Set
    for ALL `L + 1 < r ≤ L + 2` (`1 ≤ L`), covering every `r > 2`. -/
theorem subdiv_pendant_alpha_r_exact {n L : Nat} (G : SimpleGraph n) (hL : 1 ≤ L)
    {r : RatQ} (hrlo : RatQ.ofInt (↑L + 1) < r) (hrhi : r ≤ RatQ.ofInt (↑L + 2)) :
    (∀ I : List (Fin n), IsIndepSet G I →
      ∃ S : List (BallPos (SubdivPendantGraph G L hL)),
        IsRIndepSet (SubdivPendantGraph G L hL) r S ∧ S.length = I.length) ∧
    (∀ S : List (BallPos (SubdivPendantGraph G L hL)),
      IsRIndepSet (SubdivPendantGraph G L hL) r S →
      ∃ I : List (Fin n), IsIndepSet G I ∧ I.length = S.length) := by
  let H := SubdivPendantGraph G L hL
  have hr2_le : r.add r ≤ RatQ.ofInt ↑(2 * L + 4) :=
    RatQ.le_trans (RatQ.double_le_of_le_succ2 hrhi) (RatQ.ofInt_two_mul_add_le_nat L 4)
  have hr2_gt : RatQ.ofInt ↑(2 * L + 2) < r.add r :=
    RatQ.lt_of_le_of_lt (RatQ.ofInt_nat_two_mul_add_le L 2) (RatQ.ofInt_lt_double_of_succ_lt hrlo)
  constructor
  · intro I hI
    refine ⟨I.map (fun v => BallPos.vertex (spTip G L v)), ⟨?_, ?_⟩, List.length_map _⟩
    · refine nodup_map_of_inj (fun u v h => ?_) hI.1
      injection h with hv
      exact (spNode_inj G L (Nat.le_refl L) (Nat.le_refl L) hv).1
    · refine pairwise_map hI.1 ?_
      intro u hu v hv huv
      have hnonadj : G.adj u v = false := hI.2 u hu v hv
      refine ⟨trivial, ?_⟩
      intro a b k da db hab ha hb
      dsimp [EndDist] at ha hb
      rcases ha with ⟨rfl, rfl⟩
      rcases hb with ⟨rfl, rfl⟩
      have hk := sp_tip_dist_ge G L hL huv hnonadj k hab
      have hle1 : RatQ.ofInt ↑(2 * L + 4) ≤ RatQ.ofInt ↑k := RatQ.ofInt_le_of_nat_le hk
      have hle2 : RatQ.ofInt ↑k ≤ RatQ.zero.add ((RatQ.ofInt ↑k).add RatQ.zero) :=
        RatQ.le_trans (RatQ.le_add_zero _) (RatQ.le_zero_add _)
      exact RatQ.le_trans hr2_le (RatQ.le_trans hle1 hle2)
  · intro S hS
    have hnear : ∀ p : BallPos H, ∃ (owner : Fin n) (vp : Fin (n + n * L + (edgeList G).length))
        (dp : RatQ) (kp : Nat),
        EndDist p vp dp ∧ HasDistLe H vp (spBase G L owner) kp ∧
        dp.add (RatQ.ofInt ↑kp) ≤ RatQ.ofInt ↑L := by
      intro p
      cases p with
      | vertex x =>
        by_cases hx : x.val < n + n * L
        · let owner := spOwner G L hL x hx
          let d := spDepth G L x
          have hdL : d ≤ L := by
            by_cases hx1 : x.val < n
            · simp [d, spDepth, hx1]
            · simp only [d, spDepth, hx1, hx, ↓reduceDIte]
              exact Nat.mod_lt (x.val - n) hL
          have hx_eq : x = spNode G L owner d hdL := by
            apply Fin.ext
            by_cases hx1 : x.val < n
            · have hd0 : d = 0 := by simp [d, spDepth, hx1]
              simp only [spNode, hd0, ↓reduceDIte]
              simp [owner, spOwner, hx1]
            · have hd0 : ¬ (d = 0) := by simp [d, spDepth, hx1, hx]
              have hdm := Nat.div_add_mod (x.val - n) L
              rw [Nat.mul_comm L _] at hdm
              simp only [spNode, hd0, ↓reduceDIte]
              have hown_val : owner.val = (x.val - n) / L := by simp [owner, spOwner, hx1]
              have hd_val : d = (x.val - n) % L + 1 := by simp [d, spDepth, hx1, hx]
              change x.val = n + owner.val * L + (d - 1)
              rw [hown_val, hd_val]; omega
          refine ⟨owner, x, RatQ.zero, d, ⟨rfl, rfl⟩,
            hx_eq ▸ spNode_dist_le_base G L hL owner d hdL, ?_⟩
          exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.ofInt_le_of_nat_le hdL)
        · let ei : Fin (edgeList G).length := ⟨x.val - (n + n * L), by omega⟩
          have hx_eq : x = spMid G L ei := Fin.ext (by simp [spMid, ei]; omega)
          let owner := ((edgeList G)[ei.val]'ei.isLt).1
          have hadj : H.adj x (spBase G L owner) = true := by
            rw [H.symm, hx_eq]
            exact (spBase_adj_spMid G L hL owner ei).mpr (Or.inl rfl)
          refine ⟨owner, x, RatQ.zero, 1, ⟨rfl, rfl⟩,
            HasDistLe.step hadj (HasDistLe.refl _ 0), ?_⟩
          exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.ofInt_le_of_nat_le hL)
      | edge u v hadj hlt t ht0 ht1 =>
        have ht_le1 : t ≤ RatQ.one := RatQ.le_of_lt ht1
        have h1mt_le1 : RatQ.one.sub t ≤ RatQ.one := RatQ.one_sub_le_one_of_zero_lt ht0
        rcases sp_adj_char G L hL hadj with ⟨w, d, hd, hdir⟩ | ⟨w, ei, hdir, hinc⟩
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨w, spNode G L w d (by omega), t, d, Or.inl ⟨rfl, rfl⟩,
              spNode_dist_le_base G L hL w d (by omega), ?_⟩
            have h1 : t.add (RatQ.ofInt ↑d) ≤ (RatQ.ofInt 1).add (RatQ.ofInt ↑d) :=
              RatQ.add_le_add ht_le1 (RatQ.le_refl _)
            have h1' : (RatQ.ofInt 1).add (RatQ.ofInt ↑d) ≤ RatQ.ofInt ↑(1 + d) := by
              rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega
            exact RatQ.le_trans h1 (RatQ.le_trans h1' (RatQ.ofInt_le_of_nat_le (show 1 + d ≤ L by omega)))
          · refine ⟨w, spNode G L w d (by omega), RatQ.one.sub t, d, Or.inr ⟨rfl, rfl⟩,
              spNode_dist_le_base G L hL w d (by omega), ?_⟩
            have h1 : (RatQ.one.sub t).add (RatQ.ofInt ↑d) ≤ (RatQ.ofInt 1).add (RatQ.ofInt ↑d) :=
              RatQ.add_le_add h1mt_le1 (RatQ.le_refl _)
            have h1' : (RatQ.ofInt 1).add (RatQ.ofInt ↑d) ≤ RatQ.ofInt ↑(1 + d) := by
              rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.ofInt]; push_cast; omega
            exact RatQ.le_trans h1 (RatQ.le_trans h1' (RatQ.ofInt_le_of_nat_le (show 1 + d ≤ L by omega)))
        · rcases hdir with ⟨rfl, rfl⟩ | ⟨huv1, huv2⟩
          · refine ⟨w, spBase G L w, t, 0, Or.inl ⟨rfl, rfl⟩, HasDistLe.refl _ 0, ?_⟩
            exact RatQ.le_trans (RatQ.add_zero_le _) (RatQ.le_trans ht_le1 (RatQ.ofInt_le_of_nat_le hL))
          · exfalso
            rw [huv1, huv2] at hlt
            have hu_ge : (spMid G L ei).val ≥ n + n * L := by simp [spMid]
            have hv_lt : (spBase G L w).val < n := w.isLt
            omega
    let ownerOf (p : BallPos H) : Fin n := Classical.choose (hnear p)
    have h_pair_ok : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        ownerOf p ≠ ownerOf q ∧ G.adj (ownerOf p) (ownerOf q) = false := by
      intro p hp q hq hpq
      obtain ⟨vp, dp, kp, hp_end, hp_walk, hp_sum⟩ := Classical.choose_spec (hnear p)
      obtain ⟨vq, dq, kq, hq_end, hq_walk, hq_sum⟩ := Classical.choose_spec (hnear q)
      rcases mem_of_pairwise_iff hS.2 (ptDistGe_symm _) hp hq with heq_pq | hge
      · exact absurd heq_pq hpq
      · constructor
        · intro heq
          have heq' : Classical.choose (hnear p) = Classical.choose (hnear q) := heq
          have hwalk : HasDistLe H vp vq (kp + kq) := by
            rw [← heq'] at hq_walk
            exact hasDistLe_trans hp_walk (hasDistLe_symm hq_walk)
          have hle := hge.2 vp vq (kp + kq) dp dq hwalk hp_end hq_end
          have hsum_le := RatQ.add_nat_add_nat_le dp dq kp kq L hp_sum hq_sum
          exact absurd (RatQ.le_trans hle hsum_le) (RatQ.not_le_of_lt hr2_gt)
        · apply Classical.byContradiction
          intro hadj_neg
          have hadj_true : G.adj (ownerOf p) (ownerOf q) = true := by
            cases hval : G.adj (ownerOf p) (ownerOf q)
            · contradiction
            · rfl
          have h2walk : HasDistLe H (spBase G L (ownerOf p)) (spBase G L (ownerOf q)) 2 := by
            by_cases hlt : (ownerOf p).val < (ownerOf q).val
            · have hmem : (ownerOf p, ownerOf q) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj_true⟩
              let em : Fin (edgeList G).length := ⟨listIdx (ownerOf p, ownerOf q) (edgeList G), listIdx_lt hmem⟩
              have hget := listIdx_get hmem
              have h1 : H.adj (spBase G L (ownerOf p)) (spMid G L em) = true :=
                (spBase_adj_spMid G L hL (ownerOf p) em).mpr (Or.inl (congrArg Prod.fst hget).symm)
              have h2 : H.adj (spMid G L em) (spBase G L (ownerOf q)) = true := by
                rw [H.symm]; exact (spBase_adj_spMid G L hL (ownerOf q) em).mpr (Or.inr (congrArg Prod.snd hget).symm)
              exact HasDistLe.step h1 (HasDistLe.step h2 (HasDistLe.refl _ 0))
            · have hne_uv : (ownerOf p).val ≠ (ownerOf q).val := fun heq => by
                have : ownerOf p = ownerOf q := Fin.ext heq
                rw [this, G.irrefl] at hadj_true; exact Bool.false_ne_true hadj_true
              have hlt' : (ownerOf q).val < (ownerOf p).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne_uv.symm
              have hadj' : G.adj (ownerOf q) (ownerOf p) = true := by rw [G.symm]; exact hadj_true
              have hmem : (ownerOf q, ownerOf p) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt', hadj'⟩
              let em : Fin (edgeList G).length := ⟨listIdx (ownerOf q, ownerOf p) (edgeList G), listIdx_lt hmem⟩
              have hget := listIdx_get hmem
              have h1 : H.adj (spBase G L (ownerOf p)) (spMid G L em) = true :=
                (spBase_adj_spMid G L hL (ownerOf p) em).mpr (Or.inr (congrArg Prod.snd hget).symm)
              have h2 : H.adj (spMid G L em) (spBase G L (ownerOf q)) = true := by
                rw [H.symm]; exact (spBase_adj_spMid G L hL (ownerOf q) em).mpr (Or.inl (congrArg Prod.fst hget).symm)
              exact HasDistLe.step h1 (HasDistLe.step h2 (HasDistLe.refl _ 0))
          have hwalk : HasDistLe H vp vq (kp + (2 + kq)) :=
            hasDistLe_trans hp_walk (hasDistLe_trans h2walk (hasDistLe_symm hq_walk))
          have hle := hge.2 vp vq (kp + (2 + kq)) dp dq hwalk hp_end hq_end
          have hsum_le := RatQ.add_nat_two_add_nat_le dp dq kp kq L hp_sum hq_sum
          exact absurd (RatQ.le_trans hle hsum_le) (RatQ.not_le_of_lt hr2_gt)
    refine ⟨S.map ownerOf, ⟨nodup_map_of_injOn (fun p hp q hq heq => ?_) hS.1, ?_⟩, List.length_map _⟩
    · apply Classical.byContradiction
      intro hne
      exact (h_pair_ok p hp q hq hne).1 heq
    · intro u hu v hv
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hv with ⟨q, hq, rfl⟩
      by_cases hpq : p = q
      · subst hpq; exact G.irrefl _
      · exact (h_pair_ok p hp q hq hpq).2

/-! ## Section 17: Continuous `α_r + β_r` Extremal Bounds (§3.2.1) -/

/-- **Theorem (§3.2.1 General Upper Bound for `r > 1/2`)**:
    For `1/2 < r`, `α_r(Γ(G)) ≤ n` and `β_r(Γ(G)) ≤ n`, hence `α_r + β_r ≤ 2n`. -/
theorem alpha_plus_beta_le_2n_gt_half {n : Nat} (G : SimpleGraph n) {r : RatQ}
    (hr : RatQ.half < r) :
    (∀ S : List (BallPos G), IsRIndepSet G r S → S.length ≤ n) ∧
    (∃ C : List (BallPos G), IsRCover G r C ∧ C.length = n) := by
  constructor
  · intro S hS
    exact alpha_r_le_n_of_gt_half hr hS
  · refine ⟨(List.finRange n).map BallPos.vertex, ⟨?_, ?_⟩, ?_⟩
    · intro v
      refine ⟨BallPos.vertex v, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
      refine Or.inr ⟨v, v, 0, RatQ.zero, RatQ.zero, HasDistLe.refl v 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
      have h0 : RatQ.zero.add ((RatQ.ofInt 0).add RatQ.zero) ≤ RatQ.zero := by decide
      exact RatQ.le_trans h0 (RatQ.le_of_lt (RatQ.lt_trans RatQ.zero_lt_half hr))
    · intro u v _ _ x _ _
      by_cases hx : x ≤ RatQ.half
      · refine ⟨BallPos.vertex u, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩
        refine Or.inr ⟨u, RatQ.zero, 0, ⟨rfl, rfl⟩, Or.inl ⟨HasDistLe.refl u 0, ?_⟩⟩
        have h0x : RatQ.zero.add ((RatQ.ofInt 0).add x) ≤ x :=
          RatQ.le_trans (RatQ.zero_add_le _) (RatQ.zero_add_le _)
        exact RatQ.le_trans h0x (RatQ.le_trans hx (RatQ.le_of_lt hr))
      · refine ⟨BallPos.vertex v, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
        refine Or.inr ⟨v, RatQ.zero, 0, ⟨rfl, rfl⟩, Or.inr ⟨HasDistLe.refl v 0, ?_⟩⟩
        have h0x : RatQ.zero.add ((RatQ.ofInt 0).add (RatQ.one.sub x)) ≤ RatQ.one.sub x :=
          RatQ.le_trans (RatQ.zero_add_le _) (RatQ.zero_add_le _)
        exact RatQ.le_trans h0x (RatQ.le_trans (RatQ.sub_one_lt_half_of_not_le_half hx) (RatQ.le_of_lt hr))
    · rw [List.length_map, List.length_finRange]

/-- Empty (edgeless) graph on `n` vertices. -/
def EdgelessGraph (n : Nat) : SimpleGraph n where
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl

theorem edgeless_walk_eq {n : Nat} {u v : Fin n} {k : Nat}
    (h : HasDistLe (EdgelessGraph n) u v k) : u = v := by
  induction h with
  | refl _ _ => rfl
  | step hadj _ => simp [EdgelessGraph] at hadj

/-- **Theorem (§3.2.1 Tightness of `2n` on Edgeless Graph)**:
    On `EdgelessGraph n`, for every `r > 0`, `α_r = n` and `β_r = n`, achieving `α_r + β_r = 2n`. -/
theorem edgeless_alpha_plus_beta_eq_2n (n : Nat) {r : RatQ} (_ : RatQ.zero < r) :
    (∃ S : List (BallPos (EdgelessGraph n)),
      IsRIndepSet (EdgelessGraph n) r S ∧ S.length = n) ∧
    (∀ C : List (BallPos (EdgelessGraph n)),
      IsRCover (EdgelessGraph n) r C → n ≤ C.length) := by
  constructor
  · refine ⟨(List.finRange n).map BallPos.vertex, ⟨?_, ?_⟩, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => by injection h) (List.nodup_finRange n)
    · refine pairwise_map (List.nodup_finRange n) ?_
      intro u _ v _ huv
      refine ⟨trivial, ?_⟩
      intro a b k _ _ hab ha hb
      dsimp [EndDist] at ha hb
      rcases ha with ⟨rfl, rfl⟩
      rcases hb with ⟨rfl, rfl⟩
      exact absurd (edgeless_walk_eq hab) huv
    · rw [List.length_map, List.length_finRange]
  · intro C hC
    let D := C.filterMap (fun b => match b with | .vertex w => some w | _ => none)
    have hD_len : D.length ≤ C.length := by
      dsimp [D]
      clear hC
      induction C with
      | nil => simp
      | cons b bs ih =>
        cases b with
        | vertex _ => simp only [List.filterMap_cons, List.length_cons]; omega
        | edge _ _ _ _ _ _ _ => simp only [List.filterMap_cons, List.length_cons]; omega
    have hsub : ∀ v ∈ List.finRange n, v ∈ D := by
      intro v _
      obtain ⟨b, hbC, hpt⟩ := hC.1 v
      rcases hpt with _ | ⟨a, b', _, _, _, hab, ha, hb', _⟩
      · contradiction
      · dsimp [EndDist] at ha
        rcases ha with ⟨rfl, rfl⟩
        have heq := edgeless_walk_eq hab
        cases b with
        | vertex w =>
          dsimp [EndDist] at hb'
          rcases hb' with ⟨rfl, rfl⟩
          rw [← heq] at hbC
          exact List.mem_filterMap.mpr ⟨BallPos.vertex v, hbC, rfl⟩
        | edge _ _ hadj _ _ _ _ => simp [EdgelessGraph] at hadj
    have hle := length_le_of_subset_nodup (List.nodup_finRange n) hsub
    rw [List.length_finRange] at hle
    omega

/-- Remove one occurrence of `x` from `l`. -/
def eraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseOne x ys

theorem mem_of_mem_eraseOne {α : Type} [DecidableEq α] {x a : α} :
    {l : List α} → a ∈ eraseOne x l → a ∈ l
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
      unfold eraseOne at h
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte] at h
        exact List.mem_cons_of_mem y h
      · simp only [hxy, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (mem_of_mem_eraseOne h')

theorem eraseOne_length_lt {α : Type} [DecidableEq α] {x : α} :
    {l : List α} → x ∈ l → (eraseOne x l).length < l.length
  | [], hx => absurd hx List.not_mem_nil
  | y :: ys, hx => by
      unfold eraseOne
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [hxy, ↓reduceIte, List.length_cons]
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
        exact Nat.succ_lt_succ (eraseOne_length_lt hx')

theorem pairwise_eraseOne {α : Type} [DecidableEq α] {R : α → α → Prop} {x : α} :
    {l : List α} → l.Pairwise R → (eraseOne x l).Pairwise R
  | [], hp => hp
  | y :: ys, hp => by
      unfold eraseOne
      rcases List.pairwise_cons.mp hp with ⟨h1, h2⟩
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]; exact h2
      · simp only [hxy, ↓reduceIte, List.pairwise_cons]
        exact ⟨fun a ha => h1 a (mem_of_mem_eraseOne ha), pairwise_eraseOne h2⟩

theorem pairwise_rel_eraseOne {α : Type} [DecidableEq α] {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {x a : α} :
    {l : List α} → l.Pairwise R → x ∈ l → a ∈ eraseOne x l → R x a
  | [], _, hx, _ => absurd hx List.not_mem_nil
  | y :: ys, hp, hx, ha => by
      unfold eraseOne at ha
      rcases List.pairwise_cons.mp hp with ⟨h1, h2⟩
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte] at ha
        subst hxy; exact h1 a ha
      · simp only [hxy, ↓reduceIte, List.mem_cons] at ha
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
        rcases ha with rfl | ha'
        · exact hsym a x (h1 x hx')
        · exact pairwise_rel_eraseOne hsym h2 hx' ha'

def sumIntervalLen : List (RatQ × RatQ) → RatQ
  | [] => RatQ.zero
  | p :: ps => (p.2.sub p.1).add (sumIntervalLen ps)

theorem sumIntervalLen_eraseOne_le {x : RatQ × RatQ} :
    {l : List (RatQ × RatQ)} → x ∈ l →
      sumIntervalLen l ≤ (x.2.sub x.1).add (sumIntervalLen (eraseOne x l))
  | [], hx => absurd hx List.not_mem_nil
  | y :: ys, hx => by
      unfold eraseOne
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]; exact RatQ.le_refl _
      · simp only [hxy, ↓reduceIte, sumIntervalLen]
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
        have ih := sumIntervalLen_eraseOne_le hx'
        have h1 := RatQ.add_le_add (RatQ.le_refl (y.2.sub y.1)) ih
        have h2 := RatQ.add_assoc_symm_le (y.2.sub y.1) (x.2.sub x.1) (sumIntervalLen (eraseOne x ys))
        have h3 := RatQ.add_le_add (RatQ.add_comm_le (y.2.sub y.1) (x.2.sub x.1)) (RatQ.le_refl (sumIntervalLen (eraseOne x ys)))
        have h4 := RatQ.add_assoc_le (x.2.sub x.1) (y.2.sub y.1) (sumIntervalLen (eraseOne x ys))
        exact RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.le_trans h3 h4))

theorem le_sumIntervalLen_eraseOne {x : RatQ × RatQ} :
    {l : List (RatQ × RatQ)} → x ∈ l →
      (x.2.sub x.1).add (sumIntervalLen (eraseOne x l)) ≤ sumIntervalLen l
  | [], hx => absurd hx List.not_mem_nil
  | y :: ys, hx => by
      unfold eraseOne
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]; exact RatQ.le_refl _
      · simp only [hxy, ↓reduceIte, sumIntervalLen]
        have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
        have ih := le_sumIntervalLen_eraseOne hx'
        have h1 := RatQ.add_assoc_symm_le (x.2.sub x.1) (y.2.sub y.1) (sumIntervalLen (eraseOne x ys))
        have h2 := RatQ.add_le_add (RatQ.add_comm_le (x.2.sub x.1) (y.2.sub y.1))
          (RatQ.le_refl (sumIntervalLen (eraseOne x ys)))
        have h3 := RatQ.add_assoc_le (y.2.sub y.1) (x.2.sub x.1) (sumIntervalLen (eraseOne x ys))
        have h4 := RatQ.add_le_add (RatQ.le_refl (y.2.sub y.1)) ih
        exact RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.le_trans h3 h4))

def minFst : (l : List (RatQ × RatQ)) → l ≠ [] → RatQ × RatQ
  | [], hne => absurd rfl hne
  | [x], _ => x
  | x :: y :: ys, _ =>
      let m := minFst (y :: ys) (by simp)
      if x.1 ≤ m.1 then x else m

theorem minFst_mem : (l : List (RatQ × RatQ)) → (hne : l ≠ []) → minFst l hne ∈ l
  | [], hne => absurd rfl hne
  | [x], _ => List.mem_cons_self
  | x :: y :: ys, _ => by
      dsimp [minFst]
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (minFst_mem (y :: ys) (by simp))

theorem minFst_le : (l : List (RatQ × RatQ)) → (hne : l ≠ []) →
    ∀ q ∈ l, (minFst l hne).1 ≤ q.1
  | [], hne, _, _ => absurd rfl hne
  | [x], _, q, hq => by
      simp only [minFst, List.mem_singleton] at hq ⊢
      subst hq; exact RatQ.le_refl _
  | x :: y :: ys, _, q, hq => by
      dsimp [minFst]
      have ih := minFst_le (y :: ys) (by simp)
      by_cases hxm : x.1 ≤ (minFst (y :: ys) (by simp)).1
      · simp only [hxm, ↓reduceIte]
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact RatQ.le_refl _
        · exact RatQ.le_trans hxm (ih q hq')
      · simp only [hxm, ↓reduceIte]
        rcases List.mem_cons.mp hq with hqx | hq'
        · subst hqx
          rcases RatQ.le_or_lt q.1 (minFst (y :: ys) (by simp)).1 with h1 | h2
          · exact absurd h1 hxm
          · exact RatQ.le_of_lt h2
        · exact ih q hq'

theorem RatQ.sub_add_cancel_le (a b : RatQ) : (b.sub a).add a ≤ b := by
  rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.sub, RatQ.neg]; push_cast
  simp only [Int.add_mul, Int.neg_mul]
  have t1 : -(a.num * (b.den : Int) * (a.den : Int) * (b.den : Int)) +
      a.num * ((b.den : Int) * (a.den : Int)) * (b.den : Int) = 0 := by
    have ha : a.num * ((b.den : Int) * (a.den : Int)) * (b.den : Int) =
        a.num * (b.den : Int) * (a.den : Int) * (b.den : Int) := by ac_rfl
    rw [ha]; omega
  have t2 : b.num * (a.den : Int) * (a.den : Int) * (b.den : Int) +
      -(a.num * (b.den : Int) * (a.den : Int) * (b.den : Int)) +
      a.num * ((b.den : Int) * (a.den : Int)) * (b.den : Int) =
      b.num * ((b.den : Int) * (a.den : Int) * (a.den : Int)) := by
    rw [Int.add_assoc, t1, Int.add_zero]; ac_rfl
  rw [t2]; exact Int.le_refl _

theorem RatQ.le_sub_add (a b : RatQ) : b ≤ (b.sub a).add a := by
  rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.sub, RatQ.neg]; push_cast
  simp only [Int.add_mul, Int.neg_mul]
  have t1 : -(a.num * (b.den : Int) * (a.den : Int) * (b.den : Int)) +
      a.num * ((b.den : Int) * (a.den : Int)) * (b.den : Int) = 0 := by
    have ha : a.num * ((b.den : Int) * (a.den : Int)) * (b.den : Int) =
        a.num * (b.den : Int) * (a.den : Int) * (b.den : Int) := by ac_rfl
    rw [ha]; omega
  have t2 : b.num * (a.den : Int) * (a.den : Int) * (b.den : Int) +
      -(a.num * (b.den : Int) * (a.den : Int) * (b.den : Int)) +
      a.num * ((b.den : Int) * (a.den : Int)) * (b.den : Int) =
      b.num * ((b.den : Int) * (a.den : Int) * (a.den : Int)) := by
    rw [Int.add_assoc, t1, Int.add_zero]; ac_rfl
  rw [t2]; exact Int.le_refl _

theorem RatQ.le_of_add_le_add_right {x y z : RatQ} (h : x.add z ≤ y.add z) : x ≤ y := by
  rw [RatQ.le_iff] at h ⊢
  dsimp [RatQ.add] at h ⊢
  push_cast at h ⊢
  have hz : (0 : Int) < (z.den : Int) := RatQ.den_int_pos z
  have h1 : x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) ≤
      y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by
    have ha : (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den : Int) * (z.den : Int)) =
        x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) +
        z.num * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have hb : (y.num * (z.den : Int) + z.num * (y.den : Int)) * ((x.den : Int) * (z.den : Int)) =
        y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) +
        z.num * (x.den : Int) * (y.den : Int) * (z.den : Int) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [ha, hb] at h; omega
  have hzz : (0 : Int) < (z.den : Int) * (z.den : Int) := Int.mul_pos hz hz
  exact Int.le_of_mul_le_mul_right h1 hzz

theorem RatQ.add_le_of_le_sub (x a b : RatQ) : x.add a ≤ b ↔ x ≤ b.sub a := by
  constructor
  · intro h
    apply RatQ.le_of_add_le_add_right (z := a)
    exact RatQ.le_trans h (RatQ.le_sub_add a b)
  · intro h
    exact RatQ.le_trans (RatQ.add_le_add h (RatQ.le_refl a)) (RatQ.sub_add_cancel_le a b)

theorem RatQ.le_sub_of_add_le (x a b : RatQ) (h : x.add a ≤ b) : x ≤ b.sub a :=
  (RatQ.add_le_of_le_sub x a b).mp h

theorem RatQ.sub_add_sub_le (a b c : RatQ) : (b.sub a).add (c.sub b) ≤ c.sub a := by
  apply RatQ.le_sub_of_add_le
  have h1 : ((b.sub a).add (c.sub b)).add a ≤ (c.sub b).add ((b.sub a).add a) :=
    RatQ.le_trans (RatQ.add_le_add (RatQ.add_comm_le _ _) (RatQ.le_refl a))
      (RatQ.add_assoc_le (c.sub b) (b.sub a) a)
  have h2 : (c.sub b).add ((b.sub a).add a) ≤ (c.sub b).add b :=
    RatQ.add_le_add (RatQ.le_refl _) (RatQ.sub_add_cancel_le a b)
  exact RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.sub_add_cancel_le b c))

theorem RatQ.sub_mono_right {a b c : RatQ} (h : a ≤ b) : c.sub b ≤ c.sub a := by
  apply RatQ.le_sub_of_add_le
  exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) h) (RatQ.sub_add_cancel_le b c)

theorem RatQ.sub_mono_left {a b c : RatQ} (h : b ≤ c) : b.sub a ≤ c.sub a := by
  apply RatQ.le_sub_of_add_le
  exact RatQ.le_trans (RatQ.sub_add_cancel_le a b) h

theorem RatQ.sub_le_sub_of_le_of_le {a b c d : RatQ} (h1 : a ≤ c) (h2 : d ≤ b) :
    d.sub c ≤ b.sub a :=
  RatQ.le_trans (RatQ.sub_mono_left h2) (RatQ.sub_mono_right h1)

theorem RatQ.le_sub_of_le_add_right {a b c : RatQ} (h : c ≤ a.add b) : c.sub b ≤ a := by
  apply RatQ.le_of_add_le_add_right (z := b)
  exact RatQ.le_trans (RatQ.sub_add_cancel_le b c) h

theorem RatQ.le_sub_add_sub (a b c : RatQ) : c.sub a ≤ (b.sub a).add (c.sub b) := by
  apply RatQ.le_sub_of_le_add_right
  have h1 : c ≤ (c.sub b).add b := RatQ.le_sub_add b c
  have h2 : (c.sub b).add b ≤ (c.sub b).add ((b.sub a).add a) :=
    RatQ.add_le_add (RatQ.le_refl _) (RatQ.le_sub_add a b)
  have h3 : (c.sub b).add ((b.sub a).add a) ≤ ((b.sub a).add (c.sub b)).add a :=
    RatQ.le_trans (RatQ.add_assoc_symm_le _ _ _)
      (RatQ.add_le_add (RatQ.add_comm_le _ _) (RatQ.le_refl a))
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

theorem RatQ.sub_le_zero_of_le {a b : RatQ} (h : b ≤ a) : b.sub a ≤ RatQ.zero := by
  apply RatQ.le_sub_of_le_add_right
  exact RatQ.le_trans h (RatQ.le_zero_add a)

theorem mem_eraseOne_of_ne {α : Type} [DecidableEq α] {x q : α} :
    {l : List α} → q ∈ l → q ≠ x → q ∈ eraseOne x l
  | [], hq, _ => absurd hq List.not_mem_nil
  | y :: ys, hq, hne => by
      unfold eraseOne
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact absurd hxy.symm hne
        · exact hqs
      · simp only [hxy, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.mp hq with rfl | hqs
        · exact Or.inl rfl
        · exact Or.inr (mem_eraseOne_of_ne hqs hne)

theorem sumIntervalLen_nonneg : (l : List (RatQ × RatQ)) →
    (∀ p ∈ l, p.1 ≤ p.2) → RatQ.zero ≤ sumIntervalLen l
  | [], _ => RatQ.le_refl RatQ.zero
  | p :: ps, h => by
      dsimp [sumIntervalLen]
      have h1 := RatQ.zero_le_sub_of_le (h p List.mem_cons_self)
      have h2 := sumIntervalLen_nonneg ps (fun q hq => h q (List.mem_cons_of_mem p hq))
      exact RatQ.le_trans (RatQ.le_zero_add RatQ.zero) (RatQ.add_le_add h1 h2)

/-- Total length of pairwise-disjoint open-interior intervals inside `[lo, hi]` is at most `hi - lo`. -/
theorem disjoint_intervals_sum_le : ∀ (N : Nat) (lo hi : RatQ) (_ : lo ≤ hi) (l : List (RatQ × RatQ)),
    l.length ≤ N →
    (∀ p ∈ l, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi) →
    l.Pairwise (fun p q => p.2 ≤ q.1 ∨ q.2 ≤ p.1) →
    sumIntervalLen l ≤ hi.sub lo
  | 0, lo, hi, hlo, l, hlen, _, _ => by
      have h0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst h0; exact RatQ.zero_le_sub_of_le hlo
  | k + 1, lo, hi, hlo, l, hlen, hbounds, hdisj => by
      cases l with
      | nil => exact RatQ.zero_le_sub_of_le hlo
      | cons x xs =>
        have hne : x :: xs ≠ [] := by simp
        let m := minFst (x :: xs) hne
        have hm_mem : m ∈ x :: xs := minFst_mem (x :: xs) hne
        have hm_min : ∀ q ∈ x :: xs, m.1 ≤ q.1 := minFst_le (x :: xs) hne
        have hm_b := hbounds m hm_mem
        let l' := eraseOne m (x :: xs)
        have hl'_len : l'.length ≤ k := by
          have hlt : (eraseOne m (x :: xs)).length < (x :: xs).length := eraseOne_length_lt hm_mem
          change (eraseOne m (x :: xs)).length ≤ k
          omega
        have hsym : ∀ a b : RatQ × RatQ, (a.2 ≤ b.1 ∨ b.2 ≤ a.1) → (b.2 ≤ a.1 ∨ a.2 ≤ b.1) :=
          fun _ _ h => h.symm
        have hl'_bounds : ∀ q ∈ l', m.2 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ hi := by
          intro q hq
          have hq_mem := mem_of_mem_eraseOne hq
          have hq_b := hbounds q hq_mem
          have hmin := hm_min q hq_mem
          have hrel := pairwise_rel_eraseOne hsym hdisj hm_mem hq
          refine ⟨?_, hq_b.2.1, hq_b.2.2⟩
          rcases hrel with hok | hbad
          · exact hok
          · exact absurd (RatQ.lt_of_le_of_lt hmin (RatQ.lt_of_lt_of_le hq_b.2.1 hbad)) (RatQ.lt_irrefl m.1)
        have h_ih := disjoint_intervals_sum_le k m.2 hi hm_b.2.2 l' hl'_len hl'_bounds (pairwise_eraseOne hdisj)
        have h_len := sumIntervalLen_eraseOne_le hm_mem
        have h_step := RatQ.add_le_add (RatQ.sub_mono_right (c := m.2) hm_b.1) h_ih
        exact RatQ.le_trans h_len (RatQ.le_trans h_step (RatQ.sub_add_sub_le lo m.2 hi))

theorem finite_closed_cover_endpoint : ∀ (l : List (RatQ × RatQ)) (lo hi : RatQ),
    lo < hi →
    (∀ x : RatQ, lo < x → x ≤ hi → ∃ p ∈ l, p.1 ≤ x ∧ x ≤ p.2) →
    ∃ p ∈ l, p.1 ≤ lo ∧ lo ≤ p.2
  | [], lo, hi, hlt, hc => by
      have hmid_lo : lo < lo.mid hi := RatQ.lt_mid_left hlt
      have hmid_hi : lo.mid hi ≤ hi := RatQ.le_of_lt (RatQ.mid_lt_right hlt)
      rcases hc (lo.mid hi) hmid_lo hmid_hi with ⟨_, hp, _⟩
      exact absurd hp List.not_mem_nil
  | p :: ps, lo, hi, hlt, hc => by
      by_cases hcov : p.1 ≤ lo ∧ lo ≤ p.2
      · exact ⟨p, List.mem_cons_self, hcov⟩
      · have hrest : ∃ q ∈ ps, q.1 ≤ lo ∧ lo ≤ q.2 := by
          rcases RatQ.le_or_lt p.1 lo with hp1 | hp1
          · have hp2 : p.2 < lo := by
              rcases RatQ.le_or_lt lo p.2 with hle | hgt
              · exact absurd ⟨hp1, hle⟩ hcov
              · exact hgt
            apply finite_closed_cover_endpoint ps lo hi hlt
            intro x hxlo hxhi
            rcases hc x hxlo hxhi with ⟨q, hq, hq1, hq2⟩
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact absurd (RatQ.lt_of_lt_of_le (RatQ.lt_trans hp2 hxlo) hq2) (RatQ.lt_irrefl _)
            · exact ⟨q, hqs, hq1, hq2⟩
          · let u : RatQ := if p.1 ≤ hi then p.1 else hi
            have hu_gt : lo < u := by
              dsimp [u]; split
              · exact hp1
              · exact hlt
            have hu_le_hi : u ≤ hi := by
              dsimp [u]; split
              · assumption
              · exact RatQ.le_refl hi
            have hu_le_p1 : u ≤ p.1 := by
              dsimp [u]; split
              · exact RatQ.le_refl p.1
              · next hnot =>
                rcases RatQ.le_or_lt p.1 hi with h1 | h2
                · exact absurd h1 hnot
                · exact RatQ.le_of_lt h2
            let hi' := lo.mid u
            have hlt' : lo < hi' := RatQ.lt_mid_left hu_gt
            have hhi'_lt : hi' < p.1 := RatQ.lt_of_lt_of_le (RatQ.mid_lt_right hu_gt) hu_le_p1
            have hhi'_le : hi' ≤ hi := RatQ.le_trans (RatQ.le_of_lt (RatQ.mid_lt_right hu_gt)) hu_le_hi
            apply finite_closed_cover_endpoint ps lo hi' hlt'
            intro x hxlo hxhi'
            rcases hc x hxlo (RatQ.le_trans hxhi' hhi'_le) with ⟨q, hq, hq1, hq2⟩
            rcases List.mem_cons.mp hq with rfl | hqs
            · exact absurd (RatQ.lt_of_le_of_lt (RatQ.le_trans hq1 hxhi') hhi'_lt) (RatQ.lt_irrefl _)
            · exact ⟨q, hqs, hq1, hq2⟩
        rcases hrest with ⟨q, hq, hq1, hq2⟩
        exact ⟨q, List.mem_cons_of_mem p hq, hq1, hq2⟩

/-- Total length of finite closed intervals covering `[lo, hi]` is at least `hi - lo`. -/
theorem covering_intervals_sum_ge : ∀ (N : Nat) (lo hi : RatQ) (_ : lo ≤ hi) (l : List (RatQ × RatQ)),
    l.length ≤ N →
    (∀ p ∈ l, p.1 ≤ p.2) →
    (∀ x : RatQ, lo ≤ x → x ≤ hi → ∃ p ∈ l, p.1 ≤ x ∧ x ≤ p.2) →
    hi.sub lo ≤ sumIntervalLen l
  | 0, lo, hi, hlo, l, hlen, _, hcov => by
      have h0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst h0
      rcases hcov lo (RatQ.le_refl lo) hlo with ⟨_, hm, _⟩
      exact absurd hm List.not_mem_nil
  | k + 1, lo, hi, hlo, l, hlen, hvalid, hcov => by
      by_cases hlt : lo < hi
      · rcases hcov lo (RatQ.le_refl lo) hlo with ⟨m, hm_mem, hm1, hm2⟩
        by_cases hdone : hi ≤ m.2
        · have hm_ge : hi.sub lo ≤ m.2.sub m.1 := RatQ.sub_le_sub_of_le_of_le hm1 hdone
          have h_rest := sumIntervalLen_nonneg (eraseOne m l)
            (fun q hq => hvalid q (mem_of_mem_eraseOne hq))
          have h1 : m.2.sub m.1 ≤ (m.2.sub m.1).add (sumIntervalLen (eraseOne m l)) :=
            RatQ.le_trans (RatQ.le_add_zero _) (RatQ.add_le_add (RatQ.le_refl _) h_rest)
          exact RatQ.le_trans hm_ge (RatQ.le_trans h1 (le_sumIntervalLen_eraseOne hm_mem))
        · have hm2_lt : m.2 < hi := by
            rcases RatQ.le_or_lt hi m.2 with h1 | h2
            · exact absurd h1 hdone
            · exact h2
          let l' := eraseOne m l
          have hcov'_open : ∀ x : RatQ, m.2 < x → x ≤ hi → ∃ q ∈ l', q.1 ≤ x ∧ x ≤ q.2 := by
            intro x hxm hxhi
            rcases hcov x (RatQ.le_trans hm2 (RatQ.le_of_lt hxm)) hxhi with ⟨q, hq, hq1, hq2⟩
            by_cases hqm : q = m
            · subst hqm; exact absurd (RatQ.lt_of_lt_of_le hxm hq2) (RatQ.lt_irrefl _)
            · exact ⟨q, mem_eraseOne_of_ne hq hqm, hq1, hq2⟩
          have hcov'_closed : ∀ x : RatQ, m.2 ≤ x → x ≤ hi → ∃ q ∈ l', q.1 ≤ x ∧ x ≤ q.2 := by
            intro x hxm hxhi
            rcases RatQ.le_or_lt x m.2 with hle | hgt
            · rcases finite_closed_cover_endpoint l' m.2 hi hm2_lt hcov'_open with ⟨q, hq, hq1, hq2⟩
              exact ⟨q, hq, RatQ.le_trans hq1 hxm, RatQ.le_trans hle hq2⟩
            · exact hcov'_open x hgt hxhi
          have hl'_len : l'.length ≤ k := by
            have hlt_e := eraseOne_length_lt hm_mem
            change (eraseOne m l).length ≤ k
            omega
          have h_ih := covering_intervals_sum_ge k m.2 hi (RatQ.le_of_lt hm2_lt) l' hl'_len
            (fun q hq => hvalid q (mem_of_mem_eraseOne hq)) hcov'_closed
          have h_left : m.2.sub lo ≤ m.2.sub m.1 := RatQ.sub_mono_right hm1
          exact RatQ.le_trans (RatQ.le_sub_add_sub lo m.2 hi)
            (RatQ.le_trans (RatQ.add_le_add h_left h_ih) (le_sumIntervalLen_eraseOne hm_mem))
      · have hle : hi ≤ lo := by
          rcases RatQ.le_or_lt hi lo with h1 | h2
          · exact h1
          · exact absurd h2 hlt
        exact RatQ.le_trans (RatQ.sub_le_zero_of_le hle) (sumIntervalLen_nonneg l hvalid)

def ratMulNat (s : Nat) (q : RatQ) : RatQ := ⟨(s : Int) * q.num, q.den, q.hden⟩

theorem ratMulNat_mono {s : Nat} {a b : RatQ} (h : a ≤ b) : ratMulNat s a ≤ ratMulNat s b := by
  rw [RatQ.le_iff] at h ⊢
  dsimp [ratMulNat]
  have hs : (0 : Int) ≤ (s : Int) := by omega
  have hm := Int.mul_le_mul_of_nonneg_left h hs
  have hl : (s : Int) * a.num * (b.den : Int) = (s : Int) * (a.num * (b.den : Int)) := by ac_rfl
  have hr : (s : Int) * b.num * (a.den : Int) = (s : Int) * (b.num * (a.den : Int)) := by ac_rfl
  rw [hl, hr]; exact hm

theorem ratMulNat_add_le (s : Nat) (a b : RatQ) :
    ratMulNat s (a.add b) ≤ (ratMulNat s a).add (ratMulNat s b) := by
  rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.add]
  have h1 : (s : Int) * (a.num * (b.den : Int) + b.num * (a.den : Int)) =
      (s : Int) * a.num * (b.den : Int) + (s : Int) * b.num * (a.den : Int) := by
    rw [Int.mul_add]; simp only [Int.mul_assoc]
  rw [h1]; exact Int.le_refl _

theorem le_ratMulNat_add (s : Nat) (a b : RatQ) :
    (ratMulNat s a).add (ratMulNat s b) ≤ ratMulNat s (a.add b) := by
  rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.add]
  have h1 : (s : Int) * (a.num * (b.den : Int) + b.num * (a.den : Int)) =
      (s : Int) * a.num * (b.den : Int) + (s : Int) * b.num * (a.den : Int) := by
    rw [Int.mul_add]; simp only [Int.mul_assoc]
  rw [h1]; exact Int.le_refl _

theorem ratMulNat_ofInt (s z : Nat) :
    ratMulNat s (RatQ.ofInt ↑z) ≤ RatQ.ofInt ↑(s * z) ∧
    RatQ.ofInt ↑(s * z) ≤ ratMulNat s (RatQ.ofInt ↑z) := by
  constructor <;> (rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.ofInt]; push_cast; simp)

theorem ratMulNat_double_small_r (k : Nat) (hk : 1 ≤ k) :
    RatQ.one ≤ ratMulNat k ((RatQ.mkQ 1 (2 * k)).add (RatQ.mkQ 1 (2 * k))) ∧
    ratMulNat k ((RatQ.mkQ 1 (2 * k)).add (RatQ.mkQ 1 (2 * k))) ≤ RatQ.one := by
  constructor <;>
  · rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.add, RatQ.mkQ, RatQ.one, RatQ.ofInt]; push_cast
    have ha : (1 : Int) * (2 * (k : Int)) + 1 * (2 * (k : Int)) = 2 * (2 * (k : Int)) := by omega
    rw [ha]
    have hmul : (k : Int) * (2 * (2 * (k : Int))) = 2 * (k : Int) * (2 * (k : Int)) := by ac_rfl
    omega

theorem ratMulNat_two_mul_small_r (k : Nat) (_ : 1 ≤ k) :
    RatQ.one ≤ ratMulNat (2 * k) (RatQ.mkQ 1 (2 * k)) ∧
    ratMulNat (2 * k) (RatQ.mkQ 1 (2 * k)) ≤ RatQ.one := by
  constructor <;>
  · rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.mkQ, RatQ.one, RatQ.ofInt]; push_cast; omega

def edgeMidList {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    (rem : Nat) → rem ≤ k - 1 → List (BallPos G)
  | 0, _ => []
  | m + 1, hm =>
      have ht0 : RatQ.zero < RatQ.mkQ (↑(m + 1)) k (by omega) := by
        rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
      have ht1 : RatQ.mkQ (↑(m + 1)) k (by omega) < RatQ.one := by
        rw [RatQ.lt_iff]; dsimp [RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
      BallPos.edge u v hadj hlt (RatQ.mkQ (↑(m + 1)) k (by omega)) ht0 ht1 ::
        edgeMidList u v hadj hlt k hk m (by omega)

theorem edgeMidList_length {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    (rem : Nat) → (hm : rem ≤ k - 1) →
    (edgeMidList u v hadj hlt k hk rem hm).length = rem
  | 0, _ => rfl
  | m + 1, hm => by simp [edgeMidList, edgeMidList_length u v hadj hlt k hk m (by omega)]

theorem mem_edgeMidList {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    ∀ (rem : Nat) (hm : rem ≤ k - 1) (j : Nat) (_ : 1 ≤ j) (_ : j ≤ rem),
      ∃ (ht0 : RatQ.zero < RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
        (ht1 : RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) < RatQ.one),
        BallPos.edge u v hadj hlt (RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) ht0 ht1 ∈
          edgeMidList u v hadj hlt k hk rem hm
  | 0, _, _, _, hj2 => by omega
  | m + 1, hm, j, hj1, hj2 => by
      by_cases hjm : j = m + 1
      · subst hjm
        have ht0 : RatQ.zero < RatQ.mkQ ↑(m + 1) k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) := by
          rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
        have ht1 : RatQ.mkQ ↑(m + 1) k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) < RatQ.one := by
          rw [RatQ.lt_iff]; dsimp [RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
        exact ⟨ht0, ht1, by simp only [edgeMidList]; exact List.mem_cons_self⟩
      · rcases mem_edgeMidList u v hadj hlt k hk m (by omega) j hj1 (by omega) with ⟨ht0, ht1, hmem⟩
        exact ⟨ht0, ht1, List.mem_cons_of_mem _ hmem⟩

def allEdgeMidBalls {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) → List (BallPos G)
  | [], _ => []
  | e :: es, hes =>
      edgeMidList e.1 e.2 (hes e List.mem_cons_self).2 (hes e List.mem_cons_self).1 k hk (k - 1) (Nat.le_refl _) ++
      allEdgeMidBalls G k hk es (fun x hx => hes x (List.mem_cons_of_mem e hx))

theorem allEdgeMidBalls_length {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (hes : ∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
    (allEdgeMidBalls G k hk es hes).length = (k - 1) * es.length
  | [], _ => by simp [allEdgeMidBalls]
  | e :: es, hes => by
      simp only [allEdgeMidBalls, List.length_append, List.length_cons,
        edgeMidList_length, allEdgeMidBalls_length G k hk es _]
      rw [Nat.mul_succ, Nat.add_comm]

theorem mem_allEdgeMidBalls {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (hes : ∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
    ∀ (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val) (_he : (u, v) ∈ es)
      (j : Nat) (_ : 1 ≤ j) (_ : j ≤ k - 1),
      ∃ (ht0 : RatQ.zero < RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
        (ht1 : RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) < RatQ.one),
        BallPos.edge u v hadj hlt (RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) ht0 ht1 ∈
          allEdgeMidBalls G k hk es hes
  | [], _, _, _, _, _, he, _, _, _ => absurd he List.not_mem_nil
  | e :: es, hes, u, v, hadj, hlt, he, j, hj1, hj2 => by
      rcases List.mem_cons.mp he with rfl | hes'
      · rcases mem_edgeMidList u v (hes (u, v) List.mem_cons_self).2 (hes (u, v) List.mem_cons_self).1
            k hk (k - 1) (Nat.le_refl _) j hj1 hj2 with ⟨ht0, ht1, hm⟩
        exact ⟨ht0, ht1, List.mem_append_left _ hm⟩
      · rcases mem_allEdgeMidBalls G k hk es _ u v hadj hlt hes' j hj1 hj2 with ⟨ht0, ht1, hm⟩
        exact ⟨ht0, ht1, List.mem_append_right _ hm⟩

private theorem small_r_cover_nat_div (k xnat D : Nat) (hD : 0 < D) (hx : xnat ≤ D) :
    let j := (2 * k * xnat + D) / (2 * D)
    2 * D * j ≤ 2 * k * xnat + D ∧ 2 * k * xnat + D < 2 * D * j + 2 * D ∧ j ≤ k := by
  intro j
  have hdm := Nat.div_add_mod (2 * k * xnat + D) (2 * D)
  have hmod : (2 * k * xnat + D) % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
  have hj_lo : 2 * D * j ≤ 2 * k * xnat + D := by dsimp [j]; omega
  have hj_hi : 2 * k * xnat + D < 2 * D * j + 2 * D := by dsimp [j]; omega
  have hND : 2 * k * xnat + D ≤ 2 * k * D + D := by
    have hm := Nat.mul_le_mul_left (2 * k) hx
    omega
  have h1 : 2 * D * (k + 1) = 2 * k * D + 2 * D := by
    rw [Nat.mul_add, Nat.mul_one]
    have h2 : 2 * D * k = 2 * k * D := by ac_rfl
    omega
  have hmul : 2 * D * j < 2 * D * (k + 1) := by omega
  have hj_lt : j < k + 1 := Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hj_lo, hj_hi, by omega⟩

/-- **Theorem (§3.2.1 Small-`r` Cover Upper Bound)**:
    For `r = 1/(2k)` (`k ≥ 1`), placing balls at vertices and `(k - 1)` interior points per edge
    yields an `r`-cover of size `n + (k - 1) * |E(G)|`. -/
theorem small_r_cover_upper_bound {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k) :
    ∃ C : List (BallPos G),
      IsRCover G (RatQ.mkQ 1 (2 * k)) C ∧
      C.length = n + (k - 1) * (edgeList G).length := by
  let hes : ∀ e ∈ edgeList G, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true :=
    fun e he => (mem_edgeList_iff G e).mp he
  let C : List (BallPos G) := (List.finRange n).map BallPos.vertex ++ allEdgeMidBalls G k hk (edgeList G) hes
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro v
    refine ⟨BallPos.vertex v, List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩), ?_⟩
    refine Or.inr ⟨v, v, 0, RatQ.zero, RatQ.zero, HasDistLe.refl v 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.add, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
  · intro u v hadj hlt x hx0 hx1
    have hx_nn : (0 : Int) ≤ x.num := by
      rw [RatQ.le_iff] at hx0; dsimp [RatQ.zero, RatQ.ofInt] at hx0; push_cast at hx0; omega
    have hx_le_d : x.num ≤ (x.den : Int) := by
      rw [RatQ.le_iff] at hx1; dsimp [RatQ.one, RatQ.ofInt] at hx1; push_cast at hx1; omega
    let xnat : Nat := x.num.toNat
    have hxnat_eq : (xnat : Int) = x.num := Int.toNat_of_nonneg hx_nn
    have hxnat_le : xnat ≤ x.den := by omega
    obtain ⟨hj_lo, hj_hi, hj_le_k⟩ := small_r_cover_nat_div k xnat x.den x.hden hxnat_le
    let j := (2 * k * xnat + x.den) / (2 * x.den)
    change 2 * x.den * j ≤ 2 * k * xnat + x.den at hj_lo
    change 2 * k * xnat + x.den < 2 * x.den * j + 2 * x.den at hj_hi
    change j ≤ k at hj_le_k
    by_cases hj0 : j = 0
    · refine ⟨BallPos.vertex u, List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩), ?_⟩
      refine Or.inr ⟨u, RatQ.zero, 0, ⟨rfl, rfl⟩, Or.inl ⟨HasDistLe.refl u 0, ?_⟩⟩
      have h0x : RatQ.zero.add ((RatQ.ofInt 0).add x) ≤ x :=
        RatQ.le_trans (RatQ.zero_add_le _) (RatQ.zero_add_le _)
      refine RatQ.le_trans h0x ?_
      rw [hj0, Nat.mul_zero, Nat.zero_add] at hj_hi
      have hN_lt : 2 * k * xnat < x.den := by omega
      rw [RatQ.le_iff]; dsimp [RatQ.mkQ]; push_cast
      have heq : x.num * (2 * (k : Int)) = ((2 * k * xnat : Nat) : Int) := by
        push_cast; rw [hxnat_eq]; ac_rfl
      rw [heq]; omega
    · by_cases hjk : j = k
      · refine ⟨BallPos.vertex v, List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩), ?_⟩
        refine Or.inr ⟨v, RatQ.zero, 0, ⟨rfl, rfl⟩, Or.inr ⟨HasDistLe.refl v 0, ?_⟩⟩
        have h0x : RatQ.zero.add ((RatQ.ofInt 0).add (RatQ.one.sub x)) ≤ RatQ.one.sub x :=
          RatQ.le_trans (RatQ.zero_add_le _) (RatQ.zero_add_le _)
        refine RatQ.le_trans h0x ?_
        rw [hjk] at hj_lo
        have hcomm : 2 * x.den * k = 2 * k * x.den := by ac_rfl
        have hkD_nat : 2 * k * x.den ≤ 2 * k * xnat + x.den := by rw [← hcomm]; exact hj_lo
        have hkD : ((2 * k * x.den : Nat) : Int) ≤ ((2 * k * xnat + x.den : Nat) : Int) := by omega
        have hkD_int : 2 * (k : Int) * (x.den : Int) - (x.den : Int) ≤ 2 * (k : Int) * x.num := by
          push_cast at hkD
          have hxn : (k : Int) * (xnat : Int) = (k : Int) * x.num := by rw [hxnat_eq]
          rw [Int.mul_assoc 2 (k : Int) (xnat : Int), hxn, ← Int.mul_assoc] at hkD
          omega
        rw [RatQ.le_iff]; dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast
        have hl : (1 * (x.den : Int) + -x.num * 1) * (2 * (k : Int)) =
            2 * (k : Int) * (x.den : Int) - 2 * (k : Int) * x.num := by
          rw [Int.one_mul, Int.mul_one, Int.add_mul, Int.neg_mul]
          have a1 : (x.den : Int) * (2 * (k : Int)) = 2 * (k : Int) * (x.den : Int) := by ac_rfl
          have a2 : x.num * (2 * (k : Int)) = 2 * (k : Int) * x.num := by ac_rfl
          rw [a1, a2]; rfl
        rw [hl, Int.one_mul, Int.one_mul]; omega
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hj2 : j ≤ k - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne hj_le_k hjk)
        have he_mem : (u, v) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩
        rcases mem_allEdgeMidBalls G k hk (edgeList G) hes u v hadj hlt he_mem j hj1 hj2 with ⟨ht0, ht1, hm⟩
        refine ⟨BallPos.edge u v hadj hlt (RatQ.mkQ ↑j k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) ht0 ht1,
          List.mem_append_right _ hm, ?_⟩
        refine Or.inl ⟨rfl, rfl, ?_⟩
        rw [RatQ.absSub_le_iff]
        have h_lo_int : 2 * (j : Int) * (x.den : Int) - (x.den : Int) ≤ 2 * (k : Int) * x.num := by
          have h1 : ((2 * x.den * j : Nat) : Int) ≤ ((2 * k * xnat + x.den : Nat) : Int) := by omega
          push_cast at h1
          have h2 : 2 * (x.den : Int) * (j : Int) = 2 * (j : Int) * (x.den : Int) := by ac_rfl
          have h3 : (k : Int) * (xnat : Int) = (k : Int) * x.num := by rw [hxnat_eq]
          rw [h2, Int.mul_assoc 2 (k : Int), h3, ← Int.mul_assoc] at h1
          omega
        have h_hi_int : 2 * (k : Int) * x.num ≤ 2 * (j : Int) * (x.den : Int) + (x.den : Int) := by
          have h1 : ((2 * k * xnat + x.den : Nat) : Int) < ((2 * x.den * j + 2 * x.den : Nat) : Int) := by omega
          push_cast at h1
          have h2 : 2 * (x.den : Int) * (j : Int) = 2 * (j : Int) * (x.den : Int) := by ac_rfl
          have h3 : (k : Int) * (xnat : Int) = (k : Int) * x.num := by rw [hxnat_eq]
          rw [h2, Int.mul_assoc 2 (k : Int), h3, ← Int.mul_assoc] at h1
          omega
        constructor
        · rw [RatQ.le_iff]; dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.mkQ]; push_cast
          have hl : (x.num * (k : Int) + -(j : Int) * (x.den : Int)) * (2 * (k : Int)) =
              (2 * (k : Int) * x.num - 2 * (j : Int) * (x.den : Int)) * (k : Int) := by
            simp only [Int.add_mul, Int.neg_mul, Int.sub_mul]
            congr 1; ac_rfl; congr 1; ac_rfl
          have hr : (1 : Int) * ((x.den : Int) * (k : Int)) = (x.den : Int) * (k : Int) := by simp
          rw [hl, hr]
          exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        · rw [RatQ.le_iff]; dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.mkQ]; push_cast
          have hl : ((j : Int) * (x.den : Int) + -x.num * (k : Int)) * (2 * (k : Int)) =
              (2 * (j : Int) * (x.den : Int) - 2 * (k : Int) * x.num) * (k : Int) := by
            simp only [Int.add_mul, Int.neg_mul, Int.sub_mul]
            congr 1; ac_rfl; congr 1; ac_rfl
          have hr : (1 : Int) * ((k : Int) * (x.den : Int)) = (x.den : Int) * (k : Int) := by
            rw [Int.one_mul, Int.mul_comm]
          rw [hl, hr]
          exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  · simp only [C, List.length_append, List.length_map, List.length_finRange,
      allEdgeMidBalls_length]

/-! ## Section 17.2: Exact `α_{1/(2k)}` and `β_{1/(2k)}` Bounds (§3.2.1) -/

def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def RatQ.min (a b : RatQ) : RatQ :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then a else b

def RatQ.max (a b : RatQ) : RatQ :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

theorem RatQ.min_le_left (a b : RatQ) : RatQ.min a b ≤ a := by
  dsimp [RatQ.min]; split
  · exact RatQ.le_refl a
  · next h => rw [RatQ.le_iff]; omega

theorem RatQ.min_le_right (a b : RatQ) : RatQ.min a b ≤ b := by
  dsimp [RatQ.min]; split
  · next h => rw [RatQ.le_iff]; exact h
  · exact RatQ.le_refl b

theorem RatQ.lt_min_iff {x a b : RatQ} : x < RatQ.min a b ↔ x < a ∧ x < b := by
  dsimp [RatQ.min]; split
  · next h =>
    constructor
    · intro hxa; exact ⟨hxa, RatQ.lt_of_lt_of_le hxa (RatQ.le_iff.mpr h)⟩
    · intro h; exact h.1
  · next h =>
    have hba : b ≤ a := RatQ.le_iff.mpr (by omega)
    constructor
    · intro hxb; exact ⟨RatQ.lt_of_lt_of_le hxb hba, hxb⟩
    · intro h; exact h.2

theorem RatQ.left_le_max (a b : RatQ) : a ≤ RatQ.max a b := by
  dsimp [RatQ.max]; split
  · next h => rw [RatQ.le_iff]; exact h
  · exact RatQ.le_refl a

theorem RatQ.right_le_max (a b : RatQ) : b ≤ RatQ.max a b := by
  dsimp [RatQ.max]; split
  · exact RatQ.le_refl b
  · next h => rw [RatQ.le_iff]; omega

theorem RatQ.max_le_iff {a b x : RatQ} : RatQ.max a b ≤ x ↔ a ≤ x ∧ b ≤ x := by
  dsimp [RatQ.max]; split
  · next h =>
    have hab : a ≤ b := RatQ.le_iff.mpr h
    constructor
    · intro hbx; exact ⟨RatQ.le_trans hab hbx, hbx⟩
    · intro h; exact h.2
  · next h =>
    have hba : b ≤ a := RatQ.le_iff.mpr (by omega)
    constructor
    · intro hax; exact ⟨hax, RatQ.le_trans hba hax⟩
    · intro h; exact h.1

theorem RatQ.min_pos {a b : RatQ} (ha : RatQ.zero < a) (hb : RatQ.zero < b) :
    RatQ.zero < RatQ.min a b :=
  RatQ.lt_min_iff.mpr ⟨ha, hb⟩

theorem RatQ.mul_pos {a b : RatQ} (ha : RatQ.zero < a) (hb : RatQ.zero < b) :
    RatQ.zero < a.mul b := by
  rw [RatQ.lt_iff] at ha hb ⊢
  dsimp [RatQ.zero, RatQ.ofInt, RatQ.mul] at ha hb ⊢
  have ha0 : 0 < a.num := by simp only [Int.zero_mul, Int.mul_one] at ha; exact ha
  have hb0 : 0 < b.num := by simp only [Int.zero_mul, Int.mul_one] at hb; exact hb
  simp only [Int.zero_mul, Int.mul_one]
  exact Int.mul_pos ha0 hb0

theorem RatQ.half_mul_le (a : RatQ) (ha : RatQ.zero ≤ a) : RatQ.half.mul a ≤ a := by
  rw [RatQ.le_iff] at ha ⊢
  dsimp [RatQ.half, RatQ.zero, RatQ.ofInt, RatQ.mul, RatQ.mkQ] at ha ⊢
  push_cast
  have ha0 : 0 ≤ a.num := by simp only [Int.zero_mul, Int.mul_one] at ha; exact ha
  have hden := RatQ.den_int_pos a
  have hnn : 0 ≤ a.num * (a.den : Int) := Int.mul_nonneg ha0 (by omega)
  have h1 : 1 * a.num * (a.den : Int) = a.num * (a.den : Int) := by simp
  have h2 : a.num * (2 * (a.den : Int)) = 2 * (a.num * (a.den : Int)) := by ac_rfl
  rw [h1, h2]; omega

theorem RatQ.quarter_mul_le_half_mul (a : RatQ) (ha : RatQ.zero ≤ a) :
    RatQ.quarter.mul a ≤ RatQ.half.mul a := by
  rw [RatQ.le_iff] at ha ⊢
  dsimp [RatQ.quarter, RatQ.half, RatQ.zero, RatQ.ofInt, RatQ.mul, RatQ.mkQ] at ha ⊢
  push_cast
  have ha0 : 0 ≤ a.num := by simp only [Int.zero_mul, Int.mul_one] at ha; exact ha
  have hden := RatQ.den_int_pos a
  have hnn : 0 ≤ a.num * (a.den : Int) := Int.mul_nonneg ha0 (by omega)
  have h1 : 1 * a.num * (2 * (a.den : Int)) = 2 * (a.num * (a.den : Int)) := by ac_rfl
  have h2 : 1 * a.num * (4 * (a.den : Int)) = 4 * (a.num * (a.den : Int)) := by ac_rfl
  rw [h1, h2]; omega

private theorem RatQ.lt_add_of_pos_right (a : RatQ) {b : RatQ} (hb : RatQ.zero < b) : a < a.add b := by
  have h1 := RatQ.add_lt_add_left (a := a) hb
  exact RatQ.lt_congr_left (RatQ.add_zero_eq a) h1

private theorem RatQ.le_add_of_nonneg_right (a : RatQ) {b : RatQ} (hb : RatQ.zero ≤ b) : a ≤ a.add b :=
  RatQ.le_trans (RatQ.le_add_zero a) (RatQ.add_le_add (RatQ.le_refl a) hb)

private theorem RatQ.sub_le_self (a : RatQ) {b : RatQ} (hb : RatQ.zero ≤ b) : a.sub b ≤ a :=
  RatQ.sub_le_iff_le_add.mpr (RatQ.le_add_of_nonneg_right a hb)

private theorem RatQ.sub_lt_self (a : RatQ) {b : RatQ} (hb : RatQ.zero < b) : a.sub b < a :=
  RatQ.sub_lt_iff_lt_add.mpr (RatQ.lt_add_of_pos_right a hb)

private theorem RatQ.zero_lt_sub_of_lt {a b : RatQ} (h : a < b) : RatQ.zero < b.sub a :=
  RatQ.lt_sub_iff_add_lt.mpr (RatQ.lt_congr_left (RatQ.eq_symm (RatQ.zero_add_eq a)) h)

private theorem RatQ.odd_gap_ge (jp jq k : Nat) (hk : 1 ≤ k) (hneq : jp ≠ jq) :
    (RatQ.mkQ 1 (2 * k) (by omega)).add (RatQ.mkQ 1 (2 * k) (by omega)) ≤
    RatQ.absSub (RatQ.mkQ ↑(2 * jp + 1) (2 * k) (by omega)) (RatQ.mkQ ↑(2 * jq + 1) (2 * k) (by omega)) := by
  have hden_pos : (0 : Int) < 2 * (k : Int) := by omega
  have hstep : ∀ a b : Nat, a < b →
      (RatQ.mkQ 1 (2 * k) (by omega)).add (RatQ.mkQ 1 (2 * k) (by omega)) ≤
      (RatQ.mkQ ↑(2 * b + 1) (2 * k) (by omega)).sub (RatQ.mkQ ↑(2 * a + 1) (2 * k) (by omega)) := by
    intro a b hab
    rw [RatQ.le_iff]
    dsimp [RatQ.add, RatQ.sub, RatQ.neg, RatQ.mkQ]; push_cast
    have hdiff : (2 : Int) ≤ (2 * (b : Int) + 1) - (2 * (a : Int) + 1) := by omega
    have h1 : (1 * (2 * (k : Int)) + 1 * (2 * (k : Int))) = 2 * (2 * (k : Int)) := by omega
    have h2 : (2 * (b : Int) + 1) * (2 * (k : Int)) + -(2 * (a : Int) + 1) * (2 * (k : Int)) =
        ((2 * (b : Int) + 1) - (2 * (a : Int) + 1)) * (2 * (k : Int)) := by
      rw [Int.sub_mul]; simp only [Int.neg_mul]; rfl
    rw [h1, h2]
    have h3 := Int.mul_le_mul_of_nonneg_right hdiff (by omega : (0 : Int) ≤ 2 * (k : Int))
    exact Int.mul_le_mul_of_nonneg_right h3 (Int.mul_nonneg (by omega) (by omega))
  dsimp [RatQ.absSub]
  split
  · next hle =>
    have hlt : jp < jq := by
      rw [RatQ.le_iff] at hle; dsimp [RatQ.mkQ] at hle; push_cast at hle
      have : (2 * (jp : Int) + 1) ≤ (2 * (jq : Int) + 1) :=
        Int.le_of_mul_le_mul_right hle hden_pos
      omega
    exact hstep jp jq hlt
  · next hnot =>
    have hlt : jq < jp := by
      rcases Nat.lt_trichotomy jp jq with h1 | h2 | h3
      · exfalso; apply hnot
        rw [RatQ.le_iff]; dsimp [RatQ.mkQ]; push_cast
        exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      · exact absurd h2 hneq
      · exact h3
    exact hstep jq jp hlt

/- Odd-midpoint `r`-independent set for `r = 1/(2k)` -/
def edgeOddList {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    (rem : Nat) → rem ≤ k → List (BallPos G)
  | 0, _ => []
  | m + 1, hm =>
      have ht0 : RatQ.zero < RatQ.mkQ (↑(2 * m + 1)) (2 * k) (by omega) := by
        rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
      have ht1 : RatQ.mkQ (↑(2 * m + 1)) (2 * k) (by omega) < RatQ.one := by
        rw [RatQ.lt_iff]; dsimp [RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
      BallPos.edge u v hadj hlt (RatQ.mkQ (↑(2 * m + 1)) (2 * k) (by omega)) ht0 ht1 ::
        edgeOddList u v hadj hlt k hk m (by omega)

theorem edgeOddList_length {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    ∀ (rem : Nat) (hm : rem ≤ k), (edgeOddList u v hadj hlt k hk rem hm).length = rem
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [edgeOddList, List.length_cons, edgeOddList_length u v hadj hlt k hk m (by omega)]

theorem mem_edgeOddList_elim {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    ∀ (rem : Nat) (hm : rem ≤ k) (p : BallPos G),
      p ∈ edgeOddList u v hadj hlt k hk rem hm →
      ∃ (j : Nat) (_ : j < rem)
        (ht0 : RatQ.zero < RatQ.mkQ ↑(2 * j + 1) (2 * k) (by omega))
        (ht1 : RatQ.mkQ ↑(2 * j + 1) (2 * k) (by omega) < RatQ.one),
        p = BallPos.edge u v hadj hlt (RatQ.mkQ ↑(2 * j + 1) (2 * k) (by omega)) ht0 ht1
  | 0, _, _, hp => by simp [edgeOddList] at hp
  | m + 1, hm, p, hp => by
      simp only [edgeOddList, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨m, Nat.lt_succ_self m, _, _, rfl⟩
      · rcases mem_edgeOddList_elim u v hadj hlt k hk m (by omega) p hp' with ⟨j, hj, ht0, ht1, heq⟩
        exact ⟨j, Nat.lt_succ_of_lt hj, ht0, ht1, heq⟩

theorem nodup_edgeOddList {n : Nat} {G : SimpleGraph n} (u v : Fin n)
    (hadj : G.adj u v = true) (hlt : u.val < v.val) (k : Nat) (hk : 1 ≤ k) :
    ∀ (rem : Nat) (hm : rem ≤ k), (edgeOddList u v hadj hlt k hk rem hm).Nodup
  | 0, _ => List.nodup_nil
  | m + 1, hm => by
      apply List.nodup_cons.mpr
      refine ⟨?_, nodup_edgeOddList u v hadj hlt k hk m (by omega)⟩
      intro hmem
      rcases mem_edgeOddList_elim u v hadj hlt k hk m (by omega) _ hmem with ⟨j, _hj, _, _, heq⟩
      have ht_eq := congrArg (fun x : BallPos G => match x with
        | .vertex _ => (0 : Int) | .edge _ _ _ _ t _ _ => t.num) heq
      dsimp [RatQ.mkQ] at ht_eq
      omega

def allEdgeOddBalls {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
    List (BallPos G)
  | [], _ => []
  | e :: es, hes =>
      edgeOddList e.1 e.2 (hes e List.mem_cons_self).2 (hes e List.mem_cons_self).1 k hk k (Nat.le_refl k) ++
        allEdgeOddBalls G k hk es (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))

theorem allEdgeOddBalls_length {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (hes : ∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
    (allEdgeOddBalls G k hk es hes).length = k * es.length
  | [], _ => by simp [allEdgeOddBalls]
  | e :: es, hes => by
      simp only [allEdgeOddBalls, List.length_append, List.length_cons,
        edgeOddList_length, allEdgeOddBalls_length G k hk es _]
      rw [Nat.mul_succ, Nat.add_comm]

theorem mem_allEdgeOddBalls_elim {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (hes : ∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
    ∀ p ∈ allEdgeOddBalls G k hk es hes,
      ∃ (e : Fin n × Fin n) (_ : e ∈ es) (hadj : G.adj e.1 e.2 = true) (hlt : e.1.val < e.2.val)
        (j : Nat) (_ : j < k)
        (ht0 : RatQ.zero < RatQ.mkQ ↑(2 * j + 1) (2 * k) (by omega))
        (ht1 : RatQ.mkQ ↑(2 * j + 1) (2 * k) (by omega) < RatQ.one),
        p = BallPos.edge e.1 e.2 hadj hlt (RatQ.mkQ ↑(2 * j + 1) (2 * k) (by omega)) ht0 ht1
  | [], _, _, hp => by simp [allEdgeOddBalls] at hp
  | e :: es, hes, p, hp => by
      simp only [allEdgeOddBalls, List.mem_append] at hp
      rcases hp with h1 | h2
      · rcases mem_edgeOddList_elim e.1 e.2 (hes e List.mem_cons_self).2
            (hes e List.mem_cons_self).1 k hk k (Nat.le_refl k) p h1 with ⟨j, hj, ht0, ht1, heq⟩
        exact ⟨e, List.mem_cons_self, _, _, j, hj, ht0, ht1, heq⟩
      · rcases mem_allEdgeOddBalls_elim G k hk es
            (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) p h2 with
            ⟨e', he', hadj, hlt, j, hj, ht0, ht1, heq⟩
        exact ⟨e', List.mem_cons_of_mem _ he', hadj, hlt, j, hj, ht0, ht1, heq⟩

theorem nodup_allEdgeOddBalls {n : Nat} (G : SimpleGraph n) (k : Nat) (hk : 1 ≤ k) :
    (es : List (Fin n × Fin n)) → (hes : ∀ e ∈ es, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true) →
    es.Nodup → (allEdgeOddBalls G k hk es hes).Nodup
  | [], _, _ => List.nodup_nil
  | e :: es, hes, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨he_not, hnd_es⟩
      apply List.nodup_append.mpr
      refine ⟨nodup_edgeOddList _ _ _ _ k hk k (Nat.le_refl k),
        nodup_allEdgeOddBalls G k hk es _ hnd_es, ?_⟩
      intro p hp1 q hp2 heq_pq
      subst heq_pq
      rcases mem_edgeOddList_elim _ _ _ _ k hk k (Nat.le_refl k) p hp1 with ⟨_, _, _, _, heq1⟩
      rcases mem_allEdgeOddBalls_elim G k hk es _ p hp2 with ⟨e', he', _, _, _, _, _, _, heq2⟩
      rw [heq1] at heq2
      have h1 := congrArg BallPos.edgeLeft heq2
      have h2 := congrArg BallPos.edgeRight heq2
      dsimp [BallPos.edgeLeft, BallPos.edgeRight] at h1 h2
      injection h1 with hu; injection h2 with hv
      exact he_not (Prod.ext hu hv ▸ he')

theorem small_r_indep_lower_bound {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k) :
    ∃ S : List (BallPos G),
      IsRIndepSet G (RatQ.mkQ 1 (2 * k)) S ∧
      S.length = k * (edgeList G).length := by
  let hes : ∀ e ∈ edgeList G, e.1.val < e.2.val ∧ G.adj e.1 e.2 = true :=
    fun e he => (mem_edgeList_iff G e).mp he
  let S := allEdgeOddBalls G k hk (edgeList G) hes
  let r := RatQ.mkQ 1 (2 * k)
  refine ⟨S, ⟨nodup_allEdgeOddBalls G k hk (edgeList G) hes (nodup_edgeList G), ?_⟩,
    allEdgeOddBalls_length G k hk (edgeList G) hes⟩
  apply pairwise_of_nodup_rel (nodup_allEdgeOddBalls G k hk (edgeList G) hes (nodup_edgeList G))
  intro p hp q hq hpq
  rcases mem_allEdgeOddBalls_elim G k hk (edgeList G) hes p hp with
    ⟨ep, _, hadjp, hltp, jp, _hjp, ht0p, ht1p, rfl⟩
  rcases mem_allEdgeOddBalls_elim G k hk (edgeList G) hes q hq with
    ⟨eq_, _, hadjq, hltq, jq, _hjq, ht0q, ht1q, rfl⟩
  constructor
  · intro ⟨eu, ev⟩
    have hpe : ep = eq_ := Prod.ext eu ev
    have hneq : jp ≠ jq := by
      intro hj; apply hpq; subst hpe; subst hj; rfl
    exact RatQ.odd_gap_ge jp jq k hk hneq
  · intro a b d_step da db _ hpa hqb
    have hda : r ≤ da := by
      dsimp [EndDist] at hpa
      rcases hpa with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [RatQ.le_iff]; dsimp [r, RatQ.mkQ]; push_cast
        have : (1 : Int) ≤ (2 * (jp : Int) + 1) := by omega
        exact Int.mul_le_mul_of_nonneg_right this (by omega)
      · rw [RatQ.le_iff]; dsimp [r, RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast
        have hj_hi : 2 * (jp : Int) + 1 ≤ 2 * (k : Int) - 1 := by omega
        have hdiff : (1 : Int) ≤ 1 * (2 * (k : Int)) + -(2 * (jp : Int) + 1) * 1 := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hdiff (by omega : (0 : Int) ≤ 2 * (k : Int))
        have hrhs : 1 * (1 * (2 * (k : Int))) = 1 * (2 * (k : Int)) := by simp
        rw [hrhs]; exact hmul
    have hdb : r ≤ db := by
      dsimp [EndDist] at hqb
      rcases hqb with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [RatQ.le_iff]; dsimp [r, RatQ.mkQ]; push_cast
        have : (1 : Int) ≤ (2 * (jq : Int) + 1) := by omega
        exact Int.mul_le_mul_of_nonneg_right this (by omega)
      · rw [RatQ.le_iff]; dsimp [r, RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast
        have hj_hi : 2 * (jq : Int) + 1 ≤ 2 * (k : Int) - 1 := by omega
        have hdiff : (1 : Int) ≤ 1 * (2 * (k : Int)) + -(2 * (jq : Int) + 1) * 1 := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hdiff (by omega : (0 : Int) ≤ 2 * (k : Int))
        have hrhs : 1 * (1 * (2 * (k : Int))) = 1 * (2 * (k : Int)) := by simp
        rw [hrhs]; exact hmul
    have hkd : db ≤ (RatQ.ofInt ↑d_step).add db := by
      have h0 : RatQ.zero ≤ RatQ.ofInt ↑d_step := by
        rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt]; omega
      exact RatQ.le_trans (RatQ.le_zero_add db) (RatQ.add_le_add h0 (RatQ.le_refl db))
    exact RatQ.le_trans (RatQ.add_le_add hda hdb) (RatQ.add_le_add (RatQ.le_refl da) hkd)

/-! ### `RatQ` Summation & `small_r_indep_upper_bound` -/

def sumRat : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => x.add (sumRat xs)

def optLen (o : Option (RatQ × RatQ)) : RatQ :=
  match o with
  | none => RatQ.zero
  | some p => p.2.sub p.1

theorem sumRat_nonneg {α : Type} (l : List α) (f : α → RatQ)
    (hf : ∀ x ∈ l, RatQ.zero ≤ f x) : RatQ.zero ≤ sumRat (l.map f) := by
  induction l with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons x xs ih =>
    simp only [List.map_cons, sumRat]
    exact RatQ.le_trans (RatQ.le_zero_add RatQ.zero)
      (RatQ.add_le_add (hf x List.mem_cons_self)
        (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))))

theorem sumRat_mono {α : Type} (l : List α) {f g : α → RatQ}
    (h : ∀ x ∈ l, f x ≤ g x) : sumRat (l.map f) ≤ sumRat (l.map g) := by
  induction l with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons x xs ih =>
    simp only [List.map_cons, sumRat]
    exact RatQ.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumRat_add_le {α : Type} (l : List α) (g h : α → RatQ) :
    (sumRat (l.map g)).add (sumRat (l.map h)) ≤ sumRat (l.map (fun x => (g x).add (h x))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, sumRat]
    exact RatQ.le_zero_add RatQ.zero
  | cons x xs ih =>
    simp only [List.map_cons, sumRat]
    exact RatQ.le_trans (RatQ.add_swap4_le (g x) (sumRat (xs.map g)) (h x) (sumRat (xs.map h)))
      (RatQ.add_le_add (RatQ.le_refl _) ih)

theorem sumRat_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → RatQ) :
    sumRat (l₁.map (fun x => sumRat (l₂.map (f x)))) ≤
    sumRat (l₂.map (fun y => sumRat (l₁.map (fun x => f x y)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, sumRat]
    exact sumRat_nonneg l₂ _ (fun _ _ => RatQ.le_refl RatQ.zero)
  | cons x xs ih =>
    simp only [List.map_cons, sumRat]
    have h1 := RatQ.add_le_add (RatQ.le_refl (sumRat (l₂.map (f x)))) ih
    exact RatQ.le_trans h1 (sumRat_add_le l₂ (f x) (fun y => sumRat (xs.map (fun x' => f x' y))))

theorem sumIntervalLen_le_sumRat_opt (l : List (Option (RatQ × RatQ))) :
    sumIntervalLen (l.filterMap id) ≤ sumRat (l.map optLen) := by
  induction l with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons o os ih =>
    cases o with
    | none =>
      simp only [List.filterMap_cons, id_eq, List.map_cons, optLen, sumRat]
      exact RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add (RatQ.le_refl _) ih)
    | some p =>
      simp only [List.filterMap_cons, id_eq, sumIntervalLen, List.map_cons, optLen, sumRat]
      exact RatQ.add_le_add (RatQ.le_refl _) ih

theorem sumRat_opt_le_sumIntervalLen (l : List (Option (RatQ × RatQ))) :
    sumRat (l.map optLen) ≤ sumIntervalLen (l.filterMap id) := by
  induction l with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons o os ih =>
    cases o with
    | none =>
      simp only [List.filterMap_cons, id_eq, List.map_cons, optLen, sumRat]
      exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) ih) (RatQ.zero_add_le _)
    | some p =>
      simp only [List.filterMap_cons, id_eq, sumIntervalLen, List.map_cons, optLen, sumRat]
      exact RatQ.add_le_add (RatQ.le_refl _) ih

theorem le_sumRat_const {α : Type} (l : List α) (q : RatQ) :
    ratMulNat l.length q ≤ sumRat (l.map (fun _ => q)) := by
  induction l with
  | nil =>
    rw [RatQ.le_iff]
    simp only [List.length_nil, List.map_nil, sumRat]
    dsimp [ratMulNat, RatQ.zero, RatQ.ofInt]; simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, sumRat]
    have hsplit : ratMulNat (xs.length + 1) q ≤ q.add (ratMulNat xs.length q) := by
      rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.add]; push_cast
      have h1 : ((xs.length : Int) + 1) * q.num * ((q.den : Int) * (q.den : Int)) =
          (q.num * (q.den : Int) + (xs.length : Int) * q.num * (q.den : Int)) * (q.den : Int) := by
        simp only [Int.add_mul, Int.one_mul]
        rw [Int.add_comm (q.num * (q.den : Int) * (q.den : Int))]
        congr 1 <;> ac_rfl
      rw [h1]; exact Int.le_refl _
    exact RatQ.le_trans hsplit (RatQ.add_le_add (RatQ.le_refl q) ih)

theorem sumRat_const_le {α : Type} (l : List α) (q : RatQ) :
    sumRat (l.map (fun _ => q)) ≤ ratMulNat l.length q := by
  induction l with
  | nil =>
    rw [RatQ.le_iff]
    simp only [List.length_nil, List.map_nil, sumRat]
    dsimp [ratMulNat, RatQ.zero, RatQ.ofInt]; simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, sumRat]
    have hsplit : q.add (ratMulNat xs.length q) ≤ ratMulNat (xs.length + 1) q := by
      rw [RatQ.le_iff]; dsimp [ratMulNat, RatQ.add]; push_cast
      have h1 : (q.num * (q.den : Int) + (xs.length : Int) * q.num * (q.den : Int)) * (q.den : Int) =
          ((xs.length : Int) + 1) * q.num * ((q.den : Int) * (q.den : Int)) := by
        simp only [Int.add_mul, Int.one_mul]
        rw [Int.add_comm (q.num * (q.den : Int) * (q.den : Int))]
        congr 1 <;> ac_rfl
      rw [h1]; exact Int.le_refl _
    exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl q) ih) hsplit

theorem le_sumRat_one_mem {α : Type} {l : List α} (f : α → RatQ)
    (hnn : ∀ z ∈ l, RatQ.zero ≤ f z) {x : α} (hx : x ∈ l) :
    f x ≤ sumRat (l.map f) := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.map_cons, sumRat]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hzs := sumRat_nonneg zs f (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
      exact RatQ.le_trans (RatQ.le_add_zero (f _)) (RatQ.add_le_add (RatQ.le_refl _) hzs)
    · have ih' := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) hx'
      exact RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add (hnn z List.mem_cons_self) ih')

theorem le_sumRat_two_mem {α : Type} {l : List α} (hnd : l.Nodup) (f : α → RatQ)
    (hnn : ∀ z ∈ l, RatQ.zero ≤ f z) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    (f x).add (f y) ≤ sumRat (l.map f) := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.nodup_cons.mp hnd with ⟨_hnz, hnd_zs⟩
    have hnn_zs : ∀ w ∈ zs, RatQ.zero ≤ f w := fun w hw => hnn w (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons, sumRat]
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact RatQ.add_le_add (RatQ.le_refl _) (le_sumRat_one_mem f hnn_zs hy')
    · exact RatQ.le_trans (RatQ.add_comm_le _ _)
        (RatQ.add_le_add (RatQ.le_refl _) (le_sumRat_one_mem f hnn_zs hx'))
    · have ih' := ih hnd_zs hnn_zs hx' hy'
      exact RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add (hnn z List.mem_cons_self) ih')

def ballEndDist {n : Nat} {G : SimpleGraph n} (p : BallPos G) (w : Fin n) : Option RatQ :=
  match p with
  | .vertex x => if x = w then some RatQ.zero else none
  | .edge a b _ _ t _ _ =>
      if a = w then some t
      else if b = w then some (RatQ.one.sub t)
      else none

theorem ballEndDist_spec {n : Nat} {G : SimpleGraph n} {p : BallPos G} {w : Fin n} {d : RatQ}
    (h : ballEndDist p w = some d) : EndDist p w d ∧ RatQ.zero ≤ d := by
  cases p with
  | vertex x =>
    dsimp [ballEndDist] at h
    by_cases hxw : x = w <;> simp [hxw] at h
    subst h; exact ⟨⟨hxw, rfl⟩, RatQ.le_refl _⟩
  | edge a b _ _ t ht0 ht1 =>
    dsimp [ballEndDist] at h
    by_cases haw : a = w
    · simp [haw] at h; subst h
      exact ⟨Or.inl ⟨haw, rfl⟩, RatQ.le_of_lt ht0⟩
    · by_cases hbw : b = w
      · simp [haw, hbw] at h; subst h
        exact ⟨Or.inr ⟨hbw, rfl⟩, RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)⟩
      · simp [haw, hbw] at h

theorem ballEndDist_edge_of_fst {n : Nat} {G : SimpleGraph n} {a b : Fin n}
    {hadj : G.adj a b = true} {hlt : a.val < b.val} {t : RatQ}
    {ht0 : RatQ.zero < t} {ht1 : t < RatQ.one} :
    ballEndDist (BallPos.edge a b hadj hlt t ht0 ht1) a = some t := by
  simp [ballEndDist]

theorem ballEndDist_edge_of_snd {n : Nat} {G : SimpleGraph n} {a b : Fin n}
    {hadj : G.adj a b = true} {hlt : a.val < b.val} {t : RatQ}
    {ht0 : RatQ.zero < t} {ht1 : t < RatQ.one} :
    ballEndDist (BallPos.edge a b hadj hlt t ht0 ht1) b = some (RatQ.one.sub t) := by
  have hne : a ≠ b := fun h => Nat.lt_irrefl a.val (h ▸ hlt)
  simp [ballEndDist, hne]

def isEdgeOn {n : Nat} {G : SimpleGraph n} (p : BallPos G) (u v : Fin n) : Option RatQ :=
  match p with
  | .vertex _ => none
  | .edge a b _ _ t _ _ => if a = u ∧ b = v then some t else none

def ballOnEdgeIntv {n : Nat} {G : SimpleGraph n} (r : RatQ) (p : BallPos G) (u v : Fin n) :
    Option (RatQ × RatQ) :=
  match isEdgeOn p u v with
  | some t => some (RatQ.max RatQ.zero (t.sub r), RatQ.min RatQ.one (t.add r))
  | none =>
    match ballEndDist p u with
    | some d => if RatQ.ltb d r then some (RatQ.zero, r.sub d) else none
    | none =>
      match ballEndDist p v with
      | some d => if RatQ.ltb d r then some (RatQ.one.sub (r.sub d), RatQ.one) else none
      | none => none

private theorem ballOnEdgeIntv_cases {n : Nat} {G : SimpleGraph n} (r : RatQ)
    (p : BallPos G) (u v : Fin n) (_hlt : u.val < v.val) (iv : RatQ × RatQ)
    (h : ballOnEdgeIntv r p u v = some iv) :
    (∃ t : RatQ, isEdgeOn p u v = some t ∧ RatQ.zero < t ∧ t < RatQ.one ∧
      iv = (RatQ.max RatQ.zero (t.sub r), RatQ.min RatQ.one (t.add r))) ∨
    (isEdgeOn p u v = none ∧ ∃ d : RatQ, ballEndDist p u = some d ∧ d < r ∧ RatQ.zero ≤ d ∧
      iv = (RatQ.zero, r.sub d)) ∨
    (isEdgeOn p u v = none ∧ ∃ d : RatQ, ballEndDist p v = some d ∧ d < r ∧ RatQ.zero ≤ d ∧
      iv = (RatQ.one.sub (r.sub d), RatQ.one)) := by
  dsimp [ballOnEdgeIntv] at h
  cases hEdge : isEdgeOn p u v with
  | some t =>
    rw [hEdge] at h; dsimp at h
    injection h with h1
    cases p with
    | vertex _ => simp [isEdgeOn] at hEdge
    | edge a b _ _ tp ht0 ht1 =>
      simp [isEdgeOn] at hEdge
      rcases hEdge with ⟨⟨_, _⟩, rfl⟩
      exact Or.inl ⟨tp, rfl, ht0, ht1, h1.symm⟩
  | none =>
    rw [hEdge] at h; dsimp at h
    cases hu : ballEndDist p u with
    | some d =>
      rw [hu] at h; dsimp at h
      by_cases hltb : RatQ.ltb d r = true
      · simp [hltb] at h
        have hu' : ballEndDist p u = some d := by rw [hu]
        have hspec := ballEndDist_spec hu'
        exact Or.inr (Or.inl ⟨rfl, d, rfl, RatQ.ltb_iff.mp hltb, hspec.2, h.symm⟩)
      · have hf := Bool.eq_false_iff.mpr hltb
        simp [hf] at h
    | none =>
      rw [hu] at h; dsimp at h
      cases hv : ballEndDist p v with
      | some d =>
        rw [hv] at h; dsimp at h
        by_cases hltb : RatQ.ltb d r = true
        · simp [hltb] at h
          have hv' : ballEndDist p v = some d := by rw [hv]
          have hspec := ballEndDist_spec hv'
          exact Or.inr (Or.inr ⟨rfl, d, rfl, RatQ.ltb_iff.mp hltb, hspec.2, h.symm⟩)
        · have hf := Bool.eq_false_iff.mpr hltb
          simp [hf] at h
      | none => rw [hv] at h; simp at h

private theorem ballOnEdgeIntv_bounds {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (hr0 : RatQ.zero < r) (hrh : r ≤ RatQ.half)
    (p : BallPos G) (u v : Fin n) (hlt : u.val < v.val) (iv : RatQ × RatQ)
    (h : ballOnEdgeIntv r p u v = some iv) :
    RatQ.zero ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ RatQ.one := by
  rcases ballOnEdgeIntv_cases r p u v hlt iv h with
    ⟨t, _, ht0, ht1, rfl⟩ | ⟨_, d, _, hdr, hd0, rfl⟩ | ⟨_, d, _, hdr, hd0, rfl⟩
  · refine ⟨RatQ.left_le_max _ _, ?_, RatQ.min_le_left _ _⟩
    have hsub_lt : t.sub r < t := RatQ.sub_lt_self t hr0
    have hlt_add : t < t.add r := RatQ.lt_add_of_pos_right t hr0
    apply RatQ.lt_min_iff.mpr
    constructor
    · dsimp [RatQ.max]; split
      · exact RatQ.lt_trans hsub_lt ht1
      · exact RatQ.zero_lt_one
    · dsimp [RatQ.max]; split
      · exact RatQ.lt_trans hsub_lt hlt_add
      · exact RatQ.lt_trans ht0 hlt_add
  · refine ⟨RatQ.le_refl _, RatQ.zero_lt_sub_of_lt hdr, ?_⟩
    exact RatQ.le_trans (RatQ.sub_le_self r hd0) (RatQ.le_trans hrh (RatQ.le_of_lt RatQ.half_lt_one))
  · have hpos : RatQ.zero < r.sub d := RatQ.zero_lt_sub_of_lt hdr
    have hle1 : r.sub d ≤ RatQ.one :=
      RatQ.le_trans (RatQ.sub_le_self r hd0) (RatQ.le_trans hrh (RatQ.le_of_lt RatQ.half_lt_one))
    refine ⟨RatQ.zero_le_sub_of_le hle1, RatQ.sub_lt_self RatQ.one hpos, RatQ.le_refl _⟩

private theorem RatQ.add_right_comm_le (a b c : RatQ) : (a.add b).add c ≤ (a.add c).add b := by
  rw [RatQ.le_iff]; dsimp [RatQ.add]; push_cast
  have hL : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den : Int) * (b.den : Int))) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) =
      a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) +
      b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) +
      c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) := by
    simp only [Int.add_mul]
  have hR : ((a.num * (c.den : Int) + c.num * (a.den : Int)) * (b.den : Int) +
      b.num * ((a.den : Int) * (c.den : Int))) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) =
      a.num * (c.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) +
      c.num * (a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) +
      b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.add_mul]
  rw [hL, hR]
  have t1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) =
      a.num * (c.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have t2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) =
      b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have t3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int) * (b.den : Int)) =
      c.num * (a.den : Int) * (b.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [t1, t2, t3]; omega

private theorem RatQ.sub_le_sub_of_add_le_zero {r d t : RatQ}
    (h : r.add r ≤ t.add (RatQ.zero.add d)) : r.sub d ≤ t.sub r := by
  have h1 : r.add r ≤ t.add d := RatQ.le_trans h (RatQ.add_le_add (RatQ.le_refl t) (RatQ.zero_add_le d))
  have h2 : ((r.sub d).add r).add d ≤ ((r.sub d).add d).add r := RatQ.add_right_comm_le (r.sub d) r d
  have h3 : ((r.sub d).add d).add r ≤ r.add r :=
    RatQ.add_le_add (RatQ.sub_add_cancel_le d r) (RatQ.le_refl r)
  have h4 : (r.sub d).add r ≤ t :=
    RatQ.le_of_add_le_add_right (RatQ.le_trans h2 (RatQ.le_trans h3 h1))
  exact (RatQ.add_le_of_le_sub (r.sub d) r t).mp h4

private theorem RatQ.add_le_one_sub_sub_of_add_le_zero {r d t : RatQ}
    (h : r.add r ≤ (RatQ.one.sub t).add (RatQ.zero.add d)) :
    t.add r ≤ RatQ.one.sub (r.sub d) := by
  have h1 : r.sub d ≤ (RatQ.one.sub t).sub r := RatQ.sub_le_sub_of_add_le_zero h
  have h2 : (r.sub d).add r ≤ RatQ.one.sub t := (RatQ.add_le_of_le_sub _ _ _).mpr h1
  have h3 : ((r.sub d).add r).add t ≤ RatQ.one :=
    RatQ.le_trans (RatQ.add_le_add h2 (RatQ.le_refl t)) (RatQ.sub_add_cancel_le t RatQ.one)
  have h4 : (t.add r).add (r.sub d) ≤ ((r.sub d).add r).add t :=
    RatQ.le_trans (RatQ.add_comm_le (t.add r) (r.sub d))
      (RatQ.le_trans (RatQ.add_assoc_symm_le (r.sub d) t r)
        (RatQ.add_right_comm_le (r.sub d) t r))
  exact (RatQ.add_le_of_le_sub _ _ _).mp (RatQ.le_trans h4 h3)

private theorem RatQ.le_add_of_absSub {a b d : RatQ} (h : d ≤ RatQ.absSub a b) :
    a.add d ≤ b ∨ b.add d ≤ a := by
  dsimp [RatQ.absSub] at h
  split at h
  · left; exact RatQ.le_trans (RatQ.add_comm_le a d) ((RatQ.add_le_of_le_sub d a b).mpr h)
  · right; exact RatQ.le_trans (RatQ.add_comm_le b d) ((RatQ.add_le_of_le_sub d b a).mpr h)

private theorem RatQ.sub_le_sub_of_add_add_le {a b d : RatQ} (h : a.add (d.add d) ≤ b) :
    a.add d ≤ b.sub d := by
  have h1 : (a.add d).add d ≤ a.add (d.add d) := RatQ.add_assoc_le a d d
  exact (RatQ.add_le_of_le_sub (a.add d) d b).mp (RatQ.le_trans h1 h)

private theorem RatQ.on_same_edge_disj {r tp tq : RatQ}
    (h : r.add r ≤ RatQ.absSub tp tq) :
    RatQ.min RatQ.one (tp.add r) ≤ RatQ.max RatQ.zero (tq.sub r) ∨
    RatQ.min RatQ.one (tq.add r) ≤ RatQ.max RatQ.zero (tp.sub r) := by
  rcases RatQ.le_add_of_absSub h with h1 | h2
  · left
    exact RatQ.le_trans (RatQ.min_le_right _ _)
      (RatQ.le_trans (RatQ.sub_le_sub_of_add_add_le h1) (RatQ.right_le_max _ _))
  · right
    exact RatQ.le_trans (RatQ.min_le_right _ _)
      (RatQ.le_trans (RatQ.sub_le_sub_of_add_add_le h2) (RatQ.right_le_max _ _))

private theorem ballOnEdgeIntv_disj_aux {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (hrh : r ≤ RatQ.half)
    {p q : BallPos G} {u v : Fin n} (hlt : u.val < v.val)
    (hpq : PtDistGe G p q (r.add r)) {ip iq : RatQ × RatQ}
    (hp_iv : ballOnEdgeIntv r p u v = some ip)
    (hq_iv : ballOnEdgeIntv r q u v = some iq)
    (hcase : (∃ t, isEdgeOn p u v = some t ∧ RatQ.zero < t ∧ t < RatQ.one ∧
                ip = (RatQ.max RatQ.zero (t.sub r), RatQ.min RatQ.one (t.add r))) ∨
              (isEdgeOn p u v = none ∧ ∃ dp, ballEndDist p u = some dp ∧ dp < r ∧ RatQ.zero ≤ dp ∧
                ip = (RatQ.zero, r.sub dp))) :
    ip.2 ≤ iq.1 ∨ iq.2 ≤ ip.1 := by
  rcases hcase with ⟨tp, hp_on, _, _, rfl⟩ | ⟨_, dp, hp_u, hdp_lt, hdp0, rfl⟩
  · rcases ballOnEdgeIntv_cases r q u v hlt iq hq_iv with
      ⟨tq, hq_on, _, _, rfl⟩ | ⟨_, dq, hq_u, _, _, rfl⟩ | ⟨_, dq, hq_v, _, _, rfl⟩
    · have hsep : r.add r ≤ RatQ.absSub tp tq := by
        cases p <;> cases q
        · simp [isEdgeOn] at hp_on
        · simp [isEdgeOn] at hp_on
        · simp [isEdgeOn] at hq_on
        · case edge.edge a1 b1 _ _ t1 _ _ a2 b2 _ _ t2 _ _ =>
          dsimp [isEdgeOn] at hp_on hq_on
          by_cases h1 : a1 = u ∧ b1 = v <;> by_cases h2 : a2 = u ∧ b2 = v <;>
            simp [h1, h2] at hp_on hq_on
          subst hp_on; subst hq_on
          exact hpq.1 ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      exact RatQ.on_same_edge_disj hsep
    · right
      have hpu : EndDist p u tp := by
        cases p with
        | vertex _ => simp [isEdgeOn] at hp_on
        | edge a b _ _ t1 _ _ =>
          dsimp [isEdgeOn] at hp_on
          by_cases h1 : a = u ∧ b = v <;> simp [h1] at hp_on
          subst hp_on; exact Or.inl ⟨h1.1, rfl⟩
      have hqu := (ballEndDist_spec hq_u).1
      have hge := hpq.2 u u 0 tp dq (HasDistLe.refl u 0) hpu hqu
      exact RatQ.le_trans (RatQ.sub_le_sub_of_add_le_zero hge) (RatQ.right_le_max _ _)
    · left
      have hpv : EndDist p v (RatQ.one.sub tp) := by
        cases p with
        | vertex _ => simp [isEdgeOn] at hp_on
        | edge a b _ _ t1 _ _ =>
          dsimp [isEdgeOn] at hp_on
          by_cases h1 : a = u ∧ b = v <;> simp [h1] at hp_on
          subst hp_on; exact Or.inr ⟨h1.2, rfl⟩
      have hqv := (ballEndDist_spec hq_v).1
      have hge := hpq.2 v v 0 (RatQ.one.sub tp) dq (HasDistLe.refl v 0) hpv hqv
      exact RatQ.le_trans (RatQ.min_le_right _ _) (RatQ.add_le_one_sub_sub_of_add_le_zero hge)
  · rcases ballOnEdgeIntv_cases r q u v hlt iq hq_iv with
      ⟨tq, hq_on, _, _, rfl⟩ | ⟨_, dq, hq_u, hdq_lt, _, rfl⟩ | ⟨_, dq, _, _, hdq0, rfl⟩
    · left
      have hqu : EndDist q u tq := by
        cases q with
        | vertex _ => simp [isEdgeOn] at hq_on
        | edge a b _ _ t2 _ _ =>
          dsimp [isEdgeOn] at hq_on
          by_cases h2 : a = u ∧ b = v <;> simp [h2] at hq_on
          subst hq_on; exact Or.inl ⟨h2.1, rfl⟩
      have hpu := (ballEndDist_spec hp_u).1
      have hge := (ptDistGe_symm G p q hpq).2 u u 0 tq dp (HasDistLe.refl u 0) hqu hpu
      exact RatQ.le_trans (RatQ.sub_le_sub_of_add_le_zero hge) (RatQ.right_le_max _ _)
    · exfalso
      have hpu := (ballEndDist_spec hp_u).1
      have hqu := (ballEndDist_spec hq_u).1
      have hge := hpq.2 u u 0 dp dq (HasDistLe.refl u 0) hpu hqu
      have hle := RatQ.le_trans hge (RatQ.add_le_add (RatQ.le_refl dp) (RatQ.zero_add_le dq))
      have hlt_r := RatQ.lt_trans (RatQ.add_lt_add_right hdp_lt) (RatQ.add_lt_add_left hdq_lt)
      exact RatQ.not_le_of_lt hlt_r hle
    · left
      have h1 : r.sub dp ≤ r := RatQ.sub_le_self r hdp0
      have h2 : r ≤ RatQ.one.sub r :=
        (RatQ.add_le_of_le_sub r r RatQ.one).mp
          (RatQ.le_trans (RatQ.add_le_add hrh hrh) RatQ.add_half_half_le_one)
      have h3 : RatQ.one.sub r ≤ RatQ.one.sub (r.sub dq) :=
        RatQ.sub_mono_right (RatQ.sub_le_self r hdq0)
      exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

private theorem ballOnEdgeIntv_disj {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (hrh : r ≤ RatQ.half)
    {p q : BallPos G} {u v : Fin n} (hlt : u.val < v.val)
    (hpq : PtDistGe G p q (r.add r)) {ip iq : RatQ × RatQ}
    (hp_iv : ballOnEdgeIntv r p u v = some ip)
    (hq_iv : ballOnEdgeIntv r q u v = some iq) :
    ip.2 ≤ iq.1 ∨ iq.2 ≤ ip.1 := by
  rcases ballOnEdgeIntv_cases r p u v hlt ip hp_iv with
    ⟨tp, hp_on, ht0, ht1, rfl⟩ | ⟨hp_no, dp, hp_u, hdp_lt, hdp0, rfl⟩ | ⟨_, dp, hp_v, hdp_lt, hdp0, rfl⟩
  · exact ballOnEdgeIntv_disj_aux hrh hlt hpq hp_iv hq_iv (Or.inl ⟨tp, hp_on, ht0, ht1, rfl⟩)
  · exact ballOnEdgeIntv_disj_aux hrh hlt hpq hp_iv hq_iv (Or.inr ⟨hp_no, dp, hp_u, hdp_lt, hdp0, rfl⟩)
  · rcases ballOnEdgeIntv_cases r q u v hlt iq hq_iv with
      ⟨tq, hq_on, ht0q, ht1q, rfl⟩ | ⟨hq_no, dq, hq_u, hdq_lt, hdq0, rfl⟩ | ⟨_, dq, hq_v, hdq_lt, _, rfl⟩
    · exact (ballOnEdgeIntv_disj_aux hrh hlt (ptDistGe_symm G p q hpq) hq_iv hp_iv
        (Or.inl ⟨tq, hq_on, ht0q, ht1q, rfl⟩)).symm
    · exact (ballOnEdgeIntv_disj_aux hrh hlt (ptDistGe_symm G p q hpq) hq_iv hp_iv
        (Or.inr ⟨hq_no, dq, hq_u, hdq_lt, hdq0, rfl⟩)).symm
    · exfalso
      have hpv := (ballEndDist_spec hp_v).1
      have hqv := (ballEndDist_spec hq_v).1
      have hge := hpq.2 v v 0 dp dq (HasDistLe.refl v 0) hpv hqv
      have hle := RatQ.le_trans hge (RatQ.add_le_add (RatQ.le_refl dp) (RatQ.zero_add_le dq))
      have hlt_r := RatQ.lt_trans (RatQ.add_lt_add_right hdp_lt) (RatQ.add_lt_add_left hdq_lt)
      exact RatQ.not_le_of_lt hlt_r hle

private theorem optLen_ballOnEdgeIntv_nonneg {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (hr0 : RatQ.zero < r) (hrh : r ≤ RatQ.half)
    (p : BallPos G) (u v : Fin n) (hlt : u.val < v.val) :
    RatQ.zero ≤ optLen (ballOnEdgeIntv r p u v) := by
  cases h : ballOnEdgeIntv r p u v with
  | none => dsimp [optLen]; exact RatQ.le_refl RatQ.zero
  | some iv =>
    dsimp [optLen]
    exact RatQ.zero_le_sub_of_le (RatQ.le_of_lt (ballOnEdgeIntv_bounds hr0 hrh p u v hlt iv h).2.1)

private theorem deg_ge_two_exists_ne {n : Nat} (G : SimpleGraph n) (w b : Fin n)
    (hdeg : 2 ≤ deg G w) : ∃ z : Fin n, z ≠ b ∧ G.adj w z = true := by
  have h1 : 1 ≤ (List.finRange n).countP (fun u => decide (u ≠ b) && G.adj w u) := by
    have hsplit : (List.finRange n).countP (fun u => G.adj w u) ≤
        (List.finRange n).countP (fun u => decide (u ≠ b) && G.adj w u) +
        (List.finRange n).countP (fun u => decide (u = b) && G.adj w u) := by
      have h_or : (List.finRange n).countP (fun u => G.adj w u) ≤
          (List.finRange n).countP (fun u => (decide (u ≠ b) && G.adj w u) || (decide (u = b) && G.adj w u)) := by
        apply countP_mono; intro u hu
        by_cases hub : u = b
        · subst hub; simp [hu]
        · simp [hub, hu]
      exact Nat.le_trans h_or (countP_or_le _ _ (List.finRange n))
    have hle1 : (List.finRange n).countP (fun u => decide (u = b) && G.adj w u) ≤ 1 := by
      apply countP_unique_le_one _ _ (List.nodup_finRange n)
      intro u1 u2 _ _ h1 h2
      have hb1 := decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).1
      have hb2 := decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).1
      exact hb1.trans hb2.symm
    dsimp [deg] at hdeg; omega
  rcases exists_mem_of_countP_pos h1 with ⟨z, _, hz⟩
  rcases Bool.and_eq_true_iff.mp hz with ⟨hz_ne, hz_adj⟩
  exact ⟨z, decide_eq_true_iff.mp hz_ne, hz_adj⟩

private theorem adj_to_edgeList_pair {n : Nat} (G : SimpleGraph n) {w z : Fin n}
    (hadj : G.adj w z = true) :
    ∃ e ∈ edgeList G, (e = (w, z) ∧ w.val < z.val) ∨ (e = (z, w) ∧ z.val < w.val) := by
  have hne : w ≠ z := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
  rcases Nat.lt_trichotomy w.val z.val with hlt | heq | hgt
  · exact ⟨(w, z), (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩, Or.inl ⟨rfl, hlt⟩⟩
  · exact absurd (Fin.ext heq) hne
  · exact ⟨(z, w), (mem_edgeList_iff G _).mpr ⟨hgt, G.symm w z ▸ hadj⟩, Or.inr ⟨rfl, hgt⟩⟩

private theorem RatQ.le_sub_zero (a : RatQ) : a ≤ a.sub RatQ.zero := by
  rw [RatQ.le_iff]; dsimp [RatQ.sub, RatQ.add, RatQ.neg, RatQ.zero, RatQ.ofInt]; push_cast
  simp

private theorem RatQ.le_one_sub_one_sub (a : RatQ) : a ≤ RatQ.one.sub (RatQ.one.sub a) :=
  RatQ.le_congr_right (RatQ.eq_symm (RatQ.sub_one_sub_one_eq a)) (RatQ.le_refl a)

private theorem vertex_ballOnEdgeIntv_len {n : Nat} (G : SimpleGraph n) {r : RatQ}
    (hr0 : RatQ.zero < r)
    (w : Fin n) (e : Fin n × Fin n) (he : e ∈ edgeList G) (hw : e.1 = w ∨ e.2 = w) :
    r ≤ optLen (@ballOnEdgeIntv n G r (BallPos.vertex w) e.1 e.2) := by
  have hlt := ((mem_edgeList_iff G e).mp he).1
  have hne : e.1 ≠ e.2 := fun h => Nat.lt_irrefl e.1.val (h ▸ hlt)
  rcases hw with rfl | rfl
  · have h_on : @isEdgeOn n G (BallPos.vertex e.1) e.1 e.2 = none := rfl
    have h_u : @ballEndDist n G (BallPos.vertex e.1) e.1 = some RatQ.zero := by simp [ballEndDist]
    have hltb : RatQ.ltb RatQ.zero r = true := RatQ.ltb_iff.mpr hr0
    have hiv : @ballOnEdgeIntv n G r (BallPos.vertex e.1) e.1 e.2 = some (RatQ.zero, r.sub RatQ.zero) := by
      simp [ballOnEdgeIntv, h_on, h_u, hltb]
    rw [hiv]; dsimp [optLen]
    exact RatQ.le_trans (RatQ.le_sub_zero r) (RatQ.le_sub_zero _)
  · have h_on : @isEdgeOn n G (BallPos.vertex e.2) e.1 e.2 = none := rfl
    have h_u : @ballEndDist n G (BallPos.vertex e.2) e.1 = none := by simp [ballEndDist, hne.symm]
    have h_v : @ballEndDist n G (BallPos.vertex e.2) e.2 = some RatQ.zero := by simp [ballEndDist]
    have hltb : RatQ.ltb RatQ.zero r = true := RatQ.ltb_iff.mpr hr0
    have hiv : @ballOnEdgeIntv n G r (BallPos.vertex e.2) e.1 e.2 =
        some (RatQ.one.sub (r.sub RatQ.zero), RatQ.one) := by
      simp [ballOnEdgeIntv, h_on, h_u, h_v, hltb]
    rw [hiv]; dsimp [optLen]
    exact RatQ.le_trans (RatQ.le_sub_zero r) (RatQ.le_one_sub_one_sub (r.sub RatQ.zero))

private theorem RatQ.two_r_le_sub_diff (t r : RatQ) : r.add r ≤ (t.add r).sub (t.sub r) := by
  have h1 : ((t.sub r).add r).add r ≤ t.add r :=
    RatQ.add_le_add (RatQ.sub_add_cancel_le r t) (RatQ.le_refl r)
  have h2 : (r.add r).add (t.sub r) ≤ ((t.sub r).add r).add r :=
    RatQ.le_trans (RatQ.add_comm_le (r.add r) (t.sub r)) (RatQ.add_assoc_symm_le (t.sub r) r r)
  exact (RatQ.add_le_of_le_sub (r.add r) (t.sub r) (t.add r)).mp (RatQ.le_trans h2 h1)

private theorem RatQ.two_r_le_add_sub (t r : RatQ) : r.add r ≤ (t.add r).add (r.sub t) := by
  have h2 : r ≤ (r.sub t).add t := RatQ.le_sub_add t r
  have h3 : r.add r ≤ ((r.sub t).add t).add r := RatQ.add_le_add h2 (RatQ.le_refl r)
  have h4 : ((r.sub t).add t).add r ≤ (r.sub t).add (t.add r) := RatQ.add_assoc_le (r.sub t) t r
  exact RatQ.le_trans h3 (RatQ.le_trans h4 (RatQ.add_comm_le (r.sub t) (t.add r)))

private theorem RatQ.two_r_le_one_sub_sub (t r : RatQ) :
    r.add r ≤ (RatQ.one.sub (t.sub r)).add (r.sub (RatQ.one.sub t)) := by
  have h2 : (t.sub r).add r ≤ t := RatQ.sub_add_cancel_le r t
  have h3 : r.add (RatQ.one.sub t) ≤ RatQ.one.sub (t.sub r) := by
    have ha : (r.add (RatQ.one.sub t)).add (t.sub r) ≤ (RatQ.one.sub t).add ((t.sub r).add r) :=
      RatQ.le_trans (RatQ.add_comm_le (r.add (RatQ.one.sub t)) (t.sub r))
        (RatQ.le_trans (RatQ.add_assoc_symm_le (t.sub r) r (RatQ.one.sub t))
          (RatQ.add_comm_le ((t.sub r).add r) (RatQ.one.sub t)))
    have hb : (RatQ.one.sub t).add ((t.sub r).add r) ≤ (RatQ.one.sub t).add t :=
      RatQ.add_le_add (RatQ.le_refl _) h2
    have hc : (RatQ.one.sub t).add t ≤ RatQ.one := RatQ.sub_add_cancel_le t RatQ.one
    exact (RatQ.add_le_of_le_sub (r.add (RatQ.one.sub t)) (t.sub r) RatQ.one).mp
      (RatQ.le_trans ha (RatQ.le_trans hb hc))
  exact RatQ.le_trans (RatQ.two_r_le_add_sub (RatQ.one.sub t) r)
    (RatQ.add_le_add (RatQ.le_trans (RatQ.add_comm_le _ _) h3) (RatQ.le_refl _))

private theorem edge_adj_ballOnEdgeIntv_len {n : Nat} {G : SimpleGraph n} {r : RatQ}
    (a b : Fin n) (hadj : G.adj a b = true) (hlt : a.val < b.val)
    (t : RatQ) (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one)
    (w : Fin n) (hw : w = a ∨ w = b)
    (z : Fin n) (hz_ne : (w = a → z ≠ b) ∧ (w = b → z ≠ a)) (hadj_z : G.adj w z = true) :
    ∃ e ∈ edgeList G, e ≠ (a, b) ∧
      (∀ (d : RatQ), d = (if w = a then t else RatQ.one.sub t) →
        d < r → r.sub d ≤ optLen (ballOnEdgeIntv r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2)) := by
  let p := BallPos.edge a b hadj hlt t ht0 ht1
  rcases adj_to_edgeList_pair G hadj_z with ⟨e, he, hce⟩
  have hne_e : e ≠ (a, b) := by
    intro h
    rw [h] at hce
    rcases hw with rfl | rfl
    · rcases hce with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv2 := congrArg (fun p : Fin n × Fin n => p.2.val) h1
        exact absurd (Fin.ext (by dsimp at hv2; omega)) (hz_ne.1 rfl)
      · have hv1 := congrArg (fun p : Fin n × Fin n => p.1.val) h1
        have hv2 := congrArg (fun p : Fin n × Fin n => p.2.val) h1
        dsimp at hv1 hv2; omega
    · rcases hce with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv1 := congrArg (fun p : Fin n × Fin n => p.1.val) h1
        have hv2 := congrArg (fun p : Fin n × Fin n => p.2.val) h1
        dsimp at hv1 hv2; omega
      · have hv1 := congrArg (fun p : Fin n × Fin n => p.1.val) h1
        exact absurd (Fin.ext (by dsimp at hv1; omega)) (hz_ne.2 rfl)
  have h_on_none : isEdgeOn p e.1 e.2 = none := by
    dsimp [isEdgeOn, p]
    by_cases h1 : a = e.1 ∧ b = e.2
    · exact absurd (Prod.ext h1.1.symm h1.2.symm) hne_e
    · simp [h1]
  refine ⟨e, he, hne_e, ?_⟩
  intro d hd hdr
  have hlt_e := ((mem_edgeList_iff G e).mp he).1
  have hne_end : e.1 ≠ e.2 := fun h => Nat.lt_irrefl e.1.val (h ▸ hlt_e)
  have hltb : RatQ.ltb d r = true := RatQ.ltb_iff.mpr hdr
  have hdist_w : ballEndDist p w = some d := by
    subst hd
    rcases hw with rfl | rfl
    · simp [p, ballEndDist_edge_of_fst]
    · have hne_ab : a ≠ w := fun h => Nat.lt_irrefl a.val (h ▸ hlt)
      simp [p, hne_ab.symm, ballEndDist_edge_of_snd]
  have hwe : e.1 = w ∨ e.2 = w := by rcases hce with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  rcases hwe with rfl | rfl
  · have hiv : ballOnEdgeIntv r p e.1 e.2 = some (RatQ.zero, r.sub d) := by
      simp [ballOnEdgeIntv, h_on_none, hdist_w, hltb]
    rw [hiv]; dsimp [optLen]; exact RatQ.le_sub_zero _
  · have h_e1_none : ballEndDist p e.1 = none := by
      -- Since e = (e.1, e.2), e ≠ (a, b), and a < b, e.1 < e.2 = w:
      -- e.1 cannot equal a or b because if e.1 = a and e.2 = b then e = (a, b), contradiction!
      -- Wait: what if w = a and e.1 = b? Impossible if e.1 < e.2 = a < b!
      -- What if w = b and e.1 = a? Impossible since e ≠ (a, b)!
      rcases hw with rfl | rfl
      · have he1_lt : e.1.val < e.2.val := hlt_e
        have hne1 : e.1 ≠ b := fun h => by
          have hv : e.1.val = b.val := congrArg Fin.val h
          omega
        have hne2 : e.1 ≠ e.2 := hne_end
        simp [p, ballEndDist, hne2.symm, hne1.symm]
      · have hne_a : e.1 ≠ a := fun h => hne_e (Prod.ext h rfl)
        have hne_b : e.1 ≠ e.2 := hne_end
        simp [p, ballEndDist, hne_a.symm, hne_b.symm]
    have hiv : ballOnEdgeIntv r p e.1 e.2 = some (RatQ.one.sub (r.sub d), RatQ.one) := by
      simp [ballOnEdgeIntv, h_on_none, h_e1_none, hdist_w, hltb]
    rw [hiv]; dsimp [optLen]
    exact RatQ.le_one_sub_one_sub (r.sub d)

private theorem RatQ.le_min_iff {x a b : RatQ} : x ≤ RatQ.min a b ↔ x ≤ a ∧ x ≤ b := by
  dsimp [RatQ.min]; split
  · next h => exact ⟨fun hxa => ⟨hxa, RatQ.le_trans hxa (RatQ.le_iff.mpr h)⟩, fun h' => h'.1⟩
  · next h =>
    have hba : b ≤ a := RatQ.le_iff.mpr (by omega)
    exact ⟨fun hxb => ⟨RatQ.le_trans hxb hba, hxb⟩, fun h' => h'.2⟩

private theorem ball_sum_ge_two_r_vtx {n : Nat} (G : SimpleGraph n)
    (hdeg : ∀ v : Fin n, 2 ≤ deg G v) {r : RatQ} (hr0 : RatQ.zero < r) (hrh : r ≤ RatQ.half)
    (w : Fin n) :
    r.add r ≤ sumRat ((edgeList G).map (fun e => optLen (@ballOnEdgeIntv n G r (BallPos.vertex w) e.1 e.2))) := by
  have hnn : ∀ e ∈ edgeList G, RatQ.zero ≤ optLen (@ballOnEdgeIntv n G r (BallPos.vertex w) e.1 e.2) :=
    fun e he => optLen_ballOnEdgeIntv_nonneg hr0 hrh _ e.1 e.2 ((mem_edgeList_iff G e).mp he).1
  rcases deg_ge_two_exists_ne G w w (hdeg w) with ⟨z₁, _, hadj1⟩
  rcases deg_ge_two_exists_ne G w z₁ (hdeg w) with ⟨z₂, hne12, hadj2⟩
  rcases adj_to_edgeList_pair G hadj1 with ⟨e₁, he₁, hc₁⟩
  rcases adj_to_edgeList_pair G hadj2 with ⟨e₂, he₂, hc₂⟩
  have hw_ne1 : w ≠ z₁ := fun h => by rw [← h, G.irrefl] at hadj1; cases hadj1
  have he12 : e₁ ≠ e₂ := by
    intro h; subst h
    rcases hc₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hc₂ with ⟨h2, _⟩ | ⟨h2, _⟩
    · have heq := h1.symm.trans h2
      exact hne12 (congrArg Prod.snd heq).symm
    · have heq := h1.symm.trans h2
      have hwz : w = z₁ := congrArg Prod.snd heq |>.symm
      exact hw_ne1 hwz
    · have heq := h1.symm.trans h2
      exact hw_ne1 (congrArg Prod.fst heq).symm
    · have heq := h1.symm.trans h2
      exact hne12 (congrArg Prod.fst heq).symm
  have hw1 : e₁.1 = w ∨ e₁.2 = w := by rcases hc₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hw2 : e₂.1 = w ∨ e₂.2 = w := by rcases hc₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  exact RatQ.le_trans (RatQ.add_le_add (vertex_ballOnEdgeIntv_len G hr0 w e₁ he₁ hw1)
    (vertex_ballOnEdgeIntv_len G hr0 w e₂ he₂ hw2))
    (le_sumRat_two_mem (nodup_edgeList G) _ hnn he₁ he₂ he12)

private theorem ball_sum_ge_two_r_edge_hi {n : Nat} (G : SimpleGraph n)
    (hdeg : ∀ v : Fin n, 2 ≤ deg G v) {r : RatQ} (hr0 : RatQ.zero < r) (hrh : r ≤ RatQ.half)
    (a b : Fin n) (hadj : G.adj a b = true) (hlt : a.val < b.val)
    (t : RatQ) (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) (h1rt : RatQ.one.sub r < t) :
    r.add r ≤ sumRat ((edgeList G).map (fun e =>
      optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2))) := by
  have hnn : ∀ e ∈ edgeList G,
      RatQ.zero ≤ optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2) :=
    fun e he => optLen_ballOnEdgeIntv_nonneg hr0 hrh _ e.1 e.2 ((mem_edgeList_iff G e).mp he).1
  have heab : (a, b) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩
  have hon : isEdgeOn (BallPos.edge a b hadj hlt t ht0 ht1) a b = some t := by
    dsimp [isEdgeOn]; simp only [true_and, ↓reduceIte]
  have hiv_ab : @ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) a b =
      some (RatQ.max RatQ.zero (t.sub r), RatQ.min RatQ.one (t.add r)) := by
    dsimp [ballOnEdgeIntv]; rw [hon]
  have hab_len : (RatQ.min RatQ.one (t.add r)).sub (RatQ.max RatQ.zero (t.sub r)) ≤
      optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) a b) := by
    rw [hiv_ab]; dsimp [optLen]; exact RatQ.le_refl _
  have h_onelt : RatQ.one < t.add r :=
    RatQ.lt_of_le_of_lt (RatQ.le_sub_add r RatQ.one) (RatQ.add_lt_add_right h1rt)
  have hsub_lt : RatQ.one.sub t < r :=
    RatQ.sub_lt_iff_lt_add.mpr (RatQ.lt_congr_right (RatQ.add_comm_eq t r) h_onelt)
  have hr_le_one_sub_r : r ≤ RatQ.one.sub r :=
    (RatQ.add_le_of_le_sub r r RatQ.one).mp
      (RatQ.le_trans (RatQ.add_le_add hrh hrh) RatQ.add_half_half_le_one)
  have hlo : RatQ.max RatQ.zero (t.sub r) ≤ t.sub r :=
    RatQ.max_le_iff.mpr ⟨RatQ.zero_le_sub_of_le (RatQ.le_trans hr_le_one_sub_r (RatQ.le_of_lt h1rt)), RatQ.le_refl _⟩
  have hhi : RatQ.one ≤ RatQ.min RatQ.one (t.add r) :=
    RatQ.le_min_iff.mpr ⟨RatQ.le_refl _, RatQ.le_of_lt h_onelt⟩
  have heab_len : RatQ.one.sub (t.sub r) ≤
      optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) a b) :=
    RatQ.le_trans (RatQ.sub_le_sub_of_le_of_le hlo hhi) hab_len
  rcases deg_ge_two_exists_ne G b a (hdeg b) with ⟨z, hz_ne, hadj_z⟩
  rcases edge_adj_ballOnEdgeIntv_len a b hadj hlt t ht0 ht1 b (Or.inr rfl) z
    ⟨fun h => absurd h (fun h' => Nat.lt_irrefl a.val (h' ▸ hlt)), fun _ => hz_ne⟩
    hadj_z with ⟨e₂, he₂, hne_e, he2_len⟩
  have hba_ne : b ≠ a := fun h => Nat.lt_irrefl a.val (h ▸ hlt)
  have he2_eq : RatQ.one.sub t = (if b = a then t else RatQ.one.sub t) := by
    simp only [hba_ne, ↓reduceIte]
  have he2_r := he2_len (RatQ.one.sub t) he2_eq hsub_lt
  have hsum2 : (RatQ.one.sub (t.sub r)).add (r.sub (RatQ.one.sub t)) ≤
      (optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) (a, b).1 (a, b).2)).add
      (optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e₂.1 e₂.2)) :=
    RatQ.add_le_add heab_len he2_r
  have hsum_mem := le_sumRat_two_mem (nodup_edgeList G)
    (fun e => optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2))
    hnn heab he₂ hne_e.symm
  exact RatQ.le_trans (RatQ.two_r_le_one_sub_sub t r) (RatQ.le_trans hsum2 hsum_mem)

private theorem ball_sum_ge_two_r_edge_lo {n : Nat} (G : SimpleGraph n)
    (hdeg : ∀ v : Fin n, 2 ≤ deg G v) {r : RatQ} (hr0 : RatQ.zero < r) (hrh : r ≤ RatQ.half)
    (a b : Fin n) (hadj : G.adj a b = true) (hlt : a.val < b.val)
    (t : RatQ) (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) (htr : t < r) :
    r.add r ≤ sumRat ((edgeList G).map (fun e =>
      optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2))) := by
  have hnn : ∀ e ∈ edgeList G,
      RatQ.zero ≤ optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2) :=
    fun e he => optLen_ballOnEdgeIntv_nonneg hr0 hrh _ e.1 e.2 ((mem_edgeList_iff G e).mp he).1
  have heab : (a, b) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩
  have hon : isEdgeOn (BallPos.edge a b hadj hlt t ht0 ht1) a b = some t := by
    dsimp [isEdgeOn]; simp only [true_and, ↓reduceIte]
  have hiv_ab : @ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) a b =
      some (RatQ.max RatQ.zero (t.sub r), RatQ.min RatQ.one (t.add r)) := by
    dsimp [ballOnEdgeIntv]; rw [hon]
  have hab_len : (RatQ.min RatQ.one (t.add r)).sub (RatQ.max RatQ.zero (t.sub r)) ≤
      optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) a b) := by
    rw [hiv_ab]; dsimp [optLen]; exact RatQ.le_refl _
  rcases deg_ge_two_exists_ne G a b (hdeg a) with ⟨z, hz_ne, hadj_z⟩
  rcases edge_adj_ballOnEdgeIntv_len a b hadj hlt t ht0 ht1 a (Or.inl rfl) z
    ⟨fun _ => hz_ne, fun h => absurd h.symm (fun h' => Nat.lt_irrefl a.val (h' ▸ hlt))⟩
    hadj_z with ⟨e₂, he₂, hne_e, he2_len⟩
  have hlo : RatQ.max RatQ.zero (t.sub r) ≤ RatQ.zero :=
    RatQ.max_le_iff.mpr ⟨RatQ.le_refl _, RatQ.sub_le_zero_of_le (RatQ.le_of_lt htr)⟩
  have hhi : t.add r ≤ RatQ.min RatQ.one (t.add r) := by
    have hle1 : t.add r ≤ RatQ.one := RatQ.le_trans
      (RatQ.add_le_add (RatQ.le_of_lt htr) (RatQ.le_refl r))
      (RatQ.le_trans (RatQ.add_le_add hrh hrh) RatQ.add_half_half_le_one)
    exact RatQ.le_min_iff.mpr ⟨hle1, RatQ.le_refl _⟩
  have heab_len : t.add r ≤
      optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) a b) :=
    RatQ.le_trans (RatQ.le_sub_zero _)
      (RatQ.le_trans (RatQ.sub_le_sub_of_le_of_le hlo hhi) hab_len)
  have he2_eq : t = (if a = a then t else RatQ.one.sub t) := by simp only [↓reduceIte]
  have he2_r := he2_len t he2_eq htr
  have hsum2 : (t.add r).add (r.sub t) ≤
      (optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) (a, b).1 (a, b).2)).add
      (optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e₂.1 e₂.2)) :=
    RatQ.add_le_add heab_len he2_r
  have hsum_mem := le_sumRat_two_mem (nodup_edgeList G)
    (fun e => optLen (@ballOnEdgeIntv n G r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2))
    hnn heab he₂ hne_e.symm
  exact RatQ.le_trans (RatQ.two_r_le_add_sub t r) (RatQ.le_trans hsum2 hsum_mem)

private theorem ball_sum_ge_two_r {n : Nat} (G : SimpleGraph n)
    (hdeg : ∀ v : Fin n, 2 ≤ deg G v) {r : RatQ} (hr0 : RatQ.zero < r) (hrh : r ≤ RatQ.half)
    (p : BallPos G) :
    r.add r ≤ sumRat ((edgeList G).map (fun e => optLen (ballOnEdgeIntv r p e.1 e.2))) := by
  cases p with
  | vertex w => exact ball_sum_ge_two_r_vtx G hdeg hr0 hrh w
  | edge a b hadj hlt t ht0 ht1 =>
    rcases RatQ.le_or_lt r t with hrt | htr
    · rcases RatQ.le_or_lt t (RatQ.one.sub r) with htr1 | h1rt
      · have hnn : ∀ e ∈ edgeList G, RatQ.zero ≤ optLen (ballOnEdgeIntv r (BallPos.edge a b hadj hlt t ht0 ht1) e.1 e.2) :=
          fun e he => optLen_ballOnEdgeIntv_nonneg hr0 hrh _ e.1 e.2 ((mem_edgeList_iff G e).mp he).1
        have heab : (a, b) ∈ edgeList G := (mem_edgeList_iff G _).mpr ⟨hlt, hadj⟩
        have hon : isEdgeOn (BallPos.edge a b hadj hlt t ht0 ht1) a b = some t := by simp [isEdgeOn]
        have hiv_ab : ballOnEdgeIntv r (BallPos.edge a b hadj hlt t ht0 ht1) a b =
            some (RatQ.max RatQ.zero (t.sub r), RatQ.min RatQ.one (t.add r)) := by
          simp [ballOnEdgeIntv, hon]
        have hab_len : (RatQ.min RatQ.one (t.add r)).sub (RatQ.max RatQ.zero (t.sub r)) ≤
            optLen (ballOnEdgeIntv r (BallPos.edge a b hadj hlt t ht0 ht1) a b) := by rw [hiv_ab]; exact RatQ.le_refl _
        have hlo : RatQ.max RatQ.zero (t.sub r) ≤ t.sub r :=
          RatQ.max_le_iff.mpr ⟨RatQ.zero_le_sub_of_le hrt, RatQ.le_refl _⟩
        have hhi : t.add r ≤ RatQ.min RatQ.one (t.add r) :=
          RatQ.le_min_iff.mpr ⟨(RatQ.add_le_of_le_sub t r RatQ.one).mpr htr1, RatQ.le_refl _⟩
        exact RatQ.le_trans (RatQ.two_r_le_sub_diff t r)
          (RatQ.le_trans (RatQ.sub_le_sub_of_le_of_le hlo hhi)
            (RatQ.le_trans hab_len (le_sumRat_one_mem _ hnn heab)))
      · exact ball_sum_ge_two_r_edge_hi G hdeg hr0 hrh a b hadj hlt t ht0 ht1 h1rt
    · exact ball_sum_ge_two_r_edge_lo G hdeg hr0 hrh a b hadj hlt t ht0 ht1 htr

private theorem ratMulNat_small_r_le_iff (a b k : Nat) (hk : 1 ≤ k) :
    ratMulNat a ((RatQ.mkQ 1 (2 * k)).add (RatQ.mkQ 1 (2 * k))) ≤ RatQ.ofInt ↑b → a ≤ b * k := by
  intro h
  rw [RatQ.le_iff] at h
  dsimp [ratMulNat, RatQ.add, RatQ.mkQ, RatQ.ofInt] at h; push_cast at h
  have hsum : 1 * (2 * (k : Int)) + 1 * (2 * (k : Int)) = 4 * (k : Int) := by omega
  rw [hsum] at h
  have h1 : (a : Int) * (4 * (k : Int)) * 1 = 4 * (k : Int) * (a : Int) := by ac_rfl
  have h2 : (b : Int) * (2 * (k : Int) * (2 * (k : Int))) = 4 * (k : Int) * ((b * k : Nat) : Int) := by
    push_cast; ac_rfl
  rw [h1, h2] at h
  have hk_pos : (0 : Int) < 4 * (k : Int) := by omega
  have h3 := Int.le_of_mul_le_mul_left h hk_pos
  omega

/-- **Theorem (§3.2.1 Small-`r` Independence Upper Bound)**:
    If every vertex has degree at least `2`, then `α_{1/(2k)}(Γ(G)) ≤ k * |E(G)|`. -/
theorem small_r_indep_upper_bound {n k : Nat} (G : SimpleGraph n)
    (hdeg : ∀ v : Fin n, 2 ≤ deg G v) (hk : 1 ≤ k)
    (S : List (BallPos G)) (hS : IsRIndepSet G (RatQ.mkQ 1 (2 * k)) S) :
    S.length ≤ k * (edgeList G).length := by
  let r := RatQ.mkQ 1 (2 * k)
  have hr0 : RatQ.zero < r := by
    rw [RatQ.lt_iff]; dsimp [r, RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
  have hrh : r ≤ RatQ.half := by
    rw [RatQ.le_iff]; dsimp [r, RatQ.half, RatQ.mkQ]; push_cast; omega
  have h1 : ratMulNat S.length (r.add r) ≤
      sumRat (S.map (fun p => sumRat ((edgeList G).map (fun e => optLen (ballOnEdgeIntv r p e.1 e.2))))) :=
    RatQ.le_trans (le_sumRat_const S (r.add r))
      (sumRat_mono S (fun p _ => ball_sum_ge_two_r G hdeg hr0 hrh p))
  have h2 : sumRat (S.map (fun p => sumRat ((edgeList G).map (fun e => optLen (ballOnEdgeIntv r p e.1 e.2))))) ≤
      sumRat ((edgeList G).map (fun e => sumRat (S.map (fun p => optLen (ballOnEdgeIntv r p e.1 e.2))))) :=
    sumRat_swap S (edgeList G) (fun p e => optLen (ballOnEdgeIntv r p e.1 e.2))
  have hedge : ∀ e ∈ edgeList G,
      sumRat (S.map (fun p => optLen (ballOnEdgeIntv r p e.1 e.2))) ≤ RatQ.one := by
    intro e he
    have hlt := ((mem_edgeList_iff G e).mp he).1
    let ivs := (S.map (fun p => ballOnEdgeIntv r p e.1 e.2)).filterMap id
    have hlen : sumRat (S.map (fun p => optLen (ballOnEdgeIntv r p e.1 e.2))) ≤ sumIntervalLen ivs := by
      have hm := sumRat_opt_le_sumIntervalLen (S.map (fun p => ballOnEdgeIntv r p e.1 e.2))
      rw [List.map_map] at hm
      exact hm
    have hbounds : ∀ iv ∈ ivs, RatQ.zero ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ RatQ.one := by
      intro iv hiv
      rcases List.mem_filterMap.mp hiv with ⟨o, ho, hid⟩
      rw [id_eq] at hid; subst hid
      rcases List.mem_map.mp ho with ⟨p, _, hp⟩
      exact ballOnEdgeIntv_bounds hr0 hrh p e.1 e.2 hlt iv hp
    have hdisj : ivs.Pairwise (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1) := by
      dsimp [ivs]
      have hpw_map : ∀ l : List (BallPos G),
          l.Pairwise (fun p q => PtDistGe G p q (r.add r)) →
          ((l.map (fun p => ballOnEdgeIntv r p e.1 e.2)).filterMap id).Pairwise
            (fun a b => a.2 ≤ b.1 ∨ b.2 ≤ a.1) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ih =>
          rcases List.pairwise_cons.mp hl with ⟨hp_ps, hps⟩
          cases hp_iv : ballOnEdgeIntv r p e.1 e.2 with
          | none =>
            simp only [List.map_cons, hp_iv, List.filterMap_cons, id_eq]
            exact ih hps
          | some iv =>
            simp only [List.map_cons, hp_iv, List.filterMap_cons, id_eq, List.pairwise_cons]
            refine ⟨?_, ih hps⟩
            intro iv' hiv'
            rcases List.mem_filterMap.mp hiv' with ⟨o', ho', hid'⟩
            rw [id_eq] at hid'; subst hid'
            rcases List.mem_map.mp ho' with ⟨q, hq_mem, hq_iv⟩
            exact ballOnEdgeIntv_disj hrh hlt (hp_ps q hq_mem) hp_iv hq_iv
      exact hpw_map S hS.2
    have hsum_le := disjoint_intervals_sum_le ivs.length RatQ.zero RatQ.one RatQ.zero_le_one
      ivs (Nat.le_refl _) hbounds hdisj
    exact RatQ.le_trans hlen (RatQ.le_trans hsum_le (RatQ.le_sub_zero RatQ.one))
  have h3 : sumRat ((edgeList G).map (fun e => sumRat (S.map (fun p => optLen (ballOnEdgeIntv r p e.1 e.2))))) ≤
      RatQ.ofInt ↑(edgeList G).length := by
    have ha : sumRat ((edgeList G).map (fun e => sumRat (S.map (fun p => optLen (ballOnEdgeIntv r p e.1 e.2))))) ≤
        sumRat ((edgeList G).map (fun _ => RatQ.one)) := sumRat_mono (edgeList G) hedge
    have hb := sumRat_const_le (edgeList G) RatQ.one
    have hc := (ratMulNat_ofInt (edgeList G).length 1).1
    simp only [Nat.mul_one] at hc
    exact RatQ.le_trans ha (RatQ.le_trans hb hc)
  have hfinal := ratMulNat_small_r_le_iff S.length (edgeList G).length k hk
    (RatQ.le_trans h1 (RatQ.le_trans h2 h3))
  rw [Nat.mul_comm]; exact hfinal

theorem deg_completeGraph (n : Nat) (v : Fin n) : deg (CompleteGraph n) v = n - 1 := by
  dsimp [deg, CompleteGraph]
  have hc := countP_complement (fun u : Fin n => decide (v = u)) (List.finRange n)
  rw [List.length_finRange] at hc
  have heq1 : (List.finRange n).countP (fun u => decide (v = u)) = 1 := by
    have hge : 1 ≤ (List.finRange n).countP (fun u => decide (v = u)) :=
      countP_pos_of_mem (List.mem_finRange v) (decide_eq_true rfl)
    have hle : (List.finRange n).countP (fun u => decide (v = u)) ≤ 1 := by
      apply countP_unique_le_one _ _ (List.nodup_finRange n)
      intro a b _ _ ha hb
      rw [decide_eq_true_iff] at ha hb; exact ha.symm.trans hb
    omega
  have hcong : (List.finRange n).countP (fun u => decide (v ≠ u)) =
      (List.finRange n).countP (fun u => !decide (v = u)) := by
    apply countP_congr_mem; intro u _; by_cases h : v = u <;> simp [h]
  rw [hcong]; omega

private theorem ordered_pairs_exact_count {n : Nat} :
    ∀ (vs : List (Fin n)) (l : List (Fin n × Fin n)),
      vs.Nodup → l.Nodup →
      (∀ e ∈ l, e.1.val < e.2.val ∧ e.1 ∈ vs ∧ e.2 ∈ vs) →
      (∀ u ∈ vs, ∀ v ∈ vs, u.val < v.val → (u, v) ∈ l) →
      2 * l.length = vs.length * (vs.length - 1)
  | [], l, _, _, hl, _ => by
      cases l with
      | nil => simp
      | cons e _ => exact absurd (hl e List.mem_cons_self).2.1 List.not_mem_nil
  | w :: ws, l, hnd_vs, hnd_l, hl, hcov => by
      rcases List.nodup_cons.mp hnd_vs with ⟨hw_not, hnd_ws⟩
      let isW : Fin n × Fin n → Bool := fun e => decide (e.1 = w ∨ e.2 = w)
      let lW := l.filter isW
      let lRest := l.filter (fun e => !isW e)
      have hsplit : lW.length + lRest.length = l.length := by
        rw [length_filter_eq_countP, length_filter_eq_countP]
        exact countP_complement isW l
      have hlRest : 2 * lRest.length = ws.length * (ws.length - 1) := by
        apply ordered_pairs_exact_count ws lRest hnd_ws (nodup_filter _ hnd_l)
        · intro e he
          rcases List.mem_filter.mp he with ⟨hel, hnot⟩
          have he_spec := hl e hel
          have hnot' : ¬ (e.1 = w ∨ e.2 = w) := by
            intro hor
            have h1 : decide (e.1 = w ∨ e.2 = w) = true := decide_eq_true hor
            have hf : (!decide (e.1 = w ∨ e.2 = w)) = false := by rw [h1]; rfl
            rw [hf] at hnot; cases hnot
          refine ⟨he_spec.1, ?_, ?_⟩
          · rcases List.mem_cons.mp he_spec.2.1 with h1 | hw'
            · exact absurd (Or.inl h1) hnot'
            · exact hw'
          · rcases List.mem_cons.mp he_spec.2.2 with h2 | hw'
            · exact absurd (Or.inr h2) hnot'
            · exact hw'
        · intro u hu v hv huv
          have hmem := hcov u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) huv
          apply List.mem_filter.mpr; refine ⟨hmem, ?_⟩
          have hnor : ¬ (u = w ∨ v = w) := by
            intro hor; rcases hor with rfl | rfl
            · exact hw_not hu
            · exact hw_not hv
          dsimp [isW]; rw [decide_eq_false hnor]; rfl
      let proj : Fin n × Fin n → Fin n := fun e => if e.1 = w then e.2 else e.1
      have hnd_map : (lW.map proj).Nodup := by
        apply nodup_map_of_injOn _ (nodup_filter _ hnd_l)
        intro e1 he1 e2 he2 hpeq
        rcases List.mem_filter.mp he1 with ⟨he1l, he1w⟩
        rcases List.mem_filter.mp he2 with ⟨he2l, he2w⟩
        have h1_lt := (hl e1 he1l).1
        have h2_lt := (hl e2 he2l).1
        rcases decide_eq_true_iff.mp he1w with h1a | h1b <;>
          rcases decide_eq_true_iff.mp he2w with h2a | h2b
        · dsimp [proj] at hpeq; simp [h1a, h2a] at hpeq
          exact Prod.ext (h1a.trans h2a.symm) hpeq
        · have hne2 : e2.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h2b] at h2_lt; exact h2_lt)
          dsimp [proj] at hpeq; simp [h1a, hne2] at hpeq
          exfalso
          have hgt : w.val < e1.2.val := h1a ▸ h1_lt
          have hlt2 : e2.1.val < w.val := h2b ▸ h2_lt
          rw [hpeq] at hgt; exact Nat.lt_asymm hgt hlt2
        · have hne1 : e1.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h1b] at h1_lt; exact h1_lt)
          dsimp [proj] at hpeq; simp [hne1, h2a] at hpeq
          exfalso
          have hlt1 : e1.1.val < w.val := h1b ▸ h1_lt
          have hgt2 : w.val < e2.2.val := h2a ▸ h2_lt
          rw [hpeq] at hlt1; exact Nat.lt_asymm hlt1 hgt2
        · have hne1 : e1.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h1b] at h1_lt; exact h1_lt)
          have hne2 : e2.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h2b] at h2_lt; exact h2_lt)
          dsimp [proj] at hpeq; simp [hne1, hne2] at hpeq
          exact Prod.ext hpeq (h1b.trans h2b.symm)
      have hlW_le : lW.length ≤ ws.length := by
        rw [← List.length_map proj]
        apply length_le_of_subset_nodup hnd_map
        intro z hz
        rcases List.mem_map.mp hz with ⟨e, he, rfl⟩
        rcases List.mem_filter.mp he with ⟨hel, hew⟩
        have he_spec := hl e hel
        rcases decide_eq_true_iff.mp hew with h1a | h1b
        · dsimp [proj]; simp [h1a]
          rcases List.mem_cons.mp he_spec.2.2 with heq | hmem
          · exfalso; have hlt := he_spec.1; rw [h1a, heq] at hlt; exact Nat.lt_irrefl _ hlt
          · exact hmem
        · have hne : e.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h1b] at he_spec; exact he_spec.1)
          dsimp [proj]; simp [hne]
          rcases List.mem_cons.mp he_spec.2.1 with heq | hmem
          · exact absurd heq hne
          · exact hmem
      have hws_le : ws.length ≤ lW.length := by
        rw [← List.length_map proj]
        apply length_le_of_subset_nodup hnd_ws
        intro z hz
        have hne : z ≠ w := fun h => hw_not (h ▸ hz)
        rcases Nat.lt_trichotomy w.val z.val with hlt | heq | hgt
        · have hm := hcov w List.mem_cons_self z (List.mem_cons_of_mem _ hz) hlt
          have hmw : (w, z) ∈ lW := List.mem_filter.mpr ⟨hm, decide_eq_true (Or.inl rfl)⟩
          exact List.mem_map.mpr ⟨(w, z), hmw, by simp [proj]⟩
        · exact absurd (Fin.ext heq.symm) hne
        · have hm := hcov z (List.mem_cons_of_mem _ hz) w List.mem_cons_self hgt
          have hmw : (z, w) ∈ lW := List.mem_filter.mpr ⟨hm, decide_eq_true (Or.inr rfl)⟩
          exact List.mem_map.mpr ⟨(z, w), hmw, by simp [proj, hne]⟩
      have hlW_eq : lW.length = ws.length := Nat.le_antisymm hlW_le hws_le
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hmul : (ws.length + 1) * ws.length = 2 * ws.length + ws.length * (ws.length - 1) := by
        cases ws with
        | nil => simp
        | cons _ ts =>
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]; omega
      omega

theorem complete_edgeList_length (n : Nat) :
    2 * (edgeList (CompleteGraph n)).length = n * (n - 1) := by
  have h := ordered_pairs_exact_count (List.finRange n) (edgeList (CompleteGraph n))
    (List.nodup_finRange n) (nodup_edgeList (CompleteGraph n))
    (fun e he => ⟨((mem_edgeList_iff (CompleteGraph n) e).mp he).1,
      List.mem_finRange e.1, List.mem_finRange e.2⟩)
    (fun u _ v _ huv => (mem_edgeList_iff (CompleteGraph n) (u, v)).mpr
      ⟨huv, by
        by_cases heq : u = v
        · exact absurd huv (by rw [heq]; exact Nat.lt_irrefl _)
        · simp [CompleteGraph, heq]⟩)
  rw [List.length_finRange] at h
  exact h

/-! #### Lower bound for `β_{1/(2k)}(Γ(K_n))` -/

private def hasVtxBall {n : Nat} (G : SimpleGraph n) (C : List (BallPos G)) (v : Fin n) : Bool :=
  C.any (fun b => match b with | .vertex x => x == v | _ => false)

private theorem hasVtxBall_eq_true_iff {n : Nat} (G : SimpleGraph n) (C : List (BallPos G)) (v : Fin n) :
    hasVtxBall G C v = true ↔ BallPos.vertex v ∈ C := by
  dsimp [hasVtxBall]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hbm, hb⟩
    cases b with
    | vertex x => rw [beq_iff_eq] at hb; subst hb; exact hbm
    | edge _ _ _ _ _ _ _ => cases hb
  · intro hv; exact ⟨BallPos.vertex v, hv, beq_self_eq_true v⟩

private def edgeStrictBalls {n : Nat} {G : SimpleGraph n}
    (C : List (BallPos G)) (u v : Fin n) : List (BallPos G) :=
  C.filter (fun b => match b with
    | .edge a b' _ _ _ _ _ => decide (a = u ∧ b' = v)
    | _ => false)

private theorem sum_map_edgeMatch_le_one {n : Nat}
    (es : List (Fin n × Fin n)) (hnd : es.Nodup) (a b : Fin n) :
    (es.map (fun e => if e.1 = a ∧ e.2 = b then 1 else 0)).sum ≤ 1 := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd_xs⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hmatch : x.1 = a ∧ x.2 = b
    · have hzero : ∀ l : List (Fin n × Fin n), (∀ e ∈ l, ¬ (e.1 = a ∧ e.2 = b)) →
          (l.map (fun e => if e.1 = a ∧ e.2 = b then 1 else 0)).sum = 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons y ys ih2 =>
          simp only [List.map_cons, List.sum_cons]
          have hne : ¬ (y.1 = a ∧ y.2 = b) := hl y List.mem_cons_self
          have hrest : (ys.map (fun e => if e.1 = a ∧ e.2 = b then 1 else 0)).sum = 0 :=
            ih2 (fun e he => hl e (List.mem_cons_of_mem _ he))
          simp [hne, hrest]
      have hxs : (xs.map (fun e => if e.1 = a ∧ e.2 = b then 1 else 0)).sum = 0 :=
        hzero xs (fun y hy hmatch2 => hx (Prod.ext (hmatch.1.trans hmatch2.1.symm)
          (hmatch.2.trans hmatch2.2.symm) ▸ hy))
      simp [hmatch, hxs]
    · simp [hmatch]; exact ih hnd_xs

private theorem count_disjoint_edgeStrictBalls {n : Nat} (G : SimpleGraph n)
    (C : List (BallPos G)) :
    ((List.finRange n).filter (hasVtxBall G C)).length +
      ((edgeList G).map (fun e => (edgeStrictBalls C e.1 e.2).length)).sum ≤ C.length := by
  let isVtx : BallPos G → Bool := fun b => match b with | .vertex _ => true | _ => false
  let vtxList : List (Fin n) := C.filterMap (fun b => match b with | .vertex x => some x | _ => none)
  have hvtx_len : vtxList.length = (C.filter isVtx).length := by
    dsimp [vtxList, isVtx]
    induction C with
    | nil => simp
    | cons b bs ih =>
      cases b with
      | vertex x => simp [ih]
      | edge _ _ _ _ _ _ _ => simp [ih]
  have h1 : ((List.finRange n).filter (hasVtxBall G C)).length ≤ (C.filter isVtx).length := by
    rw [← hvtx_len]
    apply length_le_of_subset_nodup (nodup_filter _ (List.nodup_finRange n))
    intro v hv
    have hmem : BallPos.vertex v ∈ C := (hasVtxBall_eq_true_iff G C v).mp (List.mem_filter.mp hv).2
    exact List.mem_filterMap.mpr ⟨BallPos.vertex v, hmem, rfl⟩
  have h2 : ((edgeList G).map (fun e => (edgeStrictBalls C e.1 e.2).length)).sum ≤
      (C.filter (fun b => !isVtx b)).length := by
    have hc : ∀ xs : List (BallPos G),
        ((edgeList G).map (fun e =>
          xs.countP (fun b => match b with
            | .edge a b' _ _ _ _ _ => decide (a = e.1 ∧ b' = e.2)
            | _ => false))).sum ≤ xs.countP (fun b => !isVtx b) := by
      intro xs
      induction xs with
      | nil =>
        simp only [List.countP_nil, Nat.le_zero_eq]
        clear h1 hvtx_len
        induction (edgeList G) with
        | nil => simp
        | cons e es ih => simp [ih]
      | cons b bs ih =>
        rw [List.countP_cons]
        let f1 : Fin n × Fin n → Nat := fun e =>
          if (match b with | .edge u v _ _ _ _ _ => decide (u = e.1 ∧ v = e.2) | _ => false) = true
          then 1 else 0
        let f2 : Fin n × Fin n → Nat := fun e =>
          bs.countP (fun x => match x with
            | .edge u v _ _ _ _ _ => decide (u = e.1 ∧ v = e.2)
            | _ => false)
        have hstep : ((edgeList G).map (fun e =>
            (b :: bs).countP (fun x => match x with
              | .edge u v _ _ _ _ _ => decide (u = e.1 ∧ v = e.2)
              | _ => false))).sum =
            ((edgeList G).map f1).sum + ((edgeList G).map f2).sum := by
          rw [← sum_map_add (edgeList G) f1 f2]
          apply congrArg List.sum; apply List.map_congr_left; intro e _
          dsimp [f1, f2]; rw [List.countP_cons]; omega
        rw [hstep]
        cases b with
        | vertex w =>
          have hv : (!isVtx (BallPos.vertex w)) = false := rfl
          simp only [hv, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hm : ((edgeList G).map f1).sum = 0 := by
            clear ih h1 hvtx_len
            induction (edgeList G) with
            | nil => simp
            | cons e es ih2 =>
              simp only [List.map_cons, List.sum_cons, f1, Bool.false_eq_true, ↓reduceIte,
                Nat.zero_add]
              exact ih2
          have ih' : ((edgeList G).map f2).sum ≤ bs.countP (fun b => !isVtx b) := ih
          rw [hm, Nat.zero_add]; exact ih'
        | edge u v hadj hlt t ht0 ht1 =>
          have hv : (!isVtx (BallPos.edge u v hadj hlt t ht0 ht1)) = true := rfl
          simp only [hv, ↓reduceIte]
          have hm : ((edgeList G).map f1).sum ≤ 1 := by
            have hcongr : ((edgeList G).map f1).sum =
                ((edgeList G).map (fun e => if e.1 = u ∧ e.2 = v then 1 else 0)).sum := by
              apply congrArg List.sum; apply List.map_congr_left; intro e _
              dsimp [f1]
              by_cases h : e.1 = u ∧ e.2 = v
              · simp [h.1.symm, h.2.symm]
              · have h' : ¬ (u = e.1 ∧ v = e.2) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
                simp [h, h']
            rw [hcongr]
            exact sum_map_edgeMatch_le_one (edgeList G) (nodup_edgeList G) u v
          have ih' : ((edgeList G).map f2).sum ≤ bs.countP (fun b => !isVtx b) := ih
          exact Nat.le_trans (Nat.add_le_add hm ih') (by omega)
    have hlen_eq : ((edgeList G).map (fun e => (edgeStrictBalls C e.1 e.2).length)).sum =
        ((edgeList G).map (fun e =>
          C.countP (fun b => match b with
            | .edge a b' _ _ _ _ _ => decide (a = e.1 ∧ b' = e.2)
            | _ => false))).sum := by
      apply congrArg List.sum; apply List.map_congr_left; intro e _
      exact length_filter_eq_countP _ C
    rw [hlen_eq, length_filter_eq_countP]
    exact hc C
  have hcomp := countP_complement isVtx C
  have h1' : ((List.finRange n).filter (hasVtxBall G C)).length ≤ C.countP isVtx := by
    rw [← length_filter_eq_countP isVtx C]; exact h1
  have h2' : ((edgeList G).map (fun e => (edgeStrictBalls C e.1 e.2).length)).sum ≤
      C.countP (fun b => !isVtx b) := by
    rw [← length_filter_eq_countP (fun b => !isVtx b) C]; exact h2
  omega

private theorem edge_ptEdgeDistLe_absSub {n : Nat} {G : SimpleGraph n} {u v a b' : Fin n}
    (hlt : u.val < v.val) (ha_eq : a = u ∧ b' = v)
    (hadj' : G.adj a b' = true) (hlt' : a.val < b'.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one)
    {x r : RatQ} (hx0 : RatQ.zero ≤ x) (hx1 : x ≤ RatQ.one)
    (hrh : r ≤ RatQ.half)
    (hcov : PtEdgeDistLe G (BallPos.edge a b' hadj' hlt' t ht0 ht1) u v x r) :
    RatQ.absSub t x ≤ r := by
  have hne : u ≠ v := fun h => Nat.lt_irrefl u.val (h ▸ hlt)
  have hr_lt_one : r < RatQ.one := RatQ.lt_of_le_of_lt hrh RatQ.half_lt_one
  rcases hcov with h1 | h2
  · exact h1.2.2
  · rcases h2 with ⟨c, dc, m, hed, hdist⟩
    dsimp [EndDist] at hed
    rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdist with ⟨_, hle⟩ | ⟨huv, hle⟩
      · have hm0 : RatQ.zero ≤ RatQ.ofInt ↑m := by
          rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt]; omega
        have ht_le : dc.add x ≤ r := RatQ.le_trans
          (RatQ.add_le_add (RatQ.le_refl dc)
            (RatQ.le_trans (RatQ.le_zero_add x) (RatQ.add_le_add hm0 (RatQ.le_refl x)))) hle
        rw [RatQ.absSub_le_iff]
        exact ⟨RatQ.le_trans (RatQ.sub_le_self x (RatQ.le_of_lt ht0))
            (RatQ.le_trans (RatQ.le_trans (RatQ.le_zero_add x)
              (RatQ.add_le_add (RatQ.le_of_lt ht0) (RatQ.le_refl x))) ht_le),
          RatQ.le_trans (RatQ.sub_le_self dc hx0)
            (RatQ.le_trans (RatQ.le_add_of_nonneg_right dc hx0) ht_le)⟩
      · exfalso
        have hm1 : 1 ≤ m := by
          cases m with
          | zero => rw [hasDistLe_zero_iff] at huv; exact absurd (ha_eq.1.symm.trans huv) hne
          | succ _ => omega
        have h_one : RatQ.one ≤ dc.add ((RatQ.ofInt ↑m).add (RatQ.one.sub x)) := by
          have hm' : RatQ.one ≤ RatQ.ofInt ↑m := by
            rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt]; omega
          have h1x : RatQ.zero ≤ RatQ.one.sub x := RatQ.zero_le_sub_of_le hx1
          have h1 : RatQ.one ≤ (RatQ.ofInt ↑m).add (RatQ.one.sub x) :=
            RatQ.le_trans hm' (RatQ.le_add_of_nonneg_right _ h1x)
          exact RatQ.le_trans h1
            (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add (RatQ.le_of_lt ht0) (RatQ.le_refl _)))
        exact RatQ.not_le_of_lt hr_lt_one (RatQ.le_trans h_one hle)
    · rcases hdist with ⟨hvu, hle⟩ | ⟨_, hle⟩
      · exfalso
        have hm1 : 1 ≤ m := by
          cases m with
          | zero => rw [hasDistLe_zero_iff] at hvu; exact absurd (hvu.symm.trans ha_eq.2) hne
          | succ _ => omega
        have h_one : RatQ.one ≤ (RatQ.one.sub t).add ((RatQ.ofInt ↑m).add x) := by
          have hm' : RatQ.one ≤ RatQ.ofInt ↑m := by
            rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt]; omega
          have h1t : RatQ.zero ≤ RatQ.one.sub t := RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
          have h1 : RatQ.one ≤ (RatQ.ofInt ↑m).add x :=
            RatQ.le_trans hm' (RatQ.le_add_of_nonneg_right _ hx0)
          exact RatQ.le_trans h1
            (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add h1t (RatQ.le_refl _)))
        exact RatQ.not_le_of_lt hr_lt_one (RatQ.le_trans h_one hle)
      · have hm0 : RatQ.zero ≤ RatQ.ofInt ↑m := by
          rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt]; omega
        have hs_le : (RatQ.one.sub t).add (RatQ.one.sub x) ≤ r := RatQ.le_trans
          (RatQ.add_le_add (RatQ.le_refl _)
            (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add hm0 (RatQ.le_refl _)))) hle
        have heq1 : x.sub t ≤ (RatQ.one.sub t).sub (RatQ.one.sub x) := by
          have ha : ((x.sub t).add (RatQ.one.sub x)).add t ≤ RatQ.one :=
            RatQ.le_trans (RatQ.add_right_comm_le (x.sub t) (RatQ.one.sub x) t)
              (RatQ.le_trans (RatQ.add_le_add (RatQ.sub_add_cancel_le t x) (RatQ.le_refl _))
                (RatQ.le_trans (RatQ.add_comm_le x _) (RatQ.sub_add_cancel_le x RatQ.one)))
          exact (RatQ.add_le_of_le_sub _ _ _).mp ((RatQ.add_le_of_le_sub _ _ _).mp ha)
        have heq2 : t.sub x ≤ (RatQ.one.sub x).sub (RatQ.one.sub t) := by
          have ha : ((t.sub x).add (RatQ.one.sub t)).add x ≤ RatQ.one :=
            RatQ.le_trans (RatQ.add_right_comm_le (t.sub x) (RatQ.one.sub t) x)
              (RatQ.le_trans (RatQ.add_le_add (RatQ.sub_add_cancel_le x t) (RatQ.le_refl _))
                (RatQ.le_trans (RatQ.add_comm_le t _) (RatQ.sub_add_cancel_le t RatQ.one)))
          exact (RatQ.add_le_of_le_sub _ _ _).mp ((RatQ.add_le_of_le_sub _ _ _).mp ha)
        have h1t : RatQ.zero ≤ RatQ.one.sub t := RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
        have h1x : RatQ.zero ≤ RatQ.one.sub x := RatQ.zero_le_sub_of_le hx1
        rw [RatQ.absSub_le_iff]
        exact ⟨RatQ.le_trans heq1 (RatQ.le_trans (RatQ.sub_le_self _ h1x)
            (RatQ.le_trans (RatQ.le_add_of_nonneg_right _ h1x) hs_le)),
          RatQ.le_trans heq2 (RatQ.le_trans (RatQ.sub_le_self _ h1t)
            (RatQ.le_trans (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add h1t (RatQ.le_refl _))) hs_le))⟩

private theorem edgeStrictBalls_interval_cover {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (C : List (BallPos G)) (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val)
    (lo hi : RatQ) (hlo_nn : RatQ.zero ≤ lo) (hhi_le : hi ≤ RatQ.one) (hlo_hi : lo ≤ hi)
    (hc : IsRCover G (RatQ.mkQ 1 (2 * k)) C)
    (h_no_out : ∀ b ∈ C, b ∉ edgeStrictBalls C u v →
      ∀ x : RatQ, lo ≤ x → x ≤ hi → ¬ PtEdgeDistLe G b u v x (RatQ.mkQ 1 (2 * k))) :
    hi.sub lo ≤ ratMulNat (edgeStrictBalls C u v).length
      ((RatQ.mkQ 1 (2 * k)).add (RatQ.mkQ 1 (2 * k))) := by
  let r := RatQ.mkQ 1 (2 * k)
  have hrh : r ≤ RatQ.half := by
    rw [RatQ.le_iff]; dsimp [r, RatQ.half, RatQ.mkQ]; push_cast; omega
  let ivs := (edgeStrictBalls C u v).map (fun b => match b with
    | .edge _ _ _ _ t _ _ => (t.sub r, t.add r)
    | _ => (RatQ.zero, RatQ.zero))
  have hiv_valid : ∀ iv ∈ ivs, iv.1 ≤ iv.2 := by
    intro iv hiv
    rcases List.mem_map.mp hiv with ⟨b, _, rfl⟩
    cases b with
    | vertex _ => exact RatQ.le_refl RatQ.zero
    | edge _ _ _ _ t _ _ =>
      have hr0 : RatQ.zero ≤ r := by
        rw [RatQ.le_iff]; dsimp [r, RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
      exact RatQ.le_trans (RatQ.sub_le_self t hr0) (RatQ.le_add_of_nonneg_right t hr0)
  have hiv_cov : ∀ x : RatQ, lo ≤ x → x ≤ hi → ∃ iv ∈ ivs, iv.1 ≤ x ∧ x ≤ iv.2 := by
    intro x hxlo hxhi
    rcases hc.2 u v hadj hlt x (RatQ.le_trans hlo_nn hxlo) (RatQ.le_trans hxhi hhi_le) with
      ⟨b, hb_mem, hb_cov⟩
    have hb_in : b ∈ edgeStrictBalls C u v := by
      apply Classical.byContradiction
      intro hnot
      exact h_no_out b hb_mem hnot x hxlo hxhi hb_cov
    cases hb_b : b with
    | vertex _ =>
      have hmem' := hb_in; rw [hb_b] at hmem'
      simp [edgeStrictBalls] at hmem'
    | edge a b' hadj' hlt' t ht0 ht1 =>
      have ha_eq : a = u ∧ b' = v := by
        have hmem' := hb_in; rw [hb_b] at hmem'
        exact decide_eq_true_iff.mp (List.mem_filter.mp hmem').2
      rw [hb_b] at hb_cov
      have habs := edge_ptEdgeDistLe_absSub hlt ha_eq hadj' hlt' ht0 ht1
        (RatQ.le_trans hlo_nn hxlo) (RatQ.le_trans hxhi hhi_le) hrh hb_cov
      have ⟨h1, h2⟩ := (RatQ.absSub_le_iff t x r).mp habs
      refine ⟨(t.sub r, t.add r), List.mem_map.mpr ⟨b, hb_in, by rw [hb_b]⟩, ?_, ?_⟩
      · exact RatQ.sub_le_iff_le_add.mpr
          (RatQ.le_trans (RatQ.le_sub_add x t)
            (RatQ.le_trans (RatQ.add_le_add h2 (RatQ.le_refl x)) (RatQ.add_comm_le r x)))
      · exact RatQ.le_trans (RatQ.le_sub_add t x)
          (RatQ.le_trans (RatQ.add_le_add h1 (RatQ.le_refl t)) (RatQ.add_comm_le r t))
  have hcov_sum := covering_intervals_sum_ge ivs.length lo hi hlo_hi ivs (Nat.le_refl _) hiv_valid hiv_cov
  have hsum_le : sumIntervalLen ivs ≤ ratMulNat (edgeStrictBalls C u v).length (r.add r) := by
    have h_item : ∀ iv ∈ ivs, iv.2.sub iv.1 ≤ r.add r := by
      intro iv hiv
      rcases List.mem_map.mp hiv with ⟨b, _, rfl⟩
      cases b with
      | vertex _ =>
        rw [RatQ.le_iff]; dsimp [r, RatQ.zero, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt, RatQ.mkQ]
        push_cast; omega
      | edge _ _ _ _ t _ _ =>
        refine RatQ.sub_le_iff_le_add.mpr ?_
        exact RatQ.le_trans (RatQ.add_le_add (RatQ.le_sub_add r t) (RatQ.le_refl r))
          (RatQ.le_trans (RatQ.add_assoc_le (t.sub r) r r) (RatQ.add_comm_le (t.sub r) (r.add r)))
    have hlen_sum : sumIntervalLen ivs ≤ sumRat (ivs.map (fun _ => r.add r)) := by
      clear hlo_hi hiv_cov hiv_valid hcov_sum
      have hgo : ∀ l : List (RatQ × RatQ), (∀ iv ∈ l, iv.2.sub iv.1 ≤ r.add r) →
          sumIntervalLen l ≤ sumRat (l.map (fun _ => r.add r)) := by
        intro l hl
        induction l with
        | nil => exact RatQ.le_refl RatQ.zero
        | cons p ps ih =>
          simp only [sumIntervalLen, List.map_cons, sumRat]
          exact RatQ.add_le_add (hl p List.mem_cons_self)
            (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
      exact hgo ivs h_item
    have hconst := sumRat_const_le ivs (r.add r)
    have hlen : ivs.length = (edgeStrictBalls C u v).length := List.length_map _
    rw [hlen] at hconst
    exact RatQ.le_trans hlen_sum hconst
  exact RatQ.le_trans hcov_sum hsum_le

private theorem edgeStrictBalls_both_vtx {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (C : List (BallPos G)) (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val)
    (hc : IsRCover G (RatQ.mkQ 1 (2 * k)) C) :
    k - 1 ≤ (edgeStrictBalls C u v).length := by
  by_cases hk1 : k = 1
  · subst hk1; omega
  · have hk2 : 2 ≤ k := by omega
    let d3 := RatQ.mkQ 3 (4 * k) (by omega)
    let lo := d3
    let hi := RatQ.one.sub d3
    have hlo_nn : RatQ.zero ≤ lo := by
      rw [RatQ.le_iff]; dsimp [lo, d3, RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
    have hhi_le : hi ≤ RatQ.one := by
      rw [RatQ.le_iff]; dsimp [hi, d3, RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ]
      push_cast; omega
    have hlo_hi : lo ≤ hi := by
      rw [RatQ.le_iff]; dsimp [lo, hi, d3, RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ]
      push_cast; simp only [Int.one_mul]
      have h1 : (3 : Int) ≤ 4 * (k : Int) + -3 := by omega
      exact Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ 4 * (k : Int))
    have h_no_out : ∀ b ∈ C, b ∉ edgeStrictBalls C u v →
        ∀ x : RatQ, lo ≤ x → x ≤ hi → ¬ PtEdgeDistLe G b u v x (RatQ.mkQ 1 (2 * k)) := by
      intro b hbm hb_not x hxlo hxhi hcov
      have hr_lt_lo : RatQ.mkQ 1 (2 * k) < lo := by
        rw [RatQ.lt_iff]; dsimp [lo, d3, RatQ.mkQ]; push_cast; omega
      have h_1mx : RatQ.mkQ 1 (2 * k) < RatQ.one.sub x := by
        have h1 : RatQ.mkQ 1 (2 * k) < RatQ.one.sub hi :=
          RatQ.lt_of_lt_of_le hr_lt_lo (RatQ.le_one_sub_one_sub d3)
        exact RatQ.lt_of_lt_of_le h1 (RatQ.sub_mono_right hxhi)
      rcases hcov with hfirst | hsec
      · cases b with
        | vertex _ => exact hfirst
        | edge a b' _ _ _ _ _ =>
          apply hb_not
          exact List.mem_filter.mpr ⟨hbm, decide_eq_true ⟨hfirst.1, hfirst.2.1⟩⟩
      · rcases hsec with ⟨c, dc, m, hed, hdist⟩
        have hdc : RatQ.zero ≤ dc := by
          cases b with
          | vertex _ => dsimp [EndDist] at hed; exact hed.2 ▸ RatQ.le_refl _
          | edge _ _ _ _ t ht0 ht1 =>
            dsimp [EndDist] at hed
            rcases hed with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact RatQ.le_of_lt ht0
            · exact RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
        have hm0 : RatQ.zero ≤ RatQ.ofInt ↑m := by
          rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt]; omega
        rcases hdist with ⟨_, hle⟩ | ⟨_, hle⟩
        · have hx_le_r : x ≤ RatQ.mkQ 1 (2 * k) := RatQ.le_trans
            (RatQ.le_trans (RatQ.le_zero_add x)
              (RatQ.add_le_add hdc (RatQ.le_trans (RatQ.le_zero_add x)
                (RatQ.add_le_add hm0 (RatQ.le_refl x))))) hle
          exact RatQ.not_le_of_lt (RatQ.lt_of_lt_of_le hr_lt_lo hxlo) hx_le_r
        · have h1mx_le_r : RatQ.one.sub x ≤ RatQ.mkQ 1 (2 * k) := RatQ.le_trans
            (RatQ.le_trans (RatQ.le_zero_add _)
              (RatQ.add_le_add hdc (RatQ.le_trans (RatQ.le_zero_add _)
                (RatQ.add_le_add hm0 (RatQ.le_refl _))))) hle
          exact RatQ.not_le_of_lt h_1mx h1mx_le_r
    have hcov := edgeStrictBalls_interval_cover G hk C u v hadj hlt lo hi hlo_nn hhi_le hlo_hi hc h_no_out
    rw [RatQ.le_iff] at hcov
    dsimp [lo, hi, d3, ratMulNat, RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ] at hcov
    push_cast at hcov; simp only [Int.one_mul] at hcov
    have hk_pos : (0 : Int) < k := by omega
    have hL_eq : (4 * (k : Int) + -3) * (4 * (k : Int)) + -3 * (4 * (k : Int)) =
        8 * (k : Int) * (2 * (k : Int) - 3) := by
      have hf : (4 * (k : Int) + -3) * (4 * (k : Int)) + -3 * (4 * (k : Int)) =
          (4 * (k : Int) + -3 + -3) * (4 * (k : Int)) := by rw [← Int.add_mul]
      rw [hf]
      have hg : (4 * (k : Int) + -3 + -3) = 2 * (2 * (k : Int) - 3) := by omega
      rw [hg]
      have hh : 2 * (2 * (k : Int) - 3) * (4 * (k : Int)) = (k : Int) * (8 * (2 * (k : Int) - 3)) := by
        have hx : 2 * (2 * (k : Int) - 3) * 4 = 8 * (2 * (k : Int) - 3) := by omega
        calc 2 * (2 * (k : Int) - 3) * (4 * (k : Int))
            = (2 * (2 * (k : Int) - 3) * 4) * (k : Int) := by ac_rfl
          _ = (8 * (2 * (k : Int) - 3)) * (k : Int) := by rw [hx]
          _ = (k : Int) * (8 * (2 * (k : Int) - 3)) := by ac_rfl
      rw [hh]; ac_rfl
    rw [hL_eq] at hcov
    have hL2 : 8 * (k : Int) * (2 * (k : Int) - 3) * (2 * (k : Int) * (2 * (k : Int))) =
        32 * ((k : Int) * (k : Int) * (k : Int)) * (2 * (k : Int) - 3) := by
      have h32 : (8 : Int) * 2 * 2 = 32 := rfl
      calc 8 * (k : Int) * (2 * (k : Int) - 3) * (2 * (k : Int) * (2 * (k : Int)))
          = 8 * 2 * 2 * ((k : Int) * (k : Int) * (k : Int)) * (2 * (k : Int) - 3) := by ac_rfl
        _ = 32 * ((k : Int) * (k : Int) * (k : Int)) * (2 * (k : Int) - 3) := by rw [h32]
    have hR2 : ((edgeStrictBalls C u v).length : Int) * (2 * (k : Int) + 2 * (k : Int)) *
        (4 * (k : Int) * (4 * (k : Int))) =
        32 * ((k : Int) * (k : Int) * (k : Int)) * (2 * ((edgeStrictBalls C u v).length : Int)) := by
      have hsum : 2 * (k : Int) + 2 * (k : Int) = 4 * (k : Int) := by omega
      have h64 : (4 : Int) * 4 * 4 = 32 * 2 := rfl
      rw [hsum]
      calc ((edgeStrictBalls C u v).length : Int) * (4 * (k : Int)) * (4 * (k : Int) * (4 * (k : Int)))
          = (4 * 4 * 4) * ((k : Int) * (k : Int) * (k : Int)) * ((edgeStrictBalls C u v).length : Int) := by ac_rfl
        _ = (32 * 2) * ((k : Int) * (k : Int) * (k : Int)) * ((edgeStrictBalls C u v).length : Int) := by rw [h64]
        _ = 32 * ((k : Int) * (k : Int) * (k : Int)) * (2 * ((edgeStrictBalls C u v).length : Int)) := by ac_rfl
    rw [hL2, hR2] at hcov
    have hk3_pos : (0 : Int) < 32 * ((k : Int) * (k : Int) * (k : Int)) :=
      Int.mul_pos (by omega) (Int.mul_pos (Int.mul_pos hk_pos hk_pos) hk_pos)
    have hfinal := Int.le_of_mul_le_mul_left hcov hk3_pos
    omega

private def minDistToVertex {n : Nat} {G : SimpleGraph n} (w : Fin n) (r : RatQ) :
    List (BallPos G) → RatQ
  | [] => r
  | .vertex _ :: bs => minDistToVertex w r bs
  | .edge a b _ _ t _ _ :: bs =>
      let cur := minDistToVertex w r bs
      if a = w then RatQ.min cur t
      else if b = w then RatQ.min cur (RatQ.one.sub t)
      else cur

private theorem minDistToVertex_pos {n : Nat} {G : SimpleGraph n} (w : Fin n) {r : RatQ}
    (hr : RatQ.zero < r) : ∀ bs : List (BallPos G), RatQ.zero < minDistToVertex w r bs
  | [] => hr
  | .vertex _ :: bs => minDistToVertex_pos w hr bs
  | .edge a b _ _ t ht0 ht1 :: bs => by
      dsimp [minDistToVertex]
      split
      · exact RatQ.min_pos (minDistToVertex_pos w hr bs) ht0
      · split
        · exact RatQ.min_pos (minDistToVertex_pos w hr bs) (RatQ.zero_lt_sub_of_lt ht1)
        · exact minDistToVertex_pos w hr bs

private theorem minDistToVertex_le {n : Nat} {G : SimpleGraph n} (w : Fin n) (r : RatQ) :
    ∀ bs : List (BallPos G), minDistToVertex w r bs ≤ r
  | [] => RatQ.le_refl r
  | .vertex _ :: bs => minDistToVertex_le w r bs
  | .edge a b _ _ t _ _ :: bs => by
      dsimp [minDistToVertex]
      split
      · exact RatQ.le_trans (RatQ.min_le_left _ _) (minDistToVertex_le w r bs)
      · split
        · exact RatQ.le_trans (RatQ.min_le_left _ _) (minDistToVertex_le w r bs)
        · exact minDistToVertex_le w r bs

private theorem minDistToVertex_spec {n : Nat} {G : SimpleGraph n} (w : Fin n) (r : RatQ) :
    ∀ (bs : List (BallPos G)) {b : BallPos G}, b ∈ bs →
      ∀ {dc : RatQ}, EndDist b w dc →
        (match b with | .vertex _ => True | .edge _ _ _ _ _ _ _ => minDistToVertex w r bs ≤ dc)
  | [], _, hb, _, _ => absurd hb List.not_mem_nil
  | .vertex _ :: bs, b, hb, dc, hed => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · simp
      · exact minDistToVertex_spec w r bs hb' hed
  | .edge a b' hadj hlt t ht0 ht1 :: bs, b, hb, dc, hed => by
      rcases List.mem_cons.mp hb with rfl | hb'
      · dsimp [EndDist] at hed
        dsimp [minDistToVertex]
        rcases hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [RatQ.min_le_right]
        · have hne : a ≠ b' := fun h => Nat.lt_irrefl a.val (h ▸ hlt)
          simp [hne, RatQ.min_le_right]
      · have ih := minDistToVertex_spec w r bs hb' hed
        cases b with
        | vertex _ => trivial
        | edge _ _ _ _ _ _ _ =>
          dsimp [minDistToVertex]
          split
          · exact RatQ.le_trans (RatQ.min_le_left _ _) ih
          · split
            · exact RatQ.le_trans (RatQ.min_le_left _ _) ih
            · exact ih

private theorem RatQ.half_mul_lt_self {δ : RatQ} (hδ : RatQ.zero < δ) :
    RatQ.half.mul δ < δ := by
  rw [RatQ.lt_iff]; dsimp [RatQ.half, RatQ.mul, RatQ.mkQ]; push_cast
  rw [RatQ.lt_iff] at hδ; dsimp [RatQ.zero, RatQ.ofInt] at hδ
  have hd0 : 0 < δ.num := by simp only [Int.zero_mul, Int.mul_one] at hδ; exact hδ
  have h1 : 1 * δ.num * (δ.den : Int) = δ.num * (δ.den : Int) := by simp
  have h2 : δ.num * (2 * (δ.den : Int)) = 2 * (δ.num * (δ.den : Int)) := by ac_rfl
  have hden := RatQ.den_int_pos δ
  have hmul : 0 < δ.num * (δ.den : Int) := Int.mul_pos hd0 hden
  rw [h1, h2]; omega

private theorem RatQ.quarter_mul_double_le_half (δ : RatQ) :
    (RatQ.quarter.mul δ).add (RatQ.quarter.mul δ) ≤ RatQ.half.mul δ := by
  rw [RatQ.le_iff]
  dsimp [RatQ.add, RatQ.quarter, RatQ.half, RatQ.mul, RatQ.mkQ]; push_cast
  simp only [Int.one_mul]
  have c1 : (4 : Int) * 2 = 8 := rfl
  have c2 : (8 : Int) + 8 = 16 := rfl
  have c3 : (4 : Int) * 4 = 16 := rfl
  have s1 : δ.num * (4 * (δ.den : Int)) * (2 * (δ.den : Int)) =
      8 * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by
    calc δ.num * (4 * (δ.den : Int)) * (2 * (δ.den : Int))
        = (4 * 2) * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by ac_rfl
      _ = 8 * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by rw [c1]
  have h1 : (δ.num * (4 * (δ.den : Int)) + δ.num * (4 * (δ.den : Int))) * (2 * (δ.den : Int)) =
      16 * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by
    rw [Int.add_mul, s1, ← Int.add_mul, c2]
  have h2 : δ.num * (4 * (δ.den : Int) * (4 * (δ.den : Int))) =
      16 * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by
    calc δ.num * (4 * (δ.den : Int) * (4 * (δ.den : Int)))
        = (4 * 4) * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by ac_rfl
      _ = 16 * (δ.num * ((δ.den : Int) * (δ.den : Int))) := by rw [c3]
  rw [h1, h2]; exact Int.le_refl _

private theorem RatQ.one_sub_two_r_add_r_le (r : RatQ) :
    (RatQ.one.sub (r.add r)).add r ≤ RatQ.one.sub r := by
  have ha : ((RatQ.one.sub (r.add r)).add r).add r ≤ RatQ.one :=
    RatQ.le_trans (RatQ.add_assoc_le _ r r) (RatQ.sub_add_cancel_le (r.add r) RatQ.one)
  exact (RatQ.add_le_of_le_sub _ r RatQ.one).mp ha

private theorem RatQ.add_sub_assoc_le (a b c : RatQ) :
    (a.add b).sub c ≤ a.add (b.sub c) := by
  rw [RatQ.le_iff]
  dsimp [RatQ.add, RatQ.sub, RatQ.neg]; push_cast
  have hnum : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      -c.num * ((a.den : Int) * (b.den : Int)) =
      a.num * ((b.den : Int) * (c.den : Int)) +
      (b.num * (c.den : Int) + -c.num * (b.den : Int)) * (a.den : Int) := by
    simp only [Int.add_mul]; ac_rfl
  have hden : ((a.den : Int) * (b.den : Int)) * (c.den : Int) =
      (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [hnum, hden]; exact Int.le_refl _

private theorem RatQ.missing_vtx_count_ge {k m : Nat} (hk : 1 ≤ k) {δ : RatQ} (hδ : RatQ.zero < δ)
    (hle : (RatQ.one.sub ((RatQ.mkQ 1 (2 * k)).add (RatQ.mkQ 1 (2 * k)))).add (RatQ.quarter.mul δ) ≤
      ratMulNat m ((RatQ.mkQ 1 (2 * k)).add (RatQ.mkQ 1 (2 * k)))) :
    k ≤ m := by
  let r := RatQ.mkQ 1 (2 * k)
  have hk2 : 1 * (2 * (k : Int)) + 1 * (2 * (k : Int)) = 4 * (k : Int) := by omega
  have hk_sub : ratMulNat (k - 1) (r.add r) ≤ RatQ.one.sub (r.add r) := by
    rw [RatQ.le_iff]
    dsimp [r, ratMulNat, RatQ.sub, RatQ.add, RatQ.neg, RatQ.one, RatQ.ofInt, RatQ.mkQ]
    push_cast
    have hk1_int : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    rw [hk1_int, hk2]
    simp only [Int.one_mul, Int.mul_one]
    have c16 : (4 : Int) * 2 * 2 = 16 := rfl
    have c4 : (2 : Int) * 2 = 4 := rfl
    have h22 : 2 * (k : Int) * (2 * (k : Int)) = 4 * (k : Int) * (k : Int) := by
      calc 2 * (k : Int) * (2 * (k : Int)) = (2 * 2) * (k : Int) * (k : Int) := by ac_rfl
        _ = 4 * (k : Int) * (k : Int) := by rw [c4]
    have h4k : 2 * (k : Int) * (2 * (k : Int)) + -(4 * (k : Int)) = 4 * (k : Int) * ((k : Int) - 1) := by
      rw [h22, Int.mul_sub, Int.mul_one]; omega
    have hl : ((k : Int) - 1) * (4 * (k : Int)) * (2 * (k : Int) * (2 * (k : Int))) =
        16 * ((k : Int) * (k : Int) * (k : Int)) * ((k : Int) - 1) := by
      calc ((k : Int) - 1) * (4 * (k : Int)) * (2 * (k : Int) * (2 * (k : Int)))
          = (4 * 2 * 2) * ((k : Int) * (k : Int) * (k : Int)) * ((k : Int) - 1) := by ac_rfl
        _ = 16 * ((k : Int) * (k : Int) * (k : Int)) * ((k : Int) - 1) := by rw [c16]
    have hr : (2 * (k : Int) * (2 * (k : Int)) + -(4 * (k : Int))) * (2 * (k : Int) * (2 * (k : Int))) =
        16 * ((k : Int) * (k : Int) * (k : Int)) * ((k : Int) - 1) := by
      rw [h4k]
      calc 4 * (k : Int) * ((k : Int) - 1) * (2 * (k : Int) * (2 * (k : Int)))
          = (4 * 2 * 2) * ((k : Int) * (k : Int) * (k : Int)) * ((k : Int) - 1) := by ac_rfl
        _ = 16 * ((k : Int) * (k : Int) * (k : Int)) * ((k : Int) - 1) := by rw [c16]
    rw [hl, hr]; exact Int.le_refl _
  have hq_pos : RatQ.zero < RatQ.quarter.mul δ :=
    RatQ.mul_pos (by rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.quarter, RatQ.ofInt, RatQ.mkQ]; omega) hδ
  have hlt_rat : ratMulNat (k - 1) (r.add r) < ratMulNat m (r.add r) :=
    RatQ.lt_of_lt_of_le (RatQ.lt_of_le_of_lt hk_sub (RatQ.lt_add_of_pos_right _ hq_pos)) hle
  rw [RatQ.lt_iff] at hlt_rat
  dsimp [r, ratMulNat, RatQ.add, RatQ.mkQ] at hlt_rat; push_cast at hlt_rat
  rw [hk2] at hlt_rat
  have h2r_pos : (0 : Int) < 4 * (k : Int) := by omega
  have hpos_f : (0 : Int) < (4 * (k : Int)) * (2 * (k : Int) * (2 * (k : Int))) :=
    Int.mul_pos h2r_pos (Int.mul_pos (by omega) (by omega))
  have h_mul : ((k - 1 : Nat) : Int) * ((4 * (k : Int)) * (2 * (k : Int) * (2 * (k : Int)))) <
      (m : Int) * ((4 * (k : Int)) * (2 * (k : Int) * (2 * (k : Int)))) := by
    rw [Int.mul_assoc ((k - 1 : Nat) : Int), Int.mul_assoc (m : Int)] at hlt_rat
    exact hlt_rat
  have hlt_n := Int.lt_of_mul_lt_mul_right h_mul (Int.le_of_lt hpos_f)
  omega

private theorem edgeStrictBalls_missing_u {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (C : List (BallPos G)) (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val)
    (hc : IsRCover G (RatQ.mkQ 1 (2 * k)) C)
    (hu_miss : hasVtxBall G C u = false) :
    k ≤ (edgeStrictBalls C u v).length := by
  let r := RatQ.mkQ 1 (2 * k)
  have hr0 : RatQ.zero < r := by
    rw [RatQ.lt_iff]; dsimp [r, RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
  have hrh : r ≤ RatQ.half := by
    rw [RatQ.le_iff]; dsimp [r, RatQ.half, RatQ.mkQ]; push_cast; omega
  have hr_half_one : r.add r ≤ RatQ.one :=
    RatQ.le_trans (RatQ.add_le_add hrh hrh) RatQ.add_half_half_le_one
  have hr_lt_one : r < RatQ.one := RatQ.lt_of_le_of_lt hrh RatQ.half_lt_one
  let out := C.filter (fun b => match b with
    | .edge a b' _ _ _ _ _ => !decide (a = u ∧ b' = v)
    | _ => true)
  have hb_out_of : ∀ b ∈ C, b ∉ edgeStrictBalls C u v → b ∈ out := by
    intro b hbm hbnot
    apply List.mem_filter.mpr; refine ⟨hbm, ?_⟩
    cases b with
    | vertex _ => rfl
    | edge a b' _ _ _ _ _ =>
      by_cases hp : a = u ∧ b' = v
      · exact absurd (List.mem_filter.mpr ⟨hbm, decide_eq_true hp⟩) hbnot
      · simp [hp]
  let δ := minDistToVertex u r out
  have hδ_pos : RatQ.zero < δ := minDistToVertex_pos u hr0 out
  have hδ_le_r : δ ≤ r := minDistToVertex_le u r out
  have hq_pos : RatQ.zero < RatQ.quarter.mul δ :=
    RatQ.mul_pos (by rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.quarter, RatQ.ofInt, RatQ.mkQ]; omega) hδ_pos
  have hhalf_lt : RatQ.half.mul δ < δ := RatQ.half_mul_lt_self hδ_pos
  let lo := r.sub (RatQ.half.mul δ)
  let hi := (RatQ.one.sub r).sub (RatQ.quarter.mul δ)
  have hlo_pos : RatQ.zero < lo := RatQ.zero_lt_sub_of_lt (RatQ.lt_of_lt_of_le hhalf_lt hδ_le_r)
  have hlo_nn : RatQ.zero ≤ lo := RatQ.le_of_lt hlo_pos
  have hhi_le : hi ≤ RatQ.one :=
    RatQ.le_trans (RatQ.sub_le_self _ (RatQ.le_of_lt hq_pos))
      (RatQ.sub_le_self RatQ.one (RatQ.le_of_lt hr0))
  have hdiff_ge : (RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ) ≤ hi.sub lo := by
    have s1 : (((RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ)).add (RatQ.quarter.mul δ)) ≤
        (RatQ.one.sub (r.add r)).add (RatQ.half.mul δ) :=
      RatQ.le_trans (RatQ.add_assoc_le _ _ _)
        (RatQ.add_le_add (RatQ.le_refl _) (RatQ.quarter_mul_double_le_half δ))
    have ha : (((RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ)).add (RatQ.quarter.mul δ)).add lo ≤
        (RatQ.one.sub (r.add r)).add ((RatQ.half.mul δ).add lo) :=
      RatQ.le_trans (RatQ.add_le_add s1 (RatQ.le_refl lo)) (RatQ.add_assoc_le _ _ _)
    have hb : (RatQ.one.sub (r.add r)).add ((RatQ.half.mul δ).add lo) ≤ RatQ.one.sub r :=
      RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _)
        (RatQ.le_trans (RatQ.add_comm_le _ _) (RatQ.sub_add_cancel_le _ r)))
        (RatQ.one_sub_two_r_add_r_le r)
    have hc : ((RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ)).add lo ≤ hi :=
      (RatQ.add_le_of_le_sub _ _ _).mp
        (RatQ.le_trans (RatQ.add_right_comm_le _ _ _) (RatQ.le_trans ha hb))
    exact (RatQ.add_le_of_le_sub _ lo hi).mp hc
  have hlo_hi : lo ≤ hi := by
    have h0 : RatQ.zero ≤ (RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ) :=
      RatQ.le_trans (RatQ.le_zero_add _)
        (RatQ.add_le_add (RatQ.zero_le_sub_of_le hr_half_one) (RatQ.le_of_lt hq_pos))
    exact RatQ.le_trans (RatQ.le_zero_add lo)
      (RatQ.le_trans (RatQ.add_le_add (RatQ.le_trans h0 hdiff_ge) (RatQ.le_refl lo))
        (RatQ.sub_add_cancel_le lo hi))
  have h_no_out : ∀ b ∈ C, b ∉ edgeStrictBalls C u v →
      ∀ x : RatQ, lo ≤ x → x ≤ hi → ¬ PtEdgeDistLe G b u v x r := by
    intro b hbm hbnot x hxlo hxhi hcov
    have hbou := hb_out_of b hbm hbnot
    rcases hcov with hfirst | hsec
    · cases b with
      | vertex _ => exact hfirst
      | edge a b' _ _ _ _ _ =>
        exact hbnot (List.mem_filter.mpr ⟨hbm, decide_eq_true ⟨hfirst.1, hfirst.2.1⟩⟩)
    · rcases hsec with ⟨c, dc, m, hed, hdist⟩
      have hdc : RatQ.zero ≤ dc := by
        cases b with
        | vertex _ => dsimp [EndDist] at hed; exact hed.2 ▸ RatQ.le_refl _
        | edge _ _ _ _ t ht0 ht1 =>
          dsimp [EndDist] at hed
          rcases hed with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact RatQ.le_of_lt ht0
          · exact RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
      rcases hdist with ⟨hcu, hle⟩ | ⟨_, hle⟩
      · cases m with
        | zero =>
          rw [hasDistLe_zero_iff] at hcu
          cases hb_b : b with
          | vertex y =>
            rw [hb_b, hcu] at hed
            dsimp [EndDist] at hed
            have hyu : y = u := by cases hed.1; rfl
            have hb_u : b = BallPos.vertex u := hb_b.trans (congrArg BallPos.vertex hyu)
            have hyes : hasVtxBall G C u = true := (hasVtxBall_eq_true_iff G C u).mpr (hb_u ▸ hbm)
            rw [hu_miss] at hyes; cases hyes
          | edge a b' _ _ t _ _ =>
            rw [hb_b, hcu] at hed
            have hmin := minDistToVertex_spec u r out (hb_b ▸ hbou) hed
            dsimp at hmin
            have h1 : δ.add x ≤ dc.add ((RatQ.ofInt ↑(0 : Nat)).add x) :=
              RatQ.add_le_add hmin (RatQ.le_zero_add x)
            have h2 : δ.add x ≤ r := RatQ.le_trans h1 hle
            have hr_lt : r < δ.add lo :=
              RatQ.lt_congr_right (RatQ.add_comm_eq lo δ)
                (RatQ.lt_of_le_of_lt (RatQ.le_sub_add (RatQ.half.mul δ) r)
                  (RatQ.add_lt_add_left (a := lo) hhalf_lt))
            exact RatQ.not_le_of_lt (RatQ.lt_of_lt_of_le hr_lt (RatQ.add_le_add (RatQ.le_refl δ) hxlo)) h2
        | succ m' =>
          have hm1 : RatQ.one ≤ RatQ.ofInt ↑(m' + 1) := by
            rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt]; omega
          have hx_pos : RatQ.zero < x := RatQ.lt_of_lt_of_le hlo_pos hxlo
          have hlt_one : RatQ.one < dc.add ((RatQ.ofInt ↑(m' + 1)).add x) :=
            RatQ.lt_of_lt_of_le (RatQ.lt_of_le_of_lt hm1 (RatQ.lt_add_of_pos_right _ hx_pos))
              (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add hdc (RatQ.le_refl _)))
          exact RatQ.not_le_of_lt hr_lt_one (RatQ.lt_of_lt_of_le hlt_one hle |> RatQ.le_of_lt)
      · have hm0 : RatQ.zero ≤ RatQ.ofInt ↑m := by
          rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt]; omega
        have h1mx : RatQ.one.sub x ≤ r := RatQ.le_trans
          (RatQ.le_trans (RatQ.le_zero_add _)
            (RatQ.add_le_add hdc (RatQ.le_trans (RatQ.le_zero_add _)
              (RatQ.add_le_add hm0 (RatQ.le_refl _))))) hle
        have hb : hi.add (r.add (RatQ.quarter.mul δ)) ≤ RatQ.one :=
          RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl hi) (RatQ.add_comm_le r _))
            (RatQ.le_trans (RatQ.add_assoc_symm_le hi _ r)
              (RatQ.le_trans (RatQ.add_le_add (RatQ.sub_add_cancel_le _ _) (RatQ.le_refl r))
                (RatQ.sub_add_cancel_le r RatQ.one)))
        have hr_lt : r < RatQ.one.sub hi :=
          RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right r hq_pos)
            ((RatQ.add_le_of_le_sub (r.add _) hi RatQ.one).mp
              (RatQ.le_trans (RatQ.add_comm_le _ hi) hb))
        exact RatQ.not_le_of_lt (RatQ.lt_of_lt_of_le hr_lt (RatQ.sub_mono_right hxhi)) h1mx
  exact RatQ.missing_vtx_count_ge hk hδ_pos (RatQ.le_trans hdiff_ge
    (edgeStrictBalls_interval_cover G hk C u v hadj hlt lo hi hlo_nn hhi_le hlo_hi hc h_no_out))

private theorem edgeStrictBalls_missing_v {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (C : List (BallPos G)) (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val)
    (hc : IsRCover G (RatQ.mkQ 1 (2 * k)) C)
    (hv_miss : hasVtxBall G C v = false) :
    k ≤ (edgeStrictBalls C u v).length := by
  let r := RatQ.mkQ 1 (2 * k)
  have hr0 : RatQ.zero < r := by
    rw [RatQ.lt_iff]; dsimp [r, RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega
  have hrh : r ≤ RatQ.half := by
    rw [RatQ.le_iff]; dsimp [r, RatQ.half, RatQ.mkQ]; push_cast; omega
  have hr_half_one : r.add r ≤ RatQ.one :=
    RatQ.le_trans (RatQ.add_le_add hrh hrh) RatQ.add_half_half_le_one
  have hr_lt_one : r < RatQ.one := RatQ.lt_of_le_of_lt hrh RatQ.half_lt_one
  let out := C.filter (fun b => match b with
    | .edge a b' _ _ _ _ _ => !decide (a = u ∧ b' = v)
    | _ => true)
  have hb_out_of : ∀ b ∈ C, b ∉ edgeStrictBalls C u v → b ∈ out := by
    intro b hbm hbnot
    apply List.mem_filter.mpr; refine ⟨hbm, ?_⟩
    cases b with
    | vertex _ => rfl
    | edge a b' _ _ _ _ _ =>
      by_cases hp : a = u ∧ b' = v
      · exact absurd (List.mem_filter.mpr ⟨hbm, decide_eq_true hp⟩) hbnot
      · simp [hp]
  let δ := minDistToVertex v r out
  have hδ_pos : RatQ.zero < δ := minDistToVertex_pos v hr0 out
  have hδ_le_r : δ ≤ r := minDistToVertex_le v r out
  have hq_pos : RatQ.zero < RatQ.quarter.mul δ :=
    RatQ.mul_pos (by rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.quarter, RatQ.ofInt, RatQ.mkQ]; omega) hδ_pos
  have hhalf_lt : RatQ.half.mul δ < δ := RatQ.half_mul_lt_self hδ_pos
  let lo := r.add (RatQ.quarter.mul δ)
  let hi := (RatQ.one.sub r).add (RatQ.half.mul δ)
  have hlo_nn : RatQ.zero ≤ lo :=
    RatQ.le_trans (RatQ.le_of_lt hr0) (RatQ.le_add_of_nonneg_right r (RatQ.le_of_lt hq_pos))
  have hhi_lt_one : hi < RatQ.one := by
    have h1 : (RatQ.one.sub r).add (RatQ.half.mul δ) < (RatQ.one.sub r).add δ := RatQ.add_lt_add_left hhalf_lt
    have h2 : (RatQ.one.sub r).add δ ≤ (RatQ.one.sub r).add r := RatQ.add_le_add (RatQ.le_refl _) hδ_le_r
    exact RatQ.lt_of_lt_of_le h1 (RatQ.le_trans h2 (RatQ.sub_add_cancel_le r RatQ.one))
  have hhi_le : hi ≤ RatQ.one := RatQ.le_of_lt hhi_lt_one
  have hdiff_ge : (RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ) ≤ hi.sub lo := by
    have ha := RatQ.add_swap4_le (RatQ.one.sub (r.add r)) (RatQ.quarter.mul δ) r (RatQ.quarter.mul δ)
    exact (RatQ.add_le_of_le_sub _ lo hi).mp
      (RatQ.le_trans ha (RatQ.add_le_add (RatQ.one_sub_two_r_add_r_le r) (RatQ.quarter_mul_double_le_half δ)))
  have hlo_hi : lo ≤ hi := by
    have h0 : RatQ.zero ≤ (RatQ.one.sub (r.add r)).add (RatQ.quarter.mul δ) :=
      RatQ.le_trans (RatQ.le_zero_add _)
        (RatQ.add_le_add (RatQ.zero_le_sub_of_le hr_half_one) (RatQ.le_of_lt hq_pos))
    exact RatQ.le_trans (RatQ.le_zero_add lo)
      (RatQ.le_trans (RatQ.add_le_add (RatQ.le_trans h0 hdiff_ge) (RatQ.le_refl lo))
        (RatQ.sub_add_cancel_le lo hi))
  have h_no_out : ∀ b ∈ C, b ∉ edgeStrictBalls C u v →
      ∀ x : RatQ, lo ≤ x → x ≤ hi → ¬ PtEdgeDistLe G b u v x r := by
    intro b hbm hbnot x hxlo hxhi hcov
    have hbou := hb_out_of b hbm hbnot
    rcases hcov with hfirst | hsec
    · cases b with
      | vertex _ => exact hfirst
      | edge a b' _ _ _ _ _ =>
        exact hbnot (List.mem_filter.mpr ⟨hbm, decide_eq_true ⟨hfirst.1, hfirst.2.1⟩⟩)
    · rcases hsec with ⟨c, dc, m, hed, hdist⟩
      have hdc : RatQ.zero ≤ dc := by
        cases b with
        | vertex _ => dsimp [EndDist] at hed; exact hed.2 ▸ RatQ.le_refl _
        | edge _ _ _ _ t ht0 ht1 =>
          dsimp [EndDist] at hed
          rcases hed with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact RatQ.le_of_lt ht0
          · exact RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
      rcases hdist with ⟨_, hle⟩ | ⟨hcv, hle⟩
      · have hm0 : RatQ.zero ≤ RatQ.ofInt ↑m := by
          rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt]; omega
        have hx_le_r : x ≤ r := RatQ.le_trans
          (RatQ.le_trans (RatQ.le_zero_add x)
            (RatQ.add_le_add hdc (RatQ.le_trans (RatQ.le_zero_add x)
              (RatQ.add_le_add hm0 (RatQ.le_refl x))))) hle
        exact RatQ.not_le_of_lt (RatQ.lt_of_lt_of_le (RatQ.lt_add_of_pos_right r hq_pos) hxlo) hx_le_r
      · cases m with
        | zero =>
          rw [hasDistLe_zero_iff] at hcv
          cases hb_b : b with
          | vertex y =>
            rw [hb_b, hcv] at hed
            dsimp [EndDist] at hed
            have hyv : y = v := by cases hed.1; rfl
            have hb_v : b = BallPos.vertex v := hb_b.trans (congrArg BallPos.vertex hyv)
            have hyes : hasVtxBall G C v = true := (hasVtxBall_eq_true_iff G C v).mpr (hb_v ▸ hbm)
            rw [hv_miss] at hyes; cases hyes
          | edge a b' _ _ t _ _ =>
            rw [hb_b, hcv] at hed
            have hmin := minDistToVertex_spec v r out (hb_b ▸ hbou) hed
            dsimp at hmin
            have h1 : δ.add (RatQ.one.sub x) ≤ dc.add ((RatQ.ofInt ↑(0 : Nat)).add (RatQ.one.sub x)) :=
              RatQ.add_le_add hmin (RatQ.le_zero_add _)
            have h2 : δ.add (RatQ.one.sub x) ≤ r := RatQ.le_trans h1 hle
            have ha1 : r.add hi ≤ (r.add (RatQ.one.sub r)).add (RatQ.half.mul δ) :=
              RatQ.add_assoc_symm_le r (RatQ.one.sub r) (RatQ.half.mul δ)
            have ha2 : (r.add (RatQ.one.sub r)).add (RatQ.half.mul δ) ≤ RatQ.one.add (RatQ.half.mul δ) :=
              RatQ.add_le_add (RatQ.le_trans (RatQ.add_comm_le _ _) (RatQ.sub_add_cancel_le r RatQ.one))
                (RatQ.le_refl _)
            have ha : r.add hi < δ.add RatQ.one :=
              RatQ.lt_of_le_of_lt (RatQ.le_trans ha1 ha2)
                (RatQ.lt_congr_right (RatQ.add_comm_eq RatQ.one δ) (RatQ.add_lt_add_left hhalf_lt))
            have hr_lt : r < δ.add (RatQ.one.sub hi) :=
              RatQ.lt_of_lt_of_le (RatQ.lt_sub_iff_add_lt.mpr ha) (RatQ.add_sub_assoc_le δ RatQ.one hi)
            exact RatQ.not_le_of_lt
              (RatQ.lt_of_lt_of_le hr_lt (RatQ.add_le_add (RatQ.le_refl δ) (RatQ.sub_mono_right hxhi))) h2
        | succ m' =>
          have hm1 : RatQ.one ≤ RatQ.ofInt ↑(m' + 1) := by
            rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt]; omega
          have h1x_pos : RatQ.zero < RatQ.one.sub x :=
            RatQ.zero_lt_sub_of_lt (RatQ.lt_of_le_of_lt hxhi hhi_lt_one)
          have hlt_one : RatQ.one < dc.add ((RatQ.ofInt ↑(m' + 1)).add (RatQ.one.sub x)) :=
            RatQ.lt_of_lt_of_le (RatQ.lt_of_le_of_lt hm1 (RatQ.lt_add_of_pos_right _ h1x_pos))
              (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add hdc (RatQ.le_refl _)))
          exact RatQ.not_le_of_lt hr_lt_one (RatQ.lt_of_lt_of_le hlt_one hle |> RatQ.le_of_lt)
  exact RatQ.missing_vtx_count_ge hk hδ_pos (RatQ.le_trans hdiff_ge
    (edgeStrictBalls_interval_cover G hk C u v hadj hlt lo hi hlo_nn hhi_le hlo_hi hc h_no_out))

private theorem edgeStrictBalls_missing_vtx {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (C : List (BallPos G)) (u v : Fin n) (hadj : G.adj u v = true) (hlt : u.val < v.val)
    (hc : IsRCover G (RatQ.mkQ 1 (2 * k)) C)
    (hmiss : hasVtxBall G C u = false ∨ hasVtxBall G C v = false) :
    k ≤ (edgeStrictBalls C u v).length := by
  rcases hmiss with hu | hv
  · exact edgeStrictBalls_missing_u G hk C u v hadj hlt hc hu
  · exact edgeStrictBalls_missing_v G hk C u v hadj hlt hc hv

private theorem nodup_ordered_pairs_bound {n : Nat} :
    ∀ (vs : List (Fin n)) (l : List (Fin n × Fin n)),
      vs.Nodup → l.Nodup →
      (∀ e ∈ l, e.1.val < e.2.val ∧ e.1 ∈ vs ∧ e.2 ∈ vs) →
      2 * l.length ≤ vs.length * (vs.length - 1)
  | [], l, _, _, hl => by
    cases l with
    | nil => simp
    | cons e _ => exact absurd (hl e List.mem_cons_self).2.1 List.not_mem_nil
  | w :: ws, l, hnd_vs, hnd_l, hl => by
    rcases List.nodup_cons.mp hnd_vs with ⟨hw_not, hnd_ws⟩
    let isW : Fin n × Fin n → Bool := fun e => decide (e.1 = w ∨ e.2 = w)
    let lW := l.filter isW
    let lRest := l.filter (fun e => !isW e)
    have hsplit : lW.length + lRest.length = l.length := by
      rw [length_filter_eq_countP, length_filter_eq_countP]
      exact countP_complement isW l
    have hlRest : 2 * lRest.length ≤ ws.length * (ws.length - 1) := by
      apply nodup_ordered_pairs_bound ws lRest hnd_ws (nodup_filter _ hnd_l)
      intro e he
      rcases List.mem_filter.mp he with ⟨hel, hnot⟩
      have he_spec := hl e hel
      have hnot' : ¬ (e.1 = w ∨ e.2 = w) := by
        intro hor
        have h1 : decide (e.1 = w ∨ e.2 = w) = true := decide_eq_true hor
        have hf : (!decide (e.1 = w ∨ e.2 = w)) = false := by rw [h1]; rfl
        rw [hf] at hnot; cases hnot
      refine ⟨he_spec.1, ?_, ?_⟩
      · rcases List.mem_cons.mp he_spec.2.1 with h1 | hw'
        · exact absurd (Or.inl h1) hnot'
        · exact hw'
      · rcases List.mem_cons.mp he_spec.2.2 with h2 | hw'
        · exact absurd (Or.inr h2) hnot'
        · exact hw'
    have hlW : lW.length ≤ ws.length := by
      let proj : Fin n × Fin n → Fin n := fun e => if e.1 = w then e.2 else e.1
      have hlen : (lW.map proj).length = lW.length := List.length_map _
      rw [← hlen]
      apply length_le_of_subset_nodup
      · apply nodup_map_of_injOn _ (nodup_filter _ hnd_l)
        intro e1 he1 e2 he2 hpeq
        rcases List.mem_filter.mp he1 with ⟨he1l, he1w⟩
        rcases List.mem_filter.mp he2 with ⟨he2l, he2w⟩
        have h1_lt := (hl e1 he1l).1
        have h2_lt := (hl e2 he2l).1
        rcases decide_eq_true_iff.mp he1w with h1a | h1b <;>
          rcases decide_eq_true_iff.mp he2w with h2a | h2b
        · have hne1 : e1.1 = w := h1a
          have hne2 : e2.1 = w := h2a
          dsimp [proj] at hpeq; simp [hne1, hne2] at hpeq
          exact Prod.ext (hne1.trans hne2.symm) hpeq
        · have hne2 : e2.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h2b] at h2_lt; exact h2_lt)
          dsimp [proj] at hpeq; simp [h1a, hne2] at hpeq
          exfalso
          have hgt : w.val < e1.2.val := h1a ▸ h1_lt
          have hlt2 : e2.1.val < w.val := h2b ▸ h2_lt
          rw [hpeq] at hgt
          exact Nat.lt_asymm hgt hlt2
        · have hne1 : e1.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h1b] at h1_lt; exact h1_lt)
          dsimp [proj] at hpeq; simp [hne1, h2a] at hpeq
          exfalso
          have hlt1 : e1.1.val < w.val := h1b ▸ h1_lt
          have hgt2 : w.val < e2.2.val := h2a ▸ h2_lt
          rw [hpeq] at hlt1
          exact Nat.lt_asymm hlt1 hgt2
        · have hne1 : e1.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h1b] at h1_lt; exact h1_lt)
          have hne2 : e2.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h2b] at h2_lt; exact h2_lt)
          dsimp [proj] at hpeq; simp [hne1, hne2] at hpeq
          exact Prod.ext hpeq (h1b.trans h2b.symm)
      · intro z hz
        rcases List.mem_map.mp hz with ⟨e, he, rfl⟩
        rcases List.mem_filter.mp he with ⟨hel, hew⟩
        have he_spec := hl e hel
        rcases decide_eq_true_iff.mp hew with h1a | h1b
        · dsimp [proj]; simp [h1a]
          rcases List.mem_cons.mp he_spec.2.2 with heq | hmem
          · exfalso; have hlt := he_spec.1; rw [h1a, heq] at hlt; exact Nat.lt_irrefl _ hlt
          · exact hmem
        · have hne : e.1 ≠ w := fun h => Nat.lt_irrefl w.val (by rw [h, h1b] at he_spec; exact he_spec.1)
          dsimp [proj]; simp [hne]
          rcases List.mem_cons.mp he_spec.2.1 with heq | hmem
          · exact absurd heq hne
          · exact hmem
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hmul : (ws.length + 1) * ws.length = 2 * ws.length + ws.length * (ws.length - 1) := by
      cases ws with
      | nil => simp
      | cons _ ts =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]; omega
    omega

/-- **Theorem (§3.2.1 Exact `K_n` Values for `r = 1/(2k)`)**:
    For every `n ≥ 3` and `k ≥ 1`, letting `m = n*(n-1)/2 = (edgeList (CompleteGraph n)).length`
    and `r = 1/(2k)`:
    (1) `α_r(Γ(K_n)) = k * m`;
    (2) `β_r(Γ(K_n)) = n + (k - 1) * m`. -/
theorem small_r_complete_exact {n k : Nat} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    let G := CompleteGraph n
    let r := RatQ.mkQ 1 (2 * k)
    let m := (edgeList G).length
    ((∃ S : List (BallPos G), IsRIndepSet G r S ∧ S.length = k * m) ∧
     (∀ S : List (BallPos G), IsRIndepSet G r S → S.length ≤ k * m)) ∧
    ((∃ C : List (BallPos G), IsRCover G r C ∧ C.length = n + (k - 1) * m) ∧
     (∀ C : List (BallPos G), IsRCover G r C → n + (k - 1) * m ≤ C.length)) := by
  intro G r m
  refine ⟨⟨small_r_indep_lower_bound G hk, fun S hS => ?_⟩,
    ⟨small_r_cover_upper_bound G hk, fun C hC => ?_⟩⟩
  · exact small_r_indep_upper_bound G (fun v => by rw [deg_completeGraph]; omega) hk S hS
  · let V0 := (List.finRange n).filter (hasVtxBall G C)
    let s := V0.length
    have hs_le : s ≤ n := by
      dsimp [s, V0]; rw [length_filter_eq_countP]
      calc (List.finRange n).countP (hasVtxBall G C)
          ≤ (List.finRange n).length := countP_le_length _ _
        _ = n := List.length_finRange
    let isBoth : Fin n × Fin n → Bool := fun e => hasVtxBall G C e.1 && hasVtxBall G C e.2
    let eBoth := (edgeList G).filter isBoth
    have heBoth_bound : 2 * eBoth.length ≤ s * (s - 1) := by
      apply nodup_ordered_pairs_bound V0 eBoth (nodup_filter _ (List.nodup_finRange n))
        (nodup_filter _ (nodup_edgeList G))
      intro e he
      rcases List.mem_filter.mp he with ⟨hel, heb⟩
      rcases Bool.and_eq_true_iff.mp heb with ⟨h1, h2⟩
      exact ⟨((mem_edgeList_iff G e).mp hel).1,
        List.mem_filter.mpr ⟨List.mem_finRange e.1, h1⟩,
        List.mem_filter.mpr ⟨List.mem_finRange e.2, h2⟩⟩
    have hedge_sum : ((edgeList G).map (fun e => (edgeStrictBalls C e.1 e.2).length)).sum ≥
        ((edgeList G).map (fun e => (k - 1) + (if isBoth e then 0 else 1))).sum := by
      apply sum_map_le_sum_map
      intro e he
      have hes := (mem_edgeList_iff G e).mp he
      by_cases hb : isBoth e = true
      · simp only [hb, ↓reduceIte, Nat.add_zero]
        exact edgeStrictBalls_both_vtx G hk C e.1 e.2 hes.2 hes.1 hC
      · have hbf : isBoth e = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hmiss : hasVtxBall G C e.1 = false ∨ hasVtxBall G C e.2 = false := by
          dsimp [isBoth] at hbf
          by_cases h1 : hasVtxBall G C e.1 = true
          · right; by_cases h2 : hasVtxBall G C e.2 = true
            · simp [h1, h2] at hbf
            · exact Bool.eq_false_iff.mpr h2
          · left; exact Bool.eq_false_iff.mpr h1
        have hk_le := edgeStrictBalls_missing_vtx G hk C e.1 e.2 hes.2 hes.1 hC hmiss
        omega
    have hsplit_sum : ((edgeList G).map (fun e => (k - 1) + (if isBoth e then 0 else 1))).sum =
        (k - 1) * m + (m - eBoth.length) := by
      have h2 : ((edgeList G).map (fun _ => k - 1)).sum = (k - 1) * m := by
        rw [sum_map_const]; exact Nat.mul_comm _ _
      have h3 : ((edgeList G).map (fun e => if isBoth e = true then 0 else 1)).sum =
          (edgeList G).countP (fun e => !isBoth e) := by
        rw [← sum_map_ite_one (edgeList G) (fun e => !isBoth e)]
        apply congrArg List.sum; apply List.map_congr_left; intro e _
        by_cases h : isBoth e = true <;> simp [h]
      have hcomp := countP_complement isBoth (edgeList G)
      have heB_eq : eBoth.length = (edgeList G).countP isBoth := length_filter_eq_countP _ _
      rw [sum_map_add (edgeList G) (fun _ => k - 1) (fun e => if isBoth e = true then 0 else 1), h2, h3]
      congr 1
      dsimp [m]; rw [heB_eq]; omega
    have hcount := count_disjoint_edgeStrictBalls G C
    have hs_eq : ((List.finRange n).filter (hasVtxBall G C)).length = s := rfl
    rw [hs_eq] at hcount
    have hm2 : 2 * m = n * (n - 1) := complete_edgeList_length n
    have hquad : 2 * n ≤ 2 * s + 2 * (m - eBoth.length) := by
      have hss_le : s * (s - 1) ≤ n * (n - 1) :=
        Nat.mul_le_mul hs_le (Nat.sub_le_sub_right hs_le 1)
      have h_two_d : 2 * (n - s) ≤ n * (n - 1) - s * (s - 1) := by
        let d := n - s
        have hnd : n = s + d := (Nat.add_sub_of_le hs_le).symm
        have hge2 : d = 0 ∨ 2 ≤ 2 * s + d - 1 := by
          by_cases hd0 : d = 0
          · exact Or.inl hd0
          · right; by_cases hs0 : s = 0 <;> omega
        have hid : (s + d) * (s + d - 1) = s * (s - 1) + d * (2 * s + d - 1) := by
          cases s with
          | zero => simp
          | succ s' =>
            have hsub1 : s' + 1 + d - 1 = s' + d := by omega
            rw [hsub1]
            simp only [Nat.add_sub_cancel]
            have ha : 2 * (s' + 1) + d - 1 = s' + (s' + d) + 1 := by omega
            rw [ha]
            have h1 : (s' + 1 + d) * (s' + d) = (s' + 1) * (s' + d) + d * (s' + d) := Nat.add_mul _ _ _
            have h2 : (s' + 1) * (s' + d) = (s' + 1) * s' + (s' + 1) * d := Nat.mul_add _ _ _
            have h2b : d * (s' + d) = d * s' + d * d := Nat.mul_add _ _ _
            have h3 : (s' + 1) * d = s' * d + d := by rw [Nat.add_mul, Nat.one_mul]
            have h4 : d * (s' + (s' + d) + 1) = d * s' + d * s' + d * d + d := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
            rw [h1, h2, h2b, h3, h4, Nat.mul_comm s' d]; omega
        have hd_bound : 2 * d ≤ d * (2 * s + d - 1) := by
          rcases hge2 with hd0 | hg
          · rw [hd0]; simp
          · calc 2 * d = d * 2 := by ac_rfl
              _ ≤ d * (2 * s + d - 1) := Nat.mul_le_mul_left d hg
        have hnn_eq : n * (n - 1) = s * (s - 1) + d * (2 * s + d - 1) := by rw [hnd, hid]
        have hstep : s * (s - 1) + 2 * d ≤ n * (n - 1) := by
          rw [hnn_eq]; exact Nat.add_le_add_left hd_bound _
        omega
      have he_le_m : eBoth.length ≤ m := by
        dsimp [eBoth, m]
        rw [length_filter_eq_countP]
        exact countP_le_length _ _
      have h2m_sub : 2 * n - 2 * s ≤ 2 * m - 2 * eBoth.length := by omega
      omega
    have hfin : s + ((k - 1) * m + (m - eBoth.length)) ≤ C.length := by omega
    have hsn : n ≤ s + (m - eBoth.length) := by omega
    omega

/-! ## Section 18: Continuous Covering / `β_r` Reductions (§3.2.4) -/

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedupList xs then dedupList xs else x :: dedupList xs

theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ dedupList l ↔ x ∈ l
  | [] => by simp [dedupList]
  | y :: ys => by
      dsimp [dedupList]
      by_cases hy : y ∈ dedupList ys
      · simp only [hy, ↓reduceIte, List.mem_cons]
        constructor
        · intro hx; exact Or.inr (mem_dedupList.mp hx)
        · intro hx; rcases hx with rfl | hys
          · exact hy
          · exact mem_dedupList.mpr hys
      · simp only [hy, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => h.imp id mem_dedupList.mp, fun h => h.imp id mem_dedupList.mpr⟩

theorem nodup_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte]; exact nodup_dedupList xs
      · simp only [hx, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hx, nodup_dedupList xs⟩

theorem dedupList_length_le {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).length ≤ l.length
  | [] => by simp [dedupList]
  | x :: xs => by
      dsimp [dedupList]
      have ih := dedupList_length_le xs
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte]; omega
      · simp only [hx, ↓reduceIte, List.length_cons]; omega

private theorem ptDistLe_mono {n : Nat} {G : SimpleGraph n} {p q : BallPos G} {r₁ r₂ : RatQ}
    (hr : r₁ ≤ r₂) (h : PtDistLe G p q r₁) : PtDistLe G p q r₂ := by
  rcases h with h1 | ⟨a, b, k, da, db, had, hpa, hqb, hle⟩
  · left
    cases p <;> cases q
    all_goals try exact False.elim h1
    exact ⟨h1.1, h1.2.1, RatQ.le_trans h1.2.2 hr⟩
  · exact Or.inr ⟨a, b, k, da, db, had, hpa, hqb, RatQ.le_trans hle hr⟩

private theorem ptEdgeDistLe_mono {n : Nat} {G : SimpleGraph n} {b : BallPos G} {u v : Fin n}
    {x r₁ r₂ : RatQ} (hr : r₁ ≤ r₂) (h : PtEdgeDistLe G b u v x r₁) :
    PtEdgeDistLe G b u v x r₂ := by
  rcases h with h1 | ⟨a, da, k, hed, hdist⟩
  · left
    cases b with
    | vertex _ => exact False.elim h1
    | edge _ _ _ _ _ _ _ => exact ⟨h1.1, h1.2.1, RatQ.le_trans h1.2.2 hr⟩
  · right
    refine ⟨a, da, k, hed, ?_⟩
    rcases hdist with ⟨ha, hle⟩ | ⟨ha, hle⟩
    · exact Or.inl ⟨ha, RatQ.le_trans hle hr⟩
    · exact Or.inr ⟨ha, RatQ.le_trans hle hr⟩

theorem isRCover_mono_r {n : Nat} {G : SimpleGraph n} {r₁ r₂ : RatQ} {C : List (BallPos G)}
    (hr : r₁ ≤ r₂) (hc : IsRCover G r₁ C) : IsRCover G r₂ C :=
  ⟨fun v => let ⟨b, hb, hd⟩ := hc.1 v; ⟨b, hb, ptDistLe_mono hr hd⟩,
   fun u v hadj hlt x hx0 hx1 =>
     let ⟨b, hb, hd⟩ := hc.2 u v hadj hlt x hx0 hx1; ⟨b, hb, ptEdgeDistLe_mono hr hd⟩⟩

private theorem hasDistLe_pendBase_dom {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    {d o : Fin n} (hdom : d = o ∨ G.adj d o = true) :
    ∃ m : Nat, m ≤ 1 ∧ HasDistLe (PendantGraph G k hk) (pendBase d) (pendBase o) m := by
  rcases hdom with rfl | hadj
  · exact ⟨0, by omega, HasDistLe.refl _ 0⟩
  · refine ⟨1, by omega, HasDistLe.step ?_ (HasDistLe.refl _ 0)⟩
    dsimp [PendantGraph, pendantAdj, pendBase]
    simp only [d.isLt, o.isLt]
    exact hadj

private theorem pendantAdj_nonbase_same_owner {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    {u v : Fin ((k + 1) * n)} (hadj : (PendantGraph G k hk).adj u v = true)
    (hnb : ¬ (u.val < n ∧ v.val < n)) :
    pendOwner hk u = pendOwner hk v := by
  dsimp [PendantGraph, pendantAdj] at hadj
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · exact absurd ⟨hu, hv⟩ hnb
  · simp [hu, hv] at hadj
    apply Fin.ext; dsimp [pendOwner]; simp [hu, hv]; exact hadj.2.symm
  · simp [hu, hv] at hadj
    apply Fin.ext; dsimp [pendOwner]; simp [hu, hv]; exact hadj.2
  · simp [hu, hv] at hadj
    apply Fin.ext; dsimp [pendOwner]; simp [hu, hv]; exact hadj.1

private theorem pendant_edge_depth_step {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    {u v : Fin ((k + 1) * n)} (hadj : (PendantGraph G k hk).adj u v = true)
    (hnb : ¬ (u.val < n ∧ v.val < n)) :
    (pendDepth u + 1 = pendDepth v ∧ pendDepth u ≤ k - 1) ∨
    (pendDepth v + 1 = pendDepth u ∧ pendDepth v ≤ k - 1) := by
  have hdu_le := pendDepth_le hk u
  have hdv_le := pendDepth_le hk v
  dsimp [PendantGraph, pendantAdj] at hadj
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · exact absurd ⟨hu, hv⟩ hnb
  · simp [hu, hv] at hadj
    left
    have h1 : pendDepth u = 0 := by dsimp [pendDepth]; simp [hu]
    have h2 : pendDepth v = 1 := by dsimp [pendDepth]; simp [hv, hadj.1]
    omega
  · simp [hu, hv] at hadj
    right
    have h1 : pendDepth u = 1 := by dsimp [pendDepth]; simp [hu, hadj.1]
    have h2 : pendDepth v = 0 := by dsimp [pendDepth]; simp [hv]
    omega
  · simp [hu, hv] at hadj
    have h1 : pendDepth u = (u.val - n) % k + 1 := by dsimp [pendDepth]; simp [hu]
    have h2 : pendDepth v = (v.val - n) % k + 1 := by dsimp [pendDepth]; simp [hv]
    rcases hadj.2 with hup | hdn
    · left; omega
    · right; omega

private theorem rat_le_of_add_pos_le_nat {m k : Nat} {d : RatQ}
    (hd : RatQ.zero < d) (h : d.add (RatQ.ofInt ↑m) ≤ RatQ.ofInt ↑k) : m + 1 ≤ k := by
  rw [RatQ.lt_iff] at hd; dsimp [RatQ.zero, RatQ.ofInt] at hd
  rw [RatQ.le_iff] at h; dsimp [RatQ.add, RatQ.ofInt] at h; push_cast at h
  have hd0 : 0 < d.num := by simp only [Int.zero_mul, Int.mul_one] at hd; exact hd
  have hden := RatQ.den_int_pos d
  simp only [Int.mul_one] at h
  have h1 : (1 : Int) + (m : Int) * (d.den : Int) ≤ (k : Int) * (d.den : Int) := by
    have : d.num ≥ 1 := hd0
    omega
  have h2 : (m : Int) * (d.den : Int) < (k : Int) * (d.den : Int) := by omega
  have h3 := Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hden)
  omega

private theorem nat_le_of_rat_add_le_nat {m k : Nat} {d : RatQ}
    (hd : RatQ.zero ≤ d) (h : d.add (RatQ.ofInt ↑m) ≤ RatQ.ofInt ↑k) : m ≤ k := by
  rw [RatQ.le_iff] at hd h; dsimp [RatQ.zero, RatQ.add, RatQ.ofInt] at hd h; push_cast at h
  have hd0 : 0 ≤ d.num := by simp only [Int.zero_mul, Int.mul_one] at hd; exact hd
  have hden := RatQ.den_int_pos d
  simp only [Int.mul_one] at h
  have h1 : (m : Int) * (d.den : Int) ≤ d.num + (m : Int) * (d.den : Int) := by omega
  have h2 : (m : Int) * (d.den : Int) ≤ (k : Int) * (d.den : Int) := Int.le_trans h1 h
  have h3 := Int.le_of_mul_le_mul_right h2 hden
  omega

private theorem rat_zero_add_nat_add_unit_le (m k : Nat) {x : RatQ}
    (hx : x ≤ RatQ.one) (hmk : m + 1 ≤ k) :
    RatQ.zero.add ((RatQ.ofInt ↑m).add x) ≤ RatQ.ofInt ↑k := by
  have hm' : RatQ.ofInt ↑m ≤ RatQ.ofInt ↑(k - 1) := RatQ.ofInt_le_of_nat_le (by omega)
  have h1 : (RatQ.ofInt ↑m).add x ≤ (RatQ.ofInt ↑(k - 1)).add RatQ.one :=
    RatQ.add_le_add hm' hx
  have h2 : (RatQ.ofInt ↑(k - 1)).add RatQ.one ≤ RatQ.ofInt ↑k := by
    rw [RatQ.le_iff]; dsimp [RatQ.add, RatQ.one, RatQ.ofInt]; push_cast; omega
  exact RatQ.le_trans (RatQ.zero_add_le _) (RatQ.le_trans h1 h2)

private theorem pendant_cover_of_domSet {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (D : List (Fin n)) (hD : IsDomSet G D) :
    ∃ C : List (BallPos (PendantGraph G k hk)),
      IsRCover (PendantGraph G k hk) (RatQ.ofInt ↑(k + 1)) C ∧ C.length = D.length := by
  let C : List (BallPos (PendantGraph G k hk)) := D.map (fun d => BallPos.vertex (pendBase d))
  refine ⟨C, ⟨?_, ?_⟩, List.length_map _⟩
  · intro x
    let o := pendOwner hk x
    rcases hD.2 o with ⟨d, hdD, hdom⟩
    rcases hasDistLe_pendBase_dom G hk hdom with ⟨m, hm1, hm_dist⟩
    have hx_dist := hasDistLe_trans hm_dist (hasDistLe_symm (pendBase_hasDist_to_self G hk x))
    refine ⟨BallPos.vertex (pendBase d), List.mem_map.mpr ⟨d, hdD, rfl⟩,
      Or.inr ⟨x, pendBase d, m + pendDepth x, RatQ.zero, RatQ.zero,
        hasDistLe_symm hx_dist, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩⟩
    have hdx := pendDepth_le hk x
    rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.add, RatQ.ofInt]; push_cast; omega
  · intro u v hadj _ x hx0 hx1
    by_cases hbase : u.val < n ∧ v.val < n
    · let o₁ : Fin n := ⟨u.val, hbase.1⟩
      have hu_eq : pendBase o₁ = u := Fin.ext rfl
      rcases hD.2 o₁ with ⟨d, hdD, hdom⟩
      rcases hasDistLe_pendBase_dom G hk hdom with ⟨m, hm1, hm_dist⟩
      rw [hu_eq] at hm_dist
      refine ⟨BallPos.vertex (pendBase d), List.mem_map.mpr ⟨d, hdD, rfl⟩,
        Or.inr ⟨pendBase d, RatQ.zero, m, ⟨rfl, rfl⟩, Or.inl ⟨hm_dist, ?_⟩⟩⟩
      exact rat_zero_add_nat_add_unit_le m (k + 1) hx1 (by omega)
    · have h_same := pendantAdj_nonbase_same_owner G hk hadj hbase
      rcases hD.2 (pendOwner hk u) with ⟨d, hdD, hdom⟩
      rcases hasDistLe_pendBase_dom G hk hdom with ⟨m, hm1, hm_dist⟩
      rcases pendant_edge_depth_step G hk hadj hbase with ⟨_, hdu⟩ | ⟨_, hdv⟩
      · have hdist_u := hasDistLe_trans hm_dist (hasDistLe_symm (pendBase_hasDist_to_self G hk u))
        refine ⟨BallPos.vertex (pendBase d), List.mem_map.mpr ⟨d, hdD, rfl⟩,
          Or.inr ⟨pendBase d, RatQ.zero, m + pendDepth u, ⟨rfl, rfl⟩, Or.inl ⟨hdist_u, ?_⟩⟩⟩
        exact rat_zero_add_nat_add_unit_le (m + pendDepth u) (k + 1) hx1 (by omega)
      · have hdist_v : HasDistLe (PendantGraph G k hk) (pendBase d) v (m + pendDepth v) := by
          have hb := hasDistLe_symm (pendBase_hasDist_to_self G hk v)
          rw [← h_same] at hb
          exact hasDistLe_trans hm_dist hb
        refine ⟨BallPos.vertex (pendBase d), List.mem_map.mpr ⟨d, hdD, rfl⟩,
          Or.inr ⟨pendBase d, RatQ.zero, m + pendDepth v, ⟨rfl, rfl⟩, Or.inr ⟨hdist_v, ?_⟩⟩⟩
        exact rat_zero_add_nat_add_unit_le (m + pendDepth v) (k + 1) (RatQ.sub_le_self RatQ.one hx0) (by omega)

private theorem pendant_tip_dom_step {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k)
    (w : Fin n) (a : Fin ((k + 1) * n)) {m : Nat} (hm : m ≤ k + 1)
    (hdist : HasDistLe (PendantGraph G k hk) (pendV w ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) a m) :
    pendOwner hk a = w ∨ G.adj (pendOwner hk a) w = true := by
  have how : pendOwner hk (pendV w ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) = w :=
    pendOwner_pendV hk w _
  have hdw : pendDepth (pendV w ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) = k := by
    rw [pendDepth_pendV]; dsimp; omega
  rcases pendant_hasDistLe_proj G hk hdist with ⟨heq, _⟩ | ⟨kG, hkG1, hG, hsum⟩
  · rw [how] at heq; exact Or.inl heq.symm
  · rw [how] at hG; rw [hdw] at hsum
    have hkG_eq1 : kG = 1 := by omega
    subst hkG_eq1
    rcases hasDistLe_one_iff.mp hG with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr (G.symm w (pendOwner hk a) ▸ hadj)

/-- **Theorem (§3.2.4 Exact Integer `β_r` Reduction)**:
    For every `k ≥ 1` and `r = k + 1`, `β_{k+1}(Γ(G^{+k})) = γ(G)` exactly. -/
theorem pendant_beta_int_exact {n k : Nat} (G : SimpleGraph n) (hk : 1 ≤ k) :
    (∀ D : List (Fin n), IsDomSet G D →
      ∃ C : List (BallPos (PendantGraph G k hk)),
        IsRCover (PendantGraph G k hk) (RatQ.ofInt ↑(k + 1)) C ∧ C.length = D.length) ∧
    (∀ C : List (BallPos (PendantGraph G k hk)),
      IsRCover (PendantGraph G k hk) (RatQ.ofInt ↑(k + 1)) C →
      ∃ D : List (Fin n), IsDomSet G D ∧ D.length ≤ C.length) := by
  refine ⟨fun D hD => pendant_cover_of_domSet G hk D hD, fun C hC => ?_⟩
  let ownerOf : BallPos (PendantGraph G k hk) → Fin n
    | .vertex x => pendOwner hk x
    | .edge u _ _ _ _ _ _ => pendOwner hk u
  let D := dedupList (C.map ownerOf)
  refine ⟨D, ⟨nodup_dedupList _, fun w => ?_⟩,
    Nat.le_trans (dedupList_length_le _) (Nat.le_of_eq (List.length_map _))⟩
  let tip := pendV w ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  rcases hC.1 tip with ⟨b, hb_mem, hb_cov⟩
  rcases hb_cov with hfl | ⟨a_t, a_b, m, da, db, hdist, hed_t, hed_b, hle⟩
  · exact absurd hfl (by cases b <;> exact id)
  · dsimp [EndDist] at hed_t
    rcases hed_t with ⟨rfl, rfl⟩
    have h0db : db.add (RatQ.ofInt ↑m) ≤ RatQ.ofInt ↑(k + 1) := by
      have h1 : db.add (RatQ.ofInt ↑m) ≤ (RatQ.ofInt ↑m).add db := RatQ.add_comm_le _ _
      exact RatQ.le_trans h1 (RatQ.le_trans (RatQ.le_zero_add _) hle)
    cases hb_b : b with
    | vertex y =>
      rw [hb_b] at hed_b
      dsimp [EndDist] at hed_b
      rcases hed_b with ⟨rfl, rfl⟩
      have hm_le : m ≤ k + 1 := nat_le_of_rat_add_le_nat (RatQ.le_refl _) h0db
      refine ⟨ownerOf b, mem_dedupList.mpr (List.mem_map.mpr ⟨b, hb_mem, rfl⟩), ?_⟩
      rw [hb_b]; exact pendant_tip_dom_step G hk w y hm_le hdist
    | edge u v hadj hlt t ht0 ht1 =>
      rw [hb_b] at hed_b
      have hdb_pos : RatQ.zero < db := by
        dsimp [EndDist] at hed_b
        rcases hed_b with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ht0
        · exact RatQ.zero_lt_sub_of_lt ht1
      by_cases hbase : u.val < n ∧ v.val < n
      · have hm_le : m ≤ k := by
          have h1 := rat_le_of_add_pos_le_nat hdb_pos h0db
          omega
        have hdw : pendDepth tip = k := by
          dsimp [tip]; rw [pendDepth_pendV]; dsimp; omega
        have how : pendOwner hk tip = w := pendOwner_pendV hk w _
        have h_eq : pendOwner hk a_b = w := by
          have hda_depth : pendDepth a_b = 0 := by
            dsimp [EndDist] at hed_b
            rcases hed_b with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · dsimp [pendDepth]; simp [hbase.1]
            · dsimp [pendDepth]; simp [hbase.2]
          rcases pendant_hasDistLe_proj G hk hdist with ⟨heq, _⟩ | ⟨kG, hkG1, _, hsum⟩
          · rw [how] at heq; exact heq.symm
          · rw [hdw, hda_depth] at hsum; omega
        refine ⟨ownerOf b, mem_dedupList.mpr (List.mem_map.mpr ⟨b, hb_mem, rfl⟩), ?_⟩
        rw [hb_b]; dsimp [ownerOf]
        dsimp [EndDist] at hed_b
        rcases hed_b with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl h_eq
        · right
          have hu_eq : pendBase (pendOwner hk u) = u := by
            apply Fin.ext; dsimp [pendBase, pendOwner]; simp [hbase.1]
          have hv_eq : pendBase (pendOwner hk v) = v := by
            apply Fin.ext; dsimp [pendBase, pendOwner]; simp [hbase.2]
          have hadj_base : G.adj (pendOwner hk u) (pendOwner hk v) = true := by
            dsimp [PendantGraph, pendantAdj] at hadj
            simp only [hbase.1, hbase.2, ↓reduceDIte] at hadj
            have e1 : (⟨u.val, hbase.1⟩ : Fin n) = pendOwner hk u := by
              apply Fin.ext; dsimp [pendOwner]; simp [hbase.1]
            have e2 : (⟨v.val, hbase.2⟩ : Fin n) = pendOwner hk v := by
              apply Fin.ext; dsimp [pendOwner]; simp [hbase.2]
            rw [← e1, ← e2]; exact hadj
          rw [h_eq] at hadj_base; exact hadj_base
      · have hm_le : m ≤ k + 1 := nat_le_of_rat_add_le_nat (RatQ.le_of_lt hdb_pos) h0db
        have h_same := pendantAdj_nonbase_same_owner G hk hadj hbase
        have h_own : pendOwner hk a_b = pendOwner hk u := by
          dsimp [EndDist] at hed_b
          rcases hed_b with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact h_same.symm
        refine ⟨ownerOf b, mem_dedupList.mpr (List.mem_map.mpr ⟨b, hb_mem, rfl⟩), ?_⟩
        rw [hb_b]; dsimp [ownerOf]; rw [← h_own]
        exact pendant_tip_dom_step G hk w a_b hm_le hdist

/-- **Theorem (§3.2.4 Factor-2 Reduction for `3/2 ≤ r < 2`)**:
    On `G` itself, `γ(G) ≤ β_r(Γ(G))` up to a factor of `2` and `β_r(Γ(G)) ≤ γ(G)`. -/
theorem beta_r_domset_half_to_two {n : Nat} (G : SimpleGraph n) {r : RatQ}
    (hr1 : RatQ.mkQ 3 2 ≤ r) (hr2 : r < RatQ.ofInt 2) :
    (∀ D : List (Fin n), IsDomSet G D →
      ∃ C : List (BallPos G), IsRCover G r C ∧ C.length = D.length) ∧
    (∀ C : List (BallPos G), IsRCover G r C →
      ∃ D : List (Fin n), IsDomSet G D ∧ D.length ≤ 2 * C.length) := by
  refine ⟨fun D hD => ?_, fun C hC => ?_⟩
  · let C : List (BallPos G) := D.map BallPos.vertex
    refine ⟨C, ⟨?_, ?_⟩, List.length_map _⟩
    · intro v
      rcases hD.2 v with ⟨d, hdD, hdom⟩
      have hdist : ∃ m ≤ 1, HasDistLe G v d m := by
        rcases hdom with rfl | hadj
        · exact ⟨0, by omega, HasDistLe.refl _ 0⟩
        · exact ⟨1, by omega, HasDistLe.step (G.symm d v ▸ hadj) (HasDistLe.refl _ 0)⟩
      rcases hdist with ⟨m, hm1, hdm⟩
      refine ⟨BallPos.vertex d, List.mem_map.mpr ⟨d, hdD, rfl⟩,
        Or.inr ⟨v, d, m, RatQ.zero, RatQ.zero, hdm, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩⟩
      exact RatQ.le_trans (by rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.add, RatQ.ofInt, RatQ.mkQ]; push_cast; omega) hr1
    · intro u v hadj _ x hx0 hx1
      by_cases hx_half : x ≤ RatQ.half
      · rcases hD.2 u with ⟨d, hdD, hdom⟩
        have hdist : ∃ m ≤ 1, HasDistLe G d u m := by
          rcases hdom with rfl | hadj_d
          · exact ⟨0, by omega, HasDistLe.refl _ 0⟩
          · exact ⟨1, by omega, HasDistLe.step hadj_d (HasDistLe.refl _ 0)⟩
        rcases hdist with ⟨m, hm1, hdm⟩
        refine ⟨BallPos.vertex d, List.mem_map.mpr ⟨d, hdD, rfl⟩,
          Or.inr ⟨d, RatQ.zero, m, ⟨rfl, rfl⟩, Or.inl ⟨hdm, ?_⟩⟩⟩
        have h32 : RatQ.zero.add ((RatQ.ofInt ↑m).add x) ≤ RatQ.mkQ 3 2 := by
          have hm' : RatQ.ofInt ↑m ≤ RatQ.one := by
            rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt]; omega
          exact RatQ.le_trans (RatQ.zero_add_le _)
            (RatQ.le_trans (RatQ.add_le_add hm' hx_half)
              (by rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.half, RatQ.add, RatQ.ofInt, RatQ.mkQ]; omega))
        exact RatQ.le_trans h32 hr1
      · rcases hD.2 v with ⟨d, hdD, hdom⟩
        have hdist : ∃ m ≤ 1, HasDistLe G d v m := by
          rcases hdom with rfl | hadj_d
          · exact ⟨0, by omega, HasDistLe.refl _ 0⟩
          · exact ⟨1, by omega, HasDistLe.step hadj_d (HasDistLe.refl _ 0)⟩
        rcases hdist with ⟨m, hm1, hdm⟩
        refine ⟨BallPos.vertex d, List.mem_map.mpr ⟨d, hdD, rfl⟩,
          Or.inr ⟨d, RatQ.zero, m, ⟨rfl, rfl⟩, Or.inr ⟨hdm, ?_⟩⟩⟩
        have h1mx : RatQ.one.sub x ≤ RatQ.half := by
          have hx_gt : RatQ.half < x := by
            rcases RatQ.le_or_lt x RatQ.half with h1 | h2
            · exact absurd h1 hx_half
            · exact h2
          exact RatQ.sub_one_le_half_of_half_lt hx_gt
        have h32 : RatQ.zero.add ((RatQ.ofInt ↑m).add (RatQ.one.sub x)) ≤ RatQ.mkQ 3 2 := by
          have hm' : RatQ.ofInt ↑m ≤ RatQ.one := by
            rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt]; omega
          exact RatQ.le_trans (RatQ.zero_add_le _)
            (RatQ.le_trans (RatQ.add_le_add hm' h1mx)
              (by rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.half, RatQ.add, RatQ.ofInt, RatQ.mkQ]; omega))
        exact RatQ.le_trans h32 hr1
  · let endpoints : BallPos G → List (Fin n)
      | .vertex x => [x]
      | .edge u v _ _ _ _ _ => [u, v]
    let D := dedupList (C.flatMap endpoints)
    have hlen : (C.flatMap endpoints).length ≤ 2 * C.length := by
      clear hC D
      induction C with
      | nil => simp
      | cons b bs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hblen : (endpoints b).length ≤ 2 := by cases b <;> simp [endpoints]
        omega
    refine ⟨D, ⟨nodup_dedupList _, fun v => ?_⟩,
      Nat.le_trans (dedupList_length_le _) hlen⟩
    rcases hC.1 v with ⟨b, hb_mem, hb_cov⟩
    rcases hb_cov with hfl | ⟨a_v, a_b, m, da, db, hdist, hed_v, hed_b, hle⟩
    · exact absurd hfl (by cases b <;> exact id)
    · dsimp [EndDist] at hed_v
      rcases hed_v with ⟨rfl, rfl⟩
      have hdb0 : RatQ.zero ≤ db := by
        cases b with
        | vertex _ => dsimp [EndDist] at hed_b; exact hed_b.2 ▸ RatQ.le_refl _
        | edge _ _ _ _ t ht0 ht1 =>
          dsimp [EndDist] at hed_b
          rcases hed_b with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact RatQ.le_of_lt ht0
          · exact RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
      have hm_lt2 : RatQ.ofInt ↑m < RatQ.ofInt 2 := by
        have h1 : RatQ.ofInt ↑m ≤ db.add (RatQ.ofInt ↑m) := RatQ.le_trans (RatQ.le_zero_add _)
          (RatQ.add_le_add hdb0 (RatQ.le_refl _))
        have h2 : db.add (RatQ.ofInt ↑m) ≤ (RatQ.ofInt ↑m).add db := RatQ.add_comm_le _ _
        exact RatQ.lt_of_le_of_lt (RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.le_trans (RatQ.le_zero_add _) hle))) hr2
      have hm1 : m ≤ 1 := by
        rw [RatQ.lt_iff] at hm_lt2; dsimp [RatQ.ofInt] at hm_lt2; omega
      have hab_in : a_b ∈ endpoints b := by
        cases b with
        | vertex x => dsimp [EndDist] at hed_b; rw [hed_b.1]; simp [endpoints]
        | edge u v _ _ _ _ _ =>
          dsimp [EndDist] at hed_b
          rcases hed_b with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [endpoints]
      refine ⟨a_b, mem_dedupList.mpr (List.mem_flatMap.mpr ⟨b, hb_mem, hab_in⟩), ?_⟩
      cases m with
      | zero => rw [hasDistLe_zero_iff] at hdist; exact Or.inl hdist.symm
      | succ m' =>
        have hm0 : m' = 0 := by omega
        subst hm0
        rcases hasDistLe_one_iff.mp hdist with heq | hadj
        · exact Or.inl heq.symm
        · exact Or.inr (G.symm v a_b ▸ hadj)

/-- **Theorem (§3.2.4 General Factor-2 Reduction for `2 ≤ r`)**:
    For every `r ≥ 2`, letting `k = ⌊r⌋ - 1 ≥ 1`, `γ(G)` and `β_r(Γ(G^{+k}))` agree within factor `2`. -/
theorem beta_r_domset_ge_two {n : Nat} (G : SimpleGraph n) {r : RatQ}
    (hr2 : RatQ.ofInt 2 ≤ r) :
    let k := r.num.toNat / r.den - 1
    1 ≤ k ∧
    ∀ hk : 1 ≤ k,
      (∀ D : List (Fin n), IsDomSet G D →
        ∃ C : List (BallPos (PendantGraph G k hk)),
          IsRCover (PendantGraph G k hk) r C ∧ C.length = D.length) ∧
      (∀ C : List (BallPos (PendantGraph G k hk)),
        IsRCover (PendantGraph G k hk) r C →
        ∃ D : List (Fin n), IsDomSet G D ∧ D.length ≤ 2 * C.length) := by
  have hr_num_ge : 2 * (r.den : Int) ≤ r.num := by
    rw [RatQ.le_iff] at hr2; dsimp [RatQ.ofInt] at hr2; simp only [Int.mul_one] at hr2; exact hr2
  have hden := r.hden
  have hr_nn : (0 : Int) ≤ r.num := by omega
  have hr_nat : 2 * r.den ≤ r.num.toNat := by omega
  have hdiv2 : 2 ≤ r.num.toNat / r.den := (Nat.le_div_iff_mul_le hden).mpr hr_nat
  let k := r.num.toNat / r.den - 1
  have hk1 : 1 ≤ k := by omega
  refine ⟨hk1, fun hk => ⟨fun D hD => ?_, fun C hC => ?_⟩⟩
  · have hkp1 : k + 1 ≤ r.num.toNat / r.den := by omega
    have hmul : (k + 1) * r.den ≤ r.num.toNat :=
      Nat.le_trans (Nat.mul_le_mul_right r.den hkp1) (Nat.div_mul_le_self _ _)
    have hr_ge_k1 : RatQ.ofInt ↑(k + 1) ≤ r := by
      rw [RatQ.le_iff]; dsimp [RatQ.ofInt]
      have hxn : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg hr_nn
      have h1 : (((k + 1) * r.den : Nat) : Int) ≤ (r.num.toNat : Int) := Int.ofNat_le.mpr hmul
      rw [Int.natCast_mul, hxn] at h1
      rw [Int.mul_one]
      exact h1
    rcases (pendant_beta_int_exact G hk).1 D hD with ⟨C, hCov, hlen⟩
    exact ⟨C, isRCover_mono_r hr_ge_k1 hCov, hlen⟩
  · have hk2 : r.num.toNat < (k + 2) * r.den := by
      have hlt := Nat.lt_div_mul_add hden (a := r.num.toNat)
      have heq : r.num.toNat / r.den + 1 = k + 2 := by omega
      have hadd : r.num.toNat / r.den * r.den + r.den = (r.num.toNat / r.den + 1) * r.den := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hadd, heq] at hlt; exact hlt
    have hr_lt_k2 : r < RatQ.ofInt ↑(k + 2) := by
      rw [RatQ.lt_iff]; dsimp [RatQ.ofInt]
      have hxn : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg hr_nn
      have h1 : (r.num.toNat : Int) < (((k + 2) * r.den : Nat) : Int) := Int.ofNat_lt.mpr hk2
      rw [Int.natCast_mul, hxn] at h1
      rw [Int.mul_one]
      exact h1
    let ownerEnds : BallPos (PendantGraph G k hk) → List (Fin n)
      | .vertex x => [pendOwner hk x]
      | .edge u v _ _ _ _ _ => [pendOwner hk u, pendOwner hk v]
    let D := dedupList (C.flatMap ownerEnds)
    have hlen : (C.flatMap ownerEnds).length ≤ 2 * C.length := by
      clear hC D
      induction C with
      | nil => simp
      | cons b bs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hblen : (ownerEnds b).length ≤ 2 := by cases b <;> simp [ownerEnds]
        omega
    refine ⟨D, ⟨nodup_dedupList _, fun w => ?_⟩,
      Nat.le_trans (dedupList_length_le _) hlen⟩
    let tip := pendV w ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    rcases hC.1 tip with ⟨b, hb_mem, hb_cov⟩
    rcases hb_cov with hfl | ⟨a_t, a_b, m, da, db, hdist, hed_t, hed_b, hle⟩
    · exact absurd hfl (by cases b <;> exact id)
    · dsimp [EndDist] at hed_t
      rcases hed_t with ⟨rfl, rfl⟩
      have hdb0 : RatQ.zero ≤ db := by
        cases b with
        | vertex _ => dsimp [EndDist] at hed_b; exact hed_b.2 ▸ RatQ.le_refl _
        | edge _ _ _ _ t ht0 ht1 =>
          dsimp [EndDist] at hed_b
          rcases hed_b with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact RatQ.le_of_lt ht0
          · exact RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
      have hm_lt : RatQ.ofInt ↑m < RatQ.ofInt ↑(k + 2) := by
        have h1 : RatQ.ofInt ↑m ≤ db.add (RatQ.ofInt ↑m) := RatQ.le_trans (RatQ.le_zero_add _)
          (RatQ.add_le_add hdb0 (RatQ.le_refl _))
        have h2 : db.add (RatQ.ofInt ↑m) ≤ (RatQ.ofInt ↑m).add db := RatQ.add_comm_le _ _
        exact RatQ.lt_of_le_of_lt (RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.le_trans (RatQ.le_zero_add _) hle))) hr_lt_k2
      have hm_le : m ≤ k + 1 := by
        rw [RatQ.lt_iff] at hm_lt; dsimp [RatQ.ofInt] at hm_lt; omega
      have ha_in : pendOwner hk a_b ∈ ownerEnds b := by
        cases b with
        | vertex x => dsimp [EndDist] at hed_b; rw [hed_b.1]; simp [ownerEnds]
        | edge u v _ _ _ _ _ =>
          dsimp [EndDist] at hed_b
          rcases hed_b with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [ownerEnds]
      exact ⟨pendOwner hk a_b, mem_dedupList.mpr (List.mem_flatMap.mpr ⟨b, hb_mem, ha_in⟩),
        pendant_tip_dom_step G hk w a_b hm_le hdist⟩

/-- **Theorem (§3.2.4 Complete Factor-2 Dominating-Set Reduction for ALL `r ≥ 3/2`)**:
    Covers both `r ∈ [3/2, 2)` on `G` and `r ≥ 2` on `G^{+k}` (`k = ⌊r⌋ - 1 ≥ 1`). -/
theorem beta_r_domset_factor2 {n : Nat} (G : SimpleGraph n) {r : RatQ}
    (hr : RatQ.mkQ 3 2 ≤ r) :
    (r < RatQ.ofInt 2 →
      (∀ D : List (Fin n), IsDomSet G D →
        ∃ C : List (BallPos G), IsRCover G r C ∧ C.length = D.length) ∧
      (∀ C : List (BallPos G), IsRCover G r C →
        ∃ D : List (Fin n), IsDomSet G D ∧ D.length ≤ 2 * C.length)) ∧
    (RatQ.ofInt 2 ≤ r →
      let k := r.num.toNat / r.den - 1
      1 ≤ k ∧
      ∀ hk : 1 ≤ k,
        (∀ D : List (Fin n), IsDomSet G D →
          ∃ C : List (BallPos (PendantGraph G k hk)),
            IsRCover (PendantGraph G k hk) r C ∧ C.length = D.length) ∧
        (∀ C : List (BallPos (PendantGraph G k hk)),
          IsRCover (PendantGraph G k hk) r C →
          ∃ D : List (Fin n), IsDomSet G D ∧ D.length ≤ 2 * C.length)) :=
  ⟨fun hr2 => beta_r_domset_half_to_two G hr hr2, fun hr2 => beta_r_domset_ge_two G hr2⟩


/-! ## Section 19: Planar `(1/2, 3)`-Colorability & Sharp Triangulation Bound (§3.3.2) -/

private def tVal (n r : Nat) : RatQ :=
  RatQ.quarter.add (RatQ.mkQ (r : Int) (8 * (n + 1)) (by omega))

private theorem RatQ.quarter_le_tVal (n r : Nat) : RatQ.quarter ≤ tVal n r := by
  apply RatQ.le_add_of_nonneg_right
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt, RatQ.mkQ]; push_cast; omega

private theorem RatQ.zero_lt_tVal (n r : Nat) : RatQ.zero < tVal n r :=
  RatQ.lt_of_lt_of_le
    (by rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.quarter, RatQ.ofInt, RatQ.mkQ]; omega)
    (RatQ.quarter_le_tVal n r)

private theorem RatQ.tVal_zero_le_quarter (n : Nat) : tVal n 0 ≤ RatQ.quarter := by
  rw [RatQ.le_iff]; dsimp [tVal, RatQ.quarter, RatQ.add, RatQ.mkQ]; push_cast; omega

private theorem RatQ.tVal_lt_threeEighths {n r : Nat} (hr : r ≤ n) :
    tVal n r < RatQ.mkQ 3 8 (by omega) := by
  rw [RatQ.lt_iff]; dsimp [tVal, RatQ.quarter, RatQ.add, RatQ.mkQ]; push_cast
  have h1 : (1 * (8 * ((n : Int) + 1)) + (r : Int) * 4) * 8 =
      (8 * ((n : Int) + 1) + 4 * (r : Int)) * 8 := by ac_rfl
  have h2 : 3 * (4 * (8 * ((n : Int) + 1))) = 12 * (8 * ((n : Int) + 1)) := by
    have ha : (3 : Int) * 4 = 12 := rfl
    calc 3 * (4 * (8 * ((n : Int) + 1))) = (3 * 4) * (8 * ((n : Int) + 1)) := by ac_rfl
      _ = 12 * (8 * ((n : Int) + 1)) := by rw [ha]
  rw [h1, h2]
  have hr' : (r : Int) ≤ (n : Int) := Int.ofNat_le.mpr hr
  omega

private theorem RatQ.tVal_lt_half {n r : Nat} (hr : r ≤ n) : tVal n r < RatQ.half :=
  RatQ.lt_trans (RatQ.tVal_lt_threeEighths hr)
    (by rw [RatQ.lt_iff]; dsimp [RatQ.half, RatQ.mkQ]; omega)

private theorem RatQ.tVal_lt_one {n r : Nat} (hr : r ≤ n) : tVal n r < RatQ.one :=
  RatQ.lt_trans (RatQ.tVal_lt_half hr) RatQ.half_lt_one

private theorem RatQ.tVal_strictMono {n r₁ r₂ : Nat} (hlt : r₁ < r₂) :
    tVal n r₁ < tVal n r₂ := by
  rw [RatQ.lt_iff]; dsimp [tVal, RatQ.quarter, RatQ.add, RatQ.mkQ]; push_cast
  have hlt' : (r₁ : Int) < (r₂ : Int) := Int.ofNat_lt.mpr hlt
  have hnum : 1 * (8 * ((n : Int) + 1)) + (r₁ : Int) * 4 <
      1 * (8 * ((n : Int) + 1)) + (r₂ : Int) * 4 := by omega
  exact Int.mul_lt_mul_of_pos_right hnum (by omega)

private theorem RatQ.one_sub_one_sub_le (a : RatQ) :
    RatQ.one.sub (RatQ.one.sub a) ≤ a := by
  rw [RatQ.le_iff]
  dsimp [RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt]; push_cast
  simp only [Int.one_mul, Int.mul_one]
  have h1 : (a.den : Int) + -((a.den : Int) + -a.num) = a.num := by omega
  rw [h1]; exact Int.le_refl _

private theorem RatQ.one_lt_one_sub_add_of_lt {a b : RatQ} (h : a < b) :
    RatQ.one < (RatQ.one.sub a).add b := by
  rw [RatQ.lt_iff] at h
  rw [RatQ.lt_iff]; dsimp [RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt]; push_cast
  simp only [Int.one_mul, Int.mul_one]
  rw [Int.add_mul, Int.neg_mul]
  omega

private theorem RatQ.one_lt_add_one_sub_of_lt {a b : RatQ} (h : b < a) :
    RatQ.one < a.add (RatQ.one.sub b) :=
  RatQ.lt_congr_right (RatQ.add_comm_eq (RatQ.one.sub b) a) (RatQ.one_lt_one_sub_add_of_lt h)

private theorem RatQ.one_lt_one_sub_add_one_sub {a b : RatQ}
    (ha : a < RatQ.half) (hb : b < RatQ.half) :
    RatQ.one < (RatQ.one.sub a).add (RatQ.one.sub b) := by
  rw [RatQ.lt_iff] at ha hb ⊢
  dsimp [RatQ.half, RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt, RatQ.mkQ] at *
  push_cast at *; simp only [Int.one_mul, Int.mul_one] at *
  have ha' : a.num * (b.den : Int) * 2 < (a.den : Int) * (b.den : Int) := by
    have h1 := Int.mul_lt_mul_of_pos_right ha (RatQ.den_int_pos b)
    have hl : a.num * 2 * (b.den : Int) = a.num * (b.den : Int) * 2 := by ac_rfl
    have hr : (a.den : Int) * (b.den : Int) = (a.den : Int) * (b.den : Int) := rfl
    omega
  have hb' : b.num * (a.den : Int) * 2 < (a.den : Int) * (b.den : Int) := by
    have h1 := Int.mul_lt_mul_of_pos_right hb (RatQ.den_int_pos a)
    have hl : b.num * 2 * (a.den : Int) = b.num * (a.den : Int) * 2 := by ac_rfl
    have hcomm : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := Int.mul_comm _ _
    omega
  rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
  have hcomm : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := Int.mul_comm _ _
  omega

private theorem RatQ.half_lt_one_sub_of_lt_half {a : RatQ} (h : a < RatQ.half) :
    RatQ.half < RatQ.one.sub a := by
  rw [RatQ.lt_iff] at h
  rw [RatQ.lt_iff]; dsimp [RatQ.half, RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt, RatQ.mkQ] at *
  push_cast at *; simp only [Int.one_mul, Int.mul_one] at *
  rw [Int.add_mul, Int.neg_mul]; omega

private theorem RatQ.one_sub_le_threeQuarters_of_quarter_le {a : RatQ} (h : RatQ.quarter ≤ a) :
    RatQ.one.sub a ≤ RatQ.threeQuarters := by
  rw [RatQ.le_iff] at h
  rw [RatQ.le_iff]; dsimp [RatQ.quarter, RatQ.threeQuarters, RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt, RatQ.mkQ] at *
  push_cast at *; simp only [Int.one_mul, Int.mul_one] at *
  rw [Int.add_mul, Int.neg_mul]; omega

private theorem RatQ.zero_le_half_local : RatQ.zero ≤ RatQ.half := by
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.half, RatQ.ofInt, RatQ.mkQ]; omega

private theorem RatQ.quarter_lt_half_local : RatQ.quarter < RatQ.half := by
  rw [RatQ.lt_iff]; dsimp [RatQ.quarter, RatQ.half, RatQ.mkQ]; omega

private theorem RatQ.quarter_le_half_local : RatQ.quarter ≤ RatQ.half :=
  RatQ.le_of_lt RatQ.quarter_lt_half_local

private theorem RatQ.half_le_half_add_half_local : RatQ.one ≤ RatQ.half.add RatQ.half := by
  rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.half, RatQ.add, RatQ.ofInt, RatQ.mkQ]; omega

private theorem RatQ.quarter_add_quarter_le_half_local : RatQ.quarter.add RatQ.quarter ≤ RatQ.half := by
  rw [RatQ.le_iff]; dsimp [RatQ.quarter, RatQ.half, RatQ.add, RatQ.mkQ]; omega

private theorem RatQ.threeQuarters_le_quarter_add_half_local :
    RatQ.threeQuarters ≤ RatQ.quarter.add RatQ.half := by
  rw [RatQ.le_iff]; dsimp [RatQ.threeQuarters, RatQ.quarter, RatQ.half, RatQ.add, RatQ.mkQ]; omega

private theorem RatQ.one_le_threeQuarters_add_half_local :
    RatQ.one ≤ RatQ.threeQuarters.add RatQ.half := by
  rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.threeQuarters, RatQ.half, RatQ.add, RatQ.ofInt, RatQ.mkQ]; omega

private theorem RatQ.le_add_half_of_le_half {a x : RatQ}
    (ha : RatQ.zero ≤ a) (hx : x ≤ RatQ.half) : x ≤ a.add RatQ.half :=
  RatQ.le_trans hx (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add ha (RatQ.le_refl _)))

private theorem RatQ.le_add_half_of_lt_half {a x : RatQ}
    (ha : a < RatQ.half) (hx : RatQ.zero ≤ x) : a ≤ x.add RatQ.half :=
  RatQ.le_trans (RatQ.le_of_lt ha)
    (RatQ.le_trans (RatQ.le_zero_add _) (RatQ.add_le_add hx (RatQ.le_refl _)))

private noncomputable def mkDirBall {n : Nat} {G : SimpleGraph n} (x y : Fin n)
    (hadj : G.adj x y = true) (t : RatQ) (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) :
    BallPos G :=
  if hlt : x.val < y.val then
    BallPos.edge x y hadj hlt t ht0 ht1
  else
    BallPos.edge y x (G.symm x y ▸ hadj)
      (by
        have hne : x ≠ y := fun h => by rw [h, G.irrefl] at hadj; cases hadj
        have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
        omega)
      (RatQ.one.sub t) (RatQ.zero_lt_sub_of_lt ht1) (RatQ.sub_lt_self RatQ.one ht0)

private theorem mkDirBall_sep_vtx {n : Nat} {G : SimpleGraph n} {v x y : Fin n}
    (hvx : v ≠ x) (hvy : v ≠ y) (hadj : G.adj x y = true)
    (t : RatQ) (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) :
    BallSep G (BallPos.vertex v) (mkDirBall x y hadj t ht0 ht1) ∧
    BallSep G (mkDirBall x y hadj t ht0 ht1) (BallPos.vertex v) := by
  by_cases hlt : x.val < y.val
  · simp only [mkDirBall, hlt, ↓reduceDIte]
    exact ⟨⟨hvx, hvy⟩, ⟨hvx, hvy⟩⟩
  · simp only [mkDirBall, hlt, ↓reduceDIte]
    exact ⟨⟨hvy, hvx⟩, ⟨hvy, hvx⟩⟩

private theorem mkDirBall_sep_edge {n : Nat} {G : SimpleGraph n}
    {x₁ y₁ x₂ y₂ : Fin n} (hadj₁ : G.adj x₁ y₁ = true) (hadj₂ : G.adj x₂ y₂ = true)
    {t₁ t₂ : RatQ} (ht10 : RatQ.zero < t₁) (ht11 : t₁ < RatQ.one)
    (ht20 : RatQ.zero < t₂) (ht21 : t₂ < RatQ.one)
    (ht1h : t₁ < RatQ.half) (ht2h : t₂ < RatQ.half)
    (hx_ne : x₁ ≠ x₂) (hy1_x2 : y₁ = x₂ → t₁ < t₂) (hy2_x1 : y₂ = x₁ → t₂ < t₁) :
    BallSep G (mkDirBall x₁ y₁ hadj₁ t₁ ht10 ht11) (mkDirBall x₂ y₂ hadj₂ t₂ ht20 ht21) := by
  by_cases hlt1 : x₁.val < y₁.val <;> by_cases hlt2 : x₂.val < y₂.val
  · simp only [mkDirBall, hlt1, hlt2, ↓reduceDIte]
    refine ⟨fun h => hx_ne h.1, fun h => absurd h hx_ne, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact RatQ.one_lt_add_one_sub_of_lt (hy2_x1 h.symm)
    · exact RatQ.one_lt_one_sub_add_of_lt (hy1_x2 h)
    · exact RatQ.one_lt_one_sub_add_one_sub ht1h ht2h
  · simp only [mkDirBall, hlt1, hlt2, ↓reduceDIte]
    refine ⟨fun h => ?_, fun h => ?_, fun h => absurd h hx_ne, fun h => ?_, fun h => ?_⟩
    · exact RatQ.lt_irrefl t₁ (RatQ.lt_trans (hy1_x2 h.2) (hy2_x1 h.1.symm))
    · exact RatQ.one_lt_add_one_sub_of_lt (hy2_x1 h.symm)
    · exact RatQ.one_lt_one_sub_add_one_sub ht1h ht2h
    · exact RatQ.lt_of_lt_of_le (RatQ.one_lt_one_sub_add_of_lt (hy1_x2 h))
        (RatQ.add_le_add (RatQ.le_refl _) (RatQ.le_one_sub_one_sub _))
  · simp only [mkDirBall, hlt1, hlt2, ↓reduceDIte]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => absurd h hx_ne, fun h => ?_⟩
    · exact RatQ.lt_irrefl t₁ (RatQ.lt_trans (hy1_x2 h.1) (hy2_x1 h.2.symm))
    · exact RatQ.one_lt_one_sub_add_of_lt (hy1_x2 h)
    · exact RatQ.one_lt_one_sub_add_one_sub ht1h ht2h
    · exact RatQ.lt_of_lt_of_le (RatQ.one_lt_add_one_sub_of_lt (hy2_x1 h.symm))
        (RatQ.add_le_add (RatQ.le_one_sub_one_sub _) (RatQ.le_refl _))
  · simp only [mkDirBall, hlt1, hlt2, ↓reduceDIte]
    refine ⟨fun h => hx_ne h.2, fun h => ?_, fun h => ?_, fun h => ?_, fun h => absurd h hx_ne⟩
    · exact RatQ.one_lt_one_sub_add_one_sub ht1h ht2h
    · exact RatQ.lt_of_lt_of_le (RatQ.one_lt_one_sub_add_of_lt (hy1_x2 h))
        (RatQ.add_le_add (RatQ.le_refl _) (RatQ.le_one_sub_one_sub _))
    · exact RatQ.lt_of_lt_of_le (RatQ.one_lt_add_one_sub_of_lt (hy2_x1 h.symm))
        (RatQ.add_le_add (RatQ.le_one_sub_one_sub _) (RatQ.le_refl _))

private theorem mkDirBall_cov_out_lt {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (hadj : G.adj u v = true) (hlt : u.val < v.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) (hth : t < RatQ.half)
    {x : RatQ} (hx0 : RatQ.zero ≤ x) (hx_half : x ≤ RatQ.half) :
    BallCoversPoint (mkDirBall u v hadj t ht0 ht1) u v x := by
  simp only [mkDirBall, hlt, ↓reduceDIte]
  dsimp [BallCoversPoint]; left
  exact ⟨rfl, rfl, RatQ.le_add_half_of_le_half (RatQ.le_of_lt ht0) hx_half,
    RatQ.le_add_half_of_lt_half hth hx0⟩

private theorem mkDirBall_cov_out_rev_hi {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (hadj : G.adj v u = true) (hlt : u.val < v.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) (hth : t < RatQ.half)
    {x : RatQ} (hx_half : RatQ.half ≤ x) (hx1 : x ≤ RatQ.one) :
    BallCoversPoint (mkDirBall v u hadj t ht0 ht1) u v x := by
  have hnv : ¬ v.val < u.val := by omega
  simp only [mkDirBall, hnv, ↓reduceDIte]
  dsimp [BallCoversPoint]; left
  have h1t_gt : RatQ.half < RatQ.one.sub t := RatQ.half_lt_one_sub_of_lt_half hth
  have hx_le : x ≤ (RatQ.one.sub t).add RatQ.half := RatQ.le_trans hx1
    (RatQ.le_trans RatQ.half_le_half_add_half_local
      (RatQ.add_le_add (RatQ.le_of_lt h1t_gt) (RatQ.le_refl RatQ.half)))
  have h1t_le : RatQ.one.sub t ≤ x.add RatQ.half := RatQ.le_trans
    (RatQ.sub_le_self RatQ.one (RatQ.le_of_lt ht0))
    (RatQ.le_trans RatQ.half_le_half_add_half_local
      (RatQ.add_le_add hx_half (RatQ.le_refl RatQ.half)))
  exact ⟨rfl, rfl, hx_le, h1t_le⟩

private theorem mkDirBall_cov_in_mid {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (hadj : G.adj v u = true) (hlt : u.val < v.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one)
    (htq : RatQ.quarter ≤ t)
    {x : RatQ} (hxq : RatQ.quarter ≤ x) (hx_half : x ≤ RatQ.half) :
    BallCoversPoint (mkDirBall v u hadj t ht0 ht1) u v x := by
  have hnv : ¬ v.val < u.val := by omega
  simp only [mkDirBall, hnv, ↓reduceDIte]
  dsimp [BallCoversPoint]; left
  have h1t_nn : RatQ.zero ≤ RatQ.one.sub t := RatQ.zero_le_sub_of_le (RatQ.le_of_lt ht1)
  have hx_le : x ≤ (RatQ.one.sub t).add RatQ.half := RatQ.le_add_half_of_le_half h1t_nn hx_half
  have h1t_le : RatQ.one.sub t ≤ x.add RatQ.half := RatQ.le_trans
    (RatQ.one_sub_le_threeQuarters_of_quarter_le htq)
    (RatQ.le_trans RatQ.threeQuarters_le_quarter_add_half_local
      (RatQ.add_le_add hxq (RatQ.le_refl RatQ.half)))
  exact ⟨rfl, rfl, hx_le, h1t_le⟩

private theorem mkDirBall_cov_out_rev_mid {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (hadj : G.adj u v = true) (hlt : u.val < v.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one)
    (htq : RatQ.quarter ≤ t) (hth : t < RatQ.half)
    {x : RatQ} (hx_half : RatQ.half ≤ x) (hx3q : x ≤ RatQ.threeQuarters) :
    BallCoversPoint (mkDirBall u v hadj t ht0 ht1) u v x := by
  simp only [mkDirBall, hlt, ↓reduceDIte]
  dsimp [BallCoversPoint]; left
  have hx_le : x ≤ t.add RatQ.half := RatQ.le_trans hx3q
    (RatQ.le_trans RatQ.threeQuarters_le_quarter_add_half_local
      (RatQ.add_le_add htq (RatQ.le_refl RatQ.half)))
  have ht_le : t ≤ x.add RatQ.half := RatQ.le_trans (RatQ.le_of_lt hth)
    (RatQ.le_trans (RatQ.le_zero_add _)
      (RatQ.add_le_add (RatQ.le_trans RatQ.zero_le_half_local hx_half) (RatQ.le_refl RatQ.half)))
  exact ⟨rfl, rfl, hx_le, ht_le⟩

private theorem mkDirBall_cov_anchor_u {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (hadj : G.adj u w = true) (hlt : u.val < v.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) (htq : t ≤ RatQ.quarter)
    {x : RatQ} (hx0 : RatQ.zero ≤ x) (hxq : x ≤ RatQ.quarter) :
    BallCoversPoint (mkDirBall u w hadj t ht0 ht1) u v x := by
  have htx : t.add x ≤ RatQ.half :=
    RatQ.le_trans (RatQ.add_le_add htq hxq) RatQ.quarter_add_quarter_le_half_local
  by_cases huw : u.val < w.val
  · simp only [mkDirBall, huw, ↓reduceDIte]
    by_cases hwv : w = v
    · subst hwv; dsimp [BallCoversPoint]; left
      exact ⟨rfl, rfl,
        RatQ.le_add_half_of_le_half (RatQ.le_of_lt ht0) (RatQ.le_trans hxq RatQ.quarter_le_half_local),
        RatQ.le_add_half_of_lt_half (RatQ.lt_of_le_of_lt htq RatQ.quarter_lt_half_local) hx0⟩
    · dsimp [BallCoversPoint]; right; left; exact ⟨rfl, hwv, htx⟩
  · simp only [mkDirBall, huw, ↓reduceDIte]
    have hwv : w ≠ v := fun h => by
      have hwv' : u.val < w.val := by rw [h]; exact hlt
      exact huw hwv'
    dsimp [BallCoversPoint]; right; right; left
    exact ⟨rfl, hwv, RatQ.le_trans (RatQ.add_le_add (RatQ.one_sub_one_sub_le t) (RatQ.le_refl x)) htx⟩

private theorem mkDirBall_cov_anchor_v {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (hadj : G.adj v w = true) (hlt : u.val < v.val)
    {t : RatQ} (ht0 : RatQ.zero < t) (ht1 : t < RatQ.one) (htq : t ≤ RatQ.quarter)
    {x : RatQ} (hx3q : RatQ.threeQuarters ≤ x) (hx1 : x ≤ RatQ.one) :
    BallCoversPoint (mkDirBall v w hadj t ht0 ht1) u v x := by
  have h1x : RatQ.one.sub x ≤ RatQ.quarter := by
    rw [RatQ.le_iff] at hx3q ⊢
    dsimp [RatQ.threeQuarters, RatQ.quarter, RatQ.one, RatQ.sub, RatQ.add, RatQ.neg, RatQ.ofInt, RatQ.mkQ] at *
    push_cast at *; simp only [Int.one_mul, Int.mul_one] at *
    rw [Int.add_mul, Int.neg_mul]; omega
  have ht1x : t.add (RatQ.one.sub x) ≤ RatQ.half :=
    RatQ.le_trans (RatQ.add_le_add htq h1x) RatQ.quarter_add_quarter_le_half_local
  by_cases hvw : v.val < w.val
  · simp only [mkDirBall, hvw, ↓reduceDIte]
    have hwu : w ≠ u := fun h => by
      have huw : u.val < w.val := hvw |> Nat.lt_trans hlt
      rw [h] at huw; exact Nat.lt_irrefl _ huw
    dsimp [BallCoversPoint]; right; right; right; left; exact ⟨rfl, hwu, ht1x⟩
  · simp only [mkDirBall, hvw, ↓reduceDIte]
    by_cases hwu : w = u
    · subst hwu; dsimp [BallCoversPoint]; left
      have h1t_gt : RatQ.half < RatQ.one.sub t :=
        RatQ.half_lt_one_sub_of_lt_half (RatQ.lt_of_le_of_lt htq RatQ.quarter_lt_half_local)
      have hx_le : x ≤ (RatQ.one.sub t).add RatQ.half := RatQ.le_trans hx1
        (RatQ.le_trans RatQ.half_le_half_add_half_local
          (RatQ.add_le_add (RatQ.le_of_lt h1t_gt) (RatQ.le_refl RatQ.half)))
      have h1t_le : RatQ.one.sub t ≤ x.add RatQ.half := RatQ.le_trans
        (RatQ.sub_le_self RatQ.one (RatQ.le_of_lt ht0))
        (RatQ.le_trans RatQ.one_le_threeQuarters_add_half_local
          (RatQ.add_le_add hx3q (RatQ.le_refl RatQ.half)))
      exact ⟨rfl, rfl, hx_le, h1t_le⟩
    · dsimp [BallCoversPoint]; right; right; right; right
      exact ⟨rfl, hwu, RatQ.le_trans (RatQ.add_le_add (RatQ.one_sub_one_sub_le t) (RatQ.le_refl _)) ht1x⟩

private theorem pairwise_filterMap_of_nodup {α β : Type} {f : α → Option β} {R : β → β → Prop} :
    ∀ {l : List α}, l.Nodup →
      (∀ x y : α, x ≠ y → ∀ a b : β, f x = some a → f y = some b → R a b) →
      (l.filterMap f).Pairwise R
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hrel => by
      rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
      have ih := pairwise_filterMap_of_nodup hnd' hrel
      dsimp [List.filterMap]
      cases hfx : f x with
      | none => exact ih
      | some a =>
        apply List.pairwise_cons.mpr
        refine ⟨fun b hb => ?_, ih⟩
        rcases List.mem_filterMap.mp hb with ⟨y, hy, hfy⟩
        have hne : x ≠ y := fun h => hx (h ▸ hy)
        exact hrel x y hne a b hfx hfy

/-- **Theorem (§3.3.2 General Acyclic 3-Orientation Criterion `(A1)–(A3)` for `χ_{1/2} ≤ 3`)**:
    Any graph `G` admitting a proper 4-coloring `col` together with three acyclic directed
    subforests `outEdge : Fin 3 → Fin n → Option (Fin n)` (`D_0, D_1, D_2`) ordered by `rank`
    such that every `c`-arc avoids `c`, every color-3 vertex has a `rank = 0` out-arc anchor,
    and every color-3 incident edge lies in some `D_c`, satisfies `χ_{1/2}(Γ(G)) ≤ 3`. -/
theorem criterion_A1_A3_implies_half_three {n : Nat} (G : SimpleGraph n)
    (col : Fin n → Fin 4) (outEdge : Fin 3 → Fin n → Option (Fin n))
    (rank : Fin 3 → Fin n → Nat) (cstar : Fin n → Fin 3)
    (hprop : ∀ u v : Fin n, G.adj u v = true → col u ≠ col v)
    (hvalid : ∀ (c : Fin 3) (x y : Fin n), outEdge c x = some y →
      G.adj x y = true ∧ (col x).val ≠ c.val ∧ (col y).val ≠ c.val)
    (hrank : ∀ (c : Fin 3) (x y : Fin n), outEdge c x = some y → rank c x < rank c y)
    (hrank_le : ∀ (c : Fin 3) (x : Fin n), rank c x ≤ n)
    (hanchor : ∀ x : Fin n, (col x).val = 3 →
      (∃ y : Fin n, outEdge (cstar x) x = some y) ∧ rank (cstar x) x = 0)
    (hcov3 : ∀ u v : Fin n, G.adj u v = true → (col u).val = 3 →
      ∃ c : Fin 3, outEdge c u = some v ∨ outEdge c v = some u) :
    Nonempty (HalfMetricColoring G 3) := by
  let vtxBalls : Fin 3 → List (BallPos G) := fun c =>
    (List.finRange n).filterMap (fun v => if (col v).val = c.val then some (BallPos.vertex v) else none)
  let mkEdgeOpt : Fin 3 → Fin n → Option (BallPos G) := fun c x =>
    match outEdge c x with
    | none => none
    | some y =>
      if hxy : G.adj x y = true then
        let t := tVal n (rank c x)
        if hrk : rank c x ≤ n then
          some (mkDirBall x y hxy t (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one hrk))
        else none
      else none
  let edgeBalls : Fin 3 → List (BallPos G) := fun c =>
    (List.finRange n).filterMap (mkEdgeOpt c)
  have hmem_vtx : ∀ {c : Fin 3} {v : Fin n}, (col v).val = c.val → BallPos.vertex v ∈ vtxBalls c := by
    intro c v hcv
    refine List.mem_filterMap.mpr ⟨v, List.mem_finRange v, ?_⟩
    simp [hcv]
  have hmem_edge : ∀ {c : Fin 3} {x y : Fin n} (he : outEdge c x = some y),
      let hxy := (hvalid c x y he).1
      let hrk := hrank_le c x
      mkDirBall x y hxy (tVal n (rank c x)) (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one hrk) ∈
        edgeBalls c := by
    intro c x y he hxy hrk
    refine List.mem_filterMap.mpr ⟨x, List.mem_finRange x, ?_⟩
    dsimp [mkEdgeOpt]; rw [he]; simp only [hxy, hrk, ↓reduceDIte]
  let balls : Fin 3 → List (BallPos G) := fun c => vtxBalls c ++ edgeBalls c
  refine ⟨⟨balls, ?_, ?_⟩⟩
  · intro c
    have hvtx_pw : (vtxBalls c).Pairwise (BallSep G) := by
      apply pairwise_filterMap_of_nodup (List.nodup_finRange n)
      intro u v hne b₁ b₂ hb₁ hb₂
      have h1 : (col u).val = c.val ∧ b₁ = BallPos.vertex u := by
        by_cases hu : (col u).val = c.val
        · simp [hu] at hb₁; exact ⟨hu, hb₁.symm⟩
        · simp [hu] at hb₁
      have h2 : (col v).val = c.val ∧ b₂ = BallPos.vertex v := by
        by_cases hv : (col v).val = c.val
        · simp [hv] at hb₂; exact ⟨hv, hb₂.symm⟩
        · simp [hv] at hb₂
      rw [h1.2, h2.2]
      dsimp [BallSep]
      refine ⟨hne, ?_⟩
      by_cases hadj : G.adj u v = true
      · exfalso; apply hprop u v hadj; apply Fin.ext; exact h1.1.trans h2.1.symm
      · exact Bool.eq_false_iff.mpr hadj
    have hedge_pw : (edgeBalls c).Pairwise (BallSep G) := by
      apply pairwise_filterMap_of_nodup (List.nodup_finRange n)
      intro x₁ x₂ hne b₁ b₂ hb₁ hb₂
      dsimp [mkEdgeOpt] at hb₁ hb₂
      cases he₁ : outEdge c x₁ with
      | none => simp [he₁] at hb₁
      | some y₁ =>
        rw [he₁] at hb₁; dsimp at hb₁
        cases he₂ : outEdge c x₂ with
        | none => simp [he₂] at hb₂
        | some y₂ =>
          rw [he₂] at hb₂; dsimp at hb₂
          have hxy₁ := (hvalid c x₁ y₁ he₁).1
          have hrk₁ := hrank_le c x₁
          have hxy₂ := (hvalid c x₂ y₂ he₂).1
          have hrk₂ := hrank_le c x₂
          simp only [hxy₁, hrk₁, ↓reduceDIte] at hb₁
          simp only [hxy₂, hrk₂, ↓reduceDIte] at hb₂
          cases hb₁; cases hb₂
          exact mkDirBall_sep_edge hxy₁ hxy₂ (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one hrk₁)
            (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one hrk₂)
            (RatQ.tVal_lt_half hrk₁) (RatQ.tVal_lt_half hrk₂) hne
            (fun hy => RatQ.tVal_strictMono (hy ▸ hrank c x₁ y₁ he₁))
            (fun hy => RatQ.tVal_strictMono (hy ▸ hrank c x₂ y₂ he₂))
    have hcross : ∀ b₁ ∈ vtxBalls c, ∀ b₂ ∈ edgeBalls c, BallSep G b₁ b₂ ∧ BallSep G b₂ b₁ := by
      intro b₁ hb₁ b₂ hb₂
      rcases List.mem_filterMap.mp hb₁ with ⟨v, _, hbv⟩
      have hcv : (col v).val = c.val ∧ b₁ = BallPos.vertex v := by
        by_cases hv : (col v).val = c.val
        · simp [hv] at hbv; exact ⟨hv, hbv.symm⟩
        · simp [hv] at hbv
      rcases List.mem_filterMap.mp hb₂ with ⟨x, _, hbe⟩
      dsimp [mkEdgeOpt] at hbe
      cases he : outEdge c x with
      | none => simp [he] at hbe
      | some y =>
        rw [he] at hbe; dsimp at hbe
        have hvSpec := hvalid c x y he
        have hrk := hrank_le c x
        simp only [hvSpec.1, hrk, ↓reduceDIte] at hbe
        cases hbe
        rw [hcv.2]
        have hvx : v ≠ x := fun h => hvSpec.2.1 (h ▸ hcv.1)
        have hvy : v ≠ y := fun h => hvSpec.2.2 (h ▸ hcv.1)
        exact mkDirBall_sep_vtx hvx hvy hvSpec.1 (tVal n (rank c x))
          (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one hrk)
    exact List.pairwise_append.mpr ⟨hvtx_pw, hedge_pw, fun b₁ hb₁ b₂ hb₂ => (hcross b₁ hb₁ b₂ hb₂).1⟩
  · intro u v hadj hlt x hx0 hx1
    have hcu_lt : (col u).val < 4 := (col u).isLt
    have hcv_lt : (col v).val < 4 := (col v).isLt
    have hne_uv : col u ≠ col v := hprop u v hadj
    by_cases hu3 : (col u).val = 3
    · have hv_lt3 : (col v).val < 3 := by
        have hne_val : (col u).val ≠ (col v).val := fun h => hne_uv (Fin.ext h)
        omega
      let cv : Fin 3 := ⟨(col v).val, hv_lt3⟩
      rcases RatQ.le_or_lt x RatQ.half with hxh | hhx
      · rcases hcov3 u v hadj hu3 with ⟨c, hdir | hdir⟩
        · have hmem : _ ∈ balls c := List.mem_append_right _ (hmem_edge hdir)
          exact ⟨c, _, hmem, mkDirBall_cov_out_lt (hvalid c u v hdir).1 hlt
            (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one (hrank_le c u))
            (RatQ.tVal_lt_half (hrank_le c u)) hx0 hxh⟩
        · rcases RatQ.le_or_lt x RatQ.quarter with hxq | hqx
          · rcases hanchor u hu3 with ⟨⟨w, haw⟩, hrk0⟩
            have hmem : _ ∈ balls (cstar u) := List.mem_append_right _ (hmem_edge haw)
            have htq : tVal n (rank (cstar u) u) ≤ RatQ.quarter := by
              rw [hrk0]; exact RatQ.tVal_zero_le_quarter n
            exact ⟨cstar u, _, hmem, mkDirBall_cov_anchor_u (hvalid (cstar u) u w haw).1 hlt
              (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one (hrank_le (cstar u) u)) htq hx0 hxq⟩
          · have hmem : _ ∈ balls c := List.mem_append_right _ (hmem_edge hdir)
            exact ⟨c, _, hmem, mkDirBall_cov_in_mid (hvalid c v u hdir).1 hlt
              (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one (hrank_le c v))
              (RatQ.quarter_le_tVal n _) (RatQ.le_of_lt hqx) hxh⟩
      · have hmem : BallPos.vertex v ∈ balls cv := List.mem_append_left _ (hmem_vtx rfl)
        exact ⟨cv, BallPos.vertex v, hmem, Or.inr ⟨rfl, RatQ.sub_one_le_half_of_half_lt hhx⟩⟩
    · have hu_lt3 : (col u).val < 3 := by omega
      let cu : Fin 3 := ⟨(col u).val, hu_lt3⟩
      by_cases hv3 : (col v).val = 3
      · rcases RatQ.le_or_lt x RatQ.half with hxh | hhx
        · have hmem : BallPos.vertex u ∈ balls cu := List.mem_append_left _ (hmem_vtx rfl)
          exact ⟨cu, BallPos.vertex u, hmem, Or.inl ⟨rfl, hxh⟩⟩
        · have hadj' : G.adj v u = true := G.symm u v ▸ hadj
          rcases hcov3 v u hadj' hv3 with ⟨c, hdir | hdir⟩
          · have hmem : _ ∈ balls c := List.mem_append_right _ (hmem_edge hdir)
            exact ⟨c, _, hmem, mkDirBall_cov_out_rev_hi (hvalid c v u hdir).1 hlt
              (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one (hrank_le c v))
              (RatQ.tVal_lt_half (hrank_le c v)) (RatQ.le_of_lt hhx) hx1⟩
          · rcases RatQ.le_or_lt x RatQ.threeQuarters with hx3q | h3qx
            · have hmem : _ ∈ balls c := List.mem_append_right _ (hmem_edge hdir)
              exact ⟨c, _, hmem, mkDirBall_cov_out_rev_mid (hvalid c u v hdir).1 hlt
                (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one (hrank_le c u))
                (RatQ.quarter_le_tVal n _) (RatQ.tVal_lt_half (hrank_le c u))
                (RatQ.le_of_lt hhx) hx3q⟩
            · rcases hanchor v hv3 with ⟨⟨w, haw⟩, hrk0⟩
              have hmem : _ ∈ balls (cstar v) := List.mem_append_right _ (hmem_edge haw)
              have htq : tVal n (rank (cstar v) v) ≤ RatQ.quarter := by
                rw [hrk0]; exact RatQ.tVal_zero_le_quarter n
              exact ⟨cstar v, _, hmem, mkDirBall_cov_anchor_v (hvalid (cstar v) v w haw).1 hlt
                (RatQ.zero_lt_tVal n _) (RatQ.tVal_lt_one (hrank_le (cstar v) v)) htq
                (RatQ.le_of_lt h3qx) hx1⟩
      · have hv_lt3 : (col v).val < 3 := by omega
        let cv : Fin 3 := ⟨(col v).val, hv_lt3⟩
        rcases RatQ.le_or_lt x RatQ.half with hxh | hhx
        · exact ⟨cu, BallPos.vertex u, List.mem_append_left _ (hmem_vtx rfl), Or.inl ⟨rfl, hxh⟩⟩
        · exact ⟨cv, BallPos.vertex v, List.mem_append_left _ (hmem_vtx rfl),
            Or.inr ⟨rfl, RatQ.sub_one_le_half_of_half_lt hhx⟩⟩

structure Planar3TreeData {n : Nat} (G : SimpleGraph n) where
  col : Fin n → Fin 4
  p0 : Fin n → Fin n
  p1 : Fin n → Fin n
  p2 : Fin n → Fin n
  parent3 : Fin n → Option (Fin n)
  proper : ∀ u v : Fin n, G.adj u v = true → col u ≠ col v
  p_lt : ∀ v : Fin n, (col v).val = 3 →
    (p0 v).val < v.val ∧ (p1 v).val < v.val ∧ (p2 v).val < v.val
  p_adj : ∀ v : Fin n, (col v).val = 3 →
    G.adj v (p0 v) = true ∧ G.adj v (p1 v) = true ∧ G.adj v (p2 v) = true
  p_col : ∀ v : Fin n, (col v).val = 3 →
    (col (p0 v)).val = 0 ∧ (col (p1 v)).val = 1 ∧ (col (p2 v)).val = 2
  parent3_spec : ∀ v u : Fin n, parent3 v = some u →
    u.val < v.val ∧ G.adj v u = true ∧ (col u).val = 3
  color3_cover : ∀ u v : Fin n, G.adj u v = true → (col u).val = 3 →
    (u.val < v.val → parent3 v = some u) ∧
    (v.val < u.val → v = p0 u ∨ v = p1 u ∨ v = p2 u)

/-- **Theorem (§3.3.2 All Planar 3-Trees / Apollonian Triangulations are `(1/2, 3)`-Colorable)**:
    Every graph equipped with an inductive planar 3-tree decomposition satisfies `χ_{1/2}(Γ(G)) ≤ 3`. -/
theorem planar3tree_half_three {n : Nat} {G : SimpleGraph n} (D : Planar3TreeData G) :
    Nonempty (HalfMetricColoring G 3) := by
  let outEdge : Fin 3 → Fin n → Option (Fin n) := fun c x =>
    if c.val = 0 then
      if (D.col x).val = 3 then some (D.p2 x) else none
    else if c.val = 1 then
      if (D.col x).val = 3 then some (D.p0 x)
      else if (D.col x).val ≠ 1 then D.parent3 x
      else none
    else
      if (D.col x).val = 3 then some (D.p1 x)
      else if (D.col x).val = 1 then D.parent3 x
      else none
  let rank : Fin 3 → Fin n → Nat := fun c x =>
    if c.val = 0 then
      if (D.col x).val = 3 then 0 else 1
    else n - 1 - x.val
  let cstar : Fin n → Fin 3 := fun _ => ⟨0, by omega⟩
  refine criterion_A1_A3_implies_half_three G D.col outEdge rank cstar D.proper ?_ ?_ ?_ ?_ ?_
  · intro c x y he
    have hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc with hc0 | hc1 | hc2
    · dsimp [outEdge] at he; simp only [hc0, ↓reduceIte] at he
      by_cases hx3 : (D.col x).val = 3
      · simp only [hx3, ↓reduceIte, Option.some.injEq] at he
        subst he
        exact ⟨(D.p_adj x hx3).2.2, by omega, by have := (D.p_col x hx3).2.2; omega⟩
      · simp only [hx3, ↓reduceIte] at he; cases he
    · dsimp [outEdge] at he; simp only [hc1, Nat.one_ne_zero, ↓reduceIte] at he
      by_cases hx3 : (D.col x).val = 3
      · simp only [hx3, ↓reduceIte, Option.some.injEq] at he
        subst he
        exact ⟨(D.p_adj x hx3).1, by omega, by have := (D.p_col x hx3).1; omega⟩
      · by_cases hx1 : (D.col x).val = 1
        · simp [hx1] at he
        · simp [hx3, hx1] at he
          have hsp := D.parent3_spec x y he
          have hy3 := hsp.2.2
          exact ⟨hsp.2.1, by omega, by omega⟩
    · dsimp [outEdge] at he
      have hc0' : c.val ≠ 0 := by omega
      have hc1' : c.val ≠ 1 := by omega
      simp [hc0', hc1'] at he
      by_cases hx3 : (D.col x).val = 3
      · simp [hx3] at he
        subst he
        exact ⟨(D.p_adj x hx3).2.1, by omega, by have := (D.p_col x hx3).2.1; omega⟩
      · by_cases hx1 : (D.col x).val = 1
        · simp [hx1] at he
          have hsp := D.parent3_spec x y he
          have hy3 := hsp.2.2
          exact ⟨hsp.2.1, by omega, by omega⟩
        · simp [hx3, hx1] at he
  · intro c x y he
    have hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc with hc0 | hc1 | hc2
    · dsimp [outEdge] at he; simp only [hc0, ↓reduceIte] at he
      by_cases hx3 : (D.col x).val = 3
      · simp [hx3] at he
        subst he
        have hy2 := (D.p_col x hx3).2.2
        have hy3 : (D.col (D.p2 x)).val ≠ 3 := by omega
        dsimp [rank]; simp [hc0, hx3, hy3]
      · simp [hx3] at he
    · have hxy_lt : y.val < x.val := by
        dsimp [outEdge] at he; simp only [hc1, Nat.one_ne_zero, ↓reduceIte] at he
        by_cases hx3 : (D.col x).val = 3
        · simp [hx3] at he
          subst he; exact (D.p_lt x hx3).1
        · by_cases hx1 : (D.col x).val = 1
          · simp [hx1] at he
          · simp [hx3, hx1] at he
            exact (D.parent3_spec x y he).1
      dsimp [rank]; simp only [hc1, Nat.one_ne_zero, ↓reduceIte]; omega
    · have hc0' : c.val ≠ 0 := by omega
      have hc1' : c.val ≠ 1 := by omega
      have hxy_lt : y.val < x.val := by
        dsimp [outEdge] at he; simp [hc0', hc1'] at he
        by_cases hx3 : (D.col x).val = 3
        · simp [hx3] at he
          subst he; exact (D.p_lt x hx3).2.1
        · by_cases hx1 : (D.col x).val = 1
          · simp [hx1] at he
            exact (D.parent3_spec x y he).1
          · simp [hx3, hx1] at he
      dsimp [rank]; simp [hc0']; omega
  · intro c x
    have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
    dsimp [rank]
    by_cases h0 : c.val = 0
    · by_cases hx : (D.col x).val = 3 <;> simp [h0, hx, hn1]
    · simp [h0]; omega
  · intro x hx3
    refine ⟨⟨D.p2 x, ?_⟩, ?_⟩
    · dsimp [outEdge, cstar]; simp [hx3]
    · dsimp [rank, cstar]; simp [hx3]
  · intro u v hadj hu3
    have hne_val : u.val ≠ v.val := fun h => by
      have heq : u = v := Fin.ext h
      rw [heq, G.irrefl] at hadj; cases hadj
    rcases Nat.lt_or_gt_of_ne hne_val with huv | hvu
    · have hp := (D.color3_cover u v hadj hu3).1 huv
      have hv3 : (D.col v).val ≠ 3 := fun h => by
        apply D.proper u v hadj; apply Fin.ext; omega
      by_cases hv1 : (D.col v).val = 1
      · refine ⟨⟨2, by omega⟩, Or.inr ?_⟩
        dsimp [outEdge]; simp [hv1, hp]
      · refine ⟨⟨1, by omega⟩, Or.inr ?_⟩
        dsimp [outEdge]; simp [hv3, hv1, hp]
    · rcases (D.color3_cover u v hadj hu3).2 hvu with rfl | rfl | rfl
      · refine ⟨⟨1, by omega⟩, Or.inl ?_⟩
        dsimp [outEdge]; simp [hu3]
      · refine ⟨⟨2, by omega⟩, Or.inl ?_⟩
        dsimp [outEdge]; simp [hu3]
      · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
        dsimp [outEdge]; simp [hu3]

private def edgesAdj {n : Nat} (es : List (Nat × Nat)) (u v : Fin n) : Bool :=
  es.any (fun e => (u.val == e.1 && v.val == e.2) || (v.val == e.1 && u.val == e.2))

private theorem edgesAdj_symm {n : Nat} (es : List (Nat × Nat)) (u v : Fin n) :
    edgesAdj es u v = edgesAdj es v u := by
  dsimp [edgesAdj]
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.any_cons, Bool.or_comm ((u.val == e.1 && v.val == e.2))]
    congr 1

def paperK4PlusEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),
   (4,0),(4,1),(4,2),
   (5,0),(5,1),(5,3),
   (6,0),(6,2),(6,3),
   (7,1),(7,2),(7,3)]

def paperK4PlusGraph : SimpleGraph 8 where
  adj := edgesAdj paperK4PlusEdges
  symm := edgesAdj_symm paperK4PlusEdges
  irrefl := by decide

/-- **Theorem (§3.3.2 Paper's Explicit 8-Vertex Apollonian Candidate `K_4^+`)**:
    The 8-vertex, 18-edge maximal planar graph `K_4^+` satisfies `χ_{1/2}(Γ(K_4^+)) ≤ 3`. -/
theorem paper_K4_plus_half_three : Nonempty (HalfMetricColoring paperK4PlusGraph 3) := by
  let col : Fin 8 → Fin 4 := fun v => match v.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
    | 4 => 3 | 5 => 2 | 6 => 1 | _ => 0
  let p0 : Fin 8 → Fin 8 := fun v =>
    if v.val = 3 then ⟨0, by omega⟩ else if v.val = 4 then ⟨0, by omega⟩ else v
  let p1 : Fin 8 → Fin 8 := fun v =>
    if v.val = 3 then ⟨1, by omega⟩ else if v.val = 4 then ⟨1, by omega⟩ else v
  let p2 : Fin 8 → Fin 8 := fun v =>
    if v.val = 3 then ⟨2, by omega⟩ else if v.val = 4 then ⟨2, by omega⟩ else v
  let parent3 : Fin 8 → Option (Fin 8) := fun v =>
    if v.val ≥ 5 then some ⟨3, by omega⟩ else none
  exact planar3tree_half_three (G := paperK4PlusGraph)
    { col := col
      p0 := p0
      p1 := p1
      p2 := p2
      parent3 := parent3
      proper := by decide
      p_lt := by decide
      p_adj := by decide
      p_col := by decide
      parent3_spec := by decide
      color3_cover := by decide }

def icosahedronEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,2),(2,3),(3,4),(4,5),(5,1),
   (1,6),(2,6),(2,7),(3,7),(3,8),(4,8),(4,9),(5,9),(5,10),(1,10),
   (6,7),(7,8),(8,9),(9,10),(10,6),
   (11,6),(11,7),(11,8),(11,9),(11,10)]

private def icoAdj (u v : Fin 12) : Bool :=
  match u.val with
  | 0 => v.val == 1 || v.val == 2 || v.val == 3 || v.val == 4 || v.val == 5
  | 1 => v.val == 0 || v.val == 2 || v.val == 5 || v.val == 6 || v.val == 10
  | 2 => v.val == 0 || v.val == 1 || v.val == 3 || v.val == 6 || v.val == 7
  | 3 => v.val == 0 || v.val == 2 || v.val == 4 || v.val == 7 || v.val == 8
  | 4 => v.val == 0 || v.val == 3 || v.val == 5 || v.val == 8 || v.val == 9
  | 5 => v.val == 0 || v.val == 1 || v.val == 4 || v.val == 9 || v.val == 10
  | 6 => v.val == 1 || v.val == 2 || v.val == 7 || v.val == 10 || v.val == 11
  | 7 => v.val == 2 || v.val == 3 || v.val == 6 || v.val == 8 || v.val == 11
  | 8 => v.val == 3 || v.val == 4 || v.val == 7 || v.val == 9 || v.val == 11
  | 9 => v.val == 4 || v.val == 5 || v.val == 8 || v.val == 10 || v.val == 11
  | 10 => v.val == 1 || v.val == 5 || v.val == 6 || v.val == 9 || v.val == 11
  | _ => v.val == 6 || v.val == 7 || v.val == 8 || v.val == 9 || v.val == 10

def icosahedronGraph : SimpleGraph 12 where
  adj := icoAdj
  symm := by decide
  irrefl := by decide

/-- **Theorem (§3.3.2 Icosahedron Non-3-Tree Planar Witness)**:
    The 12-vertex, 30-edge regular icosahedron (`χ = 4`, not a planar 3-tree)
    satisfies `χ_{1/2}(Γ(Ico)) ≤ 3`. -/
theorem icosahedron_half_three : Nonempty (HalfMetricColoring icosahedronGraph 3) := by
  let col : Fin 12 → Fin 4 := fun v => match v.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 3
    | 6 => 3 | 7 => 0 | 8 => 3 | 9 => 0 | 10 => 2 | _ => 1
  let outEdge : Fin 3 → Fin 12 → Option (Fin 12) := fun c x =>
    if c.val = 0 then
      match x.val with
      | 5 => some ⟨1, by omega⟩
      | 6 => some ⟨2, by omega⟩
      | 8 => some ⟨3, by omega⟩
      | _ => none
    else if c.val = 1 then
      match x.val with
      | 0 => some ⟨5, by omega⟩
      | 9 => some ⟨5, by omega⟩
      | 7 => some ⟨6, by omega⟩
      | 6 => some ⟨10, by omega⟩
      | 10 => some ⟨5, by omega⟩
      | 5 => some ⟨4, by omega⟩
      | 4 => some ⟨8, by omega⟩
      | _ => none
    else
      match x.val with
      | 7 => some ⟨8, by omega⟩
      | 1 => some ⟨6, by omega⟩
      | 6 => some ⟨11, by omega⟩
      | 11 => some ⟨8, by omega⟩
      | 8 => some ⟨9, by omega⟩
      | _ => none
  let rank : Fin 3 → Fin 12 → Nat := fun c x =>
    if c.val = 0 then
      match x.val with | 5 => 0 | 6 => 0 | 8 => 0 | _ => 1
    else if c.val = 1 then
      match x.val with
      | 7 => 0 | 0 => 0 | 9 => 0 | 6 => 1 | 10 => 2 | 5 => 3 | 4 => 4 | 8 => 5 | _ => 6
    else
      match x.val with
      | 7 => 0 | 1 => 0 | 6 => 1 | 11 => 2 | 8 => 3 | 9 => 4 | _ => 5
  let cstar : Fin 12 → Fin 3 := fun _ => ⟨0, by omega⟩
  exact criterion_A1_A3_implies_half_three icosahedronGraph col outEdge rank cstar
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Count of edges of `G` joining `A` and `B`. -/
def bipartiteCrossEdges {n : Nat} (G : SimpleGraph n) (A B : Fin n → Bool) : Nat :=
  edgeCountOn (fun u v => G.adj u v && ((A u && B v) || (B u && A v))) (fun _ => true)

private theorem countP_le_countP_of_imp_list {α : Type} {p q : α → Bool} :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      simp only [List.countP_cons]
      have ih := countP_le_countP_of_imp_list xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      by_cases hp : p x = true
      · have hq := h x List.mem_cons_self hp
        simp only [hp, hq, ↓reduceIte]; omega
      · have hpf : p x = false := Bool.eq_false_iff.mpr hp
        by_cases hq : q x = true <;> simp [hpf, hq] <;> omega

private theorem edgeCountOn_mono_pred {n : Nat}
    {E₁ E₂ : Fin n → Fin n → Bool} {S₁ S₂ : Fin n → Bool}
    (h : ∀ u v : Fin n, u.val < v.val → S₁ u = true → S₁ v = true → E₁ u v = true →
      S₂ u = true ∧ S₂ v = true ∧ E₂ u v = true) :
    edgeCountOn E₁ S₁ ≤ edgeCountOn E₂ S₂ := by
  dsimp [edgeCountOn]
  apply sum_map_le_sum_map
  intro u _
  by_cases hu1 : S₁ u = true
  · by_cases hu2 : S₂ u = true
    · simp only [hu1, hu2, ↓reduceIte]
      apply countP_le_countP_of_imp_list
      intro v _ hv
      rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, he1⟩
      rcases Bool.and_eq_true_iff.mp hv1 with ⟨hsv1, hlt⟩
      rcases decide_eq_true_iff.mp hlt with hlt'
      have hs := h u v hlt' hu1 hsv1 he1
      simp only [hs.2.1, decide_eq_true hlt', hs.2.2, Bool.and_self]
    · have hzero : (List.finRange n).countP
          (fun v => S₁ v && decide (u.val < v.val) && E₁ u v) = 0 := by
        apply List.countP_eq_zero.mpr
        intro v _ hv
        rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, he1⟩
        rcases Bool.and_eq_true_iff.mp hv1 with ⟨hsv1, hlt⟩
        have hs := h u v (decide_eq_true_iff.mp hlt) hu1 hsv1 he1
        exact absurd hs.1 hu2
      simp only [hu1, hu2, ↓reduceIte, Bool.false_eq_true, hzero, Nat.le_refl]
  · simp [hu1]

private theorem edgeCountOn_add3_bound {n : Nat}
    (E E₁ E₂ E₃ : Fin n → Fin n → Bool)
    (h : ∀ u v : Fin n, u.val < v.val → E u v = true →
      E₁ u v = true ∨ E₂ u v = true ∨ E₃ u v = true) :
    edgeCountOn E (fun _ => true) ≤
      edgeCountOn E₁ (fun _ => true) +
      edgeCountOn E₂ (fun _ => true) +
      edgeCountOn E₃ (fun _ => true) := by
  dsimp [edgeCountOn]
  simp only [Bool.true_and]
  have step : ∀ l : List (Fin n),
      (l.map (fun u => (List.finRange n).countP (fun v => decide (u.val < v.val) && E u v))).sum ≤
      (l.map (fun u => (List.finRange n).countP (fun v => decide (u.val < v.val) && E₁ u v))).sum +
      (l.map (fun u => (List.finRange n).countP (fun v => decide (u.val < v.val) && E₂ u v))).sum +
      (l.map (fun u => (List.finRange n).countP (fun v => decide (u.val < v.val) && E₃ u v))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons]
      have hrow : (List.finRange n).countP (fun v => decide (u.val < v.val) && E u v) ≤
          (List.finRange n).countP (fun v => decide (u.val < v.val) && E₁ u v) +
          (List.finRange n).countP (fun v => decide (u.val < v.val) && E₂ u v) +
          (List.finRange n).countP (fun v => decide (u.val < v.val) && E₃ u v) := by
        clear ih us
        induction (List.finRange n) with
        | nil => simp
        | cons v vs ihv =>
          simp only [List.countP_cons]
          by_cases hp : (decide (u.val < v.val) && E u v) = true
          · rcases Bool.and_eq_true_iff.mp hp with ⟨hlt, he⟩
            rcases decide_eq_true_iff.mp hlt with hlt'
            rcases h u v hlt' he with h1 | h2 | h3
            · have hp1 : (decide (u.val < v.val) && E₁ u v) = true := by simp [hlt', h1]
              simp only [hp, hp1, ↓reduceIte]; omega
            · have hp2 : (decide (u.val < v.val) && E₂ u v) = true := by simp [hlt', h2]
              simp only [hp, hp2, ↓reduceIte]; omega
            · have hp3 : (decide (u.val < v.val) && E₃ u v) = true := by simp [hlt', h3]
              simp only [hp, hp3, ↓reduceIte]; omega
          · have hpf : (decide (u.val < v.val) && E u v) = false := Bool.eq_false_iff.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      omega
  exact step (List.finRange n)

private theorem edgeCountOn_zero_of_false {n : Nat}
    {E : Fin n → Fin n → Bool} {S : Fin n → Bool}
    (h : ∀ u v : Fin n, u.val < v.val → S u = true → S v = true → E u v = false) :
    edgeCountOn E S = 0 := by
  dsimp [edgeCountOn]
  have hs : ∀ l : List (Fin n),
      (l.map (fun u => if S u = true then (List.finRange n).countP
        (fun v => S v && decide (u.val < v.val) && E u v) else 0)).sum = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]
      by_cases hu : S u = true
      · simp only [hu, ↓reduceIte]
        apply List.countP_eq_zero.mpr
        intro v _ hv
        rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, he⟩
        rcases Bool.and_eq_true_iff.mp hv1 with ⟨hsv, hlt⟩
        have hfl := h u v (decide_eq_true_iff.mp hlt) hu hsv
        rw [hfl] at he; cases he
      · simp [hu]
  exact hs (List.finRange n)

private theorem subsetCard_complement {n : Nat} (A : Fin n → Bool) :
    subsetCard A + subsetCard (fun v => !A v) = n := by
  dsimp [subsetCard]
  rw [countP_complement A (List.finRange n), List.length_finRange]

private theorem disj_cover_all_of_sum_eq {n : Nat} (A B : Fin n → Bool)
    (hdisj : ∀ v : Fin n, !(A v && B v) = true)
    (hsum : subsetCard A + subsetCard B = n) :
    ∀ v : Fin n, A v = false → B v = true := by
  dsimp [subsetCard] at hsum
  have hcomp := countP_complement A (List.finRange n)
  rw [List.length_finRange] at hcomp
  have hble : (List.finRange n).countP B ≤ (List.finRange n).countP (fun v => !A v) := by
    apply countP_le_countP_of_imp_list
    intro v _ hbv
    have hd := hdisj v
    by_cases ha : A v = true
    · simp [ha, hbv] at hd
    · simp [Bool.eq_false_iff.mpr ha]
  intro v hav
  apply Classical.byContradiction
  intro hbv
  have hbf : B v = false := Bool.eq_false_iff.mpr hbv
  have hlt : (List.finRange n).countP B < (List.finRange n).countP (fun v => !A v) := by
    have hgo : ∀ l : List (Fin n), v ∈ l →
        (∀ x, !(A x && B x) = true) →
        l.countP B < l.countP (fun x => !A x) := by
      intro l hmem hd
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
        simp only [List.countP_cons]
        have hxs : xs.countP B ≤ xs.countP (fun x => !A x) := by
          apply countP_le_countP_of_imp_list
          intro y _ hy
          by_cases hay : A y = true
          · have := hd y; simp [hay, hy] at this
          · simp [Bool.eq_false_iff.mpr hay]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hnax : (!A v) = true := by simp [hav]
          simp only [hbf, hnax, Bool.false_eq_true, ↓reduceIte]
          omega
        · have ih' := ih hmem'
          by_cases hbx : B x = true
          · have hnax : (!A x) = true := by
              by_cases hax : A x = true
              · have := hd x; simp [hax, hbx] at this
              · simp [Bool.eq_false_iff.mpr hax]
            simp only [hbx, hnax, ↓reduceIte]; omega
          · have hxf : B x = false := Bool.eq_false_iff.mpr hbx
            simp only [hxf, Bool.false_eq_true, ↓reduceIte]
            by_cases hax : (!A x) = true <;> simp [hax] <;> omega
    exact hgo (List.finRange n) (List.mem_finRange v) hdisj
  omega

private theorem countP_eq_one_unique {α : Type} (P : α → Bool) :
    ∀ l : List α, l.countP P = 1 → ∃ x ∈ l, ∀ y ∈ l, P y = true → y = x
  | [], h => by simp at h
  | a :: as, h => by
      rw [List.countP_cons] at h
      by_cases ha : P a = true
      · simp only [ha, ↓reduceIte] at h
        have h0 : as.countP P = 0 := by omega
        have hall := List.countP_eq_zero.mp h0
        refine ⟨a, List.mem_cons_self, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd hpy (hall y hy')
      · have haf : P a = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        rcases countP_eq_one_unique P as h with ⟨x, hx, huniq⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, fun y hy hpy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd hpy ha
          · exact huniq y hy' hpy⟩

private theorem edgeCountOn_le_one_of_unique {n : Nat} {E : Fin n → Fin n → Bool}
    (u₀ v₀ : Fin n) (huniq : ∀ u v : Fin n, u.val < v.val → E u v = true → u = u₀ ∧ v = v₀) :
    edgeCountOn E (fun _ => true) ≤ 1 := by
  dsimp [edgeCountOn]
  simp only [Bool.true_and]
  have hrow_aux : ∀ u : Fin n, ∀ l : List (Fin n), l.Nodup →
      (∀ v ∈ l, (decide (u.val < v.val) && E u v) = true → v = v₀) →
      l.countP (fun v => decide (u.val < v.val) && E u v) ≤ 1 := by
    intro u l hnd huv0
    induction l with
    | nil => simp
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
      rw [List.countP_cons]
      by_cases hpa : (decide (u.val < a.val) && E u a) = true
      · have hav0 : a = v₀ := huv0 a List.mem_cons_self hpa
        have h0 : as.countP (fun v => decide (u.val < v.val) && E u v) = 0 := by
          apply List.countP_eq_zero.mpr
          intro b hb hpb
          have hbv0 := huv0 b (List.mem_cons_of_mem _ hb) hpb
          exact ha (hav0.trans hbv0.symm ▸ hb)
        simp only [hpa, ↓reduceIte, h0]; omega
      · have hpf : (decide (u.val < a.val) && E u a) = false := Bool.eq_false_iff.mpr hpa
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hnd' (fun v hv h => huv0 v (List.mem_cons_of_mem _ hv) h)
  have hrow : ∀ u : Fin n,
      (List.finRange n).countP (fun v => decide (u.val < v.val) && E u v) ≤
        if u = u₀ then 1 else 0 := by
    intro u
    by_cases hu : u = u₀
    · subst hu
      simp only [↓reduceIte]
      exact hrow_aux u (List.finRange n) (List.nodup_finRange n)
        (fun v _ hv => let ⟨hlt, he⟩ := Bool.and_eq_true_iff.mp hv;
          (huniq u v (decide_eq_true_iff.mp hlt) he).2)
    · simp only [hu, ↓reduceIte]
      have h0 : (List.finRange n).countP (fun v => decide (u.val < v.val) && E u v) = 0 := by
        apply List.countP_eq_zero.mpr
        intro v _ hv
        rcases Bool.and_eq_true_iff.mp hv with ⟨hlt, he⟩
        exact hu (huniq u v (decide_eq_true_iff.mp hlt) he).1
      omega
  have hsum_nodup : ∀ l : List (Fin n), l.Nodup →
      (l.map (fun u => if u = u₀ then 1 else 0)).sum ≤ 1 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, hnda⟩
      simp only [List.map_cons, List.sum_cons]
      by_cases hua : a = u₀
      · have h0 : ∀ bs : List (Fin n), u₀ ∉ bs →
            (bs.map (fun u => if u = u₀ then 1 else 0)).sum = 0 := by
          intro bs
          induction bs with
          | nil => intro _; simp
          | cons b bs ihb =>
            intro hnb_mem
            simp only [List.map_cons, List.sum_cons]
            have hnb : b ≠ u₀ := fun h => hnb_mem (h ▸ List.mem_cons_self)
            have hrest := ihb (fun hm => hnb_mem (List.mem_cons_of_mem _ hm))
            simp only [hnb, ↓reduceIte, hrest, Nat.zero_add]
        have h0' := h0 as (hua ▸ ha)
        simp only [hua, ↓reduceIte, h0']
        decide
      · simp only [hua, ↓reduceIte, Nat.zero_add]
        exact ih hnda
  have hmap_le := sum_map_le_sum_map (List.finRange n)
    (fun u => (List.finRange n).countP (fun v => decide (u.val < v.val) && E u v))
    (fun u => if u = u₀ then 1 else 0) (fun u _ => hrow u)
  exact Nat.le_trans hmap_le (hsum_nodup (List.finRange n) (List.nodup_finRange n))

private theorem bipartiteCrossEdges_le_one_of_small {n : Nat} (G : SimpleGraph n)
    (A B : Fin n → Bool) (hsmall : subsetCard A + subsetCard B ≤ 2) :
    (subsetCard A = 0 ∨ subsetCard B = 0 → bipartiteCrossEdges G A B = 0) ∧
    bipartiteCrossEdges G A B ≤ 1 := by
  have hz : subsetCard A = 0 ∨ subsetCard B = 0 → bipartiteCrossEdges G A B = 0 := by
    intro hor
    apply edgeCountOn_zero_of_false
    intro u v _ _ _
    rcases hor with ha0 | hb0
    · have hall := List.countP_eq_zero.mp ha0
      have haf : A u = false := Bool.eq_false_iff.mpr (hall u (List.mem_finRange u))
      have hbf : A v = false := Bool.eq_false_iff.mpr (hall v (List.mem_finRange v))
      simp [haf, hbf]
    · have hall := List.countP_eq_zero.mp hb0
      have haf : B u = false := Bool.eq_false_iff.mpr (hall u (List.mem_finRange u))
      have hbf : B v = false := Bool.eq_false_iff.mpr (hall v (List.mem_finRange v))
      simp [haf, hbf]
  refine ⟨hz, ?_⟩
  by_cases hor : subsetCard A = 0 ∨ subsetCard B = 0
  · exact Nat.le_trans (Nat.le_of_eq (hz hor)) (Nat.zero_le 1)
  · have ha1 : subsetCard A = 1 := by omega
    have hb1 : subsetCard B = 1 := by omega
    rcases countP_eq_one_unique A (List.finRange n) ha1 with ⟨a₀, _, huniqA⟩
    rcases countP_eq_one_unique B (List.finRange n) hb1 with ⟨b₀, _, huniqB⟩
    by_cases hlt : a₀.val < b₀.val
    · apply edgeCountOn_le_one_of_unique a₀ b₀
      intro u v huv he
      rcases Bool.and_eq_true_iff.mp he with ⟨_, hcross⟩
      rcases Bool.or_eq_true_iff.mp hcross with hab | hba
      · rcases Bool.and_eq_true_iff.mp hab with ⟨hau, hbv⟩
        exact ⟨huniqA u (List.mem_finRange u) hau, huniqB v (List.mem_finRange v) hbv⟩
      · rcases Bool.and_eq_true_iff.mp hba with ⟨hbu, hav⟩
        have hu := huniqB u (List.mem_finRange u) hbu
        have hv := huniqA v (List.mem_finRange v) hav
        rw [hu, hv] at huv; omega
    · apply edgeCountOn_le_one_of_unique b₀ a₀
      intro u v huv he
      rcases Bool.and_eq_true_iff.mp he with ⟨_, hcross⟩
      rcases Bool.or_eq_true_iff.mp hcross with hab | hba
      · rcases Bool.and_eq_true_iff.mp hab with ⟨hau, hbv⟩
        have hu := huniqA u (List.mem_finRange u) hau
        have hv := huniqB v (List.mem_finRange v) hbv
        rw [hu, hv] at huv; omega
      · rcases Bool.and_eq_true_iff.mp hba with ⟨hbu, hav⟩
        exact ⟨huniqB u (List.mem_finRange u) hbu, huniqA v (List.mem_finRange v) hav⟩

/-- **Theorem (§3.3.2 Sharp Lower Bound `χ_{1/2}(Γ(G)) ≥ 3` for Planar Triangulations `n ≥ 5`)**:
    Every planar triangulation on `n ≥ 5` vertices (`|E(G)| ≥ 3n - 6` and satisfying Euler's planar
    bipartite bound `e(A, B) ≤ 2(|A| + |B|) - 4` for disjoint `A, B` with `|A| + |B| ≥ 3`)
    cannot be `(1/2, 2)`-colored. (Sharp at `n = 5`, since `K_4` is `(1/2, 2)`-colorable.) -/
theorem planar_triangulation_needs_three {n : Nat} (G : SimpleGraph n)
    (hn : 5 ≤ n) (htri : 3 * n - 6 ≤ edgeCount G)
    (h_euler_bip : ∀ (A B : Fin n → Bool),
      (∀ v : Fin n, !(A v && B v) = true) →
      3 ≤ subsetCard A + subsetCard B →
      bipartiteCrossEdges G A B ≤ 2 * (subsetCard A + subsetCard B) - 4) :
    ¬ Nonempty (HalfMetricColoring G 2) := by
  rintro ⟨hc⟩
  let i0 : Fin 2 := ⟨0, by omega⟩
  let i1 : Fin 2 := ⟨1, by omega⟩
  let A := V' hc i0
  let B := V' hc i1
  let a := subsetCard A
  let b := subsetCard B
  have hdisj : ∀ v : Fin n, !(A v && B v) = true := by
    intro v
    by_cases ha : A v = true
    · by_cases hb : B v = true
      · exfalso
        have heq := V'_disj hc ha hb
        have h01 : i0 ≠ i1 := fun h => by
          have hv : i0.val = i1.val := congrArg Fin.val h
          dsimp [i0, i1] at hv; omega
        exact h01 heq
      · simp [ha, Bool.eq_false_iff.mpr hb]
    · simp [Bool.eq_false_iff.mpr ha]
  have hab_le_n : a + b ≤ n := by
    have hcA := subsetCard_complement A
    have hble : subsetCard B ≤ subsetCard (fun v => !A v) := by
      apply countP_le_countP_of_imp_list
      intro v _ hbv
      by_cases ha : A v = true
      · have hd := hdisj v; simp [ha, hbv] at hd
      · simp [Bool.eq_false_iff.mpr ha]
    dsimp [a, b]
    omega
  have he_sum : edgeCount G ≤
      edgeCountOn (Ebool hc i0) (fun _ => true) +
      edgeCountOn (Ebool hc i1) (fun _ => true) +
      bipartiteCrossEdges G A B := by
    apply edgeCountOn_add3_bound
    intro u v _ hadj
    rcases edge_decomp_V' hc hadj with ⟨i, hi⟩ | ⟨i, j, hij, hui, hvj⟩
    · have hi' : i = i0 ∨ i = i1 := by
        have := i.isLt
        by_cases h0 : i.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp [i1]; omega)
      rcases hi' with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
    · right; right
      have hi' : i = i0 ∨ i = i1 := by
        have := i.isLt
        by_cases h0 : i.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp [i1]; omega)
      have hj' : j = i0 ∨ j = i1 := by
        have := j.isLt
        by_cases h0 : j.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp [i1]; omega)
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl hij
      · simp [hadj, A, B, hui, hvj]
      · simp [hadj, A, B, hui, hvj]
      · exact absurd rfl hij
  have he0_sub : edgeCountOn (Ebool hc i0) (fun _ => true) ≤
      edgeCountOn (Ebool hc i0) (fun v => !A v) := by
    apply edgeCountOn_mono_pred
    intro u v _ _ _ he
    have hu : A u = false := by
      by_cases h : A u = true
      · exact absurd he (Vbool_disjoint_Ebool hc i0 (V'_sub_Vbool hc h))
      · exact Bool.eq_false_iff.mpr h
    have hv : A v = false := by
      by_cases h : A v = true
      · have he' : Ebool hc i0 v u = true := by rw [Ebool_symm]; exact he
        exact absurd he' (Vbool_disjoint_Ebool hc i0 (V'_sub_Vbool hc h))
      · exact Bool.eq_false_iff.mpr h
    exact ⟨by simp [hu], by simp [hv], he⟩
  have he1_sub : edgeCountOn (Ebool hc i1) (fun _ => true) ≤
      edgeCountOn (Ebool hc i1) (fun v => !B v) := by
    apply edgeCountOn_mono_pred
    intro u v _ _ _ he
    have hu : B u = false := by
      by_cases h : B u = true
      · exact absurd he (Vbool_disjoint_Ebool hc i1 (V'_sub_Vbool hc h))
      · exact Bool.eq_false_iff.mpr h
    have hv : B v = false := by
      by_cases h : B v = true
      · have he' : Ebool hc i1 v u = true := by rw [Ebool_symm]; exact he
        exact absurd he' (Vbool_disjoint_Ebool hc i1 (V'_sub_Vbool hc h))
      · exact Bool.eq_false_iff.mpr h
    exact ⟨by simp [hu], by simp [hv], he⟩
  have he0_forest : a < n → edgeCountOn (Ebool hc i0) (fun v => !A v) ≤ n - a - 1 := by
    intro han
    have hcA := subsetCard_complement A
    have hcomp_eq : subsetCard (fun v => !A v) = n - a := by dsimp [a]; omega
    exact forest_edge_bound (Ebool_symm hc i0) (Ebool_irrefl hc i0)
      (Ebool_forest_deg1 hc i0) (n - a) (fun v => !A v) hcomp_eq (by omega)
  have he1_forest : b < n → edgeCountOn (Ebool hc i1) (fun v => !B v) ≤ n - b - 1 := by
    intro hbn
    have hcB := subsetCard_complement B
    have hcomp_eq : subsetCard (fun v => !B v) = n - b := by dsimp [b]; omega
    exact forest_edge_bound (Ebool_symm hc i1) (Ebool_irrefl hc i1)
      (Ebool_forest_deg1 hc i1) (n - b) (fun v => !B v) hcomp_eq (by omega)
  by_cases hfull : a + b = n
  · have hcovA := disj_cover_all_of_sum_eq A B hdisj hfull
    have hcovB := disj_cover_all_of_sum_eq B A
      (fun v => by have := hdisj v; rw [Bool.and_comm] at this; exact this)
      (by dsimp [a, b] at hfull; omega)
    have he0_0 : edgeCountOn (Ebool hc i0) (fun v => !A v) = 0 := by
      apply edgeCountOn_zero_of_false
      intro u v _ hu hv
      have huA : A u = false := by simp at hu; exact hu
      have hvA : A v = false := by simp at hv; exact hv
      have huB := hcovA u huA
      have hvB := hcovA v hvA
      have hnadj := Vbool_indep hc i1 (V'_sub_Vbool hc huB) (V'_sub_Vbool hc hvB)
      by_cases he : Ebool hc i0 u v = true
      · have hadj := Ebool_sub_G hc i0 he; rw [hnadj] at hadj; cases hadj
      · exact Bool.eq_false_iff.mpr he
    have he1_0 : edgeCountOn (Ebool hc i1) (fun v => !B v) = 0 := by
      apply edgeCountOn_zero_of_false
      intro u v _ hu hv
      have huB : B u = false := by simp at hu; exact hu
      have hvB : B v = false := by simp at hv; exact hv
      have huA := hcovB u huB
      have hvA := hcovB v hvB
      have hnadj := Vbool_indep hc i0 (V'_sub_Vbool hc huA) (V'_sub_Vbool hc hvA)
      by_cases he : Ebool hc i1 u v = true
      · have hadj := Ebool_sub_G hc i1 he; rw [hnadj] at hadj; cases hadj
      · exact Bool.eq_false_iff.mpr he
    have hbip := h_euler_bip A B hdisj (by dsimp [a, b] at hfull; omega)
    have h1 : edgeCountOn (Ebool hc i0) (fun _ => true) = 0 := by omega
    have h2 : edgeCountOn (Ebool hc i1) (fun _ => true) = 0 := by omega
    dsimp [a, b] at hfull
    omega
  · by_cases hbig : 3 ≤ a + b
    · have han : a < n := by omega
      have hbn : b < n := by omega
      have hf0 := Nat.le_trans he0_sub (he0_forest han)
      have hf1 := Nat.le_trans he1_sub (he1_forest hbn)
      have hbip := h_euler_bip A B hdisj hbig
      dsimp [a, b] at hf0 hf1 hab_le_n hfull
      omega
    · have hsmall : a + b ≤ 2 := by omega
      have han : a < n := by omega
      have hbn : b < n := by omega
      have hf0 := Nat.le_trans he0_sub (he0_forest han)
      have hf1 := Nat.le_trans he1_sub (he1_forest hbn)
      have hsmall_spec := bipartiteCrossEdges_le_one_of_small G A B hsmall
      by_cases hor : a = 0 ∨ b = 0
      · have hbip0 := hsmall_spec.1 hor
        dsimp [a, b] at hf0 hf1 hsmall hbip0
        omega
      · have hbip1 := hsmall_spec.2
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        dsimp [a, b] at hf0 hf1 ha1 hb1
        omega

/-! ## Section 20: Continuous `r`-Brambles Unboundedness (§3.4) & Full Axiom Audit -/

structure EdgeSubinterval where
  lo : RatQ
  hi : RatQ
  hlo : RatQ.zero ≤ lo
  hle : lo ≤ hi
  hhi : hi ≤ RatQ.one

def IsRTouching (r : RatQ) (I J : EdgeSubinterval) : Prop :=
  I.lo ≤ J.hi.add r ∧ J.lo ≤ I.hi.add r

def HitsInterval (x : RatQ) (I : EdgeSubinterval) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

private theorem RatQ.div2m_lt_div2m {p q m : Nat} (hm : 1 ≤ m) (hpq : p < q) :
    RatQ.mkQ (p : Int) (2 * m) (by omega) < RatQ.mkQ (q : Int) (2 * m) (by omega) := by
  rw [RatQ.lt_iff]; dsimp [RatQ.mkQ]; push_cast
  exact Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hpq) (by omega)

private theorem RatQ.div2m_le_div2m {p q m : Nat} (hm : 1 ≤ m) (hpq : p ≤ q) :
    RatQ.mkQ (p : Int) (2 * m) (by omega) ≤ RatQ.mkQ (q : Int) (2 * m) (by omega) := by
  rw [RatQ.le_iff]; dsimp [RatQ.mkQ]; push_cast
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hpq) (by omega)

private theorem RatQ.mul_lt_mul_of_pos_right_q {a b δ : RatQ} (hab : a < b) (hδ : RatQ.zero < δ) :
    a.mul δ < b.mul δ := by
  rw [RatQ.lt_iff] at hab hδ ⊢
  dsimp [RatQ.mul, RatQ.zero, RatQ.ofInt] at *
  have hd0 : 0 < δ.num := by simp only [Int.zero_mul, Int.mul_one] at hδ; exact hδ
  have hden := RatQ.den_int_pos δ
  have hpos : (0 : Int) < δ.num * (δ.den : Int) := Int.mul_pos hd0 hden
  have h1 : (a.num * δ.num) * ((b.den : Int) * (δ.den : Int)) =
      (a.num * (b.den : Int)) * (δ.num * (δ.den : Int)) := by ac_rfl
  have h2 : (b.num * δ.num) * ((a.den : Int) * (δ.den : Int)) =
      (b.num * (a.den : Int)) * (δ.num * (δ.den : Int)) := by ac_rfl
  push_cast; rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_right hab hpos

private theorem RatQ.mul_le_mul_of_nonneg_right_q {a b δ : RatQ} (hab : a ≤ b) (hδ : RatQ.zero ≤ δ) :
    a.mul δ ≤ b.mul δ := by
  rw [RatQ.le_iff] at hab hδ ⊢
  dsimp [RatQ.mul, RatQ.zero, RatQ.ofInt] at *
  have hd0 : 0 ≤ δ.num := by simp only [Int.zero_mul, Int.mul_one] at hδ; exact hδ
  have hden := RatQ.den_int_pos δ
  have hnn : (0 : Int) ≤ δ.num * (δ.den : Int) := Int.mul_nonneg hd0 (Int.le_of_lt hden)
  have h1 : (a.num * δ.num) * ((b.den : Int) * (δ.den : Int)) =
      (a.num * (b.den : Int)) * (δ.num * (δ.den : Int)) := by ac_rfl
  have h2 : (b.num * δ.num) * ((a.den : Int) * (δ.den : Int)) =
      (b.num * (a.den : Int)) * (δ.num * (δ.den : Int)) := by ac_rfl
  push_cast; rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_right hab hnn

private theorem RatQ.zero_mul_le (δ : RatQ) : RatQ.zero ≤ RatQ.zero.mul δ := by
  rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.mul, RatQ.ofInt]; push_cast
  simp only [Int.zero_mul]; exact Int.le_refl _

private theorem RatQ.one_mul_le {δ : RatQ} (hδ : δ ≤ RatQ.one) :
    RatQ.one.mul δ ≤ RatQ.one := by
  rw [RatQ.le_iff] at hδ ⊢
  dsimp [RatQ.one, RatQ.mul, RatQ.ofInt] at *; push_cast; simp only [Int.one_mul, Int.mul_one] at *; exact hδ

private theorem RatQ.one_mul_le_self {δ : RatQ} : RatQ.one.mul δ ≤ δ := by
  rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.mul, RatQ.ofInt]; push_cast
  simp only [Int.one_mul]; exact Int.le_refl _

private theorem list_pigeonhole_classical {α β : Type} :
    ∀ (l : List α) (B : List β) (f : α → β),
      l.Nodup → (∀ a ∈ l, f a ∈ B) →
      (∀ a₁ ∈ l, ∀ a₂ ∈ l, f a₁ = f a₂ → a₁ = a₂) →
      l.length ≤ B.length
  | [], _, _, _, _, _ => Nat.zero_le _
  | a :: as, B, f, hnd, hmem, hinj => by
      classical
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_as⟩
      let B' := B.filter (fun y => !decide (y = f a))
      have hlen_lt : B'.length < B.length := by
        have hfa : f a ∈ B := hmem a List.mem_cons_self
        have hgo : ∀ bs : List β, f a ∈ bs →
            (bs.filter (fun z => !decide (z = f a))).length < bs.length := by
          intro bs hbs
          induction bs with
          | nil => cases hbs
          | cons y ys ih =>
            rw [List.filter_cons]
            rcases List.mem_cons.mp hbs with rfl | hbs'
            · simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hle : (ys.filter (fun z => !decide (z = f a))).length ≤ ys.length := by
                rw [length_filter_eq_countP]; exact countP_le_length _ _
              simp only [List.length_cons]; omega
            · have ih' := ih hbs'
              by_cases hy : (!decide (y = f a)) = true
              · simp only [hy, ↓reduceIte, List.length_cons]; omega
              · have hyf : (!decide (y = f a)) = false := Bool.eq_false_iff.mpr hy
                simp only [hyf, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        exact hgo B hfa
      have has_le : as.length ≤ B'.length := by
        apply list_pigeonhole_classical as B' f hnd_as
        · intro x hx
          apply List.mem_filter.mpr
          refine ⟨hmem x (List.mem_cons_of_mem _ hx), ?_⟩
          have hne : f x ≠ f a := fun heq =>
            ha_not (hinj x (List.mem_cons_of_mem _ hx) a List.mem_cons_self heq ▸ hx)
          simp [hne]
        · intro x hx y hy hxy
          exact hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
      simp only [List.length_cons]; omega

/-- **Theorem (§3.4 Continuous `r`-Brambles Have Unbounded Order for Every `r > 0`)**:
    In any graph `G` with at least one edge `{u, v}` and any radius `r > 0`, for every `m ≥ 1`
    there exist `m` pairwise disjoint, pairwise `r`-touching closed sub-intervals on edge `{u, v}`,
    so every hitting set `H` of these intervals has cardinality `|H| ≥ m`. -/
theorem continuous_bramble_unbounded_of_edge {n : Nat} (G : SimpleGraph n)
    (u v : Fin n) (_hadj : G.adj u v = true) (_hlt : u.val < v.val)
    {r : RatQ} (hr0 : RatQ.zero < r) (m : Nat) (hm : 1 ≤ m) :
    ∃ B : Fin m → EdgeSubinterval,
      (∀ i j : Fin m, i.val < j.val → (B i).hi < (B j).lo) ∧
      (∀ i j : Fin m, IsRTouching r (B i) (B j)) ∧
      (∀ H : List RatQ, (∀ i : Fin m, ∃ x ∈ H, HitsInterval x (B i)) → m ≤ H.length) := by
  let δ := RatQ.min r RatQ.one
  have h1_pos : RatQ.zero < RatQ.one := by
    rw [RatQ.lt_iff]; dsimp [RatQ.zero, RatQ.one, RatQ.ofInt]; omega
  have hδ_pos : RatQ.zero < δ := RatQ.min_pos hr0 h1_pos
  have hδ_nn : RatQ.zero ≤ δ := RatQ.le_of_lt hδ_pos
  have hδ_le_r : δ ≤ r := RatQ.min_le_left r RatQ.one
  have hδ_le_1 : δ ≤ RatQ.one := RatQ.min_le_right r RatQ.one
  let B : Fin m → EdgeSubinterval := fun i =>
    let lo_q := RatQ.mkQ ((2 * i.val : Nat) : Int) (2 * m) (by omega)
    let hi_q := RatQ.mkQ ((2 * i.val + 1 : Nat) : Int) (2 * m) (by omega)
    let one_q := RatQ.mkQ ((2 * m : Nat) : Int) (2 * m) (by omega)
    have h0_lo : RatQ.zero ≤ lo_q := by
      rw [RatQ.le_iff]; dsimp [RatQ.zero, RatQ.ofInt, lo_q, RatQ.mkQ]; omega
    have hlo_hi : lo_q ≤ hi_q := RatQ.div2m_le_div2m hm (by omega)
    have hhi_oneq : hi_q ≤ one_q := RatQ.div2m_le_div2m hm (by
      have hi_lt : i.val < m := i.isLt
      omega)
    have honeq_one : one_q ≤ RatQ.one := by
      rw [RatQ.le_iff]; dsimp [one_q, RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast
      simp only [Int.mul_one, Int.one_mul]; exact Int.le_refl _
    { lo := lo_q.mul δ
      hi := hi_q.mul δ
      hlo := RatQ.le_trans (RatQ.zero_mul_le δ) (RatQ.mul_le_mul_of_nonneg_right_q h0_lo hδ_nn)
      hle := RatQ.mul_le_mul_of_nonneg_right_q hlo_hi hδ_nn
      hhi := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right_q (RatQ.le_trans hhi_oneq honeq_one) hδ_nn)
        (RatQ.one_mul_le hδ_le_1) }
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j hij
    have h2 : 2 * i.val + 1 < 2 * j.val := by omega
    exact RatQ.mul_lt_mul_of_pos_right_q (RatQ.div2m_lt_div2m hm h2) hδ_pos
  · intro i j
    have hle_δ : ∀ k : Fin m, (B k).lo ≤ δ := by
      intro k
      have hk1 : RatQ.mkQ ((2 * k.val : Nat) : Int) (2 * m) (by omega) ≤ RatQ.one := by
        rw [RatQ.le_iff]; dsimp [RatQ.one, RatQ.ofInt, RatQ.mkQ]; push_cast
        have hk_lt : k.val < m := k.isLt
        have hnat : 2 * k.val ≤ 2 * m := by omega
        have hint : ((2 * k.val : Nat) : Int) ≤ ((2 * m : Nat) : Int) := Int.ofNat_le.mpr hnat
        omega
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right_q hk1 hδ_nn) RatQ.one_mul_le_self
    have hδ_add : ∀ k : Fin m, δ ≤ (B k).hi.add r := fun k =>
      RatQ.le_trans hδ_le_r (RatQ.le_trans (RatQ.le_zero_add r)
        (RatQ.add_le_add (RatQ.le_trans (B k).hlo (B k).hle) (RatQ.le_refl r)))
    exact ⟨RatQ.le_trans (hle_δ i) (hδ_add j), RatQ.le_trans (hle_δ j) (hδ_add i)⟩
  · intro H hH
    let f : Fin m → RatQ := fun i => Classical.choose (hH i)
    have hf_mem : ∀ i ∈ List.finRange m, f i ∈ H := fun i _ =>
      (Classical.choose_spec (hH i)).1
    have hf_hit : ∀ i : Fin m, HitsInterval (f i) (B i) := fun i =>
      (Classical.choose_spec (hH i)).2
    have h_inj : ∀ i ∈ List.finRange m, ∀ j ∈ List.finRange m, f i = f j → i = j := by
      intro i _ j _ hij
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · exfalso
        have h2 : 2 * i.val + 1 < 2 * j.val := by omega
        have hdisj : (B i).hi < (B j).lo :=
          RatQ.mul_lt_mul_of_pos_right_q (RatQ.div2m_lt_div2m hm h2) hδ_pos
        have h1 : f i ≤ (B i).hi := (hf_hit i).2
        have h2' : (B j).lo ≤ f i := hij ▸ (hf_hit j).1
        exact RatQ.not_le_of_lt (RatQ.lt_of_le_of_lt (RatQ.le_trans h2' h1) hdisj) (RatQ.le_refl _)
      · exact Fin.ext heq
      · exfalso
        have h2 : 2 * j.val + 1 < 2 * i.val := by omega
        have hdisj : (B j).hi < (B i).lo :=
          RatQ.mul_lt_mul_of_pos_right_q (RatQ.div2m_lt_div2m hm h2) hδ_pos
        have h1 : f j ≤ (B j).hi := (hf_hit j).2
        have h2' : (B i).lo ≤ f j := hij ▸ (hf_hit i).1
        exact RatQ.not_le_of_lt (RatQ.lt_of_le_of_lt (RatQ.le_trans h2' h1) hdisj) (RatQ.le_refl _)
    have hlen := list_pigeonhole_classical (List.finRange m) H f (List.nodup_finRange m) hf_mem h_inj
    rw [List.length_finRange] at hlen
    exact hlen

/-! ## Axiom Audit (§§3.1–3.4 Complete Verification) -/

-- Original §3.3.3 main theorems (all 13 preserved intact)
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

-- §3.1.3 Continuous Independent Set (α_r)
#print axioms alpha_r_le_n_of_gt_half
#print axioms alpha_r_third_approx_half_to_one
#print axioms incidence_clique_alpha_r_exact
#print axioms pendant_alpha_r_exact
#print axioms subdiv_pendant_alpha_r_exact

-- §3.2.1 Continuous Gallai & Exact K_n Small-r Bounds (α_r + β_r)
#print axioms alpha_plus_beta_le_2n_gt_half
#print axioms edgeless_alpha_plus_beta_eq_2n
#print axioms disjoint_intervals_sum_le
#print axioms covering_intervals_sum_ge
#print axioms small_r_cover_upper_bound
#print axioms small_r_indep_lower_bound
#print axioms small_r_indep_upper_bound
#print axioms complete_edgeList_length
#print axioms small_r_complete_exact

-- §3.2.4 Continuous Covering (β_r) Factor-2 & Exact Reductions
#print axioms pendant_beta_int_exact
#print axioms beta_r_domset_half_to_two
#print axioms beta_r_domset_ge_two
#print axioms beta_r_domset_factor2

-- §3.3.2 Planar (1/2, 3)-Colorability & Sharp Triangulation Lower Bound
#print axioms criterion_A1_A3_implies_half_three
#print axioms planar3tree_half_three
#print axioms paper_K4_plus_half_three
#print axioms icosahedron_half_three
#print axioms planar_triangulation_needs_three

-- §3.4 Continuous r-Brambles
#print axioms continuous_bramble_unbounded_of_edge

end ContinuousChromaticBounds

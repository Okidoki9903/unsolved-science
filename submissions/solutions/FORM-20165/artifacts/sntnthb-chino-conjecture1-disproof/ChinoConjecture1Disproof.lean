/-
  Disproof of Conjecture 1 and Ancillarity of G^2_{QS} in
  Naohito Chino (2012), "A Brief Survey of Asymmetric MDS and Some Open Problems",
  Behaviormetrika, Vol. 39, No. 1, pp. 127-165 (Problem 1, Conjecture 1, p. 149).

  Self-contained Lean 4 (v4.36.0) formalization using only Init (zero external imports).
-/

namespace ChinoConjecture1

/-! ## Section 1: Nonnegative Rationals (`NNRat`) -/

structure RawQ where
  num : Nat
  den : Nat
  den_pos : 0 < den

def RawQ.equiv (a b : RawQ) : Prop :=
  a.num * b.den = b.num * a.den

theorem RawQ.equiv_refl (a : RawQ) : RawQ.equiv a a := rfl

theorem RawQ.equiv_symm {a b : RawQ} (h : RawQ.equiv a b) : RawQ.equiv b a := h.symm

theorem RawQ.equiv_trans {a b c : RawQ} (hab : RawQ.equiv a b) (hbc : RawQ.equiv b c) :
    RawQ.equiv a c := by
  unfold RawQ.equiv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h1

instance RawQ.setoid : Setoid RawQ where
  r := RawQ.equiv
  iseqv := ⟨RawQ.equiv_refl, RawQ.equiv_symm, RawQ.equiv_trans⟩

abbrev NNRat : Type := Quotient RawQ.setoid

def NNRat.mk (a : RawQ) : NNRat := Quotient.mk RawQ.setoid a

def NNRat.ofNat (n : Nat) : NNRat := NNRat.mk ⟨n, 1, Nat.zero_lt_one⟩

def NNRat.frac (num den : Nat) (h : 0 < den) : NNRat := NNRat.mk ⟨num, den, h⟩

instance : OfNat NNRat n where
  ofNat := NNRat.ofNat n

theorem NNRat.sound {a b : RawQ} (h : RawQ.equiv a b) : NNRat.mk a = NNRat.mk b :=
  Quotient.sound h

theorem NNRat.exact {a b : RawQ} (h : NNRat.mk a = NNRat.mk b) : RawQ.equiv a b :=
  Quotient.exact h

def RawQ.add (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RawQ.mul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem RawQ.add_equiv {a1 a2 b1 b2 : RawQ}
    (ha : RawQ.equiv a1 a2) (hb : RawQ.equiv b1 b2) :
    RawQ.equiv (RawQ.add a1 b1) (RawQ.add a2 b2) := by
  unfold RawQ.equiv RawQ.add at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by ac_rfl
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by ac_rfl
  rw [h1, h2]

theorem RawQ.mul_equiv {a1 a2 b1 b2 : RawQ}
    (ha : RawQ.equiv a1 a2) (hb : RawQ.equiv b1 b2) :
    RawQ.equiv (RawQ.mul a1 b1) (RawQ.mul a2 b2) := by
  unfold RawQ.equiv RawQ.mul at *
  dsimp only
  calc a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by ac_rfl

def NNRat.add : NNRat → NNRat → NNRat :=
  Quotient.lift₂ (fun a b => NNRat.mk (RawQ.add a b))
    (fun _ _ _ _ ha hb => NNRat.sound (RawQ.add_equiv ha hb))

def NNRat.mul : NNRat → NNRat → NNRat :=
  Quotient.lift₂ (fun a b => NNRat.mk (RawQ.mul a b))
    (fun _ _ _ _ ha hb => NNRat.sound (RawQ.mul_equiv ha hb))

instance : Add NNRat := ⟨NNRat.add⟩
instance : Mul NNRat := ⟨NNRat.mul⟩

def NNRat.pow (x : NNRat) : Nat → NNRat
  | 0 => 1
  | n + 1 => x * NNRat.pow x n

instance : Pow NNRat Nat := ⟨NNRat.pow⟩

def RawQ.le (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

theorem RawQ.le_iff_of_equiv {a1 a2 b1 b2 : RawQ}
    (ha : RawQ.equiv a1 a2) (hb : RawQ.equiv b1 b2) :
    RawQ.le a1 b1 ↔ RawQ.le a2 b2 := by
  unfold RawQ.le RawQ.equiv at *
  have hpos1 : 0 < a1.den * b1.den := Nat.mul_pos a1.den_pos b1.den_pos
  have hpos2 : 0 < a2.den * b2.den := Nat.mul_pos a2.den_pos b2.den_pos
  have hl : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by ac_rfl
  have hr : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by ac_rfl
  constructor
  · intro h
    have hmul := Nat.mul_le_mul_right (a2.den * b2.den) h
    rw [hl, hr] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hpos1
  · intro h
    have hmul := Nat.mul_le_mul_right (a1.den * b1.den) h
    rw [← hl, ← hr] at hmul
    exact Nat.le_of_mul_le_mul_right hmul hpos2

def NNRat.le : NNRat → NNRat → Prop :=
  Quotient.lift₂ RawQ.le
    (fun _ _ _ _ ha hb => propext (RawQ.le_iff_of_equiv ha hb))

def NNRat.lt (x y : NNRat) : Prop := NNRat.le x y ∧ x ≠ y

instance : LE NNRat := ⟨NNRat.le⟩
instance : LT NNRat := ⟨NNRat.lt⟩

theorem NNRat.mk_add (a b : RawQ) : NNRat.mk a + NNRat.mk b = NNRat.mk (RawQ.add a b) := rfl
theorem NNRat.mk_mul (a b : RawQ) : NNRat.mk a * NNRat.mk b = NNRat.mk (RawQ.mul a b) := rfl
theorem NNRat.mk_le (a b : RawQ) : (NNRat.mk a ≤ NNRat.mk b) = (a.num * b.den ≤ b.num * a.den) := rfl

theorem NNRat.mk_lt_iff (a b : RawQ) :
    NNRat.mk a < NNRat.mk b ↔ a.num * b.den < b.num * a.den := by
  constructor
  · rintro ⟨hle, hne⟩
    change a.num * b.den ≤ b.num * a.den at hle
    have hneq : a.num * b.den ≠ b.num * a.den := fun heq => hne (NNRat.sound heq)
    omega
  · intro hlt
    refine ⟨Nat.le_of_lt hlt, fun heq => ?_⟩
    have := NNRat.exact heq
    unfold RawQ.equiv at this
    omega

theorem NNRat.add_comm (x y : NNRat) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.add
  dsimp only
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm a.den b.den]

theorem NNRat.add_assoc (x y z : NNRat) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.add
  dsimp only
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
            a.num * (b.den * c.den) * (a.den * b.den * c.den) := by ac_rfl
  have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
            b.num * c.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
            c.num * b.den * a.den * (a.den * b.den * c.den) := by ac_rfl
  rw [e1, e2, e3, Nat.add_assoc]

theorem NNRat.zero_add (x : NNRat) : (0 : NNRat) + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.add
  dsimp only
  simp

theorem NNRat.add_zero (x : NNRat) : x + (0 : NNRat) = x := by
  rw [NNRat.add_comm, NNRat.zero_add]

theorem NNRat.mul_comm (x y : NNRat) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul
  dsimp only
  ac_rfl

theorem NNRat.mul_assoc (x y z : NNRat) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul
  dsimp only
  ac_rfl

instance : Std.Associative (α := NNRat) (· + ·) := ⟨NNRat.add_assoc⟩
instance : Std.Commutative (α := NNRat) (· + ·) := ⟨NNRat.add_comm⟩
instance : Std.Associative (α := NNRat) (· * ·) := ⟨NNRat.mul_assoc⟩
instance : Std.Commutative (α := NNRat) (· * ·) := ⟨NNRat.mul_comm⟩

theorem NNRat.one_mul (x : NNRat) : (1 : NNRat) * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul
  dsimp only
  simp

theorem NNRat.mul_one (x : NNRat) : x * (1 : NNRat) = x := by
  rw [NNRat.mul_comm, NNRat.one_mul]

theorem NNRat.zero_mul (x : NNRat) : (0 : NNRat) * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul
  dsimp only
  simp

theorem NNRat.mul_zero (x : NNRat) : x * (0 : NNRat) = 0 := by
  rw [NNRat.mul_comm, NNRat.zero_mul]

theorem NNRat.mul_add (x y z : NNRat) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul RawQ.add
  dsimp only
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have e1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by ac_rfl
  have e2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by ac_rfl
  rw [e1, e2]

theorem NNRat.add_mul (x y z : NNRat) : (x + y) * z = x * z + y * z := by
  rw [NNRat.mul_comm, NNRat.mul_add, NNRat.mul_comm z x, NNRat.mul_comm z y]

theorem NNRat.le_refl (x : NNRat) : x ≤ x := by
  induction x using Quotient.ind with | _ a =>
  exact Nat.le_refl _

theorem NNRat.le_trans {x y z : NNRat} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change a.num * b.den ≤ b.num * a.den at hxy
  change b.num * c.den ≤ c.num * b.den at hyz
  change a.num * c.den ≤ c.num * a.den
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ hxy
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right _ hyz
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h1 b.den_pos

theorem NNRat.le_antisymm {x y : NNRat} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change a.num * b.den ≤ b.num * a.den at hxy
  change b.num * a.den ≤ a.num * b.den at hyx
  exact NNRat.sound (Nat.le_antisymm hxy hyx)

theorem NNRat.le_total (x y : NNRat) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Nat.le_total (a.num * b.den) (b.num * a.den)

theorem NNRat.zero_le (x : NNRat) : (0 : NNRat) ≤ x := by
  induction x using Quotient.ind with | _ a =>
  change 0 * a.den ≤ a.num * 1
  simp

theorem NNRat.lt_irrefl (x : NNRat) : ¬ (x < x) := fun ⟨_, h⟩ => h rfl

theorem NNRat.le_of_lt {x y : NNRat} (h : x < y) : x ≤ y := h.1

theorem NNRat.ne_of_lt {x y : NNRat} (h : x < y) : x ≠ y := h.2

theorem NNRat.lt_of_lt_of_le {x y z : NNRat} (hxy : x < y) (hyz : y ≤ z) : x < z :=
  ⟨NNRat.le_trans hxy.1 hyz, fun heq => hxy.2 (NNRat.le_antisymm hxy.1 (heq ▸ hyz))⟩

theorem NNRat.lt_of_le_of_lt {x y z : NNRat} (hxy : x ≤ y) (hyz : y < z) : x < z :=
  ⟨NNRat.le_trans hxy hyz.1, fun heq => hyz.2 (NNRat.le_antisymm hyz.1 (heq ▸ hxy))⟩

theorem NNRat.lt_trans {x y z : NNRat} (hxy : x < y) (hyz : y < z) : x < z :=
  NNRat.lt_of_lt_of_le hxy hyz.1

instance : Trans (· ≤ · : NNRat → NNRat → Prop) (· ≤ ·) (· ≤ ·) := ⟨NNRat.le_trans⟩
instance : Trans (· ≤ · : NNRat → NNRat → Prop) (· < ·) (· < ·) := ⟨NNRat.lt_of_le_of_lt⟩
instance : Trans (· < · : NNRat → NNRat → Prop) (· ≤ ·) (· < ·) := ⟨NNRat.lt_of_lt_of_le⟩
instance : Trans (· < · : NNRat → NNRat → Prop) (· < ·) (· < ·) := ⟨NNRat.lt_trans⟩

theorem NNRat.not_le_of_lt {x y : NNRat} (h : x < y) : ¬ (y ≤ x) :=
  fun hyx => h.2 (NNRat.le_antisymm h.1 hyx)

theorem NNRat.lt_of_not_le {x y : NNRat} (h : ¬ (y ≤ x)) : x < y := by
  rcases NNRat.le_total x y with hxy | hyx
  · exact ⟨hxy, fun heq => h (heq ▸ NNRat.le_refl x)⟩
  · exact absurd hyx h

theorem NNRat.add_le_add {x1 x2 y1 y2 : NNRat} (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    x1 + y1 ≤ x2 + y2 := by
  induction x1 using Quotient.ind with | _ a1 =>
  induction x2 using Quotient.ind with | _ a2 =>
  induction y1 using Quotient.ind with | _ b1 =>
  induction y2 using Quotient.ind with | _ b2 =>
  change a1.num * a2.den ≤ a2.num * a1.den at hx
  change b1.num * b2.den ≤ b2.num * b1.den at hy
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) ≤
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
      _ ≤ (a2.num * a1.den) * (b1.den * b2.den) := Nat.mul_le_mul_right _ hx
      _ = a2.num * b2.den * (a1.den * b1.den) := by ac_rfl
  · calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
      _ ≤ (b2.num * b1.den) * (a1.den * a2.den) := Nat.mul_le_mul_right _ hy
      _ = b2.num * a2.den * (a1.den * b1.den) := by ac_rfl

theorem NNRat.add_lt_add_left {x y : NNRat} (h : x < y) (z : NNRat) : z + x < z + y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change NNRat.mk a < NNRat.mk b at h
  rw [NNRat.mk_lt_iff] at h
  change NNRat.mk (RawQ.add c a) < NNRat.mk (RawQ.add c b)
  rw [NNRat.mk_lt_iff]
  unfold RawQ.add
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  have heq : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by ac_rfl
  rw [heq]
  apply Nat.add_lt_add_left
  have hlt := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.den_pos c.den_pos)
  have hl : a.num * c.den * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by ac_rfl
  have hr : b.num * c.den * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by ac_rfl
  rw [hl, hr]
  exact hlt

theorem NNRat.mul_le_mul {x1 x2 y1 y2 : NNRat} (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    x1 * y1 ≤ x2 * y2 := by
  induction x1 using Quotient.ind with | _ a1 =>
  induction x2 using Quotient.ind with | _ a2 =>
  induction y1 using Quotient.ind with | _ b1 =>
  induction y2 using Quotient.ind with | _ b2 =>
  change a1.num * a2.den ≤ a2.num * a1.den at hx
  change b1.num * b2.den ≤ b2.num * b1.den at hy
  change a1.num * b1.num * (a2.den * b2.den) ≤ a2.num * b2.num * (a1.den * b1.den)
  calc a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ ≤ (a2.num * a1.den) * (b2.num * b1.den) := Nat.mul_le_mul hx hy
    _ = a2.num * b2.num * (a1.den * b1.den) := by ac_rfl

theorem NNRat.mul_pos {x y : NNRat} (hx : (0 : NNRat) < x) (hy : (0 : NNRat) < y) :
    (0 : NNRat) < x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk a at hx
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk b at hy
  rw [NNRat.mk_lt_iff] at hx hy
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk (RawQ.mul a b)
  rw [NNRat.mk_lt_iff]
  unfold RawQ.mul
  dsimp only at *
  have ha : 0 < a.num := by omega
  have hb : 0 < b.num := by omega
  have hab : 0 < a.num * b.num := Nat.mul_pos ha hb
  omega

theorem NNRat.mul_lt_mul_of_pos_right {x y z : NNRat} (h : x < y) (hz : (0 : NNRat) < z) :
    x * z < y * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  change NNRat.mk a < NNRat.mk b at h
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk c at hz
  rw [NNRat.mk_lt_iff] at h hz
  change NNRat.mk (RawQ.mul a c) < NNRat.mk (RawQ.mul b c)
  rw [NNRat.mk_lt_iff]
  unfold RawQ.mul
  dsimp only at *
  have hc : 0 < c.num := by omega
  have hpos : 0 < c.num * c.den := Nat.mul_pos hc c.den_pos
  have hlt := Nat.mul_lt_mul_of_pos_right h hpos
  have hl : a.num * c.num * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by ac_rfl
  have hr : b.num * c.num * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by ac_rfl
  rw [hl, hr]
  exact hlt

theorem NNRat.mul_lt_mul_of_pos_left {x y z : NNRat} (h : x < y) (hz : (0 : NNRat) < z) :
    z * x < z * y := by
  rw [NNRat.mul_comm z x, NNRat.mul_comm z y]
  exact NNRat.mul_lt_mul_of_pos_right h hz

theorem NNRat.pow_pos {x : NNRat} (hx : (0 : NNRat) < x) : ∀ n : Nat, (0 : NNRat) < x ^ n
  | 0 => by
    change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk ⟨1, 1, Nat.zero_lt_one⟩
    rw [NNRat.mk_lt_iff]; decide
  | n + 1 => NNRat.mul_pos hx (NNRat.pow_pos hx n)

theorem NNRat.pow_le_pow {x y : NNRat} (h : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => NNRat.le_refl 1
  | n + 1 => NNRat.mul_le_mul h (NNRat.pow_le_pow h n)

theorem NNRat.mul_pow (x y : NNRat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by change (1 : NNRat) = 1 * 1; rw [NNRat.one_mul]
  | n + 1 => by
    change (x * y) * (x * y) ^ n = (x * x ^ n) * (y * y ^ n)
    rw [NNRat.mul_pow x y n]
    calc (x * y) * (x ^ n * y ^ n)
        = x * (y * (x ^ n * y ^ n)) := NNRat.mul_assoc _ _ _
      _ = x * ((y * x ^ n) * y ^ n) := by rw [← NNRat.mul_assoc y]
      _ = x * ((x ^ n * y) * y ^ n) := by rw [NNRat.mul_comm y (x ^ n)]
      _ = x * (x ^ n * (y * y ^ n)) := by rw [NNRat.mul_assoc (x ^ n)]
      _ = (x * x ^ n) * (y * y ^ n) := (NNRat.mul_assoc _ _ _).symm

theorem NNRat.pow_add (x : NNRat) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by
    change x ^ m = x ^ m * 1
    rw [NNRat.mul_one]
  | n + 1 => by
    change x * x ^ (m + n) = x ^ m * (x * x ^ n)
    rw [NNRat.pow_add x m n, ← NNRat.mul_assoc, NNRat.mul_comm x (x ^ m), NNRat.mul_assoc]

theorem NNRat.one_pow : ∀ n : Nat, (1 : NNRat) ^ n = 1
  | 0 => rfl
  | n + 1 => by change 1 * (1 : NNRat) ^ n = 1; rw [NNRat.one_pow n, NNRat.one_mul]

/-- Multiplicative inverse for positive `NNRat`. -/
def NNRat.inv (x : NNRat) (_hx : (0 : NNRat) < x) : NNRat :=
  Quotient.liftOn x
    (fun a => if h : 0 < a.num then NNRat.mk ⟨a.den, a.num, h⟩ else 0)
    (fun a b hab => by
      change a.num * b.den = b.num * a.den at hab
      by_cases ha : 0 < a.num <;> by_cases hb : 0 < b.num
      · simp only [ha, hb, ↓reduceDIte]
        apply NNRat.sound
        unfold RawQ.equiv
        dsimp only
        rw [Nat.mul_comm a.den b.num, Nat.mul_comm b.den a.num]
        exact hab.symm
      · exfalso
        have h0 : b.num = 0 := by omega
        rw [h0, Nat.zero_mul] at hab
        have := Nat.mul_pos ha b.den_pos
        omega
      · exfalso
        have h0 : a.num = 0 := by omega
        rw [h0, Nat.zero_mul] at hab
        have := Nat.mul_pos hb a.den_pos
        omega
      · simp only [ha, hb, ↓reduceDIte])

theorem NNRat.mul_inv (x : NNRat) (hx : (0 : NNRat) < x) : x * NNRat.inv x hx = 1 := by
  induction x using Quotient.ind with | _ a =>
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk a at hx
  rw [NNRat.mk_lt_iff] at hx
  dsimp only at hx
  have ha : 0 < a.num := by omega
  change NNRat.mk a * (if h : 0 < a.num then NNRat.mk ⟨a.den, a.num, h⟩ else 0) = 1
  simp only [ha, ↓reduceDIte]
  rw [NNRat.mk_mul]
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul
  dsimp only
  simp [Nat.mul_comm]

theorem NNRat.inv_mul (x : NNRat) (hx : (0 : NNRat) < x) : NNRat.inv x hx * x = 1 := by
  rw [NNRat.mul_comm, NNRat.mul_inv]

theorem NNRat.inv_pos (x : NNRat) (hx : (0 : NNRat) < x) : (0 : NNRat) < NNRat.inv x hx := by
  induction x using Quotient.ind with | _ a =>
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ < NNRat.mk a at hx
  rw [NNRat.mk_lt_iff] at hx
  dsimp only at hx
  have ha : 0 < a.num := by omega
  change NNRat.mk ⟨0, 1, Nat.zero_lt_one⟩ <
         (if h : 0 < a.num then NNRat.mk ⟨a.den, a.num, h⟩ else 0)
  simp only [ha, ↓reduceDIte]
  rw [NNRat.mk_lt_iff]
  dsimp only
  have := a.den_pos
  omega

/-- Midpoint of two rationals with strict inequalities. -/
theorem NNRat.exists_between {x y : NNRat} (h : x < y) : ∃ z : NNRat, x < z ∧ z < y := by
  let half : NNRat := NNRat.frac 1 2 (by decide)
  have hhalf_pos : (0 : NNRat) < half := by
    change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, 2, _⟩
    rw [NNRat.mk_lt_iff]; decide
  have h2half : half + half = 1 := by
    change NNRat.mk (RawQ.add ⟨1, 2, _⟩ ⟨1, 2, _⟩) = NNRat.mk ⟨1, 1, _⟩
    apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
  refine ⟨half * (x + y), ?_, ?_⟩
  · calc x = (half + half) * x := by rw [h2half, NNRat.one_mul]
      _ = half * x + half * x := NNRat.add_mul _ _ _
      _ < half * x + half * y := NNRat.add_lt_add_left (NNRat.mul_lt_mul_of_pos_left h hhalf_pos) _
      _ = half * (x + y) := (NNRat.mul_add _ _ _).symm
  · calc half * (x + y) = half * x + half * y := NNRat.mul_add _ _ _
      _ = half * y + half * x := NNRat.add_comm _ _
      _ < half * y + half * y := NNRat.add_lt_add_left (NNRat.mul_lt_mul_of_pos_left h hhalf_pos) _
      _ = (half + half) * y := (NNRat.add_mul _ _ _).symm
      _ = y := by rw [h2half, NNRat.one_mul]

/-- AM-GM in squared form: `4 * x * y ≤ (x + y)^2`. -/
theorem NNRat.four_mul_le_sq_add (x y : NNRat) :
    (4 : NNRat) * x * y ≤ (x + y) ^ 2 := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  have h_nat : ∀ u v : Nat, 4 * u * v ≤ (u + v) * (u + v) := by
    have h_le : ∀ u d : Nat, 4 * u * (u + d) ≤ (u + (u + d)) * (u + (u + d)) := by
      intro u d
      have h1 : (u + (u + d)) * (u + (u + d)) = 4 * u * (u + d) + d * d := by
        have e0 : u + (u + d) = 2 * u + d := by omega
        rw [e0, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have e1 : 2 * u * (2 * u) = 4 * (u * u) := by
          calc 2 * u * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
            _ = 4 * (u * u) := rfl
        have e2 : 2 * u * d = 2 * (u * d) := by ac_rfl
        have e3 : d * (2 * u) = 2 * (u * d) := by ac_rfl
        have e4 : 4 * u * u = 4 * (u * u) := by ac_rfl
        have e5 : 4 * u * d = 4 * (u * d) := by ac_rfl
        omega
      omega
    intro u v
    by_cases h : u ≤ v
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact h_le u d
    · have h2 : v ≤ u := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
      have h3 := h_le v d
      rw [Nat.add_comm (v + d) v]
      calc 4 * (v + d) * v = 4 * v * (v + d) := by ac_rfl
        _ ≤ (v + (v + d)) * (v + (v + d)) := h3
  have h := h_nat (a.num * b.den) (b.num * a.den)
  change NNRat.mk ⟨4, 1, _⟩ * NNRat.mk a * NNRat.mk b ≤
         (NNRat.mk a + NNRat.mk b) * ((NNRat.mk a + NNRat.mk b) * 1)
  rw [NNRat.mul_one, NNRat.mk_mul, NNRat.mk_mul, NNRat.mk_add, NNRat.mk_mul, NNRat.mk_le]
  unfold RawQ.mul RawQ.add
  dsimp only
  have hl : 4 * a.num * b.num * (a.den * b.den * (a.den * b.den)) =
            (4 * (a.num * b.den) * (b.num * a.den)) * (a.den * b.den) := by ac_rfl
  have hr : (a.num * b.den + b.num * a.den) * (a.num * b.den + b.num * a.den) *
            (1 * a.den * b.den) =
            ((a.num * b.den + b.num * a.den) * (a.num * b.den + b.num * a.den)) * (a.den * b.den) := by
    simp [Nat.mul_assoc]
  rw [hl, hr]
  exact Nat.mul_le_mul_right _ h

theorem NNRat.sq_le_sq_iff {x y : NNRat} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y := by
  constructor
  · intro h
    rcases NNRat.le_total x y with hxy | hyx
    · exact hxy
    · by_cases heq : x = y
      · rw [heq]; exact NNRat.le_refl y
      · exfalso
        have hlt : y < x := ⟨hyx, fun h1 => heq h1.symm⟩
        have hxpos : (0 : NNRat) < x := NNRat.lt_of_le_of_lt (NNRat.zero_le y) hlt
        have hsq : y ^ 2 < x ^ 2 := by
          change y * (y * 1) < x * (x * 1)
          rw [NNRat.mul_one, NNRat.mul_one]
          calc y * y ≤ y * x := NNRat.mul_le_mul (NNRat.le_refl y) hyx
            _ < x * x := NNRat.mul_lt_mul_of_pos_right hlt hxpos
        exact NNRat.not_le_of_lt hsq h
  · intro h
    exact NNRat.pow_le_pow h 2

theorem NNRat.ofNat_add (m n : Nat) : NNRat.ofNat (m + n) = NNRat.ofNat m + NNRat.ofNat n := by
  apply NNRat.sound
  unfold RawQ.equiv RawQ.add
  dsimp only
  simp

theorem NNRat.ofNat_mul (m n : Nat) : NNRat.ofNat (m * n) = NNRat.ofNat m * NNRat.ofNat n := by
  apply NNRat.sound
  unfold RawQ.equiv RawQ.mul
  simp

theorem NNRat.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : NNRat) < NNRat.ofNat n := by
  change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨n, 1, _⟩
  rw [NNRat.mk_lt_iff]
  dsimp only
  omega

/-- Bernoulli-type inequality in `NNRat`: if `a + b = 1`, then `1 ≤ a ^ m + NNRat.ofNat m * b`. -/
theorem NNRat.bernoulli_sum {a b : NNRat} (hab : a + b = 1) :
    ∀ m : Nat, (1 : NNRat) ≤ a ^ m + NNRat.ofNat m * b
  | 0 => by
    change (1 : NNRat) ≤ 1 + (0 : NNRat) * b
    rw [NNRat.zero_mul, NNRat.add_zero]
    exact NNRat.le_refl 1
  | m + 1 => by
    have ih := NNRat.bernoulli_sum hab m
    have ha_le : a ≤ 1 := by
      calc a = a + 0 := (NNRat.add_zero a).symm
        _ ≤ a + b := NNRat.add_le_add (NNRat.le_refl a) (NNRat.zero_le b)
        _ = 1 := hab
    have hmul : a ≤ a * a ^ m + a * (NNRat.ofNat m * b) := by
      calc a = a * 1 := (NNRat.mul_one a).symm
        _ ≤ a * (a ^ m + NNRat.ofNat m * b) := NNRat.mul_le_mul (NNRat.le_refl a) ih
        _ = a * a ^ m + a * (NNRat.ofNat m * b) := NNRat.mul_add _ _ _
    have hstep : a * (NNRat.ofNat m * b) ≤ NNRat.ofNat m * b := by
      calc a * (NNRat.ofNat m * b) ≤ 1 * (NNRat.ofNat m * b) :=
            NNRat.mul_le_mul ha_le (NNRat.le_refl _)
        _ = NNRat.ofNat m * b := NNRat.one_mul _
    calc (1 : NNRat) = a + b := hab.symm
      _ ≤ (a * a ^ m + a * (NNRat.ofNat m * b)) + b :=
          NNRat.add_le_add hmul (NNRat.le_refl b)
      _ ≤ (a * a ^ m + NNRat.ofNat m * b) + b :=
          NNRat.add_le_add (NNRat.add_le_add (NNRat.le_refl _) hstep) (NNRat.le_refl b)
      _ = a ^ (m + 1) + (NNRat.ofNat m * b + 1 * b) := by
          rw [NNRat.one_mul, NNRat.add_assoc]; rfl
      _ = a ^ (m + 1) + (NNRat.ofNat m + NNRat.ofNat 1) * b := by
          rw [← NNRat.add_mul]; rfl
      _ = a ^ (m + 1) + NNRat.ofNat (m + 1) * b := by
          rw [← NNRat.ofNat_add]

/-! ## Section 2: Finite Sums, Products, Cauchy-Schwarz, and Multinomial Distribution -/

def sumFin : (N : Nat) → (Fin N → NNRat) → NNRat
  | 0, _ => 0
  | N + 1, f => f ⟨0, Nat.zero_lt_succ N⟩ + sumFin N (fun i => f i.succ)

def prodFin : (N : Nat) → (Fin N → NNRat) → NNRat
  | 0, _ => 1
  | N + 1, f => f ⟨0, Nat.zero_lt_succ N⟩ * prodFin N (fun i => f i.succ)

def sumNatFin : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | N + 1, f => f ⟨0, Nat.zero_lt_succ N⟩ + sumNatFin N (fun i => f i.succ)

def sumTable (N : Nat) (f : Fin N → Fin N → NNRat) : NNRat :=
  sumFin N (fun i => sumFin N (fun j => f i j))

def prodTable (N : Nat) (f : Fin N → Fin N → NNRat) : NNRat :=
  prodFin N (fun i => prodFin N (fun j => f i j))

def sumNatTable (N : Nat) (f : Fin N → Fin N → Nat) : Nat :=
  sumNatFin N (fun i => sumNatFin N (fun j => f i j))

theorem sumFin_congr : ∀ {N : Nat} {f g : Fin N → NNRat},
    (∀ i, f i = g i) → sumFin N f = sumFin N g
  | 0, _, _, _ => rfl
  | N + 1, f, g, h => by
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ N⟩, sumFin_congr (fun i => h i.succ)]

theorem prodFin_congr : ∀ {N : Nat} {f g : Fin N → NNRat},
    (∀ i, f i = g i) → prodFin N f = prodFin N g
  | 0, _, _, _ => rfl
  | N + 1, f, g, h => by
    simp only [prodFin]
    rw [h ⟨0, Nat.zero_lt_succ N⟩, prodFin_congr (fun i => h i.succ)]

theorem sumFin_add : ∀ {N : Nat} (f g : Fin N → NNRat),
    sumFin N (fun i => f i + g i) = sumFin N f + sumFin N g
  | 0, _, _ => by simp [sumFin, NNRat.zero_add]
  | N + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (fun i => f i.succ) (fun i => g i.succ)]
    calc (f ⟨0, _⟩ + g ⟨0, _⟩) + (sumFin N (fun i => f i.succ) + sumFin N (fun i => g i.succ))
        = f ⟨0, _⟩ + (g ⟨0, _⟩ + (sumFin N (fun i => f i.succ) + sumFin N (fun i => g i.succ))) :=
            NNRat.add_assoc _ _ _
      _ = f ⟨0, _⟩ + ((g ⟨0, _⟩ + sumFin N (fun i => f i.succ)) + sumFin N (fun i => g i.succ)) := by
            rw [← NNRat.add_assoc (g ⟨0, _⟩)]
      _ = f ⟨0, _⟩ + ((sumFin N (fun i => f i.succ) + g ⟨0, _⟩) + sumFin N (fun i => g i.succ)) := by
            rw [NNRat.add_comm (g ⟨0, _⟩)]
      _ = f ⟨0, _⟩ + (sumFin N (fun i => f i.succ) + (g ⟨0, _⟩ + sumFin N (fun i => g i.succ))) := by
            rw [NNRat.add_assoc]
      _ = (f ⟨0, _⟩ + sumFin N (fun i => f i.succ)) + (g ⟨0, _⟩ + sumFin N (fun i => g i.succ)) :=
            (NNRat.add_assoc _ _ _).symm

theorem sumFin_mul_left : ∀ {N : Nat} (c : NNRat) (f : Fin N → NNRat),
    sumFin N (fun i => c * f i) = c * sumFin N f
  | 0, c, _ => by simp [sumFin, NNRat.mul_zero]
  | N + 1, c, f => by
    simp only [sumFin]
    rw [sumFin_mul_left c (fun i => f i.succ), NNRat.mul_add]

theorem sumFin_mul_right : ∀ {N : Nat} (f : Fin N → NNRat) (c : NNRat),
    sumFin N (fun i => f i * c) = sumFin N f * c
  | 0, _, c => by simp [sumFin, NNRat.zero_mul]
  | N + 1, f, c => by
    simp only [sumFin]
    rw [sumFin_mul_right (fun i => f i.succ) c, NNRat.add_mul]

theorem sumFin_const : ∀ (N : Nat) (c : NNRat),
    sumFin N (fun _ => c) = NNRat.ofNat N * c
  | 0, c => by
    change (0 : NNRat) = (0 : NNRat) * c
    rw [NNRat.zero_mul]
  | N + 1, c => by
    simp only [sumFin]
    rw [sumFin_const N c]
    calc c + NNRat.ofNat N * c
        = (1 : NNRat) * c + NNRat.ofNat N * c := by rw [NNRat.one_mul]
      _ = (NNRat.ofNat 1 + NNRat.ofNat N) * c := by rw [← NNRat.add_mul]; rfl
      _ = NNRat.ofNat (1 + N) * c := by rw [← NNRat.ofNat_add]
      _ = NNRat.ofNat (N + 1) * c := by rw [Nat.add_comm]

theorem sumFin_le_sumFin : ∀ {N : Nat} {f g : Fin N → NNRat},
    (∀ i, f i ≤ g i) → sumFin N f ≤ sumFin N g
  | 0, _, _, _ => NNRat.le_refl 0
  | N + 1, _, _, h => NNRat.add_le_add (h ⟨0, Nat.zero_lt_succ N⟩) (sumFin_le_sumFin (fun i => h i.succ))

theorem sumFin_swap : ∀ {M N : Nat} (f : Fin M → Fin N → NNRat),
    sumFin M (fun i => sumFin N (fun j => f i j)) =
    sumFin N (fun j => sumFin M (fun i => f i j))
  | 0, N, _ => by
    simp only [sumFin]
    symm
    have : sumFin N (fun _ => (0 : NNRat)) = NNRat.ofNat N * 0 := sumFin_const N 0
    rw [this, NNRat.mul_zero]
  | M + 1, N, f => by
    simp only [sumFin]
    rw [sumFin_swap (fun i j => f i.succ j), ← sumFin_add]

theorem sumFin_single : ∀ {N : Nat} (k : Fin N) (c : NNRat),
    sumFin N (fun i => if i = k then c else 0) = c
  | 0, k, _ => Fin.elim0 k
  | N + 1, ⟨0, _⟩, c => by
    simp only [sumFin, ↓reduceIte]
    have hrest : sumFin N (fun i : Fin N => if i.succ = ⟨0, Nat.zero_lt_succ N⟩ then c else 0) = 0 := by
      have h0 : sumFin N (fun i : Fin N => if i.succ = ⟨0, Nat.zero_lt_succ N⟩ then c else 0) =
                sumFin N (fun _ => (0 : NNRat)) := by
        apply sumFin_congr; intro i
        have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ N⟩ := by
          intro heq; have := congrArg Fin.val heq; simp [Fin.succ] at this
        rw [ite_eq_right (fun h => absurd h hne)]
      rw [h0, sumFin_const, NNRat.mul_zero]
    rw [hrest, NNRat.add_zero]
  | N + 1, ⟨k + 1, hk⟩, c => by
    simp only [sumFin]
    have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    simp only [h0, ↓reduceIte, NNRat.zero_add]
    have hk' : k < N := Nat.lt_of_succ_lt_succ hk
    have hcongr : sumFin N (fun i : Fin N => if i.succ = ⟨k + 1, hk⟩ then c else 0) =
                  sumFin N (fun i : Fin N => if i = ⟨k, hk'⟩ then c else 0) := by
      apply sumFin_congr; intro i
      have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, hk'⟩ := by
        constructor
        · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this
        · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ, this]
      by_cases hi : i = ⟨k, hk'⟩
      · subst hi; simp [Fin.succ]
      · have hs : i.succ ≠ ⟨k + 1, hk⟩ := fun h => hi (hiff.mp h)
        simp only [hs, hi, ↓reduceIte]
    rw [hcongr]
    exact sumFin_single ⟨k, hk'⟩ c

theorem sumFin_ge_elem : ∀ {N : Nat} (f : Fin N → NNRat) (k : Fin N),
    f k ≤ sumFin N f
  | 0, _, k => Fin.elim0 k
  | N + 1, f, ⟨0, _⟩ => by
    simp only [sumFin]
    calc f ⟨0, Nat.zero_lt_succ N⟩
        = f ⟨0, Nat.zero_lt_succ N⟩ + 0 := (NNRat.add_zero _).symm
      _ ≤ f ⟨0, Nat.zero_lt_succ N⟩ + sumFin N (fun i => f i.succ) :=
          NNRat.add_le_add (NNRat.le_refl _) (NNRat.zero_le _)
  | N + 1, f, ⟨k + 1, hk⟩ => by
    simp only [sumFin]
    have hk' : k < N := Nat.lt_of_succ_lt_succ hk
    have ih := sumFin_ge_elem (fun i : Fin N => f i.succ) ⟨k, hk'⟩
    calc f ⟨k + 1, hk⟩ = (0 : NNRat) + f ⟨k + 1, hk⟩ := (NNRat.zero_add _).symm
      _ ≤ f ⟨0, Nat.zero_lt_succ N⟩ + sumFin N (fun i => f i.succ) :=
          NNRat.add_le_add (NNRat.zero_le _) ih

theorem prodFin_mul : ∀ {N : Nat} (f g : Fin N → NNRat),
    prodFin N (fun i => f i * g i) = prodFin N f * prodFin N g
  | 0, _, _ => by simp [prodFin, NNRat.one_mul]
  | N + 1, f, g => by
    simp only [prodFin]
    rw [prodFin_mul (fun i => f i.succ) (fun i => g i.succ)]
    calc (f ⟨0, _⟩ * g ⟨0, _⟩) * (prodFin N (fun i => f i.succ) * prodFin N (fun i => g i.succ))
        = f ⟨0, _⟩ * (g ⟨0, _⟩ * (prodFin N (fun i => f i.succ) * prodFin N (fun i => g i.succ))) :=
            NNRat.mul_assoc _ _ _
      _ = f ⟨0, _⟩ * ((g ⟨0, _⟩ * prodFin N (fun i => f i.succ)) * prodFin N (fun i => g i.succ)) := by
            rw [← NNRat.mul_assoc (g ⟨0, _⟩)]
      _ = f ⟨0, _⟩ * ((prodFin N (fun i => f i.succ) * g ⟨0, _⟩) * prodFin N (fun i => g i.succ)) := by
            rw [NNRat.mul_comm (g ⟨0, _⟩)]
      _ = f ⟨0, _⟩ * (prodFin N (fun i => f i.succ) * (g ⟨0, _⟩ * prodFin N (fun i => g i.succ))) := by
            rw [NNRat.mul_assoc]
      _ = (f ⟨0, _⟩ * prodFin N (fun i => f i.succ)) * (g ⟨0, _⟩ * prodFin N (fun i => g i.succ)) :=
            (NNRat.mul_assoc _ _ _).symm

theorem prodFin_le_prodFin : ∀ {N : Nat} {f g : Fin N → NNRat},
    (∀ i, f i ≤ g i) → prodFin N f ≤ prodFin N g
  | 0, _, _, _ => NNRat.le_refl 1
  | N + 1, _, _, h => NNRat.mul_le_mul (h ⟨0, Nat.zero_lt_succ N⟩) (prodFin_le_prodFin (fun i => h i.succ))

theorem prodFin_pos : ∀ {N : Nat} {f : Fin N → NNRat},
    (∀ i, (0 : NNRat) < f i) → (0 : NNRat) < prodFin N f
  | 0, _, _ => by
    change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, 1, _⟩
    rw [NNRat.mk_lt_iff]; decide
  | N + 1, _, h => NNRat.mul_pos (h ⟨0, Nat.zero_lt_succ N⟩) (prodFin_pos (fun i => h i.succ))

theorem prodFin_pow_const : ∀ {N : Nat} (c : NNRat) (k : Fin N → Nat),
    prodFin N (fun i => c ^ (k i)) = c ^ (sumNatFin N k)
  | 0, _, _ => rfl
  | N + 1, c, k => by
    simp only [prodFin, sumNatFin]
    rw [prodFin_pow_const c (fun i => k i.succ), NNRat.pow_add]

theorem prodFin_single : ∀ {N : Nat} (k : Fin N) (c : NNRat),
    prodFin N (fun i => if i = k then c else 1) = c
  | 0, k, _ => Fin.elim0 k
  | N + 1, ⟨0, _⟩, c => by
    simp only [prodFin, ↓reduceIte]
    have hrest : prodFin N (fun i : Fin N => if i.succ = ⟨0, Nat.zero_lt_succ N⟩ then c else 1) = 1 := by
      have h1 : prodFin N (fun i : Fin N => if i.succ = ⟨0, Nat.zero_lt_succ N⟩ then c else 1) =
                prodFin N (fun _ => (1 : NNRat) ^ 0) := by
        apply prodFin_congr; intro i
        have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ N⟩ := by
          intro heq; have := congrArg Fin.val heq; simp [Fin.succ] at this
        rw [ite_eq_right (fun h => absurd h hne)]; rfl
      rw [h1, prodFin_pow_const, NNRat.one_pow]
    rw [hrest, NNRat.mul_one]
  | N + 1, ⟨k + 1, hk⟩, c => by
    simp only [prodFin]
    have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) ≠ ⟨k + 1, hk⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    simp only [h0, ↓reduceIte, NNRat.one_mul]
    have hk' : k < N := Nat.lt_of_succ_lt_succ hk
    have hcongr : prodFin N (fun i : Fin N => if i.succ = ⟨k + 1, hk⟩ then c else 1) =
                  prodFin N (fun i : Fin N => if i = ⟨k, hk'⟩ then c else 1) := by
      apply prodFin_congr; intro i
      have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, hk'⟩ := by
        constructor
        · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this
        · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ, this]
      by_cases hi : i = ⟨k, hk'⟩
      · subst hi; simp [Fin.succ]
      · have hs : i.succ ≠ ⟨k + 1, hk⟩ := fun h => hi (hiff.mp h)
        simp only [hs, hi, ↓reduceIte]
    rw [hcongr]
    exact prodFin_single ⟨k, hk'⟩ c

/-- Cauchy-Schwarz for `Fin N`: `(∑ i, f i)^2 ≤ N * ∑ i, (f i)^2`. -/
theorem cauchy_schwarz_fin : ∀ {N : Nat} (f : Fin N → NNRat),
    (sumFin N f) ^ 2 ≤ NNRat.ofNat N * sumFin N (fun i => (f i) ^ 2)
  | 0, _ => by
    change (0 : NNRat) * ((0 : NNRat) * 1) ≤ (0 : NNRat) * 0
    rw [NNRat.zero_mul, NNRat.zero_mul]; exact NNRat.le_refl 0
  | N + 1, f => by
    -- Proof: 2 * a * b ≤ a^2 + b^2 for all pairs, summed over all (i, j) ∈ Fin(N+1)^2.
    have hpair : ∀ a b : NNRat, (2 : NNRat) * a * b ≤ a ^ 2 + b ^ 2 := by
      intro a b
      have h4 := NNRat.four_mul_le_sq_add a b
      -- (a+b)^2 = a^2 + 2ab + b^2, wait: prove directly in Nat!
      induction a using Quotient.ind with | _ u =>
      induction b using Quotient.ind with | _ v =>
      have h_nat : ∀ x y : Nat, 2 * x * y ≤ x * x + y * y := by
        intro x y
        by_cases h : x ≤ y
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
          have : x * x + (x + d) * (x + d) = 2 * x * (x + d) + d * d := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            have e1 : d * x = x * d := Nat.mul_comm d x
            have e2 : 2 * x * x = x * x + x * x := by
              rw [Nat.mul_assoc]; omega
            have e3 : 2 * x * d = x * d + x * d := by
              rw [Nat.mul_assoc]; omega
            omega
          omega
        · have h2 : y ≤ x := by omega
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
          have : (y + d) * (y + d) + y * y = 2 * (y + d) * y + d * d := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul]
            have e1 : d * y = y * d := Nat.mul_comm d y
            have e2 : 2 * y * y = y * y + y * y := by
              rw [Nat.mul_assoc]; omega
            have e3 : 2 * d * y = y * d + y * d := by
              have : 2 * d * y = 2 * (y * d) := by ac_rfl
              omega
            omega
          omega
      have h := h_nat (u.num * v.den) (v.num * u.den)
      change NNRat.mk ⟨2, 1, _⟩ * NNRat.mk u * NNRat.mk v ≤
             NNRat.mk u * (NNRat.mk u * 1) + NNRat.mk v * (NNRat.mk v * 1)
      rw [NNRat.mul_one, NNRat.mul_one, NNRat.mk_mul, NNRat.mk_mul,
          NNRat.mk_mul, NNRat.mk_mul, NNRat.mk_add, NNRat.mk_le]
      unfold RawQ.mul RawQ.add
      dsimp only
      have hl : 2 * u.num * v.num * (u.den * u.den * (v.den * v.den)) =
                (2 * (u.num * v.den) * (v.num * u.den)) * (u.den * v.den) := by ac_rfl
      have hr : (u.num * u.num * (v.den * v.den) + v.num * v.num * (u.den * u.den)) *
                (1 * u.den * v.den) =
                ((u.num * v.den) * (u.num * v.den) + (v.num * u.den) * (v.num * u.den)) *
                (u.den * v.den) := by
        rw [Nat.one_mul]
        congr 1
        have e1 : u.num * u.num * (v.den * v.den) = (u.num * v.den) * (u.num * v.den) := by ac_rfl
        have e2 : v.num * v.num * (u.den * u.den) = (v.num * u.den) * (v.num * u.den) := by ac_rfl
        rw [e1, e2]
      rw [hl, hr]
      exact Nat.mul_le_mul_right _ h
    -- Now sum `2 * f i * f j ≤ (f i)^2 + (f j)^2` over all i, j ∈ Fin (N + 1)
    have hsum : sumFin (N + 1) (fun i => sumFin (N + 1) (fun j => (2 : NNRat) * f i * f j)) ≤
                sumFin (N + 1) (fun i => sumFin (N + 1) (fun j => (f i) ^ 2 + (f j) ^ 2)) := by
      apply sumFin_le_sumFin; intro i
      apply sumFin_le_sumFin; intro j
      exact hpair (f i) (f j)
    have hlhs : sumFin (N + 1) (fun i => sumFin (N + 1) (fun j => (2 : NNRat) * f i * f j)) =
                (2 : NNRat) * (sumFin (N + 1) f) ^ 2 := by
      have h1 : ∀ i, sumFin (N + 1) (fun j => (2 : NNRat) * f i * f j) =
                     ((2 : NNRat) * f i) * sumFin (N + 1) f :=
        fun i => sumFin_mul_left ((2 : NNRat) * f i) f
      rw [sumFin_congr h1, sumFin_mul_right, sumFin_mul_left]
      change (2 : NNRat) * sumFin (N + 1) f * sumFin (N + 1) f =
             (2 : NNRat) * (sumFin (N + 1) f * (sumFin (N + 1) f * 1))
      rw [NNRat.mul_one, NNRat.mul_assoc]
    have hrhs : sumFin (N + 1) (fun i => sumFin (N + 1) (fun j => (f i) ^ 2 + (f j) ^ 2)) =
                (2 : NNRat) * (NNRat.ofNat (N + 1) * sumFin (N + 1) (fun i => (f i) ^ 2)) := by
      have h1 : ∀ i, sumFin (N + 1) (fun j => (f i) ^ 2 + (f j) ^ 2) =
                     NNRat.ofNat (N + 1) * (f i) ^ 2 + sumFin (N + 1) (fun j => (f j) ^ 2) := by
        intro i
        rw [sumFin_add, sumFin_const]
      rw [sumFin_congr h1, sumFin_add, sumFin_mul_left, sumFin_const]
      have h2 : (2 : NNRat) = (1 : NNRat) + (1 : NNRat) := by
        apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
      rw [h2, NNRat.add_mul, NNRat.one_mul]
    rw [hlhs, hrhs] at hsum
    have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
    have hinv := NNRat.inv_pos (2 : NNRat) h2pos
    have hcancel := NNRat.mul_le_mul (NNRat.le_refl (NNRat.inv 2 h2pos)) hsum
    rw [← NNRat.mul_assoc, ← NNRat.mul_assoc, NNRat.inv_mul, NNRat.one_mul, NNRat.one_mul] at hcancel
    exact hcancel

/-! ### Exact Multinomial Distribution via n-fold i.i.d. Draws -/

abbrev Table (N : Nat) : Type := Fin N → Fin N → Nat

def tableTotal (N : Nat) (x : Table N) : Nat := sumNatTable N x

def diagTotal (N : Nat) (x : Table N) : Nat := sumNatFin N (fun i => x i i)

def offDiagTotal (N : Nat) (x : Table N) : Nat :=
  sumNatTable N (fun i j => if i = j then 0 else x i j)

theorem tableTotal_eq_diag_add_offDiag (N : Nat) (x : Table N) :
    tableTotal N x = diagTotal N x + offDiagTotal N x := by
  -- Prove for any Fin M × Fin M? Prove row-wise!
  have hrow : ∀ (M : Nat) (g : Fin M → Nat) (k : Fin M),
      sumNatFin M g = g k + sumNatFin M (fun j => if k = j then 0 else g j) := by
    intro M
    induction M with
    | zero => intro _ k; exact Fin.elim0 k
    | succ M ih =>
      intro g k
      match k with
      | ⟨0, _⟩ =>
        simp only [sumNatFin, ↓reduceIte, Nat.zero_add]
        have hcongr : ∀ {K : Nat} {a b : Fin K → Nat}, (∀ j, a j = b j) → sumNatFin K a = sumNatFin K b := by
          intro K; induction K with
          | zero => intro _ _ _; rfl
          | succ K ihK => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihK (fun j => h j.succ)]
        rw [hcongr (a := fun j : Fin M => g j.succ)
            (b := fun j : Fin M => if (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) = j.succ then 0 else g j.succ)]
        intro j
        have hne : (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)) ≠ j.succ := by
          intro heq; have := congrArg Fin.val heq; simp [Fin.succ] at this
        rw [ite_eq_right (fun h => absurd h hne)]
      | ⟨k + 1, hk⟩ =>
        simp only [sumNatFin]
        have hne : (⟨k + 1, hk⟩ : Fin (M + 1)) ≠ ⟨0, Nat.zero_lt_succ M⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this
        rw [ite_eq_right (fun h => absurd h hne)]
        have hk' : k < M := Nat.lt_of_succ_lt_succ hk
        have hrec := ih (fun j : Fin M => g j.succ) ⟨k, hk'⟩
        have hsucc_eq : (⟨k, hk'⟩ : Fin M).succ = ⟨k + 1, hk⟩ := rfl
        rw [hsucc_eq] at hrec
        have hcongr : sumNatFin M (fun j : Fin M => if (⟨k + 1, hk⟩ : Fin (M + 1)) = j.succ then 0 else g j.succ) =
                      sumNatFin M (fun j : Fin M => if (⟨k, hk'⟩ : Fin M) = j then 0 else g j.succ) := by
          have hc : ∀ {K : Nat} {a b : Fin K → Nat}, (∀ j, a j = b j) → sumNatFin K a = sumNatFin K b := by
            intro K; induction K with
            | zero => intro _ _ _; rfl
            | succ K ihK => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihK (fun j => h j.succ)]
          apply hc; intro j
          have hiff : (⟨k + 1, hk⟩ : Fin (M + 1)) = j.succ ↔ (⟨k, hk'⟩ : Fin M) = j := by
            constructor
            · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this
            · intro heq; apply Fin.ext; have := congrArg Fin.val heq; dsimp only at this; simp [Fin.succ, this]
          by_cases hj : (⟨k, hk'⟩ : Fin M) = j
          · have hs := hiff.mpr hj; simp only [hs, hj, ↓reduceIte]
          · have hs : (⟨k + 1, hk⟩ : Fin (M + 1)) ≠ j.succ := fun h => hj (hiff.mp h); simp only [hs, hj, ↓reduceIte]
        rw [hcongr]
        omega
  have hsum_add : ∀ {K : Nat} (a b : Fin K → Nat),
      sumNatFin K (fun i => a i + b i) = sumNatFin K a + sumNatFin K b := by
    intro K; induction K with
    | zero => intro _ _; rfl
    | succ K ihK => intro a b; simp only [sumNatFin]; rw [ihK]; omega
  unfold tableTotal diagTotal offDiagTotal sumNatTable
  have hcongr : ∀ {K : Nat} {a b : Fin K → Nat}, (∀ j, a j = b j) → sumNatFin K a = sumNatFin K b := by
    intro K; induction K with
    | zero => intro _ _ _; rfl
    | succ K ihK => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihK (fun j => h j.succ)]
  rw [hcongr (fun i => hrow N (fun j => x i j) i)]
  exact hsum_add (fun i => x i i) (fun i => sumNatFin N (fun j => if i = j then 0 else x i j))

/-! ## Section 3: Chino's Nested Log-Linear Parameter Spaces (Eqs. 41-44) -/

/-- Strictly positive N × N probability matrix (parameter space Ω, Eq. 41). -/
structure ProbMatrix (N : Nat) where
  p : Fin N → Fin N → NNRat
  pos : ∀ i j, (0 : NNRat) < p i j
  sum_one : sumTable N p = 1

/-- Quasi-symmetry model ω_QS (Eq. 42): p_ij = a_i * b_j * d_ij with d_ij = d_ji > 0. -/
def InQS {N : Nat} (P : ProbMatrix N) : Prop :=
  ∃ (a b : Fin N → NNRat) (d : Fin N → Fin N → NNRat),
    (∀ i, (0 : NNRat) < a i) ∧
    (∀ j, (0 : NNRat) < b j) ∧
    (∀ i j, (0 : NNRat) < d i j) ∧
    (∀ i j, d i j = d j i) ∧
    (∀ i j, P.p i j = a i * b j * d i j)

/-- Symmetry model ω_S (Eq. 43): p_ij = p_ji. -/
def InS {N : Nat} (P : ProbMatrix N) : Prop :=
  ∀ i j, P.p i j = P.p j i

/-- Marginal homogeneity + independence model ω_{MH_0} (Eq. 44, Andersen 1980 pp. 208-209):
    p_ij = q_i * q_j with q_i > 0 and ∑ q_i = 1. -/
def InMH0 {N : Nat} (P : ProbMatrix N) : Prop :=
  ∃ q : Fin N → NNRat,
    (∀ i, (0 : NNRat) < q i) ∧
    sumFin N q = 1 ∧
    (∀ i j, P.p i j = q i * q j)

theorem InS.to_InQS {N : Nat} {P : ProbMatrix N} (hS : InS P) : InQS P := by
  refine ⟨fun _ => 1, fun _ => 1, P.p, ?_, ?_, P.pos, hS, ?_⟩
  · intro _; exact NNRat.ofNat_pos Nat.zero_lt_one
  · intro _; exact NNRat.ofNat_pos Nat.zero_lt_one
  · intro i j; rw [NNRat.one_mul, NNRat.one_mul]

theorem InMH0.to_InS {N : Nat} {P : ProbMatrix N} (hMH : InMH0 P) : InS P := by
  rcases hMH with ⟨q, _, _, hp⟩
  intro i j
  rw [hp i j, hp j i, NNRat.mul_comm]

theorem InMH0.to_InQS {N : Nat} {P : ProbMatrix N} (hMH : InMH0 P) : InQS P :=
  hMH.to_InS.to_InQS

/-- Caussinus's (1965) cyclic product identity for quasi-symmetry:
    p_{ij} p_{jk} p_{ki} = p_{ji} p_{ik} p_{kj}. -/
theorem InQS.cyclic_prod {N : Nat} {P : ProbMatrix N} (hQS : InQS P) (i j k : Fin N) :
    P.p i j * P.p j k * P.p k i = P.p j i * P.p i k * P.p k j := by
  rcases hQS with ⟨a, b, d, _, _, _, hsym, hp⟩
  rw [hp i j, hp j k, hp k i, hp j i, hp i k, hp k j, hsym j i, hsym i k, hsym k j]
  ac_rfl

/-! ## Section 4: Exact Likelihood Function and Dedekind-Cut Likelihood Ratios -/

def likelihood {N : Nat} (P : ProbMatrix N) (x : Table N) : NNRat :=
  prodTable N (fun i j => (P.p i j) ^ (x i j))

/-- Lower Dedekind cut in `NNRat` representing `sup_{P ∈ M} L(P; x)`. -/
def SupCut {N : Nat} (M : ProbMatrix N → Prop) (x : Table N) : NNRat → Prop :=
  fun r => ∃ P : ProbMatrix N, M P ∧ r < likelihood P x

/-- Exact real quotient of two lower Dedekind cuts: `A / B`. -/
def CutDiv (A B : NNRat → Prop) : NNRat → Prop :=
  fun r => ∃ a b : NNRat, A a ∧ ¬ B b ∧ r * b < a

/-- Lower Dedekind cut of a rational number `c`. -/
def ratCut (c : NNRat) : NNRat → Prop := fun r => r < c

/-- Exact likelihood ratios Λ_QS, Λ_{S*}, Λ_{MH_0**} (bijectively equivalent via G^2 = -2 log Λ). -/
def LR_QS {N : Nat} (x : Table N) : NNRat → Prop :=
  CutDiv (SupCut InQS x) (SupCut (fun _ => True) x)

def LR_Sstar {N : Nat} (x : Table N) : NNRat → Prop :=
  CutDiv (SupCut InS x) (SupCut InQS x)

def LR_MH0starstar {N : Nat} (x : Table N) : NNRat → Prop :=
  CutDiv (SupCut InMH0 x) (SupCut InS x)

/-! ## Section 5: Structural Lemmas on the Exact Likelihood Ratios -/

theorem likelihood_pos {N : Nat} (P : ProbMatrix N) (x : Table N) :
    (0 : NNRat) < likelihood P x := by
  unfold likelihood prodTable
  apply prodFin_pos; intro i
  apply prodFin_pos; intro j
  exact NNRat.pow_pos (P.pos i j) (x i j)

theorem likelihood_le_one {N : Nat} (P : ProbMatrix N) (x : Table N) :
    likelihood P x ≤ 1 := by
  unfold likelihood prodTable
  have hcell : ∀ i j, P.p i j ≤ 1 := by
    intro i j
    calc P.p i j ≤ sumFin N (fun j' => P.p i j') := sumFin_ge_elem (fun j' => P.p i j') j
      _ ≤ sumFin N (fun i' => sumFin N (fun j' => P.p i' j')) :=
          sumFin_ge_elem (fun i' => sumFin N (fun j' => P.p i' j')) i
      _ = 1 := P.sum_one
  have h1 : prodFin N (fun i => prodFin N (fun j => (P.p i j) ^ (x i j))) ≤
            prodFin N (fun _ => prodFin N (fun _ => (1 : NNRat) ^ 0)) := by
    apply prodFin_le_prodFin; intro i
    apply prodFin_le_prodFin; intro j
    calc (P.p i j) ^ (x i j) ≤ (1 : NNRat) ^ (x i j) := NNRat.pow_le_pow (hcell i j) (x i j)
      _ = 1 := NNRat.one_pow (x i j)
  have h2 : prodFin N (fun _ => prodFin N (fun _ => (1 : NNRat) ^ 0)) = 1 := by
    have hr : ∀ _ : Fin N, prodFin N (fun _ => (1 : NNRat) ^ 0) = (1 : NNRat) ^ 0 := by
      intro _; rw [prodFin_pow_const, NNRat.one_pow]; rfl
    rw [prodFin_congr hr, prodFin_pow_const, NNRat.one_pow]
  rw [h2] at h1
  exact h1

/-- Helper: if `SupCut M x = ratCut c` (with `0 < c`), then `SupCut` and `CutDiv` behave as expected. -/
theorem SupCut_downward {N : Nat} {M : ProbMatrix N → Prop} {x : Table N} {r1 r2 : NNRat}
    (hr : r1 ≤ r2) (h : SupCut M x r2) : SupCut M x r1 := by
  rcases h with ⟨P, hM, hlt⟩
  exact ⟨P, hM, NNRat.lt_of_le_of_lt hr hlt⟩

/-- If `∀ P ∈ M1, ∃ Q ∈ M2, c * L(P; x) ≤ L(Q; x)` (with `0 < c`),
    and `M1` is nonempty, then `¬ CutDiv (SupCut M1 x) (SupCut M2 x) r` for `r = inv c`?
    Actually: if `∀ P ∈ M2, ∃ Q ∈ M1, L(P; x) ≤ k * L(Q; x)` then `CutDiv (SupCut M1 x) (SupCut M2 x)`
    contains every `r` with `r * k < 1`! -/
theorem CutDiv_mem_of_scale_lower {N : Nat} {M1 M2 : ProbMatrix N → Prop} {x : Table N}
    {k : NNRat} (hk : (0 : NNRat) < k)
    (hne : ∃ P : ProbMatrix N, M2 P)
    (hscale : ∀ P : ProbMatrix N, M2 P → ∃ Q : ProbMatrix N, M1 Q ∧ likelihood P x ≤ k * likelihood Q x)
    {r : NNRat} (hr : r * k < 1) :
    CutDiv (SupCut M1 x) (SupCut M2 x) r := by
  -- Since L(P; x) ≤ 1 for all P, SupCut M2 x is bounded above by 1 and nonempty (contains 0).
  -- Actually, even simpler: take `sup_M2`? We have `r * k < 1`.
  -- Wait: to produce `a ∈ SupCut M1 x` and `b ∉ SupCut M2 x` with `r * b < a`,
  -- we need a tight rational upper bound `b` on `SupCut M2 x`!
  -- Let's prove a clean Archimedean lemma: for any bounded-above nonempty cut `B ⊆ [0, 1]` and `λ > 1`,
  -- there exist `u ∈ B` and `b ∉ B` with `b ≤ λ * u`!
  have harch : ∀ (B : NNRat → Prop),
      (∀ s t, s ≤ t → B t → B s) →
      (∃ s, (0 : NNRat) < s ∧ B s) →
      (∀ s, B s → s ≤ 1) →
      ∀ (lam : NNRat), (1 : NNRat) < lam →
        ∃ u b : NNRat, B u ∧ ¬ B b ∧ b ≤ lam * u := by
    intro B hdown ⟨s0, hs0_pos, hs0_in⟩ hbdd lam hlam
    -- Find m : Nat such that lam^m * s0 > 1 (or step by step: consider s_m = lam^m * s0).
    -- Since lam > 1, write lam = 1 + δ where δ > 0; by Bernoulli / induction, s0 * lam^m > 1 for large m!
    have hex_out : ∃ m : Nat, ¬ B (lam ^ m * s0) := by
      -- Prove lam^m * s0 > 1 for sufficiently large m.
      -- Write lam = p / q with p > q > 0, so p ≥ q + 1, hence (p/q)^m ≥ 1 + m/q.
      induction lam using Quotient.ind with | _ l =>
      induction s0 using Quotient.ind with | _ s =>
      change NNRat.mk ⟨1, 1, _⟩ < NNRat.mk l at hlam
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk s at hs0_pos
      rw [NNRat.mk_lt_iff] at hlam hs0_pos
      dsimp only at hlam hs0_pos
      have hl_gt : l.den < l.num := by omega
      have hs_pos : 0 < s.num := by omega
      -- Let d = l.num - l.den ≥ 1. Then l.num = l.den + d, so by induction
      -- l.num^m ≥ l.den^m + m * l.den^(m-1) * d? Even simpler:
      -- (l.num / l.den)^m ≥ 1 + m * (1 / l.den) by induction on m!
      let step : NNRat := NNRat.frac 1 l.den l.den_pos
      have hlam_ge : (1 : NNRat) + step ≤ NNRat.mk l := by
        change NNRat.mk (RawQ.add ⟨1, 1, _⟩ ⟨1, l.den, l.den_pos⟩) ≤ NNRat.mk l
        rw [NNRat.mk_le]
        unfold RawQ.add; dsimp only
        have h1 : (1 * l.den + 1 * 1) * l.den = (l.den + 1) * l.den := by
          have : 1 * l.den + 1 * 1 = l.den + 1 := by omega
          rw [this]
        have h2 : l.num * (1 * l.den) = l.num * l.den := by simp
        rw [h1, h2]
        exact Nat.mul_le_mul_right l.den (by omega)
      have hpow_ge : ∀ m : Nat, (1 : NNRat) + NNRat.ofNat m * step ≤ (NNRat.mk l) ^ m := by
        intro m
        induction m with
        | zero =>
          change (1 : NNRat) + (0 : NNRat) * step ≤ 1
          rw [NNRat.zero_mul, NNRat.add_zero]; exact NNRat.le_refl 1
        | succ m ihm =>
          have h1 : ((1 : NNRat) + step) * ((1 : NNRat) + NNRat.ofNat m * step) ≤
                    NNRat.mk l * (NNRat.mk l) ^ m :=
            NNRat.mul_le_mul hlam_ge ihm
          have h2 : (1 : NNRat) + NNRat.ofNat (m + 1) * step ≤
                    ((1 : NNRat) + step) * ((1 : NNRat) + NNRat.ofNat m * step) := by
            rw [NNRat.add_mul, NNRat.one_mul, NNRat.mul_add, NNRat.mul_one]
            have heq : NNRat.ofNat (m + 1) * step = NNRat.ofNat m * step + step := by
              rw [NNRat.ofNat_add, NNRat.add_mul]
              change NNRat.ofNat m * step + (1 : NNRat) * step = _
              rw [NNRat.one_mul]
            rw [heq, ← NNRat.add_assoc, ← NNRat.add_assoc]
            calc (1 : NNRat) + NNRat.ofNat m * step + step
                = (1 : NNRat) + NNRat.ofNat m * step + step + 0 := (NNRat.add_zero _).symm
              _ ≤ (1 : NNRat) + NNRat.ofNat m * step + step + step * (NNRat.ofNat m * step) :=
                  NNRat.add_le_add (NNRat.le_refl _) (NNRat.zero_le _)
          exact NNRat.le_trans h2 h1
      -- Pick m = l.den * s.den + 1 so that m * step * s > 1!
      let m := l.den * s.den + 1
      refine ⟨m, fun hBm => ?_⟩
      have hle1 := hbdd _ hBm
      have hgt1 : (1 : NNRat) < (NNRat.mk l) ^ m * NNRat.mk s := by
        have hstep_gt : (1 : NNRat) < NNRat.ofNat m * step * NNRat.mk s := by
          change NNRat.mk ⟨1, 1, _⟩ <
                 NNRat.mk (RawQ.mul (RawQ.mul ⟨m, 1, _⟩ ⟨1, l.den, l.den_pos⟩) s)
          rw [NNRat.mk_lt_iff]
          unfold RawQ.mul; dsimp only
          have hsd : 1 * (1 * l.den * s.den) = l.den * s.den := by simp
          have hsn : m * 1 * s.num * 1 = (l.den * s.den + 1) * s.num := by simp [m]
          rw [hsd, hsn]
          have hmul : (l.den * s.den + 1) * 1 ≤ (l.den * s.den + 1) * s.num :=
            Nat.mul_le_mul_left _ hs_pos
          omega
        calc (1 : NNRat) < NNRat.ofNat m * step * NNRat.mk s := hstep_gt
          _ ≤ ((1 : NNRat) + NNRat.ofNat m * step) * NNRat.mk s := by
              apply NNRat.mul_le_mul _ (NNRat.le_refl _)
              calc NNRat.ofNat m * step = 0 + NNRat.ofNat m * step := (NNRat.zero_add _).symm
                _ ≤ 1 + NNRat.ofNat m * step := NNRat.add_le_add (NNRat.zero_le 1) (NNRat.le_refl _)
          _ ≤ (NNRat.mk l) ^ m * NNRat.mk s := NNRat.mul_le_mul (hpow_ge m) (NNRat.le_refl _)
      exact NNRat.not_le_of_lt hgt1 hle1
    -- Now find the smallest m ≥ 1 with ¬ B (lam^m * s0) using well-founded induction on m
    rcases hex_out with ⟨m, hm⟩
    have hfind : ∀ k : Nat, ¬ B (lam ^ k * s0) →
        ∃ u b : NNRat, B u ∧ ¬ B b ∧ b ≤ lam * u := by
      intro k
      induction k with
      | zero =>
        intro h0
        exfalso
        change ¬ B (1 * s0) at h0
        rw [NNRat.one_mul] at h0
        exact h0 hs0_in
      | succ k ihk =>
        intro hk1
        by_cases hk : B (lam ^ k * s0)
        · refine ⟨lam ^ k * s0, lam ^ (k + 1) * s0, hk, hk1, ?_⟩
          change lam * lam ^ k * s0 ≤ lam * (lam ^ k * s0)
          rw [NNRat.mul_assoc]
          exact NNRat.le_refl _
        · exact ihk hk
    exact hfind m hm
  -- Now apply harch to B = SupCut M2 x!
  by_cases hr0 : r = 0
  · subst hr0
    rcases hne with ⟨P, hP⟩
    rcases hscale P hP with ⟨Q, hQ, _⟩
    have hposQ := likelihood_pos Q x
    obtain ⟨a, ha0, haQ⟩ := NNRat.exists_between hposQ
    refine ⟨a, 2, ⟨Q, hQ, haQ⟩, ?_, ?_⟩
    · intro ⟨R, _, hR⟩
      have h12 : (1 : NNRat) < 2 := by
        change NNRat.mk ⟨1, 1, _⟩ < NNRat.mk ⟨2, 1, _⟩
        rw [NNRat.mk_lt_iff]; decide
      exact NNRat.not_le_of_lt (NNRat.lt_trans h12 hR) (likelihood_le_one R x)
    · rw [NNRat.zero_mul]; exact ha0
  · have hr_pos : (0 : NNRat) < r := ⟨NNRat.zero_le r, fun h => hr0 h.symm⟩
    have hrk_pos : (0 : NNRat) < r * k := NNRat.mul_pos hr_pos hk
    -- Choose lam with 1 < lam and lam * (r * k) < 1!
    let inv_rk := NNRat.inv (r * k) hrk_pos
    have hinv_gt1 : (1 : NNRat) < inv_rk := by
      have h1 := NNRat.mul_lt_mul_of_pos_right hr (NNRat.inv_pos (r * k) hrk_pos)
      rw [NNRat.mul_inv, NNRat.one_mul] at h1
      exact h1
    obtain ⟨lam, hlam_gt1, hlam_lt⟩ := NNRat.exists_between hinv_gt1
    rcases hne with ⟨P0, hP0⟩
    obtain ⟨s0, hs0_pos, hs0_lt⟩ := NNRat.exists_between (likelihood_pos P0 x)
    have hB_bdd : ∀ s, SupCut M2 x s → s ≤ 1 := by
      intro s ⟨P, _, hlt⟩
      exact NNRat.le_trans (NNRat.le_of_lt hlt) (likelihood_le_one P x)
    obtain ⟨u, b, hu, hb, hbu⟩ := harch (SupCut M2 x)
      (fun _ _ => SupCut_downward) ⟨s0, hs0_pos, ⟨P0, hP0, hs0_lt⟩⟩ hB_bdd lam hlam_gt1
    rcases hu with ⟨P, hP, huP⟩
    rcases hscale P hP with ⟨Q, hQ, hPQ⟩
    -- We have r * b ≤ r * lam * u < r * lam * L(P) ≤ r * lam * k * L(Q) < L(Q)!
    have hrlamk_lt1 : r * lam * k < 1 := by
      have h1 := NNRat.mul_lt_mul_of_pos_left hlam_lt hrk_pos
      rw [NNRat.mul_inv] at h1
      have heq : r * lam * k = (r * k) * lam := by ac_rfl
      rw [heq]; exact h1
    have hrb_lt : r * b < likelihood Q x := by
      calc r * b ≤ r * (lam * u) := NNRat.mul_le_mul (NNRat.le_refl r) hbu
        _ = (r * lam) * u := (NNRat.mul_assoc _ _ _).symm
        _ < (r * lam) * likelihood P x :=
            NNRat.mul_lt_mul_of_pos_left huP (NNRat.mul_pos hr_pos (NNRat.lt_trans (NNRat.ofNat_pos Nat.zero_lt_one) hlam_gt1))
        _ ≤ (r * lam) * (k * likelihood Q x) :=
            NNRat.mul_le_mul (NNRat.le_refl _) hPQ
        _ = (r * lam * k) * likelihood Q x := by ac_rfl
        _ < (1 : NNRat) * likelihood Q x :=
            NNRat.mul_lt_mul_of_pos_right hrlamk_lt1 (likelihood_pos Q x)
        _ = likelihood Q x := NNRat.one_mul _
    obtain ⟨a, ha_gt, ha_lt⟩ := NNRat.exists_between hrb_lt
    exact ⟨a, b, ⟨Q, hQ, ha_lt⟩, hb, ha_gt⟩

/-- Upper bound on `CutDiv`: if `∀ P ∈ M1, ∃ Q ∈ M2, c * L(P; x) ≤ L(Q; x)` (with `0 < c`),
    then `¬ CutDiv (SupCut M1 x) (SupCut M2 x) r` whenever `1 ≤ r * c`. -/
theorem CutDiv_not_mem_of_scale_upper {N : Nat} {M1 M2 : ProbMatrix N → Prop} {x : Table N}
    {c : NNRat} (hc : (0 : NNRat) < c)
    (hscale : ∀ P : ProbMatrix N, M1 P → ∃ Q : ProbMatrix N, M2 Q ∧ c * likelihood P x ≤ likelihood Q x)
    {r : NNRat} (hr : (1 : NNRat) ≤ r * c) :
    ¬ CutDiv (SupCut M1 x) (SupCut M2 x) r := by
  rintro ⟨a, b, ⟨P, hP, haP⟩, hb, hrba⟩
  rcases hscale P hP with ⟨Q, hQ, hPQ⟩
  have hble : likelihood Q x ≤ b := by
    rcases NNRat.le_total (likelihood Q x) b with h | h
    · exact h
    · by_cases heq : b = likelihood Q x
      · rw [heq]; exact NNRat.le_refl _
      · exact absurd ⟨Q, hQ, ⟨h, heq⟩⟩ hb
  have h1 : c * a < c * likelihood P x := NNRat.mul_lt_mul_of_pos_left haP hc
  have h2 : c * a < b := NNRat.lt_of_lt_of_le (NNRat.lt_of_lt_of_le h1 hPQ) hble
  have h3 : r * (c * a) < r * b := by
    have hrpos : (0 : NNRat) < r := by
      rcases NNRat.le_total r 0 with h | h
      · exfalso
        have hr0 : r = 0 := NNRat.le_antisymm h (NNRat.zero_le r)
        rw [hr0, NNRat.zero_mul] at hr
        exact NNRat.not_le_of_lt (NNRat.ofNat_pos Nat.zero_lt_one) hr
      · exact ⟨NNRat.zero_le r, fun heq => by
          rw [← heq, NNRat.zero_mul] at hr
          exact NNRat.not_le_of_lt (NNRat.ofNat_pos Nat.zero_lt_one) hr⟩
    exact NNRat.mul_lt_mul_of_pos_left h2 hrpos
  have h4 : a ≤ r * (c * a) := by
    calc a = (1 : NNRat) * a := (NNRat.one_mul a).symm
      _ ≤ (r * c) * a := NNRat.mul_le_mul hr (NNRat.le_refl a)
      _ = r * (c * a) := NNRat.mul_assoc _ _ _
  have h5 : a < a := NNRat.lt_trans (NNRat.lt_of_le_of_lt h4 h3) hrba
  exact NNRat.lt_irrefl a h5

/-- Symmetrization of any `P : ProbMatrix N`: `P̃_ij = (1/2) * (P_ij + P_ji)`. -/
def symmetrizeProb {N : Nat} (P : ProbMatrix N) : ProbMatrix N where
  p := fun i j => NNRat.frac 1 2 (by decide) * (P.p i j + P.p j i)
  pos := by
    intro i j
    have hhalf : (0 : NNRat) < NNRat.frac 1 2 (by decide) := by
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, 2, _⟩
      rw [NNRat.mk_lt_iff]; decide
    have hsum : (0 : NNRat) < P.p i j + P.p j i :=
      NNRat.lt_of_lt_of_le (P.pos i j) (by
        calc P.p i j = P.p i j + 0 := (NNRat.add_zero _).symm
          _ ≤ P.p i j + P.p j i := NNRat.add_le_add (NNRat.le_refl _) (NNRat.zero_le _))
    exact NNRat.mul_pos hhalf hsum
  sum_one := by
    let half := NNRat.frac 1 2 (by decide)
    have h2half : half + half = 1 := by
      change NNRat.mk (RawQ.add ⟨1, 2, _⟩ ⟨1, 2, _⟩) = NNRat.mk ⟨1, 1, _⟩
      apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
    unfold sumTable
    have hrow : ∀ i, sumFin N (fun j => half * (P.p i j + P.p j i)) =
                     half * (sumFin N (fun j => P.p i j) + sumFin N (fun j => P.p j i)) := by
      intro i
      rw [sumFin_mul_left, sumFin_add]
    rw [sumFin_congr hrow, sumFin_mul_left, sumFin_add, sumFin_swap (fun i j => P.p j i)]
    change half * (sumTable N P.p + sumTable N P.p) = 1
    rw [P.sum_one, NNRat.mul_add, NNRat.mul_one, h2half]

theorem symmetrizeProb_inS {N : Nat} (P : ProbMatrix N) : InS (symmetrizeProb P) := by
  intro i j
  simp only [symmetrizeProb, NNRat.add_comm]

/-- Lemma 1: For every `P ∈ Ω` and every table `x`,
    `L(P; x) ≤ 2^(offDiagTotal N x) * L(symmetrizeProb P; x)`. -/
theorem symmetrize_likelihood_bound {N : Nat} (P : ProbMatrix N) (x : Table N) :
    likelihood P x ≤ (2 : NNRat) ^ (offDiagTotal N x) * likelihood (symmetrizeProb P) x := by
  let half := NNRat.frac 1 2 (by decide)
  have h2half : (2 : NNRat) * half = 1 := by
    change NNRat.mk (RawQ.mul ⟨2, 1, _⟩ ⟨1, 2, _⟩) = NNRat.mk ⟨1, 1, _⟩
    apply NNRat.sound; unfold RawQ.equiv RawQ.mul; decide
  have hcell : ∀ i j : Fin N,
      (P.p i j) ^ (x i j) ≤
      (2 : NNRat) ^ (if i = j then 0 else x i j) * ((symmetrizeProb P).p i j) ^ (x i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, symmetrizeProb]
      change (P.p i i) ^ (x i i) ≤ (1 : NNRat) * (half * (P.p i i + P.p i i)) ^ (x i i)
      rw [NNRat.one_mul]
      have heq : half * (P.p i i + P.p i i) = P.p i i := by
        calc half * (P.p i i + P.p i i)
            = half * ((1 : NNRat) * P.p i i + (1 : NNRat) * P.p i i) := by rw [NNRat.one_mul]
          _ = half * (((1 : NNRat) + (1 : NNRat)) * P.p i i) := by rw [← NNRat.add_mul]
          _ = (half * (2 : NNRat)) * P.p i i := by
              have h11 : (1 : NNRat) + (1 : NNRat) = (2 : NNRat) := by
                apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
              rw [h11, NNRat.mul_assoc]
          _ = (1 : NNRat) * P.p i i := by rw [NNRat.mul_comm half 2, h2half]
          _ = P.p i i := NNRat.one_mul _
      rw [heq]; exact NNRat.le_refl _
    · simp only [hij, ↓reduceIte, symmetrizeProb]
      rw [← NNRat.mul_pow]
      apply NNRat.pow_le_pow
      calc P.p i j = (1 : NNRat) * P.p i j := (NNRat.one_mul _).symm
        _ = ((2 : NNRat) * half) * P.p i j := by rw [h2half]
        _ = (2 : NNRat) * (half * P.p i j) := NNRat.mul_assoc _ _ _
        _ ≤ (2 : NNRat) * (half * (P.p i j + P.p j i)) := by
            apply NNRat.mul_le_mul (NNRat.le_refl _)
            apply NNRat.mul_le_mul (NNRat.le_refl _)
            calc P.p i j = P.p i j + 0 := (NNRat.add_zero _).symm
              _ ≤ P.p i j + P.p j i := NNRat.add_le_add (NNRat.le_refl _) (NNRat.zero_le _)
  unfold likelihood prodTable offDiagTotal sumNatTable
  have hprod : prodFin N (fun i => prodFin N (fun j => (P.p i j) ^ (x i j))) ≤
      prodFin N (fun i => prodFin N (fun j =>
        (2 : NNRat) ^ (if i = j then 0 else x i j) * ((symmetrizeProb P).p i j) ^ (x i j))) := by
    apply prodFin_le_prodFin; intro i
    apply prodFin_le_prodFin; intro j
    exact hcell i j
  have hsplit : prodFin N (fun i => prodFin N (fun j =>
        (2 : NNRat) ^ (if i = j then 0 else x i j) * ((symmetrizeProb P).p i j) ^ (x i j))) =
      (2 : NNRat) ^ (sumNatFin N (fun i => sumNatFin N (fun j => if i = j then 0 else x i j))) *
      prodFin N (fun i => prodFin N (fun j => ((symmetrizeProb P).p i j) ^ (x i j))) := by
    have hrow : ∀ i, prodFin N (fun j =>
        (2 : NNRat) ^ (if i = j then 0 else x i j) * ((symmetrizeProb P).p i j) ^ (x i j)) =
        (2 : NNRat) ^ (sumNatFin N (fun j => if i = j then 0 else x i j)) *
        prodFin N (fun j => ((symmetrizeProb P).p i j) ^ (x i j)) := by
      intro i
      rw [prodFin_mul, prodFin_pow_const]
    rw [prodFin_congr hrow, prodFin_mul, prodFin_pow_const]
  rw [hsplit] at hprod
  exact hprod

/-- Corollary 1a: If `tableTotal N x = n` and `LR_Sstar x = ratCut (inv (2^n))`,
    then `diagTotal N x = 0` and `LR_QS x = ratCut 1`. -/
theorem LR_Sstar_min_implies_diag_zero {N n : Nat} (hN : 0 < N) (x : Table N)
    (htot : tableTotal N x = n)
    (hmin : LR_Sstar x = ratCut (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos (NNRat.ofNat_pos (by decide)) n))) :
    diagTotal N x = 0 := by
  apply Classical.byContradiction
  intro hdiag
  have hdiag_pos : 0 < diagTotal N x := by omega
  have hoff_lt : offDiagTotal N x < n := by
    have := tableTotal_eq_diag_add_offDiag N x
    omega
  -- We have `2^(offDiagTotal) < 2^n`, so `r = inv (2^n)` satisfies `r * 2^(offDiagTotal) < 1`!
  have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
  have h2pow_lt : (2 : NNRat) ^ (offDiagTotal N x) < (2 : NNRat) ^ n := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hoff_lt)
    have hd_pos : 0 < d := by omega
    rw [hd, NNRat.pow_add]
    have h2d_gt1 : (1 : NNRat) < (2 : NNRat) ^ d := by
      cases d with
      | zero => omega
      | succ d' =>
        have h1 : (1 : NNRat) ≤ (2 : NNRat) ^ d' := by
          rw [← NNRat.one_pow d']
          apply NNRat.pow_le_pow
          change NNRat.mk ⟨1, 1, _⟩ ≤ NNRat.mk ⟨2, 1, _⟩
          rw [NNRat.mk_le]; decide
        have h12 : (1 : NNRat) < (2 : NNRat) := by
          change NNRat.mk ⟨1, 1, _⟩ < NNRat.mk ⟨2, 1, _⟩
          rw [NNRat.mk_lt_iff]; decide
        calc (1 : NNRat) < (2 : NNRat) := h12
          _ = (2 : NNRat) * 1 := (NNRat.mul_one _).symm
          _ ≤ (2 : NNRat) * (2 : NNRat) ^ d' := NNRat.mul_le_mul (NNRat.le_refl _) h1
    calc (2 : NNRat) ^ (offDiagTotal N x)
        = (2 : NNRat) ^ (offDiagTotal N x) * 1 := (NNRat.mul_one _).symm
      _ < (2 : NNRat) ^ (offDiagTotal N x) * (2 : NNRat) ^ d :=
          NNRat.mul_lt_mul_of_pos_left h2d_gt1 (NNRat.pow_pos h2pos _)
  let r := NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n)
  have hr_mul : r * (2 : NNRat) ^ (offDiagTotal N x) < 1 := by
    calc r * (2 : NNRat) ^ (offDiagTotal N x)
        < r * (2 : NNRat) ^ n :=
          NNRat.mul_lt_mul_of_pos_left h2pow_lt (NNRat.inv_pos _ _)
      _ = 1 := NNRat.inv_mul _ _
  -- Construct uniform probability matrix in InQS to witness nonemptiness
  have hN2 : 0 < N * N := Nat.mul_pos hN hN
  let unif : ProbMatrix N := {
    p := fun _ _ => NNRat.frac 1 (N * N) hN2
    pos := fun _ _ => by
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, N * N, hN2⟩
      rw [NNRat.mk_lt_iff]; dsimp only; omega
    sum_one := by
      unfold sumTable
      have hrow : ∀ _ : Fin N, sumFin N (fun _ => NNRat.frac 1 (N * N) hN2) =
                               NNRat.ofNat N * NNRat.frac 1 (N * N) hN2 :=
        fun _ => sumFin_const N _
      rw [sumFin_congr hrow, sumFin_const, ← NNRat.mul_assoc, ← NNRat.ofNat_mul]
      change NNRat.mk (RawQ.mul ⟨N * N, 1, _⟩ ⟨1, N * N, hN2⟩) = NNRat.mk ⟨1, 1, _⟩
      apply NNRat.sound; unfold RawQ.equiv RawQ.mul; dsimp only; omega
  }
  have hunif_QS : InQS unif := InS.to_InQS (fun _ _ => rfl)
  have hmem : LR_Sstar x r :=
    CutDiv_mem_of_scale_lower (NNRat.pow_pos h2pos _) ⟨unif, hunif_QS⟩
      (fun P _ => ⟨symmetrizeProb P, symmetrizeProb_inS P, symmetrize_likelihood_bound P x⟩) hr_mul
  rw [hmin] at hmem
  exact NNRat.lt_irrefl r hmem

/-- Corollary 1b: If `tableTotal N x = n` and `LR_Sstar x = ratCut (inv (2^n))`,
    then `LR_QS x = ratCut 1`. -/
theorem LR_Sstar_min_implies_LR_QS_one {N n : Nat} (hN : 0 < N) (x : Table N)
    (htot : tableTotal N x = n)
    (hmin : LR_Sstar x = ratCut (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos (NNRat.ofNat_pos (by decide)) n))) :
    LR_QS x = ratCut 1 := by
  -- Prove by funext + propext: LR_QS x r ↔ r < 1.
  -- Direction (→): since InQS P → True, SupCut InQS x ⊆ SupCut True x, so LR_QS x r → r < 1.
  -- Direction (←): for any r < 1, we show LR_QS x r!
  -- Because `SupCut InS x ≥ 2^(-n) * SupCut True x` AND `LR_Sstar x = ratCut (2^(-n))`,
  -- we cannot have `SupCut InQS x < SupCut True x` (else `LR_Sstar x` would contain some `s > 2^(-n)`!).
  funext r
  apply propext
  constructor
  · intro hmem
    rcases NNRat.le_total 1 r with hge | hle
    · exfalso
      have hnot : ¬ LR_QS x r :=
        CutDiv_not_mem_of_scale_upper (M1 := InQS) (M2 := fun _ => True) (x := x) (c := 1)
          (NNRat.ofNat_pos Nat.zero_lt_one)
          (fun P _ => ⟨P, trivial, by rw [NNRat.one_mul]; exact NNRat.le_refl _⟩)
          (by rw [NNRat.mul_one]; exact hge)
      exact hnot hmem
    · by_cases heq : r = 1
      · exfalso
        subst heq
        have hnot : ¬ LR_QS x 1 :=
          CutDiv_not_mem_of_scale_upper (M1 := InQS) (M2 := fun _ => True) (x := x) (c := 1)
            (NNRat.ofNat_pos Nat.zero_lt_one)
            (fun P _ => ⟨P, trivial, by rw [NNRat.one_mul]; exact NNRat.le_refl _⟩)
            (by rw [NNRat.mul_one]; exact NNRat.le_refl 1)
        exact hnot hmem
      · exact ⟨hle, heq⟩
  · intro hr1
    -- Suppose for contradiction that ¬ LR_QS x r.
    -- Actually, we can prove directly that SupCut InQS x = SupCut True x!
    -- Wait: if there exists `u` with `SupCut True x u` and `¬ SupCut InQS x u`:
    -- Wait: even simpler! Prove directly `∀ P : ProbMatrix N, likelihood P x ≤ ...`?
    -- No: if `¬ SupCut InQS x u` and `SupCut True x u`, then for some `P`, `u < L(P; x)`,
    -- so `2^(-n) * u < 2^(-n) * L(P; x) ≤ L(symmetrizeProb P; x)`, hence `2^(-n) * u ∈ SupCut InS x`,
    -- while `u ∉ SupCut InQS x`!
    -- Wait: if `2^(-n) * u < L(P̃; x)`, choose `a` with `2^(-n) * u < a < L(P̃; x)`.
    -- Then `a ∈ SupCut InS x` and `u ∉ SupCut InQS x` and `2^(-n) * u < a`,
    -- so `2^(-n) ∈ CutDiv (SupCut InS x) (SupCut InQS x) = LR_Sstar x = ratCut (2^(-n))`,
    -- which means `2^(-n) < 2^(-n)`, CONTRADICTION!!
    have hcuts_eq : SupCut InQS x = SupCut (fun _ => True) x := by
      funext u
      apply propext
      constructor
      · rintro ⟨P, _, hlt⟩; exact ⟨P, trivial, hlt⟩
      · rintro ⟨P, _, hlt⟩
        apply Classical.byContradiction
        intro hnotQS
        have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
        let r0 := NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n)
        have hoff_le : offDiagTotal N x ≤ n := by
          have := tableTotal_eq_diag_add_offDiag N x; omega
        have hsym := symmetrize_likelihood_bound P x
        have h2le : (2 : NNRat) ^ (offDiagTotal N x) ≤ (2 : NNRat) ^ n := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hoff_le
          rw [hd, NNRat.pow_add]
          have h1 : (1 : NNRat) ≤ (2 : NNRat) ^ d := by
            rw [← NNRat.one_pow d]
            apply NNRat.pow_le_pow
            change NNRat.mk ⟨1, 1, _⟩ ≤ NNRat.mk ⟨2, 1, _⟩
            rw [NNRat.mk_le]; decide
          calc (2 : NNRat) ^ (offDiagTotal N x)
              = (2 : NNRat) ^ (offDiagTotal N x) * 1 := (NNRat.mul_one _).symm
            _ ≤ (2 : NNRat) ^ (offDiagTotal N x) * (2 : NNRat) ^ d :=
                NNRat.mul_le_mul (NNRat.le_refl _) h1
        have hr0_lt : r0 * u < likelihood (symmetrizeProb P) x := by
          calc r0 * u < r0 * likelihood P x := NNRat.mul_lt_mul_of_pos_left hlt (NNRat.inv_pos _ _)
            _ ≤ r0 * ((2 : NNRat) ^ (offDiagTotal N x) * likelihood (symmetrizeProb P) x) :=
                NNRat.mul_le_mul (NNRat.le_refl r0) hsym
            _ ≤ r0 * ((2 : NNRat) ^ n * likelihood (symmetrizeProb P) x) :=
                NNRat.mul_le_mul (NNRat.le_refl r0) (NNRat.mul_le_mul h2le (NNRat.le_refl _))
            _ = (r0 * (2 : NNRat) ^ n) * likelihood (symmetrizeProb P) x := (NNRat.mul_assoc _ _ _).symm
            _ = likelihood (symmetrizeProb P) x := by rw [NNRat.inv_mul, NNRat.one_mul]
        obtain ⟨a, ha_gt, ha_lt⟩ := NNRat.exists_between hr0_lt
        have hmem : LR_Sstar x r0 := ⟨a, u, ⟨symmetrizeProb P, symmetrizeProb_inS P, ha_lt⟩, hnotQS, ha_gt⟩
        rw [hmin] at hmem
        exact NNRat.lt_irrefl r0 hmem
    -- Now since SupCut InQS x = SupCut True x, LR_QS x r holds for all r < 1!
    unfold LR_QS
    rw [hcuts_eq]
    have hN2 : 0 < N * N := Nat.mul_pos hN hN
    let unif : ProbMatrix N := {
      p := fun _ _ => NNRat.frac 1 (N * N) hN2
      pos := fun _ _ => by
        change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, N * N, hN2⟩
        rw [NNRat.mk_lt_iff]; dsimp only; omega
      sum_one := by
        unfold sumTable
        have hrow : ∀ _ : Fin N, sumFin N (fun _ => NNRat.frac 1 (N * N) hN2) =
                                 NNRat.ofNat N * NNRat.frac 1 (N * N) hN2 :=
          fun _ => sumFin_const N _
        rw [sumFin_congr hrow, sumFin_const, ← NNRat.mul_assoc, ← NNRat.ofNat_mul]
        change NNRat.mk (RawQ.mul ⟨N * N, 1, _⟩ ⟨1, N * N, hN2⟩) = NNRat.mk ⟨1, 1, _⟩
        apply NNRat.sound; unfold RawQ.equiv RawQ.mul; dsimp only; omega
    }
    exact CutDiv_mem_of_scale_lower (k := 1) (NNRat.ofNat_pos Nat.zero_lt_one) ⟨unif, trivial⟩
      (fun P _ => ⟨P, trivial, by rw [NNRat.one_mul]; exact NNRat.le_refl _⟩)
      (by rw [NNRat.mul_one]; exact hr1)

/-- Lemma 2: For `N ≥ 2` and `n ≥ 1`, if `tableTotal N x = n` and `diagTotal N x = 0`,
    then `LR_MH0starstar x ≠ ratCut 1`. -/
theorem diag_zero_implies_LR_MH0_ne_one {N n : Nat} (hN : 2 ≤ N) (hn : 1 ≤ n)
    (x : Table N) (htot : tableTotal N x = n) (hdiag : diagTotal N x = 0) :
    LR_MH0starstar x ≠ ratCut 1 := by
  -- First, diagTotal N x = 0 implies x i i = 0 for all i
  have hxii : ∀ i : Fin N, x i i = 0 := by
    have h0 : ∀ {K : Nat} (f : Fin K → Nat), sumNatFin K f = 0 → ∀ i, f i = 0 := by
      intro K; induction K with
      | zero => intro _ _ i; exact Fin.elim0 i
      | succ K ihK =>
        intro f hf i
        simp only [sumNatFin] at hf
        match i with
        | ⟨0, _⟩ => omega
        | ⟨k + 1, hk⟩ =>
          have hk' : k < K := Nat.lt_of_succ_lt_succ hk
          exact ihK (fun j => f j.succ) (by omega) ⟨k, hk'⟩
    exact h0 (fun i => x i i) hdiag
  -- For every P ∈ InMH0, rescale off-diagonals into a symmetric P̃ ∈ InS
  -- with factor c = (2N - 1) / (2N - 2) > 1, so c^n * L(P; x) ≤ L(P̃; x)!
  have h2N2_pos : 0 < 2 * N - 2 := by omega
  have h2N1_pos : 0 < 2 * N - 1 := by omega
  have h2N_pos : 0 < 2 * N := by omega
  have h2NN_pos : 0 < 2 * N * N := Nat.mul_pos h2N_pos (by omega)
  let c : NNRat := NNRat.frac (2 * N - 1) (2 * N - 2) h2N2_pos
  have hc_gt1 : (1 : NNRat) < c := by
    change NNRat.mk ⟨1, 1, _⟩ < NNRat.mk ⟨2 * N - 1, 2 * N - 2, h2N2_pos⟩
    rw [NNRat.mk_lt_iff]; dsimp only; omega
  have hc_pos : (0 : NNRat) < c := NNRat.lt_trans (NNRat.ofNat_pos Nat.zero_lt_one) hc_gt1
  have hcn_gt1 : (1 : NNRat) < c ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    change (1 : NNRat) < c * c ^ m
    have h1 : (1 : NNRat) ≤ c ^ m := by
      rw [← NNRat.one_pow m]
      exact NNRat.pow_le_pow (NNRat.le_of_lt hc_gt1) m
    calc (1 : NNRat) < c := hc_gt1
      _ = c * 1 := (NNRat.mul_one c).symm
      _ ≤ c * c ^ m := NNRat.mul_le_mul (NNRat.le_refl c) h1
  have hscale : ∀ P : ProbMatrix N, InMH0 P →
      ∃ Q : ProbMatrix N, InS Q ∧ c ^ n * likelihood P x ≤ likelihood Q x := by
    intro P ⟨q, hq_pos, hq_sum, hp⟩
    -- Let D = ∑_i q_i^2 and O = ∑_{i ≠ j} q_i * q_j. Then D + O = (∑ q_i)^2 = 1.
    let D : NNRat := sumFin N (fun i => (q i) ^ 2)
    let O : NNRat := sumTable N (fun i j => if i = j then 0 else q i * q j)
    have hDO : D + O = 1 := by
      have hrow : ∀ i : Fin N,
          sumFin N (fun j => q i * q j) =
          (q i) ^ 2 + sumFin N (fun j => if i = j then 0 else q i * q j) := by
        intro i
        have hsplit : ∀ {K : Nat} (g : Fin K → NNRat) (k : Fin K),
            sumFin K g = g k + sumFin K (fun j => if k = j then 0 else g j) := by
          intro K; induction K with
          | zero => intro _ k; exact Fin.elim0 k
          | succ K ihK =>
            intro g k
            match k with
            | ⟨0, _⟩ =>
              simp only [sumFin, ↓reduceIte, NNRat.zero_add]
              rw [sumFin_congr (f := fun j : Fin K => g j.succ)
                  (g := fun j : Fin K => if (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) = j.succ then 0 else g j.succ)]
              intro j
              have hne : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) ≠ j.succ := by
                intro heq; have := congrArg Fin.val heq; simp [Fin.succ] at this
              simp only [hne, ↓reduceIte]
            | ⟨k + 1, hk⟩ =>
              simp only [sumFin]
              have hne : (⟨k + 1, hk⟩ : Fin (K + 1)) ≠ ⟨0, Nat.zero_lt_succ K⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this
              simp only [hne, ↓reduceIte]
              have hk' : k < K := Nat.lt_of_succ_lt_succ hk
              have hrec := ihK (fun j : Fin K => g j.succ) ⟨k, hk'⟩
              have hsucc_eq : (⟨k, hk'⟩ : Fin K).succ = ⟨k + 1, hk⟩ := rfl
              rw [hsucc_eq] at hrec
              have hcongr : sumFin K (fun j : Fin K => if (⟨k + 1, hk⟩ : Fin (K + 1)) = j.succ then 0 else g j.succ) =
                            sumFin K (fun j : Fin K => if (⟨k, hk'⟩ : Fin K) = j then 0 else g j.succ) := by
                apply sumFin_congr; intro j
                have hiff : (⟨k + 1, hk⟩ : Fin (K + 1)) = j.succ ↔ (⟨k, hk'⟩ : Fin K) = j := by
                  constructor
                  · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this
                  · intro heq; apply Fin.ext; have := congrArg Fin.val heq; dsimp only at this; simp [Fin.succ, this]
                by_cases hj : (⟨k, hk'⟩ : Fin K) = j
                · have hs := hiff.mpr hj; simp only [hs, hj, ↓reduceIte]
                · have hs : (⟨k + 1, hk⟩ : Fin (K + 1)) ≠ j.succ := fun h => hj (hiff.mp h); simp only [hs, hj, ↓reduceIte]
              rw [hcongr, hrec]
              ac_rfl
        have h := hsplit (fun j => q i * q j) i
        have hsq : q i * q i = (q i) ^ 2 := by
          change q i * q i = q i * (q i * 1); rw [NNRat.mul_one]
        rw [hsq] at h
        exact h
      have htot_q : sumTable N (fun i j => q i * q j) = 1 := by
        unfold sumTable
        have h1 : ∀ i, sumFin N (fun j => q i * q j) = q i * sumFin N q := fun i => sumFin_mul_left (q i) q
        rw [sumFin_congr h1, hq_sum, sumFin_congr (fun i => NNRat.mul_one (q i)), hq_sum]
      unfold D O sumTable at *
      rw [← sumFin_add, ← sumFin_congr hrow]
      exact htot_q
    -- By Cauchy-Schwarz: 1 = (∑ q_i)^2 ≤ N * D
    have hND : (1 : NNRat) ≤ NNRat.ofNat N * D := by
      have hcs := cauchy_schwarz_fin q
      rw [hq_sum, NNRat.one_pow] at hcs
      exact hcs
    -- Also O > 0 (since N ≥ 2 and q_0 * q_1 > 0)
    have hO_pos : (0 : NNRat) < O := by
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hterm : q i0 * q i1 ≤ O := by
        calc q i0 * q i1 = (if i0 = i1 then 0 else q i0 * q i1) := by simp only [hne, ↓reduceIte]
          _ ≤ sumFin N (fun j => if i0 = j then 0 else q i0 * q j) := sumFin_ge_elem _ i1
          _ ≤ O := sumFin_ge_elem _ i0
      exact NNRat.lt_of_lt_of_le (NNRat.mul_pos (hq_pos i0) (hq_pos i1)) hterm
    -- And O ≤ (N - 1) / N, i.e., N * O ≤ N - 1:
    -- Since N * D + N * O = N and 1 ≤ N * D, we have N * O + 1 ≤ N, so N * O ≤ N - 1!
    -- Even better: show c * O ≤ (2N - 1) / (2N)!
    let eps_rem : NNRat := NNRat.frac (2 * N - 1) (2 * N) h2N_pos
    have hcO : c * O ≤ eps_rem := by
      -- Since 1 ≤ N * D, we have (2N - 2) * 1 + 2 * N * O = 2N - 2 + 2NO ≤ 2N * D + 2N * O - 2 + ...
      -- Wait: multiply by 2N * (2N - 2):
      -- We want `(2N - 1)/(2N - 2) * O ≤ (2N - 1)/(2N)`, i.e. `O * (2N) ≤ 2N - 2`, i.e. `N * O ≤ N - 1`!
      have hNO : NNRat.ofNat N * O ≤ NNRat.ofNat (N - 1) := by
        -- From 1 ≤ N * D and D + O = 1:
        -- 1 + N * O ≤ N * D + N * O = N * (D + O) = N = 1 + (N - 1)
        have h1 : (1 : NNRat) + NNRat.ofNat N * O ≤ NNRat.ofNat N := by
          calc (1 : NNRat) + NNRat.ofNat N * O
              ≤ NNRat.ofNat N * D + NNRat.ofNat N * O :=
                NNRat.add_le_add hND (NNRat.le_refl _)
            _ = NNRat.ofNat N * (D + O) := (NNRat.mul_add _ _ _).symm
            _ = NNRat.ofNat N * 1 := by rw [hDO]
            _ = NNRat.ofNat N := NNRat.mul_one _
        have hNsplit : NNRat.ofNat N = (1 : NNRat) + NNRat.ofNat (N - 1) := by
          have h1N : N = 1 + (N - 1) := by omega
          calc NNRat.ofNat N = NNRat.ofNat (1 + (N - 1)) := by rw [← h1N]
            _ = (1 : NNRat) + NNRat.ofNat (N - 1) := NNRat.ofNat_add 1 (N - 1)
        have h1' : (1 : NNRat) + NNRat.ofNat N * O ≤ (1 : NNRat) + NNRat.ofNat (N - 1) :=
          hNsplit ▸ h1
        rcases NNRat.le_total (NNRat.ofNat N * O) (NNRat.ofNat (N - 1)) with hle | hge
        · exact hle
        · by_cases heq : NNRat.ofNat N * O = NNRat.ofNat (N - 1)
          · rw [heq]; exact NNRat.le_refl _
          · exfalso
            have hlt : NNRat.ofNat (N - 1) < NNRat.ofNat N * O := ⟨hge, fun h => heq h.symm⟩
            exact NNRat.not_le_of_lt (NNRat.add_lt_add_left hlt 1) h1'
      -- Now multiply `N * O ≤ N - 1` by `2 * (2N - 1)` and divide!
      have hmul : NNRat.ofNat (2 * N) * (c * O) ≤ NNRat.ofNat (2 * N) * eps_rem := by
        have hl : NNRat.ofNat (2 * N) * (c * O) =
                  (NNRat.ofNat 2 * c) * (NNRat.ofNat N * O) := by
          rw [NNRat.ofNat_mul]; ac_rfl
        have hr : (NNRat.ofNat 2 * c) * NNRat.ofNat (N - 1) = NNRat.ofNat (2 * N) * eps_rem := by
          change NNRat.mk (RawQ.mul (RawQ.mul ⟨2, 1, _⟩ ⟨2 * N - 1, 2 * N - 2, h2N2_pos⟩) ⟨N - 1, 1, _⟩) =
                 NNRat.mk (RawQ.mul ⟨2 * N, 1, _⟩ ⟨2 * N - 1, 2 * N, h2N_pos⟩)
          apply NNRat.sound
          unfold RawQ.equiv RawQ.mul
          dsimp only
          have h2nm : 2 * (N - 1) = 2 * N - 2 := by omega
          calc 2 * (2 * N - 1) * (N - 1) * (1 * (2 * N))
              = (2 * (N - 1)) * (2 * N - 1) * (2 * N) := by ac_rfl
            _ = (2 * N - 2) * (2 * N - 1) * (2 * N) := by rw [h2nm]
            _ = 2 * N * (2 * N - 1) * (1 * (2 * N - 2) * 1) := by simp; ac_rfl
        rw [hl, ← hr]
        exact NNRat.mul_le_mul (NNRat.le_refl _) hNO
      have h2N_rat_pos : (0 : NNRat) < NNRat.ofNat (2 * N) := NNRat.ofNat_pos h2N_pos
      have hcancel := NNRat.mul_le_mul (NNRat.le_refl (NNRat.inv (NNRat.ofNat (2 * N)) h2N_rat_pos)) hmul
      rw [← NNRat.mul_assoc, NNRat.inv_mul, NNRat.one_mul, ← NNRat.mul_assoc, NNRat.inv_mul, NNRat.one_mul] at hcancel
      exact hcancel
    -- Now define `scale = eps_rem * inv O`, which satisfies `c ≤ scale` and `scale * O = eps_rem`!
    let scale := eps_rem * NNRat.inv O hO_pos
    have hscale_pos : (0 : NNRat) < scale :=
      NNRat.mul_pos (by
        change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨2 * N - 1, 2 * N, h2N_pos⟩
        rw [NNRat.mk_lt_iff]; dsimp only; omega) (NNRat.inv_pos O hO_pos)
    have hc_le_scale : c ≤ scale := by
      have h1 := NNRat.mul_le_mul hcO (NNRat.le_refl (NNRat.inv O hO_pos))
      rw [NNRat.mul_assoc, NNRat.mul_inv, NNRat.mul_one] at h1
      exact h1
    -- Construct Q ∈ InS: Q_ii = 1 / (2 N^2), Q_ij = scale * q_i * q_j (i ≠ j)
    let Q : ProbMatrix N := {
      p := fun i j => if i = j then NNRat.frac 1 (2 * N * N) h2NN_pos else scale * (q i * q j)
      pos := by
        intro i j
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, 2 * N * N, h2NN_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
        · simp only [hij, ↓reduceIte]
          exact NNRat.mul_pos hscale_pos (NNRat.mul_pos (hq_pos i) (hq_pos j))
      sum_one := by
        -- Split each row into diagonal `1/(2N^2)` + off-diagonal `scale * (if i=j then 0 else q_i q_j)`
        have hrow : ∀ i : Fin N,
            sumFin N (fun j => if i = j then NNRat.frac 1 (2 * N * N) h2NN_pos else scale * (q i * q j)) =
            NNRat.frac 1 (2 * N * N) h2NN_pos +
            scale * sumFin N (fun j => if i = j then 0 else q i * q j) := by
          intro i
          have hterm : ∀ j : Fin N,
              (if i = j then NNRat.frac 1 (2 * N * N) h2NN_pos else scale * (q i * q j)) =
              (if j = i then NNRat.frac 1 (2 * N * N) h2NN_pos else 0) +
              scale * (if i = j then 0 else q i * q j) := by
            intro j
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte, NNRat.mul_zero, NNRat.add_zero]
            · have hji : j ≠ i := fun h => hij h.symm
              simp only [hij, hji, ↓reduceIte, NNRat.zero_add]
          rw [sumFin_congr hterm, sumFin_add, sumFin_single i, sumFin_mul_left]
        unfold sumTable
        rw [sumFin_congr hrow, sumFin_add, sumFin_const, sumFin_mul_left]
        change NNRat.ofNat N * NNRat.frac 1 (2 * N * N) h2NN_pos + scale * O = 1
        have hscO : scale * O = eps_rem := by
          change (eps_rem * NNRat.inv O hO_pos) * O = eps_rem
          rw [NNRat.mul_assoc, NNRat.inv_mul, NNRat.mul_one]
        rw [hscO]
        change NNRat.mk (RawQ.add (RawQ.mul ⟨N, 1, _⟩ ⟨1, 2 * N * N, h2NN_pos⟩)
                                  ⟨2 * N - 1, 2 * N, h2N_pos⟩) = NNRat.mk ⟨1, 1, _⟩
        apply NNRat.sound
        unfold RawQ.equiv RawQ.add RawQ.mul
        dsimp only
        have h1 : N * 1 * (2 * N) + (2 * N - 1) * (1 * (2 * N * N)) =
                  (1 + (2 * N - 1)) * (2 * N * N) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_one]
          congr 1; ac_rfl
        have h2 : 1 + (2 * N - 1) = 2 * N := by omega
        rw [h1, h2]
        simp; ac_rfl
    }
    have hQ_inS : InS Q := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := fun h => hij h.symm
        simp only [Q, hij, hji, ↓reduceIte, NNRat.mul_comm (q i) (q j)]
    refine ⟨Q, hQ_inS, ?_⟩
    -- Compare likelihoods cell by cell: since x i i = 0, every cell has c^(x i j) * (P_ij)^(x i j) ≤ (Q_ij)^(x i j)!
    have hcell : ∀ i j : Fin N,
        c ^ (x i j) * (P.p i j) ^ (x i j) ≤ (Q.p i j) ^ (x i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [hxii i]
        change (1 : NNRat) * 1 ≤ 1
        rw [NNRat.one_mul]; exact NNRat.le_refl 1
      · simp only [Q, hij, ↓reduceIte, hp i j]
        rw [← NNRat.mul_pow]
        exact NNRat.pow_le_pow (NNRat.mul_le_mul hc_le_scale (NNRat.le_refl _)) (x i j)
    unfold likelihood prodTable
    have hprod : prodFin N (fun i => prodFin N (fun j => c ^ (x i j) * (P.p i j) ^ (x i j))) ≤
                 prodFin N (fun i => prodFin N (fun j => (Q.p i j) ^ (x i j))) := by
      apply prodFin_le_prodFin; intro i
      apply prodFin_le_prodFin; intro j
      exact hcell i j
    have hsplit : prodFin N (fun i => prodFin N (fun j => c ^ (x i j) * (P.p i j) ^ (x i j))) =
                  c ^ n * prodFin N (fun i => prodFin N (fun j => (P.p i j) ^ (x i j))) := by
      have hrow : ∀ i, prodFin N (fun j => c ^ (x i j) * (P.p i j) ^ (x i j)) =
                       c ^ (sumNatFin N (fun j => x i j)) * prodFin N (fun j => (P.p i j) ^ (x i j)) := by
        intro i; rw [prodFin_mul, prodFin_pow_const]
      rw [prodFin_congr hrow, prodFin_mul, prodFin_pow_const]
      change c ^ (tableTotal N x) * _ = _
      rw [htot]
    rw [hsplit] at hprod
    exact hprod
  -- Now use CutDiv_not_mem_of_scale_upper at r = inv (c^n) < 1!
  let r0 := NNRat.inv (c ^ n) (NNRat.pow_pos hc_pos n)
  have hr0_lt1 : r0 < 1 := by
    have h1 := NNRat.mul_lt_mul_of_pos_left hcn_gt1 (NNRat.inv_pos (c ^ n) (NNRat.pow_pos hc_pos n))
    rw [NNRat.mul_one, NNRat.inv_mul] at h1
    exact h1
  have hnot : ¬ LR_MH0starstar x r0 :=
    CutDiv_not_mem_of_scale_upper (NNRat.pow_pos hc_pos n) hscale
      (by rw [NNRat.inv_mul]; exact NNRat.le_refl 1)
  intro heq
  rw [heq] at hnot
  exact hnot hr0_lt1

/-! ### Explicit Witness Tables: `table11`, `table12`, and `tableCyc` -/

/-- Table with `x_{0,0} = n` and all other entries `0`. -/
def table11 {N : Nat} (hN : 0 < N) (n : Nat) : Table N :=
  fun i j => if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then n else 0

/-- Table with `x_{0,1} = n` and all other entries `0` (for `N ≥ 2`). -/
def table12 {N : Nat} (hN : 2 ≤ N) (n : Nat) : Table N :=
  fun i j => if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then n else 0

/-- Cyclic 3-cycle table with `x_{0,1} = x_{1,2} = x_{2,0} = 1`, `x_{0,0} = n - 3`, others `0` (for `N ≥ 3, n ≥ 3`). -/
def tableCyc {N : Nat} (hN : 3 ≤ N) (n : Nat) : Table N :=
  fun i j =>
    if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then 1
    else if i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩ then 1
    else if i = ⟨2, by omega⟩ ∧ j = ⟨0, by omega⟩ then 1
    else if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then n - 3
    else 0

theorem likelihood_table11 {N : Nat} (hN : 0 < N) (n : Nat) (P : ProbMatrix N) :
    likelihood P (table11 hN n) = (P.p ⟨0, hN⟩ ⟨0, hN⟩) ^ n := by
  unfold likelihood prodTable table11
  let i0 : Fin N := ⟨0, hN⟩
  have hrow : ∀ i : Fin N,
      prodFin N (fun j => (P.p i j) ^ (if i = i0 ∧ j = i0 then n else 0)) =
      if i = i0 then (P.p i0 i0) ^ n else 1 := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have hcongr : ∀ j : Fin N,
          (P.p i0 j) ^ (if i0 = i0 ∧ j = i0 then n else 0) =
          if j = i0 then (P.p i0 i0) ^ n else 1 := by
        intro j
        by_cases hj : j = i0
        · subst hj; simp only [and_self, ↓reduceIte]
        · simp only [hj, and_false, ↓reduceIte]; rfl
      rw [prodFin_congr hcongr, prodFin_single i0]
      simp only [↓reduceIte]
    · have hcongr : ∀ j : Fin N,
          (P.p i j) ^ (if i = i0 ∧ j = i0 then n else 0) = (1 : NNRat) ^ 0 := by
        intro j; simp only [hi, false_and, ↓reduceIte]; rfl
      rw [prodFin_congr hcongr, prodFin_pow_const, NNRat.one_pow]
      simp only [hi, ↓reduceIte]
  rw [prodFin_congr hrow, prodFin_single i0]

theorem likelihood_table12 {N : Nat} (hN : 2 ≤ N) (n : Nat) (P : ProbMatrix N) :
    likelihood P (table12 hN n) = (P.p ⟨0, by omega⟩ ⟨1, by omega⟩) ^ n := by
  unfold likelihood prodTable table12
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hrow : ∀ i : Fin N,
      prodFin N (fun j => (P.p i j) ^ (if i = i0 ∧ j = i1 then n else 0)) =
      if i = i0 then (P.p i0 i1) ^ n else 1 := by
    intro i
    by_cases hi : i = i0
    · subst hi
      have hcongr : ∀ j : Fin N,
          (P.p i0 j) ^ (if i0 = i0 ∧ j = i1 then n else 0) =
          if j = i1 then (P.p i0 i1) ^ n else 1 := by
        intro j
        by_cases hj : j = i1
        · subst hj; simp only [and_self, ↓reduceIte]
        · simp only [hj, and_false, ↓reduceIte]; rfl
      rw [prodFin_congr hcongr, prodFin_single i1]
      simp only [↓reduceIte]
    · have hcongr : ∀ j : Fin N,
          (P.p i j) ^ (if i = i0 ∧ j = i1 then n else 0) = (1 : NNRat) ^ 0 := by
        intro j; simp only [hi, false_and, ↓reduceIte]; rfl
      rw [prodFin_congr hcongr, prodFin_pow_const, NNRat.one_pow]
      simp only [hi, ↓reduceIte]
  rw [prodFin_congr hrow, prodFin_single i0]

theorem likelihood_tableCyc {N : Nat} (hN : 3 ≤ N) (n : Nat) (P : ProbMatrix N) :
    likelihood P (tableCyc hN n) =
    (P.p ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (n - 3) *
    (P.p ⟨0, by omega⟩ ⟨1, by omega⟩ * P.p ⟨1, by omega⟩ ⟨2, by omega⟩ * P.p ⟨2, by omega⟩ ⟨0, by omega⟩) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  have h10 : i1 ≠ i0 := fun h => h01 h.symm
  have h20 : i2 ≠ i0 := fun h => h02 h.symm
  have h21 : i2 ≠ i1 := fun h => h12 h.symm
  -- Helper: product of a function that is 1 except at 2 distinct points
  have hprod2 : ∀ (f : Fin N → NNRat) (a b : Fin N), a ≠ b →
      (∀ j, j ≠ a → j ≠ b → f j = 1) → prodFin N f = f a * f b := by
    intro f a b hab hrest
    have hsplit : ∀ j : Fin N, f j = (if j = a then f a else 1) * (if j = b then f b else 1) := by
      intro j
      by_cases hja : j = a
      · subst hja; simp only [hab, ↓reduceIte, NNRat.mul_one]
      · by_cases hjb : j = b
        · subst hjb; simp only [hja, ↓reduceIte, NNRat.one_mul]
        · simp only [hja, hjb, ↓reduceIte, NNRat.one_mul]; exact hrest j hja hjb
    rw [prodFin_congr hsplit, prodFin_mul, prodFin_single a, prodFin_single b]
  have hprod3 : ∀ (f : Fin N → NNRat) (a b c : Fin N), a ≠ b → a ≠ c → b ≠ c →
      (∀ j, j ≠ a → j ≠ b → j ≠ c → f j = 1) → prodFin N f = f a * f b * f c := by
    intro f a b c hab hac hbc hrest
    have hsplit : ∀ j : Fin N,
        f j = ((if j = a then f a else 1) * (if j = b then f b else 1)) * (if j = c then f c else 1) := by
      intro j
      by_cases hja : j = a
      · subst hja; simp only [hab, hac, ↓reduceIte, NNRat.mul_one]
      · by_cases hjb : j = b
        · subst hjb; simp only [hja, hbc, ↓reduceIte, NNRat.one_mul, NNRat.mul_one]
        · by_cases hjc : j = c
          · subst hjc; simp only [hja, hjb, ↓reduceIte, NNRat.one_mul]
          · simp only [hja, hjb, hjc, ↓reduceIte, NNRat.one_mul]; exact hrest j hja hjb hjc
    rw [prodFin_congr hsplit, prodFin_mul, prodFin_mul, prodFin_single a, prodFin_single b, prodFin_single c]
  unfold likelihood prodTable tableCyc
  have hpow1 : ∀ x : NNRat, x ^ 1 = x := fun x => NNRat.mul_one x
  have hrow0 : prodFin N (fun j => (P.p i0 j) ^ (
      if i0 = i0 ∧ j = i1 then 1 else if i0 = i1 ∧ j = i2 then 1
      else if i0 = i2 ∧ j = i0 then 1 else if i0 = i0 ∧ j = i0 then n - 3 else 0)) =
      (P.p i0 i0) ^ (n - 3) * P.p i0 i1 := by
    rw [hprod2 _ i0 i1 h01]
    · simp only [h01, h02, and_self, false_and, true_and, ↓reduceIte, hpow1]
    · intro j hj0 hj1; simp only [hj0, hj1, h01, h02, false_and, and_false, ↓reduceIte]; rfl
  have hrow1 : prodFin N (fun j => (P.p i1 j) ^ (
      if i1 = i0 ∧ j = i1 then 1 else if i1 = i1 ∧ j = i2 then 1
      else if i1 = i2 ∧ j = i0 then 1 else if i1 = i0 ∧ j = i0 then n - 3 else 0)) =
      P.p i1 i2 := by
    have hc : ∀ j : Fin N, (P.p i1 j) ^ (
        if i1 = i0 ∧ j = i1 then 1 else if i1 = i1 ∧ j = i2 then 1
        else if i1 = i2 ∧ j = i0 then 1 else if i1 = i0 ∧ j = i0 then n - 3 else 0) =
        if j = i2 then P.p i1 i2 else 1 := by
      intro j
      by_cases hj : j = i2
      · subst hj; simp only [h10, false_and, and_self, ↓reduceIte, hpow1]
      · simp only [h10, h12, hj, false_and, and_false, ↓reduceIte]; rfl
    rw [prodFin_congr hc, prodFin_single i2]
  have hrow2 : prodFin N (fun j => (P.p i2 j) ^ (
      if i2 = i0 ∧ j = i1 then 1 else if i2 = i1 ∧ j = i2 then 1
      else if i2 = i2 ∧ j = i0 then 1 else if i2 = i0 ∧ j = i0 then n - 3 else 0)) =
      P.p i2 i0 := by
    have hc : ∀ j : Fin N, (P.p i2 j) ^ (
        if i2 = i0 ∧ j = i1 then 1 else if i2 = i1 ∧ j = i2 then 1
        else if i2 = i2 ∧ j = i0 then 1 else if i2 = i0 ∧ j = i0 then n - 3 else 0) =
        if j = i0 then P.p i2 i0 else 1 := by
      intro j
      by_cases hj : j = i0
      · subst hj; simp only [h20, h21, false_and, and_self, ↓reduceIte, hpow1]
      · simp only [h20, h21, hj, false_and, and_false, ↓reduceIte]; rfl
    rw [prodFin_congr hc, prodFin_single i0]
  rw [hprod3 _ i0 i1 i2 h01 h02 h12]
  · rw [hrow0, hrow1, hrow2]; ac_rfl
  · intro i hi0 hi1 hi2
    have hc : ∀ j : Fin N, (P.p i j) ^ (
        if i = i0 ∧ j = i1 then 1 else if i = i1 ∧ j = i2 then 1
        else if i = i2 ∧ j = i0 then 1 else if i = i0 ∧ j = i0 then n - 3 else 0) = (1 : NNRat) ^ 0 := by
      intro j; simp only [hi0, hi1, hi2, false_and, ↓reduceIte]; rfl
    rw [prodFin_congr hc, prodFin_pow_const, NNRat.one_pow]

/-- Helper: construct an `InMH0` probability matrix with `q_0 = 1 - (N-1)*eps`, `q_i = eps` (`i ≥ 1`),
    given `eps = 1 / D` with `D ≥ N`. -/
def concentratedMH0 {N : Nat} (hN : 0 < N) (D : Nat) (hD : N ≤ D) : ProbMatrix N :=
  let hD_pos : 0 < D := by omega
  let q : Fin N → NNRat := fun i =>
    if i = ⟨0, hN⟩ then NNRat.frac (D - (N - 1)) D hD_pos
    else NNRat.frac 1 D hD_pos
  { p := fun i j => q i * q j
    pos := by
      have hq_pos : ∀ i, (0 : NNRat) < q i := by
        intro i; dsimp only [q]
        by_cases hi : i = ⟨0, hN⟩
        · simp only [hi, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨D - (N - 1), D, hD_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
        · simp only [hi, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, D, hD_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
      intro i j; exact NNRat.mul_pos (hq_pos i) (hq_pos j)
    sum_one := by
      have hq_sum : sumFin N q = 1 := by
        -- Split q i = (if i = 0 then (D - N)/D else 0) + 1/D
        have hterm : ∀ i : Fin N,
            q i = (if i = ⟨0, hN⟩ then NNRat.frac (D - N) D hD_pos else 0) +
                  NNRat.frac 1 D hD_pos := by
          intro i; dsimp only [q]
          by_cases hi : i = ⟨0, hN⟩
          · simp only [hi, ↓reduceIte]
            change NNRat.mk ⟨D - (N - 1), D, hD_pos⟩ =
                   NNRat.mk (RawQ.add ⟨D - N, D, hD_pos⟩ ⟨1, D, hD_pos⟩)
            apply NNRat.sound; unfold RawQ.equiv RawQ.add; dsimp only
            have h1 : (D - N) * D + 1 * D = (D - (N - 1)) * D := by
              rw [← Nat.add_mul]; congr 1; omega
            rw [h1]; ac_rfl
          · simp only [hi, ↓reduceIte, NNRat.zero_add]
        rw [sumFin_congr hterm, sumFin_add, sumFin_single ⟨0, hN⟩, sumFin_const]
        change NNRat.mk (RawQ.add ⟨D - N, D, hD_pos⟩ (RawQ.mul ⟨N, 1, _⟩ ⟨1, D, hD_pos⟩)) =
               NNRat.mk ⟨1, 1, _⟩
        apply NNRat.sound; unfold RawQ.equiv RawQ.add RawQ.mul; dsimp only
        have h1 : (D - N) * (1 * D) + N * 1 * D = D * D := by
          rw [Nat.one_mul, Nat.mul_one, ← Nat.add_mul]; congr 1; omega
        rw [h1]; simp
      unfold sumTable
      have hrow : ∀ i, sumFin N (fun j => q i * q j) = q i * sumFin N q :=
        fun i => sumFin_mul_left (q i) q
      rw [sumFin_congr hrow, hq_sum, sumFin_congr (fun i => NNRat.mul_one (q i)), hq_sum]
  }

theorem concentratedMH0_inMH0 {N : Nat} (hN : 0 < N) (D : Nat) (hD : N ≤ D) :
    InMH0 (concentratedMH0 hN D hD) := by
  have hD_pos : 0 < D := by omega
  let q : Fin N → NNRat := fun i =>
    if i = ⟨0, hN⟩ then NNRat.frac (D - (N - 1)) D hD_pos
    else NNRat.frac 1 D hD_pos
  refine ⟨q, ?_, ?_, fun _ _ => rfl⟩
  · intro i; dsimp only [q]
    by_cases hi : i = ⟨0, hN⟩
    · simp only [hi, ↓reduceIte]
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨D - (N - 1), D, hD_pos⟩
      rw [NNRat.mk_lt_iff]; dsimp only; omega
    · simp only [hi, ↓reduceIte]
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, D, hD_pos⟩
      rw [NNRat.mk_lt_iff]; dsimp only; omega
  · have hterm : ∀ i : Fin N,
        q i = (if i = ⟨0, hN⟩ then NNRat.frac (D - N) D hD_pos else 0) +
              NNRat.frac 1 D hD_pos := by
      intro i; dsimp only [q]
      by_cases hi : i = ⟨0, hN⟩
      · simp only [hi, ↓reduceIte]
        change NNRat.mk ⟨D - (N - 1), D, hD_pos⟩ =
               NNRat.mk (RawQ.add ⟨D - N, D, hD_pos⟩ ⟨1, D, hD_pos⟩)
        apply NNRat.sound; unfold RawQ.equiv RawQ.add; dsimp only
        have h1 : (D - N) * D + 1 * D = (D - (N - 1)) * D := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [h1]; ac_rfl
      · simp only [hi, ↓reduceIte, NNRat.zero_add]
    rw [sumFin_congr hterm, sumFin_add, sumFin_single ⟨0, hN⟩, sumFin_const]
    change NNRat.mk (RawQ.add ⟨D - N, D, hD_pos⟩ (RawQ.mul ⟨N, 1, _⟩ ⟨1, D, hD_pos⟩)) =
           NNRat.mk ⟨1, 1, _⟩
    apply NNRat.sound; unfold RawQ.equiv RawQ.add RawQ.mul; dsimp only
    have h1 : (D - N) * (1 * D) + N * 1 * D = D * D := by
      rw [Nat.one_mul, Nat.mul_one, ← Nat.add_mul]; congr 1; omega
    rw [h1]; simp

/-- Lemma 3: For `table11`, all three likelihood ratios equal `ratCut 1`. -/
theorem table11_SupCut_eq_one {N : Nat} (hN : 0 < N) (n : Nat)
    (M : ProbMatrix N → Prop) (hM : ∀ P, InMH0 P → M P) :
    SupCut M (table11 hN n) = ratCut 1 := by
  funext r
  apply propext
  constructor
  · rintro ⟨P, _, hlt⟩
    exact NNRat.lt_of_lt_of_le hlt (likelihood_le_one P _)
  · intro hr1
    -- Pick D large enough so that ((D - (N - 1)) / D)^(2n) > r!
    induction r using Quotient.ind with | _ a =>
    change NNRat.mk a < NNRat.mk ⟨1, 1, _⟩ at hr1
    rw [NNRat.mk_lt_iff] at hr1
    dsimp only at hr1
    have ha_lt : a.num < a.den := by omega
    let D := 2 * n * N * a.den + N + 1
    have hD : N ≤ D := by omega
    have hD_pos : 0 < D := by omega
    let P := concentratedMH0 hN D hD
    refine ⟨P, hM P (concentratedMH0_inMH0 hN D hD), ?_⟩
    rw [likelihood_table11]
    -- P.p 0 0 = ((D - (N - 1))/D)^2, so L(P; table11) = ((D - (N - 1))/D)^(2n).
    let base : NNRat := NNRat.frac (D - (N - 1)) D hD_pos
    let rem : NNRat := NNRat.frac (N - 1) D hD_pos
    have hsum1 : base + rem = 1 := by
      change NNRat.mk (RawQ.add ⟨D - (N - 1), D, hD_pos⟩ ⟨N - 1, D, hD_pos⟩) = NNRat.mk ⟨1, 1, _⟩
      apply NNRat.sound; unfold RawQ.equiv RawQ.add; dsimp only
      have h1 : (D - (N - 1)) * D + (N - 1) * D = D * D := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [h1]; simp
    have hbern := NNRat.bernoulli_sum hsum1 (2 * n)
    -- Show P.p 0 0 ^ n = base ^ (2 * n)
    have hpow_eq : (P.p ⟨0, hN⟩ ⟨0, hN⟩) ^ n = base ^ (2 * n) := by
      have hp00 : P.p ⟨0, hN⟩ ⟨0, hN⟩ = base * base := by
        simp only [P, concentratedMH0, ↓reduceIte]; rfl
      rw [hp00, NNRat.mul_pow, ← NNRat.pow_add]
      congr 1; omega
    rw [hpow_eq]
    -- Show a + 2n * rem < 1, which combined with 1 ≤ base^(2n) + 2n * rem gives a < base^(2n)!
    have hlt_one : NNRat.mk a + NNRat.ofNat (2 * n) * rem < 1 := by
      change NNRat.mk (RawQ.add a (RawQ.mul ⟨2 * n, 1, _⟩ ⟨N - 1, D, hD_pos⟩)) < NNRat.mk ⟨1, 1, _⟩
      rw [NNRat.mk_lt_iff]; unfold RawQ.add RawQ.mul; dsimp only
      have h1 : a.num * (1 * D) + 2 * n * (N - 1) * a.den < 1 * (a.den * (1 * D)) := by
        rw [Nat.one_mul, Nat.one_mul]
        have hgap : a.num + 1 ≤ a.den := by omega
        have hmul1 : a.num * D + D ≤ a.den * D := by
          have : (a.num + 1) * D ≤ a.den * D := Nat.mul_le_mul_right D hgap
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        have hrem_lt : 2 * n * (N - 1) * a.den < D := by
          have hle : 2 * n * (N - 1) * a.den ≤ 2 * n * N * a.den :=
            Nat.mul_le_mul_right a.den (Nat.mul_le_mul_left (2 * n) (by omega))
          omega
        omega
      omega
    -- If base^(2n) ≤ a then 1 ≤ base^(2n) + 2n*rem ≤ a + 2n*rem < 1, contradiction!
    apply NNRat.lt_of_not_le
    intro hle
    have hle1 : (1 : NNRat) ≤ NNRat.mk a + NNRat.ofNat (2 * n) * rem :=
      NNRat.le_trans hbern (NNRat.add_le_add hle (NNRat.le_refl _))
    exact NNRat.not_le_of_lt hlt_one hle1

theorem table11_LR_values {N : Nat} (hN : 0 < N) (n : Nat) :
    LR_QS (table11 hN n) = ratCut 1 ∧
    LR_Sstar (table11 hN n) = ratCut 1 ∧
    LR_MH0starstar (table11 hN n) = ratCut 1 := by
  have hCut1 : CutDiv (ratCut 1) (ratCut 1) = ratCut 1 := by
    funext r; apply propext; constructor
    · rintro ⟨a, b, ha, hb, hrba⟩
      have hb1 : (1 : NNRat) ≤ b := by
        rcases NNRat.le_total 1 b with h | h
        · exact h
        · by_cases heq : b = 1
          · rw [heq]; exact NNRat.le_refl 1
          · exact absurd ⟨h, heq⟩ hb
      have hrb : r * 1 ≤ r * b := NNRat.mul_le_mul (NNRat.le_refl r) hb1
      rw [NNRat.mul_one] at hrb
      exact NNRat.lt_trans (NNRat.lt_of_le_of_lt hrb hrba) ha
    · intro hr1
      obtain ⟨a, hra, ha1⟩ := NNRat.exists_between hr1
      refine ⟨a, 1, ha1, NNRat.lt_irrefl 1, ?_⟩
      rw [NNRat.mul_one]; exact hra
  have hO := table11_SupCut_eq_one hN n (fun _ => True) (fun _ _ => trivial)
  have hQS := table11_SupCut_eq_one hN n InQS (fun _ h => h.to_InQS)
  have hS := table11_SupCut_eq_one hN n InS (fun _ h => h.to_InS)
  have hMH := table11_SupCut_eq_one hN n InMH0 (fun _ h => h)
  refine ⟨?_, ?_, ?_⟩
  · unfold LR_QS; rw [hQS, hO, hCut1]
  · unfold LR_Sstar; rw [hS, hQS, hCut1]
  · unfold LR_MH0starstar; rw [hMH, hS, hCut1]

/-- Lemma 4: For `N ≥ 2` and `n ≥ 1`, on `table12`:
    `SupCut InQS (table12) = ratCut 1`, `SupCut InS (table12) = ratCut (inv (2^n))`,
    hence `LR_QS (table12) = ratCut 1` and `LR_Sstar (table12) = ratCut (inv (2^n))`. -/
theorem table12_LR_values {N : Nat} (hN : 2 ≤ N) (n : Nat) :
    LR_QS (table12 hN n) = ratCut 1 ∧
    LR_Sstar (table12 hN n) =
      ratCut (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos (NNRat.ofNat_pos (by decide)) n)) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
  have hinv2n_pos : (0 : NNRat) < NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n) :=
    NNRat.inv_pos _ _
  -- Step 1: SupCut InQS (table12) = ratCut 1 (and SupCut True (table12) = ratCut 1)
  have hSup_QS : SupCut InQS (table12 hN n) = ratCut 1 := by
    funext r; apply propext; constructor
    · rintro ⟨P, _, hlt⟩; exact NNRat.lt_of_lt_of_le hlt (likelihood_le_one P _)
    · intro hr1
      -- Construct P ∈ InQS (in fact independent: p_ij = u_i * v_j) with u_0 = (D - (N-1))/D, v_1 = (D - (N-1))/D!
      induction r using Quotient.ind with | _ a =>
      change NNRat.mk a < NNRat.mk ⟨1, 1, _⟩ at hr1
      rw [NNRat.mk_lt_iff] at hr1; dsimp only at hr1
      let D := 2 * n * N * a.den + N + 1
      have hD_pos : 0 < D := by omega
      let u : Fin N → NNRat := fun i =>
        if i = i0 then NNRat.frac (D - (N - 1)) D hD_pos else NNRat.frac 1 D hD_pos
      let v : Fin N → NNRat := fun j =>
        if j = i1 then NNRat.frac (D - (N - 1)) D hD_pos else NNRat.frac 1 D hD_pos
      have hu_pos : ∀ i, (0 : NNRat) < u i := by
        intro i; dsimp only [u]; by_cases hi : i = i0
        · simp only [hi, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨D - (N - 1), D, hD_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
        · simp only [hi, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, D, hD_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
      have hv_pos : ∀ j, (0 : NNRat) < v j := by
        intro j; dsimp only [v]; by_cases hj : j = i1
        · simp only [hj, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨D - (N - 1), D, hD_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
        · simp only [hj, ↓reduceIte]
          change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, D, hD_pos⟩
          rw [NNRat.mk_lt_iff]; dsimp only; omega
      have hsum_vec : ∀ k : Fin N,
          sumFin N (fun i => if i = k then NNRat.frac (D - (N - 1)) D hD_pos else NNRat.frac 1 D hD_pos) = 1 := by
        intro k
        have hterm : ∀ i : Fin N,
            (if i = k then NNRat.frac (D - (N - 1)) D hD_pos else NNRat.frac 1 D hD_pos) =
            (if i = k then NNRat.frac (D - N) D hD_pos else 0) + NNRat.frac 1 D hD_pos := by
          intro i; by_cases hi : i = k
          · simp only [hi, ↓reduceIte]
            change NNRat.mk ⟨D - (N - 1), D, hD_pos⟩ =
                   NNRat.mk (RawQ.add ⟨D - N, D, hD_pos⟩ ⟨1, D, hD_pos⟩)
            apply NNRat.sound; unfold RawQ.equiv RawQ.add; dsimp only
            have h1 : (D - N) * D + 1 * D = (D - (N - 1)) * D := by
              rw [← Nat.add_mul]; congr 1; omega
            rw [h1]; ac_rfl
          · simp only [hi, ↓reduceIte, NNRat.zero_add]
        rw [sumFin_congr hterm, sumFin_add, sumFin_single k, sumFin_const]
        change NNRat.mk (RawQ.add ⟨D - N, D, hD_pos⟩ (RawQ.mul ⟨N, 1, _⟩ ⟨1, D, hD_pos⟩)) =
               NNRat.mk ⟨1, 1, _⟩
        apply NNRat.sound; unfold RawQ.equiv RawQ.add RawQ.mul; dsimp only
        have h1 : (D - N) * (1 * D) + N * 1 * D = D * D := by
          rw [Nat.one_mul, Nat.mul_one, ← Nat.add_mul]; congr 1; omega
        rw [h1]; simp
      let P : ProbMatrix N := {
        p := fun i j => u i * v j
        pos := fun i j => NNRat.mul_pos (hu_pos i) (hv_pos j)
        sum_one := by
          unfold sumTable
          have hrow : ∀ i, sumFin N (fun j => u i * v j) = u i * sumFin N v := fun i => sumFin_mul_left (u i) v
          rw [sumFin_congr hrow, hsum_vec i1, sumFin_congr (fun i => NNRat.mul_one (u i)), hsum_vec i0]
      }
      have hP_QS : InQS P :=
        ⟨u, v, fun _ _ => 1, hu_pos, hv_pos, fun _ _ => NNRat.ofNat_pos Nat.zero_lt_one,
         fun _ _ => rfl, fun i j => (NNRat.mul_one (u i * v j)).symm⟩
      refine ⟨P, hP_QS, ?_⟩
      rw [likelihood_table12]
      let base : NNRat := NNRat.frac (D - (N - 1)) D hD_pos
      let rem : NNRat := NNRat.frac (N - 1) D hD_pos
      have hsum1 : base + rem = 1 := by
        change NNRat.mk (RawQ.add ⟨D - (N - 1), D, hD_pos⟩ ⟨N - 1, D, hD_pos⟩) = NNRat.mk ⟨1, 1, _⟩
        apply NNRat.sound; unfold RawQ.equiv RawQ.add; dsimp only
        have h1 : (D - (N - 1)) * D + (N - 1) * D = D * D := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [h1]; simp
      have hbern := NNRat.bernoulli_sum hsum1 (2 * n)
      have hpow_eq : (P.p i0 i1) ^ n = base ^ (2 * n) := by
        have hp01 : P.p i0 i1 = base * base := by simp only [P, u, v, ↓reduceIte]; rfl
        rw [hp01, NNRat.mul_pow, ← NNRat.pow_add]
        congr 1; omega
      rw [hpow_eq]
      have hlt_one : NNRat.mk a + NNRat.ofNat (2 * n) * rem < 1 := by
        change NNRat.mk (RawQ.add a (RawQ.mul ⟨2 * n, 1, _⟩ ⟨N - 1, D, hD_pos⟩)) < NNRat.mk ⟨1, 1, _⟩
        rw [NNRat.mk_lt_iff]; unfold RawQ.add RawQ.mul; dsimp only
        have h1 : a.num * (1 * D) + 2 * n * (N - 1) * a.den < 1 * (a.den * (1 * D)) := by
          rw [Nat.one_mul, Nat.one_mul]
          have hgap : a.num + 1 ≤ a.den := by omega
          have hmul1 : a.num * D + D ≤ a.den * D := by
            have : (a.num + 1) * D ≤ a.den * D := Nat.mul_le_mul_right D hgap
            rw [Nat.add_mul, Nat.one_mul] at this
            exact this
          have hrem_lt : 2 * n * (N - 1) * a.den < D := by
            have hle : 2 * n * (N - 1) * a.den ≤ 2 * n * N * a.den :=
              Nat.mul_le_mul_right a.den (Nat.mul_le_mul_left (2 * n) (by omega))
            omega
          omega
        omega
      apply NNRat.lt_of_not_le; intro hle
      exact NNRat.not_le_of_lt hlt_one (NNRat.le_trans hbern (NNRat.add_le_add hle (NNRat.le_refl _)))
  have hSup_True : SupCut (fun _ => True) (table12 hN n) = ratCut 1 := by
    funext r; apply propext; constructor
    · rintro ⟨P, _, hlt⟩; exact NNRat.lt_of_lt_of_le hlt (likelihood_le_one P _)
    · intro hr1
      have h : SupCut InQS (table12 hN n) r := hSup_QS.symm ▸ hr1
      rcases h with ⟨P, _, hlt⟩; exact ⟨P, trivial, hlt⟩
  -- Step 2: SupCut InS (table12) = ratCut (inv (2^n))
  have hSup_S : SupCut InS (table12 hN n) =
      ratCut (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n)) := by
    funext r; apply propext; constructor
    · rintro ⟨P, hS, hlt⟩
      rw [likelihood_table12] at hlt
      -- Since P ∈ InS, P.p i0 i1 + P.p i1 i0 ≤ 1 and P.p i0 i1 = P.p i1 i0, so 2 * P.p i0 i1 ≤ 1!
      have h2p_le : (2 : NNRat) * P.p i0 i1 ≤ 1 := by
        have hrow0 : P.p i0 i1 ≤ sumFin N (fun j => P.p i0 j) := sumFin_ge_elem _ i1
        have hrow1 : P.p i1 i0 ≤ sumFin N (fun j => P.p i1 j) := sumFin_ge_elem _ i0
        have hsum2 : sumFin N (fun j => P.p i0 j) + sumFin N (fun j => P.p i1 j) ≤ sumTable N P.p := by
          unfold sumTable
          have hge2 : ∀ (f : Fin N → NNRat), f i0 + f i1 ≤ sumFin N f := by
            intro f
            have hle : ∀ i : Fin N, (if i = i0 then f i0 else 0) + (if i = i1 then f i1 else 0) ≤ f i := by
              intro i
              by_cases hi0 : i = i0
              · subst hi0; simp only [h01, ↓reduceIte, NNRat.add_zero]; exact NNRat.le_refl _
              · by_cases hi1 : i = i1
                · subst hi1; simp only [hi0, ↓reduceIte, NNRat.zero_add]; exact NNRat.le_refl _
                · simp only [hi0, hi1, ↓reduceIte, NNRat.zero_add]; exact NNRat.zero_le _
            calc f i0 + f i1
                = sumFin N (fun i => if i = i0 then f i0 else 0) +
                  sumFin N (fun i => if i = i1 then f i1 else 0) := by
                    rw [sumFin_single i0, sumFin_single i1]
              _ = sumFin N (fun i => (if i = i0 then f i0 else 0) + (if i = i1 then f i1 else 0)) :=
                    (sumFin_add _ _).symm
              _ ≤ sumFin N f := sumFin_le_sumFin hle
          exact hge2 (fun i => sumFin N (fun j => P.p i j))
        rw [P.sum_one] at hsum2
        have h2eq : (2 : NNRat) * P.p i0 i1 = P.p i0 i1 + P.p i1 i0 := by
          rw [← hS i0 i1]
          have h11 : (2 : NNRat) = (1 : NNRat) + (1 : NNRat) := by
            apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
          rw [h11, NNRat.add_mul, NNRat.one_mul]
        rw [h2eq]
        exact NNRat.le_trans (NNRat.add_le_add hrow0 hrow1) hsum2
      have hp_le : P.p i0 i1 ≤ NNRat.inv 2 h2pos := by
        have h := NNRat.mul_le_mul (NNRat.le_refl (NNRat.inv 2 h2pos)) h2p_le
        rw [← NNRat.mul_assoc, NNRat.inv_mul, NNRat.one_mul, NNRat.mul_one] at h
        exact h
      have hpow_le : (P.p i0 i1) ^ n ≤ NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n) := by
        have h1 : (2 : NNRat) ^ n * (P.p i0 i1) ^ n ≤ 1 := by
          rw [← NNRat.mul_pow]
          calc ((2 : NNRat) * P.p i0 i1) ^ n ≤ (1 : NNRat) ^ n := NNRat.pow_le_pow h2p_le n
            _ = 1 := NNRat.one_pow n
        have h2 := NNRat.mul_le_mul (NNRat.le_refl (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n))) h1
        rw [← NNRat.mul_assoc, NNRat.inv_mul, NNRat.one_mul, NNRat.mul_one] at h2
        exact h2
      exact NNRat.lt_of_lt_of_le hlt hpow_le
    · intro hr_lt
      -- Since r < inv(2^n), we have r * 2^n < 1. Pick P ∈ InQS with r * 2^n < L(P; table12),
      -- then symmetrizeProb P ∈ InS has L(P; table12) ≤ 2^n * L(P̃; table12), so r < L(P̃; table12)!
      have hr2n_lt1 : r * (2 : NNRat) ^ n < 1 := by
        have h1 := NNRat.mul_lt_mul_of_pos_right hr_lt (NNRat.pow_pos h2pos n)
        rw [NNRat.inv_mul] at h1; exact h1
      have hmemQS : SupCut InQS (table12 hN n) (r * (2 : NNRat) ^ n) := hSup_QS.symm ▸ hr2n_lt1
      rcases hmemQS with ⟨P, _, hltP⟩
      refine ⟨symmetrizeProb P, symmetrizeProb_inS P, ?_⟩
      have hsym := symmetrize_likelihood_bound P (table12 hN n)
      have hoff_le : offDiagTotal N (table12 hN n) ≤ n := by
        -- tableTotal (table12) = n
        have htot : tableTotal N (table12 hN n) = n := by
          unfold tableTotal sumNatTable table12
          have hnat_single : ∀ {K : Nat} (k : Fin K) (c : Nat),
              sumNatFin K (fun i => if i = k then c else 0) = c := by
            intro K; induction K with
            | zero => intro k _; exact Fin.elim0 k
            | succ K ihK =>
              intro k c
              match k with
              | ⟨0, _⟩ =>
                simp only [sumNatFin, ↓reduceIte]
                have h0 : sumNatFin K (fun i : Fin K => if i.succ = ⟨0, Nat.zero_lt_succ K⟩ then c else 0) = 0 := by
                  have hz : ∀ {M : Nat} (f : Fin M → Nat), (∀ i, f i = 0) → sumNatFin M f = 0 := by
                    intro M; induction M with
                    | zero => intro _ _; rfl
                    | succ M ihM => intro f hf; simp only [sumNatFin]; rw [hf ⟨0, _⟩, ihM (fun i => f i.succ) (fun i => hf i.succ)]
                  apply hz; intro i
                  have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ K⟩ := by
                    intro heq; have := congrArg Fin.val heq; simp [Fin.succ] at this
                  simp only [hne, ↓reduceIte]
                rw [h0, Nat.add_zero]
              | ⟨k + 1, hk⟩ =>
                simp only [sumNatFin]
                have hne : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) ≠ ⟨k + 1, hk⟩ := by
                  intro heq; have := congrArg Fin.val heq; simp at this
                simp only [hne, ↓reduceIte, Nat.zero_add]
                have hk' : k < K := Nat.lt_of_succ_lt_succ hk
                have hc : ∀ {M : Nat} {a b : Fin M → Nat}, (∀ i, a i = b i) → sumNatFin M a = sumNatFin M b := by
                  intro M; induction M with
                  | zero => intro _ _ _; rfl
                  | succ M ihM => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihM (fun i => h i.succ)]
                rw [hc (b := fun i : Fin K => if i = ⟨k, hk'⟩ then c else 0)]
                · exact ihK ⟨k, hk'⟩ c
                · intro i
                  have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, hk'⟩ := by
                    constructor
                    · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this
                    · intro heq; apply Fin.ext; have := congrArg Fin.val heq; dsimp only at this; simp [Fin.succ, this]
                  by_cases hi : i = ⟨k, hk'⟩
                  · subst hi; simp [Fin.succ]
                  · have hs : i.succ ≠ ⟨k + 1, hk⟩ := fun h => hi (hiff.mp h)
                    simp only [hs, hi, ↓reduceIte]
          have hrow : ∀ i : Fin N,
              sumNatFin N (fun j => if i = i0 ∧ j = i1 then n else 0) = if i = i0 then n else 0 := by
            intro i
            by_cases hi : i = i0
            · subst hi; simp only [↓reduceIte]
              have hc : ∀ {M : Nat} {a b : Fin M → Nat}, (∀ j, a j = b j) → sumNatFin M a = sumNatFin M b := by
                intro M; induction M with
                | zero => intro _ _ _; rfl
                | succ M ihM => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihM (fun j => h j.succ)]
              rw [hc (b := fun j => if j = i1 then n else 0) (fun j => by simp only [true_and])]
              exact hnat_single i1 n
            · simp only [hi, ↓reduceIte]
              have hz : ∀ {M : Nat} (f : Fin M → Nat), (∀ j, f j = 0) → sumNatFin M f = 0 := by
                intro M; induction M with
                | zero => intro _ _; rfl
                | succ M ihM => intro f hf; simp only [sumNatFin]; rw [hf ⟨0, _⟩, ihM (fun j => f j.succ) (fun j => hf j.succ)]
              exact hz _ (fun j => by simp only [false_and, ↓reduceIte])
          have hc : ∀ {M : Nat} {a b : Fin M → Nat}, (∀ i, a i = b i) → sumNatFin M a = sumNatFin M b := by
            intro M; induction M with
            | zero => intro _ _ _; rfl
            | succ M ihM => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihM (fun i => h i.succ)]
          rw [hc hrow, hnat_single i0 n]
        have := tableTotal_eq_diag_add_offDiag N (table12 hN n)
        omega
      have h2le : (2 : NNRat) ^ (offDiagTotal N (table12 hN n)) ≤ (2 : NNRat) ^ n := by
        have hpow_mono : ∀ a b : Nat, a ≤ b → (2 : NNRat) ^ a ≤ (2 : NNRat) ^ b := by
          intro a b hab
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          rw [NNRat.pow_add]
          have h1 : (1 : NNRat) ≤ (2 : NNRat) ^ d := by
            rw [← NNRat.one_pow d]; apply NNRat.pow_le_pow
            change NNRat.mk ⟨1, 1, _⟩ ≤ NNRat.mk ⟨2, 1, _⟩; rw [NNRat.mk_le]; decide
          calc (2 : NNRat) ^ a = (2 : NNRat) ^ a * 1 := (NNRat.mul_one _).symm
            _ ≤ (2 : NNRat) ^ a * (2 : NNRat) ^ d := NNRat.mul_le_mul (NNRat.le_refl _) h1
        exact hpow_mono _ _ hoff_le
      have hlt2 : r * (2 : NNRat) ^ n < (2 : NNRat) ^ n * likelihood (symmetrizeProb P) (table12 hN n) :=
        NNRat.lt_of_lt_of_le hltP (NNRat.le_trans hsym (NNRat.mul_le_mul h2le (NNRat.le_refl _)))
      have hlt3 := NNRat.mul_lt_mul_of_pos_right hlt2 (NNRat.inv_pos ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n))
      rw [NNRat.mul_assoc r, NNRat.mul_inv, NNRat.mul_one] at hlt3
      have hrhs : (2 : NNRat) ^ n * likelihood (symmetrizeProb P) (table12 hN n) *
                  NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n) =
                  likelihood (symmetrizeProb P) (table12 hN n) := by
        calc (2 : NNRat) ^ n * likelihood (symmetrizeProb P) (table12 hN n) *
             NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n)
            = ((2 : NNRat) ^ n * NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n)) *
              likelihood (symmetrizeProb P) (table12 hN n) := by ac_rfl
          _ = likelihood (symmetrizeProb P) (table12 hN n) := by rw [NNRat.mul_inv, NNRat.one_mul]
      rw [hrhs] at hlt3
      exact hlt3
  -- Helper: CutDiv (ratCut c) (ratCut 1) = ratCut c
  have hCutDiv1 : ∀ c : NNRat, CutDiv (ratCut c) (ratCut 1) = ratCut c := by
    intro c; funext r; apply propext; constructor
    · rintro ⟨a, b, ha, hb, hrba⟩
      have hb1 : (1 : NNRat) ≤ b := by
        rcases NNRat.le_total 1 b with h | h
        · exact h
        · by_cases heq : b = 1
          · rw [heq]; exact NNRat.le_refl 1
          · exact absurd ⟨h, heq⟩ hb
      have hrb : r ≤ r * b := by
        calc r = r * 1 := (NNRat.mul_one r).symm
          _ ≤ r * b := NNRat.mul_le_mul (NNRat.le_refl r) hb1
      exact NNRat.lt_trans (NNRat.lt_of_le_of_lt hrb hrba) ha
    · intro hrc
      obtain ⟨a, hra, hac⟩ := NNRat.exists_between hrc
      refine ⟨a, 1, hac, NNRat.lt_irrefl 1, ?_⟩
      rw [NNRat.mul_one]; exact hra
  refine ⟨?_, ?_⟩
  · unfold LR_QS; rw [hSup_QS, hSup_True, hCutDiv1]
  · unfold LR_Sstar; rw [hSup_S, hSup_QS, hCutDiv1]

/-- Lemma 5: For `N ≥ 3` and `n ≥ 3`, `LR_QS (tableCyc hN n) ≠ ratCut 1`.
    Proof:
    (a) For every `P ∈ InQS`, Caussinus's identity `p_{01} p_{12} p_{20} = p_{10} p_{21} p_{02}`
        plus AM-GM (`4 u v ≤ (u+v)^2`) gives `L(P; tableCyc) ≤ L(symmetrizeProb P; tableCyc)`.
    (b) For every `Q ∈ InS`, perturbing `(Q_{01}, Q_{10}) ↦ (3/2 Q_{01}, 1/2 Q_{01})` (and same for
        `(1,2)` and `(2,0)`) yields `Q' ∈ Ω` with `(27/8) * L(Q; tableCyc) = L(Q'; tableCyc)`.
    Hence `LR_QS (tableCyc)` does not contain `8/27 < 1`, so `LR_QS (tableCyc) ≠ ratCut 1`! -/
theorem tableCyc_LR_QS_ne_one {N : Nat} (hN : 3 ≤ N) (n : Nat) :
    LR_QS (tableCyc hN n) ≠ ratCut 1 := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  have h10 : i1 ≠ i0 := fun h => h01 h.symm
  have h20 : i2 ≠ i0 := fun h => h02 h.symm
  have h21 : i2 ≠ i1 := fun h => h12 h.symm
  let c : NNRat := NNRat.frac 27 8 (by decide)
  have hc_pos : (0 : NNRat) < c := by
    change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨27, 8, _⟩; rw [NNRat.mk_lt_iff]; decide
  have hscale : ∀ P : ProbMatrix N, InQS P →
      ∃ R : ProbMatrix N, True ∧ c * likelihood P (tableCyc hN n) ≤ likelihood R (tableCyc hN n) := by
    intro P hQS
    let Q := symmetrizeProb P
    have hQ_inS : InS Q := symmetrizeProb_inS P
    -- Part (a): L(P; tableCyc) ≤ L(Q; tableCyc) via Caussinus + AM-GM!
    have hPQ : likelihood P (tableCyc hN n) ≤ likelihood Q (tableCyc hN n) := by
      rw [likelihood_tableCyc, likelihood_tableCyc]
      have h00 : Q.p i0 i0 = P.p i0 i0 := by
        simp only [Q, symmetrizeProb]
        let half := NNRat.frac 1 2 (by decide)
        have h2half : half + half = 1 := by
          change NNRat.mk (RawQ.add ⟨1, 2, _⟩ ⟨1, 2, _⟩) = NNRat.mk ⟨1, 1, _⟩
          apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
        calc half * (P.p i0 i0 + P.p i0 i0)
            = half * P.p i0 i0 + half * P.p i0 i0 := NNRat.mul_add _ _ _
          _ = (half + half) * P.p i0 i0 := (NNRat.add_mul _ _ _).symm
          _ = P.p i0 i0 := by rw [h2half, NNRat.one_mul]
      rw [h00]
      apply NNRat.mul_le_mul (NNRat.le_refl _)
      rw [← NNRat.sq_le_sq_iff]
      have hcyc := hQS.cyclic_prod i0 i1 i2
      have hpair_sq : ∀ i j : Fin N, P.p i j * P.p j i ≤ (Q.p i j) ^ 2 := by
        intro i j
        have h4 := NNRat.four_mul_le_sq_add (P.p i j) (P.p j i)
        let half := NNRat.frac 1 2 (by decide)
        have h4h : (4 : NNRat) * half ^ 2 = 1 := by
          change NNRat.mk (RawQ.mul ⟨4, 1, _⟩ (RawQ.mul ⟨1, 2, _⟩ (RawQ.mul ⟨1, 2, _⟩ ⟨1, 1, _⟩))) =
                 NNRat.mk ⟨1, 1, _⟩
          apply NNRat.sound; unfold RawQ.equiv RawQ.mul; decide
        calc P.p i j * P.p j i
            = (1 : NNRat) * (P.p i j * P.p j i) := (NNRat.one_mul _).symm
          _ = ((4 : NNRat) * half ^ 2) * (P.p i j * P.p j i) := by rw [h4h]
          _ = half ^ 2 * ((4 : NNRat) * P.p i j * P.p j i) := by ac_rfl
          _ ≤ half ^ 2 * (P.p i j + P.p j i) ^ 2 := NNRat.mul_le_mul (NNRat.le_refl _) h4
          _ = (half * (P.p i j + P.p j i)) ^ 2 := (NNRat.mul_pow _ _ 2).symm
          _ = (Q.p i j) ^ 2 := rfl
      have hsq_lhs : (P.p i0 i1 * P.p i1 i2 * P.p i2 i0) ^ 2 =
                     (P.p i0 i1 * P.p i1 i0) * (P.p i1 i2 * P.p i2 i1) * (P.p i2 i0 * P.p i0 i2) := by
        calc (P.p i0 i1 * P.p i1 i2 * P.p i2 i0) ^ 2
            = (P.p i0 i1 * P.p i1 i2 * P.p i2 i0) * ((P.p i0 i1 * P.p i1 i2 * P.p i2 i0) * 1) := rfl
          _ = (P.p i0 i1 * P.p i1 i2 * P.p i2 i0) * (P.p i0 i1 * P.p i1 i2 * P.p i2 i0) := by
                rw [NNRat.mul_one]
          _ = (P.p i0 i1 * P.p i1 i2 * P.p i2 i0) * (P.p i1 i0 * P.p i0 i2 * P.p i2 i1) := by
                rw [← hcyc]
          _ = (P.p i0 i1 * P.p i1 i0) * (P.p i1 i2 * P.p i2 i1) * (P.p i2 i0 * P.p i0 i2) := by ac_rfl
      have hsq_rhs : (Q.p i0 i1 * Q.p i1 i2 * Q.p i2 i0) ^ 2 =
                     (Q.p i0 i1) ^ 2 * (Q.p i1 i2) ^ 2 * (Q.p i2 i0) ^ 2 := by
        rw [NNRat.mul_pow, NNRat.mul_pow]
      rw [hsq_lhs, hsq_rhs]
      exact NNRat.mul_le_mul (NNRat.mul_le_mul (hpair_sq i0 i1) (hpair_sq i1 i2)) (hpair_sq i2 i0)
    -- Part (b): Perturb Q ∈ InS to R ∈ Ω with L(R; tableCyc) = (27/8) * L(Q; tableCyc)!
    let half := NNRat.frac 1 2 (by decide)
    let three_half := NNRat.frac 3 2 (by decide)
    have hhalf_pos : (0 : NNRat) < half := by
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, 2, _⟩; rw [NNRat.mk_lt_iff]; decide
    have h3half_pos : (0 : NNRat) < three_half := by
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨3, 2, _⟩; rw [NNRat.mk_lt_iff]; decide
    let R_p : Fin N → Fin N → NNRat := fun i j =>
      if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i0) then three_half * Q.p i j
      else if (i = i1 ∧ j = i0) ∨ (i = i2 ∧ j = i1) ∨ (i = i0 ∧ j = i2) then half * Q.p i j
      else Q.p i j
    have hR_sum : sumTable N R_p = 1 := by
      -- Compare R_p i j + R_p j i = Q.p i j + Q.p j i for all i, j!
      have hsum_pair : ∀ i j : Fin N, R_p i j + R_p j i = Q.p i j + Q.p j i := by
        intro i j
        have h31 : three_half + half = (2 : NNRat) := by
          change NNRat.mk (RawQ.add ⟨3, 2, _⟩ ⟨1, 2, _⟩) = NNRat.mk ⟨2, 1, _⟩
          apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
        have h2q : (2 : NNRat) * Q.p i j = Q.p i j + Q.p j i := by
          rw [← hQ_inS i j]
          have h11 : (2 : NNRat) = (1 : NNRat) + (1 : NNRat) := by
            apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
          rw [h11, NNRat.add_mul, NNRat.one_mul]
        dsimp only [R_p]
        by_cases hA : (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i0)
        · have hB_neg : ¬ ((j = i0 ∧ i = i1) ∨ (j = i1 ∧ i = i2) ∨ (j = i2 ∧ i = i0)) := by
            rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            intro h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            first | exact h10 h1 | exact h01 h1 | exact h12 h1 | exact h21 h1 | exact h20 h1 | exact h02 h1 |
                    exact h10 h2 | exact h01 h2 | exact h12 h2 | exact h21 h2 | exact h20 h2 | exact h02 h2
          have hB_pos : (j = i1 ∧ i = i0) ∨ (j = i2 ∧ i = i1) ∨ (j = i0 ∧ i = i2) := by
            rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          simp only [hA, hB_neg, hB_pos, ↓reduceIte]
          rw [hQ_inS j i, ← NNRat.add_mul, h31, h2q, hQ_inS j i]
        · by_cases hB : (i = i1 ∧ j = i0) ∨ (i = i2 ∧ j = i1) ∨ (i = i0 ∧ j = i2)
          · have hA_pos : (j = i0 ∧ i = i1) ∨ (j = i1 ∧ i = i2) ∨ (j = i2 ∧ i = i0) := by
              rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            simp only [hA, hB, hA_pos, ↓reduceIte]
            rw [hQ_inS j i, NNRat.add_comm, ← NNRat.add_mul, h31, h2q, hQ_inS j i]
          · have hA'_neg : ¬ ((j = i0 ∧ i = i1) ∨ (j = i1 ∧ i = i2) ∨ (j = i2 ∧ i = i0)) := by
              intro h; apply hB
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            have hB'_neg : ¬ ((j = i1 ∧ i = i0) ∨ (j = i2 ∧ i = i1) ∨ (j = i0 ∧ i = i2)) := by
              intro h; apply hA
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            simp only [hA, hB, hA'_neg, hB'_neg, ↓reduceIte]
      have h2sum : (2 : NNRat) * sumTable N R_p = (2 : NNRat) * sumTable N Q.p := by
        have h11 : (2 : NNRat) = (1 : NNRat) + (1 : NNRat) := by
          apply NNRat.sound; unfold RawQ.equiv RawQ.add; decide
        calc (2 : NNRat) * sumTable N R_p
            = sumTable N R_p + sumTable N R_p := by rw [h11, NNRat.add_mul, NNRat.one_mul]
          _ = sumTable N R_p + sumTable N (fun i j => R_p j i) := by
                unfold sumTable; rw [sumFin_swap (fun i j => R_p j i)]
          _ = sumTable N (fun i j => R_p i j + R_p j i) := by
                unfold sumTable; rw [← sumFin_add]; exact sumFin_congr (fun i => (sumFin_add _ _).symm)
          _ = sumTable N (fun i j => Q.p i j + Q.p j i) := by
                unfold sumTable; exact sumFin_congr (fun i => sumFin_congr (fun j => hsum_pair i j))
          _ = sumTable N Q.p + sumTable N (fun i j => Q.p j i) := by
                unfold sumTable; rw [sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
          _ = sumTable N Q.p + sumTable N Q.p := by
                unfold sumTable; rw [sumFin_swap (fun i j => Q.p j i)]
          _ = (2 : NNRat) * sumTable N Q.p := by rw [h11, NNRat.add_mul, NNRat.one_mul]
      rw [Q.sum_one] at h2sum
      have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
      have h := congrArg (fun t => NNRat.inv 2 h2pos * t) h2sum
      rw [← NNRat.mul_assoc, NNRat.inv_mul, NNRat.one_mul, NNRat.mul_one, NNRat.inv_mul] at h
      exact h
    let R : ProbMatrix N := {
      p := R_p
      pos := by
        intro i j
        change (0 : NNRat) <
          if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i0) then three_half * Q.p i j
          else if (i = i1 ∧ j = i0) ∨ (i = i2 ∧ j = i1) ∨ (i = i0 ∧ j = i2) then half * Q.p i j
          else Q.p i j
        split
        · exact NNRat.mul_pos h3half_pos (Q.pos i j)
        · split
          · exact NNRat.mul_pos hhalf_pos (Q.pos i j)
          · exact Q.pos i j
      sum_one := hR_sum
    }
    refine ⟨R, trivial, ?_⟩
    have hRQ : c * likelihood Q (tableCyc hN n) = likelihood R (tableCyc hN n) := by
      rw [likelihood_tableCyc, likelihood_tableCyc]
      have h00 : R.p i0 i0 = Q.p i0 i0 := by
        dsimp only [R, R_p]
        simp only [h01, h02, and_false, false_and, or_self, ↓reduceIte]
      have hR01 : R.p i0 i1 = three_half * Q.p i0 i1 := by
        dsimp only [R, R_p]; simp only [true_and, true_or, ↓reduceIte]
      have hR12 : R.p i1 i2 = three_half * Q.p i1 i2 := by
        dsimp only [R, R_p]; simp only [true_and, true_or, or_true, ↓reduceIte]
      have hR20 : R.p i2 i0 = three_half * Q.p i2 i0 := by
        dsimp only [R, R_p]; simp only [true_and, or_true, ↓reduceIte]
      have hc_eq : three_half * three_half * three_half = c := by
        change NNRat.mk (RawQ.mul (RawQ.mul ⟨3, 2, _⟩ ⟨3, 2, _⟩) ⟨3, 2, _⟩) = NNRat.mk ⟨27, 8, _⟩
        apply NNRat.sound; unfold RawQ.equiv RawQ.mul; decide
      rw [h00, hR01, hR12, hR20, ← hc_eq]
      ac_rfl
    rw [← hRQ]
    exact NNRat.mul_le_mul (NNRat.le_refl c) hPQ
  -- Conclude LR_QS (tableCyc) ≠ ratCut 1 using r0 = 8/27 < 1!
  let r0 : NNRat := NNRat.frac 8 27 (by decide)
  have hr0_lt1 : r0 < 1 := by
    change NNRat.mk ⟨8, 27, _⟩ < NNRat.mk ⟨1, 1, _⟩; rw [NNRat.mk_lt_iff]; decide
  have hr0c : (1 : NNRat) ≤ r0 * c := by
    change NNRat.mk ⟨1, 1, _⟩ ≤ NNRat.mk (RawQ.mul ⟨8, 27, _⟩ ⟨27, 8, _⟩)
    rw [NNRat.mk_le]; unfold RawQ.mul; decide
  have hnot : ¬ LR_QS (tableCyc hN n) r0 :=
    CutDiv_not_mem_of_scale_upper hc_pos hscale hr0c
  intro heq
  rw [heq] at hnot
  exact hnot hr0_lt1

/-! ## Section 6: Exact Multinomial Probability Measure via n-fold i.i.d. Draws -/

abbrev Outcome (N n : Nat) : Type := Fin n → Fin N × Fin N

def consOutcome {N n : Nat} (c : Fin N × Fin N) (ω : Outcome N n) : Outcome N (n + 1) :=
  fun t => match t with
    | ⟨0, _⟩ => c
    | ⟨k + 1, hk⟩ => ω ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def sampleTable {N n : Nat} (ω : Outcome N n) : Table N :=
  fun i j => sumNatFin n (fun t => if ω t = (i, j) then 1 else 0)

theorem sampleTable_total {N : Nat} : ∀ {n : Nat} (ω : Outcome N n),
    tableTotal N (sampleTable ω) = n
  | 0, _ => by
    unfold tableTotal sumNatTable sampleTable
    have hz : ∀ {K : Nat} (f : Fin K → Nat), (∀ i, f i = 0) → sumNatFin K f = 0 := by
      intro K; induction K with
      | zero => intro _ _; rfl
      | succ K ihK => intro f hf; simp only [sumNatFin]; rw [hf ⟨0, _⟩, ihK (fun i => f i.succ) (fun i => hf i.succ)]
    exact hz _ (fun i => hz _ (fun _ => rfl))
  | n + 1, ω => by
    let ω' : Outcome N n := fun t => ω t.succ
    have ih := sampleTable_total ω'
    let c := ω ⟨0, Nat.zero_lt_succ n⟩
    have hsplit : ∀ i j : Fin N,
        sampleTable ω i j = (if c = (i, j) then 1 else 0) + sampleTable ω' i j := by
      intro i j; rfl
    have hsum_add : ∀ {K : Nat} (a b : Fin K → Nat),
        sumNatFin K (fun i => a i + b i) = sumNatFin K a + sumNatFin K b := by
      intro K; induction K with
      | zero => intro _ _; rfl
      | succ K ihK => intro a b; simp only [sumNatFin]; rw [ihK]; omega
    have hcongr : ∀ {K : Nat} {a b : Fin K → Nat}, (∀ i, a i = b i) → sumNatFin K a = sumNatFin K b := by
      intro K; induction K with
      | zero => intro _ _ _; rfl
      | succ K ihK => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihK (fun i => h i.succ)]
    have hnat_single : ∀ {K : Nat} (k : Fin K) (v : Nat),
        sumNatFin K (fun i => if i = k then v else 0) = v := by
      intro K; induction K with
      | zero => intro k _; exact Fin.elim0 k
      | succ K ihK =>
        intro k v
        match k with
        | ⟨0, _⟩ =>
          simp only [sumNatFin, ↓reduceIte]
          have hz : ∀ {M : Nat} (f : Fin M → Nat), (∀ i, f i = 0) → sumNatFin M f = 0 := by
            intro M; induction M with
            | zero => intro _ _; rfl
            | succ M ihM => intro f hf; simp only [sumNatFin]; rw [hf ⟨0, _⟩, ihM (fun i => f i.succ) (fun i => hf i.succ)]
          rw [hz _ (fun i => by
            have hne : i.succ ≠ ⟨0, Nat.zero_lt_succ K⟩ := by
              intro heq; have := congrArg Fin.val heq; simp [Fin.succ] at this
            simp only [hne, ↓reduceIte]), Nat.add_zero]
        | ⟨k + 1, hk⟩ =>
          simp only [sumNatFin]
          have hne : (⟨0, Nat.zero_lt_succ K⟩ : Fin (K + 1)) ≠ ⟨k + 1, hk⟩ := by
            intro heq; have := congrArg Fin.val heq; simp at this
          simp only [hne, ↓reduceIte, Nat.zero_add]
          have hk' : k < K := Nat.lt_of_succ_lt_succ hk
          rw [hcongr (b := fun i : Fin K => if i = ⟨k, hk'⟩ then v else 0)]
          · exact ihK ⟨k, hk'⟩ v
          · intro i
            have hiff : i.succ = ⟨k + 1, hk⟩ ↔ i = ⟨k, hk'⟩ := by
              constructor
              · intro heq; apply Fin.ext; have := congrArg Fin.val heq; simp [Fin.succ] at this; exact this
              · intro heq; apply Fin.ext; have := congrArg Fin.val heq; dsimp only at this; simp [Fin.succ, this]
            by_cases hi : i = ⟨k, hk'⟩
            · subst hi; simp [Fin.succ]
            · have hs : i.succ ≠ ⟨k + 1, hk⟩ := fun h => hi (hiff.mp h)
              simp only [hs, hi, ↓reduceIte]
    have hone : sumNatTable N (fun i j => if c = (i, j) then 1 else 0) = 1 := by
      unfold sumNatTable
      have hrow : ∀ i : Fin N,
          sumNatFin N (fun j => if c = (i, j) then 1 else 0) = if i = c.1 then 1 else 0 := by
        intro i
        by_cases hi : i = c.1
        · subst hi; simp only [↓reduceIte]
          rw [hcongr (b := fun j => if j = c.2 then 1 else 0)]
          · exact hnat_single c.2 1
          · intro j
            by_cases hj : j = c.2
            · subst hj; simp only [↓reduceIte]
            · have hcne : c ≠ (c.1, j) := fun h => hj (congrArg Prod.snd h).symm
              simp only [hcne, hj, ↓reduceIte]
        · simp only [hi, ↓reduceIte]
          have hz : ∀ {M : Nat} (f : Fin M → Nat), (∀ j, f j = 0) → sumNatFin M f = 0 := by
            intro M; induction M with
            | zero => intro _ _; rfl
            | succ M ihM => intro f hf; simp only [sumNatFin]; rw [hf ⟨0, _⟩, ihM (fun j => f j.succ) (fun j => hf j.succ)]
          exact hz _ (fun j => by
            have hcne : c ≠ (i, j) := fun h => hi (congrArg Prod.fst h).symm
            simp only [hcne, ↓reduceIte])
      rw [hcongr hrow, hnat_single c.1 1]
    unfold tableTotal sumNatTable at *
    have h1 : sumNatFin N (fun i => sumNatFin N (fun j => sampleTable ω i j)) =
              sumNatFin N (fun i => sumNatFin N (fun j => if c = (i, j) then 1 else 0) +
                                    sumNatFin N (fun j => sampleTable ω' i j)) :=
      hcongr (fun i => by rw [hcongr (fun j => hsplit i j), hsum_add])
    rw [h1, hsum_add, hone, ih, Nat.add_comm]

/-- Point mass of an n-tuple outcome under `P^⊗n`. -/
def outcomeProb {N : Nat} (P : ProbMatrix N) : ∀ {n : Nat}, Outcome N n → NNRat
  | 0, _ => 1
  | n + 1, ω => P.p (ω ⟨0, Nat.zero_lt_succ n⟩).1 (ω ⟨0, Nat.zero_lt_succ n⟩).2 *
                outcomeProb P (fun t : Fin n => ω t.succ)

theorem outcomeProb_pos {N : Nat} (P : ProbMatrix N) : ∀ {n : Nat} (ω : Outcome N n),
    (0 : NNRat) < outcomeProb P ω
  | 0, _ => NNRat.ofNat_pos Nat.zero_lt_one
  | _ + 1, _ => NNRat.mul_pos (P.pos _ _) (outcomeProb_pos P _)

/-- Exact expectation under the n-fold i.i.d. measure `P^⊗n` (whose pushforward under
    `sampleTable` is `Multinomial(n, P)`). -/
def expectation (N : Nat) : (n : Nat) → ProbMatrix N → (Outcome N n → NNRat) → NNRat
  | 0, _, f => f Fin.elim0
  | n + 1, P, f =>
      sumTable N (fun i j => P.p i j * expectation N n P (fun ω => f (consOutcome (i, j) ω)))

theorem expectation_congr {N : Nat} : ∀ {n : Nat} (P : ProbMatrix N) {f g : Outcome N n → NNRat},
    (∀ ω, f ω = g ω) → expectation N n P f = expectation N n P g
  | 0, _, _, _, h => h Fin.elim0
  | n + 1, P, _, _, h => by
    simp only [expectation]
    unfold sumTable
    apply sumFin_congr; intro i
    apply sumFin_congr; intro j
    dsimp only
    rw [expectation_congr P (fun ω => h (consOutcome (i, j) ω))]

theorem expectation_const {N : Nat} : ∀ {n : Nat} (P : ProbMatrix N) (c : NNRat),
    expectation N n P (fun _ => c) = c
  | 0, _, _ => rfl
  | n + 1, P, c => by
    simp only [expectation]
    unfold sumTable
    have hrow : ∀ i : Fin N,
        sumFin N (fun j => P.p i j * expectation N n P (fun _ => c)) =
        sumFin N (fun j => P.p i j) * c := by
      intro i
      rw [sumFin_congr (fun j => by rw [expectation_const P c]), sumFin_mul_right]
    rw [sumFin_congr hrow, sumFin_mul_right]
    change sumTable N P.p * c = c
    rw [P.sum_one, NNRat.one_mul]

theorem expectation_add {N : Nat} : ∀ {n : Nat} (P : ProbMatrix N) (f g : Outcome N n → NNRat),
    expectation N n P (fun ω => f ω + g ω) = expectation N n P f + expectation N n P g
  | 0, _, _, _ => rfl
  | n + 1, P, f, g => by
    simp only [expectation]
    unfold sumTable
    have hrow : ∀ i : Fin N,
        sumFin N (fun j => P.p i j * expectation N n P (fun ω => f (consOutcome (i, j) ω) + g (consOutcome (i, j) ω))) =
        sumFin N (fun j => P.p i j * expectation N n P (fun ω => f (consOutcome (i, j) ω))) +
        sumFin N (fun j => P.p i j * expectation N n P (fun ω => g (consOutcome (i, j) ω))) := by
      intro i
      rw [sumFin_congr (fun j => by rw [expectation_add P, NNRat.mul_add]), sumFin_add]
    rw [sumFin_congr hrow, sumFin_add]

theorem expectation_ge_witness {N : Nat} : ∀ {n : Nat} (P : ProbMatrix N)
    (f : Outcome N n → NNRat) (ω : Outcome N n),
    outcomeProb P ω * f ω ≤ expectation N n P f
  | 0, _, f, ω => by
    have hω : ω = Fin.elim0 := funext (fun t => Fin.elim0 t)
    subst hω
    change (1 : NNRat) * f Fin.elim0 ≤ f Fin.elim0
    rw [NNRat.one_mul]; exact NNRat.le_refl _
  | n + 1, P, f, ω => by
    let c := ω ⟨0, Nat.zero_lt_succ n⟩
    let ω' : Outcome N n := fun t => ω t.succ
    have hcons : consOutcome c ω' = ω := by
      funext t
      match t with
      | ⟨0, _⟩ => rfl
      | ⟨k + 1, hk⟩ => rfl
    have ih := expectation_ge_witness P (fun u => f (consOutcome c u)) ω'
    rw [hcons] at ih
    simp only [expectation, outcomeProb]
    unfold sumTable
    calc P.p c.1 c.2 * outcomeProb P ω' * f ω
        = P.p c.1 c.2 * (outcomeProb P ω' * f ω) := NNRat.mul_assoc _ _ _
      _ ≤ P.p c.1 c.2 * expectation N n P (fun u => f (consOutcome c u)) :=
          NNRat.mul_le_mul (NNRat.le_refl _) ih
      _ ≤ sumFin N (fun j => P.p c.1 j * expectation N n P (fun u => f (consOutcome (c.1, j) u))) :=
          sumFin_ge_elem _ c.2
      _ ≤ sumFin N (fun i => sumFin N (fun j => P.p i j * expectation N n P (fun u => f (consOutcome (i, j) u)))) :=
          sumFin_ge_elem _ c.1

/-- Exact multinomial probability of an event `E : Table N → Prop`. -/
noncomputable def prob (N n : Nat) (P : ProbMatrix N) (E : Table N → Prop) : NNRat :=
  expectation N n P (fun ω => @ite NNRat (E (sampleTable ω)) (Classical.propDecidable _) 1 0)

theorem prob_add_compl (N n : Nat) (P : ProbMatrix N) (E : Table N → Prop) :
    prob N n P E + prob N n P (fun x => ¬ E x) = 1 := by
  unfold prob
  rw [← expectation_add]
  have h1 : ∀ ω : Outcome N n,
      (@ite NNRat (E (sampleTable ω)) (Classical.propDecidable _) 1 0) +
      (@ite NNRat (¬ E (sampleTable ω)) (Classical.propDecidable _) 1 0) = 1 := by
    intro ω
    by_cases h : E (sampleTable ω)
    · simp only [h, not_true_eq_false, ↓reduceIte, NNRat.add_zero]
    · simp only [h, not_false_eq_true, ↓reduceIte, NNRat.zero_add]
  rw [expectation_congr P h1, expectation_const]

theorem prob_ge_of_witness {N n : Nat} (P : ProbMatrix N) (E : Table N → Prop)
    (ω : Outcome N n) (hE : E (sampleTable ω)) :
    outcomeProb P ω ≤ prob N n P E := by
  unfold prob
  have h := expectation_ge_witness P
    (fun u => @ite NNRat (E (sampleTable u)) (Classical.propDecidable _) 1 0) ω
  simp only [hE, ↓reduceIte, NNRat.mul_one] at h
  exact h

theorem prob_pos_of_witness {N n : Nat} (P : ProbMatrix N) (E : Table N → Prop)
    (ω : Outcome N n) (hE : E (sampleTable ω)) :
    (0 : NNRat) < prob N n P E :=
  NNRat.lt_of_lt_of_le (outcomeProb_pos P ω) (prob_ge_of_witness P E ω hE)

theorem prob_eq_zero_of_empty {N n : Nat} (P : ProbMatrix N) (E : Table N → Prop)
    (hempty : ∀ x : Table N, tableTotal N x = n → ¬ E x) :
    prob N n P E = 0 := by
  unfold prob
  have h0 : ∀ ω : Outcome N n,
      @ite NNRat (E (sampleTable ω)) (Classical.propDecidable _) 1 0 = 0 := by
    intro ω
    have hnot : ¬ E (sampleTable ω) := hempty (sampleTable ω) (sampleTable_total ω)
    simp only [hnot, ↓reduceIte]
  rw [expectation_congr P h0, expectation_const]

/-! ### Explicit Outcome Witnesses Realizing `table11`, `table12`, and `tableCyc` -/

def outcome11 {N : Nat} (hN : 0 < N) (n : Nat) : Outcome N n :=
  fun _ => (⟨0, hN⟩, ⟨0, hN⟩)

def outcome12 {N : Nat} (hN : 2 ≤ N) (n : Nat) : Outcome N n :=
  fun _ => (⟨0, by omega⟩, ⟨1, by omega⟩)

def outcomeCyc {N : Nat} (hN : 3 ≤ N) (n : Nat) : Outcome N n :=
  fun t =>
    if t.val = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩)
    else if t.val = 1 then (⟨1, by omega⟩, ⟨2, by omega⟩)
    else if t.val = 2 then (⟨2, by omega⟩, ⟨0, by omega⟩)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)

theorem sumNatFin_const : ∀ (K : Nat) (c : Nat), sumNatFin K (fun _ => c) = K * c
  | 0, _ => by simp [sumNatFin]
  | K + 1, c => by simp only [sumNatFin]; rw [sumNatFin_const K c, Nat.succ_mul, Nat.add_comm]

theorem sampleTable_outcome11 {N : Nat} (hN : 0 < N) (n : Nat) :
    sampleTable (outcome11 hN n) = table11 hN n := by
  funext i j
  unfold sampleTable outcome11 table11
  by_cases h : i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [sumNatFin_const, Nat.mul_one]
  · have hne : (⟨0, hN⟩, ⟨0, hN⟩) ≠ (i, j) := fun heq => h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
    simp only [hne, h, ↓reduceIte]
    rw [sumNatFin_const, Nat.mul_zero]

theorem sampleTable_outcome12 {N : Nat} (hN : 2 ≤ N) (n : Nat) :
    sampleTable (outcome12 hN n) = table12 hN n := by
  funext i j
  unfold sampleTable outcome12 table12
  by_cases h : i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [sumNatFin_const, Nat.mul_one]
  · have hne : ((⟨0, by omega⟩ : Fin N), (⟨1, by omega⟩ : Fin N)) ≠ (i, j) :=
      fun heq => h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
    simp only [hne, h, ↓reduceIte]
    rw [sumNatFin_const, Nat.mul_zero]

theorem sampleTable_outcomeCyc {N : Nat} (hN : 3 ≤ N) {n : Nat} (hn : 3 ≤ n) :
    sampleTable (outcomeCyc hN n) = tableCyc hN n := by
  -- Write n = m + 3 so sumNatFin (m + 3) = f 0 + f 1 + f 2 + sumNatFin m (fun k => f (k + 3))!
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn_eq : n = m + 3 := by omega
  subst hn_eq
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  have h10 : i1 ≠ i0 := fun h => h01 h.symm
  have h20 : i2 ≠ i0 := fun h => h02 h.symm
  have h21 : i2 ≠ i1 := fun h => h12 h.symm
  have hcongr : ∀ {K : Nat} {a b : Fin K → Nat}, (∀ k, a k = b k) → sumNatFin K a = sumNatFin K b := by
    intro K; induction K with
    | zero => intro _ _ _; rfl
    | succ K ihK => intro a b h; simp only [sumNatFin]; rw [h ⟨0, _⟩, ihK (fun k => h k.succ)]
  funext i j
  unfold sampleTable outcomeCyc tableCyc
  simp only [sumNatFin, Fin.succ]
  have htail : sumNatFin m (fun k : Fin m =>
      if (if k.val + 1 + 1 + 1 = 0 then (i0, i1)
          else if k.val + 1 + 1 + 1 = 1 then (i1, i2)
          else if k.val + 1 + 1 + 1 = 2 then (i2, i0)
          else (i0, i0)) = (i, j) then 1 else 0) =
      if i = i0 ∧ j = i0 then m else 0 := by
    have hc : ∀ k : Fin m,
        (if (if k.val + 1 + 1 + 1 = 0 then (i0, i1)
            else if k.val + 1 + 1 + 1 = 1 then (i1, i2)
            else if k.val + 1 + 1 + 1 = 2 then (i2, i0)
            else (i0, i0)) = (i, j) then 1 else 0) =
        (if (i0, i0) = (i, j) then 1 else 0) := by
      intro k
      have h0 : k.val + 1 + 1 + 1 ≠ 0 := by omega
      have h1 : k.val + 1 + 1 + 1 ≠ 1 := by omega
      have h2 : k.val + 1 + 1 + 1 ≠ 2 := by omega
      simp only [h0, h1, h2, ↓reduceIte]
    rw [hcongr hc, sumNatFin_const]
    by_cases h00 : i = i0 ∧ j = i0
    · rcases h00 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Nat.mul_one]
    · have hne : (i0, i0) ≠ (i, j) := fun heq => h00 ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
      simp only [hne, h00, ↓reduceIte, Nat.mul_zero]
  change (if (if 0 = 0 then (i0, i1) else if 0 = 1 then (i1, i2) else if 0 = 2 then (i2, i0) else (i0, i0)) = (i, j) then 1 else 0) +
         ((if (if 0 + 1 = 0 then (i0, i1) else if 0 + 1 = 1 then (i1, i2) else if 0 + 1 = 2 then (i2, i0) else (i0, i0)) = (i, j) then 1 else 0) +
          ((if (if 0 + 1 + 1 = 0 then (i0, i1) else if 0 + 1 + 1 = 1 then (i1, i2) else if 0 + 1 + 1 = 2 then (i2, i0) else (i0, i0)) = (i, j) then 1 else 0) +
           sumNatFin m (fun k : Fin m =>
             if (if k.val + 1 + 1 + 1 = 0 then (i0, i1)
                 else if k.val + 1 + 1 + 1 = 1 then (i1, i2)
                 else if k.val + 1 + 1 + 1 = 2 then (i2, i0)
                 else (i0, i0)) = (i, j) then 1 else 0))) =
         if i = i0 ∧ j = i1 then 1
         else if i = i1 ∧ j = i2 then 1
         else if i = i2 ∧ j = i0 then 1
         else if i = i0 ∧ j = i0 then m + 3 - 3
         else 0
  rw [htail]
  have hm3 : m + 3 - 3 = m := by omega
  rw [hm3]
  have e0 : (if 0 = 0 then (i0, i1) else if 0 = 1 then (i1, i2) else if 0 = 2 then (i2, i0) else (i0, i0)) = (i0, i1) := rfl
  have e1 : (if 0 + 1 = 0 then (i0, i1) else if 0 + 1 = 1 then (i1, i2) else if 0 + 1 = 2 then (i2, i0) else (i0, i0)) = (i1, i2) := rfl
  have e2 : (if 0 + 1 + 1 = 0 then (i0, i1) else if 0 + 1 + 1 = 1 then (i1, i2) else if 0 + 1 + 1 = 2 then (i2, i0) else (i0, i0)) = (i2, i0) := rfl
  rw [e0, e1, e2]
  by_cases hc1 : i = i0 ∧ j = i1
  · rcases hc1 with ⟨rfl, rfl⟩
    have hn1 : (i1, i2) ≠ (i0, i1) := fun h => h10 (congrArg Prod.fst h)
    have hn2 : (i2, i0) ≠ (i0, i1) := fun h => h20 (congrArg Prod.fst h)
    simp only [h10, hn1, hn2, and_self, and_false, ↓reduceIte]
  · by_cases hc2 : i = i1 ∧ j = i2
    · rcases hc2 with ⟨rfl, rfl⟩
      have hn0 : (i0, i1) ≠ (i1, i2) := fun h => h01 (congrArg Prod.fst h)
      have hn2 : (i2, i0) ≠ (i1, i2) := fun h => h21 (congrArg Prod.fst h)
      simp only [h10, hn0, hn2, and_self, false_and, ↓reduceIte]
    · by_cases hc3 : i = i2 ∧ j = i0
      · rcases hc3 with ⟨rfl, rfl⟩
        have hn0 : (i0, i1) ≠ (i2, i0) := fun h => h02 (congrArg Prod.fst h)
        have hn1 : (i1, i2) ≠ (i2, i0) := fun h => h12 (congrArg Prod.fst h)
        simp only [h20, h21, hn0, hn1, and_self, false_and, ↓reduceIte]
      · have hn0 : (i0, i1) ≠ (i, j) := fun h => hc1 ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        have hn1 : (i1, i2) ≠ (i, j) := fun h => hc2 ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        have hn2 : (i2, i0) ≠ (i, j) := fun h => hc3 ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
        simp only [hc1, hc2, hc3, hn0, hn1, hn2, ↓reduceIte, Nat.zero_add]

theorem outcomeProb_outcome11 {N : Nat} (hN : 0 < N) (P : ProbMatrix N) :
    ∀ n : Nat, outcomeProb P (outcome11 hN n) = (P.p ⟨0, hN⟩ ⟨0, hN⟩) ^ n
  | 0 => rfl
  | n + 1 => by
    change P.p ⟨0, hN⟩ ⟨0, hN⟩ * outcomeProb P (outcome11 hN n) = P.p ⟨0, hN⟩ ⟨0, hN⟩ * (P.p ⟨0, hN⟩ ⟨0, hN⟩) ^ n
    rw [outcomeProb_outcome11 hN P n]

theorem outcomeProb_unif {N : Nat} (hN : 0 < N) :
    ∀ {n : Nat} (ω : Outcome N n),
    let hN2 : 0 < N * N := Nat.mul_pos hN hN
    let Punif : ProbMatrix N := {
      p := fun _ _ => NNRat.frac 1 (N * N) hN2
      pos := fun _ _ => by
        change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, N * N, hN2⟩
        rw [NNRat.mk_lt_iff]; dsimp only; omega
      sum_one := by
        unfold sumTable
        have hrow : ∀ _ : Fin N, sumFin N (fun _ => NNRat.frac 1 (N * N) hN2) =
                                 NNRat.ofNat N * NNRat.frac 1 (N * N) hN2 :=
          fun _ => sumFin_const N _
        rw [sumFin_congr hrow, sumFin_const, ← NNRat.mul_assoc, ← NNRat.ofNat_mul]
        change NNRat.mk (RawQ.mul ⟨N * N, 1, _⟩ ⟨1, N * N, hN2⟩) = NNRat.mk ⟨1, 1, _⟩
        apply NNRat.sound; unfold RawQ.equiv RawQ.mul; dsimp only; omega
    }
    outcomeProb Punif ω = (NNRat.frac 1 (N * N) hN2) ^ n
  | 0, _ => rfl
  | n + 1, ω => by
    dsimp only
    change NNRat.frac 1 (N * N) (Nat.mul_pos hN hN) * outcomeProb _ (fun t : Fin n => ω t.succ) =
           NNRat.frac 1 (N * N) (Nat.mul_pos hN hN) * (NNRat.frac 1 (N * N) (Nat.mul_pos hN hN)) ^ n
    rw [outcomeProb_unif hN (fun t : Fin n => ω t.succ)]

/-! ## Section 7: Definitions of Ancillarity & Independence, and Main Disproof Theorems -/

/-- A statistic `T : Table N → α` is ancillary for a model `M : ProbMatrix N → Prop`
    if for every event `A : α → Prop`, `P(T(X) ∈ A)` does not depend on `P ∈ M`. -/
def IsAncillary (N n : Nat) (M : ProbMatrix N → Prop) {α : Type} (T : Table N → α) : Prop :=
  ∀ (P1 P2 : ProbMatrix N), M P1 → M P2 →
    ∀ (A : α → Prop), prob N n P1 (fun x => A (T x)) = prob N n P2 (fun x => A (T x))

/-- Two statistics `T1, T2` are stochastically independent under `Multinomial(n, P)`. -/
def StochIndep (N n : Nat) (P : ProbMatrix N) {α β : Type}
    (T1 : Table N → α) (T2 : Table N → β) : Prop :=
  ∀ (A : α → Prop) (B : β → Prop),
    prob N n P (fun x => A (T1 x) ∧ B (T2 x)) =
    prob N n P (fun x => A (T1 x)) * prob N n P (fun x => B (T2 x))

/-- Three statistics `T1, T2, T3` are mutually independent stochastically under `Multinomial(n, P)`. -/
def MutuallyIndep3 (N n : Nat) (P : ProbMatrix N) {α β γ : Type}
    (T1 : Table N → α) (T2 : Table N → β) (T3 : Table N → γ) : Prop :=
  ∀ (A : α → Prop) (B : β → Prop) (C : γ → Prop),
    prob N n P (fun x => A (T1 x) ∧ B (T2 x) ∧ C (T3 x)) =
    prob N n P (fun x => A (T1 x)) * prob N n P (fun x => B (T2 x)) * prob N n P (fun x => C (T3 x))

/-- **Main Theorem 1 (Disproof of Ancillarity of G^2_{QS})**:
    For every table size `N ≥ 3` and every sample size `n ≥ 3`,
    the quasi-symmetry likelihood ratio statistic `LR_QS` (equivalently `G^2_{QS}`)
    is NOT ancillary for `ω_{MH_0}` (and hence not ancillary for `ω_S` or `ω_{QS}`). -/
theorem disproof_ancillarity_QS {N n : Nat} (hN : 3 ≤ N) (hn : 3 ≤ n) :
    ¬ IsAncillary N n InMH0 (LR_QS (N := N)) := by
  intro hanc
  have hN_pos : 0 < N := by omega
  have hN2_pos : 0 < N * N := Nat.mul_pos hN_pos hN_pos
  -- Parameter 1: uniform P1 ∈ ω_{MH_0} (q_i = 1/N, p_ij = 1/N^2)
  let P1 : ProbMatrix N := {
    p := fun _ _ => NNRat.frac 1 (N * N) hN2_pos
    pos := fun _ _ => by
      change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, N * N, hN2_pos⟩
      rw [NNRat.mk_lt_iff]; dsimp only; omega
    sum_one := by
      unfold sumTable
      have hrow : ∀ _ : Fin N, sumFin N (fun _ => NNRat.frac 1 (N * N) hN2_pos) =
                               NNRat.ofNat N * NNRat.frac 1 (N * N) hN2_pos :=
        fun _ => sumFin_const N _
      rw [sumFin_congr hrow, sumFin_const, ← NNRat.mul_assoc, ← NNRat.ofNat_mul]
      change NNRat.mk (RawQ.mul ⟨N * N, 1, _⟩ ⟨1, N * N, hN2_pos⟩) = NNRat.mk ⟨1, 1, _⟩
      apply NNRat.sound; unfold RawQ.equiv RawQ.mul; dsimp only; omega
  }
  have hP1_MH0 : InMH0 P1 := by
    refine ⟨fun _ => NNRat.frac 1 N hN_pos, ?_, ?_, ?_⟩
    · intro _; change NNRat.mk ⟨0, 1, _⟩ < NNRat.mk ⟨1, N, hN_pos⟩
      rw [NNRat.mk_lt_iff]; dsimp only; omega
    · rw [sumFin_const]
      change NNRat.mk (RawQ.mul ⟨N, 1, _⟩ ⟨1, N, hN_pos⟩) = NNRat.mk ⟨1, 1, _⟩
      apply NNRat.sound; unfold RawQ.equiv RawQ.mul; dsimp only; omega
    · intro _ _
      change NNRat.mk ⟨1, N * N, hN2_pos⟩ = NNRat.mk (RawQ.mul ⟨1, N, hN_pos⟩ ⟨1, N, hN_pos⟩)
      apply NNRat.sound; unfold RawQ.equiv RawQ.mul; simp
  -- Parameter 2: concentrated P2 ∈ ω_{MH_0} with D = 4 * n * N * (N * N)^n + N
  let D := 4 * n * N * (N * N) ^ n + N
  have hD : N ≤ D := by omega
  have hD_pos : 0 < D := by omega
  let P2 := concentratedMH0 hN_pos D hD
  have hP2_MH0 : InMH0 P2 := concentratedMH0_inMH0 hN_pos D hD
  -- Event A: LR_QS x = ratCut 1 (equivalently G^2_{QS} = 0)
  let A : (NNRat → Prop) → Prop := fun c => c = ratCut 1
  have heq := hanc P1 P2 hP1_MH0 hP2_MH0 A
  -- Upper bound on P1(A): outcomeCyc has LR_QS ≠ ratCut 1 and probability (1/N^2)^n!
  have hCyc_notA : ¬ A (LR_QS (sampleTable (outcomeCyc hN n))) := by
    rw [sampleTable_outcomeCyc hN hn]
    exact tableCyc_LR_QS_ne_one hN n
  have hP1_compl : (NNRat.frac 1 (N * N) hN2_pos) ^ n ≤ prob N n P1 (fun x => ¬ A (LR_QS x)) := by
    have h := prob_ge_of_witness P1 (fun x => ¬ A (LR_QS x)) (outcomeCyc hN n) hCyc_notA
    rw [outcomeProb_unif hN_pos] at h
    exact h
  -- Lower bound on P2(A): outcome11 has LR_QS = ratCut 1 and probability ((D - (N-1))/D)^(2n)!
  have h11_A : A (LR_QS (sampleTable (outcome11 hN_pos n))) := by
    rw [sampleTable_outcome11 hN_pos n]
    exact (table11_LR_values hN_pos n).1
  have hP2_ge : (NNRat.frac (D - (N - 1)) D hD_pos) ^ (2 * n) ≤ prob N n P2 (fun x => A (LR_QS x)) := by
    have h := prob_ge_of_witness P2 (fun x => A (LR_QS x)) (outcome11 hN_pos n) h11_A
    rw [outcomeProb_outcome11 hN_pos P2 n] at h
    have hp00 : P2.p ⟨0, hN_pos⟩ ⟨0, hN_pos⟩ =
                NNRat.frac (D - (N - 1)) D hD_pos * NNRat.frac (D - (N - 1)) D hD_pos := by
      simp only [P2, concentratedMH0, ↓reduceIte]
    rw [hp00, NNRat.mul_pow, ← NNRat.pow_add] at h
    have h2n : n + n = 2 * n := by omega
    rw [h2n] at h
    exact h
  -- By Bernoulli: 1 ≤ ((D-(N-1))/D)^(2n) + 2n*(N-1)/D
  let base : NNRat := NNRat.frac (D - (N - 1)) D hD_pos
  let rem : NNRat := NNRat.frac (N - 1) D hD_pos
  have hsum1 : base + rem = 1 := by
    change NNRat.mk (RawQ.add ⟨D - (N - 1), D, hD_pos⟩ ⟨N - 1, D, hD_pos⟩) = NNRat.mk ⟨1, 1, _⟩
    apply NNRat.sound; unfold RawQ.equiv RawQ.add; dsimp only
    have h1 : (D - (N - 1)) * D + (N - 1) * D = D * D := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [h1]; simp
  have hbern := NNRat.bernoulli_sum hsum1 (2 * n)
  -- And 2n * rem < (1 / N^2)^n!
  have hpow_frac_gen : ∀ m : Nat, (NNRat.frac 1 (N * N) hN2_pos) ^ m =
                   NNRat.frac 1 ((N * N) ^ m) (Nat.pow_pos hN2_pos) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ihk =>
      change NNRat.frac 1 (N * N) hN2_pos * (NNRat.frac 1 (N * N) hN2_pos) ^ k = _
      rw [ihk]
      change NNRat.mk (RawQ.mul ⟨1, N * N, hN2_pos⟩ ⟨1, (N * N) ^ k, _⟩) =
             NNRat.mk ⟨1, (N * N) ^ (k + 1), _⟩
      apply NNRat.sound; unfold RawQ.equiv RawQ.mul; dsimp only
      rw [Nat.pow_succ, Nat.mul_comm ((N * N) ^ k) (N * N)]
  have hpow_frac := hpow_frac_gen n
  have hrem_lt : NNRat.ofNat (2 * n) * rem < (NNRat.frac 1 (N * N) hN2_pos) ^ n := by
    rw [hpow_frac]
    change NNRat.mk (RawQ.mul ⟨2 * n, 1, _⟩ ⟨N - 1, D, hD_pos⟩) <
           NNRat.mk ⟨1, (N * N) ^ n, Nat.pow_pos hN2_pos⟩
    rw [NNRat.mk_lt_iff]; unfold RawQ.mul; dsimp only
    rw [Nat.one_mul, Nat.one_mul]
    have h1 : 2 * n * (N - 1) * (N * N) ^ n ≤ 2 * n * N * (N * N) ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 * n) (by omega))
    have h2 : 2 * n * N * (N * N) ^ n + 2 * n * N * (N * N) ^ n = 4 * n * N * (N * N) ^ n := by
      have h22 : 2 * n * N + 2 * n * N = 4 * n * N := by
        have e : (2 + 2) * (n * N) = 2 * (n * N) + 2 * (n * N) := Nat.add_mul 2 2 (n * N)
        calc 2 * n * N + 2 * n * N = 2 * (n * N) + 2 * (n * N) := by rw [Nat.mul_assoc]
          _ = (2 + 2) * (n * N) := e.symm
          _ = 4 * n * N := (Nat.mul_assoc 4 n N).symm
      rw [← Nat.add_mul, h22]
    omega
  -- Now derive contradiction:
  -- 1 ≤ base^(2n) + 2n*rem < P2(A) + (1/N^2)^n = P1(A) + (1/N^2)^n ≤ P1(A) + P1(¬A) = 1!
  have hcontra : (1 : NNRat) < 1 := by
    calc (1 : NNRat) ≤ base ^ (2 * n) + NNRat.ofNat (2 * n) * rem := hbern
      _ < base ^ (2 * n) + (NNRat.frac 1 (N * N) hN2_pos) ^ n := NNRat.add_lt_add_left hrem_lt _
      _ ≤ prob N n P2 (fun x => A (LR_QS x)) + prob N n P1 (fun x => ¬ A (LR_QS x)) :=
          NNRat.add_le_add hP2_ge hP1_compl
      _ = prob N n P1 (fun x => A (LR_QS x)) + prob N n P1 (fun x => ¬ A (LR_QS x)) := by rw [heq]
      _ = 1 := prob_add_compl N n P1 (fun x => A (LR_QS x))
  exact NNRat.lt_irrefl 1 hcontra

theorem disproof_ancillarity_QS_inS {N n : Nat} (hN : 3 ≤ N) (hn : 3 ≤ n) :
    ¬ IsAncillary N n InS (LR_QS (N := N)) :=
  fun h => disproof_ancillarity_QS hN hn (fun P1 P2 h1 h2 => h P1 P2 h1.to_InS h2.to_InS)

theorem disproof_ancillarity_QS_inQS {N n : Nat} (hN : 3 ≤ N) (hn : 3 ≤ n) :
    ¬ IsAncillary N n InQS (LR_QS (N := N)) :=
  fun h => disproof_ancillarity_QS hN hn (fun P1 P2 h1 h2 => h P1 P2 h1.to_InQS h2.to_InQS)

/-- **Main Theorem 2 (Disproof of Independence of G^2_{S*} and G^2_{MH_0**})**:
    For every `N ≥ 2`, every `n ≥ 1`, and EVERY strictly positive `P ∈ Ω`
    (in particular every `P ∈ ω_{MH_0}`), `LR_Sstar` and `LR_MH0starstar`
    are NOT stochastically independent under `Multinomial(n, P)`. -/
theorem disproof_indep_Sstar_MH0 {N n : Nat} (hN : 2 ≤ N) (hn : 1 ≤ n) (P : ProbMatrix N) :
    ¬ StochIndep N n P (LR_Sstar (N := N)) (LR_MH0starstar (N := N)) := by
  intro hind
  have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
  let cMin := ratCut (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n))
  let A : (NNRat → Prop) → Prop := fun c => c = cMin
  let B : (NNRat → Prop) → Prop := fun c => c = ratCut 1
  have heq := hind A B
  have hA_pos : (0 : NNRat) < prob N n P (fun x => A (LR_Sstar x)) := by
    apply prob_pos_of_witness P _ (outcome12 hN n)
    rw [sampleTable_outcome12 hN n]
    exact (table12_LR_values hN n).2
  have hB_pos : (0 : NNRat) < prob N n P (fun x => B (LR_MH0starstar x)) := by
    apply prob_pos_of_witness P _ (outcome11 (by omega) n)
    rw [sampleTable_outcome11 (by omega) n]
    exact (table11_LR_values (by omega) n).2.2
  have hAB_zero : prob N n P (fun x => A (LR_Sstar x) ∧ B (LR_MH0starstar x)) = 0 := by
    apply prob_eq_zero_of_empty
    rintro x htot ⟨hA, hB⟩
    have hdiag := LR_Sstar_min_implies_diag_zero (by omega) x htot hA
    exact diag_zero_implies_LR_MH0_ne_one hN hn x htot hdiag hB
  rw [hAB_zero] at heq
  have hprod_pos : (0 : NNRat) < prob N n P (fun x => A (LR_Sstar x)) * prob N n P (fun x => B (LR_MH0starstar x)) :=
    NNRat.mul_pos hA_pos hB_pos
  rw [← heq] at hprod_pos
  exact NNRat.lt_irrefl 0 hprod_pos

/-- **Main Theorem 3 (Disproof of Independence of G^2_{QS} and G^2_{S*})**:
    For every `N ≥ 3`, every `n ≥ 3`, and EVERY strictly positive `P ∈ Ω`,
    `LR_QS` and `LR_Sstar` are NOT stochastically independent under `Multinomial(n, P)`. -/
theorem disproof_indep_QS_Sstar {N n : Nat} (hN : 3 ≤ N) (hn : 3 ≤ n) (P : ProbMatrix N) :
    ¬ StochIndep N n P (LR_QS (N := N)) (LR_Sstar (N := N)) := by
  intro hind
  have h2pos : (0 : NNRat) < (2 : NNRat) := NNRat.ofNat_pos (by decide)
  let cMin := ratCut (NNRat.inv ((2 : NNRat) ^ n) (NNRat.pow_pos h2pos n))
  let A : (NNRat → Prop) → Prop := fun c => c ≠ ratCut 1
  let B : (NNRat → Prop) → Prop := fun c => c = cMin
  have heq := hind A B
  have hA_pos : (0 : NNRat) < prob N n P (fun x => A (LR_QS x)) := by
    apply prob_pos_of_witness P _ (outcomeCyc hN n)
    rw [sampleTable_outcomeCyc hN hn]
    exact tableCyc_LR_QS_ne_one hN n
  have hB_pos : (0 : NNRat) < prob N n P (fun x => B (LR_Sstar x)) := by
    apply prob_pos_of_witness P _ (outcome12 (by omega) n)
    rw [sampleTable_outcome12 (by omega) n]
    exact (table12_LR_values (by omega) n).2
  have hAB_zero : prob N n P (fun x => A (LR_QS x) ∧ B (LR_Sstar x)) = 0 := by
    apply prob_eq_zero_of_empty
    rintro x htot ⟨hA, hB⟩
    have hQS1 := LR_Sstar_min_implies_LR_QS_one (by omega) x htot hB
    exact hA hQS1
  rw [hAB_zero] at heq
  have hprod_pos : (0 : NNRat) < prob N n P (fun x => A (LR_QS x)) * prob N n P (fun x => B (LR_Sstar x)) :=
    NNRat.mul_pos hA_pos hB_pos
  rw [← heq] at hprod_pos
  exact NNRat.lt_irrefl 0 hprod_pos

/-- **Main Theorem 4 (Complete Disproof of Chino 2012, Conjecture 1)**:
    For every table size `N ≥ 2`, every sample size `n ≥ 1`, and EVERY strictly positive
    `P ∈ Ω` (in particular every `P ∈ ω_{MH_0} ⊂ ω_S ⊂ ω_{QS}`), the three likelihood
    ratio statistics `(LR_QS, LR_Sstar, LR_MH0starstar)` (equivalently `(G^2_{QS}, G^2_{S*}, G^2_{MH_0**})`)
    are NOT mutually independent stochastically under `Multinomial(n, P)`. -/
theorem disproof_conjecture1_mutual_indep {N n : Nat} (hN : 2 ≤ N) (hn : 1 ≤ n) (P : ProbMatrix N) :
    ¬ MutuallyIndep3 N n P (LR_QS (N := N)) (LR_Sstar (N := N)) (LR_MH0starstar (N := N)) := by
  intro hmut
  apply disproof_indep_Sstar_MH0 hN hn P
  intro B C
  have h := hmut (fun _ => True) B C
  have htrue : prob N n P (fun _ => True) = 1 := by
    unfold prob
    have h1 : ∀ ω : Outcome N n, (@ite NNRat True (Classical.propDecidable _) 1 0) = 1 :=
      fun _ => by simp only [↓reduceIte]
    rw [expectation_congr P h1, expectation_const]
  have heq_lhs : prob N n P (fun x => True ∧ B (LR_Sstar x) ∧ C (LR_MH0starstar x)) =
                 prob N n P (fun x => B (LR_Sstar x) ∧ C (LR_MH0starstar x)) := by
    unfold prob
    apply expectation_congr; intro ω
    by_cases hbc : B (LR_Sstar (sampleTable ω)) ∧ C (LR_MH0starstar (sampleTable ω))
    · simp only [hbc, true_and, ↓reduceIte]
    · simp only [hbc, true_and, ↓reduceIte]
  rw [heq_lhs, htrue, NNRat.one_mul] at h
  exact h

end ChinoConjecture1

#print axioms ChinoConjecture1.disproof_ancillarity_QS
#print axioms ChinoConjecture1.disproof_ancillarity_QS_inS
#print axioms ChinoConjecture1.disproof_ancillarity_QS_inQS
#print axioms ChinoConjecture1.disproof_indep_Sstar_MH0
#print axioms ChinoConjecture1.disproof_indep_QS_Sstar
#print axioms ChinoConjecture1.disproof_conjecture1_mutual_indep

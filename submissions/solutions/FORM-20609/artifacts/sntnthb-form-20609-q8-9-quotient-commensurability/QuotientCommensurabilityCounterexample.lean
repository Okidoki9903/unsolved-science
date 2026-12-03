/-
  Formalization of the negative resolution of Question 8.9
  (arXiv:2305.10950, Section 8.4, line 2226):
  "If two spherical space forms have the same length spectrum,
   must they be quotient commensurable?"

  Counterexample: the 5-dimensional lens spaces
    M1 = L(11; 1, 2, 3) and M2 = L(11; 1, 2, 4).
-/

-- ============================================================================
-- PART 1: EXACT RATIONALS Q
-- ============================================================================

namespace QImpl

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def eqv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : RawQ) : eqv a a := rfl

theorem eqv_symm {a b : RawQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RawQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hbd := b.den_pos
  have hb0 : (b.den : Int) ≠ 0 := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb0 h1

instance setoidRawQ : Setoid RawQ where
  r := eqv
  iseqv := ⟨eqv_refl, @eqv_symm, @eqv_trans⟩

def addRaw (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : RawQ) : RawQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : RawQ) : RawQ :=
  if h : a.num = 0 then ⟨0, 1, Nat.one_pos⟩
  else if 0 < a.num then ⟨a.den, a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def leRaw (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

end QImpl

def Q : Type := Quotient QImpl.setoidRawQ

namespace Q

open QImpl

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk setoidRawQ ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 Nat.one_pos

instance : OfNat Q n where
  ofNat := ofInt (n : Int)

instance : Zero Q where
  zero := ofInt 0

instance : One Q where
  one := ofInt 1

theorem add_resp {a a' b b' : RawQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (addRaw a b) (addRaw a' b') := by
  unfold eqv addRaw at *
  simp only [Int.natCast_mul]
  calc (a.num * ↑b.den + b.num * ↑a.den) * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) + (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
          rw [Int.add_mul]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) + (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by
          rw [ha, hb]
    _ = (a'.num * ↑b'.den + b'.num * ↑a'.den) * (↑a.den * ↑b.den) := by
          rw [Int.add_mul]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem neg_resp {a a' : RawQ} (ha : eqv a a') : eqv (negRaw a) (negRaw a') := by
  unfold eqv negRaw at *
  simp [Int.neg_mul, ha]

theorem mul_resp {a a' b b' : RawQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mulRaw a b) (mulRaw a' b') := by
  unfold eqv mulRaw at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by ac_rfl
    _ = (a'.num * ↑a.den) * (b'.num * ↑b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (↑a.den * ↑b.den) := by ac_rfl

theorem inv_resp {a a' : RawQ} (ha : eqv a a') : eqv (invRaw a) (invRaw a') := by
  unfold eqv invRaw at *
  have had := a.den_pos
  have ha'd := a'.den_pos
  have ha_den : (a.den : Int) > 0 := Int.natCast_pos.mpr had
  have ha'_den : (a'.den : Int) > 0 := Int.natCast_pos.mpr ha'd
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      rw [h0, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · omega
    simp only [h0, h0', ↓reduceDIte]
  · have h0' : a'.num ≠ 0 := by
      intro hc; rw [hc, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h0 h
      · omega
    simp only [h0, h0', ↓reduceDIte]
    by_cases hp : 0 < a.num
    · have hp' : 0 < a'.num := by
        have hpos : 0 < a.num * (a'.den : Int) := Int.mul_pos hp ha'_den
        rw [ha] at hpos
        exact Int.pos_of_mul_pos_left hpos (by omega)
      simp only [hp, hp', ↓reduceIte]
      have h1 : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (by omega)
      have h2 : (a'.num.natAbs : Int) = a'.num := Int.natAbs_of_nonneg (by omega)
      rw [h1, h2]
      calc (a.den : Int) * a'.num = a'.num * a.den := Int.mul_comm _ _
        _ = a.num * a'.den := ha.symm
        _ = a'.den * a.num := Int.mul_comm _ _
    · have hp' : ¬ (0 < a'.num) := by
        intro hpos
        have hpos2 : 0 < a'.num * (a.den : Int) := Int.mul_pos hpos ha_den
        rw [← ha] at hpos2
        have hle : a.num ≤ 0 := by omega
        have hnp : a.num * (a'.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      simp only [hp, hp', ↓reduceIte]
      have h1 : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (by omega)
      have h2 : (a'.num.natAbs : Int) = -a'.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [h1, h2]
      calc (-(a.den : Int)) * (-a'.num) = a'.num * a.den := by rw [Int.neg_mul_neg, Int.mul_comm]
        _ = a.num * a'.den := ha.symm
        _ = (-(a'.den : Int)) * (-a.num) := by rw [Int.neg_mul_neg, Int.mul_comm]

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (addRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (add_resp ha hb))

def neg : Q → Q := Quotient.lift (fun a => Quotient.mk _ (negRaw a))
  (fun _ _ ha => Quotient.sound (neg_resp ha))

def sub (x y : Q) : Q := add x (neg y)

def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (mulRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (mul_resp ha hb))

def inv : Q → Q := Quotient.lift (fun a => Quotient.mk _ (invRaw a))
  (fun _ _ ha => Quotient.sound (inv_resp ha))

def div (x y : Q) : Q := mul x (inv y)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

theorem le_resp {a a' b b' : RawQ} (ha : eqv a a') (hb : eqv b b') :
    leRaw a b = leRaw a' b' := by
  unfold leRaw eqv at *
  have had := a.den_pos
  have hbd := b.den_pos
  have ha'd := a'.den_pos
  have hb'd := b'.den_pos
  apply propext; constructor <;> intro h
  · have h1 : a'.num * (b'.den : Int) * (a.den : Int) * (b.den : Int) ≤
              b'.num * (a'.den : Int) * (a.den : Int) * (b.den : Int) := by
      calc a'.num * (b'.den : Int) * (a.den : Int) * (b.den : Int)
          = (a'.num * (a.den : Int)) * (b.den : Int) * (b'.den : Int) := by ac_rfl
        _ = (a.num * (a'.den : Int)) * (b.den : Int) * (b'.den : Int) := by rw [← ha]
        _ = (a.num * (b.den : Int)) * (a'.den : Int) * (b'.den : Int) := by ac_rfl
        _ ≤ (b.num * (a.den : Int)) * (a'.den : Int) * (b'.den : Int) := by
            apply Int.mul_le_mul_of_nonneg_right
            apply Int.mul_le_mul_of_nonneg_right h (by omega)
            omega
        _ = (b.num * (b'.den : Int)) * (a'.den : Int) * (a.den : Int) := by ac_rfl
        _ = (b'.num * (b.den : Int)) * (a'.den : Int) * (a.den : Int) := by rw [hb]
        _ = b'.num * (a'.den : Int) * (a.den : Int) * (b.den : Int) := by ac_rfl
    have habd : (0 : Int) < (a.den : Int) * (b.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr had) (Int.natCast_pos.mpr hbd)
    have h2 : a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
              b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      calc a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int))
          = a'.num * (b'.den : Int) * (a.den : Int) * (b.den : Int) := by ac_rfl
        _ ≤ b'.num * (a'.den : Int) * (a.den : Int) * (b.den : Int) := h1
        _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
    exact Int.le_of_mul_le_mul_right h2 habd
  · have h1 : a.num * (b.den : Int) * (a'.den : Int) * (b'.den : Int) ≤
              b.num * (a.den : Int) * (a'.den : Int) * (b'.den : Int) := by
      calc a.num * (b.den : Int) * (a'.den : Int) * (b'.den : Int)
          = (a.num * (a'.den : Int)) * (b.den : Int) * (b'.den : Int) := by ac_rfl
        _ = (a'.num * (a.den : Int)) * (b.den : Int) * (b'.den : Int) := by rw [ha]
        _ = (a'.num * (b'.den : Int)) * (a.den : Int) * (b.den : Int) := by ac_rfl
        _ ≤ (b'.num * (a'.den : Int)) * (a.den : Int) * (b.den : Int) := by
            apply Int.mul_le_mul_of_nonneg_right
            apply Int.mul_le_mul_of_nonneg_right h (by omega)
            omega
        _ = (b'.num * (b.den : Int)) * (a.den : Int) * (a'.den : Int) := by ac_rfl
        _ = (b.num * (b'.den : Int)) * (a.den : Int) * (a'.den : Int) := by rw [← hb]
        _ = b.num * (a.den : Int) * (a'.den : Int) * (b'.den : Int) := by ac_rfl
    have habd : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
      Int.mul_pos (Int.natCast_pos.mpr ha'd) (Int.natCast_pos.mpr hb'd)
    have h2 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) ≤
              b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) := by
      calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
          = a.num * (b.den : Int) * (a'.den : Int) * (b'.den : Int) := by ac_rfl
        _ ≤ b.num * (a.den : Int) * (a'.den : Int) * (b'.den : Int) := h1
        _ = b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) := by ac_rfl
    exact Int.le_of_mul_le_mul_right h2 habd

def le : Q → Q → Prop := Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => le_resp ha hb)

instance : LE Q := ⟨le⟩

def lt (x y : Q) : Prop := x ≤ y ∧ ¬ (y ≤ x)

instance : LT Q := ⟨lt⟩

instance decidableLe : DecidableRel (· ≤ · : Q → Q → Prop) := fun x y =>
  Quotient.recOnSubsingleton₂ x y (fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int))))

instance decidableLt : DecidableRel (· < · : Q → Q → Prop) := fun x y =>
  inferInstanceAs (Decidable (x ≤ y ∧ ¬ (y ≤ x)))

instance decidableEqQ : DecidableEq Q := fun x y =>
  Quotient.recOnSubsingleton₂ x y (fun a b =>
    if h : a.num * (b.den : Int) = b.num * (a.den : Int) then isTrue (Quotient.sound h)
    else isFalse (fun hc => h (Quotient.exact hc)))

def abs (x : Q) : Q := if 0 ≤ x then x else -x

theorem add_comm (x y : Q) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * ↑b.den + b.num * ↑a.den) * ↑(b.den * a.den) =
         (b.num * ↑a.den + a.num * ↑b.den) * ↑(a.den * b.den)
  simp only [Int.natCast_mul, Int.add_comm, Int.mul_comm]

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  change ((a.num * ↑b.den + b.num * ↑a.den) * ↑c.den + c.num * ↑(a.den * b.den)) *
           ↑(a.den * (b.den * c.den)) =
         (a.num * ↑(b.den * c.den) + (b.num * ↑c.den + c.num * ↑b.den) * ↑a.den) *
           ↑(a.den * b.den * c.den)
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  ac_rfl

theorem zero_add (x : Q) : 0 + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((0 : Int) * ↑a.den + a.num * ↑(1 : Nat)) * ↑a.den = a.num * ↑((1 : Nat) * a.den)
  simp

theorem add_zero (x : Q) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (a.num * ↑a.den + (-a.num) * ↑a.den) * ↑(1 : Nat) = (0 : Int) * ↑(a.den * a.den)
  simp [Int.neg_mul, Int.add_right_neg]

theorem neg_add_cancel (x : Q) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : Q) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.num) * ↑(b.den * a.den) = (b.num * a.num) * ↑(a.den * b.den)
  simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  change (a.num * b.num * c.num) * ↑(a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ↑(a.den * b.den * c.den)
  simp only [Int.natCast_mul]; ac_rfl

instance : Std.Associative (· + · : Q → Q → Q) := ⟨add_assoc⟩
instance : Std.Commutative (· + · : Q → Q → Q) := ⟨add_comm⟩
instance : Std.Associative (· * · : Q → Q → Q) := ⟨mul_assoc⟩
instance : Std.Commutative (· * · : Q → Q → Q) := ⟨mul_comm⟩

theorem one_mul (x : Q) : 1 * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((1 : Int) * a.num) * ↑a.den = a.num * ↑((1 : Nat) * a.den)
  simp

theorem mul_one (x : Q) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : 0 * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((0 : Int) * a.num) * ↑(1 : Nat) = (0 : Int) * ↑((1 : Nat) * a.den)
  simp

theorem mul_zero (x : Q) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  change (a.num * (b.num * ↑c.den + c.num * ↑b.den)) * ↑((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * ↑(a.den * c.den) + (a.num * c.num) * ↑(a.den * b.den)) *
           ↑(a.den * (b.den * c.den))
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
  have h1 : a.num * (b.num * (↑c.den * (↑a.den * (↑b.den * (↑a.den * ↑c.den))))) =
            a.num * (b.num * (↑a.den * (↑c.den * (↑a.den * (↑b.den * ↑c.den))))) := by ac_rfl
  have h2 : a.num * (c.num * (↑b.den * (↑a.den * (↑b.den * (↑a.den * ↑c.den))))) =
            a.num * (c.num * (↑a.den * (↑b.den * (↑a.den * (↑b.den * ↑c.den))))) := by ac_rfl
  rw [h1, h2]

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_inv_cancel (x : Q) (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.ind with | _ a =>
  have ha0 : a.num ≠ 0 := by
    intro hn
    apply hx
    exact Quotient.sound (show a.num * ↑(1 : Nat) = (0 : Int) * ↑a.den by simp [hn])
  apply Quotient.sound
  change (a.num * (QImpl.invRaw a).num) * ↑(1 : Nat) = (1 : Int) * ↑(a.den * (QImpl.invRaw a).den)
  unfold QImpl.invRaw
  simp only [ha0, ↓reduceDIte]
  split <;> rename_i hp
  · have h1 : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (by omega)
    dsimp only; rw [Int.natCast_mul, h1]; simp [Int.mul_comm]
  · have h1 : (a.num.natAbs : Int) = -a.num := Int.ofNat_natAbs_of_nonpos (by omega)
    dsimp only; rw [Int.natCast_mul, h1, Int.mul_neg, Int.mul_neg, Int.one_mul, Int.mul_comm]
    change (1 : Int) * -(a.num * ↑a.den) = -(↑a.den * a.num)
    rw [Int.one_mul, Int.mul_comm]

theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  change ((-a.num) * b.num) * ↑(a.den * b.den) = (-(a.num * b.num)) * ↑(a.den * b.den)
  simp [Int.neg_mul]

theorem neg_neg (x : Q) : -(-x) = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (-(-a.num)) * ↑a.den = a.num * ↑a.den
  simp

theorem neg_add (x y : Q) : -(x + y) = -x + -y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (-(a.num * ↑b.den + b.num * ↑a.den)) * ↑(a.den * b.den) =
         ((-a.num) * ↑b.den + (-b.num) * ↑a.den) * ↑(a.den * b.den)
  simp [Int.neg_add, Int.neg_mul]

theorem neg_zero : -(0 : Q) = 0 := by
  have := add_neg_cancel (0 : Q); rw [zero_add] at this; exact this

theorem zero_ne_one : (0 : Q) ≠ (1 : Q) := by
  intro h
  have h1 : (0 : Int) * ↑(1 : Nat) = (1 : Int) * ↑(1 : Nat) := Quotient.exact h
  omega

theorem le_refl (x : Q) : x ≤ x := by
  induction x using Quotient.ind with | _ a =>
  exact Int.le_refl _

theorem le_trans {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have hbd := b.den_pos
  have had := a.den_pos
  have hcd := c.den_pos
  have h1 : a.num * ↑b.den ≤ b.num * ↑a.den := hxy
  have h2 : b.num * ↑c.den ≤ c.num * ↑b.den := hyz
  have h1' : a.num * ↑c.den * ↑b.den ≤ b.num * ↑c.den * ↑a.den := by
    calc a.num * ↑c.den * ↑b.den = (a.num * ↑b.den) * ↑c.den := by ac_rfl
      _ ≤ (b.num * ↑a.den) * ↑c.den := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      _ = b.num * ↑c.den * ↑a.den := by ac_rfl
  have h2' : b.num * ↑c.den * ↑a.den ≤ c.num * ↑a.den * ↑b.den := by
    calc b.num * ↑c.den * ↑a.den = (b.num * ↑c.den) * ↑a.den := by ac_rfl
      _ ≤ (c.num * ↑b.den) * ↑a.den := Int.mul_le_mul_of_nonneg_right h2 (by omega)
      _ = c.num * ↑a.den * ↑b.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1' h2') (Int.natCast_pos.mpr hbd)

theorem le_antisymm {x y : Q} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Quotient.sound (Int.le_antisymm hxy hyx)

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem add_le_add_left {x y : Q} (h : x ≤ y) (z : Q) : z + x ≤ z + y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have h1 : a.num * ↑b.den ≤ b.num * ↑a.den := h
  have hcd := c.den_pos
  change (c.num * ↑a.den + a.num * ↑c.den) * ↑(c.den * b.den) ≤
         (c.num * ↑b.den + b.num * ↑c.den) * ↑(c.den * a.den)
  simp only [Int.natCast_mul, Int.add_mul]
  have hc1 : c.num * ↑a.den * (↑c.den * ↑b.den) = c.num * ↑b.den * (↑c.den * ↑a.den) := by ac_rfl
  rw [hc1]
  apply Int.add_le_add_left
  have ha1 : a.num * ↑c.den * (↑c.den * ↑b.den) = (a.num * ↑b.den) * (↑c.den * ↑c.den) := by ac_rfl
  have hb1 : b.num * ↑c.den * (↑c.den * ↑a.den) = (b.num * ↑a.den) * (↑c.den * ↑c.den) := by ac_rfl
  rw [ha1, hb1]
  exact Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := by
    rw [add_comm a c, add_comm b c]; exact add_le_add_left hab c
  have h2 : b + c ≤ b + d := add_le_add_left hcd b
  exact le_trans h1 h2

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  have h1 : (0 : Int) * ↑a.den ≤ a.num * ↑(1 : Nat) := hx
  have h2 : (0 : Int) * ↑b.den ≤ b.num * ↑(1 : Nat) := hy
  have ha : 0 ≤ a.num := by omega
  have hb : 0 ≤ b.num := by omega
  change (0 : Int) * ↑(a.den * b.den) ≤ (a.num * b.num) * ↑(1 : Nat)
  simp only [Int.zero_mul]
  exact Int.mul_nonneg (Int.mul_nonneg ha hb) (by decide)

theorem lt_iff_le_not_le (x y : Q) : x < y ↔ x ≤ y ∧ ¬ (y ≤ x) := Iff.rfl

theorem lt_of_le_of_ne {x y : Q} (h1 : x ≤ y) (h2 : x ≠ y) : x < y :=
  ⟨h1, fun hyx => h2 (le_antisymm h1 hyx)⟩

theorem nonneg_neg_of_le_zero {x : Q} (h : x ≤ 0) : 0 ≤ -x := by
  have h1 := add_le_add_left h (-x)
  rw [neg_add_cancel, add_zero] at h1
  exact h1

theorem neg_le_zero_of_nonneg {x : Q} (h : 0 ≤ x) : -x ≤ 0 := by
  have h1 := add_le_add_left h (-x)
  rw [add_zero, neg_add_cancel] at h1
  exact h1

theorem abs_nonneg (x : Q) : 0 ≤ abs x := by
  unfold abs
  split
  · assumption
  · rename_i h
    exact nonneg_neg_of_le_zero ((le_total 0 x).elim (fun hx => absurd hx h) id)

theorem abs_neg (x : Q) : abs (-x) = abs x := by
  unfold abs
  by_cases h : 0 ≤ x
  · have hneg := neg_le_zero_of_nonneg h
    by_cases hx0 : x = 0
    · simp only [hx0, neg_zero]
    · have hnot : ¬ (0 ≤ -x) := fun hc => hx0 (le_antisymm (by
        have := add_le_add_left hc x
        rw [add_zero, add_neg_cancel] at this; exact this) h)
      simp only [h, hnot, ↓reduceIte, neg_neg]
  · have hle : x ≤ 0 := (le_total 0 x).elim (fun hx => absurd hx h) id
    have hpos := nonneg_neg_of_le_zero hle
    simp only [h, hpos, ↓reduceIte]

theorem abs_le_iff (x y : Q) : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  unfold abs
  split
  · rename_i h
    constructor
    · intro hxy
      refine ⟨?_, hxy⟩
      exact le_trans (neg_le_zero_of_nonneg (le_trans h hxy)) h
    · intro ⟨_, h2⟩; exact h2
  · rename_i h
    have hle : x ≤ 0 := (le_total 0 x).elim (fun hx => absurd hx h) id
    constructor
    · intro hny
      have h1 : -y ≤ x := by
        have h2 := add_le_add_left hny (-y + x)
        have e1 : -y + x + -x = -y := by rw [add_assoc, add_neg_cancel, add_zero]
        have e2 : -y + x + y = x := by rw [add_comm (-y) x, add_assoc, neg_add_cancel, add_zero]
        rw [e1, e2] at h2; exact h2
      have hy : 0 ≤ y := le_trans (nonneg_neg_of_le_zero hle) hny
      exact ⟨h1, le_trans hle hy⟩
    · intro ⟨h1, _⟩
      have := add_le_add_left h1 (-x + y)
      have e1 : -x + y + -y = -x := by rw [add_assoc, add_neg_cancel, add_zero]
      have e2 : -x + y + x = y := by rw [add_comm (-x) y, add_assoc, neg_add_cancel, add_zero]
      rw [e1, e2] at this; exact this

theorem abs_add_le (x y : Q) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  have hx := (abs_le_iff x (abs x)).mp (le_refl _)
  have hy := (abs_le_iff y (abs y)).mp (le_refl _)
  refine ⟨?_, add_le_add hx.2 hy.2⟩
  rw [neg_add]
  exact add_le_add hx.1 hy.1

theorem abs_mul (x y : Q) : abs (x * y) = abs x * abs y := by
  unfold abs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy := mul_nonneg hx hy
    simp only [hx, hy, hxy, ↓reduceIte]
  · have hy' : y ≤ 0 := (le_total 0 y).elim (fun h => absurd h hy) id
    have hny := nonneg_neg_of_le_zero hy'
    have hxy' : x * y ≤ 0 := by
      have h1 : 0 ≤ x * (-y) := mul_nonneg hx hny
      have e : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]
      rw [e] at h1
      have := add_le_add_left h1 (x * y); rw [add_zero, add_neg_cancel] at this; exact this
    by_cases hxy0 : x * y = 0
    · have hx0_or_hy0 : x = 0 ∨ y = 0 := by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          have := congrArg (· * inv x) hxy0
          rw [mul_comm x y, mul_assoc, mul_inv_cancel x hx0, mul_one, zero_mul] at this
          exact this
      rcases hx0_or_hy0 with hx0 | hy0
      · simp only [hx0, zero_mul, le_refl 0, ↓reduceIte]
      · exfalso; apply hy; rw [hy0]; exact le_refl 0
    · have hnot : ¬ (0 ≤ x * y) := fun h => hxy0 (le_antisymm hxy' h)
      simp only [hx, hy, hnot, ↓reduceIte]
      rw [mul_comm x (-y), neg_mul, mul_comm]
  · have hx' : x ≤ 0 := (le_total 0 x).elim (fun h => absurd h hx) id
    have hnx := nonneg_neg_of_le_zero hx'
    have hxy' : x * y ≤ 0 := by
      have h1 : 0 ≤ (-x) * y := mul_nonneg hnx hy
      rw [neg_mul] at h1
      have := add_le_add_left h1 (x * y); rw [add_zero, add_neg_cancel] at this; exact this
    by_cases hxy0 : x * y = 0
    · have hy0 : y = 0 := by
        by_cases hx0 : x = 0
        · exfalso; apply hx; rw [hx0]; exact le_refl 0
        have := congrArg (· * inv x) hxy0
        rw [mul_comm x y, mul_assoc, mul_inv_cancel x hx0, mul_one, zero_mul] at this
        exact this
      simp only [hy0, mul_zero, le_refl 0, ↓reduceIte]
    · have hnot : ¬ (0 ≤ x * y) := fun h => hxy0 (le_antisymm hxy' h)
      simp only [hx, hy, hnot, ↓reduceIte, neg_mul]
  · have hx' : x ≤ 0 := (le_total 0 x).elim (fun h => absurd h hx) id
    have hy' : y ≤ 0 := (le_total 0 y).elim (fun h => absurd h hy) id
    have hnx := nonneg_neg_of_le_zero hx'
    have hny := nonneg_neg_of_le_zero hy'
    have hnxy : (-x) * (-y) = x * y := by
      rw [neg_mul, mul_comm, neg_mul, mul_comm, neg_neg]
    have hxy : 0 ≤ x * y := by rw [← hnxy]; exact mul_nonneg hnx hny
    simp only [hx, hy, hxy, ↓reduceIte, hnxy]

end Q

-- ============================================================================
-- PART 2: CAUCHY REALS CReal, sqrt, inv, AND cos(2π/11), sin(2π/11)
-- ============================================================================

namespace Q

open QImpl

def invPow2 (n : Nat) : Q := Q.mk 1 (2^n) (Nat.pow_pos (by decide))

theorem invPow2_pos (n : Nat) : (0 : Q) < invPow2 n := by
  have hpow : (0 : Int) < (2^n : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  refine ⟨?_, ?_⟩
  · change (0 : Int) * ↑(2^n : Nat) ≤ (1 : Int) * ↑(1 : Nat)
    omega
  · change ¬ ((1 : Int) * ↑(1 : Nat) ≤ (0 : Int) * ↑(2^n : Nat))
    omega

theorem invPow2_nonneg (n : Nat) : (0 : Q) ≤ invPow2 n := (invPow2_pos n).1

theorem invPow2_succ_add (n : Nat) : invPow2 (n + 1) + invPow2 (n + 1) = invPow2 n := by
  apply Quotient.sound
  show eqv (addRaw ⟨1, 2^(n+1), Nat.pow_pos (by decide)⟩ ⟨1, 2^(n+1), Nat.pow_pos (by decide)⟩)
           ⟨1, 2^n, Nat.pow_pos (by decide)⟩
  unfold eqv addRaw
  have h2 : ((2^(n+1) : Nat) : Int) = (2^n : Nat) * (2 : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]; rfl
  simp only [Int.one_mul, Int.natCast_mul, h2]
  rw [← Int.two_mul]
  ac_rfl

theorem invPow2_mono {n m : Nat} (h : n ≤ m) : invPow2 m ≤ invPow2 n := by
  change (1 : Int) * ↑(2^n : Nat) ≤ (1 : Int) * ↑(2^m : Nat)
  have hp : 2^n ≤ 2^m := Nat.pow_le_pow_right (by decide) h
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b + (-a) := by
    have := add_le_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b] at this; exact this
  have hmul : 0 ≤ c * (b + (-a)) := mul_nonneg hc hba
  rw [left_distrib, mul_comm c (-a), neg_mul, mul_comm a c] at hmul
  have := add_le_add_left hmul (c * a)
  rw [add_zero, add_comm (c * a), add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul_nonneg {a b c d : Q} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd (le_trans ha hab))

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply Quotient.sound
  change (a + b) * ↑(1 * 1 : Nat) = (a * ↑(1 : Nat) + b * ↑(1 : Nat)) * ↑(1 : Nat)
  simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply Quotient.sound
  change (a * b) * ↑(1 * 1 : Nat) = (a * b) * ↑(1 : Nat)
  simp

theorem ofInt_le (a b : Int) : a ≤ b ↔ ofInt a ≤ ofInt b := by
  change a ≤ b ↔ a * ↑(1 : Nat) ≤ b * ↑(1 : Nat)
  simp

theorem sub_self (x : Q) : x - x = 0 := add_neg_cancel x

theorem add_sub_cancel (x y : Q) : y + (x - y) = x := by
  show y + (x + -y) = x
  rw [add_comm x (-y), ← add_assoc, add_neg_cancel, zero_add]

theorem add_neg_cancel_right (x y : Q) : (x + y) + -y = x := by
  rw [add_assoc, add_neg_cancel, add_zero]

theorem sub_nonneg_of_le {a b : Q} (h : a ≤ b) : 0 ≤ b - a := by
  show 0 ≤ b + -a
  have h1 := add_le_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b] at h1
  exact h1

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a)
  rw [neg_add_cancel] at h1
  have h2 := add_le_add_left h1 (-b)
  rw [add_zero, add_comm (-a) b, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) := ⟨@le_trans⟩

theorem sub_add_sub (a b c : Q) : a - c = (a - b) + (b - c) := by
  show a + (-c) = (a + (-b)) + (b + (-c))
  rw [add_assoc, ← add_assoc (-b) b (-c), neg_add_cancel, zero_add]

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    show -(a + (-b)) = b + (-a)
    rw [neg_add, neg_neg, add_comm]
  rw [← abs_neg (a - b), h]

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  rw [sub_add_sub a b c]
  exact abs_add_le _ _

theorem raw_bound (a : RawQ) : abs (mk a.num a.den a.den_pos) ≤ ofInt (a.num.natAbs : Int) := by
  have had := a.den_pos
  have ha1 : (1 : Int) ≤ (a.den : Int) := by omega
  rw [abs_le_iff]
  constructor
  · change (-(a.num.natAbs : Int)) * ↑a.den ≤ a.num * ↑(1 : Nat)
    have hna : -(a.num.natAbs : Int) ≤ a.num := by omega
    have hneg : -(a.num.natAbs : Int) ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonpos_left hneg ha1
    omega
  · change a.num * ↑(1 : Nat) ≤ (a.num.natAbs : Int) * ↑a.den
    have hna : a.num ≤ (a.num.natAbs : Int) := by omega
    have hpos : 0 ≤ (a.num.natAbs : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left ha1 hpos
    omega

theorem exists_nat_bound (x : Q) : ∃ B : Nat, abs x ≤ ofInt B := by
  induction x using Quotient.ind with | _ a =>
  exact ⟨a.num.natAbs, raw_bound a⟩

theorem nat_le_pow2 (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem invPow2_mul_nat_le (B : Nat) : ∃ s : Nat, ofInt B * invPow2 s ≤ 1 := by
  refine ⟨B, ?_⟩
  change ((B : Int) * (1 : Int)) * ↑(1 : Nat) ≤ (1 : Int) * ↑(1 * 2^B : Nat)
  simp only [Int.mul_one, Int.one_mul, Int.natCast_mul]
  have hp := nat_le_pow2 B
  omega

theorem invPow2_mul_invPow2 (a b : Nat) : invPow2 a * invPow2 b = invPow2 (a + b) := by
  apply Quotient.sound
  show eqv (mulRaw ⟨1, 2^a, _⟩ ⟨1, 2^b, _⟩) ⟨1, 2^(a+b), _⟩
  unfold eqv mulRaw
  simp [Nat.pow_add]

end Q

-- ============================================================================
-- CReal: Bishop regular Cauchy reals
-- ============================================================================

namespace RImpl

structure RawR where
  seq : Nat → Q
  reg : ∀ n m : Nat, n ≤ m → Q.abs (seq n - seq m) ≤ Q.invPow2 n

def eqv (a b : RawR) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) ≤ Q.invPow2 k

theorem eqv_refl (a : RawR) : eqv a a := fun _ => ⟨0, fun n _ => by
  rw [Q.sub_self]
  change Q.abs 0 ≤ Q.invPow2 _
  have h0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [h0]
  exact Q.invPow2_nonneg _⟩

theorem eqv_symm {a b : RawR} (h : eqv a b) : eqv b a := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem eqv_trans {a b c : RawR} (hab : eqv a b) (hbc : eqv b c) : eqv a c := fun k =>
  let ⟨N1, hN1⟩ := hab (k + 1)
  let ⟨N2, hN2⟩ := hbc (k + 1)
  ⟨Nat.max N1 N2, fun n hn => by
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have htr := Q.abs_sub_le (a.seq n) (b.seq n) (c.seq n)
    have hsum := Q.add_le_add h1 h2
    rw [Q.invPow2_succ_add] at hsum
    exact Q.le_trans htr hsum⟩

instance setoidRawR : Setoid RawR where
  r := eqv
  iseqv := ⟨eqv_refl, @eqv_symm, @eqv_trans⟩

def ofQRaw (q : Q) : RawR where
  seq _ := q
  reg n _ _ := by
    rw [Q.sub_self]
    have h0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
    rw [h0]
    exact Q.invPow2_nonneg n

def addRaw (a b : RawR) : RawR where
  seq n := a.seq (n + 1) + b.seq (n + 1)
  reg n m hnm := by
    have hdiff : (a.seq (n + 1) + b.seq (n + 1)) - (a.seq (m + 1) + b.seq (m + 1)) =
                 (a.seq (n + 1) - a.seq (m + 1)) + (b.seq (n + 1) - b.seq (m + 1)) := by
      show (a.seq (n + 1) + b.seq (n + 1)) + (-(a.seq (m + 1) + b.seq (m + 1))) =
           (a.seq (n + 1) + (-a.seq (m + 1))) + (b.seq (n + 1) + (-b.seq (m + 1)))
      rw [Q.neg_add]
      rw [Q.add_assoc (a.seq (n + 1)) (b.seq (n + 1)) _,
          ← Q.add_assoc (b.seq (n + 1)) (-a.seq (m + 1)) (-b.seq (m + 1)),
          Q.add_comm (b.seq (n + 1)) (-a.seq (m + 1)),
          Q.add_assoc (-a.seq (m + 1)) (b.seq (n + 1)) (-b.seq (m + 1)),
          ← Q.add_assoc (a.seq (n + 1)) (-a.seq (m + 1)) _]
    rw [hdiff]
    have ha := a.reg (n + 1) (m + 1) (Nat.succ_le_succ hnm)
    have hb := b.reg (n + 1) (m + 1) (Nat.succ_le_succ hnm)
    have hsum := Q.add_le_add ha hb
    rw [Q.invPow2_succ_add] at hsum
    exact Q.le_trans (Q.abs_add_le _ _) hsum

def negRaw (a : RawR) : RawR where
  seq n := -a.seq n
  reg n m hnm := by
    have hdiff : (-a.seq n) - (-a.seq m) = -(a.seq n - a.seq m) := by
      show -a.seq n + -(-a.seq m) = -(a.seq n + -a.seq m)
      rw [Q.neg_add]
    rw [hdiff, Q.abs_neg]
    exact a.reg n m hnm

theorem seq_bound_raw (a : RawR) : ∃ B : Nat, ∀ n : Nat, Q.abs (a.seq n) ≤ Q.ofInt B := by
  rcases Q.exists_nat_bound (a.seq 0) with ⟨B0, hB0⟩
  refine ⟨B0 + 1, fun n => ?_⟩
  have h1 : Q.abs (a.seq n) ≤ Q.abs (a.seq 0) + Q.abs (a.seq n - a.seq 0) := by
    have heq : a.seq n = a.seq 0 + (a.seq n - a.seq 0) := by
      show a.seq n = a.seq 0 + (a.seq n + -a.seq 0)
      rw [Q.add_comm (a.seq n) (-a.seq 0), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    calc Q.abs (a.seq n) = Q.abs (a.seq 0 + (a.seq n - a.seq 0)) := congrArg Q.abs heq
      _ ≤ Q.abs (a.seq 0) + Q.abs (a.seq n - a.seq 0) := Q.abs_add_le _ _
  have h2 : Q.abs (a.seq n - a.seq 0) ≤ Q.invPow2 0 := by
    rw [Q.abs_sub_comm]; exact a.reg 0 n (Nat.zero_le n)
  have h01 : Q.invPow2 0 = 1 := Quotient.sound (by change (1 : Int) * 1 = 1 * 1; rfl)
  rw [h01] at h2
  have hsum := Q.add_le_add hB0 h2
  have hB : Q.ofInt B0 + Q.ofInt 1 = Q.ofInt (B0 + 1 : Int) := (Q.ofInt_add B0 1).symm
  change Q.abs (a.seq n) ≤ Q.ofInt (B0 + 1 : Int)
  rw [← hB]
  exact Q.le_trans h1 hsum

noncomputable def boundNat (a : RawR) : Nat :=
  Classical.choose (seq_bound_raw a)

theorem boundNat_spec (a : RawR) (n : Nat) : Q.abs (a.seq n) ≤ Q.ofInt (boundNat a) :=
  Classical.choose_spec (seq_bound_raw a) n

theorem mul_diff_bound (a1 a2 b1 b2 : Q) :
    Q.abs (a1 * b1 - a2 * b2) ≤ Q.abs a1 * Q.abs (b1 - b2) + Q.abs b2 * Q.abs (a1 - a2) := by
  have heq : a1 * b1 - a2 * b2 = a1 * (b1 - b2) + (a1 - a2) * b2 := by
    show a1 * b1 + -(a2 * b2) = a1 * (b1 + -b2) + (a1 + -a2) * b2
    rw [Q.left_distrib, Q.right_distrib, Q.mul_comm a1 (-b2), Q.neg_mul, Q.mul_comm b2 a1,
        Q.neg_mul, Q.add_assoc (a1 * b1) (-(a1 * b2)) _,
        ← Q.add_assoc (-(a1 * b2)) (a1 * b2) _,
        Q.neg_add_cancel, Q.zero_add]
  rw [heq]
  have htr := Q.abs_add_le (a1 * (b1 - b2)) ((a1 - a2) * b2)
  rw [Q.abs_mul, Q.abs_mul, Q.mul_comm (Q.abs (a1 - a2)) (Q.abs b2)] at htr
  exact htr

noncomputable def mulShift (a b : RawR) : Nat :=
  boundNat a + boundNat b + 1

theorem mulShift_bound (a b : RawR) :
    (Q.ofInt (boundNat a) + Q.ofInt (boundNat b)) * Q.invPow2 (mulShift a b) ≤ 1 := by
  have h1 : Q.ofInt (boundNat a) + Q.ofInt (boundNat b) =
            Q.ofInt ((boundNat a + boundNat b : Nat) : Int) := by
    rw [← Q.ofInt_add]; simp
  rw [h1]
  have hp : boundNat a + boundNat b ≤ 2^(mulShift a b) := by
    have := Q.nat_le_pow2 (mulShift a b)
    unfold mulShift at this ⊢; omega
  change ((boundNat a + boundNat b : Nat) : Int) * (1 : Int) * ↑(1 : Nat) ≤
         (1 : Int) * ↑(1 * 2^(mulShift a b) : Nat)
  simp only [Int.mul_one, Int.one_mul, Int.natCast_mul]
  omega

noncomputable def mulRaw (a b : RawR) : RawR where
  seq n := a.seq (n + mulShift a b) * b.seq (n + mulShift a b)
  reg n m hnm := by
    let s := mulShift a b
    have htr := mul_diff_bound (a.seq (n + s)) (a.seq (m + s)) (b.seq (n + s)) (b.seq (m + s))
    have ha_b := boundNat_spec a (n + s)
    have hb_b := boundNat_spec b (m + s)
    have ha_r := a.reg (n + s) (m + s) (Nat.add_le_add_right hnm s)
    have hb_r := b.reg (n + s) (m + s) (Nat.add_le_add_right hnm s)
    have h1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) ha_b hb_r
    have h2 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hb_b ha_r
    have hsum := Q.add_le_add h1 h2
    rw [← Q.right_distrib, Q.add_comm (Q.ofInt (boundNat a)) (Q.ofInt (boundNat b))] at hsum
    -- rewrite invPow2 (n + s) = invPow2 n * invPow2 s
    have hpow : Q.invPow2 (n + s) = Q.invPow2 s * Q.invPow2 n := by
      rw [Q.invPow2_mul_invPow2, Nat.add_comm]
    rw [hpow, ← Q.mul_assoc] at hsum
    have hs := mulShift_bound a b
    rw [Q.add_comm (Q.ofInt (boundNat a)) (Q.ofInt (boundNat b))] at hs
    have hle := Q.mul_le_mul_of_nonneg_right hs (Q.invPow2_nonneg n)
    rw [Q.one_mul] at hle
    exact Q.le_trans htr (Q.le_trans hsum hle)

end RImpl

namespace RImpl

theorem reg_shift (a : RawR) (n s : Nat) : Q.abs (a.seq (n + s) - a.seq n) ≤ Q.invPow2 n := by
  rw [Q.abs_sub_comm]
  exact a.reg n (n + s) (Nat.le_add_right n s)

theorem invPow2_mul_nat_bound (B k : Nat) : ∃ s : Nat, Q.ofInt B * Q.invPow2 s ≤ Q.invPow2 k := by
  refine ⟨B + k, ?_⟩
  have hpow : Q.invPow2 (B + k) = Q.invPow2 B * Q.invPow2 k := (Q.invPow2_mul_invPow2 B k).symm
  rw [hpow, ← Q.mul_assoc]
  have hb : Q.ofInt B * Q.invPow2 B ≤ 1 := by
    change ((B : Int) * (1 : Int)) * ↑(1 : Nat) ≤ (1 : Int) * ↑(1 * 2^B : Nat)
    simp only [Int.mul_one, Int.one_mul, Int.natCast_mul]
    have hp := Q.nat_le_pow2 B
    omega
  have h1 := Q.mul_le_mul_of_nonneg_right hb (Q.invPow2_nonneg k)
  rw [Q.one_mul] at h1
  exact h1

theorem add_resp {a a' b b' : RawR} (ha : eqv a a') (hb : eqv b b') :
    eqv (addRaw a b) (addRaw a' b') := fun k =>
  let ⟨N1, hN1⟩ := ha (k + 1)
  let ⟨N2, hN2⟩ := hb (k + 1)
  ⟨Nat.max N1 N2, fun n hn => by
    have hdiff : (addRaw a b).seq n - (addRaw a' b').seq n =
                 (a.seq (n + 1) - a'.seq (n + 1)) + (b.seq (n + 1) - b'.seq (n + 1)) := by
      show (a.seq (n + 1) + b.seq (n + 1)) + -(a'.seq (n + 1) + b'.seq (n + 1)) =
           (a.seq (n + 1) + -a'.seq (n + 1)) + (b.seq (n + 1) + -b'.seq (n + 1))
      rw [Q.neg_add, Q.add_assoc (a.seq (n + 1)) (b.seq (n + 1)),
          ← Q.add_assoc (b.seq (n + 1)) (-a'.seq (n + 1)),
          Q.add_comm (b.seq (n + 1)) (-a'.seq (n + 1)),
          Q.add_assoc (-a'.seq (n + 1)) (b.seq (n + 1)),
          ← Q.add_assoc (a.seq (n + 1)) (-a'.seq (n + 1))]
    rw [hdiff]
    have h1 := hN1 (n + 1) (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_succ_of_le hn))
    have h2 := hN2 (n + 1) (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_succ_of_le hn))
    have hsum := Q.add_le_add h1 h2
    rw [Q.invPow2_succ_add] at hsum
    exact Q.le_trans (Q.abs_add_le _ _) hsum⟩

theorem neg_resp {a a' : RawR} (ha : eqv a a') : eqv (negRaw a) (negRaw a') := fun k =>
  let ⟨N, hN⟩ := ha k
  ⟨N, fun n hn => by
    have hdiff : (negRaw a).seq n - (negRaw a').seq n = -(a.seq n - a'.seq n) := by
      show -a.seq n + -(-a'.seq n) = -(a.seq n + -a'.seq n); rw [Q.neg_add]
    rw [hdiff, Q.abs_neg]
    exact hN n hn⟩

theorem invPow2_four_mul (k : Nat) :
    (Q.invPow2 (k + 2) + Q.invPow2 (k + 2)) + (Q.invPow2 (k + 2) + Q.invPow2 (k + 2)) = Q.invPow2 k := by
  rw [Q.invPow2_succ_add, Q.invPow2_succ_add]

theorem mul_resp {a a' b b' : RawR} (ha : eqv a a') (hb : eqv b b') :
    eqv (mulRaw a b) (mulRaw a' b') := fun k => by
  let sa := mulShift a b
  let sb := mulShift a' b'
  rcases invPow2_mul_nat_bound (boundNat a + boundNat b') (k + 2) with ⟨m, hm⟩
  rcases ha m with ⟨Na, hNa⟩
  rcases hb m with ⟨Nb, hNb⟩
  refine ⟨Nat.max (Nat.max Na Nb) m, fun n hn => ?_⟩
  have hnm : m ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hna : Na ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hnb : Nb ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have htr := mul_diff_bound (a.seq (n + sa)) (a'.seq (n + sb)) (b.seq (n + sa)) (b'.seq (n + sb))
  have ha_bnd := boundNat_spec a (n + sa)
  have hb'_bnd := boundNat_spec b' (n + sb)
  have hm_le := Q.invPow2_mono hnm
  have hda : Q.abs (a.seq (n + sa) - a'.seq (n + sb)) ≤ Q.invPow2 m + (Q.invPow2 m + Q.invPow2 m) := by
    have t1 := Q.abs_sub_le (a.seq (n + sa)) (a.seq n) (a'.seq (n + sb))
    have t2 := Q.abs_sub_le (a.seq n) (a'.seq n) (a'.seq (n + sb))
    have s1 := Q.le_trans (reg_shift a n sa) hm_le
    have s2 := hNa n hna
    have s3 := reg_shift a' n sb
    rw [Q.abs_sub_comm] at s3
    exact Q.le_trans t1 (Q.add_le_add s1 (Q.le_trans t2 (Q.add_le_add s2 (Q.le_trans s3 hm_le))))
  have hdb : Q.abs (b.seq (n + sa) - b'.seq (n + sb)) ≤ Q.invPow2 m + (Q.invPow2 m + Q.invPow2 m) := by
    have t1 := Q.abs_sub_le (b.seq (n + sa)) (b.seq n) (b'.seq (n + sb))
    have t2 := Q.abs_sub_le (b.seq n) (b'.seq n) (b'.seq (n + sb))
    have s1 := Q.le_trans (reg_shift b n sa) hm_le
    have s2 := hNb n hnb
    have s3 := reg_shift b' n sb
    rw [Q.abs_sub_comm] at s3
    exact Q.le_trans t1 (Q.add_le_add s1 (Q.le_trans t2 (Q.add_le_add s2 (Q.le_trans s3 hm_le))))
  have hsum_step : Q.invPow2 m + (Q.invPow2 m + Q.invPow2 m) ≤
                   (Q.invPow2 m + Q.invPow2 m) + (Q.invPow2 m + Q.invPow2 m) := by
    have h0 := Q.invPow2_nonneg m
    have hadd : Q.invPow2 m ≤ Q.invPow2 m + Q.invPow2 m := by
      have := Q.add_le_add (Q.le_refl (Q.invPow2 m)) h0
      rw [Q.add_zero] at this; exact this
    exact Q.add_le_add hadd (Q.le_refl _)
  have hda4 := Q.le_trans hda hsum_step
  have hdb4 := Q.le_trans hdb hsum_step
  have h1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) ha_bnd hdb4
  have h2 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hb'_bnd hda4
  have h12 := Q.add_le_add h1 h2
  rw [← Q.right_distrib] at h12
  have hB : Q.ofInt (boundNat a) + Q.ofInt (boundNat b') = Q.ofInt (boundNat a + boundNat b') :=
    (Q.ofInt_add (boundNat a) (boundNat b')).symm
  rw [hB] at h12
  -- (B_a + B_b') * (4 * invPow2 m) = 4 * ((B_a + B_b') * invPow2 m) ≤ 4 * invPow2 (k + 2) = invPow2 k
  have h4 : Q.ofInt (boundNat a + boundNat b') * ((Q.invPow2 m + Q.invPow2 m) + (Q.invPow2 m + Q.invPow2 m)) =
            ((Q.ofInt (boundNat a + boundNat b') * Q.invPow2 m + Q.ofInt (boundNat a + boundNat b') * Q.invPow2 m) +
             (Q.ofInt (boundNat a + boundNat b') * Q.invPow2 m + Q.ofInt (boundNat a + boundNat b') * Q.invPow2 m)) := by
    simp only [Q.left_distrib]
  rw [h4] at h12
  have h4k := Q.add_le_add (Q.add_le_add hm hm) (Q.add_le_add hm hm)
  rw [invPow2_four_mul k] at h4k
  exact Q.le_trans htr (Q.le_trans h12 h4k)

end RImpl

def CReal : Type := Quotient RImpl.setoidRawR

namespace CReal

open RImpl

def mkR (a : RawR) : CReal := Quotient.mk setoidRawR a

def ofQ (q : Q) : CReal := mkR (ofQRaw q)

instance : Zero CReal := ⟨ofQ 0⟩
instance : One CReal := ⟨ofQ 1⟩
instance (n : Nat) : OfNat CReal n := ⟨ofQ (Q.ofInt n)⟩

noncomputable def add : CReal → CReal → CReal :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_resp ha hb))

def neg : CReal → CReal :=
  Quotient.lift (fun a => Quotient.mk _ (negRaw a))
    (fun _ _ ha => Quotient.sound (neg_resp ha))

noncomputable def sub (x y : CReal) : CReal := add x (neg y)

noncomputable def mul : CReal → CReal → CReal :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_resp ha hb))

noncomputable instance : Add CReal := ⟨add⟩
instance : Neg CReal := ⟨neg⟩
noncomputable instance : Sub CReal := ⟨sub⟩
noncomputable instance : Mul CReal := ⟨mul⟩

theorem add_comm (x y : CReal) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq (n + 1) + b.seq (n + 1)) - (b.seq (n + 1) + a.seq (n + 1))) ≤ Q.invPow2 k
  rw [Q.add_comm (a.seq (n + 1)) (b.seq (n + 1)), Q.sub_self]
  have h0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [h0]; exact Q.invPow2_nonneg k

theorem add_assoc (x y z : CReal) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  intro k; refine ⟨k + 1, fun n hn => ?_⟩
  change Q.abs (((a.seq (n + 2) + b.seq (n + 2)) + c.seq (n + 1)) -
                (a.seq (n + 1) + (b.seq (n + 2) + c.seq (n + 2)))) ≤ Q.invPow2 k
  have heq : ((a.seq (n + 2) + b.seq (n + 2)) + c.seq (n + 1)) -
             (a.seq (n + 1) + (b.seq (n + 2) + c.seq (n + 2))) =
             (a.seq (n + 2) - a.seq (n + 1)) + (c.seq (n + 1) - c.seq (n + 2)) := by
    show ((a.seq (n + 2) + b.seq (n + 2)) + c.seq (n + 1)) +
         -(a.seq (n + 1) + (b.seq (n + 2) + c.seq (n + 2))) =
         (a.seq (n + 2) + -a.seq (n + 1)) + (c.seq (n + 1) + -c.seq (n + 2))
    rw [Q.neg_add, Q.neg_add]
    calc ((a.seq (n + 2) + b.seq (n + 2)) + c.seq (n + 1)) +
           (-a.seq (n + 1) + (-b.seq (n + 2) + -c.seq (n + 2)))
        = (a.seq (n + 2) + -a.seq (n + 1)) +
            ((b.seq (n + 2) + -b.seq (n + 2)) + (c.seq (n + 1) + -c.seq (n + 2))) := by ac_rfl
      _ = (a.seq (n + 2) + -a.seq (n + 1)) + (c.seq (n + 1) + -c.seq (n + 2)) := by
            rw [Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  have ha : Q.abs (a.seq (n + 2) - a.seq (n + 1)) ≤ Q.invPow2 (k + 1) := by
    have := a.reg (n + 1) (n + 2) (Nat.le_succ _)
    rw [Q.abs_sub_comm] at this
    exact Q.le_trans this (Q.invPow2_mono (Nat.le_succ_of_le hn))
  have hc : Q.abs (c.seq (n + 1) - c.seq (n + 2)) ≤ Q.invPow2 (k + 1) :=
    Q.le_trans (c.reg (n + 1) (n + 2) (Nat.le_succ _)) (Q.invPow2_mono (Nat.le_succ_of_le hn))
  have hsum := Q.add_le_add ha hc
  rw [Q.invPow2_succ_add] at hsum
  exact Q.le_trans (Q.abs_add_le _ _) hsum

theorem zero_add (x : CReal) : 0 + x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  intro k; refine ⟨k, fun n hn => ?_⟩
  change Q.abs ((0 + a.seq (n + 1)) - a.seq n) ≤ Q.invPow2 k
  rw [Q.zero_add]
  have := a.reg n (n + 1) (Nat.le_succ _)
  rw [Q.abs_sub_comm] at this
  exact Q.le_trans this (Q.invPow2_mono hn)

theorem add_zero (x : CReal) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : CReal) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq (n + 1) + -a.seq (n + 1)) - 0) ≤ Q.invPow2 k
  rw [Q.add_neg_cancel]
  have h0 : (0 : Q) - 0 = 0 := Q.sub_self 0
  have ha0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [h0, ha0]
  exact Q.invPow2_nonneg k

theorem neg_add_cancel (x : CReal) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : CReal) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro k
  rcases invPow2_mul_nat_bound (boundNat a + boundNat b) (k + 1) with ⟨m, hm⟩
  refine ⟨m, fun n hn => ?_⟩
  let sa := mulShift a b
  let sb := mulShift b a
  change Q.abs (a.seq (n + sa) * b.seq (n + sa) - b.seq (n + sb) * a.seq (n + sb)) ≤ Q.invPow2 k
  rw [Q.mul_comm (b.seq (n + sb)) (a.seq (n + sb))]
  have htr := mul_diff_bound (a.seq (n + sa)) (a.seq (n + sb)) (b.seq (n + sa)) (b.seq (n + sb))
  have ha_b := boundNat_spec a (n + sa)
  have hb_b := boundNat_spec b (n + sb)
  have hda : Q.abs (a.seq (n + sa) - a.seq (n + sb)) ≤ Q.invPow2 m + Q.invPow2 m := by
    have t1 := Q.abs_sub_le (a.seq (n + sa)) (a.seq n) (a.seq (n + sb))
    have s1 := Q.le_trans (reg_shift a n sa) (Q.invPow2_mono hn)
    have s2 := reg_shift a n sb
    rw [Q.abs_sub_comm] at s2
    exact Q.le_trans t1 (Q.add_le_add s1 (Q.le_trans s2 (Q.invPow2_mono hn)))
  have hdb : Q.abs (b.seq (n + sa) - b.seq (n + sb)) ≤ Q.invPow2 m + Q.invPow2 m := by
    have t1 := Q.abs_sub_le (b.seq (n + sa)) (b.seq n) (b.seq (n + sb))
    have s1 := Q.le_trans (reg_shift b n sa) (Q.invPow2_mono hn)
    have s2 := reg_shift b n sb
    rw [Q.abs_sub_comm] at s2
    exact Q.le_trans t1 (Q.add_le_add s1 (Q.le_trans s2 (Q.invPow2_mono hn)))
  have h1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) ha_b hdb
  have h2 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hb_b hda
  have h12 := Q.add_le_add h1 h2
  rw [← Q.right_distrib] at h12
  have hB : Q.ofInt (boundNat a) + Q.ofInt (boundNat b) = Q.ofInt (boundNat a + boundNat b) :=
    (Q.ofInt_add (boundNat a) (boundNat b)).symm
  rw [hB, Q.left_distrib] at h12
  have h2k := Q.add_le_add hm hm
  rw [Q.invPow2_succ_add] at h2k
  exact Q.le_trans htr (Q.le_trans h12 h2k)

theorem one_mul (x : CReal) : 1 * x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  intro k; refine ⟨k, fun n hn => ?_⟩
  change Q.abs (1 * a.seq (n + mulShift (ofQRaw 1) a) - a.seq n) ≤ Q.invPow2 k
  rw [Q.one_mul]
  exact Q.le_trans (reg_shift a n _) (Q.invPow2_mono hn)

theorem mul_one (x : CReal) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : CReal) : 0 * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (0 * a.seq (n + mulShift (ofQRaw 0) a) - 0) ≤ Q.invPow2 k
  rw [Q.zero_mul, Q.sub_self]
  have ha0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [ha0]; exact Q.invPow2_nonneg k

theorem mul_zero (x : CReal) : x * 0 = 0 := by rw [mul_comm, zero_mul]

end CReal


namespace RImpl

theorem raw_mul_three_close (a b c : RawR) (sa sb sc : Nat) (k : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Q.abs (a.seq (n + sa) * b.seq (n + sb) * c.seq (n + sc) - a.seq n * b.seq n * c.seq n) ≤
        Q.invPow2 k := by
  let B := boundNat a * boundNat b + boundNat c * (boundNat a + boundNat b)
  rcases invPow2_mul_nat_bound B (k + 2) with ⟨m, hm⟩
  refine ⟨m, fun n hn => ?_⟩
  have htr1 := mul_diff_bound (a.seq (n + sa) * b.seq (n + sb)) (a.seq n * b.seq n)
                              (c.seq (n + sc)) (c.seq n)
  have htr2 := mul_diff_bound (a.seq (n + sa)) (a.seq n) (b.seq (n + sb)) (b.seq n)
  have ha_bnd := boundNat_spec a (n + sa)
  have hb_bnd := boundNat_spec b n
  have hc_bnd := boundNat_spec c n
  have hda := Q.le_trans (reg_shift a n sa) (Q.invPow2_mono hn)
  have hdb := Q.le_trans (reg_shift b n sb) (Q.invPow2_mono hn)
  have hdc := Q.le_trans (reg_shift c n sc) (Q.invPow2_mono hn)
  have h12 : Q.abs (a.seq (n + sa) * b.seq (n + sb) - a.seq n * b.seq n) ≤
             (Q.ofInt (boundNat a) + Q.ofInt (boundNat b)) * Q.invPow2 m := by
    have p1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) ha_bnd hdb
    have p2 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hb_bnd hda
    have p12 := Q.add_le_add p1 p2
    rw [← Q.right_distrib] at p12
    exact Q.le_trans htr2 p12
  have hab_bnd : Q.abs (a.seq (n + sa) * b.seq (n + sb)) ≤ Q.ofInt (boundNat a) * Q.ofInt (boundNat b) := by
    rw [Q.abs_mul]
    exact Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) ha_bnd (boundNat_spec b (n + sb))
  have q1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hab_bnd hdc
  have q2 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hc_bnd h12
  have q12 := Q.add_le_add q1 q2
  have hB : Q.ofInt (boundNat a) * Q.ofInt (boundNat b) +
            Q.ofInt (boundNat c) * (Q.ofInt (boundNat a) + Q.ofInt (boundNat b)) = Q.ofInt B := by
    simp only [B, ← Q.ofInt_mul, ← Q.ofInt_add]
    rfl
  have hrhs : (Q.ofInt (boundNat a) * Q.ofInt (boundNat b)) * Q.invPow2 m +
              Q.ofInt (boundNat c) * ((Q.ofInt (boundNat a) + Q.ofInt (boundNat b)) * Q.invPow2 m) =
              Q.ofInt B * Q.invPow2 m := by
    rw [← Q.mul_assoc (Q.ofInt (boundNat c)), ← Q.right_distrib, hB]
  rw [hrhs] at q12
  have hkm : Q.invPow2 (k + 2) ≤ Q.invPow2 k := Q.invPow2_mono (by omega)
  exact Q.le_trans htr1 (Q.le_trans q12 (Q.le_trans hm hkm))

end RImpl

namespace CReal

open RImpl

theorem mul_assoc (x y z : CReal) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  intro k
  rcases raw_mul_three_close a b c (mulShift a b + mulShift (mulRaw a b) c)
         (mulShift a b + mulShift (mulRaw a b) c) (mulShift (mulRaw a b) c) (k + 1) with ⟨N1, hN1⟩
  rcases raw_mul_three_close a b c (mulShift a (mulRaw b c))
         (mulShift b c + mulShift a (mulRaw b c)) (mulShift b c + mulShift a (mulRaw b c)) (k + 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  change Q.abs (a.seq (n + mulShift (mulRaw a b) c + mulShift a b) *
                b.seq (n + mulShift (mulRaw a b) c + mulShift a b) *
                c.seq (n + mulShift (mulRaw a b) c) -
                a.seq (n + mulShift a (mulRaw b c)) *
                (b.seq (n + mulShift a (mulRaw b c) + mulShift b c) *
                 c.seq (n + mulShift a (mulRaw b c) + mulShift b c))) ≤ Q.invPow2 k
  have ha1 : n + mulShift (mulRaw a b) c + mulShift a b = n + (mulShift a b + mulShift (mulRaw a b) c) := by omega
  have hb2 : n + mulShift a (mulRaw b c) + mulShift b c = n + (mulShift b c + mulShift a (mulRaw b c)) := by omega
  rw [ha1, hb2, ← Q.mul_assoc (a.seq _)]
  have htr := Q.abs_sub_le (a.seq (n + (mulShift a b + mulShift (mulRaw a b) c)) *
                             b.seq (n + (mulShift a b + mulShift (mulRaw a b) c)) *
                             c.seq (n + mulShift (mulRaw a b) c))
                            (a.seq n * b.seq n * c.seq n)
                            (a.seq (n + mulShift a (mulRaw b c)) *
                             b.seq (n + (mulShift b c + mulShift a (mulRaw b c))) *
                             c.seq (n + (mulShift b c + mulShift a (mulRaw b c))))
  rw [Q.abs_sub_comm (a.seq n * b.seq n * c.seq n)] at htr
  have hsum := Q.add_le_add h1 h2
  rw [Q.invPow2_succ_add] at hsum
  exact Q.le_trans htr hsum

theorem left_distrib (x y z : CReal) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  intro k
  let s0 := mulShift a (addRaw b c)
  let s1 := mulShift a b
  let s2 := mulShift a c
  let B := boundNat a + boundNat b + (boundNat a + boundNat c)
  rcases invPow2_mul_nat_bound B (k + 2) with ⟨m, hm⟩
  refine ⟨m, fun n hn => ?_⟩
  change Q.abs (a.seq (n + s0) * (b.seq (n + s0 + 1) + c.seq (n + s0 + 1)) -
                (a.seq (n + 1 + s1) * b.seq (n + 1 + s1) +
                 a.seq (n + 1 + s2) * c.seq (n + 1 + s2))) ≤ Q.invPow2 k
  rw [Q.left_distrib]
  have hsplit : (a.seq (n + s0) * b.seq (n + s0 + 1) + a.seq (n + s0) * c.seq (n + s0 + 1)) -
                (a.seq (n + 1 + s1) * b.seq (n + 1 + s1) + a.seq (n + 1 + s2) * c.seq (n + 1 + s2)) =
                (a.seq (n + s0) * b.seq (n + s0 + 1) - a.seq (n + 1 + s1) * b.seq (n + 1 + s1)) +
                (a.seq (n + s0) * c.seq (n + s0 + 1) - a.seq (n + 1 + s2) * c.seq (n + 1 + s2)) := by
    simp only [Q.sub_eq_add_neg, Q.neg_add]
    ac_rfl
  rw [hsplit]
  have bd_pair : ∀ (u v : RawR) (su1 sv1 su2 sv2 : Nat),
      Q.abs (u.seq (n + su1) * v.seq (n + sv1) - u.seq (n + su2) * v.seq (n + sv2)) ≤
      (Q.ofInt (boundNat u) + Q.ofInt (boundNat v)) * (Q.invPow2 m + Q.invPow2 m) := by
    intro u v su1 sv1 su2 sv2
    have htr := mul_diff_bound (u.seq (n + su1)) (u.seq (n + su2)) (v.seq (n + sv1)) (v.seq (n + sv2))
    have hu_b := boundNat_spec u (n + su1)
    have hv_b := boundNat_spec v (n + sv2)
    have hdu : Q.abs (u.seq (n + su1) - u.seq (n + su2)) ≤ Q.invPow2 m + Q.invPow2 m := by
      have t1 := Q.abs_sub_le (u.seq (n + su1)) (u.seq n) (u.seq (n + su2))
      have r1 := Q.le_trans (reg_shift u n su1) (Q.invPow2_mono hn)
      have r2 := reg_shift u n su2
      rw [Q.abs_sub_comm] at r2
      exact Q.le_trans t1 (Q.add_le_add r1 (Q.le_trans r2 (Q.invPow2_mono hn)))
    have hdv : Q.abs (v.seq (n + sv1) - v.seq (n + sv2)) ≤ Q.invPow2 m + Q.invPow2 m := by
      have t1 := Q.abs_sub_le (v.seq (n + sv1)) (v.seq n) (v.seq (n + sv2))
      have r1 := Q.le_trans (reg_shift v n sv1) (Q.invPow2_mono hn)
      have r2 := reg_shift v n sv2
      rw [Q.abs_sub_comm] at r2
      exact Q.le_trans t1 (Q.add_le_add r1 (Q.le_trans r2 (Q.invPow2_mono hn)))
    have p1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hu_b hdv
    have p2 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hv_b hdu
    have p12 := Q.add_le_add p1 p2
    rw [← Q.right_distrib] at p12
    exact Q.le_trans htr p12
  have hb1 := bd_pair a b s0 (s0 + 1) (1 + s1) (1 + s1)
  have hb2 := bd_pair a c s0 (s0 + 1) (1 + s2) (1 + s2)
  have hs1 : n + s0 + 1 = n + (s0 + 1) := by omega
  have hs2 : n + 1 + s1 = n + (1 + s1) := by omega
  have hs3 : n + 1 + s2 = n + (1 + s2) := by omega
  rw [hs1, hs2, hs3]
  have hsum := Q.add_le_add hb1 hb2
  rw [← Q.right_distrib] at hsum
  have hB : (Q.ofInt (boundNat a) + Q.ofInt (boundNat b)) +
            (Q.ofInt (boundNat a) + Q.ofInt (boundNat c)) = Q.ofInt B := by
    simp only [B, ← Q.ofInt_add]; rfl
  rw [hB, Q.left_distrib] at hsum
  have h2k := Q.add_le_add hm hm
  rw [Q.invPow2_succ_add] at h2k
  have h2k' : Q.ofInt B * Q.invPow2 m + Q.ofInt B * Q.invPow2 m ≤ Q.invPow2 k :=
    Q.le_trans h2k (Q.invPow2_mono (by omega))
  exact Q.le_trans (Q.abs_add_le _ _) (Q.le_trans hsum h2k')

theorem right_distrib (x y z : CReal) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem sub_eq_add_neg (x y : CReal) : x - y = x + (-y) := rfl

theorem neg_mul (x y : CReal) : (-x) * y = -(x * y) := by
  have h : (-x) * y + x * y = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  calc (-x) * y = (-x) * y + (x * y + -(x * y)) := by rw [add_neg_cancel, add_zero]
    _ = ((-x) * y + x * y) + -(x * y) := by rw [add_assoc]
    _ = -(x * y) := by rw [h, zero_add]

theorem mul_neg (x y : CReal) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : CReal) : -(-x) = x := by
  calc -(-x) = -(-x) + (-x + x) := by rw [neg_add_cancel, add_zero]
    _ = (-(-x) + -x) + x := by rw [add_assoc]
    _ = x := by rw [neg_add_cancel, zero_add]

theorem neg_add (x y : CReal) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
          rw [add_assoc, ← add_assoc y (-x) (-y), add_comm y (-x),
              add_assoc (-x) y (-y), ← add_assoc x (-x)]
      _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
  calc -(x + y) = -(x + y) + ((x + y) + (-x + -y)) := by rw [h, add_zero]
    _ = (-(x + y) + (x + y)) + (-x + -y) := by rw [← add_assoc (-(x + y)) (x + y) (-x + -y)]
    _ = -x + -y := by rw [neg_add_cancel, zero_add]

instance : Std.Associative (· + · : CReal → CReal → CReal) := ⟨add_assoc⟩
instance : Std.Commutative (· + · : CReal → CReal → CReal) := ⟨add_comm⟩
instance : Std.Associative (· * · : CReal → CReal → CReal) := ⟨mul_assoc⟩
instance : Std.Commutative (· * · : CReal → CReal → CReal) := ⟨mul_comm⟩

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) ≤ Q.invPow2 k
  rw [Q.sub_self]
  have h0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [h0]; exact Q.invPow2_nonneg k

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := by
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (-p - -p) ≤ Q.invPow2 k
  rw [Q.sub_self]
  have h0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [h0]; exact Q.invPow2_nonneg k

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (p * q - p * q) ≤ Q.invPow2 k
  rw [Q.sub_self]
  have h0 : Q.abs 0 = 0 := by simp [Q.abs, Q.le_refl]
  rw [h0]; exact Q.invPow2_nonneg k

theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := by
  show ofQ (p + -q) = ofQ p + -ofQ q; rw [ofQ_add, ofQ_neg]

theorem zero_ne_one : (0 : CReal) ≠ (1 : CReal) := by
  intro h
  have heqv := Quotient.exact h
  rcases heqv 2 with ⟨N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  change Q.abs (0 - 1) ≤ Q.invPow2 2 at h1
  have h01 : Q.abs ((0 : Q) - 1) = 1 := by
    show Q.abs (0 + -1) = 1
    rw [Q.zero_add, Q.abs_neg]
    have h01_le : (0 : Q) ≤ 1 := by decide
    simp [Q.abs, h01_le]
  rw [h01] at h1
  have hbad : (1 : Q) ≤ Q.invPow2 2 := h1
  have : (1 : Int) * ↑(2^2 : Nat) ≤ (1 : Int) * ↑(1 : Nat) := hbad
  omega

end CReal

-- Order, positivity, inv_pos, bisect, sqrt_pos, and c1, s1 on CReal
namespace RImpl

def posRaw (a : RawR) : Prop :=
  ∃ k N : Nat, ∀ n : Nat, N ≤ n → Q.invPow2 k ≤ a.seq n

theorem pos_resp {a b : RawR} (hab : eqv a b) : posRaw a = posRaw b := by
  apply propext; constructor
  · rintro ⟨k, N1, h1⟩
    rcases hab (k + 1) with ⟨N2, h2⟩
    refine ⟨k + 1, Nat.max N1 N2, fun n hn => ?_⟩
    have ha := h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have hd := h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have hle := (Q.abs_le_iff (a.seq n - b.seq n) (Q.invPow2 (k + 1))).mp hd
    -- -invPow2(k+1) ≤ a.seq n - b.seq n ≤ invPow2(k+1)
    -- so b.seq n ≥ a.seq n - invPow2(k+1) ≥ invPow2 k - invPow2(k+1) = invPow2(k+1)
    have h3 : a.seq n - Q.invPow2 (k + 1) ≤ b.seq n := by
      have h4 := Q.add_le_add_left hle.2 (b.seq n)
      rw [Q.add_sub_cancel] at h4
      have h5 := Q.add_le_add_left h4 (-Q.invPow2 (k + 1))
      rw [Q.add_comm (-Q.invPow2 (k + 1)) (a.seq n),
          Q.add_comm (-Q.invPow2 (k + 1)) (b.seq n + Q.invPow2 (k + 1)),
          Q.add_neg_cancel_right] at h5
      exact h5
    have hk : Q.invPow2 (k + 1) ≤ a.seq n - Q.invPow2 (k + 1) := by
      have := Q.add_le_add_left ha (-Q.invPow2 (k + 1))
      rw [Q.add_comm (-Q.invPow2 (k + 1)) (Q.invPow2 k),
          ← Q.invPow2_succ_add k, Q.add_neg_cancel_right] at this
      rw [Q.add_comm] at this
      exact this
    exact Q.le_trans hk h3
  · rintro ⟨k, N1, h1⟩
    rcases hab (k + 1) with ⟨N2, h2⟩
    refine ⟨k + 1, Nat.max N1 N2, fun n hn => ?_⟩
    have hb := h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have hd := h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    rw [Q.abs_sub_comm] at hd
    have hle := (Q.abs_le_iff (b.seq n - a.seq n) (Q.invPow2 (k + 1))).mp hd
    have h3 : b.seq n - Q.invPow2 (k + 1) ≤ a.seq n := by
      have h4 := Q.add_le_add_left hle.2 (a.seq n)
      rw [Q.add_sub_cancel] at h4
      have h5 := Q.add_le_add_left h4 (-Q.invPow2 (k + 1))
      rw [Q.add_comm (-Q.invPow2 (k + 1)) (b.seq n),
          Q.add_comm (-Q.invPow2 (k + 1)) (a.seq n + Q.invPow2 (k + 1)),
          Q.add_neg_cancel_right] at h5
      exact h5
    have hk : Q.invPow2 (k + 1) ≤ b.seq n - Q.invPow2 (k + 1) := by
      have := Q.add_le_add_left hb (-Q.invPow2 (k + 1))
      rw [Q.add_comm (-Q.invPow2 (k + 1)) (Q.invPow2 k),
          ← Q.invPow2_succ_add k, Q.add_neg_cancel_right] at this
      rw [Q.add_comm] at this
      exact this
    exact Q.le_trans hk h3

end RImpl

namespace CReal

open RImpl

def pos : CReal → Prop := Quotient.lift posRaw (fun _ _ h => pos_resp h)

def lt (x y : CReal) : Prop := pos (y - x)

def le (x y : CReal) : Prop := ¬ pos (x - y)

instance : LT CReal := ⟨lt⟩
instance : LE CReal := ⟨le⟩

theorem pos_iff_zero_lt (x : CReal) : pos x ↔ 0 < x := by
  show pos x ↔ pos (x - 0)
  have hz : -(0 : CReal) = 0 := by
    have := add_neg_cancel (0 : CReal); rw [zero_add] at this; exact this
  have hsub : x - 0 = x := by show x + -(0 : CReal) = x; rw [hz, add_zero]
  rw [hsub]

theorem not_pos_zero : ¬ pos (0 : CReal) := by
  rintro ⟨k, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  change Q.invPow2 k ≤ 0 at h1
  have hpos := Q.invPow2_pos k
  exact hpos.2 h1

theorem le_refl (x : CReal) : x ≤ x := by
  show ¬ pos (x - x)
  have h0 : x - x = 0 := add_neg_cancel x
  rw [h0]; exact not_pos_zero

theorem pos_add {x y : CReal} (hx : pos x) (hy : pos y) : pos (x + y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  rcases hx with ⟨kx, Nx, hx⟩
  rcases hy with ⟨ky, Ny, hy⟩
  refine ⟨Nat.max kx ky, Nat.max Nx Ny, fun n hn => ?_⟩
  have h1 := hx (n + 1) (Nat.le_trans (Nat.le_max_left Nx Ny) (Nat.le_succ_of_le hn))
  have h2 := hy (n + 1) (Nat.le_trans (Nat.le_max_right Nx Ny) (Nat.le_succ_of_le hn))
  have hk1 : Q.invPow2 (Nat.max kx ky + 1) ≤ a.seq (n + 1) :=
    Q.le_trans (Q.invPow2_mono (Nat.le_trans (Nat.le_max_left kx ky) (Nat.le_succ _))) h1
  have hk2 : Q.invPow2 (Nat.max kx ky + 1) ≤ b.seq (n + 1) :=
    Q.le_trans (Q.invPow2_mono (Nat.le_trans (Nat.le_max_right kx ky) (Nat.le_succ _))) h2
  have hsum := Q.add_le_add hk1 hk2
  rw [Q.invPow2_succ_add] at hsum
  exact hsum

theorem pos_mul {x y : CReal} (hx : pos x) (hy : pos y) : pos (x * y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  rcases hx with ⟨kx, Nx, hx⟩
  rcases hy with ⟨ky, Ny, hy⟩
  refine ⟨kx + ky, Nat.max Nx Ny, fun n hn => ?_⟩
  let s := mulShift a b
  have h1 := hx (n + s) (Nat.le_trans (Nat.le_max_left Nx Ny) (Nat.le_trans hn (Nat.le_add_right n s)))
  have h2 := hy (n + s) (Nat.le_trans (Nat.le_max_right Nx Ny) (Nat.le_trans hn (Nat.le_add_right n s)))
  have hmul := Q.mul_le_mul_nonneg (Q.invPow2_nonneg kx) (Q.invPow2_nonneg ky) h1 h2
  rw [Q.invPow2_mul_invPow2] at hmul
  exact hmul

theorem trichotomy_pos (z : CReal) : z = 0 ∨ pos z ∨ pos (-z) := by
  induction z using Quotient.ind with | _ a =>
  by_cases heq : eqv a (ofQRaw 0)
  · exact Or.inl (Quotient.sound heq)
  · right
    have hnot : ¬ ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n) ≤ Q.invPow2 k := by
      intro h
      apply heq
      intro k
      rcases h k with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change Q.abs (a.seq n - 0) ≤ Q.invPow2 k
      have h0 : a.seq n - 0 = a.seq n := by
        show a.seq n + -0 = a.seq n; rw [Q.neg_zero, Q.add_zero]
      rw [h0]; exact hN n hn
    have hex : ∃ k : Nat, ¬ ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n) ≤ Q.invPow2 k :=
      Classical.byContradiction (fun h => hnot (fun k => Classical.byContradiction (fun hk => h ⟨k, hk⟩)))
    rcases hex with ⟨k, hk⟩
    have hex_n : ∃ n : Nat, k + 1 ≤ n ∧ ¬ (Q.abs (a.seq n) ≤ Q.invPow2 k) :=
      Classical.byContradiction (fun h => hk ⟨k + 1, fun n hn => Classical.byContradiction (fun hle => h ⟨n, hn, hle⟩)⟩)
    rcases hex_n with ⟨n0, hn0, hgt⟩
    have hgt' : Q.invPow2 k < Q.abs (a.seq n0) :=
      ⟨(Q.le_total _ _).elim id (fun h => absurd h hgt), hgt⟩
    by_cases hsign : 0 ≤ a.seq n0
    · left
      refine ⟨k + 1, n0, fun n hn => ?_⟩
      have habs : Q.abs (a.seq n0) = a.seq n0 := by simp [Q.abs, hsign]
      rw [habs] at hgt'
      have hreg2 := Q.le_trans (a.reg n0 n hn) (Q.invPow2_mono hn0)
      have hle2 := (Q.abs_le_iff (a.seq n0 - a.seq n) (Q.invPow2 (k + 1))).mp hreg2
      have h4 := Q.add_le_add_left hle2.2 (a.seq n)
      rw [Q.add_sub_cancel] at h4
      have h5 := Q.add_le_add_left h4 (-Q.invPow2 (k + 1))
      rw [Q.add_comm (-Q.invPow2 (k + 1)) (a.seq n0),
          Q.add_comm (-Q.invPow2 (k + 1)) (a.seq n + Q.invPow2 (k + 1)),
          Q.add_neg_cancel_right] at h5
      have hk_step2 : Q.invPow2 (k + 1) ≤ a.seq n0 - Q.invPow2 (k + 1) := by
        have hle_reg : Q.invPow2 k - Q.invPow2 (k + 1) ≤ a.seq n0 - Q.invPow2 (k + 1) := by
          show Q.invPow2 k + -Q.invPow2 (k + 1) ≤ a.seq n0 + -Q.invPow2 (k + 1)
          rw [Q.add_comm (Q.invPow2 k), Q.add_comm (a.seq n0)]
          exact Q.add_le_add_left hgt'.1 _
        have hdiff : Q.invPow2 k - Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
          show Q.invPow2 k + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1)
          rw [← Q.invPow2_succ_add k, Q.add_neg_cancel_right]
        rw [hdiff] at hle_reg; exact hle_reg
      exact Q.le_trans hk_step2 h5
    · right
      refine ⟨k + 1, n0, fun n hn => ?_⟩
      change Q.invPow2 (k + 1) ≤ -a.seq n
      have habs : Q.abs (a.seq n0) = -a.seq n0 := by simp [Q.abs, hsign]
      rw [habs] at hgt'
      have hreg := Q.le_trans (a.reg n0 n hn) (Q.invPow2_mono hn0)
      rw [← Q.abs_neg] at hreg
      have hnegdiff : -(a.seq n0 - a.seq n) = -a.seq n0 - (-a.seq n) := by
        show -(a.seq n0 + -a.seq n) = -a.seq n0 + -(-a.seq n); rw [Q.neg_add]
      rw [hnegdiff] at hreg
      have hle2 := (Q.abs_le_iff (-a.seq n0 - -a.seq n) (Q.invPow2 (k + 1))).mp hreg
      have h4 := Q.add_le_add_left hle2.2 (-a.seq n)
      rw [Q.add_sub_cancel] at h4
      have h5 := Q.add_le_add_left h4 (-Q.invPow2 (k + 1))
      rw [Q.add_comm (-Q.invPow2 (k + 1)) (-a.seq n0),
          Q.add_comm (-Q.invPow2 (k + 1)) (-a.seq n + Q.invPow2 (k + 1)),
          Q.add_neg_cancel_right] at h5
      have hk_step2 : Q.invPow2 (k + 1) ≤ -a.seq n0 - Q.invPow2 (k + 1) := by
        have hle_reg : Q.invPow2 k - Q.invPow2 (k + 1) ≤ -a.seq n0 - Q.invPow2 (k + 1) := by
          show Q.invPow2 k + -Q.invPow2 (k + 1) ≤ -a.seq n0 + -Q.invPow2 (k + 1)
          rw [Q.add_comm (Q.invPow2 k), Q.add_comm (-a.seq n0)]
          exact Q.add_le_add_left hgt'.1 _
        have hdiff : Q.invPow2 k - Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
          show Q.invPow2 k + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1)
          rw [← Q.invPow2_succ_add k, Q.add_neg_cancel_right]
        rw [hdiff] at hle_reg; exact hle_reg
      exact Q.le_trans hk_step2 h5

theorem pos_not_neg {x : CReal} (hx : pos x) : ¬ pos (-x) := by
  intro hnx
  have h0 := pos_add hx hnx
  rw [add_neg_cancel] at h0
  exact not_pos_zero h0

theorem le_antisymm {x y : CReal} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  rcases trichotomy_pos (x - y) with h | h | h
  · calc x = (x - y) + y := by show x = (x + -y) + y; rw [add_assoc, neg_add_cancel, add_zero]
      _ = 0 + y := by rw [h]
      _ = y := zero_add y
  · exact absurd h hxy
  · have heq : -(x - y) = y - x := by
      show -(x + -y) = y + -x; rw [neg_add, neg_neg, add_comm]
    rw [heq] at h
    exact absurd h hyx

theorem le_total (x y : CReal) : x ≤ y ∨ y ≤ x := by
  by_cases h : pos (x - y)
  · right
    intro h2
    have heq : -(x - y) = y - x := by
      show -(x + -y) = y + -x; rw [neg_add, neg_neg, add_comm]
    rw [← heq] at h2
    exact pos_not_neg h h2
  · exact Or.inl h

theorem le_trans {x y z : CReal} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  intro hxz
  rcases trichotomy_pos (x - y) with h0 | h1 | h2
  · have hxy_eq : x = y := by
      calc x = (x - y) + y := by show x = (x + -y) + y; rw [add_assoc, neg_add_cancel, add_zero]
        _ = 0 + y := by rw [h0]
        _ = y := zero_add y
    rw [hxy_eq] at hxz; exact hyz hxz
  · exact hxy h1
  · have hdiff : z - x = (z - y) + (y - x) := by
      show z + -x = (z + -y) + (y + -x)
      rw [add_assoc, ← add_assoc (-y) y (-x), neg_add_cancel, zero_add]
    -- Wait: hxz : pos (x - z). And x - z = (x - y) + (y - z)!
    -- Actually, if y - x > 0 and x - z > 0, then y - z = (y - x) + (x - z) > 0!
    have heq : -(x - y) = y - x := by show -(x + -y) = y + -x; rw [neg_add, neg_neg, add_comm]
    rw [heq] at h2
    have hyz_pos : pos (y - z) := by
      have hyz_eq : y - z = (y - x) + (x - z) := by
        show y + -z = (y + -x) + (x + -z)
        rw [add_assoc, ← add_assoc (-x) x (-z), neg_add_cancel, zero_add]
      rw [hyz_eq]; exact pos_add h2 hxz
    exact hyz hyz_pos

theorem lt_of_pos_sub {x y : CReal} (h : pos (y - x)) : x < y := h

theorem le_of_lt {x y : CReal} (h : x < y) : x ≤ y := by
  intro hyx
  have h0 : pos ((y - x) + (x - y)) := pos_add h hyx
  have heq : (y - x) + (x - y) = 0 := by
    show (y + -x) + (x + -y) = 0
    rw [add_assoc, ← add_assoc (-x) x (-y), neg_add_cancel, zero_add, add_neg_cancel]
  rw [heq] at h0
  exact not_pos_zero h0

theorem sq_pos_of_ne_zero {x : CReal} (hx : x ≠ 0) : pos (x * x) := by
  rcases trichotomy_pos x with h0 | hp | hn
  · exact absurd h0 hx
  · exact pos_mul hp hp
  · have hsq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]; exact pos_mul hn hn

theorem ofQ_pos {q : Q} (hq : 0 < q) : pos (ofQ q) := by
  induction q using Quotient.ind with | _ a =>
  have h1 : (0 : Int) * ↑a.den ≤ a.num * ↑(1 : Nat) := hq.1
  have h2 : ¬ (a.num * ↑(1 : Nat) ≤ (0 : Int) * ↑a.den) := hq.2
  have ha : 0 < a.num := by omega
  have hden := a.den_pos
  have hp := Q.nat_le_pow2 a.den
  refine ⟨a.den, 0, fun n _ => ?_⟩
  change (1 : Int) * ↑a.den ≤ a.num * ↑(2^a.den : Nat)
  have hnum : (1 : Int) ≤ a.num := by omega
  have ha_le : (a.den : Int) ≤ (2^a.den : Nat) := by omega
  calc (1 : Int) * ↑a.den = ↑a.den := Int.one_mul _
    _ ≤ ↑(2^a.den : Nat) := ha_le
    _ = 1 * ↑(2^a.den : Nat) := (Int.one_mul _).symm
    _ ≤ a.num * ↑(2^a.den : Nat) := Int.mul_le_mul_of_nonneg_right hnum (by omega)

theorem ofQ_le {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  intro hpos
  rw [← ofQ_sub] at hpos
  rcases hpos with ⟨k, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  change Q.invPow2 k ≤ p - q at h1
  have hpq : p - q ≤ 0 := by
    show p + -q ≤ 0
    have := Q.add_le_add_left h (-q)
    rw [Q.add_comm (-q) p, Q.add_comm (-q) q, Q.add_neg_cancel] at this
    exact this
  have hk0 := Q.le_trans h1 hpq
  exact (Q.invPow2_pos k).2 hk0

theorem invPow2_le_of_pos {x : CReal} (hx : pos x) : ∃ k : Nat, ofQ (Q.invPow2 k) < x := by
  induction x using Quotient.ind with | _ a =>
  rcases hx with ⟨k, N, hN⟩
  refine ⟨k + 1, ?_⟩
  show pos (add (Quotient.mk setoidRawR a : CReal) (neg (ofQ (Q.invPow2 (k + 1)))))
  refine ⟨k + 1, N, fun n hn => ?_⟩
  change Q.invPow2 (k + 1) ≤ a.seq (n + 1) + -Q.invPow2 (k + 1)
  have ha := hN (n + 1) (Nat.le_succ_of_le hn)
  have hsub := Q.add_le_add_left ha (-Q.invPow2 (k + 1))
  rw [Q.add_comm (-Q.invPow2 (k + 1)) (Q.invPow2 k),
      ← Q.invPow2_succ_add k, Q.add_neg_cancel_right] at hsub
  rw [Q.add_comm] at hsub
  exact hsub

end CReal

namespace Q

theorem mul_inv_self_of_pos {x : Q} (hx : 0 < x) : x * inv x = 1 :=
  mul_inv_cancel x (fun h => by rw [h] at hx; exact hx.2 (le_refl 0))

theorem inv_pos_of_pos {x : Q} (hx : 0 < x) : 0 < inv x := by
  have hne : x ≠ 0 := fun h => by rw [h] at hx; exact hx.2 (le_refl 0)
  have h1 := mul_inv_cancel x hne
  rcases le_total 0 (inv x) with hle | hle
  · refine ⟨hle, fun hle0 => ?_⟩
    have hinv0 : inv x = 0 := le_antisymm hle0 hle
    rw [hinv0, mul_zero] at h1
    exact zero_ne_one h1
  · exfalso
    have hnx := nonneg_neg_of_le_zero hle
    have hmul : 0 ≤ x * (-inv x) := mul_nonneg hx.1 hnx
    rw [mul_comm x (-inv x), neg_mul, mul_comm (inv x) x, h1] at hmul
    have : (1 : Q) ≤ 0 := by
      have := add_le_add_left hmul 1
      rw [add_zero, add_neg_cancel] at this; exact this
    exact zero_ne_one (le_antisymm (by decide) this)

theorem inv_le_inv_of_pos {a b : Q} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := ⟨le_trans ha.1 hab, fun hba => ha.2 (le_trans hab hba)⟩
  have hia := inv_pos_of_pos ha
  have hib := inv_pos_of_pos hb
  have h1 : inv a * (inv b * a) ≤ inv a * (inv b * b) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hib.1) hia.1
  rw [mul_comm (inv b) b, mul_inv_self_of_pos hb, mul_one] at h1
  rw [mul_comm (inv b) a, ← mul_assoc, mul_comm (inv a) a, mul_inv_self_of_pos ha, one_mul] at h1
  exact h1

theorem inv_invPow2 (k : Nat) : inv (invPow2 k) = ofInt (2^k : Nat) := by
  have h : invPow2 k * ofInt (2^k : Nat) = 1 := by
    apply Quotient.sound
    show QImpl.eqv (QImpl.mulRaw ⟨1, 2^k, Nat.pow_pos (by decide)⟩ ⟨(2^k : Nat), 1, Nat.one_pos⟩) ⟨1, 1, Nat.one_pos⟩
    unfold QImpl.eqv QImpl.mulRaw
    simp [Int.mul_comm]
  have hne : invPow2 k ≠ 0 := fun h0 => (invPow2_pos k).2 (by rw [h0]; exact le_refl 0)
  calc inv (invPow2 k) = 1 * inv (invPow2 k) := (one_mul _).symm
    _ = (ofInt (2^k : Nat) * invPow2 k) * inv (invPow2 k) := by rw [mul_comm (ofInt _), h]
    _ = ofInt (2^k : Nat) * (invPow2 k * inv (invPow2 k)) := mul_assoc _ _ _
    _ = ofInt (2^k : Nat) * 1 := by rw [mul_inv_cancel _ hne]
    _ = ofInt (2^k : Nat) := mul_one _

theorem inv_diff (a b : Q) (ha : a ≠ 0) (hb : b ≠ 0) :
    inv a - inv b = (b - a) * (inv a * inv b) := by
  have h1 : (inv a - inv b) * (a * b) = b - a := by
    show (inv a + -inv b) * (a * b) = b + -a
    rw [right_distrib, neg_mul]
    have t1 : inv a * (a * b) = b := by
      rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a ha, one_mul]
    have t2 : inv b * (a * b) = a := by
      rw [mul_comm a b, ← mul_assoc, mul_comm (inv b) b, mul_inv_cancel b hb, one_mul]
    rw [t1, t2]
  calc inv a - inv b = (inv a - inv b) * 1 := (mul_one _).symm
    _ = (inv a - inv b) * ((a * b) * (inv a * inv b)) := by
        have hinv : (a * b) * (inv a * inv b) = 1 := by
          calc (a * b) * (inv a * inv b) = (a * inv a) * (b * inv b) := by ac_rfl
            _ = 1 * 1 := by rw [mul_inv_cancel a ha, mul_inv_cancel b hb]
            _ = 1 := mul_one 1
        rw [hinv]
    _ = ((inv a - inv b) * (a * b)) * (inv a * inv b) := (mul_assoc _ _ _).symm
    _ = (b - a) * (inv a * inv b) := by rw [h1]

end Q

namespace CReal

open RImpl

theorem inv_pos {x : CReal} (hx : pos x) : ∃ y : CReal, x * y = 1 := by
  induction x using Quotient.ind with | _ a =>
  rcases hx with ⟨k0, N0, hN0⟩
  let shift := N0 + 2 * k0
  have h_inv_le : ∀ m : Nat, N0 ≤ m → Q.abs (Q.inv (a.seq m)) ≤ Q.ofInt (2^k0 : Nat) := by
    intro m hm
    have ham : Q.invPow2 k0 ≤ a.seq m := hN0 m hm
    have hap : 0 < a.seq m := ⟨Q.le_trans (Q.invPow2_nonneg k0) ham,
      fun ha0 => (Q.invPow2_pos k0).2 (Q.le_trans ham ha0)⟩
    have hip := Q.inv_pos_of_pos hap
    have hle := Q.inv_le_inv_of_pos (Q.invPow2_pos k0) ham
    rw [Q.inv_invPow2] at hle
    have habs : Q.abs (Q.inv (a.seq m)) = Q.inv (a.seq m) := by simp [Q.abs, hip.1]
    rw [habs]; exact hle
  have b_reg : ∀ n m : Nat, n ≤ m →
      Q.abs (Q.inv (a.seq (n + shift)) - Q.inv (a.seq (m + shift))) ≤ Q.invPow2 n := by
    intro n m hnm
    have hn0 : N0 ≤ n + shift := by omega
    have hm0 : N0 ≤ m + shift := by omega
    have hne1 : a.seq (n + shift) ≠ 0 := fun h => by
      have := hN0 (n + shift) hn0; rw [h] at this; exact (Q.invPow2_pos k0).2 this
    have hne2 : a.seq (m + shift) ≠ 0 := fun h => by
      have := hN0 (m + shift) hm0; rw [h] at this; exact (Q.invPow2_pos k0).2 this
    rw [Q.inv_diff _ _ hne1 hne2, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm (a.seq (m + shift))]
    have hreg := a.reg (n + shift) (m + shift) (Nat.add_le_add_right hnm shift)
    have h1 := h_inv_le (n + shift) hn0
    have h2 := h_inv_le (m + shift) hm0
    have h12 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) h1 h2
    rw [← Q.abs_mul] at h12
    have hprod := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hreg h12
    rw [Q.abs_mul] at hprod
    have hpow : Q.invPow2 (n + shift) = Q.invPow2 n * Q.invPow2 N0 * Q.invPow2 (2 * k0) := by
      rw [Q.invPow2_mul_invPow2, Q.invPow2_mul_invPow2]
      congr 1; omega
    have h2k : Q.invPow2 (2 * k0) * (Q.ofInt (2^k0 : Nat) * Q.ofInt (2^k0 : Nat)) = 1 := by
      have hpow2 : (2 * k0) = k0 + k0 := by omega
      rw [hpow2, ← Q.invPow2_mul_invPow2]
      have hi : Q.invPow2 k0 * Q.ofInt (2^k0 : Nat) = 1 := by
        rw [← Q.inv_invPow2]; exact Q.mul_inv_self_of_pos (Q.invPow2_pos k0)
      calc (Q.invPow2 k0 * Q.invPow2 k0) * (Q.ofInt (2^k0 : Nat) * Q.ofInt (2^k0 : Nat))
          = (Q.invPow2 k0 * Q.ofInt (2^k0 : Nat)) * (Q.invPow2 k0 * Q.ofInt (2^k0 : Nat)) := by ac_rfl
        _ = 1 * 1 := by rw [hi]
        _ = 1 := Q.mul_one 1
    have hN0_le : Q.invPow2 N0 ≤ 1 := by
      have : Q.invPow2 N0 ≤ Q.invPow2 0 := Q.invPow2_mono (Nat.zero_le N0)
      have h01 : Q.invPow2 0 = 1 := Quotient.sound (by show QImpl.eqv ⟨1, 2^0, _⟩ ⟨1, 1, _⟩; unfold QImpl.eqv; simp)
      rw [h01] at this; exact this
    calc Q.abs (a.seq (n + shift) - a.seq (m + shift)) *
           (Q.abs (Q.inv (a.seq (n + shift))) * Q.abs (Q.inv (a.seq (m + shift))))
        ≤ Q.invPow2 (n + shift) * (Q.ofInt (2^k0 : Nat) * Q.ofInt (2^k0 : Nat)) := hprod
      _ = (Q.invPow2 n * Q.invPow2 N0) * (Q.invPow2 (2 * k0) * (Q.ofInt (2^k0 : Nat) * Q.ofInt (2^k0 : Nat))) := by
          rw [hpow]; ac_rfl
      _ = Q.invPow2 n * Q.invPow2 N0 := by rw [h2k, Q.mul_one]
      _ ≤ Q.invPow2 n * 1 := Q.mul_le_mul_of_nonneg_left hN0_le (Q.invPow2_nonneg n)
      _ = Q.invPow2 n := Q.mul_one _
  let b : RawR := ⟨fun n => Q.inv (a.seq (n + shift)), b_reg⟩
  refine ⟨Quotient.mk setoidRawR b, ?_⟩
  apply Quotient.sound
  intro k
  let s := mulShift a b
  rcases invPow2_mul_nat_bound (2^(2*k0)) k with ⟨m, hm⟩
  refine ⟨Nat.max m N0, fun n hn => ?_⟩
  have hnm : m ≤ n := Nat.le_trans (Nat.le_max_left m N0) hn
  have hn0 : N0 ≤ n + s := Nat.le_trans (Nat.le_max_right m N0) (Nat.le_trans hn (Nat.le_add_right n s))
  change Q.abs (a.seq (n + s) * Q.inv (a.seq (n + s + shift)) - 1) ≤ Q.invPow2 k
  have hne : a.seq (n + s + shift) ≠ 0 := fun h => by
    have := hN0 (n + s + shift) (by omega); rw [h] at this; exact (Q.invPow2_pos k0).2 this
  have heq : a.seq (n + s) * Q.inv (a.seq (n + s + shift)) - 1 =
             (a.seq (n + s) - a.seq (n + s + shift)) * Q.inv (a.seq (n + s + shift)) := by
    show a.seq (n + s) * Q.inv (a.seq (n + s + shift)) + -1 =
         (a.seq (n + s) + -a.seq (n + s + shift)) * Q.inv (a.seq (n + s + shift))
    rw [Q.right_distrib, Q.neg_mul, Q.mul_inv_cancel _ hne]
  rw [heq, Q.abs_mul]
  have hdiff := Q.le_trans (reg_shift a (n + s) shift) (Q.invPow2_mono (Nat.le_trans hnm (Nat.le_add_right n s)))
  rw [Q.abs_sub_comm] at hdiff
  have hinv := h_inv_le (n + s + shift) (by omega)
  have h2k_bnd : Q.ofInt (2^k0 : Nat) ≤ Q.ofInt (2^(2*k0) : Nat) := by
    rw [← Q.ofInt_le]
    have : 2^k0 ≤ 2^(2*k0) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hprod := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) (Q.le_trans hinv h2k_bnd) hdiff
  rw [Q.mul_comm] at hprod
  exact Q.le_trans hprod hm

-- Bisection construction
section Bisect

def bisectStep (P : Q → Prop) [DecidablePred P] (p : Q × Q) : Q × Q :=
  let mid := (p.1 + p.2) * Q.inv 2
  if P mid then (mid, p.2) else (p.1, mid)

def bisect (P : Q → Prop) [DecidablePred P] (a b : Q) : Nat → Q × Q
  | 0 => (a, b)
  | n + 1 => bisectStep P (bisect P a b n)

theorem Q.half_pos : (0 : Q) < Q.inv 2 := Q.inv_pos_of_pos (by decide)

theorem Q.half_add_half : Q.inv 2 + Q.inv 2 = 1 := by
  have h2 : (2 : Q) ≠ 0 := by decide
  rw [← Q.one_mul (Q.inv 2), ← Q.right_distrib]
  have h11 : (1 : Q) + 1 = 2 := by decide
  rw [h11, Q.mul_inv_cancel _ h2]

theorem Q.mul_half_add (x y : Q) : x * Q.inv 2 + y * Q.inv 2 = (x + y) * Q.inv 2 :=
  (Q.right_distrib x y (Q.inv 2)).symm

theorem Q.two_mul_half (x : Q) : (x + x) * Q.inv 2 = x := by
  calc (x + x) * Q.inv 2 = x * Q.inv 2 + x * Q.inv 2 := Q.right_distrib x x (Q.inv 2)
    _ = x * (Q.inv 2 + Q.inv 2) := (Q.left_distrib x (Q.inv 2) (Q.inv 2)).symm
    _ = x * 1 := by rw [Q.half_add_half]
    _ = x := Q.mul_one x

theorem Q.le_mid {lo hi : Q} (h : lo ≤ hi) : lo ≤ (lo + hi) * Q.inv 2 := by
  calc lo = (lo + lo) * Q.inv 2 := (Q.two_mul_half lo).symm
    _ ≤ (lo + hi) * Q.inv 2 := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_left h lo) Q.half_pos.1

theorem Q.mid_le {lo hi : Q} (h : lo ≤ hi) : (lo + hi) * Q.inv 2 ≤ hi := by
  calc (lo + hi) * Q.inv 2 ≤ (hi + hi) * Q.inv 2 := by
        apply Q.mul_le_mul_of_nonneg_right _ Q.half_pos.1
        rw [Q.add_comm lo hi, Q.add_comm hi hi]
        exact Q.add_le_add_left h hi
    _ = hi := Q.two_mul_half hi

theorem bisect_lo_le_hi (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b) :
    ∀ n : Nat, (bisect P a b n).1 ≤ (bisect P a b n).2
  | 0 => hab
  | n + 1 => by
    have ih := bisect_lo_le_hi P a b hab n
    change (bisectStep P (bisect P a b n)).1 ≤ (bisectStep P (bisect P a b n)).2
    unfold bisectStep; dsimp only
    split
    · exact Q.mid_le ih
    · exact Q.le_mid ih

theorem bisect_hi_sub_lo (P : Q → Prop) [DecidablePred P] (a b : Q) :
    ∀ n : Nat, (bisect P a b n).2 - (bisect P a b n).1 = (b - a) * Q.invPow2 n
  | 0 => by
    have h0 : Q.invPow2 0 = 1 := Quotient.sound (by show QImpl.eqv ⟨1, 2^0, _⟩ ⟨1, 1, _⟩; unfold QImpl.eqv; simp)
    change b - a = (b - a) * Q.invPow2 0
    rw [h0, Q.mul_one]
  | n + 1 => by
    have ih := bisect_hi_sub_lo P a b n
    change (bisectStep P (bisect P a b n)).2 - (bisectStep P (bisect P a b n)).1 =
           (b - a) * Q.invPow2 (n + 1)
    unfold bisectStep; dsimp only
    have hhalf : Q.inv 2 = Q.invPow2 1 := Quotient.sound (by
      show QImpl.eqv (QImpl.invRaw ⟨2, 1, Nat.one_pos⟩) ⟨1, 2^1, Nat.pow_pos (by decide)⟩
      unfold QImpl.eqv QImpl.invRaw; decide)
    have hpow : Q.invPow2 n * Q.inv 2 = Q.invPow2 (n + 1) := by
      rw [hhalf, Q.invPow2_mul_invPow2]
    have hsplit : ∀ lo hi : Q, (hi - (lo + hi) * Q.inv 2 = (hi - lo) * Q.inv 2) ∧
                                ((lo + hi) * Q.inv 2 - lo = (hi - lo) * Q.inv 2) := by
      intro lo hi
      constructor
      · calc hi - (lo + hi) * Q.inv 2
            = (hi + hi) * Q.inv 2 - (lo + hi) * Q.inv 2 := by rw [Q.two_mul_half hi]
          _ = (hi + hi) * Q.inv 2 + (-(lo + hi)) * Q.inv 2 := by
              show _ + -((lo + hi) * Q.inv 2) = _; rw [Q.neg_mul]
          _ = ((hi + hi) + -(lo + hi)) * Q.inv 2 := (Q.right_distrib _ _ _).symm
          _ = (hi - lo) * Q.inv 2 := by
              congr 1; show (hi + hi) + -(lo + hi) = hi + -lo
              rw [Q.neg_add]
              calc hi + hi + (-lo + -hi) = (hi + -hi) + (hi + -lo) := by ac_rfl
                _ = hi + -lo := by rw [Q.add_neg_cancel, Q.zero_add]
      · calc (lo + hi) * Q.inv 2 - lo
            = (lo + hi) * Q.inv 2 - (lo + lo) * Q.inv 2 := by rw [Q.two_mul_half lo]
          _ = (lo + hi) * Q.inv 2 + (-(lo + lo)) * Q.inv 2 := by
              show _ + -((lo + lo) * Q.inv 2) = _; rw [Q.neg_mul]
          _ = ((lo + hi) + -(lo + lo)) * Q.inv 2 := (Q.right_distrib _ _ _).symm
          _ = (hi - lo) * Q.inv 2 := by
              congr 1; show (lo + hi) + -(lo + lo) = hi + -lo
              rw [Q.neg_add]
              calc lo + hi + (-lo + -lo) = (lo + -lo) + (hi + -lo) := by ac_rfl
                _ = hi + -lo := by rw [Q.add_neg_cancel, Q.zero_add]
    split
    · rw [(hsplit _ _).1, ih, Q.mul_assoc, hpow]
    · rw [(hsplit _ _).2, ih, Q.mul_assoc, hpow]

theorem bisect_lo_mono_step (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b) (n : Nat) :
    (bisect P a b n).1 ≤ (bisect P a b (n + 1)).1 := by
  have h := bisect_lo_le_hi P a b hab n
  change (bisect P a b n).1 ≤ (bisectStep P (bisect P a b n)).1
  unfold bisectStep; dsimp only
  split
  · exact Q.le_mid h
  · exact Q.le_refl _

theorem bisect_hi_anti_step (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b) (n : Nat) :
    (bisect P a b (n + 1)).2 ≤ (bisect P a b n).2 := by
  have h := bisect_lo_le_hi P a b hab n
  change (bisectStep P (bisect P a b n)).2 ≤ (bisect P a b n).2
  unfold bisectStep; dsimp only
  split
  · exact Q.le_refl _
  · exact Q.mid_le h

theorem bisect_lo_mono (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    {n m : Nat} (hnm : n ≤ m) : (bisect P a b n).1 ≤ (bisect P a b m).1 := by
  induction m with
  | zero => have h0 : n = 0 := by omega
            rw [h0]; exact Q.le_refl _
  | succ k ih =>
    by_cases hnk : n ≤ k
    · exact Q.le_trans (ih hnk) (bisect_lo_mono_step P a b hab k)
    · have hk1 : n = k + 1 := by omega
      rw [hk1]; exact Q.le_refl _

theorem bisect_hi_anti (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    {n m : Nat} (hnm : n ≤ m) : (bisect P a b m).2 ≤ (bisect P a b n).2 := by
  induction m with
  | zero => have h0 : n = 0 := by omega
            rw [h0]; exact Q.le_refl _
  | succ k ih =>
    by_cases hnk : n ≤ k
    · exact Q.le_trans (bisect_hi_anti_step P a b hab k) (ih hnk)
    · have hk1 : n = k + 1 := by omega
      rw [hk1]; exact Q.le_refl _

theorem bisect_P_lo (P : Q → Prop) [DecidablePred P] (a b : Q) (ha : P a) :
    ∀ n : Nat, P (bisect P a b n).1
  | 0 => ha
  | n + 1 => by
    have ih := bisect_P_lo P a b ha n
    change P (bisectStep P (bisect P a b n)).1
    unfold bisectStep; dsimp only
    split
    · assumption
    · exact ih

theorem bisect_not_P_hi (P : Q → Prop) [DecidablePred P] (a b : Q) (hb : ¬ P b) :
    ∀ n : Nat, ¬ P (bisect P a b n).2
  | 0 => hb
  | n + 1 => by
    have ih := bisect_not_P_hi P a b hb n
    change ¬ P (bisectStep P (bisect P a b n)).2
    unfold bisectStep; dsimp only
    split
    · exact ih
    · assumption

theorem q_abs_sub_le_of_le {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) :
    Q.abs (x - y) ≤ z - x := by
  have hyx_pos := Q.sub_nonneg_of_le hxy
  have hxy_neg : -(x - y) = y - x := by
    show -(x + -y) = y + -x; rw [Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [← Q.abs_neg, hxy_neg]
  have habs : Q.abs (y - x) = y - x := by simp [Q.abs, hyx_pos]
  rw [habs]
  show y + -x ≤ z + -x
  rw [Q.add_comm y (-x), Q.add_comm z (-x)]
  exact Q.add_le_add_left hyz (-x)

def bisectLoRaw (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    (B : Nat) (hB : b - a ≤ Q.ofInt B) : RawR where
  seq n := (bisect P a b (n + B)).1
  reg n m hnm := by
    have hlo_le : (bisect P a b (n + B)).1 ≤ (bisect P a b (m + B)).1 :=
      bisect_lo_mono P a b hab (Nat.add_le_add_right hnm B)
    have hm_hi : (bisect P a b (m + B)).1 ≤ (bisect P a b (m + B)).2 :=
      bisect_lo_le_hi P a b hab (m + B)
    have hhi_anti : (bisect P a b (m + B)).2 ≤ (bisect P a b (n + B)).2 :=
      bisect_hi_anti P a b hab (Nat.add_le_add_right hnm B)
    have hle_diff := q_abs_sub_le_of_le hlo_le (Q.le_trans hm_hi hhi_anti)
    rw [bisect_hi_sub_lo] at hle_diff
    have hpow : Q.invPow2 (n + B) = Q.invPow2 B * Q.invPow2 n := by
      rw [Q.invPow2_mul_invPow2, Nat.add_comm]
    rw [hpow, ← Q.mul_assoc] at hle_diff
    have hb_mul : (b - a) * Q.invPow2 B ≤ 1 := by
      have hb1 := Q.mul_le_mul_of_nonneg_right hB (Q.invPow2_nonneg B)
      have hb2 : Q.ofInt B * Q.invPow2 B ≤ 1 := by
        change ((B : Int) * (1 : Int)) * ↑(1 : Nat) ≤ (1 : Int) * ↑(1 * 2^B : Nat)
        simp only [Int.mul_one, Int.one_mul, Int.natCast_mul]
        have := Q.nat_le_pow2 B; omega
      exact Q.le_trans hb1 hb2
    have hfin := Q.mul_le_mul_of_nonneg_right hb_mul (Q.invPow2_nonneg n)
    rw [Q.one_mul] at hfin
    exact Q.le_trans hle_diff hfin

def bisectHiRaw (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    (B : Nat) (hB : b - a ≤ Q.ofInt B) : RawR where
  seq n := (bisect P a b (n + B)).2
  reg n m hnm := by
    have hlo_le : (bisect P a b (n + B)).1 ≤ (bisect P a b (m + B)).1 :=
      bisect_lo_mono P a b hab (Nat.add_le_add_right hnm B)
    have hm_hi : (bisect P a b (m + B)).1 ≤ (bisect P a b (m + B)).2 :=
      bisect_lo_le_hi P a b hab (m + B)
    have hhi_anti : (bisect P a b (m + B)).2 ≤ (bisect P a b (n + B)).2 :=
      bisect_hi_anti P a b hab (Nat.add_le_add_right hnm B)
    have hlo_m_hi_n : (bisect P a b (n + B)).1 ≤ (bisect P a b (m + B)).2 :=
      Q.le_trans hlo_le hm_hi
    have hsub_le : (bisect P a b (n + B)).2 - (bisect P a b (m + B)).2 ≤
                   (bisect P a b (n + B)).2 - (bisect P a b (n + B)).1 := by
      show (bisect P a b (n + B)).2 + -(bisect P a b (m + B)).2 ≤
           (bisect P a b (n + B)).2 + -(bisect P a b (n + B)).1
      exact Q.add_le_add_left (Q.neg_le_neg hlo_m_hi_n) _
    have hdiff_pos := Q.sub_nonneg_of_le hhi_anti
    have habs : Q.abs ((bisect P a b (n + B)).2 - (bisect P a b (m + B)).2) =
                (bisect P a b (n + B)).2 - (bisect P a b (m + B)).2 := by simp [Q.abs, hdiff_pos]
    rw [habs]
    have hle2 := Q.le_trans hsub_le (by rw [bisect_hi_sub_lo]; exact Q.le_refl _)
    have hpow : Q.invPow2 (n + B) = Q.invPow2 B * Q.invPow2 n := by
      rw [Q.invPow2_mul_invPow2, Nat.add_comm]
    rw [hpow, ← Q.mul_assoc] at hle2
    have hb_mul : (b - a) * Q.invPow2 B ≤ 1 := by
      have hb1 := Q.mul_le_mul_of_nonneg_right hB (Q.invPow2_nonneg B)
      have hb2 : Q.ofInt B * Q.invPow2 B ≤ 1 := by
        change ((B : Int) * (1 : Int)) * ↑(1 : Nat) ≤ (1 : Int) * ↑(1 * 2^B : Nat)
        simp only [Int.mul_one, Int.one_mul, Int.natCast_mul]
        have := Q.nat_le_pow2 B; omega
      exact Q.le_trans hb1 hb2
    have hfin := Q.mul_le_mul_of_nonneg_right hb_mul (Q.invPow2_nonneg n)
    rw [Q.one_mul] at hfin
    exact Q.le_trans hle2 hfin

theorem bisect_lo_eq_hi (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    (B : Nat) (hB : b - a ≤ Q.ofInt B) :
    mkR (bisectLoRaw P a b hab B hB) = mkR (bisectHiRaw P a b hab B hB) := by
  apply Quotient.sound
  intro k; refine ⟨k, fun n hn => ?_⟩
  change Q.abs ((bisect P a b (n + B)).1 - (bisect P a b (n + B)).2) ≤ Q.invPow2 k
  rw [Q.abs_sub_comm]
  have hle := bisect_lo_le_hi P a b hab (n + B)
  have hpos := Q.sub_nonneg_of_le hle
  have habs : Q.abs ((bisect P a b (n + B)).2 - (bisect P a b (n + B)).1) =
              (bisect P a b (n + B)).2 - (bisect P a b (n + B)).1 := by simp [Q.abs, hpos]
  rw [habs, bisect_hi_sub_lo]
  have hpow : Q.invPow2 (n + B) = Q.invPow2 B * Q.invPow2 n := by
    rw [Q.invPow2_mul_invPow2, Nat.add_comm]
  rw [hpow, ← Q.mul_assoc]
  have hb_mul : (b - a) * Q.invPow2 B ≤ 1 := by
    have hb1 := Q.mul_le_mul_of_nonneg_right hB (Q.invPow2_nonneg B)
    have hb2 : Q.ofInt B * Q.invPow2 B ≤ 1 := by
      change ((B : Int) * (1 : Int)) * ↑(1 : Nat) ≤ (1 : Int) * ↑(1 * 2^B : Nat)
      simp only [Int.mul_one, Int.one_mul, Int.natCast_mul]
      have := Q.nat_le_pow2 B; omega
    exact Q.le_trans hb1 hb2
  have hfin := Q.mul_le_mul_of_nonneg_right hb_mul (Q.invPow2_nonneg n)
  rw [Q.one_mul] at hfin
  exact Q.le_trans hfin (Q.invPow2_mono hn)

end Bisect

end CReal


namespace CReal

open RImpl

-- Helper order lemmas on CReal
instance : Trans (· ≤ · : CReal → CReal → Prop) (· ≤ ·) (· ≤ ·) := ⟨@le_trans⟩

theorem sub_nonneg_of_le {a b : CReal} (h : a ≤ b) : 0 ≤ b - a := by
  intro hpos
  have heq : 0 - (b - a) = a - b := by
    show 0 + -(b + -a) = a + -b
    rw [zero_add, neg_add, neg_neg, add_comm]
  rw [heq] at hpos
  exact h hpos

theorem add_le_add_left {x y : CReal} (h : x ≤ y) (z : CReal) : z + x ≤ z + y := by
  intro hpos
  have heq : (z + x) - (z + y) = x - y := by
    show (z + x) + -(z + y) = x + -y
    rw [neg_add]
    calc z + x + (-z + -y) = (z + -z) + (x + -y) := by ac_rfl
      _ = x + -y := by rw [add_neg_cancel, zero_add]
  rw [heq] at hpos
  exact h hpos

theorem add_le_add {a b c d : CReal} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := by
    rw [add_comm a c, add_comm b c]; exact add_le_add_left hab c
  have h2 : b + c ≤ b + d := add_le_add_left hcd b
  exact le_trans h1 h2

theorem mul_nonneg {x y : CReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases trichotomy_pos x with hx0 | hxp | hxn
  · rw [hx0, zero_mul]; exact le_refl 0
  · rcases trichotomy_pos y with hy0 | hyp | hyn
    · rw [hy0, mul_zero]; exact le_refl 0
    · exact le_of_lt ((pos_iff_zero_lt _).mp (pos_mul hxp hyp))
    · exfalso; apply hy
      have heq : 0 - y = -y := by show 0 + -y = -y; rw [zero_add]
      rw [heq]; exact hyn
  · exfalso; apply hx
    have heq : 0 - x = -x := by show 0 + -x = -x; rw [zero_add]
    rw [heq]; exact hxn

theorem mul_le_mul_of_nonneg_left {a b c : CReal} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  intro hpos
  have hba : 0 ≤ b - a := sub_nonneg_of_le h
  have hmul := mul_nonneg hc hba
  have heq : c * (b - a) = -(c * a - c * b) := by
    show c * (b + -a) = -(c * a + -(c * b))
    rw [left_distrib, mul_neg, neg_add, neg_neg, add_comm]
  rw [heq] at hmul
  apply hmul
  have heq2 : 0 - -(c * a - c * b) = c * a - c * b := by
    show 0 + -(-(c * a - c * b)) = c * a - c * b
    rw [zero_add, neg_neg]
  rw [heq2]; exact hpos

theorem mul_le_mul_of_nonneg_right {a b c : CReal} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul_nonneg {a b c d : CReal} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd (le_trans ha hab))

theorem le_of_bisect_lo (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    (B : Nat) (hB : b - a ≤ Q.ofInt B) (n : Nat) :
    ofQ (bisect P a b (n + B)).1 ≤ mkR (bisectLoRaw P a b hab B hB) := by
  intro hpos
  rcases hpos with ⟨k, N, hN⟩
  let m := Nat.max N n
  have hm_n : n ≤ m := Nat.le_max_right N n
  have hm_N : N ≤ m := Nat.le_max_left N n
  have h1 := hN m hm_N
  change Q.invPow2 k ≤ (bisect P a b (n + B)).1 - (bisect P a b (m + 1 + B)).1 at h1
  have hmono : (bisect P a b (n + B)).1 ≤ (bisect P a b (m + 1 + B)).1 :=
    bisect_lo_mono P a b hab (by omega)
  have hle0 : (bisect P a b (n + B)).1 - (bisect P a b (m + 1 + B)).1 ≤ 0 := by
    show (bisect P a b (n + B)).1 + -(bisect P a b (m + 1 + B)).1 ≤ 0
    have := Q.add_le_add_left hmono (-(bisect P a b (m + 1 + B)).1)
    rw [Q.add_comm (-(bisect P a b (m + 1 + B)).1), Q.neg_add_cancel] at this
    exact this
  exact (Q.invPow2_pos k).2 (Q.le_trans h1 hle0)

theorem bisect_hi_le (P : Q → Prop) [DecidablePred P] (a b : Q) (hab : a ≤ b)
    (B : Nat) (hB : b - a ≤ Q.ofInt B) (n : Nat) :
    mkR (bisectHiRaw P a b hab B hB) ≤ ofQ (bisect P a b (n + B)).2 := by
  intro hpos
  rcases hpos with ⟨k, N, hN⟩
  let m := Nat.max N n
  have hm_n : n ≤ m := Nat.le_max_right N n
  have h1 := hN m (Nat.le_max_left N n)
  change Q.invPow2 k ≤ (bisect P a b (m + 1 + B)).2 - (bisect P a b (n + B)).2 at h1
  have hanti : (bisect P a b (m + 1 + B)).2 ≤ (bisect P a b (n + B)).2 :=
    bisect_hi_anti P a b hab (by omega)
  have hle0 : (bisect P a b (m + 1 + B)).2 - (bisect P a b (n + B)).2 ≤ 0 := by
    show (bisect P a b (m + 1 + B)).2 + -(bisect P a b (n + B)).2 ≤ 0
    have := Q.add_le_add_left hanti (-(bisect P a b (n + B)).2)
    rw [Q.add_comm (-(bisect P a b (n + B)).2), Q.neg_add_cancel] at this
    exact this
  exact (Q.invPow2_pos k).2 (Q.le_trans h1 hle0)

theorem abs_le_zero_of_invPow2_bound (z : CReal) (C : Nat)
    (h1 : ∀ n : Nat, z ≤ ofQ (Q.ofInt C * Q.invPow2 n))
    (h2 : ∀ n : Nat, -ofQ (Q.ofInt C * Q.invPow2 n) ≤ z) : z = 0 := by
  rcases trichotomy_pos z with hz | hpos | hneg
  · exact hz
  · exfalso
    rcases invPow2_le_of_pos hpos with ⟨k, hk⟩
    rcases invPow2_mul_nat_bound C (k + 1) with ⟨m, hm⟩
    have hzm : z ≤ ofQ (Q.invPow2 (k + 1)) := le_trans (h1 m) (ofQ_le hm)
    have hlt : ofQ (Q.invPow2 (k + 1)) < ofQ (Q.invPow2 k) := by
      show pos (ofQ (Q.invPow2 k) - ofQ (Q.invPow2 (k + 1)))
      rw [← ofQ_sub]
      apply ofQ_pos
      have hdiff : Q.invPow2 k - Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
        show Q.invPow2 k + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1)
        rw [← Q.invPow2_succ_add k, Q.add_neg_cancel_right]
      rw [hdiff]; exact Q.invPow2_pos (k + 1)
    have hbad : ofQ (Q.invPow2 (k + 1)) < z := by
      show pos (z - ofQ (Q.invPow2 (k + 1)))
      have heq : z - ofQ (Q.invPow2 (k + 1)) =
                 (z - ofQ (Q.invPow2 k)) + (ofQ (Q.invPow2 k) - ofQ (Q.invPow2 (k + 1))) := by
        show z + -ofQ (Q.invPow2 (k + 1)) = (z + -ofQ (Q.invPow2 k)) + (ofQ (Q.invPow2 k) + -ofQ (Q.invPow2 (k + 1)))
        rw [add_assoc, ← add_assoc (-ofQ (Q.invPow2 k)), neg_add_cancel, zero_add]
      rw [heq]; exact pos_add hk hlt
    exact hzm hbad
  · exfalso
    rcases invPow2_le_of_pos hneg with ⟨k, hk⟩
    rcases invPow2_mul_nat_bound C (k + 1) with ⟨m, hm⟩
    have hm' : -z ≤ ofQ (Q.ofInt C * Q.invPow2 m) := by
      intro hpos2
      apply h2 m
      have heq : -ofQ (Q.ofInt C * Q.invPow2 m) - z = -z - ofQ (Q.ofInt C * Q.invPow2 m) := by
        show -ofQ (Q.ofInt C * Q.invPow2 m) + -z = -z + -ofQ (Q.ofInt C * Q.invPow2 m)
        rw [add_comm]
      rw [heq]; exact hpos2
    have hzm : -z ≤ ofQ (Q.invPow2 (k + 1)) := le_trans hm' (ofQ_le hm)
    have hlt : ofQ (Q.invPow2 (k + 1)) < ofQ (Q.invPow2 k) := by
      show pos (ofQ (Q.invPow2 k) - ofQ (Q.invPow2 (k + 1)))
      rw [← ofQ_sub]
      apply ofQ_pos
      have hdiff : Q.invPow2 k - Q.invPow2 (k + 1) = Q.invPow2 (k + 1) := by
        show Q.invPow2 k + -Q.invPow2 (k + 1) = Q.invPow2 (k + 1)
        rw [← Q.invPow2_succ_add k, Q.add_neg_cancel_right]
      rw [hdiff]; exact Q.invPow2_pos (k + 1)
    have hbad : ofQ (Q.invPow2 (k + 1)) < -z := by
      show pos (-z - ofQ (Q.invPow2 (k + 1)))
      have heq : -z - ofQ (Q.invPow2 (k + 1)) =
                 (-z - ofQ (Q.invPow2 k)) + (ofQ (Q.invPow2 k) - ofQ (Q.invPow2 (k + 1))) := by
        show -z + -ofQ (Q.invPow2 (k + 1)) = (-z + -ofQ (Q.invPow2 k)) + (ofQ (Q.invPow2 k) + -ofQ (Q.invPow2 (k + 1)))
        rw [add_assoc, ← add_assoc (-ofQ (Q.invPow2 k)), neg_add_cancel, zero_add]
      rw [heq]; exact pos_add hk hlt
    exact hzm hbad

theorem exists_nat_gt (x : CReal) : ∃ B : Nat, 2 ≤ B ∧ x ≤ ofQ (Q.ofInt B) := by
  induction x using Quotient.ind with | _ a =>
  let B := boundNat a + 2
  refine ⟨B, by omega, ?_⟩
  intro hpos
  rcases hpos with ⟨k, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  change Q.invPow2 k ≤ a.seq (N + 1) - Q.ofInt B at h1
  have hbnd := boundNat_spec a (N + 1)
  have ha_le := (Q.abs_le_iff _ _).mp hbnd
  have hsub : a.seq (N + 1) - Q.ofInt B ≤ 0 := by
    show a.seq (N + 1) + -Q.ofInt B ≤ 0
    have hleB : Q.ofInt (boundNat a) ≤ Q.ofInt B := by
      rw [← Q.ofInt_le]; omega
    have h2 := Q.le_trans ha_le.2 hleB
    have h3 := Q.add_le_add_left h2 (-Q.ofInt B)
    rw [Q.add_comm (-Q.ofInt B), Q.neg_add_cancel] at h3
    exact h3
  exact (Q.invPow2_pos k).2 (Q.le_trans h1 hsub)

theorem lt_of_le_of_lt {x y z : CReal} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  show pos (z - x)
  have hyx := sub_nonneg_of_le h1
  -- z - x = (z - y) + (y - x), and z - y > 0, y - x ≥ 0
  rcases trichotomy_pos (y - x) with h0 | hp | hn
  · have hxy : x = y := by
      calc x = 0 + x := (zero_add x).symm
        _ = (y - x) + x := by rw [h0]
        _ = y := by show (y + -x) + x = y; rw [add_assoc, neg_add_cancel, add_zero]
    rw [hxy]; exact h2
  · have heq : z - x = (z - y) + (y - x) := by
      show z + -x = (z + -y) + (y + -x)
      rw [add_assoc, ← add_assoc (-y) y (-x), neg_add_cancel, zero_add]
    rw [heq]; exact pos_add h2 hp
  · exfalso; apply hyx
    have heq : 0 - (y - x) = -(y - x) := by show 0 + -(y - x) = -(y - x); rw [zero_add]
    rw [heq]; exact hn

theorem lt_of_lt_of_le {x y z : CReal} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  show pos (z - x)
  have hzy := sub_nonneg_of_le h2
  rcases trichotomy_pos (z - y) with h0 | hp | hn
  · have hyz : y = z := by
      calc y = 0 + y := (zero_add y).symm
        _ = (z - y) + y := by rw [h0]
        _ = z := by show (z + -y) + y = z; rw [add_assoc, neg_add_cancel, add_zero]
    rw [← hyz]; exact h1
  · have heq : z - x = (z - y) + (y - x) := by
      show z + -x = (z + -y) + (y + -x)
      rw [add_assoc, ← add_assoc (-y) y (-x), neg_add_cancel, zero_add]
    rw [heq]; exact pos_add hp h1
  · exfalso; apply hzy
    have heq : 0 - (z - y) = -(z - y) := by show 0 + -(z - y) = -(z - y); rw [zero_add]
    rw [heq]; exact hn

theorem neg_le_neg {a b : CReal} (h : a ≤ b) : -b ≤ -a := by
  intro hpos
  apply h
  have heq : -b - -a = a - b := by
    show -b + -(-a) = a + -b; rw [neg_neg, add_comm]
  rw [← heq]; exact hpos

theorem sub_le_sub {a b c d : CReal} (hab : a ≤ b) (hdc : d ≤ c) : a - c ≤ b - d :=
  add_le_add hab (neg_le_neg hdc)

theorem Q.diff_sq_le (lo hi : Q) (B n : Nat) (hlo0 : 0 ≤ lo) (hle : lo ≤ hi) (hhiB : hi ≤ Q.ofInt B)
    (hdiff : hi - lo ≤ Q.ofInt B * Q.invPow2 n) :
    hi * hi - lo * lo ≤ Q.ofInt (2 * B * B) * Q.invPow2 n := by
  have hfac : hi * hi - lo * lo = (hi + lo) * (hi - lo) := by
    show hi * hi + -(lo * lo) = (hi + lo) * (hi + -lo)
    rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.mul_comm hi (-lo), Q.neg_mul,
        Q.mul_comm lo (-lo), Q.neg_mul]
    calc hi * hi + -(lo * lo)
        = (hi * hi + -(hi * lo)) + (lo * hi + -(lo * lo)) := by
          rw [Q.mul_comm lo hi, Q.add_assoc, ← Q.add_assoc (-(hi * lo)) (hi * lo),
              Q.neg_add_cancel, Q.zero_add]
      _ = (hi * hi + -(lo * hi)) + (lo * hi + -(lo * lo)) := by rw [Q.mul_comm lo hi]
  rw [hfac]
  have hhi0 : 0 ≤ hi := Q.le_trans hlo0 hle
  have hsum0 : 0 ≤ hi + lo := by
    have := Q.add_le_add hhi0 hlo0; rw [Q.add_zero] at this; exact this
  have hsum_le : hi + lo ≤ Q.ofInt (2 * B) := by
    have hloB := Q.le_trans hle hhiB
    have h2 := Q.add_le_add hhiB hloB
    have h2B : Q.ofInt B + Q.ofInt B = Q.ofInt (2 * B : Nat) := by
      rw [← Q.ofInt_add]; congr 1; omega
    rw [h2B] at h2; exact h2
  have hprod := Q.mul_le_mul_nonneg hsum0 (Q.sub_nonneg_of_le hle) hsum_le hdiff
  have h2BB : Q.ofInt (2 * B) * (Q.ofInt B * Q.invPow2 n) = Q.ofInt (2 * B * B) * Q.invPow2 n := by
    rw [← Q.mul_assoc, ← Q.ofInt_mul]
  rw [h2BB] at hprod
  exact hprod

theorem sqrt_pos {u : CReal} (hu : pos u) : ∃ s : CReal, pos s ∧ s * s = u := by
  rcases exists_nat_gt u with ⟨B, hB2, huB⟩
  let P : Q → Prop := fun q => ofQ (q * q) ≤ u
  letI : DecidablePred P := fun q => Classical.propDecidable (P q)
  have ha_le_b : (0 : Q) ≤ Q.ofInt B := by
    change Q.ofInt 0 ≤ Q.ofInt B; rw [← Q.ofInt_le]; omega
  have hB_diff : Q.ofInt B - 0 ≤ Q.ofInt B := by
    show Q.ofInt B + -0 ≤ Q.ofInt B; rw [Q.neg_zero, Q.add_zero]; exact Q.le_refl _
  have hPa : P 0 := by
    change ofQ ((0 : Q) * 0) ≤ u
    rw [Q.zero_mul]
    exact le_of_lt ((pos_iff_zero_lt u).mp hu)
  have hnotPb : ¬ P (Q.ofInt B) := by
    intro hle
    have hlt_BB : Q.ofInt B < Q.ofInt B * Q.ofInt B := by
      rw [← Q.ofInt_mul]
      have h2B : (B : Int) + 1 ≤ (B : Int) * (B : Int) := by
        have h2 : (2 : Int) ≤ B := by omega
        have hmul : (B : Int) * 2 ≤ (B : Int) * B := Int.mul_le_mul_of_nonneg_left h2 (by omega)
        omega
      refine ⟨(Q.ofInt_le _ _).mp (by omega), fun hc => ?_⟩
      have hc' : (B : Int) * B ≤ B := (Q.ofInt_le _ _).mpr hc
      omega
    have hdiff_pos : (0 : Q) < Q.ofInt B * Q.ofInt B - Q.ofInt B := by
      refine ⟨Q.sub_nonneg_of_le hlt_BB.1, fun hc => ?_⟩
      apply hlt_BB.2
      have h1 := Q.add_le_add_left hc (Q.ofInt B)
      rw [Q.add_zero, Q.add_sub_cancel] at h1
      exact h1
    have hu_lt : u < ofQ (Q.ofInt B * Q.ofInt B) :=
      lt_of_le_of_lt huB (by show pos (ofQ (Q.ofInt B * Q.ofInt B) - ofQ (Q.ofInt B)); rw [← ofQ_sub]; exact ofQ_pos hdiff_pos)
    exact hle hu_lt
  let s : CReal := Quotient.mk setoidRawR (bisectLoRaw P 0 (Q.ofInt B) ha_le_b B hB_diff)
  have hs_eq_hi : s = Quotient.mk setoidRawR (bisectHiRaw P 0 (Q.ofInt B) ha_le_b B hB_diff) :=
    bisect_lo_eq_hi P 0 (Q.ofInt B) ha_le_b B hB_diff
  have hs_nonneg : 0 ≤ s := by
    have h0_lo : (0 : Q) ≤ (bisect P 0 (Q.ofInt B) (0 + B)).1 :=
      bisect_lo_mono P 0 (Q.ofInt B) ha_le_b (Nat.zero_le _)
    exact le_trans (ofQ_le h0_lo) (le_of_bisect_lo P 0 (Q.ofInt B) ha_le_b B hB_diff 0)
  have hsq_eq : s * s - u = 0 := by
    apply abs_le_zero_of_invPow2_bound (s * s - u) (2 * B * B)
    · intro n
      let lo := (bisect P 0 (Q.ofInt B) (n + B)).1
      let hi := (bisect P 0 (Q.ofInt B) (n + B)).2
      have hs_hi : s ≤ ofQ hi := by
        rw [hs_eq_hi]; exact bisect_hi_le P 0 (Q.ofInt B) ha_le_b B hB_diff n
      have hlo0 := bisect_lo_mono P 0 (Q.ofInt B) ha_le_b (Nat.zero_le (n + B))
      have hle := bisect_lo_le_hi P 0 (Q.ofInt B) ha_le_b (n + B)
      have hhiB := bisect_hi_anti P 0 (Q.ofInt B) ha_le_b (Nat.zero_le (n + B))
      have hdiff_le : hi - lo ≤ Q.ofInt B * Q.invPow2 n := by
        change (bisect P 0 (Q.ofInt B) (n + B)).2 - (bisect P 0 (Q.ofInt B) (n + B)).1 ≤ _
        rw [bisect_hi_sub_lo]
        have hz : Q.ofInt B - 0 = Q.ofInt B := by show Q.ofInt B + -0 = Q.ofInt B; rw [Q.neg_zero, Q.add_zero]
        rw [hz]
        exact Q.mul_le_mul_of_nonneg_left (Q.invPow2_mono (Nat.le_add_right n B)) ha_le_b
      have hsq_hi : s * s ≤ ofQ (hi * hi) := by
        rw [ofQ_mul]; exact mul_le_mul_nonneg hs_nonneg hs_nonneg hs_hi hs_hi
      have hP_lo : ofQ (lo * lo) ≤ u := bisect_P_lo P 0 (Q.ofInt B) hPa (n + B)
      have hsub := sub_le_sub hsq_hi hP_lo
      rw [← ofQ_sub] at hsub
      exact le_trans hsub (ofQ_le (Q.diff_sq_le lo hi B n hlo0 hle hhiB hdiff_le))
    · intro n
      let lo := (bisect P 0 (Q.ofInt B) (n + B)).1
      let hi := (bisect P 0 (Q.ofInt B) (n + B)).2
      have hlo_s : ofQ lo ≤ s := le_of_bisect_lo P 0 (Q.ofInt B) ha_le_b B hB_diff n
      have hlo0 := bisect_lo_mono P 0 (Q.ofInt B) ha_le_b (Nat.zero_le (n + B))
      have hle := bisect_lo_le_hi P 0 (Q.ofInt B) ha_le_b (n + B)
      have hhiB := bisect_hi_anti P 0 (Q.ofInt B) ha_le_b (Nat.zero_le (n + B))
      have hdiff_le : hi - lo ≤ Q.ofInt B * Q.invPow2 n := by
        change (bisect P 0 (Q.ofInt B) (n + B)).2 - (bisect P 0 (Q.ofInt B) (n + B)).1 ≤ _
        rw [bisect_hi_sub_lo]
        have hz : Q.ofInt B - 0 = Q.ofInt B := by show Q.ofInt B + -0 = Q.ofInt B; rw [Q.neg_zero, Q.add_zero]
        rw [hz]
        exact Q.mul_le_mul_of_nonneg_left (Q.invPow2_mono (Nat.le_add_right n B)) ha_le_b
      have hsq_lo : ofQ (lo * lo) ≤ s * s := by
        rw [ofQ_mul]; exact mul_le_mul_nonneg (ofQ_le hlo0) (ofQ_le hlo0) hlo_s hlo_s
      have hnot_hi : ¬ P hi := bisect_not_P_hi P 0 (Q.ofInt B) hnotPb (n + B)
      have hu_hi : u ≤ ofQ (hi * hi) :=
        (le_total u (ofQ (hi * hi))).elim id (fun h => absurd h hnot_hi)
      have hsub := sub_le_sub hsq_lo hu_hi
      rw [← ofQ_sub] at hsub
      have hq_neg : -(Q.ofInt (2 * B * B) * Q.invPow2 n) ≤ lo * lo - hi * hi := by
        have h1 := Q.neg_le_neg (Q.diff_sq_le lo hi B n hlo0 hle hhiB hdiff_le)
        have hneg_eq : -(hi * hi - lo * lo) = lo * lo - hi * hi := by
          show -(hi * hi + -(lo * lo)) = lo * lo + -(hi * hi)
          rw [Q.neg_add, Q.neg_neg, Q.add_comm]
        rw [hneg_eq] at h1
        exact h1
      have h_neg := ofQ_le hq_neg
      rw [ofQ_neg] at h_neg
      exact le_trans h_neg hsub
  have hs_sq_eq : s * s = u := by
    calc s * s = (s * s - u) + u := by
          show s * s = (s * s + -u) + u; rw [add_assoc, neg_add_cancel, add_zero]
      _ = 0 + u := by rw [hsq_eq]
      _ = u := zero_add u
  have hs_pos : pos s := by
    rcases trichotomy_pos s with hs0 | hsp | hsn
    · exfalso
      rw [hs0, zero_mul] at hs_sq_eq
      rw [← hs_sq_eq] at hu
      exact not_pos_zero hu
    · exact hsp
    · exfalso; apply hs_nonneg
      have heq : 0 - s = -s := by show 0 + -s = -s; rw [zero_add]
      rw [heq]; exact hsn
  exact ⟨s, hs_pos, hs_sq_eq⟩

-- Construction of c1 = cos(2pi/11) and s1 = sin(2pi/11)
def fPolyQ (x : Q) : Q :=
  Q.ofInt 32 * (x*x*x*x*x) + Q.ofInt 16 * (x*x*x*x) -
  Q.ofInt 32 * (x*x*x) - Q.ofInt 12 * (x*x) + Q.ofInt 6 * x + 1

noncomputable def fPolyR (x : CReal) : CReal :=
  ofQ (Q.ofInt 32) * (x*x*x*x*x) + ofQ (Q.ofInt 16) * (x*x*x*x) -
  ofQ (Q.ofInt 32) * (x*x*x) - ofQ (Q.ofInt 12) * (x*x) + ofQ (Q.ofInt 6) * x + 1

theorem ofQ_fPoly (q : Q) : ofQ (fPolyQ q) = fPolyR (ofQ q) := by
  unfold fPolyQ fPolyR
  simp only [ofQ_add, ofQ_sub, ofQ_mul]
  rfl

noncomputable def rpow (x : CReal) : Nat → CReal
  | 0 => 1
  | k + 1 => rpow x k * x

theorem rpow_nonneg {x : CReal} (hx0 : 0 ≤ x) : ∀ k : Nat, 0 ≤ rpow x k
  | 0 => ofQ_le (by decide)
  | k + 1 => mul_nonneg (rpow_nonneg hx0 k) hx0

theorem rpow_le_one {x : CReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ k : Nat, rpow x k ≤ 1
  | 0 => le_refl 1
  | k + 1 => by
    have ih := rpow_le_one hx0 hx1 k
    have h1 := mul_le_mul_nonneg (rpow_nonneg hx0 k) hx0 ih hx1
    rw [one_mul] at h1; exact h1

theorem rpow_diff_bound {x y : CReal} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ∀ k : Nat, 0 ≤ rpow y k - rpow x k ∧ rpow y k - rpow x k ≤ ofQ (Q.ofInt k) * (y - x)
  | 0 => by
    have h0 : (1 : CReal) - 1 = 0 := add_neg_cancel 1
    simp only [rpow, h0]
    have hz : ofQ (Q.ofInt (0 : Nat)) = 0 := rfl
    rw [hz, zero_mul]
    exact ⟨le_refl 0, le_refl 0⟩
  | k + 1 => by
    rcases rpow_diff_bound hx0 hxy hy1 k with ⟨ih0, ihk⟩
    have hy0 := le_trans hx0 hxy
    have hsplit : rpow y (k + 1) - rpow x (k + 1) =
                  y * (rpow y k - rpow x k) + rpow x k * (y - x) := by
      show rpow y k * y + -(rpow x k * x) = y * (rpow y k + -rpow x k) + rpow x k * (y + -x)
      rw [left_distrib, left_distrib, mul_neg, mul_neg, mul_comm y (rpow y k), mul_comm y (rpow x k)]
      rw [add_assoc (rpow y k * y), ← add_assoc (-(rpow x k * y)) (rpow x k * y), neg_add_cancel, zero_add]
    rw [hsplit]
    have h1_nonneg := mul_nonneg hy0 ih0
    have h2_nonneg := mul_nonneg (rpow_nonneg hx0 k) (sub_nonneg_of_le hxy)
    have hsum0 := add_le_add h1_nonneg h2_nonneg
    rw [add_zero] at hsum0
    have h1_le : y * (rpow y k - rpow x k) ≤ 1 * (ofQ (Q.ofInt k) * (y - x)) :=
      mul_le_mul_nonneg hy0 ih0 hy1 ihk
    rw [one_mul] at h1_le
    have hx1 := le_trans hxy hy1
    have h2_le : rpow x k * (y - x) ≤ 1 * (y - x) :=
      mul_le_mul_nonneg (rpow_nonneg hx0 k) (sub_nonneg_of_le hxy) (rpow_le_one hx0 hx1 k) (le_refl _)
    rw [one_mul] at h2_le
    have hsum_le := add_le_add h1_le h2_le
    have hk1 : ofQ (Q.ofInt k) * (y - x) + (y - x) = ofQ (Q.ofInt (k + 1 : Nat)) * (y - x) := by
      have h1 : ofQ (Q.ofInt k) * (y - x) + (y - x) = (ofQ (Q.ofInt k) + ofQ 1) * (y - x) := by
        rw [right_distrib, show ofQ 1 * (y - x) = y - x from one_mul (y - x)]
      have hq : Q.ofInt k + 1 = Q.ofInt ((k + 1 : Nat) : Int) := (Q.ofInt_add k 1).symm
      rw [h1, ← ofQ_add, hq]
    rw [hk1] at hsum_le
    exact ⟨hsum0, hsum_le⟩

theorem fPolyR_lip {x y : CReal} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    -(ofQ (Q.ofInt 350) * (y - x)) ≤ fPolyR y - fPolyR x ∧
    fPolyR y - fPolyR x ≤ ofQ (Q.ofInt 350) * (y - x) := by
  have hx1 := le_trans hxy hy1
  have d1 := rpow_diff_bound hx0 hxy hy1 1
  have d2 := rpow_diff_bound hx0 hxy hy1 2
  have d3 := rpow_diff_bound hx0 hxy hy1 3
  have d4 := rpow_diff_bound hx0 hxy hy1 4
  have d5 := rpow_diff_bound hx0 hxy hy1 5
  have e1 : rpow y 1 - rpow x 1 = y - x := by simp [rpow, one_mul]
  have e2 : rpow y 2 - rpow x 2 = y * y - x * x := by simp [rpow, one_mul]
  have e3 : rpow y 3 - rpow x 3 = y * y * y - x * x * x := by simp [rpow, one_mul]
  have e4 : rpow y 4 - rpow x 4 = y * y * y * y - x * x * x * x := by simp [rpow, one_mul]
  have e5 : rpow y 5 - rpow x 5 = y * y * y * y * y - x * x * x * x * x := by simp [rpow, one_mul]
  rw [e1] at d1; rw [e2] at d2; rw [e3] at d3; rw [e4] at d4; rw [e5] at d5
  have hdiff_eq : fPolyR y - fPolyR x =
      (ofQ (Q.ofInt 32) * (y*y*y*y*y - x*x*x*x*x) + ofQ (Q.ofInt 16) * (y*y*y*y - x*x*x*x) + ofQ (Q.ofInt 6) * (y - x)) -
      (ofQ (Q.ofInt 32) * (y*y*y - x*x*x) + ofQ (Q.ofInt 12) * (y*y - x*x)) := by
    unfold fPolyR
    show (ofQ (Q.ofInt 32)*(y*y*y*y*y) + ofQ (Q.ofInt 16)*(y*y*y*y) + -(ofQ (Q.ofInt 32)*(y*y*y)) + -(ofQ (Q.ofInt 12)*(y*y)) + ofQ (Q.ofInt 6)*y + 1) +
         -(ofQ (Q.ofInt 32)*(x*x*x*x*x) + ofQ (Q.ofInt 16)*(x*x*x*x) + -(ofQ (Q.ofInt 32)*(x*x*x)) + -(ofQ (Q.ofInt 12)*(x*x)) + ofQ (Q.ofInt 6)*x + 1) =
         (ofQ (Q.ofInt 32)*(y*y*y*y*y + -(x*x*x*x*x)) + ofQ (Q.ofInt 16)*(y*y*y*y + -(x*x*x*x)) + ofQ (Q.ofInt 6)*(y + -x)) +
         -(ofQ (Q.ofInt 32)*(y*y*y + -(x*x*x)) + ofQ (Q.ofInt 12)*(y*y + -(x*x)))
    simp only [left_distrib, mul_neg, neg_add, neg_neg]
    calc ofQ (Q.ofInt 32)*(y*y*y*y*y) + ofQ (Q.ofInt 16)*(y*y*y*y) + -(ofQ (Q.ofInt 32)*(y*y*y)) + -(ofQ (Q.ofInt 12)*(y*y)) + ofQ (Q.ofInt 6)*y + 1 +
           (-(ofQ (Q.ofInt 32)*(x*x*x*x*x)) + -(ofQ (Q.ofInt 16)*(x*x*x*x)) + ofQ (Q.ofInt 32)*(x*x*x) + ofQ (Q.ofInt 12)*(x*x) + -(ofQ (Q.ofInt 6)*x) + -1)
        = (ofQ (Q.ofInt 32)*(y*y*y*y*y) + -(ofQ (Q.ofInt 32)*(x*x*x*x*x)) + (ofQ (Q.ofInt 16)*(y*y*y*y) + -(ofQ (Q.ofInt 16)*(x*x*x*x))) + (ofQ (Q.ofInt 6)*y + -(ofQ (Q.ofInt 6)*x))) +
          (-(ofQ (Q.ofInt 32)*(y*y*y)) + ofQ (Q.ofInt 32)*(x*x*x) + (-(ofQ (Q.ofInt 12)*(y*y)) + ofQ (Q.ofInt 12)*(x*x))) + (1 + -1) := by ac_rfl
      _ = _ := by rw [add_neg_cancel, add_zero]
  rw [hdiff_eq]
  have hposA : 0 ≤ ofQ (Q.ofInt 32) * (y*y*y*y*y - x*x*x*x*x) + ofQ (Q.ofInt 16) * (y*y*y*y - x*x*x*x) + ofQ (Q.ofInt 6) * (y - x) :=
    add_le_add (add_le_add (mul_nonneg (ofQ_le (by decide)) d5.1) (mul_nonneg (ofQ_le (by decide)) d4.1))
               (mul_nonneg (ofQ_le (by decide)) d1.1)
  have hposB : 0 ≤ ofQ (Q.ofInt 32) * (y*y*y - x*x*x) + ofQ (Q.ofInt 12) * (y*y - x*x) :=
    add_le_add (mul_nonneg (ofQ_le (by decide)) d3.1) (mul_nonneg (ofQ_le (by decide)) d2.1)
  have hleA : ofQ (Q.ofInt 32) * (y*y*y*y*y - x*x*x*x*x) + ofQ (Q.ofInt 16) * (y*y*y*y - x*x*x*x) + ofQ (Q.ofInt 6) * (y - x) ≤
              ofQ (Q.ofInt 230) * (y - x) := by
    have p5 := mul_le_mul_of_nonneg_left d5.2 (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 32))
    have p4 := mul_le_mul_of_nonneg_left d4.2 (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 16))
    have p1 := mul_le_mul_of_nonneg_left d1.2 (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 6))
    have hsum := add_le_add (add_le_add p5 p4) p1
    have hcoeff : ofQ (Q.ofInt 32) * (ofQ (Q.ofInt (5 : Nat)) * (y - x)) +
                  ofQ (Q.ofInt 16) * (ofQ (Q.ofInt (4 : Nat)) * (y - x)) +
                  ofQ (Q.ofInt 6) * (ofQ (Q.ofInt (1 : Nat)) * (y - x)) = ofQ (Q.ofInt 230) * (y - x) := by
      simp only [← mul_assoc, ← right_distrib]
      congr 1
    rw [hcoeff] at hsum; exact hsum
  have hleB : ofQ (Q.ofInt 32) * (y*y*y - x*x*x) + ofQ (Q.ofInt 12) * (y*y - x*x) ≤ ofQ (Q.ofInt 120) * (y - x) := by
    have p3 := mul_le_mul_of_nonneg_left d3.2 (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 32))
    have p2 := mul_le_mul_of_nonneg_left d2.2 (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 12))
    have hsum := add_le_add p3 p2
    have hcoeff : ofQ (Q.ofInt 32) * (ofQ (Q.ofInt (3 : Nat)) * (y - x)) +
                  ofQ (Q.ofInt 12) * (ofQ (Q.ofInt (2 : Nat)) * (y - x)) =
                  ofQ (Q.ofInt 120) * (y - x) := by
      simp only [← mul_assoc, ← right_distrib]
      congr 1
    rw [hcoeff] at hsum; exact hsum
  have h230_350 : ofQ (Q.ofInt 230) * (y - x) ≤ ofQ (Q.ofInt 350) * (y - x) :=
    mul_le_mul_of_nonneg_right (ofQ_le (by decide)) (sub_nonneg_of_le hxy)
  have h120_350 : ofQ (Q.ofInt 120) * (y - x) ≤ ofQ (Q.ofInt 350) * (y - x) :=
    mul_le_mul_of_nonneg_right (ofQ_le (by decide)) (sub_nonneg_of_le hxy)
  constructor
  · have h1 := sub_le_sub hposA (le_trans hleB h120_350)
    have hz : (0 : CReal) - ofQ (Q.ofInt 350) * (y - x) = -(ofQ (Q.ofInt 350) * (y - x)) := by
      show (0 : CReal) + -(ofQ (Q.ofInt 350) * (y - x)) = -(ofQ (Q.ofInt 350) * (y - x)); rw [zero_add]
    rw [hz] at h1; exact h1
  · have h1 := sub_le_sub (le_trans hleA h230_350) hposB
    have hz : ofQ (Q.ofInt 350) * (y - x) - (0 : CReal) = ofQ (Q.ofInt 350) * (y - x) := by
      show ofQ (Q.ofInt 350) * (y - x) + -(0 : CReal) = ofQ (Q.ofInt 350) * (y - x)
      have : -(0 : CReal) = 0 := by
        have := add_neg_cancel (0 : CReal); rw [zero_add] at this; exact this
      rw [this, add_zero]
    rw [hz] at h1; exact h1

def c1LoQ : Q := Q.mk 4 5 (by decide)
def c1HiQ : Q := Q.mk 9 10 (by decide)
def c1Pred (q : Q) : Prop := fPolyQ q ≤ 0
instance : DecidablePred c1Pred := fun q => inferInstanceAs (Decidable (fPolyQ q ≤ 0))

theorem c1_bounds_check :
    c1LoQ ≤ c1HiQ ∧ c1HiQ - c1LoQ ≤ Q.ofInt 1 ∧ c1Pred c1LoQ ∧ ¬ c1Pred c1HiQ := by
  refine ⟨by decide, by decide, by decide, by decide⟩

noncomputable def c1 : CReal :=
  mkR (bisectLoRaw c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1)

theorem c1_interval : ofQ c1LoQ ≤ c1 ∧ c1 ≤ ofQ c1HiQ := by
  have hlo0 : c1LoQ ≤ (bisect c1Pred c1LoQ c1HiQ (0 + 1)).1 :=
    bisect_lo_mono c1Pred c1LoQ c1HiQ c1_bounds_check.1 (Nat.zero_le _)
  have hhi0 : (bisect c1Pred c1LoQ c1HiQ (0 + 1)).2 ≤ c1HiQ :=
    bisect_hi_anti c1Pred c1LoQ c1HiQ c1_bounds_check.1 (Nat.zero_le _)
  have heq := bisect_lo_eq_hi c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1
  constructor
  · exact le_trans (ofQ_le hlo0) (le_of_bisect_lo c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1 0)
  · exact le_trans (by change c1 ≤ _; unfold c1; rw [heq]; exact bisect_hi_le c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1 0) (ofQ_le hhi0)

theorem fPolyR_c1 : fPolyR c1 = 0 := by
  apply abs_le_zero_of_invPow2_bound (fPolyR c1) 350
  · intro n
    let lo := (bisect c1Pred c1LoQ c1HiQ (n + 1)).1
    let hi := (bisect c1Pred c1LoQ c1HiQ (n + 1)).2
    have hlo_c1 : ofQ lo ≤ c1 := le_of_bisect_lo c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1 n
    have hlo_ge : c1LoQ ≤ lo := bisect_lo_mono c1Pred c1LoQ c1HiQ c1_bounds_check.1 (Nat.zero_le _)
    have h0_lo : (0 : CReal) ≤ ofQ lo := ofQ_le (Q.le_trans (by decide) hlo_ge)
    have hc1_1 : c1 ≤ 1 := le_trans c1_interval.2 (ofQ_le (by decide))
    have hlip := (fPolyR_lip h0_lo hlo_c1 hc1_1).2
    have hlo_neg : fPolyR (ofQ lo) ≤ 0 := by
      rw [← ofQ_fPoly]; exact ofQ_le (bisect_P_lo c1Pred c1LoQ c1HiQ c1_bounds_check.2.2.1 (n + 1))
    have hfc1 : fPolyR c1 ≤ ofQ (Q.ofInt 350) * (c1 - ofQ lo) := by
      calc fPolyR c1 = fPolyR (ofQ lo) + (fPolyR c1 - fPolyR (ofQ lo)) := by
            show fPolyR c1 = fPolyR (ofQ lo) + (fPolyR c1 + -fPolyR (ofQ lo))
            rw [add_comm (fPolyR c1) (-fPolyR (ofQ lo)), ← add_assoc, add_neg_cancel, zero_add]
        _ ≤ 0 + ofQ (Q.ofInt 350) * (c1 - ofQ lo) := add_le_add hlo_neg hlip
        _ = ofQ (Q.ofInt 350) * (c1 - ofQ lo) := zero_add _
    have hc1_hi : c1 ≤ ofQ hi := by
      change c1 ≤ _; unfold c1
      rw [bisect_lo_eq_hi c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1]
      exact bisect_hi_le c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1 n
    have hdiff_le : c1 - ofQ lo ≤ ofQ (Q.invPow2 n) := by
      have h1 := sub_le_sub hc1_hi (le_refl (ofQ lo))
      rw [← ofQ_sub] at h1
      have hq : hi - lo ≤ Q.invPow2 n := by
        change (bisect c1Pred c1LoQ c1HiQ (n + 1)).2 - (bisect c1Pred c1LoQ c1HiQ (n + 1)).1 ≤ _
        rw [bisect_hi_sub_lo]
        have hm := Q.mul_le_mul_of_nonneg_right c1_bounds_check.2.1 (Q.invPow2_nonneg (n + 1))
        change (c1HiQ - c1LoQ) * Q.invPow2 (n + 1) ≤ 1 * Q.invPow2 (n + 1) at hm
        rw [Q.one_mul] at hm
        exact Q.le_trans hm (Q.invPow2_mono (Nat.le_succ n))
      exact le_trans h1 (ofQ_le hq)
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 350))
    rw [← ofQ_mul] at hmul
    exact le_trans hfc1 hmul
  · intro n
    let lo := (bisect c1Pred c1LoQ c1HiQ (n + 1)).1
    let hi := (bisect c1Pred c1LoQ c1HiQ (n + 1)).2
    have hc1_hi : c1 ≤ ofQ hi := by
      change c1 ≤ _; unfold c1
      rw [bisect_lo_eq_hi c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1]
      exact bisect_hi_le c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1 n
    have hhi_le : hi ≤ c1HiQ := bisect_hi_anti c1Pred c1LoQ c1HiQ c1_bounds_check.1 (Nat.zero_le _)
    have hhi_1 : ofQ hi ≤ 1 := ofQ_le (Q.le_trans hhi_le (by decide))
    have h0_c1 : 0 ≤ c1 := le_trans (ofQ_le (by decide)) c1_interval.1
    have hlip := neg_le_neg (fPolyR_lip h0_c1 hc1_hi hhi_1).2
    have hhi_pos : 0 ≤ fPolyR (ofQ hi) := by
      rw [← ofQ_fPoly]
      have hnot := bisect_not_P_hi c1Pred c1LoQ c1HiQ c1_bounds_check.2.2.2 (n + 1)
      change ¬ (fPolyQ hi ≤ 0) at hnot
      exact ofQ_le ((Q.le_total 0 (fPolyQ hi)).elim id (fun h => absurd h hnot))
    have hfc1 : -(ofQ (Q.ofInt 350) * (ofQ hi - c1)) ≤ fPolyR c1 := by
      calc -(ofQ (Q.ofInt 350) * (ofQ hi - c1))
          = 0 + -(ofQ (Q.ofInt 350) * (ofQ hi - c1)) := (zero_add _).symm
        _ ≤ fPolyR (ofQ hi) + (-(fPolyR (ofQ hi) - fPolyR c1)) := add_le_add hhi_pos hlip
        _ = fPolyR c1 := by
            show fPolyR (ofQ hi) + -(fPolyR (ofQ hi) + -fPolyR c1) = fPolyR c1
            rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    have hlo_c1 : ofQ lo ≤ c1 := le_of_bisect_lo c1Pred c1LoQ c1HiQ c1_bounds_check.1 1 c1_bounds_check.2.1 n
    have hdiff_le : ofQ hi - c1 ≤ ofQ (Q.invPow2 n) := by
      have h1 := sub_le_sub (le_refl (ofQ hi)) hlo_c1
      rw [← ofQ_sub] at h1
      have hq : hi - lo ≤ Q.invPow2 n := by
        change (bisect c1Pred c1LoQ c1HiQ (n + 1)).2 - (bisect c1Pred c1LoQ c1HiQ (n + 1)).1 ≤ _
        rw [bisect_hi_sub_lo]
        have hm := Q.mul_le_mul_of_nonneg_right c1_bounds_check.2.1 (Q.invPow2_nonneg (n + 1))
        change (c1HiQ - c1LoQ) * Q.invPow2 (n + 1) ≤ 1 * Q.invPow2 (n + 1) at hm
        rw [Q.one_mul] at hm
        exact Q.le_trans hm (Q.invPow2_mono (Nat.le_succ n))
      exact le_trans h1 (ofQ_le hq)
    have hmul := neg_le_neg (mul_le_mul_of_nonneg_left hdiff_le (ofQ_le (by decide) : (0 : CReal) ≤ ofQ (Q.ofInt 350)))
    rw [← ofQ_mul] at hmul
    exact le_trans hmul hfc1

theorem one_sub_c1_sq_pos : pos (1 - c1 * c1) := by
  have hc1_0 : 0 ≤ c1 := le_trans (ofQ_le (by decide)) c1_interval.1
  have hsq_le : c1 * c1 ≤ ofQ (c1HiQ * c1HiQ) := by
    rw [ofQ_mul]; exact mul_le_mul_nonneg hc1_0 hc1_0 c1_interval.2 c1_interval.2
  have hq : (0 : Q) < 1 - c1HiQ * c1HiQ := by decide
  have hpos_q := (pos_iff_zero_lt _).mp (ofQ_pos hq)
  rw [ofQ_sub] at hpos_q
  have hle : (1 - ofQ (c1HiQ * c1HiQ)) ≤ (1 - c1 * c1) := sub_le_sub (le_refl 1) hsq_le
  exact (pos_iff_zero_lt _).mpr (lt_of_lt_of_le hpos_q hle)

noncomputable def s1 : CReal := Classical.choose (sqrt_pos one_sub_c1_sq_pos)

theorem s1_pos : pos s1 := (Classical.choose_spec (sqrt_pos one_sub_c1_sq_pos)).1

theorem c1_sq_add_s1_sq : c1 * c1 + s1 * s1 = 1 := by
  have hs := (Classical.choose_spec (sqrt_pos one_sub_c1_sq_pos)).2
  unfold s1
  rw [hs]
  show c1 * c1 + (1 + -(c1 * c1)) = 1
  rw [add_comm 1 (-(c1 * c1)), ← add_assoc, add_neg_cancel, zero_add]

theorem c1_pos : pos c1 := by
  have hq : (0 : Q) < c1LoQ := by decide
  exact (pos_iff_zero_lt _).mpr (lt_of_lt_of_le ((pos_iff_zero_lt _).mp (ofQ_pos hq)) c1_interval.1)

theorem c1_lt_one : c1 < 1 := by
  have hq : (0 : Q) < 1 - c1HiQ := by decide
  have h := (pos_iff_zero_lt _).mp (ofQ_pos hq)
  rw [ofQ_sub] at h
  exact lt_of_le_of_lt c1_interval.2 h

end CReal


-- ============================================================================
-- PART 3: Matrix Algebra on R^6, O(6), S^5, Chebyshev Polynomials, Gamma_1, Gamma_2
-- ============================================================================

namespace SpectralCounterexample

open CReal

instance : Std.Associative (· * · : CReal → CReal → CReal) := ⟨CReal.mul_assoc⟩
instance : Std.Commutative (· * · : CReal → CReal → CReal) := ⟨CReal.mul_comm⟩

-- Basic field/order lemmas on CReal
theorem creal_neg_zero : -(0 : CReal) = 0 := by
  have h := CReal.add_neg_cancel (0 : CReal)
  rw [CReal.zero_add] at h
  exact h

theorem creal_sub_zero (x : CReal) : x - 0 = x := by
  show x + -(0 : CReal) = x
  rw [creal_neg_zero, CReal.add_zero]

theorem creal_zero_sub (x : CReal) : 0 - x = -x := by
  show (0 : CReal) + -x = -x
  exact CReal.zero_add (-x)

theorem creal_sub_self (x : CReal) : x - x = 0 :=
  CReal.add_neg_cancel x

theorem creal_mul_neg_neg (x y : CReal) : (-x) * (-y) = x * y := by
  rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]

theorem creal_sq_nonneg (x : CReal) : 0 ≤ x * x := by
  rcases CReal.le_total 0 x with h | h
  · exact CReal.mul_nonneg h h
  · have hnx : 0 ≤ -x := by
      have h1 := CReal.add_le_add h (CReal.le_refl (-x))
      rw [CReal.add_neg_cancel, CReal.zero_add] at h1
      exact h1
    have hsq := CReal.mul_nonneg hnx hnx
    rw [creal_mul_neg_neg] at hsq
    exact hsq

theorem creal_pos_ne_zero {x : CReal} (hx : CReal.pos x) : x ≠ 0 := by
  intro h0
  rw [h0] at hx
  exact CReal.not_pos_zero hx

theorem creal_sq_pos {x : CReal} (hx : x ≠ 0) : CReal.pos (x * x) := by
  rcases CReal.trichotomy_pos x with h0 | hp | hn
  · exact absurd h0 hx
  · exact CReal.pos_mul hp hp
  · have hsq := CReal.pos_mul hn hn
    rw [creal_mul_neg_neg] at hsq
    exact hsq

theorem creal_pos_add_nonneg {x y : CReal} (hx : CReal.pos x) (hy : 0 ≤ y) : CReal.pos (x + y) := by
  have hx0 : 0 < x := (CReal.pos_iff_zero_lt x).mp hx
  have hxy : x ≤ x + y := by
    have h1 := CReal.add_le_add_left hy x
    rw [CReal.add_zero] at h1
    exact h1
  exact (CReal.pos_iff_zero_lt (x + y)).mpr (CReal.lt_of_lt_of_le hx0 hxy)

theorem creal_sq_add_sq_eq_zero {x y : CReal} (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  have hx : x = 0 := Classical.byContradiction fun hnx => by
    have hp := creal_pos_add_nonneg (creal_sq_pos hnx) (creal_sq_nonneg y)
    rw [h] at hp
    exact CReal.not_pos_zero hp
  have hy : y = 0 := Classical.byContradiction fun hny => by
    have hp := creal_pos_add_nonneg (creal_sq_pos hny) (creal_sq_nonneg x)
    rw [CReal.add_comm, h] at hp
    exact CReal.not_pos_zero hp
  exact ⟨hx, hy⟩

theorem creal_mul_eq_zero {x y : CReal} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  rcases CReal.trichotomy_pos x with hx0 | hxp | hxn
  · exact Or.inl hx0
  · rcases CReal.trichotomy_pos y with hy0 | hyp | hyn
    · exact Or.inr hy0
    · exfalso; have hp := CReal.pos_mul hxp hyp; rw [h] at hp; exact CReal.not_pos_zero hp
    · exfalso; have hp := CReal.pos_mul hxp hyn; rw [CReal.mul_neg, h, creal_neg_zero] at hp; exact CReal.not_pos_zero hp
  · rcases CReal.trichotomy_pos y with hy0 | hyp | hyn
    · exact Or.inr hy0
    · exfalso; have hp := CReal.pos_mul hxn hyp; rw [CReal.neg_mul, h, creal_neg_zero] at hp; exact CReal.not_pos_zero hp
    · exfalso; have hp := CReal.pos_mul hxn hyn; rw [creal_mul_neg_neg, h] at hp; exact CReal.not_pos_zero hp

-- Integer polynomials for zero-effort polynomial identities in CReal
def ipAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ipAdd p q

def ipNeg : List Int → List Int
  | [] => []
  | a :: p => (-a) :: ipNeg p

def ipSub (p q : List Int) : List Int := ipAdd p (ipNeg q)

def ipScale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: ipScale c p

def ipMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => ipAdd (ipScale a q) (0 :: ipMul p q)

noncomputable def ipEval : List Int → CReal → CReal
  | [], _ => 0
  | a :: p, x => CReal.ofQ (Q.ofInt a) + x * ipEval p x

theorem ipEval_add (p q : List Int) (x : CReal) :
    ipEval (ipAdd p q) x = ipEval p x + ipEval q x := by
  induction p generalizing q with
  | nil => simp [ipAdd, ipEval, CReal.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [ipAdd, ipEval, CReal.add_zero]
    | cons b q =>
      simp only [ipAdd, ipEval, ih, CReal.left_distrib, Q.ofInt_add, CReal.ofQ_add]
      ac_rfl

theorem ipEval_neg (p : List Int) (x : CReal) :
    ipEval (ipNeg p) x = -ipEval p x := by
  induction p with
  | nil => simp [ipNeg, ipEval, creal_neg_zero]
  | cons a p ih =>
    simp only [ipNeg, ipEval, ih, CReal.mul_neg, CReal.neg_add]
    have hq : Q.ofInt (-a) = -Q.ofInt a := by
      have h : Q.ofInt (-a) + Q.ofInt a = 0 := by
        rw [← Q.ofInt_add]
        have hz : -a + a = 0 := by omega
        rw [hz]; rfl
      have h2 := congrArg (fun t => t + -Q.ofInt a) h
      change (Q.ofInt (-a) + Q.ofInt a) + -Q.ofInt a = 0 + -Q.ofInt a at h2
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.zero_add] at h2
      exact h2
    rw [hq, CReal.ofQ_neg]

theorem ipEval_sub (p q : List Int) (x : CReal) :
    ipEval (ipSub p q) x = ipEval p x - ipEval q x := by
  unfold ipSub
  rw [ipEval_add, ipEval_neg]
  rfl

theorem ipEval_scale (c : Int) (p : List Int) (x : CReal) :
    ipEval (ipScale c p) x = CReal.ofQ (Q.ofInt c) * ipEval p x := by
  induction p with
  | nil => simp [ipScale, ipEval, CReal.mul_zero]
  | cons a p ih =>
    simp only [ipScale, ipEval, ih, CReal.left_distrib, CReal.ofQ_mul, Q.ofInt_mul]
    rw [← CReal.mul_assoc, ← CReal.mul_assoc, CReal.mul_comm (CReal.ofQ (Q.ofInt c)) x]

theorem ipEval_mul (p q : List Int) (x : CReal) :
    ipEval (ipMul p q) x = ipEval p x * ipEval q x := by
  induction p with
  | nil => simp [ipMul, ipEval, CReal.zero_mul]
  | cons a p ih =>
    simp only [ipMul, ipEval_add, ipEval_scale]
    have hz : ipEval (0 :: ipMul p q) x = x * (ipEval p x * ipEval q x) := by
      simp only [ipEval, ih]
      change CReal.ofQ (Q.ofInt 0) + _ = _
      have h0 : CReal.ofQ (Q.ofInt 0) = 0 := rfl
      rw [h0, CReal.zero_add]
    rw [hz]
    simp only [ipEval, CReal.right_distrib, CReal.mul_assoc]

-- Chebyshev polynomials T_k and U_{k-1} (indexed as chebU k = U_{k-1})
def chebTPoly : Nat → List Int
  | 0 => [1]
  | 1 => [0, 1]
  | k + 2 => ipSub (ipMul [0, 2] (chebTPoly (k + 1))) (chebTPoly k)

def chebUPoly : Nat → List Int
  | 0 => []
  | 1 => [1]
  | k + 2 => ipSub (ipMul [0, 2] (chebUPoly (k + 1))) (chebUPoly k)

noncomputable def chebT (k : Nat) (x : CReal) : CReal := ipEval (chebTPoly k) x
noncomputable def chebU (k : Nat) (x : CReal) : CReal := ipEval (chebUPoly k) x

theorem chebT_zero (x : CReal) : chebT 0 x = 1 := by
  simp [chebT, chebTPoly, ipEval, CReal.mul_zero, CReal.add_zero]; rfl

theorem chebT_one (x : CReal) : chebT 1 x = x := by
  simp [chebT, chebTPoly, ipEval, CReal.mul_zero, CReal.add_zero]
  change CReal.ofQ (Q.ofInt 0) + x * CReal.ofQ (Q.ofInt 1) = x
  have h0 : CReal.ofQ (Q.ofInt 0) = 0 := rfl
  have h1 : CReal.ofQ (Q.ofInt 1) = 1 := rfl
  rw [h0, h1, CReal.zero_add, CReal.mul_one]

theorem chebT_succ2 (k : Nat) (x : CReal) :
    chebT (k + 2) x = CReal.ofQ (Q.ofInt 2) * x * chebT (k + 1) x - chebT k x := by
  unfold chebT
  change ipEval (ipSub (ipMul [0, 2] (chebTPoly (k + 1))) (chebTPoly k)) x = _
  rw [ipEval_sub, ipEval_mul]
  have h2x : ipEval [0, 2] x = CReal.ofQ (Q.ofInt 2) * x := by
    simp only [ipEval, CReal.mul_zero, CReal.add_zero]
    change CReal.ofQ (Q.ofInt 0) + x * CReal.ofQ (Q.ofInt 2) = _
    have h0 : CReal.ofQ (Q.ofInt 0) = 0 := rfl
    rw [h0, CReal.zero_add, CReal.mul_comm]
  rw [h2x]

theorem chebU_zero (x : CReal) : chebU 0 x = 0 := rfl

theorem chebU_one (x : CReal) : chebU 1 x = 1 := by
  simp [chebU, chebUPoly, ipEval, CReal.mul_zero, CReal.add_zero]; rfl

theorem chebU_succ2 (k : Nat) (x : CReal) :
    chebU (k + 2) x = CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x - chebU k x := by
  unfold chebU
  change ipEval (ipSub (ipMul [0, 2] (chebUPoly (k + 1))) (chebUPoly k)) x = _
  rw [ipEval_sub, ipEval_mul]
  have h2x : ipEval [0, 2] x = CReal.ofQ (Q.ofInt 2) * x := by
    simp only [ipEval, CReal.mul_zero, CReal.add_zero]
    change CReal.ofQ (Q.ofInt 0) + x * CReal.ofQ (Q.ofInt 2) = _
    have h0 : CReal.ofQ (Q.ofInt 0) = 0 := rfl
    rw [h0, CReal.zero_add, CReal.mul_comm]
  rw [h2x]

def fIPoly : List Int := [1, 6, -12, -32, 16, 32]

theorem creal_mul_left_comm (a b c : CReal) : a * (b * c) = b * (a * c) := by
  rw [← CReal.mul_assoc, CReal.mul_comm a b, CReal.mul_assoc]

theorem ipEval_fIPoly (x : CReal) : ipEval fIPoly x = CReal.fPolyR x := by
  unfold fIPoly CReal.fPolyR
  simp only [ipEval, CReal.mul_zero, CReal.add_zero, CReal.left_distrib]
  have hn12 : CReal.ofQ (Q.ofInt (-12)) = -CReal.ofQ (Q.ofInt 12) := by
    rw [show Q.ofInt (-12) = -Q.ofInt 12 by decide, CReal.ofQ_neg]
  have hn32 : CReal.ofQ (Q.ofInt (-32)) = -CReal.ofQ (Q.ofInt 32) := by
    rw [show Q.ofInt (-32) = -Q.ofInt 32 by decide, CReal.ofQ_neg]
  have h1 : CReal.ofQ (Q.ofInt 1) = 1 := rfl
  rw [hn12, hn32, h1]
  simp only [CReal.mul_neg]
  have hc6 : x * CReal.ofQ (Q.ofInt 6) = CReal.ofQ (Q.ofInt 6) * x := by ac_rfl
  have hc12 : x * (x * CReal.ofQ (Q.ofInt 12)) = CReal.ofQ (Q.ofInt 12) * (x * x) := by ac_rfl
  have hc32 : x * (x * (x * CReal.ofQ (Q.ofInt 32))) = CReal.ofQ (Q.ofInt 32) * (x * x * x) := by ac_rfl
  have hc16 : x * (x * (x * (x * CReal.ofQ (Q.ofInt 16)))) = CReal.ofQ (Q.ofInt 16) * (x * x * x * x) := by ac_rfl
  have hc32_5 : x * (x * (x * (x * (x * CReal.ofQ (Q.ofInt 32))))) =
      CReal.ofQ (Q.ofInt 32) * (x * x * x * x * x) := by ac_rfl
  rw [hc32_5, hc16, hc32, hc12, hc6]
  show 1 + (CReal.ofQ (Q.ofInt 6) * x + (-(CReal.ofQ (Q.ofInt 12) * (x * x)) +
    (-(CReal.ofQ (Q.ofInt 32) * (x * x * x)) + (CReal.ofQ (Q.ofInt 16) * (x * x * x * x) +
    CReal.ofQ (Q.ofInt 32) * (x * x * x * x * x))))) =
    CReal.ofQ (Q.ofInt 32) * (x * x * x * x * x) + CReal.ofQ (Q.ofInt 16) * (x * x * x * x) +
    -(CReal.ofQ (Q.ofInt 32) * (x * x * x)) + -(CReal.ofQ (Q.ofInt 12) * (x * x)) +
    CReal.ofQ (Q.ofInt 6) * x + 1
  ac_rfl

theorem chebT_11_poly_eq :
    ipSub (chebTPoly 11) [1] = ipMul [-1, 1] (ipMul fIPoly fIPoly) := by
  decide

theorem chebT_11_sub_one (x : CReal) :
    chebT 11 x - 1 = (x - 1) * (CReal.fPolyR x * CReal.fPolyR x) := by
  have h := congrArg (fun p => ipEval p x) chebT_11_poly_eq
  rw [ipEval_sub, ipEval_mul, ipEval_mul, ipEval_fIPoly] at h
  have h1 : ipEval [1] x = 1 := by
    simp only [ipEval, CReal.mul_zero, CReal.add_zero]; rfl
  have hm1 : ipEval [-1, 1] x = x - 1 := by
    simp only [ipEval, CReal.mul_zero, CReal.add_zero]
    have hn1 : CReal.ofQ (Q.ofInt (-1)) = -1 := by
      rw [show Q.ofInt (-1) = -1 by decide, CReal.ofQ_neg]; rfl
    have h1' : CReal.ofQ (Q.ofInt 1) = 1 := rfl
    rw [hn1, h1', CReal.mul_one, CReal.add_comm]
    rfl
  rw [h1, hm1] at h
  exact h

theorem chebT_11_c1 : chebT 11 CReal.c1 = 1 := by
  have h := chebT_11_sub_one CReal.c1
  rw [CReal.fPolyR_c1, CReal.mul_zero, CReal.mul_zero] at h
  calc chebT 11 CReal.c1 = (chebT 11 CReal.c1 - 1) + 1 := by
        show chebT 11 CReal.c1 = (chebT 11 CReal.c1 + -1) + 1
        rw [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
    _ = 0 + 1 := by rw [h]
    _ = 1 := CReal.zero_add 1

-- Step identities for Chebyshev polynomials: T_{k+1} = x T_k - (1 - x^2) U_k, U_{k+1} = T_k + x U_k
theorem cheb_step_both (x : CReal) :
    ∀ k : Nat, chebT (k + 1) x = x * chebT k x - (1 - x * x) * chebU k x ∧
               chebU (k + 1) x = chebT k x + x * chebU k x
  | 0 => by
    rw [chebT_one, chebT_zero, chebU_one, chebU_zero, CReal.mul_one, CReal.mul_zero,
        CReal.mul_zero, creal_sub_zero, CReal.add_zero]
    exact ⟨rfl, rfl⟩
  | 1 => by
    have h2 : chebT 2 x = CReal.ofQ (Q.ofInt 2) * x * x - 1 := by
      rw [chebT_succ2 0 x, chebT_one, chebT_zero]
    have hu2 : chebU 2 x = CReal.ofQ (Q.ofInt 2) * x := by
      rw [chebU_succ2 0 x, chebU_one, chebU_zero, CReal.mul_one, creal_sub_zero]
    have h2' : CReal.ofQ (Q.ofInt 2) = 1 + 1 := by
      rw [show Q.ofInt 2 = 1 + 1 by decide, CReal.ofQ_add]; rfl
    constructor
    · rw [h2, chebT_one, chebU_one, CReal.mul_one, h2', CReal.right_distrib, CReal.one_mul,
          CReal.right_distrib]
      show x * x + x * x + -1 = x * x + -(1 + -(x * x))
      rw [CReal.neg_add, CReal.neg_neg, CReal.add_comm (-1) (x * x), CReal.add_assoc]
    · rw [hu2, chebT_one, chebU_one, CReal.mul_one, h2', CReal.right_distrib, CReal.one_mul]
  | k + 2 => by
    rcases cheb_step_both x (k + 1) with ⟨ihT1, ihU1⟩
    rcases cheb_step_both x k with ⟨ihT0, ihU0⟩
    constructor
    · calc chebT (k + 3) x
          = CReal.ofQ (Q.ofInt 2) * x * chebT (k + 2) x - chebT (k + 1) x := chebT_succ2 (k + 1) x
        _ = CReal.ofQ (Q.ofInt 2) * x * (x * chebT (k + 1) x - (1 - x * x) * chebU (k + 1) x) -
              chebT (k + 1) x := by rw [ihT1]
        _ = CReal.ofQ (Q.ofInt 2) * x * (x * chebT (k + 1) x - (1 - x * x) * chebU (k + 1) x) -
              (x * chebT k x - (1 - x * x) * chebU k x) := by conv => lhs; arg 2; rw [ihT0]
        _ = x * (CReal.ofQ (Q.ofInt 2) * x * chebT (k + 1) x - chebT k x) -
              (1 - x * x) * (CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x - chebU k x) := by
              show CReal.ofQ (Q.ofInt 2) * x * (x * chebT (k + 1) x + -((1 - x * x) * chebU (k + 1) x)) +
                     -(x * chebT k x + -((1 - x * x) * chebU k x)) =
                   x * (CReal.ofQ (Q.ofInt 2) * x * chebT (k + 1) x + -chebT k x) +
                     -((1 - x * x) * (CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x + -chebU k x))
              simp only [CReal.left_distrib, CReal.mul_neg, CReal.neg_add, CReal.neg_neg]
              have ha1 : CReal.ofQ (Q.ofInt 2) * x * (x * chebT (k + 1) x) =
                         x * (CReal.ofQ (Q.ofInt 2) * x * chebT (k + 1) x) := by ac_rfl
              have ha2 : CReal.ofQ (Q.ofInt 2) * x * ((1 - x * x) * chebU (k + 1) x) =
                         (1 - x * x) * (CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x) := by ac_rfl
              rw [ha1, ha2]; ac_rfl
        _ = x * chebT (k + 2) x - (1 - x * x) * chebU (k + 2) x := by
              rw [← chebT_succ2 k x, ← chebU_succ2 k x]
    · calc chebU (k + 3) x
          = CReal.ofQ (Q.ofInt 2) * x * chebU (k + 2) x - chebU (k + 1) x := chebU_succ2 (k + 1) x
        _ = CReal.ofQ (Q.ofInt 2) * x * (chebT (k + 1) x + x * chebU (k + 1) x) -
              chebU (k + 1) x := by rw [ihU1]
        _ = CReal.ofQ (Q.ofInt 2) * x * (chebT (k + 1) x + x * chebU (k + 1) x) -
              (chebT k x + x * chebU k x) := by conv => lhs; arg 2; rw [ihU0]
        _ = (CReal.ofQ (Q.ofInt 2) * x * chebT (k + 1) x - chebT k x) +
              x * (CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x - chebU k x) := by
              show CReal.ofQ (Q.ofInt 2) * x * (chebT (k + 1) x + x * chebU (k + 1) x) +
                     -(chebT k x + x * chebU k x) =
                   (CReal.ofQ (Q.ofInt 2) * x * chebT (k + 1) x + -chebT k x) +
                     x * (CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x + -chebU k x)
              simp only [CReal.left_distrib, CReal.mul_neg, CReal.neg_add]
              have ha : CReal.ofQ (Q.ofInt 2) * x * (x * chebU (k + 1) x) =
                        x * (CReal.ofQ (Q.ofInt 2) * x * chebU (k + 1) x) := by ac_rfl
              rw [ha]; ac_rfl
        _ = chebT (k + 2) x + x * chebU (k + 2) x := by
              rw [← chebT_succ2 k x, ← chebU_succ2 k x]

-- 2x2 matrices and 2D rotations
abbrev Vec2 := Fin 2 → CReal
abbrev Mat2 := Fin 2 → Fin 2 → CReal

noncomputable def mat2Mul (A B : Mat2) : Mat2 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j
noncomputable def mat2Vec (A : Mat2) (v : Vec2) : Vec2 := fun i => A i 0 * v 0 + A i 1 * v 1
def mat2Trans (A : Mat2) : Mat2 := fun i j => A j i
noncomputable def mat2Id : Mat2 := fun i j => if i = j then 1 else 0
noncomputable def mat2Pow (A : Mat2) : Nat → Mat2
  | 0 => mat2Id
  | k + 1 => mat2Mul (mat2Pow A k) A

theorem mat2Mul_id_left (A : Mat2) : mat2Mul mat2Id A = A := by
  funext i j
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [mat2Mul, mat2Id, CReal.one_mul, CReal.zero_mul, CReal.add_zero]
  | 1 => simp [mat2Mul, mat2Id, CReal.one_mul, CReal.zero_mul, CReal.zero_add]
  | n + 2 => omega

theorem mat2Mul_id_right (A : Mat2) : mat2Mul A mat2Id = A := by
  funext i j
  rcases j with ⟨j, hj⟩
  match j with
  | 0 => simp [mat2Mul, mat2Id, CReal.mul_one, CReal.mul_zero, CReal.add_zero]
  | 1 => simp [mat2Mul, mat2Id, CReal.mul_one, CReal.mul_zero, CReal.zero_add]
  | n + 2 => omega

theorem mat2Mul_assoc (A B C : Mat2) : mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  simp only [mat2Mul, CReal.left_distrib, CReal.right_distrib, CReal.mul_assoc]
  ac_rfl

theorem mat2Pow_add (A : Mat2) (m n : Nat) :
    mat2Pow A (m + n) = mat2Mul (mat2Pow A m) (mat2Pow A n) := by
  induction n with
  | zero => simp [mat2Pow, mat2Mul_id_right]
  | succ n ih =>
    rw [← Nat.add_assoc, mat2Pow, mat2Pow, ih, mat2Mul_assoc]

theorem mat2Pow_mul (A : Mat2) (m n : Nat) :
    mat2Pow A (m * n) = mat2Pow (mat2Pow A m) n := by
  induction n with
  | zero => simp [mat2Pow]
  | succ n ih =>
    rw [Nat.mul_succ, mat2Pow_add, mat2Pow, ih]

theorem mat2Pow_one (A : Mat2) : mat2Pow A 1 = A := by
  simp [mat2Pow, mat2Mul_id_left]

noncomputable def rot2 (c s : CReal) : Mat2 :=
  fun i j => if i = 0 then (if j = 0 then c else -s) else (if j = 0 then s else c)

theorem rot2_id : rot2 1 0 = mat2Id := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 => simp [rot2, mat2Id]
  | 0, 1 => simp [rot2, mat2Id, creal_neg_zero]
  | 1, 0 => simp [rot2, mat2Id]
  | 1, 1 => simp [rot2, mat2Id]
  | n + 2, _ => omega
  | _, n + 2 => omega

theorem rot2_mul (c1 s1 c2 s2 : CReal) :
    mat2Mul (rot2 c1 s1) (rot2 c2 s2) = rot2 (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 =>
    simp [mat2Mul, rot2, CReal.neg_mul]
    rfl
  | 0, 1 =>
    simp [mat2Mul, rot2, CReal.mul_neg, CReal.neg_mul, CReal.neg_add]
    rw [CReal.add_comm (-(s1 * c2)) (-(c1 * s2))]
  | 1, 0 =>
    simp [mat2Mul, rot2]
  | 1, 1 =>
    simp [mat2Mul, rot2, CReal.mul_neg]
    show -(s1 * s2) + c1 * c2 = c1 * c2 + -(s1 * s2)
    rw [CReal.add_comm]
  | n + 2, _ => omega
  | _, n + 2 => omega

theorem rot2_orth {c s : CReal} (h : c * c + s * s = 1) :
    mat2Mul (mat2Trans (rot2 c s)) (rot2 c s) = mat2Id ∧
    mat2Mul (rot2 c s) (mat2Trans (rot2 c s)) = mat2Id := by
  constructor <;> (
    funext i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp [mat2Mul, mat2Trans, rot2, mat2Id]
      first | exact h | (rw [creal_mul_neg_neg]; exact h)
    | 0, 1 =>
      simp [mat2Mul, mat2Trans, rot2, mat2Id, CReal.mul_neg, CReal.neg_mul]
      rw [CReal.mul_comm s c]
      first | exact CReal.add_neg_cancel _ | exact CReal.neg_add_cancel _
    | 1, 0 =>
      simp [mat2Mul, mat2Trans, rot2, mat2Id, CReal.mul_neg, CReal.neg_mul]
      rw [CReal.mul_comm s c]
      first | exact CReal.add_neg_cancel _ | exact CReal.neg_add_cancel _
    | 1, 1 =>
      simp [mat2Mul, mat2Trans, rot2, mat2Id]
      first | rw [CReal.add_comm (s*s) (c*c), h] | rw [creal_mul_neg_neg, CReal.add_comm (s*s) (c*c), h]
    | n + 2, _ => omega
    | _, n + 2 => omega)

theorem rot2_pow_cheb {c s : CReal} (h : c * c + s * s = 1) :
    ∀ k : Nat, mat2Pow (rot2 c s) k = rot2 (chebT k c) (s * chebU k c)
  | 0 => by
    rw [mat2Pow, chebT_zero, chebU_zero, CReal.mul_zero, rot2_id]
  | k + 1 => by
    rw [mat2Pow, rot2_pow_cheb h k, rot2_mul]
    rcases cheb_step_both c k with ⟨hT, hU⟩
    have hs2 : s * s = 1 - c * c := by
      calc s * s = (c * c + s * s) + -(c * c) := by
            rw [CReal.add_comm (c * c) (s * s), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
        _ = 1 - c * c := by rw [h]; rfl
    have hc_eq : chebT k c * c - s * chebU k c * s = chebT (k + 1) c := by
      rw [hT, CReal.mul_comm (chebT k c) c]
      have hss : s * chebU k c * s = (1 - c * c) * chebU k c := by
        rw [← hs2, CReal.mul_assoc, CReal.mul_comm (chebU k c) s, ← CReal.mul_assoc]
      rw [hss]
    have hs_eq : s * chebU k c * c + chebT k c * s = s * chebU (k + 1) c := by
      rw [hU, CReal.left_distrib, CReal.mul_comm (chebT k c) s, CReal.add_comm,
          CReal.mul_assoc, CReal.mul_comm (chebU k c) c]
    rw [hc_eq, hs_eq]

theorem cheb_pyth {c s : CReal} (h : c * c + s * s = 1) :
    ∀ k : Nat, chebT k c * chebT k c + (s * chebU k c) * (s * chebU k c) = 1
  | 0 => by
    rw [chebT_zero, chebU_zero, CReal.mul_zero, CReal.mul_zero, CReal.one_mul, CReal.add_zero]
  | k + 1 => by
    have ih := cheb_pyth h k
    have hmul : (chebT k c * c - s * chebU k c * s) * (chebT k c * c - s * chebU k c * s) +
                (s * chebU k c * c + chebT k c * s) * (s * chebU k c * c + chebT k c * s) = 1 := by
      have h1 : (chebT k c * c - s * chebU k c * s) * (chebT k c * c - s * chebU k c * s) +
                (s * chebU k c * c + chebT k c * s) * (s * chebU k c * c + chebT k c * s) =
                (chebT k c * chebT k c + (s * chebU k c) * (s * chebU k c)) * (c * c + s * s) := by
        let A := chebT k c
        let B := s * chebU k c
        change (A * c + -(B * s)) * (A * c + -(B * s)) + (B * c + A * s) * (B * c + A * s) =
             (A * A + B * B) * (c * c + s * s)
        simp only [CReal.left_distrib, CReal.right_distrib, CReal.mul_neg, CReal.neg_mul,
                   CReal.neg_add, CReal.neg_neg]
        have hcross : A * c * (B * s) = B * c * (A * s) := by ac_rfl
        have hcross' : B * s * (A * c) = B * c * (A * s) := by ac_rfl
        have hcross'' : A * s * (B * c) = B * c * (A * s) := by ac_rfl
        have hAAc : A * c * (A * c) = A * A * (c * c) := by ac_rfl
        have hBBs : B * s * (B * s) = B * B * (s * s) := by ac_rfl
        have hBBc : B * c * (B * c) = B * B * (c * c) := by ac_rfl
        have hAAs : A * s * (A * s) = A * A * (s * s) := by ac_rfl
        rw [hcross, hcross', hcross'', hAAc, hBBs, hBBc, hAAs]
        have hz : -(B * c * (A * s)) + B * c * (A * s) = 0 := CReal.neg_add_cancel _
        calc A * A * (c * c) + -(B * c * (A * s)) + (-(B * c * (A * s)) + B * B * (s * s)) +
              (B * B * (c * c) + B * c * (A * s) + (B * c * (A * s) + A * A * (s * s)))
            = (A * A * (c * c) + B * B * (c * c) + (A * A * (s * s) + B * B * (s * s))) +
              ((-(B * c * (A * s)) + B * c * (A * s)) + (-(B * c * (A * s)) + B * c * (A * s))) := by ac_rfl
          _ = A * A * (c * c) + B * B * (c * c) + (A * A * (s * s) + B * B * (s * s)) := by
              rw [hz, CReal.add_zero, CReal.add_zero]
      rw [h1, ih, h, CReal.mul_one]
    have hpow := rot2_pow_cheb h (k + 1)
    rw [mat2Pow, rot2_pow_cheb h k, rot2_mul] at hpow
    have hc_eq : chebT (k + 1) c = chebT k c * c - s * chebU k c * s := by
      have h00 := congrArg (fun M => M 0 0) hpow
      simpa [rot2] using h00.symm
    have hs_eq : s * chebU (k + 1) c = s * chebU k c * c + chebT k c * s := by
      have h10 := congrArg (fun M => M 1 0) hpow
      simpa [rot2] using h10.symm
    rw [hc_eq, hs_eq]
    exact hmul

-- R1 = rot2 c1 s1 has order exactly 11
noncomputable def R1 : Mat2 := rot2 CReal.c1 CReal.s1

theorem R1_pow_eq (k : Nat) : mat2Pow R1 k = rot2 (chebT k CReal.c1) (CReal.s1 * chebU k CReal.c1) :=
  rot2_pow_cheb CReal.c1_sq_add_s1_sq k

theorem R1_pow_11 : mat2Pow R1 11 = mat2Id := by
  rw [R1_pow_eq 11]
  have hpy := cheb_pyth CReal.c1_sq_add_s1_sq 11
  rw [chebT_11_c1, CReal.one_mul] at hpy
  have hsq0 : (CReal.s1 * chebU 11 CReal.c1) * (CReal.s1 * chebU 11 CReal.c1) = 0 := by
    calc (CReal.s1 * chebU 11 CReal.c1) * (CReal.s1 * chebU 11 CReal.c1)
        = (1 + (CReal.s1 * chebU 11 CReal.c1) * (CReal.s1 * chebU 11 CReal.c1)) + -1 := by
          rw [CReal.add_comm 1 _, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
      _ = 1 + -1 := by rw [hpy]
      _ = 0 := CReal.add_neg_cancel 1
  have hs0 : CReal.s1 * chebU 11 CReal.c1 = 0 :=
    (creal_sq_add_sq_eq_zero (by rw [hsq0, CReal.add_zero])).1
  rw [chebT_11_c1, hs0, rot2_id]

theorem R1_pow_mod11 (k : Nat) : mat2Pow R1 k = mat2Pow R1 (k % 11) := by
  have hk : mat2Pow R1 k = mat2Pow R1 (11 * (k / 11) + k % 11) :=
    congrArg (mat2Pow R1) (Nat.div_add_mod k 11).symm
  rw [hk, mat2Pow_add, mat2Pow_mul, R1_pow_11]
  have hid : ∀ n : Nat, mat2Pow mat2Id n = mat2Id := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [mat2Pow, ih, mat2Mul_id_left]
  rw [hid, mat2Mul_id_left]

def invMod11 : Nat → Nat
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10
  | _ => 0

theorem invMod11_spec (k : Nat) (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    (k * invMod11 k) % 11 = 1 := by
  match k with
  | 1 => decide | 2 => decide | 3 => decide | 4 => decide | 5 => decide
  | 6 => decide | 7 => decide | 8 => decide | 9 => decide | 10 => decide
  | 0 => omega
  | _ + 11 => omega

theorem R1_pow_ne_id (k : Nat) (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    mat2Pow R1 k ≠ mat2Id := by
  intro heq
  have h1 : mat2Pow R1 (k * invMod11 k) = mat2Id := by
    rw [mat2Pow_mul, heq]
    induction invMod11 k with
    | zero => rfl
    | succ n ih => rw [mat2Pow, ih, mat2Mul_id_left]
  rw [R1_pow_mod11, invMod11_spec k hk1 hk10, mat2Pow_one] at h1
  have hc : CReal.c1 = 1 := by
    have h00 := congrArg (fun M => M 0 0) h1
    simpa [R1, rot2, mat2Id] using h00
  have hlt := CReal.c1_lt_one
  rw [hc] at hlt
  change CReal.pos (1 - 1) at hlt
  rw [creal_sub_self] at hlt
  exact CReal.not_pos_zero hlt

theorem chebT_c1_ne_one (k : Nat) (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    chebT k CReal.c1 ≠ 1 := by
  intro hc
  have hpy := cheb_pyth CReal.c1_sq_add_s1_sq k
  rw [hc, CReal.one_mul] at hpy
  have hsq0 : (CReal.s1 * chebU k CReal.c1) * (CReal.s1 * chebU k CReal.c1) = 0 := by
    calc (CReal.s1 * chebU k CReal.c1) * (CReal.s1 * chebU k CReal.c1)
        = (1 + (CReal.s1 * chebU k CReal.c1) * (CReal.s1 * chebU k CReal.c1)) + -1 := by
          rw [CReal.add_comm 1 _, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
      _ = 1 + -1 := by rw [hpy]
      _ = 0 := CReal.add_neg_cancel 1
  have hs0 : CReal.s1 * chebU k CReal.c1 = 0 :=
    (creal_sq_add_sq_eq_zero (by rw [hsq0, CReal.add_zero])).1
  apply R1_pow_ne_id k hk1 hk10
  rw [R1_pow_eq k, hc, hs0, rot2_id]

theorem rot2_fixed_zero {c s : CReal} (hcs : c * c + s * s = 1) (hc1 : c ≠ 1)
    (v : Vec2) (hv : mat2Vec (rot2 c s) v = v) : v 0 = 0 ∧ v 1 = 0 := by
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  simp only [mat2Vec, rot2] at e0 e1
  dsimp at e0 e1
  rw [CReal.neg_mul] at e0
  have h2c : (1 - c) * (1 - c) + s * s = (1 - c) * CReal.ofQ (Q.ofInt 2) := by
    show (1 + -c) * (1 + -c) + s * s = (1 + -c) * CReal.ofQ (Q.ofInt 2)
    have h2 : CReal.ofQ (Q.ofInt 2) = 1 + 1 := by
      rw [show Q.ofInt 2 = 1 + 1 by decide, CReal.ofQ_add]; rfl
    rw [h2]
    simp only [CReal.left_distrib, CReal.right_distrib, CReal.mul_one, CReal.one_mul,
               CReal.mul_neg, CReal.neg_mul, CReal.neg_add, CReal.neg_neg]
    calc 1 + -c + (-c + c * c) + s * s
        = (1 + (c * c + s * s)) + (-c + -c) := by ac_rfl
      _ = (1 + 1) + (-c + -c) := by rw [hcs]
      _ = (1 + -c) + (1 + -c) := by ac_rfl
  have h1c_ne : 1 - c ≠ 0 := by
    intro h0
    apply hc1
    calc c = c + (1 - c) := by rw [h0, CReal.add_zero]
      _ = 1 := by
        show c + (1 + -c) = 1
        rw [CReal.add_comm 1 (-c), ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
  have h_eq0 : (c * v 0 + -(s * v 1)) - v 0 = 0 := by rw [e0, creal_sub_self]
  have h_eq1 : (s * v 0 + c * v 1) - v 1 = 0 := by rw [e1, creal_sub_self]
  have h0' : (1 - c) * v 0 + s * v 1 = 0 := by
    have hn := congrArg (fun t => -t) h_eq0
    rw [creal_neg_zero] at hn
    have heq : -((c * v 0 + -(s * v 1)) - v 0) = (1 - c) * v 0 + s * v 1 := by
      show -(c * v 0 + -(s * v 1) + -v 0) = (1 + -c) * v 0 + s * v 1
      rw [CReal.right_distrib, CReal.one_mul, CReal.neg_mul]
      simp only [CReal.neg_add, CReal.neg_neg]
      ac_rfl
    rw [heq] at hn; exact hn
  have h1' : -s * v 0 + (1 - c) * v 1 = 0 := by
    have hn := congrArg (fun t => -t) h_eq1
    rw [creal_neg_zero] at hn
    have heq : -((s * v 0 + c * v 1) - v 1) = -s * v 0 + (1 - c) * v 1 := by
      show -(s * v 0 + c * v 1 + -v 1) = -s * v 0 + (1 + -c) * v 1
      simp only [CReal.right_distrib, CReal.one_mul, CReal.neg_mul, CReal.neg_add, CReal.neg_neg]
      ac_rfl
    rw [heq] at hn; exact hn
  have hv0_comb : ((1 - c) * (1 - c) + s * s) * v 0 = 0 := by
    have ha := congrArg (fun t => (1 - c) * t) h0'
    have hb := congrArg (fun t => (-s) * t) h1'
    rw [CReal.mul_zero] at ha hb
    have hsum : (1 - c) * ((1 - c) * v 0 + s * v 1) + (-s) * (-s * v 0 + (1 - c) * v 1) = 0 := by
      rw [ha, hb, CReal.add_zero]
    have hsimp : (1 - c) * ((1 - c) * v 0 + s * v 1) + (-s) * (-s * v 0 + (1 - c) * v 1) =
                 ((1 - c) * (1 - c) + s * s) * v 0 := by
      simp only [CReal.left_distrib, CReal.right_distrib, CReal.neg_mul, CReal.mul_neg,
                 CReal.neg_neg]
      have hmid : (1 - c) * (s * v 1) = s * ((1 - c) * v 1) := by ac_rfl
      rw [hmid]
      calc (1 - c) * ((1 - c) * v 0) + s * ((1 - c) * v 1) + (s * (s * v 0) + -(s * ((1 - c) * v 1)))
          = ((1 - c) * ((1 - c) * v 0) + s * (s * v 0)) + (s * ((1 - c) * v 1) + -(s * ((1 - c) * v 1))) := by ac_rfl
        _ = (1 - c) * ((1 - c) * v 0) + s * (s * v 0) := by rw [CReal.add_neg_cancel, CReal.add_zero]
        _ = (1 - c) * (1 - c) * v 0 + s * s * v 0 := by rw [← CReal.mul_assoc, ← CReal.mul_assoc]
    rw [hsimp] at hsum; exact hsum
  have hv1_comb : ((1 - c) * (1 - c) + s * s) * v 1 = 0 := by
    have ha := congrArg (fun t => s * t) h0'
    have hb := congrArg (fun t => (1 - c) * t) h1'
    rw [CReal.mul_zero] at ha hb
    have hsum : s * ((1 - c) * v 0 + s * v 1) + (1 - c) * (-s * v 0 + (1 - c) * v 1) = 0 := by
      rw [ha, hb, CReal.add_zero]
    have hsimp : s * ((1 - c) * v 0 + s * v 1) + (1 - c) * (-s * v 0 + (1 - c) * v 1) =
                 ((1 - c) * (1 - c) + s * s) * v 1 := by
      simp only [CReal.left_distrib, CReal.right_distrib, CReal.neg_mul, CReal.mul_neg, CReal.mul_assoc]
      have hmid : s * ((1 - c) * v 0) = (1 - c) * (s * v 0) := by
        rw [← CReal.mul_assoc, CReal.mul_comm s (1 - c), CReal.mul_assoc]
      rw [hmid]
      calc (1 - c) * (s * v 0) + s * (s * v 1) + (-((1 - c) * (s * v 0)) + (1 - c) * ((1 - c) * v 1))
          = ((1 - c) * ((1 - c) * v 1) + s * (s * v 1)) + ((1 - c) * (s * v 0) + -((1 - c) * (s * v 0))) := by ac_rfl
        _ = (1 - c) * ((1 - c) * v 1) + s * (s * v 1) := by rw [CReal.add_neg_cancel, CReal.add_zero]
    rw [hsimp] at hsum; exact hsum
  rw [h2c] at hv0_comb hv1_comb
  have h2_ne : CReal.ofQ (Q.ofInt 2) ≠ 0 := by
    intro h0
    have hpos : CReal.pos (CReal.ofQ (Q.ofInt 2)) := CReal.ofQ_pos (by decide)
    rw [h0] at hpos
    exact CReal.not_pos_zero hpos
  have hfac_ne : (1 - c) * CReal.ofQ (Q.ofInt 2) ≠ 0 := fun hz =>
    (creal_mul_eq_zero hz).elim h1c_ne h2_ne
  exact ⟨(creal_mul_eq_zero hv0_comb).elim (fun h => absurd h hfac_ne) id,
         (creal_mul_eq_zero hv1_comb).elim (fun h => absurd h hfac_ne) id⟩

-- R^6, S^5, and O(6)
abbrev Vec6 := Fin 6 → CReal
abbrev Mat6 := Fin 6 → Fin 6 → CReal

noncomputable def sumFin6 (f : Fin 6 → CReal) : CReal :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem sumFin6_add (f g : Fin 6 → CReal) :
    sumFin6 (fun i => f i + g i) = sumFin6 f + sumFin6 g := by
  simp only [sumFin6]; ac_rfl

theorem sumFin6_mul_left (c : CReal) (f : Fin 6 → CReal) :
    c * sumFin6 f = sumFin6 (fun i => c * f i) := by
  simp only [sumFin6, CReal.left_distrib]

theorem sumFin6_mul_right (f : Fin 6 → CReal) (c : CReal) :
    sumFin6 f * c = sumFin6 (fun i => f i * c) := by
  simp only [sumFin6, CReal.right_distrib]

theorem sumFin6_swap (h : Fin 6 → Fin 6 → CReal) :
    sumFin6 (fun i => sumFin6 (fun j => h i j)) =
    sumFin6 (fun j => sumFin6 (fun i => h i j)) := by
  simp only [sumFin6]; ac_rfl

theorem sumFin6_congr {f g : Fin 6 → CReal} (h : ∀ i, f i = g i) : sumFin6 f = sumFin6 g := by
  simp only [sumFin6, h]

noncomputable def dot6 (x y : Vec6) : CReal := sumFin6 (fun i => x i * y i)
noncomputable def normSq6 (x : Vec6) : CReal := dot6 x x
def IsUnit6 (x : Vec6) : Prop := normSq6 x = 1
abbrev S5 := { x : Vec6 // IsUnit6 x }

noncomputable def matMul (A B : Mat6) : Mat6 := fun i j => sumFin6 (fun k => A i k * B k j)
noncomputable def matVec (A : Mat6) (x : Vec6) : Vec6 := fun i => sumFin6 (fun j => A i j * x j)
def matTrans (A : Mat6) : Mat6 := fun i j => A j i
noncomputable def matId : Mat6 := fun i j => if i = j then 1 else 0

noncomputable def matPow (A : Mat6) : Nat → Mat6
  | 0 => matId
  | k + 1 => matMul (matPow A k) A

theorem sumFin6_ite_left (j : Fin 6) (f : Fin 6 → CReal) :
    sumFin6 (fun i => (if i = j then (1 : CReal) else 0) * f i) = f j := by
  rcases j with ⟨j, hj⟩
  match j with
  | 0 => simp [sumFin6, CReal.one_mul, CReal.zero_mul, CReal.add_zero]
  | 1 => simp [sumFin6, CReal.one_mul, CReal.zero_mul, CReal.zero_add, CReal.add_zero]
  | 2 => simp [sumFin6, CReal.one_mul, CReal.zero_mul, CReal.zero_add, CReal.add_zero]
  | 3 => simp [sumFin6, CReal.one_mul, CReal.zero_mul, CReal.zero_add, CReal.add_zero]
  | 4 => simp [sumFin6, CReal.one_mul, CReal.zero_mul, CReal.zero_add, CReal.add_zero]
  | 5 => simp [sumFin6, CReal.one_mul, CReal.zero_mul, CReal.zero_add]
  | _ + 6 => omega

theorem sumFin6_ite_right (i : Fin 6) (f : Fin 6 → CReal) :
    sumFin6 (fun j => f j * (if i = j then (1 : CReal) else 0)) = f i := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [sumFin6, CReal.mul_one, CReal.mul_zero, CReal.add_zero]
  | 1 => simp [sumFin6, CReal.mul_one, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
  | 2 => simp [sumFin6, CReal.mul_one, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
  | 3 => simp [sumFin6, CReal.mul_one, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
  | 4 => simp [sumFin6, CReal.mul_one, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
  | 5 => simp [sumFin6, CReal.mul_one, CReal.mul_zero, CReal.zero_add]
  | _ + 6 => omega

theorem matMul_id_left (A : Mat6) : matMul matId A = A := by
  funext i j; simp only [matMul, matId]
  rw [sumFin6_congr (fun k => CReal.mul_comm _ _)]
  exact sumFin6_ite_right i (fun k => A k j)

theorem matMul_id_right (A : Mat6) : matMul A matId = A := by
  funext i j
  have heq : (fun k : Fin 6 => A i k * (if k = j then (1 : CReal) else 0)) =
             (fun k : Fin 6 => (if k = j then (1 : CReal) else 0) * A i k) := by
    funext k; exact CReal.mul_comm _ _
  change sumFin6 (fun k => A i k * matId k j) = A i j
  unfold matId; rw [heq]; exact sumFin6_ite_left j (fun k => A i k)

theorem matMul_assoc (A B C : Mat6) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  calc sumFin6 (fun k => sumFin6 (fun m => A i m * B m k) * C k j)
      = sumFin6 (fun k => sumFin6 (fun m => A i m * B m k * C k j)) :=
        sumFin6_congr (fun k => sumFin6_mul_right _ _)
    _ = sumFin6 (fun m => sumFin6 (fun k => A i m * B m k * C k j)) := sumFin6_swap _
    _ = sumFin6 (fun m => sumFin6 (fun k => A i m * (B m k * C k j))) :=
        sumFin6_congr (fun m => sumFin6_congr (fun k => CReal.mul_assoc _ _ _))
    _ = sumFin6 (fun m => A i m * sumFin6 (fun k => B m k * C k j)) :=
        sumFin6_congr (fun m => (sumFin6_mul_left _ _).symm)

theorem matVec_id (x : Vec6) : matVec matId x = x := by
  funext i; simp only [matVec, matId]
  rw [sumFin6_congr (fun k => CReal.mul_comm _ _)]
  exact sumFin6_ite_right i x

theorem matVec_matMul (A B : Mat6) (x : Vec6) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  calc sumFin6 (fun k => sumFin6 (fun m => A i m * B m k) * x k)
      = sumFin6 (fun k => sumFin6 (fun m => A i m * B m k * x k)) :=
        sumFin6_congr (fun k => sumFin6_mul_right _ _)
    _ = sumFin6 (fun m => sumFin6 (fun k => A i m * B m k * x k)) := sumFin6_swap _
    _ = sumFin6 (fun m => sumFin6 (fun k => A i m * (B m k * x k))) :=
        sumFin6_congr (fun m => sumFin6_congr (fun k => CReal.mul_assoc _ _ _))
    _ = sumFin6 (fun m => A i m * sumFin6 (fun k => B m k * x k)) :=
        sumFin6_congr (fun m => (sumFin6_mul_left _ _).symm)

theorem matTrans_matMul (A B : Mat6) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  dsimp only [matTrans, matMul]
  apply sumFin6_congr; intro k
  exact CReal.mul_comm _ _

theorem matTrans_trans (A : Mat6) : matTrans (matTrans A) = A := rfl

theorem dot6_matVec_adj (A : Mat6) (x y : Vec6) :
    dot6 (matVec A x) y = dot6 x (matVec (matTrans A) y) := by
  calc sumFin6 (fun i => sumFin6 (fun j => A i j * x j) * y i)
      = sumFin6 (fun i => sumFin6 (fun j => A i j * x j * y i)) :=
        sumFin6_congr (fun i => sumFin6_mul_right _ _)
    _ = sumFin6 (fun j => sumFin6 (fun i => A i j * x j * y i)) := sumFin6_swap _
    _ = sumFin6 (fun j => sumFin6 (fun i => x j * (A i j * y i))) :=
        sumFin6_congr (fun j => sumFin6_congr (fun i => by
          rw [CReal.mul_comm (A i j) (x j), CReal.mul_assoc]))
    _ = sumFin6 (fun j => x j * sumFin6 (fun i => matTrans A j i * y i)) :=
        sumFin6_congr (fun j => (sumFin6_mul_left _ _).symm)

def IsOrthogonal6 (A : Mat6) : Prop :=
  matMul (matTrans A) A = matId ∧ matMul A (matTrans A) = matId

structure O6 where
  mat : Mat6
  orth : IsOrthogonal6 mat

theorem O6.ext {A B : O6} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; simp only at h; subst h; rfl

noncomputable def O6.id : O6 :=
  ⟨matId, ⟨by rw [show matTrans matId = matId by funext i j; simp [matTrans, matId]; split <;> split <;> simp_all, matMul_id_left],
           by rw [show matTrans matId = matId by funext i j; simp [matTrans, matId]; split <;> split <;> simp_all, matMul_id_left]⟩⟩

theorem isOrthogonal6_mul {A B : Mat6} (hA : IsOrthogonal6 A) (hB : IsOrthogonal6 B) :
    IsOrthogonal6 (matMul A B) := by
  constructor
  · rw [matTrans_matMul, matMul_assoc, ← matMul_assoc (matTrans A) A B, hA.1, matMul_id_left, hB.1]
  · rw [matTrans_matMul, matMul_assoc, ← matMul_assoc B (matTrans B) (matTrans A), hB.2, matMul_id_left, hA.2]

theorem isOrthogonal6_trans {A : Mat6} (hA : IsOrthogonal6 A) :
    IsOrthogonal6 (matTrans A) :=
  ⟨by rw [matTrans_trans]; exact hA.2, by rw [matTrans_trans]; exact hA.1⟩

noncomputable def O6.mul (A B : O6) : O6 :=
  ⟨matMul A.mat B.mat, isOrthogonal6_mul A.orth B.orth⟩

noncomputable def O6.inv (A : O6) : O6 :=
  ⟨matTrans A.mat, isOrthogonal6_trans A.orth⟩

noncomputable def O6.pow (A : O6) : Nat → O6
  | 0 => O6.id
  | k + 1 => O6.mul (O6.pow A k) A

theorem O6.pow_mat (A : O6) (k : Nat) : (A.pow k).mat = matPow A.mat k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [O6.pow, O6.mul, matPow, ih]

theorem dot6_orth (A : O6) (x y : Vec6) :
    dot6 (matVec A.mat x) (matVec A.mat y) = dot6 x y := by
  rw [dot6_matVec_adj, ← matVec_matMul, A.orth.1, matVec_id]

noncomputable def O6.actS5 (A : O6) (x : S5) : S5 :=
  ⟨matVec A.mat x.1, by unfold IsUnit6 normSq6; rw [dot6_orth]; exact x.2⟩

-- Block-diagonal matrices of 3 2x2 blocks
@[simp] theorem fin6_val0 : (0 : Fin 6).1 = 0 := rfl
@[simp] theorem fin6_val1 : (1 : Fin 6).1 = 1 := rfl
@[simp] theorem fin6_val2 : (2 : Fin 6).1 = 2 := rfl
@[simp] theorem fin6_val3 : (3 : Fin 6).1 = 3 := rfl
@[simp] theorem fin6_val4 : (4 : Fin 6).1 = 4 := rfl
@[simp] theorem fin6_val5 : (5 : Fin 6).1 = 5 := rfl

noncomputable def blockDiag3 (B0 B1 B2 : Mat2) : Mat6 := fun i j =>
  if hi0 : i.1 < 2 then
    if hj0 : j.1 < 2 then B0 ⟨i.1, hi0⟩ ⟨j.1, hj0⟩ else 0
  else if hi1 : i.1 < 4 then
    if hj1 : 2 ≤ j.1 ∧ j.1 < 4 then B1 ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ else 0
  else
    if hj2 : 4 ≤ j.1 then B2 ⟨i.1 - 4, by omega⟩ ⟨j.1 - 4, by omega⟩ else 0

theorem blockDiag3_mul (A0 A1 A2 B0 B1 B2 : Mat2) :
    matMul (blockDiag3 A0 A1 A2) (blockDiag3 B0 B1 B2) =
    blockDiag3 (mat2Mul A0 B0) (mat2Mul A1 B1) (mat2Mul A2 B2) := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp [matMul, sumFin6, blockDiag3, mat2Mul, CReal.mul_zero, CReal.add_zero]
  | 2, 2 | 2, 3 | 3, 2 | 3, 3 =>
    simp [matMul, sumFin6, blockDiag3, mat2Mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero]
  | 4, 4 | 4, 5 | 5, 4 | 5, 5 =>
    simp [matMul, sumFin6, blockDiag3, mat2Mul, CReal.mul_zero, CReal.zero_add]
  | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 4 | 2, 5 | 3, 0 | 3, 1 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 =>
    simp [matMul, sumFin6, blockDiag3, CReal.zero_mul, CReal.mul_zero, CReal.add_zero]
  | _ + 6, _ => omega
  | _, _ + 6 => omega

theorem blockDiag3_trans (B0 B1 B2 : Mat2) :
    matTrans (blockDiag3 B0 B1 B2) = blockDiag3 (mat2Trans B0) (mat2Trans B1) (mat2Trans B2) := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1
  | 2, 2 | 2, 3 | 3, 2 | 3, 3
  | 4, 4 | 4, 5 | 5, 4 | 5, 5
  | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 4 | 2, 5 | 3, 0 | 3, 1 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 =>
    simp [matTrans, blockDiag3, mat2Trans]
  | _ + 6, _ => omega
  | _, _ + 6 => omega

theorem blockDiag3_id : blockDiag3 mat2Id mat2Id mat2Id = matId := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1
  | 2, 2 | 2, 3 | 3, 2 | 3, 3
  | 4, 4 | 4, 5 | 5, 4 | 5, 5
  | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 4 | 2, 5 | 3, 0 | 3, 1 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 2 | 5, 3 =>
    simp [blockDiag3, mat2Id, matId]
  | _ + 6, _ => omega
  | _, _ + 6 => omega

theorem blockDiag3_orth {B0 B1 B2 : Mat2}
    (h0 : mat2Mul (mat2Trans B0) B0 = mat2Id ∧ mat2Mul B0 (mat2Trans B0) = mat2Id)
    (h1 : mat2Mul (mat2Trans B1) B1 = mat2Id ∧ mat2Mul B1 (mat2Trans B1) = mat2Id)
    (h2 : mat2Mul (mat2Trans B2) B2 = mat2Id ∧ mat2Mul B2 (mat2Trans B2) = mat2Id) :
    IsOrthogonal6 (blockDiag3 B0 B1 B2) := by
  constructor
  · rw [blockDiag3_trans, blockDiag3_mul, h0.1, h1.1, h2.1, blockDiag3_id]
  · rw [blockDiag3_trans, blockDiag3_mul, h0.2, h1.2, h2.2, blockDiag3_id]

-- gammaMat a b c = diag(R1^a, R1^b, R1^c)
noncomputable def gammaMat (a b c : Nat) : Mat6 :=
  blockDiag3 (mat2Pow R1 a) (mat2Pow R1 b) (mat2Pow R1 c)

theorem gammaMat_orth (a b c : Nat) : IsOrthogonal6 (gammaMat a b c) := by
  unfold gammaMat
  rw [R1_pow_eq a, R1_pow_eq b, R1_pow_eq c]
  exact blockDiag3_orth
    (rot2_orth (cheb_pyth CReal.c1_sq_add_s1_sq a))
    (rot2_orth (cheb_pyth CReal.c1_sq_add_s1_sq b))
    (rot2_orth (cheb_pyth CReal.c1_sq_add_s1_sq c))

noncomputable def gammaO6 (a b c : Nat) : O6 := ⟨gammaMat a b c, gammaMat_orth a b c⟩

theorem gammaMat_mul (a1 b1 c1' a2 b2 c2' : Nat) :
    matMul (gammaMat a1 b1 c1') (gammaMat a2 b2 c2') = gammaMat (a1 + a2) (b1 + b2) (c1' + c2') := by
  unfold gammaMat
  rw [blockDiag3_mul, ← mat2Pow_add, ← mat2Pow_add, ← mat2Pow_add]

theorem gammaMat_zero : gammaMat 0 0 0 = matId := by
  unfold gammaMat; simp [mat2Pow, blockDiag3_id]

theorem gammaMat_pow (a b c h : Nat) :
    matPow (gammaMat a b c) h = gammaMat (h * a) (h * b) (h * c) := by
  induction h with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]; exact gammaMat_zero.symm
  | succ h ih =>
    rw [matPow, ih, gammaMat_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]

theorem gammaMat_mod11 (a b c : Nat) :
    gammaMat a b c = gammaMat (a % 11) (b % 11) (c % 11) := by
  unfold gammaMat
  rw [R1_pow_mod11 a, R1_pow_mod11 b, R1_pow_mod11 c]

theorem gammaMat_pow_11 (a b c : Nat) : matPow (gammaMat a b c) 11 = matId := by
  rw [gammaMat_pow, gammaMat_mod11]
  simp only [Nat.mul_mod_right]
  exact gammaMat_zero

noncomputable def gamma1O6 : O6 := gammaO6 1 2 3
noncomputable def gamma2O6 : O6 := gammaO6 1 2 4

theorem gamma_triple_free (s1 s2 s3 : Nat) (hs1 : s1 % 11 ≠ 0) (hs2 : s2 % 11 ≠ 0) (hs3 : s3 % 11 ≠ 0)
    (h : Nat) (hh1 : 1 ≤ h) (hh10 : h ≤ 10) (x : S5) :
    matVec (matPow (gammaMat s1 s2 s3) h) x.1 ≠ x.1 := by
  intro hfix
  rw [gammaMat_pow, gammaMat_mod11] at hfix
  have h_nz : ∀ a h0 : Fin 11, a.1 ≠ 0 → h0.1 ≠ 0 → (h0.1 * a.1) % 11 ≠ 0 := by decide
  have hn0 : ∀ a : Nat, a % 11 ≠ 0 → (h * a) % 11 ≠ 0 := by
    intro a ha hm
    have hha : (h * (a % 11)) % 11 = 0 := by
      calc (h * (a % 11)) % 11 = ((h % 11) * (a % 11)) % 11 := by
            rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hh10)]
        _ = (h * a) % 11 := (Nat.mul_mod h a 11).symm
        _ = 0 := hm
    exact h_nz ⟨a % 11, Nat.mod_lt _ (by decide)⟩ ⟨h, Nat.lt_succ_of_le hh10⟩ ha (Nat.ne_of_gt hh1) hha
  have hm1 := hn0 s1 hs1
  have hm2 := hn0 s2 hs2
  have hm3 := hn0 s3 hs3
  let p0 : Vec2 := fun i => x.1 ⟨i.1, by omega⟩
  let p1 : Vec2 := fun i => x.1 ⟨i.1 + 2, by omega⟩
  let p2 : Vec2 := fun i => x.1 ⟨i.1 + 4, by omega⟩
  have hp0 : mat2Vec (mat2Pow R1 ((h * s1) % 11)) p0 = p0 := by
    funext i; rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      have e := congrFun hfix 0
      simpa [matVec, sumFin6, gammaMat, blockDiag3, mat2Vec, p0, CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using e
    | 1 =>
      have e := congrFun hfix 1
      simpa [matVec, sumFin6, gammaMat, blockDiag3, mat2Vec, p0, CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using e
    | _ + 2 => omega
  have hp1 : mat2Vec (mat2Pow R1 ((h * s2) % 11)) p1 = p1 := by
    funext i; rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      have e := congrFun hfix 2
      simpa [matVec, sumFin6, gammaMat, blockDiag3, mat2Vec, p1, CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using e
    | 1 =>
      have e := congrFun hfix 3
      simpa [matVec, sumFin6, gammaMat, blockDiag3, mat2Vec, p1, CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using e
    | _ + 2 => omega
  have hp2 : mat2Vec (mat2Pow R1 ((h * s3) % 11)) p2 = p2 := by
    funext i; rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      have e := congrFun hfix 4
      simpa [matVec, sumFin6, gammaMat, blockDiag3, mat2Vec, p2, CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using e
    | 1 =>
      have e := congrFun hfix 5
      simpa [matVec, sumFin6, gammaMat, blockDiag3, mat2Vec, p2, CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using e
    | _ + 2 => omega
  rw [R1_pow_eq] at hp0 hp1 hp2
  have hz0 := rot2_fixed_zero (cheb_pyth CReal.c1_sq_add_s1_sq _)
    (chebT_c1_ne_one _ (Nat.pos_of_ne_zero hm1) (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))) p0 hp0
  have hz1 := rot2_fixed_zero (cheb_pyth CReal.c1_sq_add_s1_sq _)
    (chebT_c1_ne_one _ (Nat.pos_of_ne_zero hm2) (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))) p1 hp1
  have hz2 := rot2_fixed_zero (cheb_pyth CReal.c1_sq_add_s1_sq _)
    (chebT_c1_ne_one _ (Nat.pos_of_ne_zero hm3) (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))) p2 hp2
  have hx_norm := x.2
  have hx0 : x.1 0 = 0 := hz0.1
  have hx1 : x.1 1 = 0 := hz0.2
  have hx2 : x.1 2 = 0 := hz1.1
  have hx3 : x.1 3 = 0 := hz1.2
  have hx4 : x.1 4 = 0 := hz2.1
  have hx5 : x.1 5 = 0 := hz2.2
  unfold IsUnit6 normSq6 dot6 sumFin6 at hx_norm
  dsimp only at hx_norm
  rw [hx0, hx1, hx2, hx3, hx4, hx5] at hx_norm
  simp only [CReal.zero_mul, CReal.add_zero] at hx_norm
  exact CReal.zero_ne_one hx_norm

theorem gamma1_free : ∀ h : Nat, 1 ≤ h → h ≤ 10 → ∀ x : S5,
    matVec (matPow gamma1O6.mat h) x.1 ≠ x.1 :=
  gamma_triple_free 1 2 3 (by decide) (by decide) (by decide)

theorem gamma2_free : ∀ h : Nat, 1 ≤ h → h ≤ 10 → ∀ x : S5,
    matVec (matPow gamma2O6.mat h) x.1 ≠ x.1 :=
  gamma_triple_free 1 2 4 (by decide) (by decide) (by decide)

end SpectralCounterexample


-- ============================================================================
-- PART 4: Trace Invariance and Non-Conjugacy of Gamma_1 and Gamma_2 in O(6)
-- ============================================================================

namespace SpectralCounterexample

open CReal

noncomputable def trace6 (A : Mat6) : CReal := sumFin6 (fun i => A i i)

theorem trace6_mul_comm (A B : Mat6) : trace6 (matMul A B) = trace6 (matMul B A) := by
  unfold trace6 matMul
  rw [sumFin6_swap]
  apply sumFin6_congr; intro k
  apply sumFin6_congr; intro i
  exact CReal.mul_comm _ _

theorem trace6_conj (A : O6) (B C : Mat6) (h : matMul A.mat B = matMul C A.mat) :
    trace6 B = trace6 C := by
  have h1 : matMul (matMul A.mat B) (matTrans A.mat) = matMul (matMul C A.mat) (matTrans A.mat) :=
    congrArg (fun M => matMul M (matTrans A.mat)) h
  rw [matMul_assoc C A.mat (matTrans A.mat), A.orth.2, matMul_id_right] at h1
  have ht := congrArg trace6 h1
  rw [trace6_mul_comm (matMul A.mat B) (matTrans A.mat),
      ← matMul_assoc (matTrans A.mat) A.mat B, A.orth.1, matMul_id_left] at ht
  exact ht

theorem trace6_blockDiag3 (B0 B1 B2 : Mat2) :
    trace6 (blockDiag3 B0 B1 B2) = B0 0 0 + B0 1 1 + B1 0 0 + B1 1 1 + B2 0 0 + B2 1 1 := by
  simp [trace6, sumFin6, blockDiag3]

theorem trace6_gammaMat (a b c : Nat) :
    trace6 (gammaMat a b c) =
    CReal.ofQ (Q.ofInt 2) * (chebT a CReal.c1 + chebT b CReal.c1 + chebT c CReal.c1) := by
  unfold gammaMat
  rw [trace6_blockDiag3, R1_pow_eq a, R1_pow_eq b, R1_pow_eq c]
  simp [rot2]
  have h2 : CReal.ofQ (Q.ofInt 2) = 1 + 1 := by
    rw [show Q.ofInt 2 = 1 + 1 by decide, CReal.ofQ_add]; rfl
  rw [h2, CReal.right_distrib, CReal.one_mul]
  ac_rfl

theorem chebT_11_sub (k : Nat) (hk : k ≤ 11) :
    chebT (11 - k) CReal.c1 = chebT k CReal.c1 := by
  have horth := (rot2_orth (cheb_pyth CReal.c1_sq_add_s1_sq k)).1
  rw [← R1_pow_eq k] at horth
  have hprod : mat2Mul (mat2Pow R1 k) (mat2Pow R1 (11 - k)) = mat2Id := by
    rw [← mat2Pow_add, Nat.add_sub_of_le hk, R1_pow_11]
  have hinv : mat2Pow R1 (11 - k) = mat2Trans (mat2Pow R1 k) := by
    calc mat2Pow R1 (11 - k) = mat2Mul mat2Id (mat2Pow R1 (11 - k)) := (mat2Mul_id_left _).symm
      _ = mat2Mul (mat2Mul (mat2Trans (mat2Pow R1 k)) (mat2Pow R1 k)) (mat2Pow R1 (11 - k)) := by rw [horth]
      _ = mat2Mul (mat2Trans (mat2Pow R1 k)) (mat2Mul (mat2Pow R1 k) (mat2Pow R1 (11 - k))) := mat2Mul_assoc _ _ _
      _ = mat2Mul (mat2Trans (mat2Pow R1 k)) mat2Id := by rw [hprod]
      _ = mat2Trans (mat2Pow R1 k) := mat2Mul_id_right _
  have h00 := congrArg (fun M => M 0 0) hinv
  rw [R1_pow_eq (11 - k), R1_pow_eq k] at h00
  simpa [mat2Trans, rot2] using h00

def min11 (k : Nat) : Nat := if k % 11 ≤ 5 then k % 11 else 11 - k % 11

theorem chebT_min11 (k : Nat) : chebT k CReal.c1 = chebT (min11 k) CReal.c1 := by
  have hmod : chebT k CReal.c1 = chebT (k % 11) CReal.c1 := by
    have h00 := congrArg (fun M => M 0 0) (R1_pow_mod11 k)
    rw [R1_pow_eq k, R1_pow_eq (k % 11)] at h00
    simpa [rot2] using h00
  rw [hmod]
  unfold min11
  split
  · rfl
  · exact (chebT_11_sub (k % 11) (Nat.le_of_lt (Nat.mod_lt k (by decide)))).symm

-- Exact polynomial trimming and Bezout certificates against fIPoly at c1
def ipTrim : List Int → List Int
  | [] => []
  | a :: p =>
    let p' := ipTrim p
    if p'.isEmpty && a == 0 then [] else a :: p'

theorem ipEval_trim (p : List Int) (x : CReal) : ipEval (ipTrim p) x = ipEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [ipTrim]
    by_cases h : ((ipTrim p).isEmpty && (a == 0)) = true
    · simp [h]
      rw [Bool.and_eq_true] at h
      have hp : ipTrim p = [] := by
        cases htr : ipTrim p
        · rfl
        · simp [htr] at h
      have ha : a = 0 := beq_iff_eq.mp h.2
      change 0 = CReal.ofQ (Q.ofInt a) + x * ipEval p x
      rw [← ih, hp, ha]
      simp only [ipEval, CReal.mul_zero, CReal.add_zero]
      rfl
    · have hf : ((ipTrim p).isEmpty && (a == 0)) = false := by
        cases hc : (ipTrim p).isEmpty && (a == 0)
        · rfl
        · exact absurd hc h
      simp [hf, ipEval, ih]

def traceIPoly (a b c : Nat) : List Int :=
  ipAdd (chebTPoly a) (ipAdd (chebTPoly b) (chebTPoly c))

theorem ipEval_traceIPoly (a b c : Nat) :
    ipEval (traceIPoly a b c) CReal.c1 =
    chebT a CReal.c1 + chebT b CReal.c1 + chebT c CReal.c1 := by
  unfold traceIPoly chebT
  rw [ipEval_add, ipEval_add, CReal.add_assoc]

def bezoutTriple (t : Nat) : List Int × List Int × Int :=
  match t with
  | 0 => ([-2526, 1876, -2264, -4592, -480], [313, 574, 60], 10417)
  | 1 => ([30, 12, -128, -32, 96], [19, -12, -32, 24], -11)
  | 2 => ([14, -12, -224, 32, 256], [3, -44, -24, 64], -11)
  | 3 => ([32, -40, -72, 48, 32], [21, -6, -48, 16, 16], -11)
  | 4 => ([4, -16, 112, -16, -128], [-3, 2, 72, -8, -64], -11)
  | _ => ([2, -52, 56, 80, -64], [11, -50, 16, 56, -32], 11)

theorem bezout_certs_ok :
    ∀ t : Fin 6,
      let (A, B, D) := bezoutTriple t.1
      let P := ipSub (traceIPoly 1 2 3)
        (traceIPoly (min11 (t.1 * 1)) (min11 (t.1 * 2)) (min11 (t.1 * 4)))
      ipTrim (ipAdd (ipMul A P) (ipMul B fIPoly)) = [D] ∧ D ≠ 0 := by
  decide

theorem ofQ_ofInt_ne_zero {D : Int} (hD : D ≠ 0) : CReal.ofQ (Q.ofInt D) ≠ 0 := by
  intro h0
  by_cases hpos : 0 < D
  · have hq : (0 : Q) < Q.ofInt D := by
      refine ⟨(Q.ofInt_le 0 D).mp (by omega), fun hc => ?_⟩
      have := (Q.ofInt_le D 0).mpr hc
      omega
    have hcr := CReal.ofQ_pos hq
    rw [h0] at hcr
    exact CReal.not_pos_zero hcr
  · have hq : (0 : Q) < Q.ofInt (-D) := by
      refine ⟨(Q.ofInt_le 0 (-D)).mp (by omega), fun hc => ?_⟩
      have := (Q.ofInt_le (-D) 0).mpr hc
      omega
    have hcr := CReal.ofQ_pos hq
    have hneg : CReal.ofQ (Q.ofInt (-D)) = -CReal.ofQ (Q.ofInt D) := by
      have hsum : Q.ofInt (-D) + Q.ofInt D = 0 := by
        rw [← Q.ofInt_add]
        have hz : -D + D = 0 := by omega
        rw [hz]; rfl
      have hs := congrArg CReal.ofQ hsum
      rw [CReal.ofQ_add] at hs
      change CReal.ofQ (Q.ofInt (-D)) + CReal.ofQ (Q.ofInt D) = 0 at hs
      have hs2 := congrArg (fun t => t + -CReal.ofQ (Q.ofInt D)) hs
      rw [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] at hs2
      exact hs2
    rw [hneg, h0, creal_neg_zero] at hcr
    exact CReal.not_pos_zero hcr

theorem trace_poly_ne_zero_of_min11 (t : Fin 6) :
    chebT 1 CReal.c1 + chebT 2 CReal.c1 + chebT 3 CReal.c1 ≠
    chebT (min11 (t.1 * 1)) CReal.c1 + chebT (min11 (t.1 * 2)) CReal.c1 +
      chebT (min11 (t.1 * 4)) CReal.c1 := by
  intro heq
  have hcert := bezout_certs_ok t
  let A := (bezoutTriple t.1).1
  let B := (bezoutTriple t.1).2.1
  let D := (bezoutTriple t.1).2.2
  let P := ipSub (traceIPoly 1 2 3)
    (traceIPoly (min11 (t.1 * 1)) (min11 (t.1 * 2)) (min11 (t.1 * 4)))
  have hP0 : ipEval P CReal.c1 = 0 := by
    change ipEval (ipSub (traceIPoly 1 2 3) (traceIPoly (min11 (t.1 * 1)) (min11 (t.1 * 2)) (min11 (t.1 * 4)))) CReal.c1 = 0
    rw [ipEval_sub, ipEval_traceIPoly, ipEval_traceIPoly, heq, creal_sub_self]
  have hf0 : ipEval fIPoly CReal.c1 = 0 := by
    rw [ipEval_fIPoly, CReal.fPolyR_c1]
  have hid : ipEval (ipTrim (ipAdd (ipMul A P) (ipMul B fIPoly))) CReal.c1 = ipEval [D] CReal.c1 :=
    congrArg (fun p => ipEval p CReal.c1) hcert.1
  rw [ipEval_trim, ipEval_add, ipEval_mul, ipEval_mul, hP0, hf0,
      CReal.mul_zero, CReal.mul_zero, CReal.add_zero] at hid
  have hD : ipEval [D] CReal.c1 = CReal.ofQ (Q.ofInt D) := by
    simp only [ipEval, CReal.mul_zero, CReal.add_zero]
  rw [hD] at hid
  exact ofQ_ofInt_ne_zero hcert.2 hid.symm

theorem gamma_not_conjugate_O6 (A : O6) (t : Nat) :
    matMul A.mat gamma1O6.mat ≠ matMul (gamma2O6.pow t).mat A.mat := by
  intro hconj
  have htr := trace6_conj A gamma1O6.mat (gamma2O6.pow t).mat hconj
  rw [O6.pow_mat] at htr
  change trace6 (gammaMat 1 2 3) = trace6 (matPow (gammaMat 1 2 4) t) at htr
  rw [gammaMat_pow, trace6_gammaMat, trace6_gammaMat] at htr
  have h2_ne : CReal.ofQ (Q.ofInt 2) ≠ 0 := by
    intro h0
    have hp : CReal.pos (CReal.ofQ (Q.ofInt 2)) := CReal.ofQ_pos (by decide)
    rw [h0] at hp
    exact CReal.not_pos_zero hp
  have hdiff : CReal.ofQ (Q.ofInt 2) *
      ((chebT 1 CReal.c1 + chebT 2 CReal.c1 + chebT 3 CReal.c1) -
       (chebT (t * 1) CReal.c1 + chebT (t * 2) CReal.c1 + chebT (t * 4) CReal.c1)) = 0 := by
    show CReal.ofQ (Q.ofInt 2) *
      ((chebT 1 CReal.c1 + chebT 2 CReal.c1 + chebT 3 CReal.c1) +
       -(chebT (t * 1) CReal.c1 + chebT (t * 2) CReal.c1 + chebT (t * 4) CReal.c1)) = 0
    rw [CReal.left_distrib, CReal.mul_neg, htr, CReal.add_neg_cancel]
  have heq0 := (creal_mul_eq_zero hdiff).resolve_left h2_ne
  have heq : chebT 1 CReal.c1 + chebT 2 CReal.c1 + chebT 3 CReal.c1 =
             chebT (t * 1) CReal.c1 + chebT (t * 2) CReal.c1 + chebT (t * 4) CReal.c1 := by
    let X := chebT 1 CReal.c1 + chebT 2 CReal.c1 + chebT 3 CReal.c1
    let Y := chebT (t * 1) CReal.c1 + chebT (t * 2) CReal.c1 + chebT (t * 4) CReal.c1
    change X = Y
    calc X = (X - Y) + Y := by
          show X = (X + -Y) + Y; rw [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
      _ = 0 + Y := by rw [heq0]
      _ = Y := CReal.zero_add Y
  rw [chebT_min11 (t * 1), chebT_min11 (t * 2), chebT_min11 (t * 4)] at heq
  have hmod_m : ∀ k : Nat, min11 (k * 1) = min11 ((k % 11) * 1) ∧
                           min11 (k * 2) = min11 ((k % 11) * 2) ∧
                           min11 (k * 4) = min11 ((k % 11) * 4) := by
    intro k
    refine ⟨?_, ?_, ?_⟩ <;> { unfold min11; simp only [Nat.mul_mod, Nat.mod_mod] }
  have hm := hmod_m t
  let u := t % 11
  have hu : u < 11 := Nat.mod_lt t (by decide)
  rw [hm.1, hm.2.1, hm.2.2] at heq
  change chebT 1 CReal.c1 + chebT 2 CReal.c1 + chebT 3 CReal.c1 =
         chebT (min11 (u * 1)) CReal.c1 + chebT (min11 (u * 2)) CReal.c1 +
         chebT (min11 (u * 4)) CReal.c1 at heq
  by_cases hu5 : u ≤ 5
  · exact trace_poly_ne_zero_of_min11 ⟨u, Nat.lt_succ_of_le hu5⟩ heq
  · have hsym : ∀ m : Nat, m ≤ 4 → min11 ((11 - u) * m) = min11 (u * m) := by
      intro m hm4
      have hmin_le : ∀ a : Fin 11, ∀ b : Nat, b ≤ 4 →
          min11 ((11 - a.1) * b) = min11 (a.1 * b) := by
        intro a b hb
        match b with
        | 0 => simp [min11]
        | 1 => revert a; decide
        | 2 => revert a; decide
        | 3 => revert a; decide
        | 4 => revert a; decide
        | _ + 5 => omega
      exact hmin_le ⟨u, hu⟩ m hm4
    rw [← hsym 1 (by decide), ← hsym 2 (by decide), ← hsym 4 (by decide)] at heq
    exact trace_poly_ne_zero_of_min11 ⟨11 - u, by omega⟩ heq

theorem matPow_conj_pow {A B C : Mat6} (h : matMul A B = matMul C A) :
    ∀ u : Nat, matMul A (matPow B u) = matMul (matPow C u) A
  | 0 => by simp [matPow, matMul_id_left, matMul_id_right]
  | u + 1 => by
    have ih := matPow_conj_pow h u
    calc matMul A (matPow B (u + 1))
        = matMul (matMul A (matPow B u)) B := by rw [matPow, matMul_assoc]
      _ = matMul (matMul (matPow C u) A) B := by rw [ih]
      _ = matMul (matPow C u) (matMul A B) := matMul_assoc _ _ _
      _ = matMul (matPow C u) (matMul C A) := by rw [h]
      _ = matMul (matPow C (u + 1)) A := by rw [← matMul_assoc, matPow]

theorem gamma2_not_conjugate_O6 (A : O6) (t : Nat) :
    matMul A.mat gamma2O6.mat ≠ matMul (gamma1O6.pow t).mat A.mat := by
  intro hconj
  rw [O6.pow_mat] at hconj
  have hmod1 : matPow gamma1O6.mat t = matPow gamma1O6.mat (t % 11) := by
    change matPow (gammaMat 1 2 3) t = matPow (gammaMat 1 2 3) (t % 11)
    rw [gammaMat_pow, gammaMat_pow, gammaMat_mod11 (t * 1), gammaMat_mod11 ((t % 11) * 1)]
    simp only [Nat.mul_mod, Nat.mod_mod]
  rw [hmod1] at hconj
  by_cases ht0 : t % 11 = 0
  · rw [ht0, matPow, matMul_id_left] at hconj
    have hid : gamma2O6.mat = matId := by
      calc gamma2O6.mat = matMul (matMul (matTrans A.mat) A.mat) gamma2O6.mat := by
            rw [A.orth.1, matMul_id_left]
        _ = matMul (matTrans A.mat) (matMul A.mat gamma2O6.mat) := matMul_assoc _ _ _
        _ = matMul (matTrans A.mat) A.mat := by rw [hconj]
        _ = matId := A.orth.1
    let e0 : S5 := ⟨fun i => if i = 0 then 1 else 0, by
      unfold IsUnit6 normSq6 dot6 sumFin6
      simp [CReal.one_mul, CReal.zero_mul, CReal.add_zero]⟩
    have hfix : matVec (matPow gamma2O6.mat 1) e0.1 = e0.1 := by
      rw [matPow, matPow, matMul_id_left, hid, matVec_id]
    exact gamma2_free 1 (by decide) (by decide) e0 hfix
  · have ht1 : 1 ≤ t % 11 := Nat.pos_of_ne_zero ht0
    have ht10 : t % 11 ≤ 10 := Nat.lt_succ_iff.mp (Nat.mod_lt t (by decide))
    let u := invMod11 (t % 11)
    have hpow := matPow_conj_pow hconj u
    have hu1 : matPow (matPow gamma1O6.mat (t % 11)) u = gamma1O6.mat := by
      change matPow (matPow (gammaMat 1 2 3) (t % 11)) u = gammaMat 1 2 3
      rw [gammaMat_pow, gammaMat_pow]
      rw [gammaMat_mod11 (u * (t % 11 * 1)) (u * (t % 11 * 2)) (u * (t % 11 * 3))]
      have hinv : (t % 11 * u) % 11 = 1 := invMod11_spec (t % 11) ht1 ht10
      have hm1 : (u * (t % 11 * 1)) % 11 = 1 := by
        rw [Nat.mul_one, Nat.mul_comm u (t % 11)]; exact hinv
      have hm2 : (u * (t % 11 * 2)) % 11 = 2 := by
        calc (u * (t % 11 * 2)) % 11 = ((t % 11 * u) * 2) % 11 := by
              rw [← Nat.mul_assoc, Nat.mul_comm u (t % 11)]
          _ = (((t % 11 * u) % 11) * (2 % 11)) % 11 := Nat.mul_mod _ _ 11
          _ = 2 := by rw [hinv]
      have hm3 : (u * (t % 11 * 3)) % 11 = 3 := by
        calc (u * (t % 11 * 3)) % 11 = ((t % 11 * u) * 3) % 11 := by
              rw [← Nat.mul_assoc, Nat.mul_comm u (t % 11)]
          _ = (((t % 11 * u) % 11) * (3 % 11)) % 11 := Nat.mul_mod _ _ 11
          _ = 3 := by rw [hinv]
      rw [hm1, hm2, hm3]
    rw [hu1] at hpow
    have hswap : matMul (matTrans A.mat) gamma1O6.mat = matMul (gamma2O6.pow u).mat (matTrans A.mat) := by
      rw [O6.pow_mat]
      calc matMul (matTrans A.mat) gamma1O6.mat
          = matMul (matTrans A.mat) (matMul (matMul gamma1O6.mat A.mat) (matTrans A.mat)) := by
            rw [matMul_assoc gamma1O6.mat A.mat (matTrans A.mat), A.orth.2, matMul_id_right]
        _ = matMul (matTrans A.mat) (matMul (matMul A.mat (matPow gamma2O6.mat u)) (matTrans A.mat)) := by
            rw [hpow]
        _ = matMul (matMul (matTrans A.mat) (matMul A.mat (matPow gamma2O6.mat u))) (matTrans A.mat) :=
            (matMul_assoc _ _ _).symm
        _ = matMul (matMul (matMul (matTrans A.mat) A.mat) (matPow gamma2O6.mat u)) (matTrans A.mat) := by
            rw [matMul_assoc (matTrans A.mat) A.mat (matPow gamma2O6.mat u)]
        _ = matMul (matPow gamma2O6.mat u) (matTrans A.mat) := by
            rw [A.orth.1, matMul_id_left]
    exact gamma_not_conjugate_O6 A.inv u hswap

-- Arithmetic Proposition 2.3 criterion check for L(11; 1, 2, 3) vs L(11; 1, 2, 4)
def signedMultisetMod11 (a b c h : Fin 11) : List Nat :=
  [ (h.1 * a.1) % 11, (11 - (h.1 * a.1) % 11) % 11,
    (h.1 * b.1) % 11, (11 - (h.1 * b.1) % 11) % 11,
    (h.1 * c.1) % 11, (11 - (h.1 * c.1) % 11) % 11 ]

def countNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if x == y then 1 else 0) + countNat x ys

theorem prop_2_3_lens_nonisometric :
    ∀ h : Fin 11, h.1 ≠ 0 →
      ∃ r : Fin 11, countNat r.1 (signedMultisetMod11 1 2 3 1) ≠
                    countNat r.1 (signedMultisetMod11 1 2 4 h) := by
  decide

end SpectralCounterexample


-- ============================================================================
-- PART 5A: Exact Length Spectrum Equality (Set + Primitive Lengths + Multiplicities)
-- ============================================================================

namespace SpectralCounterexample

open CReal

def IsUnitTangent6 (x v : Vec6) : Prop :=
  normSq6 x = 1 ∧ normSq6 v = 1 ∧ dot6 x v = 0

def IsCirclePoint (c s : CReal) : Prop :=
  c * c + s * s = 1

noncomputable def vec6Add (x y : Vec6) : Vec6 := fun i => x i + y i
noncomputable def vec6Smul (a : CReal) (x : Vec6) : Vec6 := fun i => a * x i

def IsClosedGeodesicAt (g : Mat6) (cL sL : CReal) (x v : Vec6) : Prop :=
  matVec g x = vec6Add (vec6Smul cL x) (vec6Smul sL v) ∧
  matVec g v = vec6Add (vec6Smul (-sL) x) (vec6Smul cL v)

def ExistsDeckClose (a b c : Nat) (cL sL : CReal) (x v : Vec6) : Prop :=
  ∃ h : Fin 11, IsClosedGeodesicAt (matPow (gammaMat a b c) h.1) cL sL x v

def tripleAt (s1 s2 s3 : Nat) (j : Fin 3) : Nat :=
  match j.1 with | 0 => s1 | 1 => s2 | _ => s3

-- 2D symplectic operator J = rot2 0 1, i.e. J(x0, x1) = (-x1, x0)
noncomputable def J2 (w : Vec2) : Vec2 := fun i => if i = 0 then -w 1 else w 0

noncomputable def vec2Add (x y : Vec2) : Vec2 := fun i => x i + y i
noncomputable def vec2Sub (x y : Vec2) : Vec2 := fun i => x i - y i
noncomputable def vec2Smul (a : CReal) (x : Vec2) : Vec2 := fun i => a * x i

theorem rot2_eq_smul_J2 (c s : CReal) (w : Vec2) :
    mat2Vec (rot2 c s) w = vec2Add (vec2Smul c w) (vec2Smul s (J2 w)) := by
  funext i; rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [mat2Vec, rot2, vec2Add, vec2Smul, J2, CReal.neg_mul, CReal.mul_neg]
  | 1 => simp [mat2Vec, rot2, vec2Add, vec2Smul, J2, CReal.add_comm]
  | _ + 2 => omega

theorem J2_smul (a : CReal) (w : Vec2) : J2 (vec2Smul a w) = vec2Smul a (J2 w) := by
  funext i; rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [J2, vec2Smul, CReal.mul_neg]
  | 1 => simp [J2, vec2Smul]
  | _ + 2 => omega

theorem J2_add (u w : Vec2) : J2 (vec2Add u w) = vec2Add (J2 u) (J2 w) := by
  funext i; rcases i with ⟨i, hi⟩
  match i with
  | 0 => simp [J2, vec2Add, CReal.neg_add]
  | 1 => simp [J2, vec2Add]
  | _ + 2 => omega

theorem J2_sub (u w : Vec2) : J2 (vec2Sub u w) = vec2Sub (J2 u) (J2 w) := by
  funext i; rcases i with ⟨i, hi⟩
  match i with
  | 0 =>
    simp [J2, vec2Sub]
    show -(u 1 + -w 1) = -u 1 + -(-w 1)
    rw [CReal.neg_add, CReal.neg_neg]
  | 1 => simp [J2, vec2Sub]
  | _ + 2 => omega

theorem rot2_comm_J2 (c s : CReal) (w : Vec2) :
    J2 (mat2Vec (rot2 c s) w) = mat2Vec (rot2 c s) (J2 w) := by
  rw [rot2_eq_smul_J2, J2_add, J2_smul, J2_smul, rot2_eq_smul_J2]

theorem rot2_sub_vanish {a b : CReal} {w : Vec2}
    (h : ∀ i : Fin 2, mat2Vec (rot2 a b) w i = 0) :
    (a = 0 ∧ b = 0) ∨ (w 0 = 0 ∧ w 1 = 0) := by
  have e0 : a * w 0 + -(b * w 1) = 0 := by
    have h0 := h 0
    simp only [mat2Vec, rot2] at h0; dsimp at h0
    rw [CReal.neg_mul] at h0; exact h0
  have e1 : b * w 0 + a * w 1 = 0 := by
    have h1 := h 1
    simp only [mat2Vec, rot2] at h1; dsimp at h1; exact h1
  have hcomb0 : (a * a + b * b) * w 0 = 0 := by
    have ha := congrArg (fun t => a * t) e0
    have hb := congrArg (fun t => b * t) e1
    rw [CReal.mul_zero] at ha hb
    have hs : a * (a * w 0 + -(b * w 1)) + b * (b * w 0 + a * w 1) = 0 := by
      rw [ha, hb, CReal.add_zero]
    have hsimp : a * (a * w 0 + -(b * w 1)) + b * (b * w 0 + a * w 1) = (a * a + b * b) * w 0 := by
      simp only [CReal.left_distrib, CReal.right_distrib, CReal.mul_neg]
      have hm : a * (b * w 1) = b * (a * w 1) := by ac_rfl
      rw [hm]
      calc a * (a * w 0) + -(b * (a * w 1)) + (b * (b * w 0) + b * (a * w 1))
          = (a * (a * w 0) + b * (b * w 0)) + (-(b * (a * w 1)) + b * (a * w 1)) := by ac_rfl
        _ = a * (a * w 0) + b * (b * w 0) := by rw [CReal.neg_add_cancel, CReal.add_zero]
        _ = a * a * w 0 + b * b * w 0 := by rw [← CReal.mul_assoc, ← CReal.mul_assoc]
    rw [hsimp] at hs; exact hs
  have hcomb1 : (a * a + b * b) * w 1 = 0 := by
    have ha := congrArg (fun t => (-b) * t) e0
    have hb := congrArg (fun t => a * t) e1
    rw [CReal.mul_zero] at ha hb
    have hs : (-b) * (a * w 0 + -(b * w 1)) + a * (b * w 0 + a * w 1) = 0 := by
      rw [ha, hb, CReal.add_zero]
    have hsimp : (-b) * (a * w 0 + -(b * w 1)) + a * (b * w 0 + a * w 1) = (a * a + b * b) * w 1 := by
      simp only [CReal.left_distrib, CReal.right_distrib, CReal.neg_mul, CReal.mul_neg,
                 CReal.neg_neg]
      have hm : b * (a * w 0) = a * (b * w 0) := by ac_rfl
      rw [hm]
      calc -(a * (b * w 0)) + b * (b * w 1) + (a * (b * w 0) + a * (a * w 1))
          = (a * (a * w 1) + b * (b * w 1)) + (-(a * (b * w 0)) + a * (b * w 0)) := by ac_rfl
        _ = a * (a * w 1) + b * (b * w 1) := by rw [CReal.neg_add_cancel, CReal.add_zero]
        _ = a * a * w 1 + b * b * w 1 := by rw [← CReal.mul_assoc, ← CReal.mul_assoc]
    rw [hsimp] at hs; exact hs
  by_cases hab : a * a + b * b = 0
  · exact Or.inl (creal_sq_add_sq_eq_zero hab)
  · exact Or.inr ⟨(creal_mul_eq_zero hcomb0).resolve_left hab,
                 (creal_mul_eq_zero hcomb1).resolve_left hab⟩

theorem block_geodesic_dichotomy {cj sj cL sL : CReal} {xj vj : Vec2}
    (hx : mat2Vec (rot2 cj sj) xj = vec2Add (vec2Smul cL xj) (vec2Smul sL vj))
    (hv : mat2Vec (rot2 cj sj) vj = vec2Add (vec2Smul (-sL) xj) (vec2Smul cL vj)) :
    let pj := vec2Sub xj (J2 vj)
    let qj := vec2Add xj (J2 vj)
    (((cj = cL ∧ sj = sL) ∨ (pj 0 = 0 ∧ pj 1 = 0)) ∧
     ((cj = cL ∧ sj = -sL) ∨ (qj 0 = 0 ∧ qj 1 = 0))) := by
  intro pj qj
  have sub_def : ∀ u v : CReal, u - v = u + -v := fun _ _ => rfl
  have hp_eq : ∀ i : Fin 2, mat2Vec (rot2 (cj - cL) (sj - sL)) pj i = 0 := by
    have h1 : mat2Vec (rot2 cj sj) pj = vec2Add (vec2Smul cL pj) (vec2Smul sL (J2 pj)) := by
      unfold pj
      have hlin : mat2Vec (rot2 cj sj) (vec2Sub xj (J2 vj)) =
                  vec2Sub (mat2Vec (rot2 cj sj) xj) (mat2Vec (rot2 cj sj) (J2 vj)) := by
        funext i
        simp only [mat2Vec, vec2Sub, sub_def, CReal.left_distrib, CReal.mul_neg, CReal.neg_add]
        ac_rfl
      rw [hlin, ← rot2_comm_J2, hx, hv, J2_add, J2_smul, J2_smul]
      funext i; rcases i with ⟨i, hi⟩
      match i with
      | 0 =>
        simp [vec2Sub, vec2Add, vec2Smul, J2, sub_def, CReal.left_distrib, CReal.mul_neg,
              CReal.neg_mul, CReal.neg_add, CReal.neg_neg]
        ac_rfl
      | 1 =>
        simp [vec2Sub, vec2Add, vec2Smul, J2, sub_def, CReal.left_distrib, CReal.mul_neg,
              CReal.neg_mul, CReal.neg_add, CReal.neg_neg]
        ac_rfl
      | _ + 2 => omega
    rw [rot2_eq_smul_J2] at h1
    intro i
    have hi := congrFun h1 i
    simp only [mat2Vec, rot2, vec2Add, vec2Smul] at hi ⊢
    rcases i with ⟨i, hi_lt⟩
    match i with
    | 0 =>
      simp [J2, CReal.mul_neg] at hi ⊢
      have heq : (cj - cL) * pj 0 + -(sj - sL) * pj 1 =
                 (cj * pj 0 + -(sj * pj 1)) - (cL * pj 0 + -(sL * pj 1)) := by
        simp only [sub_def, CReal.right_distrib, CReal.neg_mul,
                   CReal.neg_add, CReal.neg_neg]
        ac_rfl
      rw [heq, hi, creal_sub_self]
    | 1 =>
      simp [J2] at hi ⊢
      have heq : (sj - sL) * pj 0 + (cj - cL) * pj 1 =
                 (cj * pj 1 + sj * pj 0) - (cL * pj 1 + sL * pj 0) := by
        simp only [sub_def, CReal.right_distrib, CReal.neg_mul, CReal.neg_add]
        ac_rfl
      rw [heq, hi, creal_sub_self]
    | _ + 2 => omega
  have hq_eq : ∀ i : Fin 2, mat2Vec (rot2 (cj - cL) (sj + sL)) qj i = 0 := by
    have h1 : mat2Vec (rot2 cj sj) qj = vec2Add (vec2Smul cL qj) (vec2Smul (-sL) (J2 qj)) := by
      unfold qj
      have hlin : mat2Vec (rot2 cj sj) (vec2Add xj (J2 vj)) =
                  vec2Add (mat2Vec (rot2 cj sj) xj) (mat2Vec (rot2 cj sj) (J2 vj)) := by
        funext i; simp only [mat2Vec, vec2Add, CReal.left_distrib]; ac_rfl
      rw [hlin, ← rot2_comm_J2, hx, hv, J2_add, J2_smul, J2_smul]
      funext i; rcases i with ⟨i, hi⟩
      match i with
      | 0 =>
        simp [vec2Add, vec2Smul, J2, CReal.left_distrib, CReal.mul_neg,
              CReal.neg_mul, CReal.neg_add, CReal.neg_neg]
        ac_rfl
      | 1 =>
        simp [vec2Add, vec2Smul, J2, CReal.left_distrib, CReal.mul_neg,
              CReal.neg_mul, CReal.neg_neg]
        ac_rfl
      | _ + 2 => omega
    rw [rot2_eq_smul_J2] at h1
    intro i
    have hi := congrFun h1 i
    simp only [mat2Vec, rot2, vec2Add, vec2Smul] at hi ⊢
    rcases i with ⟨i, hi_lt⟩
    match i with
    | 0 =>
      simp [J2, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg] at hi ⊢
      have heq : (cj - cL) * qj 0 + -((sj + sL) * qj 1) =
                 (cj * qj 0 + -(sj * qj 1)) - (cL * qj 0 + sL * qj 1) := by
        simp only [sub_def, CReal.right_distrib, CReal.neg_mul, CReal.neg_add]
        ac_rfl
      rw [heq, hi, creal_sub_self]
    | 1 =>
      simp [J2, CReal.neg_mul] at hi ⊢
      have heq : (sj + sL) * qj 0 + (cj - cL) * qj 1 =
                 (cj * qj 1 + sj * qj 0) - (cL * qj 1 + -(sL * qj 0)) := by
        simp only [sub_def, CReal.right_distrib, CReal.neg_mul, CReal.neg_add, CReal.neg_neg]
        ac_rfl
      rw [heq, hi, creal_sub_self]
    | _ + 2 => omega
  have sub_eq_zero : ∀ a b : CReal, a - b = 0 → a = b := fun a b hab => by
    calc a = (a - b) + b := by show a = (a + -b) + b; rw [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero]
      _ = 0 + b := by rw [hab]
      _ = b := CReal.zero_add b
  have add_eq_zero : ∀ a b : CReal, a + b = 0 → a = -b := fun a b hab => by
    calc a = (a + b) + -b := by rw [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
      _ = 0 + -b := by rw [hab]
      _ = -b := CReal.zero_add _
  constructor
  · rcases rot2_sub_vanish hp_eq with ⟨h1, h2⟩ | h0
    · exact Or.inl ⟨sub_eq_zero cj cL h1, sub_eq_zero sj sL h2⟩
    · exact Or.inr h0
  · rcases rot2_sub_vanish hq_eq with ⟨h1, h2⟩ | h0
    · exact Or.inl ⟨sub_eq_zero cj cL h1, add_eq_zero sj sL h2⟩
    · exact Or.inr h0

theorem vec2_zero_of_pq_zero {xj vj : Vec2}
    (hp : vec2Sub xj (J2 vj) 0 = 0 ∧ vec2Sub xj (J2 vj) 1 = 0)
    (hq : vec2Add xj (J2 vj) 0 = 0 ∧ vec2Add xj (J2 vj) 1 = 0) :
    (xj 0 = 0 ∧ xj 1 = 0) ∧ (vj 0 = 0 ∧ vj 1 = 0) := by
  have h2_ne : CReal.ofQ (Q.ofInt 2) ≠ 0 := ofQ_ofInt_ne_zero (by decide)
  have h2x : ∀ k : Fin 2, CReal.ofQ (Q.ofInt 2) * xj k = 0 := by
    intro k
    have hpk : xj k - J2 vj k = 0 := by rcases k with ⟨k, hk⟩; match k with | 0 => exact hp.1 | 1 => exact hp.2 | _+2 => omega
    have hqk : xj k + J2 vj k = 0 := by rcases k with ⟨k, hk⟩; match k with | 0 => exact hq.1 | 1 => exact hq.2 | _+2 => omega
    have h2 : CReal.ofQ (Q.ofInt 2) = 1 + 1 := by rw [show Q.ofInt 2 = 1 + 1 by decide, CReal.ofQ_add]; rfl
    rw [h2, CReal.right_distrib, CReal.one_mul]
    calc xj k + xj k = (xj k - J2 vj k) + (xj k + J2 vj k) := by
          show xj k + xj k = (xj k + -J2 vj k) + (xj k + J2 vj k)
          rw [CReal.add_assoc (xj k) (-J2 vj k), CReal.add_comm (-J2 vj k) (xj k + J2 vj k),
              CReal.add_assoc (xj k) (J2 vj k) (-J2 vj k), CReal.add_neg_cancel, CReal.add_zero]
      _ = 0 + 0 := by rw [hpk, hqk]
      _ = 0 := CReal.zero_add 0
  have hx0 := (creal_mul_eq_zero (h2x 0)).resolve_left h2_ne
  have hx1 := (creal_mul_eq_zero (h2x 1)).resolve_left h2_ne
  have hv0 : vj 0 = 0 := by
    have hq1 : xj 1 + vj 0 = 0 := hq.2
    rw [hx1, CReal.zero_add] at hq1; exact hq1
  have hv1 : vj 1 = 0 := by
    have hq0 : xj 0 + -vj 1 = 0 := hq.1
    rw [hx0, CReal.zero_add] at hq0
    have := congrArg (fun t => -t) hq0
    rw [CReal.neg_neg, creal_neg_zero] at this; exact this
  exact ⟨⟨hx0, hx1⟩, ⟨hv0, hv1⟩⟩

theorem cheb_neg_U (k : Nat) (hk : k ≤ 11) :
    chebT (11 - k) CReal.c1 = chebT k CReal.c1 ∧
    CReal.s1 * chebU (11 - k) CReal.c1 = -(CReal.s1 * chebU k CReal.c1) := by
  have horth := (rot2_orth (cheb_pyth CReal.c1_sq_add_s1_sq k)).1
  rw [← R1_pow_eq k] at horth
  have hprod : mat2Mul (mat2Pow R1 k) (mat2Pow R1 (11 - k)) = mat2Id := by
    rw [← mat2Pow_add, Nat.add_sub_of_le hk, R1_pow_11]
  have hinv : mat2Pow R1 (11 - k) = mat2Trans (mat2Pow R1 k) := by
    calc mat2Pow R1 (11 - k) = mat2Mul mat2Id (mat2Pow R1 (11 - k)) := (mat2Mul_id_left _).symm
      _ = mat2Mul (mat2Mul (mat2Trans (mat2Pow R1 k)) (mat2Pow R1 k)) (mat2Pow R1 (11 - k)) := by rw [horth]
      _ = mat2Mul (mat2Trans (mat2Pow R1 k)) (mat2Mul (mat2Pow R1 k) (mat2Pow R1 (11 - k))) := mat2Mul_assoc _ _ _
      _ = mat2Mul (mat2Trans (mat2Pow R1 k)) mat2Id := by rw [hprod]
      _ = mat2Trans (mat2Pow R1 k) := mat2Mul_id_right _
  have h00 := congrArg (fun M => M 0 0) hinv
  have h10 := congrArg (fun M => M 1 0) hinv
  rw [R1_pow_eq (11 - k), R1_pow_eq k] at h00 h10
  simp [mat2Trans, rot2] at h00 h10
  exact ⟨h00, h10⟩

noncomputable def coordGeodesic (j : Fin 3) (orient : Bool) : Vec6 × Vec6 :=
  let x : Vec6 := fun i => if i.1 = 2 * j.1 then 1 else 0
  let v : Vec6 := fun i => if i.1 = 2 * j.1 + 1 then (if orient then 1 else -1) else 0
  (x, v)

theorem coordGeodesic_unit (j : Fin 3) (orient : Bool) :
    IsUnitTangent6 (coordGeodesic j orient).1 (coordGeodesic j orient).2 := by
  rcases j with ⟨j, hj⟩
  match j with
  | 0 | 1 | 2 =>
    cases orient <;> refine ⟨?_, ?_, ?_⟩ <;>
    { try unfold normSq6
      unfold dot6 sumFin6 coordGeodesic
      simp [CReal.one_mul, CReal.zero_mul, CReal.mul_zero, creal_mul_neg_neg, CReal.add_zero, CReal.zero_add] }
  | _ + 3 => omega

theorem mod11_mul_left (a b : Nat) : ((a % 11) * b) % 11 = (a * b) % 11 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod11_mul_right (a b : Nat) : (a * (b % 11)) % 11 = (a * b) % 11 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem coordGeodesic_closes (s1 s2 s3 : Nat) (hs1 : s1 % 11 ≠ 0) (hs2 : s2 % 11 ≠ 0) (hs3 : s3 % 11 ≠ 0)
    (m : Fin 11) (j : Fin 3) (orient : Bool) :
    ExistsDeckClose s1 s2 s3 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1)
      (coordGeodesic j orient).1 (coordGeodesic j orient).2 := by
  have aux : ∀ (sj : Nat), sj % 11 ≠ 0 →
      ∃ h : Fin 11, mat2Pow R1 ((h.1 * sj) % 11) =
        rot2 (chebT m.1 CReal.c1) (if orient then CReal.s1 * chebU m.1 CReal.c1 else -(CReal.s1 * chebU m.1 CReal.c1)) := by
    intro sj hsj
    let target := if orient then m.1 else (11 - m.1) % 11
    let h : Nat := (target * invMod11 (sj % 11)) % 11
    refine ⟨⟨h, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have hsj_mod : (h * sj) % 11 = target := by
      have h1 : 1 ≤ sj % 11 := Nat.pos_of_ne_zero hsj
      have h10 : sj % 11 ≤ 10 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have hinv := invMod11_spec (sj % 11) h1 h10
      have h_lt_t : target < 11 := by
        unfold target; split
        · exact m.2
        · exact Nat.mod_lt _ (by decide)
      calc (h * sj) % 11
          = (target * invMod11 (sj % 11) * sj) % 11 := mod11_mul_left _ sj
        _ = (target * (sj * invMod11 (sj % 11))) % 11 := by
              rw [Nat.mul_assoc, Nat.mul_comm (invMod11 _) sj]
        _ = (target * ((sj * invMod11 (sj % 11)) % 11)) % 11 := (mod11_mul_right _ _).symm
        _ = (target * ((sj % 11 * invMod11 (sj % 11)) % 11)) % 11 := by
              rw [mod11_mul_left sj (invMod11 _)]
        _ = (target * 1) % 11 := by rw [hinv]
        _ = target := by rw [Nat.mul_one, Nat.mod_eq_of_lt h_lt_t]
    rw [hsj_mod]
    cases orient
    · dsimp [target]
      by_cases hm0 : m.1 = 0
      · rw [hm0]
        simp [R1_pow_eq, chebU_zero, CReal.mul_zero, creal_neg_zero]
      · have hmod : (11 - m.1) % 11 = 11 - m.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, R1_pow_eq]
        have hneg := cheb_neg_U m.1 (Nat.le_of_lt m.2)
        rw [hneg.1, hneg.2]
    · dsimp [target]; rw [R1_pow_eq]
  rcases j with ⟨j, hj⟩
  match j with
  | 0 =>
    rcases aux s1 hs1 with ⟨h, hrb0⟩
    refine ⟨h, ?_⟩
    rw [gammaMat_pow, gammaMat_mod11]
    change IsClosedGeodesicAt (gammaMat ((h.1 * s1) % 11) ((h.1 * s2) % 11) ((h.1 * s3) % 11)) _ _ _ _
    unfold IsClosedGeodesicAt gammaMat
    rw [hrb0]
    cases orient <;> constructor <;> funext i <;> rcases i with ⟨i, hi⟩ <;>
    (match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp [matVec, sumFin6, blockDiag3, coordGeodesic, vec6Add, vec6Smul,
              rot2, CReal.mul_one, CReal.mul_zero,
              CReal.add_zero, CReal.zero_add, creal_neg_zero, CReal.mul_neg]
        <;> first | rfl | exact CReal.neg_neg _
      | _ + 6 => omega)
  | 1 =>
    rcases aux s2 hs2 with ⟨h, hrb1⟩
    refine ⟨h, ?_⟩
    rw [gammaMat_pow, gammaMat_mod11]
    change IsClosedGeodesicAt (gammaMat ((h.1 * s1) % 11) ((h.1 * s2) % 11) ((h.1 * s3) % 11)) _ _ _ _
    unfold IsClosedGeodesicAt gammaMat
    rw [hrb1]
    cases orient <;> constructor <;> funext i <;> rcases i with ⟨i, hi⟩ <;>
    (match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp [matVec, sumFin6, blockDiag3, coordGeodesic, vec6Add, vec6Smul,
              rot2, CReal.mul_one, CReal.mul_zero,
              CReal.add_zero, CReal.zero_add, creal_neg_zero, CReal.mul_neg]
        <;> first | rfl | exact CReal.neg_neg _
      | _ + 6 => omega)
  | 2 =>
    rcases aux s3 hs3 with ⟨h, hrb2⟩
    refine ⟨h, ?_⟩
    rw [gammaMat_pow, gammaMat_mod11]
    change IsClosedGeodesicAt (gammaMat ((h.1 * s1) % 11) ((h.1 * s2) % 11) ((h.1 * s3) % 11)) _ _ _ _
    unfold IsClosedGeodesicAt gammaMat
    rw [hrb2]
    cases orient <;> constructor <;> funext i <;> rcases i with ⟨i, hi⟩ <;>
    (match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp [matVec, sumFin6, blockDiag3, coordGeodesic, vec6Add, vec6Smul,
              rot2, CReal.mul_one, CReal.mul_zero,
              CReal.add_zero, CReal.zero_add, creal_neg_zero, CReal.mul_neg]
        <;> first | rfl | exact CReal.neg_neg _
      | _ + 6 => omega)
  | _ + 3 => omega

theorem sin_R1_pow_ne_zero (k : Nat) (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    CReal.s1 * chebU k CReal.c1 ≠ 0 := by
  intro hs0
  have hpy := cheb_pyth CReal.c1_sq_add_s1_sq k
  rw [hs0, CReal.mul_zero, CReal.add_zero] at hpy
  have hsq : mat2Pow R1 (2 * k) = mat2Id := by
    rw [Nat.mul_comm 2 k, mat2Pow_mul, mat2Pow, mat2Pow, mat2Pow, mat2Mul_id_left, R1_pow_eq k, hs0, rot2_mul]
    simp only [CReal.zero_mul, CReal.mul_zero, creal_sub_zero, CReal.add_zero, hpy, rot2_id]
  have hk_nz : ∀ a : Fin 11, a.1 ≠ 0 → (2 * a.1) % 11 ≠ 0 := by decide
  have hne : (2 * k) % 11 ≠ 0 := hk_nz ⟨k, Nat.lt_succ_of_le hk10⟩ (Nat.ne_of_gt hk1)
  rw [R1_pow_mod11] at hsq
  exact R1_pow_ne_id ((2 * k) % 11) (Nat.pos_of_ne_zero hne) (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))) hsq

theorem rot2_R1_pow_eq {a b : Nat}
    (hc : chebT a CReal.c1 = chebT b CReal.c1)
    (hs : CReal.s1 * chebU a CReal.c1 = CReal.s1 * chebU b CReal.c1) :
    a % 11 = b % 11 := by
  have hmat : mat2Pow R1 (a % 11) = mat2Pow R1 (b % 11) := by
    rw [← R1_pow_mod11 a, ← R1_pow_mod11 b, R1_pow_eq a, R1_pow_eq b, hc, hs]
  let diff := (11 + a % 11 - b % 11) % 11
  have hdiff_id : mat2Pow R1 diff = mat2Id := by
    have ha_eq : (diff + b % 11) % 11 = a % 11 := by
      have h1 : a % 11 < 11 := Nat.mod_lt _ (by decide)
      have h2 : b % 11 < 11 := Nat.mod_lt _ (by decide)
      unfold diff
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : 11 + a % 11 - b % 11 + b % 11 = 11 + a % 11 := by omega
      rw [this]; omega
    have hmul : mat2Mul (mat2Pow R1 diff) (mat2Pow R1 (b % 11)) = mat2Pow R1 (b % 11) := by
      rw [← mat2Pow_add, R1_pow_mod11, ha_eq, hmat]
    have horth := (rot2_orth (cheb_pyth CReal.c1_sq_add_s1_sq (b % 11))).2
    rw [← R1_pow_eq (b % 11)] at horth
    calc mat2Pow R1 diff = mat2Mul (mat2Pow R1 diff) mat2Id := (mat2Mul_id_right _).symm
      _ = mat2Mul (mat2Pow R1 diff) (mat2Mul (mat2Pow R1 (b % 11)) (mat2Trans (mat2Pow R1 (b % 11)))) := by rw [horth]
      _ = mat2Mul (mat2Mul (mat2Pow R1 diff) (mat2Pow R1 (b % 11))) (mat2Trans (mat2Pow R1 (b % 11))) := (mat2Mul_assoc _ _ _).symm
      _ = mat2Mul (mat2Pow R1 (b % 11)) (mat2Trans (mat2Pow R1 (b % 11))) := by rw [hmul]
      _ = mat2Id := horth
  by_cases hd0 : diff = 0
  · have h1 : a % 11 < 11 := Nat.mod_lt _ (by decide)
    have h2 : b % 11 < 11 := Nat.mod_lt _ (by decide)
    unfold diff at hd0; omega
  · exfalso
    exact R1_pow_ne_id diff (Nat.pos_of_ne_zero hd0) (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))) hdiff_id

theorem closed_geodesic_classification (s1 s2 s3 : Nat)
    (hdistinct : ∀ j1 j2 : Fin 3, ∀ sgn1 sgn2 : Bool,
      let v1 := (if sgn1 then tripleAt s1 s2 s3 j1 else 11 - (tripleAt s1 s2 s3 j1) % 11) % 11
      let v2 := (if sgn2 then tripleAt s1 s2 s3 j2 else 11 - (tripleAt s1 s2 s3 j2) % 11) % 11
      v1 ≠ 0 ∧ (v1 = v2 → j1 = j2 ∧ sgn1 = sgn2))
    {cL sL : CReal} (hcirc : IsCirclePoint cL sL)
    {x v : Vec6} (huv : IsUnitTangent6 x v)
    (hclose : ExistsDeckClose s1 s2 s3 cL sL x v) :
    (cL = 1 ∧ sL = 0) ∨
    (∃ m : Fin 11, m.1 ≠ 0 ∧ cL = chebT m.1 CReal.c1 ∧ sL = CReal.s1 * chebU m.1 CReal.c1 ∧
      ∃ j : Fin 3, ∃ orient : Bool,
        (∀ i : Fin 6, i.1 ≠ 2 * j.1 → i.1 ≠ 2 * j.1 + 1 → x i = 0 ∧ v i = 0) ∧
        (let xj : Vec2 := fun k => x ⟨2 * j.1 + k.1, by omega⟩
         let vj : Vec2 := fun k => v ⟨2 * j.1 + k.1, by omega⟩
         vj = (if orient then J2 xj else vec2Smul (-1) (J2 xj)))) := by
  rcases hclose with ⟨h, hmat⟩
  by_cases hh0 : h.1 = 0
  · left
    rw [hh0, matPow] at hmat
    rcases hmat with ⟨hx, hv⟩
    rw [matVec_id] at hx hv
    have hx_dot : dot6 x x = cL * dot6 x x + sL * dot6 x v := by
      have hx' := congrArg (dot6 x) hx
      simp only [dot6, vec6Add, vec6Smul, sumFin6, CReal.left_distrib] at hx' ⊢
      have hcomm : ∀ a b c : CReal, a * (b * c) = b * (a * c) := fun a b c => by ac_rfl
      rw [hcomm (x 0) cL, hcomm (x 1) cL, hcomm (x 2) cL, hcomm (x 3) cL, hcomm (x 4) cL, hcomm (x 5) cL,
          hcomm (x 0) sL, hcomm (x 1) sL, hcomm (x 2) sL, hcomm (x 3) sL, hcomm (x 4) sL, hcomm (x 5) sL] at hx'
      rw [hx']; ac_rfl
    have hx1 : normSq6 x = 1 := huv.1
    have hxv0 : dot6 x v = 0 := huv.2.2
    unfold normSq6 at hx1
    rw [hx1, hxv0, CReal.mul_one, CReal.mul_zero, CReal.add_zero] at hx_dot
    have hc1 : cL = 1 := hx_dot.symm
    have hcs : sL * sL = 0 := by
      have hcirc' : cL * cL + sL * sL = 1 := hcirc
      rw [hc1, CReal.one_mul] at hcirc'
      calc sL * sL = (1 + sL * sL) + -1 := by rw [CReal.add_comm 1 _, CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
        _ = 1 + -1 := by rw [hcirc']
        _ = 0 := CReal.add_neg_cancel 1
    exact ⟨hc1, (creal_mul_eq_zero hcs).elim id id⟩
  · right
    have extract_block : ∀ (j : Fin 3),
        let aj := (h.1 * tripleAt s1 s2 s3 j) % 11
        let xj : Vec2 := fun k => x ⟨2 * j.1 + k.1, by omega⟩
        let vj : Vec2 := fun k => v ⟨2 * j.1 + k.1, by omega⟩
        mat2Vec (rot2 (chebT aj CReal.c1) (CReal.s1 * chebU aj CReal.c1)) xj =
          vec2Add (vec2Smul cL xj) (vec2Smul sL vj) ∧
        mat2Vec (rot2 (chebT aj CReal.c1) (CReal.s1 * chebU aj CReal.c1)) vj =
          vec2Add (vec2Smul (-sL) xj) (vec2Smul cL vj) := by
      intro j
      rcases hmat with ⟨hx, hv⟩
      rw [gammaMat_pow, gammaMat_mod11] at hx hv
      rcases j with ⟨j, hj⟩
      match j with
      | 0 =>
        constructor
        · funext k; rcases k with ⟨k, hk⟩; match k with
          | 0 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hx 0)
          | 1 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hx 1)
          | _ + 2 => omega
        · funext k; rcases k with ⟨k, hk⟩; match k with
          | 0 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hv 0)
          | 1 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hv 1)
          | _ + 2 => omega
      | 1 =>
        constructor
        · funext k; rcases k with ⟨k, hk⟩; match k with
          | 0 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hx 2)
          | 1 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hx 3)
          | _ + 2 => omega
        · funext k; rcases k with ⟨k, hk⟩; match k with
          | 0 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hv 2)
          | 1 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hv 3)
          | _ + 2 => omega
      | 2 =>
        constructor
        · funext k; rcases k with ⟨k, hk⟩; match k with
          | 0 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hx 4)
          | 1 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hx 5)
          | _ + 2 => omega
        · funext k; rcases k with ⟨k, hk⟩; match k with
          | 0 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hv 4)
          | 1 => simpa [tripleAt, matVec, sumFin6, gammaMat, blockDiag3, R1_pow_eq, mat2Vec, vec6Add, vec6Smul, vec2Add, vec2Smul,
                        CReal.zero_mul, CReal.mul_zero, CReal.zero_add, CReal.add_zero] using (congrFun hv 5)
          | _ + 2 => omega
      | _ + 3 => omega
    have ha_nz : ∀ j : Fin 3, (h.1 * tripleAt s1 s2 s3 j) % 11 ≠ 0 := by
      intro j hm
      have hd0 := (hdistinct j j true true).1
      have h_mul : ∀ a h0 : Fin 11, a.1 ≠ 0 → h0.1 ≠ 0 → (h0.1 * a.1) % 11 ≠ 0 := by decide
      have hha : (h.1 * (tripleAt s1 s2 s3 j % 11)) % 11 = 0 := by
        calc (h.1 * (tripleAt s1 s2 s3 j % 11)) % 11
            = ((h.1 % 11) * (tripleAt s1 s2 s3 j % 11)) % 11 := by rw [Nat.mod_eq_of_lt h.2]
          _ = (h.1 * tripleAt s1 s2 s3 j) % 11 := (Nat.mul_mod h.1 (tripleAt s1 s2 s3 j) 11).symm
          _ = 0 := hm
      exact h_mul ⟨tripleAt s1 s2 s3 j % 11, Nat.mod_lt _ (by decide)⟩ h hd0 hh0 hha
    have finish_block : ∀ (j : Fin 3) (orient : Bool),
        let aj := (h.1 * tripleAt s1 s2 s3 j) % 11
        let m_val := if orient then aj else (11 - aj) % 11
        cL = chebT m_val CReal.c1 ∧ sL = CReal.s1 * chebU m_val CReal.c1 ∧ m_val ≠ 0 →
        ∃ m : Fin 11, m.1 ≠ 0 ∧ cL = chebT m.1 CReal.c1 ∧ sL = CReal.s1 * chebU m.1 CReal.c1 ∧
          ∃ j' : Fin 3, ∃ orient' : Bool,
            (∀ i : Fin 6, i.1 ≠ 2 * j'.1 → i.1 ≠ 2 * j'.1 + 1 → x i = 0 ∧ v i = 0) ∧
            (let xj : Vec2 := fun k => x ⟨2 * j'.1 + k.1, by omega⟩
             let vj : Vec2 := fun k => v ⟨2 * j'.1 + k.1, by omega⟩
             vj = (if orient' then J2 xj else vec2Smul (-1) (J2 xj))) := by
      intro j orient aj m_val ⟨hcL, hsL, hm_nz⟩
      have hm_lt : m_val < 11 := by
        unfold m_val; split
        · exact Nat.mod_lt _ (by decide)
        · exact Nat.mod_lt _ (by decide)
      refine ⟨⟨m_val, hm_lt⟩, hm_nz, hcL, hsL, j, orient, ?_, ?_⟩
      · have block_vanish : ∀ j2 : Fin 3, j2 ≠ j →
            (x ⟨2 * j2.1, by omega⟩ = 0 ∧ x ⟨2 * j2.1 + 1, by omega⟩ = 0) ∧
            (v ⟨2 * j2.1, by omega⟩ = 0 ∧ v ⟨2 * j2.1 + 1, by omega⟩ = 0) := by
          intro j2 hj2
          have hb2' := block_geodesic_dichotomy (extract_block j2).1 (extract_block j2).2
          let aj2 := (h.1 * tripleAt s1 s2 s3 j2) % 11
          have no_match : ∀ o2 : Bool,
              ¬ (chebT aj2 CReal.c1 = cL ∧
                 CReal.s1 * chebU aj2 CReal.c1 = (if o2 then sL else -sL)) := by
            intro o2 ⟨hcc, hss⟩
            let m2 := if o2 then aj2 else (11 - aj2) % 11
            have hm2_eq : chebT m2 CReal.c1 = chebT m_val CReal.c1 ∧
                          CReal.s1 * chebU m2 CReal.c1 = CReal.s1 * chebU m_val CReal.c1 := by
              rw [← hcL, ← hsL]
              cases o2
              · have haj2_nz := ha_nz j2
                have hle : aj2 ≤ 11 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
                have hmod : (11 - aj2) % 11 = 11 - aj2 := Nat.mod_eq_of_lt (by omega)
                dsimp [m2]; rw [hmod]
                have hneg := cheb_neg_U aj2 hle
                rw [hneg.1, hneg.2, hcc, hss]; simp [CReal.neg_neg]
              · exact ⟨hcc, hss⟩
            have hmod_eq := rot2_R1_pow_eq hm2_eq.1 hm2_eq.2
            have hm2_lt : m2 < 11 := by unfold m2; split <;> exact Nat.mod_lt _ (by decide)
            rw [Nat.mod_eq_of_lt hm2_lt, Nat.mod_eq_of_lt hm_lt] at hmod_eq
            have h_inj : ∀ h0 a b : Fin 11, h0.1 ≠ 0 →
                (h0.1 * a.1) % 11 = (h0.1 * b.1) % 11 → a = b := by decide
            have h_neg_mod : ∀ h0 a : Fin 11,
                (11 - (h0.1 * a.1) % 11) % 11 = (h0.1 * ((11 - a.1) % 11)) % 11 := by decide
            let sj_fn := fun (idx : Fin 3) (sgn : Bool) =>
              (if sgn then tripleAt s1 s2 s3 idx else 11 - (tripleAt s1 s2 s3 idx) % 11) % 11
            have h_eq_res : ∀ (idx : Fin 3) (sgn : Bool),
                let aidx := (h.1 * tripleAt s1 s2 s3 idx) % 11
                (if sgn then aidx else (11 - aidx) % 11) = (h.1 * sj_fn idx sgn) % 11 := by
              intro idx sgn
              cases sgn
              · simp [sj_fn]
                rw [Nat.mul_mod h.1 (tripleAt s1 s2 s3 idx) 11, Nat.mod_eq_of_lt h.2]
                rw [h_neg_mod h ⟨tripleAt s1 s2 s3 idx % 11, Nat.mod_lt _ (by decide)⟩]
                exact mod11_mul_right h.1 (11 - tripleAt s1 s2 s3 idx % 11)
              · simp [sj_fn]
            have hmul_eq : (h.1 * sj_fn j2 o2) % 11 = (h.1 * sj_fn j orient) % 11 := by
              rw [← h_eq_res j2 o2, ← h_eq_res j orient]; exact hmod_eq
            have hfin_eq := h_inj h ⟨sj_fn j2 o2, Nat.mod_lt _ (by decide)⟩
              ⟨sj_fn j orient, Nat.mod_lt _ (by decide)⟩ hh0 hmul_eq
            exact hj2 ((hdistinct j2 j o2 orient).2 (congrArg Fin.val hfin_eq)).1
          have hpq0 : (vec2Sub (fun k => x ⟨2 * j2.1 + k.1, by omega⟩) (J2 (fun k => v ⟨2 * j2.1 + k.1, by omega⟩)) 0 = 0 ∧
                       vec2Sub (fun k => x ⟨2 * j2.1 + k.1, by omega⟩) (J2 (fun k => v ⟨2 * j2.1 + k.1, by omega⟩)) 1 = 0) ∧
                      (vec2Add (fun k => x ⟨2 * j2.1 + k.1, by omega⟩) (J2 (fun k => v ⟨2 * j2.1 + k.1, by omega⟩)) 0 = 0 ∧
                       vec2Add (fun k => x ⟨2 * j2.1 + k.1, by omega⟩) (J2 (fun k => v ⟨2 * j2.1 + k.1, by omega⟩)) 1 = 0) :=
            ⟨hb2'.1.elim (fun hc => absurd hc (no_match true)) id,
             hb2'.2.elim (fun hc => absurd hc (no_match false)) id⟩
          exact vec2_zero_of_pq_zero hpq0.1 hpq0.2
        intro i hi0 hi1
        let j2 : Fin 3 := ⟨i.1 / 2, by omega⟩
        have hj2 : j2 ≠ j := by
          intro heq
          have hj_eq : i.1 / 2 = j.1 := congrArg Fin.val heq
          omega
        have hbv := block_vanish j2 hj2
        by_cases hmod : i.1 % 2 = 0
        · have hi_eq : i = ⟨2 * j2.1, by omega⟩ := Fin.ext (by dsimp [j2]; omega)
          rw [hi_eq]; exact ⟨hbv.1.1, hbv.2.1⟩
        · have hi_eq : i = ⟨2 * j2.1 + 1, by omega⟩ := Fin.ext (by dsimp [j2]; omega)
          rw [hi_eq]; exact ⟨hbv.1.2, hbv.2.2⟩
      · let xj : Vec2 := fun k => x ⟨2 * j.1 + k.1, by omega⟩
        let vj : Vec2 := fun k => v ⟨2 * j.1 + k.1, by omega⟩
        have hbj := block_geodesic_dichotomy (extract_block j).1 (extract_block j).2
        have hsL_ne : sL ≠ 0 := by
          rw [hsL]
          exact sin_R1_pow_ne_zero m_val (Nat.pos_of_ne_zero hm_nz) (Nat.lt_succ_iff.mp hm_lt)
        have h2sL_ne : sL ≠ -sL := by
          intro heq
          have h2_ne : CReal.ofQ (Q.ofInt 2) ≠ 0 := ofQ_ofInt_ne_zero (by decide)
          have h2 : CReal.ofQ (Q.ofInt 2) * sL = 0 := by
            have h2q : CReal.ofQ (Q.ofInt 2) = 1 + 1 := by
              rw [show Q.ofInt 2 = 1 + 1 by decide, CReal.ofQ_add]; rfl
            calc CReal.ofQ (Q.ofInt 2) * sL = (1 + 1) * sL := by rw [h2q]
              _ = sL + sL := by rw [CReal.right_distrib, CReal.one_mul]
              _ = sL + -sL := congrArg (sL + ·) heq
              _ = 0 := CReal.add_neg_cancel sL
          exact hsL_ne ((creal_mul_eq_zero h2).resolve_left h2_ne)
        cases orient
        · have hp0 : vec2Sub xj (J2 vj) 0 = 0 ∧ vec2Sub xj (J2 vj) 1 = 0 := by
            refine hbj.1.elim (fun ⟨_, hs⟩ => absurd ?_ h2sL_ne) id
            have haj_nz := ha_nz j
            have haj_le : aj ≤ 11 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
            have hmod : (11 - aj) % 11 = 11 - aj := Nat.mod_eq_of_lt (by omega)
            have hneg := cheb_neg_U aj haj_le
            have hsL' : sL = -(CReal.s1 * chebU aj CReal.c1) := by
              rw [hsL]; dsimp [m_val]; rw [hmod, hneg.2]
            rw [hs] at hsL'; exact hsL'
          funext k; rcases k with ⟨k, hk⟩
          match k with
          | 0 =>
            have h1 := hp0.2
            simp [vec2Sub, J2] at h1
            calc vj 0 = xj 1 - (xj 1 - vj 0) := by
                  show vj 0 = xj 1 + -(xj 1 + -vj 0)
                  rw [CReal.neg_add, CReal.neg_neg, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
              _ = xj 1 - 0 := by rw [h1]
              _ = xj 1 := creal_sub_zero _
              _ = vec2Smul (-1) (J2 xj) 0 := by
                  simp [vec2Smul, J2, creal_mul_neg_neg, CReal.one_mul]
          | 1 =>
            have h0 := hp0.1
            simp [vec2Sub, J2] at h0
            change xj 0 + -(-vj 1) = 0 at h0
            rw [CReal.neg_neg] at h0
            show vj 1 = vec2Smul (-1) (J2 xj) 1
            simp [vec2Smul, J2, CReal.neg_mul, CReal.one_mul]
            calc vj 1 = (xj 0 + vj 1) + -xj 0 := by
                  rw [CReal.add_comm (xj 0) (vj 1), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
              _ = 0 + -xj 0 := by rw [h0]
              _ = -xj 0 := CReal.zero_add _
          | _ + 2 => omega
        · have hq0 : vec2Add xj (J2 vj) 0 = 0 ∧ vec2Add xj (J2 vj) 1 = 0 := by
            refine hbj.2.elim (fun ⟨_, hs⟩ => absurd ?_ h2sL_ne) id
            have hsL' : sL = CReal.s1 * chebU aj CReal.c1 := hsL
            rw [hs] at hsL'; exact hsL'
          funext k; rcases k with ⟨k, hk⟩
          match k with
          | 0 =>
            have h1 := hq0.2
            simp [vec2Add, J2] at h1 ⊢
            calc vj 0 = (xj 1 + vj 0) + -xj 1 := by
                  rw [CReal.add_comm (xj 1) (vj 0), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero]
              _ = 0 + -xj 1 := by rw [h1]
              _ = -xj 1 := CReal.zero_add _
          | 1 =>
            have h0 := hq0.1
            simp [vec2Add, J2] at h0 ⊢
            change xj 0 + -vj 1 = 0 at h0
            calc vj 1 = xj 0 - (xj 0 + -vj 1) := by
                  show vj 1 = xj 0 + -(xj 0 + -vj 1)
                  rw [CReal.neg_add, CReal.neg_neg, ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
              _ = xj 0 - 0 := by rw [h0]
              _ = xj 0 := creal_sub_zero _
          | _ + 2 => omega
    have try_block : ∀ (j : Fin 3),
        (let xj : Vec2 := fun k => x ⟨2 * j.1 + k.1, by omega⟩
         let vj : Vec2 := fun k => v ⟨2 * j.1 + k.1, by omega⟩
         ¬ (vec2Sub xj (J2 vj) 0 = 0 ∧ vec2Sub xj (J2 vj) 1 = 0 ∧
            vec2Add xj (J2 vj) 0 = 0 ∧ vec2Add xj (J2 vj) 1 = 0)) →
        ∃ m : Fin 11, m.1 ≠ 0 ∧ cL = chebT m.1 CReal.c1 ∧ sL = CReal.s1 * chebU m.1 CReal.c1 ∧
          ∃ j' : Fin 3, ∃ orient' : Bool,
            (∀ i : Fin 6, i.1 ≠ 2 * j'.1 → i.1 ≠ 2 * j'.1 + 1 → x i = 0 ∧ v i = 0) ∧
            (let xj : Vec2 := fun k => x ⟨2 * j'.1 + k.1, by omega⟩
             let vj : Vec2 := fun k => v ⟨2 * j'.1 + k.1, by omega⟩
             vj = (if orient' then J2 xj else vec2Smul (-1) (J2 xj))) := by
      intro j hne
      have hbj := block_geodesic_dichotomy (extract_block j).1 (extract_block j).2
      let aj := (h.1 * tripleAt s1 s2 s3 j) % 11
      rcases hbj.1 with ⟨hc, hs⟩ | hp0
      · exact finish_block j true ⟨hc.symm, hs.symm, ha_nz j⟩
      · rcases hbj.2 with ⟨hc, hs⟩ | hq0
        · have haj_nz := ha_nz j
          have haj_le : aj ≤ 11 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
          have hmod : (11 - aj) % 11 = 11 - aj := Nat.mod_eq_of_lt (by omega)
          have hneg := cheb_neg_U aj haj_le
          refine finish_block j false ⟨?_, ?_, by simp; omega⟩
          · simp; rw [hmod, hneg.1, hc]
          · simp; rw [hmod, hneg.2, hs, CReal.neg_neg]
        · exact absurd ⟨hp0.1, hp0.2, hq0.1, hq0.2⟩ hne
    by_cases h0 : vec2Sub (fun k => x ⟨k.1, by omega⟩) (J2 (fun k => v ⟨k.1, by omega⟩)) 0 = 0 ∧
                  vec2Sub (fun k => x ⟨k.1, by omega⟩) (J2 (fun k => v ⟨k.1, by omega⟩)) 1 = 0 ∧
                  vec2Add (fun k => x ⟨k.1, by omega⟩) (J2 (fun k => v ⟨k.1, by omega⟩)) 0 = 0 ∧
                  vec2Add (fun k => x ⟨k.1, by omega⟩) (J2 (fun k => v ⟨k.1, by omega⟩)) 1 = 0
    · by_cases h1 : vec2Sub (fun k => x ⟨2 + k.1, by omega⟩) (J2 (fun k => v ⟨2 + k.1, by omega⟩)) 0 = 0 ∧
                    vec2Sub (fun k => x ⟨2 + k.1, by omega⟩) (J2 (fun k => v ⟨2 + k.1, by omega⟩)) 1 = 0 ∧
                    vec2Add (fun k => x ⟨2 + k.1, by omega⟩) (J2 (fun k => v ⟨2 + k.1, by omega⟩)) 0 = 0 ∧
                    vec2Add (fun k => x ⟨2 + k.1, by omega⟩) (J2 (fun k => v ⟨2 + k.1, by omega⟩)) 1 = 0
      · by_cases h2 : vec2Sub (fun k => x ⟨4 + k.1, by omega⟩) (J2 (fun k => v ⟨4 + k.1, by omega⟩)) 0 = 0 ∧
                      vec2Sub (fun k => x ⟨4 + k.1, by omega⟩) (J2 (fun k => v ⟨4 + k.1, by omega⟩)) 1 = 0 ∧
                      vec2Add (fun k => x ⟨4 + k.1, by omega⟩) (J2 (fun k => v ⟨4 + k.1, by omega⟩)) 0 = 0 ∧
                      vec2Add (fun k => x ⟨4 + k.1, by omega⟩) (J2 (fun k => v ⟨4 + k.1, by omega⟩)) 1 = 0
        · exfalso
          have z0 := vec2_zero_of_pq_zero ⟨h0.1, h0.2.1⟩ ⟨h0.2.2.1, h0.2.2.2⟩
          have z1 := vec2_zero_of_pq_zero ⟨h1.1, h1.2.1⟩ ⟨h1.2.2.1, h1.2.2.2⟩
          have z2 := vec2_zero_of_pq_zero ⟨h2.1, h2.2.1⟩ ⟨h2.2.2.1, h2.2.2.2⟩
          have hnorm := huv.1
          unfold normSq6 dot6 sumFin6 at hnorm
          have hx0 : x 0 = 0 := z0.1.1
          have hx1 : x 1 = 0 := z0.1.2
          have hx2 : x 2 = 0 := z1.1.1
          have hx3 : x 3 = 0 := z1.1.2
          have hx4 : x 4 = 0 := z2.1.1
          have hx5 : x 5 = 0 := z2.1.2
          dsimp only at hnorm
          rw [hx0, hx1, hx2, hx3, hx4, hx5] at hnorm
          simp only [CReal.zero_mul, CReal.add_zero] at hnorm
          exact CReal.zero_ne_one hnorm
        · exact try_block 2 h2
      · exact try_block 1 h1
    · exact try_block 0 h0

theorem distinct_123 :
    ∀ j1 j2 : Fin 3, ∀ sgn1 sgn2 : Bool,
      let v1 := (if sgn1 then tripleAt 1 2 3 j1 else 11 - (tripleAt 1 2 3 j1) % 11) % 11
      let v2 := (if sgn2 then tripleAt 1 2 3 j2 else 11 - (tripleAt 1 2 3 j2) % 11) % 11
      v1 ≠ 0 ∧ (v1 = v2 → j1 = j2 ∧ sgn1 = sgn2) := by
  decide

theorem distinct_124 :
    ∀ j1 j2 : Fin 3, ∀ sgn1 sgn2 : Bool,
      let v1 := (if sgn1 then tripleAt 1 2 4 j1 else 11 - (tripleAt 1 2 4 j1) % 11) % 11
      let v2 := (if sgn2 then tripleAt 1 2 4 j2 else 11 - (tripleAt 1 2 4 j2) % 11) % 11
      v1 ≠ 0 ∧ (v1 = v2 → j1 = j2 ∧ sgn1 = sgn2) := by
  decide

theorem same_length_spectrum_set (cL sL : CReal) (hcirc : IsCirclePoint cL sL) :
    (∃ x v : Vec6, IsUnitTangent6 x v ∧ ExistsDeckClose 1 2 3 cL sL x v) ↔
    (∃ x v : Vec6, IsUnitTangent6 x v ∧ ExistsDeckClose 1 2 4 cL sL x v) := by
  constructor
  · rintro ⟨x, v, huv, hcl⟩
    rcases closed_geodesic_classification 1 2 3 distinct_123 hcirc huv hcl with
      ⟨hc1, hs0⟩ | ⟨m, _, hc, hs, _⟩
    · refine ⟨(coordGeodesic 0 true).1, (coordGeodesic 0 true).2, coordGeodesic_unit 0 true, ?_⟩
      rw [hc1, hs0]
      have h0 := coordGeodesic_closes 1 2 4 (by decide) (by decide) (by decide) ⟨0, by decide⟩ 0 true
      simpa [chebT_zero, chebU_zero, CReal.mul_zero] using h0
    · refine ⟨(coordGeodesic 0 true).1, (coordGeodesic 0 true).2, coordGeodesic_unit 0 true, ?_⟩
      rw [hc, hs]
      exact coordGeodesic_closes 1 2 4 (by decide) (by decide) (by decide) m 0 true
  · rintro ⟨x, v, huv, hcl⟩
    rcases closed_geodesic_classification 1 2 4 distinct_124 hcirc huv hcl with
      ⟨hc1, hs0⟩ | ⟨m, _, hc, hs, _⟩
    · refine ⟨(coordGeodesic 0 true).1, (coordGeodesic 0 true).2, coordGeodesic_unit 0 true, ?_⟩
      rw [hc1, hs0]
      have h0 := coordGeodesic_closes 1 2 3 (by decide) (by decide) (by decide) ⟨0, by decide⟩ 0 true
      simpa [chebT_zero, chebU_zero, CReal.mul_zero] using h0
    · refine ⟨(coordGeodesic 0 true).1, (coordGeodesic 0 true).2, coordGeodesic_unit 0 true, ?_⟩
      rw [hc, hs]
      exact coordGeodesic_closes 1 2 3 (by decide) (by decide) (by decide) m 0 true

theorem same_length_spectrum_multiplicity (m : Fin 11) (hm : m.1 ≠ 0) :
    (∀ j : Fin 3, ∀ orient : Bool,
      IsUnitTangent6 (coordGeodesic j orient).1 (coordGeodesic j orient).2 ∧
      ExistsDeckClose 1 2 3 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1)
        (coordGeodesic j orient).1 (coordGeodesic j orient).2 ∧
      ExistsDeckClose 1 2 4 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1)
        (coordGeodesic j orient).1 (coordGeodesic j orient).2) ∧
    (∀ s1 s2 s3 : Nat,
      (s1 = 1 ∧ s2 = 2 ∧ s3 = 3) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 4) →
      ∀ x v : Vec6, IsUnitTangent6 x v →
        ExistsDeckClose s1 s2 s3 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1) x v →
        ∃ j : Fin 3, ∃ orient : Bool,
          (∀ i : Fin 6, i.1 ≠ 2 * j.1 → i.1 ≠ 2 * j.1 + 1 → x i = 0 ∧ v i = 0) ∧
          (let xj : Vec2 := fun k => x ⟨2 * j.1 + k.1, by omega⟩
           let vj : Vec2 := fun k => v ⟨2 * j.1 + k.1, by omega⟩
           vj = (if orient then J2 xj else vec2Smul (-1) (J2 xj)))) := by
  refine ⟨fun j orient => ⟨coordGeodesic_unit j orient,
    coordGeodesic_closes 1 2 3 (by decide) (by decide) (by decide) m j orient,
    coordGeodesic_closes 1 2 4 (by decide) (by decide) (by decide) m j orient⟩, ?_⟩
  intro s1 s2 s3 hs x v huv hcl
  have hdist : ∀ j1 j2 : Fin 3, ∀ sgn1 sgn2 : Bool,
      let v1 := (if sgn1 then tripleAt s1 s2 s3 j1 else 11 - (tripleAt s1 s2 s3 j1) % 11) % 11
      let v2 := (if sgn2 then tripleAt s1 s2 s3 j2 else 11 - (tripleAt s1 s2 s3 j2) % 11) % 11
      v1 ≠ 0 ∧ (v1 = v2 → j1 = j2 ∧ sgn1 = sgn2) := by
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact distinct_123
    · exact distinct_124
  have hcirc : IsCirclePoint (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1) :=
    cheb_pyth CReal.c1_sq_add_s1_sq m.1
  rcases closed_geodesic_classification s1 s2 s3 hdist hcirc huv hcl with
    ⟨hc1, hs0⟩ | ⟨m', _, _, _, j, orient, hzero, hJ⟩
  · exfalso
    exact chebT_c1_ne_one m.1 (Nat.pos_of_ne_zero hm) (Nat.lt_succ_iff.mp m.2) hc1
  · exact ⟨j, orient, hzero, hJ⟩

end SpectralCounterexample


-- ============================================================================
-- PART 5B: Exact Laplace-Isospectrality (Ikeda Generating Function & Harmonic Dimensions)
-- ============================================================================

namespace SpectralCounterexample

-- Cyclic ring Z[zeta]/(zeta^11 - 1) for ring-law proofs
abbrev Z11 := Fin 11 → Int

def sumFin11Z (f : Fin 11 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10

theorem sumFin11Z_add (f g : Fin 11 → Int) :
    sumFin11Z (fun i => f i + g i) = sumFin11Z f + sumFin11Z g := by
  simp only [sumFin11Z]; omega

theorem sumFin11Z_mul_left (c : Int) (f : Fin 11 → Int) :
    c * sumFin11Z f = sumFin11Z (fun i => c * f i) := by
  simp only [sumFin11Z, Int.mul_add]

theorem sumFin11Z_mul_right (f : Fin 11 → Int) (c : Int) :
    sumFin11Z f * c = sumFin11Z (fun i => f i * c) := by
  simp only [sumFin11Z, Int.add_mul]

theorem sumFin11Z_swap (h : Fin 11 → Fin 11 → Int) :
    sumFin11Z (fun i => sumFin11Z (fun j => h i j)) =
    sumFin11Z (fun j => sumFin11Z (fun i => h i j)) := by
  simp only [sumFin11Z]; omega

theorem sumFin11Z_congr {f g : Fin 11 → Int} (h : ∀ i, f i = g i) :
    sumFin11Z f = sumFin11Z g := by
  simp only [sumFin11Z, h]

theorem sumFin11Z_shift1 (f : Fin 11 → Int) :
    sumFin11Z (fun i => f ⟨(1 + i.1) % 11, Nat.mod_lt _ (by decide)⟩) = sumFin11Z f := by
  change f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 0 =
         f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
  omega

theorem sumFin11Z_shift (c : Nat) (f : Fin 11 → Int) :
    sumFin11Z (fun i => f ⟨(c + i.1) % 11, Nat.mod_lt _ (by decide)⟩) = sumFin11Z f := by
  induction c with
  | zero =>
    apply sumFin11Z_congr; intro i
    have hi : (⟨(0 + i.1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = i := by
      apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt i.2]
    rw [hi]
  | succ c ih =>
    have hstep : (fun i : Fin 11 => f ⟨(c + 1 + i.1) % 11, Nat.mod_lt _ (by decide)⟩) =
                 (fun i : Fin 11 => f ⟨(c + (⟨(1 + i.1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11).1) % 11,
                   Nat.mod_lt _ (by decide)⟩) := by
      funext i; apply congrArg f; apply Fin.ext; dsimp only
      rw [Nat.add_mod c ((1 + i.1) % 11) 11, Nat.mod_mod, ← Nat.add_mod,
          show c + (1 + i.1) = c + 1 + i.1 by omega]
    rw [hstep]
    exact (sumFin11Z_shift1 (fun j => f ⟨(c + j.1) % 11, Nat.mod_lt _ (by decide)⟩)).trans ih

theorem sumFin11Z_neg (f : Fin 11 → Int) :
    sumFin11Z (fun i => f ⟨(11 - i.1) % 11, Nat.mod_lt _ (by decide)⟩) = sumFin11Z f := by
  change f 0 + f 10 + f 9 + f 8 + f 7 + f 6 + f 5 + f 4 + f 3 + f 2 + f 1 =
         f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
  omega

def z11Zero : Z11 := fun _ => 0
def z11One : Z11 := fun i => if i.1 = 0 then 1 else 0
def z11Add (a b : Z11) : Z11 := fun i => a i + b i
def z11Neg (a : Z11) : Z11 := fun i => -a i
def z11Mul (a b : Z11) : Z11 :=
  fun k => sumFin11Z (fun i => a i * b ⟨(11 + k.1 - i.1) % 11, Nat.mod_lt _ (by decide)⟩)

theorem z11Mul_comm (a b : Z11) : z11Mul a b = z11Mul b a := by
  funext k; unfold z11Mul
  let phi : Fin 11 → Fin 11 := fun i => ⟨(11 + k.1 - i.1) % 11, Nat.mod_lt _ (by decide)⟩
  have hinv : ∀ i : Fin 11, (11 + k.1 - (phi i).1) % 11 = i.1 := by
    have hk : ∀ k0 i0 : Fin 11, (11 + k0.1 - ((11 + k0.1 - i0.1) % 11)) % 11 = i0.1 := by decide
    intro i; exact hk k i
  have hsym : ∀ f : Fin 11 → Int,
      sumFin11Z (fun j => f j) = sumFin11Z (fun i => f (phi i)) := by
    intro f
    have h1 := (sumFin11Z_shift (11 + k.1) f).symm
    have h2 := (sumFin11Z_neg (fun t => f ⟨(11 + k.1 + t.1) % 11, Nat.mod_lt _ (by decide)⟩)).symm
    have h3 : sumFin11Z f = sumFin11Z (fun i => f ⟨(11 + k.1 + (⟨(11 - i.1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11).1) % 11,
                Nat.mod_lt _ (by decide)⟩) := h1.trans h2
    rw [h3]
    apply sumFin11Z_congr; intro i
    apply congrArg f; apply Fin.ext; dsimp only
    have hchk : ∀ k0 i0 : Fin 11,
        (11 + k0.1 + ((11 - i0.1) % 11)) % 11 = (11 + k0.1 - i0.1) % 11 := by decide
    exact hchk k i
  calc sumFin11Z (fun j => a j * b ⟨(11 + k.1 - j.1) % 11, Nat.mod_lt _ (by decide)⟩)
      = sumFin11Z (fun i => a (phi i) * b ⟨(11 + k.1 - (phi i).1) % 11, Nat.mod_lt _ (by decide)⟩) :=
        hsym (fun j => a j * b ⟨(11 + k.1 - j.1) % 11, Nat.mod_lt _ (by decide)⟩)
    _ = sumFin11Z (fun i => a (phi i) * b i) := by
        apply sumFin11Z_congr; intro i
        have hi : (⟨(11 + k.1 - (phi i).1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11) = i :=
          Fin.ext (hinv i)
        rw [hi]
    _ = sumFin11Z (fun i => b i * a (phi i)) := by
        apply sumFin11Z_congr; intro i; exact Int.mul_comm _ _

theorem z11Mul_assoc (a b c : Z11) : z11Mul (z11Mul a b) c = z11Mul a (z11Mul b c) := by
  funext k; unfold z11Mul
  simp only [sumFin11Z_mul_right, sumFin11Z_mul_left]
  rw [sumFin11Z_swap]
  apply sumFin11Z_congr; intro i
  let f : Fin 11 → Int := fun t =>
    a i * b t * c ⟨(11 + k.1 - ((i.1 + t.1) % 11)) % 11, Nat.mod_lt _ (by decide)⟩
  have hL : sumFin11Z (fun j => a i * b ⟨(11 + j.1 - i.1) % 11, Nat.mod_lt _ (by decide)⟩ *
              c ⟨(11 + k.1 - j.1) % 11, Nat.mod_lt _ (by decide)⟩) = sumFin11Z f := by
    rw [← sumFin11Z_shift (11 - i.1) f]
    apply sumFin11Z_congr; intro j
    dsimp only [f]
    have h1 : ∀ i0 j0 : Fin 11, (11 - i0.1 + j0.1) % 11 = (11 + j0.1 - i0.1) % 11 := by decide
    have h2 : ∀ i0 k0 j0 : Fin 11,
        (11 + k0.1 - ((i0.1 + ((11 - i0.1 + j0.1) % 11)) % 11)) % 11 = (11 + k0.1 - j0.1) % 11 := by decide
    congr 1
    · congr 1; apply congrArg b; exact Fin.ext (h1 i j).symm
    · apply congrArg c; exact Fin.ext (h2 i k j).symm
  have hR : sumFin11Z (fun r => a i * (b r * c ⟨(11 + ((11 + k.1 - i.1) % 11) - r.1) % 11,
              Nat.mod_lt _ (by decide)⟩)) = sumFin11Z f := by
    apply sumFin11Z_congr; intro r
    dsimp only [f]
    have h3 : ∀ i0 k0 r0 : Fin 11,
        (11 + ((11 + k0.1 - i0.1) % 11) - r0.1) % 11 = (11 + k0.1 - ((i0.1 + r0.1) % 11)) % 11 := by decide
    rw [Int.mul_assoc]; congr 1; congr 1; apply congrArg c; exact Fin.ext (h3 i k r)
  rw [hL, hR]

theorem z11_left_distrib (a b c : Z11) :
    z11Mul a (z11Add b c) = z11Add (z11Mul a b) (z11Mul a c) := by
  funext k; unfold z11Mul z11Add
  rw [← sumFin11Z_add]
  apply sumFin11Z_congr; intro i
  exact Int.mul_add _ _ _

theorem z11_one_mul (a : Z11) : z11Mul z11One a = a := by
  funext k; unfold z11Mul z11One
  simp only [sumFin11Z]
  rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => simp
  | _ + 11 => omega

theorem z11_zero_mul (a : Z11) : z11Mul z11Zero a = z11Zero := by
  funext k; unfold z11Mul z11Zero
  simp [sumFin11Z]

-- Flat 10-field representation of Z[zeta]/(Phi_11(zeta))
structure Cyc11 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  deriving DecidableEq

def cycToFn (a : Cyc11) (i : Fin 10) : Int :=
  match i.1 with
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | 5 => a.c5
  | 6 => a.c6
  | 7 => a.c7
  | 8 => a.c8
  | _ => a.c9

def cycOfFn (f : Fin 10 → Int) : Cyc11 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9⟩

theorem cycToFn_cycOfFn (f : Fin 10 → Int) : cycToFn (cycOfFn f) = f := by
  funext ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

theorem cyc11_ext {a b : Cyc11} (h : cycToFn a = cycToFn b) : a = b := by
  have h0 : a.c0 = b.c0 := congrFun h 0
  have h1 : a.c1 = b.c1 := congrFun h 1
  have h2 : a.c2 = b.c2 := congrFun h 2
  have h3 : a.c3 = b.c3 := congrFun h 3
  have h4 : a.c4 = b.c4 := congrFun h 4
  have h5 : a.c5 = b.c5 := congrFun h 5
  have h6 : a.c6 = b.c6 := congrFun h 6
  have h7 : a.c7 = b.c7 := congrFun h 7
  have h8 : a.c8 = b.c8 := congrFun h 8
  have h9 : a.c9 = b.c9 := congrFun h 9
  cases a; cases b
  simp_all

def z11ToCycFn (a : Z11) (i : Fin 10) : Int := a ⟨i.1, by omega⟩ - a 10
def cycFnToZ11 (f : Fin 10 → Int) : Z11 := fun i => if h : i.1 < 10 then f ⟨i.1, h⟩ else 0

theorem z11ToCycFn_cycFnToZ11 (f : Fin 10 → Int) : z11ToCycFn (cycFnToZ11 f) = f := by
  funext i
  have h10 : ¬ ((10 : Fin 11).1 < 10) := by decide
  simp [z11ToCycFn, cycFnToZ11, i.2, h10]

theorem z11ToCycFn_add (a b : Z11) :
    z11ToCycFn (z11Add a b) = fun i => z11ToCycFn a i + z11ToCycFn b i := by
  funext i; simp [z11ToCycFn, z11Add]; omega

theorem z11ToCycFn_neg (a : Z11) :
    z11ToCycFn (z11Neg a) = fun i => -z11ToCycFn a i := by
  funext i; simp [z11ToCycFn, z11Neg]; omega

theorem z11ToCycFn_mul_compat (a a' b : Z11) (h : z11ToCycFn a = z11ToCycFn a') :
    z11ToCycFn (z11Mul a b) = z11ToCycFn (z11Mul a' b) := by
  let d : Int := a 10 - a' 10
  have ha : ∀ k : Fin 11, a k - a' k = d := by
    intro k
    by_cases hk : k.1 < 10
    · have hk' := congrFun h ⟨k.1, hk⟩
      simp only [z11ToCycFn] at hk'
      change a k - a 10 = a' k - a' 10 at hk'
      dsimp only [d]; omega
    · have hk10 : k = 10 := Fin.ext (by omega)
      rw [hk10]
  funext i; simp only [z11ToCycFn, z11Mul]
  have hsub : ∀ k : Fin 11,
      sumFin11Z (fun t => a t * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) -
      sumFin11Z (fun t => a' t * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) =
      d * sumFin11Z b := by
    intro k
    have h1 : sumFin11Z (fun t => (a t - a' t) * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) =
              sumFin11Z (fun t => a t * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) -
              sumFin11Z (fun t => a' t * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) := by
      simp only [sumFin11Z, Int.sub_mul]; omega
    rw [← h1]
    calc sumFin11Z (fun t => (a t - a' t) * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩)
        = sumFin11Z (fun t => d * b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) :=
          sumFin11Z_congr (fun t => by rw [ha t])
      _ = d * sumFin11Z (fun t => b ⟨(11 + k.1 - t.1) % 11, Nat.mod_lt _ (by decide)⟩) :=
          (sumFin11Z_mul_left _ _).symm
      _ = d * sumFin11Z b := by
          congr 1
          have h1s := (sumFin11Z_shift (11 + k.1) b).symm
          have h2s := (sumFin11Z_neg (fun u => b ⟨(11 + k.1 + u.1) % 11, Nat.mod_lt _ (by decide)⟩)).symm
          have h3s : sumFin11Z b = sumFin11Z (fun u => b ⟨(11 + k.1 + (⟨(11 - u.1) % 11, Nat.mod_lt _ (by decide)⟩ : Fin 11).1) % 11,
                      Nat.mod_lt _ (by decide)⟩) := h1s.trans h2s
          rw [h3s]; apply sumFin11Z_congr; intro u
          apply congrArg b; apply Fin.ext; dsimp only
          have hc : ∀ k0 u0 : Fin 11, (11 + k0.1 + ((11 - u0.1) % 11)) % 11 = (11 + k0.1 - u0.1) % 11 := by decide
          exact (hc k u).symm
  have h1 := hsub ⟨i.1, by omega⟩
  have h2 := hsub 10
  dsimp only at h1 h2
  omega

def cycOfInt (n : Int) : Cyc11 := ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def cycZero : Cyc11 := cycOfInt 0
def cycOne : Cyc11 := cycOfInt 1

def cycAdd (a b : Cyc11) : Cyc11 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4,
   a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7, a.c8 + b.c8, a.c9 + b.c9⟩

def cycNeg (a : Cyc11) : Cyc11 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7, -a.c8, -a.c9⟩

def cycSub (a b : Cyc11) : Cyc11 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4,
   a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7, a.c8 - b.c8, a.c9 - b.c9⟩

def cycMul (a b : Cyc11) : Cyc11 :=
  let s0  := a.c0*b.c0 + a.c2*b.c9 + a.c3*b.c8 + a.c4*b.c7 + a.c5*b.c6 + a.c6*b.c5 + a.c7*b.c4 + a.c8*b.c3 + a.c9*b.c2
  let s1  := a.c0*b.c1 + a.c1*b.c0 + a.c3*b.c9 + a.c4*b.c8 + a.c5*b.c7 + a.c6*b.c6 + a.c7*b.c5 + a.c8*b.c4 + a.c9*b.c3
  let s2  := a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0 + a.c4*b.c9 + a.c5*b.c8 + a.c6*b.c7 + a.c7*b.c6 + a.c8*b.c5 + a.c9*b.c4
  let s3  := a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0 + a.c5*b.c9 + a.c6*b.c8 + a.c7*b.c7 + a.c8*b.c6 + a.c9*b.c5
  let s4  := a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0 + a.c6*b.c9 + a.c7*b.c8 + a.c8*b.c7 + a.c9*b.c6
  let s5  := a.c0*b.c5 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1 + a.c5*b.c0 + a.c7*b.c9 + a.c8*b.c8 + a.c9*b.c7
  let s6  := a.c0*b.c6 + a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1 + a.c6*b.c0 + a.c8*b.c9 + a.c9*b.c8
  let s7  := a.c0*b.c7 + a.c1*b.c6 + a.c2*b.c5 + a.c3*b.c4 + a.c4*b.c3 + a.c5*b.c2 + a.c6*b.c1 + a.c7*b.c0 + a.c9*b.c9
  let s8  := a.c0*b.c8 + a.c1*b.c7 + a.c2*b.c6 + a.c3*b.c5 + a.c4*b.c4 + a.c5*b.c3 + a.c6*b.c2 + a.c7*b.c1 + a.c8*b.c0
  let s9  := a.c0*b.c9 + a.c1*b.c8 + a.c2*b.c7 + a.c3*b.c6 + a.c4*b.c5 + a.c5*b.c4 + a.c6*b.c3 + a.c7*b.c2 + a.c8*b.c1 + a.c9*b.c0
  let s10 := a.c1*b.c9 + a.c2*b.c8 + a.c3*b.c7 + a.c4*b.c6 + a.c5*b.c5 + a.c6*b.c4 + a.c7*b.c3 + a.c8*b.c2 + a.c9*b.c1
  ⟨s0 - s10, s1 - s10, s2 - s10, s3 - s10, s4 - s10, s5 - s10, s6 - s10, s7 - s10, s8 - s10, s9 - s10⟩

theorem cycMul_eq_z11 (a b : Cyc11) :
    cycMul a b = cycOfFn (z11ToCycFn (z11Mul (cycFnToZ11 (cycToFn a)) (cycFnToZ11 (cycToFn b)))) := by
  have mul_dite (x : Int) (P : Prop) [Decidable P] (t : P → Int) :
      x * (if h : P then t h else 0) = if h : P then x * t h else 0 := by
    by_cases hp : P <;> simp [hp]
  have z11Mul_unfold (f g : Fin 10 → Int) (k : Nat) (hk : k < 11) :
      z11Mul (cycFnToZ11 f) (cycFnToZ11 g) ⟨k, hk⟩ =
        (if h : (11 + k - 0) % 11 < 10 then f ⟨0, by decide⟩ * g ⟨(11 + k - 0) % 11, h⟩ else 0) +
        (if h : (11 + k - 1) % 11 < 10 then f ⟨1, by decide⟩ * g ⟨(11 + k - 1) % 11, h⟩ else 0) +
        (if h : (11 + k - 2) % 11 < 10 then f ⟨2, by decide⟩ * g ⟨(11 + k - 2) % 11, h⟩ else 0) +
        (if h : (11 + k - 3) % 11 < 10 then f ⟨3, by decide⟩ * g ⟨(11 + k - 3) % 11, h⟩ else 0) +
        (if h : (11 + k - 4) % 11 < 10 then f ⟨4, by decide⟩ * g ⟨(11 + k - 4) % 11, h⟩ else 0) +
        (if h : (11 + k - 5) % 11 < 10 then f ⟨5, by decide⟩ * g ⟨(11 + k - 5) % 11, h⟩ else 0) +
        (if h : (11 + k - 6) % 11 < 10 then f ⟨6, by decide⟩ * g ⟨(11 + k - 6) % 11, h⟩ else 0) +
        (if h : (11 + k - 7) % 11 < 10 then f ⟨7, by decide⟩ * g ⟨(11 + k - 7) % 11, h⟩ else 0) +
        (if h : (11 + k - 8) % 11 < 10 then f ⟨8, by decide⟩ * g ⟨(11 + k - 8) % 11, h⟩ else 0) +
        (if h : (11 + k - 9) % 11 < 10 then f ⟨9, by decide⟩ * g ⟨(11 + k - 9) % 11, h⟩ else 0) := by
    unfold z11Mul sumFin11Z cycFnToZ11
    change (f ⟨0, by decide⟩ * if h : (11 + k - 0) % 11 < 10 then g ⟨(11 + k - 0) % 11, h⟩ else 0) +
           (f ⟨1, by decide⟩ * if h : (11 + k - 1) % 11 < 10 then g ⟨(11 + k - 1) % 11, h⟩ else 0) +
           (f ⟨2, by decide⟩ * if h : (11 + k - 2) % 11 < 10 then g ⟨(11 + k - 2) % 11, h⟩ else 0) +
           (f ⟨3, by decide⟩ * if h : (11 + k - 3) % 11 < 10 then g ⟨(11 + k - 3) % 11, h⟩ else 0) +
           (f ⟨4, by decide⟩ * if h : (11 + k - 4) % 11 < 10 then g ⟨(11 + k - 4) % 11, h⟩ else 0) +
           (f ⟨5, by decide⟩ * if h : (11 + k - 5) % 11 < 10 then g ⟨(11 + k - 5) % 11, h⟩ else 0) +
           (f ⟨6, by decide⟩ * if h : (11 + k - 6) % 11 < 10 then g ⟨(11 + k - 6) % 11, h⟩ else 0) +
           (f ⟨7, by decide⟩ * if h : (11 + k - 7) % 11 < 10 then g ⟨(11 + k - 7) % 11, h⟩ else 0) +
           (f ⟨8, by decide⟩ * if h : (11 + k - 8) % 11 < 10 then g ⟨(11 + k - 8) % 11, h⟩ else 0) +
           (f ⟨9, by decide⟩ * if h : (11 + k - 9) % 11 < 10 then g ⟨(11 + k - 9) % 11, h⟩ else 0) +
           0 * _ = _
    simp [Int.zero_mul, mul_dite]
  apply cyc11_ext; funext ⟨r, hr⟩
  rw [cycToFn_cycOfFn]
  unfold z11ToCycFn
  change cycToFn (cycMul a b) ⟨r, hr⟩ =
         z11Mul (cycFnToZ11 (cycToFn a)) (cycFnToZ11 (cycToFn b)) ⟨r, by omega⟩ -
         z11Mul (cycFnToZ11 (cycToFn a)) (cycFnToZ11 (cycToFn b)) ⟨10, by decide⟩
  rw [z11Mul_unfold _ _ r (by omega), z11Mul_unfold _ _ 10 (by decide)]
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    simp [cycMul, cycToFn]
  | _ + 10 => omega

def cycZeta (e : Nat) : Cyc11 :=
  match e % 11 with
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1, -1, -1, -1, -1, -1, -1⟩

def cycMulZeta (w : Nat) (a : Cyc11) : Cyc11 :=
  match w % 11 with
  | 0 => a
  | 1 => ⟨-a.c9, a.c0 - a.c9, a.c1 - a.c9, a.c2 - a.c9, a.c3 - a.c9, a.c4 - a.c9, a.c5 - a.c9, a.c6 - a.c9, a.c7 - a.c9, a.c8 - a.c9⟩
  | 2 => ⟨a.c9 - a.c8, -a.c8, a.c0 - a.c8, a.c1 - a.c8, a.c2 - a.c8, a.c3 - a.c8, a.c4 - a.c8, a.c5 - a.c8, a.c6 - a.c8, a.c7 - a.c8⟩
  | 3 => ⟨a.c8 - a.c7, a.c9 - a.c7, -a.c7, a.c0 - a.c7, a.c1 - a.c7, a.c2 - a.c7, a.c3 - a.c7, a.c4 - a.c7, a.c5 - a.c7, a.c6 - a.c7⟩
  | 4 => ⟨a.c7 - a.c6, a.c8 - a.c6, a.c9 - a.c6, -a.c6, a.c0 - a.c6, a.c1 - a.c6, a.c2 - a.c6, a.c3 - a.c6, a.c4 - a.c6, a.c5 - a.c6⟩
  | 5 => ⟨a.c6 - a.c5, a.c7 - a.c5, a.c8 - a.c5, a.c9 - a.c5, -a.c5, a.c0 - a.c5, a.c1 - a.c5, a.c2 - a.c5, a.c3 - a.c5, a.c4 - a.c5⟩
  | 6 => ⟨a.c5 - a.c4, a.c6 - a.c4, a.c7 - a.c4, a.c8 - a.c4, a.c9 - a.c4, -a.c4, a.c0 - a.c4, a.c1 - a.c4, a.c2 - a.c4, a.c3 - a.c4⟩
  | 7 => ⟨a.c4 - a.c3, a.c5 - a.c3, a.c6 - a.c3, a.c7 - a.c3, a.c8 - a.c3, a.c9 - a.c3, -a.c3, a.c0 - a.c3, a.c1 - a.c3, a.c2 - a.c3⟩
  | 8 => ⟨a.c3 - a.c2, a.c4 - a.c2, a.c5 - a.c2, a.c6 - a.c2, a.c7 - a.c2, a.c8 - a.c2, a.c9 - a.c2, -a.c2, a.c0 - a.c2, a.c1 - a.c2⟩
  | 9 => ⟨a.c2 - a.c1, a.c3 - a.c1, a.c4 - a.c1, a.c5 - a.c1, a.c6 - a.c1, a.c7 - a.c1, a.c8 - a.c1, a.c9 - a.c1, -a.c1, a.c0 - a.c1⟩
  | _ => ⟨a.c1 - a.c0, a.c2 - a.c0, a.c3 - a.c0, a.c4 - a.c0, a.c5 - a.c0, a.c6 - a.c0, a.c7 - a.c0, a.c8 - a.c0, a.c9 - a.c0, -a.c0⟩

theorem cycMulZeta_eq (w : Nat) (a : Cyc11) : cycMulZeta w a = cycMul (cycZeta w) a := by
  have hlt : w % 11 < 11 := Nat.mod_lt _ (by decide)
  have h1 : cycMulZeta w a = cycMulZeta (w % 11) a := by unfold cycMulZeta; rw [Nat.mod_mod]
  have h2 : cycZeta w = cycZeta (w % 11) := by unfold cycZeta; rw [Nat.mod_mod]
  rw [h1, h2]
  generalize w % 11 = r at hlt
  cases a
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
    simp [cycMulZeta, cycMul, cycZeta]
    try omega
  | _ + 11 => omega

theorem cycAdd_comm (a b : Cyc11) : cycAdd a b = cycAdd b a := by
  cases a; cases b; simp only [cycAdd]
  congr 1 <;> exact Int.add_comm _ _

theorem cycAdd_assoc (a b c : Cyc11) : cycAdd (cycAdd a b) c = cycAdd a (cycAdd b c) := by
  cases a; cases b; cases c; simp only [cycAdd]
  congr 1 <;> exact Int.add_assoc _ _ _

theorem cycZero_add (a : Cyc11) : cycAdd cycZero a = a := by
  cases a; simp [cycAdd, cycZero, cycOfInt]

theorem cycAdd_zero (a : Cyc11) : cycAdd a cycZero = a := by
  rw [cycAdd_comm, cycZero_add]

theorem cycAdd_neg_cancel (a : Cyc11) : cycAdd a (cycNeg a) = cycZero := by
  cases a; simp [cycAdd, cycNeg, cycZero, cycOfInt]; omega

theorem cycNeg_add_cancel (a : Cyc11) : cycAdd (cycNeg a) a = cycZero := by
  rw [cycAdd_comm, cycAdd_neg_cancel]

theorem cycToFn_cycAdd (a b : Cyc11) (i : Fin 10) :
    cycToFn (cycAdd a b) i = cycToFn a i + cycToFn b i := by
  rcases i with ⟨i, hi⟩
  match i with | 0|1|2|3|4|5|6|7|8|9 => rfl | _+10 => omega

theorem cycMul_comm (a b : Cyc11) : cycMul a b = cycMul b a := by
  rw [cycMul_eq_z11, cycMul_eq_z11, z11Mul_comm]

theorem cycMul_assoc (a b c : Cyc11) : cycMul (cycMul a b) c = cycMul a (cycMul b c) := by
  rw [cycMul_eq_z11, cycMul_eq_z11 a b, cycToFn_cycOfFn]
  have hL : z11ToCycFn (z11Mul (cycFnToZ11 (z11ToCycFn (z11Mul (cycFnToZ11 (cycToFn a)) (cycFnToZ11 (cycToFn b)))))
              (cycFnToZ11 (cycToFn c))) =
            z11ToCycFn (z11Mul (z11Mul (cycFnToZ11 (cycToFn a)) (cycFnToZ11 (cycToFn b))) (cycFnToZ11 (cycToFn c))) :=
    z11ToCycFn_mul_compat _ _ _ (z11ToCycFn_cycFnToZ11 _)
  rw [hL, z11Mul_assoc]
  rw [cycMul_eq_z11, cycMul_eq_z11 b c, cycToFn_cycOfFn]
  have hR : z11ToCycFn (z11Mul (cycFnToZ11 (cycToFn a))
              (cycFnToZ11 (z11ToCycFn (z11Mul (cycFnToZ11 (cycToFn b)) (cycFnToZ11 (cycToFn c)))))) =
            z11ToCycFn (z11Mul (cycFnToZ11 (cycToFn a)) (z11Mul (cycFnToZ11 (cycToFn b)) (cycFnToZ11 (cycToFn c)))) := by
    rw [z11Mul_comm (cycFnToZ11 (cycToFn a)), z11Mul_comm (cycFnToZ11 (cycToFn a))]
    exact z11ToCycFn_mul_compat _ _ _ (z11ToCycFn_cycFnToZ11 _)
  rw [hR]

theorem cyc_left_distrib (a b c : Cyc11) :
    cycMul a (cycAdd b c) = cycAdd (cycMul a b) (cycMul a c) := by
  rw [cycMul_eq_z11, cycMul_eq_z11 a b, cycMul_eq_z11 a c]
  apply cyc11_ext; funext i
  rw [cycToFn_cycAdd, cycToFn_cycOfFn, cycToFn_cycOfFn, cycToFn_cycOfFn]
  have hadd : cycFnToZ11 (cycToFn (cycAdd b c)) =
              z11Add (cycFnToZ11 (cycToFn b)) (cycFnToZ11 (cycToFn c)) := by
    funext j; by_cases hj : j.1 < 10
    · simp [cycFnToZ11, z11Add, hj, cycToFn_cycAdd]
    · simp [cycFnToZ11, z11Add, hj]
  rw [hadd, z11_left_distrib, z11ToCycFn_add]

theorem cyc_right_distrib (a b c : Cyc11) :
    cycMul (cycAdd a b) c = cycAdd (cycMul a c) (cycMul b c) := by
  rw [cycMul_comm, cyc_left_distrib, cycMul_comm c a, cycMul_comm c b]

theorem cyc_one_mul (a : Cyc11) : cycMul cycOne a = a := by
  cases a; simp [cycMul, cycOne, cycOfInt]

theorem cyc_mul_one (a : Cyc11) : cycMul a cycOne = a := by
  rw [cycMul_comm, cyc_one_mul]

theorem cyc_zero_mul (a : Cyc11) : cycMul cycZero a = cycZero := by
  cases a; simp [cycMul, cycZero, cycOfInt]

theorem cyc_mul_zero (a : Cyc11) : cycMul a cycZero = cycZero := by
  rw [cycMul_comm, cyc_zero_mul]

theorem cyc_mul_neg (a b : Cyc11) : cycMul a (cycNeg b) = cycNeg (cycMul a b) := by
  have hsum : cycAdd (cycMul a (cycNeg b)) (cycMul a b) = cycZero := by
    rw [← cyc_left_distrib, cycNeg_add_cancel, cyc_mul_zero]
  calc cycMul a (cycNeg b)
      = cycAdd (cycMul a (cycNeg b)) (cycAdd (cycMul a b) (cycNeg (cycMul a b))) := by
        rw [cycAdd_neg_cancel, cycAdd_zero]
    _ = cycAdd (cycAdd (cycMul a (cycNeg b)) (cycMul a b)) (cycNeg (cycMul a b)) :=
        (cycAdd_assoc _ _ _).symm
    _ = cycNeg (cycMul a b) := by rw [hsum, cycZero_add]

theorem cyc_neg_mul (a b : Cyc11) : cycMul (cycNeg a) b = cycNeg (cycMul a b) := by
  rw [cycMul_comm, cyc_mul_neg, cycMul_comm]

theorem cycOfInt_inj {m n : Int} (h : cycOfInt m = cycOfInt n) : m = n := by
  injection h

theorem cycOfInt_add (m n : Int) : cycOfInt (m + n) = cycAdd (cycOfInt m) (cycOfInt n) := by
  simp [cycOfInt, cycAdd]

theorem cycOfInt_mul (m n : Int) : cycMul (cycOfInt m) (cycOfInt n) = cycOfInt (m * n) := by
  simp [cycMul, cycOfInt]

theorem cycZeta_mod11 (e : Nat) : cycZeta e = cycZeta (e % 11) := by
  unfold cycZeta; rw [Nat.mod_mod]

theorem cycZeta_zero : cycZeta 0 = cycOne := rfl

theorem cycZeta_mul (a b : Nat) : cycMul (cycZeta a) (cycZeta b) = cycZeta (a + b) := by
  have hfin : ∀ x y : Fin 11, cycMul (cycZeta x.1) (cycZeta y.1) = cycZeta (x.1 + y.1) := by decide
  rw [cycZeta_mod11 a, cycZeta_mod11 b, cycZeta_mod11 (a + b), Nat.add_mod a b 11]
  have hh := hfin ⟨a % 11, Nat.mod_lt _ (by decide)⟩ ⟨b % 11, Nat.mod_lt _ (by decide)⟩
  rw [hh, cycZeta_mod11]

def sumFin11Cyc (f : Fin 11 → Cyc11) : Cyc11 :=
  cycAdd (cycAdd (cycAdd (cycAdd (cycAdd (f 0) (f 1)) (cycAdd (f 2) (f 3)))
                  (cycAdd (cycAdd (f 4) (f 5)) (cycAdd (f 6) (f 7))))
          (cycAdd (f 8) (f 9))) (f 10)

theorem cycToFn_sumFin11Cyc (f : Fin 11 → Cyc11) (k : Fin 10) :
    cycToFn (sumFin11Cyc f) k = sumFin11Z (fun i => cycToFn (f i) k) := by
  simp only [sumFin11Cyc, sumFin11Z, cycToFn_cycAdd]; omega

theorem sumFin11Cyc_add (f g : Fin 11 → Cyc11) :
    sumFin11Cyc (fun i => cycAdd (f i) (g i)) = cycAdd (sumFin11Cyc f) (sumFin11Cyc g) := by
  apply cyc11_ext; funext k
  simp only [cycToFn_cycAdd, cycToFn_sumFin11Cyc, ← sumFin11Z_add]

theorem sumFin11Cyc_mul_left (c : Cyc11) (f : Fin 11 → Cyc11) :
    cycMul c (sumFin11Cyc f) = sumFin11Cyc (fun i => cycMul c (f i)) := by
  simp only [sumFin11Cyc, cyc_left_distrib]

theorem sumFin11Cyc_mul_right (f : Fin 11 → Cyc11) (c : Cyc11) :
    cycMul (sumFin11Cyc f) c = sumFin11Cyc (fun i => cycMul (f i) c) := by
  simp only [sumFin11Cyc, cyc_right_distrib]

theorem sumFin11Cyc_swap (h : Fin 11 → Fin 11 → Cyc11) :
    sumFin11Cyc (fun i => sumFin11Cyc (fun j => h i j)) =
    sumFin11Cyc (fun j => sumFin11Cyc (fun i => h i j)) := by
  apply cyc11_ext; funext k
  simp only [cycToFn_sumFin11Cyc]
  exact sumFin11Z_swap _

theorem sumFin11Cyc_congr {f g : Fin 11 → Cyc11} (h : ∀ i, f i = g i) :
    sumFin11Cyc f = sumFin11Cyc g := by
  simp only [sumFin11Cyc, h]

theorem sumFin11Cyc_shift (c : Nat) (f : Fin 11 → Cyc11) :
    sumFin11Cyc (fun i => f ⟨(c + i.1) % 11, Nat.mod_lt _ (by decide)⟩) = sumFin11Cyc f := by
  apply cyc11_ext; funext k
  simp only [cycToFn_sumFin11Cyc]
  exact sumFin11Z_shift c (fun i => cycToFn (f i) k)

theorem sumFin11Cyc_shift_sub (c : Nat) (f : Fin 11 → Cyc11) :
    sumFin11Cyc (fun r => f ⟨(11 + r.1 - c % 11) % 11, Nat.mod_lt _ (by decide)⟩) = sumFin11Cyc f := by
  have h1 := sumFin11Cyc_shift (11 - c % 11) f
  have heq : (fun i : Fin 11 => f ⟨(11 - c % 11 + i.1) % 11, Nat.mod_lt _ (by decide)⟩) =
             (fun r : Fin 11 => f ⟨(11 + r.1 - c % 11) % 11, Nat.mod_lt _ (by decide)⟩) := by
    funext r; congr 1; apply Fin.ext
    have hchk : ∀ c0 r0 : Fin 11, (11 - c0.1 + r0.1) % 11 = (11 + r0.1 - c0.1) % 11 := by decide
    exact hchk ⟨c % 11, Nat.mod_lt _ (by decide)⟩ r
  rw [← heq]; exact h1

theorem sum_cycZeta_all (m : Nat) :
    sumFin11Cyc (fun h => cycZeta (h.1 * m)) =
    if m % 11 = 0 then cycOfInt 11 else cycZero := by
  have hfin : ∀ r : Fin 11,
      sumFin11Cyc (fun h => cycZeta (h.1 * r.1)) =
      if r.1 = 0 then cycOfInt 11 else cycZero := by
    decide
  have hmod : (fun h : Fin 11 => cycZeta (h.1 * m)) =
              (fun h : Fin 11 => cycZeta (h.1 * (m % 11))) := by
    funext h
    rw [cycZeta_mod11, cycZeta_mod11 (h.1 * (m % 11)), Nat.mul_mod h.1 m 11, Nat.mod_eq_of_lt h.2]
  rw [hmod]
  exact hfin ⟨m % 11, Nat.mod_lt _ (by decide)⟩

-- Formal power series over Cyc11
abbrev FPS := Nat → Cyc11

def fpsZero : FPS := fun _ => cycZero
def fpsOne : FPS := fun k => if k = 0 then cycOne else cycZero

def sumNatCyc : Nat → (Nat → Cyc11) → Cyc11
  | 0, _ => cycZero
  | n + 1, f => cycAdd (sumNatCyc n f) (f n)

theorem sumNatCyc_zero (n : Nat) : sumNatCyc n (fun _ => cycZero) = cycZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNatCyc, ih, cycZero_add]

theorem sumNatCyc_congr {n : Nat} {f g : Nat → Cyc11} (h : ∀ i, i < n → f i = g i) :
    sumNatCyc n f = sumNatCyc n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatCyc]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumNatCyc_add (n : Nat) (f g : Nat → Cyc11) :
    sumNatCyc n (fun i => cycAdd (f i) (g i)) = cycAdd (sumNatCyc n f) (sumNatCyc n g) := by
  induction n with
  | zero => simp [sumNatCyc, cycZero_add]
  | succ n ih =>
    simp only [sumNatCyc, ih]
    rw [cycAdd_assoc, cycAdd_assoc]
    congr 1
    rw [← cycAdd_assoc, cycAdd_comm (sumNatCyc n g), cycAdd_assoc]

theorem sumNatCyc_mul_left (c : Cyc11) (n : Nat) (f : Nat → Cyc11) :
    cycMul c (sumNatCyc n f) = sumNatCyc n (fun i => cycMul c (f i)) := by
  induction n with
  | zero => simp [sumNatCyc, cyc_mul_zero]
  | succ n ih => simp only [sumNatCyc, cyc_left_distrib, ih]

theorem sumNatCyc_mul_right (n : Nat) (f : Nat → Cyc11) (c : Cyc11) :
    cycMul (sumNatCyc n f) c = sumNatCyc n (fun i => cycMul (f i) c) := by
  induction n with
  | zero => simp [sumNatCyc, cyc_zero_mul]
  | succ n ih => simp only [sumNatCyc, cyc_right_distrib, ih]

theorem sumNatCyc_sumFin11_swap (n : Nat) (h : Nat → Fin 11 → Cyc11) :
    sumNatCyc n (fun i => sumFin11Cyc (fun r => h i r)) =
    sumFin11Cyc (fun r => sumNatCyc n (fun i => h i r)) := by
  induction n with
  | zero =>
    have hz : sumFin11Cyc (fun _ => cycZero) = cycZero := by decide
    exact hz.symm
  | succ n ih =>
    simp only [sumNatCyc, ih, ← sumFin11Cyc_add]

theorem sumNatCyc_tri_swap (k : Nat) (h : Nat → Nat → Cyc11) :
    sumNatCyc (k + 1) (fun s => sumNatCyc (s + 1) (fun i => h i (s - i))) =
    sumNatCyc (k + 1) (fun i => sumNatCyc (k - i + 1) (fun j => h i j)) := by
  induction k generalizing h with
  | zero => simp [sumNatCyc, cycZero_add]
  | succ k ih =>
    have hL : sumNatCyc (k + 2) (fun s => sumNatCyc (s + 1) (fun i => h i (s - i))) =
              cycAdd (sumNatCyc (k + 1) (fun s => sumNatCyc (s + 1) (fun i => h i (s - i))))
                     (sumNatCyc (k + 2) (fun i => h i (k + 1 - i))) := rfl
    rw [hL, ih h]
    have hsplit : sumNatCyc (k + 2) (fun i => h i (k + 1 - i)) =
                  cycAdd (sumNatCyc (k + 1) (fun i => h i (k + 1 - i))) (h (k + 1) 0) := by
      change cycAdd (sumNatCyc (k + 1) (fun i => h i (k + 1 - i))) (h (k + 1) (k + 1 - (k + 1))) = _
      rw [Nat.sub_self]
    rw [hsplit, ← cycAdd_assoc, ← sumNatCyc_add]
    have hcomb : sumNatCyc (k + 1) (fun i => cycAdd (sumNatCyc (k - i + 1) (fun j => h i j)) (h i (k + 1 - i))) =
                 sumNatCyc (k + 1) (fun i => sumNatCyc (k + 1 - i + 1) (fun j => h i j)) := by
      apply sumNatCyc_congr; intro i hi
      have heq : k + 1 - i = k - i + 1 := by omega
      rw [heq]; rfl
    rw [hcomb]
    have hR : sumNatCyc (k + 2) (fun i => sumNatCyc (k + 1 - i + 1) (fun j => h i j)) =
              cycAdd (sumNatCyc (k + 1) (fun i => sumNatCyc (k + 1 - i + 1) (fun j => h i j)))
                     (sumNatCyc (k + 1 - (k + 1) + 1) (fun j => h (k + 1) j)) := rfl
    rw [hR]
    congr 1
    simp [sumNatCyc, cycZero_add]

def fpsAdd (f g : FPS) : FPS := fun k => cycAdd (f k) (g k)
def fpsMul (f g : FPS) : FPS := fun k => sumNatCyc (k + 1) (fun i => cycMul (f i) (g (k - i)))

theorem fps_zero_mul (f : FPS) : fpsMul fpsZero f = fpsZero := by
  funext k; unfold fpsMul fpsZero
  calc sumNatCyc (k + 1) (fun i => cycMul cycZero (f (k - i)))
      = sumNatCyc (k + 1) (fun _ => cycZero) := sumNatCyc_congr (fun _ _ => cyc_zero_mul _)
    _ = cycZero := sumNatCyc_zero (k + 1)

theorem fps_right_distrib (f g h : FPS) :
    fpsMul (fpsAdd f g) h = fpsAdd (fpsMul f h) (fpsMul g h) := by
  funext k; unfold fpsMul fpsAdd
  rw [← sumNatCyc_add]
  apply sumNatCyc_congr; intro i _
  exact cyc_right_distrib _ _ _

theorem fps_one_mul (f : FPS) : fpsMul fpsOne f = f := by
  funext k; unfold fpsMul
  have hs : sumNatCyc (k + 1) (fun i => cycMul (fpsOne i) (f (k - i))) =
            sumNatCyc (k + 1) (fun i => if i = 0 then f k else cycZero) := by
    apply sumNatCyc_congr; intro i _
    cases i with
    | zero => simp [fpsOne, cyc_one_mul]
    | succ i => simp [fpsOne, cyc_zero_mul]
  rw [hs]
  have hsum : ∀ n : Nat, n ≥ 1 →
      sumNatCyc n (fun i => if i = 0 then f k else cycZero) = f k := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp [sumNatCyc, cycZero_add]
      | succ m =>
        have ih' := ih (by omega)
        change cycAdd (sumNatCyc (m + 1) (fun i => if i = 0 then f k else cycZero)) cycZero = f k
        rw [ih', cycAdd_zero]
  exact hsum (k + 1) (Nat.succ_pos k)

theorem sumNatCyc_front_split (n : Nat) (f : Nat → Cyc11) :
    sumNatCyc (n + 1) f = cycAdd (f 0) (sumNatCyc n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [sumNatCyc, cycZero_add, cycAdd_zero]
  | succ n ih =>
    change cycAdd (sumNatCyc (n + 1) f) (f (n + 1)) =
           cycAdd (f 0) (cycAdd (sumNatCyc n (fun i => f (i + 1))) (f (n + 1)))
    rw [ih, cycAdd_assoc]

theorem sumNatCyc_rev (n : Nat) (f : Nat → Cyc11) :
    sumNatCyc n (fun i => f (n - 1 - i)) = sumNatCyc n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNatCyc_front_split n (fun i => f (n + 1 - 1 - i))]
    have h0 : n + 1 - 1 - 0 = n := by omega
    have hrest : (fun i => f (n + 1 - 1 - (i + 1))) = (fun i => f (n - 1 - i)) := by
      funext i; congr 1; omega
    rw [h0, hrest, ih, cycAdd_comm]; rfl

theorem fpsMul_comm (f g : FPS) : fpsMul f g = fpsMul g f := by
  funext k; unfold fpsMul
  rw [← sumNatCyc_rev (k + 1) (fun i => cycMul (g i) (f (k - i)))]
  apply sumNatCyc_congr; intro i hi
  have h1 : k - (k + 1 - 1 - i) = i := by omega
  have h2 : k + 1 - 1 - i = k - i := by omega
  rw [h1, h2, cycMul_comm]

theorem fps_mul_one (f : FPS) : fpsMul f fpsOne = f := by
  rw [fpsMul_comm, fps_one_mul]

theorem fpsMul_assoc (f g h : FPS) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext k; unfold fpsMul
  simp only [sumNatCyc_mul_right, sumNatCyc_mul_left]
  let H : Nat → Nat → Cyc11 := fun a b => cycMul (cycMul (f a) (g b)) (h (k - (a + b)))
  have hL : sumNatCyc (k + 1) (fun i => sumNatCyc (i + 1) (fun j => cycMul (cycMul (f j) (g (i - j))) (h (k - i)))) =
            sumNatCyc (k + 1) (fun s => sumNatCyc (s + 1) (fun i => H i (s - i))) := by
    apply sumNatCyc_congr; intro s hs
    apply sumNatCyc_congr; intro i hi
    dsimp only [H]
    rw [show i + (s - i) = s by omega]
  rw [hL, sumNatCyc_tri_swap]
  apply sumNatCyc_congr; intro i _
  apply sumNatCyc_congr; intro j _
  dsimp only [H]
  rw [show k - i - j = k - (i + j) by omega, cycMul_assoc]

-- Formal power series inverse when P 0 = cycOne
def sumNatCycDep : (n : Nat) → (∀ i, i < n → Cyc11) → Cyc11
  | 0, _ => cycZero
  | n + 1, f => cycAdd (sumNatCycDep n (fun i hi => f i (Nat.lt_succ_of_lt hi))) (f n (Nat.lt_succ_self n))

theorem sumNatCycDep_eq (n : Nat) (f : Nat → Cyc11) :
    sumNatCycDep n (fun i _ => f i) = sumNatCyc n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNatCycDep, sumNatCyc, ih]

def fpsInv (P : FPS) : Nat → Cyc11
  | 0 => cycOne
  | k + 1 => cycNeg (sumNatCycDep (k + 1) (fun j _ => cycMul (P (k + 1 - j)) (fpsInv P j)))

theorem fpsMul_fpsInv (P : FPS) (hP0 : P 0 = cycOne) : fpsMul P (fpsInv P) = fpsOne := by
  funext k
  cases k with
  | zero =>
    simp [fpsMul, sumNatCyc, fpsInv, fpsOne, hP0, cyc_one_mul, cycZero_add]
  | succ k =>
    unfold fpsMul
    have hsplit : sumNatCyc (k + 2) (fun i => cycMul (P i) (fpsInv P (k + 1 - i))) =
                  cycAdd (cycMul (P 0) (fpsInv P (k + 1)))
                         (sumNatCyc (k + 1) (fun i => cycMul (P (i + 1)) (fpsInv P (k - i)))) := by
      rw [sumNatCyc_front_split (k + 1) (fun i => cycMul (P i) (fpsInv P (k + 1 - i)))]
      congr 1
      apply sumNatCyc_congr; intro i _
      have heq : k + 1 - (i + 1) = k - i := by omega
      rw [heq]
    rw [hsplit, hP0, cyc_one_mul]
    have hrev : sumNatCyc (k + 1) (fun i => cycMul (P (i + 1)) (fpsInv P (k - i))) =
                sumNatCyc (k + 1) (fun j => cycMul (P (k + 1 - j)) (fpsInv P j)) := by
      rw [← sumNatCyc_rev (k + 1) (fun j => cycMul (P (k + 1 - j)) (fpsInv P j))]
      apply sumNatCyc_congr; intro i hi
      have h1 : k + 1 - (k + 1 - 1 - i) = i + 1 := by omega
      have h2 : k + 1 - 1 - i = k - i := by omega
      rw [h1, h2]
    rw [hrev]
    have hinv_eq : fpsInv P (k + 1) =
        cycNeg (sumNatCyc (k + 1) (fun j => cycMul (P (k + 1 - j)) (fpsInv P j))) := by
      simp only [fpsInv, sumNatCycDep_eq]
    rw [hinv_eq, cycNeg_add_cancel]
    simp [fpsOne]

theorem fps_inv_unique {P Q Q' : FPS} (hQ : fpsMul P Q = fpsOne) (hQ' : fpsMul P Q' = fpsOne) :
    Q = Q' := by
  have hQ'c : fpsMul Q' P = fpsOne := by rw [fpsMul_comm]; exact hQ'
  calc Q = fpsMul fpsOne Q := (fps_one_mul Q).symm
    _ = fpsMul (fpsMul Q' P) Q := by rw [hQ'c]
    _ = fpsMul Q' (fpsMul P Q) := fpsMul_assoc Q' P Q
    _ = fpsMul Q' fpsOne := by rw [hQ]
    _ = Q' := fps_mul_one Q'

-- Polynomials over Cyc11 embedded into FPS
def polyToFPS : List Cyc11 → FPS
  | [], _ => cycZero
  | a :: _, 0 => a
  | _ :: p, k + 1 => polyToFPS p k

def polyCycAdd : List Cyc11 → List Cyc11 → List Cyc11
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => cycAdd a b :: polyCycAdd p q

def polyMulLinearZeta (w : Nat) (p : List Cyc11) : List Cyc11 :=
  polyCycAdd p (cycZero :: p.map (fun a => cycNeg (cycMulZeta w a)))

def polyOfProdFast : List Nat → List Cyc11
  | [] => [cycOne]
  | w :: ws => polyMulLinearZeta w (polyOfProdFast ws)

theorem polyToFPS_cons (a : Cyc11) (p : List Cyc11) (k : Nat) :
    polyToFPS (a :: p) k = match k with | 0 => a | k + 1 => polyToFPS p k := by
  cases k <;> rfl

theorem polyToFPS_add (p q : List Cyc11) :
    polyToFPS (polyCycAdd p q) = fpsAdd (polyToFPS p) (polyToFPS q) := by
  funext k
  induction p generalizing q k with
  | nil => simp [polyCycAdd, fpsAdd, polyToFPS, cycZero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [polyCycAdd, fpsAdd, polyToFPS, cycAdd_zero]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k => exact ih q k

theorem polyToFPS_map (f : Cyc11 → Cyc11) (hf : f cycZero = cycZero) (p : List Cyc11) (k : Nat) :
    polyToFPS (p.map f) k = f (polyToFPS p k) := by
  induction p generalizing k with
  | nil => simp [polyToFPS, hf]
  | cons a p ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem polyToFPS_linearZeta (w : Nat) (p : List Cyc11) :
    polyToFPS (polyMulLinearZeta w p) =
    fpsMul (polyToFPS [cycOne, cycNeg (cycZeta w)]) (polyToFPS p) := by
  funext k
  unfold polyMulLinearZeta
  rw [polyToFPS_add, fpsAdd]
  have hfz : cycNeg (cycMulZeta w cycZero) = cycZero := by
    rw [cycMulZeta_eq, cyc_mul_zero]
    decide
  cases k with
  | zero =>
    simp [polyToFPS, fpsMul, sumNatCyc, cycZero_add, cycAdd_zero, cyc_one_mul]
  | succ k =>
    rw [polyToFPS_cons]; dsimp only
    rw [polyToFPS_map _ hfz, cycMulZeta_eq, ← cyc_neg_mul]
    unfold fpsMul
    rw [sumNatCyc_front_split (k + 1)]
    have hfront : sumNatCyc (k + 1) (fun i =>
        cycMul (polyToFPS [cycOne, cycNeg (cycZeta w)] (i + 1)) (polyToFPS p (k + 1 - (i + 1)))) =
        cycMul (cycNeg (cycZeta w)) (polyToFPS p k) := by
      rw [sumNatCyc_front_split k]
      have htail : sumNatCyc k (fun i =>
          cycMul (polyToFPS [cycOne, cycNeg (cycZeta w)] (i + 2)) (polyToFPS p (k + 1 - (i + 2)))) =
          cycZero := by
        calc sumNatCyc k (fun i =>
                cycMul (polyToFPS [cycOne, cycNeg (cycZeta w)] (i + 2)) (polyToFPS p (k + 1 - (i + 2))))
            = sumNatCyc k (fun i => cycMul cycZero (polyToFPS p (k + 1 - (i + 2)))) := by
              apply sumNatCyc_congr; intro i _; rfl
          _ = sumNatCyc k (fun _ => cycZero) := sumNatCyc_congr (fun _ _ => cyc_zero_mul _)
          _ = cycZero := sumNatCyc_zero k
      rw [htail, cycAdd_zero]
      rfl
    rw [hfront]
    simp [polyToFPS, cyc_one_mul]

theorem polyOfProdFast_append (xs ys : List Nat) :
    polyToFPS (polyOfProdFast (xs ++ ys)) =
    fpsMul (polyToFPS (polyOfProdFast xs)) (polyToFPS (polyOfProdFast ys)) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, polyOfProdFast]
    have h1 : polyToFPS [cycOne] = fpsOne := by funext k; cases k <;> rfl
    rw [h1, fps_one_mul]
  | cons w xs ih =>
    simp only [List.cons_append, polyOfProdFast, polyToFPS_linearZeta, ih, fpsMul_assoc]

-- Geometric series 1/(1 - zeta^w z) and products
def geomFPS (w : Nat) : FPS := fun n => cycZeta (w * n)

theorem oneMinusZeta_mul_geom (w : Nat) :
    fpsMul (polyToFPS [cycOne, cycNeg (cycZeta w)]) (geomFPS w) = fpsOne := by
  funext k
  cases k with
  | zero =>
    simp [fpsMul, sumNatCyc, polyToFPS, geomFPS, cycZeta_zero, cyc_one_mul, cycZero_add, fpsOne]
  | succ k =>
    unfold fpsMul
    rw [sumNatCyc_front_split (k + 1)]
    have hfront : sumNatCyc (k + 1) (fun i =>
        cycMul (polyToFPS [cycOne, cycNeg (cycZeta w)] (i + 1)) (geomFPS w (k + 1 - (i + 1)))) =
        cycMul (cycNeg (cycZeta w)) (geomFPS w k) := by
      rw [sumNatCyc_front_split k]
      have htail : sumNatCyc k (fun i =>
          cycMul (polyToFPS [cycOne, cycNeg (cycZeta w)] (i + 2)) (geomFPS w (k + 1 - (i + 2)))) =
          cycZero := by
        calc sumNatCyc k (fun i =>
                cycMul (polyToFPS [cycOne, cycNeg (cycZeta w)] (i + 2)) (geomFPS w (k + 1 - (i + 2))))
            = sumNatCyc k (fun i => cycMul cycZero (geomFPS w (k + 1 - (i + 2)))) := by
              apply sumNatCyc_congr; intro i _; rfl
          _ = sumNatCyc k (fun _ => cycZero) := sumNatCyc_congr (fun _ _ => cyc_zero_mul _)
          _ = cycZero := sumNatCyc_zero k
      rw [htail, cycAdd_zero]
      rfl
    rw [hfront]
    simp only [polyToFPS, Nat.sub_zero, geomFPS, cyc_one_mul, cyc_neg_mul]
    rw [cycZeta_mul, Nat.add_comm w (w * k), ← Nat.mul_succ, cycAdd_neg_cancel]
    simp [fpsOne]

def geomProdFPS : List Nat → FPS
  | [] => fpsOne
  | w :: ws => fpsMul (geomFPS w) (geomProdFPS ws)

theorem polyOfProdFast_mul_geomProd (ws : List Nat) :
    fpsMul (polyToFPS (polyOfProdFast ws)) (geomProdFPS ws) = fpsOne := by
  induction ws with
  | nil =>
    rw [polyOfProdFast, geomProdFPS, fps_mul_one]
    funext k; cases k <;> rfl
  | cons w ws ih =>
    simp only [polyOfProdFast, geomProdFPS, polyToFPS_linearZeta]
    calc fpsMul (fpsMul (polyToFPS [cycOne, cycNeg (cycZeta w)]) (polyToFPS (polyOfProdFast ws)))
                (fpsMul (geomFPS w) (geomProdFPS ws))
        = fpsMul (fpsMul (polyToFPS [cycOne, cycNeg (cycZeta w)]) (geomFPS w))
                 (fpsMul (polyToFPS (polyOfProdFast ws)) (geomProdFPS ws)) := by
            rw [fpsMul_assoc, ← fpsMul_assoc (polyToFPS (polyOfProdFast ws)) (geomFPS w) (geomProdFPS ws),
                fpsMul_comm (polyToFPS (polyOfProdFast ws)) (geomFPS w),
                fpsMul_assoc (geomFPS w) (polyToFPS (polyOfProdFast ws)) (geomProdFPS ws),
                ← fpsMul_assoc]
      _ = fpsMul fpsOne fpsOne := by rw [oneMinusZeta_mul_geom w, ih]
      _ = fpsOne := fps_one_mul fpsOne

-- Ikeda rational function polynomials and fast exact finite decidability certificates
def allNonzero11 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def phi11Poly : List Cyc11 := List.replicate 11 cycOne

def lensWeights (s1 s2 s3 : Nat) : List Nat :=
  [s1, s2, s3, 11 - s1 % 11, 11 - s2 % 11, 11 - s3 % 11]

def complementRoots (s1 s2 s3 h : Nat) : List Nat :=
  let used := (lensWeights s1 s2 s3).map (fun w => (h * w) % 11)
  allNonzero11.filter (fun r => !used.elem r)

def sumFin10PosPoly (f : Fin 11 → List Cyc11) : List Cyc11 :=
  polyCycAdd (polyCycAdd (polyCycAdd (polyCycAdd (f 1) (f 2)) (polyCycAdd (f 3) (f 4)))
                        (polyCycAdd (polyCycAdd (f 5) (f 6)) (polyCycAdd (f 7) (f 8))))
             (polyCycAdd (f 9) (f 10))

def ikedaNum : List Cyc11 :=
  [cycOfInt 10, cycOfInt 4, cycOfInt 16, cycOfInt 4, cycOfInt 10]

theorem denom_cofactor_ok_123 :
    ∀ h : Fin 11, h.1 ≠ 0 →
      polyOfProdFast ((lensWeights 1 2 3).map (fun w => h.1 * w) ++ complementRoots 1 2 3 h.1) =
      phi11Poly := by
  decide

theorem denom_cofactor_ok_124 :
    ∀ h : Fin 11, h.1 ≠ 0 →
      polyOfProdFast ((lensWeights 1 2 4).map (fun w => h.1 * w) ++ complementRoots 1 2 4 h.1) =
      phi11Poly := by
  decide

theorem cofactor_sum_123_ok :
    sumFin10PosPoly (fun h => polyOfProdFast (complementRoots 1 2 3 h.1)) = ikedaNum := by
  decide

theorem cofactor_sum_124_ok :
    sumFin10PosPoly (fun h => polyOfProdFast (complementRoots 1 2 4 h.1)) = ikedaNum := by
  decide

theorem sum_geomProd_123_eq_124 (k : Nat) :
    sumFin11Cyc (fun h => geomProdFPS ((lensWeights 1 2 3).map (fun w => h.1 * w)) k) =
    sumFin11Cyc (fun h => geomProdFPS ((lensWeights 1 2 4).map (fun w => h.1 * w)) k) := by
  have hphi0 : (polyToFPS phi11Poly) 0 = cycOne := rfl
  let invPhi := fpsInv (polyToFPS phi11Poly)
  have hphi_inv : fpsMul (polyToFPS phi11Poly) invPhi = fpsOne := fpsMul_fpsInv _ hphi0
  have h_eq_cof : ∀ (s1 s2 s3 : Nat) (h : Fin 11), h.1 ≠ 0 →
      polyOfProdFast ((lensWeights s1 s2 s3).map (fun w => h.1 * w) ++ complementRoots s1 s2 s3 h.1) = phi11Poly →
      geomProdFPS ((lensWeights s1 s2 s3).map (fun w => h.1 * w)) =
      fpsMul (polyToFPS (polyOfProdFast (complementRoots s1 s2 s3 h.1))) invPhi := by
    intro s1 s2 s3 h _ heq
    have hpoly : fpsMul (polyToFPS (polyOfProdFast ((lensWeights s1 s2 s3).map (fun w => h.1 * w))))
                        (polyToFPS (polyOfProdFast (complementRoots s1 s2 s3 h.1))) =
                 polyToFPS phi11Poly := by
      rw [← polyOfProdFast_append, heq]
    have hinv1 : fpsMul (polyToFPS (polyOfProdFast ((lensWeights s1 s2 s3).map (fun w => h.1 * w))))
                        (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => h.1 * w))) = fpsOne :=
      polyOfProdFast_mul_geomProd _
    have hinv2 : fpsMul (polyToFPS (polyOfProdFast ((lensWeights s1 s2 s3).map (fun w => h.1 * w))))
                        (fpsMul (polyToFPS (polyOfProdFast (complementRoots s1 s2 s3 h.1))) invPhi) = fpsOne := by
      rw [← fpsMul_assoc, hpoly, hphi_inv]
    exact fps_inv_unique hinv1 hinv2
  have h0_eq : geomProdFPS ((lensWeights 1 2 3).map (fun w => (0 : Fin 11).1 * w)) =
               geomProdFPS ((lensWeights 1 2 4).map (fun w => (0 : Fin 11).1 * w)) := by
    simp [lensWeights]
  have split11 : ∀ f : Fin 11 → Cyc11,
      sumFin11Cyc f = cycAdd (f 0) (cycAdd (cycAdd (cycAdd (cycAdd (f 1) (f 2)) (cycAdd (f 3) (f 4)))
                                                   (cycAdd (cycAdd (f 5) (f 6)) (cycAdd (f 7) (f 8))))
                                           (cycAdd (f 9) (f 10))) := by
    intro f; apply cyc11_ext; funext i; simp only [cycToFn_sumFin11Cyc, cycToFn_cycAdd, sumFin11Z]; omega
  have sum10_fps : ∀ (s1 s2 s3 : Nat),
      (∀ h : Fin 11, h.1 ≠ 0 →
        polyOfProdFast ((lensWeights s1 s2 s3).map (fun w => h.1 * w) ++ complementRoots s1 s2 s3 h.1) = phi11Poly) →
      cycAdd (cycAdd (cycAdd (cycAdd (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (1 : Fin 11).1 * w)) k)
                                     (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (2 : Fin 11).1 * w)) k))
                             (cycAdd (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (3 : Fin 11).1 * w)) k)
                                     (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (4 : Fin 11).1 * w)) k)))
                     (cycAdd (cycAdd (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (5 : Fin 11).1 * w)) k)
                                     (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (6 : Fin 11).1 * w)) k))
                             (cycAdd (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (7 : Fin 11).1 * w)) k)
                                     (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (8 : Fin 11).1 * w)) k))))
             (cycAdd (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (9 : Fin 11).1 * w)) k)
                     (geomProdFPS ((lensWeights s1 s2 s3).map (fun w => (10 : Fin 11).1 * w)) k)) =
      fpsMul (polyToFPS (sumFin10PosPoly (fun h => polyOfProdFast (complementRoots s1 s2 s3 h.1)))) invPhi k := by
    intro s1 s2 s3 hok
    rw [h_eq_cof s1 s2 s3 1 (by decide) (hok 1 (by decide)),
        h_eq_cof s1 s2 s3 2 (by decide) (hok 2 (by decide)),
        h_eq_cof s1 s2 s3 3 (by decide) (hok 3 (by decide)),
        h_eq_cof s1 s2 s3 4 (by decide) (hok 4 (by decide)),
        h_eq_cof s1 s2 s3 5 (by decide) (hok 5 (by decide)),
        h_eq_cof s1 s2 s3 6 (by decide) (hok 6 (by decide)),
        h_eq_cof s1 s2 s3 7 (by decide) (hok 7 (by decide)),
        h_eq_cof s1 s2 s3 8 (by decide) (hok 8 (by decide)),
        h_eq_cof s1 s2 s3 9 (by decide) (hok 9 (by decide)),
        h_eq_cof s1 s2 s3 10 (by decide) (hok 10 (by decide))]
    simp only [sumFin10PosPoly, polyToFPS_add, fps_right_distrib, fpsAdd]
  rw [split11, split11, sum10_fps 1 2 3 denom_cofactor_ok_123, sum10_fps 1 2 4 denom_cofactor_ok_124]
  rw [cofactor_sum_123_ok, cofactor_sum_124_ok, congrFun h0_eq k]

-- Exact combinatorial dimension of L(11; s1, s2, s3)-invariant symmetric & harmonic polynomials
def sumNatN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNatN n f + f n

theorem cycOfInt_sumNatN (n : Nat) (f : Nat → Nat) :
    cycOfInt (sumNatN n f) = sumNatCyc n (fun i => cycOfInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatN, sumNatCyc, ← ih]
    rw [show ((sumNatN n f + f n : Nat) : Int) = (sumNatN n f : Int) + (f n : Int) by omega, cycOfInt_add]

def histFPS : List Nat → Nat → Fin 11 → Nat
  | [], k, r => if k = 0 ∧ r.1 = 0 then 1 else 0
  | w :: ws, k, r =>
    sumNatN (k + 1) (fun i => histFPS ws (k - i) ⟨(11 + r.1 - (w * i) % 11) % 11, Nat.mod_lt _ (by decide)⟩)

theorem histFPS_geomProd (ws : List Nat) (h : Fin 11) (k : Nat) :
    geomProdFPS (ws.map (fun w => h.1 * w)) k =
    sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS ws k r)) (cycZeta (h.1 * r.1))) := by
  induction ws generalizing k with
  | nil =>
    cases k with
    | zero =>
      have hzero : ∀ r : Fin 11, r.1 ≠ 0 →
          cycMul (cycOfInt (histFPS [] 0 r)) (cycZeta (h.1 * r.1)) = cycZero := by
        intro r hr
        have h0 : histFPS [] 0 r = 0 := by simp [histFPS, hr]
        rw [h0]; exact cyc_zero_mul _
      have h00 : cycMul (cycOfInt (histFPS [] 0 0)) (cycZeta (h.1 * (0 : Fin 11).1)) = cycOne := by
        have h0 : histFPS [] 0 0 = 1 := rfl
        rw [h0]; change cycMul cycOne (cycZeta (h.1 * 0)) = cycOne
        rw [Nat.mul_zero, cycZeta_zero, cyc_one_mul]
      have hall : sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS [] 0 r)) (cycZeta (h.1 * r.1))) = cycOne := by
        unfold sumFin11Cyc; dsimp only
        rw [h00,
            hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide),
            hzero 4 (by decide), hzero 5 (by decide), hzero 6 (by decide),
            hzero 7 (by decide), hzero 8 (by decide), hzero 9 (by decide),
            hzero 10 (by decide)]
        simp only [cycAdd_zero]
      rw [hall]; rfl
    | succ k =>
      have hzero : ∀ r : Fin 11,
          cycMul (cycOfInt (histFPS [] (k + 1) r)) (cycZeta (h.1 * r.1)) = cycZero := by
        intro r
        have h0 : histFPS [] (k + 1) r = 0 := by simp [histFPS]
        rw [h0]; exact cyc_zero_mul _
      have hall : sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS [] (k + 1) r)) (cycZeta (h.1 * r.1))) = cycZero := by
        rw [sumFin11Cyc_congr hzero]; decide
      rw [hall]; rfl
  | cons w ws ih =>
    simp only [List.map_cons, geomProdFPS, fpsMul]
    have hstep : sumNatCyc (k + 1) (fun i => cycMul (geomFPS (h.1 * w) i)
                   (geomProdFPS (List.map (fun w => h.1 * w) ws) (k - i))) =
                 sumNatCyc (k + 1) (fun i => sumFin11Cyc (fun r0 =>
                   cycMul (cycOfInt (histFPS ws (k - i) r0)) (cycZeta (h.1 * w * i + h.1 * r0.1)))) := by
      apply sumNatCyc_congr; intro i _
      rw [ih (k - i), sumFin11Cyc_mul_left]
      apply sumFin11Cyc_congr; intro r0
      dsimp only [geomFPS]
      rw [cycMul_comm (cycZeta (h.1 * w * i)), cycMul_assoc, cycZeta_mul, Nat.add_comm]
    rw [hstep, sumNatCyc_sumFin11_swap]
    have hreindex : ∀ i, i < k + 1 →
        sumFin11Cyc (fun r0 => cycMul (cycOfInt (histFPS ws (k - i) r0)) (cycZeta (h.1 * w * i + h.1 * r0.1))) =
        sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS ws (k - i) ⟨(11 + r.1 - (w * i) % 11) % 11, Nat.mod_lt _ (by decide)⟩))
                                     (cycZeta (h.1 * r.1))) := by
      intro i _
      rw [← sumFin11Cyc_shift_sub (w * i) (fun r0 => cycMul (cycOfInt (histFPS ws (k - i) r0)) (cycZeta (h.1 * w * i + h.1 * r0.1)))]
      apply sumFin11Cyc_congr; intro r
      congr 1
      have harg : (h.1 * w * i + h.1 * ((11 + r.1 - (w * i) % 11) % 11)) % 11 = (h.1 * r.1) % 11 := by
        calc (h.1 * w * i + h.1 * ((11 + r.1 - (w * i) % 11) % 11)) % 11
            = (h.1 * (w * i) + h.1 * ((11 + r.1 - (w * i) % 11) % 11)) % 11 := by rw [Nat.mul_assoc h.1 w i]
          _ = (h.1 * ((w * i) + (11 + r.1 - (w * i) % 11) % 11)) % 11 := by rw [← Nat.mul_add]
          _ = ((h.1 % 11) * (((w * i) + (11 + r.1 - (w * i) % 11) % 11) % 11)) % 11 := Nat.mul_mod _ _ 11
          _ = ((h.1 % 11) * ((((w * i) % 11) + ((11 + r.1 - (w * i) % 11) % 11)) % 11)) % 11 := by
                rw [Nat.add_mod (w * i) ((11 + r.1 - (w * i) % 11) % 11) 11, Nat.mod_mod]
          _ = ((h.1 % 11) * (r.1 % 11)) % 11 := by
                have hchk : ∀ a b : Fin 11, (a.1 + (11 + b.1 - a.1) % 11) % 11 = b.1 % 11 := by decide
                rw [hchk ⟨(w * i) % 11, Nat.mod_lt _ (by decide)⟩ r]
          _ = (h.1 * r.1) % 11 := (Nat.mul_mod h.1 r.1 11).symm
      rw [cycZeta_mod11, cycZeta_mod11 (h.1 * r.1), harg]
    have hswap1 : sumFin11Cyc (fun r0 => sumNatCyc (k + 1) (fun i =>
        cycMul (cycOfInt (histFPS ws (k - i) r0)) (cycZeta (h.1 * w * i + h.1 * r0.1)))) =
        sumFin11Cyc (fun r => sumNatCyc (k + 1) (fun i =>
          cycMul (cycOfInt (histFPS ws (k - i) ⟨(11 + r.1 - (w * i) % 11) % 11, Nat.mod_lt _ (by decide)⟩))
                 (cycZeta (h.1 * r.1)))) := by
      rw [← sumNatCyc_sumFin11_swap, ← sumNatCyc_sumFin11_swap]
      exact sumNatCyc_congr hreindex
    rw [hswap1]
    apply sumFin11Cyc_congr; intro r
    rw [← sumNatCyc_mul_right, ← cycOfInt_sumNatN]
    rfl

theorem sumFin11Cyc_geomProd_eq_count (ws : List Nat) (k : Nat) :
    sumFin11Cyc (fun h => geomProdFPS (ws.map (fun w => h.1 * w)) k) =
    cycOfInt (11 * histFPS ws k 0) := by
  have h1 : sumFin11Cyc (fun h => geomProdFPS (ws.map (fun w => h.1 * w)) k) =
            sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS ws k r)) (sumFin11Cyc (fun h => cycZeta (h.1 * r.1)))) := by
    calc sumFin11Cyc (fun h => geomProdFPS (ws.map (fun w => h.1 * w)) k)
        = sumFin11Cyc (fun h => sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS ws k r)) (cycZeta (h.1 * r.1)))) :=
          sumFin11Cyc_congr (fun h => histFPS_geomProd ws h k)
      _ = sumFin11Cyc (fun r => sumFin11Cyc (fun h => cycMul (cycOfInt (histFPS ws k r)) (cycZeta (h.1 * r.1)))) :=
          sumFin11Cyc_swap _
      _ = sumFin11Cyc (fun r => cycMul (cycOfInt (histFPS ws k r)) (sumFin11Cyc (fun h => cycZeta (h.1 * r.1)))) :=
          sumFin11Cyc_congr (fun r => (sumFin11Cyc_mul_left _ _).symm)
  rw [h1]
  have hsum_r : ∀ r : Fin 11,
      cycMul (cycOfInt (histFPS ws k r)) (sumFin11Cyc (fun h => cycZeta (h.1 * r.1))) =
      if r = 0 then cycMul (cycOfInt (histFPS ws k 0)) (cycOfInt 11) else cycZero := by
    intro r
    rw [sum_cycZeta_all r.1]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hm : r.1 % 11 ≠ 0 := by
        rw [Nat.mod_eq_of_lt r.2]; exact fun h0 => hr0 (Fin.ext h0)
      simp [hr0, hm, cyc_mul_zero]
  rw [sumFin11Cyc_congr hsum_r]
  simp only [sumFin11Cyc, Fin.ext_iff]
  simp [cycAdd_zero, cycOfInt_mul, Int.mul_comm]

def symPolyCount (s1 s2 s3 k : Nat) : Nat :=
  histFPS (lensWeights s1 s2 s3) k 0

def dimHarmonicGamma (s1 s2 s3 k : Nat) : Int :=
  if k < 2 then (symPolyCount s1 s2 s3 k : Int)
  else (symPolyCount s1 s2 s3 k : Int) - (symPolyCount s1 s2 s3 (k - 2) : Int)

theorem symPolyCount_123_eq_124 (k : Nat) :
    symPolyCount 1 2 3 k = symPolyCount 1 2 4 k := by
  have h1 := sumFin11Cyc_geomProd_eq_count (lensWeights 1 2 3) k
  have h2 := sumFin11Cyc_geomProd_eq_count (lensWeights 1 2 4) k
  rw [sum_geomProd_123_eq_124 k, h2] at h1
  have hint := cycOfInt_inj h1
  have hnat : (symPolyCount 1 2 3 k : Int) = (symPolyCount 1 2 4 k : Int) := by
    unfold symPolyCount; omega
  exact Int.ofNat.inj hnat

theorem laplace_isospectral_all_k (k : Nat) :
    dimHarmonicGamma 1 2 3 k = dimHarmonicGamma 1 2 4 k := by
  unfold dimHarmonicGamma
  rw [symPolyCount_123_eq_124 k, symPolyCount_123_eq_124 (k - 2)]

-- Complete Part 6A: Finite groups, Lagrange, Orbit-Stabilizer, Sylow (p=11), Odd-p-group cyclicity

namespace Part6A

open Classical

theorem my_ite_pos {α : Sort u} {P : Prop} [inst : Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  cases inst with | isFalse nh => exact absurd h nh | isTrue _ => rfl

theorem my_ite_neg {α : Sort u} {P : Prop} [inst : Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  cases inst with | isFalse _ => rfl | isTrue hp => exact absurd hp h

theorem my_dite_pos {α : Sort u} {P : Prop} [inst : Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by
  cases inst with | isFalse nh => exact absurd h nh | isTrue _ => rfl

theorem my_dite_neg {α : Sort u} {P : Prop} [inst : Decidable P] {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if hp : P then a hp else b hp) = b h := by
  cases inst with | isFalse _ => rfl | isTrue hp => exact absurd hp h

theorem strongIndNat (P : Nat → Prop)
    (hstep : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hle : ∀ k m, m ≤ k → P m := by
    intro k
    induction k with
    | zero => intro m hm; have : m = 0 := by omega
              subst this; exact hstep 0 (fun _ hlt => absurd hlt (by omega))
    | succ k ih =>
      intro m hm
      by_cases hlt : m ≤ k
      · exact ih m hlt
      · have heq : m = k + 1 := by omega
        subst heq
        exact hstep (k + 1) (fun j hj => ih j (by omega))
  exact hle n n (Nat.le_refl n)

-- ============================================================================
-- 1. Finite Sums, Counting, Minimal Witnesses, and Injection Inequalities
-- ============================================================================

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih]; omega

theorem sumFin_mul_left (c n : Nat) (f : Fin n → Nat) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, Nat.mul_add, ih]

theorem sumFin_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat) :
    sumFin n f * c = sumFin n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, Nat.add_mul, ih]

theorem sumFin_one (n : Nat) : sumFin n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_swap (n m : Nat) (h : Fin n → Fin m → Nat) :
    sumFin n (fun i => sumFin m (fun j => h i j)) =
    sumFin m (fun j => sumFin n (fun i => h i j)) := by
  induction n with
  | zero => simp [sumFin, sumFin_zero]
  | succ n ih => simp only [sumFin, ih, ← sumFin_add]

theorem dvd_sumFin {p n : Nat} {f : Fin n → Nat} (h : ∀ i, p ∣ f i) :
    p ∣ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    exact Nat.dvd_add (ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

noncomputable def indNat (P : Prop) : Nat := if P then 1 else 0

theorem indNat_true {P : Prop} (h : P) : indNat P = 1 := my_ite_pos h
theorem indNat_false {P : Prop} (h : ¬ P) : indNat P = 0 := my_ite_neg h
theorem indNat_congr {P Q : Prop} (h : P ↔ Q) : indNat P = indNat Q := by
  by_cases hp : P
  · rw [indNat_true hp, indNat_true (h.mp hp)]
  · rw [indNat_false hp, indNat_false (fun q => hp (h.mpr q))]
theorem indNat_le_one (P : Prop) : indNat P ≤ 1 := by
  unfold indNat; by_cases hp : P <;> simp [hp]

noncomputable def countFin (n : Nat) (P : Fin n → Prop) : Nat :=
  sumFin n (fun i => indNat (P i))

theorem countFin_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) :
    countFin n P = countFin n Q :=
  sumFin_congr (fun i => indNat_congr (h i))

theorem countFin_zero_of_all_false {n : Nat} {P : Fin n → Prop} (h : ∀ i, ¬ P i) :
    countFin n P = 0 := by
  unfold countFin
  calc sumFin n (fun i => indNat (P i))
      = sumFin n (fun _ => 0) := sumFin_congr (fun i => indNat_false (h i))
    _ = 0 := sumFin_zero n

theorem countFin_eq_one_at {n : Nat} (r0 : Fin n) :
    sumFin n (fun r => indNat (r = r0)) = 1 := by
  induction n with
  | zero => exact absurd r0.2 (by omega)
  | succ n ih =>
    simp only [sumFin]
    by_cases hn : r0.1 = n
    · have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = r0 := Fin.ext hn.symm
      have h0 : sumFin n (fun i => indNat ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = r0)) = 0 :=
        countFin_zero_of_all_false (fun i eq => by have := congrArg Fin.val eq; dsimp only at this; omega)
      rw [h0, indNat_true heq]
    · have hrLt : r0.1 < n := by have := r0.2; omega
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ r0 := fun eq => hn (congrArg Fin.val eq).symm
      have hc : sumFin n (fun i => indNat ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = r0)) =
                sumFin n (fun i => indNat (i = ⟨r0.1, hrLt⟩)) := by
        apply sumFin_congr; intro i
        apply indNat_congr
        constructor
        · intro eq; have hv : i.1 = r0.1 := congrArg Fin.val eq; exact Fin.ext hv
        · intro eq; have hv : i.1 = r0.1 := congrArg Fin.val eq; exact Fin.ext hv
      rw [hc, ih ⟨r0.1, hrLt⟩, indNat_false hne]

theorem countFin_pos_of_witness {n : Nat} {P : Fin n → Prop} {x : Fin n} (hx : P x) :
    0 < countFin n P := by
  induction n with
  | zero => exact absurd x.2 (by omega)
  | succ n ih =>
    have hstep : countFin (n + 1) P =
        countFin n (fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + indNat (P ⟨n, Nat.lt_succ_self n⟩) := rfl
    rw [hstep]
    by_cases hxn : x.1 = n
    · have hp : P ⟨n, Nat.lt_succ_self n⟩ := by
        have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = x := Fin.ext hxn.symm
        rw [this]; exact hx
      rw [indNat_true hp]; omega
    · have hxLt : x.1 < n := by have := x.2; omega
      have ihp := ih (P := fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (x := ⟨x.1, hxLt⟩) hx
      omega

theorem exists_of_countFin_pos {n : Nat} {P : Fin n → Prop} (h : 0 < countFin n P) :
    ∃ x : Fin n, P x :=
  Classical.byContradiction (fun hnone => by
    have hall : ∀ x, ¬ P x := fun x hx => hnone ⟨x, hx⟩
    rw [countFin_zero_of_all_false hall] at h
    omega)

theorem countFin_imp_le {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    countFin n P ≤ countFin n Q := by
  induction n with
  | zero => simp [countFin, sumFin]
  | succ n ih =>
    have h1 : countFin (n + 1) P =
        countFin n (fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + indNat (P ⟨n, Nat.lt_succ_self n⟩) := rfl
    have h2 : countFin (n + 1) Q =
        countFin n (fun i => Q ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + indNat (Q ⟨n, Nat.lt_succ_self n⟩) := rfl
    rw [h1, h2]
    have ih' := ih (fun i hi => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
    have hind : indNat (P ⟨n, Nat.lt_succ_self n⟩) ≤ indNat (Q ⟨n, Nat.lt_succ_self n⟩) := by
      by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
      · rw [indNat_true hp, indNat_true (h _ hp)]; exact Nat.le_refl 1
      · rw [indNat_false hp]; exact Nat.zero_le _
    omega

theorem countFin_lt_of_ssub {n : Nat} {P Q : Fin n → Prop}
    (hsub : ∀ i, P i → Q i) (i0 : Fin n) (hQ : Q i0) (hnP : ¬ P i0) :
    countFin n P < countFin n Q := by
  induction n with
  | zero => exact absurd i0.2 (by omega)
  | succ n ih =>
    have h1 : countFin (n + 1) P =
        countFin n (fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩) + indNat (P ⟨n, Nat.lt_succ_self n⟩) := rfl
    have h2 : countFin (n + 1) Q =
        countFin n (fun j => Q ⟨j.1, Nat.lt_succ_of_lt j.2⟩) + indNat (Q ⟨n, Nat.lt_succ_self n⟩) := rfl
    rw [h1, h2]
    by_cases hin : i0.1 = n
    · have hi_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0 := Fin.ext hin.symm
      have hnp : ¬ P ⟨n, Nat.lt_succ_self n⟩ := by rw [hi_eq]; exact hnP
      have hq : Q ⟨n, Nat.lt_succ_self n⟩ := by rw [hi_eq]; exact hQ
      have hle := countFin_imp_le (P := fun j : Fin n => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (Q := fun j : Fin n => Q ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j hj => hsub _ hj)
      rw [indNat_false hnp, indNat_true hq]; omega
    · have hiLt : i0.1 < n := by have := i0.2; omega
      have ih_lt := ih (fun j hj => hsub ⟨j.1, Nat.lt_succ_of_lt j.2⟩ hj) ⟨i0.1, hiLt⟩ hQ hnP
      have hind : indNat (P ⟨n, Nat.lt_succ_self n⟩) ≤ indNat (Q ⟨n, Nat.lt_succ_self n⟩) := by
        by_cases hp : P ⟨n, Nat.lt_succ_self n⟩
        · rw [indNat_true hp, indNat_true (hsub _ hp)]; exact Nat.le_refl 1
        · rw [indNat_false hp]; exact Nat.zero_le _
      omega

theorem countFin_eq_implies_forall {n : Nat} {P Q : Fin n → Prop}
    (hsub : ∀ i, P i → Q i) (hcard : countFin n P = countFin n Q) :
    ∀ i, Q i → P i :=
  fun i hQi => Classical.byContradiction (fun hPi => by
    have hlt := countFin_lt_of_ssub hsub i hQi hPi
    omega)

theorem exists_two_of_countFin_ge_two {n : Nat} {P : Fin n → Prop} (h : 2 ≤ countFin n P)
    (a : Fin n) (_ha : P a) : ∃ b : Fin n, P b ∧ b ≠ a :=
  Classical.byContradiction (fun hnone => by
    have hle : ∀ x : Fin n, P x → x = a := fun x hx =>
      Classical.byContradiction (fun hne => hnone ⟨x, hx, hne⟩)
    have h1 : countFin n P ≤ countFin n (fun x => x = a) := countFin_imp_le hle
    have ha1 : countFin n (fun x => x = a) = 1 := countFin_eq_one_at a
    omega)

def skipFin (n : Nat) (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem skipFin_ne (n : Nat) (k : Fin (n + 1)) (i : Fin n) : skipFin n k i ≠ k := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold skipFin at hv
  by_cases h : i.1 < k.1
  · simp [h] at hv; omega
  · simp [h] at hv; omega

def unskipFin (n : Nat) (k y : Fin (n + 1)) (hy : y ≠ k) : Fin n :=
  if h : y.1 < k.1 then ⟨y.1, by have := Fin.isLt k; omega⟩
  else ⟨y.1 - 1, by
    have hk : k.1 ≠ y.1 := fun heq => hy (Fin.ext heq.symm)
    have hyLt := y.2
    omega⟩

theorem unskipFin_inj (n : Nat) (k y1 y2 : Fin (n + 1)) (hy1 : y1 ≠ k) (hy2 : y2 ≠ k)
    (h : unskipFin n k y1 hy1 = unskipFin n k y2 hy2) : y1 = y2 := by
  have hv := congrArg Fin.val h
  unfold unskipFin at hv
  have hk1 : y1.1 ≠ k.1 := fun eq => hy1 (Fin.ext eq)
  have hk2 : y2.1 ≠ k.1 := fun eq => hy2 (Fin.ext eq)
  by_cases h1 : y1.1 < k.1 <;> by_cases h2 : y2.1 < k.1 <;> simp [h1, h2] at hv <;> apply Fin.ext <;> omega

theorem skipFin_unskipFin (n : Nat) (k y : Fin (n + 1)) (hy : y ≠ k) :
    skipFin n k (unskipFin n k y hy) = y := by
  apply Fin.ext; unfold skipFin unskipFin
  have hne : y.1 ≠ k.1 := fun eq => hy (Fin.ext eq)
  by_cases hlt : y.1 < k.1
  · simp [hlt]
  · have hge : ¬ (y.1 - 1 < k.1) := by omega
    simp [hlt, hge]; omega

theorem sumFin_extract (n : Nat) (f : Fin (n + 1) → Nat) (k : Fin (n + 1)) :
    sumFin (n + 1) f = sumFin n (fun i => f (skipFin n k i)) + f k := by
  induction n with
  | zero =>
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hk; simp [sumFin]
  | succ n ih =>
    by_cases htop : k.1 = n + 1
    · have hk : k = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext htop
      subst hk
      have hlhs : sumFin (n + 2) f =
                  sumFin (n + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
      rw [hlhs]; congr 1
      apply sumFin_congr; intro i
      have hskip : skipFin (n + 1) ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ i = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
        apply Fin.ext; unfold skipFin; simp [i.2]
      rw [hskip]
    · have hkLt : k.1 < n + 1 := by omega
      let k' : Fin (n + 1) := ⟨k.1, hkLt⟩
      have hk_cast : k = ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩ := Fin.ext rfl
      have ihk := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) k'
      have hlhs : sumFin (n + 2) f =
                  sumFin (n + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
      have hrhs : sumFin (n + 1) (fun i => f (skipFin (n + 1) k i)) =
                  sumFin n (fun i => f (skipFin (n + 1) k ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) +
                  f (skipFin (n + 1) k ⟨n, Nat.lt_succ_self n⟩) := rfl
      rw [hlhs, ihk, hrhs]
      have hskip_n : skipFin (n + 1) k ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        apply Fin.ext; unfold skipFin
        have hnot : ¬ (n < k.1) := by omega
        simp [hnot]
      have hskip_lt : ∀ i : Fin n,
          skipFin (n + 1) k ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
          ⟨(skipFin n k' i).1, Nat.lt_succ_of_lt (skipFin n k' i).2⟩ := by
        intro i; apply Fin.ext; unfold skipFin
        by_cases hc : i.1 < k.1 <;> simp [hc, k']
      have hsum : sumFin n (fun i => f ⟨(skipFin n k' i).1, Nat.lt_succ_of_lt (skipFin n k' i).2⟩) =
                  sumFin n (fun i => f (skipFin (n + 1) k ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) :=
        sumFin_congr (fun i => by rw [hskip_lt i])
      rw [hsum, ← hk_cast, hskip_n]
      omega

theorem countFin_le_of_inj {n m : Nat} (P : Fin n → Prop) (Q : Fin m → Prop)
    (e : Fin n → Fin m)
    (hmap : ∀ x, P x → Q (e x))
    (hinj : ∀ x y, P x → P y → e x = e y → x = y) :
    countFin n P ≤ countFin m Q := by
  induction n generalizing m with
  | zero => simp [countFin, sumFin]
  | succ n ih =>
    let P' : Fin n → Prop := fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hstep : countFin (n + 1) P = countFin n P' + indNat (P ⟨n, Nat.lt_succ_self n⟩) := rfl
    rw [hstep]
    by_cases hn : P ⟨n, Nat.lt_succ_self n⟩
    · cases m with
      | zero => exact absurd (e ⟨0, Nat.zero_lt_succ n⟩).2 (by omega)
      | succ m =>
        let k := e ⟨n, Nat.lt_succ_self n⟩
        have hQk : Q k := hmap _ hn
        rw [indNat_true hn]
        change countFin n P' + 1 ≤ sumFin (m + 1) (fun j => indNat (Q j))
        rw [sumFin_extract m (fun j => indNat (Q j)) k, indNat_true hQk]
        by_cases hP' : ∃ i0 : Fin n, P' i0
        · rcases hP' with ⟨i0, hi0⟩
          have he_ne : ∀ i : Fin n, P' i → e ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ k := by
            intro i hi eq
            have := congrArg Fin.val (hinj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨n, Nat.lt_succ_self n⟩ hi hn eq)
            dsimp only at this; omega
          cases m with
          | zero =>
            have eq1 : e ⟨i0.1, Nat.lt_succ_of_lt i0.2⟩ = k := Fin.ext (by omega)
            exact absurd eq1 (he_ne i0 hi0)
          | succ m =>
            let e' : Fin n → Fin (m + 1) := fun i =>
              if h : P' i then unskipFin (m + 1) k (e ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (he_ne i h)
              else ⟨0, Nat.zero_lt_succ m⟩
            have hm' : countFin n P' ≤ countFin (m + 1) (fun j => Q (skipFin (m + 1) k j)) := by
              apply ih P' (fun j => Q (skipFin (m + 1) k j)) e'
              · intro x hx
                dsimp only [e']; rw [my_dite_pos hx]
                rw [skipFin_unskipFin (m + 1) k _ (he_ne x hx)]
                exact hmap _ hx
              · intro x y hx hy hxy
                dsimp only [e'] at hxy; rw [my_dite_pos hx, my_dite_pos hy] at hxy
                have eq1 := unskipFin_inj (m + 1) k _ _ (he_ne x hx) (he_ne y hy) hxy
                have eq2 := hinj ⟨x.1, Nat.lt_succ_of_lt x.2⟩ ⟨y.1, Nat.lt_succ_of_lt y.2⟩ hx hy eq1
                have hv : x.1 = y.1 := congrArg (Fin.val (n := n + 1)) eq2
                exact Fin.ext hv
            change countFin n P' ≤ sumFin (m + 1) (fun j => indNat (Q (skipFin (m + 1) k j))) at hm'
            omega
        · have hz : countFin n P' = 0 := countFin_zero_of_all_false (fun i hi => hP' ⟨i, hi⟩)
          rw [hz]; omega
    · rw [indNat_false hn, Nat.add_zero]
      apply ih P' Q (fun i => e ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      · intro x hx; exact hmap _ hx
      · intro x y hx hy eq
        have eq2 := hinj ⟨x.1, Nat.lt_succ_of_lt x.2⟩ ⟨y.1, Nat.lt_succ_of_lt y.2⟩ hx hy eq
        have hv : x.1 = y.1 := congrArg (Fin.val (n := n + 1)) eq2
        exact Fin.ext hv

theorem countFin_eq_of_bij {n m : Nat} (P : Fin n → Prop) (Q : Fin m → Prop)
    (e : Fin n → Fin m) (eInv : Fin m → Fin n)
    (hmap : ∀ x, P x → Q (e x))
    (hmapInv : ∀ y, Q y → P (eInv y))
    (hleft : ∀ x, P x → eInv (e x) = x)
    (hright : ∀ y, Q y → e (eInv y) = y) :
    countFin n P = countFin m Q := by
  have h1 : countFin n P ≤ countFin m Q := by
    apply countFin_le_of_inj P Q e hmap
    intro x y hx hy eq
    have := congrArg eInv eq
    rw [hleft x hx, hleft y hy] at this
    exact this
  have h2 : countFin m Q ≤ countFin n P := by
    apply countFin_le_of_inj Q P eInv hmapInv
    intro x y hx hy eq
    have := congrArg e eq
    rw [hright x hx, hright y hy] at this
    exact this
  omega

-- Minimal Fin witness (Prop-free recursion into Type) and enumeration
noncomputable def minFinUp {n : Nat} (P : Fin n → Prop) (fallback : Fin n) : Nat → Fin n
  | 0 => if h : 0 < n then if P ⟨0, h⟩ then ⟨0, h⟩ else fallback else fallback
  | k + 1 =>
    let prev := minFinUp P fallback k
    if prev.1 ≤ k ∧ P prev then prev
    else if h : k + 1 < n then if P ⟨k + 1, h⟩ then ⟨k + 1, h⟩ else fallback
    else fallback

theorem minFinUp_spec {n : Nat} (P : Fin n → Prop) (fallback : Fin n) (hfb : P fallback) (k : Nat) :
    P (minFinUp P fallback k) ∧
    (∀ z : Fin n, P z → z.1 ≤ k → (minFinUp P fallback k).1 ≤ z.1) := by
  induction k with
  | zero =>
    unfold minFinUp
    by_cases h0 : 0 < n
    · rw [my_dite_pos h0]
      by_cases hp0 : P ⟨0, h0⟩
      · rw [my_ite_pos hp0]
        exact ⟨hp0, fun _ _ _ => Nat.zero_le _⟩
      · rw [my_ite_neg hp0]
        refine ⟨hfb, fun z hz hle => ?_⟩
        have hz0 : z.1 = 0 := by omega
        have hzeq : z = ⟨0, h0⟩ := Fin.ext hz0
        rw [hzeq] at hz
        exact absurd hz hp0
    · rw [my_dite_neg h0]
      exact ⟨hfb, fun z _ _ => absurd z.2 (by omega)⟩
  | succ k ih =>
    unfold minFinUp
    by_cases hprev : (minFinUp P fallback k).1 ≤ k ∧ P (minFinUp P fallback k)
    · rw [my_ite_pos hprev]
      refine ⟨hprev.2, fun z hz hle => ?_⟩
      by_cases hzk : z.1 ≤ k
      · exact ih.2 z hz hzk
      · omega
    · rw [my_ite_neg hprev]
      have hnone : ∀ z : Fin n, P z → ¬ (z.1 ≤ k) := fun z hz hzk => by
        have hle := ih.2 z hz hzk
        exact hprev ⟨by omega, ih.1⟩
      by_cases hlt : k + 1 < n
      · rw [my_dite_pos hlt]
        by_cases hpk : P ⟨k + 1, hlt⟩
        · rw [my_ite_pos hpk]
          refine ⟨hpk, fun z hz _ => ?_⟩
          have hz_ge : ¬ (z.1 ≤ k) := hnone z hz
          dsimp only; omega
        · rw [my_ite_neg hpk]
          refine ⟨hfb, fun z hz hle => ?_⟩
          have hz_ge : ¬ (z.1 ≤ k) := hnone z hz
          have hzeq1 : z.1 = k + 1 := by omega
          have hzeq : z = ⟨k + 1, hlt⟩ := Fin.ext hzeq1
          rw [hzeq] at hz; exact absurd hz hpk
      · rw [my_dite_neg hlt]
        refine ⟨hfb, fun z hz hle => ?_⟩
        have hz_ge : ¬ (z.1 ≤ k) := hnone z hz
        have hlt2 : k + 1 < n := by have := z.2; omega
        exact absurd hlt2 hlt

noncomputable def minFin {n : Nat} (P : Fin n → Prop) (h : ∃ x, P x) : Fin n :=
  minFinUp P (Classical.choose h) n

theorem minFin_spec {n : Nat} (P : Fin n → Prop) (h : ∃ x, P x) :
    P (minFin P h) ∧ ∀ z : Fin n, P z → (minFin P h).1 ≤ z.1 := by
  have hs := minFinUp_spec P (Classical.choose h) (Classical.choose_spec h) n
  exact ⟨hs.1, fun z hz => hs.2 z hz (Nat.le_of_lt z.2)⟩

noncomputable def enumFin : {n : Nat} → (P : Fin n → Prop) → Fin (countFin n P) → Fin n
  | 0, _, i => absurd i.2 (by simp [countFin, sumFin])
  | n + 1, P, i =>
    if hlt : i.1 < countFin n (fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩) then
      let r := enumFin (fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨i.1, hlt⟩
      ⟨r.1, Nat.lt_succ_of_lt r.2⟩
    else
      ⟨n, Nat.lt_succ_self n⟩

theorem enumFin_spec {n : Nat} (P : Fin n → Prop) :
    (∀ i, P (enumFin P i)) ∧ (∀ i j, enumFin P i = enumFin P j → i = j) := by
  induction n with
  | zero =>
    constructor
    · intro i; exact absurd i.2 (by simp [countFin, sumFin])
    · intro i; exact absurd i.2 (by simp [countFin, sumFin])
  | succ n ih =>
    let P' : Fin n → Prop := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    rcases ih P' with ⟨ihP, ihInj⟩
    have hstep : countFin (n + 1) P = countFin n P' + indNat (P ⟨n, Nat.lt_succ_self n⟩) := rfl
    constructor
    · intro i
      by_cases hlt : i.1 < countFin n P'
      · have heq : enumFin P i = ⟨(enumFin P' ⟨i.1, hlt⟩).1, Nat.lt_succ_of_lt (enumFin P' ⟨i.1, hlt⟩).2⟩ := by
          dsimp only [enumFin]; exact my_dite_pos hlt
        rw [heq]; exact ihP ⟨i.1, hlt⟩
      · have heq : enumFin P i = ⟨n, Nat.lt_succ_self n⟩ := by
          dsimp only [enumFin]; exact my_dite_neg hlt
        rw [heq]
        have hiLt := i.2
        change i.1 < countFin n P' + indNat (P ⟨n, Nat.lt_succ_self n⟩) at hiLt
        exact Classical.byContradiction (fun hnp => by rw [indNat_false hnp] at hiLt; omega)
    · intro i j heq
      by_cases hi : i.1 < countFin n P' <;> by_cases hj : j.1 < countFin n P'
      · have hi' : enumFin P i = ⟨(enumFin P' ⟨i.1, hi⟩).1, Nat.lt_succ_of_lt (enumFin P' ⟨i.1, hi⟩).2⟩ := by
          dsimp only [enumFin]; exact my_dite_pos hi
        have hj' : enumFin P j = ⟨(enumFin P' ⟨j.1, hj⟩).1, Nat.lt_succ_of_lt (enumFin P' ⟨j.1, hj⟩).2⟩ := by
          dsimp only [enumFin]; exact my_dite_pos hj
        rw [hi', hj'] at heq
        have eq1 := ihInj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.ext (congrArg (Fin.val (n := n + 1)) heq))
        exact Fin.ext (congrArg (Fin.val (n := countFin n P')) eq1)
      · have hi' : enumFin P i = ⟨(enumFin P' ⟨i.1, hi⟩).1, Nat.lt_succ_of_lt (enumFin P' ⟨i.1, hi⟩).2⟩ := by
          dsimp only [enumFin]; exact my_dite_pos hi
        have hj' : enumFin P j = ⟨n, Nat.lt_succ_self n⟩ := by
          dsimp only [enumFin]; exact my_dite_neg hj
        rw [hi', hj'] at heq
        have hlt := (enumFin P' ⟨i.1, hi⟩).2
        have hv := congrArg (Fin.val (n := n + 1)) heq; dsimp only at hv; omega
      · have hi' : enumFin P i = ⟨n, Nat.lt_succ_self n⟩ := by
          dsimp only [enumFin]; exact my_dite_neg hi
        have hj' : enumFin P j = ⟨(enumFin P' ⟨j.1, hj⟩).1, Nat.lt_succ_of_lt (enumFin P' ⟨j.1, hj⟩).2⟩ := by
          dsimp only [enumFin]; exact my_dite_pos hj
        rw [hi', hj'] at heq
        have hlt := (enumFin P' ⟨j.1, hj⟩).2
        have hv := congrArg (Fin.val (n := n + 1)) heq; dsimp only at hv; omega
      · have hiLt := i.2; have hjLt := j.2
        change i.1 < countFin n P' + indNat (P ⟨n, Nat.lt_succ_self n⟩) at hiLt
        change j.1 < countFin n P' + indNat (P ⟨n, Nat.lt_succ_self n⟩) at hjLt
        have hi1 := indNat_le_one (P ⟨n, Nat.lt_succ_self n⟩)
        exact Fin.ext (by omega)

theorem enumFin_surj {n : Nat} (P : Fin n → Prop) (x : Fin n) (hx : P x) :
    ∃ i : Fin (countFin n P), enumFin P i = x := by
  induction n with
  | zero => exact absurd x.2 (by omega)
  | succ n ih =>
    let P' : Fin n → Prop := fun j => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    have hstep : countFin (n + 1) P = countFin n P' + indNat (P ⟨n, Nat.lt_succ_self n⟩) := rfl
    by_cases hxn : x.1 = n
    · have hpn : P ⟨n, Nat.lt_succ_self n⟩ := by
        have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = x := Fin.ext hxn.symm
        rw [this]; exact hx
      have hind1 : indNat (P ⟨n, Nat.lt_succ_self n⟩) = 1 := indNat_true hpn
      refine ⟨⟨countFin n P', by rw [hstep, hind1]; omega⟩, ?_⟩
      have hnot : ¬ (countFin n P' < countFin n P') := Nat.lt_irrefl _
      have heq : enumFin P ⟨countFin n P', by rw [hstep, hind1]; omega⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
        dsimp only [enumFin]; exact my_dite_neg hnot
      rw [heq]; exact Fin.ext hxn.symm
    · have hxLt : x.1 < n := by have := x.2; omega
      rcases ih P' ⟨x.1, hxLt⟩ hx with ⟨j, hj⟩
      refine ⟨⟨j.1, by rw [hstep]; have := j.2; omega⟩, ?_⟩
      have hjLt : j.1 < countFin n P' := j.2
      have heq : enumFin P ⟨j.1, by rw [hstep]; have := j.2; omega⟩ =
          ⟨(enumFin P' ⟨j.1, hjLt⟩).1, Nat.lt_succ_of_lt (enumFin P' ⟨j.1, hjLt⟩).2⟩ := by
        dsimp only [enumFin]; exact my_dite_pos hjLt
      rw [heq]
      have hjeq : (⟨j.1, hjLt⟩ : Fin (countFin n P')) = j := Fin.ext rfl
      rw [hjeq]
      exact Fin.ext (congrArg (Fin.val (n := n)) hj)

-- ============================================================================
-- 2. Finite Groups, Subgroups, Lagrange, Orbit-Stabilizer
-- ============================================================================

structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

namespace FinGroup

theorem n_pos {n : Nat} (G : FinGroup n) : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.one.2

variable {n : Nat} (G : FinGroup n)

theorem mul_left_cancel {a b c : Fin n} (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

theorem mul_inv_cancel (a : Fin n) : G.mul a (G.inv a) = G.one := by
  let x := G.mul a (G.inv a)
  have hxx : G.mul x x = x := by
    calc G.mul x x = G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a)) := rfl
      _ = G.mul a (G.mul (G.inv a) (G.mul a (G.inv a))) := G.mul_assoc _ _ _
      _ = G.mul a (G.mul (G.mul (G.inv a) a) (G.inv a)) := by rw [← G.mul_assoc (G.inv a) a (G.inv a)]
      _ = G.mul a (G.mul G.one (G.inv a)) := by rw [G.inv_mul_cancel]
      _ = G.mul a (G.inv a) := by rw [G.one_mul]
  calc G.mul a (G.inv a) = x := rfl
    _ = G.mul G.one x := (G.one_mul x).symm
    _ = G.mul (G.mul (G.inv x) x) x := by rw [G.inv_mul_cancel]
    _ = G.mul (G.inv x) (G.mul x x) := G.mul_assoc _ _ _
    _ = G.mul (G.inv x) x := by rw [hxx]
    _ = G.one := G.inv_mul_cancel x

theorem mul_one (a : Fin n) : G.mul a G.one = a := by
  calc G.mul a G.one = G.mul a (G.mul (G.inv a) a) := by rw [G.inv_mul_cancel]
    _ = G.mul (G.mul a (G.inv a)) a := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one a := by rw [G.mul_inv_cancel]
    _ = a := G.one_mul a

theorem mul_right_cancel {a b c : Fin n} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun z => G.mul z (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_inv (a : Fin n) : G.inv (G.inv a) = a := by
  apply G.mul_left_cancel (a := G.inv a)
  rw [G.mul_inv_cancel, G.inv_mul_cancel]

theorem inv_one : G.inv G.one = G.one := by
  calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.inv_mul_cancel G.one

theorem inv_mul (a b : Fin n) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.mul_left_cancel (a := G.mul a b)
  rw [G.mul_inv_cancel, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_inv_cancel, G.one_mul, G.mul_inv_cancel]

def gpow (a : Fin n) : Nat → Fin n
  | 0 => G.one
  | k + 1 => G.mul (gpow a k) a

theorem gpow_one (a : Fin n) : G.gpow a 1 = a := by simp [gpow, G.one_mul]

theorem gpow_one_pow (k : Nat) : G.gpow G.one k = G.one := by
  induction k with | zero => rfl | succ k ih => rw [gpow, ih, G.one_mul]

theorem gpow_add (a : Fin n) (i j : Nat) :
    G.gpow a (i + j) = G.mul (G.gpow a i) (G.gpow a j) := by
  induction j with
  | zero => simp [gpow, G.mul_one]
  | succ j ih =>
    rw [show i + (j + 1) = (i + j) + 1 by omega, gpow, ih, gpow, G.mul_assoc]

theorem gpow_mul (a : Fin n) (i j : Nat) :
    G.gpow a (i * j) = G.gpow (G.gpow a i) j := by
  induction j with
  | zero => simp [gpow]
  | succ j ih =>
    rw [Nat.mul_succ, G.gpow_add, ih, gpow]

theorem gpow_comm_self (a : Fin n) (i j : Nat) :
    G.mul (G.gpow a i) (G.gpow a j) = G.mul (G.gpow a j) (G.gpow a i) := by
  rw [← G.gpow_add, ← G.gpow_add, Nat.add_comm]

theorem gpow_comm_of_comm {a b : Fin n} (h : G.mul a b = G.mul b a) (i j : Nat) :
    G.mul (G.gpow a i) (G.gpow b j) = G.mul (G.gpow b j) (G.gpow a i) := by
  have h1 : ∀ k : Nat, G.mul (G.gpow a k) b = G.mul b (G.gpow a k) := by
    intro k; induction k with
    | zero => simp [gpow, G.one_mul, G.mul_one]
    | succ k ih =>
      simp only [gpow, G.mul_assoc, h]
      rw [← G.mul_assoc (G.gpow a k) b a, ih, G.mul_assoc]
  induction j with
  | zero => simp [gpow, G.mul_one, G.one_mul]
  | succ j ih =>
    simp only [gpow]
    rw [← G.mul_assoc, ih, G.mul_assoc, h1 i, ← G.mul_assoc]

theorem gpow_mul_of_comm {a b : Fin n} (h : G.mul a b = G.mul b a) (k : Nat) :
    G.gpow (G.mul a b) k = G.mul (G.gpow a k) (G.gpow b k) := by
  induction k with
  | zero => simp [gpow, G.one_mul]
  | succ k ih =>
    simp only [gpow, ih]
    calc G.mul (G.mul (G.gpow a k) (G.gpow b k)) (G.mul a b)
        = G.mul (G.gpow a k) (G.mul (G.mul (G.gpow b k) a) b) := by
          rw [G.mul_assoc, G.mul_assoc (G.gpow b k) a b]
      _ = G.mul (G.gpow a k) (G.mul (G.mul a (G.gpow b k)) b) := by
          have hc := G.gpow_comm_of_comm h 1 k
          rw [G.gpow_one] at hc; rw [hc]
      _ = G.mul (G.mul (G.gpow a k) a) (G.mul (G.gpow b k) b) := by
          rw [G.mul_assoc, G.mul_assoc, ← G.mul_assoc (G.gpow a k) a _]

end FinGroup

structure SubG {n : Nat} (G : FinGroup n) where
  mem : Fin n → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

noncomputable def subCard {n : Nat} {G : FinGroup n} (H : SubG G) : Nat :=
  countFin n H.mem

theorem subCard_pos {n : Nat} {G : FinGroup n} (H : SubG G) : 1 ≤ subCard H :=
  countFin_pos_of_witness H.one_mem

theorem SubG.gpow_mem {n : Nat} {G : FinGroup n} (H : SubG G) {a : Fin n} (ha : H.mem a) (k : Nat) :
    H.mem (G.gpow a k) := by
  induction k with
  | zero => exact H.one_mem
  | succ k ih => exact H.mul_mem ih ha

def trivSub {n : Nat} (G : FinGroup n) : SubG G where
  mem x := x = G.one
  one_mem := rfl
  mul_mem ha hb := by rw [ha, hb, G.one_mul]
  inv_mem ha := by rw [ha, G.inv_one]

theorem subCard_triv {n : Nat} (G : FinGroup n) : subCard (trivSub G) = 1 :=
  countFin_eq_one_at G.one

def fullSub {n : Nat} (G : FinGroup n) : SubG G where
  mem _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial

theorem subCard_full {n : Nat} (G : FinGroup n) : subCard (fullSub G) = n := by
  unfold subCard fullSub countFin
  calc sumFin n (fun _ => indNat True) = sumFin n (fun _ => 1) := sumFin_congr (fun _ => indNat_true trivial)
    _ = n := sumFin_one n

def cycSub {n : Nat} (G : FinGroup n) (a : Fin n) : SubG G where
  mem x := ∃ t : Nat, x = G.gpow a t
  one_mem := ⟨0, rfl⟩
  mul_mem {x y} hx hy := by
    rcases hx with ⟨tx, rfl⟩; rcases hy with ⟨ty, rfl⟩
    exact ⟨tx + ty, (G.gpow_add a tx ty).symm⟩
  inv_mem {x} hx := by
    rcases hx with ⟨tx, rfl⟩
    have hfin : ∃ m : Nat, 0 < m ∧ G.gpow a m = G.one :=
      Classical.byContradiction (fun hnone => by
        have hdistinct : ∀ i j : Fin (n + 1), G.gpow a i.1 = G.gpow a j.1 → i = j := by
          intro i j heq
          by_cases hlt : i.1 < j.1
          · exfalso; apply hnone; refine ⟨j.1 - i.1, by omega, ?_⟩
            apply G.mul_left_cancel (a := G.gpow a i.1)
            rw [← G.gpow_add, show i.1 + (j.1 - i.1) = j.1 by omega, G.mul_one, heq]
          · by_cases hgt : j.1 < i.1
            · exfalso; apply hnone; refine ⟨i.1 - j.1, by omega, ?_⟩
              apply G.mul_left_cancel (a := G.gpow a j.1)
              rw [← G.gpow_add, show j.1 + (i.1 - j.1) = i.1 by omega, G.mul_one, heq.symm]
            · exact Fin.ext (by omega)
        have hle := countFin_le_of_inj (fun _ : Fin (n + 1) => True) (fun _ : Fin n => True)
          (fun i => G.gpow a i.1) (fun _ _ => trivial) (fun i j _ _ eq => hdistinct i j eq)
        have h1 : countFin (n + 1) (fun _ => True) = n + 1 := by
          unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
        have h2 : countFin n (fun _ => True) = n := by
          unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
        omega)
    rcases hfin with ⟨m, hmpos, hm1⟩
    let r := tx % m
    have hrm : G.gpow a tx = G.gpow a r := by
      have hdiv : tx = m * (tx / m) + r := by
        dsimp only [r]; exact (Nat.div_add_mod tx m).symm
      rw [hdiv, G.gpow_add, G.gpow_mul, hm1, G.gpow_one_pow, G.one_mul]
    rw [hrm]
    have hrlt : r < m := Nat.mod_lt _ hmpos
    refine ⟨m - r, ?_⟩
    apply G.mul_left_cancel (a := G.gpow a r)
    rw [G.mul_inv_cancel, ← G.gpow_add, show r + (m - r) = m by omega, hm1]

def isRep {n : Nat} {G : FinGroup n} (H : SubG G) (y : Fin n) : Prop :=
  ∀ z : Fin n, H.mem (G.mul (G.inv z) y) → y.1 ≤ z.1

noncomputable def cosetRep {n : Nat} {G : FinGroup n} (H : SubG G) (y : Fin n) : Fin n :=
  minFin (fun z => H.mem (G.mul (G.inv z) y)) ⟨y, by rw [G.inv_mul_cancel]; exact H.one_mem⟩

theorem cosetRep_spec {n : Nat} {G : FinGroup n} (H : SubG G) (y : Fin n) :
    H.mem (G.mul (G.inv (cosetRep H y)) y) ∧ isRep H (cosetRep H y) := by
  have hm := minFin_spec (fun z => H.mem (G.mul (G.inv z) y)) ⟨y, by rw [G.inv_mul_cancel]; exact H.one_mem⟩
  refine ⟨hm.1, ?_⟩
  intro z hz
  apply hm.2 z
  have hmul : G.mul (G.inv z) y = G.mul (G.mul (G.inv z) (cosetRep H y)) (G.mul (G.inv (cosetRep H y)) y) := by
    rw [G.mul_assoc, ← G.mul_assoc (cosetRep H y) (G.inv (cosetRep H y)) y, G.mul_inv_cancel, G.one_mul]
  rw [hmul]
  exact H.mul_mem hz hm.1

theorem cosetRep_unique {n : Nat} {G : FinGroup n} (H : SubG G) {r y : Fin n}
    (hr : isRep H r) (hmem : H.mem (G.mul (G.inv r) y)) : r = cosetRep H y := by
  have h1 := cosetRep_spec H y
  have h_in1 : H.mem (G.mul (G.inv (cosetRep H y)) r) := by
    have hinv : H.mem (G.inv (G.mul (G.inv r) y)) := H.inv_mem hmem
    rw [G.inv_mul, G.inv_inv] at hinv
    have hmul : G.mul (G.inv (cosetRep H y)) r = G.mul (G.mul (G.inv (cosetRep H y)) y) (G.mul (G.inv y) r) := by
      rw [G.mul_assoc, ← G.mul_assoc y (G.inv y) r, G.mul_inv_cancel, G.one_mul]
    rw [hmul]; exact H.mul_mem h1.1 hinv
  have h_in2 : H.mem (G.mul (G.inv r) (cosetRep H y)) := by
    have h := H.inv_mem h_in1
    rw [G.inv_mul, G.inv_inv] at h; exact h
  have le1 := hr (cosetRep H y) h_in1
  have le2 := h1.2 r h_in2
  exact Fin.ext (by omega)

theorem cosetRep_eq_iff {n : Nat} {G : FinGroup n} (H : SubG G) (x y : Fin n) :
    cosetRep H x = cosetRep H y ↔ H.mem (G.mul (G.inv x) y) := by
  have hx := cosetRep_spec H x
  have hy := cosetRep_spec H y
  constructor
  · intro heq
    have h1 : H.mem (G.mul (G.inv x) (cosetRep H x)) := by
      have hi := H.inv_mem hx.1; rw [G.inv_mul, G.inv_inv] at hi; exact hi
    rw [heq] at h1
    have hm : G.mul (G.inv x) y = G.mul (G.mul (G.inv x) (cosetRep H y)) (G.mul (G.inv (cosetRep H y)) y) := by
      rw [G.mul_assoc, ← G.mul_assoc (cosetRep H y) _ y, G.mul_inv_cancel, G.one_mul]
    rw [hm]; exact H.mul_mem h1 hy.1
  · intro hxy
    apply cosetRep_unique H hx.2
    have hm : G.mul (G.inv (cosetRep H x)) y = G.mul (G.mul (G.inv (cosetRep H x)) x) (G.mul (G.inv x) y) := by
      rw [G.mul_assoc, ← G.mul_assoc x _ y, G.mul_inv_cancel, G.one_mul]
    rw [hm]; exact H.mul_mem hx.1 hxy

theorem cosetRep_id {n : Nat} {G : FinGroup n} (H : SubG G) {r : Fin n} (hr : isRep H r) :
    cosetRep H r = r :=
  (cosetRep_unique H hr (by rw [G.inv_mul_cancel]; exact H.one_mem)).symm

theorem coset_card_eq {n : Nat} {G : FinGroup n} (H : SubG G) (r : Fin n) :
    countFin n (fun y => H.mem (G.mul (G.inv r) y)) = subCard H := by
  apply countFin_eq_of_bij (fun y => H.mem (G.mul (G.inv r) y)) H.mem
    (fun y => G.mul (G.inv r) y) (fun h => G.mul r h)
    (fun _ hy => hy)
    (fun h hh => by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]; exact hh)
    (fun y _ => by rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul])
    (fun h _ => by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul])

theorem subCard_dvd_of_le {n : Nat} {G : FinGroup n} {K H : SubG G}
    (hle : ∀ x, K.mem x → H.mem x) :
    subCard H = countFin n (fun r => H.mem r ∧ isRep K r) * subCard K := by
  have h1 : countFin n H.mem =
      sumFin n (fun y => sumFin n (fun r => indNat (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)))) := by
    unfold countFin
    apply sumFin_congr; intro y
    by_cases hy : H.mem y
    · let r0 := cosetRep K y
      have hr0 := cosetRep_spec K y
      have hk : ∀ r : Fin n,
          indNat (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)) = indNat (r = r0) := by
        intro r
        apply indNat_congr
        constructor
        · intro ⟨_, hr, hmem⟩; exact cosetRep_unique K hr hmem
        · intro eq; subst eq; exact ⟨hy, hr0.2, hr0.1⟩
      rw [sumFin_congr hk, countFin_eq_one_at r0, indNat_true hy]
    · have hk : sumFin n (fun r => indNat (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y))) = 0 := by
        rw [sumFin_congr (fun r => indNat_false (fun ⟨h, _, _⟩ => hy h)), sumFin_zero]
      rw [hk, indNat_false hy]
  have h2 : sumFin n (fun y => sumFin n (fun r => indNat (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)))) =
            sumFin n (fun r => if H.mem r ∧ isRep K r then subCard K else 0) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro r
    by_cases hr : H.mem r ∧ isRep K r
    · rw [my_ite_pos hr]
      have hiff : ∀ y : Fin n,
          (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)) ↔ K.mem (G.mul (G.inv r) y) := by
        intro y; constructor
        · intro ⟨_, _, h⟩; exact h
        · intro hk
          have hy_eq : y = G.mul r (G.mul (G.inv r) y) := by
            rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
          refine ⟨?_, hr.2, hk⟩
          rw [hy_eq]; exact H.mul_mem hr.1 (hle _ hk)
      have hcnt : sumFin n (fun y => indNat (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y))) =
                  countFin n (fun y => H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)) := rfl
      rw [hcnt, countFin_congr hiff, coset_card_eq K r]
    · rw [my_ite_neg hr]
      have hiff : ∀ y : Fin n, ¬ (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)) := by
        intro y ⟨hy, hrep, hk⟩
        apply hr; refine ⟨?_, hrep⟩
        have hk_inv : K.mem (G.inv (G.mul (G.inv r) y)) := K.inv_mem hk
        rw [G.inv_mul, G.inv_inv] at hk_inv
        have hr_eq : r = G.mul y (G.mul (G.inv y) r) := by
          rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
        rw [hr_eq]; exact H.mul_mem hy (hle _ hk_inv)
      have hcnt : sumFin n (fun y => indNat (H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y))) =
                  countFin n (fun y => H.mem y ∧ isRep K r ∧ K.mem (G.mul (G.inv r) y)) := rfl
      rw [hcnt, countFin_zero_of_all_false hiff]
  have h3 : sumFin n (fun r => if H.mem r ∧ isRep K r then subCard K else 0) =
            countFin n (fun r => H.mem r ∧ isRep K r) * subCard K := by
    unfold countFin
    rw [sumFin_mul_right]
    apply sumFin_congr; intro r
    by_cases hr : H.mem r ∧ isRep K r
    · rw [my_ite_pos hr, indNat_true hr, Nat.one_mul]
    · rw [my_ite_neg hr, indNat_false hr, Nat.zero_mul]
  change countFin n H.mem = _
  rw [h1, h2, h3]

theorem subCard_dvd {n : Nat} (G : FinGroup n) (H : SubG G) :
    subCard H ∣ n := by
  have h := subCard_dvd_of_le (K := H) (H := fullSub G) (fun _ _ => trivial)
  rw [subCard_full] at h
  exact ⟨countFin n (fun r => (fullSub G).mem r ∧ isRep H r), h.trans (Nat.mul_comm _ _)⟩

-- Orbit-Stabilizer for subgroup H acting on predicate S : Fin M → Prop
def stabSub {n M : Nat} (G : FinGroup n) (H : SubG G) (S : Fin M → Prop)
    (act : Fin n → Fin M → Fin M)
    (h_one : ∀ x, S x → act G.one x = x)
    (h_mul : ∀ g h x, H.mem g → H.mem h → S x → act (G.mul g h) x = act g (act h x))
    (x : Fin M) (hx : S x) : SubG G where
  mem g := H.mem g ∧ act g x = x
  one_mem := ⟨H.one_mem, h_one x hx⟩
  mul_mem {a b} ha hb := ⟨H.mul_mem ha.1 hb.1, by rw [h_mul a b x ha.1 hb.1 hx, hb.2, ha.2]⟩
  inv_mem {a} ha := ⟨H.inv_mem ha.1, by
    calc act (G.inv a) x = act (G.inv a) (act a x) := by rw [ha.2]
      _ = act (G.mul (G.inv a) a) x := (h_mul (G.inv a) a x (H.inv_mem ha.1) ha.1 hx).symm
      _ = act G.one x := by rw [G.inv_mul_cancel]
      _ = x := h_one x hx⟩

noncomputable def orbSize {n M : Nat} {G : FinGroup n} (H : SubG G) (act : Fin n → Fin M → Fin M) (x : Fin M) : Nat :=
  countFin M (fun y => ∃ g, H.mem g ∧ act g x = y)

theorem orbit_stabilizer {n M : Nat} (G : FinGroup n) (H : SubG G) (S : Fin M → Prop)
    (act : Fin n → Fin M → Fin M)
    (h_one : ∀ x, S x → act G.one x = x)
    (h_mul : ∀ g h x, H.mem g → H.mem h → S x → act (G.mul g h) x = act g (act h x))
    (x : Fin M) (hx : S x) :
    subCard H = orbSize H act x * subCard (stabSub G H S act h_one h_mul x hx) := by
  have h1 : countFin n H.mem =
      sumFin n (fun g => sumFin M (fun y => indNat (H.mem g ∧ act g x = y))) := by
    unfold countFin
    apply sumFin_congr; intro g
    by_cases hg : H.mem g
    · have hk : ∀ y : Fin M, indNat (H.mem g ∧ act g x = y) = indNat (y = act g x) :=
        fun y => indNat_congr ⟨fun ⟨_, e⟩ => e.symm, fun e => ⟨hg, e.symm⟩⟩
      rw [sumFin_congr hk, countFin_eq_one_at (act g x), indNat_true hg]
    · rw [sumFin_congr (fun y => indNat_false (fun ⟨h, _⟩ => hg h)), sumFin_zero, indNat_false hg]
  have h2 : sumFin n (fun g => sumFin M (fun y => indNat (H.mem g ∧ act g x = y))) =
            sumFin M (fun y => if ∃ g, H.mem g ∧ act g x = y then subCard (stabSub G H S act h_one h_mul x hx) else 0) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro y
    by_cases hy : ∃ g, H.mem g ∧ act g x = y
    · rw [my_ite_pos hy]
      let g0 := Classical.choose hy
      have hg0 : H.mem g0 ∧ act g0 x = y := Classical.choose_spec hy
      exact countFin_eq_of_bij (fun g => H.mem g ∧ act g x = y) (stabSub G H S act h_one h_mul x hx).mem
        (fun g => G.mul (G.inv g0) g) (fun s => G.mul g0 s)
        (fun g ⟨hg, hgx⟩ => ⟨H.mul_mem (H.inv_mem hg0.1) hg, by
          rw [h_mul (G.inv g0) g x (H.inv_mem hg0.1) hg hx, hgx, ← hg0.2,
              ← h_mul (G.inv g0) g0 x (H.inv_mem hg0.1) hg0.1 hx, G.inv_mul_cancel, h_one x hx]⟩)
        (fun s ⟨hs, hsx⟩ => ⟨H.mul_mem hg0.1 hs, by
          rw [h_mul g0 s x hg0.1 hs hx, hsx, hg0.2]⟩)
        (fun g _ => by rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul])
        (fun s _ => by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul])
    · rw [my_ite_neg hy]
      exact countFin_zero_of_all_false (fun g hg => hy ⟨g, hg⟩)
  have h3 : sumFin M (fun y => if ∃ g, H.mem g ∧ act g x = y then subCard (stabSub G H S act h_one h_mul x hx) else 0) =
            orbSize H act x * subCard (stabSub G H S act h_one h_mul x hx) := by
    unfold orbSize countFin
    rw [sumFin_mul_right]
    apply sumFin_congr; intro y
    by_cases hy : ∃ g, H.mem g ∧ act g x = y
    · rw [my_ite_pos hy, indNat_true hy, Nat.one_mul]
    · rw [my_ite_neg hy, indNat_false hy, Nat.zero_mul]
  change countFin n H.mem = _
  rw [h1, h2, h3]

def isOrbRep {n M : Nat} {G : FinGroup n} (H : SubG G) (S : Fin M → Prop) (act : Fin n → Fin M → Fin M) (x : Fin M) : Prop :=
  S x ∧ ∀ g : Fin n, H.mem g → x.1 ≤ (act g x).1

theorem class_partition {n M : Nat} (G : FinGroup n) (H : SubG G) (S : Fin M → Prop)
    (act : Fin n → Fin M → Fin M)
    (h_pres : ∀ g x, H.mem g → S x → S (act g x))
    (h_one : ∀ x, S x → act G.one x = x)
    (h_mul : ∀ g h x, H.mem g → H.mem h → S x → act (G.mul g h) x = act g (act h x)) :
    countFin M S = sumFin M (fun r => if isOrbRep H S act r then orbSize H act r else 0) := by
  have hrep : ∀ y : Fin M, S y → ∃ r : Fin M, isOrbRep H S act r ∧ (∃ g, H.mem g ∧ act g r = y) := by
    intro y hy
    let P : Fin M → Prop := fun z => ∃ g, H.mem g ∧ act g y = z
    have hP : ∃ z, P z := ⟨y, G.one, H.one_mem, h_one y hy⟩
    let r := minFin P hP
    have hr := minFin_spec P hP
    rcases hr.1 with ⟨g0, hg0, hgy⟩
    have hrS : S r := by change S (minFin P hP); rw [← hgy]; exact h_pres g0 y hg0 hy
    refine ⟨r, ⟨hrS, ?_⟩, ⟨G.inv g0, H.inv_mem hg0, ?_⟩⟩
    · intro g hg
      apply hr.2 (act g r)
      refine ⟨G.mul g g0, H.mul_mem hg hg0, ?_⟩
      rw [h_mul g g0 y hg hg0 hy, hgy]
    · dsimp only [r]; rw [← hgy, ← h_mul (G.inv g0) g0 y (H.inv_mem hg0) hg0 hy, G.inv_mul_cancel, h_one y hy]
  have huniq : ∀ r1 r2 y : Fin M,
      isOrbRep H S act r1 → (∃ g1, H.mem g1 ∧ act g1 r1 = y) →
      isOrbRep H S act r2 → (∃ g2, H.mem g2 ∧ act g2 r2 = y) → r1 = r2 := by
    intro r1 r2 y hr1 ⟨g1, hg1, hy1⟩ hr2 ⟨g2, hg2, hy2⟩
    have hr12 : act (G.mul (G.inv g2) g1) r1 = r2 := by
      rw [h_mul (G.inv g2) g1 r1 (H.inv_mem hg2) hg1 hr1.1, hy1, ← hy2,
          ← h_mul (G.inv g2) g2 r2 (H.inv_mem hg2) hg2 hr2.1, G.inv_mul_cancel, h_one r2 hr2.1]
    have hr21 : act (G.mul (G.inv g1) g2) r2 = r1 := by
      rw [h_mul (G.inv g1) g2 r2 (H.inv_mem hg1) hg2 hr2.1, hy2, ← hy1,
          ← h_mul (G.inv g1) g1 r1 (H.inv_mem hg1) hg1 hr1.1, G.inv_mul_cancel, h_one r1 hr1.1]
    have le1 := hr1.2 _ (H.mul_mem (H.inv_mem hg2) hg1)
    have le2 := hr2.2 _ (H.mul_mem (H.inv_mem hg1) hg2)
    rw [hr12] at le1; rw [hr21] at le2
    exact Fin.ext (by omega)
  have h1 : countFin M S =
      sumFin M (fun y => sumFin M (fun r => indNat (S y ∧ isOrbRep H S act r ∧ ∃ g, H.mem g ∧ act g r = y))) := by
    unfold countFin
    apply sumFin_congr; intro y
    by_cases hy : S y
    · rcases hrep y hy with ⟨r0, hr0, hmem0⟩
      have hk : ∀ r : Fin M,
          indNat (S y ∧ isOrbRep H S act r ∧ ∃ g, H.mem g ∧ act g r = y) = indNat (r = r0) :=
        fun r => indNat_congr ⟨fun ⟨_, hr, hm⟩ => huniq r r0 y hr hm hr0 hmem0, fun eq => eq ▸ ⟨hy, hr0, hmem0⟩⟩
      rw [sumFin_congr hk, countFin_eq_one_at r0, indNat_true hy]
    · rw [sumFin_congr (fun r => indNat_false (fun ⟨h, _, _⟩ => hy h)), sumFin_zero, indNat_false hy]
  rw [h1, sumFin_swap]
  apply sumFin_congr; intro r
  by_cases hr : isOrbRep H S act r
  · rw [my_ite_pos hr]
    have hcnt : sumFin M (fun y => indNat (S y ∧ isOrbRep H S act r ∧ ∃ g, H.mem g ∧ act g r = y)) =
                countFin M (fun y => S y ∧ isOrbRep H S act r ∧ ∃ g, H.mem g ∧ act g r = y) := rfl
    rw [hcnt]
    apply countFin_congr; intro y
    constructor
    · intro ⟨_, _, hg⟩; exact hg
    · intro ⟨g, hg, hy⟩; exact ⟨by rw [← hy]; exact h_pres g r hg hr.1, hr, g, hg, hy⟩
  · rw [my_ite_neg hr]
    exact countFin_zero_of_all_false (fun y ⟨_, h, _⟩ => hr h)

-- ============================================================================
-- 3. Prime 11 Arithmetic, Binomial Coefficients, Sylow I & II for p = 11
-- ============================================================================

theorem prime_11_dvd_mul {a b : Nat} (h : 11 ∣ a * b) : 11 ∣ a ∨ 11 ∣ b := by
  have hmod : (a * b) % 11 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [Nat.mul_mod] at hmod
  have hfin : ∀ x y : Fin 11, (x.1 * y.1) % 11 = 0 → x.1 = 0 ∨ y.1 = 0 := by decide
  rcases hfin ⟨a % 11, Nat.mod_lt _ (by decide)⟩ ⟨b % 11, Nat.mod_lt _ (by decide)⟩ hmod with ha | hb
  · exact Or.inl (Nat.dvd_of_mod_eq_zero ha)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hb)

theorem pow_11_pos (k : Nat) : 0 < 11 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (by decide)

theorem dvd_pow_11 {d k : Nat} (hd : d ∣ 11 ^ k) : d = 1 ∨ 11 ∣ d := by
  induction k generalizing d with
  | zero =>
    simp only [Nat.pow_zero] at hd
    exact Or.inl (Nat.dvd_one.mp hd)
  | succ k ih =>
    by_cases h11 : 11 ∣ d
    · exact Or.inr h11
    · have hmul : d ∣ 11 ^ k * 11 := by rw [← Nat.pow_succ]; exact hd
      rcases hmul with ⟨m, hm⟩
      have hdiv : 11 ∣ d * m := ⟨11 ^ k, by rw [← hm, Nat.mul_comm]⟩
      rcases prime_11_dvd_mul hdiv with h11d | h11m
      · exact absurd h11d h11
      · rcases h11m with ⟨m', hm'⟩
        have hdm : d * m' * 11 = 11 ^ k * 11 := by
          calc d * m' * 11 = d * (11 * m') := by rw [Nat.mul_assoc, Nat.mul_comm m' 11]
            _ = d * m := by rw [← hm']
            _ = 11 ^ k * 11 := hm.symm
        have hdk : d * m' = 11 ^ k := Nat.eq_of_mul_eq_mul_right (by decide) hdm
        exact ih ⟨m', hdk.symm⟩

theorem dvd_of_pow11_dvd_mul {a b k : Nat} (ha : ¬ (11 ∣ a)) (hd : 11 ^ k ∣ a * b) : 11 ^ k ∣ b := by
  induction k generalizing b with
  | zero => simp [Nat.one_dvd]
  | succ k ih =>
    have hprev : 11 ^ k ∣ a * b := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ 11) hd
    rcases ih hprev with ⟨m, hm⟩
    have h11 : 11 ^ k * 11 ∣ 11 ^ k * (a * m) := by
      rw [← Nat.pow_succ]; rw [hm, Nat.mul_left_comm] at hd; exact hd
    have hd11 : 11 ∣ a * m := by
      rcases h11 with ⟨u, hu⟩
      have h1 : 11 ^ k * (a * m) = 11 ^ k * (11 * u) := by rw [hu, Nat.mul_assoc]
      exact ⟨u, Nat.eq_of_mul_eq_mul_left (pow_11_pos k) h1⟩
    rcases prime_11_dvd_mul hd11 with ha11 | hm11
    · exact absurd ha11 ha
    · rcases hm11 with ⟨m', hm'⟩
      refine ⟨m', ?_⟩
      rw [hm, hm', Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 11 m', ← Nat.mul_assoc]

theorem prime11_orbit_not_dvd {n M : Nat} (G : FinGroup n) (S : Fin M → Prop)
    (act : Fin n → Fin M → Fin M)
    (h_pres : ∀ g x, S x → S (act g x))
    (h_one : ∀ x, S x → act G.one x = x)
    (h_mul : ∀ g h x, S x → act (G.mul g h) x = act g (act h x))
    (hnd : ¬ (11 ∣ countFin M S)) :
    ∃ r : Fin M, S r ∧ ¬ (11 ∣ orbSize (fullSub G) act r) :=
  Classical.byContradiction (fun hnone => by
    have hdvd_all : ∀ r : Fin M,
        11 ∣ (if isOrbRep (fullSub G) S act r then orbSize (fullSub G) act r else 0) := by
      intro r
      by_cases hr : isOrbRep (fullSub G) S act r
      · rw [my_ite_pos hr]
        exact Classical.byContradiction (fun hnot => hnone ⟨r, hr.1, hnot⟩)
      · rw [my_ite_neg hr]; exact Nat.dvd_zero 11
    have hpart := class_partition G (fullSub G) S act
      (fun g x _ hx => h_pres g x hx) h_one (fun g h x _ _ hx => h_mul g h x hx)
    rw [hpart] at hnd
    exact hnd (dvd_sumFin hdvd_all))

theorem prime11_fixed_point {n M k : Nat} (G : FinGroup n) (P : SubG G)
    (hP : subCard P = 11 ^ k) (S : Fin M → Prop)
    (act : Fin n → Fin M → Fin M)
    (h_pres : ∀ g x, P.mem g → S x → S (act g x))
    (h_one : ∀ x, S x → act G.one x = x)
    (h_mul : ∀ g h x, P.mem g → P.mem h → S x → act (G.mul g h) x = act g (act h x))
    (hnd : ¬ (11 ∣ countFin M S)) :
    ∃ r : Fin M, S r ∧ ∀ g, P.mem g → act g r = r := by
  have horb : ∃ r : Fin M, isOrbRep P S act r ∧ ¬ (11 ∣ orbSize P act r) :=
    Classical.byContradiction (fun hnone => by
      have hdvd_all : ∀ r : Fin M,
          11 ∣ (if isOrbRep P S act r then orbSize P act r else 0) := by
        intro r
        by_cases hr : isOrbRep P S act r
        · rw [my_ite_pos hr]; exact Classical.byContradiction (fun hnot => hnone ⟨r, hr, hnot⟩)
        · rw [my_ite_neg hr]; exact Nat.dvd_zero 11
      rw [class_partition G P S act h_pres h_one h_mul] at hnd
      exact hnd (dvd_sumFin hdvd_all))
  rcases horb with ⟨r, hr, hnd_orb⟩
  have host := orbit_stabilizer G P S act h_one h_mul r hr.1
  rw [hP] at host
  have hdvd_pow : orbSize P act r ∣ 11 ^ k := ⟨_, host⟩
  rcases dvd_pow_11 hdvd_pow with h1 | h11
  · refine ⟨r, hr.1, ?_⟩
    intro g hg
    have hmem : (∃ g0, P.mem g0 ∧ act g0 r = act g r) := ⟨g, hg, rfl⟩
    have h1mem : (∃ g0, P.mem g0 ∧ act g0 r = r) := ⟨G.one, P.one_mem, h_one r hr.1⟩
    exact Classical.byContradiction (fun hne => by
      have hcnt : countFin M (fun y => y = r ∨ y = act g r) ≤
                  countFin M (fun y => ∃ g0, P.mem g0 ∧ act g0 r = y) :=
        countFin_imp_le (fun y hy => by rcases hy with rfl | rfl; exact h1mem; exact hmem)
      have h2 : countFin M (fun y => y = r ∨ y = act g r) = 2 := by
        have hbij := countFin_eq_of_bij (fun _ : Fin 2 => True) (fun y => y = r ∨ y = act g r)
          (fun i => if i.1 = 0 then r else act g r)
          (fun y => if y = r then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          (fun i _ => by by_cases hi : i.1 = 0 <;> simp [hi])
          (fun _ _ => trivial)
          (fun i _ => by
            rcases i with ⟨i, hi⟩
            match i with
            | 0 => change (if r = r then _ else _) = _; simp
            | 1 => change (if act g r = r then _ else _) = _; simp [hne]
            | _ + 2 => omega)
          (fun y hy => by rcases hy with rfl | rfl; simp; simp [hne])
        have htwo : countFin 2 (fun _ => True) = 2 := by
          unfold countFin
          calc sumFin 2 (fun _ => indNat True) = sumFin 2 (fun _ => 1) := sumFin_congr (fun _ => indNat_true trivial)
            _ = 2 := sumFin_one 2
        rw [htwo] at hbij; exact hbij.symm
      unfold orbSize at h1
      omega)
  · exact absurd h11 hnd_orb

-- 11-adic valuation and binomial coefficient non-divisibility
def val11 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if 11 ∣ n then val11 (n / 11) + 1
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem val11_zero : val11 0 = 0 := by unfold val11; simp

theorem val11_pos_iff {a : Nat} (ha : 0 < a) : 11 ∣ a ↔ 0 < val11 a := by
  unfold val11
  have hne : a ≠ 0 := by omega
  simp only [hne, dite_false]
  by_cases hd : 11 ∣ a <;> simp [hd]

theorem val11_of_not_dvd {a : Nat} (h : ¬ (11 ∣ a)) : val11 a = 0 := by
  unfold val11
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha, h]

theorem val11_eleven_mul {a : Nat} (ha : 0 < a) : val11 (11 * a) = val11 a + 1 := by
  have hne : 11 * a ≠ 0 := by omega
  have hd : 11 ∣ 11 * a := ⟨a, rfl⟩
  have hdiv : 11 * a / 11 = a := Nat.mul_div_cancel_left a (by decide)
  let rhs := val11 a + 1
  change val11 (11 * a) = rhs
  unfold val11
  rw [my_dite_neg hne, my_ite_pos hd, hdiv]

theorem val11_pow11 (k : Nat) : val11 (11 ^ k) = k := by
  induction k with
  | zero => exact val11_of_not_dvd (by decide)
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, val11_eleven_mul (pow_11_pos k), ih]

theorem val11_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : val11 (a * b) = val11 a + val11 b := by
  induction a using strongIndNat generalizing b with
  | hstep a ih =>
    by_cases h11a : 11 ∣ a
    · rcases h11a with ⟨a', rfl⟩
      have ha' : 0 < a' := by omega
      have hlt : a' < 11 * a' := by omega
      rw [val11_eleven_mul ha', Nat.mul_assoc, val11_eleven_mul (Nat.mul_pos ha' hb), ih a' hlt ha' hb]
      omega
    · rw [val11_of_not_dvd h11a, Nat.zero_add]
      induction b using strongIndNat with
      | hstep b ihb =>
        by_cases h11b : 11 ∣ b
        · rcases h11b with ⟨b', rfl⟩
          have hb' : 0 < b' := by omega
          have hlt : b' < 11 * b' := by omega
          rw [val11_eleven_mul hb', show a * (11 * b') = 11 * (a * b') by rw [Nat.mul_left_comm],
              val11_eleven_mul (Nat.mul_pos ha hb'), ihb b' hlt hb']
        · rw [val11_of_not_dvd h11b]
          apply val11_of_not_dvd
          intro hmul
          rcases prime_11_dvd_mul hmul with h1 | h2
          · exact h11a h1
          · exact h11b h2

theorem pow_val11_dvd {a : Nat} (ha : 0 < a) : 11 ^ val11 a ∣ a := by
  induction a using strongIndNat with
  | hstep a ih =>
    by_cases h11 : 11 ∣ a
    · rcases h11 with ⟨a', rfl⟩
      have ha' : 0 < a' := by omega
      rw [val11_eleven_mul ha', Nat.pow_succ, Nat.mul_comm (11 ^ val11 a') 11]
      exact Nat.mul_dvd_mul_left 11 (ih a' (by omega) ha')
    · rw [val11_of_not_dvd h11]; exact Nat.one_dvd _

theorem not_dvd_div_pow_val11 {a : Nat} (ha : 0 < a) : ¬ (11 ∣ a / 11 ^ val11 a) := by
  have hdvd := pow_val11_dvd ha
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 0 < q := by
    have : 0 < 11 ^ val11 a * q := by rw [← hq]; exact ha
    exact Nat.pos_of_mul_pos_left this
  have hdiv : a / 11 ^ val11 a = q :=
    (Nat.div_eq_of_eq_mul_left (pow_11_pos _) (hq.trans (Nat.mul_comm _ _)))
  rw [hdiv]
  intro h11
  have hmul := val11_mul (pow_11_pos (val11 a)) hqpos
  rw [← hq, val11_pow11] at hmul
  have hq_val := (val11_pos_iff hqpos).mp h11
  omega

theorem val11_lt_of_lt_pow {a k : Nat} (ha : 0 < a) (hlt : a < 11 ^ k) : val11 a < k :=
  Classical.byContradiction (fun hge => by
    have hk : k ≤ val11 a := by omega
    have hd1 : 11 ^ k ∣ 11 ^ val11 a := by
      rw [show val11 a = k + (val11 a - k) by omega, Nat.pow_add]
      exact Nat.dvd_mul_right _ _
    have hd2 : 11 ^ k ∣ a := Nat.dvd_trans hd1 (pow_val11_dvd ha)
    have hle : 11 ^ k ≤ a := Nat.le_of_dvd ha hd2
    omega)

theorem val11_add_pow {a e m : Nat} (ha : 0 < a) (hlt : val11 a < e) :
    val11 (11 ^ e * m + a) = val11 a := by
  induction a using strongIndNat generalizing e with
  | hstep a ih =>
    by_cases h11 : 11 ∣ a
    · rcases h11 with ⟨a', rfl⟩
      have ha' : 0 < a' := by omega
      have he1 : 1 ≤ e := by rw [val11_eleven_mul ha'] at hlt; omega
      have he_eq : e = (e - 1) + 1 := by omega
      rw [he_eq, Nat.pow_succ, Nat.mul_comm (11 ^ (e - 1)) 11, Nat.mul_assoc, ← Nat.mul_add]
      rw [val11_eleven_mul (by omega), val11_eleven_mul ha']
      have hlt' : val11 a' < e - 1 := by rw [val11_eleven_mul ha'] at hlt; omega
      rw [ih a' (by omega) ha' hlt']
    · rw [val11_of_not_dvd h11]
      apply val11_of_not_dvd
      have he1 : 1 ≤ e := by omega
      have hd : 11 ∣ 11 ^ e * m := by
        rw [show e = (e - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm (11 ^ (e - 1)) 11, Nat.mul_assoc]
        exact Nat.dvd_mul_right 11 _
      intro hsum
      have hsub := (Nat.dvd_add_right hd).mp hsum
      exact h11 hsub

def myChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => myChoose n k + myChoose n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

def prodDesc : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => prodDesc n k * (n - k)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => unfold fact; exact Nat.mul_pos ih (Nat.succ_pos n)

theorem myChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : myChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 : myChoose (n + 1) (k + 1) = myChoose n k + myChoose n (k + 1) := rfl
      rw [h1, ih (k := k) (by omega), ih (k := k + 1) (by omega)]

theorem prodDesc_eq_zero_of_lt {n k : Nat} (h : n < k) : prodDesc n k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prodDesc
    by_cases he : k = n
    · subst he; simp
    · rw [ih (by omega)]; simp

theorem prodDesc_shift (n k : Nat) (hk : k ≤ n) :
    prodDesc (n + 1) (k + 1) = (n + 1) * prodDesc n k := by
  induction k with
  | zero => simp [prodDesc]
  | succ k ih =>
    unfold prodDesc
    rw [ih (by omega), show n + 1 - (k + 1) = n - k by omega, Nat.mul_assoc]

theorem prodDesc_self (n : Nat) : prodDesc n n = fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodDesc_shift n n (Nat.le_refl n), ih, fact, Nat.mul_comm]

theorem myChoose_mul_fact (n k : Nat) : myChoose n k * fact k = prodDesc n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [myChoose, prodDesc]
  | succ n ih =>
    cases k with
    | zero => simp [myChoose, fact, prodDesc]
    | succ k =>
      by_cases hle : k ≤ n
      · calc myChoose (n + 1) (k + 1) * fact (k + 1)
            = (myChoose n k + myChoose n (k + 1)) * fact (k + 1) := rfl
          _ = myChoose n k * (fact k * (k + 1)) + myChoose n (k + 1) * fact (k + 1) := by
              rw [Nat.add_mul]; rfl
          _ = (myChoose n k * fact k) * (k + 1) + myChoose n (k + 1) * fact (k + 1) := by
              rw [Nat.mul_assoc]
          _ = prodDesc n k * (k + 1) + prodDesc n (k + 1) := by rw [ih k, ih (k + 1)]
          _ = prodDesc n k * (k + 1) + prodDesc n k * (n - k) := rfl
          _ = prodDesc n k * ((k + 1) + (n - k)) := (Nat.mul_add _ _ _).symm
          _ = prodDesc n k * (n + 1) := by rw [show (k + 1) + (n - k) = n + 1 by omega]
          _ = prodDesc (n + 1) (k + 1) := by rw [Nat.mul_comm, prodDesc_shift n k hle]
      · rw [myChoose_eq_zero_of_lt (by omega), prodDesc_eq_zero_of_lt (by omega), Nat.zero_mul]

theorem prodDesc_pos {n k : Nat} (hle : k ≤ n) : 0 < prodDesc n k := by
  induction k generalizing n with
  | zero => simp [prodDesc]
  | succ k ih =>
    unfold prodDesc
    exact Nat.mul_pos (ih (by omega)) (by omega)

theorem not_dvd_11_choose (k q : Nat) (hq_pos : 0 < q) (hq : ¬ (11 ∣ q)) :
    ¬ (11 ∣ myChoose (11 ^ k * q) (11 ^ k)) := by
  let K := 11 ^ k
  let N := K * q
  have hK : 0 < K := pow_11_pos k
  have hle : K ≤ N := Nat.le_mul_of_pos_right K hq_pos
  have hprod : ∀ m : Nat, m ≤ K →
      val11 (prodDesc N m) = val11 (prodDesc K m) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold prodDesc
      have hNm : 0 < N - m := by omega
      have hKm : 0 < K - m := by omega
      rw [val11_mul (prodDesc_pos (by omega)) hNm,
          val11_mul (prodDesc_pos (by omega)) hKm, ih (by omega)]
      congr 1
      cases m with
      | zero =>
        simp only [Nat.sub_zero]
        rw [val11_mul hK hq_pos, val11_of_not_dvd hq, Nat.add_zero]
      | succ m =>
        have hltK : val11 (K - (m + 1)) < k := val11_lt_of_lt_pow hKm (by omega)
        have heq : N - (m + 1) = K * (q - 1) + (K - (m + 1)) := by
          have hKq : K * q = K * (q - 1) + K := by
            conv => lhs; rw [show q = (q - 1) + 1 by omega, Nat.mul_succ]
          dsimp only [N]; omega
        rw [heq]
        exact val11_add_pow hKm hltK
  have hEq := hprod K (Nat.le_refl K)
  rw [prodDesc_self K, ← myChoose_mul_fact N K] at hEq
  have hch_pos : 0 < myChoose N K := by
    have hmul_pos : 0 < myChoose N K * fact K := by rw [myChoose_mul_fact]; exact prodDesc_pos hle
    exact Nat.pos_of_mul_pos_right hmul_pos
  rw [val11_mul hch_pos (fact_pos K)] at hEq
  have hv0 : val11 (myChoose N K) = 0 := by omega
  intro hd
  have hpos := (val11_pos_iff hch_pos).mp hd
  omega

-- Subset encoding for Wielandt's Sylow I proof
def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
                countTrue n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem countTrue_eq_countFin (n : Nat) (f : Fin n → Bool) :
    countTrue n f = countFin n (fun i => f i = true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countTrue, ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)]
    unfold countFin
    rw [sumFin_extract n (fun i => indNat (f i = true)) ⟨0, Nat.zero_lt_succ n⟩]
    have hskip : ∀ i : Fin n, skipFin n ⟨0, Nat.zero_lt_succ n⟩ i = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      intro i; apply Fin.ext; unfold skipFin; simp
    have hcongr : sumFin n (fun i => indNat (f (skipFin n ⟨0, Nat.zero_lt_succ n⟩ i) = true)) =
                  sumFin n (fun i => indNat (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = true)) :=
      sumFin_congr (fun i => by rw [hskip i])
    rw [hcongr]
    have h0 : indNat (f ⟨0, Nat.zero_lt_succ n⟩ = true) = if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0 := by
      cases h : f ⟨0, Nat.zero_lt_succ n⟩
      · simp [indNat]
      · simp [indNat]
    have htail_eq : sumFin n (fun i => indNat (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = true)) =
        sumFin n (fun i => indNat ((fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = true) i)) := rfl
    rw [h0, htail_eq]; omega

def decodeSubset : (n k : Nat) → Fin (myChoose n k) → (Fin n → Bool)
  | _, 0, _ => fun _ => false
  | 0, _ + 1, x => absurd x.2 (by simp [myChoose])
  | n + 1, k + 1, x =>
    if hlt : x.1 < myChoose n k then
      let f := decodeSubset n k ⟨x.1, hlt⟩
      fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    else
      let f := decodeSubset n (k + 1) ⟨x.1 - myChoose n k, by have := x.2; unfold myChoose at this; omega⟩
      fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem decodeSubset_count (n k : Nat) (x : Fin (myChoose n k)) :
    countTrue n (decodeSubset n k x) = k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact absurd x.2 (by simp [myChoose])
  | succ n ih =>
    cases k with
    | zero =>
      have hz : ∀ m, countTrue m (fun _ => false) = 0 := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [countTrue, ihm]
      unfold decodeSubset; exact hz (n + 1)
    | succ k =>
      by_cases hlt : x.1 < myChoose n k
      · have hdec : decodeSubset (n + 1) (k + 1) x =
            fun i => match i with
              | ⟨0, _⟩ => true
              | ⟨j + 1, hj⟩ => decodeSubset n k ⟨x.1, hlt⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_pos hlt
        rw [hdec]
        unfold countTrue
        dsimp only
        rw [ih k ⟨x.1, hlt⟩]; simp; omega
      · have xlt := x.2; unfold myChoose at xlt
        have hdec : decodeSubset (n + 1) (k + 1) x =
            fun i => match i with
              | ⟨0, _⟩ => false
              | ⟨j + 1, hj⟩ => decodeSubset n (k + 1) ⟨x.1 - myChoose n k, by omega⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_neg hlt
        rw [hdec]
        unfold countTrue
        dsimp only
        rw [ih (k + 1) ⟨x.1 - myChoose n k, by omega⟩]; simp

theorem decodeSubset_inj (n k : Nat) (x y : Fin (myChoose n k))
    (h : decodeSubset n k x = decodeSubset n k y) : x = y := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Fin.ext (by have := x.2; have := y.2; simp [myChoose] at *; omega)
    | succ k => exact absurd x.2 (by simp [myChoose])
  | succ n ih =>
    cases k with
    | zero => exact Fin.ext (by have := x.2; have := y.2; simp [myChoose] at *; omega)
    | succ k =>
      have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
      by_cases hx : x.1 < myChoose n k <;> by_cases hy : y.1 < myChoose n k
      · have hdx : decodeSubset (n + 1) (k + 1) x =
            fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => decodeSubset n k ⟨x.1, hx⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_pos hx
        have hdy : decodeSubset (n + 1) (k + 1) y =
            fun i => match i with | ⟨0, _⟩ => true | ⟨j + 1, hj⟩ => decodeSubset n k ⟨y.1, hy⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_pos hy
        have htail : decodeSubset n k ⟨x.1, hx⟩ = decodeSubset n k ⟨y.1, hy⟩ := by
          funext j
          have hj := congrFun h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          rw [hdx, hdy] at hj; exact hj
        exact Fin.ext (congrArg (Fin.val (n := myChoose n k)) (ih k ⟨x.1, hx⟩ ⟨y.1, hy⟩ htail))
      · have hdx : decodeSubset (n + 1) (k + 1) x ⟨0, Nat.zero_lt_succ n⟩ = true := by
          dsimp only [decodeSubset]; rw [my_dite_pos hx]
        have hdy : decodeSubset (n + 1) (k + 1) y ⟨0, Nat.zero_lt_succ n⟩ = false := by
          dsimp only [decodeSubset]; rw [my_dite_neg hy]
        rw [hdx, hdy] at h0; cases h0
      · have hdx : decodeSubset (n + 1) (k + 1) x ⟨0, Nat.zero_lt_succ n⟩ = false := by
          dsimp only [decodeSubset]; rw [my_dite_neg hx]
        have hdy : decodeSubset (n + 1) (k + 1) y ⟨0, Nat.zero_lt_succ n⟩ = true := by
          dsimp only [decodeSubset]; rw [my_dite_pos hy]
        rw [hdx, hdy] at h0; cases h0
      · have xlt := x.2; have ylt := y.2; unfold myChoose at xlt ylt
        have hdx : decodeSubset (n + 1) (k + 1) x =
            fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => decodeSubset n (k + 1) ⟨x.1 - myChoose n k, by omega⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_neg hx
        have hdy : decodeSubset (n + 1) (k + 1) y =
            fun i => match i with | ⟨0, _⟩ => false | ⟨j + 1, hj⟩ => decodeSubset n (k + 1) ⟨y.1 - myChoose n k, by omega⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_neg hy
        have htail : decodeSubset n (k + 1) ⟨x.1 - myChoose n k, by omega⟩ =
                     decodeSubset n (k + 1) ⟨y.1 - myChoose n k, by omega⟩ := by
          funext j
          have hj := congrFun h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          rw [hdx, hdy] at hj; exact hj
        have eq1 := congrArg (Fin.val (n := myChoose n (k + 1)))
          (ih (k + 1) ⟨x.1 - myChoose n k, by omega⟩ ⟨y.1 - myChoose n k, by omega⟩ htail)
        dsimp only at eq1
        exact Fin.ext (by omega)

def encodeSubset : (n k : Nat) → (f : Fin n → Bool) → countTrue n f = k → Fin (myChoose n k)
  | _, 0, _, _ => ⟨0, by simp [myChoose]⟩
  | 0, _ + 1, _, hc => by simp [countTrue] at hc
  | n + 1, k + 1, f, hc =>
    if hb : f ⟨0, Nat.zero_lt_succ n⟩ = true then
      let f' : Fin n → Bool := fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hc' : countTrue n f' = k := by
        have ht : countTrue (n + 1) f = (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + countTrue n f' := rfl
        rw [ht, hb] at hc; simp at hc; omega
      let r := encodeSubset n k f' hc'
      ⟨r.1, by change r.1 < myChoose n k + myChoose n (k + 1); exact Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
    else
      let f' : Fin n → Bool := fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hc' : countTrue n f' = k + 1 := by
        have hbf : f ⟨0, Nat.zero_lt_succ n⟩ = false := by cases h : f ⟨0, Nat.zero_lt_succ n⟩; rfl; exact absurd h hb
        have ht : countTrue (n + 1) f = (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + countTrue n f' := rfl
        rw [ht, hbf] at hc; simp at hc; exact hc
      let r := encodeSubset n (k + 1) f' hc'
      ⟨myChoose n k + r.1, by change myChoose n k + r.1 < myChoose n k + myChoose n (k + 1); exact Nat.add_lt_add_left r.2 _⟩

theorem decode_encode (n k : Nat) (f : Fin n → Bool) (hc : countTrue n f = k) :
    decodeSubset n k (encodeSubset n k f hc) = f := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => funext i; exact absurd i.2 (by omega)
    | succ k => simp [countTrue] at hc
  | succ n ih =>
    cases k with
    | zero =>
      funext i
      have hall : ∀ j : Fin (n + 1), f j = false := by
        have hc2 := hc; rw [countTrue_eq_countFin] at hc2
        intro j
        exact Classical.byContradiction (fun hne => by
          have ht : f j = true := by cases h : f j; exact absurd h hne; rfl
          have hpos := countFin_pos_of_witness (P := fun x => f x = true) ht
          omega)
      rw [hall i]; rfl
    | succ k =>
      let f' : Fin n → Bool := fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      by_cases hb : f ⟨0, Nat.zero_lt_succ n⟩ = true
      · have hc' : countTrue n f' = k := by
          have ht : countTrue (n + 1) f = (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + countTrue n f' := rfl
          rw [ht, hb] at hc; simp at hc; omega
        have henc_val : (encodeSubset (n + 1) (k + 1) f hc).1 = (encodeSubset n k f' hc').1 := by
          have h1 : encodeSubset (n + 1) (k + 1) f hc =
              ⟨(encodeSubset n k f' hc').1,
                by change (encodeSubset n k f' hc').1 < myChoose n k + myChoose n (k + 1)
                   exact Nat.lt_of_lt_of_le (encodeSubset n k f' hc').2 (Nat.le_add_right _ _)⟩ := by
            dsimp only [encodeSubset]; exact my_dite_pos hb
          exact congrArg (Fin.val (n := myChoose (n + 1) (k + 1))) h1
        have hlt : (encodeSubset (n + 1) (k + 1) f hc).1 < myChoose n k := by
          rw [henc_val]; exact (encodeSubset n k f' hc').2
        have hdec : decodeSubset (n + 1) (k + 1) (encodeSubset (n + 1) (k + 1) f hc) =
            fun i => match i with
              | ⟨0, _⟩ => true
              | ⟨j + 1, hj⟩ => decodeSubset n k ⟨(encodeSubset (n + 1) (k + 1) f hc).1, hlt⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_pos hlt
        have hsub : (⟨(encodeSubset (n + 1) (k + 1) f hc).1, hlt⟩ : Fin (myChoose n k)) = encodeSubset n k f' hc' :=
          Fin.ext henc_val
        rw [hdec, hsub, ih k f' hc']
        funext ⟨i, hi⟩
        cases i with
        | zero => exact hb.symm
        | succ j => rfl
      · have hbf : f ⟨0, Nat.zero_lt_succ n⟩ = false := by
          cases h : f ⟨0, Nat.zero_lt_succ n⟩; rfl; exact absurd h hb
        have hc' : countTrue n f' = k + 1 := by
          have ht : countTrue (n + 1) f = (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + countTrue n f' := rfl
          rw [ht, hbf] at hc; simp at hc; exact hc
        have henc_val : (encodeSubset (n + 1) (k + 1) f hc).1 = myChoose n k + (encodeSubset n (k + 1) f' hc').1 := by
          have h1 : encodeSubset (n + 1) (k + 1) f hc =
              ⟨myChoose n k + (encodeSubset n (k + 1) f' hc').1,
                by change myChoose n k + (encodeSubset n (k + 1) f' hc').1 < myChoose n k + myChoose n (k + 1)
                   exact Nat.add_lt_add_left (encodeSubset n (k + 1) f' hc').2 _⟩ := by
            dsimp only [encodeSubset]; exact my_dite_neg hb
          exact congrArg (Fin.val (n := myChoose (n + 1) (k + 1))) h1
        have hnot : ¬ ((encodeSubset (n + 1) (k + 1) f hc).1 < myChoose n k) := by rw [henc_val]; omega
        have xlt := (encodeSubset (n + 1) (k + 1) f hc).2; unfold myChoose at xlt
        have henc_sub_lt : (encodeSubset (n + 1) (k + 1) f hc).1 - myChoose n k < myChoose n (k + 1) := by omega
        have hdec : decodeSubset (n + 1) (k + 1) (encodeSubset (n + 1) (k + 1) f hc) =
            fun i => match i with
              | ⟨0, _⟩ => false
              | ⟨j + 1, hj⟩ => decodeSubset n (k + 1) ⟨(encodeSubset (n + 1) (k + 1) f hc).1 - myChoose n k, henc_sub_lt⟩
                  ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := by
          dsimp only [decodeSubset]; exact my_dite_neg hnot
        have hsub : (⟨(encodeSubset (n + 1) (k + 1) f hc).1 - myChoose n k, henc_sub_lt⟩ : Fin (myChoose n (k + 1))) =
                    encodeSubset n (k + 1) f' hc' := Fin.ext (by dsimp only; rw [henc_val]; omega)
        have hfun : ∀ j : Fin n,
            decodeSubset n (k + 1) ⟨(encodeSubset (n + 1) (k + 1) f hc).1 - myChoose n k, henc_sub_lt⟩ j = f' j := by
          intro j; rw [hsub, ih (k + 1) f' hc']
        rw [hdec]
        funext ⟨i, hi⟩
        cases i with
        | zero => exact hbf.symm
        | succ j => exact hfun ⟨j, Nat.lt_of_succ_lt_succ hi⟩

-- Sylow I: existence of a Sylow 11-subgroup of order 11^(val11 n)
theorem sylow_max_exists {n : Nat} (G : FinGroup n) :
    ∃ P : SubG G, subCard P = 11 ^ val11 n := by
  by_cases hk0 : val11 n = 0
  · refine ⟨trivSub G, ?_⟩
    rw [hk0, Nat.pow_zero, subCard_triv]
  · let k := val11 n
    let K := 11 ^ k
    have hn_pos : 0 < n := FinGroup.n_pos G
    have hdvd : K ∣ n := pow_val11_dvd hn_pos
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by rw [hq] at hn_pos; exact Nat.pos_of_mul_pos_left hn_pos
    have hq_nd : ¬ (11 ∣ q) := by
      have hdiv : n / K = q := Nat.div_eq_of_eq_mul_left (pow_11_pos k) (hq.trans (Nat.mul_comm _ _))
      rw [← hdiv]; exact not_dvd_div_pow_val11 hn_pos
    let M := myChoose n K
    have hM_nd : ¬ (11 ∣ M) := by
      have h1 := not_dvd_11_choose k q hq_pos hq_nd
      dsimp only [M]; rw [hq]; exact h1
    let actBool : Fin n → (Fin n → Bool) → (Fin n → Bool) := fun g f x => f (G.mul x g)
    have hact_count : ∀ g (f : Fin n → Bool), countTrue n f = K → countTrue n (actBool g f) = K := by
      intro g f hf
      rw [countTrue_eq_countFin] at hf ⊢
      rw [← hf]
      apply countFin_eq_of_bij (fun x => actBool g f x = true) (fun x => f x = true)
        (fun x => G.mul x g) (fun y => G.mul y (G.inv g))
        (fun _ hx => hx)
        (fun y hy => by dsimp only [actBool]; rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one]; exact hy)
        (fun x _ => by rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one])
        (fun y _ => by rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one])
    let act : Fin n → Fin M → Fin M := fun g r =>
      encodeSubset n K (actBool g (decodeSubset n K r)) (hact_count g _ (decodeSubset_count n K r))
    have hact_decode : ∀ g r, decodeSubset n K (act g r) = actBool g (decodeSubset n K r) :=
      fun g r => decode_encode n K _ _
    have h_one : ∀ r : Fin M, True → act G.one r = r := by
      intro r _
      apply decodeSubset_inj n K
      rw [hact_decode]; funext x; dsimp only [actBool]; rw [G.mul_one]
    have h_mul : ∀ (g h : Fin n) (r : Fin M), True → act (G.mul g h) r = act g (act h r) := by
      intro g h r _
      apply decodeSubset_inj n K
      rw [hact_decode, hact_decode, hact_decode]
      funext x; dsimp only [actBool]; rw [G.mul_assoc]
    have hcntM : countFin M (fun _ => True) = M := by
      unfold countFin
      calc sumFin M (fun _ => indNat True) = sumFin M (fun _ => 1) := sumFin_congr (fun _ => indNat_true trivial)
        _ = M := sumFin_one M
    have hM_nd' : ¬ (11 ∣ countFin M (fun _ => True)) := by rw [hcntM]; exact hM_nd
    rcases prime11_orbit_not_dvd G (fun _ => True) act (fun _ _ _ => trivial) h_one h_mul hM_nd' with ⟨r0, _, hnd_orb⟩
    let P := stabSub G (fullSub G) (fun _ => True) act h_one (fun g h r _ _ _ => h_mul g h r trivial) r0 trivial
    have host := orbit_stabilizer G (fullSub G) (fun _ => True) act h_one (fun g h r _ _ _ => h_mul g h r trivial) r0 trivial
    rw [subCard_full] at host
    have hdvd_P : K ∣ subCard P := by
      have hKq : K * q = orbSize (fullSub G) act r0 * subCard P := by rw [← hq]; exact host
      exact dvd_of_pow11_dvd_mul hnd_orb ⟨q, hKq.symm⟩
    have hP_pos : 0 < subCard P := subCard_pos P
    have hK_le : K ≤ subCard P := Nat.le_of_dvd hP_pos hdvd_P
    let f0 := decodeSubset n K r0
    have hf0_cnt : countTrue n f0 = K := decodeSubset_count n K r0
    have hK_pos : 0 < K := pow_11_pos k
    have hf0_pos : 0 < countFin n (fun x => f0 x = true) := by
      rw [← countTrue_eq_countFin]; omega
    rcases exists_of_countFin_pos hf0_pos with ⟨x0, hx0⟩
    have hle_K : subCard P ≤ K := by
      rw [← hf0_cnt, countTrue_eq_countFin]
      apply countFin_le_of_inj P.mem (fun y => f0 y = true) (fun g => G.mul x0 g)
      · intro g ⟨_, hgr⟩
        have hf_eq := congrFun (congrArg (decodeSubset n K) hgr) x0
        rw [hact_decode] at hf_eq
        change f0 (G.mul x0 g) = f0 x0 at hf_eq
        rw [hf_eq]; exact hx0
      · intro g1 g2 _ _ eq; exact G.mul_left_cancel eq
    exact ⟨P, Nat.le_antisymm hle_K hK_le⟩

-- Sylow II: any 11-power subgroup Q conjugates into Sylow 11-subgroup P
theorem conj_into_sylow {n : Nat} (G : FinGroup n) (P Q : SubG G)
    (hP : subCard P = 11 ^ val11 n) (m : Nat) (hQ : subCard Q = 11 ^ m) :
    ∃ g : Fin n, ∀ q, Q.mem q → P.mem (G.mul (G.inv g) (G.mul q g)) := by
  have hn_pos : 0 < n := FinGroup.n_pos G
  have hL := subCard_dvd_of_le (K := P) (H := fullSub G) (fun _ _ => trivial)
  rw [subCard_full, hP] at hL
  have hS_cnt : countFin n (fun r => (fullSub G).mem r ∧ isRep P r) = n / 11 ^ val11 n :=
    (Nat.div_eq_of_eq_mul_left (pow_11_pos _) hL).symm
  have hnd : ¬ (11 ∣ countFin n (fun r => (fullSub G).mem r ∧ isRep P r)) := by
    rw [hS_cnt]; exact not_dvd_div_pow_val11 hn_pos
  let S : Fin n → Prop := fun r => (fullSub G).mem r ∧ isRep P r
  let act : Fin n → Fin n → Fin n := fun q r => cosetRep P (G.mul q r)
  have h_pres : ∀ q r, Q.mem q → S r → S (act q r) := fun _ _ _ _ => ⟨trivial, (cosetRep_spec P _).2⟩
  have h_one : ∀ r, S r → act G.one r = r := by
    intro r ⟨_, hr⟩
    dsimp only [act]; rw [G.one_mul, cosetRep_id P hr]
  have h_mul : ∀ q1 q2 r, Q.mem q1 → Q.mem q2 → S r → act (G.mul q1 q2) r = act q1 (act q2 r) := by
    intro q1 q2 r _ _ _
    dsimp only [act]
    rw [cosetRep_eq_iff, G.mul_assoc]
    have hcr := (cosetRep_spec P (G.mul q2 r)).1
    have hm : G.mul (G.inv (G.mul q1 (G.mul q2 r))) (G.mul q1 (cosetRep P (G.mul q2 r))) =
              G.inv (G.mul (G.inv (cosetRep P (G.mul q2 r))) (G.mul q2 r)) := by
      calc G.mul (G.inv (G.mul q1 (G.mul q2 r))) (G.mul q1 (cosetRep P (G.mul q2 r)))
          = G.mul (G.mul (G.inv (G.mul q2 r)) (G.inv q1)) (G.mul q1 (cosetRep P (G.mul q2 r))) := by rw [G.inv_mul]
        _ = G.mul (G.inv (G.mul q2 r)) (G.mul (G.inv q1) (G.mul q1 (cosetRep P (G.mul q2 r)))) := G.mul_assoc _ _ _
        _ = G.mul (G.inv (G.mul q2 r)) (cosetRep P (G.mul q2 r)) := by
            rw [← G.mul_assoc (G.inv q1) q1 _, G.inv_mul_cancel, G.one_mul]
        _ = G.inv (G.mul (G.inv (cosetRep P (G.mul q2 r))) (G.mul q2 r)) := by
            exact (by rw [G.inv_mul, G.inv_inv] :
              G.inv (G.mul (G.inv (cosetRep P (G.mul q2 r))) (G.mul q2 r)) =
                G.mul (G.inv (G.mul q2 r)) (cosetRep P (G.mul q2 r))).symm
    rw [hm]; exact P.inv_mem hcr
  rcases prime11_fixed_point G Q hQ S act h_pres h_one h_mul hnd with ⟨g, ⟨_, hg_rep⟩, hfix⟩
  refine ⟨g, ?_⟩
  intro q hq
  have hfg := hfix q hq
  dsimp only [act] at hfg
  rw [← cosetRep_id P hg_rep, cosetRep_eq_iff] at hfg
  have hinv := P.inv_mem hfg
  rw [G.inv_mul, G.inv_inv, cosetRep_id P hg_rep] at hinv
  exact hinv

-- ============================================================================
-- 4. Odd p-Group Cyclicity (p = 11) via Center & Quotient
-- ============================================================================

def HasZ11Sq {n : Nat} (G : FinGroup n) (H : SubG G) : Prop :=
  ∃ a b : Fin n, H.mem a ∧ H.mem b ∧ a ≠ G.one ∧ b ≠ G.one ∧
    G.mul a b = G.mul b a ∧ G.gpow a 11 = G.one ∧ G.gpow b 11 = G.one ∧
    (∀ r : Nat, r < 11 → b ≠ G.gpow a r)

def IsCyclicSub {n : Nat} (G : FinGroup n) (H : SubG G) : Prop :=
  ∃ gen : Fin n, H.mem gen ∧ ∀ x : Fin n, H.mem x → ∃ t : Nat, x = G.gpow gen t

def centerSub {n : Nat} (G : FinGroup n) (H : SubG G) : SubG G where
  mem z := H.mem z ∧ ∀ x : Fin n, H.mem x → G.mul z x = G.mul x z
  one_mem := ⟨H.one_mem, fun x _ => by rw [G.one_mul, G.mul_one]⟩
  mul_mem {a b} ha hb := ⟨H.mul_mem ha.1 hb.1, fun x hx => by
    rw [G.mul_assoc, hb.2 x hx, ← G.mul_assoc, ha.2 x hx, G.mul_assoc]⟩
  inv_mem {a} ha := ⟨H.inv_mem ha.1, fun x hx => by
    apply G.mul_left_cancel (a := a)
    rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul,
        ← G.mul_assoc, ha.2 x hx, G.mul_assoc, G.mul_inv_cancel, G.mul_one]⟩

theorem center_dvd_11_of_pgroup {n k : Nat} (G : FinGroup n) (H : SubG G)
    (hH : subCard H = 11 ^ (k + 1)) :
    11 ∣ subCard (centerSub G H) := by
  let act : Fin n → Fin n → Fin n := fun h x => G.mul h (G.mul x (G.inv h))
  have h_pres : ∀ h x, H.mem h → H.mem x → H.mem (act h x) :=
    fun h x hh hx => H.mul_mem hh (H.mul_mem hx (H.inv_mem hh))
  have h_one : ∀ x, H.mem x → act G.one x = x := by
    intro x _; dsimp only [act]; rw [G.inv_one, G.mul_one, G.one_mul]
  have h_mul : ∀ g h x, H.mem g → H.mem h → H.mem x → act (G.mul g h) x = act g (act h x) := by
    intro g h x _ _ _
    dsimp only [act]
    simp only [G.inv_mul, G.mul_assoc]
  have hpart := class_partition G H H.mem act h_pres h_one h_mul
  have horb1_iff : ∀ r : Fin n, isOrbRep H H.mem act r →
      (orbSize H act r = 1 ↔ (centerSub G H).mem r) := by
    intro r hr
    constructor
    · intro horb1
      refine ⟨hr.1, fun h hh => ?_⟩
      have hmem1 : (∃ g, H.mem g ∧ act g r = r) := ⟨G.one, H.one_mem, h_one r hr.1⟩
      have hmem2 : (∃ g, H.mem g ∧ act g r = act h r) := ⟨h, hh, rfl⟩
      have heq_r : act h r = r := Classical.byContradiction (fun hne => by
        have hcnt : countFin n (fun y => y = r ∨ y = act h r) ≤ orbSize H act r :=
          countFin_imp_le (fun y hy => by rcases hy with rfl | rfl; exact hmem1; exact hmem2)
        have h2 : countFin n (fun y => y = r ∨ y = act h r) = 2 := by
          have hbij := countFin_eq_of_bij (fun _ : Fin 2 => True) (fun y => y = r ∨ y = act h r)
            (fun i => if i.1 = 0 then r else act h r)
            (fun y => if y = r then ⟨0, by decide⟩ else ⟨1, by decide⟩)
            (fun i _ => by by_cases hi : i.1 = 0 <;> simp [hi])
            (fun _ _ => trivial)
            (fun i _ => by rcases i with ⟨i, hi⟩; match i with
              | 0 => change (if r = r then _ else _) = _; simp
              | 1 => change (if act h r = r then _ else _) = _; simp [hne]
              | _ + 2 => omega)
            (fun y hy => by rcases hy with rfl | rfl; simp; simp [hne])
          have htwo : countFin 2 (fun _ => True) = 2 := by
            unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
          rw [htwo] at hbij; exact hbij.symm
        omega)
      calc G.mul r h = G.mul (act h r) h := by rw [heq_r]
        _ = G.mul h (G.mul (G.mul r (G.inv h)) h) := by dsimp only [act]; rw [G.mul_assoc]
        _ = G.mul h r := by rw [G.mul_assoc r (G.inv h) h, G.inv_mul_cancel, G.mul_one]
    · intro ⟨_, hcomm⟩
      apply Eq.symm
      have heq : orbSize H act r = countFin n (fun y => y = r) := by
        apply countFin_congr; intro y
        constructor
        · intro ⟨g, hg, hgy⟩
          rw [← hgy]; dsimp only [act]
          rw [← G.mul_assoc, (hcomm g hg).symm, G.mul_assoc, G.mul_inv_cancel, G.mul_one]
        · intro hy; rw [hy]; exact ⟨G.one, H.one_mem, h_one r hr.1⟩
      rw [heq]; exact (countFin_eq_one_at r).symm
  have hrep_center : ∀ z : Fin n, (centerSub G H).mem z → isOrbRep H H.mem act z := by
    intro z ⟨hzH, hzC⟩
    refine ⟨hzH, fun g hg => ?_⟩
    have hact : act g z = z := by
      dsimp only [act]; rw [← G.mul_assoc, (hzC g hg).symm, G.mul_assoc, G.mul_inv_cancel, G.mul_one]
    rw [hact]; exact Nat.le_refl _
  have hsum_split : sumFin n (fun r => if isOrbRep H H.mem act r then orbSize H act r else 0) =
      subCard (centerSub G H) +
      sumFin n (fun r => if isOrbRep H H.mem act r ∧ ¬ (centerSub G H).mem r then orbSize H act r else 0) := by
    have hZ : subCard (centerSub G H) = sumFin n (fun r => if (centerSub G H).mem r then 1 else 0) :=
      sumFin_congr (fun r => by by_cases hz : (centerSub G H).mem r <;> simp [indNat, hz])
    rw [hZ, ← sumFin_add]
    apply sumFin_congr; intro r
    by_cases hz : (centerSub G H).mem r
    · have hrep : isOrbRep H H.mem act r := hrep_center r hz
      have horb1 := (horb1_iff r hrep).mpr hz
      have hnot : ¬ (isOrbRep H H.mem act r ∧ ¬ (centerSub G H).mem r) := fun ⟨_, h⟩ => h hz
      rw [my_ite_pos hrep, my_ite_pos hz, my_ite_neg hnot, horb1]
    · rw [my_ite_neg hz, Nat.zero_add]
      by_cases hrep : isOrbRep H H.mem act r
      · have hand : isOrbRep H H.mem act r ∧ ¬ (centerSub G H).mem r := ⟨hrep, hz⟩
        rw [my_ite_pos hrep, my_ite_pos hand]
      · have hand : ¬ (isOrbRep H H.mem act r ∧ ¬ (centerSub G H).mem r) := fun ⟨h, _⟩ => hrep h
        rw [my_ite_neg hrep, my_ite_neg hand]
  have hdvd_nonZ : 11 ∣ sumFin n (fun r => if isOrbRep H H.mem act r ∧ ¬ (centerSub G H).mem r then orbSize H act r else 0) := by
    apply dvd_sumFin; intro r
    by_cases hc : isOrbRep H H.mem act r ∧ ¬ (centerSub G H).mem r
    · rw [my_ite_pos hc]
      have host := orbit_stabilizer G H H.mem act h_one h_mul r hc.1.1
      rw [hH] at host
      have hdvd : orbSize H act r ∣ 11 ^ (k + 1) := ⟨_, host⟩
      rcases dvd_pow_11 hdvd with h1 | h11
      · exfalso; exact hc.2 ((horb1_iff r hc.1).mp h1)
      · exact h11
    · rw [my_ite_neg hc]; exact Nat.dvd_zero 11
  change subCard H = _ at hpart
  rw [hH, hsum_split] at hpart
  have hdvdH : 11 ∣ 11 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 11 _
  rw [hpart] at hdvdH
  exact (Nat.dvd_add_left hdvd_nonZ).mp hdvdH

-- Order of an element in a subgroup of 11-power order
theorem cycSub_card_eq_minPeriod {n : Nat} (G : FinGroup n) (w : Fin n)
    (d : Nat) (hd_pos : 0 < d) (hd1 : G.gpow w d = G.one)
    (hd_min : ∀ m : Nat, 0 < m → m < d → G.gpow w m ≠ G.one) :
    subCard (cycSub G w) = d := by
  have hd_le : d ≤ n := Classical.byContradiction (fun hlt => by
    -- Actually injective map Fin d -> Fin n proves d ≤ n!
    have hinj : ∀ i j : Fin d, G.gpow w i.1 = G.gpow w j.1 → i = j := by
      intro i j heq
      by_cases hij : i.1 < j.1
      · exfalso; apply hd_min (j.1 - i.1) (by omega) (by omega)
        apply G.mul_left_cancel (a := G.gpow w i.1)
        rw [← G.gpow_add, show i.1 + (j.1 - i.1) = j.1 by omega, G.mul_one, heq]
      · by_cases hji : j.1 < i.1
        · exfalso; apply hd_min (i.1 - j.1) (by omega) (by omega)
          apply G.mul_left_cancel (a := G.gpow w j.1)
          rw [← G.gpow_add, show j.1 + (i.1 - j.1) = i.1 by omega, G.mul_one, heq.symm]
        · exact Fin.ext (by omega)
    have hle := countFin_le_of_inj (fun _ : Fin d => True) (fun _ : Fin n => True)
      (fun i => G.gpow w i.1) (fun _ _ => trivial) (fun i j _ _ eq => hinj i j eq)
    have h1 : countFin d (fun _ => True) = d := by
      unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
    have h2 : countFin n (fun _ => True) = n := by
      unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
    omega)
  -- Now prove bijection between Fin d and cycSub G w!
  let idxOf : Fin n → Fin d := fun x =>
    if hx : ∃ t : Fin d, x = G.gpow w t.1 then Classical.choose hx else ⟨0, hd_pos⟩
  have hbij := countFin_eq_of_bij (fun _ : Fin d => True) (cycSub G w).mem
    (fun i => G.gpow w i.1) idxOf
    (fun i _ => ⟨i.1, rfl⟩)
    (fun _ _ => trivial)
    (fun i _ => by
      have hex : ∃ t : Fin d, G.gpow w i.1 = G.gpow w t.1 := ⟨i, rfl⟩
      have hch : idxOf (G.gpow w i.1) = Classical.choose hex := by
        dsimp only [idxOf]; exact my_dite_pos hex
      rw [hch]
      have hspec := (Classical.choose_spec hex).symm
      by_cases hlt : (Classical.choose hex).1 < i.1
      · exfalso; apply hd_min (i.1 - (Classical.choose hex).1) (by omega) (by omega)
        apply G.mul_left_cancel (a := G.gpow w (Classical.choose hex).1)
        rw [← G.gpow_add, show (Classical.choose hex).1 + (i.1 - (Classical.choose hex).1) = i.1 by omega,
            G.mul_one, hspec]
      · by_cases hgt : i.1 < (Classical.choose hex).1
        · exfalso; apply hd_min ((Classical.choose hex).1 - i.1) (by omega) (by omega)
          apply G.mul_left_cancel (a := G.gpow w i.1)
          rw [← G.gpow_add, show i.1 + ((Classical.choose hex).1 - i.1) = (Classical.choose hex).1 by omega,
              G.mul_one]
          exact hspec
        · exact Fin.ext (by omega))
    (fun x ⟨t, ht⟩ => by
      let r : Fin d := ⟨t % d, Nat.mod_lt _ hd_pos⟩
      have hrm : x = G.gpow w r.1 := by
        rw [ht]
        have hdiv : t = d * (t / d) + r.1 := (Nat.div_add_mod t d).symm
        rw [hdiv, G.gpow_add, G.gpow_mul, hd1, G.gpow_one_pow, G.one_mul]
      have hex : ∃ u : Fin d, x = G.gpow w u.1 := ⟨r, hrm⟩
      have hch : idxOf x = Classical.choose hex := by dsimp only [idxOf]; exact my_dite_pos hex
      rw [hch]; exact (Classical.choose_spec hex).symm)
  have h1 : countFin d (fun _ => True) = d := by
    unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
  rw [h1] at hbij; exact hbij.symm

theorem exists_order_11_in_sub {n m : Nat} (G : FinGroup n) (Z : SubG G)
    (hZ : subCard Z ∣ 11 ^ m) (hZ2 : 2 ≤ subCard Z) :
    ∃ z : Fin n, Z.mem z ∧ z ≠ G.one ∧ G.gpow z 11 = G.one ∧ subCard (cycSub G z) = 11 := by
  rcases exists_two_of_countFin_ge_two hZ2 G.one Z.one_mem with ⟨w, hwZ, hw1⟩
  have hex_fin : ∃ d : Fin (n + 1), 0 < d.1 ∧ G.gpow w d.1 = G.one :=
    Classical.byContradiction (fun hnone => by
      have hdistinct : ∀ i j : Fin (n + 1), G.gpow w i.1 = G.gpow w j.1 → i = j := by
        intro i j heq
        by_cases hlt : i.1 < j.1
        · exfalso; apply hnone
          refine ⟨⟨j.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2⟩, Nat.sub_pos_of_lt hlt, ?_⟩
          apply G.mul_left_cancel (a := G.gpow w i.1)
          rw [← G.gpow_add, show i.1 + (j.1 - i.1) = j.1 by omega, G.mul_one, heq]
        · by_cases hgt : j.1 < i.1
          · exfalso; apply hnone
            refine ⟨⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩, Nat.sub_pos_of_lt hgt, ?_⟩
            apply G.mul_left_cancel (a := G.gpow w j.1)
            rw [← G.gpow_add, show j.1 + (i.1 - j.1) = i.1 by omega, G.mul_one, heq.symm]
          · exact Fin.ext (by omega)
      have hle := countFin_le_of_inj (fun _ : Fin (n + 1) => True) (fun _ : Fin n => True)
        (fun i => G.gpow w i.1) (fun _ _ => trivial) (fun i j _ _ eq => hdistinct i j eq)
      have h1 : countFin (n + 1) (fun _ => True) = n + 1 := by
        unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
      have h2 : countFin n (fun _ => True) = n := by
        unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
      omega)
  let dFin := minFin (fun d : Fin (n + 1) => 0 < d.1 ∧ G.gpow w d.1 = G.one) hex_fin
  have hdSpec := minFin_spec (fun d : Fin (n + 1) => 0 < d.1 ∧ G.gpow w d.1 = G.one) hex_fin
  let d := dFin.1
  have hd_pos : 0 < d := hdSpec.1.1
  have hd1 : G.gpow w d = G.one := hdSpec.1.2
  have hd_min : ∀ t : Nat, 0 < t → t < d → G.gpow w t ≠ G.one := by
    intro t htpos htlt hwt
    have hlt := hdSpec.2 ⟨t, by have := dFin.2; dsimp only [d] at htlt; omega⟩ ⟨htpos, hwt⟩
    dsimp only [d] at hlt; omega
  have hC_card : subCard (cycSub G w) = d := cycSub_card_eq_minPeriod G w d hd_pos hd1 hd_min
  have hC_le : ∀ x, (cycSub G w).mem x → Z.mem x := fun x ⟨t, ht⟩ => by rw [ht]; exact Z.gpow_mem hwZ t
  have hC_dvd := subCard_dvd_of_le hC_le
  have hd_dvd_pow : d ∣ 11 ^ m := Nat.dvd_trans ⟨_, by rw [← hC_card, hC_dvd, Nat.mul_comm]⟩ hZ
  have hd_ne1 : d ≠ 1 := by
    intro h1; have := hd1; rw [h1, G.gpow_one] at this; exact hw1 this
  rcases dvd_pow_11 hd_dvd_pow with h1 | hd11
  · exact absurd h1 hd_ne1
  · rcases hd11 with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      have : q ≠ 0 := fun h0 => by rw [h0, Nat.mul_zero] at hq; omega
      exact Nat.pos_of_ne_zero this
    have hq_lt : q < d := by omega
    let z := G.gpow w q
    have hzZ : Z.mem z := Z.gpow_mem hwZ q
    have hz1 : z ≠ G.one := hd_min q hq_pos hq_lt
    have hz11 : G.gpow z 11 = G.one := by
      dsimp only [z]; rw [← G.gpow_mul, Nat.mul_comm q 11, ← hq, hd1]
    have hz_min : ∀ t : Nat, 0 < t → t < 11 → G.gpow z t ≠ G.one := by
      intro t htpos htlt hzt
      dsimp only [z] at hzt
      rw [← G.gpow_mul] at hzt
      have hqt_pos : 0 < q * t := Nat.mul_pos hq_pos htpos
      have hqt_lt : q * t < d := by
        rw [hq]; exact Nat.mul_lt_mul_of_pos_right (by omega : t < 11) hq_pos |> fun h => by rw [Nat.mul_comm] at h; exact h
      exact hd_min (q * t) hqt_pos hqt_lt hzt
    exact ⟨z, hzZ, hz1, hz11, cycSub_card_eq_minPeriod G z 11 (by decide) hz11 hz_min⟩

def triNat : Nat → Nat
  | 0 => 0
  | m + 1 => triNat m + m

theorem triNat_11 : triNat 11 = 55 := by decide

-- Commutator power identity in H when [b, a] is central
theorem gpow_comm_central {n : Nat} (G : FinGroup n) (a b c : Fin n)
    (hba : G.mul b a = G.mul (G.mul a b) c)
    (hca : G.mul c a = G.mul a c) (hcb : G.mul c b = G.mul b c) :
    (∀ m : Nat, G.mul b (G.gpow a m) = G.mul (G.mul (G.gpow a m) b) (G.gpow c m)) ∧
    (∀ m : Nat, G.mul (G.gpow b m) a = G.mul (G.mul a (G.gpow b m)) (G.gpow c m)) ∧
    (∀ m : Nat, G.gpow (G.mul a b) m = G.mul (G.mul (G.gpow a m) (G.gpow b m)) (G.gpow c (triNat m))) := by
  have hba_pow : ∀ m : Nat, G.mul b (G.gpow a m) = G.mul (G.mul (G.gpow a m) b) (G.gpow c m) := by
    intro m; induction m with
    | zero => simp [FinGroup.gpow, G.mul_one, G.one_mul]
    | succ m ih =>
      calc G.mul b (G.gpow a (m + 1))
          = G.mul (G.mul b (G.gpow a m)) a := by rw [FinGroup.gpow, G.mul_assoc]
        _ = G.mul (G.mul (G.mul (G.gpow a m) b) (G.gpow c m)) a := by rw [ih]
        _ = G.mul (G.mul (G.gpow a m) b) (G.mul (G.gpow c m) a) := G.mul_assoc _ _ _
        _ = G.mul (G.mul (G.gpow a m) b) (G.mul a (G.gpow c m)) := by
            have hc := G.gpow_comm_of_comm hca m 1
            rw [G.gpow_one] at hc; rw [hc]
        _ = G.mul (G.mul (G.gpow a m) (G.mul b a)) (G.gpow c m) := by
            rw [← G.mul_assoc (G.mul (G.gpow a m) b), G.mul_assoc (G.gpow a m) b a]
        _ = G.mul (G.mul (G.gpow a m) (G.mul (G.mul a b) c)) (G.gpow c m) := by rw [hba]
        _ = G.mul (G.mul (G.gpow a (m + 1)) b) (G.mul c (G.gpow c m)) := by
            dsimp only [FinGroup.gpow]; simp only [G.mul_assoc]
        _ = G.mul (G.mul (G.gpow a (m + 1)) b) (G.gpow c (m + 1)) := by
            have hcc : G.mul c (G.gpow c m) = G.mul (G.gpow c m) c := by
              have hc := G.gpow_comm_of_comm (a := c) (b := c) rfl 1 m
              rw [G.gpow_one] at hc; exact hc
            rw [hcc]; rfl
  have hbm_a : ∀ m : Nat, G.mul (G.gpow b m) a = G.mul (G.mul a (G.gpow b m)) (G.gpow c m) := by
    intro m; induction m with
    | zero => simp [FinGroup.gpow, G.one_mul, G.mul_one]
    | succ m ih =>
      calc G.mul (G.gpow b (m + 1)) a
          = G.mul (G.gpow b m) (G.mul b a) := by rw [FinGroup.gpow, G.mul_assoc]
        _ = G.mul (G.gpow b m) (G.mul (G.mul a b) c) := by rw [hba]
        _ = G.mul (G.mul (G.mul (G.gpow b m) a) b) c := by rw [← G.mul_assoc, ← G.mul_assoc]
        _ = G.mul (G.mul (G.mul (G.mul a (G.gpow b m)) (G.gpow c m)) b) c := by rw [ih]
        _ = G.mul (G.mul a (G.gpow b m)) (G.mul (G.mul (G.gpow c m) b) c) := by
            rw [G.mul_assoc (G.mul a (G.gpow b m)) (G.gpow c m) b, G.mul_assoc]
        _ = G.mul (G.mul a (G.gpow b m)) (G.mul (G.mul b (G.gpow c m)) c) := by
            have hc := G.gpow_comm_of_comm hcb m 1
            rw [G.gpow_one] at hc; rw [hc]
        _ = G.mul (G.mul a (G.gpow b (m + 1))) (G.gpow c (m + 1)) := by
            simp only [FinGroup.gpow, G.mul_assoc]
  refine ⟨hba_pow, hbm_a, fun m => ?_⟩
  induction m with
  | zero => simp [FinGroup.gpow, triNat, G.one_mul]
  | succ m ih =>
    have h1 : G.mul (G.gpow b m) a = G.mul (G.mul a (G.gpow b m)) (G.gpow c m) := hbm_a m
    have hc_b : G.mul (G.gpow c (triNat m)) (G.gpow a 1) = G.mul (G.gpow a 1) (G.gpow c (triNat m)) :=
      G.gpow_comm_of_comm hca (triNat m) 1
    have hc_bm : G.mul (G.gpow c (triNat m)) b = G.mul b (G.gpow c (triNat m)) := by
      have h := G.gpow_comm_of_comm hcb (triNat m) 1
      rw [G.gpow_one] at h; exact h
    have hc_m_b : G.mul (G.gpow c m) b = G.mul b (G.gpow c m) := by
      have h := G.gpow_comm_of_comm hcb m 1
      rw [G.gpow_one] at h; exact h
    rw [G.gpow_one] at hc_b
    calc G.gpow (G.mul a b) (m + 1)
        = G.mul (G.gpow (G.mul a b) m) (G.mul a b) := rfl
      _ = G.mul (G.mul (G.mul (G.gpow a m) (G.gpow b m)) (G.gpow c (triNat m))) (G.mul a b) := by rw [ih]
      _ = G.mul (G.mul (G.gpow a m) (G.gpow b m)) (G.mul (G.mul (G.gpow c (triNat m)) a) b) := by
          rw [G.mul_assoc, ← G.mul_assoc (G.gpow c (triNat m)) a b]
      _ = G.mul (G.mul (G.gpow a m) (G.gpow b m)) (G.mul (G.mul a (G.gpow c (triNat m))) b) := by
          rw [hc_b]
      _ = G.mul (G.mul (G.gpow a m) (G.mul (G.gpow b m) a)) (G.mul (G.gpow c (triNat m)) b) := by
          simp only [G.mul_assoc]
      _ = G.mul (G.mul (G.gpow a m) (G.mul (G.mul a (G.gpow b m)) (G.gpow c m))) (G.mul b (G.gpow c (triNat m))) := by
          rw [h1, hc_bm]
      _ = G.mul (G.mul (G.gpow a (m + 1)) (G.gpow b m)) (G.mul (G.gpow c m) (G.mul b (G.gpow c (triNat m)))) := by
          simp only [FinGroup.gpow, G.mul_assoc]
      _ = G.mul (G.mul (G.gpow a (m + 1)) (G.gpow b m)) (G.mul (G.mul b (G.gpow c m)) (G.gpow c (triNat m))) := by
          rw [← G.mul_assoc (G.gpow c m) b _, hc_m_b]
      _ = G.mul (G.mul (G.gpow a (m + 1)) (G.gpow b (m + 1))) (G.gpow c (triNat (m + 1))) := by
          have hc_pow : G.mul (G.gpow c m) (G.gpow c (triNat m)) = G.gpow c (triNat m + m) := by
            rw [← G.gpow_add, Nat.add_comm m (triNat m)]
          change _ = G.mul (G.mul (G.gpow a (m + 1)) (G.mul (G.gpow b m) b)) (G.gpow c (triNat m + m))
          rw [← hc_pow]; simp only [G.mul_assoc]

theorem gpow_11_mul_of_central_comm {n : Nat} (G : FinGroup n) (a b c : Fin n)
    (hba : G.mul b a = G.mul (G.mul a b) c)
    (hca : G.mul c a = G.mul a c) (hcb : G.mul c b = G.mul b c)
    (hc11 : G.gpow c 11 = G.one) :
    G.gpow (G.mul a b) 11 = G.mul (G.gpow a 11) (G.gpow b 11) := by
  have h := (gpow_comm_central G a b c hba hca hcb).2.2 11
  rw [triNat_11, show (55 : Nat) = 11 * 5 by decide, G.gpow_mul, hc11, G.gpow_one_pow, G.mul_one] at h
  exact h

theorem dvd_mul_11_prime {a b : Nat} (h : 11 ∣ a * b) : 11 ∣ a ∨ 11 ∣ b := by
  have hfin : ∀ x y : Fin 11, (x.1 * y.1) % 11 = 0 → x.1 = 0 ∨ y.1 = 0 := by decide
  have hm : (a * b) % 11 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hm
  rcases hfin ⟨a % 11, Nat.mod_lt a (by decide)⟩ ⟨b % 11, Nat.mod_lt b (by decide)⟩ hm with ha | hb
  · left; exact Nat.dvd_of_mod_eq_zero ha
  · right; exact Nat.dvd_of_mod_eq_zero hb

theorem dvd_pow11_ex : ∀ k d : Nat, d ∣ 11 ^ k → ∃ j : Nat, j ≤ k ∧ d = 11 ^ j := by
  intro k
  induction k with
  | zero =>
    intro d hd
    rw [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl 0, Nat.dvd_one.mp hd⟩
  | succ k ih =>
    intro d hd
    have hdiv := dvd_pow_11 hd
    rcases hdiv with rfl | ⟨q, hq⟩
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · rw [hq, Nat.pow_succ, Nat.mul_comm (11 ^ k) 11] at hd
      have hqd : q ∣ 11 ^ k := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 11)).mp hd
      rcases ih q hqd with ⟨j, hjk, rfl⟩
      refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
      rw [hq, Nat.pow_succ, Nat.mul_comm]

theorem pow11_dvd_of_not_dvd {c : Nat} (h11 : ¬ (11 ∣ c)) :
    ∀ k a : Nat, 11 ^ k ∣ c * a → 11 ^ k ∣ a := by
  intro k
  induction k with
  | zero => intro _ _; rw [Nat.pow_zero]; exact Nat.one_dvd _
  | succ k ih =>
    intro a h
    rw [Nat.pow_succ] at h
    have h11ca : 11 ∣ c * a := Nat.dvd_trans (Nat.dvd_mul_left 11 (11 ^ k)) h
    have h11a : 11 ∣ a := by
      rcases dvd_mul_11_prime h11ca with hc | ha
      · exact absurd hc h11
      · exact ha
    rcases h11a with ⟨q, rfl⟩
    rw [show c * (11 * q) = (c * q) * 11 by rw [Nat.mul_left_comm, Nat.mul_comm 11 (c * q)]] at h
    have hkd : 11 ^ k ∣ c * q := (Nat.mul_dvd_mul_iff_right (by decide : 0 < 11)).mp h
    have hkq := ih q hkd
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left 11 hkq

theorem subCard_lt_of_not_mem {n : Nat} {G : FinGroup n} {K H : SubG G}
    (hle : ∀ x, K.mem x → H.mem x) (w : Fin n) (hwH : H.mem w) (hwK : ¬ K.mem w) :
    subCard K < subCard H := by
  have h1 : countFin n (fun x => K.mem x ∨ x = w) ≤ subCard H :=
    countFin_imp_le (fun x hx => by rcases hx with hx | rfl; exact hle x hx; exact hwH)
  have h2 : countFin n (fun x => K.mem x ∨ x = w) = subCard K + 1 := by
    have heq : sumFin n (fun x => indNat (K.mem x ∨ x = w)) =
        sumFin n (fun x => indNat (K.mem x) + indNat (x = w)) := by
      apply sumFin_congr; intro x
      by_cases hkx : K.mem x
      · have hne : x ≠ w := fun h => by subst h; exact hwK hkx
        rw [indNat_true (Or.inl hkx), indNat_true hkx, indNat_false hne, Nat.add_zero]
      · rw [indNat_false hkx, Nat.zero_add]
        by_cases hxw : x = w
        · rw [indNat_true (Or.inr hxw), indNat_true hxw]
        · have hn : ¬ (K.mem x ∨ x = w) := fun h => by rcases h with h | h; exact hkx h; exact hxw h
          rw [indNat_false hn, indNat_false hxw]
    unfold subCard countFin
    rw [heq, sumFin_add, show sumFin n (fun x => indNat (x = w)) = 1 from countFin_eq_one_at w]
  omega

theorem sub_eq_of_subCard_eq {n : Nat} {G : FinGroup n} {K H : SubG G}
    (hle : ∀ x, K.mem x → H.mem x) (hcard : subCard K = subCard H) :
    ∀ x : Fin n, H.mem x → K.mem x := by
  intro x hx
  exact Classical.byContradiction (fun hnk => by
    have hlt := subCard_lt_of_not_mem hle x hx hnk
    omega)

theorem elem_order_pow11 {n k : Nat} (G : FinGroup n) (H : SubG G)
    (hH : subCard H = 11 ^ k) (w : Fin n) (hw : H.mem w) :
    ∃ e : Nat, e ≤ k ∧
      subCard (cycSub G w) = 11 ^ e ∧
      G.gpow w (11 ^ e) = G.one ∧
      (∀ t : Nat, 0 < t → t < 11 ^ e → G.gpow w t ≠ G.one) ∧
      (∀ m : Nat, G.gpow w m = G.one ↔ 11 ^ e ∣ m) ∧
      (∀ x : Fin n, (cycSub G w).mem x ↔ ∃ t : Nat, t < 11 ^ e ∧ x = G.gpow w t) := by
  have hex_fin : ∃ d : Fin (n + 1), 0 < d.1 ∧ G.gpow w d.1 = G.one :=
    Classical.byContradiction (fun hnone => by
      have hdistinct : ∀ i j : Fin (n + 1), G.gpow w i.1 = G.gpow w j.1 → i = j := by
        intro i j heq
        by_cases hlt : i.1 < j.1
        · exfalso; apply hnone
          refine ⟨⟨j.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) j.2⟩, Nat.sub_pos_of_lt hlt, ?_⟩
          apply G.mul_left_cancel (a := G.gpow w i.1)
          rw [← G.gpow_add, show i.1 + (j.1 - i.1) = j.1 by omega, G.mul_one, heq]
        · by_cases hgt : j.1 < i.1
          · exfalso; apply hnone
            refine ⟨⟨i.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 j.1) i.2⟩, Nat.sub_pos_of_lt hgt, ?_⟩
            apply G.mul_left_cancel (a := G.gpow w j.1)
            rw [← G.gpow_add, show j.1 + (i.1 - j.1) = i.1 by omega, G.mul_one, heq.symm]
          · exact Fin.ext (by omega)
      have hle := countFin_le_of_inj (fun _ : Fin (n + 1) => True) (fun _ : Fin n => True)
        (fun i => G.gpow w i.1) (fun _ _ => trivial) (fun i j _ _ eq => hdistinct i j eq)
      have h1 : countFin (n + 1) (fun _ => True) = n + 1 := by
        unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
      have h2 : countFin n (fun _ => True) = n := by
        unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
      omega)
  let dFin := minFin (fun d : Fin (n + 1) => 0 < d.1 ∧ G.gpow w d.1 = G.one) hex_fin
  have hdSpec := minFin_spec (fun d : Fin (n + 1) => 0 < d.1 ∧ G.gpow w d.1 = G.one) hex_fin
  let d := dFin.1
  have hd_pos : 0 < d := hdSpec.1.1
  have hd1 : G.gpow w d = G.one := hdSpec.1.2
  have hd_min : ∀ t : Nat, 0 < t → t < d → G.gpow w t ≠ G.one := by
    intro t htpos htlt hwt
    have hlt := hdSpec.2 ⟨t, by have := dFin.2; dsimp only [d] at htlt; omega⟩ ⟨htpos, hwt⟩
    dsimp only [d] at hlt; omega
  have hC_card : subCard (cycSub G w) = d := cycSub_card_eq_minPeriod G w d hd_pos hd1 hd_min
  have hC_le : ∀ x, (cycSub G w).mem x → H.mem x := fun x ⟨t, ht⟩ => by rw [ht]; exact H.gpow_mem hw t
  have hC_dvd := subCard_dvd_of_le hC_le
  rw [hH] at hC_dvd
  have hd_dvd : d ∣ 11 ^ k := ⟨_, by rw [← hC_card, hC_dvd, Nat.mul_comm]⟩
  rcases dvd_pow11_ex k d hd_dvd with ⟨e, hek, hed⟩
  have hiff : ∀ m : Nat, G.gpow w m = G.one ↔ d ∣ m := by
    intro m
    constructor
    · intro hm
      let r := m % d
      have hdiv : m = d * (m / d) + r := (Nat.div_add_mod m d).symm
      rw [hdiv, G.gpow_add, G.gpow_mul, hd1, G.gpow_one_pow, G.one_mul] at hm
      have hr0 : r = 0 := Classical.byContradiction (fun hrne =>
        hd_min r (Nat.pos_of_ne_zero hrne) (Nat.mod_lt m hd_pos) hm)
      exact Nat.dvd_of_mod_eq_zero hr0
    · intro ⟨q, hq⟩; rw [hq, G.gpow_mul, hd1, G.gpow_one_pow]
  have hmem : ∀ x : Fin n, (cycSub G w).mem x ↔ ∃ t : Nat, t < d ∧ x = G.gpow w t := by
    intro x
    constructor
    · intro ⟨t, ht⟩
      refine ⟨t % d, Nat.mod_lt t hd_pos, ?_⟩
      rw [ht]
      have hdiv : t = d * (t / d) + (t % d) := (Nat.div_add_mod t d).symm
      calc G.gpow w t = G.gpow w (d * (t / d) + (t % d)) := by rw [← hdiv]
        _ = G.gpow w (t % d) := by rw [G.gpow_add, G.gpow_mul, hd1, G.gpow_one_pow, G.one_mul]
    · intro ⟨t, _, ht⟩; exact ⟨t, ht⟩
  refine ⟨e, hek, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hed]; exact hC_card
  · rw [← hed]; exact hd1
  · rw [← hed]; exact hd_min
  · rw [← hed]; exact hiff
  · rw [← hed]; exact hmem

theorem exists_pow11_mem_of_not_mem {n k : Nat} (G : FinGroup n) (H K : SubG G)
    (hH : subCard H = 11 ^ k) (w : Fin n) (hwH : H.mem w) (hwK : ¬ K.mem w) :
    ∃ b : Fin n, ∃ m : Nat, b = G.gpow w m ∧ H.mem b ∧ ¬ K.mem b ∧ K.mem (G.gpow b 11) := by
  rcases elem_order_pow11 G H hH w hwH with ⟨e, hek, _, hwe, _, _, _⟩
  have hwk : G.gpow w (11 ^ k) = G.one := by
    have hkd : 11 ^ e ∣ 11 ^ k := by
      rw [show k = e + (k - e) by omega, Nat.pow_add]; exact Nat.dvd_mul_right _ _
    rcases hkd with ⟨q, hq⟩
    rw [hq, G.gpow_mul, hwe, G.gpow_one_pow]
  have hex : ∃ t : Fin (k + 1), K.mem (G.gpow w (11 ^ t.1)) :=
    ⟨⟨k, Nat.lt_succ_self k⟩, by rw [hwk]; exact K.one_mem⟩
  let tFin := minFin (fun t : Fin (k + 1) => K.mem (G.gpow w (11 ^ t.1))) hex
  have htSpec := minFin_spec (fun t : Fin (k + 1) => K.mem (G.gpow w (11 ^ t.1))) hex
  have ht0 : tFin.1 ≠ 0 := by
    intro h0
    have hm := htSpec.1
    rw [h0, Nat.pow_zero, G.gpow_one] at hm
    exact hwK hm
  have ht_pos : 0 < tFin.1 := Nat.pos_of_ne_zero ht0
  let b := G.gpow w (11 ^ (tFin.1 - 1))
  have hbH : H.mem b := H.gpow_mem hwH _
  have hbK : ¬ K.mem b := by
    intro hbm
    have hlt2 : tFin.1 - 1 < k + 1 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) tFin.2
    have hlt := htSpec.2 ⟨tFin.1 - 1, hlt2⟩ hbm
    have hlt3 : tFin.1 - 1 < tFin.1 := Nat.sub_lt ht_pos (by decide)
    exact Nat.not_le_of_lt hlt3 hlt
  have hb11 : K.mem (G.gpow b 11) := by
    dsimp only [b]
    rw [← G.gpow_mul, ← Nat.pow_succ]
    have hteq : (tFin.1 - 1).succ = tFin.1 := Nat.succ_pred_eq_of_pos ht_pos
    rw [hteq]
    exact htSpec.1
  exact ⟨b, 11 ^ (tFin.1 - 1), rfl, hbH, hbK, hb11⟩

theorem inj_Fin_surj {M : Nat} (f : Fin M → Fin M)
    (hinj : ∀ x y : Fin M, f x = f y → x = y) :
    ∀ y0 : Fin M, ∃ x : Fin M, f x = y0 := by
  intro y0
  exact Classical.byContradiction (fun hnone => by
    have hle := countFin_le_of_inj (fun _ : Fin M => True) (fun y : Fin M => y ≠ y0)
      f (fun x _ hx => hnone ⟨x, hx⟩) (fun x y _ _ eq => hinj x y eq)
    have hM : countFin M (fun _ : Fin M => True) = M := by
      unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
    have h1 : countFin M (fun y : Fin M => y ≠ y0) + 1 = M := by
      have hadd : sumFin M (fun y => indNat (y ≠ y0) + indNat (y = y0)) =
          sumFin M (fun _ => indNat True) := by
        apply sumFin_congr; intro y
        by_cases hy : y = y0
        · rw [indNat_false (fun h => h hy), indNat_true hy, indNat_true trivial]
        · rw [indNat_true hy, indNat_false hy, indNat_true trivial]
      have hM' : sumFin M (fun _ => indNat True) = M := hM
      unfold countFin at hle ⊢
      rw [hM', sumFin_add, countFin_eq_one_at y0] at hadd
      exact hadd
    omega)

theorem mod_pow11_mul_inv {j c : Nat} (hc : ¬ (11 ∣ c)) :
    ∃ s : Nat, (c * s) % (11 ^ j) = 1 % (11 ^ j) := by
  by_cases hj : j = 0
  · subst hj; exact ⟨0, by simp⟩
  · have hpos : 0 < 11 ^ j := pow_11_pos j
    let f : Fin (11 ^ j) → Fin (11 ^ j) := fun x => ⟨(c * x.1) % (11 ^ j), Nat.mod_lt _ hpos⟩
    have hinj : ∀ x y : Fin (11 ^ j), f x = f y → x = y := by
      intro x y hxy
      have hmod : (c * x.1) % (11 ^ j) = (c * y.1) % (11 ^ j) := Fin.mk.inj hxy
      by_cases hlt : x.1 < y.1
      · have hdvd : 11 ^ j ∣ c * (y.1 - x.1) := by
          have hsub : c * y.1 - c * x.1 = c * (y.1 - x.1) := (Nat.mul_sub_left_distrib c y.1 x.1).symm
          have hle : c * x.1 ≤ c * y.1 := Nat.mul_le_mul_left c (Nat.le_of_lt hlt)
          have hdivx : c * x.1 = 11 ^ j * (c * x.1 / 11 ^ j) + (c * x.1 % 11 ^ j) := (Nat.div_add_mod _ _).symm
          have hdivy : c * y.1 = 11 ^ j * (c * y.1 / 11 ^ j) + (c * y.1 % 11 ^ j) := (Nat.div_add_mod _ _).symm
          have hq : c * x.1 / 11 ^ j ≤ c * y.1 / 11 ^ j := Nat.div_le_div_right hle
          rw [← hsub]
          refine ⟨c * y.1 / 11 ^ j - c * x.1 / 11 ^ j, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdvd2 := pow11_dvd_of_not_dvd hc j _ hdvd
        have hpos2 : 0 < y.1 - x.1 := by omega
        have hle2 := Nat.le_of_dvd hpos2 hdvd2
        omega
      · by_cases hgt : y.1 < x.1
        · have hdvd : 11 ^ j ∣ c * (x.1 - y.1) := by
            have hsub : c * x.1 - c * y.1 = c * (x.1 - y.1) := (Nat.mul_sub_left_distrib c x.1 y.1).symm
            have hle : c * y.1 ≤ c * x.1 := Nat.mul_le_mul_left c (Nat.le_of_lt hgt)
            have hdivx : c * x.1 = 11 ^ j * (c * x.1 / 11 ^ j) + (c * x.1 % 11 ^ j) := (Nat.div_add_mod _ _).symm
            have hdivy : c * y.1 = 11 ^ j * (c * y.1 / 11 ^ j) + (c * y.1 % 11 ^ j) := (Nat.div_add_mod _ _).symm
            have hq : c * y.1 / 11 ^ j ≤ c * x.1 / 11 ^ j := Nat.div_le_div_right hle
            rw [← hsub]
            refine ⟨c * x.1 / 11 ^ j - c * y.1 / 11 ^ j, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have hdvd2 := pow11_dvd_of_not_dvd hc j _ hdvd
          have hpos2 : 0 < x.1 - y.1 := by omega
          have hle2 := Nat.le_of_dvd hpos2 hdvd2
          omega
        · exact Fin.ext (by omega)
    rcases inj_Fin_surj f hinj ⟨1 % (11 ^ j), Nat.mod_lt _ hpos⟩ with ⟨x, hx⟩
    exact ⟨x.1, Fin.mk.inj hx⟩

theorem cyclic_pow11_mem_of_order_le {n j : Nat} (G : FinGroup n) (w : Fin n)
    (hw_pow : G.gpow w (11 ^ j) = G.one)
    (hw_iff : ∀ m : Nat, G.gpow w m = G.one ↔ 11 ^ j ∣ m)
    {u v : Fin n} (hu : (cycSub G w).mem u) (hv : (cycSub G w).mem v)
    (eu ev : Nat)
    (hu_ord : ∀ m : Nat, G.gpow u m = G.one ↔ 11 ^ eu ∣ m)
    (hv_ord : ∀ m : Nat, G.gpow v m = G.one ↔ 11 ^ ev ∣ m)
    (hle : eu ≤ ev) :
    ∃ s : Nat, u = G.gpow v s := by
  rcases hu with ⟨mu, hmu⟩
  rcases hv with ⟨mv, hmv⟩
  have h_pow_le : ∀ a b : Nat, 11 ^ a ≤ 11 ^ b → a ≤ b := by
    intro a b hab
    exact Classical.byContradiction (fun hlt => by
      have hgt : b + 1 ≤ a := by omega
      have h11 : 11 ^ (b + 1) ≤ 11 ^ a := Nat.pow_le_pow_right (by decide) hgt
      rw [Nat.pow_succ] at h11
      have hpb := pow_11_pos b
      omega)
  have splitPow : ∀ (m : Nat), m % (11 ^ j) ≠ 0 →
      ∃ r c : Nat, r < j ∧ ¬ (11 ∣ c) ∧ m % (11 ^ j) = 11 ^ r * c := by
    intro m hm0
    have hm_pos : 0 < m % (11 ^ j) := Nat.pos_of_ne_zero hm0
    have hm_lt : m % (11 ^ j) < 11 ^ j := Nat.mod_lt m (pow_11_pos j)
    -- Find largest r < j such that 11^r ∣ m % 11^j
    have hex_r : ∃ t : Fin (j + 1), ¬ (11 ^ t.1 ∣ m % (11 ^ j)) := by
      refine ⟨⟨j, Nat.lt_succ_self j⟩, ?_⟩
      intro hdvd
      dsimp only at hdvd
      have hle' := Nat.le_of_dvd hm_pos hdvd
      omega
    let tFin := minFin (fun t : Fin (j + 1) => ¬ (11 ^ t.1 ∣ m % (11 ^ j))) hex_r
    have htSpec := minFin_spec (fun t : Fin (j + 1) => ¬ (11 ^ t.1 ∣ m % (11 ^ j))) hex_r
    have ht0 : tFin.1 ≠ 0 := by
      intro h0
      have h1 := htSpec.1
      rw [h0, Nat.pow_zero] at h1
      exact h1 (Nat.one_dvd _)
    let r := tFin.1 - 1
    have ht_pos : 0 < tFin.1 := Nat.pos_of_ne_zero ht0
    have hr_lt : r < j := by have ht2 := tFin.2; dsimp only [r]; omega
    have hr_dvd : 11 ^ r ∣ m % (11 ^ j) := Classical.byContradiction (fun hnd => by
      have hr2 : r < j + 1 := Nat.lt_trans hr_lt (Nat.lt_succ_self j)
      have hle' := htSpec.2 ⟨r, hr2⟩ hnd
      have hlt_r : r < tFin.1 := Nat.sub_lt ht_pos (by decide)
      exact Nat.not_le_of_lt hlt_r hle')
    rcases hr_dvd with ⟨c, hc⟩
    have hc11 : ¬ (11 ∣ c) := by
      intro h11c
      rcases h11c with ⟨q, rfl⟩
      have hnot_r1 : ¬ (11 ^ (r + 1) ∣ m % (11 ^ j)) := by
        have htr : r + 1 = tFin.1 := Nat.sub_add_cancel ht_pos
        rw [htr]; exact htSpec.1
      apply hnot_r1
      rw [hc, Nat.pow_succ]
      exact ⟨q, by rw [Nat.mul_assoc]⟩
    exact ⟨r, c, hr_lt, hc11, hc⟩
  by_cases heu0 : eu = 0
  · subst heu0
    have hu1 : u = G.one := by
      have h := (hu_ord 1).mpr (by rw [Nat.pow_zero]; exact Nat.one_dvd 1)
      rw [G.gpow_one] at h; exact h
    exact ⟨0, by rw [hu1]; rfl⟩
  · have hm_u0 : mu % (11 ^ j) ≠ 0 := by
      intro h0
      have hdvd : 11 ^ j ∣ mu := Nat.dvd_of_mod_eq_zero h0
      have h1 : G.gpow w mu = G.one := (hw_iff mu).mpr hdvd
      rw [← hmu] at h1
      have h11 := (hu_ord 1).mp (by rw [G.gpow_one]; exact h1)
      have hgt : 1 < 11 ^ eu := by
        cases eu with
        | zero => exact absurd rfl heu0
        | succ e' => rw [Nat.pow_succ]; have := pow_11_pos e'; omega
      have hle' := Nat.le_of_dvd (by decide) h11
      omega
    have hev0 : ev ≠ 0 := by omega
    have hm_v0 : mv % (11 ^ j) ≠ 0 := by
      intro h0
      have hdvd : 11 ^ j ∣ mv := Nat.dvd_of_mod_eq_zero h0
      have h1 : G.gpow w mv = G.one := (hw_iff mv).mpr hdvd
      rw [← hmv] at h1
      have h11 := (hv_ord 1).mp (by rw [G.gpow_one]; exact h1)
      have hgt : 1 < 11 ^ ev := by
        cases ev with
        | zero => exact absurd rfl hev0
        | succ e' => rw [Nat.pow_succ]; have := pow_11_pos e'; omega
      have hle' := Nat.le_of_dvd (by decide) h11
      omega
    have hu_mod : u = G.gpow w (mu % (11 ^ j)) := by
      rw [hmu]
      have hdiv : mu = 11 ^ j * (mu / 11 ^ j) + mu % 11 ^ j := (Nat.div_add_mod mu (11 ^ j)).symm
      calc G.gpow w mu = G.gpow w (11 ^ j * (mu / 11 ^ j) + mu % 11 ^ j) := by rw [← hdiv]
        _ = G.gpow w (mu % 11 ^ j) := by rw [G.gpow_add, G.gpow_mul, hw_pow, G.gpow_one_pow, G.one_mul]
    have hv_mod : v = G.gpow w (mv % (11 ^ j)) := by
      rw [hmv]
      have hdiv : mv = 11 ^ j * (mv / 11 ^ j) + mv % 11 ^ j := (Nat.div_add_mod mv (11 ^ j)).symm
      calc G.gpow w mv = G.gpow w (11 ^ j * (mv / 11 ^ j) + mv % 11 ^ j) := by rw [← hdiv]
        _ = G.gpow w (mv % 11 ^ j) := by rw [G.gpow_add, G.gpow_mul, hw_pow, G.gpow_one_pow, G.one_mul]
    rcases splitPow mu hm_u0 with ⟨ru, cu, hru_lt, hcu_11, hmu_eq⟩
    rcases splitPow mv hm_v0 with ⟨rv, cv, hrv_lt, hcv_11, hmv_eq⟩
    have hru_ord : ru + eu = j := by
      have h1 : G.gpow u (11 ^ (j - ru)) = G.one := by
        rw [hu_mod, ← G.gpow_mul, hmu_eq,
            show 11 ^ ru * cu * 11 ^ (j - ru) = (11 ^ ru * 11 ^ (j - ru)) * cu by
              rw [Nat.mul_assoc, Nat.mul_comm cu (11 ^ (j - ru)), ← Nat.mul_assoc],
            ← Nat.pow_add, show ru + (j - ru) = j by omega]
        exact (hw_iff _).mpr ⟨cu, rfl⟩
      have hd1 := (hu_ord (11 ^ (j - ru))).mp h1
      have h2 : G.gpow u (11 ^ eu) = G.one := (hu_ord (11 ^ eu)).mpr (Nat.dvd_refl _)
      rw [hu_mod, ← G.gpow_mul, hmu_eq, hw_iff] at h2
      have h2' : 11 ^ j ∣ cu * (11 ^ ru * 11 ^ eu) := by
        rw [show cu * (11 ^ ru * 11 ^ eu) = 11 ^ ru * cu * 11 ^ eu by
              rw [← Nat.mul_assoc, Nat.mul_comm cu (11 ^ ru)]]; exact h2
      have hd2 := pow11_dvd_of_not_dvd hcu_11 j _ h2'
      rw [← Nat.pow_add] at hd2
      have a1 := h_pow_le _ _ (Nat.le_of_dvd (pow_11_pos (j - ru)) hd1)
      have a2 := h_pow_le _ _ (Nat.le_of_dvd (pow_11_pos (ru + eu)) hd2)
      omega
    have hrv_ord : rv + ev = j := by
      have h1 : G.gpow v (11 ^ (j - rv)) = G.one := by
        rw [hv_mod, ← G.gpow_mul, hmv_eq,
            show 11 ^ rv * cv * 11 ^ (j - rv) = (11 ^ rv * 11 ^ (j - rv)) * cv by
              rw [Nat.mul_assoc, Nat.mul_comm cv (11 ^ (j - rv)), ← Nat.mul_assoc],
            ← Nat.pow_add, show rv + (j - rv) = j by omega]
        exact (hw_iff _).mpr ⟨cv, rfl⟩
      have hd1 := (hv_ord (11 ^ (j - rv))).mp h1
      have h2 : G.gpow v (11 ^ ev) = G.one := (hv_ord (11 ^ ev)).mpr (Nat.dvd_refl _)
      rw [hv_mod, ← G.gpow_mul, hmv_eq, hw_iff] at h2
      have h2' : 11 ^ j ∣ cv * (11 ^ rv * 11 ^ ev) := by
        rw [show cv * (11 ^ rv * 11 ^ ev) = 11 ^ rv * cv * 11 ^ ev by
              rw [← Nat.mul_assoc, Nat.mul_comm cv (11 ^ rv)]]; exact h2
      have hd2 := pow11_dvd_of_not_dvd hcv_11 j _ h2'
      rw [← Nat.pow_add] at hd2
      have a1 := h_pow_le _ _ (Nat.le_of_dvd (pow_11_pos (j - rv)) hd1)
      have a2 := h_pow_le _ _ (Nat.le_of_dvd (pow_11_pos (rv + ev)) hd2)
      omega
    have hrv_ru : rv ≤ ru := by omega
    rcases mod_pow11_mul_inv (j := j) hcv_11 with ⟨tinv, htinv⟩
    let s := tinv * (11 ^ (ru - rv) * cu)
    refine ⟨s, ?_⟩
    rw [hv_mod, hu_mod, ← G.gpow_mul, hmv_eq, hmu_eq]
    have hpos_j : 1 < 11 ^ j := by
      cases j with | zero => omega | succ j' => rw [Nat.pow_succ]; have := pow_11_pos j'; omega
    rw [Nat.mod_eq_of_lt hpos_j] at htinv
    have hdiv_t : cv * tinv = 11 ^ j * (cv * tinv / 11 ^ j) + 1 := by
      have h := (Nat.div_add_mod (cv * tinv) (11 ^ j)).symm
      rw [htinv] at h; exact h
    have hpow_ru : 11 ^ rv * (11 ^ (ru - rv) * cu) = 11 ^ ru * cu := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show rv + (ru - rv) = ru by omega]
    have hmul : (11 ^ rv * cv) * s = 11 ^ ru * cu * (cv * tinv) := by
      dsimp only [s]
      rw [← hpow_ru]
      calc (11 ^ rv * cv) * (tinv * (11 ^ (ru - rv) * cu))
          = 11 ^ rv * (cv * (tinv * (11 ^ (ru - rv) * cu))) := by rw [Nat.mul_assoc]
        _ = 11 ^ rv * ((cv * tinv) * (11 ^ (ru - rv) * cu)) := by rw [Nat.mul_assoc cv tinv]
        _ = 11 ^ rv * ((11 ^ (ru - rv) * cu) * (cv * tinv)) := by rw [Nat.mul_comm (cv * tinv)]
        _ = (11 ^ rv * (11 ^ (ru - rv) * cu)) * (cv * tinv) := by simp only [Nat.mul_assoc]
    have hpow_j : G.gpow w (11 ^ j * (11 ^ ru * cu * (cv * tinv / 11 ^ j))) = G.one := by
      rw [G.gpow_mul, hw_pow, G.gpow_one_pow]
    rw [hmul, hdiv_t, Nat.mul_add, Nat.mul_one,
        show 11 ^ ru * cu * (11 ^ j * (cv * tinv / 11 ^ j)) = 11 ^ j * (11 ^ ru * cu * (cv * tinv / 11 ^ j)) by
          rw [Nat.mul_left_comm],
        G.gpow_add, hpow_j, G.one_mul]

theorem exists_second_center {n k : Nat} (G : FinGroup n) (H : SubG G)
    (hH : subCard H = 11 ^ k) (hZ_lt : subCard (centerSub G H) < subCard H) :
    ∃ a : Fin n, H.mem a ∧ ¬ (centerSub G H).mem a ∧
      ∀ h : Fin n, H.mem h → (centerSub G H).mem (G.mul (G.mul h a) (G.mul (G.inv h) (G.inv a))) := by
  let Z := centerSub G H
  have hZ_le : ∀ x, Z.mem x → H.mem x := fun _ hx => hx.1
  have hL := subCard_dvd_of_le hZ_le
  let S : Fin n → Prop := fun r => H.mem r ∧ isRep Z r
  have hS_dvd : countFin n S ∣ 11 ^ k := ⟨subCard Z, by rw [← hH]; exact hL⟩
  have hS_ne1 : countFin n S ≠ 1 := by
    intro h1
    rw [h1, Nat.one_mul] at hL
    have hlt : subCard Z < subCard H := hZ_lt
    omega
  have hS_11 : 11 ∣ countFin n S := by
    rcases dvd_pow_11 hS_dvd with h1 | h11
    · exact absurd h1 hS_ne1
    · exact h11
  let act : Fin n → Fin n → Fin n := fun h r => cosetRep Z (G.mul h (G.mul r (G.inv h)))
  have h_pres : ∀ h r, H.mem h → S r → S (act h r) := by
    intro h r hh hr
    let x := G.mul h (G.mul r (G.inv h))
    have hxH : H.mem x := H.mul_mem hh (H.mul_mem hr.1 (H.inv_mem hh))
    have hspec := cosetRep_spec Z x
    have hzx : H.mem (G.mul (G.inv x) (cosetRep Z x)) := by
      have hi := Z.inv_mem hspec.1
      rw [G.inv_mul, G.inv_inv] at hi
      exact hZ_le _ hi
    have hrepH : H.mem (cosetRep Z x) := by
      have hm : cosetRep Z x = G.mul x (G.mul (G.inv x) (cosetRep Z x)) := by
        rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
      rw [hm]; exact H.mul_mem hxH hzx
    exact ⟨hrepH, hspec.2⟩
  have h_one : ∀ r, S r → act G.one r = r := by
    intro r hr; dsimp only [act]; rw [G.inv_one, G.mul_one, G.one_mul, cosetRep_id Z hr.2]
  have h_mul : ∀ g h r, H.mem g → H.mem h → S r → act (G.mul g h) r = act g (act h r) := by
    intro g h r hg hh hr
    dsimp only [act]
    rw [cosetRep_eq_iff]
    let y := G.mul h (G.mul r (G.inv h))
    let u := cosetRep Z y
    have hspec := cosetRep_spec Z y
    let z := G.mul (G.inv y) u
    have hzZ : Z.mem z := by
      have hi := Z.inv_mem hspec.1
      rw [G.inv_mul, G.inv_inv] at hi
      exact hi
    have hu_eq : cosetRep Z y = G.mul y z := by
      dsimp only [z]; rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
    have hg_z : G.mul z (G.inv g) = G.mul (G.inv g) z := hzZ.2 (G.inv g) (H.inv_mem hg)
    have hconj : G.mul (G.mul g h) (G.mul r (G.inv (G.mul g h))) = G.mul g (G.mul y (G.inv g)) := by
      dsimp only [y]; simp only [G.inv_mul, G.mul_assoc]
    rw [hconj]
    change Z.mem (G.mul (G.inv (G.mul g (G.mul y (G.inv g)))) (G.mul g (G.mul (cosetRep Z y) (G.inv g))))
    rw [hu_eq, G.mul_assoc y z (G.inv g), hg_z, ← G.mul_assoc y (G.inv g) z,
        ← G.mul_assoc g (G.mul y (G.inv g)) z, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
    exact hzZ
  have hpart := class_partition G H S act h_pres h_one h_mul
  let S_fix : Fin n → Prop := fun r => S r ∧ ∀ h, H.mem h → act h r = r
  have horb1_iff : ∀ r : Fin n, isOrbRep H S act r → (orbSize H act r = 1 ↔ S_fix r) := by
    intro r hr
    constructor
    · intro horb1
      refine ⟨hr.1, fun h hh => ?_⟩
      have hmem1 : (∃ g, H.mem g ∧ act g r = r) := ⟨G.one, H.one_mem, h_one r hr.1⟩
      have hmem2 : (∃ g, H.mem g ∧ act g r = act h r) := ⟨h, hh, rfl⟩
      exact Classical.byContradiction (fun hne => by
        have hcnt : countFin n (fun y => y = r ∨ y = act h r) ≤ orbSize H act r :=
          countFin_imp_le (fun y hy => by rcases hy with rfl | rfl; exact hmem1; exact hmem2)
        have h2 : countFin n (fun y => y = r ∨ y = act h r) = 2 := by
          have hbij := countFin_eq_of_bij (fun _ : Fin 2 => True) (fun y => y = r ∨ y = act h r)
            (fun i => if i.1 = 0 then r else act h r)
            (fun y => if y = r then ⟨0, by decide⟩ else ⟨1, by decide⟩)
            (fun i _ => by by_cases hi : i.1 = 0 <;> simp [hi])
            (fun _ _ => trivial)
            (fun i _ => by rcases i with ⟨i, hi⟩; match i with
              | 0 => change (if r = r then _ else _) = _; simp
              | 1 => change (if act h r = r then _ else _) = _; simp [hne]
              | _ + 2 => omega)
            (fun y hy => by rcases hy with rfl | rfl; simp; simp [hne])
          have htwo : countFin 2 (fun _ => True) = 2 := by
            unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
          rw [htwo] at hbij; exact hbij.symm
        omega)
    · intro ⟨_, hfix⟩
      apply Eq.symm
      have heq : orbSize H act r = countFin n (fun y => y = r) := by
        apply countFin_congr; intro y
        constructor
        · intro ⟨g, hg, hgy⟩; rw [← hgy, hfix g hg]
        · intro hy; rw [hy]; exact ⟨G.one, H.one_mem, h_one r hr.1⟩
      rw [heq]; exact (countFin_eq_one_at r).symm
  have hrep_fix : ∀ r : Fin n, S_fix r → isOrbRep H S act r := by
    intro r ⟨hrS, hfix⟩
    refine ⟨hrS, fun g hg => ?_⟩
    rw [hfix g hg]; exact Nat.le_refl _
  have hsum_split : sumFin n (fun r => if isOrbRep H S act r then orbSize H act r else 0) =
      countFin n S_fix +
      sumFin n (fun r => if isOrbRep H S act r ∧ ¬ S_fix r then orbSize H act r else 0) := by
    have hF : countFin n S_fix = sumFin n (fun r => if S_fix r then 1 else 0) :=
      sumFin_congr (fun r => by by_cases hf : S_fix r <;> simp [indNat, hf])
    rw [hF, ← sumFin_add]
    apply sumFin_congr; intro r
    by_cases hf : S_fix r
    · have hrep := hrep_fix r hf
      have horb1 := (horb1_iff r hrep).mpr hf
      have hnot : ¬ (isOrbRep H S act r ∧ ¬ S_fix r) := fun ⟨_, h⟩ => h hf
      rw [my_ite_pos hrep, my_ite_pos hf, my_ite_neg hnot, horb1]
    · rw [my_ite_neg hf, Nat.zero_add]
      by_cases hrep : isOrbRep H S act r
      · have hand : isOrbRep H S act r ∧ ¬ S_fix r := ⟨hrep, hf⟩
        rw [my_ite_pos hrep, my_ite_pos hand]
      · have hand : ¬ (isOrbRep H S act r ∧ ¬ S_fix r) := fun ⟨h, _⟩ => hrep h
        rw [my_ite_neg hrep, my_ite_neg hand]
  have hdvd_nonfix : 11 ∣ sumFin n (fun r => if isOrbRep H S act r ∧ ¬ S_fix r then orbSize H act r else 0) := by
    apply dvd_sumFin; intro r
    by_cases hc : isOrbRep H S act r ∧ ¬ S_fix r
    · rw [my_ite_pos hc]
      have host := orbit_stabilizer G H S act h_one h_mul r hc.1.1
      rw [hH] at host
      have hdvd : orbSize H act r ∣ 11 ^ k := ⟨_, host⟩
      rcases dvd_pow_11 hdvd with h1 | h11
      · exfalso; exact hc.2 ((horb1_iff r hc.1).mp h1)
      · exact h11
    · rw [my_ite_neg hc]; exact Nat.dvd_zero 11
  rw [hsum_split] at hpart
  have hdvd_fix : 11 ∣ countFin n S_fix := by
    rw [hpart] at hS_11
    exact (Nat.dvd_add_left hdvd_nonfix).mp hS_11
  let z0 := cosetRep Z G.one
  have hz0Z : Z.mem z0 := by
    have h := (cosetRep_spec Z G.one).1
    have hi := Z.inv_mem h
    rw [G.inv_mul, G.inv_inv, G.inv_one, G.one_mul] at hi
    exact hi
  have hz0_fix : S_fix z0 := by
    refine ⟨⟨hZ_le _ hz0Z, (cosetRep_spec Z G.one).2⟩, fun h hh => ?_⟩
    dsimp only [act]
    have hcomm : G.mul h z0 = G.mul z0 h := (hz0Z.2 h hh).symm
    rw [← G.mul_assoc, hcomm, G.mul_assoc, G.mul_inv_cancel, G.mul_one, cosetRep_id Z (cosetRep_spec Z G.one).2]
  have hfix_pos : 0 < countFin n S_fix := by
    have hle := countFin_imp_le (Q := S_fix) (fun r (hr : r = z0) => by rw [hr]; exact hz0_fix)
    have h1 : countFin n (fun r => r = z0) = 1 := countFin_eq_one_at z0
    omega
  have hfix_ge11 : 11 ≤ countFin n S_fix := Nat.le_of_dvd hfix_pos hdvd_fix
  rcases exists_two_of_countFin_ge_two (by omega : 2 ≤ countFin n S_fix) z0 hz0_fix with ⟨a, ha_fix, haz0⟩
  have haZ : ¬ Z.mem a := by
    intro haZ'
    apply haz0
    have heq : cosetRep Z a = z0 := (cosetRep_eq_iff Z a G.one).mpr (by
      rw [G.mul_one]; exact Z.inv_mem haZ')
    rw [cosetRep_id Z ha_fix.1.2] at heq
    exact heq
  refine ⟨a, ha_fix.1.1, haZ, fun h hh => ?_⟩
  have hact := ha_fix.2 h hh
  dsimp only [act] at hact
  have hrep_eq : cosetRep Z (G.mul h (G.mul a (G.inv h))) = cosetRep Z a := by
    rw [hact, cosetRep_id Z ha_fix.1.2]
  have hZ_comm : Z.mem (G.mul (G.inv (G.mul h (G.mul a (G.inv h)))) a) :=
    (cosetRep_eq_iff Z _ _).mp hrep_eq
  have hinv_z := Z.inv_mem hZ_comm
  rw [G.inv_mul, G.inv_inv] at hinv_z
  have hcomm_a := (hinv_z.2 a ha_fix.1.1)
  have heq_comm : G.mul (G.mul h a) (G.mul (G.inv h) (G.inv a)) =
      G.mul (G.inv a) (G.mul h (G.mul a (G.inv h))) := by
    apply G.mul_right_cancel (c := a)
    rw [G.mul_assoc (G.mul h a) (G.mul (G.inv h) (G.inv a)) a,
        G.mul_assoc (G.inv h) (G.inv a) a, G.inv_mul_cancel, G.mul_one,
        G.mul_assoc h a (G.inv h), hcomm_a,
        ← G.mul_assoc a (G.inv a) _, G.mul_inv_cancel, G.one_mul]
  rw [heq_comm]; exact hinv_z

def centSub {n : Nat} (G : FinGroup n) (H : SubG G) (a : Fin n) : SubG G where
  mem x := H.mem x ∧ G.mul x a = G.mul a x
  one_mem := ⟨H.one_mem, by rw [G.one_mul, G.mul_one]⟩
  mul_mem {x y} hx hy := ⟨H.mul_mem hx.1 hy.1, by rw [G.mul_assoc, hy.2, ← G.mul_assoc, hx.2, G.mul_assoc]⟩
  inv_mem {x} hx := ⟨H.inv_mem hx.1, by
    apply G.mul_left_cancel (a := x)
    rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul,
        ← G.mul_assoc, hx.2, G.mul_assoc, G.mul_inv_cancel, G.mul_one]⟩

theorem second_center_gpow {n : Nat} (G : FinGroup n) (H : SubG G) (a0 : Fin n)
    (ha0H : H.mem a0)
    (h2Z : ∀ h : Fin n, H.mem h → (centerSub G H).mem (G.mul (G.mul h a0) (G.mul (G.inv h) (G.inv a0)))) :
    ∀ m : Nat, ∀ h : Fin n, H.mem h →
      (centerSub G H).mem (G.mul (G.mul h (G.gpow a0 m)) (G.mul (G.inv h) (G.inv (G.gpow a0 m)))) := by
  intro m h hh
  let Z := centerSub G H
  let c := G.mul (G.mul h a0) (G.mul (G.inv h) (G.inv a0))
  have hcZ : Z.mem c := h2Z h hh
  have hc_a0 : G.mul c a0 = G.mul a0 c := hcZ.2 a0 ha0H
  have hconj : G.mul (G.mul h a0) (G.inv h) = G.mul a0 c := by
    dsimp only [c]; rw [← hc_a0]
    calc G.mul (G.mul h a0) (G.inv h)
        = G.mul (G.mul (G.mul h a0) (G.inv h)) (G.mul (G.inv a0) a0) := by rw [G.inv_mul_cancel, G.mul_one]
      _ = G.mul (G.mul (G.mul (G.mul h a0) (G.inv h)) (G.inv a0)) a0 := by rw [← G.mul_assoc]
      _ = G.mul (G.mul (G.mul h a0) (G.mul (G.inv h) (G.inv a0))) a0 := by rw [G.mul_assoc (G.mul h a0) (G.inv h)]
  have hconj_m : ∀ k : Nat, G.mul (G.mul h (G.gpow a0 k)) (G.inv h) = G.gpow (G.mul (G.mul h a0) (G.inv h)) k := by
    intro k; induction k with
    | zero => simp [FinGroup.gpow, G.mul_one, G.mul_inv_cancel]
    | succ k ih =>
      calc G.mul (G.mul h (G.gpow a0 (k + 1))) (G.inv h)
          = G.mul (G.mul h (G.mul (G.gpow a0 k) (G.mul (G.inv h) (G.mul h a0)))) (G.inv h) := by
              dsimp only [FinGroup.gpow]; rw [← G.mul_assoc (G.inv h) h a0, G.inv_mul_cancel, G.one_mul]
        _ = G.mul (G.mul (G.mul h (G.gpow a0 k)) (G.inv h)) (G.mul (G.mul h a0) (G.inv h)) := by
              simp only [G.mul_assoc]
        _ = G.gpow (G.mul (G.mul h a0) (G.inv h)) (k + 1) := by rw [ih]; rfl
  have hgpow_comm : G.gpow (G.mul a0 c) m = G.mul (G.gpow a0 m) (G.gpow c m) := by
    induction m with
    | zero => simp [FinGroup.gpow, G.one_mul]
    | succ m ih =>
      have hc_a : G.mul (G.gpow c m) a0 = G.mul a0 (G.gpow c m) := by
        have := G.gpow_comm_of_comm hc_a0 m 1
        rw [G.gpow_one] at this; exact this
      calc G.gpow (G.mul a0 c) (m + 1)
          = G.mul (G.gpow (G.mul a0 c) m) (G.mul a0 c) := rfl
        _ = G.mul (G.mul (G.gpow a0 m) (G.gpow c m)) (G.mul a0 c) := by rw [ih]
        _ = G.mul (G.gpow a0 m) (G.mul (G.mul (G.gpow c m) a0) c) := by simp only [G.mul_assoc]
        _ = G.mul (G.gpow a0 m) (G.mul (G.mul a0 (G.gpow c m)) c) := by rw [hc_a]
        _ = G.mul (G.gpow a0 (m + 1)) (G.gpow c (m + 1)) := by simp only [FinGroup.gpow, G.mul_assoc]
  have heq : G.mul (G.mul h (G.gpow a0 m)) (G.mul (G.inv h) (G.inv (G.gpow a0 m))) = G.gpow c m := by
    rw [← G.mul_assoc (G.mul h (G.gpow a0 m)) (G.inv h), hconj_m m, hconj, hgpow_comm,
        G.mul_assoc (G.gpow a0 m) (G.gpow c m) (G.inv (G.gpow a0 m))]
    have hc_am : G.mul (G.gpow c m) (G.inv (G.gpow a0 m)) = G.mul (G.inv (G.gpow a0 m)) (G.gpow c m) :=
      (Z.gpow_mem hcZ m).2 _ (H.inv_mem (H.gpow_mem ha0H m))
    rw [hc_am, ← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
  rw [heq]; exact Z.gpow_mem hcZ m

theorem pgroup_cyclic_or_z11sq {n : Nat} (G : FinGroup n) :
    ∀ k : Nat, ∀ H : SubG G, subCard H = 11 ^ k →
      (∃ g : Fin n, H.mem g ∧ subCard (cycSub G g) = subCard H) ∨ HasZ11Sq G H := by
  apply strongIndNat
  intro k ih H hk
  cases k with
  | zero =>
    left
    refine ⟨G.one, H.one_mem, ?_⟩
    rw [hk, Nat.pow_zero]
    exact cycSub_card_eq_minPeriod G G.one 1 (by decide) (G.gpow_one G.one) (fun m hm1 hm2 => by omega)
  | succ k' =>
    by_cases hcyc : ∃ g : Fin n, H.mem g ∧ subCard (cycSub G g) = subCard H
    · left; exact hcyc
    · right
      let Z := centerSub G H
      have hZ_le : ∀ x, Z.mem x → H.mem x := fun _ hx => hx.1
      have hZ11 : 11 ∣ subCard Z := center_dvd_11_of_pgroup G H hk
      have hZ_pos : 0 < subCard Z := by
        have h1 := countFin_imp_le (Q := Z.mem) (fun x (hx : x = G.one) => by rw [hx]; exact Z.one_mem)
        have h1' : countFin n (fun x => x = G.one) = 1 := countFin_eq_one_at G.one
        change countFin n (fun x => x = G.one) ≤ subCard Z at h1
        omega
      have hZ_ge11 : 11 ≤ subCard Z := Nat.le_of_dvd hZ_pos hZ11
      have hZ_dvd : subCard Z ∣ 11 ^ (k' + 1) := by
        have hL := subCard_dvd_of_le hZ_le
        rw [hk] at hL; exact ⟨_, by rw [Nat.mul_comm]; exact hL⟩
      have hZ_le_H : subCard Z ≤ subCard H := Nat.le_of_dvd (by rw [hk]; exact pow_11_pos _) (by
        rw [hk]; exact hZ_dvd)
      by_cases hZ_eq : subCard Z = subCard H
      · have hH_ab : ∀ x y : Fin n, H.mem x → H.mem y → G.mul x y = G.mul y x := by
          intro x y hx hy
          have hxz : Z.mem x := sub_eq_of_subCard_eq hZ_le hZ_eq x hx
          exact hxz.2 y hy
        have hsub_le_n : ∀ x : Fin n, subCard (cycSub G x) ≤ n := fun x => by
          have h := countFin_imp_le (P := (cycSub G x).mem) (Q := fun _ : Fin n => True) (fun _ _ => trivial)
          have hn : countFin n (fun _ : Fin n => True) = n := by
            unfold countFin; rw [sumFin_congr (fun _ => indNat_true trivial), sumFin_one]
          change subCard (cycSub G x) ≤ countFin n (fun _ : Fin n => True) at h; omega
        have hex_max : ∃ a : Fin n, H.mem a ∧
            ∀ x : Fin n, H.mem x → subCard (cycSub G x) ≤ subCard (cycSub G a) := by
          have hex_d : ∃ m : Fin (n + 1), ∃ a : Fin n, H.mem a ∧ m.1 = n - subCard (cycSub G a) :=
            ⟨⟨n - subCard (cycSub G G.one), by have := hsub_le_n G.one; omega⟩, G.one, H.one_mem, rfl⟩
          have hmSpec := minFin_spec (fun m : Fin (n + 1) => ∃ a : Fin n, H.mem a ∧ m.1 = n - subCard (cycSub G a)) hex_d
          rcases hmSpec.1 with ⟨a, haH, ham⟩
          refine ⟨a, haH, fun x hx => ?_⟩
          have hx_le := hsub_le_n x
          have ha_le := hsub_le_n a
          have hm_le := hmSpec.2 ⟨n - subCard (cycSub G x), by omega⟩ ⟨x, hx, rfl⟩
          dsimp only at hm_le
          rw [ham] at hm_le
          omega
        rcases hex_max with ⟨a, haH, ha_max⟩
        rcases elem_order_pow11 G H hk a haH with ⟨e, he_le, ha_card, ha_pow, ha_min, ha_iff, ha_mem⟩
        have he_lt : e < k' + 1 := by
          refine Classical.byContradiction (fun hge => ?_)
          have he_eq : e = k' + 1 := by omega
          apply hcyc
          refine ⟨a, haH, ?_⟩
          rw [ha_card, he_eq, hk]
        have he_ge1 : 1 ≤ e := by
          have hH2 : 2 ≤ subCard H := by
            rw [hk]; cases k' with | zero => decide | succ k'' => rw [Nat.pow_succ]; have := pow_11_pos (k'' + 1); omega
          rcases exists_order_11_in_sub G H (by rw [hk]; exact Nat.dvd_refl _) hH2 with ⟨z, hzH, _, _, hz_card⟩
          have hle := ha_max z hzH
          rw [ha_card, hz_card] at hle
          cases e with
          | zero => rw [Nat.pow_zero] at hle; omega
          | succ _ => omega
        have ha_lt_H : subCard (cycSub G a) < subCard H := by
          rw [ha_card, hk]
          exact Nat.pow_lt_pow_right (by decide) he_lt
        have hex_out : ∃ w : Fin n, H.mem w ∧ ¬ (cycSub G a).mem w :=
          Classical.byContradiction (fun hnone => by
            have hall : ∀ x, H.mem x → (cycSub G a).mem x := fun x hx =>
              Classical.byContradiction (fun hn => hnone ⟨x, hx, hn⟩)
            have hle := countFin_imp_le hall
            change subCard H ≤ subCard (cycSub G a) at hle
            omega)
        rcases hex_out with ⟨w, hwH, hwA⟩
        rcases exists_pow11_mem_of_not_mem G H (cycSub G a) hk w hwH hwA with ⟨b, _, _, hbH, hbA, hb11⟩
        rcases (ha_mem _).mp hb11 with ⟨m, hm_lt, hbm⟩
        have hm_dvd_11 : 11 ∣ m := by
          refine Classical.byContradiction (fun hm11 => ?_)
          have hb_pow_ne : G.gpow b (11 ^ e) ≠ G.one := by
            have he_split : 11 ^ e = 11 * 11 ^ (e - 1) := by
              calc 11 ^ e = 11 ^ ((e - 1) + 1) := by rw [show (e - 1) + 1 = e by omega]
                _ = 11 ^ (e - 1) * 11 := Nat.pow_succ 11 (e - 1)
                _ = 11 * 11 ^ (e - 1) := Nat.mul_comm _ _
            intro hbp
            rw [he_split, G.gpow_mul, hbm, ← G.gpow_mul, ha_iff] at hbp
            have hdvd' : 11 ^ e ∣ m * 11 ^ (e - 1) := hbp
            rw [show 11 ^ e = 11 ^ (e - 1) * 11 by
              calc 11 ^ e = 11 ^ ((e - 1) + 1) := by rw [show (e - 1) + 1 = e by omega]
                _ = 11 ^ (e - 1) * 11 := Nat.pow_succ 11 (e - 1)] at hdvd'
            rw [Nat.mul_comm m (11 ^ (e - 1))] at hdvd'
            have h11m : 11 ∣ m := (Nat.mul_dvd_mul_iff_left (pow_11_pos (e - 1))).mp hdvd'
            exact hm11 h11m
          rcases elem_order_pow11 G H hk b hbH with ⟨eb, _, hb_card, hb_pow, _, _, _⟩
          have heb_gt : e < eb := by
            refine Classical.byContradiction (fun hle => by
              have heb_le : eb ≤ e := by omega
              have hdvd : 11 ^ eb ∣ 11 ^ e := by
                rw [show e = eb + (e - eb) by omega, Nat.pow_add]; exact Nat.dvd_mul_right _ _
              rcases hdvd with ⟨q, hq⟩
              apply hb_pow_ne
              rw [hq, G.gpow_mul, hb_pow, G.gpow_one_pow])
          have hmax := ha_max b hbH
          rw [ha_card, hb_card] at hmax
          have hpow_lt : 11 ^ e < 11 ^ eb := Nat.pow_lt_pow_right (by decide) heb_gt
          omega
        rcases hm_dvd_11 with ⟨s, hs⟩
        let s' := s * (11 ^ e - 1)
        let y := G.mul b (G.gpow a s')
        have hyH : H.mem y := H.mul_mem hbH (H.gpow_mem haH s')
        have hba_comm : G.mul b (G.gpow a s') = G.mul (G.gpow a s') b := hH_ab b (G.gpow a s') hbH (H.gpow_mem haH s')
        have hy11 : G.gpow y 11 = G.one := by
          have h := gpow_11_mul_of_central_comm G b (G.gpow a s') G.one
            (by rw [G.mul_one]; exact hba_comm.symm)
            (by rw [G.one_mul, G.mul_one]) (by rw [G.one_mul, G.mul_one]) (G.gpow_one_pow 11)
          rw [h, hbm, hs, ← G.gpow_mul, ← G.gpow_add]
          have hpos_e : 1 ≤ 11 ^ e := pow_11_pos e
          have hexp : 11 * s + s' * 11 = 11 ^ e * (11 * s) := by
            dsimp only [s']
            calc 11 * s + s * (11 ^ e - 1) * 11
                = 11 * s * 1 + 11 * s * (11 ^ e - 1) := by
                    rw [Nat.mul_one, Nat.mul_comm (s * (11 ^ e - 1)) 11, ← Nat.mul_assoc 11 s (11 ^ e - 1)]
              _ = 11 * s * (1 + (11 ^ e - 1)) := (Nat.mul_add _ _ _).symm
              _ = 11 * s * 11 ^ e := by rw [show 1 + (11 ^ e - 1) = 11 ^ e by omega]
              _ = 11 ^ e * (11 * s) := Nat.mul_comm _ _
          rw [hexp, G.gpow_mul, ha_pow, G.gpow_one_pow]
        have hy1 : y ≠ G.one := by
          intro hy0
          apply hbA
          have hb_eq : b = G.inv (G.gpow a s') := by
            apply G.mul_right_cancel (c := G.gpow a s')
            rw [G.inv_mul_cancel]; exact hy0
          rw [hb_eq]; exact (cycSub G a).inv_mem ⟨s', rfl⟩
        have hy_not_A : ¬ (cycSub G a).mem y := by
          intro hyA
          apply hbA
          have hb_eq : b = G.mul y (G.inv (G.gpow a s')) := by
            dsimp only [y]; rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one]
          rw [hb_eq]; exact (cycSub G a).mul_mem hyA ((cycSub G a).inv_mem ⟨s', rfl⟩)
        let u := G.gpow a (11 ^ (e - 1))
        have huH : H.mem u := H.gpow_mem haH _
        have hu1 : u ≠ G.one := ha_min (11 ^ (e - 1)) (pow_11_pos _)
          (Nat.pow_lt_pow_right (by decide) (by omega))
        have hu11 : G.gpow u 11 = G.one := by
          dsimp only [u]; rw [← G.gpow_mul]
          have hpow : 11 ^ (e - 1) * 11 = 11 ^ e := by
            calc 11 ^ (e - 1) * 11 = 11 ^ ((e - 1) + 1) := (Nat.pow_succ 11 (e - 1)).symm
              _ = 11 ^ e := by rw [show (e - 1) + 1 = e by omega]
          rw [hpow]; exact ha_pow
        refine ⟨u, y, huH, hyH, hu1, hy1, hH_ab u y huH hyH, hu11, hy11, ?_⟩
        intro r _ hyr
        apply hy_not_A
        rw [hyr]; dsimp only [u]; rw [← G.gpow_mul]; exact ⟨_, rfl⟩
      · have hZ_lt : subCard Z < subCard H := by omega
        rcases exists_second_center G H hk hZ_lt with ⟨a0, ha0H, ha0Z, ha0_2Z⟩
        rcases exists_pow11_mem_of_not_mem G H Z hk a0 ha0H ha0Z with ⟨a, ma, hama, haH, haZ, ha11Z⟩
        subst hama
        have ha_2Z : ∀ h : Fin n, H.mem h → Z.mem (G.mul (G.mul h (G.gpow a0 ma)) (G.mul (G.inv h) (G.inv (G.gpow a0 ma)))) :=
          fun h hh => second_center_gpow G H a0 ha0H ha0_2Z ma h hh
        have hex_b0 : ∃ b0 : Fin n, H.mem b0 ∧ G.mul b0 (G.gpow a0 ma) ≠ G.mul (G.gpow a0 ma) b0 :=
          Classical.byContradiction (fun hnone => by
            apply haZ
            refine ⟨haH, fun x hx => Classical.byContradiction (fun hne => hnone ⟨x, hx, Ne.symm hne⟩)⟩)
        rcases hex_b0 with ⟨b0, hb0H, hb0_nc⟩
        let Ca := centSub G H (G.gpow a0 ma)
        have hb0_notCa : ¬ Ca.mem b0 := fun h => hb0_nc h.2
        rcases exists_pow11_mem_of_not_mem G H Ca hk b0 hb0H hb0_notCa with ⟨b, _, _, hbH, hb_notCa, hb11_Ca⟩
        have hb_nc : G.mul b (G.gpow a0 ma) ≠ G.mul (G.gpow a0 ma) b := fun h => hb_notCa ⟨hbH, h⟩
        have hb11_comm_a : G.mul (G.gpow b 11) (G.gpow a0 ma) = G.mul (G.gpow a0 ma) (G.gpow b 11) := hb11_Ca.2
        let c := G.mul (G.mul b (G.gpow a0 ma)) (G.inv (G.mul (G.gpow a0 ma) b))
        have hcZ : Z.mem c := by
          have hc' := ha_2Z b hbH
          rw [← G.inv_mul] at hc'
          exact hc'
        have hcH : H.mem c := hZ_le _ hcZ
        have hc_a : G.mul c (G.gpow a0 ma) = G.mul (G.gpow a0 ma) c := hcZ.2 _ haH
        have hc_b : G.mul c b = G.mul b c := hcZ.2 _ hbH
        have hba_eq : G.mul b (G.gpow a0 ma) = G.mul (G.mul (G.gpow a0 ma) b) c := by
          dsimp only [c]
          have hcomm_ab : G.mul c (G.mul (G.gpow a0 ma) b) = G.mul (G.mul (G.gpow a0 ma) b) c :=
            hcZ.2 _ (H.mul_mem haH hbH)
          rw [← hcomm_ab]
          dsimp only [c]; rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one]
        have hc1 : c ≠ G.one := by
          intro h1
          apply hb_nc
          rw [hba_eq, h1, G.mul_one]
        have hc11 : G.gpow c 11 = G.one := by
          have h := (gpow_comm_central G (G.gpow a0 ma) b c hba_eq hc_a hc_b).1 11
          have hcomm11 : G.mul b (G.gpow (G.gpow a0 ma) 11) = G.mul (G.gpow (G.gpow a0 ma) 11) b :=
            (ha11Z.2 b hbH).symm
          rw [hcomm11] at h
          apply G.mul_left_cancel (a := G.mul (G.gpow (G.gpow a0 ma) 11) b)
          rw [G.mul_one]; exact h.symm
        by_cases ha11_1 : G.gpow (G.gpow a0 ma) 11 = G.one
        · refine ⟨c, G.gpow a0 ma, hcH, haH, hc1, fun h1 => haZ (by rw [h1]; exact Z.one_mem),
                  hc_a, hc11, ha11_1, ?_⟩
          intro r _ hr
          apply haZ; rw [hr]; exact Z.gpow_mem hcZ r
        · by_cases hb11_1 : G.gpow b 11 = G.one
          · refine ⟨c, b, hcH, hbH, hc1, fun h1 => hb_nc (by rw [h1, G.one_mul, G.mul_one]),
                    hc_b, hc11, hb11_1, ?_⟩
            intro r _ hr
            apply hb_nc
            rw [hr]; exact (Z.gpow_mem hcZ r).2 _ haH
          · let K := centSub G Ca b
            have hK_le_H : ∀ x, K.mem x → H.mem x := fun _ hx => hx.1.1
            have huK : K.mem (G.gpow (G.gpow a0 ma) 11) :=
              ⟨⟨hZ_le _ ha11Z, (ha11Z.2 _ haH)⟩, (ha11Z.2 _ hbH)⟩
            have hvK : K.mem (G.gpow b 11) :=
              ⟨hb11_Ca, by
                have hc := G.gpow_comm_of_comm (a := b) (b := b) rfl 11 1
                rw [G.gpow_one] at hc; exact hc⟩
            have hK_lt_H : subCard K < subCard H := by
              apply subCard_lt_of_not_mem hK_le_H b hbH
              intro hbK; exact hb_nc hbK.1.2
            have hK_dvd := subCard_dvd_of_le hK_le_H
            rw [hk] at hK_dvd
            have hdvdK : subCard K ∣ 11 ^ (k' + 1) := ⟨_, by rw [Nat.mul_comm]; exact hK_dvd⟩
            rcases dvd_pow11_ex (k' + 1) (subCard K) hdvdK with ⟨j, hj_le, hj_eq⟩
            have hj_lt : j < k' + 1 := by
              refine Classical.byContradiction (fun hge => ?_)
              have hje : j = k' + 1 := by omega
              rw [hje, ← hk] at hj_eq
              omega
            rcases ih j hj_lt K hj_eq with ⟨w, hwK, hw_cyc⟩ | hKz
            · have hK_eq_cyc : ∀ x, K.mem x → (cycSub G w).mem x := by
                have hCw_le_K : ∀ x, (cycSub G w).mem x → K.mem x := fun x ⟨t, ht⟩ => by
                  rw [ht]; exact K.gpow_mem hwK t
                exact sub_eq_of_subCard_eq hCw_le_K hw_cyc
              rcases elem_order_pow11 G K hj_eq w hwK with ⟨ew, _, hw_card, hw_pow, _, hw_iff, _⟩
              have hew_eq : ew = j := by
                rw [hw_card, hj_eq] at hw_cyc
                exact Classical.byContradiction (fun hne => by
                  by_cases hlt : ew < j
                  · have hp := Nat.pow_lt_pow_right (by decide : 1 < 11) hlt; omega
                  · have hp := Nat.pow_lt_pow_right (by decide : 1 < 11) (by omega : j < ew); omega)
              subst hew_eq
              rcases elem_order_pow11 G K hj_eq (G.gpow (G.gpow a0 ma) 11) huK with ⟨eu, _, _, _, _, hu_iff, _⟩
              rcases elem_order_pow11 G K hj_eq (G.gpow b 11) hvK with ⟨ev, _, _, _, _, hv_iff, _⟩
              by_cases heuv : ev ≤ eu
              · rcases cyclic_pow11_mem_of_order_le G w hw_pow hw_iff (hK_eq_cyc _ hvK) (hK_eq_cyc _ huK) ev eu hv_iff hu_iff heuv with ⟨s, hs⟩
                let s' := s * (11 ^ (k' + 1) - 1)
                let y := G.mul (G.gpow (G.gpow a0 ma) s') b
                have hyH : H.mem y := H.mul_mem (H.gpow_mem haH s') hbH
                have hba_s' : G.mul b (G.gpow (G.gpow a0 ma) s') =
                    G.mul (G.mul (G.gpow (G.gpow a0 ma) s') b) (G.gpow c s') :=
                  (gpow_comm_central G (G.gpow a0 ma) b c hba_eq hc_a hc_b).1 s'
                have hcs_a : G.mul (G.gpow c s') (G.gpow (G.gpow a0 ma) s') =
                    G.mul (G.gpow (G.gpow a0 ma) s') (G.gpow c s') :=
                  (Z.gpow_mem hcZ s').2 _ (H.gpow_mem haH s')
                have hcs_b : G.mul (G.gpow c s') b = G.mul b (G.gpow c s') :=
                  (Z.gpow_mem hcZ s').2 _ hbH
                have hcs_11 : G.gpow (G.gpow c s') 11 = G.one := by
                  rw [← G.gpow_mul, Nat.mul_comm s' 11, G.gpow_mul, hc11, G.gpow_one_pow]
                have hu_powk : G.gpow (G.gpow (G.gpow a0 ma) 11) (11 ^ (k' + 1)) = G.one := by
                  rcases elem_order_pow11 G H hk _ (hK_le_H _ huK) with ⟨eu', heu'_le, _, hu'_pow, _, _, _⟩
                  have hdvd : 11 ^ eu' ∣ 11 ^ (k' + 1) := by
                    rw [show k' + 1 = eu' + (k' + 1 - eu') by omega, Nat.pow_add]; exact Nat.dvd_mul_right _ _
                  rcases hdvd with ⟨q, hq⟩; rw [hq, G.gpow_mul, hu'_pow, G.gpow_one_pow]
                have hy11 : G.gpow y 11 = G.one := by
                  have h11 := gpow_11_mul_of_central_comm G (G.gpow (G.gpow a0 ma) s') b (G.gpow c s')
                    hba_s' hcs_a hcs_b hcs_11
                  rw [h11, ← G.gpow_mul, Nat.mul_comm s' 11]
                  calc G.mul (G.gpow (G.gpow a0 ma) (11 * s')) (G.gpow b 11)
                      = G.mul (G.gpow (G.gpow (G.gpow a0 ma) 11) (s * (11 ^ (k' + 1) - 1)))
                              (G.gpow (G.gpow (G.gpow a0 ma) 11) s) := by
                          rw [G.gpow_mul, hs]
                    _ = G.gpow (G.gpow (G.gpow a0 ma) 11) (s * (11 ^ (k' + 1) - 1) + s) := by rw [← G.gpow_add]
                    _ = G.gpow (G.gpow (G.gpow a0 ma) 11) (11 ^ (k' + 1) * s) := by
                          have hpos_k := pow_11_pos (k' + 1)
                          rw [show s * (11 ^ (k' + 1) - 1) + s = 11 ^ (k' + 1) * s by
                            calc s * (11 ^ (k' + 1) - 1) + s
                                = s * (11 ^ (k' + 1) - 1) + s * 1 := by rw [Nat.mul_one]
                              _ = s * ((11 ^ (k' + 1) - 1) + 1) := (Nat.mul_add _ _ _).symm
                              _ = s * 11 ^ (k' + 1) := by rw [show 11 ^ (k' + 1) - 1 + 1 = 11 ^ (k' + 1) by omega]
                              _ = 11 ^ (k' + 1) * s := Nat.mul_comm _ _]
                    _ = G.one := by rw [G.gpow_mul, hu_powk, G.gpow_one_pow]
                have hy_not_cent : G.mul y (G.gpow a0 ma) ≠ G.mul (G.gpow a0 ma) y := by
                  intro hcomm
                  apply hb_nc
                  have has'_comm : G.mul (G.gpow (G.gpow a0 ma) s') (G.gpow a0 ma) =
                      G.mul (G.gpow a0 ma) (G.gpow (G.gpow a0 ma) s') := by
                    have hc := G.gpow_comm_of_comm (a := G.gpow a0 ma) (b := G.gpow a0 ma) rfl s' 1
                    rw [G.gpow_one] at hc; exact hc
                  have h1 : G.mul (G.gpow (G.gpow a0 ma) s') (G.mul b (G.gpow a0 ma)) =
                      G.mul (G.gpow (G.gpow a0 ma) s') (G.mul (G.gpow a0 ma) b) := by
                    rw [← G.mul_assoc, hcomm]
                    dsimp only [y]
                    rw [← G.mul_assoc (G.gpow a0 ma) (G.gpow (G.gpow a0 ma) s') b, ← has'_comm, G.mul_assoc]
                  exact G.mul_left_cancel h1
                have hy1 : y ≠ G.one := fun h0 => hy_not_cent (by rw [h0, G.one_mul, G.mul_one])
                have hyc : G.mul c y = G.mul y c := hcZ.2 y hyH
                refine ⟨c, y, hcH, hyH, hc1, hy1, hyc, hc11, hy11, ?_⟩
                intro r _ hyr
                apply hy_not_cent
                rw [hyr]; exact (Z.gpow_mem hcZ r).2 _ haH
              · have heuv' : eu ≤ ev := by omega
                rcases cyclic_pow11_mem_of_order_le G w hw_pow hw_iff (hK_eq_cyc _ huK) (hK_eq_cyc _ hvK) eu ev hu_iff hv_iff heuv' with ⟨s, hs⟩
                let s' := s * (11 ^ (k' + 1) - 1)
                let y := G.mul (G.gpow a0 ma) (G.gpow b s')
                have hyH : H.mem y := H.mul_mem haH (H.gpow_mem hbH s')
                have hbm_a' : G.mul (G.gpow b s') (G.gpow a0 ma) =
                    G.mul (G.mul (G.gpow a0 ma) (G.gpow b s')) (G.gpow c s') :=
                  (gpow_comm_central G (G.gpow a0 ma) b c hba_eq hc_a hc_b).2.1 s'
                have hcs_a : G.mul (G.gpow c s') (G.gpow a0 ma) = G.mul (G.gpow a0 ma) (G.gpow c s') :=
                  (Z.gpow_mem hcZ s').2 _ haH
                have hcs_b : G.mul (G.gpow c s') (G.gpow b s') = G.mul (G.gpow b s') (G.gpow c s') :=
                  (Z.gpow_mem hcZ s').2 _ (H.gpow_mem hbH s')
                have hcs_11 : G.gpow (G.gpow c s') 11 = G.one := by
                  rw [← G.gpow_mul, Nat.mul_comm s' 11, G.gpow_mul, hc11, G.gpow_one_pow]
                have hv_powk : G.gpow (G.gpow b 11) (11 ^ (k' + 1)) = G.one := by
                  rcases elem_order_pow11 G H hk _ (hK_le_H _ hvK) with ⟨ev', hev'_le, _, hv'_pow, _, _, _⟩
                  have hdvd : 11 ^ ev' ∣ 11 ^ (k' + 1) := by
                    rw [show k' + 1 = ev' + (k' + 1 - ev') by omega, Nat.pow_add]; exact Nat.dvd_mul_right _ _
                  rcases hdvd with ⟨q, hq⟩; rw [hq, G.gpow_mul, hv'_pow, G.gpow_one_pow]
                have hy11 : G.gpow y 11 = G.one := by
                  have h11 := gpow_11_mul_of_central_comm G (G.gpow a0 ma) (G.gpow b s') (G.gpow c s')
                    hbm_a' hcs_a hcs_b hcs_11
                  have hsub : G.gpow (G.gpow b s') 11 = G.gpow (G.gpow b 11) (s * (11 ^ (k' + 1) - 1)) := by
                    rw [← G.gpow_mul, Nat.mul_comm s' 11, G.gpow_mul]
                  rw [h11]
                  calc G.mul (G.gpow (G.gpow a0 ma) 11) (G.gpow (G.gpow b s') 11)
                      = G.mul (G.gpow (G.gpow b 11) s) (G.gpow (G.gpow b 11) (s * (11 ^ (k' + 1) - 1))) := by
                          rw [hs, hsub]
                    _ = G.gpow (G.gpow b 11) (s + s * (11 ^ (k' + 1) - 1)) := by rw [← G.gpow_add]
                    _ = G.gpow (G.gpow b 11) (11 ^ (k' + 1) * s) := by
                          have hpos_k := pow_11_pos (k' + 1)
                          rw [show s + s * (11 ^ (k' + 1) - 1) = 11 ^ (k' + 1) * s by
                            calc s + s * (11 ^ (k' + 1) - 1)
                                = s * 1 + s * (11 ^ (k' + 1) - 1) := by rw [Nat.mul_one]
                              _ = s * (1 + (11 ^ (k' + 1) - 1)) := (Nat.mul_add _ _ _).symm
                              _ = s * 11 ^ (k' + 1) := by rw [show 1 + (11 ^ (k' + 1) - 1) = 11 ^ (k' + 1) by omega]
                              _ = 11 ^ (k' + 1) * s := Nat.mul_comm _ _]
                    _ = G.one := by rw [G.gpow_mul, hv_powk, G.gpow_one_pow]
                have hy_not_cent : G.mul b y ≠ G.mul y b := by
                  intro hcomm
                  apply hb_nc
                  have hbs'_comm : G.mul b (G.gpow b s') = G.mul (G.gpow b s') b := by
                    have hc := G.gpow_comm_of_comm (a := b) (b := b) rfl 1 s'
                    rw [G.gpow_one] at hc; exact hc
                  have h1 : G.mul (G.mul b (G.gpow a0 ma)) (G.gpow b s') =
                      G.mul (G.mul (G.gpow a0 ma) b) (G.gpow b s') := by
                    rw [G.mul_assoc b (G.gpow a0 ma) (G.gpow b s'), hcomm]
                    dsimp only [y]
                    rw [G.mul_assoc (G.gpow a0 ma) (G.gpow b s') b, ← hbs'_comm, ← G.mul_assoc]
                  exact G.mul_right_cancel h1
                have hy1 : y ≠ G.one := fun h0 => hy_not_cent (by rw [h0, G.mul_one, G.one_mul])
                have hyc : G.mul c y = G.mul y c := hcZ.2 y hyH
                refine ⟨c, y, hcH, hyH, hc1, hy1, hyc, hc11, hy11, ?_⟩
                intro r _ hyr
                apply hy_not_cent
                rw [hyr]; exact ((Z.gpow_mem hcZ r).2 _ hbH).symm
            · rcases hKz with ⟨x1, x2, hx1, hx2, hx1_1, hx2_1, hcomm, hx1_11, hx2_11, hnd⟩
              exact ⟨x1, x2, hK_le_H _ hx1, hK_le_H _ hx2, hx1_1, hx2_1, hcomm, hx1_11, hx2_11, hnd⟩

end Part6A

-- Part 6B: Free O(6) action on S^5 excludes (Z/11Z)^2

namespace Part6B

-- O6 group laws
theorem o6_mul_assoc (A B C : O6) : (A.mul B).mul C = A.mul (B.mul C) :=
  O6.ext (matMul_assoc A.mat B.mat C.mat)

theorem o6_one_mul (A : O6) : O6.id.mul A = A :=
  O6.ext (matMul_id_left A.mat)

theorem o6_mul_one (A : O6) : A.mul O6.id = A :=
  O6.ext (matMul_id_right A.mat)

theorem o6_pow_add (A : O6) (m n : Nat) : A.pow (m + n) = (A.pow m).mul (A.pow n) := by
  induction n with
  | zero => simp [O6.pow, o6_mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, O6.pow, ih, O6.pow, o6_mul_assoc]

theorem o6_pow_mul_left (A B : O6) (h : A.mul B = B.mul A) (r : Nat) :
    (A.pow r).mul B = B.mul (A.pow r) := by
  induction r with
  | zero => simp [O6.pow, o6_one_mul, o6_mul_one]
  | succ r ih =>
    calc ((A.pow r).mul A).mul B = (A.pow r).mul (A.mul B) := o6_mul_assoc _ _ _
      _ = (A.pow r).mul (B.mul A) := by rw [h]
      _ = ((A.pow r).mul B).mul A := (o6_mul_assoc _ _ _).symm
      _ = (B.mul (A.pow r)).mul A := by rw [ih]
      _ = B.mul ((A.pow r).mul A) := o6_mul_assoc _ _ _

theorem o6_pow_mul_comm (A B : O6) (h : A.mul B = B.mul A) (r s : Nat) :
    (A.pow r).mul (B.pow s) = (B.pow s).mul (A.pow r) := by
  induction s with
  | zero => simp [O6.pow, o6_mul_one, o6_one_mul]
  | succ s ih =>
    calc (A.pow r).mul ((B.pow s).mul B)
        = ((A.pow r).mul (B.pow s)).mul B := (o6_mul_assoc _ _ _).symm
      _ = ((B.pow s).mul (A.pow r)).mul B := by rw [ih]
      _ = (B.pow s).mul ((A.pow r).mul B) := o6_mul_assoc _ _ _
      _ = (B.pow s).mul (B.mul (A.pow r)) := by rw [o6_pow_mul_left A B h r]
      _ = ((B.pow s).mul B).mul (A.pow r) := (o6_mul_assoc _ _ _).symm

theorem o6_pow_11_mul (A : O6) (h11 : A.pow 11 = O6.id) :
    ∀ q r : Nat, A.pow (11 * q + r) = A.pow r := by
  intro q r
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : 11 * (q + 1) + r = (11 * q + r) + 11 := by omega
    rw [hmul, o6_pow_add, h11, o6_mul_one, ih]

theorem o6_pow_mod_11 (A : O6) (h11 : A.pow 11 = O6.id) (k : Nat) :
    A.pow (k % 11) = A.pow k := by
  have h := o6_pow_11_mul A h11 (k / 11) (k % 11)
  rw [Nat.div_add_mod] at h
  exact h.symm

-- Finite CReal sums
noncomputable def sumFinR : (n : Nat) → (Fin n → CReal) → CReal
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFinR n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem sumFinR_congr {n : Nat} {f g : Fin n → CReal} (h : ∀ i, f i = g i) :
    sumFinR n f = sumFinR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinR]
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    congr 1
    exact ih (fun i => h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

theorem sumFinR_zero (n : Nat) : sumFinR n (fun _ => (0 : CReal)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinR, ih, CReal.zero_add]

theorem sumFinR_add {n : Nat} (f g : Fin n → CReal) :
    sumFinR n (fun i => f i + g i) = sumFinR n f + sumFinR n g := by
  induction n with
  | zero => simp only [sumFinR, CReal.add_zero]
  | succ n ih =>
    simp only [sumFinR, ih]
    ac_rfl

theorem sumFinR_mul_left {n : Nat} (c : CReal) (f : Fin n → CReal) :
    c * sumFinR n f = sumFinR n (fun i => c * f i) := by
  induction n with
  | zero => simp only [sumFinR, CReal.mul_zero]
  | succ n ih =>
    simp only [sumFinR, CReal.left_distrib, ih]

theorem sumFinR_mul_right {n : Nat} (f : Fin n → CReal) (c : CReal) :
    sumFinR n f * c = sumFinR n (fun i => f i * c) := by
  induction n with
  | zero => simp only [sumFinR, CReal.zero_mul]
  | succ n ih =>
    simp only [sumFinR, CReal.right_distrib, ih]

theorem sumFinR_swap (m n : Nat) (f : Fin m → Fin n → CReal) :
    sumFinR m (fun i => sumFinR n (fun j => f i j)) =
    sumFinR n (fun j => sumFinR m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinR]
    exact (sumFinR_zero n).symm
  | succ m ih =>
    simp only [sumFinR]
    rw [ih (fun i j => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ j), ← sumFinR_add]

theorem sumFin6_zero : sumFin6 (fun _ => (0 : CReal)) = 0 := by
  simp only [sumFin6, CReal.add_zero]

theorem sumFin6_sumFinR (n : Nat) (f : Fin 6 → Fin n → CReal) :
    sumFin6 (fun i => sumFinR n (fun r => f i r)) =
    sumFinR n (fun r => sumFin6 (fun i => f i r)) := by
  induction n with
  | zero => simp only [sumFinR, sumFin6_zero]
  | succ n ih =>
    simp only [sumFinR]
    rw [sumFin6_add, ih (fun i r => f i ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)]

theorem sumFinR_const_pos (n : Nat) (c : CReal) (hc : CReal.pos c) :
    CReal.pos (sumFinR (n + 1) (fun _ => c)) := by
  induction n with
  | zero =>
    simp only [sumFinR, CReal.add_zero]
    exact hc
  | succ n ih =>
    simp only [sumFinR]
    exact CReal.pos_add hc ih

theorem sumFinR_single_zero {n : Nat} (f : Fin (n + 1) → CReal)
    (h0 : ∀ i : Fin (n + 1), i.1 ≠ 0 → f i = 0) :
    sumFinR (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ := by
  simp only [sumFinR]
  have hrest : sumFinR n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = 0 := by
    rw [sumFinR_congr (fun i => h0 ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_ne_zero i.1))]
    exact sumFinR_zero n
  rw [hrest, CReal.add_zero]

theorem sumFinR_ite_eq {n : Nat} (a : Fin n) (f : Fin n → CReal) :
    sumFinR n (fun b => if a = b then f b else 0) = f a := by
  induction n with
  | zero => exact absurd a.2 (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [sumFinR]
    by_cases ha0 : a.1 = 0
    · have ha : a = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext ha0
      subst ha
      have hrest : sumFinR n (fun i => if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) =
          ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ then f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else 0) = 0 := by
        rw [sumFinR_congr (g := fun _ => (0 : CReal)) (fun i => by
          have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
            intro heq; exact Nat.zero_ne_add_one i.1 (congrArg Fin.val heq)
          exact Part6A.my_ite_neg hne)]
        exact sumFinR_zero n
      rw [Part6A.my_ite_pos rfl, hrest, CReal.add_zero]
    · have hne0 : a ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun heq => ha0 (congrArg Fin.val heq)
      have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha0
      let a' : Fin n := ⟨a.1 - 1, by omega⟩
      have ha_eq : a = ⟨a'.1 + 1, Nat.succ_lt_succ a'.2⟩ := Fin.ext (Nat.sub_add_cancel ha_pos).symm
      have hrest : sumFinR n (fun i => if a = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ then
          f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else 0) =
          sumFinR n (fun i => if a' = i then f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ else 0) := by
        apply sumFinR_congr
        intro i
        have hiff : a = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ↔ a' = i := by
          constructor
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; change a.1 = i.1 + 1 at hv; change a.1 - 1 = i.1; omega
          · intro h; rw [ha_eq, h]
        by_cases h1 : a' = i
        · rw [Part6A.my_ite_pos (hiff.mpr h1), Part6A.my_ite_pos h1]
        · have h2 : a ≠ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := fun h => h1 (hiff.mp h)
          rw [Part6A.my_ite_neg h2, Part6A.my_ite_neg h1]
      rw [Part6A.my_ite_neg hne0, CReal.zero_add, hrest, ih a']
      exact congrArg f ha_eq.symm

theorem sumFinR_ite_eq' {n : Nat} (b : Fin n) (c : CReal) :
    sumFinR n (fun a => if a = b then c else 0) = c := by
  have heq : (fun a : Fin n => if a = b then c else 0) =
      (fun a : Fin n => if b = a then (fun _ => c) a else 0) := by
    funext a
    by_cases h : a = b
    · subst h; simp only [↓reduceIte]
    · have h' : b ≠ a := Ne.symm h
      simp only [h, h', ↓reduceIte]
  rw [heq, sumFinR_ite_eq b (fun _ => c)]

theorem sumFinR_bij {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ x, τ (σ x) = x) (hτσ : ∀ y, σ (τ y) = y) (f : Fin n → CReal) :
    sumFinR n (fun i => f (σ i)) = sumFinR n f := by
  calc sumFinR n (fun i => f (σ i))
      = sumFinR n (fun i => sumFinR n (fun j => if σ i = j then f j else 0)) := by
          apply sumFinR_congr; intro i; exact (sumFinR_ite_eq (σ i) f).symm
    _ = sumFinR n (fun j => sumFinR n (fun i => if σ i = j then f j else 0)) :=
          sumFinR_swap n n _
    _ = sumFinR n (fun j => sumFinR n (fun i => if i = τ j then f j else 0)) := by
          apply sumFinR_congr; intro j; apply sumFinR_congr; intro i
          have hiff : σ i = j ↔ i = τ j :=
            ⟨fun h => by rw [← h, hστ], fun h => by rw [h, hτσ]⟩
          by_cases h1 : i = τ j
          · rw [Part6A.my_ite_pos (hiff.mpr h1), Part6A.my_ite_pos h1]
          · have h2 : σ i ≠ j := fun h => h1 (hiff.mp h)
            rw [Part6A.my_ite_neg h2, Part6A.my_ite_neg h1]
    _ = sumFinR n f := by
          apply sumFinR_congr; intro j; exact sumFinR_ite_eq' (τ j) (f j)

-- Cyclic shifts on Fin 11
theorem sumFinR_shift11 (d : Nat) (f : Fin 11 → CReal) :
    sumFinR 11 (fun i => f ⟨(i.1 + d) % 11, Nat.mod_lt _ (by decide)⟩) = sumFinR 11 f := by
  let d' : Fin 11 := ⟨d % 11, Nat.mod_lt _ (by decide)⟩
  let invd : Fin 11 := ⟨(11 - d % 11) % 11, Nat.mod_lt _ (by decide)⟩
  let σ : Fin 11 → Fin 11 := fun i => ⟨(i.1 + d'.1) % 11, Nat.mod_lt _ (by decide)⟩
  let τ : Fin 11 → Fin 11 := fun j => ⟨(j.1 + invd.1) % 11, Nat.mod_lt _ (by decide)⟩
  have h1 : ∀ x : Fin 11, τ (σ x) = x := by
    intro x
    apply Fin.ext
    change ((x.1 + d'.1) % 11 + invd.1) % 11 = x.1
    dsimp only [d', invd]
    have hd : d % 11 < 11 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mod ((x.1 + d % 11) % 11), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_lt hd), Nat.add_mod, Nat.mod_self,
        Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.2]
  have h2 : ∀ y : Fin 11, σ (τ y) = y := by
    intro y
    apply Fin.ext
    change ((y.1 + invd.1) % 11 + d'.1) % 11 = y.1
    dsimp only [d', invd]
    have hd : d % 11 < 11 := Nat.mod_lt _ (by decide)
    calc ((y.1 + (11 - d % 11) % 11) % 11 + d % 11) % 11
        = (y.1 + ((11 - d % 11) % 11 + d % 11)) % 11 := by
          rw [Nat.add_mod ((y.1 + (11 - d % 11) % 11) % 11), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      _ = (y.1 + ((11 - d % 11) + d % 11)) % 11 := by
          rw [Nat.add_mod y.1,
              Nat.add_mod ((11 - d % 11) % 11) (d % 11),
              Nat.mod_mod (11 - d % 11) 11,
              ← Nat.add_mod (11 - d % 11) (d % 11),
              ← Nat.add_mod y.1]
      _ = y.1 := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hd), Nat.add_mod, Nat.mod_self,
              Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt y.2]
  have heq : (fun i : Fin 11 => f ⟨(i.1 + d) % 11, Nat.mod_lt _ (by decide)⟩) =
      (fun i : Fin 11 => f (σ i)) := by
    funext i
    congr 1
    apply Fin.ext
    change (i.1 + d) % 11 = (i.1 + d % 11) % 11
    rw [Nat.add_mod, Nat.mod_eq_of_lt i.2]
  rw [heq]
  exact sumFinR_bij σ τ h1 h2 f

theorem inv_mod_11_exists (s : Fin 11) (hs : s.1 ≠ 0) :
    ∃ u : Fin 11, (u.1 * s.1) % 11 = 1 := by
  have hall : ∀ s : Fin 11, s.1 ≠ 0 → ∃ u : Fin 11, (u.1 * s.1) % 11 = 1 := by decide
  exact hall s hs

theorem mul_inv_cancel_fin11_left (r u : Fin 11) (hru : (u.1 * r.1) % 11 = 1) (x : Fin 11) :
    (((x.1 * r.1) % 11) * u.1) % 11 = x.1 := by
  rw [Nat.mul_mod ((x.1 * r.1) % 11), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_assoc, Nat.mul_comm r.1 u.1,
      Nat.mul_mod x.1, hru, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt x.2]

theorem mul_inv_cancel_fin11_right (r u : Fin 11) (hru : (u.1 * r.1) % 11 = 1) (y : Fin 11) :
    (((y.1 * u.1) % 11) * r.1) % 11 = y.1 := by
  rw [Nat.mul_mod ((y.1 * u.1) % 11), Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_assoc, Nat.mul_mod y.1, hru, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt y.2]

theorem sumFinR_mul_shift11 (r : Fin 11) (hr : r.1 ≠ 0) (f : Fin 11 → CReal) :
    sumFinR 11 (fun j => f ⟨(j.1 * r.1) % 11, Nat.mod_lt _ (by decide)⟩) = sumFinR 11 f := by
  obtain ⟨u, hru⟩ := inv_mod_11_exists r hr
  let σ : Fin 11 → Fin 11 := fun j => ⟨(j.1 * r.1) % 11, Nat.mod_lt _ (by decide)⟩
  let τ : Fin 11 → Fin 11 := fun k => ⟨(k.1 * u.1) % 11, Nat.mod_lt _ (by decide)⟩
  have h1 : ∀ x : Fin 11, τ (σ x) = x := fun x =>
    Fin.ext (mul_inv_cancel_fin11_left r u hru x)
  have h2 : ∀ y : Fin 11, σ (τ y) = y := fun y =>
    Fin.ext (mul_inv_cancel_fin11_right r u hru y)
  exact sumFinR_bij σ τ h1 h2 f

-- Shift representation on Fin 11 -> CReal
noncomputable def rot (e : Nat) (u : Fin 11 → CReal) : Fin 11 → CReal :=
  fun m => u ⟨(m.1 + e) % 11, Nat.mod_lt _ (by decide)⟩

theorem rot_zero (u : Fin 11 → CReal) : rot 0 u = u := by
  funext m
  simp only [rot, Nat.add_zero, Nat.mod_eq_of_lt m.2]

theorem rot_mod_11 (e : Nat) (u : Fin 11 → CReal) : rot (e % 11) u = rot e u := by
  funext m
  simp only [rot, Nat.add_mod_mod]

noncomputable def w0 : Fin 11 → CReal :=
  fun m => if m.1 = 0 then 1 else if m.1 = 1 then -1 else 0

theorem w0_zero : w0 ⟨0, by decide⟩ = 1 := by
  simp [w0]

theorem sumFinR_w0 : sumFinR 11 w0 = 0 := by
  have heq : w0 = (fun m : Fin 11 => (if m = ⟨0, by decide⟩ then (1 : CReal) else 0) +
      (if m = ⟨1, by decide⟩ then (-1 : CReal) else 0)) := by
    funext m
    rcases m with ⟨mv, hmv⟩
    by_cases h0 : mv = 0
    · subst h0; simp [w0, CReal.add_zero]
    · by_cases h1 : mv = 1
      · subst h1; simp [w0, CReal.zero_add]
      · have hm0 : (⟨mv, hmv⟩ : Fin 11) ≠ ⟨0, by decide⟩ := fun h => h0 (congrArg Fin.val h)
        have hm1 : (⟨mv, hmv⟩ : Fin 11) ≠ ⟨1, by decide⟩ := fun h => h1 (congrArg Fin.val h)
        dsimp only [w0]
        rw [Part6A.my_ite_neg h0, Part6A.my_ite_neg h1,
            Part6A.my_ite_neg hm0, Part6A.my_ite_neg hm1, CReal.add_zero]
  rw [heq, sumFinR_add,
      sumFinR_ite_eq' (⟨0, by decide⟩ : Fin 11) (1 : CReal),
      sumFinR_ite_eq' (⟨1, by decide⟩ : Fin 11) (-1 : CReal),
      CReal.add_neg_cancel]

theorem sumFinR_rot_mul_shift_w0 (r : Fin 11) (hr : r.1 ≠ 0) (m : Fin 11) (d : Nat) :
    sumFinR 11 (fun j => rot (j.1 * r.1 + d) w0 m) = 0 := by
  let g : Fin 11 → CReal := fun t => w0 ⟨(t.1 + (m.1 + d)) % 11, Nat.mod_lt _ (by decide)⟩
  have heq : (fun j : Fin 11 => rot (j.1 * r.1 + d) w0 m) =
      (fun j : Fin 11 => g ⟨(j.1 * r.1) % 11, Nat.mod_lt _ (by decide)⟩) := by
    funext j
    simp only [rot, g]
    congr 1
    apply Fin.ext
    calc (m.1 + (j.1 * r.1 + d)) % 11
        = (j.1 * r.1 + (m.1 + d)) % 11 := by congr 1; omega
      _ = ((j.1 * r.1) % 11 + (m.1 + d) % 11) % 11 := Nat.add_mod _ _ _
      _ = (((j.1 * r.1) % 11) % 11 + (m.1 + d) % 11) % 11 := by rw [Nat.mod_mod]
      _ = ((j.1 * r.1) % 11 + (m.1 + d)) % 11 := (Nat.add_mod _ _ _).symm
  rw [heq, sumFinR_mul_shift11 r hr g]
  have h2 : sumFinR 11 g = sumFinR 11 w0 := sumFinR_shift11 (m.1 + d) w0
  rw [h2, sumFinR_w0]

noncomputable def e0 : Fin 6 → Fin 11 → CReal :=
  fun i m => if i.1 = 0 then w0 m else 0

noncomputable def matVecCyc (M : Mat6) (u : Fin 6 → Fin 11 → CReal) : Fin 6 → Fin 11 → CReal :=
  fun i m => matVec M (fun i' => u i' m) i

theorem matVecCyc_matMul (A B : Mat6) (u : Fin 6 → Fin 11 → CReal) :
    matVecCyc A (matVecCyc B u) = matVecCyc (matMul A B) u := by
  funext i m
  exact (congrFun (matVec_matMul A B (fun i' => u i' m)) i).symm

noncomputable def Pi (a b : O6) (j k : Fin 11) : Fin 6 → Fin 11 → CReal :=
  fun i m => sumFinR 11 (fun r => sumFinR 11 (fun s =>
    matVecCyc ((a.pow r.1).mul (b.pow s.1)).mat
      (fun i' => rot (j.1 * r.1 + k.1 * s.1) (e0 i')) i m))

-- Fixpoint property of Pi a b j k
theorem matVecCyc_Pi_fixed (a b : O6) (hcomm : a.mul b = b.mul a)
    (ha11 : a.pow 11 = O6.id) (hb11 : b.pow 11 = O6.id)
    (j k r0 s0 : Fin 11) (h0 : (r0.1 * j.1 + s0.1 * k.1) % 11 = 0) :
    matVecCyc ((a.pow r0.1).mul (b.pow s0.1)).mat (Pi a b j k) = Pi a b j k := by
  let g0 := (a.pow r0.1).mul (b.pow s0.1)
  funext i m
  change matVec g0.mat (fun i' => sumFinR 11 (fun r => sumFinR 11 (fun s =>
    matVecCyc ((a.pow r.1).mul (b.pow s.1)).mat
      (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i'')) i' m))) i = Pi a b j k i m
  unfold matVec
  rw [sumFin6_congr (fun i' => sumFinR_mul_left _ _), sumFin6_sumFinR]
  have hswap1 : sumFinR 11 (fun r => sumFin6 (fun i' => g0.mat i i' *
      sumFinR 11 (fun s => matVecCyc ((a.pow r.1).mul (b.pow s.1)).mat
        (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i'')) i' m))) =
    sumFinR 11 (fun r => sumFinR 11 (fun s =>
      matVecCyc (g0.mul ((a.pow r.1).mul (b.pow s.1))).mat
        (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i'')) i m)) := by
    apply sumFinR_congr
    intro r
    rw [sumFin6_congr (fun i' => sumFinR_mul_left _ _), sumFin6_sumFinR]
    apply sumFinR_congr
    intro s
    have hmv := matVecCyc_matMul g0.mat ((a.pow r.1).mul (b.pow s.1)).mat
      (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i''))
    exact congrFun (congrFun hmv i) m
  rw [hswap1]
  let F : Fin 11 → Fin 11 → CReal := fun r s =>
    matVecCyc ((a.pow r.1).mul (b.pow s.1)).mat
      (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i'')) i m
  have hshift : ∀ r s : Fin 11,
      matVecCyc (g0.mul ((a.pow r.1).mul (b.pow s.1))).mat
        (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i'')) i m =
      F ⟨(r.1 + r0.1) % 11, Nat.mod_lt _ (by decide)⟩
        ⟨(s.1 + s0.1) % 11, Nat.mod_lt _ (by decide)⟩ := by
    intro r s
    have hgmul : g0.mul ((a.pow r.1).mul (b.pow s.1)) =
        (a.pow ((r.1 + r0.1) % 11)).mul (b.pow ((s.1 + s0.1) % 11)) := by
      dsimp only [g0]
      calc ((a.pow r0.1).mul (b.pow s0.1)).mul ((a.pow r.1).mul (b.pow s.1))
          = (a.pow r0.1).mul ((b.pow s0.1).mul ((a.pow r.1).mul (b.pow s.1))) := o6_mul_assoc _ _ _
        _ = (a.pow r0.1).mul (((b.pow s0.1).mul (a.pow r.1)).mul (b.pow s.1)) := by rw [o6_mul_assoc]
        _ = (a.pow r0.1).mul (((a.pow r.1).mul (b.pow s0.1)).mul (b.pow s.1)) := by
            rw [o6_pow_mul_comm a b hcomm r.1 s0.1]
        _ = ((a.pow r0.1).mul (a.pow r.1)).mul ((b.pow s0.1).mul (b.pow s.1)) := by
            rw [o6_mul_assoc, o6_mul_assoc]
        _ = (a.pow (r0.1 + r.1)).mul (b.pow (s0.1 + s.1)) := by rw [o6_pow_add, o6_pow_add]
        _ = (a.pow (r.1 + r0.1)).mul (b.pow (s.1 + s0.1)) := by
            rw [Nat.add_comm r0.1 r.1, Nat.add_comm s0.1 s.1]
        _ = (a.pow ((r.1 + r0.1) % 11)).mul (b.pow ((s.1 + s0.1) % 11)) := by
            rw [o6_pow_mod_11 a ha11, o6_pow_mod_11 b hb11]
    have hrot : ∀ i'', rot (j.1 * r.1 + k.1 * s.1) (e0 i'') =
        rot (j.1 * ((r.1 + r0.1) % 11) + k.1 * ((s.1 + s0.1) % 11)) (e0 i'') := by
      intro i''
      rw [← rot_mod_11 (j.1 * r.1 + k.1 * s.1),
          ← rot_mod_11 (j.1 * ((r.1 + r0.1) % 11) + k.1 * ((s.1 + s0.1) % 11))]
      have hmod : (j.1 * ((r.1 + r0.1) % 11) + k.1 * ((s.1 + s0.1) % 11)) % 11 =
          (j.1 * r.1 + k.1 * s.1) % 11 := by
        have h1 : (j.1 * ((r.1 + r0.1) % 11) + k.1 * ((s.1 + s0.1) % 11)) % 11 =
            (j.1 * (r.1 + r0.1) + k.1 * (s.1 + s0.1)) % 11 := by
          rw [Nat.add_mod, Nat.mul_mod j.1 ((r.1 + r0.1) % 11), Nat.mod_mod,
              ← Nat.mul_mod, Nat.mul_mod k.1 ((s.1 + s0.1) % 11), Nat.mod_mod,
              ← Nat.mul_mod, ← Nat.add_mod]
        have h2 : j.1 * (r.1 + r0.1) + k.1 * (s.1 + s0.1) =
            (j.1 * r.1 + k.1 * s.1) + (r0.1 * j.1 + s0.1 * k.1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm j.1 r0.1, Nat.mul_comm k.1 s0.1]
          omega
        rw [h1, h2, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod]
      rw [hmod]
    have hfn : (fun i'' => rot (j.1 * r.1 + k.1 * s.1) (e0 i'')) =
        (fun i'' => rot (j.1 * ((r.1 + r0.1) % 11) + k.1 * ((s.1 + s0.1) % 11)) (e0 i'')) :=
      funext hrot
    rw [hgmul, hfn]
  rw [sumFinR_congr (fun r => sumFinR_congr (fun s => hshift r s))]
  rw [sumFinR_congr (fun r => sumFinR_shift11 s0.1 (F ⟨(r.1 + r0.1) % 11, Nat.mod_lt _ (by decide)⟩))]
  exact sumFinR_shift11 r0.1 (fun r => sumFinR 11 (F r))

theorem exists_orth_pair_11 (j k : Fin 11) :
    ∃ r0 s0 : Fin 11, (r0.1 ≠ 0 ∨ s0.1 ≠ 0) ∧ (r0.1 * j.1 + s0.1 * k.1) % 11 = 0 := by
  by_cases hj : j.1 = 0
  · refine ⟨⟨1, by decide⟩, ⟨0, by decide⟩, Or.inl (by decide), ?_⟩
    simp [hj]
  · refine ⟨⟨(11 - k.1) % 11, Nat.mod_lt _ (by decide)⟩, j, Or.inr hj, ?_⟩
    have hk : k.1 < 11 := k.2
    have h1 : (((11 - k.1) % 11) * j.1 + j.1 * k.1) % 11 =
        ((11 - k.1) * j.1 + j.1 * k.1) % 11 := by
      rw [Nat.add_mod, Nat.mul_mod ((11 - k.1) % 11) j.1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have h2 : (11 - k.1) * j.1 + j.1 * k.1 = 11 * j.1 := by
      rw [Nat.mul_comm j.1 k.1, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    rw [h1, h2, Nat.mul_mod_right]

-- Nonvanishing of Pi a b j k for some (j, k)
theorem exists_Pi_nonzero (a b : O6) :
    ∃ j k : Fin 11, Pi a b j k ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by
  let S := sumFinR 11 (fun j => sumFinR 11 (fun k =>
    Pi a b j k ⟨0, by decide⟩ ⟨0, by decide⟩))
  have hS_eq : S = sumFinR 11 (fun _ : Fin 11 => sumFinR 11 (fun _ : Fin 11 => (1 : CReal))) := by
    dsimp only [S, Pi]
    rw [sumFinR_congr (fun j => sumFinR_swap 11 11 _)]
    rw [sumFinR_swap 11 11]
    rw [sumFinR_congr (fun r => sumFinR_congr (fun j => sumFinR_swap 11 11 _))]
    rw [sumFinR_congr (fun r => sumFinR_swap 11 11 _)]
    have hinner : ∀ r s : Fin 11,
        sumFinR 11 (fun j => sumFinR 11 (fun k =>
          matVecCyc ((a.pow r.1).mul (b.pow s.1)).mat
            (fun i' => rot (j.1 * r.1 + k.1 * s.1) (e0 i')) ⟨0, by decide⟩ ⟨0, by decide⟩)) =
        sumFin6 (fun i' => ((a.pow r.1).mul (b.pow s.1)).mat ⟨0, by decide⟩ i' *
          sumFinR 11 (fun j => sumFinR 11 (fun k =>
            rot (j.1 * r.1 + k.1 * s.1) (e0 i') ⟨0, by decide⟩))) := by
      intro r s
      change sumFinR 11 (fun j => sumFinR 11 (fun k =>
        sumFin6 (fun i' => ((a.pow r.1).mul (b.pow s.1)).mat ⟨0, by decide⟩ i' *
          rot (j.1 * r.1 + k.1 * s.1) (e0 i') ⟨0, by decide⟩))) = _
      rw [sumFinR_congr (fun j => (sumFin6_sumFinR 11 _).symm), (sumFin6_sumFinR 11 _).symm]
      apply sumFin6_congr
      intro i'
      rw [sumFinR_congr (fun j => (sumFinR_mul_left _ _).symm), ← sumFinR_mul_left]
    rw [sumFinR_congr (fun r => sumFinR_congr (fun s => hinner r s))]
    have hvanish : ∀ r s : Fin 11, (r.1 ≠ 0 ∨ s.1 ≠ 0) →
        sumFin6 (fun i' => ((a.pow r.1).mul (b.pow s.1)).mat ⟨0, by decide⟩ i' *
          sumFinR 11 (fun j => sumFinR 11 (fun k =>
            rot (j.1 * r.1 + k.1 * s.1) (e0 i') ⟨0, by decide⟩))) = 0 := by
      intro r s hrs
      have hterm0 : ∀ i' : Fin 6,
          sumFinR 11 (fun j => sumFinR 11 (fun k =>
            rot (j.1 * r.1 + k.1 * s.1) (e0 i') ⟨0, by decide⟩)) = 0 := by
        intro i'
        by_cases hi' : i'.1 = 0
        · have he0 : e0 i' = w0 := by
            funext m
            simp only [e0, hi', ↓reduceIte]
          rw [he0]
          rcases hrs with hr | hs
          · rw [sumFinR_swap 11 11]
            rw [sumFinR_congr (fun k => sumFinR_rot_mul_shift_w0 r hr ⟨0, by decide⟩ (k.1 * s.1))]
            exact sumFinR_zero 11
          · have hrotk : ∀ j : Fin 11,
                sumFinR 11 (fun k => rot (j.1 * r.1 + k.1 * s.1) w0 ⟨0, by decide⟩) = 0 := by
              intro j
              have hcomm' : (fun k : Fin 11 => rot (j.1 * r.1 + k.1 * s.1) w0 ⟨0, by decide⟩) =
                  (fun k : Fin 11 => rot (k.1 * s.1 + j.1 * r.1) w0 ⟨0, by decide⟩) := by
                funext k
                rw [Nat.add_comm]
              rw [hcomm']
              exact sumFinR_rot_mul_shift_w0 s hs ⟨0, by decide⟩ (j.1 * r.1)
            rw [sumFinR_congr hrotk]
            exact sumFinR_zero 11
        · have he0 : ∀ e m, rot e (e0 i') m = 0 := by
            intro e m
            simp only [rot, e0, hi', ↓reduceIte]
          rw [sumFinR_congr (fun j => sumFinR_congr (fun k => he0 _ _))]
          rw [sumFinR_congr (fun _ => sumFinR_zero 11)]
          exact sumFinR_zero 11
      rw [sumFin6_congr (fun i' => by rw [hterm0 i', CReal.mul_zero])]
      exact sumFin6_zero
    have h00 : sumFin6 (fun i' => ((a.pow 0).mul (b.pow 0)).mat ⟨0, by decide⟩ i' *
        sumFinR 11 (fun j => sumFinR 11 (fun k =>
          rot (j.1 * 0 + k.1 * 0) (e0 i') ⟨0, by decide⟩))) =
        sumFinR 11 (fun _ : Fin 11 => sumFinR 11 (fun _ : Fin 11 => (1 : CReal))) := by
      have hid : ((a.pow 0).mul (b.pow 0)).mat = matId := by
        simp only [O6.pow, o6_one_mul]; rfl
      rw [hid]
      have hid_entry : ∀ i' : Fin 6,
          matId ⟨0, by decide⟩ i' *
            sumFinR 11 (fun j => sumFinR 11 (fun k =>
              rot (j.1 * 0 + k.1 * 0) (e0 i') ⟨0, by decide⟩)) =
          if i' = ⟨0, by decide⟩ then
            sumFinR 11 (fun _ : Fin 11 => sumFinR 11 (fun _ : Fin 11 => (1 : CReal)))
          else 0 := by
        intro i'
        by_cases hi' : i' = ⟨0, by decide⟩
        · subst hi'
          have hid0 : matId ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by simp [matId]
          rw [hid0, CReal.one_mul, Part6A.my_ite_pos rfl]
          apply sumFinR_congr; intro _
          apply sumFinR_congr; intro _
          simp only [Nat.mul_zero, Nat.add_zero, rot_zero, e0, w0_zero, ↓reduceIte]
        · have hne : (⟨0, by decide⟩ : Fin 6) ≠ i' := Ne.symm hi'
          have hid0 : matId ⟨0, by decide⟩ i' = 0 := by unfold matId; exact Part6A.my_ite_neg hne
          rw [hid0, CReal.zero_mul, Part6A.my_ite_neg hi']
      rw [sumFin6_congr hid_entry]
      simp only [sumFin6]
      rw [Part6A.my_ite_pos (by decide : (0 : Fin 6) = ⟨0, by decide⟩),
          Part6A.my_ite_neg (by decide : (1 : Fin 6) ≠ ⟨0, by decide⟩),
          Part6A.my_ite_neg (by decide : (2 : Fin 6) ≠ ⟨0, by decide⟩),
          Part6A.my_ite_neg (by decide : (3 : Fin 6) ≠ ⟨0, by decide⟩),
          Part6A.my_ite_neg (by decide : (4 : Fin 6) ≠ ⟨0, by decide⟩),
          Part6A.my_ite_neg (by decide : (5 : Fin 6) ≠ ⟨0, by decide⟩)]
      simp only [CReal.add_zero]
    have houter : sumFinR 11 (fun r => sumFinR 11 (fun s =>
        sumFin6 (fun i' => ((a.pow r.1).mul (b.pow s.1)).mat ⟨0, by decide⟩ i' *
          sumFinR 11 (fun j => sumFinR 11 (fun k =>
            rot (j.1 * r.1 + k.1 * s.1) (e0 i') ⟨0, by decide⟩))))) =
        sumFinR 11 (fun _ : Fin 11 => sumFinR 11 (fun _ : Fin 11 => (1 : CReal))) := by
      rw [sumFinR_single_zero _ (fun r hr => by
        rw [sumFinR_congr (fun s => hvanish r s (Or.inl hr))]
        exact sumFinR_zero 11)]
      rw [sumFinR_single_zero _ (fun s hs => hvanish ⟨0, by decide⟩ s (Or.inr hs))]
      exact h00
    exact houter
  have hS_pos : CReal.pos S := by
    rw [hS_eq]
    apply sumFinR_const_pos 10
    apply sumFinR_const_pos 10
    exact CReal.ofQ_pos (by decide)
  have hS_ne : S ≠ 0 := fun hz => by rw [hz] at hS_pos; exact CReal.not_pos_zero hS_pos
  apply Classical.byContradiction
  intro hnone
  have hall : ∀ j k : Fin 11, Pi a b j k ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := fun j k =>
    Classical.byContradiction (fun hne => hnone ⟨j, k, hne⟩)
  have hS_zero : S = 0 := by
    dsimp only [S]
    rw [sumFinR_congr (fun j => by rw [sumFinR_congr (hall j), sumFinR_zero 11]), sumFinR_zero 11]
  exact hS_ne hS_zero

theorem pos_add_sq {x : CReal} (hx : CReal.pos x) (y : CReal) : CReal.pos (x + y * y) := by
  by_cases hy : y = 0
  · rw [hy, CReal.zero_mul, CReal.add_zero]
    exact hx
  · exact CReal.pos_add hx (CReal.sq_pos_of_ne_zero hy)

theorem o6_Z11Sq_has_fixed_point (a b : O6) (hcomm : a.mul b = b.mul a)
    (ha11 : a.pow 11 = O6.id) (hb11 : b.pow 11 = O6.id) :
    ∃ r0 s0 : Fin 11, (r0.1 ≠ 0 ∨ s0.1 ≠ 0) ∧
      ∃ x : S5, ((a.pow r0.1).mul (b.pow s0.1)).actS5 x = x := by
  obtain ⟨j, k, hjknz⟩ := exists_Pi_nonzero a b
  obtain ⟨r0, s0, hrs_ne, h0⟩ := exists_orth_pair_11 j k
  refine ⟨r0, s0, hrs_ne, ?_⟩
  let g0 := (a.pow r0.1).mul (b.pow s0.1)
  have hfix := matVecCyc_Pi_fixed a b hcomm ha11 hb11 j k r0 s0 h0
  let v : Vec6 := fun i => Pi a b j k i ⟨0, by decide⟩
  have hv0_ne : v ⟨0, by decide⟩ ≠ 0 := hjknz
  have hv_fix : matVec g0.mat v = v := by
    funext i
    exact congrFun (congrFun hfix i) ⟨0, by decide⟩
  have hv0_pos : CReal.pos (v 0 * v 0) := CReal.sq_pos_of_ne_zero hv0_ne
  have hnorm_pos : CReal.pos (normSq6 v) := by
    unfold normSq6 dot6 sumFin6
    exact pos_add_sq (pos_add_sq (pos_add_sq (pos_add_sq (pos_add_sq hv0_pos (v 1)) (v 2)) (v 3)) (v 4)) (v 5)
  obtain ⟨s, hs_pos, hs_sq⟩ := CReal.sqrt_pos hnorm_pos
  obtain ⟨c, hc_inv⟩ := CReal.inv_pos hs_pos
  let xVec : Vec6 := fun i => c * v i
  have hx_unit : IsUnit6 xVec := by
    unfold IsUnit6 normSq6 dot6
    have hmul : sumFin6 (fun i => (c * v i) * (c * v i)) =
        (c * c) * sumFin6 (fun i => v i * v i) := by
      rw [sumFin6_mul_left]
      apply sumFin6_congr
      intro i
      rw [CReal.mul_assoc, CReal.mul_assoc]
      congr 1
      rw [← CReal.mul_assoc, CReal.mul_comm (v i) c, CReal.mul_assoc]
    change sumFin6 (fun i => xVec i * xVec i) = 1
    rw [show (fun i => xVec i * xVec i) = (fun i => (c * v i) * (c * v i)) from rfl, hmul]
    change (c * c) * normSq6 v = 1
    rw [← hs_sq]
    calc (c * c) * (s * s) = (s * c) * (s * c) := by ac_rfl
      _ = 1 * 1 := by rw [hc_inv]
      _ = 1 := CReal.one_mul 1
  refine ⟨⟨xVec, hx_unit⟩, ?_⟩
  apply Subtype.ext
  change matVec g0.mat xVec = xVec
  funext i
  unfold matVec
  have hmv : sumFin6 (fun j' => g0.mat i j' * xVec j') = c * matVec g0.mat v i := by
    rw [matVec, sumFin6_mul_left]
    apply sumFin6_congr
    intro j'
    change g0.mat i j' * (c * v j') = c * (g0.mat i j' * v j')
    rw [← CReal.mul_assoc, CReal.mul_comm (g0.mat i j') c, CReal.mul_assoc]
  rw [hmv, hv_fix]

-- Connect Part6A.HasZ11Sq with free O6 action on S5
theorem gpow_hom {n : Nat} (G : Part6A.FinGroup n) (ι : Fin n → O6)
    (hone : ι G.one = O6.id) (hmul : ∀ u v, ι (G.mul u v) = (ι u).mul (ι v))
    (g : Fin n) (k : Nat) :
    ι (G.gpow g k) = (ι g).pow k := by
  induction k with
  | zero => exact hone
  | succ k ih =>
    rw [Part6A.FinGroup.gpow, hmul, ih, O6.pow]

theorem gpow_mod_11 {n : Nat} (G : Part6A.FinGroup n) (g : Fin n)
    (h11 : G.gpow g 11 = G.one) (k : Nat) :
    G.gpow g (k % 11) = G.gpow g k := by
  have hq : ∀ q r : Nat, G.gpow g (11 * q + r) = G.gpow g r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hmul : 11 * (q + 1) + r = (11 * q + r) + 11 := by omega
      rw [hmul, G.gpow_add, h11, G.mul_one, ih]
  have h := hq (k / 11) (k % 11)
  rw [Nat.div_add_mod] at h
  exact h.symm

theorem gpow_one_of_eq_one {n : Nat} (G : Part6A.FinGroup n) (g : Fin n) (u : Nat) :
    g = G.one → G.gpow g u = G.one := by
  intro hg
  subst hg
  exact G.gpow_one_pow u

theorem free_action_no_Z11Sq {n : Nat} (G : Part6A.FinGroup n) (H : Part6A.SubG G)
    (ι : Fin n → O6) (hone : ι G.one = O6.id)
    (hmul : ∀ u v, ι (G.mul u v) = (ι u).mul (ι v))
    (hfree : ∀ g : Fin n, g ≠ G.one → ∀ x : S5, (ι g).actS5 x ≠ x) :
    ¬ Part6A.HasZ11Sq G H := by
  rintro ⟨a, b, _, _, ha_ne, _, hcomm, ha11, hb11, hb_not_pow⟩
  have ha'_comm : (ι a).mul (ι b) = (ι b).mul (ι a) := by
    rw [← hmul, ← hmul, hcomm]
  have ha'11 : (ι a).pow 11 = O6.id := by
    rw [← gpow_hom G ι hone hmul a 11, ha11, hone]
  have hb'11 : (ι b).pow 11 = O6.id := by
    rw [← gpow_hom G ι hone hmul b 11, hb11, hone]
  obtain ⟨r0, s0, hrs_ne, x, hx_fix⟩ :=
    o6_Z11Sq_has_fixed_point (ι a) (ι b) ha'_comm ha'11 hb'11
  let g0 := G.mul (G.gpow a r0.1) (G.gpow b s0.1)
  have hg0_ι : ι g0 = ((ι a).pow r0.1).mul ((ι b).pow s0.1) := by
    dsimp only [g0]
    rw [hmul, gpow_hom G ι hone hmul, gpow_hom G ι hone hmul]
  have hg0_ne : g0 ≠ G.one := by
    intro hg0_one
    by_cases hs0 : s0.1 = 0
    · have hr0 : r0.1 ≠ 0 := hrs_ne.elim id (fun hs => absurd hs0 hs)
      have ha_r0 : G.gpow a r0.1 = G.one := by
        have h := hg0_one
        dsimp only [g0] at h
        rw [hs0, Part6A.FinGroup.gpow, G.mul_one] at h
        exact h
      obtain ⟨u, hu⟩ := inv_mod_11_exists r0 hr0
      have hau : G.gpow a (u.1 * r0.1) = G.one := by
        rw [Nat.mul_comm, G.gpow_mul, ha_r0, G.gpow_one_pow]
      have ha_eq : a = G.one := by
        calc a = G.gpow a 1 := by simp [Part6A.FinGroup.gpow, G.one_mul]
          _ = G.gpow a ((u.1 * r0.1) % 11) := by rw [hu]
          _ = G.gpow a (u.1 * r0.1) := gpow_mod_11 G a ha11 (u.1 * r0.1)
          _ = G.one := hau
      exact ha_ne ha_eq
    · obtain ⟨u, hu⟩ := inv_mod_11_exists s0 hs0
      have hpow_u : G.gpow g0 u.1 = G.one := gpow_one_of_eq_one G g0 u.1 hg0_one
      have hgpow_split : ∀ t : Nat,
          G.gpow (G.mul (G.gpow a r0.1) (G.gpow b s0.1)) t =
          G.mul (G.gpow a (r0.1 * t)) (G.gpow b (s0.1 * t)) := by
        intro t
        induction t with
        | zero => simp [Part6A.FinGroup.gpow, G.one_mul]
        | succ t ih =>
          rw [Part6A.FinGroup.gpow, ih]
          calc G.mul (G.mul (G.gpow a (r0.1 * t)) (G.gpow b (s0.1 * t)))
                (G.mul (G.gpow a r0.1) (G.gpow b s0.1))
              = G.mul (G.gpow a (r0.1 * t))
                  (G.mul (G.gpow b (s0.1 * t)) (G.mul (G.gpow a r0.1) (G.gpow b s0.1))) :=
                G.mul_assoc _ _ _
            _ = G.mul (G.gpow a (r0.1 * t))
                  (G.mul (G.mul (G.gpow b (s0.1 * t)) (G.gpow a r0.1)) (G.gpow b s0.1)) := by
                rw [G.mul_assoc]
            _ = G.mul (G.gpow a (r0.1 * t))
                  (G.mul (G.mul (G.gpow a r0.1) (G.gpow b (s0.1 * t))) (G.gpow b s0.1)) := by
                rw [G.gpow_comm_of_comm hcomm.symm (s0.1 * t) r0.1]
            _ = G.mul (G.mul (G.gpow a (r0.1 * t)) (G.gpow a r0.1))
                  (G.mul (G.gpow b (s0.1 * t)) (G.gpow b s0.1)) := by
                rw [G.mul_assoc, G.mul_assoc]
            _ = G.mul (G.gpow a (r0.1 * (t + 1))) (G.gpow b (s0.1 * (t + 1))) := by
                rw [Nat.mul_succ, Nat.mul_succ, G.gpow_add, G.gpow_add]
      have h1 : G.mul (G.gpow a (r0.1 * u.1)) (G.gpow b (s0.1 * u.1)) = G.one := by
        rw [← hgpow_split u.1]; exact hpow_u
      have hb_eq1 : G.gpow b (s0.1 * u.1) = b := by
        rw [Nat.mul_comm, ← gpow_mod_11 G b hb11, hu]
        simp [Part6A.FinGroup.gpow, G.one_mul]
      rw [hb_eq1] at h1
      let r1 := (r0.1 * u.1) % 11
      have h1' : G.mul (G.gpow a r1) b = G.one := by
        have hm := gpow_mod_11 G a ha11 (r0.1 * u.1)
        change G.gpow a r1 = G.gpow a (r0.1 * u.1) at hm
        rw [hm]; exact h1
      let r2 := (11 - r1) % 11
      have hr2_lt : r2 < 11 := Nat.mod_lt _ (by decide)
      have hadd : (r2 + r1) % 11 = 0 := by
        dsimp only [r2]
        have hr1_lt : r1 < 11 := Nat.mod_lt _ (by decide)
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt hr1_lt), Nat.mod_self]
      have hinv : G.gpow a r2 = G.inv (G.gpow a r1) := by
        have hmul_inv : G.mul (G.gpow a r2) (G.gpow a r1) = G.one := by
          rw [← G.gpow_add, ← gpow_mod_11 G a ha11 (r2 + r1), hadd]
          rfl
        have h := congrArg (fun z => G.mul z (G.inv (G.gpow a r1))) hmul_inv
        rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.one_mul] at h
        exact h
      have hb_pow : b = G.gpow a r2 := by
        have h := congrArg (fun z => G.mul (G.inv (G.gpow a r1)) z) h1'
        rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one] at h
        rw [h, hinv]
      exact hb_not_pow r2 hr2_lt hb_pow
  exact hfree g0 hg0_ne x (by rw [hg0_ι]; exact hx_fix)

end Part6B

-- Part 6C: No common finite-degree quotient & full Question 8.9 counterexample

section Part6C

theorem o6_inv_mul_cancel (A : O6) : A.inv.mul A = O6.id :=
  O6.ext A.orth.1

theorem o6_mul_inv_cancel (A : O6) : A.mul A.inv = O6.id :=
  O6.ext A.orth.2

theorem o6_inv_inv (A : O6) : A.inv.inv = A :=
  O6.ext (matTrans_trans A.mat)

theorem o6_inv_mul (A B : O6) : (A.mul B).inv = B.inv.mul A.inv :=
  O6.ext (matTrans_matMul A.mat B.mat)

theorem o6_conj_pow (B X : O6) (t : Nat) :
    ((B.mul X).mul B.inv).pow t = (B.mul (X.pow t)).mul B.inv := by
  induction t with
  | zero =>
    simp only [O6.pow]
    rw [Part6B.o6_mul_one, o6_mul_inv_cancel]
  | succ t ih =>
    simp only [O6.pow]
    rw [ih]
    calc ((B.mul (X.pow t)).mul B.inv).mul ((B.mul X).mul B.inv)
        = (B.mul (X.pow t)).mul (B.inv.mul ((B.mul X).mul B.inv)) := Part6B.o6_mul_assoc _ _ _
      _ = (B.mul (X.pow t)).mul ((B.inv.mul (B.mul X)).mul B.inv) := by
          rw [← Part6B.o6_mul_assoc B.inv (B.mul X) B.inv]
      _ = (B.mul (X.pow t)).mul (((B.inv.mul B).mul X).mul B.inv) := by
          rw [← Part6B.o6_mul_assoc B.inv B X]
      _ = (B.mul (X.pow t)).mul (X.mul B.inv) := by
          rw [o6_inv_mul_cancel, Part6B.o6_one_mul]
      _ = ((B.mul (X.pow t)).mul X).mul B.inv := (Part6B.o6_mul_assoc _ _ _).symm
      _ = (B.mul ((X.pow t).mul X)).mul B.inv := by rw [Part6B.o6_mul_assoc B (X.pow t) X]

noncomputable def unitVec0 : S5 :=
  ⟨fun i => match i.1 with | 0 => 1 | _ => 0, by
    unfold IsUnit6 normSq6 dot6 sumFin6
    dsimp only
    simp only [fin6_val0, fin6_val1, fin6_val2, fin6_val3, fin6_val4, fin6_val5,
      CReal.one_mul, CReal.zero_mul, CReal.add_zero]⟩

theorem o6_id_actS5 (x : S5) : O6.id.actS5 x = x := by
  apply Subtype.ext
  exact matVec_id x.1

theorem gamma1O6_pow_ne_id (m : Nat) (hm1 : 1 ≤ m) (hm10 : m ≤ 10) :
    gamma1O6.pow m ≠ O6.id := by
  intro hid
  have hact : (gamma1O6.pow m).actS5 unitVec0 = unitVec0 := by
    rw [hid]; exact o6_id_actS5 unitVec0
  have hmv : matVec (matPow gamma1O6.mat m) unitVec0.1 = unitVec0.1 := by
    rw [← O6.pow_mat]
    exact congrArg Subtype.val hact
  exact gamma1_free m hm1 hm10 unitVec0 hmv

theorem gamma2O6_pow_ne_id (m : Nat) (hm1 : 1 ≤ m) (hm10 : m ≤ 10) :
    gamma2O6.pow m ≠ O6.id := by
  intro hid
  have hact : (gamma2O6.pow m).actS5 unitVec0 = unitVec0 := by
    rw [hid]; exact o6_id_actS5 unitVec0
  have hmv : matVec (matPow gamma2O6.mat m) unitVec0.1 = unitVec0.1 := by
    rw [← O6.pow_mat]
    exact congrArg Subtype.val hact
  exact gamma2_free m hm1 hm10 unitVec0 hmv

theorem gamma1O6_pow_11 : gamma1O6.pow 11 = O6.id :=
  O6.ext (by rw [O6.pow_mat]; exact gammaMat_pow_11 1 2 3)

theorem gamma2O6_pow_11 : gamma2O6.pow 11 = O6.id :=
  O6.ext (by rw [O6.pow_mat]; exact gammaMat_pow_11 1 2 4)

structure FreeFiniteO6Subgroup where
  n : Nat
  group : Part6A.FinGroup n
  toO6 : Fin n → O6
  one_eq : toO6 group.one = O6.id
  mul_eq : ∀ u v : Fin n, toO6 (group.mul u v) = (toO6 u).mul (toO6 v)
  free : ∀ g : Fin n, g ≠ group.one → ∀ x : S5, (toO6 g).actS5 x ≠ x

theorem FreeFiniteO6Subgroup.toO6_inv (Γ : FreeFiniteO6Subgroup) (u : Fin Γ.n) :
    Γ.toO6 (Γ.group.inv u) = (Γ.toO6 u).inv := by
  have h1 : (Γ.toO6 u).mul (Γ.toO6 (Γ.group.inv u)) = O6.id := by
    rw [← Γ.mul_eq, Γ.group.mul_inv_cancel, Γ.one_eq]
  have h2 := congrArg (fun z => (Γ.toO6 u).inv.mul z) h1
  rw [← Part6B.o6_mul_assoc, o6_inv_mul_cancel, Part6B.o6_one_mul, Part6B.o6_mul_one] at h2
  exact h2

theorem FreeFiniteO6Subgroup.toO6_eq_id_imp_one (Γ : FreeFiniteO6Subgroup) {u : Fin Γ.n}
    (hu : Γ.toO6 u = O6.id) : u = Γ.group.one := by
  apply Classical.byContradiction
  intro hne
  apply Γ.free u hne unitVec0
  rw [hu]
  exact o6_id_actS5 unitVec0

def CommonFreeO6Overgroup (gamma1 gamma2 : O6) : Prop :=
  ∃ Γ : FreeFiniteO6Subgroup,
    ∃ A1 A2 : O6, ∃ g1 g2 : Fin Γ.n,
      Γ.toO6 g1 = (A1.mul gamma1).mul A1.inv ∧
      Γ.toO6 g2 = (A2.mul gamma2).mul A2.inv

private theorem cyc_order11_of_conj (Γ : FreeFiniteO6Subgroup) (A gamma : O6)
    (h11 : gamma.pow 11 = O6.id)
    (hmin : ∀ m : Nat, 1 ≤ m → m ≤ 10 → gamma.pow m ≠ O6.id)
    (g : Fin Γ.n) (hg : Γ.toO6 g = (A.mul gamma).mul A.inv) :
    Part6A.subCard (Part6A.cycSub Γ.group g) = 11 ∧
    g ≠ Γ.group.one ∧ Γ.group.gpow g 11 = Γ.group.one := by
  have hg_pow : ∀ m : Nat, Γ.toO6 (Γ.group.gpow g m) = (A.mul (gamma.pow m)).mul A.inv := by
    intro m
    rw [Part6B.gpow_hom Γ.group Γ.toO6 Γ.one_eq Γ.mul_eq g m, hg, o6_conj_pow]
  have hg11 : Γ.group.gpow g 11 = Γ.group.one := by
    apply Γ.toO6_eq_id_imp_one
    rw [hg_pow 11, h11, Part6B.o6_mul_one, o6_mul_inv_cancel]
  have hg_min : ∀ m : Nat, 0 < m → m < 11 → Γ.group.gpow g m ≠ Γ.group.one := by
    intro m hm0 hm11 hm_one
    have hid : (A.mul (gamma.pow m)).mul A.inv = O6.id := by
      rw [← hg_pow m, hm_one, Γ.one_eq]
    have hmulA := congrArg (fun z => (A.inv.mul z).mul A) hid
    have hl : (A.inv.mul ((A.mul (gamma.pow m)).mul A.inv)).mul A = gamma.pow m := by
      calc (A.inv.mul ((A.mul (gamma.pow m)).mul A.inv)).mul A
          = A.inv.mul (((A.mul (gamma.pow m)).mul A.inv).mul A) := Part6B.o6_mul_assoc _ _ _
        _ = A.inv.mul ((A.mul (gamma.pow m)).mul (A.inv.mul A)) := by rw [Part6B.o6_mul_assoc]
        _ = A.inv.mul (A.mul (gamma.pow m)) := by rw [o6_inv_mul_cancel, Part6B.o6_mul_one]
        _ = (A.inv.mul A).mul (gamma.pow m) := (Part6B.o6_mul_assoc _ _ _).symm
        _ = gamma.pow m := by rw [o6_inv_mul_cancel, Part6B.o6_one_mul]
    have hr : (A.inv.mul O6.id).mul A = O6.id := by
      rw [Part6B.o6_mul_one, o6_inv_mul_cancel]
    rw [hl, hr] at hmulA
    exact hmin m hm0 (by omega) hmulA
  have hg_ne : g ≠ Γ.group.one := by
    have h := hg_min 1 (by decide) (by decide)
    rw [Γ.group.gpow_one] at h
    exact h
  exact ⟨Part6A.cycSub_card_eq_minPeriod Γ.group g 11 (by decide) hg11 hg_min, hg_ne, hg11⟩

private theorem order11_iff_of_ne_one {n k : Nat} (G : Part6A.FinGroup n) (P : Part6A.SubG G)
    (hP : Part6A.subCard P = 11 ^ k) (p : Fin n) (hpP : P.mem p)
    (hp_ne : p ≠ G.one) (hp11 : G.gpow p 11 = G.one) :
    ∀ m : Nat, G.gpow p m = G.one ↔ 11 ^ 1 ∣ m := by
  obtain ⟨e, _, _, _, _, hp_iff, _⟩ := Part6A.elem_order_pow11 G P hP p hpP
  have he1 : e = 1 := by
    have hd11 : 11 ^ e ∣ 11 := (hp_iff 11).mp hp11
    have hnd1 : ¬ (11 ^ e ∣ 1) := by
      intro hd1
      have h1 := (hp_iff 1).mpr hd1
      rw [G.gpow_one] at h1
      exact hp_ne h1
    cases e with
    | zero => exfalso; apply hnd1; rw [Nat.pow_zero]; exact Nat.one_dvd 1
    | succ e' =>
      cases e' with
      | zero => rfl
      | succ e'' =>
        exfalso
        have hle := Nat.le_of_dvd (by decide) hd11
        have hpow : 11 ^ 2 ≤ 11 ^ (e'' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h121 : 11 ^ 2 = 121 := by decide
        omega
  intro m
  rw [← he1]
  exact hp_iff m

theorem not_quotient_commensurable : ¬ CommonFreeO6Overgroup gamma1O6 gamma2O6 := by
  rintro ⟨Γ, A1, A2, g1, g2, hg1, hg2⟩
  obtain ⟨hQ1_card, hg1_ne, hg1_11⟩ :=
    cyc_order11_of_conj Γ A1 gamma1O6 gamma1O6_pow_11 gamma1O6_pow_ne_id g1 hg1
  obtain ⟨hQ2_card, hg2_ne, hg2_11⟩ :=
    cyc_order11_of_conj Γ A2 gamma2O6 gamma2O6_pow_11 gamma2O6_pow_ne_id g2 hg2
  obtain ⟨P, hP⟩ := Part6A.sylow_max_exists Γ.group
  have hQ1_pow : Part6A.subCard (Part6A.cycSub Γ.group g1) = 11 ^ 1 := by simpa using hQ1_card
  have hQ2_pow : Part6A.subCard (Part6A.cycSub Γ.group g2) = 11 ^ 1 := by simpa using hQ2_card
  obtain ⟨h1, hh1⟩ := Part6A.conj_into_sylow Γ.group P (Part6A.cycSub Γ.group g1) hP 1 hQ1_pow
  obtain ⟨h2, hh2⟩ := Part6A.conj_into_sylow Γ.group P (Part6A.cycSub Γ.group g2) hP 1 hQ2_pow
  let p1 := Γ.group.mul (Γ.group.inv h1) (Γ.group.mul g1 h1)
  let p2 := Γ.group.mul (Γ.group.inv h2) (Γ.group.mul g2 h2)
  have hp1P : P.mem p1 := hh1 g1 ⟨1, (Γ.group.gpow_one g1).symm⟩
  have hp2P : P.mem p2 := hh2 g2 ⟨1, (Γ.group.gpow_one g2).symm⟩
  have hnotZ : ¬ Part6A.HasZ11Sq Γ.group P :=
    Part6B.free_action_no_Z11Sq Γ.group P Γ.toO6 Γ.one_eq Γ.mul_eq Γ.free
  rcases Part6A.pgroup_cyclic_or_z11sq Γ.group (Part6A.val11 Γ.n) P hP with
    ⟨gen, hgenP, hgen_card⟩ | hZ
  · have hgen_le : ∀ x, (Part6A.cycSub Γ.group gen).mem x → P.mem x := fun x ⟨t, ht⟩ => by
      rw [ht]; exact P.gpow_mem hgenP t
    have hP_sub_cyc : ∀ x, P.mem x → (Part6A.cycSub Γ.group gen).mem x :=
      Part6A.sub_eq_of_subCard_eq hgen_le hgen_card
    have hp1_cyc : (Part6A.cycSub Γ.group gen).mem p1 := hP_sub_cyc p1 hp1P
    have hp2_cyc : (Part6A.cycSub Γ.group gen).mem p2 := hP_sub_cyc p2 hp2P
    obtain ⟨e, hek, he_card, hge_pow, _, hge_iff, _⟩ :=
      Part6A.elem_order_pow11 Γ.group P hP gen hgenP
    have hpow_eq : 11 ^ e = 11 ^ Part6A.val11 Γ.n := by
      rw [← he_card, hgen_card, hP]
    have he_eq : e = Part6A.val11 Γ.n := by
      exact Classical.byContradiction (fun hne => by
        by_cases hlt : e < Part6A.val11 Γ.n
        · have h11 : 11 ^ (e + 1) ≤ 11 ^ Part6A.val11 Γ.n := Nat.pow_le_pow_right (by decide) hlt
          rw [Nat.pow_succ] at h11
          have hpos : 0 < 11 ^ e := Nat.pow_pos (by decide)
          omega
        · have hgt : Part6A.val11 Γ.n < e := by omega
          have h11 : 11 ^ (Part6A.val11 Γ.n + 1) ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) hgt
          rw [Nat.pow_succ] at h11
          have hpos : 0 < 11 ^ Part6A.val11 Γ.n := Nat.pow_pos (by decide)
          omega)
    rw [he_eq] at hge_pow hge_iff
    have hp1_ne : p1 ≠ Γ.group.one := by
      intro hp1z
      apply hg1_ne
      have h := congrArg (fun z => Γ.group.mul (Γ.group.mul h1 z) (Γ.group.inv h1)) hp1z
      dsimp only [p1] at h
      rw [← Γ.group.mul_assoc h1 (Γ.group.inv h1) (Γ.group.mul g1 h1),
          Γ.group.mul_inv_cancel, Γ.group.one_mul,
          Γ.group.mul_assoc g1 h1 (Γ.group.inv h1), Γ.group.mul_inv_cancel, Γ.group.mul_one,
          Γ.group.mul_one, Γ.group.mul_inv_cancel] at h
      exact h
    have hp2_ne : p2 ≠ Γ.group.one := by
      intro hp2z
      apply hg2_ne
      have h := congrArg (fun z => Γ.group.mul (Γ.group.mul h2 z) (Γ.group.inv h2)) hp2z
      dsimp only [p2] at h
      rw [← Γ.group.mul_assoc h2 (Γ.group.inv h2) (Γ.group.mul g2 h2),
          Γ.group.mul_inv_cancel, Γ.group.one_mul,
          Γ.group.mul_assoc g2 h2 (Γ.group.inv h2), Γ.group.mul_inv_cancel, Γ.group.mul_one,
          Γ.group.mul_one, Γ.group.mul_inv_cancel] at h
      exact h
    have hgpow_conj : ∀ h x : Fin Γ.n, ∀ m : Nat,
        Γ.group.gpow (Γ.group.mul (Γ.group.inv h) (Γ.group.mul x h)) m =
        Γ.group.mul (Γ.group.inv h) (Γ.group.mul (Γ.group.gpow x m) h) := by
      intro h x m
      induction m with
      | zero =>
        simp only [Part6A.FinGroup.gpow]
        rw [Γ.group.one_mul, Γ.group.inv_mul_cancel]
      | succ m ih =>
        rw [Part6A.FinGroup.gpow, ih]
        calc Γ.group.mul (Γ.group.mul (Γ.group.inv h) (Γ.group.mul (Γ.group.gpow x m) h))
              (Γ.group.mul (Γ.group.inv h) (Γ.group.mul x h))
            = Γ.group.mul (Γ.group.inv h)
                (Γ.group.mul (Γ.group.mul (Γ.group.gpow x m) h)
                  (Γ.group.mul (Γ.group.inv h) (Γ.group.mul x h))) := Γ.group.mul_assoc _ _ _
          _ = Γ.group.mul (Γ.group.inv h)
                (Γ.group.mul (Γ.group.gpow x m)
                  (Γ.group.mul h (Γ.group.mul (Γ.group.inv h) (Γ.group.mul x h)))) := by
              rw [Γ.group.mul_assoc]
          _ = Γ.group.mul (Γ.group.inv h)
                (Γ.group.mul (Γ.group.gpow x m)
                  (Γ.group.mul (Γ.group.mul h (Γ.group.inv h)) (Γ.group.mul x h))) := by
              rw [Γ.group.mul_assoc h]
          _ = Γ.group.mul (Γ.group.inv h)
                (Γ.group.mul (Γ.group.gpow x m) (Γ.group.mul x h)) := by
              rw [Γ.group.mul_inv_cancel, Γ.group.one_mul]
          _ = Γ.group.mul (Γ.group.inv h)
                (Γ.group.mul (Γ.group.mul (Γ.group.gpow x m) x) h) := by
              rw [← Γ.group.mul_assoc (Γ.group.gpow x m) x h]
          _ = Γ.group.mul (Γ.group.inv h) (Γ.group.mul (Γ.group.gpow x (m + 1)) h) := by
              rw [Part6A.FinGroup.gpow]
    have hp1_11 : Γ.group.gpow p1 11 = Γ.group.one := by
      dsimp only [p1]
      rw [hgpow_conj h1 g1 11, hg1_11, Γ.group.one_mul, Γ.group.inv_mul_cancel]
    have hp2_11 : Γ.group.gpow p2 11 = Γ.group.one := by
      dsimp only [p2]
      rw [hgpow_conj h2 g2 11, hg2_11, Γ.group.one_mul, Γ.group.inv_mul_cancel]
    have hp1_ord := order11_iff_of_ne_one Γ.group P hP p1 hp1P hp1_ne hp1_11
    have hp2_ord := order11_iff_of_ne_one Γ.group P hP p2 hp2P hp2_ne hp2_11
    obtain ⟨t, ht⟩ := Part6A.cyclic_pow11_mem_of_order_le Γ.group gen hge_pow hge_iff
      hp1_cyc hp2_cyc 1 1 hp1_ord hp2_ord (Nat.le_refl 1)
    have hO6_eq := congrArg Γ.toO6 ht
    have hp1_O6 : Γ.toO6 p1 = (((Γ.toO6 h1).inv.mul A1).mul gamma1O6).mul ((Γ.toO6 h1).inv.mul A1).inv := by
      dsimp only [p1]
      rw [Γ.mul_eq, Γ.mul_eq, Γ.toO6_inv, hg1, o6_inv_mul, o6_inv_inv]
      calc (Γ.toO6 h1).inv.mul (((A1.mul gamma1O6).mul A1.inv).mul (Γ.toO6 h1))
          = ((Γ.toO6 h1).inv.mul ((A1.mul gamma1O6).mul A1.inv)).mul (Γ.toO6 h1) :=
            (Part6B.o6_mul_assoc _ _ _).symm
        _ = ((((Γ.toO6 h1).inv.mul A1).mul gamma1O6).mul A1.inv).mul (Γ.toO6 h1) := by
            rw [← Part6B.o6_mul_assoc (Γ.toO6 h1).inv (A1.mul gamma1O6) A1.inv,
                ← Part6B.o6_mul_assoc (Γ.toO6 h1).inv A1 gamma1O6]
        _ = (((Γ.toO6 h1).inv.mul A1).mul gamma1O6).mul (A1.inv.mul (Γ.toO6 h1)) :=
            Part6B.o6_mul_assoc _ _ _
    have hp2_O6 : Γ.toO6 p2 = (((Γ.toO6 h2).inv.mul A2).mul gamma2O6).mul ((Γ.toO6 h2).inv.mul A2).inv := by
      dsimp only [p2]
      rw [Γ.mul_eq, Γ.mul_eq, Γ.toO6_inv, hg2, o6_inv_mul, o6_inv_inv]
      calc (Γ.toO6 h2).inv.mul (((A2.mul gamma2O6).mul A2.inv).mul (Γ.toO6 h2))
          = ((Γ.toO6 h2).inv.mul ((A2.mul gamma2O6).mul A2.inv)).mul (Γ.toO6 h2) :=
            (Part6B.o6_mul_assoc _ _ _).symm
        _ = ((((Γ.toO6 h2).inv.mul A2).mul gamma2O6).mul A2.inv).mul (Γ.toO6 h2) := by
            rw [← Part6B.o6_mul_assoc (Γ.toO6 h2).inv (A2.mul gamma2O6) A2.inv,
                ← Part6B.o6_mul_assoc (Γ.toO6 h2).inv A2 gamma2O6]
        _ = (((Γ.toO6 h2).inv.mul A2).mul gamma2O6).mul (A2.inv.mul (Γ.toO6 h2)) :=
            Part6B.o6_mul_assoc _ _ _
    rw [Part6B.gpow_hom Γ.group Γ.toO6 Γ.one_eq Γ.mul_eq p2 t, hp1_O6, hp2_O6, o6_conj_pow] at hO6_eq
    let B1 := (Γ.toO6 h1).inv.mul A1
    let B2 := (Γ.toO6 h2).inv.mul A2
    change (B1.mul gamma1O6).mul B1.inv = (B2.mul (gamma2O6.pow t)).mul B2.inv at hO6_eq
    have hconj := congrArg (fun z => (B2.inv.mul z).mul B1) hO6_eq
    have hl : (B2.inv.mul ((B1.mul gamma1O6).mul B1.inv)).mul B1 = (B2.inv.mul B1).mul gamma1O6 := by
      calc (B2.inv.mul ((B1.mul gamma1O6).mul B1.inv)).mul B1
          = B2.inv.mul (((B1.mul gamma1O6).mul B1.inv).mul B1) := Part6B.o6_mul_assoc _ _ _
        _ = B2.inv.mul ((B1.mul gamma1O6).mul (B1.inv.mul B1)) := by rw [Part6B.o6_mul_assoc]
        _ = B2.inv.mul (B1.mul gamma1O6) := by rw [o6_inv_mul_cancel, Part6B.o6_mul_one]
        _ = (B2.inv.mul B1).mul gamma1O6 := (Part6B.o6_mul_assoc _ _ _).symm
    have hr : (B2.inv.mul ((B2.mul (gamma2O6.pow t)).mul B2.inv)).mul B1 =
        (gamma2O6.pow t).mul (B2.inv.mul B1) := by
      calc (B2.inv.mul ((B2.mul (gamma2O6.pow t)).mul B2.inv)).mul B1
          = ((B2.inv.mul (B2.mul (gamma2O6.pow t))).mul B2.inv).mul B1 := by
            rw [Part6B.o6_mul_assoc B2.inv (B2.mul (gamma2O6.pow t)) B2.inv]
        _ = (((B2.inv.mul B2).mul (gamma2O6.pow t)).mul B2.inv).mul B1 := by
            rw [Part6B.o6_mul_assoc B2.inv B2 (gamma2O6.pow t)]
        _ = ((gamma2O6.pow t).mul B2.inv).mul B1 := by
            rw [o6_inv_mul_cancel, Part6B.o6_one_mul]
        _ = (gamma2O6.pow t).mul (B2.inv.mul B1) := Part6B.o6_mul_assoc _ _ _
    rw [hl, hr] at hconj
    exact gamma_not_conjugate_O6 (B2.inv.mul B1) t (congrArg O6.mat hconj)
  · exact hnotZ hZ

theorem question_8_9_counterexample :
    -- 1. Both Gamma1 = <gamma1O6> and Gamma2 = <gamma2O6> have order 11 and act freely on S^5
    (gamma1O6.pow 11 = O6.id ∧ (∀ h : Nat, 1 ≤ h → h ≤ 10 → ∀ x : S5, matVec (matPow gamma1O6.mat h) x.1 ≠ x.1)) ∧
    (gamma2O6.pow 11 = O6.id ∧ (∀ h : Nat, 1 ≤ h → h ≤ 10 → ∀ x : S5, matVec (matPow gamma2O6.mat h) x.1 ≠ x.1)) ∧
    -- 2. M1 = L(11; 1, 2, 3) and M2 = L(11; 1, 2, 4) are non-isometric
    (∀ A : O6, ∀ t : Nat, matMul A.mat gamma1O6.mat ≠ matMul (gamma2O6.pow t).mat A.mat) ∧
    (∀ h : Fin 11, h.1 ≠ 0 → ∃ r : Fin 11, countNat r.1 (signedMultisetMod11 1 2 3 1) ≠ countNat r.1 (signedMultisetMod11 1 2 4 h)) ∧
    -- 3. M1 and M2 have the exact same primitive/closed geodesic length spectrum (set and multiplicity)
    (∀ cL sL : CReal, IsCirclePoint cL sL →
      ((∃ x v : Vec6, IsUnitTangent6 x v ∧ ExistsDeckClose 1 2 3 cL sL x v) ↔
       (∃ x v : Vec6, IsUnitTangent6 x v ∧ ExistsDeckClose 1 2 4 cL sL x v))) ∧
    (∀ m : Fin 11, m.1 ≠ 0 →
      (∀ j : Fin 3, ∀ orient : Bool,
        IsUnitTangent6 (coordGeodesic j orient).1 (coordGeodesic j orient).2 ∧
        ExistsDeckClose 1 2 3 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1)
          (coordGeodesic j orient).1 (coordGeodesic j orient).2 ∧
        ExistsDeckClose 1 2 4 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1)
          (coordGeodesic j orient).1 (coordGeodesic j orient).2) ∧
      (∀ s1 s2 s3 : Nat,
        (s1 = 1 ∧ s2 = 2 ∧ s3 = 3) ∨ (s1 = 1 ∧ s2 = 2 ∧ s3 = 4) →
        ∀ x v : Vec6, IsUnitTangent6 x v →
          ExistsDeckClose s1 s2 s3 (chebT m.1 CReal.c1) (CReal.s1 * chebU m.1 CReal.c1) x v →
          ∃ j : Fin 3, ∃ orient : Bool,
            (∀ i : Fin 6, i.1 ≠ 2 * j.1 → i.1 ≠ 2 * j.1 + 1 → x i = 0 ∧ v i = 0) ∧
            (let xj : Vec2 := fun k => x ⟨2 * j.1 + k.1, by omega⟩
             let vj : Vec2 := fun k => v ⟨2 * j.1 + k.1, by omega⟩
             vj = (if orient then J2 xj else vec2Smul (-1) (J2 xj))))) ∧
    -- 4. M1 and M2 are Laplace-isospectral in every eigenspace degree k
    (∀ k : Nat, dimHarmonicGamma 1 2 3 k = dimHarmonicGamma 1 2 4 k) ∧
    -- 5. M1 and M2 are NOT quotient commensurable (no finite free O(6)-overgroup contains O(6)-conjugates of both)
    ¬ CommonFreeO6Overgroup gamma1O6 gamma2O6 :=
  ⟨⟨gamma1O6_pow_11, gamma1_free⟩,
   ⟨gamma2O6_pow_11, gamma2_free⟩,
   gamma_not_conjugate_O6,
   prop_2_3_lens_nonisometric,
   same_length_spectrum_set,
   same_length_spectrum_multiplicity,
   laplace_isospectral_all_k,
   not_quotient_commensurable⟩

end Part6C

end SpectralCounterexample

#print axioms SpectralCounterexample.gamma1_free
#print axioms SpectralCounterexample.gamma2_free
#print axioms SpectralCounterexample.prop_2_3_lens_nonisometric
#print axioms SpectralCounterexample.gamma_not_conjugate_O6
#print axioms SpectralCounterexample.same_length_spectrum_set
#print axioms SpectralCounterexample.same_length_spectrum_multiplicity
#print axioms SpectralCounterexample.laplace_isospectral_all_k
#print axioms SpectralCounterexample.Part6A.sylow_max_exists
#print axioms SpectralCounterexample.Part6A.conj_into_sylow
#print axioms SpectralCounterexample.Part6A.pgroup_cyclic_or_z11sq
#print axioms SpectralCounterexample.Part6B.free_action_no_Z11Sq
#print axioms SpectralCounterexample.not_quotient_commensurable
#print axioms SpectralCounterexample.question_8_9_counterexample

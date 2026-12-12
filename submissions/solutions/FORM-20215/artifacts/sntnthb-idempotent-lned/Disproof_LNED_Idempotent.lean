/-!
# Formal Disproof of Conjecture 1.7 (Part B) and Conjecture 1.6 (LND & LNED Clauses)
# from Wenhua Zhao, arXiv:1701.05992 (CCM 20(04), 2018)

Target: FORM-20215 — Wenhua Zhao, "Some open problems on locally finite or locally
nilpotent derivations and E-derivations", arXiv:1701.05992.

This standalone pure Lean 4 (v4.36.0, Init-only, zero imports) file formally disproves:
1. **Conjecture 1.7, Part B (The Idempotent Conjecture, Part B)** for BOTH:
   - locally nilpotent K-derivations (left ideals and right ideals), and
   - locally nilpotent K-E-derivations (left ideals and right ideals).
2. **Conjecture 1.6 (The LNED Conjecture)** for BOTH:
   - locally nilpotent K-derivations (left ideals and right ideals) — previously OPEN,
   - locally nilpotent K-E-derivations (left ideals and right ideals).

Counterexample (valid over EVERY field K of characteristic zero, and explicitly
instantiated over the rational field Q):
- Algebra: A = M_2(K[x]), the associative unital K-algebra of 2x2 matrices over K[x].
- Locally nilpotent K-derivation: D = d/dx applied entrywise.
- Locally nilpotent K-E-derivation: δ = I - φ where φ(f(x)) = f(x + 1) entrywise.
- Left ideal: I_L = A · P where P = [[x, 1], [0, 0]].
- Right ideal: I_R = P^T · A where P^T = [[x, 0], [1, 0]].
- Idempotent: e = E_11 = [[1, 0], [0, 0]] satisfies e^2 = e, e = D(P) ∈ D(I_L),
  e = δ(-P) ∈ δ(I_L), e = D(P^T) ∈ D(I_R), e = δ(-P^T) ∈ δ(I_R).
- Obstruction: b = [[x, 0], [0, 0]] satisfies b · e^m = b = e^m · b for all m ≥ 1,
  yet b ∉ D(I_L), b ∉ δ(I_L), b ∉ D(I_R), b ∉ δ(I_R).
  Thus (e)_left ⊈ D(I_L), (e)_left ⊈ δ(I_L), (e)_right ⊈ D(I_R), (e)_right ⊈ δ(I_R),
  and none of D(I_L), δ(I_L), D(I_R), δ(I_R) is a left/right Mathieu-Zhao subspace.
-/

namespace ZhaoDisproof

/-! ## Section 1: Characteristic-Zero Fields and Concrete Rational Field Q -/

class CharZeroField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ n : Nat, n ≠ 0 →
    (Nat.rec zero (fun _ acc => add acc one) n) ≠ zero

namespace CharZeroField

variable {K : Type} [CharZeroField K]

def sub (a b : K) : K := add a (neg b)

def ofNat : Nat → K
  | 0 => zero
  | n + 1 => add (ofNat n) one

theorem ofNat_eq_rec (n : Nat) :
    ofNat (K := K) n = Nat.rec (motive := fun _ => K) zero (fun _ acc => add acc one) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change add (ofNat k) one = add (Nat.rec (motive := fun _ => K) zero (fun _ acc => add acc one) k) one
    rw [ih]

theorem ofNat_ne_zero (n : Nat) (hn : n ≠ 0) : ofNat (K := K) n ≠ zero := by
  rw [ofNat_eq_rec]
  exact char_zero n hn

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : K) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_right_neg]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero :=
  (neg_eq_of_add_eq_zero (zero_add zero)).symm

theorem neg_neg (a : K) : neg (neg a) = a :=
  (neg_eq_of_add_eq_zero (add_left_neg a)).symm

theorem neg_add (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
      = add (add a (neg a)) (add b (neg b)) := by
        rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
            add_assoc (neg a) b (neg b), ← add_assoc a (neg a)]
    _ = add zero zero := by rw [add_right_neg, add_right_neg]
    _ = zero := zero_add zero

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : K) : sub a a = zero := add_right_neg a

theorem sub_zero (a : K) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem eq_zero_of_mul_eq_zero {a b : K} (ha : a ≠ zero) (h : mul a b = zero) : b = zero := by
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a ha, one_mul, mul_zero] at h1
  exact h1

theorem ofNat_add (m n : Nat) : ofNat (K := K) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => rw [Nat.add_zero]; symm; exact add_zero (ofNat m)
  | succ k ih =>
    rw [Nat.add_succ]
    change add (ofNat (m + k)) one = add (ofNat m) (add (ofNat k) one)
    rw [ih, add_assoc]

end CharZeroField

/-! ### Concrete Witness: The Rational Field `Q` -/

structure RawQ where
  num : Int
  den : Int
  hden : den > 0

def rawQRel (a b : RawQ) : Prop := a.num * b.den = b.num * a.den

theorem rawQRel_refl (a : RawQ) : rawQRel a a := rfl

theorem rawQRel_symm {a b : RawQ} (h : rawQRel a b) : rawQRel b a := h.symm

theorem rawQRel_trans {a b c : RawQ} (h1 : rawQRel a b) (h2 : rawQRel b c) : rawQRel a c := by
  unfold rawQRel at *
  have hb : b.den ≠ 0 := by have := b.hden; omega
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

def rawQSetoid : Setoid RawQ where
  r := rawQRel
  iseqv := ⟨rawQRel_refl, rawQRel_symm, rawQRel_trans⟩

def Q : Type := Quotient rawQSetoid

namespace Q

def mk (a : RawQ) : Q := Quotient.mk rawQSetoid a

theorem sound {a b : RawQ} (h : a.num * b.den = b.num * a.den) : mk a = mk b :=
  Quotient.sound h

theorem exact {a b : RawQ} (h : mk a = mk b) : rawQRel a b :=
  Quotient.exact h

def rawZero : RawQ := ⟨0, 1, by omega⟩
def rawOne : RawQ := ⟨1, 1, by omega⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.hden⟩
def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩
def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else rawZero

def zero : Q := mk rawZero
def one : Q := mk rawOne

def neg : Q → Q :=
  Quotient.lift (fun a => mk (rawNeg a)) (by
    intro a b h
    apply sound
    change (-a.num) * b.den = (-b.num) * a.den
    rw [Int.neg_mul, Int.neg_mul, h])

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (rawAdd a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply sound
    change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
           (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
    rw [Int.add_mul, Int.add_mul]
    have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
      calc a1.num * b1.den * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
            rw [Int.mul_assoc a1.num, ← Int.mul_assoc b1.den a2.den b2.den,
                Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = a2.num * b2.den * (a1.den * b1.den) := by
            rw [Int.mul_assoc a2.num, Int.mul_comm b1.den b2.den,
                ← Int.mul_assoc a1.den b2.den b1.den, Int.mul_comm a1.den b2.den,
                Int.mul_assoc b2.den a1.den b1.den, ← Int.mul_assoc]
    have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
      calc b1.num * a1.den * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Int.mul_assoc b1.num, ← Int.mul_assoc a1.den a2.den b2.den,
                Int.mul_comm (a1.den * a2.den) b2.den, ← Int.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = b2.num * a2.den * (a1.den * b1.den) := by
            rw [Int.mul_assoc b2.num, Int.mul_comm a1.den a2.den,
                ← Int.mul_assoc b1.den a2.den a1.den, Int.mul_comm b1.den a2.den,
                Int.mul_assoc a2.den b1.den a1.den, Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
    rw [h1, h2])

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (rawMul a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply sound
    change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
    calc (a1.num * b1.num) * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.num * b2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.num a2.den b2.den,
              Int.mul_comm b1.num a2.den, Int.mul_assoc a2.den b1.num b2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
      _ = (a2.num * b2.num) * (a1.den * b1.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc a1.den b2.num b1.den,
              Int.mul_comm a1.den b2.num, Int.mul_assoc b2.num a1.den b1.den, ← Int.mul_assoc])

def inv : Q → Q :=
  Quotient.lift (fun a => mk (rawInv a)) (by
    intro a b h
    change a.num * b.den = b.num * a.den at h
    unfold rawInv
    have ha_pos := a.hden
    have hb_pos := b.hden
    by_cases ha1 : a.num > 0
    · have hb1 : b.num > 0 := by
        have h1 : a.num * b.den > 0 := Int.mul_pos ha1 hb_pos
        rw [h] at h1
        if hble : b.num ≤ 0 then
          have h2 : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hble (by omega)
          omega
        else omega
      simp only [ha1, hb1, dite_true]
      apply sound
      change a.den * b.num = b.den * a.num
      rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, h]
    · by_cases ha2 : a.num < 0
      · have hb1 : ¬(b.num > 0) := by
          intro hb_gt
          have h1 : b.num * a.den > 0 := Int.mul_pos hb_gt ha_pos
          have h2 : a.num * b.den < 0 := by
            have := Int.mul_pos (a := -a.num) (b := b.den) (by omega) hb_pos
            rw [Int.neg_mul] at this; omega
          omega
        have hb2 : b.num < 0 := by
          have h2 : a.num * b.den < 0 := by
            have := Int.mul_pos (a := -a.num) (b := b.den) (by omega) hb_pos
            rw [Int.neg_mul] at this; omega
          rw [h] at h2
          if hbge : b.num ≥ 0 then
            have h1 : b.num * a.den ≥ 0 := Int.mul_nonneg hbge (by omega)
            omega
          else omega
        simp only [ha1, ha2, hb1, hb2, dite_false, dite_true]
        apply sound
        change (-a.den) * (-b.num) = (-b.den) * (-a.num)
        rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, h]
      · have ha0 : a.num = 0 := by omega
        rw [ha0, Int.zero_mul] at h
        have hb0 : b.num = 0 := by
          rcases Int.mul_eq_zero.mp h.symm with hbn | had
          · exact hbn
          · omega
        have hb1 : ¬(b.num > 0) := by omega
        have hb2 : ¬(b.num < 0) := by omega
        simp only [ha1, ha2, hb1, hb2, dite_false])

theorem q_add_assoc (x y z : Q) : add (add x y) z = add x (add y z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
            a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num, Int.mul_assoc b.num,
        Int.mul_comm a.den c.den, ← Int.mul_assoc b.num c.den a.den,
        Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den, Int.add_assoc]
  rw [h1, Int.mul_assoc a.den b.den c.den]

theorem q_zero_add (x : Q) : add zero x = x := by
  induction x using Quotient.ind with | _ a =>
  apply sound
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

theorem q_add_comm (x y : Q) : add x y = add y x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem q_add_left_neg (x : Q) : add (neg x) x = zero := by
  induction x using Quotient.ind with | _ a =>
  apply sound
  change ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]

theorem q_mul_assoc (x y z : Q) : mul (mul x y) z = mul x (mul y z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  rw [Int.mul_assoc a.num, Int.mul_assoc a.den]

theorem q_one_mul (x : Q) : mul one x = x := by
  induction x using Quotient.ind with | _ a =>
  apply sound
  change (1 * a.num) * a.den = a.num * (1 * a.den)
  rw [Int.one_mul, Int.one_mul]

theorem q_mul_comm (x y : Q) : mul x y = mul y x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem q_left_distrib (x y z : Q) : mul x (add y z) = add (mul x y) (mul x z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · calc a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den))
        = a.num * b.num * (c.den * (a.den * b.den * (a.den * c.den))) := by
          rw [← Int.mul_assoc a.num b.num c.den, Int.mul_assoc (a.num * b.num)]
      _ = a.num * b.num * (a.den * c.den * (a.den * (b.den * c.den))) := by
          congr 1
          calc c.den * (a.den * b.den * (a.den * c.den))
              = (a.den * c.den) * (c.den * (a.den * b.den)) := by
                rw [Int.mul_comm (a.den * b.den) (a.den * c.den),
                    ← Int.mul_assoc c.den (a.den * c.den), Int.mul_comm c.den (a.den * c.den),
                    Int.mul_assoc]
            _ = (a.den * c.den) * (a.den * (b.den * c.den)) := by
                congr 1
                rw [Int.mul_comm c.den (a.den * b.den), Int.mul_assoc]
      _ = a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := (Int.mul_assoc _ _ _).symm
  · calc a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den))
        = a.num * c.num * (b.den * (a.den * b.den * (a.den * c.den))) := by
          rw [← Int.mul_assoc a.num c.num b.den, Int.mul_assoc (a.num * c.num)]
      _ = a.num * c.num * (a.den * b.den * (a.den * (b.den * c.den))) := by
          congr 1
          calc b.den * (a.den * b.den * (a.den * c.den))
              = (a.den * b.den) * (b.den * (a.den * c.den)) := by
                rw [← Int.mul_assoc b.den (a.den * b.den), Int.mul_comm b.den (a.den * b.den),
                    Int.mul_assoc]
            _ = (a.den * b.den) * (a.den * (b.den * c.den)) := by
                congr 1
                rw [← Int.mul_assoc b.den a.den c.den, Int.mul_comm b.den a.den, Int.mul_assoc]
      _ = a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := (Int.mul_assoc _ _ _).symm

theorem q_one_ne_zero : one ≠ zero := by
  intro h
  have hrel := exact h
  change (1 : Int) * 1 = 0 * 1 at hrel
  omega

theorem q_mul_inv_cancel (x : Q) (hx : x ≠ zero) : mul x (inv x) = one := by
  induction x using Quotient.ind with | _ a =>
  have ha0 : a.num ≠ 0 := by
    intro h0
    apply hx
    apply sound
    change a.num * 1 = 0 * a.den
    rw [h0]; simp
  change mk (rawMul a (rawInv a)) = mk rawOne
  unfold rawInv
  by_cases ha1 : a.num > 0
  · simp only [ha1, dite_true]
    apply sound
    change (a.num * a.den) * 1 = 1 * (a.den * a.num)
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  · have ha2 : a.num < 0 := by omega
    simp only [ha1, ha2, dite_false, dite_true]
    apply sound
    change (a.num * (-a.den)) * 1 = 1 * (a.den * (-a.num))
    rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem q_ofNat_eq (n : Nat) :
    (Nat.rec zero (fun _ acc => add acc one) n) = mk ⟨(n : Int), 1, by omega⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change add (Nat.rec zero (fun _ acc => add acc one) k) one = _
    rw [ih]
    apply sound
    change ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * (1 * 1)
    omega

theorem q_char_zero (n : Nat) (hn : n ≠ 0) :
    (Nat.rec zero (fun _ acc => add acc one) n) ≠ zero := by
  rw [q_ofNat_eq]
  intro h
  have hrel := exact h
  change ((n : Int) * 1) = 0 * 1 at hrel
  omega

instance instCharZeroFieldQ : CharZeroField Q where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  add_assoc := q_add_assoc
  zero_add := q_zero_add
  add_comm := q_add_comm
  add_left_neg := q_add_left_neg
  mul_assoc := q_mul_assoc
  one_mul := q_one_mul
  mul_comm := q_mul_comm
  left_distrib := q_left_distrib
  one_ne_zero := q_one_ne_zero
  mul_inv_cancel := q_mul_inv_cancel
  char_zero := q_char_zero

end Q

/-! ## Section 2: General Definitions from Zhao (arXiv:1701.05992) -/

/-- Associative unital K-algebra. -/
class KAlgebra (K : Type) [CharZeroField K] (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  smul : K → A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  zero_add : ∀ a : A, add zero a = a
  add_comm : ∀ a b : A, add a b = add b a
  add_left_neg : ∀ a : A, add (neg a) a = zero
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_one : ∀ a : A, mul a one = a
  left_distrib : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : A, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ (c : K) (a b : A), smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ (c d : K) (a : A), smul (CharZeroField.add c d) a = add (smul c a) (smul d a)
  mul_smul : ∀ (c d : K) (a : A), smul (CharZeroField.mul c d) a = smul c (smul d a)
  one_smul : ∀ a : A, smul CharZeroField.one a = a
  smul_mul_assoc : ∀ (c : K) (a b : A), smul c (mul a b) = mul (smul c a) b
  mul_smul_comm : ∀ (c : K) (a b : A), smul c (mul a b) = mul a (smul c b)

def algSub {K A : Type} [CharZeroField K] [KAlgebra K A] (a b : A) : A :=
  KAlgebra.add (K := K) a (KAlgebra.neg (K := K) b)

def algPow {K A : Type} [CharZeroField K] [KAlgebra K A] (a : A) : Nat → A
  | 0 => KAlgebra.one (K := K)
  | n + 1 => KAlgebra.mul (K := K) (algPow (K := K) a n) a

def iter {A : Type} (f : A → A) : Nat → A → A
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- Locally nilpotent (LN) map: for every a ∈ A, ∃ m ≥ 1 with f^m(a) = 0. -/
def IsLocallyNilpotent {K A : Type} [CharZeroField K] [KAlgebra K A] (f : A → A) : Prop :=
  ∀ a : A, ∃ m : Nat, m ≥ 1 ∧ iter f m a = KAlgebra.zero (K := K)

/-- K-derivation of A (Zhao Section 1). -/
structure KDerivation (K A : Type) [CharZeroField K] [KAlgebra K A] where
  toFun : A → A
  map_add : ∀ a b : A, toFun (KAlgebra.add (K := K) a b) = KAlgebra.add (K := K) (toFun a) (toFun b)
  map_smul : ∀ (c : K) (a : A), toFun (KAlgebra.smul c a) = KAlgebra.smul c (toFun a)
  leibniz : ∀ a b : A,
    toFun (KAlgebra.mul (K := K) a b) =
      KAlgebra.add (K := K) (KAlgebra.mul (K := K) (toFun a) b) (KAlgebra.mul (K := K) a (toFun b))

/-- K-E-derivation of A: K-linear map satisfying Eq. (1.1) δ(ab) = δ(a)b + aδ(b) - δ(a)δ(b). -/
structure KEDerivation (K A : Type) [CharZeroField K] [KAlgebra K A] where
  toFun : A → A
  map_add : ∀ a b : A, toFun (KAlgebra.add (K := K) a b) = KAlgebra.add (K := K) (toFun a) (toFun b)
  map_smul : ∀ (c : K) (a : A), toFun (KAlgebra.smul c a) = KAlgebra.smul c (toFun a)
  prod_rule : ∀ a b : A,
    toFun (KAlgebra.mul (K := K) a b) =
      algSub (K := K)
        (KAlgebra.add (K := K) (KAlgebra.mul (K := K) (toFun a) b) (KAlgebra.mul (K := K) a (toFun b)))
        (KAlgebra.mul (K := K) (toFun a) (toFun b))

/-- Left ideal of a K-algebra A. -/
structure LeftIdeal (K A : Type) [CharZeroField K] [KAlgebra K A] where
  mem : A → Prop
  zero_mem : mem (KAlgebra.zero (K := K))
  add_mem : ∀ {a b : A}, mem a → mem b → mem (KAlgebra.add (K := K) a b)
  smul_mem : ∀ (c : K) {a : A}, mem a → mem (KAlgebra.smul c a)
  mul_left_mem : ∀ (r : A) {a : A}, mem a → mem (KAlgebra.mul (K := K) r a)

/-- Right ideal of a K-algebra A. -/
structure RightIdeal (K A : Type) [CharZeroField K] [KAlgebra K A] where
  mem : A → Prop
  zero_mem : mem (KAlgebra.zero (K := K))
  add_mem : ∀ {a b : A}, mem a → mem b → mem (KAlgebra.add (K := K) a b)
  smul_mem : ∀ (c : K) {a : A}, mem a → mem (KAlgebra.smul c a)
  mul_right_mem : ∀ {a : A} (r : A), mem a → mem (KAlgebra.mul (K := K) a r)

/-- Image f(I) of a subset I under f. -/
def ImageOf {A : Type} (f : A → A) (I : A → Prop) (y : A) : Prop :=
  ∃ x : A, I x ∧ f x = y

/-- Idempotent element: e * e = e. -/
def IsIdempotent {K A : Type} [CharZeroField K] [KAlgebra K A] (e : A) : Prop :=
  KAlgebra.mul (K := K) e e = e

/-- Definition 1.1(1) of Zhao (arXiv:1701.05992): left Mathieu subspace (left-MS). -/
def IsLeftMS {K A : Type} [CharZeroField K] [KAlgebra K A] (V : A → Prop) : Prop :=
  ∀ a b : A, (∀ m : Nat, m ≥ 1 → V (algPow (K := K) a m)) →
    ∃ N : Nat, ∀ m : Nat, m ≥ N → V (KAlgebra.mul (K := K) b (algPow (K := K) a m))

/-- Definition 1.1(2) of Zhao (arXiv:1701.05992): right Mathieu subspace (right-MS). -/
def IsRightMS {K A : Type} [CharZeroField K] [KAlgebra K A] (V : A → Prop) : Prop :=
  ∀ a c : A, (∀ m : Nat, m ≥ 1 → V (algPow (K := K) a m)) →
    ∃ N : Nat, ∀ m : Nat, m ≥ N → V (KAlgebra.mul (K := K) (algPow (K := K) a m) c)

/-- Principal left ideal (e)_left ⊆ V: ∀ b ∈ A, b * e ∈ V. -/
def PrincipalLeftIdealSubset {K A : Type} [CharZeroField K] [KAlgebra K A]
    (e : A) (V : A → Prop) : Prop :=
  ∀ b : A, V (KAlgebra.mul (K := K) b e)

/-- Principal right ideal (e)_right ⊆ V: ∀ c ∈ A, e * c ∈ V. -/
def PrincipalRightIdealSubset {K A : Type} [CharZeroField K] [KAlgebra K A]
    (e : A) (V : A → Prop) : Prop :=
  ∀ c : A, V (KAlgebra.mul (K := K) e c)

/-! ### Exact Statements of Zhao's Conjectures 1.6 and 1.7 (Part B) -/

/-- Conjecture 1.7, Part B (Idempotent Conjecture, Part B) — LND, left-ideal clause. -/
def Conjecture_1_7_PartB_LND_Left : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (D : KDerivation K A), IsLocallyNilpotent (K := K) D.toFun →
    ∀ (I : LeftIdeal K A) (e : A),
      IsIdempotent (K := K) e → ImageOf D.toFun I.mem e →
      PrincipalLeftIdealSubset (K := K) e (ImageOf D.toFun I.mem)

/-- Conjecture 1.7, Part B (Idempotent Conjecture, Part B) — LND, right-ideal clause. -/
def Conjecture_1_7_PartB_LND_Right : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (D : KDerivation K A), IsLocallyNilpotent (K := K) D.toFun →
    ∀ (I : RightIdeal K A) (e : A),
      IsIdempotent (K := K) e → ImageOf D.toFun I.mem e →
      PrincipalRightIdealSubset (K := K) e (ImageOf D.toFun I.mem)

/-- Conjecture 1.7, Part B (Idempotent Conjecture, Part B) — LN E-derivation, left-ideal clause. -/
def Conjecture_1_7_PartB_LNED_Left : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (δ : KEDerivation K A), IsLocallyNilpotent (K := K) δ.toFun →
    ∀ (I : LeftIdeal K A) (e : A),
      IsIdempotent (K := K) e → ImageOf δ.toFun I.mem e →
      PrincipalLeftIdealSubset (K := K) e (ImageOf δ.toFun I.mem)

/-- Conjecture 1.7, Part B (Idempotent Conjecture, Part B) — LN E-derivation, right-ideal clause. -/
def Conjecture_1_7_PartB_LNED_Right : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (δ : KEDerivation K A), IsLocallyNilpotent (K := K) δ.toFun →
    ∀ (I : RightIdeal K A) (e : A),
      IsIdempotent (K := K) e → ImageOf δ.toFun I.mem e →
      PrincipalRightIdealSubset (K := K) e (ImageOf δ.toFun I.mem)

/-- Conjecture 1.6 (LNED Conjecture) — LND, left-ideal clause. -/
def Conjecture_1_6_LND_Left : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (D : KDerivation K A), IsLocallyNilpotent (K := K) D.toFun →
    ∀ (I : LeftIdeal K A), IsLeftMS (K := K) (ImageOf D.toFun I.mem)

/-- Conjecture 1.6 (LNED Conjecture) — LND, right-ideal clause. -/
def Conjecture_1_6_LND_Right : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (D : KDerivation K A), IsLocallyNilpotent (K := K) D.toFun →
    ∀ (I : RightIdeal K A), IsRightMS (K := K) (ImageOf D.toFun I.mem)

/-- Conjecture 1.6 (LNED Conjecture) — LN E-derivation, left-ideal clause. -/
def Conjecture_1_6_LNED_Left : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (δ : KEDerivation K A), IsLocallyNilpotent (K := K) δ.toFun →
    ∀ (I : LeftIdeal K A), IsLeftMS (K := K) (ImageOf δ.toFun I.mem)

/-- Conjecture 1.6 (LNED Conjecture) — LN E-derivation, right-ideal clause. -/
def Conjecture_1_6_LNED_Right : Prop :=
  ∀ (K : Type) [CharZeroField K] (A : Type) [KAlgebra K A]
    (δ : KEDerivation K A), IsLocallyNilpotent (K := K) δ.toFun →
    ∀ (I : RightIdeal K A), IsRightMS (K := K) (ImageOf δ.toFun I.mem)

/-! ## Section 3: Univariate Polynomials `Poly K` over any `CharZeroField K` -/

/-- Finite sum ∑_{i=0}^{n-1} f(i) in K. -/
def sumK {K : Type} [CharZeroField K] (f : Nat → K) : Nat → K
  | 0 => CharZeroField.zero
  | n + 1 => CharZeroField.add (sumK f n) (f n)

namespace SumK

variable {K : Type} [CharZeroField K]

theorem sum_zero (n : Nat) : sumK (K := K) (fun _ => CharZeroField.zero) n = CharZeroField.zero := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumK; rw [ih, CharZeroField.zero_add]

theorem sum_congr {f g : Nat → K} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumK f n = sumK g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumK
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sum_add (f g : Nat → K) (n : Nat) :
    sumK (fun i => CharZeroField.add (f i) (g i)) n =
      CharZeroField.add (sumK f n) (sumK g n) := by
  induction n with
  | zero => symm; exact CharZeroField.zero_add _
  | succ k ih =>
    unfold sumK
    rw [ih]
    calc CharZeroField.add (CharZeroField.add (sumK f k) (sumK g k)) (CharZeroField.add (f k) (g k))
        = CharZeroField.add (sumK f k) (CharZeroField.add (sumK g k) (CharZeroField.add (f k) (g k))) :=
          CharZeroField.add_assoc _ _ _
      _ = CharZeroField.add (sumK f k) (CharZeroField.add (f k) (CharZeroField.add (sumK g k) (g k))) := by
          congr 1
          rw [← CharZeroField.add_assoc, CharZeroField.add_comm (sumK g k) (f k), CharZeroField.add_assoc]
      _ = CharZeroField.add (CharZeroField.add (sumK f k) (f k)) (CharZeroField.add (sumK g k) (g k)) :=
          (CharZeroField.add_assoc _ _ _).symm

theorem sum_mul_left (c : K) (f : Nat → K) (n : Nat) :
    sumK (fun i => CharZeroField.mul c (f i)) n = CharZeroField.mul c (sumK f n) := by
  induction n with
  | zero => symm; exact CharZeroField.mul_zero c
  | succ k ih =>
    unfold sumK
    rw [ih, CharZeroField.left_distrib]

theorem sum_mul_right (f : Nat → K) (c : K) (n : Nat) :
    sumK (fun i => CharZeroField.mul (f i) c) n = CharZeroField.mul (sumK f n) c := by
  induction n with
  | zero => symm; exact CharZeroField.zero_mul c
  | succ k ih =>
    unfold sumK
    rw [ih, CharZeroField.right_distrib]

theorem sum_succ_shift (f : Nat → K) (n : Nat) :
    sumK f (n + 1) = CharZeroField.add (f 0) (sumK (fun i => f (i + 1)) n) := by
  induction n with
  | zero =>
    simp only [sumK]
    rw [CharZeroField.zero_add, CharZeroField.add_zero]
  | succ k ih =>
    change CharZeroField.add (sumK f (k + 1)) (f (k + 1)) = _
    rw [ih, CharZeroField.add_assoc]
    rfl

theorem sum_reverse (f : Nat → K) (n : Nat) :
    sumK (fun i => f (n - i)) (n + 1) = sumK f (n + 1) := by
  induction n generalizing f with
  | zero =>
    simp only [sumK, Nat.sub_zero]
  | succ k ih =>
    rw [sum_succ_shift (fun i => f (k + 1 - i)) (k + 1)]
    simp only [Nat.sub_zero]
    have hsub : (fun i => f (k + 1 - (i + 1))) = (fun i => f (k - i)) := by
      funext i; congr 1; omega
    rw [hsub, ih f, CharZeroField.add_comm]
    rfl

theorem sum_double_swap (f : Nat → Nat → K) (n : Nat) :
    sumK (fun i => sumK (fun j => f i j) (n + 1 - i)) (n + 1) =
    sumK (fun k => sumK (fun i => f i (k - i)) (k + 1)) (n + 1) := by
  induction n generalizing f with
  | zero =>
    simp only [sumK, Nat.sub_zero]
  | succ m ih =>
    -- LHS(m+1) = sum_{i=0}^{m+1} sum_{j=0}^{m+1-i} f i j
    -- Split off i = m+1 (where j = 0) and j = m+1-i for i <= m
    have hlhs :
        sumK (fun i => sumK (fun j => f i j) (m + 2 - i)) (m + 2) =
        CharZeroField.add
          (sumK (fun i => sumK (fun j => f i j) (m + 1 - i)) (m + 1))
          (sumK (fun i => f i (m + 1 - i)) (m + 2)) := by
      change CharZeroField.add
        (sumK (fun i => sumK (fun j => f i j) (m + 2 - i)) (m + 1))
        (sumK (fun j => f (m + 1) j) (m + 2 - (m + 1))) = _
      have hlast : sumK (fun j => f (m + 1) j) (m + 2 - (m + 1)) = f (m + 1) 0 := by
        have h1 : m + 2 - (m + 1) = 1 := by omega
        rw [h1]; unfold sumK; exact CharZeroField.zero_add _
      rw [hlast]
      have hsplit : sumK (fun i => sumK (fun j => f i j) (m + 2 - i)) (m + 1) =
          sumK (fun i => CharZeroField.add (sumK (fun j => f i j) (m + 1 - i)) (f i (m + 1 - i))) (m + 1) := by
        apply sum_congr
        intro i hi
        have h2 : m + 2 - i = (m + 1 - i) + 1 := by omega
        rw [h2]; rfl
      rw [hsplit, sum_add, CharZeroField.add_assoc]
      have h0 : m + 1 - (m + 1) = 0 := by omega
      congr 1
      change CharZeroField.add (sumK (fun i => f i (m + 1 - i)) (m + 1)) (f (m + 1) 0) =
             CharZeroField.add (sumK (fun i => f i (m + 1 - i)) (m + 1)) (f (m + 1) (m + 1 - (m + 1)))
      rw [h0]
    rw [hlhs, ih f]
    rfl

theorem sum_eq_zero_of_all_zero {f : Nat → K} (n : Nat) (h : ∀ i, i < n → f i = CharZeroField.zero) :
    sumK f n = CharZeroField.zero := by
  rw [sum_congr n h, sum_zero]

theorem sum_extend {f : Nat → K} {m n : Nat} (hmn : m ≤ n)
    (hzero : ∀ i, m ≤ i → f i = CharZeroField.zero) :
    sumK f n = sumK f m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m ≤ k
    · change CharZeroField.add (sumK f k) (f k) = sumK f m
      rw [ih hmk, hzero k hmk, CharZeroField.add_zero]
    · have hm : m = k + 1 := by omega
      subst hm; rfl

end SumK

/-- Univariate polynomial over K, represented by finitely supported coefficient function. -/
structure Poly (K : Type) [CharZeroField K] where
  coeff : Nat → K
  finSupp : ∃ N : Nat, ∀ n : Nat, N ≤ n → coeff n = CharZeroField.zero

namespace Poly

variable {K : Type} [CharZeroField K]

theorem ext {p q : Poly K} (h : ∀ n : Nat, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q
  simp only [Poly.mk.injEq]
  funext n
  exact h n

def zero : Poly K := ⟨fun _ => CharZeroField.zero, ⟨0, fun _ _ => rfl⟩⟩

def one : Poly K :=
  ⟨fun n => if n = 0 then CharZeroField.one else CharZeroField.zero,
   ⟨1, fun n hn => by
     have hne : n ≠ 0 := by omega
     simp [hne]⟩⟩

def X : Poly K :=
  ⟨fun n => if n = 1 then CharZeroField.one else CharZeroField.zero,
   ⟨2, fun n hn => by
     have hne : n ≠ 1 := by omega
     simp [hne]⟩⟩

def add (p q : Poly K) : Poly K :=
  ⟨fun n => CharZeroField.add (p.coeff n) (q.coeff n), by
    rcases p.finSupp with ⟨Np, hp⟩
    rcases q.finSupp with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun n hn => ?_⟩
    rw [hp n (Nat.le_trans (Nat.le_max_left Np Nq) hn),
        hq n (Nat.le_trans (Nat.le_max_right Np Nq) hn),
        CharZeroField.zero_add]⟩

def neg (p : Poly K) : Poly K :=
  ⟨fun n => CharZeroField.neg (p.coeff n), by
    rcases p.finSupp with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    rw [hp n hn, CharZeroField.neg_zero]⟩

def sub (p q : Poly K) : Poly K := add p (neg q)

def smul (c : K) (p : Poly K) : Poly K :=
  ⟨fun n => CharZeroField.mul c (p.coeff n), by
    rcases p.finSupp with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    rw [hp n hn, CharZeroField.mul_zero]⟩

def mul (p q : Poly K) : Poly K :=
  ⟨fun n => sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (n - i))) (n + 1), by
    rcases p.finSupp with ⟨Np, hp⟩
    rcases q.finSupp with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    apply SumK.sum_eq_zero_of_all_zero
    intro i _
    by_cases hi : Np ≤ i
    · rw [hp i hi, CharZeroField.zero_mul]
    · have hj : Nq ≤ n - i := by omega
      rw [hq (n - i) hj, CharZeroField.mul_zero]⟩

theorem add_assoc (p q r : Poly K) : add (add p q) r = add p (add q r) :=
  ext fun _ => CharZeroField.add_assoc _ _ _

theorem zero_add (p : Poly K) : add zero p = p :=
  ext fun _ => CharZeroField.zero_add _

theorem add_zero (p : Poly K) : add p zero = p :=
  ext fun _ => CharZeroField.add_zero _

theorem add_comm (p q : Poly K) : add p q = add q p :=
  ext fun _ => CharZeroField.add_comm _ _

theorem add_left_neg (p : Poly K) : add (neg p) p = zero :=
  ext fun _ => CharZeroField.add_left_neg _

theorem add_right_neg (p : Poly K) : add p (neg p) = zero :=
  ext fun _ => CharZeroField.add_right_neg _

theorem mul_comm (p q : Poly K) : mul p q = mul q p := by
  apply ext; intro n
  change sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (n - i))) (n + 1) =
         sumK (fun i => CharZeroField.mul (q.coeff i) (p.coeff (n - i))) (n + 1)
  rw [← SumK.sum_reverse (fun i => CharZeroField.mul (q.coeff i) (p.coeff (n - i))) n]
  apply SumK.sum_congr
  intro i hi
  have h1 : n - (n - i) = i := by omega
  rw [h1, CharZeroField.mul_comm]

theorem one_mul (p : Poly K) : mul one p = p := by
  apply ext; intro n
  change sumK (fun i => CharZeroField.mul (if i = 0 then CharZeroField.one else CharZeroField.zero) (p.coeff (n - i))) (n + 1) = p.coeff n
  rw [SumK.sum_succ_shift]
  simp only [ite_true, Nat.sub_zero, CharZeroField.one_mul]
  have hrest : sumK (fun i => CharZeroField.mul (if i + 1 = 0 then CharZeroField.one else CharZeroField.zero) (p.coeff (n - (i + 1)))) n = CharZeroField.zero := by
    apply SumK.sum_eq_zero_of_all_zero
    intro i _
    simp [CharZeroField.zero_mul]
  rw [hrest, CharZeroField.add_zero]

theorem mul_one (p : Poly K) : mul p one = p := by
  rw [mul_comm, one_mul]

theorem mul_zero (p : Poly K) : mul p zero = zero := by
  apply ext; intro n
  apply SumK.sum_eq_zero_of_all_zero
  intro i _; exact CharZeroField.mul_zero _

theorem zero_mul (p : Poly K) : mul zero p = zero := by
  rw [mul_comm, mul_zero]

theorem left_distrib (p q r : Poly K) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply ext; intro n
  change sumK (fun i => CharZeroField.mul (p.coeff i) (CharZeroField.add (q.coeff (n - i)) (r.coeff (n - i)))) (n + 1) =
         CharZeroField.add
           (sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (n - i))) (n + 1))
           (sumK (fun i => CharZeroField.mul (p.coeff i) (r.coeff (n - i))) (n + 1))
  rw [← SumK.sum_add]
  apply SumK.sum_congr
  intro i _; exact CharZeroField.left_distrib _ _ _

theorem right_distrib (p q r : Poly K) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem mul_assoc (p q r : Poly K) : mul (mul p q) r = mul p (mul q r) := by
  apply ext; intro n
  change sumK (fun k => CharZeroField.mul
      (sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (k - i))) (k + 1))
      (r.coeff (n - k))) (n + 1) =
    sumK (fun i => CharZeroField.mul (p.coeff i)
      (sumK (fun j => CharZeroField.mul (q.coeff j) (r.coeff (n - i - j))) (n - i + 1))) (n + 1)
  have hL :
      sumK (fun k => CharZeroField.mul
        (sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (k - i))) (k + 1))
        (r.coeff (n - k))) (n + 1) =
      sumK (fun k => sumK (fun i => CharZeroField.mul (p.coeff i)
        (CharZeroField.mul (q.coeff (k - i)) (r.coeff (n - k)))) (k + 1)) (n + 1) := by
    apply SumK.sum_congr; intro k _
    rw [← SumK.sum_mul_right]
    apply SumK.sum_congr; intro i _; exact CharZeroField.mul_assoc _ _ _
  have hR :
      sumK (fun i => CharZeroField.mul (p.coeff i)
        (sumK (fun j => CharZeroField.mul (q.coeff j) (r.coeff (n - i - j))) (n - i + 1))) (n + 1) =
      sumK (fun i => sumK (fun j => CharZeroField.mul (p.coeff i)
        (CharZeroField.mul (q.coeff j) (r.coeff (n - (i + j))))) (n + 1 - i)) (n + 1) := by
    apply SumK.sum_congr; intro i hi
    have h1 : n - i + 1 = n + 1 - i := by omega
    rw [h1, ← SumK.sum_mul_left]
    apply SumK.sum_congr; intro j _
    have hsub : n - i - j = n - (i + j) := by omega
    rw [hsub]
  rw [hL, hR, SumK.sum_double_swap (fun i j => CharZeroField.mul (p.coeff i) (CharZeroField.mul (q.coeff j) (r.coeff (n - (i + j)))))]
  apply SumK.sum_congr; intro k _
  apply SumK.sum_congr; intro i hi
  have h2 : i + (k - i) = k := by omega
  rw [h2]

theorem smul_add (c : K) (p q : Poly K) : smul c (add p q) = add (smul c p) (smul c q) :=
  ext fun _ => CharZeroField.left_distrib _ _ _

theorem add_smul (c d : K) (p : Poly K) : smul (CharZeroField.add c d) p = add (smul c p) (smul d p) :=
  ext fun _ => CharZeroField.right_distrib _ _ _

theorem mul_smul (c d : K) (p : Poly K) : smul (CharZeroField.mul c d) p = smul c (smul d p) :=
  ext fun _ => CharZeroField.mul_assoc _ _ _

theorem one_smul (p : Poly K) : smul CharZeroField.one p = p :=
  ext fun _ => CharZeroField.one_mul _

theorem smul_mul_assoc (c : K) (p q : Poly K) : smul c (mul p q) = mul (smul c p) q := by
  apply ext; intro n
  change CharZeroField.mul c (sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (n - i))) (n + 1)) =
         sumK (fun i => CharZeroField.mul (CharZeroField.mul c (p.coeff i)) (q.coeff (n - i))) (n + 1)
  rw [← SumK.sum_mul_left]
  apply SumK.sum_congr; intro i _; exact (CharZeroField.mul_assoc _ _ _).symm

theorem mul_smul_comm (c : K) (p q : Poly K) : smul c (mul p q) = mul p (smul c q) := by
  rw [mul_comm, smul_mul_assoc, mul_comm]

theorem mul_neg (p q : Poly K) : mul p (neg q) = neg (mul p q) := by
  apply ext; intro n
  have h : add (mul p q) (mul p (neg q)) = zero := by
    rw [← left_distrib, add_right_neg, mul_zero]
  have hn := congrArg (fun r => r.coeff n) h
  exact CharZeroField.neg_eq_of_add_eq_zero hn

theorem neg_mul (p q : Poly K) : mul (neg p) q = neg (mul p q) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem coeff_X_mul (p : Poly K) (n : Nat) :
    (mul X p).coeff n = match n with | 0 => CharZeroField.zero | k + 1 => p.coeff k := by
  cases n with
  | zero =>
    change sumK (fun i => CharZeroField.mul (if i = 1 then CharZeroField.one else CharZeroField.zero) (p.coeff (0 - i))) 1 = CharZeroField.zero
    simp only [sumK, Nat.zero_ne_one, ite_false, CharZeroField.zero_mul, CharZeroField.zero_add]
  | succ k =>
    change sumK (fun i => CharZeroField.mul (if i = 1 then CharZeroField.one else CharZeroField.zero) (p.coeff (k + 1 - i))) (k + 2) = p.coeff k
    rw [SumK.sum_succ_shift]
    simp only [Nat.zero_ne_one, ite_false, CharZeroField.zero_mul, CharZeroField.zero_add]
    rw [SumK.sum_succ_shift]
    simp only [ite_true, CharZeroField.one_mul]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hrest : sumK (fun i => CharZeroField.mul (if i + 1 + 1 = 1 then CharZeroField.one else CharZeroField.zero) (p.coeff (k + 1 - (i + 1 + 1)))) k = CharZeroField.zero := by
      apply SumK.sum_eq_zero_of_all_zero
      intro i _
      simp [CharZeroField.zero_mul]
    rw [hrest, CharZeroField.add_zero]

/-! ### Formal Derivative `deriv` on `Poly K` -/

def deriv (p : Poly K) : Poly K :=
  ⟨fun n => CharZeroField.mul (CharZeroField.ofNat (n + 1)) (p.coeff (n + 1)), by
    rcases p.finSupp with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [hN (n + 1) (by omega), CharZeroField.mul_zero]⟩

theorem deriv_add (p q : Poly K) : deriv (add p q) = add (deriv p) (deriv q) :=
  ext fun _ => CharZeroField.left_distrib _ _ _

theorem deriv_smul (c : K) (p : Poly K) : deriv (smul c p) = smul c (deriv p) := by
  apply ext; intro n
  change CharZeroField.mul (CharZeroField.ofNat (n + 1)) (CharZeroField.mul c (p.coeff (n + 1))) =
         CharZeroField.mul c (CharZeroField.mul (CharZeroField.ofNat (n + 1)) (p.coeff (n + 1)))
  rw [← CharZeroField.mul_assoc, CharZeroField.mul_comm (CharZeroField.ofNat (n + 1)) c, CharZeroField.mul_assoc]

theorem deriv_mul (p q : Poly K) : deriv (mul p q) = add (mul (deriv p) q) (mul p (deriv q)) := by
  apply ext; intro n
  change CharZeroField.mul (CharZeroField.ofNat (n + 1))
      (sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (n + 1 - i))) (n + 2)) =
    CharZeroField.add
      (sumK (fun i => CharZeroField.mul (CharZeroField.mul (CharZeroField.ofNat (i + 1)) (p.coeff (i + 1))) (q.coeff (n - i))) (n + 1))
      (sumK (fun i => CharZeroField.mul (p.coeff i) (CharZeroField.mul (CharZeroField.ofNat (n - i + 1)) (q.coeff (n - i + 1)))) (n + 1))
  -- Split LHS using n + 1 = i + (n + 1 - i)
  rw [← SumK.sum_mul_left]
  have hsplit :
      sumK (fun i => CharZeroField.mul (CharZeroField.ofNat (n + 1)) (CharZeroField.mul (p.coeff i) (q.coeff (n + 1 - i)))) (n + 2) =
      sumK (fun i => CharZeroField.add
        (CharZeroField.mul (CharZeroField.ofNat i) (CharZeroField.mul (p.coeff i) (q.coeff (n + 1 - i))))
        (CharZeroField.mul (CharZeroField.ofNat (n + 1 - i)) (CharZeroField.mul (p.coeff i) (q.coeff (n + 1 - i))))) (n + 2) := by
    apply SumK.sum_congr; intro i hi
    have hsum : CharZeroField.ofNat (K := K) (n + 1) =
        CharZeroField.add (CharZeroField.ofNat i) (CharZeroField.ofNat (n + 1 - i)) := by
      have hn : n + 1 = i + (n + 1 - i) := by omega
      rw [← CharZeroField.ofNat_add, ← hn]
    rw [hsum, CharZeroField.right_distrib]
  rw [hsplit, SumK.sum_add]
  congr 1
  · -- First sum: i = 0 term is 0, shift i = j + 1
    rw [SumK.sum_succ_shift]
    have h0 : CharZeroField.mul (CharZeroField.ofNat (K := K) 0)
        (CharZeroField.mul (p.coeff 0) (q.coeff (n + 1 - 0))) = CharZeroField.zero :=
      CharZeroField.zero_mul _
    rw [h0, CharZeroField.zero_add]
    apply SumK.sum_congr; intro j _
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub, ← CharZeroField.mul_assoc]
  · -- Second sum: i = n + 1 term is 0
    unfold sumK
    have hlast : CharZeroField.mul (CharZeroField.ofNat (K := K) (n + 1 - (n + 1)))
        (CharZeroField.mul (p.coeff (n + 1)) (q.coeff (n + 1 - (n + 1)))) = CharZeroField.zero := by
      have h0 : n + 1 - (n + 1) = 0 := by omega
      rw [h0]; exact CharZeroField.zero_mul _
    rw [hlast, CharZeroField.add_zero]
    apply SumK.sum_congr; intro i hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub, ← CharZeroField.mul_assoc,
        CharZeroField.mul_comm (CharZeroField.ofNat (n - i + 1)) (p.coeff i),
        CharZeroField.mul_assoc]

theorem iter_deriv_coeff_zero (p : Poly K) (N : Nat) (hN : ∀ n, N ≤ n → p.coeff n = CharZeroField.zero) :
    ∀ k n : Nat, N ≤ n + k → (iter deriv k p).coeff n = CharZeroField.zero := by
  intro k
  induction k with
  | zero =>
    intro n hn
    exact hN n (by omega)
  | succ m ih =>
    intro n hn
    change CharZeroField.mul (CharZeroField.ofNat (n + 1)) ((iter deriv m p).coeff (n + 1)) = CharZeroField.zero
    rw [ih (n + 1) (by omega), CharZeroField.mul_zero]

theorem deriv_locally_nilpotent (p : Poly K) :
    ∃ m : Nat, m ≥ 1 ∧ iter deriv m p = zero := by
  rcases p.finSupp with ⟨N, hN⟩
  refine ⟨N + 1, by omega, ext fun n => ?_⟩
  exact iter_deriv_coeff_zero p N hN (N + 1) n (by omega)

theorem deriv_X : deriv (K := K) X = one := by
  apply ext; intro n
  cases n with
  | zero =>
    change CharZeroField.mul (CharZeroField.add CharZeroField.zero CharZeroField.one) CharZeroField.one = CharZeroField.one
    rw [CharZeroField.zero_add, CharZeroField.one_mul]
  | succ k =>
    have hne : k + 1 + 1 ≠ 1 := by omega
    change CharZeroField.mul (CharZeroField.ofNat (k + 2)) (if k + 2 = 1 then CharZeroField.one else CharZeroField.zero) =
           if k + 1 = 0 then CharZeroField.one else CharZeroField.zero
    simp [hne, CharZeroField.mul_zero]

theorem deriv_one : deriv (K := K) one = zero := by
  apply ext; intro n
  change CharZeroField.mul (CharZeroField.ofNat (n + 1)) (if n + 1 = 0 then CharZeroField.one else CharZeroField.zero) = CharZeroField.zero
  simp [CharZeroField.mul_zero]

theorem coeff_eq_zero_of_deriv_eq_zero {a : Poly K} (h : deriv a = zero) (k : Nat) (hk : k ≥ 1) :
    a.coeff k = CharZeroField.zero := by
  cases k with
  | zero => omega
  | succ m =>
    have hm := congrArg (fun p => p.coeff m) h
    change CharZeroField.mul (CharZeroField.ofNat (m + 1)) (a.coeff (m + 1)) = CharZeroField.zero at hm
    exact CharZeroField.eq_zero_of_mul_eq_zero (CharZeroField.ofNat_ne_zero (m + 1) (by omega)) hm

/-! ### Shift Endomorphism `shift` (f(x) ↦ f(x + 1)) and E-Derivation `polyDelta = I - shift` -/

def polyPow (p : Poly K) : Nat → Poly K
  | 0 => one
  | n + 1 => mul (polyPow p n) p

def sumPoly (f : Nat → Poly K) : Nat → Poly K
  | 0 => zero
  | n + 1 => add (sumPoly f n) (f n)

theorem sumPoly_coeff (f : Nat → Poly K) (n m : Nat) :
    (sumPoly f n).coeff m = sumK (fun i => (f i).coeff m) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change CharZeroField.add ((sumPoly f k).coeff m) ((f k).coeff m) = _
    rw [ih]; rfl

theorem sumPoly_add (f g : Nat → Poly K) (n : Nat) :
    sumPoly (fun i => add (f i) (g i)) n = add (sumPoly f n) (sumPoly g n) := by
  apply ext; intro m
  rw [sumPoly_coeff, show (add (sumPoly f n) (sumPoly g n)).coeff m = CharZeroField.add ((sumPoly f n).coeff m) ((sumPoly g n).coeff m) from rfl,
      sumPoly_coeff, sumPoly_coeff, ← SumK.sum_add]
  rfl

theorem sumPoly_smul (c : K) (f : Nat → Poly K) (n : Nat) :
    sumPoly (fun i => smul c (f i)) n = smul c (sumPoly f n) := by
  apply ext; intro m
  rw [sumPoly_coeff, show (smul c (sumPoly f n)).coeff m = CharZeroField.mul c ((sumPoly f n).coeff m) from rfl,
      sumPoly_coeff, ← SumK.sum_mul_left]
  rfl

theorem sumPoly_mul_right (f : Nat → Poly K) (q : Poly K) (n : Nat) :
    mul (sumPoly f n) q = sumPoly (fun i => mul (f i) q) n := by
  induction n with
  | zero => exact zero_mul q
  | succ k ih =>
    change mul (add (sumPoly f k) (f k)) q = add (sumPoly (fun i => mul (f i) q) k) (mul (f k) q)
    rw [right_distrib, ih]

theorem sumPoly_mul_left (p : Poly K) (f : Nat → Poly K) (n : Nat) :
    mul p (sumPoly f n) = sumPoly (fun i => mul p (f i)) n := by
  rw [mul_comm, sumPoly_mul_right]
  apply ext; intro m
  rw [sumPoly_coeff, sumPoly_coeff]
  apply SumK.sum_congr; intro i _; rw [mul_comm]

theorem sumPoly_congr {f g : Nat → Poly K} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumPoly f n = sumPoly g n := by
  apply ext; intro m
  rw [sumPoly_coeff, sumPoly_coeff]
  apply SumK.sum_congr; intro i hi; rw [h i hi]

theorem sumPoly_extend {f : Nat → Poly K} {m n : Nat} (hmn : m ≤ n)
    (hzero : ∀ i, m ≤ i → f i = zero) :
    sumPoly f n = sumPoly f m := by
  apply ext; intro k
  rw [sumPoly_coeff, sumPoly_coeff]
  apply SumK.sum_extend hmn
  intro i hi; rw [hzero i hi]; rfl

theorem polyPow_add (p : Poly K) (m n : Nat) :
    polyPow p (m + n) = mul (polyPow p m) (polyPow p n) := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (mul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change mul (polyPow p (m + k)) p = mul (polyPow p m) (mul (polyPow p k) p)
    rw [ih, mul_assoc]

def xPlus1 : Poly K := add X one

theorem coeff_xPlus1_mul (p : Poly K) (n : Nat) :
    (mul p xPlus1).coeff n =
      match n with
      | 0 => p.coeff 0
      | k + 1 => CharZeroField.add (p.coeff k) (p.coeff (k + 1)) := by
  rw [mul_comm]
  change (mul (add X one) p).coeff n = _
  rw [right_distrib, one_mul]
  change CharZeroField.add ((mul X p).coeff n) (p.coeff n) = _
  rw [coeff_X_mul]
  cases n with
  | zero => exact CharZeroField.zero_add _
  | succ k => rfl

theorem polyPow_xPlus1_coeff_gt (k n : Nat) (hn : k < n) :
    (polyPow (K := K) xPlus1 k).coeff n = CharZeroField.zero := by
  induction k generalizing n with
  | zero =>
    change (if n = 0 then CharZeroField.one else CharZeroField.zero) = CharZeroField.zero
    have hne : n ≠ 0 := by omega
    simp [hne]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ m =>
      change (mul (polyPow xPlus1 j) xPlus1).coeff (m + 1) = CharZeroField.zero
      rw [coeff_xPlus1_mul]; dsimp only
      rw [ih m (by omega), ih (m + 1) (by omega), CharZeroField.zero_add]

theorem polyPow_xPlus1_coeff_self (k : Nat) :
    (polyPow (K := K) xPlus1 k).coeff k = CharZeroField.one := by
  induction k with
  | zero => rfl
  | succ j ih =>
    change (mul (polyPow xPlus1 j) xPlus1).coeff (j + 1) = CharZeroField.one
    rw [coeff_xPlus1_mul]; dsimp only
    rw [ih, polyPow_xPlus1_coeff_gt j (j + 1) (by omega), CharZeroField.add_zero]

theorem polyPow_xPlus1_coeff_pred (k : Nat) :
    (polyPow (K := K) xPlus1 (k + 1)).coeff k = CharZeroField.ofNat (k + 1) := by
  induction k with
  | zero =>
    change (mul one xPlus1).coeff 0 = CharZeroField.add CharZeroField.zero CharZeroField.one
    rw [coeff_xPlus1_mul]; dsimp only
    change CharZeroField.one = CharZeroField.add CharZeroField.zero CharZeroField.one
    exact (CharZeroField.zero_add _).symm
  | succ j ih =>
    change (mul (polyPow xPlus1 (j + 1)) xPlus1).coeff (j + 1) =
           CharZeroField.add (CharZeroField.ofNat (j + 1)) CharZeroField.one
    rw [coeff_xPlus1_mul]; dsimp only
    rw [ih, polyPow_xPlus1_coeff_self (j + 1)]

/-- Bounded evaluation at x + 1: ∑_{k=0}^{N-1} p_k · (x + 1)^k. -/
def shiftBound (p : Poly K) (N : Nat) : Poly K :=
  sumPoly (fun k => smul (p.coeff k) (polyPow xPlus1 k)) N

theorem shiftBound_eq_of_le (p : Poly K) {M N : Nat} (hMN : M ≤ N)
    (hM : ∀ n, M ≤ n → p.coeff n = CharZeroField.zero) :
    shiftBound p N = shiftBound p M := by
  unfold shiftBound
  apply sumPoly_extend hMN
  intro i hi
  rw [hM i hi]
  apply ext; intro m; exact CharZeroField.zero_mul _

/-- Shift endomorphism φ(p)(x) = p(x + 1). -/
noncomputable def shift (p : Poly K) : Poly K :=
  shiftBound p (Classical.choose p.finSupp)

theorem shift_eq_shiftBound (p : Poly K) (N : Nat) (hN : ∀ n, N ≤ n → p.coeff n = CharZeroField.zero) :
    shift p = shiftBound p N := by
  unfold shift
  let M := Classical.choose p.finSupp
  have hM : ∀ n, M ≤ n → p.coeff n = CharZeroField.zero := Classical.choose_spec p.finSupp
  have h1 : shiftBound p (max M N) = shiftBound p M := shiftBound_eq_of_le p (Nat.le_max_left M N) hM
  have h2 : shiftBound p (max M N) = shiftBound p N := shiftBound_eq_of_le p (Nat.le_max_right M N) hN
  rw [← h1, h2]

theorem shift_add (p q : Poly K) : shift (add p q) = add (shift p) (shift q) := by
  rcases p.finSupp with ⟨Np, hp⟩
  rcases q.finSupp with ⟨Nq, hq⟩
  let N := max Np Nq
  have hpN : ∀ n, N ≤ n → p.coeff n = CharZeroField.zero := fun n hn => hp n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hqN : ∀ n, N ≤ n → q.coeff n = CharZeroField.zero := fun n hn => hq n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hpqN : ∀ n, N ≤ n → (add p q).coeff n = CharZeroField.zero := fun n hn => by
    change CharZeroField.add (p.coeff n) (q.coeff n) = CharZeroField.zero
    rw [hpN n hn, hqN n hn, CharZeroField.zero_add]
  rw [shift_eq_shiftBound (add p q) N hpqN, shift_eq_shiftBound p N hpN, shift_eq_shiftBound q N hqN]
  unfold shiftBound
  rw [← sumPoly_add]
  apply sumPoly_congr; intro k _
  exact add_smul _ _ _

theorem shift_smul (c : K) (p : Poly K) : shift (smul c p) = smul c (shift p) := by
  rcases p.finSupp with ⟨N, hN⟩
  have hcN : ∀ n, N ≤ n → (smul c p).coeff n = CharZeroField.zero := fun n hn => by
    change CharZeroField.mul c (p.coeff n) = CharZeroField.zero
    rw [hN n hn, CharZeroField.mul_zero]
  rw [shift_eq_shiftBound (smul c p) N hcN, shift_eq_shiftBound p N hN]
  unfold shiftBound
  rw [← sumPoly_smul]
  apply sumPoly_congr; intro k _
  exact mul_smul _ _ _

theorem shift_mul (p q : Poly K) : shift (mul p q) = mul (shift p) (shift q) := by
  rcases p.finSupp with ⟨Np, hp⟩
  rcases q.finSupp with ⟨Nq, hq⟩
  have hpq : ∀ n, Np + Nq ≤ n → (mul p q).coeff n = CharZeroField.zero := by
    intro n hn
    apply SumK.sum_eq_zero_of_all_zero; intro i _
    by_cases hi : Np ≤ i
    · rw [hp i hi, CharZeroField.zero_mul]
    · rw [hq (n - i) (by omega), CharZeroField.mul_zero]
  rw [shift_eq_shiftBound (mul p q) (Np + Nq) hpq,
      shift_eq_shiftBound p Np hp,
      shift_eq_shiftBound q Nq hq]
  unfold shiftBound
  -- Compare coefficients at each m : Nat
  apply ext; intro m
  -- Expand RHS using sumPoly_mul_right and sumPoly_mul_left
  rw [sumPoly_mul_right]
  have hrhs :
      sumPoly (fun i => mul (smul (p.coeff i) (polyPow xPlus1 i))
        (sumPoly (fun j => smul (q.coeff j) (polyPow xPlus1 j)) Nq)) Np =
      sumPoly (fun i => sumPoly (fun j =>
        smul (CharZeroField.mul (p.coeff i) (q.coeff j)) (polyPow xPlus1 (i + j))) Nq) Np := by
    apply sumPoly_congr; intro i _
    rw [sumPoly_mul_left]
    apply sumPoly_congr; intro j _
    rw [← smul_mul_assoc, ← mul_smul_comm, ← mul_smul, polyPow_add]
  rw [hrhs]
  -- Now compare at coeff m:
  -- LHS: ∑_{k=0}^{Np+Nq-1} (∑_{i=0}^{k} p_i q_{k-i}) * (x+1)^k[m]
  -- RHS: ∑_{i=0}^{Np-1} ∑_{j=0}^{Nq-1} p_i q_j * (x+1)^{i+j}[m]
  rw [sumPoly_coeff, sumPoly_coeff]
  have h1 :
      sumK (fun i => (sumPoly (fun j => smul (CharZeroField.mul (p.coeff i) (q.coeff j)) (polyPow xPlus1 (i + j))) Nq).coeff m) Np =
      sumK (fun i => sumK (fun j => CharZeroField.mul (CharZeroField.mul (p.coeff i) (q.coeff j)) ((polyPow xPlus1 (i + j)).coeff m)) (Np + Nq - i)) (Np + Nq) := by
    rw [SumK.sum_extend (m := Np) (n := Np + Nq) (by omega)]
    · apply SumK.sum_congr; intro i hi
      rw [sumPoly_coeff]
      rw [SumK.sum_extend (m := Nq) (n := Np + Nq - i) (by omega)]
      · rfl
      · intro j hj
        rw [hq j hj, CharZeroField.mul_zero, CharZeroField.zero_mul]
    · intro i hi
      apply SumK.sum_eq_zero_of_all_zero; intro j _
      rw [hp i hi, CharZeroField.zero_mul, CharZeroField.zero_mul]
  rw [h1]
  cases hN : Np + Nq with
  | zero =>
    rfl
  | succ M =>
    rw [SumK.sum_double_swap (fun i j => CharZeroField.mul (CharZeroField.mul (p.coeff i) (q.coeff j)) ((polyPow xPlus1 (i + j)).coeff m)) M]
    apply SumK.sum_congr; intro k _
    change CharZeroField.mul
        (sumK (fun i => CharZeroField.mul (p.coeff i) (q.coeff (k - i))) (k + 1))
        ((polyPow xPlus1 k).coeff m) = _
    rw [← SumK.sum_mul_right]
    apply SumK.sum_congr; intro i hi
    have hik : i + (k - i) = k := by omega
    rw [hik]

/-- E-derivation on Poly K: δ(p) = p - shift(p). -/
noncomputable def polyDelta (p : Poly K) : Poly K := sub p (shift p)

theorem polyDelta_add (p q : Poly K) : polyDelta (add p q) = add (polyDelta p) (polyDelta q) := by
  unfold polyDelta sub
  rw [shift_add]
  apply ext; intro n
  change CharZeroField.add (CharZeroField.add (p.coeff n) (q.coeff n))
      (CharZeroField.neg (CharZeroField.add ((shift p).coeff n) ((shift q).coeff n))) =
    CharZeroField.add
      (CharZeroField.add (p.coeff n) (CharZeroField.neg ((shift p).coeff n)))
      (CharZeroField.add (q.coeff n) (CharZeroField.neg ((shift q).coeff n)))
  rw [CharZeroField.neg_add]
  calc CharZeroField.add (CharZeroField.add (p.coeff n) (q.coeff n))
          (CharZeroField.add (CharZeroField.neg ((shift p).coeff n)) (CharZeroField.neg ((shift q).coeff n)))
      = CharZeroField.add (p.coeff n) (CharZeroField.add (q.coeff n)
          (CharZeroField.add (CharZeroField.neg ((shift p).coeff n)) (CharZeroField.neg ((shift q).coeff n)))) :=
        CharZeroField.add_assoc _ _ _
    _ = CharZeroField.add (p.coeff n) (CharZeroField.add (CharZeroField.neg ((shift p).coeff n))
          (CharZeroField.add (q.coeff n) (CharZeroField.neg ((shift q).coeff n)))) := by
        congr 1
        rw [← CharZeroField.add_assoc, CharZeroField.add_comm (q.coeff n), CharZeroField.add_assoc]
    _ = CharZeroField.add (CharZeroField.add (p.coeff n) (CharZeroField.neg ((shift p).coeff n)))
          (CharZeroField.add (q.coeff n) (CharZeroField.neg ((shift q).coeff n))) :=
        (CharZeroField.add_assoc _ _ _).symm

theorem polyDelta_smul (c : K) (p : Poly K) : polyDelta (smul c p) = smul c (polyDelta p) := by
  unfold polyDelta sub
  rw [shift_smul]
  apply ext; intro n
  change CharZeroField.add (CharZeroField.mul c (p.coeff n)) (CharZeroField.neg (CharZeroField.mul c ((shift p).coeff n))) =
         CharZeroField.mul c (CharZeroField.add (p.coeff n) (CharZeroField.neg ((shift p).coeff n)))
  rw [CharZeroField.left_distrib, CharZeroField.mul_neg]

theorem polyDelta_prod_rule (p q : Poly K) :
    polyDelta (mul p q) = sub (add (mul (polyDelta p) q) (mul p (polyDelta q))) (mul (polyDelta p) (polyDelta q)) := by
  unfold polyDelta sub
  rw [shift_mul]
  -- Algebra: (p - sp)*q + p*(q - sq) - (p - sp)*(q - sq) = pq - sp*sq
  apply ext; intro n
  have h1 : add (mul (add p (neg (shift p))) q) (mul p (add q (neg (shift q)))) =
      add (add (mul p q) (neg (mul (shift p) q))) (add (mul p q) (neg (mul p (shift q)))) := by
    rw [right_distrib, left_distrib, neg_mul, mul_neg]
  have h2 : mul (add p (neg (shift p))) (add q (neg (shift q))) =
      add (add (mul p q) (neg (mul p (shift q)))) (add (neg (mul (shift p) q)) (mul (shift p) (shift q))) := by
    rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, neg_mul, mul_neg]
    congr 1; congr 1
    apply ext; intro m; exact CharZeroField.neg_neg _
  rw [h1, h2]
  let A := (mul p q).coeff n
  let B := (mul (shift p) q).coeff n
  let C := (mul p (shift q)).coeff n
  let D := (mul (shift p) (shift q)).coeff n
  change CharZeroField.add A (CharZeroField.neg D) =
    CharZeroField.add
      (CharZeroField.add (CharZeroField.add A (CharZeroField.neg B)) (CharZeroField.add A (CharZeroField.neg C)))
      (CharZeroField.neg (CharZeroField.add (CharZeroField.add A (CharZeroField.neg C)) (CharZeroField.add (CharZeroField.neg B) D)))
  rw [CharZeroField.neg_add, CharZeroField.neg_add, CharZeroField.neg_add,
      CharZeroField.neg_neg, CharZeroField.neg_neg]
  -- Simplify RHS step by step
  have hcancel1 :
      CharZeroField.add (CharZeroField.add (CharZeroField.add A (CharZeroField.neg B)) (CharZeroField.add A (CharZeroField.neg C)))
        (CharZeroField.add (CharZeroField.add (CharZeroField.neg A) C) (CharZeroField.add B (CharZeroField.neg D))) =
      CharZeroField.add (CharZeroField.add A (CharZeroField.neg B))
        (CharZeroField.add (CharZeroField.add (CharZeroField.add A (CharZeroField.neg C)) (CharZeroField.add (CharZeroField.neg A) C))
          (CharZeroField.add B (CharZeroField.neg D))) := by
    rw [CharZeroField.add_assoc, ← CharZeroField.add_assoc (CharZeroField.add A (CharZeroField.neg C))]
  have hzeroAC : CharZeroField.add (CharZeroField.add A (CharZeroField.neg C)) (CharZeroField.add (CharZeroField.neg A) C) = CharZeroField.zero := by
    calc CharZeroField.add (CharZeroField.add A (CharZeroField.neg C)) (CharZeroField.add (CharZeroField.neg A) C)
        = CharZeroField.add (CharZeroField.add A (CharZeroField.neg A)) (CharZeroField.add (CharZeroField.neg C) C) := by
          rw [CharZeroField.add_assoc, ← CharZeroField.add_assoc (CharZeroField.neg C),
              CharZeroField.add_comm (CharZeroField.neg C) (CharZeroField.neg A),
              CharZeroField.add_assoc (CharZeroField.neg A), ← CharZeroField.add_assoc A]
      _ = CharZeroField.add CharZeroField.zero CharZeroField.zero := by
          rw [CharZeroField.add_right_neg, CharZeroField.add_left_neg]
      _ = CharZeroField.zero := CharZeroField.zero_add _
  rw [hcancel1, hzeroAC, CharZeroField.zero_add]
  calc CharZeroField.add A (CharZeroField.neg D)
      = CharZeroField.add A (CharZeroField.add CharZeroField.zero (CharZeroField.neg D)) := by
        rw [CharZeroField.zero_add]
    _ = CharZeroField.add A (CharZeroField.add (CharZeroField.add (CharZeroField.neg B) B) (CharZeroField.neg D)) := by
        rw [CharZeroField.add_left_neg]
    _ = CharZeroField.add (CharZeroField.add A (CharZeroField.neg B)) (CharZeroField.add B (CharZeroField.neg D)) := by
        rw [CharZeroField.add_assoc (CharZeroField.neg B), ← CharZeroField.add_assoc A]

theorem shift_coeff_ge_of_bound (p : Poly K) (N : Nat)
    (hN : ∀ n, N ≤ n → p.coeff n = CharZeroField.zero) :
    ∀ m, N ≤ m → (shift p).coeff m = CharZeroField.zero := by
  intro m hm
  rw [shift_eq_shiftBound p N hN]
  unfold shiftBound
  rw [sumPoly_coeff]
  apply SumK.sum_eq_zero_of_all_zero
  intro k hk
  change CharZeroField.mul (p.coeff k) ((polyPow xPlus1 k).coeff m) = CharZeroField.zero
  rw [polyPow_xPlus1_coeff_gt k m (by omega), CharZeroField.mul_zero]

theorem polyDelta_bound_step (p : Poly K) (N : Nat)
    (hN : ∀ n, N + 1 ≤ n → p.coeff n = CharZeroField.zero) :
    ∀ m, N ≤ m → (polyDelta p).coeff m = CharZeroField.zero := by
  intro m hm
  unfold polyDelta sub
  change CharZeroField.add (p.coeff m) (CharZeroField.neg ((shift p).coeff m)) = CharZeroField.zero
  by_cases hgt : N + 1 ≤ m
  · rw [hN m hgt, shift_coeff_ge_of_bound p (N + 1) hN m hgt, CharZeroField.neg_zero, CharZeroField.zero_add]
  · have heq : m = N := by omega
    subst m
    rw [shift_eq_shiftBound p (N + 1) hN]
    unfold shiftBound
    rw [sumPoly_coeff]
    change CharZeroField.add (p.coeff N)
        (CharZeroField.neg (CharZeroField.add (sumK (fun k => (smul (p.coeff k) (polyPow xPlus1 k)).coeff N) N)
          ((smul (p.coeff N) (polyPow xPlus1 N)).coeff N))) = CharZeroField.zero
    have hprev : sumK (fun k => (smul (p.coeff k) (polyPow xPlus1 k)).coeff N) N = CharZeroField.zero := by
      apply SumK.sum_eq_zero_of_all_zero; intro k hk
      change CharZeroField.mul (p.coeff k) ((polyPow xPlus1 k).coeff N) = CharZeroField.zero
      rw [polyPow_xPlus1_coeff_gt k N hk, CharZeroField.mul_zero]
    rw [hprev, CharZeroField.zero_add]
    change CharZeroField.add (p.coeff N)
        (CharZeroField.neg (CharZeroField.mul (p.coeff N) ((polyPow xPlus1 N).coeff N))) = CharZeroField.zero
    rw [polyPow_xPlus1_coeff_self N, CharZeroField.mul_one, CharZeroField.add_right_neg]

theorem iter_polyDelta_bound (p : Poly K) :
    ∀ k N : Nat, (∀ n, N + k ≤ n → p.coeff n = CharZeroField.zero) →
    ∀ m, N ≤ m → (iter polyDelta k p).coeff m = CharZeroField.zero := by
  intro k
  induction k with
  | zero =>
    intro N hN m hm
    exact hN m (by omega)
  | succ j ih =>
    intro N hN m hm
    exact polyDelta_bound_step (iter polyDelta j p) N
      (ih (N + 1) (fun n hn => hN n (by omega))) m hm

theorem polyDelta_locally_nilpotent (p : Poly K) :
    ∃ m : Nat, m ≥ 1 ∧ iter polyDelta m p = zero := by
  rcases p.finSupp with ⟨N, hN⟩
  refine ⟨N + 1, by omega, ext fun n => ?_⟩
  exact iter_polyDelta_bound p (N + 1) 0 (fun k hk => hN k (by omega)) n (Nat.zero_le n)

theorem shift_X : shift (K := K) X = xPlus1 := by
  rw [shift_eq_shiftBound X 2 (fun n hn => by
    have hne : n ≠ 1 := by omega
    change (if n = 1 then CharZeroField.one else CharZeroField.zero) = CharZeroField.zero
    simp [hne])]
  unfold shiftBound sumPoly
  apply ext; intro n
  change CharZeroField.add
      (CharZeroField.add CharZeroField.zero (CharZeroField.mul (if 0 = 1 then CharZeroField.one else CharZeroField.zero) ((polyPow xPlus1 0).coeff n)))
      (CharZeroField.mul (if 1 = 1 then CharZeroField.one else CharZeroField.zero) ((polyPow xPlus1 1).coeff n)) =
    xPlus1.coeff n
  simp only [Nat.zero_ne_one, ite_false, ite_true, CharZeroField.zero_mul, CharZeroField.zero_add, CharZeroField.one_mul]
  change (mul one xPlus1).coeff n = xPlus1.coeff n
  rw [one_mul]

theorem shift_one : shift (K := K) one = one := by
  rw [shift_eq_shiftBound one 1 (fun n hn => by
    have hne : n ≠ 0 := by omega
    change (if n = 0 then CharZeroField.one else CharZeroField.zero) = CharZeroField.zero
    simp [hne])]
  unfold shiftBound sumPoly
  apply ext; intro n
  change CharZeroField.add CharZeroField.zero (CharZeroField.mul CharZeroField.one (one.coeff n)) = one.coeff n
  rw [CharZeroField.zero_add, CharZeroField.one_mul]

theorem polyDelta_X : polyDelta (K := K) X = neg one := by
  unfold polyDelta sub
  rw [shift_X]
  apply ext; intro n
  change CharZeroField.add (X.coeff n) (CharZeroField.neg (CharZeroField.add (X.coeff n) (one.coeff n))) =
         CharZeroField.neg (one.coeff n)
  rw [CharZeroField.neg_add, ← CharZeroField.add_assoc, CharZeroField.add_right_neg, CharZeroField.zero_add]

theorem polyDelta_one : polyDelta (K := K) one = zero := by
  unfold polyDelta sub
  rw [shift_one, add_right_neg]

/-- Key lemma: if δ(a) = 0 (i.e. a(x+1) = a(x)), then a is a constant polynomial. -/
theorem coeff_eq_zero_of_polyDelta_eq_zero {a : Poly K} (h : polyDelta a = zero) :
    ∀ k : Nat, k ≥ 1 → a.coeff k = CharZeroField.zero := by
  have hshift : shift a = a := by
    apply ext; intro n
    have hn := congrArg (fun p => p.coeff n) h
    change CharZeroField.add (a.coeff n) (CharZeroField.neg ((shift a).coeff n)) = CharZeroField.zero at hn
    have hneg := CharZeroField.neg_eq_of_add_eq_zero hn
    have h1 := congrArg CharZeroField.neg hneg
    rw [CharZeroField.neg_neg, CharZeroField.neg_neg] at h1
    exact h1
  -- Descending induction on support bound N
  have hdesc : ∀ N : Nat, (∀ n, N ≤ n → a.coeff n = CharZeroField.zero) →
      ∀ k, k ≥ 1 → a.coeff k = CharZeroField.zero := by
    intro N
    induction N with
    | zero => intro hN k _; exact hN k (Nat.zero_le k)
    | succ d ih =>
      intro hd
      cases d with
      | zero =>
        intro k hk
        exact hd k hk
      | succ j =>
        -- Show a.coeff (j + 1) = 0 using (shift a).coeff j = a.coeff j + (j+1)*a.coeff(j+1)
        have hj1 : a.coeff (j + 1) = CharZeroField.zero := by
          have hcoeff := congrArg (fun p => p.coeff j) hshift
          rw [shift_eq_shiftBound a (j + 2) hd] at hcoeff
          unfold shiftBound at hcoeff
          rw [sumPoly_coeff] at hcoeff
          change CharZeroField.add
              (CharZeroField.add (sumK (fun i => (smul (a.coeff i) (polyPow xPlus1 i)).coeff j) j)
                ((smul (a.coeff j) (polyPow xPlus1 j)).coeff j))
              ((smul (a.coeff (j + 1)) (polyPow xPlus1 (j + 1))).coeff j) = a.coeff j at hcoeff
          have hprev : sumK (fun i => (smul (a.coeff i) (polyPow xPlus1 i)).coeff j) j = CharZeroField.zero := by
            apply SumK.sum_eq_zero_of_all_zero; intro i hi
            change CharZeroField.mul (a.coeff i) ((polyPow xPlus1 i).coeff j) = CharZeroField.zero
            rw [polyPow_xPlus1_coeff_gt i j hi, CharZeroField.mul_zero]
          rw [hprev, CharZeroField.zero_add] at hcoeff
          change CharZeroField.add
              (CharZeroField.mul (a.coeff j) ((polyPow xPlus1 j).coeff j))
              (CharZeroField.mul (a.coeff (j + 1)) ((polyPow xPlus1 (j + 1)).coeff j)) = a.coeff j at hcoeff
          rw [polyPow_xPlus1_coeff_self j, CharZeroField.mul_one, polyPow_xPlus1_coeff_pred j] at hcoeff
          have h0 : CharZeroField.mul (a.coeff (j + 1)) (CharZeroField.ofNat (j + 1)) = CharZeroField.zero := by
            have h' : CharZeroField.add (a.coeff j) (CharZeroField.mul (a.coeff (j + 1)) (CharZeroField.ofNat (j + 1))) =
                      CharZeroField.add (a.coeff j) CharZeroField.zero := by
              rw [hcoeff, CharZeroField.add_zero]
            exact CharZeroField.add_left_cancel h'
          rw [CharZeroField.mul_comm] at h0
          exact CharZeroField.eq_zero_of_mul_eq_zero (CharZeroField.ofNat_ne_zero (j + 1) (by omega)) h0
        apply ih
        intro n hn
        by_cases hgt : j + 2 ≤ n
        · exact hd n hgt
        · have heq : n = j + 1 := by omega
          subst heq; exact hj1
  rcases a.finSupp with ⟨N, hN⟩
  exact hdesc N hN

end Poly

/-! ## Section 4: Matrix Algebra `Mat2 (Poly K)` and Counterexample Operators -/

structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

namespace Mat2Poly

variable {K : Type} [CharZeroField K]

abbrev M (K : Type) [CharZeroField K] := Mat2 (Poly K)

def zero : Mat2 (Poly K) := ⟨Poly.zero, Poly.zero, Poly.zero, Poly.zero⟩
def one : Mat2 (Poly K) := ⟨Poly.one, Poly.zero, Poly.zero, Poly.one⟩

def add (A B : Mat2 (Poly K)) : Mat2 (Poly K) :=
  ⟨Poly.add A.a11 B.a11, Poly.add A.a12 B.a12, Poly.add A.a21 B.a21, Poly.add A.a22 B.a22⟩

def neg (A : Mat2 (Poly K)) : Mat2 (Poly K) :=
  ⟨Poly.neg A.a11, Poly.neg A.a12, Poly.neg A.a21, Poly.neg A.a22⟩

def smul (c : K) (A : Mat2 (Poly K)) : Mat2 (Poly K) :=
  ⟨Poly.smul c A.a11, Poly.smul c A.a12, Poly.smul c A.a21, Poly.smul c A.a22⟩

def mul (A B : Mat2 (Poly K)) : Mat2 (Poly K) :=
  ⟨Poly.add (Poly.mul A.a11 B.a11) (Poly.mul A.a12 B.a21),
   Poly.add (Poly.mul A.a11 B.a12) (Poly.mul A.a12 B.a22),
   Poly.add (Poly.mul A.a21 B.a11) (Poly.mul A.a22 B.a21),
   Poly.add (Poly.mul A.a21 B.a12) (Poly.mul A.a22 B.a22)⟩

private theorem poly_four_add (a b c d : Poly K) :
    Poly.add (Poly.add a b) (Poly.add c d) = Poly.add (Poly.add a c) (Poly.add b d) := by
  rw [Poly.add_assoc, ← Poly.add_assoc b c d, Poly.add_comm b c, Poly.add_assoc c b d, ← Poly.add_assoc a]

instance instKAlgebraMat2Poly : KAlgebra K (Mat2 (Poly K)) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  smul := smul
  add_assoc := fun A B C => by
    cases A; cases B; cases C
    simp [add, Poly.add_assoc]
  zero_add := fun A => by
    cases A; simp [zero, add, Poly.zero_add]
  add_comm := fun A B => by
    cases A; cases B; simp [add, Poly.add_comm]
  add_left_neg := fun A => by
    cases A; simp [zero, add, neg, Poly.add_left_neg]
  mul_assoc := fun A B C => by
    cases A; cases B; cases C
    simp only [mul, Mat2.mk.injEq, Poly.left_distrib, Poly.right_distrib, Poly.mul_assoc]
    exact ⟨poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _⟩
  one_mul := fun A => by
    cases A
    simp [one, mul, Poly.one_mul, Poly.zero_mul, Poly.add_zero, Poly.zero_add]
  mul_one := fun A => by
    cases A
    simp [one, mul, Poly.mul_one, Poly.mul_zero, Poly.add_zero, Poly.zero_add]
  left_distrib := fun A B C => by
    cases A; cases B; cases C
    simp only [mul, add, Mat2.mk.injEq, Poly.left_distrib]
    exact ⟨poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _⟩
  right_distrib := fun A B C => by
    cases A; cases B; cases C
    simp only [mul, add, Mat2.mk.injEq, Poly.right_distrib]
    exact ⟨poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _⟩
  smul_add := fun c A B => by
    cases A; cases B; simp [smul, add, Poly.smul_add]
  add_smul := fun c d A => by
    cases A; simp [smul, add, Poly.add_smul]
  mul_smul := fun c d A => by
    cases A; simp [smul, Poly.mul_smul]
  one_smul := fun A => by
    cases A; simp [smul, Poly.one_smul]
  smul_mul_assoc := fun c A B => by
    cases A; cases B; simp [smul, mul, Poly.smul_add, Poly.smul_mul_assoc]
  mul_smul_comm := fun c A B => by
    cases A; cases B; simp [smul, mul, Poly.smul_add, Poly.mul_smul_comm]

/-- Entrywise derivation D = d/dx on M_2(K[x]). -/
def matDerivFun (A : Mat2 (Poly K)) : Mat2 (Poly K) :=
  ⟨Poly.deriv A.a11, Poly.deriv A.a12, Poly.deriv A.a21, Poly.deriv A.a22⟩

def matDeriv : KDerivation K (Mat2 (Poly K)) where
  toFun := matDerivFun
  map_add := fun A B => by
    cases A; cases B; simp [matDerivFun, KAlgebra.add, add, Poly.deriv_add]
  map_smul := fun c A => by
    cases A; simp [matDerivFun, KAlgebra.smul, smul, Poly.deriv_smul]
  leibniz := fun A B => by
    cases A; cases B
    simp only [matDerivFun, KAlgebra.mul, KAlgebra.add, mul, add, Mat2.mk.injEq,
               Poly.deriv_add, Poly.deriv_mul]
    exact ⟨poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _, poly_four_add _ _ _ _⟩

theorem iter_matDerivFun (m : Nat) (A : Mat2 (Poly K)) :
    iter matDerivFun m A =
      ⟨iter Poly.deriv m A.a11, iter Poly.deriv m A.a12,
       iter Poly.deriv m A.a21, iter Poly.deriv m A.a22⟩ := by
  induction m with
  | zero => cases A; rfl
  | succ k ih =>
    change matDerivFun (iter matDerivFun k A) = _
    rw [ih]; rfl

theorem iter_poly_deriv_zero {p : Poly K} {m n : Nat} (hmn : m ≤ n) (hm : iter Poly.deriv m p = Poly.zero) :
    iter Poly.deriv n p = Poly.zero := by
  induction n with
  | zero =>
    have h0 : m = 0 := by omega
    subst h0; exact hm
  | succ k ih =>
    by_cases hmk : m ≤ k
    · change Poly.deriv (iter Poly.deriv k p) = Poly.zero
      rw [ih hmk]
      apply Poly.ext; intro i; exact CharZeroField.mul_zero _
    · have hEq : m = k + 1 := by omega
      subst hEq; exact hm

theorem matDeriv_locally_nilpotent : IsLocallyNilpotent (K := K) (matDeriv (K := K)).toFun := by
  intro A
  rcases Poly.deriv_locally_nilpotent A.a11 with ⟨m11, hm11, h11⟩
  rcases Poly.deriv_locally_nilpotent A.a12 with ⟨m12, hm12, h12⟩
  rcases Poly.deriv_locally_nilpotent A.a21 with ⟨m21, hm21, h21⟩
  rcases Poly.deriv_locally_nilpotent A.a22 with ⟨m22, hm22, h22⟩
  let m := max (max m11 m12) (max m21 m22)
  refine ⟨m, by omega, ?_⟩
  change iter matDerivFun m A = zero
  rw [iter_matDerivFun]
  have e11 := iter_poly_deriv_zero (n := m) (by omega) h11
  have e12 := iter_poly_deriv_zero (n := m) (by omega) h12
  have e21 := iter_poly_deriv_zero (n := m) (by omega) h21
  have e22 := iter_poly_deriv_zero (n := m) (by omega) h22
  simp [zero, e11, e12, e21, e22]

/-- Entrywise E-derivation δ = I - φ (where φ(f(x)) = f(x+1)) on M_2(K[x]). -/
noncomputable def matEDerivFun (A : Mat2 (Poly K)) : Mat2 (Poly K) :=
  ⟨Poly.polyDelta A.a11, Poly.polyDelta A.a12, Poly.polyDelta A.a21, Poly.polyDelta A.a22⟩

private theorem poly_sub_add_distrib (a b c d : Poly K) :
    Poly.add (Poly.sub a b) (Poly.sub c d) = Poly.sub (Poly.add a c) (Poly.add b d) := by
  unfold Poly.sub
  apply Poly.ext; intro n
  change CharZeroField.add (CharZeroField.add (a.coeff n) (CharZeroField.neg (b.coeff n)))
      (CharZeroField.add (c.coeff n) (CharZeroField.neg (d.coeff n))) =
    CharZeroField.add (CharZeroField.add (a.coeff n) (c.coeff n))
      (CharZeroField.neg (CharZeroField.add (b.coeff n) (d.coeff n)))
  rw [CharZeroField.neg_add]
  have h := poly_four_add a (Poly.neg b) c (Poly.neg d)
  exact congrArg (fun p => p.coeff n) h

noncomputable def matEDeriv : KEDerivation K (Mat2 (Poly K)) where
  toFun := matEDerivFun
  map_add := fun A B => by
    cases A; cases B; simp [matEDerivFun, KAlgebra.add, add, Poly.polyDelta_add]
  map_smul := fun c A => by
    cases A; simp [matEDerivFun, KAlgebra.smul, smul, Poly.polyDelta_smul]
  prod_rule := fun A B => by
    cases A; cases B
    simp only [matEDerivFun, algSub, KAlgebra.mul, KAlgebra.add, KAlgebra.neg, mul, add, neg,
               Mat2.mk.injEq, Poly.polyDelta_add, Poly.polyDelta_prod_rule]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [poly_sub_add_distrib]
      unfold Poly.sub
      congr 1
      exact poly_four_add _ _ _ _

theorem iter_matEDerivFun (m : Nat) (A : Mat2 (Poly K)) :
    iter matEDerivFun m A =
      ⟨iter Poly.polyDelta m A.a11, iter Poly.polyDelta m A.a12,
       iter Poly.polyDelta m A.a21, iter Poly.polyDelta m A.a22⟩ := by
  induction m with
  | zero => cases A; rfl
  | succ k ih =>
    change matEDerivFun (iter matEDerivFun k A) = _
    rw [ih]; rfl

theorem polyDelta_zero : Poly.polyDelta (K := K) Poly.zero = Poly.zero := by
  unfold Poly.polyDelta Poly.sub
  rw [Poly.shift_eq_shiftBound Poly.zero 0 (fun _ _ => rfl)]
  unfold Poly.shiftBound Poly.sumPoly
  exact Poly.add_right_neg Poly.zero

theorem iter_polyDelta_zero {p : Poly K} {m n : Nat} (hmn : m ≤ n) (hm : iter Poly.polyDelta m p = Poly.zero) :
    iter Poly.polyDelta n p = Poly.zero := by
  induction n with
  | zero =>
    have h0 : m = 0 := by omega
    subst h0; exact hm
  | succ k ih =>
    by_cases hmk : m ≤ k
    · change Poly.polyDelta (iter Poly.polyDelta k p) = Poly.zero
      rw [ih hmk, polyDelta_zero]
    · have hEq : m = k + 1 := by omega
      subst hEq; exact hm

theorem matEDeriv_locally_nilpotent : IsLocallyNilpotent (K := K) (matEDeriv (K := K)).toFun := by
  intro A
  rcases Poly.polyDelta_locally_nilpotent A.a11 with ⟨m11, hm11, h11⟩
  rcases Poly.polyDelta_locally_nilpotent A.a12 with ⟨m12, hm12, h12⟩
  rcases Poly.polyDelta_locally_nilpotent A.a21 with ⟨m21, hm21, h21⟩
  rcases Poly.polyDelta_locally_nilpotent A.a22 with ⟨m22, hm22, h22⟩
  let m := max (max m11 m12) (max m21 m22)
  refine ⟨m, by omega, ?_⟩
  change iter matEDerivFun m A = zero
  rw [iter_matEDerivFun]
  have e11 := iter_polyDelta_zero (n := m) (by omega) h11
  have e12 := iter_polyDelta_zero (n := m) (by omega) h12
  have e21 := iter_polyDelta_zero (n := m) (by omega) h21
  have e22 := iter_polyDelta_zero (n := m) (by omega) h22
  simp [zero, e11, e12, e21, e22]

/-! ### Counterexample Ideals, Idempotent `E11`, and Obstruction `B` -/

/-- Generator P = [[x, 1], [0, 0]] for the left ideal I_L = A · P. -/
def P : Mat2 (Poly K) := ⟨Poly.X, Poly.one, Poly.zero, Poly.zero⟩

/-- Generator P_T = [[x, 0], [1, 0]] for the right ideal I_R = P_T · A. -/
def PT : Mat2 (Poly K) := ⟨Poly.X, Poly.zero, Poly.one, Poly.zero⟩

/-- Idempotent E11 = [[1, 0], [0, 0]]. -/
def E11 : Mat2 (Poly K) := ⟨Poly.one, Poly.zero, Poly.zero, Poly.zero⟩

/-- Obstruction matrix B = [[x, 0], [0, 0]]. -/
def B : Mat2 (Poly K) := ⟨Poly.X, Poly.zero, Poly.zero, Poly.zero⟩

theorem E11_idempotent : IsIdempotent (K := K) (E11 (K := K)) := by
  change mul E11 E11 = E11
  simp [mul, E11, Poly.one_mul, Poly.zero_mul, Poly.add_zero]

theorem E11_pow (m : Nat) (hm : m ≥ 1) : algPow (K := K) (E11 (K := K)) m = E11 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change mul one E11 = E11
      exact KAlgebra.one_mul (K := K) E11
    | succ j =>
      change mul (algPow (K := K) E11 (j + 1)) E11 = E11
      rw [ih (by omega)]
      exact E11_idempotent

theorem B_mul_E11 : KAlgebra.mul (K := K) (B (K := K)) (E11 (K := K)) = B := by
  change mul B E11 = B
  simp [mul, B, E11, Poly.mul_one, Poly.mul_zero, Poly.add_zero]

theorem E11_mul_B : KAlgebra.mul (K := K) (E11 (K := K)) (B (K := K)) = B := by
  change mul E11 B = B
  simp [mul, B, E11, Poly.one_mul, Poly.mul_zero, Poly.zero_mul, Poly.add_zero]

/-- Principal left ideal I_L = A · P. -/
def leftIdealP : LeftIdeal K (Mat2 (Poly K)) where
  mem := fun X => ∃ R : Mat2 (Poly K), X = mul R P
  zero_mem := ⟨zero, by
    change zero = mul zero P
    simp [zero, mul, P, Poly.zero_mul, Poly.add_zero]⟩
  add_mem := fun {a b} ⟨R1, h1⟩ ⟨R2, h2⟩ => ⟨add R1 R2, by
    change add a b = mul (add R1 R2) P
    rw [h1, h2]; exact (KAlgebra.right_distrib (K := K) R1 R2 P).symm⟩
  smul_mem := fun c {a} ⟨R, hR⟩ => ⟨smul c R, by
    change smul c a = mul (smul c R) P
    rw [hR]; exact KAlgebra.smul_mul_assoc (K := K) c R P⟩
  mul_left_mem := fun S {a} ⟨R, hR⟩ => ⟨mul S R, by
    change mul S a = mul (mul S R) P
    rw [hR]; exact (KAlgebra.mul_assoc (K := K) S R P).symm⟩

/-- Principal right ideal I_R = P_T · A. -/
def rightIdealPT : RightIdeal K (Mat2 (Poly K)) where
  mem := fun X => ∃ R : Mat2 (Poly K), X = mul PT R
  zero_mem := ⟨zero, by
    change zero = mul PT zero
    simp [zero, mul, PT, Poly.mul_zero, Poly.add_zero]⟩
  add_mem := fun {a b} ⟨R1, h1⟩ ⟨R2, h2⟩ => ⟨add R1 R2, by
    change add a b = mul PT (add R1 R2)
    rw [h1, h2]; exact (KAlgebra.left_distrib (K := K) PT R1 R2).symm⟩
  smul_mem := fun c {a} ⟨R, hR⟩ => ⟨smul c R, by
    change smul c a = mul PT (smul c R)
    rw [hR]; exact KAlgebra.mul_smul_comm (K := K) c PT R⟩
  mul_right_mem := fun {a} S ⟨R, hR⟩ => ⟨mul R S, by
    change mul a S = mul PT (mul R S)
    rw [hR]; exact KAlgebra.mul_assoc (K := K) PT R S⟩

theorem P_mem_leftIdealP : (leftIdealP (K := K)).mem P :=
  ⟨one, (KAlgebra.one_mul (K := K) P).symm⟩

theorem poly_neg_zero : Poly.neg (K := K) Poly.zero = Poly.zero :=
  Poly.ext fun _ => CharZeroField.neg_zero

theorem negP_mem_leftIdealP : (leftIdealP (K := K)).mem (neg P) :=
  ⟨neg one, by
    change neg P = mul (neg one) P
    simp [neg, one, mul, P, Poly.neg_mul, Poly.one_mul, Poly.zero_mul, Poly.add_zero, poly_neg_zero]⟩

theorem PT_mem_rightIdealPT : (rightIdealPT (K := K)).mem PT :=
  ⟨one, (KAlgebra.mul_one (K := K) PT).symm⟩

theorem negPT_mem_rightIdealPT : (rightIdealPT (K := K)).mem (neg PT) :=
  ⟨neg one, by
    change neg PT = mul PT (neg one)
    simp [neg, one, mul, PT, Poly.mul_neg, Poly.mul_one, Poly.mul_zero, Poly.add_zero, poly_neg_zero]⟩

theorem matDeriv_P : (matDeriv (K := K)).toFun P = E11 := by
  change matDerivFun P = E11
  simp only [matDerivFun, P, E11, Mat2.mk.injEq, Poly.deriv_X, Poly.deriv_one]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> (apply Poly.ext; intro n; exact CharZeroField.mul_zero _)

theorem matDeriv_PT : (matDeriv (K := K)).toFun PT = E11 := by
  change matDerivFun PT = E11
  simp only [matDerivFun, PT, E11, Mat2.mk.injEq, Poly.deriv_X, Poly.deriv_one]
  refine ⟨trivial, ?_, trivial, ?_⟩ <;> (apply Poly.ext; intro n; exact CharZeroField.mul_zero _)

theorem polyDelta_neg (p : Poly K) : Poly.polyDelta (Poly.neg p) = Poly.neg (Poly.polyDelta p) := by
  have h0 : Poly.add (Poly.polyDelta p) (Poly.polyDelta (Poly.neg p)) = Poly.zero := by
    rw [← Poly.polyDelta_add, Poly.add_right_neg, polyDelta_zero]
  apply Poly.ext; intro n
  exact CharZeroField.neg_eq_of_add_eq_zero (congrArg (fun q => q.coeff n) h0)

theorem matEDeriv_negP : (matEDeriv (K := K)).toFun (neg P) = E11 := by
  change matEDerivFun (neg P) = E11
  simp only [matEDerivFun, neg, P, E11, Mat2.mk.injEq, polyDelta_neg, Poly.polyDelta_X,
             Poly.polyDelta_one, polyDelta_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Poly.ext; intro n; exact CharZeroField.neg_neg _
  · apply Poly.ext; intro n; exact CharZeroField.neg_zero
  · apply Poly.ext; intro n; exact CharZeroField.neg_zero
  · apply Poly.ext; intro n; exact CharZeroField.neg_zero

theorem matEDeriv_negPT : (matEDeriv (K := K)).toFun (neg PT) = E11 := by
  change matEDerivFun (neg PT) = E11
  simp only [matEDerivFun, neg, PT, E11, Mat2.mk.injEq, polyDelta_neg, Poly.polyDelta_X,
             Poly.polyDelta_one, polyDelta_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Poly.ext; intro n; exact CharZeroField.neg_neg _
  · apply Poly.ext; intro n; exact CharZeroField.neg_zero
  · apply Poly.ext; intro n; exact CharZeroField.neg_zero
  · apply Poly.ext; intro n; exact CharZeroField.neg_zero

theorem E11_in_D_IL : ImageOf (matDeriv (K := K)).toFun (leftIdealP (K := K)).mem E11 :=
  ⟨P, P_mem_leftIdealP, matDeriv_P⟩

theorem E11_in_D_IR : ImageOf (matDeriv (K := K)).toFun (rightIdealPT (K := K)).mem E11 :=
  ⟨PT, PT_mem_rightIdealPT, matDeriv_PT⟩

theorem E11_in_delta_IL : ImageOf (matEDeriv (K := K)).toFun (leftIdealP (K := K)).mem E11 :=
  ⟨neg P, negP_mem_leftIdealP, matEDeriv_negP⟩

theorem E11_in_delta_IR : ImageOf (matEDeriv (K := K)).toFun (rightIdealPT (K := K)).mem E11 :=
  ⟨neg PT, negPT_mem_rightIdealPT, matEDeriv_negPT⟩

/-! ### Non-Membership Proofs: B = [[x, 0], [0, 0]] ∉ D(I_L), δ(I_L), D(I_R), δ(I_R) -/

/-- Core polynomial obstruction for D: if a' = 0, then (a * x)' ≠ x. -/
theorem poly_deriv_obstruction {a : Poly K} (h1 : Poly.deriv (Poly.mul a Poly.X) = Poly.X)
    (h2 : Poly.deriv a = Poly.zero) : False := by
  have hmul : Poly.deriv (Poly.mul a Poly.X) = a := by
    rw [Poly.deriv_mul, h2, Poly.zero_mul, Poly.zero_add, Poly.deriv_X, Poly.mul_one]
  rw [hmul] at h1
  have h1c := Poly.coeff_eq_zero_of_deriv_eq_zero h2 1 (by omega)
  rw [h1] at h1c
  exact CharZeroField.one_ne_zero h1c

/-- Core polynomial obstruction for δ: if δ(a) = 0, then δ(a * x) ≠ x. -/
theorem poly_delta_obstruction {a : Poly K} (h1 : Poly.polyDelta (Poly.mul a Poly.X) = Poly.X)
    (h2 : Poly.polyDelta a = Poly.zero) : False := by
  have hmul : Poly.polyDelta (Poly.mul a Poly.X) = Poly.neg a := by
    rw [Poly.polyDelta_prod_rule, h2, Poly.zero_mul, Poly.zero_add, Poly.zero_mul]
    unfold Poly.sub
    rw [Poly.polyDelta_X, Poly.mul_neg, Poly.mul_one, poly_neg_zero, Poly.add_zero]
  rw [hmul] at h1
  have h1c := Poly.coeff_eq_zero_of_polyDelta_eq_zero h2 1 (by omega)
  have hcoeff := congrArg (fun p => p.coeff 1) h1
  change CharZeroField.neg (a.coeff 1) = CharZeroField.one at hcoeff
  rw [h1c, CharZeroField.neg_zero] at hcoeff
  exact CharZeroField.one_ne_zero hcoeff.symm

theorem B_not_in_D_IL : ¬ ImageOf (matDeriv (K := K)).toFun (leftIdealP (K := K)).mem B := by
  rintro ⟨M, ⟨R, rfl⟩, hD⟩
  have h11 : Poly.deriv (Poly.mul R.a11 Poly.X) = Poly.X := by
    have h := congrArg Mat2.a11 hD
    simpa [matDeriv, matDerivFun, mul, P, B, Poly.mul_zero, Poly.add_zero] using h
  have h12 : Poly.deriv R.a11 = Poly.zero := by
    have h := congrArg Mat2.a12 hD
    simpa [matDeriv, matDerivFun, mul, P, B, Poly.mul_one, Poly.mul_zero, Poly.add_zero] using h
  exact poly_deriv_obstruction h11 h12

theorem B_not_in_D_IR : ¬ ImageOf (matDeriv (K := K)).toFun (rightIdealPT (K := K)).mem B := by
  rintro ⟨M, ⟨R, rfl⟩, hD⟩
  have h11 : Poly.deriv (Poly.mul R.a11 Poly.X) = Poly.X := by
    have h := congrArg Mat2.a11 hD
    have h' : Poly.deriv (Poly.mul Poly.X R.a11) = Poly.X := by
      simpa [matDeriv, matDerivFun, mul, PT, B, Poly.zero_mul, Poly.add_zero] using h
    rwa [Poly.mul_comm] at h'
  have h21 : Poly.deriv R.a11 = Poly.zero := by
    have h := congrArg Mat2.a21 hD
    simpa [matDeriv, matDerivFun, mul, PT, B, Poly.one_mul, Poly.zero_mul, Poly.add_zero] using h
  exact poly_deriv_obstruction h11 h21

theorem B_not_in_delta_IL : ¬ ImageOf (matEDeriv (K := K)).toFun (leftIdealP (K := K)).mem B := by
  rintro ⟨M, ⟨R, rfl⟩, hD⟩
  have h11 : Poly.polyDelta (Poly.mul R.a11 Poly.X) = Poly.X := by
    have h := congrArg Mat2.a11 hD
    simpa [matEDeriv, matEDerivFun, mul, P, B, Poly.mul_zero, Poly.add_zero] using h
  have h12 : Poly.polyDelta R.a11 = Poly.zero := by
    have h := congrArg Mat2.a12 hD
    simpa [matEDeriv, matEDerivFun, mul, P, B, Poly.mul_one, Poly.mul_zero, Poly.add_zero] using h
  exact poly_delta_obstruction h11 h12

theorem B_not_in_delta_IR : ¬ ImageOf (matEDeriv (K := K)).toFun (rightIdealPT (K := K)).mem B := by
  rintro ⟨M, ⟨R, rfl⟩, hD⟩
  have h11 : Poly.polyDelta (Poly.mul R.a11 Poly.X) = Poly.X := by
    have h := congrArg Mat2.a11 hD
    have h' : Poly.polyDelta (Poly.mul Poly.X R.a11) = Poly.X := by
      simpa [matEDeriv, matEDerivFun, mul, PT, B, Poly.zero_mul, Poly.add_zero] using h
    rwa [Poly.mul_comm] at h'
  have h21 : Poly.polyDelta R.a11 = Poly.zero := by
    have h := congrArg Mat2.a21 hD
    simpa [matEDeriv, matEDerivFun, mul, PT, B, Poly.one_mul, Poly.zero_mul, Poly.add_zero] using h
  exact poly_delta_obstruction h11 h21

end Mat2Poly

/-! ## Section 5: Main Formal Disproofs (Instantiated Over Q) -/

open Mat2Poly

theorem disproof_Conjecture_1_7_PartB_LND_Left : ¬ Conjecture_1_7_PartB_LND_Left := by
  intro hConj
  have hSub := hConj Q (Mat2 (Poly Q)) matDeriv matDeriv_locally_nilpotent leftIdealP E11 E11_idempotent E11_in_D_IL
  have hB := hSub B
  rw [B_mul_E11] at hB
  exact B_not_in_D_IL hB

theorem disproof_Conjecture_1_7_PartB_LND_Right : ¬ Conjecture_1_7_PartB_LND_Right := by
  intro hConj
  have hSub := hConj Q (Mat2 (Poly Q)) matDeriv matDeriv_locally_nilpotent rightIdealPT E11 E11_idempotent E11_in_D_IR
  have hB := hSub B
  rw [E11_mul_B] at hB
  exact B_not_in_D_IR hB

theorem disproof_Conjecture_1_7_PartB_LNED_Left : ¬ Conjecture_1_7_PartB_LNED_Left := by
  intro hConj
  have hSub := hConj Q (Mat2 (Poly Q)) matEDeriv matEDeriv_locally_nilpotent leftIdealP E11 E11_idempotent E11_in_delta_IL
  have hB := hSub B
  rw [B_mul_E11] at hB
  exact B_not_in_delta_IL hB

theorem disproof_Conjecture_1_7_PartB_LNED_Right : ¬ Conjecture_1_7_PartB_LNED_Right := by
  intro hConj
  have hSub := hConj Q (Mat2 (Poly Q)) matEDeriv matEDeriv_locally_nilpotent rightIdealPT E11 E11_idempotent E11_in_delta_IR
  have hB := hSub B
  rw [E11_mul_B] at hB
  exact B_not_in_delta_IR hB

theorem disproof_Conjecture_1_6_LND_Left : ¬ Conjecture_1_6_LND_Left := by
  intro hConj
  have hMS := hConj Q (Mat2 (Poly Q)) matDeriv matDeriv_locally_nilpotent leftIdealP
  have hPow : ∀ m : Nat, m ≥ 1 → ImageOf (matDeriv (K := Q)).toFun (leftIdealP (K := Q)).mem (algPow (K := Q) E11 m) := by
    intro m hm; rw [E11_pow m hm]; exact E11_in_D_IL
  rcases hMS E11 B hPow with ⟨N, hN⟩
  have hB := hN (max N 1) (Nat.le_max_left N 1)
  rw [E11_pow (max N 1) (Nat.le_max_right N 1), B_mul_E11] at hB
  exact B_not_in_D_IL hB

theorem disproof_Conjecture_1_6_LND_Right : ¬ Conjecture_1_6_LND_Right := by
  intro hConj
  have hMS := hConj Q (Mat2 (Poly Q)) matDeriv matDeriv_locally_nilpotent rightIdealPT
  have hPow : ∀ m : Nat, m ≥ 1 → ImageOf (matDeriv (K := Q)).toFun (rightIdealPT (K := Q)).mem (algPow (K := Q) E11 m) := by
    intro m hm; rw [E11_pow m hm]; exact E11_in_D_IR
  rcases hMS E11 B hPow with ⟨N, hN⟩
  have hB := hN (max N 1) (Nat.le_max_left N 1)
  rw [E11_pow (max N 1) (Nat.le_max_right N 1), E11_mul_B] at hB
  exact B_not_in_D_IR hB

theorem disproof_Conjecture_1_6_LNED_Left : ¬ Conjecture_1_6_LNED_Left := by
  intro hConj
  have hMS := hConj Q (Mat2 (Poly Q)) matEDeriv matEDeriv_locally_nilpotent leftIdealP
  have hPow : ∀ m : Nat, m ≥ 1 → ImageOf (matEDeriv (K := Q)).toFun (leftIdealP (K := Q)).mem (algPow (K := Q) E11 m) := by
    intro m hm; rw [E11_pow m hm]; exact E11_in_delta_IL
  rcases hMS E11 B hPow with ⟨N, hN⟩
  have hB := hN (max N 1) (Nat.le_max_left N 1)
  rw [E11_pow (max N 1) (Nat.le_max_right N 1), B_mul_E11] at hB
  exact B_not_in_delta_IL hB

theorem disproof_Conjecture_1_6_LNED_Right : ¬ Conjecture_1_6_LNED_Right := by
  intro hConj
  have hMS := hConj Q (Mat2 (Poly Q)) matEDeriv matEDeriv_locally_nilpotent rightIdealPT
  have hPow : ∀ m : Nat, m ≥ 1 → ImageOf (matEDeriv (K := Q)).toFun (rightIdealPT (K := Q)).mem (algPow (K := Q) E11 m) := by
    intro m hm; rw [E11_pow m hm]; exact E11_in_delta_IR
  rcases hMS E11 B hPow with ⟨N, hN⟩
  have hB := hN (max N 1) (Nat.le_max_left N 1)
  rw [E11_pow (max N 1) (Nat.le_max_right N 1), E11_mul_B] at hB
  exact B_not_in_delta_IR hB

#print axioms disproof_Conjecture_1_7_PartB_LND_Left
#print axioms disproof_Conjecture_1_7_PartB_LND_Right
#print axioms disproof_Conjecture_1_7_PartB_LNED_Left
#print axioms disproof_Conjecture_1_7_PartB_LNED_Right
#print axioms disproof_Conjecture_1_6_LND_Left
#print axioms disproof_Conjecture_1_6_LND_Right
#print axioms disproof_Conjecture_1_6_LNED_Left
#print axioms disproof_Conjecture_1_6_LNED_Right

end ZhaoDisproof

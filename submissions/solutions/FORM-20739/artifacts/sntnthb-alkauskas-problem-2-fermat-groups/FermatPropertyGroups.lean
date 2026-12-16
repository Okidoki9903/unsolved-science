/-!
# Complete Resolution of Problem 2 (Section 1) of arXiv:1609.09842

Target: Giedrius Alkauskas,
"Algebraic functions with Fermat property, eigenvalues of transfer operator
and Riemann zeros, and other open problems" (arXiv:1609.09842, Sept 2016),
Section 1, Problem 2.

Main Results Proved Completely from First Principles (Init-only Lean 4):
1. `alg_quotient_iso_directSumQ`:
     `F_alg / (D + Z[x] + P) ≅ ⨁_{n ∈ N} Q`.
2. `rat_quotient_iso_directSumQ`:
     `P_empty = F_rat / (D_rat + Z[x] + P_rat) ≅ ⨁_{n ∈ N} Q`.
3. `A_empty_has_torsion_of_every_order`:
     In contrast, `A_empty = F_rat / (D_rat + Z[x])` is not torsion-free:
     for every `m ≥ 1`, `T_m(x) = x / (1 - x)^{m+1} ∈ F_rat` has exact order `m` in `A_empty`.
-/

namespace FermatPropertyGroups

/-! ## Section 1: Exact Rational Numbers `Q` via `Quotient` -/

structure QPre where
  num : Int
  denPred : Nat

def QPre.den (a : QPre) : Int := (a.denPred : Int) + 1

theorem QPre.den_pos (a : QPre) : 0 < a.den := by
  unfold QPre.den; omega

theorem QPre.den_ne_zero (a : QPre) : a.den ≠ 0 := by
  have := a.den_pos; omega

def QRel (a b : QPre) : Prop := a.num * b.den = b.num * a.den

theorem QRel.refl (a : QPre) : QRel a a := rfl

theorem QRel.symm {a b : QPre} (h : QRel a b) : QRel b a := Eq.symm h

theorem QRel.trans {a b c : QPre} (h1 : QRel a b) (h2 : QRel b c) : QRel a c := by
  unfold QRel at *
  have hb : b.den ≠ 0 := b.den_ne_zero
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h

instance qSetoid : Setoid QPre where
  r := QRel
  iseqv := ⟨QRel.refl, QRel.symm, QRel.trans⟩

def Q : Type := Quotient qSetoid

def Q.mk (n : Int) (dPred : Nat) : Q := Quotient.mk qSetoid ⟨n, dPred⟩

def Q.ofInt (n : Int) : Q := Q.mk n 0

def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

def QPre.add (a b : QPre) : QPre :=
  ⟨a.num * b.den + b.num * a.den, (a.denPred + 1) * (b.denPred + 1) - 1⟩

theorem QPre.add_den (a b : QPre) : (QPre.add a b).den = a.den * b.den := by
  unfold QPre.add QPre.den
  simp only
  have h1 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : (((a.denPred + 1) * (b.denPred + 1) - 1 : Nat) : Int) + 1
          = (((a.denPred + 1) * (b.denPred + 1) : Nat) : Int) := by omega
  rw [h2, Int.natCast_mul, Int.natCast_add, Int.natCast_add]
  rfl

def QPre.neg (a : QPre) : QPre := ⟨-a.num, a.denPred⟩

def QPre.mul (a b : QPre) : QPre :=
  ⟨a.num * b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩

theorem QPre.mul_den (a b : QPre) : (QPre.mul a b).den = a.den * b.den := by
  unfold QPre.mul QPre.den
  simp only
  have h1 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : (((a.denPred + 1) * (b.denPred + 1) - 1 : Nat) : Int) + 1
          = (((a.denPred + 1) * (b.denPred + 1) : Nat) : Int) := by omega
  rw [h2, Int.natCast_mul, Int.natCast_add, Int.natCast_add]
  rfl

def QPre.inv (a : QPre) : QPre :=
  if a.num > 0 then ⟨a.den, a.num.toNat - 1⟩
  else if a.num < 0 then ⟨-a.den, (-a.num).toNat - 1⟩
  else ⟨0, 0⟩

theorem QPre.add_resp {a a' b b' : QPre} (ha : QRel a a') (hb : QRel b b') :
    QRel (QPre.add a b) (QPre.add a' b') := by
  unfold QRel at *
  rw [QPre.add_den, QPre.add_den]
  simp only [QPre.add]
  grind

theorem QPre.neg_resp {a a' : QPre} (ha : QRel a a') : QRel (QPre.neg a) (QPre.neg a') := by
  unfold QRel QPre.neg QPre.den at *
  simp only [Int.neg_mul]
  exact congrArg (- ·) ha

theorem QPre.mul_resp {a a' b b' : QPre} (ha : QRel a a') (hb : QRel b b') :
    QRel (QPre.mul a b) (QPre.mul a' b') := by
  unfold QRel at *
  rw [QPre.mul_den, QPre.mul_den]
  simp only [QPre.mul]
  grind

theorem QPre.inv_resp {a a' : QPre} (ha : QRel a a') : QRel (QPre.inv a) (QPre.inv a') := by
  unfold QRel at *
  have hda : 0 < a.den := a.den_pos
  have hda' : 0 < a'.den := a'.den_pos
  unfold QPre.inv QPre.den
  by_cases h1 : a.num > 0
  · have h1' : a'.num > 0 := by
      have : 0 < a.num * a'.den := Int.mul_pos h1 hda'
      rw [ha] at this
      exact Classical.byContradiction fun hle => by
        have hle' : a'.num ≤ 0 := by omega
        have : a'.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega)
        omega
    simp only [h1, h1', ↓reduceIte]
    have e1 : ((a.num.toNat - 1 : Nat) : Int) + 1 = a.num := by omega
    have e2 : ((a'.num.toNat - 1 : Nat) : Int) + 1 = a'.num := by omega
    rw [e1, e2]
    unfold QPre.den at ha
    grind
  · by_cases h2 : a.num < 0
    · have h1' : ¬ (a'.num > 0) := by
        intro hp
        have : 0 < a'.num * a.den := Int.mul_pos hp hda
        rw [← ha] at this
        have : a.num * a'.den < 0 := Int.mul_neg_of_neg_of_pos h2 hda'
        omega
      have h2' : a'.num < 0 := by
        have : a.num * a'.den < 0 := Int.mul_neg_of_neg_of_pos h2 hda'
        rw [ha] at this
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ a'.num := by omega
          have : 0 ≤ a'.num * a.den := Int.mul_nonneg hge' (by omega)
          omega
      simp only [h1, h1', h2, h2', ↓reduceIte]
      have e1 : (((-a.num).toNat - 1 : Nat) : Int) + 1 = -a.num := by omega
      have e2 : (((-a'.num).toNat - 1 : Nat) : Int) + 1 = -a'.num := by omega
      rw [e1, e2]
      unfold QPre.den at ha
      grind
    · have ha0 : a.num = 0 := by omega
      have ha'0 : a'.num = 0 := by
        rw [ha0, Int.zero_mul] at ha
        cases Int.mul_eq_zero.mp ha.symm with
        | inl h => exact h
        | inr h => exact absurd h a.den_ne_zero
      have h1' : ¬ (a'.num > 0) := by omega
      have h2' : ¬ (a'.num < 0) := by omega
      simp only [h1, h1', h2, h2', ↓reduceIte]

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (QPre.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPre.add_resp ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (QPre.neg a))
    (fun _ _ h => Quotient.sound (QPre.neg_resp h))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (QPre.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPre.mul_resp ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (QPre.inv a))
    (fun _ _ h => Quotient.sound (QPre.inv_resp h))

instance : Zero Q := ⟨Q.ofInt 0⟩
instance : One Q := ⟨Q.ofInt 1⟩
instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => Q.add a (Q.neg b)⟩
instance : Mul Q := ⟨Q.mul⟩

/-! ## Section 2: Abstract Field Typeclass and `Field Q` -/

class Field (F : Type) extends Zero F, One F, Add F, Neg F, Sub F, Mul F where
  inv : F → F
  add_comm : ∀ a b : F, a + b = b + a
  add_assoc : ∀ a b c : F, a + b + c = a + (b + c)
  zero_add : ∀ a : F, 0 + a = a
  add_neg : ∀ a : F, a + (-a) = 0
  sub_eq : ∀ a b : F, a - b = a + (-b)
  mul_comm : ∀ a b : F, a * b = b * a
  mul_assoc : ∀ a b c : F, a * b * c = a * (b * c)
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv : ∀ a : F, a ≠ 0 → a * inv a = 1
  inv_zero : inv 0 = 0

namespace Field

variable {F : Type} [Field F]

theorem add_zero (a : F) : a + 0 = a := by rw [add_comm, zero_add]
theorem neg_add (a : F) : (-a) + a = 0 := by rw [add_comm, add_neg]
theorem mul_one (a : F) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have := congrArg ((-a) + ·) h
  simpa only [← add_assoc, neg_add, zero_add] using this

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : -a = b := by
  have : a + (-a) = a + b := by rw [add_neg, h]
  exact add_left_cancel this

theorem neg_zero : -(0 : F) = 0 := neg_eq_of_add_eq_zero (add_zero 0)
theorem neg_neg (a : F) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add a)
theorem neg_add_rev (a b : F) : -(a + b) = -a + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg, add_zero, add_neg]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : F) : a - a = 0 := by rw [sub_eq, add_neg]
theorem sub_zero (a : F) : a - 0 = a := by rw [sub_eq, neg_zero, add_zero]
theorem zero_sub (a : F) : 0 - a = -a := by rw [sub_eq, zero_add]
theorem sub_eq_zero {a b : F} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    rw [sub_eq, add_assoc, neg_add, add_zero, zero_add] at this
    exact this
  · intro h; rw [h, sub_self]

theorem inv_mul {a : F} (ha : a ≠ 0) : inv a * a = 1 := by rw [mul_comm, mul_inv a ha]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have := congrArg (inv a * ·) h
    rw [← mul_assoc, inv_mul ha, one_mul, mul_zero] at this
    exact this

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero h with rfl | rfl <;> contradiction

theorem inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have := mul_inv a ha
  rw [h, mul_zero] at this
  exact zero_ne_one this

def ofNat (n : Nat) : F :=
  match n with
  | 0 => 0
  | n + 1 => ofNat n + 1

def ofInt (n : Int) : F :=
  match n with
  | Int.ofNat k => ofNat k
  | Int.negSucc k => -(ofNat (k + 1))

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : F) = ofNat m + ofNat n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [ofNat, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : F) = ofNat m * ofNat n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat, left_distrib, mul_one]

def pow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => pow a n * a

theorem pow_zero (a : F) : pow a 0 = 1 := rfl
theorem pow_succ (a : F) (n : Nat) : pow a (n + 1) = pow a n * a := rfl
theorem pow_add (a : F) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul_comm (a b : F) (n : Nat) : pow (a * b) n = pow a n * pow b n := by
  induction n with
  | zero => simp [pow, one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc (pow b n), mul_comm (pow b n) a, mul_assoc]

end Field

instance : Field Q where
  inv := Q.inv
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.add_den, QPre.add_den]; simp only [QPre.add]; grind
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show QRel _ _
    unfold QRel
    have hnum : ∀ u v : QPre, (QPre.add u v).num = u.num * v.den + v.num * u.den := fun _ _ => rfl
    simp only [QPre.add_den, hnum]; grind
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.add_den]; simp only [QPre.add, QPre.den]; grind
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.add_den]; simp only [QPre.add, QPre.neg, QPre.den]; grind
  sub_eq _ _ := rfl
  mul_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.mul_den, QPre.mul_den]; simp only [QPre.mul]; grind
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.mul_den, QPre.mul_den, QPre.mul_den, QPre.mul_den]
    simp only [QPre.mul]; grind
  one_mul a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.mul_den]; simp only [QPre.mul, QPre.den]; grind
  left_distrib a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show QRel _ _
    unfold QRel
    have han : ∀ u v : QPre, (QPre.add u v).num = u.num * v.den + v.num * u.den := fun _ _ => rfl
    have hmn : ∀ u v : QPre, (QPre.mul u v).num = u.num * v.num := fun _ _ => rfl
    simp only [QPre.mul_den, QPre.add_den, han, hmn]; grind
  zero_ne_one := by
    intro h
    have hr : QRel ⟨0, 0⟩ ⟨1, 0⟩ := Quotient.exact h
    unfold QRel QPre.den at hr
    grind
  mul_inv a := by
    induction a using Quotient.ind with | _ x =>
    intro hx
    have hxn : x.num ≠ 0 := by
      intro h0
      apply hx; apply Quotient.sound; show QRel _ _; unfold QRel QPre.den; simp [h0]
    apply Quotient.sound; show QRel _ _
    unfold QRel; rw [QPre.mul_den]
    simp only [QPre.mul, QPre.inv, QPre.den]
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceIte]
      have e : ((x.num.toNat - 1 : Nat) : Int) + 1 = x.num := by omega
      rw [e]; grind
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceIte]
      have e : (((-x.num).toNat - 1 : Nat) : Int) + 1 = -x.num := by omega
      rw [e]; grind
  inv_zero := by
    apply Quotient.sound; show QRel _ _; unfold QRel QPre.inv QPre.den; simp

theorem Q.ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
  apply Quotient.sound; show QRel _ _
  unfold QRel; rw [QPre.add_den]; simp only [QPre.add, QPre.den]; grind

theorem Q.ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound; show QRel _ _
  unfold QRel; rw [QPre.mul_den]; simp only [QPre.mul, QPre.den]; grind

theorem Q.ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := by
  apply Quotient.sound; show QRel _ _
  unfold QRel QPre.neg QPre.den; simp

theorem Q.ofInt_inj {a b : Int} (h : Q.ofInt a = Q.ofInt b) : a = b := by
  have hr : QRel ⟨a, 0⟩ ⟨b, 0⟩ := Quotient.exact h
  unfold QRel QPre.den at hr; grind

theorem Q.ofNat_eq_fieldOfNat (n : Nat) : Q.ofNat n = (Field.ofNat n : Q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Q.ofNat Field.ofNat
    rw [← ih]
    change Q.ofInt ((n : Int) + 1) = Q.ofInt n + Q.ofInt 1
    exact Q.ofInt_add n 1

theorem Q.ofNat_ne_zero {n : Nat} (hn : n ≠ 0) : (Field.ofNat n : Q) ≠ 0 := by
  rw [← Q.ofNat_eq_fieldOfNat]
  intro h
  have := Q.ofInt_inj h
  omega

/-! ## Section 3: Finite Sums and Universal Linear Dependence over Any Field -/

def finSum {A : Type} [Zero A] [Add A] : (n : Nat) → (Nat → A) → A
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

class AbGroup (A : Type) extends Zero A, Add A, Neg A, Sub A where
  add_comm : ∀ a b : A, a + b = b + a
  add_assoc : ∀ a b c : A, a + b + c = a + (b + c)
  zero_add : ∀ a : A, 0 + a = a
  add_neg : ∀ a : A, a + (-a) = 0
  sub_eq : ∀ a b : A, a - b = a + (-b)

namespace AbGroup

variable {A : Type} [AbGroup A]

theorem add_zero (a : A) : a + 0 = a := by rw [add_comm, zero_add]
theorem neg_add (a : A) : (-a) + a = 0 := by rw [add_comm, add_neg]
theorem add_left_cancel {a b c : A} (h : a + b = a + c) : b = c := by
  have := congrArg ((-a) + ·) h
  simpa only [← add_assoc, neg_add, zero_add] using this
theorem neg_eq_of_add_eq_zero {a b : A} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a); rw [add_neg, h]
theorem neg_zero : -(0 : A) = 0 := neg_eq_of_add_eq_zero (add_zero 0)
theorem neg_neg (a : A) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add a)
theorem neg_add_rev (a b : A) : -(a + b) = -a + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg, add_zero, add_neg]
theorem sub_self (a : A) : a - a = 0 := by rw [sub_eq, add_neg]
theorem sub_eq_zero {a b : A} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    rw [sub_eq, add_assoc, neg_add, add_zero, zero_add] at this
    exact this
  · intro h; rw [h, sub_self]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : A)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Nat → A} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_add (n : Nat) (f g : Nat → A) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [add_assoc (finSum n f), ← add_assoc (finSum n g) (f n),
        add_comm (finSum n g) (f n), add_assoc (f n) (finSum n g),
        ← add_assoc (finSum n f) (f n)]

theorem finSum_neg (n : Nat) (f : Nat → A) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ n ih => simp only [finSum, ih, neg_add_rev]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → A) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

theorem finSum_single {n k : Nat} (hk : k < n) (f : Nat → A)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) :
    finSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [finSum]
    by_cases hkn : k = n
    · subst hkn
      have hz : finSum k f = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega))]
        exact finSum_zero k
      rw [hz, zero_add]
    · have hkn' : k < n := by omega
      rw [ih hkn' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 n (Nat.lt_succ_self n) (Ne.symm hkn), add_zero]

end AbGroup

class VecSpace (F : Type) [Field F] (V : Type) extends AbGroup V where
  smul : F → V → V
  smul_add : ∀ (c : F) (u v : V), smul c (u + v) = smul c u + smul c v
  add_smul : ∀ (a b : F) (v : V), smul (a + b) v = smul a v + smul b v
  mul_smul : ∀ (a b : F) (v : V), smul (a * b) v = smul a (smul b v)
  one_smul : ∀ v : V, smul 1 v = v

namespace VecSpace

variable {F : Type} [Field F] {V : Type} [VecSpace F V]

theorem zero_smul (v : V) : smul (0 : F) v = 0 := by
  have h : smul (0 : F) v + smul (0 : F) v = smul (0 : F) v + 0 := by
    rw [← add_smul, Field.zero_add, AbGroup.add_zero]
  exact AbGroup.add_left_cancel h

theorem smul_zero (c : F) : smul c (0 : V) = 0 := by
  have h : smul c (0 : V) + smul c (0 : V) = smul c (0 : V) + 0 := by
    rw [← smul_add, AbGroup.add_zero, AbGroup.add_zero]
  exact AbGroup.add_left_cancel h

theorem neg_smul (c : F) (v : V) : smul (-c) v = -(smul c v) := by
  symm; apply AbGroup.neg_eq_of_add_eq_zero
  rw [← add_smul, Field.add_neg, zero_smul]

theorem smul_neg (c : F) (v : V) : smul c (-v) = -(smul c v) := by
  symm; apply AbGroup.neg_eq_of_add_eq_zero
  rw [← smul_add, AbGroup.add_neg, smul_zero]

theorem smul_finSum (c : F) (n : Nat) (f : Nat → V) :
    smul c (finSum n f) = finSum n (fun i => smul c (f i)) := by
  induction n with
  | zero => simp only [finSum, smul_zero]
  | succ n ih => simp only [finSum, smul_add, ih]

/-- Universal linear dependence lemma: `n + 1` vectors in the `F`-span of `n` vectors
    are `F`-linearly dependent. -/
theorem lin_dep (n : Nat) :
    ∀ (w : Nat → V) (v : Nat → V),
      (∀ i, i < n + 1 → ∃ a : Nat → F, v i = finSum n (fun j => smul (a j) (w j))) →
      ∃ c : Nat → F, (∃ i, i < n + 1 ∧ c i ≠ 0) ∧
        finSum (n + 1) (fun i => smul (c i) (v i)) = 0 := by
  induction n with
  | zero =>
    intro w v hv
    obtain ⟨a, ha⟩ := hv 0 (Nat.lt_succ_self 0)
    refine ⟨fun _ => 1, ⟨0, Nat.lt_succ_self 0, Ne.symm Field.zero_ne_one⟩, ?_⟩
    simp only [finSum, AbGroup.zero_add, one_smul]
    exact ha
  | succ n ih =>
    intro w v hv
    have hcoeff : ∀ i, i < n + 2 →
        ∃ a : Nat → F, v i = finSum n (fun j => smul (a j) (w j)) + smul (a n) (w n) :=
      fun i hi => hv i hi
    -- Use Classical.choose to extract the matrix of coefficients a_i j
    let a : Nat → Nat → F := fun i =>
      if hi : i < n + 2 then Classical.choose (hcoeff i hi) else fun _ => 0
    have ha : ∀ i, i < n + 2 →
        v i = finSum n (fun j => smul (a i j) (w j)) + smul (a i n) (w n) := by
      intro i hi
      simp only [a, hi, ↓reduceDIte]
      exact Classical.choose_spec (hcoeff i hi)
    by_cases hall0 : ∀ i, i < n + 2 → a i n = 0
    · -- All last coordinates vanish: first n + 1 vectors lie in span of w_0..w_{n-1}
      have hv' : ∀ i, i < n + 1 → ∃ b : Nat → F, v i = finSum n (fun j => smul (b j) (w j)) := by
        intro i hi
        refine ⟨a i, ?_⟩
        rw [ha i (Nat.lt_succ_of_lt hi), hall0 i (Nat.lt_succ_of_lt hi), zero_smul, AbGroup.add_zero]
      obtain ⟨c, ⟨i0, hi0, hc0⟩, hsum⟩ := ih w v hv'
      refine ⟨fun i => if i < n + 1 then c i else 0,
              ⟨i0, Nat.lt_succ_of_lt hi0, by simp [hi0, hc0]⟩, ?_⟩
      show finSum (n + 1) (fun i => smul (if i < n + 1 then c i else 0) (v i)) +
           smul (if n + 1 < n + 1 then c (n + 1) else 0) (v (n + 1)) = 0
      simp only [Nat.lt_irrefl, ↓reduceIte, zero_smul, AbGroup.add_zero]
      rw [AbGroup.finSum_congr (g := fun i => smul (c i) (v i)) (fun i hi => by simp [hi])]
      exact hsum
    · -- Pick pivot p < n + 2 with a p n ≠ 0
      have hex : ∃ p, p < n + 2 ∧ a p n ≠ 0 := by
        exact Classical.byContradiction fun hne => hall0 fun i hi =>
          Classical.byContradiction fun h0 => hne ⟨i, hi, h0⟩
      obtain ⟨p, hp, hap⟩ := hex
      -- Define eliminated vectors u_k (k < n + 1) by skipping index p
      let idx : Nat → Nat := fun k => if k < p then k else k + 1
      have hidx_lt : ∀ k, k < n + 1 → idx k < n + 2 := by
        intro k hk; simp only [idx]; split <;> omega
      have hidx_ne : ∀ k, k < n + 1 → idx k ≠ p := by
        intro k hk; simp only [idx]; split <;> omega
      let lam : Nat → F := fun k => -(a (idx k) n * Field.inv (a p n))
      let u : Nat → V := fun k => v (idx k) + smul (lam k) (v p)
      have hu : ∀ k, k < n + 1 → ∃ b : Nat → F, u k = finSum n (fun j => smul (b j) (w j)) := by
        intro k hk
        refine ⟨fun j => a (idx k) j + lam k * a p j, ?_⟩
        show v (idx k) + smul (lam k) (v p) = _
        rw [ha (idx k) (hidx_lt k hk), ha p hp, smul_add, smul_finSum, ← mul_smul]
        have hcancel : smul (a (idx k) n) (w n) + smul (lam k * a p n) (w n) = 0 := by
          rw [← add_smul]
          have : a (idx k) n + lam k * a p n = 0 := by
            simp only [lam, Field.neg_mul, Field.mul_assoc, Field.inv_mul hap, Field.mul_one,
                       Field.add_neg]
          rw [this, zero_smul]
        rw [AbGroup.add_assoc (finSum n _), ← AbGroup.add_assoc (smul (a (idx k) n) (w n)),
            AbGroup.add_comm (smul (a (idx k) n) (w n)) (finSum n _),
            AbGroup.add_assoc (finSum n _), hcancel, AbGroup.add_zero,
            ← AbGroup.finSum_add]
        apply AbGroup.finSum_congr
        intro j _
        rw [add_smul, mul_smul]
      obtain ⟨d, ⟨k0, hk0, hd0⟩, hsum⟩ := ih w u hu
      -- Reconstruct coefficients c on Fin (n + 2)
      let c : Nat → F := fun i =>
        if i < p then d i
        else if i = p then finSum (n + 1) (fun k => d k * lam k)
        else d (i - 1)
      have hc_idx : ∀ k, k < n + 1 → c (idx k) = d k := by
        intro k hk
        simp only [c, idx]
        by_cases hkp : k < p
        · simp [hkp]
        · have h1 : ¬ (k + 1 < p) := by omega
          have h2 : k + 1 ≠ p := by omega
          simp [hkp, h1, h2]
      have hcp : c p = finSum (n + 1) (fun k => d k * lam k) := by
        simp [c]
      refine ⟨c, ⟨idx k0, hidx_lt k0 hk0, by rw [hc_idx k0 hk0]; exact hd0⟩, ?_⟩
      -- Show finSum (n + 2) (fun i => smul (c i) (v i)) = finSum (n + 1) (fun k => smul (d k) (u k))
      have hsplit : finSum (n + 2) (fun i => smul (c i) (v i))
          = finSum (n + 1) (fun k => smul (d k) (v (idx k))) + smul (c p) (v p) := by
        -- Prove generally by splitting at p: sum_{i<n+2} g i = sum_{k<n+1} g (idx k) + g p
        have hperm : ∀ (m : Nat) (g : Nat → V), p ≤ m →
            finSum (m + 1) g = finSum m (fun k => g (if k < p then k else k + 1)) + g p := by
          intro m g
          induction m with
          | zero =>
            intro hpm
            have hp0 : p = 0 := by omega
            subst hp0
            simp only [finSum, AbGroup.zero_add]
          | succ m ihm =>
            intro hpm
            by_cases hpe : p = m + 1
            · subst hpe
              show finSum (m + 1) g + g (m + 1) =
                   finSum (m + 1) (fun k => g (if k < m + 1 then k else k + 1)) + g (m + 1)
              congr 1
              apply AbGroup.finSum_congr
              intro k hk
              simp [hk]
            · have hpm' : p ≤ m := by omega
              have hnot : ¬ (m < p) := by omega
              show finSum (m + 1) g + g (m + 1) =
                   finSum m (fun k => g (if k < p then k else k + 1)) +
                   g (if m < p then m else m + 1) + g p
              rw [ihm hpm']
              simp only [hnot, ↓reduceIte]
              rw [AbGroup.add_assoc, AbGroup.add_comm (g p) (g (m + 1)), ← AbGroup.add_assoc]
        have h1 := hperm (n + 1) (fun i => smul (c i) (v i)) (by omega)
        rw [h1]
        congr 1
        apply AbGroup.finSum_congr
        intro k hk
        show smul (c (idx k)) (v (idx k)) = smul (d k) (v (idx k))
        rw [hc_idx k hk]
      rw [hsplit, hcp]
      have hvp : smul (finSum (n + 1) (fun k => d k * lam k)) (v p)
          = finSum (n + 1) (fun k => smul (d k) (smul (lam k) (v p))) := by
        have hgen : ∀ m (f : Nat → F),
            smul (finSum m f) (v p) = finSum m (fun k => smul (f k) (v p)) := by
          intro m f
          induction m with
          | zero => simp only [finSum, zero_smul]
          | succ m ihm => simp only [finSum, add_smul, ihm]
        rw [hgen]
        apply AbGroup.finSum_congr
        intro k _
        exact mul_smul (d k) (lam k) (v p)
      rw [hvp, ← AbGroup.finSum_add]
      have heq : finSum (n + 1) (fun k => smul (d k) (v (idx k)) + smul (d k) (smul (lam k) (v p)))
          = finSum (n + 1) (fun k => smul (d k) (u k)) := by
        apply AbGroup.finSum_congr
        intro k _
        rw [← smul_add]
      rw [heq]
      exact hsum

end VecSpace

/-! ## Section 4: Formal Power Series `FPS F`, Polynomials `Poly F`, and Localization -/

def FPS (F : Type) : Type := Nat → F

namespace FPS

variable {F : Type} [Field F]

def zero : FPS F := fun _ => 0
def one : FPS F := fun n => if n = 0 then 1 else 0
def X : FPS F := fun n => if n = 1 then 1 else 0
def const (c : F) : FPS F := fun n => if n = 0 then c else 0
def add (f g : FPS F) : FPS F := fun n => f n + g n
def neg (f : FPS F) : FPS F := fun n => -(f n)
def sub (f g : FPS F) : FPS F := fun n => f n - g n
def smul (c : F) (f : FPS F) : FPS F := fun n => c * f n
def mul (f g : FPS F) : FPS F := fun n => finSum (n + 1) (fun i => f i * g (n - i))
def xDeriv (f : FPS F) : FPS F := fun n => Field.ofNat n * f n

instance : Zero (FPS F) := ⟨FPS.zero⟩
instance : One (FPS F) := ⟨FPS.one⟩
instance : Add (FPS F) := ⟨FPS.add⟩
instance : Neg (FPS F) := ⟨FPS.neg⟩
instance : Sub (FPS F) := ⟨FPS.sub⟩
instance : Mul (FPS F) := ⟨FPS.mul⟩

instance : AbGroup F where
  add_comm := Field.add_comm
  add_assoc := Field.add_assoc
  zero_add := Field.zero_add
  add_neg := Field.add_neg
  sub_eq := Field.sub_eq

instance : AbGroup (FPS F) where
  add_comm f g := funext fun n => Field.add_comm (f n) (g n)
  add_assoc f g h := funext fun n => Field.add_assoc (f n) (g n) (h n)
  zero_add f := funext fun n => Field.zero_add (f n)
  add_neg f := funext fun n => Field.add_neg (f n)
  sub_eq f g := funext fun n => Field.sub_eq (f n) (g n)

theorem finSum_rev {A : Type} [AbGroup A] (n : Nat) (f : Nat → A) :
    finSum (n + 1) (fun i => f (n - i)) = finSum (n + 1) f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    -- Split off i = 0 from the LHS
    have hsplit : ∀ m (g : Nat → A), finSum (m + 1) g = g 0 + finSum m (fun i => g (i + 1)) := by
      intro m g
      induction m with
      | zero => simp only [finSum, AbGroup.zero_add, AbGroup.add_zero]
      | succ m ihm =>
        show finSum (m + 1) g + g (m + 1) = g 0 + (finSum m (fun i => g (i + 1)) + g (m + 1))
        rw [ihm, AbGroup.add_assoc]
    rw [hsplit (n + 1) (fun i => f (n + 1 - i))]
    simp only [Nat.sub_zero]
    have hsub : ∀ i, n + 1 - (i + 1) = n - i := fun i => by omega
    rw [AbGroup.finSum_congr (g := fun i => f (n - i)) (fun i _ => by rw [hsub]), ih,
        AbGroup.add_comm]
    rfl

theorem mul_comm (f g : FPS F) : f * g = g * f := by
  funext n
  show finSum (n + 1) (fun i => f i * g (n - i)) = finSum (n + 1) (fun i => g i * f (n - i))
  rw [← finSum_rev n (fun i => g i * f (n - i))]
  apply AbGroup.finSum_congr
  intro i hi
  have : n - (n - i) = i := by omega
  rw [this, Field.mul_comm]

theorem mul_zero (f : FPS F) : f * 0 = 0 := by
  funext n
  show finSum (n + 1) (fun i => f i * (0 : F)) = 0
  rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i _ => Field.mul_zero (f i))]
  exact AbGroup.finSum_zero (n + 1)

theorem zero_mul (f : FPS F) : 0 * f = 0 := by rw [mul_comm, mul_zero]

theorem one_mul (f : FPS F) : 1 * f = f := by
  funext n
  show finSum (n + 1) (fun i => (if i = 0 then (1 : F) else 0) * f (n - i)) = f n
  rw [AbGroup.finSum_single (k := 0) (Nat.zero_lt_succ n)]
  · simp [Field.one_mul]
  · intro i _ hi
    simp [hi, Field.zero_mul]

theorem mul_one (f : FPS F) : f * 1 = f := by rw [mul_comm, one_mul]

theorem left_distrib (f g h : FPS F) : f * (g + h) = f * g + f * h := by
  funext n
  show finSum (n + 1) (fun i => f i * (g (n - i) + h (n - i)))
     = finSum (n + 1) (fun i => f i * g (n - i)) + finSum (n + 1) (fun i => f i * h (n - i))
  rw [← AbGroup.finSum_add]
  apply AbGroup.finSum_congr
  intro i _
  exact Field.left_distrib _ _ _

theorem right_distrib (f g h : FPS F) : (f + g) * h = f * h + g * h := by
  rw [mul_comm, left_distrib, mul_comm h f, mul_comm h g]

theorem finSum_mul_left (c : F) (n : Nat) (f : Nat → F) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp only [finSum, Field.mul_zero]
  | succ n ih => simp only [finSum, Field.left_distrib, ih]

theorem finSum_mul_right (c : F) (n : Nat) (f : Nat → F) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [Field.mul_comm, finSum_mul_left]
  apply AbGroup.finSum_congr; intro i _; exact Field.mul_comm _ _

theorem mul_assoc (f g h : FPS F) : (f * g) * h = f * (g * h) := by
  funext n
  show finSum (n + 1) (fun k => finSum (k + 1) (fun i => f i * g (k - i)) * h (n - k))
     = finSum (n + 1) (fun i => f i * finSum (n - i + 1) (fun j => g j * h (n - i - j)))
  -- Extend inner sums to n + 1 using indicator `i ≤ k`
  have hl : ∀ k, k < n + 1 →
      finSum (k + 1) (fun i => f i * g (k - i)) * h (n - k)
      = finSum (n + 1) (fun i => if i ≤ k then f i * g (k - i) * h (n - k) else 0) := by
    intro k hk
    rw [finSum_mul_right]
    have hext : ∀ m, k < m →
        finSum (k + 1) (fun i => f i * g (k - i) * h (n - k))
        = finSum m (fun i => if i ≤ k then f i * g (k - i) * h (n - k) else 0) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hkm : k = m
        · subst hkm
          apply AbGroup.finSum_congr
          intro i hi
          have hle : i ≤ k := by omega
          simp [hle]
        · have hkm' : k < m := by omega
          simp only [finSum]
          have hnot : ¬ (m ≤ k) := by omega
          simp only [hnot, ↓reduceIte, AbGroup.add_zero]
          exact ihm hkm'
    exact hext (n + 1) hk
  rw [AbGroup.finSum_congr hl, AbGroup.finSum_swap]
  apply AbGroup.finSum_congr
  intro i hi
  rw [finSum_mul_left]
  -- Now compare sum_{k=0}^n (if i ≤ k then f i * g (k-i) * h (n-k) else 0)
  -- with sum_{j=0}^{n-i} f i * (g j * h (n-i-j))
  have hshift : ∀ m (φ : Nat → F),
      finSum (i + m + 1) (fun k => if i ≤ k then φ (k - i) else 0)
      = finSum (m + 1) φ := by
    intro m φ
    induction m with
    | zero =>
      rw [AbGroup.finSum_single (k := i) (by omega)]
      · simp [finSum, AbGroup.zero_add]
      · intro k hk hne
        have : ¬ (i ≤ k) := by omega
        simp [this]
    | succ m ihm =>
      show finSum (i + m + 1) (fun k => if i ≤ k then φ (k - i) else 0)
           + (if i ≤ i + m + 1 then φ (i + m + 1 - i) else 0)
         = finSum (m + 1) φ + φ (m + 1)
      rw [ihm]
      have h1 : i ≤ i + m + 1 := by omega
      have h2 : i + m + 1 - i = m + 1 := by omega
      simp [h1, h2]
  have hn : i + (n - i) + 1 = n + 1 := by omega
  rw [← hn]
  have hcongr : finSum (i + (n - i) + 1) (fun k => if i ≤ k then f i * g (k - i) * h (n - k) else 0)
      = finSum (i + (n - i) + 1) (fun k => if i ≤ k then f i * (g (k - i) * h (n - i - (k - i))) else 0) := by
    apply AbGroup.finSum_congr
    intro k _
    by_cases hik : i ≤ k
    · have hsub : n - i - (k - i) = n - k := by omega
      simp only [hik, ↓reduceIte, hsub, Field.mul_assoc]
    · simp [hik]
  rw [hcongr]
  exact hshift (n - i) (fun j => f i * (g j * h (n - i - j)))

theorem mul_neg (f g : FPS F) : f * (-g) = -(f * g) := by
  symm; apply AbGroup.neg_eq_of_add_eq_zero
  rw [← left_distrib, AbGroup.add_neg, mul_zero]

theorem neg_mul (f g : FPS F) : (-f) * g = -(f * g) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem smul_eq_const_mul (c : F) (f : FPS F) : smul c f = const c * f := by
  funext n
  show c * f n = finSum (n + 1) (fun i => (if i = 0 then c else 0) * f (n - i))
  rw [AbGroup.finSum_single (k := 0) (Nat.zero_lt_succ n)]
  · simp
  · intro i _ hi; simp [hi, Field.zero_mul]

/-- Least index where a nonzero formal power series is nonzero. -/
theorem exists_min_nonzero {f : FPS F} (hf : f ≠ 0) :
    ∃ n, f n ≠ 0 ∧ ∀ k, k < n → f k = 0 := by
  have hex : ∃ n, f n ≠ 0 := Classical.byContradiction fun h =>
    hf (funext fun n => Classical.byContradiction fun hn => h ⟨n, hn⟩)
  obtain ⟨N, hN⟩ := hex
  suffices ∀ m, (∃ k, k ≤ m ∧ f k ≠ 0) → ∃ n, f n ≠ 0 ∧ ∀ k, k < n → f k = 0 from
    this N ⟨N, Nat.le_refl N, hN⟩
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk, hfk⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨0, hfk, fun _ h => by omega⟩
  | succ m ih =>
    rintro ⟨k, hk, hfk⟩
    by_cases hprev : ∃ j, j ≤ m ∧ f j ≠ 0
    · exact ih hprev
    · have hk' : k = m + 1 := by
        exact Classical.byContradiction fun hne => hprev ⟨k, by omega, hfk⟩
      subst hk'
      refine ⟨m + 1, hfk, fun j hj => Classical.byContradiction fun hfj => hprev ⟨j, by omega, hfj⟩⟩

/-- `FPS F` is an integral domain. -/
theorem mul_eq_zero {f g : FPS F} (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · by_cases hg : g = 0
    · exact Or.inr hg
    · exfalso
      obtain ⟨nf, hfn, hfmin⟩ := exists_min_nonzero hf
      obtain ⟨ng, hgn, hgmin⟩ := exists_min_nonzero hg
      have h0 : (f * g) (nf + ng) = 0 := congrFun h (nf + ng)
      have hval : (f * g) (nf + ng) = f nf * g ng := by
        show finSum (nf + ng + 1) (fun i => f i * g (nf + ng - i)) = f nf * g ng
        rw [AbGroup.finSum_single (k := nf) (by omega)]
        · have : nf + ng - nf = ng := by omega
          rw [this]
        · intro i _ hne
          by_cases hlt : i < nf
          · rw [hfmin i hlt, Field.zero_mul]
          · have : nf + ng - i < ng := by omega
            rw [hgmin _ this, Field.mul_zero]
      rw [hval] at h0
      exact Field.mul_ne_zero hfn hgn h0

theorem mul_ne_zero {f g : FPS F} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  intro h; rcases mul_eq_zero h with rfl | rfl <;> contradiction

theorem xDeriv_add (f g : FPS F) : xDeriv (f + g) = xDeriv f + xDeriv g := by
  funext n; exact Field.left_distrib _ _ _

theorem xDeriv_neg (f : FPS F) : xDeriv (-f) = -xDeriv f := by
  funext n; exact Field.mul_neg _ _

theorem xDeriv_smul (c : F) (f : FPS F) : xDeriv (smul c f) = smul c (xDeriv f) := by
  funext n
  show Field.ofNat n * (c * f n) = c * (Field.ofNat n * f n)
  rw [← Field.mul_assoc, Field.mul_comm (Field.ofNat n) c, Field.mul_assoc]

theorem xDeriv_mul (f g : FPS F) : xDeriv (f * g) = xDeriv f * g + f * xDeriv g := by
  funext n
  show Field.ofNat n * finSum (n + 1) (fun i => f i * g (n - i))
     = finSum (n + 1) (fun i => (Field.ofNat i * f i) * g (n - i))
     + finSum (n + 1) (fun i => f i * (Field.ofNat (n - i) * g (n - i)))
  rw [finSum_mul_left, ← AbGroup.finSum_add]
  apply AbGroup.finSum_congr
  intro i hi
  have h1 : (Field.ofNat n : F) = Field.ofNat i + Field.ofNat (n - i) := by
    have hn : n = i + (n - i) := by omega
    conv => lhs; rw [hn]
    exact Field.ofNat_add i (n - i)
  rw [h1, Field.right_distrib]
  congr 1
  · rw [Field.mul_assoc]
  · rw [← Field.mul_assoc, Field.mul_comm (Field.ofNat (n - i)) (f i), Field.mul_assoc]

def pow (f : FPS F) : Nat → FPS F
  | 0 => 1
  | k + 1 => pow f k * f

theorem pow_zero (f : FPS F) : pow f 0 = 1 := rfl
theorem pow_succ (f : FPS F) (k : Nat) : pow f (k + 1) = pow f k * f := rfl
theorem pow_add (f : FPS F) (a b : Nat) : pow f (a + b) = pow f a * pow f b := by
  induction b with
  | zero => simp [pow, mul_one]
  | succ b ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem xDeriv_pow (f : FPS F) (k : Nat) :
    xDeriv (pow f (k + 1)) = smul (Field.ofNat (k + 1)) (pow f k * xDeriv f) := by
  induction k with
  | zero =>
    simp only [pow, one_mul, Field.ofNat, Field.zero_add]
    funext n; exact (Field.one_mul _).symm
  | succ k ih =>
    rw [pow_succ, xDeriv_mul, ih]
    funext n
    show (finSum (n + 1) (fun i => (Field.ofNat (k + 1) * (pow f k * xDeriv f) i) * f (n - i)))
       + (pow f (k + 1) * xDeriv f) n
       = (Field.ofNat (k + 1) + 1) * (pow f (k + 1) * xDeriv f) n
    rw [Field.right_distrib, Field.one_mul]
    congr 1
    have hmul : (pow f k * xDeriv f) * f = pow f (k + 1) * xDeriv f := by
      rw [pow_succ, mul_assoc, mul_comm (xDeriv f) f, ← mul_assoc]
    rw [← hmul]
    show finSum (n + 1) (fun i => (Field.ofNat (k + 1) * (pow f k * xDeriv f) i) * f (n - i))
       = Field.ofNat (k + 1) * finSum (n + 1) (fun i => (pow f k * xDeriv f) i * f (n - i))
    rw [finSum_mul_left]
    apply AbGroup.finSum_congr; intro i _; exact Field.mul_assoc _ _ _

/-- Key characteristic-0 lemma: if `p * xDeriv W = xDeriv p * W` with `p ≠ 0`,
    then `W = smul c p` for some scalar `c : F`. -/
theorem xDeriv_ratio_const (hchar0 : ∀ n : Nat, n ≠ 0 → (Field.ofNat n : F) ≠ 0)
    {p W : FPS F} (hp : p ≠ 0) (heq : p * xDeriv W = xDeriv p * W) :
    ∃ c : F, W = smul c p := by
  obtain ⟨k, hpk, hpmin⟩ := exists_min_nonzero hp
  let c : F := W k * Field.inv (p k)
  let Z : FPS F := W - smul c p
  have hZeq : p * xDeriv Z = xDeriv p * Z := by
    show p * xDeriv (W - smul c p) = xDeriv p * (W - smul c p)
    have hsub : ∀ u v : FPS F, u - v = u + (-v) := fun u v => AbGroup.sub_eq u v
    rw [hsub, xDeriv_add, xDeriv_neg, xDeriv_smul, left_distrib, left_distrib,
        mul_neg, mul_neg, heq]
    congr 1; congr 1
    rw [smul_eq_const_mul, smul_eq_const_mul, ← mul_assoc, mul_comm p (const c),
        mul_assoc, mul_comm p (xDeriv p), ← mul_assoc, mul_comm (const c) (xDeriv p), mul_assoc]
  have hZ0 : ∀ n : Nat, Z n = 0 := by
    intro n
    -- Strong induction on n
    suffices ∀ m, ∀ j, j ≤ m → Z j = 0 from this n n (Nat.le_refl n)
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      by_cases hk0 : k = 0
      · subst hk0
        show W 0 - c * p 0 = 0
        simp only [c, Field.mul_assoc, Field.inv_mul hpk, Field.mul_one, Field.sub_self]
      · have h0 : (p * xDeriv Z) k = (xDeriv p * Z) k := congrFun hZeq k
        have hl : (p * xDeriv Z) k = 0 := by
          show finSum (k + 1) (fun i => p i * (Field.ofNat (k - i) * Z (k - i))) = 0
          rw [AbGroup.finSum_single (k := k) (Nat.lt_succ_self k)]
          · simp [Nat.sub_self, Field.ofNat, Field.zero_mul, Field.mul_zero]
          · intro i _ hne
            have : i < k := by omega
            rw [hpmin i this, Field.zero_mul]
        have hr : (xDeriv p * Z) k = Field.ofNat k * p k * Z 0 := by
          show finSum (k + 1) (fun i => (Field.ofNat i * p i) * Z (k - i)) = _
          rw [AbGroup.finSum_single (k := k) (Nat.lt_succ_self k)]
          · simp [Nat.sub_self]
          · intro i _ hne
            have : i < k := by omega
            rw [hpmin i this, Field.mul_zero, Field.zero_mul]
        rw [hl, hr] at h0
        have hne : Field.ofNat k * p k ≠ 0 := Field.mul_ne_zero (hchar0 k hk0) hpk
        cases Field.mul_eq_zero h0.symm with
        | inl h => exact absurd h hne
        | inr h => exact h
    | succ m ih =>
      intro j hj
      by_cases hjm : j ≤ m
      · exact ih j hjm
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        by_cases hjk : m + 1 = k
        · rw [hjk]
          show W k - c * p k = 0
          simp only [c, Field.mul_assoc, Field.inv_mul hpk, Field.mul_one, Field.sub_self]
        · have h0 : (p * xDeriv Z) (k + (m + 1)) = (xDeriv p * Z) (k + (m + 1)) :=
            congrFun hZeq (k + (m + 1))
          have hl : (p * xDeriv Z) (k + (m + 1)) = p k * (Field.ofNat (m + 1) * Z (m + 1)) := by
            show finSum (k + (m + 1) + 1) (fun i => p i * (Field.ofNat (k + (m + 1) - i) * Z (k + (m + 1) - i))) = _
            rw [AbGroup.finSum_single (k := k) (by omega)]
            · have : k + (m + 1) - k = m + 1 := by omega
              rw [this]
            · intro i hi hne
              by_cases hlt : i < k
              · rw [hpmin i hlt, Field.zero_mul]
              · have hle : k + (m + 1) - i ≤ m := by omega
                rw [ih _ hle, Field.mul_zero, Field.mul_zero]
          have hr : (xDeriv p * Z) (k + (m + 1)) = Field.ofNat k * p k * Z (m + 1) := by
            show finSum (k + (m + 1) + 1) (fun i => (Field.ofNat i * p i) * Z (k + (m + 1) - i)) = _
            rw [AbGroup.finSum_single (k := k) (by omega)]
            · have : k + (m + 1) - k = m + 1 := by omega
              rw [this]
            · intro i hi hne
              by_cases hlt : i < k
              · rw [hpmin i hlt, Field.mul_zero, Field.zero_mul]
              · have hle : k + (m + 1) - i ≤ m := by omega
                rw [ih _ hle, Field.mul_zero]
          rw [hl, hr] at h0
          -- (ofNat (m + 1) - ofNat k) * p k * Z (m + 1) = 0
          have hdiff : (Field.ofNat (m + 1) - Field.ofNat k) * (p k * Z (m + 1)) = 0 := by
            rw [Field.sub_eq, Field.right_distrib, Field.neg_mul]
            have e1 : Field.ofNat (m + 1) * (p k * Z (m + 1)) = p k * (Field.ofNat (m + 1) * Z (m + 1)) := by
              rw [← Field.mul_assoc, Field.mul_comm (Field.ofNat (m + 1)) (p k), Field.mul_assoc]
            rw [e1, h0, Field.mul_assoc, Field.add_neg]
          have hne_diff : (Field.ofNat (m + 1) : F) - Field.ofNat k ≠ 0 := by
            intro hd
            have heq' : (Field.ofNat (m + 1) : F) = Field.ofNat k := Field.sub_eq_zero.mp hd
            by_cases hlt : k < m + 1
            · have hsum : (Field.ofNat (m + 1) : F) = Field.ofNat k + Field.ofNat (m + 1 - k) := by
                have : m + 1 = k + (m + 1 - k) := by omega
                conv => lhs; rw [this]
                exact Field.ofNat_add k (m + 1 - k)
              rw [hsum] at heq'
              have h0' : (Field.ofNat (m + 1 - k) : F) = 0 :=
                Field.add_left_cancel (a := Field.ofNat k) (by rw [heq', Field.add_zero])
              exact hchar0 (m + 1 - k) (by omega) h0'
            · have hsum : (Field.ofNat k : F) = Field.ofNat (m + 1) + Field.ofNat (k - (m + 1)) := by
                have : k = (m + 1) + (k - (m + 1)) := by omega
                conv => lhs; rw [this]
                exact Field.ofNat_add (m + 1) (k - (m + 1))
              rw [hsum] at heq'
              have h0' : (Field.ofNat (k - (m + 1)) : F) = 0 :=
                Field.add_left_cancel (a := Field.ofNat (m + 1)) (by rw [← heq', Field.add_zero])
              exact hchar0 (k - (m + 1)) (by omega) h0'
          cases Field.mul_eq_zero hdiff with
          | inl h => exact absurd h hne_diff
          | inr h =>
            cases Field.mul_eq_zero h with
            | inl h' => exact absurd h' hpk
            | inr h' => exact h'
  refine ⟨c, funext fun n => ?_⟩
  have := hZ0 n
  exact Field.sub_eq_zero.mp this

end FPS

/-! ## Section 4b: Univariate Polynomials `Poly F`, Irreducible Factors, and `PolyQuot` -/

def IsPoly {F : Type} [Field F] (f : FPS F) : Prop :=
  ∃ d : Nat, ∀ k, d ≤ k → f k = 0

abbrev Poly (F : Type) [Field F] : Type := { f : FPS F // IsPoly f }

namespace Poly

variable {F : Type} [Field F]

theorem ext {p q : Poly F} (h : p.val = q.val) : p = q := Subtype.ext h

def zero : Poly F := ⟨0, ⟨0, fun _ _ => rfl⟩⟩
def one : Poly F := ⟨1, ⟨1, fun k hk => ite_eq_right (by omega)⟩⟩
def X : Poly F := ⟨FPS.X, ⟨2, fun k hk => ite_eq_right (by omega)⟩⟩
def const (c : F) : Poly F := ⟨FPS.const c, ⟨1, fun k hk => ite_eq_right (by omega)⟩⟩
def monom (c : F) (n : Nat) : Poly F := ⟨fun k => if k = n then c else 0, ⟨n + 1, fun k hk => ite_eq_right (by omega)⟩⟩

def add (p q : Poly F) : Poly F :=
  ⟨p.val + q.val, by
    obtain ⟨dp, hdp⟩ := p.property
    obtain ⟨dq, hdq⟩ := q.property
    refine ⟨dp + dq, fun k hk => ?_⟩
    show p.val k + q.val k = 0
    rw [hdp k (by omega), hdq k (by omega), Field.add_zero]⟩

def neg (p : Poly F) : Poly F :=
  ⟨-p.val, by
    obtain ⟨dp, hdp⟩ := p.property
    refine ⟨dp, fun k hk => ?_⟩
    show -(p.val k) = 0
    rw [hdp k hk, Field.neg_zero]⟩

def sub (p q : Poly F) : Poly F := add p (neg q)

def smul (c : F) (p : Poly F) : Poly F :=
  ⟨FPS.smul c p.val, by
    obtain ⟨dp, hdp⟩ := p.property
    refine ⟨dp, fun k hk => ?_⟩
    show c * p.val k = 0
    rw [hdp k hk, Field.mul_zero]⟩

def mul (p q : Poly F) : Poly F :=
  ⟨p.val * q.val, by
    obtain ⟨dp, hdp⟩ := p.property
    obtain ⟨dq, hdq⟩ := q.property
    refine ⟨dp + dq, fun k hk => ?_⟩
    show finSum (k + 1) (fun i => p.val i * q.val (k - i)) = 0
    rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i hi => by
      by_cases h1 : dp ≤ i
      · rw [hdp i h1, Field.zero_mul]
      · rw [hdq (k - i) (by omega), Field.mul_zero])]
    exact AbGroup.finSum_zero (k + 1)⟩

def xDeriv (p : Poly F) : Poly F :=
  ⟨FPS.xDeriv p.val, by
    obtain ⟨dp, hdp⟩ := p.property
    refine ⟨dp, fun k hk => ?_⟩
    show Field.ofNat k * p.val k = 0
    rw [hdp k hk, Field.mul_zero]⟩

instance : Zero (Poly F) := ⟨Poly.zero⟩
instance : One (Poly F) := ⟨Poly.one⟩
instance : Add (Poly F) := ⟨Poly.add⟩
instance : Neg (Poly F) := ⟨Poly.neg⟩
instance : Sub (Poly F) := ⟨Poly.sub⟩
instance : Mul (Poly F) := ⟨Poly.mul⟩

instance : AbGroup (Poly F) where
  add_comm p q := ext (AbGroup.add_comm p.val q.val)
  add_assoc p q r := ext (AbGroup.add_assoc p.val q.val r.val)
  zero_add p := ext (AbGroup.zero_add p.val)
  add_neg p := ext (AbGroup.add_neg p.val)
  sub_eq _ _ := rfl

theorem mul_comm (p q : Poly F) : p * q = q * p := ext (FPS.mul_comm p.val q.val)
theorem mul_assoc (p q r : Poly F) : (p * q) * r = p * (q * r) := ext (FPS.mul_assoc p.val q.val r.val)
theorem one_mul (p : Poly F) : 1 * p = p := ext (FPS.one_mul p.val)
theorem mul_one (p : Poly F) : p * 1 = p := ext (FPS.mul_one p.val)
theorem mul_zero (p : Poly F) : p * 0 = 0 := ext (FPS.mul_zero p.val)
theorem zero_mul (p : Poly F) : 0 * p = 0 := ext (FPS.zero_mul p.val)
theorem left_distrib (p q r : Poly F) : p * (q + r) = p * q + p * r := ext (FPS.left_distrib p.val q.val r.val)
theorem right_distrib (p q r : Poly F) : (p + q) * r = p * r + q * r := ext (FPS.right_distrib p.val q.val r.val)
theorem mul_neg (p q : Poly F) : p * (-q) = -(p * q) := ext (FPS.mul_neg p.val q.val)
theorem neg_mul (p q : Poly F) : (-p) * q = -(p * q) := ext (FPS.neg_mul p.val q.val)
theorem zero_ne_one : (0 : Poly F) ≠ 1 := by
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  exact Field.zero_ne_one this

theorem mul_eq_zero {p q : Poly F} (h : p * q = 0) : p = 0 ∨ q = 0 := by
  rcases FPS.mul_eq_zero (congrArg Subtype.val h) with hp | hq
  · exact Or.inl (ext hp)
  · exact Or.inr (ext hq)

theorem mul_ne_zero {p q : Poly F} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  intro h; rcases mul_eq_zero h with rfl | rfl <;> contradiction

def pow (p : Poly F) : Nat → Poly F
  | 0 => 1
  | k + 1 => pow p k * p

theorem pow_val (p : Poly F) (k : Nat) : (pow p k).val = FPS.pow p.val k := by
  induction k with
  | zero => rfl
  | succ k ih => show (pow p k).val * p.val = FPS.pow p.val k * p.val; rw [ih]

theorem exists_deg {p : Poly F} (hp : p ≠ 0) :
    ∃ d : Nat, p.val d ≠ 0 ∧ ∀ k, d < k → p.val k = 0 := by
  obtain ⟨B, hB⟩ := p.property
  suffices ∀ m, (∀ k, m ≤ k → p.val k = 0) → ∃ d, p.val d ≠ 0 ∧ ∀ k, d < k → p.val k = 0 from
    this B hB
  intro m
  induction m with
  | zero =>
    intro hm
    exfalso; apply hp; exact ext (funext fun k => hm k (Nat.zero_le k))
  | succ m ih =>
    intro hm
    by_cases hpm : p.val m = 0
    · exact ih (fun k hk => by
        by_cases hkm : k = m
        · rw [hkm, hpm]
        · exact hm k (by omega))
    · exact ⟨m, hpm, fun k hk => hm k (by omega)⟩

noncomputable def deg (p : Poly F) : Nat :=
  @dite _ (p = 0) (Classical.propDecidable _) (fun _ => 0) (fun hp => Classical.choose (exists_deg hp))

theorem deg_zero : deg (0 : Poly F) = 0 := by
  unfold deg; simp only [↓reduceDIte]

theorem deg_spec {p : Poly F} (hp : p ≠ 0) :
    p.val (deg p) ≠ 0 ∧ ∀ k, deg p < k → p.val k = 0 := by
  unfold deg
  simp only [hp, ↓reduceDIte]
  exact Classical.choose_spec (exists_deg hp)

theorem deg_le_of_vanish {p : Poly F} {d : Nat} (h : ∀ k, d < k → p.val k = 0) :
    deg p ≤ d := by
  by_cases hp : p = 0
  · simp [deg, hp]
  · have hne := (deg_spec hp).1
    exact Classical.byContradiction fun hgt => hne (h (deg p) (by omega))

theorem deg_eq_of_spec {p : Poly F} {d : Nat} (hd : p.val d ≠ 0) (hv : ∀ k, d < k → p.val k = 0) :
    deg p = d := by
  have hp : p ≠ 0 := fun h0 => hd (by rw [h0]; rfl)
  have hle1 : deg p ≤ d := deg_le_of_vanish hv
  have hle2 : d ≤ deg p := Classical.byContradiction fun hgt => hd ((deg_spec hp).2 d (by omega))
  omega

theorem deg_mul {p q : Poly F} (hp : p ≠ 0) (hq : q ≠ 0) :
    deg (p * q) = deg p + deg q := by
  have ⟨hp1, hp2⟩ := deg_spec hp
  have ⟨hq1, hq2⟩ := deg_spec hq
  apply deg_eq_of_spec
  · show finSum (deg p + deg q + 1) (fun i => p.val i * q.val (deg p + deg q - i)) ≠ 0
    rw [AbGroup.finSum_single (k := deg p) (by omega)]
    · have : deg p + deg q - deg p = deg q := by omega
      rw [this]
      exact Field.mul_ne_zero hp1 hq1
    · intro i _ hne
      by_cases hgt : deg p < i
      · rw [hp2 i hgt, Field.zero_mul]
      · have : deg q < deg p + deg q - i := by omega
        rw [hq2 _ this, Field.mul_zero]
  · intro k hk
    show finSum (k + 1) (fun i => p.val i * q.val (k - i)) = 0
    rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i _ => by
      by_cases hgt : deg p < i
      · rw [hp2 i hgt, Field.zero_mul]
      · rw [hq2 (k - i) (by omega), Field.mul_zero])]
    exact AbGroup.finSum_zero (k + 1)

theorem eq_const_of_deg_zero {p : Poly F} (hd : deg p = 0) : p = const (p.val 0) := by
  apply ext; funext k
  cases k with
  | zero => rfl
  | succ k =>
    show p.val (k + 1) = 0
    by_cases hp : p = 0
    · rw [hp]; rfl
    · exact (deg_spec hp).2 (k + 1) (by omega)

/-- Euclidean division in `Poly F`. -/
theorem divMod {b : Poly F} (hb : b ≠ 0) (a : Poly F) :
    ∃ q r : Poly F, a = q * b + r ∧ (r = 0 ∨ deg r < deg b) := by
  suffices ∀ n, ∀ a : Poly F, (a = 0 ∨ deg a ≤ n) →
      ∃ q r : Poly F, a = q * b + r ∧ (r = 0 ∨ deg r < deg b) from
    this (deg a) a (Or.inr (Nat.le_refl _))
  intro n
  induction n with
  | zero =>
    intro a ha
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by rw [zero_mul, AbGroup.zero_add, ha0], Or.inl rfl⟩
    · have hda : deg a = 0 := by rcases ha with h | h; exact absurd h ha0; omega
      by_cases hdb : deg b = 0
      · have hb0 : b.val 0 ≠ 0 := by have := (deg_spec hb).1; rw [hdb] at this; exact this
        let c : F := a.val 0 * Field.inv (b.val 0)
        refine ⟨const c, 0, ?_, Or.inl rfl⟩
        rw [AbGroup.add_zero]
        have haeq := eq_const_of_deg_zero hda
        have hbeq := eq_const_of_deg_zero hdb
        rw [haeq, hbeq]
        apply ext; funext k
        cases k with
        | zero =>
          show a.val 0 = finSum 1 (fun i => (if i = 0 then c else 0) * (if 0 - i = 0 then b.val 0 else 0))
          simp only [finSum, AbGroup.zero_add, ↓reduceIte, c, Field.mul_assoc, Field.inv_mul hb0, Field.mul_one]
        | succ k =>
          show (0 : F) = finSum (k + 2) (fun i => (if i = 0 then c else 0) * (if k + 1 - i = 0 then b.val 0 else 0))
          rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i _ => by
            by_cases hi : i = 0
            · subst hi; simp [Field.mul_zero]
            · simp [hi, Field.zero_mul])]
          exact (AbGroup.finSum_zero _).symm
      · exact ⟨0, a, by rw [zero_mul, AbGroup.zero_add], Or.inr (by omega)⟩
  | succ n ih =>
    intro a ha
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by rw [zero_mul, AbGroup.zero_add, ha0], Or.inl rfl⟩
    · have hda : deg a ≤ n + 1 := by rcases ha with h | h; exact absurd h ha0; exact h
      by_cases hlt : deg a < deg b
      · exact ⟨0, a, by rw [zero_mul, AbGroup.zero_add], Or.inr hlt⟩
      · -- Subtract leading term
        have hdb_le : deg b ≤ deg a := by omega
        have hble : b.val (deg b) ≠ 0 := (deg_spec hb).1
        let c : F := a.val (deg a) * Field.inv (b.val (deg b))
        let m : Poly F := monom c (deg a - deg b)
        let a' : Poly F := a - m * b
        have ha'_deg : a' = 0 ∨ deg a' ≤ n := by
          by_cases ha'0 : a' = 0
          · exact Or.inl ha'0
          · right
            have hvan : ∀ k, deg a ≤ k → a'.val k = 0 := by
              intro k hk
              show a.val k + -(finSum (k + 1) (fun i => (if i = deg a - deg b then c else 0) * b.val (k - i))) = 0
              have hmb : finSum (k + 1) (fun i => (if i = deg a - deg b then c else 0) * b.val (k - i))
                       = c * b.val (k - (deg a - deg b)) := by
                rw [AbGroup.finSum_single (k := deg a - deg b) (by omega)]
                · simp
                · intro i _ hne; simp [hne, Field.zero_mul]
              rw [hmb]
              by_cases hkeq : k = deg a
              · subst hkeq
                have hsub : deg a - (deg a - deg b) = deg b := by omega
                rw [hsub]
                simp only [c, Field.mul_assoc, Field.inv_mul hble, Field.mul_one, Field.add_neg]
              · have hgt : deg a < k := by omega
                have hgtb : deg b < k - (deg a - deg b) := by omega
                rw [(deg_spec ha0).2 k hgt, (deg_spec hb).2 _ hgtb, Field.mul_zero, Field.neg_zero, Field.add_zero]
            have hle : deg a' ≤ n := by
              have hlt' : deg a' < deg a := by
                have hne := (deg_spec ha'0).1
                exact Classical.byContradiction fun hge => hne (hvan (deg a') (by omega))
              omega
            exact hle
        obtain ⟨q', r, heq, hr⟩ := ih a' ha'_deg
        refine ⟨m + q', r, ?_, hr⟩
        rw [right_distrib, AbGroup.add_assoc, ← heq]
        show a = m * b + (a + -(m * b))
        rw [AbGroup.add_comm (m * b), AbGroup.add_assoc, AbGroup.neg_add, AbGroup.add_zero]

def Dvd (g a : Poly F) : Prop := ∃ q : Poly F, a = q * g

def Irreducible (g : Poly F) : Prop :=
  1 ≤ deg g ∧ ∀ a b : Poly F, g = a * b → deg a = 0 ∨ deg b = 0

theorem exists_irred_factor (p : Poly F) (hp : 1 ≤ deg p) :
    ∃ g : Poly F, Irreducible g ∧ Dvd g p := by
  suffices ∀ n, ∀ p : Poly F, 1 ≤ deg p → deg p ≤ n → ∃ g, Irreducible g ∧ Dvd g p from
    this (deg p) p hp (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro p hp hle; omega
  | succ n ih =>
    intro p hp hle
    by_cases hirr : Irreducible p
    · exact ⟨p, hirr, ⟨1, (one_mul p).symm⟩⟩
    · have hex : ∃ a b : Poly F, p = a * b ∧ 1 ≤ deg a ∧ 1 ≤ deg b := by
        exact Classical.byContradiction fun hno => hirr ⟨hp, fun a b hab =>
          Classical.byContradiction fun hnot => hno ⟨a, b, hab, by omega, by omega⟩⟩
      obtain ⟨a, b, hab, hda, hdb⟩ := hex
      have ha0 : a ≠ 0 := fun h => by subst h; simp [deg] at hda
      have hb0 : b ≠ 0 := fun h => by subst h; simp [deg] at hdb
      have hdm : deg p = deg a + deg b := by rw [hab, deg_mul ha0 hb0]
      obtain ⟨g, hgirr, ⟨q, hq⟩⟩ := ih a hda (by omega)
      refine ⟨g, hgirr, ⟨q * b, ?_⟩⟩
      rw [hab, hq, mul_assoc, mul_comm g b, ← mul_assoc]

/-- Bézout's identity for an irreducible polynomial `g` not dividing `a`. -/
theorem bezout_irred {g a : Poly F} (hg : Irreducible g) (hndvd : ¬ Dvd g a) :
    ∃ u v : Poly F, u * a + v * g = 1 := by
  have hg0 : g ≠ 0 := fun h => by subst h; have := hg.1; simp [deg] at this
  let InIdeal : Poly F → Prop := fun h => ∃ u v : Poly F, h = u * a + v * g
  have hnonempty : ∃ h : Poly F, h ≠ 0 ∧ InIdeal h :=
    ⟨g, hg0, ⟨0, 1, by rw [zero_mul, one_mul, AbGroup.zero_add]⟩⟩
  -- Pick minimal degree nonzero element h in the ideal
  have hmin : ∃ h : Poly F, h ≠ 0 ∧ InIdeal h ∧ ∀ h', h' ≠ 0 → InIdeal h' → deg h ≤ deg h' := by
    obtain ⟨h0, hh0, hi0⟩ := hnonempty
    suffices ∀ m, (∃ h, h ≠ 0 ∧ InIdeal h ∧ deg h ≤ m) →
        ∃ h, h ≠ 0 ∧ InIdeal h ∧ ∀ h', h' ≠ 0 → InIdeal h' → deg h ≤ deg h' from
      this (deg h0) ⟨h0, hh0, hi0, Nat.le_refl _⟩
    intro m
    induction m with
    | zero =>
      rintro ⟨h, hh, hi, hd⟩
      exact ⟨h, hh, hi, fun _ _ _ => by omega⟩
    | succ m ih =>
      rintro ⟨h, hh, hi, hd⟩
      by_cases hex : ∃ h', h' ≠ 0 ∧ InIdeal h' ∧ deg h' ≤ m
      · exact ih hex
      · refine ⟨h, hh, hi, fun h' hh' hi' => ?_⟩
        exact Classical.byContradiction fun hlt => hex ⟨h', hh', hi', by omega⟩
  obtain ⟨h, hh0, ⟨uh, vh, hh_eq⟩, hh_min⟩ := hmin
  have hdvd_ideal : ∀ x : Poly F, InIdeal x → Dvd h x := by
    intro x ⟨ux, vx, hx_eq⟩
    obtain ⟨q, r, hqr, hr⟩ := divMod hh0 x
    by_cases hr0 : r = 0
    · exact ⟨q, by rw [hqr, hr0, AbGroup.add_zero]⟩
    · exfalso
      have hr_in : InIdeal r := by
        refine ⟨ux - q * uh, vx - q * vh, ?_⟩
        have hreq : r = x - q * h := by
          rw [hqr]
          show r = (q * h + r) + -(q * h)
          rw [AbGroup.add_comm (q * h) r, AbGroup.add_assoc, AbGroup.add_neg, AbGroup.add_zero]
        rw [hreq, hx_eq, hh_eq, left_distrib]
        show (ux * a + vx * g) + -(q * (uh * a) + q * (vh * g))
           = (ux + -(q * uh)) * a + (vx + -(q * vh)) * g
        rw [AbGroup.neg_add_rev, right_distrib, right_distrib, neg_mul, neg_mul,
            mul_assoc, mul_assoc]
        -- Reassociate sum of 4 terms
        rw [AbGroup.add_assoc (ux * a), ← AbGroup.add_assoc (vx * g),
            AbGroup.add_comm (vx * g) (-(q * (uh * a))),
            AbGroup.add_assoc (-(q * (uh * a))), ← AbGroup.add_assoc (ux * a)]
      have hle := hh_min r hr0 hr_in
      rcases hr with h | h
      · exact hr0 h
      · omega
  have hdg : Dvd h g := hdvd_ideal g ⟨0, 1, by rw [zero_mul, one_mul, AbGroup.zero_add]⟩
  have hda : Dvd h a := hdvd_ideal a ⟨1, 0, by rw [one_mul, zero_mul, AbGroup.add_zero]⟩
  obtain ⟨qg, hqg⟩ := hdg
  have hdeg0 : deg h = 0 := by
    rcases hg.2 qg h hqg with hqg0 | hh0'
    · exfalso
      have hqg_ne : qg ≠ 0 := fun h0 => hg0 (by rw [hqg, h0, zero_mul])
      have hqg_c : qg = const (qg.val 0) := eq_const_of_deg_zero hqg0
      have hc_ne : qg.val 0 ≠ 0 := by
        have := (deg_spec hqg_ne).1; rw [hqg0] at this; exact this
      obtain ⟨qa, hqa⟩ := hda
      apply hndvd
      refine ⟨qa * const (Field.inv (qg.val 0)), ?_⟩
      rw [mul_assoc, hqg]
      have hinv : const (Field.inv (qg.val 0)) * qg = 1 := by
        rw [hqg_c]
        apply ext; funext k
        cases k with
        | zero =>
          show finSum 1 (fun i => (if i = 0 then Field.inv (qg.val 0) else 0) * (if 0 - i = 0 then qg.val 0 else 0)) = 1
          simp [finSum, AbGroup.zero_add, Field.inv_mul hc_ne]
        | succ k =>
          show finSum (k + 2) (fun i => (if i = 0 then Field.inv (qg.val 0) else 0) * (if k + 1 - i = 0 then qg.val 0 else 0)) = 0
          rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i _ => by
            by_cases hi : i = 0
            · subst hi; simp [Field.mul_zero]
            · simp [hi, Field.zero_mul])]
          exact AbGroup.finSum_zero _
      rw [← mul_assoc (const _), hinv, one_mul, ← hqa]
    · exact hh0'
  have hc_ne : h.val 0 ≠ 0 := by
    have := (deg_spec hh0).1; rw [hdeg0] at this; exact this
  have h_c : h = const (h.val 0) := eq_const_of_deg_zero hdeg0
  refine ⟨const (Field.inv (h.val 0)) * uh, const (Field.inv (h.val 0)) * vh, ?_⟩
  rw [mul_assoc, mul_assoc, ← left_distrib, ← hh_eq, h_c]
  apply ext; funext k
  cases k with
  | zero =>
    show finSum 1 (fun i => (if i = 0 then Field.inv (h.val 0) else 0) * (if 0 - i = 0 then h.val 0 else 0)) = 1
    simp [finSum, AbGroup.zero_add, Field.inv_mul hc_ne]
  | succ k =>
    show finSum (k + 2) (fun i => (if i = 0 then Field.inv (h.val 0) else 0) * (if k + 1 - i = 0 then h.val 0 else 0)) = 0
    rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i _ => by
      by_cases hi : i = 0
      · subst hi; simp [Field.mul_zero]
      · simp [hi, Field.zero_mul])]
    exact AbGroup.finSum_zero _

end Poly

/-! ## Section 4c: Quotient Field `PolyQuot g` and Prime Roots of Unity over `Q` -/

section PolyQuotSection

variable {F : Type} [Field F] (g : Poly F)

def PolyRel (a b : Poly F) : Prop := Poly.Dvd g (a - b)

theorem PolyRel.refl (a : Poly F) : PolyRel g a a :=
  ⟨0, by rw [AbGroup.sub_self, Poly.zero_mul]⟩

theorem PolyRel.symm {a b : Poly F} (h : PolyRel g a b) : PolyRel g b a := by
  obtain ⟨q, hq⟩ := h
  refine ⟨-q, ?_⟩
  rw [Poly.neg_mul, ← hq]
  show b + (-a) = -(a + (-b))
  rw [AbGroup.neg_add_rev, AbGroup.neg_neg, AbGroup.add_comm]

theorem PolyRel.trans {a b c : Poly F} (h1 : PolyRel g a b) (h2 : PolyRel g b c) :
    PolyRel g a c := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  refine ⟨q1 + q2, ?_⟩
  rw [Poly.right_distrib, ← hq1, ← hq2]
  show a + (-c) = (a + (-b)) + (b + (-c))
  rw [AbGroup.add_assoc a (-b), ← AbGroup.add_assoc (-b) b (-c), AbGroup.neg_add, AbGroup.zero_add]

def polySetoid : Setoid (Poly F) where
  r := PolyRel g
  iseqv := ⟨PolyRel.refl g, PolyRel.symm g, PolyRel.trans g⟩

def PolyQuot : Type := Quotient (polySetoid g)

def PolyQuot.mk (a : Poly F) : PolyQuot g := Quotient.mk (polySetoid g) a

def PolyQuot.add : PolyQuot g → PolyQuot g → PolyQuot g :=
  Quotient.lift₂ (fun a b => PolyQuot.mk g (a + b)) (fun a1 b1 a2 b2 ⟨q1, h1⟩ ⟨q2, h2⟩ => by
    apply Quotient.sound; show PolyRel g _ _
    refine ⟨q1 + q2, ?_⟩
    rw [Poly.right_distrib, ← h1, ← h2]
    show (a1 + b1) + -(a2 + b2) = (a1 + -a2) + (b1 + -b2)
    rw [AbGroup.neg_add_rev, AbGroup.add_assoc a1 b1, ← AbGroup.add_assoc b1 (-a2) (-b2),
        AbGroup.add_comm b1 (-a2), AbGroup.add_assoc (-a2) b1 (-b2), ← AbGroup.add_assoc a1 (-a2)])

def PolyQuot.neg : PolyQuot g → PolyQuot g :=
  Quotient.lift (fun a => PolyQuot.mk g (-a)) (fun a a' ⟨q, h⟩ => by
    apply Quotient.sound; show PolyRel g _ _
    refine ⟨-q, ?_⟩
    rw [Poly.neg_mul, ← h]
    show (-a) + -(-a') = -(a + -a')
    rw [AbGroup.neg_add_rev])

def PolyQuot.mul : PolyQuot g → PolyQuot g → PolyQuot g :=
  Quotient.lift₂ (fun a b => PolyQuot.mk g (a * b)) (fun a1 b1 a2 b2 ⟨q1, h1⟩ ⟨q2, h2⟩ => by
    apply Quotient.sound; show PolyRel g _ _
    refine ⟨q1 * b1 + a2 * q2, ?_⟩
    rw [Poly.right_distrib, Poly.mul_assoc, Poly.mul_comm b1 g, ← Poly.mul_assoc q1 g b1,
        ← h1, Poly.mul_assoc, ← h2]
    show a1 * b1 + -(a2 * b2) = (a1 + -a2) * b1 + a2 * (b1 + -b2)
    rw [Poly.right_distrib, Poly.left_distrib, Poly.neg_mul, Poly.mul_neg,
        AbGroup.add_assoc (a1 * b1), ← AbGroup.add_assoc (-(a2 * b1)) (a2 * b1),
        AbGroup.neg_add, AbGroup.zero_add])

noncomputable def PolyQuot.inv (hg : Poly.Irreducible g) (x : PolyQuot g) : PolyQuot g :=
  @dite _ (x = PolyQuot.mk g 0) (Classical.propDecidable _)
    (fun _ => PolyQuot.mk g 0)
    (fun hx =>
      let a : Poly F := Classical.choose (Quotient.exists_rep x)
      have ha : PolyQuot.mk g a = x := Classical.choose_spec (Quotient.exists_rep x)
      have hndvd : ¬ Poly.Dvd g a := by
        intro hd
        apply hx; rw [← ha]; apply Quotient.sound; show PolyRel g a 0
        obtain ⟨q, hq⟩ := hd
        exact ⟨q, by rw [AbGroup.sub_eq, AbGroup.neg_zero, AbGroup.add_zero, hq]⟩
      PolyQuot.mk g (Classical.choose (Poly.bezout_irred hg hndvd)))

@[instance_reducible] noncomputable def PolyQuot.field (hg : Poly.Irreducible g) : Field (PolyQuot g) where
  zero := PolyQuot.mk g 0
  one := PolyQuot.mk g 1
  add := PolyQuot.add g
  neg := PolyQuot.neg g
  sub a b := PolyQuot.add g a (PolyQuot.neg g b)
  mul := PolyQuot.mul g
  inv := PolyQuot.inv g hg
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (PolyQuot.mk g) (AbGroup.add_comm x y)
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    exact congrArg (PolyQuot.mk g) (AbGroup.add_assoc x y z)
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (PolyQuot.mk g) (AbGroup.zero_add x)
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (PolyQuot.mk g) (AbGroup.add_neg x)
  sub_eq _ _ := rfl
  mul_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (PolyQuot.mk g) (Poly.mul_comm x y)
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    exact congrArg (PolyQuot.mk g) (Poly.mul_assoc x y z)
  one_mul a := by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (PolyQuot.mk g) (Poly.one_mul x)
  left_distrib a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    exact congrArg (PolyQuot.mk g) (Poly.left_distrib x y z)
  zero_ne_one := by
    intro h
    have hr : PolyRel g 0 1 := Quotient.exact h
    obtain ⟨q, hq⟩ := hr
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, Poly.zero_mul] at hq
      have h01 : (0 : Poly F) = 1 := AbGroup.sub_eq_zero.mp hq
      exact Poly.zero_ne_one h01
    have hg0 : g ≠ 0 := fun h0 => by subst h0; have := hg.1; simp [Poly.deg] at this
    have hdm : Poly.deg (q * g) = Poly.deg q + Poly.deg g := Poly.deg_mul hq0 hg0
    have hneg1 : Poly.deg ((0 : Poly F) - 1) = 0 := by
      apply Poly.deg_eq_of_spec
      · show (0 : F) + -(1 : F) ≠ 0
        intro h0; exact Field.zero_ne_one ((Field.sub_eq_zero (F := F)).mp (by rw [Field.sub_eq]; exact h0))
      · intro k hk
        show (0 : F) + -(if k = 0 then (1 : F) else 0) = 0
        have hne : k ≠ 0 := by omega
        simp [hne, Field.neg_zero, Field.add_zero]
    rw [← hq, hneg1] at hdm
    have := hg.1
    omega
  mul_inv a ha := by
    have ha' : a ≠ PolyQuot.mk g 0 := ha
    change PolyQuot.mul g a (PolyQuot.inv g hg a) = PolyQuot.mk g 1
    unfold PolyQuot.inv
    rw [dite_eq_right ha']
    let x : Poly F := Classical.choose (Quotient.exists_rep a)
    have hx : PolyQuot.mk g x = a := Classical.choose_spec (Quotient.exists_rep a)
    have hndvd : ¬ Poly.Dvd g x := by
      intro hd; apply ha'; rw [← hx]; apply Quotient.sound; show PolyRel g x 0
      obtain ⟨q, hq⟩ := hd
      exact ⟨q, by rw [AbGroup.sub_eq, AbGroup.neg_zero, AbGroup.add_zero, hq]⟩
    let u : Poly F := Classical.choose (Poly.bezout_irred hg hndvd)
    obtain ⟨v, huv⟩ := Classical.choose_spec (Poly.bezout_irred hg hndvd)
    change PolyQuot.mul g a (PolyQuot.mk g u) = PolyQuot.mk g 1
    rw [← hx]
    apply Quotient.sound; show PolyRel g (x * u) 1
    refine ⟨-v, ?_⟩
    rw [Poly.neg_mul, Poly.mul_comm x u]
    have : -(v * g) = u * x - 1 := by
      apply AbGroup.neg_eq_of_add_eq_zero
      rw [AbGroup.sub_eq, ← AbGroup.add_assoc, AbGroup.add_comm (v * g), huv, AbGroup.add_neg]
    exact this.symm
  inv_zero := by
    change PolyQuot.inv g hg (PolyQuot.mk g 0) = PolyQuot.mk g 0
    unfold PolyQuot.inv
    exact dite_eq_left rfl

end PolyQuotSection

/-! ## Section 5: `RatFunc F`, `FPSLoc`, `IsRat`, `IsAlg`, and Closure Theorems -/

structure FieldHom (F K : Type) [Field F] [Field K] where
  toFun : F → K
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

namespace FieldHom

variable {F K : Type} [Field F] [Field K] (ι : FieldHom F K)

theorem map_neg (a : F) : ι.toFun (-a) = -(ι.toFun a) := by
  symm; apply Field.neg_eq_of_add_eq_zero
  rw [← ι.map_add, Field.add_neg, ι.map_zero]

theorem map_sub (a b : F) : ι.toFun (a - b) = ι.toFun a - ι.toFun b := by
  rw [Field.sub_eq, Field.sub_eq, ι.map_add, ι.map_neg]

theorem map_finSum (n : Nat) (f : Nat → F) :
    ι.toFun (finSum n f) = finSum n (fun i => ι.toFun (f i)) := by
  induction n with
  | zero => exact ι.map_zero
  | succ n ih => simp only [finSum, ι.map_add, ih]

theorem injective {a b : F} (h : ι.toFun a = ι.toFun b) : a = b := by
  apply Field.sub_eq_zero.mp
  exact Classical.byContradiction fun hne => by
    have h1 : ι.toFun ((a - b) * Field.inv (a - b)) = 1 := by
      rw [Field.mul_inv _ hne, ι.map_one]
    rw [ι.map_mul, ι.map_sub, h, Field.sub_self, Field.zero_mul] at h1
    exact Field.zero_ne_one h1

theorem map_ofNat (n : Nat) : ι.toFun (Field.ofNat n) = Field.ofNat n := by
  induction n with
  | zero => exact ι.map_zero
  | succ n ih => simp only [Field.ofNat, ι.map_add, ι.map_one, ih]

def id (F : Type) [Field F] : FieldHom F F where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def liftFPS (f : FPS F) : FPS K := fun n => ι.toFun (f n)

theorem liftFPS_zero : ι.liftFPS 0 = 0 := funext fun _ => ι.map_zero
theorem liftFPS_one : ι.liftFPS 1 = 1 := funext fun n => by
  show ι.toFun (if n = 0 then 1 else 0) = if n = 0 then 1 else 0
  split
  · exact ι.map_one
  · exact ι.map_zero
theorem liftFPS_add (f g : FPS F) : ι.liftFPS (f + g) = ι.liftFPS f + ι.liftFPS g :=
  funext fun n => ι.map_add (f n) (g n)
theorem liftFPS_neg (f : FPS F) : ι.liftFPS (-f) = -(ι.liftFPS f) :=
  funext fun n => ι.map_neg (f n)
theorem liftFPS_mul (f g : FPS F) : ι.liftFPS (f * g) = ι.liftFPS f * ι.liftFPS g := by
  funext n
  show ι.toFun (finSum (n + 1) (fun i => f i * g (n - i)))
     = finSum (n + 1) (fun i => ι.toFun (f i) * ι.toFun (g (n - i)))
  rw [ι.map_finSum]
  apply AbGroup.finSum_congr; intro i _; exact ι.map_mul _ _
theorem liftFPS_pow (f : FPS F) (k : Nat) : ι.liftFPS (FPS.pow f k) = FPS.pow (ι.liftFPS f) k := by
  induction k with
  | zero => exact ι.liftFPS_one
  | succ k ih => simp only [FPS.pow, ι.liftFPS_mul, ih]
theorem liftFPS_inj {f g : FPS F} (h : ι.liftFPS f = ι.liftFPS g) : f = g :=
  funext fun n => ι.injective (congrFun h n)
theorem liftFPS_finSum (n : Nat) (f : Nat → FPS F) :
    ι.liftFPS (finSum n f) = finSum n (fun i => ι.liftFPS (f i)) := by
  induction n with
  | zero => exact ι.liftFPS_zero
  | succ n ih => simp only [finSum, ι.liftFPS_add, ih]

end FieldHom

/-- Field of rational functions `RatFunc F = Frac(Poly F)`. -/
structure RFPre (F : Type) [Field F] where
  num : Poly F
  den : Poly F
  hden : den ≠ 0

def RFRel {F : Type} [Field F] (a b : RFPre F) : Prop := a.num * b.den = b.num * a.den

theorem RFRel.refl {F : Type} [Field F] (a : RFPre F) : RFRel a a := rfl
theorem RFRel.symm {F : Type} [Field F] {a b : RFPre F} (h : RFRel a b) : RFRel b a := Eq.symm h
theorem RFRel.trans {F : Type} [Field F] {a b c : RFPre F} (h1 : RFRel a b) (h2 : RFRel b c) :
    RFRel a c := by
  unfold RFRel at *
  have h : (a.num * c.den - c.num * a.den) * b.den = 0 := by
    rw [AbGroup.sub_eq, Poly.right_distrib, Poly.neg_mul]
    have e1 : a.num * c.den * b.den = c.num * a.den * b.den := by
      calc a.num * c.den * b.den
          = a.num * b.den * c.den := by rw [Poly.mul_assoc, Poly.mul_comm c.den b.den, ← Poly.mul_assoc]
        _ = b.num * a.den * c.den := by rw [h1]
        _ = b.num * c.den * a.den := by rw [Poly.mul_assoc, Poly.mul_comm a.den c.den, ← Poly.mul_assoc]
        _ = c.num * b.den * a.den := by rw [h2]
        _ = c.num * a.den * b.den := by rw [Poly.mul_assoc, Poly.mul_comm b.den a.den, ← Poly.mul_assoc]
    rw [e1, AbGroup.add_neg]
  rcases Poly.mul_eq_zero h with h0 | hb
  · exact AbGroup.sub_eq_zero.mp h0
  · exact absurd hb b.hden

theorem Poly.mul4 {F : Type} [Field F] (a b c d : Poly F) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Poly.mul_assoc, ← Poly.mul_assoc b c d, Poly.mul_comm b c, Poly.mul_assoc c b d, ← Poly.mul_assoc]

theorem FPS.mul4 {F : Type} [Field F] (a b c d : FPS F) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [FPS.mul_assoc, ← FPS.mul_assoc b c d, FPS.mul_comm b c, FPS.mul_assoc c b d, ← FPS.mul_assoc]

theorem Poly.val_zero {F : Type} [Field F] : (0 : Poly F).val = 0 := rfl
theorem Poly.val_one {F : Type} [Field F] : (1 : Poly F).val = 1 := rfl

def rfSetoid (F : Type) [Field F] : Setoid (RFPre F) where
  r := RFRel
  iseqv := ⟨RFRel.refl, RFRel.symm, RFRel.trans⟩

def RatFunc (F : Type) [Field F] : Type := Quotient (rfSetoid F)

namespace RatFunc

variable {F : Type} [Field F]

def mk (num den : Poly F) (hden : den ≠ 0) : RatFunc F := Quotient.mk (rfSetoid F) ⟨num, den, hden⟩
def ofPoly (p : Poly F) : RatFunc F := mk p 1 (Ne.symm Poly.zero_ne_one)

def addPre (a b : RFPre F) : RFPre F :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Poly.mul_ne_zero a.hden b.hden⟩
def negPre (a : RFPre F) : RFPre F := ⟨-a.num, a.den, a.hden⟩
def mulPre (a b : RFPre F) : RFPre F :=
  ⟨a.num * b.num, a.den * b.den, Poly.mul_ne_zero a.hden b.hden⟩
noncomputable def invPre (a : RFPre F) : RFPre F :=
  @dite _ (a.num = 0) (Classical.propDecidable _)
    (fun _ => ⟨0, 1, Ne.symm Poly.zero_ne_one⟩)
    (fun h => ⟨a.den, a.num, h⟩)

theorem add_resp {a1 b1 a2 b2 : RFPre F} (ha : RFRel a1 a2) (hb : RFRel b1 b2) :
    RFRel (addPre a1 b1) (addPre a2 b2) := by
  unfold RFRel addPre at *
  simp only [Poly.right_distrib]
  congr 1
  · calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := Poly.mul4 _ _ _ _
      _ = (a2.num * a1.den) * (b2.den * b1.den) := by rw [ha, Poly.mul_comm b1.den b2.den]
      _ = a2.num * b2.den * (a1.den * b1.den) := Poly.mul4 _ _ _ _
  · calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by rw [Poly.mul_comm a2.den b2.den]; exact Poly.mul4 _ _ _ _
      _ = (b2.num * b1.den) * (a2.den * a1.den) := by rw [hb, Poly.mul_comm a1.den a2.den]
      _ = b2.num * a2.den * (a1.den * b1.den) := by rw [Poly.mul_comm a1.den b1.den]; exact Poly.mul4 _ _ _ _

theorem neg_resp {a b : RFPre F} (h : RFRel a b) : RFRel (negPre a) (negPre b) := by
  unfold RFRel negPre at *; simp only [Poly.neg_mul]; exact congrArg (- ·) h

theorem mul_resp {a1 b1 a2 b2 : RFPre F} (ha : RFRel a1 a2) (hb : RFRel b1 b2) :
    RFRel (mulPre a1 b1) (mulPre a2 b2) := by
  unfold RFRel mulPre at *
  calc a1.num * b1.num * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := Poly.mul4 _ _ _ _
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := Poly.mul4 _ _ _ _

theorem inv_resp {a b : RFPre F} (h : RFRel a b) : RFRel (invPre a) (invPre b) := by
  unfold RFRel invPre at *
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha0, Poly.zero_mul] at h
      rcases Poly.mul_eq_zero h.symm with h0 | hd
      · exact h0
      · exact absurd hd a.hden
    rw [dite_eq_left ha0, dite_eq_left hb0]
  · have hb0 : b.num ≠ 0 := by
      intro hb0; rw [hb0, Poly.zero_mul] at h
      rcases Poly.mul_eq_zero h with h0 | hd
      · exact ha0 h0
      · exact b.hden hd
    rw [dite_eq_right ha0, dite_eq_right hb0]
    simp only [Poly.mul_comm a.den b.num, Poly.mul_comm b.den a.num]
    exact h.symm

def add : RatFunc F → RatFunc F → RatFunc F :=
  Quotient.lift₂ (fun a b => Quotient.mk (rfSetoid F) (addPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_resp ha hb))
def neg : RatFunc F → RatFunc F :=
  Quotient.lift (fun a => Quotient.mk (rfSetoid F) (negPre a))
    (fun _ _ h => Quotient.sound (neg_resp h))
def mul : RatFunc F → RatFunc F → RatFunc F :=
  Quotient.lift₂ (fun a b => Quotient.mk (rfSetoid F) (mulPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_resp ha hb))
noncomputable def inv : RatFunc F → RatFunc F :=
  Quotient.lift (fun a => Quotient.mk (rfSetoid F) (invPre a))
    (fun _ _ h => Quotient.sound (inv_resp h))

noncomputable instance : Field (RatFunc F) where
  zero := ofPoly 0
  one := ofPoly 1
  add := add
  neg := neg
  sub a b := add a (neg b)
  mul := mul
  inv := inv
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel addPre
    simp only [AbGroup.add_comm, Poly.mul_comm]
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel addPre
    simp only [Poly.mul_assoc]
    congr 1
    rw [Poly.right_distrib, Poly.right_distrib, AbGroup.add_assoc, Poly.mul_assoc, Poly.mul_assoc]
    congr 1
    rw [Poly.mul_assoc y.num, Poly.mul_comm x.den z.den, ← Poly.mul_assoc y.num z.den x.den,
        Poly.mul_comm x.den y.den, Poly.mul_assoc z.num y.den x.den]
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel addPre
    simp only [Poly.zero_mul, Poly.mul_one, Poly.one_mul, AbGroup.zero_add]
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel addPre negPre
    simp only [Poly.neg_mul, AbGroup.add_neg, Poly.zero_mul]
  sub_eq _ _ := rfl
  mul_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel mulPre
    simp only [Poly.mul_comm]
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel mulPre
    simp only [Poly.mul_assoc]
  one_mul a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel mulPre
    simp only [Poly.one_mul]
  left_distrib a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel mulPre addPre
    simp only [Poly.left_distrib, Poly.right_distrib]
    congr 1
    · rw [← Poly.mul_assoc x.num y.num z.den, Poly.mul_assoc (x.num * y.num),
          Poly.mul_assoc (x.num * y.num)]
      congr 1
      calc z.den * (x.den * y.den * (x.den * z.den))
          = (x.den * z.den) * (z.den * (x.den * y.den)) := by
            rw [Poly.mul_comm z.den, Poly.mul_assoc, Poly.mul_comm (x.den * y.den),
                Poly.mul_assoc (x.den * z.den)]
        _ = (x.den * z.den) * (x.den * (y.den * z.den)) := by
            congr 1; rw [Poly.mul_comm z.den, Poly.mul_assoc]
    · rw [← Poly.mul_assoc x.num z.num y.den, Poly.mul_assoc (x.num * z.num),
          Poly.mul_assoc (x.num * z.num)]
      congr 1
      rw [Poly.mul_comm y.den, Poly.mul_assoc (x.den * y.den)]
      congr 1
      rw [Poly.mul_comm (x.den * z.den), Poly.mul_comm x.den z.den,
          ← Poly.mul_assoc y.den z.den x.den, Poly.mul_comm (y.den * z.den) x.den]
  zero_ne_one := by
    intro h
    have hr : RFRel ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ ⟨1, 1, Ne.symm Poly.zero_ne_one⟩ := Quotient.exact h
    unfold RFRel at hr; simp only [Poly.mul_one] at hr
    exact Poly.zero_ne_one hr
  mul_inv a := by
    induction a using Quotient.ind with | _ x =>
    intro hx
    have hxn : x.num ≠ 0 := by
      intro h0; apply hx; apply Quotient.sound; show RFRel x ⟨0, 1, Ne.symm Poly.zero_ne_one⟩
      unfold RFRel; rw [h0, Poly.zero_mul, Poly.zero_mul]
    apply Quotient.sound; show RFRel _ _
    unfold RFRel mulPre invPre
    rw [dite_eq_right hxn]
    simp only [Poly.mul_one, Poly.mul_comm]
  inv_zero := by
    apply Quotient.sound; show RFRel _ _
    unfold RFRel invPre
    rw [dite_eq_left rfl]

end RatFunc

/-! ## Section 5b: Localization `FPSLoc ι` as a `RatFunc F`-Vector Space -/

structure FPSLocPre {F K : Type} [Field F] [Field K] (ι : FieldHom F K) where
  num : FPS K
  den : Poly F
  hden : den ≠ 0

def FPSLocRel {F K : Type} [Field F] [Field K] (ι : FieldHom F K)
    (a b : FPSLocPre ι) : Prop :=
  a.num * ι.liftFPS b.den.val = b.num * ι.liftFPS a.den.val

theorem FPSLocRel.refl {F K : Type} [Field F] [Field K] (ι : FieldHom F K)
    (a : FPSLocPre ι) : FPSLocRel ι a a := rfl

theorem FPSLocRel.symm {F K : Type} [Field F] [Field K] (ι : FieldHom F K)
    {a b : FPSLocPre ι} (h : FPSLocRel ι a b) : FPSLocRel ι b a := Eq.symm h

theorem FPSLocRel.trans {F K : Type} [Field F] [Field K] (ι : FieldHom F K)
    {a b c : FPSLocPre ι} (h1 : FPSLocRel ι a b) (h2 : FPSLocRel ι b c) :
    FPSLocRel ι a c := by
  unfold FPSLocRel at *
  have hbd : ι.liftFPS b.den.val ≠ 0 := by
    intro h0; apply b.hden; apply Poly.ext
    rw [Poly.val_zero]
    exact ι.liftFPS_inj (by rw [h0, ι.liftFPS_zero])
  have h : (a.num * ι.liftFPS c.den.val - c.num * ι.liftFPS a.den.val) * ι.liftFPS b.den.val = 0 := by
    rw [AbGroup.sub_eq, FPS.right_distrib, FPS.neg_mul]
    have e1 : a.num * ι.liftFPS c.den.val * ι.liftFPS b.den.val
            = c.num * ι.liftFPS a.den.val * ι.liftFPS b.den.val := by
      calc a.num * ι.liftFPS c.den.val * ι.liftFPS b.den.val
          = a.num * ι.liftFPS b.den.val * ι.liftFPS c.den.val := by
            rw [FPS.mul_assoc, FPS.mul_comm (ι.liftFPS c.den.val), ← FPS.mul_assoc]
        _ = b.num * ι.liftFPS a.den.val * ι.liftFPS c.den.val := by rw [h1]
        _ = b.num * ι.liftFPS c.den.val * ι.liftFPS a.den.val := by
            rw [FPS.mul_assoc, FPS.mul_comm (ι.liftFPS a.den.val), ← FPS.mul_assoc]
        _ = c.num * ι.liftFPS b.den.val * ι.liftFPS a.den.val := by rw [h2]
        _ = c.num * ι.liftFPS a.den.val * ι.liftFPS b.den.val := by
            rw [FPS.mul_assoc, FPS.mul_comm (ι.liftFPS b.den.val), ← FPS.mul_assoc]
    rw [e1, AbGroup.add_neg]
  rcases FPS.mul_eq_zero h with h0 | hb
  · exact AbGroup.sub_eq_zero.mp h0
  · exact absurd hb hbd

def fpsLocSetoid {F K : Type} [Field F] [Field K] (ι : FieldHom F K) : Setoid (FPSLocPre ι) where
  r := FPSLocRel ι
  iseqv := ⟨FPSLocRel.refl ι, FPSLocRel.symm ι, FPSLocRel.trans ι⟩

def FPSLoc {F K : Type} [Field F] [Field K] (ι : FieldHom F K) : Type :=
  Quotient (fpsLocSetoid ι)

namespace FPSLoc

variable {F K : Type} [Field F] [Field K] {ι : FieldHom F K}

def mk (num : FPS K) (den : Poly F) (hden : den ≠ 0) : FPSLoc ι :=
  Quotient.mk (fpsLocSetoid ι) ⟨num, den, hden⟩

def ofFPS (f : FPS K) : FPSLoc ι := mk f 1 (Ne.symm Poly.zero_ne_one)

def addPre (a b : FPSLocPre ι) : FPSLocPre ι :=
  ⟨a.num * ι.liftFPS b.den.val + b.num * ι.liftFPS a.den.val,
   a.den * b.den, Poly.mul_ne_zero a.hden b.hden⟩

def negPre (a : FPSLocPre ι) : FPSLocPre ι := ⟨-a.num, a.den, a.hden⟩

def mulPre (a b : FPSLocPre ι) : FPSLocPre ι :=
  ⟨a.num * b.num, a.den * b.den, Poly.mul_ne_zero a.hden b.hden⟩

def smulPre (r : RFPre F) (a : FPSLocPre ι) : FPSLocPre ι :=
  ⟨ι.liftFPS r.num.val * a.num, r.den * a.den, Poly.mul_ne_zero r.hden a.hden⟩

theorem add_resp {a1 b1 a2 b2 : FPSLocPre ι}
    (ha : FPSLocRel ι a1 a2) (hb : FPSLocRel ι b1 b2) :
    FPSLocRel ι (addPre a1 b1) (addPre a2 b2) := by
  unfold FPSLocRel addPre at *
  show (a1.num * ι.liftFPS b1.den.val + b1.num * ι.liftFPS a1.den.val) * ι.liftFPS (a2.den.val * b2.den.val)
     = (a2.num * ι.liftFPS b2.den.val + b2.num * ι.liftFPS a2.den.val) * ι.liftFPS (a1.den.val * b1.den.val)
  simp only [ι.liftFPS_mul, FPS.right_distrib]
  congr 1
  · calc a1.num * ι.liftFPS b1.den.val * (ι.liftFPS a2.den.val * ι.liftFPS b2.den.val)
        = (a1.num * ι.liftFPS a2.den.val) * (ι.liftFPS b1.den.val * ι.liftFPS b2.den.val) := FPS.mul4 _ _ _ _
      _ = (a2.num * ι.liftFPS a1.den.val) * (ι.liftFPS b2.den.val * ι.liftFPS b1.den.val) := by
          rw [ha, FPS.mul_comm (ι.liftFPS b1.den.val)]
      _ = a2.num * ι.liftFPS b2.den.val * (ι.liftFPS a1.den.val * ι.liftFPS b1.den.val) := FPS.mul4 _ _ _ _
  · calc b1.num * ι.liftFPS a1.den.val * (ι.liftFPS a2.den.val * ι.liftFPS b2.den.val)
        = (b1.num * ι.liftFPS b2.den.val) * (ι.liftFPS a1.den.val * ι.liftFPS a2.den.val) := by
          rw [FPS.mul_comm (ι.liftFPS a2.den.val)]; exact FPS.mul4 _ _ _ _
      _ = (b2.num * ι.liftFPS b1.den.val) * (ι.liftFPS a2.den.val * ι.liftFPS a1.den.val) := by
          rw [hb, FPS.mul_comm (ι.liftFPS a1.den.val)]
      _ = b2.num * ι.liftFPS a2.den.val * (ι.liftFPS a1.den.val * ι.liftFPS b1.den.val) := by
          rw [FPS.mul_comm (ι.liftFPS a1.den.val)]; exact FPS.mul4 _ _ _ _

theorem neg_resp {a b : FPSLocPre ι} (h : FPSLocRel ι a b) : FPSLocRel ι (negPre a) (negPre b) := by
  unfold FPSLocRel negPre at *; simp only [FPS.neg_mul]; exact congrArg (- ·) h

theorem smul_resp {r1 r2 : RFPre F} {a1 a2 : FPSLocPre ι}
    (hr : RFRel r1 r2) (ha : FPSLocRel ι a1 a2) :
    FPSLocRel ι (smulPre r1 a1) (smulPre r2 a2) := by
  unfold FPSLocRel smulPre RFRel at *
  show (ι.liftFPS r1.num.val * a1.num) * ι.liftFPS (r2.den.val * a2.den.val)
     = (ι.liftFPS r2.num.val * a2.num) * ι.liftFPS (r1.den.val * a1.den.val)
  have hr' : ι.liftFPS r1.num.val * ι.liftFPS r2.den.val = ι.liftFPS r2.num.val * ι.liftFPS r1.den.val := by
    rw [← ι.liftFPS_mul, ← ι.liftFPS_mul]
    exact congrArg ι.liftFPS (congrArg Subtype.val hr)
  simp only [ι.liftFPS_mul]
  calc ι.liftFPS r1.num.val * a1.num * (ι.liftFPS r2.den.val * ι.liftFPS a2.den.val)
      = (ι.liftFPS r1.num.val * ι.liftFPS r2.den.val) * (a1.num * ι.liftFPS a2.den.val) := FPS.mul4 _ _ _ _
    _ = (ι.liftFPS r2.num.val * ι.liftFPS r1.den.val) * (a2.num * ι.liftFPS a1.den.val) := by rw [hr', ha]
    _ = ι.liftFPS r2.num.val * a2.num * (ι.liftFPS r1.den.val * ι.liftFPS a1.den.val) := FPS.mul4 _ _ _ _

def add : FPSLoc ι → FPSLoc ι → FPSLoc ι :=
  Quotient.lift₂ (fun a b => Quotient.mk (fpsLocSetoid ι) (addPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_resp ha hb))
def neg : FPSLoc ι → FPSLoc ι :=
  Quotient.lift (fun a => Quotient.mk (fpsLocSetoid ι) (negPre a))
    (fun _ _ h => Quotient.sound (neg_resp h))
def smul : RatFunc F → FPSLoc ι → FPSLoc ι :=
  Quotient.lift₂ (fun r a => Quotient.mk (fpsLocSetoid ι) (smulPre r a))
    (fun _ _ _ _ hr ha => Quotient.sound (smul_resp hr ha))

instance : Zero (FPSLoc ι) := ⟨ofFPS 0⟩
instance : Add (FPSLoc ι) := ⟨add⟩
instance : Neg (FPSLoc ι) := ⟨neg⟩
instance : Sub (FPSLoc ι) := ⟨fun a b => add a (neg b)⟩

instance : AbGroup (FPSLoc ι) where
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel addPre
    show (x.num * ι.liftFPS y.den.val + y.num * ι.liftFPS x.den.val) * ι.liftFPS (y.den.val * x.den.val)
       = (y.num * ι.liftFPS x.den.val + x.num * ι.liftFPS y.den.val) * ι.liftFPS (x.den.val * y.den.val)
    rw [AbGroup.add_comm (x.num * _), FPS.mul_comm y.den.val x.den.val]
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel addPre
    show ((x.num * ι.liftFPS y.den.val + y.num * ι.liftFPS x.den.val) * ι.liftFPS z.den.val +
          z.num * ι.liftFPS (x.den.val * y.den.val)) * ι.liftFPS (x.den.val * (y.den.val * z.den.val))
       = (x.num * ι.liftFPS (y.den.val * z.den.val) +
          (y.num * ι.liftFPS z.den.val + z.num * ι.liftFPS y.den.val) * ι.liftFPS x.den.val) *
         ι.liftFPS ((x.den.val * y.den.val) * z.den.val)
    simp only [ι.liftFPS_mul, FPS.mul_assoc]
    congr 1
    rw [FPS.right_distrib, FPS.right_distrib, AbGroup.add_assoc, FPS.mul_assoc, FPS.mul_assoc]
    congr 1
    rw [FPS.mul_assoc y.num, FPS.mul_comm (ι.liftFPS x.den.val) (ι.liftFPS z.den.val),
        ← FPS.mul_assoc y.num (ι.liftFPS z.den.val), FPS.mul_comm (ι.liftFPS x.den.val) (ι.liftFPS y.den.val),
        FPS.mul_assoc z.num (ι.liftFPS y.den.val)]
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel addPre
    show (0 * ι.liftFPS x.den.val + x.num * ι.liftFPS (1 : Poly F).val) * ι.liftFPS x.den.val
       = x.num * ι.liftFPS ((1 : Poly F).val * x.den.val)
    simp only [Poly.val_one, FPS.zero_mul, AbGroup.zero_add, ι.liftFPS_one, FPS.mul_one, FPS.one_mul]
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel addPre negPre
    show (x.num * ι.liftFPS x.den.val + -x.num * ι.liftFPS x.den.val) * ι.liftFPS (1 : Poly F).val
       = 0 * ι.liftFPS (x.den.val * x.den.val)
    simp only [FPS.neg_mul, AbGroup.add_neg, FPS.zero_mul]
  sub_eq _ _ := rfl

noncomputable instance : VecSpace (RatFunc F) (FPSLoc ι) where
  smul := smul
  smul_add r u v := by
    induction r using Quotient.ind with | _ x =>
    induction u using Quotient.ind with | _ y =>
    induction v using Quotient.ind with | _ z =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel smulPre addPre
    show (ι.liftFPS x.num.val * (y.num * ι.liftFPS z.den.val + z.num * ι.liftFPS y.den.val)) *
           ι.liftFPS ((x.den.val * y.den.val) * (x.den.val * z.den.val))
       = ((ι.liftFPS x.num.val * y.num) * ι.liftFPS (x.den.val * z.den.val) +
          (ι.liftFPS x.num.val * z.num) * ι.liftFPS (x.den.val * y.den.val)) *
           ι.liftFPS (x.den.val * (y.den.val * z.den.val))
    simp only [ι.liftFPS_mul, FPS.left_distrib, FPS.right_distrib]
    let xn := ι.liftFPS x.num.val
    let xd := ι.liftFPS x.den.val
    let yd := ι.liftFPS y.den.val
    let zd := ι.liftFPS z.den.val
    change xn * (y.num * zd) * (xd * yd * (xd * zd)) + xn * (z.num * yd) * (xd * yd * (xd * zd))
         = xn * y.num * (xd * zd) * (xd * (yd * zd)) + xn * z.num * (xd * yd) * (xd * (yd * zd))
    congr 1
    · rw [← FPS.mul_assoc xn y.num zd, FPS.mul_assoc (xn * y.num) zd, FPS.mul_assoc (xn * y.num) (xd * zd)]
      congr 1
      calc zd * (xd * yd * (xd * zd))
          = (xd * zd) * (zd * (xd * yd)) := by
            rw [FPS.mul_comm zd, FPS.mul_assoc, FPS.mul_comm (xd * yd), FPS.mul_assoc (xd * zd)]
        _ = (xd * zd) * (xd * (yd * zd)) := by congr 1; rw [FPS.mul_comm zd, FPS.mul_assoc]
    · rw [← FPS.mul_assoc xn z.num yd, FPS.mul_assoc (xn * z.num) yd, FPS.mul_assoc (xn * z.num) (xd * yd)]
      congr 1
      calc yd * (xd * yd * (xd * zd))
          = (xd * yd) * (yd * (xd * zd)) := by rw [FPS.mul_comm yd, FPS.mul_assoc, FPS.mul_comm (xd * zd) yd]
        _ = (xd * yd) * (xd * (yd * zd)) := by congr 1; rw [← FPS.mul_assoc, FPS.mul_comm yd xd, FPS.mul_assoc]
  add_smul r s v := by
    induction r using Quotient.ind with | _ x =>
    induction s using Quotient.ind with | _ y =>
    induction v using Quotient.ind with | _ z =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel smulPre RatFunc.addPre addPre
    show (ι.liftFPS (x.num.val * y.den.val + y.num.val * x.den.val) * z.num) *
           ι.liftFPS ((x.den.val * z.den.val) * (y.den.val * z.den.val))
       = ((ι.liftFPS x.num.val * z.num) * ι.liftFPS (y.den.val * z.den.val) +
          (ι.liftFPS y.num.val * z.num) * ι.liftFPS (x.den.val * z.den.val)) *
           ι.liftFPS ((x.den.val * y.den.val) * z.den.val)
    simp only [ι.liftFPS_add, ι.liftFPS_mul, FPS.right_distrib]
    let xn := ι.liftFPS x.num.val
    let yn := ι.liftFPS y.num.val
    let xd := ι.liftFPS x.den.val
    let yd := ι.liftFPS y.den.val
    let zd := ι.liftFPS z.den.val
    change xn * yd * z.num * (xd * zd * (yd * zd)) + yn * xd * z.num * (xd * zd * (yd * zd))
         = xn * z.num * (yd * zd) * (xd * yd * zd) + yn * z.num * (xd * zd) * (xd * yd * zd)
    congr 1
    · rw [FPS.mul_assoc xn yd z.num, FPS.mul_comm yd z.num, ← FPS.mul_assoc xn z.num yd,
          FPS.mul_assoc (xn * z.num) yd, FPS.mul_assoc (xn * z.num) (yd * zd)]
      congr 1
      calc yd * (xd * zd * (yd * zd))
          = (yd * zd) * (yd * (xd * zd)) := by
            rw [FPS.mul_comm yd, FPS.mul_assoc, FPS.mul_comm (xd * zd), FPS.mul_assoc (yd * zd)]
        _ = (yd * zd) * (xd * yd * zd) := by congr 1; rw [← FPS.mul_assoc, FPS.mul_comm yd xd]
    · rw [FPS.mul_assoc yn xd z.num, FPS.mul_comm xd z.num, ← FPS.mul_assoc yn z.num xd,
          FPS.mul_assoc (yn * z.num) xd, FPS.mul_assoc (yn * z.num) (xd * zd)]
      congr 1
      calc xd * (xd * zd * (yd * zd))
          = (xd * zd) * (xd * (yd * zd)) := by rw [FPS.mul_comm xd, FPS.mul_assoc, FPS.mul_comm (yd * zd) xd]
        _ = (xd * zd) * (xd * yd * zd) := by congr 1; rw [← FPS.mul_assoc]
  mul_smul r s v := by
    induction r using Quotient.ind with | _ x =>
    induction s using Quotient.ind with | _ y =>
    induction v using Quotient.ind with | _ z =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel smulPre RatFunc.mulPre
    show (ι.liftFPS (x.num.val * y.num.val) * z.num) * ι.liftFPS (x.den.val * (y.den.val * z.den.val))
       = (ι.liftFPS x.num.val * (ι.liftFPS y.num.val * z.num)) * ι.liftFPS ((x.den.val * y.den.val) * z.den.val)
    simp only [ι.liftFPS_mul, FPS.mul_assoc]
  one_smul v := by
    induction v using Quotient.ind with | _ x =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel smulPre
    show (ι.liftFPS (1 : Poly F).val * x.num) * ι.liftFPS x.den.val
       = x.num * ι.liftFPS ((1 : Poly F).val * x.den.val)
    simp only [Poly.val_one, ι.liftFPS_one, FPS.one_mul]

theorem ofFPS_add (f g : FPS K) : ofFPS (ι := ι) (f + g) = ofFPS f + ofFPS g := by
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel addPre
  show (f + g) * ι.liftFPS ((1 : Poly F).val * (1 : Poly F).val)
     = (f * ι.liftFPS (1 : Poly F).val + g * ι.liftFPS (1 : Poly F).val) * ι.liftFPS (1 : Poly F).val
  simp only [Poly.val_one, ι.liftFPS_one, FPS.mul_one]

theorem ofFPS_smul_poly (p : Poly F) (f : FPS K) :
    VecSpace.smul (RatFunc.ofPoly p) (ofFPS (ι := ι) f) = ofFPS (ι.liftFPS p.val * f) := by
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel smulPre
  show (ι.liftFPS p.val * f) * ι.liftFPS (1 : Poly F).val
     = (ι.liftFPS p.val * f) * ι.liftFPS ((1 : Poly F).val * (1 : Poly F).val)
  simp only [Poly.val_one, ι.liftFPS_one, FPS.mul_one]

theorem ofFPS_eq_zero {f : FPS K} (h : ofFPS (ι := ι) f = 0) : f = 0 := by
  have hr : FPSLocRel ι ⟨f, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ :=
    Quotient.exact h
  unfold FPSLocRel at hr
  simp only [Poly.val_one, ι.liftFPS_one, FPS.mul_one] at hr
  exact hr

theorem ofFPS_finSum (n : Nat) (f : Nat → FPS K) :
    ofFPS (ι := ι) (finSum n f) = finSum n (fun i => ofFPS (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ofFPS_add, ih]

end FPSLoc

/-! ## Section 5c: `IsRat` and `IsAlg` and Universal Algebraicity Criterion -/

def IsRat (f : FPS Q) : Prop :=
  ∃ A B : Poly Q, B ≠ 0 ∧ B.val * f = A.val

def IsAlg (f : FPS Q) : Prop :=
  ∃ (d : Nat) (p : Nat → Poly Q), p d ≠ 0 ∧
    finSum (d + 1) (fun i => (p i).val * FPS.pow f i) = 0

/-- Clearing denominators of a `RatFunc Q`-linear combination of `ofFPS (liftFPS f^i)`. -/
theorem clear_den_ratFunc (n : Nat) (c : Nat → RatFunc Q) :
    ∃ (D : Poly Q) (p : Nat → Poly Q), D ≠ 0 ∧
      ∀ i, i < n → c i * RatFunc.ofPoly D = RatFunc.ofPoly (p i) := by
  induction n with
  | zero => exact ⟨1, fun _ => 0, Ne.symm Poly.zero_ne_one, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨D, p, hD, hp⟩ := ih
    obtain ⟨⟨num, den, hden⟩, hc⟩ := Quotient.exists_rep (c n)
    refine ⟨D * den, fun i => if i < n then p i * den else num * D,
            Poly.mul_ne_zero hD hden, ?_⟩
    intro i hi
    by_cases hin : i < n
    · simp only [hin, ↓reduceIte]
      have hof : RatFunc.ofPoly (D * den) = RatFunc.ofPoly D * RatFunc.ofPoly den := by
        apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.mulPre; simp [Poly.mul_one]
      have hof2 : RatFunc.ofPoly (p i * den) = RatFunc.ofPoly (p i) * RatFunc.ofPoly den := by
        apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.mulPre; simp [Poly.mul_one]
      rw [hof, hof2, ← Field.mul_assoc, hp i hin]
    · have hieq : i = n := by omega
      subst hieq
      simp only [Nat.lt_irrefl, ↓reduceIte, ← hc]
      apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.mulPre
      simp only [Poly.mul_one]
      rw [Poly.mul_assoc, Poly.mul_comm D den, ← Poly.mul_assoc num den D,
          Poly.mul_comm num den, Poly.mul_assoc den num D, Poly.mul_comm den (num * D)]

/-- Universal algebraicity criterion: if all powers `f^k` (for `k ≤ N`) lie in the
    `RatFunc Q`-span of `N` vectors in `FPSLoc ι`, then `IsAlg f`. -/
theorem isAlg_of_powers_in_fin_span {K : Type} [Field K] (ι : FieldHom Q K)
    (f : FPS Q) (N : Nat) (w : Nat → FPSLoc ι)
    (hspan : ∀ k, k < N + 1 →
      ∃ a : Nat → RatFunc Q,
        FPSLoc.ofFPS (ι := ι) (ι.liftFPS (FPS.pow f k))
        = finSum N (fun j => VecSpace.smul (a j) (w j))) :
    IsAlg f := by
  obtain ⟨c, ⟨i0, hi0, hc0⟩, hsum⟩ :=
    VecSpace.lin_dep N w (fun k => FPSLoc.ofFPS (ι := ι) (ι.liftFPS (FPS.pow f k))) hspan
  obtain ⟨D, p, hD, hp⟩ := clear_den_ratFunc (N + 1) c
  have hD_ne : (RatFunc.ofPoly D : RatFunc Q) ≠ 0 := by
    intro h0
    have hr : RFRel ⟨D, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ :=
      Quotient.exact h0
    unfold RFRel at hr; simp only [Poly.mul_one] at hr
    exact hD hr
  -- Multiply hsum by ofPoly D
  have hsumD : finSum (N + 1) (fun i =>
      FPSLoc.ofFPS (ι := ι) (ι.liftFPS ((p i).val * FPS.pow f i))) = 0 := by
    have h1 : VecSpace.smul (RatFunc.ofPoly D)
        (finSum (N + 1) (fun i => VecSpace.smul (c i) (FPSLoc.ofFPS (ι := ι) (ι.liftFPS (FPS.pow f i))))) = 0 := by
      rw [hsum, VecSpace.smul_zero]
    rw [VecSpace.smul_finSum] at h1
    rw [← h1]
    apply AbGroup.finSum_congr
    intro i hi
    rw [← VecSpace.mul_smul, Field.mul_comm (RatFunc.ofPoly D) (c i), hp i hi,
        FPSLoc.ofFPS_smul_poly, ι.liftFPS_mul]
  rw [← FPSLoc.ofFPS_finSum, ← ι.liftFPS_finSum] at hsumD
  have hf0 : finSum (N + 1) (fun i => (p i).val * FPS.pow f i) = 0 :=
    ι.liftFPS_inj (by rw [FPSLoc.ofFPS_eq_zero hsumD, ι.liftFPS_zero])
  have hp_ne : p i0 ≠ 0 := by
    intro h0
    have := hp i0 hi0
    rw [h0] at this
    rcases Field.mul_eq_zero this with hc | hD0
    · exact hc0 hc
    · exact hD_ne hD0
  -- Find largest d ≤ N with p d ≠ 0
  have hex_max : ∃ d, d ≤ N ∧ p d ≠ 0 ∧ ∀ j, d < j → j < N + 1 → p j = 0 := by
    suffices ∀ m, (∃ i, i ≤ m ∧ p i ≠ 0) → ∃ d, d ≤ m ∧ p d ≠ 0 ∧ ∀ j, d < j → j ≤ m → p j = 0 by
      obtain ⟨d, hd, hpd, hmax⟩ := this N ⟨i0, by omega, hp_ne⟩
      exact ⟨d, hd, hpd, fun j hj1 hj2 => hmax j hj1 (by omega)⟩
    intro m
    induction m with
    | zero =>
      rintro ⟨i, hi, hpi⟩
      have hi0' : i = 0 := by omega
      subst hi0'
      exact ⟨0, Nat.le_refl 0, hpi, fun _ h1 h2 => by omega⟩
    | succ m ih =>
      rintro ⟨i, hi, hpi⟩
      by_cases htop : p (m + 1) ≠ 0
      · exact ⟨m + 1, Nat.le_refl _, htop, fun _ h1 h2 => by omega⟩
      · have htop0 : p (m + 1) = 0 := Classical.byContradiction htop
        have hprev : ∃ k, k ≤ m ∧ p k ≠ 0 := ⟨i, by
          by_cases him : i = m + 1
          · subst him; exact absurd htop0 hpi
          · omega, hpi⟩
        obtain ⟨d, hd, hpd, hmax⟩ := ih hprev
        refine ⟨d, by omega, hpd, fun j hj1 hj2 => ?_⟩
        by_cases hjm : j = m + 1
        · rw [hjm]; exact htop0
        · exact hmax j hj1 (by omega)
  obtain ⟨d, hdN, hpd, hmax⟩ := hex_max
  refine ⟨d, p, hpd, ?_⟩
  -- finSum (d + 1) equals finSum (N + 1) because p j = 0 for j > d
  have htrunc : ∀ m, d < m → m ≤ N + 1 →
      finSum m (fun i => (p i).val * FPS.pow f i) = finSum (d + 1) (fun i => (p i).val * FPS.pow f i) := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m ihm =>
      intro h1 h2
      by_cases hmd : m = d
      · subst hmd; rfl
      · show finSum m _ + (p m).val * FPS.pow f m = _
        have hpm : p m = 0 := hmax m (by omega) (by omega)
        rw [hpm, show (0 : Poly Q).val = 0 from rfl, FPS.zero_mul, AbGroup.add_zero]
        exact ihm (by omega) (by omega)
  rw [← htrunc (N + 1) (by omega) (Nat.le_refl _)]
  exact hf0

/-! ## Section 6a: `powSubst`, `contract`, `apExtract`, `IsRat` Closure, and `isRat_of_isAlg_xDeriv` -/

namespace FPS

variable {F : Type} [Field F]

def powSubst (m : Nat) (f : FPS F) : FPS F :=
  fun n => if m ∣ n then f (n / m) else 0

def contract (m : Nat) (f : FPS F) : FPS F :=
  fun k => f (m * k)

def apExtract (m a : Nat) (f : FPS F) : FPS F :=
  fun n => if n % m = a then f n else 0

theorem powSubst_add (m : Nat) (f g : FPS F) :
    powSubst m (f + g) = powSubst m f + powSubst m g := by
  funext n
  show (if m ∣ n then f (n / m) + g (n / m) else 0)
     = (if m ∣ n then f (n / m) else 0) + (if m ∣ n then g (n / m) else 0)
  by_cases h : m ∣ n
  · simp [h]
  · simp [h, Field.add_zero]

theorem powSubst_zero (m : Nat) : powSubst m (0 : FPS F) = 0 := by
  funext n; unfold powSubst; split <;> rfl

theorem powSubst_one {m : Nat} (hm : 0 < m) : powSubst m (1 : FPS F) = 1 := by
  funext n; unfold powSubst
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left (Nat.dvd_zero m), Nat.zero_div]
  · have hnd : ¬ (n = 0) := hn
    show (if m ∣ n then (if n / m = 0 then (1 : F) else 0) else 0) = if n = 0 then 1 else 0
    rw [ite_eq_right hnd]
    by_cases hd : m ∣ n
    · rw [ite_eq_left hd]
      have hpos : n / m ≠ 0 := by
        obtain ⟨k, hk⟩ := hd
        have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; exact hn hk
        rw [hk, Nat.mul_div_cancel_left k hm]; exact hk0
      exact ite_eq_right hpos
    · exact ite_eq_right hd

theorem powSubst_mul {m : Nat} (hm : 0 < m) (f g : FPS F) :
    powSubst m (f * g) = powSubst m f * powSubst m g := by
  funext n
  show (if m ∣ n then finSum (n / m + 1) (fun i => f i * g (n / m - i)) else 0)
     = finSum (n + 1) (fun i => (if m ∣ i then f (i / m) else 0) * (if m ∣ (n - i) then g ((n - i) / m) else 0))
  by_cases hd : m ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hm]
    -- Show sum_{i ≤ m*q} (if m|i ∧ m|(m*q-i) then ...) = sum_{j ≤ q} f j * g (q - j)
    -- Prove generally for any φ : Nat → F: sum_{i < m*q + 1} (if m|i then φ (i/m) else 0) = sum_{j < q+1} φ j
    have hsum_dvd : ∀ (r : Nat) (φ : Nat → F),
        finSum (m * r + 1) (fun i => if m ∣ i then φ (i / m) else 0) = finSum (r + 1) φ := by
      intro r φ
      induction r with
      | zero =>
        simp [finSum, Nat.dvd_zero, Nat.zero_div]
      | succ r ihr =>
        have hstep : ∀ t, t ≤ m →
            finSum (m * r + 1 + t) (fun i => if m ∣ i then φ (i / m) else 0)
            = finSum (m * r + 1) (fun i => if m ∣ i then φ (i / m) else 0)
              + (if t = m then φ (r + 1) else 0) := by
          intro t
          induction t with
          | zero =>
            intro _
            have hne : (0 : Nat) ≠ m := by omega
            simp [hne, AbGroup.add_zero]
          | succ t iht =>
            intro ht
            have hlt : t < m := by omega
            have hne : t ≠ m := by omega
            show finSum (m * r + 1 + t) _ + (if m ∣ (m * r + 1 + t) then φ ((m * r + 1 + t) / m) else 0) = _
            rw [iht (by omega), ite_eq_right hne, AbGroup.add_zero]
            by_cases htm : t + 1 = m
            · rw [ite_eq_left htm]
              have heq : m * r + 1 + t = m * (r + 1) := by rw [Nat.mul_succ]; omega
              rw [heq, ite_eq_left (Nat.dvd_mul_right m (r + 1)), Nat.mul_div_cancel_left (r + 1) hm]
            · rw [ite_eq_right htm, AbGroup.add_zero]
              have hnd : ¬ (m ∣ (m * r + 1 + t)) := by
                intro ⟨k, hk⟩
                have : 1 + t < m := by omega
                have h1 : (m * r + (1 + t)) % m = 0 := by
                  have : m * r + (1 + t) = m * k := by omega
                  rw [this, Nat.mul_mod_right]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt this] at h1
                omega
              rw [ite_eq_right hnd, AbGroup.add_zero]
        have h1 := hstep m (Nat.le_refl m)
        have hm1 : m * (r + 1) + 1 = m * r + 1 + m := by rw [Nat.mul_succ]; omega
        rw [hm1, h1, ite_eq_left rfl, ihr]
        rfl
    rw [← hsum_dvd q (fun j => f j * g (q - j))]
    apply AbGroup.finSum_congr
    intro i hi
    by_cases hdi : m ∣ i
    · have hd2 : m ∣ (m * q - i) := by
        obtain ⟨k, rfl⟩ := hdi
        refine ⟨q - k, ?_⟩
        rw [Nat.mul_sub_left_distrib]
      rw [ite_eq_left hdi, ite_eq_left hdi, ite_eq_left hd2]
      obtain ⟨k, rfl⟩ := hdi
      rw [Nat.mul_div_cancel_left k hm]
      have hsub : (m * q - m * k) / m = q - k := by
        rw [← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hm]
      rw [hsub]
    · rw [ite_eq_right hdi, ite_eq_right hdi, Field.zero_mul]
  · rw [ite_eq_right hd]
    symm
    rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i hi => by
      by_cases hdi : m ∣ i
      · have hnd2 : ¬ (m ∣ (n - i)) := by
          intro h2
          apply hd
          obtain ⟨k1, hk1⟩ := hdi
          obtain ⟨k2, hk2⟩ := h2
          exact ⟨k1 + k2, by rw [Nat.mul_add]; omega⟩
        rw [ite_eq_right hnd2, Field.mul_zero]
      · rw [ite_eq_right hdi, Field.zero_mul])]
    exact AbGroup.finSum_zero _

theorem powSubst_pow {m : Nat} (hm : 0 < m) (f : FPS F) (k : Nat) :
    powSubst m (pow f k) = pow (powSubst m f) k := by
  induction k with
  | zero => exact powSubst_one hm
  | succ k ih => simp only [pow, powSubst_mul hm, ih]

theorem contract_powSubst {m : Nat} (hm : 0 < m) (f : FPS F) :
    contract m (powSubst m f) = f := by
  funext k
  show (if m ∣ (m * k) then f ((m * k) / m) else 0) = f k
  rw [ite_eq_left (Nat.dvd_mul_right m k), Nat.mul_div_cancel_left k hm]

theorem contract_add (m : Nat) (f g : FPS F) :
    contract m (f + g) = contract m f + contract m g := rfl

theorem contract_zero (m : Nat) : contract m (0 : FPS F) = 0 := rfl

theorem apExtract_add (m a : Nat) (f g : FPS F) :
    apExtract m a (f + g) = apExtract m a f + apExtract m a g := by
  funext n
  show (if n % m = a then f n + g n else 0)
     = (if n % m = a then f n else 0) + (if n % m = a then g n else 0)
  by_cases h : n % m = a
  · simp [h]
  · simp [h, Field.add_zero]

theorem apExtract_powSubst_mul {m a : Nat} (c f : FPS F) :
    apExtract m a (powSubst m c * f) = powSubst m c * apExtract m a f := by
  funext n
  show (if n % m = a then finSum (n + 1) (fun i => (if m ∣ i then c (i / m) else 0) * f (n - i)) else 0)
     = finSum (n + 1) (fun i => (if m ∣ i then c (i / m) else 0) * (if (n - i) % m = a then f (n - i) else 0))
  by_cases hmod : n % m = a
  · rw [ite_eq_left hmod]
    apply AbGroup.finSum_congr
    intro i hi
    by_cases hdi : m ∣ i
    · rw [ite_eq_left hdi]
      have hsub_mod : (n - i) % m = a := by
        obtain ⟨k, rfl⟩ := hdi
        have hle : m * k ≤ n := by omega
        have hn : n = m * k + (n - m * k) := by omega
        have : n % m = (n - m * k) % m := by
          conv => lhs; rw [hn]
          exact Nat.mul_add_mod m k (n - m * k)
        omega
      rw [ite_eq_left hsub_mod]
    · rw [ite_eq_right hdi, Field.zero_mul, Field.zero_mul]
  · rw [ite_eq_right hmod]
    symm
    rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i hi => by
      by_cases hdi : m ∣ i
      · have hsub_ne : (n - i) % m ≠ a := by
          obtain ⟨k, rfl⟩ := hdi
          have hn : n = m * k + (n - m * k) := by omega
          have : n % m = (n - m * k) % m := by
            conv => lhs; rw [hn]
            exact Nat.mul_add_mod m k (n - m * k)
          omega
        rw [ite_eq_right hsub_ne, Field.mul_zero]
      · rw [ite_eq_right hdi, Field.zero_mul])]
    exact AbGroup.finSum_zero _

theorem contract_powSubst_mul {m : Nat} (hm : 0 < m) (c f : FPS F) :
    contract m (powSubst m c * f) = c * contract m f := by
  funext k
  have h1 : contract m (powSubst m c * f) k = contract m (apExtract m 0 (powSubst m c * f)) k := by
    show (powSubst m c * f) (m * k) = if (m * k) % m = 0 then (powSubst m c * f) (m * k) else 0
    rw [Nat.mul_mod_right, ite_eq_left rfl]
  rw [h1, apExtract_powSubst_mul]
  have hap : apExtract m 0 f = powSubst m (contract m f) := by
    funext n
    show (if n % m = 0 then f n else 0) = if m ∣ n then f (m * (n / m)) else 0
    by_cases hd : m ∣ n
    · have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [ite_eq_left hmod, ite_eq_left hd, Nat.mul_div_cancel' hd]
    · have hmod : n % m ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [ite_eq_right hmod, ite_eq_right hd]
  rw [hap, ← powSubst_mul hm, contract_powSubst hm]

end FPS

namespace Poly

variable {F : Type} [Field F]

def powSubst (m : Nat) (p : Poly F) : Poly F :=
  ⟨FPS.powSubst m p.val, by
    obtain ⟨d, hd⟩ := p.property
    refine ⟨m * d + 1, fun k hk => ?_⟩
    show (if m ∣ k then p.val (k / m) else 0) = 0
    by_cases hdk : m ∣ k
    · rw [ite_eq_left hdk]
      by_cases hm : m = 0
      · subst hm
        obtain ⟨t, ht⟩ := hdk; simp at ht; omega
      · have hle : d ≤ k / m := by
          obtain ⟨q, rfl⟩ := hdk
          rw [Nat.mul_div_cancel_left q (by omega)]
          have : m * d < m * q := by omega
          exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left this)
        exact hd (k / m) hle
    · exact ite_eq_right hdk⟩

def apExtract (m a : Nat) (p : Poly F) : Poly F :=
  ⟨FPS.apExtract m a p.val, by
    obtain ⟨d, hd⟩ := p.property
    refine ⟨d, fun k hk => ?_⟩
    show (if k % m = a then p.val k else 0) = 0
    split
    · exact hd k hk
    · rfl⟩

def contract (m : Nat) (hm : 0 < m) (p : Poly F) : Poly F :=
  ⟨FPS.contract m p.val, by
    obtain ⟨d, hd⟩ := p.property
    refine ⟨d, fun k hk => ?_⟩
    show p.val (m * k) = 0
    exact hd (m * k) (Nat.le_trans hk (Nat.le_mul_of_pos_left k hm))⟩

instance polyVecSpace : VecSpace F (Poly F) where
  smul := Poly.smul
  smul_add c u v := ext (funext fun n => Field.left_distrib c (u.val n) (v.val n))
  add_smul a b v := ext (funext fun n => Field.right_distrib a b (v.val n))
  mul_smul a b v := ext (funext fun n => Field.mul_assoc a b (v.val n))
  one_smul v := ext (funext fun n => Field.one_mul (v.val n))

/-- For any nonzero `B : Poly F` and `m ≥ 1`, there exists a nonzero `C : Poly F`
    and `Q : Poly F` such that `powSubst m C = Q * B`. -/
theorem exists_powSubst_mul_of_ne_zero {B : Poly F} (hB : B ≠ 0) {m : Nat} (hm : 0 < m) :
    ∃ C Q : Poly F, C ≠ 0 ∧ powSubst m C = Q * B := by
  by_cases hd0 : deg B = 0
  · -- B is a nonzero constant
    have hB0 : B.val 0 ≠ 0 := by have := (deg_spec hB).1; rw [hd0] at this; exact this
    have hBc : B = const (B.val 0) := eq_const_of_deg_zero hd0
    refine ⟨1, const (Field.inv (B.val 0)), Ne.symm zero_ne_one, ?_⟩
    apply ext
    show FPS.powSubst m (1 : Poly F).val = (const (Field.inv (B.val 0)) * B).val
    rw [Poly.val_one, FPS.powSubst_one hm, hBc]
    funext k
    cases k with
    | zero =>
      show (1 : F) = finSum 1 (fun i => (if i = 0 then Field.inv (B.val 0) else 0) * (if 0 - i = 0 then B.val 0 else 0))
      simp [finSum, AbGroup.zero_add, Field.inv_mul hB0]
    | succ k =>
      show (0 : F) = finSum (k + 2) (fun i => (if i = 0 then Field.inv (B.val 0) else 0) * (if k + 1 - i = 0 then B.val 0 else 0))
      rw [AbGroup.finSum_congr (g := fun _ => (0 : F)) (fun i _ => by
        by_cases hi : i = 0
        · subst hi; simp [Field.mul_zero]
        · simp [hi, Field.zero_mul])]
      exact (AbGroup.finSum_zero _).symm
  · -- deg B ≥ 1
    let d := deg B
    let qf : Nat → Poly F := fun k => Classical.choose (divMod hB (monom 1 (m * k)))
    let rf : Nat → Poly F := fun k => Classical.choose (Classical.choose_spec (divMod hB (monom 1 (m * k))))
    have hqr : ∀ k, monom (1 : F) (m * k) = qf k * B + rf k ∧ (rf k = 0 ∨ deg (rf k) < d) :=
      fun k => Classical.choose_spec (Classical.choose_spec (divMod hB (monom 1 (m * k))))
    have hspan : ∀ k, k < d + 1 →
        ∃ a : Nat → F, rf k = finSum d (fun j => VecSpace.smul (a j) (monom (1 : F) j)) := by
      intro k _
      refine ⟨fun j => (rf k).val j, ?_⟩
      apply ext; funext n
      have hfin : ∀ t (a : Nat → F),
          (finSum t (fun j => VecSpace.smul (a j) (monom (1 : F) j))).val n
          = if n < t then a n else 0 := by
        intro t a
        induction t with
        | zero => simp [finSum]; rfl
        | succ t iht =>
          show (finSum t (fun j => VecSpace.smul (a j) (monom (1 : F) j))).val n
               + (VecSpace.smul (a t) (monom (1 : F) t)).val n = if n < t + 1 then a n else 0
          change (finSum t (fun j => VecSpace.smul (a j) (monom (1 : F) j))).val n
               + a t * (if n = t then (1 : F) else 0) = if n < t + 1 then a n else 0
          rw [iht]
          by_cases hnt : n < t
          · have h1 : n ≠ t := by omega
            have h2 : n < t + 1 := by omega
            simp [hnt, h1, h2, Field.mul_zero, Field.add_zero]
          · by_cases hne : n = t
            · subst hne; simp [Field.mul_one, Field.zero_add]
            · have h1 : ¬ (n < t + 1) := by omega
              simp [hnt, hne, h1, Field.mul_zero, Field.add_zero]
      rw [hfin d (fun j => (rf k).val j)]
      by_cases hnd : n < d
      · rw [ite_eq_left hnd]
      · rw [ite_eq_right hnd]
        rcases (hqr k).2 with hr0 | hrdeg
        · rw [hr0]; rfl
        · by_cases hr0' : rf k = 0
          · rw [hr0']; rfl
          · exact (deg_spec hr0').2 n (by omega)
    obtain ⟨c, ⟨i0, hi0, hc0⟩, hsum_r⟩ := VecSpace.lin_dep d (fun j => monom (1 : F) j) rf hspan
    let C : Poly F := ⟨fun k => if k < d + 1 then c k else 0, ⟨d + 1, fun k hk => ite_eq_right (by omega)⟩⟩
    let Qp : Poly F := finSum (d + 1) (fun k => smul (c k) (qf k))
    have hC_ne : C ≠ 0 := by
      intro h0
      have := congrFun (congrArg Subtype.val h0) i0
      simp only [C, hi0, ↓reduceIte] at this
      exact hc0 this
    refine ⟨C, Qp, hC_ne, ?_⟩
    -- Show powSubst m C = finSum (d + 1) (fun k => smul (c k) (monom 1 (m * k)))
    have hLHS : powSubst m C = finSum (d + 1) (fun k => smul (c k) (monom (1 : F) (m * k))) := by
      apply ext; funext n
      have hfin : ∀ t, (finSum t (fun k => smul (c k) (monom (1 : F) (m * k)))).val n
          = if m ∣ n ∧ n / m < t then c (n / m) else 0 := by
        intro t
        induction t with
        | zero => simp [finSum]; rfl
        | succ t iht =>
          show (finSum t (fun k => smul (c k) (monom (1 : F) (m * k)))).val n
               + c t * (if n = m * t then (1 : F) else 0) = if m ∣ n ∧ n / m < t + 1 then c (n / m) else 0
          rw [iht]
          by_cases h1 : m ∣ n ∧ n / m < t
          · have h2 : m ∣ n ∧ n / m < t + 1 := ⟨h1.1, by omega⟩
            have hne : n ≠ m * t := by
              intro heq; subst heq; rw [Nat.mul_div_cancel_left t hm] at h1; omega
            simp [h1, h2, hne, Field.mul_zero, Field.add_zero]
          · by_cases heq : n = m * t
            · subst heq
              have hdvd : m ∣ (m * t) := Nat.dvd_mul_right m t
              have hdiv : (m * t) / m = t := Nat.mul_div_cancel_left t hm
              have h2 : m ∣ (m * t) ∧ (m * t) / m < t + 1 := ⟨hdvd, by omega⟩
              simp [h2, hdiv, Field.mul_one, Field.zero_add]
            · have h2 : ¬ (m ∣ n ∧ n / m < t + 1) := by
                rintro ⟨hdvd, hlt⟩
                have hge : t ≤ n / m := by
                  exact Classical.byContradiction fun h => h1 ⟨hdvd, by omega⟩
                have heq' : n / m = t := by omega
                apply heq
                rw [← heq', Nat.mul_div_cancel' hdvd]
              simp [h1, h2, heq, Field.mul_zero, Field.add_zero]
      rw [hfin (d + 1)]
      show (if m ∣ n then (if n / m < d + 1 then c (n / m) else 0) else 0)
         = if m ∣ n ∧ n / m < d + 1 then c (n / m) else 0
      by_cases hdvd : m ∣ n
      · by_cases hlt : n / m < d + 1
        · simp [hdvd, hlt]
        · simp [hdvd, hlt]
      · simp [hdvd]
    rw [hLHS]
    have hsplit : finSum (d + 1) (fun k => smul (c k) (monom (1 : F) (m * k)))
        = finSum (d + 1) (fun k => smul (c k) (qf k * B)) + finSum (d + 1) (fun k => smul (c k) (rf k)) := by
      rw [← AbGroup.finSum_add]
      apply AbGroup.finSum_congr
      intro k _
      rw [(hqr k).1]
      exact VecSpace.smul_add (c k) (qf k * B) (rf k)
    rw [hsplit]
    have hr0 : finSum (d + 1) (fun k => smul (c k) (rf k)) = 0 := hsum_r
    rw [hr0, AbGroup.add_zero]
    -- Show finSum (d + 1) (fun k => smul (c k) (qf k * B)) = Qp * B
    have hmul_sum : ∀ t (f : Nat → Poly F), finSum t (fun k => f k * B) = finSum t f * B := by
      intro t f
      induction t with
      | zero => simp [finSum, zero_mul]
      | succ t iht => simp only [finSum, right_distrib, iht]
    rw [← hmul_sum (d + 1) (fun k => smul (c k) (qf k))]
    apply AbGroup.finSum_congr
    intro k _
    apply ext; funext n
    show c k * finSum (n + 1) (fun i => (qf k).val i * B.val (n - i))
       = finSum (n + 1) (fun i => (c k * (qf k).val i) * B.val (n - i))
    rw [FPS.finSum_mul_left]
    apply AbGroup.finSum_congr; intro i _; exact (Field.mul_assoc _ _ _).symm

end Poly

namespace IsRat

theorem ofPoly {f : FPS Q} (hf : IsPoly f) : IsRat f :=
  ⟨⟨f, hf⟩, 1, Ne.symm Poly.zero_ne_one, by rw [Poly.val_one, FPS.one_mul]⟩

theorem zero : IsRat (0 : FPS Q) := ofPoly ⟨0, fun _ _ => rfl⟩

theorem add {f g : FPS Q} (hf : IsRat f) (hg : IsRat g) : IsRat (f + g) := by
  obtain ⟨Af, Bf, hBf, hfeq⟩ := hf
  obtain ⟨Ag, Bg, hBg, hgeq⟩ := hg
  refine ⟨Af * Bg + Ag * Bf, Bf * Bg, Poly.mul_ne_zero hBf hBg, ?_⟩
  show (Bf.val * Bg.val) * (f + g) = Af.val * Bg.val + Ag.val * Bf.val
  rw [FPS.left_distrib]
  congr 1
  · rw [FPS.mul_comm Bf.val Bg.val, FPS.mul_assoc, hfeq, FPS.mul_comm]
  · rw [FPS.mul_assoc, hgeq, FPS.mul_comm]

theorem neg {f : FPS Q} (hf : IsRat f) : IsRat (-f) := by
  obtain ⟨A, B, hB, heq⟩ := hf
  refine ⟨-A, B, hB, ?_⟩
  show B.val * (-f) = -(A.val)
  rw [FPS.mul_neg, heq]

theorem smul (c : Q) {f : FPS Q} (hf : IsRat f) : IsRat (FPS.smul c f) := by
  obtain ⟨A, B, hB, heq⟩ := hf
  refine ⟨Poly.smul c A, B, hB, ?_⟩
  rw [FPS.smul_eq_const_mul, ← FPS.mul_assoc, FPS.mul_comm B.val, FPS.mul_assoc, heq,
      ← FPS.smul_eq_const_mul]
  rfl

theorem xDeriv {f : FPS Q} (hf : IsRat f) : IsRat (FPS.xDeriv f) := by
  obtain ⟨A, B, hB, heq⟩ := hf
  refine ⟨B * Poly.xDeriv A - Poly.xDeriv B * A, B * B, Poly.mul_ne_zero hB hB, ?_⟩
  have h1 : FPS.xDeriv (B.val * f) = FPS.xDeriv A.val := congrArg FPS.xDeriv heq
  rw [FPS.xDeriv_mul] at h1
  -- B * (B * xDeriv f) = B * (xDeriv A - xDeriv B * f) = B * xDeriv A - xDeriv B * A
  show (B.val * B.val) * FPS.xDeriv f = B.val * FPS.xDeriv A.val + -(FPS.xDeriv B.val * A.val)
  have h2 : B.val * FPS.xDeriv f = FPS.xDeriv A.val + -(FPS.xDeriv B.val * f) := by
    apply AbGroup.add_left_cancel (a := FPS.xDeriv B.val * f)
    rw [h1, AbGroup.add_comm (FPS.xDeriv B.val * f) (FPS.xDeriv A.val + _),
        AbGroup.add_assoc, AbGroup.neg_add, AbGroup.add_zero]
  rw [FPS.mul_assoc, h2, FPS.left_distrib, FPS.mul_neg]
  congr 1; congr 1
  rw [← FPS.mul_assoc, FPS.mul_comm B.val (FPS.xDeriv B.val), FPS.mul_assoc, heq]

theorem toIsAlg {f : FPS Q} (hf : IsRat f) : IsAlg f := by
  obtain ⟨A, B, hB, heq⟩ := hf
  refine ⟨1, fun i => if i = 0 then -A else B, by simp [hB], ?_⟩
  show (0 : FPS Q) + (-A).val * 1 + B.val * (1 * f) = 0
  simp only [AbGroup.zero_add, FPS.mul_one, FPS.one_mul, heq]
  show -(A.val) + A.val = 0
  exact AbGroup.neg_add A.val

theorem powSubst {m : Nat} (hm : 0 < m) {f : FPS Q} (hf : IsRat f) : IsRat (FPS.powSubst m f) := by
  obtain ⟨A, B, hB, heq⟩ := hf
  have hBm : Poly.powSubst m B ≠ 0 := by
    intro h0; apply hB; apply Poly.ext
    rw [Poly.val_zero, ← FPS.contract_powSubst hm B.val]
    have h0' : FPS.powSubst m B.val = 0 := congrArg Subtype.val h0
    rw [h0']; rfl
  refine ⟨Poly.powSubst m A, Poly.powSubst m B, hBm, ?_⟩
  show FPS.powSubst m B.val * FPS.powSubst m f = FPS.powSubst m A.val
  rw [← FPS.powSubst_mul hm, heq]

theorem apExtract {m : Nat} (hm : 0 < m) (a : Nat) {f : FPS Q} (hf : IsRat f) :
    IsRat (FPS.apExtract m a f) := by
  obtain ⟨A, B, hB, heq⟩ := hf
  obtain ⟨C, Qp, hC, hCQ⟩ := Poly.exists_powSubst_mul_of_ne_zero hB hm
  have hCm : Poly.powSubst m C ≠ 0 := by
    intro h0; apply hC; apply Poly.ext
    rw [Poly.val_zero, ← FPS.contract_powSubst hm C.val]
    have h0' : FPS.powSubst m C.val = 0 := congrArg Subtype.val h0
    rw [h0']; rfl
  refine ⟨Poly.apExtract m a (Qp * A), Poly.powSubst m C, hCm, ?_⟩
  show FPS.powSubst m C.val * FPS.apExtract m a f = FPS.apExtract m a (Qp.val * A.val)
  rw [← FPS.apExtract_powSubst_mul]
  have hmul : FPS.powSubst m C.val * f = Qp.val * A.val := by
    have : (Poly.powSubst m C).val = (Qp * B).val := congrArg Subtype.val hCQ
    change (Poly.powSubst m C).val * f = Qp.val * A.val
    rw [this]
    show (Qp.val * B.val) * f = Qp.val * A.val
    rw [FPS.mul_assoc, heq]
  rw [hmul]

theorem contract {m : Nat} (hm : 0 < m) {f : FPS Q} (hf : IsRat f) :
    IsRat (FPS.contract m f) := by
  obtain ⟨A, B, hB, heq⟩ := hf
  obtain ⟨C, Qp, hC, hCQ⟩ := Poly.exists_powSubst_mul_of_ne_zero hB hm
  refine ⟨Poly.contract m hm (Qp * A), C, hC, ?_⟩
  show C.val * FPS.contract m f = FPS.contract m (Qp.val * A.val)
  rw [← FPS.contract_powSubst_mul hm]
  have hmul : FPS.powSubst m C.val * f = Qp.val * A.val := by
    have : (Poly.powSubst m C).val = (Qp * B).val := congrArg Subtype.val hCQ
    change (Poly.powSubst m C).val * f = Qp.val * A.val
    rw [this]
    show (Qp.val * B.val) * f = Qp.val * A.val
    rw [FPS.mul_assoc, heq]
  rw [hmul]

end IsRat

/-- If `U ∈ FPS Q` is algebraic over `Q(x)` and `x U'(x)` is rational, then `U` is rational. -/
theorem isRat_of_isAlg_xDeriv {U : FPS Q} (hU : IsAlg U) (hdU : IsRat (FPS.xDeriv U)) :
    IsRat U := by
  -- Pick minimal d such that ∃ p, p d ≠ 0 ∧ ∑_{i=0}^d p_i U^i = 0
  have hmin : ∃ d, (∃ p : Nat → Poly Q, p d ≠ 0 ∧ finSum (d + 1) (fun i => (p i).val * FPS.pow U i) = 0) ∧
      ∀ d', d' < d → ∀ q : Nat → Poly Q, q d' ≠ 0 → finSum (d' + 1) (fun i => (q i).val * FPS.pow U i) ≠ 0 := by
    obtain ⟨d0, p0, hp0, heq0⟩ := hU
    suffices ∀ m, (∃ d, d ≤ m ∧ ∃ p : Nat → Poly Q, p d ≠ 0 ∧ finSum (d + 1) (fun i => (p i).val * FPS.pow U i) = 0) →
        ∃ d, (∃ p : Nat → Poly Q, p d ≠ 0 ∧ finSum (d + 1) (fun i => (p i).val * FPS.pow U i) = 0) ∧
        ∀ d', d' < d → ∀ q : Nat → Poly Q, q d' ≠ 0 → finSum (d' + 1) (fun i => (q i).val * FPS.pow U i) ≠ 0 from
      this d0 ⟨d0, Nat.le_refl _, p0, hp0, heq0⟩
    intro m
    induction m with
    | zero =>
      rintro ⟨d, hd, h⟩
      have hd0' : d = 0 := by omega
      subst hd0'
      exact ⟨0, h, fun _ hlt => by omega⟩
    | succ m ih =>
      rintro ⟨d, hd, h⟩
      by_cases hprev : ∃ d', d' ≤ m ∧ ∃ p : Nat → Poly Q, p d' ≠ 0 ∧ finSum (d' + 1) (fun i => (p i).val * FPS.pow U i) = 0
      · exact ih hprev
      · have hdeq : d = m + 1 := Classical.byContradiction fun hne => hprev ⟨d, by omega, h⟩
        subst hdeq
        exact ⟨m + 1, h, fun d' hd' q hq heq' => hprev ⟨d', by omega, q, hq, heq'⟩⟩
  obtain ⟨d, ⟨p, hpd, hpeq⟩, hmin_d⟩ := hmin
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hpeq
      exact absurd (Poly.ext hpeq) hpd
    · omega
  obtain ⟨A, B, hB, hBU⟩ := hdU
  -- Differentiate hpeq with xDeriv and multiply by B
  have hx0 : FPS.xDeriv (finSum (d + 1) (fun i => (p i).val * FPS.pow U i)) = 0 := by
    rw [hpeq]; funext n; exact Field.mul_zero _
  have hx_finSum : ∀ n (f : Nat → FPS Q), FPS.xDeriv (finSum n f) = finSum n (fun i => FPS.xDeriv (f i)) := by
    intro n f; induction n with
    | zero => funext k; exact Field.mul_zero _
    | succ n ih => simp only [finSum, FPS.xDeriv_add, ih]
  rw [hx_finSum] at hx0
  -- Multiply by B.val and use B.val * xDeriv U = A.val
  have hBx0 : B.val * finSum (d + 1) (fun i => FPS.xDeriv ((p i).val * FPS.pow U i)) = 0 := by
    rw [hx0, FPS.mul_zero]
  have hmul_finSum : ∀ (c : FPS Q) n (f : Nat → FPS Q),
      c * finSum n f = finSum n (fun i => c * f i) := by
    intro c n f; induction n with
    | zero => exact FPS.mul_zero c
    | succ n ih => simp only [finSum, FPS.left_distrib, ih]
  rw [hmul_finSum] at hBx0
  -- Rewrite each term B * xDeriv (p_i * U^i) as (B * xDeriv p_i) * U^i + (i * p_i * A) * U^{i-1}
  -- So ∑_{i=0}^d r_i * U^i = 0 where r_i = B * xDeriv (p_i) + (i+1) * p_{i+1} * A (for i < d) and r_d = B * xDeriv (p_d)
  let r : Nat → Poly Q := fun i =>
    if i < d then B * Poly.xDeriv (p i) + Poly.smul (Field.ofNat (i + 1)) (p (i + 1) * A)
    else B * Poly.xDeriv (p d)
  have hr_eq : finSum (d + 1) (fun i => (r i).val * FPS.pow U i) = 0 := by
    rw [← hBx0]
    -- Expand LHS as sum of B * xDeriv(p_i) * U^i + sum_{i=0}^{d-1} (i+1) * p_{i+1} * A * U^i
    have h1 : finSum (d + 1) (fun i => (r i).val * FPS.pow U i)
        = finSum (d + 1) (fun i => (B * Poly.xDeriv (p i)).val * FPS.pow U i)
          + finSum d (fun i => (Poly.smul (Field.ofNat (i + 1)) (p (i + 1) * A)).val * FPS.pow U i) := by
      show finSum d (fun i => (r i).val * FPS.pow U i) + (r d).val * FPS.pow U d
         = (finSum d (fun i => (B * Poly.xDeriv (p i)).val * FPS.pow U i) + (B * Poly.xDeriv (p d)).val * FPS.pow U d)
           + finSum d (fun i => (Poly.smul (Field.ofNat (i + 1)) (p (i + 1) * A)).val * FPS.pow U i)
      have hrd : r d = B * Poly.xDeriv (p d) := by simp [r]
      rw [hrd, AbGroup.add_assoc (finSum d _), AbGroup.add_comm ((B * Poly.xDeriv (p d)).val * FPS.pow U d),
          ← AbGroup.add_assoc, ← AbGroup.finSum_add]
      congr 1
      apply AbGroup.finSum_congr
      intro i hi
      simp only [r, hi, ↓reduceIte]
      exact FPS.right_distrib _ _ _
    rw [h1]
    -- Expand RHS similarly
    have h2 : finSum (d + 1) (fun i => B.val * FPS.xDeriv ((p i).val * FPS.pow U i))
        = finSum (d + 1) (fun i => (B * Poly.xDeriv (p i)).val * FPS.pow U i)
          + finSum (d + 1) (fun i => B.val * ((p i).val * FPS.xDeriv (FPS.pow U i))) := by
      rw [← AbGroup.finSum_add]
      apply AbGroup.finSum_congr
      intro i _
      rw [FPS.xDeriv_mul, FPS.left_distrib]
      congr 1
      exact (FPS.mul_assoc _ _ _).symm
    rw [h2]
    congr 1
    -- Shift index in second sum: i = 0 term is 0 since xDeriv (U^0) = xDeriv 1 = 0
    have hshift : ∀ m (φ : Nat → FPS Q), φ 0 = 0 → finSum (m + 1) φ = finSum m (fun i => φ (i + 1)) := by
      intro m φ h0
      induction m with
      | zero => simp [finSum, h0, AbGroup.add_zero]
      | succ m ihm =>
        show finSum (m + 1) φ + φ (m + 1) = finSum m (fun i => φ (i + 1)) + φ (m + 1)
        rw [ihm]
    rw [hshift d (fun i => B.val * ((p i).val * FPS.xDeriv (FPS.pow U i))) (by
      have h10 : FPS.xDeriv (1 : FPS Q) = 0 := by
        funext k; cases k with
        | zero => exact Field.zero_mul _
        | succ k => show Field.ofNat (k + 1) * (0 : Q) = 0; exact Field.mul_zero _
      rw [FPS.pow_zero, h10, FPS.mul_zero, FPS.mul_zero])]
    apply AbGroup.finSum_congr
    intro i _
    rw [FPS.xDeriv_pow]
    show FPS.smul (Field.ofNat (i + 1)) ((p (i + 1)).val * A.val) * FPS.pow U i
       = B.val * ((p (i + 1)).val * FPS.smul (Field.ofNat (i + 1)) (FPS.pow U i * FPS.xDeriv U))
    simp only [FPS.smul_eq_const_mul]
    rw [← hBU]
    -- Both sides are const (ofNat (i+1)) * p(i+1) * B * U^i * xDeriv U
    calc FPS.const (Field.ofNat (i + 1)) * ((p (i + 1)).val * (B.val * FPS.xDeriv U)) * FPS.pow U i
        = FPS.const (Field.ofNat (i + 1)) * (p (i + 1)).val * (B.val * (FPS.xDeriv U * FPS.pow U i)) := by
          simp only [FPS.mul_assoc]
      _ = B.val * ((p (i + 1)).val * (FPS.const (Field.ofNat (i + 1)) * (FPS.pow U i * FPS.xDeriv U))) := by
          rw [FPS.mul_comm (FPS.xDeriv U) (FPS.pow U i),
              FPS.mul_comm (FPS.const (Field.ofNat (i + 1))) (p (i + 1)).val,
              FPS.mul_assoc (p (i + 1)).val,
              FPS.mul_comm (FPS.const (Field.ofNat (i + 1))) (B.val * (FPS.pow U i * FPS.xDeriv U)),
              FPS.mul_assoc B.val, FPS.mul_comm (FPS.pow U i * FPS.xDeriv U) (FPS.const _),
              ← FPS.mul_assoc (p (i + 1)).val, FPS.mul_comm (p (i + 1)).val B.val,
              FPS.mul_assoc B.val]
  -- Eliminate U^d: q_i = p d * r i - (B * xDeriv (p d)) * p i for i < d
  let q : Nat → Poly Q := fun i => p d * r i - (B * Poly.xDeriv (p d)) * p i
  have hq_sum : finSum d (fun i => (q i).val * FPS.pow U i) = 0 := by
    have hcomb : (p d).val * finSum (d + 1) (fun i => (r i).val * FPS.pow U i)
               - (B * Poly.xDeriv (p d)).val * finSum (d + 1) (fun i => (p i).val * FPS.pow U i) = 0 := by
      rw [hr_eq, hpeq, FPS.mul_zero, FPS.mul_zero, AbGroup.sub_self]
    rw [hmul_finSum, hmul_finSum] at hcomb
    have hsub_finSum : ∀ n (f g : Nat → FPS Q),
        finSum n f - finSum n g = finSum n (fun i => f i - g i) := by
      intro n f g
      rw [AbGroup.sub_eq, ← AbGroup.finSum_neg, ← AbGroup.finSum_add]
      apply AbGroup.finSum_congr; intro i _; rfl
    rw [hsub_finSum] at hcomb
    have htop0 : (p d).val * ((r d).val * FPS.pow U d) - (B * Poly.xDeriv (p d)).val * ((p d).val * FPS.pow U d) = 0 := by
      have hrd : r d = B * Poly.xDeriv (p d) := by simp [r]
      rw [hrd, ← FPS.mul_assoc, ← FPS.mul_assoc, FPS.mul_comm (p d).val, AbGroup.sub_self]
    show finSum d (fun i => (q i).val * FPS.pow U i) = 0
    have hcomb' : finSum d (fun i => (p d).val * ((r i).val * FPS.pow U i) - (B * Poly.xDeriv (p d)).val * ((p i).val * FPS.pow U i)) = 0 := by
      have : finSum (d + 1) (fun i => (p d).val * ((r i).val * FPS.pow U i) - (B * Poly.xDeriv (p d)).val * ((p i).val * FPS.pow U i))
           = finSum d (fun i => (p d).val * ((r i).val * FPS.pow U i) - (B * Poly.xDeriv (p d)).val * ((p i).val * FPS.pow U i))
             + ((p d).val * ((r d).val * FPS.pow U d) - (B * Poly.xDeriv (p d)).val * ((p d).val * FPS.pow U d)) := rfl
      rw [this, htop0, AbGroup.add_zero] at hcomb
      exact hcomb
    rw [← hcomb']
    apply AbGroup.finSum_congr
    intro i _
    show ((p d).val * (r i).val + -((B * Poly.xDeriv (p d)).val * (p i).val)) * FPS.pow U i
       = (p d).val * ((r i).val * FPS.pow U i) - (B * Poly.xDeriv (p d)).val * ((p i).val * FPS.pow U i)
    rw [FPS.right_distrib, FPS.neg_mul, FPS.mul_assoc, FPS.mul_assoc, AbGroup.sub_eq]
  -- By minimality of d, every q i (for i < d) MUST be 0!
  have hq_all0 : ∀ i, i < d → q i = 0 := by
    intro i hi
    exact Classical.byContradiction fun hne => by
      -- Find largest d' < d with q d' ≠ 0
      have hex : ∃ d', d' < d ∧ q d' ≠ 0 ∧ ∀ j, d' < j → j < d → q j = 0 := by
        suffices ∀ m, m < d → (∃ k, k ≤ m ∧ q k ≠ 0) → ∃ d', d' ≤ m ∧ q d' ≠ 0 ∧ ∀ j, d' < j → j ≤ m → q j = 0 by
          obtain ⟨d', hd', hqd', hmax⟩ := this (d - 1) (by omega) ⟨i, by omega, hne⟩
          exact ⟨d', by omega, hqd', fun j hj1 hj2 => hmax j hj1 (by omega)⟩
        intro m
        induction m with
        | zero =>
          intro _ ⟨k, hk, hqk⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨0, Nat.le_refl 0, hqk, fun _ h1 h2 => by omega⟩
        | succ m ihm =>
          intro hm ⟨k, hk, hqk⟩
          by_cases htop : q (m + 1) ≠ 0
          · exact ⟨m + 1, Nat.le_refl _, htop, fun _ h1 h2 => by omega⟩
          · have htop0 : q (m + 1) = 0 := Classical.byContradiction htop
            have hprev : ∃ j, j ≤ m ∧ q j ≠ 0 := ⟨k, by
              by_cases hkm : k = m + 1
              · subst hkm; exact absurd htop0 hqk
              · omega, hqk⟩
            obtain ⟨d', hd', hqd', hmax⟩ := ihm (by omega) hprev
            refine ⟨d', by omega, hqd', fun j hj1 hj2 => ?_⟩
            by_cases hjm : j = m + 1
            · rw [hjm]; exact htop0
            · exact hmax j hj1 (by omega)
      obtain ⟨d', hd', hqd', hmax⟩ := hex
      have htrunc : ∀ m, d' < m → m ≤ d →
          finSum m (fun j => (q j).val * FPS.pow U j) = finSum (d' + 1) (fun j => (q j).val * FPS.pow U j) := by
        intro m
        induction m with
        | zero => intro h1; omega
        | succ m ihm =>
          intro h1 h2
          by_cases hmd : m = d'
          · subst hmd; rfl
          · show finSum m _ + (q m).val * FPS.pow U m = _
            rw [hmax m (by omega) (by omega), Poly.val_zero, FPS.zero_mul, AbGroup.add_zero]
            exact ihm (by omega) (by omega)
      rw [htrunc d hd' (Nat.le_refl d)] at hq_sum
      exact hmin_d d' hd' q hqd' hq_sum
  -- In particular, q (d - 1) = 0!
  have hqd1 : q (d - 1) = 0 := hq_all0 (d - 1) (by omega)
  have hqd1_val : (p d).val * (B.val * FPS.xDeriv (p (d - 1)).val + FPS.smul (Field.ofNat d) ((p d).val * A.val))
                - (B.val * FPS.xDeriv (p d).val) * (p (d - 1)).val = 0 := by
    have hlt : d - 1 < d := by omega
    have hsub1 : d - 1 + 1 = d := by omega
    have h0 := congrArg Subtype.val hqd1
    simp only [q, r, hlt, ↓reduceIte, hsub1] at h0
    rw [AbGroup.sub_eq]
    exact h0
  -- Substitute A.val = B.val * xDeriv U and factor out B.val!
  let W : FPS Q := FPS.smul (Field.ofNat d) ((p d).val * U) + (p (d - 1)).val
  have hW_ratio : (p d).val * FPS.xDeriv W = FPS.xDeriv (p d).val * W := by
    have hB_factor : B.val * ((p d).val * FPS.xDeriv W - FPS.xDeriv (p d).val * W) = 0 := by
      -- Expand W and show this equals hqd1_val
      have hexp : B.val * ((p d).val * FPS.xDeriv W - FPS.xDeriv (p d).val * W)
          = (p d).val * (B.val * FPS.xDeriv (p (d - 1)).val + FPS.smul (Field.ofNat d) ((p d).val * (B.val * FPS.xDeriv U)))
            - (B.val * FPS.xDeriv (p d).val) * (p (d - 1)).val := by
        simp only [W, FPS.xDeriv_add, FPS.xDeriv_mul, FPS.smul_eq_const_mul]
        have hkc : FPS.xDeriv (FPS.const (Field.ofNat d : Q)) = 0 := by
          funext n; cases n with
          | zero => exact Field.zero_mul _
          | succ n => show Field.ofNat (n + 1) * (0 : Q) = 0; exact Field.mul_zero _
        rw [hkc, FPS.zero_mul, AbGroup.zero_add]
        -- Let a = pd, b = xDeriv pd, c = p_{d-1}, e = xDeriv p_{d-1}, k = const (ofNat d), u = U, du = xDeriv U
        let a := (p d).val
        let b := FPS.xDeriv (p d).val
        let c := (p (d - 1)).val
        let e := FPS.xDeriv (p (d - 1)).val
        let k := FPS.const (Field.ofNat d : Q)
        let du := FPS.xDeriv U
        show B.val * (a * (k * (b * U + a * du) + e) - b * (k * (a * U) + c))
           = a * (B.val * e + k * (a * (B.val * du))) - (B.val * b) * c
        -- First simplify inside B * (...)
        have hinner : a * (k * (b * U + a * du) + e) - b * (k * (a * U) + c)
            = a * e + k * (a * (a * du)) - b * c := by
          rw [FPS.left_distrib, FPS.left_distrib, FPS.left_distrib, FPS.left_distrib,
              AbGroup.sub_eq, AbGroup.neg_add_rev]
          have hcancel : a * (k * (b * U)) = b * (k * (a * U)) := by
            rw [← FPS.mul_assoc a k, FPS.mul_comm a k, FPS.mul_assoc k a,
                ← FPS.mul_assoc b k, FPS.mul_comm b k, FPS.mul_assoc k b]
            congr 1
            rw [← FPS.mul_assoc a b U, FPS.mul_comm a b, FPS.mul_assoc b a U]
          rw [hcancel]
          -- (X + Y + Z) + (-X + -W) = (Z + Y) + -W
          let X := b * (k * (a * U))
          let Y := a * (k * (a * du))
          let Z := a * e
          let V := b * c
          have hY : Y = k * (a * (a * du)) := by
            show a * (k * (a * du)) = k * (a * (a * du))
            rw [← FPS.mul_assoc, FPS.mul_comm a k, FPS.mul_assoc]
          rw [← hY, AbGroup.sub_eq]
          show ((X + Y) + Z) + (-X + -V) = (Z + Y) + -V
          rw [AbGroup.add_assoc (X + Y) Z (-X + -V),
              ← AbGroup.add_assoc Z (-X) (-V), AbGroup.add_comm Z (-X),
              AbGroup.add_assoc (-X) Z (-V), ← AbGroup.add_assoc (X + Y) (-X),
              AbGroup.add_comm X Y, AbGroup.add_assoc Y X (-X), AbGroup.add_neg, AbGroup.add_zero,
              ← AbGroup.add_assoc Y Z (-V), AbGroup.add_comm Y Z]
        rw [hinner, AbGroup.sub_eq, AbGroup.sub_eq, FPS.left_distrib, FPS.left_distrib,
            FPS.mul_neg, FPS.left_distrib]
        congr 1
        · congr 1
          · rw [← FPS.mul_assoc, FPS.mul_comm B.val a, FPS.mul_assoc]
          · rw [← FPS.mul_assoc B.val k, FPS.mul_comm B.val k, FPS.mul_assoc k B.val,
                ← FPS.mul_assoc B.val a, FPS.mul_comm B.val a, FPS.mul_assoc a B.val,
                ← FPS.mul_assoc B.val a, FPS.mul_comm B.val a, FPS.mul_assoc a B.val,
                ← FPS.mul_assoc k a, FPS.mul_comm k a, FPS.mul_assoc a k]
        · rw [FPS.mul_assoc]
      rw [hexp, hBU]
      exact hqd1_val
    rcases FPS.mul_eq_zero hB_factor with hB0 | h0
    · exact absurd (Poly.ext hB0) hB
    · exact AbGroup.sub_eq_zero.mp h0
  have hpd_val_ne : (p d).val ≠ 0 := fun h0 => hpd (Poly.ext h0)
  obtain ⟨c, hcW⟩ := FPS.xDeriv_ratio_const (fun n hn => Q.ofNat_ne_zero hn) hpd_val_ne hW_ratio
  -- So ofNat d * p d * U + p (d - 1) = c * p d, hence (ofNat d * p d) * U = c * p d - p (d - 1)
  refine ⟨Poly.smul c (p d) - p (d - 1), Poly.smul (Field.ofNat d) (p d), ?_, ?_⟩
  · intro h0
    apply hpd; apply Poly.ext; funext n
    have hn : Field.ofNat d * (p d).val n = 0 := congrFun (congrArg Subtype.val h0) n
    rcases Field.mul_eq_zero hn with hd0 | hpn
    · exact absurd hd0 (Q.ofNat_ne_zero (by omega))
    · exact hpn
  · show FPS.smul (Field.ofNat d) (p d).val * U = FPS.smul c (p d).val + -(p (d - 1)).val
    have hsmul : FPS.smul (Field.ofNat d) (p d).val * U = FPS.smul (Field.ofNat d) ((p d).val * U) := by
      simp only [FPS.smul_eq_const_mul, FPS.mul_assoc]
    rw [hsmul, ← hcW]
    show FPS.smul (Field.ofNat d) ((p d).val * U) = (FPS.smul (Field.ofNat d) ((p d).val * U) + (p (d - 1)).val) + -(p (d - 1)).val
    rw [AbGroup.add_assoc, AbGroup.add_neg, AbGroup.add_zero]

/-! ## Section 6b: `FPSLoc.mul`, `FinAlgSpan`, and Full Closure of `IsAlg` -/

namespace FPSLoc

variable {F K : Type} [Field F] [Field K] {ι : FieldHom F K}

theorem mul_resp {a1 b1 a2 b2 : FPSLocPre ι}
    (ha : FPSLocRel ι a1 a2) (hb : FPSLocRel ι b1 b2) :
    FPSLocRel ι (mulPre a1 b1) (mulPre a2 b2) := by
  unfold FPSLocRel mulPre at *
  show (a1.num * b1.num) * ι.liftFPS (a2.den.val * b2.den.val)
     = (a2.num * b2.num) * ι.liftFPS (a1.den.val * b1.den.val)
  simp only [ι.liftFPS_mul]
  calc a1.num * b1.num * (ι.liftFPS a2.den.val * ι.liftFPS b2.den.val)
      = (a1.num * ι.liftFPS a2.den.val) * (b1.num * ι.liftFPS b2.den.val) := FPS.mul4 _ _ _ _
    _ = (a2.num * ι.liftFPS a1.den.val) * (b2.num * ι.liftFPS b1.den.val) := by rw [ha, hb]
    _ = a2.num * b2.num * (ι.liftFPS a1.den.val * ι.liftFPS b1.den.val) := FPS.mul4 _ _ _ _

def mul : FPSLoc ι → FPSLoc ι → FPSLoc ι :=
  Quotient.lift₂ (fun a b => Quotient.mk (fpsLocSetoid ι) (mulPre a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_resp ha hb))

instance : Mul (FPSLoc ι) := ⟨mul⟩

theorem mul_comm (a b : FPSLoc ι) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel mulPre
  show (x.num * y.num) * ι.liftFPS (y.den.val * x.den.val)
     = (y.num * x.num) * ι.liftFPS (x.den.val * y.den.val)
  rw [FPS.mul_comm x.num y.num, FPS.mul_comm y.den.val x.den.val]

theorem mul_assoc (a b c : FPSLoc ι) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel mulPre
  show ((x.num * y.num) * z.num) * ι.liftFPS (x.den.val * (y.den.val * z.den.val))
     = (x.num * (y.num * z.num)) * ι.liftFPS ((x.den.val * y.den.val) * z.den.val)
  rw [FPS.mul_assoc x.num y.num z.num, FPS.mul_assoc x.den.val y.den.val z.den.val]

theorem left_distrib (a b c : FPSLoc ι) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel mulPre addPre
  show (x.num * (y.num * ι.liftFPS z.den.val + z.num * ι.liftFPS y.den.val)) *
         ι.liftFPS ((x.den.val * y.den.val) * (x.den.val * z.den.val))
     = ((x.num * y.num) * ι.liftFPS (x.den.val * z.den.val) +
        (x.num * z.num) * ι.liftFPS (x.den.val * y.den.val)) *
         ι.liftFPS (x.den.val * (y.den.val * z.den.val))
  simp only [ι.liftFPS_mul, FPS.left_distrib, FPS.right_distrib]
  let xd := ι.liftFPS x.den.val
  let yd := ι.liftFPS y.den.val
  let zd := ι.liftFPS z.den.val
  change x.num * (y.num * zd) * (xd * yd * (xd * zd)) + x.num * (z.num * yd) * (xd * yd * (xd * zd))
       = x.num * y.num * (xd * zd) * (xd * (yd * zd)) + x.num * z.num * (xd * yd) * (xd * (yd * zd))
  congr 1
  · rw [← FPS.mul_assoc x.num y.num zd, FPS.mul_assoc (x.num * y.num) zd, FPS.mul_assoc (x.num * y.num) (xd * zd)]
    congr 1
    calc zd * (xd * yd * (xd * zd))
        = (xd * zd) * (zd * (xd * yd)) := by
          rw [FPS.mul_comm zd, FPS.mul_assoc, FPS.mul_comm (xd * yd), FPS.mul_assoc (xd * zd)]
      _ = (xd * zd) * (xd * (yd * zd)) := by congr 1; rw [FPS.mul_comm zd, FPS.mul_assoc]
  · rw [← FPS.mul_assoc x.num z.num yd, FPS.mul_assoc (x.num * z.num) yd, FPS.mul_assoc (x.num * z.num) (xd * yd)]
    congr 1
    calc yd * (xd * yd * (xd * zd))
        = (xd * yd) * (yd * (xd * zd)) := by rw [FPS.mul_comm yd, FPS.mul_assoc, FPS.mul_comm (xd * zd) yd]
      _ = (xd * yd) * (xd * (yd * zd)) := by congr 1; rw [← FPS.mul_assoc, FPS.mul_comm yd xd, FPS.mul_assoc]

theorem right_distrib (a b c : FPSLoc ι) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : FPSLoc ι) : a * 0 = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel mulPre
  simp only [FPS.mul_zero, FPS.zero_mul]

theorem zero_mul (a : FPSLoc ι) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem smul_mul_left (r : RatFunc F) (a b : FPSLoc ι) :
    VecSpace.smul r (a * b) = VecSpace.smul r a * b := by
  induction r using Quotient.ind with | _ x =>
  induction a using Quotient.ind with | _ y =>
  induction b using Quotient.ind with | _ z =>
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel smulPre mulPre
  show (ι.liftFPS x.num.val * (y.num * z.num)) * ι.liftFPS ((x.den.val * y.den.val) * z.den.val)
     = ((ι.liftFPS x.num.val * y.num) * z.num) * ι.liftFPS (x.den.val * (y.den.val * z.den.val))
  rw [FPS.mul_assoc x.den.val, FPS.mul_assoc (ι.liftFPS x.num.val) y.num z.num,
      FPS.mul_assoc (ι.liftFPS x.num.val) (y.num * z.num)]

theorem smul_mul_right (r : RatFunc F) (a b : FPSLoc ι) :
    VecSpace.smul r (a * b) = a * VecSpace.smul r b := by
  rw [mul_comm, smul_mul_left, mul_comm]

theorem ofFPS_mul (f g : FPS K) : ofFPS (ι := ι) (f * g) = ofFPS f * ofFPS g := by
  apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel mulPre
  show (f * g) * ι.liftFPS ((1 : Poly F).val * (1 : Poly F).val)
     = (f * g) * ι.liftFPS (1 : Poly F).val
  simp only [Poly.val_one, ι.liftFPS_one, FPS.mul_one]

theorem mul_finSum_left (a : FPSLoc ι) (n : Nat) (f : Nat → FPSLoc ι) :
    a * finSum n f = finSum n (fun i => a * f i) := by
  induction n with
  | zero => exact mul_zero a
  | succ n ih => simp only [finSum, left_distrib, ih]

theorem mul_finSum_right (a : FPSLoc ι) (n : Nat) (f : Nat → FPSLoc ι) :
    finSum n f * a = finSum n (fun i => f i * a) := by
  rw [mul_comm, mul_finSum_left]
  apply AbGroup.finSum_congr; intro i _; exact mul_comm _ _

end FPSLoc

/-- Membership in the `RatFunc Q`-span of `w_0, ..., w_{N-1}` inside `FPSLoc ι`. -/
def InSpan {K : Type} [Field K] (ι : FieldHom Q K) (N : Nat) (w : Nat → FPSLoc ι)
    (v : FPSLoc ι) : Prop :=
  ∃ a : Nat → RatFunc Q, v = finSum N (fun j => VecSpace.smul (a j) (w j))

theorem InSpan.zero {K : Type} [Field K] {ι : FieldHom Q K} {N : Nat} {w : Nat → FPSLoc ι} :
    InSpan ι N w 0 := by
  refine ⟨fun _ => 0, ?_⟩
  rw [AbGroup.finSum_congr (g := fun _ => (0 : FPSLoc ι)) (fun j _ => VecSpace.zero_smul (w j)),
      AbGroup.finSum_zero]

theorem InSpan.gen {K : Type} [Field K] {ι : FieldHom Q K} {N : Nat} {w : Nat → FPSLoc ι}
    {k : Nat} (hk : k < N) : InSpan ι N w (w k) := by
  refine ⟨fun j => if j = k then 1 else 0, ?_⟩
  rw [AbGroup.finSum_single hk]
  · simp [VecSpace.one_smul]
  · intro i _ hne; simp [hne, VecSpace.zero_smul]

theorem InSpan.add {K : Type} [Field K] {ι : FieldHom Q K} {N : Nat} {w : Nat → FPSLoc ι}
    {u v : FPSLoc ι} (hu : InSpan ι N w u) (hv : InSpan ι N w v) : InSpan ι N w (u + v) := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  refine ⟨fun j => a j + b j, ?_⟩
  rw [← AbGroup.finSum_add]
  apply AbGroup.finSum_congr; intro j _; exact (VecSpace.add_smul _ _ _).symm

theorem InSpan.smul {K : Type} [Field K] {ι : FieldHom Q K} {N : Nat} {w : Nat → FPSLoc ι}
    (r : RatFunc Q) {u : FPSLoc ι} (hu : InSpan ι N w u) : InSpan ι N w (VecSpace.smul r u) := by
  obtain ⟨a, rfl⟩ := hu
  refine ⟨fun j => r * a j, ?_⟩
  rw [VecSpace.smul_finSum]
  apply AbGroup.finSum_congr; intro j _; exact (VecSpace.mul_smul _ _ _).symm

theorem InSpan.neg {K : Type} [Field K] {ι : FieldHom Q K} {N : Nat} {w : Nat → FPSLoc ι}
    {u : FPSLoc ι} (hu : InSpan ι N w u) : InSpan ι N w (-u) := by
  have : -u = VecSpace.smul (-(1 : RatFunc Q)) u := by
    rw [VecSpace.neg_smul, VecSpace.one_smul]
  rw [this]; exact hu.smul _

theorem InSpan.finSum_mem {K : Type} [Field K] {ι : FieldHom Q K} {N : Nat} {w : Nat → FPSLoc ι}
    (m : Nat) (f : Nat → FPSLoc ι) (hf : ∀ i, i < m → InSpan ι N w (f i)) :
    InSpan ι N w (finSum m f) := by
  induction m with
  | zero => exact InSpan.zero
  | succ m ih =>
    exact (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))).add (hf m (Nat.lt_succ_self m))

/-- A finite-dimensional `RatFunc Q`-subalgebra of `FPSLoc ι`. -/
structure FinAlgSpan {K : Type} [Field K] (ι : FieldHom Q K) where
  N : Nat
  w : Nat → FPSLoc ι
  one_mem : InSpan ι N w (FPSLoc.ofFPS 1)
  mul_mem : ∀ i j, i < N → j < N → InSpan ι N w (w i * w j)

namespace FinAlgSpan

variable {K : Type} [Field K] {ι : FieldHom Q K}

theorem mul_closed (S : FinAlgSpan ι) {u v : FPSLoc ι}
    (hu : InSpan ι S.N S.w u) (hv : InSpan ι S.N S.w v) : InSpan ι S.N S.w (u * v) := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  rw [FPSLoc.mul_finSum_right]
  apply InSpan.finSum_mem
  intro i hi
  rw [FPSLoc.mul_finSum_left]
  apply InSpan.finSum_mem
  intro j hj
  rw [← FPSLoc.smul_mul_left, ← FPSLoc.smul_mul_right]
  exact ((S.mul_mem i j hi hj).smul (b j)).smul (a i)

theorem pow_mem (S : FinAlgSpan ι) {f : FPS K} (hf : InSpan ι S.N S.w (FPSLoc.ofFPS f)) :
    ∀ k : Nat, InSpan ι S.N S.w (FPSLoc.ofFPS (FPS.pow f k)) := by
  intro k
  induction k with
  | zero => exact S.one_mem
  | succ k ih =>
    rw [FPS.pow_succ, FPSLoc.ofFPS_mul]
    exact S.mul_closed ih hf

theorem isAlg_of_mem (S : FinAlgSpan ι) {f : FPS Q}
    (hf : InSpan ι S.N S.w (FPSLoc.ofFPS (ι.liftFPS f))) : IsAlg f := by
  apply isAlg_of_powers_in_fin_span ι f S.N S.w
  intro k _
  rw [ι.liftFPS_pow]
  exact S.pow_mem hf k

/-- Every `f : FPS Q` satisfying `IsAlg f` generates a `FinAlgSpan ι` containing `ι.liftFPS f`. -/
theorem ofIsAlg {f : FPS Q} (hf : IsAlg f) :
    ∃ S : FinAlgSpan ι, InSpan ι S.N S.w (FPSLoc.ofFPS (ι.liftFPS f)) := by
  obtain ⟨d, p, hpd, hpeq⟩ := hf
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hpeq
      exact absurd (Poly.ext hpeq) hpd
    · omega
  let w : Nat → FPSLoc ι := fun i => FPSLoc.ofFPS (ι.liftFPS (FPS.pow f i))
  -- First show f^d ∈ span(w_0, ..., w_{d-1})
  have hfd : InSpan ι d w (w d) := by
    have hpd_rf : (RatFunc.ofPoly (p d) : RatFunc Q) ≠ 0 := by
      intro h0
      have hr : RFRel ⟨p d, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ :=
        Quotient.exact h0
      unfold RFRel at hr; simp only [Poly.mul_one] at hr; exact hpd hr
    refine ⟨fun i => -(RatFunc.ofPoly (p i) * Field.inv (RatFunc.ofPoly (p d))), ?_⟩
    -- Multiply both sides by ofPoly (p d)
    have h0 : FPSLoc.ofFPS (ι := ι) (ι.liftFPS (finSum (d + 1) (fun i => (p i).val * FPS.pow f i))) = 0 := by
      rw [hpeq, ι.liftFPS_zero]; rfl
    rw [ι.liftFPS_finSum, FPSLoc.ofFPS_finSum] at h0
    have h1 : finSum d (fun i => VecSpace.smul (RatFunc.ofPoly (p i)) (w i))
            + VecSpace.smul (RatFunc.ofPoly (p d)) (w d) = 0 := by
      rw [← h0]
      show finSum (d + 1) (fun i => VecSpace.smul (RatFunc.ofPoly (p i)) (w i))
         = finSum (d + 1) (fun i => FPSLoc.ofFPS (ι.liftFPS ((p i).val * FPS.pow f i)))
      apply AbGroup.finSum_congr; intro i _
      rw [FPSLoc.ofFPS_smul_poly, ι.liftFPS_mul]
    have h2 : VecSpace.smul (RatFunc.ofPoly (p d)) (w d)
            = -(finSum d (fun i => VecSpace.smul (RatFunc.ofPoly (p i)) (w i))) := by
      symm; apply AbGroup.neg_eq_of_add_eq_zero; exact h1
    have h3 : w d = VecSpace.smul (Field.inv (RatFunc.ofPoly (p d)))
                      (-(finSum d (fun i => VecSpace.smul (RatFunc.ofPoly (p i)) (w i)))) := by
      rw [← h2, ← VecSpace.mul_smul, Field.inv_mul hpd_rf, VecSpace.one_smul]
    rw [h3, VecSpace.smul_neg, VecSpace.smul_finSum, ← AbGroup.finSum_neg]
    apply AbGroup.finSum_congr; intro i _
    rw [← VecSpace.mul_smul, ← VecSpace.neg_smul, Field.mul_comm]
  -- By induction on k, f^k ∈ span(w) for ALL k
  have hpow : ∀ k, InSpan ι d w (w k) := by
    intro k
    induction k with
    | zero => exact InSpan.gen (by omega)
    | succ k ih =>
      by_cases hlt : k + 1 < d
      · exact InSpan.gen hlt
      · -- w (k+1) = w k * w 1; use ih to express w k as sum of w_j (j < d), then w_j * w_1 = w_{j+1} ∈ span!
        obtain ⟨a, ha⟩ := ih
        have hmul : w (k + 1) = w k * w 1 := by
          show FPSLoc.ofFPS (ι.liftFPS (FPS.pow f k * f)) = _
          rw [ι.liftFPS_mul, FPSLoc.ofFPS_mul]
          congr 1; simp only [w, FPS.pow, FPS.one_mul]
        rw [hmul, ha, FPSLoc.mul_finSum_right]
        apply InSpan.finSum_mem
        intro j hj
        rw [← FPSLoc.smul_mul_left]
        apply InSpan.smul
        have hwj : w j * w 1 = w (j + 1) := by
          show FPSLoc.ofFPS (ι.liftFPS (FPS.pow f j)) * FPSLoc.ofFPS (ι.liftFPS (1 * f)) = _
          rw [FPS.one_mul, ← FPSLoc.ofFPS_mul, ← ι.liftFPS_mul]; rfl
        rw [hwj]
        by_cases hj1 : j + 1 < d
        · exact InSpan.gen hj1
        · have : j + 1 = d := by omega
          rw [this]; exact hfd
  refine ⟨⟨d, w, ?_, ?_⟩, ?_⟩
  · have h1 : FPSLoc.ofFPS (ι := ι) 1 = w 0 := by simp [w, FPS.pow_zero, ι.liftFPS_one]
    rw [h1]; exact InSpan.gen (by omega)
  · intro i j _ _
    have hmul : w i * w j = w (i + j) := by
      show FPSLoc.ofFPS (ι.liftFPS (FPS.pow f i)) * FPSLoc.ofFPS (ι.liftFPS (FPS.pow f j)) = _
      rw [← FPSLoc.ofFPS_mul, ← ι.liftFPS_mul, ← FPS.pow_add]
    rw [hmul]; exact hpow (i + j)
  · have h1 : FPSLoc.ofFPS (ι := ι) (ι.liftFPS f) = w 1 := by simp [w, FPS.pow, FPS.one_mul]
    rw [h1]; exact hpow 1

/-- Tensor product of two `FinAlgSpan`s: contains both `S1` and `S2`. -/
theorem tensor (S1 S2 : FinAlgSpan ι) :
    ∃ S : FinAlgSpan ι,
      (∀ u, InSpan ι S1.N S1.w u → InSpan ι S.N S.w u) ∧
      (∀ v, InSpan ι S2.N S2.w v → InSpan ι S.N S.w v) := by
  by_cases hN2 : S2.N = 0
  · -- If S2.N = 0 then 1 = 0 in FPSLoc ι, impossible, but handle cleanly via S2.one_mem
    obtain ⟨a, ha⟩ := S2.one_mem
    rw [hN2] at ha
    have h10 : (1 : FPS K) = 0 := FPSLoc.ofFPS_eq_zero ha
    have := congrFun h10 0
    exact absurd this.symm Field.zero_ne_one
  have hN2_pos : 0 < S2.N := by omega
  let N := S1.N * S2.N
  let w : Nat → FPSLoc ι := fun k => S1.w (k / S2.N) * S2.w (k % S2.N)
  have hpair : ∀ i j, i < S1.N → j < S2.N → InSpan ι N w (S1.w i * S2.w j) := by
    intro i j hi hj
    have hidx : i * S2.N + j < N := by
      calc i * S2.N + j < i * S2.N + S2.N := Nat.add_lt_add_left hj _
        _ = (i + 1) * S2.N := by rw [Nat.succ_mul]
        _ ≤ S1.N * S2.N := Nat.mul_le_mul_right S2.N hi
    have hdiv : (i * S2.N + j) / S2.N = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hN2_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hmod : (i * S2.N + j) % S2.N = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have heq : w (i * S2.N + j) = S1.w i * S2.w j := by
      simp only [w, hdiv, hmod]
    rw [← heq]
    exact InSpan.gen hidx
  have hprod : ∀ u v, InSpan ι S1.N S1.w u → InSpan ι S2.N S2.w v → InSpan ι N w (u * v) := by
    intro u v hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    rw [FPSLoc.mul_finSum_right]
    apply InSpan.finSum_mem; intro i hi
    rw [FPSLoc.mul_finSum_left]
    apply InSpan.finSum_mem; intro j hj
    rw [← FPSLoc.smul_mul_left, ← FPSLoc.smul_mul_right]
    exact ((hpair i j hi hj).smul (b j)).smul (a i)
  have hone1 : ∀ u : FPSLoc ι, u * FPSLoc.ofFPS 1 = u := by
    intro u
    induction u using Quotient.ind with | _ x =>
    apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel FPSLoc.mulPre
    simp only [FPS.mul_one, Poly.mul_one]
  refine ⟨⟨N, w, ?_, ?_⟩, ?_, ?_⟩
  · have h11 : FPSLoc.ofFPS (ι := ι) 1 = FPSLoc.ofFPS 1 * FPSLoc.ofFPS 1 := (hone1 _).symm
    rw [h11]; exact hprod _ _ S1.one_mem S2.one_mem
  · intro k1 k2 hk1 hk2
    have hi1 : k1 / S2.N < S1.N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk1)
    have hj1 : k1 % S2.N < S2.N := Nat.mod_lt k1 hN2_pos
    have hi2 : k2 / S2.N < S1.N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk2)
    have hj2 : k2 % S2.N < S2.N := Nat.mod_lt k2 hN2_pos
    have hrearr : w k1 * w k2 = (S1.w (k1 / S2.N) * S1.w (k2 / S2.N)) * (S2.w (k1 % S2.N) * S2.w (k2 % S2.N)) := by
      simp only [w]
      rw [FPSLoc.mul_assoc, ← FPSLoc.mul_assoc (S2.w _), FPSLoc.mul_comm (S2.w _) (S1.w _),
          FPSLoc.mul_assoc (S1.w _), ← FPSLoc.mul_assoc]
    rw [hrearr]
    exact hprod _ _ (S1.mul_mem _ _ hi1 hi2) (S2.mul_mem _ _ hj1 hj2)
  · intro u hu
    show InSpan ι N w u
    rw [← hone1 u]
    exact hprod u (FPSLoc.ofFPS 1) hu S2.one_mem
  · intro v hv
    show InSpan ι N w v
    rw [← hone1 v, FPSLoc.mul_comm]
    exact hprod (FPSLoc.ofFPS 1) v S1.one_mem hv

end FinAlgSpan

namespace IsAlg

theorem zero : IsAlg (0 : FPS Q) := IsRat.zero.toIsAlg
theorem ofPoly {f : FPS Q} (hf : IsPoly f) : IsAlg f := (IsRat.ofPoly hf).toIsAlg

theorem add {f g : FPS Q} (hf : IsAlg f) (hg : IsAlg g) : IsAlg (f + g) := by
  obtain ⟨S1, h1⟩ := FinAlgSpan.ofIsAlg (ι := FieldHom.id Q) hf
  obtain ⟨S2, h2⟩ := FinAlgSpan.ofIsAlg (ι := FieldHom.id Q) hg
  obtain ⟨S, hs1, hs2⟩ := FinAlgSpan.tensor S1 S2
  apply S.isAlg_of_mem
  show InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS (f + g))
  rw [FPSLoc.ofFPS_add]
  exact (hs1 _ h1).add (hs2 _ h2)

theorem neg {f : FPS Q} (hf : IsAlg f) : IsAlg (-f) := by
  obtain ⟨S, h⟩ := FinAlgSpan.ofIsAlg (ι := FieldHom.id Q) hf
  apply S.isAlg_of_mem
  have hneg : FPSLoc.ofFPS (ι := FieldHom.id Q) (-f) = -(FPSLoc.ofFPS f) := by
    symm; apply AbGroup.neg_eq_of_add_eq_zero
    rw [← FPSLoc.ofFPS_add, AbGroup.add_neg]; rfl
  show InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS (-f))
  rw [hneg]; exact h.neg

theorem smul (c : Q) {f : FPS Q} (hf : IsAlg f) : IsAlg (FPS.smul c f) := by
  obtain ⟨S, h⟩ := FinAlgSpan.ofIsAlg (ι := FieldHom.id Q) hf
  apply S.isAlg_of_mem
  have hsm : FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.smul c f)
           = VecSpace.smul (RatFunc.ofPoly (Poly.const c)) (FPSLoc.ofFPS f) := by
    rw [FPSLoc.ofFPS_smul_poly, FPS.smul_eq_const_mul]; rfl
  show InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS (FPS.smul c f))
  rw [hsm]; exact h.smul _

theorem powSubst {m : Nat} (hm : 0 < m) {f : FPS Q} (hf : IsAlg f) :
    IsAlg (FPS.powSubst m f) := by
  obtain ⟨d, p, hpd, hpeq⟩ := hf
  have hpd_m : Poly.powSubst m (p d) ≠ 0 := by
    intro h0; apply hpd; apply Poly.ext
    rw [Poly.val_zero, ← FPS.contract_powSubst hm (p d).val]
    have h0' : FPS.powSubst m (p d).val = 0 := congrArg Subtype.val h0
    rw [h0']; rfl
  refine ⟨d, fun i => Poly.powSubst m (p i), hpd_m, ?_⟩
  have hsub_fin : ∀ n (φ : Nat → FPS Q),
      FPS.powSubst m (finSum n φ) = finSum n (fun i => FPS.powSubst m (φ i)) := by
    intro n φ; induction n with
    | zero => exact FPS.powSubst_zero m
    | succ n ih => simp only [finSum, FPS.powSubst_add, ih]
  have h0 : FPS.powSubst m (finSum (d + 1) (fun i => (p i).val * FPS.pow f i)) = 0 := by
    rw [hpeq, FPS.powSubst_zero]
  rw [hsub_fin] at h0
  rw [← h0]
  apply AbGroup.finSum_congr
  intro i _
  show FPS.powSubst m (p i).val * FPS.pow (FPS.powSubst m f) i = FPS.powSubst m ((p i).val * FPS.pow f i)
  rw [FPS.powSubst_mul hm, FPS.powSubst_pow hm]

/-- If `f` is algebraic over `Q(x)`, then `x f'(x)` is algebraic over `Q(x)`. -/
theorem xDeriv {f : FPS Q} (hf : IsAlg f) : IsAlg (FPS.xDeriv f) := by
  -- Pick minimal d such that ∃ p, p d ≠ 0 ∧ ∑_{i=0}^d p_i f^i = 0
  have hmin : ∃ d, (∃ p : Nat → Poly Q, p d ≠ 0 ∧ finSum (d + 1) (fun i => (p i).val * FPS.pow f i) = 0) ∧
      ∀ d', d' < d → ∀ q : Nat → Poly Q, q d' ≠ 0 → finSum (d' + 1) (fun i => (q i).val * FPS.pow f i) ≠ 0 := by
    obtain ⟨d0, p0, hp0, heq0⟩ := hf
    suffices ∀ m, (∃ d, d ≤ m ∧ ∃ p : Nat → Poly Q, p d ≠ 0 ∧ finSum (d + 1) (fun i => (p i).val * FPS.pow f i) = 0) →
        ∃ d, (∃ p : Nat → Poly Q, p d ≠ 0 ∧ finSum (d + 1) (fun i => (p i).val * FPS.pow f i) = 0) ∧
        ∀ d', d' < d → ∀ q : Nat → Poly Q, q d' ≠ 0 → finSum (d' + 1) (fun i => (q i).val * FPS.pow f i) ≠ 0 from
      this d0 ⟨d0, Nat.le_refl _, p0, hp0, heq0⟩
    intro m; induction m with
    | zero =>
      rintro ⟨d, hd, h⟩
      have hd0' : d = 0 := by omega
      subst hd0'
      exact ⟨0, h, fun _ hlt => by omega⟩
    | succ m ih =>
      rintro ⟨d, hd, h⟩
      by_cases hprev : ∃ d', d' ≤ m ∧ ∃ p : Nat → Poly Q, p d' ≠ 0 ∧ finSum (d' + 1) (fun i => (p i).val * FPS.pow f i) = 0
      · exact ih hprev
      · have hdeq : d = m + 1 := Classical.byContradiction fun hne => hprev ⟨d, by omega, h⟩
        subst hdeq
        exact ⟨m + 1, h, fun d' hd' q hq heq' => hprev ⟨d', by omega, q, hq, heq'⟩⟩
  obtain ⟨d, ⟨p, hpd, hpeq⟩, hmin_d⟩ := hmin
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0; simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hpeq
      exact absurd (Poly.ext hpeq) hpd
    · omega
  -- Differentiate hpeq: Q_f * xDeriv f = -R_f
  let Qf : FPS Q := finSum d (fun i => (Poly.smul (Field.ofNat (i + 1)) (p (i + 1))).val * FPS.pow f i)
  let Rf : FPS Q := finSum (d + 1) (fun i => (Poly.xDeriv (p i)).val * FPS.pow f i)
  have hQ_ne : Qf ≠ 0 := by
    have hq_top : Poly.smul (Field.ofNat d) (p d) ≠ 0 := by
      intro h0; apply hpd; apply Poly.ext; funext n
      have hn : Field.ofNat d * (p d).val n = 0 := congrFun (congrArg Subtype.val h0) n
      rcases Field.mul_eq_zero hn with h1 | h2
      · exact absurd h1 (Q.ofNat_ne_zero (by omega))
      · exact h2
    have hne := hmin_d (d - 1) (by omega) (fun i => Poly.smul (Field.ofNat (i + 1)) (p (i + 1))) (by
      have hsub : d - 1 + 1 = d := by omega
      rw [hsub]; exact hq_top)
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1] at hne
    exact hne
  have hQR : Qf * FPS.xDeriv f + Rf = 0 := by
    have hx0 : FPS.xDeriv (finSum (d + 1) (fun i => (p i).val * FPS.pow f i)) = 0 := by
      rw [hpeq]; funext n; exact Field.mul_zero _
    have hx_finSum : ∀ n (φ : Nat → FPS Q), FPS.xDeriv (finSum n φ) = finSum n (fun i => FPS.xDeriv (φ i)) := by
      intro n φ; induction n with
      | zero => funext k; exact Field.mul_zero _
      | succ n ih => simp only [finSum, FPS.xDeriv_add, ih]
    rw [hx_finSum] at hx0
    rw [← hx0, AbGroup.add_comm]
    have hsplit : finSum (d + 1) (fun i => FPS.xDeriv ((p i).val * FPS.pow f i))
        = Rf + finSum (d + 1) (fun i => (p i).val * FPS.xDeriv (FPS.pow f i)) := by
      rw [← AbGroup.finSum_add]
      apply AbGroup.finSum_congr; intro i _; exact FPS.xDeriv_mul _ _
    rw [hsplit]
    congr 1
    have hshift : ∀ m (φ : Nat → FPS Q), φ 0 = 0 → finSum (m + 1) φ = finSum m (fun i => φ (i + 1)) := by
      intro m φ h0; induction m with
      | zero => simp [finSum, h0, AbGroup.add_zero]
      | succ m ihm => show finSum (m + 1) φ + φ (m + 1) = finSum m (fun i => φ (i + 1)) + φ (m + 1); rw [ihm]
    rw [hshift d (fun i => (p i).val * FPS.xDeriv (FPS.pow f i)) (by
      have h10 : FPS.xDeriv (1 : FPS Q) = 0 := by
        funext k; cases k with
        | zero => exact Field.zero_mul _
        | succ k => show Field.ofNat (k + 1) * (0 : Q) = 0; exact Field.mul_zero _
      rw [FPS.pow_zero, h10, FPS.mul_zero])]
    have hmul_r : ∀ m (φ : Nat → FPS Q), finSum m φ * FPS.xDeriv f = finSum m (fun i => φ i * FPS.xDeriv f) := by
      intro m φ; induction m with
      | zero => exact FPS.zero_mul _
      | succ m ihm => simp only [finSum, FPS.right_distrib, ihm]
    rw [hmul_r]
    apply AbGroup.finSum_congr; intro i _
    rw [FPS.xDeriv_pow]
    show (FPS.smul (Field.ofNat (i + 1)) (p (i + 1)).val * FPS.pow f i) * FPS.xDeriv f
       = (p (i + 1)).val * FPS.smul (Field.ofNat (i + 1)) (FPS.pow f i * FPS.xDeriv f)
    simp only [FPS.smul_eq_const_mul]
    rw [FPS.mul_assoc, FPS.mul_assoc, ← FPS.mul_assoc (FPS.const _), FPS.mul_comm (FPS.const _) (p (i + 1)).val,
        FPS.mul_assoc (p (i + 1)).val]
  -- Now work in FinAlgSpan S containing f (hence Qf and Rf!)
  obtain ⟨S, hfS⟩ := FinAlgSpan.ofIsAlg (ι := FieldHom.id Q) hf
  have hid_lift : ∀ g : FPS Q, (FieldHom.id Q).liftFPS g = g := fun _ => rfl
  have hQf_mem : InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS Qf) := by
    rw [FPSLoc.ofFPS_finSum]
    apply InSpan.finSum_mem; intro i _
    have hsm : FPSLoc.ofFPS (ι := FieldHom.id Q) ((Poly.smul (Field.ofNat (i + 1)) (p (i + 1))).val * FPS.pow f i)
             = VecSpace.smul (RatFunc.ofPoly (Poly.smul (Field.ofNat (i + 1)) (p (i + 1)))) (FPSLoc.ofFPS (FPS.pow f i)) := by
      rw [← hid_lift (Poly.smul (Field.ofNat (i + 1)) (p (i + 1))).val]
      exact (FPSLoc.ofFPS_smul_poly (ι := FieldHom.id Q) _ _).symm
    rw [hsm]
    exact (S.pow_mem hfS i).smul _
  have hRf_mem : InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS Rf) := by
    rw [FPSLoc.ofFPS_finSum]
    apply InSpan.finSum_mem; intro i _
    have hsm : FPSLoc.ofFPS (ι := FieldHom.id Q) ((Poly.xDeriv (p i)).val * FPS.pow f i)
             = VecSpace.smul (RatFunc.ofPoly (Poly.xDeriv (p i))) (FPSLoc.ofFPS (FPS.pow f i)) := by
      rw [← hid_lift (Poly.xDeriv (p i)).val]
      exact (FPSLoc.ofFPS_smul_poly (ι := FieldHom.id Q) _ _).symm
    rw [hsm]
    exact (S.pow_mem hfS i).smul _
  -- Since Qf ∈ S, Qf is algebraic over Q(x), so pick minimal r ≥ 1 with ∑_{j=0}^r q_j Qf^j = 0
  have hQf_alg : IsAlg Qf := S.isAlg_of_mem hQf_mem
  obtain ⟨r, q, hqr, hqeq⟩ := hQf_alg
  -- Factor out powers of Qf so that constant term q_0 ≠ 0!
  have hex_c0 : ∃ (k : Nat) (b : Nat → Poly Q), b 0 ≠ 0 ∧ finSum (k + 1) (fun j => (b j).val * FPS.pow Qf j) = 0 := by
    -- Find least j0 ≤ r with q j0 ≠ 0
    have hex_min : ∃ j0, j0 ≤ r ∧ q j0 ≠ 0 ∧ ∀ j, j < j0 → q j = 0 := by
      suffices ∀ m, (∃ j, j ≤ m ∧ q j ≠ 0) → ∃ j0, j0 ≤ m ∧ q j0 ≠ 0 ∧ ∀ j, j < j0 → q j = 0 from
        this r ⟨r, Nat.le_refl r, hqr⟩
      intro m; induction m with
      | zero =>
        rintro ⟨j, hj, hqj⟩
        have hj0 : j = 0 := by omega
        subst hj0
        exact ⟨0, Nat.le_refl 0, hqj, fun _ h => by omega⟩
      | succ m ih =>
        rintro ⟨j, hj, hqj⟩
        by_cases hprev : ∃ i, i ≤ m ∧ q i ≠ 0
        · obtain ⟨j0, hj0, hqj0, hmin0⟩ := ih hprev
          exact ⟨j0, by omega, hqj0, hmin0⟩
        · have hjeq : j = m + 1 := Classical.byContradiction fun hne => hprev ⟨j, by omega, hqj⟩
          subst hjeq
          exact ⟨m + 1, Nat.le_refl _, hqj, fun i hi => Classical.byContradiction fun hqi => hprev ⟨i, by omega, hqi⟩⟩
    obtain ⟨j0, hj0r, hqj0, hj0min⟩ := hex_min
    refine ⟨r - j0, fun i => q (j0 + i), by simpa using hqj0, ?_⟩
    -- Factor out Qf^j0 from hqeq
    have hfac : FPS.pow Qf j0 * finSum (r - j0 + 1) (fun i => (q (j0 + i)).val * FPS.pow Qf i) = 0 := by
      rw [← hqeq]
      have hmul_fin : ∀ m (φ : Nat → FPS Q), FPS.pow Qf j0 * finSum m φ = finSum m (fun i => FPS.pow Qf j0 * φ i) := by
        intro m φ; induction m with
        | zero => exact FPS.mul_zero _
        | succ m ihm => simp only [finSum, FPS.left_distrib, ihm]
      rw [hmul_fin]
      -- Show sum_{i=0}^{r-j0} Qf^j0 * q(j0+i) * Qf^i = sum_{j=0}^r q j * Qf^j
      have hshift_sum : ∀ m, finSum (j0 + m) (fun j => (q j).val * FPS.pow Qf j)
          = finSum m (fun i => FPS.pow Qf j0 * ((q (j0 + i)).val * FPS.pow Qf i)) := by
        intro m; induction m with
        | zero =>
          simp only [Nat.add_zero, finSum]
          rw [AbGroup.finSum_congr (g := fun _ => (0 : FPS Q)) (fun j hj => by
            rw [hj0min j hj, Poly.val_zero, FPS.zero_mul])]
          exact AbGroup.finSum_zero _
        | succ m ihm =>
          rw [Nat.add_succ]
          show finSum (j0 + m) _ + (q (j0 + m)).val * FPS.pow Qf (j0 + m)
             = finSum m _ + FPS.pow Qf j0 * ((q (j0 + m)).val * FPS.pow Qf m)
          rw [ihm, FPS.pow_add]
          congr 1
          rw [← FPS.mul_assoc (q (j0 + m)).val, FPS.mul_comm (q (j0 + m)).val (FPS.pow Qf j0),
              FPS.mul_assoc (FPS.pow Qf j0)]
      have hrj : j0 + (r - j0 + 1) = r + 1 := by omega
      rw [← hrj, hshift_sum (r - j0 + 1)]
    have hQpow_ne : ∀ t, FPS.pow Qf t ≠ 0 := by
      intro t; induction t with
      | zero => intro h0; have := congrFun h0 0; exact Field.zero_ne_one this.symm
      | succ t iht => exact FPS.mul_ne_zero iht hQ_ne
    rcases FPS.mul_eq_zero hfac with h1 | h2
    · exact absurd h1 (hQpow_ne j0)
    · exact h2
  obtain ⟨k, b, hb0, hbeq⟩ := hex_c0
  have hk_pos : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hbeq
      exact absurd (Poly.ext hbeq) hb0
    · omega
  -- So b 0 + Qf * T = 0 where T = ∑_{i=0}^{k-1} b(i+1) * Qf^i ∈ S!
  let T : FPS Q := finSum k (fun i => (b (i + 1)).val * FPS.pow Qf i)
  have hQT : (b 0).val + Qf * T = 0 := by
    rw [← hbeq]
    have hsplit : ∀ m (φ : Nat → FPS Q), finSum (m + 1) φ = φ 0 + finSum m (fun i => φ (i + 1)) := by
      intro m φ; induction m with
      | zero => simp [finSum, AbGroup.zero_add, AbGroup.add_zero]
      | succ m ihm => show finSum (m + 1) φ + φ (m + 1) = φ 0 + (finSum m (fun i => φ (i + 1)) + φ (m + 1)); rw [ihm, AbGroup.add_assoc]
    rw [hsplit k (fun j => (b j).val * FPS.pow Qf j), FPS.pow_zero, FPS.mul_one]
    congr 1
    have hmul_fin : ∀ m (φ : Nat → FPS Q), Qf * finSum m φ = finSum m (fun i => Qf * φ i) := by
      intro m φ; induction m with
      | zero => exact FPS.mul_zero _
      | succ m ihm => simp only [finSum, FPS.left_distrib, ihm]
    rw [hmul_fin]
    apply AbGroup.finSum_congr; intro i _
    rw [FPS.pow_succ, ← FPS.mul_assoc, FPS.mul_comm Qf (b (i + 1)).val, FPS.mul_assoc, FPS.mul_comm Qf]
  -- Multiply hQR (Qf * xDeriv f + Rf = 0) by T, and use Qf * T = -b 0:
  -- b 0 * xDeriv f = T * Rf!
  have hb0_dx : (b 0).val * FPS.xDeriv f = T * Rf := by
    have h1 : (b 0).val * FPS.xDeriv f + (Qf * T) * FPS.xDeriv f = 0 := by
      rw [← FPS.right_distrib, hQT, FPS.zero_mul]
    have h2 : T * (Qf * FPS.xDeriv f) + T * Rf = 0 := by
      rw [← FPS.left_distrib, hQR, FPS.mul_zero]
    have heqT : (Qf * T) * FPS.xDeriv f = T * (Qf * FPS.xDeriv f) := by
      rw [FPS.mul_comm Qf T, FPS.mul_assoc]
    rw [heqT] at h1
    have h3 : (b 0).val * FPS.xDeriv f + T * (Qf * FPS.xDeriv f) = T * Rf + T * (Qf * FPS.xDeriv f) := by
      rw [h1, AbGroup.add_comm (T * Rf), h2]
    exact AbGroup.add_left_cancel (a := T * (Qf * FPS.xDeriv f))
      (by rw [AbGroup.add_comm, h3, AbGroup.add_comm])
  -- Hence ofFPS (xDeriv f) = (ofPoly (b 0))⁻¹ • ofFPS (T * Rf) ∈ S!
  have hT_mem : InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS T) := by
    rw [FPSLoc.ofFPS_finSum]
    apply InSpan.finSum_mem; intro i _
    have hsm : FPSLoc.ofFPS (ι := FieldHom.id Q) ((b (i + 1)).val * FPS.pow Qf i)
             = VecSpace.smul (RatFunc.ofPoly (b (i + 1))) (FPSLoc.ofFPS (FPS.pow Qf i)) := by
      rw [← hid_lift (b (i + 1)).val]
      exact (FPSLoc.ofFPS_smul_poly (ι := FieldHom.id Q) _ _).symm
    rw [hsm]
    exact (S.pow_mem hQf_mem i).smul _
  have hb0_rf : (RatFunc.ofPoly (b 0) : RatFunc Q) ≠ 0 := by
    intro h0
    have hr : RFRel ⟨b 0, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ := Quotient.exact h0
    unfold RFRel at hr; simp only [Poly.mul_one] at hr; exact hb0 hr
  have hdx_mem : InSpan (FieldHom.id Q) S.N S.w (FPSLoc.ofFPS (FPS.xDeriv f)) := by
    have h1 : VecSpace.smul (RatFunc.ofPoly (b 0)) (FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.xDeriv f))
            = FPSLoc.ofFPS T * FPSLoc.ofFPS Rf := by
      rw [FPSLoc.ofFPS_smul_poly, ← FPSLoc.ofFPS_mul]
      exact congrArg FPSLoc.ofFPS hb0_dx
    have h2 : FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.xDeriv f)
            = VecSpace.smul (Field.inv (RatFunc.ofPoly (b 0))) (FPSLoc.ofFPS T * FPSLoc.ofFPS Rf) := by
      rw [← h1, ← VecSpace.mul_smul, Field.inv_mul hb0_rf, VecSpace.one_smul]
    rw [h2]
    exact (S.mul_closed hT_mem hRf_mem).smul _
  exact S.isAlg_of_mem hdx_mem

end IsAlg

/-! ## Section 6c: `IsAlg.apExtract_prime` and `IsAlg.of_powSubst` / `IsAlg.contract_prime` -/

/-- Twist of a formal power series `f(x) ↦ f(α x)` in `FPS K`. -/
def FPS.twist {K : Type} [Field K] (α : K) (f : FPS K) : FPS K :=
  fun n => Field.pow α n * f n

namespace FPS

variable {K : Type} [Field K]

theorem twist_zero (α : K) : twist α (0 : FPS K) = 0 := by
  funext n; exact Field.mul_zero _

theorem twist_one (α : K) : twist α (1 : FPS K) = 1 := by
  funext n
  show Field.pow α n * (if n = 0 then 1 else 0) = if n = 0 then 1 else 0
  by_cases hn : n = 0
  · subst hn; simp [Field.pow_zero, Field.one_mul]
  · simp [hn, Field.mul_zero]

theorem twist_add (α : K) (f g : FPS K) : twist α (f + g) = twist α f + twist α g := by
  funext n; exact Field.left_distrib _ _ _

theorem twist_mul (α : K) (f g : FPS K) : twist α (f * g) = twist α f * twist α g := by
  funext n
  show Field.pow α n * finSum (n + 1) (fun i => f i * g (n - i))
     = finSum (n + 1) (fun i => (Field.pow α i * f i) * (Field.pow α (n - i) * g (n - i)))
  rw [FPS.finSum_mul_left]
  apply AbGroup.finSum_congr
  intro i hi
  have hn : n = i + (n - i) := by omega
  have hp : Field.pow α n = Field.pow α i * Field.pow α (n - i) := by
    conv => lhs; rw [hn]
    exact Field.pow_add α i (n - i)
  rw [hp]
  calc Field.pow α i * Field.pow α (n - i) * (f i * g (n - i))
      = (Field.pow α i * f i) * (Field.pow α (n - i) * g (n - i)) := by
        rw [Field.mul_assoc, ← Field.mul_assoc (Field.pow α (n - i)),
            Field.mul_comm (Field.pow α (n - i)) (f i), Field.mul_assoc (f i), ← Field.mul_assoc]

theorem twist_pow (α : K) (f : FPS K) (k : Nat) : twist α (FPS.pow f k) = FPS.pow (twist α f) k := by
  induction k with
  | zero => exact twist_one α
  | succ k ih => simp only [FPS.pow, twist_mul, ih]

theorem twist_finSum (α : K) (n : Nat) (f : Nat → FPS K) :
    twist α (finSum n f) = finSum n (fun i => twist α (f i)) := by
  induction n with
  | zero => exact twist_zero α
  | succ n ih => simp only [finSum, twist_add, ih]

theorem twist_powSubst_eq {p : Nat} {α : K} (hα : Field.pow α p = 1) (f : FPS K) :
    twist α (powSubst p f) = powSubst p f := by
  funext n
  show Field.pow α n * (if p ∣ n then f (n / p) else 0) = if p ∣ n then f (n / p) else 0
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨k, rfl⟩ := hd
    have hpow : Field.pow α (p * k) = 1 := by
      induction k with
      | zero => simp [Field.pow_zero]
      | succ k ih => rw [Nat.mul_succ, Field.pow_add, ih, hα, Field.one_mul]
    rw [hpow, Field.one_mul]
  · rw [ite_eq_right hd, Field.mul_zero]

end FPS

/-- Field homomorphism `Q → PolyQuot g`. -/
def PolyQuot.ofBase {g : Poly Q} (hg : Poly.Irreducible g) :
    @FieldHom Q (PolyQuot g) _ (PolyQuot.field g hg) :=
  letI : Field (PolyQuot g) := PolyQuot.field g hg
  { toFun := fun c => PolyQuot.mk g (Poly.const c)
    map_zero := by
      apply congrArg (PolyQuot.mk g)
      apply Poly.ext; funext n; show (if n = 0 then (0 : Q) else 0) = 0; split <;> rfl
    map_one := rfl
    map_add := fun a b => by
      apply congrArg (PolyQuot.mk g)
      apply Poly.ext; funext n
      show (if n = 0 then a + b else 0) = (if n = 0 then a else 0) + (if n = 0 then b else 0)
      split
      · rfl
      · exact (Field.add_zero 0).symm
    map_mul := fun a b => by
      apply congrArg (PolyQuot.mk g)
      apply Poly.ext; funext n
      cases n with
      | zero =>
        show a * b = finSum 1 (fun i => (if i = 0 then a else 0) * (if 0 - i = 0 then b else 0))
        simp [finSum, AbGroup.zero_add]
      | succ n =>
        show (0 : Q) = finSum (n + 2) (fun i => (if i = 0 then a else 0) * (if n + 1 - i = 0 then b else 0))
        rw [AbGroup.finSum_congr (g := fun _ => (0 : Q)) (fun i _ => by
          by_cases hi : i = 0
          · subst hi; simp [Field.mul_zero]
          · simp [hi, Field.zero_mul])]
        exact (AbGroup.finSum_zero _).symm }

theorem PolyQuot.mk_finSum {g : Poly Q} (hg : Poly.Irreducible g) (n : Nat) (f : Nat → Poly Q) :
    letI : Field (PolyQuot g) := PolyQuot.field g hg
    PolyQuot.mk g (finSum n f) = finSum n (fun i => PolyQuot.mk g (f i)) := by
  letI : Field (PolyQuot g) := PolyQuot.field g hg
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + PolyQuot.mk g (f n)) ih

theorem PolyQuot.mk_pow {g : Poly Q} (hg : Poly.Irreducible g) (a : Poly Q) (k : Nat) :
    letI : Field (PolyQuot g) := PolyQuot.field g hg
    PolyQuot.mk g (Poly.pow a k) = Field.pow (PolyQuot.mk g a) k := by
  letI : Field (PolyQuot g) := PolyQuot.field g hg
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· * PolyQuot.mk g a) ih

/-- Every element of `PolyQuot g` is a `Q`-linear combination of `1, t, ..., t^{e-1}` (`e = deg g`). -/
theorem PolyQuot.basis_decomp {g : Poly Q} (hg : Poly.Irreducible g) (x : PolyQuot g) :
    letI : Field (PolyQuot g) := PolyQuot.field g hg
    let ι := PolyQuot.ofBase hg
    let t : PolyQuot g := PolyQuot.mk g Poly.X
    ∃ c : Nat → Q, x = finSum (Poly.deg g) (fun i => ι.toFun (c i) * Field.pow t i) := by
  letI : Field (PolyQuot g) := PolyQuot.field g hg
  let ι := PolyQuot.ofBase hg
  let t : PolyQuot g := PolyQuot.mk g Poly.X
  have hg0 : g ≠ 0 := fun h0 => by subst h0; have := hg.1; simp [Poly.deg_zero] at this
  induction x using Quotient.ind with | _ a =>
  obtain ⟨q, r, ha_eq, hr⟩ := Poly.divMod hg0 a
  refine ⟨fun i => r.val i, ?_⟩
  have hmk : PolyQuot.mk g a = PolyQuot.mk g r := by
    apply Quotient.sound; show PolyRel g a r
    refine ⟨q, ?_⟩
    rw [ha_eq]
    show (q * g + r) + (-r) = q * g
    rw [AbGroup.add_assoc, AbGroup.add_neg, AbGroup.add_zero]
  change PolyQuot.mk g a = _
  rw [hmk]
  have hXpow : ∀ i, Poly.pow Poly.X i = Poly.monom (1 : Q) i := by
    intro i; induction i with
    | zero => apply Poly.ext; funext k; rfl
    | succ i ih =>
      show Poly.pow Poly.X i * Poly.X = Poly.monom 1 (i + 1)
      rw [ih]; apply Poly.ext; funext k
      show finSum (k + 1) (fun j => (if j = i then (1 : Q) else 0) * (if k - j = 1 then 1 else 0))
         = if k = i + 1 then 1 else 0
      by_cases hk : k = i + 1
      · subst hk
        rw [ite_eq_left rfl, AbGroup.finSum_single (k := i) (by omega)]
        · simp [Field.one_mul]
        · intro j _ hne; simp [hne, Field.zero_mul]
      · rw [ite_eq_right hk]
        rw [AbGroup.finSum_congr (g := fun _ => (0 : Q)) (fun j _ => by
          by_cases hji : j = i
          · subst hji; have hne1 : k - j ≠ 1 := by omega
            simp [hne1, Field.mul_zero]
          · simp [hji, Field.zero_mul])]
        exact AbGroup.finSum_zero _
  have hr_eq : r = finSum (Poly.deg g) (fun i => Poly.const (r.val i) * Poly.pow Poly.X i) := by
    apply Poly.ext; funext k
    have hfin : ∀ m, (finSum m (fun i => Poly.const (r.val i) * Poly.pow Poly.X i)).val k
        = if k < m then r.val k else 0 := by
      intro m; induction m with
      | zero => simp [finSum]; rfl
      | succ m ihm =>
        show (finSum m (fun i => Poly.const (r.val i) * Poly.pow Poly.X i)).val k
             + (Poly.const (r.val m) * Poly.pow Poly.X m).val k = if k < m + 1 then r.val k else 0
        rw [ihm, hXpow m]
        have hterm : (Poly.const (r.val m) * Poly.monom (1 : Q) m).val k = if k = m then r.val m else 0 := by
          show finSum (k + 1) (fun j => (if j = 0 then r.val m else 0) * (if k - j = m then 1 else 0)) = _
          rw [AbGroup.finSum_single (k := 0) (Nat.zero_lt_succ k)]
          · simp [Nat.sub_zero]; by_cases hkm : k = m
            · subst hkm; simp [Field.mul_one]
            · simp [hkm, Field.mul_zero]
          · intro j _ hne; simp [hne, Field.zero_mul]
        rw [hterm]
        by_cases hkm : k < m
        · have h1 : k ≠ m := by omega
          have h2 : k < m + 1 := by omega
          simp [hkm, h1, h2, Field.add_zero]
        · by_cases hke : k = m
          · subst hke; simp [Field.zero_add]
          · have h2 : ¬ (k < m + 1) := by omega
            simp [hkm, hke, h2, Field.add_zero]
    rw [hfin (Poly.deg g)]
    by_cases hkd : k < Poly.deg g
    · rw [ite_eq_left hkd]
    · rw [ite_eq_right hkd]
      rcases hr with hr0 | hrdeg
      · rw [hr0]; rfl
      · by_cases hr0' : r = 0
        · rw [hr0']; rfl
        · exact (Poly.deg_spec hr0').2 k (by omega)
  conv => lhs; rw [hr_eq]
  rw [PolyQuot.mk_finSum hg]
  apply AbGroup.finSum_congr; intro i _
  show PolyQuot.mk g (Poly.const (r.val i) * Poly.pow Poly.X i)
     = PolyQuot.mk g (Poly.const (r.val i)) * Field.pow (PolyQuot.mk g Poly.X) i
  rw [← PolyQuot.mk_pow hg]
  rfl

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Modular inverse modulo a prime `p`: for `0 < r < p`, `∃ u v, u * r = 1 + v * p`. -/
theorem prime_bezout {p r : Nat} (hp : IsPrime p) (hr1 : 0 < r) (hr2 : r < p) :
    ∃ u v : Nat, u * r = 1 + v * p := by
  -- Use Int.gcdA / Int.gcdB or Nat.gcd = 1!
  have hgcd : Nat.gcd r p = 1 := by
    have hd : Nat.gcd r p ∣ p := Nat.gcd_dvd_right r p
    rcases hp.2 _ hd with h1 | h2
    · exact h1
    · have hdr : Nat.gcd r p ∣ r := Nat.gcd_dvd_left r p
      rw [h2] at hdr
      have hle : p ≤ r := Nat.le_of_dvd hr1 hdr
      omega
  -- By strong induction or pigeonhole on `{k * r % p : k < p}`, some `1 ≤ u < p` has `(u * r) % p = 1`!
  -- Actually, even simpler: prove existence of u < p with (u * r) % p = 1 by injectivity of k ↦ (k * r) % p on Fin p!
  -- Let's use Nat.gcd_eq_gcd_ab? No, pigeonhole on Fin p -> Fin p is 15 lines!
  have hinj : ∀ a b : Nat, a < p → b < p → (a * r) % p = (b * r) % p → a = b := by
    intro a b ha hb hmod
    by_cases hle : a ≤ b
    · have hdvd : p ∣ ((b - a) * r) := by
        have h1 : (b - a) * r = b * r - a * r := Nat.sub_mul b a r
        rw [h1]
        have hle2 : a * r ≤ b * r := Nat.mul_le_mul_right r hle
        exact Nat.dvd_of_mod_eq_zero (by
          have hadd : (b * r - a * r + a * r) % p = (b * r) % p := by rw [Nat.sub_add_cancel hle2]
          rw [Nat.add_mod, hmod] at hadd
          have hlt1 : (b * r - a * r) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
          have hlt2 : (b * r) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
          have hsum_mod : ((b * r - a * r) % p + (b * r) % p) % p = (b * r) % p := hadd
          by_cases hlt : (b * r - a * r) % p + (b * r) % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hsum_mod; omega
          · have hsub : ((b * r - a * r) % p + (b * r) % p) % p = (b * r - a * r) % p + (b * r) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hsum_mod; omega)
      have hcop : Nat.Coprime p r := by
        unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd
      have hdvd2 : p ∣ (b - a) := hcop.dvd_of_dvd_mul_right hdvd
      by_cases h0 : b - a = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hdvd2; omega
    · have hdvd : p ∣ ((a - b) * r) := by
        have h1 : (a - b) * r = a * r - b * r := Nat.sub_mul a b r
        rw [h1]
        have hle2 : b * r ≤ a * r := Nat.mul_le_mul_right r (by omega)
        exact Nat.dvd_of_mod_eq_zero (by
          have hadd : (a * r - b * r + b * r) % p = (a * r) % p := by rw [Nat.sub_add_cancel hle2]
          rw [Nat.add_mod, ← hmod] at hadd
          have hlt1 : (a * r - b * r) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
          have hlt2 : (a * r) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
          by_cases hlt : (a * r - b * r) % p + (a * r) % p < p
          · rw [Nat.mod_eq_of_lt hlt] at hadd; omega
          · have hsub : ((a * r - b * r) % p + (a * r) % p) % p = (a * r - b * r) % p + (a * r) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hadd; omega)
      have hcop : Nat.Coprime p r := by
        unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd
      have hdvd2 : p ∣ (a - b) := hcop.dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by omega) hdvd2; omega
  -- An injective map Fin p → Fin p is surjective!
  have hsurj : ∀ (n : Nat) (φ : Nat → Nat),
      (∀ i, i < n → φ i < n) →
      (∀ i j, i < n → j < n → φ i = φ j → i = j) →
      ∀ y, y < n → ∃ x, x < n ∧ φ x = y := by
    intro n
    induction n with
    | zero => intro _ _ _ y hy; omega
    | succ n ih =>
      intro φ hlt hinj' y hy
      by_cases hhit : ∃ x, x < n + 1 ∧ φ x = n
      · obtain ⟨x0, hx0, hfx0⟩ := hhit
        by_cases hyn : y = n
        · exact ⟨x0, hx0, hyn ▸ hfx0⟩
        · -- Swap x0 and n in φ to get an injective map on Fin n
          let ψ : Nat → Nat := fun i => if i = x0 then φ n else φ i
          have hψ_lt : ∀ i, i < n → ψ i < n := by
            intro i hi
            simp only [ψ]
            by_cases hix : i = x0
            · rw [ite_eq_left hix]
              have hne : φ n ≠ n := by
                intro hfn
                have := hinj' n x0 (Nat.lt_succ_self n) hx0 (hfn.trans hfx0.symm)
                omega
              have := hlt n (Nat.lt_succ_self n); omega
            · rw [ite_eq_right hix]
              have hne : φ i ≠ n := by
                intro hfi
                have := hinj' i x0 (Nat.lt_succ_of_lt hi) hx0 (hfi.trans hfx0.symm)
                exact hix this
              have := hlt i (Nat.lt_succ_of_lt hi); omega
          have hψ_inj : ∀ i j, i < n → j < n → ψ i = ψ j → i = j := by
            intro i j hi hj heq
            simp only [ψ] at heq
            by_cases hix : i = x0
            · by_cases hjx : j = x0
              · exact hix.trans hjx.symm
              · rw [ite_eq_left hix, ite_eq_right hjx] at heq
                have := hinj' n j (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hj) heq
                omega
            · by_cases hjx : j = x0
              · rw [ite_eq_right hix, ite_eq_left hjx] at heq
                have := hinj' i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) heq
                omega
              · rw [ite_eq_right hix, ite_eq_right hjx] at heq
                exact hinj' i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) heq
          obtain ⟨x, hx, hψx⟩ := ih ψ hψ_lt hψ_inj y (by omega)
          by_cases hxx0 : x = x0
          · simp only [ψ, hxx0, ↓reduceIte] at hψx
            exact ⟨n, Nat.lt_succ_self n, hψx⟩
          · simp only [ψ, hxx0, ↓reduceIte] at hψx
            exact ⟨x, Nat.lt_succ_of_lt hx, hψx⟩
      · -- φ maps all of Fin (n+1) into Fin n; contradiction by applying ih to φ restricted to Fin n!
        exfalso
        have hlt' : ∀ i, i < n → φ i < n := by
          intro i hi
          have hne : φ i ≠ n := fun h => hhit ⟨i, Nat.lt_succ_of_lt hi, h⟩
          have := hlt i (Nat.lt_succ_of_lt hi); omega
        have hinj'' : ∀ i j, i < n → j < n → φ i = φ j → i = j :=
          fun i j hi hj h => hinj' i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) h
        have hfn_lt : φ n < n := by
          have hne : φ n ≠ n := fun h => hhit ⟨n, Nat.lt_succ_self n, h⟩
          have := hlt n (Nat.lt_succ_self n); omega
        obtain ⟨x, hx, hfx⟩ := ih φ hlt' hinj'' (φ n) hfn_lt
        have := hinj' x n (Nat.lt_succ_of_lt hx) (Nat.lt_succ_self n) hfx
        omega
  obtain ⟨u, hu, humod⟩ := hsurj p (fun k => (k * r) % p) (fun k _ => Nat.mod_lt _ (by have := hp.1; omega)) hinj 1 (by have := hp.1; omega)
  refine ⟨u, (u * r) / p, ?_⟩
  have hdiv := Nat.div_add_mod (u * r) p
  rw [humod] at hdiv
  rw [Nat.mul_comm p ((u * r) / p)] at hdiv
  omega

/-- Prime arithmetic-progression extraction preserves `IsAlg`. -/
theorem IsAlg.apExtract_prime {p : Nat} (hp : IsPrime p) (a : Nat) (ha : a < p)
    {f : FPS Q} (hf : IsAlg f) : IsAlg (FPS.apExtract p a f) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  -- 1. Cyclotomic polynomial 1 + X + ... + X^{p-1} has degree p - 1 ≥ 1
  let cyc : Poly Q := ⟨fun k => if k < p then 1 else 0, ⟨p, fun k hk => ite_eq_right (by omega)⟩⟩
  have hcyc_deg : Poly.deg cyc = p - 1 := by
    apply Poly.deg_eq_of_spec
    · show (if p - 1 < p then (1 : Q) else 0) ≠ 0
      rw [ite_eq_left (by omega)]
      exact Ne.symm Field.zero_ne_one
    · intro k hk
      show (if k < p then (1 : Q) else 0) = 0
      exact ite_eq_right (by omega)
  obtain ⟨g, hg, ⟨qg, hqg⟩⟩ := Poly.exists_irred_factor cyc (by rw [hcyc_deg]; have := hp.1; omega)
  letI : Field (PolyQuot g) := PolyQuot.field g hg
  let ι : FieldHom Q (PolyQuot g) := PolyQuot.ofBase hg
  let ζ : PolyQuot g := PolyQuot.mk g Poly.X
  let e : Nat := Poly.deg g
  have he_pos : 1 ≤ e := hg.1
  -- 2. Show finSum p (fun i => ζ^i) = 0, ζ^p = 1, ζ ≠ 1
  have hcyc_sum : finSum p (fun i => Field.pow ζ i) = 0 := by
    have hcyc_poly : cyc = finSum p (fun i => Poly.pow Poly.X i) := by
      have hXpow : ∀ i, Poly.pow (Poly.X : Poly Q) i = Poly.monom 1 i := by
        intro i; induction i with
        | zero => apply Poly.ext; funext k; rfl
        | succ i ih =>
          show Poly.pow Poly.X i * Poly.X = Poly.monom 1 (i + 1)
          rw [ih]; apply Poly.ext; funext k
          show finSum (k + 1) (fun j => (if j = i then (1 : Q) else 0) * (if k - j = 1 then 1 else 0))
             = if k = i + 1 then 1 else 0
          by_cases hk : k = i + 1
          · subst hk
            rw [ite_eq_left rfl, AbGroup.finSum_single (k := i) (by omega)]
            · simp [Field.one_mul]
            · intro j _ hne; simp [hne, Field.zero_mul]
          · rw [ite_eq_right hk]
            rw [AbGroup.finSum_congr (g := fun _ => (0 : Q)) (fun j _ => by
              by_cases hji : j = i
              · subst hji; have hne1 : k - j ≠ 1 := by omega
                simp [hne1, Field.mul_zero]
              · simp [hji, Field.zero_mul])]
            exact AbGroup.finSum_zero _
      apply Poly.ext; funext k
      have hfin : ∀ m, (finSum m (fun i => Poly.pow (Poly.X : Poly Q) i)).val k
          = if k < m then (1 : Q) else 0 := by
        intro m; induction m with
        | zero => simp [finSum]; rfl
        | succ m ihm =>
          show (finSum m (fun i => Poly.pow (Poly.X : Poly Q) i)).val k
               + (Poly.pow (Poly.X : Poly Q) m).val k = if k < m + 1 then 1 else 0
          rw [ihm, hXpow m]
          show (if k < m then (1 : Q) else 0) + (if k = m then 1 else 0) = if k < m + 1 then 1 else 0
          by_cases hkm : k < m
          · have h1 : k ≠ m := by omega
            have h2 : k < m + 1 := by omega
            simp [hkm, h1, h2, Field.add_zero]
          · by_cases hke : k = m
            · subst hke; simp [Field.zero_add]
            · have h2 : ¬ (k < m + 1) := by omega
              simp [hkm, hke, h2, Field.add_zero]
      rw [hfin p]
    have h0 : PolyQuot.mk g cyc = 0 := by
      apply Quotient.sound; show PolyRel g cyc 0
      refine ⟨qg, ?_⟩
      rw [AbGroup.sub_eq, AbGroup.neg_zero, AbGroup.add_zero, hqg]
    rw [hcyc_poly, PolyQuot.mk_finSum hg] at h0
    rw [← h0]
    apply AbGroup.finSum_congr; intro i _
    exact (PolyQuot.mk_pow hg Poly.X i).symm
  have hgeo : ∀ (x : PolyQuot g) (m : Nat),
      (x - 1) * finSum m (fun i => Field.pow x i) = Field.pow x m - 1 := by
    intro x m; induction m with
    | zero => simp [finSum, Field.mul_zero, Field.pow_zero, Field.sub_self]
    | succ m ihm =>
      show (x - 1) * (finSum m (fun i => Field.pow x i) + Field.pow x m) = Field.pow x m * x - 1
      rw [Field.left_distrib, ihm, Field.sub_eq x 1, Field.right_distrib, Field.neg_mul, Field.one_mul,
          Field.mul_comm x (Field.pow x m), Field.sub_eq, Field.sub_eq,
          AbGroup.add_assoc (Field.pow x m) (-1),
          AbGroup.add_comm (-1) (Field.pow x m * x + -(Field.pow x m)),
          ← AbGroup.add_assoc (Field.pow x m),
          AbGroup.add_comm (Field.pow x m * x) (-(Field.pow x m)),
          ← AbGroup.add_assoc (Field.pow x m) (-(Field.pow x m)),
          AbGroup.add_neg, AbGroup.zero_add]
  have hpow1_all : ∀ n : Nat, Field.pow (1 : PolyQuot g) n = 1 := by
    intro n; induction n with | zero => rfl | succ n ih => rw [Field.pow_succ, ih, Field.one_mul]
  have hζp : Field.pow ζ p = 1 := by
    have h1 := hgeo ζ p
    rw [hcyc_sum, Field.mul_zero] at h1
    exact Field.sub_eq_zero.mp h1.symm
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hsum1 : finSum p (fun i => Field.pow ζ i) = Field.ofNat p := by
      have hof : ∀ m, finSum m (fun _ => (1 : PolyQuot g)) = Field.ofNat m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => show finSum m _ + 1 = Field.ofNat m + 1; rw [ih]
      rw [h1, AbGroup.finSum_congr (g := fun _ => (1 : PolyQuot g)) (fun i _ => hpow1_all i), hof p]
    rw [hsum1] at hcyc_sum
    have h0 : ι.toFun (Field.ofNat p) = ι.toFun 0 := by
      rw [ι.map_ofNat, ι.map_zero]; exact hcyc_sum
    exact Q.ofNat_ne_zero (by omega) (ι.injective h0)
  -- 3. Orthogonality of p-th roots of unity: ∑_{j<p} ζ^{j*k} = if p ∣ k then ofNat p else 0
  have horth : ∀ k : Nat,
      finSum p (fun j => Field.pow ζ (j * k)) = if p ∣ k then Field.ofNat p else 0 := by
    intro k
    have hpow_mul : ∀ (x : PolyQuot g) (a b : Nat), Field.pow x (a * b) = Field.pow (Field.pow x b) a := by
      intro x a b; induction a with
      | zero => simp [Field.pow_zero]
      | succ a ih => rw [Nat.succ_mul, Field.pow_add, ih, Field.pow_succ]
    rw [AbGroup.finSum_congr (g := fun j => Field.pow (Field.pow ζ k) j) (fun j _ => hpow_mul ζ j k)]
    by_cases hdk : p ∣ k
    · rw [ite_eq_left hdk]
      obtain ⟨q, rfl⟩ := hdk
      have hζk : Field.pow ζ (p * q) = 1 := by
        rw [Nat.mul_comm, hpow_mul, hζp, hpow1_all]
      rw [hζk]
      have hof : ∀ m, finSum m (fun _ => (1 : PolyQuot g)) = Field.ofNat m := by
        intro m; induction m with | zero => rfl | succ m ih => show finSum m _ + 1 = Field.ofNat m + 1; rw [ih]
      rw [AbGroup.finSum_congr (g := fun _ => (1 : PolyQuot g)) (fun i _ => hpow1_all i), hof p]
    · rw [ite_eq_right hdk]
      have hζk_ne1 : Field.pow ζ k ≠ 1 := by
        intro h1
        let r := k % p
        have hr1 : 0 < r := by
          have : k % p ≠ 0 := fun h => hdk (Nat.dvd_of_mod_eq_zero h)
          omega
        have hr2 : r < p := Nat.mod_lt k hp_pos
        have hζr : Field.pow ζ r = 1 := by
          have hk : k = p * (k / p) + r := (Nat.div_add_mod k p).symm
          have hq1 : Field.pow ζ (p * (k / p)) = 1 := by
            rw [Nat.mul_comm, hpow_mul, hζp, hpow1_all]
          rw [hk, Field.pow_add, hq1, Field.one_mul] at h1
          exact h1
        obtain ⟨u, v, huv⟩ := prime_bezout hp hr1 hr2
        have hLHS : Field.pow ζ (u * r) = 1 := by
          rw [hpow_mul, hζr, hpow1_all]
        have hRHS : Field.pow ζ (1 + v * p) = ζ := by
          rw [Field.pow_add, Field.pow_succ, Field.pow_zero, Field.one_mul, hpow_mul, hζp, hpow1_all, Field.mul_one]
        rw [huv, hRHS] at hLHS
        exact hζ_ne1 hLHS
      have hg0 := hgeo (Field.pow ζ k) p
      have hkp : Field.pow (Field.pow ζ k) p = 1 := by
        rw [← hpow_mul, Nat.mul_comm, hpow_mul, hζp, hpow1_all]
      rw [hkp, Field.sub_self] at hg0
      rcases Field.mul_eq_zero hg0 with hne | hsum0
      · exact absurd (Field.sub_eq_zero.mp hne) hζk_ne1
      · exact hsum0
  -- 4. Build FinAlgSpan ι for the base field K = PolyQuot g (spanned by 1, ζ, ..., ζ^{e-1})
  let wK : Nat → FPSLoc ι := fun t => FPSLoc.ofFPS (FPS.const (Field.pow ζ t))
  have hconst_in_K : ∀ x : PolyQuot g, InSpan ι e wK (FPSLoc.ofFPS (FPS.const x)) := by
    intro x
    obtain ⟨c, hx⟩ := PolyQuot.basis_decomp hg x
    refine ⟨fun i => RatFunc.ofPoly (Poly.const (c i)), ?_⟩
    have hconst_fin : ∀ m (φ : Nat → PolyQuot g),
        FPS.const (finSum m φ) = finSum m (fun i => FPS.const (φ i)) := by
      intro m φ; induction m with
      | zero => funext n; show (if n = 0 then (0 : PolyQuot g) else 0) = 0; split <;> rfl
      | succ m ih =>
        funext n
        show (if n = 0 then finSum m φ + φ m else 0)
           = (finSum m (fun i => FPS.const (φ i))) n + (if n = 0 then φ m else 0)
        rw [← ih]
        show (if n = 0 then finSum m φ + φ m else 0)
           = (if n = 0 then finSum m φ else 0) + (if n = 0 then φ m else 0)
        split
        · rfl
        · exact (Field.add_zero 0).symm
    rw [hx, hconst_fin, FPSLoc.ofFPS_finSum]
    apply AbGroup.finSum_congr; intro i _
    rw [FPSLoc.ofFPS_smul_poly]
    apply congrArg FPSLoc.ofFPS
    funext n
    cases n with
    | zero =>
      show ι.toFun (c i) * Field.pow ζ i
         = finSum 1 (fun j => ι.toFun (if j = 0 then c i else 0) * (if 0 - j = 0 then Field.pow ζ i else 0))
      simp [finSum, AbGroup.zero_add]
    | succ n =>
      show (0 : PolyQuot g)
         = finSum (n + 2) (fun j => ι.toFun (if j = 0 then c i else 0) * (if n + 1 - j = 0 then Field.pow ζ i else 0))
      rw [AbGroup.finSum_congr (g := fun _ => (0 : PolyQuot g)) (fun j _ => by
        by_cases hj : j = 0
        · subst hj; simp [Field.mul_zero]
        · simp [hj, ι.map_zero, Field.zero_mul])]
      exact (AbGroup.finSum_zero _).symm
  let hSK : FinAlgSpan ι := {
    N := e
    w := wK
    one_mem := by
      have : (1 : FPS (PolyQuot g)) = FPS.const 1 := rfl
      rw [this]; exact hconst_in_K 1
    mul_mem := fun i j _ _ => by
      have hmul : wK i * wK j = FPSLoc.ofFPS (FPS.const (Field.pow ζ i * Field.pow ζ j)) := by
        show FPSLoc.ofFPS (FPS.const (Field.pow ζ i)) * FPSLoc.ofFPS (FPS.const (Field.pow ζ j)) = _
        rw [← FPSLoc.ofFPS_mul]; apply congrArg FPSLoc.ofFPS
        funext n; cases n with
        | zero =>
          show finSum 1 (fun k => (if k = 0 then Field.pow ζ i else 0) * (if 0 - k = 0 then Field.pow ζ j else 0))
             = Field.pow ζ i * Field.pow ζ j
          simp [finSum, AbGroup.zero_add]
        | succ n =>
          show finSum (n + 2) (fun k => (if k = 0 then Field.pow ζ i else 0) * (if n + 1 - k = 0 then Field.pow ζ j else 0)) = 0
          rw [AbGroup.finSum_congr (g := fun _ => (0 : PolyQuot g)) (fun k _ => by
            by_cases hk : k = 0
            · subst hk; simp [Field.mul_zero]
            · simp [hk, Field.zero_mul])]
          exact AbGroup.finSum_zero _
      rw [hmul]; exact hconst_in_K _
  }
  -- 5. For each j < p, f_j = twist (ζ^j) (ι.liftFPS f) lies in a FinAlgSpan ι!
  obtain ⟨d, pf, hpd, hpeq⟩ := hf
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0; simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hpeq
      exact absurd (Poly.ext hpeq) hpd
    · omega
  obtain ⟨C, Qp, hC, hCQ⟩ := Poly.exists_powSubst_mul_of_ne_zero hpd hp_pos
  have hC_m : Poly.powSubst p C ≠ 0 := by
    intro h0; apply hC; apply Poly.ext
    rw [Poly.val_zero, ← FPS.contract_powSubst hp_pos C.val]
    have h0' : FPS.powSubst p C.val = 0 := congrArg Subtype.val h0
    rw [h0']; rfl
  have hC_rf : (RatFunc.ofPoly (Poly.powSubst p C) : RatFunc Q) ≠ 0 := by
    intro h0
    have hr : RFRel ⟨Poly.powSubst p C, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ :=
      Quotient.exact h0
    unfold RFRel at hr; simp only [Poly.mul_one] at hr; exact hC_m hr
  -- Helper: any twisted polynomial twist α (ι.liftFPS P.val) is in hSK!
  have htwist_poly_in_K : ∀ (α : PolyQuot g) (P : Poly Q),
      InSpan ι hSK.N hSK.w (FPSLoc.ofFPS (FPS.twist α (ι.liftFPS P.val))) := by
    intro α P
    obtain ⟨B, hB⟩ := P.property
    have hP_sum : FPS.twist α (ι.liftFPS P.val)
        = finSum B (fun k => FPS.const (Field.pow α k) * ι.liftFPS (Poly.monom (P.val k) k).val) := by
      funext n
      have hfin : ∀ m, (finSum m (fun k => FPS.const (Field.pow α k) * ι.liftFPS (Poly.monom (P.val k) k).val)) n
          = if n < m then Field.pow α n * ι.toFun (P.val n) else 0 := by
        intro m; induction m with
        | zero => simp [finSum]; rfl
        | succ m ihm =>
          show (finSum m (fun k => FPS.const (Field.pow α k) * ι.liftFPS (Poly.monom (P.val k) k).val)) n
               + (FPS.const (Field.pow α m) * ι.liftFPS (Poly.monom (P.val m) m).val) n = _
          rw [ihm]
          have hterm : (FPS.const (Field.pow α m) * ι.liftFPS (Poly.monom (P.val m) m).val) n
              = if n = m then Field.pow α m * ι.toFun (P.val m) else 0 := by
            rw [← FPS.smul_eq_const_mul]
            show Field.pow α m * ι.toFun (if n = m then P.val m else 0) = _
            by_cases hnm : n = m
            · subst hnm; simp
            · simp [hnm, ι.map_zero, Field.mul_zero]
          rw [hterm]
          by_cases hnm : n < m
          · have h1 : n ≠ m := by omega
            have h2 : n < m + 1 := by omega
            simp [hnm, h1, h2, Field.add_zero]
          · by_cases hne : n = m
            · subst hne; simp [Field.zero_add]
            · have h2 : ¬ (n < m + 1) := by omega
              simp [hnm, hne, h2, Field.add_zero]
      rw [hfin B]
      show Field.pow α n * ι.toFun (P.val n) = if n < B then Field.pow α n * ι.toFun (P.val n) else 0
      by_cases hnB : n < B
      · rw [ite_eq_left hnB]
      · rw [ite_eq_right hnB, hB n (by omega), ι.map_zero, Field.mul_zero]
    rw [hP_sum, FPSLoc.ofFPS_finSum]
    apply InSpan.finSum_mem; intro k _
    rw [FPS.mul_comm, ← FPSLoc.ofFPS_smul_poly]
    exact (hconst_in_K (Field.pow α k)).smul _
  -- Now for any j < p, build a FinAlgSpan ι containing f_j = twist (ζ^j) (ι.liftFPS f)
  have hfj_span : ∀ j : Nat, ∃ S : FinAlgSpan ι,
      InSpan ι S.N S.w (FPSLoc.ofFPS (FPS.twist (Field.pow ζ j) (ι.liftFPS f))) := by
    intro j
    let α : PolyQuot g := Field.pow ζ j
    have hαp : Field.pow α p = 1 := by
      have hpow_mul : ∀ a b, Field.pow ζ (a * b) = Field.pow (Field.pow ζ b) a := by
        intro a b; induction a with
        | zero => simp [Field.pow_zero]
        | succ a ih => rw [Nat.succ_mul, Field.pow_add, ih, Field.pow_succ]
      rw [← hpow_mul p j, Nat.mul_comm, hpow_mul j p, hζp]
      induction j with | zero => rfl | succ t ih => rw [Field.pow_succ, ih, Field.one_mul]
    let fj : FPS (PolyQuot g) := FPS.twist α (ι.liftFPS f)
    -- Multiply hpeq by Qp, lift to K, twist by α: leading coeff is powSubst p C!
    have hmul_eq : finSum (d + 1) (fun i => (Qp * pf i).val * FPS.pow f i) = 0 := by
      have h1 : Qp.val * finSum (d + 1) (fun i => (pf i).val * FPS.pow f i) = 0 := by
        rw [hpeq, FPS.mul_zero]
      have hmul_fin : ∀ m (φ : Nat → FPS Q), Qp.val * finSum m φ = finSum m (fun i => Qp.val * φ i) := by
        intro m φ; induction m with | zero => exact FPS.mul_zero _ | succ m ih => simp only [finSum, FPS.left_distrib, ih]
      rw [hmul_fin] at h1
      rw [← h1]
      apply AbGroup.finSum_congr; intro i _
      show (Qp.val * (pf i).val) * FPS.pow f i = Qp.val * ((pf i).val * FPS.pow f i)
      exact FPS.mul_assoc _ _ _
    have htw_eq : finSum (d + 1) (fun i => FPS.twist α (ι.liftFPS (Qp * pf i).val) * FPS.pow fj i) = 0 := by
      have h1 : FPS.twist α (ι.liftFPS (finSum (d + 1) (fun i => (Qp * pf i).val * FPS.pow f i))) = 0 := by
        rw [hmul_eq, ι.liftFPS_zero, FPS.twist_zero]
      rw [ι.liftFPS_finSum, FPS.twist_finSum] at h1
      rw [← h1]
      apply AbGroup.finSum_congr; intro i _
      rw [ι.liftFPS_mul, ι.liftFPS_pow, FPS.twist_mul, FPS.twist_pow]
    -- Leading term (i = d) has coefficient ι.liftFPS (Poly.powSubst p C).val!
    have hlead : FPS.twist α (ι.liftFPS (Qp * pf d).val) = ι.liftFPS (Poly.powSubst p C).val := by
      rw [← hCQ]
      have hlift_sub : ι.liftFPS (Poly.powSubst p C).val = FPS.powSubst p (ι.liftFPS C.val) := by
        funext n
        show ι.toFun (if p ∣ n then C.val (n / p) else 0) = if p ∣ n then ι.toFun (C.val (n / p)) else 0
        split
        · rfl
        · exact ι.map_zero
      rw [hlift_sub, FPS.twist_powSubst_eq hαp]
    -- Basis of size e * d: w (t * d + i) = wK t * ofFPS (fj^i) (t < e, i < d)
    let N := e * d
    let w : Nat → FPSLoc ι := fun k => wK (k / d) * FPSLoc.ofFPS (FPS.pow fj (k % d))
    have hpair : ∀ t i, t < e → i < d → InSpan ι N w (wK t * FPSLoc.ofFPS (FPS.pow fj i)) := by
      intro t i ht hi
      have hidx : t * d + i < N := by
        calc t * d + i < t * d + d := Nat.add_lt_add_left hi _
          _ = (t + 1) * d := by rw [Nat.succ_mul]
          _ ≤ e * d := Nat.mul_le_mul_right d ht
      have hdiv : (t * d + i) / d = t := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
      have hmod : (t * d + i) % d = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have heq : w (t * d + i) = wK t * FPSLoc.ofFPS (FPS.pow fj i) := by simp only [w, hdiv, hmod]
      rw [← heq]; exact InSpan.gen hidx
    have hK_mul_fj : ∀ u i, InSpan ι hSK.N hSK.w u → i < d → InSpan ι N w (u * FPSLoc.ofFPS (FPS.pow fj i)) := by
      intro u i hu hi
      obtain ⟨a, rfl⟩ := hu
      rw [FPSLoc.mul_finSum_right]
      apply InSpan.finSum_mem; intro t ht
      rw [← FPSLoc.smul_mul_left]
      exact (hpair t i ht hi).smul (a t)
    have hK_mul_w : ∀ u k, InSpan ι hSK.N hSK.w u → k < N → InSpan ι N w (u * w k) := by
      intro u k hu hk
      have ht : k / d < e := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
      have hi : k % d < d := Nat.mod_lt k (by omega)
      show InSpan ι N w (u * (wK (k / d) * FPSLoc.ofFPS (FPS.pow fj (k % d))))
      rw [← FPSLoc.mul_assoc]
      exact hK_mul_fj _ (k % d) (hSK.mul_closed hu (InSpan.gen ht)) hi
    have hK_mul_span : ∀ u v, InSpan ι hSK.N hSK.w u → InSpan ι N w v → InSpan ι N w (u * v) := by
      intro u v hu hv
      obtain ⟨b, rfl⟩ := hv
      rw [FPSLoc.mul_finSum_left]
      apply InSpan.finSum_mem; intro k hk
      rw [← FPSLoc.smul_mul_right]
      exact (hK_mul_w u k hu hk).smul (b k)
    -- Show fj^d ∈ span(w) using htw_eq!
    have hfjd : InSpan ι N w (FPSLoc.ofFPS (FPS.pow fj d)) := by
      have h0 : FPSLoc.ofFPS (ι := ι) (finSum (d + 1) (fun i => FPS.twist α (ι.liftFPS (Qp * pf i).val) * FPS.pow fj i)) = 0 := by
        rw [htw_eq]; rfl
      rw [FPSLoc.ofFPS_finSum] at h0
      have hsplit : finSum d (fun i => FPSLoc.ofFPS (ι := ι) (FPS.twist α (ι.liftFPS (Qp * pf i).val) * FPS.pow fj i))
                  + VecSpace.smul (RatFunc.ofPoly (Poly.powSubst p C)) (FPSLoc.ofFPS (FPS.pow fj d)) = 0 := by
        rw [← h0]
        show finSum d _ + VecSpace.smul (RatFunc.ofPoly (Poly.powSubst p C)) (FPSLoc.ofFPS (FPS.pow fj d))
           = finSum d _ + FPSLoc.ofFPS (FPS.twist α (ι.liftFPS (Qp * pf d).val) * FPS.pow fj d)
        rw [hlead, FPSLoc.ofFPS_smul_poly]
      have hneg : VecSpace.smul (RatFunc.ofPoly (Poly.powSubst p C)) (FPSLoc.ofFPS (ι := ι) (FPS.pow fj d))
                = -(finSum d (fun i => FPSLoc.ofFPS (FPS.twist α (ι.liftFPS (Qp * pf i).val) * FPS.pow fj i))) := by
        symm; apply AbGroup.neg_eq_of_add_eq_zero; exact hsplit
      have hsol : FPSLoc.ofFPS (ι := ι) (FPS.pow fj d)
                = VecSpace.smul (Field.inv (RatFunc.ofPoly (Poly.powSubst p C)))
                    (-(finSum d (fun i => FPSLoc.ofFPS (FPS.twist α (ι.liftFPS (Qp * pf i).val) * FPS.pow fj i)))) := by
        rw [← hneg, ← VecSpace.mul_smul, Field.inv_mul hC_rf, VecSpace.one_smul]
      rw [hsol]
      apply InSpan.smul; apply InSpan.neg; apply InSpan.finSum_mem
      intro i hi
      rw [FPSLoc.ofFPS_mul]
      exact hK_mul_fj _ i (htwist_poly_in_K α (Qp * pf i)) hi
    -- By induction on k, fj^k ∈ span(w) for all k!
    have hone1 : ∀ u : FPSLoc ι, FPSLoc.ofFPS 1 * u = u := by
      intro u; induction u using Quotient.ind with | _ x =>
      apply Quotient.sound; show FPSLocRel ι _ _; unfold FPSLocRel FPSLoc.mulPre
      simp only [FPS.one_mul, Poly.one_mul]
    have hfj_pow : ∀ k, InSpan ι N w (FPSLoc.ofFPS (FPS.pow fj k)) := by
      intro k; induction k with
      | zero =>
        rw [← hone1 (FPSLoc.ofFPS (FPS.pow fj 0))]
        exact hK_mul_fj _ 0 hSK.one_mem (by omega)
      | succ k ih =>
        by_cases hlt : k + 1 < d
        · rw [← hone1 (FPSLoc.ofFPS (FPS.pow fj (k + 1)))]
          exact hK_mul_fj _ (k + 1) hSK.one_mem hlt
        · obtain ⟨a, ha⟩ := ih
          rw [FPS.pow_succ, FPSLoc.ofFPS_mul, ha, FPSLoc.mul_finSum_right]
          apply InSpan.finSum_mem; intro m hm
          rw [← FPSLoc.smul_mul_left]
          apply InSpan.smul
          show InSpan ι N w ((wK (m / d) * FPSLoc.ofFPS (FPS.pow fj (m % d))) * FPSLoc.ofFPS fj)
          rw [FPSLoc.mul_assoc, ← FPSLoc.ofFPS_mul, ← FPS.pow_succ]
          have hmt : m / d < e := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
          have hmi : m % d < d := Nat.mod_lt m (by omega)
          by_cases hmi1 : m % d + 1 < d
          · exact hpair (m / d) (m % d + 1) hmt hmi1
          · have heqd : m % d + 1 = d := by omega
            rw [heqd]
            exact hK_mul_span (wK (m / d)) (FPSLoc.ofFPS (FPS.pow fj d)) (InSpan.gen hmt) hfjd
    refine ⟨⟨N, w, hfj_pow 0, ?_⟩, ?_⟩
    · intro k1 k2 hk1 hk2
      have ht1 : k1 / d < e := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk1)
      have ht2 : k2 / d < e := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk2)
      have hrearr : w k1 * w k2 = (wK (k1 / d) * wK (k2 / d)) * FPSLoc.ofFPS (FPS.pow fj (k1 % d + k2 % d)) := by
        simp only [w]
        rw [FPSLoc.mul_assoc, ← FPSLoc.mul_assoc (FPSLoc.ofFPS (FPS.pow fj (k1 % d))),
            FPSLoc.mul_comm (FPSLoc.ofFPS (FPS.pow fj (k1 % d))) (wK (k2 / d)),
            FPSLoc.mul_assoc (wK (k2 / d)), ← FPSLoc.mul_assoc]
        congr 1
        rw [← FPSLoc.ofFPS_mul, ← FPS.pow_add]
      rw [hrearr]
      exact hK_mul_span _ _ (hSK.mul_mem _ _ ht1 ht2) (hfj_pow _)
    · have h1 : fj = FPS.pow fj 1 := (FPS.one_mul fj).symm
      show InSpan ι N w (FPSLoc.ofFPS fj)
      rw [h1]; exact hfj_pow 1
  -- 6. Tensor hSK with all p spans S_0, ..., S_{p-1} by induction on m ≤ p!
  have hSall : ∀ m, ∃ S : FinAlgSpan ι,
      (∀ x : PolyQuot g, InSpan ι S.N S.w (FPSLoc.ofFPS (FPS.const x))) ∧
      (∀ j, j < m → InSpan ι S.N S.w (FPSLoc.ofFPS (FPS.twist (Field.pow ζ j) (ι.liftFPS f)))) := by
    intro m; induction m with
    | zero => exact ⟨hSK, hconst_in_K, fun _ h => by omega⟩
    | succ m ih =>
      obtain ⟨S1, hK1, hfj1⟩ := ih
      obtain ⟨S2, hfm⟩ := hfj_span m
      obtain ⟨S, hs1, hs2⟩ := FinAlgSpan.tensor S1 S2
      refine ⟨S, fun x => hs1 _ (hK1 x), fun j hj => ?_⟩
      by_cases hjm : j < m
      · exact hs1 _ (hfj1 j hjm)
      · have hjeq : j = m := by omega
        subst hjeq; exact hs2 _ hfm
  obtain ⟨S, hSK_in, hfj_in⟩ := hSall p
  -- 7. Express ι.liftFPS (apExtract p a f) = p⁻¹ * ∑_{j<p} ζ^{j*(p-a)} * f_j ∈ S!
  apply S.isAlg_of_mem
  have hformula : ι.liftFPS (FPS.apExtract p a f)
      = FPS.const (Field.inv (Field.ofNat p : PolyQuot g)) *
        finSum p (fun j => FPS.const (Field.pow ζ (j * (p - a))) * FPS.twist (Field.pow ζ j) (ι.liftFPS f)) := by
    funext n
    have hp_neK : (Field.ofNat p : PolyQuot g) ≠ 0 := by
      intro h0
      have : ι.toFun (Field.ofNat p) = ι.toFun 0 := by rw [ι.map_ofNat, ι.map_zero]; exact h0
      exact Q.ofNat_ne_zero (by omega) (ι.injective this)
    rw [← FPS.smul_eq_const_mul]
    have hfin_eval : ∀ m (φ : Nat → FPS (PolyQuot g)), (finSum m φ) n = finSum m (fun j => φ j n) := by
      intro m φ; induction m with | zero => rfl | succ m ih => exact congrArg (· + φ m n) ih
    change ι.toFun (if n % p = a then f n else 0)
       = Field.inv (Field.ofNat p) * (finSum p (fun j =>
           FPS.const (Field.pow ζ (j * (p - a))) * FPS.twist (Field.pow ζ j) (ι.liftFPS f))) n
    rw [hfin_eval]
    have hterm : ∀ j, (FPS.const (Field.pow ζ (j * (p - a))) * FPS.twist (Field.pow ζ j) (ι.liftFPS f)) n
        = Field.pow ζ (j * (p - a + n)) * ι.toFun (f n) := by
      intro j
      rw [← FPS.smul_eq_const_mul]
      show Field.pow ζ (j * (p - a)) * (Field.pow (Field.pow ζ j) n * ι.toFun (f n)) = _
      have hpow_mul : ∀ x y, Field.pow ζ (x * y) = Field.pow (Field.pow ζ x) y := by
        intro x y; induction y with
        | zero => simp [Field.pow_zero]
        | succ y ih => rw [Nat.mul_succ, Field.pow_add, ih, Field.pow_succ]
      rw [← hpow_mul j n, ← Field.mul_assoc, ← Field.pow_add, ← Nat.mul_add]
    rw [AbGroup.finSum_congr (fun j _ => hterm j), ← FPS.finSum_mul_right, horth (p - a + n)]
    have hdvd_iff : p ∣ (p - a + n) ↔ n % p = a := by
      have h1 : (p - a + n) % p = (p - a + n % p) % p := by
        rw [Nat.add_mod, Nat.add_mod (p - a) (n % p), Nat.mod_mod]
      constructor
      · intro hd
        have hmod0 : (p - a + n % p) % p = 0 := by rw [← h1]; exact Nat.mod_eq_zero_of_dvd hd
        have hlt : n % p < p := Nat.mod_lt n hp_pos
        by_cases hlt2 : p - a + n % p < p
        · rw [Nat.mod_eq_of_lt hlt2] at hmod0; omega
        · by_cases hlt3 : p - a + n % p < 2 * p
          · have hsub : (p - a + n % p) % p = p - a + n % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod0; omega
          · omega
      · intro hmod
        apply Nat.dvd_of_mod_eq_zero
        rw [h1, hmod, Nat.sub_add_cancel (by omega), Nat.mod_self]
    by_cases hmod : n % p = a
    · have hd : p ∣ (p - a + n) := hdvd_iff.mpr hmod
      rw [ite_eq_left hmod, ite_eq_left hd, ← Field.mul_assoc, Field.inv_mul hp_neK, Field.one_mul]
    · have hnd : ¬ (p ∣ (p - a + n)) := fun h => hmod (hdvd_iff.mp h)
      rw [ite_eq_right hmod, ite_eq_right hnd, ι.map_zero, Field.zero_mul, Field.mul_zero]
  rw [hformula, FPSLoc.ofFPS_mul, FPSLoc.ofFPS_finSum]
  apply S.mul_closed (hSK_in _)
  apply InSpan.finSum_mem; intro j hj
  rw [FPSLoc.ofFPS_mul]
  exact S.mul_closed (hSK_in _) (hfj_in j hj)

/-- Contraction preserves `IsAlg`: if `IsAlg (powSubst m f)` with `m ≥ 1`, then `IsAlg f`. -/
theorem IsAlg.of_powSubst {m : Nat} (hm : 0 < m) {f : FPS Q} (hf : IsAlg (FPS.powSubst m f)) :
    IsAlg f := by
  let g := FPS.powSubst m f
  obtain ⟨d, p, hpd, hpeq⟩ := hf
  have hd_pos : 1 ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0; simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hpeq
      exact absurd (Poly.ext hpeq) hpd
    · omega
  obtain ⟨C, Qp, hC, hCQ⟩ := Poly.exists_powSubst_mul_of_ne_zero hpd hm
  -- Equip FPSLoc (FieldHom.id Q) with a RatFunc Q-vector space structure via `powSubst m`!
  -- Actually, even simpler: define `powSubstRF : RatFunc Q → RatFunc Q` (a ring hom) and pull back!
  have hpow_ne : ∀ B : Poly Q, B ≠ 0 → Poly.powSubst m B ≠ 0 := by
    intro B hB h0; apply hB; apply Poly.ext
    rw [Poly.val_zero, ← FPS.contract_powSubst hm B.val]
    have h0' : FPS.powSubst m B.val = 0 := congrArg Subtype.val h0
    rw [h0']; rfl
  let psPre : RFPre Q → RFPre Q := fun x =>
    ⟨Poly.powSubst m x.num, Poly.powSubst m x.den, hpow_ne x.den x.hden⟩
  have hps_resp : ∀ a b : RFPre Q, RFRel a b → RFRel (psPre a) (psPre b) := by
    intro a b h; unfold RFRel psPre at *
    apply Poly.ext
    show FPS.powSubst m a.num.val * FPS.powSubst m b.den.val = FPS.powSubst m b.num.val * FPS.powSubst m a.den.val
    rw [← FPS.powSubst_mul hm, ← FPS.powSubst_mul hm]
    exact congrArg (FPS.powSubst m) (congrArg Subtype.val h)
  let psRF : RatFunc Q → RatFunc Q :=
    Quotient.lift (fun x => Quotient.mk (rfSetoid Q) (psPre x))
      (fun _ _ h => Quotient.sound (hps_resp _ _ h))
  have hps_ofPoly : ∀ P : Poly Q, psRF (RatFunc.ofPoly P) = RatFunc.ofPoly (Poly.powSubst m P) := by
    intro P; apply Quotient.sound; show RFRel _ _; unfold RFRel psPre
    apply Poly.ext
    show FPS.powSubst m P.val * (1 : Poly Q).val = FPS.powSubst m P.val * FPS.powSubst m (1 : Poly Q).val
    rw [Poly.val_one, FPS.powSubst_one hm]
  have hps_add : ∀ r s, psRF (r + s) = psRF r + psRF s := by
    intro r s
    induction r using Quotient.ind with | _ x =>
    induction s using Quotient.ind with | _ y =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel psPre RatFunc.addPre
    apply Poly.ext
    show FPS.powSubst m (x.num.val * y.den.val + y.num.val * x.den.val) * (FPS.powSubst m x.den.val * FPS.powSubst m y.den.val)
       = (FPS.powSubst m x.num.val * FPS.powSubst m y.den.val + FPS.powSubst m y.num.val * FPS.powSubst m x.den.val) * FPS.powSubst m (x.den.val * y.den.val)
    simp only [FPS.powSubst_add, FPS.powSubst_mul hm]
  have hps_mul : ∀ r s, psRF (r * s) = psRF r * psRF s := by
    intro r s
    induction r using Quotient.ind with | _ x =>
    induction s using Quotient.ind with | _ y =>
    apply Quotient.sound; show RFRel _ _; unfold RFRel psPre RatFunc.mulPre
    apply Poly.ext
    show FPS.powSubst m (x.num.val * y.num.val) * (FPS.powSubst m x.den.val * FPS.powSubst m y.den.val)
       = (FPS.powSubst m x.num.val * FPS.powSubst m y.num.val) * FPS.powSubst m (x.den.val * y.den.val)
    simp only [FPS.powSubst_mul hm]
  have hps_one : psRF 1 = 1 := by
    rw [show (1 : RatFunc Q) = RatFunc.ofPoly 1 from rfl, hps_ofPoly]
    apply congrArg RatFunc.ofPoly; apply Poly.ext; exact FPS.powSubst_one hm
  -- Every polynomial P ∈ Poly Q is a Q(x^m)-linear combination of 1, X, ..., X^{m-1}!
  have hpoly_decomp : ∀ P : Poly Q,
      ∃ q : Nat → Poly Q, P = finSum m (fun r => Poly.monom (1 : Q) r * Poly.powSubst m (q r)) := by
    intro P
    let q : Nat → Poly Q := fun r => ⟨fun k => P.val (m * k + r), by
      obtain ⟨B, hB⟩ := P.property
      refine ⟨B, fun k hk => hB (m * k + r) (Nat.le_trans hk (Nat.le_trans (Nat.le_mul_of_pos_left k hm) (Nat.le_add_right _ _)))⟩⟩
    refine ⟨q, ?_⟩
    apply Poly.ext; funext n
    have hfin : ∀ t, t ≤ m → (finSum t (fun r => Poly.monom (1 : Q) r * Poly.powSubst m (q r))).val n
        = if n % m < t then P.val n else 0 := by
      intro t; induction t with
      | zero => intro _; simp [finSum]; rfl
      | succ t iht =>
        intro ht
        show (finSum t (fun r => Poly.monom (1 : Q) r * Poly.powSubst m (q r))).val n
             + (Poly.monom (1 : Q) t * Poly.powSubst m (q t)).val n = if n % m < t + 1 then P.val n else 0
        rw [iht (by omega)]
        have hterm : (Poly.monom (1 : Q) t * Poly.powSubst m (q t)).val n
            = if n % m = t then P.val n else 0 := by
          show finSum (n + 1) (fun j => (if j = t then (1 : Q) else 0) * (if m ∣ (n - j) then P.val (m * ((n - j) / m) + t) else 0)) = _
          by_cases htn : t ≤ n
          · rw [AbGroup.finSum_single (k := t) (by omega)]
            · simp only [↓reduceIte, Field.one_mul]
              by_cases hmod : n % m = t
              · have hd : m ∣ (n - t) := by
                  apply Nat.dvd_of_mod_eq_zero
                  have hdiv := Nat.div_add_mod n m
                  rw [hmod] at hdiv
                  have : n - t = m * (n / m) := by omega
                  rw [this, Nat.mul_mod_right]
                rw [ite_eq_left hd, ite_eq_left hmod, Nat.mul_div_cancel' hd, Nat.sub_add_cancel htn]
              · have hnd : ¬ (m ∣ (n - t)) := by
                  intro ⟨k, hk⟩; apply hmod
                  have hn : n = m * k + t := by omega
                  rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                rw [ite_eq_right hnd, ite_eq_right hmod]
            · intro j _ hne; simp [hne, Field.zero_mul]
          · have hne : n % m ≠ t := by have := Nat.mod_le n m; omega
            rw [ite_eq_right hne]
            rw [AbGroup.finSum_congr (g := fun _ => (0 : Q)) (fun j hj => by
              have : j ≠ t := by omega
              simp [this, Field.zero_mul])]
            exact AbGroup.finSum_zero _
        rw [hterm]
        by_cases hlt : n % m < t
        · have h1 : n % m ≠ t := by omega
          have h2 : n % m < t + 1 := by omega
          simp [hlt, h1, h2, Field.add_zero]
        · by_cases heq : n % m = t
          · subst heq; simp [Field.zero_add]
          · have h2 : ¬ (n % m < t + 1) := by omega
            simp [hlt, heq, h2, Field.add_zero]
    rw [hfin m (Nat.le_refl m), ite_eq_left (Nat.mod_lt n hm)]
  -- Every r : RatFunc Q decomposes as ∑_{t < m} psRF (s t) * ofPoly (monom 1 t)!
  have hrf_decomp : ∀ r : RatFunc Q,
      ∃ s : Nat → RatFunc Q, r = finSum m (fun t => psRF (s t) * RatFunc.ofPoly (Poly.monom (1 : Q) t)) := by
    intro r
    induction r using Quotient.ind with | _ x =>
    obtain ⟨Cx, Qx, hCx, hCQx⟩ := Poly.exists_powSubst_mul_of_ne_zero x.hden hm
    obtain ⟨qt, hqt⟩ := hpoly_decomp (Qx * x.num)
    refine ⟨fun t => RatFunc.mk (qt t) Cx hCx, ?_⟩
    have hCx_rf : (RatFunc.ofPoly (Poly.powSubst m Cx) : RatFunc Q) ≠ 0 := by
      intro h0
      have hr : RFRel ⟨Poly.powSubst m Cx, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ := Quotient.exact h0
      unfold RFRel at hr; simp only [Poly.mul_one] at hr; exact hpow_ne Cx hCx hr
    -- Show ofPoly (powSubst m Cx) * LHS = ofPoly (powSubst m Cx) * RHS
    have hLHS : RatFunc.ofPoly (Poly.powSubst m Cx) * (RatFunc.mk x.num x.den x.hden) = RatFunc.ofPoly (Qx * x.num) := by
      apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.mulPre
      simp only [Poly.mul_one, Poly.one_mul, hCQx]
      rw [Poly.mul_assoc, Poly.mul_comm x.den x.num, ← Poly.mul_assoc Qx x.num x.den,
          Poly.mul_comm (Qx * x.num) x.den]
    have hRHS : RatFunc.ofPoly (Poly.powSubst m Cx) *
        finSum m (fun t => psRF (RatFunc.mk (qt t) Cx hCx) * RatFunc.ofPoly (Poly.monom (1 : Q) t))
        = RatFunc.ofPoly (Qx * x.num) := by
      have hmul_fin : ∀ k (φ : Nat → RatFunc Q),
          RatFunc.ofPoly (Poly.powSubst m Cx) * finSum k φ = finSum k (fun t => RatFunc.ofPoly (Poly.powSubst m Cx) * φ t) := by
        intro k φ; induction k with | zero => exact Field.mul_zero _ | succ k ih => simp only [finSum, Field.left_distrib, ih]
      rw [hmul_fin]
      have hterm : ∀ t, RatFunc.ofPoly (Poly.powSubst m Cx) *
            (psRF (RatFunc.mk (qt t) Cx hCx) * RatFunc.ofPoly (Poly.monom (1 : Q) t))
          = RatFunc.ofPoly (Poly.monom (1 : Q) t * Poly.powSubst m (qt t)) := by
        intro t
        rw [← Field.mul_assoc]
        have h1 : RatFunc.ofPoly (Poly.powSubst m Cx) * psRF (RatFunc.mk (qt t) Cx hCx)
                = RatFunc.ofPoly (Poly.powSubst m (qt t)) := by
          apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.mulPre psPre
          simp only [Poly.one_mul, Poly.mul_comm]
        rw [h1]
        apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.mulPre
        simp only [Poly.mul_one, Poly.mul_comm]
      rw [AbGroup.finSum_congr (fun t _ => hterm t)]
      have hof_fin : ∀ k (φ : Nat → Poly Q), finSum k (fun t => RatFunc.ofPoly (φ t)) = RatFunc.ofPoly (finSum k φ) := by
        intro k φ; induction k with
        | zero => rfl
        | succ k ih =>
          show finSum k _ + RatFunc.ofPoly (φ k) = RatFunc.ofPoly (finSum k φ + φ k)
          rw [ih]
          apply Quotient.sound; show RFRel _ _; unfold RFRel RatFunc.addPre
          simp only [Poly.mul_one]
      rw [hof_fin, ← hqt]
    have heq := hLHS.trans hRHS.symm
    have hmul := congrArg (Field.inv (RatFunc.ofPoly (Poly.powSubst m Cx)) * ·) heq
    rw [← Field.mul_assoc, ← Field.mul_assoc, Field.inv_mul hCx_rf, Field.one_mul, Field.one_mul] at hmul
    exact hmul
  -- Now g is algebraic of degree d, so every g^k lies in span_{RatFunc Q}(1, ..., g^{d-1}),
  -- hence in the V_m-span of {ofFPS (monom 1 t * g^i) : t < m, i < d} (size m * d)!
  obtain ⟨S, hgS⟩ := FinAlgSpan.ofIsAlg (ι := FieldHom.id Q) (f := g) ⟨d, p, hpd, hpeq⟩
  let N := m * S.N
  let w : Nat → FPSLoc (FieldHom.id Q) := fun k =>
    VecSpace.smul (RatFunc.ofPoly (Poly.monom (1 : Q) (k % m))) (S.w (k / m))
  have hspan_m : ∀ k, k < N + 1 →
      ∃ a : Nat → RatFunc Q,
        FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.pow g k)
        = finSum N (fun j => VecSpace.smul (psRF (a j)) (w j)) := by
    intro k _
    obtain ⟨b, hb⟩ := S.pow_mem hgS k
    let s : Nat → Nat → RatFunc Q := fun i => Classical.choose (hrf_decomp (b i))
    have hs : ∀ i, b i = finSum m (fun t => psRF (s i t) * RatFunc.ofPoly (Poly.monom (1 : Q) t)) :=
      fun i => Classical.choose_spec (hrf_decomp (b i))
    refine ⟨fun j => s (j / m) (j % m), ?_⟩
    have hb' : FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.pow g k)
             = finSum S.N (fun j => VecSpace.smul (b j) (S.w j)) := hb
    rw [hb']
    have hdouble : ∀ M (φ : Nat → Nat → FPSLoc (FieldHom.id Q)),
        finSum M (fun i => finSum m (fun t => φ i t))
        = finSum (m * M) (fun j => φ (j / m) (j % m)) := by
      intro M φ; induction M with
      | zero => simp [finSum]
      | succ M ihM =>
        show finSum M _ + finSum m (fun t => φ M t) = finSum (m * M + m) (fun j => φ (j / m) (j % m))
        rw [ihM]
        have hadd : ∀ r, r ≤ m →
            finSum (m * M + r) (fun j => φ (j / m) (j % m))
            = finSum (m * M) (fun j => φ (j / m) (j % m)) + finSum r (fun t => φ M t) := by
          intro r; induction r with
          | zero => intro _; simp [finSum, AbGroup.add_zero]
          | succ r ihr =>
            intro hr
            show finSum (m * M + r) _ + φ ((m * M + r) / m) ((m * M + r) % m)
               = finSum (m * M) _ + (finSum r _ + φ M r)
            rw [ihr (by omega), AbGroup.add_assoc]
            have hdiv : (m * M + r) / m = M := by
              rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hmod : (m * M + r) % m = r := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hdiv, hmod]
        exact (hadd m (Nat.le_refl m)).symm
    rw [← hdouble S.N (fun i t => VecSpace.smul (psRF (s i t)) (VecSpace.smul (RatFunc.ofPoly (Poly.monom (1 : Q) t)) (S.w i)))]
    apply AbGroup.finSum_congr; intro i _
    rw [hs i]
    have hsmul_fin : ∀ r (φ : Nat → RatFunc Q) (v : FPSLoc (FieldHom.id Q)),
        VecSpace.smul (finSum r φ) v = finSum r (fun t => VecSpace.smul (φ t) v) := by
      intro r φ v; induction r with
      | zero => exact VecSpace.zero_smul v
      | succ r ihr => simp only [finSum, VecSpace.add_smul, ihr]
    rw [hsmul_fin]
    apply AbGroup.finSum_congr; intro t _
    exact VecSpace.mul_smul _ _ _
  -- Apply VecSpace.lin_dep with pullback VecSpace V_m!
  have hlin_m : ∃ c : Nat → RatFunc Q, (∃ i, i < N + 1 ∧ c i ≠ 0) ∧
      finSum (N + 1) (fun i => VecSpace.smul (psRF (c i)) (FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.pow g i))) = 0 := by
    let V_m : VecSpace (RatFunc Q) (FPSLoc (FieldHom.id Q)) := {
      smul := fun r v => VecSpace.smul (psRF r) v
      smul_add := fun r u v => VecSpace.smul_add (psRF r) u v
      add_smul := fun r s v => by rw [hps_add]; exact VecSpace.add_smul _ _ v
      mul_smul := fun r s v => by rw [hps_mul]; exact VecSpace.mul_smul _ _ v
      one_smul := fun v => by rw [hps_one]; exact VecSpace.one_smul v
    }
    exact @VecSpace.lin_dep (RatFunc Q) _ (FPSLoc (FieldHom.id Q)) V_m N w
      (fun k => FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.pow g k)) hspan_m
  obtain ⟨c, ⟨i0, hi0, hc0⟩, hsum⟩ := hlin_m
  obtain ⟨D, q, hD, hq⟩ := clear_den_ratFunc (N + 1) c
  have hD_ne : (RatFunc.ofPoly D : RatFunc Q) ≠ 0 := by
    intro h0
    have hr : RFRel ⟨D, 1, Ne.symm Poly.zero_ne_one⟩ ⟨0, 1, Ne.symm Poly.zero_ne_one⟩ := Quotient.exact h0
    unfold RFRel at hr; simp only [Poly.mul_one] at hr; exact hD hr
  -- Multiply hsum by psRF (ofPoly D)
  have hsumD : finSum (N + 1) (fun i =>
      FPSLoc.ofFPS (ι := FieldHom.id Q) ((Poly.powSubst m (q i)).val * FPS.pow g i)) = 0 := by
    have h1 : VecSpace.smul (psRF (RatFunc.ofPoly D))
        (finSum (N + 1) (fun i => VecSpace.smul (psRF (c i)) (FPSLoc.ofFPS (ι := FieldHom.id Q) (FPS.pow g i)))) = 0 := by
      rw [hsum, VecSpace.smul_zero]
    rw [VecSpace.smul_finSum] at h1
    rw [← h1]
    apply AbGroup.finSum_congr; intro i hi
    rw [← VecSpace.mul_smul, ← hps_mul, Field.mul_comm (RatFunc.ofPoly D) (c i), hq i hi,
        hps_ofPoly]
    exact (FPSLoc.ofFPS_smul_poly (ι := FieldHom.id Q) (Poly.powSubst m (q i)) (FPS.pow g i)).symm
  rw [← FPSLoc.ofFPS_finSum] at hsumD
  have hg0 : finSum (N + 1) (fun i => FPS.powSubst m (q i).val * FPS.pow (FPS.powSubst m f) i) = 0 :=
    FPSLoc.ofFPS_eq_zero hsumD
  -- Apply FPS.contract m to hg0!
  have hcon_fin : ∀ r (φ : Nat → FPS Q), FPS.contract m (finSum r φ) = finSum r (fun i => FPS.contract m (φ i)) := by
    intro r φ; induction r with | zero => rfl | succ r ih => exact congrArg (· + FPS.contract m (φ r)) ih
  have hf0 : finSum (N + 1) (fun i => (q i).val * FPS.pow f i) = 0 := by
    have h1 : FPS.contract m (finSum (N + 1) (fun i => FPS.powSubst m (q i).val * FPS.pow (FPS.powSubst m f) i)) = 0 := by
      rw [hg0]; rfl
    rw [hcon_fin] at h1
    rw [← h1]
    apply AbGroup.finSum_congr; intro i _
    rw [← FPS.powSubst_pow hm, ← FPS.powSubst_mul hm, FPS.contract_powSubst hm]
  have hq_ne : q i0 ≠ 0 := by
    intro h0; have := hq i0 hi0; rw [h0] at this
    rcases Field.mul_eq_zero this with hc | hD0
    · exact hc0 hc
    · exact hD_ne hD0
  -- Find largest d' ≤ N with q d' ≠ 0
  have hex_max : ∃ d', d' ≤ N ∧ q d' ≠ 0 ∧ ∀ j, d' < j → j < N + 1 → q j = 0 := by
    suffices ∀ r, (∃ i, i ≤ r ∧ q i ≠ 0) → ∃ d', d' ≤ r ∧ q d' ≠ 0 ∧ ∀ j, d' < j → j ≤ r → q j = 0 by
      obtain ⟨d', hd', hqd', hmax⟩ := this N ⟨i0, by omega, hq_ne⟩
      exact ⟨d', hd', hqd', fun j hj1 hj2 => hmax j hj1 (by omega)⟩
    intro r; induction r with
    | zero =>
      rintro ⟨i, hi, hqi⟩
      have hi0' : i = 0 := by omega
      subst hi0'
      exact ⟨0, Nat.le_refl 0, hqi, fun _ h1 h2 => by omega⟩
    | succ r ihr =>
      rintro ⟨i, hi, hqi⟩
      by_cases htop : q (r + 1) ≠ 0
      · exact ⟨r + 1, Nat.le_refl _, htop, fun _ h1 h2 => by omega⟩
      · have htop0 : q (r + 1) = 0 := Classical.byContradiction htop
        have hprev : ∃ k, k ≤ r ∧ q k ≠ 0 := ⟨i, by by_cases hir : i = r + 1; subst hir; exact absurd htop0 hqi; omega, hqi⟩
        obtain ⟨d', hd', hqd', hmax⟩ := ihr hprev
        refine ⟨d', by omega, hqd', fun j hj1 hj2 => ?_⟩
        by_cases hjr : j = r + 1; · rw [hjr]; exact htop0
        · exact hmax j hj1 (by omega)
  obtain ⟨d', hd'N, hqd', hmax⟩ := hex_max
  refine ⟨d', q, hqd', ?_⟩
  have htrunc : ∀ r, d' < r → r ≤ N + 1 →
      finSum r (fun i => (q i).val * FPS.pow f i) = finSum (d' + 1) (fun i => (q i).val * FPS.pow f i) := by
    intro r; induction r with
    | zero => intro h1; omega
    | succ r ihr =>
      intro h1 h2
      by_cases hrd : r = d'
      · subst hrd; rfl
      · show finSum r _ + (q r).val * FPS.pow f r = _
        rw [hmax r (by omega) (by omega), Poly.val_zero, FPS.zero_mul, AbGroup.add_zero]
        exact ihr (by omega) (by omega)
  rw [← htrunc (N + 1) (by omega) (Nat.le_refl _)]
  exact hf0

/-- Contracting an algebraic power series by a prime `p` preserves `IsAlg`. -/
theorem IsAlg.contract_prime {p : Nat} (hp : IsPrime p) {f : FPS Q} (hf : IsAlg f) :
    IsAlg (FPS.contract p f) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  apply IsAlg.of_powSubst hp_pos
  have heq : FPS.powSubst p (FPS.contract p f) = FPS.apExtract p 0 f := by
    funext n
    show (if p ∣ n then f (p * (n / p)) else 0) = if n % p = 0 then f n else 0
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd, ite_eq_left (Nat.mod_eq_zero_of_dvd hd), Nat.mul_div_cancel' hd]
    · have hne : n % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [ite_eq_right hd, ite_eq_right hne]
  rw [heq]
  exact IsAlg.apExtract_prime hp 0 hp_pos hf

/-! ## Section 7a: Number-Theoretic Foundations & Alkauskas's Groups -/

instance : AbGroup Int where
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  sub_eq _ _ := Int.sub_eq_add_neg

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  suffices ∀ m, ∀ k, 2 ≤ k → k ≤ m → ∃ p, IsPrime p ∧ p ∣ k from this n n hn (Nat.le_refl n)
  intro m; induction m with
  | zero => intro k hk1 hk2; omega
  | succ m ih =>
    intro k hk1 hk2
    by_cases hpr : IsPrime k
    · exact ⟨k, hpr, Nat.dvd_refl k⟩
    · have hex : ∃ d, d ∣ k ∧ d ≠ 1 ∧ d ≠ k :=
        Classical.byContradiction fun h => hpr ⟨hk1, fun d hd =>
          Classical.byContradiction fun hne => h ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩⟩
      obtain ⟨d, hdk, hd1, hdk_ne⟩ := hex
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdk
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hdk⟩

/-- Infinitude of primes: for every `N`, there exists a prime `p > N`. -/
theorem exists_prime_gt (N : Nat) : ∃ p : Nat, IsPrime p ∧ N < p := by
  let fac : Nat → Nat := Nat.rec 1 (fun n ih => (n + 1) * ih)
  have hfac_pos : ∀ n, 0 < fac n := by
    intro n; induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
  have hfac_dvd : ∀ n k, 1 ≤ k → k ≤ n → k ∣ fac n := by
    intro n; induction n with
    | zero => intro k hk1 hk2; omega
    | succ n ih =>
      intro k hk1 hk2
      by_cases hke : k = n + 1
      · subst hke; exact Nat.dvd_mul_right (n + 1) (fac n)
      · exact Nat.dvd_trans (ih k hk1 (by omega)) (Nat.dvd_mul_left (fac n) (n + 1))
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (n := fac N + 1) (by have := hfac_pos N; omega)
  refine ⟨p, hp, Classical.byContradiction fun hle => ?_⟩
  have hle' : p ≤ N := by omega
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hd1 : p ∣ fac N := hfac_dvd N p hp1 hle'
  have hd2 : p ∣ 1 := (Nat.dvd_add_right hd1).mp hpdvd
  have : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hd2
  have := hp.1; omega

/-- Binomial coefficient `Nat.choose` defined cleanly from scratch. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : ∀ m, choose m (m + 1) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        show choose m (m + 1) + choose m (m + 2) = 0
        have hgt : ∀ a b, a < b → choose a b = 0 := by
          intro a; induction a with
          | zero => intro b hb; cases b with | zero => omega | succ b => rfl
          | succ a iha =>
            intro b hb; cases b with
            | zero => omega
            | succ b => show choose a b + choose a (b + 1) = 0; rw [iha b (by omega), iha (b + 1) (by omega)]
        rw [hgt m (m + 1) (by omega), hgt m (m + 2) (by omega)]
    show choose n n + choose n (n + 1) = 1
    rw [ih, h0 n]

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => show choose n k + choose n (k + 1) = 0; rw [ih (by omega), ih (by omega)]

/-- Key absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose (n k : Nat) : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have h1 : choose 1 (k + 2) = 0 := choose_gt (by omega)
      have h2 : choose 0 (k + 1) = 0 := choose_gt (by omega)
      rw [h1, h2, Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, choose m 1 = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => show choose m 0 + choose m 1 = m + 1; rw [ihm]; simp [choose]; omega
      simp [choose, h1]; omega
    | succ k =>
      show (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) = (n + 2) * choose (n + 1) (k + 1)
      have h1 := ih (k + 1)
      have h2 := ih k
      -- (k+2)*C(n+1,k+1) + (k+2)*C(n+1,k+2) = (k+2)*C(n+1,k+1) + (n+1)*C(n,k+1)
      -- and (n+2)*C(n+1,k+1) = (n+2)*(C(n,k) + C(n,k+1))
      -- Use h2: (k+1)*C(n+1,k+1) = (n+1)*C(n,k)
      -- Wait: multiply by 1? Actually:
      -- (k+2)*C(n+1,k+1) + (n+1)*C(n,k+1)
      -- = C(n+1,k+1) + (k+1)*C(n+1,k+1) + (n+1)*C(n,k+1)
      -- = C(n+1,k+1) + (n+1)*C(n,k) + (n+1)*C(n,k+1)
      -- = C(n+1,k+1) + (n+1)*C(n+1,k+1) = (n+2)*C(n+1,k+1)!
      have hrec : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [Nat.mul_add, h1]
      grind

/-- For prime `p` and `1 ≤ k < p`, `p ∣ choose p k`. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ choose p k := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have h1 : k * choose p k = p * choose (p - 1) (k - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    have hk1' : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hp1, hk1']
    conv => rhs; rw [hp1]
    exact succ_mul_choose (p - 1) (k - 1)
  have hdvd : p ∣ (k * choose p k) := ⟨choose (p - 1) (k - 1), h1⟩
  have hcop : Nat.Coprime p k := by
    unfold Nat.Coprime
    have hd : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
    rcases hp.2 _ hd with h | h
    · exact h
    · have hdk : Nat.gcd p k ∣ k := Nat.gcd_dvd_right p k
      rw [h] at hdk; have := Nat.le_of_dvd (by omega) hdk; omega
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Binomial theorem on `Nat` for `(a + 1)^n`. -/
theorem add_one_pow (a n : Nat) :
    (a + 1) ^ n = finSum (n + 1) (fun k => choose n k * a ^ k) := by
  induction n with
  | zero => simp [finSum, choose]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hmul_sum : ∀ m (φ : Nat → Nat), finSum m φ * a = finSum m (fun k => φ k * a) := by
      intro m φ; induction m with | zero => simp [finSum] | succ m ihm => simp [finSum, Nat.add_mul, ihm]
    rw [hmul_sum]
    -- Show finSum (n+1) (C(n,k)*a^{k+1}) + finSum (n+1) (C(n,k)*a^k) = finSum (n+2) (C(n+1,k)*a^k)
    have hadd : ∀ m (f g : Nat → Nat), finSum m f + finSum m g = finSum m (fun k => f k + g k) := by
      intro m f g; induction m with | zero => rfl | succ m ihm => simp only [finSum]; omega
    -- Split off k = 0 from RHS and k = n from first sum on LHS
    have hsplit_first : ∀ m (φ : Nat → Nat), finSum (m + 1) φ = φ 0 + finSum m (fun k => φ (k + 1)) := by
      intro m φ; induction m with
      | zero => simp [finSum]
      | succ m ihm => show finSum (m + 1) φ + φ (m + 1) = φ 0 + (finSum m (fun k => φ (k + 1)) + φ (m + 1)); omega
    rw [hsplit_first (n + 1) (fun k => choose (n + 1) k * a ^ k),
        hsplit_first n (fun k => choose n k * a ^ k)]
    have hlast : finSum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1))
               = finSum n (fun k => choose n (k + 1) * a ^ (k + 1)) := by
      show finSum n _ + choose n (n + 1) * a ^ (n + 1) = finSum n _
      rw [choose_gt (by omega), Nat.zero_mul, Nat.add_zero]
    have hsum_eq : finSum (n + 1) (fun k => choose n k * a ^ k * a)
                 + finSum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1))
                 = finSum (n + 1) (fun k => choose (n + 1) (k + 1) * a ^ (k + 1)) := by
      rw [hadd]
      have hcongr : ∀ m (f g : Nat → Nat), (∀ k, k < m → f k = g k) → finSum m f = finSum m g := by
        intro m f g h; induction m with | zero => rfl | succ m ihm => simp only [finSum, ihm (fun k hk => h k (by omega)), h m (Nat.lt_succ_self m)]
      apply hcongr; intro k _
      show choose n k * a ^ k * a + choose n (k + 1) * a ^ (k + 1) = (choose n k + choose n (k + 1)) * a ^ (k + 1)
      rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.add_mul]
    have hc0 : choose n 0 * a ^ 0 = 1 := by simp [choose]
    have hc1 : choose (n + 1) 0 * a ^ 0 = 1 := by simp [choose]
    rw [hc0, hc1, ← hlast]
    omega

/-- Fermat's Little Theorem on `Nat`: `p ∣ (a^p - a)` (i.e. `a^p % p = a % p`) for prime `p`. -/
theorem fermat_little_nat {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  have hp_pos : 0 < p := by have := hp.1; omega
  induction a with
  | zero =>
    rw [Nat.zero_pow hp_pos]
  | succ a ih =>
    rw [add_one_pow]
    -- Split off k = 0 and k = p: middle terms are all divisible by p!
    have hsplit : finSum (p + 1) (fun k => choose p k * a ^ k)
        = 1 + finSum (p - 1) (fun j => choose p (j + 1) * a ^ (j + 1)) + a ^ p := by
      have hp1 : p = (p - 1) + 1 := by omega
      show finSum p (fun k => choose p k * a ^ k) + choose p p * a ^ p = _
      rw [choose_self, Nat.one_mul]
      congr 1
      have hsf : ∀ m (φ : Nat → Nat), finSum (m + 1) φ = φ 0 + finSum m (fun j => φ (j + 1)) := by
        intro m φ; induction m with
        | zero => simp [finSum]
        | succ m ihm => show finSum (m + 1) φ + φ (m + 1) = φ 0 + (finSum m (fun j => φ (j + 1)) + φ (m + 1)); omega
      have hlhs : finSum p (fun k => choose p k * a ^ k)
                = choose p 0 * a ^ 0 + finSum (p - 1) (fun j => choose p (j + 1) * a ^ (j + 1)) := by
        have h := hsf (p - 1) (fun k => choose p k * a ^ k)
        rw [← hp1] at h; exact h
      rw [hlhs]
      have hc0 : choose p 0 * a ^ 0 = 1 := by simp [choose]
      rw [hc0]
    have hmid_dvd : p ∣ finSum (p - 1) (fun j => choose p (j + 1) * a ^ (j + 1)) := by
      have hgen : ∀ m, m ≤ p - 1 → p ∣ finSum m (fun j => choose p (j + 1) * a ^ (j + 1)) := by
        intro m; induction m with
        | zero => intro _; exact Nat.dvd_zero p
        | succ m ihm =>
          intro hm
          exact Nat.dvd_add (ihm (by omega)) (Nat.dvd_mul_right_of_dvd (prime_dvd_choose hp (by omega) (by omega)) _)
      exact hgen (p - 1) (Nat.le_refl _)
    rw [hsplit]
    obtain ⟨q, hq⟩ := hmid_dvd
    rw [hq]
    calc (1 + p * q + a ^ p) % p
        = ((1 + a ^ p) + p * q) % p := by congr 1; omega
      _ = (1 + a ^ p) % p := by rw [Nat.add_mul_mod_self_left]
      _ = (1 % p + a ^ p % p) % p := Nat.add_mod 1 (a ^ p) p
      _ = (1 % p + a % p) % p := by rw [ih]
      _ = (a + 1) % p := by rw [← Nat.add_mod, Nat.add_comm]

/-- Fermat's Little Theorem in `Int`: for prime `p` and `a ≥ 1` with `¬ (p ∣ a)`, `p ∣ (a^(p-1) - 1)`. -/
theorem fermat_little_int {p a : Nat} (hp : IsPrime p) (ha : ¬ (p ∣ a)) :
    (p : Int) ∣ ((a ^ (p - 1) : Nat) : Int) - 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have h1 : a ^ p % p = a % p := fermat_little_nat hp a
  have h2 : a ^ p = a * a ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have ha_pos : 0 < a := Classical.byContradiction fun h => by
    have ha0 : a = 0 := by omega
    subst ha0; exact ha (Nat.dvd_zero p)
  have h3 : p ∣ (a * a ^ (p - 1) - a) := by
    have hle : a ≤ a * a ^ (p - 1) := by
      have ha1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha_pos
      calc a = a * 1 := (Nat.mul_one a).symm
        _ ≤ a * a ^ (p - 1) := Nat.mul_le_mul_left a ha1
    apply Nat.dvd_of_mod_eq_zero
    have hadd : (a * a ^ (p - 1) - a + a) % p = a % p := by
      rw [Nat.sub_add_cancel hle, ← h2, h1]
    rw [Nat.add_mod] at hadd
    have hlt1 : (a * a ^ (p - 1) - a) % p < p := Nat.mod_lt _ hp_pos
    have hlt2 : a % p < p := Nat.mod_lt _ hp_pos
    by_cases hsum : (a * a ^ (p - 1) - a) % p + a % p < p
    · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
    · have hsub : ((a * a ^ (p - 1) - a) % p + a % p) % p = (a * a ^ (p - 1) - a) % p + a % p - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hadd; omega
  have hfac : a * a ^ (p - 1) - a = a * (a ^ (p - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfac] at h3
  have hcop : Nat.Coprime p a := by
    unfold Nat.Coprime
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with h | h
    · exact h
    · exfalso; apply ha; rw [← h]; exact Nat.gcd_dvd_right p a
  have h4 : p ∣ (a ^ (p - 1) - 1) := hcop.dvd_of_dvd_mul_left h3
  obtain ⟨q, hq⟩ := h4
  have hge1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha_pos
  refine ⟨(q : Int), ?_⟩
  omega

/-! ## Section 7b: Exact Definitions of Alkauskas's Groups (`arXiv:1609.09842`, Section 1) -/

abbrev IntFPS : Type := Nat → Int

def ofIntFPS (s : IntFPS) : FPS Q := fun n => Q.ofInt (s n)

theorem ofIntFPS_zero : ofIntFPS (fun _ => 0) = 0 := rfl
theorem ofIntFPS_add (s t : IntFPS) : ofIntFPS (fun n => s n + t n) = ofIntFPS s + ofIntFPS t :=
  funext fun n => Q.ofInt_add (s n) (t n)
theorem ofIntFPS_neg (s : IntFPS) : ofIntFPS (fun n => -s n) = -(ofIntFPS s) :=
  funext fun n => Q.ofInt_neg (s n)
theorem ofIntFPS_smul (c : Int) (s : IntFPS) :
    ofIntFPS (fun n => c * s n) = FPS.smul (Q.ofInt c) (ofIntFPS s) :=
  funext fun n => Q.ofInt_mul c (s n)
theorem ofIntFPS_xDeriv (s : IntFPS) :
    ofIntFPS (fun n => (n : Int) * s n) = FPS.xDeriv (ofIntFPS s) := by
  funext n
  show Q.ofInt ((n : Int) * s n) = Field.ofNat n * Q.ofInt (s n)
  rw [Q.ofInt_mul, ← Q.ofNat_eq_fieldOfNat]; rfl
theorem ofIntFPS_inj {s t : IntFPS} (h : ofIntFPS s = ofIntFPS t) : s = t :=
  funext fun n => Q.ofInt_inj (congrFun h n)

/-- The Fermat property from `arXiv:1609.09842`, Section 1:
    `s(p) ≡ 0 (mod p)` for all sufficiently large primes `p`. -/
def HasFermatProp (s : IntFPS) : Prop :=
  ∃ N : Nat, ∀ p : Nat, IsPrime p → N < p → (p : Int) ∣ s p

/-- The group `\mathscr{F}` of all algebraic functions in `Z[[x]]` with the Fermat property. -/
def InF_alg (s : IntFPS) : Prop :=
  IsAlg (ofIntFPS s) ∧ HasFermatProp s

/-- The differential subgroup `D = { x U'(x) : U ∈ Z[[x]] algebraic }`. -/
def InD (s : IntFPS) : Prop :=
  ∃ U : IntFPS, IsAlg (ofIntFPS U) ∧ ∀ n : Nat, s n = (n : Int) * U n

/-- The polynomial subgroup `Z[x]`. -/
def InZPoly (s : IntFPS) : Prop :=
  ∃ d : Nat, ∀ n : Nat, d ≤ n → s n = 0

/-- The power subgroup `P = { ∑_{j=1}^s U_j(x^{M_j}) : M_j ≥ 2, U_j ∈ Z[[x]] algebraic }`. -/
def InP (s : IntFPS) : Prop :=
  ∃ (k : Nat) (U : Nat → IntFPS) (M : Nat → Nat),
    (∀ j, j < k → 2 ≤ M j ∧ IsAlg (ofIntFPS (U j))) ∧
    ∀ n : Nat, s n = finSum k (fun j => if M j ∣ n then U j (n / M j) else 0)

/-- The subgroup `D + Z[x] + P` of `\mathscr{F}`. -/
def InSubAlg (s : IntFPS) : Prop :=
  ∃ d f p : IntFPS, InD d ∧ InZPoly f ∧ InP p ∧ ∀ n, s n = d n + f n + p n

/-- Rational restrictions `\mathscr{F}_\varnothing, D_\varnothing, P_\varnothing`
    (`U = \varnothing`, i.e., intersecting with `Q(x)`). -/
def InF_rat (s : IntFPS) : Prop := InF_alg s ∧ IsRat (ofIntFPS s)
def InD_rat (s : IntFPS) : Prop := InD s ∧ IsRat (ofIntFPS s)
def InP_rat (s : IntFPS) : Prop := InP s ∧ IsRat (ofIntFPS s)

/-- The subgroup `D_\varnothing + Z[x] + P_\varnothing` of `\mathscr{F}_\varnothing`. -/
def InSubRat (s : IntFPS) : Prop :=
  ∃ d f p : IntFPS, InD_rat d ∧ InZPoly f ∧ InP_rat p ∧ ∀ n, s n = d n + f n + p n

/-- The subgroup `D_\varnothing + Z[x]` of `\mathscr{F}_\varnothing` (for `\mathfrak{A}_\varnothing`). -/
def InSubA_rat (s : IntFPS) : Prop :=
  ∃ d f : IntFPS, InD_rat d ∧ InZPoly f ∧ ∀ n, s n = d n + f n

/-! ## Section 7c: Sieving, Quotients, Torsion-Freeness, Divisibility, and Infinite Rank -/

theorem InD.zero : InD (fun _ => 0) :=
  ⟨fun _ => 0, IsAlg.zero, fun _ => (Int.mul_zero _).symm⟩

theorem InD.add {s t : IntFPS} (hs : InD s) (ht : InD t) : InD (fun n => s n + t n) := by
  obtain ⟨U, hU, hsU⟩ := hs
  obtain ⟨V, hV, htV⟩ := ht
  refine ⟨fun n => U n + V n, ?_, fun n => by dsimp only; rw [hsU n, htV n, Int.mul_add]⟩
  rw [ofIntFPS_add]; exact hU.add hV

theorem InD.neg {s : IntFPS} (hs : InD s) : InD (fun n => -s n) := by
  obtain ⟨U, hU, hsU⟩ := hs
  refine ⟨fun n => -U n, ?_, fun n => by dsimp only; rw [hsU n, Int.mul_neg]⟩
  rw [ofIntFPS_neg]; exact hU.neg

theorem InZPoly.zero : InZPoly (fun _ => 0) := ⟨0, fun _ _ => rfl⟩

theorem InZPoly.add {s t : IntFPS} (hs : InZPoly s) (ht : InZPoly t) : InZPoly (fun n => s n + t n) := by
  obtain ⟨ds, hds⟩ := hs; obtain ⟨dt, hdt⟩ := ht
  refine ⟨ds + dt, fun n hn => by dsimp only; rw [hds n (by omega), hdt n (by omega)]; rfl⟩

theorem InZPoly.neg {s : IntFPS} (hs : InZPoly s) : InZPoly (fun n => -s n) := by
  obtain ⟨ds, hds⟩ := hs
  refine ⟨ds, fun n hn => by dsimp only; rw [hds n hn]; rfl⟩

theorem InZPoly.toIsRat {s : IntFPS} (hs : InZPoly s) : IsRat (ofIntFPS s) := by
  apply IsRat.ofPoly
  obtain ⟨d, hd⟩ := hs
  exact ⟨d, fun k hk => by show Q.ofInt (s k) = Q.ofInt 0; rw [hd k hk]⟩

theorem InP.zero : InP (fun _ => 0) :=
  ⟨0, fun _ _ => 0, fun _ => 2, fun _ h => by omega, fun _ => rfl⟩

theorem InP.add {s t : IntFPS} (hs : InP s) (ht : InP t) : InP (fun n => s n + t n) := by
  obtain ⟨k1, U1, M1, h1, hs1⟩ := hs
  obtain ⟨k2, U2, M2, h2, ht2⟩ := ht
  refine ⟨k1 + k2, fun j => if j < k1 then U1 j else U2 (j - k1),
          fun j => if j < k1 then M1 j else M2 (j - k1), ?_, ?_⟩
  · intro j hj
    by_cases hjk : j < k1
    · simp only [hjk, ↓reduceIte]; exact h1 j hjk
    · simp only [hjk, ↓reduceIte]; exact h2 (j - k1) (by omega)
  · intro n
    dsimp only
    rw [hs1 n, ht2 n]
    have hsplit : ∀ m (φ : Nat → Int), finSum (k1 + m) φ = finSum k1 φ + finSum m (fun j => φ (k1 + j)) := by
      intro m φ; induction m with
      | zero => simp [finSum]
      | succ m ihm =>
        rw [Nat.add_succ]
        show finSum (k1 + m) φ + φ (k1 + m) = finSum k1 φ + (finSum m (fun j => φ (k1 + j)) + φ (k1 + m))
        rw [ihm, Int.add_assoc]
    rw [hsplit]
    congr 1
    · apply AbGroup.finSum_congr; intro j hj; simp [hj]
    · apply AbGroup.finSum_congr; intro j hj
      have hnot : ¬ (k1 + j < k1) := by omega
      have hsub : k1 + j - k1 = j := by omega
      simp [hnot, hsub]

theorem InP.neg {s : IntFPS} (hs : InP s) : InP (fun n => -s n) := by
  obtain ⟨k, U, M, h, hs1⟩ := hs
  refine ⟨k, fun j n => -(U j n), M, ?_, ?_⟩
  · intro j hj
    refine ⟨(h j hj).1, ?_⟩
    rw [ofIntFPS_neg]; exact (h j hj).2.neg
  · intro n
    dsimp only
    rw [hs1 n, ← AbGroup.finSum_neg]
    apply AbGroup.finSum_congr; intro j _
    split <;> rfl

theorem InP.of_prime_extract {p : Nat} (hp : IsPrime p) {s : IntFPS} (hs : IsAlg (ofIntFPS s)) :
    InP (fun n => if p ∣ n then s n else 0) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨1, fun _ k => s (p * k), fun _ => p, ?_, ?_⟩
  · intro j _
    refine ⟨hp.1, ?_⟩
    have heq : ofIntFPS (fun k => s (p * k)) = FPS.contract p (ofIntFPS s) := rfl
    rw [heq]; exact IsAlg.contract_prime hp hs
  · intro n
    show (if p ∣ n then s n else 0) = 0 + (if p ∣ n then s (p * (n / p)) else 0)
    rw [Int.zero_add]
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd, ite_eq_left hd, Nat.mul_div_cancel' hd]
    · rw [ite_eq_right hd, ite_eq_right hd]

theorem InP_rat.of_prime_extract {p : Nat} (hp : IsPrime p) {s : IntFPS} (hs : IsRat (ofIntFPS s)) :
    InP_rat (fun n => if p ∣ n then s n else 0) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  refine ⟨InP.of_prime_extract hp hs.toIsAlg, ?_⟩
  have heq : ofIntFPS (fun n => if p ∣ n then s n else 0) = FPS.apExtract p 0 (ofIntFPS s) := by
    funext n
    show Q.ofInt (if p ∣ n then s n else 0) = if n % p = 0 then Q.ofInt (s n) else 0
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd, ite_eq_left (Nat.mod_eq_zero_of_dvd hd)]
    · have hne : n % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [ite_eq_right hd, ite_eq_right hne]; rfl
  rw [heq]; exact IsRat.apExtract hp_pos 0 hs

theorem InSubAlg.zero : InSubAlg (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, InD.zero, InZPoly.zero, InP.zero, fun _ => rfl⟩

theorem InSubAlg.add {s t : IntFPS} (hs : InSubAlg s) (ht : InSubAlg t) :
    InSubAlg (fun n => s n + t n) := by
  obtain ⟨d1, f1, p1, hd1, hf1, hp1, h1⟩ := hs
  obtain ⟨d2, f2, p2, hd2, hf2, hp2, h2⟩ := ht
  refine ⟨fun n => d1 n + d2 n, fun n => f1 n + f2 n, fun n => p1 n + p2 n,
          hd1.add hd2, hf1.add hf2, hp1.add hp2, fun n => ?_⟩
  dsimp only; rw [h1 n, h2 n]; omega

theorem InSubAlg.neg {s : IntFPS} (hs : InSubAlg s) : InSubAlg (fun n => -s n) := by
  obtain ⟨d, f, p, hd, hf, hp, h⟩ := hs
  refine ⟨fun n => -d n, fun n => -f n, fun n => -p n, hd.neg, hf.neg, hp.neg, fun n => ?_⟩
  dsimp only; rw [h n]; omega

theorem InD_rat.zero : InD_rat (fun _ => 0) := ⟨InD.zero, IsRat.zero⟩
theorem InD_rat.add {s t : IntFPS} (hs : InD_rat s) (ht : InD_rat t) : InD_rat (fun n => s n + t n) :=
  ⟨hs.1.add ht.1, by rw [ofIntFPS_add]; exact hs.2.add ht.2⟩
theorem InD_rat.neg {s : IntFPS} (hs : InD_rat s) : InD_rat (fun n => -s n) :=
  ⟨hs.1.neg, by rw [ofIntFPS_neg]; exact hs.2.neg⟩

theorem InP_rat.zero : InP_rat (fun _ => 0) := ⟨InP.zero, IsRat.zero⟩
theorem InP_rat.add {s t : IntFPS} (hs : InP_rat s) (ht : InP_rat t) : InP_rat (fun n => s n + t n) :=
  ⟨hs.1.add ht.1, by rw [ofIntFPS_add]; exact hs.2.add ht.2⟩
theorem InP_rat.neg {s : IntFPS} (hs : InP_rat s) : InP_rat (fun n => -s n) :=
  ⟨hs.1.neg, by rw [ofIntFPS_neg]; exact hs.2.neg⟩

theorem InSubRat.zero : InSubRat (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, InD_rat.zero, InZPoly.zero, InP_rat.zero, fun _ => rfl⟩

theorem InSubRat.add {s t : IntFPS} (hs : InSubRat s) (ht : InSubRat t) :
    InSubRat (fun n => s n + t n) := by
  obtain ⟨d1, f1, p1, hd1, hf1, hp1, h1⟩ := hs
  obtain ⟨d2, f2, p2, hd2, hf2, hp2, h2⟩ := ht
  refine ⟨fun n => d1 n + d2 n, fun n => f1 n + f2 n, fun n => p1 n + p2 n,
          hd1.add hd2, hf1.add hf2, hp1.add hp2, fun n => ?_⟩
  dsimp only; rw [h1 n, h2 n]; omega

theorem InSubRat.neg {s : IntFPS} (hs : InSubRat s) : InSubRat (fun n => -s n) := by
  obtain ⟨d, f, p, hd, hf, hp, h⟩ := hs
  refine ⟨fun n => -d n, fun n => -f n, fun n => -p n, hd.neg, hf.neg, hp.neg, fun n => ?_⟩
  dsimp only; rw [h n]; omega

theorem InSubA_rat.zero : InSubA_rat (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, InD_rat.zero, InZPoly.zero, fun _ => rfl⟩
theorem InSubA_rat.add {s t : IntFPS} (hs : InSubA_rat s) (ht : InSubA_rat t) :
    InSubA_rat (fun n => s n + t n) := by
  obtain ⟨d1, f1, hd1, hf1, h1⟩ := hs
  obtain ⟨d2, f2, hd2, hf2, h2⟩ := ht
  refine ⟨fun n => d1 n + d2 n, fun n => f1 n + f2 n, hd1.add hd2, hf1.add hf2, fun n => ?_⟩
  dsimp only; rw [h1 n, h2 n]; omega
theorem InSubA_rat.neg {s : IntFPS} (hs : InSubA_rat s) : InSubA_rat (fun n => -s n) := by
  obtain ⟨d, f, hd, hf, h⟩ := hs
  refine ⟨fun n => -d n, fun n => -f n, hd.neg, hf.neg, fun n => ?_⟩
  dsimp only; rw [h n]; omega

theorem InF_alg.zero : InF_alg (fun _ => 0) := ⟨IsAlg.zero, ⟨0, fun _ _ _ => Int.dvd_zero _⟩⟩
theorem InF_alg.add {s t : IntFPS} (hs : InF_alg s) (ht : InF_alg t) :
    InF_alg (fun n => s n + t n) := by
  refine ⟨by rw [ofIntFPS_add]; exact hs.1.add ht.1, ?_⟩
  obtain ⟨Ns, hNs⟩ := hs.2; obtain ⟨Nt, hNt⟩ := ht.2
  exact ⟨Ns + Nt, fun p hp hgt => Int.dvd_add (hNs p hp (by omega)) (hNt p hp (by omega))⟩
theorem InF_alg.neg {s : IntFPS} (hs : InF_alg s) : InF_alg (fun n => -s n) := by
  refine ⟨by rw [ofIntFPS_neg]; exact hs.1.neg, ?_⟩
  obtain ⟨Ns, hNs⟩ := hs.2
  exact ⟨Ns, fun p hp hgt => Int.dvd_neg.mpr (hNs p hp hgt)⟩

theorem InF_rat.zero : InF_rat (fun _ => 0) := ⟨InF_alg.zero, IsRat.zero⟩
theorem InF_rat.add {s t : IntFPS} (hs : InF_rat s) (ht : InF_rat t) :
    InF_rat (fun n => s n + t n) :=
  ⟨hs.1.add ht.1, by rw [ofIntFPS_add]; exact hs.2.add ht.2⟩
theorem InF_rat.neg {s : IntFPS} (hs : InF_rat s) : InF_rat (fun n => -s n) :=
  ⟨hs.1.neg, by rw [ofIntFPS_neg]; exact hs.2.neg⟩

/-- Prime-by-prime sieving of an `IntFPS`. -/
def sieveList : List Nat → IntFPS → IntFPS
  | [], s => s
  | p :: ps, s => fun n => if p ∣ n then 0 else sieveList ps s n

theorem sieveList_eq (ps : List Nat) (s : IntFPS) (n : Nat) :
    sieveList ps s n = if ∀ p ∈ ps, ¬ (p ∣ n) then s n else 0 := by
  induction ps with
  | nil => simp [sieveList]
  | cons p ps ih =>
    simp only [sieveList, ih]
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd]
      have hnot : ¬ (∀ q ∈ p :: ps, ¬ (q ∣ n)) := fun h => h p List.mem_cons_self hd
      rw [ite_eq_right hnot]
    · rw [ite_eq_right hd]
      by_cases hall : ∀ q ∈ ps, ¬ (q ∣ n)
      · have hall' : ∀ q ∈ p :: ps, ¬ (q ∣ n) := by
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · exact hd
          · exact hall q hq'
        rw [ite_eq_left hall, ite_eq_left hall']
      · have hnot : ¬ (∀ q ∈ p :: ps, ¬ (q ∣ n)) := fun h => hall (fun q hq => h q (List.mem_cons_of_mem p hq))
        rw [ite_eq_right hall, ite_eq_right hnot]

theorem sieveList_isAlg (ps : List Nat) (hps : ∀ p ∈ ps, IsPrime p) {s : IntFPS}
    (hs : IsAlg (ofIntFPS s)) :
    IsAlg (ofIntFPS (sieveList ps s)) ∧ InP (fun n => s n - sieveList ps s n) := by
  induction ps with
  | nil =>
    refine ⟨hs, ?_⟩
    have : (fun n => s n - sieveList [] s n) = fun _ => 0 := funext fun n => Int.sub_self (s n)
    rw [this]; exact InP.zero
  | cons p ps ih =>
    have hp : IsPrime p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, IsPrime q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨halg_ps, hP_ps⟩ := ih hps'
    let t := sieveList ps s
    have hdiff_p : (fun n => t n - sieveList (p :: ps) s n) = fun n => if p ∣ n then t n else 0 := by
      funext n; simp only [sieveList]
      by_cases hd : p ∣ n
      · rw [ite_eq_left hd, ite_eq_left hd, Int.sub_zero]
      · rw [ite_eq_right hd, ite_eq_right hd, Int.sub_self]
    have hP_p : InP (fun n => t n - sieveList (p :: ps) s n) := by
      rw [hdiff_p]; exact InP.of_prime_extract hp halg_ps
    have hsub_eq : (fun n => s n - sieveList (p :: ps) s n)
                 = fun n => (s n - t n) + (t n - sieveList (p :: ps) s n) :=
      funext fun n => by omega
    have halg_new : IsAlg (ofIntFPS (sieveList (p :: ps) s)) := by
      have heq : ofIntFPS (sieveList (p :: ps) s)
               = ofIntFPS t + -(FPS.apExtract p 0 (ofIntFPS t)) := by
        funext n
        show Q.ofInt (if p ∣ n then 0 else t n) = Q.ofInt (t n) + -(if n % p = 0 then Q.ofInt (t n) else 0)
        by_cases hd : p ∣ n
        · rw [ite_eq_left hd, ite_eq_left (Nat.mod_eq_zero_of_dvd hd), Field.add_neg]; rfl
        · have hne : n % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
          rw [ite_eq_right hd, ite_eq_right hne, Field.neg_zero, Field.add_zero]
      rw [heq]
      exact halg_ps.add (IsAlg.apExtract_prime hp 0 (by have := hp.1; omega) halg_ps).neg
    exact ⟨halg_new, by rw [hsub_eq]; exact hP_ps.add hP_p⟩

theorem sieveList_isRat (ps : List Nat) (hps : ∀ p ∈ ps, IsPrime p) {s : IntFPS}
    (hs : IsRat (ofIntFPS s)) :
    IsRat (ofIntFPS (sieveList ps s)) ∧ InP_rat (fun n => s n - sieveList ps s n) := by
  induction ps with
  | nil =>
    refine ⟨hs, ?_⟩
    have : (fun n => s n - sieveList [] s n) = fun _ => 0 := funext fun n => Int.sub_self (s n)
    rw [this]; exact InP_rat.zero
  | cons p ps ih =>
    have hp : IsPrime p := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, IsPrime q := fun q hq => hps q (List.mem_cons_of_mem p hq)
    obtain ⟨hrat_ps, hP_ps⟩ := ih hps'
    let t := sieveList ps s
    have hdiff_p : (fun n => t n - sieveList (p :: ps) s n) = fun n => if p ∣ n then t n else 0 := by
      funext n; simp only [sieveList]
      by_cases hd : p ∣ n
      · rw [ite_eq_left hd, ite_eq_left hd, Int.sub_zero]
      · rw [ite_eq_right hd, ite_eq_right hd, Int.sub_self]
    have hP_p : InP_rat (fun n => t n - sieveList (p :: ps) s n) := by
      rw [hdiff_p]; exact InP_rat.of_prime_extract hp hrat_ps
    have hsub_eq : (fun n => s n - sieveList (p :: ps) s n)
                 = fun n => (s n - t n) + (t n - sieveList (p :: ps) s n) :=
      funext fun n => by omega
    have hrat_new : IsRat (ofIntFPS (sieveList (p :: ps) s)) := by
      have heq : ofIntFPS (sieveList (p :: ps) s)
               = ofIntFPS t + -(FPS.apExtract p 0 (ofIntFPS t)) := by
        funext n
        show Q.ofInt (if p ∣ n then 0 else t n) = Q.ofInt (t n) + -(if n % p = 0 then Q.ofInt (t n) else 0)
        by_cases hd : p ∣ n
        · rw [ite_eq_left hd, ite_eq_left (Nat.mod_eq_zero_of_dvd hd), Field.add_neg]; rfl
        · have hne : n % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
          rw [ite_eq_right hd, ite_eq_right hne, Field.neg_zero, Field.add_zero]
      rw [heq]
      exact hrat_ps.add (IsRat.apExtract (by have := hp.1; omega) 0 hrat_ps).neg
    exact ⟨hrat_new, by rw [hsub_eq]; exact hP_ps.add hP_p⟩

/-- Torsion-freeness of `\mathscr{F}/(D + Z[x] + P)` at any prime `p`. -/
theorem torsion_free_alg_prime {p : Nat} (hp : IsPrime p) {s : IntFPS}
    (hs : IsAlg (ofIntFPS s)) (hmul : InSubAlg (fun n => (p : Int) * s n)) :
    InSubAlg s := by
  obtain ⟨d, f, pser, ⟨U, hU, hdU⟩, ⟨df, hdf⟩, ⟨k, Up, M, hM, hpser⟩, hsum⟩ := hmul
  -- Collect list of primes containing p and one prime divisor of each M j (j < k)
  have hlist : ∃ ps : List Nat, (∀ q ∈ ps, IsPrime q) ∧ p ∈ ps ∧
      ∀ j, j < k → ∃ q ∈ ps, q ∣ M j := by
    suffices ∀ m, m ≤ k → ∃ ps : List Nat, (∀ q ∈ ps, IsPrime q) ∧ p ∈ ps ∧
        ∀ j, j < m → ∃ q ∈ ps, q ∣ M j from this k (Nat.le_refl k)
    intro m; induction m with
    | zero => intro _; exact ⟨[p], fun q hq => by simp at hq; rw [hq]; exact hp, List.mem_cons_self, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨ps, hps, hpin, hMj⟩ := ih (by omega)
      obtain ⟨qm, hqm, hqM⟩ := exists_prime_dvd (hM m (by omega)).1
      refine ⟨qm :: ps, ?_, List.mem_cons_of_mem qm hpin, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hqm
        · exact hps q hq'
      · intro j hj
        by_cases hjm : j < m
        · obtain ⟨q, hq, hd⟩ := hMj j hjm
          exact ⟨q, List.mem_cons_of_mem qm hq, hd⟩
        · have hjeq : j = m := by omega
          subst hjeq; exact ⟨qm, List.mem_cons_self, hqM⟩
  obtain ⟨ps, hps, hpin, hMj⟩ := hlist
  obtain ⟨_, hP_s⟩ := sieveList_isAlg ps hps hs
  obtain ⟨halg_U, _⟩ := sieveList_isAlg ps hps hU
  -- For every n ≥ df with ∀ q ∈ ps, ¬ (q ∣ n), p * s n = n * U n, hence p ∣ U n!
  have hkey : ∀ n, df ≤ n → (∀ q ∈ ps, ¬ (q ∣ n)) → (p : Int) * s n = (n : Int) * U n := by
    intro n hn hall
    have hfn : f n = 0 := hdf n hn
    have hpn : pser n = 0 := by
      rw [hpser n]
      rw [AbGroup.finSum_congr (g := fun _ => (0 : Int)) (fun j hj => by
        obtain ⟨q, hq, hqM⟩ := hMj j hj
        have hnd : ¬ (M j ∣ n) := fun hMn => hall q hq (Nat.dvd_trans hqM hMn)
        exact ite_eq_right hnd)]
      exact AbGroup.finSum_zero k
    have h := hsum n
    dsimp only at h
    rw [hdU n, hfn, hpn] at h
    omega
  -- Define U_tilde n = if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / p else 0
  let U_tilde : IntFPS := fun n => if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0
  have hU_dvd : ∀ n, df ≤ n → (∀ q ∈ ps, ¬ (q ∣ n)) → (p : Int) ∣ U n := by
    intro n hn hall
    have heq := hkey n hn hall
    have hdvd : (p : Int) ∣ ((n : Int) * U n) := ⟨s n, by rw [← heq]⟩
    have hnd_p : ¬ (p ∣ n) := hall p hpin
    have hcop : Nat.Coprime p n := by
      unfold Nat.Coprime
      rcases hp.2 _ (Nat.gcd_dvd_left p n) with h | h
      · exact h
      · exfalso; apply hnd_p; rw [← h]; exact Nat.gcd_dvd_right p n
    -- Use Int.dvd_of_dvd_mul_left? Let's prove via prime_bezout on n % p!
    have hp_pos : 0 < p := by have := hp.1; omega
    have hmod_pos : 0 < n % p := by
      have : n % p ≠ 0 := fun h => hnd_p (Nat.dvd_of_mod_eq_zero h)
      omega
    obtain ⟨u, v, huv⟩ := prime_bezout hp hmod_pos (Nat.mod_lt n hp_pos)
    -- u * (n % p) = 1 + v * p, and n = p * (n / p) + n % p, so u * n - (u * (n/p) + v) * p = 1!
    have hbez : (u : Int) * (n : Int) - ((u * (n / p) + v : Nat) : Int) * (p : Int) = 1 := by
      have hdiv := Nat.div_add_mod n p
      have h1 : u * n = u * (p * (n / p) + n % p) := congrArg (u * ·) hdiv.symm
      rw [Nat.mul_add, huv] at h1
      have h2 : u * n = 1 + (u * (n / p) + v) * p := by
        rw [h1, Nat.add_mul]
        have : u * (p * (n / p)) = u * (n / p) * p := by
          rw [Nat.mul_comm p (n / p), Nat.mul_assoc]
        omega
      omega
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(u : Int) * q - ((u * (n / p) + v : Nat) : Int) * U n, ?_⟩
    have h1 : (p : Int) * ((u : Int) * q - ((u * (n / p) + v : Nat) : Int) * U n)
            = ((u : Int) * (n : Int) - ((u * (n / p) + v : Nat) : Int) * (p : Int)) * U n := by
      rw [Int.mul_sub, Int.sub_mul]
      congr 1
      · calc (p : Int) * ((u : Int) * q) = (u : Int) * ((p : Int) * q) := by rw [Int.mul_left_comm]
          _ = (u : Int) * ((n : Int) * U n) := by rw [← hq]
          _ = (u : Int) * (n : Int) * U n := (Int.mul_assoc _ _ _).symm
      · rw [Int.mul_left_comm, Int.mul_assoc]
    rw [hbez, Int.one_mul] at h1
    exact h1.symm
  -- Show IsAlg (ofIntFPS U_tilde)
  have hU_tilde_alg : IsAlg (ofIntFPS U_tilde) := by
    have hpoly : IsPoly (ofIntFPS (fun n => if n < df then sieveList ps U n else 0)) :=
      ⟨df, fun k hk => by show Q.ofInt (if k < df then sieveList ps U k else 0) = 0; rw [ite_eq_right (by omega)]; rfl⟩
    have heq : ofIntFPS U_tilde
             = FPS.smul (Field.inv (Field.ofNat p))
                 (ofIntFPS (sieveList ps U) + -(ofIntFPS (fun n => if n < df then sieveList ps U n else 0))) := by
      funext n
      have hp_ne : (Field.ofNat p : Q) ≠ 0 := Q.ofNat_ne_zero (by have := hp.1; omega)
      show Q.ofInt (U_tilde n) = Field.inv (Field.ofNat p) * (Q.ofInt (sieveList ps U n) + -(Q.ofInt (if n < df then sieveList ps U n else 0)))
      rw [sieveList_eq]
      by_cases hcond : df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n)
      · have hnotlt : ¬ (n < df) := by omega
        have hall : ∀ q ∈ ps, ¬ (q ∣ n) := hcond.2
        change Q.ofInt (if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0)
             = Field.inv (Field.ofNat p) * (Q.ofInt (if ∀ q ∈ ps, ¬ (q ∣ n) then U n else 0)
               + -(Q.ofInt (if n < df then (if ∀ q ∈ ps, ¬ (q ∣ n) then U n else 0) else 0)))
        rw [ite_eq_left hcond, ite_eq_left hall, ite_eq_right hnotlt]
        have hzero : Q.ofInt 0 = 0 := rfl
        rw [hzero, Field.neg_zero, Field.add_zero]
        obtain ⟨q, hq⟩ := hU_dvd n hcond.1 hcond.2
        have hdiv : U n / (p : Int) = q := by
          rw [hq, Int.mul_ediv_cancel_left q (by have := hp.1; omega)]
        rw [hdiv, hq, Q.ofInt_mul]
        change Q.ofInt q = Field.inv (Field.ofNat p) * (Q.ofNat p * Q.ofInt q)
        rw [Q.ofNat_eq_fieldOfNat, ← Field.mul_assoc, Field.inv_mul hp_ne, Field.one_mul]
      · simp only [U_tilde, hcond, ↓reduceIte]
        by_cases hlt : n < df
        · simp only [hlt, ↓reduceIte, Field.add_neg, Field.mul_zero]; rfl
        · have hnotall : ¬ (∀ q ∈ ps, ¬ (q ∣ n)) := fun h => hcond ⟨by omega, h⟩
          rw [ite_eq_right hlt, ite_eq_right hnotall]
          show (0 : Q) = Field.inv (Field.ofNat p) * (0 + -(0 : Q))
          rw [Field.neg_zero, Field.add_zero, Field.mul_zero]
    rw [heq]
    exact (halg_U.add (IsAlg.ofPoly hpoly).neg).smul _
  -- Now decompose s = (n * U_tilde n) + (poly < df) + (s - sieveList ps s)!
  refine ⟨fun n => (n : Int) * U_tilde n,
          fun n => if n < df then sieveList ps s n else 0,
          fun n => s n - sieveList ps s n,
          ⟨U_tilde, hU_tilde_alg, fun _ => rfl⟩,
          ⟨df, fun n hn => ite_eq_right (by omega)⟩,
          hP_s, ?_⟩
  intro n
  dsimp only
  by_cases hlt : n < df
  · have hnot : ¬ (df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n)) := by omega
    simp only [U_tilde, hlt, hnot, ↓reduceIte, Int.mul_zero, Int.zero_add]
    omega
  · rw [ite_eq_right hlt, Int.add_zero, sieveList_eq]
    by_cases hall : ∀ q ∈ ps, ¬ (q ∣ n)
    · have hcond : df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) := ⟨by omega, hall⟩
      change s n = (n : Int) * (if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0)
                   + (s n - if ∀ q ∈ ps, ¬ (q ∣ n) then s n else 0)
      rw [ite_eq_left hcond, ite_eq_left hall]
      have h1 := hkey n (by omega) hall
      obtain ⟨q, hq⟩ := hU_dvd n (by omega) hall
      have hdiv : U n / (p : Int) = q := by rw [hq, Int.mul_ediv_cancel_left q (by have := hp.1; omega)]
      rw [hdiv]
      rw [hq] at h1
      have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
      have hsq : s n = (n : Int) * q := Int.eq_of_mul_eq_mul_left hp_ne (by
        rw [h1, Int.mul_left_comm])
      omega
    · have hnot : ¬ (df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n)) := fun h => hall h.2
      change s n = (n : Int) * (if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0)
                   + (s n - if ∀ q ∈ ps, ¬ (q ∣ n) then s n else 0)
      rw [ite_eq_right hnot, ite_eq_right hall, Int.mul_zero, Int.zero_add, Int.sub_zero]

/-- Torsion-freeness of `\mathfrak{P}_\varnothing = \mathscr{F}_\varnothing / (D_\varnothing + Z[x] + P_\varnothing)` at any prime `p`. -/
theorem torsion_free_rat_prime {p : Nat} (hp : IsPrime p) {s : IntFPS}
    (hs : IsRat (ofIntFPS s)) (hmul : InSubRat (fun n => (p : Int) * s n)) :
    InSubRat s := by
  obtain ⟨d, f, pser, ⟨⟨U, hU_alg, hdU⟩, hd_rat⟩, ⟨df, hdf⟩, ⟨⟨k, Up, M, hM, hpser⟩, _⟩, hsum⟩ := hmul
  -- By isRat_of_isAlg_xDeriv, U itself is rational!
  have hU_rat : IsRat (ofIntFPS U) := by
    apply isRat_of_isAlg_xDeriv hU_alg
    have heq : FPS.xDeriv (ofIntFPS U) = ofIntFPS d := by
      rw [← ofIntFPS_xDeriv]; exact congrArg ofIntFPS (funext fun n => (hdU n).symm)
    rw [heq]; exact hd_rat
  have hlist : ∃ ps : List Nat, (∀ q ∈ ps, IsPrime q) ∧ p ∈ ps ∧
      ∀ j, j < k → ∃ q ∈ ps, q ∣ M j := by
    suffices ∀ m, m ≤ k → ∃ ps : List Nat, (∀ q ∈ ps, IsPrime q) ∧ p ∈ ps ∧
        ∀ j, j < m → ∃ q ∈ ps, q ∣ M j from this k (Nat.le_refl k)
    intro m; induction m with
    | zero => intro _; exact ⟨[p], fun q hq => by simp at hq; rw [hq]; exact hp, List.mem_cons_self, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨ps, hps, hpin, hMj⟩ := ih (by omega)
      obtain ⟨qm, hqm, hqM⟩ := exists_prime_dvd (hM m (by omega)).1
      refine ⟨qm :: ps, ?_, List.mem_cons_of_mem qm hpin, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hqm
        · exact hps q hq'
      · intro j hj
        by_cases hjm : j < m
        · obtain ⟨q, hq, hd⟩ := hMj j hjm; exact ⟨q, List.mem_cons_of_mem qm hq, hd⟩
        · have hjeq : j = m := by omega
          subst hjeq
          exact ⟨qm, List.mem_cons_self, hqM⟩
  obtain ⟨ps, hps, hpin, hMj⟩ := hlist
  obtain ⟨_, hP_s⟩ := sieveList_isRat ps hps hs
  obtain ⟨hrat_U, _⟩ := sieveList_isRat ps hps hU_rat
  have hkey : ∀ n, df ≤ n → (∀ q ∈ ps, ¬ (q ∣ n)) → (p : Int) * s n = (n : Int) * U n := by
    intro n hn hall
    have hfn : f n = 0 := hdf n hn
    have hpn : pser n = 0 := by
      rw [hpser n]
      rw [AbGroup.finSum_congr (g := fun _ => (0 : Int)) (fun j hj => by
        obtain ⟨q, hq, hqM⟩ := hMj j hj
        exact ite_eq_right (fun hMn => hall q hq (Nat.dvd_trans hqM hMn)))]
      exact AbGroup.finSum_zero k
    have h := hsum n; dsimp only at h; rw [hdU n, hfn, hpn] at h; omega
  let U_tilde : IntFPS := fun n => if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0
  have hU_dvd : ∀ n, df ≤ n → (∀ q ∈ ps, ¬ (q ∣ n)) → (p : Int) ∣ U n := by
    intro n hn hall
    have heq := hkey n hn hall
    have hdvd : (p : Int) ∣ ((n : Int) * U n) := ⟨s n, by rw [← heq]⟩
    have hnd_p : ¬ (p ∣ n) := hall p hpin
    have hp_pos : 0 < p := by have := hp.1; omega
    have hmod_pos : 0 < n % p := by
      have : n % p ≠ 0 := fun h => hnd_p (Nat.dvd_of_mod_eq_zero h); omega
    obtain ⟨u, v, huv⟩ := prime_bezout hp hmod_pos (Nat.mod_lt n hp_pos)
    have hbez : (u : Int) * (n : Int) - ((u * (n / p) + v : Nat) : Int) * (p : Int) = 1 := by
      have hdiv := Nat.div_add_mod n p
      have h1 : u * n = u * (p * (n / p) + n % p) := congrArg (u * ·) hdiv.symm
      rw [Nat.mul_add, huv] at h1
      have h2 : u * n = 1 + (u * (n / p) + v) * p := by
        rw [h1, Nat.add_mul]
        have : u * (p * (n / p)) = u * (n / p) * p := by rw [Nat.mul_comm p (n / p), Nat.mul_assoc]
        omega
      omega
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(u : Int) * q - ((u * (n / p) + v : Nat) : Int) * U n, ?_⟩
    have h1 : (p : Int) * ((u : Int) * q - ((u * (n / p) + v : Nat) : Int) * U n)
            = ((u : Int) * (n : Int) - ((u * (n / p) + v : Nat) : Int) * (p : Int)) * U n := by
      rw [Int.mul_sub, Int.sub_mul]
      congr 1
      · calc (p : Int) * ((u : Int) * q) = (u : Int) * ((p : Int) * q) := by rw [Int.mul_left_comm]
          _ = (u : Int) * ((n : Int) * U n) := by rw [← hq]
          _ = (u : Int) * (n : Int) * U n := (Int.mul_assoc _ _ _).symm
      · rw [Int.mul_left_comm, Int.mul_assoc]
    rw [hbez, Int.one_mul] at h1; exact h1.symm
  have hU_tilde_rat : IsRat (ofIntFPS U_tilde) := by
    have hpoly : IsPoly (ofIntFPS (fun n => if n < df then sieveList ps U n else 0)) :=
      ⟨df, fun k hk => by show Q.ofInt (if k < df then sieveList ps U k else 0) = 0; rw [ite_eq_right (by omega)]; rfl⟩
    have heq : ofIntFPS U_tilde
             = FPS.smul (Field.inv (Field.ofNat p))
                 (ofIntFPS (sieveList ps U) + -(ofIntFPS (fun n => if n < df then sieveList ps U n else 0))) := by
      funext n
      have hp_ne : (Field.ofNat p : Q) ≠ 0 := Q.ofNat_ne_zero (by have := hp.1; omega)
      show Q.ofInt (U_tilde n) = Field.inv (Field.ofNat p) * (Q.ofInt (sieveList ps U n) + -(Q.ofInt (if n < df then sieveList ps U n else 0)))
      rw [sieveList_eq]
      by_cases hcond : df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n)
      · have hnotlt : ¬ (n < df) := by omega
        have hall : ∀ q ∈ ps, ¬ (q ∣ n) := hcond.2
        change Q.ofInt (if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0)
             = Field.inv (Field.ofNat p) * (Q.ofInt (if ∀ q ∈ ps, ¬ (q ∣ n) then U n else 0)
               + -(Q.ofInt (if n < df then (if ∀ q ∈ ps, ¬ (q ∣ n) then U n else 0) else 0)))
        rw [ite_eq_left hcond, ite_eq_left hall, ite_eq_right hnotlt]
        have hzero : Q.ofInt 0 = 0 := rfl
        rw [hzero, Field.neg_zero, Field.add_zero]
        obtain ⟨q, hq⟩ := hU_dvd n hcond.1 hcond.2
        have hdiv : U n / (p : Int) = q := by rw [hq, Int.mul_ediv_cancel_left q (by have := hp.1; omega)]
        rw [hdiv, hq, Q.ofInt_mul]
        change Q.ofInt q = Field.inv (Field.ofNat p) * (Q.ofNat p * Q.ofInt q)
        rw [Q.ofNat_eq_fieldOfNat, ← Field.mul_assoc, Field.inv_mul hp_ne, Field.one_mul]
      · simp only [U_tilde, hcond, ↓reduceIte]
        by_cases hlt : n < df
        · simp only [hlt, ↓reduceIte, Field.add_neg, Field.mul_zero]; rfl
        · have hnotall : ¬ (∀ q ∈ ps, ¬ (q ∣ n)) := fun h => hcond ⟨by omega, h⟩
          rw [ite_eq_right hlt, ite_eq_right hnotall]
          show (0 : Q) = Field.inv (Field.ofNat p) * (0 + -(0 : Q))
          rw [Field.neg_zero, Field.add_zero, Field.mul_zero]
    rw [heq]
    exact (hrat_U.add (IsRat.ofPoly hpoly).neg).smul _
  refine ⟨fun n => (n : Int) * U_tilde n,
          fun n => if n < df then sieveList ps s n else 0,
          fun n => s n - sieveList ps s n,
          ⟨⟨U_tilde, hU_tilde_rat.toIsAlg, fun _ => rfl⟩, by rw [ofIntFPS_xDeriv]; exact hU_tilde_rat.xDeriv⟩,
          ⟨df, fun n hn => ite_eq_right (by omega)⟩,
          hP_s, ?_⟩
  intro n
  dsimp only
  by_cases hlt : n < df
  · have hnot : ¬ (df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n)) := by omega
    simp only [U_tilde, hlt, hnot, ↓reduceIte, Int.mul_zero, Int.zero_add]; omega
  · rw [ite_eq_right hlt, Int.add_zero, sieveList_eq]
    by_cases hall : ∀ q ∈ ps, ¬ (q ∣ n)
    · have hcond : df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) := ⟨by omega, hall⟩
      change s n = (n : Int) * (if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0)
                   + (s n - if ∀ q ∈ ps, ¬ (q ∣ n) then s n else 0)
      rw [ite_eq_left hcond, ite_eq_left hall]
      have h1 := hkey n (by omega) hall
      obtain ⟨q, hq⟩ := hU_dvd n (by omega) hall
      have hdiv : U n / (p : Int) = q := by rw [hq, Int.mul_ediv_cancel_left q (by have := hp.1; omega)]
      rw [hdiv]; rw [hq] at h1
      have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
      have hsq : s n = (n : Int) * q := Int.eq_of_mul_eq_mul_left hp_ne (by rw [h1, Int.mul_left_comm])
      omega
    · have hnot : ¬ (df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n)) := fun h => hall h.2
      change s n = (n : Int) * (if df ≤ n ∧ ∀ q ∈ ps, ¬ (q ∣ n) then U n / (p : Int) else 0)
                   + (s n - if ∀ q ∈ ps, ¬ (q ∣ n) then s n else 0)
      rw [ite_eq_right hnot, ite_eq_right hall, Int.mul_zero, Int.zero_add, Int.sub_zero]

/-- Divisibility of `\mathscr{F}/(D + Z[x] + P)` by any prime `p`. -/
theorem divisible_alg_prime {p : Nat} (hp : IsPrime p) {s : IntFPS} (hs : InF_alg s) :
    ∃ t : IntFPS, InF_alg t ∧ InSubAlg (fun n => s n - (p : Int) * t n) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp_neQ : (Field.ofNat p : Q) ≠ 0 := Q.ofNat_ne_zero (by omega)
  let s_tilde : IntFPS := sieveList [p] s
  obtain ⟨hs_tilde_alg, hP_s⟩ := sieveList_isAlg [p] (fun q hq => by simp at hq; rw [hq]; exact hp) hs.1
  -- For each 1 ≤ a < p, pick inv_p a with (inv_p a * a) % p = 1
  let inv_p : Nat → Nat := fun a =>
    if ha : 0 < a ∧ a < p then Classical.choose (prime_bezout hp ha.1 ha.2) else 0
  have hinv_spec : ∀ a, 0 < a → a < p → ∃ v, inv_p a * a = 1 + v * p := by
    intro a ha1 ha2
    have hcond : 0 < a ∧ a < p := ⟨ha1, ha2⟩
    simp only [inv_p, hcond]
    exact Classical.choose_spec (prime_bezout hp ha1 ha2)
  -- U n = - finSum p (fun a => if a = 0 then 0 else if n % p = a then (inv_p a : Int) * s n else 0)
  let U : IntFPS := fun n =>
    -(finSum p (fun a => if a = 0 then 0 else if n % p = a then (inv_p a : Int) * s n else 0))
  have hU_alg : IsAlg (ofIntFPS U) := by
    have hU_eq : ofIntFPS U
        = -(finSum p (fun a => if a = 0 then 0 else FPS.smul (Q.ofInt (inv_p a)) (FPS.apExtract p a (ofIntFPS s)))) := by
      funext n
      have hfin_eval : ∀ m (φ : Nat → FPS Q), (finSum m φ) n = finSum m (fun a => φ a n) := by
        intro m φ; induction m with | zero => rfl | succ m ih => exact congrArg (· + φ m n) ih
      show Q.ofInt (U n) = -(finSum p (fun a => if a = 0 then 0 else FPS.smul (Q.ofInt (inv_p a)) (FPS.apExtract p a (ofIntFPS s)))) n
      rw [hfin_eval]
      simp only [U, Q.ofInt_neg]
      congr 1
      have hfin_Q : ∀ m (φ : Nat → Int), Q.ofInt (finSum m φ) = finSum m (fun a => Q.ofInt (φ a)) := by
        intro m φ; induction m with | zero => rfl | succ m ih => simp only [finSum, Q.ofInt_add, ih]
      rw [hfin_Q]
      apply AbGroup.finSum_congr; intro a _
      by_cases ha0 : a = 0
      · simp [ha0]; rfl
      · simp only [ha0, ↓reduceIte]
        show Q.ofInt (if n % p = a then (inv_p a : Int) * s n else 0)
           = Q.ofInt (inv_p a) * (if n % p = a then Q.ofInt (s n) else 0)
        by_cases hmod : n % p = a
        · rw [ite_eq_left hmod, ite_eq_left hmod, Q.ofInt_mul]
        · rw [ite_eq_right hmod, ite_eq_right hmod, Field.mul_zero]; rfl
    rw [hU_eq]
    apply IsAlg.neg
    have hfin_alg : ∀ m, m ≤ p →
        IsAlg (finSum m (fun a => if a = 0 then 0 else FPS.smul (Q.ofInt (inv_p a)) (FPS.apExtract p a (ofIntFPS s)))) := by
      intro m; induction m with
      | zero => intro _; exact IsAlg.zero
      | succ m ih =>
        intro hm
        apply (ih (by omega)).add
        by_cases hm0 : m = 0
        · simp [hm0]; exact IsAlg.zero
        · simp only [hm0, ↓reduceIte]
          exact (IsAlg.apExtract_prime hp m (by omega) hs.1).smul _
    exact hfin_alg p (Nat.le_refl p)
  -- Check that p ∣ (s_tilde n + n * U n) for every n!
  have hdvd_num : ∀ n : Nat, (p : Int) ∣ (s_tilde n + (n : Int) * U n) := by
    intro n
    by_cases hpn : p ∣ n
    · have hs0 : s_tilde n = 0 := by simp [s_tilde, sieveList, hpn]
      have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
      have hU0 : U n = 0 := by
        simp only [U]
        rw [AbGroup.finSum_congr (g := fun _ => (0 : Int)) (fun a _ => by
          by_cases ha0 : a = 0
          · simp [ha0]
          · simp [ha0, hmod0, Ne.symm ha0])]
        rw [AbGroup.finSum_zero]; rfl
      rw [hs0, hU0]; exact Int.dvd_zero _
    · have hst : s_tilde n = s n := by simp [s_tilde, sieveList, hpn]
      let a := n % p
      have ha1 : 0 < a := by
        have : n % p ≠ 0 := fun h => hpn (Nat.dvd_of_mod_eq_zero h); omega
      have ha2 : a < p := Nat.mod_lt n hp_pos
      have hU_val : U n = -((inv_p a : Int) * s n) := by
        simp only [U]
        congr 1
        rw [AbGroup.finSum_single (k := a) ha2]
        · have ha0 : a ≠ 0 := by omega
          simp [ha0, a]
        · intro i _ hne
          by_cases hi0 : i = 0
          · simp [hi0]
          · have hne' : n % p ≠ i := fun h => hne h.symm
            simp [hi0, hne']
      obtain ⟨v, hv⟩ := hinv_spec a ha1 ha2
      have hdiv := Nat.div_add_mod n p
      -- n * inv_p a = (p * (n/p) + a) * inv_p a = 1 + (n/p * inv_p a + v) * p
      have h1 : n * inv_p a = 1 + (n / p * inv_p a + v) * p := by
        have hmul : n * inv_p a = (p * (n / p) + a) * inv_p a := congrArg (· * inv_p a) hdiv.symm
        rw [Nat.add_mul, Nat.mul_comm a (inv_p a), hv] at hmul
        have h2 : p * (n / p) * inv_p a = n / p * inv_p a * p := by
          rw [Nat.mul_comm p (n / p), Nat.mul_assoc, Nat.mul_comm p (inv_p a), ← Nat.mul_assoc]
        rw [Nat.add_mul]; omega
      rw [hst, hU_val]
      refine ⟨-(((n / p * inv_p a + v : Nat) : Int) * s n), ?_⟩
      have h1z : (n : Int) * (inv_p a : Int) = 1 + ((n / p * inv_p a + v : Nat) : Int) * (p : Int) := by omega
      calc s n + (n : Int) * -((inv_p a : Int) * s n)
          = (1 - (n : Int) * (inv_p a : Int)) * s n := by
            rw [Int.sub_mul, Int.one_mul, Int.mul_neg, Int.mul_assoc]; omega
        _ = -(((n / p * inv_p a + v : Nat) : Int) * (p : Int)) * s n := by rw [h1z]; congr 1; omega
        _ = (p : Int) * -(((n / p * inv_p a + v : Nat) : Int) * s n) := by
            rw [Int.neg_mul, Int.mul_neg, Int.mul_comm ((n / p * inv_p a + v : Nat) : Int) (p : Int), Int.mul_assoc]
  let t : IntFPS := fun n => (s_tilde n + (n : Int) * U n) / (p : Int)
  have hpt : ∀ n, (p : Int) * t n = s_tilde n + (n : Int) * U n := by
    intro n
    obtain ⟨q, hq⟩ := hdvd_num n
    simp only [t, hq, Int.mul_ediv_cancel_left q (by omega : (p : Int) ≠ 0)]
  have ht_alg : IsAlg (ofIntFPS t) := by
    have heq : ofIntFPS t = FPS.smul (Field.inv (Field.ofNat p)) (ofIntFPS s_tilde + FPS.xDeriv (ofIntFPS U)) := by
      funext n
      show Q.ofInt (t n) = Field.inv (Field.ofNat p) * (Q.ofInt (s_tilde n) + Field.ofNat n * Q.ofInt (U n))
      rw [← Q.ofNat_eq_fieldOfNat n]
      have h1 : Q.ofInt (s_tilde n) + Q.ofNat n * Q.ofInt (U n) = Q.ofInt ((p : Int) * t n) := by
        unfold Q.ofNat; rw [← Q.ofInt_mul, ← Q.ofInt_add, hpt n]
      rw [h1, Q.ofInt_mul]
      change Q.ofInt (t n) = Field.inv (Field.ofNat p) * (Q.ofNat p * Q.ofInt (t n))
      rw [Q.ofNat_eq_fieldOfNat, ← Field.mul_assoc, Field.inv_mul hp_neQ, Field.one_mul]
    rw [heq]
    exact (hs_tilde_alg.add hU_alg.xDeriv).smul _
  have ht_fermat : HasFermatProp t := by
    obtain ⟨Ns, hNs⟩ := hs.2
    refine ⟨p + Ns, fun q hq hgt => ?_⟩
    have hq_ne_p : q ≠ p := by omega
    have hnd_p : ¬ (p ∣ q) := by
      intro hd; rcases hq.2 p hd with h1 | h2
      · have := hp.1; omega
      · exact hq_ne_p h2.symm
    have hstq : s_tilde q = s q := by simp [s_tilde, sieveList, hnd_p]
    have hq_dvd_pt : (q : Int) ∣ ((p : Int) * t q) := by
      rw [hpt q, hstq]
      exact Int.dvd_add (hNs q hq (by omega)) ⟨U q, rfl⟩
    obtain ⟨u, v, huv⟩ := prime_bezout hq hp_pos (by omega)
    obtain ⟨w, hw⟩ := hq_dvd_pt
    refine ⟨(u : Int) * w - (v : Int) * t q, ?_⟩
    have h1 : (q : Int) * ((u : Int) * w - (v : Int) * t q)
            = ((u : Int) * (p : Int) - (v : Int) * (q : Int)) * t q := by
      rw [Int.mul_sub, Int.sub_mul]
      congr 1
      · calc (q : Int) * ((u : Int) * w) = (u : Int) * ((q : Int) * w) := by rw [Int.mul_left_comm]
          _ = (u : Int) * ((p : Int) * t q) := by rw [← hw]
          _ = (u : Int) * (p : Int) * t q := (Int.mul_assoc _ _ _).symm
      · rw [Int.mul_left_comm, Int.mul_assoc]
    have huv_z : (u : Int) * (p : Int) - (v : Int) * (q : Int) = 1 := by omega
    rw [huv_z, Int.one_mul] at h1; exact h1.symm
  refine ⟨t, ⟨ht_alg, ht_fermat⟩, ?_⟩
  refine ⟨fun n => (n : Int) * (-U n), fun _ => 0, fun n => s n - s_tilde n,
          ⟨fun n => -U n, by rw [ofIntFPS_neg]; exact hU_alg.neg, fun _ => rfl⟩,
          InZPoly.zero, hP_s, fun n => ?_⟩
  dsimp only
  have h := hpt n
  rw [Int.mul_neg]
  omega

/-- Divisibility of `\mathfrak{P}_\varnothing = \mathscr{F}_\varnothing / (D_\varnothing + Z[x] + P_\varnothing)` by any prime `p`. -/
theorem divisible_rat_prime {p : Nat} (hp : IsPrime p) {s : IntFPS} (hs : InF_rat s) :
    ∃ t : IntFPS, InF_rat t ∧ InSubRat (fun n => s n - (p : Int) * t n) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp_neQ : (Field.ofNat p : Q) ≠ 0 := Q.ofNat_ne_zero (by omega)
  let s_tilde : IntFPS := sieveList [p] s
  obtain ⟨hs_tilde_rat, hP_s⟩ := sieveList_isRat [p] (fun q hq => by simp at hq; rw [hq]; exact hp) hs.2
  let inv_p : Nat → Nat := fun a =>
    if ha : 0 < a ∧ a < p then Classical.choose (prime_bezout hp ha.1 ha.2) else 0
  have hinv_spec : ∀ a, 0 < a → a < p → ∃ v, inv_p a * a = 1 + v * p := by
    intro a ha1 ha2
    have hcond : 0 < a ∧ a < p := ⟨ha1, ha2⟩
    simp only [inv_p, hcond]
    exact Classical.choose_spec (prime_bezout hp ha1 ha2)
  let U : IntFPS := fun n =>
    -(finSum p (fun a => if a = 0 then 0 else if n % p = a then (inv_p a : Int) * s n else 0))
  have hU_rat : IsRat (ofIntFPS U) := by
    have hU_eq : ofIntFPS U
        = -(finSum p (fun a => if a = 0 then 0 else FPS.smul (Q.ofInt (inv_p a)) (FPS.apExtract p a (ofIntFPS s)))) := by
      funext n
      have hfin_eval : ∀ m (φ : Nat → FPS Q), (finSum m φ) n = finSum m (fun a => φ a n) := by
        intro m φ; induction m with | zero => rfl | succ m ih => exact congrArg (· + φ m n) ih
      show Q.ofInt (U n) = -(finSum p (fun a => if a = 0 then 0 else FPS.smul (Q.ofInt (inv_p a)) (FPS.apExtract p a (ofIntFPS s)))) n
      rw [hfin_eval]; simp only [U, Q.ofInt_neg]; congr 1
      have hfin_Q : ∀ m (φ : Nat → Int), Q.ofInt (finSum m φ) = finSum m (fun a => Q.ofInt (φ a)) := by
        intro m φ; induction m with | zero => rfl | succ m ih => simp only [finSum, Q.ofInt_add, ih]
      rw [hfin_Q]
      apply AbGroup.finSum_congr; intro a _
      by_cases ha0 : a = 0
      · simp [ha0]; rfl
      · simp only [ha0, ↓reduceIte]
        show Q.ofInt (if n % p = a then (inv_p a : Int) * s n else 0)
           = Q.ofInt (inv_p a) * (if n % p = a then Q.ofInt (s n) else 0)
        by_cases hmod : n % p = a
        · rw [ite_eq_left hmod, ite_eq_left hmod, Q.ofInt_mul]
        · rw [ite_eq_right hmod, ite_eq_right hmod, Field.mul_zero]; rfl
    rw [hU_eq]
    apply IsRat.neg
    have hfin_rat : ∀ m, m ≤ p →
        IsRat (finSum m (fun a => if a = 0 then 0 else FPS.smul (Q.ofInt (inv_p a)) (FPS.apExtract p a (ofIntFPS s)))) := by
      intro m; induction m with
      | zero => intro _; exact IsRat.zero
      | succ m ih =>
        intro hm
        apply (ih (by omega)).add
        by_cases hm0 : m = 0
        · simp [hm0]; exact IsRat.zero
        · simp only [hm0, ↓reduceIte]
          exact (IsRat.apExtract hp_pos m hs.2).smul _
    exact hfin_rat p (Nat.le_refl p)
  have hdvd_num : ∀ n : Nat, (p : Int) ∣ (s_tilde n + (n : Int) * U n) := by
    intro n
    by_cases hpn : p ∣ n
    · have hs0 : s_tilde n = 0 := by simp [s_tilde, sieveList, hpn]
      have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
      have hU0 : U n = 0 := by
        simp only [U]
        rw [AbGroup.finSum_congr (g := fun _ => (0 : Int)) (fun a _ => by
          by_cases ha0 : a = 0; · simp [ha0]
          · simp [ha0, hmod0, Ne.symm ha0])]
        rw [AbGroup.finSum_zero]; rfl
      rw [hs0, hU0]; exact Int.dvd_zero _
    · have hst : s_tilde n = s n := by simp [s_tilde, sieveList, hpn]
      let a := n % p
      have ha1 : 0 < a := by have : n % p ≠ 0 := fun h => hpn (Nat.dvd_of_mod_eq_zero h); omega
      have ha2 : a < p := Nat.mod_lt n hp_pos
      have hU_val : U n = -((inv_p a : Int) * s n) := by
        simp only [U]; congr 1
        rw [AbGroup.finSum_single (k := a) ha2]
        · have ha0 : a ≠ 0 := by omega
          simp [ha0, a]
        · intro i _ hne
          by_cases hi0 : i = 0; · simp [hi0]
          · have hne' : n % p ≠ i := fun h => hne h.symm; simp [hi0, hne']
      obtain ⟨v, hv⟩ := hinv_spec a ha1 ha2
      have hdiv := Nat.div_add_mod n p
      have h1 : n * inv_p a = 1 + (n / p * inv_p a + v) * p := by
        have hmul : n * inv_p a = (p * (n / p) + a) * inv_p a := congrArg (· * inv_p a) hdiv.symm
        rw [Nat.add_mul, Nat.mul_comm a (inv_p a), hv] at hmul
        have h2 : p * (n / p) * inv_p a = n / p * inv_p a * p := by
          rw [Nat.mul_comm p (n / p), Nat.mul_assoc, Nat.mul_comm p (inv_p a), ← Nat.mul_assoc]
        rw [Nat.add_mul]; omega
      rw [hst, hU_val]
      refine ⟨-(((n / p * inv_p a + v : Nat) : Int) * s n), ?_⟩
      have h1z : (n : Int) * (inv_p a : Int) = 1 + ((n / p * inv_p a + v : Nat) : Int) * (p : Int) := by omega
      calc s n + (n : Int) * -((inv_p a : Int) * s n)
          = (1 - (n : Int) * (inv_p a : Int)) * s n := by rw [Int.sub_mul, Int.one_mul, Int.mul_neg, Int.mul_assoc]; omega
        _ = -(((n / p * inv_p a + v : Nat) : Int) * (p : Int)) * s n := by rw [h1z]; congr 1; omega
        _ = (p : Int) * -(((n / p * inv_p a + v : Nat) : Int) * s n) := by
            rw [Int.neg_mul, Int.mul_neg, Int.mul_comm ((n / p * inv_p a + v : Nat) : Int) (p : Int), Int.mul_assoc]
  let t : IntFPS := fun n => (s_tilde n + (n : Int) * U n) / (p : Int)
  have hpt : ∀ n, (p : Int) * t n = s_tilde n + (n : Int) * U n := by
    intro n; obtain ⟨q, hq⟩ := hdvd_num n
    simp only [t, hq, Int.mul_ediv_cancel_left q (by omega : (p : Int) ≠ 0)]
  have ht_rat : IsRat (ofIntFPS t) := by
    have heq : ofIntFPS t = FPS.smul (Field.inv (Field.ofNat p)) (ofIntFPS s_tilde + FPS.xDeriv (ofIntFPS U)) := by
      funext n
      show Q.ofInt (t n) = Field.inv (Field.ofNat p) * (Q.ofInt (s_tilde n) + Field.ofNat n * Q.ofInt (U n))
      rw [← Q.ofNat_eq_fieldOfNat n]
      have h1 : Q.ofInt (s_tilde n) + Q.ofNat n * Q.ofInt (U n) = Q.ofInt ((p : Int) * t n) := by
        unfold Q.ofNat; rw [← Q.ofInt_mul, ← Q.ofInt_add, hpt n]
      rw [h1, Q.ofInt_mul]
      change Q.ofInt (t n) = Field.inv (Field.ofNat p) * (Q.ofNat p * Q.ofInt (t n))
      rw [Q.ofNat_eq_fieldOfNat, ← Field.mul_assoc, Field.inv_mul hp_neQ, Field.one_mul]
    rw [heq]; exact (hs_tilde_rat.add hU_rat.xDeriv).smul _
  have ht_fermat : HasFermatProp t := by
    obtain ⟨Ns, hNs⟩ := hs.1.2
    refine ⟨p + Ns, fun q hq hgt => ?_⟩
    have hnd_p : ¬ (p ∣ q) := by
      intro hd; rcases hq.2 p hd with h1 | h2
      · have := hp.1; omega
      · omega
    have hstq : s_tilde q = s q := by simp [s_tilde, sieveList, hnd_p]
    have hq_dvd_pt : (q : Int) ∣ ((p : Int) * t q) := by
      rw [hpt q, hstq]; exact Int.dvd_add (hNs q hq (by omega)) ⟨U q, rfl⟩
    obtain ⟨u, v, huv⟩ := prime_bezout hq hp_pos (by omega)
    obtain ⟨w, hw⟩ := hq_dvd_pt
    refine ⟨(u : Int) * w - (v : Int) * t q, ?_⟩
    have h1 : (q : Int) * ((u : Int) * w - (v : Int) * t q)
            = ((u : Int) * (p : Int) - (v : Int) * (q : Int)) * t q := by
      rw [Int.mul_sub, Int.sub_mul]
      congr 1
      · calc (q : Int) * ((u : Int) * w) = (u : Int) * ((q : Int) * w) := by rw [Int.mul_left_comm]
          _ = (u : Int) * ((p : Int) * t q) := by rw [← hw]
          _ = (u : Int) * (p : Int) * t q := (Int.mul_assoc _ _ _).symm
      · rw [Int.mul_left_comm, Int.mul_assoc]
    have huv_z : (u : Int) * (p : Int) - (v : Int) * (q : Int) = 1 := by omega
    rw [huv_z, Int.one_mul] at h1; exact h1.symm
  refine ⟨t, ⟨⟨ht_rat.toIsAlg, ht_fermat⟩, ht_rat⟩, ?_⟩
  refine ⟨fun n => (n : Int) * (-U n), fun _ => 0, fun n => s n - s_tilde n,
          ⟨⟨fun n => -U n, by rw [ofIntFPS_neg]; exact hU_rat.toIsAlg.neg, fun _ => rfl⟩,
           by rw [ofIntFPS_xDeriv, ofIntFPS_neg]; exact hU_rat.neg.xDeriv⟩,
          InZPoly.zero, hP_s, fun n => ?_⟩
  dsimp only; have h := hpt n; rw [Int.mul_neg]; omega

/-! ## Section 7d: Infinite Linearly Independent Family `R_a(x) = x^2 / ((1 - (a+2)x)(1 - x))` -/

/-- `fermatBasis a` is the sequence of coefficients of `x^2 / ((1 - (a+2)x)(1 - x))`:
    `s(n) = (a + 2)^(n - 1) - 1` for `n ≥ 2`, and `0` for `n < 2`. -/
def fermatBasis (a : Nat) : IntFPS :=
  fun n => if 2 ≤ n then (((a + 2) ^ (n - 1) : Nat) : Int) - 1 else 0

theorem fermatBasis_inF_rat (a : Nat) : InF_rat (fermatBasis a) := by
  let b : Nat := a + 2
  have hrat : IsRat (ofIntFPS (fermatBasis a)) := by
    -- (1 - (b + 1) x + b x^2) * R_a(x) = (b - 1) x^2
    let B : Poly Q := ⟨fun k => if k = 0 then 1 else if k = 1 then -Q.ofNat (b + 1) else if k = 2 then Q.ofNat b else 0,
      ⟨3, fun k hk => by
        have h0 : k ≠ 0 := by omega
        have h1 : k ≠ 1 := by omega
        have h2 : k ≠ 2 := by omega
        simp [h0, h1, h2]⟩⟩
    let A : Poly Q := Poly.monom (Q.ofNat (b - 1)) 2
    refine ⟨A, B, fun h0 => by have := congrFun (congrArg Subtype.val h0) 0; exact Field.zero_ne_one this.symm, ?_⟩
    funext n
    show finSum (n + 1) (fun i => B.val i * Q.ofInt (fermatBasis a (n - i))) = if n = 2 then Q.ofNat (b - 1) else 0
    cases n with
    | zero =>
      show (0 : Q) + B.val 0 * Q.ofInt (fermatBasis a 0) = 0
      have h0 : fermatBasis a 0 = 0 := rfl
      rw [h0]; change (0 : Q) + B.val 0 * 0 = 0; rw [Field.mul_zero, Field.add_zero]
    | succ n =>
      cases n with
      | zero =>
        show (0 : Q) + B.val 0 * Q.ofInt (fermatBasis a 1) + B.val 1 * Q.ofInt (fermatBasis a 0) = 0
        have h0 : fermatBasis a 0 = 0 := rfl
        have h1 : fermatBasis a 1 = 0 := rfl
        rw [h0, h1]; change (0 : Q) + B.val 0 * 0 + B.val 1 * 0 = 0
        rw [Field.mul_zero, Field.mul_zero, Field.add_zero, Field.add_zero]
      | succ n =>
        cases n with
        | zero =>
          show (0 : Q) + B.val 0 * Q.ofInt (fermatBasis a 2) + B.val 1 * Q.ofInt (fermatBasis a 1)
               + B.val 2 * Q.ofInt (fermatBasis a 0) = Q.ofNat (b - 1)
          have h0 : fermatBasis a 0 = 0 := rfl
          have h1 : fermatBasis a 1 = 0 := rfl
          have h2 : fermatBasis a 2 = (b : Int) - 1 := by
            show (if 2 ≤ 2 then (((b) ^ (2 - 1) : Nat) : Int) - 1 else 0) = (b : Int) - 1
            simp [Nat.pow_one]
          have hB0 : B.val 0 = 1 := rfl
          rw [h0, h1, h2, hB0]
          change (0 : Q) + 1 * Q.ofInt ((b : Int) - 1) + B.val 1 * 0 + B.val 2 * 0 = Q.ofNat (b - 1)
          rw [Field.one_mul, Field.mul_zero, Field.mul_zero, Field.zero_add, Field.add_zero, Field.add_zero]
          unfold Q.ofNat; congr 1; omega
        | succ n =>
          have hne2 : n + 3 ≠ 2 := by omega
          rw [ite_eq_right hne2]
          have hsum3 : ∀ m, 3 ≤ m → finSum m (fun i => B.val i * Q.ofInt (fermatBasis a (n + 3 - i)))
              = B.val 0 * Q.ofInt (fermatBasis a (n + 3))
                + B.val 1 * Q.ofInt (fermatBasis a (n + 2))
                + B.val 2 * Q.ofInt (fermatBasis a (n + 1)) := by
            intro m; induction m with
            | zero => intro h; omega
            | succ m ihm =>
              intro hm
              by_cases hm3 : m = 2
              · subst hm3; simp [finSum, AbGroup.zero_add]
              · show finSum m _ + B.val m * Q.ofInt (fermatBasis a (n + 3 - m)) = _
                have hBm : B.val m = 0 := by
                  have h0 : m ≠ 0 := by omega
                  have h1 : m ≠ 1 := by omega
                  have h2 : m ≠ 2 := by omega
                  simp [B, h0, h1, h2]
                rw [hBm, Field.zero_mul, Field.add_zero]
                exact ihm (by omega)
          rw [hsum3 (n + 4) (by omega)]
          have hB0 : B.val 0 = 1 := rfl
          have hB1 : B.val 1 = -Q.ofNat (b + 1) := rfl
          have hB2 : B.val 2 = Q.ofNat b := rfl
          rw [hB0, hB1, hB2, Field.one_mul]
          have hrec_int : fermatBasis a (n + 3) + (-(b + 1 : Int)) * fermatBasis a (n + 2) + (b : Int) * fermatBasis a (n + 1) = 0 := by
            by_cases hn0 : n = 0
            · subst hn0
              have h1 : fermatBasis a 1 = 0 := rfl
              have h2 : fermatBasis a 2 = (b : Int) - 1 := by
                show (if 2 ≤ 2 then ((b ^ (2 - 1) : Nat) : Int) - 1 else 0) = (b : Int) - 1; simp [Nat.pow_one]
              have h3 : fermatBasis a 3 = ((b ^ 2 : Nat) : Int) - 1 := rfl
              rw [h1, h2, h3]
              have hb2 : b ^ 2 = b * b := by rw [Nat.pow_succ, Nat.pow_one]
              rw [hb2]; grind
            · have hge1 : 2 ≤ n + 1 := by omega
              have hge2 : 2 ≤ n + 2 := by omega
              have hge3 : 2 ≤ n + 3 := by omega
              simp only [fermatBasis, hge1, hge2, hge3, ↓reduceIte]
              have e3 : n + 3 - 1 = (n + 1 - 1) + 2 := by omega
              have e2 : n + 2 - 1 = (n + 1 - 1) + 1 := by omega
              rw [e3, e2, Nat.pow_succ, Nat.pow_succ]
              grind
          have hQ_eq : Q.ofInt (fermatBasis a (n + 3))
                     + (-Q.ofNat (b + 1)) * Q.ofInt (fermatBasis a (n + 2))
                     + Q.ofNat b * Q.ofInt (fermatBasis a (n + 1))
                     = Q.ofInt (fermatBasis a (n + 3) + (-(b + 1 : Int)) * fermatBasis a (n + 2) + (b : Int) * fermatBasis a (n + 1)) := by
            unfold Q.ofNat
            rw [Q.ofInt_add, Q.ofInt_add, Q.ofInt_mul, Q.ofInt_mul, Q.ofInt_neg]
            rfl
          rw [hQ_eq, hrec_int]; rfl
  refine ⟨⟨hrat.toIsAlg, ?_⟩, hrat⟩
  refine ⟨b, fun p hp hgt => ?_⟩
  have hp2 : 2 ≤ p := hp.1
  have hnd : ¬ (p ∣ b) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  simp only [fermatBasis, hp2, ↓reduceIte]
  exact fermat_little_int hp hnd

/-- Infinite `Z`-linear independence of `{fermatBasis a : a ∈ N}` modulo `D + Z[x] + P`! -/
theorem fermatBasis_lin_indep (K : Nat) (c : Nat → Int)
    (hsub : InSubAlg (fun n => finSum K (fun i => c i * fermatBasis i n))) :
    ∀ i, i < K → c i = 0 := by
  let s : IntFPS := fun n => finSum K (fun i => c i * fermatBasis i n)
  obtain ⟨d, f, pser, ⟨U, _, hdU⟩, ⟨df, hdf⟩, ⟨k, Up, M, hM, hpser⟩, hsum⟩ := hsub
  -- Let L = ∏_{j < k} M j ≥ 1. For every n ≥ df with Nat.Coprime n L, (n : Int) ∣ s n!
  let L : Nat := Nat.rec 1 (fun j ih => M j * ih) k
  have hL_pos : 0 < L := by
    have : ∀ m, m ≤ k → 0 < Nat.rec 1 (fun j ih => M j * ih) m := by
      intro m; induction m with
      | zero => intro _; exact Nat.zero_lt_one
      | succ m ih => intro hm; exact Nat.mul_pos (by have := (hM m (by omega)).1; omega) (ih (by omega))
    exact this k (Nat.le_refl k)
  have hM_dvd_L : ∀ j, j < k → M j ∣ L := by
    have : ∀ m, m ≤ k → ∀ j, j < m → M j ∣ Nat.rec 1 (fun t ih => M t * ih) m := by
      intro m; induction m with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro hm j hj
        by_cases hjm : j < m
        · exact Nat.dvd_trans (ih (by omega) j hjm) (Nat.dvd_mul_left _ (M m))
        · have hjeq : j = m := by omega
          subst hjeq
          exact Nat.dvd_mul_right (M j) _
    exact this k (Nat.le_refl k)
  have hdvd_s : ∀ n : Nat, df ≤ n → Nat.Coprime n L → (n : Int) ∣ s n := by
    intro n hn hcop
    have hfn : f n = 0 := hdf n hn
    have hpn : pser n = 0 := by
      rw [hpser n]
      rw [AbGroup.finSum_congr (g := fun _ => (0 : Int)) (fun j hj => by
        have hnd : ¬ (M j ∣ n) := by
          intro hMn
          have h1 : M j ∣ Nat.gcd n L := Nat.dvd_gcd hMn (hM_dvd_L j hj)
          rw [hcop] at h1
          have := Nat.le_of_dvd Nat.zero_lt_one h1
          have := (hM j hj).1; omega
        exact ite_eq_right hnd)]
      exact AbGroup.finSum_zero k
    have h := hsum n; dsimp only at h; rw [hdU n, hfn, hpn] at h
    exact ⟨U n, by change finSum K (fun i => c i * fermatBasis i n) = (n : Int) * U n; omega⟩
  -- Key step: for ANY r ≥ 2 with Nat.Coprime r L, s r = 0!
  have hs_zero : ∀ r : Nat, 2 ≤ r → Nat.Coprime r L → s r = 0 := by
    intro r hr hcop_r
    -- For every prime p > max(L, K + 2, df), p ∣ s (p * r) and p ∣ (s (p * r) - s r), hence p ∣ s r!
    have hdvd_all : ∀ p : Nat, IsPrime p → L + K + 2 + df < p → (p : Int) ∣ s r := by
      intro p hp hpgt
      have hcop_p : Nat.Coprime p L := by
        unfold Nat.Coprime
        rcases hp.2 _ (Nat.gcd_dvd_left p L) with h | h
        · exact h
        · exfalso; have hdL : p ∣ L := by rw [← h]; exact Nat.gcd_dvd_right p L
          have := Nat.le_of_dvd hL_pos hdL; omega
      have hcop_pr : Nat.Coprime (p * r) L := hcop_p.mul_left hcop_r
      have hpr_ge : df ≤ p * r := by
        calc df ≤ p := by omega
          _ = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * r := Nat.mul_le_mul_left p (by omega)
      have hp_dvd_spr : (p : Int) ∣ s (p * r) :=
        Int.dvd_trans ⟨(r : Int), by rw [Int.natCast_mul]⟩ (hdvd_s (p * r) hpr_ge hcop_pr)
      -- Show (p : Int) ∣ (s (p * r) - s r) via Fermat's Little Theorem: (i+2)^{p*r - 1} ≡ (i+2)^{r - 1} (mod p)!
      have hdiff_dvd : (p : Int) ∣ (s (p * r) - s r) := by
        have hsub : s (p * r) - s r = finSum K (fun i => c i * (fermatBasis i (p * r) - fermatBasis i r)) := by
          simp only [s, AbGroup.sub_eq, ← AbGroup.finSum_neg, ← AbGroup.finSum_add]
          apply AbGroup.finSum_congr; intro i _; rw [Int.mul_add, Int.mul_neg]
        rw [hsub]
        have hgen : ∀ m, m ≤ K → (p : Int) ∣ finSum m (fun i => c i * (fermatBasis i (p * r) - fermatBasis i r)) := by
          intro m; induction m with
          | zero => intro _; exact Int.dvd_zero _
          | succ m ihm =>
            intro hm
            apply Int.dvd_add (ihm (by omega))
            apply Int.dvd_mul_of_dvd_right
            have hpr2 : 2 ≤ p * r := by
              have hp2 : 2 ≤ p := hp.1
              calc 2 ≤ p := hp2
                _ = p * 1 := (Nat.mul_one p).symm
                _ ≤ p * r := Nat.mul_le_mul_left p (by omega)
            simp only [fermatBasis, hpr2, hr, ↓reduceIte]
            let b : Nat := m + 2
            have hb_lt : b < p := by omega
            have hnd_b : ¬ (p ∣ b) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
            -- b^{p*r - 1} - b^{r - 1} = b^{r - 1} * (b^{(p - 1) * r} - 1), and p ∣ (b^{p-1} - 1) ∣ (b^{(p-1)*r} - 1)!
            have hexp : p * r - 1 = (r - 1) + (p - 1) * r := by
              have h1 : p * r = (p - 1) * r + r := by
                have : p = (p - 1) + 1 := by have := hp.1; omega
                conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
              omega
            have hflt : (p : Int) ∣ (((b ^ (p - 1) : Nat) : Int) - 1) := fermat_little_int hp hnd_b
            have hpow_dvd : ∀ t : Nat, (p : Int) ∣ (((b ^ ((p - 1) * t) : Nat) : Int) - 1) := by
              intro t; induction t with
              | zero => simp [Int.dvd_zero]
              | succ t iht =>
                rw [Nat.mul_succ, Nat.pow_add]
                have hsplit : (((b ^ ((p - 1) * t) * b ^ (p - 1) : Nat) : Int) - 1)
                    = ((b ^ ((p - 1) * t) : Nat) : Int) * (((b ^ (p - 1) : Nat) : Int) - 1)
                      + (((b ^ ((p - 1) * t) : Nat) : Int) - 1) := by
                  rw [Int.natCast_mul]; grind
                rw [hsplit]
                exact Int.dvd_add (Int.dvd_mul_of_dvd_right hflt) iht
            have hfac : ((((b ^ (p * r - 1) : Nat) : Int) - 1) - (((b ^ (r - 1) : Nat) : Int) - 1))
                = ((b ^ (r - 1) : Nat) : Int) * (((b ^ ((p - 1) * r) : Nat) : Int) - 1) := by
              rw [hexp, Nat.pow_add, Int.natCast_mul]; grind
            rw [hfac]
            exact Int.dvd_mul_of_dvd_right (hpow_dvd r)
        exact hgen K (Nat.le_refl K)
      have hsr : s r = s (p * r) - (s (p * r) - s r) := by omega
      rw [hsr]
      exact Int.dvd_sub hp_dvd_spr hdiff_dvd
    -- Since s r is divisible by every prime p > L + K + 2 + df, s r = 0!
    exact Classical.byContradiction fun hne => by
      obtain ⟨p, hp, hpgt⟩ := exists_prime_gt (L + K + 2 + df + (s r).natAbs)
      have hd := hdvd_all p hp (by omega)
      have hd_nat : p ∣ (s r).natAbs := by
        obtain ⟨q, hq⟩ := hd
        refine ⟨q.natAbs, ?_⟩
        have h1 : (s r).natAbs = ((p : Int) * q).natAbs := congrArg Int.natAbs hq
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
      have hpos : 0 < (s r).natAbs := Int.natAbs_pos.mpr hne
      have hle := Nat.le_of_dvd hpos hd_nat
      omega
  -- Now s (1 + m * L) = 0 for all m ≥ 1 (since 1 + m * L ≥ 2 and Nat.Coprime (1 + m * L) L)!
  have hvan : ∀ m : Nat, 1 ≤ m → finSum K (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1)) = 0 := by
    intro m hm
    have hr2 : 2 ≤ 1 + m * L := by have : 1 ≤ m * L := Nat.mul_pos hm hL_pos; omega
    have hcop : Nat.Coprime (1 + m * L) L := by
      unfold Nat.Coprime
      have h1 : Nat.gcd (1 + m * L) L ∣ (1 + m * L) := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (1 + m * L) L ∣ (m * L) := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left L m)
      have h3 : Nat.gcd (1 + m * L) L ∣ 1 := (Nat.dvd_add_left h2).mp h1
      exact Nat.eq_one_of_dvd_one h3
    have h0 := hs_zero (1 + m * L) hr2 hcop
    simp only [s, fermatBasis, hr2, ↓reduceIte] at h0
    have hsub : 1 + m * L - 1 = m * L := by omega
    rw [hsub] at h0
    exact h0
  -- By induction on K, growth dominance forces c i = 0 for all i < K!
  suffices ∀ t, (∀ m : Nat, 1 ≤ m → finSum t (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1)) = 0) →
      ∀ i, i < t → c i = 0 from this K hvan
  intro t; induction t with
  | zero => intro _ _ h; omega
  | succ t iht =>
    intro hvan'
    -- First show c t = 0 by taking m large enough that (t+2)^{m*L} dominates the lower terms!
    have hct0 : c t = 0 := by
      exact Classical.byContradiction fun hne => by
        -- Sum of |c i| for i ≤ t
        let M_c : Nat := finSum (t + 1) (fun i => (c i).natAbs)
        -- For every m ≥ 1:
        -- |c t| * ((t+2)^{m*L} - 1) = |finSum t (fun i => c i * ((i+2)^{m*L} - 1))| ≤ M_c * (t+1)^{m*L}
        have hbound : ∀ m, 1 ≤ m →
            ((t + 2) ^ (m * L) - 1) ≤ M_c * (t + 1) ^ (m * L) := by
          intro m hm
          have h0 := hvan' m hm
          have hsplit : c t * ((((t + 2) ^ (m * L) : Nat) : Int) - 1)
              = -(finSum t (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1))) := by
            show _ = _
            have : finSum t (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1))
                 + c t * ((((t + 2) ^ (m * L) : Nat) : Int) - 1) = 0 := h0
            omega
          -- Bound natAbs of finSum t by finSum t |c i| * (t+1)^{m*L}
          have htri : ∀ r, r ≤ t →
              (finSum r (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1))).natAbs
              ≤ finSum r (fun i => (c i).natAbs) * (t + 1) ^ (m * L) := by
            intro r; induction r with
            | zero => intro _; simp [finSum]
            | succ r ihr =>
              intro hr
              have h1 := ihr (by omega)
              have hterm : (c r * ((((r + 2) ^ (m * L) : Nat) : Int) - 1)).natAbs
                  ≤ (c r).natAbs * (t + 1) ^ (m * L) := by
                rw [Int.natAbs_mul]
                apply Nat.mul_le_mul_left
                have hpow : (r + 2) ^ (m * L) ≤ (t + 1) ^ (m * L) := Nat.pow_le_pow_left (by omega) _
                have hge1 : 1 ≤ (r + 2) ^ (m * L) := Nat.one_le_pow _ _ (by omega)
                omega
              have hadd_abs : ∀ x y : Int, (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le
              let sum_r : Int := finSum r (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1))
              calc (sum_r + c r * ((((r + 2) ^ (m * L) : Nat) : Int) - 1)).natAbs
                  ≤ sum_r.natAbs + (c r * ((((r + 2) ^ (m * L) : Nat) : Int) - 1)).natAbs := hadd_abs _ _
                _ ≤ finSum r (fun i => (c i).natAbs) * (t + 1) ^ (m * L) + (c r).natAbs * (t + 1) ^ (m * L) :=
                    Nat.add_le_add h1 hterm
                _ = (finSum r (fun i => (c i).natAbs) + (c r).natAbs) * (t + 1) ^ (m * L) := (Nat.add_mul _ _ _).symm
          have hge1 : 1 ≤ (t + 2) ^ (m * L) := Nat.one_le_pow _ _ (by omega)
          have hct_pos : 1 ≤ (c t).natAbs := Int.natAbs_pos.mpr hne
          have hLHS : (t + 2) ^ (m * L) - 1 ≤ (c t * ((((t + 2) ^ (m * L) : Nat) : Int) - 1)).natAbs := by
            rw [Int.natAbs_mul]
            have habs : ((((t + 2) ^ (m * L) : Nat) : Int) - 1).natAbs = (t + 2) ^ (m * L) - 1 := by omega
            rw [habs]
            calc (t + 2) ^ (m * L) - 1 = 1 * ((t + 2) ^ (m * L) - 1) := (Nat.one_mul _).symm
              _ ≤ (c t).natAbs * ((t + 2) ^ (m * L) - 1) := Nat.mul_le_mul_right _ hct_pos
          have hMc_le : finSum t (fun i => (c i).natAbs) ≤ M_c := by
            show finSum t (fun i => (c i).natAbs) ≤ finSum t (fun i => (c i).natAbs) + (c t).natAbs
            omega
          calc (t + 2) ^ (m * L) - 1
              ≤ (c t * ((((t + 2) ^ (m * L) : Nat) : Int) - 1)).natAbs := hLHS
            _ = (finSum t (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1))).natAbs := by
                rw [hsplit, Int.natAbs_neg]
            _ ≤ finSum t (fun i => (c i).natAbs) * (t + 1) ^ (m * L) := htri t (Nat.le_refl t)
            _ ≤ M_c * (t + 1) ^ (m * L) := Nat.mul_le_mul_right _ hMc_le
        -- Now use Bernoulli's inequality: (t+2)^n ≥ (t+1)^n + n * (t+1)^{n-1} (for n ≥ 1)!
        -- Wait: ((t+2)/(t+1))^n = (1 + 1/(t+1))^n ≥ 1 + n/(t+1), i.e. (t+1) * (t+2)^n ≥ (t+1+n) * (t+1)^n!
        have hbern : ∀ n : Nat, (t + 1) * (t + 2) ^ n ≥ (t + 1 + n) * (t + 1) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
            rw [Nat.pow_succ, Nat.pow_succ]
            have h1 : (t + 1) * ((t + 2) ^ n * (t + 2)) = ((t + 1) * (t + 2) ^ n) * (t + 2) := by
              rw [Nat.mul_assoc]
            rw [h1]
            have h2 : ((t + 1) * (t + 2) ^ n) * (t + 2) ≥ ((t + 1 + n) * (t + 1) ^ n) * (t + 2) :=
              Nat.mul_le_mul_right (t + 2) ihn
            have h3 : (t + 1 + (n + 1)) * (t + 1) ≤ (t + 1 + n) * (t + 2) := by grind
            calc (t + 1 + (n + 1)) * ((t + 1) ^ n * (t + 1))
                = (t + 1 + (n + 1)) * (t + 1) * (t + 1) ^ n := by rw [Nat.mul_assoc, Nat.mul_comm (t + 1)]
              _ ≤ (t + 1 + n) * (t + 2) * (t + 1) ^ n := Nat.mul_le_mul_right _ h3
              _ = ((t + 1 + n) * (t + 1) ^ n) * (t + 2) := by rw [Nat.mul_right_comm]
              _ ≤ ((t + 1) * (t + 2) ^ n) * (t + 2) := h2
        let m0 := (M_c + 2) * (t + 1) + 1
        have hm0 : 1 ≤ m0 := by omega
        have hb := hbound m0 hm0
        have hbn := hbern (m0 * L)
        have hpow_pos : 1 ≤ (t + 1) ^ (m0 * L) := Nat.one_le_pow _ _ (by omega)
        have hml_ge : m0 ≤ m0 * L := Nat.le_mul_of_pos_right m0 hL_pos
        have hle1 : (t + 2) ^ (m0 * L) ≤ M_c * (t + 1) ^ (m0 * L) + 1 := by omega
        have hle2 : (t + 1) * (t + 2) ^ (m0 * L) ≤ (t + 1) * (M_c * (t + 1) ^ (m0 * L) + 1) :=
          Nat.mul_le_mul_left (t + 1) hle1
        have hlt : (t + 1) * (M_c * (t + 1) ^ (m0 * L) + 1) < (t + 1 + m0 * L) * (t + 1) ^ (m0 * L) := by
          have hcoef : (t + 1) * M_c + (t + 1) < t + 1 + m0 * L := by
            have : (M_c + 2) * (t + 1) < m0 * L := by omega
            grind
          have ht1_le : t + 1 ≤ (t + 1) * (t + 1) ^ (m0 * L) := by
            calc t + 1 = (t + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (t + 1) * (t + 1) ^ (m0 * L) := Nat.mul_le_mul_left _ hpow_pos
          calc (t + 1) * (M_c * (t + 1) ^ (m0 * L) + 1)
              = (t + 1) * M_c * (t + 1) ^ (m0 * L) + (t + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
            _ ≤ (t + 1) * M_c * (t + 1) ^ (m0 * L) + (t + 1) * (t + 1) ^ (m0 * L) := Nat.add_le_add_left ht1_le _
            _ = ((t + 1) * M_c + (t + 1)) * (t + 1) ^ (m0 * L) := (Nat.add_mul _ _ _).symm
            _ < (t + 1 + m0 * L) * (t + 1) ^ (m0 * L) := Nat.mul_lt_mul_of_pos_right hcoef hpow_pos
        omega
    -- Now reduce to t!
    have hvan_t : ∀ m, 1 ≤ m → finSum t (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1)) = 0 := by
      intro m hm
      have h0 := hvan' m hm
      show finSum t _ = 0
      have : finSum t (fun i => c i * ((((i + 2) ^ (m * L) : Nat) : Int) - 1))
           + c t * ((((t + 2) ^ (m * L) : Nat) : Int) - 1) = 0 := h0
      rw [hct0, Int.zero_mul, Int.add_zero] at this
      exact this
    intro i hi
    by_cases hit : i < t
    · exact iht hvan_t i hit
    · have : i = t := by omega
      rw [this]; exact hct0

/-! ## Section 8a: Quotient Groups `AlgQuot`, `P_empty`, `A_empty`, and Countability -/

abbrev F_alg : Type := { s : IntFPS // InF_alg s }
abbrev F_rat : Type := { s : IntFPS // InF_rat s }

def AlgRel (a b : F_alg) : Prop := InSubAlg (fun n => a.val n - b.val n)
def RatRel (a b : F_rat) : Prop := InSubRat (fun n => a.val n - b.val n)
def ARatRel (a b : F_rat) : Prop := InSubA_rat (fun n => a.val n - b.val n)

instance algSetoid : Setoid F_alg where
  r := AlgRel
  iseqv :=
    ⟨fun a => by
      have : (fun n => a.val n - a.val n) = fun _ => 0 := funext fun n => Int.sub_self _
      show InSubAlg _; rw [this]; exact InSubAlg.zero,
     fun {a b} h => by
      have : (fun n => b.val n - a.val n) = fun n => -(a.val n - b.val n) := funext fun n => by omega
      show InSubAlg _; rw [this]; exact h.neg,
     fun {a b c} h1 h2 => by
      have : (fun n => a.val n - c.val n) = fun n => (a.val n - b.val n) + (b.val n - c.val n) := funext fun n => by omega
      show InSubAlg _; rw [this]; exact h1.add h2⟩

instance ratSetoid : Setoid F_rat where
  r := RatRel
  iseqv :=
    ⟨fun a => by
      have : (fun n => a.val n - a.val n) = fun _ => 0 := funext fun n => Int.sub_self _
      show InSubRat _; rw [this]; exact InSubRat.zero,
     fun {a b} h => by
      have : (fun n => b.val n - a.val n) = fun n => -(a.val n - b.val n) := funext fun n => by omega
      show InSubRat _; rw [this]; exact h.neg,
     fun {a b c} h1 h2 => by
      have : (fun n => a.val n - c.val n) = fun n => (a.val n - b.val n) + (b.val n - c.val n) := funext fun n => by omega
      show InSubRat _; rw [this]; exact h1.add h2⟩

instance aRatSetoid : Setoid F_rat where
  r := ARatRel
  iseqv :=
    ⟨fun a => by
      have : (fun n => a.val n - a.val n) = fun _ => 0 := funext fun n => Int.sub_self _
      show InSubA_rat _; rw [this]; exact InSubA_rat.zero,
     fun {a b} h => by
      have : (fun n => b.val n - a.val n) = fun n => -(a.val n - b.val n) := funext fun n => by omega
      show InSubA_rat _; rw [this]; exact h.neg,
     fun {a b c} h1 h2 => by
      have : (fun n => a.val n - c.val n) = fun n => (a.val n - b.val n) + (b.val n - c.val n) := funext fun n => by omega
      show InSubA_rat _; rw [this]; exact h1.add h2⟩

/-- The first quotient group of Problem 2 (`arXiv:1609.09842`):
    `\mathscr{F} / (D + \mathbb{Z}[x] + P)`. -/
def AlgQuot : Type := Quotient algSetoid

/-- The named quotient group `\mathfrak{P}_\varnothing` of Problem 2 (`arXiv:1609.09842`):
    `\mathscr{F}_\varnothing / (D_\varnothing + \mathbb{Z}[x] + P_\varnothing)`. -/
def P_empty : Type := Quotient ratSetoid

/-- The quotient group `\mathfrak{A}_\varnothing` of Problem 2 (`arXiv:1609.09842`):
    `\mathscr{F}_\varnothing / (D_\varnothing + \mathbb{Z}[x])`. -/
def A_empty : Type := Quotient aRatSetoid

def F_alg.zero : F_alg := ⟨fun _ => 0, InF_alg.zero⟩
def F_alg.add (a b : F_alg) : F_alg := ⟨fun n => a.val n + b.val n, a.property.add b.property⟩
def F_alg.neg (a : F_alg) : F_alg := ⟨fun n => -a.val n, a.property.neg⟩

def F_rat.zero : F_rat := ⟨fun _ => 0, InF_rat.zero⟩
def F_rat.add (a b : F_rat) : F_rat := ⟨fun n => a.val n + b.val n, a.property.add b.property⟩
def F_rat.neg (a : F_rat) : F_rat := ⟨fun n => -a.val n, a.property.neg⟩

instance : AbGroup AlgQuot where
  zero := Quotient.mk algSetoid F_alg.zero
  add := Quotient.lift₂ (fun a b => Quotient.mk algSetoid (F_alg.add a b)) (fun a1 b1 a2 b2 h1 h2 => by
    apply Quotient.sound; show InSubAlg (fun n => (a1.val n + b1.val n) - (a2.val n + b2.val n))
    have : (fun n => (a1.val n + b1.val n) - (a2.val n + b2.val n))
         = fun n => (a1.val n - a2.val n) + (b1.val n - b2.val n) := funext fun n => by omega
    rw [this]; exact h1.add h2)
  neg := Quotient.lift (fun a => Quotient.mk algSetoid (F_alg.neg a)) (fun a b h => by
    apply Quotient.sound; show InSubAlg (fun n => (-a.val n) - (-b.val n))
    have : (fun n => (-a.val n) - (-b.val n)) = fun n => -(a.val n - b.val n) := funext fun n => by omega
    rw [this]; exact h.neg)
  sub a b := Quotient.lift₂ (fun x y => Quotient.mk algSetoid (F_alg.add x (F_alg.neg y))) (fun a1 b1 a2 b2 h1 h2 => by
    apply Quotient.sound; show InSubAlg (fun n => (a1.val n + -b1.val n) - (a2.val n + -b2.val n))
    have : (fun n => (a1.val n + -b1.val n) - (a2.val n + -b2.val n))
         = fun n => (a1.val n - a2.val n) + -(b1.val n - b2.val n) := funext fun n => by omega
    rw [this]; exact h1.add h2.neg) a b
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext n; exact Int.add_comm _ _
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext n; exact Int.add_assoc _ _ _
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext n; exact Int.zero_add _
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext n; exact Int.add_right_neg _
  sub_eq a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y => rfl

instance : AbGroup P_empty where
  zero := Quotient.mk ratSetoid F_rat.zero
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (F_rat.add a b)) (fun a1 b1 a2 b2 h1 h2 => by
    apply Quotient.sound; show InSubRat (fun n => (a1.val n + b1.val n) - (a2.val n + b2.val n))
    have : (fun n => (a1.val n + b1.val n) - (a2.val n + b2.val n))
         = fun n => (a1.val n - a2.val n) + (b1.val n - b2.val n) := funext fun n => by omega
    rw [this]; exact h1.add h2)
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (F_rat.neg a)) (fun a b h => by
    apply Quotient.sound; show InSubRat (fun n => (-a.val n) - (-b.val n))
    have : (fun n => (-a.val n) - (-b.val n)) = fun n => -(a.val n - b.val n) := funext fun n => by omega
    rw [this]; exact h.neg)
  sub a b := Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (F_rat.add x (F_rat.neg y))) (fun a1 b1 a2 b2 h1 h2 => by
    apply Quotient.sound; show InSubRat (fun n => (a1.val n + -b1.val n) - (a2.val n + -b2.val n))
    have : (fun n => (a1.val n + -b1.val n) - (a2.val n + -b2.val n))
         = fun n => (a1.val n - a2.val n) + -(b1.val n - b2.val n) := funext fun n => by omega
    rw [this]; exact h1.add h2.neg) a b
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext n; exact Int.add_comm _ _
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext n; exact Int.add_assoc _ _ _
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext n; exact Int.zero_add _
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext n; exact Int.add_right_neg _
  sub_eq a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y => rfl

instance : AbGroup A_empty where
  zero := Quotient.mk aRatSetoid F_rat.zero
  add := Quotient.lift₂ (fun a b => Quotient.mk aRatSetoid (F_rat.add a b)) (fun a1 b1 a2 b2 h1 h2 => by
    apply Quotient.sound; show InSubA_rat (fun n => (a1.val n + b1.val n) - (a2.val n + b2.val n))
    have : (fun n => (a1.val n + b1.val n) - (a2.val n + b2.val n))
         = fun n => (a1.val n - a2.val n) + (b1.val n - b2.val n) := funext fun n => by omega
    rw [this]; exact h1.add h2)
  neg := Quotient.lift (fun a => Quotient.mk aRatSetoid (F_rat.neg a)) (fun a b h => by
    apply Quotient.sound; show InSubA_rat (fun n => (-a.val n) - (-b.val n))
    have : (fun n => (-a.val n) - (-b.val n)) = fun n => -(a.val n - b.val n) := funext fun n => by omega
    rw [this]; exact h.neg)
  sub a b := Quotient.lift₂ (fun x y => Quotient.mk aRatSetoid (F_rat.add x (F_rat.neg y))) (fun a1 b1 a2 b2 h1 h2 => by
    apply Quotient.sound; show InSubA_rat (fun n => (a1.val n + -b1.val n) - (a2.val n + -b2.val n))
    have : (fun n => (a1.val n + -b1.val n) - (a2.val n + -b2.val n))
         = fun n => (a1.val n - a2.val n) + -(b1.val n - b2.val n) := funext fun n => by omega
    rw [this]; exact h1.add h2.neg) a b
  add_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply congrArg (Quotient.mk aRatSetoid); apply Subtype.ext; funext n; exact Int.add_comm _ _
  add_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    apply congrArg (Quotient.mk aRatSetoid); apply Subtype.ext; funext n; exact Int.add_assoc _ _ _
  zero_add a := by
    induction a using Quotient.ind with | _ x =>
    apply congrArg (Quotient.mk aRatSetoid); apply Subtype.ext; funext n; exact Int.zero_add _
  add_neg a := by
    induction a using Quotient.ind with | _ x =>
    apply congrArg (Quotient.mk aRatSetoid); apply Subtype.ext; funext n; exact Int.add_right_neg _
  sub_eq a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y => rfl

/-! ### Countability of `Q`, `Poly Q`, `IsAlg`, `AlgQuot`, and `P_empty` -/

def Countable (α : Type) : Prop :=
  ∃ f : Nat → Option α, ∀ x : α, ∃ n : Nat, f n = some x

def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

def unpairAux (k n : Nat) : Nat × Nat :=
  if n ≤ k then (k - n, n) else unpairAux (k + 1) (n - (k + 1))

theorem pairNat_surj (a b : Nat) : ∃ n : Nat, unpairAux 0 n = (a, b) := by
  -- Prove by induction on k = a + b: unpairAux 0 ((k*(k+1))/2 + b) = (k - b, b) for b ≤ k
  have hstep : ∀ k m, unpairAux 0 (k * (k + 1) / 2 + m) = unpairAux k m := by
    intro k; induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h1 : (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 := by grind
        rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      rw [htri, Nat.add_assoc, ih]
      conv => lhs; unfold unpairAux
      have hgt : ¬ (k + 1 + m ≤ k) := by omega
      rw [ite_eq_right hgt]
      have hsub : k + 1 + m - (k + 1) = m := by omega
      rw [hsub]
  refine ⟨(a + b) * (a + b + 1) / 2 + b, ?_⟩
  rw [hstep (a + b) b]
  unfold unpairAux
  have hle : b ≤ a + b := by omega
  rw [ite_eq_left hle]
  have hsub : a + b - b = a := by omega
  rw [hsub]

theorem countable_nat : Countable Nat := ⟨fun n => some n, fun n => ⟨n, rfl⟩⟩

theorem countable_prod {α β : Type} (hα : Countable α) (hβ : Countable β) :
    Countable (α × β) := by
  obtain ⟨fa, hfa⟩ := hα
  obtain ⟨fb, hfb⟩ := hβ
  refine ⟨fun n => match unpairAux 0 n with
    | (i, j) => match fa i, fb j with
      | some a, some b => some (a, b)
      | _, _ => none, ?_⟩
  rintro ⟨a, b⟩
  obtain ⟨i, hi⟩ := hfa a
  obtain ⟨j, hj⟩ := hfb b
  obtain ⟨n, hn⟩ := pairNat_surj i j
  refine ⟨n, ?_⟩
  dsimp only
  rw [hn, hi, hj]

theorem countable_surj {α β : Type} (hα : Countable α) (g : α → β) (hg : ∀ b, ∃ a, g a = b) :
    Countable β := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨fun n => (f n).map g, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := hg b
  obtain ⟨n, hn⟩ := hf a
  exact ⟨n, by dsimp only; rw [hn]; rfl⟩

theorem countable_sub {α : Type} {P : α → Prop} (hα : Countable α) :
    Countable { x : α // P x } := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨fun n => match f n with
    | none => none
    | some a => @dite _ (P a) (Classical.propDecidable _) (fun hp => some ⟨a, hp⟩) (fun _ => none), ?_⟩
  rintro ⟨a, hp⟩
  obtain ⟨n, hn⟩ := hf a
  refine ⟨n, ?_⟩
  dsimp only
  rw [hn]; dsimp only; rw [dite_eq_left hp]

theorem countable_int : Countable Int := by
  apply countable_surj (countable_prod countable_nat countable_nat) (fun ab => (ab.1 : Int) - (ab.2 : Int))
  intro z
  cases z with
  | ofNat k => exact ⟨(k, 0), by simp⟩
  | negSucc k => exact ⟨(0, k + 1), by show ((0 : Nat) : Int) - ((k + 1 : Nat) : Int) = Int.negSucc k; omega⟩

theorem countable_Q : Countable Q := by
  apply countable_surj (countable_prod countable_int countable_nat) (fun nd => Q.mk nd.1 nd.2)
  intro q
  induction q using Quotient.ind with | _ x =>
  exact ⟨(x.num, x.denPred), rfl⟩

def decList {α : Type} (f : Nat → Option α) : Nat → Nat → Option (List α)
  | 0, _ => some []
  | k + 1, code =>
    match unpairAux 0 code with
    | (headCode, tailCode) =>
      match f headCode, decList f k tailCode with
      | some a, some rest => some (a :: rest)
      | _, _ => none

theorem countable_list {α : Type} (hα : Countable α) : Countable (List α) := by
  obtain ⟨f, hf⟩ := hα
  have hdec : ∀ l : List α, ∃ code : Nat, decList f l.length code = some l := by
    intro l; induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a rest ih =>
      obtain ⟨i, hi⟩ := hf a
      obtain ⟨tc, htc⟩ := ih
      obtain ⟨code, hcode⟩ := pairNat_surj i tc
      refine ⟨code, ?_⟩
      show decList f (rest.length + 1) code = some (a :: rest)
      unfold decList
      rw [hcode]; dsimp only; rw [hi, htc]
  refine ⟨fun n => match unpairAux 0 n with | (len, code) => decList f len code, fun l => ?_⟩
  obtain ⟨code, hcode⟩ := hdec l
  obtain ⟨n, hn⟩ := pairNat_surj l.length code
  exact ⟨n, by dsimp only; rw [hn]; dsimp only; exact hcode⟩

theorem countable_polyQ : Countable (Poly Q) := by
  let ofList : List Q → Poly Q := fun l =>
    ⟨fun k => l.getD k 0, ⟨l.length, fun k hk => by
      simp only [List.getD]
      have hnone : l[k]? = none := List.getElem?_eq_none hk
      rw [hnone]; rfl⟩⟩
  apply countable_surj (countable_list countable_Q) ofList
  intro p
  obtain ⟨B, hB⟩ := p.property
  let l : List Q := (List.range B).map (fun i => p.val i)
  refine ⟨l, Poly.ext (funext fun k => ?_)⟩
  show l.getD k 0 = p.val k
  simp only [List.getD]
  have hllen : l.length = B := by dsimp only [l]; rw [List.length_map, List.length_range]
  by_cases hk : k < B
  · have hlen : k < l.length := by omega
    have hget : l[k]? = some (p.val k) := by
      rw [List.getElem?_eq_getElem hlen]
      dsimp only [l]
      rw [List.getElem_map, List.getElem_range]
    rw [hget]; rfl
  · have hge : l.length ≤ k := by omega
    rw [List.getElem?_eq_none hge]
    exact (hB k (by omega)).symm

/-- In the integral domain `FPS Q`, a nonzero polynomial of degree `≤ d` in `Y` has at most `d` roots:
    more precisely, there is a finite list of length `≤ d` containing all roots! -/
theorem fps_poly_finite_roots (d : Nat) :
    ∀ (p : Nat → Poly Q), p d ≠ 0 →
      ∃ roots : List (FPS Q), ∀ f : FPS Q,
        finSum (d + 1) (fun i => (p i).val * FPS.pow f i) = 0 → f ∈ roots := by
  induction d with
  | zero =>
    intro p hp0
    refine ⟨[], fun f hf => ?_⟩
    simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hf
    exact absurd (Poly.ext hf) hp0
  | succ d ih =>
    intro p hpd
    by_cases hex : ∃ r : FPS Q, finSum (d + 2) (fun i => (p i).val * FPS.pow r i) = 0
    · obtain ⟨r, hr⟩ := hex
      -- Factor out (Y - r) in (FPS Q)[Y]:
      -- For any f : FPS Q, P(f) = P(f) - P(r) = (f - r) * Q(f), where Q(Y) has degree d and leading coeff p (d + 1) ≠ 0!
      -- Wait: Q's coefficients are in FPS Q (not Poly Q), so generalize the induction to coefficients in FPS Q!
      -- Let's prove the general version for `a : Nat → FPS Q` with `a d ≠ 0` right here!
      have hgen : ∀ (m : Nat) (a : Nat → FPS Q), a m ≠ 0 →
          ∃ roots : List (FPS Q), ∀ f : FPS Q,
            finSum (m + 1) (fun i => a i * FPS.pow f i) = 0 → f ∈ roots := by
        intro m; induction m with
        | zero =>
          intro a ha0
          refine ⟨[], fun f hf => ?_⟩
          simp only [finSum, AbGroup.zero_add, FPS.pow_zero, FPS.mul_one] at hf
          exact absurd hf ha0
        | succ m ihm =>
          intro a ham
          by_cases hex' : ∃ r0 : FPS Q, finSum (m + 2) (fun i => a i * FPS.pow r0 i) = 0
          · obtain ⟨r0, hr0⟩ := hex'
            -- Define quotient coefficients b k = finSum (m + 1 - k) (fun j => a (k + 1 + j) * r0^j) for k ≤ m
            -- Then b m = a (m + 1) ≠ 0, and for every f:
            -- finSum (m + 2) (a i * f^i) - finSum (m + 2) (a i * r0^i) = (f - r0) * finSum (m + 1) (b k * f^k)!
            let b : Nat → FPS Q := fun k =>
              finSum (m + 1 - k) (fun j => a (k + 1 + j) * FPS.pow r0 j)
            have hbm : b m ≠ 0 := by
              have h1 : m + 1 - m = 1 := by omega
              have : b m = a (m + 1) := by
                show finSum (m + 1 - m) (fun j => a (m + 1 + j) * FPS.pow r0 j) = a (m + 1)
                rw [h1]
                show 0 + a (m + 1 + 0) * FPS.pow r0 0 = a (m + 1)
                rw [AbGroup.zero_add, Nat.add_zero, FPS.pow_zero, FPS.mul_one]
              rw [this]; exact ham
            obtain ⟨roots_b, hroots_b⟩ := ihm b hbm
            refine ⟨r0 :: roots_b, fun f hf => ?_⟩
            have hfac : (f - r0) * finSum (m + 1) (fun k => b k * FPS.pow f k) = 0 := by
              have hgeo_fps : ∀ i : Nat,
                  FPS.pow f i - FPS.pow r0 i
                  = (f - r0) * finSum i (fun k => FPS.pow f k * FPS.pow r0 (i - 1 - k)) := by
                intro i; induction i with
                | zero => simp [finSum, FPS.pow_zero, FPS.mul_zero, AbGroup.sub_self]
                | succ i ihi =>
                  show FPS.pow f i * f - FPS.pow r0 i * r0
                     = (f - r0) * (finSum i (fun k => FPS.pow f k * FPS.pow r0 (i + 1 - 1 - k)) + FPS.pow f i * FPS.pow r0 (i + 1 - 1 - i))
                  have he1 : ∀ k, i + 1 - 1 - k = i - k := fun k => by omega
                  have he2 : i + 1 - 1 - i = 0 := by omega
                  rw [he2, FPS.pow_zero, FPS.mul_one, FPS.left_distrib]
                  have hshift : finSum i (fun k => FPS.pow f k * FPS.pow r0 (i + 1 - 1 - k))
                      = r0 * finSum i (fun k => FPS.pow f k * FPS.pow r0 (i - 1 - k)) := by
                    have hmul_fin : ∀ t (φ : Nat → FPS Q), r0 * finSum t φ = finSum t (fun k => r0 * φ k) := by
                      intro t φ; induction t with | zero => exact FPS.mul_zero _ | succ t iht => simp only [finSum, FPS.left_distrib, iht]
                    rw [hmul_fin]
                    apply AbGroup.finSum_congr; intro k hk
                    have hsub : i + 1 - 1 - k = (i - 1 - k) + 1 := by omega
                    rw [hsub, FPS.pow_succ, FPS.mul_comm (FPS.pow r0 (i - 1 - k)) r0,
                        ← FPS.mul_assoc, FPS.mul_comm (FPS.pow f k) r0, FPS.mul_assoc]
                  rw [hshift, ← FPS.mul_assoc, FPS.mul_comm (f - r0) r0, FPS.mul_assoc, ← ihi]
                  rw [AbGroup.sub_eq, AbGroup.sub_eq, AbGroup.sub_eq,
                      FPS.left_distrib, FPS.right_distrib, FPS.mul_neg, FPS.neg_mul,
                      FPS.mul_comm r0 (FPS.pow f i), FPS.mul_comm r0 (FPS.pow r0 i),
                      FPS.mul_comm f (FPS.pow f i)]
                  rw [AbGroup.add_assoc (FPS.pow f i * r0),
                      AbGroup.add_comm (-(FPS.pow r0 i * r0)) (FPS.pow f i * f + -(FPS.pow f i * r0)),
                      ← AbGroup.add_assoc (FPS.pow f i * r0),
                      AbGroup.add_comm (FPS.pow f i * f) (-(FPS.pow f i * r0)),
                      ← AbGroup.add_assoc (FPS.pow f i * r0) (-(FPS.pow f i * r0)),
                      AbGroup.add_neg, AbGroup.zero_add]
              -- Now compute finSum (m+2) (a i * f^i) - finSum (m+2) (a i * r0^i) = 0
              have hdiff0 : finSum (m + 2) (fun i => a i * (FPS.pow f i - FPS.pow r0 i)) = 0 := by
                have h1 : finSum (m + 2) (fun i => a i * FPS.pow f i) - finSum (m + 2) (fun i => a i * FPS.pow r0 i) = 0 := by
                  rw [hf, hr0, AbGroup.sub_self]
                rw [← h1, AbGroup.sub_eq, ← AbGroup.finSum_neg, ← AbGroup.finSum_add]
                apply AbGroup.finSum_congr; intro i _
                rw [AbGroup.sub_eq, FPS.left_distrib, FPS.mul_neg]
              -- Substitute hgeo_fps and swap double sum!
              have hswap : finSum (m + 2) (fun i => a i * (FPS.pow f i - FPS.pow r0 i))
                  = (f - r0) * finSum (m + 1) (fun k => b k * FPS.pow f k) := by
                have hmul_fin : ∀ (c : FPS Q) t (φ : Nat → FPS Q), c * finSum t φ = finSum t (fun k => c * φ k) := by
                  intro c t φ; induction t with | zero => exact FPS.mul_zero _ | succ t iht => simp only [finSum, FPS.left_distrib, iht]
                rw [hmul_fin]
                -- Rewrite LHS as (f - r0) * finSum (m+2) (fun i => finSum i (fun k => a i * r0^{i-1-k} * f^k))
                have hLHS : finSum (m + 2) (fun i => a i * (FPS.pow f i - FPS.pow r0 i))
                    = finSum (m + 2) (fun i => finSum (m + 1) (fun k =>
                        if k < i then (f - r0) * (a i * FPS.pow r0 (i - 1 - k) * FPS.pow f k) else 0)) := by
                  apply AbGroup.finSum_congr; intro i hi
                  rw [hgeo_fps i, ← FPS.mul_assoc, FPS.mul_comm (a i) (f - r0), FPS.mul_assoc, hmul_fin, hmul_fin]
                  -- Extend finSum i to finSum (m + 1) via `if k < i`
                  have hext : ∀ t, i ≤ t →
                      finSum i (fun k => (f - r0) * (a i * (FPS.pow f k * FPS.pow r0 (i - 1 - k))))
                      = finSum t (fun k => if k < i then (f - r0) * (a i * FPS.pow r0 (i - 1 - k) * FPS.pow f k) else 0) := by
                    intro t; induction t with
                    | zero =>
                      intro h0
                      have hi0 : i = 0 := by omega
                      subst hi0; rfl
                    | succ t iht =>
                      intro hle
                      by_cases hit : i = t + 1
                      · subst hit
                        apply AbGroup.finSum_congr; intro k hk
                        rw [ite_eq_left hk]
                        congr 1; rw [FPS.mul_comm (FPS.pow f k) (FPS.pow r0 _), FPS.mul_assoc]
                      · show _ = finSum t _ + (if t < i then _ else 0)
                        rw [ite_eq_right (by omega), AbGroup.add_zero]
                        exact iht (by omega)
                  exact hext (m + 1) (by omega)
                rw [hLHS, AbGroup.finSum_swap]
                apply AbGroup.finSum_congr; intro k hk
                -- Show finSum (m+2) (if k < i then (f - r0) * (a i * r0^{i-1-k} * f^k) else 0) = (f - r0) * (b k * f^k)
                have hmul_r : ∀ (c : FPS Q) t (φ : Nat → FPS Q), finSum t φ * c = finSum t (fun j => φ j * c) := by
                  intro c t φ; induction t with | zero => exact FPS.zero_mul _ | succ t iht => simp only [finSum, FPS.right_distrib, iht]
                simp only [b]
                rw [hmul_r, hmul_fin]
                -- Shift sum over i from k+1..m+1 to j from 0..m-k
                have hshift2 : ∀ t (φ : Nat → FPS Q),
                    finSum (k + 1 + t) (fun i => if k < i then φ (i - (k + 1)) else 0) = finSum t φ := by
                  intro t φ; induction t with
                  | zero =>
                    rw [AbGroup.finSum_congr (g := fun _ => (0 : FPS Q)) (fun i hi => ite_eq_right (by omega)),
                        AbGroup.finSum_zero]; rfl
                  | succ t iht =>
                    rw [Nat.add_succ]
                    show finSum (k + 1 + t) _ + (if k < k + 1 + t then φ (k + 1 + t - (k + 1)) else 0) = finSum t φ + φ t
                    rw [iht, ite_eq_left (by omega)]
                    have hsub : k + 1 + t - (k + 1) = t := by omega
                    rw [hsub]
                have hmk : k + 1 + (m + 1 - k) = m + 2 := by omega
                rw [← hmk]
                have hcongr2 : finSum (k + 1 + (m + 1 - k)) (fun i => if k < i then (f - r0) * (a i * FPS.pow r0 (i - 1 - k) * FPS.pow f k) else 0)
                    = finSum (k + 1 + (m + 1 - k)) (fun i => if k < i then (f - r0) * (a (k + 1 + (i - (k + 1))) * FPS.pow r0 (i - (k + 1)) * FPS.pow f k) else 0) := by
                  apply AbGroup.finSum_congr; intro i _
                  by_cases hki : k < i
                  · rw [ite_eq_left hki, ite_eq_left hki]
                    have e1 : k + 1 + (i - (k + 1)) = i := by omega
                    have e2 : i - (k + 1) = i - 1 - k := by omega
                    rw [e1, e2]
                  · rw [ite_eq_right hki, ite_eq_right hki]
                rw [hcongr2]
                exact hshift2 (m + 1 - k) (fun j => (f - r0) * (a (k + 1 + j) * FPS.pow r0 j * FPS.pow f k))
              rw [← hswap]; exact hdiff0
            rcases FPS.mul_eq_zero hfac with hfr | hbf
            · have heq : f = r0 := AbGroup.sub_eq_zero.mp hfr
              rw [heq]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem r0 (hroots_b f hbf)
          · refine ⟨[], fun f hf => ?_⟩
            exact absurd ⟨f, hf⟩ hex'
      exact hgen (d + 1) (fun i => (p i).val) (fun h0 => hpd (Poly.ext h0))
    · refine ⟨[], fun f hf => ?_⟩
      exact absurd ⟨f, hf⟩ hex

theorem countable_isAlg : Countable { f : FPS Q // IsAlg f } := by
  -- Every algebraic f is a root of a nonzero list `l : List (Poly Q)` (represented by `l.getD i 0`)
  let evalList : List (Poly Q) → FPS Q → FPS Q := fun l f =>
    finSum l.length (fun i => (l.getD i 0).val * FPS.pow f i)
  have hroots : ∀ l : List (Poly Q), ∃ roots : List (FPS Q),
      (∃ i, i < l.length ∧ l.getD i 0 ≠ 0) → ∀ f : FPS Q, evalList l f = 0 → f ∈ roots := by
    intro l
    by_cases hnz : ∃ i, i < l.length ∧ l.getD i 0 ≠ 0
    · -- Find largest d < l.length with l.getD d 0 ≠ 0
      have hex_max : ∃ d, d < l.length ∧ l.getD d 0 ≠ 0 ∧ ∀ j, d < j → j < l.length → l.getD j 0 = 0 := by
        obtain ⟨i0, hi0, hne0⟩ := hnz
        suffices ∀ m, m < l.length → (∃ i, i ≤ m ∧ l.getD i 0 ≠ 0) →
            ∃ d, d ≤ m ∧ l.getD d 0 ≠ 0 ∧ ∀ j, d < j → j ≤ m → l.getD j 0 = 0 by
          obtain ⟨d, hd, hne, hmax⟩ := this (l.length - 1) (by omega) ⟨i0, by omega, hne0⟩
          exact ⟨d, by omega, hne, fun j hj1 hj2 => hmax j hj1 (by omega)⟩
        intro m; induction m with
        | zero =>
          intro _ ⟨i, hi, hne⟩
          have hi0' : i = 0 := by omega
          subst hi0'
          exact ⟨0, Nat.le_refl 0, hne, fun _ h1 h2 => by omega⟩
        | succ m ihm =>
          intro hm ⟨i, hi, hne⟩
          by_cases htop : l.getD (m + 1) 0 ≠ 0
          · exact ⟨m + 1, Nat.le_refl _, htop, fun _ h1 h2 => by omega⟩
          · have htop0 : l.getD (m + 1) 0 = 0 := Classical.byContradiction htop
            have hprev : ∃ k, k ≤ m ∧ l.getD k 0 ≠ 0 := ⟨i, by
              by_cases him : i = m + 1
              · subst him; exact absurd htop0 hne
              · omega, hne⟩
            obtain ⟨d, hd, hne', hmax⟩ := ihm (by omega) hprev
            refine ⟨d, by omega, hne', fun j hj1 hj2 => ?_⟩
            by_cases hjm : j = m + 1
            · rw [hjm]; exact htop0
            · exact hmax j hj1 (by omega)
      obtain ⟨d, hd, hpd, hmax⟩ := hex_max
      obtain ⟨roots, hroots⟩ := fps_poly_finite_roots d (fun i => l.getD i 0) hpd
      refine ⟨roots, fun _ f hf => hroots f ?_⟩
      have htrunc : ∀ m, d < m → m ≤ l.length →
          finSum m (fun i => (l.getD i 0).val * FPS.pow f i) = finSum (d + 1) (fun i => (l.getD i 0).val * FPS.pow f i) := by
        intro m; induction m with
        | zero => intro h1; omega
        | succ m ihm =>
          intro h1 h2
          by_cases hmd : m = d
          · subst hmd; rfl
          · show finSum m _ + (l.getD m 0).val * FPS.pow f m = _
            rw [hmax m (by omega) (by omega), Poly.val_zero, FPS.zero_mul, AbGroup.add_zero]
            exact ihm (by omega) (by omega)
      rw [← htrunc l.length hd (Nat.le_refl _)]
      exact hf
    · exact ⟨[], fun h => absurd h hnz⟩
  let rootList : List (Poly Q) → List (FPS Q) := fun l => Classical.choose (hroots l)
  have hrootList_spec : ∀ l : List (Poly Q),
      (∃ i, i < l.length ∧ l.getD i 0 ≠ 0) → ∀ f : FPS Q, evalList l f = 0 → f ∈ rootList l :=
    fun l => Classical.choose_spec (hroots l)
  -- Enumerate (List (Poly Q)) × Nat, mapping (l, idx) ↦ (rootList l)[idx]?
  obtain ⟨fl, hfl⟩ := countable_list countable_polyQ
  have hcount_fps : Countable { f : FPS Q // IsAlg f } := by
    refine ⟨fun n => match unpairAux 0 n with
      | (i, idx) => match fl i with
        | none => none
        | some l => match (rootList l)[idx]? with
          | none => none
          | some f => @dite _ (IsAlg f) (Classical.propDecidable _) (fun hf => some ⟨f, hf⟩) (fun _ => none), ?_⟩
    rintro ⟨f, hf⟩
    obtain ⟨d, p, hpd, hpeq⟩ := hf
    let l : List (Poly Q) := (List.range (d + 1)).map p
    have hlen : l.length = d + 1 := by simp [l]
    have hgetD : ∀ i, i < d + 1 → l.getD i 0 = p i := by
      intro i hi
      simp only [List.getD]
      have hi' : i < l.length := by rw [hlen]; exact hi
      rw [List.getElem?_eq_getElem hi']
      simp [l]
    have hnz : ∃ i, i < l.length ∧ l.getD i 0 ≠ 0 := ⟨d, by omega, by rw [hgetD d (Nat.lt_succ_self d)]; exact hpd⟩
    have hev : evalList l f = 0 := by
      unfold evalList; rw [hlen]
      rw [AbGroup.finSum_congr (g := fun i => (p i).val * FPS.pow f i) (fun i hi => by rw [hgetD i hi])]
      exact hpeq
    have hmem : f ∈ rootList l := hrootList_spec l hnz f hev
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    obtain ⟨il, hil⟩ := hfl l
    obtain ⟨n, hn⟩ := pairNat_surj il idx
    refine ⟨n, ?_⟩
    have hf' : IsAlg f := ⟨d, p, hpd, hpeq⟩
    dsimp only
    rw [hn]; dsimp only; rw [hil]; dsimp only; rw [List.getElem?_eq_getElem hidx, hget]; dsimp only; rw [dite_eq_left hf']
  exact hcount_fps

theorem countable_algQuot : Countable AlgQuot := by
  have hF : Countable F_alg := by
    obtain ⟨f, hf⟩ := countable_isAlg
    refine ⟨fun n => match f n with
      | none => none
      | some ⟨g, _⟩ => @dite _ (∃ s : F_alg, ofIntFPS s.val = g) (Classical.propDecidable _)
          (fun h => some (Classical.choose h)) (fun _ => none), ?_⟩
    intro s
    obtain ⟨n, hn⟩ := hf ⟨ofIntFPS s.val, s.property.1⟩
    refine ⟨n, ?_⟩
    have hex : ∃ s' : F_alg, ofIntFPS s'.val = ofIntFPS s.val := ⟨s, rfl⟩
    dsimp only
    rw [hn]; dsimp only; rw [dite_eq_left hex]
    congr 1
    apply Subtype.ext
    exact ofIntFPS_inj (Classical.choose_spec hex)
  exact countable_surj hF (Quotient.mk algSetoid) (fun x => Quotient.exists_rep x)

theorem countable_P_empty : Countable P_empty := by
  have hF : Countable F_rat := by
    obtain ⟨f, hf⟩ := countable_isAlg
    refine ⟨fun n => match f n with
      | none => none
      | some ⟨g, _⟩ => @dite _ (∃ s : F_rat, ofIntFPS s.val = g) (Classical.propDecidable _)
          (fun h => some (Classical.choose h)) (fun _ => none), ?_⟩
    intro s
    obtain ⟨n, hn⟩ := hf ⟨ofIntFPS s.val, s.property.1.1⟩
    refine ⟨n, ?_⟩
    have hex : ∃ s' : F_rat, ofIntFPS s'.val = ofIntFPS s.val := ⟨s, rfl⟩
    dsimp only
    rw [hn]; dsimp only; rw [dite_eq_left hex]
    congr 1
    apply Subtype.ext
    exact ofIntFPS_inj (Classical.choose_spec hex)
  exact countable_surj hF (Quotient.mk ratSetoid) (fun x => Quotient.exists_rep x)

/-! ## Section 8b: Universal Structure Theorem and Main Theorems 1 & 2 -/

theorem AbGroup.neg_add_distrib {G : Type} [AbGroup G] (x y : G) : -(x + y) = -x + -y := by
  apply AbGroup.neg_eq_of_add_eq_zero
  rw [AbGroup.add_assoc, ← AbGroup.add_assoc y (-x) (-y), AbGroup.add_comm y (-x),
      AbGroup.add_assoc (-x) y (-y), AbGroup.add_neg, AbGroup.add_zero, AbGroup.add_neg]

theorem AbGroup.neg_finSum {G : Type} [AbGroup G] (n : Nat) (f : Nat → G) :
    -(finSum n f) = finSum n (fun i => -(f i)) := by
  induction n with
  | zero => exact AbGroup.neg_zero
  | succ n ih =>
    show -(finSum n f + f n) = finSum n (fun i => -(f i)) + -(f n)
    rw [AbGroup.neg_add_distrib, ih]

def AbGroup.nsmul {G : Type} [AbGroup G] : Nat → G → G
  | 0, _ => 0
  | n + 1, g => AbGroup.nsmul n g + g

theorem AbGroup.nsmul_zero {G : Type} [AbGroup G] (g : G) : AbGroup.nsmul 0 g = 0 := rfl

theorem AbGroup.nsmul_one {G : Type} [AbGroup G] (g : G) : AbGroup.nsmul 1 g = g :=
  AbGroup.zero_add g

theorem AbGroup.nsmul_zero_right {G : Type} [AbGroup G] (n : Nat) :
    AbGroup.nsmul n (0 : G) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AbGroup.nsmul, ih, AbGroup.add_zero]

theorem AbGroup.nsmul_add {G : Type} [AbGroup G] (a b : Nat) (g : G) :
    AbGroup.nsmul (a + b) g = AbGroup.nsmul a g + AbGroup.nsmul b g := by
  induction b with
  | zero => simp only [Nat.add_zero, AbGroup.nsmul, AbGroup.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [AbGroup.nsmul, ih, AbGroup.add_assoc]

theorem AbGroup.nsmul_add_right {G : Type} [AbGroup G] (n : Nat) (x y : G) :
    AbGroup.nsmul n (x + y) = AbGroup.nsmul n x + AbGroup.nsmul n y := by
  induction n with
  | zero => simp only [AbGroup.nsmul, AbGroup.zero_add]
  | succ n ih =>
    simp only [AbGroup.nsmul, ih]
    rw [AbGroup.add_assoc, ← AbGroup.add_assoc (AbGroup.nsmul n y) x y,
        AbGroup.add_comm (AbGroup.nsmul n y) x, AbGroup.add_assoc, AbGroup.add_assoc]

theorem AbGroup.nsmul_mul {G : Type} [AbGroup G] (a b : Nat) (g : G) :
    AbGroup.nsmul (a * b) g = AbGroup.nsmul a (AbGroup.nsmul b g) := by
  induction a with
  | zero => simp only [Nat.zero_mul, AbGroup.nsmul]
  | succ a ih =>
    rw [Nat.succ_mul, AbGroup.nsmul_add, ih]
    rfl

theorem AbGroup.nsmul_neg {G : Type} [AbGroup G] (n : Nat) (g : G) :
    AbGroup.nsmul n (-g) = -(AbGroup.nsmul n g) := by
  symm; apply AbGroup.neg_eq_of_add_eq_zero
  rw [← AbGroup.nsmul_add_right, AbGroup.add_neg, AbGroup.nsmul_zero_right]

def AbGroup.zsmul {G : Type} [AbGroup G] : Int → G → G
  | Int.ofNat n, g => AbGroup.nsmul n g
  | Int.negSucc n, g => -(AbGroup.nsmul (n + 1) g)

theorem AbGroup.zsmul_ofNat {G : Type} [AbGroup G] (n : Nat) (g : G) :
    AbGroup.zsmul (n : Int) g = AbGroup.nsmul n g := rfl

theorem AbGroup.zsmul_zero {G : Type} [AbGroup G] (g : G) : AbGroup.zsmul 0 g = 0 := rfl

theorem AbGroup.zsmul_one {G : Type} [AbGroup G] (g : G) : AbGroup.zsmul 1 g = g :=
  AbGroup.nsmul_one g

theorem AbGroup.zsmul_neg {G : Type} [AbGroup G] (k : Int) (g : G) :
    AbGroup.zsmul (-k) g = -(AbGroup.zsmul k g) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact AbGroup.neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    show AbGroup.nsmul (n + 1) g = -(-(AbGroup.nsmul (n + 1) g))
    exact (AbGroup.neg_neg _).symm

theorem AbGroup.zsmul_add_right {G : Type} [AbGroup G] (k : Int) (x y : G) :
    AbGroup.zsmul k (x + y) = AbGroup.zsmul k x + AbGroup.zsmul k y := by
  cases k with
  | ofNat n => exact AbGroup.nsmul_add_right n x y
  | negSucc n =>
    show -(AbGroup.nsmul (n + 1) (x + y)) = -(AbGroup.nsmul (n + 1) x) + -(AbGroup.nsmul (n + 1) y)
    rw [AbGroup.nsmul_add_right, AbGroup.neg_add_distrib]

theorem AbGroup.zsmul_add {G : Type} [AbGroup G] (a b : Int) (g : G) :
    AbGroup.zsmul (a + b) g = AbGroup.zsmul a g + AbGroup.zsmul b g := by
  have hsub : ∀ m n : Nat, AbGroup.zsmul ((m : Int) - (n : Int)) g =
      AbGroup.nsmul m g + -(AbGroup.nsmul n g) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have heq : (m : Int) - (n : Int) = (k : Int) := by omega
      rw [heq, AbGroup.zsmul_ofNat]
      have h1 : AbGroup.nsmul m g = AbGroup.nsmul n g + AbGroup.nsmul k g := by
        rw [hk, AbGroup.nsmul_add]
      rw [h1, AbGroup.add_comm (AbGroup.nsmul n g), AbGroup.add_assoc, AbGroup.add_neg, AbGroup.add_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n by omega)
      have heq : (m : Int) - (n : Int) = Int.negSucc k := by omega
      rw [heq]
      show -(AbGroup.nsmul (k + 1) g) = AbGroup.nsmul m g + -(AbGroup.nsmul n g)
      have h1 : AbGroup.nsmul n g = AbGroup.nsmul m g + AbGroup.nsmul (k + 1) g := by
        rw [show n = m + (k + 1) by omega, AbGroup.nsmul_add]
      rw [h1, AbGroup.neg_add_distrib, ← AbGroup.add_assoc, AbGroup.add_neg, AbGroup.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show AbGroup.nsmul (m + n) g = AbGroup.nsmul m g + AbGroup.nsmul n g
      exact AbGroup.nsmul_add m n g
    | negSucc n =>
      have : (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by omega
      change AbGroup.zsmul ((m : Int) + Int.negSucc n) g = _
      rw [this]; exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by omega
      change AbGroup.zsmul (Int.negSucc m + (n : Int)) g = _
      rw [this, hsub n (m + 1), AbGroup.add_comm]
      rfl
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [this]
      show -(AbGroup.nsmul (m + n + 2) g) = -(AbGroup.nsmul (m + 1) g) + -(AbGroup.nsmul (n + 1) g)
      rw [← AbGroup.neg_add_distrib, ← AbGroup.nsmul_add, show m + 1 + (n + 1) = m + n + 2 by omega]

theorem AbGroup.zsmul_mul {G : Type} [AbGroup G] (a b : Int) (g : G) :
    AbGroup.zsmul (a * b) g = AbGroup.zsmul a (AbGroup.zsmul b g) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show AbGroup.nsmul (m * n) g = AbGroup.nsmul m (AbGroup.nsmul n g)
      exact AbGroup.nsmul_mul m n g
    | negSucc n =>
      have h1 : (m : Int) * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
        rw [Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.ofNat_one]
      change AbGroup.zsmul ((m : Int) * Int.negSucc n) g = _
      rw [h1, AbGroup.zsmul_neg, AbGroup.zsmul_ofNat, AbGroup.nsmul_mul]
      show -(AbGroup.nsmul m (AbGroup.nsmul (n + 1) g)) = AbGroup.nsmul m (-(AbGroup.nsmul (n + 1) g))
      rw [AbGroup.nsmul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * (n : Int) = -((((m + 1) * n : Nat) : Int)) := by
        rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.ofNat_one]
      change AbGroup.zsmul (Int.negSucc m * (n : Int)) g = _
      rw [h1, AbGroup.zsmul_neg, AbGroup.zsmul_ofNat, AbGroup.nsmul_mul]
      rfl
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.ofNat_one]
      rw [h1, AbGroup.zsmul_ofNat, AbGroup.nsmul_mul]
      show AbGroup.nsmul (m + 1) (AbGroup.nsmul (n + 1) g) = -(AbGroup.nsmul (m + 1) (-(AbGroup.nsmul (n + 1) g)))
      rw [AbGroup.nsmul_neg, AbGroup.neg_neg]

theorem torsion_free_of_prime {G : Type} [AbGroup G]
    (hprime : ∀ p, IsPrime p → ∀ g : G, AbGroup.nsmul p g = 0 → g = 0) :
    ∀ n, 1 ≤ n → ∀ g : G, AbGroup.nsmul n g = 0 → g = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn g hg
    by_cases h1 : n = 1
    · rw [h1, AbGroup.nsmul_one] at hg; exact hg
    · obtain ⟨p, hp, q, hnq⟩ := exists_prime_dvd (show 2 ≤ n by omega)
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => simp at hnq; omega
        | succ _ => omega
      have hq_lt : q < n := by
        have := hp.1
        rw [hnq]
        calc q = 1 * q := (Nat.one_mul q).symm
          _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq_pos
      rw [hnq, AbGroup.nsmul_mul] at hg
      exact ih q hq_lt hq_pos g (hprime p hp _ hg)

theorem divisible_of_prime {G : Type} [AbGroup G]
    (hprime : ∀ p, IsPrime p → ∀ g : G, ∃ h : G, AbGroup.nsmul p h = g) :
    ∀ n, 1 ≤ n → ∀ g : G, ∃ h : G, AbGroup.nsmul n h = g := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn g
    by_cases h1 : n = 1
    · exact ⟨g, by rw [h1, AbGroup.nsmul_one]⟩
    · obtain ⟨p, hp, q, hnq⟩ := exists_prime_dvd (show 2 ≤ n by omega)
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => simp at hnq; omega
        | succ _ => omega
      have hq_lt : q < n := by
        have := hp.1; rw [hnq]
        calc q = 1 * q := (Nat.one_mul q).symm
          _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq_pos
      obtain ⟨h1, hh1⟩ := hprime p hp g
      obtain ⟨h2, hh2⟩ := ih q hq_lt hq_pos h1
      refine ⟨h2, ?_⟩
      rw [hnq, AbGroup.nsmul_mul, hh2, hh1]

/-- Any torsion-free divisible abelian group carries a unique `Q`-vector space structure. -/
@[instance_reducible] noncomputable def vecSpaceOfTFDiv {G : Type} [AbGroup G]
    (htf : ∀ n, 1 ≤ n → ∀ g : G, AbGroup.nsmul n g = 0 → g = 0)
    (hdiv : ∀ n, 1 ≤ n → ∀ g : G, ∃ h : G, AbGroup.nsmul n h = g) : VecSpace Q G :=
  let divNat : (n : Nat) → 1 ≤ n → G → G := fun n hn g => Classical.choose (hdiv n hn g)
  have hdivSpec : ∀ n hn g, AbGroup.nsmul n (divNat n hn g) = g :=
    fun n hn g => Classical.choose_spec (hdiv n hn g)
  have hcancel : ∀ n, 1 ≤ n → ∀ x y : G, AbGroup.nsmul n x = AbGroup.nsmul n y → x = y := by
    intro n hn x y hxy
    have h0 : AbGroup.nsmul n (x + -y) = 0 := by
      rw [AbGroup.nsmul_add_right, AbGroup.nsmul_neg, hxy, AbGroup.add_neg]
    have hxy0 := htf n hn _ h0
    calc x = x + 0 := (AbGroup.add_zero x).symm
      _ = x + (-y + y) := by rw [AbGroup.add_comm (-y) y, AbGroup.add_neg]
      _ = (x + -y) + y := (AbGroup.add_assoc x (-y) y).symm
      _ = 0 + y := by rw [hxy0]
      _ = y := AbGroup.zero_add y
  let preSmul : QPre → G → G := fun x g =>
    divNat (x.denPred + 1) (Nat.succ_pos _) (AbGroup.zsmul x.num g)
  have hpreSpec : ∀ x g, AbGroup.nsmul (x.denPred + 1) (preSmul x g) = AbGroup.zsmul x.num g :=
    fun x g => hdivSpec (x.denPred + 1) (Nat.succ_pos _) _
  have hpreResp : ∀ a b : QPre, QRel a b → ∀ g : G, preSmul a g = preSmul b g := by
    intro a b hab g
    apply hcancel ((a.denPred + 1) * (b.denPred + 1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    rw [Nat.mul_comm (a.denPred + 1), AbGroup.nsmul_mul, hpreSpec a g,
        Nat.mul_comm (b.denPred + 1), AbGroup.nsmul_mul, hpreSpec b g,
        ← AbGroup.zsmul_ofNat, ← AbGroup.zsmul_ofNat, ← AbGroup.zsmul_mul, ← AbGroup.zsmul_mul]
    congr 1
    unfold QRel QPre.den at hab
    have ha' : ((a.denPred + 1 : Nat) : Int) = (a.denPred : Int) + 1 := by omega
    have hb' : ((b.denPred + 1 : Nat) : Int) = (b.denPred : Int) + 1 := by omega
    rw [ha', hb']; grind
  let qsmul : Q → G → G := fun q g =>
    Quotient.lift (fun x => preSmul x g) (fun a b hab => hpreResp a b hab g) q
  { toAbGroup := inferInstance
    smul := qsmul
    smul_add := fun q u v => by
      induction q using Quotient.ind with | _ x =>
      show preSmul x (u + v) = preSmul x u + preSmul x v
      apply hcancel (x.denPred + 1) (Nat.succ_pos _)
      rw [hpreSpec, AbGroup.nsmul_add_right, hpreSpec, hpreSpec, AbGroup.zsmul_add_right]
    add_smul := fun p q v => by
      induction p using Quotient.ind with | _ a =>
      induction q using Quotient.ind with | _ b =>
      show preSmul (QPre.add a b) v = preSmul a v + preSmul b v
      have hdab : (QPre.add a b).denPred + 1 = (a.denPred + 1) * (b.denPred + 1) := by
        simp only [QPre.add]
        exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a.denPred) (Nat.succ_pos b.denPred))
      apply hcancel ((a.denPred + 1) * (b.denPred + 1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have lhs : AbGroup.nsmul ((a.denPred + 1) * (b.denPred + 1)) (preSmul (QPre.add a b) v)
               = AbGroup.zsmul (a.num * b.den + b.num * a.den) v := by
        rw [← hdab, hpreSpec]; rfl
      rw [lhs, AbGroup.zsmul_add, AbGroup.nsmul_add_right]
      have t1 : AbGroup.nsmul ((a.denPred + 1) * (b.denPred + 1)) (preSmul a v)
              = AbGroup.zsmul (a.num * b.den) v := by
        rw [Nat.mul_comm, AbGroup.nsmul_mul, hpreSpec, ← AbGroup.zsmul_ofNat, ← AbGroup.zsmul_mul]
        congr 1; unfold QPre.den; grind
      have t2 : AbGroup.nsmul ((a.denPred + 1) * (b.denPred + 1)) (preSmul b v)
              = AbGroup.zsmul (b.num * a.den) v := by
        rw [AbGroup.nsmul_mul, hpreSpec, ← AbGroup.zsmul_ofNat, ← AbGroup.zsmul_mul]
        congr 1; unfold QPre.den; grind
      rw [t1, t2]
    mul_smul := fun p q v => by
      induction p using Quotient.ind with | _ a =>
      induction q using Quotient.ind with | _ b =>
      show preSmul (QPre.mul a b) v = preSmul a (preSmul b v)
      have hdab : (QPre.mul a b).denPred + 1 = (a.denPred + 1) * (b.denPred + 1) := by
        simp only [QPre.mul]
        exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a.denPred) (Nat.succ_pos b.denPred))
      apply hcancel ((a.denPred + 1) * (b.denPred + 1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      have lhs : AbGroup.nsmul ((a.denPred + 1) * (b.denPred + 1)) (preSmul (QPre.mul a b) v)
               = AbGroup.zsmul (a.num * b.num) v := by
        rw [← hdab, hpreSpec]; rfl
      rw [lhs, AbGroup.zsmul_mul, Nat.mul_comm, AbGroup.nsmul_mul, hpreSpec]
      have hcomm : ∀ (n : Nat) (k : Int) (x : G),
          AbGroup.nsmul n (AbGroup.zsmul k x) = AbGroup.zsmul k (AbGroup.nsmul n x) := by
        intro n k x
        rw [← AbGroup.zsmul_ofNat n (AbGroup.zsmul k x), ← AbGroup.zsmul_ofNat n x,
            ← AbGroup.zsmul_mul, ← AbGroup.zsmul_mul, Int.mul_comm]
      rw [hcomm, hpreSpec]
    one_smul := fun v => by
      show preSmul ⟨1, 0⟩ v = v
      have h1 := hpreSpec ⟨1, 0⟩ v
      simpa only [Nat.zero_add, AbGroup.zsmul_one, AbGroup.nsmul_one] using h1 }

theorem vecSpaceOfTFDiv_smul_ofInt {G : Type} [AbGroup G]
    (htf : ∀ n, 1 ≤ n → ∀ g : G, AbGroup.nsmul n g = 0 → g = 0)
    (hdiv : ∀ n, 1 ≤ n → ∀ g : G, ∃ h : G, AbGroup.nsmul n h = g)
    (k : Int) (g : G) :
    @VecSpace.smul Q _ G (vecSpaceOfTFDiv htf hdiv) (Q.ofInt k) g = AbGroup.zsmul k g := by
  change Classical.choose (hdiv 1 (Nat.succ_pos 0) (AbGroup.zsmul k g)) = AbGroup.zsmul k g
  have h := Classical.choose_spec (hdiv 1 (Nat.succ_pos 0) (AbGroup.zsmul k g))
  rw [AbGroup.nsmul_one] at h
  exact h

/-- The countable-dimensional rational vector space `\bigoplus_{n \in \mathbb{N}} \mathbb{Q}`
    as an abelian group. -/
abbrev DirectSumQ : Type := { c : Nat → Q // ∃ N : Nat, ∀ i, N ≤ i → c i = 0 }

instance : AbGroup DirectSumQ where
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  add a b := ⟨fun i => a.val i + b.val i, by
    obtain ⟨Na, hNa⟩ := a.property
    obtain ⟨Nb, hNb⟩ := b.property
    exact ⟨max Na Nb, fun i hi => by
      dsimp only
      rw [hNa i (Nat.le_trans (Nat.le_max_left _ _) hi),
          hNb i (Nat.le_trans (Nat.le_max_right _ _) hi), Field.zero_add]⟩⟩
  neg a := ⟨fun i => -(a.val i), by
    obtain ⟨Na, hNa⟩ := a.property
    exact ⟨Na, fun i hi => by dsimp only; rw [hNa i hi, Field.neg_zero]⟩⟩
  sub a b := ⟨fun i => a.val i - b.val i, by
    obtain ⟨Na, hNa⟩ := a.property
    obtain ⟨Nb, hNb⟩ := b.property
    exact ⟨max Na Nb, fun i hi => by
      dsimp only
      rw [hNa i (Nat.le_trans (Nat.le_max_left _ _) hi),
          hNb i (Nat.le_trans (Nat.le_max_right _ _) hi), Field.sub_eq, Field.neg_zero, Field.zero_add]⟩⟩
  add_comm a b := Subtype.ext (funext fun i => Field.add_comm _ _)
  add_assoc a b c := Subtype.ext (funext fun i => Field.add_assoc _ _ _)
  zero_add a := Subtype.ext (funext fun i => Field.zero_add _)
  add_neg a := Subtype.ext (funext fun i => Field.add_neg _)
  sub_eq a b := Subtype.ext (funext fun i => Field.sub_eq _ _)

/-- Isomorphism of abelian groups. -/
structure AbGroupIso (A B : Type) [AbGroup A] [AbGroup B] where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b

private noncomputable def leastNat (P : Nat → Prop) (h : ∃ n, P n) : Nat :=
  let rec go : (n : Nat) → P n → Nat := fun n _ =>
    @dite _ (∃ m, m < n ∧ P m) (Classical.propDecidable _)
      (fun hlt => go (Classical.choose hlt) (Classical.choose_spec hlt).2)
      (fun _ => n)
  termination_by n => n
  decreasing_by exact (Classical.choose_spec hlt).1
  go (Classical.choose h) (Classical.choose_spec h)

private theorem leastNat_spec (P : Nat → Prop) (h : ∃ n, P n) :
    P (leastNat P h) ∧ ∀ m, m < leastNat P h → ¬ P m := by
  suffices ∀ (n : Nat) (hn : P n), P (leastNat.go P n hn) ∧ ∀ m, m < leastNat.go P n hn → ¬ P m by
    exact this (Classical.choose h) (Classical.choose_spec h)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [leastNat.go]
    by_cases hlt : ∃ m, m < n ∧ P m
    · rw [dite_eq_left hlt]
      exact ih (Classical.choose hlt) (Classical.choose_spec hlt).1 (Classical.choose_spec hlt).2
    · rw [dite_eq_right hlt]
      exact ⟨hn, fun m hm hpm => hlt ⟨m, hm, hpm⟩⟩

private def InQSpan {G : Type} [VecSpace Q G] (n : Nat) (b : Nat → G) (v : G) : Prop :=
  ∃ c : Nat → Q, v = finSum n (fun i => VecSpace.smul (c i) (b i))

private noncomputable def greedyPair {G : Type} [VecSpace Q G]
    (enum : Nat → Option G)
    (hex : ∀ (n : Nat) (b : Nat → G), ∃ m : Nat, match enum m with | none => False | some v => ¬ InQSpan n b v)
    (k : Nat) : Nat × G :=
  let bPrev : Nat → G := fun j => if _ : j < k then (greedyPair enum hex j).2 else 0
  let P : Nat → Prop := fun m => match enum m with | none => False | some v => ¬ InQSpan k bPrev v
  let m := leastNat P (hex k bPrev)
  have hm : P m := (leastNat_spec P (hex k bPrev)).1
  match h : enum m with
  | none => False.elim (by dsimp only [P] at hm; rw [h] at hm; exact hm)
  | some v => (m, v)
termination_by k

/-- Every countable, prime-torsion-free, prime-divisible abelian group with an infinite
    `Z`-linearly independent family is isomorphic to `DirectSumQ = \bigoplus_{n \in \mathbb{N}} \mathbb{Q}`. -/
theorem iso_directSumQ {G : Type} [AbGroup G]
    (hcount : Countable G)
    (htf_p : ∀ p, IsPrime p → ∀ g : G, AbGroup.nsmul p g = 0 → g = 0)
    (hdiv_p : ∀ p, IsPrime p → ∀ g : G, ∃ h : G, AbGroup.nsmul p h = g)
    (e : Nat → G)
    (hind : ∀ K (c : Nat → Int), finSum K (fun i => AbGroup.zsmul (c i) (e i)) = 0 →
            ∀ i, i < K → c i = 0) :
    Nonempty (AbGroupIso G DirectSumQ) := by
  have htf := torsion_free_of_prime htf_p
  have hdiv := divisible_of_prime hdiv_p
  letI : VecSpace Q G := vecSpaceOfTFDiv htf hdiv
  -- First upgrade `e` to `Q`-linear independence by clearing denominators.
  have hindQ : ∀ K (c : Nat → Q), finSum K (fun i => VecSpace.smul (c i) (e i)) = 0 →
      ∀ i, i < K → c i = 0 := by
    intro K c hc
    have hclear : ∀ m, ∃ D : Nat, 1 ≤ D ∧ ∀ i, i < m → ∃ z : Int, Q.ofInt (D : Int) * c i = Q.ofInt z := by
      intro m; induction m with
      | zero => exact ⟨1, Nat.le_refl 1, fun _ h => by omega⟩
      | succ m ih =>
        obtain ⟨D, hD, hDz⟩ := ih
        obtain ⟨x, hx⟩ := Quotient.exists_rep (c m)
        refine ⟨D * (x.denPred + 1), Nat.mul_pos hD (Nat.succ_pos _), fun i hi => ?_⟩
        by_cases him : i < m
        · obtain ⟨z, hz⟩ := hDz i him
          refine ⟨z * ((x.denPred + 1 : Nat) : Int), ?_⟩
          have h1 : Q.ofInt ((D * (x.denPred + 1) : Nat) : Int)
                  = Q.ofInt ((x.denPred + 1 : Nat) : Int) * Q.ofInt (D : Int) := by
            rw [Int.natCast_mul, Int.mul_comm, Q.ofInt_mul]
          rw [h1, Field.mul_assoc, hz, ← Q.ofInt_mul, Int.mul_comm]
        · have him' : i = m := by omega
          rw [him', ← hx]
          refine ⟨(D : Int) * x.num, ?_⟩
          apply Quotient.sound
          show QRel (QPre.mul ⟨((D * (x.denPred + 1) : Nat) : Int), 0⟩ x) ⟨(D : Int) * x.num, 0⟩
          unfold QRel QPre.mul QPre.den
          dsimp only
          have hcast : ((D * (x.denPred + 1) : Nat) : Int) = (D : Int) * ((x.denPred : Int) + 1) := by
            rw [Int.natCast_mul, Int.natCast_add]; rfl
          have hmul : (((0 + 1) * (x.denPred + 1) - 1 : Nat) : Int) + 1 = (x.denPred : Int) + 1 := by omega
          rw [hcast, hmul]; grind
    obtain ⟨D, hD, hDz⟩ := hclear K
    let z : Nat → Int := fun i => if hi : i < K then Classical.choose (hDz i hi) else 0
    have hz : ∀ i, i < K → Q.ofInt (D : Int) * c i = Q.ofInt (z i) := by
      intro i hi; simp only [z, hi, ↓reduceDIte]; exact Classical.choose_spec (hDz i hi)
    have hsumZ : finSum K (fun i => AbGroup.zsmul (z i) (e i)) = 0 := by
      have h1 := congrArg (VecSpace.smul (Q.ofInt (D : Int))) hc
      rw [VecSpace.smul_finSum, VecSpace.smul_zero] at h1
      rw [AbGroup.finSum_congr (g := fun i => AbGroup.zsmul (z i) (e i)) (fun i hi => by
        rw [← VecSpace.mul_smul, hz i hi, vecSpaceOfTFDiv_smul_ofInt])] at h1
      exact h1
    intro i hi
    have hzi0 := hind K z hsumZ i hi
    have hmul0 : Q.ofInt (D : Int) * c i = 0 := by rw [hz i hi, hzi0]; rfl
    have hDne : Q.ofInt (D : Int) ≠ 0 := by
      change Q.ofNat D ≠ 0
      rw [Q.ofNat_eq_fieldOfNat]
      exact Q.ofNat_ne_zero (by omega)
    have h2 := congrArg (Field.inv (Q.ofInt (D : Int)) * ·) hmul0
    rw [← Field.mul_assoc, Field.mul_comm (Field.inv _), Field.mul_inv _ hDne, Field.one_mul, Field.mul_zero] at h2
    exact h2
  -- Greedy basis construction from enumeration of G
  obtain ⟨enum, henum⟩ := hcount
  have hex_not_in_span : ∀ (n : Nat) (b : Nat → G),
      ∃ m : Nat, match enum m with | none => False | some v => ¬ InQSpan n b v := by
    intro n b
    have hex_i : ∃ i, i < n + 1 ∧ ¬ InQSpan n b (e i) := by
      exact Classical.byContradiction fun hne => by
        have hall : ∀ i, i < n + 1 → InQSpan n b (e i) := fun i hi =>
          Classical.byContradiction fun hnot => hne ⟨i, hi, hnot⟩
        obtain ⟨c, ⟨i0, hi0, hc0⟩, hdep⟩ := VecSpace.lin_dep n b e hall
        exact hc0 (hindQ (n + 1) c hdep i0 hi0)
    obtain ⟨i, _, hi⟩ := hex_i
    obtain ⟨m, hm⟩ := henum (e i)
    exact ⟨m, by rw [hm]; exact hi⟩
  let idx : Nat → Nat := fun k => (greedyPair enum hex_not_in_span k).1
  let basis : Nat → G := fun k => (greedyPair enum hex_not_in_span k).2
  have hmkPair_spec : ∀ k,
      enum (idx k) = some (basis k) ∧
      ¬ InQSpan k basis (basis k) ∧
      ∀ m, m < idx k → ∀ v, enum m = some v → InQSpan k basis v := by
    intro k
    let bPrev : Nat → G := fun j => if _ : j < k then (greedyPair enum hex_not_in_span j).2 else 0
    have hspan_eq : ∀ v, InQSpan k bPrev v ↔ InQSpan k basis v := by
      intro v; constructor
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; rw [hc]
        exact AbGroup.finSum_congr (fun j hj => by simp [bPrev, basis, hj])
      · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; rw [hc]
        exact AbGroup.finSum_congr (fun j hj => by simp [bPrev, basis, hj])
    let P : Nat → Prop := fun m => match enum m with | none => False | some v => ¬ InQSpan k bPrev v
    have hspec := leastNat_spec P (hex_not_in_span k bPrev)
    let m := leastNat P (hex_not_in_span k bPrev)
    cases h : enum m with
    | none =>
      exfalso
      have h1 : P m := hspec.1
      dsimp only [P] at h1
      rw [h] at h1
      exact h1
    | some v =>
      have hpair : greedyPair enum hex_not_in_span k = (m, v) := by
        rw [greedyPair]
        split
        · rename_i hnone; rw [h] at hnone; cases hnone
        · rename_i v' hsome; rw [h] at hsome; cases hsome; rfl
      have hidx : idx k = m := by simp only [idx, hpair]
      have hbas : basis k = v := by simp only [basis, hpair]
      rw [hidx, hbas]
      refine ⟨h, ?_, ?_⟩
      · intro hsp
        have h1 : P m := hspec.1
        dsimp only [P] at h1
        rw [h] at h1
        exact h1 ((hspan_eq v).mpr hsp)
      · intro m' hm' v' hv'
        have hnot : ¬ P m' := hspec.2 m' hm'
        dsimp only [P] at hnot
        rw [hv'] at hnot
        exact (hspan_eq v').mp (Classical.byContradiction hnot)
  -- Linear independence of `basis`
  have hbasis_ind : ∀ K (c : Nat → Q),
      finSum K (fun i => VecSpace.smul (c i) (basis i)) = 0 → ∀ i, i < K → c i = 0 := by
    intro K
    induction K with
    | zero => intro _ _ _ h; omega
    | succ K ih =>
      intro c hc
      by_cases hcK : c K = 0
      · have hc' : finSum K (fun i => VecSpace.smul (c i) (basis i)) = 0 := by
          have : finSum K (fun i => VecSpace.smul (c i) (basis i)) + VecSpace.smul (c K) (basis K) = 0 := hc
          rw [hcK, VecSpace.zero_smul, AbGroup.add_zero] at this
          exact this
        intro i hi
        by_cases hiK : i < K
        · exact ih c hc' i hiK
        · have : i = K := by omega
          rw [this]; exact hcK
      · exfalso
        apply (hmkPair_spec K).2.1
        refine ⟨fun i => -(Field.inv (c K) * c i), ?_⟩
        have h1 : VecSpace.smul (c K) (basis K) = -(finSum K (fun i => VecSpace.smul (c i) (basis i))) :=
          (AbGroup.neg_eq_of_add_eq_zero hc).symm
        have h2 := congrArg (VecSpace.smul (Field.inv (c K))) h1
        rw [← VecSpace.mul_smul, Field.mul_comm, Field.mul_inv _ hcK, VecSpace.one_smul,
            VecSpace.smul_neg, VecSpace.smul_finSum, AbGroup.neg_finSum] at h2
        rw [h2]
        exact AbGroup.finSum_congr (fun i _ => by rw [VecSpace.neg_smul, VecSpace.mul_smul])
  -- Monotonicity of `idx`: `idx k < idx (k + 1)`
  have hspan_mono : ∀ k v, InQSpan k basis v → InQSpan (k + 1) basis v := by
    rintro k v ⟨c, hc⟩
    refine ⟨fun i => if i < k then c i else 0, ?_⟩
    show v = finSum k (fun i => VecSpace.smul (if i < k then c i else 0) (basis i)) +
             VecSpace.smul (if k < k then c k else 0) (basis k)
    have hkk : ¬ (k < k) := Nat.lt_irrefl k
    rw [ite_eq_right hkk, VecSpace.zero_smul, AbGroup.add_zero, hc]
    exact AbGroup.finSum_congr (fun i hi => by rw [ite_eq_left hi])
  have hidx_strict : ∀ k, idx k < idx (k + 1) := by
    intro k
    have hlt_or : idx (k + 1) < idx k ∨ idx (k + 1) = idx k ∨ idx k < idx (k + 1) := by omega
    rcases hlt_or with hlt | heq | hgt
    · exfalso
      have hsp := (hmkPair_spec k).2.2 (idx (k + 1)) hlt (basis (k + 1)) (hmkPair_spec (k + 1)).1
      exact (hmkPair_spec (k + 1)).2.1 (hspan_mono k _ hsp)
    · exfalso
      have hbk : basis (k + 1) = basis k := by
        have h1 := (hmkPair_spec (k + 1)).1
        rw [heq, (hmkPair_spec k).1] at h1
        exact (Option.some.inj h1).symm
      apply (hmkPair_spec (k + 1)).2.1
      rw [hbk]
      refine ⟨fun i => if i = k then (1 : Q) else (0 : Q), ?_⟩
      show basis k = finSum k (fun i => VecSpace.smul (if i = k then (1 : Q) else (0 : Q)) (basis i)) +
                     VecSpace.smul (if k = k then (1 : Q) else (0 : Q)) (basis k)
      have h0 : finSum k (fun i => VecSpace.smul (if i = k then (1 : Q) else (0 : Q)) (basis i)) = 0 := by
        rw [AbGroup.finSum_congr (g := fun _ => (0 : G)) (fun i hi => by
          have : i ≠ k := by omega
          rw [ite_eq_right this, VecSpace.zero_smul])]
        exact AbGroup.finSum_zero k
      rw [h0, AbGroup.zero_add, ite_eq_left rfl, VecSpace.one_smul]
    · exact hgt
  have hidx_ge : ∀ k, k ≤ idx k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hidx_strict k; omega
  -- Spanning of `basis`
  have hbasis_span : ∀ v : G, ∃ K, InQSpan K basis v := by
    intro v
    obtain ⟨m, hm⟩ := henum v
    refine ⟨m + 1, (hmkPair_spec (m + 1)).2.2 m ?_ v hm⟩
    have := hidx_ge (m + 1); omega
  -- Construct the isomorphism `DirectSumQ ≃ G`, then flip to `AbGroupIso G DirectSumQ`
  have hfinSum_ext : ∀ (c : Nat → Q) (N M : Nat), N ≤ M → (∀ i, N ≤ i → c i = 0) →
      finSum M (fun i => VecSpace.smul (c i) (basis i)) =
      finSum N (fun i => VecSpace.smul (c i) (basis i)) := by
    intro c N M hNM hc
    induction M with
    | zero => have hN0 : N = 0 := by omega
              subst hN0; rfl
    | succ M ih =>
      by_cases hM : N ≤ M
      · show finSum M _ + VecSpace.smul (c M) (basis M) = _
        rw [hc M hM, VecSpace.zero_smul, AbGroup.add_zero]
        exact ih hM
      · have hNM' : N = M + 1 := by omega
        subst hNM'; rfl
  let phi : DirectSumQ → G := fun x =>
    finSum (Classical.choose x.property) (fun i => VecSpace.smul (x.val i) (basis i))
  have hphi_eq : ∀ (x : DirectSumQ) (N : Nat), (∀ i, N ≤ i → x.val i = 0) →
      phi x = finSum N (fun i => VecSpace.smul (x.val i) (basis i)) := by
    intro x N hN
    let N0 := Classical.choose x.property
    have hN0 := Classical.choose_spec x.property
    show finSum N0 _ = finSum N _
    rw [← hfinSum_ext x.val N0 (max N0 N) (Nat.le_max_left _ _) hN0,
        hfinSum_ext x.val N (max N0 N) (Nat.le_max_right _ _) hN]
  have hphi_add : ∀ x y : DirectSumQ, phi (x + y) = phi x + phi y := by
    intro x y
    obtain ⟨Nx, hNx⟩ := x.property
    obtain ⟨Ny, hNy⟩ := y.property
    let M := max Nx Ny
    have hMx : ∀ i, M ≤ i → x.val i = 0 := fun i hi => hNx i (Nat.le_trans (Nat.le_max_left _ _) hi)
    have hMy : ∀ i, M ≤ i → y.val i = 0 := fun i hi => hNy i (Nat.le_trans (Nat.le_max_right _ _) hi)
    have hMxy : ∀ i, M ≤ i → (x + y).val i = 0 := fun i hi => by
      show x.val i + y.val i = 0; rw [hMx i hi, hMy i hi, Field.zero_add]
    rw [hphi_eq (x + y) M hMxy, hphi_eq x M hMx, hphi_eq y M hMy, ← AbGroup.finSum_add]
    exact AbGroup.finSum_congr (fun i _ => VecSpace.add_smul _ _ _)
  have hphi_inj : ∀ x y : DirectSumQ, phi x = phi y → x = y := by
    intro x y hxy
    obtain ⟨Nx, hNx⟩ := x.property
    obtain ⟨Ny, hNy⟩ := y.property
    let M := max Nx Ny
    have hMx : ∀ i, M ≤ i → x.val i = 0 := fun i hi => hNx i (Nat.le_trans (Nat.le_max_left _ _) hi)
    have hMy : ∀ i, M ≤ i → y.val i = 0 := fun i hi => hNy i (Nat.le_trans (Nat.le_max_right _ _) hi)
    rw [hphi_eq x M hMx, hphi_eq y M hMy] at hxy
    have hdiff : finSum M (fun i => VecSpace.smul (x.val i - y.val i) (basis i)) = 0 := by
      have h1 : finSum M (fun i => VecSpace.smul (x.val i) (basis i)) +
                -(finSum M (fun i => VecSpace.smul (y.val i) (basis i))) = 0 := by
        rw [hxy, AbGroup.add_neg]
      rw [AbGroup.neg_finSum, ← AbGroup.finSum_add] at h1
      rw [← h1]
      exact AbGroup.finSum_congr (fun i _ => by
        rw [Field.sub_eq, VecSpace.add_smul, VecSpace.neg_smul])
    have h0 := hbasis_ind M (fun i => x.val i - y.val i) hdiff
    apply Subtype.ext; funext i
    by_cases hi : i < M
    · have hsub0 := h0 i hi
      calc x.val i = (x.val i - y.val i) + y.val i := by
            rw [Field.sub_eq, Field.add_assoc, Field.add_comm (-(y.val i)), Field.add_neg, Field.add_zero]
        _ = 0 + y.val i := by rw [hsub0]
        _ = y.val i := Field.zero_add _
    · rw [hMx i (by omega), hMy i (by omega)]
  have hphi_surj : ∀ v : G, ∃ x : DirectSumQ, phi x = v := by
    intro v
    obtain ⟨K, c, hc⟩ := hbasis_span v
    let x : DirectSumQ := ⟨fun i => if i < K then c i else 0, ⟨K, fun i hi => by
      dsimp only; exact ite_eq_right (show ¬ (i < K) by omega)⟩⟩
    refine ⟨x, ?_⟩
    rw [hphi_eq x K (fun i hi => by dsimp only [x]; exact ite_eq_right (show ¬ (i < K) by omega)), hc]
    exact AbGroup.finSum_congr (fun i hi => by dsimp only [x]; rw [ite_eq_left hi])
  let psi : G → DirectSumQ := fun v => Classical.choose (hphi_surj v)
  have hright : ∀ v, phi (psi v) = v := fun v => Classical.choose_spec (hphi_surj v)
  have hleft : ∀ x, psi (phi x) = x := fun x => hphi_inj _ _ (hright (phi x))
  have hpsi_add : ∀ u v : G, psi (u + v) = psi u + psi v := fun u v =>
    hphi_inj _ _ (by rw [hright, hphi_add, hright, hright])
  exact ⟨⟨psi, phi, hright, hleft, hpsi_add⟩⟩

private theorem InF_alg.nsmul (n : Nat) {s : IntFPS} (hs : InF_alg s) :
    InF_alg (fun k => (n : Int) * s k) := by
  induction n with
  | zero =>
    have : (fun k => ((0 : Nat) : Int) * s k) = fun _ => 0 := funext fun _ => Int.zero_mul _
    rw [this]; exact InF_alg.zero
  | succ n ih =>
    have : (fun k => ((n + 1 : Nat) : Int) * s k) = fun k => (n : Int) * s k + s k :=
      funext fun k => by rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    rw [this]; exact ih.add hs

private theorem InF_alg.zsmul (c : Int) {s : IntFPS} (hs : InF_alg s) :
    InF_alg (fun k => c * s k) := by
  cases c with
  | ofNat n => exact hs.nsmul n
  | negSucc n =>
    have : (fun k => Int.negSucc n * s k) = fun k => -(((n + 1 : Nat) : Int) * s k) :=
      funext fun k => by rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.ofNat_one]
    rw [this]; exact (hs.nsmul (n + 1)).neg

private theorem InF_rat.nsmul (n : Nat) {s : IntFPS} (hs : InF_rat s) :
    InF_rat (fun k => (n : Int) * s k) := by
  induction n with
  | zero =>
    have : (fun k => ((0 : Nat) : Int) * s k) = fun _ => 0 := funext fun _ => Int.zero_mul _
    rw [this]; exact InF_rat.zero
  | succ n ih =>
    have : (fun k => ((n + 1 : Nat) : Int) * s k) = fun k => (n : Int) * s k + s k :=
      funext fun k => by rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    rw [this]; exact ih.add hs

private theorem InF_rat.zsmul (c : Int) {s : IntFPS} (hs : InF_rat s) :
    InF_rat (fun k => c * s k) := by
  cases c with
  | ofNat n => exact hs.nsmul n
  | negSucc n =>
    have : (fun k => Int.negSucc n * s k) = fun k => -(((n + 1 : Nat) : Int) * s k) :=
      funext fun k => by rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.ofNat_one]
    rw [this]; exact (hs.nsmul (n + 1)).neg

private theorem algQuot_nsmul (n : Nat) (x : F_alg) :
    AbGroup.nsmul (G := AlgQuot) n (Quotient.mk algSetoid x) =
    Quotient.mk algSetoid ⟨fun k => (n : Int) * x.val k, x.property.nsmul n⟩ := by
  induction n with
  | zero =>
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext k; simp [F_alg.zero]
  | succ n ih =>
    simp only [AbGroup.nsmul]
    rw [ih]
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext k
    simp only [F_alg.add, Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]

private theorem algQuot_zsmul (c : Int) (x : F_alg) :
    AbGroup.zsmul (G := AlgQuot) c (Quotient.mk algSetoid x) =
    Quotient.mk algSetoid ⟨fun k => c * x.val k, x.property.zsmul c⟩ := by
  cases c with
  | ofNat n => exact algQuot_nsmul n x
  | negSucc n =>
    show -(AbGroup.nsmul (G := AlgQuot) (n + 1) (Quotient.mk algSetoid x)) = _
    rw [algQuot_nsmul]
    apply congrArg (Quotient.mk algSetoid); apply Subtype.ext; funext k
    simp only [F_alg.neg, Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.ofNat_one]

private theorem ratQuot_nsmul (n : Nat) (x : F_rat) :
    AbGroup.nsmul (G := P_empty) n (Quotient.mk ratSetoid x) =
    Quotient.mk ratSetoid ⟨fun k => (n : Int) * x.val k, x.property.nsmul n⟩ := by
  induction n with
  | zero =>
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext k; simp [F_rat.zero]
  | succ n ih =>
    simp only [AbGroup.nsmul]
    rw [ih]
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext k
    simp only [F_rat.add, Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]

private theorem ratQuot_zsmul (c : Int) (x : F_rat) :
    AbGroup.zsmul (G := P_empty) c (Quotient.mk ratSetoid x) =
    Quotient.mk ratSetoid ⟨fun k => c * x.val k, x.property.zsmul c⟩ := by
  cases c with
  | ofNat n => exact ratQuot_nsmul n x
  | negSucc n =>
    show -(AbGroup.nsmul (G := P_empty) (n + 1) (Quotient.mk ratSetoid x)) = _
    rw [ratQuot_nsmul]
    apply congrArg (Quotient.mk ratSetoid); apply Subtype.ext; funext k
    simp only [F_rat.neg, Int.negSucc_eq, Int.neg_mul, Int.natCast_add, Int.ofNat_one]

private theorem inSubRat_to_inSubAlg {s : IntFPS} (h : InSubRat s) : InSubAlg s := by
  obtain ⟨d, f, p, hd, hf, hp, hsum⟩ := h
  exact ⟨d, f, p, hd.1, hf, hp.1, hsum⟩

/-- **Main Theorem 1** (Problem 2 of Alkauskas `arXiv:1609.09842`, first group):
    `\mathscr{F} / (D + \mathbb{Z}[x] + P) \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Q}`. -/
theorem alg_quotient_iso_directSumQ : Nonempty (AbGroupIso AlgQuot DirectSumQ) := by
  let e : Nat → AlgQuot := fun a =>
    Quotient.mk algSetoid ⟨fermatBasis a, (fermatBasis_inF_rat a).1⟩
  refine iso_directSumQ countable_algQuot ?_ ?_ e ?_
  · intro p hp g hg
    induction g using Quotient.ind with | _ x =>
    rw [algQuot_nsmul] at hg
    have hrel : InSubAlg (fun k => (p : Int) * x.val k - 0) := Quotient.exact hg
    have hmul : InSubAlg (fun k => (p : Int) * x.val k) := by
      have : (fun k => (p : Int) * x.val k) = fun k => (p : Int) * x.val k - 0 :=
        funext fun k => by omega
      rw [this]; exact hrel
    apply Quotient.sound
    show InSubAlg (fun k => x.val k - 0)
    have : (fun k => x.val k - 0) = x.val := funext fun k => by omega
    rw [this]
    exact torsion_free_alg_prime hp x.property.1 hmul
  · intro p hp g
    induction g using Quotient.ind with | _ x =>
    obtain ⟨t, ht, hsub⟩ := divisible_alg_prime hp x.property
    refine ⟨Quotient.mk algSetoid ⟨t, ht⟩, ?_⟩
    rw [algQuot_nsmul]
    apply Quotient.sound
    show InSubAlg (fun k => (p : Int) * t k - x.val k)
    have : (fun k => (p : Int) * t k - x.val k) = fun k => -(x.val k - (p : Int) * t k) :=
      funext fun k => by omega
    rw [this]; exact hsub.neg
  · intro K c hc
    have hmk : ∀ m, finSum m (fun i => AbGroup.zsmul (c i) (e i)) =
        Quotient.mk algSetoid ⟨fun n => finSum m (fun i => c i * fermatBasis i n), by
          induction m with
          | zero => exact InF_alg.zero
          | succ m ihm => exact ihm.add ((fermatBasis_inF_rat m).1.zsmul (c m))⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        show finSum m _ + AbGroup.zsmul (c m) (e m) = _
        rw [ihm, algQuot_zsmul]
        rfl
    rw [hmk K] at hc
    have hrel : InSubAlg (fun n => finSum K (fun i => c i * fermatBasis i n) - 0) := Quotient.exact hc
    have hsub : InSubAlg (fun n => finSum K (fun i => c i * fermatBasis i n)) := by
      have : (fun n => finSum K (fun i => c i * fermatBasis i n))
           = fun n => finSum K (fun i => c i * fermatBasis i n) - 0 := funext fun _ => by omega
      rw [this]; exact hrel
    exact fermatBasis_lin_indep K c hsub

/-- **Main Theorem 2** (Problem 2 of Alkauskas `arXiv:1609.09842`, explicitly named group):
    `\mathfrak{P}_\varnothing = \mathscr{F}_\varnothing / (D_\varnothing + \mathbb{Z}[x] + P_\varnothing) \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Q}`. -/
theorem rat_quotient_iso_directSumQ : Nonempty (AbGroupIso P_empty DirectSumQ) := by
  let e : Nat → P_empty := fun a => Quotient.mk ratSetoid ⟨fermatBasis a, fermatBasis_inF_rat a⟩
  refine iso_directSumQ countable_P_empty ?_ ?_ e ?_
  · intro p hp g hg
    induction g using Quotient.ind with | _ x =>
    rw [ratQuot_nsmul] at hg
    have hrel : InSubRat (fun k => (p : Int) * x.val k - 0) := Quotient.exact hg
    have hmul : InSubRat (fun k => (p : Int) * x.val k) := by
      have : (fun k => (p : Int) * x.val k) = fun k => (p : Int) * x.val k - 0 :=
        funext fun k => by omega
      rw [this]; exact hrel
    apply Quotient.sound
    show InSubRat (fun k => x.val k - 0)
    have : (fun k => x.val k - 0) = x.val := funext fun k => by omega
    rw [this]
    exact torsion_free_rat_prime hp x.property.2 hmul
  · intro p hp g
    induction g using Quotient.ind with | _ x =>
    obtain ⟨t, ht, hsub⟩ := divisible_rat_prime hp x.property
    refine ⟨Quotient.mk ratSetoid ⟨t, ht⟩, ?_⟩
    rw [ratQuot_nsmul]
    apply Quotient.sound
    show InSubRat (fun k => (p : Int) * t k - x.val k)
    have : (fun k => (p : Int) * t k - x.val k) = fun k => -(x.val k - (p : Int) * t k) :=
      funext fun k => by omega
    rw [this]; exact hsub.neg
  · intro K c hc
    have hmk : ∀ m, finSum m (fun i => AbGroup.zsmul (c i) (e i)) =
        Quotient.mk ratSetoid ⟨fun n => finSum m (fun i => c i * fermatBasis i n), by
          induction m with
          | zero => exact InF_rat.zero
          | succ m ihm => exact ihm.add ((fermatBasis_inF_rat m).zsmul (c m))⟩ := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        show finSum m _ + AbGroup.zsmul (c m) (e m) = _
        rw [ihm, ratQuot_zsmul]
        rfl
    rw [hmk K] at hc
    have hrel : InSubRat (fun n => finSum K (fun i => c i * fermatBasis i n) - 0) := Quotient.exact hc
    have hsub : InSubRat (fun n => finSum K (fun i => c i * fermatBasis i n)) := by
      have : (fun n => finSum K (fun i => c i * fermatBasis i n))
           = fun n => finSum K (fun i => c i * fermatBasis i n) - 0 := funext fun _ => by omega
      rw [this]; exact hrel
    exact fermatBasis_lin_indep K c (inSubRat_to_inSubAlg hsub)

/-! ## Section 9: Torsion Contrast in `\mathfrak{A}_\varnothing` (Theorem 3) -/

/-- The rational power series `T_m(x) = x / (1 - x)^{m+1} = \sum_{n=1}^\infty \binom{n+m-1}{m} x^n`. -/
def torsionSeries (m : Nat) : IntFPS :=
  fun n => if n = 0 then 0 else (choose (n + m - 1) m : Int)

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem fact_mul_choose (k n : Nat) :
    natFact k * choose (n + k) k = Nat.rec 1 (fun j ih => (n + j + 1) * ih) k := by
  induction k generalizing n with
  | zero => simp [natFact, choose]; rfl
  | succ k ih =>
    show ((k + 1) * natFact k) * choose (n + (k + 1)) (k + 1) =
         (n + k + 1) * Nat.rec 1 (fun j ih => (n + j + 1) * ih) k
    have hstep : (k + 1) * choose (n + (k + 1)) (k + 1) = (n + k + 1) * choose (n + k) k := by
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      exact succ_mul_choose (n + k) k
    calc ((k + 1) * natFact k) * choose (n + (k + 1)) (k + 1)
        = natFact k * ((k + 1) * choose (n + (k + 1)) (k + 1)) := by
          rw [Nat.mul_comm (k + 1), Nat.mul_assoc]
      _ = natFact k * ((n + k + 1) * choose (n + k) k) := by rw [hstep]
      _ = (n + k + 1) * (natFact k * choose (n + k) k) := by rw [Nat.mul_left_comm]
      _ = (n + k + 1) * Nat.rec 1 (fun j ih => (n + j + 1) * ih) k := by rw [ih n]

private theorem choose_isRat (m : Nat) :
    IsRat (ofIntFPS (fun n => (choose (n + m) m : Int))) := by
  let oneMinusX : FPS Q := fun n => if n = 0 then 1 else if n = 1 then -1 else 0
  let den1 : Poly Q := ⟨oneMinusX, 2, fun n hn => by
    dsimp only [oneMinusX]
    rw [ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n ≠ 1 by omega)]⟩
  have hden1_ne : den1 ≠ 0 := by
    intro h0
    have := congrArg (fun p : Poly Q => p.val 0) h0
    exact Field.zero_ne_one this.symm
  induction m with
  | zero =>
    let onePoly : Poly Q := ⟨fun n => if n = 0 then 1 else 0, 1, fun n hn => by
      dsimp only; exact ite_eq_right (show n ≠ 0 by omega)⟩
    refine ⟨onePoly, den1, hden1_ne, ?_⟩
    funext n
    show FPS.mul oneMinusX (ofIntFPS (fun k => (choose k 0 : Int))) n = if n = 0 then 1 else 0
    cases n with
    | zero =>
      simp only [FPS.mul, finSum, oneMinusX, ofIntFPS, choose, ↓reduceIte, Field.zero_add]
      exact Field.mul_one 1
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      unfold FPS.mul
      have htail : ∀ k, 2 ≤ k → k ≤ n + 2 →
          finSum k (fun i => oneMinusX i * ofIntFPS (fun j => (choose j 0 : Int)) (n + 1 - i)) =
          oneMinusX 0 * ofIntFPS (fun j => (choose j 0 : Int)) (n + 1) +
          oneMinusX 1 * ofIntFPS (fun j => (choose j 0 : Int)) n := by
        intro k hk hkn
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk2 : 2 ≤ k
          · show finSum k _ + oneMinusX k * _ = _
            have h0 : oneMinusX k = 0 := by
              dsimp only [oneMinusX]
              rw [ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega)]
            rw [ihk hk2 (by omega), h0, Field.zero_mul, Field.add_zero]
          · have : k = 1 := by omega
            subst this; simp [finSum, Field.zero_add]
      rw [htail (n + 2) (by omega) (Nat.le_refl _)]
      have hc : ∀ k, ofIntFPS (fun j => (choose j 0 : Int)) k = 1 := fun k => by
        simp [ofIntFPS, choose]; rfl
      rw [hc (n + 1), hc n]
      simp [oneMinusX, Field.one_mul, Field.neg_mul, Field.add_neg]
  | succ m ihm =>
    have hmul_eq : FPS.mul oneMinusX (ofIntFPS (fun n => (choose (n + (m + 1)) (m + 1) : Int)))
                 = ofIntFPS (fun n => (choose (n + m) m : Int)) := by
      funext n
      cases n with
      | zero =>
        simp [FPS.mul, finSum, oneMinusX, ofIntFPS, choose_self, Field.one_mul, Field.zero_add]
      | succ n =>
        unfold FPS.mul
        have htail : ∀ k, 2 ≤ k → k ≤ n + 2 →
            finSum k (fun i => oneMinusX i * ofIntFPS (fun j => (choose (j + (m + 1)) (m + 1) : Int)) (n + 1 - i))
            = ofIntFPS (fun j => (choose (j + (m + 1)) (m + 1) : Int)) (n + 1)
            + -(ofIntFPS (fun j => (choose (j + (m + 1)) (m + 1) : Int)) n) := by
          intro k hk hkn
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases hk2 : 2 ≤ k
            · show finSum k _ + oneMinusX k * _ = _
              have h0 : oneMinusX k = 0 := by
                dsimp only [oneMinusX]
                rw [ite_eq_right (show k ≠ 0 by omega), ite_eq_right (show k ≠ 1 by omega)]
              rw [ihk hk2 (by omega), h0, Field.zero_mul, Field.add_zero]
            · have : k = 1 := by omega
              subst this; simp [finSum, oneMinusX, Field.zero_add, Field.one_mul, Field.neg_mul]
        rw [htail (n + 2) (by omega) (Nat.le_refl _)]
        show Q.ofInt (choose (n + 1 + (m + 1)) (m + 1) : Int) + -(Q.ofInt (choose (n + (m + 1)) (m + 1) : Int))
           = Q.ofInt (choose (n + 1 + m) m : Int)
        have hpascal : choose (n + 1 + (m + 1)) (m + 1) = choose (n + 1 + m) m + choose (n + 1 + m) (m + 1) := by
          rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega]; rfl
        rw [hpascal, show n + 1 + m = n + (m + 1) by omega, ← Q.ofInt_neg, ← Q.ofInt_add]
        congr 1; omega
    obtain ⟨p, q, hq0, hqp⟩ := ihm
    refine ⟨p, q * den1, Poly.mul_ne_zero hq0 hden1_ne, ?_⟩
    show (q.val * oneMinusX) * (ofIntFPS (fun n => (choose (n + (m + 1)) (m + 1) : Int))) = p.val
    rw [FPS.mul_assoc]
    change q.val * FPS.mul oneMinusX (ofIntFPS (fun n => (choose (n + (m + 1)) (m + 1) : Int))) = p.val
    rw [hmul_eq]
    exact hqp

theorem torsionSeries_inF_rat {m : Nat} (hm : 1 ≤ m) : InF_rat (torsionSeries m) := by
  have hrat : IsRat (ofIntFPS (torsionSeries m)) := by
    obtain ⟨p, q, hq0, hqp⟩ := choose_isRat m
    obtain ⟨B, hB⟩ := p.property
    let xp : Poly Q := ⟨fun n => if n = 0 then 0 else p.val (n - 1), ⟨B + 1, fun n hn => by
      dsimp only
      rw [ite_eq_right (show n ≠ 0 by omega)]
      exact hB (n - 1) (by omega)⟩⟩
    refine ⟨xp, q, hq0, ?_⟩
    funext n
    cases n with
    | zero =>
      show FPS.mul q.val (ofIntFPS (torsionSeries m)) 0 = 0
      unfold FPS.mul
      simp only [finSum, torsionSeries, ofIntFPS, ↓reduceIte, Field.zero_add]
      exact Field.mul_zero _
    | succ n =>
      have h1 : (q.val * ofIntFPS (torsionSeries m)) (n + 1)
              = (q.val * ofIntFPS (fun k => (choose (k + m) m : Int))) n := by
        show finSum (n + 2) (fun i => q.val i * ofIntFPS (torsionSeries m) (n + 1 - i))
           = finSum (n + 1) (fun i => q.val i * ofIntFPS (fun k => (choose (k + m) m : Int)) (n - i))
        rw [finSum]
        have hz : ofIntFPS (torsionSeries m) (n + 1 - (n + 1)) = 0 := by
          rw [Nat.sub_self]; rfl
        rw [hz, Field.mul_zero, Field.add_zero]
        exact AbGroup.finSum_congr (fun i hi => by
          have hne : n + 1 - i ≠ 0 := by omega
          simp only [torsionSeries, ofIntFPS, hne, ↓reduceIte,
            show n + 1 - i + m - 1 = (n - i) + m by omega])
      rw [h1, hqp]
      show p.val n = if n + 1 = 0 then 0 else p.val (n + 1 - 1)
      simp
  have hferm : HasFermatProp (torsionSeries m) := by
    refine ⟨m + 1, fun p hp hpgt => ?_⟩
    have hprime_dvd_mul : ∀ {a b : Nat}, p ∣ a * b → p ∣ a ∨ p ∣ b := by
      intro a b hab
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
      · exact Or.inr ((show Nat.Coprime p a from h1).dvd_of_dvd_mul_left hab)
      · exact Or.inl (h1 ▸ Nat.gcd_dvd_right p a)
    have hp0 : p ≠ 0 := by omega
    simp only [torsionSeries, hp0, ↓reduceIte]
    have hfact := fact_mul_choose m (p - 1)
    rw [show p - 1 + m = p + m - 1 by omega] at hfact
    have hp_dvd_rhs : p ∣ Nat.rec 1 (fun j ih => (p - 1 + j + 1) * ih) m := by
      cases m with
      | zero => omega
      | succ m' =>
        have hstep : ∀ k, p ∣ Nat.rec 1 (fun j ih => (p - 1 + j + 1) * ih) (k + 1) := by
          intro k; induction k with
          | zero =>
            show p ∣ (p - 1 + 0 + 1) * 1
            rw [Nat.mul_one, show p - 1 + 0 + 1 = p by omega]
            exact Nat.dvd_refl p
          | succ k ihk =>
            show p ∣ (p - 1 + (k + 1) + 1) * Nat.rec 1 (fun j ih => (p - 1 + j + 1) * ih) (k + 1)
            exact Nat.dvd_mul_left_of_dvd ihk _
        exact hstep m'
    rw [← hfact] at hp_dvd_rhs
    have hp_ndvd_fact : ¬ (p ∣ natFact m) := by
      have hgen : ∀ k, k < p → ¬ (p ∣ natFact k) := by
        intro k; induction k with
        | zero => intro _ hd; simp [natFact] at hd; have := hp.1; omega
        | succ k ihk =>
          intro hkp hd
          cases hprime_dvd_mul hd with
          | inl h1 =>
            have hle := Nat.le_of_dvd (Nat.succ_pos k) h1
            omega
          | inr h2 => exact ihk (by omega) h2
      exact hgen m (by omega)
    have hp_dvd_c : p ∣ choose (p + m - 1) m := by
      cases hprime_dvd_mul hp_dvd_rhs with
      | inl h1 => exact absurd h1 hp_ndvd_fact
      | inr h2 => exact h2
    obtain ⟨q, hq⟩ := hp_dvd_c
    exact ⟨(q : Int), by rw [hq, Int.natCast_mul]⟩
  exact ⟨⟨IsRat.toIsAlg hrat, hferm⟩, hrat⟩

private theorem aEmpty_nsmul (n : Nat) (x : F_rat) :
    AbGroup.nsmul (G := A_empty) n (Quotient.mk aRatSetoid x) =
    Quotient.mk aRatSetoid ⟨fun k => (n : Int) * x.val k, x.property.nsmul n⟩ := by
  induction n with
  | zero =>
    apply congrArg (Quotient.mk aRatSetoid); apply Subtype.ext; funext k; simp [F_rat.zero]
  | succ n ih =>
    simp only [AbGroup.nsmul]
    rw [ih]
    apply congrArg (Quotient.mk aRatSetoid); apply Subtype.ext; funext k
    simp only [F_rat.add, Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]

private theorem choose_succ_mul_ident :
    ∀ k a, (k + 1) * choose (a + k + 1) (k + 1) = (a + 1) * choose (a + k + 1) k := by
  have hc1 : ∀ a, choose a 1 = a := by
    intro a; induction a with
    | zero => rfl
    | succ a ih => show choose a 0 + choose a 1 = a + 1; rw [ih]; simp [choose]; omega
  intro k; induction k with
  | zero => intro a; simp [choose, hc1]; omega
  | succ k ihk =>
    intro a
    have h1 := succ_mul_choose (a + k + 1) (k + 1)
    have h2 := succ_mul_choose (a + k + 1) k
    have hmul : (k + 1) * ((k + 2) * choose (a + k + 2) (k + 2))
              = (k + 1) * ((a + 1) * choose (a + k + 2) (k + 1)) := by
      calc (k + 1) * ((k + 2) * choose (a + k + 2) (k + 2))
          = (k + 1) * ((a + k + 2) * choose (a + k + 1) (k + 1)) := by rw [h1]
        _ = (a + k + 2) * ((k + 1) * choose (a + k + 1) (k + 1)) := by rw [Nat.mul_left_comm]
        _ = (a + k + 2) * ((a + 1) * choose (a + k + 1) k) := by rw [ihk a]
        _ = (a + 1) * ((a + k + 2) * choose (a + k + 1) k) := by rw [Nat.mul_left_comm]
        _ = (a + 1) * ((k + 1) * choose (a + k + 2) (k + 1)) := by rw [← h2]
        _ = (k + 1) * ((a + 1) * choose (a + k + 2) (k + 1)) := by rw [Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

/-- **Main Theorem 3** (Torsion contrast in `\mathfrak{A}_\varnothing = \mathscr{F}_\varnothing / (D_\varnothing + \mathbb{Z}[x])`):
    For every integer `m ≥ 1`, the rational Fermat series `T_m(x) = x / (1 - x)^{m+1}` has
    **exact order `m`** in `\mathfrak{A}_\varnothing`. Thus quotienting by `P_\varnothing` is essential
    to eliminate torsion and obtain `\mathfrak{P}_\varnothing \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Q}`. -/
theorem A_empty_has_torsion_of_every_order (m : Nat) (hm : 1 ≤ m) :
    let x : A_empty := Quotient.mk aRatSetoid ⟨torsionSeries m, torsionSeries_inF_rat hm⟩
    AbGroup.nsmul m x = 0 ∧ ∀ d, 1 ≤ d → d < m → AbGroup.nsmul d x ≠ 0 := by
  intro x
  constructor
  · -- m * T_m = x * U_m' where U_m(x) = 1 / (1 - x)^m = ∑ C(n + m - 1, m - 1) x^n
    rw [aEmpty_nsmul]
    apply Quotient.sound
    show InSubA_rat (fun n => (m : Int) * torsionSeries m n - 0)
    let U : IntFPS := fun n => (choose (n + (m - 1)) (m - 1) : Int)
    have hUrat : IsRat (ofIntFPS U) := choose_isRat (m - 1)
    have hDrat : InD_rat (fun n => (n : Int) * U n) :=
      ⟨⟨U, IsRat.toIsAlg hUrat, fun _ => rfl⟩, by rw [ofIntFPS_xDeriv]; exact hUrat.xDeriv⟩
    refine ⟨fun n => (n : Int) * U n, fun _ => 0, hDrat, ⟨0, fun _ _ => rfl⟩, fun n => ?_⟩
    dsimp only
    rw [Int.add_zero, Int.sub_zero]
    cases n with
    | zero => simp [torsionSeries]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, torsionSeries, U]
      have hsc : m * choose (n + 1 + m - 1) m = (n + 1) * choose (n + 1 + (m - 1)) (m - 1) := by
        cases m with
        | zero => omega
        | succ m' =>
          rw [show n + 1 + (m' + 1) - 1 = n + m' + 1 by omega,
              show m' + 1 - 1 = m' by omega,
              show n + 1 + m' = n + m' + 1 by omega]
          exact choose_succ_mul_ident m' n
      have hcast : ((m * choose (n + 1 + m - 1) m : Nat) : Int)
                 = (((n + 1) * choose (n + 1 + (m - 1)) (m - 1) : Nat) : Int) := congrArg Int.ofNat hsc
      simpa only [Int.natCast_mul] using hcast
  · -- Exact order: for 1 ≤ d < m, d * T_m ∉ D_rat + Z[x]
    intro d hd1 hdm hd0
    rw [aEmpty_nsmul] at hd0
    have hrel : InSubA_rat (fun n => (d : Int) * torsionSeries m n - 0) := Quotient.exact hd0
    obtain ⟨ds, f, ⟨⟨U, _, hdU⟩, _⟩, ⟨df, hdf⟩, hsum⟩ := hrel
    let M := df + 1
    let n := M * natFact m
    have hn_ge : df ≤ n := by
      have hfpos := natFact_pos m
      have : M ≤ M * natFact m := Nat.le_mul_of_pos_right M hfpos
      omega
    have hn_pos : 0 < n := Nat.mul_pos (Nat.succ_pos df) (natFact_pos m)
    have hfn0 : f n = 0 := hdf n hn_ge
    have heqn := hsum n
    dsimp only at heqn
    rw [hfn0, Int.add_zero, Int.sub_zero, hdU n] at heqn
    simp only [torsionSeries, show n ≠ 0 by omega, ↓reduceIte] at heqn
    have hndvd : n ∣ d * choose (n + m - 1) m := by
      have : (n : Int) ∣ ((d * choose (n + m - 1) m : Nat) : Int) :=
        ⟨U n, by rw [Int.natCast_mul, heqn]⟩
      obtain ⟨q, hq⟩ := this
      refine ⟨q.natAbs, ?_⟩
      have hq_nonneg : 0 ≤ q := by
        have h1 : (0 : Int) ≤ (n : Int) * q := by rw [← hq]; omega
        have h2 : (0 : Int) < (n : Int) := by omega
        exact Classical.byContradiction fun hlt => by
          have : (n : Int) * q < 0 := Int.mul_neg_of_pos_of_neg h2 (by omega)
          omega
      have hq_eq : (q.natAbs : Int) = q := Int.natAbs_of_nonneg hq_nonneg
      rw [← hq_eq, ← Int.natCast_mul] at hq
      exact Int.ofNat.inj hq
    have hmc : m * choose (n + m - 1) m = n * choose (n + m - 1) (m - 1) := by
      cases m with
      | zero => omega
      | succ m' =>
        have h1 := choose_succ_mul_ident m' (n - 1)
        rw [show n - 1 + 1 = n by omega, show n - 1 + m' + 1 = n + (m' + 1) - 1 by omega] at h1
        exact h1
    have hmdvd : m ∣ d * choose (n + m - 1) (m - 1) := by
      obtain ⟨q, hq⟩ := hndvd
      refine ⟨q, ?_⟩
      have h1 : n * (d * choose (n + m - 1) (m - 1)) = n * (m * q) := by
        calc n * (d * choose (n + m - 1) (m - 1))
            = d * (n * choose (n + m - 1) (m - 1)) := by rw [Nat.mul_left_comm]
          _ = d * (m * choose (n + m - 1) m) := by rw [hmc]
          _ = m * (d * choose (n + m - 1) m) := by rw [Nat.mul_left_comm]
          _ = m * (n * q) := by rw [hq]
          _ = n * (m * q) := by rw [Nat.mul_left_comm]
      exact Nat.eq_of_mul_eq_mul_left hn_pos h1
    have hcong : choose (n + m - 1) (m - 1) % m = 1 % m := by
      have hf := fact_mul_choose (m - 1) n
      rw [show n + (m - 1) = n + m - 1 by omega] at hf
      have hprod_mod : ∀ k, Nat.rec 1 (fun j ih => (n + j + 1) * ih) k % natFact m = natFact k % natFact m := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          show ((n + k + 1) * Nat.rec 1 (fun j ih => (n + j + 1) * ih) k) % natFact m
             = ((k + 1) * natFact k) % natFact m
          rw [Nat.mul_mod, ihk, ← Nat.mul_mod]
          have hn_mod : (n + k + 1) % natFact m = (k + 1) % natFact m := by
            show (M * natFact m + (k + 1)) % natFact m = (k + 1) % natFact m
            rw [Nat.mul_comm, Nat.mul_add_mod]
          rw [Nat.mul_mod, hn_mod, ← Nat.mul_mod]
      have hmod_m : (natFact (m - 1) * choose (n + m - 1) (m - 1)) % (natFact (m - 1) * m)
                  = (natFact (m - 1) * 1) % (natFact (m - 1) * m) := by
        have hfm : natFact m = natFact (m - 1) * m := by
          cases m with
          | zero => omega
          | succ m' => simp [natFact, Nat.mul_comm]
        rw [← hfm, hf, hprod_mod (m - 1), Nat.mul_one]
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod_m
      exact Nat.eq_of_mul_eq_mul_left (natFact_pos (m - 1)) hmod_m
    have hmd : m ∣ d := by
      rw [Nat.dvd_iff_mod_eq_zero] at hmdvd ⊢
      rw [Nat.mul_mod, hcong, ← Nat.mul_mod, Nat.mul_one] at hmdvd
      exact hmdvd
    have hle := Nat.le_of_dvd (by omega) hmd
    omega

end FermatPropertyGroups

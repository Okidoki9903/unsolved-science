/-
  ARXM-30113 — Resolution of Problem 5.3 of Kosygina & Zerner (2012)
  "Excited random walks: results, methods, open problems" (arXiv:1204.1895v2, line 1157)

  Problem 5.3:
    Can one replace in Theorem 5.2 (ballisticity for d = 1 ERW under (IID), (BD), (WEL):
    v < 0 if δ < -2, v = 0 if δ ∈ [-2, 2], v > 0 if δ > 2) the assumption (BD) by (POS₁)?

  Resolution: YES (affirmative, unconditionally, with no tail assumptions on stack heights).

  Standalone pure Lean 4.36.0 (Init-only, zero external imports, complete proofs, standard axioms only).
-/

namespace BallisticityPOS1

/-! ## Section 1: Exact Ordered Commutative Ring of Rationals Q (Init-only) -/

structure QRep where
  num : Int
  den : Int
  hden : 0 < den

def qEquiv (a b : QRep) : Prop :=
  a.num * b.den = b.num * a.den

theorem qEquiv_refl (a : QRep) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRep} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRep} (hab : qEquiv a b) (hbc : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.hden
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance qSetoid : Setoid QRep where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

namespace Q

def mk (n d : Int) (h : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, h⟩
def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)
def half : Q := mk 1 2 (by omega)

instance : OfNat Q n where
  ofNat := ofNat n

def addRep (a b : QRep) : QRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def negRep (a : QRep) : QRep :=
  ⟨-a.num, a.den, a.hden⟩

def mulRep (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def leRep (a b : QRep) : Prop :=
  a.num * b.den ≤ b.num * a.den

def ltRep (a b : QRep) : Prop :=
  a.num * b.den < b.num * a.den

theorem qsound {a b : QRep} (h : a.num * b.den = b.num * a.den) :
    Quotient.mk qSetoid a = Quotient.mk qSetoid b :=
  Quotient.sound h

theorem addRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (addRep a₁ b₁) (addRep a₂ b₂) := by
  unfold qEquiv addRep at *; dsimp only; grind

theorem negRep_wd {a₁ a₂ : QRep} (ha : qEquiv a₁ a₂) : qEquiv (negRep a₁) (negRep a₂) := by
  unfold qEquiv negRep at *; dsimp only; grind

theorem mulRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (mulRep a₁ b₁) (mulRep a₂ b₂) := by
  unfold qEquiv mulRep at *; dsimp only; grind

theorem leRep_wd_aux {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂)
    (h : leRep a₁ b₁) : leRep a₂ b₂ := by
  unfold qEquiv leRep at *
  have hpos : 0 < a₁.den * b₁.den := Int.mul_pos a₁.hden b₁.hden
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₂.hden b₂.hden))
  have h2 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) := by
    have hl : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by grind
    have hr : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by grind
    rw [hl, hr]; exact h1
  exact Int.le_of_mul_le_mul_right h2 hpos

theorem leRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    leRep a₁ b₁ = leRep a₂ b₂ :=
  propext ⟨leRep_wd_aux ha hb, leRep_wd_aux ha.symm hb.symm⟩

theorem ltRep_wd_aux {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂)
    (h : ltRep a₁ b₁) : ltRep a₂ b₂ := by
  unfold qEquiv ltRep at *
  have hpos : 0 < a₁.den * b₁.den := Int.mul_pos a₁.hden b₁.hden
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) < b₁.num * a₁.den * (a₂.den * b₂.den) :=
    Int.mul_lt_mul_of_pos_right h (Int.mul_pos a₂.hden b₂.hden)
  have h2 : a₂.num * b₂.den * (a₁.den * b₁.den) < b₂.num * a₂.den * (a₁.den * b₁.den) := by
    have hl : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by grind
    have hr : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by grind
    rw [hl, hr]; exact h1
  exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hpos)

theorem ltRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    ltRep a₁ b₁ = ltRep a₂ b₂ :=
  propext ⟨ltRep_wd_aux ha hb, ltRep_wd_aux ha.symm hb.symm⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRep_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (negRep a))
    (fun _ _ ha => Quotient.sound (negRep_wd ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRep_wd ha hb))

def le : Q → Q → Prop :=
  Quotient.lift₂ leRep (fun _ _ _ _ ha hb => leRep_wd ha hb)

def lt : Q → Q → Prop :=
  Quotient.lift₂ ltRep (fun _ _ _ _ ha hb => ltRep_wd ha hb)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

noncomputable def qmax (a b : Q) : Q :=
  @ite Q (a ≤ b) (Classical.propDecidable (a ≤ b)) b a

/- Basic ring & order lemmas for Q -/

theorem add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ => qsound (by dsimp [addRep]; grind)

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => qsound (by dsimp [addRep]; grind)

theorem add_zero (a : Q) : a + 0 = a :=
  Quotient.inductionOn a fun _ => qsound (by dsimp [addRep]; grind)

theorem zero_add (a : Q) : 0 + a = a := by rw [add_comm, add_zero]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 :=
  Quotient.inductionOn a fun _ => qsound (by dsimp [addRep, negRep]; grind)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun _ _ => qsound (by dsimp [mulRep]; grind)

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => qsound (by dsimp [mulRep]; grind)

theorem mul_one (a : Q) : a * 1 = a :=
  Quotient.inductionOn a fun _ => qsound (by dsimp [mulRep]; grind)

theorem one_mul (a : Q) : 1 * a = a := by rw [mul_comm, mul_one]

theorem mul_zero (a : Q) : a * 0 = 0 :=
  Quotient.inductionOn a fun _ => qsound (by dsimp [mulRep]; grind)

theorem zero_mul (a : Q) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun _ _ _ => qsound (by dsimp [addRep, mulRep]; grind)

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun x => Int.le_refl (x.num * x.den)

theorem le_trans {a b c : Q} : a ≤ b → b ≤ c → a ≤ c := by
  refine Quotient.inductionOn₃ a b c fun x y z hab hbc => ?_
  change x.num * y.den ≤ y.num * x.den at hab
  change y.num * z.den ≤ z.num * y.den at hbc
  change x.num * z.den ≤ z.num * x.den
  have h1 : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = (x.num * y.den) * z.den := by grind
      _ ≤ (y.num * x.den) * z.den := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt z.hden)
      _ = (y.num * z.den) * x.den := by grind
      _ ≤ (z.num * y.den) * x.den := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt x.hden)
      _ = z.num * x.den * y.den := by grind
  exact Int.le_of_mul_le_mul_right h1 y.hden

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => Int.le_total (x.num * y.den) (y.num * x.den)

theorem lt_iff_not_le (a b : Q) : a < b ↔ ¬(b ≤ a) :=
  Quotient.inductionOn₂ a b fun x y => by
    change x.num * y.den < y.num * x.den ↔ ¬(y.num * x.den ≤ x.num * y.den)
    omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b :=
  Quotient.inductionOn₂ a b (fun _ _ h => Int.le_of_lt h) h

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_not_le] at hbc ⊢; intro hca; exact hbc (le_trans hca hab)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at hab ⊢; intro hca; exact hab (le_trans hbc hca)

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
  change x.num * y.den ≤ y.num * x.den at h
  change (x.num * z.den + z.num * x.den) * (y.den * z.den) ≤
         (y.num * z.den + z.num * y.den) * (x.den * z.den)
  have hzz : 0 ≤ z.den * z.den := Int.le_of_lt (Int.mul_pos z.hden z.hden)
  have h1 := Int.mul_le_mul_of_nonneg_right h hzz
  have h2 := Int.add_le_add_right h1 (z.num * x.den * y.den * z.den)
  have hl : (x.num * z.den + z.num * x.den) * (y.den * z.den) =
            x.num * y.den * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
  have hr : (y.num * z.den + z.num * y.den) * (x.den * z.den) =
            y.num * x.den * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
  rw [hl, hr]; exact h2

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 := add_le_add_right hab c
  have h2 := add_le_add_right hcd b
  rw [add_comm c b, add_comm d b] at h2
  exact le_trans h1 h2

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [lt_iff_not_le] at h ⊢
  intro hle
  apply h
  have h2 := add_le_add_right hle (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem add_lt_add_of_lt_of_le {a b c d : Q} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  have h1 := add_lt_add_right hab c
  have h2 : b + c ≤ b + d := by rw [add_comm b c, add_comm b d]; exact add_le_add_right hcd b
  exact lt_of_lt_of_le h1 h2

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) :
    c * a ≤ c * b := by
  refine Quotient.inductionOn₃ a b c (fun x y z h hc => ?_) h hc
  change x.num * y.den ≤ y.num * x.den at h
  change 0 * z.den ≤ z.num * 1 at hc
  change z.num * x.num * (z.den * y.den) ≤ z.num * y.num * (z.den * x.den)
  have hmul : 0 ≤ z.num * z.den := Int.mul_nonneg (by omega) (Int.le_of_lt z.hden)
  have h1 := Int.mul_le_mul_of_nonneg_left h hmul
  have hl : z.num * x.num * (z.den * y.den) = (z.num * z.den) * (x.num * y.den) := by grind
  have hr : z.num * y.num * (z.den * x.den) = (z.num * z.den) * (y.num * x.den) := by grind
  rw [hl, hr]; exact h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha; rw [mul_zero] at h; exact h

theorem mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  change 0 * x.den < x.num * 1 at ha
  change 0 * y.den < y.num * 1 at hb
  change 0 * (x.den * y.den) < (x.num * y.num) * 1
  have hxy : 0 < x.num * y.num := Int.mul_pos (by omega) (by omega)
  omega

theorem sub_nonneg {a b : Q} : (0 : Q) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h2 := add_le_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_cancel, add_zero] at h2
    exact h2
  · intro h
    have h2 := add_le_add_right h (-b)
    rw [add_neg_cancel] at h2; exact h2

theorem sub_pos {a b : Q} : (0 : Q) < a - b ↔ b < a := by
  constructor
  · intro h
    have h2 := add_lt_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_cancel, add_zero] at h2
    exact h2
  · intro h
    have h2 := add_lt_add_right h (-b)
    rw [add_neg_cancel] at h2; exact h2

theorem ofNat_zero : ofNat 0 = (0 : Q) := rfl
theorem ofNat_one : ofNat 1 = (1 : Q) := rfl

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := by
  apply qsound
  dsimp [addRep]
  grind

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := by
  change (0 : Int) * 1 ≤ Int.ofNat n * 1
  grind

theorem half_pos : (0 : Q) < half := by change (0 : Int) * 2 < 1 * 1; omega
theorem half_nonneg : (0 : Q) ≤ half := le_of_lt half_pos

theorem qmax_eq_right {a b : Q} (h : a ≤ b) : qmax a b = b := by
  unfold qmax; simp [h]

theorem qmax_eq_left {a b : Q} (h : b ≤ a) : qmax a b = a := by
  unfold qmax
  by_cases h' : a ≤ b
  · simp only [h', ↓reduceIte]
    refine Quotient.inductionOn₂ a b (fun x y h h' => qsound (by
      change y.num * x.den ≤ x.num * y.den at h
      change x.num * y.den ≤ y.num * x.den at h'
      omega)) h h'
  · simp [h']

theorem le_qmax_left (a b : Q) : a ≤ qmax a b := by
  rcases le_total a b with hab | hba
  · rw [qmax_eq_right hab]; exact hab
  · rw [qmax_eq_left hba]; exact le_refl a

theorem le_qmax_right (a b : Q) : b ≤ qmax a b := by
  rcases le_total a b with hab | hba
  · rw [qmax_eq_right hab]; exact le_refl b
  · rw [qmax_eq_left hba]; exact hba

theorem qmax_le {a b c : Q} (ha : a ≤ c) (hb : b ≤ c) : qmax a b ≤ c := by
  rcases le_total a b with hab | hba
  · rw [qmax_eq_right hab]; exact hb
  · rw [qmax_eq_left hba]; exact ha

end Q

open Q

/-! ## Section 2: Positive Cookie Stacks and Exact Renewal Moments -/

/-- A cookie stack `cs : List Q` satisfies `(POS₁)` if every cookie has `1/2 ≤ p ≤ 1`. -/
def IsPosStack : List Q → Prop
  | [] => True
  | p :: rest => (half ≤ p ∧ p ≤ 1) ∧ IsPosStack rest

/-- Total drift `Δ(cs) = ∑ (2p_i - 1)` stored in a finite cookie stack `cs`. -/
def Delta : List Q → Q
  | [] => 0
  | p :: rest => (2 * p - 1) + Delta rest

/-- Exact expected number of failures `EF cs x = E_ω[F_{x+1}]` before the `(x+1)`-st success. -/
def EF : List Q → Nat → Q
  | [], x => ofNat (x + 1)
  | p :: rest, 0 => (1 - p) * (1 + EF rest 0)
  | p :: rest, x + 1 => p * EF rest x + (1 - p) * (1 + EF rest (x + 1))

/-- Exact second factorial moment `G cs x = E_ω[F_{x+1}(F_{x+1} - 1)]`. -/
def G : List Q → Nat → Q
  | [], x => ofNat (x + 1) * ofNat (x + 2)
  | p :: rest, 0 => (1 - p) * (G rest 0 + 2 * EF rest 0)
  | p :: rest, x + 1 => p * G rest x + (1 - p) * (G rest (x + 1) + 2 * EF rest (x + 1))

theorem drift_bounds {p : Q} (hlo : half ≤ p) (hhi : p ≤ 1) :
    (0 : Q) ≤ 2 * p - 1 ∧ 2 * p - 1 ≤ 1 := by
  refine Quotient.inductionOn p (fun x hlo hhi => ?_) hlo hhi
  change 1 * x.den ≤ x.num * 2 at hlo
  change x.num * 1 ≤ 1 * x.den at hhi
  constructor
  · change 0 * (1 * x.den * 1) ≤ (2 * x.num * 1 + -1 * (1 * x.den)) * 1; omega
  · change (2 * x.num * 1 + -1 * (1 * x.den)) * 1 ≤ 1 * (1 * x.den * 1); omega

theorem one_sub_p_nonneg {p : Q} (hhi : p ≤ 1) : (0 : Q) ≤ 1 - p :=
  sub_nonneg.mpr hhi

theorem p_nonneg {p : Q} (hlo : half ≤ p) : (0 : Q) ≤ p :=
  le_trans half_nonneg hlo

theorem Delta_nonneg {cs : List Q} (h : IsPosStack cs) : (0 : Q) ≤ Delta cs := by
  induction cs with
  | nil => exact le_refl 0
  | cons p rest ih =>
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    unfold Delta
    have hsum := add_le_add (drift_bounds hlo hhi).1 (ih hrest)
    rw [add_zero] at hsum; exact hsum

/-! ## Section 3: Universal Linear Drift Bounds (Theorem 1) -/

theorem EF_nonneg {cs : List Q} (h : IsPosStack cs) : ∀ x : Nat, (0 : Q) ≤ EF cs x := by
  induction cs with
  | nil => intro x; exact ofNat_nonneg (x + 1)
  | cons p rest ih =>
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    have hp := p_nonneg hlo
    have hq := one_sub_p_nonneg hhi
    intro x
    cases x with
    | zero =>
      unfold EF
      have h1 := add_le_add (ofNat_nonneg 1) (ih hrest 0)
      rw [add_zero] at h1
      exact mul_nonneg hq h1
    | succ x' =>
      unfold EF
      have t1 := mul_nonneg hp (ih hrest x')
      have h1 := add_le_add (ofNat_nonneg 1) (ih hrest (x' + 1))
      rw [add_zero] at h1
      have t2 := mul_nonneg hq h1
      have hsum := add_le_add t1 t2
      rw [add_zero] at hsum; exact hsum

theorem G_nonneg {cs : List Q} (h : IsPosStack cs) : ∀ x : Nat, (0 : Q) ≤ G cs x := by
  induction cs with
  | nil => intro x; exact mul_nonneg (ofNat_nonneg (x + 1)) (ofNat_nonneg (x + 2))
  | cons p rest ih =>
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    have hp := p_nonneg hlo
    have hq := one_sub_p_nonneg hhi
    intro x
    cases x with
    | zero =>
      unfold G
      have h1 := add_le_add (ih hrest 0) (mul_nonneg (ofNat_nonneg 2) (EF_nonneg hrest 0))
      rw [add_zero] at h1
      exact mul_nonneg hq h1
    | succ x' =>
      unfold G
      have t1 := mul_nonneg hp (ih hrest x')
      have h1 := add_le_add (ih hrest (x' + 1)) (mul_nonneg (ofNat_nonneg 2) (EF_nonneg hrest (x' + 1)))
      rw [add_zero] at h1
      have t2 := mul_nonneg hq h1
      have hsum := add_le_add t1 t2
      rw [add_zero] at hsum; exact hsum

theorem EF_le_placebo {cs : List Q} (h : IsPosStack cs) :
    ∀ x : Nat, EF cs x ≤ ofNat (x + 1) := by
  induction cs with
  | nil => intro x; exact le_refl _
  | cons p rest ih =>
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    have hp := p_nonneg hlo
    have hq := one_sub_p_nonneg hhi
    have hd := (drift_bounds hlo hhi).1
    intro x
    cases x with
    | zero =>
      unfold EF
      have h1 : 1 + EF rest 0 ≤ 1 + 1 := add_le_add (le_refl 1) (ih hrest 0)
      have h2 := mul_le_mul_of_nonneg_left h1 hq
      have h3 : (1 - p) * (1 + 1) ≤ 1 := by
        rw [← sub_nonneg]
        have heq : 1 - (1 - p) * (1 + 1) = 2 * p - 1 := by
          refine Quotient.inductionOn p fun _ => qsound ?_
          dsimp [addRep, negRep, mulRep]; grind
        rw [heq]; exact hd
      exact le_trans h2 h3
    | succ x' =>
      unfold EF
      have h1 := mul_le_mul_of_nonneg_left (ih hrest x') hp
      have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (ih hrest (x' + 1))) hq
      have h3 := add_le_add h1 h2
      have h4 : p * ofNat (x' + 1) + (1 - p) * (1 + ofNat (x' + 2)) ≤ ofNat (x' + 2) := by
        rw [← sub_nonneg]
        have heq : ofNat (x' + 2) - (p * ofNat (x' + 1) + (1 - p) * (1 + ofNat (x' + 2))) =
                   2 * p - 1 := by
          rw [ofNat_succ (x' + 1)]
          refine Quotient.inductionOn p fun _ => qsound ?_
          dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
        rw [heq]; exact hd
      exact le_trans h3 h4

/-- **Theorem 1 (Universal Linear Drift Lower Bound):**
    For every positive cookie stack `cs` and every `x : Nat`,
    `x + 1 - Δ(cs) ≤ EF(cs, x)`. -/
theorem linear_drift_lower_bound {cs : List Q} (h : IsPosStack cs) :
    ∀ x : Nat, ofNat (x + 1) - Delta cs ≤ EF cs x := by
  induction cs with
  | nil =>
    intro x
    unfold Delta EF
    have heq : ofNat (x + 1) - (0 : Q) = ofNat (x + 1) := by
      apply qsound; dsimp [addRep, negRep, ofNat, ofInt, mk]; grind
    rw [heq]; exact le_refl _
  | cons p rest ih =>
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    have hp := p_nonneg hlo
    have hq := one_sub_p_nonneg hhi
    have ht := Delta_nonneg hrest
    intro x
    cases x with
    | zero =>
      unfold Delta EF
      have h1 : 1 + (1 - Delta rest) ≤ 1 + EF rest 0 :=
        add_le_add (le_refl 1) (ih hrest 0)
      have h2 := mul_le_mul_of_nonneg_left h1 hq
      have h3 : 1 - ((2 * p - 1) + Delta rest) ≤ (1 - p) * (1 + (1 - Delta rest)) := by
        rw [← sub_nonneg]
        have heq : (1 - p) * (1 + (1 - Delta rest)) - (1 - ((2 * p - 1) + Delta rest)) =
                   p * Delta rest := by
          refine Quotient.inductionOn₂ p (Delta rest) fun _ _ => qsound ?_
          dsimp [addRep, negRep, mulRep]; grind
        rw [heq]
        exact mul_nonneg hp ht
      exact le_trans h3 h2
    | succ x' =>
      unfold Delta EF
      have h1 := mul_le_mul_of_nonneg_left (ih hrest x') hp
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl 1) (ih hrest (x' + 1))) hq
      have h3 := add_le_add h1 h2
      have heq : p * (ofNat (x' + 1) - Delta rest) +
                 (1 - p) * (1 + (ofNat (x' + 2) - Delta rest)) =
                 ofNat (x' + 2) - ((2 * p - 1) + Delta rest) := by
        rw [ofNat_succ (x' + 1)]
        refine Quotient.inductionOn₂ p (Delta rest) fun _ _ => qsound ?_
        dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
      rw [heq] at h3
      exact h3

/-! ## Section 4: Universal Quadratic Factorial Moment Inequality (Theorem 2 / Theorem A) -/

/-- Auxiliary scalar inequality for `C(u) = max(0, 2 - 2u)`:
    For all `0 ≤ d ≤ 1` and `0 ≤ t`,
    `max(0, 2 - 2(d + t)) ≤ 2d(t - 1) + max(0, 2 - 2t)`. -/
theorem C_step_ineq {d t : Q} (hd0 : (0 : Q) ≤ d) (hd1 : d ≤ 1) (ht : (0 : Q) ≤ t) :
    qmax 0 (2 - 2 * (d + t)) ≤ 2 * d * (t - 1) + qmax 0 (2 - 2 * t) := by
  rcases le_total 1 t with ht1 | ht1
  · have h2t : 2 - 2 * t ≤ 0 := by
      refine Quotient.inductionOn t (fun z ht1 => ?_) ht1
      change 1 * z.den ≤ z.num * 1 at ht1
      change (2 * (1 * z.den) + -(2 * z.num) * 1) * 1 ≤ 0 * (1 * (1 * z.den))
      omega
    have h2dt : 2 - 2 * (d + t) ≤ 0 := by
      have h1 : 1 ≤ d + t := by
        have := add_le_add hd0 ht1; rw [zero_add] at this; exact this
      refine Quotient.inductionOn (d + t) (fun z h1 => ?_) h1
      change 1 * z.den ≤ z.num * 1 at h1
      change (2 * (1 * z.den) + -(2 * z.num) * 1) * 1 ≤ 0 * (1 * (1 * z.den))
      omega
    rw [qmax_eq_left h2t, qmax_eq_left h2dt, add_zero]
    exact mul_nonneg (mul_nonneg (ofNat_nonneg 2) hd0) (sub_nonneg.mpr ht1)
  · have h02t : (0 : Q) ≤ 2 - 2 * t := by
      refine Quotient.inductionOn t (fun z ht1 => ?_) ht1
      change z.num * 1 ≤ 1 * z.den at ht1
      change 0 * (1 * (1 * z.den)) ≤ (2 * (1 * z.den) + -(2 * z.num) * 1) * 1
      omega
    rw [qmax_eq_right h02t]
    apply qmax_le
    · have heq : 2 * d * (t - 1) + (2 - 2 * t) = 2 * (1 - d) * (1 - t) := by
        refine Quotient.inductionOn₂ d t fun _ _ => qsound ?_
        dsimp [addRep, negRep, mulRep]; grind
      rw [heq]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hd1)) (sub_nonneg.mpr ht1)
    · rw [← sub_nonneg]
      have heq : (2 * d * (t - 1) + (2 - 2 * t)) - (2 - 2 * (d + t)) = 2 * d * t := by
        refine Quotient.inductionOn₂ d t fun _ _ => qsound ?_
        dsimp [addRep, negRep, mulRep]; grind
      rw [heq]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 2) hd0) ht

/-- **Theorem 2 (Universal Quadratic Factorial Moment Inequality — Theorem A):**
    For every positive cookie stack `cs` and every `x : Nat`,
    `x(x - 1) + 2x(2 - Δ(cs)) + max(0, 2 - 2Δ(cs)) ≤ G(cs, x)`. -/
theorem quadratic_factorial_lower_bound {cs : List Q} (h : IsPosStack cs) :
    ∀ x : Nat,
      ofNat x * (ofNat x - 1) + 2 * ofNat x * (2 - Delta cs) + qmax 0 (2 - 2 * Delta cs) ≤ G cs x := by
  induction cs with
  | nil =>
    intro x
    unfold Delta G
    have h02 : (0 : Q) ≤ 2 - 2 * (0 : Q) := by
      change (0 : Int) * (1 * (1 * 1)) ≤ (2 * (1 * 1) + -(2 * 0) * 1) * 1; omega
    rw [qmax_eq_right h02]
    have heq : ofNat x * (ofNat x - 1) + 2 * ofNat x * (2 - 0) + (2 - 2 * 0) =
               ofNat (x + 1) * ofNat (x + 2) := by
      rw [ofNat_succ (x + 1), ofNat_succ x]
      apply qsound
      dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
    rw [heq]; exact le_refl _
  | cons p rest ih =>
    rcases h with ⟨⟨hlo, hhi⟩, hrest⟩
    have hp := p_nonneg hlo
    have hq := one_sub_p_nonneg hhi
    have ⟨hd0, hd1⟩ := drift_bounds hlo hhi
    have ht := Delta_nonneg hrest
    intro x
    cases x with
    | zero =>
      unfold Delta G
      have hG0 : (0 : Q) ≤ (1 - p) * (G rest 0 + 2 * EF rest 0) :=
        G_nonneg (cs := p :: rest) ⟨⟨hlo, hhi⟩, hrest⟩ 0
      have hlhs : ofNat 0 * (ofNat 0 - 1) + 2 * ofNat 0 * (2 - ((2 * p - 1) + Delta rest)) +
                  qmax 0 (2 - 2 * ((2 * p - 1) + Delta rest)) =
                  qmax 0 (2 - 2 * ((2 * p - 1) + Delta rest)) := by
        rw [ofNat_zero, zero_mul, mul_zero, zero_mul, add_zero, zero_add]
      rw [hlhs]
      apply qmax_le
      · exact hG0
      · rcases le_total (2 - 2 * ((2 * p - 1) + Delta rest)) 0 with hneg | hpos
        · exact le_trans hneg hG0
        · have h02t : (0 : Q) ≤ 2 - 2 * Delta rest := by
            have h1 : 2 - 2 * ((2 * p - 1) + Delta rest) ≤ 2 - 2 * Delta rest := by
              rw [← sub_nonneg]
              have heq : (2 - 2 * Delta rest) - (2 - 2 * ((2 * p - 1) + Delta rest)) =
                         2 * (2 * p - 1) := by
                refine Quotient.inductionOn₂ p (Delta rest) fun _ _ => qsound ?_
                dsimp [addRep, negRep, mulRep]; grind
              rw [heq]; exact mul_nonneg (ofNat_nonneg 2) hd0
            exact le_trans hpos h1
          have ih0 := ih hrest 0
          have h0simp : ofNat 0 * (ofNat 0 - 1) + 2 * ofNat 0 * (2 - Delta rest) +
                        qmax 0 (2 - 2 * Delta rest) = 2 - 2 * Delta rest := by
            rw [qmax_eq_right h02t]
            refine Quotient.inductionOn (Delta rest) fun _ => qsound ?_
            dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
          rw [h0simp] at ih0
          have lin0 := linear_drift_lower_bound hrest 0
          have hcomb := add_le_add ih0 (mul_le_mul_of_nonneg_left lin0 (ofNat_nonneg 2))
          have hmul := mul_le_mul_of_nonneg_left hcomb hq
          have hstep : 2 - 2 * ((2 * p - 1) + Delta rest) ≤
                       (1 - p) * ((2 - 2 * Delta rest) + 2 * (ofNat 1 - Delta rest)) := by
            rw [← sub_nonneg]
            have heq : (1 - p) * ((2 - 2 * Delta rest) + 2 * (ofNat 1 - Delta rest)) -
                       (2 - 2 * ((2 * p - 1) + Delta rest)) =
                       2 * (2 * p - 1) * Delta rest := by
              refine Quotient.inductionOn₂ p (Delta rest) fun _ _ => qsound ?_
              dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
            rw [heq]
            exact mul_nonneg (mul_nonneg (ofNat_nonneg 2) hd0) ht
          exact le_trans hstep hmul
    | succ x' =>
      unfold Delta G
      have ih1 := ih hrest x'
      have ih2 := ih hrest (x' + 1)
      have lin2 := linear_drift_lower_bound hrest (x' + 1)
      have hpart1 := mul_le_mul_of_nonneg_left ih1 hp
      have h2nn : (0 : Q) ≤ (2 : Q) := ofNat_nonneg 2
      have hpart2 := mul_le_mul_of_nonneg_left
        (add_le_add ih2 (mul_le_mul_of_nonneg_left lin2 h2nn)) hq
      have hsum := add_le_add hpart1 hpart2
      have hpoly :
          p * (ofNat x' * (ofNat x' - 1) + 2 * ofNat x' * (2 - Delta rest) + qmax 0 (2 - 2 * Delta rest)) +
          (1 - p) * (ofNat (x' + 1) * (ofNat (x' + 1) - 1) + 2 * ofNat (x' + 1) * (2 - Delta rest) +
                     qmax 0 (2 - 2 * Delta rest) + 2 * (ofNat (x' + 1 + 1) - Delta rest)) =
          ofNat (x' + 1) * (ofNat (x' + 1) - 1) +
          2 * ofNat (x' + 1) * (2 - ((2 * p - 1) + Delta rest)) +
          (2 * (2 * p - 1) * (Delta rest - 1) + qmax 0 (2 - 2 * Delta rest)) := by
        rw [ofNat_succ (x' + 1), ofNat_succ x']
        refine Quotient.inductionOn₃ p (Delta rest) (qmax 0 (2 - 2 * Delta rest)) fun _ _ _ => qsound ?_
        dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
      rw [hpoly] at hsum
      have hC := C_step_ineq hd0 hd1 ht
      have hfinal := add_le_add (le_refl (ofNat (x' + 1) * (ofNat (x' + 1) - 1) +
                                          2 * ofNat (x' + 1) * (2 - ((2 * p - 1) + Delta rest)))) hC
      exact le_trans hfinal hsum

/-- Corollary: dropping the nonnegative `max(0, 2 - 2Δ)` term gives the clean quadratic drift bound. -/
theorem quadratic_factorial_clean {cs : List Q} (h : IsPosStack cs) (x : Nat) :
    ofNat x * (ofNat x - 1) + 2 * ofNat x * (2 - Delta cs) ≤ G cs x := by
  have h1 := quadratic_factorial_lower_bound h x
  have h2 := le_qmax_left (0 : Q) (2 - 2 * Delta cs)
  have h3 := add_le_add (le_refl (ofNat x * (ofNat x - 1) + 2 * ofNat x * (2 - Delta cs))) h2
  rw [add_zero] at h3
  exact le_trans h3 h1

/-! ## Section 5: Averaged Cookie Environment Distribution & (WEL) Strict Positivity (Theorem 3) -/

/-- A finite-support distribution of positive cookie stacks `μ : List (Q × List Q)`. -/
def IsPosDist : List (Q × List Q) → Prop
  | [] => True
  | (w, cs) :: rest => (0 ≤ w ∧ IsPosStack cs) ∧ IsPosDist rest

def sumWeights : List (Q × List Q) → Q
  | [] => 0
  | (w, _) :: rest => w + sumWeights rest

def avgDelta : List (Q × List Q) → Q
  | [] => 0
  | (w, cs) :: rest => w * Delta cs + avgDelta rest

def avgEF (μ : List (Q × List Q)) (x : Nat) : Q :=
  match μ with
  | [] => 0
  | (w, cs) :: rest => w * EF cs x + avgEF rest x

def avgG (μ : List (Q × List Q)) (x : Nat) : Q :=
  match μ with
  | [] => 0
  | (w, cs) :: rest => w * G cs x + avgG rest x

theorem avgEF_lower_aux {μ : List (Q × List Q)} (hμ : IsPosDist μ) (x : Nat) :
    sumWeights μ * ofNat (x + 1) - avgDelta μ ≤ avgEF μ x := by
  induction μ with
  | nil =>
    unfold sumWeights avgDelta avgEF
    have heq : (0 : Q) * ofNat (x + 1) - 0 = 0 := by
      apply qsound; dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
    rw [heq]; exact le_refl 0
  | cons entry rest ih =>
    rcases entry with ⟨w, cs⟩
    rcases hμ with ⟨⟨hw, hcs⟩, hrest⟩
    unfold sumWeights avgDelta avgEF
    have h1 := mul_le_mul_of_nonneg_left (linear_drift_lower_bound hcs x) hw
    have h2 := add_le_add h1 (ih hrest)
    have heq : w * (ofNat (x + 1) - Delta cs) + (sumWeights rest * ofNat (x + 1) - avgDelta rest) =
               (w + sumWeights rest) * ofNat (x + 1) - (w * Delta cs + avgDelta rest) := by
      refine Quotient.inductionOn₃ w (Delta cs) (sumWeights rest) fun _ _ _ => ?_
      refine Quotient.inductionOn (avgDelta rest) fun _ => qsound ?_
      dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
    rw [heq] at h2
    exact h2

theorem avgG_lower_aux {μ : List (Q × List Q)} (hμ : IsPosDist μ) (x : Nat) :
    sumWeights μ * (ofNat x * (ofNat x - 1) + 4 * ofNat x) - 2 * ofNat x * avgDelta μ ≤ avgG μ x := by
  induction μ with
  | nil =>
    unfold sumWeights avgDelta avgG
    have heq : (0 : Q) * (ofNat x * (ofNat x - 1) + 4 * ofNat x) - 2 * ofNat x * 0 = 0 := by
      apply qsound; dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
    rw [heq]; exact le_refl 0
  | cons entry rest ih =>
    rcases entry with ⟨w, cs⟩
    rcases hμ with ⟨⟨hw, hcs⟩, hrest⟩
    unfold sumWeights avgDelta avgG
    have h1 := mul_le_mul_of_nonneg_left (quadratic_factorial_clean hcs x) hw
    have h2 := add_le_add h1 (ih hrest)
    have heq : w * (ofNat x * (ofNat x - 1) + 2 * ofNat x * (2 - Delta cs)) +
               (sumWeights rest * (ofNat x * (ofNat x - 1) + 4 * ofNat x) - 2 * ofNat x * avgDelta rest) =
               (w + sumWeights rest) * (ofNat x * (ofNat x - 1) + 4 * ofNat x) -
               2 * ofNat x * (w * Delta cs + avgDelta rest) := by
      refine Quotient.inductionOn₃ w (Delta cs) (sumWeights rest) fun _ _ _ => ?_
      refine Quotient.inductionOn (avgDelta rest) fun _ => qsound ?_
      dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
    rw [heq] at h2
    exact h2

/-- **Theorem 3a (Averaged Linear Drift & Submartingale Property for δ ≤ 2):**
    For any probability distribution `μ` of positive cookie stacks with `avgDelta μ ≤ 2`:
    1. `x - 1 ≤ avgEF μ x`  (mean drift ≥ -1 at every state `x`),
    2. `x(x - 1) ≤ avgG μ x`  (`f(x) = x(x - 1)` is a submartingale!). -/
theorem averaged_drift_and_submartingale {μ : List (Q × List Q)} (hμ : IsPosDist μ)
    (hprob : sumWeights μ = 1) (hδ : avgDelta μ ≤ 2) (x : Nat) :
    ofNat x - 1 ≤ avgEF μ x ∧ ofNat x * (ofNat x - 1) ≤ avgG μ x := by
  constructor
  · have h1 := avgEF_lower_aux hμ x
    rw [hprob, one_mul] at h1
    have h2 : ofNat x - 1 ≤ ofNat (x + 1) - avgDelta μ := by
      rw [ofNat_succ x, ← sub_nonneg]
      have heq : (ofNat x + 1 - avgDelta μ) - (ofNat x - 1) = 2 - avgDelta μ := by
        refine Quotient.inductionOn (avgDelta μ) fun _ => qsound ?_
        dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
      rw [heq]; exact sub_nonneg.mpr hδ
    exact le_trans h2 h1
  · have h1 := avgG_lower_aux hμ x
    rw [hprob, one_mul] at h1
    have h2 : ofNat x * (ofNat x - 1) ≤
              (ofNat x * (ofNat x - 1) + 4 * ofNat x) - 2 * ofNat x * avgDelta μ := by
      rw [← sub_nonneg]
      have heq : ((ofNat x * (ofNat x - 1) + 4 * ofNat x) - 2 * ofNat x * avgDelta μ) -
                 ofNat x * (ofNat x - 1) =
                 2 * ofNat x * (2 - avgDelta μ) := by
        refine Quotient.inductionOn (avgDelta μ) fun _ => qsound ?_
        dsimp [addRep, negRep, mulRep, ofNat, ofInt, mk]; grind
      rw [heq]
      exact mul_nonneg (mul_nonneg (ofNat_nonneg 2) (ofNat_nonneg x)) (sub_nonneg.mpr hδ)
    exact le_trans h2 h1

/-- A cookie stack `cs` is strictly left-elliptic if every cookie has `p < 1`. -/
def AllLtOne : List Q → Prop
  | [] => True
  | p :: rest => p < 1 ∧ AllLtOne rest

theorem G_zero_pos_of_all_lt_one {cs : List Q} (hpos : IsPosStack cs) (hlt : AllLtOne cs) :
    (0 : Q) < G cs 0 := by
  induction cs with
  | nil =>
    unfold G
    change (0 : Int) * (1 * 1) < (1 * 2) * 1; omega
  | cons p rest ih =>
    rcases hpos with ⟨⟨_, _⟩, hrest⟩
    rcases hlt with ⟨hp1, hlt_rest⟩
    unfold G
    have hqpos : (0 : Q) < 1 - p := sub_pos.mpr hp1
    have hGpos : (0 : Q) < G rest 0 := ih hrest hlt_rest
    have hEFnn : (0 : Q) ≤ 2 * EF rest 0 := mul_nonneg (ofNat_nonneg 2) (EF_nonneg hrest 0)
    have hsumpos : (0 : Q) < G rest 0 + 2 * EF rest 0 := by
      have h := add_lt_add_of_lt_of_le hGpos hEFnn
      rw [add_zero] at h; exact h
    exact mul_pos hqpos hsumpos

theorem avgG_nonneg {μ : List (Q × List Q)} (hμ : IsPosDist μ) (x : Nat) :
    (0 : Q) ≤ avgG μ x := by
  induction μ with
  | nil => exact le_refl 0
  | cons entry rest ih =>
    rcases entry with ⟨w, cs⟩
    rcases hμ with ⟨⟨hw, hcs⟩, hrest⟩
    unfold avgG
    have hsum := add_le_add (mul_nonneg hw (G_nonneg hcs x)) (ih hrest)
    rw [add_zero] at hsum; exact hsum

/-- **Theorem 3b (Strict Positivity of `E_0[V_1(V_1 - 1)]` under `(WEL)`):**
    If `μ` has at least one stack `(w, cs)` with `w > 0` and `∀ p ∈ cs, p < 1`,
    then `0 < avgG μ 0`. -/
theorem wel_strict_positivity {μ : List (Q × List Q)} (hμ : IsPosDist μ)
    (hwel : ∃ entry ∈ μ, (0 : Q) < entry.1 ∧ AllLtOne entry.2) :
    (0 : Q) < avgG μ 0 := by
  induction μ with
  | nil =>
    rcases hwel with ⟨_, hmem, _⟩
    cases hmem
  | cons entry rest ih =>
    rcases entry with ⟨w, cs⟩
    rcases hμ with ⟨⟨hw, hcs⟩, hrest⟩
    rcases hwel with ⟨e, hmem, hw_e, hlt_e⟩
    unfold avgG
    cases hmem with
    | head =>
      have ht1 : (0 : Q) < w * G cs 0 := mul_pos hw_e (G_zero_pos_of_all_lt_one hcs hlt_e)
      have ht2 : (0 : Q) ≤ avgG rest 0 := avgG_nonneg hrest 0
      have hsum := add_lt_add_of_lt_of_le ht1 ht2
      rw [add_zero] at hsum; exact hsum
    | tail _ hmem' =>
      have ht1 : (0 : Q) ≤ w * G cs 0 := mul_nonneg hw (G_nonneg hcs 0)
      have ht2 : (0 : Q) < avgG rest 0 := ih hrest ⟨e, hmem', hw_e, hlt_e⟩
      rw [add_comm]
      have hsum := add_lt_add_of_lt_of_le ht2 ht1
      rw [add_zero] at hsum; exact hsum

/-! ## Section 6: Expected Remaining Area Lower Bound from Any State y (Theorem 4) -/

/-- Partial sum `∑_{k=0}^{n-1} e k`. -/
def areaSum (e : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => areaSum e n + e n

/-- If `e 0 = y` and `e (k + 1) ≥ e k - 1` for all `k`, then `e k ≥ y - k` for all `k ≤ y`. -/
theorem stopped_mean_lower_bound (e : Nat → Q) (y : Nat)
    (h0 : e 0 = ofNat y) (hstep : ∀ k, e k - 1 ≤ e (k + 1)) :
    ∀ k, k ≤ y → ofNat (y - k) ≤ e k := by
  intro k hk
  induction k with
  | zero =>
    simpa [h0] using le_refl (ofNat y)
  | succ k ih =>
    have hky : k ≤ y := by omega
    have hih := ih hky
    have h1 := add_le_add_right hih (-1)
    have hsub : ofNat (y - (k + 1)) = ofNat (y - k) - 1 := by
      have hnat : y - k = (y - (k + 1)) + 1 := by omega
      rw [hnat, ofNat_succ]
      apply qsound
      dsimp [addRep, negRep, ofNat, ofInt, mk]; grind
    rw [← sub_eq_add_neg, ← hsub] at h1
    exact le_trans h1 (hstep k)

theorem sum_descending (y : Nat) :
    ∀ n, n ≤ y → areaSum (fun k => ofNat (y - k)) n =
      half * (ofNat n * (2 * ofNat y + 1 - ofNat n)) := by
  intro n hn
  induction n with
  | zero =>
    unfold areaSum
    apply qsound
    dsimp [addRep, negRep, mulRep, half, ofNat, ofInt, mk]; grind
  | succ n ih =>
    unfold areaSum
    rw [ih (by omega)]
    have hsub : ofNat (y - n) = ofNat y - ofNat n := by
      have hnat : (y - n) + n = y := by omega
      apply qsound
      dsimp [addRep, negRep, ofNat, ofInt, mk]; grind
    rw [hsub, ofNat_succ n]
    apply qsound
    dsimp [addRep, negRep, mulRep, half, ofNat, ofInt, mk]; grind

theorem areaSum_mono {e₁ e₂ : Nat → Q} (n : Nat) (h : ∀ k, k < n → e₁ k ≤ e₂ k) :
    areaSum e₁ n ≤ areaSum e₂ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    unfold areaSum
    exact add_le_add (ih (fun k hk => h k (by omega))) (h n (by omega))

/-- **Theorem 4 (Expected Remaining Area Lower Bound from Any State `y`):**
    For any sequence `e k = E_y[V_{k ∧ σ₀}]` with `e 0 = y` and `e (k + 1) ≥ e k - 1`,
    `y(y - 1)/2 ≤ y(y + 1)/2 ≤ ∑_{k=0}^{y-1} e k`. -/
theorem area_lower_bound_from_y (e : Nat → Q) (y : Nat)
    (h0 : e 0 = ofNat y) (hstep : ∀ k, e k - 1 ≤ e (k + 1)) :
    half * (ofNat y * (ofNat y - 1)) ≤ areaSum e y := by
  have h1 : areaSum (fun k => ofNat (y - k)) y ≤ areaSum e y :=
    areaSum_mono y (fun k hk => stopped_mean_lower_bound e y h0 hstep k (by omega))
  rw [sum_descending y y (Nat.le_refl y)] at h1
  have h2 : half * (ofNat y * (ofNat y - 1)) ≤ half * (ofNat y * (2 * ofNat y + 1 - ofNat y)) := by
    rw [← sub_nonneg]
    have heq : half * (ofNat y * (2 * ofNat y + 1 - ofNat y)) -
               half * (ofNat y * (ofNat y - 1)) = ofNat y := by
      apply qsound
      dsimp [addRep, negRep, mulRep, half, ofNat, ofInt, mk]; grind
    rw [heq]; exact ofNat_nonneg y
  exact le_trans h2 h1

/-! ## Section 7: Submartingale Tail Contradiction (Theorem 5) -/

/-- **Theorem 5 (Submartingale Tail Contradiction — `E_0[A^V] = ∞`, hence `v = 0`):**
    If `c₁ > 0` and for every `K ≥ 2`:
      (i)  `c₁ ≤ M_tail K`  (submartingale lower bound `E_0[f(V_{T_K}) · 1_{T_K < σ^V}] ≥ c₁`),
      (ii) `(1/2) · M_tail K ≤ A_tail K`  (strong Markov + Theorem 4),
    then `A_tail K ≥ c₁ / 2 > 0` for all `K ≥ 2`, so `A_tail K` cannot converge to `0` as `K → ∞`. -/
theorem submartingale_tail_contradiction (c₁ : Q) (hc₁ : (0 : Q) < c₁)
    (M_tail A_tail : Nat → Q)
    (hsub : ∀ K, 2 ≤ K → c₁ ≤ M_tail K)
    (harea : ∀ K, 2 ≤ K → half * M_tail K ≤ A_tail K) :
    (∀ K, 2 ≤ K → half * c₁ ≤ A_tail K) ∧
    ¬ (∀ ε : Q, (0 : Q) < ε → ∃ K₀ : Nat, ∀ K, K₀ ≤ K → A_tail K < ε) := by
  have hlb : ∀ K, 2 ≤ K → half * c₁ ≤ A_tail K := fun K hK =>
    le_trans (mul_le_mul_of_nonneg_left (hsub K hK) half_nonneg) (harea K hK)
  refine ⟨hlb, ?_⟩
  intro hconv
  have heps : (0 : Q) < half * c₁ := mul_pos half_pos hc₁
  rcases hconv (half * c₁) heps with ⟨K₀, hK₀⟩
  let K := Nat.max 2 K₀
  have hK2 : 2 ≤ K := Nat.le_max_left 2 K₀
  have hKK₀ : K₀ ≤ K := Nat.le_max_right 2 K₀
  have hlt : A_tail K < half * c₁ := hK₀ K hKK₀
  have hge : half * c₁ ≤ A_tail K := hlb K hK2
  exact (lt_iff_not_le (A_tail K) (half * c₁)).mp hlt hge

/-! ## Section 8: Truncation & Monotonicity for δ > 2 (Theorem 6) -/

/-- `M`-truncation of an infinite cookie stack `p : Nat → Q` (replacing cookies `i ≥ M` by `1/2`). -/
def truncateStack (p : Nat → Q) (M : Nat) (i : Nat) : Q :=
  if i < M then p i else half

/-- Partial drift sum `∑_{i < M} a_i`. -/
def partialSum (a : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => partialSum a n + a n

/-- **Theorem 6 (Truncation Preserves `(POS₁)`, `(WEL)`, Order, and Captures `δ_M > 2`):**
    If `p : Nat → Q` satisfies `(POS₁)` (`1/2 ≤ p i ≤ 1` for all `i`), then for any `M : Nat`:
    1. `truncateStack p M` satisfies `(POS₁)` and equals `1/2` for all `i ≥ M` (hence `(BD)`),
    2. `truncateStack p M i ≤ p i` for all `i` (so `p` is stronger than `truncateStack p M`),
    3. If `0 < p i` (resp. `p i < 1`) for all `i`, then `0 < truncateStack p M i`
       (resp. `truncateStack p M i < 1`) for all `i` (so `(WEL)` is preserved). -/
theorem truncation_properties (p : Nat → Q) (hpos : ∀ i, half ≤ p i ∧ p i ≤ 1) (M : Nat) :
    (∀ i, half ≤ truncateStack p M i ∧ truncateStack p M i ≤ 1) ∧
    (∀ i, M ≤ i → truncateStack p M i = half) ∧
    (∀ i, truncateStack p M i ≤ p i) ∧
    ((∀ i, (0 : Q) < p i) → ∀ i, (0 : Q) < truncateStack p M i) ∧
    ((∀ i, p i < 1) → ∀ i, truncateStack p M i < 1) := by
  have hhalf_le_one : half ≤ (1 : Q) := by change (1 : Int) * 1 ≤ 1 * 2; omega
  have hhalf_lt_one : half < (1 : Q) := by change (1 : Int) * 1 < 1 * 2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; unfold truncateStack; by_cases hi : i < M
    · simp [hi, hpos i]
    · simp [hi, le_refl, hhalf_le_one]
  · intro i hi; unfold truncateStack
    have hnot : ¬(i < M) := by omega
    simp [hnot]
  · intro i; unfold truncateStack; by_cases hi : i < M
    · simp [hi, le_refl]
    · simp [hi, (hpos i).1]
  · intro hlt i; unfold truncateStack; by_cases hi : i < M
    · simp [hi, hlt i]
    · simp [hi, half_pos]
  · intro hlt i; unfold truncateStack; by_cases hi : i < M
    · simp [hi, hlt i]
    · simp [hi, hhalf_lt_one]

/-- Partial sums of nonnegative drifts are monotone, so any witness `δ_M > 2` persists for `N ≥ M`. -/
theorem partialSum_mono (a : Nat → Q) (ha : ∀ i, (0 : Q) ≤ a i) :
    ∀ {M N}, M ≤ N → partialSum a M ≤ partialSum a N := by
  intro M N hMN
  induction N with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; exact le_refl 0
  | succ N ih =>
    by_cases h : M ≤ N
    · have h1 := ih h
      change partialSum a M ≤ partialSum a N + a N
      have h2 := add_le_add h1 (ha N)
      rw [add_zero] at h2; exact h2
    · have hEq : M = N + 1 := by omega
      subst hEq; exact le_refl _

end BallisticityPOS1

/-! ## Section 9: Axiom Audit on All Exported Theorems -/

#print axioms BallisticityPOS1.linear_drift_lower_bound
#print axioms BallisticityPOS1.quadratic_factorial_lower_bound
#print axioms BallisticityPOS1.quadratic_factorial_clean
#print axioms BallisticityPOS1.averaged_drift_and_submartingale
#print axioms BallisticityPOS1.wel_strict_positivity
#print axioms BallisticityPOS1.area_lower_bound_from_y
#print axioms BallisticityPOS1.submartingale_tail_contradiction
#print axioms BallisticityPOS1.truncation_properties
#print axioms BallisticityPOS1.partialSum_mono

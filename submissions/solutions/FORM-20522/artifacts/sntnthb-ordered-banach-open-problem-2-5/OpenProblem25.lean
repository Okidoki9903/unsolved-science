/-
  Resolution of Open Problem 2.5 (op:oc-norm) from:
  Jochen Glück, Increasing sequences in ordered Banach spaces - New theorems and open problems,
  Journal of Mathematical Analysis and Applications 551(2) (2025), 129694 (arXiv:2409.19768).

  Main Result (Open Problem 2.5 - Negative Resolution):
  There exists an ordered Banach space X (with a normal, generating cone) such that:
    (1) Every increasing net in X that has a supremum x in X is norm convergent to x;
    (2) X does NOT have the Levi property (fails the equivalent assertions of Theorem 2.1).
  Moreover, X contains an increasing order-bounded sequence that possesses distinct minimal
  upper bounds (hence no supremum), also resolving Glück's companion question in Section 2
  for ordered Banach spaces with a normal cone.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace OrderedBanachOpenProblem25

/-! ## Part 1: Rational Numbers `Q` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRaw

abbrev denInt (a : QRaw) : Int := (a.den : Int)

theorem denInt_pos (a : QRaw) : 0 < a.denInt := by
  unfold denInt; have := a.den_pos; omega

theorem denInt_nonneg (a : QRaw) : 0 ≤ a.denInt := by
  unfold denInt; have := a.den_pos; omega

theorem denInt_ne_zero (a : QRaw) : a.denInt ≠ 0 := by
  unfold denInt; have := a.den_pos; omega

def equiv (a b : QRaw) : Prop :=
  a.num * b.denInt = b.num * a.denInt

theorem equiv_refl (a : QRaw) : equiv a a := rfl

theorem equiv_symm {a b : QRaw} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : QRaw} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have h1 : a.num * c.denInt * b.denInt = c.num * a.denInt * b.denInt := by
    calc a.num * c.denInt * b.denInt
        = (a.num * b.denInt) * c.denInt := by
          rw [Int.mul_assoc, Int.mul_comm c.denInt b.denInt, ← Int.mul_assoc]
      _ = (b.num * a.denInt) * c.denInt := by rw [hab]
      _ = (b.num * c.denInt) * a.denInt := by
          rw [Int.mul_assoc, Int.mul_comm a.denInt c.denInt, ← Int.mul_assoc]
      _ = (c.num * b.denInt) * a.denInt := by rw [hbc]
      _ = c.num * a.denInt * b.denInt := by
          rw [Int.mul_assoc, Int.mul_comm b.denInt a.denInt, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right b.denInt_ne_zero h1

instance setoid : Setoid QRaw where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (n : Int) : QRaw := ⟨n, 1, Nat.zero_lt_one⟩
def zero : QRaw := ofInt 0
def one : QRaw := ofInt 1

def add (a b : QRaw) : QRaw :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRaw) : QRaw :=
  if h : a.num > 0 then
    ⟨a.denInt, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-a.denInt, (-a.num).toNat, by omega⟩
  else
    zero

def le (a b : QRaw) : Prop :=
  a.num * b.denInt ≤ b.num * a.denInt

def abs (a : QRaw) : QRaw :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

theorem denInt_mul (a b : QRaw) : (mul a b).denInt = a.denInt * b.denInt :=
  Int.natCast_mul a.den b.den

theorem denInt_add (a b : QRaw) : (add a b).denInt = a.denInt * b.denInt :=
  Int.natCast_mul a.den b.den

theorem add_equiv {a a' b b' : QRaw} (ha : equiv a a') (hb : equiv b b') :
    equiv (add a b) (add a' b') := by
  unfold equiv at *
  change (a.num * b.denInt + b.num * a.denInt) * (add a' b').denInt =
         (a'.num * b'.denInt + b'.num * a'.denInt) * (add a b).denInt
  rw [denInt_add, denInt_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * b.denInt * (a'.denInt * b'.denInt) =
            a'.num * b'.denInt * (a.denInt * b.denInt) := by
    calc a.num * b.denInt * (a'.denInt * b'.denInt)
        = (a.num * a'.denInt) * (b.denInt * b'.denInt) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm b.denInt a'.denInt]
      _ = (a'.num * a.denInt) * (b.denInt * b'.denInt) := by rw [ha]
      _ = a'.num * b'.denInt * (a.denInt * b.denInt) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_comm b.denInt b'.denInt, Int.mul_left_comm a.denInt b'.denInt]
  have h2 : b.num * a.denInt * (a'.denInt * b'.denInt) =
            b'.num * a'.denInt * (a.denInt * b.denInt) := by
    calc b.num * a.denInt * (a'.denInt * b'.denInt)
        = (b.num * b'.denInt) * (a.denInt * a'.denInt) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_comm a'.denInt b'.denInt, Int.mul_left_comm a.denInt b'.denInt]
      _ = (b'.num * b.denInt) * (a.denInt * a'.denInt) := by rw [hb]
      _ = b'.num * a'.denInt * (a.denInt * b.denInt) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_comm a.denInt a'.denInt, Int.mul_left_comm b.denInt a'.denInt,
              Int.mul_comm b.denInt a.denInt]
  rw [h1, h2]

theorem neg_equiv {a a' : QRaw} (ha : equiv a a') : equiv (neg a) (neg a') := by
  unfold equiv at *
  change (-a.num) * a'.denInt = (-a'.num) * a.denInt
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_equiv {a a' b b' : QRaw} (ha : equiv a a') (hb : equiv b b') :
    equiv (mul a b) (mul a' b') := by
  unfold equiv at *
  change (a.num * b.num) * (mul a' b').denInt = (a'.num * b'.num) * (mul a b).denInt
  rw [denInt_mul, denInt_mul]
  calc a.num * b.num * (a'.denInt * b'.denInt)
      = (a.num * a'.denInt) * (b.num * b'.denInt) := by
        simp only [Int.mul_assoc]; rw [Int.mul_left_comm b.num a'.denInt]
    _ = (a'.num * a.denInt) * (b'.num * b.denInt) := by rw [ha, hb]
    _ = a'.num * b'.num * (a.denInt * b.denInt) := by
        simp only [Int.mul_assoc]; rw [Int.mul_left_comm a.denInt b'.num]

theorem inv_equiv {a a' : QRaw} (ha : equiv a a') : equiv (inv a) (inv a') := by
  unfold equiv at ha
  have hda := a.denInt_pos
  have hda' := a'.denInt_pos
  unfold inv
  by_cases h1 : a.num > 0
  · have h1' : a'.num > 0 := by
      have hpos : 0 < a.num * a'.denInt := Int.mul_pos h1 hda'
      rw [ha] at hpos
      exact Classical.byContradiction fun hle => by
        have : a'.num ≤ 0 := by omega
        have : a'.num * a.denInt ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg this a.denInt_nonneg
        omega
    simp only [h1, h1', dite_true]
    show a.denInt * (a'.num.toNat : Int) = a'.denInt * (a.num.toNat : Int)
    have e1 : (a.num.toNat : Int) = a.num := by omega
    have e2 : (a'.num.toNat : Int) = a'.num := by omega
    rw [e1, e2, Int.mul_comm a.denInt a'.num, Int.mul_comm a'.denInt a.num, ha]
  · by_cases h2 : a.num < 0
    · have h1' : ¬ (a'.num > 0) := by
        intro hc
        have hpos : 0 < a'.num * a.denInt := Int.mul_pos hc hda
        have hneg : a.num * a'.denInt < 0 := Int.mul_neg_of_neg_of_pos h2 hda'
        omega
      have h2' : a'.num < 0 := by
        have hneg : a.num * a'.denInt < 0 := Int.mul_neg_of_neg_of_pos h2 hda'
        rw [ha] at hneg
        exact Classical.byContradiction fun hc => by
          have hge : 0 ≤ a'.num := by omega
          have : 0 ≤ a'.num * a.denInt := Int.mul_nonneg hge a.denInt_nonneg
          omega
      simp only [h1, h2, h1', h2', dite_false, dite_true]
      show (-a.denInt) * ((-a'.num).toNat : Int) = (-a'.denInt) * ((-a.num).toNat : Int)
      have e1 : ((-a.num).toNat : Int) = -a.num := by omega
      have e2 : ((-a'.num).toNat : Int) = -a'.num := by omega
      rw [e1, e2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm a.denInt a'.num, Int.mul_comm a'.denInt a.num, ha]
    · have ha0 : a.num = 0 := by omega
      have ha'0 : a'.num = 0 := by
        rw [ha0, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · exfalso; exact a.denInt_ne_zero h
      have h1' : ¬ (a'.num > 0) := by omega
      have h2' : ¬ (a'.num < 0) := by omega
      simp only [h1, h2, h1', h2', dite_false]
      exact equiv_refl zero

theorem le_equiv {a a' b b' : QRaw} (ha : equiv a a') (hb : equiv b b') :
    le a b ↔ le a' b' := by
  have aux : ∀ {x x' y y' : QRaw}, equiv x x' → equiv y y' → le x y → le x' y' := by
    intro x x' y y' hx hy hle
    unfold le equiv at *
    have hpos : 0 < x.denInt * y.denInt := Int.mul_pos x.denInt_pos y.denInt_pos
    have hnonneg : 0 ≤ x'.denInt * y'.denInt :=
      Int.mul_nonneg x'.denInt_nonneg y'.denInt_nonneg
    have h1 : x'.num * y'.denInt * (x.denInt * y.denInt) ≤
              y'.num * x'.denInt * (x.denInt * y.denInt) := by
      calc x'.num * y'.denInt * (x.denInt * y.denInt)
          = (x'.num * x.denInt) * (y'.denInt * y.denInt) := by
            simp only [Int.mul_assoc]; rw [Int.mul_left_comm y'.denInt x.denInt]
        _ = (x.num * x'.denInt) * (y'.denInt * y.denInt) := by rw [← hx]
        _ = (x.num * y.denInt) * (x'.denInt * y'.denInt) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm y'.denInt y.denInt, Int.mul_left_comm x'.denInt y.denInt]
        _ ≤ (y.num * x.denInt) * (x'.denInt * y'.denInt) :=
            Int.mul_le_mul_of_nonneg_right hle hnonneg
        _ = (y.num * y'.denInt) * (x.denInt * x'.denInt) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm x'.denInt y'.denInt, Int.mul_left_comm x.denInt y'.denInt]
        _ = (y'.num * y.denInt) * (x.denInt * x'.denInt) := by rw [hy]
        _ = y'.num * x'.denInt * (x.denInt * y.denInt) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm x.denInt x'.denInt, Int.mul_left_comm y.denInt x'.denInt,
                Int.mul_comm y.denInt x.denInt]
    exact Int.le_of_mul_le_mul_right h1 hpos
  exact ⟨aux ha hb, aux ha.symm hb.symm⟩

theorem abs_equiv {a a' : QRaw} (ha : equiv a a') : equiv (abs a) (abs a') := by
  unfold equiv at ha
  show (a.num.natAbs : Int) * a'.denInt = (a'.num.natAbs : Int) * a.denInt
  have h1 : (a.num * a'.denInt).natAbs = (a'.num * a.denInt).natAbs := by rw [ha]
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have e1 : a'.denInt.natAbs = a'.den := Int.natAbs_natCast a'.den
  have e2 : a.denInt.natAbs = a.den := Int.natAbs_natCast a.den
  rw [e1, e2] at h1
  rw [← Int.natCast_mul, ← Int.natCast_mul, h1]

end QRaw

abbrev Q : Type := Quotient QRaw.setoid

namespace Q

def mk (a : QRaw) : Q := Quotient.mk QRaw.setoid a
def ofInt (n : Int) : Q := mk (QRaw.ofInt n)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : OfNat Q n where
  ofNat := ofNat n

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_equiv ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => mk (QRaw.neg a))
    (fun _ _ ha => Quotient.sound (QRaw.neg_equiv ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mk (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_equiv ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => mk (QRaw.inv a))
    (fun _ _ ha => Quotient.sound (QRaw.inv_equiv ha))

def div (a b : Q) : Q := mul a (inv b)

def abs : Q → Q :=
  Quotient.lift (fun a => mk (QRaw.abs a))
    (fun _ _ ha => Quotient.sound (QRaw.abs_equiv ha))

def le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => propext (QRaw.le_equiv ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem mk_eq {a b : QRaw} : mk a = mk b ↔ QRaw.equiv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  show (a.num * b.denInt + b.num * a.denInt) * (QRaw.add b a).denInt =
       (b.num * a.denInt + a.num * b.denInt) * (QRaw.add a b).denInt
  rw [QRaw.denInt_add, QRaw.denInt_add, Int.add_comm, Int.mul_comm b.denInt a.denInt]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  show ((a.num * b.denInt + b.num * a.denInt) * c.denInt + c.num * (QRaw.add a b).denInt) *
       (QRaw.add a (QRaw.add b c)).denInt =
       (a.num * (QRaw.add b c).denInt + (b.num * c.denInt + c.num * b.denInt) * a.denInt) *
       (QRaw.add (QRaw.add a b) c).denInt
  simp only [QRaw.denInt_add]
  have h1 : (a.num * b.denInt + b.num * a.denInt) * c.denInt + c.num * (a.denInt * b.denInt) =
            a.num * (b.denInt * c.denInt) + (b.num * c.denInt + c.num * b.denInt) * a.denInt := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · rw [Int.mul_assoc]
    · congr 1
      · rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a.denInt c.denInt]
      · rw [Int.mul_comm a.denInt b.denInt, ← Int.mul_assoc]
  rw [h1, Int.mul_assoc]

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  show (0 * a.denInt + a.num * (1 : Int)) * a.denInt = a.num * (QRaw.add (QRaw.ofInt 0) a).denInt
  rw [QRaw.denInt_add]
  simp [QRaw.ofInt]

theorem add_zero (a : Q) : a + (0 : Q) = a := by
  rw [add_comm, zero_add]

theorem add_left_neg (a : Q) : -a + a = (0 : Q) := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  show ((-a.num) * a.denInt + a.num * a.denInt) * (1 : Int) = 0 * (QRaw.add (QRaw.neg a) a).denInt
  rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]

theorem add_right_neg (a : Q) : a + -a = (0 : Q) := by
  rw [add_comm, add_left_neg]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  show (a.num * b.num) * (QRaw.mul b a).denInt = (b.num * a.num) * (QRaw.mul a b).denInt
  rw [QRaw.denInt_mul, QRaw.denInt_mul, Int.mul_comm a.num b.num, Int.mul_comm b.denInt a.denInt]

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  show (a.num * b.num * c.num) * (QRaw.mul a (QRaw.mul b c)).denInt =
       (a.num * (b.num * c.num)) * (QRaw.mul (QRaw.mul a b) c).denInt
  rw [QRaw.denInt_mul, QRaw.denInt_mul, QRaw.denInt_mul, QRaw.denInt_mul,
      Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.denInt b.denInt c.denInt]

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  show (1 * a.num) * a.denInt = a.num * (QRaw.mul (QRaw.ofInt 1) a).denInt
  rw [QRaw.denInt_mul]
  simp [QRaw.ofInt]

theorem mul_one (a : Q) : a * (1 : Q) = a := by
  rw [mul_comm, one_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  show (a.num * (b.num * c.denInt + c.num * b.denInt)) * (QRaw.add (QRaw.mul a b) (QRaw.mul a c)).denInt =
       (a.num * b.num * (QRaw.mul a c).denInt + a.num * c.num * (QRaw.mul a b).denInt) *
       (QRaw.mul a (QRaw.add b c)).denInt
  rw [QRaw.denInt_add, QRaw.denInt_mul, QRaw.denInt_mul, QRaw.denInt_mul, QRaw.denInt_add]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm c.denInt a.denInt, Int.mul_left_comm c.denInt b.denInt,
        Int.mul_left_comm c.denInt a.denInt, Int.mul_left_comm b.denInt a.denInt,
        Int.mul_left_comm b.denInt c.denInt, Int.mul_left_comm a.denInt c.denInt]
  · simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm b.denInt a.denInt, Int.mul_left_comm b.denInt a.denInt]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hnum : a.num ≠ 0 := by
    intro h0
    apply ha
    apply Quotient.sound
    show a.num * (1 : Int) = 0 * a.denInt
    rw [h0, Int.zero_mul, Int.zero_mul]
  apply Quotient.sound
  show (QRaw.mul a (QRaw.inv a)).num * (1 : Int) = 1 * (QRaw.mul a (QRaw.inv a)).denInt
  unfold QRaw.inv
  by_cases h1 : a.num > 0
  · simp only [h1, dite_true]
    rw [QRaw.denInt_mul]
    show (a.num * a.denInt) * (1 : Int) = 1 * (a.denInt * (a.num.toNat : Int))
    have e : (a.num.toNat : Int) = a.num := by omega
    rw [e, Int.mul_one, Int.one_mul, Int.mul_comm]
  · have h2 : a.num < 0 := by omega
    simp only [h1, h2, dite_false, dite_true]
    rw [QRaw.denInt_mul]
    show (a.num * (-a.denInt)) * (1 : Int) = 1 * (a.denInt * ((-a.num).toNat : Int))
    have e : ((-a.num).toNat : Int) = -a.num := by omega
    rw [e, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * (1 : Int) ≤ (1 : Int) * (1 : Int); omega
  · intro h
    have h' : (0 : Int) * (1 : Int) = (1 : Int) * (1 : Int) := Quotient.exact h
    omega

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  exact Int.le_refl _

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  exact Int.le_antisymm h1 h2

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * c.denInt ≤ c.num * a.denInt
  have hpos : 0 < b.denInt := b.denInt_pos
  have : a.num * c.denInt * b.denInt ≤ c.num * a.denInt * b.denInt := by
    calc a.num * c.denInt * b.denInt
        = (a.num * b.denInt) * c.denInt := by
          rw [Int.mul_assoc, Int.mul_comm c.denInt b.denInt, ← Int.mul_assoc]
      _ ≤ (b.num * a.denInt) * c.denInt :=
          Int.mul_le_mul_of_nonneg_right h1 c.denInt_nonneg
      _ = (b.num * c.denInt) * a.denInt := by
          rw [Int.mul_assoc, Int.mul_comm a.denInt c.denInt, ← Int.mul_assoc]
      _ ≤ (c.num * b.denInt) * a.denInt :=
          Int.mul_le_mul_of_nonneg_right h2 a.denInt_nonneg
      _ = c.num * a.denInt * b.denInt := by
          rw [Int.mul_assoc, Int.mul_comm b.denInt a.denInt, ← Int.mul_assoc]
  exact Int.le_of_mul_le_mul_right this hpos

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, hne⟩
    exact ⟨h1, fun h2 => hne (le_antisymm h1 h2)⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun heq => h2 (heq ▸ le_refl a)⟩

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Q → Q → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : Q → Q → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change (c.num * a.denInt + a.num * c.denInt) * (QRaw.add c b).denInt ≤
         (c.num * b.denInt + b.num * c.denInt) * (QRaw.add c a).denInt
  rw [QRaw.denInt_add, QRaw.denInt_add, Int.add_mul, Int.add_mul]
  have h1 : c.num * a.denInt * (c.denInt * b.denInt) =
            c.num * b.denInt * (c.denInt * a.denInt) := by
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm a.denInt c.denInt, Int.mul_comm a.denInt b.denInt,
        Int.mul_left_comm c.denInt b.denInt]
  rw [h1]
  apply Int.add_le_add_left
  have hpos : 0 ≤ c.denInt * c.denInt := Int.mul_nonneg c.denInt_nonneg c.denInt_nonneg
  have h2 := Int.mul_le_mul_of_nonneg_right h hpos
  calc a.num * c.denInt * (c.denInt * b.denInt)
      = a.num * b.denInt * (c.denInt * c.denInt) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_comm c.denInt b.denInt, Int.mul_left_comm c.denInt b.denInt]
    _ ≤ b.num * a.denInt * (c.denInt * c.denInt) := h2
    _ = b.num * c.denInt * (c.denInt * a.denInt) := by
        simp only [Int.mul_assoc]
        rw [Int.mul_left_comm a.denInt c.denInt, Int.mul_comm a.denInt c.denInt]

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * (QRaw.mul a b).denInt ≤ a.num * b.num * (1 : Int)
  have ha' : 0 ≤ a.num := by
    change (0 : Int) * a.denInt ≤ a.num * (1 : Int) at ha; omega
  have hb' : 0 ≤ b.num := by
    change (0 : Int) * b.denInt ≤ b.num * (1 : Int) at hb; omega
  have : 0 ≤ a.num * b.num := Int.mul_nonneg ha' hb'
  omega

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  induction a using Quotient.ind with | _ a =>
  change (0 : Int) * a.denInt ≤ (a.num.natAbs : Int) * (1 : Int)
  omega

theorem le_abs (a : Q) : a ≤ abs a := by
  induction a using Quotient.ind with | _ a =>
  change a.num * a.denInt ≤ (a.num.natAbs : Int) * a.denInt
  have : a.num ≤ (a.num.natAbs : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right this a.denInt_nonneg

theorem neg_le_abs (a : Q) : -a ≤ abs a := by
  induction a using Quotient.ind with | _ a =>
  change (-a.num) * a.denInt ≤ (a.num.natAbs : Int) * a.denInt
  have : -a.num ≤ (a.num.natAbs : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right this a.denInt_nonneg

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  show (a.num.natAbs : Int) * a.denInt = a.num * a.denInt
  have ha' : 0 ≤ a.num := by change (0 : Int) * a.denInt ≤ a.num * (1 : Int) at h; omega
  have : (a.num.natAbs : Int) = a.num := by omega
  rw [this]

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  show ((-a.num).natAbs : Int) * a.denInt = (a.num.natAbs : Int) * a.denInt
  rw [Int.natAbs_neg]

theorem abs_of_nonpos {a : Q} (h : a ≤ 0) : abs a = -a := by
  rw [← abs_neg]
  apply abs_of_nonneg
  have := add_le_add_left h (-a)
  rw [add_left_neg, add_zero] at this
  exact this

theorem abs_le_iff {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs a) h⟩
    have h1 := le_trans (neg_le_abs a) h
    have h2 := add_le_add_left h1 (a + -b)
    have e1 : a + -b + -a = -b := by rw [add_comm a (-b), add_assoc, add_right_neg, add_zero]
    have e2 : a + -b + b = a := by rw [add_assoc, add_left_neg, add_zero]
    rw [e1, e2] at h2
    exact h2
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]
      have h3 := add_le_add_left h1 (b + -a)
      have e1 : b + -a + -b = -a := by rw [add_comm b (-a), add_assoc, add_right_neg, add_zero]
      have e2 : b + -a + a = b := by rw [add_assoc, add_left_neg, add_zero]
      rw [e1, e2] at h3
      exact h3

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  have e : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
      _ = 0 := zero_add 0
  calc -(a + b)
      = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [e]
    _ = (-(a + b) + (a + b)) + (-a + -b) := by rw [← add_assoc]
    _ = 0 + (-a + -b) := by rw [add_left_neg]
    _ = -a + -b := zero_add _

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · have h1' : -(abs a) ≤ a := (abs_le_iff.mp (le_refl (abs a))).1
    have h2' : -(abs b) ≤ b := (abs_le_iff.mp (le_refl (abs b))).1
    have hsum : -(abs a) + -(abs b) ≤ a + b := by
      have s1 := add_le_add_left h2' (-(abs a))
      have s2 := add_le_add_left h1' b
      rw [add_comm b (-(abs a)), add_comm b a] at s2
      exact le_trans s1 s2
    rw [neg_add]; exact hsum
  · have s1 := add_le_add_left (le_abs b) a
    have s2 := add_le_add_left (le_abs a) (abs b)
    rw [add_comm (abs b) a, add_comm (abs b) (abs a)] at s2
    exact le_trans s1 s2

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  show ((a.num * b.num).natAbs : Int) * (QRaw.mul (QRaw.abs a) (QRaw.abs b)).denInt =
       ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * (QRaw.mul a b).denInt
  rw [QRaw.denInt_mul, QRaw.denInt_mul, Int.natAbs_mul, Int.natCast_mul]
  rfl

theorem exists_nat_gt (a : Q) : ∃ n : Nat, a < ofNat n := by
  induction a using Quotient.ind with | _ a =>
  refine ⟨a.num.natAbs + 1, ?_⟩
  rw [lt_iff_le_not_le]
  have h1 : a.num * (1 : Int) < ((a.num.natAbs + 1 : Nat) : Int) * a.denInt := by
    have hpos : (1 : Int) ≤ a.denInt := by have := a.denInt_pos; omega
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) * (1 : Int) ≤
              ((a.num.natAbs + 1 : Nat) : Int) * a.denInt :=
      Int.mul_le_mul_of_nonneg_left hpos (by omega)
    omega
  constructor
  · change a.num * (1 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) * a.denInt; omega
  · change ¬ (((a.num.natAbs + 1 : Nat) : Int) * a.denInt ≤ a.num * (1 : Int)); omega

theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl

theorem sub_self (a : Q) : a - a = 0 := add_right_neg a

theorem neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [add_left_neg]
    _ = (-(-a) + -a) + a := by rw [← add_assoc]
    _ = 0 + a := by rw [add_left_neg]
    _ = a := zero_add a

theorem neg_zero : -(0 : Q) = 0 := by
  calc -(0 : Q) = -(0 : Q) + 0 := (add_zero _).symm
    _ = 0 := add_left_neg 0

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  have h : (0 : Q) * a + (0 : Q) * a = (0 : Q) * a := by
    rw [← right_distrib, zero_add]
  calc (0 : Q) * a = (0 : Q) * a + 0 := (add_zero _).symm
    _ = (0 : Q) * a + ((0 : Q) * a + -((0 : Q) * a)) := by rw [add_right_neg]
    _ = ((0 : Q) * a + (0 : Q) * a) + -((0 : Q) * a) := by rw [← add_assoc]
    _ = (0 : Q) * a + -((0 : Q) * a) := by rw [h]
    _ = 0 := add_right_neg _

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_right_neg, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [add_left_neg]
    _ = -(a * b) + (a * b + (-a) * b) := by rw [add_assoc]
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem not_le_of_lt {a b : Q} (h : a < b) : ¬ (b ≤ a) := (lt_iff_le_not_le.mp h).2

theorem not_lt_of_le {a b : Q} (h : a ≤ b) : ¬ (b < a) := fun hlt => not_le_of_lt hlt h

theorem lt_or_ge (a b : Q) : a < b ∨ b ≤ a := by
  rcases le_total b a with h | h
  · exact Or.inr h
  · by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl (lt_iff_le_not_le.mpr ⟨h, hba⟩)

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h1 := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sub_nonneg {a b : Q} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_left h a
    rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_right_neg, zero_add] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_right_neg] at h1
    exact h1

theorem sub_pos {a b : Q} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_left h a
    rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_right_neg, zero_add] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-a)
    rw [add_right_neg] at h1
    exact h1

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-b + -a)
  have e1 : -b + -a + a = -b := by rw [add_assoc, add_left_neg, add_zero]
  have e2 : -b + -a + b = -a := by rw [add_comm (-b) (-a), add_assoc, add_left_neg, add_zero]
  rw [e1, e2] at h1; exact h1

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have h1 : inv a * (a * b) = inv a * 0 := by rw [← h0]
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel ha0, one_mul, mul_zero] at h1
  exact hb0 h1

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos hc (sub_pos.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1
  exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rcases lt_or_ge 0 (inv a) with h | h
  · exact h
  · exfalso
    have ha0 : a ≠ 0 := fun h0 => ha.2 h0.symm
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel ha0, mul_zero] at h1
    exact not_le_of_lt zero_lt_one h1

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  show a * inv b * b = a
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]

theorem two_pos : (0 : Q) < 2 := by
  have h2 : (2 : Q) = 1 + 1 := by
    apply Quotient.sound
    show (2 : Int) * (1 : Int) = (1 * 1 + 1 * 1) * (1 : Int); omega
  rw [h2]; exact add_lt_add zero_lt_one zero_lt_one

theorem two_ne_zero : (2 : Q) ≠ 0 := fun h => two_pos.2 h.symm

theorem half_add_half (a : Q) : a / 2 + a / 2 = a := by
  have h2 : (2 : Q) = 1 + 1 := by
    apply Quotient.sound
    show (2 : Int) * (1 : Int) = (1 * 1 + 1 * 1) * (1 : Int); omega
  calc a / 2 + a / 2 = (a / 2) * 1 + (a / 2) * 1 := by rw [mul_one]
    _ = (a / 2) * (1 + 1) := (left_distrib _ _ _).symm
    _ = (a / 2) * 2 := by rw [← h2]
    _ = a := div_mul_cancel two_ne_zero

theorem half_pos {a : Q} (ha : 0 < a) : 0 < a / 2 := div_pos ha two_pos

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  rw [← abs_neg]
  congr 1
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        add_left_neg, zero_add]
  rw [h]; exact abs_add_le _ _

theorem abs_lt_iff {a b : Q} : abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs a) h⟩
    have h1 := lt_of_le_of_lt (neg_le_abs a) h
    have h2 := add_lt_add_left h1 (a + -b)
    have e1 : a + -b + -a = -b := by rw [add_comm a (-b), add_assoc, add_right_neg, add_zero]
    have e2 : a + -b + b = a := by rw [add_assoc, add_left_neg, add_zero]
    rw [e1, e2] at h2; exact h2
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]
      have h3 := add_lt_add_left h1 (b + -a)
      have e1 : b + -a + -b = -a := by rw [add_comm b (-a), add_assoc, add_right_neg, add_zero]
      have e2 : b + -a + a = b := by rw [add_assoc, add_left_neg, add_zero]
      rw [e1, e2] at h3; exact h3

theorem abs_eq_zero {a : Q} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := abs_le_iff.mp (h ▸ le_refl 0)
    rw [h, neg_zero] at h1
    exact le_antisymm h1.2 h1.1
  · intro h; rw [h]; exact abs_of_nonneg (le_refl 0)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n := by
  rw [lt_iff_le_not_le]
  constructor
  · change (0 : Int) * (1 : Int) ≤ (n : Int) * (1 : Int); omega
  · change ¬ ((n : Int) * (1 : Int) ≤ (0 : Int) * (1 : Int)); omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show ((m + n : Nat) : Int) * (1 * 1) = ((m : Int) * 1 + (n : Int) * 1) * 1
  omega

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * (1 : Int) ≤ (n : Int) * (1 : Int); omega

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, (1 : Q) / ofNat (n + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (inv ε)
  refine ⟨n, ?_⟩
  have hpos : (0 : Q) < ofNat (n + 1) := ofNat_pos (Nat.succ_pos n)
  have hne : ofNat (n + 1) ≠ 0 := fun h => hpos.2 h.symm
  have hε0 : ε ≠ 0 := fun h => hε.2 h.symm
  have h1 : inv ε < ofNat (n + 1) :=
    lt_of_lt_of_le hn (ofNat_le_ofNat (Nat.le_succ n))
  have h2 := mul_lt_mul_of_pos_left h1 hε
  rw [mul_inv_cancel hε0] at h2
  have h3 := mul_lt_mul_of_pos_right h2 (inv_pos hpos)
  rw [mul_assoc, mul_inv_cancel hne, mul_one] at h3
  exact h3

end Q

/-! ## Part 2: Concrete Real Numbers `Real` (Cauchy Completion of `Q`) -/

def IsQCauchy (s : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (s m - s n) < ε

def LimZero (s : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (s n) < ε

structure RCauchy where
  seq : Nat → Q
  cauchy : IsQCauchy seq

namespace RCauchy

attribute [local instance] Classical.propDecidable

def equiv (a b : RCauchy) : Prop := LimZero (fun n => a.seq n - b.seq n)

theorem equiv_refl (a : RCauchy) : equiv a a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]
  exact hε

theorem equiv_symm {a b : RCauchy} (h : equiv a b) : equiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : RCauchy} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  intro ε hε
  have hε2 : 0 < ε / 2 := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  calc Q.abs (a.seq n - c.seq n)
      ≤ Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) := Q.abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := Q.add_lt_add h1 h2
    _ = ε := Q.half_add_half ε

instance setoid : Setoid RCauchy where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def const (q : Q) : RCauchy where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem bounded (a : RCauchy) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  have hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ n : Nat, n ≤ k → Q.abs (a.seq n) ≤ M := by
    intro k
    induction k with
    | zero =>
      have h01 : (0 : Q) < Q.abs (a.seq 0) + 1 := by
        have h1 := Q.add_lt_add_left Q.zero_lt_one (Q.abs (a.seq 0))
        rw [Q.add_zero] at h1
        exact Q.lt_of_le_of_lt (Q.abs_nonneg _) h1
      refine ⟨Q.abs (a.seq 0) + 1, h01, ?_⟩
      intro n hn
      have : n = 0 := Nat.le_zero.mp hn
      subst this
      have := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) (Q.abs (a.seq 0))
      rw [Q.add_zero] at this; exact this
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      refine ⟨M + Q.abs (a.seq (k + 1)), ?_, ?_⟩
      · have h1 := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) M
        rw [Q.add_zero] at h1
        exact Q.lt_of_lt_of_le hMpos h1
      · intro n hn
        by_cases hnk : n ≤ k
        · have h1 := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) M
          rw [Q.add_zero] at h1
          exact Q.le_trans (hM n hnk) h1
        · have hne : n = k + 1 := by omega
          subst hne
          have h1 := Q.add_le_add_right (Q.le_of_lt hMpos) (Q.abs (a.seq (k + 1)))
          rw [Q.zero_add] at h1; exact h1
  obtain ⟨M, hMpos, hM⟩ := hfin N
  refine ⟨M + 1, ?_, ?_⟩
  · have h1 := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) M
    rw [Q.add_zero] at h1; exact Q.lt_of_lt_of_le hMpos h1
  · intro n
    by_cases hn : n ≤ N
    · have h1 := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) M
      rw [Q.add_zero] at h1
      exact Q.le_trans (hM n hn) h1
    · have hge : N ≤ n := by omega
      have h1 := hN n N hge (Nat.le_refl N)
      have h2 : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_left_neg, Q.add_zero]
      rw [h2]
      calc Q.abs ((a.seq n - a.seq N) + a.seq N)
          ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := Q.abs_add_le _ _
        _ ≤ 1 + M := Q.add_le_add (Q.le_of_lt h1) (hM N (Nat.le_refl N))
        _ = M + 1 := Q.add_comm 1 M

def add (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    have hε2 := Q.half_pos hε
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 2) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have e : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
             (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [e]
    calc Q.abs ((a.seq m - a.seq n) + (b.seq m - b.seq n))
        ≤ Q.abs (a.seq m - a.seq n) + Q.abs (b.seq m - b.seq n) := Q.abs_add_le _ _
      _ < ε / 2 + ε / 2 := Q.add_lt_add
          (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
          (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
      _ = ε := Q.half_add_half ε

def neg (a : RCauchy) : RCauchy where
  seq := fun n => -(a.seq n)
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have e : -(a.seq m) - -(a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [e, Q.abs_neg]
    exact hN m n hm hn

def mul (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun ε hε => by
    obtain ⟨Ba, hBa, hba⟩ := a.bounded
    obtain ⟨Bb, hBb, hbb⟩ := b.bounded
    have hεa : 0 < (ε / 2) / Bb := Q.div_pos (Q.half_pos hε) hBb
    have hεb : 0 < (ε / 2) / Ba := Q.div_pos (Q.half_pos hε) hBa
    obtain ⟨N1, hN1⟩ := a.cauchy _ hεa
    obtain ⟨N2, hN2⟩ := b.cauchy _ hεb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have e : a.seq m * b.seq m - a.seq n * b.seq n =
             (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.add_left_neg, Q.zero_add]
    rw [e]
    have h1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) < ε / 2 := by
      have hm1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      calc Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m)
          ≤ Q.abs (a.seq m - a.seq n) * Bb := Q.mul_le_mul_of_nonneg_left (hbb m) (Q.abs_nonneg _)
        _ < ((ε / 2) / Bb) * Bb := Q.mul_lt_mul_of_pos_right hm1 hBb
        _ = ε / 2 := Q.div_mul_cancel (fun h => hBb.2 h.symm)
    have h2 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) < ε / 2 := by
      have hn2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      calc Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n)
          ≤ Ba * Q.abs (b.seq m - b.seq n) := Q.mul_le_mul_of_nonneg_right (hba n) (Q.abs_nonneg _)
        _ < Ba * ((ε / 2) / Ba) := Q.mul_lt_mul_of_pos_left hn2 hBa
        _ = ε / 2 := by rw [Q.mul_comm]; exact Q.div_mul_cancel (fun h => hBa.2 h.symm)
    calc Q.abs ((a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n))
        ≤ Q.abs ((a.seq m - a.seq n) * b.seq m) + Q.abs (a.seq n * (b.seq m - b.seq n)) := Q.abs_add_le _ _
      _ = Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) + Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) := by
          rw [Q.abs_mul, Q.abs_mul]
      _ < ε / 2 + ε / 2 := Q.add_lt_add h1 h2
      _ = ε := Q.half_add_half ε

theorem not_limZero_imp_bound {a : RCauchy} (h : ¬ LimZero a.seq) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (a.seq n) := by
  have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (a.seq n) < ε) := by
    apply Classical.byContradiction
    intro hc
    apply h
    intro ε hε
    apply Classical.byContradiction
    intro hN
    apply hc
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hn
    apply hN
    exact ⟨N, fun n hge => Classical.byContradiction fun hlt => hn ⟨n, hge, hlt⟩⟩
  obtain ⟨ε, hε, hinf⟩ := h1
  obtain ⟨N, hN⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
  obtain ⟨n0, hn0, hbig⟩ := hinf N
  have hge : ε ≤ Q.abs (a.seq n0) := (Q.lt_or_ge (Q.abs (a.seq n0)) ε).resolve_left hbig
  refine ⟨ε / 2, Q.half_pos hε, N, fun n hn => ?_⟩
  have hdiff := hN n0 n hn0 hn
  have htri : Q.abs (a.seq n0) ≤ Q.abs (a.seq n0 - a.seq n) + Q.abs (a.seq n) := by
    have e : a.seq n0 = (a.seq n0 - a.seq n) + a.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_left_neg, Q.add_zero]
    have hadd := Q.abs_add_le (a.seq n0 - a.seq n) (a.seq n)
    rw [← e] at hadd; exact hadd
  have h2 : ε / 2 + ε / 2 ≤ ε / 2 + Q.abs (a.seq n) := by
    rw [Q.half_add_half]
    exact Q.le_trans hge (Q.le_trans htri (Q.add_le_add_right (Q.le_of_lt hdiff) _))
  have h3 := Q.add_le_add_left h2 (-(ε / 2))
  rw [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at h3
  exact h3

noncomputable def inv (a : RCauchy) : RCauchy :=
  if h : LimZero a.seq then const 0
  else
    let hbd := not_limZero_imp_bound h
    let δ := Classical.choose hbd
    let hδ := Classical.choose_spec hbd
    let N0 := Classical.choose hδ.2
    let hN0 := Classical.choose_spec hδ.2
    { seq := fun n => if n < N0 then 0 else Q.inv (a.seq n)
      cauchy := fun ε hε => by
        have hδpos : 0 < δ := hδ.1
        have hδ2pos : 0 < δ * δ := Q.mul_pos hδpos hδpos
        obtain ⟨N1, hN1⟩ := a.cauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2pos)
        refine ⟨max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : ¬ (m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
        have hn0 : ¬ (n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
        simp only [hm0, hn0, ite_false]
        have hma : δ ≤ Q.abs (a.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left N0 N1) hm)
        have hna : δ ≤ Q.abs (a.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left N0 N1) hn)
        have hmne : a.seq m ≠ 0 := fun h0 => by
          rw [h0, Q.abs_of_nonneg (Q.le_refl 0)] at hma
          exact Q.not_le_of_lt hδpos hma
        have hnne : a.seq n ≠ 0 := fun h0 => by
          rw [h0, Q.abs_of_nonneg (Q.le_refl 0)] at hna
          exact Q.not_le_of_lt hδpos hna
        have heq : Q.inv (a.seq m) - Q.inv (a.seq n) =
                   (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
          congr 1
          · rw [← Q.mul_assoc, Q.mul_comm (a.seq n) (Q.inv (a.seq m)), Q.mul_assoc,
                Q.mul_inv_cancel hnne, Q.mul_one]
          · rw [← Q.mul_assoc, Q.mul_inv_cancel hmne, Q.one_mul]
        rw [heq, Q.abs_mul, Q.abs_mul]
        have him : Q.abs (Q.inv (a.seq m)) ≤ Q.inv δ := by
          have hpos_m : 0 < Q.abs (a.seq m) := Q.lt_of_lt_of_le hδpos hma
          have h1 : Q.abs (a.seq m) * Q.abs (Q.inv (a.seq m)) = 1 := by
            rw [← Q.abs_mul, Q.mul_inv_cancel hmne, Q.abs_of_nonneg (Q.le_of_lt Q.zero_lt_one)]
          have h2 : δ * Q.abs (Q.inv (a.seq m)) ≤ 1 := by
            rw [← h1]; exact Q.mul_le_mul_of_nonneg_right hma (Q.abs_nonneg _)
          have h3 := Q.mul_le_mul_of_nonneg_left h2 (Q.le_of_lt (Q.inv_pos hδpos))
          rw [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel (fun h0 => hδpos.2 h0.symm),
              Q.one_mul, Q.mul_one] at h3
          exact h3
        have hin : Q.abs (Q.inv (a.seq n)) ≤ Q.inv δ := by
          have h1 : Q.abs (a.seq n) * Q.abs (Q.inv (a.seq n)) = 1 := by
            rw [← Q.abs_mul, Q.mul_inv_cancel hnne, Q.abs_of_nonneg (Q.le_of_lt Q.zero_lt_one)]
          have h2 : δ * Q.abs (Q.inv (a.seq n)) ≤ 1 := by
            rw [← h1]; exact Q.mul_le_mul_of_nonneg_right hna (Q.abs_nonneg _)
          have h3 := Q.mul_le_mul_of_nonneg_left h2 (Q.le_of_lt (Q.inv_pos hδpos))
          rw [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel (fun h0 => hδpos.2 h0.symm),
              Q.one_mul, Q.mul_one] at h3
          exact h3
        have hinv2 : Q.abs (Q.inv (a.seq m)) * Q.abs (Q.inv (a.seq n)) ≤ Q.inv δ * Q.inv δ :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right him (Q.abs_nonneg _))
            (Q.mul_le_mul_of_nonneg_left hin (Q.le_of_lt (Q.inv_pos hδpos)))
        have hdiff := hN1 n m (Nat.le_trans (Nat.le_max_right N0 N1) hn)
                              (Nat.le_trans (Nat.le_max_right N0 N1) hm)
        calc Q.abs (a.seq n - a.seq m) * (Q.abs (Q.inv (a.seq m)) * Q.abs (Q.inv (a.seq n)))
            ≤ Q.abs (a.seq n - a.seq m) * (Q.inv δ * Q.inv δ) :=
              Q.mul_le_mul_of_nonneg_left hinv2 (Q.abs_nonneg _)
          _ < (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) :=
              Q.mul_lt_mul_of_pos_right hdiff (Q.mul_pos (Q.inv_pos hδpos) (Q.inv_pos hδpos))
          _ = ε := by
              rw [Q.mul_assoc]
              have e2 : (δ * δ) * (Q.inv δ * Q.inv δ) = 1 := by
                rw [Q.mul_assoc, ← Q.mul_assoc δ (Q.inv δ), Q.mul_inv_cancel (fun h0 => hδpos.2 h0.symm),
                    Q.one_mul, Q.mul_inv_cancel (fun h0 => hδpos.2 h0.symm)]
              rw [e2, Q.mul_one] }

theorem add_equiv {a a' b b' : RCauchy} (ha : equiv a a') (hb : equiv b b') :
    equiv (add a b) (add a' b') := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) =
           (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, ← Q.add_assoc (b.seq n), Q.add_comm (b.seq n) (-a'.seq n),
        Q.add_assoc (-a'.seq n), ← Q.add_assoc]
  show Q.abs ((a.seq n + b.seq n) - (a'.seq n + b'.seq n)) < ε
  rw [e]
  calc Q.abs ((a.seq n - a'.seq n) + (b.seq n - b'.seq n))
      ≤ Q.abs (a.seq n - a'.seq n) + Q.abs (b.seq n - b'.seq n) := Q.abs_add_le _ _
    _ < ε / 2 + ε / 2 := Q.add_lt_add
        (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
        (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    _ = ε := Q.half_add_half ε

theorem neg_equiv {a a' : RCauchy} (ha : equiv a a') : equiv (neg a) (neg a') := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : -(a.seq n) - -(a'.seq n) = -(a.seq n - a'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  show Q.abs (-(a.seq n) - -(a'.seq n)) < ε
  rw [e, Q.abs_neg]; exact hN n hn

theorem mul_equiv {a a' b b' : RCauchy} (ha : equiv a a') (hb : equiv b b') :
    equiv (mul a b) (mul a' b') := by
  intro ε hε
  obtain ⟨Ba, hBa, hba⟩ := a'.bounded
  obtain ⟨Bb, hBb, hbb⟩ := b.bounded
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) / Bb) (Q.div_pos (Q.half_pos hε) hBb)
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) / Ba) (Q.div_pos (Q.half_pos hε) hBa)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : a.seq n * b.seq n - a'.seq n * b'.seq n =
           (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a'.seq n * b.seq n)), Q.add_left_neg, Q.zero_add]
  show Q.abs (a.seq n * b.seq n - a'.seq n * b'.seq n) < ε
  rw [e]
  have h1 : Q.abs (a.seq n - a'.seq n) * Q.abs (b.seq n) < ε / 2 := by
    calc Q.abs (a.seq n - a'.seq n) * Q.abs (b.seq n)
        ≤ Q.abs (a.seq n - a'.seq n) * Bb := Q.mul_le_mul_of_nonneg_left (hbb n) (Q.abs_nonneg _)
      _ < ((ε / 2) / Bb) * Bb := Q.mul_lt_mul_of_pos_right (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) hBb
      _ = ε / 2 := Q.div_mul_cancel (fun h => hBb.2 h.symm)
  have h2 : Q.abs (a'.seq n) * Q.abs (b.seq n - b'.seq n) < ε / 2 := by
    calc Q.abs (a'.seq n) * Q.abs (b.seq n - b'.seq n)
        ≤ Ba * Q.abs (b.seq n - b'.seq n) := Q.mul_le_mul_of_nonneg_right (hba n) (Q.abs_nonneg _)
      _ < Ba * ((ε / 2) / Ba) := Q.mul_lt_mul_of_pos_left (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) hBa
      _ = ε / 2 := by rw [Q.mul_comm]; exact Q.div_mul_cancel (fun h => hBa.2 h.symm)
  calc Q.abs ((a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n))
      ≤ Q.abs ((a.seq n - a'.seq n) * b.seq n) + Q.abs (a'.seq n * (b.seq n - b'.seq n)) := Q.abs_add_le _ _
    _ = Q.abs (a.seq n - a'.seq n) * Q.abs (b.seq n) + Q.abs (a'.seq n) * Q.abs (b.seq n - b'.seq n) := by
        rw [Q.abs_mul, Q.abs_mul]
    _ < ε / 2 + ε / 2 := Q.add_lt_add h1 h2
    _ = ε := Q.half_add_half ε

theorem mul_inv_equiv {a : RCauchy} (h : ¬ LimZero a.seq) : equiv (mul a (inv a)) (const 1) := by
  intro ε hε
  unfold inv
  simp only [h, dite_false]
  let hbd := not_limZero_imp_bound h
  let δ := Classical.choose hbd
  let hδ := Classical.choose_spec hbd
  let N0 := Classical.choose hδ.2
  let hN0 := Classical.choose_spec hδ.2
  refine ⟨N0, fun n hn => ?_⟩
  have hlt : ¬ (n < N0) := by omega
  change Q.abs (a.seq n * (if n < N0 then 0 else Q.inv (a.seq n)) - 1) < ε
  simp only [hlt, ite_false]
  have hna : δ ≤ Q.abs (a.seq n) := hN0 n hn
  have hne : a.seq n ≠ 0 := fun h0 => by
    rw [h0, Q.abs_of_nonneg (Q.le_refl 0)] at hna
    exact Q.not_le_of_lt hδ.1 hna
  rw [Q.mul_inv_cancel hne, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]
  exact hε

theorem inv_equiv {a a' : RCauchy} (ha : equiv a a') : equiv (inv a) (inv a') := by
  by_cases hz : LimZero a.seq
  · have hz' : LimZero a'.seq := by
      have h1 : equiv a (const 0) := fun ε hε => by
        obtain ⟨N, hN⟩ := hz ε hε
        exact ⟨N, fun n hn => by
          show Q.abs (a.seq n - 0) < ε
          rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]; exact hN n hn⟩
      have h2 := equiv_trans (equiv_symm ha) h1
      intro ε hε
      obtain ⟨N, hN⟩ := h2 ε hε
      exact ⟨N, fun n hn => by
        have := hN n hn
        show Q.abs (a'.seq n) < ε
        have e : a'.seq n - 0 = a'.seq n := by rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
        rw [← e]; exact this⟩
    unfold inv; simp only [hz, hz', dite_true]; exact equiv_refl _
  · have hz' : ¬ LimZero a'.seq := fun h0 => hz (by
      intro ε hε
      obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
      obtain ⟨N2, hN2⟩ := h0 (ε / 2) (Q.half_pos hε)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have e : a.seq n = (a.seq n - a'.seq n) + a'.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_left_neg, Q.add_zero]
      rw [e]
      calc Q.abs ((a.seq n - a'.seq n) + a'.seq n)
          ≤ Q.abs (a.seq n - a'.seq n) + Q.abs (a'.seq n) := Q.abs_add_le _ _
        _ < ε / 2 + ε / 2 := Q.add_lt_add
            (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
            (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
        _ = ε := Q.half_add_half ε)
    have h1 : equiv (mul (inv a) (const 1)) (inv a) := fun ε hε =>
      ⟨0, fun n _ => by show Q.abs ((inv a).seq n * 1 - (inv a).seq n) < ε
                        rw [Q.mul_one, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩
    have h2 : equiv (mul (inv a) (mul a' (inv a'))) (mul (inv a) (const 1)) :=
      mul_equiv (equiv_refl _) (mul_inv_equiv hz')
    have h3 : equiv (mul (mul (inv a) a') (inv a')) (mul (inv a) (mul a' (inv a'))) :=
      fun ε hε => ⟨0, fun n _ => by
        show Q.abs ((inv a).seq n * a'.seq n * (inv a').seq n - (inv a).seq n * (a'.seq n * (inv a').seq n)) < ε
        rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩
    have h4 : equiv (mul (mul a (inv a)) (inv a')) (mul (mul (inv a) a') (inv a')) := by
      apply mul_equiv _ (equiv_refl _)
      have hc : equiv (mul a (inv a)) (mul (inv a) a) := fun ε hε =>
        ⟨0, fun n _ => by show Q.abs (a.seq n * (inv a).seq n - (inv a).seq n * a.seq n) < ε
                          rw [Q.mul_comm, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩
      exact equiv_trans hc (mul_equiv (equiv_refl _) ha)
    have h5 : equiv (mul (const 1) (inv a')) (mul (mul a (inv a)) (inv a')) :=
      mul_equiv (equiv_symm (mul_inv_equiv hz)) (equiv_refl _)
    have h6 : equiv (inv a') (mul (const 1) (inv a')) := fun ε hε =>
      ⟨0, fun n _ => by show Q.abs ((inv a').seq n - 1 * (inv a').seq n) < ε
                        rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩
    exact equiv_symm (equiv_trans h6 (equiv_trans h5 (equiv_trans h4 (equiv_trans h3 (equiv_trans h2 h1)))))

def le (a b : RCauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem le_equiv {a a' b b' : RCauchy} (ha : equiv a a') (hb : equiv b b') :
    le a b ↔ le a' b' := by
  have aux : ∀ {x x' y y' : RCauchy}, equiv x x' → equiv y y' → le x y → le x' y' := by
    intro x x' y y' hx hy hle ε hε
    have hε3 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hx ((ε / 2) / 2) hε3
    obtain ⟨N2, hN2⟩ := hy ((ε / 2) / 2) hε3
    obtain ⟨N3, hN3⟩ := hle (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : Q.abs (x.seq n - x'.seq n) < (ε / 2) / 2 :=
      hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hn2 : Q.abs (y.seq n - y'.seq n) < (ε / 2) / 2 :=
      hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
    have hn3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    have hx' : x'.seq n ≤ x.seq n + (ε / 2) / 2 := by
      have h := (Q.abs_lt_iff.mp (by rw [Q.abs_sub_comm]; exact hn1)).2
      have h' := Q.add_le_add_left (Q.le_of_lt h) (x.seq n)
      rw [Q.sub_eq_add_neg, Q.add_comm (x'.seq n) (-x.seq n), ← Q.add_assoc, Q.add_right_neg, Q.zero_add] at h'
      exact h'
    have hy' : y.seq n ≤ y'.seq n + (ε / 2) / 2 := by
      have h := (Q.abs_lt_iff.mp hn2).2
      have h' := Q.add_le_add_left (Q.le_of_lt h) (y'.seq n)
      rw [Q.sub_eq_add_neg, Q.add_comm (y.seq n) (-y'.seq n), ← Q.add_assoc, Q.add_right_neg, Q.zero_add] at h'
      exact h'
    calc x'.seq n ≤ x.seq n + (ε / 2) / 2 := hx'
      _ ≤ (y.seq n + ε / 2) + (ε / 2) / 2 := Q.add_le_add_right hn3 _
      _ ≤ ((y'.seq n + (ε / 2) / 2) + ε / 2) + (ε / 2) / 2 := Q.add_le_add_right (Q.add_le_add_right hy' _) _
      _ = y'.seq n + (((ε / 2) / 2 + (ε / 2) / 2) + ε / 2) := by
          rw [Q.add_assoc, Q.add_assoc, Q.add_assoc, Q.add_comm (ε / 2) ((ε / 2) / 2),
              ← Q.add_assoc ((ε / 2) / 2) ((ε / 2) / 2)]
      _ = y'.seq n + ε := by
          rw [Q.half_add_half, Q.half_add_half]
  exact ⟨aux ha hb, aux (equiv_symm ha) (equiv_symm hb)⟩

theorem not_le_imp_pos_gap {a b : RCauchy} (h : ¬ le a b) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → b.seq n + δ ≤ a.seq n := by
  have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + ε < a.seq n := by
    apply Classical.byContradiction
    intro hc; apply h; intro ε hε
    apply Classical.byContradiction; intro hN; apply hc
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hn; apply hN
    exact ⟨N, fun n hge => Classical.byContradiction fun hle =>
      hn ⟨n, hge, (Q.lt_or_ge (b.seq n + ε) (a.seq n)).resolve_right hle⟩⟩
  obtain ⟨ε, hε, hinf⟩ := h1
  have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
  obtain ⟨N1, hN1⟩ := a.cauchy _ hε4
  obtain ⟨N2, hN2⟩ := b.cauchy _ hε4
  obtain ⟨n0, hn0, hgap⟩ := hinf (max N1 N2)
  refine ⟨ε / 2, Q.half_pos hε, max N1 N2, fun n hn => ?_⟩
  have ha := (Q.abs_lt_iff.mp (hN1 n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0)
                                        (Nat.le_trans (Nat.le_max_left _ _) hn))).2
  have hb := (Q.abs_lt_iff.mp (hN2 n n0 (Nat.le_trans (Nat.le_max_right _ _) hn)
                                        (Nat.le_trans (Nat.le_max_right _ _) hn0))).2
  have ha' : a.seq n0 ≤ a.seq n + (ε / 2) / 2 := by
    have h' := Q.add_le_add_left (Q.le_of_lt ha) (a.seq n)
    rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n0) (-a.seq n), ← Q.add_assoc, Q.add_right_neg, Q.zero_add] at h'
    exact h'
  have hb' : b.seq n ≤ b.seq n0 + (ε / 2) / 2 := by
    have h' := Q.add_le_add_left (Q.le_of_lt hb) (b.seq n0)
    rw [Q.sub_eq_add_neg, Q.add_comm (b.seq n) (-b.seq n0), ← Q.add_assoc, Q.add_right_neg, Q.zero_add] at h'
    exact h'
  have hsum : b.seq n + ε ≤ a.seq n + ε / 2 := by
    calc b.seq n + ε ≤ (b.seq n0 + (ε / 2) / 2) + ε := Q.add_le_add_right hb' ε
      _ = (b.seq n0 + ε) + (ε / 2) / 2 := by rw [Q.add_assoc, Q.add_comm ((ε / 2) / 2) ε, ← Q.add_assoc]
      _ ≤ a.seq n0 + (ε / 2) / 2 := Q.add_le_add_right (Q.le_of_lt hgap) _
      _ ≤ (a.seq n + (ε / 2) / 2) + (ε / 2) / 2 := Q.add_le_add_right ha' _
      _ = a.seq n + ε / 2 := by rw [Q.add_assoc, Q.half_add_half]
  have hfin := Q.add_le_add_right hsum (-(ε / 2))
  have e1 : b.seq n + ε + -(ε / 2) = b.seq n + ε / 2 := by
    rw [Q.add_assoc]; congr 1
    calc ε + -(ε / 2) = (ε / 2 + ε / 2) + -(ε / 2) := by rw [Q.half_add_half]
      _ = ε / 2 + (ε / 2 + -(ε / 2)) := Q.add_assoc _ _ _
      _ = ε / 2 + 0 := by rw [Q.add_right_neg]
      _ = ε / 2 := Q.add_zero _
  have e2 : a.seq n + ε / 2 + -(ε / 2) = a.seq n := by
    rw [Q.add_assoc, Q.add_right_neg, Q.add_zero]
  rw [e1, e2] at hfin; exact hfin

end RCauchy

abbrev Real : Type := Quotient RCauchy.setoid

namespace Real

def mk (a : RCauchy) : Real := Quotient.mk RCauchy.setoid a
def ofQ (q : Q) : Real := mk (RCauchy.const q)
def ofNat (n : Nat) : Real := ofQ (Q.ofNat n)

instance : OfNat Real n where
  ofNat := ofNat n

def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => mk (RCauchy.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.add_equiv ha hb))

def neg : Real → Real :=
  Quotient.lift (fun a => mk (RCauchy.neg a))
    (fun _ _ ha => Quotient.sound (RCauchy.neg_equiv ha))

def sub (a b : Real) : Real := add a (neg b)

def mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => mk (RCauchy.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.mul_equiv ha hb))

noncomputable def inv : Real → Real :=
  Quotient.lift (fun a => mk (RCauchy.inv a))
    (fun _ _ ha => Quotient.sound (RCauchy.inv_equiv ha))

noncomputable def div (a b : Real) : Real := mul a (inv b)

def le : Real → Real → Prop :=
  Quotient.lift₂ RCauchy.le (fun _ _ _ _ ha hb => propext (RCauchy.le_equiv ha hb))

def lt (a b : Real) : Prop := le a b ∧ a ≠ b

instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨sub⟩
instance : Mul Real := ⟨mul⟩
noncomputable instance : Div Real := ⟨div⟩
instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩

theorem add_comm (a b : Real) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) < ε
  rw [Q.add_comm (a.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem add_assoc (a b c : Real) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((a.seq n + b.seq n + c.seq n) - (a.seq n + (b.seq n + c.seq n))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem zero_add (a : Real) : (0 : Real) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (((0 : Q) + a.seq n) - a.seq n) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem add_zero (a : Real) : a + (0 : Real) = a := by rw [add_comm, zero_add]

theorem add_left_neg (a : Real) : -a + a = (0 : Real) := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((-a.seq n + a.seq n) - 0) < ε
  rw [Q.add_left_neg, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem add_right_neg (a : Real) : a + -a = (0 : Real) := by rw [add_comm, add_left_neg]

theorem mul_comm (a b : Real) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (a.seq n * b.seq n - b.seq n * a.seq n) < ε
  rw [Q.mul_comm, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem mul_assoc (a b c : Real) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (a.seq n * b.seq n * c.seq n - a.seq n * (b.seq n * c.seq n)) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem one_mul (a : Real) : (1 : Real) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((1 : Q) * a.seq n - a.seq n) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem mul_one (a : Real) : a * (1 : Real) = a := by rw [mul_comm, one_mul]

theorem add_left_comm (a b c : Real) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : Real) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem left_distrib (a b c : Real) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.abs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) < ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem right_distrib (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Real} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hnz : ¬ LimZero a.seq := by
    intro hz
    apply ha
    apply Quotient.sound
    intro ε hε
    obtain ⟨N, hN⟩ := hz ε hε
    refine ⟨N, fun n hn => ?_⟩
    show Q.abs (a.seq n - 0) < ε
    rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]; exact hN n hn
  exact Quotient.sound (RCauchy.mul_inv_equiv hnz)

theorem zero_lt_one : (0 : Real) < 1 := by
  refine ⟨?_, ?_⟩
  · intro ε hε; refine ⟨0, fun _ _ => ?_⟩
    show (0 : Q) ≤ (1 : Q) + ε
    have h1 := Q.add_le_add_left (Q.le_of_lt hε) (1 : Q)
    rw [Q.add_zero] at h1
    exact Q.le_trans (Q.le_of_lt Q.zero_lt_one) h1
  · intro h
    have heq : RCauchy.equiv (RCauchy.const 0) (RCauchy.const 1) := Quotient.exact h
    obtain ⟨N, hN⟩ := heq 1 Q.zero_lt_one
    have h1 : Q.abs ((0 : Q) - (1 : Q)) < 1 := hN N (Nat.le_refl N)
    have h2 : Q.abs ((0 : Q) - (1 : Q)) = 1 := by
      rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg, Q.abs_of_nonneg (Q.le_of_lt Q.zero_lt_one)]
    rw [h2] at h1
    exact Q.not_le_of_lt h1 (Q.le_refl 1)

theorem le_refl (a : Real) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  have h := Q.add_le_add_left (Q.le_of_lt hε) (a.seq n)
  rw [Q.add_zero] at h; exact h

theorem le_trans {a b c : Real} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  calc a.seq n ≤ b.seq n + ε / 2 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    _ ≤ (c.seq n + ε / 2) + ε / 2 := Q.add_le_add_right (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) _
    _ = c.seq n + ε := by rw [Q.add_assoc, Q.half_add_half]

theorem le_antisymm {a b : Real} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hle : Q.abs (a.seq n - b.seq n) ≤ ε / 2 := by
    rw [Q.abs_le_iff]
    constructor
    · have h' := Q.add_le_add_left hb (-(b.seq n) + -(ε / 2))
      have e1 : -b.seq n + -(ε / 2) + b.seq n = -(ε / 2) := by
        rw [Q.add_comm (-b.seq n), Q.add_assoc, Q.add_left_neg, Q.add_zero]
      have e2 : -b.seq n + -(ε / 2) + (a.seq n + ε / 2) = a.seq n - b.seq n := by
        rw [Q.add_assoc, Q.add_comm (-(ε / 2)), Q.add_assoc (a.seq n), Q.add_right_neg,
            Q.add_zero, Q.add_comm (-b.seq n)]; rfl
      rw [e1, e2] at h'; exact h'
    · have h' := Q.add_le_add_right ha (-b.seq n)
      have e : b.seq n + ε / 2 + -b.seq n = ε / 2 := by
        rw [Q.add_comm (b.seq n), Q.add_assoc, Q.add_right_neg, Q.add_zero]
      rw [e] at h'; exact h'
  have hhalf : ε / 2 < ε := by
    have hlt := Q.add_lt_add_left (Q.half_pos hε) (ε / 2)
    rw [Q.add_zero, Q.half_add_half] at hlt; exact hlt
  exact Q.lt_of_le_of_lt hle hhalf

theorem le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  by_cases h : RCauchy.le a b
  · exact Or.inl h
  · right
    obtain ⟨δ, hδ, N, hN⟩ := RCauchy.not_le_imp_pos_gap h
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : b.seq n ≤ a.seq n := by
      have h' := Q.add_le_add_left (Q.le_of_lt hδ) (b.seq n)
      rw [Q.add_zero] at h'
      exact Q.le_trans h' (hN n hn)
    have h2 := Q.add_le_add_left (Q.le_of_lt hε) (a.seq n)
    rw [Q.add_zero] at h2
    exact Q.le_trans h1 h2

theorem add_le_add_left {a b : Real} (h : a ≤ b) (c : Real) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  show c.seq n + a.seq n ≤ (c.seq n + b.seq n) + ε
  rw [Q.add_assoc]; exact Q.add_le_add_left (hN n hn) (c.seq n)

theorem mul_nonneg {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  obtain ⟨Ba, hBa, hba⟩ := a.bounded
  obtain ⟨Bb, hBb, hbb⟩ := b.bounded
  intro ε hε
  have hM : 0 < Ba + Bb := Q.add_lt_add hBa hBb |> fun h => by rw [Q.zero_add] at h; exact h
  have hδ : 0 < (ε / 2) / (Ba + Bb) := Q.div_pos (Q.half_pos hε) hM
  obtain ⟨N1, hN1⟩ := ha _ hδ
  obtain ⟨N2, hN2⟩ := hb _ hδ
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : (0 : Q) ≤ a.seq n + (ε / 2) / (Ba + Bb) := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 : (0 : Q) ≤ b.seq n + (ε / 2) / (Ba + Bb) := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Q.mul_nonneg h1 h2
  -- Expand (a + δ)(b + δ) ≥ 0, wait: even simpler, if a.seq n ≥ 0 and b.seq n ≥ 0, a*b ≥ 0 ≤ a*b + ε;
  -- if a.seq n < 0 then -a.seq n ≤ δ so -a*b ≤ δ * Bb < ε/2, etc.!
  show (0 : Q) ≤ a.seq n * b.seq n + ε
  rcases Q.le_total 0 (a.seq n) with han | han
  · rcases Q.le_total 0 (b.seq n) with hbn | hbn
    · exact Q.le_trans (Q.mul_nonneg han hbn)
        (by have := Q.add_le_add_left (Q.le_of_lt hε) (a.seq n * b.seq n); rw [Q.add_zero] at this; exact this)
    · have hnegb : -(b.seq n) ≤ (ε / 2) / (Ba + Bb) := by
        have h' := Q.add_le_add_left h2 (-(b.seq n))
        rw [Q.add_zero, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at h'; exact h'
      have hprod : -(a.seq n * b.seq n) ≤ ε := by
        rw [← Q.mul_neg]
        have hBaM : Ba ≤ Ba + Bb := by
          have := Q.add_le_add_left (Q.le_of_lt hBb) Ba; rw [Q.add_zero] at this; exact this
        have haBa : a.seq n ≤ Ba := Q.le_trans (Q.le_abs _) (hba n)
        calc a.seq n * (-b.seq n)
            ≤ Ba * ((ε / 2) / (Ba + Bb)) := Q.le_trans (Q.mul_le_mul_of_nonneg_left hnegb han)
                (Q.mul_le_mul_of_nonneg_right haBa (Q.le_of_lt hδ))
          _ ≤ (Ba + Bb) * ((ε / 2) / (Ba + Bb)) := Q.mul_le_mul_of_nonneg_right hBaM (Q.le_of_lt hδ)
          _ = ε / 2 := by rw [Q.mul_comm]; exact Q.div_mul_cancel (fun h => hM.2 h.symm)
          _ ≤ ε := by
              have hlt := Q.add_le_add_left (Q.le_of_lt (Q.half_pos hε)) (ε / 2)
              rw [Q.add_zero, Q.half_add_half] at hlt; exact hlt
      have h' := Q.add_le_add_left hprod (a.seq n * b.seq n)
      rw [Q.add_right_neg] at h'; exact h'
  · rcases Q.le_total 0 (b.seq n) with hbn | hbn
    · have hnega : -(a.seq n) ≤ (ε / 2) / (Ba + Bb) := by
        have h' := Q.add_le_add_left h1 (-(a.seq n))
        rw [Q.add_zero, ← Q.add_assoc, Q.add_left_neg, Q.zero_add] at h'; exact h'
      have hprod : -(a.seq n * b.seq n) ≤ ε := by
        rw [← Q.neg_mul]
        have hBbM : Bb ≤ Ba + Bb := by
          have := Q.add_le_add_right (Q.le_of_lt hBa) Bb; rw [Q.zero_add] at this; exact this
        have hbBb : b.seq n ≤ Bb := Q.le_trans (Q.le_abs _) (hbb n)
        calc (-a.seq n) * b.seq n
            ≤ ((ε / 2) / (Ba + Bb)) * Bb := Q.le_trans (Q.mul_le_mul_of_nonneg_right hnega hbn)
                (Q.mul_le_mul_of_nonneg_left hbBb (Q.le_of_lt hδ))
          _ ≤ ((ε / 2) / (Ba + Bb)) * (Ba + Bb) := Q.mul_le_mul_of_nonneg_left hBbM (Q.le_of_lt hδ)
          _ = ε / 2 := Q.div_mul_cancel (fun h => hM.2 h.symm)
          _ ≤ ε := by
              have hlt := Q.add_le_add_left (Q.le_of_lt (Q.half_pos hε)) (ε / 2)
              rw [Q.add_zero, Q.half_add_half] at hlt; exact hlt
      have h' := Q.add_le_add_left hprod (a.seq n * b.seq n)
      rw [Q.add_right_neg] at h'; exact h'
    · have hnega : 0 ≤ -(a.seq n) := by
        have := Q.add_le_add_left han (-a.seq n); rw [Q.add_left_neg, Q.add_zero] at this; exact this
      have hnegb : 0 ≤ -(b.seq n) := by
        have := Q.add_le_add_left hbn (-b.seq n); rw [Q.add_left_neg, Q.add_zero] at this; exact this
      have hprod : 0 ≤ a.seq n * b.seq n := by
        have := Q.mul_nonneg hnega hnegb
        rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this; exact this
      exact Q.le_trans hprod
        (by have := Q.add_le_add_left (Q.le_of_lt hε) (a.seq n * b.seq n); rw [Q.add_zero] at this; exact this)

/-! ### Derived ordered-field, Archimedean, and completeness properties of `Real` -/

attribute [local instance] Classical.propDecidable

theorem lt_iff_le_not_le {a b : Real} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, hne⟩; exact ⟨h1, fun h2 => hne (le_antisymm h1 h2)⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, fun heq => h2 (heq ▸ le_refl a)⟩

theorem le_of_lt {a b : Real} (h : a < b) : a ≤ b := h.1
theorem not_le_of_lt {a b : Real} (h : a < b) : ¬ (b ≤ a) := (lt_iff_le_not_le.mp h).2
theorem not_lt_of_le {a b : Real} (h : a ≤ b) : ¬ (b < a) := fun hlt => not_le_of_lt hlt h

theorem lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢; exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢; exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c := lt_of_lt_of_le h1 h2.1

instance : Trans (· ≤ · : Real → Real → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· ≤ · : Real → Real → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Real → Real → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : Real → Real → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem lt_or_ge (a b : Real) : a < b ∨ b ≤ a := by
  rcases le_total b a with h | h
  · exact Or.inr h
  · by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl (lt_iff_le_not_le.mpr ⟨h, hba⟩)

theorem sub_eq_add_neg (a b : Real) : a - b = a + -b := rfl
theorem sub_self (a : Real) : a - a = 0 := add_right_neg a

theorem neg_neg (a : Real) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [add_left_neg]
    _ = (-(-a) + -a) + a := by rw [← add_assoc]
    _ = 0 + a := by rw [add_left_neg]
    _ = a := zero_add a

theorem neg_zero : -(0 : Real) = 0 := by
  calc -(0 : Real) = -(0 : Real) + 0 := (add_zero _).symm
    _ = 0 := add_left_neg 0

theorem neg_add (a b : Real) : -(a + b) = -a + -b := by
  have e : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
      _ = 0 := zero_add 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [e]
    _ = (-(a + b) + (a + b)) + (-a + -b) := by rw [← add_assoc]
    _ = 0 + (-a + -b) := by rw [add_left_neg]
    _ = -a + -b := zero_add _

theorem zero_mul (a : Real) : (0 : Real) * a = 0 := by
  have h : (0 : Real) * a + (0 : Real) * a = (0 : Real) * a := by
    rw [← right_distrib, zero_add]
  calc (0 : Real) * a = (0 : Real) * a + 0 := (add_zero _).symm
    _ = (0 : Real) * a + ((0 : Real) * a + -((0 : Real) * a)) := by rw [add_right_neg]
    _ = ((0 : Real) * a + (0 : Real) * a) + -((0 : Real) * a) := by rw [← add_assoc]
    _ = (0 : Real) * a + -((0 : Real) * a) := by rw [h]
    _ = 0 := add_right_neg _

theorem mul_zero (a : Real) : a * (0 : Real) = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (a b : Real) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← right_distrib, add_right_neg, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [add_left_neg]
    _ = -(a * b) + (a * b + (-a) * b) := by rw [add_assoc]
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : Real) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {a b : Real} (h : a < b) (c : Real) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h1 := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1; exact h1

theorem add_lt_add_right {a b : Real} (h : a < b) (c : Real) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sub_nonneg {a b : Real} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_left h a
    rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_right_neg, zero_add] at h1; exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [add_right_neg] at h1; exact h1

theorem sub_pos {a b : Real} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_left h a
    rw [add_zero, sub_eq_add_neg, add_comm b (-a), ← add_assoc, add_right_neg, zero_add] at h1; exact h1
  · intro h
    have h1 := add_lt_add_right h (-a)
    rw [add_right_neg] at h1; exact h1

theorem neg_le_neg {a b : Real} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-b + -a)
  have e1 : -b + -a + a = -b := by rw [add_assoc, add_left_neg, add_zero]
  have e2 : -b + -a + b = -a := by rw [add_comm (-b) (-a), add_assoc, add_left_neg, add_zero]
  rw [e1, e2] at h1; exact h1

theorem mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1; exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : Real} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have h1 : inv a * (a * b) = inv a * 0 := by rw [← h0]
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel ha0, one_mul, mul_zero] at h1
  exact hb0 h1

theorem mul_lt_mul_of_pos_left {a b c : Real} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos hc (sub_pos.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1; exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {a b c : Real} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : Real} (ha : 0 < a) : 0 < inv a := by
  rcases lt_or_ge 0 (inv a) with h | h
  · exact h
  · exfalso
    have ha0 : a ≠ 0 := fun h0 => ha.2 h0.symm
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel ha0, mul_zero] at h1
    exact not_le_of_lt zero_lt_one h1

theorem div_pos {a b : Real} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem div_mul_cancel {a b : Real} (hb : b ≠ 0) : (a / b) * b = a := by
  show a * inv b * b = a
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]

theorem mul_div_cancel_left {a b : Real} (ha : a ≠ 0) : a * (b / a) = b := by
  rw [mul_comm]; exact div_mul_cancel ha

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := Quotient.sound (RCauchy.equiv_refl _)
theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := Quotient.sound (RCauchy.equiv_refl _)
theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := Quotient.sound (RCauchy.equiv_refl _)
theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := Quotient.sound (RCauchy.equiv_refl _)

theorem ofQ_le_iff {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    rcases Q.le_total p q with hpq | hqp
    · exact hpq
    · by_cases heq : p = q
      · rw [heq]; exact Q.le_refl q
      · exfalso
        have hlt : q < p := ⟨hqp, fun h0 => heq h0.symm⟩
        have hpos : (0 : Q) < (p - q) / 2 := Q.half_pos (Q.sub_pos.mpr hlt)
        obtain ⟨N, hN⟩ := h ((p - q) / 2) hpos
        have h1 : p ≤ q + (p - q) / 2 := hN N (Nat.le_refl N)
        have h2 := Q.add_le_add_right h1 (-q)
        have e1 : q + (p - q) / 2 + -q = (p - q) / 2 := by
          rw [Q.add_comm q, Q.add_assoc, Q.add_right_neg, Q.add_zero]
        rw [e1] at h2
        have h3 : (p - q) / 2 < p - q := by
          have hl := Q.add_lt_add_left hpos ((p - q) / 2)
          rw [Q.add_zero, Q.half_add_half] at hl; exact hl
        exact Q.not_le_of_lt h3 h2
  · intro h ε hε; refine ⟨0, fun _ _ => ?_⟩
    have h1 := Q.add_le_add_left (Q.le_of_lt hε) q; rw [Q.add_zero] at h1
    exact Q.le_trans h h1

theorem ofQ_lt_iff {p q : Q} : ofQ p < ofQ q ↔ p < q := by
  rw [lt_iff_le_not_le, Q.lt_iff_le_not_le, ofQ_le_iff, ofQ_le_iff]

theorem two_eq_one_add_one : (2 : Real) = 1 + 1 := by
  have h2 : (2 : Q) = 1 + 1 := by
    apply Quotient.sound; show (2 : Int) * (1 : Int) = (1 * 1 + 1 * 1) * (1 : Int); omega
  exact (ofQ_add 1 1).symm.trans (congrArg ofQ h2.symm)

theorem two_pos : (0 : Real) < 2 := by
  rw [two_eq_one_add_one]
  have := add_lt_add zero_lt_one zero_lt_one; rw [zero_add] at this; exact this

theorem two_ne_zero : (2 : Real) ≠ 0 := fun h => two_pos.2 h.symm

theorem half_add_half (a : Real) : a / 2 + a / 2 = a := by
  calc a / 2 + a / 2 = (a / 2) * 1 + (a / 2) * 1 := by rw [mul_one]
    _ = (a / 2) * (1 + 1) := (left_distrib _ _ _).symm
    _ = (a / 2) * 2 := by rw [← two_eq_one_add_one]
    _ = a := div_mul_cancel two_ne_zero

theorem half_pos {a : Real} (ha : 0 < a) : 0 < a / 2 := div_pos ha two_pos

noncomputable def abs (a : Real) : Real := if 0 ≤ a then a else -a
noncomputable def maxR (a b : Real) : Real := if a ≤ b then b else a
noncomputable def minR (a b : Real) : Real := if a ≤ b then a else b

theorem abs_of_nonneg {a : Real} (h : 0 ≤ a) : abs a = a := by
  unfold abs; simp only [h, ite_true]
theorem abs_of_neg {a : Real} (h : a < 0) : abs a = -a := by
  unfold abs; have hn := not_le_of_lt h; simp only [hn, ite_false]

theorem abs_of_nonpos {a : Real} (h : a ≤ 0) : abs a = -a := by
  by_cases h0 : 0 ≤ a
  · have heq : a = 0 := le_antisymm h h0
    rw [heq, abs_of_nonneg (le_refl 0), neg_zero]
  · unfold abs; simp only [h0, ite_false]

theorem abs_nonneg (a : Real) : 0 ≤ abs a := by
  unfold abs; by_cases h : 0 ≤ a
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    have hlt : a ≤ 0 := (le_total 0 a).resolve_left h
    have := neg_le_neg hlt; rw [neg_zero] at this; exact this

theorem abs_neg (a : Real) : abs (-a) = abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
    have hn : -a ≤ 0 := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    rw [abs_of_nonpos hn, neg_neg]
  · rw [abs_of_nonpos h]
    have hp : 0 ≤ -a := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    rw [abs_of_nonneg hp]

theorem le_abs (a : Real) : a ≤ abs a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact le_refl a
  · exact le_trans h (abs_nonneg a)

theorem neg_le_abs (a : Real) : -a ≤ abs a := by
  rw [← abs_neg]; exact le_abs (-a)

theorem abs_le_iff {a b : Real} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs a) h); rw [neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]; have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_lt_iff {a b : Real} : abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs a) h⟩
    have h1 := lt_of_le_of_lt (neg_le_abs a) h
    have h2 := add_lt_add_left h1 (a + -b)
    have e1 : a + -b + -a = -b := by rw [add_comm a (-b), add_assoc, add_right_neg, add_zero]
    have e2 : a + -b + b = a := by rw [add_assoc, add_left_neg, add_zero]
    rw [e1, e2] at h2; exact h2
  · intro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; exact h2
    · rw [abs_of_nonpos ha]
      have h3 := add_lt_add_left h1 (b + -a)
      have e1 : b + -a + -b = -a := by rw [add_comm b (-a), add_assoc, add_right_neg, add_zero]
      have e2 : b + -a + a = b := by rw [add_assoc, add_left_neg, add_zero]
      rw [e1, e2] at h3; exact h3

theorem abs_add_le (a b : Real) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    exact add_le_add (abs_le_iff.mp (le_refl (abs a))).1 (abs_le_iff.mp (le_refl (abs b))).1
  · exact add_le_add (le_abs a) (le_abs b)

theorem abs_sub_comm (a b : Real) : abs (a - b) = abs (b - a) := by
  rw [← abs_neg]; congr 1
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]

theorem abs_sub_le (a b c : Real) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have e : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        add_left_neg, zero_add]
  rw [e]; exact abs_add_le _ _

theorem abs_mul (a b : Real) : abs (a * b) = abs a * abs b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hnb : 0 ≤ -b := by have := neg_le_neg hb; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha hnb); rw [mul_neg, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hab, mul_neg]
  · have hna : 0 ≤ -a := by have := neg_le_neg ha; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg hna hb); rw [neg_mul, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have hna : 0 ≤ -a := by have := neg_le_neg ha; rw [neg_zero] at this; exact this
    have hnb : 0 ≤ -b := by have := neg_le_neg hb; rw [neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by
      have := mul_nonneg hna hnb; rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_ofQ (q : Q) : abs (ofQ q) = ofQ (Q.abs q) := by
  rcases Q.le_total 0 q with h | h
  · rw [Q.abs_of_nonneg h, abs_of_nonneg (ofQ_le_iff.mpr h)]
  · rw [Q.abs_of_nonpos h, abs_of_nonpos (ofQ_le_iff.mpr h), ofQ_neg]

theorem le_maxR_left (a b : Real) : a ≤ maxR a b := by
  unfold maxR; by_cases h : a ≤ b
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact le_refl a

theorem le_maxR_right (a b : Real) : b ≤ maxR a b := by
  unfold maxR; by_cases h : a ≤ b
  · simp only [h, ite_true]; exact le_refl b
  · simp only [h, ite_false]; exact (le_total a b).resolve_left h

theorem minR_le_left (a b : Real) : minR a b ≤ a := by
  unfold minR; by_cases h : a ≤ b
  · simp only [h, ite_true]; exact le_refl a
  · simp only [h, ite_false]; exact (le_total a b).resolve_left h

theorem minR_le_right (a b : Real) : minR a b ≤ b := by
  unfold minR; by_cases h : a ≤ b
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact le_refl b

theorem minR_pos {a b : Real} (ha : 0 < a) (hb : 0 < b) : 0 < minR a b := by
  unfold minR; by_cases h : a ≤ b
  · simp only [h, ite_true]; exact ha
  · simp only [h, ite_false]; exact hb

theorem exists_nat_gt (x : Real) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ a =>
  obtain ⟨B, _, hba⟩ := a.bounded
  obtain ⟨n, hn⟩ := Q.exists_nat_gt B
  refine ⟨n, ?_⟩
  have h1 : mk a ≤ ofQ B := by
    intro ε hε; refine ⟨0, fun k _ => ?_⟩
    have hk : a.seq k ≤ B := Q.le_trans (Q.le_abs _) (hba k)
    have h' := Q.add_le_add_left (Q.le_of_lt hε) B; rw [Q.add_zero] at h'
    exact Q.le_trans hk h'
  exact lt_of_le_of_lt h1 (ofQ_lt_iff.mpr hn)

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [Q.ofNat_add, ofQ_add]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < ofNat n :=
  ofQ_lt_iff.mpr (Q.ofNat_pos hn)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le_iff.mpr (Q.ofNat_le_ofNat h)

theorem exists_Q_pos_lt {ε : Real} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ ofQ q < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (inv ε)
  have hpos : (0 : Q) < Q.ofNat (n + 1) := Q.ofNat_pos (Nat.succ_pos n)
  refine ⟨(1 : Q) / Q.ofNat (n + 1), Q.div_pos Q.zero_lt_one hpos, ?_⟩
  have h1 : inv ε < ofNat (n + 1) := lt_of_lt_of_le hn (ofNat_le_ofNat (Nat.le_succ n))
  have hε0 : ε ≠ 0 := fun h => hε.2 h.symm
  have h2 := mul_lt_mul_of_pos_left h1 hε
  rw [mul_inv_cancel hε0] at h2
  have hq : ofQ ((1 : Q) / Q.ofNat (n + 1)) * ofNat (n + 1) = 1 := by
    unfold ofNat; rw [← ofQ_mul, Q.div_mul_cancel (fun h => hpos.2 h.symm)]; rfl
  have h3 := mul_lt_mul_of_pos_left h2 (ofQ_lt_iff.mpr (Q.div_pos Q.zero_lt_one hpos))
  rw [mul_one, ← mul_assoc, mul_comm (ofQ _) ε, mul_assoc, hq, mul_one] at h3
  exact h3

/-! ### Powers of `1/2` -/

noncomputable def twoPowInv : Nat → Real
  | 0 => 1
  | n + 1 => twoPowInv n / 2

theorem twoPowInv_pos (n : Nat) : 0 < twoPowInv n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact half_pos ih

theorem twoPowInv_nonneg (n : Nat) : 0 ≤ twoPowInv n := (twoPowInv_pos n).1

theorem twoPowInv_add_self (n : Nat) : twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n :=
  half_add_half (twoPowInv n)

theorem twoPowInv_le_of_le {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih =>
    have hstep : twoPowInv (k + 1) ≤ twoPowInv k := by
      have h1 := add_le_add_left (twoPowInv_nonneg (k + 1)) (twoPowInv (k + 1))
      rw [add_zero, twoPowInv_add_self] at h1; exact h1
    exact le_trans hstep ih

theorem twoPowInv_mul_two_pow (n : Nat) : twoPowInv n * ofNat (2 ^ n) = 1 := by
  induction n with
  | zero => show (1 : Real) * 1 = 1; exact mul_one 1
  | succ n ih =>
    have hpow : ofNat (2 ^ (n + 1)) = 2 * ofNat (2 ^ n) := by
      have hnat : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      rw [hnat, ofNat_add, two_eq_one_add_one, right_distrib, one_mul]
    rw [twoPowInv, hpow, ← mul_assoc, div_mul_cancel two_ne_zero]
    exact ih

theorem twoPowInv_lt_of_pos {ε : Real} (hε : 0 < ε) : ∃ N : Nat, twoPowInv N < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (inv ε)
  refine ⟨N, ?_⟩
  have hle : N < 2 ^ N := Nat.lt_two_pow_self
  have h1 : inv ε < ofNat (2 ^ N) := lt_of_lt_of_le hN (ofNat_le_ofNat (Nat.le_of_lt hle))
  have hε0 : ε ≠ 0 := fun h => hε.2 h.symm
  have h2 := mul_lt_mul_of_pos_left h1 hε
  rw [mul_inv_cancel hε0] at h2
  have h3 := mul_lt_mul_of_pos_left h2 (twoPowInv_pos N)
  rw [mul_one, ← mul_assoc, mul_comm (twoPowInv N) ε, mul_assoc,
      twoPowInv_mul_two_pow, mul_one] at h3
  exact h3

noncomputable def geoSum : Nat → Real
  | 0 => 0
  | n + 1 => geoSum n + twoPowInv (n + 1)

theorem geoSum_eq (n : Nat) : geoSum n + twoPowInv n = 1 := by
  induction n with
  | zero => show 0 + (1 : Real) = 1; exact zero_add 1
  | succ n ih =>
    unfold geoSum
    rw [add_assoc, twoPowInv_add_self, ih]

theorem geoSum_le_one (n : Nat) : geoSum n ≤ 1 := by
  have h := add_le_add_left (twoPowInv_nonneg n) (geoSum n)
  rw [add_zero, geoSum_eq] at h; exact h

/-! ### Density of `Q` and Cauchy Completeness of `Real` -/

theorem exists_Q_near (x : Real) {ε : Q} (hε : 0 < ε) :
    ∃ q : Q, abs (x - ofQ q) < ofQ ε := by
  induction x using Quotient.ind with | _ a =>
  obtain ⟨N, hN⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
  refine ⟨a.seq N, ?_⟩
  have hle : abs (mk a - ofQ (a.seq N)) ≤ ofQ (ε / 2) := by
    rw [abs_le_iff]
    constructor
    · intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      show -(ε / 2) ≤ (a.seq n - a.seq N) + δ
      have h1 := (Q.abs_lt_iff.mp (hN n N hn (Nat.le_refl N))).1
      have h2 := Q.add_le_add_left (Q.le_of_lt hδ) (a.seq n - a.seq N)
      rw [Q.add_zero] at h2
      exact Q.le_trans (Q.le_of_lt h1) h2
    · intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      show a.seq n - a.seq N ≤ ε / 2 + δ
      have h1 := (Q.abs_lt_iff.mp (hN n N hn (Nat.le_refl N))).2
      have h2 := Q.add_le_add_left (Q.le_of_lt hδ) (ε / 2)
      rw [Q.add_zero] at h2
      exact Q.le_trans (Q.le_of_lt h1) h2
  have hlt : ε / 2 < ε := by
    have h := Q.add_lt_add_left (Q.half_pos hε) (ε / 2)
    rw [Q.add_zero, Q.half_add_half] at h; exact h
  exact lt_of_le_of_lt hle (ofQ_lt_iff.mpr hlt)

def IsRealCauchy (s : Nat → Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (s m - s n) < ε

def RealConvergesTo (s : Nat → Real) (L : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (s n - L) < ε

theorem complete {s : Nat → Real} (hs : IsRealCauchy s) :
    ∃ L : Real, RealConvergesTo s L := by
  have hq_ex : ∀ n : Nat, ∃ q : Q, abs (s n - ofQ q) < ofQ ((1 : Q) / Q.ofNat (n + 1)) := fun n =>
    exists_Q_near (s n) (Q.div_pos Q.zero_lt_one (Q.ofNat_pos (Nat.succ_pos n)))
  let q : Nat → Q := fun n => Classical.choose (hq_ex n)
  have hq : ∀ n : Nat, abs (s n - ofQ (q n)) < ofQ ((1 : Q) / Q.ofNat (n + 1)) :=
    fun n => Classical.choose_spec (hq_ex n)
  have hqc : IsQCauchy q := by
    intro ε hε
    have hε3 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := Q.exists_inv_nat_lt hε3
    obtain ⟨N2, hN2⟩ := hs (ofQ (ε / 2)) (ofQ_lt_iff.mpr (Q.half_pos hε))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    rw [← ofQ_lt_iff, ← abs_ofQ, ofQ_sub]
    have hm1 : (1 : Q) / Q.ofNat (m + 1) ≤ (1 : Q) / Q.ofNat (N1 + 1) := by
      have hle : Q.ofNat (N1 + 1) ≤ Q.ofNat (m + 1) :=
        Q.ofNat_le_ofNat (Nat.succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) hm))
      have hp1 : (0 : Q) < Q.ofNat (N1 + 1) := Q.ofNat_pos (Nat.succ_pos N1)
      have hp2 : (0 : Q) < Q.ofNat (m + 1) := Q.ofNat_pos (Nat.succ_pos m)
      have h1 := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt (Q.inv_pos hp1))
      rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel (fun h => hp1.2 h.symm)] at h1
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos hp2))
      rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (fun h => hp2.2 h.symm), Q.mul_one] at h2
      show (1 : Q) * Q.inv (Q.ofNat (m + 1)) ≤ (1 : Q) * Q.inv (Q.ofNat (N1 + 1))
      rw [Q.one_mul, Q.one_mul]; exact h2
    have hn1 : (1 : Q) / Q.ofNat (n + 1) ≤ (1 : Q) / Q.ofNat (N1 + 1) := by
      have hle : Q.ofNat (N1 + 1) ≤ Q.ofNat (n + 1) :=
        Q.ofNat_le_ofNat (Nat.succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) hn))
      have hp1 : (0 : Q) < Q.ofNat (N1 + 1) := Q.ofNat_pos (Nat.succ_pos N1)
      have hp2 : (0 : Q) < Q.ofNat (n + 1) := Q.ofNat_pos (Nat.succ_pos n)
      have h1 := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt (Q.inv_pos hp1))
      rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel (fun h => hp1.2 h.symm)] at h1
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos hp2))
      rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (fun h => hp2.2 h.symm), Q.mul_one] at h2
      show (1 : Q) * Q.inv (Q.ofNat (n + 1)) ≤ (1 : Q) * Q.inv (Q.ofNat (N1 + 1))
      rw [Q.one_mul, Q.one_mul]; exact h2
    have hsm : abs (ofQ (q m) - s m) < ofQ ((ε / 2) / 2) := by
      rw [abs_sub_comm]
      exact lt_trans (hq m) (ofQ_lt_iff.mpr (Q.lt_of_le_of_lt hm1 hN1))
    have hsn : abs (s n - ofQ (q n)) < ofQ ((ε / 2) / 2) :=
      lt_trans (hq n) (ofQ_lt_iff.mpr (Q.lt_of_le_of_lt hn1 hN1))
    have hmn : abs (s m - s n) < ofQ (ε / 2) :=
      hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    calc abs (ofQ (q m) - ofQ (q n))
        ≤ abs (ofQ (q m) - s m) + abs (s m - ofQ (q n)) := abs_sub_le _ _ _
      _ ≤ abs (ofQ (q m) - s m) + (abs (s m - s n) + abs (s n - ofQ (q n))) :=
          add_le_add_left (abs_sub_le _ _ _) _
      _ < ofQ ((ε / 2) / 2) + (ofQ (ε / 2) + ofQ ((ε / 2) / 2)) :=
          add_lt_add hsm (add_lt_add hmn hsn)
      _ = ofQ (((ε / 2) / 2 + (ε / 2) / 2) + ε / 2) := by
          rw [ofQ_add, ofQ_add, add_comm (ofQ (ε / 2)), ← add_assoc]
      _ = ofQ ε := by rw [Q.half_add_half, Q.half_add_half]
  let L : Real := mk ⟨q, hqc⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_Q_pos_lt hε
  obtain ⟨N1, hN1⟩ := Q.exists_inv_nat_lt (Q.half_pos hδ)
  obtain ⟨N2, hN2⟩ := hqc ((δ / 2) / 2) (Q.half_pos (Q.half_pos hδ))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : abs (s n - ofQ (q n)) < ofQ (δ / 2) := by
    have hle : Q.ofNat (N1 + 1) ≤ Q.ofNat (n + 1) :=
      Q.ofNat_le_ofNat (Nat.succ_le_succ (Nat.le_trans (Nat.le_max_left _ _) hn))
    have hp1 : (0 : Q) < Q.ofNat (N1 + 1) := Q.ofNat_pos (Nat.succ_pos N1)
    have hp2 : (0 : Q) < Q.ofNat (n + 1) := Q.ofNat_pos (Nat.succ_pos n)
    have hinv : (1 : Q) / Q.ofNat (n + 1) ≤ (1 : Q) / Q.ofNat (N1 + 1) := by
      have ha := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt (Q.inv_pos hp1))
      rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel (fun h => hp1.2 h.symm)] at ha
      have hb := Q.mul_le_mul_of_nonneg_right ha (Q.le_of_lt (Q.inv_pos hp2))
      rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (fun h => hp2.2 h.symm), Q.mul_one] at hb
      show (1 : Q) * Q.inv (Q.ofNat (n + 1)) ≤ (1 : Q) * Q.inv (Q.ofNat (N1 + 1))
      rw [Q.one_mul, Q.one_mul]; exact hb
    exact lt_trans (hq n) (ofQ_lt_iff.mpr (Q.lt_of_le_of_lt hinv hN1))
  have h2 : abs (ofQ (q n) - L) ≤ ofQ ((δ / 2) / 2) := by
    rw [abs_le_iff]
    constructor
    · intro η hη
      refine ⟨max N1 N2, fun m hm => ?_⟩
      show -((δ / 2) / 2) ≤ (q n - q m) + η
      have hnm := (Q.abs_lt_iff.mp (hN2 n m (Nat.le_trans (Nat.le_max_right _ _) hn)
                                           (Nat.le_trans (Nat.le_max_right _ _) hm))).1
      have h' := Q.add_le_add_left (Q.le_of_lt hη) (q n - q m); rw [Q.add_zero] at h'
      exact Q.le_trans (Q.le_of_lt hnm) h'
    · intro η hη
      refine ⟨max N1 N2, fun m hm => ?_⟩
      show q n - q m ≤ (δ / 2) / 2 + η
      have hnm := (Q.abs_lt_iff.mp (hN2 n m (Nat.le_trans (Nat.le_max_right _ _) hn)
                                           (Nat.le_trans (Nat.le_max_right _ _) hm))).2
      have h' := Q.add_le_add_left (Q.le_of_lt hη) ((δ / 2) / 2); rw [Q.add_zero] at h'
      exact Q.le_trans (Q.le_of_lt hnm) h'
  have h2' : abs (ofQ (q n) - L) < ofQ (δ / 2) := by
    have hlt : (δ / 2) / 2 < δ / 2 := by
      have h := Q.add_lt_add_left (Q.half_pos (Q.half_pos hδ)) ((δ / 2) / 2)
      rw [Q.add_zero, Q.half_add_half] at h; exact h
    exact lt_of_le_of_lt h2 (ofQ_lt_iff.mpr hlt)
  calc abs (s n - L)
      ≤ abs (s n - ofQ (q n)) + abs (ofQ (q n) - L) := abs_sub_le _ _ _
    _ < ofQ (δ / 2) + ofQ (δ / 2) := add_lt_add h1 h2'
    _ = ofQ δ := by rw [← ofQ_add, Q.half_add_half]
    _ < ε := hδε

theorem le_of_realConvergesTo {s : Nat → Real} {L c : Real}
    (hs : RealConvergesTo s L) (hle : ∀ n, s n ≤ c) : L ≤ c := by
  rcases le_total L c with h | h
  · exact h
  · by_cases heq : L = c
    · rw [heq]; exact le_refl c
    · exfalso
      have hlt : c < L := ⟨h, fun h0 => heq h0.symm⟩
      obtain ⟨N, hN⟩ := hs (L - c) (sub_pos.mpr hlt)
      have h1 := (abs_lt_iff.mp (hN N (Nat.le_refl N))).1
      have h2 := add_lt_add_right h1 L
      have e1 : s N - L + L = s N := by
        rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]
      have e2 : -(L - c) + L = c := by
        rw [sub_eq_add_neg, neg_add, neg_neg, add_comm (-L) c, add_assoc, add_left_neg, add_zero]
      rw [e1, e2] at h2
      exact not_le_of_lt h2 (hle N)

theorem ge_of_realConvergesTo {s : Nat → Real} {L c : Real}
    (hs : RealConvergesTo s L) (hge : ∀ n, c ≤ s n) : c ≤ L := by
  have hs' : RealConvergesTo (fun n => -s n) (-L) := by
    intro ε hε; obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun n hn => ?_⟩
    have e : -s n - -L = -(s n - L) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [e, abs_neg]; exact hN n hn
  have h := le_of_realConvergesTo hs' (fun n => neg_le_neg (hge n))
  have := neg_le_neg h; rw [neg_neg, neg_neg] at this; exact this

/-! ### Least Upper Bound Property (`exists_sSup`) via Bisection -/

theorem exists_sSup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) :
    ∃ s : Real, (∀ x, S x → x ≤ s) ∧ (∀ w, (∀ x, S x → x ≤ w) → s ≤ w) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  let b0 : Real := maxR (x0 + 1) M
  let step : Real × Real → Real × Real := fun p =>
    let m := (p.1 + p.2) / 2
    if ∀ x, S x → x ≤ m then (p.1, m) else (m, p.2)
  let seq : Nat → Real × Real := Nat.rec (x0, b0) (fun _ p => step p)
  have hinv : ∀ n, (∀ x, S x → x ≤ (seq n).2) ∧ (∃ x, S x ∧ (seq n).1 ≤ x) ∧
      (seq n).2 - (seq n).1 = (b0 - x0) * twoPowInv n := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x hx => le_trans (hM x hx) (le_maxR_right _ _), ⟨x0, hx0, le_refl x0⟩, ?_⟩
      show b0 - x0 = (b0 - x0) * 1; exact (mul_one _).symm
    | succ n ih =>
      obtain ⟨hub, hlb, hlen⟩ := ih
      change (∀ x, S x → x ≤ (step (seq n)).2) ∧ (∃ x, S x ∧ (step (seq n)).1 ≤ x) ∧
             (step (seq n)).2 - (step (seq n)).1 = (b0 - x0) * twoPowInv (n + 1)
      unfold step
      dsimp only
      by_cases hm : ∀ x, S x → x ≤ ((seq n).1 + (seq n).2) / 2
      · rw [ite_eq_left_iff.mpr (fun h => (h hm).elim)]
        refine ⟨hm, hlb, ?_⟩
        have e : ((seq n).1 + (seq n).2) / 2 - (seq n).1 = ((seq n).2 - (seq n).1) / 2 := by
          have hh : (seq n).1 * inv 2 + (seq n).1 * inv 2 = (seq n).1 := half_add_half _
          show ((seq n).1 + (seq n).2) * inv 2 + -(seq n).1 = ((seq n).2 + -(seq n).1) * inv 2
          rw [right_distrib, right_distrib, neg_mul]
          calc (seq n).1 * inv 2 + (seq n).2 * inv 2 + -(seq n).1
              = (seq n).1 * inv 2 + (seq n).2 * inv 2 + -((seq n).1 * inv 2 + (seq n).1 * inv 2) := by
                rw [hh]
            _ = (seq n).2 * inv 2 + -((seq n).1 * inv 2) := by
                rw [neg_add, add_comm ((seq n).1 * inv 2), add_assoc,
                    ← add_assoc ((seq n).1 * inv 2), add_right_neg, zero_add]
        rw [e, hlen, twoPowInv]; show ((b0 - x0) * twoPowInv n) * inv 2 = (b0 - x0) * (twoPowInv n * inv 2)
        exact mul_assoc _ _ _
      · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim)]
        refine ⟨hub, ?_, ?_⟩
        · have : ∃ x, S x ∧ ¬ (x ≤ ((seq n).1 + (seq n).2) / 2) := by
            apply Classical.byContradiction; intro hc; apply hm; intro x hx
            exact Classical.byContradiction fun hle => hc ⟨x, hx, hle⟩
          obtain ⟨x, hx, hnot⟩ := this
          exact ⟨x, hx, (le_total _ x).resolve_right hnot⟩
        · have e : (seq n).2 - ((seq n).1 + (seq n).2) / 2 = ((seq n).2 - (seq n).1) / 2 := by
            have hh : (seq n).2 * inv 2 + (seq n).2 * inv 2 = (seq n).2 := half_add_half _
            show (seq n).2 + -(((seq n).1 + (seq n).2) * inv 2) = ((seq n).2 + -(seq n).1) * inv 2
            rw [right_distrib, right_distrib, neg_mul, neg_add]
            calc (seq n).2 + (-((seq n).1 * inv 2) + -((seq n).2 * inv 2))
                = ((seq n).2 * inv 2 + (seq n).2 * inv 2) + (-((seq n).1 * inv 2) + -((seq n).2 * inv 2)) := by
                  rw [hh]
              _ = (seq n).2 * inv 2 + -((seq n).1 * inv 2) := by
                  rw [add_comm (-((seq n).1 * inv 2)), add_assoc ((seq n).2 * inv 2),
                      ← add_assoc ((seq n).2 * inv 2) (-((seq n).2 * inv 2)),
                      add_right_neg, zero_add]
          rw [e, hlen, twoPowInv]; show ((b0 - x0) * twoPowInv n) * inv 2 = (b0 - x0) * (twoPowInv n * inv 2)
          exact mul_assoc _ _ _
  have hmono : ∀ n, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
    intro n
    have hab : (seq n).1 ≤ (seq n).2 := by
      obtain ⟨hub, ⟨x, hx, hlb⟩, _⟩ := hinv n
      exact le_trans hlb (hub x hx)
    have hmid1 : (seq n).1 ≤ ((seq n).1 + (seq n).2) / 2 := by
      have h := mul_le_mul_of_nonneg_right (add_le_add_left hab (seq n).1) (le_of_lt (inv_pos two_pos))
      show (seq n).1 ≤ ((seq n).1 + (seq n).2) * inv 2
      have e : ((seq n).1 + (seq n).1) * inv 2 = (seq n).1 := by
        rw [right_distrib]; exact half_add_half _
      rw [e] at h; exact h
    have hmid2 : ((seq n).1 + (seq n).2) / 2 ≤ (seq n).2 := by
      have h := mul_le_mul_of_nonneg_right (add_le_add_right hab (seq n).2) (le_of_lt (inv_pos two_pos))
      show ((seq n).1 + (seq n).2) * inv 2 ≤ (seq n).2
      have e : ((seq n).2 + (seq n).2) * inv 2 = (seq n).2 := by
        rw [right_distrib]; exact half_add_half _
      rw [e] at h; exact h
    change (seq n).1 ≤ (step (seq n)).1 ∧ (step (seq n)).2 ≤ (seq n).2
    unfold step; dsimp only
    by_cases hm : ∀ x, S x → x ≤ ((seq n).1 + (seq n).2) / 2
    · rw [ite_eq_left_iff.mpr (fun h => (h hm).elim)]; exact ⟨le_refl _, hmid2⟩
    · rw [ite_eq_right_iff.mpr (fun h => (hm h).elim)]; exact ⟨hmid1, le_refl _⟩
  have hmono_le : ∀ {m n}, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq m).2 := by
    intro m n h
    induction h with
    | refl => exact ⟨le_refl _, le_refl _⟩
    | @step k _ ih => exact ⟨le_trans ih.1 (hmono k).1, le_trans (hmono k).2 ih.2⟩
  have hb0_pos : 0 < b0 - x0 := by
    apply sub_pos.mpr
    have h1 : x0 < x0 + 1 := by have := add_lt_add_left zero_lt_one x0; rw [add_zero] at this; exact this
    exact lt_of_lt_of_le h1 (le_maxR_left _ _)
  have hcauchy : IsRealCauchy (fun n => (seq n).2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := twoPowInv_lt_of_pos (div_pos hε hb0_pos)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hm_in : (seq N).1 ≤ (seq m).2 ∧ (seq m).2 ≤ (seq N).2 := by
      obtain ⟨hub, ⟨x, hx, hlb⟩, _⟩ := hinv m
      exact ⟨le_trans (hmono_le hm).1 (le_trans hlb (hub x hx)), (hmono_le hm).2⟩
    have hn_in : (seq N).1 ≤ (seq n).2 ∧ (seq n).2 ≤ (seq N).2 := by
      obtain ⟨hub, ⟨x, hx, hlb⟩, _⟩ := hinv n
      exact ⟨le_trans (hmono_le hn).1 (le_trans hlb (hub x hx)), (hmono_le hn).2⟩
    have hdiff : abs ((seq m).2 - (seq n).2) ≤ (seq N).2 - (seq N).1 := by
      rw [abs_le_iff]
      constructor
      · have h1 := add_le_add hm_in.1 (neg_le_neg hn_in.2)
        have e : -((seq N).2 - (seq N).1) = (seq N).1 + -(seq N).2 := by
          rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [e]; exact h1
      · exact add_le_add hm_in.2 (neg_le_neg hn_in.1)
    calc abs ((seq m).2 - (seq n).2)
        ≤ (seq N).2 - (seq N).1 := hdiff
      _ = (b0 - x0) * twoPowInv N := (hinv N).2.2
      _ < (b0 - x0) * (ε / (b0 - x0)) := mul_lt_mul_of_pos_left hN hb0_pos
      _ = ε := mul_div_cancel_left (fun h => hb0_pos.2 h.symm)
  obtain ⟨L, hL⟩ := complete hcauchy
  have hLa : RealConvergesTo (fun n => (seq n).1) L := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hL (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := twoPowInv_lt_of_pos (div_pos (half_pos hε) hb0_pos)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 : abs ((seq n).1 - (seq n).2) < ε / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by rw [(hinv n).2.2]; exact mul_nonneg hb0_pos.1 (twoPowInv_nonneg n)),
          (hinv n).2.2]
      calc (b0 - x0) * twoPowInv n
          ≤ (b0 - x0) * twoPowInv N2 := mul_le_mul_of_nonneg_left
              (twoPowInv_le_of_le (Nat.le_trans (Nat.le_max_right _ _) hn)) hb0_pos.1
        _ < (b0 - x0) * ((ε / 2) / (b0 - x0)) := mul_lt_mul_of_pos_left hN2 hb0_pos
        _ = ε / 2 := mul_div_cancel_left (fun h => hb0_pos.2 h.symm)
    calc abs ((seq n).1 - L)
        ≤ abs ((seq n).1 - (seq n).2) + abs ((seq n).2 - L) := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      _ = ε := half_add_half ε
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    exact ge_of_realConvergesTo hL (fun n => (hinv n).1 x hx)
  · intro w hw
    apply le_of_realConvergesTo hLa
    intro n
    obtain ⟨_, ⟨x, hx, hlb⟩, _⟩ := hinv n
    exact le_trans hlb (hw x hx)

end Real

/-! ## Part 3: Ordered Banach Spaces and the Banach Space `ℓ^∞` (`LInf`) -/

structure OrderedBanachSpace where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : Real → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x
  norm : carrier → Real
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ a x, norm (smul a x) = Real.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  complete : ∀ s : Nat → carrier,
    (∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (add (s m) (neg (s n))) < ε) →
    ∃ x : carrier, ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (add (s n) (neg x)) < ε
  pos : carrier → Prop
  pos_zero : pos zero
  pos_add : ∀ x y, pos x → pos y → pos (add x y)
  pos_smul : ∀ a x, 0 ≤ a → pos x → pos (smul a x)
  pos_pointed : ∀ x, pos x → pos (neg x) → x = zero
  pos_closed : ∀ (s : Nat → carrier) (x : carrier), (∀ n, pos (s n)) →
    (∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (add (s n) (neg x)) < ε) → pos x

namespace OrderedBanachSpace

variable (X : OrderedBanachSpace)

def sub (x y : X.carrier) : X.carrier := X.add x (X.neg y)
def le (x y : X.carrier) : Prop := X.pos (X.sub y x)

def IsCauchy (s : Nat → X.carrier) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → X.norm (X.sub (s m) (s n)) < ε

def ConvergesTo (s : Nat → X.carrier) (x : X.carrier) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → X.norm (X.sub (s n) x) < ε

def IsIncreasing (s : Nat → X.carrier) : Prop :=
  ∀ m n : Nat, m ≤ n → X.le (s m) (s n)

def IsOrderBounded (s : Nat → X.carrier) : Prop :=
  ∃ a b : X.carrier, ∀ n : Nat, X.le a (s n) ∧ X.le (s n) b

def IsSupremum (s : Nat → X.carrier) (u : X.carrier) : Prop :=
  (∀ n : Nat, X.le (s n) u) ∧ (∀ w : X.carrier, (∀ n : Nat, X.le (s n) w) → X.le u w)

def EveryIncreasingOrderBoundedHasSup : Prop :=
  ∀ s : Nat → X.carrier, X.IsIncreasing s → X.IsOrderBounded s → ∃ u : X.carrier, X.IsSupremum s u

def IsNormalCone : Prop :=
  ∃ C : Real, 0 ≤ C ∧ ∀ x y : X.carrier, X.le X.zero x → X.le x y → X.norm x ≤ C * X.norm y

def HasLeviProperty : Prop :=
  ∀ s : Nat → X.carrier, X.IsIncreasing s → X.IsOrderBounded s → ∃ x : X.carrier, X.ConvergesTo s x

def IsSeparable : Prop :=
  ∃ d : Nat → X.carrier, ∀ x : X.carrier, ∀ ε : Real, 0 < ε → ∃ n : Nat, X.norm (X.sub x (d n)) < ε

/-! ### Basic vector-space, order, norm, and series lemmas in `OrderedBanachSpace` -/

theorem add_zero (x : X.carrier) : X.add x X.zero = x := by
  rw [X.add_comm, X.zero_add]

theorem add_right_neg (x : X.carrier) : X.add x (X.neg x) = X.zero := by
  rw [X.add_comm, X.add_left_neg]

theorem sub_self (x : X.carrier) : X.sub x x = X.zero := X.add_right_neg x

theorem neg_neg (x : X.carrier) : X.neg (X.neg x) = x := by
  calc X.neg (X.neg x) = X.add (X.neg (X.neg x)) X.zero := (X.add_zero _).symm
    _ = X.add (X.neg (X.neg x)) (X.add (X.neg x) x) := by rw [X.add_left_neg]
    _ = X.add (X.add (X.neg (X.neg x)) (X.neg x)) x := by rw [← X.add_assoc]
    _ = X.add X.zero x := by rw [X.add_left_neg]
    _ = x := X.zero_add x

theorem neg_zero : X.neg X.zero = X.zero := by
  calc X.neg X.zero = X.add (X.neg X.zero) X.zero := (X.add_zero _).symm
    _ = X.zero := X.add_left_neg X.zero

theorem neg_add (x y : X.carrier) : X.neg (X.add x y) = X.add (X.neg x) (X.neg y) := by
  have e : X.add (X.add x y) (X.add (X.neg x) (X.neg y)) = X.zero := by
    calc X.add (X.add x y) (X.add (X.neg x) (X.neg y))
        = X.add (X.add x (X.neg x)) (X.add y (X.neg y)) := by
          rw [X.add_assoc, ← X.add_assoc y (X.neg x), X.add_comm y (X.neg x),
              X.add_assoc (X.neg x), ← X.add_assoc]
      _ = X.add X.zero X.zero := by rw [X.add_right_neg, X.add_right_neg]
      _ = X.zero := X.zero_add X.zero
  calc X.neg (X.add x y) = X.add (X.neg (X.add x y)) X.zero := (X.add_zero _).symm
    _ = X.add (X.neg (X.add x y)) (X.add (X.add x y) (X.add (X.neg x) (X.neg y))) := by rw [e]
    _ = X.add (X.add (X.neg (X.add x y)) (X.add x y)) (X.add (X.neg x) (X.neg y)) := by rw [← X.add_assoc]
    _ = X.add X.zero (X.add (X.neg x) (X.neg y)) := by rw [X.add_left_neg]
    _ = X.add (X.neg x) (X.neg y) := X.zero_add _

theorem zero_smul (x : X.carrier) : X.smul 0 x = X.zero := by
  have h : X.add (X.smul 0 x) (X.smul 0 x) = X.smul 0 x := by
    rw [← X.add_smul, Real.zero_add]
  calc X.smul 0 x = X.add (X.smul 0 x) X.zero := (X.add_zero _).symm
    _ = X.add (X.smul 0 x) (X.add (X.smul 0 x) (X.neg (X.smul 0 x))) := by rw [X.add_right_neg]
    _ = X.add (X.add (X.smul 0 x) (X.smul 0 x)) (X.neg (X.smul 0 x)) := by rw [← X.add_assoc]
    _ = X.add (X.smul 0 x) (X.neg (X.smul 0 x)) := by rw [h]
    _ = X.zero := X.add_right_neg _

theorem smul_zero (a : Real) : X.smul a X.zero = X.zero := by
  have h : X.add (X.smul a X.zero) (X.smul a X.zero) = X.smul a X.zero := by
    rw [← X.smul_add, X.zero_add]
  calc X.smul a X.zero = X.add (X.smul a X.zero) X.zero := (X.add_zero _).symm
    _ = X.add (X.smul a X.zero) (X.add (X.smul a X.zero) (X.neg (X.smul a X.zero))) := by rw [X.add_right_neg]
    _ = X.add (X.add (X.smul a X.zero) (X.smul a X.zero)) (X.neg (X.smul a X.zero)) := by rw [← X.add_assoc]
    _ = X.add (X.smul a X.zero) (X.neg (X.smul a X.zero)) := by rw [h]
    _ = X.zero := X.add_right_neg _

theorem neg_one_smul (x : X.carrier) : X.smul (-1) x = X.neg x := by
  have h : X.add (X.smul (-1) x) x = X.zero := by
    calc X.add (X.smul (-1) x) x = X.add (X.smul (-1) x) (X.smul 1 x) := by rw [X.one_smul]
      _ = X.smul (-1 + 1) x := (X.add_smul (-1) 1 x).symm
      _ = X.smul 0 x := by rw [Real.add_left_neg]
      _ = X.zero := X.zero_smul x
  calc X.smul (-1) x = X.add (X.smul (-1) x) X.zero := (X.add_zero _).symm
    _ = X.add (X.smul (-1) x) (X.add x (X.neg x)) := by rw [X.add_right_neg]
    _ = X.add (X.add (X.smul (-1) x) x) (X.neg x) := by rw [← X.add_assoc]
    _ = X.add X.zero (X.neg x) := by rw [h]
    _ = X.neg x := X.zero_add _

theorem neg_smul (a : Real) (x : X.carrier) : X.smul (-a) x = X.neg (X.smul a x) := by
  calc X.smul (-a) x = X.smul ((-1) * a) x := by rw [Real.neg_mul, Real.one_mul]
    _ = X.smul (-1) (X.smul a x) := X.mul_smul (-1) a x
    _ = X.neg (X.smul a x) := X.neg_one_smul (X.smul a x)

theorem smul_neg (a : Real) (x : X.carrier) : X.smul a (X.neg x) = X.neg (X.smul a x) := by
  calc X.smul a (X.neg x) = X.smul a (X.smul (-1) x) := by rw [X.neg_one_smul]
    _ = X.smul (a * (-1)) x := (X.mul_smul a (-1) x).symm
    _ = X.smul (-a) x := by rw [Real.mul_neg, Real.mul_one]
    _ = X.neg (X.smul a x) := X.neg_smul a x

theorem norm_zero : X.norm X.zero = 0 := (X.norm_eq_zero X.zero).mpr rfl

theorem norm_neg (x : X.carrier) : X.norm (X.neg x) = X.norm x := by
  rw [← X.neg_one_smul, X.norm_smul, Real.abs_neg, Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one), Real.one_mul]

theorem norm_sub_comm (x y : X.carrier) : X.norm (X.sub x y) = X.norm (X.sub y x) := by
  rw [← X.norm_neg]
  congr 1
  unfold sub
  rw [X.neg_add, X.neg_neg, X.add_comm]

theorem norm_sub_le (x y z : X.carrier) :
    X.norm (X.sub x z) ≤ X.norm (X.sub x y) + X.norm (X.sub y z) := by
  have e : X.sub x z = X.add (X.sub x y) (X.sub y z) := by
    unfold sub
    rw [X.add_assoc, ← X.add_assoc (X.neg y) y (X.neg z), X.add_left_neg, X.zero_add]
  rw [e]; exact X.norm_add_le _ _

theorem le_refl (x : X.carrier) : X.le x x := by
  unfold le; rw [X.sub_self]; exact X.pos_zero

theorem le_trans {x y z : X.carrier} (h1 : X.le x y) (h2 : X.le y z) : X.le x z := by
  unfold le at *
  have e : X.sub z x = X.add (X.sub z y) (X.sub y x) := by
    unfold sub
    rw [X.add_assoc, ← X.add_assoc (X.neg y) y (X.neg x), X.add_left_neg, X.zero_add]
  rw [e]; exact X.pos_add _ _ h2 h1

theorem le_antisymm {x y : X.carrier} (h1 : X.le x y) (h2 : X.le y x) : x = y := by
  have hneg : X.neg (X.sub y x) = X.sub x y := by
    unfold sub; rw [X.neg_add, X.neg_neg, X.add_comm]
  have h0 : X.sub y x = X.zero := X.pos_pointed _ h1 (hneg.symm ▸ h2)
  calc x = X.add X.zero x := (X.zero_add x).symm
    _ = X.add (X.add y (X.neg x)) x := by rw [← h0]; rfl
    _ = X.add y (X.add (X.neg x) x) := X.add_assoc _ _ _
    _ = X.add y X.zero := by rw [X.add_left_neg]
    _ = y := X.add_zero y

theorem le_zero_iff {x : X.carrier} : X.le X.zero x ↔ X.pos x := by
  unfold le sub; rw [X.neg_zero, X.add_zero]

theorem le_add_le {x1 x2 y1 y2 : X.carrier} (h1 : X.le x1 y1) (h2 : X.le x2 y2) :
    X.le (X.add x1 x2) (X.add y1 y2) := by
  unfold le at *
  have e : X.sub (X.add y1 y2) (X.add x1 x2) = X.add (X.sub y1 x1) (X.sub y2 x2) := by
    unfold sub; rw [X.neg_add, X.add_assoc, ← X.add_assoc y2 (X.neg x1),
                    X.add_comm y2 (X.neg x1), X.add_assoc (X.neg x1), ← X.add_assoc]
  rw [e]; exact X.pos_add _ _ h1 h2

theorem le_smul_of_nonneg {a : Real} (ha : 0 ≤ a) {x y : X.carrier} (h : X.le x y) :
    X.le (X.smul a x) (X.smul a y) := by
  unfold le at *
  have e : X.sub (X.smul a y) (X.smul a x) = X.smul a (X.sub y x) := by
    unfold sub; rw [X.smul_add, X.smul_neg]
  rw [e]; exact X.pos_smul a _ ha h

theorem le_sub_iff_add_le {x y z : X.carrier} : X.le x (X.sub y z) ↔ X.le (X.add x z) y := by
  unfold le sub
  have e : X.add (X.add y (X.neg z)) (X.neg x) = X.add y (X.neg (X.add x z)) := by
    rw [X.neg_add, X.add_assoc, X.add_comm (X.neg z) (X.neg x)]
  rw [e]

def sumSeq (f : Nat → X.carrier) : Nat → X.carrier
  | 0 => X.zero
  | n + 1 => X.add (sumSeq f n) (f n)

theorem sumSeq_zero (f : Nat → X.carrier) : X.sumSeq f 0 = X.zero := rfl

theorem sumSeq_succ (f : Nat → X.carrier) (n : Nat) :
    X.sumSeq f (n + 1) = X.add (X.sumSeq f n) (f n) := rfl

theorem norm_sumSeq_le (f : Nat → X.carrier) (b : Nat → Real)
    (hb : ∀ k, X.norm (f k) ≤ b k) :
    ∀ n, X.norm (X.sumSeq f n) ≤ Nat.rec 0 (fun k acc => acc + b k) n := by
  intro n
  induction n with
  | zero => show X.norm X.zero ≤ 0; rw [X.norm_zero]; exact Real.le_refl 0
  | succ n ih =>
    show X.norm (X.add (X.sumSeq f n) (f n)) ≤ (Nat.rec 0 (fun k acc => acc + b k) n) + b n
    exact Real.le_trans (X.norm_add_le _ _) (Real.add_le_add ih (hb n))

theorem sumSeq_sub_eq (f : Nat → X.carrier) {m n : Nat} (h : m ≤ n) :
    X.sub (X.sumSeq f n) (X.sumSeq f m) =
      Nat.rec X.zero (fun k acc => X.add acc (f (m + k))) (n - m) := by
  have h1 : ∀ d : Nat, X.sub (X.sumSeq f (m + d)) (X.sumSeq f m) =
      Nat.rec X.zero (fun k acc => X.add acc (f (m + k))) d := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; exact X.sub_self _
    | succ d ih =>
      show X.sub (X.add (X.sumSeq f (m + d)) (f (m + d))) (X.sumSeq f m) =
           X.add (Nat.rec X.zero (fun k acc => X.add acc (f (m + k))) d) (f (m + d))
      rw [← ih]
      unfold sub
      rw [X.add_assoc, X.add_comm (f (m + d)) (X.neg (X.sumSeq f m)), ← X.add_assoc]
  have heq : m + (n - m) = n := Nat.add_sub_cancel' h
  have := h1 (n - m)
  rw [heq] at this; exact this

theorem cauchy_of_norm_le_twoPowInv (f : Nat → X.carrier) (C : Real) (hC : 0 ≤ C)
    (hf : ∀ k, X.norm (f k) ≤ C * Real.twoPowInv (k + 1)) :
    X.IsCauchy (X.sumSeq f) := by
  intro ε hε
  have hC1 : 0 < C + 1 := Real.lt_of_le_of_lt hC
    (by have := Real.add_lt_add_left Real.zero_lt_one C; rw [Real.add_zero] at this; exact this)
  obtain ⟨N, hN⟩ := Real.twoPowInv_lt_of_pos (Real.div_pos hε hC1)
  have htail : ∀ m d, X.norm (X.sub (X.sumSeq f (m + d)) (X.sumSeq f m)) ≤
      C * Real.twoPowInv m := by
    intro m d
    have hdiff := X.sumSeq_sub_eq f (Nat.le_add_right m d)
    rw [Nat.add_sub_cancel_left] at hdiff
    rw [hdiff]
    have hrec : ∀ k, X.norm (Nat.rec X.zero (fun j acc => X.add acc (f (m + j))) k) +
        C * Real.twoPowInv (m + k) ≤ C * Real.twoPowInv m := by
      intro k
      induction k with
      | zero =>
        show X.norm X.zero + C * Real.twoPowInv (m + 0) ≤ C * Real.twoPowInv m
        rw [X.norm_zero, Real.zero_add, Nat.add_zero]; exact Real.le_refl _
      | succ k ih =>
        have hstep : X.norm (X.add (Nat.rec X.zero (fun j acc => X.add acc (f (m + j))) k) (f (m + k))) ≤
            X.norm (Nat.rec X.zero (fun j acc => X.add acc (f (m + j))) k) + C * Real.twoPowInv (m + k + 1) :=
          Real.le_trans (X.norm_add_le _ _) (Real.add_le_add_left (hf (m + k)) _)
        have hsum := Real.add_le_add_right hstep (C * Real.twoPowInv (m + k + 1))
        rw [Real.add_assoc, ← Real.left_distrib, Real.twoPowInv_add_self] at hsum
        exact Real.le_trans hsum ih
    have h1 := hrec d
    have h2 := Real.add_le_add_left (Real.mul_nonneg hC (Real.twoPowInv_nonneg (m + d)))
      (X.norm (Nat.rec X.zero (fun j acc => X.add acc (f (m + j))) d))
    rw [Real.add_zero] at h2
    exact Real.le_trans h2 h1
  refine ⟨N, fun m n hm hn => ?_⟩
  have hbound : C * Real.twoPowInv N < ε := by
    have h1 : C * Real.twoPowInv N ≤ (C + 1) * Real.twoPowInv N :=
      Real.mul_le_mul_of_nonneg_right
        (by have := Real.add_le_add_left (Real.le_of_lt Real.zero_lt_one) C; rw [Real.add_zero] at this; exact this)
        (Real.twoPowInv_nonneg N)
    calc C * Real.twoPowInv N ≤ (C + 1) * Real.twoPowInv N := h1
      _ < (C + 1) * (ε / (C + 1)) := Real.mul_lt_mul_of_pos_left hN hC1
      _ = ε := Real.mul_div_cancel_left (fun h => hC1.2 h.symm)
  by_cases hmn : m ≤ n
  · rw [X.norm_sub_comm]
    have heq : m + (n - m) = n := Nat.add_sub_cancel' hmn
    rw [← heq]
    calc X.norm (X.sub (X.sumSeq f (m + (n - m))) (X.sumSeq f m))
        ≤ C * Real.twoPowInv m := htail m (n - m)
      _ ≤ C * Real.twoPowInv N := Real.mul_le_mul_of_nonneg_left (Real.twoPowInv_le_of_le hm) hC
      _ < ε := hbound
  · have hnm : n ≤ m := by omega
    have heq : n + (m - n) = m := Nat.add_sub_cancel' hnm
    rw [← heq]
    calc X.norm (X.sub (X.sumSeq f (n + (m - n))) (X.sumSeq f n))
        ≤ C * Real.twoPowInv n := htail n (m - n)
      _ ≤ C * Real.twoPowInv N := Real.mul_le_mul_of_nonneg_left (Real.twoPowInv_le_of_le hn) hC
      _ < ε := hbound

theorem norm_le_of_convergesTo {s : Nat → X.carrier} {x : X.carrier} {B : Real}
    (hs : X.ConvergesTo s x) (hB : ∀ n, X.norm (s n) ≤ B) : X.norm x ≤ B := by
  rcases Real.le_total (X.norm x) B with h | h
  · exact h
  · by_cases heq : X.norm x = B
    · rw [heq]; exact Real.le_refl B
    · exfalso
      have hlt : B < X.norm x := ⟨h, fun h0 => heq h0.symm⟩
      obtain ⟨N, hN⟩ := hs (X.norm x - B) (Real.sub_pos.mpr hlt)
      have htri : X.norm x ≤ X.norm (X.sub (s N) x) + X.norm (s N) := by
        have e : x = X.add (X.neg (X.sub (s N) x)) (s N) := by
          unfold sub; rw [X.neg_add, X.neg_neg, X.add_comm (X.neg (s N)), X.add_assoc, X.add_left_neg, X.add_zero]
        have h1 := X.norm_add_le (X.neg (X.sub (s N) x)) (s N)
        rw [← e, X.norm_neg] at h1; exact h1
      have hlt2 : X.norm x < X.norm x := by
        calc X.norm x ≤ X.norm (X.sub (s N) x) + X.norm (s N) := htri
          _ < (X.norm x - B) + B := Real.lt_of_lt_of_le (Real.add_lt_add_right (hN N (Nat.le_refl N)) _)
              (Real.add_le_add_left (hB N) _)
          _ = X.norm x := by rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero]
      exact Real.not_le_of_lt hlt2 (Real.le_refl _)

end OrderedBanachSpace

/-! ### The Banach Space `LInf` ($\ell^\infty$) -/

structure LInf where
  seq : Nat → Real
  bdd : ∃ M : Real, ∀ k : Nat, Real.abs (seq k) ≤ M

namespace LInf

attribute [local instance] Classical.propDecidable

theorem ext {a b : LInf} (h : ∀ k, a.seq k = b.seq k) : a = b := by
  cases a; cases b; congr; exact funext h

def zero : LInf := ⟨fun _ => 0, ⟨0, fun _ => by rw [Real.abs_zero]; exact Real.le_refl 0⟩⟩

def one : LInf := ⟨fun _ => 1, ⟨1, fun _ => by rw [Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1⟩⟩

def basis (k : Nat) : LInf :=
  ⟨fun j => if j = k then 1 else 0, ⟨1, fun j => by
    by_cases h : j = k
    · simp only [h, ite_true, Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1
    · simp only [h, ite_false, Real.abs_zero]; exact Real.le_of_lt Real.zero_lt_one⟩⟩

def add (a b : LInf) : LInf :=
  ⟨fun k => a.seq k + b.seq k, by
    obtain ⟨Ma, hMa⟩ := a.bdd
    obtain ⟨Mb, hMb⟩ := b.bdd
    exact ⟨Ma + Mb, fun k => Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add (hMa k) (hMb k))⟩⟩

def neg (a : LInf) : LInf :=
  ⟨fun k => -(a.seq k), by
    obtain ⟨Ma, hMa⟩ := a.bdd
    exact ⟨Ma, fun k => by rw [Real.abs_neg]; exact hMa k⟩⟩

def sub (a b : LInf) : LInf := add a (neg b)

def smul (c : Real) (a : LInf) : LInf :=
  ⟨fun k => c * a.seq k, by
    obtain ⟨Ma, hMa⟩ := a.bdd
    exact ⟨Real.abs c * Ma, fun k => by
      rw [Real.abs_mul]; exact Real.mul_le_mul_of_nonneg_left (hMa k) (Real.abs_nonneg c)⟩⟩

noncomputable def posPart (a : LInf) : LInf :=
  ⟨fun k => Real.maxR (a.seq k) 0, by
    obtain ⟨Ma, hMa⟩ := a.bdd
    refine ⟨Real.maxR Ma 0, fun k => ?_⟩
    have hnn : 0 ≤ Real.maxR (a.seq k) 0 := Real.le_maxR_right _ _
    rw [Real.abs_of_nonneg hnn]
    unfold Real.maxR
    by_cases h : a.seq k ≤ 0
    · simp only [h, ite_true]; exact Real.le_maxR_right _ _
    · simp only [h, ite_false]
      exact Real.le_trans (Real.le_trans (Real.le_abs _) (hMa k)) (Real.le_maxR_left _ _)⟩

noncomputable def negPart (a : LInf) : LInf := posPart (neg a)

def pos (a : LInf) : Prop := ∀ k : Nat, 0 ≤ a.seq k

theorem posPart_pos (a : LInf) : pos (posPart a) := fun _ => Real.le_maxR_right _ _
theorem negPart_pos (a : LInf) : pos (negPart a) := fun _ => Real.le_maxR_right _ _

theorem posPart_sub_negPart (a : LInf) : sub (posPart a) (negPart a) = a := by
  apply ext; intro k
  show Real.maxR (a.seq k) 0 + -(Real.maxR (-a.seq k) 0) = a.seq k
  rcases Real.le_total 0 (a.seq k) with h | h
  · have h1 : Real.maxR (a.seq k) 0 = a.seq k := by
      unfold Real.maxR; by_cases hc : a.seq k ≤ 0
      · simp only [hc, ite_true]; exact (Real.le_antisymm hc h).symm
      · simp only [hc, ite_false]
    have h2 : Real.maxR (-a.seq k) 0 = 0 := by
      unfold Real.maxR
      have hn : -a.seq k ≤ 0 := by have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this
      simp only [hn, ite_true]
    rw [h1, h2, Real.neg_zero, Real.add_zero]
  · have h1 : Real.maxR (a.seq k) 0 = 0 := by
      unfold Real.maxR; simp only [h, ite_true]
    have h2 : Real.maxR (-a.seq k) 0 = -a.seq k := by
      unfold Real.maxR
      have hp : 0 ≤ -a.seq k := by have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this
      by_cases hc : -a.seq k ≤ 0
      · simp only [hc, ite_true]; exact (Real.le_antisymm hc hp).symm
      · simp only [hc, ite_false]
    rw [h1, h2, Real.neg_neg, Real.zero_add]

theorem norm_ex (a : LInf) :
    ∃ s : Real, (∀ k : Nat, Real.abs (a.seq k) ≤ s) ∧
                (∀ w : Real, (∀ k : Nat, Real.abs (a.seq k) ≤ w) → s ≤ w) := by
  let S : Real → Prop := fun r => ∃ k : Nat, r = Real.abs (a.seq k)
  have hne : ∃ r, S r := ⟨Real.abs (a.seq 0), 0, rfl⟩
  obtain ⟨M, hM⟩ := a.bdd
  have hbdd : ∃ M', ∀ r, S r → r ≤ M' := ⟨M, fun r ⟨k, hk⟩ => hk ▸ hM k⟩
  obtain ⟨s, hub, hlub⟩ := Real.exists_sSup S hne hbdd
  exact ⟨s, fun k => hub _ ⟨k, rfl⟩, fun w hw => hlub w (fun r ⟨k, hk⟩ => hk ▸ hw k)⟩

noncomputable def norm (a : LInf) : Real := Classical.choose (norm_ex a)

theorem abs_le_norm (a : LInf) (k : Nat) : Real.abs (a.seq k) ≤ norm a :=
  (Classical.choose_spec (norm_ex a)).1 k

theorem norm_le_iff {a : LInf} {M : Real} : norm a ≤ M ↔ ∀ k : Nat, Real.abs (a.seq k) ≤ M :=
  ⟨fun h k => Real.le_trans (abs_le_norm a k) h, (Classical.choose_spec (norm_ex a)).2 M⟩

theorem norm_nonneg (a : LInf) : 0 ≤ norm a :=
  Real.le_trans (Real.abs_nonneg (a.seq 0)) (abs_le_norm a 0)

theorem norm_zero : norm zero = 0 :=
  Real.le_antisymm (norm_le_iff.mpr fun _ => by show Real.abs 0 ≤ 0; rw [Real.abs_zero]; exact Real.le_refl 0)
    (norm_nonneg zero)

theorem norm_add_le (a b : LInf) : norm (add a b) ≤ norm a + norm b :=
  norm_le_iff.mpr fun k => Real.le_trans (Real.abs_add_le _ _)
    (Real.add_le_add (abs_le_norm a k) (abs_le_norm b k))

theorem norm_neg (a : LInf) : norm (neg a) = norm a :=
  Real.le_antisymm
    (norm_le_iff.mpr fun k => by show Real.abs (-(a.seq k)) ≤ norm a; rw [Real.abs_neg]; exact abs_le_norm a k)
    (norm_le_iff.mpr fun k => by
      have h := abs_le_norm (neg a) k
      show Real.abs (a.seq k) ≤ norm (neg a)
      rw [← Real.abs_neg]; exact h)

theorem norm_smul (c : Real) (a : LInf) : norm (smul c a) = Real.abs c * norm a := by
  apply Real.le_antisymm
  · exact norm_le_iff.mpr fun k => by
      show Real.abs (c * a.seq k) ≤ Real.abs c * norm a
      rw [Real.abs_mul]; exact Real.mul_le_mul_of_nonneg_left (abs_le_norm a k) (Real.abs_nonneg c)
  · by_cases hc : c = 0
    · rw [hc, Real.abs_zero, Real.zero_mul]; exact norm_nonneg _
    · have hcpos : 0 < Real.abs c := by
        refine ⟨Real.abs_nonneg c, fun h0 => hc ?_⟩
        have h1 := Real.abs_le_iff.mp (h0.symm ▸ Real.le_refl 0)
        rw [← h0, Real.neg_zero] at h1; exact Real.le_antisymm h1.2 h1.1
      have h1 : norm a ≤ norm (smul c a) / Real.abs c := norm_le_iff.mpr fun k => by
        have hk := abs_le_norm (smul c a) k
        show Real.abs (a.seq k) ≤ norm (smul c a) / Real.abs c
        have hk' : Real.abs c * Real.abs (a.seq k) ≤ norm (smul c a) := by
          rw [← Real.abs_mul]; exact hk
        have h2 := Real.mul_le_mul_of_nonneg_right hk' (Real.le_of_lt (Real.inv_pos hcpos))
        rw [Real.mul_comm (Real.abs c), Real.mul_assoc, Real.mul_inv_cancel (fun h => hcpos.2 h.symm),
            Real.mul_one] at h2
        exact h2
      have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.abs_nonneg c)
      rw [Real.mul_div_cancel_left (fun h => hcpos.2 h.symm)] at h2
      exact h2

theorem norm_sub_comm (a b : LInf) : norm (sub a b) = norm (sub b a) := by
  rw [← norm_neg]; congr 1; apply ext; intro k
  show -(a.seq k + -(b.seq k)) = b.seq k + -(a.seq k)
  rw [Real.neg_add, Real.neg_neg, Real.add_comm]

theorem norm_sub_le (a b c : LInf) : norm (sub a c) ≤ norm (sub a b) + norm (sub b c) := by
  have e : sub a c = add (sub a b) (sub b c) := by
    apply ext; intro k
    show a.seq k + -(c.seq k) = (a.seq k + -(b.seq k)) + (b.seq k + -(c.seq k))
    rw [Real.add_assoc, ← Real.add_assoc (-(b.seq k)) (b.seq k), Real.add_left_neg, Real.zero_add]
  rw [e]; exact norm_add_le _ _

theorem norm_basis (k : Nat) : norm (basis k) = 1 := by
  apply Real.le_antisymm
  · exact norm_le_iff.mpr fun j => by
      show Real.abs (if j = k then 1 else 0) ≤ 1
      by_cases h : j = k
      · simp only [h, ite_true, Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1
      · simp only [h, ite_false, Real.abs_zero]; exact Real.le_of_lt Real.zero_lt_one
  · have h := abs_le_norm (basis k) k
    have e : (basis k).seq k = 1 := by unfold basis; simp only [ite_true]
    rw [e, Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)] at h; exact h

theorem add_comm (a b : LInf) : add a b = add b a :=
  ext fun k => Real.add_comm (a.seq k) (b.seq k)

theorem add_assoc (a b c : LInf) : add (add a b) c = add a (add b c) :=
  ext fun k => Real.add_assoc (a.seq k) (b.seq k) (c.seq k)

theorem zero_add (a : LInf) : add zero a = a :=
  ext fun k => Real.zero_add (a.seq k)

theorem add_zero (a : LInf) : add a zero = a :=
  ext fun k => Real.add_zero (a.seq k)

theorem add_left_neg (a : LInf) : add (neg a) a = zero :=
  ext fun k => Real.add_left_neg (a.seq k)

theorem add_right_neg (a : LInf) : add a (neg a) = zero :=
  ext fun k => Real.add_right_neg (a.seq k)

theorem smul_add (c : Real) (a b : LInf) : smul c (add a b) = add (smul c a) (smul c b) :=
  ext fun k => Real.left_distrib c (a.seq k) (b.seq k)

theorem mul_smul (c d : Real) (a : LInf) : smul (c * d) a = smul c (smul d a) :=
  ext fun k => Real.mul_assoc c d (a.seq k)

theorem one_smul (a : LInf) : smul 1 a = a :=
  ext fun k => Real.one_mul (a.seq k)

def IsCauchy (s : Nat → LInf) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (sub (s m) (s n)) < ε

def ConvergesTo (s : Nat → LInf) (a : LInf) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (sub (s n) a) < ε

theorem complete {s : Nat → LInf} (hs : IsCauchy s) : ∃ a : LInf, ConvergesTo s a := by
  have hcoord : ∀ k : Nat, ∃ L : Real, Real.RealConvergesTo (fun n => (s n).seq k) L := by
    intro k
    apply Real.complete
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m n hm hn => Real.lt_of_le_of_lt (abs_le_norm (sub (s m) (s n)) k) (hN m n hm hn)⟩
  let limSeq : Nat → Real := fun k => Classical.choose (hcoord k)
  have hlim : ∀ k : Nat, Real.RealConvergesTo (fun n => (s n).seq k) (limSeq k) :=
    fun k => Classical.choose_spec (hcoord k)
  obtain ⟨N0, hN0⟩ := hs 1 Real.zero_lt_one
  have hbdd : ∃ M : Real, ∀ k : Nat, Real.abs (limSeq k) ≤ M := by
    refine ⟨norm (s N0) + 1, fun k => ?_⟩
    have hle : ∀ n : Nat, N0 ≤ n → Real.abs ((s n).seq k) ≤ norm (s N0) + 1 := by
      intro n hn
      have h1 : Real.abs ((s n).seq k - (s N0).seq k) < 1 :=
        Real.lt_of_le_of_lt (abs_le_norm (sub (s n) (s N0)) k) (hN0 n N0 hn (Nat.le_refl N0))
      have e : (s n).seq k = ((s n).seq k - (s N0).seq k) + (s N0).seq k := by
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero]
      rw [e]
      calc Real.abs (((s n).seq k - (s N0).seq k) + (s N0).seq k)
          ≤ Real.abs ((s n).seq k - (s N0).seq k) + Real.abs ((s N0).seq k) := Real.abs_add_le _ _
        _ ≤ 1 + norm (s N0) := Real.add_le_add (Real.le_of_lt h1) (abs_le_norm (s N0) k)
        _ = norm (s N0) + 1 := Real.add_comm 1 _
    rw [Real.abs_le_iff]
    have hshift : Real.RealConvergesTo (fun n => (s (N0 + n)).seq k) (limSeq k) := by
      intro ε hε; obtain ⟨N, hN⟩ := hlim k ε hε
      exact ⟨N, fun n hn => hN (N0 + n) (Nat.le_trans hn (Nat.le_add_left n N0))⟩
    exact ⟨Real.ge_of_realConvergesTo hshift (fun n => (Real.abs_le_iff.mp (hle (N0 + n) (Nat.le_add_right N0 n))).1),
           Real.le_of_realConvergesTo hshift (fun n => (Real.abs_le_iff.mp (hle (N0 + n) (Nat.le_add_right N0 n))).2)⟩
  let a : LInf := ⟨limSeq, hbdd⟩
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hs (ε / 2) (Real.half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hle : norm (sub (s n) a) ≤ ε / 2 := by
    rw [norm_le_iff]; intro k
    show Real.abs ((s n).seq k - limSeq k) ≤ ε / 2
    rw [Real.abs_le_iff]
    have hconv : Real.RealConvergesTo (fun m => (s n).seq k - (s (N + m)).seq k) ((s n).seq k - limSeq k) := by
      intro δ hδ; obtain ⟨M, hM⟩ := hlim k δ hδ
      refine ⟨M, fun m hm => ?_⟩
      have e : ((s n).seq k - (s (N + m)).seq k) - ((s n).seq k - limSeq k) =
               limSeq k - (s (N + m)).seq k := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg,
            Real.add_comm ((s n).seq k), Real.add_assoc, ← Real.add_assoc ((s n).seq k),
            Real.add_right_neg, Real.zero_add, Real.add_comm]
        rfl
      rw [e, Real.abs_sub_comm]; exact hM (N + m) (Nat.le_trans hm (Nat.le_add_left m N))
    have hbd : ∀ m, Real.abs ((s n).seq k - (s (N + m)).seq k) ≤ ε / 2 := fun m =>
      Real.le_of_lt (Real.lt_of_le_of_lt (abs_le_norm (sub (s n) (s (N + m))) k)
        (hN n (N + m) hn (Nat.le_add_right N m)))
    exact ⟨Real.ge_of_realConvergesTo hconv (fun m => (Real.abs_le_iff.mp (hbd m)).1),
           Real.le_of_realConvergesTo hconv (fun m => (Real.abs_le_iff.mp (hbd m)).2)⟩
  have hhalf : ε / 2 < ε := by
    have h := Real.add_lt_add_left (Real.half_pos hε) (ε / 2); rw [Real.add_zero, Real.half_add_half] at h; exact h
  exact Real.lt_of_le_of_lt hle hhalf

end LInf

/-! ## Part 4: Nets and Negative Resolution of Open Problem 2.5 -/

structure DirectedSet.{v} where
  carrier : Type v
  le : carrier → carrier → Prop
  nonempty : Nonempty carrier
  le_refl : ∀ j, le j j
  le_trans : ∀ j k l, le j k → le k l → le j l
  directed : ∀ j k, ∃ l, le j l ∧ le k l

namespace OrderedBanachSpace

variable (X : OrderedBanachSpace.{u})

def IsIncreasingNet (J : DirectedSet.{v}) (f : J.carrier → X.carrier) : Prop :=
  ∀ j k : J.carrier, J.le j k → X.le (f j) (f k)

def IsNetUpperBound (J : DirectedSet.{v}) (f : J.carrier → X.carrier) (u : X.carrier) : Prop :=
  ∀ j : J.carrier, X.le (f j) u

def IsNetMinimalUpperBound (J : DirectedSet.{v}) (f : J.carrier → X.carrier) (u : X.carrier) : Prop :=
  X.IsNetUpperBound J f u ∧ ∀ w : X.carrier, X.IsNetUpperBound J f w → X.le w u → w = u

def IsNetSupremum (J : DirectedSet.{v}) (f : J.carrier → X.carrier) (u : X.carrier) : Prop :=
  X.IsNetUpperBound J f u ∧ ∀ w : X.carrier, X.IsNetUpperBound J f w → X.le u w

def NetConvergesTo (J : DirectedSet.{v}) (f : J.carrier → X.carrier) (x : X.carrier) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ j0 : J.carrier, ∀ j : J.carrier, J.le j0 j → X.norm (X.sub (f j) x) < ε

def EveryIncreasingNetWithSupConverges.{w} : Prop :=
  ∀ (J : DirectedSet.{w}) (f : J.carrier → X.carrier) (u : X.carrier),
    X.IsIncreasingNet J f → X.IsNetSupremum J f u → X.NetConvergesTo J f u

def IsOrderBoundedAbove (s : Nat → X.carrier) : Prop :=
  ∃ b : X.carrier, ∀ n : Nat, X.le (s n) b

def HasLeviPropertyAbove : Prop :=
  ∀ s : Nat → X.carrier, X.IsIncreasing s → X.IsOrderBoundedAbove s → ∃ x : X.carrier, X.ConvergesTo s x

def IsGeneratingCone : Prop :=
  ∀ x : X.carrier, ∃ y z : X.carrier, X.pos y ∧ X.pos z ∧ x = X.sub y z

def IsMinimalUpperBound (s : Nat → X.carrier) (u : X.carrier) : Prop :=
  (∀ n : Nat, X.le (s n) u) ∧ ∀ w : X.carrier, (∀ n : Nat, X.le (s n) w) → X.le w u → w = u

end OrderedBanachSpace

/-! ### Real convergence and supremum helpers -/

namespace Real

theorem realConvergesTo_const (c : Real) : RealConvergesTo (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  rw [sub_self, abs_zero]
  exact hε

theorem add_add_add_comm (a b c d : Real) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem realConvergesTo_add {f g : Nat → Real} {a b : Real}
    (hf : RealConvergesTo f a) (hg : RealConvergesTo g b) :
    RealConvergesTo (fun k => f k + g k) (a + b) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Nat.max N1 N2, fun k hk => ?_⟩
  have h1 := hN1 k (Nat.le_trans (Nat.le_max_left N1 N2) hk)
  have h2 := hN2 k (Nat.le_trans (Nat.le_max_right N1 N2) hk)
  dsimp only
  have e : (f k + g k) - (a + b) = (f k - a) + (g k - b) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]
  rw [e]
  calc abs ((f k - a) + (g k - b))
      ≤ abs (f k - a) + abs (g k - b) := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := half_add_half ε

theorem realConvergesTo_neg {f : Nat → Real} {a : Real}
    (hf : RealConvergesTo f a) : RealConvergesTo (fun k => -(f k)) (-a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun k hk => ?_⟩
  dsimp only
  have e : -(f k) - -a = -(f k - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
  rw [e, abs_neg]
  exact hN k hk

theorem realConvergesTo_smul {f : Nat → Real} {a : Real} (c : Real)
    (hf : RealConvergesTo f a) : RealConvergesTo (fun k => c * f k) (c * a) := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨0, fun _ _ => ?_⟩
    dsimp only
    rw [hc, zero_mul, zero_mul, sub_self, abs_zero]
    exact hε
  · have hcpos : 0 < abs c := by
      refine ⟨abs_nonneg c, fun h0 => hc ?_⟩
      have h1 := abs_le_iff.mp (h0.symm ▸ le_refl 0)
      rw [← h0, neg_zero] at h1
      exact le_antisymm h1.2 h1.1
    have hδ : 0 < ε / abs c := mul_pos hε (inv_pos hcpos)
    obtain ⟨N, hN⟩ := hf (ε / abs c) hδ
    refine ⟨N, fun k hk => ?_⟩
    dsimp only
    have e : c * f k - c * a = c * (f k - a) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
    rw [e, abs_mul]
    have hlt := mul_lt_mul_of_pos_left (hN k hk) hcpos
    rw [mul_div_cancel_left (fun h => hcpos.2 h.symm)] at hlt
    exact hlt

theorem quarter_pos {ε : Real} (hε : 0 < ε) : 0 < ε / 2 / 2 :=
  half_pos (half_pos hε)

theorem eighth_pos {ε : Real} (hε : 0 < ε) : 0 < ε / 2 / 2 / 2 :=
  half_pos (quarter_pos hε)

theorem half_plus_quarter_lt {ε : Real} (hε : 0 < ε) : ε / 2 + ε / 2 / 2 < ε := by
  have h1 : ε / 2 / 2 < ε / 2 := by
    have h := add_lt_add_left (quarter_pos hε) (ε / 2 / 2)
    rw [add_zero, half_add_half] at h
    exact h
  have h2 := add_lt_add_left h1 (ε / 2)
  rw [half_add_half] at h2
  exact h2

theorem four_quarters_eq (ε : Real) :
    ε / 2 / 2 + ε / 2 / 2 + ε / 2 / 2 + ε / 2 / 2 = ε := by
  rw [half_add_half (ε / 2), add_assoc, half_add_half (ε / 2), half_add_half ε]

theorem exists_near_sSup {S : Real → Prop} {s : Real}
    (hlub : ∀ w : Real, (∀ r, S r → r ≤ w) → s ≤ w)
    {ε : Real} (hε : 0 < ε) : ∃ r, S r ∧ s - r < ε := by
  apply Classical.byContradiction
  intro hnot
  have hall : ∀ r, S r → r ≤ s - ε := by
    intro r hr
    have hge : ε ≤ s - r := by
      rcases le_total ε (s - r) with hle | hlt
      · exact hle
      · by_cases heq : s - r = ε
        · exact heq ▸ le_refl ε
        · exfalso; exact hnot ⟨r, hr, ⟨hlt, heq⟩⟩
    have h1 := add_le_add_right hge (r + -ε)
    have eL : ε + (r + -ε) = r := by
      rw [add_comm r, ← add_assoc, add_right_neg, zero_add]
    have eR : (s - r) + (r + -ε) = s - ε := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc,
          ← add_assoc (-r), add_left_neg, zero_add]
    rw [eL, eR] at h1
    exact h1
  have hs_le : s ≤ s - ε := hlub (s - ε) hall
  have h1 := add_le_add_left hs_le (-s)
  rw [add_left_neg, sub_eq_add_neg, ← add_assoc, add_left_neg, zero_add] at h1
  have h2 := neg_le_neg h1
  rw [neg_zero, neg_neg] at h2
  exact hε.2 (le_antisymm (le_of_lt hε) h2)

theorem mul_halfOne (x : Real) : x * ((1 : Real) / 2) = x / 2 := by
  show x * (1 * Real.inv 2) = x * Real.inv 2
  rw [one_mul]

end Real

/-! ### The Counterexample Space `SplitLimit` -/

/-
  Elements of `SplitLimit` are bounded real sequences `val : LInf` where:
  - `val.seq 0` is the first split coordinate `a`,
  - `val.seq 1` is the second split coordinate `b`,
  - `val.seq (k + 2)` is the tail sequence `x_k`,
  subject to the closed linear constraint `lim_{k → ∞} x_k = a + b`.
-/
structure SplitLimit where
  val : LInf
  lim_eq : Real.RealConvergesTo (fun k => val.seq (k + 2)) (val.seq 0 + val.seq 1)

namespace SplitLimit

attribute [local instance] Classical.propDecidable

theorem ext {x y : SplitLimit} (h : ∀ n : Nat, x.val.seq n = y.val.seq n) : x = y := by
  cases x; cases y; congr; exact LInf.ext h

def zero : SplitLimit where
  val := LInf.zero
  lim_eq := by
    show Real.RealConvergesTo (fun _ => (0 : Real)) (0 + 0)
    rw [Real.add_zero]
    exact Real.realConvergesTo_const 0

def add (x y : SplitLimit) : SplitLimit where
  val := LInf.add x.val y.val
  lim_eq := by
    have h := Real.realConvergesTo_add x.lim_eq y.lim_eq
    rw [Real.add_add_add_comm] at h
    exact h

def neg (x : SplitLimit) : SplitLimit where
  val := LInf.neg x.val
  lim_eq := by
    have h := Real.realConvergesTo_neg x.lim_eq
    rw [Real.neg_add] at h
    exact h

def smul (c : Real) (x : SplitLimit) : SplitLimit where
  val := LInf.smul c x.val
  lim_eq := by
    have h := Real.realConvergesTo_smul c x.lim_eq
    rw [Real.left_distrib] at h
    exact h

noncomputable def norm (x : SplitLimit) : Real := LInf.norm x.val

def pos (x : SplitLimit) : Prop := ∀ n : Nat, 0 ≤ x.val.seq n

theorem norm_eq_zero (x : SplitLimit) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h
    apply ext; intro n
    have hle : Real.abs (x.val.seq n) ≤ 0 := h ▸ LInf.abs_le_norm x.val n
    have h1 := Real.abs_le_iff.mp hle
    rw [Real.neg_zero] at h1
    exact Real.le_antisymm h1.2 h1.1
  · intro h; rw [h]; exact LInf.norm_zero

theorem complete_split (s : Nat → SplitLimit)
    (hs : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      norm (add (s m) (neg (s n))) < ε) :
    ∃ x : SplitLimit, ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      norm (add (s n) (neg x)) < ε := by
  have hLInfCauchy : LInf.IsCauchy (fun n => (s n).val) := hs
  obtain ⟨a, ha⟩ := LInf.complete hLInfCauchy
  have hlim : Real.RealConvergesTo (fun k => a.seq (k + 2)) (a.seq 0 + a.seq 1) := by
    intro ε hε
    have hq : 0 < ε / 2 / 2 := Real.quarter_pos hε
    obtain ⟨N, hN⟩ := ha (ε / 2 / 2) hq
    have hSN : LInf.norm (LInf.sub (s N).val a) < ε / 2 / 2 := hN N (Nat.le_refl N)
    obtain ⟨K, hK⟩ := (s N).lim_eq (ε / 2 / 2) hq
    refine ⟨K, fun k hk => ?_⟩
    have h1 : Real.abs (a.seq (k + 2) - (s N).val.seq (k + 2)) < ε / 2 / 2 := by
      rw [Real.abs_sub_comm]
      exact Real.lt_of_le_of_lt (LInf.abs_le_norm (LInf.sub (s N).val a) (k + 2)) hSN
    have h2 : Real.abs ((s N).val.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1)) < ε / 2 / 2 :=
      hK k hk
    have h3 : Real.abs ((s N).val.seq 0 - a.seq 0) < ε / 2 / 2 :=
      Real.lt_of_le_of_lt (LInf.abs_le_norm (LInf.sub (s N).val a) 0) hSN
    have h4 : Real.abs ((s N).val.seq 1 - a.seq 1) < ε / 2 / 2 :=
      Real.lt_of_le_of_lt (LInf.abs_le_norm (LInf.sub (s N).val a) 1) hSN
    have edecomp : a.seq (k + 2) - (a.seq 0 + a.seq 1) =
        ((a.seq (k + 2) - (s N).val.seq (k + 2)) +
         ((s N).val.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1))) +
        (((s N).val.seq 0 - a.seq 0) + ((s N).val.seq 1 - a.seq 1)) := by
      have p1 : (a.seq (k + 2) - (s N).val.seq (k + 2)) +
                ((s N).val.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1)) =
                a.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
            ← Real.add_assoc (-((s N).val.seq (k + 2))), Real.add_left_neg, Real.zero_add]
      have p2 : ((s N).val.seq 0 - a.seq 0) + ((s N).val.seq 1 - a.seq 1) =
                ((s N).val.seq 0 + (s N).val.seq 1) - (a.seq 0 + a.seq 1) := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.add_add_add_comm]
      rw [p1, p2, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
          ← Real.add_assoc (-((s N).val.seq 0 + (s N).val.seq 1)), Real.add_left_neg, Real.zero_add]
    rw [edecomp]
    have t1 := Real.abs_add_le
      ((a.seq (k + 2) - (s N).val.seq (k + 2)) + ((s N).val.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1)))
      (((s N).val.seq 0 - a.seq 0) + ((s N).val.seq 1 - a.seq 1))
    have t2 := Real.abs_add_le
      (a.seq (k + 2) - (s N).val.seq (k + 2))
      ((s N).val.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1))
    have t3 := Real.abs_add_le
      ((s N).val.seq 0 - a.seq 0)
      ((s N).val.seq 1 - a.seq 1)
    have hlt1 : Real.abs (a.seq (k + 2) - (s N).val.seq (k + 2)) +
                Real.abs ((s N).val.seq (k + 2) - ((s N).val.seq 0 + (s N).val.seq 1)) <
                ε / 2 / 2 + ε / 2 / 2 := Real.add_lt_add h1 h2
    have hlt2 : Real.abs ((s N).val.seq 0 - a.seq 0) + Real.abs ((s N).val.seq 1 - a.seq 1) <
                ε / 2 / 2 + ε / 2 / 2 := Real.add_lt_add h3 h4
    have hlt3 := Real.add_lt_add (Real.lt_of_le_of_lt t2 hlt1) (Real.lt_of_le_of_lt t3 hlt2)
    rw [← Real.add_assoc, Real.four_quarters_eq] at hlt3
    exact Real.lt_of_le_of_lt t1 hlt3
  exact ⟨⟨a, hlim⟩, ha⟩

theorem pos_closed_split (s : Nat → SplitLimit) (x : SplitLimit)
    (hs : ∀ n, pos (s n))
    (hconv : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      norm (add (s n) (neg x)) < ε) : pos x := by
  intro k
  have hrc : Real.RealConvergesTo (fun n => (s n).val.seq k) (x.val.seq k) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    exact ⟨N, fun n hn => Real.lt_of_le_of_lt (LInf.abs_le_norm (LInf.sub (s n).val x.val) k) (hN n hn)⟩
  exact Real.ge_of_realConvergesTo hrc (fun n => hs n k)

noncomputable def space : OrderedBanachSpace.{0} where
  carrier := SplitLimit
  zero := zero
  add := add
  neg := neg
  smul := smul
  add_assoc := fun x y z => ext fun k => Real.add_assoc _ _ _
  add_comm := fun x y => ext fun k => Real.add_comm _ _
  zero_add := fun x => ext fun k => Real.zero_add _
  add_left_neg := fun x => ext fun k => Real.add_left_neg _
  smul_add := fun a x y => ext fun k => Real.left_distrib _ _ _
  add_smul := fun a b x => ext fun k => Real.right_distrib _ _ _
  mul_smul := fun a b x => ext fun k => Real.mul_assoc _ _ _
  one_smul := fun x => ext fun k => Real.one_mul _
  norm := norm
  norm_nonneg := fun x => LInf.norm_nonneg x.val
  norm_eq_zero := norm_eq_zero
  norm_smul := fun a x => LInf.norm_smul a x.val
  norm_add_le := fun x y => LInf.norm_add_le x.val y.val
  complete := complete_split
  pos := pos
  pos_zero := fun _ => Real.le_refl 0
  pos_add := fun x y hx hy n => by
    have h := Real.add_le_add (hx n) (hy n)
    rw [Real.add_zero] at h
    exact h
  pos_smul := fun a x ha hx n => Real.mul_nonneg ha (hx n)
  pos_pointed := fun x hx hnx => by
    apply ext; intro n
    have h1 := hx n
    have h2 : 0 ≤ -(x.val.seq n) := hnx n
    have h3 : x.val.seq n ≤ 0 := by
      have := Real.neg_le_neg h2
      rw [Real.neg_neg, Real.neg_zero] at this
      exact this
    exact Real.le_antisymm h3 h1
  pos_closed := pos_closed_split

theorem le_iff {x y : SplitLimit} : space.le x y ↔ ∀ n : Nat, x.val.seq n ≤ y.val.seq n := by
  constructor
  · intro h n
    have hn : 0 ≤ y.val.seq n + -(x.val.seq n) := h n
    have h1 := Real.add_le_add_right hn (x.val.seq n)
    rw [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at h1
    exact h1
  · intro h n
    show 0 ≤ y.val.seq n + -(x.val.seq n)
    have h1 := Real.add_le_add_right (h n) (-(x.val.seq n))
    rw [Real.add_right_neg] at h1
    exact h1

/-! ### `SplitLimit` has a normal and generating cone -/

theorem isNormalCone : space.IsNormalCone := by
  refine ⟨1, Real.le_of_lt Real.zero_lt_one, fun x y hx hxy => ?_⟩
  rw [Real.one_mul]
  have hx0 : ∀ n, 0 ≤ x.val.seq n := le_iff.mp hx
  have hxy0 : ∀ n, x.val.seq n ≤ y.val.seq n := le_iff.mp hxy
  exact LInf.norm_le_iff.mpr fun n => by
    rw [Real.abs_of_nonneg (hx0 n)]
    exact Real.le_trans (hxy0 n) (Real.le_trans (Real.le_abs _) (LInf.abs_le_norm y.val n))

noncomputable def halfOne : Real := (1 : Real) / 2

theorem halfOne_nonneg : 0 ≤ halfOne := Real.le_of_lt (Real.half_pos Real.zero_lt_one)

theorem halfOne_add_halfOne : halfOne + halfOne = 1 := Real.half_add_half 1

theorem halfOne_le_one : halfOne ≤ 1 := by
  have h := Real.add_le_add_left halfOne_nonneg halfOne
  rw [Real.add_zero, halfOne_add_halfOne] at h
  exact h

noncomputable def orderUnit : SplitLimit where
  val := ⟨fun n => match n with | 0 => halfOne | 1 => halfOne | _ + 2 => 1,
    ⟨1, fun n => by
      cases n with
      | zero => rw [Real.abs_of_nonneg halfOne_nonneg]; exact halfOne_le_one
      | succ m =>
        cases m with
        | zero => rw [Real.abs_of_nonneg halfOne_nonneg]; exact halfOne_le_one
        | succ _ => rw [Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1⟩⟩
  lim_eq := by
    show Real.RealConvergesTo (fun _ => (1 : Real)) (halfOne + halfOne)
    rw [halfOne_add_halfOne]
    exact Real.realConvergesTo_const 1

theorem isGeneratingCone : space.IsGeneratingCone := by
  intro x
  let M : Real := norm x
  let c : Real := M + M
  let z : SplitLimit := smul c orderUnit
  let y : SplitLimit := add z x
  have hM : 0 ≤ M := LInf.norm_nonneg x.val
  have hc : 0 ≤ c := by
    have h := Real.add_le_add hM hM; rw [Real.add_zero] at h; exact h
  have hz : pos z := fun n => by
    show 0 ≤ c * orderUnit.val.seq n
    cases n with
    | zero => exact Real.mul_nonneg hc halfOne_nonneg
    | succ m =>
      cases m with
      | zero => exact Real.mul_nonneg hc halfOne_nonneg
      | succ _ => exact Real.mul_nonneg hc (Real.le_of_lt Real.zero_lt_one)
  have hMhalf : (M + M) * halfOne = M := by
    show (M + M) * ((1 : Real) / 2) = M
    rw [Real.right_distrib, Real.mul_halfOne, Real.half_add_half]
  have hy : pos y := fun n => by
    show 0 ≤ c * orderUnit.val.seq n + x.val.seq n
    have hbound : -M ≤ x.val.seq n := (Real.abs_le_iff.mp (LInf.abs_le_norm x.val n)).1
    have hcm : M ≤ c * orderUnit.val.seq n := by
      cases n with
      | zero => exact hMhalf ▸ Real.le_refl M
      | succ m =>
        cases m with
        | zero => exact hMhalf ▸ Real.le_refl M
        | succ _ =>
          show M ≤ (M + M) * 1
          rw [Real.mul_one]
          have h := Real.add_le_add_left hM M
          rw [Real.add_zero] at h; exact h
    have h1 := Real.add_le_add hcm hbound
    rw [Real.add_right_neg] at h1
    exact h1
  refine ⟨y, z, hy, hz, ?_⟩
  apply ext; intro n
  show x.val.seq n = (z.val.seq n + x.val.seq n) + -(z.val.seq n)
  rw [Real.add_comm (z.val.seq n), Real.add_assoc, Real.add_right_neg, Real.add_zero]

/-! ### Every increasing net in `SplitLimit` with a supremum converges in norm -/

private theorem sup_coord_near_0 {J : DirectedSet.{v}} {f : J.carrier → SplitLimit} {h : SplitLimit}
    (hsup : space.IsNetSupremum J f h) :
    ∀ ε : Real, 0 < ε → ∃ j : J.carrier, h.val.seq 0 - (f j).val.seq 0 < ε := by
  let S : Real → Prop := fun r => ∃ j : J.carrier, r = (f j).val.seq 0
  obtain ⟨jinit⟩ := J.nonempty
  have hne : ∃ r, S r := ⟨(f jinit).val.seq 0, jinit, rfl⟩
  have hbdd : ∃ M, ∀ r, S r → r ≤ M := ⟨h.val.seq 0, fun r ⟨j, hj⟩ => hj ▸ (le_iff.mp (hsup.1 j) 0)⟩
  obtain ⟨s0, hs0_ub, hs0_lub⟩ := Real.exists_sSup S hne hbdd
  have hs0_le : s0 ≤ h.val.seq 0 := hs0_lub (h.val.seq 0) (fun r ⟨j, hj⟩ => hj ▸ (le_iff.mp (hsup.1 j) 0))
  let diff : Real := h.val.seq 0 - s0
  have hdiff_nn : 0 ≤ diff := by
    have := Real.add_le_add_right hs0_le (-s0)
    rw [Real.add_right_neg] at this
    exact this
  let uVal : LInf :=
    ⟨fun n => match n with
       | 0 => s0
       | 1 => h.val.seq 1 + diff
       | k + 2 => h.val.seq (k + 2),
     by
       obtain ⟨M, hM⟩ := h.val.bdd
       let M' : Real := Real.maxR M (Real.maxR (Real.abs s0) (Real.abs (h.val.seq 1 + diff)))
       refine ⟨M', fun n => ?_⟩
       cases n with
       | zero => exact Real.le_trans (Real.le_maxR_left _ _) (Real.le_maxR_right _ _)
       | succ m =>
         cases m with
         | zero => exact Real.le_trans (Real.le_maxR_right _ _) (Real.le_maxR_right _ _)
         | succ k => exact Real.le_trans (hM (k + 2)) (Real.le_maxR_left _ _)⟩
  have hu_lim : Real.RealConvergesTo (fun k => uVal.seq (k + 2)) (uVal.seq 0 + uVal.seq 1) := by
    have esum : s0 + (h.val.seq 1 + diff) = h.val.seq 0 + h.val.seq 1 := by
      show s0 + (h.val.seq 1 + (h.val.seq 0 + -s0)) = h.val.seq 0 + h.val.seq 1
      calc s0 + (h.val.seq 1 + (h.val.seq 0 + -s0))
          = s0 + ((h.val.seq 0 + -s0) + h.val.seq 1) := by rw [Real.add_comm (h.val.seq 1)]
        _ = (s0 + (h.val.seq 0 + -s0)) + h.val.seq 1 := (Real.add_assoc _ _ _).symm
        _ = ((s0 + -s0) + h.val.seq 0) + h.val.seq 1 := by
              rw [Real.add_comm (h.val.seq 0) (-s0), ← Real.add_assoc s0 (-s0)]
        _ = h.val.seq 0 + h.val.seq 1 := by rw [Real.add_right_neg, Real.zero_add]
    show Real.RealConvergesTo (fun k => h.val.seq (k + 2)) (s0 + (h.val.seq 1 + diff))
    rw [esum]
    exact h.lim_eq
  let u : SplitLimit := ⟨uVal, hu_lim⟩
  have hu_ub : space.IsNetUpperBound J f u := by
    intro j
    apply le_iff.mpr; intro n
    cases n with
    | zero => exact hs0_ub _ ⟨j, rfl⟩
    | succ m =>
      cases m with
      | zero =>
        show (f j).val.seq 1 ≤ h.val.seq 1 + diff
        have h1 := le_iff.mp (hsup.1 j) 1
        have h2 := Real.add_le_add_left hdiff_nn (h.val.seq 1)
        rw [Real.add_zero] at h2
        exact Real.le_trans h1 h2
      | succ k => exact le_iff.mp (hsup.1 j) (k + 2)
  have hh_le_s0 : h.val.seq 0 ≤ s0 := le_iff.mp (hsup.2 u hu_ub) 0
  have heq : h.val.seq 0 = s0 := Real.le_antisymm hh_le_s0 hs0_le
  intro ε hε
  obtain ⟨r, ⟨j, rfl⟩, hlt⟩ := Real.exists_near_sSup hs0_lub hε
  exact ⟨j, heq ▸ hlt⟩

private theorem sup_coord_near_1 {J : DirectedSet.{v}} {f : J.carrier → SplitLimit} {h : SplitLimit}
    (hsup : space.IsNetSupremum J f h) :
    ∀ ε : Real, 0 < ε → ∃ j : J.carrier, h.val.seq 1 - (f j).val.seq 1 < ε := by
  let S : Real → Prop := fun r => ∃ j : J.carrier, r = (f j).val.seq 1
  obtain ⟨jinit⟩ := J.nonempty
  have hne : ∃ r, S r := ⟨(f jinit).val.seq 1, jinit, rfl⟩
  have hbdd : ∃ M, ∀ r, S r → r ≤ M := ⟨h.val.seq 1, fun r ⟨j, hj⟩ => hj ▸ (le_iff.mp (hsup.1 j) 1)⟩
  obtain ⟨s1, hs1_ub, hs1_lub⟩ := Real.exists_sSup S hne hbdd
  have hs1_le : s1 ≤ h.val.seq 1 := hs1_lub (h.val.seq 1) (fun r ⟨j, hj⟩ => hj ▸ (le_iff.mp (hsup.1 j) 1))
  let diff : Real := h.val.seq 1 - s1
  have hdiff_nn : 0 ≤ diff := by
    have := Real.add_le_add_right hs1_le (-s1)
    rw [Real.add_right_neg] at this
    exact this
  let uVal : LInf :=
    ⟨fun n => match n with
       | 0 => h.val.seq 0 + diff
       | 1 => s1
       | k + 2 => h.val.seq (k + 2),
     by
       obtain ⟨M, hM⟩ := h.val.bdd
       let M' : Real := Real.maxR M (Real.maxR (Real.abs (h.val.seq 0 + diff)) (Real.abs s1))
       refine ⟨M', fun n => ?_⟩
       cases n with
       | zero => exact Real.le_trans (Real.le_maxR_left _ _) (Real.le_maxR_right _ _)
       | succ m =>
         cases m with
         | zero => exact Real.le_trans (Real.le_maxR_right _ _) (Real.le_maxR_right _ _)
         | succ k => exact Real.le_trans (hM (k + 2)) (Real.le_maxR_left _ _)⟩
  have hu_lim : Real.RealConvergesTo (fun k => uVal.seq (k + 2)) (uVal.seq 0 + uVal.seq 1) := by
    have esum : (h.val.seq 0 + diff) + s1 = h.val.seq 0 + h.val.seq 1 := by
      show (h.val.seq 0 + (h.val.seq 1 + -s1)) + s1 = h.val.seq 0 + h.val.seq 1
      rw [Real.add_assoc, Real.add_assoc, Real.add_left_neg, Real.add_zero]
    show Real.RealConvergesTo (fun k => h.val.seq (k + 2)) ((h.val.seq 0 + diff) + s1)
    rw [esum]
    exact h.lim_eq
  let u : SplitLimit := ⟨uVal, hu_lim⟩
  have hu_ub : space.IsNetUpperBound J f u := by
    intro j
    apply le_iff.mpr; intro n
    cases n with
    | zero =>
      show (f j).val.seq 0 ≤ h.val.seq 0 + diff
      have h1 := le_iff.mp (hsup.1 j) 0
      have h2 := Real.add_le_add_left hdiff_nn (h.val.seq 0)
      rw [Real.add_zero] at h2
      exact Real.le_trans h1 h2
    | succ m =>
      cases m with
      | zero => exact hs1_ub _ ⟨j, rfl⟩
      | succ k => exact le_iff.mp (hsup.1 j) (k + 2)
  have hh_le_s1 : h.val.seq 1 ≤ s1 := le_iff.mp (hsup.2 u hu_ub) 1
  have heq : h.val.seq 1 = s1 := Real.le_antisymm hh_le_s1 hs1_le
  intro ε hε
  obtain ⟨r, ⟨j, rfl⟩, hlt⟩ := Real.exists_near_sSup hs1_lub hε
  exact ⟨j, heq ▸ hlt⟩

private theorem sup_coord_near_tail {J : DirectedSet.{v}} {f : J.carrier → SplitLimit} {h : SplitLimit}
    (hsup : space.IsNetSupremum J f h) (k : Nat) :
    ∀ ε : Real, 0 < ε → ∃ j : J.carrier, h.val.seq (k + 2) - (f j).val.seq (k + 2) < ε := by
  let S : Real → Prop := fun r => ∃ j : J.carrier, r = (f j).val.seq (k + 2)
  obtain ⟨jinit⟩ := J.nonempty
  have hne : ∃ r, S r := ⟨(f jinit).val.seq (k + 2), jinit, rfl⟩
  have hbdd : ∃ M, ∀ r, S r → r ≤ M :=
    ⟨h.val.seq (k + 2), fun r ⟨j, hj⟩ => hj ▸ (le_iff.mp (hsup.1 j) (k + 2))⟩
  obtain ⟨sk, hsk_ub, hsk_lub⟩ := Real.exists_sSup S hne hbdd
  have hsk_le : sk ≤ h.val.seq (k + 2) :=
    hsk_lub (h.val.seq (k + 2)) (fun r ⟨j, hj⟩ => hj ▸ (le_iff.mp (hsup.1 j) (k + 2)))
  let wVal : LInf :=
    ⟨fun n => if n = k + 2 then sk else h.val.seq n,
     by
       obtain ⟨M, hM⟩ := h.val.bdd
       refine ⟨Real.maxR M (Real.abs sk), fun n => ?_⟩
       by_cases hn : n = k + 2
       · simp only [hn, ite_true]; exact Real.le_maxR_right _ _
       · simp only [hn, ite_false]; exact Real.le_trans (hM n) (Real.le_maxR_left _ _)⟩
  have hw0 : wVal.seq 0 = h.val.seq 0 := by
    have hne0 : (0 : Nat) ≠ k + 2 := by omega
    show (if (0 : Nat) = k + 2 then sk else h.val.seq 0) = h.val.seq 0
    simp only [hne0, ite_false]
  have hw1 : wVal.seq 1 = h.val.seq 1 := by
    have hne1 : (1 : Nat) ≠ k + 2 := by omega
    show (if (1 : Nat) = k + 2 then sk else h.val.seq 1) = h.val.seq 1
    simp only [hne1, ite_false]
  have hw_lim : Real.RealConvergesTo (fun m => wVal.seq (m + 2)) (wVal.seq 0 + wVal.seq 1) := by
    rw [hw0, hw1]
    intro ε hε
    obtain ⟨N, hN⟩ := h.lim_eq ε hε
    refine ⟨Nat.max N (k + 1), fun m hm => ?_⟩
    have hnem : m + 2 ≠ k + 2 := by
      have : k + 1 ≤ m := Nat.le_trans (Nat.le_max_right N (k + 1)) hm
      omega
    have hwm : wVal.seq (m + 2) = h.val.seq (m + 2) := by
      show (if m + 2 = k + 2 then sk else h.val.seq (m + 2)) = h.val.seq (m + 2)
      simp only [hnem, ite_false]
    dsimp only
    rw [hwm]
    exact hN m (Nat.le_trans (Nat.le_max_left N (k + 1)) hm)
  let w : SplitLimit := ⟨wVal, hw_lim⟩
  have hw_ub : space.IsNetUpperBound J f w := by
    intro j
    apply le_iff.mpr; intro n
    show (f j).val.seq n ≤ if n = k + 2 then sk else h.val.seq n
    by_cases hn : n = k + 2
    · simp only [hn, ite_true]; exact hsk_ub _ ⟨j, rfl⟩
    · simp only [hn, ite_false]; exact le_iff.mp (hsup.1 j) n
  have hh_le_sk : h.val.seq (k + 2) ≤ sk := by
    have hle := le_iff.mp (hsup.2 w hw_ub) (k + 2)
    have hwk : wVal.seq (k + 2) = sk := by
      show (if k + 2 = k + 2 then sk else h.val.seq (k + 2)) = sk
      simp only [ite_true]
    exact hwk ▸ hle
  have heq : h.val.seq (k + 2) = sk := Real.le_antisymm hh_le_sk hsk_le
  intro ε hε
  obtain ⟨r, ⟨j, rfl⟩, hlt⟩ := Real.exists_near_sSup hsk_lub hε
  exact ⟨j, heq ▸ hlt⟩

private theorem directed_fin_bound {J : DirectedSet.{v}} (base : J.carrier)
    (P : Nat → J.carrier → Prop)
    (hmono : ∀ k j1 j2, J.le j1 j2 → P k j1 → P k j2)
    (hex : ∀ k, ∃ j, P k j) :
    ∀ K : Nat, ∃ j0 : J.carrier, J.le base j0 ∧ ∀ k : Nat, k < K → P k j0 := by
  intro K
  induction K with
  | zero => exact ⟨base, J.le_refl base, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ K ih =>
    obtain ⟨j1, hbj1, hltK⟩ := ih
    obtain ⟨j2, hPK⟩ := hex K
    obtain ⟨j0, hj10, hj20⟩ := J.directed j1 j2
    refine ⟨j0, J.le_trans base j1 j0 hbj1 hj10, fun k hk => ?_⟩
    by_cases hkeq : k = K
    · exact hkeq ▸ hmono K j2 j0 hj20 hPK
    · have hklt : k < K := by omega
      exact hmono k j1 j0 hj10 (hltK k hklt)

theorem everyIncreasingNetWithSupConverges.{v} :
    space.EveryIncreasingNetWithSupConverges.{0, v} := by
  intro J f h hf_inc hf_sup ε hε
  have h8 : 0 < ε / 2 / 2 / 2 := Real.eighth_pos hε
  have h4 : 0 < ε / 2 / 2 := Real.quarter_pos hε
  have h2 : 0 < ε / 2 := Real.half_pos hε
  obtain ⟨j0, hj0⟩ := sup_coord_near_0 hf_sup (ε / 2 / 2 / 2) h8
  obtain ⟨j1, hj1⟩ := sup_coord_near_1 hf_sup (ε / 2 / 2 / 2) h8
  obtain ⟨ja, hj0a, hj1a⟩ := J.directed j0 j1
  have hdiff0_ja : h.val.seq 0 - (f ja).val.seq 0 < ε / 2 / 2 / 2 := by
    have hle : (f j0).val.seq 0 ≤ (f ja).val.seq 0 := le_iff.mp (hf_inc j0 ja hj0a) 0
    have hsub : h.val.seq 0 - (f ja).val.seq 0 ≤ h.val.seq 0 - (f j0).val.seq 0 :=
      Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq 0)
    exact Real.lt_of_le_of_lt hsub hj0
  have hdiff1_ja : h.val.seq 1 - (f ja).val.seq 1 < ε / 2 / 2 / 2 := by
    have hle : (f j1).val.seq 1 ≤ (f ja).val.seq 1 := le_iff.mp (hf_inc j1 ja hj1a) 1
    have hsub : h.val.seq 1 - (f ja).val.seq 1 ≤ h.val.seq 1 - (f j1).val.seq 1 :=
      Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq 1)
    exact Real.lt_of_le_of_lt hsub hj1
  have hsum_ja : (h.val.seq 0 + h.val.seq 1) - ((f ja).val.seq 0 + (f ja).val.seq 1) < ε / 2 / 2 := by
    have e : (h.val.seq 0 + h.val.seq 1) - ((f ja).val.seq 0 + (f ja).val.seq 1) =
             (h.val.seq 0 - (f ja).val.seq 0) + (h.val.seq 1 - (f ja).val.seq 1) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.add_add_add_comm]
    rw [e]
    have hlt := Real.add_lt_add hdiff0_ja hdiff1_ja
    rw [Real.half_add_half] at hlt
    exact hlt
  obtain ⟨Kh, hKh⟩ := h.lim_eq (ε / 2 / 2) h4
  obtain ⟨Ka, hKa⟩ := (f ja).lim_eq (ε / 2 / 2) h4
  let K : Nat := Nat.max Kh Ka
  have hfin := directed_fin_bound ja
    (fun k j => h.val.seq (k + 2) - (f j).val.seq (k + 2) < ε / 2)
    (fun k jA jB hAB hPA => by
      have hle : (f jA).val.seq (k + 2) ≤ (f jB).val.seq (k + 2) := le_iff.mp (hf_inc jA jB hAB) (k + 2)
      have hsub : h.val.seq (k + 2) - (f jB).val.seq (k + 2) ≤ h.val.seq (k + 2) - (f jA).val.seq (k + 2) :=
        Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq (k + 2))
      exact Real.lt_of_le_of_lt hsub hPA)
    (fun k => sup_coord_near_tail hf_sup k (ε / 2) h2)
    K
  obtain ⟨jstar, hjastar, hltK⟩ := hfin
  refine ⟨jstar, fun j hj => ?_⟩
  have hja_le_j : J.le ja j := J.le_trans ja jstar j hjastar hj
  have hbound_all : ∀ n : Nat, Real.abs ((f j).val.seq n - h.val.seq n) ≤ ε / 2 + ε / 2 / 2 := by
    intro n
    rw [Real.abs_sub_comm]
    have hnn : 0 ≤ h.val.seq n - (f j).val.seq n := by
      have hle := le_iff.mp (hf_sup.1 j) n
      have h1 := Real.add_le_add_right hle (-((f j).val.seq n))
      rw [Real.add_right_neg] at h1
      exact h1
    rw [Real.abs_of_nonneg hnn]
    have h8le : ε / 2 / 2 / 2 ≤ ε / 2 + ε / 2 / 2 := by
      have h1 : ε / 2 / 2 / 2 ≤ ε / 2 / 2 := by
        have := Real.add_le_add_left (Real.le_of_lt h8) (ε / 2 / 2 / 2)
        rw [Real.add_zero, Real.half_add_half] at this
        exact this
      have h2' : ε / 2 / 2 ≤ ε / 2 + ε / 2 / 2 := by
        have := Real.add_le_add_right (Real.le_of_lt h2) (ε / 2 / 2)
        rw [Real.zero_add] at this
        exact this
      exact Real.le_trans h1 h2'
    cases n with
    | zero =>
      have hle : (f ja).val.seq 0 ≤ (f j).val.seq 0 := le_iff.mp (hf_inc ja j hja_le_j) 0
      have hsub : h.val.seq 0 - (f j).val.seq 0 ≤ h.val.seq 0 - (f ja).val.seq 0 :=
        Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq 0)
      exact Real.le_trans hsub (Real.le_trans (Real.le_of_lt hdiff0_ja) h8le)
    | succ m =>
      cases m with
      | zero =>
        have hle : (f ja).val.seq 1 ≤ (f j).val.seq 1 := le_iff.mp (hf_inc ja j hja_le_j) 1
        have hsub : h.val.seq 1 - (f j).val.seq 1 ≤ h.val.seq 1 - (f ja).val.seq 1 :=
          Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq 1)
        exact Real.le_trans hsub (Real.le_trans (Real.le_of_lt hdiff1_ja) h8le)
      | succ k =>
        by_cases hk : k < K
        · have hle : (f jstar).val.seq (k + 2) ≤ (f j).val.seq (k + 2) := le_iff.mp (hf_inc jstar j hj) (k + 2)
          have hsub : h.val.seq (k + 2) - (f j).val.seq (k + 2) ≤ h.val.seq (k + 2) - (f jstar).val.seq (k + 2) :=
            Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq (k + 2))
          have h2le : ε / 2 ≤ ε / 2 + ε / 2 / 2 := by
            have := Real.add_le_add_left (Real.le_of_lt h4) (ε / 2)
            rw [Real.add_zero] at this
            exact this
          exact Real.le_trans hsub (Real.le_trans (Real.le_of_lt (hltK k hk)) h2le)
        · have hkge : K ≤ k := Nat.le_of_not_lt hk
          have hle : (f ja).val.seq (k + 2) ≤ (f j).val.seq (k + 2) := le_iff.mp (hf_inc ja j hja_le_j) (k + 2)
          have hsub : h.val.seq (k + 2) - (f j).val.seq (k + 2) ≤ h.val.seq (k + 2) - (f ja).val.seq (k + 2) :=
            Real.add_le_add_left (Real.neg_le_neg hle) (h.val.seq (k + 2))
          have hA : h.val.seq (k + 2) - (h.val.seq 0 + h.val.seq 1) ≤ ε / 2 / 2 :=
            Real.le_trans (Real.le_abs _) (Real.le_of_lt (hKh k (Nat.le_trans (Nat.le_max_left Kh Ka) hkge)))
          have hB : ((f ja).val.seq 0 + (f ja).val.seq 1) - (f ja).val.seq (k + 2) ≤ ε / 2 / 2 := by
            have hab := hKa k (Nat.le_trans (Nat.le_max_right Kh Ka) hkge)
            rw [Real.abs_sub_comm] at hab
            exact Real.le_trans (Real.le_abs _) (Real.le_of_lt hab)
          have edec : h.val.seq (k + 2) - (f ja).val.seq (k + 2) =
              (h.val.seq (k + 2) - (h.val.seq 0 + h.val.seq 1)) +
              ((h.val.seq 0 + h.val.seq 1) - ((f ja).val.seq 0 + (f ja).val.seq 1)) +
              (((f ja).val.seq 0 + (f ja).val.seq 1) - (f ja).val.seq (k + 2)) := by
            have p1 : (h.val.seq (k + 2) - (h.val.seq 0 + h.val.seq 1)) +
                      ((h.val.seq 0 + h.val.seq 1) - ((f ja).val.seq 0 + (f ja).val.seq 1)) =
                      h.val.seq (k + 2) - ((f ja).val.seq 0 + (f ja).val.seq 1) := by
              rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
                  ← Real.add_assoc (-(h.val.seq 0 + h.val.seq 1)), Real.add_left_neg, Real.zero_add]
            rw [p1, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
                ← Real.add_assoc (-((f ja).val.seq 0 + (f ja).val.seq 1)), Real.add_left_neg, Real.zero_add]
          have hsum3 : h.val.seq (k + 2) - (f ja).val.seq (k + 2) ≤ ε / 2 + ε / 2 / 2 := by
            rw [edec]
            have s1 := Real.add_le_add hA (Real.le_of_lt hsum_ja)
            rw [Real.half_add_half] at s1
            exact Real.add_le_add s1 hB
          exact Real.le_trans hsub hsum3
  have hnorm_le : LInf.norm (LInf.sub (f j).val h.val) ≤ ε / 2 + ε / 2 / 2 :=
    LInf.norm_le_iff.mpr hbound_all
  exact Real.lt_of_le_of_lt hnorm_le (Real.half_plus_quarter_lt hε)

/-! ### The increasing order-bounded sequence without norm convergence (and without supremum) -/

def seqCounter (n : Nat) : SplitLimit where
  val := ⟨fun m => match m with
      | 0 => 0
      | 1 => 0
      | k + 2 => if k < n then 1 else 0,
    ⟨1, fun m => by
      cases m with
      | zero => rw [Real.abs_zero]; exact Real.le_of_lt Real.zero_lt_one
      | succ r =>
        cases r with
        | zero => rw [Real.abs_zero]; exact Real.le_of_lt Real.zero_lt_one
        | succ k =>
          by_cases hk : k < n
          · simp only [hk, ite_true, Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]
            exact Real.le_refl 1
          · simp only [hk, ite_false, Real.abs_zero]
            exact Real.le_of_lt Real.zero_lt_one⟩⟩
  lim_eq := by
    intro ε hε
    refine ⟨n, fun k hk => ?_⟩
    have hnot : ¬ (k < n) := Nat.not_lt.mpr hk
    show Real.abs ((if k < n then (1 : Real) else 0) - (0 + 0)) < ε
    simp only [hnot, ite_false, Real.add_zero, Real.sub_self, Real.abs_zero]
    exact hε

theorem seqCounter_increasing : space.IsIncreasing seqCounter := by
  intro m n hmn
  apply le_iff.mpr; intro r
  cases r with
  | zero => exact Real.le_refl 0
  | succ s =>
    cases s with
    | zero => exact Real.le_refl 0
    | succ k =>
      show (if k < m then (1 : Real) else 0) ≤ (if k < n then 1 else 0)
      by_cases hkm : k < m
      · have hkn : k < n := Nat.lt_of_lt_of_le hkm hmn
        simp only [hkm, hkn, ite_true]; exact Real.le_refl 1
      · simp only [hkm, ite_false]
        by_cases hkn : k < n
        · simp only [hkn, ite_true]; exact Real.le_of_lt Real.zero_lt_one
        · simp only [hkn, ite_false]; exact Real.le_refl 0

theorem seqCounter_orderBounded : space.IsOrderBounded seqCounter := by
  refine ⟨zero, orderUnit, fun n => ⟨?_, ?_⟩⟩
  · apply le_iff.mpr; intro r
    cases r with
    | zero => exact Real.le_refl 0
    | succ s =>
      cases s with
      | zero => exact Real.le_refl 0
      | succ k =>
        show (0 : Real) ≤ (if k < n then 1 else 0)
        by_cases hk : k < n
        · simp only [hk, ite_true]; exact Real.le_of_lt Real.zero_lt_one
        · simp only [hk, ite_false]; exact Real.le_refl 0
  · apply le_iff.mpr; intro r
    cases r with
    | zero => exact halfOne_nonneg
    | succ s =>
      cases s with
      | zero => exact halfOne_nonneg
      | succ k =>
        show (if k < n then (1 : Real) else 0) ≤ 1
        by_cases hk : k < n
        · simp only [hk, ite_true]; exact Real.le_refl 1
        · simp only [hk, ite_false]; exact Real.le_of_lt Real.zero_lt_one

theorem seqCounter_orderBoundedAbove : space.IsOrderBoundedAbove seqCounter := by
  obtain ⟨_, b, hb⟩ := seqCounter_orderBounded
  exact ⟨b, fun n => (hb n).2⟩

theorem seqCounter_not_converges : ¬ ∃ x : SplitLimit, space.ConvergesTo seqCounter x := by
  rintro ⟨x, hx⟩
  obtain ⟨N, hN⟩ := hx halfOne (Real.half_pos Real.zero_lt_one)
  have h1 : LInf.norm (LInf.sub (seqCounter N).val x.val) < halfOne := hN N (Nat.le_refl N)
  have h2 : LInf.norm (LInf.sub (seqCounter (N + 1)).val x.val) < halfOne :=
    hN (N + 1) (Nat.le_succ N)
  have htri : LInf.norm (LInf.sub (seqCounter (N + 1)).val (seqCounter N).val) < 1 := by
    have hle := LInf.norm_sub_le (seqCounter (N + 1)).val x.val (seqCounter N).val
    rw [LInf.norm_sub_comm x.val (seqCounter N).val] at hle
    have hlt := Real.add_lt_add h2 h1
    rw [halfOne_add_halfOne] at hlt
    exact Real.lt_of_le_of_lt hle hlt
  have hcoord : Real.abs ((seqCounter (N + 1)).val.seq (N + 2) - (seqCounter N).val.seq (N + 2)) = 1 := by
    have hltN : N < N + 1 := Nat.lt_succ_self N
    have hnotN : ¬ (N < N) := Nat.lt_irrefl N
    show Real.abs ((if N < N + 1 then (1 : Real) else 0) - (if N < N then 1 else 0)) = 1
    simp only [hltN, hnotN, ite_true, ite_false]
    rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero,
        Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]
  have hge1 : 1 ≤ LInf.norm (LInf.sub (seqCounter (N + 1)).val (seqCounter N).val) :=
    hcoord ▸ LInf.abs_le_norm (LInf.sub (seqCounter (N + 1)).val (seqCounter N).val) (N + 2)
  exact htri.2 (Real.le_antisymm (Real.le_of_lt htri) hge1)

theorem not_hasLeviProperty : ¬ space.HasLeviProperty := fun h =>
  seqCounter_not_converges (h seqCounter seqCounter_increasing seqCounter_orderBounded)

theorem not_hasLeviPropertyAbove : ¬ space.HasLeviPropertyAbove := fun h =>
  seqCounter_not_converges (h seqCounter seqCounter_increasing seqCounter_orderBoundedAbove)

/-! ### Distinct minimal upper bounds without a supremum in a normal cone -/

def minUB1 : SplitLimit where
  val := ⟨fun n => match n with | 0 => 1 | 1 => 0 | _ + 2 => 1,
    ⟨1, fun n => by
      cases n with
      | zero => rw [Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1
      | succ m =>
        cases m with
        | zero => rw [Real.abs_zero]; exact Real.le_of_lt Real.zero_lt_one
        | succ _ => rw [Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1⟩⟩
  lim_eq := by
    show Real.RealConvergesTo (fun _ => (1 : Real)) (1 + 0)
    rw [Real.add_zero]
    exact Real.realConvergesTo_const 1

def minUB2 : SplitLimit where
  val := ⟨fun n => match n with | 0 => 0 | 1 => 1 | _ + 2 => 1,
    ⟨1, fun n => by
      cases n with
      | zero => rw [Real.abs_zero]; exact Real.le_of_lt Real.zero_lt_one
      | succ m =>
        cases m with
        | zero => rw [Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1
        | succ _ => rw [Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one)]; exact Real.le_refl 1⟩⟩
  lim_eq := by
    show Real.RealConvergesTo (fun _ => (1 : Real)) (0 + 1)
    rw [Real.zero_add]
    exact Real.realConvergesTo_const 1

theorem minUB1_ne_minUB2 : minUB1 ≠ minUB2 := by
  intro h
  have h0 : minUB1.val.seq 0 = minUB2.val.seq 0 := by rw [h]
  exact Real.zero_lt_one.2 h0.symm

private theorem ub_seqCounter_tail {w : SplitLimit} (hw : ∀ n, space.le (seqCounter n) w) :
    ∀ k : Nat, 1 ≤ w.val.seq (k + 2) := by
  intro k
  have h := le_iff.mp (hw (k + 1)) (k + 2)
  have hlt : k < k + 1 := Nat.lt_succ_self k
  show 1 ≤ w.val.seq (k + 2)
  have e : (seqCounter (k + 1)).val.seq (k + 2) = 1 := by
    show (if k < k + 1 then (1 : Real) else 0) = 1
    simp only [hlt, ite_true]
  exact e ▸ h

theorem minUB1_isMinimal : space.IsMinimalUpperBound seqCounter minUB1 := by
  refine ⟨fun n => le_iff.mpr fun r => ?_, fun w hw hwu => ?_⟩
  · cases r with
    | zero => exact Real.le_of_lt Real.zero_lt_one
    | succ s =>
      cases s with
      | zero => exact Real.le_refl 0
      | succ k =>
        show (if k < n then (1 : Real) else 0) ≤ 1
        by_cases hk : k < n
        · simp only [hk, ite_true]; exact Real.le_refl 1
        · simp only [hk, ite_false]; exact Real.le_of_lt Real.zero_lt_one
  · have htail_ge : ∀ k, 1 ≤ w.val.seq (k + 2) := ub_seqCounter_tail hw
    have htail_le : ∀ k, w.val.seq (k + 2) ≤ 1 := fun k => le_iff.mp hwu (k + 2)
    have htail_eq : ∀ k, w.val.seq (k + 2) = 1 := fun k => Real.le_antisymm (htail_le k) (htail_ge k)
    have hsum : w.val.seq 0 + w.val.seq 1 = 1 := by
      have hge1 : 1 ≤ w.val.seq 0 + w.val.seq 1 :=
        Real.ge_of_realConvergesTo w.lim_eq htail_ge
      have hle1 : w.val.seq 0 + w.val.seq 1 ≤ 1 :=
        Real.le_of_realConvergesTo w.lim_eq htail_le
      exact Real.le_antisymm hle1 hge1
    have hw0_le : w.val.seq 0 ≤ 1 := le_iff.mp hwu 0
    have hw1_le : w.val.seq 1 ≤ 0 := le_iff.mp hwu 1
    have hw1_ge : 0 ≤ w.val.seq 1 := le_iff.mp (hw 0) 1
    have hw1_eq : w.val.seq 1 = 0 := Real.le_antisymm hw1_le hw1_ge
    have hw0_eq : w.val.seq 0 = 1 := by
      rw [hw1_eq, Real.add_zero] at hsum; exact hsum
    apply ext; intro r
    cases r with
    | zero => exact hw0_eq
    | succ s =>
      cases s with
      | zero => exact hw1_eq
      | succ k => exact htail_eq k

theorem minUB2_isMinimal : space.IsMinimalUpperBound seqCounter minUB2 := by
  refine ⟨fun n => le_iff.mpr fun r => ?_, fun w hw hwu => ?_⟩
  · cases r with
    | zero => exact Real.le_refl 0
    | succ s =>
      cases s with
      | zero => exact Real.le_of_lt Real.zero_lt_one
      | succ k =>
        show (if k < n then (1 : Real) else 0) ≤ 1
        by_cases hk : k < n
        · simp only [hk, ite_true]; exact Real.le_refl 1
        · simp only [hk, ite_false]; exact Real.le_of_lt Real.zero_lt_one
  · have htail_ge : ∀ k, 1 ≤ w.val.seq (k + 2) := ub_seqCounter_tail hw
    have htail_le : ∀ k, w.val.seq (k + 2) ≤ 1 := fun k => le_iff.mp hwu (k + 2)
    have htail_eq : ∀ k, w.val.seq (k + 2) = 1 := fun k => Real.le_antisymm (htail_le k) (htail_ge k)
    have hsum : w.val.seq 0 + w.val.seq 1 = 1 := by
      have hge1 : 1 ≤ w.val.seq 0 + w.val.seq 1 :=
        Real.ge_of_realConvergesTo w.lim_eq htail_ge
      have hle1 : w.val.seq 0 + w.val.seq 1 ≤ 1 :=
        Real.le_of_realConvergesTo w.lim_eq htail_le
      exact Real.le_antisymm hle1 hge1
    have hw0_le : w.val.seq 0 ≤ 0 := le_iff.mp hwu 0
    have hw0_ge : 0 ≤ w.val.seq 0 := le_iff.mp (hw 0) 0
    have hw0_eq : w.val.seq 0 = 0 := Real.le_antisymm hw0_le hw0_ge
    have hw1_eq : w.val.seq 1 = 1 := by
      rw [hw0_eq, Real.zero_add] at hsum; exact hsum
    apply ext; intro r
    cases r with
    | zero => exact hw0_eq
    | succ s =>
      cases s with
      | zero => exact hw1_eq
      | succ k => exact htail_eq k

theorem seqCounter_no_supremum : ¬ ∃ u : SplitLimit, space.IsSupremum seqCounter u := by
  rintro ⟨u, hu⟩
  have h1 : u = minUB1 := minUB1_isMinimal.2 u hu.1 (hu.2 minUB1 minUB1_isMinimal.1)
  have h2 : u = minUB2 := minUB2_isMinimal.2 u hu.1 (hu.2 minUB2 minUB2_isMinimal.1)
  exact minUB1_ne_minUB2 (h1.symm.trans h2)

end SplitLimit

/-! ## Main Theorems: Negative Resolution of Open Problem 2.5 -/

/--
  **Negative Resolution of Open Problem 2.5 (`op:oc-norm`)** from
  Jochen Glück, *Increasing sequences in ordered Banach spaces – New theorems and open problems*,
  J. Math. Anal. Appl. 551(2) (2025), 129694 (`arXiv:2409.19768`).

  There exists an ordered Banach space `X` (whose cone is normal and generating) such that:
  1. Every increasing net in `X` (over any directed set `J : DirectedSet.{v}`) that has a
     supremum `u ∈ X` converges in norm to `u`;
  2. `X` does NOT satisfy the Levi property (fails Theorem 2.1(i), and hence all equivalent
     conditions of Theorem 2.1).
-/
theorem open_problem_2_5_counterexample.{v} :
    ∃ X : OrderedBanachSpace.{0},
      X.IsNormalCone ∧
      X.IsGeneratingCone ∧
      X.EveryIncreasingNetWithSupConverges.{0, v} ∧
      ¬ X.HasLeviProperty ∧
      ¬ X.HasLeviPropertyAbove :=
  ⟨SplitLimit.space,
   SplitLimit.isNormalCone,
   SplitLimit.isGeneratingCone,
   SplitLimit.everyIncreasingNetWithSupConverges.{v},
   SplitLimit.not_hasLeviProperty,
   SplitLimit.not_hasLeviPropertyAbove⟩

/--
  **Resolution of Glück's Companion Question (Section 2, after Lemma 2.8)**:
  There exists an ordered Banach space `X` with a normal (and generating) cone and an
  increasing order-bounded sequence `s` in `X` that possesses two distinct minimal upper
  bounds (and hence no smallest upper bound / supremum).
-/
theorem normal_cone_minimal_upper_bound_without_supremum :
    ∃ X : OrderedBanachSpace.{0},
      X.IsNormalCone ∧
      X.IsGeneratingCone ∧
      ∃ s : Nat → X.carrier,
        X.IsIncreasing s ∧
        X.IsOrderBounded s ∧
        (∃ u1 u2 : X.carrier, u1 ≠ u2 ∧ X.IsMinimalUpperBound s u1 ∧ X.IsMinimalUpperBound s u2) ∧
        ¬ ∃ u : X.carrier, X.IsSupremum s u :=
  ⟨SplitLimit.space,
   SplitLimit.isNormalCone,
   SplitLimit.isGeneratingCone,
   SplitLimit.seqCounter,
   SplitLimit.seqCounter_increasing,
   SplitLimit.seqCounter_orderBounded,
   ⟨SplitLimit.minUB1, SplitLimit.minUB2, SplitLimit.minUB1_ne_minUB2,
    SplitLimit.minUB1_isMinimal, SplitLimit.minUB2_isMinimal⟩,
   SplitLimit.seqCounter_no_supremum⟩

end OrderedBanachOpenProblem25

#print axioms OrderedBanachOpenProblem25.open_problem_2_5_counterexample
#print axioms OrderedBanachOpenProblem25.normal_cone_minimal_upper_bound_without_supremum

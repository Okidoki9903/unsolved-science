/-
  Resolution of Problem 14 from A. I. Bandura and O. B. Skaskiv,
  "Open problems for entire functions of bounded index in direction",
  Matematychni Studii 43(1) (2015), 103-109 (DOI: 10.15330/ms.43.1.103-109).

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace PlanarZeros

/-! ### Helper combinators for `Quot` -/

def quotLift₂ {α β γ : Sort _} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (h1 : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (h2 : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift (fun a => Quot.lift (f a) (h1 a))
    (fun a1 a2 ha => funext fun qb => Quot.inductionOn qb (fun b => h2 a1 a2 b ha))

theorem quotInd₂ {α β : Sort _} {ra : α → α → Prop} {rb : β → β → Prop}
    {motive : Quot ra → Quot rb → Prop}
    (qa : Quot ra) (qb : Quot rb)
    (h : ∀ a b, motive (Quot.mk ra a) (Quot.mk rb b)) :
    motive qa qb :=
  Quot.inductionOn qa (fun a => Quot.inductionOn qb (fun b => h a b))

theorem quotInd₃ {α β γ : Sort _} {ra : α → α → Prop} {rb : β → β → Prop} {rc : γ → γ → Prop}
    {motive : Quot ra → Quot rb → Quot rc → Prop}
    (qa : Quot ra) (qb : Quot rb) (qc : Quot rc)
    (h : ∀ a b c, motive (Quot.mk ra a) (Quot.mk rb b) (Quot.mk rc c)) :
    motive qa qb qc :=
  Quot.inductionOn qa (fun a => Quot.inductionOn qb (fun b => Quot.inductionOn qc (fun c => h a b c)))

/-! ### Section 1: Rational Numbers `Q` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QRaw) : QEquiv a a := rfl
theorem qEquiv_symm {a b : QRaw} (h : QEquiv a b) : QEquiv b a := h.symm
theorem qEquiv_trans {a b c : QRaw} (h1 : QEquiv a b) (h2 : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have hb0 := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h

abbrev Q : Type := Quot QEquiv

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quot.mk QEquiv ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : OfNat Q n := ⟨ofNat n⟩

theorem sound {a b : QRaw} (h : QEquiv a b) : Quot.mk QEquiv a = Quot.mk QEquiv b :=
  Quot.sound h

theorem exact {a b : QRaw} (h : Quot.mk QEquiv a = Quot.mk QEquiv b) : QEquiv a b := by
  let P : Q → Prop := Quot.lift (fun x => QEquiv a x)
    (fun _ _ hxy => propext ⟨fun hax => qEquiv_trans hax hxy, fun hay => qEquiv_trans hay (qEquiv_symm hxy)⟩)
  have ha : P (Quot.mk QEquiv a) := qEquiv_refl a
  rw [h] at ha
  exact ha

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : QRaw) : QRaw :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

theorem addRaw_compat {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (addRaw a1 b1) (addRaw a2 b2) := by
  unfold QEquiv addRaw at *; simp only [Int.natCast_mul]; grind

theorem negRaw_compat {a1 a2 : QRaw} (ha : QEquiv a1 a2) :
    QEquiv (negRaw a1) (negRaw a2) := by
  unfold QEquiv negRaw at *; grind

theorem mulRaw_compat {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (mulRaw a1 b1) (mulRaw a2 b2) := by
  unfold QEquiv mulRaw at *; simp only [Int.natCast_mul]; grind

theorem invRaw_compat {a1 a2 : QRaw} (ha : QEquiv a1 a2) :
    QEquiv (invRaw a1) (invRaw a2) := by
  unfold QEquiv invRaw at *
  have hp1 := a1.den_pos; have hp2 := a2.den_pos
  have hd1 : (0 : Int) < a1.den := by omega
  have hd2 : (0 : Int) < a2.den := by omega
  split
  · next h1 =>
    have h2 : a2.num > 0 := by
      have : a1.num * ↑a2.den > 0 := Int.mul_pos h1 hd2
      rw [ha] at this
      exact Int.pos_of_mul_pos_left this (by omega)
    simp only [h2, ↓reduceDIte]
    have e1 : ((a1.num.toNat : Nat) : Int) = a1.num := by omega
    have e2 : ((a2.num.toNat : Nat) : Int) = a2.num := by omega
    grind
  · next h1 =>
    split
    · next h1' =>
      have h2n : ¬ (a2.num > 0) := by
        intro hc
        have : a2.num * ↑a1.den > 0 := Int.mul_pos hc hd1
        rw [← ha] at this
        have := Int.pos_of_mul_pos_left this (by omega)
        omega
      have h2' : a2.num < 0 := by
        have : (-a1.num) * ↑a2.den > 0 := Int.mul_pos (by omega) hd2
        rw [Int.neg_mul, ha, ← Int.neg_mul] at this
        have := Int.pos_of_mul_pos_left this (by omega)
        omega
      simp only [h2n, h2', ↓reduceDIte]
      have e1 : (((-a1.num).toNat : Nat) : Int) = -a1.num := by omega
      have e2 : (((-a2.num).toNat : Nat) : Int) = -a2.num := by omega
      grind
    · next h1' =>
      have hz1 : a1.num = 0 := by omega
      have hz2 : a2.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        have : a2.num = 0 ∨ (a1.den : Int) = 0 := Int.mul_eq_zero.mp ha.symm
        omega
      have h2n : ¬ (a2.num > 0) := by omega
      have h2n' : ¬ (a2.num < 0) := by omega
      simp only [h2n, h2n', ↓reduceDIte]

def add : Q → Q → Q :=
  quotLift₂ (fun a b => Quot.mk QEquiv (addRaw a b))
    (fun _ _ _ h => sound (addRaw_compat (qEquiv_refl _) h))
    (fun _ _ _ h => sound (addRaw_compat h (qEquiv_refl _)))

def neg : Q → Q :=
  Quot.lift (fun a => Quot.mk QEquiv (negRaw a))
    (fun _ _ h => sound (negRaw_compat h))

def mul : Q → Q → Q :=
  quotLift₂ (fun a b => Quot.mk QEquiv (mulRaw a b))
    (fun _ _ _ h => sound (mulRaw_compat (qEquiv_refl _) h))
    (fun _ _ _ h => sound (mulRaw_compat h (qEquiv_refl _)))

def inv : Q → Q :=
  Quot.lift (fun a => Quot.mk QEquiv (invRaw a))
    (fun _ _ h => sound (invRaw_compat h))

def sub (a b : Q) : Q := add a (neg b)
def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def leRaw (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem leRaw_compat {a1 a2 b1 b2 : QRaw} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    leRaw a1 b1 ↔ leRaw a2 b2 := by
  unfold QEquiv leRaw at *
  have p1 := a1.den_pos; have p2 := a2.den_pos; have p3 := b1.den_pos; have p4 := b2.den_pos
  have hd1 : (0 : Int) < a1.den := by omega
  have hd2 : (0 : Int) < a2.den := by omega
  have he1 : (0 : Int) < b1.den := by omega
  have he2 : (0 : Int) < b2.den := by omega
  constructor <;> intro h
  · have h1 : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) ≤ (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 he2))
    have h2 : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) ≤ (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
      have e1 : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by grind
      have e2 : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right h2 (Int.mul_pos hd1 he1)
  · have h1 : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) ≤ (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd1 he1))
    have h2 : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) ≤ (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) := by
      have e1 : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by grind
      have e2 : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right h2 (Int.mul_pos hd2 he2)

def le : Q → Q → Prop :=
  quotLift₂ leRaw
    (fun _ _ _ h => propext (leRaw_compat (qEquiv_refl _) h))
    (fun _ _ _ h => propext (leRaw_compat h (qEquiv_refl _)))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem add_comm (a b : Q) : a + b = b + a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (by unfold QEquiv addRaw; simp only [Int.natCast_mul]; grind)

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    sound (by unfold QEquiv addRaw; simp only [Int.natCast_mul]; grind)

theorem zero_add (a : Q) : 0 + a = a :=
  Quot.inductionOn a fun x => sound (by unfold QEquiv addRaw; simp only [Int.natCast_mul]; grind)

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 :=
  Quot.inductionOn a fun x => sound (by unfold QEquiv addRaw negRaw; simp only [Int.natCast_mul]; grind)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Q) : a * b = b * a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (by unfold QEquiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    sound (by unfold QEquiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem one_mul (a : Q) : 1 * a = a :=
  Quot.inductionOn a fun x => sound (by unfold QEquiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 :=
  Quot.inductionOn a fun x => sound (by unfold QEquiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    sound (by unfold QEquiv addRaw mulRaw; simp only [Int.natCast_mul]; grind)

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * inv a = 1 := by
  revert ha
  refine Quot.inductionOn a fun x hx => ?_
  have hnx : x.num ≠ 0 := by
    intro h0
    apply hx
    apply sound
    unfold QEquiv
    simp [h0]
  apply sound
  unfold QEquiv mulRaw invRaw
  simp only [Int.natCast_mul]
  split
  · next hp =>
    have e : ((x.num.toNat : Nat) : Int) = x.num := by omega
    grind
  · next hp =>
    have hn : x.num < 0 := by omega
    simp only [hn, ↓reduceDIte]
    have e : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
    grind

theorem neg_neg (a : Q) : -(-a) = a :=
  Quot.inductionOn a fun x => sound (by unfold QEquiv negRaw; grind)

theorem neg_add (a b : Q) : -(a + b) = -a + -b :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (by unfold QEquiv addRaw negRaw; simp only [Int.natCast_mul]; grind)

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (by unfold QEquiv mulRaw negRaw; simp only [Int.natCast_mul]; grind)

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : Q) = 0 :=
  sound (by unfold QEquiv negRaw; simp)

theorem le_refl (a : Q) : a ≤ a :=
  Quot.inductionOn a fun _ => Int.le_refl _

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  revert h1 h2
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y h1 h2 => sound ?_
  change leRaw x y at h1; change leRaw y x at h2
  unfold QEquiv leRaw at *
  omega

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  revert h1 h2
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z h1 h2 => ?_
  unfold leRaw at *
  have p1 := x.den_pos; have p2 := y.den_pos; have p3 := z.den_pos
  have hx : (0 : Int) < x.den := by omega
  have hy : (0 : Int) < y.den := by omega
  have hz : (0 : Int) < z.den := by omega
  have m1 : x.num * ↑y.den * ↑z.den ≤ y.num * ↑x.den * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have m2 : y.num * ↑z.den * ↑x.den ≤ z.num * ↑y.den * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have m3 : x.num * ↑z.den * ↑y.den ≤ z.num * ↑x.den * ↑y.den := by
    have e1 : x.num * ↑y.den * ↑z.den = x.num * ↑z.den * ↑y.den := by grind
    have e2 : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by grind
    have e3 : z.num * ↑y.den * ↑x.den = z.num * ↑x.den * ↑y.den := by grind
    omega
  exact Int.le_of_mul_le_mul_right m3 hy

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
    change leRaw x y ∨ leRaw y x; unfold leRaw; omega

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬ (b ≤ a) := by
  constructor
  · intro ⟨hle, hne⟩ hba
    exact hne (le_antisymm hle hba)
  · intro h
    cases le_total a b with
    | inl hle => exact ⟨hle, fun heq => h (heq ▸ le_refl a)⟩
    | inr hba => exact absurd hba h

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at *
  intro hca
  exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at *
  intro hca
  exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt h1.1 h2

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  revert h
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z h => ?_
  change leRaw (addRaw x z) (addRaw y z)
  unfold leRaw addRaw at *
  simp only [Int.natCast_mul]
  have pz := z.den_pos
  have hz : (0 : Int) < z.den := by omega
  have h1 : (x.num * ↑y.den) * (↑z.den * ↑z.den) ≤ (y.num * ↑x.den) * (↑z.den * ↑z.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hz hz))
  grind

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  calc a = a + 0 := (add_zero a).symm
    _ = a + (c + (-c)) := by rw [add_neg_cancel]
    _ = (a + c) + (-c) := by rw [← add_assoc]
    _ = (b + c) + (-c) := by rw [heq]
    _ = b + (c + (-c)) := by rw [add_assoc]
    _ = b + 0 := by rw [add_neg_cancel]
    _ = b := add_zero b

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  revert ha hb
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y ha hb => ?_
  change leRaw ⟨0, 1, by omega⟩ x at ha
  change leRaw ⟨0, 1, by omega⟩ y at hb
  change leRaw ⟨0, 1, by omega⟩ (mulRaw x y)
  simp only [leRaw, mulRaw, Int.natCast_mul] at *
  have hx : 0 ≤ x.num := by omega
  have hy : 0 ≤ y.num := by omega
  have : 0 ≤ x.num * y.num := Int.mul_nonneg hx hy
  omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h0 : a * b = 0 := heq.symm
  have : a = 0 := by
    calc a = a * 1 := (mul_one a).symm
      _ = a * (b * inv b) := by rw [mul_inv_cancel b hb.2.symm]
      _ = (a * b) * inv b := by rw [← mul_assoc]
      _ = 0 * inv b := by rw [h0]
      _ = 0 := zero_mul _
  exact ha.2 this.symm

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by
    have := add_le_add_right h (-a)
    rwa [add_neg_cancel] at this
  have h2 : 0 ≤ c * (b - a) := mul_nonneg hc h1
  have h3 := add_le_add_right h2 (c * a)
  rw [zero_add] at h3
  have eq1 : c * (b - a) + c * a = c * b := by
    rw [sub_eq_add_neg, left_distrib, mul_neg, add_assoc, add_comm (-(c * a)), add_neg_cancel, add_zero]
  rwa [eq1] at h3

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle ha.1
  rw [mul_inv_cancel a ha.2.symm, mul_zero] at h1
  have h01 : (0 : Q) < 1 := by
    refine ⟨by change leRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; simp [leRaw], fun h => ?_⟩
    have := exact h; unfold QEquiv at this; simp at this
  exact (lt_iff_not_le.mp h01) h1

noncomputable def abs (a : Q) : Q :=
  open Classical in if 0 ≤ a then a else -a

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  unfold abs; simp only [h, ↓reduceIte]

theorem abs_of_neg {a : Q} (h : ¬ (0 ≤ a)) : abs a = -a := by
  unfold abs; simp only [h, ↓reduceIte]

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  cases Classical.em (0 ≤ a) with
  | inl h => rw [abs_of_nonneg h]; exact h
  | inr h =>
    rw [abs_of_neg h]
    have hlt : a < 0 := lt_iff_not_le.mpr h
    have := add_le_add_right hlt.1 (-a)
    rwa [add_neg_cancel, zero_add] at this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  cases Classical.em (0 ≤ a) with
  | inl h => rw [abs_of_nonneg h]; exact le_refl a
  | inr h =>
    rw [abs_of_neg h]
    have hlt : a < 0 := lt_iff_not_le.mpr h
    have h0 : 0 ≤ -a := by
      have := add_le_add_right hlt.1 (-a)
      rwa [add_neg_cancel, zero_add] at this
    exact le_trans hlt.1 h0

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  cases Classical.em (0 ≤ a) with
  | inl h =>
    rw [abs_of_nonneg h]
    have h1 : -a ≤ 0 := by
      have := add_le_add_right h (-a)
      rwa [zero_add, add_neg_cancel] at this
    exact le_trans h1 h
  | inr h => rw [abs_of_neg h]; exact le_refl (-a)

theorem abs_le {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have h1 : -a ≤ b := le_trans (neg_le_abs_self a) h
    have h2 := add_le_add_right h1 (a + (-b))
    have e1 : -a + (a + -b) = -b := by rw [← add_assoc, add_comm (-a) a, add_neg_cancel, zero_add]
    have e2 : b + (a + -b) = a := by rw [add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
    rwa [e1, e2] at h2
  · intro ⟨h1, h2⟩
    cases Classical.em (0 ≤ a) with
    | inl ha => rw [abs_of_nonneg ha]; exact h2
    | inr ha =>
      rw [abs_of_neg ha]
      have h3 := add_le_add_right h1 (b + (-a))
      have e1 : -b + (b + -a) = -a := by rw [← add_assoc, add_comm (-b) b, add_neg_cancel, zero_add]
      have e2 : a + (b + -a) = b := by rw [add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
      rwa [e1, e2] at h3

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    have h1 : -abs a ≤ a := (abs_le.mp (le_refl (abs a))).1
    have h2 : -abs b ≤ b := (abs_le.mp (le_refl (abs b))).1
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le]
    have ⟨_, h2⟩ := abs_le.mp (le_refl (abs a))
    refine ⟨?_, neg_le_abs_self a⟩
    have := add_le_add_right h2 (-a + (-abs a))
    have e1 : a + (-a + -abs a) = -abs a := by rw [← add_assoc, add_neg_cancel, zero_add]
    have e2 : abs a + (-a + -abs a) = -a := by rw [add_comm (-a), ← add_assoc, add_neg_cancel, zero_add]
    rwa [e1, e2] at this
  · rw [abs_le]
    have ⟨h1, h2⟩ := abs_le.mp (le_refl (abs (-a)))
    refine ⟨?_, ?_⟩
    · have := add_le_add_right h2 (a + (-abs (-a)))
      have e1 : -a + (a + -abs (-a)) = -abs (-a) := by rw [← add_assoc, add_comm (-a) a, add_neg_cancel, zero_add]
      have e2 : abs (-a) + (a + -abs (-a)) = a := by rw [add_comm a, ← add_assoc, add_neg_cancel, zero_add]
      rwa [e1, e2] at this
    · have := add_le_add_right h1 (a + abs (-a))
      have e1 : -abs (-a) + (a + abs (-a)) = a := by rw [add_comm a, ← add_assoc, add_comm (-abs (-a)), add_neg_cancel, zero_add]
      have e2 : -a + (a + abs (-a)) = abs (-a) := by rw [← add_assoc, add_comm (-a) a, add_neg_cancel, zero_add]
      rwa [e1, e2] at this

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
  rw [← abs_neg (a - b), h]

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  cases Classical.em (0 ≤ a) with
  | inl ha =>
    cases Classical.em (0 ≤ b) with
    | inl hb =>
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
    | inr hb =>
      rw [abs_of_nonneg ha, abs_of_neg hb]
      have hb' : 0 ≤ -b := by
        have := add_le_add_right (lt_iff_not_le.mpr hb).1 (-b)
        rwa [add_neg_cancel, zero_add] at this
      have hab : a * b ≤ 0 := by
        have := mul_nonneg ha hb'
        rw [mul_neg] at this
        have := add_le_add_right this (a * b)
        rwa [zero_add, add_comm (-(a * b)), add_neg_cancel] at this
      cases Classical.em (0 ≤ a * b) with
      | inl h0 =>
        have hz : a * b = 0 := le_antisymm hab h0
        rw [abs_of_nonneg h0, mul_neg, hz, neg_zero]
      | inr h0 =>
        rw [abs_of_neg h0, mul_neg]
  | inr ha =>
    cases Classical.em (0 ≤ b) with
    | inl hb =>
      rw [abs_of_neg ha, abs_of_nonneg hb]
      have ha' : 0 ≤ -a := by
        have := add_le_add_right (lt_iff_not_le.mpr ha).1 (-a)
        rwa [add_neg_cancel, zero_add] at this
      have hab : a * b ≤ 0 := by
        have := mul_nonneg ha' hb
        rw [neg_mul] at this
        have := add_le_add_right this (a * b)
        rwa [zero_add, add_comm (-(a * b)), add_neg_cancel] at this
      cases Classical.em (0 ≤ a * b) with
      | inl h0 =>
        have hz : a * b = 0 := le_antisymm hab h0
        rw [abs_of_nonneg h0, neg_mul, hz, neg_zero]
      | inr h0 =>
        rw [abs_of_neg h0, neg_mul]
    | inr hb =>
      rw [abs_of_neg ha, abs_of_neg hb]
      have ha' : 0 ≤ -a := by
        have := add_le_add_right (lt_iff_not_le.mpr ha).1 (-a)
        rwa [add_neg_cancel, zero_add] at this
      have hb' : 0 ≤ -b := by
        have := add_le_add_right (lt_iff_not_le.mpr hb).1 (-b)
        rwa [add_neg_cancel, zero_add] at this
      have hnn : 0 ≤ a * b := by
        have := mul_nonneg ha' hb'
        rwa [neg_mul, mul_neg, neg_neg] at this
      rw [abs_of_nonneg hnn, neg_mul, mul_neg, neg_neg]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem two_pos : (0 : Q) < 2 := by
  refine ⟨by change leRaw ⟨0, 1, by omega⟩ ⟨2, 1, by omega⟩; simp [leRaw], fun h => ?_⟩
  have := exact h; unfold QEquiv at this; simp at this

theorem half_pos {ε : Q} (hε : 0 < ε) : 0 < ε / 2 :=
  mul_pos hε (inv_pos two_pos)

theorem half_add_half (a : Q) : a / 2 + a / 2 = a := by
  change a * inv 2 + a * inv 2 = a
  rw [← left_distrib]
  have h1 : (2 : Q) = 1 + 1 := sound (by unfold QEquiv addRaw; simp)
  have h2 : inv 2 + inv 2 = 2 * inv 2 := by rw [h1, right_distrib, one_mul]
  rw [h2, mul_inv_cancel 2 two_pos.2.symm, mul_one]

theorem archimedean (x : Q) : ∃ N : Nat, x < ofNat N := by
  refine Quot.inductionOn x fun a => ?_
  refine ⟨a.num.natAbs + 1, ?_⟩
  rw [lt_iff_not_le]
  intro hle
  change leRaw ⟨↑(a.num.natAbs + 1), 1, by omega⟩ a at hle
  simp only [leRaw] at hle
  have pa := a.den_pos
  have hd : (1 : Int) ≤ a.den := by omega
  have h1 : a.num ≤ (a.num.natAbs : Int) := Int.le_natAbs
  have h2 : (a.num.natAbs + 1 : Int) * 1 ≤ (a.num.natAbs + 1 : Int) * a.den :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  have h3 : ((a.num.natAbs + 1 : Nat) : Int) = (a.num.natAbs : Int) + 1 := by omega
  rw [h3] at hle
  omega

theorem inv_nat_pos (n : Nat) : (0 : Q) < mk 1 (n + 1) (by omega) := by
  refine ⟨by change leRaw ⟨0, 1, by omega⟩ ⟨1, n + 1, by omega⟩; simp [leRaw], fun h => ?_⟩
  have := exact h; unfold QEquiv at this; simp at this

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, mk 1 (n + 1) (by omega) < ε := by
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, ?_⟩
  have h1 : (0 : Q) < ofNat (N + 1) := by
    refine ⟨by change leRaw ⟨0, 1, by omega⟩ ⟨↑(N + 1), 1, by omega⟩; simp [leRaw]; omega, fun h => ?_⟩
    have := exact h; unfold QEquiv at this; simp at this; omega
  have hlt : inv ε < ofNat (N + 1) := by
    refine lt_trans hN ?_
    rw [lt_iff_not_le]; intro h
    change leRaw ⟨↑(N + 1), 1, by omega⟩ ⟨↑N, 1, by omega⟩ at h
    simp only [leRaw] at h; omega
  have hmul : inv (ofNat (N + 1)) < ε := by
    have hle : inv (ofNat (N + 1)) * inv ε ≤ inv (ofNat (N + 1)) * ofNat (N + 1) :=
      mul_le_mul_of_nonneg_left hlt.1 (inv_pos h1).1
    have heq : inv (ofNat (N + 1)) * ofNat (N + 1) = 1 := by
      rw [mul_comm, mul_inv_cancel _ h1.2.symm]
    rw [heq] at hle
    have h2 : inv (ofNat (N + 1)) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hle hε.1
      rw [mul_one] at this
      have e : ε * (inv (ofNat (N + 1)) * inv ε) = inv (ofNat (N + 1)) := by
        rw [mul_comm (inv (ofNat (N + 1))), ← mul_assoc, mul_inv_cancel _ hε.2.symm, one_mul]
      rwa [e] at this
    refine ⟨h2, fun heq' => hlt.2 ?_⟩
    calc inv ε = inv ε * 1 := (mul_one _).symm
      _ = inv ε * (ofNat (N + 1) * inv (ofNat (N + 1))) := by rw [mul_inv_cancel _ h1.2.symm]
      _ = inv ε * (ofNat (N + 1) * ε) := by rw [heq']
      _ = (inv ε * ε) * ofNat (N + 1) := by rw [mul_comm (ofNat (N + 1)) ε, ← mul_assoc]
      _ = 1 * ofNat (N + 1) := by rw [mul_comm (inv ε) ε, mul_inv_cancel _ hε.2.symm]
      _ = ofNat (N + 1) := one_mul _
  have hm : mk 1 (N + 1) (by omega) = inv (ofNat (N + 1)) := by
    apply sound; unfold QEquiv invRaw
    have hp : ((N + 1 : Nat) : Int) > 0 := by omega
    simp only [hp, ↓reduceDIte]
    simp
  rwa [hm]

end Q

/-! ### Section 2: Real Numbers `R` via Cauchy Sequences of `Q` -/

theorem Q.ofNat_zero : Q.ofNat 0 = 0 := rfl
theorem Q.ofNat_one : Q.ofNat 1 = 1 := rfl

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a
theorem Q.sub_zero (a : Q) : a - 0 = a := by rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
theorem Q.zero_sub (a : Q) : 0 - a = -a := by rw [Q.sub_eq_add_neg, Q.zero_add]
theorem Q.sub_add_cancel (a b : Q) : a - b + b = a := by
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero]
theorem Q.add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
theorem Q.sub_add_sub_cancel (a b c : Q) : (a - b) + (b - c) = a - c := by
  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
      ← Q.add_assoc (-b) b, Q.add_comm (-b) b, Q.add_neg_cancel, Q.zero_add]
theorem Q.add_sub_add_eq (a b c d : Q) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
      Q.add_assoc a b, Q.add_comm b (-c + -d), Q.add_assoc (-c) (-d) b,
      Q.add_comm (-d) b, ← Q.add_assoc a (-c)]
theorem Q.half_sub_quarter_quarter (δ : Q) : δ + (-((δ / 2) / 2) + -((δ / 2) / 2)) = δ / 2 := by
  rw [← Q.neg_add, Q.half_add_half]
  conv => lhs; arg 1; rw [← Q.half_add_half δ]
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
theorem Q.four_sub_cancel (a b c d : Q) : (a - b) + ((b - c) + (d - a)) = d - c := by
  rw [Q.add_comm (b - c) (d - a), ← Q.add_assoc (a - b) (d - a), Q.add_comm (a - b) (d - a),
      Q.sub_add_sub_cancel d a b, Q.sub_add_sub_cancel d b c]

structure CauchyQ where
  seq : Nat → Q
  isCauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

def REquiv (a b : CauchyQ) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem rEquiv_refl (a : CauchyQ) : REquiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem rEquiv_symm {a b : CauchyQ} (h : REquiv a b) : REquiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem rEquiv_trans {a b c : CauchyQ} (h1 : REquiv a b) (h2 : REquiv b c) : REquiv a c :=
  fun ε hε => by
    obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [← Q.sub_add_sub_cancel (a.seq n) (b.seq n) (c.seq n)]
    have hsum := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

abbrev R : Type := Quot REquiv

namespace R

theorem sound {a b : CauchyQ} (h : REquiv a b) : Quot.mk REquiv a = Quot.mk REquiv b :=
  Quot.sound h

theorem exact {a b : CauchyQ} (h : Quot.mk REquiv a = Quot.mk REquiv b) : REquiv a b := by
  let P : R → Prop := Quot.lift (fun x => REquiv a x)
    (fun _ _ hxy => propext ⟨fun hax => rEquiv_trans hax hxy, fun hay => rEquiv_trans hay (rEquiv_symm hxy)⟩)
  have ha : P (Quot.mk REquiv a) := rEquiv_refl a
  rw [h] at ha
  exact ha

def constRaw (q : Q) : CauchyQ :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩⟩

def ofQ (q : Q) : R := Quot.mk REquiv (constRaw q)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
instance : OfNat R n := ⟨ofNat n⟩

noncomputable def maxAbsQ (s : Nat → Q) : Nat → Q
  | 0 => Q.abs (s 0)
  | k + 1 => open Classical in if maxAbsQ s k ≤ Q.abs (s (k + 1)) then Q.abs (s (k + 1)) else maxAbsQ s k

theorem le_maxAbsQ (s : Nat → Q) : ∀ k n, n ≤ k → Q.abs (s n) ≤ maxAbsQ s k := by
  intro k
  induction k with
  | zero => intro n hn; have h0 : n = 0 := Nat.le_zero.mp hn; rw [h0]; exact Q.le_refl (Q.abs (s 0))
  | succ k ih =>
    intro n hn
    unfold maxAbsQ
    cases Classical.em (maxAbsQ s k ≤ Q.abs (s (k + 1))) with
    | inl hle =>
      simp only [hle, ↓reduceIte]
      cases Nat.lt_or_eq_of_le hn with
      | inl hlt => exact Q.le_trans (ih n (by omega)) hle
      | inr heq => subst heq; exact Q.le_refl _
    | inr hle =>
      simp only [hle, ↓reduceIte]
      cases Nat.lt_or_eq_of_le hn with
      | inl hlt => exact ih n (by omega)
      | inr heq => subst heq; exact (Q.lt_iff_not_le.mpr hle).1

theorem cauchy_bounded (a : CauchyQ) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  have h1 : (0 : Q) < 1 := by
    refine ⟨by change Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; simp [Q.leRaw], fun h => ?_⟩
    have := Q.exact h; unfold QEquiv at this; simp at this
  obtain ⟨N, hN⟩ := a.isCauchy 1 h1
  have hmax_nn : 0 ≤ maxAbsQ a.seq N := Q.le_trans (Q.abs_nonneg (a.seq 0)) (le_maxAbsQ a.seq N 0 (Nat.zero_le N))
  refine ⟨maxAbsQ a.seq N + 1, Q.lt_of_le_of_lt hmax_nn (by
    have := Q.add_lt_add_right h1 (maxAbsQ a.seq N)
    rwa [Q.zero_add, Q.add_comm] at this), fun n => ?_⟩
  cases Nat.le_total n N with
  | inl hle =>
    have h0 := le_maxAbsQ a.seq N n hle
    exact Q.le_trans (by
      have := Q.add_le_add_right h1.1 (Q.abs (a.seq n))
      rwa [Q.zero_add, Q.add_comm] at this) (Q.add_le_add_right h0 1)
  | inr hge =>
    rw [← Q.sub_add_cancel (a.seq n) (a.seq N)]
    have htri := Q.abs_add_le (a.seq n - a.seq N) (a.seq N)
    have hsum := Q.add_le_add (hN n N hge (Nat.le_refl N)).1 (le_maxAbsQ a.seq N N (Nat.le_refl N))
    rw [Q.add_comm 1 (maxAbsQ a.seq N)] at hsum
    exact Q.le_trans htri hsum

def addRaw (a b : CauchyQ) : CauchyQ :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    rw [Q.add_sub_add_eq]
    have hsum := Q.add_lt_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)) hsum⟩

def negRaw (a : CauchyQ) : CauchyQ :=
  ⟨fun n => -a.seq n, fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have eq1 : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [eq1, Q.abs_neg]
    exact hN m n hm hn⟩

theorem mul_diff_bound_aux {a1 a2 b1 b2 Ba Bb ε : Q} (hε : 0 < ε)
    (hBa : 0 < Ba) (hBb : 0 < Bb) (hba : Q.abs a1 ≤ Ba) (hbb : Q.abs b2 ≤ Bb)
    (ha : Q.abs (a1 - a2) < (ε / 2) * Q.inv Bb)
    (hb : Q.abs (b1 - b2) < (ε / 2) * Q.inv Ba) :
    Q.abs (a1 * b1 - a2 * b2) < ε := by
  have hεa : 0 < (ε / 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb)
  have hεb : 0 < (ε / 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa)
  have eq1 : a1 * b1 - a2 * b2 = a1 * (b1 - b2) + (a1 - a2) * b2 := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.right_distrib,
        Q.mul_neg, Q.neg_mul, Q.add_assoc, ← Q.add_assoc (-(a1 * b2)),
        Q.add_comm (-(a1 * b2)), Q.add_neg_cancel, Q.zero_add]
  rw [eq1]
  have htri := Q.abs_add_le (a1 * (b1 - b2)) ((a1 - a2) * b2)
  rw [Q.abs_mul, Q.abs_mul] at htri
  have t1 : Q.abs a1 * Q.abs (b1 - b2) < ε / 2 := by
    have p3 : Ba * ((ε / 2) * Q.inv Ba) = ε / 2 := by
      rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel Ba hBa.2.symm, Q.one_mul]
    rw [← p3]
    cases Classical.em (Q.abs a1 = 0) with
    | inl hz => rw [hz, Q.zero_mul, p3]; exact Q.half_pos hε
    | inr hnz =>
      have hpos : 0 < Q.abs a1 := ⟨Q.abs_nonneg _, fun h => hnz h.symm⟩
      have s1 : Q.abs a1 * Q.abs (b1 - b2) < Q.abs a1 * ((ε / 2) * Q.inv Ba) := by
        have hd : 0 < (ε / 2) * Q.inv Ba - Q.abs (b1 - b2) := by
          have := Q.add_lt_add_right hb (-Q.abs (b1 - b2)); rwa [Q.add_neg_cancel] at this
        have hm' := Q.mul_pos hpos hd
        have := Q.add_lt_add_right hm' (Q.abs a1 * Q.abs (b1 - b2))
        rw [Q.zero_add, ← Q.left_distrib, Q.sub_add_cancel] at this
        exact this
      have p2 : Q.abs a1 * ((ε / 2) * Q.inv Ba) ≤ Ba * ((ε / 2) * Q.inv Ba) := by
        rw [Q.mul_comm (Q.abs a1), Q.mul_comm Ba]; exact Q.mul_le_mul_of_nonneg_left hba hεb.1
      exact Q.lt_of_lt_of_le s1 p2
  have t2 : Q.abs (a1 - a2) * Q.abs b2 < ε / 2 := by
    have p3 : ((ε / 2) * Q.inv Bb) * Bb = ε / 2 := by
      rw [Q.mul_assoc, Q.mul_comm (Q.inv Bb), Q.mul_inv_cancel Bb hBb.2.symm, Q.mul_one]
    rw [← p3]
    cases Classical.em (Q.abs b2 = 0) with
    | inl hz => rw [hz, Q.mul_zero, p3]; exact Q.half_pos hε
    | inr hnz =>
      have hpos : 0 < Q.abs b2 := ⟨Q.abs_nonneg _, fun h => hnz h.symm⟩
      have s1 : Q.abs (a1 - a2) * Q.abs b2 < ((ε / 2) * Q.inv Bb) * Q.abs b2 := by
        have hd : 0 < (ε / 2) * Q.inv Bb - Q.abs (a1 - a2) := by
          have := Q.add_lt_add_right ha (-Q.abs (a1 - a2)); rwa [Q.add_neg_cancel] at this
        have hm' := Q.mul_pos hd hpos
        have := Q.add_lt_add_right hm' (Q.abs (a1 - a2) * Q.abs b2)
        rw [Q.zero_add, ← Q.right_distrib, Q.sub_add_cancel] at this
        exact this
      have p2 : ((ε / 2) * Q.inv Bb) * Q.abs b2 ≤ ((ε / 2) * Q.inv Bb) * Bb :=
        Q.mul_le_mul_of_nonneg_left hbb hεa.1
      exact Q.lt_of_lt_of_le s1 p2
  have hsum := Q.add_lt_add t1 t2
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt htri hsum

def mulRaw (a b : CauchyQ) : CauchyQ :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    obtain ⟨Ba, hBa, hba⟩ := cauchy_bounded a
    obtain ⟨Bb, hBb, hbb⟩ := cauchy_bounded b
    obtain ⟨N1, hN1⟩ := a.isCauchy ((ε / 2) * Q.inv Bb) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb))
    obtain ⟨N2, hN2⟩ := b.isCauchy ((ε / 2) * Q.inv Ba) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    exact mul_diff_bound_aux hε hBa hBb (hba m) (hbb n)
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))⟩

theorem addRaw_compat {a1 a2 b1 b2 : CauchyQ} (ha : REquiv a1 a2) (hb : REquiv b1 b2) :
    REquiv (addRaw a1 b1) (addRaw a2 b2) := fun ε hε => by
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only [addRaw]; rw [Q.add_sub_add_eq]
  have hsum := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)) hsum

theorem negRaw_compat {a1 a2 : CauchyQ} (ha : REquiv a1 a2) :
    REquiv (negRaw a1) (negRaw a2) := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only [negRaw]
  have eq1 : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  rw [eq1, Q.abs_neg]
  exact hN n hn

theorem mulRaw_compat {a1 a2 b1 b2 : CauchyQ} (ha : REquiv a1 a2) (hb : REquiv b1 b2) :
    REquiv (mulRaw a1 b1) (mulRaw a2 b2) := fun ε hε => by
  obtain ⟨Ba, hBa, hba⟩ := cauchy_bounded a1
  obtain ⟨Bb, hBb, hbb⟩ := cauchy_bounded b2
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) * Q.inv Bb) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb))
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) * Q.inv Ba) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only [mulRaw]
  exact mul_diff_bound_aux hε hBa hBb (hba n) (hbb n)
    (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))

def add : R → R → R :=
  quotLift₂ (fun a b => Quot.mk REquiv (addRaw a b))
    (fun _ _ _ h => sound (addRaw_compat (rEquiv_refl _) h))
    (fun _ _ _ h => sound (addRaw_compat h (rEquiv_refl _)))

def neg : R → R :=
  Quot.lift (fun a => Quot.mk REquiv (negRaw a))
    (fun _ _ h => sound (negRaw_compat h))

def mul : R → R → R :=
  quotLift₂ (fun a b => Quot.mk REquiv (mulRaw a b))
    (fun _ _ _ h => sound (mulRaw_compat (rEquiv_refl _) h))
    (fun _ _ _ h => sound (mulRaw_compat h (rEquiv_refl _)))

def sub (a b : R) : R := add a (neg b)

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩

theorem add_comm (a b : R) : a + b = b + a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [addRaw]; rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [addRaw]; rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem zero_add (a : R) : 0 + a = a :=
  Quot.inductionOn a fun x =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [addRaw, constRaw]; rw [Q.ofNat_zero, Q.zero_add, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 :=
  Quot.inductionOn a fun x =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [addRaw, negRaw, constRaw]; rw [Q.ofNat_zero, Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem mul_comm (a b : R) : a * b = b * a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [mulRaw]; rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [mulRaw]; rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem one_mul (a : R) : 1 * a = a :=
  Quot.inductionOn a fun x =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [mulRaw, constRaw]; rw [Q.ofNat_one, Q.one_mul, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : 0 * a = 0 :=
  Quot.inductionOn a fun x =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [mulRaw, constRaw]; rw [Q.ofNat_zero, Q.zero_mul, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem mul_zero (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [addRaw, mulRaw]; rw [Q.left_distrib, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_neg (a : R) : -(-a) = a :=
  Quot.inductionOn a fun x =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [negRaw]; rw [Q.neg_neg, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem neg_add (a b : R) : -(a + b) = -a + -b :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [addRaw, negRaw]; rw [Q.neg_add, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem neg_mul (a b : R) : (-a) * b = -(a * b) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    sound (fun ε hε => ⟨0, fun n _ => by dsimp only [mulRaw, negRaw]; rw [Q.neg_mul, Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : R) = 0 := by
  calc -(0 : R) = 0 + -(0 : R) := (zero_add _).symm
    _ = 0 := add_neg_cancel 0

theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a
theorem sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : R) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]
theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]
theorem add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
theorem sub_add_sub_cancel (a b c : R) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
      ← add_assoc (-b) b, add_comm (-b) b, add_neg_cancel, zero_add]

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := rfl
theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := rfl
theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := rfl
theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := rfl

/-! #### Order on `R` -/

def ltRaw (a b : CauchyQ) : Prop :=
  ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ b.seq n - a.seq n

theorem ltRaw_compat {a1 a2 b1 b2 : CauchyQ} (ha : REquiv a1 a2) (hb : REquiv b1 b2) :
    ltRaw a1 b1 ↔ ltRaw a2 b2 := by
  have fwd : ∀ x1 x2 y1 y2 : CauchyQ, REquiv x1 x2 → REquiv y1 y2 → ltRaw x1 y1 → ltRaw x2 y2 := by
    intro x1 x2 y1 y2 hx hy ⟨δ, hδ, N0, hN0⟩
    have hδ4 : 0 < (δ / 2) / 2 := Q.half_pos (Q.half_pos hδ)
    obtain ⟨N1, hN1⟩ := hx ((δ / 2) / 2) hδ4
    obtain ⟨N2, hN2⟩ := hy ((δ / 2) / 2) hδ4
    refine ⟨δ / 2, Q.half_pos hδ, max N0 (max N1 N2), fun n hn => ?_⟩
    have h1 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 : -((δ / 2) / 2) ≤ x1.seq n - x2.seq n :=
      (Q.abs_le.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))).1).1
    have h3 : -((δ / 2) / 2) ≤ y2.seq n - y1.seq n :=
      (Q.abs_le.mp (by rw [Q.abs_sub_comm]; exact (hN2 n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))).1)).1
    have hsum := Q.add_le_add h1 (Q.add_le_add h2 h3)
    rw [Q.half_sub_quarter_quarter, Q.four_sub_cancel] at hsum
    exact hsum
  exact ⟨fwd a1 a2 b1 b2 ha hb, fwd a2 a1 b2 b1 (rEquiv_symm ha) (rEquiv_symm hb)⟩

def lt : R → R → Prop :=
  quotLift₂ ltRaw
    (fun _ _ _ h => propext (ltRaw_compat (rEquiv_refl _) h))
    (fun _ _ _ h => propext (ltRaw_compat h (rEquiv_refl _)))

def le (a b : R) : Prop := ¬ lt b a

instance : LT R := ⟨lt⟩
instance : LE R := ⟨le⟩

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬ (b ≤ a) := by
  change lt a b ↔ ¬ (¬ lt a b)
  exact ⟨fun h hn => hn h, Classical.byContradiction⟩

theorem lt_irrefl (a : R) : ¬ (a < a) :=
  Quot.inductionOn a fun x ⟨δ, hδ, N, hN⟩ => by
    have h := hN N (Nat.le_refl N)
    rw [Q.sub_self] at h
    exact (Q.lt_iff_not_le.mp hδ) h

theorem le_refl (a : R) : a ≤ a := lt_irrefl a

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  revert h1 h2
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z h1 h2 => ?_
  obtain ⟨δ1, hδ1, N1, hN1⟩ := h1
  obtain ⟨δ2, hδ2, N2, hN2⟩ := h2
  refine ⟨δ1 + δ2, Q.add_lt_add hδ1 hδ2, max N1 N2, fun n hn => ?_⟩
  have hsum := Q.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.add_comm (y.seq n - x.seq n), Q.sub_add_sub_cancel] at hsum
  exact hsum

theorem lt_trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
  cases Classical.em (REquiv x y) with
  | inl heq => exact Or.inr (Or.inl (sound heq))
  | inr hne =>
    have hnot : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (x.seq n - y.seq n) < ε) := by
      apply Classical.byContradiction; intro h; apply hne; intro ε hε
      apply Classical.byContradiction; intro h2; apply h; refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction; intro h3; apply h2; refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction; intro h4; exact h3 ⟨n, hn, h4⟩
    obtain ⟨ε, hε, hfar⟩ := hnot
    have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := x.isCauchy ((ε / 2) / 2) hε4
    obtain ⟨N2, hN2⟩ := y.isCauchy ((ε / 2) / 2) hε4
    obtain ⟨m, hm, hmf⟩ := hfar (max N1 N2)
    have hge : ε ≤ Q.abs (x.seq m - y.seq m) := by
      cases Q.le_total ε (Q.abs (x.seq m - y.seq m)) with
      | inl h => exact h
      | inr h =>
        cases Classical.em (Q.abs (x.seq m - y.seq m) = ε) with
        | inl he => rw [he]; exact Q.le_refl _
        | inr hne' => exact absurd ⟨h, hne'⟩ hmf
    have hle_or : ε ≤ y.seq m - x.seq m ∨ ε ≤ x.seq m - y.seq m := by
      cases Classical.em (0 ≤ x.seq m - y.seq m) with
      | inl hnn => rw [Q.abs_of_nonneg hnn] at hge; exact Or.inr hge
      | inr hneg =>
        rw [Q.abs_of_neg hneg] at hge
        have eq1 : -(x.seq m - y.seq m) = y.seq m - x.seq m := by
          rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, Q.sub_eq_add_neg]
        rw [eq1] at hge; exact Or.inl hge
    cases hle_or with
    | inl hpos =>
      left
      refine ⟨ε / 2, Q.half_pos hε, max N1 N2, fun n hn => ?_⟩
      have hx := (Q.abs_le.mp (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)).1).1
      have hy := (Q.abs_le.mp (hN2 n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)).1).1
      have hsum := Q.add_le_add hpos (Q.add_le_add hx hy)
      rw [Q.half_sub_quarter_quarter, Q.four_sub_cancel] at hsum
      exact hsum
    | inr hpos =>
      right; right
      refine ⟨ε / 2, Q.half_pos hε, max N1 N2, fun n hn => ?_⟩
      have hx := (Q.abs_le.mp (hN1 n m (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_trans (Nat.le_max_left _ _) hm)).1).1
      have hy := (Q.abs_le.mp (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)).1).1
      have hsum := Q.add_le_add hpos (Q.add_le_add hy hx)
      rw [Q.half_sub_quarter_quarter, Q.four_sub_cancel] at hsum
      exact hsum

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd hlt h2
  · exact heq
  · exact absurd hgt h1

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact Or.inl (fun h => lt_irrefl a (lt_trans hlt h))
  · rw [heq]; exact Or.inl (le_refl b)
  · exact Or.inr (fun h => lt_irrefl a (lt_trans h hgt))

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := fun hba => lt_irrefl a (lt_trans h hba)
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun heq => lt_irrefl a (heq ▸ h)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact lt_trans hlt h2
  · rw [heq]; exact h2
  · exact absurd hgt h1

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases lt_trichotomy b c with hlt | heq | hgt
  · exact lt_trans h1 hlt
  · rw [← heq]; exact h1
  · exact absurd hgt h2

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  fun hca => h1 (lt_of_le_of_lt h2 hca)

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  revert h
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z h => ?_
  obtain ⟨δ, hδ, N, hN⟩ := h
  refine ⟨δ, hδ, N, fun n hn => ?_⟩
  dsimp only [addRaw]
  rw [Q.add_sub_add_eq, Q.sub_self, Q.add_zero]
  exact hN n hn

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c :=
  fun hlt => h (by
    have := add_lt_add_right hlt (-c)
    rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this)

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  revert ha hb
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y ha hb => ?_
  obtain ⟨δ1, hδ1, N1, hN1⟩ := ha
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hb
  refine ⟨δ1 * δ2, Q.mul_pos hδ1 hδ2, max N1 N2, fun n hn => ?_⟩
  have hx : δ1 ≤ x.seq n := by
    have := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn); dsimp only [constRaw] at this
    rwa [Q.ofNat_zero, Q.sub_zero] at this
  have hy : δ2 ≤ y.seq n := by
    have := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn); dsimp only [constRaw] at this
    rwa [Q.ofNat_zero, Q.sub_zero] at this
  dsimp only [mulRaw, constRaw]
  rw [Q.ofNat_zero, Q.sub_zero]
  have m1 : δ1 * δ2 ≤ δ1 * y.seq n := Q.mul_le_mul_of_nonneg_left hy hδ1.1
  have m2 : δ1 * y.seq n ≤ x.seq n * y.seq n := by
    rw [Q.mul_comm δ1, Q.mul_comm (x.seq n)]
    exact Q.mul_le_mul_of_nonneg_left hx (Q.le_trans hδ2.1 hy)
  exact Q.le_trans m1 m2

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases lt_trichotomy 0 a with ha' | ha' | ha'
  · rcases lt_trichotomy 0 b with hb' | hb' | hb'
    · exact le_of_lt (mul_pos ha' hb')
    · rw [← hb', mul_zero]; exact le_refl 0
    · exact absurd hb' hb
  · rw [← ha', zero_mul]; exact le_refl 0
  · exact absurd ha' ha

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have h3 := add_le_add_right (mul_nonneg hc h1) (c * a)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, add_assoc, add_comm (-(c * a)), add_neg_cancel, add_zero] at h3
  exact h3

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < b - a := by have := add_lt_add_right h (-a); rwa [add_neg_cancel] at this
  have h3 := add_lt_add_right (mul_pos hc h1) (c * a)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, add_assoc, add_comm (-(c * a)), add_neg_cancel, add_zero] at h3
  exact h3

theorem ofQ_lt_ofQ {p q : Q} : ofQ p < ofQ q ↔ p < q := by
  constructor
  · intro ⟨δ, hδ, N, hN⟩
    have h := hN N (Nat.le_refl N); dsimp only [constRaw] at h
    have hpos : 0 < q - p := Q.lt_of_lt_of_le hδ h
    have := Q.add_lt_add_right hpos p
    rwa [Q.zero_add, Q.sub_add_cancel] at this
  · intro h
    have hpos : 0 < q - p := by have := Q.add_lt_add_right h (-p); rwa [Q.add_neg_cancel] at this
    exact ⟨q - p, hpos, 0, fun _ _ => Q.le_refl _⟩

theorem ofQ_le_ofQ {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    cases Q.le_total p q with
    | inl hle => exact hle
    | inr hge =>
      cases Classical.em (p = q) with
      | inl heq => rw [heq]; exact Q.le_refl _
      | inr hne => exact absurd (ofQ_lt_ofQ.mpr ⟨hge, fun h' => hne h'.symm⟩) h
  · intro h hlt; exact (Q.lt_iff_not_le.mp (ofQ_lt_ofQ.mp hlt)) h

theorem zero_lt_one : (0 : R) < 1 := ofQ_lt_ofQ.mpr (by
  refine ⟨by change Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; simp [Q.leRaw], fun h => ?_⟩
  have := Q.exact h; unfold QEquiv at this; simp at this)

theorem zero_lt_two : (0 : R) < 2 := ofQ_lt_ofQ.mpr Q.two_pos

/-! #### Multiplicative Inverse on `R` -/

theorem exists_inv_of_ne_zero (a : R) (ha : a ≠ 0) : ∃ b : R, a * b = 1 := by
  revert ha
  refine Quot.inductionOn a fun x hx => ?_
  have hsep : ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (x.seq n) := by
    rcases lt_trichotomy (Quot.mk REquiv x) 0 with hlt | heq | hgt
    · obtain ⟨δ, hδ, N, hN⟩ := hlt
      refine ⟨δ, hδ, N, fun n hn => ?_⟩
      have h := hN n hn; dsimp only [constRaw] at h
      rw [Q.ofNat_zero, Q.zero_sub] at h
      exact Q.le_trans h (Q.neg_le_abs_self (x.seq n))
    · exact absurd heq hx
    · obtain ⟨δ, hδ, N, hN⟩ := hgt
      refine ⟨δ, hδ, N, fun n hn => ?_⟩
      have h := hN n hn; dsimp only [constRaw] at h
      rw [Q.ofNat_zero, Q.sub_zero] at h
      exact Q.le_trans h (Q.le_abs_self (x.seq n))
  obtain ⟨δ, hδ, N0, hN0⟩ := hsep
  let yseq : Nat → Q := fun n => if n < N0 then 0 else Q.inv (x.seq n)
  have hyc : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (yseq m - yseq n) < ε := by
    intro ε hε
    have hδ2 : 0 < δ * δ := Q.mul_pos hδ hδ
    obtain ⟨N1, hN1⟩ := x.isCauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2)
    refine ⟨max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : ¬ (m < N0) := by omega
    have hn0 : ¬ (n < N0) := by omega
    have hm0' := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn0' := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm1 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_right _ _) hn
    dsimp only [yseq]; simp only [hm0, hn0, ↓reduceIte]
    have hxm : x.seq m ≠ 0 := fun h0 => by
      have := hN0 m hm0'; rw [h0, Q.abs_zero] at this; exact (Q.lt_iff_not_le.mp hδ) this
    have hxn : x.seq n ≠ 0 := fun h0 => by
      have := hN0 n hn0'; rw [h0, Q.abs_zero] at this; exact (Q.lt_iff_not_le.mp hδ) this
    have eq1 : Q.inv (x.seq m) - Q.inv (x.seq n) = (x.seq n - x.seq m) * (Q.inv (x.seq m) * Q.inv (x.seq n)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
      have t1 : x.seq n * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq m) := by
        rw [Q.mul_comm (Q.inv (x.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel _ hxn, Q.one_mul]
      have t2 : x.seq m * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel _ hxm, Q.one_mul]
      rw [t1, t2]
    rw [eq1, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
    have hinv_le : ∀ q : Q, δ ≤ Q.abs q → Q.abs (Q.inv q) ≤ Q.inv δ := by
      intro q hq
      have hqpos : 0 < Q.abs q := Q.lt_of_lt_of_le hδ hq
      have hqnz : q ≠ 0 := fun h0 => by rw [h0, Q.abs_zero] at hqpos; exact hqpos.2 rfl
      have hprod : Q.abs q * Q.abs (Q.inv q) = 1 := by
        rw [← Q.abs_mul, Q.mul_inv_cancel q hqnz, Q.abs_of_nonneg (by
          change Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; simp [Q.leRaw])]
      have h1 : δ * Q.abs (Q.inv q) ≤ Q.abs q * Q.abs (Q.inv q) := by
        rw [Q.mul_comm δ, Q.mul_comm (Q.abs q)]; exact Q.mul_le_mul_of_nonneg_left hq (Q.abs_nonneg _)
      rw [hprod] at h1
      have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.inv_pos hδ).1
      rwa [Q.mul_one, ← Q.mul_assoc, Q.mul_comm (Q.inv δ), Q.mul_inv_cancel δ hδ.2.symm, Q.one_mul] at h2
    have h1 := hinv_le (x.seq m) (hN0 m hm0')
    have h2 := hinv_le (x.seq n) (hN0 n hn0')
    have h12 : Q.abs (Q.inv (x.seq m)) * Q.abs (Q.inv (x.seq n)) ≤ Q.inv δ * Q.inv δ := by
      have p1 := Q.mul_le_mul_of_nonneg_left h2 (Q.abs_nonneg (Q.inv (x.seq m)))
      have p2 : Q.abs (Q.inv (x.seq m)) * Q.inv δ ≤ Q.inv δ * Q.inv δ := by
        rw [Q.mul_comm (Q.abs (Q.inv (x.seq m))) (Q.inv δ)]; exact Q.mul_le_mul_of_nonneg_left h1 (Q.inv_pos hδ).1
      exact Q.le_trans p1 p2
    have h3 : Q.abs (x.seq m - x.seq n) * (Q.abs (Q.inv (x.seq m)) * Q.abs (Q.inv (x.seq n))) ≤
        Q.abs (x.seq m - x.seq n) * (Q.inv δ * Q.inv δ) :=
      Q.mul_le_mul_of_nonneg_left h12 (Q.abs_nonneg _)
    have h4 : Q.abs (x.seq m - x.seq n) * (Q.inv δ * Q.inv δ) < (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
      have hd : 0 < ε * (δ * δ) - Q.abs (x.seq m - x.seq n) := by
        have := Q.add_lt_add_right (hN1 m n hm1 hn1) (-Q.abs (x.seq m - x.seq n))
        rwa [Q.add_neg_cancel] at this
      have hm' := Q.mul_pos hd (Q.mul_pos (Q.inv_pos hδ) (Q.inv_pos hδ))
      have := Q.add_lt_add_right hm' (Q.abs (x.seq m - x.seq n) * (Q.inv δ * Q.inv δ))
      rw [Q.zero_add] at this
      have eqr : (ε * (δ * δ) - Q.abs (x.seq m - x.seq n)) * (Q.inv δ * Q.inv δ) +
          Q.abs (x.seq m - x.seq n) * (Q.inv δ * Q.inv δ) = (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
        rw [← Q.right_distrib, Q.sub_add_cancel]
      rwa [eqr] at this
    have h5 : (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) = ε := by
      rw [Q.mul_assoc, Q.mul_assoc δ, ← Q.mul_assoc δ (Q.inv δ), Q.mul_inv_cancel δ hδ.2.symm,
          Q.one_mul, Q.mul_inv_cancel δ hδ.2.symm, Q.mul_one]
    rw [h5] at h4
    exact Q.lt_of_le_of_lt h3 h4
  refine ⟨Quot.mk REquiv ⟨yseq, hyc⟩, sound fun ε hε => ⟨N0, fun n hn => ?_⟩⟩
  dsimp only [mulRaw, constRaw, yseq]
  have hn' : ¬ (n < N0) := by omega
  simp only [hn', ↓reduceIte]
  have hxn : x.seq n ≠ 0 := fun h0 => by
    have := hN0 n hn; rw [h0, Q.abs_zero] at this; exact (Q.lt_iff_not_le.mp hδ) this
  rw [Q.ofNat_one, Q.mul_inv_cancel _ hxn, Q.sub_self, Q.abs_zero]
  exact hε

noncomputable def inv (a : R) : R :=
  open Classical in if h : a = 0 then 0 else Classical.choose (exists_inv_of_ne_zero a h)

noncomputable def div (a b : R) : R := a * inv b
noncomputable instance : Div R := ⟨div⟩

theorem mul_inv_cancel (a : R) (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv; simp only [ha, ↓reduceDIte]; exact Classical.choose_spec (exists_inv_of_ne_zero a ha)

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [mul_inv_cancel a (ne_of_lt ha).symm, mul_zero] at h1
  exact (lt_iff_not_le.mp zero_lt_one) h1

theorem half_pos {ε : R} (hε : 0 < ε) : 0 < ε / 2 := mul_pos hε (inv_pos zero_lt_two)

theorem half_add_half (a : R) : a / 2 + a / 2 = a := by
  change a * inv 2 + a * inv 2 = a
  rw [← left_distrib]
  have h1 : (2 : R) = 1 + 1 := rfl
  have h2 : inv 2 + inv 2 = 2 * inv 2 := by rw [h1, right_distrib, one_mul]
  rw [h2, mul_inv_cancel 2 (ne_of_lt zero_lt_two).symm, mul_one]

noncomputable def abs (a : R) : R :=
  open Classical in if 0 ≤ a then a else -a

theorem abs_of_nonneg {a : R} (h : 0 ≤ a) : abs a = a := by unfold abs; simp only [h, ↓reduceIte]
theorem abs_of_neg {a : R} (h : ¬ (0 ≤ a)) : abs a = -a := by unfold abs; simp only [h, ↓reduceIte]

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  cases Classical.em (0 ≤ a) with
  | inl h => rw [abs_of_nonneg h]; exact h
  | inr h =>
    rw [abs_of_neg h]
    have := add_le_add_right (le_of_lt (lt_iff_not_le.mpr h)) (-a)
    rwa [add_neg_cancel, zero_add] at this

theorem le_abs_self (a : R) : a ≤ abs a := by
  cases Classical.em (0 ≤ a) with
  | inl h => rw [abs_of_nonneg h]; exact le_refl a
  | inr h =>
    rw [abs_of_neg h]
    have hlt := lt_iff_not_le.mpr h
    have h0 : 0 ≤ -a := by have := add_le_add_right (le_of_lt hlt) (-a); rwa [add_neg_cancel, zero_add] at this
    exact le_trans (le_of_lt hlt) h0

theorem neg_le_abs_self (a : R) : -a ≤ abs a := by
  cases Classical.em (0 ≤ a) with
  | inl h =>
    rw [abs_of_nonneg h]
    have h1 : -a ≤ 0 := by have := add_le_add_right h (-a); rwa [zero_add, add_neg_cancel] at this
    exact le_trans h1 h
  | inr h => rw [abs_of_neg h]; exact le_refl (-a)

theorem abs_le {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have h1 : -a ≤ b := le_trans (neg_le_abs_self a) h
    have h2 := add_le_add_right h1 (a + (-b))
    have e1 : -a + (a + -b) = -b := by rw [← add_assoc, add_comm (-a) a, add_neg_cancel, zero_add]
    have e2 : b + (a + -b) = a := by rw [add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
    rwa [e1, e2] at h2
  · intro ⟨h1, h2⟩
    cases Classical.em (0 ≤ a) with
    | inl ha => rw [abs_of_nonneg ha]; exact h2
    | inr ha =>
      rw [abs_of_neg ha]
      have h3 := add_le_add_right h1 (b + (-a))
      have e1 : -b + (b + -a) = -a := by rw [← add_assoc, add_comm (-b) b, add_neg_cancel, zero_add]
      have e2 : a + (b + -a) = b := by rw [add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
      rwa [e1, e2] at h3

theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  constructor
  · rw [neg_add]; exact add_le_add (abs_le.mp (le_refl (abs a))).1 (abs_le.mp (le_refl (abs b))).1
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_neg (a : R) : abs (-a) = abs a := by
  cases Classical.em (0 ≤ a) with
  | inl ha =>
    rw [abs_of_nonneg ha]
    cases Classical.em (0 ≤ -a) with
    | inl hna =>
      have h1 : a ≤ 0 := by have := add_le_add_right hna a; rwa [zero_add, add_comm (-a), add_neg_cancel] at this
      have hz : a = 0 := le_antisymm h1 ha
      rw [hz, neg_zero, abs_of_nonneg (le_refl 0)]
    | inr hna => rw [abs_of_neg hna, neg_neg]
  | inr ha =>
    rw [abs_of_neg ha]
    have hna : 0 ≤ -a := by have := add_le_add_right (le_of_lt (lt_iff_not_le.mpr ha)) (-a); rwa [add_neg_cancel, zero_add] at this
    rw [abs_of_nonneg hna]

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
  rw [← abs_neg (a - b), h]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_eq_zero {a : R} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have ⟨h1, h2⟩ := abs_le.mp (le_refl (abs a))
    rw [h, neg_zero] at h1
    rw [h] at h2
    exact le_antisymm h2 h1
  · intro h; rw [h, abs_zero]

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  cases Classical.em (0 ≤ a) with
  | inl ha =>
    cases Classical.em (0 ≤ b) with
    | inl hb => rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
    | inr hb =>
      rw [abs_of_nonneg ha, abs_of_neg hb]
      have hb' : 0 ≤ -b := by have := add_le_add_right (le_of_lt (lt_iff_not_le.mpr hb)) (-b); rwa [add_neg_cancel, zero_add] at this
      have hab : a * b ≤ 0 := by
        have := mul_nonneg ha hb'; rw [mul_neg] at this
        have := add_le_add_right this (a * b); rwa [zero_add, add_comm (-(a * b)), add_neg_cancel] at this
      cases Classical.em (0 ≤ a * b) with
      | inl h0 => have hz := le_antisymm hab h0; rw [abs_of_nonneg h0, mul_neg, hz, neg_zero]
      | inr h0 => rw [abs_of_neg h0, mul_neg]
  | inr ha =>
    cases Classical.em (0 ≤ b) with
    | inl hb =>
      rw [abs_of_neg ha, abs_of_nonneg hb]
      have ha' : 0 ≤ -a := by have := add_le_add_right (le_of_lt (lt_iff_not_le.mpr ha)) (-a); rwa [add_neg_cancel, zero_add] at this
      have hab : a * b ≤ 0 := by
        have := mul_nonneg ha' hb; rw [neg_mul] at this
        have := add_le_add_right this (a * b); rwa [zero_add, add_comm (-(a * b)), add_neg_cancel] at this
      cases Classical.em (0 ≤ a * b) with
      | inl h0 => have hz := le_antisymm hab h0; rw [abs_of_nonneg h0, neg_mul, hz, neg_zero]
      | inr h0 => rw [abs_of_neg h0, neg_mul]
    | inr hb =>
      rw [abs_of_neg ha, abs_of_neg hb]
      have ha' : 0 ≤ -a := by have := add_le_add_right (le_of_lt (lt_iff_not_le.mpr ha)) (-a); rwa [add_neg_cancel, zero_add] at this
      have hb' : 0 ≤ -b := by have := add_le_add_right (le_of_lt (lt_iff_not_le.mpr hb)) (-b); rwa [add_neg_cancel, zero_add] at this
      have hnn : 0 ≤ a * b := by have := mul_nonneg ha' hb'; rwa [neg_mul, mul_neg, neg_neg] at this
      rw [abs_of_nonneg hnn, neg_mul, mul_neg, neg_neg]

/-! #### Archimedean Property, Rational Approximation, Completeness, and `sqrt` -/

theorem abs_sub_le_of_eventually {a : CauchyQ} {q ε : Q} {N : Nat}
    (hN : ∀ k, N ≤ k → Q.abs (a.seq k - q) ≤ ε) :
    abs (Quot.mk REquiv a - ofQ q) ≤ ofQ ε := by
  rw [abs_le]
  constructor
  · intro hlt
    obtain ⟨δ, hδ, M, hM⟩ := hlt
    let k := max N M
    have hk := hM k (Nat.le_max_right _ _)
    dsimp only [addRaw, negRaw, constRaw] at hk
    have hstep := (Q.abs_le.mp (hN k (Nat.le_max_left _ _))).1
    have hadd := Q.add_le_add hstep hk
    have eq3 : (a.seq k - q) + (-ε - (a.seq k + -q)) = -ε := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_comm (-ε), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rw [eq3] at hadd
    have hδ0 : δ ≤ 0 := by
      have := Q.add_le_add_right hadd ε
      rw [Q.add_comm (-ε) δ, Q.add_assoc, Q.add_comm (-ε) ε, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    exact (Q.lt_iff_not_le.mp hδ) hδ0
  · intro hlt
    obtain ⟨δ, hδ, M, hM⟩ := hlt
    let k := max N M
    have hk := hM k (Nat.le_max_right _ _)
    dsimp only [addRaw, negRaw, constRaw] at hk
    have hstep := (Q.abs_le.mp (hN k (Nat.le_max_left _ _))).2
    have hadd := Q.add_le_add hstep hk
    have eq3 : ε + ((a.seq k + -q) - ε) = a.seq k - q := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_comm ε, Q.add_assoc,
          Q.add_comm (-ε) ε, Q.add_neg_cancel, Q.add_zero]
    rw [eq3] at hadd
    have hδ0 : δ ≤ 0 := by
      have := Q.add_le_add_right hadd (-(a.seq k - q))
      rw [Q.add_comm (a.seq k - q) δ, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    exact (Q.lt_iff_not_le.mp hδ) hδ0

theorem exists_ofQ_near (x : R) {ε : Q} (hε : 0 < ε) : ∃ q : Q, abs (x - ofQ q) < ofQ ε := by
  refine Quot.inductionOn x fun a => ?_
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) (Q.half_pos hε)
  refine ⟨a.seq N, ?_⟩
  have h1 := abs_sub_le_of_eventually (a := a) (q := a.seq N) (ε := ε / 2) (N := N)
    (fun k hk => (hN k N hk (Nat.le_refl N)).1)
  have hlt : ofQ (ε / 2) < ofQ ε := ofQ_lt_ofQ.mpr (by
    have := Q.add_lt_add_right (Q.half_pos hε) (ε / 2); rwa [Q.zero_add, Q.half_add_half] at this)
  exact lt_of_le_of_lt h1 hlt

theorem exists_ofQ_pos_lt {ε : R} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ ofQ q < ε := by
  revert hε
  refine Quot.inductionOn ε fun x hx => ?_
  obtain ⟨δ, hδ, N, hN⟩ := hx
  refine ⟨δ / 2, Q.half_pos hδ, δ / 2, Q.half_pos hδ, N, fun n hn => ?_⟩
  have h := hN n hn; dsimp only [constRaw] at h
  rw [Q.ofNat_zero, Q.sub_zero] at h
  have := Q.add_le_add_right h (-(δ / 2))
  have eq1 : δ + -(δ / 2) = δ / 2 := by
    conv => lhs; arg 1; rw [← Q.half_add_half δ]
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  rwa [eq1, ← Q.sub_eq_add_neg] at this

theorem archimedean (x : R) : ∃ N : Nat, x < ofNat N := by
  have h1 : (0 : Q) < 1 := ofQ_lt_ofQ.mp zero_lt_one
  obtain ⟨q, hq⟩ := exists_ofQ_near x h1
  obtain ⟨N, hN⟩ := Q.archimedean (q + 1)
  refine ⟨N, ?_⟩
  have hx : x < ofQ q + 1 := by
    have h2 : x - ofQ q < 1 := lt_of_le_of_lt (le_abs_self _) hq
    have := add_lt_add_right h2 (ofQ q)
    rwa [sub_add_cancel, add_comm 1] at this
  exact lt_trans hx (ofQ_lt_ofQ.mpr hN)

def TendsToR (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (f n - L) < ε

theorem tendsToR_unique {f : Nat → R} {L1 L2 : R} (h1 : TendsToR f L1) (h2 : TendsToR f L2) : L1 = L2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < abs (L1 - L2) := by
    refine lt_iff_not_le.mpr fun hle => hne ?_
    have h0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    calc L1 = (L1 - L2) + L2 := (sub_add_cancel _ _).symm
      _ = 0 + L2 := by rw [h0]
      _ = L2 := zero_add _
  obtain ⟨N1, hN1⟩ := h1 (abs (L1 - L2) / 2) (half_pos hpos)
  obtain ⟨N2, hN2⟩ := h2 (abs (L1 - L2) / 2) (half_pos hpos)
  let n := max N1 N2
  have htri : abs (L1 - L2) ≤ abs (f n - L1) + abs (f n - L2) := by
    rw [← sub_add_sub_cancel L1 (f n) L2, abs_sub_comm (f n) L1]; exact abs_add_le _ _
  have hsum := add_lt_add (hN1 n (Nat.le_max_left _ _)) (hN2 n (Nat.le_max_right _ _))
  rw [half_add_half] at hsum
  exact lt_irrefl _ (lt_of_le_of_lt htri hsum)

theorem cauchy_converges (f : Nat → R)
    (hf : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) < ε) :
    ∃ L : R, TendsToR f L := by
  let qseq : Nat → Q := fun n => Classical.choose (exists_ofQ_near (f n) (Q.inv_nat_pos n))
  have hq : ∀ n : Nat, abs (f n - ofQ (qseq n)) < ofQ (Q.mk 1 (n + 1) (by omega)) :=
    fun n => Classical.choose_spec (exists_ofQ_near (f n) (Q.inv_nat_pos n))
  have hqc : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (qseq m - qseq n) < ε := by
    intro ε hε
    have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hf (ofQ (ε / 2)) (ofQ_lt_ofQ.mpr (Q.half_pos hε))
    obtain ⟨N2, hN2⟩ := Q.exists_inv_nat_lt hε4
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv_le : ∀ k, N2 ≤ k → Q.mk 1 (k + 1) (by omega) ≤ Q.mk 1 (N2 + 1) (by omega) := by
      intro k hk; change Q.leRaw _ _; simp only [Q.leRaw]; omega
    have eq1 : ofQ (qseq m - qseq n) = (ofQ (qseq m) - f m) + ((f m - f n) + (f n - ofQ (qseq n))) := by
      rw [ofQ_sub, sub_add_sub_cancel (f m) (f n) (ofQ (qseq n)),
          sub_add_sub_cancel (ofQ (qseq m)) (f m) (ofQ (qseq n))]
    have habs_ofQ : ∀ p : Q, abs (ofQ p) = ofQ (Q.abs p) := by
      intro p
      cases Classical.em (0 ≤ p) with
      | inl hp => rw [Q.abs_of_nonneg hp, abs_of_nonneg (ofQ_le_ofQ.mpr hp)]
      | inr hp =>
        have hnr : ¬ (0 ≤ ofQ p) := fun h => hp (ofQ_le_ofQ.mp h)
        rw [Q.abs_of_neg hp, abs_of_neg hnr, ofQ_neg]
    rw [← ofQ_lt_ofQ, ← habs_ofQ, eq1]
    have t1 : abs (ofQ (qseq m) - f m) < ofQ ((ε / 2) / 2) := by
      rw [abs_sub_comm]; exact lt_trans (hq m) (ofQ_lt_ofQ.mpr (Q.lt_of_le_of_lt (hinv_le m hm2) hN2))
    have t2 : abs (f m - f n) < ofQ (ε / 2) := hN1 m n hm1 hn1
    have t3 : abs (f n - ofQ (qseq n)) < ofQ ((ε / 2) / 2) :=
      lt_trans (hq n) (ofQ_lt_ofQ.mpr (Q.lt_of_le_of_lt (hinv_le n hn2) hN2))
    have htri : abs (ofQ (qseq m) - f m + (f m - f n + (f n - ofQ (qseq n)))) ≤
        abs (ofQ (qseq m) - f m) + (abs (f m - f n) + abs (f n - ofQ (qseq n))) :=
      le_trans (abs_add_le _ _) (add_le_add (le_refl _) (abs_add_le _ _))
    have hsum := add_lt_add t1 (add_lt_add t2 t3)
    have eqε : ofQ ((ε / 2) / 2) + (ofQ (ε / 2) + ofQ ((ε / 2) / 2)) = ofQ ε := by
      rw [← ofQ_add, ← ofQ_add, Q.add_comm (ε / 2), ← Q.add_assoc, Q.half_add_half, Q.half_add_half]
    rw [eqε] at hsum
    exact lt_of_le_of_lt htri hsum
  let L : R := Quot.mk REquiv ⟨qseq, hqc⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδlt⟩ := exists_ofQ_pos_lt hε
  obtain ⟨N1, hN1⟩ := hqc (δ / 2) (Q.half_pos hδ)
  obtain ⟨N2, hN2⟩ := Q.exists_inv_nat_lt (Q.half_pos hδ)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
  have hinv_le : Q.mk 1 (n + 1) (by omega) ≤ Q.mk 1 (N2 + 1) (by omega) := by
    change Q.leRaw _ _; simp only [Q.leRaw]; omega
  have htail : abs (ofQ (qseq n) - L) ≤ ofQ (δ / 2) := by
    rw [abs_sub_comm]
    exact abs_sub_le_of_eventually (a := ⟨qseq, hqc⟩) (q := qseq n) (ε := δ / 2) (N := N1)
      (fun k hk => (hN1 k n hk hn1).1)
  rw [← sub_add_sub_cancel (f n) (ofQ (qseq n)) L]
  have t1 : abs (f n - ofQ (qseq n)) < ofQ (δ / 2) :=
    lt_trans (hq n) (ofQ_lt_ofQ.mpr (Q.lt_of_le_of_lt hinv_le hN2))
  have hsum : abs (f n - ofQ (qseq n)) + abs (ofQ (qseq n) - L) < ofQ δ := by
    have h1 := add_lt_add_right t1 (ofQ (δ / 2))
    have h2 : abs (f n - ofQ (qseq n)) + abs (ofQ (qseq n) - L) ≤ abs (f n - ofQ (qseq n)) + ofQ (δ / 2) := by
      rw [add_comm, add_comm (abs (f n - ofQ (qseq n)))]; exact add_le_add_right htail _
    have h3 : ofQ (δ / 2) + ofQ (δ / 2) = ofQ δ := by rw [← ofQ_add, Q.half_add_half]
    rw [h3] at h1
    exact lt_of_le_of_lt h2 h1
  exact lt_trans (lt_of_le_of_lt (abs_add_le _ _) hsum) hδlt

noncomputable def iterateChoose (f : Nat → R) (ε : R)
    (hstep : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ ε ≤ f k - f N) : Nat → Nat
  | 0 => 0
  | k + 1 => Classical.choose (hstep (iterateChoose f ε hstep k))

theorem ofNat_succ (k : Nat) : ofNat (k + 1) = ofNat k + 1 := by
  apply sound; intro η hη; refine ⟨0, fun _ _ => ?_⟩
  dsimp only [addRaw, constRaw]
  have eqq : Q.ofNat (k + 1) = Q.ofNat k + Q.ofNat 1 :=
    Q.sound (by unfold QEquiv Q.addRaw; simp)
  rw [eqq, Q.sub_self, Q.abs_zero]; exact hη

theorem monotone_bdd_converges (f : Nat → R) (hmono : ∀ n, f n ≤ f (n + 1)) (B : R) (hbdd : ∀ n, f n ≤ B) :
    ∃ L : R, TendsToR f L ∧ (∀ n, f n ≤ L) ∧ L ≤ B := by
  have hmono_le : ∀ m n, m ≤ n → f m ≤ f n := by
    intro m n hmn; induction hmn with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (hmono _)
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) < ε := by
    intro ε hε
    apply Classical.byContradiction; intro hnot
    have hstep : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ ε ≤ f k - f N := by
      intro N
      apply Classical.byContradiction; intro hno; apply hnot
      refine ⟨N, fun m n hm hn => ?_⟩
      have hfm : f m - f N < ε := lt_iff_not_le.mpr fun hge => hno ⟨m, hm, hge⟩
      have hfn : f n - f N < ε := lt_iff_not_le.mpr fun hge => hno ⟨n, hn, hge⟩
      cases Nat.le_total m n with
      | inl hmn =>
        rw [abs_sub_comm, abs_of_nonneg (by have := add_le_add_right (hmono_le m n hmn) (-f m); rwa [add_neg_cancel] at this)]
        have hneg : -f m ≤ -f N := by
          have := add_le_add_right (hmono_le N m hm) (-f m + -f N)
          have e1 : f N + (-f m + -f N) = -f m := by rw [add_comm (-f m), ← add_assoc, add_neg_cancel, zero_add]
          have e2 : f m + (-f m + -f N) = -f N := by rw [← add_assoc, add_neg_cancel, zero_add]
          rwa [e1, e2] at this
        have hle : f n - f m ≤ f n - f N := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (f n), add_comm (f n)]; exact add_le_add_right hneg (f n)
        exact lt_of_le_of_lt hle hfn
      | inr hnm =>
        rw [abs_of_nonneg (by have := add_le_add_right (hmono_le n m hnm) (-f n); rwa [add_neg_cancel] at this)]
        have hneg : -f n ≤ -f N := by
          have := add_le_add_right (hmono_le N n hn) (-f n + -f N)
          have e1 : f N + (-f n + -f N) = -f n := by rw [add_comm (-f n), ← add_assoc, add_neg_cancel, zero_add]
          have e2 : f n + (-f n + -f N) = -f N := by rw [← add_assoc, add_neg_cancel, zero_add]
          rwa [e1, e2] at this
        have hle : f m - f n ≤ f m - f N := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (f m), add_comm (f m)]; exact add_le_add_right hneg (f m)
        exact lt_of_le_of_lt hle hfm
    have hidx : ∀ k : Nat, f 0 + ofNat k * ε ≤ f (iterateChoose f ε hstep k) := by
      intro k
      induction k with
      | zero =>
        change f 0 + 0 * ε ≤ f 0
        rw [zero_mul, add_zero]; exact le_refl _
      | succ k ih =>
        have hs := (Classical.choose_spec (hstep (iterateChoose f ε hstep k))).2
        have h1 : f (iterateChoose f ε hstep k) + ε ≤ f (iterateChoose f ε hstep (k + 1)) := by
          have := add_le_add_right hs (f (iterateChoose f ε hstep k))
          rwa [sub_add_cancel, add_comm ε] at this
        rw [ofNat_succ, right_distrib, one_mul, ← add_assoc]
        exact le_trans (add_le_add_right ih ε) h1
    obtain ⟨K, hK⟩ := archimedean ((B - f 0) * inv ε)
    have h1 : B - f 0 < ofNat K * ε := by
      have := mul_lt_mul_of_pos_left hK hε
      rwa [mul_comm ε, mul_comm ε, mul_assoc, mul_comm (inv ε), mul_inv_cancel ε (ne_of_lt hε).symm, mul_one] at this
    have h2 : B < f 0 + ofNat K * ε := by
      have := add_lt_add_right h1 (f 0); rwa [sub_add_cancel, add_comm (ofNat K * ε)] at this
    exact (lt_iff_not_le.mp (lt_of_lt_of_le h2 (hidx K))) (hbdd (iterateChoose f ε hstep K))
  obtain ⟨L, hL⟩ := cauchy_converges f hcauchy
  refine ⟨L, hL, fun n => ?_, ?_⟩
  · apply Classical.byContradiction; intro hgt
    have hlt : L < f n := lt_iff_not_le.mpr hgt
    have hpos : 0 < f n - L := by have := add_lt_add_right hlt (-L); rwa [add_neg_cancel] at this
    obtain ⟨N, hN⟩ := hL (f n - L) hpos
    let k := max n N
    have h1 := hN k (Nat.le_max_right _ _)
    have h2 : f n - L ≤ f k - L := add_le_add_right (hmono_le n k (Nat.le_max_left _ _)) (-L)
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans h2 (le_abs_self _)) h1)
  · apply Classical.byContradiction; intro hgt
    have hlt : B < L := lt_iff_not_le.mpr hgt
    have hpos : 0 < L - B := by have := add_lt_add_right hlt (-B); rwa [add_neg_cancel] at this
    obtain ⟨N, hN⟩ := hL (L - B) hpos
    have h1 := hN N (Nat.le_refl N); rw [abs_sub_comm] at h1
    have hneg : -B ≤ -f N := by
      have := add_le_add_right (hbdd N) (-B + -f N)
      have e1 : f N + (-B + -f N) = -B := by rw [add_comm (-B), ← add_assoc, add_neg_cancel, zero_add]
      have e2 : B + (-B + -f N) = -f N := by rw [← add_assoc, add_neg_cancel, zero_add]
      rwa [e1, e2] at this
    have h2 : L - B ≤ L - f N := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm L, add_comm L]; exact add_le_add_right hneg L
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans h2 (le_abs_self _)) h1)

/-! #### Square Root on `R` via Bisection -/

noncomputable def bisectSeq (x hi0 : R) : Nat → R × R
  | 0 => (0, hi0)
  | n + 1 =>
    let p := bisectSeq x hi0 n
    let mid := (p.1 + p.2) / 2
    open Classical in if mid * mid ≤ x then (mid, p.2) else (p.1, mid)

theorem exists_sqrt (x : R) (hx : 0 ≤ x) : ∃ s : R, 0 ≤ s ∧ s * s = x := by
  let hi0 : R := open Classical in if x ≤ 1 then 1 else x
  have hhi0_pos : 0 ≤ hi0 := by
    dsimp only [hi0]; cases Classical.em (x ≤ 1) with
    | inl h => simp only [h, ↓reduceIte]; exact le_of_lt zero_lt_one
    | inr h => simp only [h, ↓reduceIte]; exact hx
  have hhi0_sq : x ≤ hi0 * hi0 := by
    dsimp only [hi0]; cases Classical.em (x ≤ 1) with
    | inl h => simp only [h, ↓reduceIte]; rw [one_mul]; exact h
    | inr h =>
      simp only [h, ↓reduceIte]
      have h1x : 1 ≤ x := le_of_lt (lt_iff_not_le.mpr h)
      have := mul_le_mul_of_nonneg_left h1x hx; rwa [mul_one] at this
  have hmid_bounds : ∀ a b : R, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
    intro a b hab
    constructor
    · have h1 : a + a ≤ a + b := by rw [add_comm a a, add_comm a b]; exact add_le_add_right hab a
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos zero_lt_two))
      rw [mul_comm (inv 2), mul_comm (inv 2), right_distrib] at h2
      change a / 2 + a / 2 ≤ (a + b) / 2 at h2; rwa [half_add_half] at h2
    · have h1 : a + b ≤ b + b := add_le_add_right hab b
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos zero_lt_two))
      rw [mul_comm (inv 2) (a + b), mul_comm (inv 2) (b + b), right_distrib b b (inv 2)] at h2
      change (a + b) / 2 ≤ b / 2 + b / 2 at h2; rwa [half_add_half] at h2
  have hinv : ∀ n : Nat,
      0 ≤ (bisectSeq x hi0 n).1 ∧ (bisectSeq x hi0 n).1 ≤ (bisectSeq x hi0 n).2 ∧
      (bisectSeq x hi0 n).1 * (bisectSeq x hi0 n).1 ≤ x ∧ x ≤ (bisectSeq x hi0 n).2 * (bisectSeq x hi0 n).2 := by
    intro n; induction n with
    | zero =>
      dsimp only [bisectSeq]; refine ⟨le_refl 0, hhi0_pos, ?_, hhi0_sq⟩; rw [zero_mul]; exact hx
    | succ n ih =>
      obtain ⟨h0, hle, hlo, hhi⟩ := ih
      have ⟨hmg, hml⟩ := hmid_bounds _ _ hle
      dsimp only [bisectSeq]
      split
      · next hm => exact ⟨le_trans h0 hmg, hml, hm, hhi⟩
      · next hm => exact ⟨h0, hmg, hlo, le_of_lt (lt_iff_not_le.mpr hm)⟩
  have hmono : ∀ n : Nat, (bisectSeq x hi0 n).1 ≤ (bisectSeq x hi0 (n + 1)).1 := by
    intro n; dsimp only [bisectSeq]
    have ⟨hmg, _⟩ := hmid_bounds _ _ (hinv n).2.1
    cases Classical.em ((((bisectSeq x hi0 n).1 + (bisectSeq x hi0 n).2) / 2) *
                        (((bisectSeq x hi0 n).1 + (bisectSeq x hi0 n).2) / 2) ≤ x) with
    | inl hm => simp only [hm, ↓reduceIte]; exact hmg
    | inr hm => simp only [hm, ↓reduceIte]; exact le_refl _
  have hhi_mono : ∀ n : Nat, (bisectSeq x hi0 (n + 1)).2 ≤ (bisectSeq x hi0 n).2 := by
    intro n; dsimp only [bisectSeq]
    have ⟨_, hml⟩ := hmid_bounds _ _ (hinv n).2.1
    cases Classical.em ((((bisectSeq x hi0 n).1 + (bisectSeq x hi0 n).2) / 2) *
                        (((bisectSeq x hi0 n).1 + (bisectSeq x hi0 n).2) / 2) ≤ x) with
    | inl hm => simp only [hm, ↓reduceIte]; exact le_refl _
    | inr hm => simp only [hm, ↓reduceIte]; exact hml
  have hhi_le : ∀ n : Nat, (bisectSeq x hi0 n).2 ≤ hi0 := by
    intro n; induction n with
    | zero => exact le_refl _
    | succ n ih => exact le_trans (hhi_mono n) ih
  have hbdd : ∀ n : Nat, (bisectSeq x hi0 n).1 ≤ hi0 := fun n => le_trans (hinv n).2.1 (hhi_le n)
  obtain ⟨s, hs_lim, hs_ge, hs_le⟩ := monotone_bdd_converges (fun n => (bisectSeq x hi0 n).1) hmono hi0 hbdd
  have hs_nn : 0 ≤ s := le_trans (hinv 0).1 (hs_ge 0)
  have hgap : ∀ n : Nat, (bisectSeq x hi0 (n + 1)).2 - (bisectSeq x hi0 (n + 1)).1 =
      ((bisectSeq x hi0 n).2 - (bisectSeq x hi0 n).1) / 2 := by
    intro n; dsimp only [bisectSeq]
    let a := (bisectSeq x hi0 n).1; let b := (bisectSeq x hi0 n).2
    change (open Classical in if ((a + b) / 2) * ((a + b) / 2) ≤ x then ((a + b) / 2, b) else (a, (a + b) / 2)).2 -
           (open Classical in if ((a + b) / 2) * ((a + b) / 2) ≤ x then ((a + b) / 2, b) else (a, (a + b) / 2)).1 = (b - a) / 2
    cases Classical.em (((a + b) / 2) * ((a + b) / 2) ≤ x) with
    | inl hm =>
      simp only [hm, ↓reduceIte]
      change b - (a + b) * inv 2 = (b - a) * inv 2
      rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, right_distrib, neg_add, neg_mul]
      conv => lhs; arg 1; rw [← half_add_half b]
      change b * inv 2 + b * inv 2 + (-(a * inv 2) + -(b * inv 2)) = b * inv 2 + -(a * inv 2)
      rw [add_assoc, add_comm (b * inv 2) (-(a * inv 2) + -(b * inv 2)), add_assoc (-(a * inv 2)),
          add_comm (-(b * inv 2)), add_neg_cancel, add_zero]
    | inr hm =>
      simp only [hm, ↓reduceIte]
      change (a + b) * inv 2 - a = (b - a) * inv 2
      rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, right_distrib, neg_mul]
      conv => lhs; arg 2; rw [← half_add_half a]
      change a * inv 2 + b * inv 2 + -(a * inv 2 + a * inv 2) = b * inv 2 + -(a * inv 2)
      rw [neg_add, add_comm (a * inv 2) (b * inv 2), add_assoc, ← add_assoc (a * inv 2),
          add_neg_cancel, zero_add]
  have hgap_pow : ∀ n : Nat, (bisectSeq x hi0 n).2 - (bisectSeq x hi0 n).1 ≤ hi0 * inv (ofNat (2 ^ n)) := by
    intro n; induction n with
    | zero =>
      dsimp only [bisectSeq]; rw [sub_zero]
      have h1 : (ofNat (2 ^ 0) : R) = 1 := rfl
      rw [h1]
      have hi1 : inv 1 = 1 := by calc inv 1 = 1 * inv 1 := (one_mul _).symm
        _ = 1 := mul_inv_cancel 1 (ne_of_lt zero_lt_one).symm
      rw [hi1, mul_one]; exact le_refl _
    | succ n ih =>
      rw [hgap n]
      have h1 := mul_le_mul_of_nonneg_left ih (le_of_lt (inv_pos zero_lt_two))
      rw [mul_comm (inv 2), mul_comm (inv 2)] at h1
      have hpow : ofNat (2 ^ (n + 1)) = ofNat (2 ^ n) * 2 := by
        apply sound; intro η hη; refine ⟨0, fun _ _ => ?_⟩
        dsimp only [mulRaw, constRaw]
        have eqq : Q.ofNat (2 ^ (n + 1)) = Q.ofNat (2 ^ n) * Q.ofNat 2 :=
          Q.sound (by unfold QEquiv Q.mulRaw; simp [Nat.pow_succ])
        rw [eqq, Q.sub_self, Q.abs_zero]; exact hη
      have hppos : (0 : R) < ofNat (2 ^ n) := ofQ_lt_ofQ.mpr (by
        have h2n : 0 < 2 ^ n := Nat.pow_pos (by omega)
        refine ⟨by change Q.leRaw ⟨0, 1, by omega⟩ ⟨↑(2^n), 1, by omega⟩; simp only [Q.leRaw, Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg _) (by omega), fun h => ?_⟩
        have := Q.exact h; unfold QEquiv at this; simp only at this; omega)
      have hinv_eq : inv (ofNat (2 ^ n)) * inv 2 = inv (ofNat (2 ^ (n + 1))) := by
        have hnz : (ofNat (2 ^ (n + 1)) : R) ≠ 0 := by rw [hpow]; exact (ne_of_lt (mul_pos hppos zero_lt_two)).symm
        calc inv (ofNat (2 ^ n)) * inv 2
            = (inv (ofNat (2 ^ n)) * inv 2) * (ofNat (2 ^ (n + 1)) * inv (ofNat (2 ^ (n + 1)))) := by
                rw [mul_inv_cancel _ hnz, mul_one]
          _ = ((inv (ofNat (2 ^ n)) * ofNat (2 ^ n)) * (inv 2 * 2)) * inv (ofNat (2 ^ (n + 1))) := by
                rw [hpow, ← mul_assoc (inv (ofNat (2 ^ n)) * inv 2)]
                congr 1
                rw [mul_assoc (inv (ofNat (2 ^ n))), mul_comm (inv 2) (ofNat (2 ^ n) * 2),
                    mul_assoc (ofNat (2 ^ n)) 2 (inv 2), ← mul_assoc (inv (ofNat (2 ^ n))),
                    mul_comm 2 (inv 2)]
          _ = (1 * 1) * inv (ofNat (2 ^ (n + 1))) := by
                rw [mul_comm (inv (ofNat (2 ^ n))), mul_inv_cancel _ (ne_of_lt hppos).symm,
                    mul_comm (inv 2), mul_inv_cancel 2 (ne_of_lt zero_lt_two).symm]
          _ = inv (ofNat (2 ^ (n + 1))) := by rw [one_mul, one_mul]
      rw [mul_assoc, hinv_eq] at h1
      exact h1
  have hpow_ge : ∀ n : Nat, n < 2 ^ n := by
    intro n; induction n with
    | zero => omega
    | succ n ih => rw [Nat.pow_succ]; omega
  have hgap_lim : TendsToR (fun n => (bisectSeq x hi0 n).2 - (bisectSeq x hi0 n).1) 0 := by
    intro ε hε
    obtain ⟨K, hK⟩ := archimedean (hi0 * inv ε)
    refine ⟨K, fun n hn => ?_⟩
    rw [sub_zero, abs_of_nonneg (by have := add_le_add_right (hinv n).2.1 (-(bisectSeq x hi0 n).1); rwa [add_neg_cancel] at this)]
    have hlt2n : ofNat K < ofNat (2 ^ n) := ofQ_lt_ofQ.mpr (by
      have hkn : K < 2 ^ n := Nat.lt_of_le_of_lt hn (hpow_ge n)
      refine ⟨by change Q.leRaw ⟨↑K, 1, by omega⟩ ⟨↑(2^n), 1, by omega⟩; simp only [Q.leRaw]; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_of_lt hkn)) (by omega), fun h => ?_⟩
      have := Q.exact h; unfold QEquiv at this; simp only at this; omega)
    have h2pos : (0 : R) < ofNat (2 ^ n) := lt_of_le_of_lt (ofQ_le_ofQ.mpr (by
      change Q.leRaw ⟨0, 1, by omega⟩ ⟨↑K, 1, by omega⟩; simp [Q.leRaw])) hlt2n
    have hmul1 : hi0 < ofNat (2 ^ n) * ε := by
      have := mul_lt_mul_of_pos_left (lt_trans hK hlt2n) hε
      rwa [mul_comm ε (hi0 * inv ε), mul_assoc, mul_comm (inv ε), mul_inv_cancel ε (ne_of_lt hε).symm,
          mul_one, mul_comm ε] at this
    have hmul2 : hi0 * inv (ofNat (2 ^ n)) < ε := by
      have := mul_lt_mul_of_pos_left hmul1 (inv_pos h2pos)
      rwa [mul_comm (inv (ofNat (2 ^ n))) hi0, ← mul_assoc, mul_comm (inv (ofNat (2 ^ n))),
          mul_inv_cancel _ (ne_of_lt h2pos).symm, one_mul] at this
    exact lt_of_le_of_lt (hgap_pow n) hmul2
  refine ⟨s, hs_nn, ?_⟩
  have h2s1 : 0 < 2 * hi0 + 1 := by
    have h1 : 0 ≤ 2 * hi0 := mul_nonneg (le_of_lt zero_lt_two) hhi0_pos
    exact lt_of_le_of_lt h1 (by have := add_lt_add_right zero_lt_one (2 * hi0); rwa [zero_add, add_comm 1] at this)
  apply le_antisymm
  · apply Classical.byContradiction; intro hgt
    have hlt : x < s * s := lt_iff_not_le.mpr hgt
    have hpos : 0 < s * s - x := by have := add_lt_add_right hlt (-x); rwa [add_neg_cancel] at this
    obtain ⟨N, hN⟩ := hs_lim ((s * s - x) * inv (2 * hi0 + 1)) (mul_pos hpos (inv_pos h2s1))
    have h1 := hN N (Nat.le_refl N)
    rw [abs_sub_comm, abs_of_nonneg (by have := add_le_add_right (hs_ge N) (-(bisectSeq x hi0 N).1); rwa [add_neg_cancel] at this)] at h1
    have hdiff : s * s - (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1 = (s - (bisectSeq x hi0 N).1) * (s + (bisectSeq x hi0 N).1) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, right_distrib, right_distrib, neg_mul, neg_mul,
          mul_comm (bisectSeq x hi0 N).1 s, add_assoc (s * s), ← add_assoc (-(s * (bisectSeq x hi0 N).1)),
          add_comm (-(s * (bisectSeq x hi0 N).1)), add_neg_cancel, zero_add]
    have hsum_le : s + (bisectSeq x hi0 N).1 ≤ 2 * hi0 + 1 := by
      have h2 : s + (bisectSeq x hi0 N).1 ≤ hi0 + hi0 := add_le_add hs_le (hbdd N)
      have h2eq : hi0 + hi0 = 2 * hi0 := by have htwo : (2 : R) = 1 + 1 := rfl; rw [htwo, right_distrib, one_mul]
      rw [h2eq] at h2
      exact le_trans h2 (by have := add_le_add_right (le_of_lt zero_lt_one) (2 * hi0); rwa [zero_add, add_comm 1] at this)
    have hnn_d : 0 ≤ s - (bisectSeq x hi0 N).1 := by
      have := add_le_add_right (hs_ge N) (-(bisectSeq x hi0 N).1); rwa [add_neg_cancel] at this
    have hbound : s * s - (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1 < s * s - x := by
      rw [hdiff]
      have m1 := mul_le_mul_of_nonneg_left hsum_le hnn_d
      have m2 := mul_lt_mul_of_pos_left h1 h2s1
      rw [mul_comm (2 * hi0 + 1) (s - (bisectSeq x hi0 N).1), mul_comm (2 * hi0 + 1),
          mul_assoc, mul_comm (inv (2 * hi0 + 1)), mul_inv_cancel _ (ne_of_lt h2s1).symm, mul_one] at m2
      exact lt_of_le_of_lt m1 m2
    have hneg : -((bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1) < -x := by
      have := add_lt_add_right hbound (-(s * s))
      rwa [sub_eq_add_neg, sub_eq_add_neg, add_comm (s * s), add_assoc, add_neg_cancel, add_zero,
           add_comm (s * s), add_assoc, add_neg_cancel, add_zero] at this
    have hlo_lt : x < (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1 := by
      have := add_lt_add_right hneg (x + (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1)
      have e1 : -((bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1) + (x + (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1) = x := by
        rw [add_comm x, ← add_assoc, add_comm (-_), add_neg_cancel, zero_add]
      have e2 : -x + (x + (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1) = (bisectSeq x hi0 N).1 * (bisectSeq x hi0 N).1 := by
        rw [← add_assoc, add_comm (-x), add_neg_cancel, zero_add]
      rwa [e1, e2] at this
    exact (lt_iff_not_le.mp hlo_lt) (hinv N).2.2.1
  · apply Classical.byContradiction; intro hgt
    have hlt : s * s < x := lt_iff_not_le.mpr hgt
    have hpos : 0 < x - s * s := by have := add_lt_add_right hlt (-(s * s)); rwa [add_neg_cancel] at this
    obtain ⟨N, hN⟩ := hgap_lim ((x - s * s) * inv (2 * hi0 + 1)) (mul_pos hpos (inv_pos h2s1))
    have h1 := hN N (Nat.le_refl N)
    rw [sub_zero, abs_of_nonneg (by have := add_le_add_right (hinv N).2.1 (-(bisectSeq x hi0 N).1); rwa [add_neg_cancel] at this)] at h1
    have hs_le_hi : s ≤ (bisectSeq x hi0 N).2 := by
      have hbm : ∀ m : Nat, (bisectSeq x hi0 m).1 ≤ (bisectSeq x hi0 N).2 := by
        intro m
        have hmono_le : ∀ a b : Nat, a ≤ b → (bisectSeq x hi0 a).1 ≤ (bisectSeq x hi0 b).1 := by
          intro a b hab; induction hab with
          | refl => exact le_refl _
          | step _ ih => exact le_trans ih (hmono _)
        have hanti_le : ∀ a b : Nat, a ≤ b → (bisectSeq x hi0 b).2 ≤ (bisectSeq x hi0 a).2 := by
          intro a b hab; induction hab with
          | refl => exact le_refl _
          | step _ ih => exact le_trans (hhi_mono _) ih
        cases Nat.le_total m N with
        | inl hle => exact le_trans (hmono_le m N hle) (hinv N).2.1
        | inr hge => exact le_trans (hinv m).2.1 (hanti_le N m hge)
      obtain ⟨L', hL', _, hL'le⟩ := monotone_bdd_converges (fun m => (bisectSeq x hi0 m).1) hmono (bisectSeq x hi0 N).2 hbm
      rw [tendsToR_unique hs_lim hL']
      exact hL'le
    have h2 : (bisectSeq x hi0 N).2 - s ≤ (bisectSeq x hi0 N).2 - (bisectSeq x hi0 N).1 := by
      have hneg : -s ≤ -(bisectSeq x hi0 N).1 := by
        have := add_le_add_right (hs_ge N) (-s + -(bisectSeq x hi0 N).1)
        have e1 : (bisectSeq x hi0 N).1 + (-s + -(bisectSeq x hi0 N).1) = -s := by rw [add_comm (-s), ← add_assoc, add_neg_cancel, zero_add]
        have e2 : s + (-s + -(bisectSeq x hi0 N).1) = -(bisectSeq x hi0 N).1 := by rw [← add_assoc, add_neg_cancel, zero_add]
        rwa [e1, e2] at this
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (bisectSeq x hi0 N).2, add_comm (bisectSeq x hi0 N).2]
      exact add_le_add_right hneg _
    have hdiff : (bisectSeq x hi0 N).2 * (bisectSeq x hi0 N).2 - s * s = ((bisectSeq x hi0 N).2 - s) * ((bisectSeq x hi0 N).2 + s) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, right_distrib, right_distrib, neg_mul, neg_mul,
          mul_comm s (bisectSeq x hi0 N).2, add_assoc ((bisectSeq x hi0 N).2 * (bisectSeq x hi0 N).2),
          ← add_assoc (-((bisectSeq x hi0 N).2 * s)), add_comm (-((bisectSeq x hi0 N).2 * s)), add_neg_cancel, zero_add]
    have hsum_le : (bisectSeq x hi0 N).2 + s ≤ 2 * hi0 + 1 := by
      have h3 : (bisectSeq x hi0 N).2 + s ≤ hi0 + hi0 := add_le_add (hhi_le N) hs_le
      have h2eq : hi0 + hi0 = 2 * hi0 := by have htwo : (2 : R) = 1 + 1 := rfl; rw [htwo, right_distrib, one_mul]
      rw [h2eq] at h3
      exact le_trans h3 (by have := add_le_add_right (le_of_lt zero_lt_one) (2 * hi0); rwa [zero_add, add_comm 1] at this)
    have hnn_d : 0 ≤ (bisectSeq x hi0 N).2 - s := by
      have := add_le_add_right hs_le_hi (-s); rwa [add_neg_cancel] at this
    have hbound : (bisectSeq x hi0 N).2 * (bisectSeq x hi0 N).2 - s * s < x - s * s := by
      rw [hdiff]
      have m1 := mul_le_mul_of_nonneg_left hsum_le hnn_d
      have m2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 h1) h2s1
      rw [mul_comm (2 * hi0 + 1) ((bisectSeq x hi0 N).2 - s), mul_comm (2 * hi0 + 1),
          mul_assoc, mul_comm (inv (2 * hi0 + 1)), mul_inv_cancel _ (ne_of_lt h2s1).symm, mul_one] at m2
      exact lt_of_le_of_lt m1 m2
    have hhi_lt : (bisectSeq x hi0 N).2 * (bisectSeq x hi0 N).2 < x := by
      have := add_lt_add_right hbound (s * s)
      rwa [sub_add_cancel, sub_add_cancel] at this
    exact (lt_iff_not_le.mp hhi_lt) (hinv N).2.2.2

noncomputable def sqrt (x : R) : R :=
  open Classical in if h : 0 ≤ x then Classical.choose (exists_sqrt x h) else 0

theorem sqrt_nonneg (x : R) : 0 ≤ sqrt x := by
  unfold sqrt
  cases Classical.em (0 ≤ x) with
  | inl h => simp only [h, ↓reduceDIte]; exact (Classical.choose_spec (exists_sqrt x h)).1
  | inr h => simp only [h, ↓reduceDIte]; exact le_refl 0

theorem sqrt_sq {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  unfold sqrt; simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_sqrt x hx)).2

theorem sqrt_pos {x : R} (hx : 0 < x) : 0 < sqrt x := by
  rw [lt_iff_not_le]
  intro hle
  have hz : sqrt x = 0 := le_antisymm hle (sqrt_nonneg x)
  have hsq := sqrt_sq (le_of_lt hx)
  rw [hz, zero_mul] at hsq
  exact (ne_of_lt hx) hsq

theorem sqrt_le_sqrt {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : sqrt x ≤ sqrt y := by
  apply Classical.byContradiction; intro hgt
  have hlt : sqrt y < sqrt x := lt_iff_not_le.mpr hgt
  have h1 : sqrt y * sqrt y ≤ sqrt y * sqrt x := mul_le_mul_of_nonneg_left (le_of_lt hlt) (sqrt_nonneg y)
  have h2 : sqrt y * sqrt x < sqrt x * sqrt x := by
    have hpos : 0 < sqrt x := lt_of_le_of_lt (sqrt_nonneg y) hlt
    rw [mul_comm (sqrt y) (sqrt x)]
    exact mul_lt_mul_of_pos_left hlt hpos
  have hsq : y < x := by
    rw [sqrt_sq (le_trans hx hxy), sqrt_sq hx] at *
    exact lt_of_le_of_lt h1 h2
  exact (lt_iff_not_le.mp hsq) hxy

theorem sqrt_mul_self {x : R} (hx : 0 ≤ x) : sqrt (x * x) = x := by
  have hsq : sqrt (x * x) * sqrt (x * x) = x * x := sqrt_sq (mul_nonneg hx hx)
  rcases lt_trichotomy (sqrt (x * x)) x with hlt | heq | hgt
  · have h1 : sqrt (x * x) * sqrt (x * x) < x * x := by
      have m1 := mul_le_mul_of_nonneg_left (le_of_lt hlt) (sqrt_nonneg (x * x))
      have m2 : sqrt (x * x) * x < x * x := by
        rw [mul_comm _ x]; exact mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt (sqrt_nonneg _) hlt)
      exact lt_of_le_of_lt m1 m2
    exact absurd hsq (ne_of_lt h1)
  · exact heq
  · have h1 : x * x < sqrt (x * x) * sqrt (x * x) := by
      have m1 := mul_le_mul_of_nonneg_left (le_of_lt hgt) hx
      have m2 : x * sqrt (x * x) < sqrt (x * x) * sqrt (x * x) := by
        rw [mul_comm x]; exact mul_lt_mul_of_pos_left hgt (lt_of_le_of_lt hx hgt)
      exact lt_of_le_of_lt m1 m2
    exact absurd hsq.symm (ne_of_lt h1)

theorem sqrt_mul {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : sqrt (x * y) = sqrt x * sqrt y := by
  have hprod_nn : 0 ≤ sqrt x * sqrt y := mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)
  have hsq : (sqrt x * sqrt y) * (sqrt x * sqrt y) = x * y := by
    calc (sqrt x * sqrt y) * (sqrt x * sqrt y)
        = (sqrt x * sqrt x) * (sqrt y * sqrt y) := by
            rw [mul_assoc, ← mul_assoc (sqrt y), mul_comm (sqrt y) (sqrt x), mul_assoc (sqrt x), ← mul_assoc]
      _ = x * y := by rw [sqrt_sq hx, sqrt_sq hy]
  rw [← hsq, sqrt_mul_self hprod_nn]

def pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pow x n * x

instance : Pow R Nat := ⟨pow⟩

theorem pow_zero (x : R) : x ^ 0 = 1 := rfl
theorem pow_succ (x : R) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

theorem pow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le_ofQ.mpr (by change Q.leRaw ⟨↑m, 1, by omega⟩ ⟨↑n, 1, by omega⟩; simp only [Q.leRaw]; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (by omega))

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n :=
  ofQ_lt_ofQ.mpr ⟨by change Q.leRaw ⟨↑m, 1, by omega⟩ ⟨↑n, 1, by omega⟩; simp only [Q.leRaw]; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_of_lt h)) (by omega),
    fun heq => by have := Q.exact heq; unfold QEquiv at this; simp only at this; omega⟩

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : R) < ofNat n := ofNat_lt_ofNat h

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := ofNat_le_ofNat (Nat.zero_le n)

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  induction n with
  | zero => change ofNat m = ofNat m + 0; rw [add_zero]
  | succ n ih => rw [← Nat.add_assoc, ofNat_succ, ih, ofNat_succ, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  induction n with
  | zero => change ofNat 0 = ofNat m * 0; rw [mul_zero]; rfl
  | succ n ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, left_distrib, mul_one]

theorem ofNat_pow (m n : Nat) : ofNat (m ^ n) = (ofNat m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih, pow_succ]

theorem mul_le_mul {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := by rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc
  have h2 : b * c ≤ b * d := mul_le_mul_of_nonneg_left hcd hb
  exact le_trans h1 h2

theorem inv_le_inv {a b : R} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a * inv b ≤ b * inv b := by rw [mul_comm a, mul_comm b]; exact mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos hb))
  rw [mul_inv_cancel b (ne_of_lt hb).symm] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos ha))
  rwa [mul_one, ← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a (ne_of_lt ha).symm, one_mul] at h2

theorem inv_mul_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := fun h0 => by
    have : a = 0 := by
      calc a = a * (b * inv b) := by rw [mul_inv_cancel b hb, mul_one]
        _ = (a * b) * inv b := by rw [← mul_assoc]
        _ = 0 * inv b := by rw [h0]
        _ = 0 := zero_mul _
    exact ha this
  calc inv (a * b) = inv (a * b) * ((a * b) * (inv a * inv b)) := by
        have e : (a * b) * (inv a * inv b) = 1 := by
          rw [mul_assoc, ← mul_assoc b (inv a), mul_comm b (inv a), mul_assoc (inv a),
              mul_inv_cancel b hb, mul_one, mul_inv_cancel a ha]
        rw [e, mul_one]
    _ = (inv (a * b) * (a * b)) * (inv a * inv b) := by rw [← mul_assoc]
    _ = 1 * (inv a * inv b) := by rw [mul_comm (inv (a * b)), mul_inv_cancel (a * b) hab]
    _ = inv a * inv b := one_mul _

theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  cases le_total 0 x with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by have := add_le_add_right h (-x); rwa [add_neg_cancel, zero_add] at this
    have := mul_nonneg hn hn
    rwa [neg_mul, mul_neg, neg_neg] at this

theorem add_sq_eq_zero {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx0 : x ≤ 0 := by
    have := add_le_add_right hy x; rwa [zero_add, add_comm y x, h] at this
  have hx_eq : x = 0 := le_antisymm hx0 hx
  rw [hx_eq, zero_add] at h
  exact ⟨hx_eq, h⟩

theorem eq_zero_of_mul_self_eq_zero {x : R} (h : x * x = 0) : x = 0 := by
  apply Classical.byContradiction; intro hne
  have := mul_inv_cancel x hne
  have h1 : x = 0 := by
    calc x = x * (x * inv x) := by rw [this, mul_one]
      _ = (x * x) * inv x := by rw [← mul_assoc]
      _ = 0 * inv x := by rw [h]
      _ = 0 := zero_mul _
  exact hne h1

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Classical.em (a = 0) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    calc b = (inv a * a) * b := by rw [mul_comm (inv a) a, mul_inv_cancel a ha, one_mul]
      _ = inv a * (a * b) := by rw [mul_assoc]
      _ = inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

end R

/-! ### Section 3: Complex Numbers `C` -/

structure C where
  re : R
  im : R

namespace C

theorem ext {z w : C} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp only [C.mk.injEq]; exact ⟨hr, hi⟩

def ofR (x : R) : C := ⟨x, 0⟩
def ofNat (n : Nat) : C := ofR (R.ofNat n)
instance : OfNat C n := ⟨ofNat n⟩

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
def sub (z w : C) : C := add z (neg w)
def mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : C) : C := ⟨z.re, -z.im⟩
def normSq (z : C) : R := z.re * z.re + z.im * z.im
noncomputable def abs (z : C) : R := R.sqrt (normSq z)
noncomputable def inv (z : C) : C := ⟨z.re * R.inv (normSq z), -z.im * R.inv (normSq z)⟩
noncomputable def div (z w : C) : C := mul z (inv w)

def pow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => mul (pow z n) z

instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Sub C := ⟨sub⟩
instance : Mul C := ⟨mul⟩
noncomputable instance : Div C := ⟨div⟩
instance : Pow C Nat := ⟨pow⟩

theorem pow_zero (z : C) : z ^ 0 = 1 := rfl
theorem pow_succ (z : C) (n : Nat) : z ^ (n + 1) = z ^ n * z := rfl

theorem add_comm (z w : C) : z + w = w + z := ext (R.add_comm _ _) (R.add_comm _ _)
theorem add_assoc (a b c : C) : a + b + c = a + (b + c) := ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)
theorem zero_add (z : C) : 0 + z = z := ext (R.zero_add _) (R.zero_add _)
theorem add_zero (z : C) : z + 0 = z := ext (R.add_zero _) (R.add_zero _)
theorem add_neg_cancel (z : C) : z + (-z) = 0 := ext (R.add_neg_cancel _) (R.add_neg_cancel _)
theorem sub_eq_add_neg (z w : C) : z - w = z + (-w) := rfl
theorem sub_self (z : C) : z - z = 0 := add_neg_cancel z
theorem neg_neg (z : C) : -(-z) = z := ext (R.neg_neg _) (R.neg_neg _)
theorem neg_add (z w : C) : -(z + w) = -z + -w := ext (R.neg_add _ _) (R.neg_add _ _)
theorem neg_zero : -(0 : C) = 0 := ext R.neg_zero R.neg_zero
theorem sub_zero (z : C) : z - 0 = z := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem sub_add_cancel (a b : C) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]
theorem add_sub_cancel (a b : C) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
theorem sub_add_sub_cancel (a b c : C) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
      ← add_assoc (-b) b, add_comm (-b) b, add_neg_cancel, zero_add]

theorem mul_comm (z w : C) : z * w = w * z := by
  apply ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [R.mul_comm z.re w.re, R.mul_comm z.im w.im]
  · change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [R.mul_comm z.re w.im, R.mul_comm z.im w.re, R.add_comm]

theorem mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
        R.neg_mul, R.mul_neg, R.neg_add, R.neg_add, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    rw [R.add_assoc (a.re * (b.re * c.re)), R.add_assoc (a.re * (b.re * c.re))]
    congr 1
    rw [R.add_comm (-(a.im * (b.im * c.re))), ← R.add_assoc (-(a.re * (b.im * c.im)))]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.right_distrib, R.right_distrib,
        R.left_distrib, R.left_distrib, R.neg_mul, R.mul_neg,
        R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
    rw [R.add_assoc (a.re * (b.re * c.im)), R.add_assoc (a.re * (b.re * c.im))]
    congr 1
    rw [R.add_comm (-(a.im * (b.im * c.im))), R.add_assoc (a.re * (b.im * c.re)),
        R.add_comm (a.im * (b.re * c.re))]

theorem one_mul (z : C) : 1 * z = z := by
  apply ext
  · change 1 * z.re - 0 * z.im = z.re; rw [R.one_mul, R.zero_mul, R.sub_zero]
  · change 1 * z.im + 0 * z.re = z.im; rw [R.one_mul, R.zero_mul, R.add_zero]

theorem mul_one (z : C) : z * 1 = z := by rw [mul_comm, one_mul]

theorem zero_mul (z : C) : 0 * z = 0 := by
  apply ext
  · change 0 * z.re - 0 * z.im = 0; rw [R.zero_mul, R.zero_mul, R.sub_zero]
  · change 0 * z.im + 0 * z.re = 0; rw [R.zero_mul, R.zero_mul, R.add_zero]

theorem mul_zero (z : C) : z * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : C) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [R.left_distrib, R.left_distrib, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    rw [R.add_assoc (a.re * b.re), R.add_assoc (a.re * b.re), R.add_comm (a.re * c.re),
        R.add_assoc (-(a.im * b.im)), R.add_comm (-(a.im * c.im)) (a.re * c.re)]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [R.left_distrib, R.left_distrib, R.add_assoc (a.re * b.im), R.add_assoc (a.re * b.im)]
    congr 1
    rw [R.add_comm (a.re * c.im), R.add_assoc (a.im * b.re), R.add_comm (a.im * c.re) (a.re * c.im)]

theorem right_distrib (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : C) : (-a) * b = -(a * b) := by
  apply ext
  · change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_mul, R.neg_mul, R.neg_add, R.neg_neg]
  · change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    rw [R.neg_mul, R.neg_mul, R.neg_add]

theorem mul_neg (a b : C) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem ofR_add (x y : R) : ofR (x + y) = ofR x + ofR y := ext rfl (R.add_zero 0).symm
theorem ofR_neg (x : R) : ofR (-x) = -ofR x := ext rfl R.neg_zero.symm
theorem ofR_sub (x y : R) : ofR (x - y) = ofR x - ofR y := by rw [R.sub_eq_add_neg, ofR_add, ofR_neg, sub_eq_add_neg]
theorem ofR_mul (x y : R) : ofR (x * y) = ofR x * ofR y := by
  apply ext
  · change x * y = x * y - 0 * 0; rw [R.zero_mul, R.sub_zero]
  · change 0 = x * 0 + 0 * y; rw [R.mul_zero, R.zero_mul, R.add_zero]
theorem ofR_pow (x : R) (n : Nat) : ofR (x ^ n) = (ofR x) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R.pow_succ, ofR_mul, ih, pow_succ]

theorem conj_add (z w : C) : conj (z + w) = conj z + conj w := ext rfl (R.neg_add _ _)
theorem conj_neg (z : C) : conj (-z) = -conj z := ext rfl rfl
theorem conj_sub (z w : C) : conj (z - w) = conj z - conj w := by rw [sub_eq_add_neg, conj_add, conj_neg, sub_eq_add_neg]
theorem conj_conj (z : C) : conj (conj z) = z := ext rfl (R.neg_neg _)
theorem conj_ofR (x : R) : conj (ofR x) = ofR x := ext rfl R.neg_zero
theorem conj_mul (z w : C) : conj (z * w) = conj z * conj w := by
  apply ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [R.neg_mul, R.mul_neg, R.neg_neg]
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [R.neg_add, R.mul_neg, R.neg_mul]

theorem mul_conj (z : C) : z * conj z = ofR (normSq z) := by
  apply ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [R.sub_eq_add_neg, R.mul_neg, R.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [R.mul_neg, R.mul_comm z.im z.re, R.add_comm, R.add_neg_cancel]

theorem normSq_nonneg (z : C) : 0 ≤ normSq z := R.add_le_add (R.sq_nonneg z.re) (R.sq_nonneg z.im) |> fun h => by rwa [R.add_zero] at h

theorem normSq_eq_zero {z : C} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have ⟨hr, hi⟩ := R.add_sq_eq_zero (R.sq_nonneg z.re) (R.sq_nonneg z.im) h
    exact ext (R.eq_zero_of_mul_self_eq_zero hr) (R.eq_zero_of_mul_self_eq_zero hi)
  · intro h; rw [h]; unfold normSq; change 0 * 0 + 0 * 0 = 0; rw [R.zero_mul, R.add_zero]

theorem normSq_pos {z : C} (hz : z ≠ 0) : 0 < normSq z :=
  R.lt_iff_not_le.mpr fun hle => hz (normSq_eq_zero.mp (R.le_antisymm hle (normSq_nonneg z)))

theorem mul_inv_cancel (z : C) (hz : z ≠ 0) : z * inv z = 1 := by
  have hns : normSq z ≠ 0 := fun h => hz (normSq_eq_zero.mp h)
  have h1 : inv z = conj z * ofR (R.inv (normSq z)) := by
    apply ext
    · change z.re * R.inv (normSq z) = z.re * R.inv (normSq z) - (-z.im) * 0
      rw [R.mul_zero, R.sub_zero]
    · change -z.im * R.inv (normSq z) = z.re * 0 + (-z.im) * R.inv (normSq z)
      rw [R.mul_zero, R.zero_add]
  rw [h1, ← mul_assoc, mul_conj, ← ofR_mul, R.mul_inv_cancel _ hns]; rfl

theorem mul_eq_zero {a b : C} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Classical.em (a = 0) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    calc b = (inv a * a) * b := by rw [mul_comm (inv a) a, mul_inv_cancel a ha, one_mul]
      _ = inv a * (a * b) := by rw [mul_assoc]
      _ = inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

theorem normSq_mul (z w : C) : normSq (z * w) = normSq z * normSq w := by
  have h : ofR (normSq (z * w)) = ofR (normSq z * normSq w) := by
    rw [← mul_conj, conj_mul, ofR_mul, ← mul_conj, ← mul_conj]
    rw [mul_assoc z w, ← mul_assoc w (conj z), mul_comm w (conj z), mul_assoc (conj z), ← mul_assoc z (conj z)]
  exact congrArg C.re h

theorem abs_nonneg (z : C) : 0 ≤ abs z := R.sqrt_nonneg _
theorem abs_zero : abs 0 = 0 := by
  unfold abs; rw [normSq_eq_zero.mpr rfl]
  have := R.sqrt_mul_self (R.le_refl 0); rwa [R.zero_mul] at this
theorem abs_one : abs 1 = 1 := by
  unfold abs normSq
  have h : (1 : C).re * (1 : C).re + (1 : C).im * (1 : C).im = 1 * 1 := by
    change 1 * 1 + 0 * 0 = 1 * 1; rw [R.zero_mul, R.add_zero]
  rw [h, R.sqrt_mul_self (R.le_of_lt R.zero_lt_one)]
theorem abs_eq_zero {z : C} : abs z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq := R.sqrt_sq (normSq_nonneg z)
    change abs z * abs z = normSq z at hsq
    rw [h, R.zero_mul] at hsq
    exact normSq_eq_zero.mp hsq.symm
  · intro h; rw [h, abs_zero]
theorem abs_pos {z : C} (hz : z ≠ 0) : 0 < abs z := R.sqrt_pos (normSq_pos hz)
theorem abs_mul (z w : C) : abs (z * w) = abs z * abs w := by
  unfold abs; rw [normSq_mul, R.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]
theorem abs_pow (z : C) (n : Nat) : abs (z ^ n) = (abs z) ^ n := by
  induction n with
  | zero => exact abs_one
  | succ n ih => rw [pow_succ, abs_mul, ih, R.pow_succ]
theorem abs_ofR (x : R) : abs (ofR x) = R.abs x := by
  unfold abs normSq
  have h : (ofR x).re * (ofR x).re + (ofR x).im * (ofR x).im = R.abs x * R.abs x := by
    change x * x + 0 * 0 = R.abs x * R.abs x
    rw [R.zero_mul, R.add_zero, ← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg x)]
  rw [h, R.sqrt_mul_self (R.abs_nonneg x)]
theorem abs_neg (z : C) : abs (-z) = abs z := by
  unfold abs normSq; congr 1
  change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]
theorem abs_sub_comm (z w : C) : abs (z - w) = abs (w - z) := by
  have h : -(z - w) = w - z := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
  rw [← abs_neg (z - w), h]
theorem abs_inv (z : C) (hz : z ≠ 0) : abs (inv z) = R.inv (abs z) := by
  have h1 : abs z * abs (inv z) = 1 := by rw [← abs_mul, mul_inv_cancel z hz, abs_one]
  calc abs (inv z) = (R.inv (abs z) * abs z) * abs (inv z) := by
        rw [R.mul_comm (R.inv (abs z)), R.mul_inv_cancel _ (R.ne_of_lt (abs_pos hz)).symm, R.one_mul]
    _ = R.inv (abs z) * (abs z * abs (inv z)) := by rw [R.mul_assoc]
    _ = R.inv (abs z) * 1 := by rw [h1]
    _ = R.inv (abs z) := R.mul_one _
theorem abs_div (z w : C) (hw : w ≠ 0) : abs (z / w) = abs z / abs w := by
  change abs (z * inv w) = abs z * R.inv (abs w)
  rw [abs_mul, abs_inv w hw]

theorem abs_re_le_abs (z : C) : R.abs z.re ≤ abs z := by
  have hsq : R.abs z.re * R.abs z.re ≤ normSq z := by
    rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg z.re)]
    unfold normSq
    have := R.add_le_add_right (R.sq_nonneg z.im) (z.re * z.re)
    rwa [R.zero_add, R.add_comm] at this
  have := R.sqrt_le_sqrt (R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.re)) hsq
  rwa [R.sqrt_mul_self (R.abs_nonneg z.re)] at this

theorem abs_im_le_abs (z : C) : R.abs z.im ≤ abs z := by
  have hsq : R.abs z.im * R.abs z.im ≤ normSq z := by
    rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg z.im)]
    unfold normSq
    have := R.add_le_add_right (R.sq_nonneg z.re) (z.im * z.im)
    rwa [R.zero_add] at this
  have := R.sqrt_le_sqrt (R.mul_nonneg (R.abs_nonneg z.im) (R.abs_nonneg z.im)) hsq
  rwa [R.sqrt_mul_self (R.abs_nonneg z.im)] at this

theorem abs_le_abs_re_add_abs_im (z : C) : abs z ≤ R.abs z.re + R.abs z.im := by
  have hnn : 0 ≤ R.abs z.re + R.abs z.im := by
    have := R.add_le_add (R.abs_nonneg z.re) (R.abs_nonneg z.im); rwa [R.add_zero] at this
  have hsq : normSq z ≤ (R.abs z.re + R.abs z.im) * (R.abs z.re + R.abs z.im) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib,
        ← R.abs_mul z.re z.re, R.abs_of_nonneg (R.sq_nonneg z.re),
        ← R.abs_mul z.im z.im, R.abs_of_nonneg (R.sq_nonneg z.im)]
    unfold normSq
    have hcross : 0 ≤ R.abs z.im * R.abs z.re + R.abs z.re * R.abs z.im := by
      have := R.add_le_add (R.mul_nonneg (R.abs_nonneg z.im) (R.abs_nonneg z.re))
        (R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im))
      rwa [R.add_zero] at this
    have eq1 : (z.re * z.re + R.abs z.im * R.abs z.re) + (R.abs z.re * R.abs z.im + z.im * z.im) =
        (z.re * z.re + z.im * z.im) + (R.abs z.im * R.abs z.re + R.abs z.re * R.abs z.im) := by
      rw [R.add_assoc (z.re * z.re), R.add_assoc (z.re * z.re)]
      congr 1
      rw [R.add_comm (R.abs z.im * R.abs z.re), R.add_assoc (R.abs z.re * R.abs z.im),
          R.add_comm (z.im * z.im), ← R.add_assoc (R.abs z.re * R.abs z.im),
          R.add_comm (R.abs z.re * R.abs z.im + R.abs z.im * R.abs z.re),
          R.add_comm (R.abs z.re * R.abs z.im) (R.abs z.im * R.abs z.re)]
    rw [eq1]
    have := R.add_le_add_right hcross (z.re * z.re + z.im * z.im)
    rw [R.zero_add, R.add_comm (R.abs z.im * R.abs z.re + R.abs z.re * R.abs z.im)] at this
    exact this
  have := R.sqrt_le_sqrt (normSq_nonneg z) hsq
  rwa [R.sqrt_mul_self hnn] at this

theorem abs_add_le (z w : C) : abs (z + w) ≤ abs z + abs w := by
  have hnn : 0 ≤ abs z + abs w := by
    have := R.add_le_add (abs_nonneg z) (abs_nonneg w); rwa [R.add_zero] at this
  have hcs : z.re * w.re + z.im * w.im ≤ abs z * abs w := by
    have hsq_le : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ normSq z * normSq w := by
      have hd : 0 ≤ (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := R.sq_nonneg _
      have eq1 : normSq z * normSq w = (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) +
          (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := by
        unfold normSq
        rw [R.left_distrib, R.right_distrib, R.right_distrib,
            R.left_distrib, R.right_distrib, R.right_distrib,
            R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
            R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg, R.neg_neg]
        -- Use normSq_mul on (z * conj w) instead!
        have h := normSq_mul z (conj w)
        unfold normSq at h
        change (z.re * z.re * (w.re * w.re) + z.im * z.im * (w.re * w.re)) +
               (z.re * z.re * (w.im * w.im) + z.im * z.im * (w.im * w.im)) = _
        have e1 : normSq (z * conj w) = (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) +
            (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) := by
          unfold normSq
          change (z.re * w.re - z.im * (-w.im)) * (z.re * w.re - z.im * (-w.im)) +
                 (z.re * (-w.im) + z.im * w.re) * (z.re * (-w.im) + z.im * w.re) = _
          have a1 : z.re * w.re - z.im * (-w.im) = z.re * w.re + z.im * w.im := by
            rw [R.sub_eq_add_neg, R.mul_neg, R.neg_neg]
          have a2 : z.re * (-w.im) + z.im * w.re = -(z.re * w.im - z.im * w.re) := by
            rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.mul_neg]
          rw [a1, a2, R.neg_mul, R.mul_neg, R.neg_neg]
        have e2 : normSq (conj w) = normSq w := by
          unfold normSq; change w.re * w.re + (-w.im) * (-w.im) = w.re * w.re + w.im * w.im
          rw [R.neg_mul, R.mul_neg, R.neg_neg]
        have e3 : normSq z * normSq w = normSq (z * conj w) := by rw [← e2, ← normSq_mul]
        rw [e1] at e3
        -- Both sides equal e3!
        unfold normSq at e3
        rw [R.left_distrib, R.right_distrib, R.right_distrib] at e3
        rw [R.left_distrib, R.right_distrib, R.right_distrib,
            R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
            R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg, R.neg_neg] at e3
        exact e3
      rw [eq1]
      have := R.add_le_add_right hd ((z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im))
      rw [R.zero_add, R.add_comm ((z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re))] at this
      exact this
    have hsq2 := R.sqrt_le_sqrt (R.sq_nonneg _) hsq_le
    rw [R.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)] at hsq2
    have hle_abs : z.re * w.re + z.im * w.im ≤ R.sqrt ((z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im)) := by
      have : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) = R.abs (z.re * w.re + z.im * w.im) * R.abs (z.re * w.re + z.im * w.im) := by
        rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
      rw [this, R.sqrt_mul_self (R.abs_nonneg _)]
      exact R.le_abs_self _
    exact R.le_trans hle_abs hsq2
  have hsq_add : normSq (z + w) ≤ (abs z + abs w) * (abs z + abs w) := by
    have eq1 : normSq (z + w) = normSq z + normSq w + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
      unfold normSq
      change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) = _
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.left_distrib, R.right_distrib, R.right_distrib]
      rw [R.mul_comm w.re z.re, R.mul_comm w.im z.im]
      have assoc_swap : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
        rw [R.add_assoc a b, R.add_comm b (c + d), R.add_assoc c d b, R.add_comm d b, ← R.add_assoc a c]
      calc ((z.re * z.re + z.re * w.re) + (z.re * w.re + w.re * w.re)) +
           ((z.im * z.im + z.im * w.im) + (z.im * w.im + w.im * w.im))
          = ((z.re * z.re + w.re * w.re) + (z.re * w.re + z.re * w.re)) +
            ((z.im * z.im + w.im * w.im) + (z.im * w.im + z.im * w.im)) := by
              congr 1
              · rw [R.add_comm (z.re * w.re) (w.re * w.re), assoc_swap]
              · rw [R.add_comm (z.im * w.im) (w.im * w.im), assoc_swap]
        _ = ((z.re * z.re + w.re * w.re) + (z.im * z.im + w.im * w.im)) +
            ((z.re * w.re + z.re * w.re) + (z.im * w.im + z.im * w.im)) := assoc_swap _ _ _ _
        _ = (z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im)) +
            ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
              rw [assoc_swap (z.re * z.re) (w.re * w.re) (z.im * z.im) (w.im * w.im),
                  assoc_swap (z.re * w.re) (z.re * w.re) (z.im * w.im) (z.im * w.im)]
    have eq2 : (abs z + abs w) * (abs z + abs w) = normSq z + normSq w + (abs z * abs w + abs z * abs w) := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm (abs w) (abs z)]
      have hsz : abs z * abs z = normSq z := R.sqrt_sq (normSq_nonneg z)
      have hsw : abs w * abs w = normSq w := R.sqrt_sq (normSq_nonneg w)
      rw [hsz, hsw]
      rw [R.add_comm (abs z * abs w) (normSq w),
          R.add_assoc (normSq z), R.add_comm (abs z * abs w) (normSq w + abs z * abs w),
          R.add_assoc (normSq w), ← R.add_assoc (normSq z) (normSq w)]
    rw [eq1, eq2]
    exact R.add_le_add (R.le_refl _) (R.add_le_add hcs hcs)
  have := R.sqrt_le_sqrt (normSq_nonneg (z + w)) hsq_add
  rwa [R.sqrt_mul_self hnn] at this

/-! #### Convergence in `C` -/

def TendsTo (f : Nat → C) (L : C) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (f n - L) < ε

theorem tendsTo_unique {f : Nat → C} {L1 L2 : C} (h1 : TendsTo f L1) (h2 : TendsTo f L2) : L1 = L2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < abs (L1 - L2) := abs_pos (fun h0 => hne (by
    calc L1 = (L1 - L2) + L2 := (sub_add_cancel _ _).symm
      _ = 0 + L2 := by rw [h0]
      _ = L2 := zero_add _))
  obtain ⟨N1, hN1⟩ := h1 (abs (L1 - L2) / 2) (R.half_pos hpos)
  obtain ⟨N2, hN2⟩ := h2 (abs (L1 - L2) / 2) (R.half_pos hpos)
  let n := max N1 N2
  have htri : abs (L1 - L2) ≤ abs (f n - L1) + abs (f n - L2) := by
    rw [← sub_add_sub_cancel L1 (f n) L2, abs_sub_comm (f n) L1]; exact abs_add_le _ _
  have hsum := R.add_lt_add (hN1 n (Nat.le_max_left _ _)) (hN2 n (Nat.le_max_right _ _))
  rw [R.half_add_half] at hsum
  exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hsum)

theorem sub_re (z w : C) : (z - w).re = z.re - w.re := rfl
theorem sub_im (z w : C) : (z - w).im = z.im - w.im := rfl

theorem cauchy_converges (f : Nat → C)
    (hf : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) < ε) :
    ∃ L : C, TendsTo f L := by
  have hre : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs ((f m).re - (f n).re) < ε := by
    intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hs : (f m - f n).re = (f m).re - (f n).re := rfl
    rw [← hs]
    exact R.lt_of_le_of_lt (abs_re_le_abs (f m - f n)) (hN m n hm hn)
  have him : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs ((f m).im - (f n).im) < ε := by
    intro ε hε; obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hs : (f m - f n).im = (f m).im - (f n).im := rfl
    rw [← hs]
    exact R.lt_of_le_of_lt (abs_im_le_abs (f m - f n)) (hN m n hm hn)
  obtain ⟨Lr, hLr⟩ := R.cauchy_converges (fun n => (f n).re) hre
  obtain ⟨Li, hLi⟩ := R.cauchy_converges (fun n => (f n).im) him
  let L : C := ⟨Lr, Li⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N1, hN1⟩ := hLr (ε / 2) (R.half_pos hε)
  obtain ⟨N2, hN2⟩ := hLi (ε / 2) (R.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 : R.abs ((f n - L).re) < ε / 2 := by
    have hs : (f n - L).re = (f n).re - Lr := rfl
    rw [hs]; exact hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 : R.abs ((f n - L).im) < ε / 2 := by
    have hs : (f n - L).im = (f n).im - Li := rfl
    rw [hs]; exact hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum : R.abs ((f n - L).re) + R.abs ((f n - L).im) < ε := by
    have h := R.add_lt_add h1 h2
    rwa [R.half_add_half] at h
  exact R.lt_of_le_of_lt (abs_le_abs_re_add_abs_im (f n - L)) hsum

theorem tendsTo_const (c : C) : TendsTo (fun _ => c) c := fun ε hε =>
  ⟨0, fun _ _ => by rw [sub_self, abs_zero]; exact hε⟩

theorem tendsTo_smul (c : C) {f : Nat → C} {L : C} (hf : TendsTo f L) :
    TendsTo (fun n => c * f n) (c * L) := fun ε hε => by
  cases Classical.em (c = 0) with
  | inl hc =>
    refine ⟨0, fun n _ => ?_⟩
    dsimp only
    rw [hc, zero_mul, zero_mul, sub_self, abs_zero]; exact hε
  | inr hc =>
    have hcp : 0 < abs c := abs_pos hc
    obtain ⟨N, hN⟩ := hf (ε * R.inv (abs c)) (R.mul_pos hε (R.inv_pos hcp))
    refine ⟨N, fun n hn => ?_⟩
    have eq1 : c * f n - c * L = c * (f n - L) := by rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
    rw [eq1, abs_mul]
    have := R.mul_lt_mul_of_pos_left (hN n hn) hcp
    rwa [R.mul_comm (abs c) (ε * R.inv (abs c)), R.mul_assoc, R.mul_comm (R.inv (abs c)),
         R.mul_inv_cancel _ (R.ne_of_lt hcp).symm, R.mul_one] at this

theorem tendsTo_ofR {f : Nat → R} {L : R} (hf : R.TendsToR f L) :
    TendsTo (fun n => ofR (f n)) (ofR L) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun n hn => by rw [← ofR_sub, abs_ofR]; exact hN n hn⟩

end C

/-! ### Section 4: $\mathbb{C}^n$ (`Vec n`) and Hermitian Orthogonality -/

abbrev Vec (n : Nat) : Type := Fin n → C

def finSum {α : Type} (z : α) (add : α → α → α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => z
  | _ + 1, f => add (finSum z add (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

def vzero {n : Nat} : Vec n := fun _ => 0
def vadd {n : Nat} (u v : Vec n) : Vec n := fun j => u j + v j
def vsub {n : Nat} (u v : Vec n) : Vec n := fun j => u j - v j
def vsmul {n : Nat} (c : C) (u : Vec n) : Vec n := fun j => c * u j

def inner {n : Nat} (u v : Vec n) : C :=
  finSum 0 (· + ·) (fun j => u j * C.conj (v j))

def vecNormSq {n : Nat} (u : Vec n) : R :=
  finSum 0 (· + ·) (fun j => C.normSq (u j))

noncomputable def vecNorm {n : Nat} (u : Vec n) : R :=
  R.sqrt (vecNormSq u)

theorem finSum_C_zero {n : Nat} : finSum (0 : C) (· + ·) (fun _ : Fin n => (0 : C)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finSum; dsimp only; rw [ih, C.add_zero]

theorem finSum_C_add {n : Nat} (f g : Fin n → C) :
    finSum 0 (· + ·) (fun j => f j + g j) = finSum 0 (· + ·) f + finSum 0 (· + ·) g := by
  induction n with
  | zero => exact (C.add_zero 0).symm
  | succ n ih =>
    unfold finSum; dsimp only; rw [ih]
    rw [C.add_assoc, C.add_assoc, C.add_comm (finSum 0 (· + ·) (fun i => g i.castSucc)),
        C.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), C.add_comm (g ⟨n, Nat.lt_succ_self n⟩) (finSum 0 (· + ·) (fun i => g i.castSucc))]

theorem finSum_C_smul {n : Nat} (c : C) (f : Fin n → C) :
    finSum 0 (· + ·) (fun j => c * f j) = c * finSum 0 (· + ·) f := by
  induction n with
  | zero => exact (C.mul_zero c).symm
  | succ n ih => unfold finSum; dsimp only; rw [ih, C.left_distrib]

theorem finSum_C_conj {n : Nat} (f : Fin n → C) :
    C.conj (finSum 0 (· + ·) f) = finSum 0 (· + ·) (fun j => C.conj (f j)) := by
  induction n with
  | zero => exact C.conj_ofR 0
  | succ n ih => unfold finSum; dsimp only; rw [C.conj_add, ih]

theorem finSum_C_ofR {n : Nat} (f : Fin n → R) :
    C.ofR (finSum 0 (· + ·) f) = finSum 0 (· + ·) (fun j => C.ofR (f j)) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finSum; dsimp only; rw [C.ofR_add, ih]

theorem finSum_R_nonneg {n : Nat} (f : Fin n → R) (hf : ∀ j, 0 ≤ f j) :
    0 ≤ finSum 0 (· + ·) f := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    unfold finSum
    have := R.add_le_add (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf ⟨n, Nat.lt_succ_self n⟩)
    rwa [R.add_zero] at this

theorem finSum_R_eq_zero_iff {n : Nat} (f : Fin n → R) (hf : ∀ j, 0 ≤ f j) :
    finSum 0 (· + ·) f = 0 ↔ ∀ j, f j = 0 := by
  induction n with
  | zero => exact ⟨fun _ j => Fin.elim0 j, fun _ => rfl⟩
  | succ n ih =>
    unfold finSum
    constructor
    · intro h j
      have hnn := finSum_R_nonneg (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have ⟨h1, h2⟩ := R.add_sq_eq_zero hnn (hf ⟨n, Nat.lt_succ_self n⟩) h
      have hall := (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)).mp h1
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with
      | inl hlt => exact hall ⟨j.val, hlt⟩
      | inr heq =>
        have : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
        rw [this]; exact h2
    · intro hall
      have h1 := (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)).mpr (fun i => hall i.castSucc)
      rw [h1, hall ⟨n, Nat.lt_succ_self n⟩, R.add_zero]

theorem finSum_R_smul {n : Nat} (c : R) (f : Fin n → R) :
    finSum 0 (· + ·) (fun j => c * f j) = c * finSum 0 (· + ·) f := by
  induction n with
  | zero => exact (R.mul_zero c).symm
  | succ n ih => unfold finSum; dsimp only; rw [ih, R.left_distrib]

theorem inner_add_left {n : Nat} (u v w : Vec n) :
    inner (vadd u v) w = inner u w + inner v w := by
  unfold inner vadd
  have h : (fun j => (u j + v j) * C.conj (w j)) = (fun j => u j * C.conj (w j) + v j * C.conj (w j)) :=
    funext fun j => C.right_distrib _ _ _
  rw [h, finSum_C_add]

theorem inner_smul_left {n : Nat} (c : C) (u v : Vec n) :
    inner (vsmul c u) v = c * inner u v := by
  unfold inner vsmul
  have h : (fun j => (c * u j) * C.conj (v j)) = (fun j => c * (u j * C.conj (v j))) :=
    funext fun j => C.mul_assoc _ _ _
  rw [h, finSum_C_smul]

theorem inner_smul_right {n : Nat} (c : C) (u v : Vec n) :
    inner u (vsmul c v) = C.conj c * inner u v := by
  unfold inner vsmul
  have h : (fun j => u j * C.conj (c * v j)) = (fun j => C.conj c * (u j * C.conj (v j))) :=
    funext fun j => by rw [C.conj_mul, C.mul_comm (u j), C.mul_assoc, C.mul_comm (C.conj (v j))]
  rw [h, finSum_C_smul]

theorem inner_sub_right {n : Nat} (u v w : Vec n) :
    inner u (vsub v w) = inner u v - inner u w := by
  unfold inner vsub
  have h : (fun j => u j * C.conj (v j - w j)) = (fun j => u j * C.conj (v j) + -(u j * C.conj (w j))) :=
    funext fun j => by rw [C.conj_sub, C.sub_eq_add_neg, C.left_distrib, C.mul_neg]
  rw [h, finSum_C_add, C.sub_eq_add_neg]
  congr 1
  have hneg : (fun j => -(u j * C.conj (w j))) = (fun j => (-1 : C) * (u j * C.conj (w j))) :=
    funext fun j => by rw [C.neg_mul, C.one_mul]
  rw [hneg, finSum_C_smul, C.neg_mul, C.one_mul]

theorem inner_conj_symm {n : Nat} (u v : Vec n) :
    C.conj (inner u v) = inner v u := by
  unfold inner
  rw [finSum_C_conj]
  congr 1; funext j; rw [C.conj_mul, C.conj_conj, C.mul_comm]

theorem inner_self {n : Nat} (u : Vec n) :
    inner u u = C.ofR (vecNormSq u) := by
  unfold inner vecNormSq
  rw [finSum_C_ofR]
  congr 1; funext j; exact C.mul_conj (u j)

theorem vecNormSq_nonneg {n : Nat} (u : Vec n) : 0 ≤ vecNormSq u :=
  finSum_R_nonneg _ (fun j => C.normSq_nonneg (u j))

theorem vecNormSq_eq_zero_iff {n : Nat} (u : Vec n) : vecNormSq u = 0 ↔ u = vzero := by
  unfold vecNormSq
  rw [finSum_R_eq_zero_iff _ (fun j => C.normSq_nonneg (u j))]
  constructor
  · intro h; funext j; exact C.normSq_eq_zero.mp (h j)
  · intro h j; rw [h]; exact C.normSq_eq_zero.mpr rfl

theorem vecNormSq_pos {n : Nat} {u : Vec n} (hu : u ≠ vzero) : 0 < vecNormSq u :=
  R.lt_iff_not_le.mpr fun hle => hu ((vecNormSq_eq_zero_iff u).mp (R.le_antisymm hle (vecNormSq_nonneg u)))

theorem vecNorm_pos {n : Nat} {u : Vec n} (hu : u ≠ vzero) : 0 < vecNorm u :=
  R.sqrt_pos (vecNormSq_pos hu)

theorem vecNorm_smul {n : Nat} (c : C) (u : Vec n) :
    vecNorm (vsmul c u) = C.abs c * vecNorm u := by
  unfold vecNorm
  have hsq : vecNormSq (vsmul c u) = C.normSq c * vecNormSq u := by
    unfold vecNormSq vsmul
    have h : (fun j => C.normSq (c * u j)) = (fun j => C.normSq c * C.normSq (u j)) :=
      funext fun j => C.normSq_mul c (u j)
    rw [h, finSum_R_smul]
  rw [hsq, R.sqrt_mul (C.normSq_nonneg c) (vecNormSq_nonneg u)]
  rfl

def Parallel {n : Nat} (b1 b2 : Vec n) : Prop :=
  ∃ c : C, b2 = vsmul c b1

noncomputable def orthoVec {n : Nat} (b1 b2 : Vec n) : Vec n :=
  vsub b2 (vsmul (inner b2 b1 / C.ofR (vecNormSq b1)) b1)

noncomputable def orthoUnit {n : Nat} (b1 b2 : Vec n) : Vec n :=
  vsmul (C.ofR (R.inv (vecNorm (orthoVec b1 b2)))) (orthoVec b1 b2)

theorem orthoVec_ne_zero {n : Nat} {b1 b2 : Vec n} (hnp : ¬ Parallel b1 b2) :
    orthoVec b1 b2 ≠ vzero := by
  intro h0
  apply hnp
  refine ⟨inner b2 b1 / C.ofR (vecNormSq b1), ?_⟩
  funext j
  have hj := congrFun h0 j
  change b2 j - (inner b2 b1 / C.ofR (vecNormSq b1)) * b1 j = 0 at hj
  calc b2 j = (b2 j - (inner b2 b1 / C.ofR (vecNormSq b1)) * b1 j) + (inner b2 b1 / C.ofR (vecNormSq b1)) * b1 j :=
        (C.sub_add_cancel _ _).symm
    _ = 0 + (inner b2 b1 / C.ofR (vecNormSq b1)) * b1 j := by rw [hj]
    _ = (inner b2 b1 / C.ofR (vecNormSq b1)) * b1 j := C.zero_add _

theorem inner_b1_orthoVec {n : Nat} {b1 b2 : Vec n} (hb1 : b1 ≠ vzero) :
    inner b1 (orthoVec b1 b2) = 0 := by
  unfold orthoVec
  rw [inner_sub_right, inner_smul_right, inner_self]
  have hns : vecNormSq b1 ≠ 0 := (R.ne_of_lt (vecNormSq_pos hb1)).symm
  have hcof : C.ofR (vecNormSq b1) ≠ 0 := fun h => hns (congrArg C.re h)
  have hdiv : C.conj (inner b2 b1 / C.ofR (vecNormSq b1)) * C.ofR (vecNormSq b1) = C.conj (inner b2 b1) := by
    change C.conj (inner b2 b1 * C.inv (C.ofR (vecNormSq b1))) * C.ofR (vecNormSq b1) = C.conj (inner b2 b1)
    have hinv : C.inv (C.ofR (vecNormSq b1)) = C.ofR (R.inv (vecNormSq b1)) := by
      have hmul : C.ofR (vecNormSq b1) * C.ofR (R.inv (vecNormSq b1)) = 1 := by
        rw [← C.ofR_mul, R.mul_inv_cancel _ hns]; rfl
      calc C.inv (C.ofR (vecNormSq b1))
          = C.inv (C.ofR (vecNormSq b1)) * (C.ofR (vecNormSq b1) * C.ofR (R.inv (vecNormSq b1))) := by rw [hmul, C.mul_one]
        _ = (C.inv (C.ofR (vecNormSq b1)) * C.ofR (vecNormSq b1)) * C.ofR (R.inv (vecNormSq b1)) := by rw [← C.mul_assoc]
        _ = 1 * C.ofR (R.inv (vecNormSq b1)) := by rw [C.mul_comm (C.inv _), C.mul_inv_cancel _ hcof]
        _ = C.ofR (R.inv (vecNormSq b1)) := C.one_mul _
    rw [hinv, C.conj_mul, C.conj_ofR, C.mul_assoc, ← C.ofR_mul, R.mul_comm (R.inv _), R.mul_inv_cancel _ hns]
    exact C.mul_one _
  rw [hdiv, inner_conj_symm, C.sub_self]

theorem inner_b2_orthoVec {n : Nat} {b1 b2 : Vec n} (hb1 : b1 ≠ vzero) :
    inner b2 (orthoVec b1 b2) = C.ofR (vecNormSq (orthoVec b1 b2)) := by
  have eqb2 : b2 = vadd (orthoVec b1 b2) (vsmul (inner b2 b1 / C.ofR (vecNormSq b1)) b1) := by
    funext j; change b2 j = (b2 j - _) + _; exact (C.sub_add_cancel _ _).symm
  conv => lhs; arg 1; rw [eqb2]
  rw [inner_add_left, inner_smul_left, inner_b1_orthoVec hb1, C.mul_zero, C.add_zero, inner_self]

theorem orthoUnit_norm {n : Nat} {b1 b2 : Vec n} (hnp : ¬ Parallel b1 b2) :
    vecNorm (orthoUnit b1 b2) = 1 := by
  unfold orthoUnit
  have hm_pos : 0 < vecNorm (orthoVec b1 b2) := vecNorm_pos (orthoVec_ne_zero hnp)
  rw [vecNorm_smul, C.abs_ofR, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hm_pos)),
      R.mul_comm, R.mul_inv_cancel _ (R.ne_of_lt hm_pos).symm]

theorem inner_b1_orthoUnit {n : Nat} {b1 b2 : Vec n} (hb1 : b1 ≠ vzero) :
    inner b1 (orthoUnit b1 b2) = 0 := by
  unfold orthoUnit
  rw [inner_smul_right, inner_b1_orthoVec hb1, C.mul_zero]

theorem inner_b2_orthoUnit {n : Nat} {b1 b2 : Vec n} (hb1 : b1 ≠ vzero) (hnp : ¬ Parallel b1 b2) :
    inner b2 (orthoUnit b1 b2) = C.ofR (vecNorm (orthoVec b1 b2)) := by
  unfold orthoUnit
  rw [inner_smul_right, C.conj_ofR, inner_b2_orthoVec hb1, ← C.ofR_mul]
  congr 1
  have hm_nn : 0 ≤ vecNormSq (orthoVec b1 b2) := vecNormSq_nonneg _
  have hm_pos : 0 < vecNorm (orthoVec b1 b2) := vecNorm_pos (orthoVec_ne_zero hnp)
  have hsq : vecNormSq (orthoVec b1 b2) = vecNorm (orthoVec b1 b2) * vecNorm (orthoVec b1 b2) :=
    (R.sqrt_sq hm_nn).symm
  rw [hsq, ← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel _ (R.ne_of_lt hm_pos).symm, R.one_mul]

/-! ### Section 5: Series, Power Series, and Complex Differentiation -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def sumRangeR (a : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumRangeR a n + a n

def sumRangeC (a : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => sumRangeC a n + a n

def prodRangeR (a : Nat → R) : Nat → R
  | 0 => 1
  | n + 1 => prodRangeR a n * a n

def prodRangeC (a : Nat → C) : Nat → C
  | 0 => 1
  | n + 1 => prodRangeC a n * a n

theorem sumRangeR_zero (a : Nat → R) : sumRangeR a 0 = 0 := rfl
theorem sumRangeR_succ (a : Nat → R) (n : Nat) : sumRangeR a (n + 1) = sumRangeR a n + a n := rfl
theorem sumRangeC_zero (a : Nat → C) : sumRangeC a 0 = 0 := rfl
theorem sumRangeC_succ (a : Nat → C) (n : Nat) : sumRangeC a (n + 1) = sumRangeC a n + a n := rfl

theorem R.pow_mul_distrib (a b : R) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => exact (R.one_mul 1).symm
  | succ k ih =>
    rw [R.pow_succ, ih, R.pow_succ, R.pow_succ, R.mul_assoc, ← R.mul_assoc (b ^ k),
        R.mul_comm (b ^ k) a, R.mul_assoc a, ← R.mul_assoc]

theorem sumRangeR_nonneg {a : Nat → R} (ha : ∀ k, 0 ≤ a k) (N : Nat) : 0 ≤ sumRangeR a N := by
  induction N with
  | zero => exact R.le_refl 0
  | succ n ih =>
    rw [sumRangeR_succ]
    have := R.add_le_add ih (ha n); rwa [R.add_zero] at this

theorem sumRangeR_mono {a : Nat → R} (ha : ∀ k, 0 ≤ a k) (N : Nat) :
    sumRangeR a N ≤ sumRangeR a (N + 1) := by
  rw [sumRangeR_succ]
  have := R.add_le_add_right (ha N) (sumRangeR a N)
  rwa [R.zero_add, R.add_comm (a N)] at this

theorem sumRangeR_mono_le {a : Nat → R} (ha : ∀ k, 0 ≤ a k) {m n : Nat} (hmn : m ≤ n) :
    sumRangeR a m ≤ sumRangeR a n := by
  induction hmn with
  | refl => exact R.le_refl _
  | step _ ih => exact R.le_trans ih (sumRangeR_mono ha _)

theorem sumRangeR_le_sumRangeR {a b : Nat → R} (h : ∀ k, a k ≤ b k) (N : Nat) :
    sumRangeR a N ≤ sumRangeR b N := by
  induction N with
  | zero => exact R.le_refl 0
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ]; exact R.add_le_add ih (h n)

theorem sumRangeR_smul (c : R) (a : Nat → R) (N : Nat) :
    sumRangeR (fun k => c * a k) N = c * sumRangeR a N := by
  induction N with
  | zero => exact (R.mul_zero c).symm
  | succ n ih => rw [sumRangeR_succ, sumRangeR_succ, ih, R.left_distrib]

theorem sumRangeC_add (a b : Nat → C) (N : Nat) :
    sumRangeC (fun k => a k + b k) N = sumRangeC a N + sumRangeC b N := by
  induction N with
  | zero => exact (C.add_zero 0).symm
  | succ n ih =>
    rw [sumRangeC_succ, sumRangeC_succ, sumRangeC_succ, ih]
    rw [C.add_assoc, C.add_assoc, C.add_comm (sumRangeC b n), C.add_assoc (a n),
        C.add_comm (b n) (sumRangeC b n)]

theorem sumRangeC_smul (c : C) (a : Nat → C) (N : Nat) :
    sumRangeC (fun k => c * a k) N = c * sumRangeC a N := by
  induction N with
  | zero => exact (C.mul_zero c).symm
  | succ n ih => rw [sumRangeC_succ, sumRangeC_succ, ih, C.left_distrib]

theorem abs_sumRangeC_sub_le {a : Nat → C} {b : Nat → R}
    (hab : ∀ k, C.abs (a k) ≤ b k) {m n : Nat} (hmn : m ≤ n) :
    C.abs (sumRangeC a n - sumRangeC a m) ≤ sumRangeR b n - sumRangeR b m := by
  induction hmn with
  | refl => rw [C.sub_self, C.abs_zero, R.sub_self]; exact R.le_refl 0
  | @step k hmk ih =>
    rw [sumRangeC_succ, sumRangeR_succ]
    have eqc : (sumRangeC a k + a k) - sumRangeC a m = (sumRangeC a k - sumRangeC a m) + a k := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc, C.add_comm (a k), ← C.add_assoc]
    have eqr : (sumRangeR b k + b k) - sumRangeR b m = (sumRangeR b k - sumRangeR b m) + b k := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (b k), ← R.add_assoc]
    rw [eqc, eqr]
    exact R.le_trans (C.abs_add_le _ _) (R.add_le_add ih (hab k))

theorem abs_sumRangeC_le {a : Nat → C} {b : Nat → R}
    (hab : ∀ k, C.abs (a k) ≤ b k) (N : Nat) :
    C.abs (sumRangeC a N) ≤ sumRangeR b N := by
  have := abs_sumRangeC_sub_le hab (Nat.zero_le N)
  change C.abs (sumRangeC a N - 0) ≤ sumRangeR b N - 0 at this
  rwa [C.sub_zero, R.sub_zero] at this

theorem hasSum_of_abs_le {a : Nat → C} {b : Nat → R} (hb_nn : ∀ k, 0 ≤ b k)
    (hab : ∀ k, C.abs (a k) ≤ b k) (B : R) (hbdd : ∀ N, sumRangeR b N ≤ B) :
    ∃ L : C, C.TendsTo (sumRangeC a) L ∧ C.abs L ≤ B := by
  obtain ⟨S, hS_lim, _, _⟩ := R.monotone_bdd_converges (sumRangeR b) (sumRangeR_mono hb_nn) B hbdd
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      C.abs (sumRangeC a m - sumRangeC a n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hS_lim (ε / 2) (R.half_pos hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hdiff : R.abs (sumRangeR b m - sumRangeR b n) < ε := by
      rw [← R.sub_add_sub_cancel (sumRangeR b m) S (sumRangeR b n)]
      have h1 := hN m hm
      have h2 := hN n hn; rw [R.abs_sub_comm] at h2
      have hsum := R.add_lt_add h1 h2; rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt (R.abs_add_le _ _) hsum
    cases Nat.le_total m n with
    | inl hmn =>
      rw [C.abs_sub_comm]
      have h1 := abs_sumRangeC_sub_le hab hmn
      have h2 : sumRangeR b n - sumRangeR b m ≤ R.abs (sumRangeR b m - sumRangeR b n) := by
        rw [R.abs_sub_comm]; exact R.le_abs_self _
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) hdiff
    | inr hnm =>
      have h1 := abs_sumRangeC_sub_le hab hnm
      have h2 : sumRangeR b m - sumRangeR b n ≤ R.abs (sumRangeR b m - sumRangeR b n) := R.le_abs_self _
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) hdiff
  obtain ⟨L, hL⟩ := C.cauchy_converges (sumRangeC a) hcauchy
  refine ⟨L, hL, ?_⟩
  apply Classical.byContradiction; intro hgt
  have hlt : B < C.abs L := R.lt_iff_not_le.mpr hgt
  have hpos : 0 < C.abs L - B := by have := R.add_lt_add_right hlt (-B); rwa [R.add_neg_cancel] at this
  obtain ⟨N, hN⟩ := hL (C.abs L - B) hpos
  have h1 := hN N (Nat.le_refl N)
  have htri : C.abs L ≤ C.abs (sumRangeC a N) + C.abs (sumRangeC a N - L) := by
    have eq1 : L = sumRangeC a N + (L - sumRangeC a N) := (C.sub_add_cancel _ _).symm |> fun h => by rwa [C.add_comm] at h
    conv => lhs; rw [eq1]
    rw [C.abs_sub_comm (sumRangeC a N) L]
    exact C.abs_add_le _ _
  have h2 : C.abs (sumRangeC a N) ≤ B := R.le_trans (abs_sumRangeC_le hab N) (hbdd N)
  have h3 : C.abs (sumRangeC a N) + C.abs (sumRangeC a N - L) < B + (C.abs L - B) :=
    R.lt_of_le_of_lt (R.add_le_add_right h2 _) (by rw [R.add_comm B, R.add_comm B]; exact R.add_lt_add_right h1 B)
  rw [R.add_comm B, R.sub_add_cancel] at h3
  exact R.lt_irrefl _ (R.lt_of_le_of_lt htri h3)

theorem sumRangeR_geom_half (N : Nat) :
    sumRangeR (fun k => R.inv (R.ofNat (2 ^ k))) N ≤ 2 := by
  have h : ∀ n : Nat, sumRangeR (fun k => R.inv (R.ofNat (2 ^ k))) (n + 1) + R.inv (R.ofNat (2 ^ n)) = 2 := by
    intro n; induction n with
    | zero =>
      unfold sumRangeR; unfold sumRangeR
      rw [R.zero_add]
      have h1 : (R.ofNat (2 ^ 0) : R) = 1 := rfl
      rw [h1]
      have hi1 : R.inv 1 = 1 := by calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel 1 (R.ne_of_lt R.zero_lt_one).symm
      rw [hi1]; rfl
    | succ n ih =>
      unfold sumRangeR
      have h2pos : (0 : R) < R.ofNat (2 ^ n) := R.ofNat_pos (Nat.pow_pos (by omega))
      have hpow : R.ofNat (2 ^ (n + 1)) = R.ofNat (2 ^ n) * 2 := by rw [Nat.pow_succ, R.ofNat_mul]; rfl
      have hhalf : R.inv (R.ofNat (2 ^ (n + 1))) + R.inv (R.ofNat (2 ^ (n + 1))) = R.inv (R.ofNat (2 ^ n)) := by
        rw [hpow, R.inv_mul_eq (R.ne_of_lt h2pos).symm (R.ne_of_lt R.zero_lt_two).symm]
        exact R.half_add_half _
      rw [R.add_assoc, hhalf]
      exact ih
  cases N with
  | zero => exact R.le_of_lt R.zero_lt_two
  | succ n =>
    have hnn : 0 ≤ R.inv (R.ofNat (2 ^ n)) := R.le_of_lt (R.inv_pos (R.ofNat_pos (Nat.pow_pos (by omega))))
    have := R.add_le_add_right hnn (sumRangeR (fun k => R.inv (R.ofNat (2 ^ k))) (n + 1))
    rw [R.zero_add, R.add_comm, h n] at this
    exact this

theorem sumRangeR_shift (a : Nat → R) (K M : Nat) :
    sumRangeR a (K + M) = sumRangeR a K + sumRangeR (fun r => a (K + r)) M := by
  induction M with
  | zero => rw [sumRangeR_zero, Nat.add_zero, R.add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, sumRangeR_succ, sumRangeR_succ, ih, R.add_assoc]

theorem expSeries_bdd (A : R) (hA : 0 ≤ A) :
    ∃ B : R, 0 ≤ B ∧ ∀ N : Nat, sumRangeR (fun k => A ^ k * R.inv (R.ofNat (fact k))) N ≤ B := by
  obtain ⟨K, hK⟩ := R.archimedean (2 * A)
  let term : Nat → R := fun k => A ^ k * R.inv (R.ofNat (fact k))
  have hterm_nn : ∀ k, 0 ≤ term k := fun k =>
    R.mul_nonneg (R.pow_nonneg hA k) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k))))
  have htail : ∀ r : Nat, term (K + r) ≤ term K * R.inv (R.ofNat (2 ^ r)) := by
    intro r; induction r with
    | zero =>
      rw [Nat.add_zero]
      have h1 : (R.ofNat (2 ^ 0) : R) = 1 := rfl
      rw [h1]
      have hi1 : R.inv 1 = 1 := by calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel 1 (R.ne_of_lt R.zero_lt_one).symm
      rw [hi1, R.mul_one]; exact R.le_refl _
    | succ r ih =>
      rw [← Nat.add_assoc]
      have hratio : A * R.inv (R.ofNat (K + r + 1)) ≤ R.inv 2 := by
        have hpos : (0 : R) < R.ofNat (K + r + 1) := R.ofNat_pos (by omega)
        have h2A_le : 2 * A ≤ R.ofNat (K + r + 1) :=
          R.le_trans (R.le_of_lt hK) (R.ofNat_le_ofNat (by omega))
        have h1 := R.mul_le_mul_of_nonneg_left h2A_le (R.le_of_lt (R.inv_pos hpos))
        rw [R.mul_comm (R.inv _) (R.ofNat (K + r + 1)), R.mul_inv_cancel _ (R.ne_of_lt hpos).symm] at h1
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt (R.inv_pos R.zero_lt_two))
        rw [R.mul_one] at h2
        have eq1 : R.inv 2 * (R.inv (R.ofNat (K + r + 1)) * (2 * A)) = A * R.inv (R.ofNat (K + r + 1)) := by
          rw [R.mul_comm (R.inv (R.ofNat (K + r + 1))), ← R.mul_assoc (R.inv 2), ← R.mul_assoc (R.inv 2),
              R.mul_comm (R.inv 2) 2, R.mul_inv_cancel 2 (R.ne_of_lt R.zero_lt_two).symm, R.one_mul]
        rwa [eq1] at h2
      have hstep : term (K + r + 1) = term (K + r) * (A * R.inv (R.ofNat (K + r + 1))) := by
        dsimp only [term]
        rw [R.pow_succ, fact, R.ofNat_mul,
            R.inv_mul_eq (R.ne_of_lt (R.ofNat_pos (Nat.succ_pos _))).symm (R.ne_of_lt (R.ofNat_pos (fact_pos _))).symm]
        rw [R.mul_assoc (A ^ (K + r)), R.mul_assoc (A ^ (K + r)),
            R.mul_comm (R.inv (R.ofNat (fact (K + r)))) (A * R.inv (R.ofNat (K + r + 1))),
            R.mul_assoc A, R.mul_comm (R.inv (R.ofNat (K + r + 1)))]
      rw [hstep]
      have h1 : term (K + r) * (A * R.inv (R.ofNat (K + r + 1))) ≤
          (term K * R.inv (R.ofNat (2 ^ r))) * R.inv 2 :=
        R.mul_le_mul ih hratio
          (R.mul_nonneg hA (R.le_of_lt (R.inv_pos (R.ofNat_pos (by omega)))))
          (R.mul_nonneg (hterm_nn K) (R.le_of_lt (R.inv_pos (R.ofNat_pos (Nat.pow_pos (by omega))))))
      have hpow : R.inv (R.ofNat (2 ^ r)) * R.inv 2 = R.inv (R.ofNat (2 ^ (r + 1))) := by
        have h2pos : (0 : R) < R.ofNat (2 ^ r) := R.ofNat_pos (Nat.pow_pos (by omega))
        rw [Nat.pow_succ, R.ofNat_mul]
        change R.inv (R.ofNat (2 ^ r)) * R.inv (R.ofNat 2) = R.inv (R.ofNat (2 ^ r) * R.ofNat 2)
        exact (R.inv_mul_eq (R.ne_of_lt h2pos).symm (R.ne_of_lt R.zero_lt_two).symm).symm
      rw [R.mul_assoc (term K), hpow] at h1
      exact h1
  let B := sumRangeR term K + 2 * term K
  have hB_nn : 0 ≤ B := by
    have := R.add_le_add (sumRangeR_nonneg hterm_nn K) (R.mul_nonneg (R.le_of_lt R.zero_lt_two) (hterm_nn K))
    rwa [R.add_zero] at this
  refine ⟨B, hB_nn, fun N => ?_⟩
  cases Nat.le_total N K with
  | inl hle =>
    have h1 : sumRangeR term N ≤ sumRangeR term K := sumRangeR_mono_le hterm_nn hle
    have h2 : 0 ≤ 2 * term K := R.mul_nonneg (R.le_of_lt R.zero_lt_two) (hterm_nn K)
    exact R.le_trans h1 (by have := R.add_le_add_right h2 (sumRangeR term K); rwa [R.zero_add, R.add_comm] at this)
  | inr hge =>
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [sumRangeR_shift]
    have hsum_le : sumRangeR (fun r => term (K + r)) M ≤ sumRangeR (fun r => term K * R.inv (R.ofNat (2 ^ r))) M :=
      sumRangeR_le_sumRangeR htail M
    rw [sumRangeR_smul] at hsum_le
    have h2 : term K * sumRangeR (fun r => R.inv (R.ofNat (2 ^ r))) M ≤ 2 * term K := by
      rw [R.mul_comm 2 (term K)]
      exact R.mul_le_mul_of_nonneg_left (sumRangeR_geom_half M) (hterm_nn K)
    exact R.add_le_add (R.le_refl _) (R.le_trans hsum_le h2)

def ExpBound (c : Nat → C) (M C₀ : R) : Prop :=
  0 ≤ M ∧ 0 ≤ C₀ ∧ ∀ k : Nat, C.abs (c k) ≤ M * C₀ ^ k * R.inv (R.ofNat (fact k))

theorem exists_powerSeries_sum (c : Nat → C) {M C₀ : R} (hc : ExpBound c M C₀) (w : C) :
    ∃ L : C, C.TendsTo (sumRangeC (fun k => c k * w ^ k)) L := by
  obtain ⟨hM, hC0, hck⟩ := hc
  obtain ⟨B, hB_nn, hB⟩ := expSeries_bdd (C₀ * C.abs w) (R.mul_nonneg hC0 (C.abs_nonneg w))
  have hab : ∀ k, C.abs (c k * w ^ k) ≤ M * ((C₀ * C.abs w) ^ k * R.inv (R.ofNat (fact k))) := by
    intro k
    rw [C.abs_mul, C.abs_pow]
    have hpow : (C₀ * C.abs w) ^ k = C₀ ^ k * (C.abs w) ^ k := by
      induction k with
      | zero => exact (R.one_mul 1).symm
      | succ k ih =>
        rw [R.pow_succ, ih, R.pow_succ, R.pow_succ, R.mul_assoc, ← R.mul_assoc ((C.abs w) ^ k),
            R.mul_comm ((C.abs w) ^ k) C₀, R.mul_assoc C₀, ← R.mul_assoc]
    rw [hpow]
    have h1 := R.mul_le_mul (hck k) (R.le_refl ((C.abs w) ^ k)) (R.pow_nonneg (C.abs_nonneg w) k)
      (R.mul_nonneg (R.mul_nonneg hM (R.pow_nonneg hC0 k)) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))))
    have eq1 : M * C₀ ^ k * R.inv (R.ofNat (fact k)) * (C.abs w) ^ k =
        M * (C₀ ^ k * (C.abs w) ^ k * R.inv (R.ofNat (fact k))) := by
      rw [R.mul_assoc M (C₀ ^ k), R.mul_assoc M (C₀ ^ k * R.inv (R.ofNat (fact k))),
          R.mul_assoc (C₀ ^ k), R.mul_comm (R.inv (R.ofNat (fact k))) ((C.abs w) ^ k),
          ← R.mul_assoc (C₀ ^ k)]
    rwa [eq1] at h1
  have hb_nn : ∀ k, 0 ≤ M * ((C₀ * C.abs w) ^ k * R.inv (R.ofNat (fact k))) := fun k =>
    R.mul_nonneg hM (R.mul_nonneg (R.pow_nonneg (R.mul_nonneg hC0 (C.abs_nonneg w)) k)
      (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))))
  have hbdd : ∀ N, sumRangeR (fun k => M * ((C₀ * C.abs w) ^ k * R.inv (R.ofNat (fact k)))) N ≤ M * B := by
    intro N; rw [sumRangeR_smul]; exact R.mul_le_mul_of_nonneg_left (hB N) hM
  obtain ⟨L, hL, _⟩ := hasSum_of_abs_le hb_nn hab (M * B) hbdd
  exact ⟨L, hL⟩

noncomputable def evalPS (c : Nat → C) (h : ∃ M C₀, ExpBound c M C₀) (w : C) : C :=
  Classical.choose (exists_powerSeries_sum c (Classical.choose_spec (Classical.choose_spec h)) w)

theorem evalPS_tendsTo (c : Nat → C) (h : ∃ M C₀, ExpBound c M C₀) (w : C) :
    C.TendsTo (sumRangeC (fun k => c k * w ^ k)) (evalPS c h w) :=
  Classical.choose_spec (exists_powerSeries_sum c (Classical.choose_spec (Classical.choose_spec h)) w)

def derivCoeff (c : Nat → C) (k : Nat) : C :=
  C.ofNat (k + 1) * c (k + 1)

theorem expBound_derivCoeff {c : Nat → C} {M C₀ : R} (hc : ExpBound c M C₀) :
    ExpBound (derivCoeff c) (M * C₀) C₀ := by
  obtain ⟨hM, hC0, hck⟩ := hc
  refine ⟨R.mul_nonneg hM hC0, hC0, fun k => ?_⟩
  unfold derivCoeff
  rw [C.abs_mul, C.ofNat, C.abs_ofR, R.abs_of_nonneg (R.ofNat_nonneg (k + 1))]
  have h1 := R.mul_le_mul_of_nonneg_left (hck (k + 1)) (R.ofNat_nonneg (k + 1))
  have hkp : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
  have hfp : (0 : R) < R.ofNat (fact k) := R.ofNat_pos (fact_pos k)
  have eq1 : R.ofNat (k + 1) * (M * C₀ ^ (k + 1) * R.inv (R.ofNat (fact (k + 1)))) =
      (M * C₀) * C₀ ^ k * R.inv (R.ofNat (fact k)) := by
    rw [R.pow_succ, fact, R.ofNat_mul,
        R.inv_mul_eq (R.ne_of_lt hkp).symm (R.ne_of_lt hfp).symm]
    calc R.ofNat (k + 1) * (M * (C₀ ^ k * C₀) * (R.inv (R.ofNat (k + 1)) * R.inv (R.ofNat (fact k))))
        = (R.ofNat (k + 1) * R.inv (R.ofNat (k + 1))) * (M * (C₀ ^ k * C₀) * R.inv (R.ofNat (fact k))) := by
            rw [← R.mul_assoc (M * (C₀ ^ k * C₀)), R.mul_comm (M * (C₀ ^ k * C₀)) (R.inv (R.ofNat (k + 1))),
                R.mul_assoc (R.inv (R.ofNat (k + 1))), ← R.mul_assoc (R.ofNat (k + 1))]
      _ = 1 * (M * (C₀ ^ k * C₀) * R.inv (R.ofNat (fact k))) := by
            rw [R.mul_inv_cancel _ (R.ne_of_lt hkp).symm]
      _ = (M * C₀) * C₀ ^ k * R.inv (R.ofNat (fact k)) := by
            rw [R.one_mul, R.mul_comm (C₀ ^ k) C₀, ← R.mul_assoc M C₀]
  rwa [eq1] at h1

theorem expBound_derivCoeff_ex {c : Nat → C} (h : ∃ M C₀, ExpBound c M C₀) :
    ∃ M' C₀', ExpBound (derivCoeff c) M' C₀' := by
  obtain ⟨M, C₀, hc⟩ := h
  exact ⟨M * C₀, C₀, expBound_derivCoeff hc⟩

/-! #### Complex Differentiability (`HasComplexDerivAt`) -/

def HasComplexDerivAt (g : C → C) (g' : C) (t₀ : C) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ t : C, 0 < C.abs (t - t₀) → C.abs (t - t₀) < δ →
      C.abs ((g t - g t₀) / (t - t₀) - g') < ε

theorem hasComplexDerivAt_unique {g : C → C} {d1 d2 t₀ : C}
    (h1 : HasComplexDerivAt g d1 t₀) (h2 : HasComplexDerivAt g d2 t₀) : d1 = d2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < C.abs (d1 - d2) := C.abs_pos (fun h0 => hne (by
    calc d1 = (d1 - d2) + d2 := (C.sub_add_cancel _ _).symm
      _ = 0 + d2 := by rw [h0]
      _ = d2 := C.zero_add _))
  obtain ⟨δ1, hδ1, hd1⟩ := h1 (C.abs (d1 - d2) / 2) (R.half_pos hpos)
  obtain ⟨δ2, hδ2, hd2⟩ := h2 (C.abs (d1 - d2) / 2) (R.half_pos hpos)
  let δ := open Classical in if δ1 ≤ δ2 then δ1 else δ2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact hδ1
    · exact hδ2
  have hδ_le1 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact R.le_refl _
    · next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδ_le2 : δ ≤ δ2 := by
    dsimp only [δ]; split
    · next h => exact h
    · exact R.le_refl _
  let t : C := t₀ + C.ofR (δ / 2)
  have ht_sub : t - t₀ = C.ofR (δ / 2) := by
    dsimp only [t]; rw [C.add_comm, C.add_sub_cancel]
  have ht_abs : C.abs (t - t₀) = δ / 2 := by
    rw [ht_sub, C.abs_ofR, R.abs_of_nonneg (R.le_of_lt (R.half_pos hδ_pos))]
  have ht_pos : 0 < C.abs (t - t₀) := by rw [ht_abs]; exact R.half_pos hδ_pos
  have ht_lt : C.abs (t - t₀) < δ := by
    rw [ht_abs]; have := R.add_lt_add_right (R.half_pos hδ_pos) (δ / 2)
    rwa [R.zero_add, R.half_add_half] at this
  have e1 := hd1 t ht_pos (R.lt_of_lt_of_le ht_lt hδ_le1)
  have e2 := hd2 t ht_pos (R.lt_of_lt_of_le ht_lt hδ_le2)
  let q := (g t - g t₀) / (t - t₀)
  have htri : C.abs (d1 - d2) ≤ C.abs (q - d1) + C.abs (q - d2) := by
    rw [← C.sub_add_sub_cancel d1 q d2, C.abs_sub_comm q d1]; exact C.abs_add_le _ _
  have hsum := R.add_lt_add e1 e2; rw [R.half_add_half] at hsum
  exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hsum)

theorem hasComplexDerivAt_const (c t₀ : C) : HasComplexDerivAt (fun _ => c) 0 t₀ := fun ε hε =>
  ⟨1, R.zero_lt_one, fun t _ _ => by
    change C.abs ((c - c) * C.inv (t - t₀) - 0) < ε
    rw [C.sub_self, C.zero_mul, C.sub_zero, C.abs_zero]; exact hε⟩

theorem hasComplexDerivAt_id (t₀ : C) : HasComplexDerivAt (fun t => t) 1 t₀ := fun ε hε =>
  ⟨1, R.zero_lt_one, fun t ht _ => by
    have hnz : t - t₀ ≠ 0 := fun h0 => by rw [h0, C.abs_zero] at ht; exact R.lt_irrefl 0 ht
    change C.abs ((t - t₀) * C.inv (t - t₀) - 1) < ε
    rw [C.mul_inv_cancel _ hnz, C.sub_self, C.abs_zero]; exact hε⟩

theorem hasComplexDerivAt_add {f g : C → C} {f' g' t₀ : C}
    (hf : HasComplexDerivAt f f' t₀) (hg : HasComplexDerivAt g g' t₀) :
    HasComplexDerivAt (fun t => f t + g t) (f' + g') t₀ := fun ε hε => by
  obtain ⟨δ1, hδ1, hd1⟩ := hf (ε / 2) (R.half_pos hε)
  obtain ⟨δ2, hδ2, hd2⟩ := hg (ε / 2) (R.half_pos hε)
  let δ := open Classical in if δ1 ≤ δ2 then δ1 else δ2
  have hδ_pos : 0 < δ := by dsimp only [δ]; split; exact hδ1; exact hδ2
  have hδ_le1 : δ ≤ δ1 := by dsimp only [δ]; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδ_le2 : δ ≤ δ2 := by dsimp only [δ]; split; (next h => exact h); exact R.le_refl _
  refine ⟨δ, hδ_pos, fun t ht hlt => ?_⟩
  have e1 := hd1 t ht (R.lt_of_lt_of_le hlt hδ_le1)
  have e2 := hd2 t ht (R.lt_of_lt_of_le hlt hδ_le2)
  have eq1 : ((f t + g t) - (f t₀ + g t₀)) / (t - t₀) - (f' + g') =
      ((f t - f t₀) / (t - t₀) - f') + ((g t - g t₀) / (t - t₀) - g') := by
    change ((f t + g t) - (f t₀ + g t₀)) * C.inv (t - t₀) - (f' + g') =
           ((f t - f t₀) * C.inv (t - t₀) - f') + ((g t - g t₀) * C.inv (t - t₀) - g')
    have hsub : (f t + g t) - (f t₀ + g t₀) = (f t - f t₀) + (g t - g t₀) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add,
          C.add_assoc (f t), C.add_comm (g t) (-f t₀ + -g t₀), C.add_assoc (-f t₀),
          C.add_comm (-g t₀) (g t), ← C.add_assoc (f t)]
    rw [hsub, C.right_distrib]
    let X := (f t - f t₀) * C.inv (t - t₀)
    let Y := (g t - g t₀) * C.inv (t - t₀)
    change (X + Y) - (f' + g') = (X - f') + (Y - g')
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add,
        C.add_assoc X, C.add_comm Y (-f' + -g'), C.add_assoc (-f'), C.add_comm (-g') Y, ← C.add_assoc X]
  rw [eq1]
  have hsum := R.add_lt_add e1 e2; rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt (C.abs_add_le _ _) hsum

theorem hasComplexDerivAt_smul (c : C) {g : C → C} {g' t₀ : C}
    (hg : HasComplexDerivAt g g' t₀) :
    HasComplexDerivAt (fun t => c * g t) (c * g') t₀ := fun ε hε => by
  cases Classical.em (c = 0) with
  | inl hc =>
    refine ⟨1, R.zero_lt_one, fun t _ _ => ?_⟩
    change C.abs ((c * g t - c * g t₀) * C.inv (t - t₀) - c * g') < ε
    rw [hc, C.zero_mul, C.zero_mul, C.zero_mul, C.sub_self, C.zero_mul, C.sub_self, C.abs_zero]; exact hε
  | inr hc =>
    have hcp : 0 < C.abs c := C.abs_pos hc
    obtain ⟨δ, hδ, hd⟩ := hg (ε * R.inv (C.abs c)) (R.mul_pos hε (R.inv_pos hcp))
    refine ⟨δ, hδ, fun t ht hlt => ?_⟩
    have eq1 : (c * g t - c * g t₀) / (t - t₀) - c * g' = c * ((g t - g t₀) / (t - t₀) - g') := by
      change (c * g t - c * g t₀) * C.inv (t - t₀) - c * g' = c * ((g t - g t₀) * C.inv (t - t₀) - g')
      have hs : c * g t - c * g t₀ = c * (g t - g t₀) := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib, C.mul_neg]
      rw [hs, C.mul_assoc c]
      let X := (g t - g t₀) * C.inv (t - t₀)
      change c * X - c * g' = c * (X - g')
      rw [C.sub_eq_add_neg X, C.left_distrib, C.mul_neg, C.sub_eq_add_neg]
    rw [eq1, C.abs_mul]
    have := R.mul_lt_mul_of_pos_left (hd t ht hlt) hcp
    rwa [R.mul_comm (C.abs c) (ε * R.inv (C.abs c)), R.mul_assoc, R.mul_comm (R.inv (C.abs c)),
         R.mul_inv_cancel _ (R.ne_of_lt hcp).symm, R.mul_one] at this

theorem hasComplexDerivAt_mul_linear (t₁ : C) {q : C → C} {q' t₀ : C}
    (hq : HasComplexDerivAt q q' t₀) :
    HasComplexDerivAt (fun t => (t - t₁) * q t) (q t₀ + (t₀ - t₁) * q') t₀ := fun ε hε => by
  have h1 : 0 < C.abs (t₀ - t₁) + 1 := R.lt_of_le_of_lt (C.abs_nonneg _) (by
    have := R.add_lt_add_right R.zero_lt_one (C.abs (t₀ - t₁)); rwa [R.zero_add, R.add_comm 1] at this)
  have h2 : 0 < C.abs q' + 1 := R.lt_of_le_of_lt (C.abs_nonneg _) (by
    have := R.add_lt_add_right R.zero_lt_one (C.abs q'); rwa [R.zero_add, R.add_comm 1] at this)
  obtain ⟨δ1, hδ1, hd1⟩ := hq ((ε / 2) * R.inv (C.abs (t₀ - t₁) + 1)) (R.mul_pos (R.half_pos hε) (R.inv_pos h1))
  let δ2 := (ε / 2) * R.inv (C.abs q' + 1)
  have hδ2 : 0 < δ2 := R.mul_pos (R.half_pos hε) (R.inv_pos h2)
  let δ3 := open Classical in if δ1 ≤ δ2 then δ1 else δ2
  let δ := open Classical in if δ3 ≤ 1 then δ3 else 1
  have hδ3_pos : 0 < δ3 := by dsimp only [δ3]; split; exact hδ1; exact hδ2
  have hδ_pos : 0 < δ := by dsimp only [δ]; split; exact hδ3_pos; exact R.zero_lt_one
  have hδ_le3 : δ ≤ δ3 := by dsimp only [δ]; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδ_le1 : δ ≤ δ1 := R.le_trans hδ_le3 (by dsimp only [δ3]; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h))
  have hδ_le2 : δ ≤ δ2 := R.le_trans hδ_le3 (by dsimp only [δ3]; split; (next h => exact h); exact R.le_refl _)
  have hδ_le_one : δ ≤ 1 := by dsimp only [δ]; split; (next h => exact h); exact R.le_refl _
  refine ⟨δ, hδ_pos, fun t ht hlt => ?_⟩
  have hnz : t - t₀ ≠ 0 := fun h0 => by rw [h0, C.abs_zero] at ht; exact R.lt_irrefl 0 ht
  have eq_id : ((t - t₁) * q t - (t₀ - t₁) * q t₀) / (t - t₀) - (q t₀ + (t₀ - t₁) * q') =
      ((t - t₁) * ((q t - q t₀) / (t - t₀) - q')) + (t - t₀) * q' := by
    have hnum : (t - t₁) * q t - (t₀ - t₁) * q t₀ = (t - t₁) * (q t - q t₀) + (t - t₀) * q t₀ := by
      have ht_split : t - t₁ = (t - t₀) + (t₀ - t₁) := (C.sub_add_sub_cancel t t₀ t₁).symm
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg (q t), C.left_distrib (t - t₁), C.mul_neg]
      conv => rhs; arg 1; arg 2; rw [ht_split]
      rw [C.right_distrib (t - t₀) (t₀ - t₁) (q t₀), C.neg_add,
          C.add_assoc ((t - t₁) * q t), C.add_assoc (-((t - t₀) * q t₀)),
          C.add_comm (-((t₀ - t₁) * q t₀)), ← C.add_assoc (-((t - t₀) * q t₀)),
          C.add_comm (-((t - t₀) * q t₀)), C.add_neg_cancel, C.zero_add]
    change ((t - t₁) * q t - (t₀ - t₁) * q t₀) * C.inv (t - t₀) - (q t₀ + (t₀ - t₁) * q') =
           (t - t₁) * ((q t - q t₀) * C.inv (t - t₀) - q') + (t - t₀) * q'
    rw [hnum, C.right_distrib, C.mul_assoc (t - t₁),
        C.mul_comm (t - t₀) (q t₀), C.mul_assoc (q t₀), C.mul_inv_cancel _ hnz, C.mul_one]
    have ht_split : t - t₁ = (t - t₀) + (t₀ - t₁) := (C.sub_add_sub_cancel t t₀ t₁).symm
    let Q := (q t - q t₀) * C.inv (t - t₀)
    change ((t - t₁) * Q + q t₀) - (q t₀ + (t₀ - t₁) * q') = (t - t₁) * (Q - q') + (t - t₀) * q'
    rw [C.sub_eq_add_neg ((t - t₁) * Q + q t₀), C.sub_eq_add_neg Q, C.neg_add, C.left_distrib (t - t₁), C.mul_neg]
    conv => rhs; arg 1; arg 2; rw [ht_split]
    rw [C.right_distrib (t - t₀) (t₀ - t₁) q', C.neg_add,
        C.add_assoc ((t - t₁) * Q), ← C.add_assoc (q t₀) (-q t₀), C.add_neg_cancel, C.zero_add,
        C.add_assoc ((t - t₁) * Q), C.add_assoc (-((t - t₀) * q')),
        C.add_comm (-((t₀ - t₁) * q')) ((t - t₀) * q'), ← C.add_assoc (-((t - t₀) * q')),
        C.add_comm (-((t - t₀) * q')), C.add_neg_cancel, C.zero_add]
  rw [eq_id]
  have ht1_le : C.abs (t - t₁) ≤ C.abs (t₀ - t₁) + 1 := by
    rw [← C.sub_add_sub_cancel t t₀ t₁]
    have := R.add_le_add (R.le_of_lt (R.lt_of_lt_of_le hlt hδ_le_one)) (R.le_refl (C.abs (t₀ - t₁)))
    rw [R.add_comm 1] at this
    exact R.le_trans (C.abs_add_le _ _) this
  have hterm1 : C.abs ((t - t₁) * ((q t - q t₀) / (t - t₀) - q')) < ε / 2 := by
    rw [C.abs_mul]
    have hq_lt := hd1 t ht (R.lt_of_lt_of_le hlt hδ_le1)
    have m1 := R.mul_le_mul ht1_le (R.le_refl (C.abs ((q t - q t₀) / (t - t₀) - q'))) (C.abs_nonneg _) (R.le_of_lt h1)
    have m2 := R.mul_lt_mul_of_pos_left hq_lt h1
    rw [R.mul_comm (C.abs (t₀ - t₁) + 1) ((ε / 2) * R.inv (C.abs (t₀ - t₁) + 1)), R.mul_assoc,
        R.mul_comm (R.inv _), R.mul_inv_cancel _ (R.ne_of_lt h1).symm, R.mul_one] at m2
    exact R.lt_of_le_of_lt m1 m2
  have hterm2 : C.abs ((t - t₀) * q') < ε / 2 := by
    rw [C.abs_mul]
    have hq_le : C.abs q' ≤ C.abs q' + 1 := by
      have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) (C.abs q'); rwa [R.zero_add, R.add_comm 1] at this
    have m1 := R.mul_le_mul (R.le_refl _) hq_le (C.abs_nonneg q') (C.abs_nonneg (t - t₀))
    have m2 := R.mul_lt_mul_of_pos_left (R.lt_of_lt_of_le hlt hδ_le2) h2
    rw [R.mul_comm (C.abs q' + 1) (C.abs (t - t₀)),
        R.mul_comm (C.abs q' + 1) δ2] at m2
    dsimp only [δ2] at m2
    rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel _ (R.ne_of_lt h2).symm, R.mul_one] at m2
    exact R.lt_of_le_of_lt m1 m2
  have hsum := R.add_lt_add hterm1 hterm2; rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt (C.abs_add_le _ _) hsum

theorem hasComplexDerivAt_comp_affine (a b : C) {g : C → C} {g' t₀ : C}
    (hg : HasComplexDerivAt g g' (a + b * t₀)) :
    HasComplexDerivAt (fun t => g (a + b * t)) (b * g') t₀ := fun ε hε => by
  cases Classical.em (b = 0) with
  | inl hb =>
    refine ⟨1, R.zero_lt_one, fun t _ _ => ?_⟩
    change C.abs ((g (a + b * t) - g (a + b * t₀)) * C.inv (t - t₀) - b * g') < ε
    rw [hb, C.zero_mul, C.zero_mul, C.zero_mul, C.sub_self, C.zero_mul, C.sub_zero, C.abs_zero]; exact hε
  | inr hb =>
    have hbp : 0 < C.abs b := C.abs_pos hb
    obtain ⟨δ, hδ, hd⟩ := hg (ε * R.inv (C.abs b)) (R.mul_pos hε (R.inv_pos hbp))
    refine ⟨δ * R.inv (C.abs b), R.mul_pos hδ (R.inv_pos hbp), fun t ht hlt => ?_⟩
    have hsub : (a + b * t) - (a + b * t₀) = b * (t - t₀) := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.add_assoc a, C.add_comm (b * t),
          C.add_assoc (-a), C.add_comm (-(b * t₀)) (b * t), ← C.add_assoc a (-a),
          C.add_neg_cancel, C.zero_add, C.left_distrib, C.mul_neg]
    have habs : C.abs ((a + b * t) - (a + b * t₀)) = C.abs b * C.abs (t - t₀) := by rw [hsub, C.abs_mul]
    have hpos' : 0 < C.abs ((a + b * t) - (a + b * t₀)) := by rw [habs]; exact R.mul_pos hbp ht
    have hlt' : C.abs ((a + b * t) - (a + b * t₀)) < δ := by
      rw [habs]
      have := R.mul_lt_mul_of_pos_left hlt hbp
      rwa [R.mul_comm (C.abs b) (δ * R.inv (C.abs b)), R.mul_assoc, R.mul_comm (R.inv (C.abs b)),
           R.mul_inv_cancel _ (R.ne_of_lt hbp).symm, R.mul_one] at this
    have hstep := hd (a + b * t) hpos' hlt'
    have hnz : t - t₀ ≠ 0 := fun h0 => by rw [h0, C.abs_zero] at ht; exact R.lt_irrefl 0 ht
    have hinv : C.inv (b * (t - t₀)) = C.inv b * C.inv (t - t₀) := by
      have hnz' : b * (t - t₀) ≠ 0 := fun h0 => by cases C.mul_eq_zero h0 with | inl h => exact hb h | inr h => exact hnz h
      calc C.inv (b * (t - t₀))
          = C.inv (b * (t - t₀)) * ((b * (t - t₀)) * (C.inv b * C.inv (t - t₀))) := by
              have e : (b * (t - t₀)) * (C.inv b * C.inv (t - t₀)) = 1 := by
                rw [C.mul_assoc, ← C.mul_assoc (t - t₀), C.mul_comm (t - t₀) (C.inv b),
                    C.mul_assoc (C.inv b), C.mul_inv_cancel _ hnz, C.mul_one, C.mul_inv_cancel _ hb]
              rw [e, C.mul_one]
        _ = (C.inv (b * (t - t₀)) * (b * (t - t₀))) * (C.inv b * C.inv (t - t₀)) := by rw [← C.mul_assoc]
        _ = C.inv b * C.inv (t - t₀) := by rw [C.mul_comm (C.inv _), C.mul_inv_cancel _ hnz', C.one_mul]
    have eq1 : (g (a + b * t) - g (a + b * t₀)) / (t - t₀) - b * g' =
        b * ((g (a + b * t) - g (a + b * t₀)) / ((a + b * t) - (a + b * t₀)) - g') := by
      change (g (a + b * t) - g (a + b * t₀)) * C.inv (t - t₀) - b * g' =
             b * ((g (a + b * t) - g (a + b * t₀)) * C.inv ((a + b * t) - (a + b * t₀)) - g')
      rw [hsub, hinv]
      let D := g (a + b * t) - g (a + b * t₀)
      change D * C.inv (t - t₀) - b * g' = b * (D * (C.inv b * C.inv (t - t₀)) - g')
      rw [C.sub_eq_add_neg (D * (C.inv b * C.inv (t - t₀))), C.left_distrib b, C.mul_neg, C.sub_eq_add_neg]
      congr 1
      rw [← C.mul_assoc b, C.mul_comm b D, C.mul_assoc D, ← C.mul_assoc b (C.inv b),
          C.mul_inv_cancel _ hb, C.one_mul]
    rw [eq1, C.abs_mul]
    have := R.mul_lt_mul_of_pos_left hstep hbp
    rwa [R.mul_comm (C.abs b) (ε * R.inv (C.abs b)), R.mul_assoc, R.mul_comm (R.inv (C.abs b)),
         R.mul_inv_cancel _ (R.ne_of_lt hbp).symm, R.mul_one] at this

/-! #### Term-by-Term Differentiation of Exponentially Bounded Power Series -/

theorem pow_diff_taylor_bound (w w₀ : C) (R₀ : R) (hw : C.abs w ≤ R₀) (hw0 : C.abs w₀ ≤ R₀) :
    ∀ k : Nat, C.abs (w ^ (k + 2) - w₀ ^ (k + 2) - C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀)) ≤
      R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * (C.abs (w - w₀) * C.abs (w - w₀)) := by
  have hR0 : 0 ≤ R₀ := R.le_trans (C.abs_nonneg w) hw
  intro k; induction k with
  | zero =>
    have eq0 : w ^ 2 - w₀ ^ 2 - C.ofNat 2 * w₀ ^ 1 * (w - w₀) = (w - w₀) * (w - w₀) := by
      have h2 : C.ofNat 2 = 1 + 1 := rfl
      rw [C.pow_succ w 1, C.pow_succ w 0, C.pow_zero, C.one_mul,
          C.pow_succ w₀ 1, C.pow_succ w₀ 0, C.pow_zero, C.one_mul, h2,
          C.right_distrib 1 1 w₀, C.one_mul, C.right_distrib w₀ w₀ (w - w₀),
          C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
          C.left_distrib, C.right_distrib, C.left_distrib, C.left_distrib,
          C.neg_mul, C.mul_neg, C.mul_neg, C.neg_mul, C.mul_neg, C.neg_neg, C.neg_add, C.neg_add,
          C.neg_neg, C.mul_comm w₀ w]
      rw [C.add_assoc (w * w), ← C.add_assoc (-(w₀ * w₀)) (-(w * w₀) + w₀ * w₀),
          C.add_comm (-(w * w₀)) (w₀ * w₀), ← C.add_assoc (-(w₀ * w₀)) (w₀ * w₀),
          C.add_comm (-(w₀ * w₀)) (w₀ * w₀), C.add_neg_cancel, C.zero_add, ← C.add_assoc (w * w)]
    rw [eq0, C.abs_mul, R.pow_zero, R.mul_one]
    have h12 : (1 : R) ≤ R.ofNat (2 * 1) := R.ofNat_le_ofNat (by show 1 ≤ 2 * 1; omega)
    have := R.mul_le_mul h12 (R.le_refl (C.abs (w - w₀) * C.abs (w - w₀)))
      (R.mul_nonneg (C.abs_nonneg (w - w₀)) (C.abs_nonneg (w - w₀))) (R.ofNat_nonneg _)
    rwa [R.one_mul] at this
  | succ k ih =>
    have hstep : w ^ (k + 3) - w₀ ^ (k + 3) - C.ofNat (k + 3) * w₀ ^ (k + 2) * (w - w₀) =
        w * (w ^ (k + 2) - w₀ ^ (k + 2) - C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀)) +
        C.ofNat (k + 2) * w₀ ^ (k + 1) * ((w - w₀) * (w - w₀)) := by
      have hof : C.ofNat (k + 3) = C.ofNat (k + 2) + 1 := by
        unfold C.ofNat; rw [R.ofNat_succ, C.ofR_add]; rfl
      have e1 : w * (w ^ (k + 2) - w₀ ^ (k + 2)) = w ^ (k + 2) * w - w₀ ^ (k + 2) * w₀ - w₀ ^ (k + 2) * (w - w₀) := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
            C.left_distrib, C.mul_neg, C.left_distrib, C.mul_neg, C.neg_add, C.neg_neg,
            C.mul_comm w (w ^ (k + 2)), C.mul_comm w (w₀ ^ (k + 2)),
            C.add_assoc (w ^ (k + 2) * w), C.add_comm (-(w₀ ^ (k + 2) * w₀)),
            C.add_assoc (-(w₀ ^ (k + 2) * w)), C.add_neg_cancel, C.add_zero]
      have e2 : -(w * (C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀))) +
          C.ofNat (k + 2) * w₀ ^ (k + 1) * ((w - w₀) * (w - w₀)) =
          -(C.ofNat (k + 2) * w₀ ^ (k + 2) * (w - w₀)) := by
        have hfact : ∀ x : C, -(w * x) + x * (w - w₀) = -(x * w₀) := fun x => by
          rw [C.sub_eq_add_neg, C.left_distrib, C.mul_neg, C.mul_comm w x,
              ← C.add_assoc, C.add_comm (-(x * w)), C.add_neg_cancel, C.zero_add]
        have h := hfact (C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀))
        rw [C.mul_assoc (C.ofNat (k + 2) * w₀ ^ (k + 1)) (w - w₀) (w - w₀)] at h
        rw [h]; congr 1
        rw [C.pow_succ w₀ (k + 1), C.mul_assoc (C.ofNat (k + 2) * w₀ ^ (k + 1)), C.mul_comm (w - w₀) w₀,
            ← C.mul_assoc (C.ofNat (k + 2) * w₀ ^ (k + 1)), C.mul_assoc (C.ofNat (k + 2))]
      rw [C.pow_succ w (k + 2), C.pow_succ w₀ (k + 2), hof]
      rw [C.sub_eq_add_neg (w ^ (k + 2) - w₀ ^ (k + 2)), C.left_distrib w, C.mul_neg,
          C.add_assoc, e2, e1]
      rw [C.right_distrib (C.ofNat (k + 2)) 1, C.one_mul, C.right_distrib,
          C.sub_eq_add_neg (w ^ (k + 2) * w - w₀ ^ (k + 2) * w₀),
          C.sub_eq_add_neg (w ^ (k + 2) * w - w₀ ^ (k + 2) * w₀),
          C.neg_add, C.add_assoc (w ^ (k + 2) * w - w₀ ^ (k + 2) * w₀),
          C.add_comm (-(C.ofNat (k + 2) * w₀ ^ (k + 2) * (w - w₀)))]
    rw [hstep]
    have htri := C.abs_add_le
      (w * (w ^ (k + 2) - w₀ ^ (k + 2) - C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀)))
      (C.ofNat (k + 2) * w₀ ^ (k + 1) * ((w - w₀) * (w - w₀)))
    rw [C.abs_mul, C.abs_mul, C.abs_mul, C.abs_mul, C.abs_pow, C.ofNat, C.abs_ofR, R.abs_of_nonneg (R.ofNat_nonneg _)] at htri
    have ht1 : C.abs w * C.abs (w ^ (k + 2) - w₀ ^ (k + 2) - C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀)) ≤
        R.ofNat ((k + 2) * (k + 1)) * R₀ ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) := by
      have m := R.mul_le_mul hw ih (C.abs_nonneg _) hR0
      have eq1 : R₀ * (R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * (C.abs (w - w₀) * C.abs (w - w₀))) =
          R.ofNat ((k + 2) * (k + 1)) * R₀ ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) := by
        rw [R.pow_succ, ← R.mul_assoc R₀, ← R.mul_assoc R₀, R.mul_comm R₀ (R.ofNat _),
            R.mul_assoc (R.ofNat _), R.mul_comm R₀ (R₀ ^ k)]
      rwa [eq1] at m
    have ht2 : R.ofNat (k + 2) * (C.abs w₀) ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) ≤
        R.ofNat (k + 2) * R₀ ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) := by
      have hpow_le : (C.abs w₀) ^ (k + 1) ≤ R₀ ^ (k + 1) := by
        have h : ∀ n : Nat, (C.abs w₀) ^ n ≤ R₀ ^ n := by
          intro n; induction n with
          | zero => exact R.le_refl 1
          | succ n ih' => exact R.mul_le_mul ih' hw0 (C.abs_nonneg w₀) (R.pow_nonneg hR0 n)
        exact h (k + 1)
      exact R.mul_le_mul (R.mul_le_mul_of_nonneg_left hpow_le (R.ofNat_nonneg _)) (R.le_refl _)
        (R.mul_nonneg (C.abs_nonneg _) (C.abs_nonneg _))
        (R.mul_nonneg (R.ofNat_nonneg _) (R.pow_nonneg hR0 _))
    have hsum := R.le_trans htri (R.add_le_add ht1 ht2)
    have hcomb : R.ofNat ((k + 2) * (k + 1)) * R₀ ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) +
        R.ofNat (k + 2) * R₀ ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) ≤
        R.ofNat ((k + 3) * (k + 2)) * R₀ ^ (k + 1) * (C.abs (w - w₀) * C.abs (w - w₀)) := by
      rw [← R.right_distrib, ← R.right_distrib, ← R.ofNat_add]
      have hnat : (k + 2) * (k + 1) + (k + 2) ≤ (k + 3) * (k + 2) := by grind
      exact R.mul_le_mul (R.mul_le_mul (R.ofNat_le_ofNat hnat) (R.le_refl _) (R.pow_nonneg hR0 _) (R.ofNat_nonneg _))
        (R.le_refl _) (R.mul_nonneg (C.abs_nonneg _) (C.abs_nonneg _))
        (R.mul_nonneg (R.ofNat_nonneg _) (R.pow_nonneg hR0 _))
    exact R.le_trans hsum hcomb

theorem powerSeries_hasComplexDerivAt (c : Nat → C) (h : ∃ M C₀, ExpBound c M C₀) (w₀ : C) :
    HasComplexDerivAt (evalPS c h) (evalPS (derivCoeff c) (expBound_derivCoeff_ex h) w₀) w₀ := by
  have ⟨M, C₀, hM, hC0, hck⟩ := h
  let R₀ := C.abs w₀ + 1
  have hR0_nn : 0 ≤ R₀ := by
    have := R.add_le_add (C.abs_nonneg w₀) (R.le_of_lt R.zero_lt_one); rwa [R.add_zero] at this
  have hw0_le : C.abs w₀ ≤ R₀ := by
    have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) (C.abs w₀); rwa [R.zero_add, R.add_comm 1] at this
  obtain ⟨B, hB_nn, hB⟩ := expSeries_bdd (C₀ * R₀) (R.mul_nonneg hC0 hR0_nn)
  let K : R := M * (C₀ * C₀) * B + 1
  have hK_pos : 0 < K := by
    have hnn : 0 ≤ M * (C₀ * C₀) * B := R.mul_nonneg (R.mul_nonneg hM (R.mul_nonneg hC0 hC0)) hB_nn
    have := R.add_lt_add_right R.zero_lt_one (M * (C₀ * C₀) * B)
    rw [R.zero_add, R.add_comm 1] at this
    exact R.lt_of_le_of_lt hnn this
  intro ε hε
  let δ := open Classical in if ε * R.inv K ≤ 1 then ε * R.inv K else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact R.mul_pos hε (R.inv_pos hK_pos)
    · exact R.zero_lt_one
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; split; (next h => exact h); exact R.le_refl 1
  have hδ_leε : δ ≤ ε * R.inv K := by dsimp only [δ]; split; exact R.le_refl _; next h => exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  refine ⟨δ, hδ_pos, fun w hw_pos hw_lt => ?_⟩
  have hnz : w - w₀ ≠ 0 := fun h0 => by rw [h0, C.abs_zero] at hw_pos; exact R.lt_irrefl 0 hw_pos
  have hw_le : C.abs w ≤ R₀ := by
    rw [← C.sub_add_cancel w w₀]
    have := R.add_le_add (R.le_of_lt (R.lt_of_lt_of_le hw_lt hδ_le1)) (R.le_refl (C.abs w₀))
    rw [R.add_comm 1] at this
    exact R.le_trans (C.abs_add_le _ _) this
  let qterm : Nat → C := fun k =>
    c (k + 2) * ((w ^ (k + 2) - w₀ ^ (k + 2) - C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀)) / (w - w₀))
  have hqterm_le : ∀ k : Nat, C.abs (qterm k) ≤
      (C.abs (w - w₀) * (M * (C₀ * C₀))) * ((C₀ * R₀) ^ k * R.inv (R.ofNat (fact k))) := by
    intro k
    dsimp only [qterm]
    rw [C.abs_mul, C.abs_div _ _ hnz]
    have hbd := pow_diff_taylor_bound w w₀ R₀ hw_le hw0_le k
    have hdiv_le : C.abs (w ^ (k + 2) - w₀ ^ (k + 2) - C.ofNat (k + 2) * w₀ ^ (k + 1) * (w - w₀)) / C.abs (w - w₀) ≤
        R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * C.abs (w - w₀) := by
      change C.abs _ * R.inv (C.abs (w - w₀)) ≤ _
      have := R.mul_le_mul_of_nonneg_left hbd (R.le_of_lt (R.inv_pos hw_pos))
      rw [R.mul_comm (R.inv _), R.mul_comm (R.inv _)] at this
      have eqr : R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * (C.abs (w - w₀) * C.abs (w - w₀)) * R.inv (C.abs (w - w₀)) =
          R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * C.abs (w - w₀) := by
        rw [R.mul_assoc, R.mul_assoc (C.abs (w - w₀)), R.mul_inv_cancel _ (R.ne_of_lt hw_pos).symm, R.mul_one]
      rwa [eqr] at this
    have hmul := R.mul_le_mul (hck (k + 2)) hdiv_le
      (R.mul_nonneg (C.abs_nonneg _) (R.le_of_lt (R.inv_pos hw_pos)))
      (R.mul_nonneg (R.mul_nonneg hM (R.pow_nonneg hC0 _)) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos _)))))
    have hpow_split : (C₀ * R₀) ^ k = C₀ ^ k * R₀ ^ k := R.pow_mul_distrib C₀ R₀ k
    have hfact2 : R.ofNat (fact (k + 2)) = R.ofNat ((k + 2) * (k + 1)) * R.ofNat (fact k) := by
      rw [fact, fact, ← Nat.mul_assoc, R.ofNat_mul]
    have hknz : R.ofNat ((k + 2) * (k + 1)) ≠ 0 := (R.ne_of_lt (R.ofNat_pos (Nat.mul_pos (by omega) (by omega)))).symm
    have hfnz : R.ofNat (fact k) ≠ 0 := (R.ne_of_lt (R.ofNat_pos (fact_pos k))).symm
    have eq_rhs : M * C₀ ^ (k + 2) * R.inv (R.ofNat (fact (k + 2))) *
        (R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * C.abs (w - w₀)) =
        C.abs (w - w₀) * (M * (C₀ * C₀)) * ((C₀ * R₀) ^ k * R.inv (R.ofNat (fact k))) := by
      rw [hfact2, R.inv_mul_eq hknz hfnz, R.pow_succ, R.pow_succ, hpow_split]
      have cancel : R.inv (R.ofNat ((k + 2) * (k + 1))) * R.ofNat ((k + 2) * (k + 1)) = 1 := by
        rw [R.mul_comm, R.mul_inv_cancel _ hknz]
      calc M * (C₀ ^ k * C₀ * C₀) * (R.inv (R.ofNat ((k + 2) * (k + 1))) * R.inv (R.ofNat (fact k))) *
            (R.ofNat ((k + 2) * (k + 1)) * R₀ ^ k * C.abs (w - w₀))
          = (R.inv (R.ofNat ((k + 2) * (k + 1))) * R.ofNat ((k + 2) * (k + 1))) *
            (M * (C₀ ^ k * C₀ * C₀) * R.inv (R.ofNat (fact k)) * (R₀ ^ k * C.abs (w - w₀))) := by
              rw [R.mul_assoc (R.ofNat ((k + 2) * (k + 1))),
                  ← R.mul_assoc (M * (C₀ ^ k * C₀ * C₀) * (R.inv (R.ofNat ((k + 2) * (k + 1))) * R.inv (R.ofNat (fact k)))),
                  R.mul_assoc (M * (C₀ ^ k * C₀ * C₀)),
                  R.mul_comm (R.inv (R.ofNat ((k + 2) * (k + 1)))) (R.inv (R.ofNat (fact k))),
                  R.mul_assoc (R.inv (R.ofNat (fact k))),
                  ← R.mul_assoc (M * (C₀ ^ k * C₀ * C₀)),
                  R.mul_comm (M * (C₀ ^ k * C₀ * C₀) * R.inv (R.ofNat (fact k))),
                  R.mul_assoc (R.inv (R.ofNat ((k + 2) * (k + 1))) * R.ofNat ((k + 2) * (k + 1)))]
        _ = M * (C₀ ^ k * C₀ * C₀) * R.inv (R.ofNat (fact k)) * (R₀ ^ k * C.abs (w - w₀)) := by rw [cancel, R.one_mul]
        _ = C.abs (w - w₀) * (M * (C₀ * C₀)) * (C₀ ^ k * R₀ ^ k * R.inv (R.ofNat (fact k))) := by
              have hC03 : M * (C₀ ^ k * C₀ * C₀) = M * (C₀ * C₀) * C₀ ^ k := by
                rw [R.mul_assoc (C₀ ^ k) C₀ C₀, R.mul_comm (C₀ ^ k) (C₀ * C₀), ← R.mul_assoc M (C₀ * C₀)]
              rw [hC03]
              calc M * (C₀ * C₀) * C₀ ^ k * R.inv (R.ofNat (fact k)) * (R₀ ^ k * C.abs (w - w₀))
                  = C.abs (w - w₀) * (M * (C₀ * C₀) * C₀ ^ k * R.inv (R.ofNat (fact k)) * R₀ ^ k) := by
                      rw [R.mul_comm (R₀ ^ k) (C.abs (w - w₀)), ← R.mul_assoc,
                          R.mul_comm _ (C.abs (w - w₀)), R.mul_assoc (C.abs (w - w₀))]
                _ = C.abs (w - w₀) * (M * (C₀ * C₀)) * (C₀ ^ k * R₀ ^ k * R.inv (R.ofNat (fact k))) := by
                      rw [R.mul_assoc (C.abs (w - w₀)) (M * (C₀ * C₀))]
                      congr 1
                      rw [R.mul_assoc (M * (C₀ * C₀)) (C₀ ^ k), R.mul_assoc (M * (C₀ * C₀)),
                          R.mul_assoc (C₀ ^ k) (R.inv (R.ofNat (fact k))) (R₀ ^ k),
                          R.mul_comm (R.inv (R.ofNat (fact k))) (R₀ ^ k), ← R.mul_assoc (C₀ ^ k)]
    rwa [eq_rhs] at hmul
  have hsum_eq : ∀ N : Nat, sumRangeC qterm N =
      (sumRangeC (fun k => c k * w ^ k) (N + 2) - sumRangeC (fun k => c k * w₀ ^ k) (N + 2)) / (w - w₀) -
      sumRangeC (fun k => derivCoeff c k * w₀ ^ k) (N + 1) := by
    intro N; induction N with
    | zero =>
      rw [sumRangeC_zero, sumRangeC_succ, sumRangeC_succ, sumRangeC_zero, sumRangeC_succ, sumRangeC_succ, sumRangeC_zero,
          sumRangeC_succ, sumRangeC_zero, C.zero_add, C.zero_add, C.zero_add]
      unfold derivCoeff
      change 0 = ((c 0 * 1 + c 1 * (1 * w)) - (c 0 * 1 + c 1 * (1 * w₀))) * C.inv (w - w₀) - (1 * c 1 * 1)
      rw [C.mul_one, C.mul_one, C.one_mul, C.one_mul, C.one_mul]
      have hsub : (c 0 + c 1 * w) - (c 0 + c 1 * w₀) = c 1 * (w - w₀) := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.add_assoc (c 0),
            C.add_comm (c 1 * w), C.add_assoc (-c 0), C.add_comm (-(c 1 * w₀)) (c 1 * w),
            ← C.add_assoc (c 0) (-c 0), C.add_neg_cancel, C.zero_add, C.left_distrib, C.mul_neg]
      rw [hsub, C.mul_assoc, C.mul_inv_cancel _ hnz, C.mul_one, C.sub_self]
    | succ N ih =>
      rw [sumRangeC_succ qterm N, sumRangeC_succ (fun k => c k * w ^ k) (N + 2),
          sumRangeC_succ (fun k => c k * w₀ ^ k) (N + 2), sumRangeC_succ (fun k => derivCoeff c k * w₀ ^ k) (N + 1), ih]
      dsimp only [qterm, derivCoeff]
      change ((sumRangeC (fun k => c k * w ^ k) (N + 2) - sumRangeC (fun k => c k * w₀ ^ k) (N + 2)) * C.inv (w - w₀) -
              sumRangeC (fun k => C.ofNat (k + 1) * c (k + 1) * w₀ ^ k) (N + 1)) +
              c (N + 2) * ((w ^ (N + 2) - w₀ ^ (N + 2) - C.ofNat (N + 2) * w₀ ^ (N + 1) * (w - w₀)) * C.inv (w - w₀)) =
             (((sumRangeC (fun k => c k * w ^ k) (N + 2) + c (N + 2) * w ^ (N + 2)) -
               (sumRangeC (fun k => c k * w₀ ^ k) (N + 2) + c (N + 2) * w₀ ^ (N + 2))) * C.inv (w - w₀)) -
             (sumRangeC (fun k => C.ofNat (k + 1) * c (k + 1) * w₀ ^ k) (N + 1) + C.ofNat (N + 2) * c (N + 2) * w₀ ^ (N + 1))
      have h1 : (sumRangeC (fun k => c k * w ^ k) (N + 2) + c (N + 2) * w ^ (N + 2)) -
                (sumRangeC (fun k => c k * w₀ ^ k) (N + 2) + c (N + 2) * w₀ ^ (N + 2)) =
                (sumRangeC (fun k => c k * w ^ k) (N + 2) - sumRangeC (fun k => c k * w₀ ^ k) (N + 2)) +
                c (N + 2) * (w ^ (N + 2) - w₀ ^ (N + 2)) := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.left_distrib, C.mul_neg,
            C.add_assoc (sumRangeC (fun k => c k * w ^ k) (N + 2)),
            C.add_comm (c (N + 2) * w ^ (N + 2)),
            C.add_assoc (-sumRangeC (fun k => c k * w₀ ^ k) (N + 2)),
            C.add_comm (-(c (N + 2) * w₀ ^ (N + 2))) (c (N + 2) * w ^ (N + 2)),
            ← C.add_assoc (sumRangeC (fun k => c k * w ^ k) (N + 2))]
      have h2 : c (N + 2) * ((w ^ (N + 2) - w₀ ^ (N + 2) - C.ofNat (N + 2) * w₀ ^ (N + 1) * (w - w₀)) * C.inv (w - w₀)) =
          c (N + 2) * (w ^ (N + 2) - w₀ ^ (N + 2)) * C.inv (w - w₀) - C.ofNat (N + 2) * c (N + 2) * w₀ ^ (N + 1) := by
        rw [C.sub_eq_add_neg (w ^ (N + 2) - w₀ ^ (N + 2)), C.right_distrib, C.neg_mul,
            C.mul_assoc (C.ofNat (N + 2) * w₀ ^ (N + 1)), C.mul_inv_cancel _ hnz, C.mul_one,
            C.left_distrib, C.mul_neg, ← C.mul_assoc (c (N + 2)), C.sub_eq_add_neg]
        congr 2
        rw [← C.mul_assoc, C.mul_comm (c (N + 2)) (C.ofNat (N + 2))]
      rw [h1, h2, C.right_distrib]
      let P1 := (sumRangeC (fun k => c k * w ^ k) (N + 2) - sumRangeC (fun k => c k * w₀ ^ k) (N + 2)) * C.inv (w - w₀)
      let P2 := c (N + 2) * (w ^ (N + 2) - w₀ ^ (N + 2)) * C.inv (w - w₀)
      let Q1 := sumRangeC (fun k => C.ofNat (k + 1) * c (k + 1) * w₀ ^ k) (N + 1)
      let Q2 := C.ofNat (N + 2) * c (N + 2) * w₀ ^ (N + 1)
      change (P1 - Q1) + (P2 - Q2) = (P1 + P2) - (Q1 + Q2)
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add,
          C.add_assoc P1, C.add_assoc P1, C.add_comm (-Q1) (P2 + -Q2), C.add_assoc P2,
          C.add_comm (-Q2) (-Q1), ← C.add_assoc P1 P2]
  have hlim_q : C.TendsTo (sumRangeC qterm) ((evalPS c h w - evalPS c h w₀) / (w - w₀) - evalPS (derivCoeff c) (expBound_derivCoeff_ex h) w₀) := by
    have hw_lim := evalPS_tendsTo c h w
    have hw0_lim := evalPS_tendsTo c h w₀
    have hd_lim := evalPS_tendsTo (derivCoeff c) (expBound_derivCoeff_ex h) w₀
    intro η hη
    have hinv_pos : 0 < R.inv (C.abs (w - w₀)) := R.inv_pos hw_pos
    obtain ⟨N1, hN1⟩ := hw_lim ((η / 2) / 2 * C.abs (w - w₀)) (R.mul_pos (R.half_pos (R.half_pos hη)) hw_pos)
    obtain ⟨N2, hN2⟩ := hw0_lim ((η / 2) / 2 * C.abs (w - w₀)) (R.mul_pos (R.half_pos (R.half_pos hη)) hw_pos)
    obtain ⟨N3, hN3⟩ := hd_lim (η / 2) (R.half_pos hη)
    refine ⟨max N1 (max N2 N3), fun N hN => ?_⟩
    rw [hsum_eq N]
    have hN1' : N1 ≤ N + 2 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hN) (by omega)
    have hN2' : N2 ≤ N + 2 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)) (by omega)
    have hN3' : N3 ≤ N + 1 := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)) (by omega)
    let A1 := sumRangeC (fun k => c k * w ^ k) (N + 2)
    let A2 := sumRangeC (fun k => c k * w₀ ^ k) (N + 2)
    let A3 := sumRangeC (fun k => derivCoeff c k * w₀ ^ k) (N + 1)
    let L1 := evalPS c h w
    let L2 := evalPS c h w₀
    let L3 := evalPS (derivCoeff c) (expBound_derivCoeff_ex h) w₀
    have eqd : ((A1 - A2) / (w - w₀) - A3) - ((L1 - L2) / (w - w₀) - L3) =
        ((A1 - L1) - (A2 - L2)) / (w - w₀) + (L3 - A3) := by
      change ((A1 - A2) * C.inv (w - w₀) - A3) - ((L1 - L2) * C.inv (w - w₀) - L3) =
             ((A1 - L1) - (A2 - L2)) * C.inv (w - w₀) + (L3 - A3)
      have e1 : (A1 - A2) - (L1 - L2) = (A1 - L1) - (A2 - L2) := by
        rw [C.sub_eq_add_neg A1 A2, C.sub_eq_add_neg L1 L2, C.sub_eq_add_neg A1 L1, C.sub_eq_add_neg A2 L2,
            C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_add, C.neg_neg,
            C.add_assoc A1 (-A2), C.add_assoc A1 (-L1)]
        congr 1
        rw [← C.add_assoc (-A2), C.add_comm (-A2) (-L1), C.add_assoc]
      let P1 := (A1 - A2) * C.inv (w - w₀)
      let P2 := (L1 - L2) * C.inv (w - w₀)
      have h12 : (P1 - A3) - (P2 - L3) = (P1 - P2) + (L3 - A3) := by
        rw [C.sub_eq_add_neg P1 A3, C.sub_eq_add_neg P2 L3, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
            C.neg_add, C.neg_neg, C.add_assoc P1, C.add_comm (-A3), C.add_assoc (-P2),
            C.add_comm L3 (-A3), ← C.add_assoc P1]
      have hp : P1 - P2 = ((A1 - A2) - (L1 - L2)) * C.inv (w - w₀) := by
        dsimp only [P1, P2]
        rw [C.sub_eq_add_neg ((A1 - A2) * C.inv (w - w₀)), C.sub_eq_add_neg (A1 - A2), C.right_distrib, C.neg_mul]
      rw [h12, hp, e1]
    change C.abs (((A1 - A2) / (w - w₀) - A3) - ((L1 - L2) / (w - w₀) - L3)) < η
    rw [eqd]
    have ht1 : C.abs (((A1 - L1) - (A2 - L2)) / (w - w₀)) < η / 2 := by
      rw [C.abs_div _ _ hnz]
      have hnum : C.abs ((A1 - L1) - (A2 - L2)) < (η / 2) * C.abs (w - w₀) := by
        have htri : C.abs ((A1 - L1) - (A2 - L2)) ≤ C.abs (A1 - L1) + C.abs (A2 - L2) := by
          rw [C.sub_eq_add_neg, ← C.abs_neg (A2 - L2)]; exact C.abs_add_le _ _
        have hsum := R.add_lt_add (hN1 (N + 2) hN1') (hN2 (N + 2) hN2')
        rw [← R.right_distrib, R.half_add_half] at hsum
        exact R.lt_of_le_of_lt htri hsum
      have := R.mul_lt_mul_of_pos_left hnum hinv_pos
      rwa [R.mul_comm (R.inv _), R.mul_comm (R.inv _), R.mul_assoc,
           R.mul_inv_cancel _ (R.ne_of_lt hw_pos).symm, R.mul_one] at this
    have ht2 : C.abs (L3 - A3) < η / 2 := by rw [C.abs_sub_comm]; exact hN3 (N + 1) hN3'
    have hsum := R.add_lt_add ht1 ht2; rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt (C.abs_add_le _ _) hsum
  have hqb_nn : ∀ k, 0 ≤ (C.abs (w - w₀) * (M * (C₀ * C₀))) * ((C₀ * R₀) ^ k * R.inv (R.ofNat (fact k))) := fun k =>
    R.mul_nonneg (R.mul_nonneg (C.abs_nonneg _) (R.mul_nonneg hM (R.mul_nonneg hC0 hC0)))
      (R.mul_nonneg (R.pow_nonneg (R.mul_nonneg hC0 hR0_nn) k) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))))
  have hqb_bdd : ∀ N, sumRangeR (fun k => (C.abs (w - w₀) * (M * (C₀ * C₀))) * ((C₀ * R₀) ^ k * R.inv (R.ofNat (fact k)))) N ≤
      C.abs (w - w₀) * (M * (C₀ * C₀) * B) := by
    intro N; rw [sumRangeR_smul, ← R.mul_assoc (C.abs (w - w₀)) (M * (C₀ * C₀)) B]
    exact R.mul_le_mul_of_nonneg_left (hB N) (R.mul_nonneg (C.abs_nonneg _) (R.mul_nonneg hM (R.mul_nonneg hC0 hC0)))
  obtain ⟨Lq, hLq, hLq_le⟩ := hasSum_of_abs_le hqb_nn hqterm_le (C.abs (w - w₀) * (M * (C₀ * C₀) * B)) hqb_bdd
  have heqL : (evalPS c h w - evalPS c h w₀) / (w - w₀) - evalPS (derivCoeff c) (expBound_derivCoeff_ex h) w₀ = Lq :=
    C.tendsTo_unique hlim_q hLq
  rw [heqL]
  have hleK : M * (C₀ * C₀) * B ≤ K := by
    have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) (M * (C₀ * C₀) * B)
    rwa [R.zero_add, R.add_comm 1] at this
  have h1 : C.abs (w - w₀) * (M * (C₀ * C₀) * B) ≤ C.abs (w - w₀) * K :=
    R.mul_le_mul_of_nonneg_left hleK (C.abs_nonneg _)
  have h2 : C.abs (w - w₀) * K < ε := by
    have := R.mul_lt_mul_of_pos_left (R.lt_of_lt_of_le hw_lt hδ_leε) hK_pos
    rwa [R.mul_comm K (C.abs (w - w₀)), R.mul_comm K (ε * R.inv K), R.mul_assoc,
         R.mul_comm (R.inv K), R.mul_inv_cancel K (R.ne_of_lt hK_pos).symm, R.mul_one] at this
  exact R.lt_of_le_of_lt (R.le_trans hLq_le h1) h2

/-! #### Higher-Order Derivatives (`HasNthComplexDeriv`) and Zero-Multiplicity Lemma -/

def HasNthComplexDeriv : (C → C) → Nat → C → C → Prop
  | g, 0, t₀, d => g t₀ = d
  | g, k + 1, t₀, d => ∃ g' : C → C, (∀ t : C, HasComplexDerivAt g (g' t) t) ∧ HasNthComplexDeriv g' k t₀ d

theorem hasNthComplexDeriv_unique {g : C → C} {k : Nat} {t₀ d1 d2 : C}
    (h1 : HasNthComplexDeriv g k t₀ d1) (h2 : HasNthComplexDeriv g k t₀ d2) : d1 = d2 := by
  induction k generalizing g with
  | zero => exact h1.symm.trans h2
  | succ k ih =>
    obtain ⟨g1, hg1, hd1⟩ := h1
    obtain ⟨g2, hg2, hd2⟩ := h2
    have heq : g1 = g2 := funext fun t => hasComplexDerivAt_unique (hg1 t) (hg2 t)
    rw [heq] at hd1
    exact ih hd1 hd2

theorem hasNthComplexDeriv_const (c : C) (k : Nat) (hk : 1 ≤ k) (t₀ : C) :
    HasNthComplexDeriv (fun _ => c) k t₀ 0 := by
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨fun _ => 0, fun t => hasComplexDerivAt_const c t, ?_⟩
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => exact ⟨fun _ => 0, fun t => hasComplexDerivAt_const 0 t, ih⟩

theorem hasNthComplexDeriv_add {f g : C → C} {k : Nat} {t₀ df dg : C}
    (hf : HasNthComplexDeriv f k t₀ df) (hg : HasNthComplexDeriv g k t₀ dg) :
    HasNthComplexDeriv (fun t => f t + g t) k t₀ (df + dg) := by
  induction k generalizing f g with
  | zero => change f t₀ + g t₀ = df + dg; rw [hf, hg]
  | succ k ih =>
    obtain ⟨f', hf', hdf⟩ := hf
    obtain ⟨g', hg', hdg⟩ := hg
    exact ⟨fun t => f' t + g' t, fun t => hasComplexDerivAt_add (hf' t) (hg' t), ih hdf hdg⟩

theorem hasNthComplexDeriv_smul (c : C) {g : C → C} {k : Nat} {t₀ d : C}
    (hg : HasNthComplexDeriv g k t₀ d) :
    HasNthComplexDeriv (fun t => c * g t) k t₀ (c * d) := by
  induction k generalizing g with
  | zero => change c * g t₀ = c * d; rw [hg]
  | succ k ih =>
    obtain ⟨g', hg', hd⟩ := hg
    exact ⟨fun t => c * g' t, fun t => hasComplexDerivAt_smul c (hg' t), ih hd⟩

theorem hasNthComplexDeriv_comp_affine (a b : C) {g : C → C} {k : Nat} {t₀ d : C}
    (hg : HasNthComplexDeriv g k (a + b * t₀) d) :
    HasNthComplexDeriv (fun t => g (a + b * t)) k t₀ (b ^ k * d) := by
  induction k generalizing g d with
  | zero => change g (a + b * t₀) = 1 * d; rw [C.one_mul]; exact hg
  | succ k ih =>
    obtain ⟨g', hg', hd⟩ := hg
    refine ⟨fun t => b * g' (a + b * t), fun t => hasComplexDerivAt_comp_affine a b (hg' (a + b * t)), ?_⟩
    have h1 := hasNthComplexDeriv_smul b (ih hd)
    have eq1 : b * (b ^ k * d) = b ^ (k + 1) * d := by
      rw [C.pow_succ, ← C.mul_assoc, C.mul_comm b (b ^ k)]
    rwa [eq1] at h1

theorem evalPS_hasNthComplexDeriv (c : Nat → C) (h : ∃ M C₀, ExpBound c M C₀) :
    ∀ k : Nat, ∀ t₀ : C, ∃ d : C, HasNthComplexDeriv (evalPS c h) k t₀ d := by
  intro k
  induction k generalizing c with
  | zero => intro t₀; exact ⟨evalPS c h t₀, rfl⟩
  | succ k ih =>
    intro t₀
    obtain ⟨d, hd⟩ := ih (derivCoeff c) (expBound_derivCoeff_ex h) t₀
    exact ⟨d, evalPS (derivCoeff c) (expBound_derivCoeff_ex h),
      fun t => powerSeries_hasComplexDerivAt c h t, hd⟩

/-- Every entire function (all `k`-th derivatives exist everywhere) satisfies:
    for `g(t) = (t - t₀) * q(t)`, the `(k + 1)`-th derivative at `t₀` is `(k + 1) * q^(k)(t₀)`. -/
theorem hasNthComplexDeriv_mul_sub_succ (t₀ : C) (k : Nat) :
    ∀ (q : C → C) (d : C),
      (∀ _t : C, ∃ q' : C → C, (∀ s, HasComplexDerivAt q (q' s) s) ∧ ∀ j ≤ k, ∃ dj, HasNthComplexDeriv q' j t₀ dj) →
      HasNthComplexDeriv q k t₀ d →
      HasNthComplexDeriv (fun t => (t - t₀) * q t) (k + 1) t₀ (C.ofNat (k + 1) * d) := by
  induction k with
  | zero =>
    intro q d hq hd
    obtain ⟨q', hq', _⟩ := hq t₀
    refine ⟨fun t => q t + (t - t₀) * q' t, fun t => hasComplexDerivAt_mul_linear t₀ (hq' t), ?_⟩
    change q t₀ + (t₀ - t₀) * q' t₀ = 1 * d
    rw [C.sub_self, C.zero_mul, C.add_zero, C.one_mul]; exact hd
  | succ k ih =>
    intro q d hq hd
    obtain ⟨q', hq', hd'⟩ := hd
    have hq'_all : ∀ _t : C, ∃ q'' : C → C, (∀ s, HasComplexDerivAt q' (q'' s) s) ∧ ∀ j ≤ k, ∃ dj, HasNthComplexDeriv q'' j t₀ dj := by
      intro _t
      obtain ⟨q1, hq1, hq1d⟩ := hq t₀
      have heq : q1 = q' := funext fun s => hasComplexDerivAt_unique (hq1 s) (hq' s)
      rw [heq] at hq1d
      obtain ⟨d1, hd1⟩ := hq1d 1 (by omega)
      obtain ⟨q'', hq'', _⟩ := hd1
      refine ⟨q'', hq'', fun j hj => ?_⟩
      obtain ⟨dj1, hdj1⟩ := hq1d (j + 1) (by omega)
      obtain ⟨q2, hq2, hdj2⟩ := hdj1
      have heq2 : q2 = q'' := funext fun s => hasComplexDerivAt_unique (hq2 s) (hq'' s)
      rw [heq2] at hdj2
      exact ⟨dj1, hdj2⟩
    refine ⟨fun t => q t + (t - t₀) * q' t, fun t => hasComplexDerivAt_mul_linear t₀ (hq' t), ?_⟩
    have h1 : HasNthComplexDeriv q (k + 1) t₀ d := ⟨q', hq', hd'⟩
    have h2 : HasNthComplexDeriv (fun t => (t - t₀) * q' t) (k + 1) t₀ (C.ofNat (k + 1) * d) :=
      ih q' d hq'_all hd'
    have hadd := hasNthComplexDeriv_add h1 h2
    have eq1 : d + C.ofNat (k + 1) * d = C.ofNat (k + 2) * d := by
      have hof : C.ofNat (k + 2) = C.ofNat (k + 1) + 1 := by
        unfold C.ofNat; rw [R.ofNat_succ, C.ofR_add]; rfl
      rw [hof, C.right_distrib, C.one_mul, C.add_comm]
    rwa [eq1] at hadd

/-- Entire predicate: all derivatives of all orders exist everywhere on `C`. -/
def EntireC (g : C → C) : Prop :=
  ∀ k : Nat, ∀ t : C, ∃ d : C, HasNthComplexDeriv g k t d

theorem entireC_deriv {g : C → C} (hg : EntireC g) :
    ∃ g' : C → C, (∀ t, HasComplexDerivAt g (g' t) t) ∧ EntireC g' := by
  obtain ⟨_, g', hg', _⟩ := hg 1 0
  refine ⟨g', hg', fun k t => ?_⟩
  obtain ⟨d, g1, hg1, hd⟩ := hg (k + 1) t
  have heq : g1 = g' := funext fun s => hasComplexDerivAt_unique (hg1 s) (hg' s)
  rw [heq] at hd
  exact ⟨d, hd⟩

theorem entireC_mul_linear (t₀ : C) {q : C → C} (hq : EntireC q) :
    EntireC (fun t => (t - t₀) * q t) := by
  intro k
  induction k generalizing q with
  | zero => intro t; exact ⟨(t - t₀) * q t, rfl⟩
  | succ k ih =>
    intro t
    obtain ⟨q', hq', hq'_ent⟩ := entireC_deriv hq
    have h1 := hq k t
    have h2 := ih hq'_ent t
    obtain ⟨d1, hd1⟩ := h1
    obtain ⟨d2, hd2⟩ := h2
    exact ⟨d1 + d2, fun s => q s + (s - t₀) * q' s, fun s => hasComplexDerivAt_mul_linear t₀ (hq' s),
      hasNthComplexDeriv_add hd1 hd2⟩

theorem entireC_pow_mul (t₀ : C) {h : C → C} (hh : EntireC h) (M : Nat) :
    EntireC (fun t => (t - t₀) ^ M * h t) := by
  induction M with
  | zero =>
    have : (fun t => (t - t₀) ^ 0 * h t) = h := funext fun t => C.one_mul (h t)
    rwa [this]
  | succ m ihm =>
    have : (fun t => (t - t₀) ^ (m + 1) * h t) = (fun t => (t - t₀) * ((t - t₀) ^ m * h t)) :=
      funext fun t => by rw [C.pow_succ, C.mul_comm ((t - t₀) ^ m), C.mul_assoc]
    rw [this]; exact entireC_mul_linear t₀ ihm

theorem hasNthComplexDeriv_pow_mul_zero (t₀ : C) {h : C → C} (hh : EntireC h) :
    ∀ M k : Nat, k < M → HasNthComplexDeriv (fun t => (t - t₀) ^ M * h t) k t₀ 0 := by
  intro M; induction M with
  | zero => intro k hk; omega
  | succ M ih =>
    intro k hk
    have hfun : (fun t => (t - t₀) ^ (M + 1) * h t) = (fun t => (t - t₀) * ((t - t₀) ^ M * h t)) := by
      funext t; rw [C.pow_succ, C.mul_comm ((t - t₀) ^ M), C.mul_assoc]
    rw [hfun]
    cases k with
    | zero => change (t₀ - t₀) * ((t₀ - t₀) ^ M * h t₀) = 0; rw [C.sub_self, C.zero_mul]
    | succ k =>
      obtain ⟨q', hq', hq'_ent⟩ := entireC_deriv (entireC_pow_mul t₀ hh M)
      have hres := hasNthComplexDeriv_mul_sub_succ t₀ k (fun t => (t - t₀) ^ M * h t) 0
        (fun _ => ⟨q', hq', fun j _ => hq'_ent j t₀⟩) (ih k (by omega))
      rwa [C.mul_zero] at hres

theorem hasNthComplexDeriv_pow_mul_eq (t₀ : C) {h : C → C} (hh : EntireC h) :
    ∀ M : Nat, HasNthComplexDeriv (fun t => (t - t₀) ^ M * h t) M t₀ (C.ofNat (fact M) * h t₀) := by
  intro M; induction M with
  | zero => change 1 * h t₀ = 1 * h t₀; rfl
  | succ M ih =>
    have hfun : (fun t => (t - t₀) ^ (M + 1) * h t) = (fun t => (t - t₀) * ((t - t₀) ^ M * h t)) := by
      funext t; rw [C.pow_succ, C.mul_comm ((t - t₀) ^ M), C.mul_assoc]
    rw [hfun]
    obtain ⟨q', hq', hq'_ent⟩ := entireC_deriv (entireC_pow_mul t₀ hh M)
    have hres := hasNthComplexDeriv_mul_sub_succ t₀ M (fun t => (t - t₀) ^ M * h t) (C.ofNat (fact M) * h t₀)
      (fun _ => ⟨q', hq', fun j _ => hq'_ent j t₀⟩) ih
    have eq1 : C.ofNat (M + 1) * (C.ofNat (fact M) * h t₀) = C.ofNat (fact (M + 1)) * h t₀ := by
      rw [← C.mul_assoc, fact]; unfold C.ofNat; rw [← C.ofR_mul, ← R.ofNat_mul]
    rwa [eq1] at hres

/-! ### Section 6: Genus-0 Infinite Products and Elementary Symmetric Expansion -/

def elemSym (r : Nat → R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | N + 1, k + 1 => elemSym r N (k + 1) + r N * elemSym r N k

theorem elemSym_succ_succ (r : Nat → R) (N k : Nat) :
    elemSym r (N + 1) (k + 1) = elemSym r N (k + 1) + r N * elemSym r N k := rfl

theorem elemSym_nonneg {r : Nat → R} (hr : ∀ j, 0 ≤ r j) : ∀ N k : Nat, 0 ≤ elemSym r N k := by
  intro N; induction N with
  | zero =>
    intro k; cases k with
    | zero => exact R.le_of_lt R.zero_lt_one
    | succ _ => exact R.le_refl 0
  | succ N ih =>
    intro k; cases k with
    | zero => exact R.le_of_lt R.zero_lt_one
    | succ k =>
      rw [elemSym_succ_succ]
      have := R.add_le_add (ih (k + 1)) (R.mul_nonneg (hr N) (ih k))
      rwa [R.add_zero] at this

theorem elemSym_mono {r : Nat → R} (hr : ∀ j, 0 ≤ r j) (N k : Nat) :
    elemSym r N k ≤ elemSym r (N + 1) k := by
  cases k with
  | zero =>
    cases N with
    | zero => exact R.le_refl 1
    | succ _ => exact R.le_refl 1
  | succ k =>
    rw [elemSym_succ_succ]
    have hnn := R.mul_nonneg (hr N) (elemSym_nonneg hr N k)
    have := R.add_le_add_right hnn (elemSym r N (k + 1))
    rwa [R.zero_add, R.add_comm] at this

theorem elemSym_gt_zero (r : Nat → R) : ∀ N k : Nat, N < k → elemSym r N k = 0 := by
  intro N; induction N with
  | zero =>
    intro k hk; cases k with
    | zero => omega
    | succ _ => rfl
  | succ N ih =>
    intro k hk; cases k with
    | zero => omega
    | succ k =>
      unfold elemSym
      rw [ih (k + 1) (by omega), ih k (by omega), R.mul_zero, R.add_zero]

theorem pow_add_ge_linear {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ k : Nat, a ^ (k + 1) + R.ofNat (k + 1) * a ^ k * b ≤ (a + b) ^ (k + 1) := by
  intro k; induction k with
  | zero =>
    rw [R.pow_succ, R.pow_zero, R.one_mul, R.pow_succ, R.pow_zero, R.one_mul]
    change a + 1 * 1 * b ≤ a + b
    rw [R.one_mul, R.one_mul]; exact R.le_refl _
  | succ k ih =>
    rw [R.pow_succ (a + b) (k + 1)]
    have h1 := R.mul_le_mul ih (R.le_refl (a + b))
      (by have := R.add_le_add ha hb; rwa [R.add_zero] at this)
      (R.pow_nonneg (by have := R.add_le_add ha hb; rwa [R.add_zero] at this) (k + 1))
    have hexp : (a ^ (k + 1) + R.ofNat (k + 1) * a ^ k * b) * (a + b) =
        (a ^ (k + 2) + R.ofNat (k + 2) * a ^ (k + 1) * b) + R.ofNat (k + 1) * a ^ k * (b * b) := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.pow_succ a (k + 1), R.pow_succ a k]
      have hof : R.ofNat (k + 2) = R.ofNat (k + 1) + 1 := R.ofNat_succ (k + 1)
      rw [hof, R.right_distrib (R.ofNat (k + 1)) 1, R.one_mul, R.right_distrib]
      have t1 : R.ofNat (k + 1) * a ^ k * b * a = R.ofNat (k + 1) * (a ^ k * a) * b := by
        rw [R.mul_assoc (R.ofNat (k + 1) * a ^ k), R.mul_comm b a, ← R.mul_assoc (R.ofNat (k + 1) * a ^ k),
            R.mul_assoc (R.ofNat (k + 1))]
      have t2 : R.ofNat (k + 1) * a ^ k * b * b = R.ofNat (k + 1) * a ^ k * (b * b) := by
        rw [R.mul_assoc]
      rw [t1, t2, R.add_assoc (a ^ k * a * a), R.add_assoc (a ^ k * a * a),
          ← R.add_assoc (R.ofNat (k + 1) * (a ^ k * a) * b)]
    have hbb : 0 ≤ R.ofNat (k + 1) * a ^ k * (b * b) :=
      R.mul_nonneg (R.mul_nonneg (R.ofNat_nonneg _) (R.pow_nonneg ha k)) (R.mul_nonneg hb hb)
    have h2 : a ^ (k + 2) + R.ofNat (k + 2) * a ^ (k + 1) * b ≤
        (a ^ (k + 2) + R.ofNat (k + 2) * a ^ (k + 1) * b) + R.ofNat (k + 1) * a ^ k * (b * b) := by
      have := R.add_le_add_right hbb (a ^ (k + 2) + R.ofNat (k + 2) * a ^ (k + 1) * b)
      rwa [R.zero_add, R.add_comm (R.ofNat (k + 1) * a ^ k * (b * b))] at this
    rw [← hexp] at h2
    exact R.le_trans h2 h1

theorem elemSym_le_pow_div_fact {r : Nat → R} (hr : ∀ j, 0 ≤ r j) :
    ∀ N k : Nat, elemSym r N k ≤ (sumRangeR r N) ^ k * R.inv (R.ofNat (fact k)) := by
  intro N; induction N with
  | zero =>
    intro k; cases k with
    | zero =>
      unfold elemSym; rw [R.pow_zero, fact]
      have hi1 : R.inv 1 = 1 := by calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel 1 (R.ne_of_lt R.zero_lt_one).symm
      change 1 ≤ 1 * R.inv 1; rw [hi1, R.mul_one]; exact R.le_refl 1
    | succ k =>
      unfold elemSym
      exact R.mul_nonneg (R.pow_nonneg (sumRangeR_nonneg hr 0) (k + 1))
        (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos (k + 1)))))
  | succ N ih =>
    intro k; cases k with
    | zero =>
      unfold elemSym; rw [R.pow_zero, fact]
      have hi1 : R.inv 1 = 1 := by calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel 1 (R.ne_of_lt R.zero_lt_one).symm
      change 1 ≤ 1 * R.inv 1; rw [hi1, R.mul_one]; exact R.le_refl 1
    | succ k =>
      unfold elemSym
      rw [sumRangeR_succ]
      let S := sumRangeR r N
      have hS : 0 ≤ S := sumRangeR_nonneg hr N
      have h1 := ih (k + 1)
      have h2 := R.mul_le_mul_of_nonneg_left (ih k) (hr N)
      have hsum := R.add_le_add h1 h2
      have hkp : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
      have hfp : (0 : R) < R.ofNat (fact k) := R.ofNat_pos (fact_pos k)
      have hfkp : (0 : R) < R.ofNat (fact (k + 1)) := R.ofNat_pos (fact_pos (k + 1))
      have hcomb : S ^ (k + 1) * R.inv (R.ofNat (fact (k + 1))) + r N * (S ^ k * R.inv (R.ofNat (fact k))) =
          (S ^ (k + 1) + R.ofNat (k + 1) * S ^ k * r N) * R.inv (R.ofNat (fact (k + 1))) := by
        rw [R.right_distrib]
        congr 1
        rw [fact, R.ofNat_mul, R.inv_mul_eq (R.ne_of_lt hkp).symm (R.ne_of_lt hfp).symm]
        calc r N * (S ^ k * R.inv (R.ofNat (fact k)))
            = (R.ofNat (k + 1) * R.inv (R.ofNat (k + 1))) * (r N * (S ^ k * R.inv (R.ofNat (fact k)))) := by
                rw [R.mul_inv_cancel _ (R.ne_of_lt hkp).symm, R.one_mul]
          _ = R.ofNat (k + 1) * S ^ k * r N * (R.inv (R.ofNat (k + 1)) * R.inv (R.ofNat (fact k))) := by
                rw [R.mul_assoc (R.ofNat (k + 1)), R.mul_assoc (R.ofNat (k + 1)),
                    R.mul_comm (r N) (S ^ k * R.inv (R.ofNat (fact k))),
                    R.mul_assoc (S ^ k) (R.inv (R.ofNat (fact k))) (r N),
                    R.mul_comm (R.inv (R.ofNat (fact k))) (r N),
                    ← R.mul_assoc (S ^ k) (r N),
                    R.mul_comm (R.inv (R.ofNat (k + 1))) (S ^ k * r N * R.inv (R.ofNat (fact k))),
                    R.mul_assoc (S ^ k * r N), R.mul_comm (R.inv (R.ofNat (fact k))) (R.inv (R.ofNat (k + 1))),
                    ← R.mul_assoc (R.ofNat (k + 1)), ← R.mul_assoc (R.ofNat (k + 1))]
      rw [hcomb] at hsum
      have hlin := pow_add_ge_linear hS (hr N) k
      have hfinal := R.mul_le_mul hlin (R.le_refl _) (R.le_of_lt (R.inv_pos hfkp))
        (R.pow_nonneg (by have := R.add_le_add hS (hr N); rwa [R.add_zero] at this) (k + 1))
      exact R.le_trans hsum hfinal

theorem prodRangeC_zero (a : Nat → C) : prodRangeC a 0 = 1 := rfl
theorem prodRangeC_succ (a : Nat → C) (n : Nat) : prodRangeC a (n + 1) = prodRangeC a n * a n := rfl
theorem prodRangeR_zero (a : Nat → R) : prodRangeR a 0 = 1 := rfl
theorem prodRangeR_succ (a : Nat → R) (n : Nat) : prodRangeR a (n + 1) = prodRangeR a n * a n := rfl

theorem prodRangeC_eq_sumRangeC_elemSym (r : Nat → R) (w : C) :
    ∀ N : Nat, prodRangeC (fun j => 1 - w * C.ofR (r j)) N =
      sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k) (N + 1) := by
  intro N; induction N with
  | zero =>
    rw [prodRangeC_zero, sumRangeC_succ, sumRangeC_zero, C.zero_add, C.pow_zero, C.pow_zero, C.one_mul, C.mul_one]
    rfl
  | succ N ih =>
    rw [prodRangeC_succ, ih]
    let fN : Nat → C := fun k => (-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k
    let fN1 : Nat → C := fun k => (-1 : C) ^ k * C.ofR (elemSym r (N + 1) k) * w ^ k
    change sumRangeC fN (N + 1) * (1 - w * C.ofR (r N)) = sumRangeC fN1 (N + 2)
    rw [C.sub_eq_add_neg, C.left_distrib, C.mul_one, C.mul_neg,
        C.mul_comm (sumRangeC fN (N + 1)), ← C.neg_mul, ← sumRangeC_smul]
    have hshift : sumRangeC fN1 (N + 2) = 1 + sumRangeC (fun k => fN1 (k + 1)) (N + 1) := by
      have h : ∀ M : Nat, sumRangeC fN1 (M + 1) = fN1 0 + sumRangeC (fun k => fN1 (k + 1)) M := by
        intro M; induction M with
        | zero => rw [sumRangeC_succ, sumRangeC_zero, sumRangeC_zero, C.zero_add, C.add_zero]
        | succ m ihm => rw [sumRangeC_succ fN1 (m + 1), ihm, sumRangeC_succ, C.add_assoc]
      have h0 : fN1 0 = 1 := by
        dsimp only [fN1]; rw [C.pow_zero, C.pow_zero, C.one_mul, C.mul_one]; rfl
      rw [h (N + 1), h0]
    have hshiftN : sumRangeC fN (N + 1) = 1 + sumRangeC (fun k => fN (k + 1)) N := by
      have h : ∀ M : Nat, sumRangeC fN (M + 1) = fN 0 + sumRangeC (fun k => fN (k + 1)) M := by
        intro M; induction M with
        | zero => rw [sumRangeC_succ, sumRangeC_zero, sumRangeC_zero, C.zero_add, C.add_zero]
        | succ m ihm => rw [sumRangeC_succ fN (m + 1), ihm, sumRangeC_succ, C.add_assoc]
      have h0 : fN 0 = 1 := by
        dsimp only [fN]; rw [C.pow_zero, C.pow_zero, C.one_mul, C.mul_one]
        cases N <;> rfl
      rw [h N, h0]
    have hzero : fN (N + 1) = 0 := by
      dsimp only [fN]; rw [elemSym_gt_zero r N (N + 1) (by omega)]
      change (-1 : C) ^ (N + 1) * 0 * w ^ (N + 1) = 0
      rw [C.mul_zero, C.zero_mul]
    have hterm : ∀ k : Nat, fN1 (k + 1) = fN (k + 1) + (-(w * C.ofR (r N))) * fN k := by
      intro k
      dsimp only [fN1, fN]
      rw [elemSym_succ_succ, C.ofR_add, C.ofR_mul, C.left_distrib, C.right_distrib]
      congr 1
      rw [C.pow_succ (-1 : C) k, C.pow_succ w k, C.mul_neg, C.mul_one, C.neg_mul, C.neg_mul, C.neg_mul]
      congr 1
      calc (-1 : C) ^ k * (C.ofR (r N) * C.ofR (elemSym r N k)) * (w ^ k * w)
          = ((-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k) * (w * C.ofR (r N)) := by
              rw [C.mul_comm (C.ofR (r N)) (C.ofR (elemSym r N k)), ← C.mul_assoc ((-1 : C) ^ k),
                  C.mul_assoc ((-1 : C) ^ k * C.ofR (elemSym r N k)),
                  C.mul_comm (C.ofR (r N)) (w ^ k * w), C.mul_assoc (w ^ k) w (C.ofR (r N)),
                  ← C.mul_assoc ((-1 : C) ^ k * C.ofR (elemSym r N k)) (w ^ k)]
        _ = (w * C.ofR (r N)) * ((-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k) := C.mul_comm _ _
    rw [hshift]
    have hsum_split : sumRangeC (fun k => fN1 (k + 1)) (N + 1) =
        sumRangeC (fun k => fN (k + 1)) (N + 1) + sumRangeC (fun k => (-(w * C.ofR (r N))) * fN k) (N + 1) := by
      have : (fun k => fN1 (k + 1)) = (fun k => fN (k + 1) + (-(w * C.ofR (r N))) * fN k) := funext hterm
      rw [this, sumRangeC_add]
    rw [hsum_split, sumRangeC_succ (fun k => fN (k + 1)) N, hzero, C.add_zero, ← C.add_assoc, ← hshiftN]

theorem elemSym_bdd {r : Nat → R} (hr : ∀ j, 0 ≤ r j) {S : R} (hS : ∀ N, sumRangeR r N ≤ S) (k N : Nat) :
    elemSym r N k ≤ S ^ k * R.inv (R.ofNat (fact k)) := by
  have hSnn : 0 ≤ S := R.le_trans (sumRangeR_nonneg hr N) (hS N)
  have hpow : (sumRangeR r N) ^ k ≤ S ^ k := by
    have h : ∀ m : Nat, (sumRangeR r N) ^ m ≤ S ^ m := by
      intro m; induction m with
      | zero => exact R.le_refl 1
      | succ m ihm => exact R.mul_le_mul ihm (hS N) (sumRangeR_nonneg hr N) (R.pow_nonneg hSnn m)
    exact h k
  exact R.le_trans (elemSym_le_pow_div_fact hr N k)
    (R.mul_le_mul hpow (R.le_refl _) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))) (R.pow_nonneg hSnn k))

noncomputable def elemSymLim (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) (k : Nat) : R :=
  Classical.choose (R.monotone_bdd_converges (fun N => elemSym r N k) (fun N => elemSym_mono hr N k)
    (S ^ k * R.inv (R.ofNat (fact k))) (elemSym_bdd hr hS k))

theorem elemSymLim_spec (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) (k : Nat) :
    R.TendsToR (fun N => elemSym r N k) (elemSymLim r hr S hS k) ∧
    (∀ N, elemSym r N k ≤ elemSymLim r hr S hS k) ∧
    elemSymLim r hr S hS k ≤ S ^ k * R.inv (R.ofNat (fact k)) :=
  Classical.choose_spec (R.monotone_bdd_converges (fun N => elemSym r N k) (fun N => elemSym_mono hr N k)
    (S ^ k * R.inv (R.ofNat (fact k))) (elemSym_bdd hr hS k))

noncomputable def infProdCoeff (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) (k : Nat) : C :=
  (-1 : C) ^ k * C.ofR (elemSymLim r hr S hS k)

theorem infProdCoeff_expBound (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) :
    ExpBound (infProdCoeff r hr S hS) 1 S := by
  have hSnn : 0 ≤ S := R.le_trans (sumRangeR_nonneg hr 0) (hS 0)
  refine ⟨R.le_of_lt R.zero_lt_one, hSnn, fun k => ?_⟩
  unfold infProdCoeff
  rw [C.abs_mul, C.abs_pow, C.abs_neg, C.abs_one, C.abs_ofR]
  have h1p : (1 : R) ^ k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [R.pow_succ, ih, R.one_mul]
  rw [h1p, R.one_mul, R.one_mul]
  have hnn : 0 ≤ elemSymLim r hr S hS k :=
    R.le_trans (elemSym_nonneg hr 0 k) ((elemSymLim_spec r hr S hS k).2.1 0)
  rw [R.abs_of_nonneg hnn]
  exact (elemSymLim_spec r hr S hS k).2.2

noncomputable def infProdFn (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) : C → C :=
  evalPS (infProdCoeff r hr S hS) ⟨1, S, infProdCoeff_expBound r hr S hS⟩

theorem infProdFn_entire (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) :
    EntireC (infProdFn r hr S hS) :=
  evalPS_hasNthComplexDeriv _ _

theorem prodRangeC_tendsTo_infProdFn (r : Nat → R) (hr : ∀ j, 0 ≤ r j) (S : R) (hS : ∀ N, sumRangeR r N ≤ S) (w : C) :
    C.TendsTo (fun N => prodRangeC (fun j => 1 - w * C.ofR (r j)) N) (infProdFn r hr S hS w) := by
  have hSnn : 0 ≤ S := R.le_trans (sumRangeR_nonneg hr 0) (hS 0)
  have hlim_ps := evalPS_tendsTo (infProdCoeff r hr S hS) ⟨1, S, infProdCoeff_expBound r hr S hS⟩ w
  let maj : Nat → R := fun k => (S * C.abs w) ^ k * R.inv (R.ofNat (fact k))
  have hmaj_nn : ∀ k, 0 ≤ maj k := fun k =>
    R.mul_nonneg (R.pow_nonneg (R.mul_nonneg hSnn (C.abs_nonneg w)) k)
      (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k))))
  obtain ⟨B, _, hB⟩ := expSeries_bdd (S * C.abs w) (R.mul_nonneg hSnn (C.abs_nonneg w))
  obtain ⟨Lmaj, hLmaj_lim, _, _⟩ := R.monotone_bdd_converges (sumRangeR maj) (sumRangeR_mono hmaj_nn) B hB
  intro ε hε
  have hε3 : 0 < (ε / 2) / 2 := R.half_pos (R.half_pos hε)
  obtain ⟨Nps, hNps⟩ := hlim_ps (ε / 2) (R.half_pos hε)
  obtain ⟨K, hK⟩ := hLmaj_lim ((ε / 2) / 2 / 2) (R.half_pos hε3)
  -- For each k < K, choose N_k so |elemSym r N k - elemSymLim k| * |w|^k < (ε/4) / (K + 1)
  have hfin : ∀ m : Nat, ∃ Nm : Nat, ∀ N : Nat, Nm ≤ N →
      sumRangeR (fun k => (elemSymLim r hr S hS k - elemSym r N k) * (C.abs w) ^ k) m < (ε / 2) / 2 := by
    intro m
    have hstep : ∀ k : Nat, ∃ Nk : Nat, ∀ N : Nat, Nk ≤ N →
        (elemSymLim r hr S hS k - elemSym r N k) * (C.abs w) ^ k < ((ε / 2) / 2) * R.inv (R.ofNat (m + 1)) := by
      intro k
      have hpos_den : 0 < (C.abs w) ^ k + 1 := R.lt_of_le_of_lt (R.pow_nonneg (C.abs_nonneg w) k) (by
        have := R.add_lt_add_right R.zero_lt_one ((C.abs w) ^ k); rwa [R.zero_add, R.add_comm 1] at this)
      have hη : 0 < ((ε / 2) / 2) * R.inv (R.ofNat (m + 1)) * R.inv ((C.abs w) ^ k + 1) :=
        R.mul_pos (R.mul_pos hε3 (R.inv_pos (R.ofNat_pos (Nat.succ_pos m)))) (R.inv_pos hpos_den)
      obtain ⟨Nk, hNk⟩ := (elemSymLim_spec r hr S hS k).1 _ hη
      refine ⟨Nk, fun N hN => ?_⟩
      have h1 := hNk N hN
      rw [R.abs_sub_comm, R.abs_of_nonneg (by
        have := R.add_le_add_right ((elemSymLim_spec r hr S hS k).2.1 N) (-elemSym r N k)
        rwa [R.add_neg_cancel] at this)] at h1
      have hle1 : (C.abs w) ^ k ≤ (C.abs w) ^ k + 1 := by
        have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) ((C.abs w) ^ k); rwa [R.zero_add, R.add_comm 1] at this
      have hm1 := R.mul_le_mul_of_nonneg_left hle1 (by
        have := R.add_le_add_right ((elemSymLim_spec r hr S hS k).2.1 N) (-elemSym r N k)
        rwa [R.add_neg_cancel] at this)
      have hm2 := R.mul_lt_mul_of_pos_left h1 hpos_den
      rw [R.mul_comm ((C.abs w) ^ k + 1) (elemSymLim r hr S hS k - elemSym r N k),
          R.mul_comm ((C.abs w) ^ k + 1), R.mul_assoc, R.mul_comm (R.inv ((C.abs w) ^ k + 1)),
          R.mul_inv_cancel _ (R.ne_of_lt hpos_den).symm, R.mul_one] at hm2
      exact R.lt_of_le_of_lt hm1 hm2
    have haux : ∀ j : Nat, j ≤ m → ∃ Nj : Nat, ∀ N : Nat, Nj ≤ N →
        sumRangeR (fun k => (elemSymLim r hr S hS k - elemSym r N k) * (C.abs w) ^ k) j ≤
        R.ofNat j * (((ε / 2) / 2) * R.inv (R.ofNat (m + 1))) := by
      intro j; induction j with
      | zero =>
        intro _; refine ⟨0, fun _ _ => ?_⟩
        rw [sumRangeR_zero]; change 0 ≤ 0 * _; rw [R.zero_mul]; exact R.le_refl 0
      | succ j ihj =>
        intro hj
        obtain ⟨N1, hN1⟩ := ihj (by omega)
        obtain ⟨N2, hN2⟩ := hstep j
        refine ⟨max N1 N2, fun N hN => ?_⟩
        rw [sumRangeR_succ, R.ofNat_succ, R.right_distrib, R.one_mul]
        exact R.add_le_add (hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN))
          (R.le_of_lt (hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN)))
    obtain ⟨Nm, hNm⟩ := haux m (Nat.le_refl m)
    refine ⟨Nm, fun N hN => ?_⟩
    have hlt_m : R.ofNat m < R.ofNat (m + 1) := R.ofNat_lt_ofNat (by omega)
    have hmul : R.ofNat m * (((ε / 2) / 2) * R.inv (R.ofNat (m + 1))) <
        R.ofNat (m + 1) * (((ε / 2) / 2) * R.inv (R.ofNat (m + 1))) := by
      rw [R.mul_comm (R.ofNat m), R.mul_comm (R.ofNat (m + 1))]
      exact R.mul_lt_mul_of_pos_left hlt_m (R.mul_pos hε3 (R.inv_pos (R.ofNat_pos (Nat.succ_pos m))))
    have heq : R.ofNat (m + 1) * (((ε / 2) / 2) * R.inv (R.ofNat (m + 1))) = (ε / 2) / 2 := by
      rw [R.mul_comm ((ε / 2) / 2), ← R.mul_assoc, R.mul_inv_cancel _ (R.ne_of_lt (R.ofNat_pos (Nat.succ_pos m))).symm, R.one_mul]
    rw [heq] at hmul
    exact R.lt_of_le_of_lt (hNm N hN) hmul
  obtain ⟨Nfin, hNfin⟩ := hfin K
  refine ⟨max Nps (max K Nfin), fun N hN => ?_⟩
  have hN_ps : Nps ≤ N + 1 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hN) (by omega)
  have hN_K : K ≤ N + 1 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)) (by omega)
  have hN_fin : Nfin ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)
  dsimp only
  rw [prodRangeC_eq_sumRangeC_elemSym r w N]
  let P := sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k) (N + 1)
  let Qs := sumRangeC (fun k => infProdCoeff r hr S hS k * w ^ k) (N + 1)
  have hsplit : P - infProdFn r hr S hS w = (P - Qs) + (Qs - infProdFn r hr S hS w) :=
    (C.sub_add_sub_cancel P Qs _).symm
  change C.abs (P - infProdFn r hr S hS w) < ε
  rw [hsplit]
  have ht2 : C.abs (Qs - infProdFn r hr S hS w) < ε / 2 := hNps (N + 1) hN_ps
  have ht1 : C.abs (P - Qs) < ε / 2 := by
    have hdiff_eq : P - Qs = sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSym r N k - elemSymLim r hr S hS k) * w ^ k) (N + 1) := by
      dsimp only [P, Qs, infProdCoeff]
      have h : ∀ M : Nat,
          sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k) M -
          sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSymLim r hr S hS k) * w ^ k) M =
          sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSym r N k - elemSymLim r hr S hS k) * w ^ k) M := by
        intro M; induction M with
        | zero => rw [sumRangeC_zero, sumRangeC_zero, sumRangeC_zero, C.sub_self]
        | succ m ihm =>
          rw [sumRangeC_succ, sumRangeC_succ, sumRangeC_succ, ← ihm]
          let A := sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSym r N k) * w ^ k) m
          let B' := sumRangeC (fun k => (-1 : C) ^ k * C.ofR (elemSymLim r hr S hS k) * w ^ k) m
          have hterm : (-1 : C) ^ m * C.ofR (elemSym r N m) * w ^ m - (-1 : C) ^ m * C.ofR (elemSymLim r hr S hS m) * w ^ m =
              (-1 : C) ^ m * C.ofR (elemSym r N m - elemSymLim r hr S hS m) * w ^ m := by
            rw [C.ofR_sub, C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib, C.mul_neg, C.right_distrib, C.neg_mul]
          rw [← hterm]
          let X := (-1 : C) ^ m * C.ofR (elemSym r N m) * w ^ m
          let Y := (-1 : C) ^ m * C.ofR (elemSymLim r hr S hS m) * w ^ m
          change (A + X) - (B' + Y) = (A - B') + (X - Y)
          rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add,
              C.add_assoc A, C.add_comm X (-B' + -Y), C.add_assoc (-B'), C.add_comm (-Y) X, ← C.add_assoc A]
      exact h (N + 1)
    rw [hdiff_eq]
    have hab : ∀ k : Nat, C.abs ((-1 : C) ^ k * C.ofR (elemSym r N k - elemSymLim r hr S hS k) * w ^ k) ≤
        (elemSymLim r hr S hS k - elemSym r N k) * (C.abs w) ^ k := by
      intro k
      rw [C.abs_mul, C.abs_mul, C.abs_pow, C.abs_pow, C.abs_neg, C.abs_one, C.abs_ofR, R.abs_sub_comm]
      have h1p : (1 : R) ^ k = 1 := by induction k with | zero => rfl | succ k ih => rw [R.pow_succ, ih, R.one_mul]
      rw [h1p, R.one_mul, R.abs_of_nonneg (by
        have := R.add_le_add_right ((elemSymLim_spec r hr S hS k).2.1 N) (-elemSym r N k)
        rwa [R.add_neg_cancel] at this)]
      exact R.le_refl _
    have hle_sum := abs_sumRangeC_le hab (N + 1)
    obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hN_K
    rw [hD, sumRangeR_shift] at hle_sum
    have htail_le : sumRangeR (fun r' => (elemSymLim r hr S hS (K + r') - elemSym r N (K + r')) * (C.abs w) ^ (K + r')) D ≤
        sumRangeR maj (K + D) - sumRangeR maj K := by
      have hterm_le : ∀ r' : Nat, (elemSymLim r hr S hS (K + r') - elemSym r N (K + r')) * (C.abs w) ^ (K + r') ≤ maj (K + r') := by
        intro r'
        have h1 : elemSymLim r hr S hS (K + r') - elemSym r N (K + r') ≤ elemSymLim r hr S hS (K + r') := by
          have hnn := elemSym_nonneg hr N (K + r')
          have hneg : -elemSym r N (K + r') ≤ 0 := by have := R.add_le_add_right hnn (-elemSym r N (K + r')); rwa [R.zero_add, R.add_neg_cancel] at this
          have := R.add_le_add_right hneg (elemSymLim r hr S hS (K + r'))
          rwa [R.zero_add, R.add_comm (-elemSym r N (K + r'))] at this
        have h2 := R.le_trans h1 (elemSymLim_spec r hr S hS (K + r')).2.2
        have h3 := R.mul_le_mul h2 (R.le_refl ((C.abs w) ^ (K + r'))) (R.pow_nonneg (C.abs_nonneg w) _)
          (R.mul_nonneg (R.pow_nonneg hSnn _) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos _)))))
        dsimp only [maj]
        rw [R.pow_mul_distrib S (C.abs w) (K + r')]
        have eq1 : S ^ (K + r') * R.inv (R.ofNat (fact (K + r'))) * (C.abs w) ^ (K + r') =
            S ^ (K + r') * (C.abs w) ^ (K + r') * R.inv (R.ofNat (fact (K + r'))) := by
          rw [R.mul_assoc (S ^ (K + r')), R.mul_comm (R.inv _) ((C.abs w) ^ (K + r')), ← R.mul_assoc (S ^ (K + r'))]
        rwa [eq1] at h3
      have h1 := sumRangeR_le_sumRangeR hterm_le D
      have h2 : sumRangeR (fun r' => maj (K + r')) D = sumRangeR maj (K + D) - sumRangeR maj K := by
        have := sumRangeR_shift maj K D
        rw [this, R.add_comm (sumRangeR maj K), R.add_sub_cancel]
      rwa [← h2]
    have htail_lt : sumRangeR maj (K + D) - sumRangeR maj K < (ε / 2) / 2 := by
      have h1 := hK (K + D) (by omega)
      have h2 := hK K (Nat.le_refl K); rw [R.abs_sub_comm] at h2
      have htri : R.abs (sumRangeR maj (K + D) - sumRangeR maj K) ≤
          R.abs (sumRangeR maj (K + D) - Lmaj) + R.abs (Lmaj - sumRangeR maj K) := by
        rw [← R.sub_add_sub_cancel (sumRangeR maj (K + D)) Lmaj (sumRangeR maj K)]; exact R.abs_add_le _ _
      have hsum := R.add_lt_add h1 h2; rw [R.half_add_half] at hsum
      exact R.lt_of_le_of_lt (R.le_trans (R.le_abs_self _) htri) hsum
    have hpart1 := hNfin N hN_fin
    have hsum := R.add_lt_add hpart1 (R.lt_of_le_of_lt htail_le htail_lt)
    rw [R.half_add_half] at hsum
    rw [hD]
    exact R.lt_of_le_of_lt hle_sum hsum
  have hsum := R.add_lt_add ht1 ht2; rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt (C.abs_add_le _ _) hsum

/-! ### Section 7: Resolution of Bandura & Skaskiv (2015), Problem 14 -/

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n := rfl

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

theorem tri_strict_mono {a b : Nat} (ha : 1 ≤ a) (h : a < b) : tri a < tri b := by
  have h1 : a + 1 ≤ b := h
  have h2 : tri (a + 1) ≤ tri b := tri_mono h1
  rw [tri_succ] at h2; omega

def blockOfGo : Nat → Nat → Nat → Nat
  | 0, _, j => j
  | fuel + 1, k, j => if k < j then j else blockOfGo fuel (k - j) (j + 1)

def blockOf (k : Nat) : Nat := blockOfGo k k 1

theorem blockOfGo_spec : ∀ fuel k j : Nat, k ≤ fuel → 1 ≤ j →
    let b := blockOfGo fuel k j
    j ≤ b ∧ tri b ≤ tri j + k ∧ tri j + k < tri (b + 1) := by
  intro fuel; induction fuel with
  | zero =>
    intro k j hk hj
    have hk0 : k = 0 := by omega
    subst hk0; unfold blockOfGo
    refine ⟨Nat.le_refl j, by omega, ?_⟩
    rw [tri_succ]; omega
  | succ fuel ih =>
    intro k j hk hj
    unfold blockOfGo
    split
    · next hlt =>
      refine ⟨Nat.le_refl j, by omega, ?_⟩
      rw [tri_succ]; omega
    · next hge =>
      have hsub : k - j ≤ fuel := by omega
      have hres := ih (k - j) (j + 1) hsub (by omega)
      have heq : tri (j + 1) + (k - j) = tri j + k := by rw [tri_succ]; omega
      rw [heq] at hres
      exact ⟨by omega, hres.2.1, hres.2.2⟩

theorem blockOf_spec (k : Nat) :
    1 ≤ blockOf k ∧ tri (blockOf k) ≤ k ∧ k < tri (blockOf k + 1) := by
  have h := blockOfGo_spec k k 1 (Nat.le_refl k) (Nat.le_refl 1)
  have htri1 : tri 1 = 0 := rfl
  rw [htri1, Nat.zero_add] at h
  exact h

theorem blockOf_eq_of_bounds {k j : Nat} (_hj : 1 ≤ j) (hlo : tri j ≤ k) (hhi : k < tri (j + 1)) :
    blockOf k = j := by
  obtain ⟨hb1, hblo, hbhi⟩ := blockOf_spec k
  apply Nat.le_antisymm
  · apply Classical.byContradiction; intro hgt
    have h1 : j + 1 ≤ blockOf k := by omega
    have h2 : tri (j + 1) ≤ tri (blockOf k) := tri_mono h1
    omega
  · apply Classical.byContradiction; intro hlt
    have h1 : blockOf k + 1 ≤ j := by omega
    have h2 : tri (blockOf k + 1) ≤ tri j := tri_mono h1
    omega

theorem blockOf_mono {k1 k2 : Nat} (h : k1 ≤ k2) : blockOf k1 ≤ blockOf k2 := by
  obtain ⟨h1, hlo1, hhi1⟩ := blockOf_spec k1
  obtain ⟨h2, hlo2, hhi2⟩ := blockOf_spec k2
  apply Classical.byContradiction; intro hgt
  have hle : blockOf k2 + 1 ≤ blockOf k1 := by omega
  have htri : tri (blockOf k2 + 1) ≤ tri (blockOf k1) := tri_mono hle
  omega

theorem le_tri_succ (N : Nat) : N ≤ tri (N + 2) := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [tri_succ]; omega

noncomputable def radInv (k : Nat) : R := R.inv (R.ofNat (2 ^ blockOf k))

theorem radInv_pos (k : Nat) : 0 < radInv k :=
  R.inv_pos (R.ofNat_pos (Nat.pow_pos (by omega)))

theorem radInv_nonneg (k : Nat) : 0 ≤ radInv k := R.le_of_lt (radInv_pos k)

theorem sumRangeR_radInv_tri (J : Nat) :
    sumRangeR radInv (tri (J + 1)) =
      sumRangeR (fun j => R.ofNat (j + 1) * R.inv (R.ofNat (2 ^ (j + 1)))) J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [tri_succ, sumRangeR_shift, ih, sumRangeR_succ]
    congr 1
    have hconst : ∀ r : Nat, r < J + 1 → radInv (tri (J + 1) + r) = R.inv (R.ofNat (2 ^ (J + 1))) := by
      intro r hr
      unfold radInv
      have hb : blockOf (tri (J + 1) + r) = J + 1 :=
        blockOf_eq_of_bounds (by omega) (by omega) (by rw [tri_succ (J + 1)]; omega)
      rw [hb]
    have hsum_c : ∀ m : Nat, m ≤ J + 1 →
        sumRangeR (fun r => radInv (tri (J + 1) + r)) m = R.ofNat m * R.inv (R.ofNat (2 ^ (J + 1))) := by
      intro m; induction m with
      | zero => intro _; rw [sumRangeR_zero]; change 0 = 0 * _; rw [R.zero_mul]
      | succ m ihm =>
        intro hm
        rw [sumRangeR_succ, ihm (by omega), hconst m (by omega), R.ofNat_succ, R.right_distrib, R.one_mul]
    exact hsum_c (J + 1) (Nat.le_refl _)

theorem sumRangeR_j_div_pow2 (J : Nat) :
    sumRangeR (fun j => R.ofNat (j + 1) * R.inv (R.ofNat (2 ^ (j + 1)))) J +
    R.ofNat (J + 2) * R.inv (R.ofNat (2 ^ J)) = 2 := by
  induction J with
  | zero =>
    rw [sumRangeR_zero, R.zero_add]
    have h1 : (R.ofNat (2 ^ 0) : R) = 1 := rfl
    rw [h1]
    have hi1 : R.inv 1 = 1 := by calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
      _ = 1 := R.mul_inv_cancel 1 (R.ne_of_lt R.zero_lt_one).symm
    rw [hi1, R.mul_one]; rfl
  | succ J ih =>
    rw [sumRangeR_succ, R.add_assoc]
    have h2pos : (0 : R) < R.ofNat (2 ^ J) := R.ofNat_pos (Nat.pow_pos (by omega))
    have hpow : R.ofNat (2 ^ (J + 1)) = R.ofNat (2 ^ J) * 2 := by rw [Nat.pow_succ, R.ofNat_mul]; rfl
    have hstep : R.ofNat (J + 1) * R.inv (R.ofNat (2 ^ (J + 1))) + R.ofNat (J + 3) * R.inv (R.ofNat (2 ^ (J + 1))) =
        R.ofNat (J + 2) * R.inv (R.ofNat (2 ^ J)) := by
      rw [← R.right_distrib, ← R.ofNat_add]
      have heq : (J + 1) + (J + 3) = (J + 2) * 2 := by omega
      rw [heq, R.ofNat_mul, hpow, R.inv_mul_eq (R.ne_of_lt h2pos).symm (R.ne_of_lt R.zero_lt_two).symm]
      change R.ofNat (J + 2) * 2 * (R.inv (R.ofNat (2 ^ J)) * R.inv 2) = R.ofNat (J + 2) * R.inv (R.ofNat (2 ^ J))
      rw [R.mul_assoc (R.ofNat (J + 2)), R.mul_comm (R.inv (R.ofNat (2 ^ J))) (R.inv 2),
          ← R.mul_assoc 2 (R.inv 2), R.mul_inv_cancel 2 (R.ne_of_lt R.zero_lt_two).symm, R.one_mul]
    rw [hstep]
    exact ih

theorem sumRangeR_radInv_le_two (N : Nat) : sumRangeR radInv N ≤ 2 := by
  have h1 : sumRangeR radInv N ≤ sumRangeR radInv (tri (N + 2)) :=
    sumRangeR_mono_le radInv_nonneg (le_tri_succ N)
  rw [sumRangeR_radInv_tri (N + 1)] at h1
  have h2 := sumRangeR_j_div_pow2 (N + 1)
  have hnn : 0 ≤ R.ofNat (N + 3) * R.inv (R.ofNat (2 ^ (N + 1))) :=
    R.mul_nonneg (R.ofNat_nonneg _) (R.le_of_lt (R.inv_pos (R.ofNat_pos (Nat.pow_pos (by omega)))))
  have h3 : sumRangeR (fun j => R.ofNat (j + 1) * R.inv (R.ofNat (2 ^ (j + 1)))) (N + 1) ≤ 2 := by
    have := R.add_le_add_right hnn (sumRangeR (fun j => R.ofNat (j + 1) * R.inv (R.ofNat (2 ^ (j + 1)))) (N + 1))
    rw [R.zero_add, R.add_comm] at this
    rwa [h2] at this
  exact R.le_trans h1 h3

/-- Tail bound: for `M ≥ 1` and `J₀ = 2 * M + 4`, `2^M * ∑_{k ≥ tri J₀} radInv k ≤ 1/2`. -/
theorem radInv_tail_bound {M : Nat} (hM : 1 ≤ M) (N : Nat) (_hN : tri (2 * M + 4) ≤ N) :
    R.ofNat (2 ^ M) * (sumRangeR radInv N - sumRangeR radInv (tri (2 * M + 4))) ≤ R.inv 2 := by
  let J0 := 2 * M + 4
  have h1 : sumRangeR radInv N ≤ sumRangeR radInv (tri (N + 2)) :=
    sumRangeR_mono_le radInv_nonneg (le_tri_succ N)
  have h2 : sumRangeR radInv (tri (N + 2)) ≤ 2 := sumRangeR_radInv_le_two _
  have h3 := sumRangeR_j_div_pow2 (2 * M + 3)
  rw [← sumRangeR_radInv_tri (2 * M + 3)] at h3
  have hdiff : sumRangeR radInv N - sumRangeR radInv (tri (2 * M + 4)) ≤
      R.ofNat (2 * M + 5) * R.inv (R.ofNat (2 ^ (2 * M + 3))) := by
    have h4 : 2 - sumRangeR radInv (tri (2 * M + 4)) = R.ofNat (2 * M + 5) * R.inv (R.ofNat (2 ^ (2 * M + 3))) := by
      have hadd : (2 * M + 3) + 1 = 2 * M + 4 := by omega
      have hadd2 : (2 * M + 3) + 2 = 2 * M + 5 := by omega
      rw [hadd, hadd2] at h3
      rw [← h3, R.add_comm (sumRangeR radInv (tri (2 * M + 4))), R.add_sub_cancel]
    rw [← h4]
    exact R.add_le_add_right (R.le_trans h1 h2) (-sumRangeR radInv (tri (2 * M + 4)))
  have hmul := R.mul_le_mul_of_nonneg_left hdiff (R.ofNat_nonneg (2 ^ M))
  have hpow_split : 2 ^ (2 * M + 3) = 2 ^ M * 2 ^ (M + 3) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2M_pos : (0 : R) < R.ofNat (2 ^ M) := R.ofNat_pos (Nat.pow_pos (by omega))
  have h2M3_pos : (0 : R) < R.ofNat (2 ^ (M + 3)) := R.ofNat_pos (Nat.pow_pos (by omega))
  have heq : R.ofNat (2 ^ M) * (R.ofNat (2 * M + 5) * R.inv (R.ofNat (2 ^ (2 * M + 3)))) =
      R.ofNat (2 * M + 5) * R.inv (R.ofNat (2 ^ (M + 3))) := by
    rw [hpow_split, R.ofNat_mul, R.inv_mul_eq (R.ne_of_lt h2M_pos).symm (R.ne_of_lt h2M3_pos).symm]
    rw [R.mul_comm (R.ofNat (2 * M + 5)), ← R.mul_assoc (R.ofNat (2 ^ M)),
        ← R.mul_assoc (R.ofNat (2 ^ M)), R.mul_inv_cancel _ (R.ne_of_lt h2M_pos).symm, R.one_mul, R.mul_comm]
  rw [heq] at hmul
  have hnat : (2 * M + 5) * 2 ≤ 2 ^ (M + 3) := by
    have hlin : ∀ k : Nat, 2 * (k + 1) + 5 ≤ 2 ^ (k + 3) := by
      intro k; induction k with
      | zero => omega
      | succ k ih => rw [Nat.pow_succ]; omega
    have hM1 : (M - 1) + 1 = M := by omega
    have hM2 := hlin (M - 1)
    have hM3 : (M - 1) + 3 = M + 2 := by omega
    rw [hM1, hM3] at hM2
    have hpow3 : 2 ^ (M + 3) = 2 ^ (M + 2) * 2 := Nat.pow_succ 2 (M + 2)
    omega
  have hle_half : R.ofNat (2 * M + 5) * R.inv (R.ofNat (2 ^ (M + 3))) ≤ R.inv 2 := by
    have h1' : R.ofNat (2 * M + 5) * 2 ≤ R.ofNat (2 ^ (M + 3)) := by
      have := R.ofNat_le_ofNat hnat; rwa [R.ofNat_mul] at this
    have h2' := R.mul_le_mul_of_nonneg_left h1' (R.le_of_lt (R.inv_pos h2M3_pos))
    rw [R.mul_comm (R.inv (R.ofNat (2 ^ (M + 3)))) (R.ofNat (2 ^ (M + 3))),
        R.mul_inv_cancel _ (R.ne_of_lt h2M3_pos).symm] at h2'
    have h3' := R.mul_le_mul_of_nonneg_left h2' (R.le_of_lt (R.inv_pos R.zero_lt_two))
    rw [R.mul_one] at h3'
    have eq1 : R.inv 2 * (R.inv (R.ofNat (2 ^ (M + 3))) * (R.ofNat (2 * M + 5) * 2)) =
        R.ofNat (2 * M + 5) * R.inv (R.ofNat (2 ^ (M + 3))) := by
      rw [R.mul_comm (R.ofNat (2 * M + 5)) 2, ← R.mul_assoc (R.inv (R.ofNat (2 ^ (M + 3)))),
          R.mul_comm (R.inv (R.ofNat (2 ^ (M + 3)))) 2, R.mul_assoc 2,
          ← R.mul_assoc (R.inv 2) 2, R.mul_comm (R.inv 2) 2,
          R.mul_inv_cancel 2 (R.ne_of_lt R.zero_lt_two).symm, R.one_mul, R.mul_comm]
    rwa [eq1] at h3'
  exact R.le_trans hmul hle_half

/-- Bernoulli / product inequality: for `0 ≤ y k ≤ 1`, `1 - ∑ y k ≤ ∏ (1 - y k)`. -/
theorem one_sub_sum_le_prodRangeR (y : Nat → R) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) :
    ∀ N : Nat, 1 - sumRangeR y N ≤ prodRangeR (fun k => 1 - y k) N := by
  intro N; induction N with
  | zero => rw [sumRangeR_zero, prodRangeR_zero, R.sub_zero]; exact R.le_refl 1
  | succ N ih =>
    rw [sumRangeR_succ, prodRangeR_succ]
    have h1y_nn : 0 ≤ 1 - y N := by
      have := R.add_le_add_right (hy N).2 (-y N); rwa [R.add_neg_cancel] at this
    have hm := R.mul_le_mul ih (R.le_refl (1 - y N)) h1y_nn (by
      have hprod_nn : ∀ M : Nat, 0 ≤ prodRangeR (fun k => 1 - y k) M := by
        intro M; induction M with
        | zero => exact R.le_of_lt R.zero_lt_one
        | succ m ihm =>
          rw [prodRangeR_succ]
          exact R.mul_nonneg ihm (by have := R.add_le_add_right (hy m).2 (-y m); rwa [R.add_neg_cancel] at this)
      exact hprod_nn N)
    have hexp : (1 - sumRangeR y N) * (1 - y N) = (1 - (sumRangeR y N + y N)) + sumRangeR y N * y N := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
          R.left_distrib, R.right_distrib, R.right_distrib, R.one_mul, R.mul_one,
          R.neg_mul, R.mul_neg, R.mul_neg, R.neg_neg, R.one_mul,
          R.add_assoc 1, R.add_assoc 1, ← R.add_assoc (-sumRangeR y N) (-y N), ← R.add_assoc 1]
    have hsy : 0 ≤ sumRangeR y N * y N := R.mul_nonneg (sumRangeR_nonneg (fun k => (hy k).1) N) (hy N).1
    have h2 : 1 - (sumRangeR y N + y N) ≤ (1 - sumRangeR y N) * (1 - y N) := by
      rw [hexp]
      have := R.add_le_add_right hsy (1 - (sumRangeR y N + y N))
      rwa [R.zero_add, R.add_comm (sumRangeR y N * y N)] at this
    exact R.le_trans h2 hm

/-! #### The Canonical Product `f_base` and Cofactor `h_cofactor M` -/

noncomputable def fBase : C → C := infProdFn radInv radInv_nonneg 2 sumRangeR_radInv_le_two

theorem fBase_entire : EntireC fBase := infProdFn_entire radInv radInv_nonneg 2 sumRangeR_radInv_le_two

theorem fBase_tendsTo (w : C) :
    C.TendsTo (fun N => prodRangeC (fun j => 1 - w * C.ofR (radInv j)) N) (fBase w) :=
  prodRangeC_tendsTo_infProdFn radInv radInv_nonneg 2 sumRangeR_radInv_le_two w

noncomputable def radOmit (M k : Nat) : R :=
  if blockOf k = M then 0 else radInv k

theorem radOmit_nonneg (M k : Nat) : 0 ≤ radOmit M k := by
  unfold radOmit; split; exact R.le_refl 0; exact radInv_nonneg k

theorem radOmit_le (M k : Nat) : radOmit M k ≤ radInv k := by
  unfold radOmit; split; exact radInv_nonneg k; exact R.le_refl _

theorem sumRangeR_radOmit_le_two (M N : Nat) : sumRangeR (radOmit M) N ≤ 2 :=
  R.le_trans (sumRangeR_le_sumRangeR (radOmit_le M) N) (sumRangeR_radInv_le_two N)

noncomputable def hCofactor (M : Nat) : C → C :=
  infProdFn (radOmit M) (radOmit_nonneg M) 2 (sumRangeR_radOmit_le_two M)

theorem hCofactor_entire (M : Nat) : EntireC (hCofactor M) :=
  infProdFn_entire (radOmit M) (radOmit_nonneg M) 2 (sumRangeR_radOmit_le_two M)

theorem hCofactor_tendsTo (M : Nat) (w : C) :
    C.TendsTo (fun N => prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) N) (hCofactor M w) :=
  prodRangeC_tendsTo_infProdFn (radOmit M) (radOmit_nonneg M) 2 (sumRangeR_radOmit_le_two M) w

theorem prodRangeC_factor_block {M : Nat} (hM : 1 ≤ M) (w : C) :
    ∀ N : Nat, tri (M + 1) ≤ N →
      prodRangeC (fun j => 1 - w * C.ofR (radInv j)) N =
        (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ M *
        prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) N := by
  intro N hN
  -- First show equality at N = tri (M + 1), then induct on N ≥ tri (M + 1)
  have hbase : prodRangeC (fun j => 1 - w * C.ofR (radInv j)) (tri (M + 1)) =
      (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ M *
      prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) (tri (M + 1)) := by
    have hpre : ∀ K : Nat, K ≤ tri M →
        prodRangeC (fun j => 1 - w * C.ofR (radInv j)) K =
        prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) K := by
      intro K; induction K with
      | zero => intro _; rfl
      | succ K ih =>
        intro hK
        rw [prodRangeC_succ, prodRangeC_succ, ih (by omega)]
        congr 1; unfold radOmit
        have hne : blockOf K ≠ M := by
          intro heq
          have := (blockOf_spec K).2.1
          rw [heq] at this; omega
        simp only [hne, ↓reduceIte]
    have hblk : ∀ r : Nat, r ≤ M →
        prodRangeC (fun j => 1 - w * C.ofR (radInv j)) (tri M + r) =
        (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ r *
        prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) (tri M + r) := by
      intro r; induction r with
      | zero =>
        intro _; rw [Nat.add_zero, C.pow_zero, C.one_mul]; exact hpre (tri M) (Nat.le_refl _)
      | succ r ihr =>
        intro hr
        rw [← Nat.add_assoc, prodRangeC_succ, prodRangeC_succ, ihr (by omega)]
        have hb : blockOf (tri M + r) = M :=
          blockOf_eq_of_bounds hM (by omega) (by rw [tri_succ]; omega)
        have hrad : radInv (tri M + r) = R.inv (R.ofNat (2 ^ M)) := by unfold radInv; rw [hb]
        have homit : radOmit M (tri M + r) = 0 := by unfold radOmit; simp only [hb, ↓reduceIte]
        rw [hrad, homit]
        change (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ r *
               prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) (tri M + r) *
               (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) =
               (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ (r + 1) *
               (prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) (tri M + r) * (1 - w * 0))
        rw [C.mul_zero, C.sub_zero, C.mul_one, C.pow_succ,
            C.mul_assoc ((1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ r),
            C.mul_comm (prodRangeC (fun j => 1 - w * C.ofR (radOmit M j)) (tri M + r)),
            ← C.mul_assoc]
    rw [tri_succ]; exact hblk M (Nat.le_refl M)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction d with
  | zero => rw [Nat.add_zero]; exact hbase
  | succ d ihd =>
    rw [← Nat.add_assoc, prodRangeC_succ, prodRangeC_succ, ihd, C.mul_assoc]
    congr 2
    unfold radOmit
    have hne : blockOf (tri (M + 1) + d) ≠ M := by
      intro heq
      have := (blockOf_spec (tri (M + 1) + d)).2.2
      rw [heq] at this; omega
    simp only [hne, ↓reduceIte]

theorem fBase_eq_factor_mul_hCofactor {M : Nat} (hM : 1 ≤ M) (w : C) :
    fBase w = (1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ M * hCofactor M w := by
  have h1 := fBase_tendsTo w
  have h2 := C.tendsTo_smul ((1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ M) (hCofactor_tendsTo M w)
  have h2' : C.TendsTo (fun N => prodRangeC (fun j => 1 - w * C.ofR (radInv j)) N)
      ((1 - w * C.ofR (R.inv (R.ofNat (2 ^ M)))) ^ M * hCofactor M w) := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := h2 ε hε
    refine ⟨max N0 (tri (M + 1)), fun N hN => ?_⟩
    dsimp only
    rw [prodRangeC_factor_block hM w N (Nat.le_trans (Nat.le_max_right _ _) hN)]
    exact hN0 N (Nat.le_trans (Nat.le_max_left _ _) hN)
  exact C.tendsTo_unique h1 h2'

theorem hCofactor_ne_zero {M : Nat} (hM : 1 ≤ M) : hCofactor M (C.ofNat (2 ^ M)) ≠ 0 := by
  let wM : C := C.ofNat (2 ^ M)
  let xM : R := R.ofNat (2 ^ M)
  let N0 : Nat := tri (2 * M + 4)
  have hreal : ∀ N : Nat, prodRangeC (fun j => 1 - wM * C.ofR (radOmit M j)) N =
      C.ofR (prodRangeR (fun j => 1 - xM * radOmit M j) N) := by
    intro N; induction N with
    | zero => rfl
    | succ N ih =>
      rw [prodRangeC_succ, prodRangeR_succ, ih, C.ofR_mul]
      congr 1; unfold wM xM C.ofNat; rw [C.ofR_sub, C.ofR_mul]; rfl
  -- Prefix product P0 = prodRangeR ... N0 is nonzero
  have hfac_ne : ∀ j : Nat, 1 - xM * radOmit M j ≠ 0 := by
    intro j
    unfold radOmit
    cases Classical.em (blockOf j = M) with
    | inl heq =>
      simp only [heq, ↓reduceIte, R.mul_zero, R.sub_zero]
      exact (R.ne_of_lt R.zero_lt_one).symm
    | inr hne =>
      simp only [hne, ↓reduceIte]
      intro h0
      have h1 : xM * radInv j = 1 := by
        calc xM * radInv j = 0 + xM * radInv j := (R.zero_add _).symm
          _ = (1 - xM * radInv j) + xM * radInv j := by rw [h0]
          _ = 1 := R.sub_add_cancel _ _
      unfold radInv xM at h1
      have hpos : (0 : R) < R.ofNat (2 ^ blockOf j) := R.ofNat_pos (Nat.pow_pos (by omega))
      have h2 : R.ofNat (2 ^ M) = R.ofNat (2 ^ blockOf j) := by
        calc R.ofNat (2 ^ M) = (R.ofNat (2 ^ M) * R.inv (R.ofNat (2 ^ blockOf j))) * R.ofNat (2 ^ blockOf j) := by
              rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel _ (R.ne_of_lt hpos).symm, R.mul_one]
          _ = 1 * R.ofNat (2 ^ blockOf j) := by rw [h1]
          _ = R.ofNat (2 ^ blockOf j) := R.one_mul _
      rcases Nat.lt_trichotomy (blockOf j) M with hlt | heq | hgt
      · have hlt2 : 2 ^ blockOf j < 2 ^ M := Nat.pow_lt_pow_right (by omega) hlt
        exact R.ne_of_lt (R.ofNat_lt_ofNat hlt2) h2.symm
      · exact hne heq
      · have hlt2 : 2 ^ M < 2 ^ blockOf j := Nat.pow_lt_pow_right (by omega) hgt
        exact R.ne_of_lt (R.ofNat_lt_ofNat hlt2) h2
  have hP0_ne : prodRangeR (fun j => 1 - xM * radOmit M j) N0 ≠ 0 := by
    have h : ∀ K : Nat, prodRangeR (fun j => 1 - xM * radOmit M j) K ≠ 0 := by
      intro K; induction K with
      | zero => exact (R.ne_of_lt R.zero_lt_one).symm
      | succ K ih =>
        rw [prodRangeR_succ]
        intro h0
        cases R.mul_eq_zero h0 with
        | inl h1 => exact ih h1
        | inr h2 => exact hfac_ne K h2
    exact h N0
  have hP0_pos : 0 < R.abs (prodRangeR (fun j => 1 - xM * radOmit M j) N0) :=
    R.lt_iff_not_le.mpr fun hle => hP0_ne (R.abs_eq_zero.mp (R.le_antisymm hle (R.abs_nonneg _)))
  -- For N ≥ N0, prodRangeR N = prodRangeR N0 * tail, and tail ≥ 1/2
  have htail_ge : ∀ N : Nat, N0 ≤ N →
      R.abs (prodRangeR (fun j => 1 - xM * radOmit M j) N0) * R.inv 2 ≤
      C.abs (prodRangeC (fun j => 1 - wM * C.ofR (radOmit M j)) N) := by
    intro N hN
    rw [hreal N, C.abs_ofR]
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hprod_split : ∀ d : Nat,
        prodRangeR (fun j => 1 - xM * radOmit M j) (N0 + d) =
        prodRangeR (fun j => 1 - xM * radOmit M j) N0 *
        prodRangeR (fun r => 1 - xM * radOmit M (N0 + r)) d := by
      intro d; induction d with
      | zero => rw [Nat.add_zero, prodRangeR_zero, R.mul_one]
      | succ d ihd => rw [← Nat.add_assoc, prodRangeR_succ, prodRangeR_succ, ihd, R.mul_assoc]
    rw [hprod_split D, R.abs_mul]
    have hy_bd : ∀ r : Nat, 0 ≤ xM * radOmit M (N0 + r) ∧ xM * radOmit M (N0 + r) ≤ 1 := by
      intro r
      have hgeM : M < blockOf (N0 + r) := by
        have hlo := (blockOf_spec (N0 + r)).2.2
        apply Classical.byContradiction; intro hle
        have h1 : blockOf (N0 + r) + 1 ≤ 2 * M + 4 := by omega
        have h2 : tri (blockOf (N0 + r) + 1) ≤ N0 := tri_mono h1
        omega
      have hne : blockOf (N0 + r) ≠ M := by omega
      unfold radOmit; simp only [hne, ↓reduceIte]
      refine ⟨R.mul_nonneg (R.ofNat_nonneg _) (radInv_nonneg _), ?_⟩
      unfold radInv xM
      have hle2 : 2 ^ M ≤ 2 ^ blockOf (N0 + r) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : (0 : R) < R.ofNat (2 ^ blockOf (N0 + r)) := R.ofNat_pos (Nat.pow_pos (by omega))
      have := R.mul_le_mul_of_nonneg_left (R.ofNat_le_ofNat hle2) (R.le_of_lt (R.inv_pos hpos))
      rwa [R.mul_comm (R.inv _), R.mul_comm (R.inv _), R.mul_inv_cancel _ (R.ne_of_lt hpos).symm] at this
    have hbern := one_sub_sum_le_prodRangeR (fun r => xM * radOmit M (N0 + r)) hy_bd D
    have hsum_le : sumRangeR (fun r => xM * radOmit M (N0 + r)) D ≤ R.inv 2 := by
      have hle1 : sumRangeR (fun r => xM * radOmit M (N0 + r)) D ≤
          sumRangeR (fun r => xM * radInv (N0 + r)) D :=
        sumRangeR_le_sumRangeR (fun r => R.mul_le_mul_of_nonneg_left (radOmit_le M (N0 + r)) (R.ofNat_nonneg _)) D
      rw [sumRangeR_smul xM (fun r => radInv (N0 + r)) D] at hle1
      have hsh : sumRangeR (fun r => radInv (N0 + r)) D = sumRangeR radInv (N0 + D) - sumRangeR radInv N0 := by
        have := sumRangeR_shift radInv N0 D
        rw [this, R.add_comm (sumRangeR radInv N0), R.add_sub_cancel]
      rw [hsh] at hle1
      exact R.le_trans hle1 (radInv_tail_bound hM (N0 + D) (by omega))
    have hhalf_le : R.inv 2 ≤ prodRangeR (fun r => 1 - xM * radOmit M (N0 + r)) D := by
      have h1 : R.inv 2 ≤ 1 - sumRangeR (fun r => xM * radOmit M (N0 + r)) D := by
        have hneg : -R.inv 2 ≤ -sumRangeR (fun r => xM * radOmit M (N0 + r)) D := by
          have := R.add_le_add_right hsum_le (-R.inv 2 + -sumRangeR (fun r => xM * radOmit M (N0 + r)) D)
          have e1 : sumRangeR (fun r => xM * radOmit M (N0 + r)) D + (-R.inv 2 + -sumRangeR (fun r => xM * radOmit M (N0 + r)) D) = -R.inv 2 := by
            rw [R.add_comm (-R.inv 2), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          have e2 : R.inv 2 + (-R.inv 2 + -sumRangeR (fun r => xM * radOmit M (N0 + r)) D) = -sumRangeR (fun r => xM * radOmit M (N0 + r)) D := by
            rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rwa [e1, e2] at this
        have h2 := R.add_le_add_right hneg 1
        rw [R.add_comm (-R.inv 2) 1, R.add_comm (-sumRangeR _ D) 1] at h2
        have e1 : 1 + -R.inv 2 = R.inv 2 := by
          have hhh : (1 : R) / 2 + (1 : R) / 2 = 1 := R.half_add_half 1
          change 1 * R.inv 2 + 1 * R.inv 2 = 1 at hhh
          rw [R.one_mul] at hhh
          rw [← hhh, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rwa [e1, ← R.sub_eq_add_neg] at h2
      exact R.le_trans h1 hbern
    have hnn : 0 ≤ prodRangeR (fun r => 1 - xM * radOmit M (N0 + r)) D :=
      R.le_trans (R.le_of_lt (R.inv_pos R.zero_lt_two)) hhalf_le
    rw [R.abs_of_nonneg hnn]
    exact R.mul_le_mul_of_nonneg_left hhalf_le (R.abs_nonneg _)
  -- Pass to the limit N → ∞
  intro h0
  have hpos : 0 < R.abs (prodRangeR (fun j => 1 - xM * radOmit M j) N0) * R.inv 2 :=
    R.mul_pos hP0_pos (R.inv_pos R.zero_lt_two)
  obtain ⟨N1, hN1⟩ := hCofactor_tendsTo M wM _ hpos
  let N := max N0 N1
  have h1 := hN1 N (Nat.le_max_right _ _)
  dsimp only at h1
  rw [h0, C.sub_zero] at h1
  have h2 := htail_ge N (Nat.le_max_left _ _)
  exact R.lt_irrefl _ (R.lt_of_le_of_lt h2 h1)

/-! #### Exact Bandura & Skaskiv (2015) Definition of Bounded $L$-Index in Direction -/

/-- The `k`-th directional derivative of `F : C^n → C` in direction `b` at `z` equals `d`,
    defined via `k`-fold complex differentiation of the slice `t ↦ F(z + t b)` at `t = 0`. -/
def HasDirectionalDeriv {n : Nat} (F : Vec n → C) (b : Vec n) (k : Nat) (z : Vec n) (d : C) : Prop :=
  HasNthComplexDeriv (fun t => F (vadd z (vsmul t b))) k 0 d

/-- Exact Definition (1) from Bandura & Skaskiv (*Mat. Stud.* 43(1), 2015, p. 103):
    `F` is of bounded `L`-index in direction `b` iff there exists `m₀ ∈ Z₊` such that
    for all `m ∈ Z₊` and `z ∈ C^n`,
    `(1 / (m! L(z)^m)) |∂^m F(z) / ∂b^m| ≤ max_{0 ≤ k ≤ m₀} (1 / (k! L(z)^k)) |∂^k F(z) / ∂b^k|`. -/
def HasBoundedLIndexInDir {n : Nat} (F : Vec n → C) (L : Vec n → R) (b : Vec n) : Prop :=
  ∃ m₀ : Nat, ∀ (m : Nat) (z : Vec n) (dm : C),
    HasDirectionalDeriv F b m z dm →
    ∃ d : Fin (m₀ + 1) → C,
      (∀ k : Fin (m₀ + 1), HasDirectionalDeriv F b k.val z (d k)) ∧
      ∃ k : Fin (m₀ + 1),
        C.abs dm * R.inv (R.ofNat (fact m) * (L z) ^ m) ≤
        C.abs (d k) * R.inv (R.ofNat (fact k.val) * (L z) ^ k.val)

/-! #### Main Theorem 1: Single-Ray Genus-0 Resolution (Satisfying (11), (12), (13)) -/

/-- **Main Theorem 1 (Resolution of Problem 14, single-ray genus-0 construction):**
    For any dimension `n`, any two non-parallel nonzero directions `b₁, b₂ ∈ C^n`,
    there exist a sequence `(a^k)` of planar zeros on a single ray `u` (|u| = 1)
    of genus `p = 0` (satisfying (12) and (13)) and an entire function `π : C^n → C`
    given by the canonical product (11) such that for **every** positive function `L : C^n → R₊`:
    1. `π` has bounded `L`-index in direction `b₁` (with `m₀ = 0`);
    2. `π` has unbounded `L`-index in direction `b₂`. -/
theorem problem14_single_ray_resolution {n : Nat} (b₁ b₂ : Vec n)
    (hb₁ : b₁ ≠ vzero) (hnp : ¬ Parallel b₁ b₂) :
    ∃ (a : Nat → Vec n) (π : Vec n → C),
      -- (i) Nondecreasing norms |a^k| ≤ |a^{k+1}|
      (∀ k : Nat, vecNorm (a k) ≤ vecNorm (a (k + 1))) ∧
      -- (ii) Located on a single ray u (condition (13))
      (∃ u : Vec n, vecNorm u = 1 ∧ ∀ k : Nat, a k = vsmul (C.ofR (vecNorm (a k))) u) ∧
      -- (iii) Genus p = 0 (condition (12)): ∑ |a^k|^{-1} < ∞ and ∑ |a^k|^0 = ∞
      ((∃ B : R, ∀ N : Nat, sumRangeR (fun k => R.inv (vecNorm (a k))) N ≤ B) ∧
       (∀ B : R, ∃ N : Nat, B ≤ sumRangeR (fun _ => (1 : R)) N)) ∧
      -- (iv) Exact canonical product (11): ∏_{k} (1 - ⟨z, a^k |a^k|^{-2}⟩) = π(z)
      (∀ z : Vec n, C.TendsTo (fun N =>
        prodRangeC (fun k => 1 - inner z (vsmul (C.ofR (R.inv (vecNormSq (a k)))) (a k))) N) (π z)) ∧
      -- (v) Entire along every direction b ∈ C^n
      (∀ (b : Vec n) (k : Nat) (z : Vec n), ∃ d : C, HasDirectionalDeriv π b k z d) ∧
      -- (vi) For EVERY positive L : C^n → R₊, bounded L-index in b₁ and unbounded L-index in b₂
      (∀ L : Vec n → R, (∀ z : Vec n, 0 < L z) →
        HasBoundedLIndexInDir π L b₁ ∧ ¬ HasBoundedLIndexInDir π L b₂) := by
  let m := orthoVec b₁ b₂
  let u := orthoUnit b₁ b₂
  have hm_pos : 0 < vecNorm m := vecNorm_pos (orthoVec_ne_zero hnp)
  have hu_norm : vecNorm u = 1 := orthoUnit_norm hnp
  have hu_b1 : inner b₁ u = 0 := inner_b1_orthoUnit hb₁
  have hu_b2 : inner b₂ u = C.ofR (vecNorm m) := inner_b2_orthoUnit hb₁ hnp
  let a : Nat → Vec n := fun k => vsmul (C.ofNat (2 ^ blockOf k)) u
  let π : Vec n → C := fun z => fBase (inner z u)
  have ha_norm : ∀ k : Nat, vecNorm (a k) = R.ofNat (2 ^ blockOf k) := by
    intro k; dsimp only [a]
    rw [vecNorm_smul, hu_norm, R.mul_one, C.ofNat, C.abs_ofR, R.abs_of_nonneg (R.ofNat_nonneg _)]
  have ha_normSq : ∀ k : Nat, vecNormSq (a k) = R.ofNat (2 ^ blockOf k) * R.ofNat (2 ^ blockOf k) := by
    intro k
    have hsq := R.sqrt_sq (vecNormSq_nonneg (a k))
    change vecNorm (a k) * vecNorm (a k) = vecNormSq (a k) at hsq
    rw [← hsq, ha_norm k]
  have ha_factor : ∀ z : Vec n, ∀ k : Nat,
      inner z (vsmul (C.ofR (R.inv (vecNormSq (a k)))) (a k)) = inner z u * C.ofR (radInv k) := by
    intro z k
    rw [ha_normSq k]
    dsimp only [a]
    rw [inner_smul_right, inner_smul_right, C.conj_ofR, C.ofNat, C.conj_ofR,
        ← C.mul_assoc, ← C.ofR_mul]
    have hpos : (0 : R) < R.ofNat (2 ^ blockOf k) := R.ofNat_pos (Nat.pow_pos (by omega))
    have hnz : R.ofNat (2 ^ blockOf k) ≠ 0 := (R.ne_of_lt hpos).symm
    rw [R.inv_mul_eq hnz hnz, R.mul_assoc (R.inv _), R.mul_comm (R.inv (R.ofNat (2 ^ blockOf k))) (R.ofNat (2 ^ blockOf k)),
        R.mul_inv_cancel _ hnz, R.mul_one, C.mul_comm]
    rfl
  refine ⟨a, π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (i) Nondecreasing norms
  · intro k; rw [ha_norm k, ha_norm (k + 1)]
    exact R.ofNat_le_ofNat (Nat.pow_le_pow_right (by omega) (blockOf_mono (by omega)))
  -- (ii) Single ray u
  · refine ⟨u, hu_norm, fun k => ?_⟩
    rw [ha_norm k]; rfl
  -- (iii) Genus p = 0
  · constructor
    · refine ⟨2, fun N => ?_⟩
      have hfun : (fun k => R.inv (vecNorm (a k))) = radInv := funext fun k => by rw [ha_norm k]; rfl
      rw [hfun]; exact sumRangeR_radInv_le_two N
    · intro B
      obtain ⟨N, hN⟩ := R.archimedean B
      refine ⟨N, ?_⟩
      have hsum : ∀ M : Nat, sumRangeR (fun _ => (1 : R)) M = R.ofNat M := by
        intro M; induction M with
        | zero => rfl
        | succ m ihm => rw [sumRangeR_succ, ihm, R.ofNat_succ]
      rw [hsum N]; exact R.le_of_lt hN
  -- (iv) Exact canonical product (11)
  · intro z
    have hfun : (fun k => 1 - inner z (vsmul (C.ofR (R.inv (vecNormSq (a k)))) (a k))) =
        (fun k => 1 - inner z u * C.ofR (radInv k)) := funext fun k => by rw [ha_factor z k]
    rw [hfun]; exact fBase_tendsTo (inner z u)
  -- (v) Entire along every direction b
  · intro b k z
    have hslice : (fun t => π (vadd z (vsmul t b))) = (fun t => fBase (inner z u + inner b u * t)) := by
      funext t; dsimp only [π]
      rw [inner_add_left, inner_smul_left, C.mul_comm t (inner b u)]
    unfold HasDirectionalDeriv; rw [hslice]
    obtain ⟨d, hd⟩ := fBase_entire k (inner z u + inner b u * 0)
    exact ⟨(inner b u) ^ k * d, hasNthComplexDeriv_comp_affine (inner z u) (inner b u) hd⟩
  -- (vi) Bounded L-index in b₁ and unbounded L-index in b₂ for ALL positive L
  · intro L hL
    constructor
    -- Bounded L-index in b₁ (with m₀ = 0)
    · refine ⟨0, fun k z dk hdk => ?_⟩
      have hslice : (fun t => π (vadd z (vsmul t b₁))) = (fun _ => π z) := by
        funext t; dsimp only [π]
        rw [inner_add_left, inner_smul_left, hu_b1, C.mul_zero, C.add_zero]
      refine ⟨fun _ => π z, fun j => ?_, ⟨0, Nat.zero_lt_one⟩, ?_⟩
      · have hj : j.val = 0 := by omega
        unfold HasDirectionalDeriv; rw [hj, hslice]; rfl
      · cases k with
        | zero =>
          have h0 : HasDirectionalDeriv π b₁ 0 z (π z) := by unfold HasDirectionalDeriv; rw [hslice]; rfl
          have heq : dk = π z := hasNthComplexDeriv_unique hdk h0
          rw [heq]; exact R.le_refl _
        | succ k =>
          have h0 : HasDirectionalDeriv π b₁ (k + 1) z 0 := by
            unfold HasDirectionalDeriv; rw [hslice]
            exact hasNthComplexDeriv_const (π z) (k + 1) (Nat.succ_pos k) 0
          have heq : dk = 0 := hasNthComplexDeriv_unique hdk h0
          rw [heq, C.abs_zero, R.zero_mul]
          exact R.mul_nonneg (C.abs_nonneg _) (R.le_of_lt (R.inv_pos
            (R.mul_pos (R.ofNat_pos (fact_pos 0)) (R.pow_pos (hL z) 0))))
    -- Unbounded L-index in b₂
    · intro ⟨m₀, hm₀⟩
      let M := m₀ + 1
      have hM : 1 ≤ M := by omega
      let zM : Vec n := vsmul (C.ofNat (2 ^ M)) u
      have hzM_in : inner zM u = C.ofNat (2 ^ M) := by
        dsimp only [zM]
        rw [inner_smul_left, inner_self]
        have hns : vecNormSq u = 1 := by
          have := R.sqrt_sq (vecNormSq_nonneg u)
          change vecNorm u * vecNorm u = vecNormSq u at this
          rw [hu_norm, R.one_mul] at this; exact this.symm
        rw [hns]; exact C.mul_one _
      let cM : C := (-(C.ofR (vecNorm m) * C.ofR (R.inv (R.ofNat (2 ^ M))))) ^ M
      let hSlice : C → C := fun t => cM * hCofactor M (C.ofNat (2 ^ M) + C.ofR (vecNorm m) * t)
      have hSlice_ent : EntireC hSlice := fun k t₀ => by
        obtain ⟨d, hd⟩ := hCofactor_entire M k (C.ofNat (2 ^ M) + C.ofR (vecNorm m) * t₀)
        exact ⟨cM * ((C.ofR (vecNorm m)) ^ k * d),
          hasNthComplexDeriv_smul cM (hasNthComplexDeriv_comp_affine (C.ofNat (2 ^ M)) (C.ofR (vecNorm m)) hd)⟩
      have hslice_eq : (fun t => π (vadd zM (vsmul t b₂))) = (fun t => (t - 0) ^ M * hSlice t) := by
        funext t
        dsimp only [π, hSlice, cM]
        rw [inner_add_left, hzM_in, inner_smul_left, hu_b2, C.mul_comm t (C.ofR (vecNorm m)),
            fBase_eq_factor_mul_hCofactor hM, C.sub_zero]
        have hlin : 1 - (C.ofNat (2 ^ M) + C.ofR (vecNorm m) * t) * C.ofR (R.inv (R.ofNat (2 ^ M))) =
            t * (-(C.ofR (vecNorm m) * C.ofR (R.inv (R.ofNat (2 ^ M))))) := by
          rw [C.right_distrib]
          have h1 : C.ofNat (2 ^ M) * C.ofR (R.inv (R.ofNat (2 ^ M))) = 1 := by
            unfold C.ofNat; rw [← C.ofR_mul, R.mul_inv_cancel _ (R.ne_of_lt (R.ofNat_pos (Nat.pow_pos (by omega)))).symm]; rfl
          rw [h1, C.sub_eq_add_neg, C.neg_add, ← C.add_assoc, C.add_neg_cancel, C.zero_add,
              C.mul_neg, C.mul_comm (C.ofR (vecNorm m)) t, C.mul_assoc t]
        rw [hlin]
        have hpow_mul : ∀ a b : C, ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k := by
          intro a b k; induction k with
          | zero => exact (C.one_mul 1).symm
          | succ k ih => rw [C.pow_succ, ih, C.pow_succ, C.pow_succ, C.mul_assoc, ← C.mul_assoc (b ^ k), C.mul_comm (b ^ k) a, C.mul_assoc a, ← C.mul_assoc]
        rw [hpow_mul, C.mul_assoc]
      have hdM : HasDirectionalDeriv π b₂ M zM (C.ofNat (fact M) * hSlice 0) := by
        unfold HasDirectionalDeriv; rw [hslice_eq]
        exact hasNthComplexDeriv_pow_mul_eq 0 hSlice_ent M
      obtain ⟨d, hd, k, hk_le⟩ := hm₀ M zM (C.ofNat (fact M) * hSlice 0) hdM
      have hdk_zero : d k = 0 := by
        have h0 : HasDirectionalDeriv π b₂ k.val zM 0 := by
          unfold HasDirectionalDeriv; rw [hslice_eq]
          exact hasNthComplexDeriv_pow_mul_zero 0 hSlice_ent M k.val k.isLt
        exact hasNthComplexDeriv_unique (hd k) h0
      rw [hdk_zero, C.abs_zero, R.zero_mul] at hk_le
      -- Show LHS > 0
      have hcM_ne : cM ≠ 0 := by
        have hbase_ne : -(C.ofR (vecNorm m) * C.ofR (R.inv (R.ofNat (2 ^ M)))) ≠ 0 := by
          intro h0
          have h1 : C.ofR (vecNorm m) * C.ofR (R.inv (R.ofNat (2 ^ M))) = 0 := by
            rw [← C.neg_neg (C.ofR (vecNorm m) * C.ofR (R.inv (R.ofNat (2 ^ M)))), h0, C.neg_zero]
          rw [← C.ofR_mul] at h1
          have h2 : vecNorm m * R.inv (R.ofNat (2 ^ M)) = 0 := congrArg C.re h1
          exact (R.ne_of_lt (R.mul_pos hm_pos (R.inv_pos (R.ofNat_pos (Nat.pow_pos (by omega)))))).symm h2
        have hpow_ne : ∀ a : C, a ≠ 0 → ∀ k : Nat, a ^ k ≠ 0 := by
          intro a ha k; induction k with
          | zero => intro h0; exact (R.ne_of_lt R.zero_lt_one).symm (congrArg C.re h0)
          | succ k ih => rw [C.pow_succ]; intro h0; cases C.mul_eq_zero h0 with | inl h => exact ih h | inr h => exact ha h
        exact hpow_ne _ hbase_ne M
      have hh0_ne : hSlice 0 ≠ 0 := by
        dsimp only [hSlice]
        rw [C.mul_zero, C.add_zero]
        intro h0
        cases C.mul_eq_zero h0 with
        | inl h1 => exact hcM_ne h1
        | inr h2 => exact hCofactor_ne_zero hM h2
      have hdM_ne : C.ofNat (fact M) * hSlice 0 ≠ 0 := by
        intro h0
        cases C.mul_eq_zero h0 with
        | inl h1 => exact (R.ne_of_lt (R.ofNat_pos (fact_pos M))).symm (congrArg C.re h1)
        | inr h2 => exact hh0_ne h2
      have hlhs_pos : 0 < C.abs (C.ofNat (fact M) * hSlice 0) * R.inv (R.ofNat (fact M) * (L zM) ^ M) :=
        R.mul_pos (C.abs_pos hdM_ne) (R.inv_pos (R.mul_pos (R.ofNat_pos (fact_pos M)) (R.pow_pos (hL zM) M)))
      exact (R.lt_iff_not_le.mp hlhs_pos) hk_le

/-! #### Main Theorem 2: Non-Degenerate Two-Ray Genus-0 Resolution (Non-Constant in Both Directions) -/

/-- Auxiliary: if `b₁, b₂ ≠ 0` and `¬ Parallel b₁ b₂`, then `¬ Parallel b₂ b₁`. -/
theorem not_parallel_symm {n : Nat} {b₁ b₂ : Vec n} (hb₁ : b₁ ≠ vzero) (hnp : ¬ Parallel b₁ b₂) :
    ¬ Parallel b₂ b₁ := by
  intro ⟨c, hc⟩
  cases Classical.em (c = 0) with
  | inl hc0 =>
    apply hb₁; funext j; rw [hc, hc0]; exact C.zero_mul (b₂ j)
  | inr hcnz =>
    apply hnp; refine ⟨C.inv c, ?_⟩
    funext j; rw [hc]
    change b₂ j = C.inv c * (c * b₂ j)
    rw [← C.mul_assoc, C.mul_comm (C.inv c) c, C.mul_inv_cancel c hcnz, C.one_mul]

/-- **Main Theorem 2 (Non-degenerate resolution of Problem 14, non-constant in BOTH directions):**
    For any dimension `n` and any non-parallel nonzero directions `b₁, b₂ ∈ C^n`,
    there exist a genus-0 sequence `(ã^k)` of planar zeros and an entire function `π̃ : C^n → C`
    given by the canonical product (11) such that:
    1. `π̃` is **non-constant** in BOTH directions `b₁` and `b₂`;
    2. For **every** positive function `L : C^n → R₊`:
       `π̃` has bounded `L`-index in direction `b₁` (with `m₀ = 1`) and
       unbounded `L`-index in direction `b₂`. -/
theorem problem14_nonconstant_resolution {n : Nat} (b₁ b₂ : Vec n)
    (hb₁ : b₁ ≠ vzero) (hb₂ : b₂ ≠ vzero) (hnp : ¬ Parallel b₁ b₂) :
    ∃ (a : Nat → Vec n) (π : Vec n → C),
      -- (i) Genus p = 0 (condition (12))
      ((∃ B : R, ∀ N : Nat, sumRangeR (fun k => R.inv (vecNorm (a k))) N ≤ B) ∧
       (∀ B : R, ∃ N : Nat, B ≤ sumRangeR (fun _ => (1 : R)) N)) ∧
      -- (ii) Exact canonical product (11)
      (∀ z : Vec n, C.TendsTo (fun N =>
        prodRangeC (fun k => 1 - inner z (vsmul (C.ofR (R.inv (vecNormSq (a k)))) (a k))) N) (π z)) ∧
      -- (iii) Entire along every direction
      (∀ (b : Vec n) (k : Nat) (z : Vec n), ∃ d : C, HasDirectionalDeriv π b k z d) ∧
      -- (iv) Non-constant in BOTH directions b₁ and b₂
      ((∃ z d : _, HasDirectionalDeriv π b₁ 1 z d ∧ d ≠ 0) ∧
       (∃ z d : _, HasDirectionalDeriv π b₂ 1 z d ∧ d ≠ 0)) ∧
      -- (v) For EVERY positive L : C^n → R₊, bounded L-index in b₁ and unbounded L-index in b₂
      (∀ L : Vec n → R, (∀ z : Vec n, 0 < L z) →
        HasBoundedLIndexInDir π L b₁ ∧ ¬ HasBoundedLIndexInDir π L b₂) := by
  have hnp_symm : ¬ Parallel b₂ b₁ := not_parallel_symm hb₁ hnp
  let m₂ := orthoVec b₁ b₂
  let u₂ := orthoUnit b₁ b₂
  let m₁ := orthoVec b₂ b₁
  let u₁ := orthoUnit b₂ b₁
  have hm₂_pos : 0 < vecNorm m₂ := vecNorm_pos (orthoVec_ne_zero hnp)
  have hm₁_pos : 0 < vecNorm m₁ := vecNorm_pos (orthoVec_ne_zero hnp_symm)
  have hu₂_norm : vecNorm u₂ = 1 := orthoUnit_norm hnp
  have hu₁_norm : vecNorm u₁ = 1 := orthoUnit_norm hnp_symm
  have hu₂_b1 : inner b₁ u₂ = 0 := inner_b1_orthoUnit hb₁
  have hu₂_b2 : inner b₂ u₂ = C.ofR (vecNorm m₂) := inner_b2_orthoUnit hb₁ hnp
  have hu₁_b2 : inner b₂ u₁ = 0 := inner_b1_orthoUnit hb₂
  have hu₁_b1 : inner b₁ u₁ = C.ofR (vecNorm m₁) := inner_b2_orthoUnit hb₂ hnp_symm
  -- Sequence a: a 0 = |m₁| u₁, a (k + 1) = 2^(blockOf k) u₂
  let a : Nat → Vec n := fun k => match k with
    | 0 => vsmul (C.ofR (vecNorm m₁)) u₁
    | k + 1 => vsmul (C.ofNat (2 ^ blockOf k)) u₂
  let π : Vec n → C := fun z =>
    (1 - inner z u₁ * C.ofR (R.inv (vecNorm m₁))) * fBase (inner z u₂)
  have ha0_norm : vecNorm (a 0) = vecNorm m₁ := by
    dsimp only [a]; rw [vecNorm_smul, hu₁_norm, R.mul_one, C.abs_ofR, R.abs_of_nonneg (R.le_of_lt hm₁_pos)]
  have ha_succ_norm : ∀ k : Nat, vecNorm (a (k + 1)) = R.ofNat (2 ^ blockOf k) := by
    intro k; dsimp only [a]; rw [vecNorm_smul, hu₂_norm, R.mul_one, C.ofNat, C.abs_ofR, R.abs_of_nonneg (R.ofNat_nonneg _)]
  have ha0_factor : ∀ z : Vec n,
      inner z (vsmul (C.ofR (R.inv (vecNormSq (a 0)))) (a 0)) = inner z u₁ * C.ofR (R.inv (vecNorm m₁)) := by
    intro z
    have hsq : vecNormSq (a 0) = vecNorm m₁ * vecNorm m₁ := by
      have := R.sqrt_sq (vecNormSq_nonneg (a 0))
      change vecNorm (a 0) * vecNorm (a 0) = vecNormSq (a 0) at this
      rw [← this, ha0_norm]
    dsimp only [a]
    rw [inner_smul_right, inner_smul_right, C.conj_ofR, C.conj_ofR, hsq, ← C.mul_assoc, ← C.ofR_mul]
    have hnz : vecNorm m₁ ≠ 0 := (R.ne_of_lt hm₁_pos).symm
    rw [R.inv_mul_eq hnz hnz, R.mul_assoc (R.inv (vecNorm m₁)),
        R.mul_comm (R.inv (vecNorm m₁)) (vecNorm m₁), R.mul_inv_cancel _ hnz, R.mul_one, C.mul_comm]
  have ha_succ_factor : ∀ z : Vec n, ∀ k : Nat,
      inner z (vsmul (C.ofR (R.inv (vecNormSq (a (k + 1))))) (a (k + 1))) = inner z u₂ * C.ofR (radInv k) := by
    intro z k
    have hsq : vecNormSq (a (k + 1)) = R.ofNat (2 ^ blockOf k) * R.ofNat (2 ^ blockOf k) := by
      have := R.sqrt_sq (vecNormSq_nonneg (a (k + 1)))
      change vecNorm (a (k + 1)) * vecNorm (a (k + 1)) = vecNormSq (a (k + 1)) at this
      rw [← this, ha_succ_norm k]
    rw [hsq]
    dsimp only [a]
    rw [inner_smul_right, inner_smul_right, C.conj_ofR, C.ofNat, C.conj_ofR, ← C.mul_assoc, ← C.ofR_mul]
    have hnz : R.ofNat (2 ^ blockOf k) ≠ 0 := (R.ne_of_lt (R.ofNat_pos (Nat.pow_pos (by omega)))).symm
    rw [R.inv_mul_eq hnz hnz, R.mul_assoc (R.inv _), R.mul_comm (R.inv _) (R.ofNat (2 ^ blockOf k)),
        R.mul_inv_cancel _ hnz, R.mul_one, C.mul_comm]
    rfl
  refine ⟨a, π, ?_, ?_, ?_, ?_, ?_⟩
  -- (i) Genus p = 0
  · constructor
    · refine ⟨R.inv (vecNorm m₁) + 2, fun N => ?_⟩
      cases N with
      | zero =>
        rw [sumRangeR_zero]
        have := R.add_le_add (R.le_of_lt (R.inv_pos hm₁_pos)) (R.le_of_lt R.zero_lt_two)
        rwa [R.add_zero] at this
      | succ N =>
        have hsh : sumRangeR (fun k => R.inv (vecNorm (a k))) (N + 1) =
            R.inv (vecNorm (a 0)) + sumRangeR (fun k => R.inv (vecNorm (a (k + 1)))) N := by
          have := sumRangeR_shift (fun k => R.inv (vecNorm (a k))) 1 N
          rw [Nat.add_comm 1 N] at this; rw [this, sumRangeR_succ, sumRangeR_zero, R.zero_add]
          congr 1; exact congrArg (fun f => sumRangeR f N) (funext fun k => by rw [Nat.add_comm 1 k])
        rw [hsh, ha0_norm]
        have hfun : (fun k => R.inv (vecNorm (a (k + 1)))) = radInv := funext fun k => by rw [ha_succ_norm k]; rfl
        rw [hfun]
        exact R.add_le_add (R.le_refl _) (sumRangeR_radInv_le_two N)
    · intro B
      obtain ⟨N, hN⟩ := R.archimedean B
      refine ⟨N, ?_⟩
      have hsum : ∀ M : Nat, sumRangeR (fun _ => (1 : R)) M = R.ofNat M := by
        intro M; induction M with
        | zero => rfl
        | succ m ihm => rw [sumRangeR_succ, ihm, R.ofNat_succ]
      rw [hsum N]; exact R.le_of_lt hN
  -- (ii) Exact canonical product (11)
  · intro z
    have hprod_shift : ∀ N : Nat,
        prodRangeC (fun k => 1 - inner z (vsmul (C.ofR (R.inv (vecNormSq (a k)))) (a k))) (N + 1) =
        (1 - inner z u₁ * C.ofR (R.inv (vecNorm m₁))) *
        prodRangeC (fun k => 1 - inner z u₂ * C.ofR (radInv k)) N := by
      intro N; induction N with
      | zero => rw [prodRangeC_succ, prodRangeC_zero, prodRangeC_zero, C.one_mul, C.mul_one, ha0_factor z]
      | succ N ih =>
        rw [prodRangeC_succ (fun k => 1 - inner z (vsmul (C.ofR (R.inv (vecNormSq (a k)))) (a k))) (N + 1),
            prodRangeC_succ (fun k => 1 - inner z u₂ * C.ofR (radInv k)) N, ih, ha_succ_factor z N, C.mul_assoc]
    have hlim := C.tendsTo_smul (1 - inner z u₁ * C.ofR (R.inv (vecNorm m₁))) (fBase_tendsTo (inner z u₂))
    intro ε hε
    obtain ⟨N0, hN0⟩ := hlim ε hε
    refine ⟨N0 + 1, fun N hN => ?_⟩
    cases N with
    | zero => omega
    | succ N =>
      dsimp only; rw [hprod_shift N]
      exact hN0 N (by omega)
  -- (iii) Entire along every direction b
  · intro b k z
    let α₁ := 1 - inner z u₁ * C.ofR (R.inv (vecNorm m₁))
    let β₁ := -(inner b u₁ * C.ofR (R.inv (vecNorm m₁)))
    have hslice : (fun t => π (vadd z (vsmul t b))) =
        (fun t => α₁ * fBase (inner z u₂ + inner b u₂ * t) +
                  (t - 0) * (β₁ * fBase (inner z u₂ + inner b u₂ * t))) := by
      funext t; dsimp only [π, α₁, β₁]
      rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
          C.mul_comm t (inner b u₁), C.mul_comm t (inner b u₂),
          C.right_distrib (inner z u₁), C.sub_eq_add_neg 1, C.neg_add,
          ← C.add_assoc 1, ← C.sub_eq_add_neg 1, C.right_distrib, C.sub_zero]
      congr 1
      rw [C.mul_assoc (inner b u₁) t, C.mul_comm t (C.ofR (R.inv (vecNorm m₁))),
          ← C.mul_assoc (inner b u₁), C.mul_comm (inner b u₁ * C.ofR (R.inv (vecNorm m₁))) t,
          ← C.mul_neg t, C.mul_assoc t]
    have hfb_ent : EntireC (fun t => fBase (inner z u₂ + inner b u₂ * t)) := fun j t₀ => by
      obtain ⟨d, hd⟩ := fBase_entire j (inner z u₂ + inner b u₂ * t₀)
      exact ⟨(inner b u₂) ^ j * d, hasNthComplexDeriv_comp_affine (inner z u₂) (inner b u₂) hd⟩
    have h1_ent : EntireC (fun t => α₁ * fBase (inner z u₂ + inner b u₂ * t)) := fun j t₀ => by
      obtain ⟨d, hd⟩ := hfb_ent j t₀
      exact ⟨α₁ * d, hasNthComplexDeriv_smul α₁ hd⟩
    have h2_ent : EntireC (fun t => (t - 0) * (β₁ * fBase (inner z u₂ + inner b u₂ * t))) :=
      entireC_mul_linear 0 (fun j t₀ => by
        obtain ⟨d, hd⟩ := hfb_ent j t₀
        exact ⟨β₁ * d, hasNthComplexDeriv_smul β₁ hd⟩)
    obtain ⟨d1, hd1⟩ := h1_ent k 0
    obtain ⟨d2, hd2⟩ := h2_ent k 0
    unfold HasDirectionalDeriv; rw [hslice]
    exact ⟨d1 + d2, hasNthComplexDeriv_add hd1 hd2⟩
  -- (iv) Non-constant in BOTH directions b₁ and b₂
  · constructor
    -- Non-constant in b₁: at z = 0, ∂π/∂b₁(0) = -fBase(0) = -1 ≠ 0
    · refine ⟨vzero, -1, ?_, fun h0 => by
        have h1 : (1 : C) = 0 := by rw [← C.neg_neg 1, h0, C.neg_zero]
        exact (R.ne_of_lt R.zero_lt_one).symm (congrArg C.re h1)⟩
      have hzero_in : ∀ v : Vec n, inner vzero v = 0 := fun v => by
        unfold inner vzero
        have : (fun j : Fin n => (0 : C) * C.conj (v j)) = (fun _ => 0) := funext fun j => C.zero_mul _
        rw [this, finSum_C_zero]
      have hf0 : fBase 0 = 1 := by
        have h1 := fBase_tendsTo 0
        have hconst : (fun N => prodRangeC (fun j => 1 - (0 : C) * C.ofR (radInv j)) N) = (fun _ => 1) := by
          funext N; induction N with
          | zero => rfl
          | succ N ih => rw [prodRangeC_succ, ih, C.zero_mul, C.sub_zero, C.one_mul]
        rw [hconst] at h1
        exact (C.tendsTo_unique h1 (C.tendsTo_const 1))
      have hslice : (fun t => π (vadd vzero (vsmul t b₁))) = (fun t => 1 + (-1 : C) * t) := by
        funext t; dsimp only [π]
        rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
            hzero_in u₁, hzero_in u₂, hu₁_b1, hu₂_b1, C.zero_add, C.zero_add, C.mul_zero, hf0, C.mul_one]
        rw [C.mul_assoc t, ← C.ofR_mul, R.mul_inv_cancel _ (R.ne_of_lt hm₁_pos).symm]
        change 1 - t * 1 = 1 + (-1 : C) * t
        rw [C.mul_one, C.neg_mul, C.one_mul, C.sub_eq_add_neg]
      unfold HasDirectionalDeriv; rw [hslice]
      refine ⟨fun _ => -1, fun t => ?_, rfl⟩
      have h1 := hasComplexDerivAt_add (hasComplexDerivAt_const 1 t) (hasComplexDerivAt_smul (-1) (hasComplexDerivAt_id t))
      rwa [C.zero_add, C.mul_one] at h1
    -- Non-constant in b₂: at z = 2 u₂ - (2 ⟨u₂, u₁⟩ / |m₁|) b₁, ∂π/∂b₂(z) ≠ 0
    · let z1 : Vec n := vsub (vsmul (C.ofNat 2) u₂)
        (vsmul (C.ofNat 2 * inner u₂ u₁ * C.ofR (R.inv (vecNorm m₁))) b₁)
      have hz1_u2 : inner z1 u₂ = C.ofNat 2 := by
        dsimp only [z1]
        have hsub_l : ∀ x y : Vec n, inner (vsub x y) u₂ = inner x u₂ - inner y u₂ := fun x y => by
          rw [← C.conj_conj (inner (vsub x y) u₂), inner_conj_symm, inner_sub_right, C.conj_sub,
              inner_conj_symm, inner_conj_symm]
        rw [hsub_l, inner_smul_left, inner_smul_left, hu₂_b1, C.mul_zero, C.sub_zero, inner_self]
        have hns : vecNormSq u₂ = 1 := by
          have := R.sqrt_sq (vecNormSq_nonneg u₂); change vecNorm u₂ * vecNorm u₂ = vecNormSq u₂ at this
          rw [hu₂_norm, R.one_mul] at this; exact this.symm
        rw [hns]; exact C.mul_one _
      have hz1_u1 : inner z1 u₁ = 0 := by
        dsimp only [z1]
        have hsub_l : ∀ x y : Vec n, inner (vsub x y) u₁ = inner x u₁ - inner y u₁ := fun x y => by
          rw [← C.conj_conj (inner (vsub x y) u₁), inner_conj_symm, inner_sub_right, C.conj_sub,
              inner_conj_symm, inner_conj_symm]
        rw [hsub_l, inner_smul_left, inner_smul_left, hu₁_b1, C.mul_assoc (C.ofNat 2 * inner u₂ u₁),
            ← C.ofR_mul, R.mul_comm (R.inv (vecNorm m₁)), R.mul_inv_cancel _ (R.ne_of_lt hm₁_pos).symm]
        change C.ofNat 2 * inner u₂ u₁ - C.ofNat 2 * inner u₂ u₁ * 1 = 0
        rw [C.mul_one, C.sub_self]
      let c1 : C := -(C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat 2)))
      let hSlice1 : C → C := fun t => c1 * hCofactor 1 (C.ofNat 2 + C.ofR (vecNorm m₂) * t)
      have hSlice1_ent : EntireC hSlice1 := fun k t₀ => by
        obtain ⟨d, hd⟩ := hCofactor_entire 1 k (C.ofNat 2 + C.ofR (vecNorm m₂) * t₀)
        exact ⟨c1 * ((C.ofR (vecNorm m₂)) ^ k * d),
          hasNthComplexDeriv_smul c1 (hasNthComplexDeriv_comp_affine (C.ofNat 2) (C.ofR (vecNorm m₂)) hd)⟩
      have hslice1_eq : (fun t => π (vadd z1 (vsmul t b₂))) = (fun t => (t - 0) ^ 1 * hSlice1 t) := by
        funext t; dsimp only [π, hSlice1, c1]
        rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
            hz1_u1, hu₁_b2, C.mul_zero, C.add_zero, C.zero_mul, C.sub_zero, C.one_mul,
            hz1_u2, hu₂_b2, C.mul_comm t (C.ofR (vecNorm m₂)),
            fBase_eq_factor_mul_hCofactor (Nat.le_refl 1), C.sub_zero,
            C.pow_succ _ 0, C.pow_zero, C.one_mul, C.pow_succ _ 0, C.pow_zero, C.one_mul]
        have hlin : 1 - (C.ofNat 2 + C.ofR (vecNorm m₂) * t) * C.ofR (R.inv (R.ofNat 2)) =
            t * (-(C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat 2)))) := by
          rw [C.right_distrib]
          have h1 : C.ofNat 2 * C.ofR (R.inv (R.ofNat 2)) = 1 := by
            unfold C.ofNat; rw [← C.ofR_mul, R.mul_inv_cancel (R.ofNat 2) (R.ne_of_lt R.zero_lt_two).symm]; rfl
          rw [h1, C.sub_eq_add_neg, C.neg_add, ← C.add_assoc, C.add_neg_cancel, C.zero_add,
              C.mul_neg, C.mul_comm (C.ofR (vecNorm m₂)) t, C.mul_assoc t]
        have h21 : 2 ^ 1 = 2 := rfl
        rw [h21, hlin, C.mul_assoc]
      refine ⟨z1, C.ofNat (fact 1) * hSlice1 0, ?_, ?_⟩
      · unfold HasDirectionalDeriv; rw [hslice1_eq]
        exact hasNthComplexDeriv_pow_mul_eq 0 hSlice1_ent 1
      · intro h0
        cases C.mul_eq_zero h0 with
        | inl h1 => exact (R.ne_of_lt R.zero_lt_one).symm (congrArg C.re h1)
        | inr h2 =>
          dsimp only [hSlice1] at h2
          rw [C.mul_zero, C.add_zero] at h2
          cases C.mul_eq_zero h2 with
          | inl hc0 =>
            have h1 : C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat 2)) = 0 := by
              rw [← C.neg_neg (C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat 2)))]
              change -c1 = 0; rw [hc0, C.neg_zero]
            rw [← C.ofR_mul] at h1
            exact (R.ne_of_lt (R.mul_pos hm₂_pos (R.inv_pos R.zero_lt_two))).symm (congrArg C.re h1)
          | inr hh0 => exact hCofactor_ne_zero (Nat.le_refl 1) hh0
  -- (v) For EVERY positive L : C^n → R₊, bounded L-index in b₁ (m₀ = 1) and unbounded L-index in b₂
  · intro L hL
    constructor
    -- Bounded L-index in b₁ with m₀ = 1
    · refine ⟨1, fun k z dk hdk => ?_⟩
      let c0 := (1 - inner z u₁ * C.ofR (R.inv (vecNorm m₁))) * fBase (inner z u₂)
      let c1 := -(fBase (inner z u₂))
      have hslice : (fun t => π (vadd z (vsmul t b₁))) = (fun t => c0 + c1 * t) := by
        funext t; dsimp only [π, c0, c1]
        rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
            hu₂_b1, C.mul_zero, C.add_zero, hu₁_b1,
            C.right_distrib (inner z u₁), C.mul_assoc t, ← C.ofR_mul,
            R.mul_inv_cancel _ (R.ne_of_lt hm₁_pos).symm]
        change (1 - (inner z u₁ * C.ofR (R.inv (vecNorm m₁)) + t * 1)) * fBase (inner z u₂) =
               (1 - inner z u₁ * C.ofR (R.inv (vecNorm m₁))) * fBase (inner z u₂) + -fBase (inner z u₂) * t
        rw [C.mul_one, C.sub_eq_add_neg 1, C.neg_add, ← C.add_assoc 1, ← C.sub_eq_add_neg 1,
            C.right_distrib, C.neg_mul, C.neg_mul, C.mul_comm t]
      have hd0 : HasDirectionalDeriv π b₁ 0 z c0 := by
        unfold HasDirectionalDeriv; rw [hslice]; change c0 + c1 * 0 = c0; rw [C.mul_zero, C.add_zero]
      have hd1 : HasDirectionalDeriv π b₁ 1 z c1 := by
        unfold HasDirectionalDeriv; rw [hslice]
        refine ⟨fun _ => c1, fun t => ?_, rfl⟩
        have := hasComplexDerivAt_add (hasComplexDerivAt_const c0 t) (hasComplexDerivAt_smul c1 (hasComplexDerivAt_id t))
        rwa [C.zero_add, C.mul_one] at this
      have hd_ge2 : ∀ m : Nat, 2 ≤ m → HasDirectionalDeriv π b₁ m z 0 := by
        intro m hm
        cases m with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            unfold HasDirectionalDeriv; rw [hslice]
            refine ⟨fun _ => c1, fun t => ?_, hasNthComplexDeriv_const c1 (m + 1) (Nat.succ_pos m) 0⟩
            have := hasComplexDerivAt_add (hasComplexDerivAt_const c0 t) (hasComplexDerivAt_smul c1 (hasComplexDerivAt_id t))
            rwa [C.zero_add, C.mul_one] at this
      refine ⟨fun j => if j.val = 0 then c0 else c1, fun j => ?_, ?_⟩
      · cases hj : j.val with
        | zero => simp only [hj, ↓reduceIte]; exact hd0
        | succ n' =>
          have hn' : n' = 0 := by omega
          subst hn'; simp only [hj, Nat.succ_ne_zero, ↓reduceIte]; exact hd1
      · cases k with
        | zero =>
          refine ⟨⟨0, by omega⟩, ?_⟩
          have heq : dk = c0 := hasNthComplexDeriv_unique hdk hd0
          simp only [↓reduceIte, heq]; exact R.le_refl _
        | succ k =>
          cases k with
          | zero =>
            refine ⟨⟨1, by omega⟩, ?_⟩
            have heq : dk = c1 := hasNthComplexDeriv_unique hdk hd1
            simp only [Nat.succ_ne_zero, ↓reduceIte, heq]; exact R.le_refl _
          | succ k =>
            refine ⟨⟨0, by omega⟩, ?_⟩
            have heq : dk = 0 := hasNthComplexDeriv_unique hdk (hd_ge2 (k + 2) (by omega))
            simp only [↓reduceIte, heq, C.abs_zero, R.zero_mul]
            exact R.mul_nonneg (C.abs_nonneg _) (R.le_of_lt (R.inv_pos
              (R.mul_pos (R.ofNat_pos (fact_pos 0)) (R.pow_pos (hL z) 0))))
    -- Unbounded L-index in b₂
    · intro ⟨m₀, hm₀⟩
      let M := m₀ + 1
      have hM : 1 ≤ M := by omega
      let zM : Vec n := vsub (vsmul (C.ofNat (2 ^ M)) u₂)
        (vsmul (C.ofNat (2 ^ M) * inner u₂ u₁ * C.ofR (R.inv (vecNorm m₁))) b₁)
      have hzM_u2 : inner zM u₂ = C.ofNat (2 ^ M) := by
        dsimp only [zM]
        have hsub_l : ∀ x y : Vec n, inner (vsub x y) u₂ = inner x u₂ - inner y u₂ := fun x y => by
          rw [← C.conj_conj (inner (vsub x y) u₂), inner_conj_symm, inner_sub_right, C.conj_sub,
              inner_conj_symm, inner_conj_symm]
        rw [hsub_l, inner_smul_left, inner_smul_left, hu₂_b1, C.mul_zero, C.sub_zero, inner_self]
        have hns : vecNormSq u₂ = 1 := by
          have := R.sqrt_sq (vecNormSq_nonneg u₂); change vecNorm u₂ * vecNorm u₂ = vecNormSq u₂ at this
          rw [hu₂_norm, R.one_mul] at this; exact this.symm
        rw [hns]; exact C.mul_one _
      have hzM_u1 : inner zM u₁ = 0 := by
        dsimp only [zM]
        have hsub_l : ∀ x y : Vec n, inner (vsub x y) u₁ = inner x u₁ - inner y u₁ := fun x y => by
          rw [← C.conj_conj (inner (vsub x y) u₁), inner_conj_symm, inner_sub_right, C.conj_sub,
              inner_conj_symm, inner_conj_symm]
        rw [hsub_l, inner_smul_left, inner_smul_left, hu₁_b1, C.mul_assoc (C.ofNat (2 ^ M) * inner u₂ u₁),
            ← C.ofR_mul, R.mul_comm (R.inv (vecNorm m₁)), R.mul_inv_cancel _ (R.ne_of_lt hm₁_pos).symm]
        change C.ofNat (2 ^ M) * inner u₂ u₁ - C.ofNat (2 ^ M) * inner u₂ u₁ * 1 = 0
        rw [C.mul_one, C.sub_self]
      let cM : C := (-(C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat (2 ^ M))))) ^ M
      let hSlice : C → C := fun t => cM * hCofactor M (C.ofNat (2 ^ M) + C.ofR (vecNorm m₂) * t)
      have hSlice_ent : EntireC hSlice := fun k t₀ => by
        obtain ⟨d, hd⟩ := hCofactor_entire M k (C.ofNat (2 ^ M) + C.ofR (vecNorm m₂) * t₀)
        exact ⟨cM * ((C.ofR (vecNorm m₂)) ^ k * d),
          hasNthComplexDeriv_smul cM (hasNthComplexDeriv_comp_affine (C.ofNat (2 ^ M)) (C.ofR (vecNorm m₂)) hd)⟩
      have hslice_eq : (fun t => π (vadd zM (vsmul t b₂))) = (fun t => (t - 0) ^ M * hSlice t) := by
        funext t; dsimp only [π, hSlice, cM]
        rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
            hzM_u1, hu₁_b2, C.mul_zero, C.add_zero, C.zero_mul, C.sub_zero, C.one_mul,
            hzM_u2, hu₂_b2, C.mul_comm t (C.ofR (vecNorm m₂)),
            fBase_eq_factor_mul_hCofactor hM, C.sub_zero]
        have hlin : 1 - (C.ofNat (2 ^ M) + C.ofR (vecNorm m₂) * t) * C.ofR (R.inv (R.ofNat (2 ^ M))) =
            t * (-(C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat (2 ^ M))))) := by
          rw [C.right_distrib]
          have h1 : C.ofNat (2 ^ M) * C.ofR (R.inv (R.ofNat (2 ^ M))) = 1 := by
            unfold C.ofNat; rw [← C.ofR_mul, R.mul_inv_cancel _ (R.ne_of_lt (R.ofNat_pos (Nat.pow_pos (by omega)))).symm]; rfl
          rw [h1, C.sub_eq_add_neg, C.neg_add, ← C.add_assoc, C.add_neg_cancel, C.zero_add,
              C.mul_neg, C.mul_comm (C.ofR (vecNorm m₂)) t, C.mul_assoc t]
        rw [hlin]
        have hpow_mul : ∀ x y : C, ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k := by
          intro x y k; induction k with
          | zero => exact (C.one_mul 1).symm
          | succ k ih => rw [C.pow_succ, ih, C.pow_succ, C.pow_succ, C.mul_assoc, ← C.mul_assoc (y ^ k), C.mul_comm (y ^ k) x, C.mul_assoc x, ← C.mul_assoc]
        rw [hpow_mul, C.mul_assoc]
      have hdM : HasDirectionalDeriv π b₂ M zM (C.ofNat (fact M) * hSlice 0) := by
        unfold HasDirectionalDeriv; rw [hslice_eq]
        exact hasNthComplexDeriv_pow_mul_eq 0 hSlice_ent M
      obtain ⟨d, hd, k, hk_le⟩ := hm₀ M zM (C.ofNat (fact M) * hSlice 0) hdM
      have hdk_zero : d k = 0 := by
        have h0 : HasDirectionalDeriv π b₂ k.val zM 0 := by
          unfold HasDirectionalDeriv; rw [hslice_eq]
          exact hasNthComplexDeriv_pow_mul_zero 0 hSlice_ent M k.val k.isLt
        exact hasNthComplexDeriv_unique (hd k) h0
      rw [hdk_zero, C.abs_zero, R.zero_mul] at hk_le
      have hcM_ne : cM ≠ 0 := by
        have hbase_ne : -(C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat (2 ^ M)))) ≠ 0 := by
          intro h0
          have h1 : C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat (2 ^ M))) = 0 := by
            rw [← C.neg_neg (C.ofR (vecNorm m₂) * C.ofR (R.inv (R.ofNat (2 ^ M)))), h0, C.neg_zero]
          rw [← C.ofR_mul] at h1
          exact (R.ne_of_lt (R.mul_pos hm₂_pos (R.inv_pos (R.ofNat_pos (Nat.pow_pos (by omega)))))).symm (congrArg C.re h1)
        have hpow_ne : ∀ x : C, x ≠ 0 → ∀ k : Nat, x ^ k ≠ 0 := by
          intro x hx k; induction k with
          | zero => intro h0; exact (R.ne_of_lt R.zero_lt_one).symm (congrArg C.re h0)
          | succ k ih => rw [C.pow_succ]; intro h0; cases C.mul_eq_zero h0 with | inl h => exact ih h | inr h => exact hx h
        exact hpow_ne _ hbase_ne M
      have hh0_ne : hSlice 0 ≠ 0 := by
        dsimp only [hSlice]; rw [C.mul_zero, C.add_zero]
        intro h0; cases C.mul_eq_zero h0 with | inl h1 => exact hcM_ne h1 | inr h2 => exact hCofactor_ne_zero hM h2
      have hdM_ne : C.ofNat (fact M) * hSlice 0 ≠ 0 := by
        intro h0; cases C.mul_eq_zero h0 with
        | inl h1 => exact (R.ne_of_lt (R.ofNat_pos (fact_pos M))).symm (congrArg C.re h1)
        | inr h2 => exact hh0_ne h2
      have hlhs_pos : 0 < C.abs (C.ofNat (fact M) * hSlice 0) * R.inv (R.ofNat (fact M) * (L zM) ^ M) :=
        R.mul_pos (C.abs_pos hdM_ne) (R.inv_pos (R.mul_pos (R.ofNat_pos (fact_pos M)) (R.pow_pos (hL zM) M)))
      exact (R.lt_iff_not_le.mp hlhs_pos) hk_le

end PlanarZeros

#print axioms PlanarZeros.problem14_single_ray_resolution
#print axioms PlanarZeros.problem14_nonconstant_resolution

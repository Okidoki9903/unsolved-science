/-
  Disproof of Problem 16 of A. Martinez-Abejon, E. Odell, and M. M. Popov,
  "Some open problems on the classical function space L_1",
  Matematychni Studii, Vol. 24, No. 2 (2005), pp. 173-191
  (originally posed by J. Bourgain and H. P. Rosenthal, J. Funct. Anal. 52 (1983), 149-188).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).

  Architecture:
    Section 1. Exact rationals Q (quotient of Int x {n : Nat // 0 < n}).
    Section 2. Real numbers Real (Cauchy completion of Q).
    Section 3. Dyadic step functions DStep on [0, 1) with exact integral and L_1-norm.
    Section 4. Classical Banach lattice L_1[0, 1] as the Cauchy completion of DStep,
               with real vector space structure, norm, completeness, and positive cone L_1^+.
    Section 5. Explicit counterexample operator T : L_1[0, 1] -> L_1[0, 1].
    Section 6. Proof of bounded linearity, injectivity, closedness of T(L_1^+),
               T(P), and T(P_B), and non-closedness of T(B_{L_1}).
    Section 7. Main theorem problem16_disproved and axiom verification.
-/

namespace Problem16

/-! ## Section 1: Exact Rationals Q -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl

theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (hab : QRaw.equiv a b) (hbc : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance QSetoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

abbrev Q : Type := Quotient QSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (n : Int)
def zero : Q := ofInt 0
def one : Q := ofInt 1

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance : OfNat Q n := ⟨ofNat n⟩

private theorem nat_cast_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def absRaw (a : QRaw) : QRaw := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def leRaw (a b : QRaw) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def ltRaw (a b : QRaw) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem addRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : QRaw.equiv a₁ a₂) (hb : QRaw.equiv b₁ b₂) :
    QRaw.equiv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold QRaw.equiv addRaw at *
  simp only [Int.natCast_mul]
  grind

private theorem negRaw_resp {a b : QRaw} (h : QRaw.equiv a b) :
    QRaw.equiv (negRaw a) (negRaw b) := by
  unfold QRaw.equiv negRaw at *; grind

private theorem mulRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : QRaw.equiv a₁ a₂) (hb : QRaw.equiv b₁ b₂) :
    QRaw.equiv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold QRaw.equiv mulRaw at *
  simp only [Int.natCast_mul]
  grind

private theorem natAbs_mul_cast (x : Int) (d : Nat) :
    ((x * (d : Int)).natAbs : Int) = (x.natAbs : Int) * (d : Int) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]

private theorem absRaw_resp {a b : QRaw} (h : QRaw.equiv a b) :
    QRaw.equiv (absRaw a) (absRaw b) := by
  unfold QRaw.equiv absRaw at *
  rw [← natAbs_mul_cast, ← natAbs_mul_cast, h]

private theorem leRaw_resp_imp {a₁ a₂ b₁ b₂ : QRaw} (ha : QRaw.equiv a₁ a₂) (hb : QRaw.equiv b₁ b₂)
    (h : leRaw a₁ b₁) : leRaw a₂ b₂ := by
  unfold QRaw.equiv leRaw at *
  have hmul : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
    Int.mul_pos (nat_cast_pos a₁.den_pos) (nat_cast_pos b₁.den_pos)
  have hpos2 : (0 : Int) ≤ (a₂.den : Int) * (b₂.den : Int) :=
    Int.le_of_lt (Int.mul_pos (nat_cast_pos a₂.den_pos) (nat_cast_pos b₂.den_pos))
  have h1 := Int.mul_le_mul_of_nonneg_right h hpos2
  have hL : (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) = (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) := by grind
  have hR : (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) = (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by grind
  rw [hL, hR] at h1
  exact Int.le_of_mul_le_mul_right h1 hmul

private theorem ltRaw_resp_imp {a₁ a₂ b₁ b₂ : QRaw} (ha : QRaw.equiv a₁ a₂) (hb : QRaw.equiv b₁ b₂)
    (h : ltRaw a₁ b₁) : ltRaw a₂ b₂ := by
  unfold QRaw.equiv ltRaw at *
  have hmul : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
    Int.mul_pos (nat_cast_pos a₁.den_pos) (nat_cast_pos b₁.den_pos)
  have hpos2 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
    Int.mul_pos (nat_cast_pos a₂.den_pos) (nat_cast_pos b₂.den_pos)
  have h1 := Int.mul_lt_mul_of_pos_right h hpos2
  have hL : (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) = (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) := by grind
  have hR : (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) = (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by grind
  rw [hL, hR] at h1
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hmul)

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (addRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRaw_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (negRaw a))
    (fun _ _ h => Quotient.sound (negRaw_resp h))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (mulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRaw_resp ha hb))

def abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (absRaw a))
    (fun _ _ h => Quotient.sound (absRaw_resp h))

def le : Q → Q → Prop :=
  Quotient.lift₂ leRaw
    (fun _ _ _ _ ha hb => propext ⟨leRaw_resp_imp ha hb, leRaw_resp_imp (QRaw.equiv_symm ha) (QRaw.equiv_symm hb)⟩)

def lt : Q → Q → Prop :=
  Quotient.lift₂ ltRaw
    (fun _ _ _ _ ha hb => propext ⟨ltRaw_resp_imp ha hb, ltRaw_resp_imp (QRaw.equiv_symm ha) (QRaw.equiv_symm hb)⟩)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

def divNat (a : Q) (d : Nat) (hd : 0 < d) : Q :=
  a * mk 1 d hd

def posPart : Q → Q :=
  Quotient.lift (fun (r : QRaw) => if 0 ≤ r.num then Quotient.mk QSetoid r else (0 : Q))
    (fun (r₁ r₂ : QRaw) (heq : QRaw.equiv r₁ r₂) => by
      have h1 : 0 ≤ r₁.num ↔ 0 ≤ r₂.num := by
        unfold QRaw.equiv at heq
        have hd1 : (0 : Int) < r₁.den := nat_cast_pos r₁.den_pos
        have hd2 : (0 : Int) < r₂.den := nat_cast_pos r₂.den_pos
        constructor
        · intro h
          have hmul : 0 * (r₁.den : Int) ≤ r₂.num * r₁.den := by
            rw [Int.zero_mul, ← heq]; exact Int.mul_nonneg h (Int.le_of_lt hd2)
          exact Int.le_of_mul_le_mul_right hmul hd1
        · intro h
          have hmul : 0 * (r₂.den : Int) ≤ r₁.num * r₂.den := by
            rw [Int.zero_mul, heq]; exact Int.mul_nonneg h (Int.le_of_lt hd1)
          exact Int.le_of_mul_le_mul_right hmul hd2
      by_cases hr1 : 0 ≤ r₁.num
      · have hr2 : 0 ≤ r₂.num := h1.mp hr1
        simp only [hr1, hr2, ↓reduceIte]
        exact Quotient.sound heq
      · have hr2 : ¬ 0 ≤ r₂.num := fun h => hr1 (h1.mpr h)
        simp only [hr1, hr2, ↓reduceIte])

/-! Basic ring and order lemmas for Q -/

theorem add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show QRaw.equiv (addRaw x y) (addRaw y x)
    unfold QRaw.equiv addRaw; simp only [Int.natCast_mul]; grind)

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show QRaw.equiv (addRaw (addRaw x y) z) (addRaw x (addRaw y z))
    unfold QRaw.equiv addRaw; simp only [Int.natCast_mul]; grind)

theorem zero_add (a : Q) : (0 : Q) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    show QRaw.equiv (addRaw ⟨0, 1, by omega⟩ x) x
    unfold QRaw.equiv addRaw; simp only [Int.natCast_mul]; grind)

theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = (0 : Q) :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    show QRaw.equiv (addRaw x (negRaw x)) ⟨0, 1, by omega⟩
    unfold QRaw.equiv addRaw negRaw; simp only [Int.natCast_mul]; grind)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Q) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    show QRaw.equiv (negRaw (negRaw x)) x
    unfold QRaw.equiv negRaw; grind)

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show QRaw.equiv (negRaw (addRaw x y)) (addRaw (negRaw x) (negRaw y))
    unfold QRaw.equiv addRaw negRaw; simp only [Int.natCast_mul]; grind)

theorem mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show QRaw.equiv (mulRaw x y) (mulRaw y x)
    unfold QRaw.equiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show QRaw.equiv (mulRaw (mulRaw x y) z) (mulRaw x (mulRaw y z))
    unfold QRaw.equiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem one_mul (a : Q) : (1 : Q) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    show QRaw.equiv (mulRaw ⟨1, 1, by omega⟩ x) x
    unfold QRaw.equiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : (0 : Q) * a = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    show QRaw.equiv (mulRaw ⟨0, 1, by omega⟩ x) ⟨0, 1, by omega⟩
    unfold QRaw.equiv mulRaw; simp only [Int.natCast_mul]; grind)

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show QRaw.equiv (mulRaw x (addRaw y z)) (addRaw (mulRaw x y) (mulRaw x z))
    unfold QRaw.equiv addRaw mulRaw; simp only [Int.natCast_mul]; grind)

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show QRaw.equiv (mulRaw (negRaw x) y) (negRaw (mulRaw x y))
    unfold QRaw.equiv mulRaw negRaw; simp only [Int.natCast_mul]; grind)

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun x y (h1 : leRaw x y) (h2 : leRaw y x) => Quotient.sound (by
    show QRaw.equiv x y; unfold QRaw.equiv leRaw at *; omega)) h1 h2

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun x y z (h1 : leRaw x y) (h2 : leRaw y z) => by
    show leRaw x z; unfold leRaw at *
    have hy : (0 : Int) < y.den := nat_cast_pos y.den_pos
    have hx : (0 : Int) ≤ x.den := Int.le_of_lt (nat_cast_pos x.den_pos)
    have hz : (0 : Int) ≤ z.den := Int.le_of_lt (nat_cast_pos z.den_pos)
    have h1' := Int.mul_le_mul_of_nonneg_right h1 hz
    have h2' := Int.mul_le_mul_of_nonneg_right h2 hx
    have hcomb : x.num * ↑z.den * ↑y.den ≤ z.num * ↑x.den * ↑y.den := by
      have : x.num * ↑y.den * ↑z.den = x.num * ↑z.den * ↑y.den := by grind
      have : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by grind
      have : z.num * ↑y.den * ↑x.den = z.num * ↑x.den * ↑y.den := by grind
      omega
    exact Int.le_of_mul_le_mul_right hcomb hy) h1 h2

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    show leRaw x y ∨ leRaw y x; unfold leRaw; omega

theorem lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    show ltRaw x y ↔ leRaw x y ∧ ¬ leRaw y x
    unfold ltRaw leRaw; omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem not_lt_of_le {a b : Q} (h : b ≤ a) : ¬ a < b := by
  rw [lt_iff_le_not_le]; intro h'; exact h'.2 h

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Quotient.inductionOn₂ a b (fun w x =>
    Quotient.inductionOn₂ c d fun y z (h1 : leRaw w x) (h2 : leRaw y z) => by
      show leRaw (addRaw w y) (addRaw x z)
      unfold leRaw addRaw at *
      simp only [Int.natCast_mul]
      have h1' := Int.mul_le_mul_of_nonneg_right h1
        (Int.le_of_lt (Int.mul_pos (nat_cast_pos y.den_pos) (nat_cast_pos z.den_pos)))
      have h2' := Int.mul_le_mul_of_nonneg_right h2
        (Int.le_of_lt (Int.mul_pos (nat_cast_pos w.den_pos) (nat_cast_pos x.den_pos)))
      have e1 : (w.num * ↑y.den + y.num * ↑w.den) * (↑x.den * ↑z.den)
          = (w.num * ↑x.den) * (↑y.den * ↑z.den) + (y.num * ↑z.den) * (↑w.den * ↑x.den) := by grind
      have e2 : (x.num * ↑z.den + z.num * ↑x.den) * (↑w.den * ↑y.den)
          = (x.num * ↑w.den) * (↑y.den * ↑z.den) + (z.num * ↑y.den) * (↑w.den * ↑x.den) := by grind
      omega) h1 h2

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Quotient.inductionOn₂ a b (fun w x =>
    Quotient.inductionOn₂ c d fun y z (h1 : ltRaw w x) (h2 : ltRaw y z) => by
      show ltRaw (addRaw w y) (addRaw x z)
      unfold ltRaw addRaw at *
      simp only [Int.natCast_mul]
      have h1' := Int.mul_lt_mul_of_pos_right h1
        (Int.mul_pos (nat_cast_pos y.den_pos) (nat_cast_pos z.den_pos))
      have h2' := Int.mul_lt_mul_of_pos_right h2
        (Int.mul_pos (nat_cast_pos w.den_pos) (nat_cast_pos x.den_pos))
      have e1 : (w.num * ↑y.den + y.num * ↑w.den) * (↑x.den * ↑z.den)
          = (w.num * ↑x.den) * (↑y.den * ↑z.den) + (y.num * ↑z.den) * (↑w.den * ↑x.den) := by grind
      have e2 : (x.num * ↑z.den + z.num * ↑x.den) * (↑w.den * ↑y.den)
          = (x.num * ↑w.den) * (↑y.den * ↑z.den) + (z.num * ↑y.den) * (↑w.den * ↑x.den) := by grind
      omega) h1 h2

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Quotient.inductionOn₃ a b c (fun x y z (h : leRaw x y) (hc : leRaw ⟨0, 1, by omega⟩ z) => by
    show leRaw (mulRaw z x) (mulRaw z y)
    unfold leRaw mulRaw at *; dsimp at hc
    simp only [Int.natCast_mul]
    have hz : (0 : Int) ≤ z.num := by omega
    have hzd : (0 : Int) ≤ (z.den : Int) := Int.le_of_lt (nat_cast_pos z.den_pos)
    have h1 := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hz hzd)
    have e1 : z.num * ↑z.den * (x.num * ↑y.den) = z.num * x.num * (↑z.den * ↑y.den) := by grind
    have e2 : z.num * ↑z.den * (y.num * ↑x.den) = z.num * y.num * (↑z.den * ↑x.den) := by grind
    omega) h hc

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Quotient.inductionOn₂ a b (fun x y (ha : ltRaw ⟨0, 1, by omega⟩ x) (hb : ltRaw ⟨0, 1, by omega⟩ y) => by
    show ltRaw ⟨0, 1, by omega⟩ (mulRaw x y)
    unfold ltRaw mulRaw at *; dsimp at *
    have hx : (0 : Int) < x.num := by omega
    have hy : (0 : Int) < y.num := by omega
    have := Int.mul_pos hx hy
    omega) ha hb

theorem abs_nonneg (a : Q) : 0 ≤ abs a :=
  Quotient.inductionOn a fun x => by
    show leRaw ⟨0, 1, by omega⟩ (absRaw x); unfold leRaw absRaw; dsimp; omega

theorem abs_zero : abs 0 = 0 :=
  Quotient.sound (by show QRaw.equiv (absRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv absRaw; decide)

theorem abs_neg (a : Q) : abs (-a) = abs a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    show QRaw.equiv (absRaw (negRaw x)) (absRaw x)
    unfold QRaw.equiv absRaw negRaw; rw [Int.natAbs_neg])

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : b - a = -(a - b) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b :=
  Quotient.inductionOn₂ a b fun x y => by
    show leRaw (absRaw (addRaw x y)) (addRaw (absRaw x) (absRaw y))
    unfold leRaw absRaw addRaw
    simp only [Int.natCast_mul]
    have hd : (0 : Int) ≤ (x.den : Int) * (y.den : Int) :=
      Int.le_of_lt (Int.mul_pos (nat_cast_pos x.den_pos) (nat_cast_pos y.den_pos))
    have htri : ((x.num * ↑y.den + y.num * ↑x.den).natAbs : Int) ≤
        ((x.num * ↑y.den).natAbs : Int) + ((y.num * ↑x.den).natAbs : Int) := by
      have := Int.natAbs_add_le (x.num * ↑y.den) (y.num * ↑x.den); omega
    rw [natAbs_mul_cast, natAbs_mul_cast] at htri
    exact Int.mul_le_mul_of_nonneg_right htri hd

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show QRaw.equiv (absRaw (mulRaw x y)) (mulRaw (absRaw x) (absRaw y))
    unfold QRaw.equiv absRaw mulRaw
    rw [Int.natAbs_mul, Int.natCast_mul])

theorem abs_eq_self_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a :=
  Quotient.inductionOn a (fun x (h : leRaw ⟨0, 1, by omega⟩ x) => Quotient.sound (by
    show QRaw.equiv (absRaw x) x
    unfold QRaw.equiv absRaw leRaw at *; dsimp at *
    have hx : 0 ≤ x.num := by omega
    have : (x.num.natAbs : Int) = x.num := by omega
    rw [this])) h

theorem le_abs_self (a : Q) : a ≤ abs a :=
  Quotient.inductionOn a fun x => by
    show leRaw x (absRaw x); unfold leRaw absRaw
    have h : x.num ≤ (x.num.natAbs : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (nat_cast_pos x.den_pos))

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  rw [← abs_neg]; exact le_abs_self (-a)

theorem abs_eq_zero_iff {a : Q} : abs a = 0 ↔ a = 0 :=
  Quotient.inductionOn a fun x => by
    constructor
    · intro h
      have heq : QRaw.equiv (absRaw x) ⟨0, 1, by omega⟩ := Quotient.exact h
      show Quotient.mk QSetoid x = Quotient.mk QSetoid ⟨0, 1, by omega⟩
      apply Quotient.sound
      show QRaw.equiv x ⟨0, 1, by omega⟩
      unfold QRaw.equiv absRaw at heq; dsimp at heq
      unfold QRaw.equiv; dsimp; omega
    · intro h; rw [h, abs_zero]

theorem abs_posPart_sub_le (a b : Q) : abs (posPart a - posPart b) ≤ abs (a - b) :=
  Quotient.inductionOn₂ a b fun x y => by
    change le (abs ((if 0 ≤ x.num then (Quotient.mk QSetoid x : Q) else (0 : Q)) -
                    (if 0 ≤ y.num then (Quotient.mk QSetoid y : Q) else (0 : Q))))
              (abs ((Quotient.mk QSetoid x : Q) - (Quotient.mk QSetoid y : Q)))
    by_cases hx : 0 ≤ x.num <;> by_cases hy : 0 ≤ y.num
    · simp only [hx, hy, ↓reduceIte]; exact le_refl _
    · simp only [hx, hy, ↓reduceIte]
      show leRaw (absRaw (addRaw x (negRaw ⟨0, 1, by omega⟩))) (absRaw (addRaw x (negRaw y)))
      unfold leRaw absRaw addRaw negRaw; dsimp
      have hx' : (0 : Int) ≤ x.num * ↑y.den := Int.mul_nonneg hx (Int.le_of_lt (nat_cast_pos y.den_pos))
      have hy' : (0 : Int) ≤ (-y.num) * ↑x.den := Int.mul_nonneg (by omega) (Int.le_of_lt (nat_cast_pos x.den_pos))
      have h1 : (x.num.natAbs : Int) * (↑x.den * ↑y.den) = (x.num * ↑y.den) * ↑x.den := by
        have : (x.num.natAbs : Int) = x.num := by omega
        grind
      have h2 : ((x.num * ↑y.den + -y.num * ↑x.den).natAbs : Int) * (↑x.den * 1)
          = (x.num * ↑y.den + (-y.num) * ↑x.den) * ↑x.den := by
        have : ((x.num * ↑y.den + -y.num * ↑x.den).natAbs : Int) = x.num * ↑y.den + (-y.num) * ↑x.den := by omega
        grind
      have h3 : (x.num * ↑y.den) * ↑x.den ≤ (x.num * ↑y.den + (-y.num) * ↑x.den) * ↑x.den :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (nat_cast_pos x.den_pos))
      have e0 : ((x.num * 1 + 0 * ↑x.den).natAbs : Int) = (x.num.natAbs : Int) := by
        have : x.num * 1 + 0 * ↑x.den = x.num := by omega
        rw [this]
      rw [e0]; omega
    · simp only [hx, hy, ↓reduceIte]
      show leRaw (absRaw (addRaw ⟨0, 1, by omega⟩ (negRaw y))) (absRaw (addRaw x (negRaw y)))
      unfold leRaw absRaw addRaw negRaw; dsimp
      have hx' : (0 : Int) ≤ (-x.num) * ↑y.den := Int.mul_nonneg (by omega) (Int.le_of_lt (nat_cast_pos y.den_pos))
      have hy' : (0 : Int) ≤ y.num * ↑x.den := Int.mul_nonneg hy (Int.le_of_lt (nat_cast_pos x.den_pos))
      have e0 : ((0 * ↑y.den + -y.num * 1).natAbs : Int) = y.num := by omega
      have e1 : ((x.num * ↑y.den + -y.num * ↑x.den).natAbs : Int) = (-x.num) * ↑y.den + y.num * ↑x.den := by
        have hneg : x.num * ↑y.den + -y.num * ↑x.den = -((-x.num) * ↑y.den + y.num * ↑x.den) := by grind
        rw [hneg, Int.natAbs_neg]; omega
      rw [e0, e1]
      have h3 : (y.num * ↑x.den) * ↑y.den ≤ ((-x.num) * ↑y.den + y.num * ↑x.den) * ↑y.den :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (nat_cast_pos y.den_pos))
      have eL : y.num * (↑x.den * ↑y.den) = (y.num * ↑x.den) * ↑y.den := by grind
      have eR : ((-x.num) * ↑y.den + y.num * ↑x.den) * (1 * ↑y.den) = ((-x.num) * ↑y.den + y.num * ↑x.den) * ↑y.den := by grind
      omega
    · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]
      exact abs_nonneg _

theorem half_pos {ε : Q} (h : 0 < ε) : 0 < ε * mk 1 2 (by omega) :=
  mul_pos h (by show ltRaw ⟨0, 1, by omega⟩ ⟨1, 2, by omega⟩; unfold ltRaw; dsimp; omega)

theorem half_add_half (ε : Q) : ε * mk 1 2 (by omega) + ε * mk 1 2 (by omega) = ε := by
  rw [← left_distrib]
  have h : mk 1 2 (by omega) + mk 1 2 (by omega) = 1 :=
    Quotient.sound (by show QRaw.equiv (addRaw ⟨1, 2, by omega⟩ ⟨1, 2, by omega⟩) ⟨1, 1, by omega⟩; unfold QRaw.equiv addRaw; decide)
  rw [h, mul_one]

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by omega)

theorem exists_inv_pow2_lt {ε : Q} (h : 0 < ε) :
    ∃ N : Nat, mk 1 (2 ^ N) (pow2_pos N) < ε :=
  Quotient.inductionOn ε (fun r (h : ltRaw ⟨0, 1, by omega⟩ r) => by
    unfold ltRaw at h; dsimp at h
    have hr : 0 < r.num := by omega
    refine ⟨r.den + 1, ?_⟩
    show ltRaw ⟨1, 2 ^ (r.den + 1), pow2_pos _⟩ r
    unfold ltRaw
    have hpow : r.den < 2 ^ (r.den + 1) := by
      have : r.den + 1 < 2 ^ (r.den + 1) := Nat.lt_two_pow_self
      omega
    have h1 : (r.den : Int) < ((2 ^ (r.den + 1) : Nat) : Int) := Int.ofNat_lt.mpr hpow
    have h2 : ((2 ^ (r.den + 1) : Nat) : Int) ≤ r.num * ((2 ^ (r.den + 1) : Nat) : Int) := by
      have hP : (0 : Int) ≤ ((2 ^ (r.den + 1) : Nat) : Int) := Int.natCast_nonneg _
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ r.num by omega) hP
      omega
    show (1 : Int) * (r.den : Int) < r.num * ((2 ^ (r.den + 1) : Nat) : Int)
    omega) h

theorem exists_mul_inv_pow2_lt {M ε : Q} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N : Nat, M * mk 1 (2 ^ N) (pow2_pos N) < ε :=
  Quotient.inductionOn₂ M ε (fun m e (hm : leRaw ⟨0, 1, by omega⟩ m) (he : ltRaw ⟨0, 1, by omega⟩ e) => by
    unfold leRaw at hm; unfold ltRaw at he; dsimp at hm he
    have hm' : 0 ≤ m.num := by omega
    have he' : 0 < e.num := by omega
    refine ⟨m.num.natAbs * e.den + 1, ?_⟩
    show ltRaw (mulRaw m ⟨1, 2 ^ (m.num.natAbs * e.den + 1), pow2_pos _⟩) e
    unfold ltRaw mulRaw
    have hpow : m.num.natAbs * e.den < 2 ^ (m.num.natAbs * e.den + 1) := by
      have := Nat.lt_two_pow_self (n := m.num.natAbs * e.den + 1); omega
    have h1 : m.num * (e.den : Int) < ((2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int) := by
      have hmn : m.num = (m.num.natAbs : Int) := by omega
      rw [hmn, ← Int.natCast_mul]
      exact Int.ofNat_lt.mpr hpow
    have h2 : ((2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int) ≤
        e.num * ((m.den : Int) * ((2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int)) := by
      have hmd : (1 : Int) ≤ m.den := by have := m.den_pos; omega
      have h1' : (1 : Int) ≤ e.num * (m.den : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ e.num by omega) (show (0 : Int) ≤ m.den by omega)
        omega
      have := Int.mul_le_mul_of_nonneg_right h1' (Int.natCast_nonneg (2 ^ (m.num.natAbs * e.den + 1)))
      have eq1 : e.num * ↑m.den * ((2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int)
          = e.num * (↑m.den * ((2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int)) := by grind
      omega
    have hcast : ((m.den * 2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int)
        = (m.den : Int) * ((2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int) := Int.natCast_mul _ _
    show m.num * 1 * (e.den : Int) < e.num * ((m.den * 2 ^ (m.num.natAbs * e.den + 1) : Nat) : Int)
    rw [hcast, Int.mul_one]
    exact Int.lt_of_lt_of_le h1 h2) hM hε

theorem lt_add_of_pos_right (a : Q) {ε : Q} (hε : 0 < ε) : a < a + ε :=
  Quotient.inductionOn₂ a ε (fun rx re (he : ltRaw ⟨0, 1, by omega⟩ re) => by
    show ltRaw rx (addRaw rx re)
    unfold ltRaw addRaw at *; dsimp at *
    have h1 : (0 : Int) < re.num := by omega
    have h2 : (0 : Int) < (rx.den : Int) * (rx.den : Int) :=
      Int.mul_pos (nat_cast_pos rx.den_pos) (nat_cast_pos rx.den_pos)
    have h3 := Int.mul_pos h1 h2
    grind) hε

theorem sub_pos {a b : Q} (h : b < a) : 0 < a - b :=
  Quotient.inductionOn₂ a b (fun ra rb (hlt : ltRaw rb ra) => by
    show ltRaw ⟨0, 1, by omega⟩ (addRaw ra (negRaw rb))
    unfold ltRaw addRaw negRaw at *; dsimp at *; grind) h

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c :=
  Quotient.inductionOn₃ a b c (fun ra rb rc (hab : ltRaw ra rb) (hcp : ltRaw ⟨0, 1, by omega⟩ rc) => by
    show ltRaw (mulRaw ra rc) (mulRaw rb rc)
    unfold ltRaw mulRaw at *; dsimp at *
    have hc1 : (0 : Int) < rc.num := by omega
    have hc2 : (0 : Int) < rc.num * (rc.den : Int) := Int.mul_pos hc1 (nat_cast_pos rc.den_pos)
    have := Int.mul_lt_mul_of_pos_right hab hc2
    grind) h hc

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) := ⟨le_trans⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· < · : Q → Q → Prop) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) (· < · : Q → Q → Prop) := ⟨lt_trans⟩

end Q

/-! ## Section 2: Real Numbers (Cauchy completion of Q) -/

structure RealCauchy where
  seq : Nat → Q
  cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

def RealEquiv (a b : RealCauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem RealEquiv.refl (a : RealCauchy) : RealEquiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem RealEquiv.symm {a b : RealCauchy} (h : RealEquiv a b) : RealEquiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem RealEquiv.trans {a b c : RealCauchy} (hab : RealEquiv a b) (hbc : RealEquiv b c) :
    RealEquiv a c := fun ε hε => by
  have h2 := Q.half_pos hε
  obtain ⟨N₁, hN₁⟩ := hab _ h2
  obtain ⟨N₂, hN₂⟩ := hbc _ h2
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have h1 : Q.abs (a.seq n - b.seq n) < ε * Q.mk 1 2 (by omega) := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' : Q.abs (b.seq n - c.seq n) < ε * Q.mk 1 2 (by omega) := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.seq n), Q.add_comm (-b.seq n), Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  calc Q.abs ((a.seq n - b.seq n) + (b.seq n - c.seq n))
      ≤ Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) := Q.abs_add_le _ _
    _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add h1 h2'
    _ = ε := Q.half_add_half ε

instance RealSetoid : Setoid RealCauchy where
  r := RealEquiv
  iseqv := ⟨RealEquiv.refl, RealEquiv.symm, RealEquiv.trans⟩

abbrev Real : Type := Quotient RealSetoid

namespace Real

def ofQ (q : Q) : Real :=
  Quotient.mk RealSetoid ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩⟩

def zero : Real := ofQ 0
def one : Real := ofQ 1

instance : Zero Real := ⟨zero⟩
instance : One Real := ⟨one⟩

def leRaw (a b : RealCauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

private theorem leRaw_resp {a₁ a₂ b₁ b₂ : RealCauchy} (ha : RealEquiv a₁ a₂) (hb : RealEquiv b₁ b₂)
    (h : leRaw a₁ b₁) : leRaw a₂ b₂ := fun ε hε => by
  have h2 := Q.half_pos hε
  have h4 := Q.half_pos h2
  obtain ⟨N₁, hN₁⟩ := ha _ h4
  obtain ⟨N₂, hN₂⟩ := hb _ h4
  obtain ⟨N₃, hN₃⟩ := h _ h2
  refine ⟨Nat.max N₁ (Nat.max N₂ N₃), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hn3 : N₃ ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have ha' : a₂.seq n - a₁.seq n ≤ ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) := by
    have h := hN₁ n hn1
    rw [Q.abs_sub_comm] at h
    exact Q.le_trans (Q.le_abs_self _) (Q.le_of_lt h)
  have hb' : b₁.seq n - b₂.seq n ≤ ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) :=
    Q.le_trans (Q.le_abs_self _) (Q.le_of_lt (hN₂ n hn2))
  have h3 := hN₃ n hn3
  have hsum := Q.add_le_add (Q.add_le_add ha' hb') h3
  have eL : (a₂.seq n - a₁.seq n) + (b₁.seq n - b₂.seq n) + a₁.seq n = a₂.seq n + (b₁.seq n - b₂.seq n) := by
    rw [Q.add_assoc, Q.add_comm (b₁.seq n - b₂.seq n) (a₁.seq n), ← Q.add_assoc,
        Q.sub_eq_add_neg, Q.add_assoc (a₂.seq n), Q.add_comm (-a₁.seq n) (a₁.seq n),
        Q.add_neg_cancel, Q.add_zero]
  have eR : (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega))
      + (b₁.seq n + ε * Q.mk 1 2 (by omega)) = b₁.seq n + ε := by
    rw [Q.half_add_half, Q.add_comm (ε * Q.mk 1 2 (by omega)) (b₁.seq n + _),
        Q.add_assoc, Q.half_add_half]
  rw [eL, eR] at hsum
  have hfin := Q.add_le_add hsum (Q.le_refl (b₂.seq n - b₁.seq n))
  have eL2 : a₂.seq n + (b₁.seq n - b₂.seq n) + (b₂.seq n - b₁.seq n) = a₂.seq n := by
    rw [Q.add_assoc, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc (b₁.seq n),
        ← Q.add_assoc (-b₂.seq n), Q.add_comm (-b₂.seq n), Q.add_neg_cancel, Q.zero_add,
        Q.add_neg_cancel, Q.add_zero]
  have eR2 : b₁.seq n + ε + (b₂.seq n - b₁.seq n) = b₂.seq n + ε := by
    rw [Q.add_comm (b₁.seq n) ε, Q.add_assoc, Q.sub_eq_add_neg,
        Q.add_comm (b₂.seq n), ← Q.add_assoc (b₁.seq n), Q.add_neg_cancel, Q.zero_add, Q.add_comm]
  rw [eL2, eR2] at hfin
  exact hfin

def le : Real → Real → Prop :=
  Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => propext
    ⟨leRaw_resp ha hb, leRaw_resp (RealEquiv.symm ha) (RealEquiv.symm hb)⟩)

instance : LE Real := ⟨le⟩

theorem le_refl (x : Real) : x ≤ x :=
  Quotient.inductionOn x fun a ε hε => ⟨0, fun n _ => by
    have := Q.add_le_add (Q.le_refl (a.seq n)) (Q.le_of_lt hε)
    rwa [Q.add_zero] at this⟩

theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  Quotient.inductionOn₃ x y z (fun a b c (h1 : leRaw a b) (h2 : leRaw b c) ε hε => by
    have hhalf := Q.half_pos hε
    obtain ⟨N₁, hN₁⟩ := h1 _ hhalf
    obtain ⟨N₂, hN₂⟩ := h2 _ hhalf
    refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
    have ha := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hcomb := Q.le_trans ha (Q.add_le_add hb (Q.le_refl _))
    rwa [Q.add_assoc, Q.half_add_half] at hcomb) h1 h2

theorem ofQ_not_le_of_lt {p q : Q} (h : q < p) : ¬ (ofQ p ≤ ofQ q) := by
  intro hle
  have hdiff : 0 < p - q := Q.sub_pos h
  have hhalf := Q.half_pos hdiff
  obtain ⟨N, hN⟩ := hle _ hhalf
  have hle' : p ≤ q + (p - q) * Q.mk 1 2 (by omega) := hN N (Nat.le_refl N)
  have hlt' : q + (p - q) * Q.mk 1 2 (by omega) < p := by
    have hsum : q + (p - q) * Q.mk 1 2 (by omega) + (p - q) * Q.mk 1 2 (by omega) = p := by
      rw [Q.add_assoc, Q.half_add_half, Q.sub_eq_add_neg, Q.add_comm p, ← Q.add_assoc,
          Q.add_neg_cancel, Q.zero_add]
    have hlt0 := Q.lt_add_of_pos_right (q + (p - q) * Q.mk 1 2 (by omega)) hhalf
    rwa [hsum] at hlt0
  exact Q.not_lt_of_le hle' hlt'

theorem ofQ_le_iff {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    rcases Q.le_total p q with hpq | hqp
    · exact hpq
    · by_cases heq : p = q
      · rw [heq]; exact Q.le_refl _
      · exfalso
        have hlt : q < p := Q.lt_iff_le_not_le.mpr ⟨hqp, fun hpq => heq (Q.le_antisymm hpq hqp)⟩
        exact ofQ_not_le_of_lt hlt h
  · intro hpq ε hε
    refine ⟨0, fun _ _ => ?_⟩
    have := Q.add_le_add hpq (Q.le_of_lt hε)
    rwa [Q.add_zero] at this

def addRaw (a b : RealCauchy) : RealCauchy where
  seq n := a.seq n + b.seq n
  cauchy ε hε := by
    have h2 := Q.half_pos hε
    obtain ⟨N₁, hN₁⟩ := a.cauchy _ h2
    obtain ⟨N₂, hN₂⟩ := b.cauchy _ h2
    refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
    have h1 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc (a.seq m), ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc (a.seq m)]
    rw [heq]
    calc Q.abs ((a.seq m - a.seq n) + (b.seq m - b.seq n))
        ≤ Q.abs (a.seq m - a.seq n) + Q.abs (b.seq m - b.seq n) := Q.abs_add_le _ _
      _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add h1 h2'
      _ = ε := Q.half_add_half ε

def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk RealSetoid (addRaw a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound fun ε hε => by
      have h2 := Q.half_pos hε
      obtain ⟨N₁, hN₁⟩ := ha _ h2
      obtain ⟨N₂, hN₂⟩ := hb _ h2
      refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
      have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2' := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
      show Q.abs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < ε
      have heq : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) = (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
            Q.add_assoc (a₁.seq n), ← Q.add_assoc (b₁.seq n), Q.add_comm (b₁.seq n) (-a₂.seq n),
            Q.add_assoc (-a₂.seq n), ← Q.add_assoc (a₁.seq n)]
      rw [heq]
      calc Q.abs ((a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n))
          ≤ Q.abs (a₁.seq n - a₂.seq n) + Q.abs (b₁.seq n - b₂.seq n) := Q.abs_add_le _ _
        _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add h1 h2'
        _ = ε := Q.half_add_half ε)

def mulQRaw (q : Q) (a : RealCauchy) : RealCauchy where
  seq n := q * a.seq n
  cauchy ε hε := by
    have hq_nonneg : 0 ≤ Q.abs q := Q.abs_nonneg q
    obtain ⟨k, hk⟩ := Q.exists_mul_inv_pow2_lt hq_nonneg (show (0 : Q) < 1 by
      show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold Q.ltRaw; dsimp; omega)
    have hδ : 0 < ε * Q.mk 1 (2 ^ k) (Q.pow2_pos k) :=
      Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ k, Q.pow2_pos k⟩; unfold Q.ltRaw; dsimp; omega)
    obtain ⟨N, hN⟩ := a.cauchy _ hδ
    refine ⟨N, fun m n hm hn => ?_⟩
    rw [← Q.mul_sub, Q.abs_mul]
    have h1 := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (hN m n hm hn)) hq_nonneg
    have h2 : Q.abs q * (ε * Q.mk 1 (2 ^ k) (Q.pow2_pos k))
        = (Q.abs q * Q.mk 1 (2 ^ k) (Q.pow2_pos k)) * ε := by
      rw [Q.mul_comm ε, ← Q.mul_assoc]
    rw [h2] at h1
    have h3 : (Q.abs q * Q.mk 1 (2 ^ k) (Q.pow2_pos k)) * ε < 1 * ε :=
      Q.mul_lt_mul_of_pos_right hk hε
    rw [Q.one_mul] at h3
    exact Q.lt_of_le_of_lt h1 h3

def mulQ (q : Q) : Real → Real :=
  Quotient.lift (fun a => Quotient.mk RealSetoid (mulQRaw q a))
    (fun a b hab => Quotient.sound fun ε hε => by
      have hq_nonneg : 0 ≤ Q.abs q := Q.abs_nonneg q
      obtain ⟨k, hk⟩ := Q.exists_mul_inv_pow2_lt hq_nonneg (show (0 : Q) < 1 by
        show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold Q.ltRaw; dsimp; omega)
      have hδ : 0 < ε * Q.mk 1 (2 ^ k) (Q.pow2_pos k) :=
        Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ k, Q.pow2_pos k⟩; unfold Q.ltRaw; dsimp; omega)
      obtain ⟨N, hN⟩ := hab _ hδ
      refine ⟨N, fun n hn => ?_⟩
      show Q.abs (q * a.seq n - q * b.seq n) < ε
      rw [← Q.mul_sub, Q.abs_mul]
      have h1 := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (hN n hn)) hq_nonneg
      have h2 : Q.abs q * (ε * Q.mk 1 (2 ^ k) (Q.pow2_pos k))
          = (Q.abs q * Q.mk 1 (2 ^ k) (Q.pow2_pos k)) * ε := by
        rw [Q.mul_comm ε, ← Q.mul_assoc]
      rw [h2] at h1
      have h3 : (Q.abs q * Q.mk 1 (2 ^ k) (Q.pow2_pos k)) * ε < 1 * ε :=
        Q.mul_lt_mul_of_pos_right hk hε
      rw [Q.one_mul] at h3
      exact Q.lt_of_le_of_lt h1 h3)

instance : Add Real := ⟨add⟩

private def sumAbsUpTo (f : Nat → Q) : Nat → Q
  | 0 => Q.abs (f 0)
  | k + 1 => sumAbsUpTo f k + Q.abs (f (k + 1))

private theorem sumAbsUpTo_nonneg (f : Nat → Q) : ∀ k, 0 ≤ sumAbsUpTo f k
  | 0 => Q.abs_nonneg _
  | k + 1 => by
    have := Q.add_le_add (sumAbsUpTo_nonneg f k) (Q.abs_nonneg (f (k + 1)))
    rwa [Q.add_zero] at this

private theorem sumAbsUpTo_ge (f : Nat → Q) : ∀ k i, i ≤ k → Q.abs (f i) ≤ sumAbsUpTo f k
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; exact Q.le_refl _
  | k + 1, i, hi => by
    by_cases hik : i ≤ k
    · have h1 := sumAbsUpTo_ge f k i hik
      have h2 := Q.add_le_add h1 (Q.abs_nonneg (f (k + 1)))
      rwa [Q.add_zero] at h2
    · have : i = k + 1 := by omega
      subst this
      have h2 := Q.add_le_add (sumAbsUpTo_nonneg f k) (Q.le_refl (Q.abs (f (k + 1))))
      rwa [Q.zero_add] at h2

theorem cauchy_bounded (a : RealCauchy) : ∃ B : Q, 0 ≤ B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  have h1 : (0 : Q) < 1 := by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold Q.ltRaw; dsimp; omega
  obtain ⟨N, hN⟩ := a.cauchy 1 h1
  refine ⟨sumAbsUpTo a.seq N + 1, ?_, fun n => ?_⟩
  · have := Q.add_le_add (sumAbsUpTo_nonneg a.seq N) (Q.le_of_lt h1)
    rwa [Q.add_zero] at this
  · by_cases hn : n ≤ N
    · have := Q.add_le_add (sumAbsUpTo_ge a.seq N n hn) (Q.le_of_lt h1)
      rwa [Q.add_zero] at this
    · have hNn : N ≤ n := by omega
      have hdiff := Q.le_of_lt (hN n N hNn (Nat.le_refl N))
      have heq : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq N), Q.add_neg_cancel, Q.add_zero]
      rw [heq]
      have htri := Q.abs_add_le (a.seq n - a.seq N) (a.seq N)
      have hcomb := Q.add_le_add hdiff (sumAbsUpTo_ge a.seq N N (Nat.le_refl N))
      rw [Q.add_comm 1 (sumAbsUpTo a.seq N)] at hcomb
      exact Q.le_trans htri hcomb

end Real

/-! ## Section 3: Dyadic Step Functions on [0, 1) -/

def sumN : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumN_zero (n : Nat) : sumN n (fun _ => (0 : Q)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih, Q.add_zero]

theorem sumN_add (n : Nat) (f g : Nat → Q) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp only [sumN, Q.add_zero]
  | succ n ih =>
    simp only [sumN, ih]
    rw [Q.add_assoc (sumN n f), ← Q.add_assoc (sumN n g), Q.add_comm (sumN n g) (f n),
        Q.add_assoc (f n), ← Q.add_assoc (sumN n f)]

theorem sumN_neg (n : Nat) (f : Nat → Q) :
    sumN n (fun i => -(f i)) = -(sumN n f) := by
  induction n with
  | zero =>
    simp only [sumN]
    exact Quotient.sound (by show QRaw.equiv ⟨0, 1, by omega⟩ (Q.negRaw ⟨0, 1, by omega⟩); unfold QRaw.equiv Q.negRaw; decide)
  | succ n ih => simp only [sumN, ih, Q.neg_add]

theorem sumN_sub (n : Nat) (f g : Nat → Q) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  simp only [Q.sub_eq_add_neg, sumN_add, sumN_neg]

theorem sumN_mul_left (n : Nat) (c : Q) (f : Nat → Q) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp only [sumN, Q.mul_zero]
  | succ n ih => simp only [sumN, ih, Q.left_distrib]

theorem sumN_mul_right (n : Nat) (f : Nat → Q) (c : Q) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp only [sumN, Q.zero_mul]
  | succ n ih => simp only [sumN, ih, Q.right_distrib]

theorem sumN_const (n : Nat) (c : Q) :
    sumN n (fun _ => c) = Q.ofNat n * c := by
  induction n with
  | zero => simp only [sumN]; exact (Q.zero_mul c).symm
  | succ n ih =>
    simp only [sumN, ih]
    have h1 : Q.ofNat (n + 1) = Q.ofNat n + 1 :=
      Quotient.sound (by
        show QRaw.equiv ⟨(n + 1 : Nat), 1, by omega⟩ (Q.addRaw ⟨(n : Nat), 1, by omega⟩ ⟨1, 1, by omega⟩)
        unfold QRaw.equiv Q.addRaw; dsimp; omega)
    rw [h1, Q.right_distrib, Q.one_mul]

theorem sumN_le {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih =>
    simp only [sumN]
    exact Q.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumN_nonneg {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN n f := by
  rw [← sumN_zero n]
  exact sumN_le h

theorem abs_sumN_le (n : Nat) (f : Nat → Q) :
    Q.abs (sumN n f) ≤ sumN n (fun i => Q.abs (f i)) := by
  induction n with
  | zero => simp only [sumN, Q.abs_zero]; exact Q.le_refl 0
  | succ n ih =>
    simp only [sumN]
    exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add ih (Q.le_refl _))

theorem sumN_append (a b : Nat) (f : Nat → Q) :
    sumN (a + b) f = sumN a f + sumN b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumN, Q.add_zero]
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, sumN, ih, sumN, Q.add_assoc]

theorem sumN_double (n : Nat) (f : Nat → Q) :
    sumN (2 * n) (fun i => f (i / 2)) = Q.ofNat 2 * sumN n f := by
  induction n with
  | zero => simp only [sumN, Q.mul_zero]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, sumN, sumN, ih]
    have d1 : (2 * n) / 2 = n := by omega
    have d2 : (2 * n + 1) / 2 = n := by omega
    rw [d1, d2, sumN, Q.left_distrib, Q.add_assoc]
    congr 1
    have htwo : Q.ofNat 2 = 1 + 1 :=
      Quotient.sound (by show QRaw.equiv ⟨2, 1, by omega⟩ (Q.addRaw ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩); unfold QRaw.equiv Q.addRaw; rfl)
    rw [htwo, Q.right_distrib, Q.one_mul]

theorem sumN_refine (n k : Nat) (f : Nat → Q) :
    sumN (n * 2 ^ k) (fun i => f (i / 2 ^ k)) = Q.ofNat (2 ^ k) * sumN n f := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.div_one]
    exact (Q.one_mul _).symm
  | succ k ih =>
    have hmul : n * 2 ^ (k + 1) = 2 * (n * 2 ^ k) := by rw [Nat.pow_succ]; grind
    rw [hmul]
    have hdiv : ∀ i, i / 2 ^ (k + 1) = (i / 2) / 2 ^ k := by
      intro i; rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [sumN_congr (fun i _ => by rw [hdiv i])]
    rw [sumN_double (n * 2 ^ k) (fun j => f (j / 2 ^ k)), ih, ← Q.mul_assoc]
    congr 1
    exact Quotient.sound (by
      show QRaw.equiv (Q.mulRaw ⟨2, 1, by omega⟩ ⟨(2 ^ k : Nat), 1, by omega⟩) ⟨(2 ^ (k + 1) : Nat), 1, by omega⟩
      unfold QRaw.equiv Q.mulRaw; dsimp
      rw [Int.pow_succ]; grind)

theorem Q_ofNat_mul_inv (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Q.ofNat a * Q.mk 1 (b * a) (Nat.mul_pos hb ha) = Q.mk 1 b hb := by
  apply Quotient.sound
  show QRaw.equiv (Q.mulRaw ⟨(a : Int), 1, by omega⟩ ⟨1, b * a, Nat.mul_pos hb ha⟩) ⟨1, b, hb⟩
  unfold QRaw.equiv Q.mulRaw; dsimp; grind

/-- A dyadic step function on [0, 1) at resolution 2^(level + 2). -/
structure DStep where
  level : Nat
  val   : Nat → Q

namespace DStep

def size (s : DStep) : Nat := 2 ^ (s.level + 2)

theorem size_pos (s : DStep) : 0 < s.size := Q.pow2_pos _

def integral (s : DStep) : Q :=
  sumN s.size s.val * Q.mk 1 s.size s.size_pos

def l1norm (s : DStep) : Q :=
  sumN s.size (fun i => Q.abs (s.val i)) * Q.mk 1 s.size s.size_pos

def refine (k : Nat) (s : DStep) : DStep :=
  ⟨s.level + k, fun i => s.val (i / 2 ^ k)⟩

theorem integral_refine (k : Nat) (s : DStep) : (s.refine k).integral = s.integral := by
  unfold integral refine size
  have hpow : 2 ^ (s.level + k + 2) = 2 ^ (s.level + 2) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : sumN (2 ^ (s.level + k + 2)) (fun i => s.val (i / 2 ^ k))
      = Q.ofNat (2 ^ k) * sumN (2 ^ (s.level + 2)) s.val := by
    rw [hpow]; exact sumN_refine _ _ _
  rw [h1, Q.mul_comm (Q.ofNat (2 ^ k)), Q.mul_assoc]
  congr 1
  have hmk : Q.mk 1 (2 ^ (s.level + k + 2)) (Q.pow2_pos _)
      = Q.mk 1 (2 ^ (s.level + 2) * 2 ^ k) (Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)) := by
    apply Quotient.sound
    show QRaw.equiv ⟨1, 2 ^ (s.level + k + 2), Q.pow2_pos _⟩ ⟨1, 2 ^ (s.level + 2) * 2 ^ k, Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)⟩
    unfold QRaw.equiv; dsimp; rw [← Int.pow_add]; congr 2; omega
  rw [hmk]
  exact Q_ofNat_mul_inv (2 ^ k) (2 ^ (s.level + 2)) (Q.pow2_pos _) (Q.pow2_pos _)

theorem l1norm_refine (k : Nat) (s : DStep) : (s.refine k).l1norm = s.l1norm := by
  unfold l1norm refine size
  have hpow : 2 ^ (s.level + k + 2) = 2 ^ (s.level + 2) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : sumN (2 ^ (s.level + k + 2)) (fun i => Q.abs (s.val (i / 2 ^ k)))
      = Q.ofNat (2 ^ k) * sumN (2 ^ (s.level + 2)) (fun i => Q.abs (s.val i)) := by
    rw [hpow]; exact sumN_refine _ _ (fun j => Q.abs (s.val j))
  rw [h1, Q.mul_comm (Q.ofNat (2 ^ k)), Q.mul_assoc]
  congr 1
  have hmk : Q.mk 1 (2 ^ (s.level + k + 2)) (Q.pow2_pos _)
      = Q.mk 1 (2 ^ (s.level + 2) * 2 ^ k) (Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)) := by
    apply Quotient.sound
    show QRaw.equiv ⟨1, 2 ^ (s.level + k + 2), Q.pow2_pos _⟩ ⟨1, 2 ^ (s.level + 2) * 2 ^ k, Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)⟩
    unfold QRaw.equiv; dsimp; rw [← Int.pow_add]; congr 2; omega
  rw [hmk]
  exact Q_ofNat_mul_inv (2 ^ k) (2 ^ (s.level + 2)) (Q.pow2_pos _) (Q.pow2_pos _)

def zero : DStep := ⟨0, fun _ => 0⟩

def add (a b : DStep) : DStep :=
  let m := Nat.max a.level b.level
  ⟨m, fun i => a.val (i / 2 ^ (m - a.level)) + b.val (i / 2 ^ (m - b.level))⟩

def neg (a : DStep) : DStep := ⟨a.level, fun i => -(a.val i)⟩

def sub (a b : DStep) : DStep := a.add b.neg

def smul (c : Q) (a : DStep) : DStep := ⟨a.level, fun i => c * a.val i⟩

def posPart (a : DStep) : DStep := ⟨a.level, fun i => Q.posPart (a.val i)⟩

theorem l1norm_nonneg (a : DStep) : 0 ≤ a.l1norm := by
  unfold l1norm
  have h1 : 0 ≤ sumN a.size (fun i => Q.abs (a.val i)) :=
    sumN_nonneg fun i _ => Q.abs_nonneg _
  have h2 : (0 : Q) ≤ Q.mk 1 a.size a.size_pos := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, a.size, a.size_pos⟩; unfold Q.leRaw; dsimp; omega
  have := Q.mul_le_mul_of_nonneg_right h1 h2
  rwa [Q.zero_mul] at this

theorem l1norm_zero : zero.l1norm = 0 := by
  unfold l1norm zero size
  rw [sumN_congr (fun _ _ => Q.abs_zero), sumN_zero, Q.zero_mul]

theorem l1norm_neg (a : DStep) : a.neg.l1norm = a.l1norm := by
  unfold l1norm neg size
  rw [sumN_congr (fun _ _ => Q.abs_neg _)]

theorem l1norm_smul (c : Q) (a : DStep) : (a.smul c).l1norm = Q.abs c * a.l1norm := by
  unfold l1norm smul size
  rw [sumN_congr (fun _ _ => Q.abs_mul _ _), sumN_mul_left, Q.mul_assoc]

theorem l1norm_add_le (a b : DStep) : (a.add b).l1norm ≤ a.l1norm + b.l1norm := by
  let m := Nat.max a.level b.level
  have hma : a.level ≤ m := Nat.le_max_left _ _
  have hmb : b.level ≤ m := Nat.le_max_right _ _
  have ha : a.l1norm = (a.refine (m - a.level)).l1norm := (l1norm_refine _ a).symm
  have hb : b.l1norm = (b.refine (m - b.level)).l1norm := (l1norm_refine _ b).symm
  rw [ha, hb]
  unfold add l1norm size refine
  have hm1 : a.level + (m - a.level) = m := by omega
  have hm2 : b.level + (m - b.level) = m := by omega
  dsimp only
  simp only [hm1, hm2]
  rw [← Q.right_distrib]
  have hinv : (0 : Q) ≤ Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega
  apply Q.mul_le_mul_of_nonneg_right _ hinv
  rw [← sumN_add]
  exact sumN_le fun i _ => Q.abs_add_le _ _

theorem l1norm_sub_self (a : DStep) : (a.sub a).l1norm = 0 := by
  unfold sub add neg l1norm size
  dsimp only
  simp only [Nat.max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  rw [sumN_congr (fun i _ => by rw [Q.add_neg_cancel, Q.abs_zero]), sumN_zero, Q.zero_mul]

theorem l1norm_sub_comm (a b : DStep) : (a.sub b).l1norm = (b.sub a).l1norm := by
  unfold sub add neg l1norm size
  dsimp only
  have hmax : Nat.max a.level b.level = Nat.max b.level a.level := Nat.max_comm _ _
  simp only [hmax]
  congr 1
  apply sumN_congr
  intro i _
  rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg, Q.abs_sub_comm]

theorem l1norm_sub_triangle (a b c : DStep) :
    (a.sub c).l1norm ≤ (a.sub b).l1norm + (b.sub c).l1norm := by
  let m := Nat.max a.level (Nat.max b.level c.level)
  have h_sub_ref : ∀ x y : DStep, x.level ≤ m → y.level ≤ m →
      (x.sub y).l1norm = sumN (2 ^ (m + 2)) (fun i => Q.abs (x.val (i / 2 ^ (m - x.level)) - y.val (i / 2 ^ (m - y.level))))
        * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    intro x y hx hy
    have hxy : Nat.max x.level y.level ≤ m := Nat.max_le.mpr ⟨hx, hy⟩
    have hx_le : x.level ≤ Nat.max x.level y.level := Nat.le_max_left _ _
    have hy_le : y.level ≤ Nat.max x.level y.level := Nat.le_max_right _ _
    rw [← l1norm_refine (m - Nat.max x.level y.level) (x.sub y)]
    unfold sub add neg l1norm size refine
    dsimp only
    have hm : Nat.max x.level y.level + (m - Nat.max x.level y.level) = m := by omega
    simp only [hm]
    congr 1
    apply sumN_congr
    intro i _
    have hd1 : (i / 2 ^ (m - Nat.max x.level y.level)) / 2 ^ (Nat.max x.level y.level - x.level)
        = i / 2 ^ (m - x.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have hd2 : (i / 2 ^ (m - Nat.max x.level y.level)) / 2 ^ (Nat.max x.level y.level - y.level)
        = i / 2 ^ (m - y.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [hd1, hd2, ← Q.sub_eq_add_neg]
  have ha : a.level ≤ m := Nat.le_max_left _ _
  have hb : b.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hc : c.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [h_sub_ref a c ha hc, h_sub_ref a b ha hb, h_sub_ref b c hb hc, ← Q.right_distrib]
  have hinv : (0 : Q) ≤ Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega
  apply Q.mul_le_mul_of_nonneg_right _ hinv
  rw [← sumN_add]
  apply sumN_le
  intro i _
  have heq : a.val (i / 2 ^ (m - a.level)) - c.val (i / 2 ^ (m - c.level))
      = (a.val (i / 2 ^ (m - a.level)) - b.val (i / 2 ^ (m - b.level)))
        + (b.val (i / 2 ^ (m - b.level)) - c.val (i / 2 ^ (m - c.level))) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.val _), Q.add_comm (-b.val _), Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  exact Q.abs_add_le _ _

theorem l1norm_sub_zero (a : DStep) : (a.sub zero).l1norm = a.l1norm := by
  unfold sub add neg zero l1norm size
  dsimp only
  simp only [Nat.max_zero, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  congr 1; apply sumN_congr; intro i _
  have hneg0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
  rw [hneg0, Q.add_zero]

theorem abs_l1norm_sub_le (a b : DStep) : Q.abs (a.l1norm - b.l1norm) ≤ (a.sub b).l1norm := by
  have h1 : a.l1norm ≤ (a.sub b).l1norm + b.l1norm := by
    have htri := l1norm_sub_triangle a b zero
    rwa [l1norm_sub_zero, l1norm_sub_zero] at htri
  have h2 : b.l1norm ≤ (a.sub b).l1norm + a.l1norm := by
    rw [l1norm_sub_comm]
    have htri := l1norm_sub_triangle b a zero
    rwa [l1norm_sub_zero, l1norm_sub_zero] at htri
  rcases Q.le_total b.l1norm a.l1norm with hba | hab
  · have hnn : 0 ≤ a.l1norm - b.l1norm := by
      have := Q.add_le_add hba (Q.le_refl (-b.l1norm))
      rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this
    rw [Q.abs_eq_self_of_nonneg hnn]
    have := Q.add_le_add h1 (Q.le_refl (-b.l1norm))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at this
    exact this
  · have hnn : 0 ≤ b.l1norm - a.l1norm := by
      have := Q.add_le_add hab (Q.le_refl (-a.l1norm))
      rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this
    rw [Q.abs_sub_comm, Q.abs_eq_self_of_nonneg hnn]
    have := Q.add_le_add h2 (Q.le_refl (-a.l1norm))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at this
    exact this

theorem l1norm_posPart_sub_le (a b : DStep) :
    (a.posPart.sub b.posPart).l1norm ≤ (a.sub b).l1norm := by
  unfold sub add neg posPart l1norm size
  dsimp only
  have hinv : (0 : Q) ≤ Q.mk 1 (2 ^ (Nat.max a.level b.level + 2)) (Q.pow2_pos _) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, _, Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega
  apply Q.mul_le_mul_of_nonneg_right _ hinv
  apply sumN_le
  intro i _
  rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg]
  exact Q.abs_posPart_sub_le _ _

theorem abs_integral_le_l1norm (a : DStep) : Q.abs a.integral ≤ a.l1norm := by
  unfold integral l1norm
  rw [Q.abs_mul]
  have hinv_nn : (0 : Q) ≤ Q.mk 1 a.size a.size_pos := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, a.size, a.size_pos⟩; unfold Q.leRaw; dsimp; omega
  rw [Q.abs_eq_self_of_nonneg hinv_nn]
  exact Q.mul_le_mul_of_nonneg_right (abs_sumN_le _ _) hinv_nn

end DStep

/-! ## Section 4: The Classical Function Space L_1[0, 1] -/

structure L1Cauchy where
  seq : Nat → DStep
  cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    ((seq m).sub (seq n)).l1norm < ε

def L1Equiv (a b : L1Cauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ((a.seq n).sub (b.seq n)).l1norm < ε

theorem L1Equiv.refl (a : L1Cauchy) : L1Equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [DStep.l1norm_sub_self]; exact hε⟩

theorem L1Equiv.symm {a b : L1Cauchy} (h : L1Equiv a b) : L1Equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [DStep.l1norm_sub_comm]; exact hN n hn⟩

theorem L1Equiv.trans {a b c : L1Cauchy} (hab : L1Equiv a b) (hbc : L1Equiv b c) :
    L1Equiv a c := fun ε hε => by
  have h2 := Q.half_pos hε
  obtain ⟨N₁, hN₁⟩ := hab _ h2
  obtain ⟨N₂, hN₂⟩ := hbc _ h2
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  calc ((a.seq n).sub (c.seq n)).l1norm
      ≤ ((a.seq n).sub (b.seq n)).l1norm + ((b.seq n).sub (c.seq n)).l1norm := DStep.l1norm_sub_triangle _ _ _
    _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add h1 h2'
    _ = ε := Q.half_add_half ε

instance L1Setoid : Setoid L1Cauchy where
  r := L1Equiv
  iseqv := ⟨L1Equiv.refl, L1Equiv.symm, L1Equiv.trans⟩

abbrev L1 : Type := Quotient L1Setoid

namespace L1

def ofStep (s : DStep) : L1 :=
  Quotient.mk L1Setoid ⟨fun _ => s, fun ε hε => ⟨0, fun _ _ _ _ => by rw [DStep.l1norm_sub_self]; exact hε⟩⟩

def zero : L1 := ofStep DStep.zero

instance : Zero L1 := ⟨zero⟩

/-- Norm of an L1Cauchy representative as a RealCauchy sequence. -/
def normRaw (a : L1Cauchy) : RealCauchy where
  seq n := (a.seq n).l1norm
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    exact ⟨N, fun m n hm hn => Q.lt_of_le_of_lt (DStep.abs_l1norm_sub_le _ _) (hN m n hm hn)⟩

def norm : L1 → Real :=
  Quotient.lift (fun a => Quotient.mk RealSetoid (normRaw a))
    (fun a b hab => Quotient.sound fun ε hε => by
      obtain ⟨N, hN⟩ := hab ε hε
      exact ⟨N, fun n hn => Q.lt_of_le_of_lt (DStep.abs_l1norm_sub_le _ _) (hN n hn)⟩)

theorem norm_ofStep (s : DStep) : norm (ofStep s) = Real.ofQ s.l1norm := rfl

private theorem dstep_add_sub_add_le (a₁ b₁ a₂ b₂ : DStep) :
    ((a₁.add b₁).sub (a₂.add b₂)).l1norm ≤ (a₁.sub a₂).l1norm + (b₁.sub b₂).l1norm := by
  let m := Nat.max (Nat.max a₁.level b₁.level) (Nat.max a₂.level b₂.level)
  have h_sub_ref : ∀ x y : DStep, x.level ≤ m → y.level ≤ m →
      (x.sub y).l1norm = sumN (2 ^ (m + 2)) (fun i => Q.abs (x.val (i / 2 ^ (m - x.level)) - y.val (i / 2 ^ (m - y.level))))
        * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    intro x y hx hy
    have hxy : Nat.max x.level y.level ≤ m := Nat.max_le.mpr ⟨hx, hy⟩
    have hx_le : x.level ≤ Nat.max x.level y.level := Nat.le_max_left _ _
    have hy_le : y.level ≤ Nat.max x.level y.level := Nat.le_max_right _ _
    rw [← DStep.l1norm_refine (m - Nat.max x.level y.level) (x.sub y)]
    unfold DStep.sub DStep.add DStep.neg DStep.l1norm DStep.size DStep.refine
    dsimp only
    have hm : Nat.max x.level y.level + (m - Nat.max x.level y.level) = m := by omega
    simp only [hm]
    congr 1; apply sumN_congr; intro i _
    have hd1 : (i / 2 ^ (m - Nat.max x.level y.level)) / 2 ^ (Nat.max x.level y.level - x.level) = i / 2 ^ (m - x.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have hd2 : (i / 2 ^ (m - Nat.max x.level y.level)) / 2 ^ (Nat.max x.level y.level - y.level) = i / 2 ^ (m - y.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [hd1, hd2, ← Q.sub_eq_add_neg]
  have ha1 : a₁.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hb1 : b₁.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have ha2 : a₂.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hb2 : b₂.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  rw [h_sub_ref a₁ a₂ ha1 ha2, h_sub_ref b₁ b₂ hb1 hb2, ← Q.right_distrib]
  have hLHS : ((a₁.add b₁).sub (a₂.add b₂)).l1norm
      = sumN (2 ^ (m + 2)) (fun i => Q.abs ((a₁.val (i / 2 ^ (m - a₁.level)) + b₁.val (i / 2 ^ (m - b₁.level)))
          - (a₂.val (i / 2 ^ (m - a₂.level)) + b₂.val (i / 2 ^ (m - b₂.level)))))
        * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    unfold DStep.sub DStep.add DStep.neg DStep.l1norm DStep.size
    dsimp only
    have hm_eq : Nat.max (Nat.max a₁.level b₁.level) (Nat.max a₂.level b₂.level) = m := rfl
    simp only [hm_eq]
    congr 1; apply sumN_congr; intro i _
    have h1 : a₁.level ≤ Nat.max a₁.level b₁.level := Nat.le_max_left _ _
    have h2 : b₁.level ≤ Nat.max a₁.level b₁.level := Nat.le_max_right _ _
    have h3 : a₂.level ≤ Nat.max a₂.level b₂.level := Nat.le_max_left _ _
    have h4 : b₂.level ≤ Nat.max a₂.level b₂.level := Nat.le_max_right _ _
    have hL1 : Nat.max a₁.level b₁.level ≤ m := Nat.le_max_left _ _
    have hL2 : Nat.max a₂.level b₂.level ≤ m := Nat.le_max_right _ _
    have d1 : (i / 2 ^ (m - Nat.max a₁.level b₁.level)) / 2 ^ (Nat.max a₁.level b₁.level - a₁.level) = i / 2 ^ (m - a₁.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d2 : (i / 2 ^ (m - Nat.max a₁.level b₁.level)) / 2 ^ (Nat.max a₁.level b₁.level - b₁.level) = i / 2 ^ (m - b₁.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d3 : (i / 2 ^ (m - Nat.max a₂.level b₂.level)) / 2 ^ (Nat.max a₂.level b₂.level - a₂.level) = i / 2 ^ (m - a₂.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d4 : (i / 2 ^ (m - Nat.max a₂.level b₂.level)) / 2 ^ (Nat.max a₂.level b₂.level - b₂.level) = i / 2 ^ (m - b₂.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [d1, d2, d3, d4, ← Q.sub_eq_add_neg]
  rw [hLHS]
  have hinv : (0 : Q) ≤ Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega
  apply Q.mul_le_mul_of_nonneg_right _ hinv
  rw [← sumN_add]
  apply sumN_le; intro i _
  have heq : (a₁.val (i / 2 ^ (m - a₁.level)) + b₁.val (i / 2 ^ (m - b₁.level)))
      - (a₂.val (i / 2 ^ (m - a₂.level)) + b₂.val (i / 2 ^ (m - b₂.level)))
      = (a₁.val (i / 2 ^ (m - a₁.level)) - a₂.val (i / 2 ^ (m - a₂.level)))
        + (b₁.val (i / 2 ^ (m - b₁.level)) - b₂.val (i / 2 ^ (m - b₂.level))) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc (a₁.val _), ← Q.add_assoc (b₁.val _), Q.add_comm (b₁.val _) (-a₂.val _),
        Q.add_assoc (-a₂.val _), ← Q.add_assoc (a₁.val _)]
  rw [heq]
  exact Q.abs_add_le _ _

def addRaw (a b : L1Cauchy) : L1Cauchy where
  seq n := (a.seq n).add (b.seq n)
  cauchy ε hε := by
    have h2 := Q.half_pos hε
    obtain ⟨N₁, hN₁⟩ := a.cauchy _ h2
    obtain ⟨N₂, hN₂⟩ := b.cauchy _ h2
    refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
    have h1 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    calc (((a.seq m).add (b.seq m)).sub ((a.seq n).add (b.seq n))).l1norm
        ≤ ((a.seq m).sub (a.seq n)).l1norm + ((b.seq m).sub (b.seq n)).l1norm := dstep_add_sub_add_le _ _ _ _
      _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add h1 h2'
      _ = ε := Q.half_add_half ε

def add : L1 → L1 → L1 :=
  Quotient.lift₂ (fun a b => Quotient.mk L1Setoid (addRaw a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound fun ε hε => by
      have h2 := Q.half_pos hε
      obtain ⟨N₁, hN₁⟩ := ha _ h2
      obtain ⟨N₂, hN₂⟩ := hb _ h2
      refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
      have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2' := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
      calc (((a₁.seq n).add (b₁.seq n)).sub ((a₂.seq n).add (b₂.seq n))).l1norm
          ≤ ((a₁.seq n).sub (a₂.seq n)).l1norm + ((b₁.seq n).sub (b₂.seq n)).l1norm := dstep_add_sub_add_le _ _ _ _
        _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add h1 h2'
        _ = ε := Q.half_add_half ε)

private theorem dstep_neg_sub_neg (a b : DStep) :
    (a.neg.sub b.neg).l1norm = (a.sub b).l1norm := by
  unfold DStep.sub DStep.add DStep.neg DStep.l1norm DStep.size
  dsimp only
  congr 1; apply sumN_congr; intro i _
  rw [← Q.neg_add, Q.abs_neg]

def negRaw (a : L1Cauchy) : L1Cauchy where
  seq n := (a.seq n).neg
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    exact ⟨N, fun m n hm hn => by rw [dstep_neg_sub_neg]; exact hN m n hm hn⟩

def neg : L1 → L1 :=
  Quotient.lift (fun a => Quotient.mk L1Setoid (negRaw a))
    (fun a b hab => Quotient.sound fun ε hε => by
      obtain ⟨N, hN⟩ := hab ε hε
      exact ⟨N, fun n hn => by show ((a.seq n).neg.sub (b.seq n).neg).l1norm < ε; rw [dstep_neg_sub_neg]; exact hN n hn⟩)

def sub (x y : L1) : L1 := add x (neg y)

instance : Add L1 := ⟨add⟩
instance : Neg L1 := ⟨neg⟩
instance : Sub L1 := ⟨sub⟩

private theorem dstep_smul_sub_smul_le (c₁ c₂ : Q) (a₁ a₂ : DStep) :
    ((a₁.smul c₁).sub (a₂.smul c₂)).l1norm ≤ Q.abs c₁ * (a₁.sub a₂).l1norm + Q.abs (c₁ - c₂) * a₂.l1norm := by
  let m := Nat.max a₁.level a₂.level
  have h1 : a₁.level ≤ m := Nat.le_max_left _ _
  have h2 : a₂.level ≤ m := Nat.le_max_right _ _
  have ha2 : a₂.l1norm = (a₂.refine (m - a₂.level)).l1norm := (DStep.l1norm_refine _ a₂).symm
  rw [ha2]
  unfold DStep.sub DStep.add DStep.neg DStep.smul DStep.l1norm DStep.size DStep.refine
  dsimp only
  have hm2 : a₂.level + (m - a₂.level) = m := by omega
  simp only [hm2]
  rw [← Q.mul_assoc, ← Q.mul_assoc, ← Q.right_distrib]
  have hinv : (0 : Q) ≤ Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega
  apply Q.mul_le_mul_of_nonneg_right _ hinv
  rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_add]
  apply sumN_le; intro i _
  have heq : c₁ * a₁.val (i / 2 ^ (m - a₁.level)) + -(c₂ * a₂.val (i / 2 ^ (m - a₂.level)))
      = c₁ * (a₁.val (i / 2 ^ (m - a₁.level)) + -a₂.val (i / 2 ^ (m - a₂.level)))
        + (c₁ - c₂) * a₂.val (i / 2 ^ (m - a₂.level)) := by
    rw [Q.left_distrib, Q.mul_neg, Q.sub_mul, Q.sub_eq_add_neg,
        Q.add_assoc (c₁ * a₁.val _), ← Q.add_assoc (-(c₁ * a₂.val _)),
        Q.add_comm (-(c₁ * a₂.val _)), Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  calc Q.abs (c₁ * (a₁.val _ + -a₂.val _) + (c₁ - c₂) * a₂.val _)
      ≤ Q.abs (c₁ * (a₁.val _ + -a₂.val _)) + Q.abs ((c₁ - c₂) * a₂.val _) := Q.abs_add_le _ _
    _ = Q.abs c₁ * Q.abs (a₁.val _ + -a₂.val _) + Q.abs (c₁ - c₂) * Q.abs (a₂.val _) := by
        rw [Q.abs_mul, Q.abs_mul]

private theorem l1cauchy_norm_bounded (a : L1Cauchy) :
    ∃ B : Q, 0 ≤ B ∧ ∀ n : Nat, (a.seq n).l1norm ≤ B := by
  obtain ⟨B, hB, hle⟩ := Real.cauchy_bounded (normRaw a)
  exact ⟨B, hB, fun n => by
    have hnn := DStep.l1norm_nonneg (a.seq n)
    have := hle n
    unfold normRaw at this; dsimp at this
    rwa [Q.abs_eq_self_of_nonneg hnn] at this⟩

private theorem exists_delta_for_mul (B ε : Q) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ B * δ < ε := by
  obtain ⟨k, hk⟩ := Q.exists_mul_inv_pow2_lt hB hε
  exact ⟨Q.mk 1 (2 ^ k) (Q.pow2_pos k),
    by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ k, Q.pow2_pos k⟩; unfold Q.ltRaw; dsimp; omega, hk⟩

def smulRaw (c : RealCauchy) (a : L1Cauchy) : L1Cauchy where
  seq n := (a.seq n).smul (c.seq n)
  cauchy ε hε := by
    have h2 := Q.half_pos hε
    obtain ⟨Bc, hBc_nn, hBc⟩ := Real.cauchy_bounded c
    obtain ⟨Ba, hBa_nn, hBa⟩ := l1cauchy_norm_bounded a
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_for_mul Bc _ hBc_nn h2
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_for_mul Ba _ hBa_nn h2
    obtain ⟨N₁, hN₁⟩ := a.cauchy δ₁ hδ₁_pos
    obtain ⟨N₂, hN₂⟩ := c.cauchy δ₂ hδ₂_pos
    refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
    have hm1 : N₁ ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N₂ ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have t1 : Q.abs (c.seq m) * ((a.seq m).sub (a.seq n)).l1norm < ε * Q.mk 1 2 (by omega) :=
      calc Q.abs (c.seq m) * ((a.seq m).sub (a.seq n)).l1norm
          ≤ Bc * ((a.seq m).sub (a.seq n)).l1norm := Q.mul_le_mul_of_nonneg_right (hBc m) (DStep.l1norm_nonneg _)
        _ ≤ Bc * δ₁ := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (hN₁ m n hm1 hn1)) hBc_nn
        _ < ε * Q.mk 1 2 (by omega) := hδ₁
    have t2 : Q.abs (c.seq m - c.seq n) * (a.seq n).l1norm < ε * Q.mk 1 2 (by omega) :=
      calc Q.abs (c.seq m - c.seq n) * (a.seq n).l1norm
          ≤ Q.abs (c.seq m - c.seq n) * Ba := Q.mul_le_mul_of_nonneg_left (hBa n) (Q.abs_nonneg _)
        _ ≤ δ₂ * Ba := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt (hN₂ m n hm2 hn2)) hBa_nn
        _ = Ba * δ₂ := Q.mul_comm _ _
        _ < ε * Q.mk 1 2 (by omega) := hδ₂
    calc (((a.seq m).smul (c.seq m)).sub ((a.seq n).smul (c.seq n))).l1norm
        ≤ Q.abs (c.seq m) * ((a.seq m).sub (a.seq n)).l1norm + Q.abs (c.seq m - c.seq n) * (a.seq n).l1norm :=
          dstep_smul_sub_smul_le _ _ _ _
      _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add t1 t2
      _ = ε := Q.half_add_half ε

def smulR : Real → L1 → L1 :=
  Quotient.lift₂ (fun c a => Quotient.mk L1Setoid (smulRaw c a))
    (fun c₁ a₁ c₂ a₂ hc ha => Quotient.sound fun ε hε => by
      have h2 := Q.half_pos hε
      obtain ⟨Bc, hBc_nn, hBc⟩ := Real.cauchy_bounded c₁
      obtain ⟨Ba, hBa_nn, hBa⟩ := l1cauchy_norm_bounded a₂
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_delta_for_mul Bc _ hBc_nn h2
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_delta_for_mul Ba _ hBa_nn h2
      obtain ⟨N₁, hN₁⟩ := ha δ₁ hδ₁_pos
      obtain ⟨N₂, hN₂⟩ := hc δ₂ hδ₂_pos
      refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have t1 : Q.abs (c₁.seq n) * ((a₁.seq n).sub (a₂.seq n)).l1norm < ε * Q.mk 1 2 (by omega) :=
        calc Q.abs (c₁.seq n) * ((a₁.seq n).sub (a₂.seq n)).l1norm
            ≤ Bc * ((a₁.seq n).sub (a₂.seq n)).l1norm := Q.mul_le_mul_of_nonneg_right (hBc n) (DStep.l1norm_nonneg _)
          _ ≤ Bc * δ₁ := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt (hN₁ n hn1)) hBc_nn
          _ < ε * Q.mk 1 2 (by omega) := hδ₁
      have t2 : Q.abs (c₁.seq n - c₂.seq n) * (a₂.seq n).l1norm < ε * Q.mk 1 2 (by omega) :=
        calc Q.abs (c₁.seq n - c₂.seq n) * (a₂.seq n).l1norm
            ≤ Q.abs (c₁.seq n - c₂.seq n) * Ba := Q.mul_le_mul_of_nonneg_left (hBa n) (Q.abs_nonneg _)
          _ ≤ δ₂ * Ba := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt (hN₂ n hn2)) hBa_nn
          _ = Ba * δ₂ := Q.mul_comm _ _
          _ < ε * Q.mk 1 2 (by omega) := hδ₂
      calc (((a₁.seq n).smul (c₁.seq n)).sub ((a₂.seq n).smul (c₂.seq n))).l1norm
          ≤ Q.abs (c₁.seq n) * ((a₁.seq n).sub (a₂.seq n)).l1norm + Q.abs (c₁.seq n - c₂.seq n) * (a₂.seq n).l1norm :=
            dstep_smul_sub_smul_le _ _ _ _
        _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add t1 t2
        _ = ε := Q.half_add_half ε)

def posPartRaw (a : L1Cauchy) : L1Cauchy where
  seq n := (a.seq n).posPart
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    exact ⟨N, fun m n hm hn => Q.lt_of_le_of_lt (DStep.l1norm_posPart_sub_le _ _) (hN m n hm hn)⟩

def posPart : L1 → L1 :=
  Quotient.lift (fun a => Quotient.mk L1Setoid (posPartRaw a))
    (fun a b hab => Quotient.sound fun ε hε => by
      obtain ⟨N, hN⟩ := hab ε hε
      exact ⟨N, fun n hn => Q.lt_of_le_of_lt (DStep.l1norm_posPart_sub_le _ _) (hN n hn)⟩)

/-! Metric and topological predicates on L1 -/

def Tendsto (x : Nat → L1) (y : L1) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (x n - y) ≤ Real.ofQ ε

def IsCauchySeq (x : Nat → L1) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (x m - x n) ≤ Real.ofQ ε

def IsClosed (S : L1 → Prop) : Prop :=
  ∀ (x : Nat → L1) (y : L1), (∀ n, S (x n)) → Tendsto x y → S y

/-- The positive cone L_1^+ = {x in L_1 : x >= 0}. -/
def IsNonneg (x : L1) : Prop := posPart x = x

/-- The closed unit ball B(L_1) = {x in L_1 : ||x||_1 <= 1}. -/
def InUnitBall (x : L1) : Prop := norm x ≤ Real.one

/-- The unit sphere S(L_1) = {x in L_1 : ||x||_1 = 1}. -/
def InUnitSphere (x : L1) : Prop := norm x = Real.one

/-- Positive face of the unit sphere: P = {x in S(L_1) : x >= 0} (p. 12 of source). -/
def InPosFaceSphere (x : L1) : Prop := InUnitSphere x ∧ IsNonneg x

/-- Positive face of the unit ball: P_B = {x in B(L_1) : x >= 0} (p. 11 of source). -/
def InPosFaceBall (x : L1) : Prop := InUnitBall x ∧ IsNonneg x

theorem norm_sub_eq_zero_iff {x y : L1} : norm (x - y) = Real.zero ↔ x = y :=
  Quotient.inductionOn₂ x y fun a b => by
    constructor
    · intro h
      have heq : RealEquiv (normRaw (addRaw a (negRaw b))) ⟨fun _ => 0, _⟩ := Quotient.exact h
      apply Quotient.sound
      intro ε hε
      obtain ⟨N, hN⟩ := heq ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      show ((a.seq n).sub (b.seq n)).l1norm < ε
      have hsub : ((a.seq n).sub (b.seq n)).l1norm - 0 = ((a.seq n).sub (b.seq n)).l1norm := by
        rw [Q.sub_eq_add_neg]
        have h0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
        rw [h0, Q.add_zero]
      unfold normRaw addRaw negRaw at h1; dsimp at h1
      change Q.abs (((a.seq n).sub (b.seq n)).l1norm - 0) < ε at h1
      rw [hsub, Q.abs_eq_self_of_nonneg (DStep.l1norm_nonneg _)] at h1
      exact h1
    · intro h
      have heq : L1Equiv a b := Quotient.exact h
      apply Quotient.sound
      intro ε hε
      obtain ⟨N, hN⟩ := heq ε hε
      refine ⟨N, fun n hn => ?_⟩
      unfold normRaw addRaw negRaw; dsimp
      change Q.abs (((a.seq n).sub (b.seq n)).l1norm - 0) < ε
      have h0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
      rw [Q.sub_eq_add_neg, h0, Q.add_zero, Q.abs_eq_self_of_nonneg (DStep.l1norm_nonneg _)]
      exact hN n hn

theorem norm_sub_le_of_eq_zero {x y : L1} (h : ∀ ε : Q, 0 < ε → norm (x - y) ≤ Real.ofQ ε) :
    x = y :=
  Quotient.inductionOn₂ x y (fun a b h => by
    apply Quotient.sound
    intro ε hε
    have h2 := Q.half_pos hε
    have h4 := Q.half_pos h2
    obtain ⟨N, hN⟩ := h _ h2 _ h4
    refine ⟨N, fun n hn => ?_⟩
    have hle : ((a.seq n).sub (b.seq n)).l1norm ≤ ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) := hN n hn
    have hlt : ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) < ε * Q.mk 1 2 (by omega) := by
      have hhalf_lt : Q.mk 1 2 (by omega) < 1 := by
        show Q.ltRaw ⟨1, 2, by omega⟩ ⟨1, 1, by omega⟩; unfold Q.ltRaw; dsimp; omega
      have := Q.mul_lt_mul_of_pos_right hhalf_lt h2
      rw [Q.one_mul, Q.mul_comm] at this
      exact this
    have hsum : ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) < ε := by
      have hdiff := Q.sub_pos hlt
      have hlt_step := Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)) hdiff
      have heq : ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)
          + (ε * Q.mk 1 2 (by omega) - ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega))
          = ε := by
        rw [Q.add_assoc (ε * Q.mk 1 2 (by omega)), Q.sub_eq_add_neg,
            Q.add_comm (ε * Q.mk 1 2 (by omega)) (-(ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega))),
            ← Q.add_assoc (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)),
            Q.add_neg_cancel, Q.zero_add, Q.half_add_half]
      rwa [heq] at hlt_step
    exact Q.lt_of_le_of_lt hle hsum) h

theorem norm_sub_comm (x y : L1) : norm (x - y) = norm (y - x) :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    show Q.abs (((a.seq n).sub (b.seq n)).l1norm - ((b.seq n).sub (a.seq n)).l1norm) < ε
    rw [DStep.l1norm_sub_comm, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem norm_sub_triangle (x y z : L1) : norm (x - z) ≤ norm (x - y) + norm (y - z) :=
  Quotient.inductionOn₃ x y z fun a b c ε hε => ⟨0, fun n _ => by
    show ((a.seq n).sub (c.seq n)).l1norm ≤ (((a.seq n).sub (b.seq n)).l1norm + ((b.seq n).sub (c.seq n)).l1norm) + ε
    have h1 := DStep.l1norm_sub_triangle (a.seq n) (b.seq n) (c.seq n)
    have h2 := Q.add_le_add h1 (Q.le_of_lt hε)
    rwa [Q.add_zero] at h2⟩

theorem norm_posPart_sub_le (x y : L1) : norm (posPart x - posPart y) ≤ norm (x - y) :=
  Quotient.inductionOn₂ x y fun a b ε hε => ⟨0, fun n _ => by
    show ((a.seq n).posPart.sub (b.seq n).posPart).l1norm ≤ ((a.seq n).sub (b.seq n)).l1norm + ε
    have h1 := DStep.l1norm_posPart_sub_le (a.seq n) (b.seq n)
    have h2 := Q.add_le_add h1 (Q.le_of_lt hε)
    rwa [Q.add_zero] at h2⟩

theorem norm_le_add_norm_sub (x y : L1) : norm x ≤ norm (x - y) + norm y :=
  Quotient.inductionOn₂ x y fun a b ε hε => ⟨0, fun n _ => by
    show (a.seq n).l1norm ≤ (((a.seq n).sub (b.seq n)).l1norm + (b.seq n).l1norm) + ε
    have h1 := DStep.l1norm_sub_triangle (a.seq n) (b.seq n) DStep.zero
    rw [DStep.l1norm_sub_zero, DStep.l1norm_sub_zero] at h1
    have h2 := Q.add_le_add h1 (Q.le_of_lt hε)
    rwa [Q.add_zero] at h2⟩

theorem Real_add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Quotient.inductionOn₂ a b (fun ra rb =>
    Quotient.inductionOn₂ c d fun rc rd (h1 : Real.leRaw ra rb) (h2 : Real.leRaw rc rd) ε hε => by
      have hhalf := Q.half_pos hε
      obtain ⟨N₁, hN₁⟩ := h1 _ hhalf
      obtain ⟨N₂, hN₂⟩ := h2 _ hhalf
      refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
      have ha := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hb := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
      show ra.seq n + rc.seq n ≤ (rb.seq n + rd.seq n) + ε
      have hsum := Q.add_le_add ha hb
      have eR : (rb.seq n + ε * Q.mk 1 2 (by omega)) + (rd.seq n + ε * Q.mk 1 2 (by omega))
          = (rb.seq n + rd.seq n) + ε := by
        rw [Q.add_assoc (rb.seq n), Q.add_comm (ε * Q.mk 1 2 (by omega)) (rd.seq n + _),
            Q.add_assoc (rd.seq n), Q.half_add_half, ← Q.add_assoc]
      rwa [eR] at hsum) h1 h2

theorem Real_ofQ_add (p q : Q) : Real.ofQ p + Real.ofQ q = Real.ofQ (p + q) :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    show Q.abs ((p + q) - (p + q)) < ε
    rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem Real_le_antisymm {a b : Real} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun ra rb (h1 : Real.leRaw ra rb) (h2 : Real.leRaw rb ra) =>
    Quotient.sound fun ε hε => by
      have hhalf := Q.half_pos hε
      obtain ⟨N₁, hN₁⟩ := h1 _ hhalf
      obtain ⟨N₂, hN₂⟩ := h2 _ hhalf
      refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
      have ha := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hb := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hle1 : ra.seq n - rb.seq n ≤ ε * Q.mk 1 2 (by omega) := by
        have := Q.add_le_add ha (Q.le_refl (-rb.seq n))
        rw [Q.add_comm (rb.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at this
        exact this
      have hle2 : rb.seq n - ra.seq n ≤ ε * Q.mk 1 2 (by omega) := by
        have := Q.add_le_add hb (Q.le_refl (-ra.seq n))
        rw [Q.add_comm (ra.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at this
        exact this
      have hlt_half : ε * Q.mk 1 2 (by omega) < ε := by
        have := Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega)) hhalf
        rwa [Q.half_add_half] at this
      rcases Q.le_total (rb.seq n) (ra.seq n) with hba | hab
      · have hnn : 0 ≤ ra.seq n - rb.seq n := by
          have := Q.add_le_add hba (Q.le_refl (-rb.seq n))
          rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this
        rw [Q.abs_eq_self_of_nonneg hnn]
        exact Q.lt_of_le_of_lt hle1 hlt_half
      · have hnn : 0 ≤ rb.seq n - ra.seq n := by
          have := Q.add_le_add hab (Q.le_refl (-ra.seq n))
          rwa [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this
        rw [Q.abs_sub_comm, Q.abs_eq_self_of_nonneg hnn]
        exact Q.lt_of_le_of_lt hle2 hlt_half) h1 h2

theorem Real_le_of_forall_add_ofQ {a b : Real}
    (h : ∀ ε : Q, 0 < ε → a ≤ b + Real.ofQ ε) : a ≤ b :=
  Quotient.inductionOn₂ a b (fun ra rb h ε hε => by
    have h2 := Q.half_pos hε
    obtain ⟨N, hN⟩ := h _ h2 _ h2
    refine ⟨N, fun n hn => ?_⟩
    have hle : ra.seq n ≤ (rb.seq n + ε * Q.mk 1 2 (by omega)) + ε * Q.mk 1 2 (by omega) := hN n hn
    show ra.seq n ≤ rb.seq n + ε
    have : rb.seq n + ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) = rb.seq n + ε := by
      rw [Q.add_assoc, Q.half_add_half]
    rwa [this] at hle) h

theorem isNonneg_closed : IsClosed IsNonneg := by
  intro x y hx hlim
  apply norm_sub_le_of_eq_zero
  intro ε hε
  have h2 := Q.half_pos hε
  obtain ⟨N, hN⟩ := hlim _ h2
  have hN' := hN N (Nat.le_refl N)
  have h1 : norm (posPart y - y) ≤ norm (posPart y - posPart (x N)) + norm (posPart (x N) - y) :=
    norm_sub_triangle _ _ _
  have h2' : norm (posPart y - posPart (x N)) ≤ norm (x N - y) := by
    rw [norm_sub_comm (x N) y]
    exact norm_posPart_sub_le y (x N)
  have h3 := Real.le_trans h1 (Real_add_le_add h2' (Real.le_refl _))
  rw [hx N] at h3
  have h4 := Real.le_trans h3 (Real_add_le_add hN' hN')
  rwa [Real_ofQ_add, Q.half_add_half] at h4

theorem inUnitBall_closed : IsClosed InUnitBall := by
  intro x y hx hlim
  apply Real_le_of_forall_add_ofQ
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  have h1 : norm y ≤ norm (y - x N) + norm (x N) := norm_le_add_norm_sub y (x N)
  rw [norm_sub_comm] at h1
  have h2 := Real.le_trans h1 (Real_add_le_add (hN N (Nat.le_refl N)) (hx N))
  have hcomm : Real.ofQ ε + Real.one = Real.one + Real.ofQ ε := by
    rw [Real.one, Real_ofQ_add, Q.add_comm, ← Real_ofQ_add]
  rwa [hcomm] at h2

theorem inUnitSphere_closed : IsClosed InUnitSphere := by
  intro x y hx hlim
  apply Real_le_antisymm
  · exact inUnitBall_closed x y (fun n => by unfold InUnitBall; rw [hx n]; exact Real.le_refl _) hlim
  · apply Real_le_of_forall_add_ofQ
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    have h1 : Real.one ≤ norm (x N - y) + norm y := by
      rw [← hx N]; exact norm_le_add_norm_sub (x N) y
    have h2 := Real.le_trans h1 (Real_add_le_add (hN N (Nat.le_refl N)) (Real.le_refl _))
    have hcomm : Real.ofQ ε + norm y = norm y + Real.ofQ ε :=
      Quotient.inductionOn (norm y) fun r => Quotient.sound fun δ hδ => ⟨0, fun n _ => by
        show Q.abs ((ε + r.seq n) - (r.seq n + ε)) < δ
        rw [Q.add_comm ε (r.seq n), Q.sub_self, Q.abs_zero]; exact hδ⟩
    rwa [hcomm] at h2

theorem inPosFaceSphere_closed : IsClosed InPosFaceSphere := fun x y hx hlim =>
  ⟨inUnitSphere_closed x y (fun n => (hx n).1) hlim, isNonneg_closed x y (fun n => (hx n).2) hlim⟩

theorem inPosFaceBall_closed : IsClosed InPosFaceBall := fun x y hx hlim =>
  ⟨inUnitBall_closed x y (fun n => (hx n).1) hlim, isNonneg_closed x y (fun n => (hx n).2) hlim⟩

/-- Every element of L_1 is approximated to within 1/2^k by a dyadic step function. -/
theorem exists_step_approx (x : L1) (ε : Q) (hε : 0 < ε) :
    ∃ s : DStep, norm (x - ofStep s) ≤ Real.ofQ ε :=
  Quotient.inductionOn x fun a => by
    have h2 := Q.half_pos hε
    obtain ⟨N, hN⟩ := a.cauchy _ h2
    refine ⟨a.seq N, fun δ hδ => ⟨N, fun n hn => ?_⟩⟩
    show ((a.seq n).sub (a.seq N)).l1norm ≤ ε + δ
    have hlt := hN n N hn (Nat.le_refl N)
    have h1 : ε * Q.mk 1 2 (by omega) ≤ ε := Q.le_of_lt (by
      have := Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega)) h2
      rwa [Q.half_add_half] at this)
    have h2' := Q.add_le_add (Q.le_trans (Q.le_of_lt hlt) h1) (Q.le_of_lt hδ)
    rwa [Q.add_zero] at h2'

/-- Completeness of L_1[0, 1]: every Cauchy sequence in L_1 converges in L_1. -/
theorem complete (x : Nat → L1) (hx : IsCauchySeq x) : ∃ y : L1, Tendsto x y := by
  have hstep : ∀ k : Nat, ∃ s : DStep, norm (x k - ofStep s) ≤ Real.ofQ (Q.mk 1 (2 ^ (k + 1)) (Q.pow2_pos _)) :=
    fun k => exists_step_approx (x k) _ (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ (k + 1), Q.pow2_pos _⟩; unfold Q.ltRaw; dsimp; omega)
  let s : Nat → DStep := fun k => Classical.choose (hstep k)
  have hs : ∀ k : Nat, norm (x k - ofStep (s k)) ≤ Real.ofQ (Q.mk 1 (2 ^ (k + 1)) (Q.pow2_pos _)) :=
    fun k => Classical.choose_spec (hstep k)
  have hs_cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      ((s m).sub (s n)).l1norm < ε := by
    intro ε hε
    have h2 := Q.half_pos hε
    have h4 := Q.half_pos h2
    have h8 := Q.half_pos h4
    obtain ⟨N₁, hN₁⟩ := hx _ h4
    obtain ⟨N₂, hN₂⟩ := Q.exists_inv_pow2_lt h8
    refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
    have hm1 : N₁ ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N₂ ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hpow_le : ∀ k, N₂ ≤ k → Q.mk 1 (2 ^ (k + 1)) (Q.pow2_pos _) ≤ Q.mk 1 (2 ^ N₂) (Q.pow2_pos _) := by
      intro k hk
      show Q.leRaw ⟨1, 2 ^ (k + 1), Q.pow2_pos _⟩ ⟨1, 2 ^ N₂, Q.pow2_pos _⟩
      unfold Q.leRaw
      show (1 : Int) * ((2 ^ N₂ : Nat) : Int) ≤ (1 : Int) * ((2 ^ (k + 1) : Nat) : Int)
      have hpow : 2 ^ N₂ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Int.ofNat_le.mpr hpow
      omega
    have htri : norm (ofStep (s m) - ofStep (s n)) ≤
        norm (ofStep (s m) - x m) + (norm (x m - x n) + norm (x n - ofStep (s n))) :=
      Real.le_trans (norm_sub_triangle _ (x m) _) (Real_add_le_add (Real.le_refl _) (norm_sub_triangle _ (x n) _))
    rw [norm_sub_comm (ofStep (s m)) (x m)] at htri
    have hbound : norm (ofStep (s m) - ofStep (s n)) ≤
        Real.ofQ (Q.mk 1 (2 ^ N₂) (Q.pow2_pos _))
        + (Real.ofQ (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega))
        + Real.ofQ (Q.mk 1 (2 ^ N₂) (Q.pow2_pos _))) :=
      Real.le_trans htri (Real_add_le_add
        (Real.le_trans (hs m) (Real.ofQ_le_iff.mpr (hpow_le m hm2)))
        (Real_add_le_add (hN₁ m n hm1 hn1) (Real.le_trans (hs n) (Real.ofQ_le_iff.mpr (hpow_le n hn2)))))
    have hnorm_eq : norm (ofStep (s m) - ofStep (s n)) = Real.ofQ ((s m).sub (s n)).l1norm := rfl
    rw [hnorm_eq, Real_ofQ_add, Real_ofQ_add, Real.ofQ_le_iff] at hbound
    have hlt_eps : Q.mk 1 (2 ^ N₂) (Q.pow2_pos _)
        + (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + Q.mk 1 (2 ^ N₂) (Q.pow2_pos _)) < ε := by
      have hlt1 := Q.add_lt_add hN₂ hN₂
      rw [Q.half_add_half] at hlt1
      have hcomm : Q.mk 1 (2 ^ N₂) (Q.pow2_pos _)
          + (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + Q.mk 1 (2 ^ N₂) (Q.pow2_pos _))
          = (Q.mk 1 (2 ^ N₂) (Q.pow2_pos _) + Q.mk 1 (2 ^ N₂) (Q.pow2_pos _))
            + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) := by
        rw [Q.add_comm (ε * _ * _), ← Q.add_assoc]
      rw [hcomm]
      have hlt2 := Q.add_lt_add hlt1 (Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)) h4)
      have h2sum : ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)
          + (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega))
          < ε := by
        rw [Q.half_add_half]
        have hlt_q : ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) < ε * Q.mk 1 2 (by omega) := by
          have := Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)) h4
          rwa [Q.half_add_half] at this
        have := Q.add_lt_add hlt_q (Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega)) h8)
        -- even simpler: 1/4 + 1/4 = 1/2 < 1!
        have h12 : ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) < ε := by
          have hd := Q.sub_pos hlt_q
          have hstep := Q.lt_add_of_pos_right (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega)) hd
          have heq : ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega)
              + (ε * Q.mk 1 2 (by omega) - ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)) = ε := by
            rw [Q.add_comm (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)) (ε * Q.mk 1 2 (by omega)),
                Q.add_assoc (ε * Q.mk 1 2 (by omega)), Q.sub_eq_add_neg,
                Q.add_comm (ε * Q.mk 1 2 (by omega)) (-(ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega))),
                ← Q.add_assoc (ε * Q.mk 1 2 (by omega) * Q.mk 1 2 (by omega)),
                Q.add_neg_cancel, Q.zero_add, Q.half_add_half]
          rwa [heq] at hstep
        exact h12
      exact Q.lt_trans hlt2 h2sum
    exact Q.lt_of_le_of_lt hbound hlt_eps
  let yRaw : L1Cauchy := ⟨s, hs_cauchy⟩
  refine ⟨Quotient.mk L1Setoid yRaw, fun ε hε => ?_⟩
  have h2 := Q.half_pos hε
  obtain ⟨N₁, hN₁⟩ := Q.exists_inv_pow2_lt h2
  obtain ⟨N₂, hN₂⟩ := hs_cauchy _ h2
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have htri : norm (x n - Quotient.mk L1Setoid yRaw) ≤
      norm (x n - ofStep (s n)) + norm (ofStep (s n) - Quotient.mk L1Setoid yRaw) :=
    norm_sub_triangle _ _ _
  have h1 : norm (x n - ofStep (s n)) ≤ Real.ofQ (ε * Q.mk 1 2 (by omega)) := by
    apply Real.le_trans (hs n)
    rw [Real.ofQ_le_iff]
    have hpow : Q.mk 1 (2 ^ (n + 1)) (Q.pow2_pos _) ≤ Q.mk 1 (2 ^ N₁) (Q.pow2_pos _) := by
      show Q.leRaw ⟨1, 2 ^ (n + 1), Q.pow2_pos _⟩ ⟨1, 2 ^ N₁, Q.pow2_pos _⟩
      unfold Q.leRaw
      show (1 : Int) * ((2 ^ N₁ : Nat) : Int) ≤ (1 : Int) * ((2 ^ (n + 1) : Nat) : Int)
      have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : N₁ ≤ n + 1))
      omega
    exact Q.le_trans hpow (Q.le_of_lt hN₁)
  have h2' : norm (ofStep (s n) - Quotient.mk L1Setoid yRaw) ≤ Real.ofQ (ε * Q.mk 1 2 (by omega)) := by
    intro δ hδ
    refine ⟨N₂, fun k hk => ?_⟩
    show ((s n).sub (s k)).l1norm ≤ ε * Q.mk 1 2 (by omega) + δ
    have := Q.add_le_add (Q.le_of_lt (hN₂ n k hn2 hk)) (Q.le_of_lt hδ)
    rwa [Q.add_zero] at this
  have hcomb := Real.le_trans htri (Real_add_le_add h1 h2')
  rwa [Real_ofQ_add, Q.half_add_half] at hcomb

end L1

/-- Standard definition of a bounded linear operator T : L_1 -> L_1. -/
def IsBoundedLinear (T : L1 → L1) : Prop :=
  (∀ x y : L1, T (x + y) = T x + T y) ∧
  (∀ (c : Real) (x : L1), T (L1.smulR c x) = L1.smulR c (T x)) ∧
  (∃ M : Q, 0 ≤ M ∧ ∀ x : L1, L1.norm (T x) ≤ Real.mulQ M (L1.norm x))

/-- Standard definition of a semi-embedding T : L_1 -> L_1 (Lotz-Peck-Porta 1979; Bourgain-Rosenthal 1983). -/
def IsSemiEmbedding (T : L1 → L1) : Prop :=
  IsBoundedLinear T ∧
  Function.Injective T ∧
  L1.IsClosed (fun y => ∃ x : L1, L1.InUnitBall x ∧ T x = y)

/-! ## Section 5: The Explicit Counterexample Operator T : L_1[0, 1] -> L_1[0, 1] -/

namespace Counterexample

theorem Q_mk_congr {n₁ n₂ : Int} {d₁ d₂ : Nat} (hn : n₁ = n₂) (hd : d₁ = d₂)
    (h1 : 0 < d₁) (h2 : 0 < d₂) : Q.mk n₁ d₁ h1 = Q.mk n₂ d₂ h2 := by
  subst hn; subst hd; rfl

/-- Helper: log2 of j for j >= 2. -/
theorem log2_div2_add_one {j : Nat} (hj : 2 ≤ j) : Nat.log2 j = Nat.log2 (j / 2) + 1 := by
  have hj0 : j ≠ 0 := by omega
  have hdj0 : j / 2 ≠ 0 := by omega
  have h1 : 2 ^ Nat.log2 j ≤ j := Nat.log2_self_le hj0
  have h2 : j < 2 ^ (Nat.log2 j + 1) := Nat.lt_log2_self
  have h3 : 2 ^ Nat.log2 (j / 2) ≤ j / 2 := Nat.log2_self_le hdj0
  have h4 : j / 2 < 2 ^ (Nat.log2 (j / 2) + 1) := Nat.lt_log2_self
  have hge : 2 ^ (Nat.log2 (j / 2) + 1) ≤ j := by rw [Nat.pow_succ]; omega
  have hlt : j < 2 ^ (Nat.log2 (j / 2) + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hA : Nat.log2 (j / 2) + 1 < Nat.log2 j + 1 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hge h2)
  have hB : Nat.log2 j < Nat.log2 (j / 2) + 2 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt h1 hlt)
  omega

/-- Truncated dyadic weight w_N on cell j < 2^m of [0, 1/4). -/
def wTrunc (N m j : Nat) : Q :=
  if j < 2 ^ (m - N) then 0
  else Q.mk 1 (2 ^ (m - Nat.log2 j)) (Q.pow2_pos _)

theorem wTrunc_refine1 {N m j : Nat} (hNm : N ≤ m) :
    wTrunc N (m + 1) j = wTrunc N m (j / 2) := by
  unfold wTrunc
  have hpow : 2 ^ (m + 1 - N) = 2 * 2 ^ (m - N) := by
    have : m + 1 - N = (m - N) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hiff : j < 2 ^ (m + 1 - N) ↔ j / 2 < 2 ^ (m - N) := by
    rw [hpow]; omega
  by_cases hlt : j < 2 ^ (m + 1 - N)
  · have hlt' : j / 2 < 2 ^ (m - N) := hiff.mp hlt
    simp only [hlt, hlt', ↓reduceIte]
  · have hlt' : ¬ j / 2 < 2 ^ (m - N) := fun h => hlt (hiff.mpr h)
    simp only [hlt, hlt', ↓reduceIte]
    have hge2 : 2 ≤ j := by
      have hp : 1 ≤ 2 ^ (m - N) := Q.pow2_pos _
      omega
    have hlog := log2_div2_add_one hge2
    apply Q_mk_congr rfl
    congr 1; omega

theorem wTrunc_refine {N m k j : Nat} (hNm : N ≤ m) :
    wTrunc N (m + k) j = wTrunc N m (j / 2 ^ k) := by
  induction k generalizing j with
  | zero => simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, wTrunc_refine1 (by omega : N ≤ m + k), ih]
    rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

theorem wTrunc_nonneg (N m j : Nat) : 0 ≤ wTrunc N m j := by
  unfold wTrunc
  split
  · exact Q.le_refl 0
  · show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, _, Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega

theorem log2_lt_of_lt_pow2 {m j : Nat} (hjpos : 0 < j) (hj : j < 2 ^ m) : Nat.log2 j < m := by
  have h0 : j ≠ 0 := by omega
  have hle : 2 ^ Nat.log2 j ≤ j := Nat.log2_self_le h0
  have hlt : 2 ^ Nat.log2 j < 2 ^ m := Nat.lt_of_le_of_lt hle hj
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt

theorem le_log2_of_pow2_le {k j : Nat} (h : 2 ^ k ≤ j) : k ≤ Nat.log2 j := by
  have hj : j ≠ 0 := by have := Q.pow2_pos k; omega
  have hlt : j < 2 ^ (Nat.log2 j + 1) := Nat.lt_log2_self
  have hpow : 2 ^ k < 2 ^ (Nat.log2 j + 1) := Nat.lt_of_le_of_lt h hlt
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
  omega

theorem wTrunc_le_half {N m j : Nat} (hj : j < 2 ^ m) :
    wTrunc N m j ≤ Q.mk 1 2 (by omega) := by
  unfold wTrunc
  by_cases hlt : j < 2 ^ (m - N)
  · simp only [hlt, ↓reduceIte]
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2, by omega⟩; unfold Q.leRaw; dsimp; omega
  · simp only [hlt, ↓reduceIte]
    have hjpos : 0 < j := by have := Q.pow2_pos (m - N); omega
    show Q.leRaw ⟨1, 2 ^ (m - Nat.log2 j), Q.pow2_pos _⟩ ⟨1, 2, by omega⟩
    unfold Q.leRaw
    show (1 : Int) * (2 : Int) ≤ (1 : Int) * ((2 ^ (m - Nat.log2 j) : Nat) : Int)
    have hlt' : Nat.log2 j < m := log2_lt_of_lt_pow2 hjpos hj
    have hge1 : 1 ≤ m - Nat.log2 j := by omega
    have hpow : 2 ≤ 2 ^ (m - Nat.log2 j) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge1
      simpa using this
    have := Int.ofNat_le.mpr hpow
    omega

theorem wTrunc_ge_inv_pow2 {N m j : Nat} (hNm : N ≤ m) (hge : 2 ^ (m - N) ≤ j) :
    Q.mk 1 (2 ^ N) (Q.pow2_pos N) ≤ wTrunc N m j := by
  unfold wTrunc
  have hnot : ¬ j < 2 ^ (m - N) := by omega
  simp only [hnot, ↓reduceIte]
  show Q.leRaw ⟨1, 2 ^ N, Q.pow2_pos N⟩ ⟨1, 2 ^ (m - Nat.log2 j), Q.pow2_pos _⟩
  unfold Q.leRaw
  show (1 : Int) * ((2 ^ (m - Nat.log2 j) : Nat) : Int) ≤ (1 : Int) * ((2 ^ N : Nat) : Int)
  have hlog : m - N ≤ Nat.log2 j := le_log2_of_pow2_le hge
  have hexp : m - Nat.log2 j ≤ N := by omega
  have hpow : 2 ^ (m - Nat.log2 j) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hexp
  have := Int.ofNat_le.mpr hpow
  omega

theorem wTrunc_eq_on_EN {N₁ N₂ m j : Nat} (hN : N₁ ≤ N₂) (hm : N₂ ≤ m) (hge : 2 ^ (m - N₁) ≤ j) :
    wTrunc N₁ m j = wTrunc N₂ m j := by
  unfold wTrunc
  have h1 : ¬ j < 2 ^ (m - N₁) := by omega
  have hpow : 2 ^ (m - N₂) ≤ 2 ^ (m - N₁) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : ¬ j < 2 ^ (m - N₂) := by omega
  simp only [h1, h2, ↓reduceIte]

theorem wTrunc_diff_le {N₁ N₂ m j : Nat} (hN : N₁ ≤ N₂) (hm : N₂ ≤ m) :
    Q.abs (wTrunc N₂ m j - wTrunc N₁ m j) ≤ Q.mk 1 (2 ^ N₁) (Q.pow2_pos N₁) := by
  by_cases hge : 2 ^ (m - N₁) ≤ j
  · rw [← wTrunc_eq_on_EN hN hm hge, Q.sub_self, Q.abs_zero]
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ N₁, Q.pow2_pos N₁⟩; unfold Q.leRaw; dsimp; omega
  · have hlt : j < 2 ^ (m - N₁) := by omega
    have h1 : wTrunc N₁ m j = 0 := by unfold wTrunc; simp only [hlt, ↓reduceIte]
    rw [h1, Q.sub_eq_add_neg]
    have hneg0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
    rw [hneg0, Q.add_zero, Q.abs_eq_self_of_nonneg (wTrunc_nonneg _ _ _)]
    unfold wTrunc
    by_cases hlt2 : j < 2 ^ (m - N₂)
    · simp only [hlt2, ↓reduceIte]
      show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ N₁, Q.pow2_pos N₁⟩; unfold Q.leRaw; dsimp; omega
    · simp only [hlt2, ↓reduceIte]
      have hjpos : 0 < j := by have := Q.pow2_pos (m - N₂); omega
      show Q.leRaw ⟨1, 2 ^ (m - Nat.log2 j), Q.pow2_pos _⟩ ⟨1, 2 ^ N₁, Q.pow2_pos N₁⟩
      unfold Q.leRaw
      show (1 : Int) * ((2 ^ N₁ : Nat) : Int) ≤ (1 : Int) * ((2 ^ (m - Nat.log2 j) : Nat) : Int)
      have hlog : Nat.log2 j < m - N₁ := log2_lt_of_lt_pow2 hjpos hlt
      have hexp : N₁ ≤ m - Nat.log2 j := by omega
      have hpow : 2 ^ N₁ ≤ 2 ^ (m - Nat.log2 j) := Nat.pow_le_pow_right (by omega) hexp
      have := Int.ofNat_le.mpr hpow
      omega

/-- Integral of (g - h) over [0, 1/4), i.e., int_{1/2}^{3/4} s - int_{3/4}^1 s. -/
def intDiff (s : DStep) : Q :=
  let q := 2 ^ s.level
  sumN q (fun j => s.val (2 * q + j) - s.val (3 * q + j)) * Q.mk 1 s.size s.size_pos

theorem intDiff_refine (k : Nat) (s : DStep) : intDiff (s.refine k) = intDiff s := by
  unfold intDiff DStep.refine DStep.size
  dsimp only
  have hpow : 2 ^ (s.level + k) = 2 ^ s.level * 2 ^ k := Nat.pow_add 2 s.level k
  have hpow2 : 2 ^ (s.level + k + 2) = 2 ^ (s.level + 2) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv2 : ∀ j, (2 * 2 ^ (s.level + k) + j) / 2 ^ k = 2 * 2 ^ s.level + j / 2 ^ k := by
    intro j
    rw [hpow]
    have hmul : 2 * (2 ^ s.level * 2 ^ k) = (2 * 2 ^ s.level) * 2 ^ k := by grind
    rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (Q.pow2_pos k), Nat.add_comm]
  have hdiv3 : ∀ j, (3 * 2 ^ (s.level + k) + j) / 2 ^ k = 3 * 2 ^ s.level + j / 2 ^ k := by
    intro j
    rw [hpow]
    have hmul : 3 * (2 ^ s.level * 2 ^ k) = (3 * 2 ^ s.level) * 2 ^ k := by grind
    rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (Q.pow2_pos k), Nat.add_comm]
  rw [sumN_congr (fun j _ => by rw [hdiv2 j, hdiv3 j])]
  rw [hpow, sumN_refine (2 ^ s.level) k (fun j => s.val (2 * 2 ^ s.level + j) - s.val (3 * 2 ^ s.level + j))]
  rw [Q.mul_comm (Q.ofNat (2 ^ k)), Q.mul_assoc]
  congr 1
  have hmk : Q.mk 1 (2 ^ (s.level + k + 2)) (Q.pow2_pos _)
      = Q.mk 1 (2 ^ (s.level + 2) * 2 ^ k) (Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)) := by
    apply Quotient.sound
    show QRaw.equiv ⟨1, 2 ^ (s.level + k + 2), Q.pow2_pos _⟩ ⟨1, 2 ^ (s.level + 2) * 2 ^ k, Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)⟩
    unfold QRaw.equiv; dsimp; rw [← Int.pow_add]; congr 2; omega
  rw [hmk]
  exact Q_ofNat_mul_inv (2 ^ k) (2 ^ (s.level + 2)) (Q.pow2_pos _) (Q.pow2_pos _)

/-- The truncated operator T_N on dyadic step functions. -/
def T_trunc (N : Nat) (s : DStep) : DStep :=
  let m := Nat.max s.level N
  let rs := s.refine (m - s.level)
  let q := 2 ^ m
  let d := intDiff rs
  ⟨m, fun i =>
    if i < 2 * q then rs.val i + Q.ofNat 3 * d
    else if i < 3 * q then rs.val i + rs.val (i + q)
    else wTrunc N m (i - 3 * q) * (rs.val (i - q) - rs.val i)⟩

/-- Helper: splitting sumN (4 * q) into I_0 (2*q), A (q), and B (q). -/
theorem sumN_split4 (q : Nat) (f : Nat → Q) :
    sumN (4 * q) f = sumN (2 * q) f + sumN q (fun j => f (2 * q + j)) + sumN q (fun j => f (3 * q + j)) := by
  have h1 : 4 * q = (2 * q + q) + q := by omega
  rw [h1, sumN_append (2 * q + q) q f, sumN_append (2 * q) q f]
  congr 1
  apply sumN_congr; intro j _
  have : 2 * q + q + j = 3 * q + j := by omega
  rw [this]

theorem size_eq_4q (s : DStep) : s.size = 4 * 2 ^ s.level := by
  unfold DStep.size
  rw [Nat.pow_succ, Nat.pow_succ]; omega

theorem inv_4q_nonneg (m : Nat) : (0 : Q) ≤ Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
  show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega

/-- Helper: |intDiff s| <= normA + normB. -/
theorem abs_intDiff_le (s : DStep) :
    Q.abs (intDiff s) ≤
      (sumN (2 ^ s.level) (fun j => Q.abs (s.val (2 * 2 ^ s.level + j)))
        + sumN (2 ^ s.level) (fun j => Q.abs (s.val (3 * 2 ^ s.level + j))))
      * Q.mk 1 s.size s.size_pos := by
  unfold intDiff
  dsimp only
  rw [Q.abs_mul]
  have hinv : (0 : Q) ≤ Q.mk 1 s.size s.size_pos := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, s.size, s.size_pos⟩; unfold Q.leRaw; dsimp; omega
  rw [Q.abs_eq_self_of_nonneg hinv]
  apply Q.mul_le_mul_of_nonneg_right _ hinv
  apply Q.le_trans (abs_sumN_le _ _)
  rw [← sumN_add]
  apply sumN_le; intro j _
  rw [Q.sub_eq_add_neg]
  exact Q.le_trans (Q.abs_add_le _ _) (by rw [Q.abs_neg]; exact Q.le_refl _)

/-- Boundedness of T_trunc N: ||T_N(s)||_1 <= 3 ||s||_1. -/
theorem T_trunc_norm_le (N : Nat) (s : DStep) :
    (T_trunc N s).l1norm ≤ Q.ofNat 3 * s.l1norm := by
  let m := Nat.max s.level N
  have hms : s.level ≤ m := Nat.le_max_left _ _
  have hm_eq : s.level + (m - s.level) = m := by omega
  let rs := s.refine (m - s.level)
  have hrs_level : rs.level = m := hm_eq
  have hrs_norm : rs.l1norm = s.l1norm := DStep.l1norm_refine _ s
  rw [← hrs_norm]
  let q := 2 ^ m
  have hinv := inv_4q_nonneg m
  -- Decompose ||T_trunc N s||_1
  have hLHS : (T_trunc N s).l1norm =
      (sumN (2 * q) (fun i => Q.abs (rs.val i + Q.ofNat 3 * intDiff rs))
       + sumN q (fun j => Q.abs (rs.val (2 * q + j) + rs.val (3 * q + j)))
       + sumN q (fun j => Q.abs (wTrunc N m j * (rs.val (2 * q + j) - rs.val (3 * q + j)))))
      * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    unfold T_trunc DStep.l1norm DStep.size
    dsimp only
    congr 1
    have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [h4, sumN_split4 q]
    congr 1
    · congr 1
      · apply sumN_congr; intro i hi
        change Q.abs (if i < 2 * q then rs.val i + Q.ofNat 3 * intDiff rs else _) = _
        simp only [hi, ↓reduceIte]
      · apply sumN_congr; intro j hj
        change Q.abs (if 2 * q + j < 2 * q then _ else if 2 * q + j < 3 * q then rs.val (2 * q + j) + rs.val (2 * q + j + q) else _) = _
        have h1 : ¬ 2 * q + j < 2 * q := by omega
        have h2 : 2 * q + j < 3 * q := by omega
        have h3 : 2 * q + j + q = 3 * q + j := by omega
        simp only [h1, h2, ↓reduceIte, h3]
    · apply sumN_congr; intro j hj
      change Q.abs (if 3 * q + j < 2 * q then _ else if 3 * q + j < 3 * q then _ else wTrunc N m (3 * q + j - 3 * q) * (rs.val (3 * q + j - q) - rs.val (3 * q + j))) = _
      have h1 : ¬ 3 * q + j < 2 * q := by omega
      have h2 : ¬ 3 * q + j < 3 * q := by omega
      have h3 : 3 * q + j - 3 * q = j := by omega
      have h4' : 3 * q + j - q = 2 * q + j := by omega
      simp only [h1, h2, ↓reduceIte, h3, h4']
  -- Decompose ||rs||_1 into S0, SA, SB
  let S0 := sumN (2 * q) (fun i => Q.abs (rs.val i))
  let SA := sumN q (fun j => Q.abs (rs.val (2 * q + j)))
  let SB := sumN q (fun j => Q.abs (rs.val (3 * q + j)))
  have hrs_split : rs.l1norm = (S0 + SA + SB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    unfold DStep.l1norm DStep.size
    have hsz : 2 ^ (rs.level + 2) = 2 ^ (m + 2) := by rw [hrs_level]
    have hmk : Q.mk 1 (2 ^ (rs.level + 2)) rs.size_pos = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
      Q_mk_congr rfl hsz _ _
    rw [hmk]
    congr 1
    have h4 : 2 ^ (rs.level + 2) = 4 * q := by rw [hrs_level, Nat.pow_succ, Nat.pow_succ]; omega
    rw [h4, sumN_split4 q]
  -- Bound the three parts
  have hpart1 : sumN (2 * q) (fun i => Q.abs (rs.val i + Q.ofNat 3 * intDiff rs)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
      ≤ (S0 + Q.mk 3 2 (by omega) * (SA + SB)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    have hsum_le : sumN (2 * q) (fun i => Q.abs (rs.val i + Q.ofNat 3 * intDiff rs))
        ≤ S0 + Q.ofNat (2 * q) * (Q.ofNat 3 * Q.abs (intDiff rs)) := by
      have h1 : sumN (2 * q) (fun i => Q.abs (rs.val i + Q.ofNat 3 * intDiff rs))
          ≤ sumN (2 * q) (fun i => Q.abs (rs.val i) + Q.ofNat 3 * Q.abs (intDiff rs)) := by
        apply sumN_le; intro i _
        apply Q.le_trans (Q.abs_add_le _ _)
        rw [Q.abs_mul]
        have h3abs : Q.abs (Q.ofNat 3) = Q.ofNat 3 := Q.abs_eq_self_of_nonneg (by
          show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega)
        rw [h3abs]; exact Q.le_refl _
      rw [sumN_add, sumN_const] at h1
      exact h1
    have hmul := Q.mul_le_mul_of_nonneg_right hsum_le hinv
    rw [Q.right_distrib] at hmul
    -- Simplify (2*q) * (3 * |intDiff rs|) * (1 / (4*q)) = (3/2) * |intDiff rs|
    have hcoeff : Q.ofNat (2 * q) * (Q.ofNat 3 * Q.abs (intDiff rs)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
        = Q.mk 3 2 (by omega) * Q.abs (intDiff rs) := by
      have hq_eq : Q.ofNat (2 * q) * Q.ofNat 3 * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) = Q.mk 3 2 (by omega) := by
        apply Quotient.sound
        show QRaw.equiv (Q.mulRaw (Q.mulRaw ⟨(2 * q : Nat), 1, by omega⟩ ⟨3, 1, by omega⟩) ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩) ⟨3, 2, by omega⟩
        unfold QRaw.equiv Q.mulRaw; dsimp
        have h4 : (2 ^ (m + 2) : Int) = 4 * (q : Int) := by
          have : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
          have := congrArg (fun x : Nat => (x : Int)) this
          simpa using this
        rw [h4]; grind
      calc Q.ofNat (2 * q) * (Q.ofNat 3 * Q.abs (intDiff rs)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
          = (Q.ofNat (2 * q) * Q.ofNat 3) * Q.abs (intDiff rs) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
            rw [← Q.mul_assoc (Q.ofNat (2 * q)) (Q.ofNat 3)]
        _ = (Q.ofNat (2 * q) * Q.ofNat 3) * (Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) * Q.abs (intDiff rs)) := by
            rw [Q.mul_assoc, Q.mul_comm (Q.abs (intDiff rs))]
        _ = (Q.ofNat (2 * q) * Q.ofNat 3 * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)) * Q.abs (intDiff rs) := by
            rw [← Q.mul_assoc]
        _ = Q.mk 3 2 (by omega) * Q.abs (intDiff rs) := by rw [hq_eq]
    rw [hcoeff] at hmul
    have hint := abs_intDiff_le rs
    have hrs_size : rs.size = 2 ^ (m + 2) := by unfold DStep.size; rw [hrs_level]
    have hmk_rs : Q.mk 1 rs.size rs.size_pos = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
      Q_mk_congr rfl hrs_size _ _
    rw [hmk_rs, hrs_level] at hint
    have h32_nn : (0 : Q) ≤ Q.mk 3 2 (by omega) := by
      show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 2, by omega⟩; unfold Q.leRaw; dsimp; omega
    have hmul2 := Q.mul_le_mul_of_nonneg_left hint h32_nn
    rw [← Q.mul_assoc] at hmul2
    have hcomb := Q.le_trans hmul (Q.add_le_add (Q.le_refl _) hmul2)
    rwa [← Q.right_distrib] at hcomb
  have hpart2 : sumN q (fun j => Q.abs (rs.val (2 * q + j) + rs.val (3 * q + j))) ≤ SA + SB := by
    rw [← sumN_add]
    exact sumN_le fun j _ => Q.abs_add_le _ _
  have hpart3 : sumN q (fun j => Q.abs (wTrunc N m j * (rs.val (2 * q + j) - rs.val (3 * q + j))))
      ≤ Q.mk 1 2 (by omega) * (SA + SB) := by
    rw [← sumN_add, ← sumN_mul_left]
    apply sumN_le; intro j hj
    rw [Q.abs_mul, Q.abs_eq_self_of_nonneg (wTrunc_nonneg _ _ _)]
    have hw := wTrunc_le_half (N := N) hj
    have hsub : Q.abs (rs.val (2 * q + j) - rs.val (3 * q + j))
        ≤ Q.abs (rs.val (2 * q + j)) + Q.abs (rs.val (3 * q + j)) := by
      rw [Q.sub_eq_add_neg]
      exact Q.le_trans (Q.abs_add_le _ _) (by rw [Q.abs_neg]; exact Q.le_refl _)
    have h1 := Q.mul_le_mul_of_nonneg_right hw (Q.abs_nonneg (rs.val (2 * q + j) - rs.val (3 * q + j)))
    have hhalf_nn : (0 : Q) ≤ Q.mk 1 2 (by omega) := by
      show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2, by omega⟩; unfold Q.leRaw; dsimp; omega
    have h2 := Q.mul_le_mul_of_nonneg_left hsub hhalf_nn
    exact Q.le_trans h1 h2
  -- Combine all three parts
  rw [hLHS, hrs_split]
  rw [Q.right_distrib, Q.right_distrib]
  have h23 := Q.add_le_add (Q.mul_le_mul_of_nonneg_right hpart2 hinv) (Q.mul_le_mul_of_nonneg_right hpart3 hinv)
  have h123 := Q.add_le_add hpart1 h23
  have hcombine : (S0 + Q.mk 3 2 (by omega) * (SA + SB)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
      + ((SA + SB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) + Q.mk 1 2 (by omega) * (SA + SB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _))
      = (S0 + Q.ofNat 3 * (SA + SB)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    rw [← Q.right_distrib, ← Q.right_distrib]
    congr 1
    rw [Q.add_assoc S0]
    congr 1
    have h1 : Q.mk 3 2 (by omega) * (SA + SB) + ((SA + SB) + Q.mk 1 2 (by omega) * (SA + SB))
        = (Q.mk 3 2 (by omega) + (1 + Q.mk 1 2 (by omega))) * (SA + SB) := by
      rw [Q.right_distrib, Q.right_distrib, Q.one_mul]
    have h3eq : Q.mk 3 2 (by omega) + (1 + Q.mk 1 2 (by omega)) = Q.ofNat 3 :=
      Quotient.sound (by
        show QRaw.equiv (Q.addRaw ⟨3, 2, by omega⟩ (Q.addRaw ⟨1, 1, by omega⟩ ⟨1, 2, by omega⟩)) ⟨3, 1, by omega⟩
        unfold QRaw.equiv Q.addRaw; rfl)
    rw [h1, h3eq]
  rw [hcombine] at h123
  have hS0_nn : 0 ≤ S0 := sumN_nonneg fun _ _ => Q.abs_nonneg _
  have hS0_le : S0 ≤ Q.ofNat 3 * S0 := by
    have h13 : (1 : Q) ≤ Q.ofNat 3 := by show Q.leRaw ⟨1, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
    have := Q.mul_le_mul_of_nonneg_right h13 hS0_nn
    rwa [Q.one_mul] at this
  have hfin : (S0 + Q.ofNat 3 * (SA + SB)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
      ≤ Q.ofNat 3 * ((S0 + SA + SB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)) := by
    rw [← Q.mul_assoc, Q.add_assoc S0 SA SB, Q.left_distrib (Q.ofNat 3) S0 (SA + SB)]
    exact Q.mul_le_mul_of_nonneg_right (Q.add_le_add hS0_le (Q.le_refl (Q.ofNat 3 * (SA + SB)))) hinv
  rw [Q.add_assoc (sumN (2 * q) _ * _)]
  exact Q.le_trans h123 hfin

theorem l1norm_eq_of_level {s : DStep} {m : Nat} (hm : s.level = m) :
    s.l1norm = sumN (2 ^ (m + 2)) (fun i => Q.abs (s.val i)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
  unfold DStep.l1norm DStep.size
  have hmk : Q.mk 1 (2 ^ (s.level + 2)) s.size_pos = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
    Q_mk_congr rfl (by rw [hm]) _ _
  rw [hmk, hm]

/-- Refinement commutes with T_trunc N (exact value equality at every cell i < 4*2^(m+k)). -/
theorem T_trunc_val_at_level {N m : Nat} {s : DStep} (hs : s.level ≤ m) (hN : N ≤ m) {i : Nat} (_hi : i < 2 ^ (m + 2)) :
    (T_trunc N s).val (i / 2 ^ (m - Nat.max s.level N)) =
      if i < 2 * 2 ^ m then (s.refine (m - s.level)).val i + Q.ofNat 3 * intDiff (s.refine (m - s.level))
      else if i < 3 * 2 ^ m then (s.refine (m - s.level)).val i + (s.refine (m - s.level)).val (i + 2 ^ m)
      else wTrunc N m (i - 3 * 2 ^ m) * ((s.refine (m - s.level)).val (i - 2 ^ m) - (s.refine (m - s.level)).val i) := by
  let m0 := Nat.max s.level N
  have hm0 : m0 ≤ m := Nat.max_le.mpr ⟨hs, hN⟩
  have hs0 : s.level ≤ m0 := Nat.le_max_left _ _
  have hN0 : N ≤ m0 := Nat.le_max_right _ _
  let k := m - m0
  have hmk : m0 + k = m := by omega
  let q0 := 2 ^ m0
  let q := 2 ^ m
  have hq : q = q0 * 2 ^ k := by rw [← Nat.pow_add, hmk]
  have hdiv_s : ∀ u : Nat, (u / 2 ^ k) / 2 ^ (m0 - s.level) = u / 2 ^ (m - s.level) := by
    intro u; rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have hint_eq : intDiff (s.refine (m0 - s.level)) = intDiff (s.refine (m - s.level)) := by
    rw [intDiff_refine, intDiff_refine]
  have hiff2 : i / 2 ^ k < 2 * q0 ↔ i < 2 * q := by
    rw [hq]; have : 2 * (q0 * 2 ^ k) = (2 * q0) * 2 ^ k := by grind
    rw [this]; exact Nat.div_lt_iff_lt_mul (Q.pow2_pos k)
  have hiff3 : i / 2 ^ k < 3 * q0 ↔ i < 3 * q := by
    rw [hq]; have : 3 * (q0 * 2 ^ k) = (3 * q0) * 2 ^ k := by grind
    rw [this]; exact Nat.div_lt_iff_lt_mul (Q.pow2_pos k)
  unfold T_trunc DStep.refine
  dsimp only
  change (if i / 2 ^ k < 2 * q0 then s.val ((i / 2 ^ k) / 2 ^ (m0 - s.level)) + Q.ofNat 3 * intDiff (s.refine (m0 - s.level))
    else if i / 2 ^ k < 3 * q0 then s.val ((i / 2 ^ k) / 2 ^ (m0 - s.level)) + s.val ((i / 2 ^ k + q0) / 2 ^ (m0 - s.level))
    else wTrunc N m0 (i / 2 ^ k - 3 * q0) * (s.val ((i / 2 ^ k - q0) / 2 ^ (m0 - s.level)) - s.val ((i / 2 ^ k) / 2 ^ (m0 - s.level))))
    = (if i < 2 * q then s.val (i / 2 ^ (m - s.level)) + Q.ofNat 3 * intDiff (s.refine (m - s.level))
    else if i < 3 * q then s.val (i / 2 ^ (m - s.level)) + s.val ((i + q) / 2 ^ (m - s.level))
    else wTrunc N m (i - 3 * q) * (s.val ((i - q) / 2 ^ (m - s.level)) - s.val (i / 2 ^ (m - s.level))))
  by_cases h2 : i < 2 * q
  · have h2' : i / 2 ^ k < 2 * q0 := hiff2.mpr h2
    simp only [h2, h2', ↓reduceIte, hdiv_s, hint_eq]
  · have h2' : ¬ i / 2 ^ k < 2 * q0 := fun h => h2 (hiff2.mp h)
    by_cases h3 : i < 3 * q
    · have h3' : i / 2 ^ k < 3 * q0 := hiff3.mpr h3
      simp only [h2, h2', h3, h3', ↓reduceIte, hdiv_s]
      congr 2
      have hplus : i / 2 ^ k + q0 = (i + q) / 2 ^ k := by
        rw [hq, Nat.add_mul_div_right _ _ (Q.pow2_pos k)]
      rw [hplus, hdiv_s]
    · have h3' : ¬ i / 2 ^ k < 3 * q0 := fun h => h3 (hiff3.mp h)
      simp only [h2, h2', h3, h3', ↓reduceIte, hdiv_s]
      have hsub3 : i / 2 ^ k - 3 * q0 = (i - 3 * q) / 2 ^ k := by
        have h3q : 3 * q = (3 * q0) * 2 ^ k := by rw [hq]; grind
        have hge : 3 * q ≤ i := by omega
        have hadd : i = (i - 3 * q) + (3 * q0) * 2 ^ k := by omega
        calc i / 2 ^ k - 3 * q0
            = ((i - 3 * q) + (3 * q0) * 2 ^ k) / 2 ^ k - 3 * q0 := by rw [← hadd]
          _ = ((i - 3 * q) / 2 ^ k + 3 * q0) - 3 * q0 := by rw [Nat.add_mul_div_right _ _ (Q.pow2_pos k)]
          _ = (i - 3 * q) / 2 ^ k := Nat.add_sub_cancel _ _
      have hsub1 : i / 2 ^ k - q0 = (i - q) / 2 ^ k := by
        have hge : q ≤ i := by omega
        have hadd : i = (i - q) + q0 * 2 ^ k := by rw [← hq]; omega
        calc i / 2 ^ k - q0
            = ((i - q) + q0 * 2 ^ k) / 2 ^ k - q0 := by rw [← hadd]
          _ = ((i - q) / 2 ^ k + q0) - q0 := by rw [Nat.add_mul_div_right _ _ (Q.pow2_pos k)]
          _ = (i - q) / 2 ^ k := Nat.add_sub_cancel _ _
      have hw : wTrunc N m0 ((i - 3 * q) / 2 ^ k) = wTrunc N m (i - 3 * q) := by
        have := wTrunc_refine (N := N) (m := m0) (k := k) (j := i - 3 * q) hN0
        rw [hmk] at this
        exact this.symm
      rw [hsub3, hw, hsub1, hdiv_s]

private theorem nat_max_self (x : Nat) : Nat.max x x = x := by
  change max x x = x; exact Nat.max_self x

private theorem nat_max_max_distrib (a b c : Nat) :
    Nat.max (Nat.max a c) (Nat.max b c) = Nat.max (Nat.max a b) c := by
  change max (max a c) (max b c) = max (max a b) c; omega

/-- Linearity of T_trunc N on DStep (in L_1 seminorm): T_N(a + b) = T_N(a) + T_N(b). -/
theorem T_trunc_add_eq (N : Nat) (a b : DStep) :
    ((T_trunc N (a.add b)).sub ((T_trunc N a).add (T_trunc N b))).l1norm = 0 := by
  let m := Nat.max (Nat.max a.level b.level) N
  have ha : a.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hb : b.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN : N ≤ m := Nat.le_max_right _ _
  have hab : (a.add b).level ≤ m := Nat.le_max_left _ _
  let lhs := T_trunc N (a.add b)
  let rhs := (T_trunc N a).add (T_trunc N b)
  have hlhs_lv : lhs.level = m := rfl
  have hrhs_lv : rhs.level = m := nat_max_max_distrib a.level b.level N
  have hsub_lv : (lhs.sub rhs).level = m := by
    show Nat.max lhs.level rhs.level = m; rw [hlhs_lv, hrhs_lv, nat_max_self]
  rw [l1norm_eq_of_level hsub_lv]
  suffices hzero : ∀ i, i < 2 ^ (m + 2) → (lhs.sub rhs).val i = 0 by
    rw [sumN_congr (fun i hi => by rw [hzero i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]
  intro i hi
  have hsub_val : (lhs.sub rhs).val i = lhs.val i - rhs.val i := by
    unfold DStep.sub DStep.add DStep.neg; dsimp only
    rw [hlhs_lv, hrhs_lv, nat_max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one, ← Q.sub_eq_add_neg]
  have hrhs_val : rhs.val i = (T_trunc N a).val (i / 2 ^ (m - Nat.max a.level N))
      + (T_trunc N b).val (i / 2 ^ (m - Nat.max b.level N)) := by
    show (T_trunc N a).val (i / 2 ^ (Nat.max (Nat.max a.level N) (Nat.max b.level N) - Nat.max a.level N))
      + (T_trunc N b).val (i / 2 ^ (Nat.max (Nat.max a.level N) (Nat.max b.level N) - Nat.max b.level N)) = _
    rw [nat_max_max_distrib]
  have hlhs_val : lhs.val i = (T_trunc N (a.add b)).val (i / 2 ^ (m - Nat.max (a.add b).level N)) := by
    have : m - Nat.max (a.add b).level N = 0 := by show m - m = 0; omega
    rw [this, Nat.pow_zero, Nat.div_one]
  rw [hsub_val, hlhs_val, hrhs_val,
      T_trunc_val_at_level hab hN hi, T_trunc_val_at_level ha hN hi, T_trunc_val_at_level hb hN hi]
  -- Now compare cell-by-cell at level m!
  have hadd_ref : ∀ u, ((a.add b).refine (m - (a.add b).level)).val u
      = (a.refine (m - a.level)).val u + (b.refine (m - b.level)).val u := by
    intro u; unfold DStep.refine DStep.add; dsimp only
    have h1 : a.level ≤ Nat.max a.level b.level := Nat.le_max_left _ _
    have h2 : b.level ≤ Nat.max a.level b.level := Nat.le_max_right _ _
    have h3 : Nat.max a.level b.level ≤ m := Nat.le_max_left _ _
    have d1 : (u / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - a.level) = u / 2 ^ (m - a.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d2 : (u / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - b.level) = u / 2 ^ (m - b.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [d1, d2]
  have hint_add : intDiff ((a.add b).refine (m - (a.add b).level))
      = intDiff (a.refine (m - a.level)) + intDiff (b.refine (m - b.level)) := by
    unfold intDiff DStep.size DStep.refine
    dsimp only
    have hm1 : a.level + (m - a.level) = m := by omega
    have hm2 : b.level + (m - b.level) = m := by omega
    have hm3 : (a.add b).level + (m - (a.add b).level) = m := by omega
    have hmk1 : Q.mk 1 (2 ^ (a.level + (m - a.level) + 2)) (Q.pow2_pos _) = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
      Q_mk_congr rfl (by rw [hm1]) _ _
    have hmk2 : Q.mk 1 (2 ^ (b.level + (m - b.level) + 2)) (Q.pow2_pos _) = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
      Q_mk_congr rfl (by rw [hm2]) _ _
    have hmk3 : Q.mk 1 (2 ^ ((a.add b).level + (m - (a.add b).level) + 2)) (Q.pow2_pos _) = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
      Q_mk_congr rfl (by rw [hm3]) _ _
    rw [hmk1, hmk2, hmk3, hm1, hm2, hm3, ← Q.right_distrib, ← sumN_add]
    congr 1; apply sumN_congr; intro j _
    have hA := hadd_ref (2 * 2 ^ m + j)
    have hB := hadd_ref (3 * 2 ^ m + j)
    unfold DStep.refine at hA hB; dsimp only at hA hB
    rw [hA, hB]
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc (a.val _), ← Q.add_assoc (b.val _), Q.add_comm (b.val _) (-a.val _),
        Q.add_assoc (-a.val _), ← Q.add_assoc (a.val _)]
  by_cases h2 : i < 2 * 2 ^ m
  · simp only [h2, ↓reduceIte, hadd_ref, hint_add, Q.left_distrib]
    have hrearr : ((a.refine (m - a.level)).val i + (b.refine (m - b.level)).val i)
        + (Q.ofNat 3 * intDiff (a.refine (m - a.level)) + Q.ofNat 3 * intDiff (b.refine (m - b.level)))
        = ((a.refine (m - a.level)).val i + Q.ofNat 3 * intDiff (a.refine (m - a.level)))
          + ((b.refine (m - b.level)).val i + Q.ofNat 3 * intDiff (b.refine (m - b.level))) := by
      rw [Q.add_assoc ((a.refine _).val i), ← Q.add_assoc ((b.refine _).val i),
          Q.add_comm ((b.refine _).val i) (Q.ofNat 3 * _), Q.add_assoc (Q.ofNat 3 * _),
          ← Q.add_assoc ((a.refine _).val i)]
    rw [hrearr, Q.sub_self]
  · by_cases h3 : i < 3 * 2 ^ m
    · simp only [h2, h3, ↓reduceIte, hadd_ref]
      have hrearr : ((a.refine (m - a.level)).val i + (b.refine (m - b.level)).val i)
          + ((a.refine (m - a.level)).val (i + 2 ^ m) + (b.refine (m - b.level)).val (i + 2 ^ m))
          = ((a.refine (m - a.level)).val i + (a.refine (m - a.level)).val (i + 2 ^ m))
            + ((b.refine (m - b.level)).val i + (b.refine (m - b.level)).val (i + 2 ^ m)) := by
        rw [Q.add_assoc ((a.refine _).val i), ← Q.add_assoc ((b.refine _).val i),
            Q.add_comm ((b.refine _).val i) ((a.refine _).val (i + 2 ^ m)),
            Q.add_assoc ((a.refine _).val (i + 2 ^ m)), ← Q.add_assoc ((a.refine _).val i)]
      rw [hrearr, Q.sub_self]
    · simp only [h2, h3, ↓reduceIte, hadd_ref]
      have hrearr : ((a.refine (m - a.level)).val (i - 2 ^ m) + (b.refine (m - b.level)).val (i - 2 ^ m))
          - ((a.refine (m - a.level)).val i + (b.refine (m - b.level)).val i)
          = ((a.refine (m - a.level)).val (i - 2 ^ m) - (a.refine (m - a.level)).val i)
            + ((b.refine (m - b.level)).val (i - 2 ^ m) - (b.refine (m - b.level)).val i) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
            Q.add_assoc ((a.refine _).val (i - 2 ^ m)), ← Q.add_assoc ((b.refine _).val (i - 2 ^ m)),
            Q.add_comm ((b.refine _).val (i - 2 ^ m)) (-(a.refine _).val i),
            Q.add_assoc (-(a.refine _).val i), ← Q.add_assoc ((a.refine _).val (i - 2 ^ m))]
      rw [hrearr, Q.left_distrib, Q.sub_self]

theorem T_trunc_smul_eq (N : Nat) (c : Q) (a : DStep) :
    ((T_trunc N (a.smul c)).sub ((T_trunc N a).smul c)).l1norm = 0 := by
  let m := Nat.max a.level N
  have hlv1 : (T_trunc N (a.smul c)).level = m := rfl
  have hlv2 : ((T_trunc N a).smul c).level = m := rfl
  have hsub_lv : ((T_trunc N (a.smul c)).sub ((T_trunc N a).smul c)).level = m := by
    show Nat.max m m = m; exact Nat.max_self m
  rw [l1norm_eq_of_level hsub_lv]
  suffices hzero : ∀ i, i < 2 ^ (m + 2) → ((T_trunc N (a.smul c)).sub ((T_trunc N a).smul c)).val i = 0 by
    rw [sumN_congr (fun i hi => by rw [hzero i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]
  intro i _
  unfold DStep.sub DStep.add DStep.neg DStep.smul T_trunc DStep.refine
  dsimp only
  simp only [nat_max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  have hint_smul : intDiff ⟨a.level + (m - a.level), fun j => c * a.val (j / 2 ^ (m - a.level))⟩
      = c * intDiff ⟨a.level + (m - a.level), fun j => a.val (j / 2 ^ (m - a.level))⟩ := by
    unfold intDiff DStep.size; dsimp only
    rw [← Q.mul_assoc, ← sumN_mul_left]
    congr 1; apply sumN_congr; intro j _
    rw [Q.mul_sub]
  by_cases h2 : i < 2 * 2 ^ m
  · change (if i < 2 * 2 ^ m then c * a.val (i / 2 ^ (m - a.level)) + Q.ofNat 3 * intDiff ⟨a.level + (m - a.level), fun j => c * a.val (j / 2 ^ (m - a.level))⟩ else _)
      + -(c * (if i < 2 * 2 ^ m then a.val (i / 2 ^ (m - a.level)) + Q.ofNat 3 * intDiff ⟨a.level + (m - a.level), fun j => a.val (j / 2 ^ (m - a.level))⟩ else _)) = 0
    simp only [h2, ↓reduceIte, hint_smul]
    rw [← Q.sub_eq_add_neg, Q.left_distrib, ← Q.mul_assoc (Q.ofNat 3) c, Q.mul_comm (Q.ofNat 3) c,
        Q.mul_assoc c (Q.ofNat 3), Q.sub_self]
  · by_cases h3 : i < 3 * 2 ^ m
    · change (if i < 2 * 2 ^ m then _ else if i < 3 * 2 ^ m then c * a.val (i / 2 ^ (m - a.level)) + c * a.val ((i + 2 ^ m) / 2 ^ (m - a.level)) else _)
        + -(c * (if i < 2 * 2 ^ m then _ else if i < 3 * 2 ^ m then a.val (i / 2 ^ (m - a.level)) + a.val ((i + 2 ^ m) / 2 ^ (m - a.level)) else _)) = 0
      simp only [h2, h3, ↓reduceIte, ← Q.sub_eq_add_neg, Q.left_distrib, Q.sub_self]
    · change (if i < 2 * 2 ^ m then _ else if i < 3 * 2 ^ m then _ else wTrunc N m (i - 3 * 2 ^ m) * (c * a.val ((i - 2 ^ m) / 2 ^ (m - a.level)) - c * a.val (i / 2 ^ (m - a.level))))
        + -(c * (if i < 2 * 2 ^ m then _ else if i < 3 * 2 ^ m then _ else wTrunc N m (i - 3 * 2 ^ m) * (a.val ((i - 2 ^ m) / 2 ^ (m - a.level)) - a.val (i / 2 ^ (m - a.level))))) = 0
      simp only [h2, h3, ↓reduceIte, ← Q.sub_eq_add_neg, ← Q.mul_sub,
          ← Q.mul_assoc (wTrunc N m _), Q.mul_comm (wTrunc N m _) c, Q.mul_assoc c, Q.sub_self]

theorem T_trunc_sub_norm_le (N : Nat) (a b : DStep) :
    ((T_trunc N a).sub (T_trunc N b)).l1norm ≤ Q.ofNat 3 * (a.sub b).l1norm := by
  have h1 : ((T_trunc N (a.sub b)).sub ((T_trunc N a).sub (T_trunc N b))).l1norm = 0 := by
    have hadd := T_trunc_add_eq N a b.neg
    have hneg : ((T_trunc N b.neg).sub (T_trunc N b).neg).l1norm = 0 := by
      have hsm := T_trunc_smul_eq N (-1) b
      have hbm : ∀ x : DStep, (x.neg.sub (x.smul (-1))).l1norm = 0 := by
        intro x; unfold DStep.sub DStep.add DStep.neg DStep.smul DStep.l1norm DStep.size; dsimp only
        simp only [Nat.max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        rw [sumN_congr (fun i _ => by
          rw [Q.neg_mul, Q.one_mul, Q.neg_neg, Q.add_comm (-x.val i), Q.add_neg_cancel, Q.abs_zero]),
          sumN_zero, Q.zero_mul]
      have h1' : ((T_trunc N b.neg).sub (T_trunc N (b.smul (-1)))).l1norm = 0 := by
        unfold DStep.sub DStep.add DStep.neg DStep.smul T_trunc DStep.refine DStep.l1norm DStep.size
        dsimp only; simp only [nat_max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        have hval : ∀ u, -b.val u = (-1 : Q) * b.val u := fun u => by rw [Q.neg_mul, Q.one_mul]
        have hint : intDiff ⟨b.level + (Nat.max b.level N - b.level), fun j => -b.val (j / 2 ^ (Nat.max b.level N - b.level))⟩
            = intDiff ⟨b.level + (Nat.max b.level N - b.level), fun j => (-1 : Q) * b.val (j / 2 ^ (Nat.max b.level N - b.level))⟩ := by
          unfold intDiff DStep.size; dsimp only; congr 1; apply sumN_congr; intro j _; rw [hval, hval]
        rw [sumN_congr (g := fun _ => (0 : Q)) (fun i _ => by
          by_cases h2 : i < 2 * 2 ^ Nat.max b.level N
          · simp only [h2, ↓reduceIte, hval, Q.add_neg_cancel, Q.abs_zero]
          · by_cases h3 : i < 3 * 2 ^ Nat.max b.level N
            · simp only [h2, h3, ↓reduceIte, hval, Q.add_neg_cancel, Q.abs_zero]
            · simp only [h2, h3, ↓reduceIte, hval, Q.add_neg_cancel, Q.abs_zero]),
          sumN_zero, Q.zero_mul]
      have htri := DStep.l1norm_sub_triangle (T_trunc N b.neg) (T_trunc N (b.smul (-1))) (T_trunc N b).neg
      have htri2 := DStep.l1norm_sub_triangle (T_trunc N (b.smul (-1))) ((T_trunc N b).smul (-1)) (T_trunc N b).neg
      rw [DStep.l1norm_sub_comm ((T_trunc N b).smul (-1)) (T_trunc N b).neg, hbm, hsm, Q.add_zero] at htri2
      have hle0 : ((T_trunc N (b.smul (-1))).sub (T_trunc N b).neg).l1norm ≤ 0 := htri2
      have hcomb := Q.le_trans htri (Q.add_le_add (by rw [h1']; exact Q.le_refl 0) hle0)
      rw [Q.add_zero] at hcomb
      exact Q.le_antisymm hcomb (DStep.l1norm_nonneg _)
    have htri := DStep.l1norm_sub_triangle (T_trunc N (a.sub b)) ((T_trunc N a).add (T_trunc N b.neg)) ((T_trunc N a).sub (T_trunc N b))
    have hstep2 : (((T_trunc N a).add (T_trunc N b.neg)).sub ((T_trunc N a).add (T_trunc N b).neg)).l1norm ≤ 0 := by
      have := L1.dstep_add_sub_add_le (T_trunc N a) (T_trunc N b.neg) (T_trunc N a) (T_trunc N b).neg
      rwa [DStep.l1norm_sub_self, hneg, Q.add_zero] at this
    have hstep1 : ((T_trunc N (a.sub b)).sub ((T_trunc N a).add (T_trunc N b.neg))).l1norm ≤ 0 := by
      change ((T_trunc N (a.add b.neg)).sub ((T_trunc N a).add (T_trunc N b.neg))).l1norm ≤ 0
      rw [hadd]; exact Q.le_refl 0
    have hcomb := Q.le_trans htri (Q.add_le_add hstep1 hstep2)
    rw [Q.add_zero] at hcomb
    exact Q.le_antisymm hcomb (DStep.l1norm_nonneg _)
  have htri := DStep.l1norm_sub_triangle ((T_trunc N a).sub (T_trunc N b)) (T_trunc N (a.sub b)) DStep.zero
  rw [DStep.l1norm_sub_zero, DStep.l1norm_sub_zero, DStep.l1norm_sub_comm ((T_trunc N a).sub (T_trunc N b)), h1, Q.zero_add] at htri
  exact Q.le_trans htri (T_trunc_norm_le N (a.sub b))

/-- Uniform Cauchy bound in N: ||T_{N1}(s) - T_{N2}(s)||_1 <= 2^(-min(N1,N2)) ||s||_1. -/
theorem T_trunc_diff_N_le (N₁ N₂ : Nat) (s : DStep) :
    ((T_trunc N₁ s).sub (T_trunc N₂ s)).l1norm ≤
      Q.mk 1 (2 ^ Nat.min N₁ N₂) (Q.pow2_pos _) * s.l1norm := by
  suffices hle : ∀ M₁ M₂ : Nat, M₁ ≤ M₂ →
      ((T_trunc M₁ s).sub (T_trunc M₂ s)).l1norm ≤ Q.mk 1 (2 ^ M₁) (Q.pow2_pos _) * s.l1norm by
    by_cases h12 : N₁ ≤ N₂
    · have hmin : Nat.min N₁ N₂ = N₁ := Nat.min_eq_left h12
      rw [Q_mk_congr rfl (by rw [hmin]) _ _]
      exact hle N₁ N₂ h12
    · have h21 : N₂ ≤ N₁ := by omega
      have hmin : Nat.min N₁ N₂ = N₂ := Nat.min_eq_right h21
      rw [DStep.l1norm_sub_comm, Q_mk_congr rfl (by rw [hmin]) _ _]
      exact hle N₂ N₁ h21
  intro M₁ M₂ hM
  let m := Nat.max s.level M₂
  have hs : s.level ≤ m := Nat.le_max_left _ _
  have hM2 : M₂ ≤ m := Nat.le_max_right _ _
  have hM1 : M₁ ≤ m := Nat.le_trans hM hM2
  let rs := s.refine (m - s.level)
  have hrs_level : rs.level = m := by show s.level + (m - s.level) = m; omega
  have hrs_norm : rs.l1norm = s.l1norm := DStep.l1norm_refine _ s
  rw [← hrs_norm]
  let q := 2 ^ m
  have hsub_lv : ((T_trunc M₁ s).sub (T_trunc M₂ s)).level = m := by
    show Nat.max (Nat.max s.level M₁) (Nat.max s.level M₂) = m
    change max (max s.level M₁) (max s.level M₂) = max s.level M₂; omega
  have hLHS : ((T_trunc M₁ s).sub (T_trunc M₂ s)).l1norm
      = sumN q (fun j => Q.abs ((wTrunc M₁ m j - wTrunc M₂ m j) * (rs.val (2 * q + j) - rs.val (3 * q + j))))
        * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    rw [l1norm_eq_of_level hsub_lv]
    congr 1
    have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [h4, sumN_split4 q]
    have hval : ∀ i, i < 2 ^ (m + 2) →
        ((T_trunc M₁ s).sub (T_trunc M₂ s)).val i
        = (T_trunc M₁ s).val (i / 2 ^ (m - Nat.max s.level M₁))
          - (T_trunc M₂ s).val (i / 2 ^ (m - Nat.max s.level M₂)) := by
      intro i _
      show (T_trunc M₁ s).val (i / 2 ^ (((T_trunc M₁ s).sub (T_trunc M₂ s)).level - Nat.max s.level M₁))
        + -(T_trunc M₂ s).val (i / 2 ^ (((T_trunc M₁ s).sub (T_trunc M₂ s)).level - Nat.max s.level M₂)) = _
      rw [hsub_lv, ← Q.sub_eq_add_neg]
    have hzero1 : sumN (2 * q) (fun i => Q.abs (((T_trunc M₁ s).sub (T_trunc M₂ s)).val i)) = 0 := by
      rw [sumN_congr (g := fun _ => (0 : Q)) (fun i hi => by
        have hi4 : i < 2 ^ (m + 2) := by rw [h4]; omega
        rw [hval i hi4, T_trunc_val_at_level hs hM1 hi4, T_trunc_val_at_level hs hM2 hi4]
        have hi2 : i < 2 * 2 ^ m := hi
        simp only [hi2, ↓reduceIte, Q.sub_self, Q.abs_zero]), sumN_zero]
    have hzero2 : sumN q (fun j => Q.abs (((T_trunc M₁ s).sub (T_trunc M₂ s)).val (2 * q + j))) = 0 := by
      rw [sumN_congr (g := fun _ => (0 : Q)) (fun j hj => by
        have hi4 : 2 * q + j < 2 ^ (m + 2) := by rw [h4]; omega
        have h1 : ¬ 2 * q + j < 2 * 2 ^ m := by omega
        have h2 : 2 * q + j < 3 * 2 ^ m := by omega
        rw [hval _ hi4, T_trunc_val_at_level hs hM1 hi4, T_trunc_val_at_level hs hM2 hi4]
        simp only [h1, h2, ↓reduceIte, Q.sub_self, Q.abs_zero]), sumN_zero]
    rw [hzero1, hzero2, Q.add_zero, Q.zero_add]
    apply sumN_congr; intro j hj
    have hi4 : 3 * q + j < 2 ^ (m + 2) := by rw [h4]; omega
    have h1 : ¬ 3 * q + j < 2 * 2 ^ m := by omega
    have h2 : ¬ 3 * q + j < 3 * 2 ^ m := by omega
    have h3 : 3 * q + j - 3 * 2 ^ m = j := by omega
    have h4' : 3 * q + j - 2 ^ m = 2 * q + j := by omega
    rw [hval _ hi4, T_trunc_val_at_level hs hM1 hi4, T_trunc_val_at_level hs hM2 hi4]
    simp only [h1, h2, ↓reduceIte, h3, h4']
    rw [← Q.sub_mul]
  rw [hLHS]
  -- Bound by 2^(-M1) * (SA + SB) * inv <= 2^(-M1) * ||rs||_1
  have hinv := inv_4q_nonneg m
  have hinvM1 : (0 : Q) ≤ Q.mk 1 (2 ^ M₁) (Q.pow2_pos M₁) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ M₁, Q.pow2_pos M₁⟩; unfold Q.leRaw; dsimp; omega
  have hsum_le : sumN q (fun j => Q.abs ((wTrunc M₁ m j - wTrunc M₂ m j) * (rs.val (2 * q + j) - rs.val (3 * q + j))))
      ≤ Q.mk 1 (2 ^ M₁) (Q.pow2_pos M₁) * (sumN q (fun j => Q.abs (rs.val (2 * q + j))) + sumN q (fun j => Q.abs (rs.val (3 * q + j)))) := by
    rw [← sumN_add, ← sumN_mul_left]
    apply sumN_le; intro j _
    rw [Q.abs_mul, Q.abs_sub_comm (wTrunc M₁ m j)]
    have hw := wTrunc_diff_le (j := j) hM hM2
    have hsub : Q.abs (rs.val (2 * q + j) - rs.val (3 * q + j))
        ≤ Q.abs (rs.val (2 * q + j)) + Q.abs (rs.val (3 * q + j)) := by
      rw [Q.sub_eq_add_neg]
      exact Q.le_trans (Q.abs_add_le _ _) (by rw [Q.abs_neg]; exact Q.le_refl _)
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hw (Q.abs_nonneg _)) (Q.mul_le_mul_of_nonneg_left hsub hinvM1)
  have hrs_ge : sumN q (fun j => Q.abs (rs.val (2 * q + j))) + sumN q (fun j => Q.abs (rs.val (3 * q + j)))
      ≤ sumN (2 ^ (m + 2)) (fun i => Q.abs (rs.val i)) := by
    have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [h4, sumN_split4 q, Q.add_assoc]
    have h0 : 0 ≤ sumN (2 * q) (fun i => Q.abs (rs.val i)) := sumN_nonneg fun _ _ => Q.abs_nonneg _
    have := Q.add_le_add h0 (Q.le_refl (sumN q (fun j => Q.abs (rs.val (2 * q + j))) + sumN q (fun j => Q.abs (rs.val (3 * q + j)))))
    rwa [Q.zero_add] at this
  have hrs_norm_eq : rs.l1norm = sumN (2 ^ (m + 2)) (fun i => Q.abs (rs.val i)) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) :=
    l1norm_eq_of_level hrs_level
  rw [hrs_norm_eq, ← Q.mul_assoc]
  exact Q.mul_le_mul_of_nonneg_right (Q.le_trans hsum_le (Q.mul_le_mul_of_nonneg_left hrs_ge hinvM1)) hinv

/-- Define T on L1Cauchy via the diagonal sequence n |-> T_trunc n (a.seq n). -/
def TRaw (a : L1Cauchy) : L1Cauchy where
  seq n := T_trunc n (a.seq n)
  cauchy ε hε := by
    have h2 := Q.half_pos hε
    obtain ⟨B, hB_nn, hB⟩ := L1.l1cauchy_norm_bounded a
    have hε6 : 0 < ε * Q.mk 1 6 (by omega) :=
      Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 6, by omega⟩; unfold Q.ltRaw; dsimp; omega)
    obtain ⟨N₁, hN₁⟩ := a.cauchy _ hε6
    obtain ⟨N₂, hN₂⟩ := Q.exists_mul_inv_pow2_lt hB_nn h2
    refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
    have hm1 : N₁ ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N₂ ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have htri := DStep.l1norm_sub_triangle (T_trunc m (a.seq m)) (T_trunc m (a.seq n)) (T_trunc n (a.seq n))
    have t1 : ((T_trunc m (a.seq m)).sub (T_trunc m (a.seq n))).l1norm < ε * Q.mk 1 2 (by omega) := by
      have h3 := T_trunc_sub_norm_le m (a.seq m) (a.seq n)
      have hlt := hN₁ m n hm1 hn1
      have h3pos : (0 : Q) < Q.ofNat 3 := by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.ltRaw; dsimp; omega
      have hmul := Q.mul_lt_mul_of_pos_right hlt h3pos
      rw [Q.mul_comm _ (Q.ofNat 3), Q.mul_comm _ (Q.ofNat 3)] at hmul
      have h36 : Q.ofNat 3 * (ε * Q.mk 1 6 (by omega)) = ε * Q.mk 1 2 (by omega) := by
        rw [Q.mul_comm ε, ← Q.mul_assoc]
        have : Q.ofNat 3 * Q.mk 1 6 (by omega) = Q.mk 1 2 (by omega) :=
          Quotient.sound (by show QRaw.equiv (Q.mulRaw ⟨3, 1, by omega⟩ ⟨1, 6, by omega⟩) ⟨1, 2, by omega⟩; unfold QRaw.equiv Q.mulRaw; rfl)
        rw [this, Q.mul_comm]
      rw [h36] at hmul
      exact Q.lt_of_le_of_lt h3 hmul
    have t2 : ((T_trunc m (a.seq n)).sub (T_trunc n (a.seq n))).l1norm < ε * Q.mk 1 2 (by omega) := by
      have hd := T_trunc_diff_N_le m n (a.seq n)
      have hmin_ge : N₂ ≤ Nat.min m n := Nat.le_min.mpr ⟨hm2, hn2⟩
      have hpow : Q.mk 1 (2 ^ Nat.min m n) (Q.pow2_pos _) ≤ Q.mk 1 (2 ^ N₂) (Q.pow2_pos _) := by
        show Q.leRaw ⟨1, 2 ^ Nat.min m n, Q.pow2_pos _⟩ ⟨1, 2 ^ N₂, Q.pow2_pos _⟩
        unfold Q.leRaw
        show (1 : Int) * ((2 ^ N₂ : Nat) : Int) ≤ (1 : Int) * ((2 ^ Nat.min m n : Nat) : Int)
        have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hmin_ge)
        omega
      have hinv_nn : (0 : Q) ≤ Q.mk 1 (2 ^ N₂) (Q.pow2_pos _) := by
        show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2 ^ N₂, Q.pow2_pos _⟩; unfold Q.leRaw; dsimp; omega
      have h1 := Q.le_trans hd (Q.mul_le_mul_of_nonneg_right hpow (DStep.l1norm_nonneg _))
      have h2' := Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (hB n) hinv_nn)
      rw [Q.mul_comm] at h2'
      exact Q.lt_of_le_of_lt h2' hN₂
    calc ((T_trunc m (a.seq m)).sub (T_trunc n (a.seq n))).l1norm
        ≤ ((T_trunc m (a.seq m)).sub (T_trunc m (a.seq n))).l1norm
          + ((T_trunc m (a.seq n)).sub (T_trunc n (a.seq n))).l1norm := htri
      _ < ε * Q.mk 1 2 (by omega) + ε * Q.mk 1 2 (by omega) := Q.add_lt_add t1 t2
      _ = ε := Q.half_add_half ε

/-- The explicit bounded linear operator T : L_1[0, 1] -> L_1[0, 1]. -/
def T : L1 → L1 :=
  Quotient.lift (fun a => Quotient.mk L1Setoid (TRaw a))
    (fun a b hab => Quotient.sound fun ε hε => by
      have hε3 : 0 < ε * Q.mk 1 3 (by omega) :=
        Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 3, by omega⟩; unfold Q.ltRaw; dsimp; omega)
      obtain ⟨N, hN⟩ := hab _ hε3
      refine ⟨N, fun n hn => ?_⟩
      show ((T_trunc n (a.seq n)).sub (T_trunc n (b.seq n))).l1norm < ε
      have h3 := T_trunc_sub_norm_le n (a.seq n) (b.seq n)
      have h3pos : (0 : Q) < Q.ofNat 3 := by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.ltRaw; dsimp; omega
      have hmul := Q.mul_lt_mul_of_pos_right (hN n hn) h3pos
      rw [Q.mul_comm _ (Q.ofNat 3), Q.mul_comm _ (Q.ofNat 3)] at hmul
      have h33 : Q.ofNat 3 * (ε * Q.mk 1 3 (by omega)) = ε := by
        rw [Q.mul_comm ε, ← Q.mul_assoc]
        have : Q.ofNat 3 * Q.mk 1 3 (by omega) = 1 :=
          Quotient.sound (by show QRaw.equiv (Q.mulRaw ⟨3, 1, by omega⟩ ⟨1, 3, by omega⟩) ⟨1, 1, by omega⟩; unfold QRaw.equiv Q.mulRaw; rfl)
        rw [this, Q.one_mul]
      rw [h33] at hmul
      exact Q.lt_of_le_of_lt h3 hmul)

theorem T_boundedLinear : IsBoundedLinear T := by
  refine ⟨?_, ?_, Q.ofNat 3, ?_, ?_⟩
  · -- Additivity
    intro x y
    exact Quotient.inductionOn₂ x y fun a b => Quotient.sound fun ε hε => ⟨0, fun n _ => by
      show ((T_trunc n ((a.seq n).add (b.seq n))).sub ((T_trunc n (a.seq n)).add (T_trunc n (b.seq n)))).l1norm < ε
      rw [T_trunc_add_eq]; exact hε⟩
  · -- Real scalar homogeneity
    intro c x
    exact Quotient.inductionOn₂ c x fun rc a => Quotient.sound fun ε hε => ⟨0, fun n _ => by
      show ((T_trunc n ((a.seq n).smul (rc.seq n))).sub ((T_trunc n (a.seq n)).smul (rc.seq n))).l1norm < ε
      rw [T_trunc_smul_eq]; exact hε⟩
  · show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
  · -- Boundedness ||T x||_1 <= 3 ||x||_1
    intro x
    exact Quotient.inductionOn x fun a ε hε => ⟨0, fun n _ => by
      show (T_trunc n (a.seq n)).l1norm ≤ Q.ofNat 3 * (a.seq n).l1norm + ε
      have := Q.add_le_add (T_trunc_norm_le n (a.seq n)) (Q.le_of_lt hε)
      rwa [Q.add_zero] at this⟩

/-! ## Section 6: Injectivity, Positive-Cone Closedness, and Non-Closedness of T(B_{L_1}) -/

/-- Tail L_1-norm on R_N subset A = [1/2, 1/2 + 2^(-N)/4). -/
def tailNormA (N : Nat) (s : DStep) : Q :=
  let m := Nat.max s.level N
  let rs := s.refine (m - s.level)
  let q := 2 ^ m
  sumN (2 ^ (m - N)) (fun j => Q.abs (rs.val (2 * q + j))) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)

/-- Tail L_1-norm on R_N subset A and R_N subset B combined. -/
def tailNormAB (N : Nat) (s : DStep) : Q :=
  let m := Nat.max s.level N
  let rs := s.refine (m - s.level)
  let q := 2 ^ m
  (sumN (2 ^ (m - N)) (fun j => Q.abs (rs.val (2 * q + j)))
   + sumN (2 ^ (m - N)) (fun j => Q.abs (rs.val (3 * q + j)))) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)

private theorem Q_le_add_of_nonneg_right {a b : Q} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Q.add_le_add (Q.le_refl a) hb
  rwa [Q.add_zero] at this

private theorem Q_le_add_of_nonneg_left {a b : Q} (ha : 0 ≤ a) : b ≤ a + b := by
  have := Q.add_le_add ha (Q.le_refl b)
  rwa [Q.zero_add] at this

theorem tailNormA_eq_at_level {N m : Nat} {s : DStep} (hs : s.level ≤ m) (hN : N ≤ m) :
    tailNormA N s =
      sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * 2 ^ m + j)))
        * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
  let m0 := Nat.max s.level N
  have hm0 : m0 ≤ m := Nat.max_le.mpr ⟨hs, hN⟩
  have hs0 : s.level ≤ m0 := Nat.le_max_left _ _
  have hN0 : N ≤ m0 := Nat.le_max_right _ _
  let k := m - m0
  have hmk : m0 + k = m := by omega
  have hpow : 2 ^ (m - N) = 2 ^ (m0 - N) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (m + 2) = 2 ^ (m0 + 2) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  unfold tailNormA DStep.refine
  dsimp only
  have hdiv : ∀ j, (2 * 2 ^ m + j) / 2 ^ (m - s.level) = (2 * 2 ^ m0 + j / 2 ^ k) / 2 ^ (m0 - s.level) := by
    intro j
    have hq : 2 ^ m = 2 ^ m0 * 2 ^ k := by rw [← Nat.pow_add, hmk]
    have h1 : (2 * 2 ^ m + j) / 2 ^ k = 2 * 2 ^ m0 + j / 2 ^ k := by
      rw [hq]
      have : 2 * (2 ^ m0 * 2 ^ k) = (2 * 2 ^ m0) * 2 ^ k := by grind
      rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (Q.pow2_pos k), Nat.add_comm]
    rw [← h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have hsum : sumN (2 ^ (m - N)) (fun j => Q.abs (s.val ((2 * 2 ^ m + j) / 2 ^ (m - s.level))))
      = Q.ofNat (2 ^ k) * sumN (2 ^ (m0 - N)) (fun j => Q.abs (s.val ((2 * 2 ^ m0 + j) / 2 ^ (m0 - s.level)))) := by
    rw [sumN_congr (fun j _ => by rw [hdiv j]), hpow]
    exact sumN_refine (2 ^ (m0 - N)) k (fun j => Q.abs (s.val ((2 * 2 ^ m0 + j) / 2 ^ (m0 - s.level))))
  symm
  rw [hsum, Q.mul_comm (Q.ofNat (2 ^ k)), Q.mul_assoc]
  congr 1
  have hmk' : Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
      = Q.mk 1 (2 ^ (m0 + 2) * 2 ^ k) (Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)) :=
    Q_mk_congr rfl hpow2 _ _
  rw [hmk']
  exact Q_ofNat_mul_inv (2 ^ k) (2 ^ (m0 + 2)) (Q.pow2_pos _) (Q.pow2_pos _)

theorem tailNormAB_eq_at_level {N m : Nat} {s : DStep} (hs : s.level ≤ m) (hN : N ≤ m) :
    tailNormAB N s =
      (sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * 2 ^ m + j)))
       + sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (3 * 2 ^ m + j))))
        * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
  let m0 := Nat.max s.level N
  have hm0 : m0 ≤ m := Nat.max_le.mpr ⟨hs, hN⟩
  have hs0 : s.level ≤ m0 := Nat.le_max_left _ _
  have hN0 : N ≤ m0 := Nat.le_max_right _ _
  let k := m - m0
  have hmk : m0 + k = m := by omega
  have hpow : 2 ^ (m - N) = 2 ^ (m0 - N) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (m + 2) = 2 ^ (m0 + 2) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  unfold tailNormAB DStep.refine
  dsimp only
  have hdiv2 : ∀ j, (2 * 2 ^ m + j) / 2 ^ (m - s.level) = (2 * 2 ^ m0 + j / 2 ^ k) / 2 ^ (m0 - s.level) := by
    intro j
    have hq : 2 ^ m = 2 ^ m0 * 2 ^ k := by rw [← Nat.pow_add, hmk]
    have h1 : (2 * 2 ^ m + j) / 2 ^ k = 2 * 2 ^ m0 + j / 2 ^ k := by
      rw [hq]
      have : 2 * (2 ^ m0 * 2 ^ k) = (2 * 2 ^ m0) * 2 ^ k := by grind
      rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (Q.pow2_pos k), Nat.add_comm]
    rw [← h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have hdiv3 : ∀ j, (3 * 2 ^ m + j) / 2 ^ (m - s.level) = (3 * 2 ^ m0 + j / 2 ^ k) / 2 ^ (m0 - s.level) := by
    intro j
    have hq : 2 ^ m = 2 ^ m0 * 2 ^ k := by rw [← Nat.pow_add, hmk]
    have h1 : (3 * 2 ^ m + j) / 2 ^ k = 3 * 2 ^ m0 + j / 2 ^ k := by
      rw [hq]
      have : 3 * (2 ^ m0 * 2 ^ k) = (3 * 2 ^ m0) * 2 ^ k := by grind
      rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (Q.pow2_pos k), Nat.add_comm]
    rw [← h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  have hsum2 : sumN (2 ^ (m - N)) (fun j => Q.abs (s.val ((2 * 2 ^ m + j) / 2 ^ (m - s.level))))
      = Q.ofNat (2 ^ k) * sumN (2 ^ (m0 - N)) (fun j => Q.abs (s.val ((2 * 2 ^ m0 + j) / 2 ^ (m0 - s.level)))) := by
    rw [sumN_congr (fun j _ => by rw [hdiv2 j]), hpow]
    exact sumN_refine (2 ^ (m0 - N)) k (fun j => Q.abs (s.val ((2 * 2 ^ m0 + j) / 2 ^ (m0 - s.level))))
  have hsum3 : sumN (2 ^ (m - N)) (fun j => Q.abs (s.val ((3 * 2 ^ m + j) / 2 ^ (m - s.level))))
      = Q.ofNat (2 ^ k) * sumN (2 ^ (m0 - N)) (fun j => Q.abs (s.val ((3 * 2 ^ m0 + j) / 2 ^ (m0 - s.level)))) := by
    rw [sumN_congr (fun j _ => by rw [hdiv3 j]), hpow]
    exact sumN_refine (2 ^ (m0 - N)) k (fun j => Q.abs (s.val ((3 * 2 ^ m0 + j) / 2 ^ (m0 - s.level))))
  symm
  rw [hsum2, hsum3, ← Q.left_distrib, Q.mul_comm (Q.ofNat (2 ^ k)), Q.mul_assoc]
  congr 1
  have hmk' : Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
      = Q.mk 1 (2 ^ (m0 + 2) * 2 ^ k) (Nat.mul_pos (Q.pow2_pos _) (Q.pow2_pos _)) :=
    Q_mk_congr rfl hpow2 _ _
  rw [hmk']
  exact Q_ofNat_mul_inv (2 ^ k) (2 ^ (m0 + 2)) (Q.pow2_pos _) (Q.pow2_pos _)

theorem tailNormA_le_l1norm (N : Nat) (s : DStep) : tailNormA N s ≤ s.l1norm := by
  let m := Nat.max s.level N
  have hs : s.level ≤ m := Nat.le_max_left _ _
  have hN : N ≤ m := Nat.le_max_right _ _
  rw [tailNormA_eq_at_level hs hN]
  have hrs_norm : s.l1norm = (s.refine (m - s.level)).l1norm := (DStep.l1norm_refine _ s).symm
  rw [hrs_norm, l1norm_eq_of_level (show (s.refine (m - s.level)).level = m by show s.level + (m - s.level) = m; omega)]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  let q := 2 ^ m
  have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [h4, sumN_split4 q]
  have hcut : 2 ^ (m - N) ≤ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : q = 2 ^ (m - N) + (q - 2 ^ (m - N)) := by omega
  have hA_ge : sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * q + j)))
      ≤ sumN q (fun j => Q.abs ((s.refine (m - s.level)).val (2 * q + j))) := by
    have hsp := sumN_append (2 ^ (m - N)) (q - 2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * q + j)))
    rw [← hsplit] at hsp; rw [hsp]
    exact Q_le_add_of_nonneg_right (sumN_nonneg fun _ _ => Q.abs_nonneg _)
  have hS0 := sumN_nonneg (n := 2 * q) (f := fun i => Q.abs ((s.refine (m - s.level)).val i)) (fun _ _ => Q.abs_nonneg _)
  have hSB := sumN_nonneg (n := q) (f := fun j => Q.abs ((s.refine (m - s.level)).val (3 * q + j))) (fun _ _ => Q.abs_nonneg _)
  have h1 := Q.add_le_add hS0 hA_ge
  rw [Q.zero_add] at h1
  exact Q.le_trans h1 (Q_le_add_of_nonneg_right hSB)

theorem tailNormAB_le_l1norm (N : Nat) (s : DStep) : tailNormAB N s ≤ s.l1norm := by
  let m := Nat.max s.level N
  have hs : s.level ≤ m := Nat.le_max_left _ _
  have hN : N ≤ m := Nat.le_max_right _ _
  rw [tailNormAB_eq_at_level hs hN]
  have hrs_norm : s.l1norm = (s.refine (m - s.level)).l1norm := (DStep.l1norm_refine _ s).symm
  rw [hrs_norm, l1norm_eq_of_level (show (s.refine (m - s.level)).level = m by show s.level + (m - s.level) = m; omega)]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  let q := 2 ^ m
  have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  rw [h4, sumN_split4 q]
  have hcut : 2 ^ (m - N) ≤ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : q = 2 ^ (m - N) + (q - 2 ^ (m - N)) := by omega
  have hA_ge : sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * q + j)))
      ≤ sumN q (fun j => Q.abs ((s.refine (m - s.level)).val (2 * q + j))) := by
    have hsp := sumN_append (2 ^ (m - N)) (q - 2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * q + j)))
    rw [← hsplit] at hsp; rw [hsp]
    exact Q_le_add_of_nonneg_right (sumN_nonneg fun _ _ => Q.abs_nonneg _)
  have hB_ge : sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (3 * q + j)))
      ≤ sumN q (fun j => Q.abs ((s.refine (m - s.level)).val (3 * q + j))) := by
    have hsp := sumN_append (2 ^ (m - N)) (q - 2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (3 * q + j)))
    rw [← hsplit] at hsp; rw [hsp]
    exact Q_le_add_of_nonneg_right (sumN_nonneg fun _ _ => Q.abs_nonneg _)
  have hS0 := sumN_nonneg (n := 2 * q) (f := fun i => Q.abs ((s.refine (m - s.level)).val i)) (fun _ _ => Q.abs_nonneg _)
  have h1 := Q.add_le_add hS0 hA_ge
  rw [Q.zero_add] at h1
  exact Q.add_le_add h1 hB_ge

theorem tailNormA_add_le (N : Nat) (a b : DStep) :
    tailNormA N (a.add b) ≤ tailNormA N a + tailNormA N b := by
  let m := Nat.max (Nat.max a.level b.level) N
  have ha : a.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hb : b.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN : N ≤ m := Nat.le_max_right _ _
  have hab : (a.add b).level ≤ m := Nat.le_max_left _ _
  rw [tailNormA_eq_at_level hab hN, tailNormA_eq_at_level ha hN, tailNormA_eq_at_level hb hN, ← Q.right_distrib]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  rw [← sumN_add]
  apply sumN_le; intro j _
  have hadd_ref : ((a.add b).refine (m - (a.add b).level)).val (2 * 2 ^ m + j)
      = (a.refine (m - a.level)).val (2 * 2 ^ m + j) + (b.refine (m - b.level)).val (2 * 2 ^ m + j) := by
    unfold DStep.refine DStep.add; dsimp only
    have h1 : a.level ≤ Nat.max a.level b.level := Nat.le_max_left _ _
    have h2 : b.level ≤ Nat.max a.level b.level := Nat.le_max_right _ _
    have h3 : Nat.max a.level b.level ≤ m := Nat.le_max_left _ _
    have d1 : ((2 * 2 ^ m + j) / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - a.level)
        = (2 * 2 ^ m + j) / 2 ^ (m - a.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d2 : ((2 * 2 ^ m + j) / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - b.level)
        = (2 * 2 ^ m + j) / 2 ^ (m - b.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [d1, d2]
  rw [hadd_ref]
  exact Q.abs_add_le _ _

theorem tailNormAB_sub_triangle (N : Nat) (a b : DStep) :
    tailNormAB N a ≤ tailNormAB N (a.sub b) + tailNormAB N b := by
  let m := Nat.max (Nat.max a.level b.level) N
  have ha : a.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hb : b.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN : N ≤ m := Nat.le_max_right _ _
  have hab : (a.sub b).level ≤ m := Nat.le_max_left _ _
  rw [tailNormAB_eq_at_level ha hN, tailNormAB_eq_at_level hab hN, tailNormAB_eq_at_level hb hN, ← Q.right_distrib]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  have hsub_ref : ∀ u, ((a.sub b).refine (m - (a.sub b).level)).val u
      = (a.refine (m - a.level)).val u - (b.refine (m - b.level)).val u := by
    intro u; unfold DStep.refine DStep.sub DStep.add DStep.neg; dsimp only
    have h1 : a.level ≤ Nat.max a.level b.level := Nat.le_max_left _ _
    have h2 : b.level ≤ Nat.max a.level b.level := Nat.le_max_right _ _
    have h3 : Nat.max a.level b.level ≤ m := Nat.le_max_left _ _
    have d1 : (u / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - a.level) = u / 2 ^ (m - a.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d2 : (u / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - b.level) = u / 2 ^ (m - b.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [d1, d2, ← Q.sub_eq_add_neg]
  have hrearr : ∀ x₁ y₁ x₂ y₂ : Q, (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) := fun x₁ y₁ x₂ y₂ => by
    rw [Q.add_assoc x₁, ← Q.add_assoc y₁, Q.add_comm y₁ x₂, Q.add_assoc x₂, ← Q.add_assoc x₁]
  rw [hrearr]
  have hpartA : sumN (2 ^ (m - N)) (fun j => Q.abs ((a.refine (m - a.level)).val (2 * 2 ^ m + j)))
      ≤ sumN (2 ^ (m - N)) (fun j => Q.abs (((a.sub b).refine (m - (a.sub b).level)).val (2 * 2 ^ m + j)))
        + sumN (2 ^ (m - N)) (fun j => Q.abs ((b.refine (m - b.level)).val (2 * 2 ^ m + j))) := by
    rw [← sumN_add]
    apply sumN_le; intro j _
    rw [hsub_ref]
    have heq : (a.refine (m - a.level)).val (2 * 2 ^ m + j)
        = ((a.refine (m - a.level)).val (2 * 2 ^ m + j) - (b.refine (m - b.level)).val (2 * 2 ^ m + j))
          + (b.refine (m - b.level)).val (2 * 2 ^ m + j) := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(b.refine _).val _), Q.add_neg_cancel, Q.add_zero]
    have htri := Q.abs_add_le ((a.refine (m - a.level)).val (2 * 2 ^ m + j) - (b.refine (m - b.level)).val (2 * 2 ^ m + j))
      ((b.refine (m - b.level)).val (2 * 2 ^ m + j))
    rwa [← heq] at htri
  have hpartB : sumN (2 ^ (m - N)) (fun j => Q.abs ((a.refine (m - a.level)).val (3 * 2 ^ m + j)))
      ≤ sumN (2 ^ (m - N)) (fun j => Q.abs (((a.sub b).refine (m - (a.sub b).level)).val (3 * 2 ^ m + j)))
        + sumN (2 ^ (m - N)) (fun j => Q.abs ((b.refine (m - b.level)).val (3 * 2 ^ m + j))) := by
    rw [← sumN_add]
    apply sumN_le; intro j _
    rw [hsub_ref]
    have heq : (a.refine (m - a.level)).val (3 * 2 ^ m + j)
        = ((a.refine (m - a.level)).val (3 * 2 ^ m + j) - (b.refine (m - b.level)).val (3 * 2 ^ m + j))
          + (b.refine (m - b.level)).val (3 * 2 ^ m + j) := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(b.refine _).val _), Q.add_neg_cancel, Q.add_zero]
    have htri := Q.abs_add_le ((a.refine (m - a.level)).val (3 * 2 ^ m + j) - (b.refine (m - b.level)).val (3 * 2 ^ m + j))
      ((b.refine (m - b.level)).val (3 * 2 ^ m + j))
    rwa [← heq] at htri
  exact Q.add_le_add hpartA hpartB

/-- For any fixed step function s, tailNormA N s and tailNormAB N s tend to 0 as N -> infty. -/
theorem tailNormAB_tendsto_zero (s : DStep) (ε : Q) (hε : 0 < ε) :
    ∃ N : Nat, tailNormAB N s < ε := by
  -- Bound |s.val i| by M = sumN s.size (fun i => |s.val i|) for all i < s.size
  let M := sumN s.size (fun i => Q.abs (s.val i))
  have hM_nn : 0 ≤ M := sumN_nonneg fun _ _ => Q.abs_nonneg _
  have hM_ge : ∀ i, i < s.size → Q.abs (s.val i) ≤ M := by
    suffices h : ∀ n i, i < n → Q.abs (s.val i) ≤ sumN n (fun j => Q.abs (s.val j)) from h s.size
    intro n; induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      simp only [sumN]
      by_cases hin : i < n
      · have := Q.add_le_add (ih i hin) (Q.abs_nonneg (s.val n))
        rwa [Q.add_zero] at this
      · have : i = n := by omega
        subst this
        have := Q.add_le_add (sumN_nonneg (n := i) (f := fun j => Q.abs (s.val j)) (fun _ _ => Q.abs_nonneg _)) (Q.le_refl (Q.abs (s.val i)))
        rwa [Q.zero_add] at this
  obtain ⟨N, hN⟩ := Q.exists_mul_inv_pow2_lt hM_nn hε
  refine ⟨N, ?_⟩
  let m := Nat.max s.level N
  have hs : s.level ≤ m := Nat.le_max_left _ _
  have hNm : N ≤ m := Nat.le_max_right _ _
  rw [tailNormAB_eq_at_level hs hNm]
  have hle1 : sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (2 * 2 ^ m + j)))
      ≤ Q.ofNat (2 ^ (m - N)) * M := by
    rw [← sumN_const]
    apply sumN_le; intro j hj
    unfold DStep.refine; dsimp only
    apply hM_ge
    unfold DStep.size
    have hlt_q : j < 2 ^ m := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_4q : 2 * 2 ^ m + j < 2 ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hpow : 2 ^ (m + 2) = 2 ^ (s.level + 2) * 2 ^ (m - s.level) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow] at hlt_4q
    exact (Nat.div_lt_iff_lt_mul (Q.pow2_pos _)).mpr hlt_4q
  have hle2 : sumN (2 ^ (m - N)) (fun j => Q.abs ((s.refine (m - s.level)).val (3 * 2 ^ m + j)))
      ≤ Q.ofNat (2 ^ (m - N)) * M := by
    rw [← sumN_const]
    apply sumN_le; intro j hj
    unfold DStep.refine; dsimp only
    apply hM_ge
    unfold DStep.size
    have hlt_q : j < 2 ^ m := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt_4q : 3 * 2 ^ m + j < 2 ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hpow : 2 ^ (m + 2) = 2 ^ (s.level + 2) * 2 ^ (m - s.level) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow] at hlt_4q
    exact (Nat.div_lt_iff_lt_mul (Q.pow2_pos _)).mpr hlt_4q
  have hsum := Q.mul_le_mul_of_nonneg_right (Q.add_le_add hle1 hle2) (inv_4q_nonneg m)
  have hcoeff : (Q.ofNat (2 ^ (m - N)) * M + Q.ofNat (2 ^ (m - N)) * M) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _)
      = M * Q.mk 1 (2 ^ (N + 1)) (Q.pow2_pos _) := by
    have h2 : Q.ofNat (2 ^ (m - N)) * M + Q.ofNat (2 ^ (m - N)) * M
        = Q.ofNat (2 * 2 ^ (m - N)) * M := by
      rw [← Q.right_distrib]
      congr 1
      apply Quotient.sound
      show QRaw.equiv (Q.addRaw ⟨(2 ^ (m - N) : Nat), 1, by omega⟩ ⟨(2 ^ (m - N) : Nat), 1, by omega⟩) ⟨(2 * 2 ^ (m - N) : Nat), 1, by omega⟩
      unfold QRaw.equiv Q.addRaw; dsimp; omega
    rw [h2, Q.mul_comm (Q.ofNat (2 * 2 ^ (m - N))) M, Q.mul_assoc]
    congr 1
    apply Quotient.sound
    show QRaw.equiv (Q.mulRaw ⟨(2 * 2 ^ (m - N) : Nat), 1, by omega⟩ ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩) ⟨1, 2 ^ (N + 1), Q.pow2_pos _⟩
    unfold QRaw.equiv Q.mulRaw; dsimp
    have hpow_nat : 2 * 2 ^ (m - N) * 2 ^ (N + 1) = 2 ^ (m + 2) := by
      calc 2 * 2 ^ (m - N) * 2 ^ (N + 1)
          = 2 ^ 1 * 2 ^ (m - N) * 2 ^ (N + 1) := by simp
        _ = 2 ^ (1 + (m - N) + (N + 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ = 2 ^ (m + 2) := by congr 1; omega
    have hpow_int : ((2 * 2 ^ (m - N) * 2 ^ (N + 1) : Nat) : Int) = ((2 ^ (m + 2) : Nat) : Int) :=
      congrArg (fun x : Nat => (x : Int)) hpow_nat
    simp only [Int.natCast_mul, Int.natCast_pow] at hpow_int
    grind
  rw [hcoeff] at hsum
  have hle_half : Q.mk 1 (2 ^ (N + 1)) (Q.pow2_pos _) ≤ Q.mk 1 (2 ^ N) (Q.pow2_pos _) := by
    show Q.leRaw ⟨1, 2 ^ (N + 1), Q.pow2_pos _⟩ ⟨1, 2 ^ N, Q.pow2_pos _⟩
    unfold Q.leRaw
    show (1 : Int) * ((2 ^ N : Nat) : Int) ≤ (1 : Int) * ((2 ^ (N + 1) : Nat) : Int)
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : N ≤ N + 1))
    omega
  exact Q.lt_of_le_of_lt (Q.le_trans hsum (Q.mul_le_mul_of_nonneg_left hle_half hM_nn)) hN

theorem tailNormA_tendsto_zero (s : DStep) (ε : Q) (hε : 0 < ε) :
    ∃ N : Nat, tailNormA N s < ε := by
  obtain ⟨N, hN⟩ := tailNormAB_tendsto_zero s ε hε
  refine ⟨N, Q.lt_of_le_of_lt ?_ hN⟩
  let m := Nat.max s.level N
  have hs : s.level ≤ m := Nat.le_max_left _ _
  have hNm : N ≤ m := Nat.le_max_right _ _
  rw [tailNormA_eq_at_level hs hNm, tailNormAB_eq_at_level hs hNm]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  have hnn := sumN_nonneg (n := 2 ^ (m - N)) (f := fun j => Q.abs ((s.refine (m - s.level)).val (3 * 2 ^ m + j))) (fun _ _ => Q.abs_nonneg _)
  exact Q_le_add_of_nonneg_right hnn

/-- Elementary algebraic inequality: |g| + |h| <= |g + h| + |g - h| for all g, h in Q. -/
theorem abs_add_abs_le (g h : Q) : Q.abs g + Q.abs h ≤ Q.abs (g + h) + Q.abs (g - h) := by
  have h2g : Q.ofNat 2 * Q.abs g ≤ Q.abs (g + h) + Q.abs (g - h) := by
    have heq : Q.ofNat 2 * g = (g + h) + (g - h) := by
      have htwo : Q.ofNat 2 = 1 + 1 :=
        Quotient.sound (by show QRaw.equiv ⟨2, 1, by omega⟩ (Q.addRaw ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩); unfold QRaw.equiv Q.addRaw; rfl)
      rw [htwo, Q.right_distrib, Q.one_mul, Q.sub_eq_add_neg, Q.add_assoc g h,
          Q.add_comm h (g + -h), Q.add_assoc g (-h) h, Q.add_comm (-h) h, Q.add_neg_cancel, Q.add_zero]
    have h2abs : Q.abs (Q.ofNat 2) = Q.ofNat 2 := Q.abs_eq_self_of_nonneg (by
      show Q.leRaw ⟨0, 1, by omega⟩ ⟨2, 1, by omega⟩; unfold Q.leRaw; dsimp; omega)
    rw [← h2abs, ← Q.abs_mul, heq]
    exact Q.abs_add_le _ _
  have h2h : Q.ofNat 2 * Q.abs h ≤ Q.abs (g + h) + Q.abs (g - h) := by
    have heq : Q.ofNat 2 * h = (g + h) + (-(g - h)) := by
      have htwo : Q.ofNat 2 = 1 + 1 :=
        Quotient.sound (by show QRaw.equiv ⟨2, 1, by omega⟩ (Q.addRaw ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩); unfold QRaw.equiv Q.addRaw; rfl)
      rw [htwo, Q.right_distrib, Q.one_mul, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          Q.add_comm g h, Q.add_assoc h g, ← Q.add_assoc g (-g), Q.add_neg_cancel, Q.zero_add]
    have h2abs : Q.abs (Q.ofNat 2) = Q.ofNat 2 := Q.abs_eq_self_of_nonneg (by
      show Q.leRaw ⟨0, 1, by omega⟩ ⟨2, 1, by omega⟩; unfold Q.leRaw; dsimp; omega)
    rw [← h2abs, ← Q.abs_mul, heq]
    have := Q.abs_add_le (g + h) (-(g - h))
    rwa [Q.abs_neg] at this
  have hsum := Q.add_le_add h2g h2h
  rw [← Q.left_distrib] at hsum
  have hhalf_nn : (0 : Q) ≤ Q.mk 1 2 (by omega) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨1, 2, by omega⟩; unfold Q.leRaw; dsimp; omega
  have hmul := Q.mul_le_mul_of_nonneg_left hsum hhalf_nn
  have h12 : Q.mk 1 2 (by omega) * Q.ofNat 2 = 1 :=
    Quotient.sound (by show QRaw.equiv (Q.mulRaw ⟨1, 2, by omega⟩ ⟨2, 1, by omega⟩) ⟨1, 1, by omega⟩; unfold QRaw.equiv Q.mulRaw; rfl)
  rw [← Q.mul_assoc, h12, Q.one_mul, Q.left_distrib, Q.mul_comm (Q.mk 1 2 (by omega)), Q.half_add_half] at hmul
  exact hmul

/-- Master step inequality (*): for all N <= M and any s : DStep,
    ||s||_1 <= 4 * 2^N * ||T_M(s)||_1 + 3 * tailNormAB N s. -/
theorem master_step_bound {N M : Nat} (hNM : N ≤ M) (s : DStep) :
    s.l1norm ≤ Q.ofNat (4 * 2 ^ N) * (T_trunc M s).l1norm + Q.ofNat 3 * tailNormAB N s := by
  let m := Nat.max s.level M
  have hs : s.level ≤ m := Nat.le_max_left _ _
  have hM : M ≤ m := Nat.le_max_right _ _
  have hN : N ≤ m := Nat.le_trans hNM hM
  let rs := s.refine (m - s.level)
  have hrs_lv : rs.level = m := by show s.level + (m - s.level) = m; omega
  have hrs_norm : s.l1norm = rs.l1norm := (DStep.l1norm_refine _ s).symm
  let q := 2 ^ m
  let cut := 2 ^ (m - N)
  have hcut_le : cut ≤ q := Nat.pow_le_pow_right (by omega) (by omega)
  have hinv := inv_4q_nonneg m
  -- Decompose ||T_M(s)||_1 into T0, TA, TB
  let T0 := sumN (2 * q) (fun i => Q.abs (rs.val i + Q.ofNat 3 * intDiff rs))
  let TA := sumN q (fun j => Q.abs (rs.val (2 * q + j) + rs.val (3 * q + j)))
  let TB := sumN q (fun j => Q.abs (wTrunc M m j * (rs.val (2 * q + j) - rs.val (3 * q + j))))
  have hTM_eq : (T_trunc M s).l1norm = (T0 + TA + TB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    have hlv : (T_trunc M s).level = m := rfl
    rw [l1norm_eq_of_level hlv]
    congr 1
    have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [h4, sumN_split4 q]
    congr 1
    · congr 1
      · apply sumN_congr; intro i hi
        change Q.abs (if i < 2 * q then rs.val i + Q.ofNat 3 * intDiff rs else _) = _
        simp only [hi, ↓reduceIte]
      · apply sumN_congr; intro j hj
        change Q.abs (if 2 * q + j < 2 * q then _ else if 2 * q + j < 3 * q then rs.val (2 * q + j) + rs.val (2 * q + j + q) else _) = _
        have h1 : ¬ 2 * q + j < 2 * q := by omega
        have h2 : 2 * q + j < 3 * q := by omega
        have h3 : 2 * q + j + q = 3 * q + j := by omega
        simp only [h1, h2, ↓reduceIte, h3]
    · apply sumN_congr; intro j hj
      change Q.abs (if 3 * q + j < 2 * q then _ else if 3 * q + j < 3 * q then _ else wTrunc M m (3 * q + j - 3 * q) * (rs.val (3 * q + j - q) - rs.val (3 * q + j))) = _
      have h1 : ¬ 3 * q + j < 2 * q := by omega
      have h2 : ¬ 3 * q + j < 3 * q := by omega
      have h3 : 3 * q + j - 3 * q = j := by omega
      have h4' : 3 * q + j - q = 2 * q + j := by omega
      simp only [h1, h2, ↓reduceIte, h3, h4']
  -- Decompose ||rs||_1 into S0, SA, SB
  let S0 := sumN (2 * q) (fun i => Q.abs (rs.val i))
  let SA := sumN q (fun j => Q.abs (rs.val (2 * q + j)))
  let SB := sumN q (fun j => Q.abs (rs.val (3 * q + j)))
  have hrs_eq : rs.l1norm = (S0 + SA + SB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := by
    rw [l1norm_eq_of_level hrs_lv]
    congr 1
    have h4 : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [h4, sumN_split4 q]
  -- Step 1: Bound SA + SB on E_N by 2^N * (TA + TB)
  let tailAB_sum := sumN cut (fun j => Q.abs (rs.val (2 * q + j))) + sumN cut (fun j => Q.abs (rs.val (3 * q + j)))
  have hSAB_le : SA + SB ≤ Q.ofNat (2 ^ N) * (TA + TB) + tailAB_sum := by
    have hq_split : q = cut + (q - cut) := by omega
    have hSA_sp : SA = sumN cut (fun j => Q.abs (rs.val (2 * q + j))) + sumN (q - cut) (fun j => Q.abs (rs.val (2 * q + (cut + j)))) := by
      have hsp := sumN_append cut (q - cut) (fun j => Q.abs (rs.val (2 * q + j)))
      rwa [← hq_split] at hsp
    have hSB_sp : SB = sumN cut (fun j => Q.abs (rs.val (3 * q + j))) + sumN (q - cut) (fun j => Q.abs (rs.val (3 * q + (cut + j)))) := by
      have hsp := sumN_append cut (q - cut) (fun j => Q.abs (rs.val (3 * q + j)))
      rwa [← hq_split] at hsp
    have hEN_le : sumN (q - cut) (fun j => Q.abs (rs.val (2 * q + (cut + j))))
        + sumN (q - cut) (fun j => Q.abs (rs.val (3 * q + (cut + j))))
        ≤ Q.ofNat (2 ^ N) * (TA + TB) := by
      have hTA_ge : sumN (q - cut) (fun j => Q.abs (rs.val (2 * q + (cut + j)) + rs.val (3 * q + (cut + j)))) ≤ TA := by
        have hsp := sumN_append cut (q - cut) (fun j => Q.abs (rs.val (2 * q + j) + rs.val (3 * q + j)))
        rw [← hq_split] at hsp
        change _ ≤ sumN q (fun j => Q.abs (rs.val (2 * q + j) + rs.val (3 * q + j)))
        rw [hsp]
        exact Q_le_add_of_nonneg_left (sumN_nonneg fun _ _ => Q.abs_nonneg _)
      have hTB_ge : sumN (q - cut) (fun j => Q.abs (wTrunc M m (cut + j) * (rs.val (2 * q + (cut + j)) - rs.val (3 * q + (cut + j))))) ≤ TB := by
        have hsp := sumN_append cut (q - cut) (fun j => Q.abs (wTrunc M m j * (rs.val (2 * q + j) - rs.val (3 * q + j))))
        rw [← hq_split] at hsp
        change _ ≤ sumN q (fun j => Q.abs (wTrunc M m j * (rs.val (2 * q + j) - rs.val (3 * q + j))))
        rw [hsp]
        exact Q_le_add_of_nonneg_left (sumN_nonneg fun _ _ => Q.abs_nonneg _)
      have hpow_nn : (0 : Q) ≤ Q.ofNat (2 ^ N) := by
        show Q.leRaw ⟨0, 1, by omega⟩ ⟨(2 ^ N : Nat), 1, by omega⟩
        unfold Q.leRaw; show (0 : Int) * 1 ≤ ((2 ^ N : Nat) : Int) * 1
        have := Int.natCast_nonneg (2 ^ N); omega
      have h1le : (1 : Q) ≤ Q.ofNat (2 ^ N) := by
        show Q.leRaw ⟨1, 1, by omega⟩ ⟨(2 ^ N : Nat), 1, by omega⟩
        unfold Q.leRaw; show (1 : Int) * 1 ≤ ((2 ^ N : Nat) : Int) * 1
        have := Int.ofNat_le.mpr (Q.pow2_pos N); omega
      have hcell : sumN (q - cut) (fun j => Q.abs (rs.val (2 * q + (cut + j))))
          + sumN (q - cut) (fun j => Q.abs (rs.val (3 * q + (cut + j))))
          ≤ Q.ofNat (2 ^ N) * (sumN (q - cut) (fun j => Q.abs (rs.val (2 * q + (cut + j)) + rs.val (3 * q + (cut + j))))
            + sumN (q - cut) (fun j => Q.abs (wTrunc M m (cut + j) * (rs.val (2 * q + (cut + j)) - rs.val (3 * q + (cut + j)))))) := by
        rw [← sumN_add, ← sumN_add, ← sumN_mul_left]
        apply sumN_le; intro j _
        rw [Q.left_distrib, Q.abs_mul, Q.abs_eq_self_of_nonneg (wTrunc_nonneg _ _ _), ← Q.mul_assoc]
        have hge : cut ≤ cut + j := by omega
        have hw_eq : wTrunc M m (cut + j) = wTrunc N m (cut + j) := (wTrunc_eq_on_EN hNM hM hge).symm
        have hw_ge : Q.mk 1 (2 ^ N) (Q.pow2_pos N) ≤ wTrunc M m (cut + j) := by
          rw [hw_eq]; exact wTrunc_ge_inv_pow2 hN hge
        have h2w : 1 ≤ Q.ofNat (2 ^ N) * wTrunc M m (cut + j) := by
          have h1 := Q.mul_le_mul_of_nonneg_left hw_ge hpow_nn
          have hprod : Q.ofNat (2 ^ N) * Q.mk 1 (2 ^ N) (Q.pow2_pos N) = 1 :=
            Quotient.sound (by
              show QRaw.equiv (Q.mulRaw ⟨(2 ^ N : Nat), 1, by omega⟩ ⟨1, 2 ^ N, Q.pow2_pos N⟩) ⟨1, 1, by omega⟩
              unfold QRaw.equiv Q.mulRaw; dsimp; grind)
          rwa [hprod] at h1
        have t1 : Q.abs (rs.val (2 * q + (cut + j)) + rs.val (3 * q + (cut + j)))
            ≤ Q.ofNat (2 ^ N) * Q.abs (rs.val (2 * q + (cut + j)) + rs.val (3 * q + (cut + j))) := by
          have := Q.mul_le_mul_of_nonneg_right h1le (Q.abs_nonneg (rs.val (2 * q + (cut + j)) + rs.val (3 * q + (cut + j))))
          rwa [Q.one_mul] at this
        have t2 : Q.abs (rs.val (2 * q + (cut + j)) - rs.val (3 * q + (cut + j)))
            ≤ Q.ofNat (2 ^ N) * wTrunc M m (cut + j) * Q.abs (rs.val (2 * q + (cut + j)) - rs.val (3 * q + (cut + j))) := by
          have := Q.mul_le_mul_of_nonneg_right h2w (Q.abs_nonneg (rs.val (2 * q + (cut + j)) - rs.val (3 * q + (cut + j))))
          rwa [Q.one_mul] at this
        exact Q.le_trans (abs_add_abs_le _ _) (Q.add_le_add t1 t2)
      exact Q.le_trans hcell (Q.mul_le_mul_of_nonneg_left (Q.add_le_add hTA_ge hTB_ge) hpow_nn)
    rw [hSA_sp, hSB_sp]
    have hrearr : ∀ x₁ y₁ x₂ y₂ : Q, (x₁ + y₁) + (x₂ + y₂) = (y₁ + y₂) + (x₁ + x₂) := fun x₁ y₁ x₂ y₂ => by
      rw [Q.add_assoc x₁, ← Q.add_assoc y₁, Q.add_comm y₁ x₂, Q.add_assoc x₂, ← Q.add_assoc x₁, Q.add_comm (x₁ + x₂)]
    rw [hrearr]
    exact Q.add_le_add hEN_le (Q.le_refl tailAB_sum)
  -- Step 2: Bound S0 <= T0 + (3/2) * (SA + SB)
  have hS0_le : S0 ≤ T0 + Q.mk 3 2 (by omega) * (SA + SB) := by
    have h1 : S0 ≤ T0 + Q.ofNat (2 * q) * (Q.ofNat 3 * Q.abs (intDiff rs)) := by
      unfold S0 T0
      rw [← sumN_const (2 * q) (Q.ofNat 3 * Q.abs (intDiff rs)), ← sumN_add]
      apply sumN_le; intro i _
      have heq : rs.val i = (rs.val i + Q.ofNat 3 * intDiff rs) + (-(Q.ofNat 3 * intDiff rs)) := by
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have htri := Q.abs_add_le (rs.val i + Q.ofNat 3 * intDiff rs) (-(Q.ofNat 3 * intDiff rs))
      rw [← heq, Q.abs_neg, Q.abs_mul] at htri
      have h3abs : Q.abs (Q.ofNat 3) = Q.ofNat 3 := Q.abs_eq_self_of_nonneg (by
        show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega)
      rwa [h3abs] at htri
    have hint := abs_intDiff_le rs
    have hrs_size : rs.size = 2 ^ (m + 2) := by unfold DStep.size; rw [hrs_lv]
    have hmk_rs : Q.mk 1 rs.size rs.size_pos = Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) := Q_mk_congr rfl hrs_size _ _
    rw [hmk_rs, hrs_lv] at hint
    have h2q3_nn : (0 : Q) ≤ Q.ofNat (2 * q) * Q.ofNat 3 := by
      have h1' : (0 : Q) ≤ Q.ofNat (2 * q) := by
        show Q.leRaw ⟨0, 1, by omega⟩ ⟨(2 * q : Nat), 1, by omega⟩
        unfold Q.leRaw; show (0 : Int) * 1 ≤ ((2 * q : Nat) : Int) * 1
        have := Int.natCast_nonneg (2 * q); omega
      have h2' : (0 : Q) ≤ Q.ofNat 3 := by show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
      have := Q.mul_le_mul_of_nonneg_left h2' h1'; rwa [Q.mul_zero] at this
    have hmul := Q.mul_le_mul_of_nonneg_left hint h2q3_nn
    have hq_eq : Q.ofNat (2 * q) * Q.ofNat 3 * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _) = Q.mk 3 2 (by omega) := by
      apply Quotient.sound
      show QRaw.equiv (Q.mulRaw (Q.mulRaw ⟨(2 * q : Nat), 1, by omega⟩ ⟨3, 1, by omega⟩) ⟨1, 2 ^ (m + 2), Q.pow2_pos _⟩) ⟨3, 2, by omega⟩
      unfold QRaw.equiv Q.mulRaw; dsimp
      have h4 : (2 ^ (m + 2) : Int) = 4 * (q : Int) := by
        have : 2 ^ (m + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        have := congrArg (fun x : Nat => (x : Int)) this; simpa using this
      rw [h4]; grind
    have hsimp : (Q.ofNat (2 * q) * Q.ofNat 3) * ((SA + SB) * Q.mk 1 (2 ^ (m + 2)) (Q.pow2_pos _))
        = Q.mk 3 2 (by omega) * (SA + SB) := by
      rw [Q.mul_comm (SA + SB), ← Q.mul_assoc, hq_eq]
    rw [hsimp, Q.mul_assoc] at hmul
    exact Q.le_trans h1 (Q.add_le_add (Q.le_refl T0) hmul)
  -- Step 3: Combine S0 + SA + SB <= T0 + 3 * (SA + SB) <= 4 * 2^N * (T0 + TA + TB) + 3 * tailAB_sum
  have hS012 : S0 + SA + SB ≤ T0 + Q.ofNat 3 * (SA + SB) := by
    rw [Q.add_assoc S0 SA SB]
    have hcomb := Q.add_le_add hS0_le (Q.le_refl (SA + SB))
    rw [Q.add_assoc T0] at hcomb
    have h52 : Q.mk 3 2 (by omega) * (SA + SB) + (SA + SB) ≤ Q.ofNat 3 * (SA + SB) := by
      have heq : Q.mk 3 2 (by omega) * (SA + SB) + (SA + SB) = Q.mk 5 2 (by omega) * (SA + SB) := by
        have h1 : Q.mk 3 2 (by omega) + 1 = Q.mk 5 2 (by omega) :=
          Quotient.sound (by show QRaw.equiv (Q.addRaw ⟨3, 2, by omega⟩ ⟨1, 1, by omega⟩) ⟨5, 2, by omega⟩; unfold QRaw.equiv Q.addRaw; rfl)
        rw [← h1, Q.right_distrib, Q.one_mul]
      rw [heq]
      have h52_le_3 : Q.mk 5 2 (by omega) ≤ Q.ofNat 3 := by
        show Q.leRaw ⟨5, 2, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
      have hSAB_nn : 0 ≤ SA + SB := by
        have := Q.add_le_add (sumN_nonneg (n := q) (f := fun j => Q.abs (rs.val (2 * q + j))) (fun _ _ => Q.abs_nonneg _))
          (sumN_nonneg (n := q) (f := fun j => Q.abs (rs.val (3 * q + j))) (fun _ _ => Q.abs_nonneg _))
        rwa [Q.add_zero] at this
      exact Q.mul_le_mul_of_nonneg_right h52_le_3 hSAB_nn
    exact Q.le_trans hcomb (Q.add_le_add (Q.le_refl T0) h52)
  have h3nn : (0 : Q) ≤ Q.ofNat 3 := by show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
  have hstep3 := Q.le_trans hS012 (Q.add_le_add (Q.le_refl T0) (Q.mul_le_mul_of_nonneg_left hSAB_le h3nn))
  rw [Q.left_distrib (Q.ofNat 3), ← Q.add_assoc T0] at hstep3
  have hT_le : T0 + Q.ofNat 3 * (Q.ofNat (2 ^ N) * (TA + TB)) ≤ Q.ofNat (4 * 2 ^ N) * (T0 + TA + TB) := by
    have hT0_nn : 0 ≤ T0 := sumN_nonneg fun _ _ => Q.abs_nonneg _
    have hTAB_nn : 0 ≤ TA + TB := by
      have := Q.add_le_add (sumN_nonneg (n := q) (f := fun j => Q.abs (rs.val (2 * q + j) + rs.val (3 * q + j))) (fun _ _ => Q.abs_nonneg _))
        (sumN_nonneg (n := q) (f := fun j => Q.abs (wTrunc M m j * (rs.val (2 * q + j) - rs.val (3 * q + j)))) (fun _ _ => Q.abs_nonneg _))
      rwa [Q.add_zero] at this
    have h1_le : (1 : Q) ≤ Q.ofNat (4 * 2 ^ N) := by
      show Q.leRaw ⟨1, 1, by omega⟩ ⟨(4 * 2 ^ N : Nat), 1, by omega⟩
      unfold Q.leRaw; show (1 : Int) * 1 ≤ ((4 * 2 ^ N : Nat) : Int) * 1
      have := Int.ofNat_le.mpr (Nat.mul_pos (by omega : 0 < 4) (Q.pow2_pos N)); omega
    have h3_le : Q.ofNat 3 * Q.ofNat (2 ^ N) ≤ Q.ofNat (4 * 2 ^ N) := by
      show Q.leRaw (Q.mulRaw ⟨3, 1, by omega⟩ ⟨(2 ^ N : Nat), 1, by omega⟩) ⟨(4 * 2 ^ N : Nat), 1, by omega⟩
      unfold Q.leRaw Q.mulRaw
      show (3 : Int) * ((2 ^ N : Nat) : Int) * 1 ≤ ((4 * 2 ^ N : Nat) : Int) * (1 * 1)
      rw [Int.natCast_mul]; have := Int.natCast_nonneg (2 ^ N); omega
    rw [Q.add_assoc T0 TA TB, Q.left_distrib (Q.ofNat (4 * 2 ^ N)) T0 (TA + TB), ← Q.mul_assoc (Q.ofNat 3)]
    have c1 : T0 ≤ Q.ofNat (4 * 2 ^ N) * T0 := by
      have := Q.mul_le_mul_of_nonneg_right h1_le hT0_nn; rwa [Q.one_mul] at this
    have c2 := Q.mul_le_mul_of_nonneg_right h3_le hTAB_nn
    exact Q.add_le_add c1 c2
  have hfinal := Q.le_trans hstep3 (Q.add_le_add hT_le (Q.le_refl _))
  rw [hrs_norm, hrs_eq, hTM_eq, tailNormAB_eq_at_level hs hN]
  have hmul_inv := Q.mul_le_mul_of_nonneg_right hfinal hinv
  rw [Q.right_distrib (Q.ofNat (4 * 2 ^ N) * (T0 + TA + TB)),
      Q.mul_assoc (Q.ofNat (4 * 2 ^ N)), Q.mul_assoc (Q.ofNat 3)] at hmul_inv
  exact hmul_inv

/-- T is injective on L_1[0, 1]. -/
theorem T_injective : Function.Injective T := by
  intro x y hxy
  apply L1.norm_sub_le_of_eq_zero
  intro ε hε
  -- By linearity of T, T (x - y) = 0; work directly on representatives a, b!
  have hTdiff : L1.norm (T (x - y)) = Real.zero := by
    have hadd := T_boundedLinear.1 (x - y) y
    have hsub_add : (x - y) + y = x :=
      Quotient.inductionOn₂ x y fun a b => Quotient.sound fun δ hδ => ⟨0, fun n _ => by
        show ((((a.seq n).sub (b.seq n)).add (b.seq n)).sub (a.seq n)).l1norm < δ
        let m := Nat.max (a.seq n).level (b.seq n).level
        have hlv : ((((a.seq n).sub (b.seq n)).add (b.seq n)).sub (a.seq n)).level = m := by
          show Nat.max (Nat.max (Nat.max (a.seq n).level (b.seq n).level) (b.seq n).level) (a.seq n).level = m
          change max (max (max (a.seq n).level (b.seq n).level) (b.seq n).level) (a.seq n).level = max (a.seq n).level (b.seq n).level; omega
        rw [l1norm_eq_of_level hlv]
        suffices h0 : ∀ i, i < 2 ^ (m + 2) → ((((a.seq n).sub (b.seq n)).add (b.seq n)).sub (a.seq n)).val i = 0 by
          rw [sumN_congr (fun i hi => by rw [h0 i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]; exact hδ
        intro i _
        unfold DStep.sub DStep.add DStep.neg; dsimp only
        have hm1 : Nat.max (a.seq n).level (b.seq n).level = m := rfl
        have hm2 : Nat.max m (b.seq n).level = m := by change max (max (a.seq n).level (b.seq n).level) (b.seq n).level = max (a.seq n).level (b.seq n).level; omega
        have hm3 : Nat.max m (a.seq n).level = m := by change max (max (a.seq n).level (b.seq n).level) (a.seq n).level = max (a.seq n).level (b.seq n).level; omega
        simp only [hm1, hm2, hm3, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        rw [Q.add_assoc ((a.seq n).val _), Q.add_comm (-(b.seq n).val _) ((b.seq n).val _),
            Q.add_neg_cancel, Q.add_zero, Q.add_neg_cancel]⟩
    rw [hsub_add, hxy] at hadd
    -- T (x - y) + T y = T y => T (x - y) = 0
    have h0 : T (x - y) = 0 := by
      have hcancel : ∀ u v : L1, u + v = v → u = 0 := fun u v huv => by
        rw [← L1.norm_sub_eq_zero_iff]
        have heq : u - 0 = (u + v) - v :=
          Quotient.inductionOn₂ u v fun a b => Quotient.sound fun δ hδ => ⟨0, fun n _ => by
            show (((a.seq n).sub DStep.zero).sub (((a.seq n).add (b.seq n)).sub (b.seq n))).l1norm < δ
            let m := Nat.max (a.seq n).level (b.seq n).level
            have hlv : (((a.seq n).sub DStep.zero).sub (((a.seq n).add (b.seq n)).sub (b.seq n))).level = m := by
              show Nat.max (Nat.max (a.seq n).level 0) (Nat.max (Nat.max (a.seq n).level (b.seq n).level) (b.seq n).level) = m
              change max (max (a.seq n).level 0) (max (max (a.seq n).level (b.seq n).level) (b.seq n).level) = max (a.seq n).level (b.seq n).level; omega
            rw [l1norm_eq_of_level hlv]
            suffices h0 : ∀ i, i < 2 ^ (m + 2) → (((a.seq n).sub DStep.zero).sub (((a.seq n).add (b.seq n)).sub (b.seq n))).val i = 0 by
              rw [sumN_congr (fun i hi => by rw [h0 i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]; exact hδ
            intro i _
            unfold DStep.sub DStep.add DStep.neg DStep.zero; dsimp only
            have hm1 : Nat.max (a.seq n).level 0 = (a.seq n).level := by change max _ 0 = _; omega
            have hm2 : Nat.max (a.seq n).level (b.seq n).level = m := rfl
            have hm3 : Nat.max m (b.seq n).level = m := by change max (max _ _) _ = max _ _; omega
            have hm4 : Nat.max (a.seq n).level m = m := by change max _ (max _ _) = max _ _; omega
            simp only [hm1, hm2, hm3, hm4, Nat.sub_self, Nat.pow_zero, Nat.div_one]
            have hneg0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
            rw [hneg0, Q.add_zero, Q.add_assoc ((a.seq n).val _), Q.add_neg_cancel, Q.add_zero, Q.add_neg_cancel]⟩
        rw [heq, huv, L1.norm_sub_eq_zero_iff]
      exact hcancel (T (x - y)) (T y) hadd.symm
    rw [h0]
    show L1.norm (L1.ofStep DStep.zero) = Real.zero
    rw [L1.norm_ofStep, DStep.l1norm_zero]; rfl
  -- Now let z = x - y, we have norm (T z) = 0, prove norm z <= ofQ ε
  generalize hz : x - y = z at hTdiff ⊢
  revert hTdiff
  exact Quotient.inductionOn z fun a hTa => by
    have hTa_zero : ∀ δ : Q, 0 < δ → ∃ K : Nat, ∀ n : Nat, K ≤ n → (T_trunc n (a.seq n)).l1norm < δ := by
      intro δ hδ
      have heq : RealEquiv (L1.normRaw (TRaw a)) ⟨fun _ => 0, _⟩ := Quotient.exact hTa
      obtain ⟨K, hK⟩ := heq δ hδ
      refine ⟨K, fun n hn => ?_⟩
      have h1 := hK n hn
      unfold L1.normRaw TRaw at h1; dsimp at h1
      have hneg0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
      rw [Q.sub_eq_add_neg, hneg0, Q.add_zero, Q.abs_eq_self_of_nonneg (DStep.l1norm_nonneg _)] at h1
      exact h1
    intro δ hδ
    have hε3 : 0 < ε * Q.mk 1 9 (by omega) :=
      Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 9, by omega⟩; unfold Q.ltRaw; dsimp; omega)
    obtain ⟨K₁, hK₁⟩ := a.cauchy _ hε3
    obtain ⟨N, hN⟩ := tailNormAB_tendsto_zero (a.seq K₁) _ hε3
    have hεN : 0 < ε * Q.mk 1 (3 * (4 * 2 ^ N)) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Q.pow2_pos N))) :=
      Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, _, _⟩; unfold Q.ltRaw; dsimp; omega)
    obtain ⟨K₂, hK₂⟩ := hTa_zero _ hεN
    refine ⟨Nat.max K₁ (Nat.max K₂ N), fun n hn => ?_⟩
    have hn1 : K₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : K₂ ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hnN : N ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
    show (a.seq n).l1norm ≤ ε + δ
    have hm := master_step_bound hnN (a.seq n)
    have htail_tri := tailNormAB_sub_triangle N (a.seq n) (a.seq K₁)
    have htail_diff := tailNormAB_le_l1norm N ((a.seq n).sub (a.seq K₁))
    have h3nn : (0 : Q) ≤ Q.ofNat 3 := by show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
    have h4N_pos : (0 : Q) < Q.ofNat (4 * 2 ^ N) := by
      show Q.ltRaw ⟨0, 1, by omega⟩ ⟨(4 * 2 ^ N : Nat), 1, by omega⟩
      unfold Q.ltRaw
      show (0 : Int) * 1 < ((4 * 2 ^ N : Nat) : Int) * 1
      have := Int.ofNat_lt.mpr (Nat.mul_pos (by omega : 0 < 4) (Q.pow2_pos N))
      omega
    have t1 : Q.ofNat (4 * 2 ^ N) * (T_trunc n (a.seq n)).l1norm < ε * Q.mk 1 3 (by omega) := by
      have hmul := Q.mul_lt_mul_of_pos_right (hK₂ n hn2) h4N_pos
      rw [Q.mul_comm _ (Q.ofNat (4 * 2 ^ N)), Q.mul_comm _ (Q.ofNat (4 * 2 ^ N))] at hmul
      have hsimp : Q.ofNat (4 * 2 ^ N) * (ε * Q.mk 1 (3 * (4 * 2 ^ N)) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Q.pow2_pos N))))
          = ε * Q.mk 1 3 (by omega) := by
        rw [Q.mul_comm ε, ← Q.mul_assoc, Q_ofNat_mul_inv (4 * 2 ^ N) 3 (Nat.mul_pos (by omega) (Q.pow2_pos N)) (by omega), Q.mul_comm]
      rwa [hsimp] at hmul
    have h39 : Q.ofNat 3 * (ε * Q.mk 1 9 (by omega)) = ε * Q.mk 1 3 (by omega) := by
      rw [Q.mul_comm ε, ← Q.mul_assoc]
      have : Q.ofNat 3 * Q.mk 1 9 (by omega) = Q.mk 1 3 (by omega) :=
        Quotient.sound (by show QRaw.equiv (Q.mulRaw ⟨3, 1, by omega⟩ ⟨1, 9, by omega⟩) ⟨1, 3, by omega⟩; unfold QRaw.equiv Q.mulRaw; rfl)
      rw [this, Q.mul_comm]
    have t2 : Q.ofNat 3 * tailNormAB N ((a.seq n).sub (a.seq K₁)) ≤ ε * Q.mk 1 3 (by omega) := by
      rw [← h39]
      exact Q.mul_le_mul_of_nonneg_left (Q.le_trans htail_diff (Q.le_of_lt (hK₁ n K₁ hn1 (Nat.le_refl K₁)))) h3nn
    have t3 : Q.ofNat 3 * tailNormAB N (a.seq K₁) ≤ ε * Q.mk 1 3 (by omega) := by
      rw [← h39]
      exact Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hN) h3nn
    have hbound : (a.seq n).l1norm ≤ ε * Q.mk 1 3 (by omega) + (ε * Q.mk 1 3 (by omega) + ε * Q.mk 1 3 (by omega)) := by
      have htail3 := Q.mul_le_mul_of_nonneg_left htail_tri h3nn
      rw [Q.left_distrib] at htail3
      exact Q.le_trans hm (Q.add_le_add (Q.le_of_lt t1) (Q.le_trans htail3 (Q.add_le_add t2 t3)))
    have hthirds : ε * Q.mk 1 3 (by omega) + (ε * Q.mk 1 3 (by omega) + ε * Q.mk 1 3 (by omega)) = ε := by
      rw [← Q.left_distrib, ← Q.left_distrib]
      have : Q.mk 1 3 (by omega) + (Q.mk 1 3 (by omega) + Q.mk 1 3 (by omega)) = 1 :=
        Quotient.sound (by show QRaw.equiv (Q.addRaw ⟨1, 3, by omega⟩ (Q.addRaw ⟨1, 3, by omega⟩ ⟨1, 3, by omega⟩)) ⟨1, 1, by omega⟩; unfold QRaw.equiv Q.addRaw; rfl)
      rw [this, Q.mul_one]
    rw [hthirds] at hbound
    have := Q.add_le_add hbound (Q.le_of_lt hδ)
    rwa [Q.add_zero] at this

/-! ### Part 6B: Closedness of T(L_1^+), T(P), and T(P_B) -/

theorem Q_posPart_nonneg (a : Q) : 0 ≤ Q.posPart a :=
  Quotient.inductionOn a fun r => by
    change Q.le 0 (if 0 ≤ r.num then Quotient.mk QSetoid r else 0)
    by_cases hr : 0 ≤ r.num
    · simp only [hr, ↓reduceIte]
      show Q.leRaw ⟨0, 1, by omega⟩ r; unfold Q.leRaw; dsimp; omega
    · simp only [hr, ↓reduceIte]; exact Q.le_refl 0

theorem tailNormA_sub_triangle (N : Nat) (a b : DStep) :
    tailNormA N a ≤ tailNormA N (a.sub b) + tailNormA N b := by
  let m := Nat.max (Nat.max a.level b.level) N
  have ha : a.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hb : b.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN : N ≤ m := Nat.le_max_right _ _
  have hab : (a.sub b).level ≤ m := Nat.le_max_left _ _
  rw [tailNormA_eq_at_level ha hN, tailNormA_eq_at_level hab hN, tailNormA_eq_at_level hb hN, ← Q.right_distrib]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  rw [← sumN_add]
  apply sumN_le; intro j _
  have hsub_ref : ((a.sub b).refine (m - (a.sub b).level)).val (2 * 2 ^ m + j)
      = (a.refine (m - a.level)).val (2 * 2 ^ m + j) - (b.refine (m - b.level)).val (2 * 2 ^ m + j) := by
    unfold DStep.refine DStep.sub DStep.add DStep.neg; dsimp only
    have h1 : a.level ≤ Nat.max a.level b.level := Nat.le_max_left _ _
    have h2 : b.level ≤ Nat.max a.level b.level := Nat.le_max_right _ _
    have h3 : Nat.max a.level b.level ≤ m := Nat.le_max_left _ _
    have d1 : ((2 * 2 ^ m + j) / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - a.level)
        = (2 * 2 ^ m + j) / 2 ^ (m - a.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d2 : ((2 * 2 ^ m + j) / 2 ^ (m - Nat.max a.level b.level)) / 2 ^ (Nat.max a.level b.level - b.level)
        = (2 * 2 ^ m + j) / 2 ^ (m - b.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [d1, d2, ← Q.sub_eq_add_neg]
  rw [hsub_ref]
  have heq : (a.refine (m - a.level)).val (2 * 2 ^ m + j)
      = ((a.refine (m - a.level)).val (2 * 2 ^ m + j) - (b.refine (m - b.level)).val (2 * 2 ^ m + j))
        + (b.refine (m - b.level)).val (2 * 2 ^ m + j) := by
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(b.refine _).val _), Q.add_neg_cancel, Q.add_zero]
  have htri := Q.abs_add_le ((a.refine (m - a.level)).val (2 * 2 ^ m + j) - (b.refine (m - b.level)).val (2 * 2 ^ m + j))
    ((b.refine (m - b.level)).val (2 * 2 ^ m + j))
  rwa [← heq] at htri

/-- Key positive-cone tail dominance: for nonnegative step functions u, v and N <= M,
    tailNormAB N (u - v) <= tailNormA N (T_M u) + tailNormA N (T_M v). -/
theorem tailNormAB_nonneg_sub_le {N M : Nat} (hNM : N ≤ M) {u v : DStep}
    (hu : ∀ i, 0 ≤ u.val i) (hv : ∀ i, 0 ≤ v.val i) :
    tailNormAB N (u.sub v) ≤ tailNormA N (T_trunc M u) + tailNormA N (T_trunc M v) := by
  let m := Nat.max (Nat.max u.level v.level) M
  have hu_le : u.level ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hv_le : v.level ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hM_le : M ≤ m := Nat.le_max_right _ _
  have hN_le : N ≤ m := Nat.le_trans hNM hM_le
  have huv_le : (u.sub v).level ≤ m := Nat.le_max_left _ _
  have hTu_le : (T_trunc M u).level ≤ m := Nat.max_le.mpr ⟨hu_le, hM_le⟩
  have hTv_le : (T_trunc M v).level ≤ m := Nat.max_le.mpr ⟨hv_le, hM_le⟩
  rw [tailNormAB_eq_at_level huv_le hN_le, tailNormA_eq_at_level hTu_le hN_le,
      tailNormA_eq_at_level hTv_le hN_le, ← Q.right_distrib]
  apply Q.mul_le_mul_of_nonneg_right _ (inv_4q_nonneg m)
  rw [← sumN_add, ← sumN_add]
  apply sumN_le; intro j hj
  have hj_lt_q : j < 2 ^ m := Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
  have hi_lt : 2 * 2 ^ m + j < 2 ^ (m + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have h1 : ¬ 2 * 2 ^ m + j < 2 * 2 ^ m := by omega
  have h2 : 2 * 2 ^ m + j < 3 * 2 ^ m := by omega
  have h3 : 2 * 2 ^ m + j + 2 ^ m = 3 * 2 ^ m + j := by omega
  have hTu_val : ((T_trunc M u).refine (m - (T_trunc M u).level)).val (2 * 2 ^ m + j)
      = (u.refine (m - u.level)).val (2 * 2 ^ m + j) + (u.refine (m - u.level)).val (3 * 2 ^ m + j) := by
    unfold DStep.refine; dsimp only
    change (T_trunc M u).val ((2 * 2 ^ m + j) / 2 ^ (m - Nat.max u.level M)) = _
    rw [T_trunc_val_at_level hu_le hM_le hi_lt]
    simp only [h1, h2, ↓reduceIte, h3]; rfl
  have hTv_val : ((T_trunc M v).refine (m - (T_trunc M v).level)).val (2 * 2 ^ m + j)
      = (v.refine (m - v.level)).val (2 * 2 ^ m + j) + (v.refine (m - v.level)).val (3 * 2 ^ m + j) := by
    unfold DStep.refine; dsimp only
    change (T_trunc M v).val ((2 * 2 ^ m + j) / 2 ^ (m - Nat.max v.level M)) = _
    rw [T_trunc_val_at_level hv_le hM_le hi_lt]
    simp only [h1, h2, ↓reduceIte, h3]; rfl
  have hsub_ref : ∀ w, ((u.sub v).refine (m - (u.sub v).level)).val w
      = (u.refine (m - u.level)).val w - (v.refine (m - v.level)).val w := by
    intro w; unfold DStep.refine DStep.sub DStep.add DStep.neg; dsimp only
    have h1' : u.level ≤ Nat.max u.level v.level := Nat.le_max_left _ _
    have h2' : v.level ≤ Nat.max u.level v.level := Nat.le_max_right _ _
    have h3' : Nat.max u.level v.level ≤ m := Nat.le_max_left _ _
    have d1 : (w / 2 ^ (m - Nat.max u.level v.level)) / 2 ^ (Nat.max u.level v.level - u.level) = w / 2 ^ (m - u.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    have d2 : (w / 2 ^ (m - Nat.max u.level v.level)) / 2 ^ (Nat.max u.level v.level - v.level) = w / 2 ^ (m - v.level) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
    rw [d1, d2, ← Q.sub_eq_add_neg]
  rw [hsub_ref, hsub_ref, hTu_val, hTv_val]
  let gu := (u.refine (m - u.level)).val (2 * 2 ^ m + j)
  let gv := (v.refine (m - v.level)).val (2 * 2 ^ m + j)
  let hu' := (u.refine (m - u.level)).val (3 * 2 ^ m + j)
  let hv' := (v.refine (m - v.level)).val (3 * 2 ^ m + j)
  have hgu_nn : 0 ≤ gu := hu _
  have hgv_nn : 0 ≤ gv := hv _
  have hhu_nn : 0 ≤ hu' := hu _
  have hhv_nn : 0 ≤ hv' := hv _
  have habs_sub_le : ∀ a b : Q, 0 ≤ a → 0 ≤ b → Q.abs (a - b) ≤ a + b := fun a b ha hb => by
    rw [Q.sub_eq_add_neg]
    exact Q.le_trans (Q.abs_add_le a (-b)) (by rw [Q.abs_neg, Q.abs_eq_self_of_nonneg ha, Q.abs_eq_self_of_nonneg hb]; exact Q.le_refl _)
  have hgu_hu_nn : 0 ≤ gu + hu' := by
    have := Q.add_le_add hgu_nn hhu_nn; rwa [Q.add_zero] at this
  have hgv_hv_nn : 0 ≤ gv + hv' := by
    have := Q.add_le_add hgv_nn hhv_nn; rwa [Q.add_zero] at this
  rw [Q.abs_eq_self_of_nonneg hgu_hu_nn, Q.abs_eq_self_of_nonneg hgv_hv_nn]
  have h1' := habs_sub_le gu gv hgu_nn hgv_nn
  have h2' := habs_sub_le hu' hv' hhu_nn hhv_nn
  have hsum := Q.add_le_add h1' h2'
  have hrearr : (gu + gv) + (hu' + hv') = (gu + hu') + (gv + hv') := by
    rw [Q.add_assoc gu, ← Q.add_assoc gv, Q.add_comm gv hu', Q.add_assoc hu', ← Q.add_assoc gu]
  rwa [hrearr] at hsum

/-- Continuity of T: if x_k -> x in L_1 then T(x_k) -> T(x). -/
theorem T_tendsto {x : Nat → L1} {y : L1} (h : L1.Tendsto x y) :
    L1.Tendsto (fun k => T (x k)) (T y) := by
  intro ε hε
  have hε3 : 0 < ε * Q.mk 1 3 (by omega) :=
    Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 3, by omega⟩; unfold Q.ltRaw; dsimp; omega)
  obtain ⟨N, hN⟩ := h _ hε3
  refine ⟨N, fun n hn => ?_⟩
  have hTsub : T (x n) - T y = T (x n - y) := by
    have hadd := T_boundedLinear.1 (x n - y) y
    have hsub_add : (x n - y) + y = x n :=
      Quotient.inductionOn₂ (x n) y fun a b => Quotient.sound fun δ hδ => ⟨0, fun k _ => by
        show ((((a.seq k).sub (b.seq k)).add (b.seq k)).sub (a.seq k)).l1norm < δ
        let m := Nat.max (a.seq k).level (b.seq k).level
        have hlv : ((((a.seq k).sub (b.seq k)).add (b.seq k)).sub (a.seq k)).level = m := by
          show Nat.max (Nat.max (Nat.max (a.seq k).level (b.seq k).level) (b.seq k).level) (a.seq k).level = m
          change max (max (max _ _) _) _ = max _ _; omega
        rw [l1norm_eq_of_level hlv]
        suffices h0 : ∀ i, i < 2 ^ (m + 2) → ((((a.seq k).sub (b.seq k)).add (b.seq k)).sub (a.seq k)).val i = 0 by
          rw [sumN_congr (fun i hi => by rw [h0 i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]; exact hδ
        intro i _
        unfold DStep.sub DStep.add DStep.neg; dsimp only
        have hm1 : Nat.max (a.seq k).level (b.seq k).level = m := rfl
        have hm2 : Nat.max m (b.seq k).level = m := by change max (max _ _) _ = max _ _; omega
        have hm3 : Nat.max m (a.seq k).level = m := by change max (max _ _) _ = max _ _; omega
        simp only [hm1, hm2, hm3, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        rw [Q.add_assoc ((a.seq k).val _), Q.add_comm (-(b.seq k).val _) ((b.seq k).val _),
            Q.add_neg_cancel, Q.add_zero, Q.add_neg_cancel]⟩
    rw [hsub_add] at hadd
    -- T(x n) - T y = (T(x n - y) + T y) - T y = T(x n - y)
    have hcancel : ∀ u v : L1, (u + v) - v = u := fun u v =>
      Quotient.inductionOn₂ u v fun a b => Quotient.sound fun δ hδ => ⟨0, fun k _ => by
        show ((((a.seq k).add (b.seq k)).sub (b.seq k)).sub (a.seq k)).l1norm < δ
        let m := Nat.max (a.seq k).level (b.seq k).level
        have hlv : ((((a.seq k).add (b.seq k)).sub (b.seq k)).sub (a.seq k)).level = m := by
          show Nat.max (Nat.max (Nat.max (a.seq k).level (b.seq k).level) (b.seq k).level) (a.seq k).level = m
          change max (max (max _ _) _) _ = max _ _; omega
        rw [l1norm_eq_of_level hlv]
        suffices h0 : ∀ i, i < 2 ^ (m + 2) → ((((a.seq k).add (b.seq k)).sub (b.seq k)).sub (a.seq k)).val i = 0 by
          rw [sumN_congr (fun i hi => by rw [h0 i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]; exact hδ
        intro i _
        unfold DStep.sub DStep.add DStep.neg; dsimp only
        have hm1 : Nat.max (a.seq k).level (b.seq k).level = m := rfl
        have hm2 : Nat.max m (b.seq k).level = m := by change max (max _ _) _ = max _ _; omega
        have hm3 : Nat.max m (a.seq k).level = m := by change max (max _ _) _ = max _ _; omega
        simp only [hm1, hm2, hm3, Nat.sub_self, Nat.pow_zero, Nat.div_one]
        rw [Q.add_assoc ((a.seq k).val _), Q.add_neg_cancel, Q.add_zero, Q.add_neg_cancel]⟩
    rw [hadd, hcancel]
  rw [hTsub]
  have hbd := T_boundedLinear.2.2
  have hle3 : L1.norm (T (x n - y)) ≤ Real.mulQ (Q.ofNat 3) (L1.norm (x n - y)) :=
    Quotient.inductionOn (x n - y) fun a δ hδ => ⟨0, fun k _ => by
      show (T_trunc k (a.seq k)).l1norm ≤ Q.ofNat 3 * (a.seq k).l1norm + δ
      exact Q_le_add_of_nonneg_right (Q.le_of_lt hδ) |> Q.le_trans (T_trunc_norm_le k (a.seq k))⟩
  have hmul_le : Real.mulQ (Q.ofNat 3) (L1.norm (x n - y)) ≤ Real.mulQ (Q.ofNat 3) (Real.ofQ (ε * Q.mk 1 3 (by omega))) := by
    have hxn := hN n hn
    revert hxn
    exact Quotient.inductionOn (L1.norm (x n - y)) fun r hr δ hδ => by
      have hδ3 : 0 < δ * Q.mk 1 3 (by omega) :=
        Q.mul_pos hδ (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 3, by omega⟩; unfold Q.ltRaw; dsimp; omega)
      obtain ⟨K, hK⟩ := hr _ hδ3
      refine ⟨K, fun k hk => ?_⟩
      show Q.ofNat 3 * r.seq k ≤ Q.ofNat 3 * (ε * Q.mk 1 3 (by omega)) + δ
      have h3nn : (0 : Q) ≤ Q.ofNat 3 := by show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
      have h1 := Q.mul_le_mul_of_nonneg_left (hK k hk) h3nn
      rw [Q.left_distrib] at h1
      have h33 : Q.ofNat 3 * (δ * Q.mk 1 3 (by omega)) = δ := by
        rw [Q.mul_comm δ, ← Q.mul_assoc]
        have : Q.ofNat 3 * Q.mk 1 3 (by omega) = 1 :=
          Quotient.sound (by show QRaw.equiv (Q.mulRaw ⟨3, 1, by omega⟩ ⟨1, 3, by omega⟩) ⟨1, 1, by omega⟩; unfold QRaw.equiv Q.mulRaw; rfl)
        rw [this, Q.one_mul]
      rwa [h33] at h1
  have heq_eps : Real.mulQ (Q.ofNat 3) (Real.ofQ (ε * Q.mk 1 3 (by omega))) = Real.ofQ ε :=
    Quotient.sound fun δ hδ => ⟨0, fun _ _ => by
      show Q.abs (Q.ofNat 3 * (ε * Q.mk 1 3 (by omega)) - ε) < δ
      have h33 : Q.ofNat 3 * (ε * Q.mk 1 3 (by omega)) = ε := by
        rw [Q.mul_comm ε, ← Q.mul_assoc]
        have : Q.ofNat 3 * Q.mk 1 3 (by omega) = 1 :=
          Quotient.sound (by show QRaw.equiv (Q.mulRaw ⟨3, 1, by omega⟩ ⟨1, 3, by omega⟩) ⟨1, 1, by omega⟩; unfold QRaw.equiv Q.mulRaw; rfl)
        rw [this, Q.one_mul]
      rw [h33, Q.sub_self, Q.abs_zero]; exact hδ⟩
  rw [← heq_eps]
  exact Real.le_trans hle3 hmul_le

/-- Master closedness lemma: if x_k in L_1^+ and T(x_k) -> y in L_1, then (x_k) is Cauchy in L_1! -/
theorem T_posCone_seq_cauchy (x : Nat → L1) (y : L1)
    (hx : ∀ k, L1.IsNonneg (x k)) (hlim : L1.Tendsto (fun k => T (x k)) y) :
    L1.IsCauchySeq x := by
  intro ε hε
  -- Step 1: approximate y by a step function sy within ε/24
  have hε24 : 0 < ε * Q.mk 1 24 (by omega) :=
    Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, 24, by omega⟩; unfold Q.ltRaw; dsimp; omega)
  obtain ⟨sy, hsy⟩ := L1.exists_step_approx y _ hε24
  -- Step 2: choose N so that tailNormA N sy < ε/24
  obtain ⟨N, hN_sy⟩ := tailNormA_tendsto_zero sy _ hε24
  -- Step 3: choose K so that for all k >= K, ||T(x k) - y||_1 <= ε / (32 * 4 * 2^N)
  let D : Nat := 32 * (4 * 2 ^ N)
  have hD_pos : 0 < D := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Q.pow2_pos N))
  have hεD : 0 < ε * Q.mk 1 D hD_pos :=
    Q.mul_pos hε (by show Q.ltRaw ⟨0, 1, by omega⟩ ⟨1, D, hD_pos⟩; unfold Q.ltRaw; dsimp; omega)
  obtain ⟨K, hK⟩ := hlim _ hεD
  refine ⟨K, fun j k hj hk => ?_⟩
  -- Pick nonnegative L1Cauchy representatives of x j and x k using posPartRaw!
  have hrep : ∀ z : L1, L1.IsNonneg z → ∃ a : L1Cauchy, Quotient.mk L1Setoid a = z ∧ ∀ n i, 0 ≤ (a.seq n).val i := by
    intro z hz
    obtain ⟨a0, ha0⟩ := Quotient.exists_rep z
    refine ⟨L1.posPartRaw a0, ?_, fun n i => Q_posPart_nonneg _⟩
    have : Quotient.mk L1Setoid (L1.posPartRaw a0) = L1.posPart (Quotient.mk L1Setoid a0) := rfl
    rw [this, ha0, hz]
  obtain ⟨aj, haj_eq, haj_nn⟩ := hrep (x j) (hx j)
  obtain ⟨ak, hak_eq, hak_nn⟩ := hrep (x k) (hx k)
  -- We have ||T(x j) - sy|| <= ||T(x j) - y|| + ||y - sy|| <= ε/D + ε/24
  have hTj_sy : L1.norm (T (Quotient.mk L1Setoid aj) - L1.ofStep sy)
      ≤ Real.ofQ (ε * Q.mk 1 D hD_pos + ε * Q.mk 1 24 (by omega)) := by
    rw [haj_eq, ← L1.Real_ofQ_add]
    exact Real.le_trans (L1.norm_sub_triangle _ y _) (L1.Real_add_le_add (hK j hj) hsy)
  have hTk_sy : L1.norm (T (Quotient.mk L1Setoid ak) - L1.ofStep sy)
      ≤ Real.ofQ (ε * Q.mk 1 D hD_pos + ε * Q.mk 1 24 (by omega)) := by
    rw [hak_eq, ← L1.Real_ofQ_add]
    exact Real.le_trans (L1.norm_sub_triangle _ y _) (L1.Real_add_le_add (hK k hk) hsy)
  have hTjk : L1.norm (T (Quotient.mk L1Setoid aj) - T (Quotient.mk L1Setoid ak))
      ≤ Real.ofQ (ε * Q.mk 1 D hD_pos + ε * Q.mk 1 D hD_pos) := by
    rw [haj_eq, hak_eq, ← L1.Real_ofQ_add]
    have h1 := L1.norm_sub_triangle (T (x j)) y (T (x k))
    rw [L1.norm_sub_comm y (T (x k))] at h1
    exact Real.le_trans h1 (L1.Real_add_le_add (hK j hj) (hK k hk))
  -- Now prove L1.norm (x j - x k) <= Real.ofQ ε directly from the representatives aj, ak!
  rw [← haj_eq, ← hak_eq]
  intro δ hδ
  have hη : 0 < ε * Q.mk 1 D hD_pos := hεD
  obtain ⟨M₁, hM₁⟩ := hTj_sy _ hη
  obtain ⟨M₂, hM₂⟩ := hTk_sy _ hη
  obtain ⟨M₃, hM₃⟩ := hTjk _ hη
  refine ⟨Nat.max N (Nat.max M₁ (Nat.max M₂ M₃)), fun n hn => ?_⟩
  have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : M₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hn2 : M₂ ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
  have hn3 : M₃ ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
  show ((aj.seq n).sub (ak.seq n)).l1norm ≤ ε + δ
  -- Apply master_step_bound at N <= n!
  have hms := master_step_bound hnN ((aj.seq n).sub (ak.seq n))
  -- Notice ||T_n(u - v)||_1 = ||T_n(u) - T_n(v)||_1!
  have hT_sub_eq : (T_trunc n ((aj.seq n).sub (ak.seq n))).l1norm = ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n))).l1norm := by
    have hdiff0 : ((T_trunc n ((aj.seq n).sub (ak.seq n))).sub ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n)))).l1norm = 0 := by
      -- reuse the same linearity proof:
      have hadd := T_trunc_add_eq n (aj.seq n) (ak.seq n).neg
      have hneg : ((T_trunc n (ak.seq n).neg).sub (T_trunc n (ak.seq n)).neg).l1norm = 0 := by
        have hsm := T_trunc_smul_eq n (-1) (ak.seq n)
        have hbm : ∀ s : DStep, (s.neg.sub (s.smul (-1))).l1norm = 0 := by
          intro s; unfold DStep.sub DStep.add DStep.neg DStep.smul DStep.l1norm DStep.size; dsimp only
          simp only [nat_max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
          rw [sumN_congr (fun i _ => by
            rw [Q.neg_mul, Q.one_mul, Q.neg_neg, Q.add_comm (-s.val i), Q.add_neg_cancel, Q.abs_zero]),
            sumN_zero, Q.zero_mul]
        have h1' : ((T_trunc n (ak.seq n).neg).sub (T_trunc n ((ak.seq n).smul (-1)))).l1norm = 0 := by
          unfold DStep.sub DStep.add DStep.neg DStep.smul T_trunc DStep.refine DStep.l1norm DStep.size
          dsimp only; simp only [nat_max_self, Nat.sub_self, Nat.pow_zero, Nat.div_one]
          have hval : ∀ u, -(ak.seq n).val u = (-1 : Q) * (ak.seq n).val u := fun u => by rw [Q.neg_mul, Q.one_mul]
          rw [sumN_congr (g := fun _ => (0 : Q)) (fun i _ => by
            by_cases h2 : i < 2 * 2 ^ Nat.max (ak.seq n).level n
            · simp only [h2, ↓reduceIte, hval, Q.add_neg_cancel, Q.abs_zero]
            · by_cases h3 : i < 3 * 2 ^ Nat.max (ak.seq n).level n
              · simp only [h2, h3, ↓reduceIte, hval, Q.add_neg_cancel, Q.abs_zero]
              · simp only [h2, h3, ↓reduceIte, hval, Q.add_neg_cancel, Q.abs_zero]),
            sumN_zero, Q.zero_mul]
        have htri := DStep.l1norm_sub_triangle (T_trunc n (ak.seq n).neg) (T_trunc n ((ak.seq n).smul (-1))) (T_trunc n (ak.seq n)).neg
        have htri2 := DStep.l1norm_sub_triangle (T_trunc n ((ak.seq n).smul (-1))) ((T_trunc n (ak.seq n)).smul (-1)) (T_trunc n (ak.seq n)).neg
        rw [DStep.l1norm_sub_comm ((T_trunc n (ak.seq n)).smul (-1)), hbm, hsm, Q.add_zero] at htri2
        have hcomb := Q.le_trans htri (Q.add_le_add (by rw [h1']; exact Q.le_refl 0) htri2)
        rw [Q.add_zero] at hcomb
        exact Q.le_antisymm hcomb (DStep.l1norm_nonneg _)
      have htri := DStep.l1norm_sub_triangle (T_trunc n ((aj.seq n).sub (ak.seq n)))
        ((T_trunc n (aj.seq n)).add (T_trunc n (ak.seq n).neg)) ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n)))
      have hstep1 : ((T_trunc n ((aj.seq n).sub (ak.seq n))).sub ((T_trunc n (aj.seq n)).add (T_trunc n (ak.seq n).neg))).l1norm ≤ 0 := by
        change ((T_trunc n ((aj.seq n).add (ak.seq n).neg)).sub ((T_trunc n (aj.seq n)).add (T_trunc n (ak.seq n).neg))).l1norm ≤ 0
        rw [hadd]; exact Q.le_refl 0
      have hstep2 : (((T_trunc n (aj.seq n)).add (T_trunc n (ak.seq n).neg)).sub ((T_trunc n (aj.seq n)).add (T_trunc n (ak.seq n)).neg)).l1norm ≤ 0 := by
        have := L1.dstep_add_sub_add_le (T_trunc n (aj.seq n)) (T_trunc n (ak.seq n).neg) (T_trunc n (aj.seq n)) (T_trunc n (ak.seq n)).neg
        rwa [DStep.l1norm_sub_self, hneg, Q.add_zero] at this
      have hcomb := Q.le_trans htri (Q.add_le_add hstep1 hstep2)
      rw [Q.add_zero] at hcomb
      exact Q.le_antisymm hcomb (DStep.l1norm_nonneg _)
    have hdiff := DStep.abs_l1norm_sub_le (T_trunc n ((aj.seq n).sub (ak.seq n))) ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n)))
    rw [hdiff0] at hdiff
    have heq0 : Q.abs ((T_trunc n ((aj.seq n).sub (ak.seq n))).l1norm - ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n))).l1norm) = 0 :=
      Q.le_antisymm hdiff (Q.abs_nonneg _)
    have hsub0 := Q.abs_eq_zero_iff.mp heq0
    have hadd := congrArg (fun z => z + ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n))).l1norm) hsub0
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-_), Q.add_neg_cancel, Q.add_zero, Q.zero_add] at hadd
    exact hadd
  rw [hT_sub_eq] at hms
  -- Bound the tail term using tailNormAB_nonneg_sub_le!
  have htail := tailNormAB_nonneg_sub_le hnN (haj_nn n) (hak_nn n)
  have htail_j : tailNormA N (T_trunc n (aj.seq n)) ≤ ((T_trunc n (aj.seq n)).sub sy).l1norm + tailNormA N sy :=
    Q.le_trans (tailNormA_sub_triangle N (T_trunc n (aj.seq n)) sy) (Q.add_le_add (tailNormA_le_l1norm N _) (Q.le_refl _))
  have htail_k : tailNormA N (T_trunc n (ak.seq n)) ≤ ((T_trunc n (ak.seq n)).sub sy).l1norm + tailNormA N sy :=
    Q.le_trans (tailNormA_sub_triangle N (T_trunc n (ak.seq n)) sy) (Q.add_le_add (tailNormA_le_l1norm N _) (Q.le_refl _))
  -- Now plug in the numerical bounds from hM₁, hM₂, hM₃!
  have hb1 : ((T_trunc n (aj.seq n)).sub sy).l1norm ≤ ε * Q.mk 1 D hD_pos + ε * Q.mk 1 24 (by omega) + ε * Q.mk 1 D hD_pos := hM₁ n hn1
  have hb2 : ((T_trunc n (ak.seq n)).sub sy).l1norm ≤ ε * Q.mk 1 D hD_pos + ε * Q.mk 1 24 (by omega) + ε * Q.mk 1 D hD_pos := hM₂ n hn2
  have hb3 : ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n))).l1norm ≤ ε * Q.mk 1 D hD_pos + ε * Q.mk 1 D hD_pos + ε * Q.mk 1 D hD_pos := hM₃ n hn3
  have h4N_nn : (0 : Q) ≤ Q.ofNat (4 * 2 ^ N) := by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨(4 * 2 ^ N : Nat), 1, by omega⟩
    unfold Q.leRaw; show (0 : Int) * 1 ≤ ((4 * 2 ^ N : Nat) : Int) * 1
    have := Int.natCast_nonneg (4 * 2 ^ N); omega
  have h3nn : (0 : Q) ≤ Q.ofNat 3 := by show Q.leRaw ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold Q.leRaw; dsimp; omega
  have hterm1 : Q.ofNat (4 * 2 ^ N) * ((T_trunc n (aj.seq n)).sub (T_trunc n (ak.seq n))).l1norm
      ≤ ε * Q.mk 3 32 (by omega) := by
    have hmul := Q.mul_le_mul_of_nonneg_left hb3 h4N_nn
    have hsimp : Q.ofNat (4 * 2 ^ N) * (ε * Q.mk 1 D hD_pos + ε * Q.mk 1 D hD_pos + ε * Q.mk 1 D hD_pos)
        = ε * Q.mk 3 32 (by omega) := by
      rw [← Q.left_distrib, ← Q.left_distrib, Q.mul_comm ε, ← Q.mul_assoc, Q.mul_comm _ ε]
      congr 1
      apply Quotient.sound
      show QRaw.equiv (Q.mulRaw ⟨(4 * 2 ^ N : Nat), 1, by omega⟩ (Q.addRaw (Q.addRaw ⟨1, D, hD_pos⟩ ⟨1, D, hD_pos⟩) ⟨1, D, hD_pos⟩)) ⟨3, 32, by omega⟩
      unfold QRaw.equiv Q.mulRaw Q.addRaw; dsimp
      have hD_int : (D : Int) = 32 * ((4 * 2 ^ N : Nat) : Int) := by
        show ((32 * (4 * 2 ^ N) : Nat) : Int) = 32 * ((4 * 2 ^ N : Nat) : Int); rw [Int.natCast_mul]; rfl
      rw [hD_int]; grind
    rwa [hsimp] at hmul
  -- Bound each tailNormA by ε * (1/12 + 1/12) = ε * 1/6, so 3 * (tail_j + tail_k) <= ε * 3/4!
  have hD_ge_48 : Q.mk 1 D hD_pos ≤ Q.mk 1 48 (by omega) := by
    show Q.leRaw ⟨1, D, hD_pos⟩ ⟨1, 48, by omega⟩
    unfold Q.leRaw; show (1 : Int) * 48 ≤ (1 : Int) * (D : Int)
    have : 48 ≤ D := by have := Q.pow2_pos N; unfold D; omega
    have := Int.ofNat_le.mpr this; omega
  have hεD_le_48 : ε * Q.mk 1 D hD_pos ≤ ε * Q.mk 1 48 (by omega) :=
    Q.mul_le_mul_of_nonneg_left hD_ge_48 (Q.le_of_lt hε)
  have htail_each : ∀ t : Q, t ≤ ε * Q.mk 1 D hD_pos + ε * Q.mk 1 24 (by omega) + ε * Q.mk 1 D hD_pos →
      t + tailNormA N sy ≤ ε * Q.mk 1 8 (by omega) := by
    intro t ht
    have h1 := Q.add_le_add ht (Q.le_of_lt hN_sy)
    have h2 : (ε * Q.mk 1 D hD_pos + ε * Q.mk 1 24 (by omega) + ε * Q.mk 1 D hD_pos) + ε * Q.mk 1 24 (by omega)
        ≤ (ε * Q.mk 1 48 (by omega) + ε * Q.mk 1 24 (by omega) + ε * Q.mk 1 48 (by omega)) + ε * Q.mk 1 24 (by omega) :=
      Q.add_le_add (Q.add_le_add (Q.add_le_add hεD_le_48 (Q.le_refl _)) hεD_le_48) (Q.le_refl _)
    have hsum8 : (ε * Q.mk 1 48 (by omega) + ε * Q.mk 1 24 (by omega) + ε * Q.mk 1 48 (by omega)) + ε * Q.mk 1 24 (by omega)
        = ε * Q.mk 1 8 (by omega) := by
      rw [← Q.left_distrib, ← Q.left_distrib, ← Q.left_distrib]
      congr 1
      have h16 : Q.mk 1 48 (by omega) + Q.mk 1 24 (by omega) = Q.mk 1 16 (by omega) :=
        Quotient.sound (by show QRaw.equiv (Q.addRaw ⟨1, 48, by omega⟩ ⟨1, 24, by omega⟩) ⟨1, 16, by omega⟩; unfold QRaw.equiv Q.addRaw; dsimp)
      have h8 : Q.mk 1 16 (by omega) + Q.mk 1 16 (by omega) = Q.mk 1 8 (by omega) :=
        Quotient.sound (by show QRaw.equiv (Q.addRaw ⟨1, 16, by omega⟩ ⟨1, 16, by omega⟩) ⟨1, 8, by omega⟩; unfold QRaw.equiv Q.addRaw; dsimp)
      rw [Q.add_assoc (Q.mk 1 48 (by omega) + Q.mk 1 24 (by omega)), h16, h8]
    rw [hsum8] at h2
    exact Q.le_trans h1 h2
  have hterm2 : Q.ofNat 3 * tailNormAB N ((aj.seq n).sub (ak.seq n)) ≤ ε * Q.mk 3 4 (by omega) := by
    have hjk_tail : tailNormAB N ((aj.seq n).sub (ak.seq n)) ≤ ε * Q.mk 1 8 (by omega) + ε * Q.mk 1 8 (by omega) :=
      Q.le_trans htail (Q.add_le_add (Q.le_trans htail_j (htail_each _ hb1)) (Q.le_trans htail_k (htail_each _ hb2)))
    have hmul := Q.mul_le_mul_of_nonneg_left hjk_tail h3nn
    have hsimp : Q.ofNat 3 * (ε * Q.mk 1 8 (by omega) + ε * Q.mk 1 8 (by omega)) = ε * Q.mk 3 4 (by omega) := by
      rw [← Q.left_distrib, Q.mul_comm ε, ← Q.mul_assoc, Q.mul_comm _ ε]
      congr 1
      apply Quotient.sound
      show QRaw.equiv (Q.mulRaw ⟨3, 1, by omega⟩ (Q.addRaw ⟨1, 8, by omega⟩ ⟨1, 8, by omega⟩)) ⟨3, 4, by omega⟩
      unfold QRaw.equiv Q.mulRaw Q.addRaw; dsimp
    rwa [hsimp] at hmul
  have htot : ((aj.seq n).sub (ak.seq n)).l1norm ≤ ε * Q.mk 3 32 (by omega) + ε * Q.mk 3 4 (by omega) :=
    Q.le_trans hms (Q.add_le_add hterm1 hterm2)
  have hle_eps : ε * Q.mk 3 32 (by omega) + ε * Q.mk 3 4 (by omega) ≤ ε := by
    rw [← Q.left_distrib]
    have h27 : Q.mk 3 32 (by omega) + Q.mk 3 4 (by omega) ≤ 1 := by
      show Q.leRaw (Q.addRaw ⟨3, 32, by omega⟩ ⟨3, 4, by omega⟩) ⟨1, 1, by omega⟩
      unfold Q.leRaw Q.addRaw; dsimp; omega
    have := Q.mul_le_mul_of_nonneg_left h27 (Q.le_of_lt hε)
    rwa [Q.mul_one] at this
  exact Q.le_trans (Q.le_trans htot hle_eps) (Q_le_add_of_nonneg_right (Q.le_of_lt hδ))

/-- For ANY closed subset E of L_1^+, T(E) is closed in L_1[0, 1]. -/
theorem T_image_closed_of_subset_posCone {E : L1 → Prop}
    (hE_sub : ∀ x, E x → L1.IsNonneg x) (hE_closed : L1.IsClosed E) :
    L1.IsClosed (fun y => ∃ x : L1, E x ∧ T x = y) := by
  intro yseq y hy hlim
  have hx_ex : ∀ k, ∃ x : L1, E x ∧ T x = yseq k := hy
  let x : Nat → L1 := fun k => Classical.choose (hx_ex k)
  have hx_E : ∀ k, E (x k) := fun k => (Classical.choose_spec (hx_ex k)).1
  have hx_T : ∀ k, T (x k) = yseq k := fun k => (Classical.choose_spec (hx_ex k)).2
  have hlim' : L1.Tendsto (fun k => T (x k)) y := by
    intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨N, fun k hk => by dsimp only; rw [hx_T k]; exact hN k hk⟩
  have hcauchy : L1.IsCauchySeq x := T_posCone_seq_cauchy x y (fun k => hE_sub (x k) (hx_E k)) hlim'
  obtain ⟨x0, hx0_lim⟩ := L1.complete x hcauchy
  refine ⟨x0, hE_closed x x0 hx_E hx0_lim, ?_⟩
  have hTx0_lim : L1.Tendsto (fun k => T (x k)) (T x0) := T_tendsto hx0_lim
  -- Uniqueness of limits in L_1!
  apply L1.norm_sub_le_of_eq_zero
  intro ε hε
  have h2 := Q.half_pos hε
  obtain ⟨N₁, hN₁⟩ := hTx0_lim _ h2
  obtain ⟨N₂, hN₂⟩ := hlim' _ h2
  let k := Nat.max N₁ N₂
  have h1 := hN₁ k (Nat.le_max_left _ _)
  have h2' := hN₂ k (Nat.le_max_right _ _)
  have htri := L1.norm_sub_triangle (T x0) (T (x k)) y
  rw [L1.norm_sub_comm (T x0) (T (x k))] at htri
  have hcomb := Real.le_trans htri (L1.Real_add_le_add h1 h2')
  rwa [L1.Real_ofQ_add, Q.half_add_half] at hcomb

theorem T_posCone_closed : L1.IsClosed (fun y => ∃ x : L1, L1.IsNonneg x ∧ T x = y) :=
  T_image_closed_of_subset_posCone (fun _ h => h) L1.isNonneg_closed

theorem T_posFaceSphere_closed : L1.IsClosed (fun y => ∃ x : L1, L1.InPosFaceSphere x ∧ T x = y) :=
  T_image_closed_of_subset_posCone (fun _ h => h.2) L1.inPosFaceSphere_closed

theorem T_posFaceBall_closed : L1.IsClosed (fun y => ∃ x : L1, L1.InPosFaceBall x ∧ T x = y) :=
  T_image_closed_of_subset_posCone (fun _ h => h.2) L1.inPosFaceBall_closed

/-! ### Part 6C: Non-Closedness of T(B_{L_1}) and Failure to be a Semi-Embedding -/

/-- x* = 3 * chi_{[0, 1/2)}, with ||x*||_1 = 3/2 > 1 and T(x*) = x*. -/
def xStar : DStep := ⟨0, fun i => if i < 2 then Q.ofNat 3 else 0⟩

theorem xStar_l1norm : xStar.l1norm = Q.mk 3 2 (by omega) := by
  unfold xStar DStep.l1norm DStep.size
  dsimp only
  simp only [sumN]
  apply Quotient.sound
  show QRaw.equiv (Q.mulRaw (Q.addRaw (Q.addRaw (Q.addRaw (Q.addRaw ⟨0, 1, by omega⟩ (Q.absRaw ⟨3, 1, by omega⟩))
    (Q.absRaw ⟨3, 1, by omega⟩)) (Q.absRaw ⟨0, 1, by omega⟩)) (Q.absRaw ⟨0, 1, by omega⟩)) ⟨1, 4, by omega⟩) ⟨3, 2, by omega⟩
  unfold QRaw.equiv Q.mulRaw Q.addRaw Q.absRaw; rfl

theorem xStar_not_in_unitBall : ¬ L1.InUnitBall (L1.ofStep xStar) := by
  unfold L1.InUnitBall
  rw [L1.norm_ofStep, xStar_l1norm]
  exact Real.ofQ_not_le_of_lt (by show Q.ltRaw ⟨1, 1, by omega⟩ ⟨3, 2, by omega⟩; unfold Q.ltRaw; dsimp; omega)

theorem T_xStar : T (L1.ofStep xStar) = L1.ofStep xStar := by
  apply Quotient.sound
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show ((T_trunc n xStar).sub xStar).l1norm < ε
  have hlv : ((T_trunc n xStar).sub xStar).level = n := by
    show Nat.max (Nat.max 0 n) 0 = n; change max (max 0 n) 0 = n; omega
  rw [l1norm_eq_of_level hlv]
  suffices h0 : ∀ i, i < 2 ^ (n + 2) → ((T_trunc n xStar).sub xStar).val i = 0 by
    rw [sumN_congr (fun i hi => by rw [h0 i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]; exact hε
  intro i hi
  have hsub : ((T_trunc n xStar).sub xStar).val i
      = (T_trunc n xStar).val (i / 2 ^ (n - xStar.level.max n)) - (xStar.refine n).val i := by
    show (T_trunc n xStar).val (i / 2 ^ (((T_trunc n xStar).sub xStar).level - (T_trunc n xStar).level))
      + -(xStar.val (i / 2 ^ (((T_trunc n xStar).sub xStar).level - xStar.level))) = _
    rw [hlv, ← Q.sub_eq_add_neg]; rfl
  rw [hsub, T_trunc_val_at_level (show xStar.level ≤ n from Nat.zero_le n) (Nat.le_refl n) hi]
  have hxr : ∀ u, (xStar.refine (n - xStar.level)).val u = if u < 2 * 2 ^ n then Q.ofNat 3 else 0 := by
    intro u; unfold xStar DStep.refine; dsimp only; rw [Nat.sub_zero]
    have hiff : u / 2 ^ n < 2 ↔ u < 2 * 2 ^ n := Nat.div_lt_iff_lt_mul (Q.pow2_pos n)
    by_cases h2 : u < 2 * 2 ^ n
    · have h2' : u / 2 ^ n < 2 := hiff.mpr h2
      simp only [h2, h2', ↓reduceIte]
    · have h2' : ¬ u / 2 ^ n < 2 := fun h => h2 (hiff.mp h)
      simp only [h2, h2', ↓reduceIte]
  have hint0 : intDiff (xStar.refine (n - xStar.level)) = 0 := by
    unfold intDiff DStep.size; dsimp only
    rw [sumN_congr (g := fun _ => (0 : Q)) (fun j _ => by
      rw [hxr, hxr]
      have hlv_eq : (xStar.refine (n - xStar.level)).level = n := by show 0 + (n - 0) = n; omega
      rw [hlv_eq]
      have h1 : ¬ 2 * 2 ^ n + j < 2 * 2 ^ n := by omega
      have h2 : ¬ 3 * 2 ^ n + j < 2 * 2 ^ n := by omega
      simp only [h1, h2, ↓reduceIte, Q.sub_self]), sumN_zero, Q.zero_mul]
  have hxr_eq : (xStar.refine n).val i = (xStar.refine (n - xStar.level)).val i := by
    show (xStar.refine n).val i = (xStar.refine (n - 0)).val i; rw [Nat.sub_zero]
  rw [hxr_eq, hint0, Q.mul_zero, Q.add_zero]
  by_cases h2 : i < 2 * 2 ^ n
  · simp only [h2, ↓reduceIte, Q.sub_self]
  · by_cases h3 : i < 3 * 2 ^ n
    · simp only [h2, h3, ↓reduceIte, hxr]
      have h1' : ¬ i + 2 ^ n < 2 * 2 ^ n := by omega
      simp only [h1', ↓reduceIte, Q.add_zero, Q.sub_self]
    · simp only [h2, h3, ↓reduceIte, hxr]
      have h1' : ¬ i - 2 ^ n < 2 * 2 ^ n := by omega
      simp only [h1', ↓reduceIte, Q.sub_self, Q.mul_zero]

/-- Explicit witness sequence x_n in B(L_1) for n >= 1:
    value +2*2^n on cell 2*2^n + 1 (J_n subset A) and -2*2^n on cell 3*2^n + 1 (J_n subset B). -/
def xSeq (n : Nat) : DStep :=
  let q := 2 ^ n
  ⟨n, fun i =>
    if i = 2 * q + 1 then Q.ofNat (2 * q)
    else if i = 3 * q + 1 then -(Q.ofNat (2 * q))
    else 0⟩

theorem sumN_single (m idx : Nat) (v : Q) (hidx : idx < m) :
    sumN m (fun i => if i = idx then v else 0) = v := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sumN]
    by_cases hlt : idx < m
    · have hne : m ≠ idx := by omega
      simp only [hne, ↓reduceIte, ih hlt, Q.add_zero]
    · have heq : idx = m := by omega
      subst heq
      have hzero : sumN idx (fun i => if i = idx then v else 0) = 0 := by
        rw [sumN_congr (g := fun _ => (0 : Q)) (fun i hi => by
          have : i ≠ idx := by omega
          simp only [this, ↓reduceIte]), sumN_zero]
      simp only [hzero, ↓reduceIte, Q.zero_add]

theorem xSeq_l1norm {n : Nat} (hn : 1 ≤ n) : (xSeq n).l1norm = 1 := by
  rw [l1norm_eq_of_level (rfl : (xSeq n).level = n)]
  unfold xSeq; dsimp only
  let q := 2 ^ n
  have hq2 : 2 ≤ q := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; simpa using this
  have h4 : 2 ^ (n + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hsum4 : sumN (2 ^ (n + 2)) (fun i => Q.abs (if i = 2 * q + 1 then Q.ofNat (2 * q) else if i = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0))
      = sumN (4 * q) (fun i => Q.abs (if i = 2 * q + 1 then Q.ofNat (2 * q) else if i = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0)) := by
    rw [h4]
  rw [hsum4, sumN_split4 q]
  have hz0 : sumN (2 * q) (fun i => Q.abs (if i = 2 * q + 1 then Q.ofNat (2 * q) else if i = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0)) = 0 := by
    rw [sumN_congr (g := fun _ => (0 : Q)) (fun i hi => by
      have h1 : i ≠ 2 * q + 1 := by omega
      have h2 : i ≠ 3 * q + 1 := by omega
      simp only [h1, h2, ↓reduceIte, Q.abs_zero]), sumN_zero]
  have h2q_abs : Q.abs (Q.ofNat (2 * q)) = Q.ofNat (2 * q) := Q.abs_eq_self_of_nonneg (by
    show Q.leRaw ⟨0, 1, by omega⟩ ⟨(2 * q : Nat), 1, by omega⟩
    unfold Q.leRaw; show (0 : Int) * 1 ≤ ((2 * q : Nat) : Int) * 1
    have := Int.natCast_nonneg (2 * q); omega)
  have hA : sumN q (fun j => Q.abs (if 2 * q + j = 2 * q + 1 then Q.ofNat (2 * q) else if 2 * q + j = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0))
      = Q.ofNat (2 * q) := by
    rw [sumN_congr (g := fun j => if j = 1 then Q.ofNat (2 * q) else 0) (fun j hj => by
      have hne3 : 2 * q + j ≠ 3 * q + 1 := by omega
      by_cases hj1 : j = 1
      · subst hj1; simp only [↓reduceIte, h2q_abs]
      · have hne2 : 2 * q + j ≠ 2 * q + 1 := by omega
        simp only [hj1, hne2, hne3, ↓reduceIte, Q.abs_zero])]
    exact sumN_single q 1 (Q.ofNat (2 * q)) (by omega)
  have hB : sumN q (fun j => Q.abs (if 3 * q + j = 2 * q + 1 then Q.ofNat (2 * q) else if 3 * q + j = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0))
      = Q.ofNat (2 * q) := by
    rw [sumN_congr (g := fun j => if j = 1 then Q.ofNat (2 * q) else 0) (fun j hj => by
      have hne2 : 3 * q + j ≠ 2 * q + 1 := by omega
      by_cases hj1 : j = 1
      · subst hj1; simp only [hne2, ↓reduceIte, Q.abs_neg, h2q_abs]
      · have hne3 : 3 * q + j ≠ 3 * q + 1 := by omega
        simp only [hj1, hne2, hne3, ↓reduceIte, Q.abs_zero])]
    exact sumN_single q 1 (Q.ofNat (2 * q)) (by omega)
  rw [hz0, hA, hB, Q.zero_add]
  apply Quotient.sound
  show QRaw.equiv (Q.mulRaw (Q.addRaw ⟨(2 * q : Nat), 1, by omega⟩ ⟨(2 * q : Nat), 1, by omega⟩) ⟨1, 2 ^ (n + 2), Q.pow2_pos _⟩) ⟨1, 1, by omega⟩
  unfold QRaw.equiv Q.mulRaw Q.addRaw; dsimp
  have h4int : (2 ^ (n + 2) : Int) = 4 * (q : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) h4; simpa using this
  rw [h4int]; grind

theorem xSeq_in_unitBall {n : Nat} (hn : 1 ≤ n) : L1.InUnitBall (L1.ofStep (xSeq n)) := by
  unfold L1.InUnitBall
  rw [L1.norm_ofStep, xSeq_l1norm hn]
  exact Real.le_refl _

theorem T_trunc_xSeq_dist {n M : Nat} (hn : 1 ≤ n) (hnM : n ≤ M) :
    ((T_trunc M (xSeq n)).sub xStar).l1norm = Q.mk 1 (2 ^ n) (Q.pow2_pos n) := by
  -- Evaluate at level M >= n using T_trunc_val_at_level!
  -- Actually even simpler: T_trunc M (xSeq n) = T_trunc n (xSeq n) because xSeq n vanishes on R_n!
  have hTn_eq_TM : ((T_trunc M (xSeq n)).sub (T_trunc n (xSeq n))).l1norm = 0 := by
    have hlv : ((T_trunc M (xSeq n)).sub (T_trunc n (xSeq n))).level = M := by
      show Nat.max (Nat.max n M) (Nat.max n n) = M
      change max (max n M) (max n n) = M; omega
    rw [l1norm_eq_of_level hlv]
    suffices h0 : ∀ i, i < 2 ^ (M + 2) → ((T_trunc M (xSeq n)).sub (T_trunc n (xSeq n))).val i = 0 by
      rw [sumN_congr (fun i hi => by rw [h0 i hi, Q.abs_zero]), sumN_zero, Q.zero_mul]
    intro i hi
    have hsub : ((T_trunc M (xSeq n)).sub (T_trunc n (xSeq n))).val i
        = (T_trunc M (xSeq n)).val (i / 2 ^ (M - (xSeq n).level.max M)) - (T_trunc n (xSeq n)).val (i / 2 ^ (M - (xSeq n).level.max n)) := by
      show (T_trunc M (xSeq n)).val (i / 2 ^ (((T_trunc M (xSeq n)).sub (T_trunc n (xSeq n))).level - (T_trunc M (xSeq n)).level))
        + -(T_trunc n (xSeq n)).val (i / 2 ^ (((T_trunc M (xSeq n)).sub (T_trunc n (xSeq n))).level - (T_trunc n (xSeq n)).level)) = _
      rw [hlv, ← Q.sub_eq_add_neg]; rfl
    rw [hsub, T_trunc_val_at_level (show (xSeq n).level ≤ M from hnM) (Nat.le_refl M) hi,
        T_trunc_val_at_level (show (xSeq n).level ≤ M from hnM) hnM hi]
    by_cases h2 : i < 2 * 2 ^ M
    · simp only [h2, ↓reduceIte, Q.sub_self]
    · by_cases h3 : i < 3 * 2 ^ M
      · simp only [h2, h3, ↓reduceIte, Q.sub_self]
      · simp only [h2, h3, ↓reduceIte]
        by_cases hge : 2 ^ (M - n) ≤ i - 3 * 2 ^ M
        · rw [wTrunc_eq_on_EN hnM (Nat.le_refl M) hge, Q.sub_self]
        · -- On R_n, xSeq n vanishes!
          have hlt_cut : i - 3 * 2 ^ M < 2 ^ (M - n) := by omega
          have hdiv0 : (i - 3 * 2 ^ M) / 2 ^ (M - n) = 0 := Nat.div_eq_of_lt hlt_cut
          have hqM : 2 ^ M = 2 ^ n * 2 ^ (M - n) := by rw [← Nat.pow_add]; congr 1; omega
          have hi_div : i / 2 ^ (M - n) = 3 * 2 ^ n := by
            have hadd : i = (i - 3 * 2 ^ M) + (3 * 2 ^ n) * 2 ^ (M - n) := by rw [hqM]; grind
            rw [hadd, Nat.add_mul_div_right _ _ (Q.pow2_pos _), hdiv0, Nat.zero_add]
          have hiq_div : (i - 2 ^ M) / 2 ^ (M - n) = 2 * 2 ^ n := by
            have hadd : i - 2 ^ M = (i - 3 * 2 ^ M) + (2 * 2 ^ n) * 2 ^ (M - n) := by rw [hqM]; grind
            rw [hadd, Nat.add_mul_div_right _ _ (Q.pow2_pos _), hdiv0, Nat.zero_add]
          unfold xSeq DStep.refine; dsimp only
          rw [hi_div, hiq_div]
          have hne1 : 2 * 2 ^ n ≠ 2 * 2 ^ n + 1 := by omega
          have hne2 : 2 * 2 ^ n ≠ 3 * 2 ^ n + 1 := by omega
          have hne3 : 3 * 2 ^ n ≠ 2 * 2 ^ n + 1 := by
            have : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; simpa using this
            omega
          have hne4 : 3 * 2 ^ n ≠ 3 * 2 ^ n + 1 := by omega
          simp only [hne1, hne2, hne3, hne4, ↓reduceIte, Q.sub_self, Q.mul_zero]
  -- Reduce to M = n!
  have hred : ((T_trunc M (xSeq n)).sub xStar).l1norm = ((T_trunc n (xSeq n)).sub xStar).l1norm := by
    have h1 := DStep.l1norm_sub_triangle (T_trunc M (xSeq n)) (T_trunc n (xSeq n)) xStar
    rw [hTn_eq_TM, Q.zero_add] at h1
    have h2 := DStep.l1norm_sub_triangle (T_trunc n (xSeq n)) (T_trunc M (xSeq n)) xStar
    rw [DStep.l1norm_sub_comm (T_trunc n (xSeq n)) (T_trunc M (xSeq n)), hTn_eq_TM, Q.zero_add] at h2
    exact Q.le_antisymm h1 h2
  rw [hred]
  -- Now compute ((T_trunc n (xSeq n)).sub xStar).l1norm at level n directly!
  let q := 2 ^ n
  have hq2 : 2 ≤ q := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn; simpa using this
  have hint_eq : intDiff (xSeq n) = 1 := by
    unfold intDiff xSeq DStep.size; dsimp only
    have hsum : sumN q (fun j =>
        (if 2 * q + j = 2 * q + 1 then Q.ofNat (2 * q) else if 2 * q + j = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0)
        - (if 3 * q + j = 2 * q + 1 then Q.ofNat (2 * q) else if 3 * q + j = 3 * q + 1 then -(Q.ofNat (2 * q)) else 0))
        = Q.ofNat (4 * q) := by
      rw [sumN_congr (g := fun j => if j = 1 then Q.ofNat (4 * q) else 0) (fun j hj => by
        have hne3 : 2 * q + j ≠ 3 * q + 1 := by omega
        have hne2 : 3 * q + j ≠ 2 * q + 1 := by omega
        by_cases hj1 : j = 1
        · subst hj1; simp only [hne2, ↓reduceIte, Q.sub_eq_add_neg, Q.neg_neg]
          apply Quotient.sound
          show QRaw.equiv (Q.addRaw ⟨(2 * q : Nat), 1, by omega⟩ ⟨(2 * q : Nat), 1, by omega⟩) ⟨(4 * q : Nat), 1, by omega⟩
          unfold QRaw.equiv Q.addRaw; dsimp; omega
        · have hne2' : 2 * q + j ≠ 2 * q + 1 := by omega
          have hne3' : 3 * q + j ≠ 3 * q + 1 := by omega
          simp only [hj1, hne2, hne3, hne2', hne3', ↓reduceIte, Q.sub_self])]
      exact sumN_single q 1 (Q.ofNat (4 * q)) (by omega)
    rw [hsum]
    apply Quotient.sound
    show QRaw.equiv (Q.mulRaw ⟨(4 * q : Nat), 1, by omega⟩ ⟨1, 2 ^ (n + 2), Q.pow2_pos _⟩) ⟨1, 1, by omega⟩
    unfold QRaw.equiv Q.mulRaw; dsimp
    have h4 : (2 ^ (n + 2) : Int) = 4 * (q : Int) := by
      have : 2 ^ (n + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      have := congrArg (fun x : Nat => (x : Int)) this; simpa using this
    rw [h4]; grind
  have hlv : ((T_trunc n (xSeq n)).sub xStar).level = n := by
    show Nat.max (Nat.max n n) 0 = n; change max (max n n) 0 = n; omega
  rw [l1norm_eq_of_level hlv]
  have h4 : 2 ^ (n + 2) = 4 * q := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hsum4 : sumN (2 ^ (n + 2)) (fun i => Q.abs (((T_trunc n (xSeq n)).sub xStar).val i))
      = sumN (4 * q) (fun i => Q.abs (((T_trunc n (xSeq n)).sub xStar).val i)) := by rw [h4]
  rw [hsum4, sumN_split4 q]
  -- Evaluate cell-by-cell at level n:
  have hsub_val : ∀ i, i < 2 ^ (n + 2) →
      ((T_trunc n (xSeq n)).sub xStar).val i
      = (T_trunc n (xSeq n)).val (i / 2 ^ (n - (xSeq n).level.max n)) - (xStar.refine n).val i := by
    intro i _
    show (T_trunc n (xSeq n)).val (i / 2 ^ (((T_trunc n (xSeq n)).sub xStar).level - (T_trunc n (xSeq n)).level))
      + -(xStar.val (i / 2 ^ (((T_trunc n (xSeq n)).sub xStar).level - xStar.level))) = _
    rw [hlv, ← Q.sub_eq_add_neg]; rfl
  have hxstar_val : ∀ i, (xStar.refine n).val i = if i < 2 * 2 ^ n then Q.ofNat 3 else 0 := by
    intro i; unfold xStar DStep.refine; dsimp only
    have hiff : i / 2 ^ n < 2 ↔ i < 2 * 2 ^ n := Nat.div_lt_iff_lt_mul (Q.pow2_pos n)
    by_cases h2 : i < 2 * 2 ^ n
    · have h2' : i / 2 ^ n < 2 := hiff.mpr h2
      simp only [h2, h2', ↓reduceIte]
    · have h2' : ¬ i / 2 ^ n < 2 := fun h => h2 (hiff.mp h)
      simp only [h2, h2', ↓reduceIte]
  have href0 : ((xSeq n).refine (n - (xSeq n).level)) = xSeq n := by
    have hsub0 : n - (xSeq n).level = 0 := Nat.sub_self n
    rw [hsub0]; unfold DStep.refine
    cases xSeq n; simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
  have hz1 : sumN (2 * q) (fun i => Q.abs (((T_trunc n (xSeq n)).sub xStar).val i)) = 0 := by
    rw [sumN_congr (g := fun _ => (0 : Q)) (fun i hi => by
      have hi4 : i < 2 ^ (n + 2) := by rw [h4]; omega
      rw [hsub_val i hi4, T_trunc_val_at_level (show (xSeq n).level ≤ n from Nat.le_refl n) (Nat.le_refl n) hi4, hxstar_val]
      have hi2 : i < 2 * 2 ^ n := hi
      simp only [hi2, ↓reduceIte]
      rw [href0, hint_eq, Q.mul_one]
      unfold xSeq; dsimp only
      have hne1 : i ≠ 2 * 2 ^ n + 1 := by omega
      have hne2 : i ≠ 3 * 2 ^ n + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte, Q.zero_add, Q.sub_self, Q.abs_zero]), sumN_zero]
  have hz2 : sumN q (fun j => Q.abs (((T_trunc n (xSeq n)).sub xStar).val (2 * q + j))) = 0 := by
    rw [sumN_congr (g := fun _ => (0 : Q)) (fun j hj => by
      have hi4 : 2 * q + j < 2 ^ (n + 2) := by rw [h4]; omega
      rw [hsub_val _ hi4, T_trunc_val_at_level (show (xSeq n).level ≤ n from Nat.le_refl n) (Nat.le_refl n) hi4, hxstar_val]
      have h1 : ¬ 2 * q + j < 2 * 2 ^ n := by omega
      have h2 : 2 * q + j < 3 * 2 ^ n := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [href0]; unfold xSeq; dsimp only
      have h3 : 2 * q + j + 2 ^ n = 3 * 2 ^ n + j := by omega
      have h2q : 2 * q + j = 2 * 2 ^ n + j := rfl
      rw [h3, h2q]
      have hne3 : 2 * 2 ^ n + j ≠ 3 * 2 ^ n + 1 := by omega
      have hne2 : 3 * 2 ^ n + j ≠ 2 * 2 ^ n + 1 := by omega
      by_cases hj1 : j = 1
      · subst hj1; simp only [hne2, ↓reduceIte, Q.add_neg_cancel, Q.sub_self, Q.abs_zero]
      · have hne2' : 2 * 2 ^ n + j ≠ 2 * 2 ^ n + 1 := by omega
        have hne3' : 3 * 2 ^ n + j ≠ 3 * 2 ^ n + 1 := by omega
        simp only [hne2, hne3, hne2', hne3', ↓reduceIte, Q.add_zero, Q.sub_self, Q.abs_zero]), sumN_zero]
  have hB : sumN q (fun j => Q.abs (((T_trunc n (xSeq n)).sub xStar).val (3 * q + j))) = Q.ofNat 4 := by
    rw [sumN_congr (g := fun j => if j = 1 then Q.ofNat 4 else 0) (fun j hj => by
      have hi4 : 3 * q + j < 2 ^ (n + 2) := by rw [h4]; omega
      rw [hsub_val _ hi4, T_trunc_val_at_level (show (xSeq n).level ≤ n from Nat.le_refl n) (Nat.le_refl n) hi4, hxstar_val]
      have h1 : ¬ 3 * q + j < 2 * 2 ^ n := by omega
      have h2 : ¬ 3 * q + j < 3 * 2 ^ n := by omega
      have h3 : 3 * q + j - 3 * 2 ^ n = j := by omega
      have h4' : 3 * q + j - 2 ^ n = 2 * 2 ^ n + j := by omega
      have h3q : 3 * q + j = 3 * 2 ^ n + j := rfl
      simp only [h1, h2, ↓reduceIte, h3, h4']
      rw [h3q, href0]; unfold xSeq; dsimp only
      have hne3 : 2 * 2 ^ n + j ≠ 3 * 2 ^ n + 1 := by omega
      have hne2 : 3 * 2 ^ n + j ≠ 2 * 2 ^ n + 1 := by omega
      by_cases hj1 : j = 1
      · subst hj1
        simp only [hne2, ↓reduceIte]
        have hw1 : wTrunc n n 1 = Q.mk 1 (2 ^ n) (Q.pow2_pos n) := by
          unfold wTrunc
          have hnot : ¬ (1 : Nat) < 2 ^ (n - n) := by simp
          have hlog1 : Nat.log2 1 = 0 := by decide
          simp only [hnot, hlog1, Nat.sub_zero, ↓reduceIte]
        rw [hw1]
        have h4q : Q.ofNat (2 * 2 ^ n) - -(Q.ofNat (2 * 2 ^ n)) = Q.ofNat (4 * 2 ^ n) := by
          rw [Q.sub_eq_add_neg, Q.neg_neg]
          apply Quotient.sound
          show QRaw.equiv (Q.addRaw ⟨(2 * 2 ^ n : Nat), 1, by omega⟩ ⟨(2 * 2 ^ n : Nat), 1, by omega⟩) ⟨(4 * 2 ^ n : Nat), 1, by omega⟩
          unfold QRaw.equiv Q.addRaw; dsimp; omega
        rw [h4q]
        have hprod : Q.mk 1 (2 ^ n) (Q.pow2_pos n) * Q.ofNat (4 * 2 ^ n) = Q.ofNat 4 := by
          apply Quotient.sound
          show QRaw.equiv (Q.mulRaw ⟨1, 2 ^ n, Q.pow2_pos n⟩ ⟨(4 * 2 ^ n : Nat), 1, by omega⟩) ⟨4, 1, by omega⟩
          unfold QRaw.equiv Q.mulRaw; dsimp; grind
        rw [hprod]
        have hneg0 : -(0 : Q) = 0 := Quotient.sound (by show QRaw.equiv (Q.negRaw ⟨0, 1, by omega⟩) ⟨0, 1, by omega⟩; unfold QRaw.equiv Q.negRaw; rfl)
        rw [Q.sub_eq_add_neg, hneg0, Q.add_zero]
        exact Q.abs_eq_self_of_nonneg (by show Q.leRaw ⟨0, 1, by omega⟩ ⟨4, 1, by omega⟩; unfold Q.leRaw; dsimp; omega)
      · have hne2' : 2 * 2 ^ n + j ≠ 2 * 2 ^ n + 1 := by omega
        have hne3' : 3 * 2 ^ n + j ≠ 3 * 2 ^ n + 1 := by omega
        simp only [hj1, hne2, hne3, hne2', hne3', ↓reduceIte, Q.sub_self, Q.mul_zero, Q.abs_zero])]
    exact sumN_single q 1 (Q.ofNat 4) (by omega)
  rw [hz1, hz2, hB, Q.add_zero, Q.zero_add]
  apply Quotient.sound
  show QRaw.equiv (Q.mulRaw ⟨4, 1, by omega⟩ ⟨1, 2 ^ (n + 2), Q.pow2_pos _⟩) ⟨1, 2 ^ n, Q.pow2_pos n⟩
  unfold QRaw.equiv Q.mulRaw; dsimp
  have h4int : (2 ^ (n + 2) : Int) = 4 * ((2 ^ n : Nat) : Int) := by
    have h4n : 2 ^ (n + 2) = 4 * 2 ^ n := h4
    have := congrArg (fun x : Nat => (x : Int)) h4n; simpa using this
  rw [h4int]; grind

/-- T(x_{n+1}) -> x* in L_1[0, 1]. -/
theorem T_xSeq_tendsto_xStar :
    L1.Tendsto (fun n => T (L1.ofStep (xSeq (n + 1)))) (L1.ofStep xStar) := by
  intro ε hε
  obtain ⟨N, hN⟩ := Q.exists_inv_pow2_lt hε
  refine ⟨N, fun n hn δ hδ => ⟨n + 1, fun m hm => ?_⟩⟩
  show ((T_trunc m (xSeq (n + 1))).sub xStar).l1norm ≤ ε + δ
  rw [T_trunc_xSeq_dist (by omega : 1 ≤ n + 1) hm]
  have hpow : Q.mk 1 (2 ^ (n + 1)) (Q.pow2_pos _) ≤ Q.mk 1 (2 ^ N) (Q.pow2_pos N) := by
    show Q.leRaw ⟨1, 2 ^ (n + 1), Q.pow2_pos _⟩ ⟨1, 2 ^ N, Q.pow2_pos N⟩
    unfold Q.leRaw
    show (1 : Int) * ((2 ^ N : Nat) : Int) ≤ (1 : Int) * ((2 ^ (n + 1) : Nat) : Int)
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : N ≤ n + 1))
    omega
  exact Q.le_trans (Q.le_trans hpow (Q.le_of_lt hN)) (Q_le_add_of_nonneg_right (Q.le_of_lt hδ))

/-- T(B_{L_1}) is NOT closed in L_1[0, 1]. -/
theorem T_unitBall_not_closed :
    ¬ L1.IsClosed (fun y => ∃ x : L1, L1.InUnitBall x ∧ T x = y) := by
  intro hclosed
  have hmem : ∃ x : L1, L1.InUnitBall x ∧ T x = L1.ofStep xStar :=
    hclosed (fun n => T (L1.ofStep (xSeq (n + 1)))) (L1.ofStep xStar)
      (fun n => ⟨L1.ofStep (xSeq (n + 1)), xSeq_in_unitBall (by omega), rfl⟩)
      T_xSeq_tendsto_xStar
  obtain ⟨x, hx_ball, hx_eq⟩ := hmem
  have hxeq : x = L1.ofStep xStar := T_injective (by rw [hx_eq, T_xStar])
  rw [hxeq] at hx_ball
  exact xStar_not_in_unitBall hx_ball

/-- Therefore T is NOT a semi-embedding. -/
theorem T_not_semiEmbedding : ¬ IsSemiEmbedding T := fun h => T_unitBall_not_closed h.2.2

end Counterexample

/-! ## Section 7: Complete Disproof of Problem 16 -/

/--
  **Disproof of Problem 16** (A. Martinez-Abejon, E. Odell, M. M. Popov,
  *Some open problems on the classical function space L_1*, Matematychni Studii 24(2),
  2005, p. 184; originally posed by J. Bourgain and H. P. Rosenthal, 1983):

  There exists a bounded linear, injective operator T : L_1[0, 1] -> L_1[0, 1] such that:
    1. T(P) is closed in L_1[0, 1], where P = {x in S(L_1) : x >= 0} is the positive face
       of the unit sphere (p. 12 definition);
    2. T(P_B) is closed in L_1[0, 1], where P_B = {x in B(L_1) : x >= 0} is the positive face
       of the unit ball (p. 11 definition);
    3. T(L_1^+) is closed in L_1[0, 1];
    4. Yet T(B(L_1)) is NOT closed in L_1[0, 1], so T is NOT a semi-embedding.
-/
theorem problem16_disproved :
    ∃ T : L1 → L1,
      IsBoundedLinear T ∧
      Function.Injective T ∧
      L1.IsClosed (fun y => ∃ x : L1, L1.InPosFaceSphere x ∧ T x = y) ∧
      L1.IsClosed (fun y => ∃ x : L1, L1.InPosFaceBall x ∧ T x = y) ∧
      L1.IsClosed (fun y => ∃ x : L1, L1.IsNonneg x ∧ T x = y) ∧
      ¬ IsSemiEmbedding T :=
  ⟨Counterexample.T,
   Counterexample.T_boundedLinear,
   Counterexample.T_injective,
   Counterexample.T_posFaceSphere_closed,
   Counterexample.T_posFaceBall_closed,
   Counterexample.T_posCone_closed,
   Counterexample.T_not_semiEmbedding⟩

end Problem16

#print axioms Problem16.problem16_disproved

